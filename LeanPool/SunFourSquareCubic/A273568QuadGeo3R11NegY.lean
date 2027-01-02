/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R11Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R11.NegY
/-- Packed bitset 0 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask0 : Nat := sunMask% [
  "feeefebffbbbabbafaafeaaaaabbfabbbbbbeaaaaaeefeeeffffffaaeaffbbaeaeffffffaaefaafaaaafff",
  "ffffafaaefaaaababbbbbb6666fe2626ffffaafa2f2ff22aa2f32b22f22223f2666ffefffffff22ff23a26",
  "f22a22f36f66f6aafag10/aeff2222f27667f6efeefeaeaafaffffffafaaeaeefefeababeaffffffefeeee",
  "g12/baeeeaaaaeeaaaaaeaebaag14/aaaaeaaaaafa7f6efe762b327ffa667f2ba2f3aaf2f32e23722a2276",
  "6f66ffffff722afa7a2e227a2f2f722a2272aa2fffffff7f2fe276fa22773f3366e6fe2fa232ffffff2fe2",
  "fe67e6f623b22222a2326ee666ffffffaffafabaaeaa6ae22233b333f6e66fffffff2fa2f26ef6fe62a2f6",
  "ffffff6766762722723f22b6ffffff2762b3a62a7266667fffffff26a2f23e26323f33332f72b22622bfff",
  "ffff2faff22632322662f2666fff2f227f2322ff2f26af22aabfa32f2f22222f66666fffffff222aff7b26",
  "2g13/33337fffffff2f336ffa222fabaaafffffff666e76777f776fefe666eff6ff6e66ffffff666e66fff",
  "ffff66effff7f776f6e66e66e66777f7fffffff6f6ef6eeeefe66fe666f66feafaaba2f22fa2f2aa33fa2b",
  "32f22222f22226ff666ffffff2f32fa3fa622affaaf2f22223fff3fffffffff22f2ffffff2f2f236666fe2",
  "632faafaafa6f32f233b3f32322f22222f266e6f7ffffff2222f23a26f2aa22f233b3f322f2ffffffffaff",
  "2f23333f32222fa66f6ff26223a233a6a2f22aaaeaebaffaaaa22222a77f77fffffff2222fb3a272aaa222",
  "affffff22262fffffff2f326a23222faaaaaa6666fe2722326322623f33b733fff32322322622b277f777f",
  "fffff2222f2fa66f22f622222222222222fffffff2f2f6222f622f2222266e6ff7ea23663ab677fb3b7e2a",
  "2b66bb22f62aaf666f666ffffff62a2f67ae6276aa666f2a22e62f32fffffffefe26663a2f662f226fefef",
  "ebfeababbaaefbfafaabaaababbbaaabaeaaffffeeefffffffaaafeffffffbaaafafeeeefbaaag10/eeeeg",
  "12/eeefffaeffbfbbaaffafabbfebaabfabaabfaafaafefeeefffffffafaefffeeeefafaaffbbbbffffbbb",
  "fffffffefaaffaaaaafaaaaffffffff77777f6766666f66e666e6f6677667666ef666666eg12/7e66666e6",
  "66666666666666fffffffef6e76eeeeef666666ff66ff2f2f3f2f226f6f22af2fa2bf2f22ff2f222f6f666",
  "fffffff3ff2ff3f262fffffff2f2f2f6f222fffffffafa2ff6f666f2f222feeeffeaeaabaabaafaafaaaae",
  "aaababbbffbeaaafaeeeeeeffffffaaaffabaaeaaaaaafaaaaaaaaaaaafffffffafaaeaeeefeeaaaaaa6e6",
  "6fe6e76766f6666eff6e6eeeefe6f76666e66f66e6666ffffff6e6ef67e67666e66666ee66g13/7f7f776e",
  "f66f6e67666e66ff2e2236abaaee2f32a62aa2f63b33ff2a2fa66e6767ffffffaa22f67a2e262a22263b73",
  "376b222fffffff2f2266fb333f2a2226666effeeafbe6326e66f26a772a6ff6f67266276267f7777ffffff",
  "622ff6fa26666b26276f2ff662262g13/62262ee2272f66effe26a23223a2622fa2a2bbbbbb23e222aaaaa",
  "a66e666ffffff22a2f23bb7332af622f2a32222a22fffffff2fa2f2f6f6f622a2a26f66ff2622b23322e23",
  "fbfbf22a2f22326af2b22a6666ef6ffffff2222f23a26a22af2e222a2a22223afffffff2f22e222f2a23a2",
  "2b2efeefeafaabaababffafaaaabbabbaabaeeaabaaaaefeefeffffffabafffffafaaabafaaffffffabaaa",
  "g19/abaeaa6ef6fe2622fa2b22fbaf32aaa2a2ba2f222affffff6666feffffff2222fa3a26ab2a622af222",
  "2a6666ffffffff6f666e2a22fa23322aeeefff3e2f7fffffff2f6faf2bffbf2b2f2f2a2fff6eef6fffffff",
  "aabfffffffff2a2f2ffa2f2f2a2fffffffff6fff6faa2f2f6a2fffeefefeg12/af2ea236aff2f72f22aeaa",
  "aa6f6e66ffffffaeaafa7e6e662e6a22ffffff26fa2fffffffafaaea373b33262a227666fe3662f23f226a",
  "3f22e236a2faff2262362f7276e766g18/3e22627766f636226fffffff7f227236226336a26a6667fe6667",
  "762323622f23afaaabbaf323222f27226667f6g12/baafaa2aa32f222f22g12/2f33626223222a2322ffff",
  "ffa622b3b322e2af32a2bbf3b3a322a2f2f2a2e676e6ffffffaaaefafa26f2ba22a2a2a2a2b3b3bfffffff",
  "ef22e2ffffffa222a2"]

/-- Packed bitset 1 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask1 : Nat := sunMask% [
  "eeeefebfbbbbabaafaafaaaaaaaafabbbbbbaaaaaaeeeeeeffffffaaaaffbaaeaaffffffaaafaafaaaafff",
  "ffffafaaefaaaababbbbbb6666fe2622ffffaafa2f2ff222a2f32322f22223f2666ff6fffffff22ff23a26",
  "f22a22f36f66f6aafag10/aaff2222f26667f6efeefeaeaafaffffffafaaeaeefefeababeaffffffefeeee",
  "g12/baaeeaaaaaeaaaaaeaaaaag14/aaaaeaaaaafa7f6efe762a327ffa627f2aa2f2aaf2732a23722a2276",
  "6f66ffffff722af27a2e227a2f2f722a22722a2fffffff7f2f6272fa22733b3366e6fe2fa232ffffff2fa2",
  "b266e6f623a22222a23266e666ffffffaffafabaaeaa2aa22233b333f6e66fffffff2fa2f266f6f622a2f2",
  "ffffff6666762722722f22b2ffffff27223326223266667fffffff2622f23e26323f33332f223226223fff",
  "ffff2f2ff22622322622f2666fff2f223f2322ff2f22af22a2bf232f2f22222f66666fffffff2222ff3a26",
  "2g13/33333fffffff2f236ff2222faaaaafffffff666e76777f776f6fe666eff6f76e66ffffff666e66fff",
  "ffff66effff7f776e6e66666e66777f7fffffff6f6ef6eeeefe66fe666f66feafaaba2f22f22f22a32fa2b",
  "32f22222f22226ff666ffffff2f22f23f2622affaaf2f22223fff3fffffffff22f2ffffff2f2f236666fe2",
  "622f2afaafa2f22f233b3f32322f22222f26666f7ffffff2222f23a26f22a22f23333f322f2ffffffff2ff",
  "2f23333f32222f266f6ff26223a23226a2f22aaaaaabafbaaaa22222a77f77fffffff2222fb3a272a2a222",
  "affffff22222fffffff2f226a22222faaaaaa6666fe2622322322623f33b333fff323223222223277f777f",
  "fffff2222f2fa26f22f222222222222222fffffff2f2f6222f222f2222266e6ff66a23663a2677fb3b762a",
  "2b663a22f62a2f666e666ffffff62a2f67aa6276aa226f2a22662f32fffffff6fa26662a2f662f226feeef",
  "ebeaababbaaefbfafaabaaababbaaaabaaaafffeeeefffffffaaafaffffffbaaafafeeeefbaaag10/eeeeg",
  "12/eeefffaeffbfabaaffafaabfaaaabfabaabfaafaafefeeefffffffafaafffeeeefafaaffbbbbffbfbbb",
  "fffffffafaaffaaaaafaaaaffffffff77777f6766666f66e666e6f6676667666676666666g12/7e66666e6",
  "66666666666666fffffff6f6676eeeeef666666ff66ff2f2f3f2f226f2f22af2fa2bf2f22ff2f222f6f666",
  "fffffff2ff2ff3f262fffffff2f2f2f2f222fffffff2f22ff6f666f2f222feeeffeaeaabaabaafaafaaaaa",
  "aaababbbbfbaaaafaeeeeeeffffffaaaffabaaeaaaaaafaaaaaaaaaaaafffffffafaaeaeeefeeaaaaaa6e6",
  "6fe6e66766f66666ff6e6eeeefe6f66666e66f66e6666ffffff6e66f67e67666e66666e666g13/7f77776e",
  "f66f6e67666e66ff2e2236abaaee2f22a62aa2f63b33ff2a2f266e6767ffffff2a22f63a26262a22263b33",
  "372a222fffffff2f2266fb33372a22266666ffeeafbe6326666f26a762a6ff6f27266226267f7777ffffff",
  "622ff6fa26266a26276f2ff662262g13/62262662272f66effe26a23223a2622fa2a2bbbbbb23a222aaaaa",
  "a66e666ffffff22a2f23bb7332af222f2a32222a22fffffff2fa2f2f6f6f622a2226f66ff2622b22322e23",
  "f33bf22a2f22322af2222a26666f6ffffff2222f23a26a22af2a22222a22223afffffff2f22e222f2a2222",
  "2b2efeefeafaabaabaaffafaaaaababbaabaaaaabaaaaefeefeffffffabafffbbafaaabafaaffffffabaaa",
  "g19/abaaaa66f6fe26223a2322fb2f22aa22a2ba2f222affffff6666feffffff2222fa3a262b2a222af222",
  "2a6666ffffffff6f666e2222fa22222aeeefff2e2f3fffffff2f2faf2affbf2b2f2f2a2fff6e6f6fffffff",
  "aaafffffffff2a2f2ffa2f2f2a2fffffffff6fff6f2a2f2f2a2fffeefefeg12/2f2aa226afb2f72b22aeaa",
  "aa6f6e66ffffffaeaafa7e6e662e2a22ffffff26fa2fffffffafaaea373b33262a227666fe3622f23f2262",
  "3f22e236a2f2ff2262362f72766766g18/3e22627666f636226fffffff3f22723622633622626667fe6667",
  "762323622f23afaaabbaf323222f23226667f6g12/baafaa2a232f222f22g12/2f2362222322222322ffff",
  "ffa622b3a322e2af22a2b3f3b3a322a2f2f2a2e666e6ffffffaaaafafa26f2aa22a2a222a2b333bfffffff",
  "af22e2ffffffa222a2"]

/-- Packed bitset 2 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask2 : Nat := sunMask% [
  "ffffffbffbbfffffffafffaefffbfefffffffffafeeffeeeffffffaffffffffebfffffffafffeefffeag18",
  "/eg12/efafffffbg10/eaeffefefffeaaffffeeg16/bffffeaabffefeeffeafeg14/eeg16/bfbfffffffff",
  "bffbfbfffffffbbffbg24/bg11/bbbbfbfbbg35/effefffff7ffefeefffef6ff6fe7ffeef7ff6f6fffffff",
  "ff6efffffeffff6f6ffffe6fffef6fffffffff7ff7ffffeeffffff76eeffbfaf36ffffffbfeefe77eef67f",
  "fff73eaef2g12/bffeffbbafbf7fee67fffffff6ef6fffffff7ffff77g18/7f7773f3373bfeabfffffff67",
  "6fb3a62f726fef7g13/3f6f3fffffff6ff2ba2626bg14/6f7f6ffffffffefffefefffffffffefefefeeeff",
  "fefefffefefefeeefefffffffeeefffffeg34/eefeg14/7ee76777ff7ffffeee6eff6ff6fe6ffffff666e6",
  "6g18/6f6e67e66f6e777f7fffffff7ffff7eeeg12/6g14/bfffbb3fb6bf7fbfb33fb6f27ff666ffffff2fb",
  "6ff3fa6g10/ae2ag30/7f77ffb7f3ffbffbfffffbfbf7f3f3777ff33f73f377f7f7g18/bb73f733f3ff3ff",
  "7g11/7f777f7f7ffffff7fffffafa23e3f3f7bffeabaafaebaffafbaaf223ag12/2fa2ff3fa73faf227fff",
  "ffff2f2e3g13/eff7ffffffff66f6ffa7f23ffffbfffffbbfbfffff63ffffaefabeg12/26fffffbfeff2ff",
  "26f22f2fea2fe2g11/7f67f7efffffff66efffffa67e73bb7ffffbbfe7a2b6fbbfef62aaf666f66effffff",
  "eabaff7be6ff6eef67f2a22e62f7g12/7767f7f6fffffffefeffbfffbebbfbffffffffbefabafbffabbbfa",
  "affffeeefffffffafaffffffffbafafbfefeeffefeg26/efefffafffbffbbbffbffbbfefaaffffffffaefa",
  "ffefeeefffffffafafffffefffafaaffbbbbffffbfbg32/7f77f77f7f7efeeee66e6fe777ff7666ef6g24/",
  "6e66676f66fe66e66fffffffff7f77eeefefffffffff7fffefff7fffffffeffeff6fe6ff6f6fff6f66ff6f",
  "667fffffff7ff6ff7ff67fffffffefefff6f667g13/6fe7g10/efffefeefebbbbfbafeaaaefaabafbbffbf",
  "fffffeffeeeffffffaaafffffeebfaaaefbabeaaeg18/eeefeeffffff7f7fffffff777f7f77efffeeeeeff",
  "e6f7ff6ffffffeeefeeffffff6ffff77f6f7f6eeff77fff7g31/7ff7ffefaf36bbbffffffeef2ee2f6g24/",
  "aa22f77b2fffffffff3b733fff262g25/7e6effffafbf7f3ffffffeaf7ea6ff7f6fef7ffeaf7f77fffffff",
  "ffa6ffffb267f7bafff7fbfff7a366g13/7fefefffffff66efffbfa2f6f3ff77afeaaag30/2faaf73bb73f",
  "eef667ffa32eg12/7ff7f7f6fff6ffffff7ff7ffaff6beffffffbfffbffffffa6fffaf2fffbf6ffefeffff",
  "ff2ff2ff3ff6bfffffff3ff3bb2g17/6ffffeg12/bffabebbbbffafeaaaffffffffefeeebaaaaefeffeg14",
  "/afbfabeg42/effefa6ffbf33ffafffafafa2ffff2fag19/af22ffff26ffaff26fff222fef66g10/777g13",
  "/eeefffffaf7g11/bfefffbffb6fefea2fffffff7fffffffeabfffffffffeb2f6ffa6f2ffag16/eeefefff",
  "ffffeffeg14/bffeaffffff3ffffffaffaaf6ffee6ffffffaffaff7ffeffeffee7ffffff2ffeag25/77f7f",
  "ffff7f77ff77fffffff77f7ffffffff77ff7777ff77g24/77f7ff7ff77fffffff7ff77777f7f7ffffff777",
  "7ffe7f7f6f337f3afefffafbfbaf32fb26f6ffe77fff6g12/bbefbf2ff7ef677feeg12/7f77f7g19/7e3bf",
  "f3f3f3fffbabfff3b3f36fa2ffffffff77f7fffffffaefffff67fffe63effffffff3f7bfffffffff77f7g1",
  "2/"]

/-- Packed bitset 3 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask3 : Nat := sunMask% [
  "ffffffbffbbfffffffafffaefffbfefffffffffafeeffeeeffffffaffffffffebfffffffafffeefffeag18",
  "/eg12/efafffffbg10/eaeffefefffeaaffffeeg16/bffffeaabffefeeffeafeg14/eeg16/bfbfffffffff",
  "bffbfbfffffffbbffbg24/bg11/bbbbfbfbbg35/effefffff7ffefeefffef6ff6fe7ffeef7ff6f6fffffff",
  "ff6efffffeffff6f6ffffe6fffef6fffffffff7ff7ffffeeffffff76eeffbfaf36ffffffbfeefe77eef677",
  "fff736aef2g12/bffeffbbafbf7fee67fffffff6ef6fffffff7ffff77g18/7f7773f3373bfeabfffffff67",
  "6fb3a62f726fef7g13/3f6f3fffffff6ff2ba2626bg14/6f7f6ffffffffefffefefffffffffefefefeeeff",
  "fefefffefefefeeefefffffffeeefffffeg34/eefeg14/7ee76777ff7ffffee66eff6ff6fe6ffffff666e6",
  "6g18/6f6e67e66f6e777f7fffffff7ffff7eeeg12/6g14/bfffbb3fb6bf7fbfb33fb6f27ff666ffffff2fb",
  "6ff3fa6g10/ae2ag30/7f77ffb7f3ffbffbfffffbfbf7f3f3777ff33f73f377f7f7g18/bb73f733f3ff3ff",
  "7g11/7f777f7f7ffffff7fffffafa23e3f3f7bffeabaafaebaffafba2f223ag12/2fa2ff3fa73faf227fff",
  "ffff2f2e3g13/6ff7ffffffff66f6ffa7f23ffffbfffffbbfbfffff63ffffaefabeg12/26fffffbfeff2ff",
  "26f22f2fe22fe2fffffff7fff7f67f7efffffff66efffffa67e73bb7ffffbbfe7a2b6fbbfef62aaf666f66",
  "effffffeabaff7be6ff6eef67f2a22e62f7g12/7767f7f6fffffffefeffbfffbebbfbffffffffbefabafbf",
  "fabbbfaaffffeeefffffffafaffffffffbafafbfefeeffefeg26/efefffafffbffbbbffbffbbfefaafffff",
  "fffaefaffefeeefffffffafafffffefffafaaffbbbbffffbfbg32/7f77f77f7f7efeeee66e6fe777ff7666",
  "ef6g24/6e66676f66fe66e66fffffffff7f77eeefefffffffff7fffefff7fffffffeffeff6fe6ff6f6fff6",
  "f66ff6f667fffffff7ff6ff7ff67fffffffefefff6f667g13/6fe7g10/efffefeefebbbbfbafeaaaefaaba",
  "fbbffbffffffeffeeeffffffaaafffffeebfaaaefbabeaaeg18/eeefeeffffff7f7fffffff777f7f77efff",
  "eeeeeffe6f7ff6ffffffeeefeeffffff6ffff77f6f7f6eeff77fff7g31/7ff7ffefaf36bbbffffffeef2ee",
  "2f6g24/aa22f77b2fffffffff3b733fff262g25/7e6effffafbf7f3ffffffeaf7ea6ff7f6fef7ffeaf7f77",
  "fffffffffa6ffffb267f7bafff7fbfff7a366g13/7fefefffffff66efffbfa2f6f3ff77afeaaag30/2faaf",
  "73bb73f6ef667ffa32eg12/7ff7f7f6fff6ffffff7ff7ffaff6beffffffbfffbffffffa6fffaf2fffbf6ff",
  "efeffffff2ff2ff3ff6bfffffff3ff3bb2g17/6ffffeg12/bffabebbbbffafeaaaffffffffefeeebaaaaef",
  "effeg14/afbfabeg42/effefa6ffbf33ffafffafafa2ffff2fag19/af22ffff26ffaff26fff222fef66g10",
  "/777g13/eeefffffaf7g11/bfefffbffb6fefea2fffffff7fffffffeabfffffffffeb2f6ffa6f2ffag16/e",
  "eefefffffffeffeg14/bffeaffffff3ffffffaffaaf6ffee6ffffffaffaff7ffeff6ffee7ffffff2ffeag2",
  "5/77f7fffff7f77ff77fffffff77f7ffffffff77ff7777ff77g24/77f7ff77f77fffffff7ff77777f7f7ff",
  "ffff7777ffe7f7f6f337f3afefffafbfbaf32fb26f6ffe77fff6g12/bbefbf2ff7ef677feeg12/7f77f7g1",
  "9/7e3bff3f3f3fffbabfff3b3f36fa2ffffffff77f7fffffffaefffff67fffe63effffffff3f7bffffffff",
  "f77f7g12/"]

/-- Packed bitset 4 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask4 : Nat := sunMask% [
  "g10/bg16/bg11/bffeffeeeffffffbffffffffebfffffffafffeg24/eg20/bg28/eg24/bfffefffffeg17/",
  "eeg41/bbffbg38/bg50/7g14/7ff7fffff7ff7f7fffffffff7g11/7g49/76g18/7ffff7g18/bg11/7ffff7",
  "g18/7ffff77g41/6fefb3bfbf7f6fff7g17/3fffffff6fffbfafbg16/ef7f6g49/effeg53/eg14/7ff7677",
  "g15/eff7fe6ffffff777e66g20/7ff7f67f6f7g11/7ffff7feg38/bf7fffff3ffffb7fff6effffff3fffff",
  "3fag11/af2g31/7f77ffffffffbg14/bfb7f7ff33ff3f37ff7g20/bfffff3bffff3g20/7f7g16/7eg14/ef",
  "baffeffefff33g21/e73fff6g11/7g18/7g18/bffffbg14/ebfffffffbbg31/eaffffeg21/efffffff6g10",
  "/eg17/eg12/6ffeg32/6g16/76ffff6fffffffeffffffffbebffbg13/afbffbbg10/eefffffffffbffffff",
  "ffbffffbfeg34/efeg11/bbg20/bffbffefeeefffffffbfbfffffefffffffffbbbg40/7ff7f77f7f7fffff",
  "fffeefe777ff7g30/7e6ff76f6fff6g15/77g131/ebbfffbffffffffbbfbfbbffbffffffefffeeffffffbf",
  "bfffffffffbfeffbfbefeg19/efffeeg114/7ff7fffffffffbg13/ag26/bffff7g12/3bff3g32/e6eg10/7",
  "g11/eg17/77g16/e67g15/7g27/66g11/3ff77g36/3fbbf73fbf3ffefff7ffbg15/7ff7f7fefff6ffffff7",
  "ff7g26/6fffff3fffff6g11/3ff3g14/3fffff2g17/6g23/bbbbg16/efeefbbfbbefeffeg14/efbfbfeg42",
  "/eg10/77g16/6fag21/77ffff66g10/6f6fff7g11/777g13/eeg26/bfffefefffbfffffff7fffffffffbg1",
  "1/2fffffefag31/effeg25/bg12/6ffee7g15/eg45/7fffffffff77ff77g19/7fffff77ff77g24/77g19/7",
  "77f7fff7ffffff7777fff7fff6g14/bfbbf76ff6ffffff77g16/bfefbf3fffff777feg13/7f77g21/7ffbf",
  "f7f7f7g10/bbg14/77f7g20/6g24/7f7g12/"]

/-- Packed bitset 5 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask5 : Nat := sunMask% [
  "fefffefffbbffbg13/bfefbfbbffafafeeefeeeffffffbfffffbffebeffffffabffaffffbag13/befffeff",
  "ffff6676fef7f7g20/6f7ff76e7fff767ffeg24/7f7ffffffeg14/7676g17/bg21/bbbfbg24/bffffbffff",
  "ffbbbg21/bffbfbg16/33fffbf7ffffffffbbfbff3f33ff3bf3ff7f7fffffffff3fffffffb3g14/bg18/bb",
  "3ffffff7fffffffff32g14/eefe6bba226eaa326eef6fffffffbffbg14/3bbf3ffffe6fffffff6feef7g26",
  "/b3f3g12/e7f3bfeeaf72e6ef7g13/beff33ffffffafffbfefa7ffffffffeffff7feb3f2g15/3ffbbfbg11",
  "/bbff3ffbf6affff76f7effffffff7fbg20/3ff3ffffffff6ff7fffff7eg19/777f7g12/eff7e66fffffff",
  "77e66ffffffff7fffff7f7fffffffff7f7f7g11/7f7ff7feg15/effffbafffffbg10/bb6fefee7fffaf7ff",
  "f6eg14/efffffffff7fef2g31/efeefefffbfabfbffbffffffffbbfbefbafaefaafaeefeg10/bbffffbfff",
  "ffffffbfffffaffag16/bbfbffffff77g24/effeffefeeee67fe77f7g14/7e67feg12/6f6feg15/77g225/",
  "effffffffbabffbg12/bafbfbbbffffefffffeefffffffffbg15/effffbffbg26/eeefffffffbfffbbg10/",
  "eafffffffffafaffefeeefffffffbfbffffeefffffffffbbbfffffbfbfffffffefeeg21/7f77f77f777g12",
  "/77f777eeeefe67f66eg24/6fff7f6ff66fffffffefff77g129/bfabffffbffffffffbffaffbffbeeaffae",
  "ffeeeffffffbfbfffbeaffaffffffffbg26/eg18/7f7f77ffffffffefff6f7f66ffffffeeefefffffff7ff",
  "ff77f7f7fffffff7fff7g20/eff6fffffffeef6fffff3b7bbg13/ag14/eef767ffffffbffff7g12/bbff3f",
  "fff22g25/eeeefffffffff777f7ffffffffeeff6f67776ff6777f77g16/6677g12/6f667g13/7e7f7fffff",
  "ffe6fffefff776b3f3f7g24/77f777ffffff3fb3f73fbf33fffffffaff2g16/6f7g12/7ff7fffff7ff7g17",
  "/7ff6ff6ff3ff6g11/3ff3ff3ff7ffffffff3fffff2g11/6fffff3ff2ffffffffefeffeg20/bbbbefaefaf",
  "bafaaefeefeffffffbfbfffffefbag45/efefff7faffb7g10/bffbffa62affffffffeffeffffffffb7ffff",
  "a6bbffffffffef6fffe6g10/e67g13/eeeg29/2f2feeafff7fff7fffffffbfbg19/ag13/6g17/eefeg25/b",
  "g12/6ffee6g13/efef6g12/2ffaefffffffeffefff7fbb7g15/7f3ffff7g10/bfbg16/77g33/77g10/777f",
  "fff77ffffff7f67fff7f7f6g14/bbbaffffffffbfba77f7feg12/bfffbaffffff7b2g15/7f77g21/7f3b3f",
  "777f7g10/bbf323a2fef3b2ff77f7ffffffffbffffe27f3g14/bbbfffffffff67f7g12/"]

/-- Packed bitset 6 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask6 : Nat := sunMask% [
  "fffffeg27/bfffffefeg18/bffffeffffffafffeffffbg19/effffffeefefeg30/eeg43/eg15/efeg39/bf",
  "ffbg24/bffffbg52/bffffbg23/bg24/bg54/bg19/bfbfbfeeabag39/eg41/bfbg15/bffeeeffag18/bfff",
  "bbffffffafffbfeg18/efffeg21/bg15/bffffeag19/bg20/bffbffffffffefffffffffeg41/eeg61/eg15",
  "/effffbbg20/effeffffag21/eg13/ag31/effefffffffbbg23/effafag36/affag58/efeefeeffeg20/ef",
  "feg268/bbfffbg15/bfbfbg37/effffbffbg41/bg38/bg17/bg17/eg89/eg154/bg23/bg26/effag35/eg4",
  "1/eg82/bfbg41/bg17/bg36/eg30/eg75/effffeg51/bffbfffbbg10/bg16/eg47/efffffbg20/bg11/bff",
  "fffag148/bg20/eeebg26/efbbg26/eeg14/eeg34/eeg16/bg21/eg13/eg17/effeg74/affaffffffffeff",
  "eg25/bg137/bg18/bffffag53/bg50/effbg15/bg10/eg15/"]

/-- Packed bitset 7 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask7 : Nat := sunMask% [
  "feffffffffbg16/bfeg12/effeeeffffffbfffffffffbeffffffafffeffffbg15/efffeffffffeffeg39/e",
  "g37/eg15/eg41/bbffbg29/bffffffffbg43/33fffff7ffffffffbbffff3f33ff3ffbff7f7fffffffff3ff",
  "fffffb3g35/7ffffff7fffffffff72g17/e7fff77g18/bg35/7ffff7g26/b7f3g13/7ffbfffbf73efef7g1",
  "3/bfff33ffffffafffbfefb7g15/ef7f6g19/bfbg11/bbffbfffffbg40/bffbg18/eg20/7ff7g12/eff7f6",
  "6fffffff77f66g14/7f7g30/7feg20/bbfffffbg10/bf7fffff7fffbf7fff6eg14/eg11/ef2g42/bbffffb",
  "fffffffffbfbfffffbfffffbg30/bfffffbffbg52/effeffefeeff77g22/6ffeg33/7g225/effffffffbbb",
  "ffbg13/afbffbbg10/eefffffffffbg15/eg34/eeeg11/bbg26/efeeefffffffbfbfffffefffffffffbfbf",
  "ffffbg34/7ff7g19/77ff77ffffff77f6feg24/6fff7f6ff6g12/7g132/bbffffbffffffffbffbffbffbg1",
  "8/bfbg17/bg59/efffef7f76ffffffeeefefffffff7ffff77f7f7fffffff7g38/7fffffff7bbg13/ag14/e",
  "g11/bffff7g12/bbff3ffff2g27/eeeg10/7ff7ffffffffeeffff7ff7fff7ffff77g34/76g16/7ffffffff",
  "fefffffffff76b3fff7g36/3fbbf73fbf33g27/7f7g12/7ff7ffffffff7g17/7fffff7g17/3ff3g14/3fff",
  "ff2g55/bbbbefaffafbbfbbefeffeffffffbfbfffffefbag56/bg11/bfffffbfag21/bfffffbfbg43/eeg3",
  "0/bfeg11/7fffffffbfbg19/eg31/eefeg25/bg12/6ffeeg31/2ffag37/7ffff7g29/77g33/7g11/777g12",
  "/7f67fff7fff6g14/bfbbg12/77g16/bfffbaffffff7g17/7f7g22/7ffbff777f7g10/bbfffffffff7f3ff",
  "77f7g33/bg26/"]

/-- Packed bitset 8 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask8 : Nat := sunMask% [
  "g27/bfefffbg20/bfffffbffffeg15/bg26/e6f6feg75/eg15/7g41/bbffbg63/bfbg16/bbg14/bffbffff",
  "ffff3ffbg14/3fffffffbbg33/bbbg17/bg14/effeeffe6fffbf3bg12/bffbg23/e7g39/bbfbg13/7f3fff",
  "fbffbg18/bfff3bg12/eff7g16/b3fbg19/bfbg15/bfffffbg40/bffbg55/eff7f6eg20/7fffff7f7g27/7",
  "g25/bbfffffbg10/bfefefeeffffbg21/eg45/efeefefffffbbfbg11/bbfbefbffaffbffbg14/bbffffbg1",
  "5/affag16/bbfbfffffff7g30/efeeff77g22/6ffeg33/7g234/bbbffbg13/afbfbfbg73/eeg11/bbg21/b",
  "g16/bfbfffffeg52/7ff7g216/bg14/bffbffbffbffbg21/bfaffbg68/efffff7f7eg26/7f7g35/7g10/7f",
  "fffffffbbg13/bg26/bg54/eg24/eg55/7g17/7fffffffeg11/bbfbg40/bbffbfbf3bg45/7g29/6fffff7g",
  "38/ag29/effffeg20/bbbbefaefafbbfbbg12/bfbfffffefbag56/bg11/bffbffffebg20/bfffffbfbg43/",
  "eeg32/7g19/bg53/eefeg25/bg48/affag136/67g22/bbbbffffffffbfbbg18/bfffbag26/7g123/"]

/-- Packed bitset 9 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask9 : Nat := sunMask% [
  "51f911fffffff0f810fffffff0f80044f90060f800e5fc4440ff414cf80041f80055f95151fd11ffffff50",
  "fd2540fc51c8fc8840ff90e27aafffffffc05abfd85bdfe2faafd45feff2fa8ff55eefc05acffffb9fc35a",
  "8ff15bdfd9fb9fe67aafc0feefd15fdfc8de8ff65edfcf4800g12/c04a4842f80451591160f800cd4cc440",
  "484159f931494900737f73df5911444820444c25404871ffffff444cc4404803ffffff404811c04e4940f8",
  "0540490160fa43c54cc540484f49f801c54c45515f59g12/404c2740485bc8cc8940f881524920fffffff8",
  "4930c04b7844fd74504d60eff9g14/48f924434921715971g12/404d244059f3c8cda84049a0c06902ffff",
  "ff406812f17b5b50fa0240690360f806cd6c46517973fffffff1682251795b517d33446a2ac8ecae406a53",
  "caec8f406882cf4840ffffffcf6818effb4acff800cf69f4fff900cf4d44cf4841cff801cf4801df5951df",
  "5951cf492fcf4cf4df5971cfcec8cf4880g12/4f48f0c05a4a40f800f04900f0f800c54c44e8c8c958f800",
  "4148005159f151d911444ce4606ca4405851eaeeaa404880445c44ffffff444c54e46e4cdcfccf555d55ff",
  "ffffd74c44444c45fcfc446f6e6655fd55g12/644d64444c55ccccfcf55dd55f5911ffffff515f91d15b59",
  "ffffff777b3373fb33d55d55d9d9f9f9f91f5f5d55515955d1595f55fd31515d35755951d9fd99737bg14/",
  "50483af04a6850f80870c908f0f8f8f54c4d5048c9ffffff51482cffffffd1f91d7548f8515d3dd04f59d8",
  "ce8850c89840f8fcffffff4f4814c04a4c48ff844f494f60f824ffffff415a4548fc844148065f595fffff",
  "ffecc8fc404c24404855d9df9d4668f4f14c00fffffff1485ffffffff1f900f95d00f1fa00fdfccfff4841",
  "f9f802f36a22f37b73f1d911f748a0fdccecf14851f9fc88f54fc4515911ffffffc8c898ffffff40f81040",
  "4900f1f911c54d44404841effaaa414802515b7151d91544696c414c24605851ffffffc048805fd9f1ffff",
  "ff51d971d1db7d51f93ff1d93171fb3fdfdd757ff97f59f931d1df7151d97171d93155d931f1ddb551dff1",
  "d9ddb951d9b1c8caeaffffffc8cab8d8cacac8fae8d8cbb8g12/c8cfcbfffffffbcf88d9dbd9d9db99cecf",
  "aac8ceacf9dbd9f8ce88c8cbcg109/ca7f40ffffffc87c1fcf6ef8c8fc20e86df0ffffffcd6cfdcc6c41ea",
  "fe62fffffff97d5fd9fdf1ce6c64cf6c24ecec59eaeeaac8ed80g108/48481fffffff4848ffeafa6f48f80",
  "f484b0f6cf80fffffff4d4c4fc8f8ff49492f5fff5f59591fcc4f2f484d2f4848dfc8cf8fffffffc8c889f",
  "fffffc8c8b9c8cac9c9f9cbffffffeffccdcdcccdffffffcaf889cfcccdd9f9d9d9db99ccc8a9cfccadeaf",
  "afbd8ef99c8d899736a2fffffff726a3af26a6afafaaaf36b22fffa22ffffff737b73fafabf736a22ff7b7",
  "3737bf776eaff76fe66726a73faeeab726bf2cf7908ffffff4f6d9ccfff584ff9284fef286ff908cfed4cd",
  "fe9e94ff908ff793f5fff5d5ff9194f692a6f6dafffe9dbcfefdf5ff9cc51dff3ffffff40c890c0cbc840f",
  "9805fddddffffffc5ccc562eae3ffffff41c880fffffff5ddd554cca0ffffff40c8d1g12/404848ffffff4",
  "058d8c44a4859f95940496864f849c74c4dc8ccd948f8fa636a6a5159d9f55d7d44486c515dffc04f59ccc",
  "cdf4948ecc07f20fffffff46f10cfff4840ff48446f446fff01c56f4c517f414fff2841fff0717f71517ff",
  "1446f20446f24506f55ffffff466fc45f48f2ffffff484812d06af851f91140590060f8f0c54c444058416",
  "afa324d4c4451595151591544482040fc34404853effeaa6048c051fb13ffffff51f991d1fb5ffbfbbbfff",
  "fff71ff11ddfd7551ff517ffb115ff91151fff151fdf1fffb3351fd755fffd1d9fd9971f991515911fffff",
  "f51d911d55b5951f915f15911ffffffd55f7dd9d9f9d9f99f5159f1555d55555d5d5f59b1ffffffd15951d",
  "bdd9b55f991g18/c04a5845fa10406b1864fe54c54f54626b73f8fa11ffffffd55bdf515b11454a32544e7",
  "4404f51ccce98504fb1"]

/-- Packed bitset 10 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask10 : Nat := sunMask% [
  "51f911fffffff0f810fffffff0f80040f90060f800c5fc4440ff4148f80041f80051f95151f911ffffff40",
  "fd2540f851c8fc8840ff90e27aafffffffc05a9fc05adfe2faafc45fcff0fa8fc55ecfc05acffffb9fc15a",
  "8fd15bdfd15b9fe67aafc0feafd15fdfc8de8ff45edf4f4800g12/c04a4840f80051591160f800c54c4440",
  "484159f911414900737b735f5911444820404c25404851ffffff444cc4404801ffffff404811c04a4940f8",
  "0140490160f801c54c4540484f48f801454c45515f51g12/404c25404851c8cc8940f881404920fffffff0",
  "4930c04b7844fd74404920eff9g14/48f920414921515971g12/404d244049f1c8cda84049a0406802ffff",
  "ff406812f17b5b40f80240690360f802c56c46517953fffffff16802517953517913446822c8ecae406853",
  "c8ec8f406882cf4800ffffffcf4810cffa48cff800cf49f0fff800cf4c44cf4841cff801cf4801df5951df",
  "5911cf492fcf4cf4df5951cfcc88cf4880g12/4f48f0c04a4840f800f04900f0f800c54c44c8c8c948f800",
  "4148005159f1515911444c64404c24404851eaeeaa404880444c44ffffff444c54c44e4cccfccf555d55ff",
  "ffffc54c44444c45fcfc446f6e6655fd55g12/444d64444c55ccccfcf55dd55f5911ffffff515f11d15b59",
  "ffffff737b3373fb33d55d55d9d9d9f9f91f5f5d5551595151591f55f931515d35515951d9dd99737bbg13",
  "/504818f04a4850f808504908f0f8f8d54c4d504849ffffff514808ffffff51f9195448f8515d3d504f59d",
  "8cc8850489840f8f4ffffff4f4814c04a4c40ff044f490f60f804ffffff40484548f8044148045f595ffff",
  "fffccc8fc404c24404855d9df9d4048f4f14800fffffff1481ffffffff1f800f14900f1f800fdfccfff484",
  "1f9f800f36a22f37b73f15911f54820fdccecf14851f9fc88f54fc4515911ffffffc8c898ffffff40f8104",
  "04900f1f911c54c44404841effaaa414800515951515911444920404c24404851ffffff4048805fd9f1fff",
  "fff51d931d1db7951f93ff1d93171f93fdfdd755fd97f59f93151df3151d97151d93155d931f1dd3551df7",
  "1d9ddb951d9b1c8ca88ffffffc8ca98c8cac8c8fa88c8cb98g12/c8cfc9fffffff9cf88d9dbd9d9db99ccc",
  "fa8c8ceacf9dbd9f8ce88c8cb8g109/c86f00ffffffc86c1fcf6ef8c8fc00c86df0ffffffcd6cf5c86c41e",
  "afe22fffffff97d5fd9fdf1cc6c64cf6c24c86c51eaeeaac86d80g108/48481fffffff4848ffeafa6f48f8",
  "0f48490f68f80fffffff4c4c4fc8f8ff49490f5fff5f59591f4c4f2f484d2f48485fc8cf8fffffffc8c889",
  "ffffffc8c899c8cac9c8f889ffffffeffccdcdcccdffffffc8f889cdcccdd9f9d9d9d999ccc8a9cfccadea",
  "eafbc8cf99c8c899726a2fffffff726a32f26a6afafaaa726b22fffa22ffffff737b73fafabf736a227f7b",
  "73737bf3766aff76fe66726a73faeeab726bf24f6908ffffff4f6918cffb584ff9084f6f086ff908cf6d4c",
  "cfe9c94ff908ff791f5fff5d5f79194f69284f6d2fffe9d9cfefdf4ff98851dff1ffffff40c890c0cac840",
  "f8805fddd5ffffffc5ccc562eae3ffffff41c880fffffff5ddd544c8a0ffffff40c8d1g12/404848ffffff",
  "404858c04a4851f95940494860f849c54c4dc8c8d948f8f8636a6a515959f55d5d444868515dff404f59cc",
  "ccdf4048c8406f00fffffff06f10cfff4840ff00446f446fff01c56f44406f414fff0041fff0517f51517f",
  "f1446f20406f24406f51ffffff446fc44f48f0ffffff404810c04af851f91140490060f8f0c54c44404841",
  "6afa32454c4451595151591144482040fc34404851effeaa40488051f911ffffff51f911d1fb5ffbfbbbff",
  "ffff71ff11d5fd5551ff515ff9115ff91151fff151f9f17ffb3351fd355fff51d9fd9951f991515911ffff",
  "ff515911d15b5951f911f15911ffffffd55f55d9d9d9d9f99f5159f1555d55555d555f5931ffffff515951",
  "d9dd9951f991g18/c04a5840fa10404b1064fe54c54f54626b73f8fa11ffffff515b5f515b11444a30444e",
  "74404f51c8ce98404f91"]

/-- Packed bitset 11 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask11 : Nat := sunMask% [
  "g25/8ff104cff01eafafaedffc4ffffff4cff0dg24/7cffffffff7fd8fda8fffffffffbg15/ddbffeeffff",
  "fcdffffefaffffdfffcg11/cfdfffffdbg14/ecfeffffffffecg10/eg23/6fff66715f31eff888cddfecg1",
  "2/495dg14/66ff22g42/eeefff76ff67666f6feffeffe76fef7fffff6ffe67e76e6f777g21/7f7f7feeffe",
  "ffffffffeff2g14/afffa77ff777efff6g18/7bff3773ff3f77ff77g18/7ffff7g13/cg17/17fffffffff6",
  "86f13e8ff9eedffd67ffdf3fffffff36f3f717d5bfffffffdeffaefecfffffffffaedffffffffcffd4g13/",
  "effbfacfff20cffff4ffff88dfffc4cffdf5fff9f5cffdcfdffbf9ffffffcfff2fcffdffdffd77dfffe8g2",
  "5/ddfff47ff54f54f4g13/effcfdg12/555df5ffffff6f6fe67f7fff5ffdd5g12/cefccg14/77fffdcffcf",
  "577fd7ffffffff6fef4ffcf7fcfc4f6f6eg20/6c6dg20/5f7g15/d7fbfbffffff777ff3fffbfbd55ff7dff",
  "bfff9fbffff5fff515bffffffff5dfff3ffffffffdff7d9g30/4af8ffffaaffcf4cfff8faff4fcd5ff8fff",
  "fffff5f4c2g13/7f4ff9ffffffdfdfddffffafffffff4cg17/3fbffffffff6f4f4feafaecffffff4ffff74",
  "8ff87614e0f7f5b5fffffffeeffff4c4eff7f7f77f9dfbdffffffffee6g23/66ffff66ffffeeffffeffffe",
  "fffffeeff7ee6ff7ff7ffffffff7effffffeffffff7fffffeefffffffffbbg19/eaffbfc8df89ffffffeff",
  "fefeffafffffaafebeebfd9dbf9ffffffcceffdcdcdffffddfdg12/7g17/d9fbfd59ff3ffdfffff9fbffdf",
  "fff57ff9ff5bfff5ddff7f5bf971ffffff5dff31fdfdff5ffff5d9fdb9ffffffeccag14/d8cbfae8ffe8f9",
  "dfbbg12/cffffbfffffffbcfcffbfbfbffffffcecfaaccceffffdfddfaefabg114/df7fcg13/cf6ef8d9ff",
  "b9e86ff8ffffffcffffdcffcf9eafeeffffffff97ddfffffffce6feccf6cffffffddeeefeeg114/5df91g1",
  "3/effeffe8ffff6a6f2fecfcdfffffff6ffeffc8f8ff6b6f2g13/cc4f2f5d5dffdfdddg124/eeg14/7fbfb",
  "fffffffbffag16/bf3fbfabff3ff3fffff77fffffff6fffffffefffffffffaffbbffffffdf790g23/286fe",
  "f2aefff8aefefccdff9f94ff90fff7f3g13/4f6faa6f6g39/eecffeffffffffdfdfffffffefcfdfeffafbf",
  "fffffffce8g44/d48g14/c5caffd9ffffc54f6fedf8ffffffffcffcffc9ffffe36effd1f9dfffffffc5ff6",
  "fdd5dffdf5f5fcdcdfffffffffc7f2g13/cffffccdff4ccc6f44efffcdff6ffefffff5cfff2dffffffff7f",
  "7ffffffffcffa4cfefffdf7f55g12/7f7ag15/37bfb73ffb363ffe3effafbef6fe77ffbf36bfab76f6eeff",
  "37bf3ffffff777fb76ffeff7f7ff7g16/7g14/7g20/dfddfff55ffff57fff5ffffddf5ffff5g10/77fffff",
  "f5fffd5ddfdfdffffffff5fbg13/d75fff5fffbdf35fb1fffffff75fffdffdfbffffffdbfdff575df7ffff",
  "ffdfdff9g12/dbddbbg24/cf5ff8c5ff1f406f1aecfedcffffff6ffbf3f8fa55ffffffdf5bdfffffff454f",
  "325c4effff5fd5cccfffffffff"]

/-- Packed bitset 12 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask12 : Nat := sunMask% [
  "g25/8ff104cff01eafafaedffc4ffffff4cff0dg24/7cffff7fff7fd8fda8fffffffffbg15/ddbffeeffff",
  "fcdffffefaffffdfffcg11/cfdfffffdbg14/ecfeffffffffecg10/eg23/6fff66715f31eff888cddfecg1",
  "2/495dg14/66ff22g42/eeefff76ff67666f6feffeffe76fef7fffff6ffe67e76e6f777g21/7f7f7feeffe",
  "ffffffffeff2g14/afffa77ff7776fff6g18/7bff3773ff3f77ff77g18/7ffff7g13/cg17/17fffffffff6",
  "86f13e8ff9eedffd67ffdf3fffffff36f3f717d5bfffffffdeffaefecfffffffffaedffffffffcffd4g13/",
  "effbfacfff20cffff4ffff88dfffc4cffdf5fff9f5cffdcfdffbf9ffffffcfff2fcffdffdffd77dfffe8g2",
  "5/ddfff47ff54f54f4g13/effcfdg12/555df5ffffff6f6fe67f7fff5ffdd5g12/cefccg14/77fffdcffcf",
  "577fd7ffffffff6fef4ffcf7fcfc4f6f6eg20/6c6dg20/5f7g15/d7fbfbffffff777ff3fffbfbd55ff7dff",
  "bfff9fbffff5fff515bffffffff5dfff3ffffffffdff7d9g30/4af8ffffaa7fcf4cfff8faff4fcd5ff8fff",
  "fffff5f4c2g13/7f4ff9ffffffdfdfddffffafffffff4cg17/3fbffffffff6f4f4feafaecffffff4ffff74",
  "8ff87614e0f7f5b5fffffffeeffff4c4eff7f7f77f9dfbdffffffffee6g23/66ffff66ffffeeffffeffffe",
  "fffffeeff7ee6ff7ff7ffffffff7effffffeffffff7fffffeefffffffffbbg19/eaffbfc8df89ffffffeff",
  "fefeffafffffaafebeebfd9dbf9ffffffcceffdcdcdffffddfdg12/7g17/d9fbfd59ff3ffdfffff9fbffdf",
  "fff57ff9ff5bfff5ddff7f5bf971ffffff5dff31fdfdff5ffff5d9fdb9ffffffeccag14/d8cbfae8ffe8f9",
  "dfbbg12/cffffbfffffffbcfcffbfbfbffffffcecfaaccceffffdfddfaefabg114/df7fcg13/cf6ef8d9ff",
  "b9e86ff8ffffffcffffdcffcf9eafeeffffffff97ddfffffffce6feccf6cffffffddeeefeeg114/5df91g1",
  "3/effeffe8ffff6a6f2fecfcdfffffff6ffeffc8f8ff6b6f2g13/cc4f2f5d5dffdfdddg124/eeg14/7fbfb",
  "fffffffbffag16/bf3fbfabff3ff3fffff77fffffff6fffffffefffffffffaffbbffffffdf790g23/286fe",
  "f2aefff8aefefccdff9f94ff90fff7f3g13/4f6faa6f6g39/eecffeffffffffdfdfffffffefcfdfeffafbf",
  "fffffffce8g44/d48g14/c5caffd9ffffc54f6fedf8ffffffffcffcffc9ffffe36effd1f9dfffffffc5ff6",
  "fdd5dffdf5f5fcdcdfffffffffc7f2g13/cffffccdff4ccc6f44efffcdff6ffefffff5cfff2dffffffff7f",
  "7ffffffffcffa4cfefffdf7f55g12/7f7ag15/37bfb73ffb363ffe3effafbef6fe77ffbf36bfab76f6eef7",
  "37bf3ffffff777fb76ffeff7f7ff7g12/7fff7g14/7g20/dfddfff55ffff57fff5ffffddf5ffff5g10/77f",
  "fffff5fffd5ddfdfdffffffff5fbg13/d75fff5fffbdf35fb1fffffff75fffdffdfbffffffdbfdff575df7",
  "ffffffdfdff9g12/dbddbbg24/cf5ff845ff1f406f1aecfedcffffff6ffbf3f8fa55ffffffdf5bdfffffff",
  "454f325c4effff5fd5cccfffffffff"]

/-- Packed bitset 13 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask13 : Nat := sunMask% [
  "g25/affbfffffffeafafeeffffeffffffeeff2g35/7ffaffaefffffffffbg20/eeg11/eg31/bg62/7ffff7",
  "fbfffffffbg20/7f7g15/77fff7g44/effffffff7ffeffffffefff76g13/67f7ffffff7g25/7ffeffeffff",
  "ffffeff6g18/b77fff7g28/bf7fffbf7ffff7g18/7ffff7g13/eg28/eaefbbeaffbfeg19/6fbfff7ffbg12",
  "/eg12/aeg13/eg18/affffbag10/aag15/bg11/bfbg28/eeg30/effffeffeg33/7f7ff7ffffffff7ffffff",
  "fff7ffff7g13/effeg20/eg18/eg10/effef6feg45/7f7g20/bg11/bfffffff77ff7g20/7fffffffff7fff",
  "f7g11/7fbg30/eafaffffbaffeffefffafaffeg17/6fbg15/7ffbg16/bfffffff7g20/bffffffffefffffe",
  "afag14/6affaff3febf7ffbffffffffeeffffeffeffffff7ffbffbfffffffffeeg25/efffffefffffeg19/",
  "7eeg15/7fffffffeg13/efffffffffbbg19/ebffbfebffbfffffffeg14/bafebeebffbfbg14/eg44/bg47/",
  "bg27/bg10/eg19/ebfeeafffeg32/eg15/eeffbeg134/7feg13/efeefafbfffbfafffaffffffeg11/eaffe",
  "ffffffffb7g10/e7ffeeg131/7ffb3g13/effeffeag28/eafbff6bg17/eff3g136/eg17/bfbfffffffbffb",
  "g22/bbff3ffbffffff7g15/efffffffffag12/7b7g23/baefffbfefffffefeffeffffff6ffb3g19/6f7ffa",
  "eg41/efeffeg18/efeg17/efbg45/6ag14/effbffffffffefefffeffag14/ebffffe36efffbfbffffffffe",
  "7g14/7g14/effbg13/efffffeg11/efffffffefffffffffefff3fffffffff7g10/effffeg26/ag17/bffff",
  "ffbbffffffeffaffef6ff7ffffffeffbbf6f6efffffbfbg10/bfeffeff7g21/7g42/7g18/7ffff7g10/77g",
  "11/7g36/7fffbffbffbbfffffff77g16/bffff7f7ff7g59/af7ffbfeaefbag19/aff7fffffffff7bffffff",
  "ff777f33g11/7g12/"]

/-- Packed bitset 14 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask14 : Nat := sunMask% [
  "g29/9fffffdfbfffbfffffdg49/bfffdg144/73fff1ffff99dffffdg12/5g17/7ffff3g136/7g18/bf7fff",
  "77g23/7bff377fffbf7ffff7g23/7g43/bffbbfbffbffffff7g13/7ffbg32/bg14/7g24/5fffff5fffffdf",
  "ffff5g11/5g11/dg10/7g11/7ffffffdg30/dfffdfffffdg31/5ffff7g11/7ffffff5ffff7g16/dg19/dff",
  "fdf57ffd7g22/7f7g70/bfffffff7fff3g30/dg11/dg16/7dbg33/9fffffbfffffdg10/ddg12/5g17/7g11",
  "/dfffddg46/dffffffdg16/9fffffbfffffdg29/bdg35/7g31/7g17/7g53/bfffffbff9g23/bffbffbffbg",
  "10/dfffffdg48/bg29/bg11/bg29/bffbg223/dfffdg18/bfbfffffbfff9ffffffdffffdfffffffbg14/df",
  "ffffffdffffddfffffffffddg120/7fffdg25/7bffbg20/bg26/bg11/dg144/bfffffffbffbg20/bffbff3",
  "ffbffffff7fffffff7g17/bg10/dg40/bg12/dg216/bfffff3fffffbg11/7g14/7g17/7g13/dffffdfffff",
  "ddfffddffffddg12/dfff3dg22/b5ffffffdfff55g35/bg11/3g11/7ffffff7fffb7g11/bffffff7fffbg2",
  "9/7g35/dfdffff5g16/df5ffff5g10/77ffffff5fffd5dffffdg30/dffffdf7fff5fffffff7g22/5g29/dg",
  "34/9f7fffffbff9g20/bff5dg34/d5g12/"]

/-- Packed bitset 15 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask15 : Nat := sunMask% [
  "g29/9fffffdfffbfbg13/efffdg25/eg13/dfcg26/dbfffffffffedg11/dg23/dg67/6fffdffdfff9fdfff",
  "ffcg14/ddg76/eg11/eg64/eff6g18/bf7ff77fefffeg28/bff7ff77g23/7g123/dg17/bffffffag11/9ff",
  "fffdg10/dfffffdg18/bffffdfffffdg34/dfffffffddffdfdg16/dfdg14/5ff5ffffffff7ff7fffffffff",
  "df5g13/efccg15/7ffffeffcfffffdg16/cfffefdcffffeg21/eedg22/7g16/7fbfbg11/bffffffffdffff",
  "ffbg15/7fbg58/7afbffffffffcfdcg10/ddfff8g10/ddg16/5g14/dg44/dfdffffbfdg16/dfffdf9ffffb",
  "dg15/dg14/dfffffffffe6g30/eg15/effffffeffffeeff7ff7ffffffff7fffffffeffffff7fffffeg41/9",
  "g16/affffffeg10/bg16/cg68/5g11/5g10/71g23/5g32/dbfffffffcffffbg47/bfffdffffffffdffffeg",
  "117/7fcg15/7ffbfffffdfefff8g11/dfffcf9ffffefffffffff7fdfffffffff7ffdffecfffffffdg123/d",
  "dg52/dg24/bfffdffffffdg125/eg15/7fbfbg27/bf7g16/77g15/efffffffffeg45/bfffffbg11/dg29/b",
  "g43/eg26/dffffefbfffffffffe8g45/6eg17/eg10/cg34/7g11/7ff7g11/7fffcg10/eg26/7cffefdcfff",
  "ffdg11/7ffff7dffffffff7f7g15/efffffff75g14/7g16/77ffbf7ffb7fffffbffffffff6ff7fffff3fff",
  "ff7ffffeffffffbfffffff77ff7fffeg24/7g14/7g27/5g10/dffffddffffff5g10/77g11/5g31/75fffff",
  "ffbg14/75ffffffdg15/75df7ffffffffdff9g15/dg31/9f7ffffffeffefffffdg13/efffdffffffffdbff",
  "fffffff7dffffecefffffff5fecfffffffff"]

/-- Packed bitset 16 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask16 : Nat := sunMask% [
  "g37/bfbfbfffffefffffffeg45/afffffffffbg17/bg17/bg29/bg17/eg81/bg17/7ff77g68/efeg11/eg4",
  "1/effffffffeff2g14/afffag37/bffbfffff77g23/7g13/eg35/bfffffffff7g13/bffffff7g18/efffff",
  "ffffag33/bg16/bbg27/bfbg10/bg93/7ff7ffffffff7ff7g11/7g13/effeg39/efeffffffffeffeg51/7g",
  "18/bfbg17/bg25/bfbg27/bg31/afag20/6feg16/eg16/7g19/bg44/bfbg21/bffbffffbg24/7ffbffbg10",
  "/eg59/eg15/7fffffffeg66/eg11/eg10/bg75/bg32/7g11/7g14/bg29/bfbfeg194/7feg18/bg31/effef",
  "fffffffbg12/7g138/bbg16/eg33/eg26/bg136/eg17/bfbg46/77g15/efffffffffafffbffffffff7bg37",
  "/bffeffeg32/7g46/efffeg20/eg18/ebg45/6g76/7ff7g26/effbg18/eg34/efffffffff7f7g23/77g31/",
  "bg24/6fe7g15/efffbfffbfffffff77ffffffeg24/7g42/7g23/7g10/77g11/7g55/7g17/bffffff7ff7g2",
  "5/bffbbg114/"]

/-- Packed bitset 17 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask17 : Nat := sunMask% [
  "fffdg13/efffffffbfff9eefdf9fff9f9g13/efafeg15/dfbfffffffafdfdeffffbeafcfcg26/dfdfffffa",
  "ffedg11/dfffeeffcg15/dfdfdfffdg13/dfffdffffffffefeffffcdg26/735df5fff99ccfcffcffffffdb",
  "f9f55b6dffffffffdfdfdg13/4fedffffffffcfeceffeg12/7ff7ffeffffffff7f66g10/76ff7f7fffffff",
  "ef7f76g29/6ffffffefffefffffeffeg15/effaf7ff77766f7g19/7afb2f736fbffbfbfbg18/7f7ff7g12/",
  "eeg12/effeg12/eaefbbeaffbeef7f7673ff73fffffff76g10/bffbbeeeffaefeeg12/bffaeebfcfddcfff",
  "ffffff6f3effff5fffff25cf6df4fffffcdf4f54cff8f5dff8f5df7cffffffffdfdbffffff3fcffcfddf7d",
  "75cfcfeccfe8eg19/df5f7fffff9dff5d1dfffddg10/dddg12/dfd9ffdfdd9f7f7fff7f7dfd5f7d5dfffff",
  "ffffbbfcffccg13/eeff6ffeffcf577dd7ffffffdfff5fcffcdffefe677f6eefdffddg13/6e6dffffeeffc",
  "feffffffdffdfddffffffffdffffbf77ffbg11/bfffbffffffffdff9fbg12/dbf9ffdbd9ffffffffdb5dff",
  "fffdf1dbfdfdg20/6f3aff4f78ffff19ffcd38g10/5ddff8dfffffff5f6dg14/7f4fff5f5dfddfef79ffff",
  "ffdfefbg33/dfdffffbfdfffffffffbdfffff9fffffbffffbdfffffffffdffffffffdffffddffffbdfffbf",
  "ffffeefffffffffef7g11/67fb7ffafbfbbefffffffffa63ffff33f36eaffbfffbfffffff76ffffffeffff",
  "7f7bfbfeaeffffffdfdfdfffffffcfff9g14/bff9ffbffbfcfcfdfcbffcfffffafdfefcffbdfffffffffef",
  "efefdbcfffeg11/cbefaffffdg13/bffdf7dfbfffffbdd33ffffffffdf75fff9fffbffb1fffffffbdff9fb",
  "d9fbffdff1fbddfffffff5ffddbffbffbfceeeffffffffdfeffedeefcffafff9faefb9g12/caffcbg12/db",
  "fbd9fbfffbeeefaaeeeefdffffd9fafeacceefeg109/ceffcfffffffcfff9fefeffbfbffafeafdf8ffffff",
  "cffffdcffcf9fbfffbfffffffffddfdbfdfbeeffeccfedfdefeed9eafeaecaedag111/dddg26/bffbg16/d",
  "fffbfdg15/bffffff5fbffb5fffff7dfffbdfbg10/dg10/efffffeff9fbfffbg11/dfffffdfffffffff8f9",
  "fffcfffbfff9fbfbfbffffffffecfdfffffbfbeffffbfcffffeeg10/ef3ff7fffbfbffabfbeffbfffffeff",
  "fffff3fb77fafabff7eeeg10/bfff6effffefefffffffffaefaffaebffdg34/bffffffdfffffdffffdffff",
  "ffff7g20/bff7ffffffffbffffffdffbg14/6ffff7f6fff9fffffffffdfdfffffff7fff562fef3ffffff77",
  "fcg11/dff76fff1ffffff6ffcf1g14/ccffffffffdfffdeffef6effffff4f4d7cfffdddffffffcffcdfdff",
  "ffe776eefdfddfdffddff67ff6dffffffcf6f5dcfdcffcffcfffeg16/efff7ef6ff7d476f54efff9dfffff",
  "f57ff575fff3c77g16/67ff347e6ffdg30/7fffd7f7fffbf3ff1f73dd53fffdfff7df577bf95f7bfb337ff",
  "ddffbfbfffbdd9f77df777bfdff7ffd53ffffbffbf9g14/5ffff3f7ff7ffffffbg10/dfdfff7557ff53fff",
  "ffffffddfdffff9dfffffffff73ffffff5fffd1dffdfdffffffdfdfdfffffff7ffff3f75fffffff9df75fd",
  "5ffffffd75ffddffdf9g12/dfdddddfdddfffdff9ffffffdffdd9dfddbfdff9g21/effd8f7ff1febef9cee",
  "ffdcffffff6ffb73faff1fffffffffdbffffffffe74fbf7e4efd7f6f51eecebffeefff"]

/-- Packed bitset 18 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask18 : Nat := sunMask% [
  "fffdg13/efffffffbfff9eefdf9fbf9f9g13/efafag13/bfdfbfffffffafdfdeffffbeafcfcg24/dfdfdff",
  "fffaffedg11/dfffceffcg15/dfdfdfff9fffffffdfffffdfffdffffffffefeffffcdg26/535df5fff99cc",
  "fcffcffffff5bf9f55b6dffffffffdfdddg13/4f6df5ffffffcfeceffeg12/7ff7ffeffffffff7f66g10/7",
  "6ff7f7fffffffef7f76g29/6ffffffefffefffffeffeg15/effaf7ff77766f7g19/7afb2f736fbffbfbfbg",
  "18/7f7ff7g12/eeg10/efeffeg12/eaefbbeaffbeef7f7673ff73fffffff76g10/bffbbeeefbaefeefffff",
  "ffffbffbffaeebfcfddcfffffffff6f1effff5fffff05cf6df4fffffccf4f54cff8f5dff8f5df7cfffffff",
  "fdfd9ffffff3fcffcfddf7d75cfcfeccfe8ag19/df5f5fffff9dff5d1dfffddg10/dddg12/dfd9fddfd99f",
  "7f7fff7f7dfd5f7d5dfffffffffbbfcefccg13/e6ff4ffeffcf577d57ffffffdfff5fcffcdffefe677f6ee",
  "fdffddg13/6e6dffffeeffcfeffffffdffdfddffffffffdffffbf77ffbg11/bfffbfbffffffdff9f9g12/d",
  "bd9ffdbd9fff7fff7db5dfdff7df1dbfdfdg20/6f3aff4f78ffff19ffcd18g10/5d5ff8dfffffff5f6dg14",
  "/7f4fff5f5dfddf6f59ffffbfdfefbg33/dfdffffbbdfffffffffbddffff9dffff9fffdbdfffffffffdfff",
  "fffffdffffddffffbdfffbfffffeefffffffff6f7g11/67fb7f32fbfbbafffffffffa63fbff33f36eaffbf",
  "ffbfffffff76ffffffeffff7f73fbfeaeffffffdfdfdfffffffcfff9g14/bff9ffbffbfcfcfdfcbffcffff",
  "fafdfefcffbdfffffffffefefefcbcfffeg11/cbefafffddg13/bffdf7dfbfffffbdd31ffffffffdf75fff",
  "9fffbff31fffffffbdff9fbd9fbffdff1fbddfdfffff1ffddbffbffbfceeeffffffffcfeffedeefcffafff",
  "9daefb9g12/caffcbg12/dbfbd9fbfbfbeeefaacaeefdffffd9fafeacceefeg109/ceffcfffffffcfff9fe",
  "feffbfaffabeafdf8ffffffcffffdcffcf9fbfffbfffffffffddfdbfdfbeeffeccfedfdefecd9eafeaecae",
  "dag111/dddfffffffff7g10/bfffffb7fbg16/ddffbfdg15/bfdffff5fbffb5dffff7dfffbdfbg10/dg10/",
  "efffffeff9fbfffbg11/dfffffdfffffffbf8f9fffcfffbfff9fbfbfbfffffdffecfdfffffbfbeffffbf8f",
  "fffeeg10/ef3ff7ff7bfaffabfbefbbfffffefffffff3fb73fafabff7eeeg10/bfff6effffefefffffffff",
  "aefaffaebffdg11/dfffffdg16/bffffffdfffffdffffdffffffff7g20/bff7ffffffffbffffffdffbg14/",
  "6ffff3f6fff9ffffff7ffdfdfffffff7fff562fef3ffffff73fcg11/dff76fff1ffffff6ffcf1g14/ccfff",
  "fffffcfffdeff6f6effffff4f4d7cfffdddffffffcffcdd5ffffe776eefdfddddffddff67ff6dffffffcf6",
  "f5dcfdcffcffcfffeg16/efff7ef6ff5d466f54efff9dffffff57ff555fff3c57g16/67ff344e6ffdg30/7",
  "fff57f7fffbf3ff1373dd13fffdfff7df5773f95f7bfb337ffddffbfbfbfbd99f77df777bfdff7ffd53fff",
  "fbffbf9g14/5fffd3f7ff7ffffffbg10/dfdfff7557ff51fffffffffddfdffff9dffdffffff73ffffff5ff",
  "fd1dffdfdffffffdfdfdfffffff5ffff3d75fdfffff95f75dd5ffffffd75ffddff9f9g12/dfdddddfdddff",
  "fdff9ffffffdffdd9dfddbfdff9bg20/6ff58f7ff1febef98eeffdcffffff6ffb73faff1fffffffffdbfff",
  "fffff674f3f7e4efd6f6f51eecebdfaefff"]

/-- Packed bitset 19 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask19 : Nat := sunMask% [
  "g35/dfffff9g35/bg19/bg62/dg17/dg67/73fff5ffff9ddffffdg12/5g11/dfffdg13/dg34/7g11/7f7g1",
  "1/7fffff7fffffffff7f7g69/bffffff7g23/7bff3f7g34/7g43/bffbbfbffbffffff777ff77fffffff7g1",
  "1/bfffbfffffbg16/bg23/3g11/7g53/7g11/7g41/dfffffdfffffdg11/dg13/dfffffdfff9g13/dfffdg4",
  "3/57ffd7g12/dfffdfffff7f7g35/dg11/dg11/dffffbfffffbg11/bg12/dg17/dbfffffbg22/dg27/7fff",
  "fffdg11/dg10/dddg11/5g17/7g15/7g47/dffffffdg10/dfffff9fffffbfffffdg30/dg34/77fbfffbfff",
  "fbg11/77ffff3ff3ffbg14/7g14/7ffbffbg38/bff9g23/bffffffffbg65/bfffffbg23/bfffdfffffffbf",
  "ffdfbg21/dffffbg443/dg26/bffbg20/bg183/bfffffffbfffbg13/7ff77fffffff7g17/7g17/bffbg55/",
  "dffffdg66/7ffff7fffffbg11/dfffffff7fff57ffff7fffffff7g16/77fff3g11/7g94/7g11/7g41/7f7f",
  "ffdfffffdfffffff5fffdf5fff3f7g21/bg41/dffffffbffff5fffffd3g12/7fff5f7fff37g16/dfffff77",
  "g10/dfffffbg24/7g22/dffffff5ffffdg11/dffffffdg10/77g10/d5g12/dg11/7ffff3g11/df7fff5fff",
  "ffff7fffddg17/dffffddg10/9g12/dg39/dffbff9dg19/bff9g36/dg12/"]

/-- Packed bitset 20 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask20 : Nat := sunMask% [
  "g35/dfffff9g35/bg19/bg32/dg29/dg17/dg77/dddffffdg11/7g12/dfffdg48/7g11/7g29/7g71/bffff",
  "ff77g23/bff3g80/bfffbg10/7777ff77fffffff7g11/bfffbg46/3g11/7g17/7g47/7g31/dfffffffffdf",
  "ffff5fffffdg11/dg13/dfffffdg17/dg47/57ffd7g12/dfffdfffff777fffffdfffdg25/dg28/bfffffbg",
  "11/bg37/bg27/dg22/7ffffffdg10/7dg10/dddg11/5g17/7g15/7g54/dg10/dfffffbg11/dg30/dg35/7f",
  "bfffbffffbg12/7ffffbff3g17/7g17/bffbg150/bg41/bg22/bg443/dg26/bffbg20/bg41/bffbg30/dfb",
  "fffbg11/dfffffdg23/9g25/bg59/7ff77fffffff7g17/7g20/bg49/dfffffdffffdg66/7ffff7fffff9g1",
  "1/dfffffff7fff577fff7ffffff77g16/77fff1g54/7fff7dfffffdg18/7g10/dffffff7fff7g11/7g38/7",
  "ff7f77ff5fffff9g11/df7fff3f77g16/77ff3g41/dffffffbffff5f7fff53g12/7fff5f7fff37g16/9fff",
  "ff77g16/bg24/7g22/dfffff75ffffdg18/dg10/77g24/dfffdg12/bg16/ddffffffdffffddffffdg12/df",
  "ffddg18/dg45/dffbff9dg19/bffbg41/bfffffff"]

/-- Packed bitset 21 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask21 : Nat := sunMask% [
  "g17/eg12/eefff9fffff9g13/efffeg17/bg12/efffffeeg41/eg16/efffdg17/dg79/effffcg12/7g15/d",
  "g62/eg99/bffffff77ff7g20/eff2ff7fffffffffbg174/eg15/dfeg35/eg11/eg39/dfffff9fffffdg11/",
  "dg23/bfffffff7fffffffff7g11/bg19/eeffffffffef77ffdg13/efffdffeff677fffffffffdg60/bg11/",
  "bg65/dg22/7ffffffdg10/7cg10/5dffffdfffffff7g17/7fffff7g64/dg10/dfffffbg11/dg30/dg35/7f",
  "ffffaffffbeg10/e7ffffb3f7g17/7g20/eg150/bg11/dg29/bg28/bg467/bg204/bffffebfffffbg17/7f",
  "eg29/eg11/effeg60/dg66/6ffff7fefff9g11/dfffffff7fff57ffff3ffffff77g16/77g10/eg33/deg16",
  "/7dffffddg10/dg37/efff7fefffffeg30/6ff7f67ff5fefffdg13/7fff3f77g16/77ff3ffeg38/dffffff",
  "bf7ff5f77ff5bg12/7fffdfffff3g17/9fffff77g10/7g25/7ffff3g11/bg10/dfffff757fffdbg17/9g10",
  "/77g36/7ffff3g35/9g29/dg49/7ff5fffff9dffffddg37/7ffbg25/"]

/-- Packed bitset 22 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask22 : Nat := sunMask% [
  "g17/eg11/9effff9fff9f9g13/efffeg25/efdffefffffeffffeg26/dg10/edg11/dfffeg21/dg69/dffdf",
  "ff9fccfdffcffffffdff9fd5f7dg75/eeg11/eg12/eg73/bfffffffeeg24/b3ff77fbg179/7feg15/dfeff",
  "bfffffbg26/efffffffff7g33/dfffffffddffdf9dffffdg10/dfdg12/dfd9ffffffff7f7fff7f7fff5ffd",
  "fdg30/eefffffeffcfdfffdg13/cffcfffefe677f7eefdffddg13/6e6dg32/dffffff77ffbg11/bfffbfff",
  "fffffdffbg17/bg25/7dg27/7aff5ff9ffffffffcffcg10/dddff8ffffffff5f7dg14/7f7fffffffffdfff",
  "fdg44/dfdffffbfdfffffffffbffffff9fffffbffffbdg24/dfffffdg35/7fffffaffffbefffffffffafbf",
  "fffbff77eag14/77ffffffeg12/eg19/cfffdg17/9fffffffffdfffefffffffffbg25/dfcg53/dg14/5fff",
  "bfffffff5g26/ddfffffff5ffddg20/dffffefffffffefffdfeffbg13/dg33/bfeeeefffffffdfeffecg12",
  "6/cfffdfeffffbffffefeefff8g12/cffcf9g16/dg12/dcfedffeffffdg154/bg22/dg24/bfff5ffffffdg",
  "138/7ffffffbg11/bg15/bf7fffabg28/efffffffffeg45/bg12/dffffdg73/eg31/efbfffffffffcg26/e",
  "ffeg26/dfffdg13/cfcg15/dg17/dg23/cfff7fcfdg27/efffffffff7dcfefdceffffdg11/75fff3cg25/e",
  "6g37/dff7fffbf7ff5ffffffbffffffffdfd77fffff7fff3f7fffdg13/77ff777fffff7fff77g24/5ffff7",
  "f7g20/dfdffff55g14/ddfdffffdg10/77ffffff5ffff5dffdfdg18/7ffff3f77g23/5fffdffdg31/9g12/",
  "dffdg31/9f7ffffefefbefeffdcg13/eff5fffffffffdbfffffffff77fbf7e4effffffffeecfffffffff"]

/-- Packed bitset 23 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask23 : Nat := sunMask% [
  "g29/dfffff8fff9f9g17/cfffffffffbfbfffdfdg17/9fffcfcg26/dbg10/dg17/dag10/de9g40/edg40/d",
  "g17/9fdffddg10/5dd5g15/8fdfffffffffccg18/bffdffffffffdffcffffffbfbffefffffd8fffff8f9ff",
  "ddg31/bfffffffff8g22/7bffffff7dffeffdg27/dafff7b7bg14/efbffff9ffffefeeg135/bffffffcg10",
  "/bbfffffcffffafffffafffffeg18/bg10/bg11/ecg21/5fffffff77ff5ff9fffddfffffffffddfdfff999",
  "ffffbfff7bf3ffff75ff7ff7ffffbffff971fffffffff99g129/7ffbg11/bfffbbbffffddffd9g12/dffff",
  "b77ff5f5fffff7fffdf3ffffd75fffdfdg22/7ffffbf9ffffffffcffcg10/cdffebfbffffffffddeg10/d5",
  "dg10/3ffffff9ffffffffef9g18/7g14/5g17/5bf5ffffb7ffdf9fff7b7g17/3ffffbfdfffffdfffbg31/7",
  "ff5ff8ffff9dffffffff78f1ffff82fffeafff7ff3ffffffff7g12/8f9fffeedffffcg18/ag17/8ffff99f",
  "fefccffeffdffffbeg16/ddg10/bffffffdffffffffef8g29/7fffdffdg11/5fffbfffff9f5g14/ddf5fff",
  "fffffdfbffffff5ffddfffff9bg18/eg11/dfffffcg40/dfffffbfffefbffffffdffffecg142/effffff8g",
  "14/ecf9g29/dffefbffffff9fffffffffd8g166/dg18/dfffffbfffdfbffffdg138/7afffbfbffffefffff",
  "fbg15/bf7fffabg11/77fffff7g10/7g10/eeffffbg37/bg15/dfdg29/bfffffffff9fbfffffffffdg19/2",
  "g10/e7g16/c7fffef3fffffffffc8g11/d7g15/cf3g29/eg10/ddff4ffcfffffdffeffdg20/7fffff5f7dg",
  "16/7fffceffffeeg18/72fffffbffff4dff6ffcfffff9g11/1ffff38ffffffff7f7bffffffff7f33ffefbf",
  "ffff75g35/9fffffdfffff9fffffdffffddffdfffffff3fffdfdffffffbffff5fffff75ffff3fffff73g10",
  "/dg22/bg18/dffffff5fffffbffffd5fffddffffff7fffdffffff73ffff7ffffff1g28/73ff7ffbg20/7ff",
  "fffdffdg14/7f77ff5f7fff7ff1g47/9ffffffffeffeffffddffefdcfffffffffa51ffffffff7bffff7f77",
  "ff7f3g16/efeffefff"]

/-- Packed bitset 24 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask24 : Nat := sunMask% [
  "g29/dfffff9fffbfbg17/eg35/9fffffeg26/dbg28/dg54/eg59/dfdffddg41/ceg33/effffffbfbffefff",
  "fffeg43/bfffffffffeg34/eg60/bg143/bffffffeg10/bffffffcffffag11/eg18/bg10/bg34/dg11/dff",
  "9g14/ddg17/bfbffffffff7ff7fffffffff9f1fffffffff9bg132/bg11/bfffffbfffffffffbg17/bg25/7",
  "g33/bfbffffffffcffcg10/cdg14/ddg31/9ffffffffefbg33/dg29/dffffffbg25/dfffffdfffbg37/aff",
  "ffbfffffffff7ag11/eg16/7g19/eg147/dg14/5g11/5g26/dffffffff5ffdfffffffbg30/dfffffdg46/b",
  "g12/dffffecg149/9g14/ecg31/dffeffffffff9fffffffffdag166/dg24/bfffdffffffdg143/bfbffffe",
  "ffffffbg15/bg53/bg37/bg47/bfffffffffbfbg63/eg11/cg31/bg44/dg61/7fffdg32/bffff7dffeffcf",
  "ffff9g17/dg11/bg14/efffffff77g35/bg11/bg22/7g23/77g10/73g33/bg25/5g10/dffffdg18/73g11/",
  "1g32/7g23/7fffffdg29/7g50/dffffffffeffefffffdfffffdg21/bg34/efff"]

/-- Packed bitset 25 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask25 : Nat := sunMask% [
  "g35/9fffbg55/bfffeg28/dg29/dg131/dfdg28/eeg18/bffdg11/cg11/efffffdefffffefbg45/ag34/eg",
  "36/bfbg172/dg10/bffffffdffffafffffeg35/bg34/dg11/dffdffffdfffffffffdg18/bfbg21/bf9ffff",
  "fffffbbg132/bg11/bfffbg10/dbg17/bffffdfdfffffffffdffffffffdfffffdg22/7ffffffdffffffffc",
  "ffcg10/cdffeg25/dg27/eg35/dg18/bffffffbg10/bg25/dfffffdfffbg31/7fffffaffffbg10/affffff",
  "b3g11/bg21/bfbfffeg144/7fffdg14/dfffbg22/dg11/dffffffff5ffdfffffffbg18/eg17/dg46/bg12/",
  "dfffffcg142/effffff9g14/eg32/dg11/9g10/ag195/dg145/7bfffffbffffeffffffbg15/bfffffebg46",
  "/bg95/bg31/7g28/c7fffeg24/dg16/efbg29/eg10/dfffdffdg62/defffffeg30/7fffeffcg22/3ag11/b",
  "g10/3fffeg44/bg11/bg22/3g17/dfffff77g11/7g52/dffffff5g11/7g22/77g11/1g29/3g32/dg23/dff",
  "ffffffdg64/dg28/bg12/bg25/"]

/-- Packed bitset 26 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask26 : Nat := sunMask% [
  "g35/9fffbg29/bg25/9fffeg28/dg29/dg119/dg30/efdfffffffffeeg21/dg11/cg11/efffffdg11/dg77",
  "/eg36/bfbg26/effeg153/bffffffcffffag30/bg45/dg14/9ffffdfffffffffdg18/bfbg11/7fffffffff",
  "bf1fffffffffbbg132/bg11/bg10/ddffdg35/dffffffffdfffffdg29/bffffffffcffcg10/cdg14/dg32/",
  "bg10/bg33/dg26/7fffffffffbg18/7ffffbfdfffffdfffbg31/7fffff8ffff9g10/afffffff6g35/dffff",
  "fdg146/dg14/dfffbg34/dffffffff5ffdfffffffbg36/dg46/bg12/dfffffcg149/9g14/eg32/dg11/9g1",
  "0/ag195/dg152/bffffeffffffbg15/bg36/7g16/bg95/bg42/eg22/eg41/efbg44/dffdffffffffeffdg5",
  "0/dg37/7fffeffcg35/bg14/eg56/bg10/dg11/7g23/77g11/3g59/5g34/77ffff7ffffff1g62/dg104/dg",
  "11/7fffffffffbg38/"]

/-- Packed bitset 27 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask27 : Nat := sunMask% [
  "g35/8g23/cfffffffffbg25/9fffcfcg26/dbg143/dfdffddg29/dfdg10/cg21/dg11/cg11/efffffd8fff",
  "ffffdffddg76/effdg27/dbffffb7bg14/effffff9fffffffeg135/bffffffeg11/bfffffcffffag30/bg4",
  "5/dfffffff77fffff9g14/ddfffffdddffffbfff7ff7g11/7fffffffff9f1g10/9g155/dg17/dg17/7g46/",
  "bfbffffffffcffcg10/cdg14/ddg31/9g10/9g33/dg17/7g11/df9fff7bg18/7ffffbfffffffdg41/8ffff",
  "9fffffffff78ffffffceffffafff7g24/dfdg10/eg36/eg10/eeg11/eg46/ag33/dffdg11/5g11/dg26/df",
  "fffffff5ffdg44/cg46/bg12/dfffffcg149/9g47/dg11/9g10/8g166/dg28/dg150/bfbffffeg22/bg18/",
  "77g16/7g10/eg59/dg31/bg75/eg11/d8g30/bg44/dffdg62/cg37/6fffeffcg23/dffffffff7f7bg14/ef",
  "fffffff7g47/bg35/bg11/7g11/3g33/bg25/5g10/dffffddffffff7g10/73ffff7ffffff1g32/7g23/7ff",
  "fffdg17/7f7g72/eg11/cg11/dfffffffffbg29/effffffff"]

/-- Packed bitset 28 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask28 : Nat := sunMask% [
  "g29/dg11/bfffcccfffff9ffffccfff8c8fffbfbg22/d9fffdc8ffffdffffag16/5bg28/7g11/daffffdg1",
  "1/7ffffffeg16/5fffff7feg23/6g22/af7fffd7dffd9dcff7f7g12/5fffffffffdfdg35/dfffffdg11/bf",
  "fecfffff8fffffffdfffdfffffffbg21/dffffeffbfffffffffd6cg22/7dg33/9bfffff7dg15/deffff9fb",
  "ffffafffffbg112/dg17/bffffffeg11/bfffffcg16/bfffffbdg11/bffffdfffff9g34/dfffffff75g14/",
  "7dd5ffddfdfffdd5fffdddff5ff5ffffffff7ff7ff7ffffffd55ffffffff5fdffffeeeg14/7effffffeg15",
  "/eeeeff6ef7ffffeffffefeg22/eg15/7ffffffb1g16/bg18/3g10/bffffff5fffffdg17/7g17/9g28/afb",
  "g20/6dcdff7ffbffffffffdcecg14/5ff9g10/d9ffffafffdf9ffffdfdg14/5ffdg15/dg10/7ff5ffffd7f",
  "fdf9fff5bg16/5d7ffff9dfffdf9dff7fffff7c44g34/55ffffffff7ef7ffffcefffeefff7f7fffffffff5",
  "ff5ffdcefffff5dfffdcfff5fdfffff5dg38/efe4ffeaf3ffffeefffffffffb7g15/df6g15/df9ffffffdg",
  "34/7ffffff5g11/5fffffdffdf71g10/75ffdffffffff1ffdff9fffffffffbg16/dbfffffffeg20/dg11/d",
  "fccg16/bfffdfffffffddg122/7fcdg14/7ff9fffffdg15/dfdff7cf9ffffeg11/dfffffffff7ffdff7cef",
  "ffffd9g10/9g111/7d9g35/dfffffffff7ffffffdg28/dg13/bg118/aag16/afbffffeeg21/bf7g16/77g1",
  "5/e6g11/abffffffff79g19/bg15/dfbfffdfffffdfdg26/7ffbff7ffffffbfbg32/dg23/ecffffeafbfff",
  "fffffd88eg44/6g47/cg29/5f7g11/5fffcfdfff5fffffffb8g17/9ffff6cg11/1ff6feffffff1ffff6cff",
  "ffffff7f7bg14/7fffffff55g32/7ffbg20/6fefff7ffbg10/effffffbffffffff7ff7g11/3ffffffff7ff",
  "ffffb33g15/bg23/df5fffffdffffdffff999fffff5g10/33fffd7fffffd1g32/5ffbg20/7fffffdg11/df",
  "f9ff5f77ffffffff5ff7g16/bbg26/dff9g17/dffeffcg11/dffffffffdbg10/dffbffdefffffff9ffcfff",
  "ffffff"]

/-- Packed bitset 29 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask29 : Nat := sunMask% [
  "g111/ag16/5bg28/7g17/dg18/eg82/d9ffff7f7g12/dg65/bfffcg17/dfffffffbg21/dfffffffbg10/6e",
  "g58/bfffff7g22/bfbffffeg136/bg18/bfffffdg16/bfffffbg12/bffffdfffffdg126/eeg14/7g23/efe",
  "efffff7ffffeg29/eg22/b1g16/bg18/bg10/bffffff5fffffdg35/bg28/afbg20/6dcdg14/dcg16/dffdg",
  "10/d9ffffbg65/dfffdf9fffdbg16/df7ffffbffffffbg10/eg83/eg24/ddg40/ecfffbffffffeg29/eg24",
  "/dg41/5g11/dg10/71g11/dg11/1fffff9g26/dg29/dg11/dfdg21/dfffffffddg124/ddg14/7ff9g21/df",
  "dfffffdffffeg11/dg12/dff7deg130/d9g35/dg16/dg162/eg16/bg48/7g17/7g11/bfffffffff79g37/b",
  "g11/dg32/7g41/dg23/ecffffebg10/d89g45/6g47/eg29/dg31/bcg17/9g17/dg11/5g14/7f7bg22/55g3",
  "2/7g23/6fefff7ffbg17/bg23/bg16/77g41/5fffffdffffdfffffdffffff5g22/d5g32/5g29/dg11/dfff",
  "ff7ff7g28/bbg114/"]

/-- Packed bitset 30 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask30 : Nat := sunMask% [
  "g29/dg11/bg17/cg35/9fffdfcg26/dbg114/eg28/dfdffddg85/bffeffffffeg84/7g35/bfffff7g22/bg",
  "143/bffffffeg11/bfffffcg35/bg10/bg34/dfffffff77g20/ddfdg14/5ff5ffffffff7ff7ff7ffffffd5",
  "7g10/dg130/bg18/bg10/bg12/dg17/7g46/afbg22/cdg14/dceg15/dg13/d9g10/9g51/7ff5ffffd7ffdf",
  "9fff5bg16/5f7fffffdffffffdg57/effffffeefffeeg23/eg11/eg51/efedffeeg17/bg16/dfeg17/9g48",
  "/5g11/5ffffffffdf75g10/7fffdffffffff5ffdffdg26/dbfffffffeg20/dg11/dfcg21/dfffffffddg14",
  "9/dg17/dfffcf9ffffeg11/dfffffffff7ffdff7fffffffd9g10/9g166/dg28/dg150/bfbffffeeg21/bf7",
  "g16/77g16/7g70/dfdg26/7ffbg75/efbfffffffffe8g137/5fffcg32/bffff6cg11/9g11/5fffffdfffff",
  "fff7f7bg14/7fffffff55g35/bg29/bg17/bg11/7g11/3g59/5g10/dffffddffffff5g10/77g10/d5g32/5",
  "g23/7fffffdg17/7ff7ffffffff5g50/9g17/dfffffdg11/dffffffffdbg10/dffbg14/cfffffffff"]

/-- Packed bitset 31 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask31 : Nat := sunMask% [
  "g128/dbg40/dfffffdg35/dg62/dffdg32/dg63/bg11/dfffffffbg21/dg77/dbfffff7g17/effff9g143/",
  "bg18/bfffffcg35/bg305/dg64/bfbg22/cdg14/ddeg18/9g10/d9g10/9g40/dg10/7g11/df9fff5bg18/7",
  "ffff9dfffdffdff7g43/dfffffffff7fffffffdeffffffff7g17/dfffffffddffffffff5fdg47/eeg11/eg",
  "28/eg17/9g48/5g11/dffffffffdf75g14/dffffffff5ffdff9g26/dbg28/dg11/dfcg21/dfffffffddg16",
  "7/dg10/eg11/dg35/9g159/7g35/dg150/bfbg27/bg18/77g16/6g11/eg30/bg59/bg87/dag93/dg43/dff",
  "fcfffffdg71/7f7bg22/55g35/bg47/bg57/bg25/5g10/dffffddffffff5g10/bbffff7fffffd1g32/7ffb",
  "g26/dg17/7f7g84/cg11/dfffffffffbg13/bg24/"]

/-- Packed bitset 32 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask32 : Nat := sunMask% [
  "g111/ag16/5g83/dfffffffeg54/dfffffeff7g62/dg17/bfffcg17/dfffffffbg21/dfffffffbg10/6eg5",
  "8/bfffff7g17/effffbffffffeg161/cg16/bg18/bg244/b1g35/3g17/5fffffdg35/9g30/bg21/dcdg46/",
  "d9ffffbfffff9g195/dffffffffdfffdffffdfffffff5dg40/e6g10/eg11/7g17/6g17/9ffffffdg41/5g1",
  "1/dfffffdffff7g24/1fffff9g26/dg29/dg11/dfcg21/dfffffffddg124/ddg39/dfdg10/eg11/dg17/eg",
  "17/9g149/dg178/bag65/7g17/6g11/bg30/bg15/dfbg44/7g65/ecffffebg10/d88eg92/dg47/efdfff5f",
  "ffffffbdg35/7g26/7f7g23/55g58/eg17/effffffbg23/7g16/77g39/df5g10/dfffffddg22/7fffffd5g",
  "32/5ffbg26/dg11/dfffff7f7g30/bg114/"]

/-- Packed bitset 33 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask33 : Nat := sunMask% [
  "36232226ff2bf333332a22f6aeaaaa622322b33373676666ffffff262f2a22223222236322ff2f22333f66",
  "6fef37f33f362322ffffff26323226ff73333f332a32f2bfbfbbf23332b3f33333b636g18/afbbfb223f3f",
  "237236f2323fffffff62bf36ffffffffbffbf7ff7ffffffffb33f3ffbbfbf33773f33373fbg12/3373f333",
  "f3f77777fffffff3f377ff337ffffffff3fb7bffffff2ffa2fa6ff2333ff372a6ff3aefaab636b23337b33",
  "236e2fffffff36ef23226abf236be3g12/eaefaf37fb33226b23fffffff6f6222fff623bf3332af2f2effe",
  "fe66f767ffffff23ff2fffffffaffbaa22ff3267f7672fff2ff6f23f62f22f33f3b322f32fffffff262672",
  "ffffff3337332a26f2aeafbb622732b3373f23ae37fffffff62f32326f3222677322ff3f23363feaaebf33",
  "f7f3fa27f2ffffffefeeeeefffeafbbbbbeabffaffbbbbebabbafbbbfbfbbfbffffffffeababebaabaefab",
  "fbeeefefeababeeaaafffffbbbfaabaag12/76ff6677f7777eeeffeeeeee6677667f7777676666ffffff66",
  "676666667e666767666f6f6f767666666f77f77766f766ffffffaebfaa26ff23bbbbbb2a23f2aeabaf6223",
  "223b3333332726ffffff2627a32223f2ffffff222f2fffffff62232g19/2f622226ffa23f73336af2f2aee",
  "aaa63632233733323662fffffff26632222667622636322ef2f227236fffffffbfbbb22f322fffffff7333",
  "3f7ff62fffffffb22f6ffaaaaf32722f33333f72626fffffff72722f32232f3236ff3af2ff33a76ff3bbff",
  "3f333fb2b26ffffff26222f26ff2f3f333f7bb3ffffffff62f32fbbbbbf23f62fffffff263f2ff2233f2f6",
  "36f222fff2232ffe2222fb3f33f222f2fffffff666ef6f6fff6777fff6e6ef6eeeffef6eff6777ff7676ef",
  "6ffffffeefffee66ef7666fff666fff667ef66f6eff7ffff7666ff6ffffff2ef2222eff233bf3333efff2a",
  "efaae7bf333ffffff2bf626ffffff3ef3266ef6762af36b6eff6fffffff6eff6f7bf3733af322ffffff262",
  "662fffffff333732a22f2ffffff6f676f33f37367e666ffffff2f2362222f72222363222f6f23f276eaeaf",
  "f33f3f32af362ffffff26322f26ff263333372a23f6aeaaae622326bbbbbff326feffffff262b262f22ff2",
  "223672f2f2f2ff23e73333f33ff37g120/3733f326ffaa333bb32a22f2bfbbfb6223f23733b32bf7eeffff",
  "ff2e23a222a2b22223e3232faffa32f66223ag19/37333336ff22ffffff3e2af3feaaabf22f2237f337bba",
  "eafffffff372f223223323223e3722faf323236732a6f33fb33322322ffffff2ef2222ffff2bbffbb6af2f",
  "2aefaaa6af36a3bfb332bff26ffffffaef3262ef232ffffff2bff2ffaf23f7bf33f3bf3b32ff322fffffff",
  "e6676feff76ff7777fee6f6ffeefffef776fff7f7ff7777fffffffeeffefee676fef777fffffffe7676fe6",
  "e7fffffffff6f76ffffff663222f6ff66b333332a32f2aebaaa73333g19/2fb322223f3266f767aabfffff",
  "ffff62762f3bf333223332ffffff2f22632fff227f7f773ff2f2afaaaa6faf223f33332f2f26ffffff2f23",
  "62g12/2f2f3f2f3236ef222fffffff6ff766ffffffaeeaaabfffbbbbbbbbeeeefebfbbbbeaafaafbbfbbab",
  "aeaeffffffafabaeffaabaaaabfbfabfag20/babfbfffffff6263226ff233737333b37f3aeaffa62272233",
  "3733g12/2727222626ff22f7f3f26f2f667676632f2f77f77g13/aebfaa3fff333f3f332e2ff2aeffaafff",
  "fff373ff7272f6fffffffaeafaaffffff272f63a66f2ffebffe662f2f37ff33262f2affffff7622a366ffa",
  "f737bb3ea22fffeafbbffffffffbbbb6766e7g12/6262ffe223e3762faf623abf6222ff73f3b3g12/76676",
  "67fff6677777f7f67fffeefee76677e7777ff776766ffffff766fef766f7676676776ff6ff77776fffffff",
  "7f777g12/3766a2f7ffe63337bb3f26f2bfaeaa7327b2bbbfbb33f6afffffff3fa7a2b32eb23337e3732fe",
  "f7776f67f26af7ffff7bfaffag12/66ff2f7333336a37f2efabaa6223227733736f3727ffffffeeabebfff",
  "fffe2236f622f2f63333666372ff7f333g12/"]

/-- Packed bitset 34 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask34 : Nat := sunMask% [
  "26232226ff23f333332a22f2aeaaaa622322333333676666ffffff262f2222223222236322ff2f22333f66",
  "6f6f33f33f222322ffffff26323226ff33333f332a32f2bfbbbbf2333233f333233636g18/afbbfb223f3f",
  "233236f2323fffffff223f32ffffffffbffbf7ff7ffffffffb33f3ffbbfbf33373f33373fbbg11/3373f33",
  "3f3f77777fffffff3f377f3337ffffffff3f373ffffff2ffa2f26ff2333fb332a6bf3aefaab626b23337b3",
  "3236e2fffffff266f23226a3f236b63g12/eaefaf33fb33226b23fffffff6f2222fff2233f3332af2f2eef",
  "efe66f767ffffff23ff2fffffffaefbaa22ff3267f7672fff2ff2f23f62f22f33f33322f32fffffff26263",
  "2ffffff3337332a26f2aeafbb62273233373f232637fffffff62f32222f3222277322ff3f23363feaaebf3",
  "3f7f3f227f2ffffffefeeeeefffaafbbbbbeabffaffbbbbeaabbafbbbfbfbbfbffffffffeababebaabaefa",
  "bfbeeefefeababeeaaafffbfbbbeaabaag12/66ff667777776e66ffeeeeee667766777777676666ffffff6",
  "66766666676666767666f6f6f767666666f77f77766f766ffffffaebbaa26ff23bbbbbb2a23f2aeabaf622",
  "322333333232726ffffff2623232223f2ffffff222f2fffffff62232g19/2f622226ff223f73332af2f2ae",
  "eaaa62632233733323662fffffff266322226232226363226f2f227236fffffffbfbbb22f322fffffff733",
  "33f7ff22fffffffb22f2ffaaaaf32322f33333f32626fffffff72322f32232f3236ff32f2ff33236ff333f",
  "f3f333f32322ffffff26222f26ff2f3f333f3b33ffffffff62f32fbbbbbf23f62fffffff263f2ff2233f2f",
  "236f222fff2232ff62222f33f33f222f2fffffff666ef6f6fff6777fff6e6ef6eeeffef66ff6777ff7676e",
  "f6ffffffeefffe666ef7666fff666fff667ef66f6eff7ffff7666ff6ffffff2ef2222eff233bf3332afff2",
  "aefaaa7bf333ffffff2bf626ffffff2ef3226ef6762af3636eff6fffffff6eff6f3bf3332af322ffffff26",
  "2262fffffff333732a22f2ffffff6f676f33f373676666ffffff2f2362222f72222363222f6f23f276eaaa",
  "ff33f37322f362ffffff26322f26ff263333372a23f6aeaaae622326bbbbbff326f6ffffff2623262f223f",
  "2223672f2f2f2ff23673333f33ff37g120/3733b326ffa23333b32a22f2bfbbbb6223f23333b323f7a6fff",
  "fff2623a22222b22223e3232faff232f66223ag19/37333336ff22ffffff3a22f3beaaab722f2233f333bb",
  "aeafffffff362f22322332322363322f2f32323673222f33f333322322ffffff2ef2222ffff2bbffbb2af2",
  "f2aefaaa6af3223bf3332bff26ffffff2ef3222af232ffffff2bff2ffaf23f7bf33f3bf3332ff322ffffff",
  "fe6676feff76ff7777fe66f6feeefffef776fff7f7ff7777fffffffeeffefe6676fef777fffffffe7676fe",
  "667fffffffff6f76ffffff263222f6ff663333332a32f2aebaaa73333g19/2f3322223f3266f767aabffff",
  "fffff62322f33f333223332ffffff2f22232fff227f77772ff2f2afaaaa6f2f223f33332f2f26ffffff2f2",
  "322g12/2f2f3f2f32366f222fffffff6ff766ffffffaeaaaabfffbbbbbbbbeeeefebfbbbbeaabaafbbfbba",
  "baeaeffffffafabaaffaabaaaabfbfabfag20/babfbfffffff6263226ff233337333b37f3aeaffa6227223",
  "33733g12/2627222226ff22f7f3f22f2f667676632f2f77f77g13/aebfaa3fff33373f332e2ff2aeffaaff",
  "ffff373ff3272f2fffffffaeafaaffffff272f63262f2ffebffe662f2f37ff33262f22ffffff6622a366ff",
  "af7333b36a22ffeeafbbffffffffbbbb6766e7g12/6222bf6223e3622faf6232b76222ff73f3b3g12/7667",
  "667fff6677777f7e67fffeefee7667767777ff776766ffffff766f6f766f7676676776ff6f777776ffffff",
  "77f777g12/3726a277ffe63337b33b26f2bfaeaa7327b2bbbfbb33f6afffffff3f27a23326b23337e3332f",
  "af7776f67f26af7ffff7bfaffag12/66ff2f7333336a33f2eeabaa6223227333336f3727ffffffeeababff",
  "ffff62236f622f2f63333662332ff3f333g12/"]

/-- Packed bitset 35 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask35 : Nat := sunMask% [
  "feffeffffffffbg11/efafffffffffbfffffffeeeg13/efefefafffffaffeffffbffffffeg21/32faf7fff",
  "fff3ff3ffffffffbffbfffffffbfffffffffeg20/bffbfefffffffafffff6fffffffff7g12/bffff7g29/b",
  "bffbg15/77ff733fbff7g12/77ffff7fffffffff7fb7bfffffffffbbfffff33ffff37g10/bbffffffff7f3",
  "3ff7f7g11/7fffffbfff7g30/bb3fffffffff7ffffff73g17/eg16/6g17/33fffff7ffff3ffff27ffff66f",
  "fffff7fff7g10/27faffffffffbfbbfffffffeafbbffffffff37bfffef7ffffffff7fff7feff32g10/3fff",
  "373g15/37f3g19/bfbbg10/bbg34/bfeg15/bbg32/7fffff7ff7ffffffffeeffeg14/6f66fffffff77f77f",
  "77f7ffeeff7g10/7fffff6fffff77g16/baffffbbfffffbg10/bg11/bfffff6eg14/effeffffffffef2g11",
  "/7g22/bbbffffb3ff7333fffffffffbfbffffffff7f33fff77fffffffff7777ff7777fffff3ffff7fffff3",
  "g16/333fffffff7fffff7g18/eefeffffffff77g22/66feff6fffffefeffffeg16/7g19/bffffbbg23/bg2",
  "0/eg11/efffffffag18/bg125/33fff33ffffffffefffeg15/766fffffffff777fff776fffffbfeg14/eg1",
  "0/333ffffffffbffbffffffffbbg21/bfffbg32/bg40/7ff7g34/6feffffffff7f7ffffffffe6fffff6f7f",
  "fff6fffff77fffff77g130/bbfffffbfffffffffbfbffffffffbffbg20/bbbbfffffbffafag33/3ffbg19/",
  "eaffbg14/efeg11/77fe2f7fffaff3fbbg13/6fffffffff3f73fffffffef6fffffff7fbg11/efag18/67g1",
  "0/77g13/bff7g10/77g20/eeg11/7ff7ffffffffeg17/7f7g24/7ffffffff7f7fffff7fffffffff7f7ffff",
  "fffffb2abffff77f3bb73ffffffffbfbbg28/77fffffffefff7fag13/67ffff7f7g15/3ffffff7fffff7g2",
  "2/77fffffeg11/7g17/7ffffag17/7g18/bbg14/bbbbfffffffbbfbbffeefeg14/eabafaaffbfaffag140/",
  "ebfffffff7fff3f7ffffffffeg20/6g21/3fffffffeg17/7g14/efefbg23/bg11/bfff6g17/6fffffffbff",
  "fffffffeg11/7g124/67aff7fff7g14/bfbbg15/7g16/afbafffffffbafeg10/7g128/"]

/-- Packed bitset 36 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask36 : Nat := sunMask% [
  "g27/bg53/bg28/77g77/eg15/7g72/7fffff7g12/7g36/3g18/bffffffff7g25/bfff7g30/bbbg16/7g70/",
  "e7g39/bffbffffffffeg11/7g25/3bg14/bf3g15/3ffbg19/bg101/7g48/7fffff7f7g17/7g35/bffffffb",
  "g10/bg33/eg72/bfbg41/bg29/bfffffff7g36/77g22/6fffff7g29/7g235/bffffbg83/bbbg20/bbg99/7",
  "ff7g232/bfbg32/bffbfffffbg62/eg35/7f7g35/7g10/7fffffffffbg13/bg162/7g15/7f7g17/7ffbfbg",
  "77/7g17/7g35/7g94/bbbbg32/efbbg160/7fffbg53/7g68/bg51/eg136/77fff7g18/bfbbg32/bfbg151/"]

/-- Packed bitset 37 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask37 : Nat := sunMask% [
  "g27/bg17/efeg25/efffffffbg29/efeg41/eg33/eg63/bbffbg19/77ffbff7g12/7g15/7ff7bg16/3bg29",
  "/bff7g19/bfff7g30/bbbg16/7bg34/eg35/7g39/bfbbg20/bfffffef7g14/eff3bg10/bfff373g15/37fb",
  "g19/bfbg11/bbg52/bg33/7g21/eg14/7f6eg13/77f7g17/7g30/effffbffffffbg10/bg11/bfffff6eg14",
  "/eg11/efag42/bfffffbfffffffffbfbg11/bg29/bg27/bfbg45/7g22/6fffff6fffffffeg21/7g19/bfff",
  "fbbg23/bg32/efffffffeg18/bg125/bbfffbbg12/eg16/eeg23/bfeg48/bbg21/bg36/bg40/7ff7g34/6f",
  "eg19/e6fffff6ffffff6g12/7g132/bfffffbfffffffffbfbg41/bffbg59/eg17/efeg15/7f7fffeg31/7f",
  "fffffffef6fffffffffbg13/ag18/6g26/bg78/7g35/7f7g15/7f7g17/7ffbg53/efffffag19/7g17/7fff",
  "fff7g29/7g93/bbbbfffffffbbfbbffeefeg14/efbbfffffffbffag140/eg12/bg31/7g21/7fffffffeg34",
  "/eg25/bg15/eg25/bfffffffffeg136/67fff7g18/bfbbg32/afbbfffffffbafeg139/"]

/-- Packed bitset 38 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask38 : Nat := sunMask% [
  "g13/bg23/bg35/bg37/2feg11/bg29/eg23/bfffffffffbfffff6fffffffff7g73/bffff7g55/bg23/33ff",
  "7g13/7fffffffff7g30/bb3fffffffff7g42/eg17/bbg10/bg10/eeg10/7g10/6ffag11/bg26/eg20/bg32",
  "/7g22/bffbg46/bg157/ag11/bg28/eeg26/efeg34/bbbfffffffffbbbg22/33fff7g10/7f77g11/3g10/b",
  "g16/733fffffff7g61/eg12/eg21/7g241/bg29/eeg25/eg14/eg56/bg115/7g41/7ffffff77g137/bg56/",
  "efag36/bg38/efeg14/effffffeffffbg14/eg20/eg11/bg32/eg11/7g14/bg13/77g63/7g43/7ffffffff",
  "f7f7g11/ag62/efffffag14/7g164/bffbbg21/abffffffffbffag140/eg44/eg21/7g25/7g54/bfff7g25",
  "/bg21/7g186/bfffffffffefeg139/"]

/-- Packed bitset 39 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask39 : Nat := sunMask% [
  "g13/bg13/bg33/efefffbg13/bg28/72fbg11/bg11/bg51/bfffff6fffffffff7g68/7ff777ffff7g97/7f",
  "ffffbfff7g30/bbbfffffffff7g77/bfffff66g10/7g10/6ffbg11/bffffffffeffbg34/7bg32/7g22/bg4",
  "9/bg157/bg11/bg10/bg33/eg48/bfbg21/bfbg41/bg10/bg17/bbfffffff7g60/67ffff7g29/7g240/bg4",
  "1/77ffff77ffffffbg16/eg10/37bg11/bfffffffffbg148/7f7g28/77g156/bg35/bg44/7ffbg20/effbg",
  "28/7fff7f7ffffffbg16/6fffffffff7f7g20/bg13/bg30/7g28/77g107/7fffffffff7f7g35/bg29/7g29",
  "/7g154/bbbg32/eabg219/7g25/7g84/bg21/7g124/77g24/bbg34/bg22/7g128/"]

/-- Packed bitset 40 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask40 : Nat := sunMask% [
  "ffffffbfffbffbffbffffffffefaffffffffbbfbffeffeeeffffffaeffafaafebfffffffaaffafffffbfef",
  "ffeffffffffefbaeffffffe7fafeeffff3ff7ff3g11/bfffffff7fff7f7fffeg18/effffbef7fffeffffef",
  "ffeffffffffeeg20/7g16/bfffffffff3fb77g19/37bf7ff7f77fffffff3ff77g30/bfffbb33ff37ffffff",
  "fefabfffffff3fff73e76fefffffff3eff67a2fabf2b6feg19/7fff7faafbabfffffff6fe6efffffeg42/b",
  "ffbafbfff337fff67fffffff6ff7f7ffe6f7ffff7bafbfffffffff66f7effffffbbffbbffffffafffbbfff",
  "fffb3ff3fe7g17/26f333b7f7b2fffbfbbffbfeffefffffffffaeffaffffffefffeeeffffafbfbbbffffff",
  "fffbbbg11/bg13/efbafebfbfbeffffbffffffebffbeeg14/baag16/7677ff7fffffffeeeefeg12/e76ee6",
  "g18/6e6f67e66fef7f7f7f7fffff7ffff7eefffeg11/effffffbbfffbffffffafefffffffff3ffff3f7ffe",
  "6ffffff27ffef23eg10/3efefffffff7fff7g19/7f7f7fffffb3bffbbbffffffbffbfbffffff3ffb33f77g",
  "16/b7f77bb7f7733ffff33ff37g12/bbfbbbffffffff7b3fffff7ag14/eabafffffffffb3bff6feeg10/2f",
  "ff6a3bg10/afff7g18/bbfffffff66fa2fafff3fbffbbg19/bbfbbg13/27ffaff3fbbf2fff6f62ffffa2ff",
  "ffeffe6fffff7fabffafffffff66eefffffff677g10/efeffefffffff7fff7e7eeffffffffeeffffe6eeff",
  "6effffe6efff66fff66ffeff7ffff7eefffefffffffffbbfafffbbbffbbfffffffaefbbeg12/effeeeffff",
  "fffefbafeffeffaafffbeeffefffffffefffeg32/bg22/bbg16/bg11/bfffffbbg22/bbg10/667fffefff3",
  "f777b37ffffffeeeabefffffffffbbg19/6f6aff6e6f676f6faf6fff3e7fffff7fff77g126/afffbabbfff",
  "bffffffbffbfbg12/efffeeffffffaeffaffffffffafffbabffaffafffeefffeg127/6efa3fffffffbbg10",
  "/aefag14/eg11/aeff6f2eg10/3bffaffaff3f7fff7g21/7f7fffff77ff7f77g23/7ff7g19/77ffff77fff",
  "fffff7f7fffff7g20/7faafffff76f3ff3bg39/b27ffff33feff67fag13/e7ffffff7fafbfaffffff7f7b7",
  "fafff3a7f7f7fffffffffebbaffffffbfff3fef6ffeffffff2fff7g13/3fffbf2f7fbeeg11/effffeg12/b",
  "fffbbbbfbfbffffffbffbbbfffffffbffbbefeefeffffffaffbafffeabbfffffffbffbg139/eeffafbfff3",
  "fff7f3fffffffafffbfffffffbfffffefefefffffffafffafffffffaf6f6faeefaffeffffefffffffff7g1",
  "6/ebfefffbf77ffb3g10/bbg10/bbe7fee7g12/6efeffefffeb76ffeff7ffbf7fffff7g18/7ff7fffff777",
  "fff7g19/77fffff7fff7ffffff77g10/7ffff777ffffffff77g10/77g23/6g12/bfefbag13/7g16/b36fb3",
  "3b7fe7736feg18/7bfeffag114/"]

/-- Packed bitset 41 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask41 : Nat := sunMask% [
  "g10/bg14/efbg17/eeeg15/efffffffffeffafffffbg28/eg13/bg11/bg17/eg23/bg46/7g26/bff7g20/3",
  "7bffff7g55/77g23/7ff7g23/7g40/7fffffffffeg52/33fffff7g10/7g12/7g28/bbg22/7g20/e6f33g10",
  "/bfffffbg38/bfbg11/bbg32/bg57/6f7ff7ffffffffeeffeg14/6ee6g20/eff7g10/7g12/7g29/bg23/3f",
  "fffe6g14/eg11/efeg33/7ffffffffbfffbfbfffffffffbfbg11/3g20/7ff7fbfff7fbg45/ag14/eebag10",
  "/bg21/6bbg53/bg26/bffbg20/bg11/ag35/7fffffffffeg14/effeg15/eg15/7eg10/7g21/7g22/bbfffb",
  "bffffffffefffeg16/eeg23/bfeg47/bg23/bg80/7fff7f77g49/e6ff7ff6fffffff7g11/77g137/bfffff",
  "ffffbfbg41/bffffag140/efefffffffffbg11/efag45/bffffffff7g146/3ff3bg41/7fffffffefff7g23",
  "/7g22/3affff7g11/bag10/3ffffffeg28/bg44/bfbg11/bbbfffffffbffbbffeefeg14/ebbbg151/effff",
  "ffff7g17/bg39/7fffffffag17/7g16/eg25/bg10/bbfffeeg14/efefffffffbg10/bg26/7fffffffff7ff",
  "ff7g30/7g23/7f7ffffffff7g11/77g23/6g16/bg33/efbbfffffff77feg139/"]

/-- Packed bitset 42 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask42 : Nat := sunMask% [
  "g39/bffeffeeeffffffaeffffaffebfffffffaeffbfffffbg17/eefffffffffbg68/eg23/eeg47/3fb7g21",
  "/7bffff7g10/3g45/7g23/7f77g16/7ffffff7g25/7g14/6fe6g55/bfff3f7ffff7g18/7ffff7feg12/6f7",
  "g31/b3ff7feg18/a6f3fffffff6fffbfbbg17/eeg13/eg10/bbg24/bg15/bg43/eg18/7g53/7f7ff7e6eff",
  "f7f7f7fffffff7ffff7g48/3ffff3ffffe6ffffffafffff2feg11/eg33/7f7fffffffffbffbfbg21/bf3f7",
  "g22/bb7fffb3ffff3g68/b3bg20/6b3g15/7g27/66fag33/bfbg14/6ffffff3fbff3fffff62ffffaag14/7",
  "g14/7eefffffffff7g23/7fff7f7feg15/7eefffffffff7effff7g15/7fffffefffffffffbbfffffffbffb",
  "bg29/eefffffffffbfffffeffbbfffbfeg47/bg22/bbg16/bg11/bfffffbbg34/677fffffffff777f77g42",
  "/7f7fff7f7ff76f6fff6fff7g11/77g132/bbfffbg24/efffefffffffaeg11/bffffabg142/7ffbfffffff",
  "ffbg41/effff6eg10/3bfffffeff3g134/7ffeffffffff3ff3g40/bffffff3ffffff7g25/eg12/7b7fffff",
  "ff7f7g25/3fefeffeffffff6g23/6f7g39/bbfbg26/efeeg16/ebbg152/effag37/efefefffffffeg13/7f",
  "ffffefbffeg14/7g16/eg36/bbeffee7g12/6ffefffffffbg10/bfffffff7g18/7ff7fffffff7g23/77fff",
  "ff7fff7g18/7ffff777ffffffff7g12/7g55/7g16/bbffbf3bffff777g141/"]

/-- Packed bitset 43 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask43 : Nat := sunMask% [
  "g37/bfffffffeeefffffffeffeffbfebg23/eg11/aefffffffffag83/efffffffffeg47/7ff77g19/bfbff",
  "ff7f77g77/3ff6feg11/6ffefefffb7g25/7fffffabfffffff6ff6g59/bfffff77g23/7fag11/66g34/3g2",
  "3/afffffb7ffbg15/efffffffffaeg50/bg29/bg10/bg18/bg50/6ee6g23/7g23/7fefffeg47/3ffffe6g1",
  "0/eg51/7f7g35/33g25/bg29/bffbg51/6feg16/abg35/bffffffff7g35/bg25/bbg23/7fffff7ffbffbg1",
  "0/eg33/7fff7g21/eg23/efffffff7fffffefffffffffbbg41/eeg10/effffeg24/eg56/bg59/bg272/eff",
  "ffffffeffeffffffffbg20/eg128/efa7g50/effeffeg158/eg65/7g17/7ffffffffag12/7bg40/effeg10",
  "4/eefeg15/abg152/effbg39/efeg11/efffffffff7f7g23/7g54/bfffeeg14/efefffffffbg10/bg26/7f",
  "f7g42/7g23/7g23/7g73/bffffff7ff7g29/bg114/"]

/-- Packed bitset 44 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask44 : Nat := sunMask% [
  "g37/bg23/bg37/bg11/afeg35/7fffffeg23/bg15/eg81/bfbffff7g79/73ff7g13/7ffffffffb7g30/bbb",
  "fffffff7g62/bbfffff7g15/eeffffff7g14/6ffeg55/afffbg103/bfbg18/bg138/eg35/3ffffe6g62/7g",
  "37/33g19/bfffffbfff7g10/bg16/bbbg46/3bg21/afbg33/bfffffffffeffeg59/bg35/bg102/7g58/eeg",
  "40/eg56/bg164/77g337/eg56/7ffeg26/7g130/bag62/eg20/7g10/bg11/bg36/3ffffffeg10/7g86/bff",
  "bbg21/abg152/eg44/eg21/7g25/7g53/bbfffeeg14/efefffffffbg10/bg26/7g45/7g23/7g22/77g228/"]

/-- Packed bitset 45 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask45 : Nat := sunMask% [
  "g111/af6g17/3g13/7fff7fffff6g23/bg13/67g41/7ff7g32/7f7ffffbfff77f7ffffffffbg47/eeff7g1",
  "3/3ff73ff6eag11/7ffefefff36febg19/7ff7fff6b23fffffff6fe6eg58/bbf7ff6g16/eeff3fbfbf2fb6",
  "ffffffff66ff2g13/afff3g13/3fffffffff7g13/efffaf26ffbfffffffbfffffeg11/a6ff6g25/afffeg1",
  "7/bffffbg16/bfafffffbfffffffbffbffeg11/bfffag115/effeag14/6ff2g16/73ff6fe6g17/eg19/eff",
  "eg22/b3g14/bg20/3fffffbg11/7g38/bff3g26/b7ff7g20/6fa6ffffffff7ffffffafag13/bg11/bfbfbf",
  "f7bbg182/77g26/7f7fff7g10/33g13/efff6g22/a6g22/6g17/6ffffffffeff6ffffffff7ff7bg31/3ff7",
  "bfffff7g31/bg11/3fff3fbfffbg26/eff6g13/bffbg22/bg22/7f7ffbff77g139/afffbg43/affeffffff",
  "ffbg137/efa62g17/ag16/77ffffe6g10/7ffefffag25/bfbfbfffb6ag117/bag14/eg47/6ff6g14/6ff6f",
  "fbfbfff2fb3fffffffff7bfbg17/bg17/bff7g11/7g29/7g22/eeg16/efffeg39/abeg151/effaag13/e6f",
  "f2g17/7ff6feg21/6f6bg13/effffffff73g31/bg20/bbffffeg14/efffffafffbfffffffbffbg12/3g13/",
  "67f76g14/6g23/eff6g13/efffff66g25/77g32/7ff3g22/bg20/77g32/bg114/"]

/-- Packed bitset 46 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask46 : Nat := sunMask% [
  "g111/afeg31/7fffffffffeg23/bg99/bfff77g79/73ff7g13/7ffffffffb7g30/b33fffffff6fefeg58/b",
  "bf7g19/eeff3fbfbf7g12/6ffeg31/7g27/af3fffbg26/7g50/bg21/bfafffffbg10/bg18/bg160/eg41/e",
  "g22/bbg35/3g17/7g41/3g70/afag29/bff7bg183/7g27/7f7fff7g53/6g40/eg56/bg53/bg104/7fffff7",
  "7g187/ag149/eg44/eg11/7ffeg29/bfbg126/ag62/6g20/6ffbfffff7g12/7bg40/7g64/eg61/abeg151/",
  "eg42/7feg21/7g25/7g53/bbffffeg14/efffffffffbg23/bg13/7g45/7g19/7g26/7g80/77g147/"]

/-- Packed bitset 47 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask47 : Nat := sunMask% [
  "g111/ag33/7g133/bffff7f7g78/bffeeg15/efffffbfffbg28/bbfffffff6ff6eg58/bff7ff6g17/effff",
  "bfbfaffeffffffff6fffeg17/7g13/3fffffffff7g13/efffff27ffbg25/ag51/bg21/bfffffffbg10/bg1",
  "8/bg115/effeeg17/7g17/7ffefeeg40/eg22/b3g35/3g56/bffbg51/6feeg47/bffffbg182/7g27/7g59/",
  "eg40/eg56/3fffffffff7g43/bfff3fbfffbg26/effeg67/bg147/bg43/ag149/efa7g86/bfbg125/bag62",
  "/6ff6g17/7ffbfbfffag12/7bg37/bg89/eg39/abg152/effaeg14/6ff2g17/7ff6feg21/7f7bg22/77g58",
  "/eg14/efffffbfffbg23/bg13/7ff7g42/7g19/7g27/7g32/7ff7g43/77g32/bg114/"]

/-- Packed bitset 48 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask48 : Nat := sunMask% [
  "g111/afeg41/eg213/eg54/bg11/6eg58/bfffff6g17/effffbffffffeg178/bg18/bg137/eeg17/7g22/e",
  "eg17/eg22/eg22/b3g35/3g17/7g149/bg210/7g16/77g41/6g22/7g17/6g11/eg47/7ffffff7g47/7g298",
  "/eg148/eeg35/7g59/eg119/ag65/6g17/6g11/bg10/bg167/abeg154/bg18/7g17/7g28/7g23/77g58/eg",
  "48/7g16/76g41/6g47/7g35/7g192/"]

/-- Packed bitset 49 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask49 : Nat := sunMask% [
  "g111/afeg41/eg118/7ffffbffffff7g60/7g13/bff77fffebg11/7ffefefffbeg30/b37fffffff6fefeg5",
  "8/bff7ff7g16/eeff3fbfff7ff7g12/eg17/7g13/7g27/ef7g33/7g25/bg26/bg16/bfeg16/bg134/eg38/",
  "7fffffeg41/eg22/bg15/bg20/3fffffbg80/bg26/bg44/bfbfffffbbg182/7g27/7f7fff7g52/b6g22/7g",
  "17/6g11/7ffffffff7g35/7ff7ffffff7g43/3fff7g295/ag149/efffeg40/e6g13/efffeg25/bfbfffffb",
  "7g182/7ff7g20/bfffff7ff7g10/bg105/eg61/abeg220/7g23/7g53/bfffffeg14/eg47/7g45/7g19/7g2",
  "6/7g36/7g22/bg20/7g148/"]

/-- Packed bitset 50 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask50 : Nat := sunMask% [
  "g110/72feg33/7g31/bfffffffffbfffff7fffffffff7g67/777fffbfbf77ff7g76/37g16/77fffffffb7g",
  "29/7bb3fffffffff7g60/bbf7g19/eeff3fbbbf7f77fffffffff6ffag50/7ff7fffffafffff3g23/3ff7ff",
  "7g69/afeg15/bbffffeg129/efffag34/3bg14/7ffffefffeg22/eg22/2g33/bff3g17/7ffeg19/bbg16/7",
  "3ffffffff7f3fbg31/bff3bg21/afag15/bfffffffffbfbfbfffb7g182/77g26/7f77ff7g64/77g28/6g11",
  "/7ffffffff7g89/3g72/7f7g28/77fffff77g161/bg22/bbfeg42/7ffbg52/7ffeffffff7ffbg16/6ffbff",
  "7bff7f7g12/ag52/77fffffag21/77ffbfbf3fff3fbffffffff7g85/7fffffffff7f77ffffffff7g64/7g2",
  "0/6ffbg125/eg35/bffbg22/abeg33/bfbg182/7g25/7g54/bg19/efffffffffbg21/7f3g13/7f7g51/77g",
  "10/7fff7g21/77g50/bffbbg22/bff77ff7g15/7g128/"]

/-- Packed bitset 51 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask51 : Nat := sunMask% [
  "g110/73g77/bfffff7g77/77fffffffff7g97/7fffffffff7g30/bbbfffffffff7g84/eff7fffffff7g10/",
  "6ffbg92/7g96/eg133/bg82/eg22/bg78/bg17/bffffffff7g380/7g29/6g11/7ffffffff7g89/7g72/7f7",
  "g28/77g237/7ffbg52/7fffffffff7ffbg16/7fffffffff7f7g12/bg52/7g28/77g107/7fffffffff7f7g9",
  "5/6g226/bfbg182/7g110/bg231/7g128/"]

/-- Packed bitset 52 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask52 : Nat := sunMask% [
  "g111/afeg65/bg25/7g68/7ffffbfff77g80/7g16/7ffffffffb7g30/bb3g70/bbf7g19/eeff7g18/6ffag",
  "59/afffffbg26/7ff7g69/bfeg16/bg221/eg22/bg54/7g41/3g70/efeg217/7g27/7f7fff7g64/77g28/6",
  "g11/7g203/7fffff77g187/eg45/bg55/eg26/eg77/7g29/7g194/7g20/6g128/eg61/abeg218/7g25/7g8",
  "4/bg37/7g53/7g11/7fff7g22/7g229/"]

/-- Packed bitset 53 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask53 : Nat := sunMask% [
  "g111/bfeg160/7ffffbffff7g79/37g16/7ffffffffb7g29/7bb7g70/bg23/eff3fbbff7ff7fffffffff6g",
  "92/7ff7ff7g69/afeg21/eg168/7g47/eg22/ag33/bff3g20/eg38/3g290/77g26/7f7fff7g94/6g11/7ff",
  "ffffff7g89/3g104/7fffff77g187/eg101/eg26/effbg21/eg59/eg22/7ffbfbfffffbg183/7g23/bg161",
  "/bffbg22/abeg218/7g25/7g122/7g53/77g10/7g26/7g80/77g147/"]

/-- Packed bitset 54 in the quad geo3r11neg y certificate. -/
noncomputable def certificateQuadGeo3R11NegYMask54 : Nat := sunMask% [
  "g110/7bg77/bg84/7fffffffff7g80/7g26/7g29/7bf7g94/eff3ffbg15/6g53/7g38/7ff7ff7g310/eg22",
  "/bg96/3ffffffff7g281/77g26/7f7fff7g64/7g29/6g11/7ffffffff7g89/3g104/7g194/eg131/bg104/",
  "7ffbfbfffffbg96/7fffffffff7f77g94/effbg223/bg184/7g25/7g445/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R11NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R11NegYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R11NegYMask2
private noncomputable def m4c0 : Nat := certificateQuadGeo3R11NegYMask3
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := (sunMask% ["g3240/"])
private noncomputable def m8 : Nat := certificateQuadGeo3R11NegYMask4
private noncomputable def m9 : Nat := certificateQuadGeo3R11NegYMask5
private noncomputable def m10 : Nat := certificateQuadGeo3R11NegYMask6
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R11NegYMask7
private noncomputable def m13 : Nat := certificateQuadGeo3R11NegYMask8
private noncomputable def m14 : Nat := (sunMask% ["g3240/"])
private noncomputable def m15 : Nat := certificateQuadGeo3R11NegYMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo3R11NegYMask10
private noncomputable def m16 : Nat := certificateQuadGeo3R11NegYMask11
private noncomputable def m16c0 : Nat := certificateQuadGeo3R11NegYMask12
private noncomputable def m17 : Nat := certificateQuadGeo3R11NegYMask13
private noncomputable def m18 : Nat := certificateQuadGeo3R11NegYMask14
private noncomputable def m19 : Nat := certificateQuadGeo3R11NegYMask15
private noncomputable def m20 : Nat := certificateQuadGeo3R11NegYMask16
private noncomputable def m21 : Nat := certificateQuadGeo3R11NegYMask17
private noncomputable def m21c0 : Nat := certificateQuadGeo3R11NegYMask18
private noncomputable def m22 : Nat := certificateQuadGeo3R11NegYMask19
private noncomputable def m23 : Nat := certificateQuadGeo3R11NegYMask20
private noncomputable def m24 : Nat := certificateQuadGeo3R11NegYMask21
private noncomputable def m25 : Nat := certificateQuadGeo3R11NegYMask22
private noncomputable def m26 : Nat := certificateQuadGeo3R11NegYMask23
private noncomputable def m27 : Nat := certificateQuadGeo3R11NegYMask24
private noncomputable def m28 : Nat := certificateQuadGeo3R11NegYMask25
private noncomputable def m29 : Nat := certificateQuadGeo3R11NegYMask26
private noncomputable def m30 : Nat := certificateQuadGeo3R11NegYMask27
private noncomputable def m31 : Nat := certificateQuadGeo3R11NegYMask28
private noncomputable def m32 : Nat := certificateQuadGeo3R11NegYMask29
private noncomputable def m33 : Nat := certificateQuadGeo3R11NegYMask30
private noncomputable def m34 : Nat := certificateQuadGeo3R11NegYMask31
private noncomputable def m35 : Nat := certificateQuadGeo3R11NegYMask32
private noncomputable def m36 : Nat := certificateQuadGeo3R11NegYMask33
private noncomputable def m36c0 : Nat := certificateQuadGeo3R11NegYMask34
private noncomputable def m37 : Nat := certificateQuadGeo3R11NegYMask35
private noncomputable def m38 : Nat := certificateQuadGeo3R11NegYMask36
private noncomputable def m39 : Nat := certificateQuadGeo3R11NegYMask37
private noncomputable def m40 : Nat := certificateQuadGeo3R11NegYMask38
private noncomputable def m41 : Nat := certificateQuadGeo3R11NegYMask39
private noncomputable def m42 : Nat := certificateQuadGeo3R11NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo3R11NegYMask41
private noncomputable def m44 : Nat := certificateQuadGeo3R11NegYMask42
private noncomputable def m45 : Nat := certificateQuadGeo3R11NegYMask43
private noncomputable def m46 : Nat := certificateQuadGeo3R11NegYMask44
private noncomputable def m47 : Nat := certificateQuadGeo3R11NegYMask45
private noncomputable def m48 : Nat := certificateQuadGeo3R11NegYMask46
private noncomputable def m49 : Nat := certificateQuadGeo3R11NegYMask47
private noncomputable def m50 : Nat := certificateQuadGeo3R11NegYMask48
private noncomputable def m51 : Nat := certificateQuadGeo3R11NegYMask49
private noncomputable def m52 : Nat := certificateQuadGeo3R11NegYMask50
private noncomputable def m53 : Nat := certificateQuadGeo3R11NegYMask51
private noncomputable def m54 : Nat := certificateQuadGeo3R11NegYMask52
private noncomputable def m55 : Nat := certificateQuadGeo3R11NegYMask53
private noncomputable def m56 : Nat := certificateQuadGeo3R11NegYMask54

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [35103, 74524, 47087, 154035, 228173, 47135, 27456, 100213, 51775, 59040, 28348, 35126, 70139,
    20336, 47609, 317, 36347, 26317, 35535, 95829, 74718, 8411, 20952, 91168, 59224, 26030, 49503,
    59323, 59161, 222349, 231197, 168642, 85196, 150853, 39316, 49514, 168714, 104448, 28601,
    85305, 36476, 93321, 80381, 45803, 9232, 205880, 27703, 91472, 1605, 82862, 100362, 52238,
    59850, 245998, 47721, 28721, 93399, 82255, 92421, 93334, 103110, 102762, 52265, 50880, 76836,
    48051, 93360, 107528, 30027, 33329, 104534, 197459, 189015, 142856, 240482, 33675, 104502,
    95263, 1133, 52579, 222680, 9120, 77037, 189856, 116108, 60342, 39733, 151057, 48099, 104607,
    144184, 52569, 91311, 70778, 85524, 39856, 96063, 271069, 283446, 33992, 75941, 48554, 52414,
    45928, 91488, 9191, 1650, 150975, 256875, 52773, 102740, 71233, 72389, 141323, 100478, 102044,
    221610, 168909, 288996, 129958, 229510, 169529, 26550, 110733, 229265, 61545, 54656, 197022,
    60718, 71728, 104619, 46287, 45836, 203410, 83431, 26436, 151810, 284620, 101701, 87193,
    232088, 60554, 92511, 92527, 100480, 81987, 173735, 60589, 86154, 83469, 175250, 4817, 104627,
    261078, 50014, 241919, 235736, 223664, 121712, 61505, 86249, 29292, 91564, 53619, 104239,
    86262, 185090, 54595, 128283, 54638, 191262, 104693, 100739, 232016, 224292, 48116, 53483,
    229091, 138340, 50213, 104649, 41245, 228343, 107592, 45864, 157867, 104656, 23227, 45904,
    54616, 46120, 138407, 100805, 163441, 182122, 180944, 93647, 137329, 86043, 54867, 111499,
    228427, 86930, 240829, 185912, 107662, 104784, 53943, 105157, 77583, 63321, 249188, 50224,
    232251, 62434, 29889, 304488, 40825, 49004, 137272, 107937, 72855, 72874, 63383, 138745,
    102124, 188503, 104869, 104895, 206681, 224968, 155371, 22075, 13639, 74994, 47808, 3038,
    4654, 224253, 48863, 75426, 119165, 11892, 93628, 95539, 100793, 55882, 103181, 205082,
    191464, 199556, 105011, 169323, 307457, 172086, 230954, 105046, 93471, 3598, 86474, 54899,
    100851, 62189, 303767, 277310, 83630, 172526, 41336, 105078, 54927, 105098, 86480, 100894,
    41362, 105116, 234976, 41733, 72086, 93499, 55081, 102101, 46141, 87007, 93702, 105177, 55226,
    203584, 199265, 183746, 107857, 166577, 103381, 46368, 40763, 51381, 131678, 56022, 104815,
    129016, 61645, 62452, 225044, 96578, 120564, 96627, 242074, 72918, 72937, 97420, 97466, 46415,
    105312, 111796, 2904, 105349, 298632, 35734, 96691, 48186, 71578, 163752, 104906, 82527,
    93802, 97637, 96826, 101007, 93520, 121659, 4427, 93813, 97683, 105450, 94727, 96890, 248561,
    55625, 93825, 146653, 54198, 4711, 55713, 85859, 120708, 72026, 36973, 222651, 122605, 3607,
    53807, 93149, 3624, 3668, 172543, 212529, 53859, 197943, 100942, 13258, 191357, 80693, 103274,
    232411, 91668, 229395, 223078, 80759, 117277, 22651, 105237, 207338, 105274, 2856, 119935,
    102134, 218710, 105305, 62648, 283541, 168894, 245462, 27937, 102170, 96740, 105389, 154427,
    145922, 41506, 29394, 231357, 96904, 79737, 103536, 188542, 252282, 64181, 296040, 105510,
    30756, 142356, 239533, 14148, 64274, 125089, 218636, 105564, 109048, 105590, 82690, 141805,
    219776, 105632, 284289, 93923, 191545, 64413, 73187, 14225, 327496, 304344, 105728, 244622,
    105843, 103632, 248887, 144139, 182384, 105871, 208903, 216535, 105877, 5279, 200270, 64695,
    132391, 225400, 102211, 242456, 105913, 311639, 257864, 176122, 306815, 244097, 287556,
    105941, 263977, 105958, 5448, 105973]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [311485, 311659, 311668, 287572, 105984, 108148, 84148, 287511, 214883, 311725, 106070, 311730,
    106122, 106143, 264125, 139549, 65225, 84201, 106172, 291739, 106182, 200418, 106198, 301912,
    257608, 301107, 235804, 125320, 65375, 5731, 106227, 125352, 197718, 106246, 200493, 248029,
    155451, 106256, 324887, 106289, 301134, 311757, 221906, 98645, 106325, 106351, 172755, 91891,
    98770, 87904, 65766, 102495, 228470, 106394, 5799, 174184, 308680, 106518, 143709, 170113,
    101857, 257477, 95691, 189345, 106533, 106547, 106569, 299940, 278544, 187394, 187409, 170850,
    262437, 161236, 168614, 161266, 7238, 313593, 328448, 231222, 16856, 140770, 260616, 182911,
    238843, 307614, 277112, 187531, 297254, 161596, 211585, 184771, 306103, 311880, 260123,
    307235, 183967, 279840, 273009, 262518, 260138, 215597, 128690, 257167, 140877, 311928,
    305692, 270348, 81610, 187647, 210133, 80156, 251203, 291592, 324573, 311193, 34811, 211621,
    325654, 24642, 211644, 126978, 7821, 308345, 119546, 300276, 311980, 74049, 44476, 329056,
    259008, 130238, 143430, 312764, 320156, 90090, 253037, 228747, 312043, 202124, 276000, 122941,
    90197, 227197, 329174, 320646, 7927, 315643, 7954, 273209, 215758, 301623, 301635, 267629,
    268668, 267679, 292394, 216766, 90288, 106586, 106633, 270577, 101201, 281250, 90364, 212813,
    101290, 106689, 103840, 171373, 127345, 106751, 167755, 183157, 106768, 328860, 212964,
    327414, 215908, 106863, 282356, 99356, 68961, 167877, 171567, 99400, 69055, 306151, 106917,
    106928, 106966, 18913, 322788, 101413, 106976, 45130, 181442, 306605, 288589, 244706, 118897,
    216088, 107023, 290113, 107029, 69339, 101456, 74268, 311293, 291294, 210771, 101516, 46924,
    74272, 102272, 118914, 316748, 156151, 107184, 156161, 308481, 183409, 101553, 90958, 108503,
    107242, 293886, 19663, 304232, 107283, 104094, 107340, 69626, 51398, 196279, 107359, 19812,
    299239, 81854, 45532, 74486, 58786, 100109, 239339, 272258, 107408, 58832, 49872, 45631,
    217455]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8088]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8088]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [25251, 47152, 20321, 145133, 198465, 8203, 187, 217031, 51616, 48371, 197998, 59082, 70223,
    8283, 51717, 20514, 20359, 59120, 183657, 25906, 8531, 102377, 94160, 31770, 91160, 79246,
    25600, 39410, 288391, 156680, 240111, 35230, 59342, 142180, 30001, 59367, 188274, 8423, 8450,
    115900, 27365, 95849, 175150, 9078, 263659, 28705, 48366, 116772, 25802, 253908, 36363, 93350,
    71092, 1483, 9178, 217502, 104154, 39541, 1334, 70162, 52102, 100275, 102366, 39685, 207725,
    81925, 38742, 107481, 48734, 27397, 102732, 92812, 96198, 1056, 198810, 27524, 425, 101693,
    52877, 294280, 102616, 52255, 27578, 21690, 85583, 100447, 965, 173701, 168443, 276360, 81966,
    75042, 145085, 70987, 45776, 163249, 60264, 122038, 85561, 213090, 39975, 120354, 94607,
    52862, 96038, 39789, 92491, 102838, 183667, 85622, 60146, 33598, 84951, 107642, 142846, 32771,
    92413, 80269, 71069, 92457, 48471, 39566, 76130, 1599, 131057, 91187, 100461, 169201, 91221,
    80585, 190562, 4844, 168928, 107619, 40480, 129855, 4850, 229537, 172027, 45891, 40208,
    156961, 120273, 25865, 120653, 223607, 74925, 48608, 71366, 48771, 129144, 40171, 21944,
    199208, 55782, 188439, 199847, 34211, 103251, 236952, 131508, 54062, 152268, 107964, 154143,
    97595, 101018, 272279, 992, 96179, 52369, 52399, 102661, 51332, 80425, 60905, 218733, 218736,
    3251, 34013, 189040, 110703, 211247, 174868, 152079, 152210, 109442, 107766, 219643, 208274,
    97100, 183708, 158040, 3655, 62208, 199587, 232397, 97221, 103229, 34267, 249879, 131847,
    236595, 184023, 63849, 55268, 96512, 46339, 103414, 111645, 81054, 103436, 78184, 107685,
    256055, 4985, 5004, 108988, 50126, 165544, 41450, 96652, 144590, 111864, 169127, 245641,
    102452, 203651, 96848, 72313, 107757, 11627, 72378, 55662, 172647, 158760, 12932, 135377,
    224145, 107490, 167180, 92544, 281579, 235032, 23144, 86320, 118708, 95353, 219465, 32020,
    11412, 107788, 138622, 167217, 29767, 228973, 103206, 136971, 208541, 87237, 107817, 93677,
    93685, 96502, 193477, 3890, 63832, 107850, 152237, 87009, 41433, 78110, 102435, 103365,
    146367, 4039, 199293, 107893, 13410, 107909, 107929, 268758, 49019, 269069, 236961, 167345,
    97395, 82046, 182305, 108031, 304313, 221777, 63964, 61775, 72258, 138797, 271910, 91701,
    11549, 245048, 93782, 96780, 154205, 48700, 199731, 87101, 4523, 97709, 206695, 208410,
    217684, 54177, 13720, 32576, 97759, 63031, 61852, 26301, 237825, 103589, 93888, 254138,
    324080, 257823, 98076, 14599, 64740, 108118, 5398, 152821, 305293, 287614, 209045, 104309,
    164311, 325992, 291748, 65322, 98559, 291549, 314020, 108261, 274555, 282926, 42378, 14897,
    172744, 65481, 23952, 65561, 310610, 320464, 204214, 291992, 303057, 108341, 272571, 103721,
    310975, 5922, 276285, 248954, 266958, 311784, 207256, 312193, 108378, 268717, 88140, 321268,
    269976, 329481, 270013, 231782, 230811, 121049, 57198, 89347, 209964, 279181, 182920, 278691,
    283420, 316948, 183024, 297305, 283991, 300006, 273043, 286915, 236752, 78739, 327794, 255357,
    255373, 7701, 167684, 205735, 260219, 244498, 302922, 156618, 154280, 297343, 90069, 255610,
    149802, 114845, 153663, 219151, 44758, 149903, 114945, 273230, 321667, 227263, 300048, 34879,
    184137, 18192, 171405, 31468, 211717, 58465, 326135, 212871, 171539, 309754, 173418, 127591,
    243660, 215991, 181650, 221245, 78888, 58589, 108415, 101377, 101396, 109313, 18989, 108422,
    123407, 45203, 101480, 311303, 108435, 108479, 99724, 222149]
private theorem eq4c0 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -4, 1) (1, 0, 1) c4c0
  = m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat :=
  [90886, 212468, 108512, 325034, 115633, 100018, 100037, 153908, 183534, 234846]
private theorem eq4c450 : m4c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -4, 1) (1, 0, 1)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -4, 1) (1, 0, 1) (c4c0
  ++ c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat := [8090]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8090]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [8090]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [92296, 27343, 39173, 47089, 32228, 79170, 75811, 197, 35536, 49443, 233, 47591, 31671, 28382,
    20279, 359, 33221, 32876, 70030, 48037, 25596, 50776, 95478, 45747, 108560, 47150, 50765,
    52733, 39220, 229259, 25486, 479, 48560, 35213, 70369, 120317, 244404, 80472, 165478, 28463,
    203217, 185655, 110059, 33603, 74874, 9478, 147537, 31706, 108591, 82845, 47356, 110308,
    38868, 28866, 28956, 224319, 11192, 145213, 47202, 39520, 35253, 85505, 33233, 1465, 25983,
    96069, 145684, 48064, 70579, 116088, 75111, 60335, 52216, 60361, 4803, 61480, 151549, 2552,
    77345, 390, 70870, 230673, 48452, 47427, 28577, 204130, 70846, 103101, 129681, 10861, 41196,
    100646, 40540, 271527, 306260, 157671, 33564, 85005, 96410, 48686, 97438, 55551, 81181, 47290,
    52706, 91315, 100425, 39795, 76973, 168820, 145000, 163304, 102675, 104483, 100370, 35960,
    185078, 80844, 61049, 123634, 54646, 31869, 54691, 62133, 97034, 34131, 41711, 22583, 166109,
    23551, 46357, 4059, 194323, 108972, 147579, 111652, 72197, 13959, 40311, 81077, 131954,
    175703, 4340, 222370, 33933, 194358, 32552, 235569, 76308, 41461, 93774, 33942, 310593, 12721,
    179197, 41099, 158460, 108649, 72367, 146621, 63682, 146670, 4756, 91791, 320901, 64444,
    172671, 284827, 98218, 314569, 310774, 98298, 280669, 98597, 269560, 252848, 186576, 148430,
    182810, 292279, 184748, 307212, 204415, 294056, 153458, 48240, 44841, 273924, 196752, 312344,
    19029, 101503, 307655, 291784, 299649, 245388, 192512, 228937, 271796, 108726, 293976, 45659]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25251, 79160, 92296, 35178, 51, 47089, 39173, 20321, 8203, 28382, 231, 47591, 75811, 70030,
    206334, 118525, 79170, 25596, 217031, 25486, 197998, 359, 184931, 20359, 45757, 35213, 47150,
    28463, 31706, 25906, 95478, 31770, 108741, 39410, 48720, 79246, 8531, 108778, 85168, 94160,
    425, 115900, 207725, 70415, 253908, 675, 82448, 25600, 108755, 116772, 1483, 48560, 8450,
    104146, 52102, 120317, 185655, 108591, 145213, 93350, 75042, 178971, 9292, 47202, 32769,
    101693, 27397, 230673, 52606, 1465, 9178, 28942, 184958, 52255, 60361, 108789, 52706, 27578,
    39789, 92491, 48064, 104483, 33603, 79350, 180383, 213090, 27365, 47968, 120273, 100412,
    120354, 155076, 71092, 1559, 193249, 60264, 39975, 168703, 107490, 96065, 92999, 45776,
    100447, 80472, 100370, 116088, 166059, 60335, 39765, 100646, 224376, 25827, 224145, 108889,
    92413, 80269, 92538, 47290, 91315, 47427, 102846, 45980, 28577, 77124, 168820, 52907, 70846,
    60146, 129681, 75133, 91191, 169201, 214269, 108816, 91221, 151549, 40208, 39520, 9506, 71065,
    142685, 48479, 76140, 25983, 100621, 116813, 103101, 70579, 276692, 85561, 21721, 223607,
    80425, 10861, 145983, 39932, 188319, 129356, 36910, 91443, 70878, 48448, 163304, 70735, 72418,
    77423, 185078, 96091, 34013, 189040, 22373, 120061, 61049, 40505, 61484, 151563, 271527,
    306260, 123165, 10704, 157671, 172373, 97046, 34131, 86431, 191328, 204793, 141556, 112259,
    34267, 97244, 131847, 236595, 193477, 86975, 40633, 63832, 48686, 108945, 23551, 111600,
    203616, 81020, 54062, 63340, 129406, 81077, 165544, 96652, 76308, 167277, 62856, 97727, 71632,
    135377, 52369, 59693, 151341, 100461, 1971, 108809, 92544, 80844, 198846, 102801, 54646,
    100673, 63756, 103139, 169067, 104985, 219643, 277946, 95366, 96432, 75467, 93655, 142296,
    32959, 41711, 93677, 93685, 86588, 248308, 22583, 37559, 3908, 248823, 3947, 107850, 166109,
    87009, 96516, 3984, 46349, 103365, 22614, 83738, 103412, 4039, 46357, 4059, 13916, 55411,
    194323, 108972, 78184, 13410, 204322, 147579, 131688, 4157, 40299, 111652, 124464, 62566,
    72197, 61686, 13959, 75546, 79290, 249810, 41450, 167345, 83784, 141636, 97395, 175703, 62608,
    222370, 194358, 13516, 32552, 32985, 235569, 169127, 97593, 91701, 11549, 203651, 203451,
    108045, 12721, 93782, 40370, 87101, 179197, 158460, 96848, 72317, 55551, 146621, 101055,
    91744, 12911, 208410, 63682, 30641, 185984, 32576, 105482, 97759, 236630, 30740, 132167,
    82060, 23781, 92624, 23807, 109066, 249989, 169759, 14357, 109072, 98080, 317495, 310904,
    242475, 176161, 305293, 109210, 106155, 108229, 291748, 42345, 14897, 254457, 256131, 305000,
    252848, 137537, 320464, 42622, 148392, 310973, 148430, 5922, 280779, 276285, 191942, 182658,
    231782, 270117, 233844, 218884, 89572, 126829, 35385, 283991, 57715, 273043, 236752, 153458,
    237388, 302922, 229165, 280158, 255610, 48240, 17692, 305752, 195899, 273924, 292423, 183106,
    312344, 92213, 171458, 247487, 211717, 58465, 212883, 222892, 247563, 18705, 221245, 101385,
    178302, 109317, 306670, 192512, 197906, 108512, 101629, 247872, 325034, 183534, 319700,
    298382]
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [13, 28290, 35113, 27261, 58966, 145133, 49443, 75827, 28306, 35216, 231911, 142827, 20268,
    245799, 52733, 33510, 1342, 198810, 1346, 8224, 80407, 82845, 35889, 59742, 118180, 213534,
    81925, 28921, 46265, 60905, 168928, 141202, 48037, 39580, 102362, 154352, 212523, 25756,
    21428, 32800, 76871, 61891, 156754, 20650, 70166, 203342, 52399, 100336, 74828, 96196, 47356,
    85583, 145000, 77138, 27524, 213082, 48602, 9834, 1236, 172143, 203517, 61884, 191193, 92596,
    280491, 13430, 40847, 96600, 199130, 175691, 221785, 96840, 207741, 122210, 146569, 63980,
    73040, 56092, 152750, 329030, 82108, 14242, 41916, 244085, 104315, 272520, 186517, 191888,
    230811, 75712, 307212, 190214, 297291, 149896, 141057]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8090]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27343, 70223, 187, 47152, 145133, 197, 49443, 8283, 48371, 52733, 8224, 91160, 50765, 27455,
    569, 20268, 102362, 39685, 110308, 294280, 25802, 48037, 85505, 33233, 20991, 168077, 9561,
    100336, 142222, 75873, 80585, 4850, 261585, 183657, 8442, 82845, 36363, 100425, 38868, 3199,
    60905, 168928, 23126, 2552, 102379, 390, 992, 142846, 21119, 1426, 110059, 198810, 25865,
    76871, 48602, 965, 81966, 141489, 84951, 11377, 108637, 29769, 101783, 3795, 96502, 103436,
    154143, 245641, 96840, 132027, 20650, 479, 249730, 29423, 96179, 52399, 27552, 96198, 52862,
    217211, 59569, 76973, 131057, 151109, 33598, 276360, 203517, 235032, 10604, 93116, 85005,
    33816, 80656, 97100, 86532, 72754, 107817, 63233, 101815, 102435, 48970, 131508, 199293,
    13430, 268758, 145039, 221785, 83835, 41461, 27618, 101018, 97709, 152750, 91791, 291690,
    230305, 41908, 244085, 326181, 14599, 5398, 240834, 104309, 5691, 233042, 170025, 5909,
    160123, 92644, 113950, 57198, 296589, 292279, 307212, 49868, 195727, 90069, 305803, 101904,
    183215, 249478, 108415, 101452, 291784, 299649, 100118]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [28290, 31649, 27343, 20123, 240039, 69931, 47152, 25578, 197, 35596, 28306, 8224, 75827, 25494,
    27455, 118180, 569, 20268, 93267, 48371, 198561, 59137, 35216, 82845, 79342, 39580, 151325,
    205998, 4850, 183657, 50765, 222364, 992, 70693, 38868, 28921, 122296, 390, 21119, 100336,
    74828, 25756, 32800, 142222, 76871, 9561, 9834, 29459, 156754, 130774, 3879, 96502, 55337,
    96840, 20650, 32675, 48037, 20700, 203342, 110059, 217211, 70971, 145000, 123790, 203517,
    191193, 311374, 29251, 217509, 230926, 109449, 111314, 163416, 137848, 97100, 63145, 242038,
    86532, 63231, 63233, 101815, 40675, 232573, 13430, 268758, 222455, 41104, 73040, 152750,
    71660, 280529, 244085, 98250, 240834, 5691, 310692, 160123, 92644, 230811, 292279, 57661,
    297291, 49868, 273145, 44716, 18568, 106878, 165309, 211780, 108415, 291784]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [8090]
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [20106, 35111, 47946, 203127, 32228, 47089, 84765, 95, 92357, 154035, 79218, 48324, 197998, 296,
    8283, 70073, 49936, 102554, 109803, 350, 150788, 102570, 8423, 25906, 59268, 95829, 32741,
    115900, 425, 130990, 171798, 39316, 48366, 32390, 48403, 79643, 39295, 218111, 145255, 28513,
    245072, 150885, 269037, 109854, 108755, 183637, 70386, 39375, 196925, 108778, 28669, 175150,
    154009, 52773, 145657, 102736, 110296, 85505, 33233, 27728, 96063, 102910, 27552, 71682,
    163313, 94607, 47428, 71092, 223837, 198810, 183667, 52674, 71069, 116321, 168121, 76996,
    231959, 95263, 104607, 21357, 1276, 102362, 47290, 39566, 39685, 203364, 26084, 59800, 163227,
    240482, 102616, 94185, 47415, 76107, 75063, 218184, 102675, 9413, 145303, 276672, 163257,
    151061, 27749, 102629, 85524, 171941, 107490, 52763, 145497, 253921, 929, 288253, 70520,
    47210, 247953, 100425, 1349, 92995, 217131, 33603, 156427, 60207, 947, 135327, 33675, 150980,
    9961, 1056, 95965, 84884, 95931, 39541, 47998, 20987, 61153, 142238, 50170, 183693, 46019,
    224286, 235727, 50191, 146747, 93578, 158177, 151957, 213482, 146084, 131230, 151353, 3177,
    146713, 131156, 124003, 80585, 107609, 92544, 10860, 83026, 3287, 253956, 281590, 146032,
    191317, 203424, 92570, 26510, 96127, 136765, 191236, 229326, 191201, 278002, 249779, 108808,
    181985, 216272, 131300, 131204, 265510, 120673, 85833, 63070, 84951, 175428, 229101, 231324,
    152079, 10451, 173851, 110516, 129144, 229265, 154966, 163510, 169033, 284267, 172335, 23227,
    110984, 34111, 212611, 29746, 199611, 204856, 158308, 182172, 212543, 107821, 230707, 102976,
    111910, 112545, 158816, 87353, 22063, 184614, 41506, 131371, 91387, 180265, 138317, 124593,
    261078, 172275, 61042, 71345, 172008, 3535, 146199, 219553, 151573, 41256, 146210, 199784,
    119045, 163825, 83579, 95353, 107766, 163573, 54722, 296892, 165775, 131627, 102090, 107788,
    219045, 102933, 214434, 97158, 40615, 48876, 105078, 63158, 82627, 2594, 3747, 169394, 41379,
    53892, 102950, 3859, 23465, 123205, 86981, 103340, 37568, 40763, 142924, 50086, 40918, 121776,
    253559, 219512, 169112, 41461, 96691, 112466, 41493, 63528, 156807, 41021, 131762, 26984,
    199731, 87101, 81181, 56045, 197623, 54194, 55662, 158843, 249718, 97759, 122310, 288987,
    122395, 26194, 222711, 94535, 75451, 141518, 222422, 29688, 11976, 138426, 299148, 62133,
    97096, 172500, 2487, 91466, 87224, 2554, 48927, 277347, 249879, 237814, 163927, 105123,
    155017, 193477, 26793, 167339, 2726, 263467, 103352, 175332, 212167, 199265, 225008, 87009,
    194080, 189953, 249188, 87300, 108971, 131686, 22650, 129383, 237755, 48168, 62503, 50874,
    72868, 147142, 229614, 242078, 205922, 142304, 158677, 12473, 155302, 40954, 128395, 147245,
    228432, 164008, 152554, 62785, 154157, 245462, 102454, 108045, 116688, 61831, 141671, 122210,
    4496, 13639, 96870, 32420, 87148, 235093, 87383, 3039, 41593, 71281, 85844, 172319, 22515,
    83630, 158026, 96502, 12242, 248823, 54023, 23535, 102435, 40806, 21994, 63383, 40309, 158703,
    146483, 13620, 30594, 47812, 41798, 87156, 12923, 4624, 169173, 172655, 165553, 64024, 261710,
    30704, 286566, 310132, 139181, 225157, 97882, 261750, 164142, 34464, 199947, 205181, 158977,
    218636, 248858, 249971, 166816, 87602, 41846, 235120, 251945, 257779, 310157, 105800, 91836,
    307715, 30848, 98134, 172726, 216537, 250042, 101162, 310171, 14513, 14542, 293116, 64718,
    168531, 283249, 287332, 237160, 108133, 310180]
private theorem eq15c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [214854, 159433, 14622, 5448, 310774, 98298, 314708, 232819, 196495, 137473, 5469, 225536,
    328831, 278299, 256462, 258915, 310206, 299336, 98480, 106198, 314020, 109219, 98575, 98597,
    290935, 23895, 14905, 200493, 220104, 254400, 14929, 242573, 254506, 42501, 325430, 42549,
    287678, 220158, 49168, 24079, 106394, 320298, 258014, 170046, 132957, 15105, 283658, 240294,
    31010, 310975, 5922, 310225, 200758, 92644, 101856, 233247, 311784, 81431, 148462, 66075,
    248418, 125579, 322096, 261998, 125587, 15396, 24218, 216592, 222763, 235322, 229014, 15476,
    197577, 306002, 139805, 246660, 139870, 66398, 139873, 170378, 226052, 34648, 56354, 84289,
    176685, 66430, 160385, 186795, 246690, 221936, 42739, 250435, 300765, 6160, 269669, 317989,
    129028, 277381, 122234, 312555, 262157, 274678, 263620, 310289, 327877, 298720, 307496,
    298749, 307540, 133362, 309382, 42999, 193629, 179640, 66519, 240327, 209484, 192093, 43083,
    297944, 261274, 281946, 282978, 27978, 230560, 269816, 305253, 226257, 316469, 140172, 219017,
    279676, 236380, 265443, 129549, 141995, 136887, 316608, 239626, 300815, 280975, 276546,
    220399, 148592, 193403, 148725, 51123, 323674, 153178, 153212, 153230, 88662, 155654, 201271,
    235429, 113437, 133672, 92065, 67133, 291340, 43722, 67153, 173055, 140487, 295351, 297161,
    43815, 259964, 257121, 310305, 323882, 56781, 196733, 238536, 277451, 226419, 43900, 170648,
    294925, 7041, 140538, 233715, 226483, 143364, 7092, 273435, 265820, 43953, 160888, 305482,
    43987, 293457, 236394, 267385, 306357, 277645, 305548, 292212, 321268, 215371, 279944, 270013,
    236510, 262393, 170886, 67645, 173206, 113950, 262419, 325382, 243052, 315340, 329289, 239699,
    301170, 275227, 314990, 57109, 312737, 300329, 7255, 129242, 57234, 130196, 301824, 258984,
    218895, 209980, 67919, 57418, 322646, 226931, 289541, 316649, 126802, 50512, 283075, 182968,
    134308, 149236, 260127, 293547, 161614, 44242, 222808, 311928, 51145, 275432, 307253, 247295,
    201977, 312651, 173225, 227017, 173552, 49263, 154280, 212017, 44586, 227097, 136541, 227129,
    149800, 140997, 228735, 44634, 280166, 279913, 316041, 103749, 328162, 58221, 253356, 179927,
    175103, 99033, 183106, 210453, 287026, 296405, 99105, 115156, 103880, 171411, 90527, 323214,
    311229, 90590, 310328, 326648, 297657, 127396, 99213, 247480, 262834, 31531, 298450, 68923,
    215964, 243613, 297588, 162434, 18663, 18674, 259220, 299588, 311549, 281333, 205840, 101456,
    79815, 35029, 267858, 99645, 310395, 99765, 183352, 107110, 298569, 306184, 251709, 251725,
    268475, 234707, 312116, 108503, 162849, 19706, 157456, 196866, 308509, 295873, 180232, 315371,
    156279, 115678, 211884, 28269, 102029, 312160, 228058, 153910, 326821, 305941, 183566, 325145,
    302720, 58925, 293992]
private theorem eq15c450 : m15c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16c0 : List Nat :=
  [58932, 25251, 31649, 8166, 20336, 92688, 51616, 25802, 35519, 150903, 192636, 20300, 92985,
    28481, 230849, 320, 47152, 25528, 20279, 8203, 75026, 51775, 82750, 187, 33229, 26317, 272312,
    102377, 183657, 59082, 35203, 91168, 59224, 91160, 47121, 70223, 156680, 150853, 293033,
    122027, 35583, 1686, 479, 102661, 82255, 154020, 447, 39232, 154517, 116350, 52862, 1172,
    91345, 222680, 39856, 21690, 59342, 145374, 101693, 191152, 52102, 224145, 245998, 52369,
    92457, 116060, 257316, 81966, 39599, 52414, 96038, 47356, 144184, 120653, 20857, 80811,
    150950, 107479, 108889, 25688, 77037, 145350, 95205, 224183, 91187, 52138, 60370, 93360,
    218193, 1483, 102838, 145000, 157588, 207811, 27524, 118261, 9428, 35960, 95946, 102762,
    39733, 154591, 52399, 25938, 184479, 102732, 100447, 116155, 151109, 33598, 28822, 83469,
    190562, 129950, 218210, 22320, 310460, 77977, 992, 71201, 48554, 21675, 30001, 91311, 283220,
    9750, 82990, 145323, 21303, 85561, 4803, 168942, 208025, 75254, 131191, 172192, 94489, 40063,
    211335, 130407, 268750, 156917, 40086, 123634, 169338, 3733, 158296, 100942, 158745, 145664,
    216245, 131057, 189847, 96218, 60733, 101757, 223607, 80425, 151413, 60930, 107619, 86819,
    2070, 191434, 53391, 40466, 173916, 169529, 40156, 180423, 104239, 47475, 151588, 41274,
    265561, 11893, 185869, 80907, 172086, 62303, 96492, 55104, 107679, 46339, 78215, 219709,
    158732, 272287, 96179, 168839, 10051, 29438, 1251, 75111, 101701, 198893, 144592, 199027,
    41196, 197038, 2037, 146022, 194409, 77092, 147473, 53398, 48771, 174868, 1847, 174922, 40540,
    4850, 40171, 62014, 224322, 249620, 54573, 45891, 154750, 54616, 11299, 29648, 61610, 103161,
    55903, 297696, 97059, 182122, 107793, 103229, 54971, 259599, 236595, 163913, 96469, 93677,
    96512, 78110, 23511, 40713, 131508, 203630, 103414, 12320, 105237, 23554, 22659, 268759,
    145039, 107964, 108988, 167345, 124949, 304313, 77328, 257737, 136363, 93774, 246385, 158472,
    4523, 22082, 101055, 97727, 203312, 4727, 63039, 48479, 25865, 120439, 218736, 313912, 223973,
    138340, 85907, 169306, 10786, 163522, 94577, 54691, 136789, 94236, 85005, 219643, 34131,
    158519, 167217, 116581, 41296, 86907, 41336, 199847, 97200, 112311, 34267, 131847, 253544,
    121748, 97271, 212189, 236952, 96532, 175669, 79425, 48996, 49019, 225031, 129406, 109007,
    120599, 310593, 40997, 158137, 154186, 203651, 174743, 48700, 96848, 111208, 51074, 79737,
    146670, 75016, 4756, 186130, 256640, 82069, 41867, 30845, 143272, 244622, 310680, 82537, 5253,
    314293, 319815, 311668, 34533, 139539, 280669, 200418, 301117, 290919, 319621, 257969, 15051,
    172755, 153033, 98847, 272571, 206859, 238184, 148431, 176606, 287753, 293259, 160162, 186652,
    189365, 181240, 174285, 228509, 283286, 310750, 262047, 160294, 278383, 125806, 160475,
    265462, 31126, 286714, 266557, 277571, 164671, 325897, 282004, 203928, 269915, 177313, 170582,
    226358, 308194, 164690, 16250, 6961, 267256, 160808, 24530, 281001, 304005, 303175, 226497,
    240869, 160899, 174380, 67358, 284434, 273812, 285296, 211507, 82368, 325913, 288813, 67545,
    255063, 170899, 89266, 212234, 322383, 294694, 226806, 135675, 279823, 195521, 231123, 206491,
    177755, 303292, 304110, 153632, 263561, 161952, 161977, 92662, 243499, 212813, 99050, 219059,
    212843, 325184, 58403, 247457, 262829, 99241, 192408, 262862, 222892, 127624, 202805, 276474,
    239176, 99724, 135115, 167958, 288351, 156645, 150349, 285799, 228937]
private theorem eq16c0 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -4, -1) (1, 0, 1)
  c16c0 = m16c0 := by decide +kernel
private noncomputable def c16c450 : List Nat := [108512,267944,100037,273947,320728,45657]
private theorem eq16c450 : m16c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -4, -1) (1, 0,
  1) c16c450 = m16 := by decide +kernel
private theorem eq16 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -4, -1) (1, 0, 1)
  (c16c0 ++ c16c450) = m16 := (fastChain eq16c0 eq16c450)
private noncomputable def c17 : List Nat :=
  [35103, 47087, 45695, 47609, 184422, 217031, 100213, 39220, 173649, 104154, 82845, 95903, 28601,
    36476, 184038, 198561, 31770, 163184, 8581, 198465, 48371, 74718, 51945, 222349, 45724,
    184054, 70162, 95710, 52053, 33282, 39520, 76130, 70481, 1334, 39615, 118973, 32704, 45747,
    45795, 9178, 76013, 168034, 28631, 173688, 277501, 9834, 33992, 157867, 10760, 59161, 25655,
    47150, 48037, 120273, 60472, 116772, 9071, 110059, 93399, 39789, 84840, 60264, 131051, 20938,
    213090, 258737, 61170, 46287, 203410, 60905, 205788, 229502, 2391, 130574, 46091, 45864,
    46120, 48863, 96393, 199556, 11412, 163441, 4039, 107701, 165544, 71164, 158812, 96890, 76836,
    21119, 71671, 52606, 96198, 52425, 70987, 45776, 181866, 269257, 141489, 92527, 285099, 23144,
    166709, 55782, 96410, 54776, 183708, 86474, 111499, 172526, 3624, 232397, 158332, 4908,
    124401, 197632, 241971, 62434, 72853, 281638, 35734, 80020, 86657, 138797, 97595, 48186,
    71578, 245048, 77345, 72317, 51066, 287544, 11627, 117441, 135377, 320901, 249961, 87819,
    311639, 176120, 159394, 329700, 205289, 290248, 5704, 287630, 276409, 246545, 93954, 191961,
    262366, 183890, 57022, 267446, 7238, 226844, 278730, 295191, 307235, 161757, 326834, 58122,
    98998, 74129, 249102, 262768, 305810, 74272, 222926, 271796, 115633, 289839, 74486]
private theorem eq17 : m16 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [36309, 51550, 69874, 94136, 47087, 20181, 228189, 70404, 32871, 59161, 51829, 35653, 70162,
    51945, 188274, 33262, 240071, 28601, 184038, 198465, 8581, 36478, 157562, 25655, 52053,
    277681, 228173, 28349, 25563, 28567, 110090, 279487, 270, 120428, 171868, 36659, 20397, 95710,
    122013, 76836, 52713, 93399, 53122, 217484, 60458, 60275, 9275, 39220, 59199, 1334, 52546,
    166520, 168954, 82433, 11789, 224312, 50213, 146230, 152191, 172409, 224580, 53855, 3624,
    71164, 145523, 151183, 96196, 35889, 1190, 52425, 1895, 52960, 41207, 60612, 229502, 2277,
    1836, 144500, 235032, 46091, 10764, 46120, 217306, 71494, 191464, 23418, 163441, 169568,
    86474, 117099, 277310, 48897, 124692, 97239, 55031, 158717, 33949, 138797, 104906, 253406,
    4465, 37752, 287544, 257711, 4654, 56071, 120852, 135377, 170443, 269773, 327736, 149080,
    275096, 160927, 260031, 233802, 57008, 255076, 276984, 164857, 7238, 161757, 326834, 153626,
    98998, 119658, 298553, 249102, 231691, 304133, 262768, 213805, 289839]
private theorem eq18 : m16 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [204286, 94136, 49439, 45695, 20194, 85102, 27339, 39188, 20959, 70404, 113, 35653, 45724,
    228173, 217469, 27432, 25495, 228189, 173649, 189803, 184038, 20707, 163184, 95899, 240914,
    32871, 8762, 70481, 277, 25655, 198519, 48346, 194183, 8719, 22156, 77159, 48371, 92349,
    95710, 33280, 82449, 70717, 1229, 145177, 8352, 8926, 155076, 75043, 1155, 47629, 116789,
    1188, 168034, 137988, 118615, 46091, 268331, 10764, 34086, 119935, 29423, 70769, 154363,
    70829, 70987, 60232, 277501, 33992, 166520, 258737, 61170, 10083, 39999, 21894, 2341, 48863,
    218229, 172409, 224580, 116998, 53851, 2611, 93685, 33850, 32092, 237547, 72942, 28349, 60472,
    70878, 1381, 116772, 9071, 48056, 145523, 31918, 1294, 52713, 71671, 52604, 145450, 45967,
    211209, 32785, 151075, 84840, 28752, 173688, 203287, 128241, 248340, 147446, 10319, 146768,
    2102, 2125, 211225, 50072, 82433, 3446, 2277, 1836, 2323, 144500, 235032, 121473, 166709,
    166189, 23418, 173992, 97134, 35727, 41711, 240829, 124692, 3827, 212633, 129445, 12281,
    87272, 50235, 4019, 239443, 40827, 72190, 205107, 2890, 124498, 207437, 107742, 132109,
    147657, 80797, 112633, 158812, 76346, 151302, 32125, 214676, 87819, 108667, 176120, 159394,
    14655, 109246, 42543, 246545, 164511, 315839, 73548, 327736, 318197, 126030, 148537, 254772,
    274957, 180344, 57008, 255076, 276984, 164857, 327907, 44003, 226844, 58122, 119658, 249102,
    290608, 305810, 241807, 153871]
private theorem eq19 : m16 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35103, 204286, 8124, 27254, 47087, 85102, 27343, 39188, 113, 69931, 198465, 184422, 189803,
    70404, 31770, 36478, 59161, 95903, 228189, 39220, 77117, 245621, 27432, 48371, 35653, 8719,
    39520, 45724, 184054, 33280, 1229, 79668, 20707, 9071, 70769, 47629, 9708, 123917, 268331,
    217031, 8352, 32704, 47150, 155076, 1294, 52713, 154363, 1188, 151075, 84840, 77159, 9834,
    166520, 11789, 3580, 46091, 48863, 107701, 147657, 28349, 45747, 120273, 60472, 70878, 116772,
    39580, 48452, 32785, 142222, 28752, 219278, 70481, 33992, 20938, 213090, 258737, 141489,
    147446, 10319, 242126, 3446, 1836, 144500, 53561, 241387, 224253, 166709, 46120, 36946,
    183708, 86474, 97134, 124401, 4019, 241971, 13458, 96652, 132109, 35734, 37682, 86657, 32125,
    158967, 274286, 14443, 87819, 159394, 14655, 276409, 182691, 58122, 98998, 119658, 297812,
    285738, 241807]
private theorem eq20 : m16 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21c0 : List Nat :=
  [94136, 38708, 109763, 228173, 32663, 51590, 145177, 51616, 35519, 20336, 20460, 39212, 150903,
    27432, 20300, 364, 198002, 28481, 192661, 25528, 20279, 25495, 82750, 35653, 75026, 277, 270,
    25655, 47961, 59082, 32871, 272312, 51775, 70404, 412, 102379, 79602, 25802, 8352, 91168,
    50761, 28349, 92349, 104154, 27458, 120428, 48492, 157504, 51433, 51829, 95710, 85141, 150853,
    122013, 85273, 223591, 721, 175161, 22156, 116060, 70223, 8581, 93019, 168672, 223021, 70551,
    123614, 293037, 1686, 198519, 20397, 196973, 52848, 203358, 75101, 60458, 25853, 163184,
    59312, 39232, 145374, 129095, 173649, 47629, 96038, 1895, 85581, 52296, 116155, 137988,
    224183, 9428, 70599, 279487, 39380, 60472, 123139, 52399, 93399, 1174, 82255, 145350, 196333,
    277681, 150975, 25563, 145267, 110367, 108889, 168839, 102661, 91496, 1605, 168034, 118261,
    283446, 35960, 207318, 29438, 93350, 48056, 145523, 93360, 53122, 21690, 171843, 197207,
    277501, 85561, 36659, 52138, 1381, 35621, 205880, 75043, 52604, 212082, 218193, 1190, 70987,
    77027, 173688, 145323, 75111, 116168, 166520, 154591, 152191, 21213, 21675, 1251, 47337,
    222680, 52713, 145450, 3119, 9377, 151109, 60275, 103106, 128241, 9275, 141331, 72500, 151413,
    107619, 50072, 107549, 123634, 166189, 146230, 147542, 158296, 151050, 3089, 71671, 116350,
    96196, 48471, 116789, 35889, 52425, 70829, 91345, 151075, 145625, 46212, 230396, 27524, 1237,
    151343, 49593, 61170, 83431, 166150, 1750, 228379, 92846, 151945, 211225, 60612, 144500,
    146136, 163381, 180423, 151588, 146963, 10786, 218229, 61610, 172409, 163852, 169568, 169338,
    2611, 3733, 165861, 55031, 147034, 152351, 78215, 119935, 207437, 174945, 151123, 102732,
    92811, 1488, 143773, 10827, 199027, 82481, 154092, 75256, 131191, 52960, 146060, 147477,
    130407, 53398, 82433, 173916, 246053, 3446, 61431, 48771, 229111, 30120, 214088, 2341, 110756,
    151510, 224312, 39936, 212564, 11192, 180282, 154750, 29648, 23273, 212130, 54638, 218113,
    231492, 55903, 34129, 224580, 182122, 172086, 291655, 157981, 53855, 199847, 48888, 3655,
    100900, 251926, 124692, 97239, 100934, 93685, 91656, 223447, 62303, 55104, 30452, 192857,
    47780, 63847, 79999, 40661, 107679, 78102, 40713, 203630, 107964, 112393, 72942, 124498,
    168422, 136363, 219709, 158812, 22082, 56071, 56107, 152736, 4727, 63039, 83384, 145664,
    71201, 145605, 25688, 110308, 203287, 155127, 41196, 10083, 218740, 77201, 146022, 10361,
    155193, 85794, 168954, 169244, 122402, 2277, 53483, 1836, 145852, 4850, 146883, 10764, 230904,
    172367, 219600, 94577, 54691, 23418, 297696, 86014, 158519, 290725, 54844, 30333, 72724,
    41296, 175466, 86907, 3668, 112279, 48897, 32062, 37443, 212633, 48142, 192886, 46141, 48936,
    101733, 55268, 87272, 96512, 214493, 175497, 50235, 175669, 4965, 40827, 48996, 225031,
    147129, 123668, 72190, 117306, 146389, 138721, 138432, 205107, 77328, 263210, 23623, 63480,
    132109, 154143, 33949, 263484, 147276, 158137, 203651, 112537, 104906, 246385, 174741, 151761,
    76346, 151302, 23662, 76068, 155365, 94387, 37752, 119275, 257192, 146649, 146670, 117441,
    146703, 182248, 112711, 253700, 84000, 312446, 125089, 82069, 186222, 278224, 143272, 223938,
    64587, 87819, 64612, 245697, 152758, 320939, 147731, 176120, 159394, 65048, 51089, 84148,
    179445, 5504, 176271, 209045, 5584, 139522, 280669, 257909, 236292, 290952, 176376, 176389,
    282644, 148195, 164387, 169982, 109246]
private theorem eq21c0 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -4, -3) (1, 0, 1)
  c21c0 = m21c0 := by decide +kernel
private noncomputable def c21c450 : List Nat :=
  [42543, 176452, 291992, 319692, 323155, 153045, 302770, 148431, 5958, 174234, 254590, 218332,
    122700, 273917, 133186, 172924, 164535, 181241, 315839, 73548, 194797, 228509, 88276, 56276,
    42721, 306918, 170443, 309987, 269773, 327736, 160475, 284647, 43064, 56482, 259802, 160492,
    294029, 194974, 286310, 287814, 31118, 299173, 280838, 254772, 300843, 296263, 149080, 231115,
    160808, 155791, 16407, 160899, 67358, 160927, 226571, 211507, 228605, 126472, 113787, 56983,
    174447, 180344, 209914, 57008, 255076, 276984, 164857, 95018, 130834, 161280, 326120, 212234,
    275243, 279823, 195521, 327907, 279181, 137716, 323101, 261337, 57577, 149285, 262559, 285689,
    134536, 198381, 320157, 171052, 149689, 24769, 153626, 161952, 307322, 119658, 304133, 212843,
    262768, 101320, 326890, 190382, 222892, 38503, 183234, 58539, 178375, 202805, 252372, 178438,
    135115, 216176, 294962, 288351, 46939, 189692, 153871, 327206, 288238, 58807, 19893, 239890]
private theorem eq21c450 : m21c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -4, -3) (1, 0,
  1) c21c450 = m21 := by decide +kernel
private theorem eq21 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -4, -3) (1, 0, 1)
  (c21c0 ++ c21c450) = m21 := (fastChain eq21c0 eq21c450)
private noncomputable def c22 : List Nat :=
  [36309, 69874, 51550, 94359, 20181, 25251, 8166, 20959, 198465, 48300, 85119, 8203, 70162,
    153980, 51945, 74718, 240071, 100213, 33262, 118524, 35583, 188274, 82990, 236063, 154020,
    184038, 230849, 91160, 47267, 39733, 183657, 51890, 39856, 52546, 52509, 123110, 1643, 168775,
    171868, 107479, 40573, 8532, 52102, 224145, 39599, 10051, 9690, 166090, 92457, 151183, 141237,
    1334, 47356, 102838, 212523, 95205, 208025, 147465, 218210, 191434, 310460, 77092, 53391,
    77977, 172227, 174868, 61090, 50213, 214301, 71164, 198706, 25938, 184479, 157562, 32785,
    116820, 10985, 207195, 166166, 168171, 11755, 229502, 94526, 145783, 205044, 235032, 94645,
    54616, 230750, 71494, 34086, 219643, 163441, 116581, 131646, 79976, 54971, 75522, 163913,
    34309, 138797, 155337, 4523, 51074, 4654, 174285, 303109, 209378, 266416, 226497, 240869,
    272893, 285296, 308279, 118837, 7238, 16786, 135675, 323242, 58151, 296386, 212813, 247457,
    231139, 32192, 108512, 58736, 289839]
private theorem eq22 : m21 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [36309, 69884, 51536, 59027, 94359, 20181, 115795, 198488, 25251, 198465, 48300, 85119, 70162,
    153980, 59001, 165453, 240914, 240071, 74718, 118524, 100213, 207699, 33262, 168757, 32306,
    277662, 189165, 20959, 47267, 116064, 163209, 183657, 52102, 70371, 141285, 70620, 92823,
    154020, 115884, 51890, 141237, 145462, 52509, 123110, 1643, 52546, 168128, 40573, 8532, 76836,
    203250, 9690, 35262, 52626, 212523, 33637, 53391, 172227, 61060, 214301, 34086, 244001, 71164,
    163778, 147395, 47321, 52412, 10051, 157562, 116319, 116230, 166090, 151183, 32785, 154803,
    116820, 147465, 166166, 11755, 229502, 94526, 174868, 61090, 235032, 168991, 94645, 230750,
    119177, 71494, 219643, 53832, 158052, 54970, 75522, 163913, 87246, 96469, 117164, 83855,
    155337, 55520, 303109, 43837, 272893, 94977, 308279, 323242, 136625, 296386, 231139, 173328,
    58736, 289825, 150607, 150630]
private theorem eq23 : m21 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [51536, 69874, 49901, 49439, 94359, 20181, 20194, 59027, 115795, 20959, 198465, 145158, 207108,
    74718, 8166, 32306, 118524, 228189, 240914, 48346, 240071, 47267, 92688, 100213, 240464, 1398,
    230849, 320, 48371, 245620, 165453, 85314, 141237, 82990, 163209, 85100, 51890, 8762, 306330,
    70765, 1155, 116064, 70717, 52509, 157621, 49508, 192763, 35262, 31918, 145462, 82449, 123110,
    1643, 235874, 157742, 214301, 111378, 191454, 3827, 245998, 52355, 52412, 1517, 116772,
    203250, 9690, 166090, 1292, 49977, 1481, 52626, 1583, 32785, 212523, 107479, 1913, 248340,
    60905, 116820, 2086, 146074, 166166, 61090, 1866, 249620, 146252, 34086, 158232, 94236, 85005,
    266656, 185880, 54970, 87246, 33850, 143507, 37107, 147385, 77345, 146620, 4579, 147395,
    32125, 283374, 221815, 153020, 34589, 300658, 316147, 164563, 137693, 167023, 94977, 118837,
    226806, 135675, 228659, 255806, 290608, 259200, 150304, 267966, 289825, 150607, 51417]
private theorem eq24 : m21 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [49439, 25251, 207108, 31649, 45695, 20194, 85102, 8166, 92985, 20959, 320, 45724, 47135, 8203,
    187, 228189, 240914, 48346, 91160, 35213, 189803, 240071, 230849, 240411, 28786, 156680,
    109942, 92688, 8719, 35583, 155076, 207902, 183657, 49508, 25938, 9067, 31918, 1155, 216245,
    80811, 122342, 2086, 8762, 52102, 33280, 52355, 52412, 70717, 100447, 194183, 70481, 163209,
    245998, 39585, 184475, 1398, 35262, 1292, 70769, 21146, 82449, 52509, 34086, 447, 21660,
    203250, 91311, 145462, 102838, 9144, 32785, 157621, 95205, 21573, 198893, 248340, 116816,
    116385, 154910, 174868, 40540, 214301, 240829, 3827, 12188, 46339, 147395, 50344, 52369,
    10051, 110059, 49977, 1481, 47356, 235874, 9750, 82990, 39733, 2005, 104562, 198973, 10985,
    2045, 2102, 194409, 191434, 146809, 2250, 211247, 2323, 40156, 1866, 249620, 121473, 45891,
    11299, 36910, 71494, 191454, 94236, 85005, 173992, 266656, 54971, 259599, 163913, 33850,
    121748, 12281, 96532, 103392, 63361, 108988, 5034, 2890, 147657, 120599, 143507, 112633,
    158745, 46172, 14027, 4579, 32125, 41867, 225317, 139539, 257969, 172755, 98847, 34589, 98871,
    174285, 160294, 294074, 215142, 51318, 226497, 240869, 285296, 237426, 226806, 255806, 290608,
    219059, 58403, 309791, 285799, 267966, 150607]
private theorem eq25 : m21 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 204286, 207108, 20194, 64, 8166, 51579, 192661, 150, 51616, 85100, 137, 59021, 45724,
    92985, 230849, 320, 8223, 27339, 39188, 20460, 187, 145177, 20959, 35653, 170, 20279, 207902,
    35519, 20300, 272312, 92349, 70404, 35213, 39212, 51775, 27458, 27432, 79602, 240914, 48346,
    150853, 95710, 49508, 25495, 8352, 240411, 93019, 109942, 211182, 32663, 39232, 223021, 85314,
    280366, 8762, 35583, 447, 277, 228189, 8644, 189803, 8719, 116060, 28349, 154363, 48371, 1449,
    216245, 310107, 122342, 196333, 70481, 277501, 33681, 207318, 70223, 198519, 47337, 47629,
    194183, 110367, 39585, 168839, 96196, 1155, 1686, 104482, 224183, 21036, 283446, 166520,
    163209, 36562, 33280, 52355, 22156, 35262, 70769, 212082, 74823, 1174, 1188, 82449, 70717,
    1895, 21275, 151075, 235874, 82990, 1237, 33619, 118678, 245970, 21213, 1507, 145374, 1398,
    145605, 1292, 52713, 75043, 48471, 1481, 145450, 116064, 38887, 32785, 28752, 203287, 151343,
    222200, 21827, 151510, 34086, 61610, 231492, 2611, 3733, 158296, 46141, 214493, 46339, 60472,
    60370, 27673, 25688, 31918, 116350, 93360, 49977, 21146, 145414, 116789, 35889, 110308, 70829,
    9144, 145625, 9115, 248340, 37188, 228373, 22268, 158195, 194409, 155193, 41205, 29526, 61012,
    146809, 60612, 216890, 2207, 3446, 2250, 2277, 48771, 48632, 2323, 2341, 145852, 110756, 2405,
    122358, 121461, 248293, 47475, 268331, 104657, 214301, 212130, 218229, 172409, 55850, 208449,
    191454, 94236, 34129, 158519, 172086, 169585, 182133, 277946, 185880, 54971, 105116, 240829,
    3827, 72772, 147032, 121748, 48936, 12320, 199112, 119256, 146389, 124498, 207437, 151123,
    1381, 1251, 9067, 48056, 145523, 110059, 33977, 9750, 2005, 4794, 151413, 147446, 198973,
    110553, 30039, 124248, 2070, 77201, 131191, 208045, 2140, 116385, 147477, 130407, 118345,
    29205, 168954, 211225, 2191, 48116, 240980, 1836, 282847, 144500, 174922, 40540, 39936, 1866,
    27816, 249620, 22405, 48823, 110863, 71959, 146230, 146963, 54638, 219600, 104719, 111378,
    224471, 172431, 96990, 97002, 100805, 85005, 23418, 219642, 86014, 169338, 173992, 142287,
    266656, 30333, 97134, 86907, 199847, 3668, 112279, 3692, 100900, 259599, 12188, 212633, 33850,
    13250, 223447, 37492, 193338, 230510, 48142, 147072, 82313, 241957, 55268, 87272, 55283,
    80954, 50235, 96532, 4192, 63361, 239443, 225031, 147121, 72190, 168186, 103446, 204918,
    237547, 199133, 111684, 117341, 40864, 111703, 23590, 119935, 109007, 205107, 2890, 240582,
    32125, 280529, 97948, 278224, 5212, 225317, 246433, 159394, 290370, 65196, 218332, 315839,
    194797, 179586, 194814, 316147, 229752, 164563, 192024, 119355, 269751, 128529, 229834,
    286149, 215142, 43333, 312285, 192250, 291643, 215316, 148610, 113787, 290554, 327045, 137693,
    187409, 174447, 180344, 170831, 209918, 255076, 237430, 231600, 130834, 226806, 44049, 185478,
    283491, 17026, 161952, 119658, 196753, 92658, 255806, 290608, 18097, 262768, 38422, 227371,
    241807, 222104, 178438, 162735]
private theorem eq26 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [31649, 115795, 38708, 58932, 113, 32692, 28481, 32306, 192636, 82750, 150903, 217469, 168672,
    45695, 91160, 20707, 156680, 155076, 75026, 95899, 52414, 47135, 8544, 39263, 108889, 52848,
    95205, 137988, 80811, 32871, 116221, 222680, 52604, 144184, 1673, 38794, 151806, 166150,
    223607, 116816, 211335, 174868, 10764, 163852, 103161, 188464, 217172, 40713, 29438, 96038,
    35945, 9131, 21690, 52509, 142222, 168034, 9580, 118615, 143773, 131149, 258737, 157742, 4803,
    10985, 146060, 21894, 3429, 45891, 11299, 265561, 31869, 182122, 199627, 158348, 97239, 93685,
    53943, 23511, 2774, 4019, 182210, 164081, 125089, 82069, 41867, 179445, 302224, 310719,
    200835, 56278, 294147, 292056, 56975, 56983, 297254, 89675, 173290, 305810, 58403]
private theorem eq27 : m26 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [38697, 27241, 115795, 32692, 28481, 32306, 51590, 165453, 38708, 213922, 145158, 168672, 20662,
    189196, 47961, 157504, 223591, 8499, 82750, 28327, 118524, 8526, 245620, 91496, 52296, 39465,
    52412, 157612, 157621, 116168, 32871, 108889, 123139, 222680, 52848, 203358, 96038, 53122,
    21690, 9580, 166150, 157742, 21660, 29438, 203250, 145548, 52880, 52509, 1583, 230396, 168034,
    241333, 85561, 38794, 143773, 10827, 40385, 60555, 180398, 116820, 147465, 75256, 191217,
    25893, 279498, 91437, 61347, 129163, 10764, 123124, 81976, 163852, 169568, 182122, 3655,
    158079, 158348, 97239, 192857, 53943, 30504, 47508, 37606, 182210, 125089, 327196, 152758,
    84148, 179445, 56278, 327736, 292056, 271118, 164835, 95018, 118837, 89675, 17973, 58151,
    173290, 313408, 101320]
private theorem eq28 : m26 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [31649, 38697, 27241, 115795, 58932, 113, 32692, 32306, 165453, 38708, 154020, 213922, 145158,
    168672, 20662, 47961, 109839, 8499, 217469, 28327, 51887, 8526, 155076, 52296, 47135, 39465,
    39263, 157612, 77117, 95899, 245620, 116221, 38794, 157742, 41221, 10764, 188464, 9520, 21660,
    29438, 166504, 52604, 145548, 52880, 35945, 52509, 52523, 1583, 142222, 168034, 9580, 145598,
    241333, 151806, 143773, 258737, 4803, 116816, 147465, 61266, 91437, 21894, 172263, 129163,
    45841, 123124, 81976, 31869, 103161, 169568, 199627, 158348, 97239, 93691, 3845, 11462, 30504,
    23511, 2774, 4019, 136260, 124488, 117313, 236612, 182210, 164081, 125089, 200133, 152758,
    249213, 179445, 302224, 310719, 56278, 292056, 293021, 271118, 16534, 317695, 7567, 58151,
    313408, 68894]
private theorem eq29 : m26 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [31649, 58932, 113, 32692, 76744, 154020, 213922, 192636, 36380, 118944, 217469, 20662, 45695,
    8499, 213, 51887, 241821, 28327, 237441, 39465, 95899, 569, 155076, 47152, 47135, 59224,
    20707, 8544, 142173, 39263, 80811, 91187, 116221, 166504, 96038, 144184, 1642, 1673, 185691,
    157742, 41221, 75332, 31869, 188464, 40633, 30504, 40713, 77117, 224132, 25936, 79342, 52604,
    35945, 47356, 9131, 52509, 52523, 1583, 142222, 145598, 258737, 96091, 4803, 10985, 21781,
    211335, 21894, 2213, 2236, 129163, 244458, 11299, 265561, 103161, 199627, 158348, 93691,
    11462, 3984, 23511, 2774, 124488, 236612, 164081, 142378, 143272, 317091, 30948, 302224,
    56160, 310719, 300696, 125720, 292056, 50492, 293021, 192353, 271118, 16534, 236412, 7567,
    305810, 18383, 285738, 45227, 216115]
private theorem eq30 : m26 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 204286, 58932, 8124, 31649, 20194, 8166, 192661, 85102, 137, 39188, 45724, 113, 92985,
    230849, 320, 76744, 27339, 20300, 20959, 20279, 192636, 8323, 92349, 192613, 145177, 70404,
    36380, 35213, 91160, 77117, 27432, 33229, 26317, 59224, 217469, 479, 28349, 240411, 25495,
    569, 154020, 8544, 39263, 8762, 35583, 228189, 20707, 156680, 189803, 8719, 211182, 47302,
    8926, 47152, 95903, 70769, 1449, 84840, 80811, 39520, 277501, 277, 48371, 447, 144402, 39585,
    47402, 47356, 70481, 35676, 95946, 118615, 70629, 47121, 145374, 155076, 1292, 154363, 35945,
    9131, 20857, 216245, 39644, 91187, 166520, 29423, 33280, 144184, 1686, 1488, 120653, 28822,
    992, 48554, 168839, 25936, 9071, 52713, 96038, 145414, 1481, 70829, 70717, 100447, 82990,
    310107, 60232, 9834, 28921, 33619, 39999, 192752, 70878, 101693, 79342, 166504, 91311, 217211,
    1155, 1188, 1673, 145000, 142222, 33990, 131057, 1237, 228373, 85765, 155172, 211335, 40086,
    3580, 11204, 48863, 41274, 265561, 118708, 36946, 116998, 2611, 240829, 62302, 2774, 245970,
    36562, 116221, 245998, 52369, 1381, 60370, 21119, 110059, 212082, 91345, 21275, 32785, 28752,
    9750, 258737, 96091, 10083, 198973, 222200, 21781, 2070, 131191, 144626, 194409, 191434,
    40049, 2140, 21894, 2236, 3429, 3446, 48771, 174868, 1836, 2341, 40156, 121461, 22407, 10569,
    46091, 53619, 45891, 166709, 169049, 104657, 11893, 22567, 103161, 131489, 169338, 157987,
    138626, 97134, 83634, 188464, 259599, 4908, 33850, 32092, 3971, 40713, 12320, 22659, 13959,
    108978, 167345, 224132, 60472, 184475, 102732, 30001, 31918, 48452, 110308, 33977, 1913, 2005,
    4803, 41196, 131393, 147446, 204997, 2045, 146768, 146022, 2102, 2125, 3353, 29526, 313912,
    173908, 240980, 2277, 138340, 145835, 1847, 144500, 174922, 2426, 229534, 63073, 48806,
    248099, 249620, 147509, 48823, 33736, 86270, 11299, 31869, 104721, 85005, 97014, 23418,
    219643, 173992, 54813, 223694, 93647, 35727, 103229, 54971, 93677, 212633, 93691, 121748,
    3914, 217172, 48936, 129445, 97271, 87272, 236952, 3984, 46349, 23511, 2803, 103381, 50235,
    268759, 34325, 13458, 199133, 117341, 40864, 208305, 240582, 32125, 142356, 97870, 214676,
    143272, 214739, 14443, 314293, 159394, 314569, 155422, 14655, 30948, 302224, 65196, 56160,
    300696, 200835, 189365, 175005, 181240, 174285, 179586, 283286, 160327, 306929, 294074,
    294147, 6399, 265462, 235831, 293318, 189409, 126030, 292056, 148610, 50492, 290554, 304457,
    216702, 180336, 291157, 285630, 130834, 322383, 44108, 161952, 92662, 305785, 255806, 290608,
    309696, 18097, 305810, 99173, 325132, 180012, 285738, 241807, 324019, 127624, 248484, 99743,
    282424]
private theorem eq31 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [27276, 198456, 25251, 69931, 25775, 27254, 82750, 51616, 183657, 39220, 39482, 75026, 32704,
    51775, 35519, 70052, 31770, 71080, 48588, 224183, 20938, 45747, 8450, 39232, 20567, 121986,
    9506, 52606, 39856, 47629, 9715, 102762, 59342, 245621, 198696, 96179, 52414, 21675, 26072,
    116060, 191152, 62014, 191418, 217031, 59561, 241821, 120273, 224145, 29438, 39580, 151075,
    52907, 85561, 151341, 141489, 175416, 208025, 163335, 2213, 71439, 40188, 231000, 85959,
    163522, 35337, 183708, 172086, 182133, 97200, 3733, 41420, 217956, 41433, 27894, 103365,
    22614, 131508, 107701, 48996, 96652, 105672, 41867, 169679, 147730, 268849, 295102, 148551,
    296228, 251014, 255063, 183914, 161221, 38165, 16986, 203951, 58122, 219059, 213882, 25050]
private theorem eq32 : m31 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [207108, 51616, 64, 82750, 272312, 170, 35653, 48346, 150853, 32663, 150903, 35519, 183657,
    223021, 95710, 75026, 51775, 198519, 52848, 1174, 207318, 39212, 70223, 39232, 1398, 116060,
    47629, 38887, 151075, 33681, 102762, 118678, 52355, 96179, 52414, 22156, 48056, 222680,
    102661, 52604, 116350, 96196, 218193, 116789, 283220, 224183, 163209, 223607, 282847, 34086,
    172409, 199627, 111703, 110367, 108889, 1507, 21675, 29438, 39580, 25688, 145523, 120439,
    122342, 203287, 85561, 151343, 151413, 2086, 155193, 61012, 211225, 23041, 110756, 104719,
    61610, 100805, 55903, 182122, 172086, 3733, 53943, 48996, 23590, 119935, 207437, 164081,
    41867, 169679, 274299, 225317, 218866, 315839, 269751, 312285, 51318, 113787, 251014, 89675,
    173290, 219059, 309791, 213882]
private theorem eq33 : m31 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [207108, 27272, 198456, 25775, 32692, 27254, 64, 51616, 170, 213922, 272312, 237441, 48346,
    45741, 79246, 39482, 150853, 213, 198519, 39465, 39232, 280366, 71080, 287534, 35519, 51775,
    70223, 20567, 9506, 47629, 38887, 151075, 105, 39212, 79602, 241821, 1055, 52355, 47326,
    48056, 25688, 96196, 1642, 1583, 185691, 163209, 118678, 27458, 110367, 108889, 39580, 22156,
    145523, 144417, 122342, 203287, 131024, 33681, 151341, 248340, 2086, 124069, 272340, 158195,
    155193, 146801, 2213, 23041, 2304, 104591, 112111, 231449, 104719, 34086, 61610, 182133, 3733,
    158348, 11462, 40633, 136260, 119256, 96652, 119935, 274299, 225317, 268849, 229676, 225921,
    214055, 269751, 196949, 6762, 262348, 113787, 7567, 17026, 297812]
private theorem eq34 : m31 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [27276, 198456, 35178, 64, 69931, 25775, 32692, 39220, 27254, 183657, 170, 47966, 35126, 28439,
    45741, 31800, 20470, 75026, 79246, 213, 8448, 39482, 59344, 163158, 71080, 9427, 27456, 20567,
    9506, 52606, 47629, 191166, 102762, 53277, 70052, 79602, 45757, 52094, 180605, 198696, 96179,
    48056, 38887, 185645, 33681, 118678, 199805, 222651, 59342, 121986, 241821, 52414, 39580,
    76125, 102817, 35889, 21162, 1583, 9191, 9715, 122342, 151341, 102709, 248340, 268529, 175416,
    2086, 272340, 163335, 2213, 23041, 11231, 231000, 104719, 183708, 137329, 97244, 41420, 41433,
    27894, 136260, 96652, 119935, 117377, 41867, 268849, 298063, 214055, 43107, 51316, 195367,
    81588, 114008, 38165, 203951, 7567, 50583]
private theorem eq35 : m31 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [35103, 25251, 47087, 47089, 47152, 27339, 20321, 75811, 183657, 95478, 33229, 26317, 47121,
    48371, 230849, 70030, 320, 79170, 197, 233, 217031, 45724, 25906, 48037, 45747, 8450, 479,
    32704, 95829, 390, 50765, 198561, 31770, 95849, 156680, 95881, 95903, 196925, 154001, 8892,
    82845, 48366, 39220, 245621, 144160, 47180, 185655, 9079, 168714, 122027, 25627, 39410, 45795,
    992, 120273, 33282, 39520, 245998, 85505, 52606, 52775, 48452, 48479, 39789, 116772, 71069,
    27552, 92457, 96038, 20991, 184475, 91297, 110059, 76013, 9834, 33992, 252459, 85561, 276360,
    151057, 96021, 100370, 107528, 35241, 131057, 151109, 294280, 142664, 95946, 52216, 21119,
    102724, 1481, 102740, 60146, 20908, 116088, 279992, 59850, 47290, 30001, 96069, 70481, 26419,
    91187, 29423, 52369, 10051, 110308, 38868, 25983, 76973, 70846, 103101, 75111, 9506, 21675,
    163313, 101693, 47356, 91345, 96063, 217131, 77037, 235874, 33603, 96179, 52414, 145000,
    39820, 48588, 96091, 4803, 96105, 175416, 146159, 33736, 107592, 40208, 157671, 261585,
    102801, 41274, 48554, 168274, 45776, 258737, 141489, 217230, 48608, 85844, 48771, 30115,
    40156, 151563, 111236, 206788, 190599, 96127, 71454, 224253, 157867, 154750, 224376, 86270,
    188439, 48863, 163522, 92538, 96218, 4794, 185078, 80844, 83469, 96345, 3235, 189040, 83548,
    224292, 48767, 3429, 50010, 174868, 40480, 278120, 40132, 4854, 229265, 48806, 11236, 111252,
    96229, 45891, 128283, 50880, 151357, 221610, 274246, 110733, 237060, 86832, 266621, 121714,
    129356, 118708, 163416, 29769, 34211, 3795, 63233, 166109, 87009, 41433, 51381, 51001, 269069,
    4228, 108978, 96652, 167345, 2856, 40893, 12473, 97491, 169127, 97525, 96691, 86657, 96848,
    72317, 51066, 97681, 13639, 96890, 152683, 37791, 63031, 4756, 95539, 72701, 96393, 141533,
    96969, 107774, 71507, 11377, 199805, 104721, 103153, 85005, 97014, 97034, 97046, 96410, 97059,
    185869, 97100, 172500, 183708, 13166, 102925, 96432, 124308, 129170, 53782, 184565, 141556,
    93149, 97142, 97158, 87224, 2552, 35727, 107793, 103229, 240829, 212529, 93677, 12242, 53906,
    3914, 147566, 48646, 143153, 97271, 96512, 151602, 236952, 46349, 22614, 48964, 83738, 87300,
    218004, 46382, 241971, 96559, 304488, 97365, 96569, 40299, 62566, 34325, 13959, 111118, 40311,
    96668, 97420, 4340, 97434, 97466, 124949, 13516, 22780, 120583, 12587, 152500, 21619, 97548,
    310593, 40997, 97593, 48186, 91701, 93261, 87353, 154427, 96780, 96826, 87101, 93522, 184633,
    11598, 4523, 96870, 51074, 107757, 146670, 32576, 97759, 96921, 37164, 94668, 31869, 104985,
    219643, 34131, 307457, 277946, 29746, 111499, 97178, 97200, 3729, 41711, 86532, 97244, 193477,
    101815, 41420, 46333, 97340, 3984, 23543, 55411, 22659, 96627, 97395, 188503, 253754, 221777,
    249435, 97475, 97562, 97577, 156520, 183762, 97621, 96796, 97637, 97651, 158472, 111208,
    97727, 12910, 132132, 142356, 225157, 97866, 97882, 34452, 158967, 280529, 23783, 125122,
    291453, 97965, 291690, 230305, 97974, 125141, 93923, 41867, 164172, 98037, 324080, 98076,
    42047, 98080, 98102, 98134, 263266, 147730, 310904, 257864, 98218, 314569, 5434, 98298, 98310,
    319815, 311668, 305293, 42174, 98425, 98441, 164311, 98464, 264125, 98502, 98559, 301107,
    240646, 98597, 276407, 14905, 310929, 306820, 273409, 254400, 254424, 132753, 319621, 109696,
    304968, 23952, 65561, 310610, 196552, 98645]
private theorem eq36c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [310589, 302638, 98687, 108316, 98757, 246545, 287678, 220158, 98774, 154237, 91927, 98847,
    272571, 200713, 133028, 235311, 176552, 310973, 5922, 106526, 287753, 253774, 207256, 268717,
    66075, 299940, 188934, 321375, 307689, 260059, 307105, 187409, 183914, 251114, 170899, 185363,
    300517, 161266, 238731, 140715, 211542, 233844, 226761, 322383, 7321, 226806, 310004, 67883,
    275276, 296589, 140760, 44003, 226844, 184748, 277112, 307212, 16952, 278730, 226931, 278747,
    49189, 263336, 164882, 50558, 48220, 262518, 220822, 297291, 316948, 188751, 51145, 49868,
    262543, 325268, 57799, 304816, 265500, 17099, 236752, 136705, 311195, 149402, 239733, 7701,
    24677, 17319, 7857, 221042, 243292, 302644, 227028, 157275, 221099, 173237, 49263, 283337,
    177728, 301406, 229150, 271145, 229165, 262642, 134616, 44634, 302265, 90106, 223319, 46768,
    227215, 305752, 57926, 286982, 306433, 273230, 216766, 127272, 184366, 98954, 98998, 117921,
    101879, 292423, 99050, 287026, 106689, 99100, 282289, 99125, 134852, 278941, 311229, 90590,
    270673, 68894, 99187, 183215, 239015, 99241, 221227, 211717, 241807, 99299, 259026, 156113,
    311249, 99392, 99424, 58572, 99445, 207073, 221245, 99456, 78913, 101377, 311271, 46885,
    294841, 99552, 99573, 99590, 307384, 99631, 311293, 307655, 253119, 99648, 99667, 99708,
    49347, 99724, 99743, 99765, 178452, 307419, 167960, 316748, 299649, 285790, 273343, 192512,
    213899, 202990, 311316, 69528, 99919, 258718, 99920, 302561, 308509, 271796, 115633, 99978,
    211857, 115678, 228034, 228058, 100037, 92681, 293976, 58786, 100105, 47577, 153938, 100118,
    49872, 319700, 100154, 241608]
private theorem eq36c450 : m36c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [204286, 8124, 92296, 35865, 69931, 39173, 113, 35596, 51, 8203, 28348, 28306, 184422, 100213,
    154035, 184054, 93267, 32876, 118525, 47591, 27456, 31671, 35536, 36347, 35126, 8283, 298,
    79246, 197998, 59224, 94160, 20359, 25600, 20650, 120317, 74718, 28463, 115900, 222349, 569,
    49503, 168703, 80381, 92368, 36476, 118180, 59120, 35213, 540, 145255, 33425, 25596, 79297,
    47972, 100412, 1294, 52706, 28942, 20336, 47150, 25865, 70971, 60264, 9808, 28921, 145213,
    59569, 48560, 1605, 279476, 185645, 92812, 9191, 100362, 197459, 48602, 79350, 33679, 1426,
    100336, 91472, 45980, 168077, 145684, 28956, 60335, 213090, 48099, 147537, 47202, 224145,
    38775, 79342, 75042, 100425, 100447, 193249, 100314, 9478, 60785, 145983, 100646, 95263,
    47396, 45928, 27397, 35253, 47427, 9178, 144184, 100621, 168820, 163304, 48064, 76871, 1221,
    75133, 276692, 75941, 169201, 87193, 100480, 223664, 91564, 104239, 152171, 100681, 48720,
    32771, 92413, 184095, 76836, 47721, 93360, 27578, 52907, 36707, 103110, 269238, 3199, 168909,
    34013, 235736, 138340, 11204, 224322, 100764, 271527, 41245, 306260, 54656, 46120, 100575,
    138407, 100805, 191328, 105046, 180944, 75467, 54899, 32959, 78094, 103381, 54062, 5004,
    13458, 81077, 83784, 27919, 37682, 71166, 145922, 96840, 100700, 100716, 80269, 155076, 9232,
    82854, 92999, 256875, 40384, 269257, 100470, 102046, 92544, 311390, 169019, 10604, 111287,
    46091, 10704, 104693, 91443, 172373, 219625, 213570, 108637, 169067, 199556, 86431, 36973,
    193835, 138626, 242038, 100851, 78044, 184605, 158040, 86940, 2610, 41362, 41733, 185929,
    232411, 55081, 12231, 63249, 48134, 86975, 3947, 40675, 48672, 4019, 4039, 152252, 232573,
    194327, 4157, 4184, 49004, 49019, 72197, 163954, 75546, 165548, 41450, 100947, 141636, 72937,
    194358, 76308, 83835, 105349, 33942, 311406, 224959, 197609, 12721, 40370, 179197, 139183,
    91791, 320901, 14220, 169679, 249989, 244622, 14437, 84069, 240834, 291748, 108291, 311757,
    65585, 187379, 235917, 275226, 16741, 300329, 292279, 307702, 296331, 201620, 283075, 126829,
    324836, 7532, 257418, 283982, 283991, 89884, 153458, 195727, 295748, 44543, 227138, 48240,
    270577, 273924, 58122, 101290, 103840, 305803, 312344, 101311, 92213, 325200, 167853, 210627,
    212883, 18568, 284536, 49740, 162528, 239081, 108415, 162602, 79580, 101452, 74268, 311303,
    101503, 19161, 101516, 74272, 101988, 183409, 251701, 222926, 101629]
private theorem eq37 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [28290, 31649, 20123, 228173, 74524, 27300, 138001, 25578, 8224, 75779, 94, 70139, 206334,
    35178, 25486, 317, 184931, 28710, 20268, 51775, 49514, 36396, 21357, 91168, 82209, 47415,
    230673, 102846, 52255, 214200, 70415, 20700, 39580, 129681, 75887, 180383, 206763, 29251,
    130774, 63832, 92324, 70060, 8572, 47326, 203342, 25756, 28577, 116813, 1559, 1650, 104483,
    80472, 21721, 29459, 241919, 61082, 235022, 146290, 111314, 81983, 277310, 3624, 131847,
    191357, 96502, 108972, 40780, 56022, 62452, 186485, 81588, 230811, 89549, 302922, 171458,
    134941, 197906]
private theorem eq38 : m37 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [20123, 228173, 74524, 206334, 25578, 8224, 70139, 317, 184931, 70303, 25486, 51775, 104420,
    91168, 47415, 70223, 82255, 1650, 75873, 35535, 92324, 244404, 104607, 33233, 230673, 102846,
    80472, 52255, 29459, 102377, 52862, 198810, 28577, 181873, 129681, 104502, 214269, 21721,
    131847, 63832, 56022, 59161, 102362, 222680, 85524, 71092, 39856, 1465, 1559, 104483, 271069,
    91221, 41196, 241919, 61082, 54646, 146290, 214238, 277310, 3624, 172543, 191357, 102101,
    248308, 96502, 199259, 102435, 131508, 103412, 103436, 108972, 62452, 147138, 298632, 184614,
    219534, 14599, 311485, 221906, 87893, 106325, 113950, 231782, 7238, 16856, 313339, 24642,
    302922, 171458, 58465, 99324, 215964]
private theorem eq39 : m37 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27254, 20106, 35111, 27276, 39188, 25578, 25511, 25775, 35161, 51775, 35178, 130971, 35583,
    20812, 70303, 79668, 85102, 70060, 189803, 104420, 84840, 109803, 21357, 47415, 36396, 9071,
    33233, 8986, 1488, 9623, 92324, 102570, 59161, 79602, 8572, 76107, 85524, 39856, 9131, 120653,
    1202, 33619, 151238, 206763, 48821, 12364, 20707, 247953, 145374, 102910, 222680, 71092,
    198810, 271069, 277501, 35960, 49999, 2299, 271896, 10451, 10569, 10162, 151573, 86316,
    179265, 36946, 265400, 173898, 102435, 40780, 147138, 40986, 298632, 49151, 182682, 183836,
    16521, 81588, 304457, 247177, 89549, 114831, 98941, 262984, 184288, 282424]
private theorem eq40 : m37 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [28290, 31649, 20123, 35113, 20106, 27300, 27276, 75779, 206334, 25775, 25578, 35161, 94, 35535,
    20812, 35178, 25486, 85102, 163131, 49508, 21357, 109803, 70060, 36396, 82209, 230673, 141294,
    48324, 92324, 8572, 47415, 1488, 21721, 206763, 29251, 130776, 12364, 51668, 35662, 203342,
    145374, 9071, 25756, 120653, 1202, 104483, 129681, 29459, 11803, 10569, 119165, 54813, 23424,
    93759, 108972, 40780, 183836, 16521, 81588, 304457, 230811, 262449, 89424, 89549, 89796,
    114831, 127660, 134941, 184288]
private theorem eq41 : m37 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [8124, 92296, 203127, 35111, 32228, 35865, 69931, 92357, 8203, 28348, 8283, 154035, 100213,
    154020, 296, 27456, 20279, 184422, 51775, 219201, 102554, 184054, 197998, 102570, 52138,
    92324, 74718, 59561, 35879, 59224, 102377, 231197, 269037, 52102, 35536, 79246, 59342, 35583,
    36476, 70303, 222349, 80381, 288391, 59120, 104420, 244404, 85524, 20336, 33233, 27524,
    104607, 102661, 1605, 84840, 25865, 82685, 222680, 96198, 52862, 48560, 120653, 9623, 168443,
    33675, 102762, 425, 47210, 47415, 9178, 102838, 20857, 60264, 102618, 59161, 35203, 224145,
    76836, 93360, 71092, 39541, 28631, 47733, 35960, 81966, 224286, 147537, 20707, 47150, 115900,
    95263, 102362, 76107, 28721, 39566, 100425, 198810, 100362, 277501, 1221, 256875, 102629,
    123634, 54638, 47721, 39856, 144184, 102675, 100447, 150992, 103110, 213090, 39733, 60733,
    284620, 41245, 253544, 105349, 166113, 71166, 101018, 52399, 247953, 60370, 39685, 28866,
    84914, 269257, 101757, 203410, 102851, 100461, 41196, 34013, 138340, 10522, 85907, 156961,
    116194, 109442, 46120, 100805, 103139, 62133, 36973, 214238, 54899, 83634, 232397, 152237,
    107701, 165544, 235569, 266702, 298632, 203651, 112542, 105450, 30594, 101055, 81181, 272279,
    103536, 55662, 228367, 75016, 145374, 168820, 92544, 96364, 104627, 241919, 145783, 224322,
    249620, 46091, 172373, 199556, 11412, 102933, 222651, 86474, 3607, 100851, 277310, 173898,
    48868, 48927, 54927, 86480, 41362, 101783, 103251, 100942, 80693, 103274, 102950, 199259,
    48672, 166577, 223078, 103381, 131508, 203630, 47507, 4039, 103436, 194327, 79425, 48168,
    48996, 72868, 21994, 147142, 13458, 244825, 63930, 283541, 35734, 311406, 41493, 111935,
    112509, 174743, 121820, 105389, 12723, 145922, 184614, 41104, 77345, 79737, 34405, 119073,
    135377, 278204, 256640, 320901, 274286, 169679, 244622, 250073, 101160, 84069, 155422, 152821,
    290885, 301874, 311512, 103674, 280669, 172744, 244909, 108291, 87893, 132788, 172755, 49168,
    170025, 206859, 87972, 226654, 270013, 182823, 113950, 305577, 300331, 294694, 239712, 184255,
    130196, 307702, 210013, 295191, 257418, 323109, 283991, 7925, 202165, 24808, 58122, 103749,
    308436, 74129, 179927, 103797, 212813, 68712, 103840, 103882, 312344, 310328, 297659, 262829,
    219096, 298460, 103981, 127624, 45186, 101456, 74272, 282424, 90886, 251709, 99878, 210910,
    180232, 100018, 253204, 81854, 74486, 150596, 305941, 268026, 45659]
private theorem eq42 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [204286, 70139, 145133, 35596, 35535, 31671, 47591, 74524, 8166, 59082, 35126, 33425, 36347,
    25596, 20952, 228173, 70223, 91168, 39173, 32876, 20359, 49503, 113, 569, 1426, 1650, 145213,
    1294, 59569, 91472, 156427, 75941, 75873, 145979, 25802, 9232, 75042, 91488, 204130, 9191,
    76871, 75133, 100314, 28942, 104239, 25600, 1133, 205880, 92812, 82255, 28577, 145684, 142222,
    48064, 185645, 104191, 100646, 258782, 229537, 154143, 37682, 52706, 93399, 39795, 82862,
    145286, 9478, 100470, 91221, 3199, 311390, 84951, 152079, 223664, 271527, 10604, 33564,
    108854, 138407, 108637, 230954, 180944, 158040, 3624, 32959, 86930, 131847, 102101, 229395,
    12231, 54062, 56022, 72197, 5004, 142304, 141636, 2904, 76308, 83835, 33942, 175739, 96840,
    91791, 249989, 311639, 284827, 176122, 105973, 311485, 104309, 108680, 291748, 221906, 106325,
    236510, 182810, 173206, 7238, 38231, 16856, 260616, 292279, 322551, 238843, 324836, 325639,
    283982, 257167, 44543, 273924, 101290, 31468, 101503, 19161, 222926]
private theorem eq43 : m42 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [27254, 20106, 74524, 145133, 95, 70139, 51616, 104154, 8166, 32743, 184407, 35126, 52053, 1172,
    25596, 36347, 59082, 70223, 91168, 49503, 70162, 156427, 25802, 92812, 48324, 91472, 145657,
    75873, 173701, 239909, 11192, 8423, 51945, 71201, 102910, 94607, 223837, 91488, 92421, 120347,
    137128, 288996, 168928, 258782, 102976, 39375, 145664, 27397, 1133, 3089, 154363, 85583,
    100314, 142238, 107619, 62014, 104239, 63249, 111864, 154143, 138797, 100700, 39599, 1251,
    9232, 205880, 48051, 93399, 1056, 84951, 152079, 136765, 199208, 166709, 55782, 141518,
    138407, 163573, 54691, 299148, 230954, 97134, 158040, 3624, 48888, 82627, 86930, 4908, 131847,
    3859, 230707, 56022, 142304, 147657, 76308, 49077, 245641, 22063, 93802, 13622, 22075, 208410,
    4727, 261710, 164142, 34464, 311639, 176120, 214850, 106325, 182530, 93954, 305349, 231778,
    184717, 7238, 212234, 16856, 322551, 325639, 156618, 219151, 215758, 44809, 156038, 114963,
    17819, 44841, 321126, 101290, 323214, 162434, 18674, 173418, 267858, 291294, 310389, 102272,
    222926, 102029, 271014, 302720]
private theorem eq44 : m42 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [204286, 58932, 27254, 31649, 20106, 39188, 25775, 95, 113, 85102, 33425, 8166, 51616, 27432,
    49936, 189803, 218111, 150885, 79668, 569, 25802, 70052, 70404, 145657, 156427, 70223, 39375,
    29438, 223837, 1188, 10451, 241387, 48324, 8423, 217211, 1488, 9715, 28752, 185645, 62014,
    63073, 141518, 97134, 185895, 225008, 132109, 241821, 39585, 39580, 116321, 1294, 94607,
    154363, 35945, 1349, 9191, 52907, 142222, 9708, 84884, 120347, 2277, 71345, 152079, 123917,
    147509, 10569, 151573, 172319, 85959, 163825, 163573, 36946, 108637, 29776, 277347, 2594,
    158308, 4908, 131847, 102976, 141636, 147657, 37682, 11506, 146493, 62785, 96844, 199947,
    105800, 14437, 214854, 165574, 106325, 242573, 288813, 325639, 323214, 19161, 310395]
private theorem eq45 : m42 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [204286, 58932, 27254, 31649, 20106, 39188, 35596, 25775, 39173, 31671, 113, 47591, 27276,
    20470, 33425, 92368, 168703, 25511, 189803, 569, 8166, 85102, 25596, 70052, 145213, 32876,
    79668, 9071, 59569, 279476, 100646, 36347, 20359, 92812, 8986, 9131, 9191, 145657, 10451,
    39375, 20835, 1488, 70971, 52907, 9715, 48064, 76871, 185645, 269238, 3199, 63073, 12364,
    33942, 37682, 100700, 36392, 48734, 39599, 1294, 75042, 47427, 21162, 36707, 100314, 40384,
    2299, 71345, 51474, 271527, 10569, 48821, 151573, 85959, 138407, 36946, 108637, 97134, 93655,
    158040, 2594, 199858, 48134, 23557, 5004, 141636, 175739, 146483, 96844, 100716, 14437,
    183836, 16521, 81588, 304457, 326121, 38231, 201620, 324836, 136624, 101290, 101503]
private theorem eq46 : m42 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [204286, 8124, 203127, 35111, 31649, 20106, 58932, 27254, 198456, 32228, 39173, 35178, 39188,
    25775, 35865, 27276, 69931, 113, 85102, 154020, 8166, 33425, 47966, 296, 20470, 8283, 48324,
    27456, 70052, 70404, 569, 120317, 20279, 36380, 35583, 35536, 79246, 241821, 109803, 39316,
    163158, 59224, 189803, 47210, 277, 79668, 1488, 9191, 39375, 9071, 145657, 79602, 47302,
    76107, 33233, 1188, 185645, 21357, 60472, 35253, 8986, 9131, 1673, 84840, 120653, 102616, 447,
    8544, 95263, 47402, 47415, 39541, 32785, 52907, 39733, 36392, 166504, 100425, 223837, 138173,
    1202, 277501, 9623, 35960, 151341, 224286, 249620, 10569, 85959, 86316, 132109, 20707, 35213,
    70878, 60370, 145374, 1294, 70769, 85524, 145414, 39685, 198810, 21162, 26084, 142222, 9715,
    100447, 1221, 33619, 288253, 145286, 9478, 40384, 41628, 29501, 218740, 2213, 280431, 2236,
    2277, 71345, 10451, 174922, 229534, 11204, 51201, 100764, 231000, 48821, 223694, 97134,
    237814, 152237, 131686, 225065, 175796, 37682, 208599, 83298, 96844, 100716, 47150, 39585,
    247953, 25936, 79342, 39580, 102910, 35945, 77159, 135327, 84914, 3199, 197038, 138340, 40188,
    10504, 224322, 45841, 147509, 154966, 46091, 151573, 41256, 166709, 131451, 11893, 36946,
    108637, 100851, 83634, 48927, 3692, 2594, 199858, 54971, 185895, 48134, 167234, 103381, 48168,
    13458, 117377, 5050, 253559, 146483, 111931, 112509, 241019, 73170, 103648, 155422, 280669,
    42356, 286098, 220104, 173605, 183836, 16521, 81588, 304457, 187379, 182823, 170943, 183941,
    291157, 247177, 262449, 38165, 294694, 130196, 89549, 89917, 89927, 195865, 153636, 101215,
    103749, 227323, 184793, 99173, 167820, 127624, 107074, 46924, 121391, 315191, 123051, 282424]
private theorem eq47 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [92296, 35596, 31671, 102570, 184054, 47591, 197998, 100213, 70150, 154035, 25596, 74718,
    168703, 92368, 59569, 36347, 59161, 80381, 184422, 102554, 20812, 59561, 75923, 92822, 425,
    224145, 76871, 86474, 12364, 79907, 102377, 48734, 39759, 39856, 9178, 70971, 47733, 256875,
    102762, 213090, 51474, 271527, 34071, 13043, 100805, 199556, 11412, 191328, 265400, 54899,
    63249, 86981, 48996, 295614, 112542, 42016, 14437, 84069, 34512, 103674, 108291, 326121,
    201620, 136624, 98941, 58122, 238984, 212883, 104102]
private theorem eq48 : m47 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [92357, 47609, 102570, 228189, 51616, 184054, 197998, 8423, 150885, 154035, 51775, 59561, 49936,
    218111, 102554, 425, 8676, 85410, 184422, 150788, 80381, 184915, 104607, 31800, 1349, 1687,
    9708, 84884, 219278, 33675, 213090, 190562, 46019, 144500, 102377, 59268, 224145, 52713,
    96198, 39856, 1056, 9178, 183667, 102762, 21498, 74888, 248657, 147446, 3446, 53561, 3580,
    172319, 169049, 141518, 131627, 172086, 86480, 34267, 103251, 163927, 86981, 225008, 48996,
    240582, 77328, 199731, 169679, 314677, 42016, 101162, 159394, 306357, 161221, 263417, 276582,
    149763, 58122, 323214, 310395]
private theorem eq49 : m47 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 30 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32, 20144, 27241, 105, 20202, 92357, 102570, 154035, 123729, 75892, 228189, 218111, 49936,
    80488, 85410, 36347, 20959, 20812, 425, 171949, 84884, 1237, 33675, 33681, 28439, 45741,
    33546, 8676, 39759, 31800, 1056, 1686, 102709, 3580, 172319, 169049, 119026, 23300, 13225,
    158310, 163927, 86981, 103010, 205208, 42016, 159394, 323214]
private theorem eq50 : m47 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [20144, 27241, 105, 35535, 35596, 184054, 47591, 197998, 123729, 70150, 168703, 75892, 217064,
    80381, 36347, 49936, 224033, 74718, 20812, 75923, 92822, 9674, 9178, 219278, 256875, 33679,
    13225, 12364, 33546, 223965, 39759, 31800, 38887, 1687, 27717, 85410, 21498, 253949, 2390,
    50212, 271527, 172319, 34071, 119026, 13043, 199556, 191328, 103010, 295614, 100701, 42016,
    108291, 263417, 201620, 271667]
private theorem eq51 : m47 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [204286, 8124, 92296, 28290, 58932, 31649, 27254, 20106, 35113, 25775, 39188, 39173, 198456,
    35178, 35596, 35865, 35535, 113, 85102, 154020, 27276, 69931, 35161, 35536, 31671, 184422,
    184054, 189803, 80381, 27456, 8572, 59159, 569, 120317, 168703, 36380, 47591, 70052, 20812,
    20707, 145213, 109803, 92324, 20470, 36347, 94160, 79602, 74718, 1488, 48324, 197998, 59224,
    36396, 298, 25596, 79668, 25423, 8544, 9071, 9178, 9131, 9191, 279476, 9808, 28812, 48099,
    47150, 47210, 100412, 21357, 47402, 47415, 47427, 84840, 185645, 92822, 249620, 123729, 79297,
    70878, 35253, 166504, 70971, 52907, 1221, 135327, 60785, 100646, 2236, 46091, 12364, 145374,
    102910, 76107, 1294, 1202, 45984, 256875, 33679, 60335, 33619, 59947, 39733, 145286, 9478,
    41628, 2213, 71345, 10451, 271527, 48821, 184343, 85959, 86316, 100805, 100681, 191328,
    223694, 100851, 152237, 131686, 79907, 27919, 37682, 96840, 100716, 79246, 35213, 48720,
    32771, 39585, 184095, 79342, 75042, 35945, 27578, 21162, 120653, 48602, 75133, 35960, 40384,
    253949, 2390, 11204, 45841, 10569, 151573, 172373, 13043, 179265, 36946, 138426, 213570,
    104992, 138626, 97134, 72064, 199858, 2610, 41733, 48134, 55283, 77597, 48672, 4019, 13458,
    100947, 295614, 253559, 175796, 311406, 111931, 112509, 112542, 179197, 300244, 208929, 42266,
    108291, 182682, 183836, 16521, 81588, 304457, 187379, 177453, 291157, 247177, 262449, 326121,
    38165, 89549, 201620, 126829, 101201, 305803, 101925, 92213, 247531, 90657, 49740, 262984,
    184288, 268436, 275632, 302551, 49770, 183427]
private theorem eq52 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [25267, 20123, 8203, 27300, 58955, 206334, 36476, 75779, 118525, 51, 51668, 224145, 163131,
    206763, 8277, 25600, 223965, 203342, 49567, 28942, 103110, 213090, 11803, 50212, 23151, 91443,
    54899, 71561, 206157, 4039, 4157, 49004, 33942, 184644, 159525, 89072, 283075, 101516, 183409]
private theorem eq53 : m52 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [203127, 8203, 27300, 130971, 102570, 118525, 8166, 51668, 20279, 70150, 49567, 8283, 100213,
    95263, 33233, 100447, 47733, 100314, 102754, 40555, 131451, 425, 447, 224145, 145657, 277501,
    28942, 213090, 2277, 271896, 100764, 54899, 2594, 48996, 65585, 58122, 179927, 101290, 282424,
    183409]
private theorem eq54 : m52 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [20144, 203127, 118525, 130971, 8166, 241821, 163158, 20279, 70150, 163131, 9674, 31800, 100425,
    230690, 40555, 109783, 447, 33546, 223965, 1188, 145657, 9623, 21498, 2277, 120702, 50212,
    224322, 29620, 41256, 131451, 204856, 29387, 206157, 48168, 146483, 159525, 65585, 7245,
    167820, 271667, 282424]
private theorem eq55 : m52 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [20144, 25267, 203127, 27300, 130971, 58955, 118525, 241821, 75779, 51668, 163158, 92349, 32434,
    163131, 203342, 49567, 2277, 40555, 8277, 447, 33546, 25600, 223965, 54247, 28942, 21498,
    206763, 50212, 224322, 128257, 29620, 91443, 54899, 204856, 55143, 206157, 48168, 184644,
    159525, 271667, 183409]
private theorem eq56 : m52 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-4,3) (1,0,1) R11.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-4,1) (1,0,1) R11.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-8,3) (1,0,1) R11.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-8,1) (1,0,1) R11.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-8,1) (1,0,1) R11.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-8,3) (1,0,1) R11.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-8,7) (1,0,1) R11.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-8,5) (1,0,1) R11.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-8,5) (1,0,1) R11.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-8,7) (1,0,1) R11.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-2,-1) (1,0,1) R11.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-8,-1) (1,0,1) R11.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-8,-3) (1,0,1) R11.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-8,-3) (1,0,1) R11.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-8,-1) (1,0,1) R11.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-4,-1) (1,0,1) R11.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-8,-5) (1,0,1) R11.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-8,-7) (1,0,1) R11.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-8,-7) (1,0,1) R11.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-8,-5) (1,0,1) R11.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-4,-3) (1,0,1) R11.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-8,-5) (1,0,1) R11.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-8,-7) (1,0,1) R11.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-8,-7) (1,0,1) R11.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-8,-5) (1,0,1) R11.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-4,-3) (1,0,1) R11.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-8,-1) (1,0,1) R11.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-8,-3) (1,0,1) R11.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-8,-3) (1,0,1) R11.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-8,-1) (1,0,1) R11.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-4,-1) (1,0,1) R11.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-8,7) (1,0,1) R11.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-8,5) (1,0,1) R11.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-8,5) (1,0,1) R11.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-8,7) (1,0,1) R11.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-4,3) (1,0,1) R11.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-8,3) (1,0,1) R11.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-8,1) (1,0,1) R11.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-8,1) (1,0,1) R11.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-8,3) (1,0,1) R11.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-4,1) (1,0,1) R11.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-8,3) (1,0,1) R11.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-8,1) (1,0,1) R11.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-8,1) (1,0,1) R11.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-8,3) (1,0,1) R11.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-4,1) (1,0,1) R11.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-8,7) (1,0,1) R11.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-8,5) (1,0,1) R11.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-8,5) (1,0,1) R11.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-8,7) (1,0,1) R11.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-4,3) (1,0,1) R11.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,3,3) (0,-1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 29 dirs17 dirs29 (5,3,3) (0,-1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo3.R11.NegY
