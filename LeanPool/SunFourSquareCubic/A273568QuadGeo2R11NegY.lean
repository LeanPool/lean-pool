/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R11Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R11.NegY
/-- Packed bitset 0 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask0 : Nat := sunMask% [
  "6fe6fe26a23f33bf73bfbfbb66e6f62baa2f26e22266f666ffffff22a2f23aa622faaaaa37b3b33fa22g10",
  "/3736fef6632a326667eff3622333322f32f22af3fb3fb23f222222222f666f6ffffff6666f63f26222a22",
  "2332222233f33fffffffafaaeaffffff222222666ffe362f32333f732f2fe222afb223af22766f66666f66",
  "ffffffa22ff23a2fa32b2f22666f76322fefffffff3f3ff3222f22aaafbaffffff27f3ff23fafffff2ff22",
  "f2ff23f2ff77f7ffeefeffffffff22f2ff3af6fffeffff66f2ff23f2g14/22f6ff6ff2ff7777ff373373g1",
  "3/3b3f333337333337f7f777fffffff3333f3bb3f737b33f333bb7333337fffffff7f77773333733333736",
  "667fe2f22322f2272afabba32a2b26f6676333333666676ffffffa2e2f63a26362a2ab222233222223ffff",
  "fff2f22f22732b23f33336666fe26f23223e363g12/2be2f22263226e676g13/3a663f2a62262272323263",
  "2fffffff2f6ff26666662262226766fe262a322b22666f22a2aaaafe232222222a226f6f66ffffffa222f2",
  "ffffff2a2f2222222666feffffffff2f22622222222262227f77ff2e223afb26eb2f22ae2aa2ba2bf22a2a",
  "262a6e66eeffffff3e6ffafe766eeef66e2a2f6f3a222fffffffef226eaa226b2a222f66e7ff2622ffabfa",
  "ff2ff2ff22a2ffffffffaaaaff66e6ffffffff2222ff3a26fffaaafff262ff222fffffffff2f22fff222ff",
  "a22fffeefefeeffffeffffeeffffffeababeabbfaaaabaabeefeefffffffaabafaffbeaafffffffefeeeaa",
  "babg13/aabafffefeeeffffffaefabe2332666f76e6aababeabbaaef37377eefeeeffffff2272f67ab6263",
  "bf337263226bf333fffffff6f3a76ffffff22322666e6fe26aa3623a2622fafa2f2b2bf23f3a332a222g12",
  "/2aa2f3baa6fa2aa22262a22222a22fffffff3fa26aaafaba2aa2226676fe27f2322f226fffffff22a2f22",
  "3222f223263666676ffffff66a6f27af622faaaab2222f2g12/2ff262262232322222g108/7e66ff2e2f3f",
  "2b227f2f22bf2ea3bfaf223faaeebffe667g13/bbbfbf3b223f2f223g13/afa27faf223f2a223fffffff26",
  "26f32726f32f66f237b7f3afaefe2626fb766ff6ffffff6636f33e26f22e26f2f636f226f6ffffffff2f26",
  "f22626f2ffffff66e6fe26223223226f2f26ef2fa2b2ffffff22a222f66667ffffff6666f6ffffff2ae222",
  "f3337322262fffffff2f6262g12/6666fe26a272232262af22a223a2bfa3a222aaaaaa66e666ffffffaeaa",
  "fa3e2622ffffff2222f276666fffffff2fa262222222fffffffff7ff7ff37733ff733ff3fb33f3f377f373",
  "7ff777g13/bf3f3bbf77f3bf37333f7f333f37g10/3ff33f37f3bf37g109/777fff3f3f33f37f733fffb33",
  "3bfb733ff33333f33777fffffffffbfbffb3b3f333b3f33333f33773fbfffffff3f3f73777f77bbffbb6f6",
  "efe2f2ab26f6e662f2fe62faeb22ffa622f2e22efee66ffffff2ffafa3faea2ffffff2f2ffa6f2a2ffffff",
  "f2f2a6f2faa223f2a22666efef622f22722f2afaafa22a2fa2b26f22f3af26666f6ffffffaaaafa3aa6f22",
  "a22f62222f22222ffffffff6f66f626f2f222b6f2"]

/-- Packed bitset 1 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask1 : Nat := sunMask% [
  "6fe6fe26a23f33bf73bfbfbb66e6f623a22f26e22266f666ffffff22a2f23aa622faaaaa37b3333fa22g10",
  "/3736fef6632a3266676ff3622333322f32f22af3fb3f323f222222222f666f6ffffff6666f63f26222a22",
  "2332222233f33fffffffafaaeaffffff222222666ffe362f32333f732f2fe222afb2232f22766f66666f66",
  "ffffff222ff23a2f232b2f22666f76322f6fffffff3f3ff3222f22aaafbaffffff27f3ff23f2fffff2ff22",
  "f2ff23f2ff77f7ffeefeffffffff22f2ff3af6fffeffff66f2ff23f2g14/22f6ff6ff2ff7777ff373373g1",
  "3/3b3f333337333337f7f777fffffff3333f33b3f737b33f333337333337fffffff7f77773333733333736",
  "667fe2f22322f2272afabba32a2b2676676333333666676ffffff2262f63a26362a223222233222223ffff",
  "fff2f22f22732323f33336666fe26f232236363g12/2362f2226322666767g12/3a663f2a6226227232326",
  "32fffffff2f6f726666662262226766fe2622322322666f22a2aaaafe2322222222226f6f66ffffff2222f",
  "2ffffff2a2f222222266676ffffffff2f22622222222262227f77ff2e223afb266b2f22ae2aa2ba2bf22a2",
  "a262a6e666effffff3e6ffafe766e6ef66e2a2f6f3a222fffffff6f226e2a226b2a222f6667ff2622ffabf",
  "aff2ff2ff22a2ffffffffaaaaff6666ffffffff2222ff3a26fffaaafff262ff222fffffffff2f22fff222f",
  "f222fffeefefeeffffeffffeeffffffeababeabbfaaaabaabeefeefffffffaabafaffbeaafffffffefeeea",
  "ababg13/aabafffefeeeffffffaefabe2332666f76e6aababeabbaaef37377eefeeeffffff2272f67a3626",
  "3bf3372632263f333fffffff6f3276ffffff22322666e6fe26a23623a2622fafa2f2b2bf23f32332a222g1",
  "2/22a2f33aa6f22aa22262a22222a22fffffff3fa262aafaba22a2226676fe27f2322f226fffffff22a2f2",
  "23222f223263666676ffffff6626f27af622faaaab2222f2g12/2ff262262232322222g108/7e66ff2e2f3",
  "f2b227f2f22bf2ea3bf2f223faaeebffe667g13/bbbfbf3b223f2f223g13/2f227f2f223f2a223fffffff2",
  "626f32726f32f66f237b7f3afaefe2626f3766ff6ffffff6636f33e26f22e26f2f636f226f6ffffffff2f2",
  "6f22626f2ffffff6666fe26223223226f2f26ef2fa2b2ffffff222222f66667ffffff6666f6ffffff2a622",
  "2f3337322262fffffff2f6262g12/6666fe2622722322622f22a223a2bf232222aaaaaa666666ffffffaea",
  "afa3e2622ffffff2222f276666fffffff2f2262222222ffffff77f7ff37f37733ff733ff3f333f3f377f37",
  "37ff777g13/3f3f33bf77f3bf37333f77333f37g10/37f33f37f33f37g109/777fff3f3f33f37f733fffb3",
  "33bfb733ff33333f33777fffffffffbfbffb3b3f333b3f33333f33773f3fffffff3f3f73777f77bbffbb6f",
  "6efe2f2a326f6e662f2fe62faeb22ffa622f2e226f6e66ffffff2ffaf23f2e22ffffff2f2ff26f2a2fffff",
  "ff2f2a6f2f2a223f2a226666fef622f22722f2afaafa22a2f22326f22f32f26666f6ffffffaaaafa3a26f2",
  "2a22f62222f22222ffffffff6f66f626f2f22236f2"]

/-- Packed bitset 2 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask2 : Nat := sunMask% [
  "7ff7ffa7a6ff33bfffbfffff6ff6ff7bafff66e6ff66f6ffffffff22a2fffffffffaaaff37b3ff3fb6g26/",
  "667effb7b33f3f33fbaffbff3ffffbffffff62af2af666feffffff66f6ff3f2f3f6e6e6ffaaafeg30/6e6f",
  "ffbfaf3e3b3f73efefee2fafbf6bffa27f6ff6eeff66ffffffaa2ff77b3fbf6b2f636e7f7e3a2fefffffff",
  "7f7ff77eeff6g13/7f3ff33fffffffaff26ffff6fffff7ff7ffeefeffffffff66f6fffbf6fffeffff66f3f",
  "f33f7g14/66f7g117/66fffffffff7f337fbfebff36a2bf7f7ff6337333767e76ffffffffeaf7bb263f7b3",
  "bf332b33a3226g14/77f7f7ffffff77f6fff7f67f33f373g12/7befffffffff7fff6g13/3b663fbbf267ff",
  "ffff736f2fffffff7f7fff77e7eeg123/efefbbffbfffaaefefabafbfffefafffafefeeefffffffeffffff",
  "fefffefefffebfeffbbfag25/66f7ffeff7ffffffffefffff66e7ffffffffeeeffff6e7ffffffff7767fff",
  "fe7fffefffff7f7ff6f6fffffffff7f77fff7f7fffffffffefefffffffeg13/ebabefbbfaababbabg21/eb",
  "ffffffffefeeebabebg14/eg16/effffef7fff7g12/effffef77ff7eeffeeffffff6e7ff77fffff7fffff6",
  "67ffeg12/7f7ff7g12/e6efffa7affeb3bf7bafefaef6ffbf63ffab32af2bg12/3bbffffbbg10/2af2f23a",
  "f2fffffff7fff7feefffefffffff77efff7f2b6fff7fffffffff7f2f6f36fbff376efffeefefffffff7e6f",
  "7fbf6bffbeaeff362feg15/7fff7e7f6g120/afbfff3b33ffaffbff2ebfffff3fffaffefffefeg14/bbbff",
  "f3b37ffff36g38/afeeffbfbfffffffffbfbfffefffffafaeffffefffffffffefbeffbfaeffffaeffffbef",
  "faffeg14/efefffffffff66f6ffa7a6f63337ffefeeff6feef6ffffffaaaefaff66fffffffff777f7fffff",
  "f2ae6f3f337fb2ffeffffffff7f77f7g24/33f373bffbbf3fb3fff3ffb3bbbbbb77f7f7ffffffbfbbff3fb",
  "73fffffff33f3ff77f77fffffff7ff7777ff7g18/7ff3fff7fffffff7fff7f7fff7ffff77g13/bg15/7f7f",
  "ffff3ff7g143/37ff7f73bffffb3fbfb773ffb3fffffff7g10/bfbfff7fff7f7f7f7333ff3b773fbffffff",
  "f7f7f7g19/afbab77f7f77ffffef2fbebf6fffef2fff23effeefffffff3ffbffffbebfffffff2f3fff6f7e",
  "6fffffff7f7f7f6fffe7fffffff76effffe2f6bfffffafeafeg12/2f3af6e6eff6g12/3ba6ff6e66f7ffff",
  "ff6227ffffffff7f7ff766f7f6ffffff"]

/-- Packed bitset 3 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask3 : Nat := sunMask% [
  "7ffffff7ffff73g13/eff7bffff7ff7ff66g23/eafff37bfff3g30/67ffff7ff7ffffffbg11/bfffffffbb",
  "f3bf76ffefffffff7ffffff2f7fff7fffffbg33/6fffffffff3ebfff73g12/7fffb37ffff7efff66ffffff",
  "bffff77fffff7ffff36fff7fbg11/7ffff7fffff6g223/6g24/aabfff7ffffff333f6fe76fffffffffbfff",
  "ff73ffffff3f6bf3fff3g16/7f7f7ffffff77f6fff7ff7f33f37g13/7beg13/eg13/3f663fbffff7ffffff",
  "ff7fffffffff7g139/bffbfffffffffabefffffefffffbfffeeeg15/eg10/bfeg31/eeg41/eeg17/effffe",
  "g10/eg61/bfaag28/bg15/bg38/ef7g16/effffeffffffeefffeffffffff7ff7g13/7g18/7ff7g13/6ffff",
  "f7fffef3ff7g11/bff3ffbf7fff3g13/7g18/2ff2g17/7ffeg12/7effffffb6g15/efeffeffffff7g17/7f",
  "7fff6bfffefffff6g18/7fffff7f6g126/bfbbg16/bg10/efeg20/3fbfffffbg141/eg10/7g14/effeffff",
  "ffbfbffbg14/7ff7ffffffbffff3ff3fffag13/7ff7g24/33f373g16/bbbbbbbbg12/bffbff3fb73ffffff",
  "f73ffff7g11/7ff77f7ff7g18/7ffffff7g17/7ffff77g29/7g170/bg16/7g24/7ff3bbg45/77f7f77ffff",
  "ffffbfbf7fffff3fff33g12/3ffbffffbfbfffffff3f3g15/7f7f7f7ffff7fffffff77ffffffff6bg23/3f",
  "fff7g18/3fbfff7e7ff7ffffffff3fffffffff7f7ff766f7f6ffffff"]

/-- Packed bitset 4 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask4 : Nat := sunMask% [
  "7ffffff7f7ff73bff3g11/e7bebfffef2fa66f6f6g24/7fbfff7fa2g13/7g13/6fffff7ff7ffbfffbg11/b",
  "f3ff6ffffffffefffefffffff7ffffffffbag157/7fbff33g16/6ffaff7fffffeefeffffffff3fffff3efe",
  "g14/2ffag15/efeg117/66ffeg20/aabaff777ffb333bf67676fffffff7fff7fff737fffffffaaf3fff223",
  "g14/732b2ffffff77fefff7fb3f33fb7g13/ebebfa6f6b2f6f6f6g13/3f6e3fffffff3b7f3fff7ffffffff",
  "f6f7ff7g12/7777fff7ff333bf77fffffffffaefe633f23ffffff6fef76ffffffb737f7g12/2bef2f6ffef",
  "fffffff6fef77373622fffffffff7g10/b7fbffffffffaabffff23affa7aaffefeeg15/67eg10/6fffe22g",
  "10/77ffffafbffffffefeg24/effffffffeabeffeeeeffffffffbfffffbeaefffffffffbefffafag11/eef",
  "ffeg11/eg29/bbfabffffeg37/bfbbbg35/bebf337g13/efbbfeff7b7feffefeffffffbf73f7ffb636ffff",
  "ffbfbg15/ef7e77g14/e7fefffb36ffb377ffffffffbbff7ff3b77fa32eg12/7fb3f7ffaffeffffffffaf2",
  "fffe7efffffff7ff77ffffbbfffffffff76fefff3f6g15/efeffe6efff32eg16/7f7fff7bfffffffff2g18",
  "/6ffffb2b7g114/7e66ffffffffbfbbg10/efffef2g10/e66g28/2g15/efefffff32g116/effffeffff32f",
  "fff7fffffffffefbaffffffefafbag14/7ff7g14/3f7fafafbfffffffff7ff7g19/7f7ff777777g24/77f7",
  "7g13/7f777fffffff7g17/7ff7777f77f7g15/37fb3g13/bfff7f7f7fff777g17/7bff7ffffffffbffffff",
  "ff37g13/bff37g125/73g14/bffff3ff73fffffff7g20/77fffffffbbf7g17/7ff77f77g18/7f7f7ffffff",
  "fffbfbf6ffe6f6faf2befeeefffffff3ffbffffaebfffffff2f2g15/6f6e7f3ffa2bfffffff67ffef7f3f2",
  "b73ff3ffffffffaefaffffff6f3af2f6e6f6g14/aff2ffffffeeefff3f33ffffffff6f6ff736f2f2ffffff"]

/-- Packed bitset 5 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask5 : Nat := sunMask% [
  "g31/bfbfffffbg41/eg27/eg29/bffeg29/bg163/bg20/ag20/bfffffbg36/efeg234/bfbffbg44/bfefbf",
  "ffffffbfffbg156/bg17/effffag24/eg15/eg17/effffffffeg35/eag16/bfffffbg13/efffag13/effff",
  "eg11/eg29/bffeg43/bg39/bfbg22/eg18/bfffffffffbeffffffbg17/effeg29/bg17/bfffffbbg16/bg5",
  "3/efeg26/eeeffffaeg23/bg28/efffffeg119/effffffffbffbg16/eg41/eg15/efeffffffeg116/effff",
  "eg30/efefbag36/ag149/bg47/bg20/bg145/bg19/bg109/eefefefag13/bffbffffefbfffffffafeg17/e",
  "efffffeeg48/bg23/bg12/bg29/"]

/-- Packed bitset 6 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask6 : Nat := sunMask% [
  "7ffffff7ffff73g16/7bfffffff7ff66f6g26/7fbfff7ff2g27/6fffff7ff7g23/6g20/7g377/66g23/aab",
  "fff7f7fff373bf6fe76g25/eaf3fff32g15/776f6g13/7ff7f33fb7g14/bfffbffffff7f6f7g13/3f6f3ff",
  "fffff3b7f3fff7fffffffff7g139/b7fbffffffffbebfffff3affb7bbffffeeg16/7eg10/6g16/77ffffef",
  "fffffffefeg40/eeg17/eg11/eg34/eg29/bbfabg44/bbg37/eff7g15/effffeff7fffeffefeffffffff77",
  "f7fffff6g26/7ff7g23/6ffff77g16/b7ffffbg13/7g21/2g17/7g15/7efffffff6g15/efeffefffff77g1",
  "7/7f7ffffbfffffffff6g18/7fffff6f7g114/7ee6ffffffffbfbbg10/efffefag10/ee6g28/ag141/efff",
  "ffffff32ffff7fffffffffefbaffffffffbfbbg14/7g17/3fffag13/7ff7g19/7ffff77f777g24/77f7g14",
  "/7f7f7fffffff7g17/7ff77fff77f7g16/7fbg22/7ffff77g18/bg11/bg154/bg14/bffff3g11/7g21/7ff",
  "fffffbg23/77ff7g18/7f7f7fffffffffbfbf7fff7f7fbf3bg12/3ffbffffbfbfffffff3f3g15/7f7f7g24",
  "/2b73ff3g18/7ffff3g20/bff2ffffffefffff7f37ffffffff7f7ff7f7f6f6ffffff"]

/-- Packed bitset 7 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask7 : Nat := sunMask% [
  "fffffff7fffffbbffbg11/efbfbfffffffbg39/6g27/6fffff7ff7ffbg17/bffeg20/7ffffffffbg482/7f",
  "f3fbbfbg22/7f3g19/bf6f3g44/77ffffffffbbbg12/bffef33ffbg42/eg17/b73ffbg20/bffbffffffffb",
  "efffffefeffbfbg24/eg15/eg19/bffffffefeg34/bbg23/ag15/eg30/eg29/bbfeg47/bg40/bg14/effbf",
  "eff7g17/73fffffffeg26/7g125/7efeg21/efefffeefff3g25/bg33/bbbg116/eefffffffffbfbbg14/ef",
  "2g183/effffeffffbbg14/efbaffffffffbfbbg14/7g21/ag13/7g22/7g56/7g33/7g19/7fbg14/bfff7f7",
  "fffff77g19/bg20/37g13/bff37g126/bg19/3g65/77g35/bfbfffff7fffbf3bg12/bffbffffbfbg27/7f7",
  "fffff7g14/7fffbffbffbfffffffffefeffffffff3ffbg20/bffag15/3g10/7ffff7f3fbffffff"]

/-- Packed bitset 8 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask8 : Nat := sunMask% [
  "g109/6cc4cfffffff64c5cff4efcf7ff6efffffff6fc4cf75d7ff7fc4dfefc4cf75f5df75d5ff75d5dfe4d",
  "fcf64c6cf64cfdfffffff64eeeeffaafffffff4f48ffc54a4fcff89f41490f65fc4fc54c4f41484f5dfdff",
  "51df1fffffff59599f45f82f434c6ff54c5fffffff4f488f40f881ffffff51f991d5fbd948f8c040fb8068",
  "f8a8c5fcd440f8c14cfcc441f8c051f9d177fff764f8e052fca4c4fcd5cbfc8848f9c044c8f8ffffff4448",
  "f0c44afaffffff4649f465f8f0cf4cff4448f94cf8f04548fa5559f1777bfffcc8f8444ff5444af5ccccff",
  "5f59f1g13/65c54f64e4cf6fc44f64d46f6fc44fffffff6fe67fefeccf74c44f77d55f75d55f64ee4f64ce",
  "4ff4f55fecdccf64fc4f36aa2fffffff44cd6fffffff1f991f26fa2f0f8f0f54fc4fffffff8fa84f9e88ff",
  "159d1ff5df5ffd9b1f04ca4f048d5f8ce88f26aaf4f484fffffffff585fff4f4f4ff84fdfd9ff6ff84fcf4",
  "c4f4f4fcf6ffb6f5f5f5fff595f5f597fcfc8ff5f4e6fcfc85fefeeef4f5adf44dcf0ffffff626a32c04a4",
  "8f0f88062fb2364f800f54d54f8c8efc8f800614800555d5f55591154482044fc6f626af3c9fc986048f1g",
  "108/4f4880ffffff4f4814cf4e4f5ffa004f69006ff800df5d55dfd9d96ffaf24f6800ffffff5fd911fff8",
  "24ffcc244ff859cfcccc6f6aa34c4f44ffffffccccdcef7e6e44fc544f6d4ff4fc44c54c44444c456efe66",
  "4f4c445dfd5577ff77444c644d4c64444c55eeeeeeecfcccff591fffffffd1f911e24f5ff1f81060491062",
  "f9f8c54c74504851ffffff417810515b55515911676a32414cb4515951c8cc98f0499040480fffffff404a",
  "3fc04a6f44ff4f40694f64fc4fc54c5fc0484f48f8ff494c0f555d5f55591f444aff406c2f40485fc8cc9f",
  "c448affa6a72ffffff6a6f72ee6e6f7bfb73faefea6afaf6ef6e666a6a63g12/7b7b73fbfbff6eea62efee",
  "eeea7a7beaeeea6e6ee6504800ffffff504810ffffff40ff0440490f7cff08c54cc5444df579f911edf888",
  "51f951d15911ffffff404c24c9c8d9c9ccf8404880g12/486c3fd15b5f55f93f60491f60fc1fc54c5ff14f",
  "5f48f81f636a3f55597f51591fdf593f404c3f40695fc8cc9f40489f6ff808ffffff63fb3ac1faf861f88a",
  "f0f90860f808c5fc4d40f8494ff80841f80851f95951ff1944f82ac0fcfcf0f859c8fc8855fdddc04900ff",
  "ffffc0c950d04bc840f90040f900ffffffcdcdccc8c9c948fd00794920f55df55159f1544d64404f2540c9",
  "51d9dd99444dc4647900ffffff64ff11e07b48f8f920607f106ff90fe77dc460794168f9216179237f79f1",
  "71f919e47920f07d266079d5e8fd8f62f9c4c8c888ffffffc8ca98f8cacceeffeec8c988e8f888cddcccc9",
  "e8c9c8f888c9c888ffffffddddddccc8a8d8ccffffffffc8cc8cd9d999f2f8ccfffffff0fa96f0faddf8f8",
  "86fffffffff884f5fec4fffffff8f894f1f884f9ffd5f9f9dff5f9b7f0fca4f0f8dff8fcfcffff8c444fcf",
  "ffffff404f15c84fc940ff11406f0ff0ff01c54f45f84f4159ff21416ff1597f51515f114ccf21404f2540",
  "4fffc8cf8950cfa1514841ffffff504f58d84a48ffffff504d40ffffffd55f57f4484179f84051f8485159",
  "51ffffff546f60586d64d24c51fccfc85048c1"]

/-- Packed bitset 9 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask9 : Nat := sunMask% [
  "g109/64c4cfffffff64c5cff4efcf7ff6efffffff6fc4cf75d7ff7fc4dfefc4cf75d5df75d5ff75d5df64d",
  "fcf64c6cf64cfdfffffff64ceeeffaafffffff4f48ffc14a4fcff89f41490f65fc4fc54c4f41484f5dfdff",
  "515f1fffffff51591f45f82f414c2ff54c5fffffff4f488f40f881ffffff51f991d1fbd940f88040f98060",
  "f8a0c5fcd440f8c14cfcc441f88051f9d177fff744f8a050fca444fcd5c9fc8840f9804448f0ffffff4448",
  "f0c44afaffffff4449f065f8f0cf4cff4448f14cf8f04548f25559f1777bfffcc8f8444ff54448f1ccccff",
  "5f59f1g13/65c54f64e4cf6fc44f64d46f6fc44fffffff6fe67fefcccf74c44f75d55f75d55f64c64f64c6",
  "4ff4f55fecdccf64fc4f36aa2fffffff44cd6fffffff1f991f26ba2f0f8f0f54fc4fffffff8f880f9c88ff",
  "159d1ff5df5ff59b1f04ca4f048d1f8cc88f26aaf4f484fffffffff585fff4f4f4ff84fdfd9ff6ff84fcf4",
  "c4f4f4f4f6ffb6f5f5f5fff595f5f597fcfc8ff5f4c6f4f485fefeeef4f58df4058f0ffffff626a32c04a4",
  "8f0f80062fb2360f800f54d54f8c8ef48f800414800555d5f51591154482044fc6f626a73c9fc984048f1g",
  "108/4f4800ffffff4f4810cf4e4f5ff8004f49006ff800df5d55dfd9d96ffaf24f4800ffffff5f5911fff8",
  "20ff4c244ff851cfcccc6f6aa3444f44ffffffccccdcef7e6e44fc544f4d4ff4fc44c54c44444c456efe66",
  "4f4c4455fd5577ff77444c64454c64444c55eeeeeeccfcccff591fffffff51f911c04f5ff1f81040491060",
  "f9f0c54c74504851ffffff415810515951515911676a32414c34515951c8cc98f0499040480fffffff4048",
  "1fc04a4f44ff4f40490f64fc4fc54c5f40484f48f8ff41480f555d5f51591f4448ff404c2f40485fc8cc9f",
  "4048affa6a72ffffff6a6f72ee6e6f7bfb73faebea6afaf2ef6e666a6a63g12/7b7b73fbfbff6e6a62efee",
  "ee6a7a73eaeeea6e6ee6504800ffffff504810ffffff40ff0040490f70ff00c54c45444df559f911c9f888",
  "51f951515911ffffff404c24c9c8d9c9ccf8404880g12/40481fd15b5f51f91f40491f60f81fc54c5ff14f",
  "5f48f81f636a3f51597f51591f5f593f404c3f40495fc8cc9f40489f4ff808ffffff63fb3ac1faf841f80a",
  "f0f90860f808c5fc4d40f8494ff80841f80851f95951ff1944f82a40fcfcf0f859c8fc8855fddd404900ff",
  "ffff404910d04b4840f90040f900ffffffcdcdccc8c9c948f900514920f55df55159f1544d64404f254049",
  "51d9dd99444dc4607900ffffff60ff11e07b48f0f900607f106ff90fe57d4460794168f9216179237f79f1",
  "71f911647920f07d26607951e8fd8f60f980c8c888ffffffc8c898f8cac8eeffeec8c988e8f888cddcccc9",
  "c8c9c8f888c9c888ffffffddddddccc8a8d8ccffffffffc8cc88d9d999f0f884fffffff0f896f0faddf0f8",
  "86fffffffff884f5fcc4fffffff8f894f1f884f1ffd5f9f99ff5f9b7f0fca4f0f8dff8fcfcffff84444f4f",
  "ffffff404f11c04f4940ff11404f0ff0ff01c54f45f04f4159ff21414ff1515f51515f11444f21404f2540",
  "4fffc8cf89504fa1514841ffffff504f50d04a48ffffff504940ffffffd55f57f0484159f84051f8405159",
  "51ffffff544f60504d64504851d8cfc85048c1"]

/-- Packed bitset 10 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask10 : Nat := sunMask% [
  "g109/ecc4g15/cffcf7ff6efffffffefccff75ffffffcfdfefc4dff5f5ff75d5ffffffffecffcffffffff5",
  "dfdg12/effaag19/efffbf6fff3feffeffe7ffef6ffbffffffff73ff3g13/67ffaf6f6effff7g250/efefe",
  "ffff4ff6cf46fffddg10/ef7fffefff76c4ff7fd75fffffff64ff4fe4cg10/ddfdffffffff6bg21/3fff3f",
  "feg11/cg10/efef7fbecfff359f3ffffffffdff3fe5cfffffffffecffbffffffcf4ceg15/4fffcfffffdfd",
  "ffffffdffffffffcfffffefff6fffffffff7f7fffffffcfcfffdf5effdfdd7fefefeffffffffcdeg15/8da",
  "f8f8ff9cfaffabfcfbf8fdffdefffffffdffddf9ff8fffdfdffffffffeffaafcfefffffffff9ffb8g114/4",
  "ff88g13/cfcfff5fff0b4f6f0aefff8adf5fd7fffdffffffff6f6e2g17/67ffeeffdffddg13/4c4g15/eff",
  "ffef5fffdfffffffcfffccf4ff4effff76efff74f4fff5dfff5ffffff464ff4ffffff7f7ff7g14/5g15/e2",
  "4ffff1ffff7b7fffeafffff56g15/437fff515fffffffff676ffffd5fff5f5fffc8cfffffffff4c48cg13/",
  "c04eff66ffef406fcfecfccfc5ffdfefffffccfcff6bfeaf575fdfffffff444fff4c6fff5f5ddfc8cdbfff",
  "fffffe7b7g13/ee7g10/affeaebfbfeefffeeg31/effeaefffffffff7feafffafffffffff80g19/4fff244",
  "f5f4fffff88ff5fc57ffdf57fff1feffc8f5ff95g19/dfddddg36/55ffff60cfffe8fcffcfcg16/3fefff5",
  "f9ffffffffdfdfff5dddff7fffffc8cfffffffff6ff95g13/c1faff7fff9ff1ff19eafabaf5ffdfcff8f94",
  "ff9fdffffff51f959ffffff4fff3aeefefffffd5dc8ffbg115/6f79g14/e37bfafbff3a63ff12effb9fef7",
  "ff6effdf37bfb37737f3f7f79f3ffffffef7f32ff7dff7f7dd7ebfdffffffffeccb8g14/cfefdeeffefd9d",
  "f99e8fa89ffffffcff8f9c8f89fcfcdag14/ccfedg12/eaefag10/ddg14/5fffdfdff97fffffffffdbff5f",
  "ff7fffffffdff9df1fdbfffffd5fffffff5ffbffdfdfffffddffffdfdg24/dffffd5fff1f5f7f5fffff99d",
  "fdffdfffff17fff35g18/5fdf757fffff5f5fffdfdffdffffff7d7b7g14/95bfdg18/d57ff7fffbf5fffff",
  "f75ff7f555ff5ffffff577f755f7fffdf5f7ffddffdffffff"]

/-- Packed bitset 11 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask11 : Nat := sunMask% [
  "g109/efe6g18/ef7fffefffffffefeeff77g10/eff6fff7fffff7g39/efffag19/efffbfffffbffffffff7",
  "g16/73g16/77ffbfeg260/efefffffffefffeg25/7g17/77ff7fffeg22/ebg21/3fff3ffeg11/eg17/efff",
  "fb7bf7g11/3fffeg10/eg138/efefaffbefag15/eg13/bg17/effbag17/eg114/7ffaeg19/7fffbg11/aaf",
  "f7ff7g12/7ffebg18/7g24/6e6g15/effffeg13/efffeef6ff6ffffff6efff77g29/7ffff7g30/effffff3",
  "fffffbfffffafffff7g16/73g16/67g17/bg10/effeeg19/6fffffebefffeffeg14/efffff6bfebg13/777",
  "g15/ebefbg10/bg14/eg16/eeffbfeeffffeg36/eg11/effffefffffffffeag19/6ffff7efffffffffabff",
  "fff7g15/ebf7ffbg68/efffffeffeffffeg18/efffffbg26/efefffffffff6ffbg14/effeff7g11/effefa",
  "g24/7ffbfbffffff6ffffaeffeffffffffeg119/eg17/effffefffffeeffffeefffffeffff7g23/7g11/6g",
  "12/eg147/b7g13/7g14/bff3ffbffffff7fffffff7ffbg49/7fffbg12/bg12/7fff37g18/7fff77ffffff7",
  "g19/7bg39/77ff7g13/7ffffff7ff7fffffff7fff7g24/"]

/-- Packed bitset 12 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask12 : Nat := sunMask% [
  "g112/5g20/7g14/dff7g14/5dffffdfffffdg24/dg42/7fffbg25/7bffbg13/7fffbg416/bg15/bg155/9f",
  "bffddg16/dg11/ddfbff9fffffdg11/bbg17/dg132/dfffffdfffdg11/bbdfffd7g34/77ffffffdfffdg13",
  "/5g41/dffff7ffffff7fffff5fffff5g71/7bfffffbfffff7g17/3g16/77g17/bg28/dg11/53g10/d7g10/",
  "dfffff7bffff5g11/57ffffdg11/dbg93/bg28/dg19/dffff75fffdfffff9bfffff7ffffff7fff1fffff9f",
  "5fffdg163/dg22/bg12/5ffffdffffff5ffff9ffffff5ffffbg12/dg142/bfffffbfffffbg76/dg18/dfff",
  "fffdbff99g18/dbff9fffffbg18/dg52/d7g13/7g17/7ffffffffd7fffffff7g14/dg36/dffffff7fffdff",
  "fffd9fffffdffffff7fff75g18/7fff75ffffff7g10/dg29/dg19/7fff7g13/7ffffdffff5ffffffd7fff5",
  "ffffffdg10/dffffff"]

/-- Packed bitset 13 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask13 : Nat := sunMask% [
  "g131/df7g13/dfff77g12/dfdfffffff77dg13/dfffffffffdfdg16/eg23/bfffffbg29/bg17/bg351/6g2",
  "2/7fff3ffeg11/cg10/efff7fffffff75bf3ffffffffdff3fefcg10/dg12/cg28/dffffffdg47/eg10/eg1",
  "0/efeg15/efefdfeffdcfeg14/deg10/ddffffcfffdfdg30/dg134/dfffffff4bg10/9bfffffffffdg30/7",
  "7fffffffffdg15/e6g26/dg11/dff4ff4fffff7feffffffdffffffff5fffffff75ff5g43/6fffff7g17/7g",
  "23/7g11/7g29/efdg15/65efff6fffffefffffffdfff7g11/efdfffffefff75g10/75ffffefffffffdfffe",
  "ddg10/7g17/7g18/bg43/bg10/7ffffffefffffffffeg25/6g10/bbfffff7g10/7fffffaffffb7g166/ag1",
  "3/9fffffbfffffffff8fbfffdfdg11/dg11/bfefefffffdfffeg120/7dg35/bg28/79g10/7ffffffdfffff",
  "dfffffdfffffffffeefeg14/efefdfeffffffdf99g15/8f9fefddfffffbg15/dffdg160/3fffffdfffffdb",
  "ffdffffffffbg26/df7g27/7g17/5ffdg19/77ff7fffbf5g13/75ff5fffffff7fff5g14/dfffffffff"]

/-- Packed bitset 14 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask14 : Nat := sunMask% [
  "g109/efeeg18/eg19/77g10/eff6fffffffff7f7g41/ag38/7g17/bg281/efeg49/7fffffff77ff7fffeg2",
  "2/6bg40/eg14/7fbfefffb7bf7g15/eg10/effbg115/efeg17/efeg15/bfbfffffeg13/bg20/bg14/bffbb",
  "g117/aeg35/bbff7ff7g34/77fffeg21/e6g20/eg20/6ff6g11/7g11/7g23/7g31/ag23/7g17/bg35/bg11",
  "/e7g52/efffffbfebg14/77g30/bg35/bg61/bfffffffffeg37/bfffff7g21/bg75/bffffffeg16/bfefff",
  "ffbg27/eg14/7g16/ag18/bbg28/7bg10/bg11/7fffffbg118/bg35/bg29/bg294/bbg16/7g23/7g27/7bg",
  "39/77ff7g35/7g24/"]

/-- Packed bitset 15 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask15 : Nat := sunMask% [
  "g122/7fffff7ffdf7g17/77ffff7fffdfffffdg23/dffffffff7ffdg12/effeeg23/9f7fcd1feffddfff6f",
  "5f4bff4fdffdff7bff9fffffffdbfb9f7fff2f4bfeffff6edg10/8ag109/dffdffffffff5ffff3dffffbff",
  "ffffd7fdf5fff9f9ffffff57fdf95ff9f157fdffdff9f9fffbfffffff9dfffff5ffff5dffdffdff9g112/e",
  "g22/bff9bfaefbeffffffffcfdefffffffefedeffecfffbdbdbffffffffdfbbfffffffffcdfffdg12/eg10",
  "/7g15/dfdfffeffdffffffffdg20/dffffffffefffffdf7effcffffffffeffeffeffcedeffffffffefefbf",
  "efffc8faff8dg16/ddfafaffffffddffef8fdfdfdfdfdf9bfeefaadefeffefeefbeffefceaeag122/dfefd",
  "edf4fdfffff5g11/9afffffffff9dbfffbf2g12/dff99bffff36ffffffdffddbffffffffefffcecfcg13/e",
  "f7feff7ffdd6f6fdffeffddcf4fd56efff77effef5fffdfdfffddffffff664fe5ffffff5f6fddefffefeff",
  "feg13/dfffffef4fffffffff6a6ffffaffffc74g16/37fffdfdfffdbdfff676fff4b5g10/acffffaffffce",
  "ddffffffff7f7fffce5fffffffff427fffeffdffc7ffffeaffffdaf8ff5bfcffdfddffdff9ff665fff4a7e",
  "ff5f7cffcadcffcefcfffffeffffffff6f7ff2ff7f6g12/beffbfeefff7g24/bffffff7fff62efffffeffe",
  "7beffefeeffeeffffccfffffff5f6f1afffffff2fff54f4d9ffeff98ef6ff7ffffff7bff1ffffc8fdbf9d9",
  "fbfbfbg24/cfeaag112/dcg11/7ec7fffcf7ffdff6fd5cg12/cefccf5ffd5dg10/ddffffdffeffeeeefeff",
  "fffc5fceffeedffdffffdddg11/5ff64fdfffff1ff3fd3g14/af9dffafd1g15/d9fff6cffffaffffffed5f",
  "ffdfffffedffeg11/7fffffefffffffffbf7fffbfefffbfefffffefffff7fffffffffbg11/bfefffbfffff",
  "ff6fffffefffbfffffffcfcfcfffffffcfef9bg12/dbdd99ffffffefffffcbf8c9dbf889ffeeffffffffdf",
  "dddfffdffddbcdg15/bfbbffefeg13/6f7ffdfffffdg12/ef7g11/efefef7ffdfffffdfffffdff7g14/dff",
  "ffefeffffefffdfdg11/dfff5fd9f3ff31737f5ffbffd9ffdffdfbfff1fbfff1737g11/df9bffdffd7bfff",
  "f7ffffffbdfbdfbffffdg18/e4ffcffffffd2fff4fffffff77ff7f7faf5fbfef4f7ffffdbdffdfffffff76",
  "ff4ff6fffdf6effffcffcffffff"]

/-- Packed bitset 16 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask16 : Nat := sunMask% [
  "g131/df7g17/7fffff7fffdfffffdg35/dg42/7fffbg13/7fff7fffffff7fffbffffffffbffbf7fff3g164",
  "/7fff7fffffbffffff77g10/77fffffffffbg11/bg11/7g151/bffbg11/dg11/dffffffffbffdbg10/bbg1",
  "0/dg43/dg17/dg35/dfffffdg17/dg21/ddfbffddg16/dg11/ddffffdfdfffdffffffbfffffbdg16/dg126",
  "/dfffdfdfffffffff5g23/dffffff7g12/dfffdfffff77ffffffdfffdg13/dg27/dg11/dfdfffdfffffff7",
  "fffff5fffdfdfffdfffffff77g10/dfffdg50/bfffff7g17/3g11/bffff77g17/bg22/7fffffdg11/5g11/",
  "dg11/dfffff7fffffdfffffdg11/dg11/dg23/7ffff3g65/bg40/1bg11/75fff9fffffbbfffff7ffffff7f",
  "ff3fffff9fdfffdffffffbg156/dffffdg30/5ffffdg36/dg153/bfffffbg23/bg17/bg17/bg11/dffffff",
  "fdfff9bg30/dffffddbff9dg12/dfffdffffffddg40/7g10/dg14/7g17/7ffdfffffdfffffdff7g14/dg17",
  "/dg11/dfffffddf3ff7f77ffdffbffd9fffffdfffff5fbfff573g21/dg13/bffbdffffffdg22/dg19/7fff",
  "7f7fff5fffff5f7ffffdbfffdfffffff7fff5ffffffdg10/dffffff"]

/-- Packed bitset 17 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask17 : Nat := sunMask% [
  "g131/df7g17/7fffff7fffdg29/dg52/df7fff1fffffdfffff5f5fff5g19/dbffbf7fff3g145/7ffff7g13",
  "/7fffffffffbffffff77g10/77g21/bg157/bffdbfbffbg11/dg24/bg10/bbg54/dg17/dg41/dg17/dg21/",
  "ddfbffddg16/ddg18/dfffdffffffbg23/dg142/5g23/dffffff7g16/dfffff77g24/dg27/dfffffdg19/7",
  "fffff5fffffdg11/77g10/dg250/3g28/7g24/bg10/73g36/dfff3bfffffff3fff75fffffffffbbfffff7f",
  "fffff7bff3fffffffdfffdffbfffbg388/bfffffbg41/bg17/bg11/dfffffffdfffdbg30/dffffdg18/dff",
  "fdffffffdg136/dg17/dff3ff7f73ffdffbffdg12/7fffff773g46/dg22/dg19/7fffff7fff5fffff7ffff",
  "ffdffffdfffffff7fff5ffffffdg10/dffffff"]

/-- Packed bitset 18 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask18 : Nat := sunMask% [
  "g133/7g17/7g94/7fff3fefffffffff7fefffefffffff7g15/bf7fff3f6g21/ag121/7ffff7fffffbg11/d",
  "fffff9ffffff7ffffbffffff77fffffffff9g11/dg160/dbfefffeg10/dffffffffefffeg11/bg72/eg53/",
  "eg40/dfeffcdg16/dg23/dfffffdg24/dg130/dg11/5g23/dffffff6g16/dfffff77g365/3g17/bg10/7g2",
  "4/bg10/77g22/eg17/7ag11/7efffffffffbaeffff7ffffff7fff3g12/bfffffbg28/bg125/7feffffdfff",
  "fdffeff5eg12/efffcfffff7g17/dg17/7ffeffeg26/eg59/7fffffeg34/7g17/7g89/efffdbg24/efffff",
  "efffcfffffbbg16/dg29/bg134/7ff7f77ffdfffffdg19/77g14/9fffffff7g46/dg11/dfffffff7ffffff",
  "fff5fffff7f7fffffffffdfffffff7fff5g17/dffffff"]

/-- Packed bitset 19 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask19 : Nat := sunMask% [
  "g128/7ffff7g17/7g96/efbfefffffff6fff6g11/7fffbg13/7fff3f6ffefffffeg367/bffeg11/cg10/ef",
  "ffffffcffffdbfbg11/bg14/dg39/dfdffffffdffffffffdg35/dffeffcg40/dfeffddg16/dg11/ddffffc",
  "fffdfdg22/efffffffdg126/dfffdedf5fffffff5g11/9g10/9fffffbf6g22/77ffffffdffdg242/7fffff",
  "cf5fffffffffceffffeffdffc7g10/def8ff7ffeffffdfffffffff777fff4f7fff5ffcffceddg25/2ff7g1",
  "4/bfffbfeg41/bfffffffffe7ffffffeg22/7bg11/7efffffffffbaff7ff7ffffff7fff3fffffaffffbfbg",
  "162/c7fffdf7fffffefffdg12/cffcff5ffdfdg11/dg12/eefefffffcfffeg130/7g77/7g29/efffdbg24/",
  "efffffcff8f9dff89dg23/ddfcdg156/7fffffdfffffdfffdg15/7f7g21/7fffff7g37/5ffdg19/77ff7ff",
  "fbf5fffff5f7ffffdfdffdfffffff77ff5ff7fffdfffffffdfffffffff"]

/-- Packed bitset 20 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask20 : Nat := sunMask% [
  "g128/7g18/dg17/dg10/7fffff7dffff7g12/dg46/eg11/6feg17/bfffffffff7fffffff3g21/efag29/dg",
  "11/bg17/cfffffeg23/bg11/efffffcg18/3fffbfbg11/dfffdf9fffffffffdf9fffbf1fffdfffffbf3g11",
  "/9fffffffffbf5fffdfffff9g22/7effffff6g10/ddg10/ef7fffeddffdccfff7fffff5f55g20/cdedffff",
  "cg29/d5ff6ffaffffffff6fd4g10/dfffffdffffbfbg11/1fffffffff8fdffdffdg38/dffffff9ffff7fff",
  "ff5ffffffbg10/7bg16/dffffff8fffffefffffbg18/7ffffefdffffd5g14/6fd4ffeefffffe54ffffcfff",
  "7f7fff5f55ff7f75fffffffffef7fffffdffeeg127/eff5effffff47g10/9g10/9fbfffaf2g15/d57ffff7",
  "7ffcf3ffff87bffffffffefeg233/7fff7eg10/7g24/afffffebfff7f7fffffffff7g12/a7ffffefffffeg",
  "18/7g22/bffffffeg23/7g11/7g10/e7ffffefffffeeg17/7bg11/7ff7fffffffbbff7fe7fffff7fffb33f",
  "fffaffffb73ff7f77g21/efeffffbg126/bfffffdg11/8fffff9g11/bfffff9g17/dg17/dg32/5bg28/c9f",
  "ffffdg16/5dffff7g12/9ffffdfffffedg52/7g17/7g11/7g44/bg32/ecfffff88bffddg10/dddfffffbff",
  "fcg18/bbg125/7g11/5fff7fffffffdfff7fffff5g17/7fffff5f5fffffbfffff3g36/bff5ff9ffffffff7",
  "ff9ffffffff7fffff5bf1fffff1ffffffff7bfbffffffff7ff1g14/dfffffffff"]

/-- Packed bitset 21 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask21 : Nat := sunMask% [
  "g128/7g59/7g59/eg11/6feg35/3g21/efeg354/dffeg11/effdg21/bfbg11/9g11/dffdffdg38/dffffff",
  "9ffff7fffff5g18/bg16/dg18/bg23/efdfffffdg16/dfffeeffffffddg33/efffffffdffeeg130/5effff",
  "fff7g10/9g10/9fffffff6g22/77ffcffffff8fbffffffffefeg237/7eg58/7g12/ag11/eg41/bffffffeg",
  "47/7g11/eg30/7g10/bbffffe7g10/77fffffffffbfbg34/bg144/9fffffbg17/dg35/dg32/5bg28/c9fff",
  "ffdg35/9ffffdfffffedg52/7g29/7g77/ecffffffdg27/cg18/bbg137/7g11/dfffffffff5g31/bg45/5f",
  "fdg20/7fffff5g32/5g14/dfffffffff"]

/-- Packed bitset 22 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask22 : Nat := sunMask% [
  "g298/3g150/3fffffbg11/dg33/bfbg11/dg11/5fffffffffbg138/dfffeffaffffffffefdcg21/bfbg11/",
  "dfffffffffaffffdffdg38/dffffffbg10/dg18/bg29/efffffbg18/7ffffffdffffd7g16/d5ffeefffffe",
  "7eg14/dfdg16/ef7fffffdffeeg127/effdfffffff47g10/dg18/6g16/dfffff77ffcg17/efeg310/bg53/",
  "bffffffeg35/7g10/efffffefffffeeg17/7bg11/7g10/bfffffe7g10/33fffffffffbfbg34/bg132/dg11",
  "/cg59/dg32/dg29/dbg22/dg18/bffffdfffffeg128/bg32/eefffffebbg14/dfdfffffbfffcg18/bbg137",
  "/5g11/dfffffffffdg23/dfdfffffbg48/dg11/dg23/7g23/5g24/"]

/-- Packed bitset 23 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask23 : Nat := sunMask% [
  "g298/3g65/bg90/bg11/dg23/7g11/bg11/dg11/5g152/effeffffffffeffdg35/dfffffffffeffffdffdg",
  "38/dffffffbg10/dg35/dg12/eg31/dfffff7g16/d5ffeeffffff7eg41/dffeeg130/dffffffff7g21/bff",
  "fffff6g23/7ffeffffffag10/eg312/bg53/bffffffeg35/7g10/efffffefffffeeg30/7g10/bfffffe7g1",
  "0/77fffffffffbfbg27/effffffbg144/8g59/dg32/dg29/dbg41/bg10/eg161/eeg30/bfffeg18/bbg137",
  "/7g11/dg41/bfffff7g54/dg23/7g23/5g24/"]

/-- Packed bitset 24 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask24 : Nat := sunMask% [
  "g128/7g36/dg10/7g24/dg58/7g19/bg17/3g261/7fffffffeg10/ddg10/effffffddffddcg33/cdffffff",
  "cg30/7ffeffeffffffffeffcg35/5g11/dffdg41/dg11/7fffff5g17/7bg16/dffffff9fffffeg31/dg20/",
  "efdcg10/ddffffcg18/dg17/dg134/5ffffffff7g21/9fffffffeg23/7ffcffffff9fbg248/7g47/7f7g22",
  "/bg60/eg59/eg30/7g10/bfffffe7g10/7fffffaffffb73g27/effffffbg144/9g92/dbg28/c9fffffdg35",
  "/9g64/7g17/7g89/eeg30/bfffeg157/7g11/dfff7fffff7g31/bfffff7g42/dg59/5g24/"]

/-- Packed bitset 25 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask25 : Nat := sunMask% [
  "g112/ddg14/5ffdg15/ddfff7dg11/dddffffddff5fdfffffffff5ffdffddfffffdfdffffffff7fffffffa",
  "g39/6g19/bg17/3g11/7fffffffff7fbg237/7effffffeg10/dddfffffffffef7ffffcdg10/d5g11/5ff5f",
  "efffffffffcdcfff5fdfff6af3g23/7g14/eg18/8fffffbfbffffffffdffffffcg10/cffbfffffffff86g2",
  "3/6g15/ecefff5g11/dfdfff5b5fffffffffdfffffdefffff95fffefefff5fdffffeg17/efdfffffcg10/d",
  "dffefdeg10/ddfffeccffdfdfffffffffdffdg16/ddffdg113/6882g14/5effffffe6g10/93ff7dd7fff9f",
  "bg28/77ffdc6ffff95bffffffff7fbg113/dg59/dfffffdg23/dg11/dfff79g16/5effffff7g10/d5ffffc",
  "ffffdafffffdffffdf9fff7f5fffffffff5fffff7f7ffffb7fffffffffdfbfffebf2g35/7ffefeg36/bfff",
  "fefffff7fffefeefffffffffe76g23/6g10/bbffffe7fffff7g10/aafffb73g29/bffffbg21/5bg17/d9ff",
  "f6cdfff4g12/ebfff5bg23/9dfffff9g11/58g15/ag18/3bfffffffffaf9ffff7cg10/59g10/bbffffffff",
  "fb5dffff9fffffdfff7b3bg15/bfbg20/efffffebfbg26/7fffff7f7ffffbfffffffbffffffff7bg46/7g1",
  "7/7bg10/7fffff7ffffffbg16/efeg16/bffffffeg11/bbffffffffeafbfffffefffbbbg16/bbfffeg10/e",
  "feeffffbg132/dffff7dg10/19ffffdfff7ff9fffffdfffff9g16/b9ffff7g11/ddffffffff79f5g14/5ff",
  "dg20/7ff7ff59f5fffffffff9fdg17/5fffdg10/dfffffdfff"]

/-- Packed bitset 26 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask26 : Nat := sunMask% [
  "g112/ddg14/dffdg20/7dg11/dddffffdfff5fdfffffffffdffdfffffffffdfdg16/ag339/7eg17/ddg12/",
  "7fffffdg10/d5g11/dff5g11/edefffffffff6af7g38/eg18/8fffffbg10/dffffffcg10/effbfffffffff",
  "86g45/5g13/dffffb7fffffffffdfffffdeffffff5fffefeg10/eg17/efdg17/dffffdeg10/dffffedffff",
  "fdfffffffffdffdg17/dg116/6986g14/dg19/9bff7dd7g40/6g131/dg59/dfffffdg39/79g16/5g18/ddf",
  "fffdffffdffffffdffffffbfff7fdg15/7ffffffbg17/bg42/eg47/7g16/ef7g35/bfffff7fffff7g15/bf",
  "3g75/ddfffecffffcg12/ebfffdbg24/dfffffbg11/5cg15/ag18/bbfffffffffbf9fffffdg10/59g10/bg",
  "11/5dffffbg10/bbg16/bfbg27/bfbg32/7ffffffbfffffffbg56/7g17/7g24/bg253/dg16/99ffffffff7",
  "ff9fffffdg28/7g12/dffffffff79f5g38/7ff7ff5bf5fffffffff9g19/dfffdg20/"]

/-- Packed bitset 27 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask27 : Nat := sunMask% [
  "g131/dg15/dffff7g12/dfdffffffff7g11/7ffdfffffffffdfdg56/6g19/bg17/3g23/bg238/effffffeg",
  "10/ddg10/ef7ffffddg11/dg14/5fefffffffffcdefffffdg30/7g14/eg24/bfbffffffffdg17/dg59/5g1",
  "8/bg16/dffffff9ffffeg30/efdfffffcg14/efdeg10/ddffffcfffdfdfffffffffdffdg17/dg134/5efff",
  "fffe7g10/9g10/dg30/77ffdf6ffff9dg249/5eg17/dg10/dffffffdffffffbfff7g11/5fffff7ffffffbg",
  "60/eg47/7g42/6g10/bbffffe7fffff7g10/affffb73g34/bg130/ag18/bbfffffffffafbffff7dg10/5dg",
  "11/bfffffffffb5dg10/dg22/bg22/efffffebg41/bg64/7g17/7bg10/7g12/bg64/eafbg52/bg137/7g11",
  "/dbffffffff7ffbg34/7g39/5ffdg20/7ff7ff5bf5g29/5g14/dfffffffff"]

/-- Packed bitset 28 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask28 : Nat := sunMask% [
  "g128/5g36/dg10/5g17/dffffffdg10/7g47/6g37/bg21/7fbg237/7g18/ddg18/dg10/ddg14/dfeffffff",
  "fffcdefffffdg45/eg53/dg53/efffff5g17/5bg16/dffffff9ffffefeg30/dg20/efdeg10/ddffffcg18/",
  "dg17/dffdg131/5g19/9g10/bg34/df7ffff95fffffffff7fbg237/5g18/ddfffffffffdbfffffdffffff9",
  "fff7f5g22/b7fffffffffdg49/eg47/7fffffeg47/bfffffe7g16/affffbf3g29/bffffbg130/bg29/bfff",
  "ffffdg10/ddg34/dg22/bg28/ebg41/bg64/7g17/7bg23/bg64/ebfffffffeg22/bg173/dfffffffff7g31",
  "/bfffff7g42/dg23/7g35/dg24/"]

/-- Packed bitset 29 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask29 : Nat := sunMask% [
  "g112/ddg14/dffdg20/7dg11/dddffffddff5fdg15/dffffffdfdffffffff7fffffffag39/6g59/7fbg256",
  "/ddg18/dg10/dg15/dg11/edcfffffdffffef7g38/eg66/a6g39/ecffff5g18/b7g15/dffffff95fffffef",
  "ff5ffffffeg19/dg20/efdeg10/dffffeccg34/ddg117/b96g14/5g19/9fff7dd7fffbg34/df7g15/7fbg2",
  "20/bg16/7g18/ddffffdffffdbfffffdffffdf9fffffdg15/7ffffffbg10/dffffffbg42/eg47/7g16/e77",
  "g34/bbffffe7g16/aafffbfbg76/9fff7cffff4g12/ebfff5bg23/dffffff9g11/dcg35/bfffffffffbg18",
  "/dbg39/bbbg17/bg26/ebg36/7ffffbfffffffbg56/7g17/7g24/bg253/dg16/9bffffdfff7ffffffffdff",
  "fff9g22/7g11/ddfffffffffbf5g38/7ff7ff7bg11/9fdg42/"]

/-- Packed bitset 30 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask30 : Nat := sunMask% [
  "26f2fa26fff2333bfb3b3bf3afaafa7333ff3333f32326f6ffffffaeabfa33bbf32223f3322fff3ff2f6f2",
  "2fff33f3f32f2ff2fffffff6666ef7ff3bf3f33bffa3fafeaaaaf6ff6ff33b3bf3262efffffff6232af222",
  "3af3337fff2f6ff3733ff2223ff3f37bff333bffffff26ff2236ff22b33f336e6ff6afafaa73ff3f777f77",
  "23ff26ffffff262f22333ff333bf736aff2faabffe666f6f37fff3222fa2g223/eafaafffffff7777fee22",
  "f2eeaaaae62726f73333g12/efeffeffffffe6f363e62f2fe632b6e6622fffffffe62322ffffff27222327",
  "ff233333332bf6f3afbeab63232333333fabafafffffff27a3232322332b3367232f3f37373763222f73f3",
  "b723232bffffff26222a66ff223333376e66f6aeaaaa62b322ffffffabaeafffffffa623f2aafabf22f363",
  "32af2f22327762326fb3ff33a22322fffffff632f2f6ff22f33333fef6f6febeaef2f332f333b3f33f26ff",
  "fffff63322f27272f2fb63f23f2ff27f36fffffff3f337f3fb23ffffff6622226fff2ff3f3336a22f2eeaa",
  "aa72632273333bf72626ffffff77632262223262236b622f2fff3236f2a22f7ff333622322ffffff366322",
  "ffffff3373373a23f2bfabaa722322333f33332726g12/722332ffffff322f2ff23337f2232g25/a6fff2b",
  "bbbfb2af2f2feaffa6223f23373f72b26f6ffffff262ff222a2f22223f322afff2232f66222ff73f3f3f23",
  "3f2ffffff26ff2226fff233ff332affffaeffaa73ff3333fff3f3ff26ffffff26ff2222ff3f22ff6322ff2",
  "f22ff36f2ff2fb3ff3323ff23fffffff622a6f6ffb6fffffffa26f6fefeeef667e6f333f7g13/6e7f6f222",
  "befaabeff22faff232f6f622aff3f3bff22bb6ffffff26232266ff223333332a23f2ffffffe2f322333333",
  "232726g12/22f333222363222f2faabbbee3232ffffffff2232affffff26f22266ff3237f33f6ef2f2eeff",
  "eee6fb6237f33337f626g12/26fab237f373f6ff2f26ff36f7f3ffbffbbbg12/efaabf26fff63b3333ffff",
  "ffaebabb6223b233333327263fffffff2e233222a632322373aaafbf22323673333f33f333222333ffffff",
  "6fff762fff327f373f2f2effafaebe6ff7323f37332f26ffffffff2f273aff2f362f67732f2fffafbebe6f",
  "2f3f3ff7332f273fffffffaeaabb2eff3f333333abaafbaefaff6623b333333323a6bfffffff26f3332222",
  "33eaabfbf32f3f66f67766667f33f33f222333ffffffbfbbb7ffff3fbf3b37bf3bf7bffbbfff3b37bf3b37",
  "bffff7ffffffbfff37bf3bf7bf3bf7bf3f3fff3b37ff7b3fbffb37bf3b37g114/662faaa6ffba3f3fb33a2",
  "ff2afafaf622fbfffffff272fa6ffffff2f2fa2223fb26f3fe3aaafaf323fb6622fff37ffbf222fa2g12/3",
  "ffff37f3733ffffffbfbbbf7f777f7f3733bfb737ffffff3ff333bfbbbbffffff3f3f3f3f33377f373f3ff",
  "3337ff777fffffff622f62efff6333ff7ffffffeeeefeeaabfe3373f7a326f6g12/2622f66e67f7666fff3",
  "233f66f23ff77fff72223f6ffffff"]

/-- Packed bitset 31 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask31 : Nat := sunMask% [
  "26f2fa26fff2333bfb3b3bf3afaafa7333ff3333f32326f6ffffffaeabfa33bbf32223f3322fff3ff2f6f2",
  "2fff33f3f32f2ff2fffffff6666ef7ff3bf3f33bffa3fafeaaaaf6ff6ff33b3bf3262efffffff6232af222",
  "3af3337fff2f6ff3733ff2223ff3f37bff333bffffff26ff2236ff22333f336e6ff6afafaa73ff3f777f77",
  "23ff26ffffff262f22333ff333bf736aff2faabffe666f6f37fff3222fa2g223/eafaafffffff7777fee22",
  "f2eeaaaae62726f73333g12/efeffeffffffe6f363e62f2fe632b6e6622fffffffe62322ffffff27222327",
  "ff233333332bf6f3afbeab63232333333fabafafffffff27a323232233233367232f3f37373763222f73f3",
  "b723232bffffff26222a66ff223333376e66f6aeaaaa62b322ffffffabaeafffffff2623f2aafabf22f363",
  "32af2f22327762326f33ff33222322fffffff632f2f6ff22f33333fef6f6febeaef2f332f333b3f33f26ff",
  "fffff63322f27272f2fb63f23f2ff27f36fffffff3f337f3fb23ffffff6622226fff2f73f3336a22f2eeaa",
  "aa72632273333b772626ffffff77632262223262236b622f2fff3236f2a22f7ff333622322ffffff366322",
  "ffffff3373373a23f2bfabaa722322333f33332726g12/722332ffffff322f2ff23337f2232g25/26fff2b",
  "bbbfb2af2f2feaffa6223f23373f72326f6ffffff262ff222a2f22223f322afff2232f66222ff73f3f3f23",
  "3f2ffffff26ff2226fff233ff332affffaeffaa73ff3333fff3f3ff26ffffff26ff2222ff3f22ff6322ff2",
  "f22ff36f2ff2f33ff3323ff23fffffff622a6f6ffb6fffffffa26f6fefeeef667e6f333f7g13/6e7f6f222",
  "befaabeff22faff232f6f622aff3f3bff22bb6ffffff26232266ff223333332a23f2ffffff62f322333333",
  "232726g12/22f333222363222f2faabbbe63232ffffffff2232affffff26f22266ff3237f33f6ef2f2eeff",
  "ee66fb6237f33337f626g12/26fab237f373f6ff2f26ff36f7f3ffbffbbbg12/efaabf26fff6333333ffff",
  "ffaebabb6223b233333327263fffffff26233222a632322373aaafbf22323673333f33f333222333ffffff",
  "6fff762fff327f373f2f2effafaebe6ff7323f37332f26ffffffff2f273aff2f362f67732f2fffafbebe6f",
  "2f3f3ff7332f273fffffffaeaabb26ff3f333333abaafbaefaff6623b333333323a6bfffffff26f3332222",
  "33eaabfbf32f3f66f67766667f33f33f222333ffffffbfbbb7ffff3fbf3b37bf3bf7bffbbfff3b37bf3b37",
  "bffff7ffffffbfff37bf3bf7bf3bf7bf3f3fff3b37ff7b3fbffb37bf3b37g114/662faa26ffba3f3fb33a2",
  "ff2afafaf622fbfffffff272fa6ffffff2f2fa2223fb26f3fe3aaafaf323fb6622fff37ffbf222fa2g12/3",
  "ffff37f3733ffffffbfbbbf7f777f7f37333fb737ffffff3ff333bfbbbbffffff3f3f3f3f33377f373f3ff",
  "3337ff777fffffff622f626fff6333ff7ffffffeeeefeeaabfe3373f72326f6g12/2622f66667f7666fff3",
  "233f66f23ff77fff72223f6ffffff"]

/-- Packed bitset 32 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask32 : Nat := sunMask% [
  "f7fbfbf7fff3f3bffbffffffffabfaffffffffbffbffeef6g20/affbffbffffffag13/7g13/6feeff7ff3b",
  "fff37bfffffffefbbag17/efffffff7f77fffff3g22/67g344/eafbag19/eaabbffffffffbfbbg29/bfeaf",
  "bfffbabg15/bbbbg13/7ff37f33b3fffffffffbfbffffffffb3f3fffeg16/72e33fbbffffb3f3fff3f3g12",
  "/7f73f7ffffffff62ffaf7fffff33g10/eaffag14/eg10/77ff7fffffffefffbfaafffff3g14/7f73ff3ff",
  "ffffffbefbffffffffbfbbffffffffbebfffffffffbfbfffffeeg15/efefffffbffffeg24/bfffffffeaff",
  "eg19/efffefffffffbbfffffeffeg13/eaffefaaffffbafffffbg17/bg11/63feffffffff73f7g20/7ff3f",
  "f77f7g14/63f2ffffffff7fffff73g41/bg22/7fffffeefeffffffff7fffffe2feff6g18/6g10/73g118/7",
  "6fefffff7g15/efeffffffff37g17/7f7fff3bfffafffff2fafffbafffff6efffffffff3bb7ffffffffeba",
  "bfffffff77f7g20/bb737ff6776g13/6ff77fa2ff7fa2f2ffffbbffff76ffffffff7333ffffffffef2g11/",
  "bfffffffffeg19/6g17/afffffffffeg41/7fff7ff7777g20/7777ff77g10/7777fefffffe7ff7g10/7fff",
  "f77fffffffff777g12/effff33ff373fffffffffeebeffffffffbfbbg14/77ffff3ff7ff6ff3ff2fffffbe",
  "ffffff7ffff7f7g25/33b33g19/b3f33g13/7ff7ff73b3ffffffffb3fffffff7g11/7fff3bg18/7fffff7g",
  "10/bg12/77g16/77fffbf7g15/b7fffff7g10/b77g125/bffbff7ffffffffbg29/7ff7fffff3ff7ff3fbbg",
  "22/77ff3g20/3f7bffffffffbfbfffffffffbf3bg16/7fffbbbfffffffff3g13/7fffff7fffff7g18/7f73",
  "ff7fffffffffefefffffffb7ff7ff76f6g14/72f6ffffffff7fffff33fffff7fffffff7f7f3f7ffffff"]

/-- Packed bitset 33 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask33 : Nat := sunMask% [
  "fffffff7fffffbfffbffffffffeg41/bffbfffffffffag36/3g17/bg35/bg393/abbbg41/bffffffffbabg",
  "15/bbbbg13/7fffffbbbg10/bg11/7g23/2g34/73g10/77g10/bg12/bffbg41/bffffffffbg16/73ffbg20",
  "/bffbffffffffbg44/bg29/bg68/afffffbg11/bg150/bg22/7g29/7g29/73g154/77g17/7ffffffbfffbg",
  "29/3bg231/7g30/77g16/7g41/77g18/3fffbg11/efbg28/7g13/bffffffffbeg11/7g27/bbbfbg20/7f7g",
  "14/7ffffff7f7g33/3bg18/7g16/bg12/7g40/b7g16/b7g183/7ffbg25/77g35/bfbg11/7g21/bfbg29/7f",
  "ffff7g21/bg23/7g41/b3g15/7f3ffffffff"]

/-- Packed bitset 34 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask34 : Nat := sunMask% [
  "g17/bffffffffeffeg11/bfffffeg20/affbffbg34/6fefff7ff3bfffbfbg10/bbg17/efffffff7f7g400/",
  "aabbffffffffbfbbg29/bfeafbfffbabg32/7ff7ffbbbbfffffffffbfbfffffffffbf3fffeg16/72f3g15/",
  "7g16/73f7g129/bfbbffffffffbeg10/bfbfffffeeg28/eg24/bg43/bbg23/bffffbbffffbffffffbg92/b",
  "g15/bg41/bg29/efeffffffff7g11/7g29/73g118/7efeg21/efeffffffffb7g17/7ffffffbfffafffff2f",
  "ag21/3bg117/ef6g11/bg29/6g27/eg41/7g31/7ffff7g11/77fffefffffe7g29/77g13/effff3bffbfbff",
  "fffffffeebeffffffffbfbbg14/77g13/bff7fffffbeg11/7g27/bbbbbg43/73f3ffffffffb3g19/7fff3b",
  "g18/7g29/7g41/7g17/7g126/bg14/bg41/7ffbfbbg22/77ffbg32/bfbfffffffffbf3bg20/bfbffffffff",
  "f3g19/7fffff7g21/bg12/efefffffffbffffff7efeg26/7fffff37g15/7g10/"]

/-- Packed bitset 35 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask35 : Nat := sunMask% [
  "fffffbg11/bg26/eff6g23/bg37/efeeg10/bg41/77g28/67g383/bbg29/bfeefbffffbbg38/bfbg21/bff",
  "ffffeg18/efbfbg29/77g10/66ffafffffffbg30/eg10/77ff7fffffffefffbfaeg20/7f77ff3fffffffff",
  "efbg10/bbg22/bfffffeeg15/efffffffbffffeg24/bg116/63feg35/3ff77f7g15/bg10/7ffffffbg41/b",
  "g29/efeffffffff7ffffffaffff7g18/6g167/7g17/7f7fffbbfffefffff6faffffbfffff7efffffffff7b",
  "g10/ebabg31/bf7bfff67f6g33/bbffff76ffffffff7733ffffffffefag11/bg29/6g17/afffffffffeg73",
  "/7ffff7g11/7g11/7g18/7g10/77g13/eg10/bg23/bbg15/7g10/6ff3ff6g13/7ffff7f7g52/77g31/b7g1",
  "9/7fff7bg49/7g17/7fffbg17/bg17/bf7g170/7ff7ffffffff7ff7fbg23/77ff7g23/bg22/3bg16/7ffff",
  "bbg23/7fffff7fffff7g48/7ff7ff7g15/bg10/7g12/7fffffff7f7fff7ffffff"]

/-- Packed bitset 36 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask36 : Nat := sunMask% [
  "fffffbg11/bffffffffeffbg81/eg11/bg11/bbg58/67g369/ebbg42/bfffffffffbbg38/bfbg45/76eg33",
  "/77g10/76g10/bg12/effbg41/bg25/77ffbfffffffffeg13/bg45/efffffffbg146/ebg59/bfbg15/bg41",
  "/bg46/e2ffff7g18/6g10/73g155/7g17/7fffff3bg16/bfffff7efffffffff7bg179/eg83/7g16/7f7fff",
  "ffffff7g18/77fffffffff777g33/efbg28/7g10/7ffbg16/7ffff7g75/77f7g29/7fff7bg35/bg30/7fff",
  "fbg17/bffffff7g10/bg184/7ffbg25/77ffbg23/bg10/bg29/7ffffbbg23/7fffff7fffff7g69/73g17/b",
  "g15/7g10/"]

/-- Packed bitset 37 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask37 : Nat := sunMask% [
  "7fffffaffff23ffffbffffffafeffaffffff7ffff7ef6ff6ffffffafffff3ffff3efeffb3f7fff3ffff6g2",
  "5/67e6fffff3bfffb7bfffffffeefbafffffff3fb3bf76ffefffffff6fb2fff6f7ffb7f7fff7g33/6fff2e",
  "bfff32bfff33ffffffafffbfffffff7ffff7eg11/bfff777fffff3fff736fffbfbffffe6fffff7ffff7bff",
  "ffag235/77g10/eeabafffffff7ffb3g29/3f66fbff67ff6fffefffffffffeeffefffffff76afffffff7f3",
  "7bf3g11/bfffffff3ffffffeg10/7fbfff36af3fb7ff7fffffff77ff7fffeg10/ebfbg115/efafefffffff",
  "bfbbbfffffffefebefffffffbfbfbffffeefffffffffbbffafafbfafffbfeffaffaffbeg13/bfbbbg114/7",
  "f6baeffffff3f7fb7ffffffbfebbaffffff3fffb3ff7ff7g12/7f6bb3ffffff3f6fafff7fb7ffffeg25/ef",
  "fffeg25/7fff7efeffeffffff66fff766eff7fe6ff766eg15/7ffff7g13/6ff2faffff6b3ff37ffffffaef",
  "fbeffffff33fff7f7ffe6ffffff26ff27f2ffbffaff67f2ffaf22ff36ffff6fffff77ebffaffffffff66ef",
  "effffb6g15/efefffffff3g17/6fff7f2febffaefeff26faff37ff7ffffeffffffffaebbeffffffeeebafe",
  "fff32377f33g18/33fbb3f76ff6g12/a2fff36e6f67ffffffaaffbfefff6ffffffffaebaaffffff7efaffe",
  "ffff33ffbffffffffeeg10/3ffbfbfffef7g12/aefaff3ffffffeg40/afffff3b7bffffffffbffbfffffff",
  "f33fbffef6fffffffff2efbffa2fefffa6fffaaefff2f7fff7fffff7fffffafebffffffff6fff7eafff337",
  "f7f3fffffffafeebeffffffbfffbbff6eg20/2f6f736f6fffafffbeefffff7fff77afefbg10/bbfffffff3",
  "37b73ffffffbffbg26/bffbbf3b7b33fffffff37fff77ff77ffffff7fff7fbffbfbfffffffffbffffff3fb",
  "fff37ffffffbffbbg10/b37fffff7g10/37bffbffbffff7bfffbfffff37ffff7ffffff7bffbbg115/777fb",
  "fbfffbbff7fb3ffffffbfffbg14/7fff7ffffffbfffbf3bffb37f7ff3bbffff337fb77fffff7fffffbbfff",
  "bg12/bffff77f7f33ffffffbfffbfffffff7fff33g12/3ffb37fffbbfffffff3f7fffffffff7fff7f7fff7",
  "g14/77bffffffff377ff7g18/33fff7f77ff7g12/37fbff7f7ff7777ffff37ff77fffff7ffff7bg11/"]

/-- Packed bitset 38 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask38 : Nat := sunMask% [
  "g17/bffffffffeg17/eff7g20/effbg37/67effffff3bfffb7bg10/bbg10/7fff6ffefffffff7ffffff6f7",
  "fff7g49/32ffff33g23/7g17/7g11/3g23/7g253/eeabag10/b3g29/3f6efbfff7g28/7fefffffff7f37bf",
  "3g26/eg16/36af3fbfff7ffffffff7g151/bbfffffffffebeg11/bffffeeg15/eg12/ag180/bg21/bfbg53",
  "/eg35/efffffff7fff7f6fff7ff7ffff6g21/7g13/6fffffffff6f3ff37fffffffeffbg30/7f6fffffafff",
  "7f2ffafffffbg11/7g15/7efffffff6g17/eg29/7ffffbfffefffff6feg140/efeg11/bfffffffffeg19/e",
  "g17/bfffffffffeg48/7g29/7g18/effff7g49/33ff7f3fffffffffeebeg10/bbffeeg22/eff3ff7ffffff",
  "fbg12/7g25/37b73g43/b7b33fffffff37fffffff7g11/7g23/7ffffff7g22/77g17/7g11/7g10/7g143/b",
  "bff7fb3g10/bg36/7ff7ff3fbffffffffbg39/7f7g11/bg11/3bg21/bbfffffffff7g19/7g26/77ff7g19/",
  "bfff7ff7ff7g13/7fbg16/7g14/7g12/"]

/-- Packed bitset 39 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask39 : Nat := sunMask% [
  "g109/6fe6g11/7g20/7ff7ff77g10/effffff7f7fff7g39/6fffag31/7ffff7g12/bffff77g11/6fffffbg",
  "16/7fffffeg236/7g22/7ffb3g29/3f67fbff67g28/7fafffffffff77ff7g26/eg16/beafffb7ff7g26/eg",
  "130/bffbbg23/bffffeefffffffffbfffeg11/effbffbg136/7ffbefffffff7f7ff7g18/3fffb3ff7ff7g1",
  "2/7ffbbfffffffbfffbg68/7fff7effffeffffff6efff766ffffff7fff66g16/7ffff7g13/6ff2fffffffb",
  "3ff3g19/33g23/3ffbffbfffff2ffbf23ff3g11/7feg12/77eg33/3g21/7f3febffffffff77g23/effefff",
  "fffffebffffffff3f7ffbg18/3ffbf7fffff6g30/bg19/eg10/efag11/bg20/bffffffffeg17/aff3fffff",
  "feg46/3g23/3fffffffefffffffff2ffffffffeg14/ag11/7fffffefefffffffff6g11/7g23/bffffbfffe",
  "g20/3ffffbffffffag149/bffff7g29/7g11/7bfffffbffff7bg22/7g124/bg12/3g25/7g16/7bffbf7fff",
  "f3fbffff77ffbfffffff7g29/7f7f77g18/7fff33g12/3ffbf7fffbbfffffff3f7g15/7g18/77bffffffff",
  "37g22/33fffff77ff7g12/37fbff7f7ff7fffffff37fffffffff7ffff7g12/"]

/-- Packed bitset 40 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask40 : Nat := sunMask% [
  "g109/efeeg32/7ff7fff7g10/eff6fffffffff7f7g41/ag36/7g53/7g265/7fff7g29/7g25/eeffeffffff",
  "f76ag33/3ffffffeg16/bfafffb7ff7g15/eg10/effbg155/bffffeeg13/bfffffbg29/bffbbg116/6bag3",
  "5/b3ff7ff7g15/bbg23/eg56/7fff7ffeffeg20/7ff7g23/7g16/6g41/eg14/effffffff7g17/6fffff7ff",
  "fffeffffffff67eg33/7g17/efffffafebg23/eg21/ebg37/7fffff6g40/eg12/bfffffffefeg37/bfffef",
  "7g13/efag81/3g23/afeg48/7g35/bbg28/7bg10/bg11/7fffffbg10/bbg56/bfbbg29/7ffffffbfffffff",
  "ffbg59/bg300/3bg16/7ffffbbg23/7g20/77bg40/7ff7g15/bg31/7g12/"]

/-- Packed bitset 41 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask41 : Nat := sunMask% [
  "g44/eff6g23/bg37/efeeg39/6g13/7fffffffff7g43/ag36/7g16/77g11/3g23/7fffffbg262/bbg29/bg",
  "73/bffffffeg16/bfefbfbg31/bfbg117/ag37/bffffeeg15/afbg33/bfbg116/6bfeg35/3ff7ff7g15/bg",
  "91/eg20/7g43/eg41/eg20/eg20/6fffff7g14/67efeg31/bg21/7fbffbffeeg19/eg10/bg10/ebag32/bf",
  "fbfff6ff6g34/bfffffeg10/bbffffffffefag41/eg15/efag88/7g16/efeffff7g44/eg34/bbffeg23/6f",
  "f3g10/bg12/7g106/7ffffbg11/bg37/7fffff7g11/7fffbfffffff7g27/bg117/77fbg42/7g13/bffbfff",
  "7ff7g10/bg65/3bg16/7ffffbbg23/7fffff7g57/7ff7g15/bg31/7g12/"]

/-- Packed bitset 42 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask42 : Nat := sunMask% [
  "fffffbg14/7ff7g17/7ff6ff6g17/bff7ffbg14/7g11/6ff2fffffffeeeeg18/bg13/7ff3bff6fafffffff",
  "ff7f7ffefefef77f7g11/bff7ff7ffffffbg16/a2g17/eg17/7g28/7bg23/7ffffeag241/eeg46/effeg26",
  "/eefeefffffff76af3g31/3ffffffeg18/efbfbg19/efff3fffff36bfbfffffffefa2bg38/eeg15/effbff",
  "fff6bg13/eff6ffbff73fffb23fffffffefag19/eg16/bbffffaeg15/afafaffeffffffffbg11/bfbfffbf",
  "bbbg116/6bb6g14/eg19/b3ff7fb7g15/bbg21/7f7g38/efff6g32/7ffffffefefe6g16/e7efff7fff7g16",
  "/6g14/eg17/7ffffffffeg14/effffffff6g14/6ff6ff7ff7ff7ff6ffffffff67af6g13/b7ff7g13/3g23/",
  "efebefeg17/67ffff3fbg15/eebaag13/a7ff2g13/3ff3fff6fe6g31/bffbfffffeffffffff37b3bffffff",
  "f6fe76g13/efff6g16/bbfffee6g13/effbaf7fffbg21/bfbg52/77ff7eg10/7f7ffefefef77f7g14/77f7",
  "ff7ff77f6ff7g11/76g14/6g19/b3g26/6ffbg14/7fffffff77g13/efbbbg13/beffbg22/bg14/eg23/e7f",
  "7ff3fb7ff26g72/bg29/bfffffbg264/3bffffbg11/7ffffbbbg20/7f7ffffb7fffff7ffffffff7fbf7g38",
  "/7ff7g15/bg15/bg11/7fff7f77ff7ffffff"]

/-- Packed bitset 43 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask43 : Nat := sunMask% [
  "g44/eff6g17/bfffffbg37/efeeg39/6g13/7ffefffeff7g26/bg16/bg36/7g29/bg23/7fffffbg367/3ff",
  "ffffeg18/efffbg19/efff3fffff77bfbfffffffefeag39/eeg15/efffffffffbg16/6ffbff73ffff33fff",
  "ffffffag36/bbffffeeg15/afag27/bfffffbbbg116/6bfeg35/3ff7ff7g15/bg109/eff6g22/7g161/3g2",
  "6/bffeg23/3g19/bbg32/3ffbfff6ff6g34/bfffffeffffffff77b3g10/eg37/bfffef7g23/bg21/bfbg73",
  "/efefff77g22/7g21/eg34/bbg26/6ffbg23/7g103/3fb7fff7g72/bg35/bg264/3bg16/7ffffbbg23/7ff",
  "ffb7fffff7g51/7ff7g15/bg27/7fff7f7fff7ffffff"]

/-- Packed bitset 44 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask44 : Nat := sunMask% [
  "g109/efeeg32/7ffffff7g22/77g43/aeg17/eg17/7g53/7g248/eg46/effeg26/eefeffffffff76ag40/e",
  "g18/efffbg19/efffbffffffeffbfffffffffe6g39/eeg24/6g23/7fffffeffffffffefeg19/eg22/eeg15",
  "/efffeg150/6bbeg14/eg19/b3ff7ff7g40/7g42/6g44/7g26/7g73/eg47/67ffeg17/7g13/7g23/effbff",
  "eg23/bfbg17/bg16/7ff7g13/3ffffff6ff6g34/bfffffeffffffffbffbbfffffffffeg37/bfffff7g23/b",
  "g21/bfbg56/7g16/efefff77g28/eg14/7eg34/bbg29/bg22/7g16/bbg18/bg67/bfb7g106/bg270/3bg16",
  "/7ffffbg24/7ffffbg15/7fbg40/7ff7g15/bg44/"]

/-- Packed bitset 45 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask45 : Nat := sunMask% [
  "g220/bg90/7ffffeeg292/eg27/efeg51/eg18/eg47/a2g39/eeg18/bfffff6g23/7fffffag10/eg42/eeg",
  "15/efeffffeg148/bb6g34/b7fffff7g16/bg23/7g238/bfeg17/7g40/beg27/bg17/bg40/eg37/bg17/bg",
  "10/ef6g34/bfffffe7g16/beg87/eg17/eg49/eg34/bg70/bbg83/7ffffb7g106/bg270/3g22/bg29/bg17",
  "/bg59/bg44/"]

/-- Packed bitset 46 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask46 : Nat := sunMask% [
  "g23/7g20/eff6g61/eeeg40/eg16/efffeg83/7g28/7g24/7g373/7ffffffeg18/eg23/efff7fffff7g11/",
  "efeg40/eeg15/effffffff7g20/bff77ffff37fffffffffag36/bfffffeeg15/afeg27/bfffffbbg117/eb",
  "feg35/7fffff7g123/efeg21/efff7g143/bfff7g13/3g23/effbeg25/bg35/bg17/3ff3g41/bg14/7ff3g",
  "10/efeg17/7g16/bffffee6g16/beg103/efefef7ff7g17/7ff7fff7ffff7g12/eg34/bg27/eg58/bg26/b",
  "g41/7ff3fb7ff7g109/bg333/7fbg59/bg27/7fffff7g10/"]

/-- Packed bitset 47 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask47 : Nat := sunMask% [
  "fffffag59/bfffff3g23/3g13/e66g52/77fffefffeff7g12/bfffff6fffbfbfbff77fbg11/bg35/7g16/7",
  "7g11/3g16/6ffffff7fffff3g262/bbg25/efffbfffffffffbbg80/7fff7fffeg23/efff7fff7f77g10/66",
  "efag49/7fff7fffffff2fffbg19/bfff3fffff3fffffffffag36/bg22/afafffffbg21/bbffffbbbg115/6",
  "63feg31/bfff3g19/efbfag15/bg63/bf7g16/7ffffffafafb6g12/bfffff6fffbf3ffff73fbg151/bf7g1",
  "5/7f7f7fffbbffeg13/bfffff7eff3ffbff77bg10/ebfbg31/bf73g40/bbffff77ffffffff7733ffffffff",
  "6f6g57/efffff7g19/7g23/eg35/7f7g16/77fefefff7g19/77ff7fff7fff77g12/eg33/7b3g15/7g10/6f",
  "fbg16/7ffff7f3g52/7g47/7ffbfb7ff77b7g47/37g16/77fffbffff7ff7fffffffffbbfffff7g10/bb7g1",
  "15/77g53/7ff7ffffbfff7ff7g10/bffffffff7fffff7ffb7g45/73bg15/77ffffbbg23/7ffff33bfff77g",
  "70/bg17/bfffff7fff7fffff7g10/"]

/-- Packed bitset 48 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask48 : Nat := sunMask% [
  "fffffbg105/eg83/6g11/7fbg401/bfffffffffbbg116/7fffff77g10/76g64/afffbg29/bfffffffffeg6",
  "7/bg146/63g77/bg94/7g29/77g155/7g17/7g23/bfffff7efffffffff7bg10/eg36/7g47/77ffffffff77",
  "77g154/7g18/7g28/77g10/77g46/7g17/7g10/7ffbg16/7ffff7g108/7fff7b7g65/7g22/bbfffff7g10/",
  "bbg206/7fffff7g68/7g29/7ffff77ffff77g88/bfffff7fff7g16/"]

/-- Packed bitset 49 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask49 : Nat := sunMask% [
  "fffffbg65/bg37/e7eg52/7ffffeffffff7g18/eg10/7ffbg501/eg27/7fffff77g10/e6ffag53/7ffffff",
  "fafffbg23/7fffff3fffffffffeg59/efefffffbg28/bbg116/6bfeg35/7g21/bfeg105/afeff6g18/eg18",
  "7/7fffbbg23/efffffffff7bg10/ebfbg76/bg14/77b3ffffffffefeg57/eg87/7g16/77fffffff7g20/7g",
  "11/7g12/eg62/6ffbg16/7ffffff7g106/7fff7bg71/bg35/bg117/7g57/7ffffbffffff7g10/bffffffff",
  "7fffff7ffb7g64/7ffffbbg23/7fffff7fffff7g70/bg27/7fffff7g10/"]

/-- Packed bitset 50 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask50 : Nat := sunMask% [
  "fffffeg104/eeg57/efffeff7g29/7g50/7g349/eg95/7fffffffeg23/efff7fffff77g100/bg19/ag36/b",
  "g22/afeg27/bbffffbbg117/ebfeg31/bg25/bg109/eff7g184/bg17/7fffffffbbg26/bffbg50/bff3g41",
  "/bg14/77f3g10/eg107/eg54/7ffffefff7g20/7g11/7g12/eg34/b7g26/6g19/7ffffff7g100/7ffbfb7f",
  "f77b7g70/bg35/bg117/7g62/bg32/7ffb7g177/bg27/7g16/"]

/-- Packed bitset 51 in the quad geo2r11neg y certificate. -/
noncomputable def certificateQuadGeo2R11NegYMask51 : Nat := sunMask% [
  "g110/7eg64/7g18/eg10/7g496/7g35/7fff7f77g11/eg64/ag43/ag89/bbg123/ebg77/bg94/7g228/bff",
  "ffffefffffbg101/7ffffffff77f7g173/7ffffffff7g20/7g11/7g48/7g26/7g19/7ffffff7g100/7ffbf",
  "b7ff77b7g48/7g16/7fffffffff7g12/bbg16/bb7g115/7g95/7fff7g195/bfffffffff7g16/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R11NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R11NegYMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R11NegYMask2
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := (sunMask% ["g2592/"])
private noncomputable def m8 : Nat := certificateQuadGeo2R11NegYMask3
private noncomputable def m9 : Nat := certificateQuadGeo2R11NegYMask4
private noncomputable def m10 : Nat := certificateQuadGeo2R11NegYMask5
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R11NegYMask6
private noncomputable def m13 : Nat := certificateQuadGeo2R11NegYMask7
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := certificateQuadGeo2R11NegYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo2R11NegYMask9
private noncomputable def m16 : Nat := certificateQuadGeo2R11NegYMask10
private noncomputable def m17 : Nat := certificateQuadGeo2R11NegYMask11
private noncomputable def m18 : Nat := certificateQuadGeo2R11NegYMask12
private noncomputable def m19 : Nat := certificateQuadGeo2R11NegYMask13
private noncomputable def m20 : Nat := certificateQuadGeo2R11NegYMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R11NegYMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R11NegYMask16
private noncomputable def m23 : Nat := certificateQuadGeo2R11NegYMask17
private noncomputable def m24 : Nat := certificateQuadGeo2R11NegYMask18
private noncomputable def m25 : Nat := certificateQuadGeo2R11NegYMask19
private noncomputable def m26 : Nat := certificateQuadGeo2R11NegYMask20
private noncomputable def m27 : Nat := certificateQuadGeo2R11NegYMask21
private noncomputable def m28 : Nat := certificateQuadGeo2R11NegYMask22
private noncomputable def m29 : Nat := certificateQuadGeo2R11NegYMask23
private noncomputable def m30 : Nat := certificateQuadGeo2R11NegYMask24
private noncomputable def m31 : Nat := certificateQuadGeo2R11NegYMask25
private noncomputable def m32 : Nat := certificateQuadGeo2R11NegYMask26
private noncomputable def m33 : Nat := certificateQuadGeo2R11NegYMask27
private noncomputable def m34 : Nat := certificateQuadGeo2R11NegYMask28
private noncomputable def m35 : Nat := certificateQuadGeo2R11NegYMask29
private noncomputable def m36 : Nat := certificateQuadGeo2R11NegYMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo2R11NegYMask31
private noncomputable def m37 : Nat := certificateQuadGeo2R11NegYMask32
private noncomputable def m38 : Nat := certificateQuadGeo2R11NegYMask33
private noncomputable def m39 : Nat := certificateQuadGeo2R11NegYMask34
private noncomputable def m40 : Nat := certificateQuadGeo2R11NegYMask35
private noncomputable def m41 : Nat := certificateQuadGeo2R11NegYMask36
private noncomputable def m42 : Nat := certificateQuadGeo2R11NegYMask37
private noncomputable def m43 : Nat := certificateQuadGeo2R11NegYMask38
private noncomputable def m44 : Nat := certificateQuadGeo2R11NegYMask39
private noncomputable def m45 : Nat := certificateQuadGeo2R11NegYMask40
private noncomputable def m46 : Nat := certificateQuadGeo2R11NegYMask41
private noncomputable def m47 : Nat := certificateQuadGeo2R11NegYMask42
private noncomputable def m48 : Nat := certificateQuadGeo2R11NegYMask43
private noncomputable def m49 : Nat := certificateQuadGeo2R11NegYMask44
private noncomputable def m50 : Nat := certificateQuadGeo2R11NegYMask45
private noncomputable def m51 : Nat := certificateQuadGeo2R11NegYMask46
private noncomputable def m52 : Nat := certificateQuadGeo2R11NegYMask47
private noncomputable def m53 : Nat := certificateQuadGeo2R11NegYMask48
private noncomputable def m54 : Nat := certificateQuadGeo2R11NegYMask49
private noncomputable def m55 : Nat := certificateQuadGeo2R11NegYMask50
private noncomputable def m56 : Nat := certificateQuadGeo2R11NegYMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [30847, 63740, 39807, 39781, 63799, 126883, 187325, 24088, 43402, 50341, 78318, 30886, 59227,
    16928, 40281, 399, 59393, 50454, 78554, 44376, 140254, 29143, 84410, 34003, 40982, 31247,
    22801, 70639, 137738, 124885, 31836, 78569, 50699, 87600, 29171, 25521, 38716, 119192, 43449,
    87675, 72812, 34260, 42026, 69037, 38591, 59694, 137698, 72745, 25497, 115137, 44760, 78736,
    24502, 44938, 70332, 86077, 65852, 189101, 42431, 60165, 40970, 167323, 60003, 125161, 184269,
    79756, 34589, 42091, 248494, 72980, 34393, 25385, 87417, 98964, 76918, 59700, 34546, 68452,
    118760, 154595, 175867, 25442, 22755, 38602, 60313, 41357, 42074, 69157, 1858, 53518, 118320,
    66768, 125270, 106046, 134311, 200184, 173048, 79957, 86538, 29521, 1398, 87731, 18957, 78828,
    162333, 86293, 79580, 115367, 108913, 84668, 64393, 38943, 183046, 41261, 92145, 96267,
    136111, 189946, 115246, 19719, 73214, 195402, 96280, 52169, 121346, 45996, 31577, 52522,
    38675, 87724, 66656, 147617, 78418, 60932, 80844, 73525, 51820, 73353, 84697, 86425, 198802,
    87772, 197448, 225646, 179444, 46064, 109098, 241016, 193607, 157236, 149340, 84851, 170490,
    40681, 87788, 78051, 69513, 164727, 54359, 46169, 9972, 241519, 77324, 189601, 197604, 65500,
    82288, 52710, 87884, 52740, 11894, 42486, 46234, 88105, 183296, 145585, 46251, 46259, 227274,
    147966, 43704, 66127, 85014, 42758, 39109, 53076, 91009, 82037, 187885, 87987, 159605, 74039,
    112414, 236669, 122163, 12071, 35665, 78369, 24486, 46352, 47235, 237060, 84768, 152132,
    239000, 179878, 107294, 178429, 46813, 247479, 46140, 54398, 88080, 134744, 47555, 81900,
    3800, 85861, 10199, 157332, 11341, 146851, 74320, 100514, 40124, 3496, 85032, 87967, 92939,
    93298, 26877, 127693, 54122, 54133, 88204, 19464, 90779, 60627, 84762, 88208, 99518, 203213,
    74096, 100827, 87475, 169073, 88287, 39961, 46309, 10763, 86124, 42529, 67098, 2651, 86812,
    176904, 138520, 88042, 88074, 192530, 243802, 212407, 26168, 32532, 86732, 69571, 196957,
    87930, 114595, 71603, 157462, 53218, 99698, 159177, 9570, 88227, 64587, 4075, 82684, 88345,
    62166, 12285, 213342, 245182, 62197, 170852, 255445, 176974, 227476, 244929, 247706, 248284,
    85185, 152232, 242830, 188343, 12364, 243307, 157585, 79124, 190414, 77536, 118862, 4215,
    82785, 82808, 88442, 220383, 88489, 12625, 252574, 181161, 82990, 88531, 39388, 155160, 88550,
    83017, 177176, 69756, 88585, 4588, 88613, 171127, 237092, 130801, 137012, 146578, 88634,
    83087, 233271, 231915, 88681, 251841, 126113, 83195, 79178, 79194, 217684, 202283, 143112,
    138920, 238750, 88748, 242331, 88789, 90418, 55596, 86915, 217726, 88803, 88819, 83479, 62513,
    222465, 227646, 13499, 88873, 88911, 79243, 83584, 177387, 85348, 112904, 150661, 80375,
    81307, 261340, 252731, 72139, 144261, 62970, 236560, 230825, 235623, 81033, 104420, 250977,
    139570, 149633, 41637, 67556, 150772, 148592, 173340, 174834, 228628, 214430, 75657, 260832,
    15013, 252744, 151439, 150816, 215895, 257200, 232594, 235105, 132455, 104682, 75755, 252782,
    174178, 208258, 111518, 183477, 234642, 192948, 236282, 224355, 168224, 197227, 176381,
    120289, 210526, 216194, 33097, 111565, 231122, 231551, 41757, 264604, 244237, 211974, 252834,
    186626, 70065, 41776, 240713, 107574, 161701, 199714, 225416, 75973, 256480, 175727, 250257,
    167642, 76020, 212690, 63376, 238860, 37832, 191631, 256517, 226993, 129165, 132909, 258016,
    230224]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [33201, 252519, 196455, 252852, 155089, 57726, 88981, 136702, 249287, 137298, 133307, 168256,
    161798, 15871, 141643, 133335, 166592, 156223, 205284, 135694, 85980, 89066, 196629, 58022,
    124178, 238390, 70202, 89091, 162694, 233838, 89120, 161874, 89173, 233121, 199946, 89199,
    166798, 223420, 63533, 89225, 224259, 168307, 230333, 58395, 21873, 89253, 40376, 89290,
    41880, 87254, 89299, 218246, 231661, 182139, 89322, 182146, 89340, 166876, 91282, 27844,
    231737, 156265, 89404, 24983, 210696, 187198, 89461, 89472, 89501, 158358, 76678, 145310,
    246994, 50016, 84096, 89516, 85587, 76763, 70250, 89558, 89583, 89626, 172696, 89635, 84268,
    261345, 226273, 187267, 59043]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6792]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6792]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22227, 22392, 22380, 6927, 120493, 17127, 39824, 16977, 6891, 76886, 17412, 267, 44256, 163969,
    63987, 135896, 17085, 78665, 59343, 120324, 22722, 40238, 146651, 43494, 68402, 86182, 189646,
    72652, 81498, 44906, 44853, 34194, 234071, 141790, 207332, 128744, 197503, 128759, 34534,
    41235, 38735, 25217, 7862, 50807, 136049, 43580, 124978, 164206, 44986, 118308, 38640, 18096,
    17858, 22586, 44630, 84371, 214731, 89710, 22984, 7933, 68056, 87395, 22942, 84599, 86485,
    50782, 27994, 197526, 68133, 89733, 81353, 40910, 31787, 154578, 17666, 155791, 8379, 7836,
    89690, 128788, 140311, 24412, 61526, 89827, 64263, 7221, 60327, 200849, 155467, 140425, 51729,
    81558, 8953, 32228, 79603, 18031, 96125, 60294, 113030, 214782, 250061, 34697, 71166, 68124,
    65232, 151210, 180956, 246335, 140488, 89897, 46837, 10233, 26771, 53030, 113247, 114221,
    35680, 25438, 18942, 118782, 155451, 81743, 45781, 219165, 40042, 84867, 46784, 192557,
    175611, 9985, 86556, 9455, 138187, 84960, 202024, 2368, 240362, 46967, 147669, 69595, 68152,
    90029, 97601, 11374, 136843, 64522, 200132, 3963, 24724, 85058, 173157, 170610, 82421, 90092,
    90112, 18714, 60666, 113666, 62029, 82499, 183585, 90149, 23605, 79477, 80812, 43856, 185278,
    122253, 129793, 72761, 1006, 89875, 40031, 61371, 73816, 45912, 84842, 79646, 99565, 134360,
    28974, 52561, 77278, 26621, 228019, 11091, 84949, 170672, 106700, 238680, 187959, 146951,
    211186, 73890, 42265, 120087, 89999, 30120, 11309, 86757, 184068, 3420, 195581, 185182, 90042,
    69354, 2505, 183364, 175898, 10398, 173005, 229286, 179562, 90111, 87972, 82051, 155221,
    128994, 173214, 102943, 85752, 86018, 82524, 122202, 155436, 3643, 60719, 32371, 130432,
    91075, 69696, 82922, 130655, 223645, 169574, 194860, 155996, 90287, 165371, 90294, 116260,
    258560, 90368, 180587, 148176, 242947, 90389, 91164, 90400, 240430, 248844, 83285, 200339,
    165565, 210276, 219617, 139007, 244586, 220389, 80461, 98865, 153652, 171908, 15143, 94635,
    148781, 254050, 197253, 94803, 217997, 254476, 227170, 157017, 128367, 241358, 263531, 6548,
    216719, 217037, 225030, 106311, 57557, 154147, 95047, 241715, 205181, 189442, 155652, 218094,
    155012, 226132, 111883, 89106, 90543, 111965, 87247, 233110, 214574, 208593, 233138, 95598,
    63564, 38100, 87279, 58534, 176200, 234594, 233915, 105681, 84204, 124678, 90612, 126742,
    198515, 84286, 192190, 22206, 90655, 90659]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [6794]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6794]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [6794]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63831, 77896, 23999, 33544, 64963, 353, 17309, 40247, 33957, 277, 39894, 67970, 31216, 41987,
    25070, 42044, 78329, 407, 7097, 17199, 28558, 59182, 50514, 59245, 27943, 313, 16919, 38551,
    72923, 78732, 24099, 28943, 69017, 91806, 120513, 1358, 77131, 99325, 120605, 149233, 8247,
    40298, 44775, 150559, 22510, 31358, 71037, 59505, 200628, 90693, 156434, 90726, 86466, 78624,
    43464, 66061, 100967, 59724, 51492, 35848, 30933, 29224, 168800, 7661, 34506, 248508, 85841,
    65200, 64349, 38794, 92296, 96167, 235517, 47438, 47130, 82387, 180135, 11413, 187888, 163777,
    2571, 81324, 7790, 84620, 45182, 81449, 84805, 90687, 151799, 41077, 87754, 81573, 77162,
    201150, 61019, 192374, 108039, 160344, 81615, 38844, 40649, 115499, 84890, 80046, 82342, 3366,
    152067, 52964, 195559, 20314, 145512, 142190, 3516, 3990, 10401, 240245, 65549, 87466, 3560,
    39232, 41573, 82656, 236359, 55450, 86902, 219800, 107520, 177838, 172014, 174355, 181888,
    154066, 211117, 220085, 154293, 177987, 15792, 50010, 58368, 206807, 231835, 84122, 50086,
    50196, 84314]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22227, 67960, 77896, 97474, 33544, 22380, 33957, 6927, 16977, 22641, 25070, 64963, 6891, 67970,
    59182, 311, 40247, 407, 17309, 22510, 42044, 17085, 78665, 78732, 50514, 127332, 40238, 78329,
    28558, 59415, 114274, 146651, 17199, 212452, 76898, 28943, 44986, 38551, 84595, 90901, 30933,
    90890, 44630, 40432, 59736, 24532, 72688, 34194, 72923, 41235, 515, 99325, 136049, 7933,
    29589, 1006, 77131, 81498, 90867, 90687, 207332, 151799, 65884, 34506, 84438, 97511, 86466,
    78624, 84805, 27994, 59724, 207358, 146812, 7836, 68056, 40298, 61277, 64263, 168800, 84620,
    96125, 60327, 51123, 128788, 22984, 200849, 100967, 156434, 44775, 150559, 18319, 45182,
    18009, 137727, 120605, 90693, 87752, 137991, 71166, 96167, 18031, 1090, 44960, 34534, 164206,
    1358, 34470, 155791, 211159, 41088, 77162, 52089, 34661, 2268, 61019, 235517, 82176, 9455,
    84960, 87910, 35680, 22942, 7790, 29224, 178343, 60028, 719, 78339, 38736, 91438, 193083,
    34697, 51674, 51729, 192374, 108039, 160344, 97574, 45489, 78786, 34799, 8953, 92312, 82229,
    61104, 47438, 11091, 42265, 53788, 47130, 146569, 72535, 190108, 26771, 86765, 180135, 10350,
    35848, 10401, 187888, 91458, 90112, 65549, 62029, 54303, 80812, 66634, 92520, 129793, 101938,
    41077, 86511, 85841, 184850, 81575, 101639, 38794, 38819, 47281, 194758, 84840, 51580, 84871,
    79646, 99565, 198238, 90758, 77264, 84890, 192557, 185298, 228019, 81827, 78988, 102412,
    35757, 170672, 107963, 187959, 73890, 82342, 150947, 211295, 214600, 11309, 73984, 184068,
    52915, 53949, 152067, 68185, 3420, 82403, 217108, 39097, 52964, 61772, 136843, 90042, 113460,
    10398, 82051, 155221, 60588, 239723, 195373, 19537, 41573, 23605, 147469, 74508, 189565,
    117987, 82838, 12579, 39331, 148124, 169574, 257102, 130754, 36157, 142718, 235565, 258560,
    83098, 90814, 180587, 257697, 240430, 219485, 130917, 74893, 219617, 5066, 245373, 135465,
    256427, 156504, 188150, 176365, 210475, 132503, 148781, 172014, 243371, 206664, 174355, 70058,
    234432, 211117, 235398, 243122, 77780, 87561, 154293, 196527, 177987, 133326, 91212, 57980,
    233025, 76268, 39567, 90543, 85487, 50010, 38004, 58278, 112115, 208580, 208593, 63564, 38100,
    91248, 31676, 206807, 58534, 228833, 58723, 240234, 50086, 265060, 192190, 90655]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [13, 30873, 25010, 23981, 22392, 118219, 120493, 59301, 63882, 6960, 38899, 118683, 43494,
    175806, 41987, 7622, 71037, 189703, 170159, 25106, 63813, 59343, 65347, 201863, 16956, 193213,
    29494, 151018, 97975, 149358, 52115, 112488, 493, 24118, 38611, 22851, 17666, 114917, 60787,
    201150, 81817, 114999, 30075, 147669, 96808, 24479, 99533, 122489, 204282, 152740, 94274,
    70003, 220395, 63039, 243180]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6794]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22392, 63831, 23999, 120493, 39894, 17412, 135896, 39824, 6960, 7097, 41987, 267, 277, 63987,
    59343, 69017, 149233, 22586, 63813, 22722, 43494, 44853, 71037, 90726, 81324, 569, 120513,
    25406, 41008, 22851, 203938, 120087, 193213, 25438, 31787, 66061, 18096, 51352, 17666, 197526,
    248508, 40649, 240289, 81817, 89897, 147671, 3990, 16956, 78886, 29616, 97975, 18942, 61371,
    201150, 34988, 180956, 115499, 3162, 238680, 195559, 53030, 20314, 11370, 3516, 2523, 90092,
    90149, 86018, 39232, 213070, 185278, 35986, 69696, 86902, 107520, 132379, 258623, 263531,
    189442, 155652, 83644, 206772, 15792, 87247, 49975, 214574, 126666, 84122, 50196]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [25010, 27921, 118219, 70, 197479, 16843, 23999, 22794, 63831, 39824, 31260, 76882, 6960, 277,
    64981, 38899, 31525, 81324, 41040, 569, 183004, 149233, 25106, 39894, 63813, 25438, 45051,
    41008, 71037, 97975, 150502, 8198, 155766, 193447, 22851, 65347, 17564, 66061, 8323, 91416,
    142113, 170354, 145655, 84732, 16956, 193213, 30969, 18096, 114917, 51326, 78029, 201150,
    168038, 40070, 198333, 112488, 81817, 96637, 195559, 122021, 10653, 39232, 109992, 242939,
    252468, 70003, 220395, 261861, 243180, 233138]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6794]
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [16826, 24005, 25051, 30871, 40410, 167111, 72381, 95, 77909, 127132, 126883, 80673, 17412,
    17295, 126798, 86138, 91515, 446, 189646, 29468, 80688, 95944, 44410, 24099, 17330, 97903,
    212451, 68369, 42045, 28558, 187731, 7080, 59393, 24500, 125065, 90867, 149221, 162749,
    141790, 126857, 108798, 25281, 140262, 68315, 34255, 24159, 34569, 102189, 44849, 90890,
    34260, 40910, 179855, 120567, 50552, 125161, 22755, 25277, 28486, 218957, 51384, 8038, 189782,
    40947, 124917, 91614, 64311, 80825, 7836, 68402, 32012, 149233, 170187, 86209, 34095, 201248,
    156603, 167231, 59976, 1049, 7666, 34331, 59538, 136049, 147566, 70728, 43514, 81040, 1209,
    24321, 91806, 723, 134164, 189835, 41368, 23154, 25385, 32064, 136733, 38735, 65089, 43449,
    1300, 188757, 65381, 23287, 18503, 140341, 122257, 192325, 189880, 1799, 117672, 91438, 86394,
    34699, 87711, 102482, 125226, 134655, 108016, 60856, 195214, 18513, 207381, 28119, 42454,
    194486, 79762, 2159, 175931, 70359, 122297, 84840, 86425, 105854, 219196, 86445, 189213,
    89747, 2717, 135980, 102322, 117778, 1486, 167876, 243705, 38666, 127753, 136780, 9098, 1646,
    2067, 72488, 214789, 151861, 113324, 45815, 68114, 19734, 121324, 19207, 125321, 125628,
    39909, 121945, 18638, 172827, 180276, 78049, 230401, 106758, 3173, 35764, 89930, 47006,
    185226, 24793, 159177, 145707, 78029, 79580, 156727, 247729, 45759, 52036, 41251, 141921,
    125270, 19159, 179496, 19717, 108039, 45935, 66814, 86325, 89788, 121409, 46744, 179876,
    101095, 87780, 150364, 192530, 192557, 174031, 102754, 138447, 134538, 79005, 193236, 32525,
    46882, 86692, 82288, 68876, 225049, 81859, 114551, 228160, 46967, 138213, 212512, 121450,
    164806, 121494, 11320, 90029, 86765, 19404, 34885, 23522, 9528, 2482, 3979, 175892, 11533,
    221412, 210811, 74091, 107072, 93028, 78125, 145716, 118347, 82083, 39232, 208835, 125382,
    175345, 46356, 35740, 164676, 86406, 1702, 80859, 174313, 19711, 154631, 38844, 9268, 40649,
    79632, 46753, 80017, 20007, 241221, 82250, 89964, 157444, 61121, 89905, 106700, 106713,
    203501, 47051, 216898, 85000, 54445, 151042, 82367, 127625, 121458, 30120, 109403, 130315,
    227274, 216297, 146855, 74307, 3401, 158567, 39097, 3487, 3496, 125728, 35560, 91009, 93326,
    126919, 69677, 219225, 73656, 82483, 65532, 175957, 99698, 85752, 206894, 31098, 3610, 81101,
    54273, 86099, 109518, 125404, 74165, 194278, 176904, 195455, 141148, 99767, 87488, 213011,
    2307, 70373, 77973, 29829, 88080, 81232, 106053, 68152, 97601, 3430, 182299, 61836, 134611,
    100308, 42117, 185433, 27022, 79094, 170768, 170799, 147343, 170819, 62196, 251092, 54730,
    217549, 182956, 170904, 259183, 12395, 263168, 79126, 136679, 88459, 220383, 4299, 177015,
    203516, 80087, 140574, 85776, 248175, 214505, 125898, 154828, 122408, 219367, 170993, 259767,
    125957, 152410, 193294, 86848, 126009, 86874, 106878, 233257, 251169, 243769, 229906, 4814,
    232197, 135124, 206539, 135159, 140604, 250496, 228327, 130871, 91164, 88710, 203873, 218774,
    162418, 246169, 13229, 184116, 251186, 65660, 184205, 203898, 200339, 83347, 138924, 122758,
    126170, 131016, 88789, 90418, 180304, 90444, 219583, 4960, 4991, 180346, 106897, 87544, 85348,
    13593, 131089, 261676, 204401, 237361, 243486, 243500, 139142, 251227, 194945, 225872, 140743,
    251234, 190918, 98429, 194179, 190929, 137099, 213111, 257863, 193356, 263625, 241083, 204507,
    212183, 212539, 262302, 241463]
private theorem eq15c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [263744, 160174, 131378, 131410, 135299, 103857, 28856, 241826, 244954, 110700, 119626, 234405,
    158749, 251992, 42920, 48285, 178767, 203805, 242068, 163851, 103981, 251811, 211469, 113745,
    42985, 245910, 211516, 158098, 56298, 244812, 5427, 43089, 122908, 208947, 228433, 208973,
    135357, 136188, 246592, 139272, 181602, 108418, 37132, 193539, 181661, 141164, 217210, 231815,
    21469, 212975, 196222, 221072, 37313, 171691, 123410, 48539, 62737, 191232, 111159, 222142,
    56615, 187547, 140842, 201198, 196255, 149562, 48731, 139445, 80387, 257174, 250438, 132050,
    243689, 14801, 151659, 262410, 243531, 166104, 242651, 219839, 111325, 264840, 235055, 166182,
    166213, 248365, 41674, 229000, 220781, 146122, 104682, 224952, 37518, 132516, 40347, 112996,
    111565, 123941, 128367, 31120, 123966, 262361, 126483, 182795, 256468, 186701, 212037, 191569,
    228699, 236484, 251686, 213905, 251332, 181930, 63451, 101508, 251356, 87103, 243123, 227869,
    136709, 15822, 214053, 168270, 140943, 140960, 230241, 176157, 133347, 233019, 141004, 205314,
    251574, 180532, 215606, 150230, 83811, 30719, 250716, 63532, 58285, 209085, 16365, 258039,
    258839, 133665, 180090, 238424, 21957, 58508, 265542, 128534, 150242, 220746, 238241, 76522,
    16562, 166963, 220253, 133754, 210666, 65748, 201730, 173630, 234604, 233915, 38297, 105709,
    156317, 203631, 84051, 76701, 126697, 38373, 179700, 180155, 162176, 124627, 255316, 196771,
    64899, 84249, 264241, 173660, 192186, 187291]
private theorem eq15c450 : m15c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [50276, 22227, 44122, 63831, 27921, 22380, 16928, 78192, 31199, 22415, 44256, 39894, 22586,
    76886, 78281, 16919, 25153, 39824, 188721, 416, 22712, 17004, 7068, 127408, 59310, 40980,
    81324, 24088, 221320, 267, 29143, 7133, 41109, 6891, 135896, 40238, 72652, 70332, 44986,
    126868, 61277, 34534, 237577, 25438, 120787, 43494, 124885, 31295, 96084, 8168, 95900, 167323,
    50782, 128744, 34224, 65065, 705, 65084, 762, 89722, 18907, 118271, 45226, 44630, 28953,
    102143, 66655, 119796, 78761, 64263, 68081, 86079, 17984, 7221, 66027, 100731, 127397, 193046,
    7933, 164206, 1228, 81481, 60327, 34365, 231712, 113030, 251624, 73760, 1622, 66331, 119192,
    51074, 18096, 167287, 146812, 89875, 248251, 86293, 207089, 141911, 19225, 29616, 124978,
    89794, 1492, 81573, 60824, 102365, 19015, 175046, 71426, 77225, 19694, 136083, 173748, 92296,
    92312, 81775, 19987, 175611, 89895, 9972, 66902, 202024, 81260, 196882, 162990, 40152, 224388,
    113247, 236669, 121671, 18351, 218607, 84640, 213270, 10863, 156751, 188814, 65422, 150502,
    45781, 73189, 140425, 38819, 125577, 45855, 61035, 134674, 84867, 109098, 80926, 115691,
    46153, 86732, 34858, 115582, 195559, 42758, 85058, 82421, 194773, 19435, 145609, 229113,
    173214, 35167, 23563, 53264, 53291, 122126, 61245, 108173, 79477, 46326, 136373, 67098, 2651,
    20463, 35724, 216860, 34953, 172857, 129588, 73816, 198806, 221013, 98770, 190301, 140488,
    61672, 138191, 179258, 2368, 86751, 73917, 42486, 121974, 96782, 74017, 42719, 11413, 101845,
    248990, 229026, 121025, 73636, 84762, 114221, 18757, 140399, 115883, 70823, 82730, 134976,
    261660, 152327, 204215, 4319, 130682, 90237, 232762, 169574, 155988, 210178, 88574, 156483,
    229305, 115064, 24845, 128059, 195849, 83247, 246479, 13370, 249492, 219556, 171362, 232144,
    171388, 174750, 249924, 156822, 241594, 241786, 80184, 181503, 215193, 218820, 193379, 201048,
    13896, 259296, 186172, 42908, 186223, 160955, 224563, 224581, 104056, 168182, 237852, 165829,
    215323, 224645, 247515, 139305, 239446, 251607, 14300, 140828, 222208, 255590, 203266, 205776,
    212608, 178787, 161403, 104243, 239053, 219800, 174802, 37420, 188501, 80595, 97189, 249683,
    104707, 199676, 211996, 212360, 225398, 234282, 172106, 189442, 15736, 89005, 253110, 76150,
    236594, 140079, 141643, 196584, 77869, 31637, 58336, 197436, 200602, 206236, 145186, 127316,
    90639, 89645, 124696, 126724]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [30847, 39781, 38495, 39807, 22392, 40281, 149830, 7097, 464, 87395, 120324, 17199, 1006, 89702,
    38508, 40516, 70639, 120513, 141233, 31836, 22722, 27994, 184269, 7813, 25497, 22984, 155791,
    68056, 150454, 321, 399, 45163, 81407, 51230, 163969, 149846, 140254, 22942, 34589, 164065,
    81150, 44597, 43599, 150016, 17127, 86466, 78886, 134208, 18080, 128788, 86277, 136297, 87754,
    179043, 45872, 168983, 31577, 152001, 80009, 69354, 3643, 22748, 65949, 40460, 1791, 41235,
    87675, 1257, 25442, 76931, 61371, 46510, 189946, 192374, 80864, 69467, 19874, 178429, 155496,
    88074, 151183, 138169, 11091, 80046, 240362, 86562, 35848, 170610, 128994, 89948, 129744,
    47628, 19539, 74133, 18842, 130142, 32742, 193100, 119435, 90368, 148176, 231915, 88681,
    20677, 202309, 86915, 222465, 227646, 13499, 169174, 261340, 202574, 234569, 243195, 70023,
    191401, 252768, 166330, 181869, 80618, 155652, 33400, 91239, 89253, 260456, 253319]
private theorem eq17 : m16 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [31749, 44110, 59090, 79448, 39807, 118218, 33544, 120324, 464, 22392, 120512, 29576, 18142,
    168394, 44243, 59370, 1244, 137782, 1006, 112379, 197575, 100749, 31838, 25591, 51230, 187325,
    163969, 140250, 87675, 25497, 129376, 137775, 31941, 149830, 40516, 44971, 17746, 81150,
    154578, 210094, 128764, 321, 96204, 120845, 65949, 45163, 59655, 59694, 44597, 7813, 138371,
    47628, 74133, 155435, 22942, 168800, 97541, 1945, 46418, 121205, 170289, 125507, 46496,
    145648, 152001, 88056, 174519, 134394, 88074, 151183, 138169, 11091, 240362, 142310, 128994,
    89948, 129744, 108215, 183712, 36773, 222913, 144191, 146050, 261340, 202574, 252151, 243195,
    181869, 220466, 80618]
private theorem eq18 : m16 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [167726, 79448, 118218, 41983, 57, 23995, 72638, 70577, 33544, 7097, 67988, 120324, 187325, 464,
    454, 211, 38508, 29576, 33972, 38495, 198, 180170, 113, 149830, 64990, 1244, 7358, 112379,
    222614, 25739, 96204, 44971, 7195, 17746, 125002, 140254, 399, 1279, 134208, 141233, 81403,
    155723, 84438, 151692, 35818, 40460, 1791, 7530, 81150, 128764, 1815, 46418, 2085, 222663,
    86562, 2556, 22748, 120513, 173991, 45163, 7695, 198050, 121716, 170242, 200144, 1969, 176805,
    152001, 88056, 134394, 52622, 66882, 115550, 11232, 53788, 24691, 164619, 53911, 170598, 3894,
    82403, 145685, 20299, 35080, 41514, 242024, 242049, 20677, 47725, 13762, 222913, 201401,
    235613, 93879, 202574, 243195, 265628, 191401, 265902, 255230, 33400, 91239, 248235, 248057,
    192136]
private theorem eq19 : m16 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30847, 167726, 6828, 23974, 39781, 72638, 23999, 33972, 39807, 22392, 150454, 57, 67988,
    146651, 163969, 38508, 17199, 7097, 31838, 464, 40516, 113, 149846, 70639, 18206, 44971,
    81407, 201685, 140254, 321, 399, 120513, 1006, 25392, 7695, 168983, 41148, 1257, 27994,
    155723, 128788, 84438, 150016, 22748, 1791, 86466, 59677, 184230, 222614, 81165, 136331,
    121716, 200882, 102397, 196923, 53538, 80864, 45489, 81615, 31579, 19874, 225659, 9369, 52622,
    80046, 81909, 24699, 164619, 3892, 43721, 36015, 242049, 88681, 20677, 126134, 261340, 41637,
    234569, 70023, 191401, 265894, 199655, 181871, 91239, 166931, 87578]
private theorem eq20 : m16 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [79448, 63831, 33544, 118218, 76882, 50340, 33556, 91491, 44166, 145450, 39894, 167820, 67988,
    7068, 198, 187325, 28887, 31199, 16919, 29576, 22712, 16928, 163650, 140250, 17020, 212796,
    7133, 44256, 17004, 64990, 120512, 25153, 221320, 172, 412, 135896, 168394, 158453, 22586,
    349, 40425, 44243, 72652, 1244, 454, 95900, 18142, 96204, 44971, 112379, 689, 45163, 183709,
    43913, 65065, 222610, 25438, 61277, 17998, 72821, 81409, 119804, 118271, 70332, 66027, 237581,
    102143, 66655, 193044, 766, 113030, 89735, 78732, 120845, 33757, 173991, 59828, 17746, 134208,
    141233, 162925, 120547, 59847, 141769, 17642, 18121, 25739, 102158, 70638, 28078, 118282,
    50688, 72793, 137664, 124885, 120348, 125002, 129376, 45072, 40460, 168800, 7195, 43494,
    78299, 34212, 129280, 184167, 100749, 193056, 125033, 120640, 51230, 7035, 44917, 120803,
    34224, 28953, 22984, 128764, 1815, 45226, 137813, 22637, 81150, 101966, 51241, 251624, 89794,
    157252, 66331, 170289, 136083, 84867, 163774, 9317, 35818, 65949, 1033, 81481, 51255, 34509,
    121736, 155467, 121152, 19015, 46418, 188814, 141911, 106641, 125577, 167342, 45491, 221013,
    115691, 196882, 9502, 53022, 20299, 125772, 12017, 90786, 164666, 68081, 86182, 38591, 86079,
    97541, 59655, 24355, 184453, 184868, 136297, 227400, 207089, 60382, 1513, 237596, 117620,
    1945, 213270, 175046, 121205, 175581, 53518, 183046, 45781, 73189, 164915, 46496, 80926,
    88074, 52622, 138169, 77336, 33811, 66880, 77385, 142310, 86751, 53788, 115582, 162990, 44047,
    41514, 229286, 145609, 102914, 121029, 121590, 129744, 155435, 136373, 32742, 165097, 43483,
    149933, 86169, 7813, 121120, 200144, 84640, 60824, 114265, 1969, 157277, 197970, 51533, 19109,
    2905, 92020, 1687, 147639, 73353, 73214, 61035, 198806, 190066, 92572, 88056, 98770, 134394,
    46153, 47436, 87829, 102412, 136549, 147663, 47495, 52726, 80052, 115550, 164771, 105915,
    43674, 47596, 183297, 24691, 96782, 203466, 214444, 96848, 87951, 42719, 195559, 11382, 42758,
    28147, 248990, 90092, 54110, 229113, 32674, 128994, 192637, 35167, 84762, 109485, 53264,
    112431, 122112, 137944, 99533, 122128, 39963, 102628, 169100, 39971, 18848, 140399, 121700,
    216860, 231246, 134976, 236506, 251151, 88560, 242063, 67186, 4644, 229305, 36311, 254955,
    77641, 210211, 135185, 169636, 190730, 126134, 118609, 103623, 36609, 4837, 116354, 143127,
    13370, 86915, 79672, 255003, 169174, 256268, 131086, 83538, 143209, 160041, 98388, 100564,
    157090, 13762, 131274, 215193, 193379, 215204, 222913, 251292, 237806, 160894, 107858, 169681,
    201405, 175407, 93879, 153215, 255076, 225341, 14140, 165829, 252633, 224645, 107694, 99971,
    194610, 144115, 255590, 224798, 212608, 178787, 216796, 128251, 230017, 56759, 219800, 149641,
    243193, 174834, 265628, 94491, 126298, 6161, 144363, 97729, 253520, 186608, 211996, 123977,
    255230, 76150, 133222, 140079, 238371, 90525, 262194, 31637, 97816, 58336, 89249, 242609,
    89326, 255287, 126653, 127316, 124549, 126714, 90639, 89645, 124696, 124752]
private theorem eq21 : m15 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [31749, 44110, 59090, 44122, 70671, 22415, 120324, 22227, 40764, 33599, 78329, 17230, 1325,
    127408, 44986, 197575, 39843, 80761, 126868, 149830, 95841, 163969, 59370, 68430, 59694,
    44630, 137775, 173748, 175611, 6891, 87675, 1228, 31295, 154578, 127552, 137569, 170393,
    43876, 22942, 89690, 121173, 1622, 125517, 19694, 51772, 73816, 99363, 160370, 19987, 65513,
    211186, 35480, 11250, 150585, 236669, 47628, 192644, 145739, 174750, 202409, 241253, 93611,
    104243, 144191, 202574, 81033, 151059, 57364, 195018, 192136, 126724, 50207]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [31749, 44096, 59100, 22343, 95797, 44122, 70671, 70, 57, 135853, 33599, 40764, 28386, 22227,
    17230, 180170, 225230, 1325, 44986, 197575, 187390, 50371, 59370, 198050, 174274, 126868,
    59507, 39843, 137775, 95841, 59277, 68430, 906, 44630, 91746, 127552, 137569, 141415, 163969,
    120511, 60206, 95990, 45020, 129360, 25915, 89690, 2823, 125517, 99363, 46666, 80888, 19987,
    182408, 147899, 175611, 61652, 65513, 200958, 47506, 119552, 35480, 150584, 114445, 35711,
    135237, 93611, 131434, 78240, 104243, 202574, 81033, 151059, 153799, 57364, 251514, 192136,
    126726, 87351]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [44096, 59090, 42317, 41983, 25028, 22343, 57, 50440, 70, 64050, 72636, 169380, 135853, 211,
    59277, 70577, 22415, 17230, 34547, 59310, 43396, 416, 78192, 28386, 40238, 50371, 1325,
    127408, 198050, 201684, 197575, 39843, 206407, 101693, 151694, 7530, 42020, 72706, 17398,
    188744, 135958, 31536, 121173, 137569, 163969, 95964, 60206, 1791, 129360, 40922, 33568,
    40299, 121114, 121716, 170257, 52407, 29939, 85685, 204045, 2823, 125517, 105924, 137902,
    81775, 182408, 20089, 141415, 65574, 60685, 77115, 42528, 43876, 139132, 174750, 93561,
    148507, 151059, 251518, 210696, 222106]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [25028, 22380, 41983, 44122, 70, 169380, 22227, 27921, 57, 72638, 38495, 70577, 50440, 22415,
    59310, 120324, 170030, 211, 41109, 59277, 1325, 43396, 416, 38508, 464, 40238, 78281, 78192,
    101693, 128744, 91526, 127408, 155723, 29616, 6891, 40982, 1791, 7530, 44630, 197575, 42020,
    31295, 124978, 1622, 121865, 173748, 20089, 42486, 194773, 77115, 267, 18351, 129360, 7695,
    198050, 40922, 121716, 1492, 85685, 156751, 19694, 125141, 81775, 167990, 141415, 34858,
    121974, 164619, 3816, 82403, 53291, 12037, 42528, 96920, 2651, 43876, 70823, 251393, 261660,
    4319, 130682, 122607, 47725, 174750, 242097, 94205, 174802, 16441]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 167726, 169380, 70, 25028, 33544, 57, 44376, 230, 72636, 44155, 167820, 50333, 67988,
    70577, 464, 23995, 50440, 120330, 38508, 211, 50515, 78281, 416, 378, 399, 349, 29377, 59310,
    64050, 44256, 170030, 158453, 64990, 188721, 17158, 198, 250, 16919, 6911, 33972, 17004,
    17020, 22415, 221320, 267, 31199, 39894, 140250, 28887, 454, 227390, 50340, 96204, 7540, 7695,
    172766, 66655, 137, 172, 183709, 91526, 124885, 17398, 61277, 155723, 101693, 762, 125033,
    78299, 42020, 72706, 31295, 124978, 102143, 222614, 188744, 86182, 44971, 112379, 34224,
    28953, 59677, 51255, 193044, 64263, 43494, 1244, 81150, 120348, 25739, 7942, 28078, 120845,
    1084, 1033, 7195, 1325, 59828, 198050, 40922, 184230, 1815, 80926, 155503, 33811, 164836,
    95896, 33757, 17984, 45163, 1279, 77131, 7530, 135958, 121716, 117620, 65422, 1689, 53518,
    105924, 24423, 9317, 81775, 89895, 77336, 47436, 183155, 66880, 47533, 35818, 3816, 196882,
    162990, 53022, 145685, 61807, 53062, 194773, 41514, 45072, 1791, 38587, 86079, 66027, 121114,
    170242, 1440, 164295, 85685, 213270, 2085, 121230, 125496, 42598, 192340, 222663, 196923,
    167342, 190070, 160407, 96442, 182408, 20089, 87829, 3116, 147663, 115550, 164795, 47026,
    43674, 10179, 164619, 170598, 3446, 82403, 20299, 11382, 66241, 101845, 20345, 40152, 181049,
    251393, 134976, 4250, 152327, 4319, 237217, 165294, 36313, 47725, 13762, 156822, 5203, 215193,
    101288, 194537, 201423, 5317, 171567, 237263, 234253, 258363, 228572, 174802, 243195, 144363,
    97729, 200833, 189442, 254097, 87069, 133222, 140079, 223347, 156216, 259894, 248235, 16441,
    197436, 89326, 248057]
private theorem eq26 : m15 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [27921, 22380, 118218, 113, 33556, 50276, 63831, 76882, 42333, 28386, 38495, 28900, 44243,
    25153, 128744, 81403, 34175, 78732, 53788, 42486, 41109, 34534, 29616, 51074, 227400, 46418,
    172956, 29576, 22748, 25438, 81426, 89794, 175046, 141911, 121865, 73189, 61035, 173748,
    84867, 140488, 9972, 70823, 261660, 174750, 114030, 132099, 91239, 97816]
private theorem eq27 : m26 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [23961, 118218, 33529, 63831, 42333, 17230, 135853, 44166, 28386, 33556, 185, 28900, 17116,
    176242, 155324, 40425, 145450, 44243, 7139, 25153, 169965, 95990, 25438, 129280, 17526,
    201684, 34509, 227400, 53788, 29576, 129360, 184167, 78387, 80836, 137569, 219203, 105915,
    261660, 93879, 148507, 132099, 149712]
private theorem eq28 : m26 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [23961, 118218, 33529, 27921, 113, 50276, 173940, 135853, 28900, 28386, 33556, 185, 42333,
    17116, 28498, 176242, 40425, 34175, 44243, 169965, 95990, 81403, 953, 126868, 144, 7139,
    100170, 17526, 227400, 11837, 53788, 25095, 41109, 201684, 24267, 113188, 78387, 10852,
    141863, 134527, 219207, 9972, 255442, 261660, 249882, 157186, 132099, 230112, 228640, 149712]
private theorem eq29 : m26 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [27921, 22380, 113, 76882, 173940, 50276, 63831, 169965, 42333, 39824, 144, 28900, 65832, 17116,
    28498, 81403, 105, 38495, 293, 41109, 176242, 118237, 198733, 185, 7139, 18351, 114274, 17526,
    34175, 92296, 126868, 25095, 22748, 167323, 70743, 81426, 34534, 34041, 569, 51074, 24267,
    81165, 89794, 158500, 34716, 2874, 121865, 173748, 68850, 9972, 42486, 11413, 12098, 70823,
    261660, 190892, 243465, 157186, 75538, 132099]
private theorem eq30 : m26 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 167726, 50276, 6828, 27921, 25028, 63831, 22380, 57, 158437, 188280, 72638, 70577, 144,
    78281, 23995, 67988, 416, 38508, 7068, 137, 33972, 113, 464, 135896, 188721, 22415, 7097,
    59310, 211, 76882, 41109, 16919, 198, 158453, 65832, 140254, 17004, 39894, 39990, 172, 44971,
    128744, 31295, 742, 39824, 22748, 7695, 172766, 762, 399, 70332, 25392, 81407, 34175, 66655,
    119796, 113030, 126868, 119826, 7358, 569, 84438, 175037, 61277, 33757, 17984, 24267, 29509,
    247461, 31209, 18206, 41148, 167323, 70743, 7530, 155723, 81408, 705, 136751, 78736, 64263,
    1157, 72430, 29616, 184230, 51074, 7942, 95900, 164030, 34534, 18351, 1125, 168802, 114274,
    43494, 59677, 222614, 81165, 170242, 53538, 81775, 115714, 120845, 1791, 120787, 34589,
    164206, 1279, 60327, 89794, 45652, 2085, 141911, 65422, 150502, 42598, 125141, 173748, 24423,
    92296, 160407, 80926, 9369, 52622, 89895, 9972, 79730, 10004, 3116, 35791, 35818, 42486,
    34858, 35498, 164619, 109313, 44043, 3892, 43721, 145685, 24715, 53062, 2556, 29181, 28078,
    134426, 38587, 66027, 121716, 84654, 71150, 46414, 2831, 43546, 2214, 196923, 248392, 168039,
    34778, 167342, 45489, 38675, 190070, 35014, 87768, 8624, 68850, 115497, 155503, 20059, 52647,
    87831, 102412, 3097, 66882, 3217, 2368, 11232, 109124, 42265, 81909, 24699, 53869, 136933,
    162990, 170598, 20299, 11413, 101845, 28147, 20345, 40152, 194773, 41514, 12098, 261660,
    36015, 4319, 242024, 242049, 36300, 55435, 47725, 243465, 174750, 13792, 186067, 265096,
    186119, 101335, 235613, 197148, 234243, 235623, 174802, 252189, 188509, 128292, 97189, 265902,
    189442, 238371, 251483, 175502, 256090, 235230, 31637, 174970, 91239, 41872, 248235, 248057]
private theorem eq31 : m15 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [39781, 22227, 23974, 22575, 44256, 146651, 31199, 38602, 34224, 50665, 45226, 89722, 30935,
    1257, 34058, 100754, 34506, 102143, 7933, 6927, 68081, 7221, 17351, 201685, 136331, 10863,
    156751, 1622, 2874, 45855, 32228, 150377, 73917, 53788, 85058, 25438, 50782, 27994, 18080,
    18096, 9046, 151969, 150018, 160386, 157434, 99400, 24655, 42664, 19874, 212407, 80046, 66902,
    73623, 202024, 30080, 196882, 85032, 35080, 61863, 248148, 226520, 156822, 215193, 261340,
    41637, 213814, 112758, 37534, 182822, 206236, 145186]
private theorem eq32 : m31 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [169380, 33544, 64990, 44256, 250, 180170, 221320, 28887, 31199, 183709, 70, 454, 34224, 25739,
    7933, 167820, 96204, 7195, 124885, 69083, 17158, 1084, 112379, 45163, 81150, 102143, 193044,
    45781, 73189, 45855, 196882, 35080, 64050, 86079, 45226, 59828, 40922, 28953, 1815, 1440,
    1969, 1622, 1689, 53518, 222663, 61035, 109098, 212333, 20089, 33811, 115550, 53022, 195581,
    181049, 82730, 134976, 248148, 152327, 237217, 13762, 156822, 241594, 215193, 201423, 261861,
    243195, 87069, 140079, 16345, 145186]
private theorem eq33 : m31 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [169380, 33544, 23974, 28900, 176242, 22575, 44256, 250, 169965, 221320, 105, 293, 50440, 70,
    28498, 77940, 63810, 454, 34058, 34224, 227390, 231712, 96204, 7195, 31199, 42333, 167820,
    17158, 2675, 34041, 17351, 102143, 147527, 158500, 192340, 150377, 107320, 3446, 64050, 1084,
    86079, 112377, 45163, 59828, 40922, 124885, 51234, 193044, 1815, 2874, 1689, 222663, 212333,
    183155, 33811, 80046, 35451, 74248, 42758, 181049, 248148, 36313, 215193, 201423, 258363,
    75538, 243195, 112758, 87069, 140079, 220174, 16441]
private theorem eq34 : m31 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [39781, 23974, 30886, 28900, 293, 25175, 40430, 250, 28498, 70, 77940, 17158, 38602, 59326,
    50896, 34319, 7933, 34058, 146669, 22575, 38716, 2675, 86079, 1257, 7221, 44526, 17351,
    100754, 51234, 102143, 158500, 156751, 2874, 20089, 150377, 25520, 25438, 30935, 50782,
    134198, 34506, 136331, 9046, 1440, 151969, 34716, 107278, 1689, 35317, 34998, 24655, 32228,
    212407, 3130, 80046, 73623, 35451, 74248, 202024, 30080, 3446, 92901, 31039, 35080, 256012,
    248148, 36196, 36313, 146593, 226520, 152974, 47931, 201423, 157120, 227254, 37084, 244402,
    41637, 112758, 37534, 220174, 226145, 38042, 145186]
private theorem eq35 : m31 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [30847, 22227, 39807, 39781, 22380, 63831, 39824, 23995, 16977, 64963, 39894, 43396, 188721,
    59182, 416, 67970, 277, 313, 17199, 17085, 40238, 28558, 38508, 140254, 81324, 78665, 22748,
    7097, 22801, 135896, 399, 40980, 120513, 201685, 119664, 81353, 61277, 25392, 1209, 164206,
    126849, 40910, 39884, 7863, 137738, 100731, 22971, 34194, 7516, 71037, 25385, 164065, 162749,
    151799, 25438, 24321, 27994, 81385, 68056, 34534, 34589, 1257, 7221, 41357, 128744, 193447,
    149233, 7933, 8379, 7836, 24348, 101620, 1791, 114274, 81407, 128788, 155791, 200849, 821,
    86466, 81481, 81449, 41077, 38602, 60327, 72430, 29616, 81408, 705, 723, 18096, 113030,
    248508, 167323, 41235, 81498, 22984, 45182, 64263, 34506, 51074, 173748, 81541, 77099, 35014,
    92296, 32228, 45580, 81702, 51492, 108913, 150502, 42598, 41261, 19717, 34988, 147722, 84840,
    160370, 45489, 81615, 134674, 40649, 40055, 34823, 86445, 23088, 51907, 248251, 9027, 41200,
    102322, 81573, 201150, 38980, 140425, 47281, 129588, 61019, 192374, 73816, 168983, 40042,
    163720, 34998, 30988, 81529, 31579, 9308, 68850, 18957, 40017, 64349, 81743, 60932, 195380,
    2268, 38819, 142113, 108039, 38844, 81775, 117815, 81817, 9972, 102754, 32273, 35791, 147671,
    47006, 53825, 81943, 120087, 20326, 35080, 11413, 90058, 142190, 85058, 82025, 39159, 229026,
    43759, 100308, 41551, 88204, 121025, 18714, 74039, 65549, 173214, 4019, 90167, 2584, 35680,
    170654, 20463, 129793, 91438, 79646, 115499, 61591, 190301, 82160, 82176, 82217, 164727,
    20102, 77324, 92616, 81827, 82261, 212407, 224433, 241806, 3162, 107963, 80046, 179250, 46936,
    81859, 82342, 142386, 81900, 53788, 81909, 81955, 41498, 72535, 162990, 92839, 86765, 3892,
    3420, 39097, 20314, 85032, 61863, 39109, 66584, 10370, 91009, 82421, 82037, 82435, 26877,
    163777, 82051, 140518, 82451, 53218, 31096, 183585, 82524, 121671, 23596, 82101, 39232,
    213070, 35724, 99565, 77973, 192557, 82229, 175615, 86552, 228019, 86692, 35764, 150377,
    146951, 42265, 30124, 92468, 90029, 82403, 195581, 10398, 41514, 114221, 18831, 228145, 85752,
    82499, 82528, 40170, 82083, 19539, 126932, 4128, 82652, 82656, 82684, 115883, 248594, 198940,
    64610, 20543, 79124, 214875, 82789, 78144, 82838, 67166, 82870, 82885, 171007, 82922, 155988,
    4644, 115064, 83034, 83046, 181253, 90814, 83135, 83141, 20677, 135167, 83169, 222760, 248844,
    62441, 83402, 83417, 217726, 136021, 150637, 83459, 210276, 251933, 23685, 69880, 237688,
    83584, 150669, 149562, 261340, 94257, 119641, 243240, 252113, 239053, 219800, 262410, 104420,
    216646, 249611, 230844, 118154, 41637, 183955, 234569, 148592, 37420, 150792, 256675, 128292,
    247411, 232594, 264285, 252755, 215812, 104707, 171954, 166314, 21572, 100067, 172014, 250163,
    236282, 240204, 206664, 186565, 120289, 6397, 197716, 128340, 230207, 212770, 139629, 233684,
    23818, 211996, 166429, 238510, 126467, 181888, 175727, 186738, 6580, 216719, 244430, 256517,
    154991, 238615, 243087, 211117, 256542, 106412, 249238, 72343, 154200, 148787, 205181, 15681,
    235398, 83644, 33293, 83651, 161773, 15792, 15822, 181949, 33933, 261768, 161798, 176159,
    168286, 83734, 15903, 233025, 83797, 178088, 202763, 83840, 39567, 252225, 83887, 111905,
    124363, 83900, 232991, 23882, 158296, 67861, 58368, 208580, 178171, 168326, 89253, 252241,
    40376, 263163, 41872, 87256, 83990, 145186, 218907, 16562]
private theorem eq36c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [230337, 84028, 140174, 84044, 84059, 230360, 84064, 158377, 84122, 180155, 231051, 89626,
    126742, 84268, 198541, 226273, 112312, 84293, 84314, 134008, 136535]
private theorem eq36c450 : m36c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [167726, 6828, 77896, 97474, 70, 31413, 17309, 76882, 150454, 31260, 6891, 113, 33957, 126883,
    40247, 149846, 25106, 59326, 30886, 31216, 64981, 173940, 59415, 146651, 41040, 78329, 76898,
    84410, 24088, 6927, 50454, 70639, 193213, 24099, 22851, 569, 38551, 27943, 41008, 120567,
    34546, 91416, 16928, 29361, 99325, 120605, 59724, 60157, 44760, 29589, 668, 137727, 40436,
    59881, 8198, 84438, 31836, 248494, 40970, 38716, 43449, 30933, 84595, 1358, 45271, 184269,
    69037, 244914, 66061, 24563, 98756, 29996, 1006, 22942, 168802, 24534, 60028, 18009, 51352,
    97975, 198280, 175867, 78713, 8953, 19874, 18031, 40528, 118273, 38591, 65852, 42089, 207080,
    193081, 100187, 80864, 69595, 101938, 38560, 41148, 96125, 84805, 77920, 168435, 34697, 71166,
    84687, 24423, 200184, 9863, 198238, 29250, 47438, 102412, 65500, 82288, 84960, 79827, 134744,
    150947, 29857, 43704, 180135, 90042, 42758, 10401, 84762, 90149, 95900, 40460, 24118, 7772,
    86077, 29521, 84620, 178343, 9046, 85841, 81748, 184850, 1866, 214782, 79580, 24412, 136111,
    179722, 120418, 84697, 84867, 40070, 225627, 25690, 79984, 88074, 77278, 112488, 61104,
    218621, 185298, 11091, 35757, 84732, 66902, 73623, 211295, 115714, 147945, 11910, 90015, 3366,
    145677, 146851, 74307, 74324, 68185, 85014, 84745, 10350, 155221, 226610, 35148, 24479, 9578,
    107381, 85152, 12328, 74554, 85231, 243307, 77572, 35986, 69729, 85290, 231915, 240430, 85321,
    75466, 245373, 250438, 149609, 256427, 56822, 244402, 118136, 261861, 150774, 197659, 80581,
    173830, 75755, 161584, 254050, 37593, 70058, 225492, 211972, 153919, 37706, 75973, 29114,
    202731, 133074, 196527, 89023, 180456, 182822, 124178, 128481, 85487, 182087, 89199, 38100,
    31676, 260347, 251835, 241382]
private theorem eq37 : m36 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [63801, 16843, 27921, 24020, 64931, 22794, 25010, 6960, 63740, 115025, 187325, 41109, 94, 78304,
    59227, 22510, 70641, 16956, 25222, 29143, 78732, 44938, 42026, 17564, 128769, 134311, 63813,
    59991, 70332, 44960, 45051, 129371, 29909, 114917, 9194, 18319, 30969, 78624, 59505, 42431,
    18150, 38943, 34661, 51729, 168038, 145655, 78051, 35352, 96637, 217108, 145512, 29886, 35858,
    91458, 10653, 87475, 252468, 258623, 57980, 203330, 58395, 239592, 83972]
private theorem eq38 : m37 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [63799, 16843, 22392, 22794, 6960, 63740, 40507, 187325, 78304, 200628, 59227, 86178, 24065,
    59583, 100770, 188679, 22510, 29143, 22722, 59469, 44938, 34331, 42431, 59991, 70332, 115137,
    34661, 134311, 73353, 216898, 145512, 31247, 18319, 78624, 51123, 69157, 115367, 64393,
    155823, 125270, 51729, 150559, 73214, 180956, 198802, 38675, 173048, 78051, 197604, 35352,
    96637, 85861, 97601, 217108, 71603, 107520, 132379, 192948, 210522, 258623, 234432, 91212,
    57980, 67815, 214574, 58395]
private theorem eq39 : m37 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [30871, 23974, 22794, 33972, 16826, 24005, 22575, 41109, 91515, 43475, 70743, 34331, 72638,
    59310, 464, 29143, 25700, 29909, 24069, 119192, 59583, 155723, 64311, 25624, 100770, 188679,
    59469, 86178, 42431, 134103, 128769, 9194, 38675, 216898, 72761, 1049, 31295, 2275, 219157,
    145655, 79969, 29829, 138417, 11008, 35352, 85861, 106072, 35868, 250281, 201620, 228528,
    107520, 132379, 189442, 178075, 203330, 67815, 254802]
private theorem eq40 : m37 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [30873, 16843, 63801, 27921, 64931, 22794, 25010, 16826, 24020, 22575, 24005, 91515, 41109, 94,
    70641, 72638, 78304, 44308, 22510, 25700, 34331, 24069, 31471, 29909, 18150, 100770, 59469,
    45051, 134187, 42020, 9194, 38675, 149860, 216898, 59310, 31247, 95976, 59991, 44951, 70328,
    193569, 134103, 25971, 207394, 145655, 176862, 78051, 89895, 11008, 10005, 35352, 96637,
    66931, 106072, 35858, 109992, 101783, 107520, 135647, 57980, 203330, 239592, 83972]
private theorem eq41 : m37 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [6828, 30871, 24005, 22392, 77896, 167111, 77909, 6891, 24088, 76882, 126883, 59310, 6927,
    68369, 126868, 17412, 41109, 150454, 59245, 59469, 189646, 146651, 149846, 29143, 16919,
    180705, 24099, 86138, 200628, 31216, 43475, 50665, 44630, 69037, 218957, 234071, 16928, 24065,
    102189, 50782, 31447, 87620, 175867, 1006, 59583, 184269, 17858, 76931, 30933, 24502, 31836,
    100963, 70639, 18031, 22942, 70332, 34331, 31295, 353, 86182, 84805, 22755, 18080, 42091,
    81165, 38675, 19874, 72652, 43449, 96125, 86485, 34697, 79580, 100770, 19694, 84697, 8953,
    73656, 84762, 23605, 74139, 155436, 3643, 119192, 72761, 68081, 38591, 189101, 86277, 65200,
    89794, 86406, 71166, 219157, 80864, 86425, 198802, 200184, 19987, 65456, 86682, 46837, 84949,
    3116, 46925, 66902, 69595, 97601, 42758, 226610, 90149, 211305, 2571, 79477, 18842, 88042,
    213011, 1858, 214782, 38666, 155823, 3019, 180956, 84867, 18638, 86454, 86538, 87788, 80009,
    77278, 193236, 102412, 157444, 46882, 138187, 65500, 82288, 134744, 202024, 2368, 81250,
    115714, 216898, 34858, 90015, 85861, 3366, 127673, 74307, 2482, 90042, 240245, 23563, 68192,
    80812, 67098, 195588, 236359, 74554, 251133, 243307, 136679, 82808, 91075, 77572, 36015,
    213535, 128059, 88681, 248530, 165565, 86915, 85348, 245373, 239987, 14693, 256427, 111325,
    107520, 226012, 166213, 80581, 229000, 15143, 132478, 75755, 229065, 256433, 111565, 253520,
    199676, 128367, 75973, 106518, 196377, 218030, 106311, 117458, 247201, 189442, 63451, 133065,
    252402, 87103, 168270, 182822, 247574, 178075, 38100, 241382, 210666, 124627, 87327, 27908,
    89645, 22162, 192190]
private theorem eq42 : m36 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [167726, 63799, 120493, 78329, 30886, 59227, 31247, 40247, 87395, 31260, 78318, 38551, 63740,
    187325, 173940, 113, 27943, 120605, 34546, 22586, 569, 29361, 50454, 1358, 42431, 84438,
    33957, 87417, 73020, 24563, 115137, 115367, 51729, 175593, 31413, 22722, 68402, 41148, 84595,
    77131, 41008, 60028, 40970, 193607, 136111, 73353, 197604, 90112, 101938, 44938, 65852, 29521,
    43494, 78886, 69157, 78828, 193081, 96267, 125270, 24412, 179714, 134311, 61526, 8941, 240289,
    52561, 88074, 84890, 46169, 218621, 35757, 84732, 87884, 73890, 211295, 180135, 85014, 200132,
    87466, 248760, 231915, 75609, 177838, 208258, 248938, 252519, 87561, 133326, 208593, 230333,
    89400]
private theorem eq43 : m42 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [23974, 16826, 44122, 120493, 25051, 63740, 95, 30886, 59227, 40516, 44256, 87395, 126798, 321,
    7068, 464, 120324, 7080, 22586, 32064, 50552, 120803, 89702, 187731, 150487, 34255, 169397,
    89722, 22722, 44938, 68402, 78886, 42431, 115137, 72986, 89875, 121324, 19225, 50454, 1049,
    87417, 43494, 44597, 80825, 243705, 125270, 73353, 73214, 155419, 9268, 246335, 96782, 248990,
    90112, 39961, 35665, 46326, 130142, 43876, 38716, 65852, 61371, 117778, 96267, 19711, 61526,
    87772, 25690, 88074, 230401, 89964, 84732, 52718, 23522, 69354, 229286, 224388, 82483, 74096,
    145716, 118347, 32742, 87488, 190414, 237092, 221536, 165371, 231915, 91164, 90400, 85325,
    13370, 222465, 250438, 174802, 41659, 70023, 235105, 132455, 208258, 41757, 123941, 123982,
    182795, 80618, 133144, 136709, 89023, 83824, 258839, 265542, 196771, 259139]
private theorem eq44 : m42 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [167726, 50276, 27921, 23974, 16826, 22575, 33972, 57, 95, 113, 72638, 31209, 40516, 25051,
    179855, 7068, 464, 569, 44256, 22586, 18206, 198733, 34255, 126798, 7080, 155723, 65089,
    137783, 17295, 29361, 70743, 32064, 50552, 34569, 78886, 124917, 136331, 225659, 23154, 41148,
    24563, 80825, 89722, 243705, 96782, 248990, 93028, 120787, 222610, 84438, 9046, 200882, 19711,
    179496, 53538, 125321, 240289, 20007, 89964, 84732, 89930, 175957, 35657, 214505, 185634,
    248817, 250438, 174802, 31120, 83824]
private theorem eq45 : m42 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [167726, 50276, 27921, 23974, 16826, 22575, 33972, 31260, 113, 72638, 31209, 120605, 27943,
    38551, 33957, 7068, 464, 173940, 569, 29361, 22851, 34255, 31413, 40247, 70743, 24534, 155723,
    77920, 60157, 9194, 1049, 41008, 137727, 64311, 59326, 50454, 41148, 34569, 18009, 24563,
    42431, 84438, 193081, 24431, 225659, 138417, 93028, 38716, 101938, 118273, 65315, 84595,
    50552, 40970, 9046, 24412, 125321, 8941, 40070, 9863, 25690, 29829, 10004, 107060, 35352,
    11091, 35757, 84732, 175957, 185634, 201620, 231915, 185794, 204290, 152694, 62852, 228528,
    173830, 224987]
private theorem eq46 : m42 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [167726, 30871, 6828, 167111, 24005, 50276, 27921, 16826, 23974, 57, 22575, 33972, 33957, 72638,
    126868, 113, 31413, 76882, 29361, 17412, 31209, 41109, 59310, 40430, 59326, 59245, 91515,
    17295, 59469, 134198, 24099, 39990, 31216, 464, 569, 198733, 16919, 18206, 70743, 155723,
    31295, 7068, 34260, 99325, 34255, 353, 102189, 137783, 24069, 119192, 43449, 906, 1279,
    208775, 70639, 38716, 38591, 1049, 34331, 147564, 24563, 41172, 84438, 136331, 19874, 168802,
    34569, 125161, 184230, 51234, 222614, 9046, 9194, 53538, 125321, 87768, 225659, 138447, 72761,
    70332, 78623, 167245, 115293, 34697, 150018, 149299, 45997, 23377, 9863, 9423, 86682, 138417,
    10004, 102412, 3116, 35451, 84985, 164619, 127625, 92901, 2556, 185394, 87440, 10482, 93028,
    95900, 30933, 24500, 41148, 50552, 22755, 121716, 71166, 19711, 32126, 38992, 219157, 23356,
    127579, 34778, 24431, 38675, 225627, 87780, 65456, 29829, 77278, 84890, 9984, 46882, 3130,
    84732, 47463, 66902, 89930, 2368, 115714, 216898, 43674, 42486, 34858, 100498, 43721, 35868,
    88168, 24744, 175957, 35657, 243307, 242024, 213535, 201620, 36313, 208900, 55435, 185794,
    248817, 126130, 234243, 252708, 62852, 14693, 193423, 244402, 224905, 174802, 107520, 229000,
    173830, 37534, 111565, 37690, 189442, 148837, 220166, 149759, 251483, 30719, 83824, 33459,
    174970, 89277, 206236, 133730, 220746, 133754, 255829, 200078]
private theorem eq47 : m36 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [77896, 70, 31260, 150454, 27943, 149846, 29909, 22855, 38551, 126883, 29143, 50665, 69037,
    146651, 173940, 24534, 160386, 86138, 189646, 18031, 18009, 137727, 18080, 193081, 40247,
    72652, 41008, 77920, 24254, 146812, 40970, 175867, 8730, 6927, 101938, 68081, 22942, 60157,
    214782, 8953, 40070, 25690, 78049, 35757, 134744, 11910, 69595, 85861, 43704, 24435, 155221,
    226610, 24780, 77572, 88681, 204290, 245373, 239987, 117185, 182822, 178075]
private theorem eq48 : m47 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [77909, 25051, 211, 44256, 149846, 40281, 150454, 69037, 150979, 126798, 6927, 80688, 134164,
    175037, 146651, 7080, 127408, 50665, 179855, 136751, 247461, 160386, 126883, 86138, 17330,
    23154, 18080, 41368, 189646, 72652, 32064, 44971, 43494, 124917, 80825, 117778, 243705, 3097,
    203501, 125065, 7556, 59677, 146812, 179496, 45935, 80864, 240289, 80926, 89964, 3173, 11232,
    53869, 109313, 85861, 136933, 70425, 182956, 91075, 77572, 242049, 88681, 204290, 253520,
    199676, 182822]
private theorem eq49 : m47 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32, 16864, 23961, 70, 105, 25051, 198, 211, 25028, 77909, 77940, 175037, 126883, 17158, 22851,
    179855, 247461, 189646, 28108, 65364, 126798, 25175, 8730, 3097, 203501, 250, 80688, 120845,
    32064, 113179, 125065, 7556, 59677, 117672, 152010, 107062, 89964, 98797, 3173, 66882, 11232,
    53869, 109313, 109332, 136933, 251092, 242049, 36196, 33395]
private theorem eq50 : m47 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16864, 23961, 70, 31260, 105, 31247, 7157, 454, 149846, 69037, 28498, 38551, 29909, 17158,
    173940, 77940, 22855, 179144, 65364, 6927, 7013, 40247, 137727, 28108, 24254, 29549, 146813,
    60157, 175867, 160386, 3097, 101938, 120787, 24534, 18009, 120664, 18150, 8730, 40070, 212488,
    246354, 11918, 53869, 109313, 109332, 69595, 24780, 254293, 207658, 36326, 36374, 204290,
    117185, 111361, 218478, 88978, 259468, 209287]
private theorem eq51 : m47 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [167726, 30873, 6828, 24005, 25010, 50276, 27921, 77896, 16826, 23974, 22575, 33972, 70, 31260,
    33957, 72638, 149846, 113, 31247, 150454, 31413, 76882, 31216, 126868, 28498, 27943, 91515,
    59326, 120605, 569, 99325, 59310, 40247, 50454, 6927, 454, 29909, 137727, 24069, 59469, 64981,
    59245, 70743, 155723, 69037, 173940, 38551, 29589, 24092, 146651, 41109, 60157, 91416, 102078,
    38716, 101938, 1049, 41008, 22855, 34331, 64311, 146812, 84438, 184723, 8104, 128769, 18031,
    18150, 29509, 89713, 193081, 100770, 9192, 188679, 19874, 353, 30933, 38591, 70328, 86077,
    34569, 24534, 18009, 24563, 9046, 24431, 38675, 138417, 10004, 35757, 216898, 11910, 69595,
    40460, 41148, 28108, 40970, 8730, 80859, 24412, 219157, 45997, 87768, 40070, 9863, 225627,
    25690, 79969, 201163, 65456, 77278, 112488, 35352, 84949, 80972, 212488, 3130, 84732, 66902,
    246354, 2368, 73917, 100498, 164619, 68185, 43704, 92901, 31039, 35868, 226610, 185394,
    107381, 85152, 74554, 243307, 250281, 201620, 185794, 204290, 13175, 150648, 147162, 245373,
    14693, 244402, 149621, 5788, 15069, 224987, 235640, 202731, 135647, 149759, 37900, 203330,
    218194, 238647, 89277, 149100, 38224]
private theorem eq52 : m36 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22275, 16843, 6891, 24020, 97474, 68983, 59415, 64931, 17413, 44308, 78329, 134187, 95976,
    31836, 60028, 7557, 59724, 145655, 41477, 41040, 70639, 41225, 40528, 107679, 95896, 118273,
    22942, 44951, 45051, 244914, 97975, 69213, 214782, 207402, 155802, 149860, 11309, 68659,
    39126, 155221, 109992, 124178, 148949, 85487, 89199, 239592]
private theorem eq53 : m52 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [167111, 6891, 24020, 97474, 16919, 464, 78329, 137783, 44308, 187735, 24099, 119192, 97975,
    208775, 17295, 40528, 244914, 175867, 155802, 41040, 70639, 72761, 118273, 84595, 134103,
    248494, 184635, 214782, 71166, 136111, 125321, 84697, 8953, 29250, 102412, 39126, 155221,
    88681, 228528, 189442, 182822]
private theorem eq54 : m52 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16864, 167111, 16919, 7157, 40848, 17413, 464, 198733, 18067, 134198, 187735, 18198, 134187,
    7013, 17295, 40528, 29549, 137783, 175867, 45595, 3116, 10482, 70639, 41225, 119192, 72761,
    102189, 184230, 134103, 24254, 150992, 167245, 41172, 115293, 160386, 127579, 86520, 125321,
    149860, 225659, 9423, 20089, 92667, 89930, 41477, 90955, 39126, 207658, 36374, 189442, 88978,
    187074, 209287]
private theorem eq55 : m52 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16864, 167111, 22275, 24020, 97474, 40848, 7157, 68983, 17413, 78329, 198733, 64931, 134187,
    44308, 187735, 134198, 17295, 18198, 95976, 40528, 38560, 7557, 45595, 7013, 41040, 41225,
    119192, 72761, 118273, 22927, 22942, 244914, 214782, 160386, 38943, 212305, 24655, 149860,
    151875, 145655, 20089, 41477, 39126, 23132, 109992, 88681, 187074]
private theorem eq56 : m52 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-4,3) (1,0,1) R11.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-4,1) (1,0,1) R11.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-8,3) (1,0,1) R11.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-8,1) (1,0,1) R11.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-8,1) (1,0,1) R11.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-8,3) (1,0,1) R11.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-8,7) (1,0,1) R11.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-8,5) (1,0,1) R11.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-8,5) (1,0,1) R11.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-8,7) (1,0,1) R11.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-2,-1) (1,0,1) R11.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-8,-1) (1,0,1) R11.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-8,-3) (1,0,1) R11.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-8,-3) (1,0,1) R11.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-8,-1) (1,0,1) R11.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-4,-1) (1,0,1) R11.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-8,-5) (1,0,1) R11.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-8,-7) (1,0,1) R11.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-8,-7) (1,0,1) R11.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-8,-5) (1,0,1) R11.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-4,-3) (1,0,1) R11.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-8,-5) (1,0,1) R11.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-8,-7) (1,0,1) R11.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-8,-7) (1,0,1) R11.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-8,-5) (1,0,1) R11.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-4,-3) (1,0,1) R11.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-8,-1) (1,0,1) R11.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-8,-3) (1,0,1) R11.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-8,-3) (1,0,1) R11.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-8,-1) (1,0,1) R11.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-4,-1) (1,0,1) R11.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-8,7) (1,0,1) R11.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-8,5) (1,0,1) R11.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-8,5) (1,0,1) R11.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-8,7) (1,0,1) R11.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-4,3) (1,0,1) R11.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-8,3) (1,0,1) R11.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-8,1) (1,0,1) R11.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-8,1) (1,0,1) R11.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-8,3) (1,0,1) R11.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-4,1) (1,0,1) R11.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-8,3) (1,0,1) R11.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-8,1) (1,0,1) R11.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-8,1) (1,0,1) R11.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-8,3) (1,0,1) R11.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-4,1) (1,0,1) R11.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-8,7) (1,0,1) R11.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-8,5) (1,0,1) R11.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-8,5) (1,0,1) R11.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-8,7) (1,0,1) R11.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-4,3) (1,0,1) R11.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,3,3) (0,-1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 23 dirs17 dirs23 (5,3,3) (0,-1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo2.R11.NegY
