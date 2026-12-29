/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R05Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R05.PosZ
/-- Packed bitset 0 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask0 : Nat := sunMask% [
  "fffffff22a23f22e23f22a2ffa2aa3f22f23fffffff22a23ff2f23fa2aaff2fa23fafaabf32aa3ffffffff",
  "aa2ff26af3f22a2ff22a23f77ff7e66e66f77ff7e66e66f66ee6fe6e66ffffffe66e66ff7ff7fe6efff77f",
  "7ff66e66f66ee6ffffffefee6fe66e66f66e6fe66e667ffff7222af2a22e32ffffff322abaaaaaffffffff",
  "232af2a62ef26e6e7f226a32ff2e36222ab2ffffff2faa3f6ffe76222a3fababbb777fff222f36a22e36f3",
  "3b3f322ab6222ab6ffffff223a7662aa362a2f3f222a36f22a3f2faab6g12/262b36222e3f322a767f7ff7",
  "6f6e66ef6e6f6ffe667f7ff76f6f66ffffff6fee666ffe66ff6f6fefefeeffffff7f7ff7ffffff6fee6fef",
  "eeef6f6e6f7f6ef6f77ffff22aafa22eaf6faeaf322aaf766eefffffff222aaf222aaf3a2baf222aaff22f",
  "af22feafffffff2fafaf22aaef22ffff222faf777ff7af2a26aaaeaa62aa32322aa2222a22ffffff222a2a",
  "22aa227b3b3faaaaaaf22b22a2aaa2ffffff2faa2f223aa222fa3faaaaae777ff7222fffffffff6a2ff233",
  "7ff3337ff3ffffff226ff6222ff26a2fff232ff2ffffff223ff2ffffffffafff222ff2aaafff222ff2777f",
  "ff666ef6f66e6666ee6677fee67f7f77g18/6ffeef666e66f66e66eeeeeeffffff6ffeffffffff666f6f66",
  "6f6ff77ff7f22efafabeaaf2fe22f26ea2ff3e22fffffffa2e22f22e32fa2efff62f23f2ee22f22ea2ffff",
  "ffffae2ff22f22fffe3ff22e23ffffff222b22f23f3266ff66baabaa3a2f22ffffff222b22666f666a2b2f",
  "222b23f22b223f3fb3ffffffafebaf223b22222bag13/232e32e6ee76622e227f2ea2e66ef6ffffff222ef",
  "2333f33fffffff22e32f22e6f226eb3ffffff2ffe2f6a2e22f22e6f222e22g108/7f7ff7632ba2e22fe26a",
  "2ab272fba2622aa2ffffff62baa6626aa26a2aff7a2abff22ea2f22ae2ffffff6faeaf672aa2622abf666e",
  "f6777ff726fef2a63e72672a623e2ae2262a62ffffff262e62f72af6efaaef2f2a62f62a6f267fe2ffffff",
  "6faa6f262a62262a6f662a62ffffff262e22ffffff622aef7f2aa22f2f22ffffff222a22aaaaaa2aaa2fff",
  "fffff22a22222ea3ffffff2faa2f22fa32622a2f232a227f7ff72a2a23ae2e637a2f23ffffffaa2b23ffff",
  "ff2f2aa72a6a236a2a6faaafabfaab232a6aa3ffffff6fff6f2b2a232a3a2f2a2b2b7f7ff72f2a22ff6e66",
  "6f6f66bfafaeafaaafffffff2f2af22f2a2a6f2a6f2f2a22ff2b223f3bb3ffffff2faf6f3f3fff3f3b3faf",
  "aaaf7f7ff7ffffffaa7e226a7e263a6ea22aeebaffffff2bff232aee662a6eff2ffef2fa6e662a6ea2ffff",
  "ff2fef2f2a6e223b7f7fae6e22g218/7ff7f22a22f2ae22ffeeeef66eeff22a22fffffff63f63f22a22fff",
  "fffff2a23f22b22f22fa2fffffffffa3ffffffff2faaff66ef677fff72ffa22fbffbb66fe6632faa2bafaa",
  "effffff22fafa22fa2fffffff22fa22f6fa2233faafffffff2ffa2f66fe7622fa2f22ff22777fff722b23e",
  "62e3b622a23723af362ab23ffffff632e23ffffff7a2a6f667e67ffffff622ea3ffffffffaf2f662f63622",
  "a2f7f3bf3"]

/-- Packed bitset 1 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask1 : Nat := sunMask% [
  "fffffff22a23f22e23f22a2ff22aa3f22f23fffffff22a23ff2f23fa2a2ff2fa23fafaabf32aa3ffffffff",
  "aa2ff26af3f22a2ff22a23f77ff7e66e66f77f77e66e66f66ee6f66e66ffffffe66e66ff7f77fe6efff77f",
  "7ff66e66f66ee6ffffffefee6fe66e66f66e6fe66e66777ff7222af2a22e32ffffff322abaaaaaffffffff",
  "232af2262ef26e6e7f226a32ff2e36222ab2ffffff2faa3f6ffe76222a3fababbb777fff222f36a22e3673",
  "3b3f322ab6222a36ffffff223a76622a362a2f3f222a36f22a3f2f2ab6g12/262b36222e3f322a767f7ff7",
  "6f6e66ef6e6f6ffe667f7ff76f6f66ffffff6f6e666ffe66ff6f6fefefeeffffff7f7ff7ffffff6fee6fef",
  "eeef6f6e6f7f6ef6777ffff22aafa22eaf6f2eaf322aaf766eefffffff222aaf222aaf3a2baf222aaff22f",
  "af22feafffffff2fafaf222aef22ffff222faf777ff72f2a26aaaeaa622a32322aa2222a22ffffff222a2a",
  "222a227b3b3faaaaaaf22b22222aa2ffffff2faa2f223a2222fa3faaaaae777ff7222fffffffff622ff233",
  "7ff3337ff3ffffff226ff6222ff26a2fff232ff2ffffff223ff2ffffffffafff222ff2aaafff222ff2777f",
  "ff666ef6f66e66666e6677fee6777f77g18/6ffe6f666e66f66e66eeeeeeffffff6ffeffffffff666f6f66",
  "6f6ff77ff7f22efafabeaaf2fe22f26ea2ff3e22fffffff22e22f22e32fa2efff62f23f26e22f22ea2ffff",
  "ffffae2ff22f22fffe3ff22e23ffffff222b22f23f3266ff66baabaa322f22ffffff222b22666f666a2b2f",
  "222b23f22b223f3fb3ffffff2feb2f223b22222b2g13/232e32e66e76622e227f2ea2666ef6ffffff222ef",
  "2333f33fffffff22e32f22e6f226eb3ffffff2ffe2f622e22f22e6f222e22g108/7f7ff7632ba2e22fe262",
  "2ab272fba2622aa2ffffff623aa6626aa26a2aff722abff22ea2f22ae2ffffff6faeaf672aa2622abf666e",
  "f6777ff726fef2a63e72672a62362ae2262a62ffffff262e62f72a76efaaef2f2a62f62a6f267fe2ffffff",
  "6faa6f262a62262a6f662a62ffffff262e22ffffff622a6f7f2aa22f2f22ffffff222a22aaaaaa2a2a2fff",
  "fffff22a22222ea3ffffff2faa2f22fa32622a2f232a227f7ff72a2a23ae2e637a2f23ffffff2a2b23ffff",
  "ff2f2a272a6a236a2a6faaafabfa2b232a6aa3ffffff6fff6f2b2a232a3a2f2a2b2b7f7ff72f2a22ff6e66",
  "6f6f66bfafaeafaaafffffff2f2af22f2a2a6f2a6f2f2a22ff2b223f3bb3ffffff2faf6f3f3fff3f3b3faf",
  "aaaf7f7ff7ffffffaa7e226a7e263a6ea22a6e3affffff2bff232a6e662a6eff2ffef2fa6e662a6ea2ffff",
  "ff2fef2f2a6e223b7f7f2e6e22g217/77ff7f22a22f22e22ffeeeef66eeff22a22fffffff63f63f22a22ff",
  "ffffff2a23f22b22f22fa2fffffffffa3ffffffff2faaff66ef677fff72ffa22fbffbb66fe6632faa2bafa",
  "aeffffff22fafa22fa2fffffff22fa22f6fa2233faafffffff2ffa2f66fe7622fa2f22ff22777fff722b23",
  "e62e3b622a23723af3622b23ffffff632e23ffffff7a2a6f667e67ffffff622ea3ffffffffaf2f662f6362",
  "2a2f7f3bf3"]

/-- Packed bitset 2 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask2 : Nat := sunMask% [
  "g13/7g13/bfbg22/eg16/babffffabg13/7fbfbfefbaffeffabg108/7ffffff6eef7a72fbg31/e6fef6g14",
  "/aebeffeefeffffff3fbbbg13/abafbf7f7ffff7fffff7ffffff3bffff3g21/77ff7g14/bbfffbffbbg13/",
  "373b3fbbbfff333bf7g11/eg11/eg24/effffeg50/effeff7ffff7g12/aeffff3bg21/e6eg15/bg18/bg10",
  "/afffff2ffff7fffffffeef6afbeafffaafa3b3bfbg18/eeefeeg13/bebfaffafaag13/bbbbbfefeffaaaa",
  "aeg20/effabffffbg42/bffffeg12/bbfffbbg19/eef6ff6eeg51/eeffffeeeeffffff7g15/efffffffff7",
  "ffffffefeffbeeffffff6ff7ffbg21/e76g15/eeaffbefag14/7f7ffffeffff3ee3g11/eff7g12/bfbg18/",
  "6ffff6g33/bff7ffbfbfffbg226/7fffffeff6ffffefffabf2fffbfbg20/6fe6g14/afaaffabeeg10/bfff",
  "3bbbffbbbfff6ff6fffffff6ffffffbffffffag27/7g26/eg16/bfffffafff6baeffffffff6fff6g14/7g4",
  "0/babeeffafafffffffffbffff3ff3ffffffff3fbe67f7ffffeeeffef7effff3g27/7f6eg23/ag14/3f3bf",
  "fbeffff2e6bff7f7ffffffff7g12/bfbg21/7f7f7g15/bfbbbffbbbffffff3fbfffffbfffffbbbfbfbbbg1",
  "3/affeeffffeg26/6eef6g14/befefbfffafffffff3fffbf7fffffbbffffaeeeag228/effffaffffffeg46",
  "/aaffffeeg10/bg11/eg16/efeffffbg10/bfbg19/efeeg16/bfbg25/bfaag14/eeg11/bbfbfbbffbg44/a",
  "febg14/bffffbbbbfffffff"]

/-- Packed bitset 3 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask3 : Nat := sunMask% [
  "g70/efffffeg139/7ffffff7ffffe7eg54/efeg12/7g30/7g83/7g131/7g89/eg195/eg44/eeg52/efffff",
  "eeeeg22/eg76/efefffefeg21/eg348/eg51/efefffefeg207/efeeg36/7g14/eg92/7g83/7g363/eg53/e",
  "effffeeg22/eg106/eeg81/eg33/"]

/-- Packed bitset 4 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask4 : Nat := sunMask% [
  "g13/7g15/bg40/abffffabg13/7fffffeffag122/6eef7f72fbg32/7fff7g15/ebeg14/bfbg14/bbfff7f7",
  "ffff7g18/3g21/77ff7g19/bffbbg14/73b7fbbbg119/7ffff7g18/3bg22/7g35/bg10/bg10/7g15/bffff",
  "fff7g51/bbg13/bfbbbffffffbbfbg26/bg47/bffffeg12/bbffffbg19/eef6ff6eeg51/efffffeeeeg22/",
  "eg16/effffffeg35/77g15/eebfffefbg21/effffbg17/7g12/bg20/7g38/bg11/bg226/7fffffefffffff",
  "eg33/7g17/efeg21/7g11/7g17/bg34/7g26/eg16/bg10/bbfffffffff6fff6g14/7g41/abeeffafbfffff",
  "ffffbg16/bfbf77f7ffffeeeffef7eg32/7f7g24/ag14/3ffbffffffff7ffbg13/7g36/7f7f7g18/bfffbf",
  "bffffff7g35/bg55/efefbfffafffffff3fffbf7fffffbfffffbg232/effffag53/bfffffeeg10/bg11/eg",
  "16/efeg17/bg39/bfbg25/bfaag115/"]

/-- Packed bitset 5 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask5 : Nat := sunMask% [
  "g29/bg40/efffffbbg29/bg122/eg53/eefeg112/bg17/bg36/eg83/eg20/afffffbg59/bg252/eeg52/ef",
  "ffffeeeg22/eg101/7g108/bg244/eg53/efffffeg11/bfffffbfffffbg28/eg154/afefffafbfffffffff",
  "bg36/eg86/eg82/bg22/bg347/affffffeg46/efffffeeg10/bg11/eg23/bg83/eg33/bffbg44/afebg14/",
  "bg15/"]

/-- Packed bitset 6 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask6 : Nat := sunMask% [
  "g13/7g15/bg40/abffffbbg13/7fffbffffbfffffbg116/6fef7a7ag34/7fff7g14/aebeffeefeffffffbg",
  "18/bffbg22/bg50/bffbbg13/bffbffbbfffffffbg130/afffffbbg58/bg10/bg19/ef6effeaffffafefbf",
  "bg48/aeg13/bfbbffffffffbfbbg118/efefffeeg51/efffffeeeeg44/bffffffff7g47/bfffffbg57/bfb",
  "g57/bg252/eg53/efffffeg45/bffffffag27/7g43/bg21/6fff6g56/abeeffafafffffffffbg18/bg11/e",
  "g80/bfbbg11/bg28/bg41/bfbbfffbfbffffffffbg11/bfbfffffbg336/effffaffffffeg46/aaffffeeg1",
  "0/bg35/bg52/bg27/bffbg115/"]

/-- Packed bitset 7 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask7 : Nat := sunMask% [
  "fffffff6efe7ff6feff72b2ffffbfbg14/7f77g16/b3fffaabf73ea3fffffffffb3fff6efff7fb3fff3b37",
  "f77fffe6ff66ff7ff7ef6e66g18/e66e66g13/77f7fffeeeef67ee7g12/ef6f6eff7f7fff7f777fffffeee",
  "fffee6ef7ffffffbbfbg20/aefffaffffffb3ff33ffeefe363ef2ffffff3fbf3f6ffffef77f7fbbbfbffff",
  "fffeg12/bbbbffbbbg14/eefeffeaag10/bbfbfffffffbffbbg13/eeefffbbbfbfbbbbg111/77ffff6efef",
  "ee7fefefffbf333bg14/676fef23afffffffff333fbffbffbg13/3fbfbffeefef33ffff3f7fff77ffffeff",
  "f66fefeee62fa7233fbf3g12/66ffffa2ff63ffffffbbfffbfbfbafb2faag13/6effeeb3fb3fbbfbbfffff",
  "fffeefffffffffefbfffbg17/eeeffeg12/bbbfffffffffbabffeffffffffbfffeeeffebfbg15/66fff6fe",
  "6ee666ee66g44/efeffefeeeg18/777fff7fff7ffffffff7g11/3fff7f3g20/7ffbbffbg13/bfffbf3fff3",
  "ffffffffbfffffff7fffff7g13/77ff7fff7ff7ffffffbbfbg14/777f7777ff7fffffff337f37fbfbbg13/",
  "bffbbfffffff33fbbg230/7ffeffeffeffffffff7g17/6ffeffeffeg17/eff6ffeg17/eg14/77ffff6ffff",
  "ff7ffff7fb6fff3bg15/77f7ff7g12/7f7fffabefffffefffffffffbbfffe6f6ff73b7g14/6ffe6g14/7g1",
  "6/e6f66faafeeg13/bbfbffabfafffffffffbf3g15/3b77ff7fff6fef6fffffff7e2f6g19/6f6eefbeefef",
  "ffffffbfbfffffabeffefaeg11/7f6fee6fffffff7ffb7f7f7fff7fef67ffeeffff6f6fffbg15/6f6ff66f",
  "af6fffffff7f3ff3ffabea7fbbf3ffffffffbg11/bbbfffbbbg13/effeee6f7f263f7ff3g12/7fff772fef",
  "f6ffffff3ffff3ffefee3ffea2ffffff3fff3f6f6e6e3f7f7fbf7f37g226/effeffefffffeg20/7ff7ffab",
  "f6fffffffffbf3ffbffbff2ffag11/3g19/7fffff6ffff6g12/3ffff3g18/2aff6fffffff3bfff3ffffbb3",
  "bffbfffffff7fff7f7fff7f3bfbbf3bff37fffffffeffeffffefffbfbbffbfbg14/effeeg26/afeg12/bfe",
  "effeg13/"]

/-- Packed bitset 8 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask8 : Nat := sunMask% [
  "g14/6fefffag49/efffbfag20/7ffffffbfbfff7fffffffeeff7fffffeeg46/efeffffeeg15/7f7fff7f7g",
  "14/eefffffeg38/ag21/efbffffffffbfbg14/bbfbg21/bbffffbbg21/bbg21/bffbbg19/bbbg119/7ffff",
  "7g16/373bg20/2bag33/bfbfffffffff33ffff3fffff7fffffffff6ffffeeffffeff77g22/bffffbg22/bg",
  "13/7fffffbfff3fbffbbg73/bg23/bg22/6ff6eefffeeg46/effffffeeg21/7g58/bfffbg17/bfffffbg22",
  "/7g14/7ffffff7g10/bfbg20/77g37/bffffffff73fbg234/efffffeg35/eg17/eg44/6g13/bfffffbg21/",
  "7g26/eg38/6fff6g14/7g41/bfffffbfbfffffffffbg17/3bf7ff7g17/bg29/eg17/affffffeg14/7g11/7",
  "g15/77g14/bg21/7fbf7g15/bffbfffbfbffffffffbg33/efffefffffff7g43/efefbfffafffffffbfffbf",
  "7fffff3fff7g239/eg53/bfffffeg11/bg30/eg12/3ffffbg18/bbff6g18/bg18/7fff7f3bfbbg17/effff",
  "efffffbg86/"]

/-- Packed bitset 9 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask9 : Nat := sunMask% [
  "fffffff6g13/bfffffbg41/afffffeg17/efff7fffffffbfffffffffefffffffff7effefeg19/7fff7g23/",
  "efeg21/eg25/eg11/bfbg25/eg19/efefbg25/bg328/7g14/efeffffff3ffbfbg12/7fffffeffff3g36/6f",
  "fffebffbg131/efffffefeg51/eg157/7g25/7fff7g49/3g251/7g17/7g71/6g13/bg27/7g41/efffff7fb",
  "g15/6g41/bfffeg19/eg31/bf7g42/7g30/efeg14/6ffeffffffff7g47/7ffff7g21/bfbfffbfbg21/bg20",
  "/effffeefffff3ffffbg12/7g29/bffefbffffffbffffffffefe3g270/7fffffbg82/7ffffbg18/7bg21/b",
  "g18/7fffff7bfbfffffff7g19/bfbfffbfbg62/eeg16/"]

/-- Packed bitset 10 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask10 : Nat := sunMask% [
  "g14/6feg10/bfbg39/babg16/bfffefffffffbffffbbfff7ffffffff6ff7fffffeeg46/effffffeg16/eff",
  "eg19/eefffef6g33/eefffeg14/eefebffefaffffffbfbg15/bbffbg22/bbg25/eag22/bffbbg13/eeffff",
  "bbffbfbbfbg219/7fffffffff6fffeeffffa76f3fbf7g18/eag17/bfbffffffag13/eeffeefbffbffbfbbg",
  "120/6fffeeg51/effffffeeeg53/7g98/7g10/bfbg21/7ff7g34/bg252/effffffff7g23/eg20/efffffeg",
  "17/eg14/7fffff6g13/b7fffbbg21/7g26/eg21/bg16/6fff6g14/7g40/bbfbfffffafffffffffbg18/bf7",
  "g122/eeg10/bg41/affafffbfbffffffffbg11/bfbfffffbg341/eg53/bfffffeg11/bg67/ebg47/bffbg2",
  "2/efffffbbffffbg47/eg14/efffeg13/"]

/-- Packed bitset 11 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask11 : Nat := sunMask% [
  "fffffff6g63/bg21/efff7fbfffffbfff7ffffeefffffffff7effefeg45/efff6fef7g12/effffeg25/efe",
  "g37/eg19/6fef2g17/ef7fffffbg343/efefffff7fffbf3g39/bfffffbg19/efffbg122/66fffffefef666",
  "fef6g49/efefeg19/7g29/7fff7f7g47/7fff7g47/7g31/7g47/3g239/eg11/7g47/eg35/7fffff6g11/7f",
  "bfffffbg21/7g19/bg21/eg23/6g59/bfffffeg31/bf7ffffff6g12/eg29/eg23/efeg14/6ffeg20/7g62/",
  "bfa7ffbf3g21/bg20/effefeeffff67ffff7g18/6ffff6g17/e7ffef6g15/efeg11/7g229/eg35/ag23/6g",
  "83/bg47/bfbg29/bfffffbg47/eg14/eg17/"]

/-- Packed bitset 12 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask12 : Nat := sunMask% [
  "13f1ff46f5ff4ef4fc42f0f00af0f903f0f2ffffffe6fcf4ffffff02f0f417fff102f0f222f4f00ff0f893",
  "f1f177f4f417f1ff0afff057fdf566f7ff6ef4f546f4f4c6f4f5g12/c6f4f476f5f44ef4f4dffffd66f6f6",
  "66f6f66ff6f6ffffff66f5f457f5g21/efcfffffffff2f0fff3f0f2g13/7f5f4f6fff4f3f5f1f3f1f3f2f2",
  "f4fffaf0f3f1f1f6f4f4f7f5fffbf7f1g108/53f1ff57f5ff5ff5ff53f9ff77f5ff53g10/d7f5ff73f3ff5",
  "3f5ff53f5ff73f3ff53f5ff5ff3ffd7f5ff7ff5ffdff9fffbfbff33f1f746f5ff4ef4f4fbf1f502f0f547f",
  "4ffffffffc6f4fc33f1ff06f0f493f5f722f2f6ffffff8ff4f493f1f576f4f4ffffff4ef3f4ffffff46f5f",
  "f4efcf45ff5f513f1f103f8faffffffcefcfc62f1f1f2f0f513f5f102f0ff9ff9ff0ff0f09bf1f166f4f49",
  "7f1ff0af3f0g108/1ff1ffc6f5ff4ef4f442f4f003f0f103f0f2ffffffc6f4ff22f5f08af8fcdffdfd22f2",
  "f20af0f4g12/77f5f517f1ff2af3f217f3f1g12/42f1f146f4ff83f0f3ffffffc6f4ffa2f1f102f0f5ffff",
  "ff02f2f102f0f10ff1ff93f1ff66f4f517f1fffffffff3fff1f6fffffefff4f2fff3fafff9f3fff2ffffff",
  "f6fff4f2fffff2fff4f3fff1fafffaf2fff1fffff0fbg11/7fffffffff057f1f5f6f5ff7ef6f652f0f052f",
  "ff15ffff6fffffff6f4f4f2f1f2ffffff53f5f156f0f052f0f05ffff0dff5f576f4f457f1ff7ef3f117f1f",
  "1cffdff6ef4ff42f4f00bf0f103f8ffffffffd7f5f577f5f5c6f5f413f5f102f4f046f4ff1ff1f1d7fdf5f",
  "ffcf41ff1ff0afbf01bf7ffcefdff4ef4ffffffff03f0fff3f0ffffffffc6ffff32f1ff83f0ff13f5ff22f",
  "ffff2f0ff0ff0ff9bf1ff6ff6ffffffff0affff3ff1f566f5ff7ef7f462fbf8ffffff3bf1f2ffffffe6f5f",
  "4a3f1f02af9f437f5f1fff1f022f1f02ff3f2f3f1f566fff437f3ffffffff9bf9f946f7ff4ef4f446f0f05",
  "7f5f503f0f2ffffffcefdfc22fbf20ff0f4ffffff46fcf502f0f00ff0f093fff177f5f517f1ff4ff3f09ff",
  "5f1fffffffef4f44ef4f00ffff50ffff2ffffffcef6f4eefdf82ef6f61ff5f18ef4f80ef4f8fffff0fffff",
  "f6ff4f41ff5ff0ef7f013f1f576f7ff4ef4f4faf0f082f4f1g12/c6fff5ffffff02f0f513fdf102f0f023f",
  "0f80ff0f093f1f166fff457f9ff2ef3ff9ff5f1dff5ffcef4f4cfffff8ef4f18ff5f2ffffffdff5f5aef5f",
  "0fff4f5ffffff8efcf4aef6f0fffff09ff5f1fefcfc9ff5ff8ef7f033f1ff66f5ff6efcff62f0ff22f8ffb",
  "bf9ffffffffe6f4ff2af1ff22f0ff3ff5ff22f0ffa2f0ff3ff2ffbff1ff66f4ff77f1ff2af3fff3fff1f6f",
  "ffffefff4f2fff0f2fff3f3fff2fffffff6fff5f2fff0f2fff4fffffff2fff0f3fff1fffff4f3fff1f7fff",
  "5f7fffffafff0f3f1ffdff5ffcefcffffffffc2f0ff83f0ffffffffc6f4ffaaf1fffffffff3f5ff93f1ff8",
  "2f0ff8ff0ff93g10/9ff9ff8af7ff5bfff146f5ff4ef4f4ffffffdaf8f94ff4f6g12/73f9fff6f4f45bf5f",
  "142f0f042f2f04ff2f0d3f5f166f4f457f1ff4af3f0ffffffcefdffcefffcfbfbf98af8fffbf9faffffffc",
  "ffcfcaaf9f8faf8fc9bfdfffff9f88ffcf8cff8f8bbfbfbeefefe9ff9ff8afff8"]

/-- Packed bitset 13 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask13 : Nat := sunMask% [
  "f3fffff6g47/2fffffffffbfbfffbf6fefbfffffffffbfbfffefff7fffffbfffff7ffffeeffffeefef7eef",
  "efeg19/7fff7ffffffeg12/7fef6e6fef6g12/effff6g27/eg11/bg25/eg11/3fffff7fffaf6g11/3fffef",
  "6g351/ef6fffff7fffbf3g23/3g15/afffffbg17/ef6fffbg116/7fffffe6ffffeefeff62fef233fff3g18",
  "/66fff7g12/abfefa6efef6g18/bffffffbg23/7fff7f7g17/7g23/7fff7f7fff7g17/7f7g11/3g15/7f3f",
  "ff3fffffbg13/7fff7f3fffff3fffff3fff3fbfffbg25/7g10/7ffffff7fffffefff672fbf27bfff3g13/7",
  "fff7f2fff2fffffff3fff3f7fff27ffbf2g11/77efff677fffffffbff7fffffefffffeffeff6ffeffbffbg",
  "20/7g11/3fffffaffefffffeg17/eff7ffbfffffbff7bffffeeffffeeg10/33g17/7g10/a3ffffbbffff67",
  "fffffeg10/bg18/bg11/6fffffefffef2fbfag19/7fff7f3fff7fbfffffffff7fffff6fffff2fffffffffb",
  "f7fefff6f7fbg14/76g10/77fbf777fff7g18/aafffe2g11/67fff737fbffffffffbffff77ffff737fffff",
  "ffbf7g13/efefffeffff3g23/efffff2effffbfffffaffffffefeg14/6ffeg20/7g16/2fffffbg17/7ffff",
  "ff6fffff7ffff36ffbf27ffbfbg11/3fffffffffbg20/effefeefffffbffff3g17/7affff6g17/7affef2f",
  "fffffbffff3fffefebg10/7f7fffff6fffffefffff6g35/6g17/6g17/efffff7g130/eefefffffffff7g17",
  "/7ffffaag16/b3fbffa6faffffffffbg11/bffbfffbffff7bffff6eg40/7bg10/7bfff36bfef26efff2g12",
  "/6efff77ffbg27/bfbfffbfbg20/bafffffaffffbbg10/effeffffffffbffbffeefeg14/"]

/-- Packed bitset 14 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask14 : Nat := sunMask% [
  "g71/bfefefbfffffffffbfffffeg15/7ffffeg60/7fefff6feg14/effffeg27/eg37/eg21/ag19/eg351/e",
  "fefffffffffbfbg39/bfffffbg19/eg126/e7fffffefeg33/6g16/effffeeefeg57/7g17/7g23/7g29/7g3",
  "9/bg13/7fffff3g17/bfffbg25/7g10/7ffffff7g16/7ffffbg13/7fffff3g17/7fffb7ffffbg12/7fffff",
  "f7g10/7g23/bg23/7g17/ag41/7fffffefffffeeg10/77g17/7g22/67g47/7fffffefffeg31/7g41/efffe",
  "g186/effffffefeg14/6ffeg80/effbfa7ffbfbg42/effefeg30/eg23/effeg17/efeg25/eg77/eg136/ee",
  "g29/7ffffeag22/a6g34/7fffff6g41/7bg16/6bfefe7g17/6eg41/bfbg21/ag22/effeg14/eeg16/"]

/-- Packed bitset 15 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask15 : Nat := sunMask% [
  "g65/bfffffbg17/bfffeg20/effffffeg40/eg35/eg44/bg25/eg11/bg23/bfffffeg351/eg11/bfbg63/e",
  "feg144/3bg40/bbg28/bg227/7g24/bg23/bg11/bg28/7g14/bff7g14/effffffffbffbg20/7g11/3fffff",
  "affeg23/eg14/7g12/eg10/3bg28/abffffbbg41/bg75/eg15/bg194/eg23/effeg68/7fffff7ffffbg23/",
  "bg33/eg32/eg44/efeg276/eg47/bffffffbffff7bg47/bg10/7bffffebfefeg18/6eg41/bfbg21/bfffff",
  "bffffbbg22/bfffffeefeg14/"]

/-- Packed bitset 16 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask16 : Nat := sunMask% [
  "bffbffffffffeg20/ag20/affbfebffffbbffffbffffffeffeffbffffbfffefebffbg14/6effff6eg40/6g",
  "35/efffff7g44/bfag17/efffffefffffbg21/bg269/7g23/7fffff7fffff7g17/7fffff7g21/efffffefe",
  "fffffffffbfffbfbfag15/bg13/7fbg19/bf3fbfff6fefff7g140/3bfffffbf3fbfffffffff7ff7bffffbb",
  "fbffffffffbbfbfbg18/7ff7ffbffbfffbf3ffbff3g20/7ffffffbf3g11/7fffbffffbbfbffffffff3bf7f",
  "fffffff7fffffbbffff7ff7ff3ff7g119/3ffffffff7ff7fffffffffbg19/7fffbg11/bf7fffffbg17/7ff",
  "7g14/bfffff7ffffffff6ff6ffffffffbffffffffag11/7ff7ffffffff7ffbfffffaffeffffffff7ff7g11",
  "/eff7ff3fffffbfffff7ffffffff6eg10/3bfffffbfag14/7bffffaffffffbg16/7ff7ffffffff7ff6ffff",
  "fffffafffffff3fffeg25/3fag19/bg13/7fag13/bf3g11/3g164/eg17/eg23/effeg14/bbfbff7fffff6e",
  "fffefffffffbfffbg25/ef3g26/bbfffb7efffe7ffffffef3fffff7ffffffffeefeg75/efefefffffffff7",
  "g111/bg11/efffefffffffbfffbfbfffeg13/bfffefafffefffffffbfffag17/bg13/bfffffff3g29/eg11",
  "/7g15/bfffffbf3g11/6fffbg13/bfffbf7fffbfffffeffff6ff6feg15/efeg13/bg11/bf7fffbf6feffff",
  "ff6ff6ffffffff6ef7ff7ff3g21/efffefffffffbfffffbfbg21/bfbfebbfffffffbfeffffffeffeffbfff",
  "fffffefffffffffbffff"]

/-- Packed bitset 17 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask17 : Nat := sunMask% [
  "fffbg29/ag31/bfffffbg17/bfffefeg18/effffffeg76/eg70/eg11/bg381/eg17/bg29/7fbg23/bfffef",
  "efff7g140/3bfffffff3fbg13/bg40/7ff7ffbg230/3g11/7fffffffffbg19/7fffbg11/bf7fffffbg20/7",
  "g14/bg17/6ffffffffbg20/7ff7g11/bfffffaffeg23/efffff7g11/7fffffffffeg10/3g23/7bg11/bg31",
  "/7fffffffffafffffff3g29/3fag33/7fag13/bf3g11/7g182/eg23/effeg99/bfffbg21/7g11/eg77/eg1",
  "23/bg23/bfffbg19/bg21/bg31/bfffffff7g29/eg27/bfffffbf3g33/bg37/efeg13/bg11/bf7fffbf6g2",
  "0/6ef7fffff7g21/efffefffffffbfffffffbg21/bffffbbfffffffffeg12/bffffffffeg14/"]

/-- Packed bitset 18 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask18 : Nat := sunMask% [
  "bg11/eg20/ag20/bg11/bg11/effeg13/eg19/efffffeg127/bfag17/eg385/efffffefefffffffffbffff",
  "fffbg15/bg13/7g31/efff7g140/bbg28/bbfbg41/bfffbfbg221/7g11/7fffffffffbg19/7g15/bf7ffff",
  "fbg35/bg14/effeffffffffbg20/7ff7ffffffff7ffbfffffeffeffffffff7g20/3g11/7ffffffffeeg10/",
  "7bg22/7bg28/7ff7g11/7fffffffffbfffffff7fffeg25/3feg51/7g11/3g164/eg17/eg23/eg17/bbg88/",
  "7ffffefffffffff3fffff7ffffffffeffeg75/eg13/7g111/bg11/efffefffffffbfffbg19/bfffefbg55/",
  "7g29/eg11/7g15/bfffffbf3g29/bfffbg11/effff6ff7feg17/eg13/bg13/7fffbf7ffffffffeff7g17/3",
  "g21/efffeg15/bg21/bfbfffbfffffffbg11/eg26/"]

/-- Packed bitset 19 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask19 : Nat := sunMask% [
  "4f64cc4220f063222ffffffffbf9f9ffffff433402533111ffffff5a2f04ffffffc22220ffffff4f74f54a",
  "2404f22000dbff9952f200c764fc422040ffffff5f33117f31f1ffffffc32420f2f0044f20f0722f22ffff",
  "ffe2222f5620264f74f54b200f422100dbbf9943f0045764cc72226232226f5b311g13/1724405230ffd6f",
  "444766f4cffffff9a20003622f25f74f51a20f59aa8a89aaf8a1af48047e6cd4f624922fa27537311337ff",
  "3g12/626223027201326f23ffffff8262493f722b4ffef50a62ff0263019aff892ff201ff64dc4a2150fff",
  "fff5f75557b3ff1ffffff4b24184a22114a3254fe3f30ffffffce6ff65ef2324ff4f54a20144af011dfafb",
  "84af018ffecfcfaf8f9faeafefbbbfbfbb9f9fffffffbacf9ffa8f8ffa8f8fafff9fffffffaf8f8feaafaf",
  "ffefffaa8fdfeecfcfaaffafaf8f847f4cc43f04062f22653f11173f1f1ffffff5ff51142f008fffffff2f",
  "f20fffffff2f0f25ff0225ff6f5ffffff53f111daff8f42f020g108/6766ee66244026f6267f35f17735f1",
  "g12/76250026f500766f00ffffffa6ac003626266f76f7aeafcd272c90beaf88fffffff7f5dfff3151f33b",
  "b7f33115f733f3fffffff335f1f37591f3fd11f33ff1fffffff331f1f7f133ff75fffbf99df77f55fbff99",
  "f3f111ffffff6a2662f2223653ff113b31f9ffffff0324044664f4022220d22f04ffffff8220001731334f",
  "74f50b20050f20f09aaf88faf8a8ffffff53bfd13333b7ffffff3f33f3ffffff333591573191533191ff3f",
  "95ffffff933191f731b35f75f51b31951f31919bbf9913f19567e5ecf2a1e026b32673b9f333b1f1ffffff",
  "33a528e2a12022a9a072aff0ffffffa2a920f6e5666ff5f56ef57422e120faafa932f120f7f6eef2f26ff6",
  "f666f3f3f3f3f3fbfffffff3f6f2f2ff26f2ff22f2ff32fffffff2ff22f6fa22fff6f7faf226f2f222ffff",
  "fffaf232f76fccf22f40f222f6f3f11bfbb9f9g13/2281ff22000fa2f81fffffff22040f6f822fff6fffe6",
  "444f22020faaf8fffffffffedcff221c4ff23f6ffffffff75f5fffffff3254ff22104fffffff33f1dfffff",
  "ff22104fea9afff7df5faafccf2f304fbaf9cf2f106676fcd632041676667737f13g12/6f7c45632223332",
  "001332f03ffffffaba89937f2236f75f5ffffff232009ffffff23f001cfeecccfaac8efaaafdfbb9fffbbf",
  "dffffffefaefacfeefccfafe8dfaf88ffffffcfaa88dfbbfbffffffcfaf8cffffffffbf99cfff88g12/6f7",
  "666df75557f75f5ffffffefeeee5f75554fe4445f7f55ffffffcf64445f6466ffffff6f6444ff64c4fffff",
  "f6ffe66g109/766efe6226f2f222f7f333f3333ffffffff23f6ff6a222f22222f766f6fffffffa2222f767",
  "66f6f76ffffffff6f666fbfafaf23fa2f67ffee423f42aaffaedbbf9b373fffffffff833f02423f02023f0",
  "f123f82fffffffabf8a567f66ff7ff70a3f06033f02deffce02ff8fdffddddbfdfffafbaedbf99dbbf9fff",
  "fffff8ffcaceaf88c8bf88cfafffcffffff8af8fcffffffcffcfdcfffce9bf9bd9aff8fffffffefeeeeff2",
  "26f6fa2267f33337f33f3ffffffefaefaefaaab6f22ff7f2f22ffffffef222f7f22226f77f76f22266f222",
  "2ffffba6ff22a"]

/-- Packed bitset 20 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask20 : Nat := sunMask% [
  "4f64cc4220f063222ffffffffbb9f9ffffff433402533111ffffff522f00ffffffc22220ffffff4f74f54a",
  "2004f22000dbff9952f2004764fc422040ffffff5f33117f31f1ffffff432420f2f0004f20f0722f22ffff",
  "ffe2222f5620264f74f54b200f422100dbbf9943f0045764cc72226232222f53311g13/1324005230ff56f",
  "444766f44ffffff9220003622f25f74f51a20f59aa8a89aaf8a12f0004766cd4f624122f227537311337ff",
  "3g12/626223027201326f23ffffff8262013f72234f76f50a62ff0263019aff892ff201ff64dc4a2150fff",
  "fff5f75557b3ff1ffffff4b24104a22114a3210fa3f30ffffffce6ff65ef2324f74f54a20144af011dfafb",
  "84af010ffecfcfaf8f9faaafefbbbfbfbb9f9fffffffbacf9ffa8f8ffa8f8fafff9fffffffaf8f8feaafaf",
  "ffefffaa8fdfeecfcfaaffafaf8f847f4cc43f04062f22653f11173f1f1ffffff5ff51142f000fffffff2f",
  "f20fffffff2f0f25ff0225ff6f5ffffff53f111daff8f42f020g108/6766ee66244026f6267f35f13735f1",
  "g12/76250026f500362f00ffffffa624003626266f76f7aeaf8d272410beaf88fffffff7f5dfff3151f333",
  "37f33111f333f3fffffff335f1f33111f3f111f33ff1fffffff331f1f7f133ff75fffbb99df77f55fbff99",
  "f3f111ffffff622262f2223653ff113331f1ffffff0324004664f4022220122f00ffffff8220001731334f",
  "74f50b20050f20f09aaf88faf8a8ffffff533fd13333b7ffffff3f33f3ffffff333591533191133191ff3f",
  "95ffffff933191f731b35f75f51b31951f31919bbf9913f19567e5ecf2a16022b32673b1f333b1f1ffffff",
  "33a52062a12022a12032aff0ffffffa2a120f6e5666ff5f56ef57422a120baafa932f120f7f6eef2f26ff6",
  "f666f3f3f3f3f3f3fffffff3f6f2f2ff22f2ff22f2ff32fffffff2ff22f6f222fff6f7faf226f2f222ffff",
  "fff2f232f76fccf22f40f222f6f3f113fbb9f9g13/2201ff22000f22f01fffffff22000f6f022fff6f7fe6",
  "444f22020faaf8fffffffffedcff22144ff23f6ffffffff75f5fffffff3250ff22104fffffff33f15fffff",
  "ff22104fea9afff75f5faaf8cf2f304fbaf9cf2f106676fcd632041676667733f13g12/6f7445632223332",
  "001332f03ffffffaba89937f2236f75f5ffffff232001ffffff23f001cfeecccfaac8efaaafdfbb9fffbbf",
  "9ffffffefaefacfeefccfafa8dfaf88ffffffcfaa88dfbbfbffffffcfaf8cffffffffbf99cfff88g12/6f7",
  "6665f75557f75f5ffffffefeeee5f75554f64445f7f55ffffffcf64445f6466ffffff6f6444ff6444fffff",
  "f6ff666g109/766ef62226f2f222f7f333f3333ffffffff23f6ff62222f22222f766f6fffffffa2222f767",
  "66f6f76ffffffff6f666fbfafaf23f22f67ffee423f42aabfaedbbf9b333fffffffff033f02423f02023f0",
  "f123f02fffffffabf8a567f66ff7ff70a3f06033f02deffce02ff0fdffddddbf9fffafbaedbf99dbbf9fff",
  "fffff8ffcaceaf88c8bf88cfafffcffffff8af8fcffffffcffcfdcfffce9bf9bd9aff8fffffffefeeeeff2",
  "26f6f22267f33337f33f3ffffffefaefaefaaab6f22ff7f2f22ffffffef222f7f22226f77f76f22266f222",
  "2ffffba6ff222"]

/-- Packed bitset 21 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask21 : Nat := sunMask% [
  "fffdcffffff6g15/bf9g10/33g28/eeg16/95fff9fbg10/88g110/edcfff7ef6ff6f6fffffdg29/56g14/e",
  "cceffeefeff7cfffffff5g16/cdffefeffffefffffeaffffb9ffffffbg21/ed9g15/ecffffaabfffeg12/9",
  "bffff89fffb89ffeddg16/ddffffffdg10/ddfffffffffedeg21/efffffcffffffddffffdg12/effeg17/b",
  "fffffbbg10/bg12/dg34/bffffffdffffbg12/dcffffef6fffe6fffff57fffff5g10/55g34/eefffeg12/5",
  "dffffdfffffecg117/efffffebg52/cffffbefffffeg11/dbfffffbg15/7g11/7f57ff7g11/7g13/55g17/",
  "dffffffff7fffffffddffff5dg10/ddffffffff7ffeff6g12/dg10/7ff7g11/4g26/7ffffffffdfffdfbff",
  "fffag130/efffbffbffbffbg20/effeg20/effeg16/bbffbfafffffaaffffeg11/6ffffbf3fffbfbg11/3g",
  "10/72g16/effffbeg11/b7fffb3bg11/eff6fcfffffffff7ffffff95fffb9g22/3f7g15/eccg10/effffff",
  "dffffb7fffbg11/edffff7ff7ffag11/7ffdg38/edffffadffff7dffffbffdfffffdfffffffffbg112/efd",
  "ffffefeffeebg10/bfdg11/bffffffffeffag14/efdcfffbfbg11/dg10/99ffff98g218/6fffff7effff6e",
  "2fff3b3fff3bg41/eeg23/7fffbfaffffbffffffeffffffeffffafffffdfff7g43/cfffffeeff7fffffbf9",
  "fffff9bffffceg22/bg10/bg12/bg10/eg19/efffffffffeg11/bbfffffefffffffffefefff7eg10/7f77f",
  "f3ff3ffffffffbffbg26/eeefffaaebg16/7fffffbbffffff"]

/-- Packed bitset 22 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask22 : Nat := sunMask% [
  "g29/dg40/eeg16/ddfffdfbg10/eag124/7g51/ecdeffeefeg11/7g16/ddg16/bg53/dffffeag17/bfffff",
  "9dffffddg29/dg58/ddg17/eg137/7g47/efffeg25/eg177/cfffffefffffeg11/dg102/ddffff7dg107/b",
  "g244/7g71/b7ffff3bg93/effffffdg87/efffffag11/bg145/bg12/dg38/efdcfffffbg11/dg10/99ffff",
  "9g341/bg53/cfffffeeg22/ceg22/bg83/eg30/7fffff7g44/aeebg16/7g13/"]

/-- Packed bitset 23 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask23 : Nat := sunMask% [
  "g29/9g10/3g29/eg17/9dfffdfbg10/89g111/ddffffef7ffefffffffdg30/7g14/ecdeffeefeg11/7g16/",
  "ddg15/eefffff9g29/ddg15/ecffffeag17/9fffff9fffffcdg134/bg11/bg59/bg18/ef6fffeefffff57f",
  "ffff7g10/5g35/eeg16/dfffffdg124/efffffeg53/cfffffeg17/dg36/5g29/ddg34/ddffff5dg10/dg12",
  "/effeg12/dg61/dg250/effffff3fffffbg23/3g16/efffffeg11/b7ffffbbg11/eg22/7ffffdg22/bg47/",
  "bg20/7g62/ag11/bg158/dg23/bg14/efdcfffffbg11/dg10/9fffff9g336/effffefffffdg47/cfffffee",
  "g10/9g11/dg124/eg65/eg32/"]

/-- Packed bitset 24 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask24 : Nat := sunMask% [
  "fffddg36/bg46/ddfffdfbg11/bg117/eg12/dg45/ecdfffeeg13/7g16/ddfffffffffeg12/9g47/dffffe",
  "bbg22/99ffff99ffffdg17/dg65/ddg135/eg31/5g39/eg13/dg11/dg117/eg59/cffffbefffffeg11/dbg",
  "35/5g65/ddffff7dg53/7g323/bg46/b7ffffbbg16/dg17/7g58/effffffdfffff7fffbg11/edg64/edfff",
  "fag11/bg131/efdffffeg31/bg26/efddfffffbg11/dg10/99ffff99g218/eg17/bf3g75/bfbg29/dg63/b",
  "fdfffffbbffffdg88/eg12/bg15/eg20/7g17/bg26/eefffffefbg16/7fffffbbffffff"]

/-- Packed bitset 25 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask25 : Nat := sunMask% [
  "fffdg37/bg46/ddfffbfbg10/dbg116/7ef7g10/dg29/d7g14/eeffffeeffff7ffffffffdg16/ddfffffff",
  "ffefffffefffffb9g46/efffffabbg16/dfffff99fffb99ffeddg16/ddg17/ddg10/dg22/efffffcffffff",
  "ddg135/efffffeffffffdg17/d5g39/eg12/ddffffdffffffdg117/efffffeg53/cfffffefffffeg11/dbg",
  "35/dg29/ddg17/dg16/ddffffddg26/eg26/7g197/bg26/eg23/eg19/bbffffbffffffbg21/bg31/3g21/b",
  "g12/b7fffbbbg14/eg11/7g12/dg22/3g17/ecg11/eg11/bffffbg11/edffff7ff7ffbg54/dffffafffff7",
  "dffffbg131/effffffeg31/bffffffffeffbg14/effdfffbfbg11/dg10/99ffff99g346/dg63/bf9fffff9",
  "bffffdg47/bg53/bg33/7ff7g14/bffbg26/effffffag24/bbffffff"]

/-- Packed bitset 26 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask26 : Nat := sunMask% [
  "ff6effff6cf7f76g14/9fffffffffebbg25/66fb3g15/d95f6fcffffff9bf6fa91df6cffcf6df6ffffffdf",
  "fffbfffffbffffffcfeefag26/6efffffef6ffffffdffdffcffdfedffffbeffef6ffecdfff6ef7f66efffb",
  "fb9g17/dg11/d4g13/e6cd6f6faf2fffffffbfdf5fffffcfbff9bfbfe987ffeff4ffedffffef75ffb9ffff",
  "ff7g18/4fff99g12/8ffadf3ffabbg12/4fffdf9fff993ffa91g222/effcd6f6fef6fbf9df73fbf7g10/9g",
  "26/2f8f6fff8bg13/77ffdffbff9f73fbb7g114/6f7cd666fef67ffdf3g25/6ffb2g13/7ecb076fef6ffff",
  "ffbffffdf7fedfbfff99g10/dffffff7fffffffffdf7g28/ddg15/df5fffdf7fffffffffddfffffddg10/d",
  "fffffff7f7ffff77ff7ffffff7bfbf9ffffff9fff9dffffff577g33/9bf9fdffffff9bff99g12/7ffff777",
  "fff7ffffff3f7bf3ffffffbffffbfffffff37fb3g12/b77bf3fffbb3ffffff3bfbbf7g11/bffbbf77fffff",
  "ffffefffffe73fffbb3fffbffffffbg12/6fffeg12/eaffbff6fffeffffff7fffff6ffffeffffbf7ffffeg",
  "13/efff6f3fbf3f3fbfbg19/affb2g13/2ffb2f6fbfefffffffbfbb7f6fffefffffffefff6f76fffff6fff",
  "f66ffff7f9fffffbg21/77g16/669fffffdg11/dfff7fdg16/edffff7df6fffffeffffffff7ff5ffffffff",
  "eg28/37db5fefdbffffffffbfffdf6fffcfffffff2fbb6g108/dfeeffdfeedeffffffdfff9ffffbfdfffff",
  "fefeefeffffffcfeffcg12/cfeb98dffbfbffffffdffffdg10/99efff98g12/6ffef6df7fd7ff7ff5fffff",
  "fefeefeffffff4fefd4g12/ef6ff45ffef6ffffff7fffd5fffedcffffff6ffef6g216/77ffff4f7fd7eeff",
  "ffdfff9b777g13/bbffffff4a7f9g19/5ffff7ffffff3fff97ffffffdfffdf46ffdg25/bg11/effefeffff",
  "ffebfffeg12/aafafeg24/bbffbfffffffffeeffffeeffffeefefffbfbfffbg10/effaffffffffeg15/efe",
  "bbffffabg10/bbfeffffeffffffefffba"]

/-- Packed bitset 27 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask27 : Nat := sunMask% [
  "ffffffff7ff7ff6g14/bg38/eg19/bg11/bfffffbfff7ffffffff7g17/bg38/eefffffef7g38/7ef7f66ff",
  "ffbffbg30/7g14/eefffffef3g11/7g13/bffbg18/7fffbbffffff7g39/efffffbbg23/bffffbg227/ef7f",
  "6fef7fbfbfffffbf7g46/bg20/bffbffbfbbg118/efff6feg53/efffffeg55/7g53/7g38/7ffff77ff7fff",
  "ffffbfbg69/bg239/eg95/77g11/7ffff7fbfffffbg22/7g17/eg47/7ff7g79/eg11/bfbg119/eg40/eg17",
  "/effffffbfbg22/bfffffbg402/7g10/bg116/bffbg16/eg17/bg47/eg32/"]

/-- Packed bitset 28 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask28 : Nat := sunMask% [
  "ffeeffffeeffffeg53/eg19/bffffeffffffbffffbbfff6effef7g60/efffffefeg12/effffeg14/eeffff",
  "fffff66efffbg33/eg14/6efef6fefafffffffbfffffffffefffffffbffbg334/efff6fefefffffff3fbg3",
  "9/7fffffffabg20/bffbg121/6f7effe6fefe7ffffbg45/efe7efeg146/7f7ffff77g12/bfbg18/777g33/",
  "bbg10/bbffbg13/7ffffff7g10/3f7bfbg19/37fbbg13/77ffffffbbbffffffbbfbbf7g14/bbf7g17/7fff",
  "ffbg41/eg33/bg20/efffef3fffbf3fffbg19/bffbbg13/7fffefefffefffffffbffbffffffeg13/76g10/",
  "6fffff7fbfffffbg21/77g16/76g41/efffff7g17/7g40/77fffffffbffffffffbfffffffffefffffffffb",
  "g112/eeg62/efeffefffbfbg22/bfffffbg13/effefeff7fffff7g21/6g19/6ffe7ffefeg15/efeg240/ee",
  "g10/777g21/6a7g21/7g84/bg16/effefeg25/bffbg10/efffffeg11/bfffffbg38/effffffffeg11/bbfe",
  "g17/"]

/-- Packed bitset 29 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask29 : Nat := sunMask% [
  "g29/9g10/bbg47/dg10/bfffff9bffeffffffdf7g11/bfffffbg11/bg27/efffffef7g23/bfffeffffeddf",
  "ff7ef7fffeg36/d7g14/6ef7fffaf3g11/dg15/e99fffffffffefffffef7fffbfffffff7g22/d9g15/efff",
  "ffbbbg22/99fffa99g225/efffffef7g11/7g10/dg34/eg24/dg124/cfffffeg53/cfffffeg17/eg18/dff",
  "ffff7g11/7g28/ddg17/5fffff7g38/7fffff7ff7g32/7g38/dg11/bg137/bg76/bg24/7fffbf3g29/3g17",
  "/7fffbg13/7g20/6g11/eg12/bg22/7g17/6dg40/edffff7df7g17/dg38/7df7g23/dfffffffffbg112/eg",
  "24/bfdg20/eg17/effdfffbfbg11/dg10/99ffff99g376/dg47/dg117/eg24/bg13/bg26/effffffabg31/"]

/-- Packed bitset 30 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask30 : Nat := sunMask% [
  "ffeg11/eg25/bbg26/eg31/bbffffbfffeeg65/efffffeg34/eeffff7efffffefffffbg46/eefffffag29/",
  "ebg334/efffffeg53/efffffeg149/efffffeg36/bbg15/efffffeg17/eg130/7fffff7g12/bg12/bfffff",
  "ffff7g49/bbg33/bg47/bbg28/bbg24/bg76/bg28/bfbg28/bbg21/bg34/7g11/effffffbfffffbg22/7g1",
  "7/eg41/efffff7g209/eeg23/bg22/eg17/effffffbg24/bbffffbg16/effff7g47/eg24/eg11/eg226/7g",
  "41/7g167/eeg10/eg35/eg17/efffffffbg29/bf"]

/-- Packed bitset 31 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask31 : Nat := sunMask% [
  "fffddg10/bg11/dg11/dfbg39/dffffffddfffbfbfffff9ffffdbffe5fffffff7ffffffffbff3g15/5f3g2",
  "6/e6ffffb7f7fff6ffffbffffffff7fffffbfffcg23/ddg15/77g28/7ff5ff77f7ff7ffffffffdg10/dfff",
  "ffddfffffffffefffffafffffb9g52/bbffffeg13/dffff99fffb99ffeddg16/dfdg14/bfddg33/abffffc",
  "ffffbf9dfff8ffffffbffffa9g124/ef7fffffdfff5g11/5f5g33/6f7fffeg11/7f5fffffffffdfdg111/7",
  "fffffefffffeg53/cffff36bffff6ffffbffffffcg25/7ffffffff7fdg15/7ff7g26/7ff5fffff7g10/ddf",
  "ffff5g21/ef7ffeff7fffffffff7g11/7b7g33/7b7fff4ffffffb7fff4g41/7g47/7g17/7g37/bg44/effd",
  "ffeg14/dffffb9ffffb9ffffbbg17/7fff3g17/7f3g29/7fffbbg11/b7fffbbbg14/efdfffffffff6eg11/",
  "dg41/cg11/effff6fdffff9bfffbg11/edffff7fffff2g53/65f5ffafffff7dffffbffffffbg124/efffff",
  "fefffffbg25/bg29/dfffbg10/efbg11/99ffff99g230/2fffff3fbg45/6g29/bfbg27/bfdg65/dfffffbb",
  "ffffdfffffdffffdg11/bg11/dg12/bg28/dfdg22/bdg32/77f7g17/bg26/77fffff3bfff77g12/bfffffb",
  "bffffff"]

/-- Packed bitset 32 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask32 : Nat := sunMask% [
  "g41/bg46/ddfffffbg11/bg130/dg15/7g41/7ffffffffdg16/ddfffffffffeg12/9g53/bg23/99ffff99g",
  "23/dg52/bg11/bdg167/5g39/eg13/dfffffffffdfdg117/eg59/cffffbefffffeg11/dg34/7fdg15/7g32",
  "/dg16/ddfffffdg53/7g197/bg71/bfffffbfffffbg41/bg46/b7ffffbbg26/7g66/effffffdg21/efffff",
  "7g59/edffffafffff7dffffbg131/effffffeg31/bg29/dg28/99ffff99g230/7fffff3fbg75/bfbg29/dg",
  "65/dfffffbbffffdg76/dfdg22/bdg32/7ff7g17/bg34/bg17/bfffffbbffffff"]

/-- Packed bitset 33 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask33 : Nat := sunMask% [
  "fffdg37/bg46/ddfffbfbg10/dbg146/7g29/7ff7g17/dg16/ddfffffffffeg11/bg53/bbg23/99fffb99f",
  "feddg16/dfdg16/ddg33/abg11/9dfffbg11/bbg132/dg17/5g33/eg19/dg11/dg117/eg59/cg23/dg25/7",
  "ffffffff7g17/7g29/7ff5g16/ddfffffdg251/bg70/bbffffbbfffffbg21/bg49/7fffbg12/b7fffbbbg1",
  "4/eg90/bbg21/7g60/df7g21/bg124/eg38/bg29/dfffbg24/99ffff99g230/7fffff7g175/dfffffbbfff",
  "fdfffffdg129/7ff7g44/7fffffffbg17/bfffffbbffffff"]

/-- Packed bitset 34 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask34 : Nat := sunMask% [
  "g41/bg46/ddfffffbfffffbfffffbg146/77g31/dg17/dg16/ddfffffffffeg65/bbg18/dffff99fffb99g",
  "75/bbffffdg11/dg11/bg137/7g11/5fdg33/eg17/7fdg11/dg111/7fffffeg59/cg23/dg34/7g17/7g29/",
  "7ffdg16/ddfffffdg251/bg71/bfffffbfffffbg21/7g17/7fbg33/bbg11/bfffffbbg14/eg66/eg16/efd",
  "g27/7g59/e5ffffeffffffdg136/eg38/bg29/dfffbg10/efbg11/99ffff99g230/7fffff7g175/dfffffb",
  "bffffdfffffdg70/dfdg23/dg32/77g46/77fffffbbg17/bfffffbbffffff"]

/-- Packed bitset 35 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask35 : Nat := sunMask% [
  "g27/dg60/ddfffbfbfffffbfffffbfff7g19/3g15/7f7g27/6fffff7f7g17/7fffffbfffcg40/77g31/5ff",
  "f7f7g11/dg10/dfffffddfffffffffefffffefffffbg53/bbg18/dffff99ffff99g40/dg34/bbg16/9ffff",
  "ffbffffa9g124/ef7fffffdfff5g11/7f5g33/6g17/7f5g123/7fffffefffffeg53/cg49/7ffffffff7g17",
  "/7ff7g26/7ff5fffff7g10/dg28/effffeg61/bg106/7g55/bg47/dg22/b9ffffb9fffffbg17/7fff3g49/",
  "7fffbbg11/b7fffbbbg26/eg12/dg41/dg16/effffffdg22/7fffff6g53/e5f5g21/bg124/eg68/dfffbg1",
  "0/efbg11/99ffff99g230/6fffff7g175/dfffffbbffffdfffffdg70/dfdg23/dg32/77f7g44/77ffffffb",
  "g17/bfffffbbffffff"]

/-- Packed bitset 36 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask36 : Nat := sunMask% [
  "fffdfdfffdfdg15/bf9g10/bbffff9g42/dfffbffffffbbffff99ffe5fffffcf7g11/7fff7f7fffffffff7",
  "f7g26/e6fffff6f7ffffffffeffffff5f7fffffffff4f7ffeddfff7ef7fffeffff7dg16/7g12/cd7g14/ee",
  "f5fffaf7ffffffffeffdg10/dffffc91fffffffffeddfffef7fff3f1fffff7g21/2f1g17/dfff3bg16/7f5",
  "ffff99fff291ffedddffffddfffffffffdfdfffff9g10/d9ffff99ffffdg15/effffffabg16/9fdffffbbf",
  "ffa9bg117/ddffff6f7fffffdfff7f5fffffffff7d5g33/6g24/dg124/cf7fff6f7g28/93fff7b3g15/cg2",
  "3/cb7g20/7ff7ff7ff7ff7ff5fffff7ffffffff7ff7fffff5g20/7ff5fffff7g29/7g23/9fffbg19/dfffb",
  "bg22/bbg23/99g20/7g12/bg12/bfffffbg28/3bfffffffff7ffffffbg11/bbffff5fdfffff5fffff7fffd",
  "f3fff7g11/7f9ffffb3fffdb1g15/dfffff7f7g11/dfffdb5ffffbffffff3g15/7f7fff3f3g23/7ffffbbg",
  "17/7fffbbg12/7fffbbg10/bg16/eg12/bf9g21/9fdg15/dfdg14/effdfff9fdg15/dffff7ff7ff7ff7g11",
  "/5ffffffff7g30/5f5fffbg10/effffffbfdfffffdg116/effdg15/bfffffbfdg20/effdg14/eefdfffbg1",
  "0/effdg10/99ffff99g15/6f7fff7f7fff7f5g16/d5ffffd5g14/66f5g14/effdfff7f5fffffffffef7g11",
  "0/77g10/66g11/3g11/7ffffffbg21/66fffff7g17/7g11/abfffffffff7fdg27/7fdg53/bfffffdfffff9",
  "g22/bg29/bg73/7ff77f7fffff3g20/77g16/77fffff7bg17/bfffffbbffffbf"]

/-- Packed bitset 37 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask37 : Nat := sunMask% [
  "fffdg23/bg13/bg47/dfffbfffffffbffffdbffedfffffff7g11/7g45/efffffef7g17/7fffffffffcg11/",
  "efffffefffffdg29/dd7g14/eff7fffef7ffffffffeffdg10/dffffcddfffffffffefffffef7fffbg53/bb",
  "g18/7ffff99fffb99ffeddg16/dfdg16/ddg10/dg22/abg16/9ffffffbffffa9g124/ef7fffffdg16/dg34",
  "/eg24/dg124/efffffeg53/cg23/cg22/7ff7ffffffff7ff5g44/7ff5fffff7g269/bg28/bg41/bfffffbg",
  "24/7fffbg30/bbg17/7fffbg13/7fffbbg27/eg12/bg23/bg17/dg16/effffff9g17/dffff7fffff7g54/d",
  "f5g21/bg124/eg24/bg22/effdg17/dfffbg10/eg13/99ffff99g230/6eg11/bg41/eg35/ag96/bfffffdf",
  "ffffdg52/bg76/7ff7g44/7fffffffbg17/bfffffbbffffff"]

/-- Packed bitset 38 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask38 : Nat := sunMask% [
  "fffdfdfffdg19/9g10/bbffff9g42/dg10/bbffff9fffedg25/7g39/efffffef7g15/df7g14/edffff7eff",
  "fffefffffdg29/dd7g14/eff7fffaf7ffffffffeffdg10/dffffc9dg111/dddg15/dg18/d9ffff99ffffdg",
  "22/bbg16/dfdffffbbfffa9g119/dffffef7g11/7g10/dg34/eg24/dg124/cfffffef7g28/93ffffb7g41/",
  "7g20/7g14/7g23/5g23/5fffff7g77/dfffbg48/b9g20/7g71/7g44/3g23/3ffffb7g23/7g22/bffffff7g",
  "17/7fffbf3g23/7ffffbg22/bg29/bg16/eg36/bg17/dg16/effffffdg17/dffff7fffff7ff7g11/5g39/d",
  "f5g14/effffffffdfffffdg116/effdg15/bfffffffdg20/effdg14/effffffbg10/effdg11/9ffffbg16/",
  "efffffff7g22/d5ffffdg15/eff5g17/dfffffdfffffffffef7g110/7g11/6eg30/bg21/eeg35/ag10/7g1",
  "50/bg132/bg23/bbffffbf"]

/-- Packed bitset 39 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask39 : Nat := sunMask% [
  "fffdg85/dfffbfffffffbffffdbffe5g19/7fff7g40/e6fffff6f7g17/7fffffffffcg54/dg18/5fffff7g",
  "11/dg10/dffffff5fffffffffefffffef7fff3f1g47/dfff3bg18/5ffff99fff791fffddg35/dg11/dg22/",
  "bbg16/9ffffffbffffa9g124/ef7fffffdfff7g11/7d7g33/6g24/dg124/efffffeg53/cg49/7ffffffff7",
  "g17/7ff7fffff5g20/7ff5g35/7g47/dg28/bg71/bg34/bbg16/bg11/bbg24/bg23/bffffbg36/dffffbdf",
  "fffbffffffbg17/7fff3g30/bg18/7fffbbg12/7fffbbg10/bg16/eg36/bg17/dg16/effdfff9fdg20/7ff",
  "fff7g54/7f5g146/eg18/bg28/eg24/bg10/eg13/99ffff99g219/7g10/7eg23/7g28/76g35/eg102/dfff",
  "ffdg52/bg73/7ff77f7g52/bg17/bfffffbbffffff"]

/-- Packed bitset 40 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask40 : Nat := sunMask% [
  "g29/bg63/bfffffffbfffffbffe5fffffeg13/7fffff7g39/6fffff6f7ffffffffeffffffdf7fffffffff4",
  "g22/7g31/dg18/5fffff7g11/dg10/dfffffbdg111/dg36/dfffff9bffffdg15/effffffbbg16/9ffffffb",
  "bfffa9bg118/dg12/dfffff7g45/6g24/dg124/cf7g34/93fff7bg16/eg25/7g23/7ffffffff7ffffffff7",
  "g17/5g23/5g35/7g148/bfffffbg28/bbfffffffff7g18/bbffff7fffffff7g40/bg22/7f7g16/bfffffbg",
  "28/3g25/7ffffbg23/bg16/bbg10/bg31/9g21/bg19/dg21/9fdg20/7g20/dg39/7f5fffbg10/effffffff",
  "dfffffdg116/effdg15/bfffffffdg20/eg24/bg10/eg14/9ffffbbg21/7f7g22/d5g20/eefdg17/dg15/e",
  "g113/7g42/bg22/6g35/ebg11/dg29/dg59/dfffffdg52/bg76/7ff7fffff3g20/7g25/bg17/bfffffbbff",
  "ffbf"]

/-- Packed bitset 41 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask41 : Nat := sunMask% [
  "fac89ffcc899fac8fffffffffddfddffc89df8c899f9dd9dffcf9df9f999feefbbfbcf99feeabbfffffff9",
  "cf99ffeabff9f99bf8cf9d564fff666f76f64ff4ffffff575f55ff4f5457ff55ffffff464f54577f55eeff",
  "fe67ff76466ff4fffffff75f554f4f54d65ffdffffffffc89fff4010ff60g12/33ff6232ffc098fff73fff",
  "f89cff7111ff6232ffcfd4ff6272ffffffff4011ffef9cff5018ffc89cg108/1ff01f0f60112f6ff5fffff",
  "f1f7ff5ff60318fe8d9fff7914f6f553f733b2f633b0fe3510f6011ffffff4f61518fe8fd9ff01bffe015g",
  "115/84010f850f4fffffff953f1ff401ff8c012fdd555fffffffb7f11fa6632fbd090fc4014g10/11f9f85",
  "4f8501cffffff3a62ff2262f62666feffffff7777f7ff73f7b373f777f7f7ffffff73f3f7337bf723fff73",
  "66af6ffffff33f3f7ffffffba72fefae2f6ffffff0240100040f4ffffff33f333ff401088e89851d51162e",
  "236117191ffffff23f2360440f0ffffff8acc995153f5905058f0c014ff523ff84130f144f4fffffff1533",
  "9ff4030f04030f1d531f2f036f9f9f9f26232f3c0f0f44030fffffff8c8bff0403ff050b8f2c0769dd99f3",
  "f511ff151f5ffffff115311ff55571151115fd5315351157f73b33373b313d111175151ffffff115511d55",
  "5f5935119f9d99dffffff0341386363feffffff115319ffffff01f11855d51943411dffffff2373fa83d91",
  "8054918ffffff315f19014d1cd5555cfdc99d36f23f26f2332ff2ffffffff37f333fffb3336f2f3f7f7f37",
  "7f63777f777aefabb27f23f26f273ffffff66f6332ffa37fff2bff6f6f71fc11f08411f4841f6ffffff115",
  "313ff41f2ffffffd1df13535f1f91711322633247c5768cc99affffff2a6333f66336bf7f3af0c9f6f0605",
  "ff44250f4f0f4fffffff15bf1ff4050fffffff1d55ff353d5f9ffd9f66676f3c050g13/444f5f04074f050",
  "d8f6e67f58c11f504f905171f5ffffff515711ff411040411f51d51942c114d175916a633257d51164411f",
  "ffffff404551514114d05118ffc554f46c5fc46fdf55fdg16/ec7f466c5f57ff5fdfeedf557f5f766e7fcf",
  "ecfff46cdg13/44fc5fd47f5ff4ed5f5f6a3g21/7755ff62500f72307ff7114f6654ff7bf1ff6f328fe3f0",
  "8f6310ffffff0f62111f73159ffbf8ffe23655575f4f465544d6f4ffffff55f755ff4756ceeedf55f7d546",
  "f65g13/47c654cceedcffffff44ff5544465cd5575df4e654f04f1f04ff10004ff4ffffff135f11ff5f190",
  "f4f1051df11424f1411ff11226f328bcf992f6f32ffffff006f91104f14905f18f4ff5450401fdfdb99404",
  "0f4fffffff15311fff230c0401055d51162f23e597111ffffff43c4f0444010g12/6041f4d470d8f1f0149",
  "f40fff240f00040f5ffffff1157f1ffccf80f60f073f7f34242f4f171f122f2f203c0f00c48f0fffffff04",
  "0f32262f69050fff0c0f419571f0043160043f4g14/cf5410431653d71d434314ffffff626b7703c314044",
  "314ffffff444f17004315f0531effffff11603f1f713f146ff6ffffff117371fff23000603851f53142603",
  "411f1312262fa03e93844e4bfffffff006035226237907838f0ef34"]

/-- Packed bitset 42 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask42 : Nat := sunMask% [
  "fac89ff8c899fac8fffffffffddfddffc899f8c899f9dd99ffcf9df9f999faefbbfbcf99feeabbfffffff9",
  "cf99ffeabff9f99bf8cf9d564fff666f76f64ff4ffffff575f55ff4f5457ff55ffffff464f54577f55eeff",
  "fe67ff76466ff4fffffff75f554f4f54d65ffdffffffffc89fff4010ff60g10/7f33ff6232ff4010fff73f",
  "fff89cff7111ff6232ffcf54ff6232ffffffff4011ffef9cff5018ffc89cg108/1ff01f0f60110f6ff5fff",
  "fff1f7ff1ff60318fe899fff7114f6f553f73332f63330fe3110f6011ffffff0f61118fe8fd9f701bffe01",
  "5g115/84010f850f4fffffff953f1ff401ff84012fdd555fffffffb7f11fa6232fbd010fc4010g10/11f9f",
  "014f85018ffffff3262ff2262f62262f6ffffff7777f7ff73f73373f777f7f7ffffff3373f73373f723fff",
  "73662f6ffffff33f3f7ffffffb272fef2e2f6ffffff0240100040f4ffffff33f333ff401088e89851d5116",
  "26236117111ffffff23f2320440f0ffffff8ac8991153f5905018f0c014ff523ff04130f140f4fffffff15",
  "331ff4030f04030f1d531f2f036f9f9f9f26232f3c0f0f44030fffffff8c8bff0403ff05038f2c03699d99",
  "f1f511ff151f5ffffff115311ff55571151115fd5315351153f733333733313d111175111ffffff1151115",
  "555f5935119f9d99dffffff0341382363feffffff115319ffffff01f11851d51943411dffffff2373fa03d",
  "118054118ffffff115f1901411cd5555cf9c99d36f23f26f2332ff2ffffffff37f333fff33336f23377f7f",
  "377f23777f777aefabb27f23f26f233ffffff26f2332ff237bff23ff6f6f71f411f00411f0041f6ffffff1",
  "15313ff41f2ffffff51df13535f1711711322633247c5768cc99affffff226333f26336bf7f3af0c1f6f06",
  "05ff04250f0f0f4fffffff153f1ff4050fffffff1d55ff35355f9ffd9f66676f3c050g13/444f5f04074f0",
  "5058f6e67f50411f504f105171f5ffffff515311ff411040411f51d51142411451711162633253d1114441",
  "1fffffff404111514114d05118ffc554f46c5f446f5f55fdg16/6c7f466c5f57ff5fdfeedf557f5f766e7f",
  "cfecfff46c5g13/44fc5fd47f5ff4ed5f1f623g21/7755ff62100f72305ff7114f6654ff73f1ff6f320fe3",
  "f00f6310ffffff0f62111f73159ffbf8ffe23655575f4f46554456f4ffffff55f755ff4756ceeedf55f755",
  "46f65g13/47c654cceedcffffff44ff55444654d5575df4e654f04f1f00ff10004ff4ffffff135f11ff5f1",
  "10f4f1051df11424f14117f11226f328bcf992f6f32ffffff006f11104f14905f18f4ff5450401fdfdb994",
  "040f4fffffff15311fff23040401051d51162f236517111ffffff43c0f0444010g12/4041f4d07018f1f01",
  "41f40fff240f00040f5ffffff1153f1ffc8f80f60f073f7f34242f4f171f122f2f203c0f00440f0fffffff",
  "040f32262f69050fff0c0f411531f0043160043f4g14/475410431653d715434314ffffff22633703c3140",
  "44314ffffff004f17004315b0531effffff11603f1f713f106ff6ffffff117331fff23000603051f531426",
  "03411f1312262f203e13004603fffffff006031226237907038f0ef34"]

/-- Packed bitset 43 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask43 : Nat := sunMask% [
  "ffeaffffeeffffeg56/bfefefbg11/bffeefffffffffeeffff76fff6f6ffff67ffeffffff777g40/7fffe6",
  "6fffefffffff7ffffef6ffef7g24/6eg37/eg14/effefffag13/bfffffeff7fffffeefeg111/effefefffe",
  "feg32/beg17/effffbeffafbfffffffffbfbefeeg10/eag119/efffef6fefffffffbf3fbg37/bf2fafffag",
  "21/bg124/ef7eff66fefeffffff73f3fbg13/3f7fff2g16/abfafe6efeg17/7g16/77fffffffff77g10/77",
  "7g15/7f7g21/7f7fff7g18/77fff77ffff7f7ffbffbff7f7ffff777g11/bfbg15/7fb73g16/bbfbfb37fbf",
  "bffffffbbfffbffffffb3g16/7fefff67effeffffff3377fbg13/7f7fbf3g16/a7fbfa27fbfaffffffbb7f",
  "ffef6ffff77fffffebff77f6ff6ffeff6ff6ffffffffb7f3fbg13/7f7fb77g16/effafff6feg13/beffeff",
  "fffffff6feff3ff3ffefffff6ef7ffffffff3ff3g15/3ffff73g16/67ffffaefbffffffffbbf3fffef7fff",
  "ffffff2fbfff36fffff6ffff6f7fefffffffbfbfbg13/3f7fff3g17/3e3fag13/777fffe67feg12/7be7ff",
  "7f6fff7f77ffffffff77f7g15/bffff62fffeg12/77ffff77fbfffffffff37ffffff7fef3ffffffe7fef76",
  "fffef6g34/7g22/efeffff6feg14/eefefffffffff6ffff7f6eg41/7ff6ffffeg12/efe3faeffbfaffffff",
  "ff73fbg14/efffffffff6ffeffeffefeg27/7ff6g17/7fe7feeffefeg14/eefeff7fffffe6feg109/362g1",
  "0/66fffffffff373fbg13/7f7fbf2fffeg13/3e6fffffafeg14/6ffeff7ffff3f2febf63ffff7fffeeefff",
  "ffffff7777g15/3fffb6afffeg18/2efbfafffffff373fbffffffbbfffff2e7ff3b7fff6f7fffff7ffeg30",
  "/7bg16/2bf7fe2efffeffffffff7fffee77fffbg10/bbeag10/effefffffffbfbg15/bfffffafffeg12/ab",
  "ebfeeffeffffffffbbfbffeeeg10/eefff"]

/-- Packed bitset 44 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask44 : Nat := sunMask% [
  "ffeeffffefffffeg56/bg20/eefffffffffefffff76fffef7g58/7fffff6fffefffffff7ffffef6ffeg26/",
  "6eg37/eg21/ag19/eg349/efefefffffffbfbg39/bfafffffag146/ef7fff66fefeg31/2g16/abfefe6efe",
  "g57/7g17/7g23/7g48/7ffff77g14/bg19/3g17/bfffbg13/bg28/7fffff77g10/7f7ffbg13/7fffff3g17",
  "/7fffb7ffbfbg14/7g12/bff7ffeffffffff6ffeffffffffbffbg20/7g17/effffffffeg17/eg14/7fffff",
  "efffff6eg10/3g18/7ffff7bg16/e7ffffbeg29/efffff76g10/6fffeg25/7g24/ebg15/7fffffe6ffeg14",
  "/efff7g17/7g42/7fffffffbfffffffffbg21/effffffef6g57/efeffffefeg14/effefffffffffeffff7f",
  "7eg62/effbfafffbfbg42/effeg32/6g23/effefeg14/eefeg11/eg218/6fffff7fffeeefffffffff777g1",
  "6/7ffff6ag22/2eg29/eg53/bg16/ebfffefffffeg57/bg44/effeg14/eg17/"]

/-- Packed bitset 45 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask45 : Nat := sunMask% [
  "fffbg67/bfffefbg11/bfffeg20/effffffeg58/eg17/eg70/eg21/ag13/bg355/efefefffffffbfffbg39",
  "/2fffffbg146/efffff6efefeffffff7bfffbg19/ag22/6ffeg260/7g12/bg19/7fffbg19/bff7ffbg29/b",
  "ffffffffefffff6ff6g29/7ff7g17/effefffffeg17/eg14/7ff3ffefffff6eg10/3g23/7bg22/bffbg17/",
  "7fffffffffag17/ef7feg27/7g23/3fag19/efffeg60/eag35/bg28/eg59/effffffffeg14/effefffffff",
  "ffeffff7g74/bfbfffffffffbfbg24/efffffeffeg29/7ffeg23/effeg17/eg11/7feg109/bg23/bfffbg1",
  "9/afffeg49/bfffefff7ffffffffeg35/6g23/2g12/bg10/bffffffbf7ff7bg47/bg17/bf7fe6g17/eef7g",
  "31/efffffffbg23/bg19/bfeg12/bffffffeg16/"]

/-- Packed bitset 46 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask46 : Nat := sunMask% [
  "ffefffffefffffeg88/efffff76fffff7g17/7g40/7fffff6fffeg17/eg27/eg52/effffffag29/eg335/e",
  "fffef6feg51/6fffffeg148/7efff6fefeg31/2g71/7g11/7g19/7g21/7f7fff7g29/7f7g123/7g29/7f7g",
  "27/7fbfffffffffbg19/bg17/7g29/7g77/7g27/7fffffbg17/7fffffefbg27/2fbg15/eg96/e7ffff7fff",
  "ff77g51/7fffffffbfffffffffbfffffffffefbg18/eg59/effffefeg17/efffffffffeffffffeeg49/eg2",
  "1/bg47/efeg27/7g22/e7fefffefeg15/efefffffffff6feg224/7ffffeeg11/7g22/ag27/efffffffbg17",
  "/ag53/bg21/eg25/bg12/eg11/effeg90/"]

/-- Packed bitset 47 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask47 : Nat := sunMask% [
  "fffbffffefffffeg74/bffeg11/efffff7fffff7ffffe7g11/7g65/6g29/7g60/bg28/eg186/bg29/bg123",
  "/efefeg51/6fffffeg148/7ffffefefefffffffbfffbg104/7g18/7g23/7g22/7g12/7g135/b7g18/7g29/",
  "bfffffffffb7g18/bg17/eg29/7g23/efffffeg13/bfffeg17/3g11/7g27/bfffffbg25/bg27/afbg15/ef",
  "ffeg25/bg27/eg44/eg34/bfffffag35/bg30/6g59/effffffeg27/effffff7g72/bg10/7g36/eg29/7g29",
  "/eg16/eeg11/7feg109/bfbg10/e7fffffffffbg19/7fffag18/effffffbg16/eg10/bfbfffff7ffffffff",
  "feg29/bfffffag35/bg17/af7fffbg15/eg31/bg21/eg50/effeg35/eg17/eg20/eg11/efff"]

/-- Packed bitset 48 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask48 : Nat := sunMask% [
  "ffffffffeeffffeeg17/ag23/bfbffeffbfffffbfffeg13/bffeeg14/7f7fff6e7f7ffe6fffffffff7ffff",
  "fff6g27/eeg10/eg17/ef6ffffeg24/77g16/ebfafffffffff7fffffffeff77ffff737bffeffffff37ffff",
  "fffff63fbffffffff7f7g121/7fff7f7f7g17/73g11/7ff7fff7f7f73ff7ff3ff7ff3g16/77g11/7fffffb",
  "g117/e66fffa7efffffffffbfffbff73g22/7ffbfa76fafff6ffffff7g11/7bfffefefef67g121/ef76ff2",
  "afefeffffff3bfffbff73fbfffffffff7ffffffff3b73fbg12/aff2ffffffffeeeeff7ff7ffbefeg232/6f",
  "7f7f67fffffffffb7g18/77f7bff7ffffffffb73fffbfbfffffb7ffffffffb7fff7g13/ebffffffff7ff6f",
  "faffeg17/bg11/7fb7ffffffff7ffffffff2ff2ffaff27g16/efffff7fffeffff3ffffffeffff6ag10/3g1",
  "8/bffff7bg10/2ffbfffff7ffaffbg15/ef7ffbffffffaffffff7f7ffe767ffef6feg14/62fafffffffbf7",
  "7g14/eeefefbeffbg25/e76g15/eeffffbg29/bffffeag10/eeeg21/eaeg10/eg42/eeg20/7f7fff7e6fff",
  "efeffffffeg14/eefefffe7ffffeefff7f7f7g21/7fffff77fefffffffff77beffffeff7ffbff7f7afffff",
  "faff37fffffffaf737b7f7g13/7fff7f7fef6e7feefeg16/67fefffffffff7g26/effeffffffffeeff7ffe",
  "eefffffffffee77g110/bg11/ae7fefffffffbfffbfff3fefffffffff77bfaff7efbf3fbffffffffeffbff",
  "f3g15/eeffefefffffbf37fbffffffff7ffabfeffffffff7ffffffffefefffffffbf7fb6bfffefbfbfffbf",
  "2ff3bf3fbaffafffffffffbfffb6ff6febffffffbg11/e67ff2b67feg14/effeg13/bg10/6a6bffbbe7ffa",
  "fff7fffffffee6fff7f77fffe777g19/beeffefffffffbg17/bg10/bbfffffbeg21/bffffffeeg10/eefff"]

/-- Packed bitset 49 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask49 : Nat := sunMask% [
  "g33/ag31/bfffffbfffeg13/bfffeg20/effffffeg46/eg11/eg17/eg70/eg11/bg23/bg195/bg35/bg123",
  "/efefffffffffbfffffff3g27/af6fafff6g19/bg150/7bfffffff3fbfffffffff7g50/bg239/7ff7fffff",
  "ffffbg19/7fffbg11/bf7fffffbg35/bffffffff7fffffeffeg17/bg11/7ff7g17/affeffeffeg17/effff",
  "fffffeg16/6eg10/3g23/7bg10/ag11/ag20/7fffffffffag17/ef7feg15/3fag25/efffefffffbg204/7f",
  "ffffeffffffffeg14/effeg59/7g41/bfbg24/efffffeefeg17/7feg36/effeg15/efefffffffffef7g111",
  "/bg11/efffefffffffbfffbfffffeg13/afffeg17/bg31/bg16/effeg17/eg11/7ffeg12/bg10/affeffff",
  "fffffbg10/bffffffbg19/7g19/eg13/bg10/6afffffbf7g23/7g27/efffefffffffbg35/bg22/bg23/"]

/-- Packed bitset 50 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask50 : Nat := sunMask% [
  "fffffffffefffffeg17/ag25/bg29/bg24/6efffffeg76/eg50/bfag27/3g23/3g134/7fffff7g35/7ffff",
  "f7ff7g11/bg29/7fffffbg117/ef6fffafefffffffffbfffffff3g27/af6g25/bfffffefff7g128/bbg10/",
  "bbg28/bbfbfbg33/7g245/7fffffffffbg19/7g15/bfbfffbfbg15/bffff7g14/bg11/6fffffeg29/7g11/",
  "7g11/eg29/7g20/eag10/3g23/7bg10/3ffbg29/7fffffffffag11/ef7fffef7feg15/3fag25/eg37/7g14",
  "9/eg26/7fffffeg23/eg62/7g38/bff3ff7g23/efffffeeg19/7feg55/eg13/7g111/bg11/afffefffffff",
  "bfffbg19/afffefffffbg43/bg13/7g23/eg11/7g15/bg23/bg17/bg11/ef7ff6bf7feg17/eg13/bg10/7f",
  "fffffbf7g29/7g20/befffeg37/bfffffbg22/bg18/effff"]

/-- Packed bitset 51 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask51 : Nat := sunMask% [
  "ffffffffefffffeg18/bg37/bg17/bffeg21/6f7ffffe7g57/eg17/ef6ffffeg24/7g60/bg22/7g222/bg1",
  "18/66fffe7g10/bg43/6g19/bfffffffeg124/efffff6efefefffffffbfffbfff3fbg36/effeg262/7g10/",
  "b7g18/7g29/bfffffffffb7g18/bg11/efffffeg17/bg11/7g23/efffff6g17/eg26/7g11/bg18/bffff7b",
  "g22/affbg15/effffbffffffag17/efffeg15/bfbfffffffbg23/bfffbg44/eg34/bffffeag35/bg11/eg7",
  "6/efeffffffeg14/effffffe7ffffeeg29/7ffffff7g38/bff3g10/7g27/efffffeeg58/eg18/eg11/eg12",
  "5/eeffefffffffbfffbfff3g11/7fbfafffeg14/effffff3g15/eeffefffffffbfbg11/7g33/bf7fffbg22",
  "/affafffffffffbffffeffeffbffffffbg12/67ffff67feg31/bg17/be7ffag13/7fffff7ffffe7g22/eef",
  "fefffffffbg17/bg47/eeg10/eefff"]

/-- Packed bitset 52 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask52 : Nat := sunMask% [
  "g89/bg24/effffffeg46/eg29/effffffeg25/7g17/bfbg27/7g11/7g173/bg71/bg123/eg11/bg35/af6f",
  "afff6g19/bfffffffeg147/bfff3fbg303/7fffffffffbg19/7g15/bfbg21/bg19/bg11/efffffeg29/7g2",
  "3/6fffff7g56/bg24/bg10/affbfffff7ffbg18/eg11/ag17/efffeg15/bfbg25/efffefbg181/eg32/eg2",
  "3/eefffffeg58/eg23/bg11/eg29/efffffeeg71/efffffeg11/eg125/efffefffffffbfffbg19/afffeg3",
  "7/efffefffffffbg13/7g23/eg11/7fffffffeg36/effffeg21/7fffff7feg31/bg10/effffffbf7g15/eg",
  "11/eg23/efffeg43/bg41/effff"]

/-- Packed bitset 53 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask53 : Nat := sunMask% [
  "fffbg37/bg47/bg11/bfffffff6cfffffeffeg14/dff7fffffff7fff7g25/7fffef6fff6g17/6g14/c9bff",
  "f6fffff6g25/d9fffffffffdddg14/cff5fffbg10/effdffffffffdfd9fff99dg112/9fffeg30/df9ffff9",
  "9ffefddg14/effdfffbbg12/bfff9fdffffbbfffa9dg116/7fddfef6f6ffffffff7ff7fffffffff7f7fdff",
  "ddg21/6f6fff6g21/dffddg122/5cfcf6f6f6fffffff3fffbg19/2e6b6g31/aeff9fffffdg20/7ffff77g1",
  "0/57g10/77ff7ffddf5fffdg15/7ddf5f7fff7g13/dfffffdfffdf7g125/77g10/37g10/3ffbff7f7bg26/",
  "7fbbffffffffb7g18/bbg10/efffff6g21/7f7fbf7f7fff7ffb7g13/7fefff6f6f7g11/bfffaffffffbff6",
  "fef7ffff9ffffddffff7f7g25/1fff7f3ffbg14/7fffefeffbg14/efbb6fffffff0f9fffbffffffdffcfef",
  "ffefffffffbdff9g15/dfffbdbfdg17/cg21/9fcg13/8f3ffff4ffcf777f7ffffffffdff1fffffff97ffff",
  "9dff9f2cg16/7f7f5f6fbfffffffffeeffbf9fffcf9dff9fffffff4ffdfffefdg26/7fddff7ffffffeedg1",
  "5/eefff6feg15/dfcfffdffdff4fddfffeg26/dg20/effcg21/bbfffffffffeffdg11/9ffffbeffffffff4",
  "edff7f6feg25/5f7d5g19/7c6f4fefefeg11/5fcfefffffffffef6f6g109/773bfffffffff66fffffffffb",
  "7g10/3f7fffff7bffff2bg14/7e6fffff6g27/3fabffff7fffffefeg13/dg13/5fbfffffbg27/efeffffff",
  "fafffbfafafefdfffff8f4fffbffbffffffffeeffeg19/bffbffbffbffbebbeg14/effeg13/eefffffffbf",
  "fbffbg11/bg12/7g11/3ffffffff7fffffffbfff7ff7g22/bfffffffff7ff7ffffb7g10/bf"]

/-- Packed bitset 54 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask54 : Nat := sunMask% [
  "g41/bg59/bffffffffefffffeffeg65/eg17/eg14/efffff6g59/effffffbg10/eg19/bg117/eg32/bffff",
  "bbg27/bbg23/bbfffabg124/6feg51/6fefff6g148/7efefff6feg11/bg22/beg68/7g215/7g25/bfffffb",
  "g28/bbfffffffff7g18/bbg76/7g24/bg22/7g36/bg18/eg23/efffffffffbg113/7ffff6ffeff77g34/eg",
  "18/7fffffbg10/effffffffeg122/eg47/effeg21/bg10/eg14/bffffbeg15/eg52/e7feg33/6feg110/77",
  "g10/66g30/bfffffbg15/e6fffff7g29/abg12/eg29/bfffffbg29/eg17/eg29/eg35/eg17/eg112/bg29/",
  "bf"]

/-- Packed bitset 55 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask55 : Nat := sunMask% [
  "g89/bg11/bg17/eg59/eg50/7g60/bg10/eg14/bfffbg118/eg59/effffffbg29/bg118/7ffffef7g10/7g",
  "42/6feg152/7efefefefefffffffbfffbg55/eeg47/7g203/7g10/b7g18/7g29/bfffffffffb7g18/bg11/",
  "efffffeg29/7g23/efffff6g17/eg29/7g27/bfffffbg21/eg19/eg11/afbg13/efefffefffffffbfffbg1",
  "9/bg21/eg44/6fffff7g28/bfffffag35/eeg10/bg78/eg34/eg79/bg10/eg29/6efffffeg29/7g22/e7fe",
  "fffeg15/efefffffffffef7feg122/e6fffffffffbg19/7g22/e6fffff6g27/bfbg49/bg27/efffffffffa",
  "fffbfefefffffffffaf7g16/effeg25/bfffffbg18/effeg13/eeg10/bg118/"]

/-- Packed bitset 56 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask56 : Nat := sunMask% [
  "g41/bg59/bffffffffefffffeg107/7g43/dg36/dg10/dfffffbdg149/bffff9bffffdg15/effffffbbg16",
  "/9ffffffbffffb9g119/ddg27/7ffffffddg21/6fffff6g24/ddg123/dg19/bg21/7bg93/7ffffffffdg53",
  "/dg154/bfffffbg28/bbfffffffff7g18/bbg10/eg29/7fbg10/bg22/7g17/bffffffbg16/ddg41/bg23/b",
  "g16/bbg10/9g13/dg17/9g21/bg41/dg17/7ffff6g20/dg20/eg18/7fffffbg10/eg14/dg116/eg26/dg20",
  "/eg24/bbfffffffffeg14/9g15/edg35/ddg20/e6g19/dg15/6g113/7g35/7ffffffbffffabg16/6fffff7",
  "g29/abg160/bg85/bg46/bg17/bg11/bf"]

/-- Packed bitset 57 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask57 : Nat := sunMask% [
  "g41/bg47/bg11/bg17/eg104/7g66/bg29/bbg117/eg37/bg21/effffffbbg28/bbg148/7g29/6g154/7ff",
  "eg17/bg55/aeffbg56/7g202/bg19/7bg28/bbffffffffb7g18/bbg10/eg29/7fffff7g29/6g17/eg57/bf",
  "ffffbg53/afbg13/eg13/bfffbg19/bg66/6g20/bfffffffb7ffffbfffbfag19/7fffffbfffffffffeeg14",
  "/bg75/eg113/bbfffffffffeg124/efffeg133/bg11/bf7g29/7fffff7g27/bfbg13/eg73/eg17/eg41/bf",
  "ffffbfffffbfffeg14/eg16/eeg10/bg86/bg29/bf"]

/-- Packed bitset 58 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask58 : Nat := sunMask% [
  "ffffffffeg24/bffffebfbg33/bg10/effbffeffffffffbffeg11/7ffefe6ffeffffffff7g22/efffeg11/",
  "eg26/6ffefeg18/efffff77g17/bfbfffbfbg10/bfffffffffe7g11/3g10/eg14/bg122/efffffeg18/bff",
  "ffeag24/bfffeffffffbbg15/eeg10/ebbg117/77fffef7fefffffffb7ffbfffffffbf3fbg19/a66bffff6",
  "ffffffbg20/afffeg14/6ffeg14/7g10/b7g22/b7g22/bg11/afffefbeg11/6ffefef6feg10/bbfffbfbfa",
  "fabeg43/aeffbg44/7fbfffffffff7afeg11/eg10/befffefffffabg15/7efffffffefffbg118/7fffff77",
  "fffffffffb7fbg16/7bfffffbffffffffbg13/bbffffffffb7g18/bbg10/6fffffeg17/bfbfef2fffff7ff",
  "ffffbg16/6fffff2g17/eg11/7g10/effffff7g10/7g16/bfffffbg12/67faffe7g21/eeffefffffafaebg",
  "13/efefffefffffffbfffbfffbfbg25/eeffeg37/eeg11/eg16/bffbffffffffaefbffbffbffag11/aefbg",
  "11/bffffffffeeg10/ag47/e7eg22/7fffffeeg27/efffffeeg29/7ffffffbffff73bfffffbg28/3bfffff",
  "ffff7fffff7g28/eg23/eg47/efffffeg11/eg125/ee6fefffffffbffbffffbfffaf2befff7bbfaffbeg14",
  "/e6fffff2bg14/eeffefffffffbfbbg10/6fefff7g23/2fffff7fbfefffefffffffef6fbfffffffffbffff",
  "fffffefffbfefefefefffffef7g10/67feff67feg19/a63befffffffbffbeg14/e7ffffffbffffffffe6ff",
  "fff7ffffafffeg19/e6ffefffffffbg11/a6fbffbffbffafffefffffffb6g13/bfffffffff6g16/eefff"]

/-- Packed bitset 59 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask59 : Nat := sunMask% [
  "ffffffffeg77/effbffeg11/eg11/7ffffe6ffeffffffff7g65/6g29/77g59/3g10/eg137/efffffeg53/e",
  "g23/eeg10/ebg118/77fffef7g53/6g154/7ffffefefeg11/bg55/eeg251/7g10/b7g18/7g29/bffffffff",
  "fb7g18/bg11/efffffeg29/7g23/6fffff6g17/eg29/7g27/bfffffbg53/afbg15/efffefffffffbfffbg8",
  "6/eg34/bfffffag35/eeg10/bg78/eg34/eeg29/7g48/3g10/7fffff7g100/eg17/eg137/bg19/7fffbg19",
  "/7fffff3g27/bfbg11/7g37/bg41/bfffeg11/7g16/effeg31/bg18/eg16/eeg10/bg23/eeffefffffffbg",
  "17/bg42/eg16/eefff"]

/-- Packed bitset 60 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask60 : Nat := sunMask% [
  "ffffffffeg80/bffeg11/eg11/7g40/eg42/6ffffeg43/bfbfffffbg33/3g10/eg137/eg24/bfffffag28/",
  "eg23/eg11/ebg135/bg11/bfbfbg19/a66fffff6g27/eg126/7g20/bfffbfbfbfbg107/bg35/bg148/7g16",
  "/b7g18/7g15/bg13/bfffffffffb7g18/bg11/eg27/efefffff7g23/6fffff7g75/bfffffbg15/afff7g25",
  "/efffffffafbg35/bfbg25/eeffeg50/eg28/eeffffbfffffag11/beg22/eeg10/ag47/efeg22/7fffffeg",
  "28/effffffeg29/7g12/bg46/7fffff7g52/eg47/eg17/eg137/bg11/bfffffff7fbfbg19/7fffff7g27/b",
  "g13/7g29/afffff7fbfffffefffffffff6g11/bg13/bfffffeg20/67g27/aebfefffffffbg18/e7g15/e6f",
  "ffff7ffffag48/effffbg17/beg40/eefff"]

/-- Packed bitset 61 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask61 : Nat := sunMask% [
  "g41/bg33/bg13/bg11/bg17/eg37/efffeg129/3g25/bg122/eg59/effffffbbg28/bbg135/7g12/7g29/6",
  "g154/7g19/bffffffffbffbg44/beg47/7g11/7g30/efffffeg165/b7g18/7bg28/bbffffffffb7g18/bbg",
  "10/eg29/7fffff7g23/7fffff6g17/eg57/bfffffbg51/bfafbg13/eg13/bfffbg86/eg19/bffffffffbff",
  "bffbffbffag26/bffffffffeeg90/eg64/7g11/77bg34/3bfffffffff7g106/eg17/eg137/bg11/bg11/bg",
  "19/7fffff3g27/bfbg11/efeg73/efffffffefffffffffeg41/bg11/bfffeg14/eg16/eeg10/bg47/bffbf",
  "fbfffffbg26/bg31/"]

/-- Packed bitset 62 in the quad geo2r05pos z certificate. -/
noncomputable def certificateQuadGeo2R05PosZMask62 : Nat := sunMask% [
  "g41/bg44/effbffeffffffffbffeg11/7g17/7g22/efffeg38/6g67/bg22/3g25/bg122/eg30/bg28/efff",
  "ffffbg15/eg12/bbg135/7g42/6g46/6g17/7g10/bg47/bg17/beg11/6g19/bffffffffbffbg45/eg49/bg",
  "10/bg29/efffffbg29/bg135/b7fbg16/7bfffffbg22/bbffffffffb7g18/bbg10/6g35/7ffffffbg16/7f",
  "ffff3g40/eg17/7g16/bfffffbg18/eg23/effffffffbfaeg28/bfffbg73/eeg11/eg19/bg14/bffbffag2",
  "6/bffffffffeeg10/bg79/eg64/7g12/bbg45/7fffff7g256/bg11/bg31/7fffff7g27/bg13/6g29/bffff",
  "fffbg27/bfffffffffefffbg13/eg41/bfbfffffffffbg18/eg16/eeg10/bg50/bffbffbg29/bfffffffff",
  "7g17/efff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R05PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R05PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R05PosZMask2
private noncomputable def m5 : Nat := certificateQuadGeo2R05PosZMask3
private noncomputable def m6 : Nat := certificateQuadGeo2R05PosZMask4
private noncomputable def m7 : Nat := certificateQuadGeo2R05PosZMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R05PosZMask6
private noncomputable def m9 : Nat := certificateQuadGeo2R05PosZMask7
private noncomputable def m10 : Nat := certificateQuadGeo2R05PosZMask8
private noncomputable def m11 : Nat := certificateQuadGeo2R05PosZMask9
private noncomputable def m12 : Nat := certificateQuadGeo2R05PosZMask10
private noncomputable def m13 : Nat := certificateQuadGeo2R05PosZMask11
private noncomputable def m14 : Nat := certificateQuadGeo2R05PosZMask12
private noncomputable def m15 : Nat := (sunMask% ["g2592/"])
private noncomputable def m16 : Nat := (sunMask% ["g2592/"])
private noncomputable def m17 : Nat := certificateQuadGeo2R05PosZMask13
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := (sunMask% ["g2592/"])
private noncomputable def m20 : Nat := certificateQuadGeo2R05PosZMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R05PosZMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R05PosZMask16
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := (sunMask% ["g2592/"])
private noncomputable def m25 : Nat := certificateQuadGeo2R05PosZMask17
private noncomputable def m26 : Nat := certificateQuadGeo2R05PosZMask18
private noncomputable def m27 : Nat := certificateQuadGeo2R05PosZMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo2R05PosZMask20
private noncomputable def m28 : Nat := certificateQuadGeo2R05PosZMask21
private noncomputable def m29 : Nat := certificateQuadGeo2R05PosZMask22
private noncomputable def m30 : Nat := certificateQuadGeo2R05PosZMask23
private noncomputable def m31 : Nat := certificateQuadGeo2R05PosZMask24
private noncomputable def m32 : Nat := certificateQuadGeo2R05PosZMask25
private noncomputable def m33 : Nat := certificateQuadGeo2R05PosZMask26
private noncomputable def m34 : Nat := certificateQuadGeo2R05PosZMask27
private noncomputable def m35 : Nat := certificateQuadGeo2R05PosZMask28
private noncomputable def m36 : Nat := certificateQuadGeo2R05PosZMask29
private noncomputable def m37 : Nat := certificateQuadGeo2R05PosZMask30
private noncomputable def m38 : Nat := certificateQuadGeo2R05PosZMask31
private noncomputable def m39 : Nat := certificateQuadGeo2R05PosZMask32
private noncomputable def m40 : Nat := certificateQuadGeo2R05PosZMask33
private noncomputable def m41 : Nat := certificateQuadGeo2R05PosZMask34
private noncomputable def m42 : Nat := certificateQuadGeo2R05PosZMask35
private noncomputable def m43 : Nat := certificateQuadGeo2R05PosZMask36
private noncomputable def m44 : Nat := certificateQuadGeo2R05PosZMask37
private noncomputable def m45 : Nat := certificateQuadGeo2R05PosZMask38
private noncomputable def m46 : Nat := certificateQuadGeo2R05PosZMask39
private noncomputable def m47 : Nat := certificateQuadGeo2R05PosZMask40
private noncomputable def m48 : Nat := certificateQuadGeo2R05PosZMask41
private noncomputable def m48c0 : Nat := certificateQuadGeo2R05PosZMask42
private noncomputable def m49 : Nat := certificateQuadGeo2R05PosZMask43
private noncomputable def m50 : Nat := certificateQuadGeo2R05PosZMask44
private noncomputable def m51 : Nat := certificateQuadGeo2R05PosZMask45
private noncomputable def m52 : Nat := certificateQuadGeo2R05PosZMask46
private noncomputable def m53 : Nat := certificateQuadGeo2R05PosZMask47
private noncomputable def m54 : Nat := certificateQuadGeo2R05PosZMask48
private noncomputable def m55 : Nat := certificateQuadGeo2R05PosZMask49
private noncomputable def m56 : Nat := certificateQuadGeo2R05PosZMask50
private noncomputable def m57 : Nat := certificateQuadGeo2R05PosZMask51
private noncomputable def m58 : Nat := certificateQuadGeo2R05PosZMask52
private noncomputable def m59 : Nat := certificateQuadGeo2R05PosZMask53
private noncomputable def m60 : Nat := certificateQuadGeo2R05PosZMask54
private noncomputable def m61 : Nat := certificateQuadGeo2R05PosZMask55
private noncomputable def m62 : Nat := certificateQuadGeo2R05PosZMask56
private noncomputable def m63 : Nat := certificateQuadGeo2R05PosZMask57
private noncomputable def m64 : Nat := certificateQuadGeo2R05PosZMask58
private noncomputable def m65 : Nat := certificateQuadGeo2R05PosZMask59
private noncomputable def m66 : Nat := certificateQuadGeo2R05PosZMask60
private noncomputable def m67 : Nat := certificateQuadGeo2R05PosZMask61
private noncomputable def m68 : Nat := certificateQuadGeo2R05PosZMask62

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [30841, 25004, 22217, 167118, 39779, 30858, 77, 115035, 187322, 212, 167180, 126789, 76855,
    188720, 189690, 149840, 167695, 64983, 33639, 17193, 212454, 29200, 7107, 17258, 41054, 25248,
    87619, 25489, 77924, 227387, 34252, 222459, 124897, 28574, 29222, 42407, 66020, 86492, 170080,
    29472, 7242, 117546, 65098, 164181, 41139, 7721, 59866, 34500, 170154, 207346, 141826, 120641,
    59752, 18288, 59935, 7925, 81157, 69185, 8339, 51106, 73022, 211178, 155760, 18342, 96408,
    34336, 134132, 129340, 66129, 86228, 24313, 31999, 45019, 79876, 117777, 117728, 117802,
    164408, 162301, 80848, 45854, 178355, 117679, 38748, 69163, 81744, 207365, 52420, 102493,
    190026, 64232, 1688, 69454, 167930, 154624, 46574, 106038, 194503, 34684, 2308, 134322, 92244,
    52163, 179152, 9275, 18621, 81635, 41359, 17751, 79618, 78021, 190008, 18560, 73808, 45904,
    1762, 19189, 46624, 41266, 84695, 78709, 101719, 138114, 98955, 206468, 40667, 241011, 9337,
    145653, 8498, 81587, 151990, 92338, 163773, 121437, 134367, 53628, 52571, 90934, 9914, 205557,
    53673, 114425, 115420, 150050, 114519, 195528, 46934, 32555, 81882, 92877, 217110, 115426,
    164634, 99641, 173104, 18678, 10396, 187887, 135940, 157373, 60593, 170693, 214757, 234100,
    90791, 93411, 142029, 89941, 229464, 106808, 67057, 90164, 10689, 11771, 29901, 71369, 19888,
    238996, 88061, 26137, 192575, 82218, 20108, 32498, 175123, 164954, 114509, 26661, 118481,
    35753, 96560, 35765, 234085, 71498, 84983, 187963, 82333, 163402, 11230, 147691, 3242, 47044,
    217016, 42258, 66939, 81907, 35503, 113417, 23491, 66988, 2453, 67005, 233240, 136914, 87911,
    115597, 176891, 43693, 11938, 99657, 66566, 242815, 3927, 109026, 61890, 157085, 61915,
    172998, 61987, 101258, 217423, 185237, 52354, 251641, 65565, 23556, 35211, 157493, 62069,
    213074, 81184, 29260, 226600, 92655, 3736, 154762, 201748, 40084, 20236, 11934, 106050,
    185341, 180967, 157338, 39069, 146998, 34892, 134812, 138234, 114231, 113062, 82570, 39248,
    47254, 165100, 237059, 205595, 114610, 236680, 229824, 119406, 261632, 109630, 183821, 195656,
    79125, 214858, 243879, 62264, 117968, 152308, 261221, 220672, 190446, 254855, 71777, 260188,
    118595, 141440, 211037, 78519, 12501, 251419, 109792, 109816, 258869, 185584, 221513, 157644,
    136414, 242865, 195741, 130714, 125973, 137453, 231081, 177151, 181186, 248765, 90247, 251432,
    4633, 71894, 235562, 142734, 23631, 36233, 194349, 254900, 55347, 128072, 245880, 181293,
    254929, 245256, 130839, 91141, 159917, 251652, 157730, 36353, 148229, 263435, 165434, 83207,
    55528, 138867, 255696, 236773, 74785, 83297, 69854, 217692, 162475, 127036, 126158, 177298,
    88825, 232388, 233307, 86960, 254978, 152825, 138981, 77670, 160780, 157831, 144209, 255118,
    64826, 144240, 75484, 177700, 230711, 211701, 139507, 239045, 231519, 56821, 166109, 149617,
    242981, 56838, 239546, 252135, 75601, 168603, 253242, 56930, 72151, 148564, 132194, 153561,
    178882, 14975, 163222, 153605, 151427, 114865, 212271, 153653, 257837, 211784, 221182, 43215,
    43236, 150216, 174870, 255181, 260140, 33072, 218325, 210036, 176457, 232814, 123782, 198041,
    231990, 15302, 211909, 250137, 211924, 146152, 255196, 208318, 239746, 189383, 259228, 156084,
    195153, 231565, 166428, 75979, 172123, 209500, 259416, 37771, 175716, 118200, 238087, 226997,
    111671, 212947, 216992, 43322, 263445, 263463, 263487, 144790, 111753, 262880, 57721, 237194,
    245493, 219034, 136706, 218114, 253275, 144850]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [154352, 161795, 162650, 133387, 191842, 135706, 154379, 15917, 83806, 189035, 105300, 231611,
    70230, 21867, 199980, 85996, 253677, 256310, 222005, 223775, 178186, 242610, 235253, 196729,
    231655, 40742, 219066, 209098, 251831, 106344, 168711, 146375, 65755, 222030, 244020, 248946,
    126671, 135804, 22046, 124550, 250394, 166984, 91335, 27858, 22104, 255342, 222101, 242719,
    95764, 255359, 196852, 90658]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6798]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6798]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25022, 6826, 22277, 6812, 25039, 68776, 97493, 39827, 117520, 40757, 77904, 44165, 28401,
    33559, 419, 89676, 40280, 28437, 146628, 40862, 65777, 59153, 25136, 28455, 6930, 43428,
    25060, 44333, 17153, 42040, 29144, 65009, 167813, 187736, 78334, 22541, 24100, 59274, 173939,
    17095, 217310, 214728, 189645, 44397, 38553, 17087, 22806, 23159, 182970, 63854, 25433, 65175,
    29403, 72809, 84324, 87644, 90673, 525, 64041, 175803, 50830, 25286, 157203, 187682, 7949,
    22591, 78213, 146919, 193581, 189823, 198284, 98917, 40467, 95963, 118285, 70750, 137829,
    77122, 25951, 25339, 41037, 8429, 96266, 6998, 64264, 68425, 28630, 25376, 136728, 173992,
    7635, 125062, 168820, 121117, 183041, 154640, 45077, 7650, 76920, 127160, 141075, 102134,
    154605, 244150, 18487, 8526, 213222, 79933, 9249, 102870, 3445, 179555, 7962, 41128, 8439,
    18371, 23195, 25451, 141215, 78880, 117564, 179865, 92069, 32446, 136855, 192376, 197801,
    28536, 164479, 19809, 160379, 176664, 9836, 31314, 136910, 109127, 52824, 11421, 20348, 53070,
    180985, 185406, 141134, 1162, 7780, 71108, 44840, 50888, 18001, 125176, 127750, 146436, 38933,
    96191, 80927, 46850, 241799, 147658, 102544, 134754, 47071, 11294, 200971, 169514, 96718,
    24692, 46247, 212496, 3353, 211215, 43718, 130076, 136834, 71285, 187870, 135926, 122013,
    54075, 71307, 26297, 90126, 100863, 121620, 77116, 20482, 12227, 188016, 134987, 62296,
    255483, 165278, 228894, 177167, 150117, 194110, 254944, 103578, 203038, 162423, 227621,
    107478, 263492, 80376, 48802, 243164, 254426, 56911, 254587, 166210, 153643, 161559, 132500,
    260969, 107543, 108720, 100248, 94659, 15285, 100104, 126516, 262271, 226942, 124091, 186741,
    244471, 175737, 95190, 196511, 245867, 57762, 220136, 70210, 39692, 38175, 231773]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [70283, 39800, 158443, 25113, 23952, 77899, 29121, 28882, 44127, 187718, 7138, 59150, 59464,
    66273, 29465, 84411, 87398, 22615, 183036, 120840, 1786, 43474, 96062, 45273, 156608, 11118,
    46902, 79016, 73939, 190262, 29278, 96356, 169012, 165165, 5015]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [77899, 184555, 158443, 124860, 59250, 51337, 29465, 169960, 22358, 17051, 198258, 44293, 25082,
    24074, 120840, 60140, 8072, 189599, 86149, 38606, 66273, 203411, 70347, 180848, 41231, 22817,
    183036, 17742, 45273, 50641, 113036, 141265, 60795, 141843, 32419, 182378, 32241, 125725,
    169012, 12073, 22382, 59426, 31918, 1786, 1197, 64308, 113197, 60240, 89873, 214788, 121343,
    167984, 20114, 46902, 3163, 190262, 3389, 128987, 64525, 54120, 77477, 165165, 156004, 263214,
    204927, 5844, 197663, 41700, 194000, 243067, 161780, 250406]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38, 29121, 39800, 28369, 23952, 40413, 25113, 44127, 197483, 40501, 29465, 168885, 59358,
    168352, 22397, 63992, 44293, 198258, 18166, 163289, 40901, 187718, 28882, 66273, 18101, 50503,
    41231, 18092, 118246, 129441, 11118, 6956, 95876, 43474, 187383, 91783, 38971, 29986, 84841,
    138174, 3163, 73939, 125725, 200747, 165165, 138677, 155161, 5015, 263214, 189627, 216201]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [184555, 158443, 23952, 44127, 197483, 124860, 31250, 22397, 40501, 22358, 28882, 29465, 169960,
    6956, 50503, 18166, 102120, 66153, 168885, 25082, 59358, 120840, 24074, 86155, 167793, 113036,
    60140, 22382, 77950, 38606, 59988, 73113, 45273, 50641, 187383, 64108, 180250, 159004, 73939,
    59426, 59322, 87398, 95876, 41231, 22817, 60191, 43474, 196896, 115225, 129441, 92359, 167984,
    20114, 3117, 46902, 3163, 119749, 190262, 3389, 20288, 64525, 129700, 138677, 204927, 5999,
    41700, 216201, 195273, 208324, 161780]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [6826, 25039, 6812, 158443, 63904, 126891, 97493, 117520, 31250, 22382, 6883, 137407, 28401,
    33559, 6958, 146628, 40862, 40501, 124860, 59426, 17153, 44435, 59274, 22358, 17095, 184562,
    29465, 59358, 17087, 189647, 29407, 169960, 90903, 217310, 31918, 214728, 28483, 124893,
    50840, 203411, 150985, 71108, 18371, 125062, 145474, 84324, 87644, 124960, 22817, 7635,
    112337, 64041, 50641, 22591, 25433, 7780, 895, 41037, 60140, 31958, 1197, 45195, 73113, 17832,
    187682, 154605, 33675, 8072, 22806, 118285, 50720, 51078, 193583, 69041, 173686, 188326,
    152172, 95884, 120840, 25451, 196896, 25339, 141265, 198284, 149269, 40025, 197775, 151130,
    136779, 41231, 38606, 44840, 78880, 113036, 113197, 18487, 119980, 213222, 92069, 150032,
    109582, 159004, 121412, 69477, 51626, 196941, 54075, 60191, 18001, 146919, 115342, 115470,
    38933, 68608, 192376, 121343, 155137, 127610, 215965, 129545, 162761, 96191, 47359, 175950,
    20114, 9981, 46902, 3172, 79825, 3752, 82338, 3796, 128987, 34873, 11421, 53070, 62007,
    130097, 234127, 31090, 35671, 206000, 18204, 1786, 125113, 141843, 125176, 100181, 19789,
    39012, 109099, 167984, 176723, 119738, 46847, 221375, 77322, 11025, 46881, 61142, 115702,
    3163, 26675, 99035, 99582, 200971, 190262, 23515, 30119, 3389, 119905, 74332, 218627, 52277,
    179992, 187866, 43997, 64525, 135926, 68669, 26837, 117908, 187396, 54120, 185406, 125367,
    165057, 18770, 18801, 18816, 12044, 102605, 121620, 175992, 9580, 91317, 71670, 239721,
    121648, 141134, 77477, 91371, 142076, 227461, 12227, 130393, 255451, 82743, 236361, 188030,
    64629, 12463, 62310, 35990, 181079, 148086, 12618, 177079, 130641, 255483, 259729, 118020,
    232206, 103578, 237618, 218763, 178627, 243789, 261076, 240461, 256384, 227621, 83527, 202348,
    48802, 243164, 107510, 5844, 233563, 75672, 252740, 153643, 41700, 232576, 161559, 219877,
    171910, 188175, 114911, 132573, 255607, 57262, 195273, 161664, 126516, 243067, 175756, 245867,
    228735, 233101, 140072, 189170, 263508, 30702, 256729, 133487, 105529, 183115, 112143, 192068,
    124497, 22028, 30785, 255308, 43390, 254505, 124634, 135815, 28362]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [25022, 22277, 39831, 163976, 65777, 44165, 419, 25060, 28455, 167813, 17051, 29145, 24074,
    50739, 40280, 89676, 25082, 78213, 72809, 188783, 182970, 173939, 183036, 173992, 127160,
    25286, 6998, 44399, 51337, 70750, 136728, 17742, 98917, 51209, 40467, 7949, 38553, 23159,
    59989, 7399, 68442, 194725, 72984, 8429, 60240, 41204, 214788, 32419, 189599, 92209, 28437,
    86149, 29183, 101978, 68425, 65175, 141215, 18386, 128600, 184860, 71382, 8526, 32446, 45946,
    164479, 154640, 11109, 190219, 31463, 41128, 8439, 25376, 120870, 50830, 60795, 127750, 1905,
    136807, 136855, 129429, 179712, 142138, 160379, 96433, 173777, 96470, 77972, 77301, 47401,
    46854, 241799, 147658, 102544, 248445, 169514, 96718, 52824, 24692, 44030, 3445, 114604,
    71285, 20335, 122009, 20369, 99730, 82516, 99081, 220360, 255661, 165165, 162792, 177167,
    138960, 56911, 232860, 6135, 132500, 94659, 216191, 262257, 175737, 205910, 220136, 161780,
    228790, 231769, 159982]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [16804, 44104, 22277, 118213, 24060, 70714, 63825, 44165, 163976, 44286, 17051, 22397, 25060,
    63992, 38553, 68819, 50739, 17742, 108863, 81331, 201859, 28455, 25082, 7399, 50830, 194725,
    72984, 149886, 6998, 29183, 28070, 68442, 29668, 97932, 128600, 41204, 45946, 77331, 52824,
    3581, 25531, 101978, 23159, 7962, 8439, 31492, 70750, 59989, 60260, 81485, 84638, 84473,
    18386, 837, 29518, 77011, 119375, 127750, 32446, 24638, 201311, 173777, 96472, 92209, 26620,
    169514, 3303, 44030, 86759, 41326, 180920, 190219, 86016, 88231, 226451, 99081, 162792,
    177159, 190783, 100021, 107893, 132811, 175737, 27656, 33172, 133849, 196753]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [25022, 44127, 22277, 118213, 33543, 197483, 65777, 77904, 22397, 44333, 40280, 44165, 63992,
    168885, 25136, 455, 168820, 50888, 89676, 50503, 25060, 173992, 77950, 71052, 136728, 72809,
    108861, 64108, 70750, 60260, 127160, 182970, 18166, 7949, 42013, 86155, 31463, 25376, 65175,
    29184, 184595, 25286, 66153, 8429, 223876, 154648, 59153, 65009, 38553, 78213, 7962, 68337,
    157203, 187383, 182976, 32446, 24638, 32469, 31314, 52824, 129700, 22541, 101978, 41128,
    68425, 23195, 710, 180250, 164351, 136855, 164479, 160379, 77972, 241799, 3117, 147658,
    102544, 119749, 24692, 44030, 26769, 88185, 66607, 226451, 220360, 177167, 163014, 215047,
    13195, 161543, 226942, 161780, 16666]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16804, 44104, 25022, 22277, 118213, 70714, 63825, 68375, 17051, 25136, 22397, 44286, 22643,
    63992, 86155, 68819, 108863, 31415, 81331, 71052, 173992, 201859, 225596, 183038, 60260,
    65175, 50888, 203942, 187383, 41204, 119375, 149886, 134319, 45946, 46825, 79059, 3581, 78213,
    28070, 101978, 7182, 25376, 120715, 84638, 84473, 18386, 68442, 97932, 184860, 64194, 180250,
    32446, 24638, 182260, 32469, 173777, 96472, 92209, 77972, 119749, 86759, 228195, 88231,
    161543, 132811, 187268, 255906]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [16804, 44104, 79455, 22217, 22397, 63825, 31250, 28401, 63904, 115035, 6893, 126891, 137407,
    97495, 146630, 76855, 44286, 40243, 44469, 81331, 17212, 68819, 17051, 184562, 67997, 29467,
    17268, 126789, 50337, 137700, 137719, 203411, 124960, 44563, 200664, 34060, 90903, 7315,
    50922, 124893, 78298, 137693, 7721, 68442, 218956, 44632, 71108, 189791, 17932, 8245, 23242,
    51116, 18371, 69185, 8339, 60260, 45195, 87669, 81485, 18885, 95987, 128621, 18288, 72984,
    108863, 117614, 95884, 66020, 22861, 107589, 154605, 8329, 1786, 29222, 895, 66129, 50720,
    60013, 178337, 66066, 38733, 7200, 70347, 51078, 101978, 112337, 72902, 18204, 51095, 1166,
    33748, 84638, 41014, 164181, 68085, 120870, 38606, 1112, 84473, 137965, 79876, 184860, 115470,
    9655, 151130, 149886, 127763, 136824, 66354, 24621, 98010, 192376, 125586, 23400, 152172,
    85701, 198364, 170372, 145653, 19888, 47359, 9914, 167988, 26620, 184304, 121981, 71534,
    208850, 92847, 11732, 157493, 38876, 96932, 81668, 141843, 41204, 9640, 31685, 180115, 38656,
    1942, 2810, 200175, 212131, 119880, 107050, 158539, 146819, 150513, 136097, 73777, 24638,
    129584, 106038, 45946, 98258, 155137, 201311, 92292, 138398, 96472, 229807, 217424, 26099,
    29813, 46790, 149390, 96529, 46847, 142299, 11005, 10015, 46177, 20236, 41294, 200971, 42523,
    9464, 23515, 30108, 121989, 130056, 26227, 119905, 10283, 23549, 195084, 113502, 74124,
    147992, 122209, 169103, 82121, 129782, 206000, 125866, 51636, 206488, 213250, 119375, 2741,
    136807, 119862, 158518, 129833, 99351, 1998, 32198, 108891, 198873, 99433, 174627, 46574,
    140444, 198742, 19789, 46028, 206468, 196941, 81781, 251006, 176723, 109243, 65260, 20114,
    19343, 47069, 73935, 82379, 86759, 102922, 20388, 119051, 11550, 156637, 41326, 74053, 102929,
    107387, 109174, 176682, 107405, 212810, 96389, 32765, 112478, 96247, 134465, 175291, 79773,
    176798, 188326, 154638, 97593, 9805, 173777, 157314, 201789, 65525, 175980, 54203, 74080,
    121615, 9580, 10639, 3581, 32360, 74153, 140397, 117947, 257030, 27071, 232996, 181046,
    209625, 130393, 54689, 62207, 235722, 242822, 177079, 224318, 256175, 193828, 199095, 231081,
    193841, 228894, 36353, 243899, 185789, 193166, 138875, 245292, 255704, 171257, 248540, 251187,
    83297, 62437, 256384, 148362, 127050, 222148, 27257, 4982, 233337, 86986, 202348, 27332,
    236440, 93489, 20949, 55807, 251772, 234804, 68260, 258117, 171502, 48155, 236553, 169682,
    211414, 251998, 255732, 143616, 229557, 5355, 234191, 156907, 110791, 30357, 21458, 202501,
    211636, 144107, 75414, 128223, 48654, 177586, 80289, 14586, 111254, 258366, 131900, 148489,
    255118, 188130, 48825, 14846, 246680, 235084, 153643, 150786, 15111, 212271, 224935, 161559,
    123676, 114887, 129149, 213874, 15199, 153704, 212687, 117413, 262849, 75819, 241363, 132762,
    140874, 75902, 217069, 153986, 117450, 126538, 247175, 260310, 156121, 6505, 118200, 263530,
    27656, 33172, 27672, 261571, 49480, 154228, 76102, 141726, 85431, 172233, 220574, 255774,
    161772, 160197, 21747, 166698, 58086, 196656, 180502, 23845, 158260, 98717, 182061, 16174,
    255815, 245777, 223396, 133536, 220735, 237500, 146269, 263539, 173894, 89191, 126630, 150262,
    220749, 16521, 206845, 133766, 172588, 236183, 22028, 105663, 237041, 187207, 22046, 58772,
    250757, 149149, 162133, 43390, 208673, 67900, 145376, 90616, 90637, 90853, 253697, 95711,
    247313, 255860, 242235, 105782, 238335]
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private noncomputable def c15 : List Nat := [6798]
private theorem eq15 : m14 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [6798]
private theorem eq16 : m14 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [30841, 167118, 6826, 25004, 118213, 39779, 24060, 117520, 22382, 158443, 59369, 7107, 63992,
    17193, 189690, 192214, 189647, 70714, 59274, 68375, 7063, 127342, 59237, 44221, 225596, 40501,
    149840, 22591, 29407, 50641, 59752, 201859, 150985, 59426, 44435, 29208, 50888, 587, 31440,
    124897, 97932, 60140, 31958, 22724, 7242, 86228, 162777, 113036, 97973, 31918, 60191, 120767,
    125113, 120715, 73022, 25339, 18975, 194469, 190026, 118285, 7780, 188667, 193583, 41069,
    69163, 77011, 45861, 134319, 91352, 18621, 35669, 28070, 41231, 22817, 19685, 19705, 68608,
    8877, 194503, 195347, 179152, 183544, 159004, 69477, 32469, 78057, 77331, 3796, 79069, 39065,
    130097, 214757, 42097, 47623, 23603, 103001, 28574, 41139, 129332, 96408, 18386, 146919,
    125180, 64194, 60451, 92069, 150931, 141928, 100181, 53543, 19209, 52163, 182260, 214813,
    61052, 84695, 78709, 203447, 127610, 92338, 163773, 129545, 92209, 238996, 19966, 3242,
    160439, 81907, 23491, 43693, 74332, 217423, 125367, 65565, 106793, 243715, 18770, 102605,
    175992, 86016, 88231, 100549, 239721, 77116, 11771, 81119, 96925, 84770, 134886, 74486, 4435,
    157644, 136414, 223691, 55528, 74758, 162475, 252597, 237671, 83527, 128685, 144240, 75484,
    209747, 100021, 41700, 219877, 144324, 107893, 132811, 196369, 57502, 124174, 166520, 33232,
    89009, 192068, 220229, 124497, 30785, 76564, 38288, 192131, 133983, 244038]
private theorem eq17 : m14 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [6798]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [6798]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [16847, 77888, 6812, 22277, 22469, 38543, 22643, 212, 207336, 135897, 7399, 124860, 22806,
    173992, 196879, 179844, 173706, 187322, 188720, 7182, 203942, 43523, 162293, 31415, 50494,
    44840, 73113, 187759, 28091, 187383, 170154, 41037, 125401, 183038, 43474, 31492, 91863,
    17621, 29472, 65175, 91687, 17751, 78880, 120641, 155760, 40025, 64232, 38933, 32446, 65236,
    41266, 53628, 77972, 106745, 42258, 99582, 66939, 190262, 60578, 18816, 89941, 29742, 157515,
    237059, 52387, 12618, 242865, 263435, 177298, 88825, 227621, 76555, 196807]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [16847, 63758, 27925, 77888, 44131, 193028, 39808, 33588, 22643, 59471, 179844, 137409, 28617,
    207336, 31415, 30862, 7182, 50739, 203942, 80775, 78734, 59989, 73113, 18063, 28091, 167862,
    72940, 187383, 120641, 223887, 86368, 46317, 130247, 95963, 96043, 91687, 78884, 187759,
    84821, 29668, 78428, 129520, 8540, 65236, 80878, 23416, 106745, 47424, 99582, 53839, 29742,
    125401, 35718, 93132, 259981, 88716, 62501, 227621, 177374, 62858, 219804, 48997, 90599]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [30841, 63758, 16847, 27925, 77888, 30862, 44131, 24060, 117520, 22382, 29346, 225596, 167157,
    39808, 28164, 16992, 193028, 44435, 196879, 158463, 68375, 17280, 59274, 40501, 189647, 78734,
    59471, 22643, 17448, 28617, 33588, 127342, 59237, 50739, 169334, 31856, 25644, 81397, 29407,
    7063, 212454, 42040, 30910, 31415, 187759, 238663, 187383, 78213, 28070, 96043, 79713, 59989,
    65844, 42412, 167862, 43946, 72940, 80775, 119194, 70330, 129332, 18063, 78884, 28091, 162777,
    113036, 59887, 77011, 19649, 46317, 3635, 41231, 173983, 22940, 78632, 73105, 120831, 223887,
    86285, 86368, 121136, 78396, 68608, 65436, 134319, 80878, 64442, 195347, 61052, 121381, 91352,
    203447, 183243, 140483, 164725, 81907, 146982, 114322, 26808, 146998, 3622, 130247, 22591,
    7956, 41007, 125113, 31354, 91863, 188667, 77125, 29668, 125180, 164351, 183040, 19705,
    100181, 8540, 194503, 19209, 201332, 173750, 23416, 207212, 102705, 96173, 80901, 101016,
    129545, 70393, 47424, 11029, 53796, 106050, 53839, 88109, 42673, 79069, 214739, 174075,
    147414, 74332, 181001, 224407, 125811, 121035, 11567, 93357, 53256, 54535, 93386, 112568,
    66607, 42097, 170562, 108074, 81119, 53477, 35718, 93132, 255949, 134886, 220665, 259981,
    4435, 136414, 165400, 254965, 159639, 244160, 88716, 210971, 13341, 36617, 252597, 83527,
    177374, 255544, 101878, 250234, 219804, 224919, 236144, 48997, 219877, 6171, 184364, 233958,
    205098, 41782, 196369, 124174, 254609, 124184, 234294, 95397, 261828, 182885, 208542, 76751,
    85597, 80660]
private theorem eq22 : m14 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [6798]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [6798]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [25004, 63992, 137409, 17311, 33967, 192214, 70714, 7107, 179844, 118213, 179024, 38512, 2673,
    203942, 95963, 60191, 98981, 18386, 207336, 31918, 120767, 120715, 193583, 59752, 190026,
    65236, 119749, 145580, 193269, 29183, 91687, 60335, 86163, 7919, 41069, 60140, 129520, 193485,
    38825, 96282, 219186, 163773, 115501, 32259, 41479, 35053, 136922, 18729, 203732, 198843,
    47623, 130756, 227623, 62813, 80437, 41700, 49123, 181816, 225234, 253817, 126616]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [126870, 63992, 17311, 33967, 30920, 28554, 70920, 118213, 38512, 16888, 576, 77003, 120715,
    34493, 73103, 44266, 2673, 128600, 158443, 33601, 1337, 44913, 65236, 89847, 193269, 1211,
    18337, 44859, 91687, 60335, 86163, 7919, 43506, 115158, 89757, 129520, 38825, 96282, 19831,
    115501, 81892, 41479, 145580, 10181, 54449, 155865, 18729, 108564, 234490, 10583, 47623,
    103230, 130752, 80437, 117271, 181816, 124011, 154082, 111653, 124135, 139918, 253817, 188549,
    214202, 237558, 208729]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [22277, 6826, 30858, 22397, 59123, 79455, 117520, 101, 29350, 187322, 77904, 25136, 77950,
    59322, 44145, 192214, 38543, 40501, 22643, 50503, 217296, 41999, 168885, 31268, 17095, 59274,
    17087, 70690, 22806, 29208, 86155, 42040, 150, 29386, 59358, 22358, 44399, 40243, 31918,
    17193, 33639, 1166, 71052, 45195, 45156, 91721, 234028, 50605, 95963, 118285, 24151, 17448,
    77924, 173992, 45259, 129291, 201257, 201859, 69029, 76920, 25209, 71033, 134177, 91543, 565,
    60303, 50888, 525, 120552, 95914, 141251, 95876, 18901, 64041, 118697, 22768, 78213, 60191,
    86492, 159085, 7725, 237582, 129387, 80758, 60175, 125062, 17751, 155685, 29472, 65175, 18001,
    134128, 17832, 117564, 65878, 69041, 60111, 744, 28716, 51406, 18166, 126841, 146919, 118246,
    187383, 64147, 155774, 89730, 22817, 25339, 97973, 60140, 117610, 44735, 18305, 68425, 134107,
    64098, 211157, 41359, 18204, 197775, 24638, 86526, 149269, 38912, 81744, 115470, 180250,
    38933, 79790, 179865, 136824, 66354, 203969, 154624, 154684, 127839, 99362, 28536, 195517,
    98027, 109582, 79590, 42218, 180827, 173049, 215965, 40667, 9805, 79727, 51906, 108901, 69163,
    86385, 189909, 71242, 60431, 107048, 24593, 113615, 2972, 2240, 92069, 32446, 136855, 151868,
    193485, 1748, 32034, 109069, 219092, 160406, 52617, 86683, 214413, 117871, 3117, 31314, 26712,
    84979, 211215, 79618, 52402, 26420, 61432, 138014, 129866, 125495, 141919, 121878, 192376,
    163759, 187923, 145653, 9836, 25684, 79996, 141405, 167953, 77972, 172936, 33790, 113218,
    73836, 115004, 146685, 26675, 147658, 183269, 66883, 192429, 114519, 80984, 175208, 102827,
    11865, 147785, 73872, 92720, 105906, 2428, 121981, 182333, 196883, 30104, 54484, 43685, 74022,
    53943, 147704, 93289, 99641, 66558, 187866, 43997, 26278, 209589, 218410, 201919, 129700,
    159602, 147816, 138234, 26912, 152101, 71670, 64577, 3581, 88280, 10704, 10728, 41608, 251782,
    86803, 213084, 10826, 99351, 170219, 25764, 34722, 163365, 65417, 9734, 107223, 26115, 29813,
    20108, 9981, 11007, 11025, 32300, 26161, 46934, 138510, 74244, 70409, 66475, 215866, 119749,
    11934, 53796, 81905, 200971, 92427, 28976, 26769, 43696, 64525, 11411, 54034, 122013, 53070,
    54075, 61997, 180985, 10442, 147979, 125802, 112530, 127176, 65525, 60593, 115654, 234678,
    90130, 212423, 89941, 99505, 113936, 31090, 82522, 122370, 169103, 38876, 62069, 47254, 84770,
    52387, 26999, 28923, 19966, 77322, 224420, 3163, 82338, 217110, 43983, 34873, 84741, 185346,
    185203, 31076, 35647, 142029, 53307, 87476, 77116, 23603, 241241, 82662, 152186, 27052,
    221454, 206525, 103129, 253172, 86818, 254716, 217528, 82714, 152266, 185527, 192686, 157612,
    12425, 145751, 232298, 74667, 145760, 77578, 251419, 185584, 177077, 82916, 190517, 114675,
    193285, 150592, 197027, 209922, 229304, 68691, 137007, 263418, 222357, 215047, 190632, 142783,
    185721, 245256, 235676, 254965, 55456, 206530, 110102, 263559, 138856, 122617, 128107, 13195,
    83332, 258936, 187459, 88749, 55595, 227621, 194380, 227644, 116446, 243469, 226367, 222482,
    235573, 13743, 147349, 140676, 216381, 222499, 119608, 247871, 213600, 173271, 114744, 197870,
    143347, 131216, 224490, 55814, 158678, 182627, 48060, 236020, 239321, 119491, 245654, 75162,
    241628, 108635, 56057, 113538, 48170, 240525, 262804, 236451, 158015, 255732, 186198, 143690,
    155562, 186306, 237908, 117018, 244382, 173810, 225942, 131854, 131900, 244579, 150688]
private theorem eq27c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [150711, 139487, 171789, 230711, 117106, 154883, 239045, 48802, 63013, 48869, 48882, 254587,
    37394, 29056, 111394, 104509, 5999, 153643, 161543, 123728, 21545, 114948, 219916, 132549,
    94659, 168229, 112812, 57262, 216201, 33098, 107009, 139692, 257392, 202703, 225401, 228678,
    15446, 214654, 196369, 223294, 212947, 226076, 260875, 191686, 132987, 135597, 233788, 76093,
    154257, 261418, 241739, 247227, 57721, 243130, 133195, 76137, 236606, 255774, 57762, 203303,
    159353, 220136, 140934, 155039, 158236, 176164, 186930, 105323, 256729, 87208, 262823, 161867,
    111818, 202839, 214174, 24944, 16131, 186994, 252230, 159720, 221208, 76391, 203656, 58144,
    163916, 161876, 218235, 95566, 235823, 222007, 215741, 58450, 38200, 89353, 159392, 24963,
    172588, 201554, 133865, 172640, 256216, 16666, 87598, 222107, 126767, 76786, 95738, 187268,
    151488, 50271]
private theorem eq27c450 : m27c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [167720, 38, 25022, 167118, 6812, 68776, 33543, 25039, 44127, 107142, 39827, 28401, 97493,
    23991, 44333, 33559, 44165, 63858, 120537, 63992, 17153, 17258, 167180, 173939, 134062,
    168352, 6930, 28500, 6956, 146640, 30881, 89676, 22591, 43428, 101928, 28882, 252, 38510,
    39859, 167793, 170080, 31902, 29184, 200671, 90673, 193212, 28483, 33699, 84324, 198258,
    41242, 24552, 198284, 137829, 44563, 196896, 45077, 41128, 43474, 25376, 72435, 173959, 59810,
    189849, 135897, 42407, 136728, 182970, 227387, 18092, 710, 193581, 34500, 157203, 114923,
    129441, 23159, 71108, 59988, 170077, 44840, 23187, 168820, 18101, 65098, 103025, 1688, 34684,
    39033, 53574, 114509, 114425, 136910, 25433, 189719, 7956, 59638, 7780, 45019, 18342, 84614,
    18371, 25451, 86228, 125176, 146436, 107098, 217098, 178409, 114451, 98010, 26044, 70885,
    96191, 179467, 73419, 138174, 3054, 54372, 46881, 52824, 9489, 20348, 35559, 60223, 45273,
    96225, 78880, 190026, 147576, 198076, 107237, 125512, 2126, 115214, 138324, 115225, 45854,
    194503, 29986, 99448, 97595, 122312, 134503, 235509, 241011, 92359, 98288, 192399, 80927,
    81184, 66827, 80020, 26137, 9914, 20114, 149398, 11118, 72505, 28254, 213055, 47071, 42258,
    11294, 168055, 24692, 66988, 90022, 52907, 39093, 34892, 190326, 20369, 71317, 114608, 200747,
    88342, 243879, 152366, 227517, 232819, 177167, 201375, 55701, 261299, 262505, 218786, 116514,
    27332, 13767, 139123, 119716, 102022, 224154, 56039, 244949, 93780, 163520, 13992, 199346,
    216941, 189627, 56838, 254426, 75601, 150780, 132349, 153653, 132502, 255181, 206690, 199798,
    245867, 218114, 196628, 205403, 168711]
private theorem eq28 : m27 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [39800, 23952, 28369, 39779, 77, 115035, 16978, 25113, 419, 167127, 176241, 41110, 131, 70582,
    118213, 70742, 212, 72661, 198059, 187718, 211178, 183, 41139, 119805, 168405, 19888, 41231,
    61270, 164183, 65933, 59866, 8018, 31561, 1554, 157415, 129995, 175841, 7242, 72681, 136050,
    66644, 18416, 60876, 70876, 69454, 160379, 121370, 40069, 61643, 42501, 66566, 3993, 130511,
    207523, 168152, 236383, 241948, 166109, 37388, 108720, 196511]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [23952, 28369, 77, 22382, 39779, 115035, 176241, 25004, 76855, 184555, 70582, 169960, 70742,
    42018, 211178, 146628, 31250, 212, 164183, 87644, 73022, 59866, 119805, 78680, 19888, 38606,
    41139, 7242, 22861, 7925, 19608, 85693, 164351, 204009, 159004, 167984, 71498, 44435, 41231,
    64264, 127160, 18487, 40025, 69454, 217131, 129896, 197801, 160379, 121368, 10927, 69289,
    65260, 61643, 46902, 11938, 66566, 62007, 188030, 168152, 236383, 256287, 5356, 166109,
    161795, 135706]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [187297, 39800, 23952, 64943, 28369, 22691, 77, 16978, 172721, 41110, 118213, 72661, 70742,
    198059, 187718, 131, 72897, 168405, 22292, 44468, 18894, 175841, 8018, 157415, 52034, 40069,
    129995, 183573, 114164, 59399, 61270, 59983, 7629, 65933, 7182, 7242, 120831, 22861, 102134,
    31561, 149320, 60876, 10862, 70876, 127487, 121370, 182392, 101073, 99538, 212323, 220620,
    61643, 11100, 185140, 3993, 168152, 236383, 213697, 37388, 243186]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [187297, 64943, 39779, 33946, 131, 118213, 22691, 172721, 158481, 8072, 18352, 30950, 196877,
    72897, 87601, 78680, 168405, 38606, 91830, 120831, 22861, 34060, 85693, 1554, 52034, 167984,
    129995, 53846, 183573, 146941, 114164, 59399, 61270, 31800, 34493, 40025, 1597, 10862, 70876,
    150931, 45930, 45475, 159004, 101073, 220620, 69289, 61643, 9452, 183292, 11100, 197808,
    164791, 20196, 180129, 113925, 207523, 256167, 209341, 257700, 190877, 119083, 256287, 242470,
    143553, 5356, 100937]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25022, 6812, 167118, 22382, 187297, 30865, 33543, 33946, 25004, 118213, 39779, 6883, 28401,
    137407, 97493, 31190, 59426, 43921, 134062, 63992, 17153, 146630, 44435, 17051, 120537,
    180711, 38510, 31250, 25367, 7107, 22591, 42013, 455, 31463, 84324, 25376, 59399, 7780,
    125113, 25451, 140308, 147538, 70973, 71015, 72859, 227387, 34441, 792, 76879, 24552, 193583,
    78680, 59752, 28574, 164183, 7182, 44840, 173959, 28091, 66155, 167242, 7093, 78880, 22861,
    44563, 73022, 101685, 17691, 120641, 41037, 8072, 129520, 38606, 24313, 28656, 51078, 119805,
    65098, 19612, 1688, 60461, 68608, 135897, 25433, 18371, 120715, 40025, 64232, 98010, 45854,
    19209, 101073, 185110, 93053, 41231, 91830, 125180, 190026, 107098, 200175, 8769, 176711,
    138324, 204009, 150931, 129896, 121304, 97595, 69477, 32469, 235509, 180285, 10927, 129637,
    69289, 196941, 119899, 26137, 167984, 73605, 149398, 46881, 54403, 157314, 99582, 79059,
    126970, 11536, 200245, 130097, 228195, 176291, 86797, 53420, 136382, 125401, 157513, 77477,
    20480, 223876, 9167, 2104, 2126, 134248, 170228, 194503, 52163, 61052, 159004, 241011, 98288,
    9354, 26099, 65260, 20114, 222414, 114425, 96560, 185140, 99035, 42258, 74288, 3389, 39069,
    74332, 237275, 90091, 201789, 185237, 198918, 18801, 114231, 113062, 32360, 35245, 141130,
    188030, 256175, 255483, 157644, 195774, 167430, 160684, 209341, 103578, 237618, 157730,
    222780, 126158, 252605, 237671, 260792, 83527, 202348, 207789, 262505, 218786, 27332, 236440,
    143386, 48041, 256287, 239368, 56039, 186244, 30357, 226705, 62727, 237885, 14477, 263488,
    206915, 75601, 253240, 189166, 243538, 173337, 75672, 41700, 153653, 171910, 234430, 262863,
    241363, 154082, 258018, 87026, 95190, 205403, 40742, 106344, 220229, 22028, 30785, 16651,
    255342, 244038, 196854]
private theorem eq33 : m27 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [30841, 167720, 64943, 25039, 107142, 33559, 22217, 44127, 77, 115035, 124860, 28882, 158443,
    78203, 63858, 65777, 76855, 167793, 29407, 150985, 50641, 29465, 169960, 28483, 22865, 141075,
    146640, 23159, 41128, 87601, 157203, 211178, 146436, 129441, 34684, 96191, 52824, 212, 45077,
    137829, 45273, 18101, 182976, 79876, 18487, 136779, 121368, 121437, 66827, 138174, 46902,
    47071, 176891, 52907, 11938, 11455, 20348, 165057, 19526, 121620, 175992, 42097, 130641,
    242865, 177167, 148229, 202270, 137197, 166109, 75650, 37466, 212271, 232576, 199798, 218114,
    169315, 262758, 124550]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [30841, 16847, 63825, 22217, 107142, 158443, 127342, 196879, 7063, 76855, 29407, 44286, 225596,
    169960, 18342, 150985, 28070, 50641, 68442, 41069, 420, 68375, 60260, 84473, 124897, 126789,
    167838, 95974, 91687, 203411, 86228, 119375, 64194, 188326, 45946, 96191, 178468, 135940,
    176682, 184562, 1786, 188667, 7242, 113036, 79876, 18975, 136805, 134319, 182260, 91352,
    206468, 47359, 106745, 164954, 46902, 176891, 52907, 86759, 85034, 190117, 102922, 119051,
    165057, 42097, 29742, 258084, 242865, 130839, 178627, 250498, 103662, 243166, 37466, 212271,
    232576, 132811, 156424, 259088, 206845, 202993]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [167720, 38, 64943, 44127, 107142, 17419, 63858, 420, 252, 23991, 28500, 196877, 25166, 33588,
    39859, 167793, 28882, 44333, 114164, 198059, 28483, 22459, 23159, 59988, 158481, 157203,
    164247, 201285, 69128, 146640, 193212, 45077, 41242, 97540, 137829, 87601, 182976, 198076,
    125512, 129441, 138174, 11100, 146941, 7956, 168820, 120831, 91687, 45273, 34493, 18101,
    114923, 18476, 1554, 217098, 1597, 114451, 45930, 45475, 96191, 92359, 192399, 179371, 220620,
    46162, 9452, 114509, 47069, 170585, 9517, 52907, 118544, 32306, 175702, 11455, 69806, 190877,
    116514, 13767, 119716, 224146, 143553, 5356, 93848, 150724, 189627, 199798, 259088]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [30841, 38, 167720, 16847, 64943, 63825, 107142, 23991, 28502, 50716, 167793, 25166, 126789,
    252, 33588, 50641, 87601, 157203, 196877, 420, 151021, 167838, 146640, 95974, 188640, 97540,
    68995, 113036, 69128, 188327, 146941, 7165, 7748, 101976, 50541, 168820, 91687, 34493, 18101,
    164320, 160392, 92185, 134319, 46162, 138174, 47069, 86759, 178468, 190117, 135940, 185602,
    150724, 259092, 169315]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [167720, 38, 25022, 39800, 6812, 187297, 64943, 33946, 33543, 107142, 118213, 44127, 97495, 131,
    252, 101928, 38510, 30881, 28882, 44468, 6930, 135897, 17419, 168352, 196877, 22691, 193212,
    43921, 23991, 28500, 17112, 6956, 63858, 59306, 63992, 17153, 455, 50367, 146640, 167793,
    172721, 22591, 7439, 69128, 25376, 39859, 169342, 31250, 33588, 22459, 43428, 198059, 140304,
    30950, 183, 28572, 158481, 68995, 157203, 198258, 114164, 61270, 18371, 25449, 87601, 101685,
    168405, 112940, 41110, 59988, 41242, 84614, 170077, 168820, 72897, 18101, 64326, 167242,
    198284, 170200, 59399, 45077, 41128, 43474, 23195, 31800, 51412, 114923, 120700, 125512,
    114451, 1688, 52034, 129441, 212323, 25433, 7956, 44840, 137829, 22861, 34493, 189849, 65201,
    26414, 85693, 1554, 107098, 1597, 19008, 10862, 8800, 18559, 45930, 29986, 73217, 84841,
    127487, 45475, 101073, 70885, 241011, 51617, 129995, 61643, 149398, 54372, 164791, 20196,
    170585, 53846, 9479, 90022, 197789, 1007, 59638, 45019, 120831, 45273, 19608, 18416, 223876,
    9030, 125430, 115281, 18476, 115278, 1532, 25985, 2804, 107237, 2104, 70876, 64232, 122312,
    101066, 96433, 69477, 179238, 92359, 80927, 81184, 220620, 69289, 179461, 26137, 185110, 9452,
    3054, 11100, 11118, 102782, 197808, 187455, 213055, 189263, 47069, 42258, 3289, 46252, 234663,
    35071, 172964, 10290, 39093, 54504, 217379, 52315, 183573, 125754, 146941, 218384, 71317,
    88553, 167430, 245241, 55701, 190877, 106922, 119083, 93622, 213697, 256273, 199320, 177420,
    56039, 234804, 232042, 36980, 5356, 199346, 137181, 150724, 189627, 210887, 98067, 153653,
    133229, 205929, 253826, 262370, 145113]
private theorem eq38 : m27 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [167118, 68776, 28369, 33559, 16978, 72661, 167125, 44165, 120537, 89676, 7126, 173939, 175841,
    34500, 8018, 28401, 63885, 7242, 24552, 84324, 187718, 51429, 192399, 183038, 189719, 23159,
    7629, 188666, 227387, 102134, 209179, 172770, 79876, 169042, 157415, 60876, 42604, 34684,
    97595, 182392, 73419, 47401, 114509, 26661, 46881, 168055, 52824, 34892, 98214, 52292, 190326,
    262505, 116514, 27332, 93780, 163520, 13992, 75601, 150780, 243186, 206690]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 7, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [167118, 68776, 25004, 30865, 16978, 44165, 420, 134062, 120537, 78309, 170080, 173939, 8018,
    28401, 44231, 89666, 42013, 7165, 38606, 38618, 91830, 24552, 84324, 78680, 192399, 190326,
    7093, 189719, 23159, 91687, 200671, 44563, 51078, 34500, 172770, 151021, 79876, 40025, 23327,
    235509, 190169, 73419, 183292, 46881, 145610, 202169, 262505, 116514, 27332, 102022, 242470,
    244949, 163520, 13992, 186464, 75601, 263572]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 5, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [16840, 68776, 30865, 16978, 44165, 167125, 420, 43415, 72816, 120537, 78309, 170080, 17279,
    7126, 173939, 17558, 51429, 8018, 63885, 44231, 7165, 38618, 44579, 68024, 34500, 190326,
    158432, 189719, 23159, 188666, 60306, 91687, 209183, 172770, 79876, 157415, 217098, 60876,
    184491, 2126, 42604, 138374, 235509, 190169, 47401, 26661, 96589, 93253, 99619, 145610,
    202169, 165231, 116514, 163520, 13992, 186464, 49947, 263572, 178175]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 7, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25004, 30865, 78309, 167125, 420, 107180, 137407, 42013, 17279, 38618, 24552, 44231, 7165,
    38606, 91838, 51078, 18271, 42604, 179371, 96589, 3766, 190326, 7093, 188666, 60306, 91687,
    209179, 78680, 172770, 151021, 160392, 157415, 138374, 46748, 26099, 196941, 134727, 183292,
    54403, 30064, 93253, 145610, 202169, 165231, 207789, 185954, 186464, 230148, 37905, 49947,
    263572, 178175]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 5, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [167720, 38, 187297, 30865, 64943, 33946, 6812, 33543, 25004, 118213, 221315, 107142, 252,
    78309, 33588, 137407, 97495, 6934, 420, 25166, 196877, 38510, 23991, 22436, 193212, 134062,
    28500, 126789, 44231, 42013, 59306, 43921, 146640, 59426, 63992, 167793, 119015, 39859,
    169342, 87601, 101685, 198059, 72859, 51300, 59399, 158481, 24552, 68995, 30910, 31250,
    114164, 69128, 72435, 106384, 151021, 201285, 183, 7165, 28572, 7956, 125113, 168820, 51078,
    157203, 78680, 65098, 73024, 455, 43428, 7748, 80704, 38618, 59988, 188640, 22861, 17691,
    7093, 95974, 38606, 50541, 136728, 50879, 91838, 97540, 44840, 59831, 91687, 78880, 185110,
    46162, 93253, 25376, 120715, 34493, 18101, 78396, 25985, 1597, 8769, 23311, 125512, 138324,
    188327, 52034, 92185, 45930, 84841, 127483, 34776, 18602, 45475, 121381, 101073, 114377,
    46748, 98288, 179371, 119899, 167984, 20022, 20071, 138174, 9452, 192602, 32528, 46252, 3825,
    146941, 43474, 17621, 120831, 45273, 61328, 18476, 40025, 125180, 51681, 115278, 1532, 160392,
    1554, 10862, 170296, 2104, 114451, 2139, 176711, 60461, 170228, 121304, 129441, 19209, 138374,
    91356, 201311, 179238, 180285, 138142, 61080, 220620, 26099, 69289, 179461, 196941, 9921,
    182403, 190169, 107068, 3736, 183292, 197808, 114425, 3221, 81858, 30064, 11226, 157314,
    47069, 20196, 212497, 11321, 234663, 3389, 90022, 9517, 172964, 157351, 147960, 234850,
    115600, 10290, 113878, 197789, 159089, 90091, 145610, 136396, 202169, 188058, 245241, 209341,
    55701, 106922, 207789, 100568, 236440, 119716, 205842, 219634, 201383, 143330, 237755, 93622,
    256273, 242470, 199320, 143553, 5356, 75480, 229089, 206915, 150724, 186464, 63004, 166157,
    210887, 21566, 49410, 95104, 207181, 262490, 160197, 58078, 58086, 238204, 49947, 262370,
    247660, 49972, 252381, 263572, 178175, 249389, 169315]
private theorem eq43 : m27 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 1, 4) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [167118, 25022, 44127, 22691, 101928, 120537, 31190, 17419, 140304, 63858, 18352, 28882, 17153,
    61270, 168352, 22591, 72897, 64326, 168405, 114923, 149398, 22459, 25451, 26414, 241011,
    51617, 129995, 190326, 50367, 45077, 25433, 7780, 41242, 170077, 18371, 137829, 34060, 31800,
    18416, 9030, 115281, 19008, 178409, 64232, 1688, 129520, 45854, 45861, 70885, 81184, 26137,
    3054, 102782, 170585, 9479, 39069, 175702, 167430, 160622, 69806, 190877, 119083, 262505,
    27332, 47871, 131934, 75601, 153653, 133229, 205929]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 3, 8) (1, 1, 0) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [167118, 63825, 6883, 120537, 31190, 17419, 146630, 17153, 187713, 167838, 50641, 124953,
    173959, 101976, 187759, 50716, 7780, 2673, 7657, 112478, 122272, 241011, 106745, 98312, 61680,
    3766, 18371, 25451, 34060, 775, 115281, 121172, 198873, 52163, 73234, 32469, 10927, 66431,
    73605, 65260, 20122, 78095, 142299, 197614, 3054, 86710, 9479, 53017, 178468, 187887, 237269,
    96902, 165231, 255483, 157644, 167430, 160622, 190877, 27332, 47871, 81075, 108289, 214694,
    157982, 75601, 228623, 153653, 261575, 64870]
private theorem eq45 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 1, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [44127, 22691, 101928, 17112, 59208, 17279, 135897, 44179, 140304, 63858, 124953, 61270, 18352,
    7439, 172770, 168352, 22591, 7374, 168405, 168386, 50367, 22459, 170077, 25449, 120723,
    209179, 108844, 114923, 26414, 178409, 34814, 179508, 241011, 51617, 129995, 61647, 3766,
    25433, 59638, 84614, 113181, 18371, 60306, 72897, 107180, 31800, 189762, 18416, 9030, 115281,
    19008, 121172, 45861, 81557, 70885, 53628, 10958, 134727, 164957, 3054, 102782, 10080, 11289,
    170585, 218384, 165231, 167430, 190877, 119083, 13767, 93518, 47871, 116638, 131934, 228623,
    230148, 153653, 65731, 245102, 133229, 205929, 95293, 37905, 85460, 101917]
private theorem eq46 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 3, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [63825, 50278, 39808, 31190, 120537, 28902, 16992, 50418, 17112, 60080, 78667, 68786, 50716,
    172770, 28619, 107180, 7374, 168386, 31245, 17723, 7657, 108844, 112478, 81540, 51617, 187424,
    115501, 52209, 129995, 61647, 61680, 3766, 50367, 59638, 17743, 60306, 31792, 120723, 775,
    8051, 189762, 73043, 19008, 212131, 122272, 198873, 73808, 71261, 201889, 52163, 73234, 19858,
    66431, 98312, 134727, 102783, 86710, 114559, 11289, 10181, 53017, 178468, 218384, 96902,
    165231, 47871, 81075, 116638, 157982, 215369, 234846, 65731, 245102, 64870, 196494, 205929,
    85468]
private theorem eq47 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 1, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [25004, 77888, 118213, 63825, 187297, 30865, 68971, 33967, 24060, 117520, 196879, 120537, 50406,
    22591, 38512, 225596, 167157, 22643, 31415, 126789, 59430, 172721, 22724, 17193, 25252, 59237,
    59274, 29200, 68375, 17051, 167838, 78734, 189647, 7107, 64983, 7093, 18901, 91838, 90673,
    239195, 134148, 63961, 50716, 40493, 22638, 50641, 119015, 187759, 234028, 43474, 45257,
    91687, 41359, 78880, 29407, 72863, 39880, 24151, 184440, 203942, 78213, 28070, 1112, 7973,
    129340, 51106, 188667, 525, 118999, 25644, 201859, 1229, 120715, 22861, 70973, 28091, 95908,
    34353, 106384, 17691, 34305, 107187, 216259, 65143, 60042, 146919, 51294, 65098, 1166, 7635,
    34493, 193583, 65987, 736, 167268, 8046, 43523, 60151, 69150, 33754, 87435, 184418, 73022,
    162777, 141265, 41007, 72940, 170124, 101976, 187383, 17621, 29472, 98031, 129466, 182260,
    173049, 183784, 179238, 79882, 135981, 1496, 164320, 51681, 108543, 79919, 200094, 45654,
    1597, 1963, 192491, 192316, 212131, 1641, 188786, 8769, 197973, 145496, 146819, 60451, 19705,
    46624, 109069, 51576, 85701, 151990, 203447, 47313, 45589, 38750, 184834, 125180, 64194,
    115357, 9695, 102686, 129833, 25764, 107048, 115191, 121842, 130160, 198873, 113357, 73777,
    65236, 134319, 195517, 86526, 214813, 155151, 127610, 69289, 19966, 113218, 140483, 157314,
    145580, 9479, 3827, 86759, 141979, 102922, 24797, 159183, 42097, 113058, 239721, 29742, 32376,
    117679, 115281, 40025, 78021, 237588, 51567, 32446, 100181, 228182, 45883, 142138, 19209,
    52163, 150032, 79590, 102705, 180285, 92376, 179371, 106745, 52617, 11005, 115004, 146685,
    222414, 3738, 140505, 102783, 194232, 200196, 47471, 66898, 61748, 69326, 70896, 47069, 99582,
    41479, 53839, 145584, 79059, 81961, 3814, 196883, 233240, 147960, 195553, 53017, 145694,
    190117, 122009, 159089, 243627, 106014, 102896, 100543, 31063, 170632, 86016, 52383, 88231,
    47623, 35669, 170640, 54315, 3635, 213074, 39327, 67108, 108901, 117726, 2741, 71242, 112478,
    210723, 107272, 45758, 129520, 68608, 170228, 129584, 142155, 26099, 119899, 86683, 81792,
    61680, 79811, 214413, 197808, 61142, 84974, 183269, 52241, 96594, 86710, 69555, 215858,
    109127, 96698, 53796, 106050, 82379, 147414, 30104, 54480, 35539, 109020, 127896, 3434,
    125727, 90036, 43742, 53070, 125754, 125773, 82445, 96902, 201789, 11536, 125367, 165057,
    60578, 35613, 234100, 176291, 112568, 125853, 126993, 108200, 53477, 142076, 214374, 60998,
    98288, 142299, 183292, 114519, 3337, 34873, 125356, 85034, 35072, 178468, 28153, 149449,
    61915, 172998, 20367, 117945, 213309, 255949, 134886, 195644, 20514, 134951, 78445, 88393,
    240892, 109816, 192733, 136396, 122442, 12669, 256175, 157644, 254276, 195741, 193841, 88533,
    109968, 207660, 83048, 209552, 225851, 245256, 254948, 90385, 254965, 250498, 171165, 171169,
    13195, 162416, 207758, 148289, 200337, 137048, 130974, 136025, 4908, 227623, 219582, 219598,
    227644, 83527, 128685, 205729, 251951, 106922, 207789, 222482, 20876, 231453, 47837, 47871,
    107842, 110508, 181423, 217795, 114748, 55814, 213104, 116647, 119512, 202428, 225923, 219673,
    250556, 157931, 256287, 239368, 207849, 110718, 186186, 157982, 143616, 186198, 215266,
    198086, 113260, 255402, 30357, 163545, 177511, 263100, 215309, 263584, 252505, 143849, 256018,
    252021, 239952, 32886, 94025, 207997, 37101, 250372, 123146, 219706, 238697, 244348, 37223,
    75305, 256040, 212587, 211594, 116960, 111085, 107878, 139382]
private theorem eq48c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [153344, 204795, 153375, 144149, 202522, 104233, 14603, 225956, 131915, 62858, 148512, 245394,
    194161, 177756, 186464, 149639, 117157, 63013, 67543, 63025, 216681, 194673, 5898, 118947,
    243538, 210887, 161506, 132259, 215369, 212253, 49035, 37466, 150814, 212271, 104621, 171910,
    173836, 166300, 221788, 210838, 137238, 217223, 144419, 258155, 257812, 262863, 205044,
    189379, 233958, 126434, 140874, 233979, 257392, 75983, 106516, 75992, 144649, 239073, 259242,
    127275, 156424, 196369, 250271, 225014, 197278, 163885, 57502, 49238, 212947, 216992, 30624,
    95037, 6753, 261575, 254109, 63455, 101517, 156189, 188710, 207181, 262880, 249272, 133137,
    87119, 97304, 226097, 176132, 199831, 137312, 77804, 242142, 49671, 135665, 230752, 210576,
    256071, 220823, 263607, 150427, 133387, 135706, 15891, 231136, 241488, 156255, 87188, 256721,
    262490, 37867, 58086, 124184, 253817, 16107, 85468, 242149, 145000, 253827, 58107, 124313,
    214202, 261828, 223396, 223740, 182885, 249344, 85500, 261894, 89271, 259897, 178997, 201515,
    161982, 133709, 148999, 255266, 238422, 261027, 38191, 192062, 250024, 150262, 201635, 85551,
    200044, 16651, 242206, 187669, 149149, 218515, 91296, 174343, 187258, 196807, 133983, 172672,
    90637, 39757, 126767, 234769, 223530, 149204, 202993]
private theorem eq48c450 : m48c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [30841, 16847, 33946, 72361, 22217, 22279, 6818, 6812, 30858, 22397, 97493, 28401, 50503,
    146630, 44435, 6883, 42013, 137407, 40501, 76855, 6934, 180711, 22718, 63992, 31918, 59358,
    17212, 169334, 7182, 150985, 31250, 197539, 39840, 44286, 29467, 218956, 95963, 68442, 164183,
    134177, 31958, 51078, 41037, 22358, 125113, 84821, 117614, 95884, 95974, 43581, 25339, 60140,
    206468, 9805, 183038, 1786, 84473, 18001, 72902, 113036, 30910, 66354, 150931, 194503, 97595,
    61052, 46028, 91352, 119749, 28574, 41231, 22817, 60191, 38606, 80704, 50720, 7657, 73113,
    18975, 119375, 64442, 19789, 168032, 201311, 92338, 160406, 129545, 53606, 200099, 93289,
    99641, 129700, 197585, 217468, 198843, 26912, 23603, 32360, 125401, 47262, 18204, 118285,
    65175, 84638, 19649, 136805, 1750, 35002, 45475, 159004, 92292, 96472, 138142, 9354, 196941,
    200971, 3796, 121981, 182333, 136914, 29269, 74332, 10283, 147704, 128987, 179992, 61768,
    99657, 9544, 147979, 112530, 109455, 41326, 65525, 102605, 152101, 175992, 3581, 74355, 70787,
    134900, 258084, 74486, 261293, 251796, 255483, 136414, 197027, 160622, 228294, 237618, 210971,
    103662, 252597, 237671, 110319, 230771, 205864, 235084, 153643, 41700, 161559, 219877, 255158,
    166320, 115083, 181818, 241363, 225420, 132811, 154082, 124174, 258018, 191686, 160197,
    255777, 196656, 158260, 105486, 49972, 259448, 223414, 208552, 58244, 174972, 106344, 58450,
    220749, 206845, 22028, 80660, 244038, 105782, 50271]
private theorem eq49 : m48 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [167118, 39779, 22382, 187322, 38543, 126891, 25136, 77904, 127342, 168885, 86155, 68819,
    173992, 201257, 44840, 90903, 137719, 227387, 169960, 25209, 203411, 41069, 8329, 8072,
    184562, 81331, 71052, 60260, 81485, 200664, 22768, 86228, 8339, 59752, 22806, 96043, 7780,
    7242, 86492, 84517, 66155, 120641, 155774, 108863, 149269, 69163, 77011, 41204, 109582, 69477,
    53628, 135940, 224369, 198918, 89941, 52387, 7063, 96408, 178337, 41014, 97973, 51636, 137965,
    190026, 180250, 64232, 1688, 38933, 150513, 32034, 160087, 145653, 47359, 77972, 66939, 81905,
    35053, 119051, 23549, 142029, 176682, 74124, 259981, 12703, 103578, 178627, 36353, 263435,
    177298, 211062, 88825, 123676, 144324, 161996, 220229, 76555, 30785]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -1, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [44104, 63758, 39808, 22382, 16992, 44469, 22469, 126891, 65786, 7401, 2673, 17311, 33588,
    28617, 90903, 115035, 96043, 137719, 31440, 128621, 120641, 8329, 184562, 50462, 60260,
    200664, 172751, 167862, 29668, 43506, 23236, 59752, 7063, 41014, 86163, 108863, 129507, 47359,
    46317, 130247, 50494, 127342, 59471, 7956, 81485, 59652, 51636, 206488, 69163, 184860, 77011,
    41204, 190026, 78428, 150513, 8540, 53543, 179152, 23416, 229807, 115501, 19343, 73935, 41294,
    169505, 23515, 146998, 217423, 119051, 74053, 24754, 176682, 74124, 175373, 35718, 96389,
    259981, 36353, 211062, 165578, 48997, 132387, 123676, 49123, 163352, 225536, 23845, 126616,
    173894, 90599]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -3, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [167720, 39779, 39808, 107142, 44231, 22382, 16992, 38510, 126891, 187322, 77904, 168885,
    127342, 252, 65878, 25140, 86155, 38543, 201257, 28502, 77950, 17153, 173992, 25209, 68995,
    7374, 176626, 157203, 201961, 8339, 22806, 44840, 227387, 8072, 68786, 7748, 68425, 38618,
    28619, 2673, 188640, 96408, 237582, 120641, 146941, 185346, 224369, 89941, 7063, 33588, 71052,
    86492, 86163, 149269, 223876, 69163, 190026, 149995, 160392, 38933, 112870, 109582, 121381,
    184814, 167953, 47359, 77972, 172936, 33790, 10290, 164818, 190311, 197789, 159829, 135940,
    119051, 200245, 260815, 142029, 99505, 103578, 178627, 36367, 30785]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -1, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [167720, 63758, 107138, 16992, 115035, 39808, 59174, 44231, 252, 65786, 86155, 50337, 25136,
    22469, 38543, 187743, 77904, 31268, 90903, 28502, 200664, 176626, 23022, 184562, 72408, 50462,
    60201, 137719, 7374, 167862, 108822, 33588, 17268, 68786, 28617, 2673, 18337, 96406, 81485,
    43946, 157203, 77011, 50494, 96043, 38618, 188640, 59652, 178337, 86163, 84517, 207084,
    135962, 71080, 149269, 41210, 149995, 78428, 136855, 53543, 138374, 8933, 89847, 180489,
    115501, 47359, 52209, 24673, 164818, 190311, 197789, 224369, 185203, 54535, 107387, 259981,
    219365, 142696, 122547, 178637, 36367, 148229, 101878, 49123, 262823, 23845, 173894]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -3, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [30841, 16847, 63758, 72361, 22217, 30862, 22397, 39808, 22469, 146630, 97493, 40501, 17311,
    6893, 25130, 63992, 44435, 42013, 50337, 76855, 59174, 59358, 187743, 16992, 115035, 22718,
    65786, 50462, 17212, 81359, 179844, 59471, 170080, 154583, 29467, 68786, 7925, 33588, 141691,
    23236, 217310, 95963, 2673, 43946, 29668, 117614, 44286, 96043, 26368, 137719, 44605, 44620,
    80733, 128621, 158463, 17268, 60201, 28617, 65313, 18337, 200664, 218956, 43506, 113036,
    23022, 29145, 17723, 125113, 60335, 108822, 8329, 95884, 120870, 84473, 68442, 167862, 84517,
    50480, 184698, 119194, 42412, 17743, 50720, 81485, 59652, 86163, 149269, 77011, 164408,
    174305, 182378, 38825, 194503, 195347, 89762, 41294, 52825, 10181, 107405, 180762, 41231,
    7956, 68085, 1337, 7674, 41014, 159576, 141843, 102320, 119375, 154638, 51747, 198742, 168032,
    70775, 23420, 221019, 92292, 81634, 9805, 89847, 96472, 184823, 176858, 119749, 3796, 52976,
    129700, 121035, 234490, 176682, 46317, 130247, 73113, 135962, 137965, 1826, 18975, 19649,
    231302, 78428, 136805, 99433, 176432, 65436, 192376, 134322, 53543, 19789, 241186, 136315,
    129545, 180489, 115501, 81781, 96529, 46847, 98789, 184278, 96589, 3117, 3174, 3196, 61156,
    101212, 84983, 82338, 11226, 93235, 19343, 242797, 20236, 24673, 146998, 53943, 115600, 19385,
    115426, 61768, 190311, 3961, 39176, 122036, 224369, 74053, 195084, 203732, 86770, 54535,
    86597, 198843, 10639, 71656, 107387, 3581, 74124, 81119, 35718, 93132, 96389, 220665, 259981,
    152234, 219347, 109855, 136414, 171024, 130752, 130793, 12877, 260720, 122547, 237618, 178637,
    219477, 210971, 165578, 252597, 177374, 177689, 199467, 205864, 250234, 235084, 224935,
    161559, 219877, 117271, 181816, 225536, 6504, 111653, 124174, 166589, 57876, 262940, 87212,
    16046, 160199, 21733, 255777, 23845, 95397, 232671, 259448, 173894, 27825, 58244, 98740,
    258269, 149045, 76751, 90599, 80660, 85817, 203841, 105782]
private theorem eq54 : m48 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [44104, 16804, 6812, 193028, 44131, 137407, 6934, 31250, 126891, 44469, 150476, 7182, 124893,
    169334, 28401, 164183, 90903, 207336, 30910, 50503, 39840, 184562, 98981, 197539, 31856,
    51078, 80704, 70330, 60260, 87669, 31440, 108863, 60140, 8245, 59752, 206488, 190026, 61052,
    214739, 18204, 31354, 91863, 172751, 69167, 189227, 150513, 66354, 150931, 8540, 179154,
    183544, 183243, 121981, 121989, 130056, 74332, 224407, 119051, 23549, 32360, 47262, 165404,
    159639, 36353, 244137, 177296, 219804, 80437, 41700, 123676, 241363, 191686]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -5, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [44104, 27925, 16804, 44141, 193028, 212454, 31250, 126891, 44469, 44266, 59287, 70920, 28401,
    184562, 72408, 51078, 128600, 30920, 7183, 18043, 44913, 50703, 31856, 214739, 16888, 77001,
    59989, 66129, 78634, 147556, 108863, 206488, 60521, 130056, 108564, 164183, 120795, 65844,
    60260, 31354, 91863, 96406, 87669, 44859, 18912, 71080, 189231, 8540, 80878, 61052, 175771,
    198364, 46697, 173777, 92352, 121981, 71534, 54449, 68172, 193269, 181001, 137922, 224407,
    119051, 23549, 40793, 66607, 122209, 32360, 77996, 205808, 103230, 36353, 244137, 101878,
    219804, 80437, 123676, 224126, 114895, 124011, 163072, 208729]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -7, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [22279, 6812, 33946, 70565, 28401, 137407, 6934, 169390, 44231, 59287, 167790, 50503, 180711,
    7182, 164011, 39840, 252, 184562, 7374, 59622, 25589, 157203, 38543, 72408, 115117, 30910,
    95974, 80704, 38897, 98981, 22969, 51078, 76954, 149995, 150931, 52952, 65584, 47262, 183038,
    60191, 60260, 96406, 176626, 71080, 69167, 41210, 66354, 45475, 41273, 61052, 8933, 200099,
    52209, 73907, 121981, 130056, 197789, 147979, 32360, 77997, 83023, 228290, 36367, 101878,
    80437, 241363, 124011, 132888, 191686, 262823, 253640, 49972, 89177, 58450, 169320]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -5, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [44104, 197483, 16804, 6812, 72383, 44141, 137407, 193028, 126891, 44469, 50503, 182930, 150476,
    167790, 6934, 180711, 7183, 70920, 44231, 252, 72408, 59287, 7374, 51078, 194708, 169390,
    30920, 115117, 157203, 214739, 38897, 25463, 22969, 108863, 169393, 76954, 149995, 60960,
    189867, 183038, 18204, 95974, 64065, 80704, 96406, 44859, 176626, 229279, 71080, 189231,
    150931, 41273, 175771, 8933, 46697, 98956, 66816, 151048, 196945, 193269, 52952, 137922,
    147979, 108564, 10680, 65584, 83023, 244137, 137654, 241921, 101878, 228961, 80437, 241363,
    124011, 205114, 191686, 89177]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -7, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [167720, 33946, 6826, 22277, 6812, 39808, 30858, 22397, 114164, 50503, 23991, 97493, 44145,
    43921, 107142, 50418, 25140, 148, 86155, 44231, 38510, 63992, 252, 42013, 134062, 40501,
    180711, 68786, 187743, 77950, 137407, 77904, 31250, 6934, 31268, 25166, 59358, 16992, 168885,
    28502, 95963, 217296, 96406, 565, 201285, 33588, 8220, 59306, 125113, 39859, 150985, 34440,
    70690, 78667, 38618, 136728, 187713, 169342, 80704, 188640, 45156, 68995, 108844, 164170,
    43428, 183038, 95974, 7182, 18001, 7330, 7374, 237582, 176626, 24128, 41037, 2673, 17743,
    97540, 86163, 198059, 158481, 7289, 51078, 43946, 101685, 69128, 7748, 184698, 68425, 7657,
    157203, 207084, 129387, 78680, 775, 51364, 30910, 201961, 2104, 2972, 60191, 17723, 28619,
    162301, 115278, 60431, 176711, 122276, 96519, 10290, 23148, 38543, 41231, 18204, 7956, 118285,
    65175, 673, 97973, 76954, 149995, 180250, 1532, 160392, 79790, 112870, 151868, 24638, 1748,
    194503, 35002, 32032, 45475, 159004, 201311, 92292, 9823, 114377, 115501, 196941, 182403,
    52209, 46162, 3221, 119749, 121981, 26220, 67012, 93289, 169527, 197789, 129700, 224369,
    145610, 185203, 102564, 71623, 217468, 260815, 95884, 71052, 112337, 73113, 76920, 120831,
    149269, 41385, 69167, 1554, 18536, 2058, 129860, 24593, 141919, 9734, 38933, 52077, 136855,
    66354, 73234, 179154, 121381, 9805, 184814, 187923, 138142, 10927, 66431, 179461, 53606,
    190173, 20122, 98312, 81830, 46934, 138510, 102827, 74244, 114559, 114569, 11226, 20196,
    11289, 10181, 28976, 136914, 11321, 234663, 115600, 147708, 217110, 217379, 98214, 3483,
    201919, 85093, 112530, 127176, 109455, 200245, 65525, 185042, 180921, 212423, 99715, 19526,
    99505, 74355, 202169, 165231, 122547, 237618, 36367, 259488, 150150, 257114, 212170, 100568,
    13743, 205842, 81075, 131230, 239321, 75162, 214694, 199320, 179594, 21113, 56161, 255580,
    93962, 256406, 101878, 230711, 206915, 224904, 62991, 63004, 182717, 104509, 235084, 168612,
    234846, 49123, 57300, 199693, 225420, 189427, 199743, 95104, 95131, 64870, 133042, 243130,
    95222, 95247, 49584, 262823, 160197, 257649, 186994, 49972, 224292, 249841, 215741, 182147,
    58450, 232012, 133865, 173618, 189529, 209540, 205505]
private theorem eq59 : m48 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [38, 30841, 16847, 187322, 6883, 44435, 31190, 33543, 22806, 201257, 65878, 17153, 221315, 7165,
    33639, 87601, 25339, 146630, 50541, 18101, 146941, 197585, 22358, 84638, 113036, 61328,
    188327, 129545, 77972, 73605, 185110, 78095, 3163, 61156, 157351, 188058, 255483, 142641,
    160622, 222357, 75615, 166157, 153643]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -1, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [30841, 63758, 72361, 16847, 169390, 22217, 44435, 6893, 22718, 65786, 50448, 200664, 50380,
    59174, 72408, 17268, 50494, 18337, 84473, 23022, 136805, 174305, 52825, 146630, 26368, 178337,
    120870, 84638, 113036, 71080, 41210, 119375, 78428, 129545, 89847, 259981, 152234, 219365,
    177089, 255483, 136414, 83023, 178637, 210971, 259448]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -3, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [38, 16847, 64943, 50278, 59123, 33543, 187322, 22806, 50329, 221315, 201257, 7165, 60080,
    17112, 87601, 50380, 28902, 33639, 113181, 172770, 25339, 168386, 31245, 18101, 51308, 73043,
    61567, 197585, 193212, 22358, 50541, 17594, 84614, 24552, 31792, 120723, 71080, 1795, 61328,
    147576, 19008, 32099, 42604, 34776, 180827, 101089, 175709, 218384, 12593, 188058, 222702,
    12703, 114675, 151614, 222357, 116638, 75567, 166157, 135748, 169315]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -1, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [30841, 63758, 50278, 16847, 169390, 6883, 44435, 167790, 22718, 30912, 65786, 22806, 168386,
    50380, 179035, 31203, 7165, 18337, 87601, 64333, 17112, 59174, 72408, 64027, 164011, 50633,
    146630, 107658, 986, 51192, 71080, 52825, 22358, 113181, 84638, 40920, 18092, 134107, 113036,
    1795, 188327, 220620, 52952, 54142, 219365, 177089, 12703, 178637, 75567, 166157, 205114,
    95443]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -3, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [30841, 167720, 16847, 33946, 63758, 169390, 6812, 30862, 39808, 97493, 107138, 70565, 50503,
    6893, 44435, 42013, 252, 38481, 59174, 137407, 16992, 22718, 65018, 77904, 22471, 30912,
    65786, 41054, 68786, 167790, 187743, 44231, 180711, 50448, 6934, 25166, 72408, 33588, 228,
    40920, 158463, 59471, 200664, 124895, 8220, 25951, 164011, 194708, 17268, 78667, 95963, 7374,
    176626, 113036, 59887, 96043, 51078, 43946, 157203, 51192, 38543, 183038, 95974, 65313, 18337,
    96406, 986, 34336, 84517, 23022, 189911, 50480, 180762, 41231, 64065, 60201, 38618, 178337,
    189231, 149995, 115278, 52825, 80704, 17723, 26368, 7182, 2673, 70330, 112337, 1337, 59652,
    65175, 120870, 84638, 149269, 76954, 189867, 175771, 96472, 25808, 78057, 194745, 119749,
    3796, 52952, 115620, 129700, 121035, 108564, 234490, 7956, 118285, 68085, 28617, 17743, 38897,
    120831, 159576, 135962, 71080, 137965, 87682, 41210, 19649, 78428, 31716, 65436, 138374,
    179154, 45475, 8933, 92292, 39033, 89847, 115501, 81781, 52209, 190173, 73605, 20108, 52641,
    233067, 225054, 35436, 195526, 147789, 114559, 73907, 180969, 164973, 69600, 53943, 115600,
    96847, 98214, 190309, 197789, 256251, 208816, 18678, 183372, 102894, 85101, 179555, 147979,
    10531, 180921, 198843, 119397, 259981, 177089, 165231, 83023, 110065, 142783, 194887, 122547,
    178637, 135146, 36367, 219477, 244137, 210971, 101878, 228961, 230711, 249181, 202554, 250234,
    113130, 75567, 182717, 171869, 104509, 235084, 234846, 181816, 199693, 30609, 135574, 205114,
    262823, 166801, 180088, 182147, 162005]
private theorem eq64 : m48 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -3, 4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [22217, 22279, 72361, 6826, 31250, 179035, 22397, 25136, 44286, 59358, 40501, 29668, 28502,
    76855, 50380, 42412, 63992, 146630, 17311, 95884, 125113, 50633, 174305, 31268, 136728, 84473,
    229279, 119375, 180250, 136805, 136855, 66354, 9805, 121981, 136914, 152234, 136414, 237618,
    257114, 224935, 225420, 160197, 253640, 49972, 259448, 89177, 258269, 58450]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -5, 8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 24 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [72361, 50278, 22397, 31191, 179035, 40501, 193028, 59358, 76855, 29668, 44286, 189765, 42412,
    70920, 167862, 229279, 146628, 17311, 95884, 45032, 81485, 25463, 50633, 174305, 151048,
    112404, 72383, 18885, 44859, 84473, 1826, 119375, 136805, 183040, 8584, 102399, 219159,
    192376, 176858, 96529, 193269, 119932, 113468, 122036, 137922, 136414, 130793, 85317, 80437,
    208204, 224935, 104666, 236946, 16046, 160199, 95397, 89177, 258269]
private theorem eq66 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -7, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22279, 50278, 23991, 6826, 22397, 571, 31250, 38510, 179035, 28502, 25140, 64027, 59306, 63992,
    50367, 59358, 168386, 50380, 63858, 107658, 43428, 50633, 44702, 17112, 31203, 146630, 95884,
    136728, 25463, 69128, 180250, 31268, 188640, 113181, 134107, 1795, 8667, 24638, 1748, 33838,
    121981, 109375, 54142, 205799, 202169, 12703, 237618, 251021, 166157, 250668, 225420, 160197,
    95443, 89177, 58450]
private theorem eq67 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -5, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [22279, 50278, 23991, 6826, 31250, 31191, 179035, 28502, 44286, 64027, 25140, 70920, 50380,
    31909, 42412, 44702, 189765, 17112, 17311, 63858, 44358, 107658, 136728, 113181, 25463, 610,
    50633, 229279, 155821, 8584, 31268, 44859, 51344, 134107, 97973, 1795, 119375, 180250, 174305,
    1750, 102399, 99261, 69309, 151048, 136914, 185406, 205799, 12703, 130793, 198370, 251021,
    224935, 104903, 114190, 225420, 16046, 160197, 58450]
private theorem eq68 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -7, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,3,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,1,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,3,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,1,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-1,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-3,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-1,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-3,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 23 dirs17 dirs23 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo2.R05.PosZ
