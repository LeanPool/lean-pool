/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R02Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R02.PosZ
/-- Packed bitset 0 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask0 : Nat := sunMask% [
  "ffffffaffbaaefeffebfbbfbafaaaaeffeefbffaaabffbfbffffffffbbbaaffbbaefefeeffffffffaafaaf",
  "fafbefababffbafaefeaaag14/77f6eff776ff67ffff7777ffffffef7767eff76efff777ffffffefeffeef",
  "f776efefeeffffffef67f6ff7f6fef6f6eef67f6ef6766fff77fefe7e6g120/effff6afff22aff2f2bffbb",
  "bffff77eff666aff223fff33fffffffaffbbaeffaf2g12/effff6aff22bbffb3faffaf2eff666fff77faff",
  "f2aeff2f6fff222aff2f2fff333aff222eff66faff22fbff333ffffffaffbbaafff32eff666fff77ffffff",
  "fafff23aff22efff2f2efff22fff77feff766efbafeeffffeafabfebfbbffbfaafefffefeaffafebg11/af",
  "abfeaffafeefeefeg12/afaaffffffffafaafeefeffeffffffafabfeeffafbaff2a3af22fbbf3333ffffff",
  "ef7667aff223bff333ffffffafebfbffffffeff767ffffffbf22f3af2223af2f2baf22fbff6667fff77faf",
  "2323ef32ffaff22fafbaffbf333faf322feffeefbff33ffff77fffffffbffbbfaff2ffef766fff7f7faf32",
  "ffaffaafaf3f6fef32ffef3f2fffffffaff72fef32ffaff2ffaf22ffbf33g10/77ffaff2ffbff3ffffffff",
  "bfbbffaffaffef66ffff7fffef72ffbf22ffaf23ffafaeffef32ffff77ffaf77ffeffefafffaaaffffffbf",
  "fbbbafffaaeffeeeaffeaafffbbbffffffaffbbaaffabaeffffeffffffaffaffaffaabbffaaaaffafaeffa",
  "aaffffffafffabg120/eff2f2fff222aff6f2bff33baff222eff66fbffb33bff333g12/eff233eff666fff",
  "7ffaff2ffaff223aff23aaff2f3eff226ffffffafffa2ef33f2afff62af2ff6ff3373ffffffef766faff26",
  "2fff777ffffffafabfaaff27fef6666ff7f7fafaafaff666faf22faaf33f3ffffffff777faf2762ff3bf2f",
  "ffaf2ff2af2ff3bf3ff6afaff7ef6fffafffffff3ffffffffabfafffaf2ff7ff7ff7fffff2af2ff2af3ff2",
  "bfaff3bf3ff2af2ff7fffff2bf2ef32f2eff222ff33fbbf3fb3af262fef7e66aff222bff3b3ffffffaffbb",
  "abfff32ef6676fff77fff22f6aff2a3afa22affffffef2222ff7f7faf2322g123/7fbbff33bbf33fbff3f3",
  "bbf333bff777fbfff3bbff33bffffffbffbbbbff33bffffffff777fbf3bfbbf333bffbbbbff33fbff333bf",
  "fffffbf333bef32f2aff222af22f2bf333baf222feff666fffffffff333ffffffafabfaaff232ff6666ff7",
  "77fff2ff2af2f23ff222affffffff2222ffffffaf6322ef7ff6aff2f2af32f2bfbbbbef6f66ffffffaff23",
  "2bff333ffffffffabbaaff233ef666eff777faf62f2af222bffa32fbff2f2ef22a2ff7f7faff322ef33f6e",
  "ff326ffffffbfb737ffffffef7766bff337bfff37ffffffafabbeaff336ef6776ff7f7faf23ffaf233faf2",
  "33eefabfeg12/aff326g122/b3f3bff33bbfb3f3bfb37bbfb333ffff77bff3b3bff3f3ffffffbfbbbbfff3",
  "33fff7f7fff77fffb3f3bfb3f3bfb33bbff3f3fffffffff77fbff33bef36ffaff6ffef26ffbf37ffafa6ff",
  "ef76ffaff6ffbff7ffffffffafafffaff6ffef6effff77ffbf3fffaf26ffbf3fffef26ffef2effff77ffaf",
  "27g122/ef3ff2fffffffffafabf3333af2a23ef766fffffffbff373ffffffafabbaeffefeef6f66ff777fa",
  "f22ffafa223af6f2aef66f6eff22fff777faf23f2ef3af2affa62ef3af2bf3b73ffffffff7f77affe6fbff",
  "b73ffffffffbbfbefff76ef7ee6ff7fffaf3af2bf3ae3ef7e6eg14/7f7faf3b66eff2f2fff333aff2f2bff",
  "3f3fff232efff66aff22afff33bffffffaffbbabff33feffeeeffffffaff3f2afff23aff23abff2f6efff3",
  "2ffffffaff722ef3bf3fff223af22f3bf3333af2223ff7777aff223bffbfbg16/bg13/af22f3afbeabaf22",
  "2baf22f7ff2223ffffffaf2323fff2f7aff23eaf22f6ff33f7ff62f6eff666aff226g14/bbfffff236ef6e",
  "66fff77faf22f6afaaffafaabeaf2fffef2266ff777faf23a6g120/"]

/-- Packed bitset 1 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask1 : Nat := sunMask% [
  "ffffffaffbaaefeffebfbbfbafaaaaeffeefbffaaabffbfbffffffffbbbaaffbbaefefeeffffffffaafaaf",
  "fafbefababffbafaefeaaag14/77f6eff776ff67ffff7777ffffffef7767eff76efff777ffffffefeffeef",
  "f776efefeeffffffef67f6ff7f6fef676eef67f6ef6766fff77fef6766g120/effff6afff22aff2f2bffbb",
  "bfff777eff666aff223fff33fffffffaffbbaeff272g12/effff6aff22bbff33faff2f2eff666fff77faff",
  "f2aeff2f6fff222aff2f2fff333aff222eff66faff22fbff333ffffffaffbbaafff32eff666fff77ffffff",
  "fafff23aff22efff2f2efff22fff77feff766efbafeeffffeafabfebfbbffbfaafefffefeaffafebg11/af",
  "abfeaffafeefeefeg12/afaaffffffffafaafeefeffeffffffafabfeeffafbaff223af22fbbf3333ffffff",
  "ef7667aff223bff333ffffffafebfbffffffeff767ffffffbf22f3af2223af2f2baf22fbff6667ff777faf",
  "2323ef32ffaff22fafbaffbf333faf322feffeefbff33ffff77fffffffbffbbfaff2ffef766fff7f7faf32",
  "ffaffaafaf3f6fef32ffef3f2fffffffaff72fef32ffaff2ffaf22ffbf33g10/77ffaff2ffbff3ffffffff",
  "bfbbffaff2ffef66ffff77ffef72ffbf22ffaf23ffafaeffef32ffff77ffaf77ffeffefafffaaaffffffbf",
  "fbbbafffaaeffeeeaffeaafffbbbffffffaffbbaaffabaeffffeffffffaffaffaffaabbffaaaaffafaeffa",
  "aaffffffafffabg120/eff2f2fff222aff6f2bff33baff222eff66fbff333bff333g12/eff233eff666fff",
  "77faff2ffaff223aff23aaff2f3eff226ffffffafffa2ef33f2afff62af2ff6ff3373ffffffef766faff26",
  "2fff777ffffffafabfaaff27fef6666ff7f7fafaafaff666faf22faaf33f3ffffffff777faf2762ff3bf2f",
  "ffaf2ff2af2ff3bf3ff6afaff7ef6fffafffffff3ffffffffabfafffaf2ff7ff7ff7fffff2af2ff2af3ff2",
  "bfaff3bf3ff2af2ff7fffff2bf2ef32f2eff222ff33fbbf3f33af262fef7666aff222bff333ffffffaffbb",
  "abfff32ef6676ff777fff22f6aff223af222affffffef2222ff7f7faf2322g123/7fbbff33bbf33fbff3f3",
  "bbf333bff777fbfff3bbff33bffffffbffbbbbff33bffffffff777fbf33fbbf333bffbbbbff33fbff333bf",
  "fffffbf333bef32f2aff222af22f2bf333baf222feff666fffffffff333ffffffafabfaaff232ff6666ff7",
  "77fff2ff2af2f23ff222affffffff2222ffffffaf6322ef7ff6aff2f2af32f2bfbbbbef6f66ffffffaff23",
  "2bff333ffffffffabbaaff233ef666eff777faf62f2af222bff232fbff2f2ef2222ff777faff322ef33f6e",
  "ff326ffffffbf3737ffffffef7766bff337bfff37ffffffafabbeaff336ef6776ff7f7faf23ffaf233faf2",
  "33eefabfeg12/aff326g122/b3f3bff33bbfb3f3bfb37bbfb333ffff77bff333bff3f3ffffffbfbbbbfff3",
  "33fff7f7fff77fffb3f3bfb3f3bfb33bbff3f3fffffffff77fbff33bef36ffaff6ffef26ffbf37ffaf26ff",
  "ef76ffaff6ffbff7ffffffffafafffaff6ffef66ffff77ffbf3fffaf26ffbf37ffef26ffef26ffff77ffaf",
  "27g122/ef3ff2fffffffffafabf3333af2223ef766fffffffbff373ffffffafabbaeffefeef6f66ff777fa",
  "f22ffaf2223af6f2aef66f6eff22fff777faf23f2ef3af2affa62ef3af2bf3b73ffffffff7f77affe6fbff",
  "b73ffffffffbbfbefff76ef7e66ff7fffaf3af2bf3a63ef7e6eg14/7f7faf3b66eff2f2fff333aff2f2bff",
  "3f3fff232efff66aff22afff33bffffffaffbbabff33feffeeeffffffaff3f2afff23aff23abff2f6efff3",
  "2ffffffaff722ef33f3fff223af22f3bf3333af2223ff7777aff223bffbfbg16/bg13/af22f3afbeabaf22",
  "2baf22f7ff2223ffffffaf2323fff2f7aff23eaf22f6ff33f7ff62f6ef7666aff226g14/bbfffff236ef66",
  "66ff777faf22f6afaaffafaabeaf2fffef2266ff777faf23a6g120/"]

/-- Packed bitset 2 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask2 : Nat := sunMask% [
  "g224/eg11/eg133/eg23/eg22/bg29/bg41/eeefffafafffffffffeeg10/eeg52/eeffffffbffffeag15/e",
  "g10/affeffffffffeefffffefefffefeg44/aeg10/bfffffeffeg22/effffag18/efffffeg40/efffffaff",
  "ffffeg10/eg17/eg11/eg11/eg59/eg155/effffffeeg16/efffffeefffeeeg39/eg11/eeffffffbfffaeg",
  "12/bg123/efffffeeg16/eeffffeeg52/efffffeg11/eeeg11/eg10/eeffaffeg16/effffeeeg14/bg30/e",
  "fffffeg35/efefffefeffffffffeefffffffefffeg16/bbg22/affeffbbg10/bffbffbefag26/bg11/eeff",
  "fffffeg44/befffffefffffeg10/eefeffffffffag299/bg23/bg50/eg71/eg23/eg11/eg375/eg10/eeg1",
  "1/eg46/eeg10/efffffeeg149/bfbg69/bg17/bg11/bfbg15/afag21/eg41/efafffffffffeg23/bfeg40/",
  "eg88/eeffffbg24/eg46/efffffeg10/eaebg15/efffffffeg21/eeeffffeg42/effeefffffeg11/eg134/"]

/-- Packed bitset 3 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask3 : Nat := sunMask% [
  "g236/eg449/ag73/eg53/eg293/eg11/eg53/eg321/bg119/bg23/afffffbg113/bg35/ag299/bg23/bg60",
  "5/eg553/eg165/eg153/"]

/-- Packed bitset 4 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask4 : Nat := sunMask% [
  "g236/eg210/bg41/efefffafbfffffffffeeg10/eeg53/eg51/eeg11/efeg44/ag11/bg36/ag24/eg40/ef",
  "ffffaffffffeg52/eg59/eg163/eg16/eg11/eeg39/eg11/eeg24/bg129/eg17/eg65/eg66/eg46/efffff",
  "eg35/efefffeg10/eg12/eg17/bg22/affeffbbg10/bg47/eeg52/bffffffefffffeg22/ag323/bg50/eg1",
  "07/eg617/bg119/bg65/ag35/eg129/eg30/eg46/efffffeg11/bg25/eg71/effeefffffeg146/"]

/-- Packed bitset 5 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask5 : Nat := sunMask% [
  "g236/eg449/ag73/eg53/eg659/efffffeg159/afffffbg17/bg95/bg35/ag323/bg1159/eg165/eg153/"]

/-- Packed bitset 6 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask6 : Nat := sunMask% [
  "g236/eg260/eg76/effffffbffffeag26/effeg80/bffffffffeg106/eg384/bg226/eg27/effeg182/aff",
  "fffbg11/bg101/bg23/effeffffffffag323/bg122/eg35/eg719/bg17/eg65/ag35/eg224/efebg98/eg1",
  "53/"]

/-- Packed bitset 7 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask7 : Nat := sunMask% [
  "g160/eg53/efffefffffefefffffffffeg133/ag10/bg17/eag17/bg28/affffffbg10/eg23/eaeg27/aag",
  "17/bg30/bffffaefffffeffffeag15/bfffffffeffffffffbbg17/efeg26/eeg28/bffffffffeg21/eafff",
  "ffffffbbbg16/eag29/efffffffffaaffffaeffffffafffaffffffeg41/eg41/eg17/ag162/aefffffffff",
  "bg18/ag40/afffffafbfffeeafffffeg17/bg147/eg41/eg23/efeg10/eg12/efffbffffffefffffffffbb",
  "g17/beeg15/bg10/eeeg22/eg25/eg129/ebeg10/bfffeeg12/bbg16/bfffffffffeg11/bffffffefffffe",
  "baffffffffeefaffffffffag263/bfbg57/bg13/bfffffffffbg26/eg14/eg41/efeg12/eg20/eg14/eg20",
  "/bg65/ag32/eg485/bg14/bfbg35/bg21/bg13/bg21/bffbfffffbfffffeffffffffbg59/bffag32/bffeg",
  "123/bfbfffeag10/bbg16/aabg39/efffffefbfffebbffefffffeaabg23/eg14/eeg12/eeg26/eeg11/efe",
  "fffffffffefeffefffffeefeffffffffeg123/"]

/-- Packed bitset 8 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask8 : Nat := sunMask% [
  "g160/eg53/eg21/eg144/bg18/bg46/bg41/efeg27/aag17/bg35/eeg63/efeg56/bg41/bbbg17/eg40/ef",
  "ffffeffffffafffag48/eg59/eg163/efffffffffbg18/ag40/efffffafffffeeag23/bg147/eg91/eg20/",
  "bbg17/beg16/bg35/eg168/bfffeeg30/bg21/bffffffefffffebg21/ag263/bg59/bg13/bg108/eg35/eg",
  "658/bg35/bg45/bg59/bffag32/bffeg129/eg29/beg46/efffffefbfffffffffbg25/eg28/eg42/efffff",
  "ffffefeg20/eg123/"]

/-- Packed bitset 9 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask9 : Nat := sunMask% [
  "g214/efffeg17/eg282/bg18/bg64/bg186/eg10/eg12/bfffeg48/eg41/eg251/eg185/eg91/efffbg35/",
  "bg29/eeg22/eg173/eg30/bg34/ebag344/bg13/bg51/eg43/eg48/eg119/eg538/bg35/bg30/bg74/bg35",
  "/bg162/bg53/ebbffeffffffbbg40/eg13/eg27/eg11/efefffffffffefeg144/"]

/-- Packed bitset 10 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask10 : Nat := sunMask% [
  "g214/efffeg17/eg301/bg35/ag11/eag119/eg32/bfbg57/afffffafffffffafffeg380/bg226/eg33/bg",
  "98/eg142/bfffeg31/bg21/bg23/effeffffffffag263/bfbg57/bg13/bfffffffffbg98/eg35/eg86/bg5",
  "71/bg35/bg24/bg20/bg59/bg35/bffeg224/efebg252/"]

/-- Packed bitset 11 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask11 : Nat := sunMask% [
  "g214/efffefffffefefffffffffeg301/bg30/bffffeefffffeffffeag119/eg92/afffffbfffffffbfffe",
  "g607/eg279/eg31/bg21/bg23/effaffffffffag323/bg13/bfffffffffbg98/eg35/eg86/bg32/eg485/b",
  "g52/bg21/bg13/bg21/bg83/bg38/eg209/bfffffbffefffffefebg95/eg11/eg144/"]

/-- Packed bitset 12 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask12 : Nat := sunMask% [
  "g14/effeg12/efffeg23/bfbfffbeg14/afffafffffefafbfffbfffffeffeg46/7g19/eg23/ef6fffff7f7",
  "fefef7fff6fffefefffffff7feg125/effffeffffffeg17/efffeeg18/afffbffffffag18/afffabbfffbf",
  "ffffffeffffeffffffefffeefffffeffffffeffffeffffffefffeeefffeg19/efffffffffbag18/efffabf",
  "fffaffffffbeffffaffffffefffeeeffffeffffffefeffeg17/eg18/bfffffbffffeg32/bfffffeffeg26/",
  "efffff7f7g11/6g19/bg23/bf2fffbfafabbfef2fbfaffbffeg15/eg11/eg11/efff6feg45/7fffffffaff",
  "fafffff7fffffffefffbg13/eg19/7g53/7fffef7fffffefffefefffffffffefffffff7fffff7fffeffffe",
  "g18/eg10/eg18/bfffffbg17/ag10/bg17/eg11/bg120/eg11/efffffffff7fffffefefff6g29/bg19/eff",
  "f2fffff3g23/ag13/ef6ffeff7f7fffffffefff6g19/bfffffbfff7g25/afag21/ef7f6g15/7fffff7g53/",
  "7fffff2fffff3fffffafffff3fffffbfffff7fffff3fffeg13/7fffff7fffefffffefff6eg18/eg10/eg14",
  "/7fffefffeg13/efeffeff7f7fff7g143/7f7g31/bfffffffff7fffffffff7f7fffffffbffffbffbg47/7f",
  "7fefff6fefffeg19/afffffbfff3g11/7fff2ffeaf2f2bffaf2fffffffffefbfffffffaffffbg17/efffff",
  "feffffeg30/bfff3bg10/7faffffebfff2bffffffbffffbeffffbg10/2ag34/7g29/3fffffffff7f7fff7f",
  "ffff3fffffff3g23/7g149/7fffff7g29/7g47/7g247/eg27/efffffeg19/eg10/eg12/eg11/efffefffff",
  "ffeg11/effffefffffeg11/eg47/eg17/eg10/eg23/eefffffeg22/7eefff6eg18/efffffffff3g13/bfff",
  "feafff2bafffbfbfffffffffbag10/6eg28/7fffff7g43/efffffafbfefafafffff6fffffaffbffffffaf3",
  "f6bg20/7g13/6eg40/7fff7fffefefffffefffffffffefffffff7fffefffeeg120/"]

/-- Packed bitset 13 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask13 : Nat := sunMask% [
  "g222/efefffffffffeg125/eg29/efffeg79/efffeg335/efbg287/eg53/ag189/efefffeg83/eg15/eg15",
  "/efffeg79/efffeg81/afffffbg17/bg15/eg23/efffffeg71/efeg335/bg33/bg123/eg871/eg47/bg17/",
  "bg109/bg17/ag101/eg15/eg11/eg125/"]

/-- Packed bitset 14 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask14 : Nat := sunMask% [
  "g224/eg193/bg35/bg42/eg76/affffffbfffffag11/eg17/eg17/eg71/eg46/eg45/afffffafffffffaff",
  "feg266/eg29/eg83/bg154/eg99/effeg16/eg239/eeg68/effeg332/bg13/bg11/bg96/eg35/eg86/bfff",
  "ffffbg630/eg11/eg76/eg24/eg106/bbg116/effbg252/"]

/-- Packed bitset 15 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask15 : Nat := sunMask% [
  "g154/7g19/eg23/efeg11/ef7fffffffefefffffff7feg352/bg154/7g11/7g59/6g165/7g53/7fffef7ff",
  "fffefffffefffffffffefffffff7g14/eg18/eg53/ag28/eg11/bg154/eg53/eg29/eg13/efeffeff7f7ff",
  "fffffefff6g29/7g25/bfeg147/eg19/7fffefffffeffffeg18/eg10/eg14/7fffeg31/7g143/7g43/7fff",
  "ffffff7fffffffffbg55/7f7fffffffefffeg19/efffffffff7g11/7fff6ffeff6f6fffef6g19/affffbg7",
  "6/7ffffffebfffeg18/bg10/6ag34/7g29/7fffffffff7f7fff7fffff7g31/7g155/7g29/7g47/7g281/eg",
  "30/eg53/eg150/efff6eg18/efffffffff7g13/bffffeefff6fbfffffbg10/bg10/6eg140/7g59/7fffeg1",
  "7/eg137/"]

/-- Packed bitset 16 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask16 : Nat := sunMask% [
  "g154/7g43/eg13/ef7fffffffefefffffff7g264/effffffeg39/beg18/effffbffffafffffffeffffag14",
  "6/efffff7f7g11/6g19/bg23/bf6fffbffffbffef2fbffffbffeg255/effffeg18/eg10/eg42/ag28/eg15",
  "4/7g11/6g29/bg29/7g45/7f7g11/7g29/7g189/7fffff7fffefffffeffffeg29/eg14/7fffeg17/efeffe",
  "ff7g149/7f7g31/bfffffffff7fffffffff7fffffffffbffffbg50/7f7g31/bfffffffff3g11/7fff7ffff",
  "f7fffffff7g11/bg37/eg39/3g11/7faffffebffffbg12/effffbg46/7g39/7f7fff7fffff7fffffff3g60",
  "7/eg167/effffeg28/bg13/bffffeeffffbffffbfbfffffffffbbg46/7g43/efffffag119/eg17/eg137/"]

/-- Packed bitset 17 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask17 : Nat := sunMask% [
  "g18/bfbg39/bfffbbg14/bffbbffffbffbfbbfffffbffffbbg26/eg63/effffeffffffffefefefeffeefef",
  "feffffffefeffeg120/eg17/bg35/bg47/eg11/ag17/effffeffffffafffffefffefffffffbfffbbffffff",
  "bfffbfbfffbbg18/affffbffffaefffffaefffbaffffffeffffeeffffeffffffaffffebg16/effffffbg11",
  "/bg41/ag10/eg26/effbbfbfbg11/efffffffbfffbbffffffbg23/bfaffbbfaffbffefabbfeffbg30/afbf",
  "ffffbfbfbfffffeg23/bg23/bfbfffafffffffbfffffffffeg161/afffffeg23/bfffffbg17/ag17/ag17/",
  "ag147/bg11/eg11/bg17/bg29/bg11/bg18/effffffffaffeffbg13/eg45/bffbffffffffaffafffffbg14",
  "/effeg144/efffffefffeeg48/eg17/efeffeffffffffeffeg240/efbffeffffffafbffeffbfbfafffffef",
  "ffeeg10/bfffffffbfffffbfffbg15/bffeafffffffbfaeg10/beffffffafffffeffffeffffffeffffefff",
  "fffeg53/effffeg18/eg11/effffeffbg15/bfbfbfffffffefffeeffffffbfffbfffffffbfffbg19/afaff",
  "fffafffffffffeg22/eg482/bg15/bfbfbfbg29/bfffbg19/bfbg13/bbg18/bfbffbefbffeffffffefbffa",
  "ffbg26/bg32/bg35/bffeg46/bbg12/bfffbg13/bffffbbffffbfffffbbg17/bffffbefbg15/bfbfffag17",
  "/bffffbg30/afffffafbffbffafebefefffffaffbffffffafaffbg12/effffeg60/effffeeg10/eeg22/eg",
  "120/"]

/-- Packed bitset 18 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask18 : Nat := sunMask% [
  "g218/efffffeg272/eg71/bffffaffffffbfffffag29/eg17/eg71/eg32/bfbg57/afffffafffffffafffe",
  "g523/bg102/effffffffeffeffbg254/eg68/effeg272/bfbg57/bg13/bg42/eg65/eg122/bg571/bg35/b",
  "g30/eg11/affbg188/bg134/effbg252/"]

/-- Packed bitset 19 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask19 : Nat := sunMask% [
  "g83/bfffffbffffbbg10/bg107/efffeffeffeg11/effeg298/bg30/bffffaefffffafffffag11/eg35/eg",
  "71/eg34/bg57/efffffefffffefafffeg523/bg71/bg11/bg105/eg26/eg155/eg68/effeffffffffeffeg",
  "262/bg71/bg108/eg35/eg35/eg50/eg32/eg502/bg35/bg35/bg144/eg209/bffefebffefffffeffbffff",
  "ffffeg86/eg11/eg144/"]

/-- Packed bitset 20 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask20 : Nat := sunMask% [
  "g64/bg19/bg113/eg23/efeg267/effffeffffffefffffefffeg29/bbg18/effffbffffefffffffeffffag",
  "12/eg11/bg22/eg18/bg52/eg26/effbffffbg11/eg19/bg23/bfefffbffffbffffefbffffbg30/ag17/eg",
  "47/bg23/eg161/efffffeg23/bg23/ag17/bg165/bg11/eg29/bg319/efffffefffeeg48/eg19/effeg252",
  "/eg21/bfefffffefffeg19/bg29/afffffffffeg11/bg30/effffffeg53/eg23/eg75/bg678/ag166/bg13",
  "/bg10/bg30/eg17/bg59/afffffag119/eg155/"]

/-- Packed bitset 21 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask21 : Nat := sunMask% [
  "g64/bg19/bffffbfffffbg10/bg96/eg14/effeffeg153/bg118/eg28/bbg41/bffffeefffffeffffbbg24",
  "/bfffffbg16/eg71/eg34/bg19/bfffbg31/bfffffbfffffffefefffeg33/bg65/bg239/bg17/bg165/bg2",
  "3/bg17/bg41/bg108/bg179/eg68/effeg264/bfffffffffbg23/bg37/bfffffffffeg42/eg120/bfffbg1",
  "2/effffffbfffbg31/bfffffffeg531/bfffbg55/bg58/ag240/bg23/bffffbg30/bfffffbffffbfffffff",
  "feg38/eg77/eg144/"]

/-- Packed bitset 22 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask22 : Nat := sunMask% [
  "fffffffbbd9ffbdd9dffdddfff9dfdfffdf9fb9ddfffddddfb9ddffbbfbbfffffffbbffbfffddffb9dbbfb",
  "9df9fb9d99ffff9dfbbf99fffffffb9df9faaaaafeaaaffbfbbffeeefffffffffbbffbfaaeaffeeefefaae",
  "effbbfbbffffffffaeeeg14/aafefbaaabfaeafffbeeaaffffffffaafafffffffaf8fffffdfdfefcfffbf8",
  "fcfaf8f8faf8fffefcfcfafafffbf9f9fffffffefefefffdfdfafdfdfafbfafbf8fcfef8f8fafcf8fffffd",
  "fbf8fdfaafaffaabaffbbbbfffeeeffbabg10/aaaffeeeeffaaaeffbbg10/aaeeffffffffaefaffaaafffb",
  "aaaffaeaaffeaaaffffffffafafffffffffac88ffbd99dfecccffbeafffae8f8fac8affeccccfffffffbdd",
  "9ffffffffaeefbfffddffacc88fae8f8ffd999fac888faef88fffffffec8f8faf88cfefccffbfbbffffddf",
  "fbf8fcfafafefaf88ffefcccfaf8fffbf99dfffffffefeeffffffffafd8ffbf8fcfbff8cfafaaffaff9cff",
  "ffddfaf8fcfa888ffaf88ffbf99ffecccffb98fffa88ffff888fffcccffa8fcffb999ffffffffaaeeffffd",
  "dffb9d9fff88fffb8f8ffacf8ffab88ffffddffffffffebafafabaffffbbfffefffffbbafefabefafbbfff",
  "fefefefabafffbbbfbfffffffabefafffffffabefafabafafbbffbfafafag140/dfdffac88ffb999ffffcc",
  "ffb9ffffa88fffa8f8ffeeeeffb8ag15/aaeeffffddffaaf8ffa8afffb999ffae88ffefecffffffffb9fff",
  "feecccfeefcffffdddfeeccfffedfffeecfcfeeccfffefccfeeccg14/eeeeffffffffeecccffecfcffeccc",
  "feecccffeeeefffdddfeeefcfaf888fffffffb999fffcccffb88fcfa88f8fa888ffeecccfa88cfff9999ff",
  "fffffaaefafffffffa8c89ffffffff8888facf88ffa888fffdddff8ff8faf988fa888ffb9b9dfecceffb88",
  "fcffecfcfb888ffecfecfe8fcffb99d9fffffffaaeefffffddfa8c88fffffffb8888fac8affaa88afffddf",
  "ff98f8g127/a889ffbf99dffdddffb8cfcfa9ff8fa8f9fffccdcfaf8dffb9999fffffffaaefafffdddfa8d",
  "98faccfcfffffffff999faa8f8ffffddfaaafaffaaf9fffaffff9bfdffcfffff8efcff8af8ff8affffcefc",
  "ff8affffdffdffffffffaefafffffdff8ef8ffcefcff8af8ffcaf8ffaef8fffffdff8af8g121/a888ffece",
  "cffbf99ffecccffb88fffa89ffff888ffeeccffbc8cffb999g20/a8faffac8fffb988ffac88ffaa8cffffd",
  "fffaf8fffaca88fffffffbf99dfeccdffb8ffcffaafffffffffeccccfbbbfffb9f99fffffffaaeeafffddd",
  "fa8cf8fb99f9fbf88ffac88afaaf89fffdddfaf8f8fffffffafb9fffdfddfecedffb8afcfb8afcfa8a9ffe",
  "cedcfb9fdffb9bbdffffffffeefeffffddfa9e9cg13/ecabcfbbb9dfffffdfa8afcfaf9fafaf9fffbf9fdf",
  "efdfffbf9fcfbf9f8faf9fffefdfcfaf9fffbfbf9fffffffafffafffdfdfafdf8fbf9f8fbfbf8faf9f8fef",
  "ffcfffdfdfefffcg241/ecccefeccefffdfdffeccffffccfefeccfefeeccffeecdeffcccfffddfffffffff",
  "eeeeefffddffeeccffeccfffffffffeccfefeeccefffddfffccfefb9f99fa88cffffffffecccffb9ffdfa8",
  "8fcfa88fffeeeeefac8cffbb999ffffffffaeeaffffddfa8c8ffe88fffb88a8fae888fffc8afffdddfa88f",
  "9fffffffedccffb9d9dfedfcffb9cfcfffffffb9c8ffeddcefa9ccffb9dd9fffffffabeeafffffffa9c8ff",
  "bbefafffffffafcc8fabcc8ffffddfafcf8g121/ac888fac88fffddddfeeefffbcefcfac8f8ffc88ffeccc",
  "cffffeg26/acc88fad8f8ffc888faebaefae888fffffffac8f8ff98f9fa988ffb999fffffffffd8fffa98f",
  "8fab8cfffdcfcff98cffb9b99fffffffffefefffdddfa9ca8fafff8fb9898fafafafabaeafffddffa98f8f",
  "f88cffaa88ffb9f9fffeccffb88fffa88ffffcccffeccfffefccffbbbbffffffffaaeeffffffffa8d8ffe9",
  "8fffb8fcffacf8ffaa8cffffffffa8cff"]

/-- Packed bitset 23 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask23 : Nat := sunMask% [
  "fffffffbbd9ffb9d9dffdddffb9dfdfffdf9fb9ddfffddddfb9ddffbbfbbfffffffbbffbfffddffb9dbbfb",
  "9df9fb9d99fbff9dfbbf99fffffffb9df9faaaaafaaaaffbbbbffeeefffffffffbbffbfaaaaffeeefefaaa",
  "effbbfbbffffffffaeeeg14/aafefbaaabfaeafffbaaaaffffffffaafafffffffaf8fffffdfdfefcfffbf8",
  "fcfaf8f8faf8fffefcfcfafafffbf9f9fffffffefefefffdfdfafdfdfafbfafbf8fcfaf8f8fafcf8fffffd",
  "fbf8fdfaafaffaabaffbbbbfffeeeffbabg10/aaaffeeeeffaaaeffbbg10/aaeeffffffffaafaffaaafffb",
  "aaaffaeaaffaaaaffffffffafafffffffffac88ffbd99dfecccffbeafffae8f8fac8affeccccfffffffbd9",
  "9ffffffffaeefbfffddffacc88fae8f8fbd999fac888faef88fffffffac8f8faf88cfefccffbfbbffffddf",
  "fbf8fcfafafefaf88ffefcccfaf8fffbf99dfffffffefeeffffffffafd8ffbf8fcfbff8cfafaaffaff9cff",
  "ffddfaf8fcfa888ffaf88ffbf99ffecccffb98fffa88ffff888fffcccffa8fcffb999ffffffffaaeeffffd",
  "dffb9d9fff88fffb8f8ffacf8ffab88ffffddffffffffabafafabaffffbbfffefffffbbafefabafafbbfff",
  "fefefefabafffbbbfbfffffffabefafffffffabefafabafafbbffbfafafag140/dfdffa888ffb999ffffcc",
  "ffb9ffffa88fffa8f8ffeeeeffb8ag15/aaeeffffddffaaf8ffa8afffb999ffae88ffefecffffffffb9fff",
  "feecccfeefcffffdddfeeccfffedfffeecfcfeeccfffefccfeeccg14/eeeeffffffffeecccffecfcffeccc",
  "feecccffeeeefffdddfeeefcfaf888fffffffb999fffcccffb88fcfa88f8fa888ffeecccfa88cffb9999ff",
  "fffffaaefafffffffa8c89fffffffb8888facf88ffa888fffdddff8ff8faf988fa888ffb9b9dfecceffb88",
  "fcffecfcfb888ffecfecfa8fcffb99d9fffffffaaeefffffddfa8c88fffffffb8888fac8affaa88afffddf",
  "ff98f8g127/a889ffbf99dffdddffb88fcfa9ff8fa8f9fffccdcfaf8dffb9999fffffffaaefafffdddfa8d",
  "98fa88fcfffffffbf999faa8f8ffffddfaaafaffaaf9fffaffff9bfdffcfffff8afcff8af8ff8affffcefc",
  "ff8affffdffdffffffffaefafffffdff8ef8ffcefcff8af8ffcaf8ffaef8fffffdff8af8g121/a888ffece",
  "cffbf99ffecccffb88fffa89ffff888ffeeccffb88cffb999g20/a8faffa88fffb988ffac88ffaa8cffffd",
  "fffaf8fffa8a88fffffffbf99dfeccdffb8ffcffaafffffffffeccccfbbbfffb9f99fffffffaaeeafffddd",
  "fa8cf8fb99f9fbf88ffac88afaaf89fffdddfaf8f8fffffffafb9fffdfddfecedffb8afcfb8afcfa8a9ffe",
  "cedcfb9bdffb9bbdffffffffaefeffffddfa9e9cg13/acabcfbbb9dfffffdfa8afcfaf9fafaf9fffbf9fdf",
  "efdfffbf9fcfbf9f8faf9fffefdfcfaf9fffbfbf9fffffffafffafffdfdfafdf8fbf9f8fbfbf8faf9f8fef",
  "ffcfffdfdfefffcg241/ecccefeccefffdfdffeccffffccfefeccfefeeccffeecdeffcccfffddfffffffff",
  "eeeeefffddffeeccffeccfffffffffeccfefeeccefffddfffccfefb9f99fa88cffffffffecccffb9ffdfa8",
  "8fcfa88fffeeeeefa88cffbb999ffffffffaeeaffffddfa8c8ffa88fffb88a8fae888fffc8afffdddfa88f",
  "9fffffffedccffb9d9dfedfcffb9cfcfffffffb9c8ffeddcefa9ccffb9dd9fffffffabeeafffffffa9c8ff",
  "bbefafffffffafcc8fabcc8ffffddfafcf8g121/ac888fac88fffddddfeeefffbcafcfac8f8ffc88ffeccc",
  "cffffeg26/acc88fad8f8ffc888faebaefae888fffffffac8f8ff98f9fa988ffb999ffffffffb98fffa98f",
  "8fab8cfffdcfcff98cffb9b99fffffffffefefffdddfa9ca8fafff8fb9898fafafafabaeafffddffa98f8f",
  "f88cffaa88ffb9f9fffeccffb88fffa88ffffcccffeccfffefccffbbbbffffffffaaeeffffffffa8d8ffa9",
  "8fffb8fcffacf8ffaa8cffffffffa8cff"]

/-- Packed bitset 24 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask24 : Nat := sunMask% [
  "g10/bg72/bfffffbffffbbg10/bg263/ag27/bfaffffeg34/efffffbg11/eaffffabbg10/ag11/bag28/ba",
  "ffffeeeg10/bg30/afffbfffffbfaffffag10/afafffbg53/bg41/ag29/aag27/bbag29/eg15/bfffffafb",
  "fffefffffbfag21/bbg17/eg10/bffffffefefffffffffbfbg29/effbg156/bag29/affffeg24/eg22/bff",
  "fffaffffffeg179/eeg47/eg10/eg12/efffbfbffefeg27/bbefffffeg12/bg10/eg12/affffffffabfbff",
  "fbffffabeg12/eg128/bebg16/eg12/bffffefefffffffffbbbfffffffffeg10/bg24/bg257/bg53/bg22/",
  "bg13/bfffffffffbbg40/eg19/eeg22/efffffffffeffeg22/eg12/eg26/eg11/bffffffffeg32/bffeg32",
  "/affeg485/bg32/bg19/bbg20/bg14/bg20/bg50/eg32/bg20/ag146/eaag15/eeg11/baffffeeg42/bffe",
  "aabffebffffebeg10/bfffffbfbffbfbg27/bg18/bfbg23/bfffffbffbbfbffffffffbbg10/bbg122/"]

/-- Packed bitset 25 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask25 : Nat := sunMask% [
  "g83/bfffffbg16/bg370/bg60/bg30/bg16/eg10/bfffffbg53/bg71/eg60/eg76/eg558/eg12/efffbg66",
  "/eg33/abeg142/eg17/eg29/bbg46/bg257/bg76/bg109/eg35/eg39/eg56/eg35/eg485/bg52/bg21/bg1",
  "19/bg168/eg79/bfffeefffffffffebeg16/bffffbg48/bg46/bbg10/bbg122/"]

/-- Packed bitset 26 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask26 : Nat := sunMask% [
  "g10/bg72/bg22/bg263/ag27/bffffffeg34/eg18/affffabbg10/bg12/bg34/eeeg41/afffffffffbffff",
  "ffag10/bfffffbg95/bg29/aag27/bbg30/eg33/bfbg21/bbg79/eg160/eg34/eg53/eg187/eg58/eg12/e",
  "fffbfbg40/eg23/eg12/ag15/bfffffbeg12/eg129/ebg34/efeg21/eg35/bg257/bg76/bg109/eg35/eg6",
  "0/eg32/bffeg32/affeg560/bg35/bg252/ebg28/bg53/efffffbffffebg24/bg27/bg44/bg20/bbg10/bg",
  "123/"]

/-- Packed bitset 27 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask27 : Nat := sunMask% [
  "g83/bfffffbffffbbg10/bg462/bg11/effffeg12/ag190/eg15/bfffffafbfffefffffbfbg105/bg482/e",
  "g10/eg12/efffffbg64/eg12/affffffffaffbg23/eg574/bg51/eg43/eg12/eg22/eg12/eg80/bg38/eg5",
  "60/bg35/bg83/bg20/eg227/bffefbbffefffffeg119/bg11/bg123/"]

/-- Packed bitset 28 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask28 : Nat := sunMask% [
  "g83/bfffffbg16/bg333/eg85/eeg41/bg11/affffag12/ag190/eg21/afbg11/ag105/bg433/eeg47/eg1",
  "0/eg12/efffffbg40/eg23/eg12/affffffffbffbg23/eg167/eg32/bg373/bg95/efffffffffeg25/eg60",
  "/eg32/bffeg35/eg560/bg35/bg104/eg230/efbbg264/"]

/-- Packed bitset 29 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask29 : Nat := sunMask% [
  "g83/bg11/bg268/bfffbbbfffbfbg10/bg10/bfbg39/efffffeffffffabg10/bbg10/bg12/bfffffbg16/a",
  "ffffffbg52/bfffffaffffffbg10/bfffffbg23/bfffffbg65/bg23/bbffffbbg21/aaffffbbbg45/effff",
  "fafbg10/bbg16/bfbffbbffffbbg11/bffffbffag53/effbffbfffbfag154/bg23/bg28/eg29/eg211/eg4",
  "7/efffbfbffffffffbg20/eg47/affffffffbbfbfffbfffffbg11/bfeg128/bbbfffffbg15/bffaffbfbg3",
  "0/eg27/bfffffbg17/bfbfffbffffbg17/bbffffbbg29/efeg14/effeffabfefffefeg14/bffag123/bbg1",
  "0/bbg10/bg11/bbg39/bg11/bbbffffbfffffbg46/eeg46/eeg11/efffffeg29/bg22/aag46/beg23/bg10",
  "/abfffffbfbfffbg23/bg55/bfffbfbfffbfbg416/bg41/bg11/bg23/bg253/bg22/efffffbbg51/eabbff",
  "fbfffffbg24/bfffbbbg10/bg10/bg54/bfffffbfbfffbg10/bg13/bg109/"]

/-- Packed bitset 30 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask30 : Nat := sunMask% [
  "g83/bg280/bfffbfbg27/bg41/eg24/bbg10/bg12/bg22/ag65/affffffbg10/bfffffbg95/bg23/bbffff",
  "bbg21/eaffffbbg66/bg16/bfbffbbg79/eg11/ag237/eg259/efffbfbg77/ag15/bfffffbg13/eg130/bg",
  "88/bfffffbg19/bfffbg23/bffffbbg29/eg19/efffffffffefeg14/bffag123/bg35/bg65/bg46/eg119/",
  "eg47/bg35/ag521/bg41/bg289/bg28/bg53/efffffbfffffbg52/bg60/bfbfffbg10/bg123/"]

/-- Packed bitset 31 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask31 : Nat := sunMask% [
  "g83/bg280/bfffffbg95/bg23/bg95/bg354/ag449/eg47/eg83/ag35/eg191/eg119/eg29/eg17/ag581/",
  "bg748/bg210/bg138/"]

/-- Packed bitset 32 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask32 : Nat := sunMask% [
  "g83/bg356/eg145/bg165/bg53/efffffafbg11/bg45/bffbg53/effbg506/eg83/affffffffbffbg23/eg",
  "152/bffbg173/eg11/eg17/ag214/bg105/eg71/bg47/bg35/ag563/bg35/bg335/efbbg125/bg138/"]

/-- Packed bitset 33 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask33 : Nat := sunMask% [
  "g83/bg406/bg95/bg354/ag497/eg83/ag35/eg130/bfffffbg198/efffffeg17/ag1330/bg210/bg138/"]

/-- Packed bitset 34 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask34 : Nat := sunMask% [
  "g35/bg43/bbffbfbbffbfbbffbg10/bbfffffffbbg46/efffefeefeg33/efffffefeffeefffffefeefffff",
  "fffeffeg121/ag11/bg35/eg17/eg11/afffffag29/ag20/bffeefefffffffffeffbfffffffeffeeg19/eg",
  "17/eeffbfffffffeeffaffefabfffffffeeffafeg11/bg17/afffeg10/eeg19/eg23/bfffffafffffffffe",
  "fffffffefffefag11/bffbffeefeffffffffbbg16/eefeg14/effeffffffffbbfffffaffffbafeffaeffff",
  "fbfag27/bffffefffffbbffffabg10/eg23/eg17/affffffbg172/bg17/eg23/eg11/ag11/bg149/ag11/b",
  "bfbfffffeffbbffefabffeg10/eefeffeg14/eg11/ag12/bfeffaffffffbfaeffffffffbffefbg11/bbfbg",
  "63/bffbfffffffbbffbfbg158/bfffffffffbfffffbffag11/eg32/bffbffeg17/affaffffffffeffeg256",
  "/bfffffeg23/efffffeg41/eg11/eg14/eg27/eg13/effeeg19/effeffffffffeeffeg20/efeffffffffef",
  "ffeg20/effffbbffefbaffeg11/eg32/bffeg35/eg481/bg23/bbffffbbg46/bbg10/bg23/bbg16/bbfbff",
  "effeffffffeg13/effeeg19/effefffffffffbffffbg15/ag13/afffag121/ag17/eeffffbfffeg13/efff",
  "eg31/aeffafbfffbffeffafaeffeffefbafffffffag35/bbg47/bffffbg11/bffffffbg10/bbg23/efeg26",
  "/effeg26/eeffffeg11/eefffffeg10/eefff"]

/-- Packed bitset 35 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask35 : Nat := sunMask% [
  "g80/bffbffbffbfffffbg10/bg107/efffefffffefefffffffffeg289/eg42/bg11/bffffabg11/bg190/e",
  "fffffffffbfffffafffffafffffefffffbfag27/bg77/bg433/eg59/eg27/bg65/bffbffffffffbffbg224",
  "/bg26/bg298/eg47/eg11/eg59/eg23/eg35/eg93/bg599/bg35/bg17/bg65/bg20/bg221/bfffffbffeff",
  "bffefffffefbbg116/bg11/bg123/"]

/-- Packed bitset 36 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask36 : Nat := sunMask% [
  "g89/bfffffbg430/eeg41/bg11/affffag12/ag152/bg53/efffffafffffefffffffag27/bg17/bg59/bg4",
  "33/eeg58/eg12/eg14/bg77/bffbg170/bfffffbffbg11/eg358/eg143/eg35/eg39/bfffffag14/eg584/",
  "bg83/bg104/eg230/effbg242/eg21/"]

/-- Packed bitset 37 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask37 : Nat := sunMask% [
  "g86/bffbfffffbg20/bg55/eg41/effeefffffeg220/eg29/eg23/effeg23/eg42/bfffffffeffffffffbb",
  "fffffffeg35/eg83/eg24/efefffffffffbg53/bfffffefefffefffffbfbg27/bg16/eg11/eg48/bg190/e",
  "g218/effffffffeg14/eg50/effffffffbg27/bg77/bffbg248/eg277/eg23/efffffeg41/eg68/effeg68",
  "/eg36/ag599/bg101/bffffeffeg20/effeg54/bg13/eg143/eeg22/eg45/bfffffffeeg16/eg36/bg71/b",
  "g135/"]

/-- Packed bitset 38 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask38 : Nat := sunMask% [
  "g91/bfffbg19/bg56/eg44/eg143/bg11/bg53/eg17/eg29/ag20/bg15/effbg10/eg20/eg17/eeg10/eef",
  "ffffffbffffffffefffbg13/bg17/ag59/bg23/efffffbg11/bffbg14/bbg17/efeg38/baffffbefffffff",
  "bg27/bg10/bfffffeg35/eg24/bg388/bg11/bffbffffffffbg20/eg20/eg26/effaffffffffbg14/bg11/",
  "bbfbg75/bffbfbg518/bg29/efffffeg219/ag568/bg30/bg58/bg23/bg74/eg194/bg17/eg53/ag17/ag1",
  "01/bg74/eg45/eg16/effff"]

/-- Packed bitset 39 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask39 : Nat := sunMask% [
  "g16/dg50/bffffffffdffbfffffffff9fbfffbffffddfbffdbfffffffbfff9g13/bffbg15/bffbg13/ebfe",
  "g17/eg18/effbffbfafffffbffeag11/ag25/bg21/dg29/dfffffdfffffffbfffffffffbfbfffbfffffdfb",
  "fffdfbg12/bg10/bbg22/eg17/eg12/eg11/bfffffeg16/ag20/9g18/bg10/ddg19/eg17/eeffafffffbfe",
  "efaafeff8bfffffffefff8fbff9ffffffffbg11/bfffffbg59/bffeffaffafffffdfffffdffffffffbbfbf",
  "fffffffbffbfffffffffbffffbbg17/afeg14/bg11/bbfbfffeffffbaffffbefafffffag27/bg10/bbffff",
  "bbffbg13/ebg16/eg21/effbffbg157/bbfbffffffffbbffffbg18/ag16/affeffffffffbbfbffffffffbb",
  "ffffaefaffeffeg59/ddffffdg14/eg29/eeffffffffeffffddfffffffbff9ffffffffbffbg29/ddfeffcg",
  "14/ag11/aeg13/ebfaef88ffff8affffdfffbff8fbg11/bbf9ffffffffbfffffffffdg11/dffbg16/bffff",
  "ffffddfffffdfffffffbbffbfbffbg18/dg133/bff9g14/bbff9g10/ddfeffdg14/eg11/bff9dg19/afffa",
  "g47/dg11/dg29/dfffffcfffffcfffffefffffcfffffafffffdfffff8g124/bffffffffbff9ffffffffbff",
  "fffbg14/dfffffeg29/ag14/bff8fffffcg17/bg11/bffffffffbg24/bg16/bg11/bbg10/bg11/bffbffff",
  "ffffbg30/bfffffbg17/bg29/bfbg23/bfffffffffbg367/dg11/dg35/dg23/dg44/bbg29/bg16/eefcg27",
  "/af8ffeeffffbeffffeef8g11/dffabg19/dg35/cg29/dg18/cffffcfffffddfffffdg124/dg11/dg62/ae",
  "f9cfffff9ffeffafaffbefafffafffffffbg18/bf9g30/dg29/dfbbfbffffffffbfffffbfffbfffffbffff",
  "dffffffdffbfdffffffffbbf9fffffffffbg25/cg14/bg12/bf9ffeffffffafeffaef8ffaffeffffffffeb",
  "fff"]

/-- Packed bitset 40 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask40 : Nat := sunMask% [
  "g95/bg278/bg11/bg53/eg55/bg72/bg11/affffag12/ag152/bg47/bfffffefffffag13/ag27/bg17/bg5",
  "9/bg217/eg35/eg227/eg11/eg12/eg14/bfbg75/bffbg160/bg15/bffbg340/bg249/bfffffbg47/bg25/",
  "bg573/bg35/bg104/effffeg225/effbg236/efeg25/"]

/-- Packed bitset 41 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask41 : Nat := sunMask% [
  "g79/bg11/bfffbg265/bg113/ag89/eg20/bg506/bffbffffffffbg53/bffbg236/eg39/efbg11/bg11/bg",
  "65/bfffbg157/bffbg18/bg43/bffbg132/efffffeg17/ag124/bffffffffbffbg65/bg839/bg372/affff",
  "feg97/bg11/bfffffffffbg31/bg71/eg29/effff"]

/-- Packed bitset 42 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask42 : Nat := sunMask% [
  "g16/dg59/dg14/bfffbg10/dbfffffffbg245/bg12/bg10/bbg65/bg22/ag20/9g18/bg10/ddg19/eg17/e",
  "effffffffbfeefffffff8bfffffffefff9g121/bg30/bg17/bfeg38/baffffbefffffffag419/ddffffdg1",
  "4/eg29/eeg14/dg52/ddffffcg14/eg26/effffffdffffdfffffdffffffdfbg11/bbg20/dg11/dffbg26/d",
  "g13/bbffbfbg21/dg136/dg29/ddffffdg323/9g29/dfffffeg53/dg104/bg629/bg50/cg38/beffffeeg1",
  "3/dffabg19/dg84/dffffcfffffddfffffdg136/dg80/ag17/bg95/bfffffbg35/bbg37/eg32/effffffef",
  "effbefffffffeffffffffebfff"]

/-- Packed bitset 43 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask43 : Nat := sunMask% [
  "g16/dg50/bffffffffdffbg11/bfffbg10/dbfffffffbfffbg167/dg29/dg13/bfffffffffbfffffbfffff",
  "dfbfffdfbg24/bg53/eg11/bg22/ag20/dg29/dg59/9g225/eg434/dffffdg44/eg15/dg19/bffbg29/ddf",
  "fffdg14/bg11/aeg19/99ffff9bffffdfffbff9fbg11/bbg10/bg21/dffbg16/bg15/dg13/bg21/dg133/b",
  "ff9g14/bbffbg10/ddffffdg50/efffbg268/bg65/bg17/bg35/bg33/bg29/bg535/dg35/dg23/dg123/af",
  "9fffffffffeffffeffbg11/dfffbg19/dg35/dg29/dg18/dg10/ddfffffdg287/dg43/bfffffbg21/dg13/",
  "bbf9g35/dg14/bg12/bf9ffeffffffeffffbff9ffeg11/ebfff"]

/-- Packed bitset 44 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask44 : Nat := sunMask% [
  "afffefaeffaaaeefaafeefaaeeffeeg12/aaefaaffffffaeefaafbefaafffffffeefaafaefeeafffabbbff",
  "bbbbfffbffffffeaefaffffffffe6f76fffffba6ef72266f76ffffff7f7f77ffffff2e6f7f6f6f76266ff3",
  "ff6f72ffffffff6f7226ef762e6ff2366f72377ff32f6f72266f7ffffffffa6fe6aeffeaffffff226f2677",
  "ffffe66f66ffffff626f226f6fe6666ff2f36fa2fffffff66f2277ff772a6f2f32ef22337ff32fef3f227f",
  "2fffffff7eefe6faffabb2efaf3fefa2fffff7g13/2efa27fefef36efa2f3efa2ffffffffefa632ffb63ae",
  "fb23fffb7ffffff3fefbf32efafffffffefefeeaaffabffefeaaaefeaefffeeeeefeeg18/aeefaafbefaaf",
  "fffffffefaaaaefaeafefaabaefaaffffffafefbafaffafffffffafeffebffffba26f7ae66f6ef6ff6ef67",
  "f6effffffa26f6aefffffa66f6af36f6ag12/afef6fae6f6fb26f6af37ffbaf6f7af26f6fffffff3e6f66b",
  "effaaf66f2abeefaaf7ff77f6efefffffff366f227f7f66b66f22ffefaffffffff76f2f36ef26bfffbbbe6",
  "f2237fff33f6f32366f2fffffff2a6f6eaaffaaa26f2a2a6f2af6ff6eeeefeeffffff227fae6f6f6e276f2",
  "bf36f2afffffff6ef2a22efbeffffff33ef2a3ffffb2f6f3a2f6fffffffffaa6f66bfffaaaf6f2f236ff26",
  "6ff66g12/666f666f6ffe776f76f36f62fffffff66f2666ef6f2a6f22326fb2337ff33f7f33227f2ffffff",
  "faeeffebaffbag12/eefffeeeeffeffffffaaefbaefeffefeefbafbefbbg10/bbaaefbeaaefbafaefbabbf",
  "fffeffffefaffbfffffff2aff6faaffafb2ff2f62ff6f67ff6f66ff6fffffffaaffaf6fff6fbfff2ff3ff2",
  "ffffffff6ff2f22ff2f2aff2f32ff2f33ffff2fff3fabffafffffff2a6f66aeffaaaaffaa22ef2266ff666",
  "76f66ffffff22ef22ef6f66266f22f36fa2fffffff66f22ffef262a6f22326f2fbbffff6fff76abefaffff",
  "fffbaefeefafffeaaefaeabefaeeeffeeeeefeeffffffeeffefefefeeaeefaefbffaffffffffeefaebbffb",
  "fabffaebaefaebbffffffefffaag130/efeffefffffeef6f666f6f766fffff6fff66ffffffff6f66ef6f66",
  "6f6f6fff6f66ffffffff6f666fef667f7f77ffffffff7fff6f6f766f7f6fffffff2f6f66afffafafff222f",
  "6f227fff776f6f6fffffff2f6f226f6f676f6f66ff7f33ffffffff6f662fef26ff6f22ffefaa3f7ff32f6f",
  "323f7f3fffffff3f7f7fbfffbbbfffff3f7f3b77ff7f777fffffffff3fff3b7f7f7fb77f3bf77f3fffffff",
  "f77f3b37ff3f3fff3b37ff3b377ffb3f7f3b37ff3fffffffafefefafffabef6f236f6f236fff6f6f6f67ff",
  "ffff2f6f2befefef2f6f23ff6f23ffffffff6f236fef27af6f233f6f63ff7ff33fff33afefafffffff2fff",
  "66faffaaa2ff2e2aff2a66ff666fff66ffffffaaffaaffff6626ff62f3ff22fffffff7ff2222ff2f2fff22",
  "33ff23ffffff2fff322fff6fffffff3b7f77bbfffbb37f3fbbffbbfffffff77f77ffffff337f337f7f7737",
  "7f33f37f33fffffff77f3333ff377b7f33337f33337ff3ffffff377f3fffffff6efff6bbfffbeaffff22ff",
  "f277fff766fffeffffff2fffffeffff626fff2f7fff2g11/2aafffe2afffa32fff233fff3fffff223g10/2",
  "aef66baffaaaaffafaaefaa6eff6666ef66ffffff2feff26fef662fef22f3ef62g10/22b3ff26abefaa32e",
  "ff27ffff76fef7666ef6g127/3bfff7aaffaaaaff22226ff266ff6f6f6f66ffffff22ef22ef6f66266f22f",
  "b7f33g12/22ef263a6f22f26f2f77ffff2feffe2a6f2fffffff6aff77g12/22ff3266ff7ef6ff76ffffffa",
  "afffa6ffff626ff32ffffbffffffff6ff32a2ff363bffff32ff3277ffff2ffff3f6ff7fffffffeeefeeeef",
  "feeef7f666e6f6666ff6f676f76ffffff667fe66f6f66666fe6g18/66ef7f6e6f66766f66f77ff76f6ff66",
  "66f6fffffff2aff66aaffaafffffff2ef2266ff66666f66ffffff2e6f226f6ff6266f22f36f2ffffffff66",
  "f3222ef266a6f23b26f2f737ff32f6f33226fffffffff2aefe6aaffeab37f77226f6266ff66777f77fffff",
  "faaefea6f6f66266f6g15/effa22ff66aaffeb3f6fe2777ff7ffffff226f6fffffff2afff7effffaaa7ff2",
  "227ff2ffffff777ff7ffffff227ff2ffffffa67ff2f37ff2fffffff67ff2a2fff72a7ff2327ff2ffffff2f",
  "7ffff27fffffffff7a6ffeeeffaae26f22626fa267ff6g13/626f22ff6f66666f22f36f22ffffffff6f266",
  "2efa6fbffbb737f33737ff36f6f72627f2fffffff"]

/-- Packed bitset 45 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask45 : Nat := sunMask% [
  "afffefaeffaaaeefaafeefaaeeffeeg12/aaefaaffffffaeefaafbefaafffffffeefaafaefeeafffabbbff",
  "bbbbfffbffffffaaefaffffffffe6f76bffffba66f72266f76ffffff7f7f77ffffff266f7f6f6f76266f73",
  "f76f72ffffffff6f7226ef762e6f72366f72377ff32f6f72266f7ffffffffa6f66aeffeaffffff226f2677",
  "fff7666f66ffffff226f226f6f66266ff2f36f22fffffff66f2277ff772a6f2f326f22337ff32f6f3f227f",
  "2fffffff7eefe6faffabb2efaf3fefa2f7fff7g13/2efa27fefef36efa2f3efa2ffffffffefa632ffb63ae",
  "fb23fffb7ffffff3fefbf32efafffffffafefeeaaffabffefeaaaefeaefffeeeeefeeg18/aeefaafbefaaf",
  "fffffffefaaaaefaeafefaabaefaaffffffafefbafaffafffffffafeffebffffba26f7ae66f6ef6ff6ef67",
  "f6effffffa26f6aefffffa66f6af36f6ag12/afef6fae6f6fb26f6ab37ffbaf6f7af26f6fffffff3e6f66b",
  "effaab66f22beefaaf7ff77f66f6fffffff366f227f7f66366f22ffefaffffffff76f2f36ef26bfffbb366",
  "f22377ff33f6f32366f2fffffff2a6f6eaaffaaa26f2a226f2af6ff6eeeefeeffffff227f2e6f6f6e276f2",
  "bf36f2afffffff66f2a22ef3effffff336f2a3ffffb2f6f3a2f6fffffffff2a6f66bfffaaaf6f2f236ff26",
  "6ff66g12/666f666f6ff6776f76f36f62fffffff66f2666ef6f2a6f22326f32337ff33f7f33227f2ffffff",
  "faeeffebaffbag12/eefffeeeeffeffffffaaefbaefeffefeefbafbefbbg10/bbaaefbeaaefbabaefbabbf",
  "fffaffffefaffbfffffff2aff6faaffafb2ff2f22ff6f67ff6f66ff6fffffffaaffaf6fff6f3fff2ff3ff2",
  "ffffffff6ff2f22ff2f2aff2f32ff2f33ffff2fff3fabffafffffff2a6f66aeffaaaaffaa226f2266ff666",
  "76f66ffffff226f226f6f66266f22f36f22fffffff66f22ffef262a6f22326f2fbbffff6fff76abefaffff",
  "fffbaefeefafffeaaefaeabefaeeeffeeeeefeeffffffeeffefefefeeaeefaefbffaffffffffeefaebbffb",
  "fabffaebaefaebbffffffefffaag130/efeffefffffeef6f666f6f766fffff6fff66ffffffff6f666f6f66",
  "6f6f6fff6f66ffffffff6f666fef667f7f77ffffffff7fff6f6f766f7f6fffffff2f6f66afffafafff222f",
  "6f227fff776f6f6fffffff2f6f226f6f676f6f66ff7f33ffffffff6f662fef26ff6f22bfefaa3f7ff32f6f",
  "323f7f3fffffff3f7f7fbfffbbbfffff3f7f3b77ff7f777f7fffffff3f7f3b7f7f7f377f3bf77f3fffffff",
  "f77f3b37ff3f3fff3b377f3b377ffb3f7f3b37ff3fffffffafefefafffabaf6f232f6f236fff6f6f6f67ff",
  "ffff2f6f23efefef2f6f23ff6f23ffffffff6f232fef272f6f233f6f63ff7ff33fff33afefafffffff2fff",
  "66faffaaa2ff2622ff2266ff666fff66ffffffaaffaaffff6626ff62f3ff22fffffff7ff2222ff2f2fff22",
  "33ff23ffffff2fff322fff6fffffff3b7f77bbfffbb37f3fbbffbbfffffff77f77ffffff337f337f7f7737",
  "7f33f37f33fffffff77f3333ff373b7f33337f33337ff3ffffff377f3fffffff6efff6bbfffbaaffff22ff",
  "f277fff766fff6ffffff2fffff6ffff626fff2f7fff2g11/2aafffe2afff232fff233fff3fffff223g10/2",
  "aef66baffaaaaffafaaefaa66ff6666ef66ffffff2feff26fef662fef22f3ef62g10/2233ff26abefaa32e",
  "ff27ffff76fef7666ef6g127/3b7f77aaffaaa2ff22226ff266ff6f6f6f66ffffff226f226f6f66266f22f",
  "37f33g12/22ef263a6f22326f2f77fff72f6ff6226f2fffffff2aff77g12/22ff3266ff76f6ff76ffffffa",
  "afffa6fff7626ff32ffffbffffffff6ff3222ff363bffff32ff3277fff72ffff3f6ff7fffffffeeefeeeef",
  "feeef7f66666f6666ff6f676f76ffffff667f666f6f66666f66g18/66ef7f6e6f66766f66f77ff76f6f766",
  "66f6fffffff2aff66aaffaafffffff26f2266ff66666f66ffffff266f226f6ff6266f22f36f2ffffffff66",
  "f3222ef262a6f23326f2f337ff32f6f33226fffffffff2a6f66aaffeab37f77226f6266ff66777f77fffff",
  "faaefea6f6f66266f6g15/effa22ff66aaffeb3f6f62777ff7ffffff226f6fffffff2a7ff7affffaa27ff2",
  "227ff2ffffff777ff7ffffff227ff2ffffff267ff2f37ff2fffffff67ff222fff72a7ff2327ff2ffffff2f",
  "7ffff27fffffffff7a6ff6eeffaae26f22626f2267ff6g13/626f22ff6f66666f22f36f22ffffffff6f266",
  "2ef26fbffbb737f33737ff36f6f72627f2fffffff"]

/-- Packed bitset 46 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask46 : Nat := sunMask% [
  "g14/effeffefeg24/effffffafffbeffefbeg13/befeeafffffffffbg14/bffbfffffffff6ffefffffff7e",
  "ffef76f7g11/7g19/efffffffeffeffffffff7f7fe7ef7fffffffffef7fffffffef6f7fff7f7g140/7g40/",
  "bfffbbf3fffbg18/bfffbbbfffbfffffffbfffbff3ffbg12/eg11/effffefffffffefffeg19/affffafbff",
  "bag10/bfffffffafffaaffffafffffffeffffafbffbfffffffffeffeffffffffeg14/efffffeg11/ag13/b",
  "effag26/effffffffbffeffeg17/eg14/efeg11/eg17/6ebffffag14/7fbfbfef6ebfffbbbfef2fbffffbf",
  "f6f7g13/eg12/7g16/eg12/7g10/ag18/7fffff3g10/bg11/ag19/7g17/6fffeg23/eg25/7fffefefffbfe",
  "fffbfefffbbffffff7fffbb7fffffffffefeg21/efffffeg16/eeg13/eg15/abeffebffffbffffffbbffff",
  "fffffeg154/6g11/6g12/bffff6g11/bbg10/bfffff6fbfff2bbfff3fbfffffffff7fbfffbfffffffffeff",
  "effffffffeffeffefffffffffeg17/eg10/efbffbg11/bfbbffffeffffebfeffffbffffffeg135/efeg11/",
  "7fffff7fffefffffeffffeg11/effffffefffffffeffeg14/eg29/7g149/7f7g24/bffff7fbfffbbf7ff3f",
  "fffffff77fffffffffbfff3bffff3fffffffbf7f3g33/6f6fefffffefffeg12/bffffffaffffbffef3ffff",
  "fffff7f3fffef6fef6f2bffef6fffffffbfff3fbg24/7fffeffffffeffffeefff6ffffffffbfffag13/3ff",
  "3bfffffff7ff3fabff6fbfff2ag12/afffbag14/7g31/7ffffffffbffffffff7fbfffbff7ff7fffffffff7",
  "f3fbbff7fff7fffbfff3g13/b77g129/effffeg16/effffffeffff6eg11/affff7fffffbaf7ff7ag13/3ff",
  "7faffffabg18/7ff7g146/76g22/7g10/bg23/b7ffffff7fffffeg27/eg21/7ffffffeffff7g18/eeffffe",
  "g13/7ff7fe7fffeg18/effffff7g159/eefff6eg12/effffeeffffff3ff3g13/b3ff6eefff2bbfffaffbff",
  "ffefff3bf7g10/efeg16/76f7g11/7ffffffffbffffefff6feg23/ebff6fafffefbfeg27/eg13/7fffff7g",
  "63/effffeg12/efffffff7g11/effeffffffffeffef7eg26/affff7eeffffef7ef3bffffffff7f7fe7effe",
  "ffffbbffffbg25/"]

/-- Packed bitset 47 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask47 : Nat := sunMask% [
  "g17/eg40/befffffeg14/efeg11/bg30/eg28/7g30/eg13/7ef7fffffffffef7fffffffffefffffff7g185",
  "/bbfffffbg22/bbg91/bfffbg22/bbffffbg12/bg73/bfffbg35/bg100/6g11/6g165/7g53/7g11/efffff",
  "eg116/bg17/eg166/eg30/bg16/efffffabffffbg39/effeg41/efbg30/eg182/eg29/eg194/7f7g36/bf7",
  "g11/77g14/bffff7g45/7f7g11/eg24/bg16/7fffef6fff6f2bffff7g38/7g20/6g26/bfffbg10/7ffbff6",
  "fffffabg17/bg46/7g26/7g12/7f7ffbff7fff7g158/eg28/7eg22/bff7fffeg43/7ff7g213/7fffffeg86",
  "/eg13/7g35/7g164/6eg46/6effff2bffffag11/bbg152/7g219/"]

/-- Packed bitset 48 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask48 : Nat := sunMask% [
  "g64/bg19/bg40/eg59/eg12/efeg11/efffffffffefeg189/bffffbfffffbg18/bffffbbg34/eg11/effff",
  "eg11/eg29/bag22/abffffeg12/bg17/eg29/eg29/eg35/bfffffeg32/efeg11/eg45/eg11/efeffffffff",
  "feg15/eg29/eg23/bg47/eg37/efffeg53/efffffbfefffbfefffbg23/eg23/efffffeg47/ag17/bg165/e",
  "g11/eg29/bbg18/bfffafffffffbg287/efffffeffffeg29/eg228/bfffbbg24/bfffbg17/bg33/efefeff",
  "fffefffeg19/bffffbffffbg15/efffffffabffefeg11/bg30/eg11/eg34/bbg12/bfffffbfffabg16/bbg",
  "612/eg77/eg23/eg166/eefffeeg28/bg13/bffffeefffabbfffeg11/bbg96/bfffefbfeg129/eg137/"]

/-- Packed bitset 49 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask49 : Nat := sunMask% [
  "g58/bg35/bg59/7g39/7f7ff7ff7g29/7g192/bg40/bg72/bfbfffbg41/bg113/bg278/7g53/7g22/bg296",
  "/7g30/bg10/bfffff7fffff7fffff3g86/bg14/bg423/7f7g35/bbg14/7g13/7fffff3g11/bg33/7f7g36/",
  "bg16/3fffff7fff7f7fffff7g59/7g41/7g119/bg224/7g47/7ff7g146/7g66/7g55/7g11/7g41/7g32/7g",
  "164/7g47/7fffff7fffffbg11/bbg328/7g43/"]

/-- Packed bitset 50 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask50 : Nat := sunMask% [
  "g79/bg29/bffbg308/bfffbg113/bfbfffbg41/bfbg57/bg53/bg217/bg239/bg17/bg189/bg17/bg10/bg",
  "35/bg68/bg14/bg461/bbg46/bg72/bg16/bg221/bg17/bg869/bbg372/"]

/-- Packed bitset 51 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask51 : Nat := sunMask% [
  "bg13/efaafeefaag19/eefeg14/bffbbg10/bffbfffebffffbfffffbbbfffbffffffffefaffffffffeefff",
  "ffffffeg29/eeefffeg29/eefffefeefffffeffeffffffefefffffeg130/eg10/bbffffbffffag37/bfffb",
  "g12/bafffebafffbbg29/efeg13/eefaefeaefffffeeefeeg25/bffbbg10/bfffffffafeffbbfefeafffff",
  "fefefbbffffefffffffag11/bbfffbeeffeffffffffeffeeffffffafffeag42/bffffafbfffbeffffeffff",
  "efffffffffeg11/efaafeefaag10/efffffffbeefbaffffeeg22/bfbefffebfffbbbfefeabffffbffefbaf",
  "fefafffffffeeg10/abffafffffaffeffffeeffefffffffbbffbg29/bfbbg10/bg11/eg17/eeg16/efefff",
  "eeg22/eg35/eeefffffeg51/eeffffeeg11/eefffeg29/aeg16/bg159/abffffabg10/eg11/abffffeg11/",
  "bbg10/bg11/bbffffeg17/affffffffbg11/bffbffbffbg38/bffbg11/bg11/bffffffffbg154/efefeeef",
  "efffefffffefffeeffffffffefeeefffeg30/eg18/efeffeffffeg139/bg29/bfffbg17/bg13/bfffffbff",
  "fbg17/bfbfffbfffffffafefffffffffefffafefefafefffffefefefffffffffefafefffeg11/bg11/bfff",
  "ffffafffbfffefeg11/bfbfefafffffffag11/afffeefafffaeefffeg13/affeag13/bfffbg12/aaffffbf",
  "fffbbffffbffffffeffffbbfffefffffffbbg11/bffbfbbffbbg18/bfffbbg28/bffffffffbffbbbffffbf",
  "bfffbffffffbg34/bg41/bg23/bfffffbfffffbg19/eeg13/efefefeeeefffeeeeffeffffffefeffeefffe",
  "eg38/eg267/eeg21/eeefffffeg10/eefffefffffeg24/eefffeg11/effffffeg18/eeg13/eefeefeefeff",
  "ffffeffefffffffeffeeg31/efffffeg18/effeffefefffffffbeg17/aefeafefffeeeefeeffffffeeefaf",
  "effffeg10/bg11/bfaafffeeaffbbbfefefffffffefefbbffefffffffffaaeg15/aeefefeeg16/aaefeg31",
  "/aaffffaag34/aag10/effffeaafffeg18/aag17/bg23/effffbffffeffffffeg19/efffffffffebefbbfb",
  "efbbg18/efefbbg13/bffbbg10/bfeefffffbffbbfffffbfbfffbefeffbg12/"]

/-- Packed bitset 52 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask52 : Nat := sunMask% [
  "g22/bg41/bg19/bg83/eg29/eg13/effeffffffefeg153/bg46/bg18/bffffbg47/effffefefffffefffeg",
  "29/bbg18/affffbffffeeffffffeffffbg31/eg11/efffeffffffbg64/eg26/effbffefag11/efffffffbf",
  "fffbg30/bfffffbfffbbffefefbffffbffeg15/eg21/afffffffeeg46/bg23/eg161/efffffeg17/eg29/a",
  "eg16/bg165/ag11/eg12/bffffeg11/bbg22/bg295/efffffefffeeg66/efeffeg174/bg21/bg13/bfffff",
  "bfffbg17/bg13/eg19/efafefffffefffeg29/bg19/afffbfffefeg11/bg30/efeffffeffffeg17/bg17/b",
  "g12/afffffbffffbg12/effffbg30/bfffbg19/bg557/eg30/eg46/eeg15/effffffeg166/eeffffeg12/e",
  "g15/bg13/affffeefffbbffffefffffffeg17/eeg16/beefffeg53/aeffffag35/eg239/"]

/-- Packed bitset 53 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask53 : Nat := sunMask% [
  "g22/bg41/bg30/bfffffbg66/eg43/efffffffffefeg147/bfffffbg66/eg56/efefffffefffeg49/effff",
  "fffffefffffffeffffbg24/bfffffeeffeffffffffeffeg67/eg31/effbfeefag19/bfffbbffffeg39/efe",
  "bfffffbffeg27/bfffffffffbfffffffeeg10/bfffbg55/eg161/efffffeeg16/eg47/bg160/bffffag11/",
  "eg11/bbffffeg11/bg319/efffffeg17/eg53/eg275/efefafefffffefffeg11/bfffffeg11/bg19/effff",
  "fffffeg11/bg25/bffffffeffffeg22/bg54/effffbg30/bfffbg19/bfffbg584/eg70/eg36/effeg62/eg",
  "64/eg15/bfeg15/bg19/eg17/eg35/aeefffeg17/bg96/eg114/effbffefbg23/bbg47/bg24/"]

/-- Packed bitset 54 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask54 : Nat := sunMask% [
  "g19/effag20/eg68/bg50/eg48/effeffffffffeg148/bg47/bfffbg74/eg14/eg25/bfffbg20/efffffeg",
  "11/effbg34/eg11/eeg11/ag47/eg11/eg32/eg26/afffffeg38/effefffffbffeg28/bg11/eg114/effff",
  "eg60/efffffeg52/eg236/ag11/eg12/bffffeg12/bg10/bg35/bg20/bffbfffffbg38/bg14/bg198/eg11",
  "/eg298/bg33/efag11/eg17/eg23/bg15/efeg11/bg32/efffffefffeg112/bg53/bg108/bg35/bg43/eff",
  "fefffffeg11/effffeeg445/eefeg12/efffffffefffeg59/eg37/efffeffffeefffffffefffffffffeg40",
  "/eg11/bbg31/eg23/ag212/bbffffbg42/bg35/bg18/"]

/-- Packed bitset 55 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask55 : Nat := sunMask% [
  "g22/bbg37/bfffbg10/bg20/bfffbg10/bg51/efffeg37/eg17/eg148/bffffbffffbg37/bfffbg74/effb",
  "efffffeg53/efefffffeg11/effbg34/eg11/efffffffbfffeg65/eg26/eeffbg19/eeffbg44/effffffff",
  "bffefffffeg34/effffeg11/bbg220/eeffffeg12/eefffeg207/bbffffabg10/eg11/abffffeg11/bbg28",
  "/eg17/ag20/bffbfffffbg38/bffbg11/bg187/efffffeg251/bfffbg17/bg41/bfbg27/bfffefafffffff",
  "ffefefffffffffefafffffeg11/bg11/bg15/efeg11/bfffeg147/bfffbbg18/bfffbbg28/bg662/eefeff",
  "effffffeg10/effeg57/efffffeg39/efefefffffffefefafeg15/bg19/efffffffefefffffffffeg33/ae",
  "ffffeeg16/bag94/aag22/aag89/bffbbfbefbbg18/efefbg14/bfffbg31/bfffbfffffbg12/"]

/-- Packed bitset 56 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask56 : Nat := sunMask% [
  "g61/bg32/bffbg11/bffbg308/bfffbg40/bffbg69/bfbfffbg43/bg69/bg47/bg349/bfffbffffbg74/bg",
  "35/bg189/bg10/bbfffffbg16/bg11/bg17/bg65/bg17/bg17/bg312/bg130/bbg34/bg11/bbg71/bg16/b",
  "fffffbg215/bg17/bg17/bg17/bg414/bg10/bffbfffbg16/bg11/bg14/bffbg305/bg23/bg11/bg11/bbg",
  "241/bg111/bg18/"]

/-- Packed bitset 57 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask57 : Nat := sunMask% [
  "g61/bg47/bg311/bfffbg40/bffbg71/bfffbg43/bg117/bg349/bfffbg305/bg34/bg29/bg65/bg17/bg4",
  "61/bbg46/bg89/bfffffbg1079/bg23/bbg372/"]

/-- Packed bitset 58 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask58 : Nat := sunMask% [
  "g61/bg47/bg311/bfffbg43/bg71/bfffbg43/bg117/bg659/bg17/bg16/bg29/bg83/bg509/bg89/bffff",
  "fbg1079/bg23/bbg353/bg18/"]

/-- Packed bitset 59 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask59 : Nat := sunMask% [
  "g61/bg47/bg311/bfffbg43/bg75/bg43/bg117/bg353/bffffbg300/bg11/bg22/bg29/bg83/bg509/bg8",
  "9/bfffffbg684/bg13/bfffbg43/bg332/bg266/bg111/bg18/"]

/-- Packed bitset 60 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask60 : Nat := sunMask% [
  "g61/bg35/bg14/bg308/bfffbg119/bg161/bg349/bfffbffffbg300/bg11/bg22/bg29/bg83/bg509/bg7",
  "2/bg16/bfffffbg702/bg46/bg329/bg23/bg354/bg18/"]

/-- Packed bitset 61 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask61 : Nat := sunMask% [
  "ffffffbfffbbfffffbffffbg38/bfffbg31/bfffbfffffffbefbg25/bg23/bfefffefffffbffffbfffffbf",
  "fffffffeffbffffffefeg17/effbbg17/ag23/efefefffffffefeffbg17/bfffffffeefabg14/effffbfff",
  "fffefffbbffbg18/bffffffbg42/bfffbg42/bbg21/bffffffbg11/eg23/bffffbfbfffbffffffffeffbg1",
  "4/eg11/effffbg16/bffffbg16/efffffefffffffbfffebffffffbffffbg47/bffffeg13/bffffbg30/bfe",
  "ffbffffffbffffbg14/eg26/bffeffbg18/effffffbffffbbfffffeffffefefffffffffbg49/eg11/eg21/",
  "bfffabffffbfbbffffeeffeg19/efeg22/eefefffffffefefffffeffffbfffbffffbfbbffag13/bg17/eeg",
  "18/effbefeg26/bg115/eg62/bbffffbfffffefffffeg11/ebffffeffffffbfffffbg11/bg34/bg20/bffb",
  "fffffbg53/bg187/efffffeg215/bfffbg11/bg19/bg63/bfbfffbg17/bfffffbfffffbfffffefffefefff",
  "ffffffefefffefeg23/ag15/eg13/bfffeg19/eg14/effefefffeg17/eg23/eg49/bfffffffffbfbfffbg2",
  "4/bffffffbg21/bbg30/bfffbg108/bg43/effeg23/eg23/eg173/bbfffffbg47/bg46/bg137/eg14/effe",
  "fffeg13/eg45/eg11/efffffeg15/afffag14/eg16/afefeg26/eefffffffffefefffffeg13/bfbg35/eeg",
  "16/efffffeg77/effffffbfffbbbg22/ag11/bg22/bg31/bg16/efffabfbffbbfbffbg19/efffeg14/bfff",
  "bg10/ag20/bfffbfffffbg12/"]

/-- Packed bitset 62 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask62 : Nat := sunMask% [
  "g22/bg38/bg35/bg14/bg308/bfffbg115/bfffbg101/bg59/bg145/bg482/bfffffbg24/bg17/bg46/bg2",
  "0/bffbfffffbg53/bg509/bfffffbg29/bg53/bg29/bg149/bfffffbg53/bg144/bg724/bg269/bfffffbg",
  "78/bg18/"]

/-- Packed bitset 63 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask63 : Nat := sunMask% [
  "g22/bg38/bg35/bfffbg10/bg84/bg223/bfffbg131/bg89/bg119/bg59/bg329/bg178/bbffffbg24/bg1",
  "7/bg11/bg34/bg20/bffbfffffbg53/bg425/bg83/bfffffbg23/bfffffbg53/bg29/bg155/bg24/bg29/b",
  "g1141/bffbg38/bfffbg31/bfffbfffffbg12/"]

/-- Packed bitset 64 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask64 : Nat := sunMask% [
  "g61/bg35/bg14/bg308/bfffbg113/bfffffbg161/bg349/bfffbffffbg300/bg11/bfffffbg46/bg83/bg",
  "509/bfffffbg83/bg29/bg354/bg323/bg46/bg353/bg354/bfffffbg12/"]

/-- Packed bitset 65 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask65 : Nat := sunMask% [
  "ffffffbfffbbfffffbffffbg38/bg35/bg14/bg49/bg34/bg180/bg42/bfffbg65/bffffffbg58/bg84/bf",
  "fffbg59/bg59/bg59/bg31/bg106/bfffbbffffbfbbg77/bffffffffbg19/bg40/bg29/bg178/bbffffbg2",
  "4/bg17/bg11/bg55/bffbfffffbg53/bg445/bg65/bg33/bg53/bg29/bg155/bg24/bg29/bg30/bg381/bg",
  "101/bg253/bfffbg31/bg239/bg87/bbfffffffbffbg74/bfffffffffbg12/"]

/-- Packed bitset 66 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask66 : Nat := sunMask% [
  "g13/ddfddb8ffd9bf9fd99a8fdbffefff989fd9ff8fd9fffffff99fd998cff998ffd9ffffffdccffdf88fd",
  "9b88ff99c8fd9ff8fd9989fdbbbbfbg13/aaafabfaffbfbaafabbaafafbfafabefafabg12/baafababffab",
  "ffffffeeeg10/aefafeeefefbfafabafbfbb999f9g13/999f99aa9f99faff89feafafc88ff9cf8f99fffff",
  "ff9bff9dd9fd988ff8dffffffcccffdfccfcda88f898c8fe99f9f8999ff9bbbbfffffffffbbbffbaaafebb",
  "abffbffffffaeafefffffffefefebfffffffbbffbbfafebafffefffffffeefffffbbfffaaafebafafebffe",
  "fefaabfebdfdfdfffffff9fffbb9c8f89bc9f999faf89beafafbeafabffffabfffffffd9f9d9e8f899cff8",
  "9ffffffdccffffc8fc9feefefbe8f89dfff899c9f8b9fbf9fffffffbbbfbb88bfada8bf998aaf89aaafafa",
  "8af89cfaf89fffffff9bf99d8ef89f8fff9fffffffceffff8afc9ffffffccaf8b9faf8b88bfebfbbfbffff",
  "fffbbbfbbfffffffbbfbbffafbbaaefafaaafbbefafabg12/baafabafffag14/aafebfaafabaeafabffafa",
  "baabfab9fbf9fffffff9fbf9d8aaf99fabffb8aafd9feefff9bbf99cfaf99fffffffbffff9aaf998fff99f",
  "fffffcfeffdfaafd9baff998eaf99fffffffaff9bddg10/9b9f99898f89af9fb9ffffffbaafbf889f89cf8",
  "fa9fffffff99fb9998ff988ff8dffffffcccffdf8ffcba8ff898c8f8b9f8f89dddfdfffdg15/8f8fabbd9f",
  "bb8effabafefaffc8fabcf8fabfffffffdffbb9c8fab8cffabg13/cffebac8febfcdfefff9fab8c9fefddf",
  "fdfffffffddfffdfcefcffcffddfefffffeefeffcefcddfffcdfffffffdffdddeefcddcffcfffffffdceff",
  "dfcefcdfcefcfdcefcfdfefcddcffcff9ff9ffffffff9df99f8ef89faffbbfbcf89faefaff9cf89ffcf89f",
  "ffffffbffbbf8cf89faffabffffffffcffdfccfcffacf89fccf99ffcf89f9df8bf9g11/99f9fff9f99fbbf",
  "fbfb9f99ffbffff99fd9ff9f99fffffffb9f99f9ff99f9ff9dg11/df99fd9fddfddffffffff9f99f99f9bf",
  "ddfdffffffff9ff99f88f89f89f99fa8f8ffaffaff88f89ffcfcdfffffff9df99f99f99fcffcdfffffffcc",
  "ffdf88fc9ff8f89ffafabff9f99f89f8bbbbfbfffffffbbbfbbbbffbfaebfbbaabfabafbfffeabfabefffa",
  "ffffffffbbfbbbabfabaag10/eefffffffffbeabfafaebfabbfbfabeeffeg121/d9ff9fffffff99ff9faaf",
  "fafa8ff9f8eff8faaffaf89ff9fcfff8ffffffff9ff9ffeff8feaffafffffffccfffff8ffcfa8ff8f8cff8",
  "f9fff8f88ff8f999f9fffffffd99f99888f8ba89f99aaafafbaafaf888f8bcf8fa9fffffffb9f99988f89e",
  "affabffffffeefffff99fdfa88f898cff899f8f89ff9f8b99bfdfffffff9f9fdfaaafffa9dfdg13/888fcf",
  "ffffeffffffff99fff988fcf9fffdfffffffddfffff8cfffecffff8c8fcf9f8fcf8a9fcf99ff9fffffffd9",
  "9fd9999fbdbbbfbbfb9f9dbbbfbfb99f99g13/99f99999fb999ff99ffffffdfdffdf99ff9b99f999d9f99f",
  "fffff99ffdbg120/99ff9ffffffff99f99888f8becdfffaa8f8faaafaf888ff9efcfcdfffffffb9f99988f",
  "89a8ff89ffffffddfffff8bffbac8f898fff89ffffff889f8bdddfffffffff99bffff8ffffb99fffabffff",
  "eeefff888fffdf8g10/b9fff988fffc8g10/cccfffff8fffa8afff8c8fffff8fffaabfffb99f9fffffff99",
  "9f9bf88ffba89f9baaffafaeafafaaafabcf8f9bfffffff99f9bf88f8b99ff9bfffffffddffff99fdbeaaf",
  "ab8c8ffbff8f8fce9f8f999f9ffffffff99f9faaafaff89f9f8abf8fafafafa8af8fcf8f8fffffffff9f9f",
  "988f9ff8ff9g14/88fcff88f8fcccf8fdf8f8f88ff8g13/dfdfddcccfcdecdfddceffcdeeefffeeefefcfc",
  "fcdfffffffddfdddccfcddcffcdffffffcccffdffffffedcfcdcccfcddfcfcdccdfcfd9ff9g13/898f89ad",
  "bff98b8f89bbafaf898fa9cf8f89ffffffff9f99998f8989ff8dffffffcdcffdf98fd9efefefcdcfcdff9f",
  "89899fab999f9fffffffdddfddaaafbba89fbbcedfddaaafbf888f99g13/99f9998ff9988ff99ffffffddd",
  "ffdffffffaaefbffc8fb9ffaffb889f9g13/dddffd888ffda8dfffaa8ffdfbafff888ffdcf8ffdg12/9a8f",
  "fd8ffffdg13/8fffda88ffd8c8ffd9f8ffd8adfff999f9fffffff999f99b88f89a89f9fffffffaaafaf8f8",
  "f8bcfff89fffffff99ff9988f8988fff9ffffffcdcffdf8cfc9a9cf898eff899f8fc9889f8b"]

/-- Packed bitset 67 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask67 : Nat := sunMask% [
  "g13/ddfdd98ffd9bf9fd99a8fdbffefff989fd9df8fd9fffffff99fd9988ff998ffd9ffffffdccffdf88fd",
  "9b88ff99c8fd9ff8fd9989fdbbbbfbg13/aaafabfaffbfbaafabbaafafbfafabefafabg12/baafababffab",
  "ffffffeeeg10/aafabeeefefbfafabafbfbb999f9g13/999f99a89f99faff89faafaf888ff9cf8f99fffff",
  "ff9bff9999f9988ff89ffffffcccffdfccfcda88f898c8fa99f9f8999ff9bbbbfffffffffbbbffbaaafebb",
  "abffbffffffaaafefffffffefafebfffffffbbffbbfafebafffebffffffeefffffbbffbaaafebafafebffe",
  "fefaabfebdfdfdfffffff9fffbb9c8f89bc9f999faf89beafafbeafabffffabfffffffd9f999c8f899cff8",
  "9ffffffdccffffc8fc9feefef9e8f899fff899c9f8b9fbf9fffffffbbbfbb88bfa9a8bf998aaf89aaafaf8",
  "8af89cfaf89fffffff9bf9998af89f8fff9fffffffceffff8afc9ffffff8caf8b9faf8b88bfabbbbfbffff",
  "fffbbbfbbfffffffbbfbbffafbbaaafafaaafbbefafabg12/baafabafffabg13/aafebfaafabaeafabbfaf",
  "abaabfab9bbf9fffffff9fbf998aaf99fabfbb8aaf99feefff9bbf99cfaf99fffffffbbfff9aaf998fff99",
  "ffffffcfeffdfaafd9baff998eaf99fffffffaff9bddg10/999f99898f89af9fb9ffffffbaafbf889f89cf",
  "8fa9fffffff99fb9998ff988ff89ffffffcccffdf8ffcba8ff898c8f8b9f8f89dddfdfdfdg15/8f8fabbd9",
  "fbb8effabafafaffc8fabcf8fabfffffffdffbb9c8fab8cffabg13/cffebac8fabfcdfefff9fab8c9fafdd",
  "ffdfffffffddfffdfcefcffcffddfefffffeefeffcefcddfffcdfffffffdffdddcefcddcffcfffffffdcef",
  "fdfcefcdfcefcfdcefcfdfefcddcffcff9ff9ffffffff9df99f8ef89faffbbfbcf89faefaff9cf89ffcf89",
  "fffffffbffbbf8cf89faffabffffffffcffdfccfcff8cf89fccf99ffcf89f9df8bf9g11/99f9fff9f99fbb",
  "ffbfb9f99ffbfbff99f99ff9f99fffffff99f99f9ff99f9ff99g11/df99fd9fddfddffffffff9f99f99f9b",
  "fddfdffffffff9ff99f88f89f89f99fa8f8ffaffaff88f89ffcfcdfffffff99f99f99f99fcffcdfffffffc",
  "cffdf88fc9ff8f89ffafabff9f99f89f8bbbbfbfffffffbbbfbbbbbfbfaabfbbaabfabafbfffaabfabefbf",
  "affffffffbbfbbbabfabaag10/eefffffffffbaabfafaebfabbfbfabeeffeg121/99ff9fffffff99ff9faa",
  "ffafa8ff9f8aff8faaffaf89ff9fcfff8ffffffff9ff9ff8ff8faaffafffffffccfffff8ffcfa8ff8f8cff",
  "8f9fff8f88ff8f999f9fffffff999f99888f8ba89f99aaafabbaafaf888f8bcf8fa9fffffff99f99988f89",
  "aaffabffffffeefffff99fdfa88f898cff899f8f89ff9f8b99bfdfffffff9f9fdfaaafffa99fdg13/888fc",
  "fffffeffffffff99fff988fcf9fffdfffffffddfffff88fffecffff8c8fcf9f8fcf8a9fcf99ff9fffffff9",
  "99f99999fb9bbbfbbfb9f99bbbfbf999f99g13/99f99999fb999ff99ffffffdfdffdf99ff9b99f999d9f99",
  "ffffff99ff9bg120/99ff9ffffffff99f99888f8becdfff8a8f8faaafaf888ff9cfcfcdfffffff99f99988",
  "f8988ff89ffffffddfffff8bffba88f898fff89ffffff889f8bdddfffffffff99bffff8ffffb99fffabfff",
  "feeefff888fffdf8g10/99fff988fff88g10/cccfffff8fffa8afff8c8fffff8fffaabfff999f9fffffff9",
  "99f9bf88ffba89f9baaffafaaafafaaafabcf8f9bfffffff99f9bf88f8b99ff9bfffffffddffff99fdbaaa",
  "fab8c8ffbff8f8f8a9f8f999f9ffffffff99f9faaafaff89f9f8abf8fafafaf88af8fcf8f8fffffffff9f9",
  "f988f9ff8ff9g14/88fcff88f8f8c8f8f9f8f8f88ff8g13/dfdfddcccfcdecdfddceffcdeeefffeeefefcf",
  "cfcdfffffffddfdddccfcddcffcdffffffcccffdffffffedcfcdcccfcddfcfcdccdfcf99ff9g13/898f89a",
  "9bff98b8f89bbafaf898fa9cf8f89ffffffff9f99998f8989ff89ffffffcdcffdf98fd9efefefcdcfcdff9",
  "f89899fab999f9fffffffdddfddaaafbba89fbbcedfddaaafbf888f99g13/99f9998ff9988ff99ffffffdd",
  "dffdffffffaaafbbfc8fb9ffaffb889f9bg12/dddffd888ffda89fff8a8ffdfbafff888ffdcf8ffdg12/98",
  "8ffd8ffffdg13/8fffda88ffd8c8ffd9f8ffd8a9fff999f9fffffff999f99988f89a89f9fffffffaaafaf8",
  "f8f8bcfff89fffffff99ff9988f8988fff9ffffffcdcffdf88fc9a98f898eff899f8f89889f8b"]

/-- Packed bitset 68 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask68 : Nat := sunMask% [
  "g18/bbfffbbffffbfbg29/bg15/bg13/bfffbbffffbffbffbffffffbbbg21/bfffbbfeffffffafabffffff",
  "bfafabefefeg23/abffffffeeeg10/eefffffefffffffefefbfffbbg22/bbg17/bfffbg13/bg34/bbfffbf",
  "ffffbg12/bbg10/bbffffbffffbg37/bg23/eg28/bag20/bfbeafebfffffbffafabffffffbfafabg14/bfb",
  "g11/abfffffffeefffffafebfeefeffeafbbffffefbebfffbg11/bbffbfeeffefbbffffeaffag11/ag44/b",
  "g11/effffffffefeefffffbg10/bbbfbbfffffffbfffbffbfbfffffffafafbbefefeg23/bg14/befebfaef",
  "fbfeafbbffffeg19/bfbfbffaafbffaffffeeefffffffffbbffbg29/bfffffffefeffffbbg10/eag159/bf",
  "ffffeeg11/eafffefeg45/aeeffffeg10/aebg22/effeffffffffeg20/eg20/effeg17/effeffeg14/efff",
  "ffbg11/bffbbffffabfafffbfbffaffffffffbffabffffeffffffffbffbffffffffeffabg16/effaffefff",
  "ffbbffffeffffffffbg11/bbfbfffbfbbfffffffbbfbbfffffffbfffbg13/bffbg11/bg14/bbffbg20/bg1",
  "47/efffffefffefffffffefffefefffeg31/eg15/eg11/eg263/bfffefafffffffffefafffffffffefafff",
  "efeg11/bg11/ag21/efefffffbfffffefffffffbbg10/bfffffbbbfffbbg18/bg17/bg28/bg12/bfffffff",
  "ffbbbfffbg13/bffbbfbfbfbffffbffbfbfffffffbfbfbbg28/bbg14/bffbbg17/bg289/efffffeg35/eg1",
  "1/efffffeg15/bbbfffffffffbbbffbfbbffbbffffbffffbffffffffbbfbbg13/bbfbg42/bg12/bbbg15/a",
  "fafbffafffffabfbfffffffafafffefeg22/effbg14/beffffeeffffeefffffffffaag23/eefefeeffffef",
  "ffefffffffeeefeg26/eg10/efefffffffffefefeffeefffffffeg26/befebfffffbebefebffffffefefeb",
  "efefeg31/efeffffbeffbefefefffefffffffefbbffffbbg16/aaffbbaafffbg12/baffbbg48/aag16/aag",
  "22/aaffffaafffffbbfffffffffaabfffeg42/bffffbffffffebg15/bfbfffffffffbbbfbbbbffabbeg16/",
  "afafbbffffeffffffffbbg14/bg13/befebabefeffeffbbffffefaabfff"]

/-- Packed bitset 69 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask69 : Nat := sunMask% [
  "g61/bg29/bfffbg11/bg58/efffffeg33/eg17/eg136/bg10/bbg47/bg23/eg53/eefefffffffffeffbfff",
  "fffbfffabg16/bg21/effffffffbffffffffefbbg24/bbfffffeffeffffffffeg14/eg44/bg29/bg11/bff",
  "bg29/bg44/beffffbffffffffbg25/bfffbg14/eg10/bbffbg44/bg179/eg11/eg52/bg144/bg11/bffbff",
  "fffeg20/bffabffffeg11/bg29/effbffffffffbg14/bg11/bg47/bg29/bg524/bfffefefffffffffeg13/",
  "afffffeg11/bg67/bg78/bg70/bfffbg49/bg504/bg18/eg10/eg10/bg48/beg46/effeg20/effeg93/efe",
  "fffffffffeffbg10/ebg56/eg16/bg17/eg22/bafffbg114/bg90/bffffffffeg29/effffffffbg29/bfff",
  "ffbg22/"]

/-- Packed bitset 70 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask70 : Nat := sunMask% [
  "g61/bg29/bfffbffffffffbffbfffffffbg50/efffffeg44/eg143/bg11/bg47/bg23/eg28/bag20/bffee",
  "g11/effbg10/abg37/eeffffffffbfeefefffffbbfffffffeg16/bbg11/bg20/ag44/bg23/efffffbg11/b",
  "ffbg15/bg13/bfffefeg38/beffffaefffffbfbg25/bfbffffeg22/bg49/bg190/effffffeg46/eeg40/eg",
  "32/eg41/effeffeg14/efffffbg11/bffbffffffffbg20/abffffeg41/effaffefffffbbg13/bg11/bbfbg",
  "74/bbffbg520/bfffeg25/afffefeg11/bg35/eg31/bg12/bg65/bg12/bfffffffffbbg605/bbg17/eg11/",
  "bfffffffffbfffffffeg40/beffffeeg16/ag23/eg23/effeg194/bg22/bbg16/befffbg49/ag16/bag29/",
  "bg96/bg10/bbg37/effffffffbg29/bfffffbefefffffbffffffffabfff"]

/-- Packed bitset 71 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask71 : Nat := sunMask% [
  "g23/bg37/bg33/bfffffbg62/efefefeg25/efffffffefeg25/eg127/bbg11/bffffbffffbg37/bg76/bfe",
  "ffbg18/bfeffbg29/bffffffffeffffffffbg11/bg12/bg12/bffffeeg101/bg11/bg30/effbg44/effbfb",
  "fffbfffffbg28/bffeffbg23/bg29/bg193/eg12/eefffefeg88/effeg29/eg20/eg20/eg41/bbffffabg1",
  "0/eg11/abffffeg11/bg12/bg16/eg11/bbffffeffffffffbg11/bg256/efffeg11/efefffeg59/eg263/b",
  "fffefafffffffffefefffffffffefafffefeg11/bg11/ag29/bg133/bg16/bbfffbg19/bfffbbg29/bg17/",
  "bg643/eefeg20/eefeg65/eg26/bffebffffffefefefffffffefefebefeg33/efefffffeg27/bbg16/aeg2",
  "2/bag94/aag22/aag89/bffbbfbffabg28/effffffffbg33/bfbffffffffbbg12/"]

/-- Packed bitset 72 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask72 : Nat := sunMask% [
  "g18/bg76/bffffffffbffbg30/bg23/bfffag29/eg43/bg46/bg53/bfffffbg12/bg139/ag26/bg14/bg23",
  "/effffffffbffffffffbffbg12/bg29/eg103/bg32/befeg41/effbfffffbfffffbg26/bfbfffag25/bg45",
  "/bg11/bg165/eg17/efeg163/eg41/bg29/abg16/bg29/eg11/bbffffeg21/bfffffbg249/efffeg11/efe",
  "g63/eg263/bfffeg25/afffeg13/bg11/eg35/eg141/bfffbfbg21/bfffbbg44/bg317/eg35/eg33/bfbg1",
  "1/bfffffbg41/bfbg55/bfbg39/bg123/eg65/eg39/efeg11/efffeg35/eg51/ag23/bg197/bfbg11/bfbf",
  "bg43/bg29/efeg11/bg13/"]

/-- Packed bitset 73 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask73 : Nat := sunMask% [
  "g16/dfffffffffbff9dfbffbffffffdfffd9ffbffbg13/bffffffffddg13/bffd9g10/dbffffdddbffdbg2",
  "0/bg11/bffbg10/bbffbfebg13/abfefefffeg20/affffffffefffffffefbfbbfbg27/dg17/9g13/bg10/e",
  "efffdffffffeefffffffffdfefffbfefffbfffffdfbfffbfbg11/bffffffbffffbfffbg23/bfffffffbg22",
  "/eeffffffbffffeeg15/eabffbg16/bfffffffffbg19/bbg14/bf9ffeag16/eefffffffd9feefeffeff8bf",
  "fffedfebf9bg13/bffffdffffffbffffdg36/ag23/ag11/effffdfffffcg18/bffbfffffffffbfffffbg13",
  "/bfefafeg14/aafffefffeg14/baffffaafafffffafffffefffffffffbg11/bfffffafffffbffbfffffbg1",
  "2/efaffbg32/efffffbffbg11/bg162/dg17/cfeg16/eefefcfffeg14/effeffeefeffeffeg33/eg25/ddd",
  "fffcg11/dffeefeg20/effcdfeefcfffffcfdffffdfffffffbg11/bffbfffeg25/99ffffcbg13/aeffffeg",
  "17/effcffbef89ffff9bffffcdffff9bfbg11/bbfffffbffffbfffbfffffdg11/dffbffbg13/bfffffffff",
  "dg41/bg133/bg12/bffbffbffbg11/befffeffffffffbffffffbg15/eg10/bfbbffffefffbffffefeeg260",
  "/9fffeg25/9fffefeg11/9ffffffffeffeffffffffeffffffffdffeef8ffeffcfffffefffff9fffbg13/df",
  "fffffffbg20/dg15/bffffbbfffdg18/bg16/dfffdfdbbg261/dg23/dffff9g19/eg33/dfffffbffffffde",
  "g126/bg11/bf9fffaffffbbg19/bfdfafdg11/dfffafefdfffdg20/aaffffeg10/cfffdffbbg10/bff9fef",
  "afffffffffdfbg15/cfefcg38/aafeffeaf8fffffffdfffcfeaff9g17/dfeg10/dg18/dfffdg11/dffeffe",
  "fdefffdg23/dfeffcfffffcdeeffdg21/afffffbffbffbffbffffffdffffbdfefcbffffffffbfdffbbg29/",
  "efefffffefffffdddbbffbg16/dfeffffffbfffbg12/dfffd9g13/bff9ffbg29/affbffefffbffffffebff",
  "9g26/bfffffffffdg11/dg29/dg13/bfffffbbg23/bg10/bbf9g31/cfffcffffffffbbffffbffffdg11/ef",
  "fffffbefcffbef8ffeffafffffffcebf9f"]

/-- Packed bitset 74 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask74 : Nat := sunMask% [
  "g26/bg23/bg40/bfffbg11/bfffffffbfffbg52/eg44/eg23/bg45/bg37/eg11/efffbfefffbfffffffbff",
  "fffbg11/bg11/bg59/eg29/ag20/bg29/bbg47/bg10/bbg11/bg13/bg11/bg41/eg23/bg44/bfffffffffb",
  "fffffbg13/bfffafeg39/efffffefafffffbg27/bg11/bg23/bg35/efffffbg197/eg16/eeg28/eeffffeg",
  "83/eefeg23/effeffeg20/bg11/bffbg29/bbffffeg14/eeg25/efffefafffffbbg11/bfbg11/bbg35/bg5",
  "65/bg29/bfffefeg32/eg11/effag44/bg65/bg23/bg606/bg29/bg17/efeg39/efeffeefag14/eg341/ef",
  "fbffefffbg103/bg30/bg10/bbfbg35/eg39/efeffbefaffeffbffffffffebfff"]

/-- Packed bitset 75 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask75 : Nat := sunMask% [
  "g16/dfffffffffbg23/bg25/dg18/bg10/dbffffffdfffdbg32/bg17/bg17/bfeg35/eg11/bbg47/dg53/b",
  "fffffbfffffdg98/bfffffeg127/9g11/9g169/efeg41/efffffefefffffeg61/efeg35/eg203/eg17/efe",
  "g27/efeg65/dddg19/eg29/efffffffdfdffffdg22/bg29/ddg20/eg29/ef89ffffdfffffdfffff9bg14/b",
  "g35/bg221/bffbg12/eg19/bg38/bg268/bg33/eg47/efafffffeg11/bg69/bfffdg35/dg352/dfffffbg1",
  "46/bfdfffffffffbg21/dfbg19/efdfffdg59/9g13/dg17/efeg41/efffffefag11/dfefff9g17/dg31/dg",
  "52/dg10/ddefffdg288/dg86/bf9g75/efefffef8fffffafffffffffbf9f"]

/-- Packed bitset 76 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask76 : Nat := sunMask% [
  "g192/efffeg37/eg209/eg29/eg239/eg53/efeg17/efffeg19/eg47/eg65/eg201/efeg137/efeg23/eg9",
  "3/eg43/eg295/eg63/eg267/eg29/eg25/eg35/eg917/eg41/eg459/efeg25/"]

/-- Packed bitset 77 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask77 : Nat := sunMask% [
  "g16/dg59/dg35/dddfffdg71/eg35/eg60/dg36/eg28/dg414/efeg17/eg23/eg113/eg203/eg43/eg71/d",
  "dg20/efeg23/efffffdfffffcffffffdg52/ddg20/eg31/ddffffdfffffcfffffdg289/eg63/eg263/dg33",
  "/eg49/dfffffcfffffefffffdg17/dg29/dg25/dg39/dg289/dg58/dg186/dg23/dfffdg59/dg95/dg119/",
  "eg119/dg263/dg75/efefffffdfffffeg11/df"]

/-- Packed bitset 78 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask78 : Nat := sunMask% [
  "g19/efffbg19/effffffeg10/bfffffeeffffeg18/effbfbfffbffffffffeffbg38/effffeefefffffefef",
  "eg21/efffebffffffefeg33/bbffbg29/effeefafeeg17/bfffbffffffeeffafffffffefefffffffeffbff",
  "fbfffffbbfffbbffffffbbg18/effbg13/eg23/bfffbg44/eg28/eeffbg13/eeg28/eeg17/efffffeffbg1",
  "7/bffffffbg12/bfffbfeg10/effffffbffffeeg51/bg11/bg25/bg24/effffeffffefeg16/eefffeg22/b",
  "g11/bffeffbg10/bg11/bffeefbg14/eeg28/eefffffffbg15/eg40/bffbbfbeffbg13/ag12/eg21/eeffe",
  "fffffffeg10/bg11/bbfefabg44/effffeffffefeg21/eeg65/eg17/effefffffeg26/effeg17/eg29/bg1",
  "1/bbffffbbg10/efffffefffffeg17/bbg11/bg16/eg12/bffffaffffffffbg11/bg256/efffeg11/eg65/",
  "eg235/bg15/bg11/bfffefbfffffffffefeg11/efffeg13/bfffefffffffeg33/eg129/bfffbg12/bffffb",
  "g17/bg36/bg17/bg11/bg164/efffffefefffffffffeg25/eg129/eg33/bfffbg59/bg47/bfffffffbfffb",
  "ffffffffbffbg23/bg23/bg47/bg27/eg13/effefffffeffeg20/efffffeffeg33/efeg26/bffbfffffffe",
  "fefeffbefafefffefefeg33/efefffffeg19/afffffffbbg17/bg41/bg77/ag10/efeffffbffffeeg23/ef",
  "fffeg37/efffffffffbg18/affbbg13/affag32/eg20/effbfffbfffffbbffffbffffff"]

/-- Packed bitset 79 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask79 : Nat := sunMask% [
  "g110/eg55/efeg27/efffffffefeg263/eg29/eg71/eg257/eg29/eg267/efeg115/eg29/eg17/eg59/eg1",
  "1/eg47/eg17/eg277/efffeg11/eg65/eg267/eg11/efeg11/efffeg25/eg33/eg869/eg25/eg63/eg51/e",
  "fffefefeg33/efefffffeg387/"]

/-- Packed bitset 80 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask80 : Nat := sunMask% [
  "g166/efeg27/efffffffeg425/eg137/efeg89/eg71/eg195/efeg145/eg17/eg71/eg47/eg17/eg277/ef",
  "ffeg11/eg65/eg267/eg13/eg11/efffeg25/eg609/eg307/eg11/eg65/eg41/eg11/eg39/eg367/eg25/"]

/-- Packed bitset 81 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask81 : Nat := sunMask% [
  "g19/eg90/eg41/effffeefefffffefeg27/efffffffeg69/effeefefeeg40/efffffffffeg45/eg16/eg72",
  "/eg29/eg71/eg69/eg115/effffeg66/eg28/eeg71/eg190/effffefeg88/eg53/eg92/eg47/eg17/eg277",
  "/efffeg11/eg65/eg267/eg11/efeg11/efffeg59/eg409/eg35/eg423/eg25/eg26/eg36/eg47/efefeff",
  "feg37/efffffffeg166/eg119/eg17/effeg79/"]

/-- Packed bitset 82 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask82 : Nat := sunMask% [
  "g168/eg27/efffffffeg119/efefffffffeg435/eg17/eg143/eg195/efeg145/eg17/eg119/eg17/eg359",
  "/eg267/eg29/eg17/efffffffeg453/eg25/eg129/eg479/efffffeg361/eg25/"]

/-- Packed bitset 83 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask83 : Nat := sunMask% [
  "g168/eg23/efffefffffffeg21/eg97/efefffffffeg73/eg35/eg323/efeg17/efffeg115/eg23/eg195/",
  "efeg21/eg21/eg93/efeg21/efeg11/eg81/eg43/efffffeg141/eg169/eg35/efffffeg267/eg29/eg17/",
  "efefffffeg29/eg11/eg381/eg27/efeg19/efefffeg29/eg11/eg431/efffffeg29/efffffeg93/eg225/",
  "eg117/eg21/efeg11/eg11/ef"]

/-- Packed bitset 84 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask84 : Nat := sunMask% [
  "g168/eg23/eg575/efeg21/eg139/eg195/efeg21/eg141/eg137/efffffeg353/eg267/eg29/eg25/eg41",
  "/eg1047/eg365/efeg23/ef"]

/-- Packed bitset 85 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask85 : Nat := sunMask% [
  "g168/eg23/eg131/efeg441/efeg21/eg139/eg195/efeg21/eg21/eg93/efeg23/eg137/efffffeg311/e",
  "g41/eg267/eg55/eg41/eg1413/efeg23/ef"]

/-- Packed bitset 86 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask86 : Nat := sunMask% [
  "g168/eg27/efffffffeg119/efefffffffeg435/eg161/eg195/efeg163/eg93/eg43/efffffeg353/eg26",
  "7/eg47/efffffffeg41/eg411/eg25/eg609/eg367/eg23/ef"]

/-- Packed bitset 87 in the quad geo6r02pos z certificate. -/
noncomputable def certificateQuadGeo6R02PosZMask87 : Nat := sunMask% [
  "g168/eg23/eg133/efffffffeg435/eg21/eg139/eg195/efeg21/eg141/eg137/efffffeg353/eg267/eg",
  "47/efffffffeg41/eg381/eg27/efeg21/eg613/eg225/eg165/ef"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R02PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R02PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R02PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R02PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R02PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R02PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R02PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R02PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R02PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R02PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R02PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R02PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R02PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R02PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R02PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R02PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R02PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R02PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R02PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R02PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R02PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R02PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R02PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R02PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R02PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R02PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R02PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R02PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R02PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R02PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R02PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R02PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R02PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R02PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R02PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R02PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R02PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R02PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R02PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R02PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R02PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R02PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R02PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R02PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R02PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R02PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R02PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R02PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R02PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R02PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R02PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R02PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R02PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R02PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R02PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R02PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R02PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R02PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R02PosZMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R02PosZMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R02PosZMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R02PosZMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R02PosZMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R02PosZMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R02PosZMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R02PosZMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R02PosZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R02PosZMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R02PosZMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R02PosZMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R02PosZMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R02PosZMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R02PosZMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R02PosZMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R02PosZMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R02PosZMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R02PosZMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R02PosZMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R02PosZMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R02PosZMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R02PosZMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R02PosZMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R02PosZMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R02PosZMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R02PosZMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R02PosZMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R02PosZMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R02PosZMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [37179, 35, 261381, 29829, 75452, 63124, 9139, 22356, 52749, 75485, 75494, 158858, 9161, 9179,
    22439, 103806, 91364, 29881, 131335, 83535, 37843, 202235, 224032, 75760, 31016, 119940,
    119988, 33573, 40901, 30992, 232518, 127075, 31121, 75741, 54993, 40849, 85365, 63284, 342,
    22726, 75905, 75782, 130017, 355, 9515, 85829, 50878, 176294, 63641, 41010, 119726, 109547,
    22862, 163066, 506, 9614, 85403, 86700, 260695, 632, 275103, 214379, 10290, 222198, 83755,
    163078, 104550, 91696, 112039, 63883, 232153, 257056, 11083, 52561, 160921, 260710, 101083,
    10422, 41317, 88918, 64515, 48466, 64283, 86890, 252673, 171020, 10868, 51048, 31373, 27858,
    120443, 1479, 10229, 82359, 160487, 38483, 80782, 23374, 51315, 83363, 104492, 164711, 38941,
    236598, 183227, 238171, 302185, 161285, 309560, 266038, 111118, 120823, 48521, 80477, 243438,
    188775, 146988, 145849, 226203, 83835, 252839, 57144, 12015, 24270, 38566, 1357, 80409, 55732,
    55625, 120328, 99712, 114192, 251114, 65111, 248754, 156054, 66468, 87386, 303827, 235511,
    28992, 146467, 121035, 326459, 121081, 166229, 11245, 42264, 121948, 38843, 37990, 121530,
    81315, 121983, 11905, 12415, 293956, 202520, 136944, 57190, 102947, 189005, 135146, 112434,
    114455, 253010, 128252, 12609, 143330, 58171, 99782, 15434, 43845, 13473, 25634, 83896,
    166786, 249502, 52609, 284424, 84227, 58900, 101783, 119209, 306218, 148102, 156271, 165705,
    156283, 266971, 226928, 49996, 223725, 112845, 4044, 155469, 23585, 247259, 226517, 197951,
    78186, 87210, 230872, 243190, 77501, 138425, 144514, 189018, 58055, 13253, 302607, 147386,
    115106, 105245, 77536, 33985, 132027, 84216, 13378, 235093, 119131, 106137, 14634, 83727,
    276508, 145995, 181787, 249350, 295169, 43549, 260914, 260931, 155347, 36091, 154367, 4656,
    177616, 128528, 131460, 223753, 87625, 290972, 115579, 261942, 68417, 15069, 36495, 42999,
    25946, 190187, 34424, 262729, 132177, 57568, 77870, 315137, 77897, 123320, 77124, 220399,
    163670, 155828, 15226, 243530, 57320, 237194, 200247, 243579, 58296, 175731, 138211, 119181,
    90227, 236333, 67846, 3824, 257628, 177505, 156234, 267618, 4635, 152174, 2942, 105526,
    253226, 253245, 156577, 105611, 122554, 306239, 177459, 39681, 85999, 129707, 54196, 160963,
    52629, 165130, 105884, 285250, 90460, 94303, 258117, 276541, 329921, 110367, 243995, 181932,
    148455, 192569, 156893, 285401, 329936, 323557, 308661, 161937, 186363, 253630, 36548, 322032,
    227269, 204065, 52193, 107200, 306303, 154576, 306319, 184309, 306339, 253703, 329966, 329969,
    256456, 192811, 216571, 148786, 306394, 306419, 306479, 302254, 253810, 202801, 291217,
    116478, 167244, 44335, 222849, 161152, 160003, 306490, 100166, 175977, 306515, 178604, 216958,
    208226, 273421, 171942, 273442, 329989, 212362, 178665, 17180, 308833, 72597, 152437, 330010,
    72633, 254646, 330024, 124908, 141064, 305526, 248999, 96438, 274014, 274027, 131292, 249981,
    198958, 269207, 79679, 199035, 310653, 46427, 298612, 306789, 29579, 35191, 264419, 125246,
    330034, 158540, 330056, 313134, 306822, 306832, 158583, 231295, 292228, 8464, 168847, 8521,
    26830, 150782, 316987, 130185, 141403, 302428, 26963, 90862, 79860, 323198, 169202, 317883,
    234309, 191045, 97311, 322641, 218589, 73726, 169360, 54756, 306927, 237546, 88134, 290149,
    213241, 306947, 213251, 330075, 330082, 73856, 306972, 304680, 292674, 40624, 326921, 85067,
    330097, 20419, 330118, 126236, 117235, 182784, 330130, 188111, 39992, 201134, 330155]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [323525, 97614, 237563, 311789, 180421, 321261, 142109, 97727, 264803, 142221, 230539, 62546,
    74406, 330161, 151310, 183759, 117379, 194700, 307081, 307113, 74482, 246448, 330177, 235438,
    269722, 97876, 172522, 180691, 262953, 288795, 275020, 266636, 135954, 142419, 266907, 119488,
    108998, 117548]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 221771, 90912, 214797, 127002, 50697, 169953, 49465, 99536, 22449, 89, 9268, 242783, 279,
    40838, 22533, 75402, 83120, 80228, 214839, 163200, 75799, 155140, 318463, 160452, 232510, 169,
    22681, 37252, 241999, 27559, 27727, 27684, 86781, 33628, 9286, 261602, 240167, 164249, 184868,
    35369, 250422, 10486, 29958, 22666, 224971, 27842, 893, 206011, 146802, 80256, 23004, 117780,
    27600, 27666, 9774, 103492, 257209, 151960, 109558, 200891, 101427, 257550, 10381, 92650,
    105013, 3556, 136966, 183521, 83337, 266921, 55840, 83545, 206089, 48481, 215289, 119103,
    198276, 253411, 77164, 104920, 76775, 10158, 265794, 131678, 30149, 75830, 120406, 252579,
    76647, 247271, 112132, 176462, 243145, 31751, 137775, 138390, 132327, 98850, 209276, 106055,
    163330, 98926, 103614, 31953, 138502, 202662, 78342, 119197, 67866, 105465, 278712, 42542,
    260904, 243662, 171381, 138656, 93944, 94209, 163633, 114634, 258853, 58534, 177366, 309528,
    230104, 48808, 171399, 283109, 166390, 303802, 144731, 159666, 278874, 106989, 241725, 241742,
    4936, 186317, 192714, 258246, 278767, 285664, 222811, 307736, 227385, 323467, 253792, 256472,
    263725, 90654, 224234, 96016, 194074, 330195, 286984, 308792, 254867, 260080, 84967]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 75387, 54784, 49498, 85308, 33565, 222148, 22494, 31059, 35357, 225892, 110085, 161782,
    119340, 323441]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [49498, 54784, 37275, 33565, 104148, 48199, 22494, 104220, 127598, 22809, 50764, 188601, 103433,
    22344, 35357, 80490, 103911, 34852, 91790, 82519, 251667, 110085, 243623, 148061, 161782,
    237415, 5184, 307713, 44193, 113951, 308782]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 75387, 230800, 37275, 49498, 85308, 222148, 50764, 113750, 22494, 31059, 158918, 35357,
    98437, 99638, 119340, 233156]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [75387, 61, 54784, 230800, 37275, 85308, 50849, 50764, 113750, 27758, 98437, 55717, 101421,
    23715, 171029, 103847, 161782, 198292, 222614]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 221771, 257021, 63089, 214797, 126976, 22344, 49465, 27472, 279, 54784, 29956, 89, 99536,
    37275, 75402, 40838, 242783, 249173, 169, 160452, 48199, 83120, 22533, 75799, 104148, 50764,
    129384, 86781, 214897, 246917, 120026, 146802, 23004, 85520, 80256, 184868, 206089, 151960,
    50849, 240167, 80490, 250422, 127598, 10484, 155211, 27727, 313282, 27842, 203618, 103492,
    101421, 250458, 35369, 104920, 129454, 39140, 219579, 82519, 55262, 136966, 56158, 89538,
    76791, 120406, 23680, 88982, 92650, 77265, 160573, 175692, 132327, 247548, 253411, 127355,
    56201, 1566, 77949, 103911, 30149, 23358, 63955, 183521, 136926, 23131, 76647, 154088, 65025,
    111164, 243145, 202574, 2083, 235053, 54445, 130332, 24453, 251773, 226782, 58005, 25513,
    159445, 98912, 103614, 251072, 67741, 93838, 220185, 105467, 58475, 260904, 243623, 243662,
    148061, 66958, 51564, 258837, 58534, 48808, 198292, 166390, 144731, 13652, 66967, 154444,
    222612, 276522, 156722, 184289, 4936, 186317, 267730, 266417, 309635, 237206, 237415, 307713,
    307736, 223876, 253806, 309798, 257429, 262069, 179461, 308086, 308124, 240668, 199005,
    312459, 224148, 264460, 46610, 260080, 46778, 84967, 326296, 274123]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [49498, 50697, 33565, 169953, 27524, 309629, 27559, 188601, 182993, 22809, 103433, 242940,
    241999, 112246, 55840, 164746, 206011, 119103, 9286, 27600, 10158, 265794, 131678, 24274,
    101435, 83337, 55861, 83545, 76632, 257550, 10381, 65023, 112132, 154127, 11205, 252822,
    119197, 171381, 242666, 106989, 241742, 258246, 227385, 256472, 287537, 248297, 245570,
    309345, 236478]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27451, 49498, 63177, 33565, 119860, 75566, 249185, 38334, 282399, 27570, 27524, 80333, 188601,
    224199, 27559, 103433, 242940, 241999, 136166, 112246, 237874, 182993, 77247, 226227, 24018,
    190145, 22809, 10158, 101435, 219707, 164846, 137674, 154127, 11205, 56994, 241621, 115902,
    314532, 287537, 248297, 242544]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [75387, 61, 230800, 50697, 214839, 224199, 27559, 117780, 145495, 309629, 27684, 27600, 9774,
    136166, 55717, 237874, 190145, 98437, 131678, 164663, 11108, 164746, 23715, 257550, 171029,
    98850, 309345]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [75387, 61, 230800, 27451, 50697, 38334, 224199, 164663, 27600, 83174, 136166, 23715, 309629,
    237874, 190145, 103433, 261450, 24018, 258898, 98850, 135283, 115902, 308780, 248297]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [75387, 22297, 230800, 61, 82038, 127002, 75402, 37275, 40838, 85308, 83120, 214839, 22428,
    219441, 50764, 27684, 161540, 113750, 9268, 117780, 27758, 160452, 242980, 52753, 9263, 22666,
    27600, 270194, 98437, 169971, 145396, 169991, 27666, 9774, 160904, 226091, 145495, 63687,
    104920, 98619, 48439, 10577, 86716, 223545, 100340, 134582, 27842, 23715, 184868, 76468,
    309629, 215201, 80510, 103492, 164663, 101421, 88930, 257209, 181326, 64585, 38145, 136966,
    81038, 202453, 91791, 104572, 171029, 105013, 322029, 164918, 53348, 89020, 138502, 13652,
    31806, 265794, 127972, 234847, 101112, 63955, 55861, 103465, 170382, 252579, 23147, 41406,
    190022, 77975, 155815, 92650, 65252, 25243, 103847, 195300, 165462, 33929, 231460, 163580,
    106009, 99769, 31953, 226896, 230917, 78342, 226437, 166390, 303791, 303802, 235713, 166634,
    213768, 129454, 24293, 55840, 11108, 23610, 219646, 206089, 177189, 48485, 65093, 80648,
    156086, 77265, 286890, 257584, 65480, 173777, 12388, 53121, 172887, 11317, 49943, 276323,
    296880, 11993, 220164, 132327, 98850, 77483, 128209, 289232, 209276, 253004, 135034, 81398,
    112619, 3595, 103614, 176583, 43336, 181598, 247588, 171399, 122415, 283109, 206474, 68350,
    77790, 156541, 253389, 171712, 15514, 185800, 198110, 84002, 284588, 25966, 4784, 14179,
    305036, 159666, 222614, 233056, 107001, 305062, 325949, 238556, 323467, 330218, 253792,
    263725, 224234, 201058, 90695, 44599, 190551, 154735, 5716, 330238, 247807, 91295, 154741,
    139980, 149529, 70789, 44790, 186737, 96016, 235577, 308086, 273981, 125011, 324732, 307301,
    174749, 320322, 163055, 19379, 326296, 169199, 61659, 97255, 317893, 245997, 126014, 74155,
    200642, 330242, 229546, 250908, 264925, 255674]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [3, 16, 90912, 80281, 75799, 136153, 99536, 31059, 214797, 169, 242783, 37252, 90954, 29840,
    155140, 89, 164249, 222148, 82098, 200891, 9329, 37288, 279, 158918, 109558, 30149, 9286,
    34280, 224971, 101435, 77228, 188764, 78156, 11211, 202662, 188847, 233156, 5681]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [221771, 3, 169, 75799, 214797, 249173, 155140, 27559, 40935, 99536, 126976, 163200, 50849,
    86781, 242783, 279, 10486, 240167, 136166, 315117, 89, 29840, 23004, 200891, 80490, 131678,
    30149, 266921, 76647, 224199, 85386, 185462, 163444, 219778, 138390, 190145, 106055, 260778,
    198292, 211385, 263420, 223876, 256472, 84967]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [90912, 37199, 63119, 31059, 27699, 214797, 29840, 126984, 9329, 27559, 37252, 27488, 90958,
    50849, 33844, 153141, 54912, 158918, 34280, 41080, 64007, 144695, 55410, 200170, 2135, 37288,
    240167, 86807, 56119, 1148, 224199, 35341, 77207, 106816, 22513, 54853, 64826, 89723, 315117,
    265349, 210055, 302554, 86093, 105040, 101049, 111206, 106055, 138112, 31784, 4582, 121730,
    145560, 39710, 188847, 227043, 207653, 323422, 233156, 323576, 265688]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [9080, 169, 37199, 214797, 29840, 99536, 136153, 126984, 89, 9329, 50849, 164249, 22704, 86781,
    27488, 153141, 206206, 100792, 144695, 27472, 22513, 34280, 99633, 240167, 54853, 200170,
    28727, 56119, 266921, 31602, 224199, 35341, 315117, 202662, 165768, 34772, 240895, 101392,
    1148, 104374, 120407, 1319, 76647, 85386, 89723, 276282, 302554, 219778, 304936, 215334,
    260821, 36006, 106055, 31784, 106816, 81612, 173669, 227043, 207653, 190599, 60740, 323576]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 75387, 230800, 61, 82038, 126984, 49465, 37275, 161540, 27472, 164249, 279, 89, 242783,
    249173, 169, 136153, 163200, 27923, 50849, 40935, 38334, 22613, 160452, 86781, 75989, 34772,
    242980, 85386, 113750, 181312, 246917, 98437, 75955, 224199, 50764, 145495, 136166, 23715,
    86932, 10591, 99633, 258396, 91791, 190022, 27600, 240167, 104920, 77949, 309629, 164663,
    234847, 315117, 127972, 1566, 101392, 101421, 230885, 1319, 76647, 137593, 82519, 137659,
    156086, 65731, 164918, 82440, 304936, 195300, 29025, 56456, 190145, 13652, 43720, 133797,
    67426, 56119, 56201, 56158, 10847, 241199, 202453, 56051, 23610, 54004, 77975, 111164, 65093,
    185462, 232684, 314648, 12088, 197908, 25243, 316217, 24453, 98850, 102961, 226782, 185612,
    14248, 234935, 260778, 138502, 129651, 4024, 253292, 165768, 85505, 132574, 156541, 253389,
    289301, 243757, 67550, 305036, 222614, 330270, 238556, 223876, 330284, 162040, 330290, 330304,
    296993, 113304, 317320, 330334, 128957, 240668, 262083, 19379, 84967, 330339, 26859, 304598,
    126014, 274209, 36899, 47396]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [221771, 9080, 214797, 75402, 214839, 75799, 127233, 99536, 63089, 219441, 23004, 611, 27684,
    184868, 10484, 117780, 226091, 11108, 23680, 9774, 131678, 27842, 252579, 23139, 257209,
    206089, 171029, 105013, 286890, 219778, 289232, 105286, 31953, 181596, 88571, 211385, 179461,
    308086, 324732, 309345, 46817, 326296]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [221771, 37199, 75402, 102349, 63089, 127233, 99536, 23004, 22344, 48199, 206089, 153559,
    119840, 214897, 30149, 11114, 251773, 181596, 253411, 132104, 154444, 330359, 184289, 257429,
    307238, 179237, 179461, 308086]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [37199, 9080, 75402, 22513, 214839, 9263, 27684, 40838, 22686, 153141, 453, 64585, 75799, 80256,
    22704, 226091, 86716, 28727, 56226, 88930, 184868, 76468, 100792, 38145, 35341, 171029,
    105009, 184686, 240895, 63955, 11108, 164746, 23147, 257209, 206089, 326494, 89723, 92650,
    286890, 302554, 243328, 289232, 263266, 121841, 185800, 30309, 4316, 162891, 149529, 308086,
    273981, 324732, 218459, 323576]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [235624, 37199, 9080, 9102, 22344, 127233, 40838, 80256, 23004, 453, 22704, 153141, 22686,
    240895, 104120, 226091, 28727, 38145, 136682, 56226, 1067, 257209, 153559, 326494, 89723,
    171029, 184686, 302554, 243328, 275845, 263266, 13236, 58276, 211385, 121841, 119281, 198115,
    30308, 4316, 192427, 330359, 330379, 307238, 179237, 302916, 179461]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 221771, 102193, 63089, 22344, 37275, 27472, 49465, 126976, 89, 75494, 158858, 164249,
    102349, 22439, 103806, 246899, 127005, 127062, 27923, 22647, 129883, 83092, 170260, 203532,
    222129, 144827, 75566, 249173, 169, 127233, 50849, 53925, 75989, 89241, 246917, 33633, 80256,
    38334, 23006, 389, 252542, 31077, 113787, 86771, 214897, 51096, 270115, 241999, 203310,
    136166, 235663, 48254, 646, 466, 76002, 55571, 83400, 258396, 250783, 114094, 224199, 83363,
    86890, 33683, 1319, 76647, 234895, 10484, 164659, 23393, 54584, 23525, 222179, 1566, 77949,
    56158, 103907, 136926, 76632, 219579, 201546, 28131, 10290, 30149, 80792, 160537, 828, 35369,
    104922, 51315, 23610, 1524, 236598, 134582, 127355, 1583, 120443, 120406, 214379, 27880, 1088,
    82359, 247046, 276282, 24310, 207050, 226237, 111164, 1734, 93560, 156086, 314648, 271107,
    101503, 128060, 12286, 102883, 65942, 188974, 243496, 252333, 130332, 24256, 85869, 55734,
    103998, 120569, 114349, 111580, 80612, 77247, 76891, 82397, 103891, 2291, 166702, 215618,
    160629, 25137, 185219, 236201, 327380, 100379, 57698, 147468, 120761, 165316, 308638, 247351,
    144272, 42139, 134964, 266717, 3451, 261871, 202483, 276382, 65984, 78178, 275845, 138425,
    25513, 190145, 189005, 57338, 147954, 57406, 83727, 32431, 90227, 25644, 234953, 58850, 3813,
    166312, 52623, 165612, 220185, 166349, 58962, 93223, 148061, 138670, 260931, 155347, 49996,
    122411, 43598, 177034, 24127, 53226, 68808, 278602, 24741, 34457, 11045, 77975, 87378, 53308,
    131803, 226350, 29014, 11752, 200353, 39008, 222305, 128269, 198221, 66696, 251072, 88502,
    147893, 115199, 128328, 40530, 122269, 4563, 175731, 101783, 94200, 52038, 175774, 220199,
    106275, 207476, 48581, 200298, 12681, 156283, 266971, 135283, 220235, 223725, 207488, 224383,
    41908, 67125, 147703, 256362, 35410, 211385, 152234, 186290, 297719, 270213, 123081, 230723,
    12814, 220332, 32516, 156445, 122646, 93301, 92444, 323392, 106654, 87351, 132557, 190357,
    68830, 13033, 203755, 103580, 39365, 164050, 163331, 3570, 223676, 128316, 138527, 209299,
    93198, 2865, 119181, 101744, 261932, 249502, 145995, 171346, 257628, 243623, 177583, 66958,
    93958, 3907, 122374, 181794, 28322, 282508, 41934, 13851, 42898, 101377, 243826, 156488,
    138787, 186080, 115467, 192387, 106883, 222612, 329335, 238333, 330270, 115648, 139028,
    251199, 257946, 251864, 156883, 262600, 274918, 329950, 309635, 237206, 296507, 330390,
    177950, 312040, 308921, 330406, 154563, 174049, 330419, 253673, 88784, 210291, 227341, 107244,
    90595, 263707, 330442, 257163, 54694, 306394, 330455, 223876, 116408, 44274, 202801, 257429,
    204284, 330476, 167336, 203475, 171919, 330483, 244454, 90667, 263872, 167505, 198721, 330503,
    94653, 275411, 94670, 330513, 330541, 273343, 116816, 330546, 70444, 273344, 217038, 94934,
    129736, 95016, 193226, 140061, 330563, 233512, 178756, 178779, 266196, 6198, 257744, 304230,
    305334, 330579, 327409, 196396, 213913, 302713, 135459, 238994, 328091, 330593, 211229,
    257510, 316887, 6507, 309070, 258037, 261338, 323300, 258143, 212549, 162980, 228283, 330615,
    308758, 45493, 212603, 306655, 217405, 330625, 305421, 71759, 287910, 330651, 140395, 262045,
    298334, 314059, 330664, 273634, 261093, 325393, 204643, 204669, 254435, 305445, 278219,
    292120, 152437, 183430, 179237, 302898, 250998, 96058, 330674, 264343, 164156, 124945, 305524,
    96321, 179461, 96339, 217880, 249955, 60969, 269120, 274032, 237181, 236657, 330699, 163351,
    310660, 33055]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [287137, 46468, 309295, 231574, 201941, 330707, 160380, 303011, 305626, 330034, 330724, 84967,
    221080, 213087, 330743, 293241, 305637, 141401, 229135, 35464, 282275, 73348, 248377, 158676,
    125675, 73384, 282678, 194330, 79796, 305659, 172338, 73438, 330759, 285066, 218333, 19976,
    267188, 303115]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [37179, 35, 54784, 29829, 27593, 22356, 75452, 52749, 63124, 242783, 257021, 99536, 75485,
    29956, 9139, 27451, 48199, 279, 119988, 119940, 50736, 40838, 119860, 249185, 34202, 85520,
    129384, 50764, 9513, 85829, 40849, 240167, 219530, 104148, 344, 63284, 219676, 219693, 86304,
    40901, 120026, 24274, 91696, 250422, 127598, 50978, 282399, 281754, 83306, 250458, 56201,
    39140, 203618, 31373, 103488, 136966, 27868, 88918, 164918, 83174, 129454, 10422, 23374,
    64490, 241199, 109633, 154088, 185545, 56526, 24018, 24453, 209266, 25754, 52120, 252673,
    160921, 260710, 101087, 38483, 101421, 28405, 219707, 75830, 134934, 104550, 64515, 159059,
    37355, 104633, 77265, 309560, 243145, 80477, 175692, 11205, 235053, 138390, 251773, 131994,
    164032, 132350, 176561, 147935, 33985, 147945, 232739, 83896, 250531, 156234, 121669, 278710,
    232753, 243662, 51564, 58534, 105526, 165705, 48808, 165729, 112845, 88547, 13648, 138305,
    329765, 156722, 94303, 184289, 106966, 186317, 266417, 161937, 115902, 273084, 107149, 113136,
    16067, 307738, 111400, 308833, 264318, 72633, 254614, 96314, 262069, 308124, 248297, 274014,
    274027, 315071, 46620, 19372, 260080, 8464, 26770, 46778, 330769]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [75402, 40290, 33565, 63177, 22533, 232518, 83120, 22726, 313282, 22809, 136890, 103433, 154036,
    275103, 222159, 80333, 119726, 50878, 63533, 10158, 28069, 261450, 92650, 48523, 235511,
    226928, 27524, 200883, 112246, 63955, 65025, 164846, 147226, 154127, 56978, 219848, 4936,
    314516, 249893, 308086, 306128]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [40290, 91389, 63177, 117, 22809, 155481, 222159, 154036, 28069, 27524, 80333, 50878, 63533,
    10158, 1179, 1297, 130387, 159415, 137150, 98452, 200891, 80490, 112246, 51706, 50934, 1236,
    41317, 84068, 89412, 209817, 32198, 65025, 164846, 215310, 48535, 272976, 88713, 37457, 4936,
    281823, 94512, 69519, 249893, 124732, 264477, 125291, 26731, 314598, 213113]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75379, 61, 230800, 75402, 91389, 22726, 275103, 63887, 98452, 119726, 55262, 155481, 261450,
    164587, 226928, 80333, 237874, 92650, 80842, 144514, 192207, 4936, 262392, 308086]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [75379, 61, 230800, 91389, 31055, 275103, 222159, 75696, 225903, 155481, 127152, 98452, 119726,
    85334, 63937, 261450, 226928, 99633, 63887, 50934, 1061, 1179, 32198, 164587, 252420, 192207,
    94512]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [37179, 35, 246884, 27593, 9154, 91389, 117, 52749, 29956, 40789, 75485, 22624, 279, 242783,
    48199, 119860, 27451, 249185, 80336, 31055, 129937, 34202, 30944, 31431, 50736, 258502,
    119940, 113757, 34832, 50878, 222159, 50978, 127152, 9513, 137150, 99560, 33738, 120026,
    91364, 91710, 31373, 127598, 86304, 99550, 111874, 83306, 83731, 219530, 159001, 130387,
    98452, 75696, 88426, 63284, 344, 85334, 39140, 219676, 31357, 31326, 200891, 101427, 209817,
    32198, 206425, 219813, 24018, 129454, 28405, 84068, 111140, 89412, 1297, 219693, 83504,
    159415, 40445, 209266, 253397, 252673, 112246, 51706, 50934, 63768, 104975, 27868, 23358,
    23374, 10222, 104550, 260794, 118018, 235053, 53363, 161583, 272976, 138390, 231751, 147505,
    132350, 122070, 247552, 234935, 176575, 147935, 311086, 102766, 88713, 232749, 83874, 58469,
    121669, 132435, 243662, 163637, 102268, 166878, 243900, 51564, 122396, 148100, 258853, 231810,
    106325, 58534, 37457, 253421, 192207, 144731, 25754, 53215, 105610, 94303, 184289, 178060,
    167052, 148683, 294923, 174125, 208059, 179225, 179262, 254612, 124732, 235331, 327447,
    308124, 248297, 213010, 308211, 264477, 46620, 202340, 201975, 125291, 323170, 125439, 260121,
    314598, 213113]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [40290, 257021, 9139, 63177, 85520, 40838, 230854, 313793, 250422, 129384, 27524, 154036, 80333,
    75452, 83161, 164752, 101087, 24274, 91907, 164918, 181694, 2817, 156234, 165705, 314590,
    262390, 315071, 330788, 161527, 19372, 264524]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [75379, 54772, 257021, 50705, 40290, 27552, 230854, 63177, 54923, 83161, 145488, 181694, 2817,
    8065, 81900]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [75379, 61, 257021, 230800, 9139, 50705, 129384, 22686, 40901, 99633, 53974, 56201, 63937,
    164587, 160950, 252420, 181694, 164032, 8478]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [75379, 54772, 61, 9139, 50705, 40290, 27552, 129384, 230854, 22686, 54923, 158926, 83161,
    98446, 99633, 252112, 8065]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [37179, 75387, 61, 230800, 9102, 22364, 52749, 9139, 22704, 63124, 91364, 242783, 75485, 279,
    119988, 119940, 50221, 129937, 202235, 40901, 201535, 22726, 111937, 50736, 54993, 9513,
    225680, 453, 31810, 22686, 86932, 40849, 99633, 50251, 275103, 129384, 119726, 225903, 181312,
    164587, 237911, 98437, 632, 91906, 48350, 98452, 120026, 160921, 27868, 155481, 63887, 56119,
    51808, 260710, 56201, 127972, 101392, 163078, 104550, 76372, 196252, 82519, 196192, 210620,
    43109, 98821, 2010, 164918, 243453, 153170, 226203, 251773, 226928, 14883, 89036, 87649,
    10422, 234847, 101421, 76791, 38727, 63970, 1479, 202453, 54004, 3274, 65093, 77265, 12088,
    197908, 197951, 80477, 155560, 316217, 145849, 56971, 121605, 102961, 25467, 185612, 290603,
    234935, 138502, 134281, 4024, 192207, 253292, 88547, 13836, 14908, 123173, 51622, 181601,
    42937, 287350, 192427, 94303, 238354, 161899, 139190, 330806, 260960, 107149, 321660, 291342,
    242070, 240544, 216891, 174277, 72633, 330824, 231295, 8478, 19441, 264580, 274133, 96986,
    330844, 46977, 88105]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35, 82023, 27451, 29881, 29829, 33573, 29956, 344, 75452, 40838, 219693, 237279, 145396, 85829,
    252673, 1067, 207397, 209266, 3640, 13652, 161937, 115902, 330379, 291217, 308833, 260080,
    19407, 330769]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 40268, 27593, 27451, 31055, 34202, 33573, 29956, 29829, 91413, 344, 37227, 127152, 91696,
    86304, 75696, 160906, 1061, 109633, 85334, 83306, 50934, 10222, 10978, 219693, 31357, 64826,
    51362, 252420, 219813, 80950, 105245, 247552, 3640, 129524, 147694, 329765, 330860, 161937,
    115902, 236913, 94512]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [52524, 82023, 40268, 82038, 75452, 33573, 48199, 63284, 344, 242980, 161540, 9224, 113750,
    28727, 98421, 160906, 240895, 243045, 136682, 56226, 11114, 83558, 237279, 31357, 89723,
    25108, 252420, 302554, 137542, 105245, 189077, 32009, 43859, 4044, 213808, 67253, 111616,
    173624, 172907, 161937, 330379, 291217, 139657, 307238, 19379, 19407]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [82023, 40268, 27451, 221452, 31055, 158887, 127152, 48199, 113750, 9224, 242980, 35629, 34202,
    63284, 161540, 160906, 50968, 136682, 240895, 215103, 75977, 243045, 86304, 91872, 302540,
    252420, 219813, 137542, 28727, 219707, 1061, 1179, 10986, 83558, 219693, 31357, 51362, 89723,
    25108, 302554, 24018, 189077, 43859, 129524, 123148, 111617, 173624, 115902, 308681, 236913,
    275404, 275779, 288371, 330872]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [75387, 75437, 61, 230800, 9102, 9154, 27451, 9139, 50705, 48199, 249185, 31055, 54829, 91413,
    129384, 22704, 127152, 22686, 22624, 75696, 53974, 50736, 453, 63861, 158887, 98452, 111874,
    38394, 99633, 235643, 119840, 214879, 88426, 160906, 225903, 226089, 85334, 33615, 27868,
    209123, 55983, 50968, 163437, 185168, 237909, 83306, 80782, 155481, 76453, 111510, 164587,
    86304, 91872, 63887, 56201, 39136, 215103, 86934, 35629, 243045, 31357, 224310, 129454, 91906,
    23473, 54004, 34348, 82519, 275333, 252420, 219813, 251773, 234935, 66125, 56119, 51706,
    101392, 251606, 219707, 134156, 1236, 202552, 30179, 10222, 10986, 56031, 48350, 3274, 160950,
    196192, 101005, 231422, 170678, 197951, 271141, 24018, 231751, 80962, 132350, 247552, 196829,
    231768, 105320, 102766, 93169, 159273, 153944, 161805, 192025, 43653, 14946, 10001, 136966,
    1061, 1479, 37939, 1297, 219693, 185444, 51362, 56693, 53292, 65775, 41584, 146581, 191616,
    236858, 131096, 303264, 86075, 225764, 197908, 83508, 120961, 31893, 226203, 24453, 152775,
    147505, 122070, 135150, 176886, 223653, 147935, 272923, 3638, 251616, 253421, 42653, 129524,
    192207, 114678, 257644, 25754, 3010, 106523, 122574, 77647, 34022, 275311, 222063, 13836,
    14908, 198065, 78642, 123148, 285227, 165080, 156502, 172916, 329765, 243943, 192427, 327524,
    321836, 222650, 115902, 308681, 4989, 36526, 236913, 174125, 182099, 91215, 16686, 238689,
    244505, 242070, 236364, 241586, 308723, 302682, 143562, 71485, 300987, 179225, 179262, 254612,
    268834, 327447, 273961, 330824, 8478, 125439, 19441, 260141, 19630, 214740, 248342, 206282,
    312514, 303680, 275599, 189706, 169066, 258359, 19863, 330872, 230420, 248405, 213182, 141700,
    153677]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35, 37179, 119940, 34202, 27593, 119988, 30944, 222159, 201535, 29956, 22356, 129937, 40901,
    9513, 242783, 279, 91710, 119726, 120026, 51808, 22372, 75485, 344, 252673, 24274, 50934,
    101427, 104550, 111140, 31810, 275103, 64826, 215717, 56971, 164032, 290856, 105245, 290603,
    226928, 144731, 53215, 94303, 72633, 124732]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [37179, 54772, 246884, 214824, 34202, 50221, 29956, 54923, 27593, 119940, 279, 34832, 154023,
    22372, 30944, 75485, 91364, 27552, 91482, 101427, 28101, 240812, 242783, 158926, 31326,
    252673, 137150, 40956, 200891, 83731, 65027, 156033, 28504, 188813, 311086, 68311, 252112,
    277381]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [40268, 119940, 82023, 27593, 22372, 29956, 50221, 22364, 75485, 28101, 40901, 91364, 161540,
    9513, 37556, 9224, 209078, 302540, 80591, 63124, 221452, 40956, 98437, 120026, 54833, 214919,
    240895, 234847, 111140, 75977, 275103, 10938, 51808, 121605, 311086, 225680, 28727, 127972,
    10184, 23375, 64030, 163078, 104550, 31810, 64826, 89723, 210620, 57691, 25160, 41630, 302554,
    183227, 51916, 53215, 122609, 175809, 132152, 78933, 275404, 33115, 224693, 229174]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [246884, 82023, 63111, 54923, 40331, 27593, 22372, 22364, 28101, 222159, 34832, 37556, 154019,
    40901, 63344, 9224, 31060, 158926, 40956, 9989, 32175, 120458, 80591, 214919, 89535, 240812,
    181311, 120026, 10184, 234847, 75977, 275103, 221823, 175809, 54833, 221452, 89723, 326500,
    2396, 166084, 302554, 219778, 155590, 51808, 2113, 15267, 276345, 51916, 66769, 238110, 53215,
    13758, 81491, 68311, 275404, 251333, 259910, 252112, 33115, 224693]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [37179, 75379, 37199, 9080, 82038, 61, 37275, 126984, 22513, 52706, 129937, 29881, 40838,
    109539, 50217, 214854, 153141, 27684, 37847, 22583, 224032, 169991, 31016, 119940, 127152,
    161540, 113750, 9224, 158926, 389, 23207, 111937, 113791, 117780, 53925, 27600, 27639, 225688,
    41080, 226091, 145495, 242980, 63626, 146381, 134076, 37874, 37242, 127075, 252301, 206996,
    133618, 160520, 31602, 261450, 257209, 83755, 127607, 38470, 100340, 224199, 112039, 64725,
    170382, 23930, 10577, 100792, 10314, 56226, 309629, 158994, 226141, 28183, 206089, 89384,
    131620, 37981, 1028, 30179, 266023, 23610, 28727, 22908, 10855, 103984, 114349, 56051, 38941,
    260708, 265794, 164663, 222211, 1088, 82359, 64515, 75882, 56119, 127972, 55840, 134156,
    10223, 105100, 137659, 209991, 303827, 215289, 237292, 12401, 275357, 127663, 80792, 99710,
    196252, 238171, 154067, 11162, 89723, 156086, 215269, 247309, 153764, 87210, 252347, 129612,
    191693, 252839, 165462, 24526, 114250, 128171, 28565, 101219, 293956, 111177, 11993, 57926,
    42422, 104903, 166290, 88969, 190073, 276261, 188853, 49603, 41502, 315117, 98648, 238036,
    176396, 309560, 241649, 1806, 236739, 65392, 65848, 286890, 25243, 80477, 165372, 65417,
    302554, 50353, 120963, 261871, 165008, 121039, 236676, 166229, 87225, 11260, 153752, 11905,
    240360, 77449, 35985, 98850, 105961, 112517, 283078, 330889, 25465, 195435, 192141, 58055,
    222380, 147360, 210173, 101676, 101683, 112619, 57320, 237315, 176583, 222454, 119131, 4563,
    242376, 38085, 211942, 41932, 320559, 87649, 115433, 270165, 114888, 77759, 137917, 110331,
    160674, 84002, 289301, 166677, 43083, 64826, 173765, 87418, 130482, 127832, 317117, 25513,
    81391, 190145, 263266, 122109, 25552, 189062, 130504, 31926, 185978, 115122, 252894, 13267,
    164075, 143330, 226873, 317387, 66103, 186008, 234935, 176882, 83864, 261491, 210630, 226437,
    147991, 231786, 25741, 226651, 166933, 135318, 48870, 185382, 14908, 94001, 67253, 39073,
    170841, 242038, 270311, 32069, 290980, 242052, 89078, 177161, 132553, 106708, 238315, 190349,
    181825, 93380, 115530, 189956, 138823, 81563, 202728, 15003, 57529, 136765, 81597, 25946,
    4260, 181874, 24977, 224903, 54196, 25952, 207346, 4316, 147752, 12954, 159655, 83847, 115033,
    231753, 181678, 81375, 200353, 135034, 12609, 290865, 115136, 232828, 37644, 128328, 176599,
    243385, 57361, 222591, 87514, 159571, 303766, 129651, 112816, 78447, 303791, 303802, 66150,
    68119, 287295, 52055, 67069, 138706, 161817, 122581, 253095, 24761, 171600, 94032, 287203,
    25876, 15032, 323067, 160688, 203715, 160971, 207360, 303872, 32159, 25065, 227043, 160741,
    275858, 303897, 216221, 258941, 192463, 94338, 148413, 258983, 183924, 303951, 317456, 106966,
    330904, 241745, 156883, 107001, 321986, 159915, 4989, 287407, 330925, 285469, 330936, 304051,
    261545, 100128, 285532, 190476, 330951, 211164, 148841, 198576, 16292, 49056, 225948, 202805,
    116478, 148896, 139661, 304122, 304134, 139738, 5624, 304172, 186494, 16606, 216750, 330965,
    149088, 330990, 330995, 227629, 16812, 204298, 116756, 178396, 238674, 167523, 36625, 100497,
    227793, 238750, 331016, 331033, 44636, 331049, 116971, 116980, 212366, 220622, 5971, 331060,
    183380, 5994, 291476, 124625, 96016, 194049, 316733, 124736, 206045, 245425, 60555, 104088,
    330195, 254706, 79597, 124945, 236057, 60740, 153846, 280718, 282000, 125011, 304565, 240658,
    252119, 331078, 331101, 79811, 125702, 49205, 205195, 172420, 290566, 191008, 187769, 289008,
    189734, 331111]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [97146, 281054, 218459, 61620, 218510, 191515, 169185, 323576, 304598, 153872, 304617, 33252,
    262201, 20221, 81976, 8981, 274211, 246071, 97446, 331121, 303728, 103286, 274985, 299086,
    304643, 180294, 223238, 142047, 326228, 203064, 205388, 324076, 330130, 231936, 304751,
    260397, 20634, 329876, 239829, 99464, 330242, 234498, 210553, 196034, 234537, 282341, 108217,
    40104, 218882, 218907, 251478, 292808, 274379, 274743, 230552, 231029, 264925, 47640, 331144,
    184556, 331166, 232357, 108918, 142495, 331169, 246620, 307208, 278398, 279258, 304867,
    314982, 142581, 331186, 21825, 331210, 50622, 322808, 316345, 317264, 169736, 331216, 109233,
    331247, 326267, 49376, 323391, 117619, 281643, 281657, 331256, 126833, 151861, 136102, 301637,
    133567, 325590, 99527, 80157, 142941, 205662, 63083]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [261381, 22297, 27510, 230800, 75475, 22364, 52749, 27488, 127002, 85308, 131335, 158858, 75494,
    151904, 100672, 242797, 214839, 169953, 50849, 75760, 119891, 33573, 40849, 40909, 54853,
    246916, 145396, 131699, 50764, 214906, 9263, 297185, 27699, 103767, 82101, 160452, 99564,
    54993, 34280, 130017, 202235, 27670, 31431, 143016, 103378, 85365, 506, 22862, 48226, 75731,
    63284, 163060, 23715, 278676, 63687, 267253, 342, 23097, 144695, 98437, 308, 52552, 1365,
    221463, 82139, 285132, 85829, 63403, 34457, 24270, 27858, 315092, 214379, 64585, 1357, 28365,
    2135, 1148, 249246, 10772, 120237, 38555, 237925, 203543, 160487, 81038, 30128, 155469,
    104492, 64030, 23882, 63970, 1496, 104254, 159084, 307455, 48521, 195300, 138502, 1389,
    104434, 101421, 80782, 24293, 35615, 171020, 120407, 23378, 163078, 202453, 91791, 10868,
    88940, 104572, 23147, 10071, 164823, 156054, 165256, 266036, 215420, 210055, 290440, 197951,
    229994, 304928, 2656, 120711, 119593, 106023, 258757, 176539, 3570, 84216, 226896, 13378,
    31784, 122554, 156015, 66416, 80401, 101083, 38927, 251606, 101112, 38727, 230885, 103513,
    170504, 164744, 170387, 323544, 171029, 65093, 1771, 325874, 103895, 105009, 76907, 120842,
    287110, 81278, 231453, 197836, 326459, 29025, 166213, 53121, 41712, 83835, 172887, 39313,
    49945, 30259, 276323, 12015, 220164, 231466, 190141, 163580, 106009, 92968, 202598, 302607,
    128269, 147386, 111206, 105245, 81398, 15311, 81415, 32325, 31953, 33985, 230917, 36324,
    190273, 58296, 283109, 4040, 266844, 203706, 111353, 85496, 29284, 287350, 237690, 132600,
    30536, 156541, 15514, 261942, 68417, 15069, 106806, 39685, 36495, 42999, 173669, 127937,
    85726, 315137, 14179, 285270, 330359, 154508, 100432, 331279, 325927, 162802, 207653, 305062,
    233082, 161937, 312040, 308921, 5716, 216956, 330238, 312193, 154741, 323481, 186737, 268801,
    330010, 308086, 254798, 274027, 60961, 324722, 286291, 194330, 266789, 19888, 133131, 325109,
    293158, 296033, 79860, 323198, 321169, 169202, 184104, 174996, 61659, 97255, 331282, 97614,
    40019, 218862, 180421, 33369, 307146, 142419, 199834, 194938, 325292, 279110, 21793, 34139,
    142815]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [221772, 75452, 75402, 9179, 30978, 29829, 63119, 22428, 9329, 31059, 22439, 103806, 219441,
    75719, 235652, 30992, 54912, 55410, 29840, 37252, 27963, 119726, 240167, 215201, 130283,
    103465, 252579, 11083, 136179, 98619, 206062, 38344, 86807, 89398, 55625, 51365, 138112,
    169971, 9515, 63883, 112231, 27842, 30203, 41392, 82518, 3286, 235511, 103538, 190220, 101049,
    189018, 253004, 106055, 103614, 31969, 43336, 181598, 32382, 206474, 121869, 29304, 222614,
    157011, 167244, 198868, 179470, 265688, 199860]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 52524, 75452, 164249, 75402, 29829, 54912, 22704, 27923, 83535, 22439, 453, 103806, 119988,
    9269, 30992, 632, 63641, 63124, 37288, 38334, 99633, 75989, 119726, 117811, 30075, 86718,
    34772, 241199, 11083, 38145, 9515, 101392, 1479, 55861, 103465, 1319, 31373, 77265, 219778,
    257584, 200906, 189005, 77536, 181598, 121841, 68350, 106816, 222614, 192427, 192569, 276645,
    263725, 167244, 84589, 178665, 228730, 18526, 198868, 60920]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [38256, 221772, 221454, 30982, 75402, 214812, 75466, 63901, 22439, 22428, 63119, 284, 75719,
    29829, 235652, 203204, 9269, 246930, 103467, 83146, 75754, 86807, 312642, 200906, 2099, 82636,
    258503, 38344, 112231, 170976, 247047, 30203, 252579, 172817, 57892, 147475, 57108, 101049,
    12469, 232694, 222357, 138126, 31969, 57338, 181598, 93150, 206474, 179470, 326361, 265688,
    20899, 199860, 286719, 142683]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [38256, 3, 221772, 221454, 30978, 453, 284, 9269, 75466, 99633, 75719, 63119, 169981, 75754,
    10845, 91872, 112231, 241199, 201560, 173420, 2099, 222357, 203773, 231484, 233942, 179470]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 9102, 230800, 63124, 75475, 22364, 52749, 158858, 163200, 22704, 242797, 119988, 50798,
    169981, 99564, 9269, 9263, 22613, 54993, 202235, 22686, 99633, 104120, 50849, 119891, 38334,
    27764, 40901, 37200, 453, 22862, 257055, 23097, 100747, 63641, 76468, 119726, 80256, 75989,
    34780, 23715, 63284, 22726, 53938, 86890, 10938, 9407, 101392, 251656, 275103, 75731, 27858,
    104254, 197673, 76189, 98437, 63970, 302540, 164873, 98821, 29025, 24256, 160487, 240895,
    1552, 101421, 1479, 138368, 238206, 314648, 304936, 80782, 28431, 10845, 38504, 64030, 38729,
    202453, 91791, 1319, 215602, 23757, 171029, 261814, 65093, 210620, 77265, 184686, 290413,
    78141, 221823, 147187, 51808, 24453, 258757, 181601, 287350, 172907, 190357, 14097, 129705,
    202748, 118150, 67550, 165130, 130031, 34457, 80409, 104434, 56201, 38927, 171020, 248903,
    77975, 111164, 164819, 290440, 201560, 197951, 28504, 173420, 130332, 105925, 15199, 202598,
    297698, 93004, 302607, 67709, 37674, 3580, 138502, 66854, 13378, 31784, 176959, 78464, 253292,
    253299, 106515, 147434, 121841, 123173, 114845, 105733, 41975, 156500, 13959, 156541, 15069,
    36495, 42999, 127937, 4303, 315137, 30308, 40573, 276475, 222614, 192427, 330359, 327609,
    309198, 331301, 321980, 330806, 107149, 157010, 321660, 5646, 87882, 116749, 216891, 70444,
    16937, 84589, 208226, 331313, 118716, 186737, 217002, 317320, 204874, 330334, 308149, 169025,
    312837, 47102, 218346, 90860, 323198, 169202, 61680, 322641, 8971, 234352, 20287]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [52524, 9161, 75452, 246917, 27472, 27488, 33573, 75494, 91, 82101, 22439, 103806, 136153,
    41010, 151904, 155093, 143016, 27923, 342, 48226, 297185, 11083, 85365, 632, 176351, 64585,
    9139, 30128, 214379, 10290, 31373, 222129, 160452, 85829, 52552, 63403, 23378, 154057, 82139,
    266036, 82440, 48521, 260695, 38483, 1148, 1496, 23147, 54004, 82519, 103891, 105009, 326459,
    147510, 189005, 105245, 163330, 226896, 32009, 278743, 211412, 265305, 261942, 85726, 14179,
    100432, 161937, 209430, 159945, 238556, 312040, 331340, 253949, 240544, 162040, 154741, 18526,
    308086, 303708]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [82023, 52524, 9161, 48199, 221452, 40268, 33573, 75494, 27472, 103806, 246917, 91, 22439,
    136157, 41010, 100667, 143016, 158954, 49465, 342, 27923, 85365, 10290, 1365, 83363, 219693,
    176351, 214379, 9139, 160452, 1148, 35369, 890, 31373, 55312, 3274, 82440, 48521, 55061,
    51706, 103891, 226203, 190141, 138425, 260778, 232862, 14634, 105611, 200975, 119281, 261942,
    32124, 198115, 138832, 52629, 161937, 159945, 233167, 116408, 174283, 162040, 72633]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [221772, 40268, 221452, 102349, 246916, 48199, 151904, 75494, 40849, 89218, 30978, 155093,
    48226, 91473, 153248, 145396, 242776, 284, 214906, 75754, 52552, 169953, 85365, 64585, 10772,
    258503, 308, 63403, 2135, 223590, 1496, 10868, 35367, 214379, 166191, 55061, 1349, 1365, 1148,
    155469, 170504, 232153, 88940, 33858, 219693, 82171, 154057, 91872, 48521, 11643, 326459,
    226777, 147510, 203773, 163330, 236256, 32325, 36324, 106569, 85496, 67321, 285270, 115634,
    161937, 331346, 16319, 254798, 274963, 61107, 194330, 325109]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [82023, 40268, 221452, 48199, 102349, 27472, 169953, 284, 89218, 27660, 91, 136157, 27923,
    75754, 155093, 48226, 91473, 158887, 214906, 48304, 1496, 82101, 242776, 35367, 9139, 127034,
    219693, 10290, 91872, 55061, 33858, 176351, 82139, 237909, 82440, 226203, 32325, 38564,
    136682, 1586, 155469, 101112, 82171, 109901, 51331, 3274, 103895, 48521, 229994, 11643,
    166191, 203773, 236256, 114523, 223676, 94177, 232862, 196852, 173624, 175855, 200975, 115467,
    85726, 14119, 87715, 321513, 259334, 315463, 302912, 60932, 331371]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [38256, 3, 221772, 221454, 127002, 230800, 85308, 155093, 30982, 242797, 22862, 63901, 151904,
    152977, 169953, 75475, 75466, 52749, 284, 9263, 9269, 103767, 75754, 98437, 214906, 231721,
    202235, 252542, 214379, 64585, 75719, 27764, 10772, 63119, 101112, 28431, 91872, 236580,
    48431, 200910, 2097, 1349, 1365, 1546, 101083, 104434, 112231, 30128, 155469, 170302, 120407,
    63970, 287110, 83508, 65910, 173420, 134666, 197836, 215491, 2656, 51786, 120711, 231466,
    37388, 226777, 222357, 106009, 92968, 92976, 110007, 203773, 93004, 258757, 231484, 39402,
    32325, 33976, 227019, 31973, 145896, 94177, 36324, 203706, 100058, 85496, 233880, 286003,
    330010, 135636, 259879, 179299, 233942, 179470, 7882, 274027]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [103378, 131699, 31321, 52552, 38344, 453, 104492, 183521, 1429, 120237, 81278, 195300, 153272,
    77483, 190141, 134014, 316367, 18633, 60662]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [9102, 63124, 22364, 169981, 9407, 31321, 99633, 52552, 453, 302540, 316367, 60662]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [232511, 131699, 31321, 99633, 52536, 453, 50818, 183521, 1429, 247037, 302540, 153272, 134014,
    210187, 316367, 172844, 18633, 60662]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [22356, 232511, 9407, 31321, 99633, 206053, 453, 50818, 237868, 183521, 1429, 10436, 302540,
    43359, 172844, 18633]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [3, 82023, 40268, 164249, 9180, 221452, 48199, 102349, 22356, 242797, 30978, 152977, 27660,
    169953, 34223, 22625, 284, 22704, 136157, 9269, 129887, 246916, 155093, 163200, 89218, 86793,
    37200, 214906, 99633, 48226, 82101, 75754, 127034, 9263, 257055, 91473, 200156, 22613, 453,
    48304, 50818, 9749, 53938, 158966, 80256, 54993, 308, 63284, 27764, 76452, 232511, 9407,
    22734, 76468, 164556, 242776, 55061, 75989, 55329, 226166, 35367, 33858, 10972, 258503,
    206053, 203543, 197657, 219693, 197673, 91872, 98437, 34780, 1248, 219579, 82139, 302540,
    119111, 164873, 197869, 80409, 28365, 101392, 160930, 28049, 101112, 10845, 241197, 38729,
    223590, 1496, 98795, 197712, 210620, 48431, 2099, 29025, 166191, 33966, 32325, 94177, 202748,
    163670, 234864, 31804, 56132, 38927, 1586, 51706, 28431, 55637, 10436, 202461, 252578, 82171,
    203841, 165138, 109901, 176439, 3274, 111164, 138368, 226282, 165256, 206212, 165264, 34956,
    290413, 229994, 11643, 56380, 134666, 226528, 304936, 2656, 2691, 132257, 56985, 188976,
    105925, 37388, 226777, 106009, 222395, 138456, 203773, 93005, 13249, 236256, 226402, 181729,
    3595, 43366, 31784, 237959, 144028, 315208, 105453, 253265, 253299, 106515, 196852, 105635,
    200421, 68230, 85496, 156404, 173939, 13889, 230129, 175855, 200975, 57564, 85712, 148248,
    315137, 4847, 30308, 87715, 157010, 227269, 321513, 238649, 297949, 294759, 321660, 315463,
    163820, 17099, 233880, 315697, 179299, 233920, 317320, 150521, 18775, 231850, 239322, 61107,
    169128, 231929, 169255, 73726]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [38256, 221772, 230800, 75475, 169981, 22862, 9102, 237868, 10772, 63124, 75466, 64585, 202235,
    51808, 1365, 88940, 214379, 120711, 51805, 222357, 163330, 3580, 172907, 150480, 254798,
    282065]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [38256, 221772, 230800, 75475, 169981, 9102, 50798, 53037, 103376, 275103, 9139, 10001, 1636,
    89322, 100822, 237909, 197951, 196795, 120711, 51805, 51808, 226203, 3580, 223676, 172907,
    115467, 302912, 317178, 315758, 331371]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [38256, 221772, 230800, 85308, 27450, 75475, 22862, 237868, 75466, 202235, 31321, 64585, 10772,
    82318, 214379, 231721, 237909, 147124, 120711, 106022, 39402]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [38256, 9102, 75475, 22814, 50798, 215200, 103376, 53037, 82318, 117997, 275103, 64652, 131075,
    147124, 137807, 82334, 1636, 100822, 88940, 237909, 56840, 201560, 196795, 51805, 236290,
    83707, 252333, 34558, 192150, 3580, 223676, 115467, 236790, 14119, 302912, 317178, 315758,
    331371, 296089]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [3, 75387, 82023, 40268, 9102, 230800, 9139, 22364, 82074, 221452, 163200, 102349, 48199, 48254,
    50798, 9224, 136157, 9359, 214879, 170260, 203532, 127152, 129887, 169, 27684, 22704, 22686,
    153141, 158918, 75905, 335, 359, 22613, 98452, 31121, 75696, 9407, 34780, 9989, 160906,
    225903, 63442, 37200, 219517, 275279, 453, 34242, 144827, 9884, 9913, 229962, 185168, 33683,
    175566, 302527, 10938, 237874, 31357, 196748, 234895, 103409, 275103, 30187, 266023, 263234,
    302540, 237909, 136682, 155481, 890, 197657, 176351, 219693, 164556, 30064, 197673, 234864,
    1479, 170382, 23930, 240895, 38504, 117878, 38564, 80409, 63970, 1088, 63887, 1552, 51706,
    41243, 136926, 38941, 236598, 1586, 234847, 101392, 1297, 101112, 252578, 196220, 215326,
    247349, 2010, 232038, 290413, 40445, 152013, 276382, 171020, 100822, 173360, 248934, 210097,
    101503, 236841, 231422, 28883, 131803, 159203, 57735, 131096, 207118, 1886, 144170, 41471,
    240331, 232977, 144272, 215693, 82440, 102883, 196795, 11643, 302554, 302585, 226203, 57029,
    177195, 275317, 114188, 51362, 3274, 323544, 23757, 111164, 89723, 35725, 101454, 65111,
    89956, 138368, 103895, 279804, 266408, 56296, 327380, 147468, 261485, 195413, 56348, 201560,
    39204, 200317, 186141, 181426, 265375, 286853, 236870, 51808, 232172, 224416, 130332, 131176,
    176886, 223676, 189131, 186062, 119131, 144028, 4563, 68716, 128510, 165725, 129661, 68755,
    192207, 110244, 177016, 144765, 224383, 220264, 106515, 220299, 112884, 106569, 77647, 80979,
    226682, 156400, 181601, 105697, 171667, 4215, 133797, 306237, 94065, 276446, 202748, 118455,
    115629, 57601, 34929, 77986, 117962, 92108, 92761, 219778, 176841, 25601, 147566, 252894,
    102739, 211029, 176579, 138502, 257884, 232862, 105343, 43471, 99682, 93169, 43859, 226928,
    3004, 112845, 78439, 230121, 238135, 43620, 166926, 86447, 302627, 232189, 156354, 147434,
    48870, 122515, 4203, 278602, 297719, 28636, 173593, 29302, 183670, 24788, 32069, 170873,
    173939, 171600, 173624, 253362, 285215, 201404, 175855, 186080, 156500, 115530, 236788,
    237691, 35050, 202728, 78761, 156541, 115557, 119281, 191797, 68439, 102549, 220375, 159641,
    59125, 160688, 203715, 138832, 207346, 207360, 271263, 77901, 40573, 92751, 102939, 331386,
    203730, 231751, 80962, 25467, 284212, 81383, 138439, 156114, 234921, 202598, 12589, 295121,
    37674, 110040, 15357, 235093, 105351, 32357, 67714, 176959, 177341, 177616, 176628, 253299,
    303796, 112850, 3010, 25765, 202708, 24741, 276428, 113891, 248791, 106637, 106708, 115467,
    238315, 166596, 189956, 52132, 106806, 24977, 165936, 3188, 276475, 181950, 78933, 323557,
    331405, 205753, 36526, 331411, 157005, 5060, 107139, 210939, 233167, 321513, 148841, 49060,
    225948, 315324, 174125, 110611, 167324, 208059, 107466, 309216, 178276, 227535, 16666, 16672,
    275404, 291342, 294095, 275779, 331424, 198674, 36596, 44504, 331452, 331471, 94686, 118636,
    36625, 174283, 282800, 116833, 331033, 270011, 331481, 318798, 315459, 331495, 81745, 161441,
    331512, 167783, 329088, 163830, 331313, 153491, 32860, 186776, 160140, 304188, 140017, 236364,
    296536, 29484, 95158, 217115, 331522, 242647, 285752, 296546, 193275, 39781, 210340, 238841,
    228073, 249778, 287177, 244839, 123533, 259434, 182365, 331537, 302682, 270554, 327934, 45077,
    154774, 45114, 331556, 123621, 209903, 187046, 302302, 174414, 26419, 157716, 318702, 261592,
    172061, 204643, 317137, 145118, 223038, 45712, 157820, 331572, 275468, 302805, 189524, 79319,
    331595]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [140579, 225457, 331601, 150094, 268503, 331622, 329175, 30684, 144652, 193907, 273807, 302874,
    245169, 145781, 7698, 130164, 18348, 268677, 301810, 153510, 251647, 152425, 321572, 298589,
    331636, 152437, 183430, 194049, 60367, 191480, 124740, 245408, 206045, 248180, 302912, 187509,
    184065, 60530, 195886, 331650, 235577, 282441, 124919, 60633, 231850, 223059, 204892, 331677,
    179597, 331681, 8040, 331371, 146295, 46707, 168825, 290029, 135737, 33115, 73121, 303071,
    303072, 283902, 239537, 223162, 206889, 280917, 293468, 141403, 260141, 274127, 194317,
    331704, 272067, 26880, 331726, 269337, 317209, 146399, 331730, 331744, 303119, 61529, 61560,
    8816, 281026, 237492, 331761, 61606, 97195, 97279, 261183, 182703, 169242, 292568, 331781,
    33252, 8971, 8981, 224992, 234352, 20287]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [37179, 82038, 61, 27472, 91, 126984, 49465, 22439, 129937, 161540, 27660, 249173, 214854,
    235641, 22625, 33624, 158887, 111937, 75989, 27923, 113750, 98437, 98421, 100667, 40901,
    22726, 48304, 50849, 242980, 146381, 235663, 9735, 301, 51096, 579, 91872, 136166, 54993,
    63284, 225688, 164587, 80256, 38334, 31418, 31602, 10290, 27639, 127972, 224199, 222252,
    89243, 104922, 76057, 272806, 37981, 99633, 56051, 100792, 98821, 29025, 197869, 28727,
    260708, 56201, 1583, 55732, 23610, 210620, 287094, 145849, 236676, 134582, 22908, 104374,
    10845, 38729, 248903, 91906, 163078, 54004, 77207, 101120, 105100, 215403, 315117, 77265,
    252420, 197908, 120695, 165372, 56874, 304936, 137542, 24453, 4177, 93326, 243826, 287350,
    105733, 138797, 114888, 198115, 315137, 289301, 67550, 31079, 225847, 63914, 101421, 155469,
    114349, 28431, 80792, 77228, 214616, 77975, 92549, 188853, 309560, 162514, 197951, 80477,
    190141, 102961, 181678, 115122, 189077, 112619, 51916, 234935, 185691, 115199, 237192, 176599,
    176999, 263400, 52055, 49731, 138706, 66264, 147703, 156377, 152234, 186290, 123081, 14908,
    215930, 43664, 111616, 177161, 287203, 190357, 171703, 85505, 177487, 14097, 25952, 170953,
    330806, 323426, 313844, 321660, 154660, 171919, 330483, 244456, 167523, 227793, 238750, 70444,
    314677, 251249, 259334, 17099, 136387, 306738, 317320, 330334, 240668, 239322, 8478, 19379,
    19407, 331796, 316849, 256772, 19715, 331817, 194330, 49205, 141592, 248405, 141634, 231913,
    322641, 262877, 36899]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37199, 235624, 127005, 40838, 22513, 9080, 127233, 103806, 63124, 75494, 40849, 75475, 158858,
    50221, 270115, 119891, 258492, 164459, 52749, 23006, 202235, 33633, 86890, 53985, 83363,
    214379, 206089, 28183, 37275, 50736, 10184, 35369, 176356, 31373, 158994, 196252, 226237,
    25243, 55057, 265794, 156086, 121035, 163331, 290603, 261491, 40530, 223725, 78464, 67253,
    12814, 171629, 101377, 172907, 93380, 14119, 223876, 72597, 179461, 280733, 252119, 330844,
    274211]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [235624, 127005, 22344, 40849, 63124, 37556, 127233, 103806, 75475, 91473, 75494, 158858, 50221,
    270115, 127268, 163404, 258492, 202235, 23006, 127034, 170117, 222179, 33633, 258396, 35629,
    28183, 37275, 996, 35369, 83363, 86890, 30992, 50736, 214897, 164300, 34787, 23050, 144131,
    275117, 196252, 226237, 188960, 250783, 127355, 10184, 175465, 10986, 202453, 2291, 164918,
    121035, 219813, 196829, 58276, 49996, 283118, 105610, 211385, 12814, 13903, 285227, 4847,
    77885, 67520, 115902, 148854, 118641, 179461, 321051, 131292, 280733, 330824, 194244, 330844,
    141700, 218376, 152697, 47396]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [37199, 9080, 22513, 40838, 29881, 63124, 117, 242776, 75754, 242797, 75475, 50221, 202235,
    89218, 163400, 127034, 82101, 9263, 85826, 27764, 175465, 91473, 284, 31375, 37275, 48226,
    86890, 76468, 206089, 55061, 10577, 252634, 144131, 28183, 196252, 156086, 94177, 34457,
    75882, 56226, 103984, 134156, 131075, 226237, 2203, 11162, 117906, 25243, 65899, 320089,
    121039, 236256, 57320, 32325, 232995, 261491, 196852, 118137, 13903, 200975, 224903, 14119,
    160971, 4316, 115977, 304051, 139661, 316733, 315758, 47102, 205199]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [40, 9080, 22513, 29881, 40848, 40838, 127268, 103806, 246917, 75754, 54895, 163404, 127034,
    82101, 214980, 119840, 242776, 284, 89218, 85826, 164300, 117, 33633, 35629, 720, 232511,
    103376, 34787, 89535, 175465, 160537, 103943, 83363, 31375, 117906, 55061, 34457, 10184,
    53985, 120561, 215089, 219657, 54584, 76468, 252634, 206089, 131075, 275117, 226237, 11162,
    2291, 210173, 14400, 94177, 283118, 88548, 105610, 196852, 118137, 113913, 201741, 274531,
    267275, 263595, 208226, 44705, 245362, 179461, 284490, 73075, 292286]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [102193, 75437, 50206, 61, 91, 126984, 49465, 37556, 9154, 50705, 127062, 22439, 103806, 127268,
    91444, 27660, 31055, 117, 40901, 83092, 100667, 246917, 127233, 50857, 54833, 40848, 119840,
    119979, 129384, 85826, 158887, 170117, 255, 40331, 91473, 50736, 33624, 40956, 31077, 75989,
    27923, 88430, 318463, 258492, 33633, 314, 466, 235663, 127034, 80256, 89243, 76000, 164587,
    83248, 33615, 9969, 23006, 301, 80591, 103376, 99633, 164300, 53985, 232568, 76671, 144131,
    214897, 34787, 104922, 55734, 155469, 83363, 35629, 10720, 10184, 89535, 120569, 127433,
    91766, 720, 64057, 739, 99665, 719, 224310, 996, 34457, 1583, 27880, 104374, 230674, 175465,
    56051, 272806, 226237, 196192, 121357, 53111, 234935, 134582, 10001, 56201, 321721, 63914,
    23375, 23050, 80792, 23255, 91906, 160537, 215089, 23473, 10986, 235670, 1319, 54004, 77975,
    2203, 92549, 321444, 210612, 42079, 12301, 162518, 3451, 188960, 260760, 155590, 25308,
    164050, 51916, 196829, 147893, 115199, 237194, 122454, 4177, 195379, 13858, 270333, 31806,
    225847, 103907, 114341, 10847, 134156, 1177, 143106, 76372, 219657, 262536, 86984, 28793,
    196998, 114279, 98795, 2291, 98821, 53292, 12989, 271107, 65775, 120740, 232412, 236852,
    12286, 303264, 120795, 86075, 252420, 197908, 65417, 65930, 121039, 219813, 165418, 51802,
    138401, 275845, 147505, 14400, 247552, 251072, 231768, 3631, 94177, 128316, 77580, 159271,
    78464, 224217, 52055, 153944, 161805, 148183, 223753, 147703, 35410, 211385, 13758, 122574,
    282504, 152234, 186290, 270213, 123081, 253095, 14908, 78642, 12814, 242039, 101365, 225925,
    132152, 43664, 13903, 285227, 190357, 90361, 113913, 148226, 133837, 67550, 274531, 115902,
    36556, 237206, 236927, 331836, 44274, 182099, 91215, 171919, 267952, 330483, 273232, 273260,
    331847, 276224, 263872, 227663, 208226, 331867, 331873, 274803, 198772, 44705, 217038, 327186,
    251266, 190715, 95199, 266196, 123464, 326683, 304230, 306045, 303255, 133888, 60167, 79482,
    179461, 131292, 249981, 317816, 194244, 292286, 19407, 239526, 315859, 53767, 224693, 19630,
    196498, 248342, 303680, 282680, 248405, 239605, 229208, 141700]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [37179, 235624, 22344, 91364, 27451, 63089, 31060, 161540, 202235, 22647, 158858, 242980, 75494,
    249173, 22625, 222129, 51096, 258396, 27472, 240812, 54993, 98437, 22726, 136166, 50966,
    170203, 131619, 225680, 76791, 243045, 222179, 86771, 127972, 1236, 202552, 163078, 23610,
    35369, 64826, 185444, 237938, 24453, 189077, 3638, 49996, 41908, 175809, 275311, 5045, 148854,
    5346, 262400, 179225, 292120, 187393, 8478, 19379, 73348, 331817, 218333]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [40, 22344, 27451, 246899, 54895, 63089, 63111, 54829, 28101, 54923, 158858, 75494, 91413,
    29871, 22853, 222129, 31060, 120458, 22372, 34832, 55027, 136166, 120026, 76453, 41091,
    202552, 10222, 294843, 209123, 222179, 55334, 113820, 181311, 54638, 85869, 286881, 66769,
    235643, 86771, 83306, 164659, 28399, 10458, 56017, 88954, 77247, 225085, 166084, 164919,
    50667, 152775, 105257, 237120, 223653, 147935, 3638, 113862, 220235, 42653, 53215, 81557,
    161942, 262400, 268096, 251333, 292120, 239323, 8478]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [88356, 37179, 40, 22515, 54895, 242980, 242776, 22625, 34178, 98437, 29871, 63111, 235641,
    89218, 38729, 76468, 28399, 76791, 214616, 188853, 183035, 115361, 118137, 166456, 161942,
    5575]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [88356, 40, 22515, 54895, 27451, 54936, 34178, 160464, 158858, 54829, 63111, 242776, 29871,
    63089, 22853, 214944, 22625, 158874, 202554, 226, 89218, 181311, 143059, 183035, 237938, 1832,
    232511, 113820, 1636, 28399, 164710, 10458, 10222, 224949, 215424, 80864, 173723, 166084,
    53316, 92734, 152775, 58171, 66783, 237120, 3638, 106150, 115361, 161942, 268096, 44845,
    251333, 268251, 193959, 275715]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [37179, 37199, 9080, 91364, 246904, 22513, 40838, 29881, 126976, 27660, 54895, 232485, 242797,
    117, 251511, 242776, 9269, 161540, 50217, 22625, 37847, 40848, 163400, 129937, 75754, 146381,
    37576, 85826, 98437, 91473, 127034, 89218, 48226, 158887, 9735, 82101, 214696, 111937, 242980,
    27764, 158991, 267313, 31418, 31278, 63284, 103376, 80256, 75989, 48304, 215200, 38326,
    258503, 27639, 91872, 89384, 284, 54993, 55061, 206053, 82334, 64312, 252634, 31375, 232511,
    719, 55329, 76468, 206089, 226141, 37981, 99633, 225688, 88918, 53037, 100792, 144131, 164873,
    48431, 197869, 77173, 89322, 127972, 114349, 127433, 76793, 10845, 134156, 38729, 175465,
    103943, 183035, 119111, 117906, 98821, 287110, 147124, 304936, 32325, 43366, 94177, 106654,
    114888, 225847, 75882, 265794, 22880, 1028, 251608, 10161, 248903, 10223, 1509, 54012, 131075,
    30344, 165146, 105100, 2203, 11162, 321444, 266939, 210620, 11508, 112261, 137677, 191652,
    25243, 80477, 262303, 38965, 134666, 320089, 120864, 159108, 251736, 236676, 236290, 25308,
    37388, 181678, 236256, 112619, 33966, 51916, 272915, 101722, 235801, 242376, 2860, 263400,
    253265, 88548, 91130, 43609, 161805, 147674, 106469, 196852, 66265, 118137, 67125, 200945,
    13889, 111616, 42988, 190357, 278743, 137917, 113913, 325505, 294747, 185822, 181874, 85712,
    130128, 224903, 14119, 321986, 157010, 263595, 273109, 320741, 221931, 160836, 253880, 304150,
    321660, 193060, 227710, 275411, 163820, 271865, 295789, 316733, 317178, 317320, 315758,
    239322, 236657, 205199, 169128, 218346]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [88356, 40, 61, 91, 235641, 82038, 214854, 1248, 308, 224199, 37275, 170976, 160930, 24293,
    99710, 10577, 77975, 154067, 325881, 315117, 156086, 42079, 57320, 237192, 198115, 160963,
    87715, 304051, 139661, 294759]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [88356, 40, 61, 91, 235641, 235663, 82038, 91528, 720, 27472, 34178, 35629, 27923, 315117,
    53985, 215089, 83363, 325881, 42079, 237192, 115361, 105610, 198115, 274531, 272368, 159988]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [88356, 82038, 91, 27523, 214854, 76452, 308, 1248, 55606, 242208, 224199, 82171, 109752,
    197712, 294855, 170976, 226166, 99710, 215089, 10577, 154067, 93493, 188853, 325881, 226282,
    211299, 302185, 272822, 57320, 237192, 278622, 170843, 200975, 160963, 87715, 304051, 139661,
    294759, 94628]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [88356, 40, 61, 50705, 75403, 91, 235663, 91528, 34178, 27923, 109565, 35629, 720, 55606, 64365,
    83363, 10577, 197712, 42079, 122455, 293986]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [88356, 37179, 40, 22515, 9154, 61, 50705, 163400, 54895, 27660, 235663, 160464, 127268, 232485,
    117, 91, 34178, 49465, 242776, 22625, 158887, 255, 89218, 85826, 99633, 64365, 27923, 75782,
    83363, 35629, 29871, 48304, 720, 63111, 134156, 248903, 76468, 215241, 183029, 237942, 119111,
    996, 34457, 53985, 64146, 28399, 103907, 63914, 120561, 23375, 131766, 56051, 41422, 214616,
    86984, 165146, 48485, 98795, 321444, 102786, 165243, 42079, 85481, 32325, 14400, 237124,
    207450, 94177, 39468, 159271, 253265, 88548, 224217, 128513, 14806, 115361, 161805, 4177,
    66264, 118137, 166456, 293986, 113913, 148226, 201010, 321671, 161942, 237206, 312126, 273109,
    44274, 273120, 221931, 5530, 5575]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [82038, 27472, 126984, 235641, 109565, 98437, 27639, 164300, 242980, 100792, 15134, 190414]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [109565, 119979, 314, 164300, 113820, 242980, 27880, 28405, 221777, 64057, 196998, 196192,
    185884, 114678, 78464, 145583, 15134, 190414, 84516]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [126976, 109565, 98437, 258503, 27639, 55329, 242980, 158991, 91528, 28405, 221777, 1509,
    100792, 286910, 24189, 84516]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [109565, 119979, 98437, 258503, 380, 242980, 158991, 28405, 221777, 83577, 100792, 185884,
    192170, 145583, 15134, 24189, 190414, 84516]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo6.R02.PosZ
