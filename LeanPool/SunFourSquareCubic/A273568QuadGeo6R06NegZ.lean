/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R06Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R06.NegZ
/-- Packed bitset 0 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask0 : Nat := sunMask% [
  "72f3f2ffffff7667f6f222f23f26f33222f2b3f3f33f62f633b3f27f6ffff66ff63bf3fb3a32fa7676ff3f",
  "a6feffffff3b22f2ffffff76f6fe373ff37af22f7322ae7733f7f2226672262e7332fe72a2b77f6236ffff",
  "ff766f667f22267a32f67a326e7232267fa2ffffffff7b23feffffff76f66e773337ffffff77222af632e2",
  "f62262762622feaafag13/7b373767f6676222ffe33337e2a2a76f2f27fb3g11/efeffffff76f67f773f33",
  "32fa6e3f222efffffff3b37f33373f3262fe362f3f3f633f32336e766f6fffffffba3a3e3a222e32322e3f",
  "eafeg18/76f66g11/663b323abebaeaf66e66326662b2a2f232f7323f62b6ffffff766f66f22f327e76763",
  "a2f2ab2322a3fa2feffffff3b63f2ffffff76f66e3733337ff667fffffff622f3faaaeb32f62b3a22f3baa",
  "ebbffffffb7336f766f67322ff33a33333e262b3a32fffff2ffffffff3f22f3ffffff76f66ff73333f2f2f",
  "f33222a3e32eaf333fbffffff3222faf2227a3f62be767f6e7f7f7fffffffbbbabe3a222a76766e3fb3fff",
  "fffff3b26faffffff77f77f37333f3ff2223f622a3f62f2ff62663f76223ff2f23f66323ff2363f7362fff",
  "fff7ff2223f7232bf622abff2f23feafeg18/7fff6e7f77f7f3f733bbffbbg12/3337f73333f7f7f7773f7",
  "3b737bb73777f777373733bf3333f333bb33f333fb3ffffffff3f37f3ffffff77f77f373b3333fbf33f6ff",
  "afffffff2fff2322ff2722ef2322af2ff6af6babbfe766ff6322aff3b3bf33a2afbbabffaffeafeffffff3",
  "b2ff6ffffff7efefe373bf3b6f262ffffff3f62e2ffffff326e223262f63a62fa3f72ffbafbfeffffff327",
  "2227a7a32beeaaaffffff3fe2feffffff3b73ffffffff76f6fe3773f3f2f236fbaabaf622f2f22272f22f3",
  "2f222f2f2fa72ff723ffffffff66f76f62272fa323efa2fbaf23232ffaafefffffffb22f2fffffffefefef",
  "f337332f2feffffff7632fff232f6ffffff3632f73272f63ff2f6f777f677fff6323afefe76f63e32ffbab",
  "afe3fb6feffffff3b73f7ffffff76fffe7f33f777ff66332f2ef62fe2f27f6232ff22323ff27aff32ff6f3",
  "6babffaffffffbaefaa3a3f3a3a2f2a323f223ffffeffffff7f6ff6ffffff76ff6e37bf337efff63b3f3a3",
  "e3fe2fa3f633a3f763b3ff3babfbabfffbebabfeafeffeffe3f227a3f3f3a3f2b3b3f223fbffeffffffbbb",
  "ffaffffff7fff7fffffffbff3a2bf232ebfbbefff2362bf3733bf2bf2bf2332bf6337bf3372ff6f66bf232",
  "2ffbbbabfabeaffffffbfa3feffffffbff3f2fffffffff76fbf33f3fefeeeffeeee7ef6e6f777f7777f77f",
  "666f67666767f6677767766766f66766f66fffefe7e666efefeef7fe6feffffffffe6fffffffffefeee77f",
  "f7732f26233232a3622e2fa236232f622baaafaff23323f62b63a336a766f667666663ab2f23a336af3322",
  "23fb3ffffffff7f66f6ffffff76f66ef73b3333f6f2bbbeba3677f2f23e7277f6767236f232b632bf76363",
  "237f276ff7fbabfba3a36323a3f3affffff3fb6feffffff3b36f3fffffff7f77f3fb733feffeef7666e7f7",
  "7f7f76f66feeefefe66f6766e767f667676776676ff667666f67e7e767ff77f7676667feffeffffff7f66f",
  "6ffffff76ff6effffff32f23f7b22bf7e22fff22f7ff6263f3222ff3222ff3f62ff3e337f766fff7666fff",
  "ababfffffff3af23fbfa2ffffffff3b22ffffffff7ffe7f37333f32f2f23323fa3662f2f22ff3f227f23f2",
  "af33622f2bfebfe3f73ff766ff7b622f2febafa3a2ffa3f32f23fb2feffffff3b22ffffffff76f6fe3733f",
  "376f6e633f2eaf6f2f2f2f2e232f6a233f2f232fab27ff2f6b2f3e276ffe6ffffffbbf2b23af3aaffffff3",
  "ff2feffffff3bf2f2ffffff76f6fe37f3b3beff33ff3fbbbe2ffafe2ff23e2f323f2ff23e2f3abfefbe3e3",
  "f72ffffff3e2f327eff3fbe2f3a3f3f323fafffffffff3faff2ffffff7eff7e3f3f3bf2f2f2f7223af622f",
  "2ff2f66b22f2fb2a2f6b22f3fff6236b2b362fe6f66b33733ffffffbb223ab2b2f2bfb2feffffffbbaafaf",
  "ffffff6ff6fbf333b7ef66677e66e7676e6f67676766fe6fefefe7f66767ff6f676f7ff7f7f77f66666fe7",
  "67f7e6f6e777777ffe6feffffff7f66f6ffffff7ef66e77777732f2f33332fa3632f2fa3ff2babefa72f2f",
  "23a32f63ff2f63233f276fff672f2f23a32f2fffffff33ff3g12/3b32f2fffffffffefeffbffbf7f22a77a",
  "22af622eaf6226af6266affffffbeaeba3f623f373bfaffffff3622fa3e723a3ef22a36322a3fa2fefffff",
  "fbfaafaffffff76f66eg12/7f3a2a3e73e2f272633236623f36f23232ba3f723632b362ffffff323222fff",
  "fff3ab22a3b32623fb2feg18/76f66e37f33376f66e77666e7f66eefeeeee76667e7666feg18/766f6f777",
  "77f7e767e7e76eef7777f7ff6feffffff7f66ffffffff76fe6e7f777f"]

/-- Packed bitset 1 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask1 : Nat := sunMask% [
  "32f2f2ffffff7666f6f222f23f26f23222f233f3f33f62f63233f27f6ffff66ff63bf3f33a22fa7676ff3f",
  "a2feffffff3b22f2ffffff76f6fe373ff372f22f73222e7733f7f222667226267222f67222367f6236ffff",
  "ff766f667f22267a32f67a222e7232267fa2ffffffff7b22f6ffffff76f66e773337ffffff77222af622e2",
  "f62262762622feaafag13/73373766f6676222f7e32337e222a76f2f27fb3g11/efeffffff76f66f773f33",
  "32f22e3f222efffffff3337f33373f3222fe322f3f3f623e32336e766f6fffffff3a323e3a222e32322e3f",
  "a2feg18/76f66g11/6633222abeaaeaf666663226223222f232f2323f6236ffffff766f66f22f227e76763",
  "a2f2a3232223fa2feffffff3b22f2ffffff76f66e3733337ff667fffffff622e3faaaeb32f6233222f3baa",
  "abbffffff32336f766f67322ff33a32333a222b3232fffff2ffffffff3f22f3ffffff76f66ff73333f2f2f",
  "f33222a3622eaf333fbffffff3222faf2223a3f623e76776e777f7fffffffbababa3a222a76766e3fb3fff",
  "fffff3b22faffffff77f77f37333b3ff2223f622a3f62e2ff62623f66223ff2f23f62323ff2363f7362fff",
  "fff3ff2223f72323f622a3ff2f23fe2feg18/7fff6e7f77f7f3f333bbffbbg12/3337f33333f377f7773f7",
  "337333373777f773333333bf3333b333b333f333fb3ffffffff3b33f3ffffff77f77f37333333fbf3332ff",
  "afffffff2fff2322ff2322af2322af2ff6af6babbfa766ff6322aff3b3bf33a2afbbabffaffaafeffffff3",
  "b2ff2ffffff76fefe373bf332f222ffffff3f62e2ffffff3266223262f23262f23f62ffbafbfaffffff326",
  "2223a7232baeaaaffffff3fe2feffffff3b73ffffffff76f6fe3773f3f2f232fbaabaf622f2f22272f22f3",
  "2f222f2f2f232ff623ffffffff66f76f22232fa3232fa2f3af23232ffa2fefffffffb22f2fffffffefefef",
  "f333332f2f6ffffff3632fff232f6ffffff3232f63232f63ff2f6f677f676fff63232f67e76f63a32ffbab",
  "afe3fb2feffffff3b33f7ffffff76fffe3f33f776ff66332f2af62fe2f22f6232ff22322ff232ff32ff6f3",
  "6babffaffffffbaafaa3a3f323a2f2a323f223ffffeffffff7f6ff6ffffff76ff6e373f337efff63b3f2a3",
  "e3fe2fa3f623a3f223b3ff3babfbabfffbebabfeafeffeffa3f223a3f3f3a3f2b3a3f223fbffeffffffbbb",
  "ffaffffff7fff7fffffffbff322bf232abfabefff2362bf3733bf23f2bf2332bf6336bf3362ff6f66bf232",
  "2ffbbbabfabaaffffffbfa3feffffffbff3f2fffffffff76fbf33f3fefeeeffeeee76f6e6f777f7777f77f",
  "666f67666767f6676767766766f66766f66fefefe7e666efefeef7fe6feffffff7f66fffffffffefeee77f",
  "77732f22233222a3622e2f2226232f622baaafaff22323f6236323362766f667666663a32f23a222af2322",
  "23fb3ffffffff7f66f6ffffff76f66ef7333332f6f2bbbeba3636f2f2367276f6763236f23236323f76363",
  "237f276ff7fbabeba3a36323a3f3affffff3fb6feffffff3b36f3fffffff7f77f3f3733feffeef7666e7f7",
  "7f7f66f66feeeeef666f67666767f667676776676ff667666f67e76767ff77f7676667fe6feffffff7f66f",
  "6ffffff76ff6effffff32f23f33223f3622fff22f7ff2263f3222ff3222ff3f62ff32337f766f7f7666fff",
  "ababfffffff32f23f3fa2ffffffff3b22ffffffff7ff67f37333f32f2f23322fa3622f2f22ff2f226f23f2",
  "2f23222f2bfeafe3f33ff766ff73222f2fabafa3a2ffa3f32f23fa2feffffff3b22ffffffff76f6fe3733f",
  "376f6e633f2aaf6f2e2f2f2e232f6a232f2f232f2b23ff2b632f3e276ffe6ffffff3af2b23af2aaffffff3",
  "ff2feffffff3bf2f2ffffff76f6ee37f3b33eff32ff2f3a3e2ff2fe2ff23e2f323f2ff23e2f32bfefbe3e3",
  "f72ffffff3e2f323eff3f3e2f3a3e3f323fafffffffff3f2ff2ffffff7eff7e3f3f33b2f2f2b3222af622e",
  "2ff2f62b22f2fb222f2b22f3fbf6236b23362f66f66b33333ffffffba222ab232f2bfa2feffffffbbaafaf",
  "ffffff6ff6fbf333376f66677666e7666e6f66666766f66feeefe7f66767f66f67677ff7f7f77766666fe7",
  "67f7e6f6e777777ffe6feffffff7f66f6ffffff76f66e77777732f2f23332fa3632f2f23ff2babefa32f2f",
  "23232f23f72f63233f276fff63232f23a32f2fffffff33ff3g12/3b32f2fffffffffefebfbbfbf6f22a372",
  "22af622eaf6226af6262affffffbeaaba3f623e3633faffffff3622fa3e323a3ef22a36322a3fa2fefffff",
  "fbfaafaffffff76f66eg12/3f322a3632e2f232623236223f32f23232323f7236323362ffffff323222fff",
  "fff3a322a3232223fb2feg18/76f66e37f33376f66e77666e7f66eefeeeee76666e7666feg18/766f6f777",
  "77f7e767e7e666ef7777f7ff6feffffff7f66ffffffff76f66e7f777f"]

/-- Packed bitset 2 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask2 : Nat := sunMask% [
  "g20/baff3ff7ffbf73ffffffff3feag10/6fffffffff7fffffff72g20/bf32g28/77g14/7f7fffff77ff7f",
  "f7g23/7f7ff7fffff77ffff7fff7ff7g160/26g10/bfffff77ffff67g10/6fffff77eg15/3g11/7fffffee",
  "g166/eeffffbafbfffffffffeg18/efffffffbffffbffbfffffeffbbffag17/ag16/bbfbffffffff2g12/b",
  "g10/23feffbbfbffffff7f7feg15/bffeff677effffef7ff3g10/3ffeg14/bbg10/e7faffeeg10/7ff3fff",
  "2f2ff667afffe76fff7eg10/76ag15/affffebfeg36/bffffbg20/77ffffffff3f7bf7ffffffff7ff7fff7",
  "fffffffbfff3fbbf7fff7fbbg26/bfbbg10/eg14/bffeffbffeffefffbfaffebfeg12/bg13/ebfbbffffff",
  "ffbg13/eg32/efefffffff7f6fffff62ff7ff2fag24/7fff7affeafaffffffffe6feffffff7f73g34/eeff",
  "ffbeffffefffff66fefffafeg17/efffefeffffffffeffffffaffffag11/7g17/bbg22/bbffffffffbfb3f",
  "7fff3ff3ffff7ff77ffffffffbg13/73ffbffbff7fb7ffffffff3f73f7g14/bg129/bfbg11/bfffff7g11/",
  "bg26/e7f3f7fffff7f3f7g17/bffeg24/bf67fefffffffffbffbf7fffbf6ff2ffeffabf6fffff7fffff6ff",
  "6g11/affebfag21/3f7g12/bffbfbffffffffeffffffeeg15/eg11/efffffffefffefffffffeg10/efffff",
  "feg45/effeffeeg16/eefeffffffffeffeffffffffeffffffefeg11/efffeeg16/efeg42/7ff7f7ff3ff3f",
  "fbffbbf7f777ff7ffffffffbffffb7f3ff3g12/7ff7g10/bg15/bffffbg146/77ffffffff7f7bff3ffbff7",
  "g14/7g14/3ffbfffffbg26/bffbg10/bffbfffefffffffbfff7f3ff3af3ff3ffffffbg10/7ff7fff6faffb",
  "ffeff7ffafffbffffb3g160/7g15/3f7fffbf7fff7f7f7fffffffff7g15/7fffffff7f7g19/3g17/bg133/",
  "eefefffeg10/eg18/ef6ffffffff7ff7fffef6ff7fffff6ffeffffffffeefeffffffff7g45/bffffbfff6f",
  "f7ff2ff3ffaf77f77g14/7f3g11/7g35/bffbffffffffa7faffeg23/affaffffff7f7g12/7g12/7a3f7bff",
  "ffebfeffffffbffbfeg26/3effffffeffffaff3ff7ffff76f67f32feffffff7ff7efffffffbff76g11/7e3",
  "f7beg31/bg19/eeeg15/66feg20/7fffffffff7f7ffeffffffff7ffffffeffffffff7f76g20/"]

/-- Packed bitset 3 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask3 : Nat := sunMask% [
  "g20/beff3fffffbg13/eg21/7g31/beg44/7g40/7g182/eeg10/bg23/efffffffeg15/bg17/eeg166/eeff",
  "ffbffbg44/bffffffffbfffeg17/eg16/bffbffffffffag23/bfffffbg29/bffeg12/7g13/bffeg14/bg14",
  "/afffeg17/ef6fffefaffff76ffffeg11/6ag15/efffffffeg36/bffffbg59/bfffffbg36/bfbg38/eg11/",
  "eg12/bg16/bg23/eg42/7feffffffefffffefag24/7fff7afffffbffffffffeffeffffff7g43/beffffeg1",
  "2/efeg17/eg21/effffag29/bg33/bfbff7ffffff3g17/bg23/7fbfffffffff3g149/bfbg29/bg27/7fbf7",
  "fffffff7g19/bffeg24/bffffeg18/bffff2ffefffbfeg14/6g11/ag42/bffffbffffffffeffffffeg28/e",
  "fffffffeg11/eg199/7ffff7ffbff3ffbffbffff7f7g16/b7fbff3g12/7g34/bg156/7fffffbfffff7g29/",
  "7g52/bg11/bffffffffbefbffbg24/efaffbffefffffbffffffffbg177/3g11/7fff7g25/7g47/bg134/ef",
  "efffeg10/eg20/6g11/7fffef6g20/eefeg54/bffffffffeff7ffefffffff77g17/7g52/bffffffffaffaf",
  "feg23/affag35/b7g17/bffffeg26/beg11/eff3g13/beffffffff7g11/bfff6g49/bg40/eg30/7ffffeg2",
  "4/7g23/"]

/-- Packed bitset 4 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask4 : Nat := sunMask% [
  "g20/beffffffffbf77g11/eg10/7g17/77g22/36g28/77g23/7g29/7f7ffffffff77g11/7g160/66g10/bg",
  "11/67g10/effffff7eg15/bg11/7fffffeeg166/eeffffbffbfffffffffeg18/eg12/bffbffffffffbfffe",
  "g17/eg16/bffbffffffff2g23/3fffffbffbffffffff7g17/bffeg26/3ffeg14/bg17/eeg17/6f2ff66faf",
  "ffef6fff7eg10/7eag15/effffeffeg62/77g22/7ffffff7fffffffbfff7fbff7g33/bfbg11/eg23/effef",
  "ffffaffeffeg12/bg16/bg23/eg51/6fffff6fag28/7afffffbg11/efffffffff7g34/eeffffbeg10/6efe",
  "fffefeg17/eg21/effffbg11/7g17/bg23/bfffffffffbfbff7ffffffbffff7ff7fffffffffbg25/bg11/7",
  "ff7g14/bg129/bfbg29/bg29/3f7fffff7fff7g17/bffeg24/bf77feg18/bf6ff2fffffebf6fffff7fffff",
  "6ff6g11/ag27/7g14/bffffbffffffffeffffffeg16/eg19/efffefffffffeg63/effeg20/eefeffffffff",
  "effeffffffffeffffffffeg15/eeg16/efeg50/3ff3ffbffbff7f77fff7g16/3ff3g15/7g194/bg20/7g50",
  "/bg20/efffffffbffffffff3efbff3g24/6faffbffeff7ffbffffffffb7g160/7g23/7fffff7f7ffffffff",
  "f7g23/7g39/bg278/efffff6ffbffeg34/7g35/bffbffffffffa7fag26/affaffffffff7g12/7g12/7bfff",
  "fffffeffeg11/eg26/beg11/eg16/befeg10/eg11/eg17/eg31/bg40/eg35/eg48/"]

/-- Packed bitset 5 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask5 : Nat := sunMask% [
  "g20/baffbfffffbffbffffffffbfeg30/ag22/bag44/7g11/7g28/7g182/eeg10/bg23/efffffffeg15/bg",
  "17/eeg166/eeffffbffbg53/bfffag17/ag16/bbfbffffffffag12/bg10/bbffffbg13/eg15/bffeffeffe",
  "ffffff7ffbg10/bffeg14/bbg10/effaffeg14/bfffff7fffffaffff76ffffeg11/6ag15/bffffebfeg36/",
  "bffffbg47/7g11/bffffffbfffff7fbbg26/bffbg62/bg14/bfbbffffffffbg13/eg44/effffffbfffffef",
  "ag29/afffafaffffffffeefefffffffffbg40/bfffffeg12/efeg17/eg21/bffffag29/bbg32/bfbbfffff",
  "fffbg17/bg14/bffbffbff7fbg159/bfbg29/bg27/7fbf7fffffff3g22/eg24/bffffefffffffffbffffff",
  "ffbffff3fffffabfeg14/eg14/effeg21/bf7g26/efffffffeg27/efffffffeg11/eg199/7ffff7ffbff3f",
  "fbffbffff7f7g16/b7fbff7g12/7g13/bg20/bg156/7fffffbfffff7g29/3ffbfffffbg40/bg14/bffffff",
  "ffbbfbffbg24/efag11/affffffffbbg400/eefefffeg10/eg20/6g15/efeg11/effffffffeffeg54/bfff",
  "fbffffff7ffeffbffff77g17/7fbg59/affaffeg23/affaffffff7g28/ag18/bffbfeg26/beffffffeffff",
  "aff3g10/77fbeffffffff7g11/bfff6g12/e3ffbg32/bg101/7g23/"]

/-- Packed bitset 6 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask6 : Nat := sunMask% [
  "g24/bff7ffbf73g10/eg11/6g17/72g22/32g28/77g16/7ffffff7g29/7f7ffffffff77ffff7g167/26g10",
  "/bfffff77ffff67g10/6fffff77eg15/3g11/7fffffeeg166/eeffffbffbfffffffffeg34/bfffffeffbff",
  "fag17/ag16/bbfbffffffff2g23/3fffffbg11/7g17/bffeff6ffeg20/3ffeg14/bg17/eg11/7ffbfff3f2",
  "ff67fafffff6fff7eg10/7eag15/bffffebfeg36/bffffbg20/77ffffffffbg13/7g14/bffffffff7fffff",
  "bbg26/bfbbg37/efffbfag18/bg16/bfffffffffbg13/eg51/2fffffafag29/afffafafffffffff6feffff",
  "fffff3g34/eeffffbeffffefffff77fffffafeg17/eg21/affffag11/7g17/bbg22/bbffffffffbfbff7ff",
  "fbffbfffffff7fffffffffbg20/bffffbfffffffffbf7ff7g144/bg13/bg17/bg29/3f7fffff7fff7g17/b",
  "ffeg24/bf67fefffffffffbffbf7fffbf6ff2fffffabf6fffff7fffff6ff6g14/ebfag21/3g287/7f7ff3f",
  "f3ffbffbffff7ffff7ffffffffbffffbff3ff3g15/7g10/bg15/bffffbg146/77g10/7bffbg20/7g17/bff",
  "fffbg26/bffbg25/bfffffbff3ff3ff3g17/7ff7fffffaffbffeff7ffaffffffffbg161/7g15/bf7fffff7",
  "fffff7g11/7g23/7g21/bg17/bg269/bffffbfff6fffff2ffbffff7g32/7g47/a7fag26/affaffffffff7g",
  "12/7g13/ag18/bffbfeg26/beffffffeffffaffbffffffffeffffbag12/efffffffbfffeg16/beg31/bg20",
  "/eg17/6feg20/7g11/7ffeffffffff7ffffffeg10/76g20/"]

/-- Packed bitset 7 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask7 : Nat := sunMask% [
  "g15/7f7ffbafbffffffbf33fbfffffffffag10/7fffffffffbffffbbf32fbff76g16/72g11/7g17/3g11/b",
  "g11/7g11/bbg11/77fff737fffff7fff77fffffbffff3g23/77ffff337g126/bf26feffffffffbffffffff",
  "fbf67feff2fffbf6ffffff7ffff7fffffffffbfbfffbf37ffff7effffeg39/bfbffefffffefffffeffffff",
  "bfaffefffffaffeg14/efffffbfffffebfaffeffffffffag14/eg11/ebfbffbg14/66ffffbaebfffffffff",
  "eg16/776fff7f77bffff3ff3f37bf2f3bff72g16/32f3fffffffff7ffff33g10/2fffff7ffefffffbfffff",
  "fff2ffeffbffbff6ffeff7g17/bffeffaffaff7fffffbg11/3ffag14/3g17/66f6g12/bff2f2ff66f2bff6",
  "b6ff7feg10/7bbffffffff66fefff2ffffeafeg23/eff77f7g30/bf33ffffffffbf73g10/7fffffffffbff",
  "fffbff3fbff7fffffbbg10/77g11/7ffbf3bg10/7ffeg11/bffffffff7ff6ff3bf2fffff6ffffffff7ff6b",
  "fffffbf3ffbff7g12/bfeg11/6g33/7e7g12/bff2fffff2fbg28/33bffabbfffffffff6g11/7g11/6ffbff",
  "3g16/66f6ffbefaffffffff66f6fffaf2ff72g10/6ff6fff7f7ffffffff2ffafff2ffffbbg10/7ff2fffff",
  "ffffefeff33f3g14/7fffffbfffffffffbfbff7fffff7bffff7ff7g35/bg11/7ff7g14/3ff7g126/bfbffe",
  "ff7fe6ffbfeg12/7ffbffebfffbeg16/37ff3f3fbfff3fff7fbg15/bffeg10/7g13/bf23feffffeffffbea",
  "ffffffbf2ff2ff3ff2bf6f37ff7f7fff6f66g12/bfabfag21/3fbfffffffff7efbf33f3ffffffffeefffff",
  "eeg15/eeffffeefffffeffffffefffefeg15/eeg50/bfabfeffeefefffbfbffffffffaafaffffffffeffeg",
  "18/bfbffbbfbbfafffaffffbbg11/efeg10/eeffbbfbffffffbffffbff77f7ffbffbffffffff37ffffb7f3",
  "ff7f37ff77ffffff7fbfffbbbf3fb3g15/7g10/37g148/bbffff77ffffbg18/bffbf73ffff7f7g10/7g17/",
  "3ffffbbg10/bbg12/7fbf33g11/bffff66fefffffbffffffff2af3ff66ffffebg19/3ffbffaff2ffafffbf",
  "fffb3g11/3g11/6feff3ff3g128/3fffff7ffefffffaffffffff3ff2ff7fffffffbfff7f7g19/bf3ffafff",
  "fffffbg14/6g10/7ebfffbbfffffffffefefffeffffffeeffffffffeeffffefffffeefeffffffffefeeg19",
  "5/7feg15/2ffff76ffbff2feg20/7ffeffffffff7g30/efeffbffbffffffffa7fag26/affafff7ffff7g12",
  "/7ffffffffbff77affffffffe7feffffffffbffafffffffff77g15/baffffffeefffaffffffffbfbeffffb",
  "afeg10/eg11/bg16/beg31/bfffbg16/6fefffeeeffffffff66feg20/7g11/7f7ffff7feff77fffffeg23/",
  "e6fffffff"]

/-- Packed bitset 8 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask8 : Nat := sunMask% [
  "g20/beffffffffbf77g11/eg10/7g17/77g23/6g53/7g29/777fffff7fff77g10/7g158/bf26g10/bfffff",
  "ffffbf67ffffffffbf6ffffff7g16/bg17/eg167/eeffffbffbfffffffffeg16/777fff7ff7fffffbff3ff",
  "fff7f7ffffeg17/6f3g14/bg11/2g23/3fffffbg11/7g17/bffeffffffff7g17/3ffag14/bg36/6f2ff66f",
  "2fff6f6g15/7fbffffffff7ffffffeffffeffeg60/bf37g22/7g18/7g22/77g14/bfbg26/bg11/efffffag",
  "17/ebfffffffbffbg29/eg51/7fffff7fbg28/7bg15/7g11/7g34/eeffffbeg10/6ef6fffef6ff76g13/6f",
  "ffff7g15/effffbg14/7g14/bg23/bfffffffffbfbff7ffffffbffff7ff7g35/bg11/7ff7g14/bg129/bfb",
  "ffeg26/bffeg22/7fff3f7fffff7fff7g17/bffeg24/bf37feg18/bf2ff2ffbff6bf6fffff7fffff6ff6g3",
  "9/7fbg12/bfbffbffffffffeffffffeg16/eg23/eg71/effeg20/eefeffffffffeffeg33/eg17/efeg24/b",
  "ffffbg21/7ffffb7f7ff7f77fff7g16/3ff3g15/7g160/bg11/bg21/bf7fffffff7g10/7g22/bg27/bfbg1",
  "8/efffffffbffffffff3ef3ff7g26/3ffbffaff7g11/b7g11/7g163/ag11/aff7g11/7f7g21/7g26/6g12/",
  "bffffbg11/eg20/efffffefffffeffeffffffffeg216/6ffff76ffbff6feg20/7g11/7g35/bffbffffffff",
  "affag26/affafff7ffff7g12/7g11/77fffffffffeg14/bg26/beg28/befeg72/bg38/6feg51/eg32/"]

/-- Packed bitset 9 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask9 : Nat := sunMask% [
  "g17/7ffbefbg21/eg25/bff7g24/eg53/7g25/7fff7fffffff7fff7g11/7g406/66ffffbffbfffffffffeg",
  "16/777fffff77g20/7eg17/6f3g26/2fffff7ffefffffbffffffff2ffeffbfffff6ffeff7g17/bg11/7fff",
  "ffbg11/3ffag32/77g17/6f2fffffffffeb6ff7g12/7bfffffffff7ffffffeffffeffeg23/eg137/eg11/b",
  "g11/efffffafffffeg11/effffffffbffbg17/eg11/eg33/7g17/7fffff7fbg28/bbg15/7g11/7g34/66f6",
  "ffbffbffffffff6ef6fffefaff76g10/eff6fff7f7ffffffff7ffffffeffffbg14/3fffffffffefeg20/7g",
  "17/bff7fffff7fffff7ff7g35/bg11/7ff7g149/eff7ffeg23/eg26/7g32/eg146/effffffeg16/eeg11/e",
  "g10/eg71/eg23/aefaffffffffeffeg20/bffbfffffffffeffffbg12/efeg11/eg17/bff77f7ffbffbffff",
  "fffff7ffffbff7ff7f37fff7g16/3fb3g15/7g160/bfffff7fffffbg23/7g18/7g22/bg11/bg35/effeg14",
  "/aff7ffffffffeg20/7g20/bg26/eg140/7ffefffffbffffffffbffaff7g11/7g23/7g26/6g11/eg17/eff",
  "feg16/eeffffefffffeefeffffffffeg198/7g17/7g11/7g22/7g11/7g47/affag26/affafff7ffff7g12/",
  "7g11/77fffffffffeg14/bg26/bg29/befeg22/bg53/bg16/6g16/66g46/7g30/effffffff"]

/-- Packed bitset 10 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask10 : Nat := sunMask% [
  "g30/bf73g22/7g17/72g23/2g53/7g29/7f7fffff7fff7g11/7g158/bf26g10/bfffffffffbf67ffffffff",
  "bf6ffffff7g16/bg11/7eg172/eeffffbffbfffffffffeg18/efffffffbffffbffbfffffffbbfffag17/ag",
  "16/bbg10/2g23/2ffeffbffbffffffff7g17/bffeffeffaff7g17/3ffeg14/bg17/eeg17/2f2ff66f2ffff",
  "b6ffffeg10/7bbffffffff7efefffaffffebfeg62/77ffffffffbg13/7g18/3fbff7fffffbbg10/77g14/b",
  "fbbg25/bg11/effbbfag18/bg40/eg34/eg16/2fffffafbg28/bbfffabbfffffffff6g11/7g17/bg16/eef",
  "fffbeg10/66fefffefeff7g14/eg14/effefffaffffbg11/7g17/bbg22/bfffffffffbfbff7ffffffbffff",
  "fff7g35/bg11/7ff7g14/bg129/bffffeffffefffbg17/bffeg22/7fff3f7fffff7fff7g17/bffeg26/63f",
  "efffffffffbg10/6ff2fffff2ff6f37ffff7fff6ff6g14/ebfag21/3g148/efffffeeg16/eefeffffffffe",
  "ffeg29/efffeg17/efeg50/37ffffb7f3ff7f37ff77ffffffffbffffbff3ff3g15/7g10/3g149/bbg10/bg",
  "18/bffbf7fffffff7g10/7g17/bffffbbg26/bfbbg25/bffffffff3ff3ff7g26/3ffffffff7ffaffffffff",
  "bg161/7g23/7fffff7fffffffbfff7f7g21/7g39/bg16/eg11/effffffffefffffefffffeffeg225/3ffff",
  "f7g40/7g47/a7fag26/affaffffffff7g12/7g13/affffffffeffeg11/eg26/baffffffeffffag16/bafeg",
  "10/eg28/beg31/bg20/eg16/66feg20/7g11/7g11/7ffffffeg32/"]

/-- Packed bitset 11 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask11 : Nat := sunMask% [
  "g45/ag25/bbf36g23/2g11/7g29/bg11/7g29/7f7fffff7fff7g11/3g23/7fffffbg128/bf26feffffffff",
  "bg21/bf6ffffff7g16/bfffbf37g50/bfbffefffffefffffeffffffbfaffefffffaffeg14/eg12/bfag11/",
  "ag14/eg11/ebg19/eeffffbbebfffffffffeg16/776fffff7fbffff7ffffffbf3f3fff73g17/2f3fffffff",
  "ff7fffffbg10/2g14/bffffffff2ffeffbfffff6ffeff7g17/bfffffafffff7fffffbg11/3ffag48/bff2f",
  "2ffffffbffeb6ff7g12/7bfffffffff76fffff2ffffeafeg23/eg149/bg14/3bf2fffff6g11/ebfffffff3",
  "ffbg29/7g51/3fffffbfbg28/bbbfffbg10/7g11/7g11/7g28/bffbffffffff77f7fffff3ff77g19/7ffff",
  "ffffbffffff3ffffbbg13/7g15/bg22/bfffffffffbfbff7ffffffbffff7ff7g35/bg11/7ff7g144/bffff",
  "efffffeffbg20/ebffffeg20/3fffbfffffff7g17/bffeg26/2g13/ebffffffff2ff2ffbff2ffefffffff7",
  "fffef6eg14/ag37/eg15/eefffffeg16/eeg22/efeg16/eg52/efffffeefeg14/eefeffffffffeffeg33/e",
  "g17/efeg11/eg12/bffffbg21/7ffffb7f7ff7f37fff7ffffffffbfffbg22/7g160/bbg10/bg18/bffbf7g",
  "18/7g17/7ffffbbg24/7fbffbg19/efffffbffffffffbff3g29/7ffffffffbg11/bg26/eg158/bfffff7g1",
  "1/7g21/bf3g56/eg10/efffffffffefffffefffffeffeg225/3fffff7fffff7g22/7g11/7g47/a7fag26/a",
  "ffafff7ffff7g12/7ffffffffbg13/effeffffffffbffbfffffffff77g15/bafffffffeg12/bfbeffffbaf",
  "eg10/eg11/bg16/beg31/bg20/eg16/66g46/77fffffeg32/"]

/-- Packed bitset 12 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask12 : Nat := sunMask% [
  "fef3g10/effffeeeffbf6effb773ffffffffbfeffff7ffffff6g12/3ffffbbg20/bf22g20/7ffffffff7g1",
  "4/7ff7ff7ff7ff77g16/7ffffffff7f7fff7ffffffff77f7f7g12/7ff7g28/6f7fffffffffbbff7f673fff",
  "bbg17/7ff7f7f7fff273fff777fffbbbfffffff7fbg33/72ff6efff22efffffffbbbff7f773f7773g10/6f",
  "7ffef7fe7f7f7fffffffff3afeffffff7272ffffeefeg36/bbb3bbg12/7ff77fbfbff3f7fff3bfffbg27/b",
  "fbbf7f7ff7fb3fffffffffb73f7g14/bfbbfffeg10/eeffffaffbfffeebg43/eafabfafag16/aag16/bbbb",
  "fffffff32feffffffffbbbfffffffff733ffffbbfffffffff7ffeg15/bffffeaffff6f7fffff3fffffffff",
  "b27g16/bbffffffb3fffbbbfffffffffbffff77fbfff3fffff7f3ffffb7fff7f7fffffffff7b3g15/3f7ff",
  "fbg33/7f77fbbffbbg14/77ff7f77ffffffffbfffbfffffff7f7f7ff7777bfffbbbffffffb77fff7fbbfff",
  "fffff3f37g14/bffbffbbfbfbg13/afffefffffeffffffbfbafffffffffefffeffffffbabg12/afbbafffa",
  "fffbffffffffbbbffeg21/27affffffffeffeffffffff6f7bff73fffffafaff7g24/abafffabaffffffffe",
  "6g10/73g17/bfbfff7feffffffffeefefbaafbffff3bff33fbfffafaff7g10/eff7efe6efefffffffeffff",
  "fa72fbffaffefffffffb73g16/bbfb33g17/bbbffffffff37b3ff37f3ffbffffff7f7ff7fffffb33g11/bb",
  "ffbbfbff7fb7ffffffff3b77g21/7fff7f77g14/b7ffff3773ff7ffffffff7ff7g17/b7f3ffbffbffbffff",
  "ff7g11/7ffff7g18/7ffff6bfff3bffffffffbfffffff77ffffffbfbffag16/efffbfef7f3f3fffbfeb3f7",
  "feg13/bffffeg24/bf632efffffffffbffbf7f33bf7ff3ffebf2bf6f3ffff7f6ff6f6ebf672fffffffffeb",
  "eag21/3f7g282/7ff777773ff3f7f7f3bfff3ff7ffff7ffffffbbffb7f3ff3ffbffbffffff7fb7ffffffff",
  "fb3g15/bfbfbbg10/7g15/eeffff77fff76fffffff7ff7f7ffffff7ff6e6fffffe7g28/6g20/33f33ffbfb",
  "fffffffffbffffff777fffffff3773ffbffffffff7fffffffff777g14/3bf3fffff3g26/bffbbffafff2f3",
  "37fffffefefafffbff77f27f3ff3f736f2g12/7f7ff7f636fafffffffebffafffefa7fb7g28/bffbg124/7",
  "fff7g17/7f3fffffffff7fffffffbg17/3fffff7fffffbfff7g37/bff2fffff76f7fffefffffefffffffff",
  "b7ffffbf6fffffeffffeffeg25/bag41/efe76f7eeeeg14/efeeg17/6ffffffff7ffffeeeeefffe7ffeeff",
  "ef77ff7g14/6ff6g18/33f3fbff77fffffeffffbffbbffefb7ff7ff3ff2ffbffffff7f7fffffffff7f7ff7",
  "f33fffffffff37ffbg39/a2fffa2faffffeeffeafbff766bffffffbfaefag11/effffffff66fffff23afff",
  "fbag18/bffafeg26/baffffffeefafaff3ff6667f77f73732g20/bf376ffffffffebfee3b72e7fff2feg24",
  "/bffffff7g25/7fffff7g22/7ffff7f7ffff77fffffffff777g16/77g20/"]

/-- Packed bitset 13 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask13 : Nat := sunMask% [
  "f6f3g10/effffeeeffbf6effb773ffffffffbf6ffff7ffffff6g12/3ffffbbg20/bf22g20/7ffffff7f7g1",
  "4/7ff7ff7ff7ff77g16/7ffffffff7f77ff7ffffffff77f7f7g12/7ff7g28/6f7fffffffffbbff7f673fff",
  "bbg17/7ff7f7f7fff273fff777fffbbbfffffff7fbg33/72ff6efff22efffffffbbbff7f773f7773g10/6f",
  "7ff6f7fe7f7f7fffffffff3afeffffff7272ffffeefeg36/bb33bbg12/7ff77fb7bff3f7fff3bfffbg27/b",
  "fbbf7f7ff7fb3ffffffff7b73f7g14/bfbbfffeg10/eeffffaffbfffeebg43/eafabfafag16/aag16/bbbb",
  "fffffff32feffffffffbbbfffffffff733ffffbbfffffffff7ffeg15/bffffeaffff6f7fffff3fffffffff",
  "b27g16/bbffffffb3fffbbbfffffffffbffff77fbfff3fffff7f3ffffb7fff7f7fffffffff7b3g15/3f7ff",
  "fbg33/7f77fbbffbbg14/77ff7f77ffffffffbfffbfffffff7f7f7ff7777bfffbbbffffffb77fff7fbbfff",
  "fffff3f37g14/bffbffbbfbfbg13/afffefffffeffffffbfbafffffffffefffeffffffbabg12/afbbafffa",
  "fffbffffffffbbbffeg21/27affffffffeffeffffffff6f7bff73fffffafaff7g24/abafffabaffffffffe",
  "6g10/73g17/bfbfff7feffffffffeefefbaafbff7f3bff33fbfffafaff7g10/eff7efe6efefffffffeffff",
  "fa72fbffaffefffffffb73g16/bbfb33g17/bbbffffffff3733ff37f3ffbffffff7f7ff7fffffb33g11/bb",
  "ffbbfbff7fb7ffffffff3b77g20/77fff7f77g14/b7ffff3773ff7ffffffff7ff7g17/b7f3ffbffbffbfff",
  "fff7g11/7ffff7g18/7ffff6bfff3bffffffffbfff7fff77ffffffbfbffag16/efffbfef7f3f3fffbfeb3f",
  "7feg13/bffffeg24/bf632efffffffffbffbf7f33bf7ff3ff6bf2bf6f3ffff7f6ff6f6ebf672fffffffffe",
  "beag21/3f7g282/7ff777773ff3f7f7f3bfff3ff7ffff7ffffffbbffb7f3ff3ffbffbffffff7fb7fffffff",
  "ffb3g15/bfbfbbfffffff7ff7g15/eeffff77fff76fffffff7ff7f7ffffff7ff6e6fffffe7g28/6g20/33f",
  "33ffbfbfffffffffbffffff777fffffff3773ffbffffffff7fffffffff777g14/3bf3fffff3g26/bffbbf7",
  "2fff2f337fffffefefafffbff77f27f3ff3f736f2g12/7f7ff7f636fafffffffebffafffefa7fb7g28/bff",
  "bg124/7fff7g17/7f3fffffffff7fffffffbg17/3fffff7fffffbfff7g37/bff2fffff76f7fffefffffeff",
  "fffffffb7ffffb76fffffeffffeffeg25/bag41/efe76f7eeeeg14/efeeg17/6ffffffff7ffffeeeeefffe",
  "7ffeeffef77ff7g14/6ff6g18/33f3fbff77fffffeffffbffbbffefb7ff7ff3ff2ffbffffff7f7ff7fffff",
  "f7f7ff7f33fffffffff37ffbg39/a2fffa2faffffeeffeafbff766bffffffbfaefag11/effffffff66ffff",
  "f23affffbag18/bffafeg26/3affffffeefafaff3ff6667f77f73732g20/bf376ffffffffebfee3b72e7ff",
  "f2feg24/bffffff7g24/77fffff7g22/7ffff7f7ffff77fffffffff777g16/77g20/"]

/-- Packed bitset 14 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask14 : Nat := sunMask% [
  "g21/effbfefffb7fbffffffffbfeffff7g19/bg28/aag44/7g11/77g16/7g10/7g17/7g12/7g152/efffff",
  "ffffbbbfffffffff7fbg10/eg23/bafffffffff3fbffffeeg38/bfbffbg12/7fffffbfbff3fffffbbg36/7",
  "ffff7fbg12/bf7g32/eeffffbffbg50/effffbfag17/ag16/bbfbfffffff3ag10/bfbfffffffff7bbffffb",
  "bfffffffff7g18/bfffffeffff7fffffffbg10/ag17/bbg13/bfffffffffbfffffffbg11/bfffff7g17/bg",
  "15/bf7fffbg38/bbfffbg30/bg11/7g16/bffffffb7ffff7fbbg29/bg21/bg16/bfbbg13/effffffbbg13/",
  "bfbbbfffbg17/eg32/eg11/eg12/efeg27/efefffeg10/eeg52/bg18/afeg17/effeefeg15/bffffaffeg2",
  "6/bbg21/bbbffffffffb7bbff37fbffbffffff7g10/b3bg12/bffbbfbff7fbg159/bffffbg17/7ffffffbg",
  "29/7g11/3g17/bffffeg24/bfeffeg18/bffffbffebfabfeffffffffefffffebfeg11/effeg21/bg284/7f",
  "fff7ffbff3fffffbbffffff7g12/bffb7fbff7g12/7fbg11/bg17/bffbg127/bg11/bg19/bffbg18/7g16/",
  "3bfbfffffbg29/bfffffffffbbg10/bfffbfffff2ffbff3f7bg15/7ffff7f7befag11/ag409/7eefeg14/e",
  "ffeg17/6g14/eefeffffffffeffef7fff7g14/eff6g33/effffffffbffffbffffff3ffaffbg18/7ffff7fb",
  "bfffffffff3g48/affafffffffffbfbg12/bfaffag11/effffffffeg14/ag18/bffbfeg26/befffffffffb",
  "faff3ffffefffff73fbag20/bfbg14/e3ffaf7g30/bg84/7g40/"]

/-- Packed bitset 15 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask15 : Nat := sunMask% [
  "g24/bfffffb773g10/effff7ffffff6g18/bg20/bf32g29/7g14/7ff7fffff7ff77g25/7f7g183/6ffffff",
  "fffbbbffff77bff773g10/6ffffff7g16/3g10/37bffffeeg38/bfbg15/7ff7ffbfbffbf7fff3bg36/7fff",
  "f7fbg11/77f7g32/eeffffbffbffffeg45/effbfbfag17/ag16/bbfffffffff32g10/bfbfffffffff73bff",
  "ffbbfffffffff7g18/bfffffeffff7fffffffbfffffffffb3g17/bbg13/bg17/bfff3fffff7f3ffffb7fff",
  "ff7fffffffff7bbg15/bfffffbg38/bbfffbg20/77ffffffffbg13/7g14/bffffffb77fff7fbbg26/bffbg",
  "21/bg18/bbg13/effffffbbg13/bfbg23/eg32/effeffffffff6fffff73fffffafag28/bafffafafffffff",
  "fe6g10/73g17/bg22/bg11/33fffffbg41/bffffbg11/7g17/bbg21/bbbffffffffbfbbfffffbffbg32/bf",
  "fbbfbff7fbfffffffffbf7g147/bg13/bffffffff7ffffffffbg23/bfff7f3f3fffffff3g22/eg24/bf67f",
  "efffffffffbffbf7fbfbf7ff3fffbf2bf6f3ffff7f6ff6ffebf67g10/ebfag21/3g284/7ff7f7ff3ffff7f",
  "7f3bfff3ff7g12/bffb7f3ff3g12/7ff7g10/3g15/bfbffbg127/bg11/bffffff77ffffffff7f7bffbg18/",
  "777g14/3bfbfffffbg26/bffbfffffffffbfffffffffefbfffbff7ff3ff3ff3f73g17/7ff7f73ffag11/af",
  "fffffffbg161/7g17/7g11/7g208/7eefeg14/eg20/6ffffffff7fffffeefeffffffffeffeg23/6g42/bff",
  "ffbfff7ff7ff3g26/7g12/37g47/a7fafffffeg20/affag11/effffffff67g13/ag18/bffbfeg26/beffff",
  "ffeffbfaff3ff7efff77ff7fbag20/bf376g12/e7b7aeg31/bg38/7g22/7g11/7g10/77g39/"]

/-- Packed bitset 16 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask16 : Nat := sunMask% [
  "feg47/7g49/eg20/7g23/7g11/77g16/7g23/77fff7g12/7g47/7g29/7g29/7g36/3fffffffefffffffffb",
  "fbg47/efffffffff3fbg44/bbg69/bf7ffff7ffbg11/bf7g41/bg55/bfbg17/bg17/bfffffffff3g11/bfb",
  "g17/bfffffffff7g23/eg13/bg29/bfffffffbfffffbfffffffffbfffffffbg11/7fffff7g17/bg15/bf7f",
  "ffbg33/7g52/7g10/bfffffbffffffb7ffff7ffbg29/bffbbfbfbg13/ag16/bffag20/bbg13/afbbafffbg",
  "39/efeg11/eg21/efeg27/efefffeg65/bg17/bg41/bg17/bg17/bff7g18/bfbg14/37fbg20/bbg13/bffb",
  "bfbff7g155/7fffffbffffbg17/7ffffffbg29/7g11/3g17/bffffeg24/bg14/bg17/bfeg11/efffffebg3",
  "8/bg284/7ffff7fffffff7fff7g19/bfffb7ffff7g12/7g34/bg37/7g11/7g70/bbfbfffbg11/bg19/bg38",
  "/3bfbfffffbg26/bffbfffafff6f3g11/bfffffffff7fffffff7fff7g12/7ffff7g13/efffefffefe7g276",
  "/afffff7g28/bg12/eg75/ef7fffeg17/eg17/6g29/ef7fff7g17/6g19/7g27/bfffffffffbfffffffff7g",
  "19/bg13/bg53/eg35/eg17/efffffeg23/eg27/efffffffefafaff3ffff6ffffff3ffag20/bg12/efffe3f",
  "faf7fffbg26/bffffff7g77/7g40/"]

/-- Packed bitset 17 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask17 : Nat := sunMask% [
  "fff7g45/7ffffff7g12/7g28/77g20/7ffffffff7g14/7g11/77g25/7f7g12/77fff7g56/bfffffeg29/7f",
  "ffff3g23/bg33/72ff6ffff2fefffffffbbbff7fff3g15/6f7ffff7feff7g11/3g10/2f3ffffeefeg36/bb",
  "f3g14/7fff7ffffffff7fff7bg34/bf7f7ff7g12/bf3f7g32/eeffffbffbfffeebg44/bffbfafag16/aag1",
  "6/bbfffffffff32g10/bfbg16/bbfffffffff7ffeg20/eaffff6fffffffbfffffffffb2g17/bbg13/bffff",
  "fffffbfffffffbfffffffff7f7ffffb7g17/3g15/3f7fffbg33/7f7g38/bg13/7fffff7ffbfffffbffffff",
  "b7ffff7fbbg10/37g17/bg21/ag16/bfbafffffffffeg10/bbbg12/efbbafffbg14/bg24/7feffffffffef",
  "feffffffffef7g12/eg44/e7g10/77g40/bffbfffffbfffffffffbffff7g17/7g18/3fbffbg11/77g16/bb",
  "ff77g17/bbbg15/7f3fffffffff7f7g26/bbfbff7fb7ffffffffbb7g26/7g18/7ffff3g14/7g20/b7f3ffb",
  "fffffbffffff7g16/7g18/7ffff6bffffbg16/77ffffffbffffeg16/efffffff7fff3ffffffb3g17/bffff",
  "eg26/63fefffffffffbffffff3g10/bffff6f3ffff7feff6f7eff77g10/eg24/bg297/7f7f7bfff3ff7g12",
  "/bffb7f3ff3fffffbffffff7fb7g10/3g17/bffbg121/bfbfffbfbfffffffffbffffffff7g10/bffbfffff",
  "fff7g26/3bf3fffffbg26/bffbfffafff6f3f7fffffefefbfffbfffff2fffffff737f6g14/7ffff737fbff",
  "fffffebffafffffb7ff7g31/bg148/7fffffffff7g25/7fffff7g50/afffff77g11/eg15/bf6fffffeffff",
  "effeg68/efe7ef7effeg14/efeeg17/6ffffffff7g13/7ffeeffef7fff7g14/eff6g19/7f7g16/bffbffff",
  "fbfffffffff3fffffffff7f7g11/7fffff3fffffffff3fffbg45/6fefffffefffeg17/efeg11/effffffff",
  "77fffff77ffffffeg21/efeg26/bafffffffffbfaff3ffe67ffffff37bag20/bf377ffffffffebffffff2f",
  "7fffag26/bffffff7g54/7g22/7f7g38/"]

/-- Packed bitset 18 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask18 : Nat := sunMask% [
  "7bfbf2g18/bfaef33722f2f3f3f3ffeffefbf3ff7f6ffffffffe7bfffb7f36faffffff7fafffffffffbb72",
  "ffffffff77f7ff37bff77ff7ff77f7g14/77ffff77f7ff77f7g14/77fff7fff7f7fffff77ff7ff77f7f77f",
  "f7g21/7f7ff7ff7f7g13/ebafafebafa76aef2feaafag15/3f7767ffffe26fffffff37e6efe76f6f27fb3g",
  "11/efeffffff77ffff77bff732fffe3f22fefffffffbbbff3bbg15/bf6ffffef3fef66g10/b3fff7e26fe3",
  "232ffffeffeg36/3f33ffbfbbfbffffff33ff7bbfbffb77f7f3bg11/777f77ff3f7bffffff7f3ffbb333fb",
  "7fbg10/b73f7ffffff77f7ff37b3777ff6f7fffffffeaafbfabfeb32ff6bfeeeg17/36f777ff7bbaffbfff",
  "fff7f37fb7b33fffffeffffffffbf32f7ffffff77f7ffffb3fff2faffb32fffbfbbfffbfbffffffffb62af",
  "ffabaffbfffbfffff7fff7f7fffffffffbfbffe2efff67effffbbffffffffbb3g10/7ffffb7bbffbfffbfb",
  "ffbfbbffbfbg11/3bff3fbff77f3bfffb7fffff7fffffffff7b3ffffffff77ffbff3f3fffbg29/7f7f3f7g",
  "26/7f77ffffffffbffffffffbff777fffff7ffffbfffb7fb7fbb77ffb7fb3g10/37ffffffff77f7ff37bbf",
  "f7ffff73ffffbfffffffafffa3abff27e3ef27a3af2ff7ff6fafbfeffffffba3eff7b3ffb7e7efbfffffff",
  "ffeffffffffbb7ff6g12/3ffbf7f6f2e2ffffffffeafaffffff77efe77662fffefafafffffffffbg10/77b",
  "3ffffbbfeeefaffffffffe2feffffffff73ffffffff77f7ff77fbf7fffbg11/bfbffbffbf3bf73ff33f3f3",
  "fff3ff7f7fffffffff7f77ff3ff3fb7f7fffbffbf333f3ffbbg10/77f7g14/b37733fbg11/bfffbbbfffff",
  "fff37bff7f3fbffbg10/7g20/7fffbbbbff7fbfffffffffbb7bf7ffffff77ffffffbbf7fffff63f2ffeffe",
  "ffafffffa7ffff23ffff6fffff2ff6ff6fffffeffffffffeffaffbffb7f2ffaffffff7ffffeg18/7fffff3",
  "ffff7ffffff3ffffebebfeefabfef3aff76fffffffafffebfffbefffffffeffefff3f3f7b3f3f7e3fff3fb",
  "f667g13/bffeffffff7g25/bbefffbbefffbf3fff2bf3ff33f2ff6f37fff377ff6f66ff27f2ffffffffaff",
  "ag21/3g11/7g32/77ff7ff77fff777fffffff7fffff7f777f7fff7f7fffffff7g47/76f6f6f767fefeeefe",
  "fefffe76fe76feeefeffffffff6ff6fff77e766f76fe6f76ffffff7e77fef776feg15/6f6ffffff77fffff",
  "fff7g13/bffffbg12/7f37fff3f7f3bf7f3ffbf7f7ffffffbbbffbffffff7fbffbffffff7ff7g10/37f7ff",
  "fffff7f7ff3fb7f7g120/72f27ffb22ffffaafffbbffff6ae3f7766ff7262ffbf6ffffeff7ffeefffff77g",
  "14/3af27fffaag20/7fffff37b3ffbafff633ffffbffffafbfffbf2bff27f3ff3f73ff6bffffeffffff7f7",
  "ffffe3ff2ffffff7e3ffabfbffaffbg21/77ffff7fbff7g121/effffff7fffffeffffeffff3eff7f7f6fff",
  "7e7fffffefbfffff7fffffffbeefbf7fff3ffe6fffff7f7g13/bg11/7fffffffff7ff6fffef76ffffffffe",
  "ffffeefffffff6effff66fffffeffefeff6eg20/6ffeg11/eg19/7g11/ef6f6f7effefffffffffefef6eff",
  "6g17/6ffffffff7ff7fe67f6fffffffe6ffeg21/6f6g13/7f7f733f3fbbbbbfbbfbbfbffbffbbbbffbf7f3",
  "fb7ff7g25/b7bg11/33ffbg12/bb7g27/7fa3fafffbfbfffafag13/eaefaff6ffffffbfffffffffe66feff",
  "fffbfefefaffffff7faffeffffffbfbafeffffff77f7g16/baffbefbeefbfaeffabefebfbefffabafeffff",
  "bffafbeeffffffbbbeaeg13/bbaeg31/bffbff7ef6feffffffffeeffffffff7ffffffff6feg18/7e6g11/7",
  "g11/77ff7ff6feg18/7g11/"]

/-- Packed bitset 19 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask19 : Nat := sunMask% [
  "7bfbf2g18/3faef33722f2f3f3f3ffeffefbf3ff7f6ffffffffe7bfffb7f36faffffff7fafffffffffbb72",
  "ffffffff77f7ff37bff77ff7ff77f7g14/77ffff77f7ff77f7g14/77fff7fff7f77ffff77ff7ff77f7f77f",
  "f7g20/77f7ff7ff7f7g13/ebafafebafa76aef2feaafag15/3f7767ffffe26fffffff37e6efe76f6f27fb3",
  "g11/efeffffff77ffff77bff732fffe3f22fefffffffbbbff3bbg15/bf6ffffef3fef66g10/b3fff7e26fe",
  "3232ffffeffeg36/3f33ffbfbbfbffffff33ff7bbfbffb77f7f3bg11/777f77ff3f7bffffff7f3ffbb333f",
  "b7fbg10/b73f7ffffff77f7ff37b3777ff6f7fffffffeaafbfabfeb32ff6bfeeeg17/36f777ff7bbaffbff",
  "ffff7f37fb7b33fffffeffffffffbf32f7ffffff77f7ffffb3fff2faffb32fffbfbbfffbfbffffffffb62a",
  "fffabaffbfffbfffff7fff7f7fffffffffbfbffe2efff67effffbbffffffffbb3g10/7ffffb7bbffbfffbf",
  "bffbfbbffbfbg11/3bff3fbff77f3bfffb7fffff7fffffffff7b3ffffffff77ffbff3f3fffbg29/7f7f3f7",
  "g26/7f77ffffffffbffffffffbff777fffff7ffffbfffb7fb7fbb77ffb7fb3g10/37ffffffff77f7ff37bb",
  "ff7ffff73ffffbfffffffafffa3abff27e3ef27a3af2ff7ff6fafbfeffffffba3eff7b3ffb7e7efbffffff",
  "fffeffffffffbb7ff6g12/3ffbf7f6f2e2ffffffffeafaffffff77efe77662fffefafafffffffffbg10/77",
  "b3ffffbbfeeefaffffffffe2feffffffff73ffffffff77f7ff77fbf7fffbg11/bfbffbffbf3bf73ff33f3f",
  "3fff3ff7f7fffffffff7f77ff3ff3fb7f7fffbffbf333f3ffbbg10/77f7g14/b37733fbg11/bfffbbbffff",
  "ffff37bff7f3fbffbg10/7g18/7f7fffbbbbff7fbfffffffffbb7bf7ffffff77ffffffbbf77ffff63f2ffe",
  "ffeffafffffa7ffff23ffff6fffff2ff6ff6fffffeffffffffeffaffbffb7f2ffaffffff7ffffeg18/7fff",
  "ff3ffff7ffffff3ffffebebfeefabfef3aff76fffffffafffebfffbefffffffeffefff3f3f7b3f3f7e3fff",
  "3fbf667g13/bffeffffff7g25/bbefffbbefffbf3fff2bf3ff33f2ff6f37fff377ff6f66ff27f2ffffffff",
  "affag21/3g11/7g32/77ff7ff77fff777fffffff7fffff7f777f7fff7f7fffffff7g11/7g35/76f6f67767",
  "fefeeefefefffe76fe76feeefeffffffff6ff6fff77e766f76fe6f76ffffff7e77fef776feg15/6f6fffff",
  "f77ffffffff7g13/bffffbg12/7f37fff3f7f3bf7f3ffbf7f7ffffffbbbffbffffff7fbffbffffff7ff7g1",
  "0/37f7fffffff7f7ff3fb7f7g120/72f27ffb22ffffaafffbbffff6ae3f7766ff7262ffbf6ffffeff7ffee",
  "fffff77g14/3af27fffaag20/7fffff37b3ff3afff633ffffbffffafbfffbf2bff27f3ff3f73ff6bffffef",
  "fffff7f7ffffe3ff2ffffff7e3ffabfbffaffbg21/77ffff7fbff7g121/effffff7fffffeffffeffff3eff",
  "7f7f6fff7e7fffffefbfffff7fffffffbeefbf7fff3ffe6fffff7f7g13/bg11/7fffffffff7ff6fffef76f",
  "fffffffeffffeefffffff6effff66fffffeffefeff6eg20/6ffeg11/eg19/7g11/ef6f6f7effefffffffff",
  "efef6eff6g17/6ffffffff7ff7fe67f6fffffffe6ffeg21/6f6g13/7f7f733f3fbbbbbfbbfbbfbffbffbbb",
  "bffbf7f3fb7ff7g14/7g10/b7bg11/33ffbg12/bb7g27/7fa3fafffbfbfffafag13/eaefaff6ffffffbfff",
  "ffffffe66fefffffbfefefaffffff7faffeffffffbfbafeffffff77f7g16/baffbefbeefbfaeffabefebfb",
  "efffabafeffffbffafbeeffffffbbbeaeg13/bbaeg31/bffbff7ef6feffffffffeeffffffff7ffffffff6f",
  "eg18/7e6g11/7g11/77ff7ff6feg18/7g11/"]

/-- Packed bitset 20 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask20 : Nat := sunMask% [
  "g24/bfffffb733g10/efffffffff7f6fffffffff7fffffff37g20/bf72g29/7g14/7ffffff7f7ff77g16/7",
  "ffff7fff7f7fffff7fff7g170/bf22fefffffffbbbff7g17/bf6ffffff7ffff7g11/3fffffffff7372g44/",
  "bfb3g14/7fff7fbfbffff7fff3bg11/7f7f77ff3f7bffffffff3ffff7f7ff7fbg11/77f7g14/bg17/eefff",
  "fbfebbfffebfffeg18/efffffffbbbffbffffffffbffbfbfbg17/ag16/bbfffffffff32g10/bfbffffffff",
  "f72affffbag12/7g15/bfbfff2efff7fefffffbfffffffffb3g17/bbg31/3bff3fbff77f3bfffb7fffff7f",
  "ffffffff7bbfffffffff7fffff3fffffbg64/77ffffffffbg11/7f7g14/bfffffff77fff7fbbg10/77g14/",
  "bfbbg21/bfffebffffbfffefeffbafbg18/bbg13/efbfffffffffeffffffffbbfffeg35/effffff7ffffff",
  "ff2fffffafag28/bbfffefafffffffff6fefffffffff3g17/bg22/bffbfffffbff33fbfffffbff7g36/3ff",
  "ffbg11/7g17/bbg21/bbbffffffffbfbff7fffbffbg10/7g25/bfbff7fbfffffffffbf7ff7g14/bg11/7g1",
  "4/b7ffff3fffff7fffff7ff7ff7g17/bffbffbff3ffbffffff7g41/bffffeffffffffbfefbfff77g28/eff",
  "f3f7f7f3f7g11/eg15/bffeg34/effffbefffff3fff6ff3fffff2ff6f37ffff77ff6f66ff77f3ffffffffe",
  "ffbg21/3g148/efffffeefeg14/eefeffffffffeffefffffeffeg20/efffeg17/efeg50/3ffff7f7f3ff7f",
  "3g13/bfbffbg18/7ff7g10/3g15/bfbg130/bbbfffffffffbbfffffff3fffffff7f7bffbf7fffffff7ffff",
  "fffff77g14/7bf3ffffbbg26/bfbbfffffffff3fffffffffefbfffbfffffbff3ff3ff3g15/7fffffff3ff3",
  "ffffffff3ffaffffffffbg29/bg131/7g15/3fff7fff7fff7f7fffffffbfffff7g13/7fffffff7g21/bg31",
  "/7g13/eefffffff7efffff6fffffeffeffffeeg35/eg174/bffffbfff7ff7ff7g39/37g47/a3faffffffff",
  "fbfbg14/affag20/77g13/ag18/bfbbfeg26/baffffffeffffag11/effffbag12/efffffffbfbg16/bfaeg",
  "31/bg19/eeg17/6feg18/7f7g11/7g11/77fffffeg32/"]

/-- Packed bitset 21 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask21 : Nat := sunMask% [
  "g67/bg29/bfbg153/efefefefefefffffffeeefeg38/eeg23/efeg24/bfeafeg30/bfeffffeffffffeg10/",
  "bffffffeefffefeg44/bfbbg31/bg20/bg23/bg27/bfbbg15/eeefffebfeffffffffefeg18/efffffffbbb",
  "g35/bag16/bbfffffffffbag22/eaafffebaffffffbg21/bfbfffeefffefeffffbbfffffffffbbg17/bbg3",
  "2/bffbfbfffffbbfffbg17/bg22/bg74/bg24/bg18/bbg26/bfbbg21/efffag13/ebafag18/bbfffffffff",
  "bfffeg85/bg28/bbg68/bffbffffffffbbfbfffffbg44/bbg28/bbg22/bfffffffffbfbfffffffffbg43/b",
  "g29/bg11/affeffeffefffffag11/effffffffeffffffffeg14/bffbg54/bffffefefffefebg21/bffffeg",
  "14/bffffbbg29/bffeg40/efffffffffaffbffbffaffeg11/efeeffbg11/eg173/efffffeefeg14/eefeff",
  "ffffffeffeg33/eg17/efeg50/bffffffffbffffbg13/bfbg35/bg148/bbbg10/bg18/bffbg43/bbg39/bg",
  "15/bg11/bg218/eg17/eg11/eg29/eg67/eeffffffffeg16/effeeg35/eg183/bfbg92/abfafffffffffbf",
  "bg14/affag44/effeffffffffbg29/bafffefffefffaffffffffbfbeffffbafefffffffeffeefffffffbbf",
  "bg49/bg19/eeg17/efeg84/"]

/-- Packed bitset 22 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask22 : Nat := sunMask% [
  "fbfbg20/bg31/7g39/bf73g20/7ffffffff7g14/7g11/77g21/7fff7f7g12/77fff7g49/efffefefffeffe",
  "ffeg21/7ffff7fffff7g10/eeffeg23/eg18/72fffffff2fefffffffbfbff7g19/effffff7feffeg21/72f",
  "2ffffeffeg36/bff3g14/7fff7ffffffff7fff3bg36/7f7ff7g12/bf3f7g15/bg16/eeffffffefffffeg70",
  "/eg27/32g10/bfbg15/bbag16/7f7g14/eeffff6fffffffbfffffffffb3g17/bbffffffbffffbfbg17/7ff",
  "ffffff77f3ffffb7g16/b3g15/3f7fffbg74/bg13/7fffff7ffffffffbffffffbfffff7fbbg10/3g15/bfb",
  "bg21/ag17/bbafbfffffffeg10/bbbg12/eg20/bg28/2ffffffffeffeffffffffeff7g11/ag22/bbffffbb",
  "feeffeffffffffeg11/7g41/bffbffbf7bfffffffbfffbff7f7g11/7fff7g16/b73fbffbbg10/77g16/bbf",
  "f33g17/bbbg15/3fbffbg36/bfbff7fbg10/b7g26/7ff7g14/b7ffff7g14/7ff7g17/bffbffbg12/7g41/b",
  "ffffeg10/efffff77g11/eg16/efffff3f7fff3fffffff3ffff7g17/eg46/3g10/bf3ff6f37fff7f7ff6f7",
  "6ff77g10/eg24/bg140/7ff7f7f767feg12/7ffef6g14/6ff6fffffeffef76ff7f77fffffffefffef776fe",
  "g15/6f6g55/3f7f3bfff3g13/bbbffbg18/7ff7g10/3g15/bfbg124/afaffffeaffffeefffbffffffef7ff",
  "fffff7362ffbf6g11/eg21/3af27fffeag26/bffbfffafffff3g11/bg17/7g35/eg174/7fffffeffffffff",
  "fbfff7fffffffff7fffffefbg13/bfffbfffff7fffffffff7g15/bg24/6fffff76g13/eg26/eg190/33f3f",
  "bbfbbfbffffffffbffbbfbffbg35/b7g12/37ffbg14/7g29/a3fafffffffffafbg14/aefag20/77fffffff",
  "bfffefeg18/bfbffeg26/bafffffffffbfaefffbefffffffffbbafffffffffeffefffffffbfbfbg16/ag32",
  "/bg19/eeffffffff7g31/7g32/eg30/"]

/-- Packed bitset 23 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask23 : Nat := sunMask% [
  "fbfbfbg23/bffbbfbfbfbfbg29/bg14/bg12/bg16/bg136/efefefefffeffeefffeeefeg26/eefffffffff",
  "eeefefefefeg15/efeg19/affffbffafeg30/bfeffffefbfeffeg16/eeefefefefffffffeg36/bffbffbff",
  "bfbffffffbffffbg11/bg75/bg16/eeffffffefffffefffeeg53/eg11/eg21/efefffbafffffbbfffbg11/",
  "eaafffabaffffffbg26/eeffffffeffffbbfffffffffbbg17/bbffffffbg10/bg17/bfbfffffbffffbg40/",
  "bg74/bffffffffbg34/bbg10/bg15/bfbbg21/afffbbffffbfefefbfabafbg18/bfbefffffffffefeg38/b",
  "ffbfffeg12/eg11/efefffeg40/eeg48/bg11/bfbffbffbffbffbffbbfbfbfffbg20/bg23/bbg28/bbg21/",
  "bbfffffffffbfbffffbffffbg43/bg10/bg18/bffffffffeffeffeffeffafffffafffffefffffeffffffff",
  "effefffffeffffffffefffffbffbffeffeg48/bffffebffffeffbfeg39/bg20/eg17/eg32/bfffffbfffff",
  "bfffffaffbffbffbffeg11/effeffag11/eg168/efeffefffffeefefffffefffefeffeefeffffffffeffef",
  "ffffeg23/efffefeg15/efeg30/bffffbg19/bfffbffffbg13/bfbg35/bg15/bfbg124/efaffffaaffffaa",
  "g10/afbfffeefffeeaffbfeg34/efeffffbag33/affffbbg11/bg22/bg30/eg167/eg12/effffeffffbfff",
  "ffffeffffeffffffeg15/bg12/eeg53/eg13/eefffffffeeg16/efffeg20/effeg11/eg151/bfbfbg18/bf",
  "bffbfffffbg92/abfafffbfbg20/aefafffffffffbg10/eeg11/efeffffffffbg11/bffeg26/bafffefbff",
  "fbffefffbeffbfbefffbbaffffffbffafbefffffffbfbfbg16/eg32/bffbfffefefeffffffffeeg17/efeg",
  "84/"]

/-- Packed bitset 24 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask24 : Nat := sunMask% [
  "8db9888dd8eacdb8fcfd98c9adf88fdddcfccdb8a88f9898fd9888ad98fcffffff9d9f999db99fdddccced",
  "bcf8fffffffdf8faffffffadb89c8d988cfcc9f8ceccff8c88f8fc98f98d8cff9d9df9ffffff8f88f89f9f",
  "f9ececffcc8cfefdfff99db9ffdccffcec88f8fffffffcb9faffffffaca8fc9df9fdccddfcdfdddfccdcfc",
  "fcdcedcfcdcfffffffeeefefffffffcdccddeccccfdccededddfddddfddfdcceccfccdfcfffffffcfcfeff",
  "fffffceccccecfcc8c8ff88c8af88d8bf8ff9af9cccefffffffffcaff98f8fff8cfaf8eccefcaebefe9d9f",
  "f9bdbbffdccefcec9ff8ffffffffbafbffffffaceaf8aeaffeffffff8fa8d88ca8f8fcb8e98ff8ffbca8bc",
  "cca888cfecfcffffffeebaee9dbf9dfdffddddfddfdcfccceca9f8fffffffcfcfeffffffaca8889db99dfc",
  "898dfc89c9fc88fffc98cffc888ffc88f9fca889ff9899fd888ffc88cdfc8c9dfffffffdbf9ffdddfdg13/",
  "cbafbfffffffea889fe88ff8c89998c8dcf8e88fafc98e9ff9f9fbeaabeeca8cc9f9b998f8fc8bd99ddfff",
  "fff9d9f999db99fdcccccec8cf9fffffffcb8faffffffacaf888ea88c8ce98faeebeaacc8f8fffffffdd99",
  "f9fc8f8ffffffafeaba8ccff8acccccdefc9c9ddf999df99fdfccccfcc8f8fffffffff8ffffffffbce988a",
  "cf8fc9d8988ffffffbfaafag12/9f88bcdda8889f88989df888bfccccdfccde9d9f9d9df9dfddcfccffbbf",
  "ffffffffdfcfeffffffbdaa889d88ffccfdcc9cffc88cb8f9fcfcc98cba9ffffffffcb888cffcdeffffffa",
  "ebacc8cbc9c9dff999df99g20/cbafbffffffacb8888cb88cdddfdd9d99d99f99f9fdd9d9bfbbbfbd99bff",
  "fbbbbdfddfd9d9f99ffbbff9d9d9d9d9f99bfbbbfdddfdffff9fbfffffffdb9fbffffffbdb999bffbbf8c8",
  "98fff8cc8aeaafafc98e98c889f9c88b8ccac88af8c989d9999ac88feacac9c9d9f999db99fdfceccfd99f",
  "9fffffffcfcfeffffffacac9ccf888cac9fdcaeafeeeccffcfebfefbd9fffbc8fbcecafccafcf9cbf8f8ca",
  "dffccaeafbebfffbffdffdfffffffeeaffefffffffcbffeffffffacef8cec8f8cfecdccfe8cc8fe8ef8fed",
  "cc9fe8caffefebefebc88ff8c98fe8c88ffaeeefe8cdcff9f99fffd9ffeccfcfe8cfffffffffebcfafffff",
  "ffeaebag12/8c98fd9cd8fcfc98ff8cb8ff9df8fcffffff8f98fc8cbafcbf99fddf9dfddd9fff9dbffffdd",
  "cfcecdcfdfffffffcb9feffffffbcf8fcaebafe8c8f8fad8fcf8c8ffcff9fc9dd9f9f9f8fb8ccbf888f8f9",
  "daeafabacafccaeaffeffffff9dbf9fdccfcefd9ff9fffffffcbfffffffffacaf888c8f8c8c8b89aca8f98",
  "c98f9fcf8fd9e889ffc88b9g12/8c888dad8acdaebeffffffff9db9ffdcccfdecfcfdfffffffcb8fbfffff",
  "fbeaaabffffff8f8fc88f8adf8f88f8fff8cd8f98cf9f88f8efaaea8f88d89f88d8afb8ccffffff9f9fd9b",
  "fbbffffccdcef88f8ffffffffbafaffffffafafe88f88cc8eff888effc88e98faff98c98f88ff9f88f8dfa",
  "8c8ff9f98cecdccffffff8e8c9ebf9f999fff9ffeeccceeaafafffffffeb8feffffffeea8c88e88fe9d9fb",
  "9fd99d9bfbbfffd99ffbd999f9d99bdddb99b9f99dd9f9999bff9dd9dfdfffddfddbdb99fddddddfd99f9f",
  "fffffffb9fbffffffbdbf99dddddd8c89af8c8aefcc88fffd98ff9d99bf9f88ffcca8bf8f88bfffffffee8",
  "8ef8e8cbf9d9fbf9db9ffdcccefec88fffffffffcb8ffffffffacacafffffffbc8fc8bcafc8fc8ff8febfe",
  "bbecfcfbeaff8ffefecbf8ff8bc8fc8bdffcfbc8fdcffffffbdbfdffcefccfc8ffafffffffcfffaffffffb",
  "eafc8fc8fcc9ff9c88cf8f88cf8f8fcf8f98cf8cfbdf8f8edf8e88fffd89df9f9affaeebcfcdc9dfff9fdf",
  "bdfdcfcccecf8f8fffffffef8fag12/acf8cf8f8df89c88f8fccaf8febefb8c88ff9c88f9ccacf88fcff89",
  "e88f8bfaafefcfcfd9ddff99db9ffdcccfcecf8f8fffffffcb8feffffffacaff8fc88fcdd99df8c89ce8d8",
  "9fcfe99cdcc89ff9c8dfdeeabee8f8bdcaeafeeac89cc8c8dfc9dffdfdffddffccdceecc9fcfffffffcb9f",
  "effffffacafccffffffbfbbfb9d9bd9bf99f9fd99d9bfbfbffdddfddfb999df9f999d99f9bd9bdd9d9d9d9",
  "d9f9f9dbf9ffffffffd99f9fffffffdbffbfffffffdfddf9d999d9db9d9ffffff9db9f9ffffff9db99ffdb",
  "9b9ddb999bfbbbbddfdddbdb9ddffffff9dff999dbb9ffdfdddfdf9f9fffffffdb9ffffffffbdb9bddffdd",
  "d9fa998beabeafffffffcf8c9dfa88f9fa8b8dda88a9fa8989ca8f8bca8cddcaefcffffff9db99ffffffff",
  "eaafafffffffcb8faffffffbca88f9ca88c8c899c8ca8ecfc89fcfc98cdffffffbc8cbdfdaa8c8fc89d8c8",
  "88cffffff8c8c9effffff9db99fdccccg14/cb8feffffffaca88eec889caeabfeac98fc8d88fffc98ff8cc",
  "8ff9c88fccca8fcaf8ffc8d88ffac88fc8c8cfc9d9fffffbbffffeffeec88fcg24/cfcffc"]

/-- Packed bitset 25 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask25 : Nat := sunMask% [
  "8d99888d98c88d98f8fd98c98df88fdddcfccdb8888f9898fd9888ad98fcffffff9d9f999db99fdddccced",
  "98f8fffffffdb8faffffffadb8888d988cfc89f8ccccff8c88f8fc98f98c88ff9d99f9ffffff8f88f89f9f",
  "f9ecccff8c8cfcfdfff99db9ffdccffcec88f8fffffffcb8faffffffaca8f89df9fdcccdfcdddddfccccfc",
  "fcdccdcfcccfffffffeeefefffffffcccccdeccccfccccdcdddfddddfddfdcccccecccfcfffffffcfcfeff",
  "ffffececcccccfcc8c8ff88c8af88c8af8ff9af9ccceffffffffccaff88f8fff8cfaf8eccefcaeaefe9d9f",
  "f99dbbffdccefcec8ff8ffffffffbafbffffffacaaf8aeaffeffffff8fa8c88ca8f8fcb8c98ff8ff9ca8b8",
  "cca888cfecfcffffffaeaaee9dbd9dddffddddfddfdceccceca8f8fffffffcfcfeffffffaca8889db99dfc",
  "8989fc88c9fc88fffc98cffc888ffc88b9fca889ff8899fc888ffc88cdfc8c9dfffffffdbf9ffdddfdg13/",
  "cb8fbfffffffca889fc88ff8c89888c88cf8c88f8fc98c9ff9f9fbeaabacca8889f99998f8f88bd99ddfff",
  "fff9d9f999db99fdcccccec88f9fffffffcb8faffffffacaf888c888c8cc98faeeaea8cc8f8fffffffdd99",
  "f9fc8b8ffffffafeaba8ccff8acc8cc8cfc9c9ddf999df99fdfccccfcc8f8fffffffff8fffffffface8888",
  "cf8fc9d8988ffffffbfaafag12/9f88b8dda8889f88989df888bd88ccdfccdc9d9f999df99fddcfccffbbf",
  "ffffffffdfcfeffffffbda8889d88ffccfdcc8cffc88cb8f8fcb8c98cb88ffffffffcb888cffcdcffffffa",
  "cb8cc8cbc9c9dbf999db99g20/cb8fbffffffacb8888cb88cdddfdd9d99d99f99f9fd99d9bfbbbf9d99bff",
  "fbbbbdfddfd9d9f99bfbbff9d9d9d9d9f99bfbbbfdddddffdf9f9fffffffdb9fbffffffbdb999bffbbf8c8",
  "98fff88c8aeaafafc98c98c888f9c88b8cca8888f88989d9999ac88fc8c8c9c9d9f999db99fdfccccfd99f",
  "9fffffffcfcfeffffffaca8888f888cac8f8caeafeeeccffcfebfefbd9fffbc8fbcecaf8caf8f9caf8f8ca",
  "cffccaeafbebfffbffdffdfffffffeeaffefffffffcbffeffffffacaf8cac8f8cfecdccfe8cc8fe8cf8fe9",
  "cc9fe8c8ffefebafeac88ff8c98fe8c88ffaeeefe8c9cff9f99fffd9ffeccfcfe8cfffffffffebcfafffff",
  "ffeaeaag12/8c98fc8c98fcfc98ff8c98ff9cf8fcffffff8f98fc8c98fcbd99fd9f9dfd9d9fff9dbffffcd",
  "cfcecdcfdfffffffcb8feffffffacb8fcaebafe8c8f8f8c8fcf8c8ff8ff9fc99d9f9f9f8fb8ccaf888f8f9",
  "8aeafabac8fccaeaffeffffff9dbf9fdccfccfd9ff9fffffffcbfffffffffacaf888c8f8c8c89898c88f98",
  "c88f9fcf8f98c888ffc88b9g12/8c8889ac88cdaeaeffffffff9db9ffdcccfdecfcfdfffffffcb8fbfffff",
  "faeaaabffffff8f8fc88f88cf8f88f8fff8c98f88cf9f88f8efaaea8f88d88f88c8af88ccffffff9f9fd9b",
  "fbbffffccccef88f8ffffffffb8faffffffafafc88f88cc8eff888effc88e88f8fe98c98e88ff9f88b8cea",
  "888ff8f98ceccccffffff8e8c9c9f9f999fff9ffecccceeaafafffffffeb8faffffffaea8888e88fc9d9f9",
  "9fd99d9bfbbfbfd99f99d999f9d99b9ddb9999f99999d9999bff9dd9dfdfdfddfdd9db99fddddddfd99f9f",
  "fffffffb9fbffffffbdbf99dddddd8c89af8c88ef8c88fffc98ef9d99bf9f88bfcca8af8f88bfffffffac8",
  "8ef8c8cbf9d9fbf9db9bfdcccefec88fffffffffcb8ffffffffaca8afffffffbc8fc8bc8fc8fc8ff8febfe",
  "bbc8fcfbc8ff8ffafc8bf8ff8bc8fc8bcffcfbc8fdcffffffbdbfdffccfccfc8ff8fffffffcfffaffffffb",
  "cafc8bc8fcc8ff9c88cf8f88cf8f8fcf8f98cf8cf9cf8f8ccf8c88fffd89df9f9affaee8cfcdc9dffd9fdf",
  "9dfdcfcccecf8f8fffffffcf8fag12/8cf8cf8f89f88c88f8fc88f8febafb8c88ff9c88f8cca8f88f8ff88",
  "c88f8afaafefcfcfd9d9ff99db9ffdcccfcecf8f8fffffffcb8faffffffacaff8fc88fc9d99df8c89cc8c8",
  "9fcfc99cd8c89ff9c89fceeabee8f89dcaeabeeac89cc8c8dfc9dffdfdffddffccdccec89fcfffffffcb9f",
  "effffffacafccffffffbfbbbb9d99d99f99f9fd99d9bfbfbffdddfddfb9999f9f999d99f9bd99dd9d9d9d9",
  "d9f9f9dbf9ffffffffd99f9fffffffdb9fbfffffffdfddf9d999d9db999ffffff9db9f9ffffff9db99ffdb",
  "9b9ddb999bfbbbbddfdddbdb9ddffffff9dbf999db99ffdfdddfdf9f9fffffffdb9ffffffffbdb999dffdd",
  "d9fa988beaaeafffffffcb8c99fa88f9fa8b8dca8889fa8989ca8f8bca8cd9cacfcffffff9db99ffffffff",
  "eaafafffffffcb8faffffffbca88f9ca88c8c898c8c88ccfc88fcfc98cdffffff9c88bcfca88c8f889d8c8",
  "88cffffff8c8c9cffffff9db99fdccccg14/cb8feffffffaca88c8c888caeabfe8c88fc8c88fffc98fd8c8",
  "8ff9c88fccca8fc8f8ffc8c88fdac88fc8c8cfc9d9fffffbbfffeeefeec88fcg24/cfcffc"]

/-- Packed bitset 26 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask26 : Nat := sunMask% [
  "g15/dfffffeeg16/cfffffeffffddcfffdg11/dfdffffddfffdccg16/cg11/ddfffffeg14/eecfcfffag10",
  "/ddg10/eafefffffffeeg14/dfffdg11/8fdg19/ee8fcfff9fdg13/efcfcfefcfdg31/eg15/dfffdfffefe",
  "fcfffdfdfffffffffefefffffffeecfffffffdffffffff8efcff9ffdff9g17/bffdffeffffefffffeeffcf",
  "fffffff9ffdg14/9g11/beg13/dg14/effeffbff8ffbff9ffffffffbffdfffff8ffeg11/bffefffffdg17/",
  "cffaffcg11/effffffffaffafffffdffffffff89f9fe88fffe99efffffffff99f9g14/edeg11/bdfffffff",
  "fbfffffddfdg14/bafbffffffffb9f9fff8g10/affffebffafffffbffffffffbffffebffeffbfffffeffff",
  "fbg11/bfffffbffffeeffeffbg14/afffffffebffag21/bg17/9f9ffffffffeabefecfffffdfccfffd9dff",
  "dfddfffdfffffcfcffc8fcg19/eefc8fff8fdg131/8febdf9fefff9g13/eb9f8fffffefffffffefffefffd",
  "fffffffdg29/bfffffffefdfcfffbfdfffffffffbfbfffbfbfffbg11/bbffffbfbg22/bfffffbbg39/bfbg",
  "20/aafaffbffbffffffffbbfbfebefaffeefffffffffeeffeg14/bfbfffeefeffbbg11/efefffffffeaefe",
  "fffag10/bffeffdffffebfefffffffff9fbdfebffeffffbeffdfcfffffccg16/dfffffffffbffeg19/effc",
  "fffffedffffffff8ffcfe8ff8fedfc9g10/bffebcf8ffaebg17/ddff9f99fffdbffeccfcffecg21/eaefag",
  "14/dffffedffefedg14/dg11/eg17/dg14/dffcffdffdg11/eg146/e8fffef8g16/ddbg21/cfcg16/9fffe",
  "fcfffffdg11/9fffffffffeeaeg15/8affff99f9fff8fdffffffff99f9ffffffffabfeffddg16/9ff9ffbb",
  "ffffccfcff8ffdfffffffffefeffffffffaff8fff8g13/bfffbfbffbbfbfffffffffbffffbbffffbfbg21/",
  "bfbbg299/dff8ffcffffefffffffffbffdfffffcffag19/ddffffffffbfdffeefefff9g14/efffffffeaff",
  "cg15/efffffffffefcfdfffffffffdfdfffefefffffefffdg12/ddg10/dffefcfcfffefefffffffffefeg1",
  "5/cg11/9f9ffcaf8fffefbffffffffb9f9fffeffffefffffcfffffaffeg14/b9ffffcffcfffcg11/cfefff",
  "fffffaff8fffeg10/cdfefffdfcffdfcdffffffffddfdfeefffffeffefeefeffecfecfffdfdffffdg16/df",
  "cfffffffffdg154/b9f9g14/b9g10/bbbg11/ddg11/dfffb9g22/bg10/bdfffffdfdffffffffaffaffffff",
  "fffdg16/adfafffffffffdg13/dfffffffffddfffffffffaffeffffffffbdfbfffffffeaddg15/bafefefb",
  "feg14/bfbffffafefffaffffffeg11/bg14/effeg34/ebg10/9fdfff8fffeb8g10/bdg22/bffdg14/bbfff",
  "feffeg35/d"]

/-- Packed bitset 27 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask27 : Nat := sunMask% [
  "g15/dg35/dffffdg11/dg30/dg11/dg29/bg10/dg11/ebfeffffffffeg30/bg25/dg134/afffffbfffffbg",
  "17/bfffffeg11/effeffffffffbg17/bg11/bg32/effbff8ffbff9ffffffffbffdfffff8ffeg14/efffffd",
  "g20/affcg11/eg17/dg14/89ffff9beg10/dfdg15/deg12/dffffffffbg23/bffbg11/dfffbg137/bg17/9",
  "f9ffffffffeffeg15/dddffdfdg15/c9g29/bfdg255/bfbfffbg11/bfffffffbg29/bg62/abfaffbffbg17",
  "/bg14/effeg14/bg11/bbg13/eg15/bg10/bg23/bffdffbg20/dg26/bg161/dfffffdffeffdg14/dg29/dg",
  "20/dffdg11/eg146/edfffffdg17/dg22/efeg28/dg11/dg28/abffff9bf9fff9fdffffffff99f9fffffff",
  "feffeffddg16/9ffbffbbg10/cg14/eg11/dfffbg13/bfffbfbffbbfbfffffffffbffffbg32/bg299/dffa",
  "ffeg14/bffdffffffffeg20/dffffffffbg11/9g26/dg29/dg11/dfffffefffffefffdg37/eg11/eg32/df",
  "fafffffbffffffffbffbg14/dg23/bg26/eg26/dffefffdffffdfcdffffffffddfdffefffffeffefffffff",
  "fcfecfffdg35/dg155/9f9g15/9g41/bg43/dffffffffaffafffffffffdg16/affafffffffffdg13/dg20/",
  "eg14/bfffffffffddg15/bbfeg29/eg10/eg29/eg52/dfffffdg11/dg25/dg59/d"]

/-- Packed bitset 28 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask28 : Nat := sunMask% [
  "g15/dg34/dddfffdg42/dg11/ddg20/efdfdfffbg23/bfeg23/dg15/9g23/dfdg19/efdfcg53/dfffffffe",
  "fffefffdfdg21/dg16/afffffbg29/effffeffffffeffeffffffffbg17/bg44/efffffcg23/8g14/bffeff",
  "fffdg17/effaffcg29/dffffffff89f9ff89ffff99g28/edg46/bffbg11/dfffbg137/bg17/bfbffffffff",
  "effeffeffffffffcfffdddffdffdg11/effc9g24/ddfffbg135/efdf9fefff9g13/ef9f8fffffeg11/efff",
  "dg37/bg35/bg15/bfffffffbg29/bg62/bbfbffbffbg14/bffbg44/bbg29/bg10/bffeg25/ebffeg10/dff",
  "fffdcg26/bffeg22/dffffffdffffffff9ffefe8ff8fefff9g13/ebdfcg23/dff9ff9fffffffeeffeffedg",
  "45/edffefedg26/eg17/dg17/effdffdg11/eg146/edfffffdg40/efdg28/dg11/dg28/9bffff9bf9fff9f",
  "dfffffffffbfbfffffffffbfeffdg17/9g14/effdg14/eg15/bg13/bfffffbffbffbg14/bg32/bg299/dff",
  "ag29/ag19/ddg13/eefffff9g26/dg25/efffdg17/efffffefffdg12/dg14/efffeg17/eg29/dffcbfcg15",
  "/bg10/efffffcfffffaffeg27/dg11/dfeg11/dg14/ddfefffdffffdfddg13/eeg17/cffcfffdg35/dg154",
  "/b9g83/bg28/affafffffffffdg16/affafffffffffdg13/dg20/eg14/bfffffffffddg15/bbfeg27/bfeg",
  "37/eg49/9fdfff9fffeb9g37/dg20/effeg35/d"]

/-- Packed bitset 29 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask29 : Nat := sunMask% [
  "g15/dg29/effffddffffdg18/dfffffeg17/cg11/dg29/ag34/eg18/dg11/8g21/ef9fcg134/8efcffffff",
  "ff9g23/effffeffffffeffcffffffffbg17/dg44/effbff8ffbff9g17/8ffeg14/efffffdg20/affcg11/e",
  "g11/afffffdg13/e88fffe9beg28/deg12/dffffffffbg23/bafbfffffffff9fdfff8g10/affffebffafff",
  "ffbffffffffbffffebffeffbg23/bfffffbffffeffffffbg14/afffffffefffag21/bg17/bfbffffffffee",
  "befedg12/d9dffffdffffdfffffeffffc8g21/effccfffcfdg139/efff9g13/eb9f8fffffeg11/efffdg45",
  "/efdfcg21/bfbg15/bfffffbfbg28/bbg39/bg22/bbfbffbffbffffffffbbfbfffffbg32/bg11/bbg29/bg",
  "10/bg10/ebg11/bffffebffffffffeg11/cg26/bffeg19/efffffffffdffffffff8ffeff8ff8fffffbg17/",
  "8ffefbg17/dfffbf9bffffbg36/ag19/edffefedg26/eg17/dg20/dffdg11/eg146/eefffffcg40/efeg16",
  "/dg11/dg11/dfffffffffeffeg15/cfffffddfdfffdfdg20/effeffdg30/effffdg12/efeg11/efffcg13/",
  "bfffffbffbffbg14/bfffffffbg324/dfffffeg47/dg43/efffcg15/efffffffffefffdg15/efefffffeff",
  "fdg24/dffefeg17/efeg15/dg16/cffeg14/bg11/efffffdg23/bg26/eg11/eg14/ddfefffdffffdfcdg13",
  "/eeg10/effeg10/dg35/dg155/9f9g15/bg65/bg17/dfdffffffffaffafffffffffdg16/adfafffffffffd",
  "g13/dfffffffffddfffffffffeffeffffffffbffbfffffffeg18/bafefefbfeg14/bffffffafeg10/eg11/",
  "bg14/eg37/ebg10/dfffffcfffffdg37/dg59/d"]

/-- Packed bitset 30 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask30 : Nat := sunMask% [
  "g15/dg34/ddffffdg42/dg11/dg21/efcfdg53/dg15/8g23/8fdg21/dfdfeg51/dfffffffefefefffdfdff",
  "fffffffefeffffffffecfffffffdffffffffaefeffbg29/effffeg36/bg41/effeffbff8g23/8g14/bffef",
  "ffffdg17/effbffcg20/affbfffffdffffffff89f9ff88ffff9feg10/bfbg14/edeg11/bg33/befbffffff",
  "ffbbfdfffag137/bg17/bfbffffffffeffefeeffffffffeffffbg16/efefffag22/efeffffag135/efdf9f",
  "efff9g13/ef9f8fffffeg11/efffdg53/bfdg134/bbfbffbffbfffffffffbfbfffffbg44/bbg22/bffffff",
  "bg10/bffeg22/bffebffffffffeffffdfffffdcg26/bffeg22/dffffffdffffffff8fffff8ff9ffdfc9g14",
  "/bcf9fffeg18/dfff9ff9g15/cg22/aefbg19/edffefeg27/eg17/dg17/effdffdg11/eg146/eafffff8g1",
  "8/bg21/efeg22/efffffdg11/9g10/eaeg15/bbffffb9f9fffffdfffffffffbfbfffffffffbfeg20/bg12/",
  "efefffffdg11/effffffffbffbfffag13/bfffffbffbffbg14/bfffffbg326/dfffffdffffeg18/dg22/dd",
  "g13/eg33/dg15/efffffffffefffdg15/efefffffefffdg12/dg14/efefeg15/efeg15/eg13/dffcffcg26",
  "/efffffcg50/effffffffaffdg14/cdfefffdfcffdfcdg25/eefffffcffcfffdfdg23/cfffffffffdg154/",
  "b9f9g15/bg25/dg11/dg27/bg19/dffffffffaffag26/adfafffffffffdg13/dg20/bg11/bffbffffffffa",
  "g17/bafeg22/bffffafefffag18/bg14/eg37/ebg10/dfffffcg103/d"]

/-- Packed bitset 31 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask31 : Nat := sunMask% [
  "fdfffdfdfdfffffdfdg21/dfdffffffffddfffffffdg37/dfdg11/dfdfffffdfcfdfffffffffefcfdfcfaf",
  "bg21/afefffffffdg15/9g13/ef8fcg21/8fdg21/dfdfcdefdg13/eeg12/dffffeg11/dffdfffffffefefe",
  "g13/dfefeffffffffecfffefffdffeffbffaeffffbffbffbefbg17/bffeffffeg36/bg12/eg10/eefbfeg1",
  "2/eefeffbcf8g23/8fffeg10/bffefdffbdg15/efeffbffcfffffffdfcg10/bdd9ffffbfffcffdffa9d9ff",
  "88ffff9bdg10/bfbffadfbffffffffad9g10/dbg33/befbg15/ag137/bg17/bfbffffffffeafefeeffffff",
  "ffeffffbg15/eefefffag22/effbfefag125/dfdfffffffffdf9fffff9g15/9f8fffffeg11/cfffdbdg33/",
  "bfbg17/dg17/bfffffbfffffffffbbffffffbg10/bg11/bffffffbg39/bffffffbg15/bbfbffbffbffffff",
  "fffbfbffbffbffffffffbbg19/bg14/bbg22/bffffffbbffffffdfffffeg25/efffefffffeffbffffdffdc",
  "g26/bffeg22/dffcfffdfefffdffaffbfe8ff9fefff9g13/ebdf9fffeg10/affffffffdff9ff9fffffffee",
  "effffdcg22/aefbg15/cfffedcfefcdg24/efefeg13/dfdg17/efcdcfdfffffffdfdfefffffffffcfdfefe",
  "g123/dfff9fda8fffff8f9g16/bbg19/dafdg26/dfcfdffffffffb9fbffffffffaafbg11/bffbaffffb9f9",
  "g15/bfbfffffffffbfeffbbg16/bg12/efefffffdg11/ag11/bfffag127/bg14/9bg11/bffffbbfbffffff",
  "ff9bfffffffdffffffffdffdg17/dffffffffbbfbffffffffbff9g127/cfffdfdffddfefffdg23/dg13/df",
  "ffffffffdg13/efffffcg26/ddfffffffffdfdfdfefdfffffffcfeg29/dfffffffffdg17/efeg17/eg15/c",
  "feffffcdfffffffcffcafcfffeg11/bffffeffeffefffffa9ffffbffeffffffffdffdg27/cfeffffffffaf",
  "fdfffefffdddffffeffeffcffcfedfddg25/eeffffdcffcfdfdg15/eeffffffffefffffffdfdg154/b9f9g",
  "15/bbbg19/dbffdg11/dg13/df9fdfffffffffbg19/dffffffffaffag23/bffadfafffffffffdfffffffff",
  "dfffdg19/ebeg10/befbffffffffafdffcfefdfcfdfffdb8fcff99fdg16/bffffbfcfffafffefd9fffffff",
  "fdfdbg14/eg30/bfdffcfebdfeeffffdf8fffff9fffcdag33/dfffcfdfdfdg14/effeg35/d"]

/-- Packed bitset 32 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask32 : Nat := sunMask% [
  "g15/dg23/dfdffffffffddg47/dg11/dfdg19/efdfdfffbg23/bfeg23/dg15/9fcg21/dfdg21/dfdg33/df",
  "fffeg14/dfffffffefffeg26/edfffffffdffffffffafffffbffbffbffbg17/bfffffffeg36/bg23/eg17/",
  "effefffffcg23/8g14/bffefffffdg17/effbffcg38/a9f9ff89ffff9bg11/bfbg14/adbg10/dbg33/bffb",
  "g15/bg137/bg17/bfbffffffffeffeffeffffffffeffffbg15/effefffbg22/effffffbg137/df9fffffbg",
  "15/9f9fffffeg11/efffdbg34/bfbg17/dg17/bg15/bfffffffbg10/bg11/bffffffbg62/bbfbffbffbg14",
  "/bffbffffffffbg20/bg14/bbg29/bbg12/eg25/efffeg16/dcg26/bffeg22/dffffffdffffffffbffffe8",
  "ff9fefff9g13/ebdfdg14/affffffffdff9ff9fffffffeeffffffdg45/edffefedg26/efeg15/dg17/effd",
  "ffdg11/eg146/a9fffff9g40/afdg28/dg10/bg11/eg17/bbffffbbf9g15/bfbfffffffffbfeg20/bg14/e",
  "fffffdg11/eg15/bg372/ddfffffdg23/dg23/dg13/eg33/dg25/eg31/dg27/eg51/cffebfcg15/bg10/ef",
  "ffffa9ffffbffeg39/dfeffffffffeffdg14/effeffcffcffdfddg32/cffcfffdg35/dg154/bg41/bg71/a",
  "ffag26/adfafffffffffdg13/dg20/bg11/bffbffffffffefdg15/bbfeg27/bfefffbffffffbg11/bg14/e",
  "g38/bg10/9fffffbfffefbg58/effeg35/d"]

/-- Packed bitset 33 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask33 : Nat := sunMask% [
  "fdg48/dg70/cg11/efffffffffbg21/bfefffffffdg31/bfeg67/eeg17/eg22/efffeg26/eg23/bfffffbg",
  "28/eg36/bg23/eg20/efffffeg23/ag14/bffeg23/effbffefffffffdg30/abffff9bffff9fdg10/bffffa",
  "g11/af9g11/bg33/bg18/bg155/bfbffffffffeffeg11/eg20/effefffbg22/effffffbg145/bg15/bfbff",
  "fffeg11/effffbg34/bfbg41/bfffffffffbfffffffbg10/bg11/bg186/eg25/efffeg13/dffdeg26/bffe",
  "g25/dg15/bfe8ffffefffbg13/ebg17/ag11/9g10/eeg52/edffefcg29/eg35/cg11/dfffeg139/dfffbff",
  "abfffffbg39/dafdg26/dg12/bffbffffffffeg14/bffbbg35/bfeg20/bg14/eg17/ag15/bg127/bg14/9g",
  "12/bffffbbg10/9bg16/dg29/bbfbg139/cfffffdffdg44/dg23/eg47/dg11/eg41/dg53/dg15/effebfeg",
  "20/efffffefffffabffffbffeg41/effffffffeg10/ddfffffeffeffcffeffffdg27/effffdcffefdg18/e",
  "g16/dg156/bg40/dbg28/dg42/affag23/bffaffag43/ebg23/effffdfffffcfffffffbfeg27/bfefffbff",
  "feff9ffffffffdg17/eg41/efffffdfbfffffbffffdg34/dfffffdg18/eg39/"]

/-- Packed bitset 34 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask34 : Nat := sunMask% [
  "fffffdfffffffffdg23/dfdffffffffddg59/dfdfffffdfefdfffffffffefcfdfffffbg47/9g15/8fcg21/",
  "8fdg21/dfdfeg17/eeg17/eg14/dfffffffefefeg15/efeg17/dffffffffaeffffbg34/eg36/bg12/eg10/",
  "eg20/efffffcg23/8g14/bffefffffdg17/effbffcg20/bff9ffffffffeffdffadf9ff8cffff9g14/bg14/",
  "adbg10/dbg33/befbg15/eg137/bg17/bfbffffffffeffeg11/eg20/eefefffag22/effbfffag125/dfdff",
  "fffffffdf9fffff9g15/9f8fffffeg11/cfffdbdg33/bfbg17/dg251/eg25/efffffffffeg10/dcg26/bff",
  "eg22/dffffffdfefffdffaffffe8ff9fefff9g13/ebdf9fffeg19/dff9ff9g15/cg22/aefbg15/efffedff",
  "efeg25/efefeg15/dg19/edffdg11/eg15/eg130/aafffff8g40/ag30/cg10/b9g10/aag13/bffbafffffd",
  "fdg15/bfbfffffffffbfeg20/bg12/efefffffdg11/ag15/ag363/efffdfffffdfffffdg23/dg23/dg13/e",
  "fffffeg27/dfffffffffdfdfffefdfffffffeg31/dg27/efeg17/eg17/effffeffffffffcffcffcg26/eff",
  "fffafffffbffeffffffffdffdg29/effffffffaffdffffffffddffffeffeffcffcffffdg26/eefffffcffc",
  "fffdg15/eeffffffffefffffffffdg154/b9g17/bg22/bffdg11/dg15/9fdfffffffffbg19/dffffffffaf",
  "fag26/adfafffffffffdg13/dg19/ebeg22/ag10/efffffffafefffbg18/bffffbfefffafffeffbg11/bg1",
  "4/eg37/ebffeeffffff8fffff9fffedg98/d"]

/-- Packed bitset 35 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask35 : Nat := sunMask% [
  "fdfffffdg42/dg70/eg11/efefffefffbg21/afeg39/afeg21/ag45/eeg17/eg11/dg10/efeg15/dfefeg1",
  "3/eg53/eg36/bg12/eg10/eefffeg15/efffefeg23/afffeg10/bffeffffbg16/efeffbffefffffffdfeg1",
  "0/bffbffffffffefffffafffffdfffff9fdg12/bffaffbffffffffaf9g11/bg33/befbg15/eg155/bfbfff",
  "fffffeffeg32/eefefffag22/effffffag145/bg15/bfbfffffeg11/effffbg34/bfbg41/bg10/bffffffb",
  "g10/bg11/bg186/eg25/efffeg13/dffdeg26/bg28/cg12/affffecffffefffbg13/ebffffffeg22/bg17/",
  "deg22/bffbg19/efefefeg29/eg47/dfffefffffffffefffefeg127/bffabfffffeg40/ag30/eg10/bbfbf",
  "fffffffaag13/bffbbg37/eg20/bg12/efeg17/ag15/eg127/bg14/9g12/bffffbbfbffffffffbbg46/bff",
  "bffffffffbg256/dg11/eg41/dg37/eg15/cfeg13/effeefeg23/effefffffabg47/efeffffffffag10/dd",
  "fffffeffeffcffeffffdg27/effffddffefdg18/effffffffefffffffdg227/dg42/affag23/bffaffag19",
  "/dg23/ebeg22/ag10/cfffffdfbfeffdg19/bffffbfefffafffeff9ffffffffdg17/eg30/bffffcfefffee",
  "ffffdfbfffffffffedg34/dfffefdg58/"]

/-- Packed bitset 36 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask36 : Nat := sunMask% [
  "ddffffddfdffddfdfffffffffdfdffffffffddfdg10/ddffffdfffffffffdddfffdffdfffdddg15/dfdfff",
  "ffffffdfdffddddfffecbfacfccffdc88f8ffbffbed8eg22/bfffedefffeffcfffdfff9ddfdffdcdffeeef",
  "8fdfffffffdfffafffffffda9fcg19/dfdfdfeffffcffdg25/defeffffffeffddfffdddfdffdcfefefffdf",
  "cfffffffdfcfefffffffdedfedeeffdac8ffead8afcbd8bfcff9ffdfddg10/cefffafafffaefbfcedeffca",
  "fbeg15/cdeffee9ffdfffffffffbffffffffbdebfdg12/affafe9efaf8feffef8ffafffefefecefff8effe",
  "g12/eeffffdfffffdddfffffdefefeeefffcfffffffffefeffffffbffbf89ffbfdffcfffffcdfdfeecfffe",
  "dfeffeffeffeeefffeeeg10/cdefffffffffdg17/ddg17/eg11/dfdfeccffccefdfddcdfffeeffefeg11/e",
  "eefefcfcfcffffffffefdcg12/dddfddddfdffdcdcdeefdcfdfffffffdfffefffffffdeffcceecfc8cef9f",
  "ffffffbffbfbfffffffdd9ffbfeafaffffffafefbeeeeffafffffffffc9fdddffdddfdfffffcfefed8fcff",
  "fffffffbfffffffffdedfcedfcfc9d8bfaffffffbfaafag12/bfaafeffffffbfaafebff9f8ffcfffffdcff",
  "9dfffdddffffdddffeffbbfffffffffdfcfeffffffbdbbf99d89ffecfffeg13/efff98cbg10/cb8f8effef",
  "effffffeffffcbfbcff9ffff9g26/bffbffffffbdb9f88cf8fcddffdfddfffddffffdffffdg29/ddg10/df",
  "ddffddg37/dg10/9d9bdfffffffbfbbfbff9ff99d99ffbfbbfbdfbdf9bfbfffbf9fd9ffffffffbddf9d9fd",
  "9ddffffffffdfff99g20/bdbdfddfb9fdac9fdfafbg10/ebfefffffffbebfbefcbfffafffbeffffccedffc",
  "cffffffbfffbffdg12/bffefffffffdg10/bdfffcfc9f9effffceff8cfcffcef8ffdfc9fffffffffebefff",
  "ffffffebeff8df8ffffffffdcdfff9f99fffdg11/cg22/affag12/cffeffdcdffefeffffccfefffffeffff",
  "ffffeffefeg14/dfffffffffddffffffdefeeedefdfffffffdfffeg11/deefefefd8fffff8ffffc9fffff9",
  "ff9ff9fffffaffbfcbff8ffafffffaffbffeffeffbg10/dfffffcdg16/dbg10/daff8ffffffdddfbbbfaaf",
  "f9df8f9ffffff9f88bfffaafbg14/cdedffefeffffeffffffffddfdffdddefffffcfdffffffffb8fbfffff",
  "fbfabfbffffffcfcfdecfcfffffccfcffffddfffeffffeeg10/effeffcffcefffddffffffffdfddfffffff",
  "fdcdeffddfdfffffffffefeffffffffeffecfccfcffffff9ffff99ffffbffbffb9fbfffffbfffdffff9ffb",
  "fbg13/bfbf9fffffffdg25/bg11/bff9ffffff9f9ffbg14/9fffbf99ffffffffdfbffbffbbffbf9df9g14/",
  "dffdffffffdfddffff99g20/bfbff9g126/bcffdfbdfffdfdfff9ffffebbg10/bfffffdbfffffbeffebfdf",
  "fcfffffdffffffffdffffffffdffeg22/bffff9ffffdd9ffbca8df8f9ddf9f9fefff98df8dffffafaeff8f",
  "8effffefffdfdffffffbfffdfbffffbfdffffdcfcfeg15/afag12/acf8df8f8ffedf9ffcfdcffcfebfffae",
  "9ffffeafffccffffefefffbf8ffcg13/dfffdddfffffddffeg17/effffffbdaffcfeaffeffffffcfcdfffd",
  "fdfcfeffcdfffffffeeg15/eeeffeffffffefddffffffffdffdfffcddfeffddfcfffffffdfdfffffffffde",
  "ffeg127/dg12/b9ffffffffbdb9fffffbfbg23/dffffffbdfff9fdg23/db9g17/dfdffffffbfabfag11/9f",
  "fffffffeefffdacfaffaaffbfb9f9ffeffffffeffffffffddfdfffffffffebafefffffffdbffaffffffbfa",
  "bffffffffafbbfeafbafefefbfeffffefffffffbebebffffafeeffabfeebbaeffffffafbebg14/efeg32/e",
  "ffabeeeeffefdfdffdfecffffffffccecfffeeefeeeeefeffeffeffefffedg28/eefffdg24/cfeffc"]

/-- Packed bitset 37 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask37 : Nat := sunMask% [
  "ddffffddfdffddfdfffffffffdfdffffffffddfdg10/ddffffdfffffffffdddfffdffdfffdddg15/dfdfff",
  "ffffffdfdffddddfffecbfacfccffdc88f8ffbffbed8eg22/bfffedefffeffcfffdfff9ddfdffdcdffeeef",
  "8fdfffffffdfffafffffffda9fcg19/dfdfdfeffffcffdg25/defeffffffeffddfffdddfdffdcfefefffdf",
  "cfffffffdfcfefffffffdedfedeeffdac8ffead8afcbd8bfcff9ffdfddg10/cefffafafffaefbfcedeffca",
  "fbeg15/cdeffee9ffdfffffffffbffffffffbdebfdg12/affafe9efaf8feffef8ffafffefefecefff8effe",
  "g12/eeffffdfffffdddfffffdefefeeefffcfffffffffefeffffffbffbf89ffbfdffcfffffcdfdfeecfffe",
  "dfeffeffeffeeefffeeeg10/cdefffffffffdg17/ddg17/eg11/dfdfeccffccefdfddcdfffeeffefeg11/e",
  "eefefcfcfcffffffffefdcg12/dddfddddfdffdcdcdeefdcfdfffffffdfffefffffffdeffcceecfc8cef9f",
  "ffffffbffbfbfffffffdd9ffbfeafaffffffafefbeeeeffafffffffffc9fdddffdddfdfffffcfefed8fcff",
  "fffffffbfffffffffdedfcedfcfc9d8bfaffffffbfaafag12/bfaafeffffffbfaafebff9f8ffcfffffdcff",
  "9dfffdddffffdddffeffbbfffffffffdfcfeffffffbdbbf99d89ffecfffeg13/efff98cbg10/cb8f8effef",
  "effffffeffffcbfbcff9ffff9g26/bffbffffffbdb9f88cf8fcddffdfddfffddffffdffffdg29/ddg10/df",
  "ddffddg37/dg10/9d9bdfffffffbfbbfbff9ff99d99ffbfbbfbdfbdf9bfbfffbf9fd9ffffffffbddf9d9fd",
  "9ddffffffffdfff99g20/bdbdfddfb9fdac9fdfafbg10/ebfefffffffbebfbefcbfffafffbeffffccedffc",
  "cffffffbfffbffdg12/bffefffffffdg10/bdfffcfc9f9effffceff8cfcffcef8ffdfc9fffffffffebefff",
  "ffffffebeff8df8ffffffffdcdfff9f99fffdg11/cg22/affag12/cffeffdcdffefeffffccfefffffeffff",
  "ffffeffefeg14/dfffffffffddffffffdefeeedefdfffffffdfffeg11/deefefefd8fffff8ffffc9fffff9",
  "ff9ff9fffffaffbfcbff8ffafffffaffbffeffeffbg10/dfffffcdg16/dbg10/daff8ffffff9ddfbbbfaaf",
  "f9df8f9ffffff9f88bfffaafbg14/cdedffefeffffeffffffffddfdffdddefffffcfdffffffffb8fbfffff",
  "fbfabfbffffffcfcfdecfcfffffccfcffffddfffeffffeeg10/effeffcffcefffddffffffffdfddfffffff",
  "fdcdeffddfdfffffffffefeffffffffeffecfccfcffffff9ffff99ffffbffbffb9fbfffbfbfffdffff9ffb",
  "fbg13/bfbf9fffffffdg25/bg11/bff9ffffff9f9ffbg14/9fffbf99ffffffffdfbffbbfbbffbf9df9g14/",
  "dffdffffffdfddffff99g20/bfbff9g126/bcffdfbdfffdfdfff9ffffebbfffffbffffbfffffdbfffffbef",
  "febfdffcfffffdffffffffdffffffffdffeg22/bffff9ffffdd9ffbca8df8f99df9f9fefff98df8dffffaf",
  "aeff8f8affffefffdfdffffffbfffdfbffffbfdffffdcfcfeg15/afag12/acf8df8f8ffe9f9ffcfdcffcfe",
  "bfffae9fffbeafffccffffafefffbf8ffcg13/dfffdddfffffddffeg17/effffffbdaffcfeaffeffffffcf",
  "cdfffdfdfcfeffcdfffffffeeg15/eeeffeffffffefddffffffffdffdfffcddfeffddfcfffffffdfdfffff",
  "ffffdeffeg127/dg12/b9ffffffffbdb9fffffbfbg23/dffffffbdfff9fdg23/db9g17/dfdffffffbfabfa",
  "g11/9ffffffffeefffdacfaffaaffbfb9f9ffeffffffeffffffffddfdfffffffffebafefffffffdbffafff",
  "fffbfabffffffffafbbfeafbafefefbfeffffefffffffbebebffffafeeffabfeebbaeffffffafbebg14/ef",
  "eg32/effabeeeeffefdfdffdfecffffffffccecfffeeefeeeeefeffeffeffefffedg28/eefffdg24/cfeff",
  "c"]

/-- Packed bitset 38 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask38 : Nat := sunMask% [
  "g174/eg29/effeg51/eg34/eg24/efefeg15/efeg24/bfaafeg30/bfafffeeffffffeg54/bg14/bffafebf",
  "fafaffffeg13/effffag16/eeg21/efeeffffefffffffffefefffffffffbfbbffbg10/effffeeefffeffeg",
  "29/eg46/eg28/eg28/efefeg11/eg25/efefeg17/eg30/bffbg14/bffbfbffffffbfffbeeefffeg10/bg16",
  "/efefffafeg42/bfbbfbg12/bfbbffffffffbfbbg40/bbg23/bfbg25/efffbg13/ebafbg12/efffffbg10/",
  "bg39/bfbbffbg136/bbfbffbffbffffffffbbfbfffffbg44/bbg29/bg21/ebfffffffffbfbffffebfffbff",
  "ffefffffeeffffeg26/bffeg38/affeffeffafffffbg22/bffffffeg14/bfbbg41/bg19/efffefeg27/eg3",
  "5/eg17/eg32/bffffffffbffffffffbffbffbffaffag11/effeffbg65/eg47/efeg69/efffffeefeg26/ef",
  "feg33/efeg15/efeg35/bg26/bfbg13/bfbfbg33/bg278/bfffffbg11/bg77/bg15/efffffffffeg16/eff",
  "efefffffeg51/efeg32/eg21/efffffffeg83/effffffffeffffeg26/efffeg35/eg164/bbg17/bfbg92/a",
  "ffag26/aefaffeeg43/effffffffbffbg26/bafefefbfeg12/bfbffffffafefffaffefffeeffffffbfbfbg",
  "14/eg54/eeg104/"]

/-- Packed bitset 39 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask39 : Nat := sunMask% [
  "fdffffddffffdffdg23/dg10/ddffffdg10/ddg42/dfffffffffeg10/defcfcfffffbg31/dg11/dfff9g13",
  "/ef8fdg21/dfcg21/dfdfeg36/eg10/dfffdfffffffefefefffdfdfffffffdfefeg12/dffffdfeefffffea",
  "feffbbg26/efbfffeeg34/eebg12/bg10/ebg17/afedffaf8g18/cffff8effeg12/eeffffdg16/efeeffff",
  "cfffffffffeg11/bf8dffbffffcfffffcdfdfeecfffedfeg27/edefffffffffdg36/eg11/dfffffcfffdff",
  "dfdfcffffefffefeg17/efcfeffffffffefdcg13/ddfddg11/effddfdfffffffdfffeg11/cdffdfffeefbg",
  "10/bg17/bfbffffffffefbeeeeffeg10/bg16/efefffag22/effeeffeg123/dg17/efff9g13/eb8f8effef",
  "eg11/cfffdfffffffdg42/cdf8fdg134/bbfbffbffbffffffffbbfbfffffbg20/bffffffffbg14/bbg22/b",
  "ffffffbfffedfdg32/ebfffffffbeffffdcfdffdcg10/bg15/bffeg28/bfffffcfff8fffffcff9ffdfc9g1",
  "0/bg10/ebfffcdfdffffffffdfdfff9f99g15/cg22/effbg15/efffedffefeg22/effefeg14/dg20/efedf",
  "fdfffffffdfffeg12/effefffdcfffffdfffffdfffffdffdg17/dffefffffefffffeffeg37/dg12/effcff",
  "fffffdffffffaafffff8g16/bg23/efeg22/efffffcg10/b9g10/abg10/efffffefffffecfcfffffdg20/e",
  "ffeg33/efefffffdg11/eg15/cg13/9dffffbffbffbg17/dffbfbg15/bfbg33/bg262/cffdffdfffdfffff",
  "dffffeg18/dg13/dffffffffdg20/eg27/dg10/cffdfefdfffffffefffdg12/effefeeffffefffdfdg10/d",
  "g14/efefeg15/efeg12/edfcffffeffffffffcffcffcg14/bfffcfffffefefffffcffcg13/dg15/eg17/ef",
  "fffffffaffcg12/dfcdfffffffcffffcdg25/eeffeg25/efffefffffcfffffffdfdg154/b9g17/bfbg23/d",
  "fffffffdfffdg27/bg17/dfdffffffffaffag26/acfaffeefffffdfdg31/ebefeg20/ag18/afefffbg18/b",
  "ffffafefffafffefffeg10/bg14/eg34/effabffeeffffdfdfffffdg98/cffffd"]

/-- Packed bitset 40 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask40 : Nat := sunMask% [
  "g122/efffefeeffffeefeffffffefeeg28/eg26/efffeg13/eg37/eg43/eg15/efefefffffefffffffffef",
  "eg19/eefffafeafebfebg26/afeffffefbfeg25/efeg26/bffbg14/affafebffafaffffefbffbfffffefee",
  "ffffaeg38/efeeffffefffffffffefeffffffbffffbfffbg10/efffffeeffffffefffffeffffeg65/eg21/",
  "eefffffeg22/eeefffefeg41/eg42/bg10/bfbg15/bfbg10/bg40/bg11/bg23/bfbffffffbfbbfbg12/bfb",
  "bffffffffbfbffffffbfbg32/bbg20/bfbbfbbfbbg21/efffbag12/ebag20/bfbefffffffbg26/bfffffff",
  "ffbfbbfbbffbg124/bbg10/bbfbffbffbffbbffffbbfbfffffbffbg17/bg23/bbg22/bfffffbbg33/ebfff",
  "febfffffffbefffffeg32/bg29/bffffffffeffeffeffeffafffffbg11/eg11/efffffag14/bffbg41/bg1",
  "2/effffffefffefeg22/effffeg35/eeg16/eg20/bg11/bfffffbffbffbfffffaffbffbffbffaffffffffb",
  "ffeffeffbg47/bffbg10/bbg11/bffffffbg10/bg72/bffffbffffffffeffeefefffffeefefffffffffeff",
  "ffeeg10/effefffffeg27/efeg15/efeg30/bffffbg23/bffbfbg13/bfbg35/bg11/bffbg247/effffbg10",
  "/bfffffbbg10/bffffffbffffffeg58/bffffbg10/eabffafbfffbfbfefffbbffafffffafafffafag57/af",
  "eg12/bffbg21/effffag11/eeffffeg65/bg17/efeg13/effffffffeeg16/efffeg25/efffefffffeg164/",
  "bbffffffffbfbbfffffbfbg92/abfag20/eeffffaefafffffffffbfbfffffffffeg22/bffeg11/efffffff",
  "fbbg11/bfeeffafefefbfeffffefffffffbffefffffafeefffbffeffeeffffffaffebg14/efeg35/bfffee",
  "ffeffffffffefffffffffefeeg92/"]

/-- Packed bitset 41 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask41 : Nat := sunMask% [
  "fdffffddg17/dg13/dg10/ddg16/dg45/dddffffeg22/effeg43/dg13/efcfdg49/eg33/dffeg14/dfffff",
  "ffefefefffffcfffffffdfefeg13/eg10/efeafeg30/afffffeefffeffffffbg24/eg25/bg14/effafeg24",
  "/cffff8effeg24/ddfffffffffefeeffffcfffffffffeffffffffbffffb9fffffffdfffffcdfdffffffffd",
  "fefffffefffffffffeeg10/cfeg46/eg16/dcfffdffdfdfcg10/eg17/efcg41/effefdcfffffffffdg16/d",
  "ffdffffffbg28/bfbg10/bg40/bg34/bffbg24/bfbfffffffffbfbffffffffdfffffffffdfffffffdg14/b",
  "g21/bfbffbfffffffdg21/b8dg12/b8ffeffeg16/bdfffffffbg26/bffbg12/8df8g123/d9bg16/9ff9fdd",
  "dffffffffdfbdf9ffffffffdfddffffffffbfffff9fdbg14/99g20/bfbfffdfb9fdffdfdfffbg28/ebffff",
  "fffbfffffcffdffcg11/bg15/bg28/cdfffffffcfffceg10/dfc9g27/dfdffffffffddffff9fd9g15/eg25",
  "/bg12/cffefffffffffeffffccg16/effefeg36/effffdfffffffdfffeg12/effefffddg17/dffdffdg14/",
  "dffefffffefffffeffeg37/dg24/dffbffag17/8fffffbffbg14/efefffefeg30/dg11/bffffffbfbffbff",
  "ffffffefdeefeg13/ddg20/effefffffdg16/dg10/efefffdfdfffffffffefeg12/efecfdg24/9g11/dfff",
  "f9ffffbg13/bg300/effdffffffdg10/ebg11/bfffffdfffffffeffefffffdg26/eg33/dffffdbcdf8f9ff",
  "fffffefff9affafffffbfbfffafbeg28/bfffffffefeg17/afbg12/acf8dfffffffdg17/ag11/cfffffeg6",
  "5/bg17/cfcdfffffffffeffcg25/eeeffeg25/efffefffffcfffffffdfdg141/dg31/bfbg35/dg26/bg29/",
  "abfag26/acfaffeafffffdfdffeg28/ebffeg20/bbg11/bfeeffafeg27/afeeffabffeffeeffffffbfffbg",
  "14/eg37/afffeeffeg18/ccecfffffffffeeefeffeffeffeffffdg33/dg24/cfeffd"]

/-- Packed bitset 42 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask42 : Nat := sunMask% [
  "fdfdffddfffffdfdfffffffffdg13/dg10/ddfffffdfffffffffdg17/dfdg26/ddddfffefbf9ffffffdefc",
  "fdfefffbbffcfffffffbffffffbffbfbfffffffffcffdg10/9g13/ef8f8g21/efefffffffffdfdfffffffd",
  "fdfdfeffefdffddfffffffeeefefffffffdfedddffeeeffffffffdffddfffffffefefffcfdfcfffffffdfe",
  "feg12/defffdffbffffefafeg12/eeeeg14/afbfffaefffeffffffbfbg21/eebffefffffffffeg10/eaffa",
  "eag12/efedffcfcg18/cfffb8effefeg11/edfffbg16/efeeffdf8fffffffffcffffffffbffffa9ffdffff",
  "edfdffcdfffffcffffdfefffcfefffffffffeeeffffeffffcdefffffffffddg35/eg16/dcfffdfddfdfcff",
  "ffecffefeffeg13/eeeceeg38/efeeefdcfdfffffffdfcfeffffffffefeedffdffffebbg22/bfffffbfbff",
  "ffffffeffag32/eeeefffafag18/bfefaaaffafffdfdc9fffffffffefeg22/d9fffefefffdc8fffdddfffd",
  "fffdffddg25/dfffefffffffffeeefffffffdfdcdffffffddfcfdffffd98dbf9fffffffffb88feffefefff",
  "fffffbafcbfbdfffdffddg26/bbfbg12/8df8fdg242/dfdffeaffeg13/d9g10/eefcffffffeffffbefdffc",
  "cg10/bg14/ebg23/efbefcffbdfecfcdff8efbfecffdfeffc9g13/ebc89fffefffefd89ffffffff9dffffb",
  "f99g14/dcg22/aebbg12/dcfcffdcfcfefeffffccg16/effefecefffcffffffdffdfffdg16/ecfdfdfffff",
  "ffdfdfefffffffffefeeefefffdcfffffffffdddffcffdffddfdfffffffffdffffdffefffffeffffdeffcg",
  "25/ddg10/dg12/effeffffffffefd9ffaafffffcfdfffffdffa8dfffbffbg20/aaeg21/eefffffcfdfffff",
  "ffff9fbffffffffaaefffffffffefcfffaaffffecfcfffffdffbdffffbbfbffffffefeafabfbbf9g12/bfb",
  "fdfffffffffeefeeffcfdffffffffbffaffffffbfffffafe8fdfffffffefff9defffffffffb8g10/bdfffd",
  "9fffffbg12/bfffbg49/aeffffffbfbbg14/9fffbf9bdfffffffdfbbbbffffffbfbbbbfffbdg12/dg14/9f",
  "f9g18/bfbffbdfdffdg124/cdfffffdg10/efffffdg12/dg10/cfffffdg23/eg29/effffffdfffddddcfcf",
  "dfffffffeffffccfccfffffffeffeffefffffdffdfdfffffffffdg15/efeeg16/cg14/ecfcffff8dfddf89",
  "fcfdcffcffffffaf8fffffbbffcffdfcafefff9fa9fcg13/ddffdffffffffeffeg13/dfdfeffffffbfaffe",
  "ffabfffddddfdfcdffddcffcfeffcg25/efeffefdcffcdffffffdg11/eefeeeffffcfffffffdfdfeffffff",
  "ffeffefffffffffbfbdffff9fffdfdffffdg17/dfffffff9ff9fbfffbdfdffdffffffdg16/9g35/dg11/df",
  "fffffffdg23/dffdfffffdfdg11/dg15/dfdg24/dffdfdffe99dfeabfag15/a8fffbfbfffa8faffeafbfff",
  "9f9ffa8cfffbg22/ebag22/afeffffffffc999fdcf8fcfdddfdg14/bfbffffafeaffafffefd9cg25/eg18/",
  "b8ffffffffbfbfbeecd8bdfeebfffcf8fffdfdfffeffffccecfffffbfffffdfdffeffedffdfffdfcfcdffd",
  "g50/cfeffd"]

/-- Packed bitset 43 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask43 : Nat := sunMask% [
  "fdfdffddfffffdfdfffffffffdg13/dg10/ddfffffdfffffffffdg17/dfdg26/ddddfffefbf9ffffffdefc",
  "fdfefffbbffcfffffffbffffffbffbfbfffffffffcffdg10/9g13/ef8f8g21/efefffffffffdfdfffffffd",
  "fdfdfeffefdffddfffffffeeefefffffffdfedddffeeeffffffffdffddfffffffefefffcfdfcfffffffdfe",
  "feg12/defffdffbffffefafeg12/eeeeg10/bfffafbfffaefffeffffffbfbg21/eebffefffffffffefffff",
  "fffbfeaffaeag12/efedffcfcg18/cfffb8effefeg11/e9fffbg16/efeeffdf8fffffffffcffffffffbfff",
  "fa9ffdffffedfdffcdfffffcffffdfefffcfefffffffffeeeffffeffffcdefffffffffddg35/eg16/dcfff",
  "dfddfdfcffffecffefeffeg13/eeeceeg38/efeeefdcfdfffffffdfcfeffffffffefeedffdffffebbg22/b",
  "fffffbfbffffffffeffag32/eeeefffafag18/bfefaaaffafffdfdc9fffffffffefeg22/d9fffefefffdc8",
  "fffdddfffdfffdffddg25/dfffefffffffffeeefffffffdfdcdffffffddfcfdffffd98dbf9fffffffffb88",
  "feffefeffffffffbafcbfbdfffdffddg26/bbfbg12/8df8fdg242/9fdffeaffeg13/d9g10/eefcffffffef",
  "fffbefdffccg10/bg14/ebg23/efbefcffbdfecfcdff8efbfecffdfeffc9g13/ebc89fffefffefd89fffff",
  "fff9dffffbf99g14/dcg22/aebbg12/dcfcffdcfcfefeffffccg16/effefecefffcffffffdffdfffdg16/e",
  "cfdfdfffffffdfdfefffffffffefeeefefffdcfffffffffdddffcffdffddfdfffffffffdffffdffefffffe",
  "ffffdeffcg25/ddg10/dg12/effeffffffffafd9ffaafffffcfdfffffdffa8dfffbbfbg20/aaeg21/eefff",
  "ffcfdfffffffff9fbffffffffaaefffffffffefcfffaaffffecfcfffffdffb9ffffbbfbffffffafaafabfb",
  "bf9g12/bfbfdfffffffffeefeeffcfdffffffffbffaffffffbfffffafa8fdfffffffefff9defffffffffb8",
  "g10/bdfffd9fffffbg12/bfffbg49/aeffffffbfbbg14/9fffbf9bdfffffffdfbbbbffffffbfbbbbfffbdg",
  "12/dg14/9ff9g18/bfbffbdfdffdg124/cdfffffdg10/efffffdg12/dg10/cfffffdg23/eg29/effffffdf",
  "ffddddcfcfdfffffffeffffccfccfffffffeffeffefffffdffdfdfffffffffdg15/efeeg16/cg14/ecfcff",
  "ff8dfddf89fcfdcffcffffffaf8fffffbbffcfbdfcafefff9fa9fcg13/ddffdffffffffeffeg13/dfdfeff",
  "ffffbfaffeffabfffddddfdfcdffddcffcfeffcg25/efeffefdcffcdffffffdg11/eefeeeffffcfffffffd",
  "fdfeffffffffeffefffffffffbfbdffff9fffdfdffffdg17/dfffffff9ff9fbfffbdf9ffdffffffdg16/9g",
  "35/dg11/dffffffffdg23/dffdfffffdfdg11/dg15/dfdg24/dffdfdffa99dfeabfag14/ba8fffbbbfffa8",
  "faffaafbffb9f9ffa8cfffbg22/ebag22/afeffffffffc999fdcf8fcfdddfdg14/bfbfffbafeaffafffefd",
  "9cg25/eg18/b8ffffffffbfbfbeec98bdfeebfffcf8fffdfdfffeffffcce8fffffbfffffdfdffeffedffdf",
  "ffdfcfcdffdg50/cfeffd"]

/-- Packed bitset 44 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask44 : Nat := sunMask% [
  "fdfdffddfffffffdg23/dg10/ddg69/eg10/defcfdfffffbg36/dg10/9g13/ef8fcg21/eg23/dfdfeg16/e",
  "eeg17/eg14/dfffffffefeg15/dfefeg12/defffdfffffffffefeg30/efffffeeg12/bg23/bg23/eeg17/e",
  "fedffefcg18/cffff8effeg13/edg20/efeeffffcfffffffffeg13/bdfffffffefffffcdfffffcffffdfeg",
  "15/eg11/edefffffffffdg36/eg17/efffdfdffdfcffffeeffefeg17/efffeg44/ddfdfffffffdfffeg12/",
  "dfffffffffbg28/bfbffffffffeffeg33/efefffag22/effbeffag125/dedffffffdffcfdfffff9g15/9ff",
  "effefeg11/cfffdg35/bfbg12/cffefdg242/dffffffffeg25/efffffffffefffffefdffccg26/bg28/cff",
  "fffeffedff8efffecffdfeffc9g13/ebdf9fffefffefdf9ffffffff9dffffbff9g15/cg22/aefbg15/efff",
  "efefefeg22/effefeg37/efffdfffffffdfffefffffffffeffeefeg127/9ffaafffffcfdg14/bffbg20/af",
  "eg22/efffffcfdfffffffff9fbffffffffaag17/efffffcfcg29/eg33/efefffffdg11/eg15/eg127/bg14",
  "/9g15/dfbbfbffffffffbbfbg17/dg14/9g23/bffbg131/dfffffdg29/dg81/dfdfdfefdfffffffeg16/ef",
  "ffffefffffdffdfdg25/efeg17/eg14/ecfeffffcffddffffcffcffcg14/bfffefffffefefffdfaffcg14/",
  "dffdg29/effffffffag10/dddffdfcdfffffffcfeffcg27/effefdcffcdg18/eeffefffffcfffffffdfdg1",
  "55/dg43/dg11/dg42/dffffdffffffffaffag20/bfffffadfafffffffffdf9ffffffffbg22/ebeg22/ag10",
  "/cfdbffdfafefffdfdg16/bffffbfeeffafffefd9cg25/eg30/bfffedfabdfeeffffdfcfffffdg39/dg58/",
  "cffffd"]

/-- Packed bitset 45 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask45 : Nat := sunMask% [
  "fdffffddg42/dg16/dg17/dg30/dffffefffbffffffdefefffefffbg21/bg11/effdg26/afag49/eg16/ee",
  "eg17/eg10/dg13/eg15/dfefeg12/deg11/efefeg30/efffffeeg12/bg23/bg23/eeffeeeg12/efedffefe",
  "g18/cffffaeffeg13/edg20/efefffffafffffffffeg13/bdfffffffefffffeg11/dg17/effffffeffffeg",
  "48/eg16/defffdffffffeffffecffefeg17/eeffeg44/defffffffffdfffeg12/dg38/bfbffffffffeffeg",
  "32/eefefffag25/beffag134/dffefffffffbg15/bffeffefefffffffffafeg39/bfbg12/cffeg244/dfff",
  "feg29/eeg16/dg29/ebg28/cg12/aefbfeeffffefffbg13/ebffbfffffffefffbffffffffbfffffbg18/eg",
  "22/bffbg12/dcfeffdefefefeg22/effefecefffeffffffdg36/dfffefffffffffeffeefeg127/bffbbg25",
  "/bg20/bbg41/bfbfffffffffbg16/bag37/effbbfbg14/bg12/efeg14/bffag15/eg124/bffbg14/9g15/d",
  "fbbfbffffffffbbfbg32/9ffbg20/bffbdfdg252/efffffffffeg16/efffffefffffdg32/eg17/eg14/ecf",
  "effff8fffdffffeffcffeg18/effffeefefffdfabfeg13/ddg41/ag10/ddfffffefffffcffefeg30/effef",
  "ddffedg19/effefffffefffffffdfffeg252/dg12/eaffag26/affaffeefffffffbffffffffbg22/ebeg22",
  "/ag10/cbffffcfafeffdg24/bfeeffafffefffeg25/eg30/bffffcdafffeeffffcfafffffffffeg13/bg14",
  "/dffffffdfefeg54/cfffff"]

/-- Packed bitset 46 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask46 : Nat := sunMask% [
  "fdffffddg17/dg13/dg10/ddg62/dddg30/dg29/dffdg10/dg15/dfdg49/effffdffdg22/effdffeg14/df",
  "ffffffffefffffdfcfffffffdfefeg12/deg11/efafeg30/afffffeefffeffffffbg28/eg20/ebffaeeg12",
  "/efeg24/cffff8effeg14/dfffbg16/efeeffff8fffffffffeffffffffbffffa9fffffffefffffddg10/df",
  "eg15/effffffeffffcg48/eg16/dcfffdffdfdfdg10/eg16/eefcg44/efdcfffffffffdg12/efffdffdfff",
  "febbg28/bfbffffffffeffeg33/efefffafag20/effeaffafffffffbg41/efffffcg17/dg29/eg19/dffcg",
  "17/d98dff9fffffffffb8ffeffefeg11/cffbdfffffffdg26/bbfbg12/8ffcg244/dfdffebg16/d9g10/ee",
  "g16/dffcg11/bg14/ebg23/effffcffffffffcffffeg12/c9g14/bcf9fffefffffdfdffffffffbdffffbfd",
  "9g15/eg25/bg12/dffcg14/ddg16/effefeg12/dffdg20/eefffdfffffffdfdfeg12/eefefffdcg20/dffd",
  "g23/effffdeffcg26/dg10/dg12/eg13/dbffbg17/bdffffbffbg51/dfdfffffffffdfbg20/effffffeg13",
  "/dg20/effefffffdg27/efefffdfdg11/eg14/ecfffffffffefff9g11/bag11/dffffdfffffbg12/bfffbg",
  "57/bfbbg14/9fffbfbbdfffffffdfbffbg16/dg12/dg14/9ffbg18/bfbffbdfdg127/dffffffdg40/dffff",
  "fdg65/dffffefffffffffeffffeffeffffffffeffeffeg20/dg15/efeg17/eg14/ecfcffff8fffdf9dfcg1",
  "2/af9fffffbbffcffdffefefffdfedfcg17/dffffffffeg16/dfdffffffffbfaffeffefffffffffdfddfff",
  "ffffffeffcg27/effefdcffcdg19/effefffffcfffffffdfdfeffffffffeg153/dg46/dg42/dffdg10/bbg",
  "22/bfffffb9fffffbfffffdfdfffddfffbg23/bbg22/bg10/cdb9fdcfafeg27/afeeffafffefddcg25/eg1",
  "9/affffffffbffffeffd8ffffeffffffcg14/dffdg16/effefffdfffffcffdffdg50/cfefff"]

/-- Packed bitset 47 in the quad geo6r06neg z certificate. -/
noncomputable def certificateQuadGeo6R06NegZMask47 : Nat := sunMask% [
  "fdffffddg17/dg41/dg17/dg28/dddg27/bg35/dg26/bg56/dg25/efffffeg10/dg13/eg15/dfeg14/deg1",
  "1/efag14/eeeeg14/afffffeeg60/eaffaeeg12/eg26/cfffffeffeg14/dg20/eg17/effffffffbg13/eff",
  "fffdg11/dfffffeg11/effffffeffffeg48/eg16/deg38/eeg48/defffffffffdfeg10/efffdg49/eg36/e",
  "fffffeg26/effefffdg65/dg29/dg46/cg14/bffeffeg11/bg56/cffeg244/dffffeg17/dg11/eeg16/dg2",
  "9/ebg28/cg12/beg27/efffffffefffeg12/bfffffbg18/eg38/dcfeg15/dg16/effeffeeg47/dg13/effe",
  "efeg130/bbg16/bbffffbg23/bbg53/bg17/eg35/eg35/efffffeg29/efffffffffeg16/ag11/dg23/bg61",
  "/bg17/9fffffbfffffffffdfbg47/9g23/bfffdfdg252/eg14/eefeffffffffefffffeg36/efeg17/eg14/",
  "ecfeffffdfffdfdg15/af9fffffffffcfffffeg24/ddg28/dg10/bfbfffffbbfffddfffdfdg39/efeffffd",
  "dg23/eg16/dg28/dg53/dg83/dg89/dg37/bg23/bfffffbg23/bg23/bg10/c9ffffcfag22/bffffffbffaf",
  "fafffeg29/eg19/effffffffbfbffffcdaffffeffffffeg14/dg32/effdg55/efff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R06NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R06NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R06NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R06NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R06NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R06NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R06NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R06NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R06NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R06NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R06NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R06NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R06NegZMask12
private noncomputable def m12c0 : Nat := certificateQuadGeo6R06NegZMask13
private noncomputable def m13 : Nat := certificateQuadGeo6R06NegZMask14
private noncomputable def m14 : Nat := certificateQuadGeo6R06NegZMask15
private noncomputable def m15 : Nat := certificateQuadGeo6R06NegZMask16
private noncomputable def m16 : Nat := certificateQuadGeo6R06NegZMask17
private noncomputable def m17 : Nat := certificateQuadGeo6R06NegZMask18
private noncomputable def m17c0 : Nat := certificateQuadGeo6R06NegZMask19
private noncomputable def m18 : Nat := certificateQuadGeo6R06NegZMask20
private noncomputable def m19 : Nat := certificateQuadGeo6R06NegZMask21
private noncomputable def m20 : Nat := certificateQuadGeo6R06NegZMask22
private noncomputable def m21 : Nat := certificateQuadGeo6R06NegZMask23
private noncomputable def m22 : Nat := certificateQuadGeo6R06NegZMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo6R06NegZMask25
private noncomputable def m23 : Nat := certificateQuadGeo6R06NegZMask26
private noncomputable def m24 : Nat := certificateQuadGeo6R06NegZMask27
private noncomputable def m25 : Nat := certificateQuadGeo6R06NegZMask28
private noncomputable def m26 : Nat := certificateQuadGeo6R06NegZMask29
private noncomputable def m27 : Nat := certificateQuadGeo6R06NegZMask30
private noncomputable def m28 : Nat := certificateQuadGeo6R06NegZMask31
private noncomputable def m29 : Nat := certificateQuadGeo6R06NegZMask32
private noncomputable def m30 : Nat := certificateQuadGeo6R06NegZMask33
private noncomputable def m31 : Nat := certificateQuadGeo6R06NegZMask34
private noncomputable def m32 : Nat := certificateQuadGeo6R06NegZMask35
private noncomputable def m33 : Nat := certificateQuadGeo6R06NegZMask36
private noncomputable def m33c0 : Nat := certificateQuadGeo6R06NegZMask37
private noncomputable def m34 : Nat := certificateQuadGeo6R06NegZMask38
private noncomputable def m35 : Nat := certificateQuadGeo6R06NegZMask39
private noncomputable def m36 : Nat := certificateQuadGeo6R06NegZMask40
private noncomputable def m37 : Nat := certificateQuadGeo6R06NegZMask41
private noncomputable def m38 : Nat := certificateQuadGeo6R06NegZMask42
private noncomputable def m38c0 : Nat := certificateQuadGeo6R06NegZMask43
private noncomputable def m39 : Nat := certificateQuadGeo6R06NegZMask44
private noncomputable def m40 : Nat := certificateQuadGeo6R06NegZMask45
private noncomputable def m41 : Nat := certificateQuadGeo6R06NegZMask46
private noncomputable def m42 : Nat := certificateQuadGeo6R06NegZMask47
private noncomputable def m43 : Nat := (sunMask% ["g3600/"])
private noncomputable def m44 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [37180, 235629, 35279, 80199, 22436, 91384, 164233, 201530, 127157, 9282, 22507, 119947, 166,
    127234, 219451, 48235, 152976, 219468, 83105, 235656, 232484, 235958, 55041, 22784, 85875,
    22606, 113786, 63369, 85426, 119968, 40955, 98444, 37655, 22610, 31201, 127178, 136624, 31225,
    184818, 83230, 50250, 214927, 100934, 203212, 230638, 82206, 173112, 114068, 55266, 152851,
    129909, 196770, 158982, 252606, 317403, 151950, 80371, 164420, 76007, 481, 34447, 171023,
    50272, 250793, 10622, 117852, 64351, 34848, 55978, 136899, 104553, 37953, 173234, 184862,
    260728, 89342, 23843, 80791, 91905, 63794, 23915, 117998, 1298, 1521, 206082, 258178, 10365,
    120389, 111087, 91665, 91775, 164526, 250931, 170282, 173161, 265803, 127983, 155466, 120620,
    23885, 163077, 38934, 28758, 237270, 219688, 120226, 263215, 64686, 136204, 83740, 89409,
    10881, 224192, 119578, 249268, 170192, 200888, 56198, 109646, 1470, 76413, 33679, 874, 32201,
    185130, 246990, 33880, 55798, 111573, 55819, 63823, 104570, 83311, 75902, 51312, 1220, 55905,
    51070, 63963, 175458, 159315, 11203, 302574, 243329, 137719, 206393, 101045, 29078, 127850,
    111174, 243262, 196983, 53049, 189926, 309553, 290943, 332943, 42074, 78013, 36148, 252304,
    103536, 226535, 162750, 54613, 183226, 232163, 221574, 131175, 42227, 37999, 78224, 33948,
    39005, 348187, 220159, 276320, 143310, 235699, 13108, 215379, 130053, 65595, 258648, 53432,
    24555, 111261, 34341, 185841, 51190, 104579, 191651, 176402, 56854, 173428, 11738, 30251,
    226200, 54436, 224421, 30418, 24493, 185578, 29067, 65548, 197453, 191604, 196961, 262323,
    11937, 39334, 48560, 25348, 252722, 81342, 12466, 58696, 98637, 173694, 164029, 161272, 89716,
    219956, 90960, 183028, 2241, 119112, 238033, 314641, 137493, 11230, 87201, 247150, 39293,
    131185, 206365, 85628, 238074, 258750, 36225, 106002, 337504, 127869, 159124, 67710, 87476,
    232845, 98942, 232721, 92348, 93091, 102765, 58846, 307493, 128420, 25648, 3866, 306214,
    252945, 138896, 257904, 122357, 335497, 121718, 12703, 134304, 86442, 145714, 297650, 200412,
    68166, 176652, 67122, 170831, 12825, 166516, 323401, 41966, 156477, 171676, 105730, 159058,
    93588, 128221, 80961, 200352, 252992, 93674, 101252, 99751, 197988, 153604, 143317, 203689,
    85632, 102740, 112640, 57304, 231492, 85472, 51907, 39484, 135202, 192311, 250833, 135226,
    184212, 238103, 128338, 138178, 176930, 98743, 87519, 90202, 87531, 145015, 36375, 295103,
    271322, 115248, 85668, 94207, 85682, 260838, 159512, 205683, 147619, 58512, 207487, 43566,
    53174, 200377, 253076, 220219, 171406, 209364, 132124, 211912, 223732, 38069, 83956, 4065,
    249317, 78514, 129546, 171505, 42777, 148190, 32055, 93246, 85974, 122697, 66356, 48896,
    190350, 24882, 115535, 189963, 4210, 200978, 213761, 68440, 251097, 36484, 14085, 173647,
    202642, 202745, 313029, 127957, 165108, 93440, 192229, 323277, 30117, 28689, 219918, 129727,
    48987, 209391, 113070, 247182, 78254, 237298, 190138, 58740, 115040, 130499, 112603, 78303,
    147612, 138160, 3661, 43422, 235105, 4560, 4591, 58326, 191722, 155352, 87313, 166884, 225777,
    121748, 290677, 88572, 121760, 249410, 78541, 253333, 138711, 106478, 78579, 118397, 198052,
    81499, 122618, 152229, 186297, 200426, 85497, 94026, 177154, 105772, 25912, 135341, 262272,
    77795, 220361, 53007, 84401, 3170, 32596, 121892, 160691, 300262, 77894, 247673, 25055, 14186,
    241686, 156731, 183918, 307582, 362709, 243962, 291140, 211483, 354984, 300359]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [177672, 203952, 307592, 233050, 94388, 335504, 297820, 328743, 306277, 348601, 244005, 15693,
    207658, 285378, 344046, 15722, 205746, 300686, 346720, 100451, 139351, 237375, 296518, 82752,
    341891, 212057, 100131, 204086, 285529, 203277, 113144, 331924, 285591, 338194, 338215,
    174095, 224934, 201357, 178133, 116194, 113155, 110527, 358158, 350066, 198543, 216515,
    227361, 216531, 335558, 116397, 182019, 280043, 345875, 297948, 5445, 276660, 317560, 327648,
    304117, 107415, 297965, 148976, 259287, 337955, 192932, 233363, 334641, 5631, 350379, 233388,
    237655, 322144, 192963, 227484, 332463, 341092, 70372, 356871, 345909, 216815, 167441, 263926,
    293713, 355699, 339313, 242073, 94621, 118629, 175954, 282815, 191424, 238793, 167674, 300875,
    344861, 150376, 340581, 200542, 33024, 248220, 179349, 164149, 286076, 136413, 312404, 187521,
    153422, 163255, 311584, 317759, 320439, 179409, 146559, 357195, 350238, 257327, 304506,
    282003, 249993, 61011, 338908, 72940, 314772, 72968, 154883, 245689, 362720, 311604, 280764,
    199038, 306790, 355487, 160310, 96608, 61380, 184090, 302995, 184470, 61458, 264478, 199175,
    194219, 280888, 316564, 316590, 125394, 168854, 239491, 313675, 283899, 168920, 348894,
    362748, 19603, 164189, 355579, 194277, 279567, 358235, 325062, 282282, 152671, 19813, 301318,
    36867, 325861, 134490, 266790, 218277, 150947, 360251, 145296, 125764, 158702, 269334, 158751,
    189716, 255110, 362102, 145313, 158763, 298959, 134560, 54741, 245971, 317899, 345306, 126013,
    218566, 29627, 351564, 324405, 347348, 299017, 81983, 20257, 246076, 205257, 281179, 214366,
    331120, 146361, 231592, 97464, 357901, 62139, 223226, 194493, 328202, 180242, 133236, 199405,
    328633, 191128, 336748, 180348, 255277, 336405, 108109, 40067, 180428, 314952, 40081, 239845,
    282757, 249070, 239869, 199502, 103346, 270884, 108423, 188307, 21061, 126262, 287050, 108506,
    108521, 288685, 88144, 47465, 325205, 172456, 184518, 264838, 113454, 310973, 47531, 345377,
    133288, 235410, 126384, 74568, 235429, 361855, 327051, 355410, 172548, 30825, 110957, 315083,
    246538, 319129, 21419, 343646, 229736, 142424, 339630, 201260, 293264, 310710, 293525, 21565,
    275030, 344731, 316311, 338011, 264996, 180950, 180972, 231656, 314446, 142564, 266015,
    328172, 299291, 142609, 293004, 316101, 327095, 182924, 181123, 181140, 286797, 195058,
    181153, 356290, 294730, 142790, 360835, 331244, 75074, 252283, 169766, 240117, 240130, 201266,
    172680, 322841, 130973, 126787, 195188, 328249, 248631, 321438, 117664, 48021, 344984, 263145,
    299404, 49851, 358290, 80121, 256120, 348514, 310737, 310509, 347958, 109492, 275708, 275065]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 27433, 34187, 90918, 37834, 75487, 90908, 37274, 126985, 37553, 134802, 27780, 98409,
    129944, 85296, 29893, 188, 30994, 22831, 82217, 119832, 232007, 75775, 214862, 222131, 224033,
    202232, 103379, 129934, 50862, 99563, 33557, 158892, 9425, 113811, 235475, 22707, 9568,
    256229, 164477, 31176, 104210, 243007, 257333, 9942, 240160, 63514, 151929, 111063, 83205,
    127130, 134597, 41279, 197602, 313286, 234816, 297375, 129902, 164693, 181314, 127277, 9392,
    164444, 49544, 188608, 23836, 249231, 164717, 164013, 109692, 112126, 275094, 260741, 55255,
    57645, 23593, 170295, 56015, 294846, 279743, 120376, 77170, 51699, 1245, 1079, 86848, 257549,
    252621, 109560, 86257, 56103, 22885, 120436, 28410, 52989, 10224, 188692, 54596, 118003,
    85394, 86783, 35347, 130016, 1003, 10113, 114165, 241171, 48379, 103511, 170505, 219568,
    35361, 49619, 275108, 23075, 161639, 247456, 314810, 252540, 56129, 28392, 34271, 127685,
    1421, 10477, 23695, 76627, 35684, 220069, 152904, 56481, 130044, 129643, 58858, 57450, 66934,
    63343, 101422, 23674, 76221, 10016, 1050, 120409, 63922, 34301, 88925, 243015, 63996, 160528,
    237118, 1491, 155474, 211738, 100343, 165171, 85447, 159078, 92544, 155695, 1776, 120683,
    230905, 103845, 2079, 219818, 151969, 290785, 155553, 316215, 243481, 272981, 191688, 252846,
    57115, 121119, 109814, 316765, 183874, 81351, 102687, 251069, 92272, 58061, 242709, 247522,
    105192, 147856, 274510, 238090, 88748, 132425, 50472, 86103, 130109, 278731, 293910, 278615,
    198044, 91019, 55684, 165197, 156034, 221548, 104594, 41512, 42017, 271284, 215411, 111110,
    165269, 119099, 249330, 57784, 223410, 165400, 128156, 196757, 82631, 11341, 250811, 99657,
    92252, 215374, 138402, 57981, 284219, 252362, 39364, 206435, 92964, 134007, 176520, 241292,
    198207, 226562, 251781, 36351, 14483, 163603, 67803, 267587, 3817, 171353, 156219, 87553,
    67968, 4612, 14672, 114623, 216062, 152176, 118080, 261299, 49998, 129523, 131545, 220240,
    225044, 123050, 121807, 23802, 211368, 114690, 43621, 166433, 106549, 144556, 143255, 121857,
    68386, 4227, 323056, 119288, 224465, 281500, 12891, 82712, 165954, 237750, 222626, 78869,
    258948, 348204, 274907, 274776, 329350, 115852, 334666, 177799, 360543, 253662, 355661, 69730,
    348215, 279992, 257275, 261003, 204170, 259125, 183966, 348243, 198547, 300743, 175907,
    332362, 359657, 257795, 152479, 152840, 18722, 61165, 224657, 264403, 163956, 361679, 266534,
    150744, 125381, 134756, 316861, 264566, 344927, 61631, 350859, 194459, 176142, 337388, 286503,
    250636, 73972, 306992, 319759, 169513, 151337, 356225, 242625, 200693, 176180, 265986, 354841,
    302459, 47706, 225614, 315019, 362752, 292897, 312901, 213575, 21699, 292936, 197234, 37141,
    98265, 325594, 151903]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [29822, 34147, 219404, 158857, 102356, 260699, 242875, 164266, 33579, 100723, 33736, 27672,
    258394, 89275, 35835, 111130, 118898, 129492, 153743, 89225, 50941, 10844, 215092, 28441,
    306198, 247551, 221632, 58632, 48932, 258500, 55591, 56118, 10250, 64196, 305261, 35898,
    93547, 102420, 161066, 3324, 128090, 3461, 137546, 146994, 92238, 121964, 65001, 303847,
    275850, 226850, 114447, 101633, 77512, 128323, 279775, 138226, 4645, 159249, 263476, 51586,
    261948, 153981, 283067, 99046, 302506, 183082, 32761, 347539, 5672, 352797, 317821, 321203,
    107811, 107928, 188052, 108241, 62891, 33494, 188546]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34147, 261390, 22280, 27493, 158857, 206199, 242875, 258500, 33736, 225988, 27636, 33579,
    127027, 23274, 89225, 34229, 35835, 137285, 54628, 22832, 76228, 111130, 76846, 137338,
    153743, 161066, 81141, 279775, 56118, 101436, 10250, 49894, 91788, 197401, 11169, 35898,
    93547, 128088, 3461, 92238, 105042, 121533, 11903, 220138, 226850, 114447, 42488, 29162,
    138226, 241352, 4645, 290950, 136294, 173276, 66254, 263476, 51586, 190176, 48932, 319390,
    5672, 311577, 352787, 249914, 284131, 314281, 321203, 107811, 108668, 205535, 74722, 21589,
    47723]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [29822, 219404, 50710, 102356, 100723, 103403, 134842, 164304, 164266, 52769, 50226, 118898,
    103438, 75862, 89275, 99947, 50941, 101436, 243029, 129492, 153743, 63169, 447, 184591, 55591,
    127419, 51126, 155278, 28441, 197693, 173775, 137546, 146994, 247551, 4645, 15512, 219698,
    10844, 64196, 76462, 305261, 82543, 219754, 102420, 77280, 3324, 51442, 153768, 152014,
    183055, 92238, 121964, 92828, 50393, 311894, 14291, 226850, 101633, 101656, 77512, 128323,
    54139, 138226, 121728, 253260, 156335, 216207, 39586, 106480, 263476, 261948, 66415, 225233,
    294940, 319390, 32761, 5672, 18567, 352797, 249914, 356109, 317821, 276057, 129052, 188052,
    33494]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [261390, 27493, 102356, 206199, 37846, 22917, 100723, 34229, 27636, 242875, 55531, 118898,
    23274, 243029, 89227, 99947, 50941, 127419, 236608, 137285, 260795, 184591, 101436, 49894,
    155278, 10844, 76228, 64604, 161066, 4645, 112879, 4152, 63169, 235930, 91788, 76462, 305261,
    93547, 183055, 121964, 24517, 92828, 311894, 66027, 226850, 101633, 101656, 77512, 105169,
    42488, 128323, 241352, 216207, 290950, 67080, 48842, 4163, 279852, 51586, 33789, 261948,
    48932, 161865, 308929, 319390, 352787, 249914, 356109, 357267, 343416, 317821, 314281, 321203,
    107811, 107928, 316302, 188052, 246453]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 261390, 22280, 27433, 75487, 126985, 37274, 37553, 27493, 98409, 129944, 85296, 163209,
    188, 29893, 232007, 9256, 33557, 169988, 30006, 206199, 22831, 82217, 30994, 34231, 225988,
    222131, 63169, 99563, 9942, 164477, 127027, 158892, 99640, 242831, 151929, 89227, 130016,
    63514, 242875, 27636, 197602, 75747, 134597, 35347, 243007, 41279, 197266, 9392, 256870,
    164693, 1190, 23274, 176318, 64604, 22707, 54628, 203221, 28410, 11057, 118898, 257549, 38535,
    54596, 197401, 111063, 1003, 127685, 120436, 170295, 249231, 219568, 86848, 294846, 275092,
    252621, 275108, 252677, 10113, 1050, 164717, 88925, 91788, 188692, 137338, 137285, 51699,
    101436, 155278, 52989, 114165, 63996, 23695, 197813, 314510, 161639, 51649, 103445, 101422,
    22885, 135062, 49894, 1421, 222233, 1491, 144738, 11169, 1755, 3461, 151969, 290785, 65468,
    314808, 38874, 104704, 247522, 58858, 51586, 40414, 1355, 88875, 56129, 28392, 215138, 23674,
    10016, 76228, 63922, 252583, 76846, 155474, 309626, 185430, 238015, 276270, 85447, 35898,
    221544, 104594, 271284, 65877, 2641, 183594, 159105, 155567, 152904, 272981, 226731, 104674,
    82631, 121191, 109814, 102687, 198162, 80945, 92889, 267450, 105192, 128270, 238090, 88495,
    66764, 42488, 36351, 67803, 67875, 156219, 14672, 86105, 241352, 289200, 276414, 123050,
    121807, 136294, 201723, 226640, 279852, 28113, 89392, 113807, 230685, 76340, 41191, 87125,
    165197, 41512, 42017, 155695, 165269, 11654, 302549, 249330, 57784, 30393, 50449, 134229,
    48428, 120706, 42183, 191688, 196757, 57115, 121533, 11903, 99657, 92252, 129643, 81351,
    57981, 186157, 153005, 284219, 201654, 267654, 92964, 215748, 176522, 58099, 247514, 98873,
    105169, 198207, 35399, 15302, 252910, 43356, 153806, 143364, 191911, 106129, 57429, 163617,
    50472, 87553, 67968, 159522, 175789, 4014, 112819, 220240, 211368, 173276, 166433, 106549,
    253346, 340113, 156347, 223750, 121857, 68192, 77056, 190176, 25004, 129706, 48932, 289230,
    30575, 249528, 237750, 291092, 332974, 78869, 223791, 261954, 274907, 328702, 274778, 115852,
    334666, 320673, 100117, 262783, 250387, 360543, 69653, 253662, 355661, 348215, 279992, 315254,
    183966, 348243, 198547, 300743, 223894, 319390, 359657, 5650, 343299, 352417, 323796, 60397,
    152840, 294337, 334944, 249914, 204852, 72808, 61167, 280819, 264403, 264437, 298741, 168693,
    361679, 150744, 125366, 125381, 317849, 329631, 264566, 73277, 344927, 194459, 314281, 321203,
    107811, 333347, 250636, 126203, 74090, 213317, 74287, 344656, 169513, 208849, 362362, 246453,
    356225, 97867, 328013, 265986, 21589, 180912, 312901, 21703]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [34147, 90908, 27780, 34187, 90918, 134802, 158857, 246886, 119832, 224033, 22857, 104210,
    214862, 256229, 83205, 258500, 49544, 235475, 164601, 112126, 181314, 82083, 129934, 56118,
    35835, 1079, 241171, 111130, 279743, 86783, 252540, 9425, 30131, 34271, 23595, 22832, 34301,
    237118, 49619, 211738, 65658, 161066, 81141, 84111, 243481, 121559, 274510, 66934, 131545,
    130109, 105599, 56103, 247042, 226033, 35684, 156034, 128088, 252846, 165481, 11341, 138402,
    251069, 39364, 227005, 241292, 101656, 92297, 251781, 4488, 171353, 4612, 114623, 202688,
    129523, 78463, 43621, 278615, 263476, 52106, 106913, 303896, 257093, 78905, 329350, 177799,
    69730, 357050, 178171, 175907, 5672, 268883, 311577, 179373, 18722, 266534, 134756, 316861,
    284131, 246167, 73972, 307096, 151337, 194787, 205535, 346191, 117446, 302459, 47706, 225614,
    292897]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [34147, 22365, 221775, 54809, 34187, 134802, 158857, 246886, 87, 75603, 224033, 161547, 22857,
    75846, 40930, 22917, 63343, 256229, 242211, 83205, 27581, 91542, 219699, 82083, 307412,
    200162, 63706, 10218, 112040, 131700, 34275, 56118, 51126, 211738, 202436, 81141, 84111,
    34271, 215163, 82345, 111130, 136182, 65658, 240346, 92820, 121559, 131545, 105599, 52106,
    50700, 235930, 56209, 197354, 120563, 22832, 249239, 34301, 237118, 247052, 30060, 63831,
    252322, 121208, 227005, 37405, 222417, 12634, 48750, 129523, 78463, 106359, 66191, 224213,
    43629, 278615, 106913, 94301, 303896, 347996, 69730, 259230, 357050, 291265, 268883, 179373,
    179407, 315772, 246167, 62209, 108036, 307096, 194787, 312959, 307127, 205535, 346449, 346191]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [90908, 27780, 34187, 134802, 119832, 100723, 75775, 37846, 224033, 103379, 22917, 214862,
    104210, 202232, 256229, 235475, 127277, 55255, 49544, 83205, 112126, 10729, 118003, 40930,
    129934, 86278, 91542, 120376, 51126, 1079, 241171, 111130, 236608, 164601, 181314, 279743,
    220069, 86783, 63343, 9425, 230671, 56103, 34271, 197354, 23593, 76221, 100954, 34301, 237118,
    76627, 49619, 243481, 24517, 92828, 274510, 4645, 130099, 235930, 184591, 99947, 120409,
    48379, 226033, 51037, 156034, 93511, 54646, 163476, 219805, 252846, 11341, 311894, 66027,
    101656, 92297, 12634, 14483, 4488, 128412, 88738, 129523, 131545, 78463, 112879, 33789,
    257093, 329350, 177799, 69730, 159980, 244395, 18722, 60894, 46606, 266534, 134756, 316861,
    353605, 73972, 107928, 307096, 151337, 302459, 47706, 294713, 225614, 341429, 292897]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [27780, 87, 134802, 119832, 22857, 30044, 22917, 34275, 103379, 75846, 40930, 63343, 91515,
    63706, 242211, 82083, 48450, 10216, 86278, 91542, 200162, 184810, 219699, 1099, 112126,
    235930, 131700, 236608, 164601, 50700, 33579, 49544, 56118, 34271, 100954, 241171, 160502,
    112040, 84111, 112397, 22959, 56103, 30131, 51126, 215163, 247052, 226033, 65658, 349945,
    120683, 219805, 243481, 24517, 92820, 131545, 105599, 52106, 119710, 230671, 252665, 197354,
    159011, 249239, 55991, 30161, 48379, 196357, 41217, 173331, 93511, 215411, 65865, 163476,
    191830, 41680, 295151, 11341, 66027, 121559, 66617, 92297, 37405, 12634, 66098, 136750, 48750,
    4612, 78463, 225044, 224213, 43629, 33789, 87603, 102775, 347639, 106913, 197038, 257093,
    347996, 78905, 261981, 177799, 357050, 159980, 244395, 268883, 179373, 46583, 46606, 353605,
    151337, 194787, 312959, 346191, 294713, 341429, 292897]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [102352, 90908, 37274, 134802, 98409, 27780, 50710, 164266, 129944, 85296, 100723, 143023,
    31063, 22831, 37846, 202232, 164333, 82217, 75775, 104111, 164304, 224033, 99563, 158892,
    103379, 22707, 129934, 63169, 63196, 98455, 111883, 83324, 63385, 103403, 9425, 50226, 214862,
    23003, 225689, 55088, 151929, 257333, 111063, 275225, 164460, 9942, 75779, 276145, 88408,
    129902, 249231, 119898, 100738, 52769, 101436, 114051, 134597, 146382, 188608, 164693, 64604,
    297375, 164013, 112126, 31093, 49544, 294846, 118898, 275094, 241152, 182995, 279743, 120376,
    252621, 197401, 85394, 197266, 127277, 55255, 23593, 1421, 10192, 219568, 82225, 109692,
    91064, 260741, 118003, 197693, 103438, 27946, 29868, 31436, 50941, 28410, 23144, 35334,
    235930, 111532, 86257, 51086, 447, 57645, 56101, 104371, 134147, 164717, 112070, 48379, 10985,
    913, 10496, 63343, 206060, 34271, 10844, 100954, 1245, 56015, 241171, 76631, 164653, 825,
    176344, 131145, 137285, 237934, 56481, 263263, 10113, 22885, 127419, 51126, 155278, 219698,
    230685, 114165, 63996, 76462, 51037, 983, 23057, 35684, 170685, 241279, 82631, 190233, 50393,
    77424, 99947, 25085, 136969, 28392, 64699, 23836, 76221, 34301, 98532, 188692, 82182, 156034,
    104594, 41512, 1776, 159166, 29011, 2641, 220069, 161639, 243481, 31918, 2118, 57026, 121119,
    250811, 129643, 209272, 226844, 93160, 52119, 247619, 184591, 224968, 134925, 101422, 215138,
    23674, 120409, 41191, 1079, 55684, 221483, 76648, 159078, 98806, 66492, 230905, 134229,
    219818, 155553, 183055, 225111, 2714, 272981, 121964, 92828, 99659, 28570, 231213, 66027,
    316765, 102687, 65610, 252362, 92272, 14291, 247551, 274510, 14483, 203423, 176617, 2824,
    88748, 262544, 29136, 57450, 132425, 148070, 4645, 261299, 265327, 323605, 114667, 266968,
    129523, 4023, 216207, 130099, 14841, 278731, 24124, 33791, 123180, 77710, 77052, 68386, 59117,
    136669, 103642, 28128, 135064, 165197, 215242, 311026, 175597, 215411, 111110, 119099, 57784,
    293836, 223410, 2729, 11765, 191688, 147477, 41754, 201635, 215374, 311894, 314810, 92889,
    284223, 122051, 122111, 14263, 251069, 206445, 58061, 115067, 176520, 101633, 241288, 101656,
    77512, 98873, 105192, 37679, 51950, 226562, 94180, 58261, 112683, 128323, 32026, 122306,
    15422, 156194, 87270, 67777, 267587, 154198, 128412, 13559, 156219, 135055, 121664, 173866,
    267642, 241353, 114595, 216062, 152176, 101336, 41856, 121728, 253260, 130371, 207493, 219851,
    200397, 91121, 84293, 293870, 211368, 67080, 110269, 166433, 293910, 106480, 4152, 232178,
    144556, 4163, 12751, 165790, 114770, 242049, 171634, 32553, 138758, 36109, 287215, 173981,
    12861, 114935, 78726, 81550, 303861, 67425, 94107, 284655, 136789, 192448, 139025, 258948,
    355316, 139193, 163712, 274776, 329350, 334666, 159847, 177799, 148466, 34061, 355628, 189287,
    276578, 355661, 84490, 204170, 315274, 118556, 16238, 300743, 257156, 224527, 44224, 294932,
    359657, 198629, 116611, 339302, 309006, 238718, 44539, 250989, 194066, 289847, 346310, 335303,
    352787, 249914, 349617, 212924, 324846, 249933, 236964, 60894, 361393, 358317, 310947, 72976,
    8043, 343402, 61165, 356109, 163956, 317821, 150744, 134756, 315838, 316861, 239573, 264566,
    287021, 312838, 179928, 141712, 194417, 20131, 131552, 286503, 276057, 129052, 180276, 107944,
    188052, 307036, 210550, 314972, 242197, 246390, 230540, 113424, 169515, 151337, 199640,
    356225, 133324, 169536, 30847, 206776, 288776, 180692, 354841, 246577, 199788, 346636, 315017]
private theorem eq12c0 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 3, -4) (1, 1, 0)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [362754, 292897, 312901, 302473, 213575, 312971, 29668, 88268, 109154, 109197, 347182, 175238,
    325828, 175249, 279641, 98265, 109381, 151903, 310518, 109510]
private theorem eq12c450 : m12c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 3, -4) (1, 1, 0)
  c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 3, -4) (1, 1, 0) (c12c0
  ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [22267, 219404, 29822, 27433, 27512, 126985, 75487, 37834, 129886, 37553, 256229, 31176, 313286,
    41279, 275234, 181314, 104210, 234816, 86783, 80328, 164444, 197602, 84080, 113811, 77170,
    51699, 120436, 9789, 89275, 76779, 215092, 64196, 28441, 86848, 38554, 103845, 173775, 65440,
    121184, 247522, 57270, 131545, 15512, 101399, 127685, 226172, 10016, 170505, 23545, 82543,
    77288, 3324, 51442, 11702, 137546, 316215, 92252, 88465, 130044, 112182, 81351, 138402,
    112424, 296441, 242709, 58904, 42601, 121857, 93268, 111374, 173956, 211394, 78671, 106737,
    89158, 211428, 261948, 12891, 132181, 250340, 78887, 115852, 279992, 261003, 84508, 238593,
    352417, 18567, 324371, 19207, 361679, 266534, 179800, 283914, 344927, 297096, 79926, 250636,
    319759, 329013, 85228]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [27433, 75487, 27512, 126985, 37553, 37834, 188, 30044, 33557, 109625, 232007, 98394, 22917,
    256229, 83205, 31176, 313286, 164477, 235475, 102391, 41279, 230671, 77170, 113807, 181314,
    55531, 86783, 240160, 164444, 63514, 51699, 120436, 170505, 109560, 130016, 197602, 257549,
    38554, 31694, 31398, 103845, 247522, 270944, 40930, 113811, 91632, 76779, 103445, 91019,
    101096, 10016, 1050, 76228, 10224, 1491, 35361, 86848, 23545, 302549, 152904, 183874, 81351,
    128270, 147856, 58858, 58904, 112879, 198044, 35347, 127685, 10477, 52989, 103511, 23695,
    236608, 155474, 176359, 55327, 100343, 249330, 163476, 219805, 165400, 316215, 196757, 57115,
    36208, 138402, 198172, 80945, 242709, 105169, 153624, 36351, 52596, 266955, 50472, 87553,
    159522, 118094, 37456, 131545, 241361, 147693, 121857, 51586, 173946, 173957, 78671, 132558,
    106737, 323056, 183558, 12891, 165954, 348204, 115852, 261003, 319390, 352417, 72808, 358754,
    361679, 266534, 283914, 344927, 245788, 73572, 236989, 107811, 250636, 319759, 246453, 108636,
    242625, 278368, 339602, 265986, 301526, 302459, 180928, 176193, 316125]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54775, 22267, 219404, 54793, 126985, 30044, 200152, 129886, 163207, 164276, 246900, 136177,
    9339, 41279, 231392, 82059, 242941, 313286, 275234, 86783, 240176, 113811, 181314, 84080,
    40930, 85535, 111273, 89392, 76846, 52795, 287247, 89108, 48264, 77170, 104968, 64196, 236608,
    50967, 38554, 3324, 173775, 57013, 121184, 112182, 309703, 300134, 114803, 15512, 76779,
    101399, 38728, 119731, 55771, 171057, 102829, 103845, 11702, 316215, 65440, 92248, 226384,
    270289, 80945, 226976, 296441, 57270, 320575, 93268, 315179, 78671, 211428, 132181, 340709,
    250340, 238456, 227175, 159871, 261003, 238593, 44168, 187437, 18567, 72808, 19207, 282188,
    297096, 79926, 20481, 299123, 176231, 360611]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [54793, 163207, 200152, 37553, 33557, 30044, 129886, 226057, 27932, 146688, 104112, 231392,
    98394, 50700, 82059, 242937, 102391, 31076, 80328, 130016, 48264, 339, 230671, 113807, 240176,
    86278, 91632, 203593, 114104, 84080, 130325, 121184, 309703, 40930, 35347, 22959, 89392,
    100923, 170505, 76846, 219656, 33870, 120505, 38554, 31694, 89108, 101058, 119989, 229982,
    382, 103445, 23239, 10016, 38728, 89705, 23545, 93513, 65677, 57013, 183874, 226976, 181578,
    270944, 58904, 112879, 51586, 165954, 101399, 221779, 52989, 23605, 112098, 155474, 846,
    55327, 120829, 65865, 28230, 102926, 282932, 83824, 196757, 57151, 241217, 297688, 251677,
    80945, 215748, 147856, 235102, 210205, 131413, 78369, 232910, 266955, 67874, 201383, 87298,
    105506, 309742, 222482, 121784, 14830, 52097, 14882, 93268, 173946, 173957, 211428, 14016,
    113019, 334341, 250340, 238525, 279992, 261003, 238593, 309231, 5650, 101956, 354132, 193158,
    72808, 286088, 362280, 19207, 282188, 361679, 266534, 179812, 344927, 297096, 305715, 73572,
    79926, 151112, 199389, 20481, 252238, 129095, 126362, 108636, 278368, 180928, 176231, 281654,
    209009]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [37274, 37553, 98409, 27780, 75497, 119832, 9256, 100723, 50700, 206199, 98394, 31063, 37846,
    202232, 30044, 22831, 33557, 164333, 114051, 103379, 22917, 188, 119898, 40930, 158892, 22707,
    229982, 63169, 230836, 146688, 131570, 75779, 37575, 27827, 91632, 9942, 164477, 23003, 99640,
    31076, 297375, 52769, 91542, 226057, 101436, 63514, 164450, 143040, 130016, 22959, 279743,
    64604, 235930, 197602, 262247, 134597, 49544, 109560, 55255, 146382, 1099, 89705, 197401,
    31694, 86257, 86278, 170505, 219656, 112126, 118898, 275092, 55474, 197266, 82258, 9392,
    48450, 196357, 164601, 257549, 49619, 55531, 29942, 63343, 230671, 56103, 215171, 100954,
    236608, 188692, 23136, 82225, 33594, 101096, 34271, 197354, 120409, 56015, 114167, 241171,
    10049, 131688, 261696, 137285, 176321, 31436, 10113, 88915, 48379, 10977, 10224, 203606,
    10537, 215286, 99947, 57645, 51699, 136969, 91019, 203221, 28410, 113807, 41191, 76627,
    219582, 1316, 10737, 31531, 170446, 232599, 13036, 161639, 130325, 109848, 263263, 104704,
    101058, 183874, 297688, 48434, 88875, 103445, 185205, 89392, 215148, 155278, 249239, 76228,
    160528, 76846, 176359, 93511, 92592, 93547, 104594, 349945, 159166, 65865, 2641, 183594,
    151969, 220069, 243481, 82631, 52814, 92828, 99657, 92252, 66027, 36208, 270944, 48750,
    252665, 51126, 23674, 10016, 104371, 55684, 76648, 309626, 55327, 173331, 311026, 215411,
    28230, 48428, 165400, 11765, 65468, 38666, 24517, 316381, 185584, 131980, 114266, 129626,
    28570, 231209, 38874, 129643, 65610, 66617, 267448, 240837, 39390, 128270, 198207, 147856,
    274510, 181578, 67777, 177352, 58904, 163617, 306010, 29162, 87553, 159522, 4645, 87298,
    114671, 266972, 112879, 14830, 249429, 4152, 3060, 51586, 33789, 242049, 102775, 281500,
    184591, 164756, 10268, 52989, 30161, 23695, 155474, 238015, 226245, 325880, 249330, 202575,
    163476, 166153, 314510, 219805, 200193, 196757, 39309, 11341, 121119, 311894, 80945, 284223,
    92916, 122079, 14263, 251069, 215748, 92297, 98865, 105169, 37405, 31942, 235013, 122192,
    66764, 51950, 281793, 112683, 99785, 101301, 131413, 2868, 57429, 3817, 266955, 50470, 101328,
    235827, 148127, 210886, 38891, 225044, 173276, 110269, 293910, 4163, 114770, 223750, 12761,
    121857, 87603, 166469, 77642, 297716, 89040, 173946, 77710, 123200, 32553, 132558, 36109,
    15496, 173981, 138786, 192376, 123274, 106737, 78726, 92484, 68386, 323056, 14016, 183558,
    224479, 67425, 66415, 24973, 332862, 243842, 25004, 284655, 59117, 82726, 165954, 29420,
    43040, 77865, 207353, 53529, 103022, 307280, 257093, 303946, 328702, 356589, 163712, 334666,
    318582, 159847, 177799, 32716, 329963, 167179, 227382, 16424, 148971, 319390, 359657, 319404,
    355034, 195685, 198720, 238718, 119541, 273342, 227796, 354132, 172775, 193158, 70454, 358414,
    263964, 315387, 336706, 346310, 249914, 72808, 286088, 234072, 60894, 358754, 343402, 362280,
    242531, 46606, 343416, 346497, 361679, 54290, 221054, 334305, 125366, 150779, 179812, 315838,
    125468, 329631, 292309, 239573, 264566, 344927, 213097, 214747, 354574, 73379, 287021, 33143,
    187677, 290092, 286381, 221120, 20131, 73572, 335082, 296073, 194459, 236989, 321203, 151064,
    317932, 151112, 300171, 218696, 333347, 353605, 110780, 248486, 107928, 107944, 307036,
    260361, 74243, 237846, 301449, 97681, 308439, 199571, 237585, 151337, 246453, 242594, 325248,
    278368, 339602, 362533, 277753, 341429, 348974, 312901, 213612, 313336, 342815, 299337,
    317275, 293594, 325828, 175249]
private theorem eq17c0 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, -4) (1, 1, 0)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [62843, 213656, 325489, 98265, 109383, 98315, 248666, 310518, 109506]
private theorem eq17c450 : m17c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, -4) (1, 1, 0)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, -4) (1, 1, 0) (c17c0
  ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [27433, 27512, 75487, 134802, 85296, 90908, 29893, 27493, 224033, 75775, 163209, 82217, 143023,
    99563, 104111, 129944, 232007, 129934, 31176, 214862, 151929, 257333, 275225, 27636, 242875,
    63196, 129902, 23593, 118003, 240160, 1190, 120376, 275108, 35347, 88408, 50941, 249231,
    41279, 294846, 164444, 111063, 164693, 22885, 135064, 127419, 34301, 63996, 23274, 203593,
    10496, 109814, 1003, 127685, 76221, 1050, 1245, 1491, 221483, 10729, 252621, 31398, 237934,
    155695, 230905, 302549, 241279, 134229, 219818, 155553, 225111, 272981, 191688, 121964,
    102687, 247522, 36351, 86105, 123050, 225689, 111532, 28392, 101422, 49894, 120436, 1421,
    164717, 1079, 103511, 76462, 23545, 38554, 35684, 98806, 221544, 41512, 2267, 271284, 65879,
    57784, 92202, 145840, 2729, 57115, 41754, 92889, 201654, 252362, 58061, 134007, 176520,
    101656, 105192, 35399, 12634, 106129, 267587, 154198, 128412, 90246, 58858, 88748, 67875,
    67968, 267642, 241353, 114595, 131545, 200397, 216207, 219862, 241361, 136294, 130099, 211368,
    198044, 316357, 247619, 67335, 112925, 77052, 114905, 98752, 43000, 12891, 136669, 237750,
    297782, 328681, 348204, 320604, 274776, 300743, 159980, 139731, 5650, 352417, 294337, 352787,
    60840, 61165, 163956, 298741, 134756, 283914, 245788, 141712, 61631, 314281, 250636, 180278,
    316302, 242197, 169513, 199642, 356225, 242625, 265986, 354841, 301526, 292897, 29668, 176193,
    109154, 316125, 47860, 224827, 151903]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8, 22280, 27433, 75549, 85296, 163209, 103805, 99563, 82083, 129944, 127144, 27493, 100658,
    27932, 188628, 275225, 153259, 22857, 127027, 34275, 31106, 315, 80364, 160502, 1190, 232007,
    91515, 225988, 10216, 41279, 275108, 131700, 354, 55596, 23274, 137255, 111509, 161044,
    260763, 33578, 129934, 206060, 55336, 54628, 1003, 64699, 222233, 120420, 41326, 83340, 98540,
    1491, 76830, 119757, 230905, 302549, 75863, 164693, 101422, 22885, 135062, 120436, 1421, 1050,
    249231, 164717, 63996, 41217, 23545, 101142, 221544, 271284, 65877, 3461, 42183, 283031,
    201654, 76740, 101656, 121650, 35399, 12634, 106129, 165583, 202681, 14700, 166405, 201723,
    14880, 270351, 78671, 190176, 14106, 106913, 197038, 237750, 328681, 211104, 274778, 244251,
    348215, 159980, 139731, 5650, 107565, 216867, 323796, 61167, 8428, 125381, 172303, 283914,
    73277, 245788]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [54793, 134802, 85296, 90908, 164266, 27493, 143023, 163207, 103805, 242809, 75775, 224033,
    75639, 31106, 104111, 49470, 129944, 127136, 27932, 339, 315, 276145, 102391, 63196, 98455,
    129934, 80328, 129902, 64699, 225689, 188608, 88408, 240176, 118003, 80364, 151929, 164653,
    91064, 260747, 35334, 64720, 9425, 55088, 50941, 23593, 63996, 88936, 203593, 120376, 161044,
    252621, 241279, 309703, 33578, 206060, 52532, 34301, 41326, 109659, 41131, 37341, 197693,
    309694, 65254, 183055, 103438, 9525, 382, 75863, 98519, 1421, 76221, 221779, 100923, 10192,
    1435, 1245, 82345, 98540, 76830, 846, 76462, 237934, 271284, 170685, 230905, 290406, 134229,
    225111, 2729, 191688, 121964, 101600, 226398, 102687, 226844, 165583, 100077, 27946, 50226,
    224968, 28392, 101399, 101422, 22885, 135064, 215163, 38728, 164717, 1079, 221483, 112098,
    35718, 221544, 119757, 65677, 223410, 282932, 202580, 57151, 128162, 92889, 122051, 122111,
    226976, 43356, 128323, 267587, 128412, 202681, 262544, 226453, 67874, 13559, 267642, 241353,
    323605, 41856, 130099, 67082, 198044, 52119, 14880, 316357, 93268, 247617, 12861, 294885,
    90401, 136669, 283157, 154510, 139193, 274776, 238525, 238531, 192755, 339302, 101956, 300577,
    289847, 356924, 189656, 352787, 236964, 310947, 61165, 356109, 306808, 343451, 317821, 134756,
    141712, 73561, 362782, 326438, 126362, 334202, 356225, 133324, 288776, 266655, 354841, 246600,
    292897, 175238, 338583, 151903]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [8, 75549, 103805, 27493, 242809, 143023, 127144, 100658, 129886, 27932, 75639, 91467, 91426,
    225689, 127027, 240176, 63196, 31106, 315, 339, 111509, 258487, 91515, 225988, 55088, 1190,
    11057, 9425, 83183, 80364, 170383, 203593, 161044, 76182, 33578, 131700, 9525, 354, 55596,
    34301, 10797, 27946, 75863, 76221, 221779, 41326, 98540, 1491, 76830, 23274, 846, 41217,
    10729, 119757, 302549, 284852, 32249, 260763, 25307, 36241, 165583, 52534, 163071, 101399,
    120436, 111560, 10844, 55641, 91042, 215163, 83340, 1480, 23605, 41398, 112098, 2267, 65677,
    290406, 76953, 243464, 42183, 223410, 145840, 2729, 289244, 283031, 137851, 12634, 130523,
    78369, 202681, 13559, 112751, 260913, 102256, 24093, 293870, 4105, 201717, 106514, 198044,
    52119, 14880, 316357, 320260, 114893, 14106, 131878, 40574, 237750, 297782, 69144, 139193,
    238525, 238531, 202284, 107377, 320788, 331464, 81690, 328596, 323796, 356924, 189656, 331653,
    179521, 224713, 340069, 360824, 141712]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [8, 52521, 35279, 80199, 158857, 50700, 75549, 40930, 137146, 27681, 82083, 91411, 119947, 166,
    33578, 127027, 232484, 127144, 22857, 188, 152976, 22606, 22917, 91515, 225988, 235958, 354,
    445, 235930, 131700, 34275, 99640, 63343, 111946, 183146, 236545, 144391, 40965, 86292,
    214952, 9895, 566, 91542, 200162, 75954, 9942, 164477, 134597, 307412, 63514, 197602, 120138,
    31238, 603, 50827, 495, 50838, 9680, 163071, 252592, 196951, 120420, 80791, 64550, 30328,
    86663, 120397, 164756, 48434, 76846, 76648, 243020, 203606, 195274, 55596, 171023, 75902,
    215163, 219587, 242211, 160502, 55843, 10224, 91788, 250785, 164601, 219690, 137338, 64119,
    155253, 249239, 50422, 279019, 235490, 38189, 34450, 51699, 101399, 111560, 230685, 86843,
    1099, 1316, 64058, 247014, 23159, 153566, 206092, 224972, 101096, 83340, 76560, 117812, 10322,
    275092, 144005, 101422, 101436, 63823, 23695, 118898, 64070, 303372, 257549, 983, 31641,
    144738, 120321, 155278, 1470, 23479, 1190, 27847, 89334, 120436, 49568, 103445, 51126, 219699,
    1491, 91019, 65035, 104579, 25109, 196271, 89757, 128014, 166088, 209255, 215694, 88948,
    11169, 147204, 11519, 2278, 98651, 257358, 176399, 276283, 166695, 284398, 252809, 215444,
    166705, 251701, 133633, 144883, 120668, 260859, 1868, 137459, 131847, 86068, 41654, 101558,
    11627, 76579, 284566, 243464, 57847, 120706, 42183, 258729, 144288, 11790, 130325, 113847,
    173331, 93547, 85593, 238019, 156085, 238033, 104624, 133698, 78035, 261273, 219763, 220018,
    236213, 173742, 252984, 131817, 256256, 236629, 53315, 131836, 36160, 258196, 203642, 221971,
    322020, 131920, 282985, 185931, 302574, 188987, 52820, 65289, 12998, 209241, 28901, 328367,
    131792, 290824, 249073, 65865, 65877, 302549, 4368, 247385, 290646, 48428, 2096, 231733,
    145840, 224421, 153005, 283031, 13258, 12634, 66098, 238090, 156190, 163528, 181576, 235013,
    186192, 78303, 66764, 250833, 136750, 78345, 248982, 144532, 57429, 48721, 159522, 58974,
    49636, 48781, 58990, 29169, 37445, 253076, 106367, 293868, 136294, 253333, 279860, 161802,
    68192, 156374, 102775, 14073, 82712, 14106, 131878, 53529, 77133, 43080, 202575, 235529,
    284517, 57977, 66617, 136241, 122079, 93674, 215748, 240837, 115056, 153604, 198207, 121650,
    37405, 15302, 155941, 145889, 110053, 31787, 92348, 192311, 213752, 138154, 135226, 300655,
    67719, 240288, 4591, 147978, 251802, 211082, 93792, 276503, 90202, 145017, 36375, 163617,
    85682, 67875, 260838, 159510, 123006, 156219, 90283, 159547, 25694, 175789, 138896, 224979,
    166884, 4663, 101814, 177617, 42641, 303788, 257632, 289157, 290950, 253429, 249317, 78514,
    226640, 3060, 12740, 198044, 340113, 127917, 198052, 186297, 185385, 192016, 320554, 14922,
    238248, 143410, 67335, 25849, 122737, 221621, 176694, 51635, 171654, 13943, 114874, 114893,
    12865, 106737, 118416, 123284, 92465, 57542, 49959, 159638, 113034, 43040, 300260, 207351,
    207363, 25053, 80945, 13133, 156104, 58752, 267456, 105994, 247193, 36225, 111673, 37679,
    181734, 130523, 98942, 101277, 92355, 270944, 14513, 119124, 238103, 112478, 122293, 177589,
    58512, 14754, 266972, 2977, 289200, 78471, 222483, 121779, 121807, 230114, 87603, 171549,
    25804, 166949, 32533, 173957, 290168, 166494, 171634, 84336, 122671, 122695, 132558, 36109,
    285218, 106715, 48910, 113912, 251097, 81607, 39702, 36484, 43000, 325506, 159291, 4776,
    40570, 197038, 291050, 307280, 238374, 197590, 317451, 15658, 303946, 115737, 69190]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [307592, 243986, 156879, 328702, 183363, 344014, 161912, 211129, 156903, 198339, 177878, 328582,
    100117, 118519, 157006, 272516, 177968, 339844, 139368, 233181, 349362, 203277, 113112,
    186464, 139564, 275179, 5125, 257262, 331924, 54487, 174062, 330422, 353019, 116293, 198543,
    52211, 167179, 332362, 227382, 355902, 159980, 174137, 16388, 171880, 107377, 223894, 299606,
    216671, 319390, 84529, 44351, 222856, 182081, 322144, 346564, 139776, 216725, 208115, 356871,
    334628, 116779, 293713, 238691, 242073, 44482, 331464, 107565, 186550, 119427, 118631, 178421,
    282801, 322200, 70454, 167643, 149249, 358400, 273373, 119009, 227835, 227848, 220584, 291454,
    198759, 157235, 157248, 29444, 361202, 331886, 356811, 167745, 94855, 356903, 355328, 326654,
    244643, 331067, 113328, 316428, 217029, 252442, 305103, 143442, 193245, 265537, 313655, 36708,
    135415, 329164, 355738, 345071, 313944, 254166, 146105, 291602, 289386, 351878, 249768,
    329260, 26288, 17486, 300914, 266205, 123516, 360399, 283264, 140251, 208456, 312300, 187027,
    344408, 304280, 268313, 71462, 291907, 349790, 316705, 95480, 343945, 328852, 144622, 36722,
    45346, 287869, 123753, 276812, 162975, 225285, 6747, 302739, 233684, 244915, 309984, 335373,
    212572, 289539, 6930, 29542, 271772, 264260, 308753, 45507, 233747, 304960, 217420, 174428,
    149904, 45616, 320119, 7143, 334890, 17908, 301132, 352413, 332393, 26461, 352236, 346952,
    168009, 320970, 324516, 273689, 212691, 298381, 18043, 353776, 338792, 217625, 132881, 343292,
    302861, 72152, 362794, 228547, 327321, 298488, 308013, 239251, 168279, 266517, 95785, 124320,
    273821, 217716, 245192, 124387, 322511, 283544, 197342, 258089, 262462, 46203, 134017, 46234,
    145226, 301809, 259823, 362806, 124475, 245285, 262468, 343034, 233858, 206249, 124501, 72538,
    201851, 271864, 338256, 358561, 343299, 336443, 323796, 319596, 362818, 204816, 336706,
    179373, 187506, 346310, 136413, 152842, 294337, 60529, 179407, 338313, 362836, 214399, 302955,
    153696, 79594, 245555, 60807, 347405, 297062, 7982, 269159, 179592, 338908, 348818, 274049,
    331682, 352392, 282091, 314207, 18983, 8138, 8159, 19167, 224156, 96608, 357214, 347015,
    158457, 361167, 241467, 46606, 199175, 279355, 168693, 289977, 277316, 282211, 277358, 54290,
    8435, 350833, 179766, 358594, 125366, 46771, 315838, 344899, 146316, 172303, 133061, 357588,
    205064, 283940, 317849, 224690, 73242, 239573, 194277, 320365, 325607, 300020, 360824, 91328,
    8762, 280999, 221120, 298959, 97104, 354033, 54741, 350859, 205221, 126013, 8905, 213202,
    314268, 180107, 338957, 180125, 73698, 357619, 81969, 362858, 331134]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [221775, 102198, 27433, 22280, 87, 22365, 9138, 27493, 37553, 91352, 163209, 50717, 129944,
    83105, 54561, 75846, 158892, 63169, 214864, 163390, 209087, 119821, 231399, 222131, 242831,
    22784, 30994, 33557, 33619, 82206, 173104, 48235, 9256, 98444, 34231, 242964, 75747, 31076,
    210835, 55266, 9392, 152851, 89227, 114068, 83163, 9719, 34826, 38535, 27636, 176318, 56209,
    55819, 114167, 173080, 256870, 161547, 51649, 89392, 183522, 41279, 86848, 32201, 173149,
    185130, 86021, 75926, 28113, 30131, 51312, 55991, 131775, 88925, 224192, 296425, 154048,
    136182, 54596, 185205, 30145, 63922, 82345, 91905, 247052, 219568, 240241, 258178, 200888,
    265803, 55798, 109646, 104476, 23272, 226033, 185430, 170401, 84111, 40414, 243086, 56198,
    56129, 55905, 203221, 1421, 222233, 175458, 874, 221544, 28853, 81141, 41441, 121298, 36188,
    176484, 170454, 252304, 247514, 84235, 52106, 112236, 22885, 135062, 120563, 159011, 10016,
    1050, 91898, 91042, 76228, 136899, 10218, 155474, 309626, 219956, 226245, 51404, 112129,
    232679, 235970, 165269, 1839, 12186, 143174, 258711, 101534, 163322, 120683, 39215, 11654,
    249330, 314510, 3461, 3503, 41680, 12551, 237298, 58740, 201654, 258750, 105192, 36243,
    102740, 14380, 4462, 232845, 51975, 87531, 271322, 215827, 36404, 3965, 87340, 24660, 322999,
    131455, 88572, 297650, 279852, 223750, 54628, 127685, 22832, 113807, 41191, 23881, 87133,
    238015, 159045, 85447, 89716, 28821, 42017, 119112, 332943, 42074, 80867, 215625, 236844,
    39153, 195288, 240317, 266343, 120655, 162534, 39216, 30385, 39253, 134229, 159105, 54098,
    200333, 284219, 15247, 247212, 176522, 143317, 159124, 271171, 128270, 105253, 93064, 222417,
    122181, 345599, 286909, 143222, 14496, 122261, 118271, 115248, 128420, 53157, 154324, 3866,
    25676, 200377, 112819, 276414, 223732, 134304, 192000, 224213, 38069, 343902, 105599, 148190,
    253346, 237989, 32055, 67147, 51586, 36429, 175441, 122653, 15496, 138786, 253136, 222071,
    225798, 106913, 227084, 183918, 223791, 211104, 261954, 15693, 253559, 348215, 183966, 259230,
    357054, 49777, 227361, 113169, 16277, 280043, 110585, 327648, 148971, 291265, 327669, 359657,
    233388, 237653, 116852, 193158, 315387, 341194, 345668, 285742, 341533, 251313, 44913, 259412,
    44974, 266236, 359352, 157548, 135490, 162977, 348131, 45481, 322382, 301070, 211272, 161499,
    280570, 200542, 268883, 317759, 72808, 283703, 179409, 315772, 345698, 269182, 61167, 298604,
    19038, 336313, 346609, 241646, 218059, 279503, 361679, 96827, 221054, 334112, 162268, 301247,
    280900, 245755, 258333, 294450, 264566, 344927, 325062, 361747]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22331, 126985, 39, 22397, 75459, 75519, 22436, 90926, 75487, 9186, 170261, 22707, 235656,
    232007, 201530, 55041, 37655, 158897, 117998, 134856, 136889, 83230, 63963, 22507, 214927,
    80450, 129909, 252583, 234892, 119968, 40955, 234846, 51070, 252640, 23298, 290785, 161639,
    1015, 23843, 63831, 188692, 294846, 242258, 162400, 220047, 51842, 185645, 247522, 35399,
    91384, 85426, 48354, 1355, 164693, 91775, 76340, 164717, 54063, 34301, 111130, 30060, 302186,
    209189, 102690, 238074, 289243, 102455, 25561, 92964, 192159, 165583, 207292, 145714, 42777,
    106549, 320673, 107415, 5650, 227484, 79230, 280300, 305392, 193595, 155431, 29522, 317679,
    7183, 86565, 26437, 334944, 350554, 280819, 264407, 290028, 125381, 84969, 262568]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [22331, 50680, 27536, 75459, 246894, 75519, 22436, 90926, 30044, 170261, 235656, 313807, 50790,
    158897, 134856, 232496, 80364, 31035, 86938, 206070, 10365, 22507, 63302, 234846, 112086,
    1626, 63831, 76830, 137255, 75784, 9511, 9525, 1003, 1015, 11043, 76340, 54063, 30060, 263227,
    23298, 119757, 220047, 290785, 161639, 201623, 51842, 185645, 57241, 35399, 25726, 121814,
    136223, 164707, 63996, 175568, 243221, 207101, 76697, 101494, 78159, 289243, 102455, 25553,
    138848, 247522, 192159, 186241, 303756, 138216, 42548, 243904, 111687, 266847, 207292, 4105,
    156576, 294872, 198332, 33789, 336368, 340782, 321968, 167306, 5650, 195656, 227484, 209547,
    241102, 79230, 284227, 186859, 128703, 361733, 280300, 341565, 193595, 29522, 145088, 7183,
    190937, 350554, 264407, 96779, 163955, 290028, 150753, 125381, 150824, 326167, 125503]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [27536, 75487, 75519, 30044, 235656, 119832, 55041, 40955, 315, 232007, 201530, 37655, 85875,
    80450, 117998, 22507, 100954, 252581, 229982, 83230, 214927, 236754, 63963, 38934, 206070,
    85426, 119968, 30161, 10365, 91384, 127235, 80364, 1015, 234846, 48450, 23915, 76830, 234892,
    103833, 161639, 119710, 1003, 136223, 23843, 51070, 164717, 63996, 35898, 119757, 349945,
    248929, 162400, 219805, 51842, 185645, 247522, 35399, 75863, 22959, 48354, 88875, 57645,
    91775, 249231, 236608, 63846, 853, 10737, 64766, 1721, 161272, 271284, 33911, 76697, 220047,
    147270, 176402, 131946, 260763, 318889, 102455, 25561, 92964, 92297, 112603, 93091, 165583,
    243904, 209364, 86442, 145714, 42777, 33789, 170831, 66383, 357738, 335558, 5650, 227484,
    79230, 95096, 237137, 361733, 341565, 193595, 155431, 303457, 60323, 150376, 264407, 150753,
    125381, 168854, 150824, 205084, 125503, 262568]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [50680, 27536, 75459, 75519, 30044, 91467, 83095, 129886, 170261, 55041, 315, 50790, 313807,
    27932, 158897, 31035, 151913, 83183, 80364, 134856, 315101, 699, 206070, 201530, 63302,
    229982, 83230, 309388, 51070, 30161, 112086, 63831, 76830, 137255, 86938, 10365, 67601, 37655,
    9511, 9525, 75863, 1015, 48354, 11053, 136223, 48450, 86873, 54063, 41326, 30060, 263227,
    119757, 248929, 162408, 57243, 221841, 121814, 85426, 98519, 215171, 23373, 63996, 63846,
    76393, 1721, 349945, 76697, 101494, 162670, 147270, 131946, 78159, 191678, 289243, 185645,
    102455, 130078, 92297, 114539, 303756, 131427, 54157, 145714, 198332, 33789, 336368, 340782,
    321968, 238531, 335558, 167306, 284227, 186859, 95096, 128703, 237137, 361733, 280300, 341565,
    145088, 303457, 204684, 60323, 150376, 350554, 150753, 326167, 125503]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [221775, 22280, 75459, 246894, 34162, 87, 50680, 9138, 22365, 27493, 75519, 27536, 91352,
    163209, 50717, 54561, 83105, 222131, 119821, 231399, 30044, 75846, 83095, 50790, 30994,
    170261, 27932, 315, 63302, 40902, 33619, 63169, 9256, 38347, 9525, 31035, 161547, 9844,
    158897, 173104, 242841, 274753, 82206, 9719, 313807, 242964, 75926, 134856, 55266, 120029,
    63191, 114068, 38535, 282395, 224020, 164359, 164383, 152851, 56209, 86938, 151913, 27636,
    80364, 261764, 55153, 104392, 55991, 247052, 104321, 224206, 206070, 35640, 761, 83183, 11053,
    252665, 131775, 31442, 137255, 309388, 136182, 265803, 28058, 55868, 112086, 32201, 296425,
    54596, 31324, 63413, 56129, 136223, 51312, 183522, 82345, 104476, 1521, 86848, 55578, 699,
    83163, 31076, 9511, 185205, 30131, 88925, 63846, 76830, 23272, 219656, 262534, 263227, 154048,
    23179, 31365, 84111, 287300, 36178, 75784, 1015, 28113, 112236, 22885, 222233, 109646, 41326,
    170364, 175568, 51404, 65637, 67601, 215665, 162534, 102251, 84235, 25726, 37655, 56198,
    23373, 1050, 91042, 86873, 76228, 63922, 175458, 54063, 30060, 10877, 219568, 37962, 226033,
    185183, 23298, 309626, 51719, 160948, 35898, 82552, 119757, 112129, 105010, 28853, 81141,
    232677, 12086, 80867, 101494, 236844, 90023, 171162, 120655, 258711, 101534, 144249, 290445,
    11654, 121351, 51230, 183572, 54098, 57241, 122163, 66734, 192159, 57304, 106168, 131437,
    25676, 3967, 4105, 224377, 67044, 222321, 121814, 297650, 279852, 52106, 88772, 159315, 89705,
    238015, 159045, 155721, 146899, 1839, 76697, 39153, 39176, 195288, 240317, 128022, 236278,
    78159, 39216, 3461, 39253, 3503, 134229, 41680, 65950, 159105, 159411, 260763, 200333, 12551,
    318889, 237298, 289243, 185645, 189007, 247212, 57258, 25553, 185963, 105253, 222417, 122181,
    163592, 258783, 84179, 186241, 114539, 51975, 176926, 138216, 271322, 58904, 215827, 165627,
    53157, 154324, 267643, 36404, 243904, 195478, 111687, 68660, 3988, 279787, 112819, 266847,
    223728, 224213, 145574, 156576, 67035, 253356, 294876, 32055, 166465, 171558, 348528, 90330,
    68283, 113892, 67260, 12825, 123274, 106913, 336368, 227084, 340782, 223787, 261954, 321968,
    348217, 183966, 116332, 357054, 178160, 110571, 167266, 167306, 237653, 331431, 355699,
    193158, 300886, 341194, 232205, 284227, 186859, 128703, 285742, 71045, 17414, 59437, 251313,
    361733, 350154, 359352, 157548, 341565, 143656, 282597, 26405, 17809, 145088, 259567, 211272,
    71969, 193767, 239112, 272703, 329179, 349085, 140743, 72808, 269182, 61167, 298604, 150579,
    158403, 336313, 350554, 241646, 314210, 163265, 96779, 61458, 218059, 279503, 361679, 96827,
    221054, 73098, 280900, 150784, 245753, 326167, 258333, 294450, 125503, 351544, 361747]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22331, 102198, 27433, 37553, 22436, 209087, 210835, 232496, 261612, 22784, 9392, 127235, 48235,
    114167, 75757, 242817, 1626, 240241, 89392, 10016, 76340, 136899, 63831, 213687, 258178,
    290785, 201623, 93214, 200888, 243086, 84050, 234846, 91905, 173149, 243221, 221544, 154246,
    326506, 215625, 266343, 282994, 120683, 252304, 11738, 258750, 99751, 138848, 247514, 93064,
    132390, 14380, 132058, 88754, 221841, 87340, 14830, 4122, 122653, 253136, 116555, 148971,
    195656, 209547, 116852, 315387, 345668, 361651, 40595, 311441, 29522, 322382, 190937, 317759]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [88374, 22331, 40280, 22436, 37296, 210835, 250771, 22466, 127235, 91467, 88428, 261612, 626,
    86643, 1626, 63831, 164496, 213687, 185130, 75757, 131673, 38728, 1604, 88937, 86382, 52119,
    123108, 189180, 253136, 232496, 84050, 234846, 260735, 82373, 161561, 243223, 221544, 101466,
    154246, 184674, 152749, 171112, 272906, 120683, 120992, 11738, 215704, 201623, 105136, 138848,
    247514, 235102, 93214, 132058, 221841, 4039, 14830, 4122, 153285, 87596, 12808, 105676,
    252371, 24910, 154505, 116553, 315387, 328101, 322382, 204684, 72000, 273715, 285927, 309155,
    183442, 190937, 351940, 96226, 125266]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [102198, 37553, 37296, 209087, 129886, 55041, 91467, 9392, 242817, 210835, 258515, 185130,
    114167, 170225, 75747, 51283, 131673, 215171, 30161, 240241, 31750, 200888, 243086, 98519,
    10016, 55798, 38728, 173080, 201623, 130078, 13324, 221841, 33557, 85426, 91905, 161561,
    215206, 101486, 248929, 171112, 162408, 162670, 147270, 11738, 144962, 99751, 247514, 92297,
    105192, 58140, 31938, 185659, 14380, 235102, 87340, 4122, 153285, 198332, 237989, 87596,
    12808, 253136, 154505, 355634, 358121, 265532, 116555, 148971, 116852, 315387, 162977, 322382,
    204684, 26470, 72000, 317759, 96693, 314733]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [88374, 40280, 85307, 37300, 91467, 38307, 183234, 85316, 22466, 164384, 28026, 185130, 80326,
    86643, 230670, 200888, 131673, 215171, 164496, 213687, 170225, 33557, 63367, 51283, 98519,
    260735, 51070, 55798, 1604, 23417, 34935, 101466, 184674, 221841, 52119, 78652, 63962, 38728,
    82373, 161561, 215206, 146874, 154246, 173372, 237295, 101486, 171112, 162408, 24388, 162670,
    221566, 38631, 120992, 147140, 215704, 162754, 144962, 211071, 92904, 15265, 138848, 200932,
    235102, 138586, 132058, 4122, 118363, 153285, 198332, 87596, 12808, 317310, 154505, 358121,
    107375, 116553, 148971, 144045, 220808, 72000, 285927, 145672, 190937, 351940, 317759, 302021]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33c0 : List Nat :=
  [9138, 27493, 91352, 27536, 103805, 30044, 158892, 91467, 91384, 209087, 131570, 54927, 27932,
    129886, 119832, 231399, 63169, 242809, 91426, 55041, 315, 100658, 83105, 201530, 9256, 161547,
    86278, 33557, 242896, 214429, 98394, 252539, 86790, 27805, 99579, 82206, 173104, 339, 98444,
    130016, 164359, 164384, 83230, 55128, 200888, 158947, 40317, 55266, 31076, 119710, 137255,
    173080, 85426, 114068, 197263, 80364, 152851, 31324, 83183, 37203, 55684, 38934, 308614,
    173149, 63413, 229982, 170505, 219656, 224192, 34826, 100906, 120362, 206070, 185130, 27636,
    100954, 32201, 263227, 258515, 155182, 10737, 10365, 37655, 75863, 99947, 136223, 48450,
    30161, 82345, 10977, 85888, 31106, 136204, 1015, 48354, 23373, 98540, 31442, 76830, 23274,
    54028, 240241, 64132, 80565, 318456, 185205, 63846, 219582, 23136, 1521, 183021, 184862,
    40446, 159315, 51649, 265803, 129453, 252665, 215171, 113807, 183522, 41191, 41326, 88915,
    163077, 196357, 64323, 155825, 309553, 84111, 120924, 211351, 171162, 3420, 176484, 144346,
    336463, 89119, 54628, 55905, 10113, 55978, 159011, 91775, 10016, 91896, 55798, 136899, 10877,
    55327, 161272, 226245, 119757, 28853, 67601, 235970, 1839, 195288, 240317, 128038, 162408,
    25204, 147270, 131946, 3503, 57809, 11738, 219805, 134630, 3661, 165583, 57645, 51070, 91042,
    76228, 64027, 104553, 89705, 155474, 176359, 35870, 119112, 171057, 155721, 248929, 39186,
    41441, 243300, 185257, 241249, 303399, 66535, 80898, 232978, 248781, 121298, 162534, 176402,
    164986, 260763, 130078, 114447, 247514, 92297, 25617, 13324, 85632, 101301, 115248, 3817,
    266955, 202681, 53157, 3866, 88754, 221841, 173866, 155356, 235831, 209364, 322997, 83956,
    106447, 121814, 176642, 223750, 32055, 88772, 166465, 170831, 102544, 98519, 34848, 104456,
    109646, 104476, 236608, 309626, 185430, 238015, 159058, 297412, 1721, 349945, 76697, 39153,
    2345, 258096, 90023, 162670, 249330, 2641, 51804, 318889, 66643, 306190, 14263, 112603,
    147546, 128270, 35005, 105253, 93064, 29129, 66734, 185659, 122192, 192287, 87476, 232845,
    281793, 14534, 4545, 57405, 67777, 58904, 306010, 3829, 128420, 25678, 211876, 114667, 171406,
    210886, 112823, 12704, 88572, 38069, 4105, 42777, 48846, 237989, 33789, 36421, 123095, 348542,
    14880, 90330, 113892, 30500, 89040, 270351, 317310, 123200, 284883, 122710, 156477, 15496,
    66356, 112488, 114905, 177655, 249150, 123274, 68829, 115533, 92484, 281496, 84007, 25945,
    24973, 105827, 181883, 350761, 25004, 129706, 165954, 127957, 284828, 176734, 163661, 77894,
    247673, 106886, 34592, 241686, 237750, 159765, 183918, 69144, 177672, 223787, 261954, 233059,
    356589, 253559, 303953, 238531, 244156, 189306, 82770, 297842, 183966, 110527, 265532, 192789,
    335558, 148971, 359657, 319404, 119420, 350379, 192963, 360272, 295330, 174251, 341092,
    227785, 354132, 193158, 342848, 263964, 315387, 70488, 149328, 227862, 178603, 149432, 328431,
    270457, 189344, 186762, 360744, 59204, 95041, 251313, 237137, 204454, 285783, 358466, 273501,
    193357, 84730, 45132, 261675, 261061, 230191, 341565, 162977, 6900, 167868, 145635, 301070,
    303457, 7192, 259662, 204684, 217481, 182440, 271804, 281980, 157891, 168175, 349085, 152795,
    146254, 341322, 72387, 268632, 103244, 346599, 302130, 329289, 302156, 212829, 298582, 294332,
    249914, 317759, 72808, 286088, 296877, 231571, 302995, 264478, 316564, 150753, 283899, 294450,
    319071, 320494, 125503, 325062, 213097, 282301, 191044, 317910, 141762, 290129, 296073]
private theorem eq33c0 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, -4) (1, 1, 0)
  c33c0 = m33c0 := by decide +kernel
private noncomputable def c33c450 : List Nat :=
  [194459, 29627, 187834, 321203, 151064, 347350, 306918, 61905, 234357]
private theorem eq33c450 : m33c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, -4) (1, 1,
  0) c33c450 = m33 := by decide +kernel
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, -4) (1, 1, 0)
  (c33c0 ++ c33c450) = m33 := (fastChain eq33c0 eq33c450)
private noncomputable def c34 : List Nat :=
  [37180, 27433, 22280, 164233, 50717, 129944, 75497, 33619, 22507, 163209, 219468, 37553, 119898,
    202232, 214979, 88852, 82112, 235656, 48235, 40955, 103379, 33594, 49544, 55819, 23915, 75846,
    22784, 85875, 252581, 154048, 38535, 119968, 113786, 260728, 114167, 240176, 279743, 80497,
    215411, 127234, 63302, 206060, 55336, 76547, 89392, 30131, 1421, 50272, 175458, 241171, 76627,
    10049, 89409, 89716, 82552, 243481, 230671, 40414, 56198, 56129, 56209, 51312, 222233, 63922,
    55991, 247052, 226033, 853, 28461, 219956, 221544, 332943, 171211, 3461, 41680, 76740, 36243,
    122261, 177352, 48750, 51544, 12703, 276414, 166405, 129546, 145714, 105599, 198332, 122653,
    105730, 67425, 243842, 324887, 106913, 300359, 328683, 211104, 348215, 195581, 327648, 312184,
    150376, 268883, 331659, 61167, 277235, 221054, 125381, 168854, 283912, 245755, 73277, 169387,
    205257]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22280, 50204, 87, 75519, 50717, 50680, 54561, 37553, 83095, 170261, 129944, 119821, 258487,
    33619, 38279, 163209, 75846, 63302, 242841, 50790, 242964, 274753, 88852, 9392, 210835,
    127121, 164383, 11053, 699, 120029, 55819, 309388, 154048, 83163, 85852, 131673, 55991,
    136182, 38535, 75926, 55153, 40412, 51283, 56129, 56209, 114167, 30060, 226033, 83380, 86957,
    101534, 28113, 30131, 86873, 63922, 175458, 23462, 55868, 315101, 296425, 99678, 64270,
    265335, 89716, 82552, 42017, 112129, 105010, 232677, 66502, 236844, 171112, 258711, 54098,
    12551, 51975, 3965, 52106, 75660, 34781, 243086, 112236, 56198, 51312, 222233, 247052, 112086,
    262534, 28461, 738, 175568, 215206, 159045, 219958, 65677, 87138, 314641, 80867, 31858, 67627,
    3461, 39253, 25267, 41680, 90096, 144962, 176827, 185645, 258750, 57243, 247212, 205696,
    57304, 122261, 87531, 131437, 54157, 84235, 210647, 165627, 226462, 154324, 249515, 261298,
    87341, 279787, 276414, 24660, 145574, 224377, 145714, 105599, 253356, 198332, 279852, 152229,
    171558, 285241, 15124, 43762, 185417, 106840, 59117, 59140, 129727, 336368, 328683, 242405,
    348217, 178160, 49777, 16277, 116555, 233388, 331431, 320788, 116852, 312184, 341194, 232205,
    244750, 71033, 361733, 123553, 359352, 345687, 157548, 282597, 172030, 211272, 26470, 345187,
    140743, 7328, 36800, 18425, 104058, 150376, 268883, 331659, 279503, 298814, 221054, 283912,
    245753, 351544, 8728]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [37180, 164233, 75497, 37553, 164333, 258487, 219468, 119898, 37846, 202232, 214895, 100723,
    114051, 34781, 48235, 161044, 127121, 103379, 23003, 33594, 80497, 143023, 22784, 85875, 9492,
    55819, 86021, 9525, 55255, 49544, 30178, 240176, 76062, 86957, 127234, 119968, 113786, 9425,
    260728, 30060, 309305, 172722, 230671, 1435, 86873, 175458, 114167, 241171, 76627, 10049, 853,
    315101, 232550, 89716, 112325, 36136, 165251, 215411, 243481, 48750, 201717, 382, 76007,
    127983, 10173, 23674, 23843, 51312, 120620, 38728, 1480, 56023, 64499, 23605, 89409, 105095,
    155608, 53049, 65677, 332943, 146899, 314641, 25267, 2729, 251069, 102988, 127871, 247551,
    36241, 112618, 57304, 243605, 258790, 177352, 225031, 200293, 309524, 129528, 12703, 145714,
    78579, 122531, 41966, 177158, 105730, 67425, 15124, 202745, 24224, 101912, 297820, 238525,
    202284, 327648, 139729, 16588, 167372, 320788, 340581, 60894, 179521, 298814, 221054, 125468,
    224713, 26852, 141712, 260208, 246076, 97426]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [257012, 75519, 50717, 50680, 22466, 37553, 258487, 129942, 75497, 164333, 83095, 170261, 33594,
    214895, 38279, 52742, 163209, 219460, 202232, 23003, 103379, 31253, 10111, 127121, 103436,
    27615, 63302, 164383, 76547, 34781, 261764, 85852, 699, 161044, 242964, 49544, 55772, 104323,
    75982, 103412, 134652, 9525, 9492, 11053, 131673, 215093, 226033, 309388, 240176, 296425,
    86957, 265335, 147103, 127234, 55336, 368, 30060, 76627, 137299, 164483, 134089, 23417,
    101486, 80703, 271143, 80326, 52534, 9425, 230671, 184591, 221779, 222233, 1435, 86873, 23859,
    247060, 241171, 55868, 188692, 10057, 99678, 215206, 232550, 105095, 155820, 82552, 42017,
    65677, 66502, 236844, 171112, 163110, 166109, 258711, 41680, 48750, 87576, 224489, 28026,
    172722, 40412, 112236, 56198, 127983, 56129, 83740, 23843, 10844, 23462, 64499, 247052,
    112086, 146899, 207168, 159210, 137424, 128055, 65403, 3461, 243481, 2729, 57243, 247551,
    58130, 57304, 286909, 235102, 154193, 87530, 258790, 177352, 83905, 54157, 165627, 68609,
    320564, 261298, 87341, 3006, 201697, 78427, 24660, 265788, 195393, 285241, 43696, 67425,
    15124, 43760, 93433, 134321, 336368, 154505, 354864, 113131, 358121, 348217, 224505, 69910,
    216582, 116555, 16588, 167372, 178349, 320788, 232205, 340183, 312236, 361733, 362879, 239047,
    157548, 157570, 358738, 317068, 341944, 140743, 292046, 355370, 60894, 285086, 317814, 245753,
    224713, 26852, 97134, 298992, 297477]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38c0 : List Nat :=
  [37300, 50680, 9138, 75519, 91352, 27536, 85307, 22466, 163209, 50717, 91467, 258487, 54927,
    231399, 129886, 27932, 119821, 83095, 242809, 38279, 85316, 170261, 33619, 9256, 315, 161547,
    63302, 33557, 127121, 27615, 109576, 22659, 35517, 38307, 9525, 28026, 50790, 339, 9492,
    34781, 242964, 274753, 75926, 82206, 158957, 88852, 252539, 164383, 85852, 31253, 55991,
    100658, 164384, 586, 200888, 91426, 114068, 37203, 261764, 56209, 173080, 164359, 206070, 761,
    111537, 80364, 137255, 28075, 309388, 183172, 224206, 296425, 34826, 55578, 173149, 136182,
    185130, 151913, 83183, 11053, 222233, 247060, 88925, 85888, 104321, 699, 23417, 134652, 35640,
    80326, 75720, 172722, 318456, 131673, 183522, 10985, 75982, 85426, 9478, 63413, 63367, 75656,
    252665, 136209, 101115, 64027, 247052, 109739, 63846, 23144, 83380, 10949, 37655, 55336, 1015,
    48450, 38728, 41326, 55772, 55868, 31442, 76830, 909, 240241, 99670, 51053, 28188, 65637,
    211351, 51283, 185205, 56129, 51070, 55798, 63962, 23881, 23272, 226033, 76393, 33679, 191285,
    175568, 215206, 265335, 155820, 1839, 284173, 258417, 24388, 76547, 104392, 129453, 112236,
    130297, 215171, 86873, 82345, 30060, 10057, 117838, 247262, 226245, 119757, 242230, 265358,
    215274, 84111, 67601, 90023, 236278, 162534, 78159, 39253, 3503, 183572, 134630, 247551,
    43452, 253417, 87576, 43762, 56198, 98519, 83740, 37897, 23373, 113807, 91898, 91042, 23462,
    104553, 112086, 89705, 82552, 42017, 100978, 112129, 105010, 232677, 66502, 101486, 171112,
    195290, 162408, 258711, 80898, 232978, 248777, 147270, 144249, 67627, 121351, 166200, 144962,
    289243, 185615, 57243, 114456, 92295, 122141, 122163, 114539, 155335, 110092, 37725, 58404,
    102251, 106168, 131437, 83905, 221841, 267643, 166855, 68609, 155356, 235827, 13598, 279787,
    67044, 118363, 121814, 52119, 90330, 114905, 285241, 166610, 85512, 105827, 106840, 40412,
    64276, 159045, 76865, 65677, 171057, 146899, 173713, 236844, 252971, 31858, 128022, 162670,
    36178, 236583, 39216, 164986, 196809, 65950, 159411, 260763, 241622, 90096, 77496, 90139,
    92904, 15265, 247212, 111188, 222384, 127871, 58086, 147546, 58140, 13324, 226874, 29129,
    66734, 122181, 200932, 163592, 185659, 112647, 84179, 192287, 32320, 15313, 92375, 235102,
    14534, 145962, 177318, 42506, 110142, 101301, 271322, 258790, 54157, 165627, 226462, 177538,
    260909, 320564, 249515, 195478, 87298, 261298, 87341, 211884, 68660, 210886, 3006, 112823,
    78427, 24660, 4074, 4105, 67033, 224377, 138711, 153285, 253356, 294876, 198332, 279852,
    87596, 36429, 92420, 14880, 36454, 220346, 177655, 225185, 77795, 102544, 350761, 93433,
    67519, 176734, 4334, 163661, 247677, 276471, 241686, 336368, 227084, 154505, 177672, 223787,
    321968, 177843, 314816, 186424, 354864, 238531, 345772, 257689, 113131, 358612, 82770, 190467,
    358121, 348217, 178160, 294915, 216582, 266169, 116555, 148971, 198629, 350379, 334458,
    214149, 174251, 320788, 241028, 149328, 251262, 357020, 232205, 59328, 160184, 341208, 123430,
    71033, 17412, 59439, 251313, 361733, 268132, 350154, 257768, 123534, 123553, 274638, 128804,
    135468, 359354, 345685, 157548, 341565, 276862, 233721, 228272, 317068, 341944, 329057,
    144045, 220808, 172016, 259567, 217481, 182440, 72000, 280612, 168161, 349085, 146254, 341326,
    140743, 306689, 347478, 292046, 329289, 302156, 190857, 104058, 145664, 140994, 72808, 349617,
    141081, 271960, 360431, 336313, 61242, 199122, 234210, 314210, 158488, 264416]
private theorem eq38c0 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -3, -4) (1, 1, 0)
  c38c0 = m38c0 := by decide +kernel
private noncomputable def c38c450 : List Nat :=
  [204982, 279503, 316743, 19268, 146292, 306837, 150784, 245753, 326167, 294450, 319071, 125503,
    292378, 353401, 282301, 26852, 97134, 50070, 317910, 27014]
private theorem eq38c450 : m38c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -3, -4) (1, 1,
  0) c38c450 = m38 := by decide +kernel
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -3, -4) (1, 1, 0)
  (c38c0 ++ c38c450) = m38 := (fastChain eq38c0 eq38c450)
private noncomputable def c39 : List Nat :=
  [22280, 87, 50204, 22365, 27493, 34162, 83105, 119832, 63169, 131064, 75846, 131570, 55041,
    158897, 134856, 242841, 282395, 173104, 31035, 10111, 38535, 75863, 28058, 41191, 86938,
    258515, 9511, 55266, 55153, 120029, 265803, 51312, 219656, 31324, 31076, 152851, 32201, 738,
    308614, 64270, 160948, 3661, 52106, 201530, 38347, 27805, 159315, 136204, 55905, 104963,
    10016, 76228, 63922, 175458, 1521, 28461, 31365, 54596, 89716, 51404, 171162, 120655, 130078,
    57304, 3817, 84235, 223750, 88772, 83163, 28113, 109646, 30161, 170364, 104476, 262534,
    176359, 185183, 309626, 55327, 238015, 1721, 349945, 155721, 12086, 80867, 39153, 25204,
    185645, 205696, 247514, 105253, 105289, 51975, 312672, 306010, 53157, 3866, 25676, 171380,
    3990, 266847, 131441, 88572, 222321, 42764, 237989, 171558, 123095, 113892, 123274, 181883,
    121892, 127957, 77894, 324887, 340782, 328683, 261954, 189306, 183966, 16277, 359657, 360272,
    342848, 312184, 341194, 186762, 95041, 284227, 244750, 291684, 162977, 225320, 282597, 322382,
    211272, 193767, 7328, 18425, 317759, 158403, 258333, 351544]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22259, 40280, 88374, 22280, 50204, 22365, 87, 34162, 37846, 27493, 158897, 242841, 282395,
    38543, 219498, 86938, 224020, 313807, 103436, 9511, 152851, 55153, 231380, 38347, 265803,
    28058, 51312, 86643, 41033, 104963, 1604, 88937, 82373, 738, 54596, 34935, 160948, 261396,
    163325, 185645, 52106, 34014, 78652, 28113, 82328, 127983, 76228, 219656, 28461, 146874,
    104798, 184674, 12086, 240317, 56325, 120655, 215665, 173403, 221566, 147148, 215704, 105253,
    3817, 252941, 177609, 173880, 266847, 222321, 171558, 12808, 339822, 50000, 220328, 43696,
    133814, 3167, 121893, 127957, 324887, 333564, 340782, 328683, 261954, 167083, 355679, 183966,
    16277, 107375, 116732, 238763, 211272, 193767, 316920, 283569, 298604, 158403, 336392, 150716,
    323888, 258333, 298938]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [257012, 129942, 214700, 27493, 63169, 119832, 37846, 55128, 202232, 214429, 98429, 22820,
    131570, 91384, 22691, 63528, 10111, 103436, 130016, 23003, 31076, 49596, 75863, 41191, 161044,
    229982, 27805, 231380, 38204, 86957, 309553, 147103, 163325, 201530, 83163, 119710, 54628,
    23859, 136899, 170505, 219656, 64381, 738, 308614, 252630, 232592, 144346, 249172, 52534,
    86278, 55905, 10844, 63791, 76228, 55684, 28461, 165985, 171162, 131940, 2729, 130078, 247514,
    3661, 3817, 201697, 176642, 123274, 127983, 1435, 1480, 64499, 104476, 176359, 309626, 232550,
    35870, 161272, 1740, 64886, 271108, 39153, 207168, 128055, 171173, 3420, 247183, 78245, 58707,
    114447, 247525, 128323, 93129, 4545, 243605, 258662, 87530, 306010, 215871, 173866, 84282,
    314576, 88572, 38069, 88772, 30500, 50000, 106675, 43696, 67427, 181883, 121892, 34592,
    340782, 261954, 244156, 259160, 355679, 183966, 359657, 319404, 360272, 247691, 116732,
    227785, 238763, 95041, 291684, 262006, 71551, 358738, 225320, 17920, 326121, 331579, 268492,
    344154, 245438, 268883, 298604, 158403, 150716, 294417, 323888, 224713, 298992, 296073,
    194459]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [31, 22259, 40280, 257012, 22365, 119832, 214700, 37846, 129942, 40825, 9168, 294837, 28099,
    38535, 22820, 22691, 282395, 63532, 219498, 9511, 161044, 38347, 86938, 231380, 201530,
    104151, 120093, 54628, 136899, 947, 258535, 232592, 49596, 76780, 28058, 30161, 82373, 738,
    86719, 34935, 165985, 147103, 163325, 173403, 215704, 266126, 78652, 290923, 127983, 104963,
    10844, 10046, 164650, 104798, 160948, 261396, 12086, 240313, 163108, 154261, 56905, 11765,
    41863, 201697, 173880, 88572, 34014, 50000, 220328, 43696, 49750, 324887, 259160, 355679,
    107305, 107375, 359657, 116732, 238763, 17920, 261106, 344154, 153934, 158403, 150716, 96853,
    323888, 152577, 266367, 360503, 316652]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9069]
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9065]
private theorem eq44 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -1, -2) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,7,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,5,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,7,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,5,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,3,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,3,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,1,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,3,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,1,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,1,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,7,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,5,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,7,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,5,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,3,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,3,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,1,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,3,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,1,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,1,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,1,-2) (1,1,0) R06.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,-1,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,-3,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,-1,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,-3,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-1,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,-5,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,-7,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,-5,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,-7,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-3,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-1,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-3,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-1,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-3,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-1,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-5,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-7,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-5,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-7,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-3,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-1,-2) (1,1,0) R06.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done43 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,1,-2) (1,1,0) R06.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,-1,-2) (1,1,0) R06.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq44
    sp44
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,0,1) (0,0,-1) (1,1,0) R06.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done44

theorem complete : Certified 19 29 dirs19 dirs29 (3,0,1) (0,0,-1) (1,1,0) R06.union 0 :=
  done0

end Sun273568.Quad.Geo6.R06.NegZ
