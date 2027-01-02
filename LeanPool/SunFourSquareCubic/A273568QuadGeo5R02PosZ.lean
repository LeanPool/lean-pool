/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R02Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R02.PosZ
/-- Packed bitset 0 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask0 : Nat := sunMask% [
  "ff32f3fff263ff66f7ffbbbfff2223ff7667fff267fff333ffffffffabbbfffabbff6667ff7f7fff22f3ff",
  "2223ff322bff2af3ff22f3fff77fff2333ef76f6eff676ef66f6ff7777ef6676ffffffeff6f7fff777ffff",
  "ffefeffeeff676efeeffffffffefeefeffffffef667eeff6f6ef76f6ff7f7fef6776ef36ffaff6a6af3ff6",
  "bf37f7af3627ef7666fff626bfff37ffffffefbffeafff36ef7e6eff777faf3ef7af362feff6ffff76f6ff",
  "beaeff777faff726efbff2afff22ef6ff6ff3fb3af2f22ef7f66afff22bfff33ffffffafafbabfff37ff7f",
  "66ff7f7fffffffff3fb3af2faaafaffaef2f22ff7f7fff3fa2efbafafffaafffaafbffffffafaaaafffeee",
  "afffaag12/afabbaaffabbg12/affafaafababefeeeeefeefefffaaaffffffbfbbbbef3ff2aff22fafa2f2",
  "bff333aff222ff7666ffffffbff333g18/eff666ff777fafa2f2afaaabaf222aaf22f2ef2222ff777fbf3b",
  "33fff6f6eff6f6ef66f6ff7777g12/eff666fff7f7ffffffefeffeeff676fff777fff77fff66f6efeeefef",
  "e66eeff7f6ef6666ff777fffffffefb2f6aff266afa2f6bfbbffafb26eeff666aff27ebff777ffffffaffb",
  "ffaff277efe667fff77fefa2f6g12/bfe6f6ffa266fff77fafa766ffffffaff22faf2af2bff333ffffffef",
  "7f66eff6e6bffbbbffffffafbbbaaff332g12/af22ffffffffaf322abf33fbef2a62ff7f7fafe36fef36f2",
  "ffffffaff2f2bf7333af2222ef7666g24/aff2f2ef7666ffffffaf3af2af2223aff62aaf22ffef2f62ff77",
  "7faf232afffffffff32aff23faff333bff666eff76fefff22afff7g10/abbafff23bff66feff777fff33fb",
  "ffffffffaaaaffffffff2e2eff777fff632aff3af2bff222bf3bf3ff7777bf2222ff776fbff222bff333ff",
  "ffffbfabbaffffffff6666g14/aebbbf232affffffffbbbbffff7fbf2f22ef3ff2afffa2af3ffaff3fb3ef",
  "7fa2ef7fe6afffa3bfffb3ffffffefbfbaaffff2ef7fe6ff7fffbf3ff2afffa3af3feaafbfffef3fafffff",
  "ffef7fe6ef77feeff766ef67f6ff7f77ffffffeff766eff766fff7ffffffffefeffeeff77eef6767ff777f",
  "ef77f6ef6767ef676eff77f7ef6766fff77fef6766g120/ef3affffffffaf2bffbf7fb3af2bf2ef7ee6eff",
  "aa2bffbb3ffffffafabbaeffef6ef6fe6ffffffff2af2affba3af2aaeaf2affff3bb3ffffffaf6ba2ef32f",
  "2aff2f2ffffffbf3733afa226effeeeaffff2bff33fffffffafafbaaff672eff766ff7f7faf22f2afa62fa",
  "ff32aaf3ff2ff3333ff777faf2322eff2ffeff6ffaf23fffff77fffffffef776fbff22fbff33fffffffbfa",
  "bbfeff67fef66ffffffffaf22ffaf222faf222faf22ffef226fff777faf232fff3ff2bfff22bfaffabf7f3",
  "3af6fa2effff6bfff33bfff33ffffffbfffbaafffbaef6f66ff7fffaf2ff2af2f23af2f2eef6ff6ef2f62f",
  "fff7faf2ff2ef32f2aff22faf22f2ffffffafa232ef7666fff222bff3f3ffffffbfebbaaff232ef6f66fff",
  "fffaf32f6af2223af2f2aaff3f2ff3333ffffffaf2322efb2fffff2a2af22f2ffffffaf2aa3ff77f6eff6e",
  "6bff3b3g18/ef66e6ff77ffef62f2bf33b3ffffffaf22f2efaafaff77ffaf23a2ff3ff6ffff26ff2ff2ffb",
  "f33ff2f22ff7fe6g10/bbffffffffeffeffff36ff7f66ff7f7fff2ff2ff2f27ff3f2bff6ffeffff2affff7",
  "fffafaaffbafeaff227afaafebf3337af2626efffeeaff226bfff37ffffffafabffffff36ffffffff77ffe",
  "feffeaf2227ef222fbf22f6ff2226ff77ffff2326ff33f3fff3f3bf3ff7bff333ff777fff7777bff37bbff",
  "bbbg12/bff333ffffffff777ffff3f3ff777fbf333bbf33f3ff77ffff777fffffff"]

/-- Packed bitset 1 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask1 : Nat := sunMask% [
  "ff32f3fff263ff66f7ffbbbfff2223ff7667fff267fff333ffffffffabbbfffabbff6667ff7f7fff22f3ff",
  "2223ff322bff2af3ff22f3ff777fff2333ef76f6eff676ef66f6ff7777ef6676ffffffeff6f7fff777ffff",
  "ffefeffeeff676efeeffffffffefeefeffffffef667eeff6f6ef76f6ff7f7fef6776ef36ffaff6a6af3ff6",
  "bf37f7af3627ef7666fff626bff737ffffffefbffeafff36ef766eff777faf36f7af362fef76ffff76f6ff",
  "beaeff777faff726ef3ff2afff22ef6ff6ff3fb3af2f22ef7f66afff22bfff33ffffffafafbabfff37ff7f",
  "66ff7f7fffffffff3fb3af2faaafaffaef2f22ff7f7fff3fa2efbafafffaafffaafbffffffafaaaafffeee",
  "afffaag12/afabbaaffabbg12/affafaafababefeeeeefeefefffaaaffffffbfbbbbef3ff2aff22faf22f2",
  "bff333aff222ff7666ffffffbff333g18/eff666ff777faf22f2afaaabaf222aaf22f2ef2222ff777fbf3b",
  "33fff6f6eff6f6ef66f6ff7777g12/eff666fff7f7ffffffefeffeeff676ff7777ff777fff66f6efeeefef",
  "666eeff7f6ef6666ff777fffffffefb2f6aff266afa2f6bfbbffafb26eeff666aff27ebff777ffffffaffb",
  "ffaff277efe667fff77fefa2f6g12/bfe6f6ffa266fff77fafa766ffffffaff22faf22f2bff333ffffffef",
  "7f66eff6e6bffbbbffffffafbbbaaff332g12/af22ffffffffaf322abf33fbef2a62ff7f7faf636fef36f2",
  "ffffffaff2f2bf7333af2222ef7666g24/aff2f2ef7666ffffffaf3af2af2223aff62aaf22ffef2f62ff77",
  "7faf232afffffffff32aff23faff333bff666eff76fefff22afff7g10/abbafff23bff66feff777fff33fb",
  "ffffffffaaaaffffffff2e2eff777fff632aff32f2bff222bf33f3ff7777bf2222ff776fbff222bff333ff",
  "ffffbfabbaffffffff6666g14/aebbbf232affffffffbbbbff7f7fbf2f22ef3ff2afffa2af3ffaff3fb3ef",
  "7fa2ef7fe6afffa3bfffb3ffffffefbfbaaffff2ef7fe6ff7fffbf3ff2afffa3af3feaafbfffef3fafffff",
  "ffef7fe6ef77feeff766ef67f6ff7f77ffffffef7766eff766fff7ffffffffefeffeeff77eef6767ff777f",
  "ef77f6ef6767ef676eff77f7ef6766fff77fef6766g120/ef3affffffffaf2bffbf7fb3af2bf2ef7ee6eff",
  "aa2bffbb3ffffffafabbaeffef6ef6fe6ffffffff2af2affba3af2aaeaf2affff3bb3ffffffaf6ba2ef32f",
  "2aff2f2ffffffbf3733af2226effeeeaffff2bff33fffffffafafbaaff672eff766ff7f7faf22f2af262fa",
  "ff32aaf3ff2ff3333ff777faf2322eff2ffeff6ffaf23fffff77fffffffef776fbff22fbff33fffffffbfa",
  "bbfeff67fef66ffffffffaf22ffaf222faf222faf22ffef226fff777faf232fff3ff2bfff22bfaffabf7f3",
  "3af6fa2effff6bfff33bfff33ffffffbfffbaafffbaef6f66ff7fffaf2ff2af2f23af2f2eef6ff6ef2f62f",
  "fff7faf2ff2ef32f2aff22faf22f2ffffffaf2232ef7666fff222bff3f3ffffffbfebbaaff232ef6f66fff",
  "fffaf32f6af2223af2f2aaff3f2ff3333ffffffaf2322ef32fffff2a2af22f2ffffffaf22a3ff77f6eff6e",
  "6bff3b3g18/ef66e6ff77ffef62f2bf33b3ffffffaf22f2efaafaff77ffaf23a2ff3ff6ffff26ff2ff2ff3",
  "f33ff2f22ff7fe6g10/bbffffffffeffeffff36ff7f66ff7f7fff2ff2ff2f27ff3f2bff6ffeffff2aff7f7",
  "fffafaaffbafeaff227afaafebf3337af2626efffeeaff226bfff37ffffffafabffffff36ffffffff77ffe",
  "feffeaf2227ef222fbf22f6ff2226ff77ffff2326ff33f3fff3f3bf3ff7bff333ff777fff7777bff37bbff",
  "bbbg12/bff333ffffffff777ffff3f3ff777fbf333bbf33f3ff77ffff777fffffff"]

/-- Packed bitset 2 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask2 : Nat := sunMask% [
  "fffefffffeeffffeg11/eeffffeefffffeg16/bg23/efffffag13/bg17/bg14/effeg62/effeg32/eg133/",
  "eeffeffeg16/eeffffeg15/bg47/effeg11/eg57/bg25/bg21/bfbfffffffffbfbfffffffffeefffeffeg1",
  "5/efeg44/aefeffaafffffeffffaffffffffeg141/eeeffeafeg21/eg40/befeg20/aeeeffffffffeffeg1",
  "04/eg11/eg20/eg16/eeg47/ag22/eag11/ag17/bffffffffeeeg11/eg15/bg23/bg12/eeg22/bfag14/bf",
  "fbg23/eg44/ag17/bffbffffffffaffag35/eg20/bg23/bffbg20/bg14/eg14/eg71/eg29/eg156/efefff",
  "ffeg39/efafffffffffeg11/bfbg11/ag134/bbg24/eg15/bg23/afffffbfffffffefffafffffeg11/eg12",
  "6/efffffefffffbg10/effffffffefffefeg15/bg23/effffeag13/bg14/ebfeg15/eg23/eeg40/eg16/bf",
  "ffffaeg10/eg20/ag17/eg71/bffffffffaffbg15/bg24/eg46/bffffffeg10/beg10/bg122/"]

/-- Packed bitset 3 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask3 : Nat := sunMask% [
  "g28/eg11/eg159/eg35/eg179/bg263/bfffffbg233/bg155/eg151/eg27/bg37/eg111/ag17/bg11/bg59",
  "/bg23/bg23/bg589/eg305/eg63/bg131/ag43/eg53/eg145/"]

/-- Packed bitset 4 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask4 : Nat := sunMask% [
  "fffffffffefffffeg11/eeg11/eg16/bg23/efffffag31/bg80/effeg32/eg300/bg142/bfffffbbg161/e",
  "fffffbg23/eg40/beg22/bg218/ag63/eeg64/eeg22/bg19/bg23/eg44/ag17/bg11/bffag83/bg20/bg29",
  "6/eg41/afffffffffeg25/ag135/bg24/eg53/eg154/efffffbg25/eg15/bg23/efffffbg29/bg17/eg23/",
  "eeg57/bfffffbg32/bg98/affbg40/eg46/bffffffeg10/bg11/bg122/"]

/-- Packed bitset 5 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask5 : Nat := sunMask% [
  "g28/eg11/eg159/eg35/eg157/eg285/bfffffbg233/bg35/eg119/eg37/eg125/eg53/eg111/ag17/bg11",
  "/bg83/bg23/bg101/eg29/eg457/eg305/eg63/bg11/eg119/ag43/eg53/eg145/"]

/-- Packed bitset 6 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask6 : Nat := sunMask% [
  "g101/bg17/bg17/eg62/effeg32/eg377/effeg62/bfffffag11/eg221/bffeg22/eeffffffffeffeg137/",
  "eg65/ag23/ag92/bg13/eg111/ag17/bffbffffffffaffag80/bffbg20/bg14/eg86/eg236/ag23/bg11/a",
  "g214/eg246/bg17/eg98/bfffffbg122/bffffffffaffbg94/eg11/eg133/"]

/-- Packed bitset 7 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask7 : Nat := sunMask% [
  "fffffffffeeg10/bfffffeg11/bg17/bg11/eeg10/afffffafbfffffbfffffffffafbg11/bg26/eeg11/eg",
  "28/eeg10/eefefffffffffefefffffefffeg10/eg13/bfffffffffbg19/bg39/bg20/effbfbeg261/eag69",
  "/bfffffaafffffefeffeffeg14/bbg125/bfffffeeg16/eg11/ag40/bag16/effffffaefffffffffag13/b",
  "g11/bg35/bg35/bbffffffffbffbg34/bg47/eg12/afffffbffffaaffffffffbffag22/ag10/bbffffeg12",
  "/ag27/eeg10/bg12/eafffffffffbeag10/bg127/bg64/eg12/bg11/affffffffbfag12/eg40/eg27/efeg",
  "15/effffffffeffffffffefeg136/bg35/baag39/afag10/aefffffffffbbbg11/efffbfbg14/bg20/bg39",
  "/bfbg14/bffffffbg17/bfffffeg29/aag16/bbfffffffffeeg10/efffffeefffffeafffefffffeeg11/bg",
  "131/eg17/eg11/efag15/bg23/afffffbfffffffafffffeg15/bfeg39/eeeg39/efeffbffbffffffffbffe",
  "ffbefeg11/eg123/bfffffeag11/bffffeg11/aag46/afffffeag10/aag10/bg122/"]

/-- Packed bitset 8 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask8 : Nat := sunMask% [
  "fffffffffeg17/eg11/bg17/bg23/efffffafffffffbfffffffffbg13/bg80/effeg32/eg23/bg19/bg39/",
  "bg288/eg70/bffffffafffffefeffeg150/eg29/ag40/beg34/bg206/ag10/eag45/bbffffeg12/ag39/bg",
  "12/eeg22/bg205/bg11/bffffffffbfbg292/bfeg41/ag11/efffffffffbg13/eg178/bg21/eg13/afffeg",
  "150/eg31/eg15/bg23/efffffbfffffffeg63/eeeg56/bfffffbg157/bg16/bag46/bffffffag10/bbg10/",
  "bg122/"]

/-- Packed bitset 9 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask9 : Nat := sunMask% [
  "g27/eg11/bg17/bg11/eeg10/eg13/bfffffffffbg13/bg26/eeg52/eeg11/eg22/eg83/bg23/bg335/bg1",
  "2/efeffeg144/bg35/bg41/eg133/bffffffffbg85/eg23/eaffffffffbg42/eg41/eg10/bg12/eg10/bfb",
  "g10/bg205/bg11/affffffffbfbg256/bg37/eg39/eg12/eefffffffffbbg12/efffbfbg77/bg21/bg17/b",
  "g54/bg21/eg13/bfffeg18/bg163/eg53/eg23/eg41/eg62/bg14/eg123/bg23/eg11/bg53/eag10/bbg10",
  "/bg122/"]

/-- Packed bitset 10 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask10 : Nat := sunMask% [
  "g119/bg80/effeg32/eg83/bg23/bg335/bfffffag11/eg221/bg25/efffffffffag61/bg35/bfffffffff",
  "bffbg34/bg60/ag10/eg12/ag34/bg57/bg13/ag249/bfbg12/eg86/eg17/eg218/ag23/bg11/eg178/bg2",
  "1/efffffefffffffafffefffffeg254/eg83/eg20/bffeg11/eg142/bg71/ag11/ag133/"]

/-- Packed bitset 11 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask11 : Nat := sunMask% [
  "g89/bfffffbg11/bg11/bg26/eg74/eg14/eg83/bg23/bg335/bfffffbffffffffeffeffeg14/bg203/bg1",
  "7/efffffffefffffffffag61/bg35/bbffffffffbffbg95/bfffffbffffaaffffffffbffag92/bg13/efff",
  "ffffffbfag228/effffffffbfag12/eg104/efeg227/aeg10/bbg11/efffffbg77/bg94/bg21/eg13/afff",
  "efffffeg230/eg23/eg83/effbg14/effbffeg11/eg214/ag145/"]

/-- Packed bitset 12 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask12 : Nat := sunMask% [
  "g28/eg29/bfffffbbg22/ag12/bg16/bbg24/efff7g25/eg10/eg12/efeffeffffffefefffffffffeffffe",
  "ff7ffffffffeg12/ef7fffff7fffffff6fefffeg25/bfff3g13/af7fffffffffefffffff7fffffbfffffff",
  "7fafffbfeffffeffffffef6ffeff7fffffff7fefffeeg18/bfffbfffff3fffffffff7f7fffffffff3fbbaf",
  "bfafffaffbefafffff7f7fff7feeg125/eg11/eg16/eeg47/effffabg11/bfffffbg10/bbg120/eg11/efe",
  "ffeg36/afffffbg17/efbffeg23/effffffefff6eg12/efffffffff7fffffffefff6g23/bfbfffbbg14/2g",
  "11/bfafbf3ffbeffffbff7f7fafff6g13/effffeg10/7fffff6eg42/ef7ffeffffafffff6fff7fffeffffa",
  "ffff7fefffeag17/effff7fffff6efffffeg22/bfffff3fffffffff7f7fff7g13/ag23/2ffffffefffffff",
  "f7fffff7f7fffff6eg56/affbg14/bffbg10/6aeffffeg18/efffeeefffeeg18/eg10/ag12/bfbffeffffb",
  "bafbfefbfbfffefbfbfffffffefffeeeg29/eg53/efefefffffeg19/efffeg121/eg11/ef6fffff7fffeff",
  "ffeg24/ag10/eg24/afffffbf6ffffffffbffffffff7ffag134/7fffffff7fffffffefff6g23/bg19/af6f",
  "ffafefafffff3fffeg11/7f7fafffbg126/eg22/7effffeeg28/bag22/7fffffaffffffbffffbg11/3eeg1",
  "1/ef6g59/7fffef6fffbf7fbfffffffff2fffefafffff7fffef7feg18/eg11/efffffeg50/6fffffbg14/a",
  "ffffffffbffafffffeg14/7f7fffff7fffffeeg28/3effffffff7ffffffffeffff6fffbf2fffbfffffffbf",
  "ff7fffff3fag15/7fffffff7fffff7g35/7fffffffff7f7g19/bf3ffbg10/7fffffff"]

/-- Packed bitset 13 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask13 : Nat := sunMask% [
  "g28/eg115/eg53/efeg21/eg47/eg47/bg25/bfffffffffafffffeg13/eg15/efffeg67/efeg13/eg361/e",
  "g13/eg63/efbg69/efffeg45/eg13/efffffffeg11/efffeg35/eg43/eg35/efffeg95/eg145/eg23/efff",
  "efefffeg43/bfbg21/efbfffffffffefffeg31/eg55/eg27/eg125/eg13/eg81/bg221/bg35/bg245/eg79",
  "/eg21/efafffffffffefffeg87/eg67/eg83/eg97/bg23/"]

/-- Packed bitset 14 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask14 : Nat := sunMask% [
  "g101/bg17/bg224/bg20/effffffffeffeg16/eeg22/bg39/effbffeg14/eg125/eg11/eg16/eeg47/eg17",
  "0/eg65/bg73/eg45/eg13/eg42/eg16/eeg47/eg23/ag11/ag94/ag30/eg80/ag17/bffbg11/afffffeg28",
  "/eeg44/bg23/bfbg12/eg86/eg260/bg11/ag178/bg21/efffffefffffffbfffeg146/eg29/eg65/bg17/e",
  "g80/eg23/ag50/eg71/bffffffffbffag34/eg59/ag11/bg114/bg18/"]

/-- Packed bitset 15 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask15 : Nat := sunMask% [
  "g88/eg12/bg17/bg24/eg29/eg37/efffffffffeffffeg11/eg12/efffffff7fffffffffeg33/7g13/bf7g",
  "31/7fafffffeffffeffffffefeffeff7fffffffffefffeeg38/7f7fffffffff7fffbg10/befffffff7f7ff",
  "f7feeg125/eg11/eg16/eeg47/eg17/bfffffbg144/efeg39/eg23/eg39/6g13/eg67/eg13/effffffbg16",
  "/eg35/7g45/7g13/7g12/bffff7ffffffbg17/effff7g41/7fffffffff7f7fff7g13/eg30/eg16/7g95/6a",
  "eg23/efffffefffeeg18/eg10/eg12/bffffeg12/bfffffeg17/eg29/eg53/efefefffffeg19/efffeg121",
  "/eg11/efefffff7fffeg29/eg35/bfffffbg19/7ffag204/bg29/bg130/eg29/eg29/eg28/effffffbg16/",
  "7feg77/efefffbg17/efeg101/eg20/bg11/afffffeg14/7g13/eeg29/effffffff7ffffffffeffffeg21/",
  "7fffff7feg23/7g51/7f7g19/bg23/"]

/-- Packed bitset 16 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask16 : Nat := sunMask% [
  "g101/bg42/eg40/eg26/efffffffffeffffeff7g21/ef7fffff7g13/eg29/bg13/bf7g39/effffeffffffe",
  "f6ffeff7fffffffffefffeeg18/bfffbg15/7f7fffffffff7g14/befefffff7f7g132/eg11/eg16/eeg47/",
  "eg17/bfffffbg132/eg11/efeg39/bg23/eg53/efffffffff7g35/bfffffbg15/6g13/afbffffbffffffff",
  "7f7g41/7g45/7g13/7g12/bffff7g24/effff7g41/3g11/7g17/ag30/eg16/7g66/bg17/bg12/effffeg18",
  "/efffffefffeeg29/eg12/bg10/bffffffbfffffefffbg13/eg29/eg53/eg155/eg11/ef6fffff7fffeg40",
  "/eg188/7fffffff7g11/6g23/bg21/6fffbfefffffff3g15/7f7g132/eg29/eg28/beg28/affffffbg18/e",
  "g77/efefffbg17/efeg101/eg20/bg17/eg28/eeg28/beg40/bg27/7g59/7f7g19/bffffbg18/"]

/-- Packed bitset 17 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask17 : Nat := sunMask% [
  "g22/bg11/eg11/bg54/bg17/beffffeg18/eg67/effeeffffeeg13/eg15/afbfffbfffffbfffffffffefff",
  "ffffbg17/bfffbg13/afbfffag19/bfffffffffag245/efbffeffffffefeffeffffffafffffffffeeg42/a",
  "faffaafaffbffafaaafeffag12/bfbffbg14/effeg62/effeefeg15/efeffeg12/efbfffffffffafafffbf",
  "bfffafffffefffefffffffbg17/bg17/efag15/bfeg17/ag15/bfbffbbg27/bbffffffbfffbfffffbbg12/",
  "bfbg11/bfbbbffffbffbffbg12/efbffeffffffeffffaffffbg11/eeg42/efbffaeffffbffffaaefffffef",
  "bffaffffffeffffag14/effaffbfbg12/eg28/bbg14/bffbffffffffafaaffffffffbfbeffffffffeg125/",
  "bffeffffffffbffeg16/eeg10/bg11/bg21/bg11/bffeffffffffbfbg12/eg78/efffffefeg17/efffffff",
  "ffeg125/efbfffffffffefag15/efffeeg11/bg35/aeffffbffffaeefefffffbfbbffffffefeffaffbg15/",
  "bfbfbfbg29/bfffbfbffffbg12/bffffbbfbfffffffbffffffbffbfbbg24/bg21/efffffffbfffbg11/bg1",
  "9/bfefffbfefffffefafffefffffefffffffffbfeg128/effffffaffffaffffffbfffffeffffeffffffbff",
  "ffbffffffbfffbg19/ag10/bffffaaaffffbg12/affffaefbfffffffffaffffaffffffag53/efeffebg11/",
  "efeffaefaffaffffffefeffeg125/eg16/bg11/eeg10/bg17/bg18/eg10/affffffeffffbg12/eg12/bfbf",
  "ffbfffbg19/bg49/bfbbbffffbg18/"]

/-- Packed bitset 18 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask18 : Nat := sunMask% [
  "g101/bg218/bg23/bg260/effffffffeffeg17/eg44/bfffffafffffffafffeg155/eg65/bg97/bg35/bff",
  "ffffbffbffbg17/eg11/effffbg12/eg47/eg10/eg12/ag32/bfbg57/bg13/afffffffffbfbg138/eg29/e",
  "g44/bg23/bfbg99/eg17/eg218/eg23/bg190/bg21/efffffefffffffafffeg146/eg29/eg65/bg122/bg1",
  "57/bg71/ag11/bg114/bg18/"]

/-- Packed bitset 19 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask19 : Nat := sunMask% [
  "g101/bg17/bg92/effefffffeg14/eg449/effffffffeffeffeg122/effeg110/eg17/eg61/bg35/bbg11/",
  "bg34/bg12/eg58/aeg11/eg34/bg69/efeg11/bg228/eg10/bg12/eg104/eg170/eg58/aeg10/bbg11/eg8",
  "3/bg23/bg70/bg21/efffffefffffefafffefffffeg170/eg59/eg23/eg83/eg17/afffffag11/eg142/bg",
  "71/bg119/bbfffffbg18/"]

/-- Packed bitset 20 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask20 : Nat := sunMask% [
  "g34/eg66/bg18/eg23/eg77/eg29/afffffbg15/eg29/bg13/afffffag292/eg65/efffffbg11/bg138/eg",
  "11/afefffffffffeg53/efeg97/bfffffbbg12/bg17/bffffbg40/bg84/bg29/affffbg41/bbg28/eg12/e",
  "g167/eg70/bg91/efffffeg19/eg135/eg11/efeg68/efffffbg17/bg144/bg21/eg23/bg21/efffbfeg16",
  "5/bffffbg12/effffeg18/bg23/ag15/efbffffbg18/eg77/efefffbg17/efeg170/eg96/bfffffbg77/bf",
  "fffbg18/"]

/-- Packed bitset 21 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask21 : Nat := sunMask% [
  "g46/bg54/bg110/effefffffeg30/bfffffbg23/bg21/bg13/bfffffbg289/effeg60/bfffffffeffbffef",
  "eaffeffeg32/effeg68/eg17/effeg24/bfefffbg113/bffffbbg27/bbg16/bbg12/bg16/bbg157/effaff",
  "ffbg41/bbg26/efeeg11/eg149/eg17/eg59/eg128/eg170/eg47/eg23/bg30/bg46/bg12/bfffffbg22/b",
  "g24/bg29/bfffbg39/eg11/eg153/bffffeg17/eg58/eebg35/bffffag65/ebg13/effaffeffag167/eg65",
  "/eg113/bfffffbg18/"]

/-- Packed bitset 22 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask22 : Nat := sunMask% [
  "fffffffef88ffbfd9dfefccffbf8fffafcf8fbf9fffffddffbf9dffbf9f9fffffffefeeafffdddfafc88fa",
  "f8f8fbf898faf888faf888fffffffaf8f8fa988afa8ffffbbbbffefccffb88fcfffffffa88fffecdccfa89",
  "dffb9d9ffffffffaafeafffdddfa8c88fa8ffcffccccfaf98afaac8fffffddfa88f8fa88caff888ffb999d",
  "feccfffb88fcfa88f8faf88ffffffffa88cffb9f99fffffffeaeebfffffffa8c88fa8cffffccccfac888fa",
  "af88fffffffa98fcfa8fa9fecfcffb9ffffecfcfff8ffcfeaffafe8f8ffecfcdfaafeffb9f99fffffffeaf",
  "efffffdffa8ff8fb9ff9fb8f98facf88fabf88fffffdfa8ff8ff8f88ffffffff9fbdffefefff9ffcff8ff8",
  "ff9f8fffcfceff9fcfff9f9dffffffffbffbffffdfffafaaffbff9ffaf8fffdf88ffef8cffffddff8ff8fa",
  "caa8fb99bfff9dfdfecceffbf8fefa88f8ff88ag14/b99b9g15/dfdfa8ca8fa88f8fbaafafeccecfffffff",
  "ffdfdfb88f9fffdddfeecdfffddddfeeeefffccfcfedffcffccfffecccffecccg22/dddfffffffeccfcfff",
  "dfdfffdddfeecccfffdddffccfffa9988fa988ffbbfbffedfcfffbafefabafafad88ffedcccff9fcg14/af",
  "efafffdfdff9c88fe98f8ff9888fad888fbf888fffdfdfbbffbfffffffb9d9ffb9d9ffffdfffbbdfdfb9df",
  "9fb9d9fffdfddfbbddffbdd99fffffffbbffbfffddffb9d99ffddfdfb9d99fbdd99fbbd99fffdddfb9dfdf",
  "b8fadfacfaffb9fbdfecfeffb8ffcfaaffcfa8fafffcfecfa8ffffb9fbdfffffffbafeefffffffb9fbdfaf",
  "ffefbffacfacfaffaafbcfffffdfe8ffcfa8ef8fb8aaffb9bbdfeceeffbfafcfafef8fffffffecfedfb9bf",
  "ffb9fb9fffffffaaeeafffffffa8ea9fafaf8ffceecfaceaffabaa8ffffffff8af8g121/a8888fffffffb9",
  "99dfffffffb89fcfa88fffffffffecccdfa88fffb999dg15/dddfaac88faf8f8fb8f98fac888faa98fffff",
  "fffa8afcfffffffb99bffb9f9dfeeeeffffffffa8af8faf88ffecccffa8ccg14/aaeeeffffddfafc9bfeec",
  "fcfb8a98fffffffaa88cfffffffaf8f8fe8888fe888ffffd9dfecccfff8afcfecefcfe888fffddddffffff",
  "ff9999fffffffeaeeaffffdffe8f88ffffffffeeeeffebeafeac88g14/b999ffa88fffb9fdfffdg10/acf8",
  "ffac8fffecccffe8cfffb9f9ffffffffaeeafffdddffac89ffffffffbb88ffffffffaaaafffdddffecfcfb",
  "99d9fbd9g10/dddffb99fdfb99f9fb99dfffddddfb99dffbfbfbfffffffbbffbffffddfb9dd9fb99fffb99",
  "fdfffffffbb9d9fffffffbbbfbffc888ffd89fffd99dffcccfffc8fcffd9f9ffc89ffffeeeffeaefffd999",
  "ffffffffeeeafffddfffccc8ffcaf8ffc8f8ffc888ffe88cffffddffc8f8fa8f88fa8f8ffb9f9dfecfcffb",
  "8ffefb9ff9fa8f8fffcfecfedfcfff9f9dfffffffaafeaffffddff8facfaaffafb8f88ffcfecfaafa8ffff",
  "ddfffffffad98cff998ffb999dfedfcffbf9fcfa9ffcfa99affeddfcfa9fcffbbb9dfffffffbbffefffddd",
  "fa9d8fff99fdffbbaefaf98cfbf9fffffdddfadbfcfa888fffffffff999dfecccffb8ffcfa88fafaf88ffe",
  "cccffffffffb999g16/dddfececcfa88f8fb8888faeaaafaa888fffdddfa88fafaaaaafaafafffbbbfffff",
  "fffbaafeffeafafffaaffffffffaeaeg14/aaeeafffffffeeeeefbbbfbffaaaffaeeaafbbbbbfffffffaaa",
  "fffab89efab8dffb999ffedddffb98fefa98fafa989ffefefefad8dffbd99bfffffffafefffffddffa9d9a",
  "fe99fbff989ag15/ddffb98fafffffffb999fffffffffddffff99fffb99f9fb99ffffddddfb99dfffdddff",
  "ffffffbbffbfffdddfffffffb9dfffb9999fbfbbbfbb99bfffddfff99f9"]

/-- Packed bitset 23 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask23 : Nat := sunMask% [
  "fffffffaf88ffbfd9dfefccffbf8fffafcf8fbf9fffffddffbf9dffbf9f9fffffffafeeafffdddfafc88fa",
  "f8f8fbf898faf888faf888fffffffaf8f8fa988afa8ffffbbbbffefccffb88fcfffffffa88fffecdccfa89",
  "dffb9d9ffffffffaafeafffdddfa8c88fa8ffcffccccfaf98afaac8fffffddfa88f8fa88caff888ffb999d",
  "feccfffb88fcfa88f8faf88ffffffffa88cffb9f99fffffffaaeebfffffffa8c88fa8cffffccccfac888fa",
  "af88fffffffa98fcfa8fa9fecfcffb9ffffecfcfff8ffcfaaffafa8f8ffecfcdfaafeffb9f99fffffffaaf",
  "efffffdffa8ff8fb9ff9fb8f98facf88fabf88fffffdfa8ff8ff8f88ffffffff9fbdffefefff9ffcff8ff8",
  "ff9f8fffcfceff9fcfff9f9dffffffffbffbffffdfffafaaffbff9ffaf8fffdf88ffef8cffffddff8ff8fa",
  "8aa8fb99bfff9dfdfecceffbf8fefa88f8ff88ag14/b99b9g15/dfdfa8ca8fa88f8fbaafafeccecfffffff",
  "ffdfdfb88f9fffdddfeecdfffddddfeeeefffccfcfedffcffccfffecccffecccg22/dddfffffffeccfcfff",
  "dfdfffdddfeecccfffdddffccfffa9988fa988ffbbfbffedfcfffbafefabafafa988ffedcccff9fcg14/af",
  "efafffdfdff9c88fa98f8fb9888fad888fbf888fffdfdfbbffbfffffffb9d9ffb9d9ffffdfffbbdfdfb9df",
  "9fb9d9fffdfddfbbddffbdd99fffffffbbffbfffddffb9d99ffddfdfb9d99fbdd99fbbd99fffdddfb9dfdf",
  "b8fadfa8faffb9fbdfecfeffb8ffcfaaffcfa8fafffcfecfa8ffffb9fbdfffffffbafeefffffffb9fbdfaf",
  "ffefbffacfacfaffaafbcfffffdfa8ffcfa8ef8fb8aaffb9bbdfeceeffbfafcfafef8fffffffecfedfb9bf",
  "ffb9fb9fffffffaaeeafffffffa8ea9fafaf8ffceecfaceaffabaa8ffffffff8af8g121/a8888fffffffb9",
  "99dfffffffb89fcfa88fffffffffecccdfa88fffb999dg15/dddfaac88faf8f8fb8f98fac888faa98fffff",
  "fffa8afcfffffffb99bffb9f9dfeeeeffffffffa8af8faf88ffecccffa8ccg14/aaeeeffffddfafc9bfeec",
  "fcfb8a98fffffffaa88cfffffffaf8f8fe8888fe888ffffd9dfecccfff8afcfecefcfe888fffddddffffff",
  "ff9999fffffffeaeeaffffdffe8f88ffffffffeeeeffebeafeac88g14/b999ffa88fffb9fdfffdg10/acf8",
  "ffac8fffecccffa8cfffb9f9ffffffffaeeafffdddffac89ffffffffbb88ffffffffaaaafffdddffecfcfb",
  "99d9fb99g10/dddffb99fdfb99f9fb99dfffddddfb99dffbfbfbfffffffbbffbffffddfb9dd9fb99fffb99",
  "fdfffffffbb9d9fffffffbbbfbffc888ffd89fffd99dffcccfffc8fcffd9f9ffc89ffffeeeffeaefffd999",
  "ffffffffeeeafffddfffccc8ffcaf8ffc8f8ffc888ffe88cffffddffc8f8fa8f88fa8f8ffb9f9dfecfcffb",
  "8ffefb9ff9fa8f8fffcfecfadfcffb9f9dfffffffaafeaffffddff8facfaaffafb8f88ffcfecfaafa8ffff",
  "ddfffffffa998cff998ffb999dfedfcffbf9fcfa9ffcfa99affeddfcfa9fcffbbb9dfffffffbbffefffddd",
  "fa9d8fff99fdffbbaefaf98cfbf9fffffdddfadbfcfa888ffffffffb999dfecccffb8ffcfa88fafaf88ffe",
  "cccffffffffb999g16/dddfececcfa88f8fb8888faeaaafaa888fffdddfa88fafaaaaafaafaffbbbbfffff",
  "fffbaafeffaafafffaaffffffffaeaeg14/aaeeafffffffeeeeefbbbfbfbaaaffaeeaafbbbbbfffffffaaa",
  "fffab89efab8dffb999ffedddffb98fefa98fafa989ffefefefad8dffbd99bfffffffafefffffddffa9d9a",
  "fa99fbfb989ag15/ddffb98fafffffffb999fffffffffddfffb99fffb99f9fb99ffffddddfb99dfffdddff",
  "ffffffbbffbfffdddfffffffb9dfffb9999fbfbbbfbb99bfffddfff99f9"]

/-- Packed bitset 24 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask24 : Nat := sunMask% [
  "fffffffffaag16/eg11/bg17/bfbfffffffffeeg10/efffffffbfffbfbfffbfbfffbag12/bffffffffeg17",
  "/eeg19/eg41/efffeg22/eefffffbffffabg29/bg29/eg10/beffffbg12/effffag12/ag250/bbbg69/bff",
  "fffbffeffbbfeffeffeg14/bbg125/bfffffaag16/eg11/bafffffeg34/eg11/aaffffafffffbag23/bg47",
  "/bbg34/bbfffffbffbg41/eg31/bg21/bg13/aeffffffffag11/eg11/aeag16/eg52/bg11/eeefffffffff",
  "bfafffffffffaag168/eg11/bg33/affeffefffffafafffffffffag43/efffffeg23/eg21/effeffffffff",
  "efeg136/bffffffag29/affffeeg10/bfbg21/eg11/baefffffffffbag12/efffbfbfffbg47/bfbg23/bff",
  "bffffffbg10/bbg10/bbfbfffbfffffeg29/bbffffeg11/bbg10/eg10/eg11/eaffffeaffffeg12/ag132/",
  "eg29/effffffeg38/bfffffbfeeg23/eg39/bag40/efeffbffbfffffffffafaffbbg13/eg123/bfffffag1",
  "7/eg11/bbg42/afffffbfffabg22/afeg120/"]

/-- Packed bitset 25 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask25 : Nat := sunMask% [
  "g27/eg42/eg10/efffffffbg16/eg12/bg26/eeg65/eg22/eg11/bg71/bg23/bg263/bg71/bg14/eg147/b",
  "fffffeg17/eg53/eg11/eeg10/bag227/eeffffffffag11/eg11/bg18/eg52/bg12/eefffffffffbfbg10/",
  "bg180/bg36/effffffffafbg108/effffffffeg138/bg53/bg23/eg12/eefffffffffbg13/efffbfbg77/b",
  "g21/bg11/bfbfffbfffffeg47/bbg10/eg10/eg12/eg10/eg12/bg217/eg23/eg89/bg14/bbg13/eg129/e",
  "g17/eg89/bg122/"]

/-- Packed bitset 26 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask26 : Nat := sunMask% [
  "g70/eg18/bg16/ag12/bg128/bg30/bg29/eg29/effffbg12/bg250/bbbg78/efffffeg153/eag35/eg34/",
  "eg11/eeffffeffffffag227/eeffffffffeg11/eg11/beg70/bg12/eg10/bg11/ag227/afbfffffffffag2",
  "46/bffffffag34/eeg34/eg23/bbg12/eg83/bg32/bffbfffbfffffeg29/bg29/eg10/eg12/efffffaffff",
  "eg12/bg132/eg36/eg71/eg39/bg49/bfffffffffaffffbbg13/eg129/ag29/bg43/eg33/bfeg120/"]

/-- Packed bitset 27 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask27 : Nat := sunMask% [
  "g70/eg18/bfffffbg10/ag12/bg26/eg89/eg83/bg23/bg335/bfffffbfffffbffefffffeg14/bg229/ag1",
  "07/bbg104/bg13/aeffffffffbg95/bg11/efefffffffffbfag225/affeffefffffafafffffffffeg73/eg",
  "21/effeffffffffefeg227/aeg10/bg12/efffffbg77/bffbg113/eg11/efffffefffffeg230/eg23/eg83",
  "/effbffbg11/effbg14/eg203/afffffbffffbg24/eg120/"]

/-- Packed bitset 28 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask28 : Nat := sunMask% [
  "g70/eg18/bfffffbfffffbffffag12/bg200/bg359/bg11/bffeg20/bg169/eg47/ag11/ag108/bfffffbg",
  "98/bg13/eeg104/bg11/eg23/ag169/eg45/ag13/bfffffffffag73/eg21/effeg10/eg179/eg59/ag12/e",
  "g83/bg32/bffbg80/eg254/eg23/eg89/bg11/ag17/eg203/ag10/bg24/eg120/"]

/-- Packed bitset 29 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask29 : Nat := sunMask% [
  "g10/bg22/efeg35/eg11/bfffffafffffbfffffeffffbg12/ag125/bffbbffffbg12/bfffffefffffbg29/",
  "eg10/befbffeg12/afbg15/bg136/bg17/ag47/effaffffffffeg36/bbg22/bg49/bfffffefffbfag21/bg",
  "132/bg22/eg47/eg11/ebffffeffffffbg48/bg47/bg17/bg32/bg56/effffffffbg14/eg20/effeffffff",
  "ffbfffffbbg64/ag11/eeg11/bg10/abg136/bfbg15/bg47/ag11/afbg21/ag86/bg11/bg32/bg23/effeg",
  "44/affaffffffffeffefffffag21/bbbffffbg21/eg38/effffffffaeg23/bbg12/eg32/bffbg47/bg32/b",
  "ffbfffbbfffffbffffbbg10/bfffffbfffffbbg28/eg10/efffffeg12/ag17/bg12/bfffbfbg15/bffbffb",
  "fbg30/effffffffbg11/bffbg158/bbg16/bffbfffbbg48/affbffffffafafffbg10/bbfag69/eg10/eeg1",
  "0/eeg22/eg12/bg22/bafbffbbbg39/bffbffffffffbbbag20/bbfeg120/"]

/-- Packed bitset 30 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask30 : Nat := sunMask% [
  "g10/bg22/eg72/bg141/bg24/efffffbg29/eg11/eg17/eg17/bg154/eg47/effag45/bbg22/bg55/effff",
  "feg154/bg70/eg11/efffffeffffffbg228/eg20/eg11/bg71/ag24/bg10/ag239/ag131/bg23/eg47/aff",
  "eg11/efffffag21/bbg76/eg23/bbg96/bg32/bffbfffbbfffffbg22/bfffffbg29/eg10/eg18/ag17/bg3",
  "41/efeg17/eg69/eg59/bg23/efffffbg55/eg21/bfeg120/"]

/-- Packed bitset 31 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask31 : Nat := sunMask% [
  "g106/bg456/ag46/bg84/eg154/bg95/bg204/eg23/eg23/eg443/bg119/eg11/efffffag22/bg66/eg34/",
  "bg96/bg35/bffffbfffffbg180/eg269/eg17/eg239/eg120/"]

/-- Packed bitset 32 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask32 : Nat := sunMask% [
  "g106/bg213/bfffffeg233/effaffffffffeg116/efffffeg238/bg11/bg114/bg98/bg14/eg20/effeg80",
  "/ag11/eg23/ag155/bg59/ag23/ag203/affaffffffffeffefffffag124/bg12/eg32/bg50/bg32/bffbg8",
  "0/efffffeg305/bffbg53/bg11/ag17/eg200/bffbffffffffbfbg21/bffeg120/"]

/-- Packed bitset 33 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask33 : Nat := sunMask% [
  "g106/bg456/ag46/bg72/bg11/eg154/bg95/bg96/bg17/bg113/eg23/eg256/bg186/bg119/eg11/effff",
  "fag28/bg95/bg96/bg35/bffffbfffffbg125/bg324/eg17/eg203/bg35/eg120/"]

/-- Packed bitset 34 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask34 : Nat := sunMask% [
  "g16/bffeffeffffffffeg38/effffffffefffbfffffbfffffbfefffbffffabfffffffefffbfeg27/eg13/e",
  "ffeefeeg16/effeg15/efffffefeefefffeffffeffffffffeeffffeg11/bbffffeefffffbffffaag34/eff",
  "effffffffaaffffaeg11/efffffafaffffffffag245/ag23/bfffefaag46/bbffbfbaffbfbaffafeg17/bb",
  "ffbg19/eg11/efffefffffffeffeg38/eeg17/efeeg26/bfbfffffefffbg19/efffffeg27/bfffffbfffff",
  "ffeg11/afffffffffbg82/bg15/bfbfffbg13/bg18/bfbfffffefffbffeffbffeg34/efffffffffbg13/ee",
  "ffffffffbffeg11/eg13/bbfbfffeffffbfffefbfffag43/baffbfbfffbffefeefbefffffbfafffffffffa",
  "g137/bfbffffffffbbffefbag13/eg32/baffffbfffffbaffefbefffffafaffffffffbaffeg20/efefffff",
  "fffeeffefffffffeffffffefeg14/effeg14/eefffffeffeffffffffefeefffffffefffeg134/bg17/affb",
  "g10/eeffefeg30/bffffffffbfeeffffffffafaaffffffffeffefbg23/bbg56/bfbbffffbg12/bffbg28/b",
  "fffffeg23/eg33/efffffeg154/eg14/bffeg11/afffefffffffefffffeffeg26/ag15/efag17/afffefag",
  "12/bfbffffffffbbffefbbffbg43/eeffefaaffbfffffffaeffaffafaafffffffaaffag121/ag11/bffbff",
  "efffffbfffefafffafffffffefffefeg33/afefffbg25/bfffag32/bffbg55/bbffbfbfffbg14/bffb"]

/-- Packed bitset 35 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask35 : Nat := sunMask% [
  "g70/eg18/bfffffbfffffbffffabg11/bg92/eg23/eg17/bg65/bg23/bg335/bfffffafffffag23/bg89/e",
  "g17/efeg59/eg59/eg108/bg104/bg13/efffffffffbg29/bg65/bg11/efefffffffffbfag147/bg31/eg4",
  "5/bg11/bfag83/eg21/eg11/efeg179/eg47/eg11/bbg95/bffbg17/bffbg92/efffffeg359/bffbg11/bf",
  "fbg218/bfffffbg122/bffbg24/"]

/-- Packed bitset 36 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask36 : Nat := sunMask% [
  "g70/eg18/bg11/bffffag12/bg134/bg11/bg59/eg368/eg110/eg79/eg47/eg11/ag108/bfffffbg32/bg",
  "11/bg67/eeg23/eg92/eg23/bg137/bg11/bfffffbg13/eg45/ag13/bfffffffffbg73/eg15/efffffeffe",
  "g10/eg179/eeg46/eeg10/ag12/eg206/eg248/eg23/eg14/bg11/bfffffbffbg53/bg11/affffag12/eg1",
  "55/bg83/eg120/"]

/-- Packed bitset 37 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask37 : Nat := sunMask% [
  "g19/effeffffffffeg57/bg11/bg61/effffffeg41/effffeg17/eg18/bg16/ebg52/eg18/bfbg284/eag5",
  "3/affbffaffbfeg18/bg89/eg17/eg29/bg71/bg128/bg38/bg17/bg71/bg29/bg77/eg23/bg263/efefff",
  "fffffeeg10/effffffefeg32/eg18/eg10/eg156/affbg10/efffefeg39/bg11/bfbbg98/bg17/bffbg34/",
  "eg63/eg172/eg11/eg11/effffffffeg44/eg17/eg36/bffbg50/bffbffffffffeffbffafbbfffffffeg15",
  "5/efffbfffffffeg108/bffbg56/bffbfffffbg18/"]

/-- Packed bitset 38 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask38 : Nat := sunMask% [
  "g16/bg14/eg38/eg26/efffbg17/bg133/bbg16/eeg34/eg17/eeg19/bffffffffag269/bg65/bfffbfeg1",
  "7/bfffbg31/eg11/eg41/eeg47/bg200/bfbg17/bg18/bg79/eg50/bfffffbfffbg56/efffffeg17/bg169",
  "/eg45/eg77/efeg17/eg14/eeg28/eg156/ag13/efffefeg39/bg13/bg14/bg23/bg65/bg44/bg69/eg169",
  "/bg14/ag11/effffffffeg44/ag17/ag36/bg53/eg11/eg17/bg124/bg23/bfffffafffbg79/bfffbg120/"]

/-- Packed bitset 39 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask39 : Nat := sunMask% [
  "g13/bff9g18/dg10/dg23/efffffddfaffeffffffbfffffffaffabffffcffffffffafff9g122/bfdffffff",
  "fffbfbfffffffffbg23/afeg27/bfcfffefffffffefffffdfffffag135/bg11/bg17/bg47/affeffffffff",
  "affffffff9fffffeg37/bfffffbfff9g41/dfbffbdfffff8fbfffafeffedg11/dfbfff9ffffdg30/dg10/d",
  "fffffdg23/dffffffffeeffcg22/ddg10/dfffffffffbfbfffffffffbg19/ddffbfcg24/dffffacfffffef",
  "fffefffff9fffff8efffffdffbg16/bg11/bg53/bffbg14/bffbbffffbg14/bbfbffffffffbbfbffffffff",
  "bbg23/ag16/bg11/bbfbffefffefbffeeffefeffaffbefffffffebffefbbg22/bfffffbfff9g11/dffbg16",
  "/ag12/affdfefff9ffeg10/ag140/dfffffffffbf9g14/bbg43/dffbafbffffffdfbafffffffafffff9fff",
  "fffffbbffdg13/bff9g14/bg14/dffeefeg17/efffffddfaff9ffeeffcfbeg13/aeg11/8ffbf9g21/bffff",
  "ffffdg10/ddg32/af9fffffffffeffeffeffag20/bf9fffffffffbg17/bg13/dfffffcg17/eg11/8g23/af",
  "ffffddfffffdfbffdg45/bg16/bfffffffffdffbg10/bbg10/bfffbfffffffbbffbffffbg45/efeg17/eff",
  "fffffffefefffeg13/ag23/dffffffffbbfbffffffffbbffffbbff9g11/dffffcg14/effefffffddffbfbd",
  "ffeffafbfffaffefecfaffaeffffddg10/9ffffffffbffbg14/bfffdg11/dfeffcg23/dffaffeffffffdff",
  "fffefffffffbg11/afffdg14/bfbfffffffffbfffffbg47/efefffefffffefffffefag15/bg148/bfffffb",
  "bffbg13/eg17/ag11/bbf9fffffffffbg22/bbffeg120/"]

/-- Packed bitset 40 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask40 : Nat := sunMask% [
  "g70/eg18/bg11/bffffeg12/bg134/bg11/bg53/bfffffeg167/bg65/affeffffffffeg122/ag23/bg86/e",
  "g49/bg77/eg11/ag114/bg32/bfbfffffffffbg53/bg13/eeg23/eg80/ag11/eg161/bfbg15/bg47/ag11/",
  "ag23/bg19/bg89/bg12/bg26/bg53/ag11/effefffffag124/ag213/efffffeg47/bfbfffffffffbfffffb",
  "ffbg34/efffffffffbfffffeffbfffffbg119/eg38/bfbfffffffffbfffffbg83/bg158/bg83/eg120/"]

/-- Packed bitset 41 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask41 : Nat := sunMask% [
  "g79/eg35/eg465/bg43/bg53/bffbffffffffbfffag23/bg85/eg50/bg65/bg50/bg65/bg21/bg19/bffbf",
  "fffffffbffbffffffffbg53/bffbffffffffbfffeg19/efffeg25/bfffffffffbg49/eg170/bg62/bffbg3",
  "2/bg17/bffbg62/bffbffffffffbg14/bg12/bg226/bg14/bg89/bg23/bfffbffffbg128/bffbffffffffb",
  "fffffffffbg46/bffffffffbfffbg37/bg65/ag15/eg19/eg269/bfffffffffbg79/bfffeg120/"]

/-- Packed bitset 42 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask42 : Nat := sunMask% [
  "g16/9g18/dg10/dg23/efffffddg19/efffbffffcg12/9g134/bg11/bg23/bfeg33/eg19/ag225/effffff",
  "ffbg43/bg65/bfffbfeg17/bfffbg35/dg49/eeg25/ddg20/bfbfffffffffbg23/bfeg41/eg38/bg11/bg7",
  "1/bg23/bg11/bbfbffffffffbbg23/bg34/efffffbffefffeg16/efffffbg23/bfffffbfff9g11/dffbg20",
  "5/dg59/dg15/eg13/dg12/dg31/bg14/dfffffeg17/efffffddfffffffeeg19/ag12/9g26/bg19/dg45/ef",
  "ffffeg53/bg13/dfffffcg53/afffffdffffffffbg48/bg26/dg13/bbg14/bg98/eg46/bbfbffffffffbbf",
  "fffbbff9g11/dg19/effefffffddffffffffeffffbfffbfffffdg10/ddg22/bg14/bfffdg11/dffffeg62/",
  "efffdg14/bfbfffffffffbfffffbg53/efffffeg23/bg148/bfffffbfffbg31/eg47/bg124/"]

/-- Packed bitset 43 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask43 : Nat := sunMask% [
  "g79/eg17/eg156/bg11/bg23/bg31/dfffeg19/bg213/ag11/effffffffbg43/bg65/bfffbfeg17/bfffbg",
  "46/dg38/eg26/ddg20/bfbfffffffffbg20/dffbg26/dffffbdg16/bg12/dffbg16/bg11/bg53/bffbg14/",
  "bffbbffffbg14/bg11/bbfbffffffffbg24/bg16/bg17/efffffbg23/ebffffbg23/bfffffbfffbg11/dg1",
  "9/bg12/affdfeg17/eg152/dg59/dfffeg11/eg13/dg12/dg31/bg50/bfffeg19/bg12/bg26/bg19/dg33/",
  "af9g69/bg13/dfffffdg53/bfffffddfffffdfbg65/bg12/bg10/bbg14/bg92/efffffeg13/bg32/bbfbff",
  "ffffffbbffffbbffbg11/dg28/ddffbfbdffeffffbfffffffffdfeffffffffddg19/bg17/bg15/dffffdg2",
  "3/dffag35/efffdg14/bfbfffffffffbfffffbg53/efffffeg23/bg154/bfffbg31/bg14/9g32/bg124/"]

/-- Packed bitset 44 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask44 : Nat := sunMask% [
  "3b7fffaaffaaaa6fa2ffffff6fffef6fefe7ffffffbbffbbefefee2e6ff2g13/66fa232efe62a6fa2fffff",
  "fbffffbg18/2a6f66aaffaaffffff226f2f76ff66666f7g13/6f6f66377f33f3ff22g12/22ff26ffffff32",
  "6f22737ff3afefba626fag13/afffaaa37f3e3b7ffb66ff6e667feeffffff227f2efffffff67f2afb7f2af",
  "ffffffeffaa22ff2e2a7f2affffff777fffff7f3a2f7f2fffffff6a6f6eaaffaaa66f2a226faaefffee6e6",
  "f6fffffff22ff2a6f6f7f266f2af37f3bffffffff6f2faaefff2a6f2a337f3b737ffb2f6f3f226f2ffffff",
  "faa6fe6ffffffa26fa3a66fa2e6ffefe66fe6ffffffa27fafef6fe6a66fa6f36fa2fffffff66fe2ffffffb",
  "b7fb3f66ff6b37ff3bf7fbfa26fafffffff2affe6aaffaaeeffe6faffa26effe6eeffeeffffff2affa2fff",
  "ff72efff2ffffaafffffffeffaf2effe62affa23affa23bfff32ffff22affafffffff2fef66afffaabf6fa",
  "22f6f227fff776f7ff6ffffff2f6f22ef6f663f6f22ff6f22ffffffff6fa22feff6afefaa3f7f33bf7ff36",
  "f6f322fff2fffffff2f6f6faaffafa66f2f226f2fe6ff6f666f6fffffffa26f2fffef6f266f3ff36f6g13/",
  "efefaf6a6f3ffffffff3ffff3f6fff326f2fffffff2ffff6afffaaef6fe62f6fa26fffe67f7ff7ffffffff",
  "6fa3ff6ff62f6fa2ff6fb2ffffffffefaaafefa62f7faaff7fa23f7ff72f6fbf2f6fafffffff7bff77fbff",
  "bffbff37737f3377ff77f77f77ffffff737f337f7f77fffffff77ff3fffffff77f3373ff37fbffbf7b7f33",
  "737ff3ffff33f3ff3ffffffffeef7efaffbff2ef3ff2ff3af6ff7ef7ef7efffffff2ef3affef7efeef7ff3",
  "ef3afffffff6ff3bf2ef3efeef3af2ef3af3fffbffef7ef2ef3ffffffffaff66eaffaae3ff2f62ff22ffff",
  "fff6ff66ffffff62ff226fff6666ff62f3ff22fffffff6ff676aff267fff22faffaafbfffb6fff3362ff2f",
  "ffffffeeeffeeefffffffffe66eff766ff7666ff76ffffff66ff767fef766fef76f7ef76fffffff6ef7666",
  "ef766eff7676ef7677fff76fef7ff6efffffffff6b7f66eaffaag13/6ff6e666ff6ffffff626f2fff6ff6f",
  "66f22f36f23fffffff6ff6662ef666aef2272ff22737ff76f6f3f6f6f2fffffff3f7f7fbfffbbbf7f33377",
  "f3377ff777f7f77ffffff3f7fb37f7f77377f33f77fb7g10/333fffb73f7fb7377f33f77ff33f7f333f7f3",
  "fffffff2f6f6eafffeaaf6ffa2f6f22effffeff6f66ffffff2f6f6f6f7f662f6f22ff6f23ffffffff7f22f",
  "fff662fffb23fff223f7fff2f7f322g11/eeefefbbffbbffffffaaefaaeeffeeeeefeeffffffaaefbfefff",
  "feafffaafbffaafffffffeefaaaaefaeaaefaabaefaeffffffbfffbbeeefefffffff3aff66baffbaf27ff6",
  "766f22ffffff7e6f66ffffff3a6f22ffff7ff66f22f36f22fffffff6ff2f32eff73a6f22377f33f37ff77f",
  "7f77326f2g128/affe6aaffafa2ff2222ff22f7ff7766ff66ffffff22ff226fff6626fff3fbff22fffffff",
  "6ff2222ff262aff22baffaa3ffff32ffff2f2ff6fffffff2f6f6faeffafffffff2fff2f6eff6f666f6ffff",
  "fffaaefaf6f6f6f366fafff6f2ffffffff66f7f66ff6f2a6fff337f3f737fff2f6fbf23ff3fffffff2aef6",
  "6baffaaa26f2a226fa66eff66e66fe6ffffff337ff36f6f76266f2af36f6afffffff66ff2ffffff6e6f6e7",
  "66fe6777fff3f7f3ba26fffffffff2a7ffeaafffaa27ffa227fff6efff6eefffeffffff327ff66f7ff6267",
  "ffff37ff2fffffff67ff2aafffe2e7ff2327ff2377ff32f7ff2267fffffffff2a6f66aafffaa26f22226ff",
  "2e6ff67666f6effffff666f76ef6f66266f2ff36ff6fffffff66f2222ef262a6f2a326f22337ff32f6f32a",
  "aefafffffff"]

/-- Packed bitset 45 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask45 : Nat := sunMask% [
  "3b7fffaaffaaaa6fa2ffffff6fffef6fefe7ffffffbbffbbefefee2e6ff2g13/66fa232efe62a6fa2fffff",
  "fbffffbg18/2a6f66aaffaaffffff226f2f76ff66666f7g13/6f6f66377f33f3ff22g12/22ff26ffffff32",
  "6f22737ff3afefba626fag13/afffaaa37f3e3b7ffb66ff6e667feeffffff227f2efffffff67f2afb7f2af",
  "ffffffeffaa22ff2e2a7f2affffff777fffff7f3a2f7f2fffffff6a6f6eaaffaaa66f2a226faaefffee6e6",
  "f6fffffff22ff2a6f6f7f266f2af37f3bffffffff6f2faaefff2a6f2a337f3b737ffb2f6f3f226f2ffffff",
  "faa6fe6ffffffa26fa3a66fa2e6ffefe66fe6ffffffa27fafef6fe6a66fa6f36fa2fffffff66fe2ffffffb",
  "b7fb3f66ff6b37ff3bf7fbfa26fafffffff2affe6aaffaaeeffe6faffa26effe6eeffeeffffff2affa2fff",
  "ff72efff2ffffaafffffffeffaf2effe62affa23affa23bfff32ffff22affafffffff2fef66afffaabf6fa",
  "22f6f227fff776f7ff6ffffff2f6f226f6f663f6f22ff6f22ffffffff6fa22feff6afefaa3f7f333f7ff36",
  "f6f322fff2fffffff2f6f6faaffafa66f2f226f2f66ff6f666f6fffffff226f2fffef6f266f3ff36f6g13/",
  "efefaf6a6f3ffffffff3ffff3f6fff326f2fffffff2ffff6afffaaef6fe62f6fa26fffe67f7ff7ffffffff",
  "6fa3ff6ff62f6fa2ff6fb2ffffffffefaa2fefa62f7faaff7fa23f7ff72f6fbf2f6fafffffff7bff77fbff",
  "bffbff37737f3377ff77f77f77ffffff737f337f7f77fffffff77ff3fffffff77f3373ff37fbffbf7b7f33",
  "737ff37fff3373ff3ffffffffeef7efaffbff2ef3ff2ff3af6ff7ef7ef7efffffff2ef3affef7efeef7ff3",
  "ef3afffffff6ff3bf2ef3efeef3af2ef3af3fffbffef7ef2ef3ffffffffaff66eaffaae3ff2f62ff22ffff",
  "fff6ff66ffffff62ff226fff6666ff62f3ff22fffffff6ff676aff267fff22faffaafbfffb6fff3362ff2f",
  "ffffffeeeffeeefffffffffe66eff766ff7666ff76ffffff66ff767fef766fef76f7ef76fffffff6ef7666",
  "ef766eff7676ef7677fff76fef7ff6efffffffff6b7f66eaffaag13/6ff6e666ff6ffffff626f2fff6ff6f",
  "66f22f36f23fffffff6ff6662ef666aef2272ff22737ff76f6f3f6f6f2fffffff3f7f7fbfffbbbf7f33377",
  "f3377ff777f7f77ffffff3f7fb37f7f77377f33f77fb7g10/333fffb73f7fb7377f33f77ff33f7f333f7f3",
  "fffffff2f6f6eafffeaaf6ffa2f6f22effffeff6f66ffffff2f6f6f6f7f662f6f22ff6f23ffffffff7f22f",
  "fff662fffb23fff223f7fff2f7f322g11/eeefefbbffbbffffffaaefaaeeffeeeeefeeffffffaaefbfefff",
  "feafffaafbffaafffffffeefaaaaefaeaaefaabaefaeffffffbfffbbeeefefffffff3aff66baffbaf27ff6",
  "766f22ffffff7e6f66ffffff3a6f22ffff7ff66f22f36f22fffffff6ff2f32eff73a6f22377f33f37ff77f",
  "7f77326f2g128/affe6aaffafa2ff2222ff2277ff7766ff66ffffff22ff226fff6626fff3fbff22fffffff",
  "6ff2222ff262aff22baffaa3ffff32ffff2f2ff6fffffff2f6f6faeffafffffff2fff2f6eff6f666f6ffff",
  "fffaaefaf6f6f6f366fafff6f2ffffffff66f7f66ff6f2a6fff337f3f737fff2f6fbf23ff3fffffff2aef6",
  "6baffaaa26f2a226fa66eff66666fe6ffffff337ff36f6f76266f2af36f6afffffff66ff2ffffff6e6f6e7",
  "66fe6777fff3f7f3b226fffffffff2a7ffeaafffaa27ffa227fff6efff6eefffeffffff327ff66f7ff6267",
  "ffff37ff2fffffff67ff2aafffe2e7ff2327ff2377ff32f7ff2267fffffffff2a6f66aafffaa26f22226ff",
  "266ff67666f6effffff666f766f6f66266f2ff36ff6fffffff66f2222ef262a6f2a326f22337ff32f6f32a",
  "aefafffffff"]

/-- Packed bitset 46 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask46 : Nat := sunMask% [
  "ff7g44/bg11/ag16/bff7efeeff6faeg11/bg47/eg18/efff7ebfffbff3ff3eg12/abff7effffffbfefbff",
  "fffffefeffef37g22/77fffff7fffffffffefffeffffffff3g17/bff3g11/bfffffffafff2g19/bf7f7fff",
  "ffffeffffeffffffff6ffeff7fffffffffefffeg13/efff7feffffeg14/7f7fbfefffff6fafbfffbffffff",
  "bef7f7fbf7f3fffffffeffffeg16/eg11/eg19/afffbeffffbag22/bbffffffbffffbbfffbffbffbg12/eg",
  "11/eg11/eg13/bfffag16/bag10/bffffffeg17/bfffffafbffbg129/eg10/7efffffff6g20/3ffffffffe",
  "fbffffff3eg19/eg14/bffffbfffffb3ff7fffffffeffffeffffffff6ffeff6feg30/eg10/bag10/bfffef",
  "eeff7ffaffffafbfffffbfffffbf7g28/77f7g11/7ffffffff3fffbffff7ffffffff7g11/7fffff3ff7g11",
  "/7ffbfffffffffbf3ff3fffffffffeffefffffff7fffff7ff7ffffffeg13/7fffeffff7eg19/7ff3ff3g12",
  "/ef3ffbfffbffeffef3ff3g12/efffffff7fffff7ff6g29/6eeffffeg23/efffffaffffeg14/bg15/eg13/",
  "7g14/7efffffff7fffeg11/ef7fffefffffff7ff7fffff7effff7effff7g11/7ff7g10/ef7g27/eg31/ef7",
  "g15/efffefff6fffff6fffffffef6f7fff7f7g26/77f7g29/7fbfffbbf7g14/bfbfffffbf7fbfbfff3ffff",
  "fffbf7f7bbf7f3fffffffef6g11/6fffff7ffffffffeg24/affffaffeffbg23/abfffffbg23/eg19/efefe",
  "ffffeg24/afffbafbg14/bfabffeeffffffbfefefffffffbfffbbg17/eg11/effffeg11/eefffffffbfffb",
  "g10/bfffffbg13/bbefffbfefaeffffbg150/efffffff7fffeg16/eefffffff3fffaffff6ebffffbfbff3a",
  "fffffff7ffffb3ff6ebfff3bbfffafbffffbbg17/ef6g21/eg23/efff6fbfffbfffefbfffffffff7f7fe7f",
  "f6fbf7fffbfff3ffbffffbfffbff7ff7g132/eg14/7ffffffffefffffefffffff3fffeg13/3fffefffffff",
  "77ffffffffefffffeg14/7fffff7g11/6g11/6fffffffffefffffeffffeg11/effff7eafffbffffffeg10/",
  "3fffffffafefbfbfff3fbffffbef6f3fbfffbfffffff"]

/-- Packed bitset 47 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask47 : Nat := sunMask% [
  "g59/ag19/7ffeeffffag12/bg79/7fffeg28/bg14/7g30/7g13/eg26/bg303/eg11/eg47/bg17/eg17/bff",
  "fffag145/7eg46/3g20/eg14/bg87/bg28/bg59/7g26/7g17/3ff7g11/7ffbfffffffffbf7ff7g20/7ffff",
  "f7ff7g50/7ff7g17/bg14/7ff7g12/efffffff7ffffffff7g36/eg29/bg49/7g15/eg23/ef7fffeg17/eff",
  "ff7g111/eg13/efffffffffefffffff7g65/bbg28/bg18/bg26/efffff7g253/eg23/bg29/ag156/eg29/e",
  "g29/eg13/7ff6g11/eg83/bg23/eg177/7g40/3g11/77g59/eg43/bffffffeg10/7fffffffffeg17/efbg1",
  "3/"]

/-- Packed bitset 48 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask48 : Nat := sunMask% [
  "g59/bg28/ag12/bg47/eg35/eg26/efffffffffeffffeg46/eg29/bg19/afffag31/effffeffffffffeffe",
  "g12/efffeg51/efafbg10/beg142/eg11/eg11/eg53/eg17/bfffffag146/eg39/bg79/efffffffeg41/bb",
  "g14/eg13/efbg130/bg41/eg74/effeg34/eg66/bg35/eg29/eg29/eg17/eg36/eg29/eg49/efffefffeg1",
  "5/eg135/eg13/eg14/eg29/bg29/bg172/eg11/eg23/bg25/bfffag156/eg11/eg17/eg18/bffffbffffba",
  "g12/bffffeffffbfbfffefbffffbg18/eg23/eg53/efffffbg160/eg23/efffffeg29/eg68/efffffffffe",
  "g29/bfffbffffffeg18/efefffbfffffbfffffefeg15/"]

/-- Packed bitset 49 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask49 : Nat := sunMask% [
  "g76/bff7g21/bg79/7g32/bg14/7g30/7g40/bg14/bg11/7g23/7g185/bffffffbg35/bffffbg78/bg10/b",
  "g24/bfffffbg145/7g47/3g35/bg11/7g75/bg10/bfffffffff7fffffffbg158/7fffff7ff7g53/3g17/bf",
  "fbfffbg31/7ffffffff7g116/7g41/7g20/7fffff7g20/7g104/7g17/7g27/7g38/bg26/7g53/7g44/bg23",
  "2/bg260/7ff7g95/bg35/bffbffffffffbg153/7g40/3g116/bg17/3g17/3g25/"]

/-- Packed bitset 50 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask50 : Nat := sunMask% [
  "g47/bg11/bg16/bg24/bg76/bg20/bg29/bg53/bg17/bg14/bg326/bfffbg17/bg35/bfffffbfbffbg170/",
  "bg17/bg35/bg11/bg75/bg10/bg140/bg11/bffbg104/bg11/bffbg116/bg308/bbg16/bg222/bfbg17/bg",
  "98/bg359/bg38/bffffffffbg176/bg17/bg116/bg17/bg35/bfffffff"]

/-- Packed bitset 51 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask51 : Nat := sunMask% [
  "g14/efabg28/bbffffeg23/bfffffffffefbg12/bg18/eeeg26/eg18/eg43/effeffffffefeffeffeg21/a",
  "bffffbbfffbfefffffeffefffffffafffag14/bffbbg10/bfaaffffaaffbbg18/bfffafffffffeaeffffff",
  "fffefefaaaeefaaeffffeeeefefffffffeeffaaeg15/bg20/aefbbbffffbfbfffbefefbfffefeg127/aag1",
  "0/efffeeffffffeefffefeg10/aafffeg30/affffeebffbbbfffeabbfffbeffffebfffefffffffag11/bfe",
  "febbfffefffffffeffffeffffffafeffbg17/bg12/effffeafeffbbffffbbffffbefeffabfffefffffffaf",
  "efffffffffefefffaaffffeeffffeeefffffffffaaeg16/bg16/effffffaeg10/bg10/bfefffffffffag11",
  "/efefeeafffaaeffffeg14/efabfffffeg10/bbg10/bfafffffafffbfffffeabg11/bfefaffffffffbg11/",
  "bffbffbffbg42/bg22/bffffffbfbfffffffffbffffbfffffffffeg10/befbffbffbafffffeffeffeg11/e",
  "fffffeg25/bg12/effefbffffffeffeffefbffffffffeg14/effefffefffffffeffeefffffffeffeeffffe",
  "eg25/efffeg10/eeg16/efffffffeeg15/eeeffffeefffeeefffeffffffeefffffffffeg24/eefffeeefff",
  "ffffffeffffffeg17/ebg28/eeefffffffffeaeg19/bg13/efffffeag11/bffffffefbfffefag19/bfffbf",
  "bfffbg41/bg11/bfbfffffbfffbfbg15/bfbfffbfffffffafefffffffffafeg14/effefeeffffffafefeg3",
  "6/eaffffbg17/bbg11/eeg16/aaefaaeefffeg31/bffbg11/bfaafffeafefbbbfefeeg10/bbg12/bg16/ef",
  "fffaaffffffffefeeffffffbfffabg16/bg11/bfffffffbfefbg19/bfefag128/ag10/affffag12/eefffe",
  "ffffffaaffaaefffeg23/bfaafffefbffbbbfffeabffffbg18/afeg21/eeg38/bg13/eeffffbbffffbffff",
  "ffbffffefefbg134/bg10/ebffffeg10/eeffffefffffffbfffefffffefffffffbfffbg18/effffbg11/bg",
  "18/efefffffffffafefbaafeffaefffffefeffeffffffefeffeeffffeg22/bfffffffffefffbfeffabffff",
  "befefffbfefbfffffff"]

/-- Packed bitset 52 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask52 : Nat := sunMask% [
  "g47/bg38/eg14/bg47/eg18/eg43/efffffffffeffffeg43/effefffffffbg21/bg13/aeffffafffbg45/e",
  "ffeffffafffffffefffeg13/eg39/bg12/befefbg134/eg15/eg11/efeg51/eg17/bfffffeg26/eg15/eff",
  "ffeffffffbffffbg17/bg18/bfeg15/efeffag12/eg13/effffeffffeg17/bg35/eg58/ebfffag24/bg16/",
  "bbg18/afffffffffeebg45/bg65/bg53/bffffffeg62/effeffffffffeffeg13/eg50/eg30/eg10/eeg24/",
  "eg18/effffefffffeefffeg47/eg18/eg48/eg72/eg135/eg13/eg14/eg59/bg30/eeg16/beffafeffffeg",
  "48/aefffeafefbfffffeeg10/bbg34/eg11/efffffffbg21/bg21/efbg152/eg15/ag12/eefffeffffffbf",
  "fffbefffeg25/aefffeffffbbffffeebffffbg18/eg23/eg53/eeffffbg17/efeg164/efffffeg98/effeb",
  "fffffefffffeffffeg12/eg37/efffffeffebffffbefeg15/"]

/-- Packed bitset 53 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask53 : Nat := sunMask% [
  "g46/bfffffeg48/bg66/eg43/efffffffffeg29/bfffffbg12/effefffffffbfffbg17/bg19/eeg305/eg6",
  "2/ebg36/bfeffbbg11/eg11/bffffbg36/efeffffffffbbffffbefeffbg26/efffafffffefffffeg11/bg4",
  "3/eg51/bg28/bg47/bbg157/efffffffbfffffffffeg59/eg58/effeg17/eg41/eg55/eg53/eg17/eg102/",
  "eg18/eg149/eg17/efeg49/eg22/bg118/bbg34/eg11/eg11/bg17/bg21/eg165/bg17/eeg16/efffeg43/",
  "bg47/eg77/efefbg267/eg17/eg53/efffffeffbfffffbffeg15/"]

/-- Packed bitset 54 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask54 : Nat := sunMask% [
  "g47/bg28/bg24/bg47/eg77/eg25/bg11/eg35/bg14/bg77/eg12/eg38/eg14/bg163/efffeg13/ag57/bf",
  "ffffeg47/eg11/bg17/bg20/eg17/effbg31/efffffeg17/ag17/bg35/bg44/ag30/eg11/bg10/bg17/eeg",
  "37/bffbfffffbg74/bg14/bg20/bffbfffffbffffffeg17/efffffeg38/effefbffffffeffeffffbg26/eg",
  "32/eeg40/eeg43/efffffeg17/efffffffffeg170/eg31/bfffffbg53/bg35/bg36/efffffeg103/eefeff",
  "efffeg31/bg24/efffffefeeg46/eg11/eg222/bg17/efffffffafffaffffeg41/eefffffbg115/bffffff",
  "ffbg146/bg15/efffffefffffffbfffefffffefffffffbg75/bg17/eg11/efffffeg22/bfffffffffeffff",
  "feffefffffbffefffffffbfffffff"]

/-- Packed bitset 55 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask55 : Nat := sunMask% [
  "g16/bbg28/bbffffeg23/bg24/bg66/eg61/eg22/bg28/afffag14/bffbg11/bfffffffeg23/bfffag272/",
  "eg17/eg50/eg42/bg12/eg11/afeffbg17/bg20/eg14/bffeffbffffeg25/eeffffeeffffeg11/eag17/bg",
  "35/bg40/efffabg41/bg10/bfffffffefffffffffeg17/ag20/bfffffbg77/bg38/bffbffbbffffffffeg5",
  "9/effffbg12/efbg26/eg14/eg17/eg41/eg17/eg31/efffffeg11/eg41/eg78/beg52/bffffffefbfffff",
  "ag23/bg47/bg11/bg29/bfbfffbg41/efffffffefefeg37/eg59/eeg35/bg22/efefffffefeg47/effffff",
  "fffefeg29/bg21/eg23/efag157/eg17/efffeg41/eg131/bg146/bffffeg24/bg40/eg55/effbffffffff",
  "eg43/bfffffffffefffffeffffffffbffefffffefffffffff"]

/-- Packed bitset 56 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask56 : Nat := sunMask% [
  "g47/bg11/bg41/bg112/bffffffbffffbbfbffbg65/bffbg14/bg228/bg35/bg185/bg11/bfffffbg41/bg",
  "109/bg11/bg75/bg10/bfffffbg11/bg17/bg203/bg17/bffbfffbg316/bg47/bfffffbg83/bg17/bfffff",
  "fbg83/bg113/bfbg116/bbfbg14/bg20/bg359/bg203/bg116/bg17/bfffffbg11/bffffffbfffffbffffb",
  "fffffff"]

/-- Packed bitset 57 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask57 : Nat := sunMask% [
  "g47/bg53/bg127/bg71/bg14/bg228/bg35/bg355/bg11/bg75/bg10/bfffffbg29/bg203/bg20/bfffbg5",
  "63/bg113/bfbg116/bbg397/bg203/bg116/bg17/bg35/bfffffff"]

/-- Packed bitset 58 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask58 : Nat := sunMask% [
  "g47/bg53/bg124/bffbffbg68/bg14/bg450/bg59/bg109/bg11/bg75/bg10/bfffffbg29/bg203/bg20/b",
  "g567/bg115/bg515/bg203/bg134/bg35/bfffffff"]

/-- Packed bitset 59 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask59 : Nat := sunMask% [
  "g47/bg11/bg41/bg127/bg71/bg14/bg228/bg35/bg355/bg11/bg75/bg10/bfffffbg29/bg203/bg20/bg",
  "567/bg115/bg117/bg16/bg20/bg563/bg134/bg35/bfffffff"]

/-- Packed bitset 60 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask60 : Nat := sunMask% [
  "g47/bg11/bg41/bg124/bfffffbg68/bg14/bg450/bg11/bg47/bg109/bg87/bg10/bfffffbg29/bg203/b",
  "g20/bg374/bg108/bg83/bg113/bfbg117/bg16/bg20/bg563/bg134/bg35/bfffffff"]

/-- Packed bitset 61 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask61 : Nat := sunMask% [
  "ffffffafffefffffbbffffffefffffeg11/bffffbefefefbffffbg41/bg36/bbfffffeg22/efefffbffffb",
  "g41/bffffbbfbefbg20/bffbfffffffeeffeg13/afffeg12/bfbfffbg10/bbg28/bfbfffeg13/bffffffff",
  "fbbg79/bfffbffffffbbffbg133/eg18/eg20/eg26/effeg35/eg13/afffabffffbbffffbfffffffeg11/a",
  "feffbffffffbffffbfffffbffffffffefabffffffffeg14/bffefbbbfffag32/eg71/bg11/bg16/efffabg",
  "10/bg27/effffffffbfffffbffffffffefafffffffeg25/efag20/bfffffbg77/bg11/bg20/bffbffbffbf",
  "ffffeffffffeg14/bffeg41/effffbffffffefffffeg19/eg23/eg17/eg20/effeg35/eg32/eg47/eg56/a",
  "g33/efefffeffffffffbfffffbg10/eg20/bffffffefbfffffag13/bfffbbffffbbg24/bffffbg28/bbg23",
  "/bffffbfbfffbg13/afffeffffffbg24/afeg20/bg11/bffffffeg23/bg17/bffffbffffffbbffffeeffeg",
  "13/afefffefffffbffffbfbg11/eefefffffffefefffffeg37/bbfbffffffffbfffffffffefefffffffbg1",
  "8/bfffbfffffffeffafffffffffeg159/afffag19/efffefffffffbffffbefffefbffffbg17/bg23/bg10/",
  "eg13/bg11/bg78/bg10/bbg143/bffffbbffffefffffeg11/bfffffefffffbffffffbg22/eg41/affffbff",
  "ffbbbfffffefffefefefefffffffefefffffefeg21/efafffffffefefffffeffffffffbffefffbfefaffff",
  "fff"]

/-- Packed bitset 62 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask62 : Nat := sunMask% [
  "g47/bg53/bg119/bffffbbffffbg20/bg47/bg14/bg140/bfffbg305/bg59/bg109/bg44/bg42/bg10/bg3",
  "5/bg20/bfffffbg77/bg35/bffbffbg77/bg368/bfffffbg23/bg59/bg29/bg30/bg47/bg73/bg41/bg71/",
  "bffffffffbg38/bg14/bg380/bg155/bg47/bg75/bg58/bg24/bg10/bfffffff"]

/-- Packed bitset 63 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask63 : Nat := sunMask% [
  "g16/bbg29/bg53/bg119/bffffbbffffbg20/bffbg44/bg14/bg29/bg29/bbg79/bfffbg275/bg29/bg17/",
  "bg11/bg23/bfffffbg109/bg44/bg42/bg10/bg35/bg20/bfffffbg77/bg38/bffbg77/bg359/bffffffff",
  "bfffffbg23/bg59/bg29/bfffffbg24/bg47/bg11/bg103/bg123/bg10/bg536/bfffffbg117/bg58/bg24",
  "/bg10/bfffffff"]

/-- Packed bitset 64 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask64 : Nat := sunMask% [
  "g59/bg41/bg77/bg41/bffffbbffffbg68/bg14/bg29/bg420/bg11/bg47/bg109/bg81/bfffffbg10/bg3",
  "5/bg174/bg49/bg368/bfffffbg108/bg83/bg113/bfbg119/bg14/bg584/bg134/bg24/bg10/bfffffff"]

/-- Packed bitset 65 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask65 : Nat := sunMask% [
  "g16/bg30/bg90/bbg86/bbffffbg20/bg28/bg18/bg14/bg29/bg110/bg268/bffffbffffbbg24/bffffbg",
  "28/bbg28/bbbfffbg104/bg44/bg42/bg10/bg35/bg137/bffbfffffbg27/bg49/bg272/bg54/bg31/bfff",
  "fffffbfffffbg13/bfffbfffffbg25/bg33/bg29/bg30/bg24/bg22/bg11/bg48/bffffbg30/bg18/bg68/",
  "bffbg47/bfffbg10/bg289/bg11/bg239/bg23/bg83/bg10/bbg57/bg35/bfffffff"]

/-- Packed bitset 66 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask66 : Nat := sunMask% [
  "g12/bd9f99ac8f89ac9f9f8f9ffdaeafef9d8f89cf8f89g10/df9f8f898cff89ffffffcfdffdfddfddac8f",
  "89dccfcd9fff8f8cdffbbbbfbfffffffbbbfbbaaffebbbffbbffffffeeefefaaafabefafaffffffffbbfff",
  "faafafbbffbbg13/eefefaaafabaebfabbfafabaabfabdfdfdfffffff999f9f888f8faf9fbf8a8f8faaffa",
  "f888f8fef8f8ffffffff99f9f98cfff8fff9ffffffffccffff88fffa88f8faeafaf9f8f8f889f8g121/b99",
  "f9fffffff9b9fb9cccffda89f9b8aaf89aeafaf889fa9cfaf99fffffff99fd998af898afff9ffffffddfff",
  "dfcefcdb9bf999d9fb99f8ff9ffffffb9ff9fffffff99ff99aaffabf8ff99ffffffbaffaff8ff8fffff89f",
  "ffffff9ff999cffa9c8ffcfffffffcdfffdf8ffe9a8fff9ccffcd9fffd999ff9f9bdf9fffffff99bf99999",
  "fd9a89f998a8f89aaafff888ff9cf9ff9fffffffb9f9998ff89aaffabffffffcccffdf88fc9a8af898c8f8",
  "99f8f89889f8bb99fffffffffbbbfff8c9ffda8bffd8aaffdaaafff88fffdcf8ffdfffffff99ffd98fffd9",
  "8fffdffffffdccffdf88ffdb88ffd8c8ffd9f8ffdaabfff9fbf9fffffff999ff989ff89e99f9dffffffaba",
  "fafffffffcfcf89ffffffff9ff99f8f89f9ff89ffffffcddffdf9ffc9a98f8b8d8f8f9f9f9f899f9b999fd",
  "fffffff999fdf999fdfbbbffbffbfffbbffff99dffbdf9fdbfffffffd9fdbf99fdb9ffffbffffffdddffff",
  "9ffdbb99fdf9d9fdb9f9fdb999fdbfbbg11/9f99f8ff99f8bf99faaff9faafbff88f89ffcf89fffffff99f",
  "9df88f89f8g11/cfffdf88fcdf88feffc8f8fff8f8dff9f9fdddfdffffffffddfddfccfedfcffddfecfcdf",
  "eefefdccfcddfdfedfffffffddfdddccfcdfcffcdffffffdfcffdfccfcdfcdfeddccfcdffcfcffcdfefddd",
  "fdfffffffdfdfddcdcfcdeddfdfefdfcfefffefcdcfcddfcffdfffffffddfddffffffcfffcfffffffcdcff",
  "dffcfcfefffefedcfcddfcfcdcddfcff99fbffffffffddffdffcfa9f89ffffb9fb9faafaff88fa9ff8fe9f",
  "fffffff9ff9f88fa9f8ffa9fffffffcdffdf8ffe9f8afadff8fadffafabfa9fabg12/9f9f9f898f8faf9f9",
  "fcbff8fabafaf898f8fcf8f8ffffffff99f9f998f9f89ff8fffffffefeffff9cfcffd8f8fafafaf9fdf9fa",
  "99f8f9fbfdfffffffdfbfdb8fafcbbfbfdb8fffcbafffef8fafcfcfafcbffffffffbfdbbfffdb8fffcbfff",
  "fffcfefffffbfdbbfafcb8fafcb9fefcf8fbfcb9d9f9fffffff99ffd9ffffffa89f99ffffffaaafaf88ff8",
  "9cf8f8ffffffff99f99dccfcd89ffa9ffffffcdcffdfaafebffffff8c8f89ffffff889f8ff9ffbffffffff",
  "9dfbbeeefefecfffdaa8fa9aaafag20/bbfbbb88ff9g13/eefffffffffa88fa9ffffff9f8fa98c9fbbfbbf",
  "bfffffffb9ff9988af8fa9bf999aaf89aaafaf88afa9cfefcdfffffff9ffd998af8988ff89ffffffcdeffd",
  "f8ffc9a8af89ccefcdffff89aafffb99bf9fffffff99bfbd88bf8dffffffcabfcdfaafafeceffdefaf8dg1",
  "2/9faf8df8ff8dffffffddfffdffafcda8af8dffffffbfafaf88bf8fb99fbfffffffbbbfbfa88fafa89fbf",
  "bb9fbfaaafafaf8fafffafafffffffffdfffb88fffa8ffafffffffeccffff88fffa88fafac8fafbfffafb8",
  "9fbf9bffbfffffff9b9fb98affadaa9fb98acfa9ffffff9a8fa9cf8fa9fffffffb9fb99a9fa98affa9ffff",
  "ffcecffdfeffedeecfed9f9ff99f8fb9ffffff9bff9fffffff99ff998aff89f8ff999aff89aaffaf88ff89",
  "cfff99g10/9b98ffc98cff89ffffffcffffffcfff9a9ffc9g13/bffabfddfdffffffff99ffdf88f89f89f9",
  "bfe8fa9faafaff88f89ff8f89fffffffb9f99fc8f89f8ff8ffffffffecffdf98fc9faafabfccfcdff8fa9f",
  "89ffb"]

/-- Packed bitset 67 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask67 : Nat := sunMask% [
  "g12/bd9f99ac8f89ac9f9f8f9ffdaeafef9d8f89cf8f89g10/df9f8f898cff89ffffffcfdffdfddfddac8f",
  "89dccfcd9fff8f8cdffbbbbfbfffffffbbbfbbaaffebbbffbbffffffeeefefaaafabefafaffffffffbbfff",
  "baafafbbffbbg13/eefefaaafabaebfabbfafabaabfabdfdfdfffffff999f9f888f8faf9fbf8a8f8faaffa",
  "f888f8fef8f8ffffffff99f9f98cfff8fff9ffffffffccffff88fffa88f8faeafaf9f8f8f889f8g121/b99",
  "f9fffffff9b9fb9cccffda89f9b8aaf89aaafaf889fa9cfaf99fffffff99fd998af898afff9ffffffddfff",
  "dfcefcdb9bf999d9fb99f8ff9ffffffb9ff9fffffff99ff99aaffabf8ff99ffffffbaffaff8ff8fffff89f",
  "ffffff9ff999cffa988ffcfffffffcdfffdf8ffe9a8fff9ccffcd9fffd999ff9f9bdf9fffffff99bf99999",
  "fd9a89f998a8f89aaafff888ff9cf9ff9fffffffb9f9998ff89aaffabffffffcccffdf88fc9a8af898c8f8",
  "99f8f89889f8bb99fffffffffbbbfff889ffda8bffd8aaffdaaafff88fffdcf8ffdfffffff99ffd98fffd9",
  "8fffdffffffdccffdf88ffdb88ffd8c8ffd9f8ffdaabfff9fbf9fffffff999ff989ff89a99f9dffffffaba",
  "fafffffffcfcf89ffffffff9ff99f8f89f9ff89ffffffcddffdf9ffc9a98f8b8d8f8f9f9f9f899f9b999fd",
  "fffffff999fdf999fdfbbbffbbfbfffbbffff99dffbdf9fdbfffffff99fdbf99fdb9ffffbffffffdddffff",
  "9ffdbb99fdf9d9fdb9f9fdb999fdbfbbg11/9f99f8ff99f8bf99faaff9faafbff88f89ffcf89fffffff99f",
  "9df88f89f8g11/cfffdf88fcdf88feffc8f8fff8f8dff9f9fdddfdffffffffddfddfccfedfcffddfecfcdf",
  "eefefdccfcddfdfedfffffffddfdddccfcdfcffcdffffffdfcffdfccfcdfcdfeddccfcdffcfcffcdfefddd",
  "fdfffffffdfdfddcdcfcdeddfdfefdfcfefffefcdcfcddfcffdfffffffddfddffffffcfffcfffffffcdcff",
  "dffcfcfefffefedcfcddfcfcdcddfcff99fbffffffffddffdffcfa9f89ffffb9fb9faafaff88fa9ff8fe9f",
  "fffffff9ff9f88fa9f8ffa9fffffffcdffdf8ffe9f8afadff8fadffafabfa9fabg12/9f9f9f898f8faf9f9",
  "f8bff8fabafaf898f8fcf8f8ffffffff99f9f998f9f89ff8fffffffefeffff9cfcffd8f8fafafaf9fdf9fa",
  "99f8f9fbfdfffffff9fbfdb8fafcbbfbfdb8fffcbafffef8fafcfcfafcbffffffffbfdbbfffdb8fffcbfff",
  "fffcfefffffbfdbbfafcb8fafcb9fefcf8fbfcb999f9fffffff99ffd9ffffffa89f99ffffffaaafaf88ff8",
  "9cf8f8ffffffff99f99dccfcd89ffa9ffffffcdcffdfaafebffffff8c8f89ffffff889f8ff9ffbffffffff",
  "9dfbbeeefefecfffdaa8fa9aaafag20/bbfbbb88ff9g13/eefffffffffa88fa9ffffff9f8fa98c9fbbfbbf",
  "bfffffffb9ff9988af8fa9bf999aaf89aaafaf88afa9cfefcdfffffff9ffd998af8988ff89ffffffcdeffd",
  "f8ffc9a8af89ccefcdffff89aafffb99bf9fffffff99bfbd88bf8dffffff8abfcdfaafafeceffdefaf8dg1",
  "2/9faf8df8ff8dffffffddfffdffafcda8af8dffffffbfafaf88bf8fb99fbfffffffbbbfbfa88fafa89fbf",
  "bb9fbfaaafafaf8fafffafafffffffffdfffb88fffa8ffafffffffeccffff88fffa88fafac8fafbfffafb8",
  "9fbf9bffbfffffff9b9fb98affadaa9fb98acfa9ffffff9a8fa9cf8fa9fffffffb9fb99a9fa98affa9ffff",
  "ffcecffdfeffedeecfed9f9ff99f8fb9ffffff9bff9fffffff99ff998aff89f8ff999aff89aaffaf88ff89",
  "cfff99g10/9b98ffc98cff89ffffffcffffffcfff9a9ffc9g13/bffabfddfdffffffff99ffdf88f89f89f9",
  "bfa8fa9faafaff88f89ff8f89fffffffb9f99fc8f89f8ff8ffffffffecffdf98fc9faafabfccfcdff8fa9f",
  "89ffb"]

/-- Packed bitset 68 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask68 : Nat := sunMask% [
  "g14/bfbbfeefaffeffffffbg11/afafffffeg20/effabg19/effebg10/efffffffbbbg21/bbg16/aaafabe",
  "fffeg39/efeffaefebfebfbbffffefaabg15/bbbfffaaafafaffffffaag28/bffbg20/eefffffffffefefe",
  "ffeafbfffffefaabg243/bbg23/afffbg22/eg31/effffffbffebeefffffeg10/bbfffffbg11/bbffbfbbf",
  "fbfbfffbfaafebfffffffaaffbg13/bbg10/effebfffffffeeffffbfffbfffffbfeaffbffffefffffffffb",
  "g10/bbfffefbfffefffffebg11/bffffefeg11/bg23/eg10/beg33/bbfffbabfffbebg26/eg23/abffffff",
  "efffffffffebabg17/bffffbbbfffffffffbbbfffbbffffbbffffffbfffffffffbbg18/bg28/bffffbbfff",
  "fffbfffffffffbbbfffffbg11/bfbbfaffbbfafffbfafffbg37/eg18/effffaeg17/bg34/effeffffffffe",
  "ffefffffeg20/effeg17/effeffeffeffffffffeffeg28/efffffefffefffffffefffefffeg25/efffffff",
  "efffffffefffffffefffeg16/bbg17/efabfafffffbbfbbfffffffaafafffefefffffffffbg10/effabfff",
  "ffffeg11/affefffafbfffffeffag16/bfbfbfbfbfbfbfffffffffbfffffffbfbg17/bfbg11/bg27/bfbff",
  "fffffbfbfffffbg11/bffbffbffffffffbefffebffffffefafeg15/bg13/ebffffffefffffffbffbffffff",
  "ffbffbffffffefffffffbg21/bbfffbg31/bg15/bg13/bbffbffffffffbffbg32/efefffffffffefabg28/",
  "bg21/eg13/ebg10/effffffffbbfffffffffbbffbbbbafafabfffbfbafabffffffbaafabffffeffffffffb",
  "g14/bbffffffefeffffbffebafefebfeeg15/bg11/bfffbffaffafffffffeag10/eeefffefefeg20/effag",
  "19/aaefeg11/efaaffffbbbfffffffffbfffffaabfffaafffffbbfbg38/effbfffffffeeeffffbbfffebef",
  "effeafbffffffffabg123/bbg10/bbfffbaafffbfafffbfbfffbffffffaaffffeg24/efffbffffffeg11/a",
  "ffffbg13/bg17/bbffffaeffbfafffffeefbbfffffffeffbfffeg22/effbffffffffeeffffbaffbfaeffbf",
  "eeg10/bbfff"]

/-- Packed bitset 69 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask69 : Nat := sunMask% [
  "g16/bfffffeg23/bfffffeg48/bg110/efeg37/bbg17/eg29/bffbg20/eg275/bg89/bffebg41/bg17/bg5",
  "0/effffffffbfffffbffeffbg227/bbg36/bg77/bfffffbg38/bbg17/bg56/effffbg282/eg22/eg41/eg1",
  "8/eg27/bfffbg47/bg41/bg30/bg17/bg10/eg60/bg73/bg29/bg15/bg34/eg41/bg21/eg165/bfffbffef",
  "feffffffffeg11/effffffffeg43/bbg34/bg91/efbg134/bg11/bfffffeg15/bfffffffag57/bg31/bfff",
  "ffeeg10/eeffbfffffffeg41/eeffffbeffbfbfffbffeg15/"]

/-- Packed bitset 70 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask70 : Nat := sunMask% [
  "g16/bffeg26/bfffffeg47/ebg19/bbg21/bbg16/beffag45/efeffaffebffbfbfffffffbabg15/bbbffff",
  "eefffbfffffffag28/bffbg20/eeg11/efefffbfbfffffffbabg244/bg23/bg65/bfffbfeg16/bbfffffbg",
  "11/bbg17/bffbfffffffeg17/bg23/eeffffbfffbfffffbffbffbg14/bg11/bg117/bg82/bg25/bg10/bbb",
  "g10/bg16/bg48/bg24/bfffffbg22/bfffffffffbg62/eg187/eg53/eg39/eg11/bg10/effafffefeg32/e",
  "g11/affffffbfbg37/bg39/bg39/bfbfffffffffbfffffbg43/eg45/bffbffffffffbffbg14/bg58/bg29/",
  "bbg14/bg32/eg65/eg14/bg31/bffbg15/bffbg10/ag14/bg24/effffbffebffffeg31/bfffbffeg32/eg4",
  "4/affeg13/baffffffbfffffffffbg11/bfffffffbg53/efffffbg23/bg124/bg17/efffffbfffffffffbf",
  "fffffbg72/bg17/bbffffeeg14/bg14/eg40/baffbfefffbg18/"]

/-- Packed bitset 71 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask71 : Nat := sunMask% [
  "g16/bbg28/bfffffeg23/abg23/bg18/bbg46/eg48/bfffbffffbbg25/bg47/bffbg41/bg347/eg42/bg26",
  "/effbg29/bffffffffeffffffffbfffffbfffffbffffeg25/eg11/eg12/bg53/bg40/effffbg52/affffff",
  "fefffffffffebg25/bg11/bfffffbg77/bg38/bffbffbbg73/bg56/eg17/eg20/effeg17/eg17/eg37/eg1",
  "1/eg41/eg78/befafffeg25/ag20/bffffffffbfffffeg23/bg25/bg21/bg11/bg29/bg30/bg16/effffff",
  "fefefeg29/ebffffffeg22/bg73/bg15/bg62/efefffffffffefeg29/bg21/eg25/eg146/affafffffffeg",
  "17/efffeg20/effag20/bg14/efffffffbg17/bg87/bg133/bbg11/bffffabg22/bbffffeg35/eg48/bfff",
  "ffaeffbffffffffeg17/eg25/bfffffffffefffffeffbfffffbg18/"]

/-- Packed bitset 72 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask72 : Nat := sunMask% [
  "g16/bg29/bg73/bfbg39/bfffbbeg52/bffbfbbg26/bfffafag11/eg31/bg21/eg17/bfbg337/effffffff",
  "feg39/bfffffbg11/eg29/bg13/efffffffffeffffffffbfffffbffbffbffffefffffffffbg11/bfffefbf",
  "ffffffffeg17/eg13/bg152/bg24/bg17/bg23/bg19/bg59/bg11/bg139/eg11/eg29/eg35/eg37/efffeg",
  "11/eg29/efffffffeg81/afffeg11/bg41/bfbfffffeg49/bg19/bfbg39/bfbg15/bg17/bfffffffffefff",
  "eg11/eg15/bg13/efffffffefffffffbffbffffffffbffbg14/bg89/bg47/eg65/eg25/eg23/bfffbg65/e",
  "g14/bg18/bg29/eg17/eg63/efffffffbfbg15/ag67/efffffbg147/bg17/ag23/bfffffeg35/eg49/bfff",
  "ffeg29/eg41/effbfffffbg18/"]

/-- Packed bitset 73 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask73 : Nat := sunMask% [
  "g14/bfbfefefffffbfffffbg13/bfffffeg17/eg26/ebfabffffefffffffeefffbfbbg22/bg20/bbeg18/a",
  "afeg20/eefeffffffffeffbbffffefeabfbg15/bfbfcfafffffbfffdfbg15/efafcfffffffffbf9ffeeg16",
  "/eeffffefffffeefcffeffafdfffffcebf9g242/bg23/bfff9g22/ebfffffffbff9ffeffefdfffdfffffff",
  "effffffeffeffefffdfeffcfffffdddbff9ffbg11/bbfffffbffffffff9fffff9g14/bg11/bfdffaffeffe",
  "ffeffffffffeeffffbffc9faffebfeffcfffffcfffffffffbg11/bfffcfbfffffbg20/dcfbg26/dg17/dff",
  "bfffffffffdffffdffbg16/bg11/bfffdg22/dbg22/ddg13/bffd9fbff9fffff9g12/bg14/bfdfdfbfffff",
  "bg15/dfffffdfbg17/bfffdg21/dfffbfdfffffdfdfffdfffbfdfffbg22/bfff9fffff9g11/dffeffbg13/",
  "aag16/eg12/affffeg58/dfffdddg15/dffeefeffeffcdg13/eefddfeffedfeffcfffffeffeg20/dfcfeg2",
  "1/dfffdddg15/dfffffffcfffcfffffffefffffffeg13/dfdfffffcfffdg26/bbfffffbff9g10/b9ffafef",
  "ffffffffbg10/efffdfffffffefffffeffffffaffdffffafffffefffbfbbg26/bfffdg11/dfff9g15/bf9f",
  "fbbfffeg25/afffffffbfffffffffbfffffbg15/dfbfffffbffbdg11/dfffdg15/bfdfffffffcfffcfffff",
  "ffefefffffbffbg10/cbdfffcfcfffffffbg45/cfbfcffffffffbbfdffeffefcffffdg13/bbffbfffffffe",
  "ffebffffffeabfdg21/effffffffdg38/ag17/eg11/bfa9g10/efdfbfbbg13/bffbffffffffbbfffffbff9",
  "g11/dg13/bffdffbbffffeffcdffffffffeffffbffddffffa9feffefffffddfefffbg13/bffbfcg11/dfff",
  "fdg11/defffcg20/effddg19/aff8g11/efffffffffbg15/efafffffbfffffbg17/afeg19/efffefffffff",
  "ffefffffag19/efffbg19/bffffffffbbg19/bfffafeg14/abfefefffeffffffffeeffffeffefffefeg37/",
  "cg10/bdffffbg10/9fcffffbg10/bffeffffceffdfffffffeffffffeg26/bg121/"]

/-- Packed bitset 74 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask74 : Nat := sunMask% [
  "g16/bg29/bg23/eg26/effag153/bg11/bfffffbg17/afeg14/eeg16/eeg13/effeffbffffffffebg244/b",
  "g23/bg71/eg17/bfffffbg33/bg14/bg16/effeg14/efffffbfffbfbfffbfeg18/bg11/bg11/bg23/bg82/",
  "bg11/bg69/bfbffbg18/bg14/bg11/bg23/bg65/bfffffbg22/bfffffffffbg32/eg29/eg233/eg62/bg10",
  "/bfffefeg32/eg20/bg12/bg46/bg51/eg23/bg89/bffbg26/bg47/bg40/bbg14/bg80/eg17/eg13/ag32/",
  "bffbffffffffbbfffffbffbg50/effffbffffffffabfeg32/bg35/eg44/affag21/bg23/bfffffbg53/eff",
  "fffag23/bg158/bg31/eg172/"]

/-- Packed bitset 75 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask75 : Nat := sunMask% [
  "g16/bg53/eg29/ag153/bg11/bg23/bg55/bfffffffdfff9g311/eg47/bg36/bg14/bg19/eg23/ebfffffb",
  "g10/dg54/dcg59/dffffdg82/dg18/bg10/bg12/bg14/bg27/dfffffdfbg17/bg31/dg15/bg38/bg11/dg1",
  "40/efeg21/efffffffeg35/dg31/dg23/dfffdfffffffefffffffeg13/dfffffffcfffdg51/eg55/eg39/b",
  "fffdg15/dg21/bg29/eg51/dg11/dfffdg25/dfffdg29/efdfffdg55/dfbg21/dg33/eg81/ag17/eg13/ag",
  "13/dfbfbg137/bg30/deg97/bfffffbg17/eg35/efffffag23/bg153/dffffbg12/cg35/eg33/bg121/"]

/-- Packed bitset 76 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask76 : Nat := sunMask% [
  "g70/eg97/eg19/eg45/eg435/eg13/efffffffffeg95/efffffeg35/eg25/eg29/eg499/efeg41/eg79/ef",
  "ffefffffffeg85/eg61/eg79/eg119/efffefffffffeg105/efeg41/eg25/eg47/eg17/eg25/eg145/eg29",
  "/eg63/eg25/efeg29/eg21/efffefffffffffefffffeg165/eg29/eg23/eg11/eg155/"]

/-- Packed bitset 77 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask77 : Nat := sunMask% [
  "g70/eg283/dfffdg311/eg13/efffffffffeg11/eg83/eg35/cfffffcg54/dcg147/dg29/dg55/dfffffdg",
  "23/dg27/dg17/dg48/dffeg116/dg20/eg32/dg188/eg50/dffffefffffeg37/dg15/dg103/dg11/dfffdg",
  "37/efeg19/efffffcg55/dg23/dg33/eg99/eg25/efdg172/deg27/dg23/dg11/eg57/eg35/efffffeg19/",
  "eg57/eg19/eg15/efffffffeg55/dg17/cg23/dg11/eg155/"]

/-- Packed bitset 78 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask78 : Nat := sunMask% [
  "g16/bbfeg10/efffffffefefffffefefeg50/bffffffbfffafffffffbbffbg14/afffbg13/eefffeeffffe",
  "g12/bfffffeeg28/bfffbfffffbbfffbbg19/bffbffeeg16/affag20/bffbffeefffffffbfffffffffeg23",
  "/eg286/efffffeg28/eeg10/eg36/bffbffffffffbffbbfbfffbffffffffefeffaeffffeg20/bbfffffffe",
  "ffabffffffffeffffffffbfbfffbfffffbffffabfffffffbg11/bfffffeg10/eg11/eeffffeg12/bfffffe",
  "g29/bg44/bbg16/afffffffffeg14/bffefffffffafffffffefffffffffebg16/bfffffffbg107/bg30/af",
  "ffbffffffffeffffaffbfffffffffeg22/eg23/bg12/eg28/eeg11/efeffeefeg32/effefffffffffeffff",
  "fffeg15/efeg37/eg11/eg29/eg11/eg72/befafffffefffeg14/bffefffffffabg19/bg14/abg22/bg23/",
  "bg23/bg11/bg31/bfffbfffffffbg16/bffefffffffffefffefffffefeg22/bg11/bffffffeg10/bg11/bg",
  "12/bg41/eeg17/bfffbfeefffefffebffffffffefffffefeg26/bg11/bfffffeeg11/efeffaffbg20/bffb",
  "bfeeg17/eg65/efeffeg34/eeffefffffffefeg33/bbffbg14/affbfffffffefffeg13/efeg17/effffeff",
  "bg17/eg15/efefffffffbg21/bg14/bg38/bg31/bfffbg127/bg71/eg11/eg48/bfffffaeffbffffffffef",
  "effaefafffffefffeg16/eeffffeffafffffffffefffffefebfffffbffffffffefabffffff"]

/-- Packed bitset 79 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask79 : Nat := sunMask% [
  "g50/eg61/eg55/eg583/eg43/efffffffffeg25/eg37/eg11/eg153/efffffffefffffffffeg177/eg17/e",
  "g59/eg43/eg41/eg17/eg17/eg37/eg11/eg41/eg81/efffeg25/eg35/eg161/efffffffeg41/eg111/eff",
  "fffffffefffffefeg45/eg11/efeg51/eg65/efeg49/efeg63/efffeg13/eg45/eg17/eg331/eg55/eg11/",
  "eg17/eg35/efffffeg17/efffffffff"]

/-- Packed bitset 80 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask80 : Nat := sunMask% [
  "g30/eg15/efeg63/eg49/efffffeg515/eg67/eg43/efffffffffeg25/eg37/eg17/eg147/eg17/eg177/e",
  "g17/eg103/eg59/eg17/eg37/eg11/eg41/eg81/efffeg25/eg35/eg157/efffefffffffeg41/eg111/eff",
  "fffffffefffffefeg45/eg65/eg117/efeg63/eg17/eg63/eg331/eg55/eg71/eg27/"]

/-- Packed bitset 81 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask81 : Nat := sunMask% [
  "g30/efffffffffefffffffefeg61/eg26/eg17/eefffffffffeg468/efffffeg108/effffefffffeg32/eg",
  "35/eg26/eg23/eg116/efffffffffeg25/efffffffefffffffffeg164/eg12/eg17/eg59/eg28/eg14/eff",
  "effeg53/eg17/eg173/efffeg25/eg35/eg147/efffffffffefffffffffefeg41/eg77/eeg32/eg15/efeg",
  "45/eg13/eg169/eg54/eg10/eg17/eg45/eg17/eg331/eg54/eeg11/efeffeeg34/effeg15/efeg15/efef",
  "ffffff"]

/-- Packed bitset 82 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask82 : Nat := sunMask% [
  "g48/eg63/eg55/eg19/eg607/efffffffffeg25/eg55/eg147/eg17/eg195/eg155/eg203/eg17/effffff",
  "feg35/eg147/eg63/eg103/efffffffefffffffffefffffefeg93/eg17/eg201/eg45/eg17/eg331/eg55/",
  "eg47/eg23/eg27/"]

/-- Packed bitset 83 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask83 : Nat := sunMask% [
  "g48/eg19/efeg13/eg27/eg55/eg19/eg495/eg105/efffffefffffffffefffffeg13/efffffefffffeg49",
  "/eg141/efffffeg17/eg195/eg155/eg19/efffffeg177/eg25/eg29/efffffefffffeg205/efeg19/efff",
  "ffeg79/efffefffffffffefffffefeg11/eg33/eg47/eg17/eg201/eg21/eg41/eg177/eg35/eg105/eg11",
  "/eg55/eg29/eg17/eg23/eg27/"]

/-- Packed bitset 84 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask84 : Nat := sunMask% [
  "g168/eg515/eg111/eg35/eg55/eg361/eg359/eg25/eg35/efffffeg205/eg27/eg79/efffeg17/eg45/e",
  "g65/eg201/eg63/eg319/eg11/eg55/eg71/eg27/"]

/-- Packed bitset 85 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask85 : Nat := sunMask% [
  "g68/efeg97/eg19/eg495/eg105/efffffeg35/eg55/eg361/eg359/eg25/eg35/efffffeg205/efeg25/e",
  "g79/eg67/eg65/eg201/eg63/eg177/eg35/eg105/eg11/eg155/"]

/-- Packed bitset 86 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask86 : Nat := sunMask% [
  "g68/eg15/eg27/eg55/eg19/eg607/eg35/eg55/eg147/eg213/eg155/eg203/eg25/eg35/efffffeg205/",
  "eg27/eg83/eg17/eg45/eg47/eg17/eg201/eg63/eg331/eg55/eg47/eg23/eg27/"]

/-- Packed bitset 87 in the quad geo5r02pos z certificate. -/
noncomputable def certificateQuadGeo5R02PosZMask87 : Nat := sunMask% [
  "g68/eg15/eg27/eg55/eg627/eg35/eg55/eg361/eg359/eg25/eg35/efffffeg205/eg27/eg79/eg67/eg",
  "47/eg17/eg201/eg63/eg177/eg35/eg105/eg11/eg155/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R02PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R02PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R02PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R02PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R02PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R02PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R02PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R02PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R02PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R02PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R02PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R02PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R02PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R02PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R02PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R02PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R02PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R02PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R02PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R02PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R02PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R02PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R02PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R02PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R02PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R02PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R02PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R02PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R02PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R02PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R02PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R02PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R02PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R02PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R02PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R02PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R02PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R02PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R02PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R02PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R02PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R02PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R02PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R02PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R02PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R02PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R02PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R02PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R02PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R02PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R02PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R02PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R02PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R02PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R02PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R02PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R02PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R02PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R02PosZMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R02PosZMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R02PosZMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R02PosZMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R02PosZMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R02PosZMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R02PosZMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R02PosZMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R02PosZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R02PosZMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R02PosZMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R02PosZMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R02PosZMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R02PosZMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R02PosZMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R02PosZMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R02PosZMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R02PosZMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R02PosZMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R02PosZMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R02PosZMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R02PosZMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R02PosZMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R02PosZMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R02PosZMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R02PosZMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R02PosZMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R02PosZMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R02PosZMask86
private noncomputable def m84 : Nat := certificateQuadGeo5R02PosZMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [32763, 35, 214869, 26133, 68819, 63878, 131354, 7353, 7371, 18471, 88334, 78676, 26185, 109095,
    64049, 139720, 30261, 141821, 7448, 100484, 100564, 29701, 35989, 27216, 190406, 105859,
    78354, 24512, 181451, 150251, 339, 35937, 232904, 74687, 7627, 134218, 506, 214263, 616,
    92411, 19054, 100238, 7982, 43694, 144886, 159849, 54105, 36162, 144099, 203713, 155451, 8376,
    79041, 35590, 190256, 79078, 169078, 27769, 151052, 36305, 64908, 211381, 46912, 77063,
    107790, 73599, 192653, 69080, 24588, 19744, 1180, 69202, 135220, 924, 211333, 211525, 43849,
    54814, 8441, 24625, 94850, 43999, 113720, 33647, 19296, 75080, 44003, 64727, 64756, 20260,
    70965, 181069, 107700, 131430, 94321, 1345, 34112, 79138, 150737, 76256, 71918, 180342, 19780,
    235525, 192737, 2074, 128088, 135800, 195506, 182321, 49943, 140638, 71951, 223135, 55086,
    211836, 140442, 161533, 71163, 34298, 9131, 19979, 206713, 36955, 1883, 121993, 240723,
    135866, 26781, 145125, 75053, 44093, 106698, 248021, 28162, 80629, 71127, 48004, 8176, 27550,
    96113, 19867, 77195, 76301, 65164, 214410, 131904, 56647, 168372, 36699, 3276, 109924, 1900,
    36992, 49172, 142631, 41433, 135908, 48757, 42888, 107824, 204713, 92591, 216568, 9827, 11935,
    37098, 184301, 101661, 225585, 89254, 50594, 49389, 120881, 56892, 89912, 122525, 145197,
    11124, 111370, 57859, 50289, 28672, 210015, 95154, 181207, 20823, 100314, 90092, 11372, 10393,
    206826, 211040, 129042, 10457, 69942, 79773, 203746, 253821, 20631, 42558, 206879, 145322,
    233717, 28025, 233641, 50665, 129189, 194846, 102768, 193649, 57951, 28653, 95104, 118566,
    152096, 89367, 66759, 127790, 98814, 37245, 10328, 232965, 3497, 161701, 95250, 72623, 49716,
    46106, 58145, 72224, 149671, 102383, 136087, 58185, 94433, 43262, 190315, 2828, 246354,
    193713, 235540, 102475, 42920, 240775, 34722, 142957, 11738, 107066, 72807, 2970, 107095,
    11833, 131791, 72390, 200707, 49339, 12881, 21520, 201028, 173197, 194899, 92896, 89293,
    50155, 37168, 89961, 96347, 100128, 145792, 161652, 169431, 140244, 49596, 228615, 49613,
    49646, 87241, 3526, 156809, 111439, 12428, 106934, 219833, 89644, 215673, 129291, 76613,
    34391, 113335, 12825, 136313, 101933, 75407, 77817, 95428, 201126, 170145, 250213, 250233,
    215982, 115017, 268651, 250250, 268669, 207194, 181800, 268685, 115132, 263743, 59151, 97295,
    115327, 59305, 250287, 250303, 150788, 268689, 250307, 197773, 268715, 250326, 254881, 137049,
    212902, 217032, 211721, 205463, 137096, 250361, 250371, 129723, 250385, 260280, 229945,
    250403, 250426, 30090, 123138, 228650, 184984, 215820, 13824, 38506, 236028, 28996, 129894,
    155374, 268721, 5008, 201778, 250480, 172994, 173301, 262919, 123523, 91303, 91339, 170731,
    172217, 191414, 146630, 153578, 208470, 252791, 234309, 133544, 113050, 134837, 194867,
    226335, 116689, 70367, 234441, 247503, 116768, 214655, 193845, 268737, 61671, 232189, 147658,
    235244, 147698, 52403, 39814, 250634, 256788, 43339, 158727, 132483, 138257, 247094, 124703,
    179063, 250662, 39977, 126593, 250713, 104574, 268763, 110486, 239320, 238469, 268781, 251644,
    219821, 250069, 126470, 186669, 265944, 250805, 159046, 105076, 268796, 138941, 211701,
    213753, 209126, 91379, 250828, 188672, 153877, 17002, 198097, 234736, 153969, 250851, 162992,
    125243, 265634, 263684, 193550, 163050, 148421, 263200, 261795, 257146, 29508, 197093, 179510,
    268800, 209321, 93579, 40517, 45288, 268818, 17360, 83230, 228287]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [139128, 83281, 268845, 125369, 161118, 125376, 235427, 250895, 35216, 243953, 218053, 249088,
    226454, 248835, 108945, 105436, 261892, 108962, 263288, 17664, 209477, 182841, 250917, 240580]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 181195, 78320, 35451, 47261, 43529, 139745, 35926, 53811, 31147, 105834, 236, 134873, 64295,
    176231, 18485, 63818, 134336, 68804, 18449, 259759, 128596, 33190, 35477, 46490, 197447,
    18649, 249, 210835, 24007, 199263, 24503, 78804, 360, 71504, 85573, 8046, 36378, 31391, 24255,
    172721, 53921, 106061, 149259, 94689, 88733, 36030, 33294, 199539, 64656, 27713, 71786, 31202,
    28087, 77075, 45766, 403, 296, 27522, 193412, 206438, 160572, 106197, 71813, 119842, 24406,
    155332, 220478, 64747, 21213, 77026, 1323, 92497, 71724, 64624, 55052, 233692, 19891, 176791,
    134805, 49012, 141889, 9675, 90023, 164414, 107001, 11465, 180637, 1960, 7668, 64891, 24992,
    54946, 109859, 44108, 8960, 28307, 89021, 131853, 55089, 3001, 211417, 9418, 206695, 111708,
    34286, 72026, 135531, 56106, 31850, 12011, 122484, 102055, 220498, 25317, 168980, 168580,
    30624, 177069, 169697, 216586, 215160, 233348, 136064, 215047, 4143, 50466, 176938, 250141,
    122547, 110864, 136588, 220132, 3652, 95289, 113150, 58837, 129475, 13160, 207116, 119672,
    184727, 233931, 168997, 268848, 256155, 80927, 262105, 207343, 137026, 211279, 229960, 38461,
    235932, 99995, 184992, 103938, 124432, 208540, 61611, 227820, 104359, 208688, 6623, 104451,
    39895, 240456, 180946, 268872]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 63803, 7567, 42394, 18526, 29677, 47232, 29645, 206460, 181412, 30351, 54290, 183700,
    135154, 79329, 78447, 36493, 248012, 44079, 102357, 4745]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [42394, 47232, 29677, 7567, 68777, 154553, 18526, 88017, 64095, 76493, 88780, 41207, 18953,
    29645, 43596, 69578, 155622, 210524, 70731, 189140, 26709, 54290, 135154, 1990, 78447, 36493,
    132979, 113367, 235257, 176811, 44079, 163902, 72667, 183074, 241150, 196072, 4745, 268895,
    112675]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 63803, 188512, 42394, 73532, 29677, 181412, 43596, 18526, 76493, 7567, 36358, 216078,
    248012, 114185, 34634, 102357, 4745]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [63803, 68777, 61, 47232, 73532, 188512, 92512, 216046, 23930, 76493, 210524, 43889, 43596,
    64095, 135154, 66230, 132979, 155622, 102357, 95974, 7652, 45468, 79329, 86000, 176811, 3298,
    183656]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 181195, 210829, 27179, 23930, 68777, 47261, 66, 53761, 47232, 35926, 63818, 150233, 31147,
    204517, 249, 18485, 41207, 45766, 64295, 43596, 210524, 64095, 46490, 71504, 35477, 43889,
    403, 210835, 76493, 24007, 255986, 360, 7652, 197447, 24255, 107688, 100554, 71786, 88017,
    135154, 203653, 53921, 64624, 47694, 27713, 206438, 108257, 216046, 28307, 64660, 188270,
    85213, 66230, 184162, 176783, 70731, 64747, 24992, 30800, 1281, 47971, 48357, 128683, 211008,
    235448, 36611, 206695, 165498, 120614, 152222, 155622, 12152, 21698, 233348, 102357, 21184,
    89140, 54006, 109859, 109126, 155332, 49012, 34286, 176811, 197613, 32887, 56106, 219047,
    66503, 25271, 10956, 12011, 127116, 198885, 110030, 155641, 168980, 3298, 95091, 3957, 154788,
    65910, 216586, 215162, 74535, 50455, 144349, 58082, 172141, 110864, 212203, 72667, 142896,
    57203, 129475, 226070, 207116, 115087, 205452, 129615, 223794, 257058, 183074, 207343, 25738,
    235932, 268895, 103938, 241577, 147313, 265790, 104283, 107311, 268901, 252802, 208688, 32364,
    6568, 104451, 227919, 224808, 256808, 268926, 197998, 117086]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [42394, 43529, 29645, 35451, 236, 139745, 18953, 23988, 160572, 36378, 199263, 172721, 46826,
    24503, 154553, 42849, 26709, 200268, 204387, 135776, 250953, 36932, 31391, 189140, 1323,
    199539, 28087, 1990, 78447, 180479, 150757, 109705, 169697, 4143, 136588, 210070, 58905,
    225838, 241150, 196072, 99995, 31041, 104359, 6623, 251598]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [42394, 53881, 29645, 23899, 100436, 24956, 18953, 24082, 23988, 231215, 204497, 18805, 154553,
    199263, 24503, 200268, 68857, 36030, 42849, 26709, 88560, 112822, 172721, 126881, 31391,
    29739, 189140, 171449, 1323, 199539, 168497, 204387, 150757, 36932, 205666, 97204, 251248,
    215408, 39707, 104359, 6623, 234619]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [63803, 61, 176231, 188512, 43529, 8046, 35451, 24503, 160572, 77125, 135776, 106061, 106197,
    112822, 199539, 149259, 28087, 140125, 176791, 46613, 136588, 99995, 82306, 242942, 68097,
    250042]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [63803, 61, 23899, 188512, 43529, 31391, 106057, 29739, 54399, 47985, 71590, 112822, 168497,
    77125, 78472, 1564, 150757, 126881, 58905, 232806]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [63803, 18377, 47261, 35451, 188512, 61, 70598, 23930, 63818, 35926, 105834, 73532, 31147,
    46490, 18428, 180273, 176231, 95974, 71504, 43596, 181432, 108078, 64015, 76493, 43126,
    120484, 132760, 33190, 200116, 54327, 68836, 160572, 45633, 8046, 183819, 120551, 8273, 31391,
    54006, 222130, 88527, 35611, 226633, 26348, 46567, 216046, 210988, 106061, 28087, 64699,
    77451, 27526, 29951, 119842, 1323, 193412, 47754, 27713, 139861, 216078, 181076, 211417,
    233692, 206697, 134805, 7668, 189868, 21213, 112155, 26468, 45468, 24406, 8669, 2006, 79351,
    140125, 9384, 155332, 71016, 111708, 49875, 156655, 199050, 48672, 101408, 233612, 76332,
    135878, 27990, 135933, 87672, 190593, 10995, 190660, 66807, 102357, 107001, 180637, 113150,
    183656, 66128, 129306, 99235, 11681, 232934, 106197, 26727, 113703, 41624, 1418, 205744,
    145015, 2029, 85975, 220478, 65174, 135776, 72026, 122062, 140204, 182439, 48698, 198459,
    112936, 25244, 149469, 199945, 10956, 12011, 79895, 34526, 169820, 49494, 214475, 114313,
    155641, 75330, 168580, 210665, 250144, 66665, 131987, 34634, 152123, 66791, 229819, 136588,
    96549, 136604, 4201, 69911, 169845, 142896, 136269, 118613, 58806, 102946, 13105, 67106,
    231583, 28294, 107048, 57523, 67143, 154874, 160099, 94981, 242424, 25676, 115153, 235648,
    162139, 162172, 233968, 268940, 235932, 184992, 91229, 123479, 59997, 170702, 268950, 14436,
    103938, 15628, 250127, 150628, 126328, 248554, 82306, 242942, 191918, 104283, 252757, 68097,
    174329, 16877, 138841, 153789, 84466, 179412, 257273, 161068, 268974, 97995, 236624, 154204,
    268989, 263745, 263522, 250963]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [3, 16, 78320, 181412, 30307, 112809, 70642, 64295, 249, 134873, 236, 68889, 24207, 78426,
    128596, 403, 88733, 199539, 64656, 29677, 35477, 71639, 48152, 64891, 36358, 1393, 180396,
    55089, 66254, 141889, 34286, 2510, 11674, 89799, 102659, 220583, 269004, 262911, 180946]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [3, 181195, 204517, 249, 128596, 236, 197447, 134336, 43889, 64295, 112822, 24503, 88017, 403,
    53921, 71786, 24007, 64891, 47985, 35477, 199539, 64656, 55052, 55089, 3001, 141889, 95091,
    65910, 11465, 129475, 13160, 207116, 119672, 269023, 184727, 211279, 229960, 107311, 180946]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [78320, 32799, 43889, 42375, 30307, 88036, 84632, 197447, 47317, 36104, 74871, 24503, 88017,
    163706, 164360, 167926, 18497, 127061, 189151, 47985, 78430, 24207, 68979, 71639, 48152, 1393,
    64707, 42526, 38047, 92803, 25016, 1106, 176414, 65424, 64656, 35502, 55042, 36856, 41466,
    66254, 24697, 44393, 49161, 9736, 57762, 20681, 184311, 89274, 109058, 50718, 45554, 37745,
    109845, 144536, 266500, 233881, 269023, 129744, 269029, 35235]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7288, 32799, 249, 43889, 42375, 112809, 47317, 197447, 88036, 18497, 134873, 163706, 127061,
    88017, 35477, 24207, 47985, 131641, 131499, 164360, 64891, 1106, 1393, 46541, 192613, 32876,
    50718, 64747, 92803, 25016, 108245, 35502, 55052, 36856, 77176, 135406, 238621, 66254, 24697,
    111136, 49161, 20673, 11988, 89274, 45554, 65908, 37745, 4012, 76396, 42958, 207116, 269023,
    132233]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 63803, 47261, 68777, 188512, 61, 23930, 66, 27179, 70598, 134873, 150233, 204517, 249,
    134336, 112809, 43889, 35477, 46490, 210524, 63968, 95974, 68836, 76493, 200116, 77125,
    197447, 112822, 131499, 46541, 210988, 203653, 43596, 31391, 88017, 64243, 212172, 120551,
    216046, 106061, 27713, 41589, 21213, 47985, 26550, 33524, 1442, 145015, 55859, 206695, 129113,
    128131, 9675, 64747, 108245, 1029, 47971, 48357, 45468, 1418, 1541, 77176, 87672, 102357,
    96549, 2773, 11463, 109845, 106197, 65423, 2029, 216758, 211417, 113934, 94880, 32887, 135531,
    101258, 37642, 28453, 12011, 10995, 12104, 214475, 95091, 154788, 65910, 30931, 37745, 56948,
    3612, 212203, 112336, 38047, 95338, 136269, 145525, 57523, 184593, 99263, 160099, 89799,
    22260, 102658, 129475, 13160, 151475, 207116, 216987, 25738, 184992, 91229, 214530, 132233,
    137684, 269041, 265790, 232806, 250127, 150628, 269069, 82306, 128390, 107311, 269082, 248570,
    224808, 68097, 197998, 250042, 214706, 16877, 156152, 105042, 229122]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [181195, 7288, 176231, 35451, 106001, 64295, 63818, 31147, 33190, 53761, 180273, 483, 64095,
    53921, 403, 160572, 24007, 183819, 135154, 8046, 71786, 205744, 28087, 66230, 24992, 109859,
    24406, 2006, 220478, 71016, 69772, 10956, 34526, 136588, 57203, 180637, 235932, 15628, 208540,
    61611, 242942, 104283, 252802]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [181195, 32799, 87341, 106001, 63818, 53761, 41207, 64095, 64481, 168497, 71786, 53921, 135154,
    188268, 403, 100416, 24007, 27709, 66230, 126881, 12152, 54385, 34404, 24992, 204400, 194699,
    36835, 1564, 165498, 150757, 155622, 96673, 113406, 120015, 4012, 110864, 76396, 223844,
    235932, 104283, 252802]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [32799, 7288, 18497, 35451, 63818, 42375, 176231, 31147, 43126, 549, 33190, 18654, 7639, 35926,
    64295, 183819, 160572, 108078, 127061, 119842, 1393, 220478, 69772, 101057, 189868, 20277,
    24406, 149260, 205744, 2006, 238621, 155332, 135776, 190572, 10956, 34526, 120015, 66665,
    225395, 76396, 180637, 118613, 13105, 42958, 232934, 154874, 119672, 15628, 61611, 104283,
    250086, 138974]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [193368, 32799, 7288, 549, 106001, 7310, 42375, 35926, 18654, 88712, 7639, 183819, 168497,
    113476, 64481, 127061, 33183, 160572, 101057, 188268, 176811, 64393, 34404, 1162, 24992,
    27709, 20277, 204392, 238621, 66230, 135776, 190572, 150757, 3235, 96673, 11975, 106826,
    120015, 4012, 136580, 76396, 118613, 67098, 155574, 42958, 119672, 269095, 256857, 253959]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 181195, 87169, 53761, 27179, 63878, 131354, 134873, 87341, 18471, 88334, 203635, 105837,
    105846, 64049, 150233, 210524, 30261, 69068, 181393, 119883, 63966, 204517, 249, 106001,
    43889, 181451, 210835, 78820, 339, 46490, 203653, 18707, 142343, 27324, 212172, 205663, 562,
    64258, 193391, 41326, 630, 112822, 199263, 166094, 181277, 43720, 222099, 169109, 46563,
    206460, 134789, 34110, 135035, 113665, 194773, 223373, 119272, 36254, 216046, 106296, 108257,
    7652, 54399, 106518, 85213, 150737, 64624, 28306, 215737, 100768, 1162, 1096, 24648, 168497,
    64481, 27709, 176157, 109126, 200282, 100101, 88921, 54290, 94321, 88094, 194699, 188268,
    36112, 24992, 65423, 30800, 171449, 1281, 8448, 36411, 19296, 34404, 1249, 47971, 24588,
    87187, 54414, 55052, 1541, 2074, 216134, 135439, 94880, 150757, 131904, 65585, 195506, 55859,
    71867, 1564, 269107, 44061, 128947, 36611, 183981, 9418, 142465, 140521, 247513, 183387,
    106370, 200498, 55225, 187684, 113809, 48554, 176811, 215110, 211585, 44151, 32887, 48100,
    73734, 135200, 84991, 78447, 19780, 19867, 131651, 98896, 235448, 131601, 3001, 172080,
    111693, 220372, 83836, 181665, 136778, 194853, 48877, 127460, 48466, 101447, 177250, 200524,
    166343, 165498, 214410, 79436, 214424, 36985, 101661, 25271, 188783, 56808, 173197, 113406,
    145197, 120898, 171995, 161652, 84853, 86362, 25330, 156979, 58671, 12392, 58082, 3612,
    211040, 102383, 72652, 212203, 31696, 101833, 114476, 114488, 109797, 69920, 10457, 175516,
    109898, 172528, 189526, 83983, 189236, 154762, 50598, 249141, 201028, 206879, 12011, 122632,
    194435, 150511, 151984, 127760, 86213, 99802, 77363, 56356, 12152, 154788, 65910, 190796,
    57951, 89318, 122655, 37734, 99033, 89367, 119182, 50356, 2628, 135977, 86405, 149489, 136064,
    164887, 144349, 142842, 122321, 149671, 75373, 119421, 163938, 12497, 69968, 66922, 233679,
    66956, 96999, 70093, 66975, 21026, 156751, 227154, 199831, 140539, 1703, 266491, 212445,
    112078, 12104, 89293, 33069, 77556, 56372, 156435, 11188, 56948, 165167, 28672, 80095, 42575,
    49596, 49613, 31669, 57012, 176926, 106461, 31684, 102357, 10393, 72224, 142678, 250193,
    114626, 101811, 215673, 233658, 203864, 35690, 96637, 140845, 84089, 90311, 223551, 248069,
    134035, 129518, 122797, 226070, 114965, 122820, 157135, 269128, 199632, 212792, 194473,
    231068, 129615, 146021, 152471, 191073, 243108, 242871, 225838, 261187, 160413, 169014,
    269147, 59327, 257058, 207296, 59374, 59376, 38423, 269156, 99410, 137067, 220735, 252073,
    25738, 129755, 207393, 260295, 201464, 238823, 269176, 144551, 13911, 265506, 160206, 244869,
    226096, 201582, 59644, 269185, 95516, 220784, 162433, 86731, 14200, 218573, 67637, 218577,
    234132, 22670, 269211, 115655, 182657, 130117, 155908, 81461, 203953, 14621, 249221, 269220,
    234170, 130245, 218637, 81563, 81572, 257582, 155953, 216402, 266560, 185398, 196461, 51315,
    249273, 110283, 134113, 248385, 249301, 269234, 230074, 246772, 171702, 130385, 178364, 39084,
    249327, 255553, 266219, 208009, 15016, 160232, 231096, 15133, 224363, 269255, 247701, 158330,
    150307, 248452, 208219, 249397, 251460, 51938, 215386, 51954, 263911, 61486, 269268, 265788,
    112588, 211674, 15698, 258148, 104072, 162636, 249960, 249551, 266647, 116882, 82455, 235408,
    112663, 258315, 229429, 249631, 16205, 45187, 208761, 233502, 234619, 217645, 227964, 82655,
    108828, 143541, 162925, 147822, 247156, 269280, 16424, 250768, 186452, 70407, 202678, 182125,
    70419]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [269309, 68152, 112688, 46905, 257314, 251669, 251079, 228042, 124910, 224902, 249712, 251684,
    189045, 138687, 252737, 126987, 218769, 253386, 202843, 237192, 82766, 264771, 269315, 40326]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [32763, 35, 47232, 66, 68819, 47261, 68777, 23930, 26133, 210829, 41207, 23899, 141821, 7315,
    100564, 100484, 100436, 35926, 64046, 30282, 107688, 139720, 24007, 78354, 204497, 88017,
    35989, 64095, 106057, 29739, 150251, 231215, 24956, 46912, 43794, 100554, 43596, 197447,
    135154, 35477, 71786, 35937, 18805, 192653, 71590, 79078, 211381, 214286, 77125, 73598, 75078,
    36388, 19744, 31230, 206695, 56106, 64756, 1971, 109859, 70965, 107700, 33524, 79138, 230970,
    77195, 66230, 65142, 113934, 49012, 36955, 1900, 12881, 50665, 216586, 173504, 72667, 70731,
    34030, 21184, 89140, 54814, 71951, 75280, 211008, 140442, 128895, 184162, 9200, 155622, 89254,
    126881, 127116, 216155, 106820, 168980, 3298, 95091, 3957, 194846, 102768, 21698, 212647,
    3497, 215199, 100314, 250143, 172141, 46106, 96888, 206826, 57082, 57114, 136614, 134269,
    29905, 122723, 129475, 58905, 269334, 207116, 223794, 129654, 86691, 269348, 227177, 122973,
    254868, 171595, 160951, 250387, 223844, 223868, 207418, 219704, 252791, 174199, 61671, 107311,
    250634, 193898, 52594, 224808, 104574, 197998, 62040, 182951]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35394, 29645, 53881, 63818, 18485, 360, 18953, 113322, 23988, 255986, 71504, 53921, 43694,
    128004, 181423, 54237, 45446, 120573, 189140, 42849, 26709, 100238, 252517, 110864, 403, 375,
    88560, 181069, 46842, 149259, 211525, 106171, 192737, 20372, 212810, 59343, 184871, 250371,
    73876, 61648, 215018, 6628]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35394, 78701, 53881, 74659, 200, 117, 18953, 23988, 188536, 160642, 43694, 78994, 252517,
    181423, 128004, 42849, 26709, 54237, 149259, 135645, 176964, 20372, 375, 88560, 46842, 113615,
    106171, 192737, 66254, 56647, 189454, 194264, 34661, 41735, 37876, 59343, 184871, 192911,
    215580, 158691, 52403, 247078, 45221, 256808, 237143]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63795, 63818, 61, 188512, 78701, 403, 76493, 375, 41589, 77063, 100238, 47694, 27713, 211525,
    192737, 161533, 189429, 110864, 269374, 256808]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [63795, 188512, 27295, 61, 78701, 73606, 74659, 181423, 188536, 27713, 176964, 76493, 101057,
    100238, 113615, 204387, 106171, 219494, 55409, 211033, 194264, 223573, 195911, 215567, 268458,
    158691]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [32763, 35, 203620, 74659, 68777, 78701, 117, 41207, 182411, 7315, 7346, 200, 78676, 30282,
    27295, 100436, 23899, 108081, 35877, 69536, 27623, 27200, 108078, 78354, 88017, 100554,
    100484, 95981, 150251, 64095, 43694, 181423, 24956, 27408, 204497, 139761, 73606, 160642, 375,
    43794, 252517, 76489, 18805, 204387, 43925, 329, 45446, 215462, 30427, 113615, 190442, 135154,
    77125, 36388, 106171, 64046, 200060, 29739, 69578, 214286, 214880, 188536, 101057, 36129,
    8027, 19743, 10806, 9200, 64393, 1971, 192653, 31169, 46842, 100976, 64947, 151061, 211008,
    219494, 156628, 216758, 128088, 211611, 65656, 56278, 34521, 120013, 177037, 207082, 70731,
    1267, 7674, 64756, 48172, 54944, 64776, 135296, 73598, 8893, 36835, 113879, 128895, 238621,
    66230, 184162, 220055, 214325, 235257, 1883, 109924, 128781, 57769, 65737, 194264, 126881,
    149590, 50189, 200773, 3957, 93001, 28660, 21698, 34661, 212645, 132674, 89482, 58699, 74537,
    212687, 49716, 173504, 41735, 46106, 112353, 66863, 114714, 216720, 256426, 93260, 166540,
    254868, 59343, 257000, 255775, 171595, 184871, 172177, 207418, 149859, 115480, 219704, 116572,
    213449, 232119, 132461, 158691, 241716, 269380, 196760, 210419, 6439, 52575, 52598, 224808,
    247180, 197998, 253272, 213651, 215930, 217740]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35394, 210829, 47353, 64167, 47261, 128004, 188550, 35477, 106057, 24007, 256369, 35926,
    107688, 53881, 23988, 27522, 72667, 139720, 42849, 88560, 109859, 33647, 71786, 44023, 131853,
    200463, 140442, 212556, 56647, 189454, 256411, 155622, 121039, 220091, 156088, 174199, 247078,
    193898, 45221]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [47220, 63795, 64167, 35394, 188550, 47353, 210829, 53881, 8376, 24496, 24359, 33647, 120544,
    71786, 44023, 212556, 56647, 42869, 101976, 12881, 156088]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63795, 47261, 210829, 188512, 43537, 61, 79078, 211876, 66, 106057, 139720, 107688, 35989,
    24007, 71786, 206695, 256411, 12881, 72667, 18654, 46912, 131633, 140442, 42869, 127236,
    184396, 95091]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63795, 47220, 61, 43537, 35394, 47353, 24496, 107688, 188550, 106057, 64167, 967, 19414, 44173,
    101976, 12881, 238562, 156088]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [32763, 63803, 68777, 47261, 61, 188512, 66, 23930, 68819, 7310, 78676, 141821, 100564, 100484,
    108081, 43085, 35989, 88017, 78354, 139720, 70708, 18654, 18768, 106057, 549, 27713, 100238,
    100554, 195464, 165257, 43779, 107688, 35937, 35477, 375, 43147, 183711, 616, 79078, 76493,
    77125, 41589, 64393, 47985, 48254, 34079, 48357, 155501, 66230, 216758, 220363, 71163, 57727,
    1971, 8725, 33524, 79138, 131633, 76779, 26468, 190572, 135804, 87672, 190200, 12881, 120015,
    2773, 22001, 64727, 101057, 36835, 71951, 94786, 184018, 189420, 182321, 9675, 120614, 128781,
    237261, 89254, 49389, 3298, 194846, 102768, 145792, 247403, 188645, 46106, 149688, 126507,
    132019, 89644, 145467, 188393, 85015, 31772, 90270, 97016, 11610, 145488, 21063, 155403,
    199359, 129475, 223573, 207116, 195911, 28954, 268458, 223794, 99355, 166714, 146082, 250387,
    269399, 269374, 4905, 250444, 207514, 91129, 244588, 269418, 252791, 132461, 254307, 224808,
    247180, 269435, 197998, 249984, 198032, 257933, 62410, 261685]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35, 70615, 26185, 29701, 23899, 26133, 35926, 24007, 211333, 135154, 211525, 18805, 75080,
    71786, 29739, 120484, 64095, 43849, 206695, 50665, 110864, 70900, 64756, 77061, 34112, 44003,
    192737, 77195, 161533, 135531, 96673, 126881, 98984, 76396, 72667, 11463, 69942, 129654,
    86691, 219704, 241577]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 35372, 27295, 74659, 30282, 29701, 23899, 7315, 108078, 26133, 78725, 32811, 24007, 18805,
    64095, 188536, 29739, 132762, 71786, 73606, 113615, 54852, 135154, 206695, 70731, 64756, 8027,
    219841, 77502, 10806, 9177, 194264, 216155, 34521, 96888, 180630, 215567, 129654, 86691,
    269448, 149859, 115480, 219704]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [45436, 70615, 35372, 200116, 29701, 70598, 33183, 41207, 83717, 95974, 70687, 132762, 211525,
    74064, 211333, 7496, 42375, 188536, 106197, 75080, 140442, 43849, 64756, 21213, 69202, 34112,
    190244, 149260, 192737, 176964, 77176, 88475, 206695, 111708, 96673, 194256, 98984, 181551,
    76396, 142898, 11463, 260827, 220323, 127291, 149313, 73901, 230026, 15866, 217740]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [70615, 35372, 181052, 74659, 23899, 33183, 27295, 7315, 134894, 200116, 108078, 95974, 70687,
    41207, 30282, 132762, 33190, 188536, 7496, 110860, 19743, 219841, 10806, 69608, 106197,
    190244, 8027, 54852, 204392, 176964, 77176, 111708, 77502, 9200, 96673, 34521, 80381, 13035,
    96888, 11463, 180630, 220323, 77264, 149313, 90235, 56466, 129654, 269448, 149859, 220803,
    242523, 217740]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [63803, 63837, 68777, 74659, 61, 188512, 7310, 66, 23899, 41207, 7346, 43537, 7315, 78354,
    47293, 78725, 18654, 27295, 107688, 204497, 33190, 47500, 64103, 106057, 134894, 100416,
    183817, 108078, 29775, 549, 18768, 188536, 54085, 132762, 183711, 73606, 206469, 375, 34030,
    33882, 54653, 144935, 47843, 100872, 79078, 195464, 155455, 76489, 113615, 194819, 71639,
    69582, 77139, 19743, 46842, 29810, 214880, 19414, 54705, 77125, 156628, 66232, 56032, 65656,
    128781, 69608, 64393, 54944, 1029, 8027, 131633, 64534, 139929, 96130, 215486, 238621, 76254,
    188734, 20408, 200920, 48413, 19933, 113735, 226012, 211033, 177007, 77502, 9177, 227132,
    9200, 12881, 96255, 57813, 184396, 34521, 149590, 177037, 37324, 2773, 126507, 161900, 177330,
    34370, 216740, 90235, 101057, 34143, 76779, 118425, 131802, 54852, 113879, 176964, 86163,
    49783, 9983, 258109, 106623, 142789, 72184, 189420, 57727, 161558, 10806, 113767, 57784,
    129124, 190200, 20673, 58602, 194264, 205786, 249782, 106820, 29896, 200773, 33210, 80381,
    96797, 238562, 86315, 114419, 46106, 96888, 20900, 227104, 47071, 195661, 132019, 134269,
    180630, 66872, 170062, 37474, 145450, 65315, 77264, 149313, 12574, 188393, 226026, 90270,
    187653, 126059, 197692, 25585, 155403, 56466, 266500, 223573, 97076, 215567, 87254, 263650,
    268458, 90700, 129654, 269399, 269448, 207418, 4905, 266536, 91129, 261337, 269458, 269481,
    229018, 181925, 207896, 213056, 115834, 155101, 107187, 269494, 240401, 217325, 219704,
    158641, 132461, 265828, 174216, 15972, 211779, 186408, 228741, 169066, 249984, 217798, 196953,
    74336, 23383]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [32763, 35, 100564, 100484, 27200, 200, 100554, 108081, 30282, 35989, 100238, 181423, 29739,
    35477, 18805, 135154, 64095, 41589, 1267, 88017, 36388, 106171, 151061, 214325, 128088,
    109924, 120013, 3298, 194846, 256426, 223794, 116572, 232119, 224808, 247180, 197998, 215930,
    186482, 217740]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [32763, 47220, 203620, 24496, 7435, 43085, 78794, 30282, 100484, 78676, 200, 176264, 18871,
    128023, 27200, 329, 29739, 36388, 106171, 47353, 88017, 1267, 24540, 29951, 110860, 967,
    199800, 151061, 128895, 180479, 214325, 84847, 173447, 11611, 199359, 256426, 178863, 29303,
    124913]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35372, 70615, 100484, 35989, 33183, 43085, 47297, 100554, 205216, 181052, 78676, 176311, 7496,
    18871, 88017, 35477, 41589, 45460, 255500, 43779, 1267, 76826, 110860, 165257, 151688, 183889,
    79535, 100924, 8427, 1971, 8725, 64790, 20324, 142488, 180479, 111708, 140614, 190572, 246620,
    128088, 181716, 96673, 194832, 11215, 98984, 188645, 246624, 136604, 10466, 220323, 224808,
    186482, 257933]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [203620, 70615, 35989, 33183, 7435, 205216, 53868, 100554, 47297, 149247, 8133, 181423, 35477,
    176311, 75038, 255500, 181052, 7496, 41589, 88567, 128019, 18871, 24540, 29951, 33563, 110860,
    54539, 9651, 85015, 100924, 8427, 76826, 8118, 181105, 64790, 36388, 219037, 9948, 142488,
    180479, 133842, 246620, 128090, 181716, 79535, 11215, 188645, 136604, 3642, 3663, 136138,
    10466, 44716, 22001, 228632, 155899, 208477, 174329, 268413, 186482]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [32763, 63795, 32799, 7288, 70598, 61, 47261, 18497, 45666, 108081, 26185, 35926, 121807, 42375,
    18670, 92403, 43081, 176246, 127061, 33183, 7639, 95974, 7496, 33190, 88017, 100484, 142343,
    41339, 74064, 74687, 76493, 24207, 108078, 54042, 33650, 200116, 36104, 183819, 120551,
    121453, 111228, 110834, 206253, 169476, 105859, 32938, 149260, 54838, 35588, 161241, 27755,
    167926, 88527, 257351, 35611, 1434, 211364, 46567, 211525, 64699, 32876, 34112, 20277, 45468,
    1442, 131499, 166318, 21213, 27526, 8669, 210988, 33538, 1971, 135035, 135200, 77061, 27309,
    19550, 1393, 64439, 106197, 108245, 24588, 1418, 64920, 87195, 8958, 181069, 69078, 48254,
    175506, 55142, 216134, 44061, 55468, 181076, 41466, 42526, 222194, 88475, 144167, 30620,
    128088, 72026, 239815, 9675, 49161, 49192, 142426, 48698, 189781, 135878, 145127, 222183,
    140074, 248021, 34404, 55042, 235527, 176616, 155501, 55858, 41421, 176666, 184026, 200010,
    49012, 79773, 189420, 32887, 69772, 83992, 41433, 94896, 55319, 27990, 183357, 159871, 161463,
    74469, 48845, 66502, 20673, 238558, 87699, 49458, 194899, 106826, 86219, 34510, 102116,
    194282, 25297, 87727, 189541, 133988, 50226, 2533, 49510, 45554, 66665, 4012, 238562, 119182,
    140780, 75382, 220551, 57493, 129283, 142957, 67143, 99263, 128662, 22260, 2006, 135776,
    235267, 111136, 42888, 92605, 101661, 10920, 190595, 225589, 112078, 248046, 145322, 102107,
    211917, 77363, 74483, 56892, 25317, 56356, 79535, 171995, 193649, 238220, 65908, 154664,
    28611, 131987, 80409, 89367, 66759, 58114, 145200, 42636, 96549, 136596, 129042, 159998,
    142849, 99843, 114843, 189888, 228923, 102475, 246582, 58324, 156879, 66956, 235498, 165566,
    247948, 25585, 216606, 227154, 11647, 58429, 136242, 136269, 111463, 118613, 129306, 57523,
    84875, 209977, 70955, 34784, 154874, 140921, 84714, 2977, 34173, 187580, 9317, 89870, 145617,
    28481, 203830, 242093, 50186, 12957, 96812, 248048, 89344, 232650, 229819, 136580, 3663, 2773,
    238583, 142873, 2813, 89587, 142898, 69942, 127291, 190322, 86528, 187731, 90311, 41821,
    57542, 24927, 160099, 94981, 31589, 269517, 100148, 248112, 195012, 233881, 97098, 115035,
    86577, 269521, 184714, 122870, 201202, 268685, 166592, 146006, 38146, 248156, 166671, 235701,
    44842, 13395, 129685, 195965, 166162, 86704, 90767, 269538, 80950, 261191, 262818, 250403,
    269559, 13800, 129770, 262340, 239867, 205484, 165623, 149863, 144551, 184992, 259154, 97608,
    32071, 245999, 141088, 224052, 206139, 185163, 269577, 262211, 129894, 241278, 269598, 67552,
    269608, 269616, 257532, 259203, 269041, 269636, 70305, 67916, 61511, 265790, 219175, 15628,
    158660, 150628, 155196, 162636, 151285, 269655, 127391, 186236, 61611, 82296, 104246, 248554,
    130876, 269677, 211780, 246994, 269693, 82326, 39720, 126349, 116829, 248570, 6409, 236475,
    204122, 186547, 251685, 138601, 269709, 208980, 131203, 269716, 124976, 141507, 104976,
    179234, 209068, 269735, 16877, 52678, 248576, 105068, 105076, 62495, 247919, 258786, 250820,
    188672, 155291, 16989, 110716, 105216, 91461, 95653, 159226, 150141, 267697, 182771, 91552,
    261768, 179399, 245451, 188924, 205879, 30207, 175647, 265458, 266591, 248767, 192288, 62865,
    86983, 179510, 154204, 33497, 209321, 85106, 156308, 214038, 23538, 98285, 245685, 107610,
    125653, 174797, 174803, 221867, 139301, 167887, 40785, 23676, 179979, 94093, 141618, 269750,
    159663, 269770, 261980, 187309, 45416, 163571, 32718, 63569, 148975]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [260068, 269791, 53527, 246336, 63650, 144855, 231281, 35342, 92347, 258840, 53699, 141790]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [214869, 18377, 23878, 188512, 66, 31147, 105834, 125760, 73532, 109095, 63878, 131354, 84632,
    176231, 85536, 47317, 139745, 35997, 120484, 43889, 100467, 200077, 160562, 35937, 29701,
    7440, 68836, 43126, 139720, 106061, 94601, 43596, 242705, 19054, 203652, 41234, 134212, 27623,
    220165, 70645, 27331, 506, 228980, 118280, 7627, 54327, 31391, 24978, 181096, 99748, 65423,
    34427, 94850, 211333, 54457, 19585, 36305, 296, 92803, 69202, 94337, 26468, 85120, 25016,
    183753, 100993, 71927, 203713, 70837, 47754, 71127, 107790, 1106, 72088, 214296, 34078,
    112155, 113712, 113188, 75080, 48584, 72377, 1180, 189868, 107700, 100954, 34136, 119842,
    150751, 190256, 1353, 44013, 43779, 55347, 36856, 140442, 2029, 77195, 85842, 255756, 233692,
    161958, 141889, 151087, 33668, 122062, 135866, 233612, 112218, 11935, 49339, 199945, 201028,
    11988, 121560, 232678, 240091, 3298, 92970, 37699, 154655, 80011, 129220, 246354, 102481,
    13105, 41846, 11681, 131791, 29951, 48004, 33524, 1029, 94666, 19701, 26353, 118430, 24406,
    189161, 55086, 114573, 161446, 56647, 212564, 109518, 188636, 49172, 136443, 101559, 48712,
    26781, 56235, 189219, 25244, 26794, 37098, 50594, 10995, 145164, 34526, 89274, 120015, 214475,
    120895, 11124, 75330, 50672, 190781, 34577, 96742, 86260, 89961, 250144, 100128, 118562,
    225395, 34634, 33320, 102357, 69911, 76396, 112336, 162083, 106934, 46157, 44642, 216100,
    133267, 89644, 57203, 180637, 120685, 11510, 72257, 201083, 70041, 66005, 96599, 25519,
    164261, 22061, 142739, 166144, 231583, 50886, 140936, 231600, 25676, 177545, 223715, 195930,
    145931, 195945, 59143, 129744, 235932, 265506, 177975, 5041, 81233, 171844, 262252, 172192,
    268950, 269029, 215878, 269803, 250127, 6270, 211684, 116791, 235369, 61671, 82306, 265615,
    242942, 258943, 147658, 117187, 253370, 199196, 138788, 138841, 237941, 250805, 261793, 29463,
    167692, 225498, 236624, 197247, 265480, 269819, 252023, 95824]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [181196, 63818, 68782, 26133, 35451, 23930, 18471, 210523, 27234, 47376, 180273, 47366, 88036,
    88334, 18428, 53920, 193380, 100238, 27216, 197447, 74871, 7371, 78354, 46490, 54006, 47987,
    135933, 33294, 181293, 64756, 77451, 64908, 54692, 866, 87410, 19397, 140204, 197540, 177302,
    46912, 48152, 26348, 135220, 27550, 113703, 76256, 92514, 19205, 43867, 192613, 142387,
    135800, 156655, 9131, 189012, 72390, 197467, 142631, 9736, 106260, 9827, 184311, 12011,
    109058, 50665, 120899, 37745, 102816, 4201, 102503, 37909, 243223, 265845, 186543, 234821]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 45436, 35451, 23930, 26133, 68819, 63818, 18471, 134873, 549, 100238, 88334, 141821, 100564,
    616, 27216, 54105, 193412, 78354, 924, 46541, 46490, 20260, 47985, 70965, 113703, 92514,
    135800, 70687, 46912, 26348, 64908, 135220, 26727, 76256, 19296, 79078, 77176, 238621, 9131,
    184311, 188775, 50665, 114089, 37745, 4201, 193713, 95338, 42958, 145971, 250385, 132233,
    208483, 191877, 105042]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [33840, 181196, 26160, 63818, 68782, 181054, 27238, 18471, 88036, 18428, 35451, 322, 47366,
    193380, 26133, 74871, 255506, 166020, 70687, 43051, 47085, 866, 47987, 46490, 48152, 54692,
    87410, 74895, 106342, 19397, 43867, 142631, 9736, 106260, 184311, 120899, 177302, 102824,
    182588, 37909, 243223, 222747, 186161, 191877]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [33840, 3, 181196, 181054, 47366, 549, 23930, 27234, 188268, 68782, 85603, 78354, 48099, 48062,
    54692, 866, 88567, 74895, 79138, 9131, 9147, 184311, 188775, 58390, 222747, 191877, 168218,
    269835]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 188512, 7310, 23930, 66, 131354, 134336, 18855, 100564, 43630, 200077, 141821, 100238,
    94593, 18654, 18707, 549, 35989, 32944, 19054, 70687, 210879, 88712, 100467, 7627, 54105,
    43889, 120809, 31391, 113712, 206326, 205775, 33524, 165257, 18871, 1029, 48357, 190442,
    144099, 34079, 85659, 71927, 211333, 176526, 43779, 215457, 20260, 1345, 26468, 216758, 1620,
    54385, 64747, 69202, 65423, 47985, 26550, 79138, 150737, 79078, 75080, 140442, 255756, 132639,
    135804, 49080, 33668, 20246, 101057, 924, 24648, 226734, 192737, 36856, 2029, 238621, 85842,
    2312, 142553, 101258, 49339, 12881, 95059, 214475, 120895, 145792, 102198, 26913, 85015,
    44302, 71127, 1162, 88567, 94321, 189161, 77176, 77195, 190572, 129113, 9131, 37642, 188775,
    50594, 49389, 121560, 232678, 101672, 96700, 120015, 50133, 3298, 129220, 98984, 37745,
    225395, 34634, 269849, 188645, 102357, 76396, 101811, 89644, 193715, 215673, 66929, 22001,
    31961, 141978, 189984, 22061, 36806, 142739, 95338, 42958, 28916, 90409, 101933, 22321,
    177545, 157135, 157149, 58981, 162238, 269862, 248200, 201492, 250444, 177975, 91129, 269872,
    146483, 142258, 5041, 67577, 132233, 172192, 268950, 269893, 132424, 227775, 269803, 210370,
    250127, 216425, 6270, 175751, 191877, 82306, 234487, 168222, 269835, 258943, 269912, 269930,
    43387, 105042, 256857, 250805, 138891, 192134, 202958, 125091]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [45436, 7353, 18471, 63878, 70645, 203653, 29701, 43126, 68819, 88334, 214263, 616, 242705,
    128517, 181393, 125760, 118280, 112809, 36162, 41234, 18675, 78354, 27331, 112155, 203713,
    139720, 85603, 106061, 68836, 189868, 25016, 27709, 119842, 190256, 113188, 100993, 46541,
    233692, 142826, 11681, 160572, 375, 92803, 107790, 29951, 1106, 34136, 1051, 24406, 19296,
    8341, 19867, 211583, 101362, 188636, 121993, 10821, 3276, 56295, 206879, 11988, 34526, 89274,
    129180, 50665, 206826, 246354, 180637, 66005, 96599, 67098, 13105, 99235, 106500, 231600,
    58910, 195930, 250385, 157606, 250457, 91211, 239904, 201778, 146630, 147355, 70367, 182039,
    45108, 147658, 138974, 228244]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [70615, 68777, 45436, 7353, 181052, 41207, 35372, 18471, 63878, 150233, 29701, 113476, 88334,
    210524, 36162, 68819, 203653, 131466, 85531, 118280, 112813, 168497, 68836, 195464, 85149,
    219841, 139720, 46555, 113188, 64481, 46541, 176811, 3235, 78354, 18675, 33285, 25016, 24625,
    47971, 1051, 203713, 204392, 64566, 145015, 211583, 128131, 121993, 12104, 12181, 56948,
    132019, 246354, 89820, 57607, 268458, 250385, 262725, 91050, 70367, 147658, 116853]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [181196, 181052, 87341, 35372, 63878, 41207, 203652, 125760, 27234, 78785, 120484, 128517,
    139745, 35937, 41234, 127168, 139720, 19722, 188268, 193265, 78354, 85603, 27331, 8869,
    189868, 183753, 112155, 113188, 19205, 203713, 3276, 106061, 160562, 48062, 92803, 48004,
    34136, 19701, 190256, 92514, 134789, 98695, 211583, 48576, 142826, 188636, 121993, 56295,
    113406, 129180, 80011, 3357, 246354, 72257, 184629, 58910, 145875, 119673, 195928, 254074,
    13425, 262725, 211684, 116791, 235369]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [70615, 68777, 181052, 35372, 41207, 87341, 139745, 113476, 18565, 46555, 78785, 24156, 112813,
    70645, 128517, 41234, 190244, 19701, 134789, 3235, 193265, 105898, 18679, 43126, 195464,
    188268, 204392, 766, 140465, 10821, 85603, 183755, 100810, 203713, 168497, 46541, 183887,
    121993, 106057, 375, 48062, 92803, 33285, 77094, 48004, 135268, 47971, 98695, 64566, 260806,
    211583, 101362, 80011, 13005, 12181, 3357, 106987, 78497, 43281, 145488, 56466, 22136, 152431,
    13425, 140989, 250387, 262725, 177896, 239904, 262372, 70367, 147616, 40280, 228244]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [33840, 3, 181196, 188512, 181054, 105834, 73532, 68782, 18855, 26160, 47366, 18565, 19054,
    27238, 125760, 126833, 128517, 66, 54061, 139745, 200077, 188268, 205771, 160562, 100849,
    106061, 70687, 47500, 94601, 27324, 203713, 31391, 85120, 47085, 181096, 94337, 48584, 9147,
    184378, 189012, 48099, 48062, 92803, 866, 34427, 106096, 74895, 94666, 19701, 190572, 142826,
    246620, 19804, 184282, 33664, 121560, 232678, 50651, 120899, 57914, 70041, 222747, 116791,
    191877, 235369, 82306, 117187]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [31147, 139720, 113460, 322, 181293, 65423, 48004, 26727, 549, 70837, 75330, 11510, 215878,
    186161, 116842]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [7310, 23930, 139720, 322, 65423, 48004, 549, 70837, 49339, 184311, 188783, 79906, 11510,
    215878, 253370]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [31147, 139720, 113460, 322, 181293, 87346, 549, 43746, 70837, 188783, 75330, 258119, 215878,
    186543, 253370]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [23930, 113460, 322, 549, 43746, 195452, 70837, 161542, 188783, 79906, 258119, 186543, 253370]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [3, 70615, 35372, 23930, 66, 181052, 134873, 7372, 41207, 87341, 18565, 193265, 30351, 18855,
    27234, 126833, 30415, 24156, 139745, 200077, 549, 8261, 128517, 43746, 203652, 41234, 78785,
    112813, 210879, 74857, 32944, 70645, 70687, 134336, 131414, 105898, 94601, 134789, 203713,
    204392, 85603, 7579, 135284, 106096, 7699, 106557, 99748, 19585, 766, 18679, 100849, 188268,
    183887, 19701, 19722, 75080, 144099, 176526, 132639, 142173, 10186, 10223, 20246, 26558,
    181096, 1106, 74895, 110860, 150737, 100810, 206324, 98693, 36573, 255756, 140465, 260806,
    109620, 71162, 184378, 72381, 188636, 10821, 80011, 98864, 8598, 64747, 48062, 92803, 8869,
    77094, 69202, 25016, 33524, 183753, 135268, 43779, 36856, 2029, 227065, 98760, 9520, 190572,
    150474, 184282, 101258, 92846, 188783, 166381, 102721, 232678, 50651, 57854, 206298, 120023,
    96753, 13010, 102183, 98984, 34634, 173170, 72481, 76396, 101811, 106987, 11510, 70041, 34716,
    141978, 42695, 44318, 225390, 3903, 212702, 57607, 90721, 13425, 269938, 257409, 44890,
    140989, 250387, 262725, 269862, 248200, 220774, 239904, 191359, 262252, 222747, 224745,
    147401, 162620, 269957, 116791, 258943, 269980, 168337, 52402, 257860, 40280, 228244, 139005]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [33840, 181196, 188512, 7310, 19054, 195452, 205771, 18871, 47366, 113188, 3276, 31391, 106061,
    85120, 48099, 26468, 2312, 142826, 33668, 121560, 79906, 129180, 3357, 188645, 22061, 82306]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [33840, 181196, 7310, 188512, 43630, 18871, 31391, 106057, 18707, 46555, 26468, 168497, 205771,
    2312, 33664, 121993, 3357, 78497, 43281, 56466]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [33840, 181196, 73532, 188512, 23898, 19054, 195452, 47366, 30829, 322, 205771, 31391, 106061,
    26160, 142826, 142553, 200935, 121560, 79906, 78497, 257854]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [33840, 7310, 18958, 47366, 43630, 18871, 118357, 64496, 106061, 48099, 46555, 2312, 3276,
    215660, 190244, 121993, 119139, 36985, 101976, 79906, 189263, 192705, 3357, 98810, 78497,
    145505, 242846, 147539, 247037, 178965, 187940, 258948, 230545, 258878]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [3, 63803, 70615, 35372, 7310, 188512, 68777, 70634, 181052, 134336, 87341, 41207, 74022, 33183,
    18855, 41326, 43630, 7496, 112813, 42375, 70687, 18654, 127061, 35477, 108078, 249, 113476,
    18675, 74687, 142343, 33190, 18871, 106057, 54114, 225935, 132762, 183711, 549, 8133, 32944,
    180509, 187482, 7868, 7881, 119883, 30386, 64815, 144935, 47843, 75038, 180307, 24461, 34096,
    176526, 204392, 19701, 46555, 151688, 194819, 168497, 155455, 34404, 190244, 34079, 131633,
    127526, 43779, 69582, 64393, 139929, 195464, 29978, 64747, 144099, 47913, 20246, 54385, 48004,
    110860, 54751, 101057, 8721, 150737, 76779, 71910, 189161, 8598, 171449, 215735, 26558, 79763,
    49067, 1869, 121993, 140638, 55052, 176616, 113879, 216758, 211583, 189512, 49783, 142479,
    188734, 9449, 108514, 142488, 101154, 231039, 113809, 133842, 56032, 3235, 193439, 9651,
    222426, 34112, 71951, 211008, 2029, 175516, 242823, 219841, 66292, 55167, 111693, 76254,
    169580, 10009, 36673, 76873, 188351, 48999, 71162, 129113, 30620, 128090, 65599, 101362,
    21420, 37642, 2468, 37139, 75326, 190905, 96753, 30023, 80381, 11215, 98984, 118566, 34634,
    58114, 181759, 136604, 57083, 114626, 90163, 93090, 34336, 31749, 114678, 142898, 193715,
    69968, 35682, 166408, 226026, 161918, 145488, 21063, 112382, 46184, 3903, 85947, 176964,
    20324, 83836, 188809, 77502, 66492, 222515, 190200, 20681, 188783, 166381, 102721, 87699,
    49443, 205794, 92723, 11038, 77371, 96276, 111370, 50718, 129189, 145784, 194832, 12181,
    190796, 57951, 122655, 197659, 3357, 86315, 111439, 28757, 37326, 211040, 72652, 99871,
    112353, 114488, 106987, 163938, 34355, 89657, 102475, 177330, 149313, 156879, 188393, 25503,
    122406, 90270, 43281, 141978, 210024, 86101, 41821, 56466, 80562, 42920, 133799, 111463,
    111717, 65357, 24927, 107066, 90409, 57607, 94981, 49766, 1481, 98760, 127544, 150442, 87672,
    57762, 28436, 194256, 205786, 161803, 96700, 106826, 113406, 169996, 13005, 94401, 251108,
    173170, 112303, 110096, 37344, 77678, 95282, 92793, 165566, 114519, 226641, 25585, 155403,
    67098, 194787, 140921, 57620, 21179, 75407, 184777, 162128, 170232, 59051, 84176, 152431,
    263650, 80894, 181808, 4384, 269989, 122932, 166714, 244816, 250387, 269448, 115407, 141023,
    13800, 262725, 184984, 254929, 4905, 165623, 123260, 149859, 248200, 228678, 201492, 226096,
    261304, 270006, 146366, 206100, 91129, 97672, 123426, 172547, 269886, 185184, 154971, 270029,
    5009, 142258, 129987, 269616, 123552, 142027, 250497, 262372, 161003, 259203, 81376, 50954,
    103070, 193748, 196338, 51068, 267956, 220898, 152942, 211502, 172255, 160735, 85330, 215247,
    246680, 246691, 158037, 246724, 196461, 107213, 246746, 196489, 158074, 240401, 110283,
    243585, 248966, 15072, 160224, 15133, 34865, 230148, 262274, 229068, 214976, 161046, 61033,
    116241, 224404, 39330, 73951, 227583, 247805, 130679, 246864, 147040, 158534, 224559, 224570,
    103750, 103772, 116443, 75840, 238046, 247640, 241489, 188883, 226510, 191738, 113017, 119091,
    150966, 270034, 189612, 6174, 29176, 270050, 193808, 186030, 186037, 73250, 61486, 67916,
    191839, 227775, 186102, 147401, 246959, 132461, 234428, 127391, 246968, 70367, 61615, 175751,
    73304, 270074, 269835, 211810, 45120, 182062, 230344, 234513, 147702, 214695, 247027, 168337,
    6359, 270090, 117040, 16352, 124724, 228025, 29283, 268413, 239346, 16531, 208868, 112688,
    104732, 117173, 131138, 240603, 237006, 16630, 124910, 258766, 242956, 138660]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [208980, 62313, 198032, 40280, 179234, 29350, 138919, 195363, 111603, 228224, 82957, 7204]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [32763, 61, 70598, 66, 23930, 18471, 108081, 121807, 204517, 176246, 24156, 150233, 112822,
    74037, 95974, 7627, 200116, 43889, 121453, 193391, 7639, 8359, 83717, 85531, 18707, 43720,
    35989, 85149, 375, 88913, 71927, 766, 48357, 46541, 24207, 33524, 26468, 31202, 135035, 1442,
    419, 54838, 131499, 64481, 205775, 36112, 33285, 1029, 8448, 33664, 9675, 41589, 64727, 1162,
    77061, 1971, 48254, 47971, 24588, 188268, 216046, 1541, 255756, 1620, 176811, 176823, 49080,
    106197, 19550, 924, 24648, 64566, 79573, 94786, 79661, 111708, 189420, 246620, 150757, 9146,
    96382, 56948, 102357, 142678, 270107, 109799, 132019, 38047, 206965, 13142, 189151, 69202,
    84991, 64920, 19296, 155501, 77176, 269107, 184026, 165498, 190572, 96673, 12881, 86219,
    12108, 89293, 50155, 66560, 95091, 28637, 37745, 4012, 13035, 238562, 188645, 3612, 129050,
    102383, 2813, 47116, 45902, 114652, 166433, 11463, 220323, 145467, 266414, 84089, 145216,
    58429, 109837, 109845, 22181, 34769, 70955, 151849, 212702, 146006, 59058, 164903, 156463,
    268458, 242465, 166671, 13366, 169132, 262818, 269399, 160170, 4771, 270117, 59512, 175395,
    73901, 269185, 207514, 178038, 196251, 270139, 146531, 230866, 269069, 151285, 194751, 147518,
    186236, 82431, 247840, 265288, 127680, 126466, 138468, 204122, 219717, 23291, 209005, 62241,
    257933, 23383, 229201, 16877, 247905]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [32799, 47261, 193368, 105837, 18497, 35926, 7288, 131354, 88334, 141821, 106001, 74064, 63878,
    139720, 222099, 27179, 35937, 135067, 100467, 43085, 212316, 211525, 18768, 120809, 210988,
    69772, 210524, 1434, 111321, 211333, 165257, 140442, 88475, 46490, 41339, 100924, 215457,
    100101, 94666, 79138, 149260, 134789, 226734, 44061, 220363, 57727, 239815, 99802, 214475,
    154664, 145792, 89644, 11647, 180664, 242871, 201281, 144551, 70305, 265788, 251554, 82306]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [193368, 105837, 131354, 88334, 78785, 35937, 106001, 134894, 27179, 63878, 134476, 212172,
    205663, 139813, 105940, 27216, 43085, 212316, 222099, 105898, 41339, 46490, 233211, 64534,
    134789, 210524, 76493, 7579, 18768, 43849, 69608, 100924, 111321, 47936, 19743, 113665,
    165257, 94779, 65656, 161900, 31391, 188536, 71639, 106518, 8427, 26732, 76826, 94666, 8027,
    194020, 94321, 176666, 140465, 44061, 131601, 1608, 214410, 239815, 25271, 99802, 34521,
    12152, 4191, 246624, 149671, 177192, 10466, 180630, 77264, 34370, 127291, 25552, 197476,
    144527, 67073, 80848, 261151, 242871, 91011, 144551, 149881, 220803, 265788, 205000, 147415,
    256815, 259415, 228042, 270148, 82766, 210499]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [32799, 47261, 18497, 7288, 35926, 26185, 117, 74064, 193265, 1434, 70645, 43085, 200077, 78785,
    134472, 105898, 211364, 20277, 203713, 88475, 18565, 41234, 134894, 41343, 149260, 75080,
    206326, 210988, 140465, 10821, 7579, 183755, 100810, 134789, 211525, 98695, 165257, 44061,
    31391, 76493, 135200, 48062, 215457, 8427, 77094, 79138, 96153, 226734, 183887, 176666,
    239815, 20574, 74483, 190643, 154664, 248048, 80409, 165541, 102576, 34784, 154874, 22260,
    13348, 144551, 149881, 257532, 70305, 265790, 224745, 164044, 246994, 270165, 270148, 124976]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [40, 18497, 26185, 7288, 88334, 35926, 35936, 105940, 47423, 70645, 100416, 134476, 117, 203653,
    105898, 176292, 210524, 33947, 75080, 18565, 7579, 46490, 233211, 69608, 8401, 111321, 100808,
    64534, 134789, 79201, 131601, 188538, 76489, 135200, 8427, 77094, 26732, 211364, 113665,
    203713, 211882, 183887, 94779, 114157, 44061, 1608, 239815, 99802, 190643, 80409, 4191,
    177192, 69942, 50864, 268477, 192895, 270176, 70305, 270165, 256815, 270193, 247678, 217741,
    220151, 259413]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [87169, 63837, 43038, 61, 23930, 7315, 7346, 105940, 43537, 105846, 88334, 18471, 53868, 27295,
    78756, 47297, 117, 100416, 43897, 35989, 85531, 24156, 188538, 203653, 106001, 69060, 18768,
    134894, 210524, 76489, 74045, 107688, 139813, 193391, 35936, 105898, 259759, 7745, 64256,
    78785, 233211, 71680, 562, 212316, 18707, 29775, 375, 88874, 164812, 64496, 64595, 64727,
    200282, 194773, 64481, 118357, 8797, 200060, 1162, 8427, 176485, 1029, 42804, 100924, 47936,
    100808, 29810, 26289, 134789, 205775, 106518, 84991, 96028, 76826, 88913, 111321, 64534,
    42501, 1443, 188268, 114157, 184157, 69608, 1096, 30800, 26732, 88882, 8456, 19743, 24578,
    113665, 194697, 131499, 151061, 140423, 1620, 119362, 20408, 183387, 106623, 101447, 165498,
    176811, 189420, 246620, 56075, 49080, 9146, 79294, 65656, 99802, 134565, 75214, 197634, 66560,
    190643, 89303, 95091, 246624, 72224, 142678, 20900, 102410, 45902, 114652, 161900, 110135,
    77264, 71639, 135200, 199831, 8027, 64920, 211364, 1051, 48357, 26468, 142156, 41631, 78447,
    42454, 96208, 1608, 27898, 144421, 247513, 133834, 194853, 134371, 79714, 177250, 112171,
    72184, 30905, 215110, 256398, 239838, 49312, 266491, 237261, 96673, 58602, 12881, 12082,
    56851, 122453, 216155, 12108, 34521, 204325, 189271, 125980, 28572, 50721, 33210, 56372,
    96797, 11188, 50764, 13035, 238562, 119178, 102383, 133293, 126507, 109799, 132019, 69920,
    11463, 10466, 180630, 37474, 96621, 266414, 155351, 197476, 41564, 144527, 67073, 121058,
    106474, 50864, 90376, 42695, 194317, 108388, 151849, 59058, 215567, 268590, 268458, 129615,
    268477, 192895, 270176, 13366, 242871, 269399, 4771, 228632, 196142, 266536, 270209, 269185,
    270229, 205835, 238946, 157848, 191445, 74242, 263670, 268605, 257580, 115890, 217325, 270250,
    144623, 256740, 219704, 208477, 194867, 194751, 249551, 186408, 46326, 259405, 138468, 226395,
    259415, 219600, 217749, 219717, 258488, 23383, 229201]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [32763, 193368, 74659, 66, 53761, 27179, 23899, 131354, 78676, 200116, 112822, 63878, 150233,
    204517, 212172, 181393, 43720, 214880, 46490, 24648, 165257, 78354, 36112, 41589, 1281,
    131802, 211882, 1541, 7639, 100768, 100872, 7652, 106296, 34143, 1249, 94321, 216046, 269107,
    111708, 190572, 129124, 86213, 12152, 102148, 188645, 129050, 3642, 220323, 145467, 242465,
    95483, 207514, 265788, 62075, 257933]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [40, 23899, 47254, 53761, 74659, 66, 131354, 139715, 47423, 47012, 78725, 18750, 205216, 63878,
    47293, 18804, 19045, 112822, 181393, 149247, 100554, 203635, 78354, 46490, 41595, 34030,
    226012, 45818, 896, 858, 77139, 106296, 26441, 215462, 24992, 214312, 258109, 99835, 20933,
    100768, 73734, 100872, 24540, 7652, 1249, 131802, 8755, 183889, 79201, 211882, 96130, 1541,
    183296, 269107, 136778, 133174, 9948, 1703, 48466, 55573, 21394, 129124, 57858, 12152, 119860,
    188645, 46106, 3642, 136138, 102554, 42481, 119775, 262772, 45063, 172708]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [76148, 32763, 40, 18499, 18750, 200116, 66, 47423, 75080, 47254, 7579, 46490, 45818, 189151,
    896, 77094, 8187, 69639, 47971, 85843, 269107, 129050, 3642, 58542, 146006, 164903, 242465,
    137158]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [76148, 40, 84, 23899, 47254, 18499, 47423, 131354, 205216, 47293, 74659, 88730, 18750, 19045,
    53761, 149247, 118323, 176320, 7639, 35427, 41595, 45818, 182425, 78354, 896, 858, 24540,
    24238, 69639, 214312, 8755, 136778, 9948, 55573, 69841, 57858, 99835, 119868, 3642, 42481,
    119775, 242465, 137158, 182373]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32763, 32799, 7288, 66, 23930, 18497, 78676, 203640, 35926, 26185, 193265, 18565, 24359,
    121807, 47423, 205927, 190389, 200077, 117, 24156, 200116, 220225, 131375, 134472, 35936,
    105898, 70645, 43081, 8359, 121453, 33224, 78785, 7639, 108081, 27486, 41234, 74045, 149260,
    134789, 203713, 85603, 7579, 135284, 106096, 192638, 119920, 206326, 118357, 64496, 41343,
    45525, 75080, 98695, 33947, 211364, 54838, 188268, 135035, 36866, 37602, 176823, 9680, 19550,
    69639, 76826, 164812, 48254, 183755, 1393, 24588, 183873, 752, 55858, 227065, 184157, 190474,
    140469, 1608, 9520, 49080, 10821, 20574, 190643, 70100, 48062, 100924, 1162, 8401, 8427, 1971,
    77094, 8958, 100808, 48357, 96153, 131499, 32834, 77176, 36573, 9890, 94786, 109620, 189420,
    246620, 187580, 96673, 50155, 74483, 189541, 102789, 4012, 66719, 114602, 238562, 232650,
    145200, 42636, 24819, 129042, 45902, 211922, 109791, 235606, 140739, 11510, 152339, 226539,
    220551, 36806, 11647, 145505, 90376, 42695, 70955, 59058, 192895, 86704, 4445, 225839, 140989,
    137158, 228664, 262340, 97540, 149881, 241241, 191376, 257532, 70305, 265790, 224745, 147518,
    186236, 39787, 270165, 178965, 186314, 130933, 270148, 247255, 258488, 258878]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [76148, 40, 70598, 61, 176246, 76493, 24207, 375, 7627, 1029, 1434, 71923, 211525, 79573, 44061,
    1620, 80409, 102576, 34784, 154874]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [76148, 40, 61, 70598, 193391, 79064, 71923, 24207, 18750, 111321, 131601, 76489, 375, 42804,
    8187, 1029, 94779, 79573, 1620, 37745, 80409, 177178, 114652, 177192, 151849, 268458]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [76148, 70598, 23987, 18750, 176246, 24207, 99748, 19585, 76493, 8187, 1434, 79573, 131864,
    131601, 20277, 44061, 76301, 248012, 200395, 89314, 80409, 177178, 65973, 93111, 34716,
    195830, 102576, 166172, 132112, 90721, 262162, 220774, 185072, 196213]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [76148, 40, 43537, 61, 63819, 193391, 79064, 7529, 18750, 88730, 71923, 76493, 375, 84, 94779,
    79647, 79661, 177178, 114652, 102576, 155750]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [76148, 32763, 40, 61, 18499, 7346, 43537, 47254, 121807, 84, 18750, 193265, 47423, 105940,
    193391, 190389, 134472, 23930, 132816, 117, 24156, 71923, 75080, 188538, 45525, 7639, 181432,
    76489, 232904, 74045, 134789, 375, 42804, 182425, 176485, 164812, 114157, 183296, 190466,
    85843, 64595, 45818, 135284, 8427, 77094, 8187, 69639, 211364, 1051, 89192, 36856, 77176,
    94779, 9890, 1620, 110043, 57858, 45902, 114652, 140739, 90376, 268458, 268477, 242465,
    192895, 137158, 205835]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [70598, 66, 210524, 88730, 64727, 135200, 200116, 26289, 142678, 129042, 3642, 177178, 42695,
    196142, 238946]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [7315, 210524, 88730, 24048, 64727, 135200, 26441, 34143, 200116, 26289, 33210, 42695, 235687,
    196142, 182373]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [66, 88730, 24048, 200116, 131375, 79064, 26289, 41662, 74518, 129042, 177178, 45063, 238946]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [7315, 210524, 88730, 24048, 26441, 25050, 200116, 131375, 26289, 74518, 33210, 129042, 196142,
    45063, 238946]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo5.R02.PosZ
