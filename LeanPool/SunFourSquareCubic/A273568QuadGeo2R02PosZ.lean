/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R02Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R02.PosZ
/-- Packed bitset 0 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask0 : Nat := sunMask% [
  "ffe6e7ff222fffffffffbeebff623bff33ffff3fb3ffffffff3b33ffaaffffb777ff222fff373fffaaabff",
  "e66fffffffff2763ff22a7effff6ef7676ef77f7fffefeef6676ff77f7ef66f6efff76ffffffeffefefff7",
  "77ef667fffffffef6676ffe676ef67ffff6676ffffffeffeeebf3737ffffffffbfbfff7737ffffffafbeae",
  "fff726af7e2faffeaeafb726ef3f2ffff73fef7666fff676ff77a6bf3f37ef7666ef6fe6af2f22af2ff2ff",
  "bfaaef6f6fff7ff7ffffffefff76afafabffffffafaf22ff2f2fff3fb3ef6f66ffef66af2fa2af7f22ffff",
  "ffffeeeeg14/bafaffeaabbfbbfbbfbbbfefffaaafababbfbbbbffabaeefeaafffbfbfefabaaffeeeeafab",
  "baafaeaabfaaabef66f7af2622af23f2ffbaaaef6266bf3ff3af2222eff32aaf2a23afeaaaffaf23ef222f",
  "ff3f33ef3f2affffffafa3afaf2622afa222ef76e6ef6666ff77f7fffeefef6666ff77ffef666fefff66ef",
  "eeefefeeeeeff766ef676fff7f77ef6666ffe666ff77f7ef6766ff6667efe6e6afea66ffffffffbffeefe6",
  "6ebffbffafa2f6eff766efaf67afaaeebfab76efa26fffb777efaae6ffefeeafa3eeafb666aff6e6ef66e6",
  "af6223af23f2ffbaaaef62a2bf33f3af3226eff322affa27effeeeefe766ef232fff37b3ff3333ffe666af",
  "23a2af2622ff2222ef66e6af3222afabfaffbaaaef6233ff77f7af2f22ffffffaf2a2fffffffafa322ef22",
  "2fff373fef2222fff766af2ba2af6622ef3222ffffffffaaaaff23faffbabaff622fffffffff222afffbfb",
  "ff6eefffeeeeffe76efffffffff73bff333bffe66fff23aaff262fff222affffffbf2f23bf23f2ffbbaaff",
  "6aa2bf33f3ff2222ffffaabf2e63bfaaaabfa3f2ff222fff7777ffaa3ffff666bfa3a2bfbfebbf2222ef7f",
  "e6efffe6af3ffaffbfaaef7fa2bfbffbef7feeefffaaaf3fa3afffafafbfa3efbfafff3fb3efbfaeffffe6",
  "afffaag12/ef6fe6ef6f66eff7f6fffffeff7f77ff77f7ef6767ffffffef7ff7efefeeefefeeef676ffff7",
  "77ff6766ffe766ffffffef6766ef676eg108/ef7ee6af2aa6af2bf2ffbbbaef7ba2ffffffaf2fa6g12/afa",
  "eaaefefefef2fafff3fb3ef2aa2ffeef6af2baaef6ee6bffbb3efeeeeaf2222af23f2ffbaaaef6222bf73f",
  "3af2222eff766ef6e67efaaafaff322ef222fff7777ef3222ffe666af2fa6af2622ef2f22ef66ffaf2f2fa",
  "f6bffffbaafef666fbf33ffbf333ffff33feffeffefeeg10/222fff373fff233fffe66fbf3fffaf262faf2",
  "22fef6fe7af6f22g12/ef6f22bf3ff3g10/33afafbbffafaaafaf3fffbfbfff3f33ef6fefffef66af3fa2a",
  "f2f22af2ff2ef6fe6af2222affbfafffaaaef6226bf33f3af2662eff3ffffffffefeeeeafa322ff222fff3",
  "733efaaaaffe666af23a2ef76f6af22f2ffffffafaaaabf33f7ffbaaaef62a2ffffffaf2fa3eff3a2fffaa",
  "3ffffffffa3a2ef22afff37f3ff2faaffeee6bf67b2afa6e2af62aaff6fe6ff3f33ff2ff2ffffeeff7f73f",
  "f3ff3ff2f22ffff66ff3f33ffffaaffaf22ff2f2fffbffbff2f22ffff67ff2faaff2f2aff2f22ef66e6af2",
  "226ef23f6ffffffffefeebf33f7ffaaaeeff32fffffffbfaaaeefa327ffffffff777fef2326ffffffaf23a",
  "6afaeafaf2226ff7ff7bf33b3bf33f3ffbbbfff7333bf33ffbf333ffff333ffff77bfbbbbbfb333ffbbbff",
  "f37f3ff33f3fffffffff3b3bf3f33bf3333"]

/-- Packed bitset 1 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask1 : Nat := sunMask% [
  "ff66e7ff222fffffffffbeebff6233ff33ffff3f33ffffffff3b33ffaaffffb777ff222fff373fffaaabff",
  "e66fffffffff2763ff2227effff6ef7676ef77f7fffefeef6676ff77f7ef66f6efff76ffffffeffefefff7",
  "77ef667fffffffef6676ffe676ef67ffff6676ffffffeffeeebf3737ffffffffbfbfff7737ffffffafbeae",
  "fff726af7e2faffeaeafb726ef3f2fff773fef7666fff676ff77a6bf3f37ef7666ef6fe6af2f22af2ff2ff",
  "bfaaef6f6fff7ff7ffffffefff76afafabffffffafaf22ff2f2fff3f33ef6f66ffef66af2fa2af7f22ffff",
  "ffffeeeeg14/bafaffeaabbfbbfbbfbbbfefffaaafababbfbbbbffabaeefeaafffbfbfefabaaffeeeeafab",
  "baafaeaabfaaabef66f7af2622af23f2ffbaaaef6266bf3ff3af2222eff32aaf2a23afeaaaffaf23ef222f",
  "ff3733ef3f2affffffaf23afaf2622af2222ef76e6ef6666ff77f7fffeefef6666ff77ffef666fefff66ef",
  "eeefefeeeeeff766ef676fff7f77ef6666ffe666ff77f7ef6766ff6667efe6e6afe266ffffffffbffeefe6",
  "66bffbffafa2f6eff766efaf67afaaeebfa376efa26fffb777efa266ffefeeafa3eeafb666aff666ef66e6",
  "af6223af23f2ffbaaaef6222bf33f3af3226eff322affa27effeeeefe766ef232fff3733ff3333ffe666af",
  "23a2af2622ff2222ef66e6af3222afabfaffbaaaef6233ff77f7af2f22ffffffaf2a2fffffffafa322ef22",
  "2fff373fef2222fff766af23a2af6622ef3222ffffffffaaaaff23faffbabaff622fffffffff222afff3fb",
  "ff6e6fffeeeeffe76efffffffff73bff333bffe66fff23aaff262fff222affffffbf2f23bf23f2ffbbaaff",
  "6222bf33f3ff2222ffffaabf2e63bfaaaabfa3f2ff222fff7777ff223ffff666bf23a2bfbfebbf2222ef7f",
  "e6efffe6af3ff2ffbfaaef7fa2bfbffbef7feeefffaaaf3fa3afffafafbfa3ef3fafff3fb3efbfaeffffe6",
  "afffaag12/ef67e6ef6f66eff7f6fffffeff7f77ff77f7ef6767ffffffef7ff7efefeeefefeeef676ffff7",
  "77ff6766ffe766ffffffef6766ef676eg108/ef7ee6af2aa6af2bf2ffbbbaef7ba2ffffffaf2fa6g12/afa",
  "eaaefefefef2fafff3fb3ef2aa2ffeef6af2baaef6ee6bffbb3efeeeeaf2222af23f2ffbaaaef6222bf73f",
  "3af2222eff766ef6e67efaaafaff322ef222fff7777ef3222ffe666af2fa6af2622ef2f22ef66ffaf2f2fa",
  "f63ffffbaafef666fbf33ffbf333ffff33feffeffefeeg10/222fff373fff233fffe66fbf3fffaf262faf2",
  "22fef6fe7af6f22g12/ef6f22bf3ff3g10/33afafbbffafaaafaf3fff3f3fff3f33ef6f6fffef66af3fa2a",
  "f2f22af2ff2ef6fe6af2222affbfafffaaaef6226bf33f3af2662eff3ffffffffefeeeeafa322ff222fff3",
  "733efaaaaffe666af23a2ef76f6af22f2ffffffafaaaabf33f7ffbaaaef62a2ffffffaf2fa3eff3a2fffaa",
  "3ffffffffa3a2ef22afff37f3ff2faaffe6e6bf67b2af26e2af62aaff6fe6ff3f33ff2ff2ffffeeff7f73f",
  "f3ff3ff2f22ffff66ff3f33ffffaaffaf22ff2f2fff3ffbff2f22ffff67ff2faaff2f2aff2f22ef66e6af2",
  "226ef23f6ffffffffefeebf33f7ffaaaeeff32fffffffbfaaaeefa327ffffffff777fef2326ffffffaf23a",
  "6afaeafaf2226ff7ff7bf3333bf33f3ffbbbfff7333bf33ffbf333ffff333ff7f77bfbbbbbfb333ffbbbff",
  "f37f3ff33f3fffffffff3b3bf3f33bf3333"]

/-- Packed bitset 2 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask2 : Nat := sunMask% [
  "g21/eg35/ag11/eg12/effffeeg11/ebg29/eg194/eg19/eaffffeg21/afebg11/affffffffbffbfffffef",
  "fefeg12/bg27/bfbg11/bg21/bfbfffbfffffbg11/bfbfffffffffbfbg33/eeefffeeeffbfffffefffffff",
  "efffafefffffffffafefffffffffbfffffffeg16/eeg117/efeg23/eeffffffffeaffffffefffffefffaaf",
  "fffbbfeffbeffffbffffffeeeg15/eefffffffffeg59/efffffeg17/eg26/eg16/ebg40/eeg35/bg27/efe",
  "fffeg10/eag10/eeefffeeffffefeg12/bfffbfbfffffffffbfbfffeeg36/ag20/afffffbffbffaffeg29/",
  "afffffbffeffffffffeg23/affbg29/bffbffbg14/eg11/eg68/efffffefffffeg150/efeg15/bfbfffbfa",
  "g29/bg21/afafffefffffbfag122/eg18/befffffeg10/bg16/eg11/efffffbg11/eg131/effeg29/bfffe",
  "g16/eeg11/afffffffbfffafeffeffffffbfafffefeg26/beffffffeg35/efffaeg16/eeeg21/effeg16/e",
  "fffffffffbfffffefffffffeg12/bffafeaffafffffbffbg10/effffffaffffffffafffffffeg23/eg10/b",
  "ffffffeg34/beg10/bffffffeg115/"]

/-- Packed bitset 3 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask3 : Nat := sunMask% [
  "g82/efffffeg11/eg273/bg197/bg17/bg11/bg155/efeg23/efffffffffeg13/efffafffffbfffffbg13/",
  "eg17/eg69/efffffeg17/eg43/eg41/eg81/eg11/efefffefffffefeg35/eg57/ag11/ag41/eg167/effff",
  "feg391/eg329/eg35/eg23/eg57/eg23/afffffag35/bg85/eg17/eg115/"]

/-- Packed bitset 4 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask4 : Nat := sunMask% [
  "g21/eg35/ag11/eg12/effffeeg11/ebg29/eg321/bfbg11/bg104/bg17/bg167/efeg23/eg27/aag10/be",
  "g11/eeg16/eeg137/ebg40/eeg63/efffffeg10/eag10/eeffffeeffffefeg16/bg17/eeg36/ag20/ag11/",
  "eg38/bffeg32/affbg50/eg80/efffffefffffeg150/efeg21/bfbg51/afbfffeg149/bg229/bg33/eg11/",
  "efeg15/efeg34/eg35/efffbeg17/eeg41/eg15/eg23/effeffaffffffffbg10/eg15/bfffffffeg23/eg1",
  "0/bg41/beg17/eg115/"]

/-- Packed bitset 5 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask5 : Nat := sunMask% [
  "g88/eg237/eg19/eg27/bfeg33/efeg159/bg17/bg167/efeg23/efffffffffefffffffefffffefffeffff",
  "fbfffffbg13/eg87/efffffeg61/eg41/eg93/efefffefffffefeg93/ag11/ag41/eg71/bg95/efffffeff",
  "fffeg385/efffffeg323/eg35/eg21/efeg21/eg35/eg23/afffffag35/ag49/eg169/"]

/-- Packed bitset 6 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask6 : Nat := sunMask% [
  "g82/efffffeg11/ebg29/eg436/eeffffffffeg11/ag31/eg17/eg117/efeg23/eeg16/efffffffffaffff",
  "fbffeffbg13/eeg16/eg137/ebg40/eeg80/eg11/efffffefffffefeg35/eg36/ag20/ag11/affeg29/aff",
  "fffbffeg32/bg38/bg14/eg11/eg68/efffffefffffeg152/eg17/bfffffag53/ag11/ag142/eg228/bg47",
  "/eg11/afffffeg34/eg35/eg23/eg21/eg35/eg23/affaffaffffffffbg17/affffffffag31/eg17/eg35/",
  "eg17/eg115/"]

/-- Packed bitset 7 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask7 : Nat := sunMask% [
  "fffffffffbbg10/eg18/bg10/bbffffag11/effffffbffffeaffffeeg11/ebfffbbffffffeg15/efeg14/e",
  "eg17/efeffffffffeeg22/effffffefeg11/eg14/bfbg24/eg11/effffffffbg14/eg11/effffbg238/bg1",
  "1/eeeffbfffffaaafffffffffbfbfffffffffefefffffffffbfbfffffaeffffffffbffffffeaeffbbbg111",
  "/eeeffffbg17/eefffffffffbbg10/afffffaaefffffffffbeg11/aeg16/eeg17/bbffffffffbfbbffffff",
  "ffbffbg11/bg26/bfbbg17/bffffbbg28/ebg16/efffffffffbg13/eeffbg23/bffaffffffffbg11/bbg11",
  "/efffffeafffffffffaaafffffffffeeffffeeefffefeg11/bffffbbfffffffffag127/eg17/afffffaaff",
  "bfffffffeffffffbffbfbfffffag15/bfbfffffaeffffeffffffeg14/efeeg50/efeeffefeeffeg13/eg13",
  "6/eeefffbbffffbfffffbbbfffbaag10/ag16/eaeffffeg11/bbfffafbfffefffffffafffffffffbfbg15/",
  "bffffbbfffffbfbg26/bbg23/bfbg20/bfffffeeg17/aafffffeg10/bbg15/eeg11/ag11/bbfffeeeg10/e",
  "bffffbbg118/bfbfffffffffag13/bg23/efffffffffafffffffbfffffeg11/afffefefffbg22/bfbbffff",
  "aag17/afffebg11/eeffbeg17/eeffffffafffeeeg117/eeffffbbg17/eg10/aag23/eg16/bag16/eaffff",
  "bbg109/"]

/-- Packed bitset 8 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask8 : Nat := sunMask% [
  "g21/eg29/bbffffag11/effffffbffffeaffffeeg11/ebg11/eg17/eg14/eg62/eg26/bfbg45/bg14/eg11",
  "/effffbg255/bfffffeg13/bfffffffffefefffffffffbfbfffffag16/eag117/efeg51/aag10/beg29/ee",
  "g137/ebg40/eeg29/eg33/efffffeg10/eeg11/effffeeffffefeg11/bffffbbg155/bfffffbaffbg41/bf",
  "bffffffeg11/eg68/efffffefffffeg150/efeg15/bfbfffbfag57/efffffffeg122/eg18/bg34/eg12/bg",
  "11/bbfffeg13/bg150/bg33/afffffffbfffffeg11/efffefeg34/bg35/eeffbg18/eeffffffeffffeeg11",
  "8/eg34/bg41/bag17/ag115/"]

/-- Packed bitset 9 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask9 : Nat := sunMask% [
  "g21/eg29/bfffffag11/effffffbffffefffffeeg11/effffbbg22/eg16/eeg17/eg11/eg58/bg38/effff",
  "ffffbg14/eg255/bg22/efeg33/bfbffffffeg16/befffbbg136/eg30/eg10/eg30/eg27/bffbg50/bffbg",
  "23/bg28/ebg16/eg23/eeffbg23/bffag33/efffffebfffffffffeeg16/eeefffeg13/bffffbg10/ag145/",
  "bfffffbag28/bg15/bfbffffffeg11/eg68/efffffeg174/bbffffbbag10/eg23/eg22/efffffffag33/bg",
  "35/bg23/bg47/bg47/bg11/bg18/bffffbbg168/eg23/eg11/efffffeg34/bag21/eg12/eeffbg18/eefff",
  "fffeffffeeg153/aeg40/bg18/affffbg110/"]

/-- Packed bitset 10 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask10 : Nat := sunMask% [
  "g40/bg35/bfffffafffffeg11/ebg29/eg14/eg89/bfbg45/bg31/bg261/eg11/bg23/bfbfffffag17/ag1",
  "17/efeg23/eg21/eg17/bg31/eg27/bfbbg11/bg38/bfbbg52/ebg40/eeg29/ag50/efbfffffffffefffff",
  "efffffefeg11/bfffffbg155/bfffffbeg20/bg25/bffffffeg11/eg68/efffffeg158/eg17/bfffffag53",
  "/bg11/ag122/eg19/afffffeg11/bg15/eg29/eg13/bg150/bg41/bfffffeg11/afffffeg26/bfbbffffaa",
  "g34/eeg22/effffffaffffeeg118/eg23/eg53/ag17/ag115/"]

/-- Packed bitset 11 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask11 : Nat := sunMask% [
  "g10/bg29/bg41/afffffeg11/efffffbg24/eg14/eg20/eg41/eg26/bg47/bg293/efeg33/bfbfffffaeg1",
  "6/beffbfbg111/efeg23/efffffffffbg29/bg31/eg17/bbffffffffbfbbg50/bfbbg52/ebg16/eg23/eef",
  "fbg23/bffaffffffffbg11/bg19/efffffffffafag15/efffffefeg11/bfffffbfffffffffbg151/aeg10/",
  "eg33/bfbfffffaeffffeffffffeg68/efffffefeg17/eg138/eg16/bbffffaag10/eg23/eg12/bg17/ag32",
  "/bffffffffbg26/bg26/bg20/bg31/eg27/eg25/bfffefeg11/bfffffbg168/eg23/eg17/eg34/aag34/ee",
  "ffbg19/effffffeffffeeg118/efffffbg29/ag23/eg17/ag17/afffffbg109/"]

/-- Packed bitset 12 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask12 : Nat := sunMask% [
  "g10/ag11/eg53/bfffffabffffeg17/efffffffef7f7g12/eff6f7g25/effffeg18/effffeffefffefffff",
  "ffff7g15/bf3fffffffffbfbfff7f3g17/afefff6fffffffffbf3fefbfffffff7fffff6fffff7fffffafbf",
  "3f7fef7f6fef6ffeaf2f6bbffffbffffaaef6f7g13/efff7fafafefffffffafff3effaffffffffbefff7ef",
  "fefffffffffbf7f2ag124/aafffffbffffefffffeeg10/bbffffbg35/ag11/efffffag117/efeg18/eefef",
  "feffffffefefffefff6fefff6fffeffebfbffeffafffffff7fefffeeg12/bfff6effffeg11/2baffffbfff",
  "fffefffabfffffbffff3fefffafafff6fefffffefef6fffefffffbfbbffff7fffffffafffafbf2f2bfffff",
  "fef7ffeef7f6eeffffeffffeaef7f7fffffffefff7g19/efffaeg10/7fefffaaffffffefffbfffffffeg15",
  "/bffffffaffffffff6g13/3fffffffffefefffeffeffefeg11/bbfffffbffefeffffffbffef2g15/bfebff",
  "fffaffffffffefeafffffbg14/af6fffbffeffaffaffbg26/affffebffaf6fffffeg15/bfafefffabg16/b",
  "fafffefafffffafffabefbfffffffbfefffaeffffefafffaag24/eg25/eg15/efefffefefefffeg19/eg11",
  "/efffffeg109/ef7ffeaf6ffeaffffefffffbff7ffbffffffefeg20/befefffefeffffffffbfffffafffff",
  "fbffffafffffebg113/ef6fffff6f3fafffffffffafef6f6fffffffbfff3fffffbfffffffefeg11/eg17/e",
  "fffffffffbf6f2fff6feg113/eeffff2ffffffaffffbbffff2ffffffbffff7g18/eg16/3ffffffeg10/abf",
  "ffffeg28/bfffefag17/bg17/afeg15/afffefefbg11/af6fefff6fffff3ffbfffffeffffffff7g11/eg11",
  "/bffffffffaffaffaffafffffbffbg17/affffffff2fffff7fffff7f7ffffffeg11/eg10/bfffff2g12/ef",
  "fbf2g11/7fffff7eg10/afffbfafff3f6fffffffbfffffbffffbffbfffff7ffbbfffffbfffffffff7fffff",
  "ffbfbffbbfbf7bffbfffffbffbg17/bffffffbf3f7f"]

/-- Packed bitset 13 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask13 : Nat := sunMask% [
  "g10/eg11/eg65/eg25/eg47/eg73/bg27/eg19/bg27/bfbfffefffffffefffafbfefbfffffffffefeg17/e",
  "fffffafbfefffffffefffffffafffffffffefffffffefffffffffbg337/efeg19/eg11/efefffefffeffff",
  "fffffefffbfbfffffbg13/eg17/eg17/efeg11/efffeg19/efffefefffffefefefffeg29/efeg13/efffeg",
  "11/efeg11/eg23/eg97/efefffefffffefeg33/efeg119/eg17/efeg23/afffefafffffefffefffbffffff",
  "fffeg83/efefffefefffffeg153/afefffag23/efeg29/eg243/bg255/eg35/efeg15/efffefeg21/eg35/",
  "eg23/efffffeg35/eg49/eg73/bg17/bg23/bfbg11/bg33/bfbfff"]

/-- Packed bitset 14 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask14 : Nat := sunMask% [
  "g10/ag71/afffffeg42/eg104/bfbfffffbg39/bg29/bg11/efffffafebg10/aaffeg23/ag13/beffbffff",
  "ffffbfffffeffeg13/bbg124/eeg16/eeg16/bg35/ag17/ag117/efeg21/eg19/eg15/bfffffbg13/eg17/",
  "eg17/eg17/eg17/eg15/efefffeg44/effffeeg10/ebg40/aeg68/eg13/bfffffffffefffffefffffefeg1",
  "2/bfffffbffeffffffffbffefeg15/bffbg14/effafffffbg14/afffffbfffffaffeg29/bfffffbffaffff",
  "fffeg17/affffffbg16/bg17/abffbg14/effffeffffffag68/efffffefffffeg152/efffffeg11/bfffff",
  "bg29/bg23/ag11/ag122/efffffeg13/afffefeg11/bfffffbfffffffffeg29/eg13/bg150/bg47/eg11/b",
  "fffffeg28/bfffefag35/ag17/afffefeg27/bffbg26/eg11/bffffffffbffafffffafffffbffbg17/afff",
  "fffffag43/bfffffag53/ag36/bg26/bffbfffffbffbfffffbffbg17/bffffffffbfff"]

/-- Packed bitset 15 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask15 : Nat := sunMask% [
  "g10/eg11/eg65/eg25/ef7f7g12/eg30/eg31/efffefffffffff7g17/7g17/7g37/eg29/bf7g11/6ffeef7",
  "f6fbffffbffffeeefff7g13/eg21/7effeffffffffbefff7effefffffffffbf7ffbg124/eefffffbffffef",
  "ffffeeg52/eg11/eg123/efeg19/eg11/efefffefff6g13/bfffffffeg13/eg13/bfffffffffeg11/efaff",
  "ffbffffffefffebfffffbg18/efffffffeg14/bg16/eg15/7fffff7g19/7g11/7g42/bg64/7g15/efffffe",
  "g23/eg11/ef6g17/eg17/ebfffffbg29/eg34/ebffff6fffffeg17/efeg29/ag10/beg11/efffeeffffeg5",
  "7/eg17/efffefefffffeg19/eg17/eg111/7ffeef6ffeaffffeg11/bffffffefeg20/bffffffefeg14/aff",
  "ffffbffffeg132/bg83/bg123/eeffff6g17/6ffffffbffff7g42/eg10/effffffeg34/eg37/eg15/efffe",
  "feg15/efefffeg14/eg20/eg20/bffefffffeffffffffbg17/effffffffefffff7fffff7g20/eg16/eg47/",
  "efffffffff7feg13/bffffbg11/bbg23/bffffbg17/bg24/bf7f7f"]

/-- Packed bitset 16 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask16 : Nat := sunMask% [
  "g10/eg11/eg59/efffffeg25/ef7f7g12/eg30/effffeg40/7g29/bg23/eg19/eg27/afbf7fffffffffef6",
  "fffef6f6fbfffffffffaaefff7g13/efffffffefffffffffeffffeffeffffffffbefff7fffefffffffffbf",
  "7f2ag124/eeg10/efffffeeg16/bg35/eg11/efffffag117/efeg19/eg11/efefffefffeg13/bfffffffeg",
  "13/eg17/6fffffeg11/6g13/efffabfffffbffff3fefffefffffffefffffefeg19/7g11/ag15/7g20/bfff",
  "f7g11/7g53/bg53/3g15/effeffeg23/efeffffffbffff6g17/eg17/effffffbg23/efffffag29/bfffffb",
  "ffff6fffffeg17/afeg21/bfffffffafffffaffffbg12/efffeeffffeg57/eg17/efffefefffffeg19/eg1",
  "7/eg111/7ffeefeffeeg10/bfffffbg29/bffffffffeg14/eg11/bg122/6fffff6g13/afffff6fffffffbf",
  "ff3fffffbfffffffffeg39/bf6f3fff6g115/eeffff6g12/bffff6ffffffbffff7g18/eg23/eg10/abffff",
  "feg28/bfffffag17/bg35/efffefefbg11/afffeg39/eg20/bffefffffeffffffffbg17/bffffffffeg32/",
  "eg16/ag36/eg10/ag11/eg13/bg16/bbfffffbg17/bffffbg17/bg17/bffffffbf7f7f"]

/-- Packed bitset 17 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask17 : Nat := sunMask% [
  "g10/ag12/bg16/bg41/efffffeg11/ebffffefefffffeg16/eeffffeffffffefeg15/effffeg32/effffff",
  "ffeffffffeg19/bfbfffffbg17/efag11/efffefffbfffffffffefffeg11/afbfbfffefffeg217/efeffff",
  "fffffag11/efffeebffffbafafafffffbfafafffafeffeffffffffbfffffbffbefffefffffffefefefbfaf",
  "ag13/efffeeg10/efefffefffffffefefefefffefffefffeffffeeffffeg12/efffeeffefefffffffffefe",
  "effffffefefefffffeg13/efffefbfffffffbfffefffefefag17/bg17/efefbfafefffffeg17/bbbffffbf",
  "fbfbbffffffbffffbffbfbfffffbg27/bffbg12/bfbfbg11/bg11/eeeffffeffffeaefffbfffffffefffef",
  "ffffffefbfffffffffefffeeffbfffffbfffefffeeffffffefbfbaffffffefbfbfffffffffbfaeg16/efff",
  "ffffffafafffffffffefffffefffffefeeg20/efefffbfbbffffffffafeg113/efffffeeffffffffbfafff",
  "ffaeg10/efffffbfffbg13/efffbg13/eeffffeeffffaeg48/efffeg13/efefffffefeg17/efffefeg13/e",
  "fefeg113/eeefbfaeg10/bbefffaag26/bg17/bffbefffeeffeffeffafaag10/bg13/bffffbffbfbfffffb",
  "bg26/bg33/bfffbfbfbfbfffffbfffefffffffbg11/afffffefffffffbfffbfffffbfffffffffeg29/efff",
  "ffffffbfefbfbfffag115/afffaabffffag12/bffffbefffefeg11/effffeg17/beffffefffffeafffaaff",
  "fffebg11/afffafbfffffffbfbaefffaaffffffffafafffffag15/efeeg16/eeffefeeffefbaffffffafff",
  "ag113/efffffeefffffeg10/eeg10/efffffag12/effffeg17/eeg10/afffffafffffafffffffbfbfbfbff",
  "ffbffbfbfffffbbbfffffbfbfbfffffbfffffffbg13/bfffffbg19/bbbfbfffbfbfbf"]

/-- Packed bitset 18 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask18 : Nat := sunMask% [
  "g10/bg29/bg41/efffffeg11/ebg29/eg35/eg68/bfbfffffbg39/bg13/eg15/bg253/eeffffffffeg11/b",
  "g23/bfffffffeg15/afag117/efeg45/eg17/bg31/eg17/bbffffffffbfbg12/bg38/bffbg52/eag40/eeg",
  "29/ag40/efffffffffefbfffffffffefffffefffffefeg21/efeg131/eg17/afffffaeg20/bg13/efffbg1",
  "3/eeffffeffffffeg68/efffffefeg156/eg17/bfffffag47/bfffffeg11/ag122/eg19/afffffeg11/bg1",
  "5/eg29/eg13/bg150/bg23/eg17/bfffffeg11/afffffeg26/bfbfffffag35/eg23/eg191/eg35/ag15/bg",
  "11/bffffffffbg38/bfffffbg29/bfff"]

/-- Packed bitset 19 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask19 : Nat := sunMask% [
  "g10/bg29/bg41/efffffeg11/eg30/eg14/eg20/eg70/bfffffbg35/eg17/eg11/eg267/efag41/effffff",
  "fffefefffefbg29/efffffefffffffffefefffffffffeffffffffefffffeg16/eeg14/effeffffffffefeg",
  "23/eg21/eg37/efffefefffffeg17/bbg10/bbg53/bg52/efffffbg11/eg23/eeg16/eeg10/beg10/bg39/",
  "efbg15/efffffefeg21/efefffffbg149/aeg10/eg41/eeffffeeffffaeg68/efffffefeg17/efffffeg13",
  "1/eeg16/bbffffaag47/bg11/effffaag10/bg30/bg106/eg27/eg29/eg13/bfffffbg168/eg23/efffffe",
  "g11/eg28/baffffaag34/eeg22/eeffffbag214/bfffffbfffffbg23/bfffffbbg10/bg65/bf"]

/-- Packed bitset 20 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask20 : Nat := sunMask% [
  "g82/efffffeg17/efffffffeg16/eg30/effffeg70/bg71/afbfffffefffeg245/eeg10/bfffffbg35/eg1",
  "1/eg123/eg21/efffffbg11/efffffffeg39/bg28/bg10/bg12/bffffbfffffbg30/bg12/bfffbg36/bg70",
  "/bg53/bg15/efffffeg23/efeg138/eg10/bfffffbg17/bg42/effffbg49/efffeg15/efffffeg23/efeg1",
  "7/eg132/bfffffbg47/beffffefffffeg128/eg25/efffffffbfffbfffffbfffffffffeg29/efffffffffb",
  "fefbfbfffeg115/afffffbffffag12/bffffbffffefeg11/effffeg17/beffffefffffeafffaffffffeg28",
  "/bfffffag17/bg35/efffefefffffbfffffffafffeg126/eg11/eg53/eg36/bffffbg11/bbfffffbg17/bg",
  "41/bfffffbfffff"]

/-- Packed bitset 21 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask21 : Nat := sunMask% [
  "g23/bg58/efffffeg11/ebg29/eg106/bg71/afbg255/eebffffbbfefag13/bfeffeg17/bffffeg11/eg35",
  "/efffffeg21/effffffffefffffeg16/eeffefeg12/effffffffeg27/bg19/eg68/bg10/bbffffffbffffb",
  "g41/bg28/bg147/efbg15/efffffeffeg20/efeg156/eg59/eg74/efffffeg19/efffefeg150/bfffffag4",
  "7/bffffffffeffeg108/bfffffbg13/eg33/bg19/eg29/efffffffffbfefbfbfffbg115/bfffffbg27/eg1",
  "8/eg23/efffffebfffaffffffeg12/bg15/baffffaaffffffffefbg21/effeg16/eeffefeeffffbg138/eg",
  "11/eg29/eg23/eg41/bffffbffffffbg10/bg65/bf"]

/-- Packed bitset 22 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask22 : Nat := sunMask% [
  "faff88fbf9f9fbfbfffbfbfbfefcccfffccffbf999fefcfcfafef9fffaaefffdccfffcc8fffffffff888fa",
  "f888fefffcfaf988fff99bfa8888fbbbbbfbdb99fbfaaafa8888fb9d9ffb8889feccfdfa8cf8ffaaaeffdd",
  "ddfb888cfa8c8ffbf888fb8f88fa9fa8fa8988ff999bfa8888fb9fb9fffffffbbbbbfa8998fbfcfffb9889",
  "feccfcfaaeffffaaafffcdccfbaaaafa8c8afff888fa88f8fa8ca8fb99fdff999bfa8f89fbdfb9faefeaff",
  "afaaffffffffcfcffb8f89fecffcg14/cfccfbffb9faffcaffffeefa8ff8fa8facfa8f88ff9f9bffcfccff",
  "9fb9ffcfccffafafff8f88ff9f9fffcfddffcffcff8ff8ffbfbfffeffeff8f88ff8f8affff88ff8f88ffaf",
  "a8ffaf88ffdf9ffaaaaaffffffffcaaffffffffacfa8fb8caffb88a9fffffffedcfcffaaaeffcdfcffafa8",
  "ff8caafbf8a8faa8a9fe8de9fa89baff9bbbfeccecffdffdffdfdffeeeeefefcccffcccfffcccdfefcfcfe",
  "ccfcfffeeeffcdfcffccfcfecccefffeeefeccccffcceffecfccfffffffa9888fb99b9fffffffebaaaffba",
  "aafbfc8fffbfbbfedcfcfb9cf8fffffffffdddfb9c88fbdc8afffffffa9888fa9ca8fafbaafffffffb9f99",
  "fb9fb9fbdffdfbbfbbfbdd99ffffffffdfddffddfdfb9dffffbfffffdddfff9d99fbbfbbfbfd99fbbd99ff",
  "fffffb9d99ff9d9bfb9fbffb9fbdfacfacfaffaffbbfbdfbafaffb8fadfeeffefaaffcffafaeffcfecfbbf",
  "aefacfaefbffaefffffffaafafffffffff9fbffa9aa8fb9bbdfffffffaabaafa9fa8fffffffb8eadffffff",
  "fa8ef8ffaeeeffcfecfb8aa8fbffbbfbffa8feceeffaaea8fb9bb9ff9bfbg109/a888cfb99b9fafa88ffff",
  "fffa8f88fffffffbc8c9ffddfdfaaefaffaaaefffdccfb8888fa8c8afbf888fb888cfa8ea8fa8989ff9d9f",
  "fac889fb99b9fada8ffbbbbffa988cfb8c8ffb88a9feccfcfa8cf8ffaaaeffcdecffccccfb9d9bfbfc88ff",
  "8888fa8ca8fa8988ff999bfecf88fffffffecb98feaaaaff8888ffafafff8aa9feccfcfe8cf8ffaeaeffdd",
  "ddfffacafe8cfafff888fe8888fe8caafeefbeff999fffaaaafffffffffbb9ffbbbbffa888ffeefffff889",
  "ffffffffacf8ffaaeeffedcfffecccffbd9bffffffffa888ffaca8fff988fff99bfb99ddfb9g10/bbbfffb",
  "99f9fb9fdffb99d9ffddfdfbddfdffbbfffffffffb99d9ffdddffbf9d9fffffffbfdf9ff99d9ff99dbfff8",
  "88ffd9bbffceccfffafaffcfecffffffffe8c9fffcfcffffffffebbefffdccffeaaaffdddefff888ffd8a8",
  "ffffffffcd98fff99bfa8f88fb9fb9faefaag13/b9fdffbff99ffdffdfa8ff8ffafaeffcfecfb9f99fa8f8",
  "affff88fffffffa8fa8fa8f8dff9f9bfeddccfbbbbffafb8dfabbaffabbaeff9d8fffddcdg16/eefffdcff",
  "b999dfa9d8efbff8cfb999dff9dadfedfccff99dffa8988fbd9f9faca88faaaabfa8888fbac8ffb9899fec",
  "ffcfa8cf8ffaaaeffcfccfbaf8cffcf8afbf888fa888afafcaafa8988g14/bbbbfaeeaafeeeeefefeeefba",
  "fafffeaabfeeefeffffffffaafeffffeefbaeaaffbeaafbfaabfeeaaafaaeeafaabaaffbbbbfa9a9bfb99b",
  "bfbdf9afababafa98fafb9d9ffbb99bfefeg10/bffeffdddefb9abafe9edafbf89afa99bffabcbafa999ef",
  "fbfbbfb9999fb99bdfbfbbbfbbbbbfbf999fb9f9ffb9999fffdfdffddfdfffbbfffdfddfb9999fb9d9ffbf",
  "d99ffd999ffddfdfb9d99ff999b"]

/-- Packed bitset 23 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask23 : Nat := sunMask% [
  "faff88fbf9f9fbfbfffbfbfbfefcccfffccffbf999fefcfcfafef9fffaaefffdccfbf8c8fffffffff888fa",
  "f888fefffcfaf988fff99bfa8888fbbbbbfbdb99fbfaaafa8888fb9d9ffb8889feccfdfa8cf8ffaaaeffdd",
  "ddfb888cfa8c8ffbf888fb8f88fa9fa8fa8988ff999bfa8888fb9fb9fffffffbbbbbfa8998fbfcfffb9889",
  "feccfcfaaeffffaaafffcdccfbaaaafa8c8afff888fa88f8fa8ca8fb99fdff999bfa8f89fb9fb9faefeaff",
  "afaaffffffffcfcffb8f89fecffcg14/cfccfbffb9faffcaffffeefa8ff8fa8facfa8f88ff9f9bffcfccff",
  "9fb9ffcfccffafafff8f88ff9f9fffcfddffcffcff8ff8ffbfbfffeffeff8f88ff8f8affff88ff8f88ffaf",
  "a8ffaf88ff9f9ffaaaaaffffffffcaaffffffffa8fa8fb8caffb88a9fffffffedcfcffaaaeffcdfcffafa8",
  "ff8caafbf8a8faa8a9fa8de9fa89baff9bbbfeccecffdffdffdfdffeeeeefefcccffcccfffcccdfefcfcfe",
  "ccfcfffeeeffcdfcffccfcfecccefffeeefeccccffcceffecfccfffffffa9888fb99b9fffffffabaaaffba",
  "aafbfc8fffbfbbfedcfcfb9cf8fffffffffdddfb9888fb9c8afffffffa9888fa9ca8fafbaafffffffb9f99",
  "fb9fb9fbdffdfbbfbbfb9d99ffffffffdfddffddfdfb9dffffbfffffdddfff9d99fbbfbbfbfd99fbbd99ff",
  "fffffb9d99ff9d9bfb9fbffb9fbdfacfacfaffaffbbfbdfbafaffb8fadfeeffefaaffcffafaeffcfecfbbf",
  "aefa8faefbffaefffffffaafafffffffff9fbffa9aa8fb9bbdfffffffaabaafa9fa8fffffffb8aadffffff",
  "fa8ef8ffaaeeffcfecfb8aa8fbffbbfbffa8feceeffaaea8fb9bb9ff9bfbg109/a888cfb99b9fafa88ffff",
  "fffa8f88fffffffb88c9ffddfdfaaefaffaaaefffdccfb8888fa8c8afbf888fb888cfa8ea8fa8989ff999f",
  "fa8889fb99b9fada8ffbbbbffa988cfb8c8ffb88a9feccfcfa8cf8ffaaaeffcdecffccccfb9d9bfbf888ff",
  "8888fa8ca8fa8988ff999bfe8f88fffffffecb98feaaaaff8888ffafafff8aa9feccfcfe8cf8ffaaaeffdd",
  "ddfffacafe8cfafff888fe8888fe8caafeabbeff999fffaaaafffffffffbb9ffbbbbffa888ffeefffff889",
  "ffffffffacf8ffaaeeffedcfffecccffbd9bffffffffa888ffaca8fff988fff99bfb99ddfb9g10/bbbfffb",
  "99f9fb9fdffb99d9ffddfdfb9dfdffbbfffffffffb99d9ffdddffbf9d9fffffffbfdf9ff99d9ff99dbfff8",
  "88ffd9bbffceccfffafaffcfecffffffffe8c9fffcfcffffffffebbefffdccffeaaaffdddefff888ffd8a8",
  "ffffffffc998fff99bfa8f88fb9fb9faefaag13/b9fdffbff99ffdffdfa8ff8ffafaeffcfecfb9f99fa8f8",
  "afbff88fffffffa8fa8fa8f8dff9f9bfeddccfbbbbffafb8dfabbaffabbaefb9d8fffddcdg16/eefffdcff",
  "b999dfa9d8efbff8cfb999dff9dadfedfccff99dffa8988fb99f9faca88faaaabfa8888fbac8ffb9899fec",
  "ffcfa8cf8ffaaaeffcfccfbaf8cff8f8afbf888fa888afafcaafa8988g14/bbbbfaeaaafeeeeefefeeefba",
  "fafffaaabfeeefeffffffffaafeffffeefbaaaaffbeaafbfaabfaaaaafaaeeafaabaaffbbbbfa9a9bfb99b",
  "bfbdf9afababafa98fafb9d9ffbb99bfefeg10/bffeffdddefb9abafa9edafbf89afa99bffabcbafa999ef",
  "fbfbbfb9999fb99bdfbfbbbfbbbbbfbf999fb9f9ffb9999fffdfdffddfdfffbbfffdfddfb9999fb9d9ffbf",
  "999fb9999ffddfdfb9999ff999b"]

/-- Packed bitset 24 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask24 : Nat := sunMask% [
  "fffffffffbfbfffffffffbfbfffeeg11/bg16/aag10/eeg10/afffffeeg10/beffffbbbg21/efeg14/eeg1",
  "1/efffffefeffffffffeeg19/eg20/eeg16/bg23/eg12/affffefffffbg12/afffffeffffafffffbbg239/",
  "beg15/afffffafag15/efeeg14/bfbffffbfeffffffffafffffbbbffffbbg112/eeffffbbg16/aag11/bg2",
  "8/eafffffbg10/eeg10/bag15/bfbbffffffffbfbbg46/bfffbfbbfffffbg34/bfffffeeffffafffffbfff",
  "efffffafaffffffeg10/afffffeeffbfag21/bg13/bffffeefffbbbfffffffffbbafffffafffffffffaeag",
  "10/effffeeefffefefffeaffffffbfffffffffeeffffag12/bg127/eg10/bg27/efbg15/bfbffffffeffff",
  "feffaffeg14/efeg27/eg11/effeffffffffefeeffefeeg26/efffffefeg118/efefffffffffbfbfffbbbf",
  "ffaaafffffffffbag16/bffffffeffffeefffffbbg17/ag20/bg11/bbfffffbfbg26/bbg23/bfbg11/bffb",
  "bg11/eeg10/eeffffaffffffeg28/bffffffeffffbag10/bfffffeefffffffffefbffffbbg117/bg11/bg1",
  "1/bg25/eeffffffffbg14/effffffffbfffffffeg23/eefffffffffaaaffffffffbbbffffffefffeg12/ee",
  "ffbfafffffbbfffffffffeeefffffeffbbag118/efffffbbbfffffafffabafffefefffffffffbbg28/abg1",
  "0/bfeg15/bbg115/"]

/-- Packed bitset 25 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask25 : Nat := sunMask% [
  "g57/eg11/eg11/efffffeeg11/eg28/eg35/eg11/eg58/bg47/bg23/bfffffbg240/bg22/afeg33/bfbfff",
  "fffeffffffffbfffffbfbffffbbg136/abg40/eg17/eg12/ag30/bg53/bg52/eg15/afeg17/efffffeeffb",
  "g23/bg43/bfffffffffaeeg16/eeg17/bg15/ag12/bg138/bg27/efbg15/bfbffffffeffffffffaffeg68/",
  "effeffeffeg32/eg138/bbbfffbfbfffffffffbeg16/bffffffeffffefffffffbg17/ag33/bfffffbfbg27",
  "/bg23/bg41/efffffag35/bffffffeffffbg11/bfffffeeg11/bffffbbg129/bg38/effffffffbg14/eg52",
  "/bbg21/eg12/eeffbg18/eefffffffffbfeg137/bg16/bg41/bg18/bg115/"]

/-- Packed bitset 26 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask26 : Nat := sunMask% [
  "g11/bg11/bg33/eg11/eeg10/eg18/effffffbg152/eg17/efffffbg12/ag10/bfffffbbg264/eg33/bfbf",
  "fffffeffffffffbfffffbfbffffbbg119/bg16/eg41/eag29/ag30/bg53/bfffffbg62/afeffffffeg10/e",
  "fffffeeffbg23/bg23/bbg28/aeg16/eeg34/bg12/bg166/efbg15/bfbg15/bg246/bfffffbfbfffbfbfff",
  "ffffffbg17/bffffffeffffeefffffbbg38/bg20/bg26/bg41/bg24/eeffffag35/bffffffeffffbag10/b",
  "g16/efbffffbbg167/eeffffffffbg14/effffffffbfffffffeg23/eg12/bg17/eg16/eeffffafffffbbg2",
  "1/bag125/bbfffffffffafag57/bfeg15/bbg115/"]

/-- Packed bitset 27 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask27 : Nat := sunMask% [
  "g23/bg16/bg29/eg17/eg11/efffffbbg23/eg14/eg20/effffffffeg20/eg38/bg47/bg29/bg263/afag3",
  "3/bfbffffffeffffffffbfffffbfbfffffbg113/efffffbg17/ag41/afffffbg11/eg11/ag30/bg46/bfff",
  "ffbbg58/bfffffffffbfag23/eeffbfag21/bg13/bfffffffffbg19/bfffffffffafag15/efefffeg13/bg",
  "15/ag151/bg27/efbg15/bfbffffffefffffeffaffeg14/efeg51/efeeffefeeg155/eg17/bffffaag10/b",
  "g23/efffffefffffbbg17/eg32/bffffffffbg26/bg41/bg13/eg23/eg41/ag17/eg11/bfffffbg168/eg2",
  "3/eg52/bbg34/eeffbfag17/eeffffffffbfeg125/bbg17/eg10/bg42/eg16/bg115/"]

/-- Packed bitset 28 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask28 : Nat := sunMask% [
  "g11/bg11/bffffeg11/bg17/ag41/effffffbg152/eg17/efffffbg23/afffffbg263/afag15/efeeg14/b",
  "fbg15/afffffbfbfffffbg119/bg29/bg29/ag29/ag30/bg53/bg47/eg20/bfeg17/efffffefffbg23/bg2",
  "3/bg29/ag17/eg11/eg23/ag179/efbg15/bfbg15/ag59/eg11/efeeffefeeg167/bfffffbffffebg34/ef",
  "ffffefffffbbg59/bg26/bg79/eg35/efffffag27/efbfffffbg167/eeg23/eg16/eg24/eg11/bg34/eeff",
  "ffag29/ag125/bbfffffbg22/bg42/eg16/bg115/"]

/-- Packed bitset 29 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask29 : Nat := sunMask% [
  "g11/bg11/bfffeg12/bg16/ebffffffeg17/bg23/bg116/bffbfffffffffbfbfffbg16/eg17/efffffbag1",
  "1/ag10/aeffffbbfffffffbg116/bffbffffffffeffffffffbffffbg12/eg10/bfffeffeffffffffafbaff",
  "fffafffffaffag13/bg41/bg16/bfeg16/bffffbfag21/bbbg118/bg16/effffffbfffffbg28/ebg22/eff",
  "ffffbg30/bg53/bfffffbg32/bg29/affffffffeg20/bfffffeffefffffeffffffffbg23/bbg10/eg17/ae",
  "g16/eeg10/aag22/aeg11/bg118/bg47/efbg15/bfbg21/eg20/bg65/bfffffbg23/bg17/affeffeg14/ag",
  "35/bffag11/bffafffffeg24/bbbfffbfbfffafbfffffffffbg16/bbffffefffffeeffffffbbg14/eeffff",
  "fbbg63/bg72/ag35/bg12/bg10/bg16/efbffffbbg12/bffefbag22/bg15/afbfffeffeffbfffffag23/ef",
  "ffffffbbg124/bag11/bffffbfffbbbffffffeffffffffbbbffffffeffffbfffffbag21/bbg27/eeg22/eg",
  "11/eeg10/eefffffefffffeg10/eeg24/bbffffbffffafafffafbffffbfffbfbg24/effbbbfffbefefffbf",
  "eg15/bbg115/"]

/-- Packed bitset 30 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask30 : Nat := sunMask% [
  "g57/eg202/eg23/bbg11/bg16/bbg145/bg28/bfffeg11/bffbfffffafffffeg16/bg41/bg35/bffffbfeg",
  "21/bbg119/bg16/eg12/bg28/ebg29/bg30/bg53/bfffffbg62/affffffffeg20/bg47/bbg28/eeg28/eag",
  "35/bg166/efbg15/bfbg156/ag20/ag38/bg11/bffffffffeg24/bfbfffbfbfffafbfffffffffbg17/bg11",
  "/effffffbbg21/bbg63/bg72/ag35/bg12/bg10/bg16/efbffffbbg234/eg29/eg104/eg11/eeg60/bbfff",
  "ffffffafag16/bg28/bbg10/bfeg15/bbg115/"]

/-- Packed bitset 31 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask31 : Nat := sunMask% [
  "g58/bg402/bg47/afffffafffffeg58/bg35/bg29/bg179/bg29/bg30/bg53/bg412/bg17/bg108/bfffff",
  "bg23/bg17/ag59/ag11/bg34/bbfffffbfffffbg46/bbg22/bg185/bg29/bfffffbg18/eg215/eg29/eg29",
  "/eg148/bbffffbffffffafffffbg10/bg29/bffffffefffffeg16/bg115/"]

/-- Packed bitset 32 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask32 : Nat := sunMask% [
  "g58/bg201/eg23/bg23/afffffbg128/bg17/bg32/eg11/affafffffafffffaffag55/bg35/bg29/bg143/",
  "bfffffbg29/bg29/bg30/bg53/bfffffbg62/eg29/bg14/effffffffbg23/bg29/ag17/eg11/ag23/ag179",
  "/efbg15/bfbg156/ag20/ag35/bffag11/bffafffffeg26/bfffffbfffffbg46/bbg22/bg63/bg121/bg27",
  "/efbfffffbg234/ag11/bffffffffbfbg29/bg29/bg125/bbg11/ag10/bfffbfbg27/bfbfffbffefffffeg",
  "16/bg115/"]

/-- Packed bitset 33 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask33 : Nat := sunMask% [
  "g40/bg17/bg384/bg17/bg47/afffffafffffag58/bg35/bg29/bbg142/bg96/bg53/bfffffbg107/eg298",
  "/bg17/bg108/bfffffbg41/ag59/ag11/bg34/bbfffffbg52/bbg244/bg12/bffffbeg40/bg47/bbg125/e",
  "g29/eg178/bbffffbffffffbfffffbffffbfffffbg29/bffffffefffffeg132/"]

/-- Packed bitset 34 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask34 : Nat := sunMask% [
  "ffffeffffffbg11/bfeffefffffefffffbg17/ag26/effaffffffffeffebfffffbg23/eg14/efeffffffff",
  "eefffffffeeg28/effeffeffeffeefffffffaafag14/bbffffbffbffbg11/eeffffeag11/effffbbg16/ef",
  "ffffaafafffbfffffbg220/affag23/aaffffaffbafaffffffffeffffffafeeffffffffbfbfffbfbbfffff",
  "ffaffafffafebffffffffbfbbfeffeeg13/efffffeffeeffffefffefeffefffffeefffffffeefffffeg17/",
  "efeffeeffefeffefffeffffffffbfbfffffbfffffffffbfffffffbfffffafffbfbfffffffffbg17/bfbfff",
  "ffbg11/afffffafffffag26/bfffbfbffbg41/bfffffbbfffffffbffbbg16/bbffbfbfffffbffffffeg10/",
  "bfffffefffbfag17/aeffffffffbfbfffffbffffffeffffffffbfafffffffffbfbffbbfaeffbfbg12/eg13",
  "/bafag15/efefffeffefbbfbg17/efffafaaffffffffbffbg110/bfbffffffffbfffefffffffbffbffffff",
  "ffbffeffffffffbbfffffafbffffffefbbfbffbbfbffffffefbffeefbafeeg14/efeg23/eeffffefffffff",
  "feeffffeefffffefeeffeffeg22/effeffeeg122/bfaeg11/bfffffbffffaag10/bg33/bfbbg10/baffefe",
  "eg10/bbfbfffffbg11/bbffffbfffbfffffffbbg17/bg38/bffbg13/ag23/eg27/eg13/bg17/bfffffffff",
  "efbfffffbg116/bfffffag20/bfffffeg17/eefffffffbffbffbffbffffffefbffbfffffaffefffeg13/bf",
  "ffbfafffafabffbfaffaaffffeffbbfbffeeffffag12/effefbffbg12/efffffffbffbbfeffaag118/bffb",
  "ffbbfbfffag11/efbffbffbffbffeg39/efffffffeffbaffffbfffffbbfbbfbg12/bfbbffffbffbbfbffbf",
  "fbffbg17/bffffffffbbfbffbbg23/bfbbffffbb"]

/-- Packed bitset 35 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask35 : Nat := sunMask% [
  "g23/bg16/bg47/eg11/effffffbg38/eg89/bg47/bg29/bfffffbg257/afag15/afeg15/bfbg15/afeffff",
  "fffffbfbg29/efffffffffefeg17/eg29/eg107/efffffefffffeg30/bg46/bfffffbbg28/bg29/bffffff",
  "fffbfag27/bfbg21/bfafffffffffbfbfffffffffbfbg27/afag15/efefffeg25/efffafafffffffffbg13",
  "9/bg11/eg17/bfffffffffbfbfffbfbg11/efffbfeg15/efeg51/efefffeg176/bffffebg46/bbg16/eg11",
  "/bbg20/bffffffffbg26/bg55/eg23/eg41/bg29/bfffffbg149/eg17/eg11/bfffffbg17/bg41/abg40/b",
  "g23/bbffffebg124/bbfffffbg22/bg53/bbffffbfffffbg18/bffbfffffffbbg10/bg17/bfffffffffbfb",
  "fffbg23/bffbffffff"]

/-- Packed bitset 36 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask36 : Nat := sunMask% [
  "g11/bg11/bffffeg11/bg17/ag41/effffffbg128/bg23/eg17/efffffbg23/afffffbg265/ag17/eeg16/",
  "bg29/bffffffeg32/eg20/efffffeg17/efffffeg94/bg23/ag30/bg52/bbg40/bffffffeg20/bfag17/af",
  "ffffffffbfbfffffbffffffeffffffffbg13/bfffffffffbg29/ag17/efffffefffffbg23/ag179/afbg15",
  "/bfbg15/ag17/efeg39/eg13/eeffeffeg167/bfffffbffffebg10/bg35/bbg28/bbg20/bg35/bg55/eg23",
  "/eg41/bg27/efbfffffbg149/eg17/eeg10/bg12/eg17/eg23/eg11/bffffffffbfbg24/effffbg29/aag1",
  "24/bbfffffbg65/eg16/bg115/"]

/-- Packed bitset 37 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask37 : Nat := sunMask% [
  "g11/bg11/bfeg59/effeffffffffeffebfffffbg91/efffffeg11/eg18/bfffffffbg20/eg18/bg22/effa",
  "fffbfffffbg220/eg26/ebffffffffafag15/afefffffffffbfbfffbffbg16/efffffffffbfbbg28/effff",
  "fffffeg11/efffffffeg29/eg39/bg17/bg11/bg17/bg62/bg46/bffffffbg28/bbg38/bg65/bg41/ag17/",
  "efffffeg41/bffbg218/eg40/eeg11/efefffeg25/eg150/bffffebg44/bffbg28/bbg56/bg107/eg13/bg",
  "27/efbfffffbg167/eg35/affeg29/ebffbfeffabffffffffbfbffeeg17/efffffffbg23/bg132/bfffffb",
  "g25/eg81/bffbg19/bg17/bfffffffffbfbfffbg23/bfffffffbb"]

/-- Packed bitset 38 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask38 : Nat := sunMask% [
  "g11/bg11/bfeffefffffefffffbg44/effbffffffffeffebfffffbg109/ag17/bbfffffffbffbg11/eefff",
  "feag11/effffbbg22/affafffbfffffbg253/efffffag17/eg11/bg14/affbfffffeg11/bbg19/efffffeg",
  "12/effffefffffeeg34/eg11/eg48/bg11/bg17/bg62/bfbffbg48/bg10/bg17/bbffbg31/efffffeg17/e",
  "g35/efffffffffbg41/eg17/efffffeffffbbg35/bg167/eg37/eg15/eg25/efffffefffffffffeg13/eff",
  "feg28/effeg144/bffffeg48/bg28/bbfbg17/bbg35/bg121/bg17/bg17/bg167/eg26/bffbfffffaffeg3",
  "8/efffffefffbfbg29/bg23/bg132/bfffffbg13/bfffffbfffffeg47/eg124/"]

/-- Packed bitset 39 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask39 : Nat := sunMask% [
  "ffffc9fbfff9fffffffbfffbfeffcfffffeffbff99fffffffaffffffffag24/bffffb9fffffffeff89ffff",
  "fbg112/8fffbfbfffffffffbfffffffdg11/8fffefffffafffffefefffffcfffbg23/efafffbg119/effcf",
  "ffff9fffffeffaffffffffbg11/dffffffffbg11/effeffffffffaffafffffafffff8ffag49/efffffabg1",
  "6/eg11/afffffaffbfffffaffb9feg14/bbfeg17/eeffefeffffffffdfffeffdfefffffeeffffffffeffef",
  "fefffffffeefdefffffefeffdcffeg19/ddfffffdffffffffbfffffffefffff8fffbg11/bg13/dfffbfdff",
  "fff8eg10/9cffffafffffaeg25/bfffbfffffbg19/bg23/bffbbfffffbffffbg11/bfffffbg11/bffaffbf",
  "fag14/effbefag17/aeffffeffbbfaffaefaffbfffefffffffaafag11/bffabff9fbbffdffffffffeffffb",
  "fffbffffffffeffdfffffffabfffffefffffefffffaffffbfffbfbfffbfefffffeafffffbg118/bbf9dfbb",
  "ffdg13/bffdffffffffbffddfffffffbbfffffafbfffffdffbafaffbbfaffffffffbfffffbffeg15/ef8ff",
  "ffffffaff9ffbffffffffcffbffaffbefafffeffffaeg11/efeeffffdffbff9bfffffbfffffffaffaffeef",
  "88ffffffffefbeg10/9affbffeg14/afbbffefffffag23/affafffffeffff9affafffffefbg11/eg11/bbf",
  "fbffbffffcg12/9ffffffffag11/efefffefffffffbbg14/efffffff8bffffbbfbffddg13/bbg19/d9g14/",
  "bg10/bbg22/bffffffffdffffffbffffag53/bfffffefffefag17/bg17/bffaef98fbbff9faffbag13/bff",
  "dffbffd9fffffffeefffffafafffeffffbbfdffabfcffffffag13/eaf8dfffffbffffcefffffffbff9g17/",
  "afffffcdg16/eeffffdfffff9fffffcefbfffefbff9dffffaffeffdcffffdfffafag21/efefffffefffbfb",
  "fffffffffefffffffbg11/ag23/bfffffag125/bbfbff9fffbffbfbfffbfbff9ffbbffbg14/bfffffffdff",
  "bbfbffebffefffffaffffbffffffffebf9g115/"]

/-- Packed bitset 40 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask40 : Nat := sunMask% [
  "fffffbfffffbg11/bffffefffffefffffbbg16/ag41/effffffbg152/eg23/bg23/efffffbg119/effeg11",
  "/effeffffffffbg32/effeg11/afffffafffffaffag55/abg16/eg11/afffffag29/bbg20/effeg14/eg23",
  "/effeffffffffeffffffffefffffeffeg43/efffffag65/ag30/bg53/bfffffbg34/bg23/efffeg19/afff",
  "ffffffbfffffefaffffffeffffffffag13/bfffbfffffbg11/eg17/eg17/eg11/ag23/ag125/bfbfffbg47",
  "/efbg15/bfag35/bg29/bfffffbg35/bbfffffbg26/effeg11/afffffeg14/affbffeg29/bffag11/affef",
  "ffffeg26/bfffffbffffeg12/bg20/efffffefffffffbbg14/efffffffbbfffffbg56/bg55/ag65/ag35/b",
  "fffefbafffffbfffffag23/bg14/afafffefffffbfffffbfeffffffeg14/efeffffffbg40/eg17/eeg23/e",
  "g17/effffffffbfbg29/efffbfbg29/ag29/ag125/bbg22/bffffffbg28/bffffffefffffeg16/bg115/"]

/-- Packed bitset 41 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask41 : Nat := sunMask% [
  "g97/eg345/bg17/bg47/bfffffbfffffbg58/bg29/bfffffbffbg26/bbg19/efffeg19/efffffeg33/efef",
  "ffeg52/bg92/bfffbg49/bfffbfffffbg34/bffaffbffag17/bg20/bffffffffbfffffbffbffffffeg25/a",
  "fffbg19/bfffbg19/ag33/bg133/bffbg20/bg11/bg20/bg14/bg38/bffffffffbffbffbg17/bffbffffff",
  "ffbg23/bffbbfffffbg16/bbg130/bbfffffbg52/bbg22/bbfffffffbg17/bg92/bg53/bg47/bffaffbeff",
  "fffbfaffbeg13/bfffffbg11/effffffffbffffffffbfffffbfffffffffag13/efffffffffbg13/bg45/eg",
  "23/efbg11/efffeg232/bbg11/bfbfffbfbffbffbg32/bffefffefffffeg16/bg115/"]

/-- Packed bitset 42 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask42 : Nat := sunMask% [
  "fffff9fffff9g11/bfeffcfffffefffff9g17/ag30/9fffffffeffc9g118/9fffbfbfffffffffbfffffffd",
  "g11/9fffeg11/eg11/bg23/efafffbg137/effffffffbg32/eg14/bfffffbfffffbffeg49/efffffag17/e",
  "g11/bg14/affbffeg14/bbg19/eeffffeg12/effffefffffeg12/eg22/effddffeg49/afffbg29/bg19/bf",
  "ffffag36/bfffffbg43/bfffbfffffbffffbg17/bg11/bffffffffag14/effbg20/affffffffbbfbffaeg3",
  "1/bffbbffbffbffdffffffffeg17/eg10/bffffffeg11/bg14/bffffffffeg134/dg16/dg11/dg15/eg37/",
  "eg17/9g14/bffffffffcffbffbffbefafffeg25/dffbfffbg16/ag17/bg15/bg19/bfffeg29/ag13/9fffe",
  "fffffeg29/bffbffffcg48/bg14/efffffff9fffffbbfbffddg13/bbg35/bg43/dg11/bg53/bg11/bg35/b",
  "ffbff99fbfff9fffffbg13/bfffffbffdffffffffeffffffafafffeffffbffdffbbffffffffbg13/eaf8df",
  "ffffbg34/bg23/eg20/bg14/affefffdffffffffbfbg29/efffbfbg17/bg11/bg23/bfffffag125/bbg13/",
  "bfffbfbffbffbg32/bffefffffffffbffffbg11/9g115/"]

/-- Packed bitset 43 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask43 : Nat := sunMask% [
  "g49/eg47/eg122/9fffbfbg17/dg11/9fffeg23/bg25/bfffbg128/bffffffffeffffffffbg20/bg11/eg1",
  "4/bfffffbfffffbffbg55/bg29/bffffffffbffffffffbbg16/bbg19/eeg17/effffefffffeeg11/eg22/e",
  "ffddg23/dfffffdg22/bfffbg49/bdffffbg36/bfffffbg43/bfffbfffffbffffbg17/bg11/bffffffffag",
  "17/bg20/bffffffffbbfbfffeffffbg26/bffbbff9ffbffdffffffffeffffbfffbffffffffeg10/abg17/a",
  "g10/bfffbfffffffebg128/dfffffdg16/dg11/dg27/eg43/bg14/bg17/befbfffeffffaeg11/eg14/bg16",
  "/bg17/bg33/efbfffeg29/bg13/9fffffffffefbg30/bffffdg48/bg22/9bfffffbfbffddg13/bg36/bg34",
  "/bffffffffdffffffbffffbg53/bg47/bffbff9dffbff9g19/bfffffbffdffffffffeefffffbfbfffeffff",
  "bbfdfffbfdffffffbg13/eeffdfffffbffffdg35/dg38/bg17/efffdffffffffbfbg33/bfbfffffffffeff",
  "fffffbg11/bg23/bg131/bbg13/bfffbfbff9ffbg32/bffefffffffffbffffbffffffffeg118/"]

/-- Packed bitset 44 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask44 : Nat := sunMask% [
  "626fffa26fa6ffffff226fe222ffba77g11/27feff6fffa226ff2777ff7ffffff33ffff666fe6ffffff23g",
  "10/aaffeeffffffa26f2f3f6f6222ef2affffffb3ff33ffffff327f22ffffff226ffa22ff72337f3f33fff",
  "f777f77ffffff2aff2f3f7f33ffffff6afffff27f2affffff337f3f22ff3affffffeeffee227ffaf6fffaf",
  "27ffaa37f7a227f3f3ffffb6f7ffeffffff63ff2f3f7f2aafffea666fffa26f6a3fff7b226f2aaaffaa33f",
  "f3b26ff2aeeffeef6effaffffff227f7a226f3f33fffb676fefffffff23ff2f3f6f2aaaefeae26fffa26fe",
  "2bf6fe3e6efe6f6ffaab3fff3a26fa2a27fa2f6effaf26ff2a26ff2a26fbfb3fff3ee6fe6fffffff6ffefb",
  "f7fb3aaffea6affffaaffaa3fffe22affa32affa23bffb72affa22affbafffffaaafffa2afff2aaffbf3bf",
  "ff36fffefffffff6effefffffafffffffef6f7faf6f223f6fe32f6f262fff233fff33afefaf2f7f22ffeff",
  "a2f6ff2afeffa2fefff3ffff36f6f66ffffff2fffaf3f6f32bffffb6f6f7g13/aaffafaaffffbbff3f2a6f",
  "fff67f6ff6efff226fffaaeffff26f3fb7fffffeefefffffff22ff2f3f6f2ffaefefffffffaf6ff2ffffff",
  "2f6fa22fffa23fffb33f6fa2afffaaffeffa6f6fff6f6ffa2fffbf3ffff37f6fe6ffffff2fffafffffffaf",
  "ffeafbfffff77fb3ff7ffb777f3373ff3773fff3737f33f37ff3fffffffbfffb737f73ffffff73fff3f77f",
  "77ffffff73ff3ffffffffbfffbfffffff2ef3affff7ff2effafffffffbff3ff2ef3affff3af6fffff6effe",
  "ffef7ef2ff3ff7ffffffff7ffffffff3ff3fffef3afeeffafffffff2ffe27fff73ffffffeaffaa73ff336f",
  "ff22ebffaaf6fffeeffff666ff7266ff7f73fff3eefffeffffff73ff3fffffbbeaffeb66ef7fe6ff76ffff",
  "ffeeeffee6ff77ffffff66ef7e66ff7ef6effe66eff666ef7666ef7f77fff766ef76ffffff66ff7fffef76",
  "eeeffe626f7fffffff7f6f627b7ff362ff2277ff376a6f2f627f2afffffff26ff6626f72626f3f73fff3g2",
  "4/eaffea777f7ff77f333f7f73377f3337ff3737ff3fffffff377f33f7fffb377ff3377f73b77fff37fff3",
  "77ff77g12/3f7f33ffffff6f7f7faf7f223f6f623f6f222fff22ffff336f6fe6g12/af6ff23f6f726f6f7f",
  "3ffff36f6f66ffffff3fff3fffffffafefeaeaefffffffffbfefeaaaffaabbffbfbbffbbeeefeeaaffaafe",
  "effaaaeffaaaeffaaaefbfbbffffeeefeeffffffaaffafbfefaaaaffea7f6f7ff37f333f6f62326f2276ff",
  "6633ff33327f22337f33ffffff326ff2ffffff327f3fffffff7f6f66ffffff32ff2f3f6f22baefeag114/a",
  "2ff223fff6233fff3f2ff223bff3366fff666fff6ffffffaafffaffffff33ff3f73fff366ff76ffffff2af",
  "f2fbffffafeffeaf66f7faaffaf3f7f7f226f2ff2ff2f77ff7f226f2f227f2fffffff226fff66ff7f3aff3",
  "fffffff666f6fffffffbbffbf3fef2faaefef73ff7fa26fa2ff6f62666f6e66ff22ffffff226ff6f67f66f",
  "6fffa226ff2226f7f226fbf7ffffb6e6f6effffff3fff3fff6f62aeefef7f7fffb37ff37f7ff6a67fff2af",
  "ffe7ffff3227ffa22fff2fffffa667ff6267ff32affff33fff3767ff6ffffff22ffff3f7ff2aafffa666f7",
  "fe26fa23f6f62a2ef2222fff2bfffbb266f22a27f22f6effe22fff2226f72eaefbf33fff3666f6effffff2",
  "2ff2f3f6ffaaaefea"]

/-- Packed bitset 45 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask45 : Nat := sunMask% [
  "f7eg19/eeffffbeg25/76ffff7g20/eefffffff7g30/7f7efffffeg10/3ffffffffbffbfffffffaffffee3",
  "g10/bbfffff7g10/abffbfbfff7fffffffeg18/bffbff3g16/bg12/77fffb3ffffb3ff7g20/3ffafbf7f7f",
  "ffffffefefffffffffbfff7bffffaeeffffebfff3bffffffefffefffefffffffffeffffeafff7fbffffbef",
  "ffeg13/bf7f3fbfefeg17/effffffeffffefbffffbabffbbebffeg12/aaffffaefffffbbfffbg18/bfffbb",
  "abffeg17/eaffffaffbffeeffffbfffffbbffffbg20/bg14/eg11/eg123/eg22/bffffbfff7ffbefffffff",
  "6g13/bbeffff3ff7fb7ffffffffeffffffff7ffefbffffffbefeg25/efffaebfffbbbfefafafffafffefff",
  "efffffffeffaag27/afffffffag30/7ff3ffffffbffff7g18/bg13/3fffff7ff7ffffffff7g11/bg20/7g2",
  "0/bff3g15/effeffeffefffffff7g17/bffffffefbag30/efffeffffffbg18/effffee7fffee7ff7ff3fff",
  "beffffefffffffbfffffffffbfbffeff7ff7g20/7ff7ffffffff7g17/7fffefffffef7ff7g12/eg40/6g17",
  "/7fefef6g15/efffefeg39/efffeff7g10/bf7f7bffffbfffffffbg24/77fffb7fffbb7ffffb7fffff7ff7",
  "g13/bf7fbbffffffeg11/bf6ffeg18/efeg17/7ffbbfefffefffffbfffffeffffeffffffbg13/efffefeff",
  "fffffffbffffbfffffffbffbfbfffbbefefeg13/efeffaabfffaeg11/efffeeffffffefffefbfffbffbffe",
  "g13/bfeffafbffaeffffeefffffbbbffbfffffbfffffffffeffeg36/bfefbabfeg123/bfffeffbfffff7ff",
  "2fbffffbg18/bffffbffffffb3ff7ff3ffffffff7effffffbfffafbffffag18/bf7f7ffbffaff3ff2fffff",
  "7fffefeff7ff3fffffffbg11/bbff7fffffffe7ff6fffffffbbffbfffff7fabefeg123/7g10/bfffefffff",
  "ff3fffff3g11/77ffeg13/3fffffffffefffffffbg11/bffffffef7fffffffbf6f7affffbfeffffebfffbb",
  "bfffbbafffffffefffeffffeefeffeefffffbffffbeg11/efffbfffffffafefff"]

/-- Packed bitset 46 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask46 : Nat := sunMask% [
  "g22/eefffffeg31/7g60/7ffffffffeg35/eg19/7g14/bfffff7g26/bffbff3g35/3fffff7g23/3ffafff7",
  "g242/affffefffffeeg10/bbffffbg35/eg11/eg123/eg22/bg20/6g14/beffff7g14/effffffff7ffeg11",
  "/eg29/bffffffbffffbg53/bg41/7ffffffbffff7g107/3g15/effeffeffeg25/bffffffefbg35/effffff",
  "bg23/ef7fffef7g23/bfffffffffbffffeff7g23/7g41/7g15/eg64/7g15/efffffeg43/eg18/bffffbg78",
  "/bg20/6ffeg41/bg23/eg154/efffffeg11/bg59/bg140/7ff6g38/7g15/eg10/effffffeg25/bffaffbff",
  "ag17/bg35/eg23/eg152/3g47/bg30/6ffaffffbffffffefffffbfffffbffffffffeg43/bg13/"]

/-- Packed bitset 47 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask47 : Nat := sunMask% [
  "g22/eg59/eg48/eg30/effffeg30/eg39/bg19/bg51/afbg11/efeg14/bffffaeg18/efffeg13/effffeff",
  "ffffbffffbefffeg13/bfffbg132/affffefffffeeg10/bfffffbg35/eg11/eg123/eg57/bfefffffffffb",
  "g23/bfffffffeg31/bffffffbbfefag13/eg39/ag161/bg15/effeffeffeg34/bg35/effffffbg23/effff",
  "feg11/bfffffeg17/bffffeg66/eg17/eg62/efeg15/efffefeg43/eg126/eg18/efeg23/eg15/effffeg1",
  "54/ag13/bfffbfffffbg49/bfffbfbg141/efbffffbg47/effffffbfffaffffffeg28/bfffffag17/bg35/",
  "efffffffbfffbfffffffafefeg138/eg53/eg41/affffbfeffffebffffbbfffbfafffffffefffffffffeff",
  "ffeffffffbffffbeg11/efffbfffffffafefff"]

/-- Packed bitset 48 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask48 : Nat := sunMask% [
  "g28/bg32/7g29/7g30/7f7g29/bg14/7g17/7g14/bfffff7g26/bffbff3g35/3fffff7g23/3ffbfff7g152",
  "/bfbfffbg17/bg65/bffffbg17/bbffffbg194/bg11/bg23/bfffff7g23/7g44/bg11/bg212/bff3g50/bf",
  "fffffffbg42/bg25/7fffff7g33/bg31/7g122/7g84/bg323/bg22/bfffffbg53/bbg139/7ff7g38/7g62/",
  "bffbffbg17/bg206/7fffff3g47/bg30/7f7bg17/bfffffbg52/bg13/"]

/-- Packed bitset 49 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask49 : Nat := sunMask% [
  "g28/bg122/bffbg14/bg29/bffbg32/bffbg38/bg29/bffbg246/bffffbffbg14/bbffffbg194/bg11/bg2",
  "3/bg74/bffffffbffffbfffffbg206/bffbg50/bffffffffbg42/bg41/bg23/bg239/bffffbg210/bfffff",
  "ffbfffffffffbg23/bfbg83/bffbfffffbg53/bg245/bffbffbg17/bg44/bffbg146/bg17/bg47/bg33/bf",
  "fffbg12/bfffffbg35/bg16/bg13/"]

/-- Packed bitset 50 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask50 : Nat := sunMask% [
  "ffeg17/effbffffbbg16/efffffffffeffbg22/eg31/eg11/eeeffeg19/eg10/eeeffeeffffeg24/eeg16/",
  "eag17/bffbfbbfffbg12/eefffffefffffafffbabffffbbffffbffffbeg11/ebffafbfffebafffefeeefff",
  "affffbbffffbeaefbaffffffbbffbbaeffffeeffeffeefffffffffabfffebbffbfbbfffbefffefffffffab",
  "ffafbfefaag114/eaffffbffffbbffffbeaffababffaabbffbfaaffafeeg10/affffaffffffbbffbfbbfff",
  "befffefffffffeeffeg13/efefffaffffabfefffefefefafffebbffffbafefefefffefffefffafeffaafff",
  "febfffffbffffbefffeeffffffafffffbfeffabfffffefeg15/efffffaaffffbbfffffbg11/eefffffffff",
  "bbfffffbffffbg17/aeffffbffffffeefffffffffaffffaffffffefefaabfffbbbfffbbbfefafffffefffe",
  "fffefffffefeffebfffffbffffbg12/afffefffffffafffeffbfffffffffbg10/bbfbffbffbfffbfbffbg1",
  "4/bfffbfbg11/bg17/bffbffffffffbg15/eg25/befbg15/effeffeffeg38/eg14/eg13/effeeg10/eg18/",
  "efefffeg13/efffeg19/effefeeffffeffffeffffffeeffffeeg10/eg12/efffffefffeeefffeg42/eaeg1",
  "6/bfffffaffafffffbfeeefefeeffeffffffffaefffeaeffffbffbffbg28/eaffeg13/bfffffffffbfbfff",
  "ffbg29/bfffffbfffffbg47/bfefffffefebbffffbfffffbg24/bg16/befffeeffffffbg11/afefefeag15",
  "/bebffaebbffbfbfffbbffffffeeffefffffffaaeffafafffefbffbfffffffeeffeeffffffaaffafbfffaf",
  "baffeg12/bbfefffffeffag10/bbbfffag13/bfeffag10/bg25/bfefaabfffeg115/affffabffffbfbfffb",
  "faffeabbfffbeeffffeg11/eafffefffffffbffbffbfffbeefffeffffffaaffafbffffefeffeffeefffag1",
  "1/eaefaffaffaffffffffaefag13/afeffffeffffbbffbfffffffeeffefffffffbbffbfffffffaaffeg120",
  "/bg13/bfffefffffbfbffffeg17/eg22/efffffffbg10/ebffffffefffeffffabfeffbefefbaaffffabfff",
  "bbafefbfefffffffefffaffffaaffffeffffbfbffffbeffffeffffffefffbfbfeffaafefff"]

/-- Packed bitset 51 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask51 : Nat := sunMask% [
  "ffeg20/bffffbbg26/eg25/eg31/eg16/eg19/eg10/effffeg30/eg17/eeg20/bg37/bg33/afbg11/efeff",
  "fefffffbffffbffffbag18/efffeg13/affffeffffffbffffbefffefffffffafffffbfffaag115/eg15/bf",
  "fffabffffeeg10/bffeg15/ag22/effffffffeffeg13/efefffeffffeg10/efefffebbg11/efffefffefff",
  "afeffaaffffeffffffbfffffefffeeffffffbfffffbfeffabfffffefeg21/eeffffbg19/efffffffffbg11",
  "/bg17/aeffffbfffffffeg25/afffffbbbffffbbfffafffffefffffffefffffeg33/eg11/eg29/bg65/bg5",
  "3/bg15/effeffeffeg38/eg31/eg11/eg18/efefffeg17/eg22/efeeffffeffffefffffffeffffeeg10/eg",
  "23/effffeg79/eefeg14/eeffffeeg43/eg132/bfffffbg48/effffeg24/eg16/bg10/bfbffffbg18/aeef",
  "fffffffeg30/bfffafbfffeg13/bg23/bfffbg15/eg39/bfefafbfffeg115/efffffbffffbfffffbfeffee",
  "bffffbeeg16/eeg21/beffffeffffffafffaffffffeg12/eg12/effaffeffaffffffffeefag20/eg20/eff",
  "fffffbfffbfffffffafffeg138/eg53/eg26/effffffffebffffbffffbfeffffabfffffbfffbfefffffffe",
  "fffbffffbaffffeffffffbfffffeg11/efffbfbfffffafefff"]

/-- Packed bitset 52 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask52 : Nat := sunMask% [
  "ffeg20/bffffbg27/eg25/eg31/eg12/eg23/eg10/eeg34/eeg17/eg22/bg30/effffefffffbfffffbffff",
  "feg15/afbg228/eg21/bafffefffffffaeffag13/ag11/bfffffbffffbefffefffffffeeffeg19/bffffbg",
  "12/afffefbfffffbfffffefffffffefffafefffefffffbfffffbfffffefffefffffffafffffbfeffbfffff",
  "fffeg21/afffffbg59/afffffbg22/bg11/bbfffbfbffffbbfffbg36/bg178/bg15/efffffeg85/eg20/eg",
  "17/eg34/eg17/eg11/eg23/eg84/effeffeg11/eeffffeeg176/bg53/bg60/bffffbg18/bg35/bfffbfbff",
  "fbg63/eg41/efag121/afffffbg17/bfffffeeg16/eeg22/eeg10/afffag19/ag12/efffffeffaffffffff",
  "effag20/effffbg12/effefffffffbfffbg231/eg14/bg17/bffffbfffffffffeg43/bfffefffffffff"]

/-- Packed bitset 53 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask53 : Nat := sunMask% [
  "ffeg17/efffffffbg17/efffffffffeg74/eg19/eg15/eg31/eg17/eg17/bffbg38/bfffffbg23/bffag15",
  "/eg14/bffefbeg10/bbg10/efffeg14/eg11/bffffeg17/bg116/eg17/affaffbffefffffbfffffbg26/bg",
  "14/effffffffeffeg15/eg17/efeg23/efffefffffeffag22/eeg14/effag31/ag11/bg53/eg44/bfffffb",
  "bffffafffffffffeg43/eg86/bg17/bffbg50/bffbg15/effeffeffeg101/efefffeg13/efffeg25/eg17/",
  "efffffeg33/efffffeg82/efffffefffffffffefffffeg67/bg168/eg25/eg15/bfffffffbfffffffffbg1",
  "9/eeffafafffeg13/effeefffffffeffeg113/bg132/bfffffffaffeffffffbfeg17/eg11/bfffffbfffff",
  "efffeg10/affffffeg25/bffbffbffbg11/bg26/bg23/bffbg146/bg57/efffffffbg18/eg11/effbffefb",
  "g11/bbg14/effffffffefffffeg11/bg16/bg13/"]

/-- Packed bitset 54 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask54 : Nat := sunMask% [
  "g20/effbffffbg17/efffffffffeffbg66/efeg22/eg11/effffeg29/eeg35/bffffbbg17/efffffefffff",
  "bffffefffffbbg10/eg12/bffafbg246/effffffffeg53/effffffffeffeg25/bfffffefefffafffefbfff",
  "ffbfffffefffefffefffafeffbefffffbfffffbfffffefffefffffffafffffbfeffbg30/eafffffbfffffb",
  "g52/eeg34/effffbffffbfffffbfffffag13/eg78/bfffffbfffffbg17/bg17/bg71/bffbg15/efffffeg1",
  "06/eg17/eg46/efffffeg35/eg66/bffffffffafffffbfffffefffffefffffffffefffffeffffbfffffbg4",
  "6/bg11/bg41/bfffffbg58/bg54/eg47/eg11/bg11/eeffefffffffaaeffbfeg16/eeffefffffffaaffefb",
  "g25/efffffeffbg10/bg21/eg171/bg17/bffffffeg16/eag11/bfffffbffffeeg10/efffafbg30/bfffff",
  "bffbg11/bg13/bg11/bbg22/bbffbg146/bg11/bffffeg17/eg30/bg30/effbfffffbg10/bfffffbg36/bg",
  "16/bffffffbffffff"]

/-- Packed bitset 55 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask55 : Nat := sunMask% [
  "g28/bg96/bg25/bffbg12/bfbg29/bffbffffffbg67/bg29/bffbg138/bg23/bg11/bg47/bg215/bg31/bg",
  "11/bg53/bg38/bfffffbg11/bfffffbffffffbg199/bffbg50/bffffffffbg251/bg17/bg78/bffffbg36/",
  "bg173/bfffffffbg35/bg63/bg22/bfffffbg12/bg40/bbg247/bg65/bg149/bg17/bg47/bg33/bg23/bg5",
  "2/bg13/"]

/-- Packed bitset 56 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask56 : Nat := sunMask% [
  "g28/bg122/bffbg14/bg29/bffbg74/bg29/bffbg162/bg59/bg247/bg11/bg98/bg11/bg212/bffbg50/b",
  "ffffffffbg348/bg215/bfffffffbg35/bg63/bg22/bfffffbg53/bbg247/bg65/bg167/bg47/bg110/bg1",
  "3/"]

/-- Packed bitset 57 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask57 : Nat := sunMask% [
  "g28/bg122/bffbg14/bg29/bffbg74/bg29/bffbg438/bg31/bg11/bg98/bg11/bfffffbg206/bffbg50/b",
  "ffffffffbg348/bg215/bfffffffbg35/bg63/bg28/bg53/bbg247/bg65/bg149/bg17/bg47/bg33/bg23/",
  "bg52/bg13/"]

/-- Packed bitset 58 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask58 : Nat := sunMask% [
  "g151/bffbg152/bffbg138/bg23/bg307/bg11/bg53/bg38/bfffffbg11/bfffffbffffffbg199/bffbg50",
  "/bffffffffbg348/bg223/bg99/bg22/bg59/bbg247/bg65/bg167/bg47/bg124/"]

/-- Packed bitset 59 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask59 : Nat := sunMask% [
  "g28/bg122/bg17/bg29/bffbg74/bg29/bffbg438/bg31/bg11/bg92/bfffffbg11/bg212/bffbg50/bg26",
  "0/bg96/bg223/bg35/bg63/bg22/bg60/bg247/bg65/bg167/bg47/bg124/"]

/-- Packed bitset 60 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask60 : Nat := sunMask% [
  "g18/efefffffffbg17/efffffffbffffbg30/bg35/efefffffffffbbffbffffffffeg11/eeffbabffffbbf",
  "fffbg17/baffbfbg29/bbffffaag11/efffffefffffefffbffffffabffffbbg10/eg12/bffafbffffbg18/",
  "bffffbg12/bbffbfbg16/bffffffbfffffbbffffbbfffbg12/bbffbg146/effeg11/eg13/eeg22/efffeff",
  "ffffffeffeg25/bfffffafefffafffafbfffbfbfffbfefffefffeffbafeffbbfffffbfffffbffffbefffef",
  "ffffffbfffffbfeffbg31/afffffbfffffbg23/eg29/eg34/efeffbffffbfffffbfffffag13/efeg25/eg1",
  "1/eg44/bfffffbg35/bg17/bg53/bffbffffffffefffffeefffffeffffbg101/eg17/eg47/efffffeg17/e",
  "fffffefffffeg69/bfbfffbfbffafffffbfffffefffffefffffffffeffffbeffffbfffffbfffbg42/bffff",
  "bbg15/bg18/bg12/bfffffbg47/bfffefbffffbafffeg49/eg47/affffbbbffffbg11/eeffeg14/affffbb",
  "g10/eeffefffffffbaffefbg23/bfefeffeefffffffffbbffbfbag16/bffffbg31/effffbfeffbg126/bff",
  "ffbfffffffbffffbffffffeg16/eefffbfffffffbfffffbffffeeg14/afbg30/bfffffbg28/bg11/bbg22/",
  "bbg142/afffffeg11/bfffffeg17/ag29/bbffffbg23/bfefebbffffbafffffffffbfbfffbfefffeg13/af",
  "efffffffffbffffbeg29/"]

/-- Packed bitset 61 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask61 : Nat := sunMask% [
  "g28/bg140/bg29/bffbg32/bg41/bg29/bffbg30/bg35/bg37/bffbg282/bg47/bg31/bg11/bg98/bg11/b",
  "g104/bg53/bg53/bffbg311/bg320/bg35/bg147/bg247/bg65/bg215/bg33/bg59/bg30/"]

/-- Packed bitset 62 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask62 : Nat := sunMask% [
  "g28/bg30/bg79/bffbg26/bfffffbg23/bffbg32/bg41/bfffffbg23/bffbg30/bg13/bffbg18/bg13/bg3",
  "09/bg23/bg61/bfffffbg98/bfffffbfffffbg98/bfffffbg35/bg71/bffbg26/bg284/bg32/bfffffbg31",
  "7/bg29/bg50/bg24/bg223/bfffffbg20/bg32/bg47/bg23/bg215/bg33/bg22/bg36/bg30/"]

/-- Packed bitset 63 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask63 : Nat := sunMask% [
  "g28/bg140/bg32/bg74/bg32/bg390/bg91/bg98/bg11/bg212/bffbg311/bg32/bg63/bg35/bg223/bg83",
  "/bg63/bg563/bg90/"]

/-- Packed bitset 64 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask64 : Nat := sunMask% [
  "g28/bg25/bg35/bg47/bbffbg25/bbg10/bg17/bfffbfbg71/bbg32/bfbg28/bg18/bg16/bg300/bfffbfb",
  "g16/bffffffbg11/bffffbg12/bg48/bfffffbg98/bfffffbfffffbg212/bffbg311/bg32/bg80/bg37/bg",
  "173/bg30/bg34/bg41/bbffffbg17/bg288/bg70/bg161/bg23/bg29/bfffffbg28/bffffffbg83/"]

/-- Packed bitset 65 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask65 : Nat := sunMask% [
  "cfcfcdfdffd9ffffff8c8ff98c8f8dcccfcd9d9f9fcccfcffc8f998c8f89fffffffd9f99ffffff8cffcdae",
  "afbb8cff8ffc8f89g12/abfffbbfaffbaaaffbbbbfbbaaafafeeffefeeefeffeafbbaaafafeeffffbbbfbb",
  "aaaffbaaffebaaafbfaaffaffeafabffffff8a8f8g13/aaafff999fff999fff8f8f8feccfcffc8f9fcccff",
  "fcdcfff999fdfffffffccffcfbfafbfa8ff8ffeag117/8a8fa9cdffdf9fafff888ff9889ff99f9f9d998f8",
  "fffffffff8f9999bf99fdefffb9bf9988ffd988ffe9baffbbfcffcfff8f99ffffffaaffaf9fffd9ffffff8",
  "8fff988ff8988ff8d8fff8fddffdffcffdd88ff89ffffff99ff9999ffdfacffcfaaffbbeeffeffcff8bfff",
  "fff8b8fa999ffd99fbffb888fff988f898a8f8d888ffffeefeffc8f998a8f8bcccfff99bf99888fd9abffe",
  "baaafbb88ff8ffcaff9ffffffcecffdfdfffdffafff999ffd88affd888fffa8bffffdcffffd9ffd9afffdc",
  "ccfff9d9ffd98cffda8ffffaaafff88fffffc8ffdg12/89ffd9ffffff8f9ff9a9ff8989af8d898f8fdddfc",
  "ffd8f99edcffdcdcfffffffff898fd989ffc9abafbg19/9b9fdf99ffdb9fbffb999ffb99bfdb99bfdf9bdf",
  "dg13/bbbffbdddfff999fdb999fdb99ffdbbbbffb99ffdfff9fdbfffffffa8f8df9ffddfffffffa8ff9f99",
  "fb9fffffff88f8fffcfcffc8f99fc8f89fccffff99f99fc8fd9f9ffd9faafbbfcffcg13/dfcfcdddffdddf",
  "efffdccffdffffffdccfcddcdfcfdcffcffccfdddccfcddccfffdddfdfdccfdddefffdg13/ccfcdffffffd",
  "fcfedeg11/efefffcdcfcdcfcffdcddfcfcdcfffffeffdddcfcdcdcfffdfdfddcdcfddffffffefefffcdff",
  "cg14/a8ff9ffffffffaffbf9fff9fc8fa9faafaff88faffccfeffffffff88fa9fccffffd9fb9f9aff9f8ff",
  "effaafbff8ffag13/8f8fbfffffff9fbffffb9ffff98f8febafafabafafcdcfcffdcfdfffffffcdcfffbbb",
  "fff998fdf99ffdfabefbfcdffcfffefefffffff8fafcbffffff9fffff9fbffb8fafcbffafcfffffffefffc",
  "fffffdf8faffbdfffffffffdfffbfdb8fffcfbfaffbcfffcfffafcbffffff8aff89g12/88aff9ffffff8c8",
  "f8dffffffcecfcffc8f9988af8bccffffdddfdd888fdfccffcdffffffa8ff8ffccfcdffffff8a9fa989fff",
  "99fafff888ff9ffffff8fffbd88afefddg10/888fb9ccffff999fb9dddffdffffffaabfbfc8g16/8aaf999",
  "9fff99faffbffffff98af8fbbbfbfaaafafccefcffcefdf88af89ccefffd9ffb988afdd88ffc9aaafbbc8f",
  "f8ffcaf89ffffff8faf8da9ffff9fafff8faffdbbbfbf88affd88afcg13/ccffcdfceffff9bffdcaafdd88",
  "ffcdfaafbfc9ff8ffcaf8dffffffaaafafa9ffffffafffaaafffa88fafa8afefa88fafecdfeffc8fbfa8cf",
  "afeccffff9ffbfa88fffaaffefffffffb9ffbfffffafffffff8a8fb98bfff99faffb8f8ff98a8fa98a8fad",
  "9fafafcecffffecfb99b9fbbcecfffbb9fb98a8ff98affe9aaafbf9fffbffecfedg13/9ffd99ffffb88fff",
  "9a8fff99fff9daaffffeeffcfffffffaaffafdeffffbfffbbaafffb8fffc9afffbb88ff8ffcff89fffffff",
  "a8f89fbffd9ffaffbf88ff9faffabf88f8df8cf8ffccfcffccfb9f89f89fccffff99f99faaffbf8fffbfee",
  "ffff8ffaffc8fc9ffffff"]

/-- Packed bitset 66 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask66 : Nat := sunMask% [
  "ffeg16/eaffbfeffag15/efeffefffbffaffbg22/effeffbffffffffeafabg12/abg10/aaaffbffffffbbf",
  "fbfeeffeffeefefffefffebbfafffffffbbbfbfafbfffefffefaeffbfaaffaffeffaffffffffaag15/abbf",
  "ffbbfffffbffffafafbfeeeffffeefffefefffefefffbbbfffffffffefffefbfffbfaaffaffebg226/afff",
  "fbffffbfffffffafffbafffabffffffafffag13/abffabffffffbbffbfbfffffeeffefaaffbfeeffeg14/b",
  "affffffffbfffffbfaaffffaffebfbfffffaaffffeefeffeeffbfbafebfeeffffbbffffabfffffffeffaff",
  "fbfbffeffeaffbffffffffeg21/effffffbffffefbfffffeg23/bffffbg10/ebffffeg23/abfffbffffffa",
  "ffffbbbffbbbbffbfafffafffffefffffffefffffeg11/abfffbefffefabffbg20/bbfffbbffffbfffffbf",
  "bffffbg10/bbg16/bbg16/bbbg70/eefffffeffffefffbffefbbffeffffbbfbffeg11/affbbfeg53/effff",
  "fefffffeffffffffeffeg11/efffffeg30/efffeg11/efefffefffefffffffefffefefeg11/efefeg11/eg",
  "11/efffffefffeg14/aag14/bfbfffffeffabffffbffeefeffeefeffffffffbafabfeeg10/bbffbfefffff",
  "affbffaffbg15/bg17/bfffffffbfffffffbfbfbg25/bfbfffbfbfffffffffbfffbg21/bg17/bffbefffeb",
  "g44/bffbg11/bg19/bg16/bbbffbffffffbg23/bbbffbg13/bbg15/bbg27/bffffffffeffbg10/bfffefeg",
  "15/effbg10/bg38/aefffbbfffbbffffbffffffbaffffbbffbfffffffeeefeffeefffabafebeeeffffbffb",
  "feabfffeeffefffffffeaffaffeafabg12/abffffbfffffafefffffffffbbffffeeeg15/efffeffeeffffb",
  "ffffeaffffeefffffaffbfebffaffeefbffffffffeefffabg11/aafffaaffafbbffffeaafafeeffeffeeff",
  "fabefafeeeffffbffbfffffffeeffefffffffbbffbg128/bfffbbffffbffffffeg11/aaffffeeg11/bffff",
  "feg10/eeffffefffffbffffbbafffffeg11/aaffffbfffbfffffbfaaffbfaffbbfbffbffaefbffeeffffef",
  "ffbfbffbbfeeffffbbfbffabffffefffffefffffafffffeaffbffffff"]

/-- Packed bitset 67 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask67 : Nat := sunMask% [
  "g23/bg76/abg25/eg23/eeg46/effeffeffeffffffffag16/bbffffbbg17/efffffeg16/bbg23/affag230",
  "/ag22/bfffafffffffbfffag13/bg11/bfffbfbffffffeg11/effeg24/bfffffbg10/eg15/efffffeg43/e",
  "ffffffbg132/bffffbbfffbfbg41/bffffbg31/bg23/bg11/bg35/bg90/efffffeg263/eg22/effeffffff",
  "ffeffeffeeg11/efffffeg73/bg37/bfffffbg58/bffffeg48/bg31/bg16/bbg10/bg23/bg35/bbg27/bg1",
  "1/bg16/eg15/eg13/bg151/bg11/bg18/eg23/efffffbfffffbfffffeg14/affeg16/bg12/affffbaffaff",
  "ffffffaffbg15/effffeeffffbffbffffffffeg10/bbffbg132/bg25/afffffeg47/afffffeg11/eeg14/b",
  "fafffbfefffffbfffffaffbffeg17/efffffbffbffbfffffeg11/afffffeeffbffffff"]

/-- Packed bitset 68 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask68 : Nat := sunMask% [
  "g23/bfeffeg20/eg35/effbffffffffeffabg13/bg10/bafffbg16/effeefffffeg23/bg10/effbfffffff",
  "feffaffffffffbg16/bbffffbbg10/bfbfbffeeffffeefffffefffffeffffbbg22/affafffbg226/bg22/b",
  "fffabffffffbfffag13/bfffag11/bfbg12/affbffeffeg15/bffffffffbfffffbfeeffffeffeffbfffffb",
  "affffefffffeefffffffeffefffffbfffffabg10/afffbfbffeffeg48/bg29/bg57/bffffbbfffbbg42/bf",
  "fffbg10/bg20/bbfffbbg17/bg10/bbg16/bg18/bbg71/eg17/eg10/bbg187/eg53/eg32/bfffffeffafff",
  "ffbfffefeffeeg13/ag14/bg14/bfffffbg33/bfffffffbg11/bg27/bfffbfbg13/bg39/bffbffffeg45/b",
  "ffbg11/bg19/bg17/bbfffffffffbg25/bg34/bg27/bg11/bg14/efeg15/eg13/bg38/bfffffbfffbg19/b",
  "ffbg14/eefffffafeffeeffffbffbffabg16/afffffeafag13/bbg50/eg14/eg20/affeg16/bg13/afffff",
  "ffefbfffffffbfbfffffffffefffffefag11/bg19/bfffbg128/bfffbfffffbg18/bbfffffeg17/eg11/eg",
  "15/bbafffffeg11/bbffffbfffbfffffbfaaffbfffffffbffbffbefbffeg14/bffefffffbbfbffabg10/ef",
  "ffffefffffeaffbffffff"]

/-- Packed bitset 69 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask69 : Nat := sunMask% [
  "g23/bg22/effffffbffeffbg66/aaeffbffffffbbffbffffffffeg11/bg10/bbffbfbg17/aaffbffeg28/a",
  "bffffbg18/efffffeg10/efffffbbg10/eg12/bffaffeg245/effffffffefffffffefffeg13/eg23/eeg10",
  "/eeffeg41/eg17/efffeffbffefffffeg31/efffeg33/effffffbffffeg36/bg16/eg40/bffffbfffffbff",
  "fffafffffefffffffefffffeg16/beg66/bg17/bg17/bg90/eg10/bg77/eg11/eg11/eg17/eg46/efffffe",
  "g11/efffffeg17/eg66/bffffffffag11/efffffeffffffffbeg117/bfffffbg58/befffeg48/bg48/bg11",
  "/bg24/bfffbg13/bg16/bbg36/effbg10/bfffffeg15/effbg168/bfffffeg11/bfffffeeg16/eg12/bfff",
  "ffbffffeeg10/efffaffeg50/bg13/bg15/bg19/bfffbg145/eg11/abffffeg47/bbg33/bfaeffbfefffff",
  "bffbffaffbffefffffefffffbfffbfefffffbffbffbfffffeg11/afffffeeffbffffff"]

/-- Packed bitset 70 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask70 : Nat := sunMask% [
  "g100/eg13/bg11/bfaffbg12/efffffffefffffeg15/bfbfbfafbg15/bfffbg31/bfffffbg11/afffbfffe",
  "fffffefffffffffefffffbfbfffffffffeg15/afffbg253/efffffffefffeg13/efffeg19/eg11/efffeg2",
  "4/bfffffbffbg23/efefffeffbffffebffeg11/bg19/eg49/eg31/bg21/eg40/bffffbfffffbg42/bg36/b",
  "g13/bg15/bg17/bg19/bg101/bg97/eg109/eg29/efffeg30/bg10/ag11/efffefeg47/bg33/bg45/bfbff",
  "fbfbg53/bffbefffeg45/bffbg50/bfffffffffbg25/bg33/bg28/bg11/bg10/bfffffeg18/bg59/bfffff",
  "bg16/bfffffffffefefffefffffbfebffefffffffbfffbg25/eg13/bg47/efffeg13/efffffeg11/efffag",
  "19/bg21/efffffffefffbfffffefffffffafffag11/bfffffffeg11/bfffbg145/eg11/ag53/bg28/bffff",
  "fbffaffbg10/bg23/bbffffffffbfbg27/affbffffff"]

/-- Packed bitset 71 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask71 : Nat := sunMask% [
  "g20/bffbeeffefffffefffbfbfffeffffeaffbefbfag26/efffbfffffffeafebg13/bfffbfffffffbaffbf",
  "bffbbffffffefffeffeefeffeeg16/bbfbfeaaffffbffffefffbffbffbffeffeg26/eeg15/dfff8ffeefff",
  "feffbfefffffcfffffffbfdfffffffceffdffffffffeffaffeag244/effffffffbbdfffcfcfff8fffffdff",
  "effddefffafffffffdbff9fffffffeeffdfeaffbbeeffefffffdg17/dbfffffbfbbffffeefeffafffffbbf",
  "fffeefeffeafd9ffffeffeeffffbfffffbbffbfbfffffafffbfbffeg31/dfbffdcfffffcfffffefbg14/df",
  "fffffcfffffffbg15/efffffeg40/bfbff9bg16/dfffff9g20/bfffbfffffffbffbg25/dfffdfffffffdfb",
  "fffdg11/dfffdg27/bfffffbfffdfffdg32/bg12/effdfbfffbg19/ebff9fffffffefffffbbffffefffbfb",
  "fffffffffbfeg22/dg11/dffffdg19/efffffeefddffffefdeffffdfffdfdeefffdeg17/eefedg26/effff",
  "fffdfffffffdfffcfffeg15/cfffffdfffdg13/efffffdg34/bfbfffffeffabfaffaffbbfaffeefeg27/af",
  "fbfafffffaffffffffag32/bbg16/bffbfffeg15/cfeffffbbfffdbbfffdbffdfefffbfefffffffeg29/bf",
  "fbefffcg23/dfffffffdg13/bffbg12/efffffffafebg25/abfffffffffefffeg11/cfffbfddffbfffeeff",
  "ffdfffffcbg16/eaffeffeffdg13/dffffbffffffdffff9g14/bfeg15/bfbfffffffffbfbfdg17/dg24/bf",
  "ffbfffffbg13/bffbffbbffffeefcffeefdfffbfaffeeffffbffbffbbffffaffdffeffbbfffffffeffcdg1",
  "3/bg10/dffffdfffffffeffffcg17/efffeg13/ceffffceffdfffffffcfffaffeffddg32/efefffffefefb",
  "fbfffffefffafbfffffag11/bfffffffeg15/bg33/afffeaefefebffbfffffbffeefffffffbfffbfffeeeg",
  "10/aaffffbffffeaffbffffffffeefeg18/bg12/effffbffff9feffffffeffdg13/deffffffffbfeefffbc",
  "fffdfefffbbdfffbffeg118/"]

/-- Packed bitset 72 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask72 : Nat := sunMask% [
  "g25/effefffffeg23/ag26/eg11/effeg155/bffeeg23/bg22/effafffbg259/efffffag17/eg11/bg14/a",
  "ffbbfeffeg30/bfffffffeffeffafffffbbffffeefffffafffffffeffeeffffbfffffbbg10/afffbfbffeg",
  "51/bg29/bg62/bffffbbg43/bfffbg10/bg87/bfffffbg58/bfffbg20/bg16/bbffffffffbg265/bfffffe",
  "ffabg10/efffeg49/ag33/bg19/bfffeg17/efffffbfffffbg13/bfffffffffeg29/bffbffffeg45/bffbg",
  "22/eg26/bbg35/bg34/bg74/bg11/bg44/bfffbg19/bffbg15/efffffbfaffeeffffbffbffbbg22/effeg3",
  "8/eg26/eg35/affeg38/efffffefffbfbfffffffffafffffffbg11/bg23/bg132/bg49/eg11/efffbg11/b",
  "fffffffeg118/"]

/-- Packed bitset 73 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask73 : Nat := sunMask% [
  "g28/eg11/bg17/bg41/eg151/dfff9g27/bfffffffffdg15/bfffbg259/efefffag13/efffag11/bg17/bg",
  "36/bffffffffeg11/bfffffefffffaff9ffffeg35/eg43/cg59/eg40/bffffdg48/bg10/bg25/dg29/dg31",
  "/bfffffffffdg49/eg29/bff9g14/bg89/efffffffeg39/eg37/dg11/dfffeg91/eg11/efffeg49/eg33/b",
  "g19/bfffeg27/dfbfffdfffffffffbfefffffffeg29/bffbffffcg45/bffbg12/efffffffffebg26/bg32/",
  "dffbfffffffffdg27/efffffdg45/bg17/bfbg13/dg179/cg17/efffeg13/cfffffdg11/cfffaffffffdg3",
  "2/efefffffefffbfbfffffffffafffffffbg11/bg23/bg132/bg22/9feg33/bfeffffbdfffffffffbfdfff",
  "bg121/"]

/-- Packed bitset 74 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask74 : Nat := sunMask% [
  "g24/efffefffffeg65/eg27/eg15/efffffffefffffeg21/eg393/efefffeg17/eg31/efffeg39/eg17/ef",
  "ffffefffffffefffeg31/eg43/efffffeg53/eg391/efffffffeg185/efffffefffffefffeg107/eg17/eg",
  "35/eg33/efffeg61/efffffffffeg37/efffeg37/eg17/efffeg53/eg229/efffeg13/eg17/efffeg39/ef",
  "efffffefeg13/efffffffeg181/eg11/eg35/eg143/"]

/-- Packed bitset 75 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask75 : Nat := sunMask% [
  "g28/efffffeg15/eg47/efeg151/dfffdg37/dg279/efefffeg17/eg75/eg17/efffffefddg40/eg37/dff",
  "fffcg59/eg45/dg115/dg229/eg193/eg11/eg111/eg27/dfffffdg19/eg33/efffcg61/efffffffffeg41",
  "/eg17/ddg12/dfffffdg21/efffffdg47/eg31/dg17/dg161/cg17/efffeg13/cfffffdg11/cfffeffffff",
  "dg32/efefffffeg15/efffffffeg69/efffefeg17/eg87/eg11/eg35/efffffdg11/dg125/"]

/-- Packed bitset 76 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask76 : Nat := sunMask% [
  "g19/eefffaeg16/eeffeffeffbbbffffbg30/bffffffeeffbg36/bbffbfeefffffeg11/aefffffffffbbff",
  "bfafffffeeg10/aeffbffeg28/bbefffbg11/effffffefffffeefffffffffefffffbbg10/eg15/affeg245",
  "/eg16/eg17/eg23/eeg10/eeg41/effeffbffbffaffffffffeffeefbbfeeffffeeffffbfffffafffbg55/e",
  "fffffbfffffbg17/ag17/ag16/eefffffeg33/bffffbfffffbfefffafffffefffefffefefffefeffffffff",
  "feffffbeg41/bfffffbg11/bfffffbg17/bg90/affbffffffffeffbffeeg10/bg54/eg31/effeeffffefff",
  "ffeg17/eg52/eg17/eg17/eg29/eg36/bfffbffffag11/efffffeffffffffbeffbg10/bg23/bg79/bfffff",
  "bg47/bfffffbffffbefffeg48/beg47/bfeffbffffffbg11/eeffeffffffffbfffbfeg10/eaffffeeg10/a",
  "effeffeg29/eeg13/bfffffeg14/bfffbg31/eg30/eg10/eg16/eeffeffeefffffffffeeeg10/effffeeg1",
  "0/eeffeg25/bfefffffffffbfffffbfffffaag16/eeg11/bffffeaffffeeg10/efffaffeeg27/bbfffffff",
  "fbfffffffbfffbg26/bffbg19/bfffbg145/eg11/afffffeg29/bg17/bg31/effbfaeffbfeffeffbffbffa",
  "ffaffeffeffefffffafffbfeeffffbffbffefffffeg11/efffffeeffbffffff"]

/-- Packed bitset 77 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask77 : Nat := sunMask% [
  "g20/eg25/eg133/eg17/eg77/eg17/eg15/eg283/eg23/eg11/eg45/eg21/eg11/eg135/eg57/eg31/efff",
  "ffeg377/eg17/eg17/eg75/eg11/efffffeg193/efffeg49/eg71/efffeg25/efffffeg11/efffeg33/eg1",
  "9/eg81/eg27/efffefffeg27/eg83/eg17/efffffeg11/efffeg253/eg17/eg79/eg47/eg45/"]

/-- Packed bitset 78 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask78 : Nat := sunMask% [
  "g98/eg45/eg35/eg395/eg53/eg67/eg11/eg135/eg57/eg415/eg65/eg45/eg11/eg199/efffeg151/eg1",
  "7/efffeg53/eg81/eg35/eg39/efffeg67/eg17/eg17/efffeg253/eg11/eg85/eg83/efffffffff"]

/-- Packed bitset 79 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask79 : Nat := sunMask% [
  "g19/efffffeg16/eeg107/eg28/eg24/eg388/eg36/eg53/eg12/eg82/eg47/eg17/efffffeg50/eg31/eg",
  "297/eg14/eg182/eg11/efffffeg193/efffeg121/eeffeg14/eg10/eeg17/effeffeg29/eg20/eg50/eg3",
  "0/eg10/eg24/eg129/eeg20/effeg250/eg17/eg79/eg10/eg17/effeg14/eeg10/eg17/eg16/"]

/-- Packed bitset 80 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask80 : Nat := sunMask% [
  "g24/eg73/eg81/eg517/eg205/eg31/eg265/eg35/eg193/eg11/eg199/efffeg151/eg21/eg53/eg247/e",
  "g21/eg253/eg97/eg93/"]

/-- Packed bitset 81 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask81 : Nat := sunMask% [
  "g20/efffffffefffffeg15/eg47/efeg43/eg13/eg21/eg395/eg53/eg43/eg23/eg43/eg43/efffffeg53",
  "/eg51/efffffeg303/eg29/efffffffeg171/eg13/efffffefffffeg17/eg181/efffeg61/efffffffffeg",
  "27/efffffffffefffeg15/eg21/eg17/efffefffeg49/eg247/eg17/efffeg135/eg11/eg23/eg47/eg33/",
  "eg11/eg53/eg115/efffffffff"]

/-- Packed bitset 82 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask82 : Nat := sunMask% [
  "g34/eg15/eg47/efeg43/eg13/eg21/eg395/eg53/eg43/eg23/eg43/eg43/efffffeg53/eg391/eg193/e",
  "fffffefffffeg199/efffeg61/efffffffffeg37/efffeg37/eg17/efffeg53/eg247/eg17/efffeg253/e",
  "g11/eg169/efffffffff"]

/-- Packed bitset 83 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask83 : Nat := sunMask% [
  "g28/efffffeg15/eg47/efeg43/eg13/eg21/eg395/eg53/eg111/eg43/eg59/eg391/eg193/eg11/eg199",
  "/efffeg61/efffffffffeg37/efffeg37/eg17/efffeg53/eg247/eg17/efffeg147/eg71/eg33/eg11/eg",
  "179/"]

/-- Packed bitset 84 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask84 : Nat := sunMask% [
  "g28/eg21/eg47/eg45/eg35/eg395/eg53/eg155/eg59/eg57/eg333/eg193/eg11/eg17/eg181/efffeg6",
  "1/eg47/eg41/eg17/efffeg53/eg247/eg17/efffeg253/eg11/eg169/efffffffff"]

/-- Packed bitset 85 in the quad geo2r02pos z certificate. -/
noncomputable def certificateQuadGeo2R02PosZMask85 : Nat := sunMask% [
  "g28/eg21/eg47/efeg43/eg431/eg53/eg155/eg59/eg391/eg179/eg13/efffffefffffeg17/eg181/eff",
  "feg61/efffffffffeg37/efffeg379/efffeg147/eg23/eg81/eg11/eg53/eg125/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R02PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R02PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R02PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R02PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R02PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R02PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R02PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R02PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R02PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R02PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R02PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R02PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R02PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R02PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R02PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R02PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R02PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R02PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R02PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R02PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R02PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R02PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R02PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R02PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R02PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R02PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R02PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R02PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R02PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R02PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R02PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R02PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R02PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R02PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R02PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R02PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R02PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R02PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R02PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R02PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R02PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R02PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R02PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R02PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R02PosZMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R02PosZMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R02PosZMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R02PosZMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R02PosZMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R02PosZMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R02PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R02PosZMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R02PosZMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R02PosZMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R02PosZMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R02PosZMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R02PosZMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R02PosZMask57
private noncomputable def m57 : Nat := certificateQuadGeo2R02PosZMask58
private noncomputable def m58 : Nat := certificateQuadGeo2R02PosZMask59
private noncomputable def m59 : Nat := certificateQuadGeo2R02PosZMask60
private noncomputable def m60 : Nat := certificateQuadGeo2R02PosZMask61
private noncomputable def m61 : Nat := certificateQuadGeo2R02PosZMask62
private noncomputable def m62 : Nat := certificateQuadGeo2R02PosZMask63
private noncomputable def m63 : Nat := certificateQuadGeo2R02PosZMask64
private noncomputable def m64 : Nat := certificateQuadGeo2R02PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R02PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R02PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R02PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R02PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R02PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R02PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R02PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R02PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R02PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R02PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R02PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R02PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R02PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R02PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R02PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R02PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R02PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R02PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R02PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R02PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [30843, 35, 197477, 63795, 72382, 70573, 126877, 187320, 59185, 163982, 59297, 124856, 28501,
    126797, 30914, 172735, 22440, 6936, 22800, 167787, 135899, 371, 72402, 227, 59157, 212456,
    68831, 7115, 7688, 141685, 77932, 227385, 59553, 25270, 59525, 225225, 70923, 34034, 65972,
    627, 164058, 167142, 91599, 7593, 95910, 59480, 179848, 150474, 69112, 187377, 141275, 8056,
    33654, 145465, 73014, 193557, 194037, 128611, 41363, 73041, 34449, 17790, 173984, 193573,
    156566, 136748, 51341, 64278, 102182, 91723, 25353, 167320, 193590, 40313, 91706, 118289,
    134429, 72757, 25378, 70320, 45211, 101972, 38635, 25706, 34350, 51006, 200697, 66015, 174480,
    118425, 1316, 76912, 120806, 1144, 41353, 125107, 86477, 189734, 18379, 17749, 1239, 98989,
    129315, 135961, 194665, 151136, 125201, 176440, 136105, 155342, 136092, 170327, 129437, 77143,
    38926, 120899, 121157, 64362, 209255, 66300, 2207, 147869, 170433, 189939, 125563, 170238,
    45844, 102398, 121015, 71214, 77077, 42631, 189977, 146710, 61530, 40569, 39039, 170382,
    41130, 38738, 77013, 117779, 18984, 115464, 117749, 86316, 60375, 147446, 180547, 150927,
    136815, 187836, 41254, 45793, 128923, 213092, 193673, 121282, 34676, 125136, 34808, 183538,
    105853, 154654, 68491, 200178, 189987, 241021, 179232, 46729, 45579, 180275, 101031, 93178,
    198226, 232269, 10980, 101181, 78859, 96602, 179254, 175210, 106420, 98366, 42685, 109366,
    182440, 88125, 53937, 43738, 209599, 81709, 29239, 164385, 173737, 138035, 115249, 138070,
    65240, 73235, 174461, 147584, 89779, 107288, 92399, 86615, 225296, 73559, 114486, 242760,
    138157, 20024, 20048, 9424, 190168, 82183, 74220, 164724, 138166, 197615, 61679, 46194, 46898,
    193706, 194255, 53735, 96615, 92694, 187451, 20226, 73916, 33850, 9485, 179543, 121491, 11325,
    127873, 46282, 216294, 68189, 32318, 102876, 107325, 225292, 66254, 183349, 40138, 142203,
    134614, 179561, 41529, 216323, 118346, 61252, 20446, 79077, 82127, 127462, 194281, 34702,
    121308, 198212, 107221, 217432, 80024, 53608, 85719, 20046, 140481, 66873, 47395, 35755,
    66904, 154729, 190089, 70415, 242771, 216901, 242786, 52826, 96786, 30115, 29867, 3391,
    130308, 154781, 152075, 134795, 66562, 242813, 11347, 11385, 61900, 85055, 3966, 53092, 92974,
    82568, 108162, 192643, 129764, 115445, 176909, 26962, 138523, 10816, 193733, 181014, 62122,
    226505, 134949, 190382, 204141, 178498, 227482, 176985, 207481, 242820, 188920, 12349, 227493,
    188364, 35916, 240151, 150092, 242838, 12444, 116072, 165170, 116129, 184181, 177010, 138768,
    237212, 149483, 219329, 77628, 62341, 125919, 242856, 4429, 219383, 213434, 109859, 207518,
    171021, 236732, 242879, 162993, 39383, 194855, 193305, 12818, 242881, 4647, 242898, 242915,
    225786, 20594, 85297, 12865, 229041, 145855, 242935, 228292, 242948, 178635, 110083, 12971,
    141664, 127038, 151561, 143120, 185891, 136440, 90441, 55655, 112899, 212206, 202530, 234992,
    228971, 209700, 229101, 213781, 202548, 149596, 209724, 242971, 94362, 216671, 186466, 242977,
    100927, 194437, 243007, 33041, 153553, 179893, 14948, 63110, 233055, 230119, 199555, 173855,
    166296, 135510, 97754, 117284, 117309, 227804, 199595, 174181, 239064, 144439, 243016, 217287,
    161606, 243038, 188542, 183489, 137252, 197226, 37600, 126366, 167624, 191503, 239482, 168655,
    243041, 243057, 196356, 128411, 49239, 227005, 128433, 243076, 63438, 243101, 226089, 202705,
    199741, 15635, 95142, 243108, 95158, 196457, 168255, 85427, 243128]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [227891, 220560, 87130, 140914, 214073, 238370, 196573, 182846, 240909, 180702, 238135, 226182,
    174236, 180529, 186958, 179359, 95302, 49856, 238397, 160304, 124315, 124345, 49941, 203809,
    233124, 214575, 112054, 145093, 89243, 70238, 112100, 112124, 38079, 31650, 243139, 191999,
    38221]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 167723, 72352, 16821, 33547, 44125, 29131, 50339, 42326, 220, 298, 65827, 6979, 158452,
    176247, 89672, 170017, 31270, 72644, 27945, 193203, 43434, 44448, 7148, 33637, 164038, 34221,
    59228, 22743, 50781, 188726, 136279, 195319, 120586, 34134, 33998, 78725, 134171, 159569,
    86241, 66074, 17011, 344, 467, 81325, 392, 39882, 141760, 179220, 26391, 29471, 146652, 7807,
    184227, 59856, 25937, 189766, 50433, 95949, 25893, 34490, 32018, 40451, 1014, 136257, 45064,
    1364, 33707, 70979, 2304, 28570, 66269, 25439, 60033, 170052, 200867, 42378, 136724, 72441,
    1225, 1276, 187907, 8998, 18933, 2693, 89748, 198342, 71161, 222660, 140432, 96155, 179368,
    80949, 102766, 206870, 99631, 162357, 3868, 3499, 42751, 174089, 44012, 95957, 189715, 96033,
    31333, 50961, 79719, 129336, 112368, 91831, 979, 25720, 65386, 25748, 189885, 51914, 221334,
    18946, 86389, 60355, 218596, 115356, 194465, 61386, 214784, 53499, 38928, 2254, 151870,
    138343, 79950, 214376, 19183, 51753, 194501, 51807, 125598, 138361, 118468, 66844, 19946,
    19956, 9420, 101115, 211258, 96539, 65474, 92641, 136652, 142307, 213051, 189261, 128968,
    197617, 92861, 152156, 3463, 61809, 195173, 178477, 209886, 103053, 53119, 113934, 229032,
    54605, 217544, 205824, 74562, 229079, 118561, 130535, 138733, 103455, 238915, 122423, 142681,
    215004, 4703, 162401, 36297, 189302, 94248, 178817, 219748, 80417, 216632, 131937, 228985,
    193416, 147189, 228649, 123898]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 59099, 28173, 28447, 42006, 167832, 7087, 189836, 59209, 120722, 44910, 65314, 90707,
    78890, 60337, 71240, 173035, 18583, 64511, 31032, 39121, 87963, 185357, 54962]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63833, 22266, 28173, 63782, 7087, 193036, 44636, 59209, 59455, 80689, 70637, 597, 29192,
    115114, 120722, 1502, 174615, 23359, 41329, 44910, 51104, 45100, 45246, 7847, 60337, 180113,
    71145, 1542, 18583, 170725, 134531, 35405, 228167, 109383, 87963, 185357, 190337, 130382,
    130465, 54962, 55095, 43178, 191398]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 59099, 28173, 42006, 31261, 167832, 7087, 70637, 190328, 1782, 86059, 65314, 25400, 91807,
    90707, 78890, 71240, 125286, 87859, 64511, 39121, 19426, 142555, 215049, 165379]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [59099, 63833, 22378, 193036, 59455, 167832, 597, 84512, 167732, 70637, 25400, 29192, 44636,
    1294, 120722, 41329, 7847, 1502, 71240, 1542, 18583, 170725, 117820, 134531, 190328, 106086,
    39121, 225731, 130465, 67143, 54962]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 167723, 25035, 22378, 50, 25116, 63833, 44125, 158441, 42326, 135865, 193036, 29131, 63782,
    298, 27945, 7148, 6979, 176247, 89672, 193203, 170017, 70637, 43434, 59209, 467, 22743, 33637,
    97969, 59455, 80689, 66074, 188726, 173694, 189766, 198270, 445, 29192, 392, 136257, 1294,
    72819, 141760, 25937, 50433, 39882, 59860, 120722, 41329, 50961, 1014, 25893, 129336, 1364,
    28901, 28570, 25439, 61271, 40451, 112368, 45064, 7253, 120866, 71145, 154666, 2304, 107756,
    7734, 60033, 96033, 59634, 1056, 113180, 18916, 81494, 84479, 151890, 18946, 192297, 1502,
    1542, 198342, 71161, 34744, 134266, 107724, 164546, 125598, 227101, 80951, 102766, 193248,
    72521, 128968, 31333, 66279, 44910, 7807, 60264, 18336, 17620, 73136, 65174, 1276, 25908,
    7847, 44636, 129560, 29786, 135979, 9663, 194465, 150024, 155817, 138343, 24634, 138361, 1772,
    52125, 152128, 9855, 10915, 19946, 101135, 96539, 134531, 69300, 87872, 35427, 136652, 204078,
    92432, 197617, 26795, 125719, 61770, 125358, 3463, 113448, 145506, 113934, 187881, 190337,
    232745, 12282, 205824, 229079, 118579, 55095, 207579, 194332, 214996, 157698, 201195, 194140,
    189304, 178817, 219748, 48788, 193416, 243162, 177757, 226011, 148650, 243168, 228649, 229669,
    229069, 192950, 229693]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [220, 16821, 33547, 146652, 6881, 184271, 65827, 22716, 134171, 159569, 50781, 72679, 43818,
    44448, 59224, 34221, 179113, 24506, 120586, 184227, 34490, 18583, 17011, 168894, 29471, 72441,
    98132, 136279, 184940, 52648, 228167, 162357, 3868, 158452, 42378, 19584, 72899, 26391, 61386,
    98006, 51807, 118468, 66844, 19956, 185024, 3254, 24681, 109383, 92861, 118561, 228878,
    142681, 69793, 147189, 15167]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [169377, 16821, 41997, 184271, 128748, 22716, 72679, 22732, 78279, 17141, 134171, 159569,
    126889, 168894, 63817, 33998, 24506, 59829, 135910, 155777, 86388, 29471, 28043, 107661, 7755,
    84508, 25402, 98132, 81374, 120586, 184227, 138095, 228167, 136128, 162357, 100173, 38562,
    19584, 44925, 73109, 77964, 1473, 79788, 189957, 19956, 3182, 147760, 30067, 24681, 109383,
    168733, 159845, 229722, 118561, 116123, 69793, 229756, 186371, 188469, 198155, 229643, 150755,
    15167, 228006]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [59099, 146652, 134171, 16821, 33547, 44448, 50781, 59228, 78279, 34221, 179113, 26391, 167732,
    95949, 120586, 184227, 86, 29471, 25402, 45043, 98132, 136279, 34134, 108954, 158452, 66269,
    79719, 84508, 42378, 25720, 100965, 51914, 61386, 79950, 142272, 51807, 118474, 66844, 19956,
    46883, 185024, 61809, 190328, 103455, 150668, 243198]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [59099, 59224, 22716, 44448, 78279, 95945, 155777, 167732, 29471, 59829, 86, 28043, 25402,
    45043, 98132, 175277, 61386, 108954, 142272, 228167, 98124, 7755, 100173, 24506, 84508, 71044,
    19584, 96049, 25722, 100965, 221334, 86388, 134648, 79788, 2254, 8591, 51807, 64510, 195414,
    82055, 130342, 229722, 207638, 186371, 150755]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [59099, 16841, 33547, 44125, 22378, 29131, 27945, 298, 38500, 170017, 167832, 97838, 43434,
    70637, 158452, 42038, 31270, 59375, 59224, 167732, 146652, 44448, 63844, 17509, 120586,
    200631, 188726, 34221, 50707, 179113, 86015, 81167, 41329, 8333, 29471, 22944, 179220, 43575,
    188752, 7921, 517, 28485, 44714, 33723, 28901, 170052, 7253, 141201, 50844, 198270, 26391,
    95949, 28570, 95957, 41219, 79600, 7807, 25937, 125013, 193452, 207017, 112376, 60293, 25445,
    168816, 33770, 78890, 1782, 25400, 979, 113180, 1378, 96229, 114338, 86389, 125243, 61386,
    172948, 18026, 31335, 200867, 79719, 86194, 136257, 164135, 90707, 1364, 72899, 25720, 198286,
    60171, 8998, 51914, 221334, 102331, 218596, 9663, 115356, 180113, 9672, 136775, 180244, 71240,
    43537, 34744, 137566, 125286, 107724, 125598, 96155, 102233, 107756, 121339, 118468, 179368,
    66844, 228026, 97639, 46883, 184287, 117859, 109276, 3155, 86729, 118732, 190328, 174089,
    44012, 71599, 173004, 107350, 92982, 88019, 62088, 74182, 142346, 119942, 66269, 60177, 60217,
    59634, 46390, 72441, 60264, 18321, 897, 91807, 128628, 89748, 86276, 162295, 71161, 214784,
    2254, 45790, 174625, 24634, 73535, 8591, 51753, 45893, 194501, 170459, 61509, 66395, 77093,
    85700, 128937, 19260, 46694, 76960, 225638, 87789, 129643, 170725, 9420, 194736, 20088, 52659,
    222411, 134731, 134531, 140508, 78097, 214415, 120020, 89910, 200116, 10068, 82331, 64511,
    213051, 189261, 152156, 92897, 217383, 61809, 113449, 135928, 106086, 209886, 19426, 216317,
    88161, 163121, 53421, 148000, 86809, 77469, 108204, 102979, 32384, 130342, 225731, 243214,
    217544, 192656, 243218, 225744, 193771, 157580, 130465, 74562, 114645, 225765, 114656, 130535,
    138733, 67143, 142555, 238915, 179376, 214947, 214972, 55286, 207650, 4703, 162401, 165379,
    122572, 79527, 238741, 130972, 86922, 120167, 88835, 120189, 232413, 227640, 229959, 160042,
    94248, 178817, 219748, 216632, 228048, 150702, 243243, 80460, 193416, 137207, 27519, 56787,
    224908, 174803, 236137, 194672, 148650, 202608, 6264, 229693, 123898, 238060, 106310, 172151,
    193197, 215487, 162652, 105237, 57904, 220827, 232647, 239131, 196612, 159696, 218177, 38030,
    173915, 58452, 162001]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16, 3, 72352, 28451, 22463, 59136, 164038, 28173, 167308, 220, 7148, 195319, 81325, 24032, 467,
    33637, 184227, 59856, 40451, 1014, 184580, 7639, 96409, 72697, 65386, 193600, 42006, 18178,
    26371, 86059, 42378, 45172, 84479, 120358, 2693, 18946, 192289, 193632, 189856, 1772, 185024,
    187938, 146975, 3463, 113934, 47182, 138285, 82545, 64598, 74141, 203198, 84780, 215004,
    215049, 218759, 4878, 238801, 136044, 175754]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [167723, 3, 220, 89672, 7148, 164038, 78279, 467, 50781, 80689, 22743, 1014, 70597, 81325,
    33637, 184227, 50433, 95968, 42378, 84479, 59856, 66074, 2693, 189856, 176852, 185024, 146975,
    25439, 45043, 1294, 81448, 60018, 7847, 65386, 189885, 176652, 18946, 192289, 1502, 127209,
    142272, 46617, 19946, 19956, 80949, 92641, 54404, 47524, 136652, 81988, 3463, 145506, 2487,
    122046, 113934, 205824, 229079, 214996, 201360, 80417, 197945, 117202, 232930, 238801]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [72352, 30879, 40503, 28451, 447, 78279, 97489, 77944, 16902, 50781, 119023, 95968, 27986,
    149976, 80689, 70597, 180761, 65942, 25475, 154614, 22463, 184580, 59856, 33678, 24032, 86059,
    96409, 137820, 25914, 72697, 2693, 18946, 193600, 176852, 47408, 216071, 47182, 86799, 43861,
    80676, 183220, 18178, 25439, 18196, 51097, 45043, 18917, 176652, 79788, 66778, 142272, 176479,
    81614, 170493, 233921, 19956, 84944, 54404, 3113, 80038, 66456, 146975, 85030, 138285, 73718,
    4066, 113961, 190243, 103140, 243261, 243271, 12895, 215049, 218759, 28827, 80417, 136044,
    203405, 105359]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [30879, 40503, 28393, 447, 97489, 89672, 78279, 70597, 29358, 16902, 95968, 80689, 65942,
    178389, 31288, 117595, 33637, 22463, 180761, 43533, 149976, 33678, 18178, 7995, 18946, 157223,
    167934, 142272, 176479, 176852, 81060, 127902, 86799, 183220, 25439, 18196, 40320, 129336,
    45043, 18917, 45172, 60018, 197557, 183769, 137953, 176652, 66778, 73335, 26019, 1772, 25806,
    207118, 19956, 92641, 174554, 146975, 64244, 179996, 3463, 145506, 85030, 125733, 218395,
    82545, 226449, 73718, 64598, 74141, 113961, 216861, 243280, 74594, 229079, 12895, 27221, 4925,
    131902, 197945, 117202, 243198, 177834, 175754, 186962, 105359]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 59099, 25035, 22378, 63833, 44125, 50, 135865, 193036, 29358, 86, 63782, 33637, 158452,
    43434, 176247, 59224, 70637, 59280, 78279, 63844, 170017, 44448, 27945, 70597, 80689, 29471,
    517, 198270, 298, 447, 81494, 167796, 117595, 100965, 95949, 66269, 96205, 41329, 43533,
    113180, 1294, 25937, 193452, 167732, 61271, 95968, 45043, 45064, 25445, 120866, 28901, 51479,
    25439, 7807, 1056, 84479, 7847, 44636, 221334, 193602, 86389, 157223, 61386, 1542, 227420,
    2254, 107756, 18196, 31335, 84508, 59634, 25400, 1364, 25908, 19614, 18946, 1502, 9672,
    102672, 71089, 8591, 107724, 192362, 227101, 118474, 86546, 109255, 62088, 102963, 91369,
    60177, 18321, 18336, 45172, 33770, 25748, 135979, 9663, 71161, 66778, 134266, 24619, 73535,
    51807, 1772, 129618, 225631, 129643, 141397, 66844, 69291, 80951, 102766, 134731, 134531,
    35337, 46883, 47482, 64244, 136652, 47010, 127902, 128991, 92897, 217383, 125719, 3463, 61809,
    190328, 149451, 54021, 4012, 187881, 216317, 226429, 226449, 176765, 86809, 74182, 39317,
    142346, 119942, 216861, 134882, 115864, 88367, 54749, 192656, 185477, 243304, 114645, 229079,
    225765, 243312, 214887, 67143, 238915, 179376, 4597, 130972, 4856, 232390, 55637, 243335,
    131073, 13524, 243352, 48788, 137207, 27519, 56787, 206377, 229656, 104468, 224908, 117202,
    243198, 148650, 186495, 217963, 243361, 229693, 117383, 76002, 225181, 172151, 243384]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [167723, 7148, 29131, 25116, 59211, 38500, 33547, 31270, 34221, 146652, 164038, 89672, 179113,
    120586, 22743, 188752, 26391, 188726, 50433, 120722, 59455, 28570, 96033, 200867, 1014,
    136257, 66074, 467, 41219, 64074, 50961, 25893, 112376, 7253, 51914, 86276, 102331, 115356,
    71240, 79950, 164546, 142272, 125598, 65474, 77309, 228026, 86729, 204078, 152156, 81988,
    113934, 71305, 114207, 114656, 80092, 157698, 193416, 232930]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [167723, 30879, 25116, 59211, 158441, 89672, 180107, 173692, 467, 120722, 155777, 50433, 59455,
    22743, 64074, 50961, 24506, 136257, 112368, 98132, 175277, 59873, 66074, 109054, 228167, 7734,
    100173, 19584, 44925, 18916, 7253, 96049, 51914, 192297, 159767, 134648, 154666, 164546, 3016,
    52125, 190188, 87872, 204078, 125358, 82055, 114207, 130342, 205824, 229722, 12493, 165355,
    207638, 55286, 12895, 157698, 186371, 193416, 177778]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30879, 29131, 40503, 44321, 42038, 7159, 33547, 50368, 146652, 134172, 31270, 64991, 97838,
    188752, 28393, 38500, 179113, 16902, 112376, 28562, 51097, 18026, 24538, 18917, 7989, 7253,
    96049, 180113, 228026, 228167, 22585, 200867, 44929, 129336, 136257, 164135, 1346, 25720,
    51914, 81664, 102331, 218596, 86298, 180244, 137566, 125598, 9420, 77309, 222411, 214415,
    174546, 84989, 152156, 174089, 122139, 113961, 44077, 108204, 47703, 225731, 12493, 214972,
    12895, 165379, 238741, 86922, 160042, 243243, 193416, 177834, 193197, 132949, 178947]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [179080, 30879, 44321, 7159, 50368, 59211, 40503, 158441, 146652, 134172, 102084, 25116, 38500,
    64991, 173692, 28385, 51097, 155777, 31215, 187688, 16902, 7734, 100173, 73115, 7989, 189919,
    228167, 22585, 200867, 24506, 24538, 164135, 7487, 1346, 18917, 77133, 59873, 51914, 81664,
    192297, 113349, 164546, 73571, 174700, 190189, 102530, 174546, 82323, 115434, 114207, 122139,
    79850, 170900, 243406, 12493, 12895, 157698, 111384, 177834, 238060, 132911]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 167723, 79441, 25035, 158441, 25116, 63782, 126889, 135846, 22309, 59297, 135865, 193036,
    28501, 98124, 78279, 298, 63980, 167787, 193203, 72660, 371, 43434, 59211, 155297, 17187,
    127415, 25260, 95869, 129285, 198049, 97848, 44636, 17550, 17505, 158477, 72866, 72819,
    150474, 33707, 141760, 16958, 40893, 29399, 159084, 137710, 128748, 34034, 43571, 189836,
    120341, 167757, 99006, 173692, 180107, 156597, 155777, 59873, 198270, 120651, 180165, 25908,
    120806, 106392, 34526, 97969, 107673, 7651, 160030, 34350, 203965, 84508, 175277, 1294, 60018,
    41337, 60177, 31333, 24506, 71044, 90707, 1152, 64278, 18354, 129315, 81494, 7732, 51479,
    100173, 136724, 17790, 60268, 24320, 87677, 45277, 45043, 7198, 44921, 73115, 96049, 38635,
    29529, 17599, 60797, 81756, 150024, 147446, 150927, 162297, 29981, 19709, 194501, 34676,
    23257, 77143, 18965, 9663, 206278, 194467, 108923, 102676, 84662, 1542, 96255, 9089, 121182,
    134493, 28114, 121238, 222647, 125261, 2207, 60934, 24619, 73535, 164546, 134305, 195496,
    28066, 29784, 77013, 31566, 90912, 117779, 151136, 115466, 51517, 9076, 226476, 127562, 9705,
    98203, 179738, 136614, 77043, 183257, 134667, 198867, 23325, 64404, 52058, 45793, 128923,
    155342, 170327, 156763, 19183, 45873, 121292, 65240, 1772, 121911, 189607, 86546, 117859,
    3113, 138466, 141410, 154766, 92432, 24681, 66982, 163420, 90990, 93285, 130217, 179775,
    135930, 197778, 85728, 82425, 115309, 135979, 1502, 86316, 159445, 45291, 26457, 24379, 8788,
    155817, 138053, 19759, 219208, 200937, 217432, 182305, 114486, 241229, 20046, 192578, 11035,
    113405, 84951, 31322, 47482, 3186, 174563, 64510, 228167, 79023, 136911, 170584, 214602,
    72521, 168050, 113439, 39054, 29714, 176885, 197993, 26795, 109014, 96841, 118732, 125719,
    66254, 42751, 69343, 106084, 180000, 24728, 120126, 34900, 53092, 85103, 69372, 187881, 3532,
    93324, 82055, 157474, 30203, 200241, 217462, 190272, 11629, 147831, 74110, 109208, 151904,
    106662, 142153, 187435, 46106, 179363, 198829, 20048, 80951, 194598, 129992, 224422, 114419,
    66891, 151031, 182285, 28221, 136652, 125690, 147937, 47122, 168064, 109383, 230395, 121987,
    54474, 10259, 53965, 102876, 92897, 90044, 118748, 149451, 54029, 193717, 53119, 134614,
    226620, 10448, 74033, 10475, 136362, 24787, 176490, 73449, 9572, 241247, 82668, 130342,
    229822, 206527, 240965, 147334, 207036, 232279, 243414, 103266, 205824, 170900, 185477,
    243431, 12386, 229079, 134981, 229722, 27079, 198561, 109719, 243406, 109744, 159189, 85777,
    78517, 229883, 213423, 12663, 90225, 152419, 159856, 190585, 227554, 159880, 209660, 243454,
    210188, 207638, 185691, 181236, 204259, 90330, 157698, 110067, 160680, 225865, 71928, 55360,
    91121, 208912, 91399, 171155, 228320, 128101, 207711, 135200, 207129, 210965, 243457, 99782,
    13651, 152878, 110411, 110426, 155728, 243479, 243496, 190919, 205625, 206074, 181469, 186054,
    157865, 226650, 193353, 204470, 242728, 226661, 216414, 131439, 215830, 243518, 116695, 48147,
    27401, 36932, 93796, 99893, 237377, 234701, 177495, 168528, 158078, 196093, 67403, 175177,
    143749, 227769, 93894, 204590, 158096, 209229, 158119, 237522, 204619, 122964, 122987, 93964,
    198026, 227035, 48703, 56677, 177602, 208106, 225477, 104325, 177658, 146064, 154895, 232791,
    132069, 56787, 206379, 226787, 117136, 243534, 229656, 197967, 239544, 5813, 204938, 48892,
    232856, 132165, 132179, 111384, 243540, 104522, 48945, 6001, 100008, 199506]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [226831, 6108, 224921, 243559, 132375, 233576, 75689, 228651, 132406, 146109, 132431, 15167,
    41717, 243581, 108722, 126321, 27614, 198457, 192950, 243361, 15296, 104797, 228141, 243586,
    94826, 144520, 161649, 225500, 132665, 243613, 163348, 225238, 37675, 186620, 37700, 161711,
    72285]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [30843, 35, 63795, 50, 22378, 187320, 44125, 63833, 126877, 59262, 126797, 124856, 6835, 72382,
    30914, 41997, 76859, 7144, 447, 22716, 135899, 28901, 95945, 72402, 237, 59455, 28043, 80689,
    193573, 22743, 33637, 120722, 168894, 73014, 69110, 196910, 176249, 42028, 22732, 193590,
    59829, 70923, 65972, 100965, 17141, 162738, 66074, 34548, 134421, 50961, 44910, 25893, 19584,
    1276, 170017, 7755, 25439, 61271, 95890, 113180, 98132, 34321, 25722, 41378, 86388, 134648,
    47293, 95957, 76997, 174494, 25402, 1056, 45064, 18916, 51006, 7847, 18946, 77964, 192297,
    120918, 64362, 183752, 108954, 134266, 138070, 227101, 145646, 52125, 71214, 41428, 9485,
    3884, 159142, 85055, 118289, 1014, 66279, 7807, 129336, 173984, 17620, 45246, 73136, 45172,
    1148, 84479, 7688, 145631, 81709, 18984, 121789, 121810, 71161, 187826, 79788, 138035, 125557,
    136092, 121015, 188566, 9855, 99554, 92399, 19946, 9900, 138157, 232246, 69300, 87872, 66904,
    92747, 195414, 106420, 121491, 162357, 109419, 20292, 3463, 145506, 121523, 243623, 218395,
    232745, 190382, 232297, 134994, 199026, 145779, 109869, 157636, 232761, 82945, 88611, 169592,
    243644, 91109, 204272, 229756, 160640, 101360, 94362, 229643, 100927, 229016, 201075, 21567,
    229218, 196341, 229693, 137252]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16821, 169377, 27945, 72679, 179848, 89672, 184271, 392, 172735, 50433, 187683, 229269, 70573,
    188726, 29574, 107661, 25378, 136257, 81374, 194037, 2304, 63817, 467, 487, 40451, 59634,
    167320, 112368, 78290, 135910, 95851, 115351, 194255, 197617, 11332, 40538, 200697, 125105,
    86473, 1364, 129560, 1473, 34744, 189957, 140377, 41414, 35819, 35476, 42685, 3391, 69344,
    243662, 118579, 116123, 39383, 165355, 69793, 4707, 188469, 193416, 104469, 186466, 150755,
    6273]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [184, 169377, 68771, 173944, 39829, 72679, 89672, 251, 187683, 229269, 184271, 197497, 72978,
    428, 167732, 7549, 197577, 25378, 78290, 95851, 146802, 178319, 188726, 44443, 487, 112368,
    77133, 119023, 164920, 194255, 71528, 197617, 88140, 150448, 1026, 1364, 25931, 87439, 157223,
    193646, 151202, 183268, 217022, 42685, 11305, 3391, 196960, 190328, 69344, 232817, 39383,
    188469, 104469, 209766, 114957]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [59091, 428, 89672, 167732, 172735, 70637, 194037, 44448, 487, 136257, 29358, 467, 59634, 40313,
    112368, 18379, 151890, 71124, 151202, 194255, 22440, 200697, 40451, 167320, 25378, 70320,
    1364, 120866, 17749, 25937, 206486, 129560, 157223, 159767, 38974, 2304, 107756, 197615,
    92694, 204078, 116123, 165355, 212206, 186466, 243038]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [59091, 173944, 187683, 169377, 68771, 167732, 197497, 428, 172735, 7549, 197577, 87439, 44448,
    70637, 78290, 95851, 29358, 487, 59634, 112368, 18379, 90894, 119023, 151890, 150448, 18905,
    1026, 167320, 44959, 120876, 25937, 157223, 71124, 190022, 142098, 151202, 66844, 64469,
    96555, 183268, 196962, 190328, 69344, 243670, 157688, 111399]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [30843, 35, 187300, 169377, 68771, 63833, 6835, 168395, 59262, 184, 30914, 76859, 251, 150448,
    22716, 447, 28901, 25184, 97838, 41997, 72402, 135899, 167732, 7144, 80689, 670, 197577, 428,
    59455, 197497, 168894, 78290, 119023, 107183, 90894, 29574, 124833, 120722, 187683, 41061,
    229269, 44443, 184572, 329, 28043, 22732, 65972, 162738, 87439, 197520, 173944, 487, 66279,
    196910, 100965, 34548, 95851, 70633, 17141, 50965, 176634, 146802, 7755, 44910, 19584, 113180,
    59829, 627, 28683, 86388, 78219, 61271, 76997, 42224, 18905, 95890, 1026, 129336, 91869,
    77133, 76912, 38752, 170259, 119540, 182241, 9745, 100782, 214395, 203968, 145646, 52125,
    86615, 80003, 28968, 188845, 24695, 71528, 197617, 134796, 169918, 159142, 85041, 118289,
    95957, 79611, 96033, 25893, 44959, 81483, 44847, 98132, 1276, 120876, 225668, 206486, 25955,
    1828, 145631, 87750, 197773, 121789, 157223, 120918, 125201, 60375, 190022, 76956, 142098,
    38974, 217122, 195376, 99465, 134266, 125557, 106032, 138088, 2305, 26043, 151202, 9855,
    150360, 46121, 74193, 64469, 175148, 232246, 85719, 46841, 20150, 66904, 150953, 147667,
    54427, 11305, 162357, 3884, 196960, 96360, 190328, 145506, 69344, 121523, 35882, 187890,
    26867, 197589, 232994, 109869, 232817, 243646, 23621, 136156, 160620, 91109, 204272, 229756,
    197837, 130837, 101368, 224871, 205877, 151661, 104469, 100927, 150745, 168607, 56955, 111399,
    153647, 114957, 57033, 137252, 132620, 209050]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [44125, 22258, 44201, 72382, 59335, 124856, 7688, 237, 95945, 33637, 22743, 59569, 43410, 42028,
    66074, 141855, 229703, 138070, 134421, 1022, 65174, 7208, 60276, 84479, 178319, 99429, 47293,
    150549, 71214, 192531, 120009, 2361, 194255, 3391, 26833, 218395, 165234, 85294, 194458,
    21567, 232806, 196341, 168661]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [44100, 59091, 44201, 22647, 44270, 59335, 44412, 8056, 237, 66074, 1022, 31514, 45211, 1378,
    43587, 178319, 99429, 120428, 53596, 192531, 53653, 120009, 92695, 194458]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [59091, 44125, 50, 124856, 44412, 22743, 59569, 194724, 44448, 95945, 59644, 7688, 42028,
    193590, 66074, 134421, 84479, 178319, 138070, 71214, 120428, 66844, 225310, 53653, 64520,
    26833, 218395, 194458, 153599, 104827, 168661]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [44100, 59091, 44201, 44270, 120489, 59335, 44412, 95945, 66844, 59790, 59644, 31514, 28611,
    45211, 149927, 1378, 223838, 120428, 136794, 53653, 102427, 92695, 243691, 144301, 241315]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [30843, 59099, 63795, 50, 44125, 63833, 22378, 126797, 124856, 86, 72382, 29358, 80689, 150448,
    72402, 428, 447, 95945, 65012, 172735, 17328, 28901, 167732, 41997, 28385, 33637, 487, 137713,
    73014, 30914, 176247, 51006, 50656, 25937, 41027, 70637, 134421, 51097, 18905, 151001, 193590,
    45064, 180744, 100965, 44448, 25439, 18196, 34577, 113180, 18379, 25722, 170017, 61271, 66015,
    66279, 18916, 84479, 7847, 7688, 206486, 134648, 38974, 66778, 51807, 2305, 3016, 71214,
    151202, 118303, 95968, 59644, 167320, 25402, 173984, 19584, 243698, 192297, 183752, 159767,
    145550, 134266, 154636, 45844, 138070, 102277, 196962, 43738, 114207, 61243, 23580, 134829,
    72757, 22946, 18336, 45172, 7989, 120899, 18946, 193602, 18984, 157223, 209255, 195376,
    138035, 121015, 52125, 9855, 107221, 225631, 92399, 96502, 141399, 66844, 64469, 167977,
    138157, 61112, 66865, 47395, 92633, 96555, 190189, 46898, 66904, 89920, 100490, 128977,
    115434, 217383, 66115, 190328, 196979, 159142, 85055, 218395, 224371, 113477, 243713, 108061,
    69689, 198846, 88233, 113070, 87474, 213315, 232745, 134949, 88367, 237544, 118560, 150092,
    199026, 203514, 243670, 4327, 160640, 68215, 12895, 193324, 110093, 12971, 203034, 206905,
    74812, 36511, 206641, 132100, 100927, 62977, 243729, 175679, 56955, 153599, 240004, 243756,
    205018, 132596, 186569, 117383, 227180, 243041, 57308, 139608, 128366, 231557, 199711, 75969,
    153984]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35, 64935, 187320, 227, 126877, 22716, 41363, 69112, 28043, 194037, 66074, 17141, 59455, 22743,
    80706, 25378, 25893, 40313, 112368, 98132, 59829, 120722, 193557, 210902, 194255, 200697,
    174494, 86473, 1056, 1364, 17749, 34321, 41378, 64362, 227420, 71161, 142098, 8591, 227101,
    107756, 188566, 109255, 197615, 35336, 69300, 195414, 62282, 165355, 229756, 80334, 186371,
    212206, 94362, 137207, 186466, 206313, 243038, 137252]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 7144, 6835, 187320, 227, 50368, 68771, 97838, 197577, 173944, 670, 22716, 78290, 7549,
    59455, 87439, 51252, 168894, 17141, 66074, 22743, 78219, 95957, 95890, 44910, 59829, 120722,
    28043, 28939, 80706, 50961, 25893, 98140, 34321, 120918, 71124, 64362, 190022, 142098, 66755,
    125264, 138088, 120428, 192384, 150360, 232246, 109255, 32301, 109293, 195414, 91001, 35882,
    100306, 229498, 229756, 94362, 242532, 223208]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [41980, 64935, 31237, 64991, 38500, 227, 31215, 126877, 173944, 187688, 70704, 187320, 50368,
    7159, 69112, 70597, 96205, 194037, 40503, 134172, 163662, 200697, 174494, 18321, 125107,
    142119, 194255, 317, 78219, 25378, 72441, 1057, 84618, 164135, 7487, 29474, 193557, 137953,
    64362, 142098, 120964, 227101, 129618, 109255, 35337, 117770, 106698, 114555, 125752, 192459,
    11587, 234674, 109730, 237212, 135176, 74791, 94362, 137207, 206313, 63110, 37600]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [64935, 6835, 31215, 31237, 120510, 64991, 68771, 38500, 173944, 187688, 97838, 31270, 7159,
    51252, 50368, 70605, 7549, 163662, 98140, 96205, 38706, 95898, 18321, 1057, 29474, 17749,
    34321, 150549, 194255, 100306, 317, 78219, 2677, 84618, 7487, 59829, 1276, 120876, 170246,
    120918, 142098, 66755, 120964, 106032, 19730, 207392, 150360, 188845, 118503, 106698, 102841,
    96360, 91001, 145603, 11587, 122104, 85753, 53309, 108159, 109730, 229756, 243763, 243777,
    145865, 83355, 156040, 243691, 137207, 206313, 104827, 181841, 241346, 72290]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [59099, 59133, 68771, 63833, 50, 6835, 30914, 41997, 50368, 28901, 44412, 31270, 72402, 95945,
    150448, 120510, 97838, 59239, 428, 44448, 173944, 167732, 17328, 59521, 78290, 17535, 168894,
    79707, 197577, 7549, 164087, 129399, 134421, 125001, 487, 33764, 51252, 189845, 141279,
    197520, 149217, 137713, 28098, 44867, 170017, 42224, 60325, 34321, 72792, 87439, 73014, 70633,
    28939, 189716, 95890, 96033, 66279, 51121, 180744, 51309, 100965, 34577, 1201, 60052, 22946,
    98140, 1378, 59790, 59644, 45064, 81483, 59793, 78890, 69450, 2305, 151202, 53539, 174032,
    78219, 118303, 38706, 164026, 44959, 45211, 19584, 7487, 59829, 25931, 120876, 18086, 180195,
    89877, 77964, 170246, 170259, 120918, 183752, 223838, 134648, 137997, 113363, 142098, 100782,
    38974, 66755, 154636, 1727, 150549, 121015, 106032, 138088, 120428, 207392, 107288, 66844,
    28968, 188845, 77272, 74231, 187806, 78990, 78859, 73431, 73855, 96555, 10024, 92683, 109293,
    196960, 134796, 190328, 100306, 54523, 198846, 23580, 113070, 87474, 72757, 18905, 59997,
    1054, 25402, 25536, 149927, 115173, 7989, 77133, 1148, 206486, 1828, 203478, 1891, 115313,
    197773, 125201, 159767, 209255, 180469, 121810, 134449, 219121, 125456, 206435, 19086, 45694,
    45700, 198856, 92029, 125264, 203968, 129439, 52125, 107221, 225631, 150360, 225310, 9901,
    198236, 64469, 167977, 136794, 20150, 9445, 118503, 117845, 243800, 189246, 138480, 115408,
    92695, 114555, 136656, 150953, 147667, 66115, 172985, 96360, 26833, 102891, 9548, 69636,
    218395, 224371, 145603, 24745, 30213, 35643, 122104, 108061, 10569, 77412, 151956, 182492,
    232745, 232994, 237544, 103371, 116100, 210157, 199026, 55012, 185700, 136156, 160620, 91109,
    204272, 229756, 224328, 68215, 12895, 243763, 208902, 12971, 135176, 229934, 145865, 36511,
    143238, 131109, 156819, 213621, 143328, 5112, 240487, 139203, 190959, 204437, 55844, 197059,
    190992, 211396, 156040, 80334, 62795, 179610, 224871, 243691, 205877, 14840, 62977, 243729,
    150745, 168607, 242532, 56955, 241315, 153599, 240004, 243038, 63220, 132596, 206666, 132620,
    153763, 104806, 104827, 209050, 168661, 6456, 139608, 181841, 111583, 195289, 172043, 225391,
    241346, 228684, 94905, 72290, 186735]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35, 30843, 184, 22716, 7144, 670, 172735, 28043, 197497, 33637, 59455, 44910, 28385, 80689,
    329, 95851, 17141, 18196, 1026, 7847, 120722, 34548, 2724, 182241, 183268, 147783, 26272,
    61271, 193590, 18379, 91706, 84479, 89692, 201133, 71124, 1533, 42600, 217122, 99465, 134266,
    138070, 227093, 9855, 192384, 19946, 196943, 232246, 140470, 87840, 66904, 35792, 145506,
    69344, 85041, 197589, 209621, 12429, 203514, 229498, 23621, 101360, 111268, 100927, 137252]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [44100, 30843, 187300, 7051, 17159, 16932, 670, 44201, 184424, 184, 7144, 107183, 329, 180708,
    80689, 28043, 34548, 95851, 7755, 86176, 44910, 1341, 129375, 64093, 217122, 66772, 44270,
    18891, 34122, 1026, 28611, 18336, 7847, 2724, 18984, 182241, 136830, 134266, 98004, 227093,
    9855, 232246, 72506, 183268, 147783, 99685, 167353, 54150, 73638, 164894, 18713, 127928,
    209621, 222754, 240424, 101368, 144301, 188623, 156086]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [64935, 31215, 70605, 176247, 115029, 22716, 172735, 28385, 86, 163662, 18196, 33637, 19582,
    170097, 44540, 41027, 17159, 80689, 50957, 151001, 60086, 231724, 34122, 18323, 184854,
    102343, 71124, 134266, 51807, 96502, 26272, 30144, 119047, 183220, 61271, 95968, 40320, 18336,
    1057, 18379, 1276, 91706, 193602, 18984, 73323, 203759, 52022, 2209, 42600, 113349, 80845,
    9855, 134520, 86638, 19946, 164705, 134531, 106690, 89920, 147783, 218646, 69344, 197589,
    99685, 113477, 164894, 18713, 211006, 53309, 88233, 12429, 109730, 203514, 243670, 36262,
    222754, 184519, 242474, 137207, 100927, 94426, 98628, 206737, 243817]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [187300, 64935, 31215, 7051, 176247, 172735, 115029, 50428, 163662, 136279, 197497, 18196,
    96074, 231724, 33637, 28385, 19582, 50957, 147499, 69086, 17159, 86176, 60086, 34548, 180708,
    28611, 173986, 17992, 1341, 64093, 182241, 66772, 134266, 61663, 26272, 53060, 119047, 54150,
    192625, 188240, 96205, 61271, 95968, 34122, 40320, 1057, 18379, 129560, 193602, 102343, 71124,
    156774, 107945, 42600, 86638, 101181, 87840, 61668, 65518, 147783, 52748, 3477, 69344, 167353,
    64554, 211006, 209579, 53309, 23621, 240424, 238537, 184519, 144301, 137207, 188623, 243824,
    243855, 197241, 229587]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [30843, 59091, 30879, 63741, 44125, 72382, 70573, 28886, 29358, 17134, 108767, 40503, 50368,
    30918, 22585, 59224, 78279, 31428, 163662, 16902, 31215, 70597, 68831, 38500, 447, 127415,
    38555, 70704, 7159, 31270, 80689, 70637, 22463, 97838, 179113, 164108, 42028, 7707, 31454,
    234078, 179148, 27986, 134083, 517, 78178, 50939, 167732, 227114, 86015, 50844, 7569, 24538,
    164135, 59927, 8333, 193452, 31474, 151822, 120651, 154614, 81167, 233159, 70320, 18917, 1386,
    43575, 194037, 33652, 207241, 25243, 33723, 60293, 117595, 60171, 30956, 25439, 44929, 7806,
    38635, 17599, 141201, 134172, 51238, 18196, 95968, 18026, 44959, 120866, 101972, 200697,
    45251, 91807, 7995, 1144, 25720, 66265, 98989, 1346, 120802, 41329, 167261, 18231, 34350,
    7847, 41353, 60264, 18321, 125107, 33770, 17749, 18946, 150024, 59644, 17786, 78890, 19614,
    81709, 79573, 9672, 147446, 164339, 8546, 42470, 115257, 73535, 127833, 19716, 138053, 65244,
    34678, 99370, 129603, 86322, 34810, 77093, 9277, 203445, 200178, 170493, 8610, 39039, 34827,
    147584, 225638, 73551, 61057, 220557, 72441, 173984, 225679, 51914, 183769, 206486, 176652,
    64347, 164385, 136775, 180244, 29154, 2254, 80835, 45829, 174639, 60994, 8591, 105901, 206507,
    42631, 19793, 160373, 174476, 19260, 179440, 134349, 179236, 118474, 176852, 86663, 20067,
    77274, 129976, 134731, 35337, 84989, 10092, 92694, 82323, 60636, 115662, 170636, 73673,
    134829, 145706, 82071, 86098, 62088, 118355, 108204, 195454, 95878, 22946, 197557, 137953,
    115309, 180547, 180263, 42600, 66778, 24619, 127209, 155401, 125563, 73346, 40642, 9828,
    66844, 182305, 73559, 167994, 82183, 47391, 149413, 61679, 114419, 174546, 138482, 31322,
    179254, 179748, 107784, 154736, 86729, 64244, 70401, 35487, 11218, 190328, 85030, 174089,
    28155, 149451, 156801, 11534, 149468, 113236, 164894, 10448, 200241, 127705, 24453, 54205,
    122139, 88019, 47194, 102013, 113961, 62071, 73734, 121689, 60712, 138523, 88038, 32384,
    27007, 221330, 71240, 170327, 1740, 19767, 9786, 69460, 207118, 154698, 164724, 174700,
    120026, 175886, 2408, 47010, 128991, 152156, 52285, 84749, 53995, 225449, 11445, 217396,
    165051, 192459, 216317, 243861, 226429, 92974, 234674, 129747, 53384, 213064, 73718, 185265,
    142346, 92555, 96393, 117939, 115877, 134949, 225731, 54749, 225744, 152224, 239864, 243885,
    214887, 67139, 85777, 237204, 222718, 204249, 91100, 177212, 168124, 12895, 225850, 103568,
    110093, 148248, 157750, 243895, 243904, 126126, 181343, 171217, 20813, 90427, 27221, 4925,
    152774, 103697, 148384, 112899, 243933, 228535, 234630, 150702, 117120, 212229, 243243,
    135461, 56776, 243352, 75516, 243938, 209729, 191325, 48930, 233055, 196308, 106971, 202608,
    238831, 144546, 230922, 195309, 104891, 243967, 114185, 127086, 37724, 70108, 225407, 64838,
    94907, 195031, 186724, 243972, 57476, 57510, 57527, 124116, 191638, 226074, 49293, 27674,
    178947, 233773, 135606, 205998, 168255, 99213, 240319, 221924, 233998, 85437, 49519, 243128,
    221949, 141627, 220560, 213986, 154318, 49598, 133239, 161797, 178030, 226127, 83790, 154398,
    186958, 133464, 159696, 105359, 166667, 145093, 226192, 243998, 239144, 145198, 237351,
    226256, 168709, 240113, 234346, 206825, 76503, 166960, 244000, 39720, 187156, 38276, 244022,
    145264, 240349, 124544, 91333, 149180, 203103, 135809, 172680, 39728, 126749, 76825, 178268,
    244032, 226298, 226319, 84300, 151516]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [197477, 22246, 16818, 16841, 50, 29131, 163982, 158452, 44448, 59157, 77944, 302, 124856,
    28901, 38522, 86153, 6928, 146642, 42038, 63844, 16966, 25363, 17509, 25475, 40903, 28393,
    7115, 7688, 151801, 95949, 141685, 59553, 90692, 22440, 179944, 31806, 59480, 200631, 78193,
    78320, 50614, 66039, 193557, 41027, 344, 91723, 17649, 44714, 187320, 41219, 917, 51161,
    187377, 65029, 29471, 60177, 170052, 86194, 45043, 91869, 979, 7228, 69112, 41373, 180761,
    25378, 25400, 86477, 897, 81482, 168816, 51006, 18451, 86389, 9685, 35327, 2294, 107724,
    18178, 134429, 79719, 136257, 45211, 118425, 113180, 25445, 1278, 137810, 194665, 170260,
    218596, 81510, 180113, 64362, 61386, 43537, 179859, 128923, 137566, 222660, 167934, 121002,
    189939, 193686, 19759, 81591, 174461, 198212, 76960, 46711, 225631, 26083, 114486, 85719,
    47408, 66456, 175210, 102841, 129693, 182285, 52764, 61900, 3966, 179561, 185255, 19499,
    73696, 138285, 86799, 28562, 183220, 51097, 65942, 71044, 45131, 7639, 29529, 189734, 18389,
    8998, 102331, 121157, 86298, 209255, 140432, 42253, 138378, 146710, 134673, 51578, 136305,
    174665, 189987, 241021, 152002, 32172, 174506, 170725, 19956, 225296, 175148, 20088, 112484,
    81060, 66873, 214415, 46194, 89910, 64486, 81868, 53755, 187451, 77392, 43722, 92897, 217383,
    183349, 157474, 99498, 12003, 211006, 78875, 18746, 10513, 40796, 53251, 88217, 115784,
    122102, 89951, 82498, 81279, 118350, 4060, 53405, 61252, 4066, 148000, 170668, 176765, 67093,
    86809, 102967, 169115, 39317, 10816, 244055, 170831, 103254, 207481, 192656, 243218, 243271,
    116015, 74594, 147482, 240151, 109744, 142555, 242915, 165379, 228292, 126144, 86922, 120167,
    13434, 55655, 244064, 178834, 131902, 80417, 216632, 228048, 206919, 137207, 27519, 224908,
    14868, 171868, 63106, 166191, 148650, 117409, 104868, 233971, 215471, 244094, 244097, 228684,
    94941, 128411, 238060, 105033, 238863, 175754, 70166, 227005, 21685, 172151, 243384, 137323,
    154357, 105233, 196612, 189496, 49744, 238161, 191974, 124422, 16543, 244119, 105629, 182182,
    16632]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [167724, 63838, 33547, 22378, 65785, 80676, 59185, 193035, 44224, 72402, 44214, 237, 172735,
    76873, 158477, 118230, 44596, 91506, 59514, 50432, 84514, 41179, 43434, 86059, 184580, 34221,
    69001, 77932, 79788, 45905, 66395, 107288, 19573, 999, 40313, 96409, 178389, 192278, 162295,
    136105, 1744, 138070, 125598, 138361, 96155, 85700, 121439, 138157, 54368, 109276, 134747,
    138504, 146975, 52783, 125733, 28590, 88161, 165067, 190211, 190382, 56706]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 41980, 33547, 22378, 63795, 72402, 126797, 137410, 86, 7593, 227, 64991, 84514, 128611,
    172735, 51341, 73014, 43533, 182363, 176247, 170017, 43434, 112376, 160030, 23249, 192278,
    227403, 2207, 155342, 73335, 121282, 216323, 129334, 193590, 34577, 40313, 18336, 18354, 7487,
    112320, 179220, 135961, 117779, 121015, 26019, 125598, 96155, 107288, 138157, 52783, 101855,
    185185, 88161, 108162, 77469, 93088, 216861, 47703, 242820, 238915, 194341, 238741, 106310,
    193197]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [31744, 167724, 65785, 63838, 80676, 33547, 24000, 59185, 44214, 227, 158479, 44596, 107140,
    322, 40523, 69001, 112320, 41179, 31237, 183030, 189715, 79788, 45905, 64991, 100172, 34577,
    96409, 25914, 174643, 51753, 138072, 138353, 129447, 42644, 84944, 109276, 138504, 114560,
    146975, 28590, 121546, 127180, 87452, 233942, 220386, 113682, 173443, 172111, 214105, 76593,
    133899, 133917]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [31744, 3, 167724, 22378, 44214, 63838, 158479, 227, 65785, 59514, 72402, 112320, 78547, 183030,
    173692, 45905, 34577, 125598, 138504, 127180, 233942, 225100, 113682, 132820, 172111]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 22378, 50, 126889, 86, 126797, 158452, 44321, 176247, 180707, 28901, 86145, 17415, 7115,
    44448, 7727, 17187, 112320, 302, 64991, 172735, 7488, 159430, 108857, 160030, 193557, 207086,
    317, 29471, 128611, 41027, 17159, 51341, 176634, 66039, 188751, 25400, 34577, 45043, 25445,
    73014, 96205, 61271, 1057, 96049, 151001, 164174, 60177, 113180, 69112, 81664, 135979, 218596,
    157223, 1502, 180113, 182363, 118289, 51097, 65942, 79719, 25378, 129334, 45131, 1239, 7487,
    194665, 193602, 9663, 209255, 8527, 2209, 113349, 138035, 128923, 179491, 107221, 225631,
    130017, 228167, 40796, 114210, 234125, 46333, 102963, 134429, 84508, 167320, 1201, 897, 18379,
    84479, 9685, 149997, 213224, 225296, 47395, 77312, 47435, 96555, 117770, 102841, 129693,
    69557, 52764, 136652, 127902, 92897, 183349, 196979, 61900, 224371, 18758, 88217, 108061,
    35688, 129764, 115445, 61252, 194281, 79850, 125864, 129795, 216861, 192656, 243218, 157580,
    151309, 4597, 4639, 194341, 228292, 142933, 36424, 244133, 219499, 83260, 190767, 237232,
    127018, 152736, 90463, 194376, 233341, 62572, 191276, 62924, 48788, 137207, 27519, 206377,
    224908, 225100, 235031, 175679, 101416, 104868, 128411, 105033, 117460, 172151, 243384]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [41980, 42038, 97489, 59157, 7688, 40903, 59480, 227, 72402, 63795, 158477, 25363, 17075, 40538,
    7593, 170017, 95949, 43497, 40883, 43533, 78193, 78547, 146652, 487, 63844, 180761, 193590,
    917, 7220, 2708, 86477, 91723, 51006, 135961, 244156, 117779, 192278, 81510, 86298, 64362,
    61386, 121282, 242760, 66873, 77309, 53723, 216323, 86799, 124856, 18354, 29529, 118425,
    189734, 129258, 187377, 25748, 77143, 38926, 102331, 121157, 2207, 137566, 189939, 107724,
    26019, 129618, 174506, 69291, 19956, 138157, 85719, 74220, 140481, 81060, 228026, 3966,
    157474, 170559, 53251, 19499, 89951, 118350, 108162, 4060, 53405, 84780, 119942, 103199,
    170831, 188920, 134960, 12349, 242915, 165379, 244165, 185812, 207736, 244182, 64693, 207127,
    36554, 86922, 55655, 131902, 131919, 242971, 63110, 148650]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [41980, 64935, 63833, 22233, 135865, 102084, 193036, 428, 22699, 44636, 7688, 40903, 63795, 227,
    59157, 24043, 180744, 91507, 155777, 63782, 170017, 72402, 60134, 59211, 17075, 78349, 59873,
    187688, 43533, 95945, 63844, 24506, 45064, 29474, 96123, 77133, 81494, 51006, 187377, 137977,
    189919, 64362, 61386, 124856, 78193, 100173, 2677, 29529, 189734, 73115, 77143, 117779, 78410,
    121157, 127773, 2207, 193481, 106032, 129618, 69291, 140481, 66873, 3966, 157474, 19499,
    118346, 108162, 4060, 82581, 77485, 119942, 177218, 12971, 55614, 55655, 110320, 131905,
    56787, 111376, 63110]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [167724, 22233, 16818, 179025, 22699, 25363, 124856, 25475, 40903, 72402, 89703, 91507, 173692,
    187320, 38522, 168816, 50614, 151801, 84514, 78193, 95949, 41219, 7220, 78547, 146642, 136257,
    917, 96123, 120341, 18261, 86298, 137566, 107724, 125598, 26083, 53723, 157478, 965, 43497,
    189734, 77133, 187377, 38752, 1450, 86408, 227403, 137969, 64362, 38671, 194467, 150923,
    61386, 35327, 92174, 121002, 168956, 174506, 170725, 85719, 140495, 66873, 138504, 119553,
    53755, 101855, 121546, 78875, 170559, 185255, 53251, 19499, 176267, 122102, 103199, 244055,
    170831, 244195, 242915, 207736, 207127, 131902, 131919, 111376, 63106, 148650, 153913, 113682,
    132820]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63833, 64935, 22233, 17285, 169386, 16818, 102084, 179025, 428, 63782, 44645, 22699, 42038,
    40903, 170143, 91507, 38706, 89703, 180744, 814, 223569, 173692, 95945, 487, 45064, 155777,
    187688, 60134, 43533, 78547, 17079, 100173, 29474, 96123, 50614, 78410, 86298, 157474, 19582,
    66278, 29529, 115173, 1278, 73115, 244156, 38752, 86408, 227403, 137977, 151124, 194467,
    102672, 150923, 134266, 121002, 189939, 38828, 168956, 19956, 193249, 119553, 114555, 175699,
    176267, 118350, 4066, 244195, 160640, 207127, 156389, 55655, 131902, 131905, 111376, 153913,
    161711, 132789, 153921, 156142]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [3, 31744, 167724, 16818, 95838, 107140, 17285, 24000, 63838, 17415, 44214, 50, 44448, 158452,
    112320, 25475, 151801, 158479, 69001, 22699, 65785, 78320, 91745, 188747, 86153, 173692,
    41027, 44412, 25260, 95949, 146642, 64991, 187377, 169386, 183030, 66019, 174012, 45905,
    193686, 29471, 41219, 100172, 120789, 34577, 65843, 45131, 45189, 917, 112368, 81482, 7228,
    1278, 35327, 121002, 92111, 179491, 129447, 225631, 198894, 85719, 20088, 112484, 47435,
    214415, 66456, 175210, 138504, 52764, 60661, 19499, 77418, 233942, 14719, 206919, 137207,
    224908, 14868, 174821, 123985, 233971, 113682, 173443, 132820, 172111]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [29131, 124856, 28901, 102068, 322, 96409, 168816, 65029, 189939, 138072, 19759, 175148, 104868]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [22378, 124856, 28901, 322, 1201, 168816, 65029, 189939, 111376, 104868]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [29131, 124856, 102068, 322, 168803, 99324, 65029, 168415, 214395, 99419, 189939, 138072,
    175148, 9933, 102530, 193966]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [22378, 189684, 102068, 322, 40926, 34290, 65029, 45865, 102530, 18813, 193966, 104868]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [3, 64935, 16818, 22233, 22378, 50, 126889, 169386, 86, 17285, 428, 179025, 28447, 17415, 86153,
    210788, 223569, 112320, 40903, 44645, 40926, 151801, 22699, 302, 91507, 814, 159428, 176247,
    170143, 64991, 207086, 90692, 7099, 120789, 89701, 128611, 78547, 34577, 25445, 25203, 50614,
    120341, 17649, 41027, 17079, 41219, 68429, 45131, 160030, 68009, 91745, 173692, 164174,
    187688, 174012, 168956, 45905, 193686, 61271, 965, 66278, 167320, 25400, 1201, 29529, 1057,
    7485, 81482, 96123, 1278, 1285, 69112, 187377, 38752, 1450, 155466, 169413, 227403, 137977,
    182363, 151124, 9685, 149997, 150923, 2209, 113349, 128923, 222660, 121002, 179491, 45873,
    117634, 102530, 117770, 69222, 157478, 46333, 130154, 96205, 65942, 79719, 68847, 84508,
    71044, 1045, 129334, 45043, 45189, 84618, 77133, 193602, 86408, 78410, 81512, 120928, 1500,
    194467, 38970, 176438, 92174, 154636, 45865, 125598, 225631, 26083, 170725, 77312, 47435,
    35749, 193249, 32553, 119553, 130017, 102841, 52764, 73901, 43722, 101855, 121546, 65545,
    170559, 185255, 130114, 176267, 122102, 108061, 18813, 4066, 102967, 129781, 79850, 125864,
    138621, 244195, 242401, 179292, 128051, 36272, 237106, 244133, 219499, 62425, 83260, 143014,
    237232, 207127, 233304, 156389, 55655, 88872, 191276, 14615, 178842, 131902, 205877, 193966,
    137207, 225100, 111376, 104868, 153913, 113682, 161711, 153921, 43300, 128411, 156142, 244219,
    117460, 156148, 175429, 132919, 221880]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [31744, 167724, 95838, 107140, 44214, 25475, 189684, 78320, 65785, 17159, 29471, 95949, 188747,
    35327, 138504, 11602, 131919, 225979, 132820, 172111]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [31744, 167724, 7861, 25475, 188747, 17159, 29471, 95945, 17187, 155777, 52032, 38706, 28939,
    19582, 134266, 125568, 164564, 61011, 73571, 129693, 64554, 12039, 225979, 244235]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [31744, 167724, 95838, 107140, 34176, 7861, 31309, 189684, 25475, 44214, 69001, 24000, 95949,
    188747, 65785, 29471, 28939, 34567, 66019, 12039, 172111]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [31744, 107140, 44214, 34176, 7719, 137410, 25475, 7861, 189684, 65785, 164217, 17159, 95949,
    38706, 28939, 34567, 59695, 59904, 52032, 2258, 193585, 65843, 29474, 66019, 35327, 167929,
    164564, 61011, 192372, 179463, 114555, 53755, 11602, 12039, 43870, 225979, 104410, 63379,
    166508]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [3, 59099, 64935, 22233, 63833, 50318, 63782, 126889, 86, 68326, 31215, 17415, 428, 172735,
    38500, 302, 317, 163662, 16880, 16902, 40503, 28385, 127415, 50368, 176247, 102084, 17075,
    68831, 64991, 33637, 97838, 31270, 17159, 95945, 7549, 150488, 29192, 189091, 207334, 113734,
    691, 31816, 96074, 50603, 137713, 227114, 44448, 78178, 164087, 72792, 44645, 7487, 29474,
    125001, 180744, 51151, 113590, 28186, 128611, 60239, 129399, 69086, 71044, 1057, 78890, 44867,
    167219, 23213, 98992, 155777, 141279, 1201, 137768, 180195, 41027, 61271, 66278, 2677, 1239,
    129315, 60325, 164174, 187688, 38706, 18196, 95968, 79719, 25722, 100173, 1152, 60268, 18323,
    149927, 96123, 120876, 18909, 17786, 29529, 84618, 134421, 68847, 84601, 64278, 45277, 84479,
    22946, 73115, 7989, 1148, 96049, 134266, 136092, 25400, 120802, 1378, 129490, 151150, 164385,
    86316, 159453, 220858, 51502, 119200, 209255, 115373, 226466, 128841, 219121, 162346, 160363,
    45317, 34647, 8788, 23299, 19086, 107945, 179738, 174602, 222647, 60897, 32409, 145550,
    155817, 155342, 154636, 175585, 107771, 25908, 77133, 183771, 206486, 69153, 137977, 51658,
    159767, 180471, 96255, 45619, 102353, 168453, 8804, 24601, 198856, 151928, 64400, 38935,
    142098, 42600, 2254, 80845, 138019, 1727, 138053, 108106, 207392, 190189, 114555, 102841,
    64510, 70904, 196962, 26272, 54012, 82027, 172994, 70431, 224371, 99498, 122104, 30230, 70475,
    23580, 35688, 60712, 88301, 100198, 130255, 91369, 85874, 118270, 33770, 176652, 201133,
    120899, 8685, 193602, 78410, 194467, 187706, 2209, 113349, 173737, 92111, 156763, 86638,
    66844, 170739, 188845, 54357, 47395, 84951, 35755, 46194, 120026, 106698, 147767, 151029,
    89920, 86708, 109293, 53760, 154766, 52764, 115722, 98208, 190328, 69343, 183349, 109425,
    19415, 85103, 121538, 147977, 125794, 54523, 11587, 157390, 170636, 24787, 54205, 60686,
    114239, 53309, 100823, 151956, 53384, 3606, 129764, 64598, 86112, 102637, 79077, 121689,
    164673, 146440, 150927, 119858, 8527, 206416, 38970, 120428, 66425, 150360, 141399, 93165,
    60547, 52569, 167977, 73571, 96513, 106771, 77312, 175121, 224422, 92633, 138482, 61164,
    32534, 100490, 218646, 180000, 2498, 125752, 157371, 149468, 211006, 87452, 107605, 107389,
    100547, 87474, 79850, 74617, 109719, 74714, 28803, 55012, 214496, 185691, 232367, 225817,
    152488, 209946, 243763, 36337, 193324, 116316, 244241, 244260, 208902, 118398, 142933, 183856,
    241040, 160702, 129054, 181343, 62425, 13218, 202242, 83355, 232082, 204327, 62474, 74903,
    136027, 88857, 90463, 232403, 194376, 244280, 244302, 103719, 180326, 91197, 110320, 229952,
    243457, 110372, 152908, 140678, 224454, 32799, 131185, 152948, 244305, 5175, 143382, 224518,
    62630, 188595, 211396, 184519, 215830, 93724, 147113, 37017, 237166, 224598, 158119, 224614,
    224634, 180070, 143843, 122964, 244329, 122985, 163558, 97024, 93964, 158151, 123015, 224671,
    139303, 224677, 94072, 111015, 219698, 212840, 238701, 244344, 30420, 224729, 184036, 224748,
    244360, 222210, 224757, 123316, 100644, 161343, 21485, 116996, 244372, 129118, 224800, 197913,
    56592, 171772, 97713, 154854, 178813, 207272, 244392, 147368, 139538, 137207, 206377, 244404,
    132121, 175679, 179893, 111376, 153595, 123771, 243361, 161617, 63220, 238548, 205036, 186569,
    104827, 206737, 243817, 224979, 153913, 128372, 182814, 132789, 156142, 175420, 124095, 57527,
    216724, 244422, 175429]
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [30843, 50, 22378, 70573, 29358, 135865, 150448, 31237, 447, 24043, 170017, 68373, 108767,
    17187, 167732, 126807, 7115, 145476, 30918, 7159, 78279, 193220, 78349, 814, 102182, 59873,
    60134, 22585, 487, 117595, 120651, 22463, 107673, 66039, 188751, 32018, 59644, 34577, 18379,
    25445, 198270, 25439, 51097, 18917, 17749, 51238, 43533, 72757, 45064, 173692, 138035, 120964,
    179491, 150549, 106032, 138070, 51807, 96205, 19582, 31333, 24506, 44959, 17599, 164135, 1278,
    25203, 197557, 137953, 135979, 117779, 182363, 66778, 19709, 73535, 121015, 19767, 194255,
    146949, 92897, 217383, 65545, 61243, 169097, 141146, 212808, 41337, 84508, 167320, 45043,
    115173, 60293, 7847, 40636, 45865, 25665, 107221, 96502, 69291, 182305, 129992, 134731,
    102530, 46883, 66904, 32553, 84989, 107784, 119553, 106084, 149451, 175699, 217396, 10448,
    74037, 190272, 60636, 234674, 138236, 11629, 88233, 67067, 86809, 53469, 93118, 237544,
    160072, 214887, 235871, 179292, 55256, 160640, 68215, 12895, 118040, 110093, 171155, 244445,
    74812, 36511, 244448, 152736, 14615, 206641, 131905, 146064, 209729, 155593, 132596, 206666,
    6456, 104868, 139634, 182792, 166441, 70108, 195031, 154076, 244465, 156148, 155623, 198472,
    15555]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [179080, 30879, 44125, 63741, 126797, 70704, 124856, 59224, 91507, 7688, 164079, 44636, 25035,
    59211, 155297, 180707, 193452, 22699, 194037, 72382, 28901, 43434, 207086, 227, 38555, 134172,
    193557, 151001, 108857, 70637, 17328, 25378, 72441, 45251, 113180, 24538, 81494, 51006,
    120341, 164546, 105901, 142119, 151202, 193036, 137413, 200697, 44929, 125107, 7198, 98989,
    77143, 218596, 127773, 2207, 128923, 193481, 134305, 73346, 194598, 115434, 196979, 54029,
    193717, 157474, 136362, 108561, 234488, 159161, 113070, 118346, 109539, 243406, 237204,
    194341, 12971, 204906, 56787, 161711, 94934, 243972]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [179080, 120510, 115029, 155297, 44636, 164079, 159084, 59211, 43434, 25035, 225225, 38555,
    212795, 38562, 40893, 28901, 70637, 44861, 7595, 151001, 137413, 29471, 173944, 7099, 17328,
    50957, 141744, 38721, 1294, 24400, 44925, 7651, 81494, 115466, 183048, 29981, 128923, 164546,
    19730, 189598, 45950, 151202, 115395, 91001, 54029, 3532, 119047, 30203, 193036, 42402, 7198,
    87677, 98989, 25706, 120341, 77143, 170246, 73323, 183752, 108923, 2207, 60934, 195376, 66755,
    134305, 194598, 115434, 200130, 69344, 196979, 193717, 24728, 30144, 53119, 187881, 100306,
    157478, 136362, 102937, 234488, 113070, 127928, 118346, 78375, 119575, 109539, 103003, 199026,
    243406, 194343, 36262, 110067, 227035, 243691, 163959, 244487, 181780, 225500, 132665, 241346,
    161711, 177889, 226976, 216737, 227007, 43806, 197292, 169282]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [44125, 30879, 63741, 179025, 16818, 169386, 70704, 17285, 59224, 72382, 7569, 91507, 120510,
    164079, 89703, 22699, 18026, 159430, 193452, 170143, 7861, 69112, 29471, 70637, 113180,
    134172, 194037, 151001, 207086, 7099, 38559, 200697, 45251, 24538, 40926, 19730, 73346,
    118346, 65942, 7806, 129334, 125107, 897, 98989, 18946, 86408, 213160, 149874, 108923, 183048,
    222660, 125563, 125568, 170323, 45844, 105901, 61011, 168956, 47435, 41429, 82323, 69557,
    69344, 157478, 64554, 71699, 237204, 194341, 36262, 157750, 20813, 156389, 55655, 103697,
    48788, 244507, 161711, 153921, 227007]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [40, 63741, 169386, 17285, 91507, 212795, 193036, 147499, 164079, 43434, 170143, 22699, 69112,
    25116, 44418, 60052, 188781, 40926, 194730, 137413, 70633, 28939, 141744, 173946, 7099, 45251,
    38721, 59829, 187377, 72881, 170246, 120918, 183752, 19730, 115395, 42283, 118350, 44961,
    72441, 7198, 44861, 120341, 222535, 162966, 86408, 149874, 2258, 222660, 125563, 170323, 2279,
    164546, 105893, 61011, 168956, 151202, 179463, 167986, 112499, 69557, 69324, 200130, 26833,
    54029, 193719, 53119, 138595, 23615, 78375, 109539, 108206, 71699, 103003, 199026, 243402,
    237204, 194343, 36262, 20813, 116368, 116410, 227035, 244507, 176463, 163959, 244487, 227007,
    197292]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [79441, 40414, 169386, 59133, 22378, 6835, 135846, 150448, 167732, 155297, 50428, 30918, 193036,
    170017, 44418, 68381, 63972, 173946, 120510, 17328, 30894, 212795, 59521, 164079, 147499,
    70605, 17187, 188781, 44636, 70633, 129285, 198049, 59904, 98124, 34076, 71014, 159084, 17535,
    137413, 40228, 40926, 117595, 59873, 188751, 184572, 7651, 28098, 105829, 25116, 28939, 38721,
    24561, 120341, 8317, 487, 42224, 72757, 164026, 141752, 1225, 81483, 18379, 180105, 173692,
    50957, 24506, 59644, 60052, 978, 115173, 44921, 81494, 222535, 183752, 2782, 60955, 25665,
    2305, 41337, 34122, 44959, 129334, 34577, 17994, 87677, 90707, 45064, 59829, 89877, 189211,
    38752, 184854, 170246, 117779, 86382, 29239, 149874, 108923, 179439, 26457, 45700, 151904,
    115215, 19709, 150549, 164546, 106032, 189598, 96144, 151202, 241229, 194598, 129992, 154729,
    32553, 84989, 107784, 141410, 52748, 42283, 217383, 66254, 53060, 53119, 119047, 167353,
    54164, 23615, 109539, 96205, 19582, 40320, 95898, 70320, 7198, 98989, 129375, 25203, 127153,
    119540, 19666, 101705, 137842, 121829, 121182, 9705, 98203, 120413, 45365, 9176, 2954, 100782,
    66755, 73535, 19730, 134305, 107221, 225631, 176834, 182305, 118503, 84734, 189246, 31322,
    174563, 211268, 112499, 92712, 200130, 106084, 69344, 26833, 54029, 30144, 9548, 10384,
    229032, 157478, 219223, 64554, 190272, 102937, 234488, 243713, 23555, 108061, 69689, 182337,
    61247, 206888, 77412, 9572, 118346, 10706, 73718, 138595, 11749, 86098, 77435, 10810, 119575,
    53469, 108206, 46364, 103003, 212808, 237544, 12400, 199026, 243402, 244519, 78152, 185700,
    23621, 136156, 36262, 209562, 68215, 12895, 180591, 135176, 171155, 202215, 244445, 222754,
    240414, 74812, 194913, 36511, 207129, 152736, 209381, 55609, 227640, 13493, 55670, 138987,
    219623, 75086, 195921, 204419, 204437, 36812, 114788, 190992, 157925, 177550, 226729, 241287,
    244543, 14524, 242686, 227035, 146064, 243691, 197967, 202578, 242647, 94426, 241315, 14948,
    176463, 132596, 206666, 243855, 104797, 235486, 244487, 132692, 24930, 225391, 241346, 161711,
    153956]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [30843, 179080, 68771, 50, 25035, 43434, 135865, 78202, 29358, 40893, 59211, 7159, 194730,
    120651, 78279, 107673, 151001, 198270, 179491, 28901, 447, 72402, 102182, 98140, 77143,
    115466, 203759, 147446, 147861, 61011, 45950, 30203, 164135, 175277, 25445, 1278, 1294, 25706,
    45172, 145476, 197520, 170259, 9663, 120918, 73323, 29981, 128923, 179463, 175605, 9445,
    74247, 118732, 187881, 136362, 230852, 10569, 108159, 88233, 229934, 145865, 131905, 56955,
    15296, 181841]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [40, 44118, 68771, 50, 63933, 188240, 22309, 124851, 43924, 43434, 17118, 78279, 59209, 413,
    225225, 140256, 201262, 22698, 235522, 17140, 8003, 194730, 72402, 86176, 28611, 155725,
    97848, 197577, 129560, 169413, 206435, 118732, 65937, 70751, 1341, 175277, 170097, 60797,
    170259, 121789, 120918, 1502, 201140, 125456, 108887, 129439, 45950, 164705, 102742, 9445,
    47444, 10024, 74247, 147783, 46947, 69324, 187881, 145715, 18859, 244554, 192950]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [70276, 30843, 40, 50, 17118, 44118, 225223, 59211, 63933, 235522, 43434, 145476, 7099, 119198,
    69112, 169413, 25445, 120918, 69324, 11704, 160072, 235774, 86967, 116368, 116410]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [70276, 40, 63933, 44118, 188240, 68, 68771, 22309, 17118, 59211, 225223, 140256, 72624, 81322,
    33603, 145476, 155725, 8003, 44321, 79611, 119198, 129560, 169413, 7159, 200696, 173986, 1341,
    25445, 52431, 197773, 121781, 1500, 192475, 188800, 167994, 102742, 61668, 10024, 147791,
    26724, 69324, 11704, 213064, 235774, 55354, 86967, 116410, 217755, 204509, 123493, 244569,
    206147]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30843, 30879, 169386, 63741, 50, 22378, 70573, 16818, 29358, 179025, 59224, 22647, 17285,
    108767, 68381, 164079, 145476, 34176, 7861, 7569, 50614, 188781, 30918, 22699, 91507, 159430,
    800, 447, 89703, 7159, 59904, 60134, 78547, 65041, 120651, 170129, 7099, 34577, 45131, 25445,
    40926, 117595, 187377, 105829, 38559, 28939, 86073, 41005, 102182, 25203, 134172, 51238,
    42085, 69112, 87736, 86382, 86408, 169413, 25439, 84508, 59644, 7806, 44961, 129334, 193585,
    45251, 978, 164137, 98989, 18917, 60293, 120341, 173692, 197557, 137953, 38752, 117779,
    155466, 117749, 182363, 149874, 2258, 222660, 125568, 170323, 45865, 25665, 179491, 105901,
    61011, 45905, 117634, 102530, 117770, 2382, 65545, 11602, 118350, 51097, 19582, 46385, 167320,
    18231, 44959, 70320, 72445, 1346, 18379, 1278, 120705, 221330, 162966, 81758, 120918, 9672,
    149997, 66778, 125563, 138072, 192372, 189596, 168956, 73346, 176834, 179463, 167986, 114417,
    41429, 71497, 84989, 107784, 129693, 146949, 69557, 42283, 217383, 26833, 175699, 217396,
    64554, 234674, 138236, 118821, 61247, 2586, 23615, 78375, 46333, 86809, 145529, 108206, 71699,
    160072, 237204, 4639, 55256, 36262, 209554, 162401, 12895, 177270, 165408, 171155, 157750,
    171187, 151628, 171217, 83279, 237232, 244448, 152736, 20813, 156389, 55655, 116410, 244587,
    104410, 171812, 5881, 132261, 101416, 244507, 173436, 161711, 153921, 132844, 244465, 227007,
    156148, 191678, 49293, 198472, 15555]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [70276, 40, 223569, 147499, 66035, 70637, 22463, 487, 7115, 194037, 61332, 41219, 18026, 65942,
    18946, 227403, 29936, 151124, 32553, 192459, 4066, 39983, 209987, 180307]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [70276, 40, 24054, 72624, 17118, 147499, 22656, 40228, 63933, 70633, 22463, 487, 66035, 222535,
    69324, 130154, 194343, 209987, 86967, 116368]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [70276, 72624, 17118, 126815, 210788, 78202, 147499, 223569, 22656, 63933, 31357, 70637, 22463,
    41219, 18026, 34567, 59695, 90692, 61332, 1450, 120859, 24538, 1259, 1285, 222535, 184861,
    227403, 29936, 120928, 112499, 82323, 101855, 192630, 39983, 130154, 209987, 237106, 209371,
    235960]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [70276, 40, 24054, 72624, 210788, 223569, 6921, 22656, 147499, 17118, 155725, 68, 70637, 66035,
    63933, 487, 41219, 120859, 59695, 39983, 86967]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [30843, 70276, 40, 169386, 24054, 72624, 179025, 68, 44118, 108767, 17118, 22378, 167732,
    150448, 145476, 147499, 188781, 225223, 155725, 91507, 63933, 40228, 66035, 42085, 68381,
    69112, 117595, 167832, 212456, 7159, 173946, 70633, 120341, 16818, 119198, 120859, 87736,
    86382, 169413, 487, 28939, 200696, 129334, 141752, 978, 38721, 98132, 1259, 25445, 65041,
    120705, 25203, 222535, 52431, 182363, 149874, 180263, 118503, 107784, 141410, 52748, 69324,
    217383, 175699, 9548, 10384, 93302, 53119, 148002, 109539, 134401, 237544, 12400, 77585,
    235774, 12895, 180591, 83159, 177301, 86967, 116368, 138987, 116410, 217755]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [50, 193036, 170017, 81322, 60052, 60293, 24561, 108923, 237204, 152736]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [6835, 193036, 170017, 81322, 22352, 60052, 1341, 24561, 29239, 1500, 108923, 229032, 152736]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [50, 22656, 81322, 22352, 50614, 141242, 24561, 149997, 117770, 145529, 177270, 152736]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [6835, 193036, 81322, 22352, 98171, 64040, 711, 24561, 187907, 79859, 1500, 108923, 117770,
    229032, 163433, 177270]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo2.R02.PosZ
