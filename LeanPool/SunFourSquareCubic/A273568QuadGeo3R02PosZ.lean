/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R02Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R02.PosZ
/-- Packed bitset 0 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask0 : Nat := sunMask% [
  "ffeeeeafaaafafabfaffbaaaffefaaffffffafaaaaeffbaaafaafbffaaaaffabaaefaaafffbfbbffffffff",
  "efeeefabaaefaeabefaaaaef6fe6ef6767ef67f6ffffeeff6766ff77f7ef6766ffffffff6f67efefefefef",
  "eefffffffff777efefeeffe766ef67e6efefeeef6766g108/eff6efaff222eff3fafffeeaeffe22bff3f3a",
  "ff2f2eff322affa23affbaaeff32feff22ffff733eff22afff766aff3e2affe2aaff2a3fff7f7aff222aff",
  "3f2fffeabeff262ffffffaff222eff322affb2fbfffbaaff722eff22fffffffeff222fff666eff3effff6a",
  "2eff676efeefeafaafeafabffffffffefeaffbfbbffffffffeffbffafaaffbfaafeffaffeefaaffffbfffe",
  "faafeffeffeeffffeafeefeafaafeef66f7ef2f63af23f3ffbaabefeaabffffffafaefbfff323af2b23afa",
  "aafbfb333ef322fff3737ff3333ffe667ffffffaf2623ff2223ffffffaf332faf33ffffbaafff72afbf33f",
  "fbf322feff32faf3a2fafbaafafb3afff322fff377fefb62ffff66faf33afff362faf362fefeeffaf3bffa",
  "f23ffffbeffef62ffbf33ffef22ffeffbffbf3fffafeeffbfa3ffefaaffff37ffef22ffffe6ffbf33ffaf2",
  "effbf33fffffeeeaffaaaaffffafffaeaeffeaabffbffaffaaaeffbefaffaafffffffaffbaafffbbfffffb",
  "bfffaaaffffffefffefbffffbaffaaag117/222affbfafffaabeff222bff3f3bff262eff322affa23affaa",
  "aaff323efff3ffff733fffbbbfff666fff3a2aff6f2aff222ef66e6af2263ffffffffbffaeff262ffffffe",
  "f226feff763af3a63ffffffafa362ef227fff3773ef226afff7f7afafe2af2662af2262ff7ff7ff6ef6ff3",
  "bf3fffefeff6af2ff3ff3ff2af6fffbf2ff2af3ffffffffabf2ff6affff3ffbff2af2ffeef6ff6ff6ff2ef",
  "2ff3bf3ef66e6af2f22afa3f2ffffefeff222bf33fbbf3222eff326af2e23bfbbbbbfa323ef222fff3733e",
  "f2a2afffeeeafafa2af262faf2223g110/77ffbfbbbfbf33fbffbbbfff733bbf37fbbfbbbbfff33fbf3b3b",
  "bffbbbbfb33bff733fffffffff333bfff77fbf33bbg12/ef66e6ff2f2faf23f2ffffffff6f32bffbf7af23",
  "22ffffffaf2a23ffffffaff322ef222fff373befaaaaffe666efafa2afaeeaaf2222efffe6af2f22af23f2",
  "fffefaef6222bf33f3ffffffeffbaaaf3b33affaaabfbf33ef222fff3f33ff3333ffe666afa3a2af262aaf",
  "26a2ef67e6af2326afbbfeffffffef672fbfbbffff2326fff326bf3f27efabaeg18/ef2326ffe7efaf23a6",
  "af67afaf6326g111/7f7fff7f7ffbff3fffffffffbbbfff7f7bfb333fff333bfbbb3ffffffbfb333ffb33f",
  "fff777ffb333fff777bfb3b3bfb733bfbb33fff7ffaf2effaf2fffffbeffffeeffbf37ffbf37ffefffffaf",
  "2effaffeffffb7ffef36fffff7ffef26fffff7ffaff7ffaf2effbf26g110/ef66e6af2622ff67f6ffbaaaf",
  "f733fbfbbffafa322effb62bf2a23ffaaaaafa3a2ff222fff3733ef676ffff666af23a2ef66f6ff2222ef7",
  "ee6ff3a62af3bf2ffbaebef7b62ffffffaffaeaefff62af3a67ffffffafbb62ef3e6fff3ff3efba62fffe6",
  "6ffffffaf7e67affb62eff6e6eff66eaff3f2fffafafff2f2fff7f7aff222eff322affa23affbaaaff3a2e",
  "ff22ffff733eff22afff676aff3e2aff632aff232ef6eefbff2a3g12/ef622fff33f3af222beff323af2af",
  "7efaaabafa323ff333fff3733ffffffffe667ff33b3afa633af22f3ef66e6afa226af23f6ffffffef6f2ef",
  "fffffaff226ffff37af2a2fafabbeafaf2fef226fffffffff2226ffe666af27f6af2626ffaaaeg108/"]

/-- Packed bitset 1 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask1 : Nat := sunMask% [
  "ffeeeeafaaafafabfaffbaaaffefaaffffffafaaaaeffbaaafaafbffaaaaffabaaefaaafffbfbbffffffff",
  "efeeefabaaefaeabefaaaaef6fe6ef6767ef67f6ffffeeff6766ff77f7ef6766ffffffff6f67efefefefef",
  "eefffffffff777efefeeffe766ef67e6efefeeef6766g108/eff6efaff222eff3fafffeeaeff622bff3f3a",
  "ff2f2eff322affa23affbaaeff32feff22ffff733eff22afff766aff3e2aff62aaff2a3fff7f7aff222aff",
  "3f2fffeabeff262ffffffaff222eff322affb2fbfffbaaff722eff22fffffffeff222fff666eff3effff6a",
  "2eff676efeefeafaafeafabffffffffefeaffbfbbffffffffeffbffafaaffbfaafeffaffeefaaffffbfffe",
  "faafeffeffeeffffeafeefeafaafeef66f7ef2f63af23f3ffbaabefeaabffffffafaefbfff323af2b23afa",
  "aafbfb333ef322fff3737ff3333ffe667ffffffaf2623ff2223ffffffaf332faf33ffffbaafff722fbf33f",
  "fbf322feff32faf3a2fafbaafafb3afff322fff377fef362ffff66faf33afff362faf362fefeeffaf33ffa",
  "f23ffffbeffef62ffbf33ffef22ffeffbffbf3fffafeeffbfa3ffefaaffff37ffef22ffffe6ffbf33ffaf2",
  "6ffbf33fffffeeeaffaaaaffffafffaeaeffeaabffbffaffaaaeffbefaffaafffffffaffbaafffbbfffffb",
  "bfffaaaffffffefffefbffffbaffaaag117/222aff3fafffaabeff222bff3f3bff262eff322affa23affaa",
  "aaff323efff3ffff733fff3bbfff666fff3a2aff6f2aff222ef66e6af2263ffffffffbffaeff262ffffffe",
  "f226feff763af3a63ffffffafa362ef227fff3773ef226afff7f7af2fe2af2662af2262ff7ff7ff6ef6ff3",
  "bf3fffefeff6af2ff3ff3ff2af6fffbf2ff2af3ffffffffabf2ff6affff3ffbff2af2ffeef6ff6ff6ff2ef",
  "2ff3bf3ef66e6af2f22af23f2ffffefeff222bf33fbbf3222eff326af2e23bfbbbbbfa323ef222fff3733e",
  "f222afffeeeaf2fa2af262faf2223g110/77ffbfbbbfbf33fbffbbbfff733bbf37fbbfbbbbfff33fbf3b3b",
  "bffbbbbfb33bff733fffffffff333bfff77fbf33bbg12/ef66e6ff2f2faf23f2ffffffff6f32bff3f7af23",
  "22ffffffaf2a23ffffffaff322ef222fff373befaaaaffe666ef2fa2afaeeaaf2222efffe6af2f22af23f2",
  "fffefaef6222bf33f3ffffffeffbaaaf3b33affaaabfbf33ef222fff3733ff3333ffe666af23a2af262aaf",
  "26a2ef67e6af2326af33feffffffef672fbfbbffff2326fff326bf3f27efabaeg18/ef2326ffe7efaf23a6",
  "af67afaf6326g111/7f7fff7f7ffbff3fffffffffbbbfff7f7bfb333fff333bfbbb3ffffffbfb333ffb33f",
  "fff777ffb333fff777bfb3b3bfb733bfb333fff7ffaf26ffaf27ffffbeffffeeffbf37ffbf37ffefffffaf",
  "2effaffeffffb7ffef36fffff7ffef26fffff7ffaff7ffaf26ffbf26g110/ef66e6af2622ff67f6ffbaaaf",
  "f733fbfbbffaf2322eff362bf2a23ffaaaaafa3a2ff222fff3733ef676ffff666af23a2ef66f6ff2222ef7",
  "ee6ff3a62af3bf2ffbaebef7b62ffffffaffaeaefff62af3a67ffffffafbb62ef3e6fff3ff3ef3a62fffe6",
  "6ffffffaf7e67affb62eff6e6eff66eaff3f2fffafafff2f2fff7f7aff222eff322affa23affbaaaff3a2e",
  "ff22ffff733eff22afff676aff3e2aff632aff232ef66efbff223g12/ef622fff33f3af222beff323af2af",
  "7efaaabafa323ff333fff3733ffffffffe667ff33b3af2633af22f3ef66e6af2226af23f6ffffffef6f2ef",
  "fffffaff226ffff37af2a2fafabbeafaf2fef226fffffffff2226ffe666af27f6af2626ffaaaeg108/"]

/-- Packed bitset 2 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask2 : Nat := sunMask% [
  "g110/eg35/eg65/eg133/eg16/bffffffefffffeffffbfffffbeffffbg11/beg10/bg35/eeffffbfbfffff",
  "ffffbffffffefffffeg28/aebfffeeg12/bffffffffeeg23/bffffbg23/abffffbffeffabg11/bfeffeg12",
  "/effffaffffffeg18/eg16/eg12/eg10/bfffffag11/bg18/eg46/eg11/eg29/efffffeg11/eg144/eg10/",
  "affffffeg16/beafffbfffffffbffffeag153/eeffffeeg22/eeg35/effffffefffffeg26/bffffffaeeff",
  "ffffffeaffffffefffbeeg11/eefffbg11/bg13/efffeefffag24/efefffafaffbfffffeag10/aefbfffff",
  "fffabfbffeag11/affffeg12/efag35/effbg17/ag11/bfffffaeffffbffffffefefffeg16/ag269/bg17/",
  "bfffffbg29/bg49/eg48/effffeeg351/efffffeg41/eg29/effffeg132/bfbg15/bg37/bg17/bg15/eg17",
  "/afffffffafffffffffbg29/eg13/ag15/eg60/eg29/eg27/eeeg23/effffffbfffaffffffefffeeg17/bf",
  "ffffffbfffffffffefffffbfffffefbffeg32/efffffffffeg10/eeefffefffffefeg17/efffefeffffffe",
  "fffeeg115/"]

/-- Packed bitset 3 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask3 : Nat := sunMask% [
  "g110/eg35/eg395/eg29/bg23/afffffbfffffag17/eg17/ag25/eg29/eg299/eg35/eg17/eg269/eg21/b",
  "feg47/efffag35/bg17/bg11/afffffeg17/eg71/bg11/bfffffag359/bg103/eg845/eg27/efeg99/eg53",
  "/efefffffffffefeg17/efffefeg11/eg115/"]

/-- Packed bitset 4 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask4 : Nat := sunMask% [
  "g146/eg65/eg150/bg90/effffbfbfffffffffbg41/afbfffeeg21/eeg23/bg28/abfffffffeffag17/eg1",
  "2/effffag25/eg16/eg29/eg30/eg46/eg41/efffffeg156/eg10/ag24/eg12/bffffebg159/eg73/eg26/",
  "bffffffeefffffffffeg11/beg47/eefffag24/efefffafaffbffffffag10/aeg16/eeg11/affffeg12/ef",
  "ag35/effbg17/bg17/aeg11/efffffeg304/bg140/eg569/bg53/bg248/efeg23/eg10/ag37/bfffffffff",
  "eg16/eg42/eg10/efffffeg29/efeg10/eeg115/"]

/-- Packed bitset 5 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask5 : Nat := sunMask% [
  "g542/eg29/bg23/afffffbfffffag17/eg17/eg25/eg29/eg623/eg17/efffbfeg11/eg39/ag35/bfffffe",
  "g11/bg11/bfffffeg17/eg71/ag11/bfffffag35/ag323/bg49/eg869/eg57/efeg41/efffeg53/eg53/eg",
  "11/eg23/eg129/"]

/-- Packed bitset 6 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask6 : Nat := sunMask% [
  "g146/eg241/eg17/eg47/effffffbg16/eg36/bffffeg21/eg53/afffffbffeffag17/eg17/eg25/eg77/e",
  "g288/bg11/bfffffbg160/eg59/eg47/eeg16/efffbg44/effffefffag41/eg11/ag17/eg17/eg50/eg20/",
  "ag11/bfffffag14/eg290/bg53/bg49/eg48/eg575/bg53/bg17/bg41/ag53/ag134/efeg23/eg17/eg30/",
  "bg23/bffeg53/eg11/efeg17/efffefeffffffeffffeg115/"]

/-- Packed bitset 7 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask7 : Nat := sunMask% [
  "g112/eg23/efffffffffefefffffffffeg13/eg17/eg136/eefffffbg41/bfffffefffffeffffaffffffbf",
  "fffeeg17/bg22/bffffffabfffbfbfffffffffbaffffffafffbbfffffbefffffeg15/aebfffeeg11/abfff",
  "fffffeeg11/bg11/bg22/eaffffabfffffffeffabffffbg11/eg12/effffbbg22/bfafffffbfffffffffee",
  "g16/afafffffffffbaffffbg25/effffbbg10/bfffffbffffbafffffag11/eg11/ag22/bffffffefffffeg",
  "11/eg121/efffbbbg16/ag10/aag10/bbg11/effffbffffffbbfffbabg22/bbg135/eeg11/effffffefffe",
  "g36/effffffefffefeffffffffefeeffbg18/eeeffffffffaeefffffffffbeg10/effefffag11/bg10/aff",
  "efffeeeffbbg112/effeffbffbg16/baffbfffffbfbfffffffffbfbfffbg11/aeffffbffbfffefffffefff",
  "faffaffffbg251/bg11/bfffffffffbfbg15/bg23/bg11/bfbfffffeeg41/eg10/eeg32/effeg14/effeff",
  "bg29/ag20/eg23/effeg461/bfbg11/bbffffffffbfffffbfbg51/bffbffffffffbfbbfffffeffbffbffff",
  "ffffbg26/affbg17/bg38/bg110/efefffffbbg16/ag10/aag21/efeffffbffffffbbfffffffffeg13/bff",
  "fbg42/efffffffffeeffffeg24/effffeeeg10/eeeg114/"]

/-- Packed bitset 8 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask8 : Nat := sunMask% [
  "g146/eg43/eg137/eg47/bg16/bg12/eg47/abfffbfbfffffffffbg11/bbg28/aebffffeg11/bbffffffff",
  "eeg23/bg23/bffffabfffffffeffabg16/eg12/eg28/bfafffffbg10/eg16/ag11/baffffbg25/eg27/bef",
  "ffffeg11/eg41/efffffeg11/eg144/bg22/bg12/effffbffffffbbffffabg159/eg60/effffffefffffeg",
  "33/eg10/eg12/eg47/eeg117/effeg22/beffbg35/aeffffbffffffefffffeg12/bg251/bg39/bg134/eg1",
  "4/effeg77/eg478/bbg104/bg47/bg149/efeg34/ag29/bfffffffbfffffffffeg76/eg29/eeeg10/eeg11",
  "5/"]

/-- Packed bitset 9 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask9 : Nat := sunMask% [
  "g146/efeg23/eg209/efffffeffffeg11/eg48/abfffbfbfffffffffbeg10/bffffffbefffffeg15/affff",
  "feeg11/bbg21/bg11/bg23/affffebfffffffefffbg16/eg18/bg22/bfefffffbfffffffffeeg16/efafff",
  "ffffffbaffffbg25/effffbbg16/bfffffag17/eg11/ag29/efffffeg179/bg17/bffffffbffffbg161/eg",
  "12/eg47/effffffefffffeg33/eg10/efeg10/eg17/ag11/bg10/efffffffeffffbg138/bag39/eg11/eff",
  "fffefffffffbffffbg251/bg39/bg23/bg13/bg59/eg33/effeg71/eg23/eg551/bg32/bg47/bg38/bg136",
  "/bg10/aeg46/eg17/bg83/efffffeeg11/eeg114/"]

/-- Packed bitset 10 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask10 : Nat := sunMask% [
  "g112/eg33/eg11/eg31/eg215/eg48/bfffffbg10/bg42/bffffeg11/bbffffffffeg53/affffffffeffbg",
  "17/eg17/bg23/bfag15/eg17/ag11/bfffffbg25/eg27/bg272/bfffffbg160/eg59/eg47/eeffffffffeg",
  "11/bg14/eg29/effffefffbg139/beg10/bfffffffffbg17/bfffffbg20/effffbg251/bg21/bg17/bg35/",
  "bg98/eg592/bg54/bg32/bg29/bg17/bg149/efeg23/eg48/bg23/bg94/eg11/eg115/"]

/-- Packed bitset 11 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask11 : Nat := sunMask% [
  "g112/eg33/efeg41/eg137/eg77/eg48/bfffffbg10/eg18/eg22/efffffeg11/bbg71/eg62/bfefffffbf",
  "ffffffffeg17/eg11/bfffffbg25/efffffbg21/bg205/bg71/bg23/bg137/eg11/eg47/eg21/efefffbg2",
  "9/afeg21/eg29/afffffffefffbg113/effeffbffbg16/baffffffffbfbg33/bffbg14/bffaffffbg251/b",
  "g11/bg27/bg23/bg11/bg98/eg14/effeffbg50/eg23/effeg461/bfbg81/bffbffffffffbfbbfffffeffb",
  "ffbffffffffbg47/bg38/bg110/efeffffffbg16/eg11/eg21/efeg12/bg23/bg46/eg47/eg11/eg115/"]

/-- Packed bitset 12 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask12 : Nat := sunMask% [
  "ffefeebfafffaffffeffbg25/bfafafffffeffeffafafffafffffbfbfffffffffefefefffbeffafafefafe",
  "fefffffff7f7g15/6fffffffffefff7g11/7g23/7g145/afffaafffffaffffeaefffbabfffffaffffbffff",
  "afafffeffffffaefffafeg11/efffafffffffafffeabfffaaafffefffffffefffaffffffbffffeffffffbf",
  "fffffefffbfefffafefffeg25/effffbffffeg11/aaefffffffeffeefeffeeg13/efffbg17/bfffffbfaff",
  "fffbffeffag14/effefffeffffeffefffafefffff7fffff2feffffffbffbfabg12/bfeffbffffbfbfaf6fb",
  "fafffffbf3bffbfffffbfffffffbbg12/bf2f2fff2f6fffffffafff6g11/afffffbfbfffffbfff3fefff6f",
  "afff6fffffffafffag11/7fefff2fffff6fffffafffffffafff6fffefffffffffeg11/efefffffffffefeg",
  "15/efeg21/efffffffeg11/6g15/affffabffffafffffbeg11/affffbffffffag16/bg17/bffffffefffff",
  "bffffbag123/ag11/afefffeg11/7fefffafefff6feg21/3fffffbfffff6fffffbg11/6fffffffef2g15/e",
  "fff6effffffefffffefffefefbf6fffffffafef6fffbfffffbf7g13/afffeebfff6faf2f6fff7fffff6g17",
  "/6g11/eg11/ag11/bfffffeg17/eg11/2fffff3fffffffffef6ffeeffffeffffefefffeeg16/7fefefeg11",
  "/7fffefffffff7fffff6effffefefffeeff6f6fefefeg115/bfbfffbffffbg11/bbffffbbffffbffff7fbf",
  "bf7fbffffbbfbffbg17/bffff7fbffffbg12/ef6feeffffffag13/6f3affffffafef7bffffffbfbfffffff",
  "ffafffeaefefffffbf3bffffffffefffeffffabfeffabfafffffffffafff2aaffffafffffbg18/efffefef",
  "ffffeffffebfffbbefffffffffbbg10/6fafffaaffff6eag13/bg19/3g11/3fffff3fffff7fffbg25/bg11",
  "/bfffffbg179/7g17/7fffff7g241/efffeefffffeffffeg13/efffffffffefffffeffffffeefffeeg22/e",
  "feffffefffffeffffeg11/eafffffafffffbfffffag22/eg11/eag17/ag16/efffffefffffffefffeeg11/",
  "efffffaffffffafff3befffffffff6faffffebfffbfefffffffff3beffffag12/bfff3fafff7fefffefbff",
  "ffbg12/efef6ffffffbffef7befffefffafffffbffbffbf7bffbfffffbffbg10/efffffffffaffbaf2ffff",
  "fffffefef7eeffffeg10/eeg10/7fffffffefff6feffffeefef6feg15/6effef6feffffeffef6fffefeg10",
  "9/"]

/-- Packed bitset 13 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask13 : Nat := sunMask% [
  "g144/eg185/eg15/eg13/efffffffffefefffefffffffefffefeg11/efffeg17/efeg143/bg17/bfffffbf",
  "bfffffbfffffbg33/bg27/eg29/efbg45/eg229/afffffbg23/eg11/ag53/ag135/efefffeg13/efffffef",
  "ffefeg33/eg25/efag15/efffefffffffefffffefffefefbfefffffffafffefffbg27/bfffefafag11/eg2",
  "9/eg11/bg11/bfffffeg17/eg11/afffffbg11/efffeg11/eg23/efeg51/efeg117/bfbg21/bg17/bfbfff",
  "ffffffbfbg57/bg35/bfbfffffffffbg93/eg41/eg11/eg799/efffffefffffffffefbfffffbg35/bfffff",
  "efffffffffefbg35/efffefffag47/efffafafffffffffefeg39/eg11/efefffeg19/eg11/eg117/"]

/-- Packed bitset 14 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask14 : Nat := sunMask% [
  "g346/eg23/ag17/bg17/ag35/ag11/effffffbg10/bfffffeg36/bffffeg11/bbffffffffeg23/eg29/aff",
  "fffbffeffag14/effeg11/efffffeg11/afefffffffffbfag23/bfffefffffafffffbfffffbfffffbfffff",
  "ffbg15/efeg234/ag71/bg142/bg11/efffffeg17/bg35/bfffffeg27/ag19/eeg16/efffbg11/efefffbg",
  "26/effffefffag119/effeg10/efffffeeg20/eg17/eg13/eeffffeffffffeffffffffeg247/bg21/bg53/",
  "bg13/eeg34/eg48/eg20/bg19/bg11/bg41/bg17/bg557/eag17/eg53/ag16/eg36/bg10/bg23/bg12/bg3",
  "4/effffffbg14/efeffffffbg10/efffeg26/bg20/effbffeg14/eg17/eg34/eg17/efffffeffffffeffff",
  "eg115/"]

/-- Packed bitset 15 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask15 : Nat := sunMask% [
  "g116/7f7g25/efff7g192/bg11/bg95/bg11/bg53/bg54/bg71/bg27/eg77/6g117/efffffffffeg11/eg1",
  "1/efeg15/eg23/efffffffeg11/6g15/effffebffffaffffffeg11/effffbg23/bg24/efffffbffffbag12",
  "3/eg11/eg23/eg41/eg17/efffffffef6g27/efffffefffeg17/7g25/efffeebfffefaf6g119/6ffeeffff",
  "effffffeffffeg20/eg39/effffeff6fffefeg128/bg12/bg10/bffff7fffffffbffffbbffffbg17/bffff",
  "7fbg21/eeffffffbg15/7affffffefff7bg18/bffffaeg10/bffffffffeffffffffebffffag18/bffffag4",
  "7/bg22/efbfffeeffff6eg34/7g11/7fffff7g503/eeg10/eg23/eg18/eg22/effffffefffffeg125/eg11",
  "/efffffeffffffefff7beg11/afffffbfffffeg16/eg12/bfffffafff7g115/efffffeffffeg11/eg24/eg",
  "11/eg16/eg11/eg120/"]

/-- Packed bitset 16 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask16 : Nat := sunMask% [
  "g108/efffffff7f7g25/efff7g289/efffeg18/bg10/bg37/efffffffffeg11/aaeg35/bg71/bfffffff7f",
  "ffffffeg11/abg12/bg13/efffbfeffffffffbg32/6f2g229/effffebg10/beg11/ag53/efffffbffffbag",
  "135/ag17/7fffffbg41/6fffffbg11/6fffffffff7g91/7fff7f7g117/effeeg11/effffeg20/eg32/efff",
  "fffeffffeff6fffefeg123/bg17/bfffffbg17/bffffbbg27/7ffffffbg24/bg15/3fffffffbfff7g55/bg",
  "23/eg10/bg36/bffffbg11/bg10/efaffffeffff6eag33/3g11/3g53/bfffffbg445/effffeg24/eg22/ee",
  "ffffeg24/effffefffffeg124/eeg11/efffffaffffffafff3feg11/affffebfffffeg10/bg18/bfffffef",
  "ff7fefffeg19/efff6ffffffbffff7fefffefffeg14/bg11/bg20/effbaf6fffffffffeffffeeg16/eg24/",
  "effffeffffffeg28/eg120/"]

/-- Packed bitset 17 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask17 : Nat := sunMask% [
  "ffffffbfbfbfbffffbffbfbfffffbbg16/bfbfbfffffbg11/bfffffbg23/bfbbffbfbfefffeeefffefefff",
  "feffffeefffffeffffffefefefffffffffefffeg27/eeffffeeffffffffefefefefeg115/ag23/bfffffaf",
  "ffffeg11/afffffeg17/eg11/bg11/ag11/afffaaaffffbfffffbefffeaffffffefffafefffafafffffbg2",
  "3/efffefffffeg11/aaeg17/ag11/efffffbg17/bfffffbffffefffffeg12/effffefffffeeg11/affffff",
  "fefffffffeffffffbffbfabg12/bfafffffffffbfefffbfag11/bfffffbg11/efefffffffbfafabffffbff",
  "fffffafffefefffffffbfag13/bfbfafffffefbfbfffffffffefffefffbfffffffffefffefffffefffbfaf",
  "ffffafafbfag115/afffffbg11/eg11/afffffefffffag41/efffffbfffffbg123/bg17/ag11/efffffbg4",
  "1/efffffag11/afffefeeffbffbg16/eeffffffffafefffffefffbg11/efeeffbg23/afeaffffebffafeg1",
  "09/efefeeffffeeeffffeffffffefffeeg18/efeg27/efffeeffffeeefefeeffefefefefeg217/efffeeff",
  "bfafaffffeg10/beffffffafffafffffffbfbg13/eeffbfffffffffefffeeffffeeefbfaebfbffeafbffff",
  "fffffefffeeeffffefffffeg18/efffeg41/eeefffeeffffffefffefefefeeafbfaeaffffeg10/bfbfffff",
  "ffafafffffffbfbfffeffffeg22/eeffefefffffffbfffbfafeg441/bfbfbbg16/bfbfffffbfbfbfffffff",
  "bfbfffffbg33/bfbfbbffffffffbfbfefffeeffbfeaeffffaffbfebefffeaffffffefffefffffffefbg17/",
  "bfffffbfffeffffeffffeg11/efffffeg30/bffffffbfffbfffffffbfffffbg35/bffffbbg11/efefefbff",
  "ffbg12/efffeffffffbffffefefffefag11/efefefffbfffffbffbg20/affbafafffefffefefffeeeffffe",
  "ffffffefffeeffffffefffeg13/effffeg28/eeeffffeffffefffffeg109/"]

/-- Packed bitset 18 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask18 : Nat := sunMask% [
  "g146/eg11/eg284/bg17/bg10/bg47/eg11/abg71/eg62/bfag15/eg17/ag11/bfffffbg23/efeg27/bg47",
  "/bg373/bg17/eg59/eg27/bg19/eeffffffffeg11/bg11/eg32/effffefffag140/eg20/eg32/eg11/efff",
  "fffffeg247/bg21/bg17/bg35/bg91/effffffeg20/bg19/bg11/bg59/bg449/bg29/bg75/bffbffffffff",
  "bfefffffeag20/bg17/bg31/eg36/bg10/bg69/efeffffffbg16/eg33/efeg12/bg20/effbffeg91/effff",
  "ffeffffeg115/"]

/-- Packed bitset 19 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask19 : Nat := sunMask% [
  "g10/bg11/bfffffbbg70/bbffffbfffffeeg17/efffffeffffffffefefffffffffeg31/eeffffeeg245/bg",
  "11/bfffffbg10/eg41/efffffeg11/bbg65/efffffeg17/eg46/eg15/eg17/eg41/efefffffbg443/bg17/",
  "ag11/eg53/bg11/bfffefeeg22/eeffffffffefeg21/effeg26/efeeffffeg117/effeg23/eg53/efffffe",
  "ffeffeffeg253/bg11/bg155/eeffffeeg14/effeg22/bfffffffffefbg18/eg23/effeg13/bg449/bg83/",
  "bg11/bfffffeefffffbg10/efffffeag10/eg47/eg11/eg117/efeffffffbg16/eg11/eg21/efeg12/bg20",
  "/effbg46/eg47/eeg10/eg115/"]

/-- Packed bitset 20 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask20 : Nat := sunMask% [
  "ffffffbfffffbg33/bg53/bg13/eg29/eg13/eg290/bg11/bffffffefffafefffag31/efffffffffeg11/a",
  "aeg35/bg34/eg17/efffffeeg11/ag22/bffffeg13/bg13/efffbfeg29/eg11/efag13/ag29/bfffefffff",
  "eg13/eg17/efffefffffefffffefffffffafffeg115/afffffbg11/eg11/ag53/efffffbfffffbg153/eg4",
  "7/efffffbg11/eg228/efffffeffffffefffeeg20/eg27/efffeeffffeeefffefffefefffefeg217/eg11/",
  "bg15/bfffffffafffeg49/efffefbfffffbg22/efffffeg22/eg41/eeeg45/bg11/bg59/bg558/afffffef",
  "ffffbffffeeg10/eg42/eg16/efffffeg30/bffffffbg17/bg41/bg11/efffffbffffbg12/efffeffffffb",
  "ffffefffffeg13/efeg14/bg20/effbafefffffffffeffffefffffeffffffeffffeg60/eg125/"]

/-- Packed bitset 21 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask21 : Nat := sunMask% [
  "ffffffbfffffbffffbffffbg77/bbg23/efffffefffffeffffffffeg11/eg32/efffffeffffffffeg147/b",
  "fffffbg17/bg35/bg11/bg22/bg11/ag52/efffffeg11/aag18/bg17/bg28/efffffeg17/efffffeg12/bf",
  "ffffffeg19/eg13/bfeg11/efffbfeg29/efefffffffbfefafffffbfffffffbg29/bfffeg47/eg13/bg119",
  "/bfffffbg23/bg59/bfffffbg141/bg11/eg53/ag11/bg12/bg206/eg14/eg11/eg53/efffffeffffffffe",
  "g237/bg15/bfffffffbfffeg41/eg11/efbg28/efffffeg64/eeg35/eg10/bg11/bg18/eg23/effeffffff",
  "fffbfffbfbg443/bg23/bfffffbfffbg49/bg15/bg18/effffefffffeeg10/eg47/eg11/eg121/bg55/eg1",
  "4/bg20/effbbg22/eg10/eg11/eg47/eg11/eg115/"]

/-- Packed bitset 22 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask22 : Nat := sunMask% [
  "fbdd99fb9fb9ffdf99fbffbbfb9d99ffffffff9d99ffddfdfb9df9ffbfbfffdddffbbfbbfbbfbbfffffffb",
  "9d99fb9db9fbbfbbff9d9bfafaaaffbbbbfaeafaffaaaafaaaaafbaeafffafabfffffffaaefaffaaaeffef",
  "eeffffffffaeaafbfaaafbaaaafbaeaafbebaaffbfbbfafefcfbfbfbfefffcfafbfbfbf8f8fbfefffbf8f9",
  "fefcfcfafcf8fffbfefffdfcfbf8f8fefcfafbfafafefcfcfefcfcfafbf8fff9fbfaaaafffbbbffafaafff",
  "fffffaaaaffbfebffbabaffefefffaafffffaabfffefefffaaaffaaeaffffeeffaaaaffbffbffeeg10/bcf",
  "98fbd9f9face88fafaaafaebfaffcc8ffbeaabfffffffaccf8ffeaaeffddccffccccfecccefbf88cffc888",
  "fffffffac988ffd99bfafc8cfffffffafa8cfafaaefef88cfbfc8ffff8adfefcfcfafcfcfffaaefffddcfb",
  "f98efafcaefff88cfaf98cfafcacfff98cfff99ffa888fffddfffafe8ffeafeffa888ffb8c8ffb889fffff",
  "fffa8cffffebaffffffffb888ffa8d8ffbf88ffb99dffbfcbfff89afff999ffabafafbbbfbfafafafebafa",
  "fffffffbfefffbfafbfefefefafefag11/efbbafaffbffafbfafafabafafbbffffabbfbffbffbg109/a888",
  "ffbf9bffaca8ffaaeaffa88fffb8c8ffb8b8ffeccfffbacffffabbfffcdcffba88ffbfc8ffbf88ffac8aff",
  "a8cbffaab8fff9d9ffefeeefffdfdfeeeccfeeeeffeeeeefffccfffeccdfeedfcfeecfcfffeeeffffffffe",
  "cccfeeccefffccdfffffffeececfffffffffddfffff88fb99b9faca88fffffffa8c88ffffffff8fc9fedef",
  "ffa8cf8ffffffffedccfbaaaafa8c8ffbf888fa8888fb8faafaabbaff999bfa8f88fb99b9facb88feeeeef",
  "e888cfb9c8ffb888ffeecfcfa8cfaffffbfffcdccfbaa88fecc8afbf888fac888fa8faafaf988ffbbbg110",
  "/ac898fb99b9faca9cfffffffbf898fbcd9ffb889g15/affeffcddcfba898fa8c9afbf8d8fa8898fa8fbaf",
  "a8998ffddffff9bf9ffdffdffcaf8ffffffff9af8ff8effff8af9ffcffcffcefcffbbffffeffcff8af8ff8",
  "efafffaf9ffcefcff9ff9ff8bf8ff9bfbg110/888ffffffffaca8ffaaaaffe889ffb8c8ffb888ffeccfffa",
  "aeffffeaafffcdcfffeeeffacc8ffbffcffa888fff8caffa89ffff999ffa8988fb99b9feca88ffaaaafa8c",
  "8afb8e9ffffccdfefefeff9df9ffaaaeffcdccfbfd99fa8caafff888ff8888fa8ca8fb99f9ff999fff8a9c",
  "fb9bbdfada9cfffffffaaabffb8f9ffb8e9dfffffffa8efcffeabeffcffcfb8a9efa8e9efbfb9cfa8e9fff",
  "fffffadb9dff9b9ffafbf8fffdfffafbf8fafbfffefdfcfbfffffffbfbfefdfcfafff8fffbfefffdfffbf9",
  "f8fffdfefbf9fcfef9f8fafdfffafbf8fffdg220/ddffffddfffeceeefffffffeccceffcccfffeeefffddf",
  "fffcffeffffffffdddfffcccefecccefffccefececefecceefecdceffdddffa8f88fb9fbffaceccfaaaaff",
  "ffffffbaeaffb8889feccfcfa8cf8ffabffffcfccffccccfecfcefbf888fa89a8fa8caafaa988ff999bfa9",
  "c88fb9db9fedf8cfbbeaaff9c88ff9c8ffbfd89fefefefabefeg13/b9c88g13/a9c89fa9ca8fafda9fffdb",
  "bg109/ec8affbfbb9fadaf8fbeaaafae888fbcc8ffbf889ffccfcg14/cdccfffffffacc8afffcccfac8f8f",
  "fccecfac9caffd99bfa988afb99b9fafa88fabeeafa988fffdfcffbbf89fffffffa9cf8g14/9888faff8af",
  "bf898ffbaaafa9df8fa9988ff999bfbb99ffb99bffaca8ffaaeaffa888ffb8c8fff88ffffddfffa8cffffa",
  "affffcdcffba88ffa8caffbf88ffa88cffa8cbffa89cfff99df"]

/-- Packed bitset 23 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask23 : Nat := sunMask% [
  "fb9d99fb9fb9fbdf99fbffbbfb9d99fffffffb9d99ffddfdfb9df9ffbfbfffdddffbbfbbfbbfbbfffffffb",
  "9d99fb9db9fbbfbbff9d9bfafaaafbbbbbfaeafaffaaaafaaaaafbaeafffafabfffffffaaefaffaaaeffef",
  "eeffffffffaeaafbfaaafbaaaafbaeaafbebaaffbfbbfafefcfbfbfbfefffcfafbfbfbf8f8fbfefffbf8f9",
  "fefcfcfafcf8fffbfefffdfcfbf8f8fafcfafbfafafefcfcfefcfcfafbf8fff9fbfaaaafffbbbffafaafff",
  "fffffaaaaffbfebffbabaffefefffaafffffaabfffefefffaaaffaaeaffffeeffaaaaffbffbffeeg10/bcf",
  "98fbd9f9face88fafaaafaebfaffcc8ffbeaabfffffffaccf8ffeaaeffddccffccccfecccefbf88cffc888",
  "fffffffac988ffd99bfafc8cfffffffafa8cfafaaefaf88cfbfc8ffbf8adfefcfcfafcfcfffaaefffddcfb",
  "f98efafcaefff88cfaf98cfafcacfff98cfff99ffa888fffddfffafe8ffaafeffa888ffb8c8ffb889fffff",
  "fffa8cffffabaffffffffb888ffa8d8ffbf88ffb99dffbfcbfff89afff999ffabafafbbbfbfafafafabafa",
  "fffffffbbefffbfafbfefefefafefag11/efbbafaffbffafbfafafabafafbbffffabbfbffbffbg109/a888",
  "ffbf9bffaca8ffaaeaffa88fffb8c8ffb8b8ffeccfffbacffffabbfffcdcffba88ffbfc8ffbf88ffa88aff",
  "a8cbffaab8fff9d9ffefeeefffdfdfeeeccfeeeeffeeeeefffccfffeccdfeedfcfeecfcfffeeeffffffffe",
  "cccfeeccefffccdfffffffeececfffffffffddfffff88fb99b9faca88fffffffa8c88ffffffff8fc9fedef",
  "ffa8cf8ffffffffedccfbaaaafa8c8ffbf888fa8888fb8faafaabbaff999bfa8f88fb99b9facb88feeeeef",
  "a888cfb9c8ffb888ffeecfcfa8cfaffffbfffcdccfbaa88fa8c8afbf888fac888fa8faafaf988ffbbbg110",
  "/a8898fb99b9faca9cfffffffbf898fb8d9ffb889g15/affeffcddcfba898fa8c9afbf8d8fa8898fa8fbaf",
  "a8998ffddffff9bf9ffdffdffcaf8ffffffff9af8ff8effff8af9ffcffcffcefcffbbffffeffcff8af8ff8",
  "efafffaf9ffcefcff9ff9ff8bf8ff9bfbg110/888ffffffffaca8ffaaaaffa889ffb8c8ffb888ffeccfffa",
  "aeffffaaafffcdcfffeeeffa8c8ffbffcffa888fff8caffa89ffff999ffa8988fb99b9faca88ffaaaafa8c",
  "8afb8e9ffffccdfefefefb9df9ffaaaeffcdccfbfd99fa8caafff888ff8888fa8ca8fb99f9ff999fff8a9c",
  "fb9bbdfada9cfffffffaaabffb8f9ffb8e9dfffffffa8efcffaabeffcffcfb8a9efa8e9efbfb9cfa8e9fff",
  "fffffadb9dff9b9ffafbf8fffdfffafbf8fafbfffefdfcfbfffffbfbfbfefdfcfafff8fffbfefffdfffbf9",
  "f8fffdfefbf9fcfaf9f8fafdfffafbf8fffdg220/ddffffddfffeceeefffffffeccceffcccfffeeefffddf",
  "fffcffeffffffffdddfffcccefecccefffccefececefecceefecdceffdddffa8f88fb9fbffaceccfaaaaff",
  "ffffffbaeaffb8889feccfcfa8cf8ffabffffcfccffccccfecfcefbf888fa89a8fa8caafaa988ff999bfa9",
  "c88fb9db9fadf8cfbbeaaff9c88ff9c8ffbfd89fefefefabefeg13/b9c88g13/a9c89fa9ca8fafda9fffdb",
  "bg109/ac8affbfbb9fadaf8fbeaaafae888fbcc8ffbf889ffccfcg14/cdccfffffffacc8afffcccfac8f8f",
  "fccecfac9caffd99bfa988afb99b9fafa88fabeeafa988fffdfcffbbf89fffffffa9cf8g13/b9888faff8a",
  "fbf898ffbaaafa9df8fa9988ff999bfbb99ffb99bffaca8ffaaeaffa888ffb8c8ffb88ffffddfffa8cffff",
  "aaffffcdcffba88ffa8caffbf88ffa88cffa8cbffa89cfff99df"]

/-- Packed bitset 24 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask24 : Nat := sunMask% [
  "g10/bffffffbg10/bbg10/bg29/bfffffbg249/eeefffbffffffeeg10/aag11/ag21/efefffeeafffffbff",
  "ffeffffefeg41/aafffbfbg10/eg17/aefffffeg15/afefffeeg11/bg10/eg11/ag11/bg11/ag11/efffff",
  "afefffffefffbg29/bfffffbg17/eefffbfeffffeafffafffffeeg11/effffefafffffffffeabfffbg23/e",
  "faffffbbg10/bfbfffafbfffefag15/eg11/eg13/effffffffbffffffefafffefefffffffffbfffffffbg1",
  "12/effffbbfffffefffffbg41/effffbbfffffbffffag18/eg131/eeg10/eg11/eg42/effffeefffffeg14",
  "/effeffbffbffffeefffffeffffeeffffffffafeffffffeg14/effefffbg11/bfaffffffffaffaffffefff",
  "fbg115/effbfbbfffbfefffffffffbbaffffffffbbbg28/effffbffbfffafffffefeffbffaffbbbg238/bg",
  "12/bfffbffffffbbg51/bfffffbbffffffbfffffeeg22/eeg17/effffffffefeg27/efeeffeffeg14/effe",
  "ffbffffffffeg14/ag26/eg23/effeg461/bfbfffffffffbfbfffffffffbg59/bffbg17/effbffbfffffff",
  "fbffffffffag38/bg38/bg110/efefffffbbg15/aag11/ag21/efeg11/bbfffefffffeg10/effffffbg17/",
  "bfbfffffbffffbg40/bg28/bbbffffbbbg108/"]

/-- Packed bitset 25 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask25 : Nat := sunMask% [
  "g28/bbg46/bg262/eg48/effffeg11/eg48/abfffbfbg10/eg17/befffffeg15/afefffeeg11/bg22/ag11",
  "/bg23/efffffag11/bg35/bg17/effffbfeffffebfffffffffeeg16/efag10/affffbg23/efeffffbbg16/",
  "afffffefbg15/eg11/eg22/bffffffefffffeg19/bg130/bg46/bffffffbffffbg174/eg42/effffefffff",
  "feg50/afeg28/bg11/bg10/efffffffeffffbg125/bg12/bbfffffffffbg29/eg11/afffffefffffffbfff",
  "fbg251/bg10/bg52/bfffffbfffffffbg93/eg74/eg23/effeg475/bg69/bffbg32/bg47/bg174/abg11/e",
  "g46/eg17/bg71/bg28/bfbffffbbg109/"]

/-- Packed bitset 26 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask26 : Nat := sunMask% [
  "g29/bg40/bg268/eg24/eg21/efefffefafffffbffffeg49/afffbg12/eg17/aefffffeg15/afeg16/bg34",
  "/bg11/bg17/bfefffffffffbg29/bfffffbg17/eeg10/eg10/eeg16/efafffffffffeabg27/efefffffbg1",
  "0/bfbfffefffffefag15/eg34/bffffffefag15/bfffffffbg118/bfffffeg53/bg10/eg174/eg42/eg32/",
  "bffbg26/bfeffffffeg17/efffbg11/bfag16/effffbg125/bg13/bfffffffffbg59/bbg262/bg52/bffff",
  "fbfffffffbg57/efeg108/eg23/eg548/bg23/bffbg56/bg157/bbg15/ag34/eg18/eg23/bg25/bg75/bbf",
  "fffbbbg108/"]

/-- Packed bitset 27 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask27 : Nat := sunMask% [
  "g10/bg17/bbg40/bg257/eg65/eg17/eg42/bfffffbg10/eg17/befffffeg17/effffeg11/bg66/eg68/bf",
  "ffffffbfffffffffeg17/eg13/bg27/efefffffbg75/bg151/bg59/bg173/eg11/eg42/efffffefffffeg1",
  "4/effeffbffbg16/eeffffffffafeg21/effeg26/affeffffeg120/effffbbg16/bag47/bg11/efffffaff",
  "ffbg251/bg11/bg65/bfffffeeg80/efeeffeffeg14/effeffbg50/eg23/effeg545/bg20/effbffbfffff",
  "fffbg47/bg38/bg110/efffffffbbg16/bg11/bg21/eg13/bbg20/eg37/bg71/bfffffbg109/"]

/-- Packed bitset 28 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask28 : Nat := sunMask% [
  "g10/bffffffbg11/bg40/bg315/efffffeg62/afffffbg28/aefffffeg17/eg16/bg66/eg76/efffffffff",
  "eg17/eg11/eg29/efefffffbg12/bg11/ag50/bffffffffefffffeg17/bg178/bg162/eg22/eg42/efffff",
  "eg35/eg10/efffffffffbfeg24/eg17/effffffffbfffffffeg132/eg11/bffffffffbfbg33/bg14/effbf",
  "ffffffbg263/bg65/bg29/eg63/eg32/eg41/eg23/eg548/bg241/bbg28/bg21/eg35/eg109/bfffffbg10",
  "9/"]

/-- Packed bitset 29 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask29 : Nat := sunMask% [
  "g11/bg17/bg59/bg261/affffffbfffffbg21/efffffafbfffaebffffeg35/bffffffbg10/bg30/bg10/ef",
  "ffffefffffag18/bg22/bg11/bg41/bg29/bfffffbg18/bg10/effffffbfffeeg17/bbfffffffffeabg27/",
  "effffffbbg10/bfbfffffffffefag15/efffffffeg20/beffffbffefffefafffffafffffffffbfffffffbg",
  "124/bffffefffffeffffffbg23/bg10/ebffffebffffeg11/eg139/eg47/eg17/efffffeg35/ag20/bffff",
  "ffffeg17/effbbfffffffefffbfafffffag15/bg125/bbefffffffffafbffffbfffbabg18/efffffffffef",
  "fffbfbffffefffffffaffbffffffbbg21/ebfafffffffffafbffffffffaafffffffeffffffffbbg11/afff",
  "feefafffafbg14/abfffffffbg123/bbg22/bbg16/bbg33/bfffffbfffffffbg28/eg28/eeffffeg29/eg2",
  "4/bg17/eg10/ag18/ag10/ag12/bg17/bg47/bg17/bg23/bfffffffbfffffffffbg366/bg57/bfffffbfbg",
  "232/bbbfffbfbfffffffffaffffffbfffffbfffeg17/eg18/efffffffbfffeffffebfffffbg17/bbbfffff",
  "bfffbg10/bg31/bfffffbbg14/bffffffbbfffffbbg16/bg53/bg37/"]

/-- Packed bitset 30 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask30 : Nat := sunMask% [
  "g29/bg59/bg261/ag12/bg21/efffffefbfffffbg58/bg30/bg22/bg18/bg34/bg41/bg35/bg29/eg10/ee",
  "g18/bfffffffffeag35/bbg10/bfbfffffffffefag15/eg34/bffffffffafffffafffffffffbfffffffbg1",
  "35/eg271/eg41/eg20/bffffffffeg21/bg11/bfag21/bg125/bfeg11/bfffffffffbbg18/eg29/affffff",
  "fffbbg22/bfafffffffffag10/aafffffffeffffffffbbg11/ag11/bfbg14/abfffffffbg147/bg58/bg65",
  "/efffffeg683/bg235/bbg15/ag12/bg21/eg26/bg15/bg19/bfffffbfffbg71/bbfffffbbg108/"]

/-- Packed bitset 31 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask31 : Nat := sunMask% [
  "g11/bg17/bg334/bg29/bfffffbg47/bg41/bg276/bg11/ag23/eg29/efffffafffffag17/bg413/eg35/e",
  "g59/efffffag148/beg22/bg48/ag10/bg24/eg29/eg29/afffffbg23/bg964/bg233/bbg77/bg34/bbg52",
  "/bfffffbbg22/bfffffbbg70/bg37/"]

/-- Packed bitset 32 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask32 : Nat := sunMask% [
  "g29/bg356/efffffefffffeg91/bg41/bg149/bfffeg19/bfffffffffeg37/bg12/bg11/ag50/bffefffff",
  "afffffbg17/bg178/bfffffbg156/eg71/eg35/ag20/bg29/bffffffffefffffag149/eg16/bfffbfbg48/",
  "affbfffffffbg24/ag11/bg53/bg23/bg148/bg65/bg57/efffffeg29/eg53/ag29/ag505/bg57/bg241/b",
  "bg22/bfffffbg21/eg26/bffffffffeg26/bg52/bfffffbbg14/bfffffffbfffffbbg108/"]

/-- Packed bitset 33 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask33 : Nat := sunMask% [
  "g448/bg41/bg276/bg11/ag23/eg29/efffffafffffbg17/bg413/eg35/ag59/efffffafffffag142/beg1",
  "6/bfffffbg35/bg12/ag35/eg11/bg17/eg29/efffffbg23/bg898/bg299/bbfffffbg16/bg54/bg35/bg5",
  "9/bg29/bg16/bg91/"]

/-- Packed bitset 34 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask34 : Nat := sunMask% [
  "fbffbffbbfbffffffbfbfffffbffbbffffffffbg10/bbfffffbfbfffffffffbfbg14/bffbbg10/bbffbfbf",
  "feffeefffffffefffefffffeg10/efffefeffffffffeefffffffeefffffeg17/effffeeffffffffefeeg11",
  "5/ag11/ag11/afffffbfffffbg11/eg35/efffffbfffffeg14/bffffffbfefffbfefffafefffag20/effff",
  "fefaefffffeg17/effffeffffffffeefaaffffbbfaffbffffffffefffefffffffeffaeffffbg14/bffffff",
  "ffaefffffffbffbffbffbffffffefaffaeffffaeffffafffffbffaafaffffffffafffffefffffbffaffbff",
  "affbafbffffffffaefffffeg10/bffbg14/bg12/afafffffbg14/efffffebg16/bfffffefffffag17/bbff",
  "fffbg10/afffffbg12/bg112/ag17/afffffafffffbg11/eg23/bfffffbg11/afffffeg128/aefbbfbffef",
  "ffefffffffaffafffffffffbfeffffffffabg16/bbfbfffbfbffffffefafffefbbfaefebffeffbfbfffbfb",
  "ffbbfbbfbfffbg19/bbfbffffffffbbg16/bbfbg14/bffbbfbbfbbffffbbffbfbg111/effeffbfbbfffffe",
  "g10/baffffbfffbfbg33/bfbbfffffeffffbaffafbaffefbg227/eg23/bfffffefffffag47/afffffag11/",
  "bffeefeefffffffefffefffffefeffeeg10/effeg44/eefeefeeg14/afbefbbfbffbfffefffffffbffbfff",
  "fffffbafbffffffffbafffffefbefffffefbbg14/effffbg11/bfffffbg434/bbfbg26/bffbg14/bbfffff",
  "bg28/bffbffbbfbfffffffffbfbffabfaefbbfbbfefffefbbfffffffaag10/effefffffabg17/bfbg14/af",
  "ffbfffffffeffefffffbbg109/eeffffbffbbfag14/bffbffbffbffbfffeg17/effefffffffbffbbfffffe",
  "fafffaffffffffeffafffffffbbfbffbffbffffffffbbffffbffbffffffffbbfbffffffffbbg37/bffbbff",
  "fffffbfffbfbg14/efffffefffffeffefffffffffeg52/eeffffeg10/"]

/-- Packed bitset 35 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask35 : Nat := sunMask% [
  "ffffffffbfbffffffbg10/bbffffffffbg17/bg11/bfbg33/bfbfffffeg33/efeg17/eg29/efffffffffef",
  "eg246/bfffffbg28/bg29/eg11/bbg116/eg25/bfffffffffeg17/eg13/bg27/efefffffbg21/bg47/bfff",
  "ffbg385/eg11/eg75/bffbg26/bg29/bg23/bffbfffffbffbg119/bfbbg16/bbffffffffbfbg33/bffbg14",
  "/bfbbffffbg227/eg23/bg11/ag47/efffffeg17/eg83/efffffeg15/efffffbfbg17/bfffffffffafbg17",
  "/bg41/bfffffbg525/bfbfffffffffbfbfffffffffbffbffffffffbfffffffebg10/eg27/bg31/effffffb",
  "g110/efffffffbbg16/bg11/bg21/eg13/bbg20/effbg34/bg71/bfffbfbg109/"]

/-- Packed bitset 36 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask36 : Nat := sunMask% [
  "g17/bg11/bg425/afffffbg28/aefffffeg17/eg16/bbg65/eg23/eg26/eg25/efffffffffeg59/efaffff",
  "fbg75/bg374/eg22/eg42/efffffeg35/bg20/bg29/bg20/bffbg128/eg11/eg11/bffffffffbfbg36/bg1",
  "1/affbfffffffbg227/eg35/bg65/bfffffeg23/eg81/effeg11/eg20/afbg17/beg23/eg16/bg531/bg13",
  "/bffffffeg22/eg11/eg59/eg117/efffffffbbg28/bg21/eg13/bbg11/bffffffffeffbg98/bfffffffbf",
  "ffffbg29/efffffffffeg69/"]

/-- Packed bitset 37 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask37 : Nat := sunMask% [
  "g17/bg11/bffffffffbg11/bfffffbg11/bg32/bffbffffeg47/eefffffffeg39/efeg116/eg23/eg23/eg",
  "35/eg11/eg21/bfffffbfefffbfefffbg28/bg29/effffffffeffabffffbbfeg23/effbg56/eg20/bg39/a",
  "g11/eg19/bg27/afafffffbg21/bg22/efffffeg18/bfffffbg10/eg18/bg130/efffffeg17/eg41/effff",
  "feg149/effbg11/effffffffeg20/bg23/bffeg21/bg26/bg11/bg17/bg32/bffbg113/eg349/bg11/eg47",
  "/efffffag14/eg23/effeg14/eg44/effeg44/bfffffffffbfbfffffffffbfffffffbg41/bfffffbg483/b",
  "fffffbg47/bfbg21/bfffffffeg11/efffffffffbg17/bg16/eg11/effeffffffbg109/eg60/eg14/bffff",
  "fffeg12/effbg34/bg11/bfffffffffbg49/bfffffbg109/"]

/-- Packed bitset 38 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask38 : Nat := sunMask% [
  "fbg15/bfffffffbg83/eg32/eg14/eg50/eg116/ag23/ag11/bg11/eg35/efffffbfffffeg27/bfefffbfe",
  "g24/efffffffbg41/abfffffbfag23/effbfffffbg32/bffbffbg11/affbfffffbg11/bg26/bffaffbffaf",
  "ffeg11/eg16/bg17/bg12/afafffffbg44/eg24/bfffffbg10/afffffbg12/bg334/bg17/affbg11/effff",
  "ffffeg35/efffffbffbffeg12/bg14/bg19/bbfbfffffffffbg16/bbfbg17/bbfbffbfffffbbffbfbg461/",
  "bg59/bfffffeg11/bg111/ag25/bfffffffffbfbfffffffffbfffffeg11/bg19/bg11/bg473/bg15/bffff",
  "fbg34/bg12/bfbg29/eg11/eg59/eg116/eeffffbg20/bfffffbffbffbfffeg17/eg10/bfffbfffffffaff",
  "fbffffffffeffbfffffffbbg34/bbg11/bg40/bg35/efffffeg12/eg58/eg10/"]

/-- Packed bitset 39 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask39 : Nat := sunMask% [
  "ffffddfbffffffffdffffffffbffdg12/9g22/dg44/efffaffbfbbfafffaffbffbg10/eg14/abffffffffe",
  "ffffeeg10/aafffffafbffbafbbfefffffaaffffbbg11/bfffffffbfffbfbfffbfffffffbfffbfffffffbg",
  "17/bg33/9fffffbfaag10/ag11/aeg10/bg11/eafffffeg11/efffffeg10/afffffbfffffeeg13/b8fffff",
  "dfeff9afefffafeeffbffffeg15/efffffefaefffffeffefefffefcefffffeffff98fffffffeff88ffffff",
  "faff9ffffffffaff9ffffffffeffcffbff9fffffeffeg14/afffffdffbff8ffaffaffffffffaff9fffffag",
  "11/9ffbffaffffffffbffbffffffffbffeffbffafffeg11/efffffffbffffffffbeg16/bg12/afafffffbf",
  "fbbffbffbffbfefffffefffag17/bfefffffbg18/bfffffbffefffffafafffbfbbffffffffbfffffbg109/",
  "aafaffffffffaffbfffaffffaefffffffaffbafeffeffffffafffffafbffffffffbffaffbffaffbfffffaf",
  "fbffaafbffeafaffffffffefffefffffffeffdefeeffffeefffffffdfffeffffeeffffeeg17/effffeeffe",
  "g13/eeg13/dffffffffbbfb9fefffefffffffaefdbffffffffafc9fffffffag12/efcefffffffaafbffbff",
  "fbfefffafbaffffeaffbfffffbfbbff9fffffffbffbbg16/dffbbfbffffffffbbfffffffbfffffdfffbf9f",
  "ffffdffffffbfbffbbfbbfbfffff99ffffbg110/bfff8fffffffbff9efffffffbfffffbffbffbbf9g23/de",
  "fffffffaff9bfffffefaff98fabfbffeff9g12/9fffffdfffffag11/bg11/9g35/efffffbfffffcg11/8ff",
  "fffbg112/affffffffbff9ffbffffffffdffbffaffbffbg17/afffffcfffffeg17/9fffffeg11/9ffbbfbg",
  "11/bfffbffffbffffffffbg15/bfffffffbg14/bbfbg11/bffbbfffffbfffffffbfffafbg11/bg21/ag11/",
  "afffffeg11/afffffafbg11/bg11/bg401/dfffffdg29/dffaaf8ffffffffbfffffbbg10/bffbg14/aafff",
  "ffefffffefeffffffffeefeffbfffffafffffaafafffbf9fffff9ffffffeg10/dffffffeffffcfffffcfff",
  "ffcg29/eg23/efffffeg116/eeffffbffbffffffaffeffeffefdbfbffbffbff9bffeg17/effeffffffffef",
  "defffffefafff8ffffffffeffaffffbffbbfdbfffffffbff9ffbbfffffffdfffffffffbfbffffffffbbg17",
  "/bf9ffbff9bfbffffffffbbfbbfffffff9bffff9bfbbfbg11/9ffabffffaefcffbffffffag17/bfffffefc",
  "ffbaffffeffeffbfffffaffdffffffffeffcfffffff"]

/-- Packed bitset 40 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask40 : Nat := sunMask% [
  "g326/ag65/eg43/bag11/bfffffag10/eg23/aefffffeffffeffffffefffffeg16/bbg118/ag23/efffffb",
  "fffeg19/bfffffffffeg29/efefffffbg12/bg11/ag17/bg26/bfffffbffefffffafffffbg11/bfffffbg1",
  "42/ag23/bg11/afffffeg156/eg22/eg48/eg20/bffbg11/bg20/bfbg17/bfffffffffbfbg12/bfffffbff",
  "bg13/bg114/ag11/eg16/bfffbfbg35/bbfffffefffffaffbfffffffbg227/eg29/efffffbg17/bg11/eg3",
  "5/bg111/afbg33/bg29/ag31/bg441/bfbg29/bg57/bg20/eg22/eg11/eg29/eg29/eg117/efffffffbfff",
  "fffbg16/bfffffbbffeg17/eg26/bffffffffeffbffffffffbg35/bg31/bfffffbg15/bfffffffbfffffbg",
  "29/efffffffffeg23/eg13/eg31/"]

/-- Packed bitset 41 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask41 : Nat := sunMask% [
  "g25/bg299/ag11/ag11/bg23/eg35/ag38/bffeg38/bg41/bg236/efffffefffeg19/eg33/efffffefeg13",
  "1/bg11/bffbffffffffbffffffffbg23/bffffffffbffbffbffbffbfffffbg14/bffffffffefffefffffff",
  "efffeg25/eg29/efffeg43/efffeg31/eg23/eg39/bfffffffbfffbg19/bg11/bg35/bfffbg127/bfffaff",
  "fffffbffbefffffffbfffffbffbffbffbg32/affbffffffefafffafffffffeffbg12/bg11/eg11/bg47/ef",
  "ffffbfffffeg11/afffffbg121/bffbffbg11/bfffffbffbg17/bg47/bg683/bg65/bfffffbg218/efffff",
  "fffbffffffag13/bffbg50/afffag11/bfffffffbfffbfffffffbg59/bfffbfbg21/bfffffbg16/bffefff",
  "ffbfffffbg41/eg11/bg11/eg10/"]

/-- Packed bitset 42 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask42 : Nat := sunMask% [
  "ffffddfbg17/bffdg296/bbg22/ag11/bg11/effffffeg28/afffffbfffffeeg13/bffffffdfffffbfefff",
  "bfeg30/efag15/eg25/89g115/bffbg23/efffffffffeg28/bg17/bg12/afafffffbg44/eg41/eg257/eef",
  "fffeg17/efffffeg23/eg18/eg13/dg26/effdg11/cffffffffeg47/eg12/bffbg11/bg19/bbg10/bg18/b",
  "g16/bfffbfbbffffffff9g119/dg82/ddg10/dg251/dfffffeg23/ag29/9fffffeg11/9ffbbg17/bffffbg",
  "47/bbg16/bbfffffbg598/bffffffefffffeg10/eeg10/afffffabfffffbf9fffffbg29/cg11/cg53/efff",
  "ffeg122/bffbffffffbg10/dffbffbffbff9fffeg17/eg11/eg10/afff9ffffffffeffbfffffffbbg16/bb",
  "g17/bg10/bg29/bg12/bg17/bfbg14/abffffaffcffbffffffag17/bfffffeg10/efffffbfffffbffdffff",
  "ffffeg10/"]

/-- Packed bitset 43 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask43 : Nat := sunMask% [
  "ffffddg19/bffdg198/bfffffffbfffffbfffbfffffffbg11/bg17/bg33/9fffffbfbbg22/beg10/bg11/e",
  "ag23/eg10/afffffbfffffeeg67/bg41/9g153/eg11/eg17/eg82/eg41/eg168/eg11/eg76/eefffffefff",
  "ffffdffffffffeffffffeg17/effffeeg16/eg14/dfffffffffbfbg14/befdfffffffffafdffffffffeg12",
  "/eg10/eaffffbg12/bffffeaffffffffbffbff9g11/bg19/bbg10/bbg34/bfffbfbbffffffff9g115/bfff",
  "9g19/bfffffbffbg41/dffffffffafff9fbbfbffeffbg227/bg29/bg23/bg29/bg17/bfffbfbg29/bg23/b",
  "g15/bg17/bfffffbfffffffbg590/eag23/eg16/ebfbfffbf9fffffbg29/dfffffdfffffdg284/bg17/bg1",
  "8/bg10/bbg17/bg10/bg12/bg17/bg16/afffffbefdffbffffffbg17/bg11/bffffefffffbfffffaffdfff",
  "fffffeg10/"]

/-- Packed bitset 44 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask44 : Nat := sunMask% [
  "faffffbeefaabfefeabaefaeffffffbbfffbffffffaaffaafeeffaeeeffeaaefffaaefbfbbg16/eaffafbf",
  "efaaaaefea66ff7fa66f72bf6f722e6f72affff23fff73266f7a277f72f7fffb2f6fff266fffffffff77ff",
  "f3feeffeffffff27ff7fbfeffbbffffb626f7fffffff3f6f62226f23aaffaafbffbb266f22f67fe6f7fffa",
  "226fffaefffaffffff33fff3e66f6effffff66ff2f3f6f62aaefea7aefffb2efa2ffefe232ffa232ffaf33",
  "ffb332efa636ffa3f6effa32eff2f2effa3affbf7ffff776efefffffff32ffaf7fefa6baefeafaefffaaef",
  "afbffffbffffffaaffaafbffbfeaefaeaaffaefeeffabbg10/aaefbfffffffeeefeeffffffaaffafbfefaa",
  "aaefeef26f7fe66f6ebf6f6ab26f6fa2ff6abfff7bffffffaa7f6bf6effae26ffaa26ffaffffffb3fffbf6",
  "7f6effffffafff6fff6f6eaaefea766f7ff66f6f7f6f6a366f22ffffff37ff33366ff2367ff6f7effaffff",
  "ff366f7a376f3fffffff777f77ffffff36ff2f3f6f22beefef7f6f7fa26f2a7f6f7a3f6faa22ff2a7fff7f",
  "2a6f2a32ff6af6effaf36ffa2f6ffa2e6f3f33fffb6f6f6effffff62ff2fffffffaaefeaf26f7fe26f227f",
  "6f6226ff2222ff2233ff33226f2f627f22f7fffb236ff2b37f73f37f3f33fff3666f66ffffff22ff6f3f6f",
  "22aaffeaeaefffaafffabfeffaaaeffaaeffbaffffffaaefbaeeffffffeffeaaeffaffeffbfaffbfbbfffb",
  "eeefffffffffeeffffbfefbaffffff66ff7fa6ff2f3fff6f2fff2fabffaffbffbfaaffaf63ff2ff6ffff33",
  "ffff3fff7f22ff3f3bffffefffefffffffaaffaf7fff2faaffef6a6f7ffaefaa3fef62226f2f22ff3233ff",
  "b36fef66abffaaf6fffa226ff222ff7f226fffbbfffb666f66fffffff2ff2f3fff22eeefeaeeefffbaefef",
  "bfffeeffffffaaffaeffffffeaefaeaaffaefeeffebbffffbfffffaaefbfbg17/eaffafbfffafabefeeg10",
  "8/6f6f7fff6fe6ffeffe6f6f666fff667fff776f6fe6ffffffffeffeffffff6f6f77ffffff7fffff6f6f6e",
  "ffffff6fff6f7f6f66efefee6f6f7fafef22ff7f6f2f6f222fff323fff33ff7f737f7f7fffeffaff6fff6f",
  "6f732f6f7f3ffff36f6f66ffffff2fff2f3f6ff2ffffffff7fffbfffbb3f7ffb377f3b37ff3b37ff3b377f",
  "3b377f3bf7fffb3f7ffbbffffb377f3f77fffbf77f7fffffff37ff3f3f7f3fffffff6f6f7faf6f2f3f7f6f",
  "efefebffff3b3fff732f6f63ff7fffffeffbffffffaffffbaf6f3ffffff36f6f67g12/3f6f23afefff62ff",
  "7fffffff7fff6222ff32aaffaabbffbb22ff22faffaaf6fffaf2fff223fff22fff3fbbfffb66ff76ffffff",
  "22ff2f3fffaaaafffa7f7ffffbffbb3f7f73337f333bff3333ff7f337f33f37f33f7fffb337ff3ffffff33",
  "7f3f33fff3g12/33ff3fbfffbbbbfffb73ffffe2fff27ffffa2ffff22afff23bfff323fff2a2fff2f6fffa",
  "f2ffff32fff222ffff73fff37efff6ffffff22ffff7ffff6aafffa72ff7fe6ef663fefe2ffffff22ff2237",
  "ff33ffffff22ff22f6effa22efff33ff7322ef7fffffff76ef66ffffff22ff2f3ffffafaefebg108/636ff",
  "fffffff3f6ff22f6f2222ff22ffffff226f22337f22f6effaf2fff2226f72337f3f77fff3666f66ffffff3",
  "3ff3fffffffeeeffe62ffffaaff32ffff7a3fff7332ff3f33ff33aaffba22ff32f7fffb2afff226ff7222f",
  "f3f77fff7g12/22ffffbfffbaaafffafffffff76f667f6ff6666fe66fff66ffffff666f6f777f77f7ffff6",
  "66ff6777f77f66f7ff7ffff666ff6g12/7f6f66eeefee62ff7fa26faaffffff226f2222ff26bbffbb236f2",
  "2fffffff6effa22fff2226f722fff3fbbfffb6f6ff6g12/3fef22ffffffeaffffb26f663f6f6fa2ef6222f",
  "f62f3ff7bf26f62227f62feeffe226ff2266f72626fff37fff36f6fffffffffaeffff3f6f72aaefea66fff",
  "fa27ff23f7ff2227ff32ffff233fff3f67ff2fafff2f6fffa227ff2ffffff227fff33fffb667ff6ffffff2",
  "6ffff3fffffeefffe626f7ff37f337f6f66626ff362ffa2ffffff6f7f66fffffff7effae26ff3f26f72f26",
  "f3f73fff3666f66g10/2f7f6ff2eaefee"]

/-- Packed bitset 45 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask45 : Nat := sunMask% [
  "faffffbaefaabfefeabaefaeffffffbbfffbffffffaaffaafeeffaeeeffeaaefffaaefbfbbg16/aaffafbf",
  "efaaaaefea66ff7fa66f723f6f72266f722ffff237ff73266f72277f72f7fffb2f6fff266f7fffffff37ff",
  "f3feeffeffffff27ff7fbfeffbbffffb626f7fffffff3f6f62226f23aaffaabbffbb226f22f67f66f7fffa",
  "226fffaafffaffffff33fff3666f66ffffff26ff2f3f6f62aaefea72efffb2efa2ffefe232ffa232ffaf33",
  "ffb332efa632ffa3f6effa32eff2f2eff232ffbf7ffff776efefffffff32ffaf3fefa6baefeafaefffaaef",
  "afbffffbffffffaaffaabbffbfaaefaeaaffaefeeffabbg10/aaefbfffffffeeefeeffffffaaffafbfefaa",
  "aaefeef26f7fe66f6ebf6f6ab26f6fa2ff6abfff7bffffffa27f6bf6effaa26ffaa26ffaffffffb3fffbf6",
  "7f6effffffafff6fff6f6eaaefea766f7ff66f6f3f6f62366f22ffffff37ff33366ff2367ff6f7effaffff",
  "ff366f72376f3fffffff777f77ffffff36ff2f3f6f22beefef7f6f7fa26f2a3f6f7a3f6f2a22ff2a77ff7f",
  "226f2a327f6af6effaf36ffa2f6f7a266f3f33fffb6f6f6effffff22ff2fffffffaaefeaf26f7fa26f223f",
  "6f6222ff2222ff2233ff33226f2f227f22f7fffb236ff2337f73f37f3f33fff3666f66ffffff22ff6f3f6f",
  "22aaffeaeaefffaafffabfeffaaaeffaaaffbaffffffaaefbaeeffffffeffeaaeffaffeffbfaffbfbbfffb",
  "eeefffffffffeeffffbfefbaffffff62ff7fa2ff2f3fff6f2fff2fabffafbbffbfaaffaf23ff2ff6ffff33",
  "ffff3fff7f22ff3f33ffffefffefffffffaaffaf3fff2faaffef626f7ffaefaa3f6f62226f2f22ff3233ff",
  "336f6f66abffaaf6fffa226ff222ff7f226fffbbfffb666f66fffffff2ff2f3fff22aeefeaeaefffbaefef",
  "bfffeeffffffaaffaeffffffaaefaeaaffaefeeffebbffffbfffffaaefbfbg17/aaffafbfffafabefeeg10",
  "8/6f6f7fff6f66ffeffe6f6f666fff667fff776f6f66ffffffffeffeffffff6f6f77ffffff7ffff76f6f66",
  "ffffff6fff6f7f6f66efefee6f6f7faf6f227f7f6f2f6f222fff323fff33ff7f737f7f7fffeffaff6fff2f",
  "6f732f6f7f3ffff36f6f66ffffff2fff2f3f6ff2ffffff777fffbfffbb3f7ffb377f3b37ff3b37ff3b377f",
  "3b377f3bf7fffb377ffbbffffb377f3f37fffb777f7fffffff37ff3f3f7f3fffffff6f6f7faf6f2f3f7f6f",
  "afefebffff333fff732f6f63ff7fffffeffbffffffaffffb2f6f3ffffff36f6f67g12/3f6f23afefff62ff",
  "7fffffff3fff6222ff32aaffaabbffbb22ff22faffaaf6fffaf2fff223ff722fff3fbbfffb66ff76ffffff",
  "22ff2f3fff22aafffa7f7ffffbffbb3f7f73337f3333ff3333ff7f337f33f37f33f7fffb337ff3ffffff33",
  "7f3f33fff3g12/33ff3fbfffbbbbfffb73ffffa2fff23ffff22ffff222fff233fff323fff222fff2f6fffa",
  "f2ffff32fff222ffff33fff376fff6ffffff22ffff7ffff6aafffa72ff7fe6ef663fef62ffffff22ff2233",
  "ff33ffffff22ff22f6effa22efff33ff7322ef7fffffff76ef66ffffff22ff2f3ffff2faefebg108/636f7",
  "fffffff3f6ff22f6f2222ff22ffffff226f22337f22f6effaf2fff2226f72337f3f37fff3666f66ffffff3",
  "3ff3fffffffeeeffe62ffffa2ff32ffff723fff7332ff3f33ff33aaffba22ff32f7fffb22fff222ff7222f",
  "f3f77fff7g12/22ffffbfffbaaafffafffffff76f667f6ff6666f666fff66ffffff666f6f777f77f7ffff6",
  "66ff6777f77f66f7f77ffff666ff6g12/7f6f66eeefee62ff7fa26f22ffffff226f2222ff26bbffbb236f2",
  "2fffffff6effa22fff2226f722fff3fbbfffb6f6ff6g12/3f6f22ffffffeaffffb26f663f6f6f226f6222f",
  "f62f3ff73f26f62227f62f6effe226ff2266f72226f7f37fff36f6fffffffffaeffff3f6f72aaefea66fff",
  "fa27ff23f7ff2227ff32ffff233fff3f27ff2f2fff2f6fffa227ff2ffffff227fff33fff3667ff6ffffff2",
  "6ffff3fffffeefffe626f7ff37f337f6f66626ff362ff22ffffff6f7f66fffffff7effa626ff3f26f72f26",
  "f3f73fff3666f66g10/2f7f6ff2eaefee"]

/-- Packed bitset 46 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask46 : Nat := sunMask% [
  "g12/bfffeefbg22/abffafffefffffeffefbefffabg22/ebffffffeffeefefefe7ff7fffffffffefffffff",
  "fefffffeffff7fe7ff7g32/7fffffffffeffffffe7g141/bfbffbff3ffbfbfffbfbbffffbfffbg12/bffff",
  "ffbg23/b3ffffffffbg19/bffffbg10/aefffffffbffag13/bg11/bbg10/effffeg16/baefffffffeg11/e",
  "ffbfffffffbffffbffffbffffffbg13/effbfbeffaffffffbbfffbfffffeffffffbfffffffeffebbeg17/e",
  "ffaffffaeg12/bfffffbfffffffeg14/bbfff7g27/6f3fffefeg38/bffffbbg11/7ffffafffffbffffff3f",
  "fffeg12/3g10/abffffffeg11/efffffffffebffffbfffffefefffebg10/afefffbbfffffbffffbbffffeg",
  "17/bf6fffbbg16/bfeffafbfffeeg11/abeffbffffffffeg11/effbffffffbbg16/efffffbffffbg126/bf",
  "ffebffffag11/bbffff7fbfffafffffffbffffbffffffbg10/bffff7g11/afbfff3bffffefefeg33/ebffb",
  "fabffbfffefffbg11/bbffffbg17/efffffbfffffafeg125/effefffffeeffffeg20/eg27/effffeffffff",
  "efffffff6ffeefeg123/bf7g15/bfff3fbfffbbf7ff3fffffffbf7ffbbffffbbfff7ffffffbg12/bfffbfb",
  "f7f3fffffffefff7fffffffbf7f7g11/3fffffffefef6bg18/affffbag10/bffff6g13/bffffbbg21/6afb",
  "ffbg14/3ff3bfbg11/7fffefffffaafff7g25/bfffbaag17/bf7f7ffbffffffff3fbfff7ff3ff3fffff3ff",
  "ffffff77g15/b3g16/b3ffbfbfffbfbg114/7ff7g11/eafffffffbffbfffff7fffffffa3ffafffffffa7ff",
  "ffb3fffbafff7g19/b3ffafbffffafbffeg110/7efffffffffbf6g10/7g10/b7efffb7ffffffefffffffff",
  "b7fffff7fffff7fffff7g10/b7g12/efffe7g14/7eg16/7feffffff7ff7g12/ee7fffff7ff7g19/e7fffff",
  "ffffeg115/7ff7g17/aee3fffebfffbba3ff2bg12/affffea7fffaafff7fbbfffbfffffeg12/bg11/eg18/",
  "bffffefff6fffff7ff3ef6fabffefffeffff77fffffffffe3ffffb7g24/6fffbbefeg18/eg11/eg24/efff",
  "feffffffeg16/eg24/efef7fffffffff6ffeg11/eg10/7g13/e76g10/7ff7ffffffbg16/bfff6fffefefff"]

/-- Packed bitset 47 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask47 : Nat := sunMask% [
  "g19/bg23/bffafffeffffffffefbeg28/bffffffeffeffffeff7g27/eg10/7g42/efffffff7g141/bffffb",
  "fffffbg17/bg12/bg65/bg10/bg11/bg59/bg42/bg25/bfffbg64/eg195/eg11/eg41/eg41/6g26/ag23/b",
  "g23/bg35/bg131/bffffag12/bg10/ag12/bg34/ag11/eg51/eg179/effeg11/eg53/eg14/6g160/7ff7g1",
  "2/bg62/7g13/3g11/7bg23/bg35/bg23/afbg20/3bfbg21/ag35/eg34/3g11/3fffff3g44/3ffffffffbg1",
  "16/7g15/eg10/bg14/3ffbg14/bg29/3ffaffffffeffffeg111/eg106/7g41/7g15/ef7g39/eg137/eg11/",
  "bffff3bg41/eg149/eg41/eg23/eg132/"]

/-- Packed bitset 48 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask48 : Nat := sunMask% [
  "g42/bfffbg61/eg22/efffffeg53/eg149/bg12/bfffffbg22/bg30/bg34/bg10/eeg10/ag42/eg16/bag3",
  "6/bffffbg29/effffffbffffbfffffeffffffbg11/bg27/eg27/eg47/efffffefeg43/bg17/ag17/eg23/a",
  "fffffffeg21/efffffbfffffefefffeg11/afefffbg11/bfffffeg17/bfefffbg29/eg11/bg53/efffffbg",
  "136/bffffag12/bg18/bffffbg34/ag11/eg234/effffffeffffeg20/eg27/effffeffffffefffffffefff",
  "efeg147/bfffbfffffbfffffffbffffbbg33/bg13/eg27/bfffffffefefeg36/bg18/bffffbbg22/eg83/e",
  "bg33/bg11/bfffffbg47/bfffffbg439/eg35/eg22/eeg40/eg137/efffffebffffbafffag13/affffeaff",
  "ffeffffffbffffbg18/bg39/efffffffffefefbfffefffeg21/bg25/efffbfeg20/eg11/eg24/effffeg23",
  "/eg132/"]

/-- Packed bitset 49 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask49 : Nat := sunMask% [
  "g19/bg23/bffbg14/bg29/bg53/7ff7g50/7g141/bffffbfffffbg17/bg12/bg65/bg125/bg25/bg191/bf",
  "ffffbg47/bg41/bg72/7g26/bg23/bg59/bg131/bffffbg17/7fffffbg12/bg22/7g11/bg50/bfffffbg42",
  "8/bfffff3g47/bg27/7f7g11/bg11/7bg40/7g62/7ff7g95/bffffffffbffbfffffbg44/bffffffffbg116",
  "/7g41/7g47/7g125/7g23/7g11/7fffff7g17/7fffff7g11/7g11/7g17/7g41/7ff7g14/7g176/bg12/bff",
  "ff3bg322/7g67/"]

/-- Packed bitset 50 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask50 : Nat := sunMask% [
  "g19/bg23/bg17/bg279/bfbfffffbg11/bg21/bg31/bg33/bg83/bg23/bfffffffbfffffffffbg23/bfbg1",
  "5/bg175/bfffffbg47/bg141/bfbg17/bfffbg59/bg131/bffffbg12/bg10/bg12/bg34/bg50/bffbg431/",
  "bbffffbg30/bg16/bg41/bg12/bg202/bg11/bfffffbg53/bg677/bg12/bffffbg360/bg30/"]

/-- Packed bitset 51 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask51 : Nat := sunMask% [
  "ffffffbffffaffeffffaefaefffffffbfffbfffffffeffeffeeffffeeffebaefffbfffbfbbg17/effffbfe",
  "feafeffefeeffffefffffffefffeefffefffffeg24/eg24/efffeg14/eg118/afffffffffefffffbfafffa",
  "baffffbbffffbbg11/effffbafffafffffebg23/bbfffffffffebag10/bg10/bffffffaafffaffffffeaff",
  "afeeg10/bbg10/bbffbfffffffeeffeeg14/efaaaeefeffag10/bffffbffffffaaffefbffffbg18/eafffa",
  "fafffefffffffbfffbfeffeeffffffafffffffffefaaffeffeeg11/effffeefeeg12/beeg11/eg15/bfffb",
  "g25/bfefaafeefefffffffag17/bfffbfffffffaaffaffeffeffeg10/afffffbfffbffbffffefffeffffff",
  "ffaffafffffffaeffeg15/efffeefffffeg10/eeefffeg11/efeg21/eeg18/efffeeg10/afffffbfeffffe",
  "ffffaeg10/aeefffeeffffffefffaeeg22/eg10/eeffffbg130/bfffffbffffbfffffbfffffbbffffeg18/",
  "bg34/afffffabg43/bffbg26/bffbg20/bffbfffffbg115/efeffffffffeffefffffffffefffeeffffffff",
  "efefffffffffeg27/efffeeffffffefffefffefefffefeg115/bfffffbg15/bfffffbfbfffbg13/bfffffb",
  "fffffffffbg23/bfbfffbfffffffefefffffffffbfffffefefffffffbfffffffafefefffffffffeg27/eff",
  "feg13/bfefffafeg21/eafffaaaffeabbfffbaffffffeffeffeg10/bbg10/bbfffbg18/bfffeafag15/bbf",
  "fffbfbffffbfffbbbbfffffbffbg18/bffffffbbg22/bbffbfbfffbbbbg21/bg11/bfffffbg41/bg36/eff",
  "fffffefffffffffeeffeeg12/eeffeffeeffffeeg22/effeeffffffeeffeg229/eeffffeffffeg13/eg10/",
  "eeffffeeg10/eefffeeefffeg35/efeg15/effeffffeefeeffffeefffffffeefeg14/eeg22/efffeg14/ef",
  "effeefefeaffffaffffaffffffeaefaafafffebbffbbabefag13/affffaaaeffeffffffbffffbg18/bfeff",
  "bffffffeaffffbfffffbffffffaffffafffeffffffffaffeffeffeffeefffaaefffffeffffbffffbfffffe",
  "g19/efffaaefefeeffffaffffebfffffeeffffbffffefffffffeg11/effffbbg10/bbg10/eefffefffffff",
  "effffbfffffeeffffeaeffffffffbffeffffaefffeafffbffffffeg18/bfffbfaeg10/bfffbg20/effbeef",
  "fff"]

/-- Packed bitset 52 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask52 : Nat := sunMask% [
  "g72/bg36/effffeg12/efffefffffeg53/eg143/efffffbfefffafeffffbfffffbg17/bffffag30/bg11/b",
  "g22/bg11/affffffefffafeg11/bg23/effffeg16/aaaffffffeg23/effffbg24/efffefefffeg17/effff",
  "ffbg11/bg27/eg13/bg13/eg47/efag13/eg29/beffaffeffeg13/ag17/efffeffffffffeffafffffffaff",
  "feg115/efffffbffffffeffffeeg10/befffffeg46/eeffffbg136/bg17/bg23/bg34/affffffbg233/eg1",
  "2/efffeeg20/eg27/efffeeffffffefffefffefefffefeg121/bg23/bfffbg13/bfffffbg33/bg13/eg11/",
  "bg15/bfffffffafefeg37/efffeg13/bfefffffeg22/efffag19/eg16/bg11/bffffbg18/bfffeag18/bg1",
  "5/bfbfffffffffbg49/bfffbfbfffbfbg437/eeffffeffffeg24/eefffffeg11/efffeeefffeg35/eg125/",
  "eg11/efffffebffffbbg17/affffaaffffeffffffbffffbg18/bg11/eg23/efffeffffffffeffeffeffeff",
  "feg11/efffffffffbg25/efffbfeg32/eg186/"]

/-- Packed bitset 53 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask53 : Nat := sunMask% [
  "ffffffbg59/bfffffbg23/bffffbfffffffeffffeg47/eg24/eg18/eg118/eg17/effffbeffffbfffffbg1",
  "7/bg11/bg23/bg23/bg10/bffffffaeg28/bg23/efffeg17/ebfffffffeg10/bg11/aeffffbg30/eg20/ef",
  "ffffffafffffffffeffffffffeg17/eg16/beg12/eg15/bg29/bfefabg12/ag17/bg11/beffbffeg16/eg3",
  "0/eg130/afffffbffffffeffffeeg10/aeffffeeg35/eg10/eeffffbg130/bfffffbg10/bffffffbffffeg",
  "60/bg246/eg53/eg11/eg235/efffffffffbg15/bfffffffafffeg37/efffeg13/bfeg28/efffbffffffbf",
  "fffbaffffffeg28/bffffbg18/bfffebg30/bfffbg11/bg59/bg440/eg34/eeffffeeg10/eeffffeeg65/e",
  "ffffffffeffffffffeffeg14/eg23/eg20/eg43/bg17/afffffeg11/bffffbg18/bg17/bg12/effffag12/",
  "eg16/aeefffffeg35/eg10/eg77/eg11/eg17/eeffffffffbfffffffeffffeeg10/eg40/bg20/effffffff",
  "f"]

/-- Packed bitset 54 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask54 : Nat := sunMask% [
  "g14/effffaefeg20/effffffefffffeffefaeg10/bg17/effffffeffefffffffeg12/effffefffeg55/eff",
  "feg149/bfbfffffbg11/bg21/bg31/bg33/bg49/bg15/eg14/effag23/bfffffffbffeffffffbg23/efbg1",
  "5/bffffeeg38/efffffeffeg26/eg47/effbg43/afffffeg29/bg17/ag30/effffefffffeg11/eg18/eg22",
  "/eg18/eg23/effffeg17/efffffeg35/eg11/eg141/bffffbfffffbfffffbbg23/bg40/bbg43/bffbg26/b",
  "g32/bg198/eg166/bfffffbg53/bfffffbg27/efffffffbg11/eg41/eg44/efffeg19/eg57/eg34/bg11/b",
  "g53/bfffffbg42/bg41/bg109/effeefffffffeffeg351/effffeeffeg16/eg14/eg27/eg14/eg28/effae",
  "faffffffffbbfbffag18/afafffeg11/bg49/ag17/afffffeg23/bg123/eg25/eg17/efffffeg51/bg30/"]

/-- Packed bitset 55 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask55 : Nat := sunMask% [
  "g19/bg53/bg22/bffffbg20/efffeeg59/eg18/eg134/bfafffbbaffffbbffffbbg16/bffffbffffffbg23",
  "/bbg33/bffffffaeg28/bg23/eeg18/effbg31/bffefbg51/efffffffbg31/effffeg16/beg12/eg15/bg2",
  "9/bfeffbg30/bg11/bafffffefffffeg16/bg24/ag138/effffeffffeg11/beffffeeffffffefffefeg22/",
  "eg10/eeffffbg147/bg11/eg18/bg41/bg43/bffbg26/bg32/bg139/eg53/eg11/eg137/bg15/bfffffbff",
  "fffbg53/bfbfffbg27/efffffffbg11/eg41/eg15/eg141/bfffbg11/bg18/bffffffbg33/bbg560/effff",
  "eefffffffeffffffffeffeg14/eg23/eg18/eg27/efeffffbg10/bbffag13/affffbefefffffffffbffffb",
  "g20/eg21/bffffffaffffag12/ag11/effffaag11/bffffbfffffeg41/bfffffeeffffbg12/eg11/effffb",
  "bg10/bbg10/eeg11/effffbg25/effffaefffeag29/bfffbfeeg10/bfffbg20/effbffffff"]

/-- Packed bitset 56 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask56 : Nat := sunMask% [
  "g19/bffbg20/bg17/bg29/bg249/bfbffbffbffbffffffffbffffffffbg12/bg31/bffbfffffbg24/bg35/",
  "bg37/bfffffffffbg23/bg35/bfffffbfbg191/bfffbfbfffffffffbfffffbg70/bffbffbg11/bg18/bg65",
  "/bfbg17/bfffbg59/bg131/bffffbfffffbg17/bffffffbfffffbg34/bg50/bffbffbg56/bg264/bg83/bf",
  "fffbg71/bg41/bg12/bg11/bg190/bg11/bfffffbg47/bfffffbg356/bg11/bffbbfbffbffffffbfffffbf",
  "bg284/bg17/bg12/bfffffbg175/bg21/bfbfffffffffbfffffbg101/bg54/"]

/-- Packed bitset 57 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask57 : Nat := sunMask% [
  "g19/bg23/bg17/bg29/bg249/bfbffbffbffbffffffffbffffffffbg12/bg31/bffffffffbg108/bg23/bg",
  "41/bfbg191/bfffbfbg15/bg73/bffbg11/bg18/bg65/bg23/bg59/bg136/bfffffbg17/bg12/bg34/bg50",
  "/bfffffbg321/bg160/bg41/bg12/bg952/bg17/bg234/bg156/"]

/-- Packed bitset 58 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask58 : Nat := sunMask% [
  "g19/bg23/bg17/bg279/bfbfffffbg11/bg21/bg31/bg33/bg73/bfffffffffbg23/bg41/bfbg191/bfffb",
  "fbg15/bg173/bg23/bg59/bg131/bffffbfffffbg17/bg12/bg85/bffbg485/bg41/bg12/bg970/bg18/bg",
  "215/bg156/"]

/-- Packed bitset 59 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask59 : Nat := sunMask% [
  "g19/bg23/bg47/bg249/bfbfffffbg11/bg21/bg31/bg107/bfffffffffbg23/bg35/bfffffbg193/bfffb",
  "fbfffffffffbfffffbg76/bg11/bg84/bg23/bg59/bg136/bfffffbg17/bffffffbfffffbg85/bfffffbg3",
  "21/bg202/bg12/bg11/bg631/bfffbfbfffffffffbfffffbg304/bg216/bg11/bfffffbg101/bg54/"]

/-- Packed bitset 60 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask60 : Nat := sunMask% [
  "g19/bffbg20/bg17/bg279/bfbfffffbg11/bg161/bfffffffffbg23/bg35/bfffffffbg197/bg89/bffbg",
  "11/bg84/bg23/bg59/bg131/bg10/bg24/bg91/bffbffbg524/bg12/bg11/bg635/bg11/bg310/bg216/bf",
  "bfffffffffbg107/bg54/"]

/-- Packed bitset 61 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask61 : Nat := sunMask% [
  "g14/efffbaeg10/bg17/eeffbfeefffbaeg10/bg17/effffbfeg21/bfeffbaefffbffffffbg22/bffffffa",
  "feg14/bfeg10/bfffffbffffbg18/bfefebeaeffbbaffaffbffbfbeffafffffeffffffbafefffaeg20/eg1",
  "1/bfbfeffbg24/bafffbbafffffbffffbbg15/bfffffbfafffffbg22/bbg33/bffffffaafffffbfffffeff",
  "ffeeg10/bg11/bbg10/eeg10/baffffffeffbg22/ebfbfffffbffefbg22/bffffffbbg15/bffffefffffff",
  "bfffeg31/bfeffbffffffbfffffbg13/effbg12/bg23/bfffffbfeffbg20/efffffffffag11/bffffffeff",
  "fffeefffffffffbfefffbfffffbbffffeg12/ag30/efefaefffbaaffaffbffbffeffafefffefffffffafef",
  "fbg12/bbg20/efffeg23/effbaeeffbeg11/beffffeg11/efeg20/beg12/effffbffffbg43/eg11/eg41/e",
  "g32/ebg10/bfffffbfffffeg18/bg41/bg43/bffbg26/bg172/eg53/eg149/bg11/bfffbfffffbfffffbg1",
  "3/bg35/bfffbfbg31/efffffffbg11/eg41/eg15/eg25/efffffffeeffeffffffffefffffeffeffeg82/bf",
  "ffbg11/bg12/bbffffbffffffbg10/bg12/bfffbfbffffbg29/bg53/bg46/eg32/efffffeg23/effeg150/",
  "bfffffbg16/bg12/bfffffbg170/effffeefffffffeg11/eg14/eg23/eg18/eg28/eefffaaffffbbffbfbb",
  "ffag13/aeffffaaefffffffffbg25/eg27/eeffffeg12/eg11/effffeefffffeg16/eg41/bfffffeeg10/b",
  "bfffffefffffefffffeffffbffffbffffffbbfffffbffffeeg11/effffbg27/effaffffeaffag11/eg12/b",
  "fffffbfag15/bg16/effffffbffffff"]

/-- Packed bitset 62 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask62 : Nat := sunMask% [
  "g19/bg41/bg281/bfffffbg11/bg53/bg33/bg73/bfffffffffbg23/bfffffffbg27/bfffffffbg15/bg22",
  "9/bg141/bg83/bg131/bg10/bg116/bffbg485/bg41/bg215/bg11/bg53/bg90/bg607/bffbg20/bg290/b",
  "g24/bg23/bg30/"]

/-- Packed bitset 63 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask63 : Nat := sunMask% [
  "g19/bg33/bfffffffbg11/bg51/bg35/bg23/bg23/bg133/bg11/bfffffbg15/bfffffbg65/bg83/bg23/b",
  "g35/bfffffffbg15/bg211/bg17/bg141/bg83/bg142/bg30/bg41/bg43/bffbg26/bg392/bfffffbfffff",
  "bg53/bg41/bg215/bg11/bg12/bfffffbg41/bg370/bg320/bffbg20/bg221/bg59/bffffffffbg30/bfbg",
  "15/bg23/bffffff"]

/-- Packed bitset 64 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask64 : Nat := sunMask% [
  "g19/bg323/bg17/bg87/bg83/bg23/bfbg33/bfffffffbg302/bg84/bg83/bg131/bg10/bg116/bffbg527",
  "/bg659/bg12/bg310/bg391/"]

/-- Packed bitset 65 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask65 : Nat := sunMask% [
  "g53/bg42/bg28/bg35/bffffffbg16/bg12/bfffffbffffbg133/bffffbffffffbfffffbg52/bg34/bffff",
  "ffbg29/bg35/bg10/bg23/bg12/bg22/bffffffbbg15/bg60/bfffffbg53/bg159/bfffffbg13/bg17/bg7",
  "1/bg40/bg18/bffffbg142/bg116/bffbg415/bg111/bg215/bg11/bg12/bbg41/bffffbg690/bbffbg13/",
  "bg17/bg173/bg65/bg30/bffffffffbg32/bg15/bg23/bffffff"]

/-- Packed bitset 66 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask66 : Nat := sunMask% [
  "9a8fd999ffdfdfeffff8fff998afd9d88fddfa8ffffccfdffe8fd9b88fd9ddcfffbfbffb98fff9fffffffe",
  "efffd8ffdffeeffbffffffbeafabafffffbfaffbbbbffbffffffaaafafffffffeeeffffeafbbaebfabeeg1",
  "0/aafffbaaffebaaafbbabffaffeafabffffff8b8f898fffd9dfefffc88ff988ff89898f8d888f8fcccfcf",
  "fd8f99988f8fcccfff999f99cecfddcfffcdaaafbf88ff9ffc8f89ffffffaaafffabfffbffbffbaaaffbaa",
  "afebbbffffbaafeffffffffeaffbaaaffbeeefffbbfffbffeffbafffefffffffbbfffffeafebffffff9fff",
  "999dffd9dfaffbffffff9c8ff99c9ffdffffffdccfcffdaf999c8f89ffffffdddfdd9cafd9dcffc9beffbb",
  "9cff8ffc8f89ffffff8aaf89fdffd99faffbcfaff9a8af898caf9f88af8ffdffdffdafd9fcafa9cceffff9",
  "bf99f8aff9b8ffc9aaafbb89ff8g13/aaffabaffffbbfaffbeeffffabbfabaabfafaaafafefffeffeeg15/",
  "bbbfbbffffffaaffebaabfbbaaffaffeafabffffff9bbf998fffd99faffb8baff9ffffffaaef9d8aaf9ffe",
  "efdffeaf998eff99ceefff9fbf9d8aaff9ffffffaaafbbfaff9fffbf99g12/89ffd9dfafff88fff9988f89",
  "9f9fbdaaafafefefeffc8f9988cf89cccfff9bbf99baafffffffffaaafbb99ff8ffc8f99ffffff8e8fabad",
  "fffb9faffb8c8ffb8c9fab9ccfaf8cffafcccfefff8fbb8c8faffddfff9dffbb8faffbacffefaeafbb8cff",
  "affd9fabfffffffeefeffffffddfeffffceffddcefcddcefcddcefcfdcefcffceffddcefcdddefffdfffdd",
  "feefffdcffcdffffffdcffcffcffcdfffffffaff89f9ffd9ffeffbfffffff8cf99fffffdffefcffccfdffc",
  "ff9dfbefbbffcffff9df99faeffffaffc9fafffbfffffffccf89ffffffff9fb9f9ffd9ffbffbfffffff99f",
  "b9fffffff99f9ffddfdfffbffbf99f99fdfffff9bf99f9dfd9fffffffbbfbbf9ff9ffd9f99fffffffa8f8b",
  "f9ffd9ffaffbfffff9ffcfddfdffddf88fcffccfcfffff9df88f89fccffff99f99f9cfd9f8ffd9fffffff8",
  "ff8ffc8ff9ffffffaeffbbbbfffbbfbffbeeffffabbfabaabfafaabfaffffffffebfbffffffffeg11/efff",
  "faaffebeabfbbabffaffeffag115/9aff8f99ffdf9fffffccffffaaffafc9ff8feaffafefffeffcff9ff8f",
  "f8fecfffffbffbffcffdf88ffcfaaffbfaaffaffdff8fffffffafafaba9ffd99fafff888ff9f99f9beaafa",
  "f888fcfcccfeffc8f9b88ff89eeefff999f9988ffdf88fff9bbafbb8fff8ffc8f8fffffffaa8fcf89ffffd",
  "fefffa88fffaaafef888fcf8cffcfcccfcfffafdffccfdfdddfffffffff988fdf88ffcfaaafff88fffffea",
  "fefffffffdf9f99ffffffdfffff999ff999ff99dddfddf99f9ffffffffd9ff9999fb9dfffff999ff9dddfd",
  "d9fffd9bbbfbbfffffffd9f99g120/c9fff99faffb8f8fff888f89cc8f8d888f8ffffffffc8ff9f88f89dd",
  "cfff999f99888fd9ccffcdbbbffbccffcg13/8b8fffcdffff9fafff8fffffc88fff8a8fffa88fffeccffff",
  "daffff88fffcdcfffbd9fff8c8fff88ffffaaafff88fffffd9fffffffff9b9f9b8dffdf9faffb88fffbfff",
  "fff888f8f888f8fdccfcffc8fbbg12/9d9f9bcccfdf88ffdbafefbb88ff8ffcag15/89ffdf9fafff8f8fff",
  "888f8fafafafaaafafeeefeffd8f9f888fcfeeefff999fdfc88ffff8ffcfaaafff88ff8ffcafafffffffef",
  "efeffdfffddfefffcccffdcccfcdcfcfcdeccfcfccffdffccfddcccfcdcccg15/ccffcdeeefffccffcffee",
  "fefffffffcfcfcd89ffd9dfaffb8bcff9f99f9dffffff898faffffffffd9f9989cff9cdcfff999f998f8fd",
  "98fffc9abbfbbffff8ffd8ff9ffffff8e9f99abffffbfbffb888ff98f8f99888f9d888f9fcfefdffcff998",
  "a8f9bdccffff9fff9988fd989fff9aaafbbbafffffc8fd9ffffff8a8ffd99ffff9fafff888ffd9f8ffdaf8",
  "ffff88fffcccffffc8ffd88cffdccefff999ffdffffff88fffdbbbfff98fffffcg10/8aafa989ffdf9faff",
  "b888fffc88f89ffffff889f8feeefefffffff888f89eeeffff99ff9888fd9f8ffcg14/c8f8bffffff"]

/-- Packed bitset 67 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask67 : Nat := sunMask% [
  "9a8fd999ffdfdfeffff8fff9988fd9988fddf88fffdccfdffc8fd9988fd9ddcfffbbbffb98fff9fffffffe",
  "efff98ffdffeaffbffffffbaafababffffbfaffbbbbffbffffffaaafafffffffeeeffffeafbbaabfabeeg1",
  "0/aafffbaaffebaaafbbabffaffeafabffffff8b8f898fffd9dfefff888ff988ff89898f8d888f8fcccfcf",
  "fd8f99988f8fcccfff999f99cccfddcfffcdaaafbf88ff9ffc8f89ffffffaaafffabfffbffbffbaaaffbaa",
  "afebbbbfffbaafeffffffffeaffbaaaffbeeefffbbfffbffaffbafffebffffffbbfffffeafebffffff9fff",
  "999dffd99faffbffffff9c8ff99c9ffdffffffdccfcffd8f999c8f89ffffffdddfdd9cafd99cffc9beffbb",
  "9cff8ffc8f89ffffff8aaf89f9ffd99faffb8faff988af8988af9f88af8fddffdffdaf99f8afa9cceffff9",
  "bf99f8aff998ffc9aaafbb89ff8g13/aaffababfffbbfaffbeeffffabbfabaabfafaaafafefffeffeeg15/",
  "bbbfbbffffffaaffebaabfbbaaffaffeafabffffff9bbf998bffd99faffb8baff9ffffff8aaf9d8aaf9ffe",
  "efdffeaf998aff99ceefff9fbf998aaff9ffffffaaafbbfaff9fffbf99g12/89ffd99faffb88fff9988f89",
  "9f9fbdaaafafefefeffc8f99888f89cccfff99bf99baaffbffffffaaafbb99ff8ffc8f99ffffff8e8fab8d",
  "fffb9faffb8c8ffb8c9fab9c8faf8cffafcccfefff8fbb8c8faffddfff9dffbb8faffb8cffefaeafbb8cff",
  "affd9fabfffffffeefefddfffddfefffdceffddcefcddcefcddcefcfdcefcffceffddcefcdddefffddffdd",
  "feefffdcffcdffffffdcffcffcffcdfffffffaff89f9ffd9ffeffbfffffff8cf99fffffdffcfcffccfdffc",
  "ff99fbefbbffcffff9df99faeffbf8ffc9fafffbfffffffccf89ffffffff9fb9f9ffd9ffbffbfffffff99f",
  "b9fffffff99f9ffddfdfffbffbf99f99fddffff9bf99f99fd9fffffbfbbfbbf9ff9ffd9f99fffffffa8f8b",
  "f9ffd9ffaffbfffff9ffcfddf9ff9df88f8ffccfcffdff99f88f89fccffff99f99f98fd9f8ffd9fffffff8",
  "ff8ffc8ff9ffffffaabfbbbbfffbbfbffbeeffffabbfabaabfafaabfaffffffffebfbffffffffeg11/efff",
  "faaffebaabfbbabffaffeffag115/9aff8f99ffdf9fffffccffffaaffaf89ff8faaffafefffeffcff9ff8f",
  "f8fccfffffbffbffcffdf88ffcfaaffbfaaffaffdff8fffffffafafab89ffd99fafff888ff9f99f9baaafa",
  "f888f8fcccfeffc8f9b88ff89eeefff999f9988ffdf88fff9bbafbb8fff8ffc8f8fffffff8a8fcf89ffffd",
  "fefff888fffaaafef888fcf88ffcfcccfcfff8fdffccfdfdddfffffffff988fdf88ffcfaaafff88fffffea",
  "fefffffff9f9f99ffffffdfffff999ff999ff99dddfddf99f9ffffffffd9ff9999fb9ddffff999ff9dddfd",
  "d9fffd9bbbfbbfffffffd9f99g120/89fff99faffb8f8fff888f89888f8d888f8ffffffffc8ff9f88f89dd",
  "cfff999f99888fd9ccffcdbbbfbbccffcg13/8b8fffcdffff9fafff8fffff888fff888fff888fffcccffff",
  "d8ffff88fffcdcfff999fff888fff88ffffaaafff88fffffd9fffffffff9b9f9b89ffdf9faffb88fffbfff",
  "fff888f8f888f8fdccfcffc8fbbg12/999f9bcccfdf88ffdbafafbb88ff8ffcag15/89ffdf9fafff8f8fff",
  "888f8fafafafaaafafeeefeffd8f9f888f8feeefff999f9f888ffff8ffcfaaafff88ff8ffcafafffffffef",
  "efeffdfffddfefffcccffdcccfcdcfcfcdcccfcfccffdffccfddcccfcdcccg15/ccffcdeeefffccffcffee",
  "fefffffffcfcfcd89ffd99faffb898ff9f99f99ffffff898faffffffffd9f99898ff9cdcfff999f998f8fd",
  "98fffc9abbfbbffff8ffd8ff9ffffff8a9f99abfffb9fbffb888ff98f8f99888f9d888f9fcfcfdffcff998",
  "88f9bdccffff9fff9988fd989fff9aaafbbbafffffc8f99ffffff8a8ffd99ffff9fafff888ffd9f8ffd8f8",
  "ffff88fffcccffffc8ffd888ffdcccfff999ffdffffff88fffdbbbfff98fffffcg10/8a8fa989ffdf9faff",
  "b888fff888f89ffffff889f8feeefefffffff888f89eeeffff99ff9888fd9f8ffcg14/c8f8bffffff"]

/-- Packed bitset 68 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask68 : Nat := sunMask% [
  "fbffffbbg11/bg18/bg14/bbbbfffffffffbfbg32/bfffffffeafffffffffbffffbbfbffbffffffbfffbff",
  "fffffefeffffffffbafbfabeeg10/aefffbfeffefbfffbfbffffffeafbbg25/bfffbbbfffbfbffffbg16/b",
  "bbg10/bbg16/bbg15/bfffffffag15/bbafffbbafffbbbffffbag11/efffbbg11/bg23/bbfffffeg16/bff",
  "ffbfffffbffffffbefffbg23/bbfbfbbg19/effefbfffbbfffffffeafabfffffffag10/bg11/aaffafbfff",
  "bffeffeg19/effffffbffbffafffffeffefbaffbfafffag14/eg16/eeffffabffafbbffffaaag11/eg15/b",
  "bbfbfffffffeeffefbaffbbffffffffafabg12/ag11/abag15/aaffbffeeffffeefffffffffefefffbfbfb",
  "fafbfffffffffaaffbffaffffffffbg117/bfffafffffbfffffaeafffeeg10/aeffffeeffffffefffafag1",
  "7/bffffeffffaeffffeeffffffbg10/eg17/efffffeffeg11/efffffeffeg23/effffffffeg11/effeffeg",
  "14/bfffbfffffbfffffffaffbbg10/effffffffefffffbfffbfffffffbffbg14/afffbfffffffefffbffff",
  "ffffbffffbfffbfffffbg10/bbfffffffbbfbg12/bg13/bbfbg17/bbfbffbfffffbbg138/efffeg49/efff",
  "efffffffefffefffffeg225/eg17/efffffffbg11/efffefefffefffffffeg35/afffefaffffffffbbfffb",
  "bg10/bbbfffbbffffbbffffbg35/bbbfffffffffbg13/bg11/bg15/bffffbbfffbbffffffffbfbg12/bbfb",
  "fbbffffffbfbg15/bfffbbg10/bbg260/efffffefffffeg11/eg46/bg10/bffffbbffffbffffffbbffbfbb",
  "bfbg12/bg12/bfbfbg19/bbffbg25/bg12/affffbfffbfaaafbfeeefffffffffabafffeeefffffffffeeg1",
  "0/ag12/eafbfffffffffeg17/efffefffeffffffffeefefeefffffeefffeg23/eeffffeeffffeeffeffeef",
  "efffffffffefffabfffbffffffefeffffbg10/abeg14/baffffbefefffffffffaffffbffffffbbg12/effb",
  "fffffffeffffabffffbffffbaafffbafffbfbfffbffaffbffffffffeffffaffffffefffffbfffffffffbef",
  "ffffaaffbbg11/bfffffffabfffbbffffbfffffeeffffbg12/ebg10/effffbbg10/bbbfffffffffeeffffb",
  "bffffbffffffeg11/aafffabg11/aafffeaffabffffffafbfffeeefefffffffabafabfeefffffffffaabff",
  "bg19/eeffbffffff"]

/-- Packed bitset 69 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask69 : Nat := sunMask% [
  "fbffffbg12/bg46/bg34/bfffffffeg59/eg17/eg17/eeg118/ag22/baffffbbffffbbg11/effffbg11/bg",
  "23/bbfffffeg16/bg10/bffffffbeg28/bg24/eg17/eefabfffffffag22/beffefbffffffeg35/bg16/bg1",
  "8/eg17/eg16/bag12/eg16/bffbg27/efbg13/bg29/bafffffefffffeg20/bfbg18/affffffffbg121/bg1",
  "2/efffffeg10/befffffeg10/bg24/eg11/eg135/bg13/affbg11/effffffffeg17/bffbg26/efffbg43/b",
  "g29/bg23/bg450/eg25/bg11/efffefffffeg47/eg15/bg11/bbffffbbffffbbg40/bbg52/bfffffbfffbg",
  "11/bg13/bg11/bg33/bg464/affffbg12/eefffffffffbfeffffeeg34/eefbg35/effffffffeffeg59/eff",
  "fffffffefffbffffbg13/bg10/bbg16/bfffffffeg38/bfffffffeg16/bafffbbg12/ag16/bg22/bg23/bg",
  "12/bg59/bg23/bg36/afffffeg35/eeg10/bg23/eg10/"]

/-- Packed bitset 70 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask70 : Nat := sunMask% [
  "fbffffbg31/bg15/bfbg11/bg100/eg155/bg22/beffffbfffffbbg11/effffbg35/bbfffffeg27/bfffff",
  "ffeg32/bg41/abfffffffbg22/beffafbfffbg32/bffbffag11/affbfbfffag32/efffffbffaffbffffffa",
  "g11/eg16/bbg16/ag12/afag13/bg11/bfbg15/bffffffeg24/bfffbfbg10/efffffeg126/bg16/eaffffe",
  "g10/bffffffeffffffefffbfag28/efffffeg35/efffffeffeg20/eg23/eg20/eg20/bg17/affbbg10/eff",
  "ffffffeg17/bffbg18/bfffffffefffbffffffffbg14/bg19/bbfbg26/bbfbg17/bbfbffbfffffbbg458/e",
  "g23/efffffeg43/afffeg10/bbfffbbg10/bfbfffbbffffbg41/bbbg23/bg579/bg23/bfaffffeeg10/eg2",
  "3/eafbg35/eg11/effefffffeg35/efffffeffeffeffeg122/bfffffffffbffffffbfffbfbfffbffbffbg2",
  "0/eg15/bfffffffefffbg11/bg44/bg71/bg16/aaffffeg12/bffffeeg11/bffffeeg10/abg22/eg10/"]

/-- Packed bitset 71 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask71 : Nat := sunMask% [
  "g53/bbbg10/bg34/bg60/efffffeg36/eeg134/bfbfffbbeffffbbfffffbg15/bbg11/bg23/bbfffffeg27",
  "/bffffffbeg27/bbg24/eg17/eeffbg18/bg11/aeffffbffffffeg41/eg10/ag36/eg16/bag12/eg15/bbg",
  "30/effbg42/efffbffeg26/bg20/eg143/eefffeeg10/aeffffeeffffffefffafeg22/eg10/eeg44/eg11/",
  "efffffeffeg44/effeffeg35/bg11/eg18/bg10/bg30/bg43/bg29/bg23/bg148/efffeg49/eg21/eg243/",
  "efffffffbg11/eg57/eg135/bfffffbfffbg11/bg12/bbffffbffffffbg34/bg566/efffffffeffffffffe",
  "ffeg38/eg18/efeg25/efeg15/abg15/baffffbefefffffffffbffffbg20/effbg18/bfffffaaffffag12/",
  "ag11/effffaffffffefffffbg10/eg41/bfffffeeffffbg12/eg11/effffbbg10/bbg10/eeg10/bffffffe",
  "g29/aefffeeffafffffffeg18/bfffbfeeg10/bfffbg23/bffffff"]

/-- Packed bitset 72 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask72 : Nat := sunMask% [
  "ffffffbg46/bbfbfffffffffbfbg56/bffbffbffffffbg22/bafffbbeg11/affffbg12/bfffffffbffbg29",
  "/bbg11/bg16/bbg11/bg34/bg30/bfffffbg22/bbg11/bg23/bg34/bg35/bffbffbg38/effbg30/afffffb",
  "g29/eg29/ag67/eg17/bfffffffffeg19/affbg26/bg15/efffbfffefffffeg11/efffffbfbfeg163/efff",
  "eg11/eg13/efffeg35/eg45/eg17/eg47/efffffeg35/bg11/eg18/bg10/bg105/bg171/efffeg49/eg21/",
  "eg243/eg19/efffefefffefffffffeg39/efeg133/bfffffffffbg24/bbfbffbffffffffbg32/bg266/eg1",
  "7/eg111/bfbfbg19/bfffbg43/bg23/bfbg41/bg37/eg11/eg53/efffffeg13/bg29/bg17/bfffffffeg69",
  "/afffffbg23/ag23/eg97/bg59/afffefffafffffffafffffffefefffffffbfbfafffefffffffffafbg33/"]

/-- Packed bitset 73 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask73 : Nat := sunMask% [
  "ffffffdbffdg13/dbffdfffffffffbfffffffdffffffbffbfffdfffffffbg21/dbg33/bffbffbffffffeaf",
  "fag14/ebfbfeg17/effffbeafffffbffbbebffffffbffbg17/bfffffffafffbfbfffbebffffebfffffefff",
  "ffffffbffffffeefffffbffffeeffffefffffeeg11/efff9g23/bffffffeaeffbfffffffbg11/eaffbefbf",
  "ffeeg12/effbg13/bfffffeeg26/bfffffffefffffeg18/affbffbfag15/effffeffdfffffbbg10/c9g24/",
  "dfffffefffffeeg28/cffffffbfffffafffffeffffeaffffcg36/effffefffafffffffffbfaffffffffeeg",
  "16/bbfffffffffeefffffbg12/afeg18/bffffffffeffbfffffffeffffeffffffeefffffeffbffffffeeef",
  "ffffbfffefaffbffffffeefffbfeffffffbffbg134/efffeefffffeffefcfffeffeffefffefffefffeg20/",
  "eg10/ceffffffffeg26/eeffdfeefefdfffcffffffffeffcffefffdffffffffeg10/eeffffeffdffffffff",
  "effeffeffcdg13/bffdg14/bef9bg10/cffffffffeffddffffffffefffffff9ffaeffffafffffeg11/eeg2",
  "6/bg19/bbg11/bffbffbg10/bbg16/bfffbfbffffffbff9g121/bfffbfffffbfeffffebffefeaffeg26/eg",
  "16/eefffffafffbfbfffffeg245/eefffffffdffeffafffffffffefeffeefbfffffafffefffffffdffffff",
  "ffeffffffffbfffffaffeefcg13/dbg12/bffffbffffdfffdg11/dfffbfdg19/dbffffdfffdfffffffdbff",
  "ffffbg231/dffffbfffffbffffffdefffbdeffffdg12/efff9ffffffdfffffdfffffdeffffdg10/bdeg130",
  "/dfffdfffffffdag10/caffafefffefffffdfffafbg19/ceeffffaffdfefffbfceffaffeag27/dfbfffcfe",
  "fcfeg19/af9fefffeg15/affffaffdffag11/eafeg25/dffffdcfffcfffffcfffffcffeffdffeffddeffff",
  "fceg23/effffceffeffeffeg14/bffdbffffffdbfff9ffffdfffffffffbg11/bff9ffffffffeg15/dfffdf",
  "fbfffbffffeffffff9g13/bfffffffffbdffffdcfff9beaffbffbff9fffffdfffffffefffffdeg16/cbfff",
  "feeffbbg11/9g25/bbg17/bg11/bg17/bg10/bg34/dfffdffffffffabfffcaef8fffffffcbbffffeefefff",
  "ffffffbfafeeefffffbfffdaaffffaffdg14/eg10/"]

/-- Packed bitset 74 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask74 : Nat := sunMask% [
  "fffffffbg30/bg17/bg11/bg70/effeg84/bfffffffafffbfbfffbfbfffffbfffffeg17/efffffbfffffeg",
  "11/eg11/efffbg31/eg11/bg53/bfffffeg27/bg40/bg29/bbg11/bg37/eg35/bfffffag11/ag50/afffff",
  "ffffbfbfffffffffeg17/bg29/afeg50/eeg16/eefffffbfffffbg10/efffffeg144/effffeg17/effffff",
  "eg40/eg35/eeffffeffefffffeg38/eg20/eg20/bg17/bffbbg10/eg21/eg22/eg11/eeg26/bg19/bbg11/",
  "bg16/bbg16/bfffbfbfffffffffbg457/eeg23/efffffefffffffag29/bfffffag20/bg12/bffffbg47/bg",
  "24/bg599/bg34/eg12/bg37/efffffefffffeg53/efffffeg132/bg10/bbfeffbfffffbg20/eg23/efffbg",
  "11/bg25/bbg17/bg11/bg17/bg58/abffffaffafffffffffbffffeeg11/bffffeeg10/abg22/eg10/"]

/-- Packed bitset 75 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask75 : Nat := sunMask% [
  "ffffffdg21/dfffffffffbg29/bg21/dg34/bffbfffffffffefffag19/eg17/effffbg10/bfefffffffbff",
  "bg17/bg11/bg29/bg47/9g32/eg23/ag23/eg23/eg67/bg185/eg11/efffffffffeg49/eg51/eg27/efeg1",
  "61/eg13/efffffefffffffffefffffffeg69/efffffffffdfffdg99/efdg11/cg12/dg20/eg23/eg47/bg1",
  "1/bffbg14/bg32/9g131/bg326/eg13/afffffffffefffffefffffffag29/bfffffag19/dg13/bffffffff",
  "fdg41/dg25/bg236/bg210/dg23/cfffefffffefffffffffbg21/eg15/bfcfffafffbg35/efcfeg19/afff",
  "eg19/ag23/bg37/cfffffcfffffcg49/cfffffffffeg243/bg29/bg17/bg65/efcg15/eg11/bg11/bg39/"]

/-- Packed bitset 76 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask76 : Nat := sunMask% [
  "g138/eg23/eg17/eg167/efeg23/efffeg43/eg141/efffffeg59/eg67/eg47/eg29/eg15/efffffffefff",
  "ffeg11/efffffffffeg163/efffeg11/eg13/efffeg35/eg43/efefffffeg27/eg31/eg39/eg13/eg307/e",
  "fffeg315/eg13/efffffffffefffffefffffffeg35/eg797/efffffefffffeg59/eg69/eg289/eg15/eg13",
  "/eg49/"]

/-- Packed bitset 77 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask77 : Nat := sunMask% [
  "g24/dfffdg61/dg47/efffeg19/eg17/eg17/eg53/eg64/dg32/eg23/eg47/eg141/efffffeg59/eg67/eg",
  "101/eg27/eg163/eg13/efffffefffffffffefffffffeg77/efffffcg59/eg39/efdg11/eg11/ddg16/dg2",
  "77/efffffeg313/efffffffdfffffeg15/efffffffeg11/dg23/eg19/dg23/dfffdg37/dg257/dg17/dfff",
  "ffdfffffdg29/dfffffdfffffdg11/dg131/dg23/dg59/dg41/dfffdg103/efffefffffefffffeg49/efff",
  "ffffffeg35/dg321/efcg15/eg13/eg49/"]

/-- Packed bitset 78 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask78 : Nat := sunMask% [
  "g14/eg28/efffffeeffbbaefffffefffbffffffafffbg13/efffffeeg21/bfeffbbffffbg18/eg10/baeff",
  "fbeg11/aefffbg12/bffffffefffbg25/aeffbbfffaffbffbfaaffafefffefffffbbbaefffeeg32/bfffff",
  "fbg25/bfffbbefffffbfffffbg12/effbbaeffbffeffffbg22/bffffffeeg23/effbfffffffeg17/eg11/e",
  "effbg19/eg11/efffffeeffbg18/bffffbfffffffeffffbffffffag15/bffffffeefffffbfffffefffbfeg",
  "10/ag36/effffbfffffbbffffaaffffefffffffeg15/bbg10/eeg10/aeffffffeffbg20/eg21/efffbffef",
  "fffffefbfefffffffefffffffbfeeg17/effbg27/effffafffbbeffafffffbfaeffafefffeffeefbbabeff",
  "bg10/bfbag20/effeeffbg20/efffffefffeeg10/aeffffeg11/aeeg15/afffffeg11/eeg35/effffffffe",
  "ffffffffeffefffffeffeg41/effeffeg38/bg11/eg18/bg10/bg30/bg43/bg29/bg172/efffeg49/eg149",
  "/bg11/bg65/bg37/efffffffbg11/efffffefffefbg45/eg135/bfffffffffbg11/bg12/bbffffbffffffb",
  "g34/bg128/efffffefffffffeg21/efffffeg107/efffffeg57/bfffffbg33/bg13/bfffbg49/bg11/bfff",
  "ffbfffbfbbffbg11/bg69/effffeefffffffeffffffffeffeg21/eg16/eg11/effeffeeg23/efffffeffff",
  "fffbfffffffabffag11/bfafffffffefffffffffag21/bfffeg21/bfffffbbffffbg12/bg16/bbg11/bfff",
  "fbg47/bffffffeefffbfffffbg11/eefffffeffffbbffffefffffbbg10/eeg10/bffffffeg28/baffffeef",
  "fafffffffaaffffeeffefffffffbffffbfeg10/aafffbg23/bffffff"]

/-- Packed bitset 79 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask79 : Nat := sunMask% [
  "g14/eg35/eg11/eg35/eg23/eg39/efffffeg11/eg193/eg47/eg177/eg29/eg67/eg47/eg23/eg35/eg11",
  "/efffffffffeg157/efffffefffeg17/eg11/eg81/eg11/efffffeg47/eg53/eg307/efffeg49/eg265/eg",
  "19/eg57/eg361/eg417/efffffefffffffeg11/eg57/eg29/eg19/eg13/efffffffefffffffffeg25/eg19",
  "5/eg53/efffeg43/eg35/"]

/-- Packed bitset 80 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask80 : Nat := sunMask% [
  "g162/eg17/eg193/eg47/eg207/eg67/eg39/efffffffeg23/eg21/eg13/eg11/efffffffffeg167/eg11/",
  "eg17/eg35/eg111/eg53/eg307/efffeg335/efffffffffeg551/eg289/eg11/eg53/eg27/eg25/eg21/eg",
  "285/efffeg43/eg35/"]

/-- Packed bitset 81 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask81 : Nat := sunMask% [
  "g14/eg35/eg11/eg10/eg17/efffffeeg23/eg82/eg29/effffffffeg17/eg14/eg71/eg36/eg34/eeg34/",
  "eg17/eg47/eg143/eg17/eg12/eg40/effffffeg23/eg28/effffffeg11/efffffffffeeg166/eg12/efff",
  "feg11/eg36/eg53/eg110/eg307/efffeg335/eg837/effffeffffffffeg11/eg56/eeg49/eg13/effffff",
  "fefffffffffeg25/eg160/eg53/eg29/effffeeffeg32/eg46/"]

/-- Packed bitset 82 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask82 : Nat := sunMask% [
  "g162/eg81/eg129/eg47/eg275/eg47/eg23/eg35/efffeg17/eg167/eg29/eg201/eg307/efffeg335/ef",
  "ffffffffeg395/eg13/eg863/eg79/"]

/-- Packed bitset 83 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask83 : Nat := sunMask% [
  "g138/eg23/efffeg13/eg17/eg37/efffffffefffffffefffeg17/eg73/efeg23/efffeg43/eg131/effff",
  "fefffefefffeg91/eg35/eg39/efffffffeg23/efffffeg29/eg21/eg163/efffefffffffffefefffeffff",
  "fffffefffefffeg31/efffefffffeg57/efffffffeg35/eg27/eg11/eg13/eg201/eg105/efffefeg69/eg",
  "237/efffffeg13/efffffefffffffffefffffffeg35/eg351/efffffefffefefefefffefeg35/eg387/eff",
  "fffefffffeg53/efffffeg21/eg215/efffffefffffefffeg23/eg67/efffffefffffffeg29/eg49/"]

/-- Packed bitset 84 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask84 : Nat := sunMask% [
  "g138/eg23/eg17/eg169/eg23/eg47/eg137/efffefefffeg127/eg39/efffffffeg29/eg29/eg21/eg163",
  "/efffeg11/eg13/efffeg35/eg111/eg39/eg13/eg307/efffeg315/eg13/efffffefffffffffefffffffe",
  "g1149/eg107/efffffffeg79/"]

/-- Packed bitset 85 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask85 : Nat := sunMask% [
  "g138/eg23/eg17/eg17/eg37/efffffffefffffffefffeg93/eg23/eg47/eg137/efffefefffeg175/eg29",
  "/eg29/eg21/eg163/efffefffffffffefefffefffffffffefffefffeg31/efffffffffeg101/eg39/eg13/",
  "eg201/eg105/efffffeg313/eg13/efffffeg17/eg35/eg1113/eg115/eg29/eg49/"]

/-- Packed bitset 86 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask86 : Nat := sunMask% [
  "g138/eg23/efffeg13/eg63/efffffffefffeg93/eg23/eg47/eg147/eg167/efffffffeg23/eg35/eg21/",
  "eg167/eg11/eg13/efffeg175/eg11/eg13/eg307/efffefeg307/eg25/efffffffffeg395/eg11/eg527/",
  "eg215/eg11/efffeg105/eg79/"]

/-- Packed bitset 87 in the quad geo3r02pos z certificate. -/
noncomputable def certificateQuadGeo3R02PosZMask87 : Nat := sunMask% [
  "g138/eg23/eg35/eg45/eg11/eg93/eg23/eg47/eg131/efffffefffefefffeg167/efffffffeg23/effff",
  "feg29/eg185/efffeg11/eg13/efffeg35/eg139/eg11/eg13/eg201/eg105/efffffeg307/efffffeg13/",
  "efffffeg17/eg387/efffffefffefefffeg523/eg215/efffffefffffeg109/eg79/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R02PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R02PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R02PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R02PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R02PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R02PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R02PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R02PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R02PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R02PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R02PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R02PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R02PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R02PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R02PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R02PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R02PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R02PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R02PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R02PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R02PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R02PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R02PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R02PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R02PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R02PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R02PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R02PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R02PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R02PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R02PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R02PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R02PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R02PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R02PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R02PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R02PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R02PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R02PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R02PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R02PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R02PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R02PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R02PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R02PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R02PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R02PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R02PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R02PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R02PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R02PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R02PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R02PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R02PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R02PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R02PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R02PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R02PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R02PosZMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R02PosZMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R02PosZMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R02PosZMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R02PosZMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R02PosZMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R02PosZMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R02PosZMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R02PosZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R02PosZMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R02PosZMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R02PosZMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R02PosZMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R02PosZMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R02PosZMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R02PosZMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R02PosZMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R02PosZMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R02PosZMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R02PosZMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R02PosZMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R02PosZMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R02PosZMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R02PosZMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R02PosZMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R02PosZMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R02PosZMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R02PosZMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R02PosZMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R02PosZMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [35099, 35, 240037, 69932, 58964, 8163, 20180, 49821, 69965, 84766, 82189, 154029, 228168,
    70033, 198478, 76943, 35907, 184939, 35138, 211151, 25384, 206320, 70256, 28344, 69989, 28449,
    70157, 51889, 70401, 70326, 118529, 79237, 59124, 470, 20486, 147, 8555, 371, 79669, 218104,
    184442, 203158, 82763, 39458, 76772, 611, 109871, 8841, 115958, 70344, 277657, 198618, 28662,
    70229, 174821, 92380, 8712, 280361, 70241, 218543, 197467, 9442, 76907, 79371, 80220, 27570,
    85456, 9707, 76867, 80474, 48600, 28909, 204630, 103111, 151093, 46226, 49569, 9523, 52710,
    74818, 39804, 123142, 116324, 30008, 165698, 21139, 48526, 21342, 71073, 96193, 9305, 123876,
    52621, 131117, 38888, 1412, 116225, 208110, 60126, 234902, 82462, 76007, 21399, 145686,
    102353, 39899, 120071, 21285, 102739, 10075, 280380, 10853, 129344, 39614, 128308, 3112,
    71729, 185744, 198079, 83426, 94193, 21723, 100644, 53443, 71282, 2192, 50009, 151521, 182261,
    266641, 169281, 54529, 118993, 46065, 53085, 41241, 221741, 181709, 197009, 61154, 124577,
    151360, 60529, 142244, 235702, 77426, 151861, 145698, 86133, 34006, 224281, 48113, 280428,
    77500, 189325, 80509, 217250, 259574, 54496, 190606, 23170, 40214, 11293, 116281, 146953,
    23216, 217156, 219611, 104708, 104728, 53720, 11437, 2471, 54885, 111516, 131848, 72779,
    54041, 280390, 63330, 54070, 143635, 131675, 246265, 279468, 184107, 12500, 263452, 208001,
    194156, 53618, 85948, 41277, 272398, 119180, 92863, 172450, 97028, 100841, 232220, 12034,
    129988, 129175, 86039, 72056, 34232, 97232, 41384, 30384, 121749, 263458, 217176, 80936,
    117222, 55305, 102444, 235077, 254077, 103437, 112354, 145014, 72890, 152391, 158429, 235754,
    205110, 12460, 83804, 175726, 61821, 22857, 37108, 55497, 116727, 208370, 32431, 81178, 97698,
    55593, 105467, 213391, 249297, 83965, 83970, 96174, 169054, 108923, 185158, 194282, 219659,
    214330, 254025, 13178, 63153, 186053, 63217, 32091, 197644, 78122, 37056, 108964, 63357,
    213704, 46400, 107741, 179210, 12854, 72355, 208245, 280505, 93827, 54220, 55653, 37176,
    30690, 231527, 252556, 175852, 283373, 225114, 282562, 269389, 35750, 158969, 73152, 64322,
    249966, 278219, 97978, 271297, 225217, 191559, 281663, 257782, 272289, 78289, 159125, 132301,
    238006, 42062, 299911, 179397, 168528, 109362, 159420, 208953, 280597, 167464, 191660, 249451,
    186423, 157039, 292716, 225505, 280611, 280633, 282612, 257077, 299933, 65160, 147993, 5608,
    280645, 65178, 237339, 23845, 280694, 148134, 106390, 170061, 15182, 15209, 65955, 133101,
    160028, 88034, 246613, 280777, 106485, 191929, 106517, 272244, 170130, 266948, 5961, 98896,
    299949, 73736, 187354, 252013, 251022, 281036, 226694, 134044, 218403, 161204, 126685, 299967,
    281049, 283394, 299973, 195471, 67786, 296560, 114081, 299984, 161379, 217003, 279814, 34738,
    283064, 161540, 277110, 89479, 283886, 140823, 255185, 282132, 281079, 114374, 48215, 126836,
    258364, 195628, 217397, 281144, 282162, 281155, 177509, 281183, 284779, 140893, 126877,
    142074, 51138, 300002, 80340, 300024, 294552, 195644, 300034, 230031, 165644, 189605, 281206,
    74090, 267595, 90195, 57861, 281447, 278774, 134724, 204023, 44806, 157377, 259389, 281235,
    44855, 240008, 101214, 101231, 300059, 98997, 288260, 215862, 195938, 300074, 300091, 243459,
    300110, 300113, 288081, 212842, 115211, 243522, 99153, 18294, 300140, 167791, 18346, 101931,
    300158, 127391, 38480, 299770, 210523, 215911, 68911, 300162, 282349]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [171528, 300185, 245884, 281283, 188109, 46818, 78867, 181655, 300193, 234478, 69189, 239129,
    99574, 234521, 58640, 150164, 239836, 300217, 300239, 253445, 281334, 279385, 196116, 234544,
    115392, 222136, 216183, 45331, 109341]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 204283, 84736, 20101, 198461, 224063, 73, 92304, 311, 76739, 47097, 25492, 8372, 214126,
    27382, 80413, 240402, 35204, 192660, 8243, 218, 213927, 107448, 207889, 51792, 38763, 33209,
    829, 8390, 49542, 235881, 142196, 107460, 25442, 47178, 230854, 20451, 9990, 175152, 188955,
    236062, 189017, 8508, 31740, 74592, 198550, 39389, 237463, 168356, 9869, 31673, 70140, 20956,
    166071, 230406, 131074, 20426, 59341, 145194, 28730, 93407, 28621, 135320, 131286, 25808,
    39430, 91303, 230683, 8968, 50147, 10272, 41197, 77882, 32005, 166196, 154786, 25647, 31917,
    49982, 92711, 1561, 32505, 60816, 169518, 146716, 110724, 224478, 237092, 55178, 55185, 47495,
    87034, 241981, 232161, 71187, 59821, 1016, 21653, 184084, 47229, 50905, 145614, 47340, 102412,
    224118, 52597, 212089, 145551, 52844, 48464, 70791, 52426, 237030, 138383, 46242, 75181,
    259488, 224227, 83132, 189882, 141497, 154874, 74897, 86153, 60935, 261504, 112100, 141511,
    95340, 72000, 218122, 97086, 83595, 124643, 232234, 158553, 119874, 184849, 96452, 91632,
    100919, 191345, 230710, 37508, 48137, 123200, 53960, 48647, 146325, 93742, 12294, 55356,
    55365, 191380, 263686, 242186, 4996, 104245, 33917, 32126, 97801, 300254, 41873, 78308,
    282583, 263894, 261884, 78372, 229653, 300257, 64860, 292591, 159449, 219965, 219979, 282624,
    148013, 133907, 44185, 80152, 149432]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [69883, 16, 70009, 28403, 33277, 92342, 49462, 224143, 60105, 1035, 8934, 50923, 26087, 246193,
    154845, 143117, 26455, 40138, 97217, 62227, 186066, 293213, 264143, 294048]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [74566, 25306, 33304, 138154, 70009, 95828, 35163, 33277, 92342, 95177, 693, 224143, 116312,
    145520, 8934, 59622, 116094, 96529, 20168, 32693, 26327, 203255, 70776, 50923, 151082, 52906,
    143117, 207846, 216389, 189218, 163378, 230748, 118715, 34081, 63754, 194063, 173987, 117087,
    86899, 34206, 97217, 111594, 131899, 62431, 147569, 4195, 186066, 12512, 296951, 236801,
    254191, 269521, 237191, 300274]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [69883, 16, 28403, 141206, 92342, 33277, 91173, 35597, 49462, 35163, 92386, 39747, 50923, 26087,
    124237, 154845, 26455, 40138, 12512, 293213, 264143, 300301, 81615, 294048]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [69883, 25662, 33304, 91173, 204292, 693, 224143, 70776, 20883, 72410, 35163, 39207, 92386,
    116312, 8934, 26095, 151082, 147443, 118715, 194063, 173987, 34206, 97217, 279306, 12512,
    236801, 142357, 214607, 219859, 264139, 81615, 294048]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 204283, 198461, 20168, 74566, 115792, 192617, 28316, 311, 73, 224063, 47097, 27380, 25424,
    92304, 142196, 80413, 198529, 35163, 70009, 213927, 95828, 107448, 31673, 8243, 8508, 218,
    207889, 33304, 47178, 189017, 175152, 230854, 20956, 168042, 33209, 185634, 116094, 9988, 349,
    74592, 79312, 168356, 764, 131074, 93407, 230406, 135320, 85139, 131286, 52108, 224143,
    120366, 154786, 116312, 102412, 52844, 52860, 8934, 70791, 151227, 10272, 41197, 77882, 61043,
    1844, 10513, 47229, 203255, 145614, 25647, 145520, 49982, 48478, 59622, 92711, 151082, 116366,
    96075, 72410, 102714, 259488, 143117, 96099, 147443, 242117, 216389, 154925, 189218, 151509,
    34081, 237098, 47495, 27888, 47517, 87034, 241981, 104245, 51035, 32693, 1016, 60471, 27403,
    91301, 224118, 1071, 52426, 237030, 138383, 91386, 29165, 169518, 154874, 74897, 218747,
    22377, 120405, 207846, 136313, 74771, 154693, 110777, 163378, 40200, 1878, 29024, 141511,
    86360, 216425, 72000, 63754, 138422, 137946, 23404, 12007, 194063, 185863, 173987, 83595,
    124643, 232234, 30294, 119874, 192838, 109592, 184849, 96452, 3669, 97217, 168486, 54965,
    100919, 193374, 48137, 276749, 146366, 55365, 83753, 62431, 276773, 204334, 147569, 256051,
    4166, 30525, 206444, 4996, 63400, 236971, 23589, 147602, 33917, 21603, 281640, 193274, 12512,
    103564, 296951, 236801, 97801, 261770, 300308, 81298, 254191, 263894, 246450, 78372, 229653,
    300257, 159449, 219965, 281736, 35780, 148013, 192953, 188656, 235925, 16745, 7252, 195557,
    272961, 283428, 89758, 233993, 17025, 234003, 286924, 220856, 226959, 149432, 198340, 81645,
    300274]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20101, 25532, 39389, 8193, 51792, 85159, 70136, 95177, 222351, 76739, 206558, 217049, 145194,
    9869, 192660, 59341, 166071, 188955, 20451, 166086, 28730, 143747, 1561, 28621, 236062,
    283453, 1052, 26327, 1429, 47293, 230683, 52597, 145551, 192712, 52938, 165473, 50147, 46242,
    146716, 166196, 71429, 112100, 230748, 158553, 37022, 146321, 55185, 111594, 96529, 232161,
    232499, 229449, 14321, 281703, 282583, 282602, 237191, 145092, 80152]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [207105, 20101, 74653, 25532, 85159, 49453, 92983, 222351, 156684, 206558, 95177, 95870, 36382,
    145194, 143747, 36700, 154041, 26050, 28730, 85440, 206503, 219234, 165473, 136660, 186011,
    1429, 52689, 9182, 240122, 50157, 46242, 41226, 230748, 230887, 54716, 86016, 136975, 62252,
    111594, 96529, 79909, 232175, 152458, 237191, 145092, 143420, 161529, 187562, 177528, 165670]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [69883, 20101, 91173, 51792, 25492, 39389, 70140, 92983, 107460, 192660, 166071, 217049, 39430,
    145194, 28621, 206503, 236062, 283453, 86, 59341, 28730, 1561, 20883, 219234, 32005, 186011,
    124740, 204292, 230683, 52597, 145551, 8968, 76850, 50147, 146716, 112100, 158545, 34206,
    107834, 37508, 217720, 232161, 32126, 14321, 161431, 80152]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69883, 70533, 51792, 25532, 70136, 92983, 95177, 36382, 240122, 283453, 219234, 204292, 20883,
    206503, 48615, 136604, 186011, 124740, 232499, 86, 25808, 230683, 52597, 145551, 143747,
    50157, 216291, 23044, 207419, 112100, 163625, 33845, 62252, 107834, 217720, 14321, 256888,
    143420, 300325, 161529, 165670]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [69883, 20121, 143012, 35163, 31673, 25492, 8367, 207889, 8372, 218, 45716, 192660, 142196,
    25808, 51792, 70136, 25442, 150787, 91173, 25662, 107460, 677, 230854, 20426, 39389, 163262,
    20757, 204292, 59532, 235881, 32389, 70564, 60265, 150807, 217049, 189017, 205977, 91515,
    93428, 145194, 59491, 244407, 168356, 9345, 283453, 198753, 74878, 102335, 80252, 32693,
    230683, 92711, 116366, 20883, 173702, 27403, 28621, 36193, 92386, 26327, 85377, 8968, 123107,
    91477, 131286, 32005, 71202, 1553, 77848, 166633, 224227, 208124, 41197, 10893, 230457, 12094,
    86928, 91632, 48171, 21659, 47229, 1407, 52597, 48464, 110384, 26095, 52830, 32503, 138489,
    29165, 189277, 146716, 60863, 1734, 259297, 61356, 136252, 261634, 261512, 61510, 152125,
    281368, 146271, 185729, 124259, 122572, 218122, 237098, 212616, 184961, 181016, 169360, 97165,
    208501, 34206, 112286, 83694, 30442, 62272, 248733, 12512, 141680, 101050, 182338, 112013,
    144713, 54133, 55694, 60471, 45821, 184084, 102604, 232067, 1302, 52492, 46215, 76850, 91386,
    35681, 124237, 83132, 189882, 72533, 168086, 198936, 77882, 102050, 222387, 110724, 237586,
    260671, 47460, 76265, 232054, 37292, 257624, 53612, 10617, 246251, 189340, 169036, 23201,
    26254, 33555, 152213, 110979, 168862, 123987, 112100, 131608, 141511, 211356, 13087, 95350,
    11378, 29740, 137946, 251909, 158520, 37397, 214348, 229362, 169606, 217320, 163625, 109592,
    41281, 75495, 97139, 111501, 30367, 41726, 107834, 63240, 230710, 37508, 72145, 77303, 242186,
    152336, 269067, 4996, 279306, 152414, 23589, 72961, 40937, 117417, 204955, 206672, 78246,
    224988, 287539, 96889, 30621, 37769, 112026, 13692, 49126, 208633, 188429, 3075, 261378,
    135385, 32126, 236803, 97801, 142357, 214607, 82088, 291454, 41899, 296509, 164190, 223635,
    208840, 191576, 30868, 206210, 274378, 225368, 293197, 148013, 264139, 300301, 291756, 159624,
    42360, 176381, 65802, 125394, 42619, 73437, 233242, 276027, 5977, 249662, 82350, 24129,
    173181, 300349, 270171, 300362, 278655, 161431, 73913, 7410, 81615, 293593, 294048, 211620,
    149436, 270401, 134706, 141042, 164995, 157360, 38360, 293700, 195906, 300381, 241523, 31476,
    127471, 210540, 252620, 215921, 227409, 262885, 247533, 298823, 239062, 300390, 287313,
    267841, 292481, 300413, 273709, 279420]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16, 3, 84736, 198461, 27264, 92304, 35204, 69968, 28403, 73, 8289, 224063, 32328, 141206,
    35240, 85177, 49542, 33341, 311, 198550, 8508, 49462, 237463, 27280, 8390, 74804, 26455,
    71187, 1016, 39747, 28722, 93407, 52754, 48569, 1594, 138383, 74889, 154845, 22377, 1844,
    184849, 263802, 131859, 37042, 152361, 232161, 55470, 152662, 103537, 78308, 101137, 216941,
    220058, 293213, 222491, 233171, 300425, 203774, 134390, 81677]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [204283, 3, 198461, 27264, 80413, 92304, 224063, 47097, 115792, 107448, 92983, 311, 198550,
    9990, 73, 8508, 39207, 79274, 206503, 213927, 82197, 20956, 91303, 59341, 96074, 72410,
    138383, 50147, 22377, 37042, 1016, 39745, 28722, 71678, 93407, 1071, 104550, 259488, 240143,
    136313, 1844, 199170, 216425, 72000, 124643, 232234, 119874, 158003, 184849, 2614, 100919,
    191345, 51035, 229449, 33934, 41873, 14321, 78308, 222491, 265908, 67893, 226879, 84575,
    78745]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [84736, 35119, 27264, 58959, 198461, 25587, 92983, 8289, 25344, 20246, 115800, 141206, 32328,
    28403, 35204, 51712, 118145, 35240, 82197, 351, 85177, 206503, 31700, 59341, 143471, 85371,
    33341, 31762, 28851, 100609, 129607, 52450, 27280, 74804, 218662, 26931, 192727, 116773,
    35263, 145520, 85356, 168344, 45839, 81988, 11651, 41227, 168960, 145810, 29295, 11267,
    118715, 116975, 219721, 208461, 138585, 111443, 62157, 136831, 158003, 13830, 263802, 21603,
    86761, 120828, 77344, 55577, 135496, 261801, 293048, 244844, 216941, 5519, 256705, 106140,
    287741, 300425, 67546, 177451, 276979, 149906, 31406, 293725, 243553, 68867, 294254]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35119, 27264, 198461, 92304, 20464, 92983, 8289, 25344, 80413, 92337, 20246, 115800, 73,
    141214, 32328, 118145, 107448, 82197, 33422, 32313, 93336, 213927, 28690, 206503, 79274,
    33341, 351, 32740, 100609, 39694, 129607, 25424, 35576, 39745, 104550, 216291, 29295, 158003,
    71567, 74804, 145520, 71678, 93407, 1071, 85356, 1671, 145735, 240143, 2170, 146155, 171904,
    72000, 111443, 184849, 265415, 224961, 86761, 71620, 22918, 120846, 3014, 135496, 244844,
    78308, 81295, 220058, 222491, 167532, 300425, 161040, 282724, 68389, 149906, 294254, 300445,
    239877, 25040]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 69883, 74566, 25507, 224063, 143012, 311, 73, 115800, 39207, 35163, 47097, 25424, 33422, 86,
    92983, 80413, 142196, 192660, 92337, 213927, 70533, 70136, 91173, 32740, 51792, 20389, 36382,
    207889, 677, 206503, 80532, 163248, 31673, 82197, 120366, 20883, 9359, 32693, 25808, 283453,
    204532, 52108, 79274, 173702, 218, 204292, 351, 52597, 91386, 91301, 230683, 93407, 52860,
    92711, 8968, 26095, 96075, 48615, 122082, 157922, 186011, 45821, 21659, 26327, 145520, 1071,
    21257, 35647, 104550, 141327, 72410, 29165, 216291, 91227, 2170, 61043, 136313, 39941, 29024,
    169606, 163625, 37459, 124740, 48171, 51035, 191405, 33917, 141694, 63657, 54133, 71678,
    52492, 32794, 60692, 248774, 198882, 208124, 146716, 168086, 154874, 83465, 240143, 222387,
    47749, 145789, 74771, 260671, 219374, 163378, 112100, 124259, 141511, 216425, 11337, 72000,
    13087, 63107, 119874, 158003, 41281, 184849, 111501, 86928, 91632, 107834, 62272, 96575,
    50879, 217720, 21603, 193274, 12512, 246311, 72311, 22918, 216376, 91750, 135496, 32126,
    300459, 300464, 97801, 97943, 300484, 300308, 78308, 208871, 225368, 35780, 300505, 42619,
    5901, 280757, 42644, 176601, 5977, 209299, 82350, 24129, 294674, 300525, 278655, 226879, 7410,
    84575, 78745, 31295, 270401, 270513, 278807, 38360]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [204283, 198461, 28316, 92304, 25492, 8508, 107448, 198550, 39389, 70011, 45716, 230854, 107460,
    33209, 829, 235881, 217049, 145194, 168356, 9988, 28621, 189017, 296846, 22377, 154786,
    116366, 136583, 41197, 32005, 20956, 92386, 60471, 116312, 52426, 237030, 138383, 155102,
    131286, 61356, 76253, 261512, 138422, 137946, 194063, 173987, 124643, 158545, 34206, 97217,
    100919, 63240, 3875, 124365, 104245, 23589, 147602, 103564, 296951, 142357, 192953, 176381,
    161431, 73913, 220856, 293593]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [204283, 35119, 28316, 92304, 198529, 192617, 107448, 70011, 33209, 764, 20168, 189017, 20956,
    60471, 154786, 136583, 50157, 41197, 155084, 192712, 52426, 237030, 116366, 154842, 131286,
    22377, 136604, 207419, 50858, 86360, 194063, 173987, 124643, 239485, 97217, 63240, 3875,
    300540, 41899, 172696, 250032, 192953, 176381, 7187]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35119, 25492, 20464, 20246, 51681, 8367, 92786, 74592, 235881, 93336, 141214, 168356, 33341,
    59024, 296846, 80252, 35525, 70564, 32313, 217049, 60265, 36193, 41197, 32005, 92386, 27403,
    100609, 189017, 154842, 50858, 184961, 45716, 71202, 60471, 47312, 48464, 39560, 123107, 1671,
    52830, 155102, 40398, 145735, 131286, 203553, 199170, 131608, 137946, 217320, 71567, 97165,
    34206, 158319, 241743, 111974, 224961, 78246, 120846, 112026, 49126, 142340, 41899, 81295,
    206210, 300301, 42360, 176381, 65802, 193891, 225827, 233242, 203789, 266990, 251137, 161431,
    73913, 279825, 149906, 293700]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [217016, 35119, 20464, 28316, 192617, 20246, 74592, 20168, 70011, 35525, 51681, 59024, 33209,
    235881, 296846, 25801, 32305, 20956, 764, 36193, 123107, 138169, 45716, 71202, 206342, 192712,
    52426, 1671, 1626, 136583, 75160, 40398, 154842, 137194, 151158, 274221, 203553, 207419,
    208067, 199170, 50858, 248598, 138555, 194063, 173987, 124643, 184961, 75495, 71567, 239485,
    287108, 241743, 231015, 152679, 63016, 142340, 296951, 81295, 42360, 164347, 251137, 277020,
    170963, 161431]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 204283, 94129, 20168, 35163, 25424, 47097, 115792, 73, 192617, 28316, 74566, 154041, 165446,
    25333, 25507, 20551, 118523, 118940, 92983, 218, 76708, 150900, 185596, 189169, 31745, 74592,
    36382, 20958, 405, 231902, 28501, 50741, 70533, 82777, 70011, 80403, 104139, 198529, 156684,
    39458, 20270, 48397, 33463, 193436, 168654, 85139, 184442, 38763, 175152, 192685, 85218,
    20830, 20753, 240913, 118552, 115981, 157509, 52108, 206503, 76867, 80474, 52307, 77000,
    31827, 52426, 764, 33209, 104478, 197467, 9442, 9988, 204595, 216255, 52689, 184490, 21445,
    21659, 145614, 192712, 151082, 120366, 155084, 60112, 8934, 204619, 32794, 25942, 21285,
    36645, 60013, 52844, 21257, 39689, 85440, 116326, 145520, 91301, 31798, 93407, 1302, 1071,
    39614, 116366, 142677, 71073, 35647, 26355, 96075, 46020, 74771, 271713, 40200, 94592, 52860,
    234902, 72410, 248772, 83419, 300557, 166145, 71781, 141477, 32933, 138277, 116821, 129701,
    1785, 144637, 241897, 29225, 72612, 47749, 120053, 61043, 37223, 174874, 29024, 249781, 75160,
    141448, 154842, 83118, 223609, 131401, 39988, 10934, 11034, 40061, 206397, 286532, 156910,
    53389, 180400, 190580, 120405, 61397, 212122, 216389, 116416, 75345, 224305, 236586, 40190,
    185354, 119134, 251901, 246376, 173987, 86448, 41281, 184863, 232147, 62252, 29848, 225005,
    146366, 103002, 13438, 256051, 23563, 199101, 48171, 121536, 249820, 12460, 121785, 172202,
    135944, 110425, 172245, 206408, 203576, 272398, 23343, 234946, 36158, 131624, 53720, 12034,
    234969, 30294, 117087, 72060, 158076, 3748, 287108, 13292, 263468, 217178, 53937, 93708,
    232430, 78105, 33865, 4033, 87288, 241981, 13386, 145014, 131719, 63400, 33917, 235754, 96664,
    40896, 111194, 104863, 12516, 235583, 281613, 80010, 120585, 26957, 120608, 104871, 12658,
    298634, 146519, 37741, 208339, 263237, 48698, 282857, 3318, 171974, 29740, 167140, 116569,
    232389, 54965, 3875, 237813, 37544, 214484, 27888, 261602, 249513, 218141, 147602, 103011,
    147618, 240451, 4382, 107986, 154414, 87051, 147250, 256955, 147288, 222977, 203441, 132125,
    37100, 252556, 175852, 236632, 300464, 287463, 256650, 82088, 237121, 175934, 218586, 41873,
    175943, 299668, 300562, 300308, 300581, 232688, 208828, 238026, 244091, 159219, 42062, 34526,
    159343, 300607, 283478, 238032, 64751, 64766, 229653, 194569, 254266, 248914, 249321, 208971,
    155418, 292577, 147843, 244871, 300609, 240844, 256095, 179424, 105992, 275752, 257898,
    179468, 23826, 5639, 139504, 236681, 106200, 281790, 81387, 30969, 280694, 236296, 250157,
    232995, 300635, 169857, 182511, 253870, 300642, 169904, 268875, 266927, 91893, 254537, 154239,
    137566, 282956, 300663, 300673, 279552, 24189, 300702, 129508, 300708, 73551, 211451, 125692,
    242761, 300727, 196596, 112931, 240854, 284391, 6098, 6131, 300751, 300759, 186834, 279644,
    119369, 6250, 6301, 125931, 15674, 240521, 43224, 300783, 32635, 145061, 6557, 265710, 113156,
    300785, 204429, 130662, 113277, 279712, 143992, 177030, 258951, 300803, 300817, 277514,
    238430, 218336, 300834, 126091, 300851, 167571, 193786, 279733, 66869, 260546, 300870, 37989,
    300888, 258158, 281344, 286833, 226637, 170761, 143420, 173165, 251022, 300897, 252972,
    251137, 228626, 235907, 260494, 226734, 16679, 277055, 278613, 252309, 235477, 235925, 279814,
    95569, 161529, 228686, 272961, 300916, 255151, 89610, 126856, 149327, 89815, 188749, 283496,
    17025, 264588, 234003, 177528, 300939, 51525, 300024, 294552, 177561, 241282, 293610]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [300959, 78745, 277242, 68116, 81626, 165670, 68174, 81645, 130739, 264754, 256222, 300966,
    261053, 44537, 231661, 229153, 253008, 136634, 24768, 275505, 227165, 263133, 293659, 279881,
    279914, 300984, 258433, 258473, 261460]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35099, 35, 25465, 69932, 84766, 20180, 154029, 228168, 224063, 69965, 311, 49821, 92304, 58964,
    27380, 48320, 79669, 8553, 8163, 157, 351, 79312, 91147, 49453, 25532, 35138, 8504, 32693,
    49516, 196914, 203405, 76772, 206558, 472, 85456, 168042, 230406, 185634, 28909, 213929,
    95828, 59124, 203306, 48600, 79936, 21399, 203388, 116094, 82763, 121726, 8712, 110362,
    123142, 82919, 116312, 102412, 143747, 38888, 3112, 48526, 21551, 21723, 259296, 242117,
    23044, 189218, 110777, 151049, 203255, 1412, 25647, 52710, 74818, 27711, 9182, 237030, 218182,
    145686, 102739, 60529, 1993, 74897, 77882, 136660, 71282, 94514, 157643, 207419, 189913,
    10513, 34081, 124643, 55305, 249186, 83753, 62431, 108964, 104245, 152434, 207889, 1052,
    217679, 116225, 27678, 232067, 49982, 27570, 76007, 50157, 124577, 10075, 60782, 29165,
    280380, 169518, 154874, 198897, 41197, 100644, 61335, 122082, 136313, 237587, 151509, 163378,
    1878, 86360, 11337, 72000, 119180, 63107, 54716, 100841, 83595, 86881, 13178, 129988, 119874,
    2469, 86016, 109596, 221758, 3669, 112286, 97217, 136975, 186049, 48137, 276749, 141590,
    47495, 96529, 47517, 280390, 276773, 131675, 204334, 147569, 4166, 96575, 206444, 145037,
    4978, 4996, 51035, 163970, 155287, 142319, 184107, 21603, 253384, 236623, 282782, 152450,
    193274, 175726, 289079, 300540, 237888, 232618, 158969, 87548, 272289, 14317, 143264, 190001,
    179397, 280597, 249451, 219965, 264022, 236256, 281736, 35780, 188656, 238665, 228653, 299988,
    185002, 57486, 126775, 44112, 255185, 187562, 89805, 233993, 142053, 286924, 238888, 78767,
    34797, 187685, 290466]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20101, 207105, 95177, 107448, 222351, 31673, 211151, 85159, 218104, 230854, 74653, 165430,
    20486, 93010, 151227, 96008, 82189, 26050, 28730, 123876, 25989, 240122, 218543, 259488,
    216291, 151093, 228225, 59622, 219234, 46242, 22377, 41226, 78017, 230887, 137946, 96452,
    131848, 100919, 55365, 180466, 40792, 232175, 281640, 249966, 132301, 246450, 191660, 65160,
    173136, 39071]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [207105, 107448, 240073, 47157, 204292, 222351, 332, 74653, 85159, 230854, 171, 93010, 8653,
    193257, 184416, 143471, 240105, 118963, 51787, 21246, 26050, 151227, 76957, 76969, 138169,
    28758, 1016, 47715, 244785, 35263, 71673, 228225, 26087, 39804, 240178, 25989, 91265, 22379,
    41226, 301000, 110816, 230885, 230283, 71549, 248310, 97317, 199269, 55365, 180466, 63360,
    40792, 78237, 64236, 173136, 300325, 238863, 144290, 89535, 39071]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69875, 51889, 107448, 204292, 332, 211151, 74653, 20486, 138169, 219234, 240122, 51792, 218543,
    145435, 216291, 60920, 217519, 230283, 158288, 33422, 91156, 47715, 244785, 151227, 26095,
    10272, 96099, 22377, 186011, 116988, 239485, 34257, 131848, 236594, 63360, 249966, 14321,
    132301, 65160, 56972, 300325]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69875, 207105, 92337, 204292, 115824, 240073, 332, 211151, 70112, 184416, 108782, 93010, 8653,
    143471, 76969, 138169, 28758, 218543, 33422, 240105, 26050, 76957, 240122, 145435, 216291,
    260769, 158288, 51792, 47715, 244785, 110316, 26087, 1626, 22379, 301000, 230885, 116988,
    97206, 236594, 103280, 63360, 78229, 64236, 81295, 300325, 238870]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [35099, 35, 228148, 207105, 25465, 311, 69965, 27380, 224063, 171, 49821, 115824, 20368, 237446,
    92318, 8553, 32720, 31898, 184416, 91147, 35138, 351, 32693, 25532, 204292, 611, 28909,
    141289, 123742, 29086, 28925, 48320, 70112, 81946, 196914, 51787, 206558, 85470, 76772,
    203405, 28758, 118963, 8504, 92328, 59124, 129823, 542, 240073, 193257, 79936, 49453, 332,
    472, 143471, 203306, 116094, 102562, 240105, 93010, 26050, 21399, 76969, 203388, 121726,
    91156, 108782, 116239, 47715, 110316, 22379, 23044, 189218, 110777, 260769, 110816, 110362,
    203255, 21369, 27711, 237030, 76957, 137120, 240989, 2452, 301000, 1878, 230885, 212162,
    199269, 55305, 249186, 62431, 4246, 152432, 52672, 151049, 1052, 9521, 247963, 50025, 116312,
    27678, 244785, 52477, 52710, 70680, 49982, 27570, 118253, 38888, 26087, 218180, 21551, 151844,
    136660, 61335, 41226, 71865, 151467, 61469, 157807, 151509, 4861, 163378, 53560, 146882,
    53682, 72000, 34081, 100841, 2469, 86016, 136975, 158341, 263780, 30430, 103280, 193340,
    276383, 276749, 53924, 224758, 97317, 3998, 50232, 96529, 103408, 35358, 63360, 96575, 111656,
    4996, 51035, 163970, 83782, 21603, 40914, 78237, 193274, 64236, 87548, 219933, 301019, 287124,
    238665, 299973, 161472, 57486, 89535, 44112, 255185, 57608, 89763, 177511, 89805, 233993,
    142053, 183032, 238870, 68086, 34797]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [84766, 25298, 50786, 49516, 157, 79312, 8163, 76729, 91182, 74653, 70289, 82919, 1412, 102412,
    9182, 48526, 230406, 55365, 69932, 207889, 145644, 35263, 25647, 74818, 21411, 29106, 60782,
    60529, 154874, 77882, 189913, 26763, 118762, 129988, 86039, 3669, 129371, 97206, 47495,
    180466, 163699, 276773, 40792, 239491, 4978, 104245, 155287, 184107, 232618, 126775, 244181,
    39071, 78767, 187685]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [69875, 51540, 157, 51723, 76729, 91182, 51630, 82919, 108883, 121693, 145551, 48526, 21411,
    223394, 48757, 131343, 217257, 189913, 118762, 3669, 34299, 125012, 215431, 166025]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [69875, 50806, 49516, 92337, 51792, 70289, 82919, 145644, 145435, 71282, 8163, 184399, 145386,
    102412, 74818, 145551, 48526, 157643, 182114, 129988, 3669, 97206, 239491, 155287, 184107,
    175863, 125012, 215427, 161499, 255329, 229991, 187685]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69875, 51540, 51723, 141214, 91182, 76729, 92337, 145129, 51630, 8163, 145386, 59771, 145551,
    21411, 223394, 249401, 131343, 217257, 129988, 175863, 125012, 215431, 277609, 166025]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [35099, 69883, 84766, 184939, 311, 20464, 224063, 69965, 20188, 184399, 8163, 49821, 58964, 86,
    33422, 211151, 8553, 48320, 184416, 91173, 351, 51889, 332, 92337, 207696, 204292, 102641,
    20486, 32693, 168689, 218543, 80532, 163248, 49453, 32305, 123142, 145435, 219255, 207889,
    91156, 138169, 8712, 59552, 28770, 45998, 35138, 51792, 213927, 244785, 122082, 116225, 47715,
    145543, 27711, 110316, 21399, 3112, 102739, 91386, 216291, 80842, 217519, 45817, 9523, 1412,
    35263, 76007, 52621, 120071, 301026, 21723, 29165, 93025, 100644, 287095, 71282, 146110,
    136313, 208067, 186011, 219611, 100841, 124643, 277945, 83646, 239485, 158288, 208299, 211942,
    122193, 154429, 47286, 165698, 39560, 71729, 240203, 10075, 50937, 168086, 138391, 154874,
    2206, 30064, 46301, 219374, 163378, 50858, 258776, 301000, 166647, 116951, 141511, 116988,
    83595, 129988, 119874, 2469, 116587, 54885, 82628, 208521, 236594, 263780, 163924, 30525,
    199115, 63360, 96575, 145037, 4996, 143655, 236971, 193274, 111855, 224942, 49055, 112606,
    249612, 132012, 214567, 269389, 97943, 301047, 172679, 159306, 164298, 300505, 297925, 194671,
    252844, 209189, 188656, 300525, 299984, 135679, 161472, 297212, 80340, 238870, 277187, 34797,
    31295, 68192, 212019, 255563, 164957, 280144, 195869, 279897, 301057, 114869, 277294]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35, 75783, 228168, 27380, 79669, 154029, 25532, 147, 28909, 48600, 69932, 203405, 472, 110362,
    217679, 218655, 22377, 110777, 30008, 49982, 27570, 39804, 145686, 50157, 198882, 60920,
    96099, 217250, 121726, 163625, 3669, 124364, 32091, 206444, 51035, 155287, 184107, 41899,
    228653, 277033, 7187, 195508, 247212, 220856]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 25465, 228168, 27380, 115824, 8504, 25532, 542, 240073, 147, 59024, 206558, 70112, 28909,
    141289, 28925, 93010, 8653, 85456, 79936, 76969, 77030, 203405, 50157, 110362, 145686, 218655,
    110777, 260769, 472, 217679, 145386, 102412, 49982, 27570, 167160, 21705, 151852, 191062,
    61335, 121726, 34081, 86881, 13178, 3669, 97206, 136975, 63241, 124364, 32091, 51035, 155287,
    184107, 282782, 152450, 78229, 237837, 300540, 278269, 81295, 228653, 277033, 238888, 255329,
    78767]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49436, 75783, 143012, 228168, 154029, 198014, 59124, 69932, 147, 51681, 35525, 45716, 77030,
    28909, 28925, 237, 82197, 472, 224213, 48600, 145451, 283453, 59024, 60026, 92814, 217215,
    27570, 39804, 76850, 218655, 143045, 61177, 198882, 199150, 91227, 137194, 96099, 157782,
    280428, 199170, 130782, 217250, 163625, 75495, 71567, 86503, 97232, 50995, 51035, 155287,
    184107, 123253, 63951, 12687, 108060, 81295, 280645, 42360, 164347, 277020, 170963, 161431,
    187616, 78767]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [75783, 115824, 143012, 198014, 35525, 141175, 280074, 59124, 28925, 276700, 141206, 71001,
    79936, 45716, 77030, 48536, 51681, 85392, 82205, 8653, 33613, 224213, 110777, 260769, 145386,
    232067, 52661, 203405, 198882, 217250, 123253, 59024, 60026, 217679, 52356, 217215, 145451,
    52492, 218180, 28870, 143045, 137194, 191062, 157782, 229279, 121726, 137337, 75495, 158028,
    97206, 86503, 12183, 105276, 152450, 246133, 63502, 105374, 104902, 112610, 246398, 232709,
    278269, 81295, 280645, 252816, 222602, 277609, 277020, 277033, 7187, 239722, 161431, 187616,
    255419, 301074, 177762, 171067, 177830, 264873]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [69883, 69917, 20464, 8163, 49453, 115824, 141175, 32693, 20368, 35138, 59024, 184416, 48320,
    91156, 332, 204292, 81946, 217035, 92337, 70112, 50806, 168689, 206558, 102562, 240073, 80534,
    70225, 51792, 85272, 28925, 183633, 33613, 85392, 198495, 8653, 203405, 144445, 192771,
    168784, 93010, 94459, 20671, 138169, 70981, 102390, 79936, 219253, 198583, 48536, 207889,
    47715, 27711, 145686, 45998, 145435, 232067, 76969, 224213, 145386, 35263, 1157, 110316,
    145451, 211205, 121726, 260769, 60026, 76949, 198861, 94636, 151467, 53485, 110777, 258776,
    116473, 219603, 82628, 48902, 263780, 151049, 9523, 244785, 151143, 145551, 96036, 218180,
    28870, 167160, 108824, 151852, 217226, 77198, 252764, 239401, 54311, 40069, 240991, 10125,
    136313, 1845, 206071, 3534, 32841, 301000, 129988, 214436, 137337, 211372, 35713, 97206,
    168486, 104758, 163924, 102962, 13305, 199115, 237544, 136844, 152434, 40914, 123253, 211940,
    86066, 197670, 122193, 147306, 91725, 105385, 52672, 217679, 45817, 27403, 31720, 218207,
    39560, 82462, 1626, 240203, 137120, 237568, 131277, 138391, 218746, 120668, 54264, 151918,
    83480, 173832, 124077, 151955, 86193, 260763, 203541, 197000, 146790, 158507, 116411, 71830,
    122082, 206757, 249401, 189218, 218556, 219374, 123921, 53560, 146882, 36794, 53682, 252260,
    199477, 122559, 72000, 11395, 251909, 182114, 189238, 86881, 62157, 36979, 30317, 30331,
    109596, 54885, 71567, 83646, 158028, 239485, 208521, 236594, 13878, 93495, 30430, 103280,
    124364, 63360, 96575, 105276, 35274, 213704, 108984, 143655, 165550, 165873, 141644, 72961,
    152450, 107722, 83288, 169108, 40968, 21627, 158445, 97529, 105374, 147277, 104893, 138813,
    242232, 112610, 246398, 96762, 294141, 219531, 237837, 175863, 125012, 289088, 87544, 169699,
    278269, 301090, 172679, 81295, 159306, 256473, 301113, 297925, 301130, 252816, 252844, 174154,
    194699, 233124, 225802, 125573, 267045, 253417, 259752, 301145, 117497, 250439, 242824, 6171,
    88480, 133343, 88558, 276821, 248977, 233433, 88581, 220360, 301166, 43125, 238665, 297193,
    183880, 215427, 277609, 277020, 277033, 16668, 301174, 7187, 299705, 239722, 7372, 215488,
    44011, 258988, 128642, 297212, 238870, 255329, 229991, 34797, 187691, 241222, 165644, 301074,
    89993, 17498, 212019, 227091, 164957, 177762, 114869, 277294, 179894]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35, 35099, 25465, 20196, 8553, 27380, 311, 20180, 49821, 25532, 211151, 224063, 542, 85470,
    69965, 8504, 184399, 28770, 218543, 351, 32305, 472, 116239, 240105, 102738, 50157, 71282,
    61335, 22379, 72138, 1052, 26058, 47286, 59765, 76007, 21399, 29165, 137194, 259296, 136660,
    146110, 166647, 34150, 71549, 124643, 2469, 116587, 167310, 136975, 158341, 145037, 4996,
    51035, 163970, 193274, 214567, 269389, 252144, 301047, 98081, 301195, 299973, 300325, 161472]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [51540, 35099, 228148, 25465, 20196, 27380, 32720, 20340, 51723, 69965, 26309, 311, 39228,
    141214, 222188, 74669, 29086, 71001, 224063, 542, 51630, 8504, 129823, 219204, 123742, 70880,
    131343, 1052, 247963, 26058, 59771, 70941, 26066, 21386, 21399, 50157, 259296, 61335, 11149,
    217257, 136333, 230885, 2469, 111522, 62299, 72138, 248742, 203653, 61806, 252286, 297977,
    133938, 301187, 166025, 161472, 226933, 295193, 227179, 134653, 174550]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [75783, 20196, 25465, 143012, 27380, 211151, 26309, 35556, 8553, 91173, 198014, 20188, 69965,
    141214, 39228, 138005, 25532, 32305, 86, 82205, 276700, 351, 28770, 71001, 218543, 9818,
    213927, 207696, 52661, 131110, 75135, 58964, 51980, 59765, 26471, 146110, 186011, 116587,
    75495, 70880, 1412, 47286, 217215, 1192, 76007, 21399, 301026, 248339, 222212, 229279, 166647,
    2469, 96479, 4996, 119931, 246133, 249437, 151696, 224942, 104902, 223630, 132012, 109172,
    250112, 197137, 222602, 194836, 15625, 220225, 246694, 133938, 301187, 168264, 161431, 220776,
    161472, 134653]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [228148, 75783, 20196, 58951, 25465, 38859, 211151, 26309, 35556, 198014, 20188, 141214, 39228,
    51723, 32720, 28404, 138005, 222188, 213927, 32305, 74669, 218543, 59168, 166071, 240105,
    35891, 71001, 181803, 116026, 52661, 110202, 75135, 219204, 70880, 53502, 228971, 1391, 26327,
    1412, 47409, 1548, 1192, 46243, 26442, 142532, 26471, 26491, 211239, 231467, 213120, 83595,
    116587, 116615, 13822, 111522, 97367, 239491, 206653, 32537, 119931, 124957, 40937, 249437,
    135484, 203645, 93764, 132012, 264066, 191723, 139571, 197734, 222602, 246694, 245259, 226133,
    297065, 299431, 268565, 277000, 80333, 249372, 220776, 295193, 292329, 134653]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [35099, 69875, 35119, 74525, 35163, 115800, 84766, 82189, 32662, 33422, 59024, 35142, 25801,
    70136, 92983, 35844, 198014, 20246, 20407, 206320, 150807, 28344, 25492, 35911, 115824,
    143012, 82197, 45716, 351, 102641, 104143, 141214, 405, 20871, 107460, 50741, 25808, 25415,
    207704, 677, 92786, 35886, 217068, 31762, 163171, 217049, 198604, 49516, 8731, 280074, 288398,
    59387, 8689, 204292, 102335, 59532, 1477, 123876, 128308, 26423, 141242, 28582, 156844,
    189017, 83016, 120340, 35965, 93428, 9290, 203355, 142216, 206503, 9345, 93336, 76907, 116167,
    100609, 36534, 59973, 95262, 25695, 145520, 8968, 28690, 240122, 235881, 71202, 47312, 92814,
    60112, 217215, 85377, 1671, 91473, 283453, 103111, 52712, 45957, 123107, 26095, 207981,
    151126, 1407, 230683, 74818, 21257, 52722, 52830, 141282, 123142, 9518, 102604, 145551, 79336,
    26327, 116324, 47715, 80562, 171872, 41243, 38820, 23201, 76007, 173776, 246193, 83426, 1705,
    101707, 218662, 265274, 166145, 198882, 91227, 274194, 86228, 301208, 2413, 260671, 219374,
    129344, 257624, 46069, 212591, 189340, 40214, 208175, 154070, 40226, 171890, 45910, 30239,
    82000, 212133, 185743, 168862, 123987, 102353, 131146, 261625, 138489, 199150, 77426, 189882,
    217226, 259297, 129839, 2170, 188297, 2206, 61043, 136252, 237586, 77512, 206071, 29024,
    61510, 116268, 11819, 249619, 10600, 179078, 246251, 71942, 22460, 10241, 54593, 54619,
    217158, 112100, 29716, 141406, 299149, 214431, 213573, 138597, 185156, 86425, 232220, 23428,
    32044, 277945, 240932, 116585, 86475, 240147, 169397, 265415, 97232, 206119, 86610, 211940,
    260786, 27907, 224951, 259682, 249892, 246398, 138844, 80035, 61806, 12683, 163760, 208370,
    194399, 206692, 175835, 62952, 248564, 77778, 12889, 49126, 54141, 54220, 21342, 131276,
    248339, 82482, 50969, 222387, 194107, 136330, 122572, 29742, 224571, 37363, 251909, 72027,
    167226, 212616, 11437, 214348, 184961, 75495, 34161, 12094, 111501, 29780, 172100, 103268,
    40828, 50098, 117316, 274226, 4274, 168417, 62643, 12512, 158694, 11490, 21621, 164013,
    154152, 147288, 112606, 146519, 151770, 76347, 263237, 2919, 158478, 55544, 87130, 22888,
    14019, 232540, 29401, 101050, 190778, 208245, 120846, 22933, 103061, 93827, 208668, 188425,
    83970, 135385, 1718, 4809, 151544, 212575, 155228, 138555, 219721, 13087, 63107, 169573,
    217318, 163625, 86059, 119058, 107834, 119227, 213598, 278140, 62298, 63259, 72824, 77303,
    63360, 207328, 48163, 206653, 136844, 96640, 152475, 236982, 104862, 40937, 175361, 219490,
    22806, 86066, 104206, 147273, 141655, 78246, 224988, 249297, 63016, 135496, 291885, 300459,
    141729, 282562, 214607, 225158, 64279, 158961, 205157, 254131, 266772, 175934, 278223, 105690,
    191561, 232648, 139406, 81275, 81295, 206224, 242403, 198115, 220058, 108201, 290173, 143908,
    216567, 191723, 98568, 296552, 42360, 228460, 253870, 159760, 301216, 156574, 301243, 132802,
    15011, 24043, 301261, 301264, 256963, 301281, 301310, 137547, 106380, 301325, 42562, 109282,
    301343, 42619, 125466, 164479, 5910, 301356, 289254, 207249, 257476, 173548, 98896, 106562,
    249662, 299210, 191988, 82350, 248430, 299949, 301362, 265885, 190151, 278553, 278574, 267402,
    262392, 252003, 281036, 301378, 123324, 183865, 300349, 177451, 276979, 300525, 277020,
    278597, 195472, 260592, 73903, 278655, 296584, 161431, 213221, 44005, 161472, 238774, 205576,
    89445, 278693, 184980, 201973, 259428, 149528, 149580, 265168, 149632, 300966, 17511, 155936]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [301394, 288382, 134605, 277622, 296823, 177783, 301412, 36079, 202053, 177830, 174550, 90137,
    255676, 301436, 46767, 217429, 278760, 260919, 278774, 251312, 197409, 278799, 210317, 164962,
    177945, 149906, 301447, 17762, 157377, 270513, 236774, 277909, 301462, 50648, 58071, 301476,
    234257, 278815, 38360, 253078, 138122, 115046, 101231, 288260, 128797, 253359, 301499, 189652,
    171331, 278880, 99096, 58306, 165112, 211697, 171420, 18294, 58375, 278966, 127471, 68911,
    167837, 243606, 247533, 296612, 213290, 181421, 259128, 38531, 300390, 127606, 162456, 184317,
    115434, 267880, 19328, 301518, 279056, 301534, 301546, 150378, 270902, 256843, 227895, 301559,
    210934, 234704, 99935, 286007, 107236, 293887, 301578, 292730, 157457, 173639, 228801, 294487,
    301598, 69635, 271706, 228040, 293940, 156317, 211034, 119767, 58860, 58872, 19984, 211130,
    150780]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [240037, 25286, 20098, 20121, 69955, 20188, 49821, 25344, 32693, 198478, 8367, 51792, 69989,
    192660, 222, 118529, 95479, 25587, 20310, 142196, 70256, 198538, 45706, 120419, 184939, 92689,
    20757, 185657, 70344, 70147, 32328, 228168, 20537, 95122, 51889, 25446, 92332, 8712, 48359,
    244407, 218168, 261500, 59286, 28851, 36414, 129607, 25384, 185607, 174821, 70241, 32313,
    79669, 49480, 59275, 36715, 59124, 92402, 95966, 287524, 204119, 76155, 10004, 110349, 219285,
    470, 21659, 96193, 39694, 92711, 48526, 20883, 197467, 79237, 436, 157557, 116773, 30008,
    85510, 131117, 85371, 91173, 9523, 52597, 48464, 110384, 52492, 85356, 1553, 60265, 100487,
    168960, 151521, 72773, 45821, 52426, 39804, 76850, 32478, 71729, 10075, 29165, 142244, 189277,
    32005, 53443, 190591, 274221, 41227, 244446, 118993, 53612, 285909, 34073, 11293, 23216,
    36902, 191253, 265564, 124259, 131608, 158003, 83694, 147246, 122177, 236997, 27616, 122193,
    249857, 22081, 55577, 97698, 22115, 87390, 151093, 77811, 224119, 120071, 38888, 3112, 145686,
    61154, 263452, 198079, 32503, 35681, 93025, 208124, 146716, 173822, 145735, 198936, 11651,
    145810, 261634, 276718, 76265, 10617, 263191, 10218, 166704, 33759, 37328, 152213, 95350,
    163408, 104728, 163845, 12027, 111443, 158520, 237098, 214330, 37397, 167209, 109592, 41281,
    93660, 208501, 34206, 131848, 72791, 32091, 49012, 232490, 279306, 26931, 246285, 158099,
    246296, 154414, 266289, 97517, 199697, 87069, 147260, 112469, 46454, 86694, 245638, 37714,
    61821, 22857, 37108, 224961, 116727, 86761, 141680, 77344, 51065, 179210, 32108, 81178,
    182338, 105467, 37769, 147418, 112026, 46507, 55630, 213391, 5109, 3014, 232365, 112034,
    208633, 46517, 12943, 203323, 261378, 132222, 291454, 279321, 225217, 296509, 244844, 208863,
    188987, 200247, 5519, 152882, 23845, 264139, 300301, 106232, 176381, 94290, 289232, 170061,
    256985, 271956, 65909, 266948, 173171, 167626, 140698, 296560, 209942, 300362, 73913, 130878,
    198378, 44558, 188800, 153617, 121182, 251287, 270401, 267595, 202162, 114896, 301607, 301624,
    204023, 44806, 301636, 259389, 141111, 293700, 262885, 212898, 297449, 107107, 234653, 301650,
    101540, 263103]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [204284, 58959, 69932, 91129, 76681, 157, 8289, 211151, 189006, 70033, 52052, 28403, 150787,
    35204, 25611, 80393, 27264, 109794, 51712, 70167, 142166, 92380, 198753, 8555, 70378, 1106,
    168131, 192685, 39389, 27403, 9707, 52450, 230457, 54470, 120471, 11386, 41384, 36456, 82244,
    21284, 168344, 46215, 9109, 28621, 91515, 216291, 143110, 77882, 104565, 53532, 26628, 289884,
    118715, 191445, 137946, 173988, 254025, 237110, 13178, 185911, 30384, 211308, 72228, 248395,
    229645, 14162, 293048, 242390, 301675, 189487, 265908, 217630, 222837, 217919, 216185, 227874]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 49436, 25507, 69932, 8373, 32740, 58964, 8841, 76943, 168018, 135296, 207889, 86, 213927,
    51712, 92337, 70533, 80254, 36382, 147, 20464, 8555, 39560, 107523, 230457, 71853, 211151,
    9707, 27531, 28909, 232031, 41384, 22918, 39745, 27403, 208110, 27570, 145451, 32794, 168344,
    35240, 36193, 252117, 91386, 21723, 216291, 146155, 219611, 141511, 23343, 137946, 13178,
    2471, 30384, 146561, 132042, 13682, 11616, 193724, 34738, 68389, 119595]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [36304, 204284, 58959, 8373, 198508, 316, 76681, 147, 69946, 70033, 70167, 80393, 52052, 35525,
    135296, 129780, 154337, 192687, 70282, 9310, 1106, 228178, 237447, 36456, 76698, 52356, 59765,
    70925, 110311, 82244, 21284, 168344, 288244, 259141, 288692, 261590, 289884, 11320, 118715,
    137946, 13178, 221617, 72228, 248395, 103496, 158136, 100708, 189487, 265908, 217630, 16820,
    270391, 217915, 227874]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [36304, 3, 204284, 8373, 316, 76681, 135296, 58959, 150797, 92337, 69946, 147, 70282, 70378,
    85392, 192687, 70167, 1106, 54470, 27679, 232031, 122082, 207419, 11320, 208461, 23343,
    138566, 211386, 183891, 218079, 217630]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 69955, 58964, 49821, 154041, 20188, 150797, 86, 8367, 32693, 20464, 219203, 213927, 192660,
    51681, 92332, 8373, 184939, 25556, 20389, 92337, 8768, 237, 222, 20537, 51889, 36382, 8863,
    51792, 211151, 70861, 32748, 135296, 118543, 70533, 20486, 80474, 8415, 50754, 218543, 9818,
    70147, 59124, 21659, 70564, 276700, 74592, 92402, 20883, 95966, 181849, 91173, 9523, 142677,
    32794, 231432, 45821, 52597, 145451, 131117, 3112, 1553, 76850, 156450, 10075, 237579, 154842,
    168086, 198936, 205053, 157557, 39745, 1412, 59765, 48497, 198773, 82462, 120071, 96075,
    252117, 21723, 29165, 216291, 144604, 75223, 100644, 274221, 122082, 261634, 163378, 50858,
    146882, 214330, 158003, 41281, 72779, 287108, 241743, 236997, 46454, 199720, 122193, 219532,
    111974, 86761, 22081, 22918, 81178, 11616, 83965, 100406, 52801, 71678, 165698, 1302, 39560,
    35647, 52492, 118167, 71729, 248774, 91386, 146716, 179007, 83465, 102050, 263180, 189208,
    79894, 217250, 146155, 219611, 141511, 23343, 62087, 158520, 83595, 13146, 234969, 138615,
    12054, 245444, 116569, 180954, 214442, 93140, 208521, 12183, 72791, 53899, 193359, 63470,
    33917, 185953, 158099, 152523, 147260, 112465, 158136, 37714, 249857, 22857, 116727, 141694,
    179210, 146561, 55562, 71620, 235614, 73048, 46507, 213391, 232365, 117450, 4685, 64074,
    252556, 296509, 301682, 208863, 188987, 188574, 193570, 300505, 23880, 65360, 301696, 30969,
    292607, 252844, 193891, 166312, 225827, 280777, 98894, 101871, 266948, 66044, 203789, 301725,
    89302, 218079, 280138, 264777, 177742, 212019, 166398, 171067, 153617, 282250, 280059, 270401,
    68389, 114896, 44806, 119595, 121239, 301743, 301746]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [49436, 25507, 25344, 69932, 25424, 75, 118145, 192685, 70344, 8841, 49480, 48359, 69989, 92711,
    8163, 207889, 92689, 79669, 79237, 48387, 96193, 157599, 76155, 197467, 9442, 147, 142196,
    59275, 137145, 28909, 189277, 8555, 470, 8712, 27570, 110384, 9707, 60265, 104550, 168918,
    154874, 155144, 32005, 232031, 54885, 41384, 151093, 48464, 21399, 48526, 120645, 208124,
    173822, 145735, 10853, 131286, 124259, 131608, 116971, 72000, 104728, 2471, 34206, 158319,
    32077, 37459, 49012, 26931, 86694, 61821, 224961, 97698, 55593, 37769, 112026, 46517, 261378,
    225217, 244844, 176381, 301775, 94290, 65802, 170061, 193724, 191929, 300425, 266990, 294674,
    73913, 226879, 279825, 253041, 267595, 204023, 293700]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [49436, 75783, 25257, 25424, 25507, 75, 47097, 27291, 332, 109795, 207889, 142196, 52108, 25787,
    92689, 69989, 8712, 48359, 33209, 74566, 96193, 92711, 826, 157599, 8163, 51909, 39779,
    203405, 197467, 9442, 28909, 151158, 80403, 79237, 120366, 59830, 85510, 76867, 52144, 60874,
    168918, 169281, 54885, 70011, 147, 8555, 470, 151093, 206342, 30008, 39614, 48526, 76949,
    208124, 10853, 86133, 155144, 10100, 174874, 208067, 37239, 248598, 265560, 124259, 129988,
    277296, 158319, 37459, 191405, 123253, 87045, 263819, 249946, 86694, 256955, 104886, 208339,
    72353, 152679, 101851, 301775, 170061, 191929, 294674, 215667, 156012]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [204284, 25257, 25787, 20098, 224056, 25587, 316, 198538, 49480, 59286, 109795, 10004, 92689,
    70282, 237447, 75931, 85392, 228168, 48359, 185657, 33207, 123794, 203405, 137145, 45706,
    51909, 79237, 436, 59275, 197467, 82786, 28851, 59830, 96193, 20977, 92711, 60265, 100489,
    41227, 85510, 1489, 189277, 208124, 173822, 266404, 157807, 207419, 265560, 163845, 37397,
    54839, 211386, 32077, 179112, 49012, 137967, 63905, 26931, 143492, 111909, 97769, 132160,
    244844, 191568, 5519, 176381, 257972, 148255, 287680, 301775, 279825, 301787, 121182, 251287]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [25257, 75783, 207114, 20098, 25424, 316, 25507, 75, 141175, 224056, 74566, 198538, 332, 109795,
    70282, 45760, 59286, 275729, 52117, 85392, 25787, 48359, 33207, 123794, 75931, 219253, 51909,
    39779, 203405, 157599, 76155, 9442, 8163, 120366, 59830, 60874, 266404, 41227, 47459, 248598,
    86694, 82786, 206342, 222673, 48464, 151158, 174874, 157643, 157807, 208067, 37239, 54885,
    87233, 137967, 12658, 256955, 112627, 152662, 278162, 30946, 240652, 297840, 153007, 287680,
    301795, 95034, 301787, 215667, 301607, 156056, 38343, 293700]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [36304, 3, 204284, 115822, 20098, 129780, 316, 8367, 69955, 95479, 8373, 58959, 25787, 80393,
    28851, 185657, 49821, 135296, 51792, 207114, 76681, 192687, 192660, 69946, 70282, 25556,
    197467, 85392, 184939, 198538, 70167, 231902, 91173, 60265, 10004, 1106, 85371, 213081,
    266404, 204174, 41227, 9310, 96193, 39694, 85356, 26355, 21284, 3112, 10430, 244446, 208154,
    207419, 71880, 214203, 301000, 265560, 11320, 142269, 163845, 138566, 118746, 86409, 230955,
    163857, 91459, 93660, 86521, 208653, 211386, 2642, 13886, 252739, 236997, 158136, 245638,
    249857, 251055, 288868, 183891, 190909, 283394, 209942, 89406, 130203, 270391, 188808, 121182]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [32693, 95122, 120419, 29081, 49480, 36456, 21659, 110349, 76265, 191445, 111483, 211258, 54868,
    83694, 183880, 167624, 296574, 16820, 57382]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [58964, 20188, 32693, 150797, 8415, 29081, 92337, 49480, 59830, 118167, 276700, 122082, 54470,
    47459, 83694, 183880, 140698]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [29081, 92337, 120316, 214127, 120419, 276700, 49496, 39676, 59830, 71684, 1302, 118167, 228269,
    217250, 47459, 111483, 211258, 54868, 83694, 209882, 16820, 57382, 263601]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [231876, 29081, 92337, 188997, 51889, 39346, 276700, 20180, 214127, 8415, 48350, 39676, 59830,
    71684, 144176, 118167, 151082, 122082, 217250, 47459, 211258, 124679, 57382, 157277]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [3, 75783, 20098, 25257, 207114, 154041, 86, 20180, 316, 8367, 332, 183660, 8373, 118527, 20369,
    20464, 20389, 258820, 25787, 222, 185607, 25556, 275729, 109795, 59286, 48359, 135296, 52117,
    185657, 213927, 48350, 92337, 50754, 224056, 70282, 45760, 198538, 32748, 75931, 85392, 10028,
    237447, 70533, 70980, 123794, 214127, 8415, 51889, 20494, 188997, 59275, 203405, 74592, 51909,
    82786, 33207, 70564, 145500, 76155, 276700, 436, 59124, 52129, 157557, 71063, 168278, 48464,
    71684, 181881, 181849, 217250, 91173, 92402, 59830, 222673, 75998, 20977, 145451, 85371,
    211213, 21284, 22164, 21552, 10806, 109558, 10075, 237579, 154842, 144604, 100489, 41227,
    244446, 122082, 157643, 47459, 248598, 146882, 111946, 249857, 208633, 39745, 52801, 27560,
    59765, 48497, 92450, 1527, 71678, 39560, 118167, 32794, 71729, 142244, 216291, 199036, 168086,
    1729, 179007, 11651, 266404, 204174, 175427, 32514, 157807, 208154, 207419, 208067, 37239,
    146172, 142269, 172428, 23343, 194282, 143628, 13146, 189238, 54839, 124661, 13886, 137967,
    234994, 63905, 253567, 158712, 266289, 49037, 86694, 256955, 158136, 37722, 102169, 111909,
    122201, 37740, 116727, 86761, 55529, 55562, 235614, 22081, 55577, 23678, 46507, 213391, 4658,
    41613, 278162, 260737, 152733, 165554, 208863, 98108, 250111, 30946, 301696, 292607, 42402,
    254443, 250191, 297840, 209135, 287662, 287680, 159969, 301795, 225827, 215004, 176611, 33111,
    215376, 215420, 218077, 260619, 301787, 188808, 46736, 288062, 171134, 301607, 301811, 281508,
    156056, 259389, 210342, 68501, 190294, 38343, 293700, 301743]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [36304, 204284, 115822, 69955, 231876, 28851, 129780, 76681, 184939, 58964, 150797, 197467,
    10004, 69946, 1106, 3112, 60265, 71880, 265560, 95350, 32077, 236997, 288868, 238753, 121182]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [36304, 204284, 69955, 150797, 28851, 9077, 95120, 219253, 39779, 8163, 1035, 1412, 1157,
    218543, 205053, 1845, 95350, 72735, 87233, 147260, 236997, 40362, 112627, 77728, 95034,
    157277]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [36304, 204284, 115822, 69955, 231876, 28851, 80393, 9077, 129780, 76681, 184939, 29081, 39392,
    69946, 70167, 197467, 10004, 1106, 39676, 1157, 52349, 60265, 213081, 257570, 265560, 230955,
    32077, 288868, 238753, 256235]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [36304, 69955, 129780, 231876, 28851, 9077, 8855, 76681, 198752, 119827, 168018, 39392, 39779,
    95120, 1035, 52349, 229089, 257570, 8163, 9310, 1106, 39676, 1157, 218180, 60284, 219253,
    205053, 1845, 54493, 3525, 71880, 1864, 72735, 139041, 112627, 77728, 199755, 152662, 87181,
    288868, 95034, 301826, 256235, 218151, 215765, 267650]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [3, 69883, 75783, 25257, 8163, 20188, 59006, 74566, 154041, 86, 332, 211151, 45716, 222, 237,
    198014, 20224, 20246, 8319, 198495, 150900, 185596, 115824, 118527, 25492, 20464, 59024,
    213927, 32305, 375, 20389, 141206, 70401, 463, 91156, 28449, 70112, 8415, 32748, 253910,
    168689, 280074, 8653, 184408, 33304, 231187, 92786, 136646, 36504, 116026, 59483, 723, 52117,
    51792, 198583, 85272, 94592, 21681, 85440, 157599, 52722, 71710, 110184, 203405, 145500,
    27520, 181849, 168784, 241842, 39779, 31827, 276687, 218543, 180796, 276700, 219253, 52661,
    95201, 156702, 100406, 71063, 1412, 110316, 9818, 219234, 28925, 60026, 52356, 206342, 116324,
    217215, 1157, 211205, 1671, 138169, 216255, 145612, 145551, 20977, 145451, 181881, 60382,
    47715, 151143, 141242, 52621, 151082, 28870, 826, 120366, 59830, 31720, 26087, 70908, 35263,
    60112, 230683, 75280, 144627, 203541, 122314, 53572, 1071, 168086, 138391, 80588, 60560, 4809,
    46020, 120668, 116817, 26183, 83480, 158196, 85761, 22334, 50058, 77098, 232014, 54327,
    156910, 116855, 116411, 40071, 71830, 274244, 48757, 175427, 205053, 53502, 61426, 174874,
    208067, 53034, 182261, 50858, 142677, 248774, 301026, 218679, 271213, 21723, 108824, 60863,
    185084, 218746, 77198, 100644, 40008, 204979, 22283, 21816, 158172, 22318, 151955, 53262,
    223909, 248243, 245109, 180414, 121442, 224733, 10125, 261634, 1845, 248598, 185354, 146882,
    158013, 184563, 265403, 54943, 87233, 96479, 287108, 63360, 21984, 4230, 194344, 191405,
    249792, 96664, 175680, 105309, 117385, 12471, 301841, 168417, 4368, 80010, 147288, 40362,
    112557, 246398, 122201, 76339, 112640, 241991, 13580, 77728, 208234, 141680, 147706, 77771,
    111231, 55562, 62939, 73048, 152662, 152675, 49126, 11616, 118388, 25942, 172141, 240203,
    76264, 146155, 129418, 11320, 218234, 172432, 138597, 13146, 276730, 29771, 129988, 71567,
    97168, 48902, 48917, 208521, 13840, 123184, 122147, 213702, 152354, 237544, 235002, 136844,
    138755, 124507, 40883, 72961, 121785, 123253, 83288, 175798, 12575, 11490, 12620, 152523,
    158712, 49037, 147218, 86066, 11516, 175816, 147277, 256955, 203441, 104902, 139041, 223425,
    294141, 48698, 208617, 87130, 4542, 287537, 175835, 91750, 213391, 208402, 54220, 54236,
    249297, 144604, 138519, 155144, 53022, 2413, 112100, 232372, 219611, 122559, 219721, 54723,
    296894, 80676, 212616, 62157, 245125, 180954, 129174, 86051, 158030, 239485, 244010, 163875,
    55944, 75526, 236594, 2659, 131858, 119900, 50995, 206653, 143655, 236971, 237681, 26975,
    40968, 105374, 108060, 263237, 132012, 83886, 235614, 101050, 188429, 159057, 139348, 301860,
    14279, 87724, 225329, 223633, 78308, 189998, 172679, 98108, 30849, 81295, 261841, 14468,
    301878, 296514, 254314, 5583, 98361, 301901, 300505, 191723, 237416, 301914, 209085, 139571,
    256473, 240652, 30971, 236296, 42360, 301928, 275767, 225745, 292607, 301948, 253870, 188616,
    254426, 23997, 65605, 174756, 301959, 106329, 132796, 256144, 15007, 194671, 252844, 24037,
    65694, 132846, 159809, 203727, 209162, 91893, 209189, 222602, 231598, 203746, 65824, 297020,
    166312, 301969, 206863, 228484, 301994, 148390, 132980, 302004, 15182, 292743, 164479, 174208,
    191977, 98894, 101871, 217597, 203774, 88145, 266990, 218329, 137028, 170278, 216610, 302028,
    135540, 226127, 302046, 250439, 300759, 238217, 262137, 209452, 226187, 252160, 274706, 43038,
    233433, 267244, 301166, 266446, 258951, 302062, 215275, 117568, 218336, 233561]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [275815, 217747, 220437, 218364, 160536, 153132, 211498, 66900, 258158, 177264, 177289, 220587,
    223538, 262268, 276924, 223044, 177298, 113464, 250831, 175042, 302072, 302094, 302098,
    302118, 275106, 212357, 240879, 170688, 43959, 252930, 113554, 247086, 275156, 293447, 265859,
    209839, 238639, 67471, 126485, 67478, 67503, 133938, 161085, 67561, 215376, 144939, 255068,
    215420, 276979, 251167, 277020, 277053, 67810, 302140, 82708, 7355, 161431, 277075, 277094,
    277187, 210121, 179813, 277242, 229991, 161632, 302155, 281206, 289585, 81637, 256815, 260254,
    130743, 266498, 277258, 154295, 212019, 247392, 68309, 149720, 262654, 177783, 174526, 277896,
    260274, 277294, 187862, 130752, 258473, 261460, 291242, 179894, 278774, 79784, 28228, 277460,
    156056, 119577, 302164, 119595, 68501, 31366, 31379, 68563, 190294, 171178, 234259, 301739,
    130314, 177993]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [35099, 75, 25424, 47097, 82189, 115800, 217033, 33422, 141175, 207889, 143012, 27291, 351,
    184416, 35525, 20369, 31736, 25507, 102641, 45760, 91173, 235684, 25801, 35142, 429, 70533,
    20486, 153991, 92983, 204292, 71017, 207704, 178932, 36382, 51889, 28503, 9442, 25415, 25914,
    28690, 206503, 74592, 82779, 9523, 93336, 85392, 59124, 198698, 249766, 145435, 35965, 92337,
    21659, 102353, 165698, 204588, 45817, 244785, 52860, 39689, 123107, 76949, 1626, 1705, 206058,
    74771, 218556, 219374, 217250, 47459, 157557, 39745, 52801, 59765, 48497, 145520, 1302, 35647,
    102739, 91386, 61177, 198882, 189882, 154874, 217226, 122497, 61043, 136313, 186011, 151544,
    29024, 29599, 116587, 54885, 86503, 232147, 97232, 147618, 249437, 63502, 14005, 224942,
    12658, 249892, 282857, 146561, 54133, 218268, 117454, 3080, 95262, 47286, 198773, 47439,
    39560, 82462, 52492, 120071, 32794, 84924, 154842, 248339, 183694, 47749, 2206, 122082, 46301,
    37239, 301000, 287176, 36794, 103157, 100841, 194295, 12054, 277296, 169362, 111501, 199631,
    63187, 158319, 48171, 96575, 152391, 274226, 137967, 158429, 63470, 141644, 21603, 155311,
    295600, 107741, 219490, 235583, 211942, 26957, 151696, 22806, 147250, 259682, 236997, 152553,
    46450, 154185, 112627, 146519, 138844, 4507, 179208, 136277, 14019, 13701, 252538, 175612,
    219822, 175959, 84233, 297925, 197137, 173603, 164372, 15015, 256963, 132863, 137566, 159898,
    285277, 183810, 42619, 5846, 225827, 106469, 302182, 144802, 182710, 215354, 134004, 174436,
    252013, 281420, 300525, 299705, 283203, 219130, 76519, 293570, 294552, 149580, 255419, 256424,
    277622, 296823, 24768, 171067, 227165, 264873, 260919, 38360]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [217016, 35119, 74525, 58964, 184939, 69955, 49821, 219203, 32693, 25787, 70136, 48320, 8712,
    109795, 189169, 168021, 198575, 52108, 28909, 84766, 27711, 36645, 141282, 26423, 35163,
    51905, 203355, 33209, 76867, 80474, 189017, 130782, 31745, 8555, 123142, 9518, 9246, 157620,
    197467, 32933, 3490, 276718, 41281, 70011, 147, 20958, 80403, 155084, 52689, 92814, 8934,
    234902, 1553, 83426, 199150, 91227, 179007, 75345, 271713, 258776, 21904, 155228, 277945,
    184961, 93140, 208299, 12183, 199115, 40812, 12516, 87045, 12687, 72353, 4563, 105467, 93827,
    208638, 199438, 203666, 164298, 302203, 302216, 258963, 44537, 263133, 121271]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [217016, 184939, 35556, 20168, 58964, 69955, 138005, 277657, 193436, 48397, 145148, 198575,
    189169, 27711, 35163, 32693, 168021, 31745, 198529, 8843, 36645, 76867, 80474, 129091, 26423,
    70011, 48320, 32755, 33209, 252461, 32841, 20958, 80403, 52108, 96036, 52426, 33613, 204595,
    151335, 146110, 276718, 163378, 260769, 155228, 41281, 158076, 52689, 93407, 8934, 218180,
    154817, 271713, 199190, 229279, 258776, 121726, 63088, 228971, 184863, 97206, 182169, 208299,
    12183, 199115, 97363, 105276, 249820, 4996, 246133, 120585, 298634, 112497, 138813, 112610,
    37741, 96762, 199438, 301047, 232709, 278269, 164298, 232995, 23941, 252816, 154239, 277033,
    252309, 220776, 17434, 301074, 44537, 263133, 114808, 177830, 134653, 121271]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [74525, 35119, 20098, 207114, 58964, 224056, 184939, 69955, 8367, 316, 84766, 79666, 25787,
    70136, 82786, 25556, 8689, 48350, 9077, 70564, 109795, 198575, 9345, 231978, 28911, 119827,
    51909, 203355, 80474, 189017, 129091, 26423, 35163, 123142, 9518, 35280, 46243, 237579,
    199150, 3490, 199438, 70282, 1253, 92814, 218180, 83426, 91227, 179007, 60935, 147443, 130782,
    138615, 41281, 169397, 111946, 61806, 81178, 46507, 93827, 30946, 302203, 250191, 252816,
    153007, 106380, 301795, 262392, 95034, 301787, 127220, 142788, 38343]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [40, 74525, 109795, 207114, 224056, 316, 38859, 79666, 145148, 48350, 25787, 896, 168021,
    214127, 82786, 70564, 119827, 28316, 198575, 230877, 231978, 189017, 28911, 252461, 51810,
    31745, 95120, 51909, 32755, 76867, 70282, 181803, 9518, 27711, 45957, 36645, 33613, 46243,
    54493, 9246, 36485, 35280, 96099, 60935, 199190, 32841, 258776, 63088, 138615, 124661, 228971,
    204860, 182169, 55042, 40812, 165873, 278111, 144561, 63616, 83889, 232709, 301795, 298399,
    251958, 299431, 277033, 7364, 220776, 241501, 289572, 127220, 115024, 68583, 121271]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [94129, 47950, 207114, 69917, 75, 115800, 47097, 35556, 207889, 165446, 141175, 204292, 189169,
    184416, 35142, 28501, 287, 38859, 35134, 48320, 76708, 79666, 51810, 109883, 25507, 168021,
    70225, 193436, 230877, 39228, 82779, 28316, 81950, 429, 442, 70533, 31736, 198575, 20671,
    52108, 39500, 214152, 181803, 82886, 48350, 75135, 118940, 751, 157509, 240913, 82205, 198529,
    145148, 32755, 915, 74592, 198698, 896, 59801, 92433, 249766, 9824, 70623, 129091, 20958,
    9523, 8934, 27711, 131110, 36645, 76867, 145435, 31745, 95120, 155084, 9246, 48497, 47409,
    39689, 35891, 92337, 21659, 244785, 96036, 39560, 1192, 218180, 76949, 33613, 142532, 141477,
    54495, 232145, 45817, 192712, 27570, 1626, 46243, 109558, 151367, 83419, 61177, 138277,
    173832, 123454, 208033, 286532, 129889, 152013, 53385, 47749, 53462, 136313, 116416, 74771,
    32841, 260769, 116587, 104758, 199115, 40812, 105276, 14005, 203645, 298634, 76059, 121814,
    207206, 13637, 146561, 54133, 13701, 71636, 27679, 52689, 163275, 52844, 52860, 35647, 116366,
    26442, 131277, 168918, 217226, 2066, 11055, 124077, 207092, 86193, 284791, 206740, 206408,
    212122, 240991, 206757, 37223, 231467, 218556, 199190, 229279, 39941, 258776, 301000, 63088,
    13090, 182114, 228971, 109596, 54885, 258872, 35713, 97206, 199631, 62252, 3875, 179140,
    249820, 165550, 165873, 83773, 119931, 141644, 147618, 152434, 179155, 144561, 235583, 246133,
    249437, 211940, 120585, 26957, 120608, 296872, 12658, 93764, 96701, 147250, 33015, 154185,
    104893, 183770, 112497, 138813, 112562, 112610, 112627, 46470, 146519, 174737, 223630, 147306,
    208339, 96762, 103027, 4460, 277929, 4507, 72325, 179208, 87113, 136277, 12854, 146613, 95401,
    252538, 54206, 117454, 199438, 87634, 299668, 179358, 278269, 301090, 302226, 301115, 297925,
    232995, 148220, 254474, 164372, 250191, 252816, 98719, 200592, 254537, 154239, 137566, 153046,
    106438, 160002, 298399, 106469, 251958, 214996, 174283, 170297, 197786, 66493, 248977, 117696,
    149162, 252679, 299431, 170794, 251068, 215427, 300897, 277609, 277033, 299705, 252309,
    283203, 119439, 220776, 76519, 241222, 302253, 204518, 153476, 17434, 247341, 121140, 44537,
    24768, 302257]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [35099, 217016, 184939, 20168, 20369, 207696, 25424, 48397, 20551, 92698, 178932, 32693, 33422,
    351, 28404, 51889, 91173, 48534, 20486, 70011, 143012, 80403, 52492, 150971, 198861, 258729,
    92983, 33209, 204595, 120339, 151335, 158076, 224942, 59765, 232067, 31798, 165698, 1548,
    52426, 123107, 224213, 222188, 248339, 122497, 122082, 61043, 186011, 184863, 3748, 48171,
    96575, 152391, 147602, 152450, 236997, 249892, 242234, 124546, 238026, 197137, 256963, 114808]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [40, 58951, 20168, 365, 74589, 70009, 26309, 92983, 52134, 25333, 171792, 217035, 51723, 32720,
    51843, 189805, 20196, 25786, 28404, 27375, 118552, 245086, 70981, 80403, 290290, 33290,
    269131, 277657, 240073, 232067, 110202, 204595, 198861, 198926, 228383, 158076, 35274, 104156,
    71072, 1548, 76113, 218207, 144176, 76969, 192771, 60504, 22256, 196392, 189218, 296849,
    186011, 189918, 157976, 3748, 93695, 239491, 218141, 287198, 147602, 184096, 207425, 152450,
    147360, 111987, 252144, 302278, 291463, 225841, 73549, 215079, 250922, 94995, 249372, 140782,
    140905, 201850]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [81876, 35099, 40, 20369, 224056, 74589, 178932, 58951, 217033, 91173, 32242, 70011, 82786,
    290290, 70564, 277655, 27375, 33290, 198926, 224119, 151335, 91386, 96099, 55042, 40828,
    32537, 152391, 240590, 175959, 302278, 65291]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [81876, 40, 58951, 20369, 51736, 224056, 74589, 70011, 32242, 25333, 27375, 189805, 171792,
    51681, 178932, 85088, 207125, 277655, 82786, 33290, 60006, 141194, 214127, 104156, 258, 47312,
    39745, 71072, 1548, 144176, 8975, 95273, 130480, 3185, 85726, 196392, 206992, 163909, 40828,
    239491, 147602, 152450, 147360, 111987, 146652, 175612, 214240, 252144, 302278, 200192,
    291463, 24111, 215075, 250922]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [35099, 35119, 207114, 74525, 20098, 82189, 33422, 115792, 224056, 141175, 70136, 197992, 20369,
    35911, 8373, 143012, 102641, 39392, 35142, 109795, 751, 45760, 9077, 25787, 198575, 48350,
    178932, 8689, 230877, 351, 59286, 91173, 25914, 316, 82786, 25556, 79666, 207704, 59864,
    70564, 119827, 214127, 51889, 231978, 198752, 36374, 237447, 25415, 70533, 52129, 32755,
    189017, 51909, 70282, 59124, 93336, 28911, 85392, 83016, 129091, 95120, 74592, 188997, 48501,
    25695, 75998, 218180, 21552, 207981, 35965, 154842, 92337, 198698, 9518, 1253, 168278, 71072,
    71088, 71684, 35891, 85385, 45957, 123107, 46243, 109558, 91386, 237579, 199150, 189882,
    147443, 204174, 244446, 74771, 54493, 217250, 47459, 151544, 104893, 13701, 278162, 157557,
    39745, 22154, 205887, 47286, 59765, 198773, 166508, 165698, 47439, 52492, 35280, 10806,
    102042, 101707, 296488, 91227, 179007, 96099, 60935, 208130, 47749, 116416, 231467, 219374,
    3525, 37239, 186011, 1864, 138615, 167226, 124661, 41718, 40297, 129400, 152391, 274226,
    152414, 278111, 63905, 107986, 291864, 235583, 249437, 22806, 14005, 203645, 260502, 175741,
    259682, 193701, 172601, 232282, 22042, 102169, 111946, 112627, 146519, 120807, 232540, 29401,
    146613, 55592, 54141, 93827, 252530, 41613, 175612, 83889, 199438, 175961, 169747, 250111,
    143908, 98568, 249636, 254443, 42486, 292694, 250191, 156574, 252816, 15015, 153007, 287662,
    301281, 106380, 254537, 65728, 301795, 215004, 33111, 174436, 95034, 296584, 76519, 301787,
    292357, 256315, 188808, 171067, 260330, 260919, 301607, 301811, 127220, 210342, 84711, 142788]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [81876, 40, 75, 217033, 181803, 275729, 436, 9345, 203355, 35163, 108883, 145520, 91473, 206503,
    1705, 259297, 199575, 169397, 165550, 179208, 146561, 248564, 77778, 46507, 30946, 214937]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [81876, 40, 27318, 75, 25536, 181803, 85088, 74589, 25507, 25424, 217033, 76867, 896, 32242,
    33290, 52860, 33613, 173500, 182169, 40812, 165550, 146561, 14373, 250128, 251958]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [81876, 75, 85088, 25536, 181803, 153999, 275729, 74589, 70980, 75931, 92698, 258820, 203355,
    436, 108883, 9129, 91397, 1978, 35163, 33290, 60006, 80264, 48464, 91473, 100376, 9345, 1705,
    199036, 1729, 173500, 100489, 259297, 199575, 252739, 109497, 61806, 248564, 22933, 46507,
    87786, 30946, 250128, 223183, 207866, 287697, 168547]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [81876, 40, 27318, 75, 25536, 181803, 189805, 275729, 85088, 74589, 25507, 49549, 258820, 32242,
    27375, 76867, 896, 33290, 80264, 9129, 91473, 60141, 33613, 1978, 182169, 40812, 151635,
    14373, 250128, 168547]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [81876, 35099, 40, 27318, 207114, 85088, 224056, 141175, 75, 287, 20369, 58951, 109795, 189805,
    181803, 230877, 47097, 178932, 204292, 20098, 74589, 277655, 184416, 32242, 82786, 45760,
    76867, 70564, 25507, 79666, 27375, 70326, 92337, 33613, 896, 33290, 35891, 60141, 35280,
    10806, 46243, 60006, 71072, 39899, 52860, 1192, 131110, 36645, 218246, 109558, 146716, 173500,
    143779, 96099, 208130, 271291, 258872, 41718, 138669, 55037, 55042, 117162, 40812, 40828,
    40297, 151635, 208309, 199341, 144561, 240590, 111170, 199755, 146561, 13701, 54206, 175612,
    218586, 179358, 182390, 252563, 218841, 65291, 5735, 250128, 24111, 251958, 215004]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [25424, 115800, 207889, 217033, 49549, 91173, 25415, 145148, 9518, 47439, 93336, 91386, 237579,
    198926, 104758, 87634, 291756]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [207889, 49549, 109883, 442, 145148, 104156, 9523, 59801, 131277, 199232, 104758, 158659,
    180978, 207425, 299670, 139390, 200192, 302236, 291756]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [25536, 49549, 91173, 52129, 70533, 173658, 93336, 115792, 237447, 25415, 59286, 9518, 80264,
    74818, 47439, 82244, 21552, 91386, 237579, 154842, 72111, 180978, 139390, 214937]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [49549, 91173, 74792, 109883, 237447, 93336, 396, 9518, 80264, 47439, 82462, 21552, 76889,
    237579, 154842, 199232, 104758, 158659, 180978, 139390, 200192, 143922, 292869]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo3.R02.PosZ
