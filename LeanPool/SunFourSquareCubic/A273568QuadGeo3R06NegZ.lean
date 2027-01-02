/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R06Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R06.NegZ
/-- Packed bitset 0 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask0 : Nat := sunMask% [
  "722affffffffb226f63222f2fffffff2f2f2ffffff322fff3333f3bbbbfbb226f2322afaf322fa32a2f236",
  "26faffffff3223f2ffffff722afffffffff666f67a222672232f72f62effffff7f2227f33737733337722f",
  "ae7a2a2efbaaaef2a226722226ffffff7677fffefffe7622fffffffff626367f62a276222b76f6b3ffffff",
  "762af37733337733b3f62662762a2a772f2a76a2227622faffffff76632ffefefeg12/b26f3e32222e322a",
  "6ff2f22effffff32222fffffff33333fffffff3a2a6e33a2feb2a26f3f2a2effffff33333ffefefe7222g1",
  "4/b2222232222b32f2f2ffffffb222a3333333333333ffffffbfaaaa33222e32e6223222f3ffffff322322",
  "fefeff7222ffffffffb226373a232332223g13/3222273373333333b3ffffff323a2bffffff3ab22332222",
  "bffffff332323fefeff7222ffffffffba26be3222fa323a2f32f22affffff32222b33333b333f3b322ffff",
  "fffff33322a32a22a33222affffff32232afefefe7f6fffffffffbfe6f63f622a3f6f2b3ff222g12/3f733",
  "73f7333ffffff7f7f7fffffff3fe6323f6722ffffff7f6b22fffefeg12/b337bfb3b3333f3b3b3ff3bffff",
  "fff33333333f333bbbbbb3737b3f3fb3b33333bb3b33f3b3333ffffffb3f3b7fffffff26affffffffb22ff",
  "f766ef6b22afb32faf2ffffff322af3773ff3b3bbf37f2ef2f22efaf3aafa32aaff322af2ffffff766ff6f",
  "efffe7f62ffffffffbff636326f22326fab32f223ffffff3263233f7333f37333f266f272fa2b336f6a32e",
  "232g13/26332fefefff23afffffffff2a636faaabafa223bf2f2g10/afbbfffffff33733fffffffaaabaf3",
  "223af6e676f222b2fffffff6677ffefefe7232ffffffffb2f6fe3232f632b6g14/3332f77f77f7bbfbff7f",
  "f6f6babafeb332fe32b2f6g12/3233f6fefefeg12/b22f7f322f22322fab32ff22fffffff22f2b333f33b3",
  "3f33326ff2f22f2a33ff2f7faf2a32ff22ffffff322f22fefffe7ag16/3b3f263b3f2b7eff66g12/3b3f33",
  "3b3f3f3f3fffbaffaa7b3faa3abf22ff7f66ffffffbb3fb3ffffffff67g10/2736bf2326bfa32bbff722g1",
  "2/bfb333bf3f33ffffffbf2f2abf233ebfa322bf2722ffffffbf232bfffffe7666g14/766667f6666f76f6",
  "66ffffff7f6667ffffff7777777666f6f6fe6e776e6e76e6667666f6ffffff76ef66fefefe7f22ffffffff",
  "b2263632222237333b32f222g12/33733f33333b323622326e2a33232a32f22a322222ffffff322322ffff",
  "fffabeffffffffb236363a3636f2363b77f777ffffff3636f333373bbbbffb76767632bf3a3f3ebaf2b633",
  "3ff632ffffff323f36ffffff7f66g15/eefeff6667f76f666ffffff766667ffffff777777766666777fff7",
  "7666e76e6fefeeeeeffffff766776fefefefaaeffffffffb26f3f32223f76677f72f23fffffff73223f3b3",
  "73f3333ff3227bfbaaabf33227f76e67f32f23fffffff322f3ffeffffff22ffffffffbaaeff3262f232fff",
  "b32f2f2ffffff3222ff333ff3f333f33f26f2322afab3a2fabaaafaf222f2ffffffbaabfafefefe72fag14",
  "/36f2ab32f2ab33f2a2ffffff3ff2f333f7b333f3bb76f6ff32faaa33f2aa32f2aa32f3a2ffffff33f3a3f",
  "fffff7e2fffffffffbf3f373f2f32be2f3b7eff3ffffffffeefffffffff3f3f333e2f323e2f3a7fff3a3fa",
  "f323e2f32ffffff3e2f33fefffff2f2ffffffffb2f6bfb22236f2aa2bbaf2f2ffffffb22223b33333b3333",
  "3f22622b22a2ab3b22ab2a2a2b22222ffffffb32b22ffffff766g11/eefe7666f67777ff76f666ffffff76",
  "666f7777f777777776666f766e6effffff76e66676666fffffff766767ffffff7332ffffffffb236f676f6",
  "f6f2f2fb72f2f2ffffff323ff33333fb3b33f37676ff323afa3f32fa33b2fff2f2f2ffffff3233f2fefefe",
  "g13/7373f37222abeeaabg12/36222b3ff33b37773bb626aa376e2a372a2f76af2ag12/77333ffefefe7f3",
  "2fffffffff6767e3272a2ffffff33ff22ffffff3232af3333333bb333323722373a3a7b323f32f262g12/3",
  "2f3f2fffefefe66g14/76e7fe767e6f76f66effffff776f6f77ff7ff7777f76666f766e6e7f666e76e66g1",
  "3/76ef6efefefe"]

/-- Packed bitset 1 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask1 : Nat := sunMask% [
  "7222ffffffffb226f63222f2fffffff2f2f2ffffff322fff3333f3bbbbfb3226f2322afaf322fa32a2f232",
  "26f2ffffff3223f2ffffff7222fffffffff666f672222672232f72f626ffffff7f2227733737733337722f",
  "26722a2efbaaae72a226722226ffffff7677fffefffe7622fffffffff626367f222276222b76f633ffffff",
  "7622f3773333773333f62662762a2a772f2a76a2227622f2ffffff76232ffefefeg12/b22f3e32222e3222",
  "6ff2f22effffff32222fffffff33333fffffff322a6e3322fe32a26f3f222effffff33333ffefefe7222g1",
  "4/32222232222b32f2f2ffffff322223333333333333ffffffbfaaaa33222e32a6223222f3ffffff322322",
  "fefeff7222ffffffffb2263732232332223g13/322227333333333333ffffff323a2bffffff32b22332222",
  "3ffffff332323fefeff7222ffffffffb2263e3222fa32322f32f22affffff32222b33333b333f3b322ffff",
  "fffff33322a32a22a33222affffff32232afefefe7f6fffffffffbf66f63f62223f6f2b3ff222g12/3f733",
  "73f7333ffffff7f7f7fffffff3fe6323f6722ffffff3f6322fffefeg12/b3373f3333333f333b3ff33ffff",
  "fff33333333f333bbbbbb333733f3fb3b33333b33b33f333333ffffff33f337fffffff22affffffffb22ff",
  "f766ef6322afb32faf2ffffff322af3333ff3333bf33f2ef2f22efaf32afa32aaff322af2ffffff766ff6f",
  "efffe7f62ffffffffbff636326f22326f2b32f223ffffff3263233f7333f37333f266f232fa2b336f6a32e",
  "232g13/26332fefefff232fffffffff22636faaabaf2223bf2f2g10/afbbfffffff33733fffffffaaabaf3",
  "223af6e676f22232fffffff6677ffefefe7232ffffffffb236f63232f63236g14/3332f77f77f7bbbbff3f",
  "f6f6babafe3332fe32b2f6g12/3233f6fefefeg12/b22f7f322f22322f2b32ff22fffffff22f23333f3333",
  "3f33322ff2f22f2a33ff2f3faf2232ff22ffffff322f22fefffe7ag16/3b3f263b3f2b7eff66g12/3b3f33",
  "3b3f3f3f3fffbaffaa3b3f2a3abf227f7f66ffffff3b3f33ffffffff23ffffffffbf2736bf2326bf232bbf",
  "f722g12/bf3333bf3f33ffffffbf2f2abf233ebfa322bf2722ffffffbf2323fffffe7666g14/766667f666",
  "6f76f666ffffff7f6667ffffff7777777666f6f6fe6e77666e76e6667666f6ffffff766f66fefefe7f22ff",
  "ffffffb2263632222233333b32f222g12/33333f333333323622322e2a33232a32f222322222ffffff3223",
  "22fffffffabeffffffffb23636323636f2363b77f777ffffff3236f3333733bbbffb767676323f3a3f363a",
  "f2b6333ff632ffffff323f36ffffff7f66g15/eefeff6667f76f666ffffff766667ffffff7777777666667",
  "77fff77666e76e6f6feeeeeffffff766776fefefefaaaffffffffb22f3f32223f76677f32f23fffffff332",
  "23f33373f3333ff32273fbaaabf33227f76e67f32f23fffffff322f3ffeffffff22ffffffffbaaeff3222f",
  "232fffb32f2f2ffffff3222ff333ff3f333f33f26f2322afa3322fabaaafaf222f2ffffffbaabfafefefe7",
  "2f2g14/32f2a332f2ab33f2a2ffffff3ff2f333f7b333f3b376f6ff32faaa33f2aa32f2a232f3a2ffffff3",
  "3f3a3ffffff7e2fffffffffbf3f373f2f323e2f3b3eff3ffffffffeefffffffff3f3f333e2f323e2f3a3ff",
  "f3a3faf323e2f32ffffff3e2f33fefffff2f2ffffffffb2f63fb22236f2222bb2f2f2ffffffb22223b3333",
  "3b33333f22622b22a2ab3322ab2a222b22222ffffffb32322ffffff766g11/eefe7666f677777f76f666ff",
  "ffff7666677777f777777776666f766e6effffff76e66676666fffffff766767ffffff7332ffffffffb236",
  "f67676f6f2f2fb32f2f2ffffff323ff33333f33333f37676ff323afa3f32fa33b2fff2f2f2ffffff3233f2",
  "fefefeg13/7373f37222abeaaabg12/36222b37f33b37373b36262a372e2a37222f36af2ag12/37333ffef",
  "efe7f32fffffffff67676323222ffffff33ff22ffffff32322f333333333333323722333a3a33323f32b26",
  "2g12/32f3f2fffefef666g14/7667fe76766f76f66effffff776f6f77ff7ff7777f76666f766e6e77666e7",
  "6e66g13/76676efefefe"]

/-- Packed bitset 2 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask2 : Nat := sunMask% [
  "g14/76g26/7g19/7fff7f7ffffff3ff7fe7g92/7g14/7f7g15/7g130/7g11/efeffff6g10/b7g22/7fffff",
  "e6ffffaeefffeg12/7fffffeg125/eg54/eg10/efffffeg11/bfbg20/77feffffffffbfef7ff37bffffff7",
  "fb3ffffbfffffffff7fbfffffffff7f77fb7ff76bfffbfbfffffffff3fbg32/effffff26g33/7f7fffffff",
  "ffef7effeffafffffffffbg22/77g10/bbg14/3fb3g14/3ffffbg14/b3fffffbg11/bg34/ebg22/bg14/bf",
  "ffffffffbfbbfabg41/efeffffffffefef7g14/b7g30/e7ff2fag15/3fag21/7feffffffffeag49/effe6f",
  "effeffefffffffff7g50/3fb3g32/7fb3g164/7fff7g39/7fff3fff7eg39/7g14/bff7f2g12/bffbg20/bf",
  "ebffbfeff2ffeg47/eefffffeeg40/efffffeeg22/eg17/efeg15/efeg34/efffeffeffffeeg17/eg32/bf",
  "ff7ff777g12/bfbfffffffff7ffff77fff7f3f7ffbg11/bg11/7g128/7f7g13/7ff77g10/b7g15/7g78/2g",
  "10/bg20/3fffffffffbffffbafffffbfafffffffffbfafffeg140/7g41/7fffff3fff7g168/7g26/7g23/e",
  "eg13/7g20/76f7g12/7ffffbg12/bfbbffffffff7f7fff7f7fffff72fbbfb3g17/3f7g20/7f7g25/3ff77g",
  "13/bfbffb7f7f7f7f6ffffffffbg38/767g13/3fff77ffffff7ff3ffbffbg16/7f7fff7bfffffeeg16/7f6",
  "g36/7fff6g25/7f7g11/eefefffeeg18/effffff"]

/-- Packed bitset 3 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask3 : Nat := sunMask% [
  "g42/7g23/7g283/efeg45/eeg29/eg125/eg54/eg16/eg13/bg32/bg15/7fffffffbfffffffff7fbffffff",
  "fff7g68/e6g99/bg15/bg115/bg14/bg68/eg74/ag23/effffffffeeg49/eg280/7g103/bffff2g38/eg11",
  "/eg47/eeffffffeg40/eg29/eg136/bfffffff77g14/bg15/7g34/7g130/7g17/7g138/bg35/bfffeg361/",
  "7g50/eeg13/7g41/bg12/bfbfffffffff7g40/7g22/7g25/3fff7g13/bfbffb7fffffffeg67/77ffffff7f",
  "ffffbg52/6g40/6g66/effffff"]

/-- Packed bitset 4 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask4 : Nat := sunMask% [
  "g14/7g47/7g18/7g107/7f7g15/7g130/7g11/eg41/7fffffe6ffffbfffffeg12/7fffffeg125/eg54/eg1",
  "6/eg13/bg32/bffffffffbg14/bg11/bg11/7g59/effffff6eg33/7g54/7g10/bg18/7g35/7g52/eg23/bg",
  "14/bg12/bfbg73/7g30/efff7fbg15/7fag21/7feg59/eg21/7g88/bg209/7fffbfff7g55/bff7f2g38/eg",
  "59/eefffffeeg40/eg29/eg72/eg30/eg32/bffffff777g12/bfbg50/7g128/7f7g16/77g27/7g78/7g67/",
  "afffeg188/bfff7g276/bg26/7fffff7fffff76ffbfb7g17/7g22/7f7g43/bfbffbff7f7fff6ffffffffbg",
  "72/bg52/eg107/effffff"]

/-- Packed bitset 5 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask5 : Nat := sunMask% [
  "g15/eg59/bg274/eg47/eeg155/eg54/eg30/bg32/bfeg13/7ffbffffbfffffffff7g11/7g14/bg11/bg34",
  "/effffffb6g51/eg12/bg34/bg15/3g17/7g26/bg11/bg58/bg24/bfbg45/efeffffffffeg18/bg53/bfag",
  "23/effffffffeeg49/effffffffeg267/7fff7g103/bffff3g12/bg23/bfebg10/eg47/eeffffffeg70/eg",
  "136/bfff7fff77g14/bg15/7fffff7ffffbg23/7g130/7g13/7fff7g106/eg41/bg11/bg13/bfffeg361/7",
  "g50/eeg13/7g21/ef7g12/7ffffbg12/bfbbffffffff7g14/bg23/bf7g22/7g25/3fff7g19/7fffffffeg4",
  "8/e7g13/3fff77ffffff7ffbffbffbg49/6g36/7g77/"]

/-- Packed bitset 6 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask6 : Nat := sunMask% [
  "g14/76g46/7fffff7g11/e7g107/7f7g15/7g130/7g11/eg41/7fffffe6ffffaeffffeg12/7g131/eg54/e",
  "g10/efffffeg11/bfbg32/bg17/bfffffbg11/bg11/7g59/effffff3eg33/7g11/effeffeffafffffffffb",
  "g34/bg18/7g14/bffffbg15/3fffffbg11/bg58/bg27/bfbbg41/efeg27/bg35/2fag15/3fag21/7feffff",
  "ffffeeg49/effeefeffeffefffffffff7g50/bfbg36/bg168/7g39/7fffbfff7eg39/7g14/bff7f2g12/bf",
  "fbg22/efffffeff6ffeg263/bffffff777g12/bfbg50/7g128/7f7g16/77g11/7g15/7g125/bffffffffag",
  "11/ag192/bg280/bg38/76ffbfb3g17/3f7g20/7f7g25/bff77g21/7f7fff6ffffffffbg39/eg14/bg14/b",
  "ffbffbg29/eeg18/eg68/7g18/eg19/effffff"]

/-- Packed bitset 7 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask7 : Nat := sunMask% [
  "g14/36g17/3fbffffffbfffffbfbbg10/3ff3g15/7ffbf76fbffffffff33f7g21/7f7g10/bfffff3g10/33",
  "g17/bfffff7g10/377fffff7g138/bf7ffeffffffbfeffffffffeg32/6fffffe6febfb7ffbf6efeffffffb",
  "f77g32/bfbfffbffffeffffffbfag23/efffffeffeffffffbfeffbffffffffeffeg18/bf363fffffffbfae",
  "bg39/7f6g10/777bf76fbffffffbf23abg23/effffffffbffffffffbffffffffafffffbg11/bg11/7fffff",
  "bffbfffffbffffffff3ffbfffffeg24/bfefafbff2ag13/bffbbg15/7fffffffffbff7bfff77f3ffffffff",
  "6ba2fffefeg12/bf37g10/bg18/7ffbffbg23/7ffbff3ffbf73ffffffffbffbg32/bfbg17/bfffffbg11/7",
  "ff7g11/ebfbbg16/7ff7fffffeg28/bffffe77ffffffbffb2fbg29/bff33bg16/b3fffeg17/7f6ffffffff",
  "eefffff7g34/efffff66fefff7ffff6ff2ffffffff67g20/bg11/bg17/bfbg20/7g12/bfbg159/bfbfafff",
  "ff66g14/bfbg21/7fefbfff37g14/3fb7g20/373fffffffbfafafbff762g12/bffbbg17/6fffeffebfb377",
  "ff7ff7g17/eg26/eefffffeefffffffffeeeg27/eeeg10/eg10/efeg31/bfbg35/bffbffffefffffffbffb",
  "g14/bfbffbg32/bfbffff777ffffffbff7ffbfbfbfffffffff7ff7ffff7g25/bfbfb7g128/7f7g16/33fff",
  "ffffffbb3g15/7g12/77g64/3f2g32/6fffffeefeffbbffff63f2ffffffffbbfbfffefeg120/bf3f37ffff",
  "ffbfffbg31/bf3f33g11/ebfff3bbffffag44/eeeffffeg64/efeeg149/affffffffbg17/7fffff7fffff7",
  "6febfb3fffff2faffffffbff3fag20/3f7g51/6f7fff6f7fffbf7bg14/77g23/eg14/bfffaeffffffffbaa",
  "fbfbbbfffffffbfbfbg13/bffbg14/bg39/effffffeffffffffef6g15/7f7fffff6g27/effefffefe"]

/-- Packed bitset 8 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask8 : Nat := sunMask% [
  "g14/7g47/7g18/7g41/7f7g28/7g23/7g10/777g146/7g11/eg41/7fffffe6ffbfbfffffeg12/7g130/767",
  "g51/7f7g10/777fffefbfffffffff7fbg32/bffffffffbffffffffafffffbg11/bg26/bg44/eg41/7g12/7",
  "fffffffbg33/7g10/bg18/7g35/7g52/bg23/bg27/bfbg73/7g34/7fbg17/bg21/7f6g59/eg21/7g50/bfb",
  "g35/bg185/bg23/7fffbfff7g39/77g10/afffbffffag38/effffff7g52/eefffffeg10/eeg196/bg15/bf",
  "ffffbfbg19/7g30/7g128/7f7g27/bg17/7g80/eg39/efeffbffffffffag15/eg126/77g60/bfff7ffffff",
  "ag44/eg74/eg149/affffffffbg17/7fffff7ffffff6febfb7fffffefafffffffff7feg20/7f7g51/7f7ff",
  "f6fffffbffbg59/efffffffffeffbg105/7g54/effffff"]

/-- Packed bitset 9 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask9 : Nat := sunMask% [
  "g14/7g20/bg26/7ff7g20/7g36/7f7g27/7g35/7f7fffff7g356/767fffffffffaeg40/7f7g10/777g15/7",
  "bg33/bffffffffbffffffffbfffffbg11/bg17/bffbg76/bg15/7g12/7bfff77f7g10/bg141/bg17/bffff",
  "fbg26/effbg73/3g34/73g17/bg84/effffffff7ff7fffffffff7g88/bg377/eefffffeg100/bg35/bffbg",
  "87/7ffffffbg17/7g29/bg129/7f7g27/bg17/7g113/efffffeffeg155/7g44/3ffbg17/bg50/effffffeg",
  "217/bffffffffbg17/7g17/b7fffff7g11/7g22/7f7g51/6f7fff6fffffbf7bg58/beffffffffbfbfffffb",
  "g99/eg17/7g42/eff"]

/-- Packed bitset 10 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask10 : Nat := sunMask% [
  "g14/77g17/bg28/7g18/7g107/7f7g146/7g11/eg48/6ffbfbfffffeg12/7g131/eg54/eg16/efbg11/bg2",
  "3/effffffffbffffffffbffffffffbfffffbg11/bg11/7ffffffffbfffffbg11/bg39/2ag16/bbg15/7g13",
  "/bffffffbg11/3g21/7g10/bg18/7g35/3fffffbg46/bg23/bg27/bfbbg59/eg11/b3g34/3fbg17/bfffeg",
  "17/7feffffffffeeg49/effffffffeffefffffffff7g50/bfbg33/bfbg169/67g14/bg23/7fefbfff77g17",
  "/7g20/777fffffffffeffffff762g15/bbg17/6fffeffffff377g266/bffffff777ffffffbfffffbfbfbg1",
  "2/7ffff7g30/7g128/7f7g16/77fffffffffbf3g15/7g80/2g41/effbffffffffag11/bg130/7g61/bfff3",
  "g51/eg74/eg149/bg26/7fffff7fffff77ffbfb3fffffbfbfffffffff7g22/7f7g51/7f7fff6f7fffbffbg",
  "39/eg14/bfffeefffffffffbffbffbg118/7g38/effffff"]

/-- Packed bitset 11 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask11 : Nat := sunMask% [
  "g14/77g17/bfbg14/bbg10/3ff3g18/bf7g14/7g21/7f7g27/7g37/7g146/7ffeffffffbfeffffffffeg39",
  "/7ffbfbfffbf7g11/77g43/effffffbfag23/efffffeffeffffffbg37/767g51/7f6g11/77bf77g10/27fb",
  "g32/bffffffffbffffffffag17/bg17/bffbg14/3ffbg54/bffbbg15/7fffffffffbfffbfff77f7fffffff",
  "f6ff2g138/bfbg17/bfffffbg11/7ff7g12/bfbg17/7ff7g41/7ffffffbffbbg31/bfffbg18/3g21/7g58/",
  "7g23/77g32/bg17/bfbg20/7g12/bfbg159/bfbffffffff6g14/bg23/7fffbffff7g14/3ff7g20/7f7ffff",
  "fffffaffffffff2g34/efffefffffbf7g51/eefffffeeg63/eg150/777ffffffbfffffbfffbg17/7g27/bf",
  "f7g128/7f7g16/33fffffffffbf3g15/7g12/77g66/3g41/eg152/7fffffffffbg37/3g21/bg49/eg74/eg",
  "149/bffffffffbg17/7g12/7ffbfbffffff3g11/7g22/7f7g51/6f7fff6f7fffbf7bg39/eg18/aefffffff",
  "fbfafbffbbg90/effffffffeg17/7g35/effefffeff"]

/-- Packed bitset 12 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask12 : Nat := sunMask% [
  "f77g10/667g17/bffffffffbeg10/bfbbfff66fffb63ffff7f2fffefeffffbg10/66g10/7g29/7g13/7f7f",
  "fffff77fff777g17/7f7f7g13/7f7ffffffff7f6g11/677fffffffffafffffffbfffffff7fffffffbfbf7f",
  "33bfffefff7f3f3fffafffffabbfffbbg10/63g21/76f7ffffffffaag18/22fffffff7b3f3g14/3a2fefaa",
  "affffbbbffffffff373ffffffff777g22/bbfbbg12/bff3f3ffbfbf3b7337ffffffbfbfbf77777f3ffffbf",
  "fbbfbfffffff373f3fffffffeeg10/eeeg35/bbfffbbbbfffffffabfafffffffffbaffffbefffffffffbfb",
  "fbfffffff77g11/67g10/bfeff6ff6ffffffffbf36fffbffff77f7ffeeg11/377ff2ff7fffbbfffffffffa",
  "ebfffeg19/7g13/bfffbbg16/bbfff77f7ffffffff7g13/b3ffffbbfffffffffbf3g19/77g11/bfbbg12/3",
  "bf33bfffffffbbbbb7f7g15/b7f33ffffbbffffffff3f3fffffffffeg11/eg11/afefbfffeg16/bg14/efa",
  "fffffffafbbabag15/efffeffffffff6g12/67effffffffefbbfffeg11/bbbffffbffffbbbff7fffffff7f",
  "ffef7ffff2feg14/63fafffffffe7g10/ee77efffffffaeebbg16/bbffffffff373bfffffffaffbffbff3a",
  "fee67effbebafffffffe67ffffffff777g39/3bf3ffffffffbffbfffffffffbfffffb3bff33f3g15/bfbg3",
  "4/bffbg17/bffbffff7fff3777ff7f7ffff77ffff7ffffbfffffbg11/bffffff7g25/bfafffff66g14/bff",
  "fbf3fff7f7g11/3fff7fbf22ffffeeffffffff7ff3g20/e777g16/22g12/bfffffbf7f37ffffffbf7fffbf",
  "6b7fffef22ffffabg11/bg247/bbfbbf7ff77g12/bfbfffbbbffb77fff733bf3f3f3fbbg19/7fff7ffffff",
  "ff6g22/eeefff6ff7ffffffffef67g15/effff77ffff76efff6e6g15/7f7fffeg18/7f7g14/7ff7g11/3ff",
  "fffff3f73fff77fffbbffbff3737f77f7fffffbbg32/eg11/afffff6fefffffffffaf6g14/7f7ff7f6ffff",
  "fbbefbfabefaffbffafffffffafffafefeg124/7g41/7f7g17/3fffffbfffffbfffffffff7g22/6g11/aef",
  "eg14/aff6fbfffffb37f7ff6ef6fb27f6fbbffffb3ffffffffeffffffff3g11/77g11/eefeg15/e76fffff",
  "ffffe6ffffffff7fff7ff6f6ff6ff7g16/eeffffffff6eff7g20/76g15/7fffbg18/7b3bff77ffff7b3fff",
  "3f32ffb3b3g17/3fffffeg16/7f7g11/bbg12/3ff62bffffff7f777fffffff3f7f2fffafafffffabg14/73",
  "g21/67e7g14/7ff77g12/bfbbffbbbbff767f66bf3f7ffffffffefeeg14/2f7f6fffffeg31/7g25/7fff77",
  "g12/7fff7f7g15/7g10/"]

/-- Packed bitset 13 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask13 : Nat := sunMask% [
  "g13/7eg39/bfbbfff7ffffb7bffff7fafffffeffffbg75/7ffff7g19/7fff7g13/7g131/7eg11/eg18/bff",
  "fffffffbg17/3eafffbaag15/3fbg34/bg15/bffbffffffff3bfbf7ffffffbfbfff77ffff3fffffffbffbf",
  "ffffff3fbf3g20/eeg35/bg15/bbg11/bag15/bfffbg20/eg11/bg18/bffffbg35/bg12/bg41/bg25/7g29",
  "/bfffffffffbf3g32/bg15/3bg16/7g17/b7fbg17/bg58/bg16/bfffffffbfbbbfbg19/eg21/efefffffff",
  "feg54/efeg17/eg20/effeffffffffeg29/bg20/effffffffbffeg72/bffbg15/bfbff73fbg15/bg153/6g",
  "18/bg23/7ffffag38/eg20/bg12/bg17/bfffffffefffffeffag266/bffff7fff7g12/bfbfffbfbffbf7ff",
  "ff37ffff3ffffbg19/7fff7g145/7g22/bffbfff7g77/7fefffffffffbg16/7ffff7f7fffffbfffffbbfff",
  "ffbffafffffffbfffbfffeg359/ef6g61/7fff7g21/eg15/7fffbg18/7bbbff77g13/affb3bbg23/eg44/3",
  "g11/7g11/3fffffffeffffffffbg37/7feg15/7fff7g18/bbbbg10/bg12/eg15/3fff6g37/7g29/7g35/7g",
  "10/"]

/-- Packed bitset 14 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask14 : Nat := sunMask% [
  "g13/777g45/77fffb73ffff7f3g22/7g40/7g13/7g14/7g18/7fff7g13/7f7g129/77g11/eg18/3bg26/3b",
  "2fffbaag15/373g34/bg15/bffbg20/bfbfff777fff7ffffffffbfbfffffff373f7g21/eg35/bg15/bbfag",
  "10/eg15/bfbfbg20/7g11/bffff7ff7ffffffffbfb7fffbg23/7ffff3ff7ffffbg11/bg23/7g17/bbg17/b",
  "g15/7g13/bffffffbfffffffffbg34/bg18/7g14/7g17/bffbfffffbg11/bg58/bg16/bfffffffbfbbbbbg",
  "41/efeffffffffefbg16/bbg34/afeg15/3fag21/7g82/77g50/3g30/bbbff3bfbg160/bfbfffff76g38/3",
  "fff7fff36g14/7ff7g21/77g17/62g12/bg17/bf7fffbfebffffef62g266/bfbff7ff77g12/bfbffffffff",
  "f77fff737ffff3f3fbbg19/7fff7g128/7f7g14/7ff7g11/3g14/77fffbbffbg68/7g11/bg16/7ffffff7f",
  "ffffbbffffbbffffffffafffffffbfffag128/7g67/bg168/7g26/7g24/efffffffff7fff7g20/77g15/7f",
  "ffbg24/77g12/33ffb3bbg17/3g22/7f7g25/3ff77g19/3fff7fffaffffffffbg14/73g21/77e7g14/7ff7",
  "7g12/bffbg14/bf3f7g10/eeg14/3f7g39/7g29/77g34/7g10/"]

/-- Packed bitset 15 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask15 : Nat := sunMask% [
  "f7g11/6g47/7fffff6fffff7fefffffeg73/7g31/7g70/7g78/7g11/bg29/bg17/3fafffbfag51/bfffbg1",
  "2/bg11/3ffbf7ffffffbfffff7g16/bg69/bg15/bg13/bg27/7g53/7g23/7g23/eg37/bg17/bfffffff7g2",
  "9/bg47/bg12/3bg16/7g18/7fbg39/eg11/bfffbfffeg33/ag11/bfag41/efeg63/eg134/77g52/bffbfff",
  "ffffffbfffffbfbfff3fbg134/7g34/6g24/7g28/eg53/bg12/bfffffbg11/bg22/bg259/bfffbf7fff7g1",
  "2/bfffffbbfffb77fff733ffff3ffffbg61/6g35/7g35/eg35/7g22/3ffbfff7g11/3g47/eg17/6fefffff",
  "ffffbg16/7ffff7f6fffffbfffffbfefffffffeg13/efeg231/6g11/bg17/bg10/b3fffff7ffffb3ffffbb",
  "fffff3g29/7g15/eg17/6g23/7fffffff7g71/7fffbg19/bfbfff7g13/bfff3fbg68/7g11/7g11/7g54/7f",
  "eg15/7fff7g18/bbfbfff7fff6g15/eg25/eg31/7g29/7g17/7g28/"]

/-- Packed bitset 16 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask16 : Nat := sunMask% [
  "g13/777g45/77ffff77ffff7f7g63/7g13/7f7ffffff77fff7g19/7g54/bg29/3g11/3fffffafffffaffff",
  "fbg34/76f7ffffffffbg19/73g26/3b2fefbaaffffbbbg44/bfffbg12/bff7ffffffff3ff377ffffffbg42",
  "/eg11/efeg35/bbfffbbbbfffffffabfag15/beg21/77g11/6g11/bg16/bff7fffbg23/3f7ff6ff7ffffbg",
  "15/eg19/7g17/bbg16/bbffff7f7g22/bfffffbbg31/7g12/bffbg15/7fffffffffbbbfb7g17/b7fbg27/e",
  "g11/eg11/bfffbfffeg16/bg16/ag10/babag28/6g12/7feg44/7fffffff7fffef7g33/7g12/7g13/bg26/",
  "b7fbg17/bg30/77g40/bbf7ffffffffbffbfffffffffbfffffbbbff33fbg52/bffbg17/bffbfffffffff7f",
  "7ff7ffffff7g35/7g27/bfffff66g24/7g17/7fff3fffffeeg32/e77g17/7bg22/bfffffffff7fffffefff",
  "ffef3g267/bffbf7ff77g12/bfbfffbfbffb77fff737ff3f3f3fbbg169/7ff7g11/3fffffffbf73fff77g1",
  "0/37f7g44/eg11/bfffff6feg11/7g14/7f7ffff6fffffbbefbfabefffffffag13/efeg124/7g41/7f7g17",
  "/7g44/6g29/bff7fffffffb37f7ff6ef6fb37f7fbbffffb3ffffffffeg20/77g11/eefeg15/e76g10/7fff",
  "fffff7fff7ff6f6ff6ff7g16/eeg33/77g15/7fffbg19/b3bfff7fffffb3fffff33fff3bbg71/77fffffff",
  "7ff7ffffffff7fff7g50/77e7g14/7ff77g18/bbbbfff6ff67g13/efeeg56/7g25/7fff77g16/7g28/"]

/-- Packed bitset 17 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask17 : Nat := sunMask% [
  "g13/777g15/bfafaffffff33afff3373f7bbbbfbb327f2333ffff322fa77eef6bfbffbfffffff76ff6g19/",
  "7f7f7ffffff7ff7fff7f7g11/7fffff7ff77fff77fffff7g12/7fff7g13/7f7ffffffff7f6g10/676f6fff",
  "fff7f26fff7f7fbffffff762aff77f3ff77b3fff666f2763fff77affaffffff7f3bfbfffffff66ffffefef",
  "eg13/77ffeffffff3f6ffffafffeffffff3222fffffffff733ffffffffbafffff3b3ffbaabff3f3bffffff",
  "fff737ffffffff777g28/7f7f7ffffffbbbbffff3f773b7377ffffffbfbfff333fffffffff3f3bfbg19/eg",
  "11/e767g31/337b3f3f33b3ffffff323f2fffffff3bbb333f373bfffffff7f7f3ffffffff7g11/7effffff",
  "ffbf3ffff2fa3fffffffb33bfff3fb3fbbbfbfb22fffffffffbf3a3fb2af3fbffb7g14/efeffff7g12/7g1",
  "7/3b7g12/bf73b7bff7f3ffffffff7fffffffffbfffbfff77b3g31/7f7ffffffff3f3ffffff3fffffffff7",
  "77ffffffffbbbbfb3737fbg12/b3fbff3f33g21/e7g21/bf3efffafef2g12/7f3ff7bfbbfb7f7ef6fag10/",
  "3abag15/e7ff6feg28/7f6ffff6f2a3ffffff766bbf7fffb7f773bff666f276ffaf776fea7eeab2g13/6ff",
  "f2fefefff77g10/7f777g37/7b77bfffffffbfffff33f7ff7ff77g13/777ffffffff77g22/3fbg15/333ff",
  "fffffffbbfbff7ffff7bbfffffbbbff33bbf7g13/77ff7g30/3f3ffffffff2ffffffff2fff3f3ff7bffff3",
  "3f6ff2ff3fff3fffffffaffa3ffff3ffffffff2ff2fffffe7g23/3f3ffffeff66g12/3b3fb73b3f3f3f3ff",
  "fffffff7b3fae3abf26ff7f77ffffffff3ff7ffffffff6g11/7777ffffffffa7fffff762g14/b3ffff3f33",
  "ffffffff3f2fffabffffab62ffbfbbg19/77g23/7ffff7ff7fffffff7f7f7ffffffff77f7ff7fffff7ff7f",
  "77ff7f77ff7fff7g10/7g12/eg51/77777ff676f6767f7f77777f76ff7ffff77ffffffff667f6g20/7f77f",
  "fffffff3ffff7f777ffffff37ffffb3b77fbbbffb77777733bf3fbfbfbbg19/7bff7g115/eeg10/67f7fff",
  "ffffff77fff2f23fffffff732f3fffffffb333ff3227ffbabfbf33227g20/62ffffeffffff7g21/3ffffff",
  "2fff2ffffff33g11/3bff33f3fffffffffbbbffababffffffff3fffffffebffafefffeg109/eeg11/7f7ff",
  "fffffbfefffffff3ffffffffeefffffffff3f7f3f3e6f3fbeffbf7fff3fffffff3f7f3ffffffffe6g22/6g",
  "12/effffeg11/77f7fff7f7ff77f7ff6ef6eg10/7ff6efeeg13/77g10/66g12/efeffffffff77fffff6f6f",
  "ffffff766fffffffff77fffff66fff6g11/7fff7ff77fffffffff677f7g20/7g16/3f7fbg18/3b33ff7777",
  "ff733fff3f33fb3bbbfffff3fbffffffff37g22/777fffffffbfeeg14/3ff37fffffff37ff7bffffff377f",
  "7fbfafff76bf7ag13/777fffeg17/efefeg13/bffaeffffffbababfbbbbbfbbbbffbabfaebfbfbffffffff",
  "efeeeg13/eg11/eg22/7f7ffffefffeffffff7f6fff7fffffff77ff7e66ff7efffffffefe7eeeg15/eeffe",
  "fefefe"]

/-- Packed bitset 18 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask18 : Nat := sunMask% [
  "g13/777g17/bffffffff33g18/7fff333ffff3f3ff77g59/7g13/7g14/7g18/7fff7g13/7f7g129/77ffef",
  "fffffffeg17/22g27/3b3ffbbbbg15/777g50/bfbbg20/bfbfff333g12/bfbg33/eg32/bbfbg14/bbbfag1",
  "8/bg44/bffff7fb3ffffffff3fbfffbfbbfffffffff7g11/7f3ff3ff3ffffbg17/eg35/3bg13/bffbbg15/",
  "7fffffffffbfffbffffffbg31/7g29/777g14/7g17/bffbfffffbg46/beg22/bg16/bg10/bbbag59/effff",
  "ffff7ffbbg30/a7ffafag17/efffeg17/7g82/77g50/3f7g28/bfbff3bbbg52/bg17/bg15/7f7ff7ffffff",
  "7fffffffbffbfffffbg44/bfffffff66g14/bfffffffff7f7g11/3fef7fff66g14/7ff7g20/777g16/762g",
  "15/bg16/7f2fffebffffff66g266/bffff7f777ffffffbfffffbfbfffffffff7ffff737bf3fbfbfbbg19/7",
  "fff7g127/77f7g14/7f77fffffffff3f3g15/7fffbbbfbf73b37g62/7g11/bg16/7g12/bbffffbbfffffff",
  "fbg11/eg128/7f7g55/7fffbg44/7g12/eg16/7g20/7g11/7ff7g17/7g132/7g16/7fffbg24/7f7fff733f",
  "ffff73fbbbbbfffffbfbfffffffff7g22/7f7g25/3ff77g19/3f7f7fffaffffffffbg14/77g23/eg18/bff",
  "ffffffbfaffbbbbbg13/bfbfbg10/eeg60/effffffff6g17/7g12/efe7ffeg19/effffff"]

/-- Packed bitset 19 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask19 : Nat := sunMask% [
  "g31/bfbffffffffbbffffbffbg32/bg144/efefeg85/eg21/eg17/effffffbbeag20/bag10/bfffffbg65/",
  "bfbbg20/bfbg15/bffbg33/efeg32/bbfbg14/babfeg13/bg16/bg21/eg15/afabffffffffbbbfffbffbff",
  "ffffffbg17/affbffffbg15/efeg50/bffbbg25/bfffbg90/bg12/bbffffbffbg70/bg16/ag10/babg22/e",
  "g50/bg35/bg18/bg73/bg82/bfbg21/bbg10/bfbg71/ag20/bg14/bffag55/efffeg12/bfbg11/bg15/baf",
  "ffeg14/bg43/eag32/bfefffefffffbfeeg282/bfffffbg17/bfbfbg27/bg148/bfbfffffffffbbfbg14/b",
  "bfffbbbfbg68/bfffbg43/ag23/eg156/eg39/bg36/eg17/eg47/effeeg163/bfffbg31/bg10/bbbffffff",
  "bg86/bg12/ebffbg19/eg17/efeg15/bffaefffffffabfbfbbbbbffffffffbbfbfbfbfbffffffffeffeeg5",
  "5/efffeffffffffeg22/eg11/eg21/efefeff"]

/-- Packed bitset 20 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask20 : Nat := sunMask% [
  "g13/777g17/bffffffffb3ffffbbfbffbbbbfff7ffffb33ffff3f3g10/bg66/7ffffffff77fff77g18/7ff",
  "f7g37/677feg25/76g10/7f7fff66ffeff7fffffeg28/efffeg13/7fffeg26/e6g27/3f3fffaebfffffbg2",
  "0/77g40/bg11/3ff377ffffffbg56/eg54/eg39/7g28/efefffffffff3fffffffbbffbbfbffeeg11/3ffff",
  "2ff3ffffbg15/efeg17/7g17/bbg16/bbffff7f7ffffffff7g13/bfffffbg75/bbfb7g17/bffbfffffbg21",
  "/eg31/eg16/bg16/ag10/babag21/eg47/66fbfffffbff77fbff66g11/effffeeff6g26/7g12/77g39/b77",
  "bfffffffbfffffbff7g31/77g40/b37fffffffffbffbfffffffffbfffffbbbff33fbg70/7fffbfbfffbfff",
  "fb7f7ff7ffffff3fffffffbg27/7g33/eeg12/bg11/7g15/af7fff26g38/7777g17/ag20/7f37ffffffff7",
  "fffffefffffef7effffbg129/eg51/77777fffffff76ff7f77777f76ff7g39/7f7g25/b7ffffbbbfffbbbf",
  "fb777f7733bf3fbfbfbbg139/eeg10/eg17/eg22/bf73fff66fffbaffbf73627g91/7g12/bfffffag23/eg",
  "126/7f7g37/bf7f7g17/3g11/bg32/6g29/7ff7ffffffff77f7ff6ef6g14/7g150/7g20/bg18/3b3fff777",
  "fff733fff3f33ffbbbbfffffbg62/bff77fffffff7g11/3f7f7fffffff7fff7eg37/efeg32/bbbbbfbbbbg",
  "21/efeeg60/effffffff6g12/7ff7f6g12/efe7ffeg25/e"]

/-- Packed bitset 21 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask21 : Nat := sunMask% [
  "g31/bfbfbffffffffbffffffbg15/bbffffbbbfbffffffffbg174/eg15/eeffffeffffffeg28/efefeg17/",
  "eg26/eag29/bffbeefffbg65/bffbg20/bg56/eg54/eg52/eg15/afag15/bfbbffffffffeeg11/bafffeaf",
  "bffffbg53/bg17/bbg29/bg58/bg44/bfffffbfbbg53/efbg14/bg16/ag10/bebg22/eg35/effeffffffff",
  "feg16/eeffffeffefffefffffeg94/bffffffbg75/bg23/bbfffffbffffbg64/bffffffffag20/effbg11/",
  "affeg23/eg35/eg12/bfbg23/bfefffbfeg60/ag14/bg17/bfffffafffffaffeg197/eg84/bfffffbbg16/",
  "bbbfbfbfbfbbg151/eg17/efag27/eefffbebfbfbfaag104/bbffffbeg23/eg156/eg16/eefffbeg16/bg3",
  "6/eg17/eg29/eefeeg181/bfffbg31/bfffffffbfbbfbffffffbg86/bg16/eg37/efeg32/bbbbbg13/bfbf",
  "bffffffffeffeg56/efffeffffffffeg16/eeffffefffffffefefeeg22/efeff"]

/-- Packed bitset 22 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask22 : Nat := sunMask% [
  "ffffff8dfaf8cfddcccddcccfffffffdd8888dfc888db98f9f99f9ad9888efbaaa8f988a8dbfa8adba88bf",
  "bfffffffff9dfdfd8d9888ffffff8dfaf8ccccfceeeefeffffff8cfff8ffffff8f88ff8e99f88c88f8cfa8",
  "f88c88fa8e89f88caaf8g12/8c8cf89ca9f8g12/cccccfeeeeeeffffffccccccfceeccfcfcefcefdeccecc",
  "cecceccccefccedccdeccfeecg13/cedcefecccccffffff8ffaf9ddcffccecefeffffff8ccaf88eeaf88c8",
  "aff8efff89d9bf9cfaafa8cfafafd8bf88fabf8bfbfffffffff9d9ff98c8af8ffffff8df8f8ccecccccefc",
  "cffffff8ce8888cfa8c8ca88faeb9e88ca8f8cca88c8ca88a8cfff8ffffffbfbbffffffff8cac88cca888f",
  "ffffffdfff9fcdccdfccccdg13/cef89fc888ffe99fbfca889fffffffc89cbfffffffdffddffbbffffffff",
  "fd8e89fc8d89ffffff8df8f8ccccccccccccffffff8ec8a88ce8888c88ffffffff8e8888ccb8888c898bff",
  "fffffeaaaabffbffffffff8c8c888cc8f8ffffff8df8f8cccccdccccecffffff8cd8888cf8c8ffffff8ed9",
  "c8accc88ffffffacc88effffff8cea8cbffbffffffffcccc888ce888ffffff9df8f8ddccccddccecffffff",
  "9dcaf89de8889dc9ef9f99c8fd88a9ddaf889d888a9f89989daa88bfbbffffffff9dfc899da8f8g18/ccfc",
  "ccffffff8cf8888cfa988fb88f8ebfc98cb888ccb8fa8ef89affffffacba98bfbbffffffffccfcccfcba88",
  "ffffff9df9f9ffffffddddddfffffffdd9999ff9999d999fffffff9dd999ddbb999d999b9d99f99fbb9fbf",
  "bbffffffff9d9f9b9d99f9fffffffdf8f8ccfccdccecccg12/dceccc8c888f8e99c88c8888ccac888ca88f",
  "8c898c8cab89g12/8c8c888c8888ffffffadffffeccfccecffccg12/ecef8cbd9f9fffffffec9f8cedafac",
  "ac8f8efcfffcaeafag13/eecfecff9f9dfffffffffdf9fecccefecfccg13/eec8afe8d8fff9dc8fe9c88fe",
  "bcc8fe8c8afffffffeaf88ffbg10/eec88fe8d88ffffff8df8fcfdddfdeefeffffffffccd8fc8cf9feffff",
  "ff8eb9ff8c98fcceb8fc8c98fefd99ffaebafebfbbffffffff8c9cfcg18/cccfcccecfccffffff8fef888c",
  "efa88c8f8f8effd88c8f88ccff8ffdaf8a8c8ff98faf88bfbfffffffff8c8f888c8f8ffffffffdf8f9fccc",
  "cdcfcccdffffff8ccc898cefa98cc88ffe99cf8c8f89ccaf998c88cb8f89f98dea8fbffbffffffff8f8cc9",
  "g12/8ffafcffffffcfcdccffffffffefeaafe8c88ff8ff8f99caafaaeacfa8c89f99dbffffffafaaeabfbb",
  "ffffffff9ffdd98f88e8ffffff8ff8ffceccccceccccffffff8ec8888fea8aae88ff8ef9ef8e98c8cea88e",
  "8e88aa8f89888eaa88g12/ce8e888e8888ffffff9dfff9ddddfdddddddffffff9df999ddfdfd9d999fffbb",
  "fb9d99f9ffffff9d999b9df9999dbb99g12/9ddd999df999ffffff8dfaffcccdefcceceffffffffcc8ff8c",
  "e8afcc88afffffff9ce8afcca8af8ca8af9df9ff8caaag13/ccccaf8c8cafffffffbdfff8fffffffccfccf",
  "fffffbffffbbeefc8bdffcffedfccfc8fc8fdafcffc8fcabc8fc8bcafc8bg11/bccfc8bc8fc8ffffffaffb",
  "faecfdccccfcfcffffffcdf8c89dfdd98df8cf8effc98cf8c8ccf8d89df9db8cfde8aefaeabg11/8cffc88",
  "cf8cg10/8f8cccffccfccfcffffff8cf8f88cefff8c88ffaefbfa8c88f9cea8faaeaafafc89f88caaf8bfb",
  "bffffffffaeaefa8f88f8ffffffaffbfeccedcceeeffeffffff9cc9fc8fe9ccdddddf8e99ccac99ccfcabe",
  "c8fc9ce9d99dd8cafceg12/8c9fccfc89cffffffffdf9f9ffffffddddddffffff9dd9999ff9d99d999ffff",
  "fffbfffbbddb9999db9fb9d9999ddfffdbfbbffffffff9d9dd9bfbbbbffffffbff9f9ddffdfdffdddfffff",
  "fddff999dfb9d9db99fffffff9dbdfbfdb9999df99b9df9999dbb99bfbbffffffff9dbf9bg19/ceccfdced",
  "cdffffff9ce888beeaabffffffdffdccdca888dcfa889daf8a9ea9a8dcab89bfbbffffffffddfcccg13/df",
  "8fcccccccecccceffffff8cf8acffffffcc8f8f9fb9dd8c88adedf8cc8c889f8c8d8cdcaaccffbbfffffff",
  "f8c8cg14/cdf8fcccecfcecccfcffffff8ccffc8fe8ff8d88ff8e99fc9d99fffca8fcccf8fe9df9fd8caaf",
  "cbfbbffffffff8c8cfc8f88ff"]

/-- Packed bitset 23 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask23 : Nat := sunMask% [
  "ffffff8df8f8cdddcccddcccfffffffdd8888df8888d998f9f99f98d9888efbaaa8d988a8d9f888dba88bf",
  "bfffffffff9dfdf98d9888ffffff8df8f8ccccfceeeefeffffff8cfff8ffffff8f88ff8e99f88c88f8cfa8",
  "f88c88fa8c89f88caaf8g12/8c8cf89c89f8g12/cccccfeeeeeeffffffccccccfcecccfcfccfcefdcccccc",
  "ceccecccccfccedccdcccfeecg13/ccdcefccccccffffff8ffaf9ddcffccccefeffffff8ccaf88ceaf88c8",
  "aff8efff89d9bf9cfaafa8cfafafd8bf88fabf8bfbbffffffff9d9ff98c8af8ffffff8df8f8ccecccccefc",
  "cffffff8ce8888cf8888ca88f8eb9c88ca8f8cca8888ca88a8cfff8ffffffbfbbffffffff8cac888ca888f",
  "ffffffdfff9fcdccdfccccdg13/cef89fc888ffe99fbfc8889fffffffc898bfffffffdffddffbbffffffff",
  "fd8c89fc8989ffffff8df8f8ccccccccccccffffff8cc8888ce8888c88ffffffff8c8888ccb8888c898bff",
  "fffffeaaaabffbffffffff8c8c888c88f8ffffff8df8f8cccccdccccccffffff8cd8888cf888ffffff8ed9",
  "c88cc888ffffff8cc88affffff8cea88bffbffffffff8ccc888cc888ffffff9df8f8ddccccddccccffffff",
  "9dc8f89de8889d898f9f99c8fd8889ddaf889d888a9f89989daa88bfbbffffffff9dfc899d88f8g18/ccfc",
  "ccffffff8cf8888cf8988fb88f8ebfc98cb888ccb8fa8cf89affffff8cba98bfbbffffffffccfcccfcb888",
  "ffffff9df9f9ffffffddddddfffffffdd9999ff9999d999fffffff9d9999ddb9999d999b9d99f99fbb9fbf",
  "bbffffffff9d9f9b9d99f9fffffffdf8f8ccfccdccccccg12/dceccc8c888f8e99c88c8888cca8888c888f",
  "8c89888cab89g12/8c8c888c8888ffffffadffffeccfccecffccg12/acef8cbd9f9fffffffac9f8cedaf8c",
  "ac8f8efcfffcaeafag13/eccfecbd9f9dfffffffffdf9fecccefecfccg13/eec8afe8d8fff9dc8fe9c88fe",
  "bc88fe8c8afffffffeaf88ffbg10/e8c88fe8d88ffffff8df8fcfdddfdeefeffffffff8cd8fc8cf9feffff",
  "ff8e99ff8c98fcccb8fc8c98fefd99ffaebafebfbbffffffff8c9cfcg18/cccfcccccfccffffff8fcf888c",
  "ef888c8f8f8effd88c8f88ccff8ffd8f8a8c8ff98faf88bfbfffffffff8c8f888c8f8ffffffffdf8f9fccc",
  "cdcfcccdffffff8cc8898cef898c888ffe99cf8c8f89ccaf998c888b8f89f98daa8fbffbffffffff8f8c89",
  "g12/8ff8f8ffffffcfcdccffffffffefea8fe8c88ff8ff8f99caafaaeacfa8c89f99dbffffffafaaeabfbb",
  "ffffffff9ffdd98f88e8ffffff8ff8ffceccccceccccffffff8ec8888fe88a8e88ff8ef9cf8e9888cea88a",
  "8e888a8f89888eaa88g12/8e8c888e8888ffffff9dfff9ddddfdddddddffffff9dd999ddfddd9d999fffbb",
  "fb9d99f9ffffff9d999b9df9999dbb99g12/9d9d999df999ffffff8df8ffcccdefcccceffffffffcc8ff8c",
  "e8af8c88afffffff9c88afcca8af8c88af9df9bf8caaag13/8c8caf8c88afffffffbdfff8fffffffccfccf",
  "fffffbffffbbcefc8bdffcffedfccbc8fc8fdafcffc8fcabc8fc8bcafc8bfbfffffffffbc8fc8bc8fc8fff",
  "fffaffbfaccfdccccfcfcffffff8df8c89df9d98df8cf8effc98cf8c8ccf8d89df9db8cf9e8aefaeabg11/",
  "8cffc88cf8cg10/8f8cccffccfccfcffffff8cf8f88cefff8c88ffaefbfa8c88f9cca8faaeaafafc89f88c",
  "aaf8bfbbffffffffaeaefa8f88f8ffffffaffbfecccdcceeeffeffffff9cc9fc8fe9cc9d99df8e99cc8c99",
  "ccfca9cc8f89ce9d99dd8cabceg12/8c9fccfc89cffffffffdf9f9ffffffddddddffffff9dd9999ff9999d",
  "999fffffffbfbfbbddb9999d99fb9d9999ddfffdbfbbffffffff9d9d99bfbbbbffffff9ff9f9ddffdfdffd",
  "ddffffff9dff999df9999db99fffffff9db9fbddb9999df99b9db9999dbb99bfbbffffffff9dbd9bg18/dc",
  "eccfdcedcdffffff9ce888beeaabffffffdffdcc9ca888dcf8889daf8a9ca9a89cab89bfbbffffffffddfc",
  "ccg13/df8fcccccccccccceffffff8cf88cffffff8c8f8f9f99dd8c888dcdf88c8c889f8c898c9caa8cffb",
  "bffffffff8c8cg14/8df8fcccccfcccccfcffffff8ccffc8fe8ff8d88ff8e99fc9d99fffca8fc8cf8fe9df",
  "9fd8caafcbfbbffffffff8c8cfc8f88ff"]

/-- Packed bitset 24 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask24 : Nat := sunMask% [
  "g33/ccfffffefffffcfffddg16/dcdfffffefffffdg21/dg16/efefeg13/eg12/ecfffff9fcg15/dffffcf",
  "fcg20/dcfcfee9fdg13/efeg17/dfffffffefffffffefdfcfffffffffdfffefcg27/efefffefcfdg17/eg1",
  "7/efefffeg20/bffffefefeffdffdffffffffbg11/dffdg23/eg17/afffffeffefffffbg14/dffeffeffff",
  "feffffffffbg11/effcffeg16/efeeg20/effabfef8ag20/efdeg12/dffbbg10/8ea9ffcdfdg31/efffafe",
  "fffefebg17/bffbg17/bg14/bffbfeeffbg37/efbeafffffffef9ccg14/dddg11/9dg13/eeca8fee9fdg14",
  "5/efffbffbffffebffdffffffffb9fbfefdfeg11/9g13/efdfdfebbf9g33/bbbfffbfbfffbbg16/bbbg34/",
  "bbfffbg39/efffeg25/efeffffeffeffffbg14/eeffeg22/eeg19/effaeff9f9g17/bdfedfcg27/dfecg19",
  "/efeeg20/effaafe8d9ffffdccffffffffbffbfedcdeg10/9fffbg17/dffdg31/efffefeg11/eg17/efffe",
  "ffdg154/eg17/efe8fffffefffdbdg20/eeccg16/bg10/cfeg46/bfbfffdffff9dg10/b9f9fffdg13/bg15",
  "/df9ff8ff9g39/bbbfffbg52/bfbbg259/effeffffffffedfccffffffffbffffeefcffecfccg25/eag36/e",
  "cefffffffffccfffffddfffffffffddg12/dg74/8cg16/bbfbfffefeg11/9ffbbg10/eefeff8cf9g13/eff",
  "eeg13/efdffffffeeffdddg27/dffdffffdg14/edfeeg148/9bffffbfffbg31/ddffff9fffbbg10/bffbg5",
  "8/dcg10/d9ffefdeg10/d9g15/dfdg19/efeeeg15/aaefffffffebfaffffbg15/efefffeffeeg19/eg45/e",
  "ffffffffag17/b9fdfefcfefffffdfffffdg13/eacffffa8ff"]

/-- Packed bitset 25 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask25 : Nat := sunMask% [
  "g33/dg16/ddg16/ddg34/dg47/effffffffdg20/dffdg29/dg125/eg17/efffffeg20/bffffffffeg53/eg",
  "17/efffffeffeg23/effefffffeg46/eg52/deg12/dg16/efffddfdg147/bfafffffffff9ddg14/dddg11/",
  "ddg15/deg262/bfbfffbg103/eg32/effeg317/eg178/cg34/dcg29/eg69/bg36/dffffdffdg41/bfffbg3",
  "28/dg17/efffffeffcg65/eg16/ddg23/dg92/bffbg17/bg40/eg16/dg48/dg17/eg150/bg41/dffffffff",
  "fbg72/ddg11/9ffefdeg10/d9g40/eg17/eeffffffffbfeg96/effffffffeg24/dfefffffdg21/dfffffdf",
  "f"]

/-- Packed bitset 26 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask26 : Nat := sunMask% [
  "g34/dg15/ddg16/dddg11/dg78/dg15/dfffffffdg63/dfffffffefffffffffdg17/dg55/eg23/eg25/eff",
  "feg53/eg17/afffffeffeg32/eg26/eg44/bg27/dg13/dg20/eg162/9ddg14/dddg11/ddg14/edffffebg1",
  "51/bg11/dfffffffff9fbfefffeg11/dg15/dfffffffbg33/bfbfffbfbfffbg187/eg47/dfeffdg78/afea",
  "ffffffdfdg11/bfffdg69/efffeg35/eg178/dg33/edg28/eg59/9dg10/bg36/dg49/bg56/bg275/dfdg14",
  "/effdg33/ag38/eg16/ddg23/dg74/bg17/bbfffffffeg15/bg16/ag16/efffeg13/efffffffffeg40/dg1",
  "5/dg151/dg63/bg61/ddg11/9ffeffeg10/ddg37/eg19/bg10/bg98/effffffffag17/b9fffefdfefffffd",
  "fffffdg14/bdffffabff"]

/-- Packed bitset 27 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask27 : Nat := sunMask% [
  "g33/dg16/ddg16/dg54/efeg26/eefffffdfdg20/cffcg20/dffffefffdg125/eg17/efefffeg25/efffef",
  "fdffdg20/dffdg41/afffffeffeg23/effefffffeg20/effcg19/efeeg50/effeg12/dg14/8ff9ffddfdg3",
  "1/efffaffffffffbg17/bffbg17/bg19/eg55/9ddg14/dfdg11/9dg14/edf8fefdfdg145/efffbffbfffff",
  "bffdfffffffffdfffefffeg27/dfdfefffdg39/bfbfffbbg54/bg131/eg19/efffeff9g20/dfedg29/dffc",
  "g47/aff8fffffffddg11/bffffdeg10/bg56/efffefeg29/efffeffdg172/efeefffffffffdg22/effeg27",
  "/cg60/dg13/dg33/dfdg47/bg56/bg262/eg15/dg23/cg25/eg38/cefffffffffccfffffddfffffffffddg",
  "12/dg74/cg17/bg58/effeg14/eg12/dddg35/dg15/dffeg149/bffffffffbg32/dfffffffffbg10/bffbg",
  "58/ddg10/d9ffefdeg10/d9g37/efeeg17/aeffffffffbfaffffbg91/effffffffeg18/dfffefffefffffd",
  "g21/dfffffcff"]

/-- Packed bitset 28 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask28 : Nat := sunMask% [
  "g68/ddg83/efffffdfdg15/dfffffffdg63/dfffffffefffffffffdg17/cg35/eg19/eg23/eg25/efefeg5",
  "3/eg17/efffffeffefffffbg14/dffeffffffffeg20/efffffeg18/eeg28/8ag23/eg12/dg14/cfffffeg1",
  "62/bg30/bg15/efffffebg151/bg11/dfffffffff9fffefffeg27/dfffffffbg233/eg26/df9g17/bdfedf",
  "dg27/dg24/eeg24/bff8d9ffffdddg11/bffdcdg11/9g56/efffeg31/efffeg177/ecg10/bg22/ecg17/bg",
  "10/eg48/bfbffffffffbdg10/bg36/dffffbffbg41/bg56/bg277/dg14/effcg71/cefffffffffddfffffd",
  "dg23/dg74/8g17/bffffffffeg26/efffffag16/effeeg13/efffffffffeffdddg27/dfffffffdg15/dg19",
  "4/dg20/bg61/ddg10/d9ffeffeg10/ddg37/efeg17/efffffffffebfbffffbg100/eg18/dfdfefcfefffff",
  "dfffffdg15/dffffeeff"]

/-- Packed bitset 29 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask29 : Nat := sunMask% [
  "g68/ddfffffffffdg19/dg39/dg19/9fdfffffffffcfffdfdfbfffffdfdfffdg55/cfcfefffefeffffffff",
  "fdfdg15/cfefceg24/efffffeg19/eg21/efbg20/eefffefefaffeg50/eg13/dfcfeffffbefdecdfffbdfd",
  "fffffffdedfdfded9ffdfffeg20/ecffffeeg43/bfff89g21/bfdbg10/ddg15/effffaffbg159/bg17/bg1",
  "2/bg15/eefffffbg143/dfeffffbbfff9fffffffdfffffffff9fbfffbbag11/dfffbg11/dfffffffbg39/b",
  "fbfffbbg16/bfffffbbg16/bg64/bbffffbbg10/bffbffbfbg11/bg15/bg52/dffdg18/dfcbfdg50/efeg2",
  "7/e8dfffffdfffffffffefefbfe8ffbg35/bg31/cfcfeg31/dfcfeg177/edfffffbbfdffffffbbg10/bfff",
  "fda8g28/acg47/afbffffffffbdg10/bfffffb9fbg27/dffffbffbg152/dg32/dg20/dffffffbfbg151/dg",
  "17/dfffffcffdg70/edffffffffdfddfffffddg23/dg65/efffffffff8g17/efffffafeffcg12/bg10/aef",
  "fffaeg15/efffeg23/efddddg14/ceffdfffffffddffffdffdg15/dfffffeg154/dff9g15/bbfbfffbbffd",
  "fffdg20/bg40/cfddg17/ddfffffffdfff9ffeffffeeffefdffddg37/efeg15/dfcfffffffffcdfdffff9d",
  "dfffffffffefdfffbbg11/ddg14/9dg21/efefeg25/defffffd9fdffffffffe8fdfefcfefdfffdfdfffdg1",
  "4/dcffffffff"]

/-- Packed bitset 30 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask30 : Nat := sunMask% [
  "g68/ddg29/dg61/dg15/dfffffffdg63/dfffffffefffffffffdg17/dg55/eg23/bg25/efffeffeg50/eg2",
  "3/effeg20/dg11/eg71/bfff9bg36/dg183/bg30/bg15/effffffbg151/bg11/dfffffffff9fbfffffeg11",
  "/dfffbg11/dfffffffbg39/bfbfffbbg16/bg23/bg102/bg15/bg74/dfeffdg80/e8dg19/bg113/eg178/d",
  "g27/bfffffedg28/adg58/bdg10/bg36/dg399/effdg82/ddfffffddg23/dg75/dg41/bg10/ag22/efffeg",
  "23/effdddg51/dg215/bg61/ddg11/9ffeffffeeffeffffddg37/eg84/bg53/eg18/9fdfefdfefffffdfff",
  "ffdg15/dffffffff"]

/-- Packed bitset 31 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask31 : Nat := sunMask% [
  "g139/dg47/dg59/efffffffffeg83/eg56/eg50/eg13/dfffffffffeg19/dg11/dfffeg75/b9g220/bg30/",
  "bg15/effffffbg150/bbg21/bfbg21/bg59/bfbffffbg16/bg23/bg174/dg104/e8g20/bg41/bg257/bg56",
  "/ag48/bfbffffffffbg11/bg197/dg53/dffffffbfbg262/dfffffdg129/eg12/bg10/eg26/eg23/effdfd",
  "g32/dg18/dg163/9g51/bg40/cffdg17/dg12/bfffffffeeffefdg41/eg17/dg12/dfdg51/9g22/efffeg2",
  "6/eg28/dg24/dfffffffff"]

/-- Packed bitset 32 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask32 : Nat := sunMask% [
  "g68/ddg29/dg59/9fdg15/dfbfffffdfffffdg57/dfffffffeg27/cfffeeg24/efffffeg19/eg49/efefeg",
  "53/eg17/efffffeg23/dg11/eg71/bfffcbg21/bffbg11/dg15/effffaffbg159/bg17/bg12/bg15/eefff",
  "ffbg151/bg11/dfffffffff9fbfffbfag11/dg15/dfffffffbg262/dg18/dfebfdg50/efeg27/e8dfffffd",
  "g13/bff9ffbg35/bg31/efffeg33/eg179/eg16/bbg16/a8g28/acg47/bfbffffffffbdg10/bfffffbbfbg",
  "27/dffffbffbg391/eg74/dg10/ddfffffddg23/dg101/eg26/afffffag16/efffeg23/effdddg51/dg186",
  "/bfffffffdg20/bg40/efddg17/ddg11/9ffeg13/ddg37/efeg17/efffffffffefffffffbg17/bbg27/bg5",
  "3/eg18/9fdfefcfeg26/dcffffffff"]

/-- Packed bitset 33 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask33 : Nat := sunMask% [
  "g159/bg11/eg75/cfffffffffeg31/dg25/efffffeg19/eg44/eeg61/eg13/dfeffffffbeg19/dg11/dg25",
  "/efffffeg43/bfffe9g52/efffffffbg159/bg30/bg15/eg158/bg21/bfbg81/bfbffffbg40/bg171/dffd",
  "g74/eg29/ecg16/efefbg41/bg249/efffffffbffffffffbbg46/aeg47/bfbffffffffbg11/bg44/bg152/",
  "dg53/dffffffbfbg259/dffdfffffdg100/bg17/eg23/bg10/effffffeg19/eg23/efddfdg14/deg16/dg1",
  "8/dg160/dg95/cffdg17/dg12/bg13/dg41/efeg15/dfefffffffffcdfdffffbdg45/9g22/efefeg25/def",
  "ffffdbg11/efffffffffdg24/deffffffff"]

/-- Packed bitset 34 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask34 : Nat := sunMask% [
  "g15/dffdddg12/dfffdfdffdffdffdfddg14/dfdffffdfffffdg16/dffdg20/ccdcfdeeeefeffffffccfff",
  "affffffefaaffdffdfdffffffcfa8f8dd9bfbce8df8ccfffcg12/df9ff9feeffeg18/eeeefeffffffdffdf",
  "dfcfffcfffcffdffdg14/cefeffdcedfcg25/cfcfcffffffbffffdfddffcfeeefeg13/efbfcaf8bg20/acf",
  "afefd9bfdafffffbg11/bf9ffdg17/dcffecfeeffeeffffffcefefcfefffc8ffacffffbfdfffffffefacc8",
  "effca8efff8ffffffbffbg15/efedg12/dfedcedfecdg22/dceffffdg15/effeg12/dg20/cdedffffffddf",
  "ffdffdfdcecdcddffffffeefefeffffffdfddg14/ccfffcg13/efffeg19/ceefcffffffbfffffccfecdfcc",
  "cecg24/bff9ddg12/ecceceffffff8cff8cg12/dfcdfffcedccfffffffdfff9ddfcffddfcfeffffff9dfaf",
  "8fdf9f8dfedff9f99fdffffffddaffaffffff9f89f99dfffcbfbbffffffff9ffff9fdeefcg18/dffcfcfff",
  "fff8cf8f8fcfff9afbfffdfbffdffffffcffcfeaefefaffffffaeg16/dffdfcfcfefcffffffdffffdfffff",
  "fdfffddfffffffdffddfffffddfffdg13/ddffdfddffdfdfffffdfffdg13/dg10/dg11/bffffffddfdddg3",
  "6/ddfddd9dffdf9f99fd9dffddg12/9f9df9fffddffffffffdffffecdfececffccg13/cfffcbf9f9g13/ed",
  "bfacac9f8efcfffcg20/dffcffdfddg11/9fffcfeffcfccg15/dfaff8d9fffddddfffffffffefaff8e9ag1",
  "0/8cg20/efeeffffffddg10/eefeffffffffccfffcfcfffeg18/effefeccdefefddfffeeg16/dfdffdg19/",
  "cdffcfecg14/8fcfffcff8g16/cffffffaffafc8ff9fffffcffbg11/8ff8fccg16/ddfefdffcedffffff9d",
  "fee9fdfff99fc8ag13/ddafb9bd8aeb9f89f99dffafbffbffffffff9f8g15/dffffdffffffdfeddeg24/df",
  "dddfffffffcfffdcdfdfdfffffffeg17/dffdfdg22/dddfffddffffffdfffddfffffbbfffff9g15/df9fbf",
  "bb9fbf9bg18/dffffdg12/9ffff9ffffffdffffdffffffdff9f9fffdfdff99ffffbbg14/dfdffffff9f99g",
  "17/9fddfdfffdfdg114/bffffbfffffffcffcdffffffbffffbfefffbffffcfffffddfffffffdffcfffffff",
  "bcffc9beffeg13/bffff9fcffcdffffffbffffbffffffcefcfcffffffcdffc8fffdfd8ff8cf9fffddfffff",
  "fccf8d8ffffff8cfdf8aeffeebg11/9ffff8g17/dffffffcfcffeffffffccfffffcffff8f8g15/eeaffeae",
  "fffefcfffcffffffbfbfffffffffbfaffeffcg15/cefddeeeeffeffffffdcfffffffffcdfdddfffdfddfff",
  "ffffeefeeffffffddddddccffceg12/dfdffeg120/bffffffdfffffffdfdfffffffdfff9fdfffdbfbg17/b",
  "bffbdfbfbbdf9f9bdffffbfbbffffffffbfbffbg24/dcefdffffffffcfcdffefbfbfffffffffdddfffffff",
  "efffa9dafdeffffffdcffddbg11/dffdfdg18/eefeeeeefefeffffffaefaeeffffffefbfafbfbbg14/bfbb",
  "bfaebfaefeffeeg12/bg29/ecfcfcg18/cfedfffffffdfffffffcecfcecfefeddfdfdcdfffcg15/dfcffec",
  "ff"]

/-- Packed bitset 35 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask35 : Nat := sunMask% [
  "g121/efeg14/eeg10/effeg57/eg70/eeffffffeg28/efeg19/eg48/aefffeffffffafffffbg35/efffeg1",
  "3/effefeffffffaffaeffffbg14/afffefeg11/bffbg17/eg15/efeeg50/effeg68/efefeg43/efffeg19/",
  "efeg14/eefeg32/bffbg26/aeffbeg14/effffeg52/bfbbg32/bg53/eefafbffffffffbfffffbg16/eg10/",
  "aeg23/eg233/efffeg24/bfbg21/aebffffffffeg23/eg50/afbg18/bffbfbeg10/beg55/efffeg31/efff",
  "effffffeeg63/ag32/affeffeg67/eg35/eg27/eg87/eg71/bfffffbg17/bfbfbg288/bg67/eg34/efffee",
  "ffffffeffeg26/effffeeeffeeg66/efeg21/ag17/bg36/eg17/eg47/effeeg17/eg149/bffffffbfbg21/",
  "bg11/bfffffbffbg10/bg75/bfeffefffffffeffffbg35/eefeeeg12/afffeeffffffefbfafbffbg14/bfb",
  "fbfefffeefeffeeg66/efeg21/eefffeffffffeg26/eff"]

/-- Packed bitset 36 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask36 : Nat := sunMask% [
  "g33/dffffffffdg23/dfdffffdg22/dffdg38/ccg13/effdffdfdffffffcffcffddfffffffffdccfffcg54",
  "/dffdfdg12/dg18/efefffdg31/eg19/eg21/bfeg24/eefafeffffffeg41/effeeg13/cffefffffffedffe",
  "cg17/cdcfffcffffffdfffffffffbg17/eg15/efeeg28/ceg20/effeg12/dg20/eg34/efefeg24/ccfffcg",
  "13/efffeg20/eeg14/eefeg35/bg26/eeffaeg20/eg144/8f8fffffbffffffdfbffdffffffcffcfeeefefe",
  "g24/dffdfdg239/eg23/eff9f9g17/bcfd9f9ffdfffdg20/dffdg21/eg28/8d9ffffdddfffffffffefbff9",
  "f9g11/8dg55/cfffdg24/effeffecfefeg71/efffffeg19/dffffffeffefddffdg26/eg34/dfeeg10/bg16",
  "/affffdaag17/bg10/bg60/dg47/dfdg36/dg10/bffffffdg15/dfdfffffffffdg19/dg279/ddfffffffdf",
  "feg77/ccffffffdffddfdfffddffffffcdfcdeg11/deeffeeg54/eg11/dg17/effffeeffffefdg24/bffff",
  "feg16/efffeg13/efffffffffedfdddg14/eefeefffffffddfffdcffceg12/dfdg152/9ffffffffbg17/bb",
  "fffdfbfffffffdg20/bg40/cfddg17/ddg11/affeg10/cffddg15/dfdg18/eefeeeg12/effag12/effffbg",
  "17/bbffffffffeffeeg66/dfeffffffffdffffffffecfdeefefefdfffdcdfffcg15/dffffeeff"]

/-- Packed bitset 37 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask37 : Nat := sunMask% [
  "g123/eg19/effffffefeeg14/efeefeg12/effffeg23/eg45/eg21/eg35/efefeg17/eg26/ebg20/befffe",
  "ffffffafffffbg35/effeeg25/affafffffbg11/afebfffeabffffbg27/eg17/eeg28/eg24/eg68/efeg45",
  "/eg79/bg30/bg58/bg31/bffffffbffffbbfffffbfbbg53/afbg14/bg12/effbefffbg31/eg186/bg46/ef",
  "ffeg26/bg19/beffffbeg53/eg26/ag20/affbffag11/eg55/eg28/effffffeg10/eeg63/affffffffeg23",
  "/bffaffbffffffffeffbg56/bffffffbfffbg18/bfffffbbffffbbfffbg90/eg12/eg71/bfffffbg23/bfb",
  "fbbg281/bg36/bffffbbeg23/eg46/bffaffbg12/efafaffffffbffffbbeffeeg84/eeffffbeg16/bg35/e",
  "eg17/eg29/eefeeg12/eeffeeg167/bffffffbfbg17/bbffbffffbbffffbbfffffbffbg88/bg10/eg40/ee",
  "feeeg30/bffbg14/bfffbffffffffeffeeg66/efeg17/eefffefffeffffffeg26/eff"]

/-- Packed bitset 38 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask38 : Nat := sunMask% [
  "g18/dddg12/dg32/dfdffffdg46/eefeffeefefeffffffceg13/effdffdfdffffffcffcffffffffdfffffc",
  "efffcg23/eg20/eefeg43/efefffdg31/effffffffbg10/eg27/bg20/aefafeffffffafffffbg34/dfffee",
  "fefffeeffffffcg11/bffbg19/c8fffcfbffffbffffffbffbg17/eg17/eefffddg23/eeffffdg18/eg12/d",
  "g22/efffffffddg11/cdcdffffffffeg47/eg79/bg30/bg43/dffdffffffffdffff9g12/9fbdfdg11/bfff",
  "fff9fbff9fffffdbfbg54/9fbg12/dfbfffffffffcffcffaffefbg33/eg121/bffffffddfdddg36/ddfddd",
  "9dffdfffffff9dffdg32/dfffffeg30/bfbg17/affd9f8ffdg54/dfcdg20/afffffddddg11/bffbfdbg11/",
  "dg22/efffffffddg11/efeffffffffcefffdg24/effefeccfeffffffffeg42/efffefeeg14/dg25/cfffff",
  "ffffefddffdg46/efdfffedffffff9fffe9g29/bbf9ffb9ffff9g41/dffffffffeddeg27/ddfffffffefff",
  "dg13/eg47/dfffddffffffdfffdg13/9g17/dfffff9fff9bg265/effddg28/ddg10/cg41/efffffffbffff",
  "bfffffffefcfdg18/bfffffbg11/cdf8d9ffffff9ffff9aeffeg85/efffffaffffffdg10/bg35/eefffeee",
  "effeffffffdeg20/ddfffffffeefeeffffffdddfddccffceg153/dg13/9ffffffffbg17/bbfffdfbfffdff",
  "f9ffffffffbg40/dg11/efddg32/dbfdffffffffcffddg36/eefeeeeefefeg24/bffbg14/bffbbg55/ecff",
  "fcg20/effffffffdfffffffcfcfceefefeddfffdcdfffcg21/eff"]

/-- Packed bitset 39 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask39 : Nat := sunMask% [
  "ffffffdg11/dddg11/ddffffffffdg23/dfddffddg22/dffdg14/dffffdfffffffefefeffffffbeg13/eff",
  "9ffdf9ffffffdff8ffbffbff9ffff99efffcg12/9ffff9fffffeg18/efeeeeffffffececcfffefeeffffff",
  "dffffdg12/defccffdfffdg18/cffcfffffeefffffffbg10/eg18/afebfffffbffbg13/eaffaefafeffbff",
  "fag17/bfbg15/dffffdfffffedfffddffffffeffc9fffffbe9fff9ffffdf9fffffffffddc8fffdfbffffbf",
  "fffffbg11/affefbfffefeg15/eefffddfdg14/effffffeeffffdg16/cfeg12/dg14/ceffffefefffffffd",
  "dfffdffffeeecdccdfffffffeccffefefeeg18/ddfdddfceg10/effeeg12/cfccfdffeefeffffffbffffbf",
  "ffeefffeeeeg24/bffbfbg15/afeffffffafffaeg12/efeefffffbfefffffffdfff9ffffeefdfcecffffff",
  "fdfffffffffaffffeffffdd9g11/afffeeafffffbfdffccg15/cf9fffefeg18/edffccfffffffff88fafff",
  "faffffffdfffd9ffffffcfb8faaffafag24/cffcfdfffeeeg223/dfffffffffefefffcg16/aeff9f9g18/c",
  "fd8f8efdfffdg20/cffdffbfbg14/efffffedfcdg20/8f8fffdddbfffffffefed9ff8f8bfffffffefffdg1",
  "4/efffffefafffffffddfffdfffffffefeffffffffecfcg26/effefcccfcffffffffeg17/effeg25/edfcg",
  "11/efffffeffeg18/ddfffffdefffdddffddg19/efffffeg14/9ffffefffeeefffffffffeeefffefebfffb",
  "ffffb9dg11/dbffb8fffffffdffffdg15/acf9g12/bffffdffffffffedccffffffffefefafebebffffffbf",
  "bddbffffffefafcfbfb9dbffffffafffeg13/bffdf9ffabeeg13/effffceffddffffffafff9fafffbbffff",
  "ff9g11/eeffffceffff9fff9b8eff9dg12/cfffffffffbfffffffdffffdffffffdfdg12/b9fffffffff9bd",
  "fffbbfbg22/999fffdg13/9fdffbfffbbg131/ddg29/dg10/cfffffeg30/dffffeg20/cfcfdg10/cffffff",
  "fdfffdfffffddffffffcffcddddfdffdffffdeeffeg22/eeg31/aff9ffafffff9ffbffbg11/efebfeafabf",
  "efddffd9fffffbffbffffffffafafffffaffeg13/efffeeeeffeg12/efefeedfdfdg14/cefecffffffdddf",
  "ffccffceg12/dfdg20/9g18/bff9dfbffbfb9fffdg13/dffbf99ff9fbfffffbdffffdbg11/dffdg29/dg20",
  "/dg20/dffdffdffdffffdg18/dg30/dfdddfffffffce98fffefeg11/ddg10/aaffefaffffffffcff8dg15/",
  "cfdg19/efefeeefefeg18/dfdfdf9ffbddg12/bffbbf9d9f9dfeffdcffbfffffffff8f9dg26/edfefcg18/",
  "dfeffffff9fdfffffffcf8fccefcfeddffffedfffcfffbg11/cffffffff"]

/-- Packed bitset 40 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask40 : Nat := sunMask% [
  "g33/dffffffffdg23/dfdffffdg22/dffdg56/dffdfdffffffdffcffffffffdffffddefffcg17/dg39/dff",
  "fffffeg25/efefffdg25/efffffeg19/eg44/eeffeefefeffffffeg46/eg12/effedffffffedfffdffffff",
  "dg11/dcfffdg28/efffffeg18/eg28/eeffffdg18/eg12/dg15/effffeg34/efefffffffeg18/ddfffdfdg",
  "11/efffeg12/cfdcfdffeeg17/eg35/bg17/bffffffffefffaeg12/efeeg149/ceffffffbffffffdffffdf",
  "fffffcff8feeffafag24/cffcfdg262/eeff9fdg18/cfd9fcg27/dffdg19/eg30/8f9ffffddffffffffefe",
  "fbff8f9bfffffffefffdg55/cg28/effefeecfeg179/eefffffebffffffffbbg16/bag28/acg59/dg47/df",
  "dg158/dg32/dg18/dfdffffffbg163/dg16/eg71/cfffffffdfffdfffffddg18/dffffdeeffeg55/eg11/d",
  "g17/effffeeffffefdffffdg17/efafffffag16/efffeg22/eedfdfdg14/cefecffffffdddfffdcg16/dfd",
  "g159/dg29/dffffdg18/dg42/cfddg17/ddg11/affeg10/cffdg16/cfdg19/efeg26/dfdfdfdffbddg15/b",
  "bffffffffeffdcg12/cffdg50/dfeffffffdfdfffffffffcfccefefeddg25/cffffffff"]

/-- Packed bitset 41 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask41 : Nat := sunMask% [
  "g19/ddg45/dfdg27/dg30/efefeg24/dffffbffffffdffafffffbffdfffffdefffeg23/eg30/ecffffffff",
  "feg24/defefffdg25/eg25/eg44/eeffeefeffffffffeg19/bg26/eg15/efffffffeg11/bg45/efffffffe",
  "g20/dg24/eg52/ceffffeg21/ecdefffffffffefefffffffeg18/ddfffffcg11/efffeg12/cfceffffeffe",
  "g15/eg35/bfbg15/afeffffffeffffeg12/efeg135/eg14/efffffffbffffffdffffbffffffcffafbeffaf",
  "ag24/cffeg243/eg24/9g22/dag52/eg30/effffffffbg11/bffaffbfffffffeg47/efeg38/effeffcdfeg",
  "26/eg160/bffffffffbbg16/bbg28/bg32/eg17/bffffffffbffbffffffffbg41/bffeg152/9bg50/dfdg2",
  "44/efeg20/dg29/dg65/eg11/dffbg14/efffffeffffefddfffdffffffffbffffffffefefffffaffeg13/e",
  "fffefeeffeg17/edfdg16/cefffffffffdfffffdcg16/dfdg159/dg29/dg23/dg30/dg11/cg33/bffeg10/",
  "cg46/eefefeg18/dfdfffdffbg17/bg13/eg12/cf9g27/edfefeg18/dfeffffffbg11/affcefefeddg13/b",
  "g20/"]

/-- Packed bitset 42 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask42 : Nat := sunMask% [
  "g18/dddg11/ddffffffffdg23/dg89/dffdfdffffffdffdffffffffdffffddffffdg42/efeefefffffffff",
  "dffffeffeffffffdg17/defefffdg40/bg10/eg18/efeffffffbffbg17/aefafeffffffag35/dffffdffff",
  "feg12/efffdffffffeg11/9g10/dc9fffdg13/bg20/eg17/eefffddg23/eeffffdg18/eg33/efeg20/cdcd",
  "ffffffffefdffefeg40/eg34/bffffffffeefffeeeeg24/bffbg26/afffaeg21/bfeg23/cg17/eg23/afff",
  "ffag11/cg23/eg33/dcfeg11/dfffd9ffffffcfb8feeffafag33/eeeg223/dg32/efff9f9g20/dffcffdg3",
  "0/bfbg23/eg21/efdffffddbg11/bffffcbg11/dg30/ddg11/efeffffffffeefdg26/effefeccfefffffff",
  "feg46/eg14/efffffeffeg19/dg11/ddffdg41/9g38/bdg12/dbg11/dffffdg36/dffffffffedfeg14/eg1",
  "2/dg10/eg63/ceffddffffffefffdg13/9g11/eeffffceffff9fff9bceffddg22/bfffffffdffffdffffff",
  "dfdg13/dfffffffff9bdfffbbfbg22/999fffdg22/bbg131/ddg29/dg10/dg62/efcfdg10/cfffffffdfff",
  "dg13/cfffddffffffdffffdg63/dffefffff9ffbffbg11/efebfeaffbfefdfffd9fffffbffbg16/ag16/ef",
  "ffefeeffeg14/effedfdfdg14/cefecffffffdddfffdcffcg154/dg20/dg23/dfffffdffffdg49/dfdg11/",
  "ddg44/dffdg43/eefefeg18/dfdfdfdffbddg12/bffbbf9fdf9g49/effefcg18/dfeffffffdfdfffffffff",
  "cfccffefedfffffeffffcg24/"]

/-- Packed bitset 43 in the quad geo3r06neg z certificate. -/
noncomputable def certificateQuadGeo3R06NegZMask43 : Nat := sunMask% [
  "g32/dg33/dg47/dg41/9g11/dffbfffffbffdfffff9g59/ecffffffeg27/dffefffdg70/efeffffffbffbg",
  "17/effaffffffffag35/dg11/dg47/dg17/bg38/effffdg24/eg58/eg22/cdefffffffffeffffefeg22/dg",
  "17/eg24/eg18/eg53/effffffffeg60/dg94/eg17/eg11/dg11/cffaffeffag261/dg36/9g28/dg30/bg16",
  "/efffffeg24/eg34/eg24/efffffffffddg11/efeg38/effeffcffeffffffffeg187/bbg17/bg164/ceg10",
  "/efffffeg11/9g11/eeffffcfffffdfffffceg34/dg13/dg23/9fffffbg27/dg264/cfeg20/dg17/cg11/d",
  "g65/eg11/9ffbffbg11/efffffeffbfffddfff9fffffbffbg16/bg16/effffeeeg15/efefffdfdg16/ceff",
  "fffffffdddfffccg70/9g35/dfffffbg65/dg23/dfffffdg54/dg11/dg47/dg46/eefeg20/dfdfffdffbg1",
  "7/bffdf9g11/bg39/effeg20/dfeg18/effcffeffdg35/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R06NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R06NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R06NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R06NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R06NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R06NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R06NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R06NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R06NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R06NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R06NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R06NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R06NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R06NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R06NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R06NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R06NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R06NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R06NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R06NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R06NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R06NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R06NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R06NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R06NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R06NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R06NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R06NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R06NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R06NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R06NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R06NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R06NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R06NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R06NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R06NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R06NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R06NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R06NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R06NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R06NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R06NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R06NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R06NegZMask43
private noncomputable def m43 : Nat := (sunMask% ["g3240/"])
private noncomputable def m44 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [35100, 25296, 25244, 20097, 217021, 8190, 32659, 39168, 224024, 25798, 35530, 204291, 184394,
    115829, 8386, 20523, 203212, 51857, 20704, 79603, 104138, 59193, 217494, 79298, 109872, 39227,
    91180, 35655, 20366, 150920, 59361, 163162, 59404, 20693, 95864, 93021, 142168, 20386, 27518,
    181814, 156683, 288319, 35881, 51663, 183634, 150854, 207939, 247955, 21664, 25939, 228227,
    230674, 21533, 21144, 93049, 48058, 52627, 82923, 224124, 107499, 76024, 110338, 228222,
    151034, 154585, 1435, 75047, 102669, 39548, 1180, 1614, 145518, 168446, 60350, 9662, 107484,
    26350, 21260, 123116, 236930, 9981, 229252, 150960, 1516, 52616, 82282, 218646, 59791, 110383,
    154813, 120650, 9393, 70845, 31935, 154594, 28761, 189010, 168730, 110101, 241871, 145609,
    27730, 85621, 94476, 1598, 38802, 810, 206496, 203400, 109995, 35679, 230819, 32920, 70974,
    110183, 230697, 70810, 145406, 147517, 155264, 166714, 248693, 60775, 71845, 94520, 208051,
    122406, 37200, 131561, 236577, 47464, 173941, 37289, 111282, 45888, 288799, 23214, 172333,
    230473, 217289, 165809, 102716, 72452, 85702, 4800, 242100, 265532, 75331, 229094, 10441,
    23069, 260720, 185119, 40131, 157823, 100513, 102798, 29629, 131457, 147010, 91450, 274112,
    21203, 76088, 60109, 192729, 74808, 151040, 138377, 104563, 156959, 22453, 35709, 166545,
    103121, 11348, 219718, 138916, 105025, 107782, 53777, 83654, 184602, 163654, 237725, 37409,
    199861, 2617, 37441, 94698, 96470, 55069, 53985, 3957, 286372, 62337, 33889, 87295, 152251,
    147095, 191384, 257182, 243923, 2846, 119262, 163959, 204912, 72951, 229464, 111793, 26954,
    139039, 263161, 166118, 104197, 164012, 86727, 154176, 33964, 40369, 96839, 48703, 93508,
    224131, 268549, 172368, 199478, 180456, 172416, 55846, 212603, 11389, 100669, 11969, 256636,
    138024, 217699, 84996, 199536, 34124, 172484, 95365, 105047, 108937, 258877, 112250, 53826,
    229286, 54953, 172542, 3778, 87238, 206116, 179113, 3857, 193476, 123230, 212182, 80983,
    47503, 117234, 23525, 79419, 199285, 158637, 77646, 63365, 122133, 50085, 12422, 117302,
    72903, 152372, 242079, 232165, 191396, 191423, 191495, 225072, 204957, 49028, 46441, 62744,
    263482, 37709, 103503, 96706, 139044, 83856, 156551, 263242, 116711, 147381, 2941, 111994,
    146566, 152625, 37756, 14024, 232531, 95404, 73041, 56062, 50340, 185213, 232356, 11621,
    73078, 129913, 252269, 218227, 122575, 214323, 157977, 163856, 208524, 75504, 13287, 144686,
    285312, 224737, 235068, 219680, 40688, 78156, 108965, 236164, 193356, 154113, 112455, 156813,
    276068, 235611, 22909, 163788, 56036, 218259, 83894, 30629, 30650, 261263, 63727, 37177,
    30687, 252559, 132143, 158867, 186138, 214574, 208682, 291889, 30747, 290586, 319789, 303738,
    87508, 64315, 221828, 181095, 274283, 169691, 237319, 324235, 249984, 314658, 236839, 323279,
    208876, 101843, 73306, 324251, 98190, 327705, 324263, 238049, 64789, 200276, 155409, 284327,
    310778, 302681, 321521, 179412, 250108, 198116, 272523, 164280, 314010, 290166, 65280, 256464,
    23918, 249465, 237227, 193992, 65506, 305998, 246522, 169926, 200541, 65661, 317537, 159793,
    284867, 291970, 220139, 91890, 154232, 87941, 264182, 264213, 269962, 182681, 271230, 241114,
    283848, 126631, 319663, 281423, 252969, 181317, 238693, 325386, 161306, 215466, 89343, 305595,
    305605, 305626, 89362, 89431, 7382, 134265, 318978, 308928, 255192, 134298, 275338, 283411,
    89626, 134334, 293548, 259374, 50569, 7558, 261227, 44224, 297284, 319926, 215608]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [57758, 260632, 295056, 44342, 137766, 226971, 294063, 273061, 140958, 165651, 7740, 149437,
    201897, 313088, 243228, 44453, 177664, 157263, 180536, 68243, 285679, 305699, 44542, 270390,
    255556, 255582, 275514, 154460, 270406, 234220, 271841, 321799, 305747, 251323, 306499,
    328510, 255710, 294410, 270505, 260376, 320377, 187914, 115018, 257546, 307554, 58196, 118859,
    185254, 245307, 165077, 167086, 328169, 167717, 210441, 58249, 309707, 115114, 210448, 227303,
    289693, 299193, 273673, 99134, 171402, 278948, 162248, 221184, 213793, 183210, 34902, 192415,
    95113, 192425, 167828, 167852, 304162, 268980, 99325, 222885, 171505, 181393, 243635, 312731,
    127539, 173381, 18660, 279003, 297463, 162509, 264968, 313665, 44984, 321705, 300200, 31537,
    257361, 227580, 221307, 202725, 106981, 239128, 45178, 290101, 318074, 247705, 323568, 302835,
    207642, 24973, 311282, 243742, 311311, 99657, 227657, 265096, 69406, 82414, 178477, 276636,
    167951, 180131, 294974, 301515, 299656, 153776, 99825, 104049, 227846, 270903, 288173, 178661,
    309833, 301558, 45432, 282490, 19708, 251746, 69598, 157458, 178732, 263094, 128058, 74440,
    48285, 328522, 69665, 178760, 135229, 253203, 150579, 213331, 100077, 163033, 171751, 150676,
    150693, 303500, 249142, 279119]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 92303, 8101, 84742, 207109, 51612, 35866, 69967, 32251, 184047, 115801, 35162, 75814,
    129777, 35553, 8253, 74700, 27321, 20233, 168004, 27461, 20591, 109784, 75913, 28325, 118606,
    70271, 82198, 35139, 35547, 703, 48010, 51803, 95123, 277985, 70336, 8233, 8686, 219228,
    229192, 25778, 184936, 25616, 206321, 118567, 141180, 20467, 49544, 231900, 92331, 145532,
    100444, 51460, 28487, 8433, 104147, 9962, 231949, 252452, 8400, 79825, 184472, 45927, 92529,
    31727, 59738, 145005, 47235, 33668, 93431, 80415, 59231, 47338, 59764, 70674, 9007, 70946,
    52644, 82247, 21545, 145626, 33201, 79362, 21507, 3456, 180418, 118528, 39523, 138211, 79212,
    47410, 76108, 218206, 141235, 53128, 59585, 204620, 39606, 151200, 46221, 80512, 269134,
    103102, 218534, 236061, 239365, 194218, 40395, 1924, 2302, 198833, 26217, 86326, 97062, 80900,
    29873, 208197, 87323, 33267, 29412, 9536, 22950, 31807, 192705, 82945, 59714, 91490, 138162,
    39823, 163250, 257663, 110040, 38739, 83416, 61893, 76183, 191189, 109425, 92516, 138270,
    3424, 257581, 145828, 252499, 253982, 230368, 10161, 29612, 47474, 23285, 83576, 240935,
    138658, 86972, 189839, 103345, 147070, 2785, 175509, 46377, 47801, 116668, 4225, 22014,
    122162, 41541, 231352, 71195, 52796, 59993, 121689, 9327, 70903, 52580, 217977, 39553, 212525,
    93542, 71734, 108906, 151377, 131806, 61341, 61406, 116872, 281570, 40543, 285100, 71451,
    263198, 111259, 204684, 36892, 123173, 72011, 61600, 96997, 185177, 189233, 48879, 204828,
    3726, 158364, 63210, 37456, 105128, 147035, 143160, 97270, 136806, 2773, 131901, 81013,
    158615, 232574, 87334, 77657, 34322, 77672, 26905, 249819, 96628, 4248, 280438, 186087,
    111687, 236962, 96649, 155289, 295221, 83803, 237770, 197247, 55532, 83881, 190633, 86792,
    146663, 64088, 290333, 256671, 289093, 93885, 235957, 237960, 194119, 33372, 64666, 155404,
    108097, 132418, 310905, 280589, 200349, 225574, 303871, 98389, 98409, 250120, 182661, 229922,
    321267, 161583, 142640, 164877, 281122, 203955, 17083, 288747, 17251, 251263, 295471, 309008,
    156013, 268955, 90259, 74134, 171320, 183149, 103958, 106828, 262957, 290234, 50716, 90748,
    320387, 119986, 284208, 58742, 204080, 91060, 120248, 268724]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [28272, 32211, 203132, 27246, 271502, 94356, 230852, 8220, 25378, 52054, 75997, 91406, 82793,
    25448, 145423, 91474, 25974, 279485, 53662, 60375, 48496, 60119, 71218, 151326, 70990, 108594,
    118196, 136751, 269246, 60741, 246254, 12055, 13244, 180476, 4136, 136274, 96873, 3032,
    261707, 191515, 327626, 98286, 276225, 128837, 178781, 163067]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [32211, 240046, 85093, 189159, 230852, 8220, 32437, 25349, 91474, 82793, 39571, 1325, 145423,
    38933, 91406, 27674, 75997, 52890, 978, 52485, 25749, 25974, 81989, 34024, 263777, 107880,
    4136, 207908, 237444, 25412, 163268, 71218, 168068, 181673, 136751, 269246, 60727, 224722,
    206762, 36855, 246240, 154111, 120021, 12055, 199584, 180476, 199317, 111771, 111188, 3032,
    14380, 30867, 327626, 318879, 182692, 89096, 314601, 276225, 181661, 308086]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [28272, 203132, 27246, 94356, 74561, 230852, 25378, 145152, 52054, 131119, 150933, 145423,
    95147, 71218, 279485, 118196, 181869, 53662, 217466, 48034, 21218, 118215, 60375, 1411, 48496,
    60119, 151326, 70990, 224165, 108594, 136751, 60741, 168454, 151526, 208457, 13108, 12055,
    240439, 136274, 261707, 125094, 30867, 98286, 215521, 244233, 321936, 173343, 178781]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [240046, 8220, 189159, 94356, 32437, 35910, 20805, 25349, 82795, 91474, 279485, 217466, 150933,
    28733, 52890, 38933, 91406, 34024, 978, 151326, 108594, 52219, 22559, 25412, 21218, 28684,
    48496, 70990, 224165, 152064, 157842, 246254, 13108, 100682, 12055, 112266, 199584, 63868,
    199317, 111771, 111188, 63584, 30867, 240781, 217396, 255310, 314601, 173343, 181661, 308086,
    234534, 322637]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 92303, 240046, 8101, 207109, 69967, 129777, 8220, 85093, 51612, 115801, 35162, 74700,
    75814, 35553, 25349, 8360, 28487, 27461, 20591, 27446, 189159, 75913, 32439, 224079, 35139,
    51803, 82795, 95877, 48010, 25778, 92344, 207908, 229192, 70275, 118567, 118528, 219228,
    150933, 36357, 8233, 92331, 141180, 39523, 1315, 59585, 252452, 184472, 231949, 150804, 25412,
    52485, 91474, 21545, 25974, 33267, 9229, 45927, 978, 59738, 283450, 129682, 8400, 75997,
    145626, 157614, 269134, 108594, 123818, 235542, 181506, 3456, 20467, 93390, 28684, 28733,
    52644, 25749, 218532, 51460, 91406, 48736, 2302, 40543, 1389, 121689, 9327, 27672, 70674,
    52890, 75057, 59714, 70946, 85590, 80512, 181673, 38933, 258725, 249277, 146727, 26546, 34024,
    26217, 10161, 80900, 189839, 2785, 208193, 71195, 52796, 59993, 79212, 47410, 76108, 31807,
    50921, 39553, 212525, 9361, 138162, 39823, 236061, 36679, 60332, 60719, 154374, 108906, 60727,
    83416, 60527, 61341, 61406, 241912, 152064, 116434, 2456, 252499, 181742, 22559, 240935,
    62206, 263777, 158364, 167320, 167239, 55230, 175509, 107880, 40815, 232464, 4248, 22014,
    199317, 111188, 21339, 47338, 52582, 71734, 151377, 131806, 61239, 109425, 41195, 39925,
    145824, 296857, 253982, 46074, 111259, 246240, 154111, 53694, 112097, 123173, 83576, 61600,
    96974, 189233, 13172, 316868, 93487, 3726, 75533, 111034, 2773, 62380, 81013, 46362, 46377,
    232574, 87334, 257758, 50269, 211286, 34322, 4227, 13463, 237543, 123471, 295221, 83803,
    111739, 41115, 286277, 231352, 22917, 97699, 138853, 112018, 62982, 63706, 97749, 64088,
    289093, 327305, 87620, 73258, 125244, 33372, 14380, 64666, 155404, 327626, 235191, 274417,
    200349, 318879, 225575, 33112, 136485, 240781, 229922, 231603, 229945, 283456, 114100, 212751,
    161575, 89524, 134285, 315052, 140913, 314601, 44360, 308333, 210180, 17251, 295471, 7884,
    266058, 268955, 202343, 98940, 252253, 195949, 307331, 74134, 171356, 101322, 229058, 216002,
    50716, 90748, 281319, 241181, 39098, 45200, 115422, 119986]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [84742, 32211, 228150, 8253, 184047, 45690, 32251, 168004, 70336, 20233, 277985, 31727, 109784,
    118606, 25616, 80415, 8686, 206321, 231900, 8433, 82247, 47235, 86326, 82206, 75891, 237444,
    208103, 145532, 163268, 218206, 145481, 103102, 194218, 269246, 81991, 304943, 206762, 29873,
    4136, 116668, 77368, 29412, 9536, 92529, 9962, 47722, 59764, 22950, 82945, 53128, 163250,
    33668, 288970, 3424, 257581, 151526, 285100, 230368, 263198, 40213, 278022, 111383, 208183,
    85990, 96997, 185177, 12055, 48879, 237616, 105128, 86972, 143160, 97268, 204702, 180476,
    96628, 96649, 237770, 111771, 197247, 3032, 93885, 235957, 182661, 182692, 288747, 309008,
    276225, 90267, 103958, 320387, 296455]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [204287, 32211, 20189, 8253, 228150, 91145, 51561, 45690, 32262, 71, 245084, 32251, 266585,
    79181, 168012, 59231, 143019, 120420, 277999, 185060, 217466, 21421, 82206, 39202, 75891,
    206321, 20805, 145532, 163268, 131125, 103112, 151399, 81991, 257581, 96118, 237616, 116668,
    32323, 29412, 116778, 208103, 47722, 218206, 92716, 85443, 168134, 194218, 93542, 4788,
    124058, 281570, 214410, 172415, 85990, 11995, 185177, 204702, 102439, 109458, 180476, 4136,
    83235, 50107, 152405, 131969, 237770, 235957, 214897, 65259, 234081, 234328, 296455]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [8253, 184047, 32251, 168012, 266585, 35910, 70271, 70336, 28325, 20233, 95123, 59231, 20805,
    27321, 39202, 109784, 277985, 118606, 218099, 25616, 31727, 80415, 217466, 8686, 229229,
    206321, 79846, 8433, 218206, 82247, 47235, 184936, 92529, 145532, 82945, 46221, 145481,
    103102, 9833, 110040, 33668, 3424, 281570, 48879, 29873, 116668, 29412, 9962, 22950, 141235,
    53128, 204620, 85443, 180357, 163250, 38739, 93542, 240202, 257581, 285100, 230368, 263198,
    40213, 53091, 96997, 185177, 105128, 86972, 143160, 97270, 147070, 63868, 96628, 206654,
    96649, 237770, 111771, 197247, 93885, 235957, 299059, 42245, 182661, 17083, 288747, 90259,
    175135, 181661, 320387, 324129]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [20275, 71, 32262, 266585, 168012, 28325, 245084, 27436, 109784, 59231, 20805, 32323, 277999,
    131125, 20233, 95123, 217466, 120420, 39202, 79846, 218099, 82247, 75891, 85131, 208103,
    28939, 1956, 151399, 120693, 203174, 29412, 108892, 70892, 163268, 85443, 52501, 145481,
    103102, 103112, 119010, 104773, 102439, 51220, 206654, 20966, 47220, 101684, 116778, 1145,
    47722, 26070, 204620, 92716, 180357, 39873, 4788, 124058, 40213, 53091, 278022, 214410,
    208183, 172415, 96997, 86972, 97268, 29873, 63868, 50107, 152405, 131969, 180976, 311625,
    299059, 179453, 182661, 44223, 264615, 322942, 215801, 90267, 243525, 298620, 296455]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [92303, 94352, 35162, 51612, 184047, 75814, 25378, 168012, 74561, 28365, 28325, 20591, 35910,
    20233, 35139, 75913, 184936, 145152, 28407, 203174, 70271, 35547, 95807, 8233, 228164, 102380,
    184055, 92331, 206321, 77116, 91159, 59257, 29093, 141180, 20467, 145181, 118606, 85246,
    25743, 70323, 130467, 95123, 20955, 70336, 25616, 47310, 229194, 280067, 102571, 25834,
    129310, 51936, 8686, 150933, 9962, 207705, 155075, 95147, 48034, 1411, 1299, 189004, 45927,
    49535, 39902, 151326, 100444, 157592, 951, 119785, 217466, 48494, 8433, 59585, 84824, 108594,
    165475, 110040, 33668, 219294, 53128, 82247, 145005, 103102, 222688, 21457, 75878, 181506,
    59231, 27372, 79825, 184472, 141235, 9007, 761, 70990, 849, 269134, 257663, 231949, 116427,
    157640, 180418, 261586, 95182, 527, 92448, 28733, 120072, 151200, 218534, 229229, 239365,
    33334, 181673, 38933, 181869, 219555, 172307, 59993, 21218, 93388, 138211, 47410, 35248,
    52890, 82945, 218206, 204620, 228319, 46221, 9872, 38739, 60332, 79362, 49591, 203506, 26453,
    3424, 2302, 48625, 79891, 145828, 40543, 30181, 252497, 26634, 263198, 100538, 22447, 10188,
    228413, 62016, 46119, 97062, 219668, 29873, 116668, 4225, 28684, 59764, 75057, 70946, 168769,
    84841, 52670, 9192, 22197, 71726, 141320, 76183, 92504, 268531, 242116, 83035, 48768, 138356,
    281570, 260669, 230368, 119821, 10624, 111253, 11264, 38831, 36892, 230880, 13108, 97082,
    80900, 116639, 48879, 142291, 34193, 3677, 54964, 158364, 230501, 86972, 103345, 111556,
    136806, 3995, 63868, 208197, 239440, 47801, 112390, 206591, 272361, 87044, 263808, 32997,
    155044, 172609, 37725, 203454, 223627, 79481, 27663, 60119, 22950, 217977, 25868, 198850,
    101756, 131806, 3501, 157842, 53091, 123173, 78013, 72011, 208457, 96997, 142701, 191441,
    219661, 111011, 219041, 189233, 97161, 158271, 112266, 48889, 63762, 230766, 3726, 182145,
    13881, 37456, 156792, 147035, 97270, 147070, 118365, 2773, 236140, 219115, 12318, 261607,
    232574, 40815, 62463, 96572, 240284, 112383, 77672, 77684, 35265, 249819, 96628, 104240,
    237543, 232480, 186087, 137966, 83803, 204930, 139022, 63963, 145865, 146486, 193706, 249951,
    86719, 168881, 104897, 242237, 174750, 105409, 254104, 63584, 83881, 94722, 208618, 63613,
    49849, 231352, 197631, 199404, 271921, 86792, 13688, 291884, 81206, 306291, 64088, 290333,
    326349, 93885, 206191, 283556, 269462, 232668, 41919, 328533, 64506, 30867, 315253, 155404,
    166925, 200349, 299059, 166947, 225710, 159810, 191869, 182661, 113837, 233807, 84508, 262391,
    79771, 279784, 218417, 296706, 7332, 275252, 231120, 161583, 245943, 134285, 164877, 244233,
    128682, 203955, 149333, 255310, 314601, 311184, 84601, 17261, 251263, 195797, 17397, 127048,
    90024, 149695, 297342, 202024, 7932, 156013, 260348, 157330, 266058, 328147, 288281, 312343,
    318375, 173343, 175135, 262957, 196059, 272111, 18772, 291264, 327610, 90748, 212434, 178293,
    234534, 74235, 69296, 180912, 99620, 49314, 322637, 289785, 253149, 284208, 49377, 193185,
    268452, 69465, 185321, 210903, 307431, 196874, 58742, 204084, 241669, 268724, 268074]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20091, 27246, 25288, 203132, 69967, 35866, 115801, 35553, 207109, 164, 118526, 703, 218171,
    51803, 25479, 74700, 108590, 27321, 74648, 145423, 80512, 76912, 181685, 39368, 52813, 92529,
    48496, 71099, 70942, 91490, 163250, 104230, 79212, 52605, 21177, 36714, 71385, 219610, 83576,
    63487, 12646, 41541, 80415, 104147, 277985, 29412, 39523, 9327, 118215, 60375, 70903, 166084,
    70674, 71081, 71681, 131119, 39606, 61893, 266410, 61406, 172272, 198833, 141532, 100682,
    240439, 55980, 111570, 131901, 87323, 72879, 63407, 163972, 131998, 245047, 94394, 129467,
    62957, 261707, 125094, 314488, 250120, 321267, 114224, 321936, 295471, 243276, 309008, 90259,
    288266, 74134, 323479, 221511, 91043, 298640]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [8101, 25288, 69967, 35866, 35553, 207109, 115801, 27436, 28487, 27321, 25778, 79248, 74700,
    51803, 33267, 118567, 25479, 219228, 104417, 118528, 20805, 92529, 283450, 104230, 49544,
    108590, 48496, 80512, 39202, 138162, 33201, 52159, 28974, 34024, 79212, 70674, 91490, 157623,
    236061, 163250, 36714, 93431, 191189, 61341, 3456, 241912, 253982, 23285, 112097, 86328,
    83576, 199584, 41541, 80415, 277985, 39523, 121689, 9327, 118215, 60375, 70903, 166084, 76108,
    31807, 192705, 71681, 39606, 21177, 52219, 29142, 71734, 61406, 198833, 26217, 10161, 110946,
    224366, 22559, 240935, 13821, 75533, 219397, 131901, 87323, 257758, 268757, 34322, 152359,
    63407, 22014, 122162, 111771, 63487, 213613, 166133, 310905, 280589, 250120, 42245, 126521,
    229922, 321267, 229945, 212747, 217396, 311964, 288747, 295471, 243276, 222303, 90259, 74134,
    69113, 323479, 221511, 163067]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [51543, 20091, 74559, 203132, 35135, 115801, 27436, 25395, 27321, 164, 141159, 48388, 118526,
    212480, 8299, 75851, 47181, 163250, 183656, 175151, 39202, 1144, 48468, 145423, 36714, 76912,
    181685, 79327, 45736, 52605, 71099, 70942, 131119, 49835, 168129, 71385, 29300, 97055, 80415,
    104147, 49556, 48496, 203492, 102833, 76856, 221568, 48535, 206762, 121478, 102880, 297711,
    105182, 111570, 86635, 97530, 71573, 131998, 245047, 94394, 152649, 104259, 5093, 269324,
    125094, 105912, 87884, 328544, 327983, 321662, 45411, 249668, 221511, 293995]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [74559, 35553, 35135, 141159, 27321, 27436, 183656, 118526, 33267, 212480, 25516, 74648, 79248,
    118528, 28500, 467, 75851, 39852, 45736, 47181, 211198, 79846, 398, 102354, 49556, 131119,
    52159, 39202, 269039, 116311, 1145, 70942, 138162, 782, 104488, 110329, 21177, 36714, 76912,
    28974, 71385, 34024, 180433, 121689, 70892, 79212, 102898, 142682, 52605, 48525, 20850,
    185673, 60527, 61406, 146103, 10161, 40544, 180774, 29300, 97055, 105182, 4411, 22744, 26049,
    39553, 85443, 221568, 199054, 206762, 26217, 110946, 96148, 41248, 102880, 22559, 166757,
    30372, 111570, 62497, 152345, 152359, 63407, 129407, 122162, 235001, 208308, 111771, 131742,
    77332, 71573, 104259, 5093, 125094, 245656, 42245, 143912, 242527, 155471, 328544, 255055,
    187414, 212747, 295471, 153562, 282235, 321662, 18692, 107078, 324431, 69658, 298640]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [92303, 35162, 35553, 32262, 8360, 168012, 109784, 25479, 189159, 266585, 28325, 28365, 35139,
    20233, 184936, 20591, 35910, 35547, 203174, 28407, 184055, 27436, 211198, 51803, 70323, 79248,
    20805, 39202, 20467, 141180, 95123, 28500, 229192, 145181, 118528, 92344, 25778, 217466, 8686,
    218099, 168702, 59585, 33490, 20955, 49544, 219228, 28733, 150933, 122030, 22150, 53126,
    181506, 79825, 9962, 9481, 27750, 102898, 52890, 75057, 52485, 25751, 185622, 28939, 52162,
    157569, 59231, 79846, 28684, 70892, 184472, 45927, 1145, 54240, 217977, 82945, 82247, 145481,
    257663, 120328, 240480, 52219, 28974, 75970, 8400, 31786, 108892, 121689, 79212, 8937, 141235,
    103102, 38933, 163188, 39523, 1032, 101684, 144463, 35248, 52501, 108594, 218532, 283450,
    52159, 47235, 181673, 2302, 23191, 213640, 204620, 25974, 20850, 180357, 9585, 1924, 84944,
    34024, 119010, 22447, 21228, 47220, 27689, 138162, 157623, 236061, 60332, 61211, 1956, 96288,
    141494, 3424, 4862, 21921, 26217, 10161, 180930, 180433, 224366, 53091, 288701, 46119, 219569,
    22559, 63868, 107880, 240284, 71195, 1389, 92462, 85443, 85590, 52670, 198850, 249277, 214264,
    146727, 107612, 242116, 152064, 253982, 246240, 110946, 10671, 152222, 35984, 182046, 102880,
    86328, 83576, 185842, 138594, 316868, 248359, 265422, 111556, 136806, 29873, 276758, 2773,
    219115, 175509, 268757, 62497, 152345, 237543, 272361, 180976, 208308, 155291, 199317, 205817,
    204930, 2910, 32997, 155044, 249951, 62834, 203454, 41508, 208618, 182339, 199404, 39553,
    228319, 212525, 39925, 61341, 263198, 232127, 222402, 36888, 53694, 199782, 112097, 129931,
    112119, 96997, 191441, 118747, 86384, 132051, 13173, 3653, 167309, 93487, 158273, 41684,
    240170, 30450, 167320, 86972, 63304, 62353, 46362, 118774, 158615, 232574, 166788, 124480,
    35273, 232464, 104240, 5023, 206654, 234993, 111171, 111771, 131742, 77332, 242091, 166133,
    232289, 256958, 254104, 199735, 97660, 274267, 207021, 286277, 94722, 22913, 50328, 180304,
    116746, 306291, 327305, 283556, 64666, 132426, 182434, 280562, 325478, 299059, 65079, 14742,
    316125, 305183, 65437, 148283, 303698, 244636, 191869, 182661, 33110, 122836, 229922, 67566,
    262391, 164845, 252306, 229945, 296706, 212747, 134285, 281104, 217396, 273014, 317751,
    277194, 314601, 24650, 84601, 264665, 17261, 295471, 297342, 149698, 256427, 260344, 183084,
    74134, 99029, 181350, 328564, 253799, 312343, 215926, 311262, 115248, 213867, 188132, 327610,
    18858, 90748, 58625, 241181, 115359, 245329, 46909, 49318, 289785, 135036, 107078, 99679,
    324431, 212934, 24978, 196191, 320168, 193185, 150312, 251668, 253374, 76627, 185321, 150402,
    69558, 312867, 196874, 293892, 288594, 69658, 298640, 271764, 319966, 163067, 268724, 150779,
    178914]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [8101, 25288, 69967, 51612, 184047, 25349, 74561, 75814, 74700, 27461, 207109, 75913, 70271,
    145121, 118606, 70336, 82842, 129310, 25616, 93319, 8233, 206321, 95807, 25412, 118567, 3456,
    92331, 102380, 110040, 28487, 108590, 33668, 219294, 33267, 25834, 207705, 76108, 31727,
    218206, 59738, 120072, 21545, 46221, 185673, 9833, 231949, 252452, 29142, 40543, 97062, 4227,
    277985, 93390, 104603, 47410, 166084, 49535, 22950, 25952, 70946, 52644, 70990, 269134, 21177,
    36714, 38739, 203506, 281570, 252499, 230368, 40213, 97082, 158364, 116668, 206591, 237690,
    295221, 213613, 168881, 37725, 41541, 13688, 59764, 60119, 151326, 151200, 9872, 258721,
    71734, 131806, 76183, 109425, 92504, 61406, 116434, 61490, 47665, 224412, 61600, 230880,
    80900, 240935, 3726, 75533, 219397, 41365, 105128, 103345, 208197, 81013, 40815, 257758,
    51220, 47801, 34322, 242192, 22014, 122162, 96649, 83803, 111188, 83881, 29392, 231352,
    271921, 86792, 290333, 326349, 310905, 280589, 167499, 240781, 321267, 211545, 305635, 164877,
    203955, 17083, 167667, 311964, 234086, 222303, 202024, 7932, 156013, 197414, 266058, 268955,
    229058, 90592, 281319, 178293, 234534, 69296, 45200, 324129, 319405, 323479, 153815, 58742,
    28263, 100088]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8, 8101, 8220, 74700, 27256, 75891, 207109, 20275, 92331, 25516, 115880, 20966, 25349, 245084,
    35853, 82842, 118567, 32323, 59738, 3456, 28487, 277999, 104603, 120420, 443, 116336, 1450,
    123783, 142660, 252452, 61442, 40543, 189004, 52136, 370, 606, 1315, 82424, 131125, 102389,
    21177, 258725, 218698, 102439, 152524, 112618, 118606, 85131, 28466, 93390, 26057, 47410,
    76108, 31807, 26070, 70946, 39873, 71734, 91406, 4788, 116434, 278022, 172415, 230881, 189233,
    219397, 236141, 40815, 257758, 34322, 50107, 206591, 122162, 131969, 123471, 249807, 295221,
    72282, 290333, 64680, 5489, 5542, 274022, 268595, 240781, 78735, 161459, 305635, 17083, 32191,
    17468, 256328, 153562, 222303, 202022, 268955]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [74559, 27256, 51612, 45693, 184047, 74561, 25349, 224041, 47102, 8233, 70271, 115872, 25516,
    269039, 70055, 28466, 467, 129310, 95807, 74648, 70305, 25616, 118606, 207705, 49492, 1299,
    71219, 33652, 110040, 206321, 443, 25834, 245084, 33246, 39852, 219294, 189004, 51936, 398,
    245630, 47181, 102354, 185673, 203506, 157640, 8565, 48034, 8433, 26049, 49556, 49535, 48525,
    46221, 782, 70990, 84824, 239371, 142660, 231949, 35197, 180774, 37725, 95182, 52813, 47410,
    39902, 82459, 151326, 9192, 221568, 33334, 100315, 39659, 59968, 181869, 205940, 48625, 40543,
    3501, 11264, 13108, 142701, 112285, 219668, 54964, 117249, 112390, 116668, 4227, 206591,
    232480, 22744, 175575, 152528, 172609, 5093, 91159, 59764, 22950, 70946, 25868, 38739, 131806,
    146103, 79891, 260659, 119821, 10624, 41248, 36897, 208457, 230880, 97082, 128999, 230766,
    166757, 158364, 105128, 103345, 111570, 47801, 225047, 122162, 105281, 72934, 237690, 139022,
    62669, 146441, 30578, 71573, 29908, 104897, 72301, 242237, 83881, 49849, 91732, 197631,
    101085, 167499, 98389, 284345, 266942, 253276, 84508, 211545, 279784, 218417, 275252, 161459,
    164877, 48197, 244233, 149333, 149695, 153562, 202024, 7932, 197414, 117929, 291268, 99620,
    183336, 253149, 319405, 253182, 153815, 58742, 69719]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [8, 8101, 74559, 27256, 74561, 224041, 33438, 207109, 20275, 25516, 118526, 115880, 25349,
    150887, 245084, 8233, 70055, 467, 75824, 1299, 207705, 51936, 185673, 142660, 10045, 203506,
    28487, 370, 245630, 26057, 49535, 71219, 151326, 9361, 782, 102389, 9833, 70854, 208138,
    120420, 85131, 28466, 443, 25834, 8565, 8433, 102354, 1315, 35644, 82459, 221568, 104559,
    205940, 146103, 72301, 242237, 207908, 39873, 282833, 94565, 34084, 230880, 23381, 62206,
    112285, 163907, 47801, 225047, 242192, 50107, 81057, 131969, 213732, 62669, 146441, 22813,
    224933, 72282, 271921, 13689, 101085, 93893, 305635, 290454, 167667, 234086, 245568, 7932,
    260943]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [8, 25300, 27256, 207109, 49433, 32262, 59003, 32292, 168012, 51803, 51682, 238, 39202, 123738,
    25489, 75891, 115880, 20805, 85131, 207908, 370, 525, 217494, 217466, 120420, 32323, 92344,
    59231, 20366, 143484, 52081, 109938, 223589, 712, 245084, 145193, 165436, 102650, 217118,
    20966, 218099, 20775, 253917, 28487, 32394, 606, 39483, 71195, 245972, 21339, 1145, 1435,
    47722, 204620, 102898, 102669, 100427, 224131, 27672, 1315, 1180, 59802, 59894, 216866, 36189,
    35631, 93049, 228227, 36598, 82424, 76024, 47734, 185622, 228246, 60070, 26392, 145448, 52616,
    85590, 70464, 145481, 123818, 107524, 52792, 21260, 80279, 9570, 136590, 27689, 25751, 154818,
    230689, 203402, 108594, 21031, 236061, 951, 28953, 128981, 178954, 52717, 52890, 213640,
    75057, 26070, 145562, 218532, 189020, 129682, 212515, 241243, 60087, 277484, 122326, 156847,
    110109, 91490, 25974, 291305, 156881, 50068, 206738, 143771, 258725, 102716, 249277, 138478,
    32484, 237580, 107569, 145701, 54269, 53290, 191325, 194413, 198985, 203542, 286548, 168167,
    207855, 141304, 61211, 91406, 167181, 141463, 146727, 223403, 4788, 86809, 204470, 221705,
    10341, 146090, 116837, 155204, 136610, 39925, 94520, 3456, 145824, 174926, 2404, 1389, 121689,
    27659, 28684, 70892, 47220, 40423, 52949, 77961, 21809, 61341, 296859, 11862, 199782, 22559,
    199796, 163596, 105007, 117029, 117058, 188462, 53781, 2561, 3653, 242153, 167309, 37438,
    4889, 3778, 265422, 92597, 175333, 41745, 111040, 245478, 102439, 23539, 41775, 103420,
    175509, 81013, 141419, 122133, 242192, 232464, 206654, 199317, 167358, 22850, 13591, 96878,
    83873, 208616, 50317, 4600, 41583, 232356, 83077, 323983, 37840, 83975, 82923, 94565, 23326,
    112097, 103121, 112128, 172415, 122583, 230881, 29694, 111412, 100831, 277936, 13191, 36985,
    124322, 93657, 62206, 55930, 54928, 204861, 219397, 169406, 94698, 72758, 143149, 96496,
    276758, 55230, 27873, 191289, 208193, 191363, 51391, 62423, 4106, 152262, 72158, 51169, 51220,
    35273, 79445, 146393, 61704, 51020, 129396, 22718, 11475, 131969, 123471, 175565, 213732,
    81088, 130580, 182216, 118796, 111739, 91681, 242089, 111839, 97496, 152524, 158715, 97512,
    248386, 237006, 166133, 152569, 154176, 249889, 147678, 155344, 138837, 145894, 34396, 94722,
    29392, 22909, 197631, 22928, 257188, 62970, 146647, 218985, 249298, 61600, 194296, 111496,
    34239, 102948, 23477, 167320, 53974, 97268, 214452, 63304, 27889, 166788, 50269, 152345,
    50107, 237543, 211309, 208308, 147627, 22803, 46441, 156472, 111874, 111918, 199723, 34369,
    157008, 103047, 248759, 37101, 62885, 63615, 169152, 32585, 221796, 290323, 125015, 319345,
    282558, 216478, 137364, 105528, 97857, 315236, 125063, 214636, 208765, 186198, 268811, 200056,
    87545, 291691, 268823, 319361, 41922, 314658, 242338, 236839, 168211, 186302, 276671, 73306,
    322989, 64666, 64692, 5346, 232747, 182434, 307922, 229660, 214852, 64912, 327822, 293164,
    289190, 14648, 191693, 232838, 106014, 299059, 132598, 132620, 269090, 179453, 5542, 309410,
    5596, 139473, 5613, 84161, 164306, 23879, 98503, 242527, 297934, 193992, 174102, 23974,
    246530, 200533, 273839, 42475, 174755, 254491, 169954, 65661, 322866, 303698, 291980, 191869,
    5803, 170054, 24110, 240664, 106482, 328582, 209296, 15364, 130331, 125607, 94825, 231746,
    303078, 309850, 66183, 242664, 318475, 170275, 298438, 37932, 229734, 225977, 15494, 160333,
    305421, 322508, 281876, 88384, 6044, 319111, 291053]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [42813, 238208, 221973, 317138, 236526, 82155, 94417, 262160, 122735, 66499, 314245, 278369,
    269749, 312563, 88539, 194912, 170457, 43066, 56488, 280300, 240893, 248588, 319125, 176765,
    145068, 211461, 176856, 233523, 204428, 295313, 176897, 136389, 193042, 193057, 66797, 215250,
    142483, 113280, 238398, 130922, 66849, 328593, 304291, 324189, 254774, 50461, 193085, 250566,
    148594, 277369, 43556, 233583, 254893, 254909, 153155, 286786, 126185, 311074, 201292, 88715,
    309323, 263589, 43682, 189452, 143561, 209723, 324535, 277790, 173057, 133720, 130448, 67225,
    81581, 88863, 295044, 302095, 28137, 160853, 275934, 56837, 88954, 317958, 212362, 16392,
    286818, 213208, 56877, 160913, 238638, 126476, 252686, 33112, 229922, 67566, 144928, 304435,
    283020, 183892, 300340, 170982, 114031, 279155, 161306, 89343, 324995, 78735, 135635, 7300,
    89362, 258295, 135672, 258971, 137718, 137885, 305635, 138069, 285633, 114320, 324847, 48197,
    281104, 138111, 89714, 190221, 282165, 84566, 264615, 220875, 294551, 277170, 304823, 68037,
    167667, 324562, 234051, 167680, 201792, 203970, 205721, 17186, 206938, 202118, 285235, 90189,
    234220, 322942, 271849, 180546, 204028, 134753, 47918, 268955, 328147, 260378, 157386, 320377,
    260981, 197429, 256817]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [204287, 8103, 94134, 92289, 20097, 71, 85093, 74696, 129777, 51576, 20189, 8162, 123726, 8220,
    25349, 35553, 141180, 51663, 51441, 144398, 212487, 192655, 109821, 224079, 32439, 219,
    204291, 70275, 168658, 142177, 109802, 91180, 20704, 219228, 82795, 277999, 28500, 229192,
    196961, 39233, 79181, 8360, 31731, 104603, 107499, 131125, 137136, 21228, 271065, 198480,
    8400, 1162, 70797, 145406, 39553, 76731, 59993, 144463, 978, 59738, 138162, 810, 25412,
    168281, 59714, 157614, 32906, 168134, 168730, 236930, 235542, 72452, 143019, 76088, 145670,
    26057, 110369, 35936, 80512, 206496, 154372, 138502, 151399, 229094, 60109, 192729, 94503,
    47338, 224124, 26350, 1450, 27730, 85621, 145626, 221553, 154653, 51460, 108906, 107612,
    61277, 218213, 71845, 131561, 185119, 63815, 23525, 40725, 4304, 1516, 247955, 9229, 116778,
    198632, 208103, 102728, 109993, 52485, 21421, 39823, 28761, 154664, 283450, 36679, 79653,
    197014, 138377, 1956, 124220, 60828, 124058, 118982, 93099, 244815, 53452, 48750, 26546,
    144487, 252727, 265559, 11348, 224476, 85990, 172448, 105025, 229286, 91637, 2632, 23471,
    235068, 212182, 62337, 62380, 163959, 249807, 25939, 80238, 70674, 165809, 242100, 104573,
    53174, 116818, 180263, 151956, 141363, 47758, 120693, 123894, 2383, 10485, 110771, 129913,
    278022, 94591, 122575, 23358, 31866, 141403, 217699, 131619, 54785, 105047, 204806, 131655,
    213593, 207138, 194094, 33889, 290749, 261650, 4022, 107880, 13345, 39009, 63365, 242182,
    36028, 236164, 280438, 152405, 147600, 213712, 124785, 265587, 169436, 224933, 298635, 232289,
    124990, 219698, 193745, 112618, 257013, 242284, 309133, 105536, 191531, 298679, 327305,
    205213, 287140, 42023, 94784, 311625, 322831, 282576, 314568, 250108, 291945, 214897, 314010,
    65259, 155448, 284867, 248930, 73490, 174249, 324474, 160228, 305382, 144818, 233402, 200954,
    24319, 113208, 276888, 276447, 258120, 254761, 277513, 15931, 195118, 316248, 317815, 255039,
    16688, 270130, 135656, 238760, 309660, 187528, 318978, 303205, 233977, 142770, 44223, 268412,
    211617, 308333]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [39, 20139, 115801, 91145, 84750, 8253, 20221, 36322, 8190, 69967, 142168, 69939, 51677, 8233,
    224024, 35655, 20467, 109872, 118567, 231952, 79298, 50921, 32310, 150901, 184394, 20523,
    51857, 1416, 77808, 59585, 216252, 1977, 154094, 213135, 40543, 29704, 124724, 39227, 29412,
    47410, 31807, 230674, 27704, 123883, 46214, 269134, 20914, 72522, 138270, 116434, 260720,
    218227, 11995, 62098, 189233, 95365, 12278, 111592, 40716, 204874, 87295, 143586, 83235,
    72903, 22014, 147165, 235957, 299375, 177132, 136485, 231603, 234081]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [228158, 20139, 84750, 91145, 166039, 36322, 69939, 224016, 193428, 35853, 118565, 102599,
    27436, 59142, 306324, 8551, 245622, 150901, 70328, 8565, 144191, 241883, 240286, 32310, 20523,
    214112, 1416, 77808, 31807, 46214, 20914, 189030, 9981, 10295, 35682, 77990, 213135, 29704,
    93749, 40716, 33188, 29408, 118220, 39744, 70670, 110053, 230674, 118226, 151324, 96053,
    80538, 156656, 1977, 71764, 141486, 144072, 38948, 11046, 156897, 136098, 111376, 62098,
    132051, 80685, 29367, 124724, 192876, 285312, 53912, 78092, 12278, 111592, 257758, 96639,
    206591, 22014, 81057, 63471, 147165, 152535, 143516, 97907, 5489, 317088, 196532, 73355,
    192965, 299375, 66446, 113243, 7721, 234081]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [35547, 69967, 8190, 51677, 224024, 28321, 142168, 27436, 109784, 35655, 51857, 39227, 118567,
    59585, 35853, 79298, 109872, 443, 184394, 211198, 156683, 144191, 20523, 79603, 31807, 60179,
    151377, 152064, 40543, 33438, 74808, 29408, 1032, 77808, 27585, 123883, 216252, 189030, 9981,
    231994, 172368, 219718, 3809, 87295, 27518, 151040, 47410, 54240, 230674, 21533, 21144, 27704,
    1598, 789, 9585, 242027, 156897, 116434, 260720, 218227, 189233, 95365, 211252, 285312, 53912,
    93749, 87304, 143586, 257758, 72903, 206591, 81057, 132143, 235191, 5489, 169926, 73347,
    250205, 299375, 88456, 193777, 182681, 134285, 261227]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [91145, 166039, 69939, 224024, 51677, 118526, 76711, 193428, 28321, 35853, 35655, 51857, 443,
    115821, 27436, 184394, 118565, 59142, 156683, 306324, 102599, 79298, 8551, 245622, 70729,
    150901, 211198, 8565, 144191, 46214, 241883, 25516, 1416, 110053, 218201, 96053, 283228,
    287533, 156656, 189030, 9981, 71764, 72522, 29704, 29367, 93749, 29408, 70670, 118226, 21144,
    123883, 52731, 151324, 80538, 939, 9585, 1977, 144072, 38948, 11046, 242027, 156897, 222386,
    138270, 111376, 219718, 62098, 132051, 80685, 192876, 285326, 53912, 78092, 138966, 87304,
    81057, 147165, 152535, 272435, 97907, 5489, 73355, 31061, 42887, 300777, 113243, 307681,
    261227, 7721, 234081]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [204287, 8103, 92289, 228158, 20097, 51576, 32226, 71, 69939, 166039, 20189, 8162, 123726,
    85093, 25349, 91145, 8220, 115821, 35853, 224016, 51441, 27436, 212487, 109821, 28321, 59142,
    76711, 32318, 20275, 219, 70295, 168658, 204291, 443, 193428, 118565, 79181, 219228, 245622,
    229192, 109802, 25516, 306324, 150901, 277999, 8360, 143019, 29084, 70328, 31731, 1416, 80512,
    33592, 51663, 36459, 8565, 118226, 271065, 137136, 25412, 59237, 21228, 102599, 144463,
    110053, 978, 241883, 168799, 156656, 969, 35655, 8551, 39744, 47338, 70674, 70797, 59714,
    1450, 35936, 144191, 59751, 52314, 21307, 28901, 72452, 2090, 28500, 110283, 104603, 116778,
    198632, 102728, 218201, 21148, 234910, 47348, 52731, 131125, 151324, 46214, 95969, 206510,
    28761, 20914, 189030, 168134, 51460, 138502, 151941, 61277, 157779, 182016, 93749, 23525,
    26803, 240286, 289070, 4304, 76731, 33188, 29408, 208103, 70670, 70810, 39797, 145626, 96053,
    123783, 283228, 80538, 939, 283450, 36679, 93542, 1977, 71764, 242096, 93099, 53174, 38948,
    83496, 218213, 53329, 154906, 53452, 54417, 75391, 165521, 10485, 144496, 85990, 214218,
    124285, 29704, 141397, 86522, 63815, 53912, 55253, 138966, 62337, 290749, 40725, 36028,
    249807, 169436, 61761, 60109, 94503, 1512, 247955, 9229, 79343, 80224, 109993, 52485, 45981,
    197014, 138377, 129340, 72522, 151399, 144072, 21848, 10355, 11046, 141363, 265548, 26546,
    47758, 138270, 120693, 123894, 111376, 224476, 96974, 205071, 219471, 63114, 130444, 31866,
    71517, 142701, 104723, 62098, 131619, 80685, 194061, 54789, 119208, 204806, 29367, 2632,
    37026, 208292, 192876, 285326, 78092, 206131, 41422, 194094, 33889, 4022, 214383, 13345,
    163705, 39009, 4995, 236164, 81057, 152405, 147165, 152535, 175736, 104205, 249855, 86748,
    105405, 272435, 191531, 298679, 103591, 97907, 322831, 51252, 256553, 273531, 320010, 5489,
    314010, 322907, 196532, 302217, 284867, 73355, 324474, 66228, 66446, 295785, 174312, 141970,
    113208, 276888, 113243, 274924, 195118, 277529, 155668, 235616, 160622, 43756, 73664, 255038,
    170743, 56977, 182781, 282732, 307180, 57327, 309660, 187528, 318978, 16965, 324666, 182989,
    243129, 233977, 268412, 226969, 34807, 211617, 7721, 234081]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20139, 94134, 129777, 192655, 206544, 74696, 224065, 35553, 1162, 70285, 21131, 107497, 92487,
    221553, 229094, 168281, 224114, 145406, 110369, 39553, 59738, 27730, 107612, 213121, 91637,
    40716, 62380, 214112, 8400, 20704, 77808, 25952, 52746, 154653, 196343, 261626, 35682, 60911,
    180263, 151956, 33793, 77990, 244815, 172448, 132051, 105025, 172516, 111592, 63471, 143516,
    309133, 317088, 98428, 192965, 300777, 327406, 317815, 238760, 215499, 142770]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [79156, 20139, 38696, 81894, 59670, 35168, 206544, 74696, 118938, 171806, 168281, 229094, 81948,
    70285, 1162, 145406, 92487, 143033, 191222, 151135, 157556, 116335, 53126, 52746, 145344,
    196343, 168730, 198758, 151958, 77990, 30097, 107656, 111592, 40716, 63471, 112474, 166125,
    143516, 192965, 274673, 155705, 187235, 142770, 16998, 142083, 212403]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [94134, 74696, 192655, 35168, 224065, 118526, 51857, 35553, 70275, 1162, 143033, 79298, 196961,
    26057, 27730, 221553, 107612, 229094, 53126, 59738, 237475, 168730, 163959, 8400, 76088,
    184474, 157556, 198758, 151105, 1956, 21882, 151958, 172448, 132051, 105025, 172516, 303778,
    87304, 294578, 50112, 63471, 37684, 32598, 309133, 300608, 291945, 312521, 274727, 300777,
    327406, 286734, 215499]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [79156, 38696, 81894, 35172, 84757, 206544, 118938, 79188, 171806, 39687, 196961, 92487, 36547,
    52746, 143033, 145344, 21065, 191222, 79298, 26026, 151135, 77375, 184474, 157556, 116335,
    145531, 53126, 196343, 168730, 198758, 151105, 141486, 30097, 1838, 37567, 32541, 50112,
    63471, 112474, 14549, 105956, 308557, 274727, 155705, 215499, 16998, 142083, 7790]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [8103, 8162, 25349, 8190, 141180, 224024, 27436, 203199, 192655, 51677, 28321, 201, 219, 35853,
    25516, 212487, 118526, 20275, 33438, 51727, 277983, 109784, 79846, 204291, 231899, 144404,
    51857, 184394, 143019, 8360, 118528, 443, 219228, 224041, 91180, 28500, 109802, 79298, 156683,
    678, 245622, 131125, 261482, 29084, 467, 229192, 26057, 196961, 304246, 92462, 151326, 32906,
    59237, 118226, 137934, 165469, 48058, 110383, 39553, 27730, 85621, 60179, 93418, 75093,
    168446, 35655, 211198, 76088, 74808, 21228, 101684, 144463, 21533, 144191, 45981, 96053,
    123783, 50828, 237475, 282534, 59908, 110266, 9981, 28466, 25412, 60109, 1032, 102728, 52731,
    48525, 221553, 189030, 75824, 104603, 108892, 45927, 26324, 54240, 27585, 138162, 157623,
    206496, 241883, 154653, 168730, 138502, 156943, 145406, 21144, 94476, 253530, 180357, 9585,
    205940, 107612, 231994, 54279, 182016, 151040, 184472, 154813, 28761, 154664, 283450, 52159,
    71764, 141494, 76213, 60970, 61277, 218213, 242027, 207001, 241254, 152021, 146847, 61029,
    75331, 152064, 119108, 4862, 86328, 62380, 87304, 163959, 192729, 247955, 22150, 26350,
    123883, 100614, 1956, 53174, 77207, 151956, 137242, 86198, 129108, 29542, 122484, 230458,
    131561, 243996, 34024, 185119, 10512, 53701, 252269, 130417, 122575, 194051, 208493, 105025,
    291661, 163856, 211252, 102922, 124294, 96470, 30415, 221764, 41422, 93749, 123230, 62337,
    13345, 40771, 240284, 36028, 213712, 224906, 168426, 164002, 147307, 254104, 62912, 139057,
    208246, 203671, 152746, 228352, 109993, 1335, 52485, 165809, 138377, 11046, 265548, 135866,
    232103, 31844, 11348, 112119, 34084, 219718, 11389, 118747, 132051, 167221, 163462, 193824,
    131655, 34213, 37409, 2617, 184016, 212642, 235068, 53912, 147050, 40688, 261650, 22638, 4022,
    214383, 131925, 78156, 138707, 63365, 242182, 119262, 5023, 81057, 147601, 207429, 111171,
    111771, 240948, 284803, 146441, 124785, 224933, 30588, 263482, 22818, 208356, 2931, 152625,
    199404, 93830, 97749, 37167, 123496, 300450, 216450, 309133, 191529, 298679, 143229, 219181,
    225226, 205213, 42019, 91850, 311625, 64910, 322847, 300608, 179412, 268096, 5489, 250110,
    314010, 290166, 280665, 240655, 254412, 66022, 66035, 204250, 174249, 37895, 197550, 205357,
    324296, 125637, 250361, 217740, 326158, 209383, 24263, 56350, 15546, 167559, 88590, 137635,
    133412, 316166, 316197, 276888, 198240, 177010, 192146, 280088, 195118, 194031, 140303,
    302417, 318046, 155616, 303138, 187235, 73664, 201412, 201428, 157158, 327434, 302067, 266117,
    266156, 226448, 43915, 209798, 117634, 195323, 297168, 7098, 267374, 293469, 275210, 177439,
    290558, 170857, 268391, 318978, 149230, 324658, 89626, 305658, 261227, 313627, 260192, 308333,
    78793, 270505, 78824, 187914, 190963]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35100, 92289, 74696, 8220, 25244, 20523, 20097, 35547, 31731, 184936, 203212, 27518, 35553,
    142168, 20233, 277999, 197442, 39227, 978, 72452, 51663, 118567, 39523, 95123, 109872, 9684,
    70946, 221568, 137136, 257663, 72442, 151399, 189004, 104138, 52136, 150854, 39548, 59585,
    107499, 26109, 74865, 71845, 40498, 87295, 14024, 112018, 31786, 79603, 59142, 145670, 116778,
    198632, 208103, 28733, 1450, 1598, 789, 124058, 47758, 229094, 260720, 265559, 278022, 218227,
    208183, 214218, 31866, 54785, 95365, 240935, 105047, 3857, 217193, 257758, 72903, 232165,
    152405, 4706, 64199, 272435, 237319, 308539, 324251, 291945, 284867, 287224, 274642, 73479,
    106510, 125548, 182661, 271230, 114300, 226969, 46814, 119611]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [92289, 47948, 71, 51576, 166039, 35553, 84757, 123726, 8220, 51441, 20097, 109821, 76711,
    35589, 59142, 193428, 306324, 35606, 59455, 197442, 79181, 150901, 36343, 8400, 277999, 72452,
    31731, 70092, 283228, 51663, 95702, 156656, 92446, 76731, 153970, 32749, 198632, 102599,
    70797, 218201, 35644, 978, 46214, 287533, 271065, 137136, 60254, 80461, 151399, 141403,
    289070, 118565, 145670, 39523, 116778, 21232, 141255, 70670, 1450, 35936, 168068, 26109, 914,
    939, 168134, 198758, 72522, 93099, 38948, 156897, 271898, 208183, 29704, 169570, 54789, 2632,
    83778, 61761, 242236, 152649, 87397, 252537, 39744, 116335, 53126, 47348, 77156, 197014,
    169226, 124058, 95224, 237045, 71845, 47758, 123894, 75391, 10485, 110748, 265559, 278022,
    172368, 85990, 214218, 124285, 31866, 138916, 172448, 131619, 80685, 204806, 246097, 213593,
    3857, 78092, 55253, 23521, 33889, 236164, 232164, 249807, 4304, 49028, 169436, 104205, 108037,
    86748, 272435, 30747, 139176, 235966, 290141, 324251, 256553, 273531, 291945, 322907, 291016,
    302217, 65614, 284867, 248930, 73479, 106508, 225892, 31061, 160228, 186681, 233402, 42980,
    51297, 286734, 24319, 160622, 296687, 204508, 267263, 113615, 182989, 243129, 7571, 226969,
    153465]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [35100, 92289, 74551, 25244, 84757, 145181, 203174, 20097, 35547, 35910, 203212, 184936, 35553,
    50783, 142168, 79181, 20955, 198527, 163188, 82459, 8484, 32749, 221568, 283145, 80461,
    271898, 51663, 104138, 8678, 141255, 28733, 53126, 52747, 287533, 71022, 214166, 79653, 74865,
    208146, 95123, 109872, 31786, 79603, 8565, 153970, 8433, 142682, 1299, 107499, 120072, 142660,
    104559, 146103, 84944, 119273, 13689, 20704, 789, 91253, 218227, 96997, 124285, 229359,
    138916, 172484, 95365, 229286, 168489, 221627, 50081, 96593, 104240, 232164, 108037, 242237,
    54121, 207021, 235609, 22913, 4706, 94270, 30747, 235966, 324251, 291016, 169943, 269588,
    317433, 273073]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [74551, 25244, 51576, 36329, 166039, 84757, 35553, 145181, 49814, 79181, 76711, 203204, 184936,
    109895, 20955, 31786, 198527, 35606, 36343, 95180, 222165, 306324, 59142, 32749, 384, 82459,
    52747, 283228, 279984, 150901, 95123, 153970, 142168, 1270, 141224, 92446, 49494, 8484, 52136,
    196921, 8678, 142682, 80461, 147452, 271898, 26026, 8565, 8433, 76832, 141255, 28725, 8937,
    218201, 95971, 221568, 271065, 75961, 198758, 214166, 122044, 23022, 252537, 74646, 116778,
    198781, 1299, 53126, 26358, 28892, 71006, 95204, 123859, 145315, 21065, 142660, 151399, 60873,
    182005, 26484, 84944, 208183, 13092, 240574, 29704, 141403, 214236, 41328, 168489, 186048,
    22613, 26905, 50112, 145905, 97679, 197236, 14037, 25823, 39744, 70670, 1450, 204136, 939,
    104559, 138395, 183691, 212105, 231812, 123445, 72596, 123894, 214218, 278085, 124285, 229359,
    169570, 158542, 224598, 2550, 2632, 122113, 78092, 55253, 2762, 32541, 232164, 111711, 83778,
    283549, 266688, 104205, 156551, 54121, 207021, 50330, 119273, 120837, 13689, 112705, 249712,
    297729, 5196, 290141, 308539, 14389, 30912, 256553, 321521, 308557, 314344, 291016, 65614,
    274642, 106508, 256375, 236012, 112816, 186681, 176649, 176980, 315389, 250719, 160622,
    326230, 113615, 56977, 236413, 7571, 317433, 121976, 260390]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8103, 35172, 8162, 51576, 166039, 123726, 118938, 224024, 84757, 201, 28321, 212487, 118526,
    35853, 219, 109821, 25516, 79188, 51727, 33438, 76711, 20275, 36343, 79181, 28304, 70088,
    277983, 150901, 31731, 94168, 25823, 33549, 102337, 8360, 143019, 224041, 59142, 217078,
    39303, 231899, 32283, 443, 467, 193428, 306324, 219218, 92795, 59542, 20419, 153970, 35606,
    8484, 196961, 245622, 118226, 32749, 30011, 36547, 26026, 145531, 82459, 52136, 141255,
    144463, 53126, 26358, 31935, 845, 33592, 26428, 79298, 8470, 8565, 131125, 25995, 283228,
    156656, 92438, 168730, 122044, 144191, 151324, 165780, 174725, 107518, 32906, 189030, 969,
    35655, 70168, 59237, 21228, 52731, 59751, 123783, 271065, 168134, 48605, 198758, 9621, 142243,
    147452, 2090, 85722, 74646, 59191, 22148, 26057, 35644, 47348, 95969, 70729, 206510, 71006,
    221553, 154653, 21065, 146811, 211227, 110283, 145672, 9229, 184474, 116778, 26324, 218201,
    21144, 1335, 27730, 96053, 46214, 77156, 52314, 939, 154664, 71764, 138502, 151399, 182005,
    183691, 242096, 86817, 93093, 22258, 276057, 11046, 129874, 54279, 213480, 207380, 146847,
    144991, 271898, 131329, 29704, 141397, 41328, 93749, 289070, 76088, 39744, 74853, 1450, 85621,
    156829, 100614, 28892, 229300, 72522, 138393, 181936, 75287, 26484, 38948, 212105, 141361,
    231812, 265548, 287100, 135953, 246086, 75391, 110748, 173963, 10512, 246355, 86308, 208183,
    124285, 240574, 291661, 230487, 29367, 277355, 97205, 97225, 2632, 186048, 2705, 53912, 55253,
    221760, 41422, 23521, 87304, 263683, 50112, 232164, 83778, 4304, 311613, 62912, 72352, 4564,
    139057, 208246, 3011, 252537, 14037, 21207, 116335, 70670, 45981, 204136, 60873, 21882,
    242027, 230458, 189720, 123894, 265559, 119047, 86328, 141512, 111376, 34084, 122575, 205071,
    13092, 130444, 219623, 237072, 11381, 104723, 131619, 138614, 102922, 224598, 137341, 204806,
    2550, 175655, 303778, 199613, 103226, 41725, 208292, 107813, 285326, 240268, 206131, 32969,
    138966, 78127, 4022, 111622, 13345, 40771, 217192, 61641, 39009, 26905, 4995, 32541, 81057,
    152405, 103017, 152427, 186101, 207429, 112457, 283549, 169436, 37684, 263482, 104205, 164002,
    108037, 86748, 242236, 156551, 254104, 41123, 22077, 63982, 32565, 199404, 120837, 13689,
    5110, 87397, 3047, 260738, 203671, 297729, 103572, 32598, 309133, 191529, 103591, 143229,
    5196, 30835, 318132, 14389, 91850, 190640, 30912, 14527, 311625, 322823, 256553, 273531,
    308557, 109138, 5489, 220041, 314231, 314344, 240655, 254412, 291016, 302217, 220139, 91914,
    248930, 316577, 306833, 109724, 308668, 106508, 66022, 256375, 321828, 328611, 225892, 197546,
    312521, 205357, 112816, 66228, 176649, 285461, 295785, 42887, 274727, 176735, 122771, 325840,
    212335, 258074, 51297, 286734, 276888, 176980, 177010, 179693, 194031, 155668, 160622, 73664,
    166369, 160706, 266117, 16285, 316976, 117634, 16431, 292207, 293469, 250987, 118833, 34728,
    121063, 325618, 215499, 187528, 142033, 275353, 233977, 261227, 268412, 210120, 7694, 313627,
    287255, 226969, 153465, 7721, 260192, 195710, 127190, 270505, 277914]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [92289, 47948, 71, 32226, 25349, 20097, 20189, 109784, 51663, 115821, 109802, 144404, 8220,
    204291, 76731, 277999, 203199, 115941, 229192, 28500, 51857, 110053, 138162, 75278, 29084,
    95702, 157556, 51460, 184394, 157623, 282534, 283450, 28901, 107612, 47338, 102728, 70810,
    80538, 28761, 914, 168799, 52159, 138377, 72452, 124220, 53174, 53329, 165521, 172516, 63365,
    240284, 36028, 61761, 8551, 118565, 60109, 94503, 151135, 77375, 104603, 79343, 198632, 21232,
    208103, 234910, 39797, 21557, 26109, 237475, 60254, 197014, 151941, 61277, 137242, 218213,
    241254, 47758, 278022, 130417, 136335, 119175, 85990, 214218, 31866, 132051, 13833, 213593,
    3857, 26803, 163705, 163959, 249807, 138455, 152625, 152649, 139176, 298679, 97907, 205213,
    42019, 300608, 241053, 314010, 322907, 73355, 283640, 73479, 235837, 195118, 187235, 267263,
    239679, 282732, 307681, 182989, 243129]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [20083, 81894, 47948, 38696, 71, 32226, 20189, 25349, 20097, 76736, 35910, 70295, 39491, 204291,
    203199, 8216, 95702, 115821, 95180, 92487, 212500, 51460, 204705, 8828, 157556, 198777,
    110053, 70810, 22163, 48566, 80538, 75278, 244793, 102728, 26109, 914, 124189, 48162, 36028,
    61761, 138455, 146590, 8551, 36459, 118565, 94503, 151135, 77375, 29408, 104603, 79343, 21232,
    47338, 39687, 234910, 21293, 21557, 197014, 35282, 284612, 151941, 54417, 119175, 100807,
    232224, 37567, 203592, 2762, 26803, 163705, 294578, 50280, 128387, 311394, 13577, 4623, 41830,
    298679, 285364, 105956, 322907, 196532, 73355, 283640, 218338, 195118, 94059, 201412, 267263,
    239679, 282732, 275388, 142083, 7790]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [74551, 25349, 20311, 27311, 115821, 109784, 197996, 35910, 76731, 20580, 184936, 95180, 144404,
    20955, 118528, 28500, 20499, 141224, 47148, 196921, 211198, 49494, 79846, 76832, 142682,
    39687, 157623, 184394, 109895, 102415, 21533, 48566, 60045, 26109, 914, 282534, 212500,
    283450, 214166, 36140, 124189, 107612, 152021, 60109, 74808, 102354, 244793, 102728, 48058,
    8937, 253530, 80461, 197014, 104559, 218213, 23022, 11716, 11120, 252727, 163427, 214236,
    86598, 104839, 28725, 123883, 52485, 142660, 207166, 35682, 79696, 61277, 137242, 72596,
    122484, 53701, 252269, 136335, 119175, 172423, 214218, 132051, 167229, 163856, 163462, 193824,
    259584, 122113, 2762, 163959, 40987, 145905, 112705, 298679, 42019, 176247, 241726, 246566,
    88083, 274642, 326158, 24263, 239600, 303138, 201412, 215388, 307681, 126631, 328460, 7790,
    195879, 251332]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [31, 20083, 74551, 38696, 20311, 20189, 109784, 28395, 115821, 76736, 27311, 8832, 35910, 20580,
    26307, 20499, 196921, 80538, 197996, 115991, 184394, 21532, 92487, 218176, 914, 212500,
    204705, 95831, 47148, 244793, 39687, 22163, 48566, 269125, 1235, 124189, 11120, 104839, 8551,
    36459, 157556, 76832, 45936, 223829, 1628, 142660, 80255, 35682, 146030, 122484, 86598, 2762,
    124775, 213613, 40987, 311394, 145905, 83304, 26275, 30610, 4623, 41830, 112705, 225655,
    246566, 78627, 155787, 239679, 294656, 328092, 7790, 174584, 251332]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [8093]
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [8089]
private theorem eq44 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -1, -2) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,7,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,5,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,7,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,5,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,3,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,3,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,1,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,3,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,1,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,1,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,7,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,5,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,7,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,5,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,3,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,3,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,1,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,3,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,1,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,1,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,1,-2) (1,1,0) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-1,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-3,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-1,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-3,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-1,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-5,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-7,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-5,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-7,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-3,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-1,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-3,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-1,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-3,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-1,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-5,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-7,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-5,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-7,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-3,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-1,-2) (1,1,0) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,1,-2) (1,1,0) R06.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-1,-2) (1,1,0) R06.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq44
    sp44
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,0,1) (0,0,-1) (1,1,0) R06.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done44

theorem complete : Certified 17 29 dirs17 dirs29 (3,0,1) (0,0,-1) (1,1,0) R06.union 0 :=
  done0

end Sun273568.Quad.Geo3.R06.NegZ
