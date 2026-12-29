/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R01Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R01.PosX
/-- Packed bitset 0 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask0 : Nat := sunMask% [
  "a147c8910360810348898bf28903f0d9f3ffffffff898fcf8f834aff8bdffb8fe6a32364f54f46e33f7fff",
  "fff1f113f8a98bdccdcfc0f01f40000f68200f6ffffff0001f4008ff48988fff888ff00f8f68f88fcfffff",
  "fc8a8fc0f04f42431fd3d51f51511ff2000f5ff84f411117f444466f00024ffffff622226008f24889ffef",
  "8c8ac22fa26ff88aeff1066e22336020424a411353111f555113f10082f0808343b73f72a2a266e6667fff",
  "fff3f3377ffffffaaaffefbbbbf6efe66ffbbbfff22666b22366a26262fbf373b3ff7bf333f2a2227ff237",
  "62016f4200a2633133db99bbf206a24f4cf64a88afcf88aac22fa24bffffdff0666713335a3272624f337b",
  "99bfd35973f2003a5200f3f0810e40900260f00248888af08206408ff24a888fcf888ae08f8e48f88acfff",
  "0666820240a142cffffff3913f51d193f0ff025081034g108/8a8ffc222ff6f80f3488afbf010f36018f3c",
  "8d8ffcf88fbcccfffc8f8ffcffff77ffffff020f34ac9fbd399ff5f5bf3fffffff100f348a88ee13202602",
  "00ff8e8caf020026139f37ceccfefaa8be02f8269f88aefff066422027464466aff9bfffffff17113f13f3",
  "37020036f4ff6456f46654f464fcfcef76f66f54ff64dcfcfcffffff54fc6cdffcecffffff54f46476fe76",
  "74f57575fdf577f77fdff56554f4ff46c46f0220268888ac8888aff44564f0ff248898fcf9f9bf00f834ff",
  "ffffff006641242402042f6f55753111f515933f1f1135232236g216/632f662fff26676ff6abafaf232f2",
  "623afa6afaffefbafae23ff26g12/67ef67232f26273f37777ff737bf3f232ffffb3f36400464622af62f3",
  "2268889af8888ac008f258888fcffffff0fff249f9ffdff00664020f4122424f633373159f515113f54446",
  "5f11135510464c888ee400064eaaaef4000ff408f64e8a8fcf988ec51f975cf8cedff0f66622266420474f",
  "c9ffd7111f5ffffff400065515f7590006480012e8004268c88aff00024808f2e8888fcf888ac80ff248f8",
  "8ecff0f66c021a4860424ffffffb191f595513f800125f00f34c4c464d5577ff55577ccfcefe66676e6ef6",
  "6ffffffffddfdffffffdfddfdff4466c66464d64465f4fd75fd55f5d5f57fff5467c4447444f46fc8f8af1",
  "0f065b8f8af8ff025aaffaf88fcfdf8f8af10f8a58ff8adffff7740f025ffffffacf9bd3ffdf595f93f01f",
  "025ffffff00006ff0102f00102f9888ff48006f008f6ffffffff888af00f82f8f88fffffffff0202f8a8ca",
  "f2415bf3111ffb5133fff282f04003g109/980165c021a78409f5ffffff8001258f8f258889fdfc8fbdb0f",
  "9f58f89afff8deff2232fc64565e6557ff111f5ffffffaaabafc889bd04c06404612f04c6248cc8af5551b",
  "544cf249dd9fdfdffbf2ffa268fc8acff60665c7464175535245f753579f59dd9bf04f0f504503c2222661",
  "111f746446488f9ef0f002444cf64ffffffff88ec00f8248f8aacff01664020244e54652c11353311f5151",
  "13f8080250180f4"]

/-- Packed bitset 1 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask1 : Nat := sunMask% [
  "810740910360810348898bf08103f099f3ffffffff898fcf8f8348ff8bdffb8fe6a32364f54742e33f7fff",
  "fff1f113f8a98bdccdcfc0f01f40000f60200f6ffffff0001f4008ff48988fff888ff00f8f68f88fcfffff",
  "fc8a8fc0f04f42431f53111f51511ff0000f5ff00f411117f444466f00024ffffff222226008f24889ffef",
  "888ac22fa26ff88aeff10666223360204242411353111f515113f10002f0000343b33772a22266e6667fff",
  "fff3f3337ffffffaaaffefbbbbf6efe66ffbbbfff22666b22362a26262f3f373b3ff73f333f2a2227ff233",
  "62012f4200226331335b99bbf202224f4cf64a88afcf88aac22fa24bffffdff026671333523272624f337b",
  "99bfd35133f200325200f3f0810640900260f00248888af08202408ff248888fcf888ae08f8248f88acfff",
  "0664820240a1424ffffff3913f51d113f0ff025081034g108/888ffc222ff6f00f3488afbf010f36018f34",
  "898ffcf88fbcccfffc8f8fbcffff77ffffff020f34ac9fbd311ff5f53f3fffffff100f348a88ee13202602",
  "00ff8a88af020026139f37ceccfefaa8be02f8269f88aefff066422027464466aff9bfffffff17113f13f3",
  "37020036f4ff6454f46654f464dcfcef76f66f54ff64dcfcfcffffff54fc64dffcecffffff54f46476f676",
  "74f57575f5f577f77f5ff56554f4ff44446f0220268888ac8888aff44564f0ff248898fcf9f9bf00f834ff",
  "ffffff006641202402042f6f55753111f515133f1f1135232236g216/232f662fff26676ff6abafaf232f2",
  "623af26abaffefbafae23ff26g12/676f67232f26273f37777ff7373f3f232ffff33f360000642222f62f3",
  "2268889af8888ac008f258888fcffffff0fff249f9ffdff00664020f4122424f633373111f515113f54446",
  "5f11135510064c888ee400064eaaaef4000ff408f64c8a8fcf988ec51f975cf88edff0f66622266420474f",
  "c9ffd7111f5ffffff400065511f759000648001268000268888aff00024808f268888fcf888ac80ff248f8",
  "8acff0f66c02124820424ffffffb111f595113f800125f00f34c44464d55777f55577ccfcefe66676e6ef6",
  "6ffffffffddfdffffffdfddfdff4466c66464d64465f4f575f555f5d5f57fff5467c4447444f46f88f8af1",
  "0f02598f8af0ff025aaffaf88f8fdf8f8af10f8258ff8adffff7740f025ffffffacf9bd3ff1f515f13f01f",
  "025ffffff00006ff0102f00102f9888ff00002f008f2ffffffff888af00f82f8f88fffffffff0202f8a8ca",
  "f24113f3111ff15133fff202f00003g109/9001658021278001f5ffffff8001258f8f258889fdf88fbd90f",
  "9f58f89afff89eff22327c64565e6557ff111f5ffffffaaabaf8889bd04406404612f0442248cc8af15513",
  "504cf249dd9fdfdffbf2ffa268fc8acff6066547464175535245f353571f59dd9bf04f0f50450342222661",
  "111f746446488f9af0f002444cf64ffffffff88ac00f8248f8aacff01664020244654652411353311f5151",
  "13f0000250100f4"]

/-- Packed bitset 2 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask2 : Nat := sunMask% [
  "g31/dg11/dbbg11/bg22/bbg10/bbg14/efffffededg21/ddffffdfffffdddfffffeffffddg16/effffdfd",
  "g134/3fffff7g37/bfffefffffffbg21/6fffff7fffffbfbg21/66feg33/ddg34/efffffdg347/efefff7f",
  "dg27/efdfffffdfffffafffffbg11/efff6fffffff9g27/7g35/eg13/eg14/7ffefff6ffff77ffff77ffff",
  "77g16/76fefffffcg10/dg16/cfdg33/6g12/ddff77g238/7g11/eg13/eg33/6ffffff7efff77ffff77fff",
  "f77g18/afff67efffffffffafbg18/bg26/6g17/77ffffffbbg14/7fbfffefefffffffffefbg11/cg11/dg",
  "11/bfffffffff6fffffffefffff9g136/7fffff5g23/eg13/dg11/dg21/6fffffdfdfff7g124/bebefffeg",
  "10/bg13/eg11/bbffbffbffbfbbg11/effffffffbfbg179/dfffbfffffbfddg22/ddffffddg20/66eg51/b",
  "ffbg20/eg11/bg125/"]

/-- Packed bitset 3 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask3 : Nat := sunMask% [
  "g108/efffffeg30/dg178/7g47/eg35/7g29/66g77/dg455/7g82/77ffff77g16/7eg35/cg52/77g238/7g",
  "77/77ffff77g22/e7g10/ag65/77g245/7g23/eg59/7g125/efffffeg10/bg305/66g88/bg125/"]

/-- Packed bitset 4 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask4 : Nat := sunMask% [
  "g44/bg35/bg11/bg23/edg35/dg11/dg16/effffffdg178/bg11/bg60/eg425/eg215/eg35/dg47/dg352/",
  "eg11/bg71/bg23/eg252/dg11/dg160/beg40/bg11/bg12/eg10/bg192/dg23/dfffffdg22/eg213/"]

/-- Packed bitset 5 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask5 : Nat := sunMask% [
  "g108/efffffeffdg41/eg164/7fffff7g41/eg29/6g35/effeg638/7ffeg86/7g347/6g11/ag392/dg146/",
  "bg50/effffffffbg185/bg32/dfffffdg20/6g77/eg137/"]

/-- Packed bitset 6 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask6 : Nat := sunMask% [
  "g31/dg48/bg11/bg52/dg36/effffdg228/bg22/6g71/eg569/6g35/cg401/7eg76/7g239/7fffff7g23/e",
  "g47/6g137/ebffffeg24/eg292/eeg213/"]

/-- Packed bitset 7 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask7 : Nat := sunMask% [
  "ff15ffff31g12/bg11/bfffffffff99fffff9bfffffbfffb9ffffffbfff7fffff33g10/91bg15/e3fffff3",
  "g29/effffeag10/eag11/effffeg12/3fffff3g16/11ffff76g22/8fbcfffffeffcfbfffffffff9dbfff32",
  "76fff736ff6ff4fff1bdff11f7ff5f7g16/bffffbbg34/bbbffffeefffbbbfffbaefffffffffefafffffff",
  "ffbfffffbbbg21/3ag22/efeefffefeffabfefffaaeffffffff2666fff737ffef26fff3bffffbfffff73g1",
  "5/55ffffd5g10/efeg11/ecfffefefffffffffcecffcfecfffc66fff664g14/77f7ffddg157/cfffffdg11",
  "/cfffffcg17/4fffffdfffffdg20/bbffff3g11/bfbfffffffffbfbfffffffffbafeffffbefffabefff27e",
  "fff63fffff7efffbbg135/cdffff3g11/afag11/ecfffcfcfff9fffff8bg30/dfff9f5ffdf7g340/5ffffb",
  "ag10/afafffffffff8ffdfffcfcg10/aeff9g25/bffffbf7ff9f3g16/5ffffddg24/edfffdfdffcfedfffd",
  "fdffcdefff4fe7ffffe7ff6ff5ffdffdg26/3bffff33g10/efefffffffffafaefffefefffaaeffffaeffff",
  "ffffaf66ffffffff6f26ffffffffbbffff777g15/ddffffdg23/effeffffffffddfdffffffffddfdffcdfe",
  "fffefcg14/ddfdfffdg36/bg11/ag11/afffffag17/2g11/bg11/bg15/5fffff5eg10/eg23/ceg10/ceg11",
  "/effffeg11/5fffff5g125/15ffff31g22/9ffdfffffdfffffdfffffdff99ffff9dfffff7fffffffdff55f",
  "fff19fdg20/c5g16/efefffffffffcfecg15/eeeffdcefff6466fffe64ff7f75ff5ffdff7ff5ffdg17/67f",
  "fff11g12/eg21/b9fdfff8adfffafdff4567fff62fff7f65ff1fbdfff3f7ff117g13/"]

/-- Packed bitset 8 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask8 : Nat := sunMask% [
  "ff77ffff75g34/bbg28/7fffff33g10/bg54/eg34/eg35/77g52/ddg11/7g11/5fffffdg64/bg11/bg29/b",
  "fffffbg23/7eg29/effffbbg28/effffff3fffffbg401/bg11/6g11/bg173/cfffff9g41/9g364/ag35/9g",
  "35/9g59/dg29/6fffffdg180/dg11/dg29/dfffffdg142/eg48/eg148/37ffff77g46/ddg11/7g10/55fff",
  "ffdg22/e7g16/eg35/ddg11/eg10/5g11/dg23/77g34/bbg28/7fffff3g11/bg15/"]

/-- Packed bitset 9 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask9 : Nat := sunMask% [
  "ff37fffff7g34/bbg16/bbg16/33g10/bg125/b9g40/dg11/ddffff367fffff7g10/3ffff99g23/bg40/bb",
  "bg10/bbfffbbg12/efffffffffbfffffbbbg21/7g26/efffffeffbbffffffafffffffff2666ffff37ffff2",
  "6fff3bffffbg23/dffffddg25/cg17/dffdffdfffc76ffff76g179/cg17/dfffffdg17/6fffffdfffffdg2",
  "0/bbffff7g35/bg12/bfffff27g11/7efffbg169/dfffffffffbg37/dfffbg396/bfffdg25/bfffffffffd",
  "g18/7ffffddg34/dg12/dffff4ff7ffffe7ffffffffdg29/bbffffbg25/bg10/bbfffffafffffffffaf67g",
  "10/67g38/dg35/dffdffffffffddfdffddfffffffeg14/ddfdfffdg48/bg11/bfffffag17/6g11/bg11/bg",
  "231/7fffff75g46/ddffffddg16/55fffffdg23/7g18/eg12/cg16/efffddffff6466ffff64ffff75ff5ff",
  "dffffffffdg23/9dg34/bbg11/bffff65f7g11/7ff5g11/99g14/"]

/-- Packed bitset 10 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask10 : Nat := sunMask% [
  "ff77g41/bg28/7fffff73g11/7g17/bfffffbg35/bg10/eag11/effffeg12/bfffffbg16/55g40/dg11/dd",
  "g11/7g11/5fffffdffffdg60/bfffffeg41/bg449/bffff7g48/ag23/bg136/dfffff7g30/efffffbfffff",
  "ag35/bg400/dg35/dg18/5ffffdg35/dffffffdfffffdg22/dg179/dg11/ddg29/dfffffdg131/eg47/eg1",
  "1/eg148/75ffff77g46/d9g11/7g10/55ffffddg71/effffdcg11/effff7fffff5g11/dg23/d9g35/9ffff",
  "f9g28/dg11/dg15/"]

/-- Packed bitset 11 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask11 : Nat := sunMask% [
  "ff77ffff37g34/9bg28/7fffff33g10/bbg16/eg41/eg29/eg35/9bg28/9g23/9g24/bfffffbg64/bbg11/",
  "bg28/bfffffbg47/eg11/abg23/7ffffeffffff3fffffbg347/bffff3g23/bg11/bg12/bg23/bg179/bg41",
  "/bg347/7fffffbg10/eg11/cg23/dg35/dg18/7ffffdg35/cg35/dg167/eg23/dg29/dg131/dfffffdg35/",
  "ceg10/dg12/effffeg11/dfffffdg131/77g46/dg12/7g10/57ffff7g137/33g34/bbg11/bg16/7fffff3f",
  "fffffbffffbg15/"]

/-- Packed bitset 12 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask12 : Nat := sunMask% [
  "ff76ffff72g20/eg13/bbfffffeffeffag10/bfffff7fff6f33ffffffff3f33ffffffffeffeffaffbffefe",
  "ag26/effbfffffbffafffffbfeag16/efffaffbffffffffbffbg11/eff7f77g32/effffffffdg10/edg11/",
  "7g11/dfffffdfffffdffffffff6ffcff3f7fff3f3g27/afffffffbfffeffeffffbg21/2fbfffbfbfffbf3g",
  "21/ef6eg38/eg19/77ffff6fff7ff7g350/afaaff3fb3ffffffffefeeg26/afffffbfaag20/affbfffffff",
  "f3f33ffffffffbg115/eeffff2affffffffbfaag14/bffafffffbffbffag22/6fffffffffbfbbff7g11/7f",
  "fag326/7fffff6f2fffffffffafafffffffffefffffag11/ag19/3fffffafffffffffbfffff7f3g15/7f3f",
  "ffffefffffffffefbfffffffffeg13/bfffffffffeg13/2fffff6fffffbg21/7g14/3g11/ag17/afffffbg",
  "41/bfffff7g35/dg23/dg11/dg29/dfffffdffffffffeffdg110/bfbafffffeg10/eeg22/bbg10/aag10/a",
  "effffefffffbfffbfbbffffbbffffffffbffbg110/bf33ffff37g26/bffbffffffffbfffffbff9g10/37ff",
  "ff7fffff75ffffbdg17/9ff6fe7ff7ff7ffffffffefeg27/effeffffecg11/effffffffeg14/dffffffffe",
  "ffcffafaaffbfbbffffffffaffbffffffffeg13/bbffeffag16/eeffffffffafbfffffffffbfbg15/"]

/-- Packed bitset 13 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask13 : Nat := sunMask% [
  "fff6fffffeg41/efffffeg23/7g11/7g125/7g53/dg11/7g11/dg26/7fffff7g41/eg29/3fffffbg29/eff",
  "eg425/eg215/eg434/6g11/ag65/bg23/7g53/eg218/dg29/dg185/eg11/eg14/bg179/bfffffbffdg11/7",
  "g11/5fffffdg77/eg158/"]

/-- Packed bitset 14 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask14 : Nat := sunMask% [
  "fff7g41/bg11/bg23/3g11/3g23/ag35/bg47/bg17/7g53/dg11/7g11/dg77/eg545/bg23/bg11/3g161/e",
  "g11/ag35/bg725/dg29/dg137/eg35/bg11/eg11/eg17/bfffffbg125/7g53/9g11/7g11/5fffffdg71/ef",
  "ffffcg11/eg47/bg35/bfffffag56/"]

/-- Packed bitset 15 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask15 : Nat := sunMask% [
  "g51/eg29/7g11/7g11/eg11/eg95/eg104/7g53/effeg32/bg461/7g11/effeg26/afffffbg38/7fffffff",
  "fbg131/bffeg17/effffffffbg35/bg353/7g11/bg119/eg23/eg47/7g26/eg17/eg125/dg29/dg137/eg1",
  "1/eg35/eg11/eg14/bg17/bg170/dg11/7g11/5fffffdg26/7g11/eg29/effefffffcg47/eg110/"]

/-- Packed bitset 16 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask16 : Nat := sunMask% [
  "fff7fffff7g34/bbg34/b3g10/b3g22/eg65/eg36/7g53/dg11/7g11/dfffffdg64/bffffffeffffbg60/e",
  "g64/eg360/efffff7g47/bg23/bg137/eg448/bg71/bg23/eg65/eg186/dg11/dg29/dg172/bbg10/bbg11",
  "/eg10/bfffffbfffffbbg124/b7fffff7g47/dg11/7g11/5fffffdg77/dg11/eg146/"]

/-- Packed bitset 17 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask17 : Nat := sunMask% [
  "ff75fffd55fffffffffddg10/dg11/d9g24/7ffff75ffff37g10/bdffff9g11/effffdcdg28/eeffffccg1",
  "0/ddg11/effffecfffffdffffddfffdddfffddg10/dddfffcccg21/ecffffcdg10/effffffddg16/eefffc",
  "fdfffdfdg58/bfffffbg11/bg29/bfffffbffffebg10/77ffff67eg21/eeffffefeffffaeg28/effffefff",
  "fffbg10/eag11/5g17/cg17/cg17/dg29/7fffffdg234/efff7f5g27/efdfffefffffefffffffdg11/6fff",
  "ff4fffffdg15/7g119/6f4fff7g11/cg11/cfffffcfcfffffffffeg19/cfffff5fffffffff7f5fffdg342/",
  "c4ffffeefffffffffdcg10/dcffffdccg16/dg12/6g15/7fffffdddfff7cg10/55dfffcccg21/cfffffeee",
  "fffdccg33/cdffff555fffffffffdg119/5f5fff5f7fffffffffcg11/eeg12/dg11/dg21/4fdfffdf5fffd",
  "fdg123/ecefffcdg10/edg10/cg11/dceg10/dg12/efffffffffcdffffddg11/eg119/47ffff67g22/eg10",
  "/ecffffeffffffddg11/7fffffdfff655fff555fffffffffeeg10/ee6g27/eg37/6ffff77fff77g34/777f",
  "ffffffffeg24/beg10/bg17/7fffffbfffffbfffffbffff6afffffffff"]

/-- Packed bitset 18 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask18 : Nat := sunMask% [
  "g31/dg11/dbg29/7fffff3g11/bg59/eg29/eg16/dg168/bg47/bg59/eg394/7g35/eg173/6g35/cg53/dg",
  "348/eg107/eg208/7fffff7g23/eg47/5g11/dg342/efffff6g23/eg11/eg35/7fffff7g22/eeg113/7g35",
  "/bg29/7fffffbg27/"]

/-- Packed bitset 19 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask19 : Nat := sunMask% [
  "ffffffff7g35/9g29/7fffff3g11/bg17/eg41/eg11/dg17/eg11/dfffffdg17/dg29/cg23/dg95/bg47/b",
  "g47/eg11/ag29/eg1025/eg11/cg59/dg59/dg35/dfffff5g161/eg185/cg53/dg29/dg137/7g35/dg11/d",
  "g23/5fffff5g137/7g35/bg29/7fffffbg27/"]

/-- Packed bitset 20 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask20 : Nat := sunMask% [
  "ff7fffff7dg34/bg29/7fffff3g11/bg59/ddg10/ddg16/effffffdffffddfffffdg166/bg11/bg35/bg59",
  "/bg29/eg360/eg65/eg185/dg47/dg352/eg101/7fffffeg35/dg35/dg167/eg12/dg11/dg161/eg65/eg1",
  "48/7fffff7g47/ddg22/5dffff5dg22/eg66/eg46/7g35/bg29/7fffffbg11/bg15/"]

/-- Packed bitset 21 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask21 : Nat := sunMask% [
  "g44/bg29/7fffff3g11/bg17/eg35/efffffeg29/eg16/dfffffdg162/bg47/bg16/7g29/eeffffeffffff",
  "ag53/eg29/eg17/eg328/efffffeg47/7g119/7g35/dg414/eg10/dfffffdeg52/dg17/7g29/cfffffeeff",
  "ffdg42/7g10/dg149/eeg58/dg126/eg95/eg149/eg47/7fffff7g11/eg214/7g10/"]

/-- Packed bitset 22 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask22 : Nat := sunMask% [
  "g12/88fc888af0c0222fff00001080fff20f8100ffffff531951000842f9ff999f9ff9000000210ff00401",
  "0g25/2af62ffffffffa2f37aaaabfaa2f272aa6372a22276a6a272af267fbfbffbfbfbffa2a37fa22ff6e6",
  "f2g26/0f410faf04fff2f00f33333f8ff8afaa262fa22f3f44c44f004fbfff999fffffff10200ff00f0f45",
  "44g25/00f48008f2f0402f806222b2800f82ca88a82000c14248801f15d3f9f999dfdf99fffffff000g32/",
  "99ff994cf454446f44028010808f0202f0400000055008f00000f2fff9999f9f9f10010f2000f18c8c8g25",
  "/54f54fffffff646fcc644454cfff5fffffff444f45c44f5cc45446fdfdffdfdfdd66ee666666f64444cg2",
  "5/06f4840ef4c0ffffff06ff99a6ffa25ff1d106f081ffffff17f1dbffff999fff9b06f0f026f4f007f18g",
  "25/00f54008f44800af004fc454d59f13028400048401409c0400f442f9fd999f9f9d0c940028c4f004845",
  "g25/44f40048f040603f00f11111ffffffcb9f00547445f47c4444f04affffffdfbf99e058006090f0g150",
  "/18af20108f9f919f139f8f01108f01588f0074cf46f9ff99dfdfdd108f0030aff0148f0g25/00f40fffff",
  "ff0f2f02001432800f0a67c446000f03400c02f00c42f9fd9bffdfff2124022204f20c0c0g26/0f44008f0",
  "c0002ff000f050ffffff02a040002145762a620fa042fffbff9fbfd9142440a0a0f044204g133/81fc0419",
  "f951ffffff01f810ffffff83f80001f8f9f9f81027fa62fbfbbb9fff9901f80021f8f005fc0g25/06f500f",
  "fffff222f00232732820f022fa7221f1111daf900220fc2fbfd99ffffff0e8300ffffff06090g25/26f6aa",
  "fafff3233ff222f232ffffff2af2a3262223ffffff2a2362fbfbbbbfbfff66ee662222fa66666g25/02f40",
  "808f048002f0804001a804f0f42820846444dca888cf1315bfbfb999f9f99g12/0f00g26/00fc003bf9510",
  "03f02202810802f8202a920f22a23402800002f42f9f9b99fbf99a029002028f3842a0g25/cff475ccf474",
  "c46ff4c44474ffffffc6c674ccccfdc46c75c44f76fdfdfddfdfffcfc475e6f6f4cf44g32/6cff4c602f28",
  "600f18e02f0affffff60ff99f31f1b711fdbf9ffd9ffff99600f0f701ff8642f0g25/44f4ff08ff4f88af8",
  "8ffffffc80f0a539113000001f01800008042f9f99f9fff990000002010f014f00g25/22f62208f84099ff",
  "99000030a22f2303800f400801400f0200004ff9f9f9ff9f990110f0a8a8f804001g28/4008fffc80f2f01",
  "cf445fcf0ff22fa2225f5555cf4c460f20dfffffffff9f991f40002f23f2ff000g13/"]

/-- Packed bitset 23 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask23 : Nat := sunMask% [
  "g12/88fc880af040222fff00001080fff20f8100ffffff531951000042f9ff999f9ff9000000210ff00401",
  "0g25/2af62ffffffffa2f37aaaabfaa2f272aa6372a22276a2a272af267fbfbffbfbfbffa2237fa22ff2e6",
  "f2g26/0f410faf04fff2f00f33333f8ff8af2a262f222f3f44c44f004f3fff999fffffff10200ff00f0f45",
  "44g25/00f48008f2f0002f802222b2800f828a88a82000c14208801f15d3f9f9999f9f99fffffff000g32/",
  "99ff994cf454446f44020010800f0202f0400000055008f00000f2fff9999f9f9f10010f2000f18c8c8g25",
  "/54f54fffffff646f44644454cfff5fffffff444f45444f54445446fdfdffdfdfdd6666666666f644444g2",
  "5/06f4840ef4c0ffffff06ff91a6ffa21ff1d106f081ffffff17f1d3ffff999fff9b06f0f026f4f007f18g",
  "25/00f54008f44000af004fc454919f13028400008401409c0400f442f9fd999f9f9d00940020c4f004845",
  "g25/40f40048f040603f00f11111ffffff439f00547445f47c4440f042ffffffdfbf996010006010f0g150",
  "/10af20108f1f919f131f8f01108f01508f0074cf46f9ff99dfdfdd108f0030aff0148f0g25/00f40fffff",
  "ff0f2f02001432800f0267c446000f03400c02f00442f9fd9bff9fff2124022204f204040g26/0f44008f0",
  "40002ff000f050ffffff02a040002145722a620f2042fffbff9fbfd91024402020f004204g133/01fc0419",
  "f951ffffff01f810ffffff03f80001f8f1f1f81023fa62fbfbbb9fff9901f80021f8f005fc0g25/02f500f",
  "fffff222f00232732820f022fa7221f111152f900220f42fbfd99ffffff020300ffffff06010g25/22f622",
  "fafff3233ff222f232ffffff22f223222223ffffff222362fbfbbbbfbfff6666662222f266666g25/02f40",
  "808f048002f0800001a800f0f02820846444dca888cf1315bfbfb999f9f99g12/0f00g26/00fc003bf9510",
  "03f02202810802f0202a920f22a23402800002f42f9f9b99fbf992029002028f3042a0g25/cff475ccf474",
  "c46ff4c44474ffffffc6c674ccccfdc46c75c44f76fdfdfddfdfffcf4475e6f6f4cf44g32/68ff4c602f28",
  "600f18e02f0affffff60ff19f31f1b711f5bf9ffd9ffff99600f0f701ff8642f0g25/44f4ff08ff4f88af8",
  "8ffffff800f02139113000001f01800000042f9f99f9fff990000002010f014f00g25/22f62208f04099ff",
  "99000030a22f2303800f000001400f0200004ff9f9f9ff9f990110f0a8a8f804001g28/4008fffc80f2f01",
  "4f445f8f0ff22fa2225f55554f4c460f205fffffffff9f991f00002f23f2ff000g13/"]

/-- Packed bitset 24 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask24 : Nat := sunMask% [
  "g12/dffdffdbf9ff7f7fff7f337ffbffffffb9g10/9fffdb99fffbffffff9fff7f11ffffffff7f957g25/7",
  "ff7fffffffffbbfffffbbfffbff3ffbbfbfffff77ffffbf7bff7ffbfbffffbfbfffbfbfffbbff7g32/7g16",
  "/33fffbfffffbbbg10/dffffb17fffffbbg10/3bfff1bffffdf7g25/dffdg16/bbg10/b9fffffdffffffff",
  "df9ffffff9ffdfdg11/99g38/7ffff7ffffff7ff3f7ffbfbffffbfff77777ffffff7777f7fffbbfffbfbf7",
  "733bf773fffffffbg25/57f5g33/75f75dfdffdfffffffffdffdffffdffffff77fff7g30/5ff7f57ff7f5f",
  "fffff7fffbfffffbffffbfdfff7f5ffffff7ffbffffffbdffffbffff3fd7ffffd7g29/5ffff7dbfffdfbbf",
  "3f7fff77f79fbffbffbfffdffddf9ffd53ff77fffffddf9fbd7f9fbdffdffd77ff7g34/3f77fff7fff3777",
  "g14/7f77ffffff7ff37fffffffffbffffffbff7fbbf7g150/7bffffffffbfffff3g19/7ffff7fbffffdfff",
  "fd77ffbd77fff577ff7g37/7f3f3f7f7f77d31f7ffffdfff75ff7dfddfff31d77ffffffffdfff7775bg10/",
  "dbg26/7f5f55bf1f7ffffff7ff37ffffffffbbbfff7f777ffbfff5fb177fffbffffffff7737fdffbffdg13",
  "8/d7fffffffff5g29/dfffffff7ff7ffbffbfdfffff77ffbd77fff777ff3g26/7fff7g15/777ff5f7fffff",
  "ffff7577fffffff75ff7fffdg10/dg10/7dd7g37/733fff7ff337fffffffbfbbg20/bffbfffbg15/77ff7g",
  "38/bbfffffbg17/ddffff9dfffbf9fffbfbffff9g17/99g26/dffdf57ff9fdf3ff7ffffbbfdbffbffbf9bf",
  "f7ff77dffffd53ff77fbf9bdffffbff7f9bd77fff7fffbbg25/dffdffdffff5f77fffffff77g11/dffddff",
  "dffdfdd7fff7fffdfddfdffffffdfdf7ffffffddg37/df37f3fff7f3ff77f3ffffffff7fffdffdfbff7dff",
  "ffffffdffffbdff5fbff7fffff7ffbg26/7f7ffdffffffbbfffffffffdb9ffffff9fff755f7ff9dffdb99f",
  "ffff9ffdffffff711fff739f7g39/dfdffffff7f7777f7ff7ffffffff75f7fffdfff77777ffffdfdffdffd",
  "7755fdfffffd77f5g32/dfffffff7g18/bffff55ffdfddffdf71g10/dffdff5ffdfffbf7ffd1g14/"]

/-- Packed bitset 25 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask25 : Nat := sunMask% [
  "g12/dfffffdbffff7f7g10/bfffffffbg16/dffffbffffffdfff7f73ffffffff7fd7g60/bg11/bfffff7g1",
  "1/bfffffbg62/bfffffbfbg10/dfffff77fffffbbg15/5bffffdf7g58/bg183/7f7g38/dfdg27/77g34/dg",
  "21/bg10/bg24/bfffffbffffbg38/5ffff7dbfffffbg11/7fffffbfffffffffddffffdg11/ddg16/df7g40",
  "/7fff7g34/37g16/bg168/bg32/bg14/bd77fff777ff7g41/bffffffffbg16/dfdg17/dfffffffbg11/bg3",
  "0/ddg24/bfbg23/bg13/dfffffdg179/dg18/dfffffffffbd77fff777ff7g26/7fff7g44/5ff7g14/dg51/",
  "7f7g16/bfbg44/77g72/dg63/dfffff7ffffff3ff7fffffbfdbfffffbffbfffffffdg12/bffffffffbffff",
  "fff7fffffffffbg60/dg11/dfffff7fffffdg11/dg49/bg27/dffdg14/dfffffdffdg40/7f7ffdffffffbg",
  "10/dbg18/dffffffbfffffbffdffffff757fff77bg146/dg26/bffffffffdfdfffff77g10/dffdffffffff",
  "fbf7ffd3g14/"]

/-- Packed bitset 26 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask26 : Nat := sunMask% [
  "g26/7g18/bg10/dfffffdg11/dfffff73g11/7g54/7fffffbg29/bfffffbg58/bg11/bg17/7fffffbbg11/",
  "bfff7bffffff7g46/bg11/bg16/dg11/dg12/bg178/df77ffdg32/7g35/5fffff7g21/bfffffff5g22/bg1",
  "2/dg56/dfffffffbfffffffffdg19/bfffffbg11/7g34/3ffffff7g24/7fffffffff3g23/bg205/dfffffd",
  "fffffdg44/7fbfffff7fff7f7g82/7fdfff7f7g29/7g232/bg11/bg11/bg30/7g16/7fff5g23/5g29/dg48",
  "/b77fffffffffbg48/7g63/dfffffdffffffbfffffbg22/dg36/bg23/bg13/dg11/dg11/dfffff7g41/7g3",
  "5/dg11/dg11/dg52/3fffff3fffff7g15/dg14/dg22/bg28/7g29/bg10/dffffffbfffffbg10/57ffff7g1",
  "79/dfffffdfffff7g11/dffdfffffdfffff7ffd7g14/"]

/-- Packed bitset 27 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask27 : Nat := sunMask% [
  "g12/dffdffdff9ff7f7ffffffbg11/9g16/d9g10/dfff7f51ffffffff7fd5g47/bffffff3fffffbg11/bff",
  "fff7ffffbffffffbfffffbffffbg53/bg11/bg16/77fffffbbg16/bg65/bg41/bg181/ddfdffdfffffffff",
  "dffdffffdg47/5g16/bfffffbffffbfffffffdg16/bdffffbffffbfffffffdg30/dfffffdg21/bfffffbff",
  "ffffddfdffdg11/ddfdfbdffffffffdffd7fff7g34/7ff7fff7g31/7ff37g175/7g52/d7g10/dg46/bg16/",
  "dffffffffdffdg23/dbg10/dbg28/dfdg251/dg28/bg42/7g33/dg10/5ff7fffdg10/dg11/ddg38/7fffff",
  "fffbg11/bg44/7g68/dffffddfffff9fffffbg22/ddg26/dffff57fffffffff7fffffbfdfffbfffffbffff",
  "fffdffffd7fff77ffffbdffffbg17/bg70/dfdfffffffffdfdg21/dg67/dffdg14/dfffffdffdg42/7ffdg",
  "17/dg19/ddfffff9fffff9ffdfffffff55fffff9g179/dffffddffff75g16/5g11/d5g14/"]

/-- Packed bitset 28 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask28 : Nat := sunMask% [
  "g19/bffffff7g10/bffffffbbg16/9ffffbffffff9fffff33g10/9g59/bfbg27/bfbfffffffffbg53/bg11",
  "/bbg16/37g17/3ffff3bg52/bg11/bbg16/9g11/dg11/bbg141/7g36/dfffffdg28/7g56/bg10/bg24/bff",
  "fffbffffbg43/7fbfffdfbff3ffffffff7fffffbffbffffffdfffffdf7ff77fffffdffffbdg11/dg46/7ff",
  "fbg30/37fffffffffbffffffbffffbbg162/bg48/dg50/bfbg96/dg25/bbg11/bg23/bffdffbffdg139/7g",
  "56/bffffffff7g14/bg26/7fff7g20/7g22/75ff7g76/bffffffffbfbbg20/bffbfffbg89/dg35/dg38/df",
  "bffffffffbffbfffffbfbbg12/dfffffffbfbbdffffbffffffff7fff7fffbbg36/5g23/dffdffffffffdff",
  "fff7fffffdffdffffffffdffffffffdg38/dffff3fffffbg18/dffdg14/dffffbdffdg13/bg26/7f7fffff",
  "ffffbbg10/b9g11/dfffff9fffff9bfffffbfffffffff713fff73bg178/dfffffdfffff77g10/dffdg14/d",
  "g15/"]

/-- Packed bitset 29 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask29 : Nat := sunMask% [
  "g17/dfff7g19/7ffd37fffffffff5f75ff5g11/dffdff737dfffffffff7g30/3g29/bg16/bfffffbg10/7b",
  "f7fffbffffffbg29/7g16/bg11/77g11/7ffff7fffffbbg10/3ffff7bfffff77g46/bg10/dbfdffdffdffd",
  "fffffdffffffbffffdffdffffffffdbg37/dg15/bg16/dfffffdbfdffdffffffbffffdfffffdfffffdffdf",
  "fdg49/77g14/dg23/dfffffff77g41/5fffff7g17/7fffbf5fffff7g35/5fffbg30/7ffff77g15/df7fffd",
  "f3fffdf7fffdf7ffff7g16/d73fffffffffdg36/3f7g20/dffffffff5ff7ffffff3g13/dfffff5g160/3ff",
  "fffbfffdf7fffdf3dffdfffffffbg11/bfffdffdffdf7dfffffdffdf7g29/3g11/b7ffff7g10/777ffff7f",
  "ffff3g23/bg41/7dg11/5fffff7g11/5fffff7ff7f77g23/dg149/5fffbf7fffffffffbg13/dfffffdfffb",
  "b5fffffffffbbffffffdfffbb7fffbf7ffffbg47/3fff5f7ffff7g11/bffff5fffffffbg11/3g58/bg18/7",
  "7g15/bg12/77g57/bbg10/bffffdfffffdbbffffbfffffbbfffdg17/dbg35/bf7fffff7fffbf7ff7ff7fff",
  "bf7fffffffffbf5ff7g17/7bf5fffbg49/5g29/dffdg11/dfffffd77ffffffdffdg37/7fffff3fffff7fff",
  "ff7g15/df3g27/dfffffff3g35/7fffffbfffffffff7ffffff337ffffffff5bf7fff3fffffbbfffffffff5",
  "7b7ff7g49/bffffbg10/dbbfffdg12/bfffffbffffdffffffbfffffbfffffbbg42/7g17/7ffdfffff7ff7f",
  "f7g11/dffdff5fffff7ff7ffd7g14/"]

/-- Packed bitset 30 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask30 : Nat := sunMask% [
  "g41/7ffff7g12/7g94/bg77/7g53/bg23/7g311/7g42/dg23/7g11/7g35/dg58/7fffff3fffff7g29/3g78",
  "/5g23/dg215/dfffffdfffffdg34/7g11/b7ffff7g11/7fffff7g71/7dg11/7fffff7g17/7fffff7g226/b",
  "g11/bg11/bg47/3g35/bg120/7g155/7g11/7g23/5g23/5g83/dg70/7fffffbfffff7g59/bg35/7g23/7g1",
  "2/7g185/7g47/dg11/7g18/"]

/-- Packed bitset 31 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask31 : Nat := sunMask% [
  "g17/dg41/dg17/dg46/bg29/bg47/bg83/bg90/dg23/dg89/dg29/dg143/dg71/dg64/bg114/dg23/dg215",
  "/dg11/dg412/bg23/bg47/bg35/bg179/bg35/bg96/dg77/dg29/dg29/dg46/bg65/bg41/bg17/bg23/bg8",
  "3/bg47/bg90/dg30/"]

/-- Packed bitset 32 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask32 : Nat := sunMask% [
  "g44/dg11/dfffffdg11/dg79/bg131/bg87/dg11/dg23/dg179/dg74/dg71/dg62/dfbfffdfffffdg35/dg",
  "68/dg23/dg182/dfffffdg26/dffdffffffffdg155/dg239/dg16/bg11/bg11/bg47/bg27/dfffffffbg17",
  "9/bg21/dg13/bfffdg92/dg77/dg29/dg29/dg46/bg27/dg37/bg41/bg41/bg11/bg53/bg17/bfffdg23/d",
  "g19/bg63/dg26/dffdg27/"]

/-- Packed bitset 33 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask33 : Nat := sunMask% [
  "g17/dg59/dfffffdg40/bg29/bg47/bg46/bg36/bg10/bg71/bfffffffdg15/bfffffffdg47/dg15/bg25/",
  "dfffffffffbg19/dg143/dg27/bg43/dg64/bg114/dfffffffffbg13/dg172/bg42/dfffffdfffffdg34/b",
  "g340/bg23/bg12/bg10/bg12/bg47/bg35/bg70/bg107/bg29/bg29/bg47/bg11/bg11/bfdg27/bg79/dg7",
  "6/bg65/bg58/bg11/bfffffbfffffbg223/dg30/"]

/-- Packed bitset 34 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask34 : Nat := sunMask% [
  "g12/dffdff9ff5ff3fffff5ff5779ffff73fd93fffffffdfdfffffddffffffffbfdfff7f51ff3fffff7f75",
  "g44/bffbffbfff373fff3g11/bf3ffffffffbffbffffffffb37fffbg41/b7g10/3ffffffbfffff7g15/77f",
  "ffffbbfffffffff7f7fff7bffff777g25/dffdfdfffbg11/bffbfffbfffd9bfffddfdffffffbfdfffffffb",
  "dfffffdffffffffd9g140/5ffdffffffff7ffffdg20/df75g15/dfffffffdffff777ffff77f7g27/7ffff5",
  "5g11/1fffbfbfffb77ffbfffffff5ffffff3ffbffffffbdbfffff3ffbf7bffffd3ffbg26/dfffffdff57ff",
  "fffffdfffffffff3fffdf3fffdf7fdfdfbg10/dg14/7ffdff7fdf7g31/dff1fffffff7fff5f7g15/5f5fff",
  "ffffff1g13/dff7ff7ffd9f5g167/7ffdfffffdfffffdg20/dffdff7fffffdffdg27/5g11/bfffb7fffd7f",
  "9fffff7ffd7fffff7fdffdffff7dg14/bffdbfffffff3f7d3g28/5fdg12/7ff577fffffffffdfffff7f7g2",
  "3/dg159/dffffffffdffdffffffffbffdfffffdfdfffdbg11/bffffffdbffdbf7ffdf5g33/5f5g10/b7fff",
  "737fffff7g16/bdff5ffffffdbdffffffffdg11/5dg38/3fffff3ff377ffffff3ffbfffff777g15/bffbff",
  "fffffff7fffffff7fff7g47/bfbfffbfffdbffffddffffddbg10/bbfbfdg17/ddg26/dffff53ffd7fffffb",
  "73fff37ffffff3ffdbfffff77dffdbd3fffffffffbdffffffbffd373ffdf7ffff3g42/dg27/dfdg11/dg17",
  "/dfffdg32/7fffffffff3f7fff7fffff3g15/dfbf7g23/7fffff7f7fbg28/7ffbg37/ddffbff1fffff9ffb",
  "fffffbf55f7bf59g44/bfffbdg10/373fffbfffdf7fffffffbf73fffffbfdffdffd3f71f7bff9fd3f71bg2",
  "8/5f5bfffffbffff7g12/bfffffffd5ffffddffbf7g14/dff5fffbf7ff7ff55g14/"]

/-- Packed bitset 35 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask35 : Nat := sunMask% [
  "g24/7fffff7ff77fffffff3ffbg32/7f73ffffffff7ff7g47/bffffff7fffff3g11/bf7ffffffffbg12/3f",
  "fffbg53/3ffffffbfffff7g15/77fffffbg12/7ffffbg32/dffdg20/bfffbfffd9bfffdfffffffffbfdfff",
  "ffffbg15/d9g178/df75g15/dfffffffdffff7g37/7ffff5g12/3fffbfbfffbf7ffbfffffff5ffffff7fff",
  "ffffffbfbffffffffbffbffffd3ffbg26/dfffffdff5g18/3fffdf3fffdg18/dg20/7fff7g31/dff3g11/7",
  "g17/dg11/3g22/ddg172/dfffffdfffffdg20/dg11/dg54/bg41/bg11/bg32/5fdg15/7f7fffffffffdg21",
  "2/bg10/dg28/bg42/5g15/777g26/5ffffffdg22/5dg38/3fffff3ff377ffffff3ffbfffff777g18/bg17/",
  "7fff7g49/bffffffffbg10/ddg11/bg22/ddg26/dffff53ffdffffffb73fff3fffffff3fffbfffff77dffd",
  "fd3fffffffffbfffffffbfff3fbfffffffff3g42/dg27/dfdg33/dg32/7g37/dfff7g29/7f7g33/bg41/bg",
  "11/bfffffbf7g67/7fffffffffdf7g21/dffd7f77fffffffdff75g32/bg23/bfffffffddffffddg26/bfff",
  "fffffdg14/"]

/-- Packed bitset 36 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask36 : Nat := sunMask% [
  "g44/dfbfffffffffdfffffdg11/dg79/bg101/bg29/bg77/bfffffffffdg11/dfffffffbg195/dg74/dg16",
  "/bfffffbg48/dg62/dfffffdg41/dg101/dg173/dfffffdg26/dg11/dg46/bg348/dffffbg11/bg11/bg59",
  "/bg27/dfffffffbg179/bfffffbg15/dfbg11/bfffdg92/dg77/dg29/dg76/bg11/bg15/dfbg185/bg11/b",
  "fffffbfffdg23/dg19/bg63/dfffffdg51/"]

/-- Packed bitset 37 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask37 : Nat := sunMask% [
  "g24/bg47/bffffffffbffbg56/bg35/bg12/bffffbg53/bffffffbg28/bg17/bg32/dffdfdg18/bfffbfff",
  "fdffffdffdffffffffdfffffffbffffffdfffffffff9g157/dg20/dffdg15/dfffffffdg47/dg12/9fffbf",
  "bfffbg19/bffbg17/bfffffffdbffbg26/dfffffdffdffffffffdg13/dfffffdg18/dg56/dffbg11/dg17/",
  "dg11/bg22/ddg172/dfffffdfffffdg20/dg11/dg51/dff9ffffffffdg17/dg77/dg11/dg200/dg22/dg23",
  "/dffffbg40/dfdg41/dffdffffffdg62/bfffffbffbg38/bg69/bfbg19/dfbg10/bg22/ddg26/dffffffff",
  "dffffffffbg28/dbg23/bffdg49/dg29/dg33/dg70/dg69/bg41/bg23/bg51/bg11/bfffffffffdfffffff",
  "ffbffbfffffbffffdffdfffbffbff9fdbff9bg31/bfffffbg26/dg32/bffffffffdg14/"]

/-- Packed bitset 38 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask38 : Nat := sunMask% [
  "g41/7ffdb7fffffffffdfffffdg11/dfffff73g11/7g47/bg12/3g22/bg12/3ffffbg53/bg29/7fffffbbg",
  "15/7bffffff7g46/bg10/d9ffffddg10/dg23/d9g178/df77g28/77g41/dg16/bffffff7fffbfffffff5g1",
  "7/dg17/dfffbg35/57g17/7fffdf3fffdf7fffdg12/dg17/dffffff7g34/1g29/df5fffffffff3g13/dfff",
  "fffffd9f5g167/7ffdfffffdfffffdg20/dffdffffffffdffdg43/b7ffff7g11/7fffff7g29/bg40/5fdg1",
  "7/7fffffffffdfffffff7g183/dg23/dfffffdfdg16/bg10/dbffffff7g52/3g27/5ffffffdbg70/b77fff",
  "ffffffbffffff77g15/bg12/7g70/bg10/dg12/bffffdg17/ddg35/dfffffff7fffff7fffffffffdg13/dg",
  "11/dfffffffffdf7fffdf7g77/dg11/dg17/dfffdg42/3fffff7fffff7g15/dg37/bg28/7g47/3fffff9g1",
  "0/55f7ff7g71/dg12/bfffffbffffdffffff9fffffbfffff9g43/7g20/ddffffdfffff7g14/dff5fffffff",
  "f7ffd5g14/"]

/-- Packed bitset 39 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask39 : Nat := sunMask% [
  "g26/7g10/dffffffbbg15/d1ffffdffffff9ffffd337ffffffffd93g30/bg27/bfbg29/bfffffffffbffff",
  "fffbg26/dff7fffffffff3f3fff3bfffdffffffbbfffffffffdfffffdf7ffffffbg10/3ffff33fffdf77g3",
  "2/dfffdffffffffbbg10/bbfdfffffdffdbfffffffffdfbffffdffdffffffffbbg33/dffbdffff75ffffff",
  "fffbf7g19/5fffdfd57fffffbbfffdfbff5177ff517fdfd9fbg26/5g18/7f77g13/55f77f5dg10/dffffff",
  "dffffffff7f7fff7g35/5fffff5g13/7fffffffbfdf7fff7fffffff7g23/7f7fdf7g32/7dfffffffbff3ff",
  "fff77f5bff7fbbfbdf5ff75f5bffdf5g14/bdfdbf75fffff5f5bf7g29/7dffff7fff3f3g17/bdff7f75fff",
  "ffffff3g10/bfbdfffbffffb3g160/bfbfffbfffffbffdfbbffffdbg13/bffffffdfdbffdfffffff7bf3g3",
  "9/3fbfff7f7g14/73f77ffbg13/bg50/dff7df9fffff3fffffffff7fffffffbbfffffbff7f7bff7ffb7g15",
  "/dbffdf5b7f5g148/7g10/bg11/bg11/bg12/bg10/b7ffffbffffffbg29/7g15/3f3ffb1g11/3f7fffffff",
  "ff1fffffffbg10/77fffffffff9b3g26/7ffbffffffff3bffffffb37g34/bfffbfffffff77f7f7fff7ff7g",
  "32/dfffdfbbfbfffbbbfffdg11/dfffff9bfdfdfbffffffbfffffbdg14/9bg37/5fbfffffffbf7fb3ff7fb",
  "fbfdfbfffffffbf5g14/bg10/7fbf7f7bg34/dff75g23/dfddffff5fff5f5fffffdffffffdfffffdf75fff",
  "fffffdg34/dff7df7ff3fffff3ff3g11/1fffdf7dffff5dffffdffffffffbdf5df7ff5dffffdffbg26/5ff",
  "fff9ff7ffbbg10/93ffffbfbfff33f77f59bf5ffbbfffdfbfffffffff713fff737fff5g147/dg14/dff7ff",
  "ffffff5ffffffff7ff77g10/dffdfff7f7ff77f7ffd7g14/"]

/-- Packed bitset 40 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask40 : Nat := sunMask% [
  "g37/dg23/dfffffdg11/df7g42/bg27/bfbg39/bg53/bbfffdffffffbbfffffffffdg30/bffffdg35/dg24",
  "/bbg10/dg17/dg11/bbg43/7fffffffffbf7g33/bbffffffff777ffff37ffffffbg26/5g18/7f77g13/55f",
  "77f5dg10/dg17/7fff7g55/7fffffffbg15/7g23/7f7g36/7dfffffffbff3fffff77f5bffffbbfbff5fff5",
  "f5fffdf5g15/dfdfff5fffff5fdg44/3g21/7f77fffffffff3g10/bg11/b3g162/bg20/dg27/dg50/3fbg2",
  "1/7f7fffbg70/dg59/dfffffdg163/bg11/bg11/bg12/bg23/bg45/bffffb5g11/7g11/5g29/bbg47/b37g",
  "34/bfffbffffffff7g43/dfffdfbbffffffbg22/9bfdfdfbg13/dg14/9bg37/5fbfffffffbfffb3g18/bf5",
  "g14/bg10/7fff7g41/7g23/dffdffffffff5f7g12/dffffffff5ffffffffdg34/dfffdf7ff3fffff3g14/5",
  "fffdf7dffff7fffffdfffffffffdffdffff5dffffdffbg26/7g35/77ff7f5dg22/757fff77g152/dg26/5f",
  "fffffff7ff77g10/dffffffff7ffffffffdg15/"]

/-- Packed bitset 41 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask41 : Nat := sunMask% [
  "g124/bg29/bg94/bg11/bg85/dg21/bfdfffffdg15/bfffffffdg47/dfffffdfffffffffbg25/dffffffff",
  "fbg19/dg143/dfffffdg21/bfdg106/bg114/dfffffffffbg13/dg172/bg12/dg29/dfffffdg149/dg231/",
  "bg23/bg12/bg23/bg106/bg47/bg97/dfffffffffbg29/bg13/dg63/bg23/bg29/bg79/dg71/dffffbg24/",
  "dg40/bg58/bg11/bfdfffbfffffbg169/dg53/dg30/"]

/-- Packed bitset 42 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask42 : Nat := sunMask% [
  "g26/7g35/5g11/9fffff337g10/7g60/bg29/bfffffffffbfffffffbg29/7g15/bbg11/bg17/7ffffffbg1",
  "0/3ffff3bffffff7g58/bg10/dg12/bffffdg11/bbg53/bg28/dffffffbffffdfffff9fffff9fffffdg49/",
  "77g14/df77ffdg17/dffffffff7g41/5fffff7g21/bfffffff7g35/dg34/7g21/bfffffffbfffff7fffbg1",
  "9/bfffbf7fffffffffbf7g66/5fffffffff3g10/bffdg170/bfbfffbg17/bg20/dffbffdg10/7g39/3fbff",
  "fff7g17/7fffbg67/7dg17/7g17/7fffff7g23/dg154/7g10/bg11/bg11/bg12/bg10/bfffffbffffffbg4",
  "5/bf3fff1g23/5fffffffbg21/9b3g46/b77g46/77g56/bbg16/dfffff9bfffffbg28/9bg37/7fffffffff",
  "bf7ff3ff7fffbg11/bf5g14/bg14/7ffbg65/dffffffff5g14/dffffffff5ffffffffdg37/7fffffbfffff",
  "3g18/dffdg19/bfffffffffdfffffffbg35/7g22/bg10/dbf7fffbfffffbg10/57ffff7g179/dg11/7g11/",
  "dffdg11/7ffd7g14/"]

/-- Packed bitset 43 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask43 : Nat := sunMask% [
  "g37/dg23/dg29/dg32/bg29/bg39/bg34/dg18/bffffdg48/bffffdg35/dg25/bfdfffffdg20/dg11/bbg3",
  "7/dfffffdfffffffffbg27/ddffffffbbfffdfffffdffffd9ffdfd9fbg26/dg35/ddg16/dg85/bg87/bg12",
  "/bfffffffbffdg11/dg29/dbg41/bfbg17/bg16/bg10/bg175/bg14/bg20/bg12/dg74/bfffffbg70/9g30",
  "/bfffffbfffffbg186/bg11/bg11/bg12/bg23/bg45/bffffbdg11/bg11/dg29/bbg30/bg16/bbg35/bfff",
  "bg52/dfffdfbbfbffffbbg21/bffffffbffffffbffffffdg14/9g40/bfffffffbfffbbg10/bfffffffbg16",
  "/bg83/dg23/dffffffffdffffffffdg34/dfffdffffbg20/9fffdfffffffddg17/dffffddfffffffbg26/d",
  "g53/dg12/dg10/dg147/dg26/dg23/dg17/dg15/"]

/-- Packed bitset 44 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask44 : Nat := sunMask% [
  "ff51ff2fe22f4f44ff0ff02f0f41ff0ff02fffffff0f40ff8fc8af8ffcef2f492fff412f4f446f1f51ff8f",
  "f9ff0f442f8fc8ff8ff8afffd3ff1fc2a04fc6f4cfcf2f1fc3308ff2208ff2268fc23f0fdf208fcea8ffff",
  "ffffc2ac0fc628ffff318fdbf84fe328ffceaffffaecff51ffffffffcffdfdffc8af2f63630ff0f18fff27",
  "2f622b0f40298fccab2f40f1ffc021ffffff5f5575dfd9fb4f4061afc8a98ffaa9ff73ffaf6322ef6ef6ff",
  "ffffef6322ffffffaff232af623aafe222ffffffbf7333ffef22ff662abf73b3ffebfaaf6226afeaafaffa",
  "aag110/75ff4f4475ffffff4f447f4f45754ff474g12/4f4474cfcdfc6f4c74ff44764fff7c5f5575cfcdf",
  "c4f5cf4cfccfdeffefeg110/d9ff4f40f0cfcffe4f60ff5f51f14ff0f0cff0f24f40ffefc8f8cfccfcffff",
  "ffff40f54f44f05f51f1cfcffc4ff0f0ffc8f9cff8f8ffffff1f4222ffffff8f406f1fc1221ff533ffffff",
  "8fc8fa0f4c228fccaa2f4222ffffff0f44223f5f338fc9fa0f4022ffffff8ffcbafff1ff2ff2226ff6f6ff",
  "f0af0ff5210ff0248ff0364ff02f8ff8a88ffca82ff02ffff0200ff4f21ff9719ff9f90ff0208ff8a98ff8",
  "e8ff57ffff6222ffffff2f622f0f43200ff2208ff2220fc2680f423fffceaaffffffff62f24ff6641f5f31",
  "afcbfc4f4f648fcaa9fffaafff59ff1f53335f44fe5f402fff4122fffc66fff062ffffff1f40fadfcdee3f",
  "4022ff4f663f442a1f71f3ffffff1f5f37dfc8ab9ff9aaff5fff3f62366f4ff41f513fffffff0ff074aff0",
  "368f407c8f40349fccbeffffffff4034ffffffff5f358fcffdff44349fd9bdcffcfcff5fff3fff397f5ffd",
  "3f5f3fffdf39ffff7dbfff3f3f5f393f5f39bfdfb9bfff3bff5f7d3f5f393f5f3dbfdffd3f5fb9ffffffbf",
  "ffb9ffdfff7fff337fffffffdf3f1fdf315fff3f9fffb39fdfb91fdf319fdff93fdf3fffffff1fdff99fdf",
  "b9dfdff95fdf759fdfb99fffb9fff5ff4f44644f44f44f46ffcf45644ff464cff4f64f446c5f5464cffced",
  "6f4464ff44644f44645fd775ffffff6f4464cfcdedcffcfcfff3ff2fef2fefeefe2fe2af2fe3a22ff3a2af",
  "faab2ff22eafe222ffeeaa2fe222ffffff2fe722ffffffafebfa6fe222afebabaffaaaffd9ffffc8a8efcf",
  "feefceefafcfa8afffa8bff8aaafcaf8afd8a8bfddb9efccecfffaaaffffffbffbbbbff9f8ffddffafeaab",
  "fffffffff9fffff1b04ff5f40ff92f0ff1200ff12f8ff9aa2ff32a4ff1218ffde82ff320fff120fff722bf",
  "f3338ffdfa0fff208ff9a99ff9a8fffbff8ff9f8cffdfccffdefcffdec8ff9fafff9aa8ff9a88ff9a8cffd",
  "fcaffff8fff9a88ffda8dff9f9cff9f8fff9a8effbab8ff9a8ff73ff4f44f84f44ff4f44ffefebfaffffff",
  "cff0fafffff85ff9f9ffdcfa6f54fcff40f84fc4f8ffffffcffdfc5f40facfeeffcff8f8ff71ff8f55f3cf",
  "45ffffffff8fc1f3aff1fb8ff3fb8fc1fb8f43f38fcdffaf41fffff1ff9f47fb9f51f38fc9ffffffff8fc9",
  "fb8ff9ffff55ff4f44f4ffffffcfccefcfcdecfff4f4cfff66ffffff6f7666cfdcef7f4466ff4c645f4474",
  "5f5575cfcdfccf547ccfccfdcffcecffd9ff8fc9a9efeeff8fe8afafebabg12/8fc8a9cffcedffffffffec",
  "edffc8a98fcca99fdfb9affbfb8fc8a9ffffff8ff8a9"]

/-- Packed bitset 45 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask45 : Nat := sunMask% [
  "ff51ff2f622f4f44ff0ff02f0f41ff0ff02fffffff0f40ff8fc8af8ffcef2f412fff412f4f446f1f51ff8f",
  "f9ff0f442f8fc8ff8ff8afffd3ff1fc2204fc6f40fcf2f1fc3300ff2208ff2260fc23f0fdf208fcea8ffff",
  "ffffc2240fc620ffff318fdbf80fe320ffceaffffaecff51ffffffffcffdfdffc8af2f63630ff0f18fff27",
  "2f622b0f40218fccab2f40f1ff4021ffffff5f55759fd9fb0f4061afc8a98ffaa9ff73ffaf6322ef66f6ff",
  "ffffaf6322ffffffaff232af623aaf6222ffffffbf7333ff6f22bf6622bf7333ffebfaaf6226afeaafaffa",
  "aag110/75ff4f4475ffffff4f447f4f45754ff474g12/4f4474cfcdfc6f4474ff44764fff745f5575cfcdf",
  "c4f5474cfccfdeffefeg110/d9ff4f40f0cfcffe4f60ff5f51f14ff0f0cff0f24f40ffefc8f8cfccfcffff",
  "ffff40f54f44f05f51f1cfcffc4ff0f0ffc8f9cff8f8ffffff1f4222ffffff0f406f1f41221ff133ffffff",
  "8fc8fa0f44228fccaa2f4222ffffff0f44223f5f338fc9fa0f4022ffffff8ffcbafff1ff2ff2226ff6f6ff",
  "f02f0ff1210ff0248ff0360ff02f8ff8a88ffca82ff02ffff0200ff4f21ff1719ff9f90ff0208ff8a98ff8",
  "e8ff53ffff6222ffffff2f622f0f43200ff2208ff2220f42680f423fffceaaffffffff62f24ff6641f5f31",
  "afcbfc4f4f648fcaa9fffaafff51ff1f53335f44f61f402fff4122fff466fff062ffffff1f40f2dfcdee3f",
  "4022ff4f663f44221f71f3ffffff1f5f379fc8ab9ff9aaff5fff3f62366f4ff41f513fffffff0ff074aff0",
  "360f407c0f40349fccbeffffffff4034ffffffff5f358fcffdff44349fd9bdcffcfcff5fff3fff397f5ffd",
  "3f5f3fff5f397fff7dbfff3f3f5f393f5f39bfdfb93fff3bff5f7d3f5f393f5f3dbfdffd3f5f39ffffffbf",
  "ffb9ffdfff3fff337fffffffdf3f1fdf311fff3f9fff339fdfb91fdf319fdff93fdf3fffffff1fdf719fdf",
  "b99fdff95fdf759fdfb99fffb9fff5ff4f44644f44f44f46ff4f45644ff464cff4f64f446c5f5464cffced",
  "6f4464ff44644f44645f5775ffffff6f4464cfcdedcffcfcfff3ff2fef2fefeefe2fe22f2fe3222ff322af",
  "faab2ff22e2fe222ffeeaa2fe222ffffff2fe722ffffffafebfa2fe222afebabaffaaaffd9ffffc8a8efcf",
  "feefceefafcfa8afffa8bff8aaafcaf8afd8a8bfddb9efccecfffaaaffffffbffbbbbff9f8ffddffafeaab",
  "fffffffff1fffff1304ff5f40ff12f0ff1200ff12f8ff9aa2ff32a0ff1218ffde82ff320fff120fff7223f",
  "f3338ffdfa0fff208ff9a99ff9a8fffbff8ff9f8cffdfccffdefcffdec8ff9fafff9aa8ff9a88ff9a8cffd",
  "fcaffff8fff9a88ffda89ff9f98ff9f8fff9a8affbab8ff9a8ff73ff4f40f84f44ff4f44ff6f63faffffff",
  "cff0fafffff85ff1f9ffdcfa6f54fcff40f84f44f8ffffffcffdfc5f40facfeeffcff8f8ff71ff8f51f3cf",
  "45ffffffff8f41f3aff1f38ff3f38f41fb8f43f38fcdffaf41fffff1ff9f47f39f51f38fc9ffffffff8fc9",
  "fb8ff9ffff55ff4f44f4ffffffcfccefcfcdecfff4f4cfff66ffffff6f7666cfdcef7f4466ff44645f4474",
  "5f5575cfcdfc4f5474cfccfdcffcecffd9ff8fc9a9efeeff8fe8afafebabg12/8fc8a9cffcedffffffffec",
  "edffc8a98fcca99fdfb9affbfb8fc8a9ffffff8ff8a9"]

/-- Packed bitset 46 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask46 : Nat := sunMask% [
  "g14/7eff6ff23fffffffeg14/bffaffag16/7f3f6f7fff7f73ffffffff3f77bfffffffbffebg10/ae7ffe7",
  "f7g22/effffbffffff33g16/afffeffbg15/bfbfffffffffaeg31/cfffffefffeg13/cfeg11/e6f7ffffff",
  "dffffdffffffdffffdffffffdffeedffffffbffbf3ff6ef7g18/affffbfffbfbaffa23g20/6ffbff7ffbff",
  "fffbbf7ff7g126/cf6d75ffffff5f7f7fffffffcffffcg12/ef6cf4dffdfdffffffff767g13/dffffddffd",
  "g11/efeg114/7f7bf3ffffffdff9ffffffffdffffddffdfbfffdfffff9f9dffdfdffffffff73ffff7ff3ff",
  "ffffdffffdfff1f9fffffffffbg10/7b7fffffffefe66g22/bfbafeffaafefaag22/bbffffff3f73bbffff",
  "ffbfffbg22/dg14/dffdg11/dfddffffdfffffffffdfd7ffff75ffdffdffdfd7ff7f7ffffffdffdg10/6a6",
  "2ffffff3f6a2fffffffdfffec9ffaaafffff9bf6a3g19/7ffffcffffffbffbfd5ffff5fffffffffbbg227/",
  "7dff7ffdffff7g24/dg20/7f7dff7ffffffffdfffffdff7g14/dffffff7ffff3g18/dfffff9fffbbffffff",
  "bfffbf9ffff9g12/3ffffdffffffdffff95ffff5g10/bdffffff5fef65fff5f56fe7ffffffffcfffedffff",
  "fffffdfddffd65cffdedfffffffff76f6feff5dffffdffffff7ff5f5fffffffffdfdg117/8e8ffffffffee",
  "eg12/dfffffffffbf9aff8a8bffdb9fffffffffbbg13/bff9fdfffdg162/effffbbbffffeg16/bg11/bfff",
  "ffbfffffbbfffffffbffbafffffffef6effff64g20/effafbfffff9fff9f9fffcfaffffffffe0fc6ffffbg",
  "15/bg11/8feffffffdf7ff3g24/dffbfbfffbfbff7ff3dffdg11/3ffbfffffdf75fffffdg14/9ff9ffffff",
  "ff5ffdffffffffefeeeg12/dg12/ef7e67g14/7c657ffff55f7ffdfffffddffdfdffffffdffcedffffffdf",
  "f9f9ffeeffafebbg22/9f9cffcedg18/affffbdfffb9ffffffdffdfdffffff9ffbbd"]

/-- Packed bitset 47 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask47 : Nat := sunMask% [
  "g30/eg47/7g15/bg157/efffeg61/dg11/bg29/ag11/afff3g397/dg11/dfffffdg47/dg33/7fffffffeff",
  "feg25/afffffbfffbg23/bg11/bfffffffbfffbg79/7g47/bfffag13/9g11/bfff3g31/bg21/bg331/7g29",
  "/bg77/5fff6g19/cfffeg13/dfff7fcg23/dg159/eg25/eg213/bg47/bfffffffbfffbg115/dg29/dg17/d",
  "g23/dg23/dg11/5g11/efffeg55/5g23/dg113/"]

/-- Packed bitset 48 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask48 : Nat := sunMask% [
  "g14/7ffffffag23/bg24/3fffffff7f73ffffffff3f77bg10/eg11/ef7g28/eg11/33g16/bffffffbg15/b",
  "fbfffffffffaeg70/7g36/eg10/bf3ff7ef7g18/bffffbg10/e3g23/bff7ffbg185/7g14/77g19/dg15/ef",
  "eg117/bffffffffdff9ffffffffdffffffffdfbg11/bg15/bfffffff3g15/1fbg20/7g12/6g23/bfbg10/e",
  "g23/bbfffffffffbbbg33/dg14/dffdg19/dfffffffffdfffffff77ffffffffdfd7g25/7af3g18/dffffd9",
  "ffafbfffff9g29/dffffffbffbfdg348/7ffff3g18/dfffff9fffbg18/bg12/bg16/b5g28/7fff5f5fff7g",
  "12/eg12/dffff67fffdedfffffffff77g12/dg23/dg117/8g35/bg23/bg186/effffbfbg21/bg17/bfffff",
  "bbg10/beg15/74g23/afbfffffbfffffffffcfafffffffff9fffffffbg15/bg11/afeffffffdf7g27/dffb",
  "fbg11/3fffdg11/3ffbfffffff77fffffdg14/9ff9ffffffff7ffdg58/7f7ffffff57f7ffdfffffdfffdfd",
  "fffffffffcedg11/bg35/9ffffeg24/bfffffdg11/dg11/d"]

/-- Packed bitset 49 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask49 : Nat := sunMask% [
  "g78/7g11/3fffbfffffffbg58/bg23/bg17/bg118/eg12/3g24/bffffbg11/3g23/bfffffbfffffbg360/d",
  "g11/dg10/bg11/bg23/bg11/dfffffbg22/7g36/bfffffbffffeg23/bbffffff3fffbbffffffbg41/dg22/",
  "dg18/7g10/d7g47/dffffd9ffffbfffff9g29/dffffffbffffdg251/dg65/dfffffdg17/dffffff7ffff3g",
  "18/dfffff9fffbg18/bg29/b7ffff7g18/dfff67fffff5g12/dfffedg16/77ffffedg17/dfffffdg23/dg1",
  "19/ag35/9ffffbeffffb9g196/eg53/bg54/bfffffbfffffbfffffag17/bg29/effffffdffff3g24/dffff",
  "bfffffbg54/dg11/5g71/7ffffdfffffdg12/dfffedg108/"]

/-- Packed bitset 50 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask50 : Nat := sunMask% [
  "g21/bffffffffeg14/bfffffeg26/7f73ffffffff3f77bg10/eg11/ag35/bg28/eg18/bg11/eg42/eg15/e",
  "g12/7g74/ag14/eeg37/bf7g345/7f7bffffffffdff9ffffffffdffffffffdg11/9g17/3g23/1g11/bg10/",
  "7fffffffffeg37/efbg23/bfffffff7f73bg129/6ag24/ef9ffaag10/a3g31/bffbff5g14/bg332/7g23/d",
  "fffff9fffbg11/bg37/5g23/5fefffffffffeg11/cfffeg10/dfffffd6ffffdg11/7g197/cg35/dfffffdg",
  "167/bffffffeg16/bg11/bfffffbfffffbbfffffffbffbg41/bg11/9fffffdg11/3g23/bg11/9ffffffffd",
  "f7g27/dffbfffffbg11/dg11/3g10/75fffffdg14/dff9ffffffff5ffdffffffffeg59/7f7fffffffffdff",
  "dffffffffdffcffffffffdff9ffffffffaffbg23/9fffffceg37/dg11/9fffff"]

/-- Packed bitset 51 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask51 : Nat := sunMask% [
  "g21/bff3f7fff7ff33fffffff3ffbg14/bffbffffffbfffffff7f73ffbfffff7f77g43/3fffbg12/3fffff",
  "7g16/bbffffffbffffbbfffbfffffbffffffbg40/3g28/77fffffbg10/7ffffffbg11/bg22/7ff7g10/bbg",
  "11/bfffbbffff7f7ffffffbf73f3ffffbffffffbfffffffffbfffff3ffffffbg141/7f7g21/ddfdfffffff",
  "f5f77ffddfffffffd7g149/dfffffdff5ffffffffdg13/dfffffdg17/ddffffddg10/dfff7ff5g32/dff3f",
  "fffff7fdff57fffffffdff9ffffddg10/737fffffffffddffff7fffffddffffd9g26/7ff7fffff9ff3fff3",
  "f3fffff9fffff5ff93ffffdffffffbf3ff37ffff9ffbffdff7ffbffbffdff3ffbbffff9bg33/7ffffff7f5",
  "fffffbffdfffffdfffffdffbg17/dff7ffbffdffdff7ff7fffff9g21/dg13/bfffdg16/ddfffffdffffddf",
  "bffdfffffddfbfffffbffffffffdffffffdg25/5dff9ffffffffdff175ffffffdff9fffffdfdffffbg11/b",
  "g18/dfffffffff9bdg18/7ffffd3g10/bfffffdffffff3g13/dff9bffffbffdfffbfdg11/dffd7f7ffdg24",
  "/7g11/3ffff3dfffbfffffff9fdfffffdfffffdffbffdf7fffffffbfdffdffffbffffffbffdff5g26/75f5",
  "g15/777ffffffffddfffff575fffdfdff5f77fffdg22/d5f5fffdfdg24/3fffff3fffff3ff3f7ffffff3ff",
  "bfffff777ffffff3ff373ffffffbg17/7ffff7g46/bfbfffbfbffbg10/dfbg10/bbg10/bbfffffffffddg2",
  "6/5ff5f53ffdffffff333ff73f9fffbb3fffbffff777fffdf93fff73ffffbffffffbfff7bfbffdfb7fffb5",
  "ffffb9g24/dffdffffffff9ff9ffffffbbfffbg11/dfdbffffbfff9ffbffdfffffffbfffffffff9fdfffbb",
  "bg18/7f7g41/dfff7fffffffdfffffdg15/7f7g29/77g13/bfff1ffdffffbg14/ddffbff5fffffbffbfdff",
  "bff77fbbfd9g60/7g21/ddg10/dffd7f77ffffddfdff75g32/bfffffbffffbg12/bfddfffffdg11/dfffff",
  "fffbffffbffffffbffffbfffdbdg12/"]

/-- Packed bitset 52 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask52 : Nat := sunMask% [
  "g21/bg48/bfffffff7f73ffbfffff7f77g43/bg16/7fffff7g17/bffffffbg15/bg47/bg28/77g23/bg37/",
  "7g10/bbg11/bg11/7ffffffff77f7ffffbffffffbfffffffffbg178/dffdg10/77g11/d7g149/dfffffdff",
  "dffffffffdg13/dfffffdg18/dffffdg11/dfff7ff7g35/7g41/77g15/7g12/bg29/7fffff9ffbfffbffff",
  "fff9g21/bg10/dffbfffff7ffbffbffdff3ffbbg48/dfffffbffdfffffdfffffdg20/dffffffffdffdg33/",
  "dg13/bfffdg16/dg12/dg19/bg41/5g12/dffbfdg17/dffffbg11/bg18/dg185/bffff7fffffffbffffdff",
  "ffbffffffbfffffdg29/5g26/dfffffff75fffdffffdf77g26/d5fdg176/dg12/bg50/dffff5bg11/bfffb",
  "f9fffbbg10/77fffff97fff77ffffbg11/bffffffbffffbdg42/bffbg35/bffbg10/bfffffffffbg70/dg3",
  "3/7g32/7g17/9ffdffffbg14/ddfffff5fffffbffbfdfffff77ffffddg82/ddg13/d7f77ffffddfdfffdg5",
  "8/dg32/bg17/dg12/"]

/-- Packed bitset 53 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask53 : Nat := sunMask% [
  "g21/bffbg56/bffbg56/bg35/bg12/bffffbg53/bg35/bg17/bg61/bg21/bffffffbffffffbfffffffffbg",
  "178/dffdg23/dg150/dfffffdg11/dg13/dfffffdg23/dg51/dffbffffffffdg32/bg10/dg17/dbg163/bf",
  "fdfffffdfffffdffbg29/dg47/bg20/dg11/dg11/dffffffffbffffffffdg50/dg17/dg192/dfffbg24/bg",
  "17/dffffbffffffbg35/dg26/dg17/dg63/bfffffbfffffbffbg38/bg71/bg19/dg12/bg11/bg38/dg17/b",
  "g28/9bg16/bffffffbffffbg77/dg104/dg80/bg30/bg16/bfffffbbg100/dg11/dg36/bfffffbg52/bfff",
  "fffbffffbffffbg13/"]

/-- Packed bitset 54 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask54 : Nat := sunMask% [
  "g21/bg48/bg10/bffbg93/bffffffbfffffbfffffffffbffffffbg40/bg53/bg286/dffdg14/dffffffffd",
  "g150/dfffffdg11/dg13/dfffffdg23/dg51/dg11/dg19/dg23/dg17/dbg35/bffbfffbfffffff9g21/bg1",
  "0/bffbffffffffbffbg15/bg51/dfffffdfffffdg20/dg11/dg11/9g35/bg20/dg17/dffffffffbfffffbf",
  "fffffffdg45/dffffdg17/dg186/bffffbffffbfffffffffdg11/dffbffdfffffffffbfdffdffffbffffff",
  "bffdg32/dg35/dg218/dg12/bg50/dg46/dg66/dg22/bg17/dfffffffffbffbg10/bfffffffffbffffffbg",
  "63/dg11/dg68/bffffffdg19/dg15/bfdffbfffffbg101/dg11/dg62/dg32/bg30/"]

/-- Packed bitset 55 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask55 : Nat := sunMask% [
  "g21/bff3f7g15/3ffbg14/bffbffffffbfffffff7f73ffbfffff7f77g43/7fffbg12/3fffff7g16/bbg11/",
  "bffffbg53/bg28/77fffffbg17/bg37/7g23/bfffbbffff7f7ffffffbf7fffffffbffffffbfffffffffbff",
  "fff3g172/ddfdg10/7ffffdfffffffd7g149/dfffffdffdffffffffdg13/dfffffdg18/dffffdg11/dfff7",
  "ff7g35/7ffffff7g16/bg17/37g192/bffdfffffdfffffdffbg17/dfffffbfffffdg33/dg13/bfffdg16/d",
  "ffffffdfffffdg10/dffffffffbg41/dg12/dffdg212/dg28/bg17/dffffbffffffbg35/5g26/dg14/dffd",
  "f7ffffdg22/ddg32/3fffff3fffffbffbffffffff3ffbfffff777ffffff3ff37fffffffbg17/7g59/bffbg",
  "10/dg12/bg22/ddg26/5ffff53fffffffff33bfffbfffffff3fffbfffff77fffff93fff7fffffbffffffbf",
  "fffbfbffffbffffbg31/dg38/dfdfffffffffdg23/dg70/dfff7g29/7f7g56/bg14/dfffbg11/bfffffff7",
  "fffffdg95/dffd7f77fffffdfdff75g32/bfffffbffffbg12/bffffffffdg11/dg13/bffffffbffffbfffd",
  "g14/"]

/-- Packed bitset 56 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask56 : Nat := sunMask% [
  "g34/eg35/3fffffff7f7fffbfffff7f7feg11/eg11/eg29/eg11/77g16/bffffffbg16/afffffefffffeg9",
  "5/eg11/eg11/eag16/bfffffffbffffag10/e6ffffffff7ff7ffffbffffffbff7ff3fffffeg10/eg121/df",
  "dg41/df76g10/74ff7f7ffffffd7f7ff7dffffcfffffeffdffffffffeg126/dg11/dg10/effdfffffdg23/",
  "dffeg11/e5ffffeffdg20/bffffffbfffffbfffafbfffbg23/ef7fff6g13/7f7fbbffffffbfffafffffffb",
  "ffffbffffffbfffeg13/bfffafbfffbf9g15/efffffad7fff6fffffffbffff77fffff9ffffd1fffafffffe",
  "fbg16/bg23/dfffffbffdfffffdfffffdg20/dg11/dg11/9g14/dffbg17/efffffeg14/dffeffdffefffff",
  "6ffdffffffffafffff3ffffffffdff7ffdffbfffffeg18/7g11/dffffdffffffffdf7fffff77ffdg11/dg1",
  "4/7dffffdff5fffffdffddffffdg14/7ffd7g37/dffdffffffff5ffffffffdg11/d7f5ffdg11/dg11/bg12",
  "/bfffffffffbf9fffbfffdg11/dffbffdf7fffffffbfdfffffffbfdffffb5fdff7ffdffbg12/dfffefffff",
  "f5g10/efdfffedg16/67ffffefffff75ffff7ffffff5g17/5g11/dg116/dfeag18/bfffbdg16/eeffdfb9g",
  "10/bg151/bffffbg23/effffeag41/bg10/afffffebg12/dfdfffff7g41/dfffff7fffffdg15/dfffff7g2",
  "3/9fdffbff7g21/dffffbffffffffdff7ffdg15/bfdfffff7ff3dg17/9g13/dg19/eg11/eg21/dfefff7f7",
  "ffffff57f7ff7fffffdffdffdg10/edffffffffdffbg16/ag15/dfffffffeg12/dffdffffffffbg17/dg10",
  "/e9"]

/-- Packed bitset 57 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask57 : Nat := sunMask% [
  "g34/eg35/7fffffff7f7fffffffff7f7g13/eg41/eg12/7g23/bg22/efffffeg95/eg11/eg12/bg16/bfff",
  "ffffbffffbg10/e7g23/bff7ff3g16/eg121/dg45/77g14/7f7ffffffdff7ff7dffffdg17/eg126/dg11/d",
  "g46/eg58/eg29/eg19/7f7fbbg10/afffffffbg41/dg22/dg17/77fffffdffffd7g28/bg23/dg41/dg11/d",
  "g29/bg23/eg17/efffffeg17/afffff3g23/eg122/7ffdg41/dffffffff7ffffffffdg14/7g14/dg11/bg1",
  "2/bg11/9fffbg18/bg24/dffffb7g23/dg10/dg12/dfffedg16/efffffeg18/dg29/dg119/bg23/dg16/ef",
  "ffffb9g167/bg23/effffeag52/afffffeg13/dfffffff7g99/dffffbg24/dffffbg60/dg73/7f7fffffff",
  "7f7ff7fffffdg17/dg108/"]

/-- Packed bitset 58 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask58 : Nat := sunMask% [
  "g70/bg13/bg93/bffffffbg404/dg26/dffffffdffffdg144/dg11/dg13/dfffffdg23/dg147/bg17/bfff",
  "bfbfffff9g21/bg13/bg11/9fffffbfffbg24/bg32/dfffffdfffffdg20/dg11/dg11/9g14/dg41/dg17/d",
  "ffffffffbfffffbffffffffdg45/dffffdg89/dg38/dffdffffffffdg50/bg12/bg19/dg11/dffbffdffff",
  "fffffbfdfffffffbfdffffbffdffffffffbg23/dg206/dg47/dfbg163/bffffbg29/bg41/bg10/bg19/dfd",
  "g47/dg27/dg29/9fdg27/dg19/dg15/bfdffffffffbdg139/dffbg32/dg32/bg30/"]

/-- Packed bitset 59 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask59 : Nat := sunMask% [
  "g34/eg35/3fffffff7f7fffbfffff7f7g55/eg11/7g17/bffffffbg22/eg101/eg279/dg17/7f7ffffffdf",
  "f7ff7dffffdg144/dg11/dg13/dfffffdg39/7g41/bfffeg49/7f7g13/eg37/bfffbfffffff9g21/bg13/b",
  "ffff77fffff9fffff5fffbg24/bg32/dfffffdg26/dg11/dg11/9g14/dffbg38/dffffffffeffffffffdff",
  "ffffffafffffbffffffffdfffffdg39/dffffdffffffffdf7fffffffffdg11/dg23/5fffffdffdg20/7ffd",
  "g38/dffdffffffff5g50/bg12/bg11/9fffbfffdg11/dffbg12/bfdfffffffffdffffb5g10/bg23/dg17/d",
  "g16/eg24/dg146/dg47/dfbg163/bffffbg23/effffeag52/afffffebg12/dfdfffff7g41/dg27/dfffff7",
  "g23/dfdg27/dg19/dg17/dg103/7ffffff77ffff7g132/"]

/-- Packed bitset 60 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask60 : Nat := sunMask% [
  "g70/3fffffff7f7fffbfffff7f7feg23/eg41/7g17/bffffffbg124/eg24/bg16/bg12/bg10/e7g16/bfff",
  "fffbff7ffbg182/dg17/7ffffffffd7f7ffffffffdfffffeg138/dg11/dg13/dfffffdg26/eg12/5ffffeg",
  "40/eg51/7g13/eg49/dg41/7g11/5g28/bg23/dffffffffdfffffdfffffdg20/dg11/dg26/dg41/dffffff",
  "ffeffffffffdffffffffefffffbg11/7g137/d7g49/5g20/d7f5g26/bg12/bfffffffffbg21/dffbg12/bf",
  "dfffffffbffffffb5fdff7g22/effffffdg34/efffffeg36/dg150/bfffbg21/dfbg11/bg151/bffffbg28",
  "/ebg52/ag27/7g41/dg11/dg21/7g23/dg29/dffffbffffffffdff7ffdg15/bfdfffff7g55/eg39/7f7fff",
  "fff57f7ffffffffdfffffdg20/dffbg16/ag15/dfffffffeg24/bg17/dg12/"]

/-- Packed bitset 61 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask61 : Nat := sunMask% [
  "ff77ffaffeff6ff6ffaffbef2f6fffafffbg10/bffffeeefefffffafebefffff3fefefff7f73ffbffbff3f",
  "773g22/ef7g12/bfeff7afffbfefff2fbffbbfffff27efeeag10/bbfafff2fffffffbffbfffff3g17/9g11",
  "/dffffffeg17/7ffffbg10/cdefff50fffff17g10/5ffffd9ffff5f7g15/73ffeffff7effef7g18/afffbf",
  "bffbbffff6e7ffffffbf73f7g10/bfffffffffebffff73g124/75ffdf5df7g18/cffffcg14/4475cfcffc6",
  "ffc76fff5f6g12/efeffeg129/dff4ffdfecffffecffdff5ffff7cffffcffffffdfdfffffcdfdcfcdfcfff",
  "ffffff5f5cfcff6ffffffefcffcfff5fdg18/7f7fffffffffeff7ef7fff26ffffbg10/bffff6f67ffeeee6",
  "ff26effffffffef66ffffbg135/7fffff6ff6g12/1f4f2f9fffbc8fff2ebfdbfdff4a3fffceag13/cfff64",
  "3f5ffdafcbfc5fdf7dg14/7fffff5ffffff5g10/4f26g10/6effffffff4cffffcdeefffc66ffff76ffcf2e",
  "ff75g12/3g235/7ffff77g17/dg33/7fffffff9ffffdffffbdffffff5fff7dg15/5ffff4df7fffff5fffff",
  "fff4f67g14/dffdff7565fffdedff4f77fff777ffffffffdffdffffffff557dg15/3ff6fefffeffefe3fff",
  "ff2ffff6afffbeafffafbffbbfffe227ffefae2fe666ffffffafef26ffffffafebfe7fff7g21/cefffffff",
  "fefffffafcfffbg11/bfdbffffd8ffffddffffddfffffbg14/bff9fffffdg25/e5ffff41fffef9fff24aff",
  "fbf8fffaebfffbfffff27cfffec3fff66ffff34ffffffbfffbfaffffedfffbdg15/bff8ffdfecffdffcffd",
  "efcffffc8ffffeffffee9ffbfdfff9bdcffdfdaffffefff9be8fffecfff9ffeff9fcfff9bdg14/7fffefef",
  "ff6fffff7fffffefeffeffffffeffffeg11/dffdffeffdffefffffceffffcffffffeffffc7f5g17/7fffdf",
  "7dfffff7g10/dff7bfffff9fffff9ff9ffff5ff7ffddffbfddfffff1ff9fdfffff55ffffd9g23/5ff5ffdf",
  "fffffffcffdefdffffdfffffcg14/7e67fffcefffcceefffdf4dfff747f55fdffedfcdf55fdg18/8fcdfff",
  "fffff8ff9efafefag13/9fd9bdfffdfdffffffffecffffffff9fdfadffdffdefffff9fd9bdg12/"]

/-- Packed bitset 62 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask62 : Nat := sunMask% [
  "ff77ffffffff7fffffbg11/bfffbg10/bg32/7f73ffffffff3f77bg22/eg35/bg47/3g17/9g41/bg10/ddg",
  "11/3g11/dfffffbffffdg17/73ffffffffeffeg20/affffffffbfffffeeg39/73g124/75ffdf5dg20/cg20",
  "/cffcfcg12/7g152/6g11/dg11/cg23/cg61/7fffffffffeg26/bg30/7g147/7g27/dffffffffbfffffa3g",
  "31/bfdbff5g347/7fffff7g17/dg51/bfffffff5g20/5ffffdg35/dffffffd6ffffdeg10/7g10/dg179/df",
  "fffffcffffddg29/dfffffdg198/eg87/dg35/dg17/7fffdf7dg20/bfffff9g19/ddg11/3g10/55ffffddg",
  "26/5ffdffffffffcfffeg28/e6ffffceg10/dffffff7f7f5fffffffffdfdg21/9fddffffffffafffeg21/d",
  "9fffffdg24/efffdfffffffffdffdg14/"]

/-- Packed bitset 63 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask63 : Nat := sunMask% [
  "g21/bff7f7fffffffbg10/bg14/bffbffffffbfffffff7f73ffbfffff7ff7g43/7g10/7fffffbfffff7g16",
  "/bbg16/bg65/bg16/77fffffbg17/bg37/7g18/bfffbffffbbffff7f7ffffffbf77f7g21/bfffff3g172/d",
  "d75ffffff7fff77fffdg158/dfffffdfffff5ffff7g14/dfffffdffdg17/dffdg11/dffdg39/7ff7g20/bg",
  "14/7ff37g228/dg11/dg33/dg10/dg23/dffffffdfffffdg10/dffffffdg306/7fffffffbfffffffffbfff",
  "ffff7g34/5ffffffff5f77g14/dffffff575fffdfdff5ff7g14/dg11/5dg32/3fffff3ffff7bg11/bffbff",
  "fff777ffffff3ff777ffffffbg17/7g67/ddffffdg12/bg23/dg26/5ffff53fffffffff37bfffbf9fffbfb",
  "fffbfffff77dffffd3fff77ffffbdffffffbfffbfbfffffffffbg31/dfffffdffffdg24/dffdfdffffffff",
  "fdg23/dg67/dffdg14/dfffffdg11/dff7g30/7g10/dfffffffffdg13/dff7ffddffbffdfffffbffbfffff",
  "ff55ffffd9g82/ddg13/d7f55fffffffdff7g33/bg23/bfdffffffdg11/dg16/dg12/dg14/"]

/-- Packed bitset 64 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask64 : Nat := sunMask% [
  "g18/effbffafffffefffbg10/bg24/3fefefff7f73ffbfffff7f77g40/eg19/bfffff6g17/bg22/bg29/dg",
  "29/bg10/edffff75fffff3g17/bg32/effef7g18/bffffffffbbfffffe7ffffffff77f7g27/3g172/ed75g",
  "10/77fff7g163/edffdffffffffcg38/7fffffff6g15/5g32/eff7ffffffeeg15/bffffefefffefeefff77",
  "g177/effffffffcfffffeffffffffeg26/cffffffffdffdfffffdg27/5g13/eg11/efffffffffdffffcdfe",
  "fffdf7ffffffffeffefff7g272/dg33/7fffffffbffffdffffbfffffff7ffffdg29/5g26/dffffffd65fff",
  "dedffdf77fff77g169/efffffbg14/bg10/dg12/bg23/dg152/bfffffffffeffffbg23/bffbg14/bfffffb",
  "g38/efeffeffffffeffffeg11/dffdg15/eg16/d7g53/dg16/7ffddfffffdfffff3ffbfdfffff77ffffddg",
  "83/dg13/57f77fffffffdfffdg32/afffffbfffag15/dg27/bg22/dg12/"]

/-- Packed bitset 65 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask65 : Nat := sunMask% [
  "g12/7fffffbg11/bfffbg10/bg17/bffffffbfffffff7f73ffffffff3ff7bg43/afffffefffffbffbg10/e",
  "eg11/bffbg11/bffbg35/dg29/bg10/ddffff77fffffb7g15/d9ffff5f7g28/eg20/afffffbffbbffffeeg",
  "10/bg12/bg16/bg173/cfdcfcffcfffd77fffdf6g156/effffecg11/effffeg17/dcffffcg11/5dffff6g1",
  "1/dg36/eg38/efefff37g11/7eg172/befffffebg35/bffffdbffffd7fff7g401/7fffffffdfffffffffbd",
  "ffffff7fff7g30/7g26/dffffffdfffffdefff5ff7ffff77ffffffffdg45/bg11/afffbeafffffbffbbfff",
  "ffefffefeeffff77ffffffafef67g16/7g31/eg25/dffffffcffffddfffffdg29/dg26/5fffff3g11/afff",
  "bf8fffffffffbfffffefcg23/bfffbfbfffffffffbg25/cffdffdg11/eg11/dffffffffdffcffdg11/dffc",
  "ffffffffdg11/dg67/dffdfffffdffffffffcfffffeg45/7g14/bfffffdfffff9g13/ddffffddfffffbff9",
  "fffffff55fffff9g38/efffeg28/eeffffceffffdfffffdf5ffff757f5ffdfffffdffdg33/9g23/9fd9fdf",
  "ffdg11/dffffffffdfdffdffdffdffffffffd9g14/"]

/-- Packed bitset 66 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask66 : Nat := sunMask% [
  "f8335fff17fff81a5ff85fdffa32fff8525ffffffff8bafffc1fdff81adffc12fff972dfff1ffff9135fff",
  "fffff89afff89ffff89adff89f8fffdffffabfaeff9fccfabfaff89f8cfabffefabfaff89fcff89f8cfcff",
  "8ff8bf8cff9f8cfb9f9fff9f8cfa9f8ff89f8cfedfdcf89a9cff9bfffcdedcfffffffeeefffaafbef88efc",
  "g13/88a9cffaebef8aa9cff8a9cf9fb9df88a9cfcdfdff88f9cffffffff8a8cff9bfffcfa8cfd8fccfefae",
  "ffc8b8cfeeafefdbb9dfcff8cfcca8ffeaaaeffffffffcfccfddfddffbbfffd9f8ffffffffccedcf2222ff",
  "f33fffabaaefaff66fffffff66766faaafefaabfeff2f2ffffffff72266f32227ffa226f33337fa23a7fab",
  "aaffaafaefaaabff4fef4ff5ffff45e4cfccfdcfeeeeffc4e44f44efcffeeccf45f4cf44fe4f44e44f47e4",
  "4g13/64e44fcdecffccfccfcdedcf2228fff57fffedecffa0fcff222fff39f9ff222ffffabcg11/8ff623a",
  "ff22a8fff028ffffffff302cffabfaffa8f8ffaeeffff1f0dff9ffff01f04f89fccf23f2ff21f14f09ff4f",
  "8bf8ef01ff4f45fc4f45f04ff7f44ff1f04fd5f55f0ff04f8bfcff99f8cf89f9cf22226ff3ffffa3226fa2",
  "f6ff2222ff32326f262fffaafbef22f26f222a6f62226f22226ff2226f37b37f62226fffffffaafaffabab",
  "ef5ff95fff3fffffb95fdfff5f7f3bff5f395f5f3f5fdfb9dffffb7f5f395fdffd5f5f395fff3b7f5f3b5f",
  "5f39dfdfbbffdff9dfffffff7ff55fffbfff1fb15f9ff5df7fffff1fb15fffbf5f9fb9ff3fff5f9fb9df5f",
  "bf5f1fb9ffffffff9fb9df3fb37fbfb9ff9ff9df9fb9df54665fff3fffffffffc0f65f6f22ff80225f113f",
  "5f9aaedf00f27f802a7g14/0225fff335ff2225f8fabffaafaff99bbdf15355ff93ffff1244ff0f46f322e",
  "ff102cff302f4fbbaeeffaf66fffffff50244f522c4fff266f1175ff1f375fffffff99fccfb8adcf44f44f",
  "f1ffff03f14f80f65f66f6ff88f8cff0ffcf8af8cf00f24f20ff4f40ff4f02f4fff0f04f19f17f00f04f99",
  "f9ff88f8ef88f9cff4644ff73fff05204f84f44fffffff042f5f446f4ffeaccf04f04f04a86fffffff26f2",
  "6ff464ff1f315f2f226fcdaafffcffcf8ca9cf14244fffffff11a44g13/0a244f802f6f8aaccf13f55f88a",
  "cff44244f02244fffffff5f355f00244f89acff8afcdfffffff22237ff37fff23237g13/22227f222f7fab",
  "aaff22f27fffffff6a227f2ffa7ff2267f33337f2a32ffabaaffeefeffaaabffc5644ff57fffe5644fc4f4",
  "5fee66ffc4e44g19/c46c5fd5755ff66c4fffe44fd575dfc4664ffdecffccfccfccefcf2020fff9bfff313",
  "1ffa0f4ffafaeffe8a8ff206fffaaaaff20f0ff202fffffffff2220fff023ff3131ff20f0ffafaaffa8f8f",
  "ff8a9ff14a0cff5bfff15a05f84f64f26a2ff0fb04fafaf4f8ea8cf84f04f84af5fffffff06a84ff4aacff",
  "ff15f25e84f8db8fffcfaeffeafcg109/44ef4ff13fff012fffffffff222fff88afcf00ff4f8affef00ff4",
  "f002fff492f4f222f6ff12f4f113fff022f4f89ffff88ffcf88ag118/13fff45656f8ff74fabfbff00294f",
  "f8afcf8aadcf00f1ff446d4f4021fffffffff0a14f33337f20216fb9bdff8cf9cfc8a9c"]

/-- Packed bitset 67 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask67 : Nat := sunMask% [
  "f8335fff17fff8125ff81f5ffa32fff8125ffffffff8bafff81f5ff812dffc12fff9325fff1ffff9135fff",
  "fffff89afff89ffff89adff89f8fffdffffabfaeff9fccfabfaff89f8cfabffefabfaff89fcff89f8cfcff",
  "8ff8bf8cff9f8cfb9f9fff9f8cfa9f8ff89f8cfedfdcf89a9cff9bfffcdedcfffffffeeefffaafbef88efc",
  "g13/88a9cffaebef8aa9cff8a9cf9fb9df88a9cfcdfdff88f9cffffffff8a8cff9bfffcfa8cfd8fccfefae",
  "ffc8b8cfeaafefdbb9dfcff8cfc8a8ffeaaaeffffffffcfccfddfddffbbfffd9f8ffffffffccedcf2222ff",
  "f33fffabaaefaff66fffffff66766faaafefaabfeff2f2ffffffff72266f32227ff2226f33337f22327fab",
  "aaffaafaefaaabff4fef4ff5ffff45e44fccfdcfeeeeff44e44f44ef4ffeeccf45f44f44fe4f44e44f47e4",
  "4g13/64e44fcdecffccfccfcdedcf2228fff57fff656cffa0fcff222fff31f9ff222ffffabcg11/8ff623a",
  "ff2228fff028ffffffff302cffabfaffa8f8ffaeeffff1f05ff1ffff01f04f89fccf23f2ff21f14f01ff4f",
  "8bf8ef01ff4f45fc4f41f04ff7f44ff1f04f55f55f0ff04f8bfcff99f8cf89f9cf22226ff3ffff23226fa2",
  "f6ff2222ff32326f222fffaafbef22f26f222a6f62226f22226ff2226f33337f22226fffffffaafaffabab",
  "ef5ff95fff3fffff395fdfff5f7f3bff5f395f5f3f5fdfb9df7ffb7f5f395f5ffd5f5f395fff3b7f5f3b5f",
  "5f395fdfbbffdff9dfffffff7ff55fffbfff1fb15f9ff55f7fffff1fb15fffbf5f9fb9ff3fff5f9fb9df5f",
  "bf5f1fb17fffffff9fb9df3fb37fbfb9ff9ff9df9fb9df54665fff3fffffffff80f65f2f22ff00225f113f",
  "5f9aaedf00f27f002a7g14/0225fff335ff2225f8fabffaafaff99bbdf11355ff13ffff1244ff0f46f3226",
  "ff1024ff302f4fbbaeeff2f66fffffff50244f12244fff266f1175ff1f375fffffff99fccfb8adcf44f44f",
  "f1ffff03f14f80f65f66f6ff88f8cff0ff4f8af8cf00f24f20ff4f40ff4f02f4fff0f04f11f17f00f04f99",
  "f9ff88f8ef88f9cff4644ff73fff05204f84f44fffffff042f5f446f4ffeaccf04f04f04286fffffff26f2",
  "6ff464ff1f315f2f226f8daafffcffcf8ca9cf10244fffffff11244g13/02244f002f6f8aaccf13f55f88a",
  "cff40244f02244fffffff1f355f00244f89acff8afcdfffffff22237ff37fff23237g13/22227f222f7fab",
  "aaff22f27fffffff62227f2ff27ff2267f33337f22327fabaaffeefeffaaabffc5644ff57fffe5644fc4f4",
  "5fe666ffc4644g19/c46c5fd5755ff6644fff644fd5755fc4664ffdecffccfccfccefcf2020fff9bfff313",
  "1ffa0f4ffafaeffa8a8ff206fffaaaaff20f0ff202fffffffff2220fff023ff3131ff20f0ffabaaffa8f8f",
  "ff8a9ff14a04ff5bfff15a05f84f64f26a2ff0fb04f2faf4f8ea8cf04f04f04af5fffffff06a04ff4a24ff",
  "ff15f25e04f8db8fffcfaeffeafcg109/446f4ff13fff012fffffffff222fff88afcf00ff4f8affef00ff4",
  "f002fff412f4f222f6ff12f4f113fff022f4f89ffff88ffcf88ag118/13fff45656f8ff74fabfbff00214f",
  "f8afcf8aadcf00f1ff446d4f4021fffffffff0214f33337f20216fb9bdff88f9cf88a9c"]

/-- Packed bitset 68 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask68 : Nat := sunMask% [
  "fbf75g14/bdfdg10/75ffffffffbbg11/dfdffffffffdffffff5ffffb37g10/bffff99g32/eg11/eg20/df",
  "ddg14/dfffffdfffffdffdffdffffddffcfffffffb9f9g21/eefffaafbefcdefdg14/9f9ffffffffcffdff",
  "ffffffbff9dfbbfbffffffff9dfbdffffffff8f8eg25/c8f8cffeefefdbf9dffffbfffdf9g15/dffdfffff",
  "fffbffffd9fbg14/3bg28/ee776feeefeg10/bg14/7ff3fffa736f3f7bffbbfbfffffbffbafbeg115/ee6g",
  "15/ecfdfff26ffff9f9fffffffffafcg11/9ffffffff6ffdfff0eafffffffffdg11/8feg116/3fe36g20/3",
  "f3ffbbf36f67efffabfbefaffbeffbfbffffffff6fe3fff7ff6fbffbff73f3fffffffffbfbg11/b7g21/7b",
  "g12/7g16/bg10/7fffff7b7ffffbffff7ffffffbfffffbffffffff7ff5g14/9ffddfffffffdfffdfffffff",
  "9ff9ffbg17/5ffbg14/3ff3ffbff9fffffbdg241/bbg11/bfbfffbffffbffbg20/7ff7fffbfbff3bffff77",
  "f7ffbbfbffbbg11/c646g13/9cfccfffffffdc6f5f5c6f4fffffffbffaeffff9ffffffff7ffag14/3ff3ff",
  "ddfbfffdffdffffffffd7f7g25/cfecffe6ef6fcfeccffffffffdfdg23/ddf557ddfffffffdfffdfffffff",
  "ab637g25/ea62ff3f7f7fbbfbffaffag21/67f7fffffffbbffffbffbfffefeffffffffddf5g14/cffdfffe",
  "67ffccf54g20/dfdg10/6dg10/7dffdf77fffffdg14/7d75g14/bbfdfffffffff9f9ffb9ffffbbfbffbffb",
  "fffbg12/75fff57g10/1f9ffbffbfffdg11/cf7eg17/eff7e7fffff55g20/dg12/edffffffcffffffffdfd",
  "fffffffffcffeg140/e7fffccffff64ff5fffffffeffffffdg10/6f7fffff7f5f757fff577fdfffffffdef",
  "fdg133/efffeg19/afefffag24/6e7ffbffbffbffbffffffffbefbeffffff"]

/-- Packed bitset 69 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask69 : Nat := sunMask% [
  "fbg17/bg23/bg35/bg17/bg69/dg29/dfffffffdfffdg145/efffffffffeg67/3g35/efffeg37/3g17/bg3",
  "35/3fff6g25/bfff7fffffffafffffafffeg25/bg137/7g17/dg383/7g47/9g11/dfff5fdfffcg49/dffff",
  "fffffdg11/7g25/cfffffefffefdfffdg35/dfffffdfffffffdfffdg115/dg17/cg11/cfff5g91/bg17/bg",
  "11/bg41/bg281/eg29/7fffffffffdg145/efffeg73/bg10/"]

/-- Packed bitset 70 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask70 : Nat := sunMask% [
  "fbf7g15/bdfdg11/5fffffffffbg22/dffffff5fffff77g10/bffff99g32/eg32/dfdg15/dg11/dffdffdf",
  "ffffdffeg10/dg30/eg22/9g11/dg11/bfffffbg11/bfffffffff8g53/dg17/dg34/7bg67/3ffff7f7f7f7",
  "bfffbfbfffffbfffafbeg134/cfdfff27g16/afcg11/dg11/dfff9g11/dg11/cfeg119/7g21/3f3fffff76",
  "ff7fffffbfbefffffeffffbg15/7ff7ffffbg17/bg116/7ff5g14/9fffdg22/dffbg17/dg17/3ffffffffd",
  "g248/bbg17/bfffffffbg23/7fffbffff7fffff7ffffffbfbg15/c75g14/9cfdg26/bffbfffff9g11/bg20",
  "/ddfbg16/7g34/6ffffffffeffffffffdfdg23/ddffdfddg52/7g39/77g18/bfffefefffffffffdf5g14/d",
  "ffdfffe77fffff5eg34/dg10/7dg27/dg17/bfdg11/dffb9g10/bg20/5fffdg11/1fdg21/ef7g18/eg10/5",
  "5g34/dffffffdffffffffdfdfffffffffcffeg141/7g10/cg17/dg20/5f757fff577fdffffffffeg191/7g",
  "26/effffff"]

/-- Packed bitset 71 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask71 : Nat := sunMask% [
  "fbf7g15/bdg23/bg11/dg17/5fffff37g10/bffffb9g44/eg20/dg17/dfffffdfffffdffdffdffffddg10/",
  "b9g29/affefcdg17/9g28/bg11/9g42/ag53/bfffffbg16/3bg34/eg41/7f7fffbbg10/bag137/dg11/9g1",
  "1/bg29/5g11/dg11/9g118/3feg28/bff6feffffffbffffafffeffbg17/7g142/7g17/9fffdg11/dg13/bg",
  "35/3g348/c6g15/9cffcffffffffcff5g17/eg31/3fffffddfffffdg12/7g33/efffffffefdg35/df757fd",
  "g145/cg12/effeg49/df7g21/7d7g16/bg11/9ffffb9g10/bg24/5g11/1g11/dg11/cg53/dg12/eg16/dg1",
  "1/eg149/efffffdg10/effffffdg22/757fff577fdffffffffeg140/eg21/eg28/7g33/"]

/-- Packed bitset 72 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask72 : Nat := sunMask% [
  "fbff5g14/bffdg35/dg38/bg33/eg65/dg130/cg29/edg10/9dg10/9g50/3g77/7ffbg11/bffbffbeg136/",
  "dg11/dg11/cg11/dg11/dg29/eg116/bff76g22/3fffff77g10/befbffbeg16/bg11/bg17/bg35/bg53/bg",
  "11/bfffffbffffffff7ff5g14/9fffdg22/dffbg35/7ff7fffffdg248/bg26/bg32/7fffff7ffffffffbg3",
  "2/9ffdg26/bffbfffff9g11/bg20/dffbg18/7g28/dg12/eg10/dg23/ddf5ffddfffffffdg122/5g14/dff",
  "dg11/5g35/dg11/dg11/dg35/dg11/dffbg11/bg20/dg17/dfffffbg47/dg35/dg17/dg206/7fffff5fffd",
  "fffffffdg219/effffff"]

/-- Packed bitset 73 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask73 : Nat := sunMask% [
  "g16/dffbffdfff77g16/bbffff1g10/d3ffffdfbdfffdfffff77dffffffffd9bg36/ddg13/bbfffffbfbff",
  "99fffffdffffdffdffdbfffff9fffffffdfff9fbg15/dfddg13/dffdg15/bffffdg17/dbbffffbffffdffd",
  "g15/bfbdfdffdg32/dfffdg21/bfdfffffdfddg17/dffdffdffdffbbg43/7g38/bbfffffbbffffffff777f",
  "fff37ffffbbbg26/5g18/7f77f5g11/55f7ff5dffff55f57fdg17/7ff7g44/7f7g17/bg15/7fffffffbfff",
  "ffbfffffffff7f7g36/55f9ffddf33f3fff7f77f5bfffffbf9ff57ff5f5fffdf5ff57ffffdffffffdff7ff",
  "df7ff3dfdbfdg11/9dg26/373fff3f37ffffffffbfbfff7f77ffbbfffff377ffffffffbg11/3b3g15/bfbg",
  "17/dffffffff7ffbffffffff5fffffffb9fffffbff5fffffdffdffdfbfffffbfffffffff7f7bffffbbg26/",
  "5ff5ffffffff7fffffffbg11/bdffbfffdf9fbfffffbf7fdfbbg12/dfffb3fffffdg41/3fffbfbffb9ffff",
  "ffffdfb1f37fb9g20/dg16/bfffffffff9fbdg16/dfffffffffbfffffbbg10/bfffffbg11/bbdfffbbdfff",
  "fbffffffdffffbg16/bg16/5fff5f9fffff77fffffbfffff9ffffffffdf5fffff39ff5f55ff7fdbfffff9f",
  "fff7dffff5dffdfdbg11/9ffdg15/7ffffffdg10/bg11/bdfff7f3ffffbg12/bg10/7dffff77ffffbbg11/",
  "9g18/7g14/bbfffb5g10/b3ff7fb9fffff57f7ffbbg11/7ffff9bffffbbg29/7f7g14/bbbg28/377ffffbf",
  "ffbbfff7g44/ddffffdffff77fff7f7g21/dffdfd575fffffdffffffdffffffff5fffffdg14/dg25/bffff",
  "fffbfffb3g10/bfffffffbg10/bbffffbbfffffffff73ffffffbg30/5g18/7g14/dffffffff5g10/dfffdf",
  "fdffffddffdfffffdg14/dg121/5f7g22/dg10/75ff5f5dffffddg14/df757fff777fffdg174/5g11/77g1",
  "0/dffffff7g10/dg11/dfff"]

/-- Packed bitset 74 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask74 : Nat := sunMask% [
  "g19/bffdfff7g17/bbffff9g11/3ffffdfbffffdfffff77g10/bbg63/ddg16/dffffffdfffffffdfffdg78",
  "/bg12/dg17/bg64/bg28/dg95/bbffffffbffffffff777ffffbfffffbbbg166/bg39/7g41/9ffddfbff3ff",
  "fff77fdffffffff9ffdfffdfffffff7ff77g11/dfffffdffffbdffffdg41/3fffff37ffffffffbg12/bfff",
  "ffb77g20/3bbg173/dg18/7fdffbg12/dffffbfffffdg41/3fffffbg12/dfbdfbg24/dg16/bg29/dffffff",
  "fffbffffffbg16/bg11/bg19/dg38/dfffdf9ffffff7g11/9ffffffffdg19/dffffffbffff7dffff5dffdf",
  "dbg37/dg10/bg11/bffffffbffffbg12/bg22/bbg51/7g23/7ff7g15/7ffffdg54/bbg29/77ffffbffffff",
  "ff7g44/ddffffdfffff7fffff7g27/777fffffdffffffdg14/dg40/bfffffffbfffbbg10/bfffffffbg11/",
  "bffffbg10/77ffffffbg30/dg18/7g23/7g10/dffffffdffffffffdg167/dg38/df757fff777fffdg174/d",
  "g11/77g28/dg15/"]

/-- Packed bitset 75 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask75 : Nat := sunMask% [
  "g16/dg44/dffffffffdg11/dffffffffdg62/bg74/dg23/dg32/dg18/dfdffdg32/dg25/bg28/dfffffdg9",
  "7/bg23/bg26/dg23/dg11/ddg16/dg85/bg87/bg20/9ffdg11/dffffffffdg20/dffdg41/bg28/bfffffbg",
  "198/dffbfffdg16/bg12/dg10/dg47/bg17/bg71/dg16/bg29/bfffffbg12/dffffbg150/dg10/bg11/bdg",
  "10/bg36/bg50/bdg10/bg12/dffffffbg16/dbg53/bbg35/bg59/dg39/dfffffffdffffffdg14/dg40/bff",
  "fffffbfffbg11/bfffffffbg11/bg88/dg23/dffffffffdffffffffdg136/dg24/dg41/dg10/dg174/dg23",
  "/dg17/dg15/"]

/-- Packed bitset 76 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask76 : Nat := sunMask% [
  "g22/dg22/bg15/dfffffdg13/7g11/bg51/bffffffbfbg27/bg11/bg34/dffdg15/bffffdg17/dffffffbf",
  "ffffffdg15/bffffdffdg58/bfffffffffddg17/dg11/bbg89/bbffffffff777ffff37ffffbfbg26/5g18/",
  "7f77f5g11/ddffff5dffff55ff7fdg17/7g67/bg15/7g23/7f7g36/55fffffff3ff3fffff77f5ffffffff9",
  "ffdfffdf5fffdf5fff7ffffdffffffdfffffdfffffdfdffdg41/3g17/bg10/bfffffbf7ffffffffbg11/bb",
  "g174/dffbg20/bg12/dg10/dg41/bg20/bbg73/dfffffffffbffffffbg10/bfffffbg11/bffffffbg12/dg",
  "155/dg10/bg11/bdg10/bg12/bg11/dg11/bg30/7g20/7g17/dfffff5ff7g74/bbbg30/7ffffbfffbffff7",
  "g50/dfffff7fff7f7g21/dffdfdf7ffffffdffffffdffffffff5fffffdg40/bfffffffbfffbbg10/bfffff",
  "ffbg11/bffffbg10/77ffffffbg30/7g18/7g14/dffffffff5g14/dffdfffffdffffffffdg136/5f7g22/d",
  "g16/5dffffddg14/df757fff777fffdg174/dg11/77g10/dg17/dg15/"]

/-- Packed bitset 77 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask77 : Nat := sunMask% [
  "g16/dffbg25/bg21/dfbdg11/dg47/dg14/bffffffffbg20/dffffffdfffffffdfffdg20/dg57/bg12/dg8",
  "2/bg28/dg103/bg23/bg166/bg29/bg57/bg20/bg89/bfffffbg194/dffdg28/bdffffffdfffbfffffbfff",
  "dfbbg12/dfffbffffffdg47/bg14/bffbg71/dg16/bg36/dffffbffffffdffffbg33/dfffdf9g18/dfffff",
  "fffdg19/dffffffdfffffdg10/dg15/dg33/bg11/bg11/bg12/bg23/bg11/9g34/bfffbg11/bg19/bg16/d",
  "bg53/bbg35/bffffbg165/bfffffffbfffbg11/bfffffffbg11/bg108/dffffffdffffdfffdg20/dg146/d",
  "g38/dffdg10/dg174/dg41/dg15/"]

/-- Packed bitset 78 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask78 : Nat := sunMask% [
  "fbb7fffff7fffffb7ff9ffffff7ffffff37fffffffffbbfffdfffff99ffffdbbfff9fbffff1fffff33g10/",
  "9bg15/8bfefffdffffaffafffffeefabfffff9fbdfabffefabfbff8ffeff9dfbffcffeff8ffaeff9fedff9",
  "fffff9fbdfe9fag14/8bafffffffffcfefcg14/bfbff89ffeg13/99bbdffaefff9fbbcfffffffffbbff99b",
  "bdfeg18/eafffffffffcfag16/8bfffeffffffbbfffdfffffddbffffbbg10/dg11/bffffd9g16/3bfffff3",
  "ffffbffbg15/e776fabffeffaffeffffafffffffffaaeefbff27ffbf2ff733bffb33bfffbeag14/6feffff",
  "5ffff4ff6ffcfffcfeefefff4e74f5fffffffeecfcffedfddffdf46e66fcfe64g13/7fff7fcdeeg14/efef",
  "ffff7fffefeeffeffeff6ffffffffbff7fffffffbeg16/beffeffafffffaffffffff7f3fffeffag17/efff",
  "fffff9ff24f8ffecf3ff2fffff74f1fffefaffaefcfffdfdfffdf5ff66g10/25fdfffdfbffbdfcffeg15/b",
  "27fff3ffffff276g10/3fff3736ffffffffbfbefffffffffbbffff277ffffffff7f77fffbbfff33b7g127/",
  "7ff7g20/7g23/bg15/7f9ffbg11/bdf3ffb7g129/3fffff7fffff264ffffe6ff3fffffa2g10/baeeg14/af",
  "66fffae4ffff67ff37fffffff5g129/66ffff7fff1f2f4f8ffe4ffffffffc2f5ffffffffeafcf9ffadfddb",
  "bffffffffaff26fffffff5f3bff3fbb7fcdaag14/7f7fffffffff7ff64g15/676fe7ffeffeeeefffffdffd",
  "ffff64fe6fffe66g11/dg25/bb37fff37g22/2237fffffffafaaffaffaffffffff6af67ffffffff3f6g14/",
  "efeeg14/eff7fff57fffffffffcfffdfeef7fff6f7eg19/ddffdfd577ffffffdg14/57ffffdeg15/2bfeff",
  "fbffff3ff7ffffffffaffefffbabffabffffabaaffaffaffbfbfffffffffafa6fff3f3fffffffff3fbffef",
  "aag15/ef7ffffffffdfe7ffefff4g10/74fffffffeeefcfcfffdfddffdfffffffcfff4ffdffdffffffff5f",
  "fffddg124/cefffff77fff4f6fffffffff66fffffeefefcdffefefffffcfffdffdffffcdefefefefffffff",
  "5f757fff577f5fddg131/9g14/7ffbg14/effbafeffffffffdfffff03g10/1ff7ff3ffffff3f7ff9bg14/"]

/-- Packed bitset 79 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask79 : Nat := sunMask% [
  "fbb7fffff7fffffffff9g24/bbfffdg24/5fffff33g10/bbg85/eg37/9bbg28/bffffcfffeg14/9bg13/ef",
  "ffffffffbfffbbg53/ag11/bbg11/bg28/bfffffbg16/3bg29/eff6fafffeffaffeg23/7ffbffff7f3fffb",
  "fbg173/bg41/bg131/bffff3g23/bff6ffffffffbffefffffffffbg16/7ffffffbg135/7g23/7g23/bg33/",
  "df3g349/7g15/bg12/cff5g20/dg28/3fffffddbg17/7g33/eg18/dg14/7g37/bb3ffff37g22/ag10/afaf",
  "ffag24/7g41/57fffffffffcfffffeefffffeffeg20/dg29/57g21/6g35/bfffffafffffag60/eg53/dg29",
  "/5g137/77g15/7g11/dg11/dfffdffdg22/757fff577fdg134/9g35/bbg10/dg17/5fffffbffffffbffffd",
  "g15/"]

/-- Packed bitset 80 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask80 : Nat := sunMask% [
  "g15/bfffbffffff7ffffffb7fffffffffbbg15/dbffffdffffffdfffff33g10/9bg27/bffbg20/bfffffbb",
  "fbg27/bg11/bg53/bffffdg17/dfbffffbg18/bffffbg53/bbg11/bg28/dg11/bg83/bbffffffbffffffff",
  "733fffff7ffffffbg26/5ff7g15/7f77f5g11/dfffffddffff57f77fdg17/7g56/bg10/bg24/bfffffbg10",
  "/7ffffffbg29/75f9fffdf3ff3fffff77f5fffffbffbffdfffdfdfffdf5ff77g10/bdfdfffdfffffdfdg31",
  "/377g10/3fff3f37ffffffffbfbg10/bfffff37g16/bffffb3g193/7fdg15/df7g145/bg10/bffffffbg10",
  "/bg17/bffffffbg10/bg205/bg23/bg26/7g24/7g17/dffff75ff7g74/bb37g25/7ff77ffffffffbg52/df",
  "ffdffff7fff7f7g21/dffdfd777g21/5fffffdg28/3ff7ffffffffbfffffffbbffbg19/bg11/bffffffbg1",
  "6/bbg29/7ffffff7g11/7g23/dg14/dffdg14/dg136/7f7g22/dg14/dffdffffddg14/df757fff77ffffdg",
  "180/dfffff77g10/dg17/dg15/"]

/-- Packed bitset 81 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask81 : Nat := sunMask% [
  "g19/bffffff7g17/bbfffdfffff9ffffffbbfff9ffffffdfffff33g10/9g40/abfffffbffffbfffffabfff",
  "fefffffbg11/affffffbfffffbfffffbg53/bffff9g17/99bbfffbffffbfbbg10/bbfff9bg52/affffefff",
  "fffbbg11/bffffbg23/bg53/effefefffeffaffeg14/bfffffff37ffbf3ff7f3bffffbffffffbg32/cg15/",
  "efdfffffffeeefcffedfddffdffff77fcfe76g17/7g52/bg10/bg17/bffffffefffffag50/8fffff3fffff",
  "ffffef5fffffafffffcfffdfffffdg19/dfffdfffffdfdg44/7fffbg11/bffefffffffffbfffff37g11/77",
  "fffbg199/7fbg14/bdf7fff7g364/eg29/edfdg23/dffbff7fff7fdffbg50/effffffefeg15/5ff7ffffe7",
  "g68/afbffffffffafaag15/bf77ffffffffbf6g50/cffffffefffffeffeg19/ddffdffdffffffffdg14/dg",
  "46/effefffffbffafffffaffaffeffeg14/bff6fffff3g17/bg32/eg24/eefffcfffffddg10/dffffffdg1",
  "6/ddg148/7g11/dg11/dfffdffdfffffdg14/df757fff57ffdg152/bg17/bbg10/dfffff77g10/dff7ffff",
  "fffff3f7ff9bg14/"]

/-- Packed bitset 82 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask82 : Nat := sunMask% [
  "g19/bg14/7fffffffffbbg16/bffffdfbffff5fffff77g10/bbg37/eg25/dffffffdg10/dffffffdg11/df",
  "ffffdg28/dfffcg19/cg19/bfffffffffdg20/bg32/eg31/bfffdffffffdg17/dg11/bg83/bfffffff3fff",
  "fffff777ffffbfffffffbg134/efeeffeffeg11/bg10/bg21/eg17/7ffffffffbg149/3fffbf36ffffffff",
  "bfbefffffffffbfffffb77ffffffff7ff7g187/bg15/7fdffbg12/df7ffbg143/efffffefff3fffffbg11/",
  "baeg15/bf7ffffeefffffffff7g150/effffffeg10/eg18/ag17/ag17/bffffbbg29/eeg15/efefe7fffff",
  "feeeffffffffdfffff7ff7g74/be37g28/77ffffffff7g52/dfffffeef7fffff7eg20/dffdff777g21/5g4",
  "9/effffffffbbg10/ag20/6fff7g11/3g36/eg19/6g23/dg17/dffffffffdg142/cg23/edg10/efffdffdg",
  "10/efefffffff5f757fff777fffdg150/bg17/beg10/dfffff37g10/5g17/dg15/"]

/-- Packed bitset 83 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask83 : Nat := sunMask% [
  "f9fbdg14/bffdffff7fffffb7g10/bg21/dfbg11/75ffffffffbfffff9g11/dffdg17/ceg28/eg29/dffff",
  "ffcg16/defffbdg12/cg17/eg21/bffffffbfffffdffffbg12/bg11/9efffffffffbceg28/eefffffffffb",
  "9dfdffbdg23/dg33/bg13/efffffeg39/bfeffff3ffff7f7f7f77ffffbbfffffbfffffbeg115/bfbg23/7g",
  "17/bg17/7g11/bfffffffff7fffffbg125/bfffeg11/eg10/3fffff76g11/efbffbeg10/37ffff3ffffff7",
  "g10/3g11/bg34/7bffffffff7fffffffbbg23/bffff3fffffffff7f3bfffffbfffffbg11/dffffffffdfff",
  "ff9fffdg21/bdffffffdfffbfffffbf7fdfbg13/df3fb7ffbffdg10/bdg35/77f7fffffffbfffbffbffffb",
  "f7g15/bffffff7ffff3fffbffbffbffbffffbbffffbdg11/eg16/beg10/befffffeg11/6fffffcffffbfff",
  "fff5ffffb7g11/effffbdffdfffefffffffdfffcf9g15/eg10/bcfdfffdfffffff7fff6fdff7ffffffff7f",
  "ffff1fffcf9ffbffdfffffffffeffffdg17/dg10/bg11/bffffffbffffbg12/bg23/bg11/9fffffdffffff",
  "ffdfffcg19/dfffffffffefdfffdfffffff7fff6g13/7f7ddfdfffcfffffffdffdffffffffbfbg29/b67g2",
  "8/27ffffbffff7f7f7f77fffffeffbffafffffeffffbffffffceg11/dfdffcg11/6eg27/77fffffdffffff",
  "dfff75g11/eg12/eg22/eg10/bfffbg11/bfffffffbg11/beg14/3ffefffffeg10/bfffffffeg17/eg10/7",
  "7g34/dffffffdg11/cg11/efffffeg161/eg23/5f7f7fff7f7fefdfffffffffeg203/eg11/effffff"]

/-- Packed bitset 84 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask84 : Nat := sunMask% [
  "fbffdg14/bffdg74/bg14/dg17/ceg28/eg36/cg17/eg112/dg30/eg10/9dffffbg130/7f7f7f77g11/bff",
  "fffbg116/bg25/7g189/bg26/bffffffeg11/efbffbeg16/bg29/bg34/7bg17/bg23/bffff7g11/7g12/bg",
  "11/dffffffffdfffff9fffdg22/dg38/7fffffbffdg125/dg29/eg11/efffffeg17/cg11/5g17/eg26/bg2",
  "6/bg23/7ffffffff7fffff7fffffbffbg17/dg47/bg17/bg23/bg30/eg29/eg31/7f7ddfffffcfffffffdg",
  "11/bg32/77g34/bffff7f7fff77ffffffffbffbfffffeg11/dg12/dfdffdg11/7eg34/dg10/75g24/eg37/",
  "bg11/bg20/eg60/eg10/7g35/dg30/efffffeg161/eg23/7f7f7fff7f7g13/eg203/eg11/effffff"]

/-- Packed bitset 85 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask85 : Nat := sunMask% [
  "f9fbg15/bg25/bg21/dfbg12/dffffffffbg17/dffdg17/dg59/dffffffdg21/bdg52/bg12/dg40/bg41/b",
  "fdg277/bfbg41/bg45/bg152/bg107/bg16/bbg28/bg36/dffffffffdg31/bdg10/bfffffbfffdfbg13/df",
  "ffbfffbffdg11/dg50/bffbg58/bg29/bg36/dffffbffffffdffffbg21/dg11/dfffdf9g27/dfdg17/dg17",
  "/dfffdf9g20/dg28/bg11/bg11/bg12/bg23/bg11/9g142/bg36/bg20/bffbg154/bfffbg11/bfffffffbg",
  "11/bg108/dffffffdg215/dg13/dg232/"]

/-- Packed bitset 86 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask86 : Nat := sunMask% [
  "fbg17/bffdg10/b7g10/bg21/dfbg11/7g27/dffdg17/deg65/cg21/bdg12/cg17/eg21/bg12/dg17/bg64",
  "/bfdfdfffdg23/dg47/eg52/3ffff7f7f7f7ffffffbfffffbg148/7g17/bg29/bfffffffff7g135/eg22/b",
  "ffffffeg11/eg40/bg47/bffffffff7g37/3fffffffff7f3ffffffbg17/dffffffffdg31/bdffffffdg13/",
  "dfbg13/df3fb7fffffdg124/bg29/bg12/eg23/effffbffffffdfffff7g38/bg59/7fffff3g26/dg28/bg1",
  "1/bffffffbffffbg12/bg23/bg30/eg63/7fffffffeg51/bg36/bffff7fff7f7ffffffefffffbg17/dg12/",
  "dffffdg11/7eg34/dffffffdfff7dg58/bfffbg11/bfffffffbg12/eg14/3ffeg24/eg29/7g34/dffffffd",
  "g215/5f7f7fff7f7fefdg213/eg18/"]

/-- Packed bitset 87 in the quad geo2r01pos x certificate. -/
noncomputable def certificateQuadGeo2R01PosXMask87 : Nat := sunMask% [
  "fbfbg15/bg25/bg23/bg39/dffdg17/ceg28/eg36/cg16/deg111/bg41/bfdg130/7ffffff7f7ff7g134/b",
  "fbg23/7g17/bg39/7fffffbg152/bffffffeg16/bg17/bg64/7bg16/bbg28/3g36/dffffffffdfffff9fff",
  "dg21/bdg10/bfffffffffdfbg15/3fffffbffdg11/dg46/bfffbffbffffbf7g15/bg11/3g17/bbffffbdg2",
  "8/bg12/eg23/cffffbffffffdffffbg17/bg15/dfffdf9g27/dg19/dff7ffffffff7fffff3fffdf9g20/dg",
  "28/bg23/bg12/bg23/bg11/9g14/dfffeg61/7f7fffffffeg51/bg36/bffff7f7fff77ffffffffbffbg154",
  "/bfffbg11/bfffffffbg27/7g45/eg11/7g34/dffffffdg29/eg161/eg23/5f7f7fff7f7fffdg213/eg18/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R01PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R01PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R01PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R01PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R01PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R01PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R01PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R01PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R01PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R01PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R01PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R01PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R01PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R01PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R01PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R01PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R01PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R01PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R01PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R01PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R01PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R01PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R01PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R01PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R01PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R01PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R01PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R01PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R01PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R01PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R01PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R01PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R01PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R01PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R01PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R01PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R01PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R01PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R01PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R01PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R01PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R01PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R01PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R01PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R01PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R01PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R01PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R01PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R01PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R01PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R01PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R01PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R01PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R01PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R01PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R01PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R01PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R01PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R01PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R01PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R01PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R01PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R01PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R01PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R01PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R01PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R01PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R01PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R01PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R01PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R01PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R01PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R01PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R01PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R01PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R01PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R01PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R01PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R01PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R01PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R01PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R01PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R01PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R01PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R01PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R01PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R01PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R01PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [39789, 67, 25025, 29135, 6849, 16867, 39839, 28413, 59191, 95813, 31198, 163968, 29380, 163985,
    145443, 63990, 260, 22710, 16952, 63926, 41046, 164004, 155305, 44423, 67985, 451, 44353,
    17315, 50383, 64000, 25165, 44306, 164025, 1083, 28526, 164032, 50533, 31991, 100385, 34179,
    164060, 59618, 29173, 34119, 17452, 164066, 164094, 71019, 17431, 164096, 7701, 7589, 28703,
    849, 43408, 71038, 59842, 124912, 29444, 150470, 164115, 43521, 34572, 164132, 7206, 66028,
    89704, 65194, 51311, 164154, 164161, 105832, 164191, 8445, 164193, 60262, 91859, 164212,
    28664, 164230, 84820, 164246, 45232, 65042, 31479, 34402, 40557, 8255, 40288, 80773, 120846,
    1788, 72425, 115047, 7801, 164267, 19590, 68004, 81433, 891, 60063, 45213, 162971, 164281,
    51670, 164296, 85690, 164308, 164329, 164341, 164359, 8731, 19851, 134505, 160402, 9312,
    25794, 35024, 135955, 120887, 23253, 121713, 155463, 121138, 151142, 164377, 34952, 115316,
    164395, 34688, 125189, 108870, 164406, 28740, 108027, 42568, 164426, 51562, 77067, 107260,
    164442, 2217, 51801, 149348, 91908, 164462, 96276, 164475, 19785, 105942, 42241, 60483,
    164486, 86324, 23062, 164500, 136759, 32165, 99347, 100441, 164525, 26009, 134481, 107235,
    2046, 98205, 142090, 163363, 120410, 25783, 45419, 98177, 2259, 136849, 150939, 150543,
    164536, 164552, 164575, 127852, 163757, 41397, 164578, 164592, 102305, 96163, 106416, 115564,
    2455, 164620, 164626, 101842, 61858, 35849, 70444, 93341, 54540, 164649, 64573, 164661,
    128895, 71331, 118844, 97959, 91026, 164683, 141315, 126941, 45293, 137854, 107940, 164695,
    112879, 19708, 79942, 52485, 10917, 46096, 164707, 164734, 119736, 164740, 164764, 61650,
    35351, 138493, 96316, 164774, 79018, 163406, 164786, 101220, 42503, 164803, 31012, 74290,
    164827, 82406, 39088, 32629, 34902, 164833, 64528, 87993, 106463, 88184, 157363, 164851,
    164879, 164884, 65540, 61203, 121622, 74102, 73709, 26950, 11677, 159489, 73457, 108186,
    129770, 62093, 26344, 164904, 18514, 164912, 61562, 98778, 29826, 46156, 20115, 77343, 138455,
    164933, 107059, 164952, 136628, 47488, 35821, 64254, 137425, 102433, 96663, 105957, 66954,
    81948, 41298, 147415, 164964, 136920, 164983, 107816, 53024, 10318, 67030, 165002, 61925,
    53109, 159600, 24463, 66593, 77118, 60721, 90739, 79974, 86652, 20060, 52628, 165012, 136886,
    165038, 112510, 128810, 165048, 165065, 53142, 60662, 99740, 29735, 43560, 165080, 165090,
    91385, 54668, 88343, 12235, 103208, 165116, 165127, 78134, 165150, 165157, 62297, 30274,
    150391, 165174, 35972, 165193, 4290, 54960, 154831, 165208, 12586, 4400, 165230, 136410,
    165242, 55071, 165261, 69737, 165264, 165293, 165309, 165319, 69770, 69778, 165336, 27146,
    165345, 129016, 165368, 160588, 116269, 165391, 160674, 137033, 130847, 126040, 55445, 103599,
    165394, 13017, 165421, 90406, 20739, 165432, 36397, 165450, 165471, 83266, 165472, 165497,
    165507, 165526, 122709, 152684, 138902, 143088, 74863, 165543, 165564, 83428, 86936, 74911,
    165569, 85802, 62525, 165585, 106891, 145890, 106896, 4996, 146492, 165604, 149518, 85349,
    98389, 165621, 113996, 75034, 30340, 165638, 139191, 165662, 165676, 165693, 165698, 165713,
    21043, 165733, 42859, 143534, 156857, 32839, 165752, 165773, 165791, 165796, 122878, 165813,
    56297, 98846, 165828, 143856, 21305, 165844, 110959, 155544, 165866, 56385, 165878, 110971,
    165893, 165906, 165924, 165942, 165955, 165982, 165997, 166013]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [166021, 126273, 107466, 107880, 166047, 101799, 48507, 123446, 166057, 166069, 128228, 94181,
    111181, 166094, 166107, 166123, 148572, 72170, 166128, 166158, 166164, 101423, 63116, 166179,
    166201, 166222, 166239, 151446, 166241, 43180, 148715, 166268, 166283, 166294, 75741, 153698,
    166310, 132523, 166324, 166339, 115082, 166360, 166381, 6288, 123765, 94699, 166395, 144505,
    166406, 144557, 139637, 144597, 166420, 113820, 166447, 166459, 153926, 94919, 144631, 166473,
    57479, 132848, 63386, 49284, 132924, 166495, 166497, 57610, 105096, 106403, 132975, 113015,
    166523, 57703, 85369, 166534, 158851, 83676, 166554, 146757, 156543, 166571, 33924, 166585,
    144869, 166596, 166619, 166632, 156238, 89041, 166647, 133462, 76329, 166669, 158255, 76347,
    166681, 166702, 105400, 37897, 166714, 166728, 166750, 111882, 95385, 166764, 145064, 89152,
    111985, 166777, 166791, 95493, 37985, 166800, 70214, 58276, 166823, 166838, 33456, 95556,
    85527, 23894, 166850, 58495, 166871, 166894, 89349, 159402, 166905, 38240, 166926, 166928,
    166959, 166966, 38294, 89496, 166976, 167000, 145351, 167008, 167038, 162183, 167054, 167060,
    50109, 145434, 167076, 167090]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 16808, 23969, 50275, 22228, 63766, 33549, 118223, 6844, 97486, 42308, 41974, 167110, 23960,
    44123, 22393, 22281, 167135, 97501, 25086, 167136, 78207, 167161, 134048, 167170, 40418,
    91504, 33961, 24059, 67973, 16971, 127367, 126869, 40286, 167184, 127417, 40231, 50489, 491,
    22535, 7113, 59384, 124858, 44182, 38484, 127135, 17229, 167204, 17062, 167226, 167240, 91620,
    95930, 24091, 40777, 162914, 7680, 157026, 115116, 124997, 22983, 22494, 95836, 91668, 18410,
    65867, 585, 8163, 44721, 64272, 91842, 84625, 29919, 119837, 595, 151591, 60837, 101940,
    68086, 86041, 44827, 167249, 1187, 51077, 115143, 29645, 51167, 78910, 167278, 127451, 167289,
    8396, 167296, 18219, 66009, 24126, 43476, 45104, 1096, 167314, 28618, 25382, 86204, 17991,
    27982, 61292, 1237, 19029, 140401, 45799, 46515, 167333, 125623, 46735, 19885, 167348, 20413,
    11706, 134851, 68431, 45021, 81461, 41244, 60311, 50894, 86284, 66686, 64192, 167374, 81720,
    8714, 66307, 73341, 20207, 3775, 167384, 167405, 98221, 82026, 102562, 73643, 53331, 82092,
    138597, 32753, 109916, 167421, 163482, 167438, 67175, 4799, 167454, 12933, 55420, 88680,
    167463, 162455, 167475, 167500, 152710, 103637, 27249, 149493, 167508, 13566, 143599, 167524,
    56165, 167548, 167553, 167568, 167598, 167613, 167626, 72235, 167645, 167650, 63620, 167670]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [59097, 44107, 65780, 167690, 40249, 22599, 6802, 25008, 44134, 22324, 91564, 120634, 28094,
    31448, 19023, 52045, 151743, 32253, 115786, 69380, 156343, 167701]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47, 167713, 22351, 24013, 59125, 28375, 59488, 127106, 44439, 167733, 968, 2682, 81440, 69406,
    19023, 52045]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [44107, 47, 6802, 25008, 44134, 22351, 24013, 22324, 28375, 149829, 7010, 167690, 81440, 7849,
    31448, 167759, 52045, 167762, 3777, 151089]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [59097, 167713, 6802, 25008, 44134, 22351, 24013, 22324, 59125, 70615, 70656, 65780, 65959,
    69406, 120634, 8177, 19023, 35264, 30131, 149139]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 167713, 23969, 50275, 22228, 63766, 22351, 24013, 67973, 16971, 22580, 44326, 40418, 91504,
    44182, 38484, 167789, 17151, 79688, 17290, 68331, 44217, 44282, 31240, 77949, 6959, 59488,
    127106, 70656, 7010, 24091, 40777, 1048, 44970, 39856, 167794, 157026, 115116, 167808, 64978,
    43476, 25382, 91620, 95930, 59337, 167835, 100165, 95895, 7776, 70738, 120792, 24330, 167842,
    560, 163928, 72730, 86226, 18091, 59813, 59868, 24341, 69131, 71104, 28626, 17830, 167857,
    65071, 712, 146912, 18098, 65917, 7939, 25566, 44988, 119837, 595, 91668, 18410, 79757, 25359,
    86409, 167883, 1946, 45306, 113352, 80856, 73933, 121451, 118538, 87934, 52957, 53983, 9529,
    149448, 145615, 167900, 79718, 7620, 167249, 1187, 81461, 60311, 167912, 2838, 8841, 2965,
    35322, 167924, 43963, 45959, 39023, 167949, 167962, 167978, 167989, 71486, 86673, 26680, 3203,
    150060, 66920, 129687, 99569, 2443, 3782, 121480, 54453, 53896, 52858, 168003, 52995, 30132,
    23529, 11959, 24442, 142209, 35096, 39178, 33750, 86068, 1489, 120371, 8514, 151591, 60837,
    168016, 168040, 125146, 115687, 112493, 101205, 26751, 20207, 53802, 168061, 79066, 130296,
    168079, 66552, 98221, 84751, 11368, 101741, 97690, 168083, 109916, 168105, 167434, 168113,
    168139, 167454, 55416, 168148, 47796, 80142, 168164, 168188, 93990, 56842, 112710, 168192,
    168222, 49124, 168234, 133013, 95125, 168250, 88925, 168263, 49655, 168287, 76216, 49831,
    67783, 158262, 105409, 112013, 16329, 168296, 168313, 168335, 168339]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 16808, 22281, 33549, 118223, 167135, 97501, 44439, 167733, 33961, 24059, 70615, 149829,
    70702, 168364, 165, 126791, 25194, 40872, 50489, 491, 167278, 8396, 84474, 41012, 167204,
    17062, 66281, 41147, 7339, 72825, 127451, 167289, 68431, 24126, 1096, 28618, 45021, 86204,
    34537, 112347, 65867, 585, 99337, 66307, 145547, 73341, 163482, 88680, 168378, 21102, 56165,
    27604, 63200, 72235]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [33961, 24059, 70615, 149829, 44439, 167733, 95940, 140246, 78726, 70628, 50417, 168387, 44351,
    22669, 25269, 141239, 81377, 145475, 7346, 118672, 147516, 86002, 129388, 137761, 95855,
    168402, 168429, 59891, 25114, 115032, 134134, 42088, 108754, 59424, 25194, 40872, 146666,
    40948, 167759, 8177, 84474, 41012, 17948, 89714, 168437, 125447, 168456, 18570, 168475, 11481,
    18219, 66009, 970, 2680, 119683, 7217, 100406, 18392, 160015, 78353, 99337, 10859, 127538,
    121183, 42601, 145547, 68096, 45821, 47376, 10050, 72537, 109019, 130235, 114201, 103186,
    168492, 20903, 168504, 42956, 168514, 168534, 168546, 143767, 168569, 168582, 168601, 168613,
    97179, 168636, 57186, 168652, 168664, 168686, 21817, 168695, 168704]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 16808, 30866, 22281, 118223, 33549, 22373, 70628, 146629, 50417, 167733, 25194, 24059,
    149829, 167759, 115032, 168364, 17062, 22669, 84474, 127156, 60328, 970, 66281, 2682, 34537,
    18392, 42268, 130235, 1096, 41145, 28618, 38636, 84615, 100406, 129513, 145547, 60982, 73341,
    86521, 147967, 113877, 19407, 168730, 20302, 122055, 168739, 168514, 56165, 168755, 168613,
    168773, 168797]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26, 16808, 33532, 22281, 33549, 100711, 118223, 78726, 33623, 168387, 44439, 40872, 33961,
    70615, 8177, 25114, 70702, 167204, 44351, 91702, 41012, 60026, 968, 41147, 2680, 112347,
    100406, 72537, 20302, 1096, 66283, 28618, 168814, 168821, 18392, 51495, 99337, 66307, 168836,
    34779, 42268, 46232, 47597, 113877, 122055, 115757, 168849, 168875, 143767, 99951, 148769,
    168636, 72235]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [47, 26, 16808, 59125, 42308, 23969, 50275, 63766, 118223, 22281, 44123, 22393, 22351, 67973,
    168882, 167136, 149829, 24013, 167170, 168364, 25194, 107659, 50489, 146629, 7010, 167690,
    167733, 24059, 167204, 17062, 105820, 91504, 24091, 59488, 168909, 165, 70702, 168924, 167759,
    77949, 115116, 168928, 78910, 95930, 84474, 22983, 95836, 38484, 34537, 51167, 8396, 65917,
    2682, 1187, 50894, 18410, 167135, 45079, 25382, 159571, 1096, 151591, 145547, 168945, 86521,
    167900, 93140, 18219, 68086, 86041, 44827, 66281, 28618, 86204, 25566, 168965, 81722, 60837,
    46515, 167762, 73341, 168988, 169005, 70760, 100996, 167333, 81610, 79066, 3335, 53896, 52858,
    168003, 169008, 130235, 169026, 3549, 109195, 85883, 51343, 95895, 79718, 68431, 167249,
    28626, 81461, 84615, 61292, 119837, 18462, 169044, 78353, 168024, 8714, 169067, 9179, 35322,
    66766, 66775, 106725, 39904, 45594, 42268, 20248, 46233, 53802, 121451, 168079, 113877, 19407,
    53997, 11959, 169083, 169092, 74186, 169105, 128010, 169135, 109916, 163005, 169149, 168739,
    169164, 67175, 42812, 142861, 55416, 88684, 86912, 156396, 103716, 169171, 149493, 169194,
    128682, 13566, 110742, 56165, 169210, 168773, 167598, 168797, 157182, 169222, 63200, 169235,
    169261, 72235, 6486, 37791, 154044, 15475, 117459, 169277, 139825, 154152, 169286, 67783,
    112013, 168296, 169296, 169323, 151089]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [44107, 28375, 22228, 6844, 40231, 28553, 167184, 7113, 40418, 169343, 127365, 17225, 59148,
    60328, 25008, 33549, 72637, 167161, 64272, 17991, 7849, 125623, 97501, 134048, 167314, 45021,
    141757, 27982, 91668, 81440, 162914, 91954, 19885, 3775, 167384, 134851, 146449, 32753, 47699,
    169345, 167421, 163482, 167434, 169365, 16240]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [44107, 167713, 22228, 33549, 40418, 115032, 585, 169343, 22373, 127365, 40777, 560, 141757,
    81440, 41145, 127156, 60328, 91954, 155337, 3782, 112520, 52957, 169345, 168514, 21082]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [44107, 28375, 169383, 6846, 59148, 167184, 388, 22375, 28553, 7113, 169343, 108754, 72637,
    136246, 28652, 127365, 97501, 91584, 169406, 34425, 25008, 167314, 141757, 17991, 81440,
    127156, 25647, 169416, 64586, 146449, 169436, 169345, 167421, 169446, 118201]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [167713, 23960, 6844, 22228, 33961, 97501, 33549, 17225, 16971, 167240, 491, 127106, 40418,
    7680, 127367, 40777, 7849, 115143, 167289, 108754, 60328, 3775, 7620, 24126, 43476, 45021,
    64272, 91668, 81440, 162914, 585, 52045, 125623, 47089, 54453, 118538, 167421, 163482, 167434,
    12933, 27604, 15254]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [167713, 26, 16808, 28375, 41974, 50275, 23969, 22228, 33549, 22281, 44123, 22393, 24013, 16971,
    50496, 25086, 70615, 22351, 134048, 70702, 68073, 40872, 491, 33623, 70656, 65780, 44439,
    33961, 167204, 17062, 17026, 40428, 40777, 127106, 32019, 126791, 168364, 8177, 169458, 6959,
    157026, 151106, 91620, 167296, 41012, 124997, 22494, 44182, 112347, 29645, 167278, 7939,
    167249, 968, 41244, 91668, 97501, 23157, 43476, 28001, 28618, 60837, 99337, 2867, 34779,
    87934, 9574, 101940, 66009, 86041, 44827, 24126, 1096, 41147, 44988, 34615, 151591, 8712,
    66307, 140401, 8830, 35264, 45727, 169478, 98266, 169496, 125623, 169518, 72537, 169520,
    11368, 3509, 142209, 35096, 39178, 99683, 42105, 107385, 38717, 100165, 7620, 71104, 45021,
    1187, 27982, 168821, 60311, 595, 169548, 81750, 160015, 81720, 8522, 167912, 160357, 107052,
    169559, 19177, 121913, 46018, 32056, 47597, 66963, 54453, 66552, 168731, 105978, 20302, 9529,
    101741, 122055, 54173, 106799, 99706, 54548, 42798, 169569, 163486, 167434, 169588, 169613,
    169628, 157727, 167454, 103567, 168849, 12933, 135186, 169633, 169662, 162455, 169670, 167500,
    36568, 110248, 169688, 13952, 21102, 56165, 169699, 169725, 169736, 168875, 167548, 99951,
    169748, 107454, 169773, 169777, 169807, 135393, 169811, 111066, 169828, 169848, 72235, 16110,
    158262, 161909, 168313, 168349, 149139]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [59097, 59125, 63766, 97484, 127417, 120519, 40286, 22535, 91504, 31793, 126869, 127131, 149842,
    91702, 6802, 118223, 72639, 78207, 1237, 91842, 65959, 167333, 167135, 167170, 68431, 45104,
    29535, 61292, 69406, 18410, 7680, 60928, 46735, 167405, 82026, 35663, 20413, 86017, 53331,
    169859, 4799, 55416, 88680, 32951, 169886]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [59097, 47, 63766, 118223, 91504, 25114, 65867, 31793, 100711, 126871, 24091, 167840, 29535,
    69406, 66283, 91702, 60026, 169899, 60928, 30132, 169914, 145615, 169859, 169924, 168636]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47, 167110, 97486, 63766, 24059, 167135, 118223, 127131, 67973, 167226, 50489, 59488, 91504,
    162914, 126869, 24091, 65959, 51077, 127451, 59424, 91702, 167405, 79718, 68431, 25382, 86204,
    91842, 69406, 18410, 7680, 65867, 19023, 167333, 42723, 149448, 11959, 67175, 4799, 55416,
    88680, 169944, 168378]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [59097, 59125, 16825, 97484, 149842, 40286, 169958, 100709, 120519, 22535, 31793, 59424, 72639,
    120484, 158910, 167135, 126869, 100370, 78780, 151691, 6802, 45104, 29535, 1237, 60026, 69406,
    169969, 115338, 100852, 35663, 157666, 169859, 4799, 169991, 170008]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22228, 63766, 16825, 169383, 22351, 24013, 72377, 91, 44164, 33558, 50383, 25165, 44351, 16997,
    22669, 170023, 79690, 68331, 44217, 17288, 86148, 17050, 44479, 81329, 28051, 22365, 65780,
    167690, 67973, 16971, 79718, 7620, 45184, 91794, 25269, 141239, 7515, 170041, 100161, 170063,
    40333, 95891, 65854, 1132, 164094, 146666, 164096, 40948, 159750, 40488, 170078, 45157,
    125063, 60300, 98939, 51022, 170089, 44508, 100399, 34189, 120792, 24330, 81477, 59682,
    128624, 25909, 1066, 45262, 25452, 1288, 45232, 65042, 170098, 65024, 128777, 68059, 124996,
    22982, 31949, 23204, 24272, 78765, 28183, 102163, 146806, 51205, 170127, 170130, 167857,
    65071, 65899, 170153, 170160, 80823, 81042, 170181, 91412, 170207, 30945, 34458, 970, 2680,
    146912, 18098, 66283, 41145, 168437, 125447, 169416, 115338, 170220, 60883, 138030, 170225,
    170245, 1447, 170271, 29949, 1489, 51670, 120371, 164308, 170281, 73178, 98205, 121203,
    170295, 92230, 130172, 170319, 136085, 154625, 170334, 45860, 134287, 164575, 45896, 140445,
    46633, 170347, 32133, 170359, 170369, 92566, 170387, 170404, 129513, 34952, 120941, 164406,
    51495, 170431, 167912, 160359, 92130, 121845, 8805, 19092, 35322, 66773, 170432, 120999,
    99367, 170458, 170474, 170488, 39034, 46068, 26122, 81200, 20060, 154695, 170496, 73837,
    35752, 87870, 165038, 35413, 138511, 170514, 53834, 72537, 170539, 47612, 52968, 130235,
    43737, 113470, 11598, 170546, 89938, 85759, 170560, 11772, 121697, 157516, 1946, 80856,
    101664, 81785, 9894, 74214, 164740, 130007, 20128, 86547, 30062, 3188, 80043, 71492, 28209,
    146962, 52773, 164774, 170576, 53860, 115560, 164620, 39052, 35527, 128972, 170605, 43682,
    26258, 101842, 61862, 28154, 54062, 88128, 102895, 170622, 92933, 157483, 107833, 73632,
    130119, 109484, 170625, 18777, 122107, 65272, 78496, 29751, 125845, 138606, 170649, 54311,
    170671, 39970, 29014, 102990, 102997, 80019, 129925, 119898, 9948, 84901, 170680, 134567,
    147661, 151223, 47550, 90971, 79066, 121472, 11368, 18665, 24434, 87441, 18743, 170700,
    122089, 42050, 92505, 10735, 170711, 141400, 170728, 170750, 61579, 11017, 46874, 35369,
    102800, 10038, 69227, 141978, 170760, 118824, 66614, 170779, 170784, 170812, 12284, 170828,
    170845, 170856, 130418, 90188, 170874, 170883, 170898, 62270, 170917, 170930, 141426, 142486,
    152323, 35966, 170956, 170973, 170988, 116188, 85244, 12609, 39355, 170996, 142603, 171009,
    171026, 109922, 137450, 171053, 171056, 154833, 171078, 171097, 171107, 20591, 171125, 171136,
    116287, 152504, 103536, 71938, 83123, 171162, 171177, 167462, 110132, 171190, 171205, 171230,
    171243, 36456, 171250, 69867, 122760, 83396, 171270, 103636, 171289, 90460, 171303, 55626,
    83552, 103756, 171327, 171333, 171347, 171373, 171384, 93559, 171395, 143387, 153009, 131313,
    131330, 171420, 171434, 143447, 171441, 62635, 171462, 36893, 171487, 171496, 48233, 158751,
    171505, 168514, 68707, 171520, 165802, 131477, 171547, 137133, 168569, 118124, 116790, 43105,
    171566, 122955, 94062, 171577, 165924, 171590, 171608, 56501, 37184, 116901, 141155, 171625,
    14375, 171632, 32939, 111107, 171658, 171665, 171680, 171699, 171725, 171741, 117040, 5746,
    171758, 14517, 171761, 97088, 111181, 80355, 80377, 150672, 56739, 131925, 171784, 14800,
    171801, 171811, 5794, 161457, 171830, 171849, 75647, 171857, 117207, 171873, 48983, 151448,
    171902, 15081, 171907, 49102, 97179, 97747, 171924, 171948, 171961, 171971, 171992]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [37574, 172001, 123777, 137511, 168636, 172031, 111549, 57315, 172040, 37681, 132753, 123980,
    172063, 23836, 172064, 166447, 172095, 172098, 172114, 104931, 124039, 136507, 124108, 63390,
    98641, 98658, 15543, 139876, 6650, 172133, 49250, 172155, 172167, 172185, 49458, 99206,
    172201, 85947, 172214, 30685, 49526, 133183, 172226, 172247, 172263, 161744, 172272, 172293,
    172311, 83736, 155280, 15908, 172325, 172351, 15954, 161853, 172356, 172373, 172389, 124180,
    128488, 172410, 172418, 83868, 172445, 111914, 16172, 172454, 101578, 97803, 58306, 172476,
    172484, 58326, 133684, 172499, 163588, 172514, 146372, 38240, 172529, 172547, 146404, 172573,
    172585, 158310, 23913, 172592, 16611, 172611, 172634, 172643, 167038, 140214, 90845, 172671,
    90614, 50129, 172673, 172690, 22148, 76779, 16719, 172715, 42296, 154561]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [31757, 6849, 16867, 79440, 40402, 59191, 95813, 64955, 40761, 70656, 7010, 38519, 16905, 77949,
    6959, 22688, 172722, 59488, 127106, 41042, 164000, 163928, 72730, 25194, 40872, 7320, 22874,
    59337, 167835, 17382, 151796, 172746, 68340, 141092, 137402, 59842, 124912, 95940, 140246,
    38546, 17100, 91581, 72751, 18245, 25399, 172767, 155325, 782, 119840, 72409, 34011, 70716,
    17202, 65947, 118265, 7886, 172781, 25504, 112931, 40553, 8251, 45122, 91648, 59651, 137809,
    129388, 137761, 102203, 95855, 168402, 172793, 24341, 69131, 164191, 8445, 7664, 65180,
    137838, 129362, 128765, 51231, 172801, 22835, 164193, 91859, 81662, 7996, 18138, 32008, 61427,
    1757, 39023, 167949, 164578, 164592, 121943, 102305, 96163, 172821, 30008, 172842, 121449,
    9529, 25566, 119683, 44988, 7217, 168456, 19054, 172859, 9699, 172867, 172886, 141366, 77031,
    18570, 172908, 25657, 172913, 46561, 134309, 45908, 40036, 168040, 138375, 146693, 125146,
    47326, 9296, 134717, 172939, 47421, 84917, 157455, 154761, 172951, 69583, 42494, 106062,
    81932, 69592, 172963, 52990, 172988, 160476, 118742, 172993, 93365, 100203, 45088, 50722,
    45306, 65228, 173014, 2114, 113352, 173038, 155396, 34672, 19851, 134505, 151529, 173046,
    61064, 40679, 46757, 70374, 173067, 29256, 61096, 167989, 52628, 71486, 96541, 117767, 41432,
    107962, 82313, 150060, 136886, 52735, 129685, 141338, 99569, 3782, 3316, 109356, 173072,
    54453, 52858, 168003, 99050, 3857, 173091, 117900, 52911, 26813, 52995, 30132, 173110, 69330,
    173128, 11959, 173138, 3997, 173153, 173182, 125747, 142209, 35096, 173199, 109461, 73663,
    100865, 173202, 60629, 54540, 74346, 119058, 11652, 11743, 41579, 122177, 85772, 173227,
    93068, 145524, 91026, 35242, 173246, 47796, 173261, 30340, 55772, 173268, 173294, 36872,
    108365, 143579, 36945, 169448, 67394, 143767, 43120, 123446, 173307, 173324, 132128, 72170,
    112710, 173338, 104498, 173347, 173360, 168613, 173388, 173394, 100262, 173411, 57225, 170008,
    132639, 166420, 173433, 173454, 173469, 98689, 173481, 105140, 173491, 173519, 76246, 173531,
    173540, 173560, 173577, 98906, 173590, 173607, 173625, 38304, 173633, 50211, 124795, 173650]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [33532, 30866, 44182, 38484, 100711, 22373, 16954, 63924, 31888, 173666, 64000, 44306, 260,
    22710, 167808, 17234, 64016, 64978, 40418, 91504, 163985, 145443, 167789, 17151, 31468, 59362,
    24196, 137796, 78726, 70628, 120846, 1788, 31887, 173681, 7776, 70738, 173710, 59756, 173718,
    173732, 173745, 92259, 19513, 20471, 167249, 71104, 28626, 1187, 33750, 1048, 65318, 100148,
    44970, 86068, 10859, 1975, 100441, 2838, 77067, 42601, 45419, 41253, 167924, 51801, 164486,
    86324, 173761, 173779, 66954, 53841, 136920, 107816, 52291, 165002, 164879, 73457, 20903,
    98464, 173799, 173819, 168601, 173829, 173842, 27625, 133013, 151459, 173857, 49655, 173876,
    173892, 137610, 173914, 173924, 64918]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 167713, 33532, 30866, 100711, 22373, 80694, 64052, 44262, 28388, 72847, 50833, 43920,
    31202, 44439, 167733, 17165, 173951, 78726, 70628, 173967, 72673, 25606, 151012, 50963, 68834,
    992, 173969, 31887, 173681, 44451, 59217, 59633, 59987, 173997, 125118, 98156, 44927, 96213,
    25703, 29594, 23012, 53841, 52291, 72436, 38902, 17948, 89714, 91891, 1975, 174001, 41253,
    160380, 97598, 97941, 105852, 89776, 45527, 173761, 173779, 96480, 150356, 174019, 77311,
    118502, 78098, 61153, 174045, 174055, 120082, 46245, 47134, 174076, 86570, 115594, 125349,
    96864, 71287, 174084, 11426, 26832, 11448, 168876, 14119, 174110, 98464, 174124, 143854,
    168770, 174133, 174144, 173842, 174174, 174188, 133013, 102046, 174199, 87127, 49655, 174213,
    89068, 174229]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 30866, 38484, 44182, 100711, 22373, 149829, 31888, 163985, 173666, 167789, 64000, 64016,
    79703, 22710, 112835, 91504, 31202, 173951, 59362, 77124, 25606, 151012, 137796, 70628, 84497,
    86068, 174253, 173681, 29594, 59756, 44451, 44970, 50863, 96213, 137757, 128838, 60906,
    173732, 160376, 174258, 167204, 167249, 70738, 1187, 1048, 65318, 17783, 164212, 25214,
    174280, 89714, 9138, 174293, 77067, 174001, 42601, 174310, 41253, 86523, 173745, 173779,
    96480, 118502, 174045, 72516, 120082, 53841, 174084, 165002, 110711, 98464, 48474, 173819,
    153396, 174133, 173829, 153698, 173857, 49655, 137610, 174331, 173914, 174338]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [167713, 33532, 44182, 38484, 22373, 100711, 70615, 173666, 145443, 31888, 17151, 44306, 17234,
    31817, 260, 99313, 40428, 43920, 17165, 31468, 29478, 25606, 151012, 24196, 78726, 18307,
    33750, 31887, 73039, 23012, 173710, 59217, 1048, 72925, 25703, 8319, 173718, 68612, 138536,
    97594, 92320, 17062, 167249, 7776, 1187, 100148, 44970, 60262, 38725, 45068, 120650, 17948,
    52436, 10859, 91891, 1975, 26512, 51801, 8887, 34777, 92259, 173761, 150356, 77311, 78098,
    86570, 136920, 52291, 96864, 40118, 14119, 173799, 143856, 173842, 174361, 174376, 174390,
    27625, 133013, 151459, 173876, 173892, 161893, 124460]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [31757, 47, 167713, 6849, 16867, 33532, 30866, 25137, 6931, 64955, 40761, 77949, 6959, 80702,
    64060, 135888, 22450, 95940, 140246, 173967, 72673, 44262, 28388, 17008, 434, 44521, 96071,
    172746, 68340, 72847, 50833, 164055, 59625, 174409, 154619, 33659, 174425, 72409, 34011,
    129388, 168402, 50435, 44401, 141750, 29524, 137761, 25606, 95855, 151012, 29594, 23012,
    31275, 41113, 164191, 120841, 1787, 8445, 136266, 920, 50963, 173969, 18245, 25399, 136735,
    34572, 24535, 98173, 18920, 33685, 66030, 174442, 31887, 173681, 174460, 129614, 174479,
    76973, 40543, 174493, 17783, 173997, 125118, 98156, 44927, 38725, 81662, 96213, 25703, 7996,
    137480, 87722, 174505, 174517, 86658, 172939, 20078, 174531, 174551, 89915, 174572, 154720,
    154761, 52753, 81948, 10318, 65947, 118265, 1048, 44970, 119683, 7474, 7664, 7217, 129362,
    1168, 17948, 89714, 168456, 33729, 113374, 66706, 19054, 65396, 172859, 78842, 45312, 9699,
    174586, 121226, 125472, 127808, 141366, 174599, 101996, 52051, 18570, 174608, 127206, 172908,
    25657, 45832, 174626, 68120, 174654, 105896, 46561, 73810, 45908, 163737, 138375, 45988,
    24646, 146693, 121927, 174668, 105842, 121943, 23438, 19253, 174684, 172821, 89776, 73538,
    113643, 134399, 129937, 167991, 174019, 174689, 138171, 82281, 61153, 46931, 86717, 129685,
    105913, 32563, 174055, 121449, 120086, 174710, 47134, 86570, 54453, 10195, 117900, 125349,
    96868, 9531, 113444, 174084, 26832, 142177, 11959, 173182, 131113, 139072, 174730, 139126,
    30340, 174742, 174752, 119601, 67394, 168876, 14119, 174773, 67421, 143854, 174791, 174814,
    132168, 72170, 174824, 174840, 174851, 5954, 168770, 173388, 174133, 174879, 118183, 174188,
    133013, 49475, 102046, 95224, 76181, 87127, 49655, 15857, 174887, 89068, 174229, 174906,
    174919, 174939, 174945, 67809, 38037, 174969, 174991, 175007]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [59102, 44108, 44451, 59217, 17165, 173951, 91738, 59716, 100711, 22373, 141092, 137402, 167204,
    17062, 45122, 91648, 7886, 25504, 68834, 992, 112381, 102187, 1273, 125167, 175017, 175035,
    175042, 175056, 19833, 19851, 134505, 146715, 92320, 174258, 134717, 157455, 173469, 175080,
    175093, 154332, 173519, 175114, 83783, 15934]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [12, 59102, 44108, 44461, 59217, 17165, 173951, 79703, 31817, 140329, 44711, 175120, 64498]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [14, 59102, 22373, 44451, 59231, 79703, 173951, 70628, 91518, 91738, 137402, 63969, 84497, 7886,
    38636, 60257, 50863, 26477, 175056, 9775, 175141, 84917, 157455, 120023, 107817, 160476,
    66242, 173110, 135927, 165048, 13696, 175156, 175172, 56283, 165828, 175195]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [12, 44108, 100711, 44461, 59217, 31817, 17165, 78728, 40428, 59716, 141092, 7043, 18307, 25504,
    72925, 168814, 164211, 175042, 26477, 9775, 134717, 140457, 175207, 172951, 42494, 66955,
    24693, 3316, 10176, 128810, 175228, 175242, 41706, 43205, 117273, 166294]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [31757, 47, 6849, 16867, 30866, 22373, 59191, 16905, 172722, 44451, 77949, 6959, 167204, 40761,
    64000, 167733, 68818, 17100, 80694, 31202, 91518, 167835, 173951, 79703, 434, 7320, 50789,
    112835, 17382, 175251, 50833, 137402, 44262, 70600, 28388, 95940, 172746, 140246, 61292,
    118698, 137686, 59842, 155325, 782, 813, 172781, 174253, 18291, 29540, 8255, 72409, 70628,
    68834, 84497, 173997, 18368, 7996, 154619, 29594, 31275, 65947, 118265, 50963, 18245, 38636,
    136735, 91648, 91738, 25606, 102197, 151012, 174425, 51231, 129614, 164000, 59362, 164191,
    1165, 25399, 102187, 175276, 129388, 137757, 95855, 128607, 86068, 129339, 136266, 125118,
    50863, 59651, 96213, 18920, 129362, 51452, 173681, 69131, 77067, 52051, 138056, 19851, 89776,
    35706, 100203, 70333, 1048, 17783, 119683, 44988, 7474, 174442, 25214, 17948, 168456, 113374,
    175042, 172859, 134226, 9699, 174001, 38967, 42601, 175056, 45832, 45908, 45988, 23378,
    173745, 164592, 172821, 172842, 174258, 172939, 9907, 167989, 138171, 136628, 154720, 174045,
    154761, 52753, 121449, 53841, 46245, 47134, 174076, 69592, 121488, 164964, 99050, 158942,
    160476, 61182, 174084, 35242, 44946, 44970, 34572, 98156, 89714, 19054, 175293, 141366,
    107940, 174599, 2891, 77031, 68096, 134255, 127204, 172908, 172913, 105896, 46561, 121297,
    45942, 160376, 146693, 97598, 174684, 173779, 102519, 174689, 84917, 118502, 117767, 157455,
    61153, 46931, 86717, 152034, 141338, 73933, 72516, 120086, 174710, 175297, 109356, 54453,
    9496, 10195, 3857, 175325, 26813, 175335, 125349, 66242, 173110, 135927, 90033, 165048, 11743,
    122177, 2583, 155429, 121684, 145524, 175349, 175362, 47796, 174730, 174752, 119601, 93747,
    27396, 175377, 143579, 143610, 36945, 175406, 169446, 67394, 168876, 116756, 56283, 174110,
    165828, 111157, 173324, 153396, 41634, 174824, 173338, 37434, 174133, 118183, 173394, 174184,
    175409, 118201, 132852, 154986, 175432, 175453, 133013, 135615, 175465, 49475, 102046, 135619,
    87127, 173491, 173519, 49655, 175472, 15900, 175489, 175509, 174229, 105292, 173540, 174939,
    173577, 21804, 98906, 133996, 126756, 175535, 175541, 50234, 173650]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [50417, 7010, 149829, 22813, 173664, 43920, 146629, 163928, 22298, 64016, 64955, 30923, 63859,
    91581, 25194, 44726, 127106, 25504, 417, 45040, 77124, 7886, 44711, 86523, 63969, 167249,
    60257, 98129, 137838, 39023, 134675, 175567, 112510, 172963, 41579, 4116, 59337, 50954, 8445,
    164025, 172801, 28626, 70738, 50722, 164132, 164212, 81662, 68004, 45306, 128838, 175575,
    174310, 167924, 175586, 134309, 134505, 102305, 40679, 70387, 175608, 136886, 53773, 106062,
    3782, 52911, 172988, 9531, 29735, 85772, 81289, 35727, 13696, 175620, 36872, 110697, 175634,
    175660, 72027, 175156, 175172, 146025, 175666, 155588, 173829, 128427, 139823, 124168, 37851,
    154444, 16329, 175694, 85657, 50195]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [14, 59102, 167713, 64060, 30923, 22298, 50435, 63859, 64978, 31887, 7886, 63969, 137761,
    120841, 50954, 141750, 60257, 24535, 81662, 25703, 128838, 65396, 121226, 26477, 101996,
    115252, 46816, 174531, 120023, 89915, 31319, 107817, 2470, 54001, 131113, 13696, 175156,
    175172, 67421, 175195, 153529, 132168]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [14, 126884, 50417, 22298, 22813, 30923, 64060, 25194, 91584, 79456, 127106, 64016, 44726,
    135881, 63859, 44711, 63969, 64978, 120841, 167249, 60257, 137838, 33767, 77124, 50954,
    172801, 28626, 70738, 34537, 45040, 141750, 24535, 164132, 164212, 68004, 66030, 60874, 45306,
    128838, 175577, 121226, 146816, 174310, 2977, 167924, 46816, 175612, 78086, 136886, 41457,
    3782, 172988, 2470, 175710, 35727, 24824, 4116, 110697, 175634, 175660, 72027, 175156, 175195,
    5855, 5876, 175666, 111389, 175723, 57515, 175728, 175759, 132924, 37851]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [167713, 64060, 25137, 72673, 79457, 68340, 78911, 59217, 72847, 43920, 50435, 137838, 164055,
    7886, 174409, 64955, 137761, 31887, 44693, 34011, 120841, 173969, 60257, 24535, 98173, 66030,
    25703, 25504, 33729, 45306, 134505, 78098, 172963, 40543, 174493, 44927, 45068, 81662, 1168,
    168402, 65396, 78842, 91977, 157269, 121226, 162948, 92259, 175765, 105842, 40679, 31319,
    99569, 3782, 86570, 117900, 172988, 52995, 96864, 9531, 26832, 13696, 36872, 175788, 14119,
    168770, 57703, 95224, 154332, 141641, 175114, 89068]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [31757, 167713, 6849, 16867, 33532, 100711, 95813, 38519, 22688, 59217, 6959, 77949, 17062,
    64955, 44306, 44439, 40524, 38546, 64052, 43920, 40428, 17165, 59337, 31817, 17008, 22874,
    59511, 99313, 151796, 72847, 50765, 141092, 30922, 44262, 28388, 140246, 68340, 95940, 27982,
    175800, 28488, 124912, 172767, 175823, 119840, 17894, 175825, 73039, 112931, 40557, 34011,
    78726, 18307, 992, 175842, 44927, 81662, 174409, 23012, 41113, 65947, 118265, 173969, 25399,
    45122, 168814, 98173, 25606, 59716, 151012, 172793, 33659, 128765, 174460, 41042, 31468,
    64271, 8445, 18245, 990, 1273, 137761, 168402, 8319, 175869, 33750, 72925, 920, 149929, 98156,
    7664, 174442, 25703, 137809, 31887, 41038, 24341, 33729, 24586, 51801, 134505, 105852, 12020,
    93365, 44970, 91647, 25566, 38725, 45068, 18920, 7217, 1168, 89714, 10859, 10885, 91891,
    175042, 78842, 141366, 101996, 18570, 175056, 25657, 32124, 46561, 19792, 24646, 92259,
    164578, 121943, 92320, 30008, 98778, 86658, 172939, 77311, 174531, 129685, 175873, 154761,
    105913, 108972, 42494, 86570, 52291, 9529, 71287, 118742, 11426, 26832, 67030, 173128, 175890,
    52332, 11652, 23168, 1048, 125118, 66030, 17948, 127538, 19054, 65396, 175293, 9699, 174586,
    172867, 175908, 175923, 134255, 172908, 79942, 134309, 45908, 79797, 163737, 160380, 138375,
    97594, 173761, 73538, 46757, 134717, 150356, 134399, 129937, 61096, 175936, 174019, 80965,
    172951, 32563, 174055, 24693, 3316, 10176, 82383, 128810, 53983, 96868, 40118, 61811, 113444,
    69330, 142177, 11959, 125747, 125770, 82437, 61983, 173199, 73663, 100865, 10489, 175963,
    175978, 121083, 74346, 175996, 110380, 174730, 176004, 173268, 14119, 174773, 43120, 143850,
    169991, 176019, 165910, 176042, 176063, 176072, 174824, 112712, 174851, 5954, 168770, 173388,
    49046, 174144, 43205, 166294, 119165, 97210, 57151, 157056, 176088, 57225, 170008, 132639,
    124007, 173454, 174390, 133013, 173469, 98689, 176110, 156188, 176126, 87127, 156199, 176131,
    49655, 15857, 176155, 141645, 176161, 89068, 174229, 173540, 38037, 98906, 173607, 176190,
    141070, 176198, 176216, 38304, 176231, 38349]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [168387, 70656, 70615, 43439, 31890, 31202, 33623, 72730, 29352, 17234, 40761, 70601, 146641,
    72751, 40872, 8164, 59488, 7886, 176243, 31346, 29478, 140329, 25504, 34777, 7043, 1187,
    164211, 65180, 73107, 167949, 101713, 79965, 86652, 172993, 109461, 176266, 167835, 164191,
    38568, 1083, 7776, 71104, 22835, 45088, 60262, 19590, 7206, 7996, 52436, 2838, 114352, 77031,
    113352, 68612, 125285, 19851, 151529, 96163, 78959, 52628, 176273, 26762, 106062, 121449,
    172988, 30132, 3997, 165065, 173202, 70455, 176297, 176316, 13786, 173799, 176329, 65693,
    176345, 37290, 175230, 111366, 175242, 41706, 176363, 68519, 100262, 94748, 176373, 6370,
    49831, 145154, 176388, 156267, 126641]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [12, 44108, 47, 80702, 70601, 29352, 167808, 146641, 44401, 25504, 173681, 7043, 95855, 38568,
    1787, 29524, 164211, 96213, 33685, 7996, 113374, 34714, 127206, 68612, 68120, 9775, 174517,
    140457, 176409, 35458, 52753, 20228, 66955, 32595, 176423, 174742, 174791, 175230, 175242,
    41706, 117273, 174879]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47, 80702, 6931, 173967, 59603, 172746, 167297, 44451, 50833, 31202, 44401, 65180, 59625,
    25504, 154619, 40761, 60091, 173681, 95855, 72409, 1787, 50963, 136735, 34572, 164211, 96213,
    33685, 7886, 113352, 52051, 19851, 96480, 172993, 40543, 174493, 173997, 7474, 7996, 25214,
    129388, 127206, 176443, 45832, 68120, 125131, 138086, 173745, 51575, 151529, 89776, 176409,
    99569, 106062, 121449, 120082, 47134, 52995, 30132, 174084, 173182, 168876, 175230, 174133,
    100262, 176450, 135611, 175080, 102046, 144869, 15934, 174906]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 135850, 168387, 29352, 43439, 70601, 80702, 40872, 100370, 59602, 59488, 17234, 8164,
    29367, 146641, 140329, 7043, 167808, 1787, 1187, 164211, 29478, 96117, 65180, 38568, 7776,
    71104, 22835, 60262, 29524, 31346, 112347, 34572, 19590, 7206, 33685, 45635, 52436, 2838,
    113352, 32440, 68612, 125285, 68120, 176466, 52628, 35458, 86724, 26766, 20228, 106062, 53932,
    109411, 30132, 176266, 176486, 176297, 176316, 176506, 176513, 176531, 176553, 163198, 176565,
    176589, 176345, 165982, 41706, 117273, 68519, 94748, 176373, 6370]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [47, 6849, 30866, 29135, 22373, 72637, 115032, 28891, 77913, 149829, 59191, 137402, 64000,
    167690, 108754, 188, 79690, 163985, 146629, 167204, 77949, 7010, 127106, 17288, 59337, 91504,
    167733, 24044, 22580, 25194, 44357, 167835, 64016, 64978, 164000, 17315, 168882, 25165,
    172722, 31240, 70628, 40939, 70646, 112835, 28526, 146666, 170041, 172801, 66281, 899, 84474,
    167759, 168909, 65318, 59651, 155325, 176607, 44970, 164267, 164191, 150470, 51311, 102203,
    176623, 170127, 813, 86226, 42088, 156600, 147563, 128614, 129388, 31949, 2682, 86068, 50722,
    45157, 28664, 84828, 41222, 24330, 164212, 129362, 77124, 176631, 100968, 89714, 7943, 95981,
    167249, 34537, 1318, 68004, 25911, 7996, 134161, 91771, 69131, 25523, 50963, 28626, 164132,
    44988, 7206, 34572, 170160, 8255, 34425, 118265, 164025, 38636, 119683, 95895, 70738, 18205,
    78885, 38745, 125447, 155463, 170369, 176641, 1469, 164406, 102690, 1946, 2046, 121845,
    174597, 79771, 51562, 136619, 32404, 174001, 113352, 173732, 167924, 26507, 170334, 46561,
    26025, 159005, 102305, 176657, 19253, 9296, 70883, 174258, 173779, 64473, 167989, 70387,
    175297, 29723, 74300, 176676, 2583, 26985, 71355, 109195, 86506, 8496, 60393, 176700, 42432,
    29958, 8763, 19029, 121183, 175575, 77067, 121257, 25783, 176712, 97985, 129523, 42601, 66775,
    155337, 172913, 61022, 168945, 45908, 173745, 173054, 151872, 172842, 53583, 173067, 176725,
    71486, 29824, 47376, 113406, 69302, 41432, 80043, 52735, 112510, 154761, 52773, 174054, 41457,
    66488, 120082, 52842, 46245, 168003, 11300, 99050, 66193, 157356, 109019, 176746, 172988,
    66242, 173110, 68662, 10367, 97690, 64586, 71331, 82572, 169075, 142260, 138606, 40814,
    176758, 44067, 53462, 35727, 100203, 47686, 176771, 149936, 19054, 175293, 176793, 113614,
    176812, 43545, 176828, 147886, 150543, 19708, 127204, 23438, 32165, 176833, 129925, 176853,
    167972, 26147, 11119, 120023, 136628, 107962, 46931, 101205, 174045, 176870, 102836, 26751,
    82345, 100487, 20248, 81932, 121451, 168061, 3782, 53860, 176888, 26813, 175335, 160476,
    168730, 61182, 42767, 130235, 165002, 175710, 43737, 146934, 87993, 145615, 82557, 29751,
    66612, 138299, 176897, 35706, 176924, 142343, 61472, 125285, 18589, 9837, 77271, 130007,
    84917, 109270, 47488, 136886, 52995, 24442, 176932, 20513, 165116, 176952, 176975, 176981,
    12333, 152257, 176992, 147475, 109668, 62270, 64628, 35968, 177014, 170946, 177028, 177052,
    170988, 148105, 4366, 165208, 177069, 177074, 177090, 130668, 177117, 177131, 130719, 177150,
    177165, 90243, 177172, 72566, 177191, 12854, 177201, 27197, 168139, 177225, 27210, 177247,
    177259, 177275, 130849, 157777, 151562, 177283, 177304, 177324, 150184, 177335, 88852, 90460,
    177349, 36663, 64713, 70503, 177371, 146482, 177390, 47735, 99781, 13621, 103756, 168148,
    177401, 168504, 98405, 118896, 171373, 137062, 174730, 113996, 55751, 165693, 173294, 177413,
    177435, 110697, 171487, 177443, 177465, 175634, 110711, 168514, 110740, 169446, 160976,
    177477, 177492, 177516, 56241, 171547, 122878, 168569, 135372, 110959, 168755, 5522, 177521,
    177542, 177552, 171665, 177578, 75437, 156921, 48586, 177589, 131853, 131865, 150641, 177605,
    154859, 62821, 177631, 177633, 80415, 177660, 177666, 177692, 177698, 146091, 177724, 177729,
    151415, 177755, 177764, 177788, 94456, 132128, 155588, 171830, 177794, 112710, 173338, 177809,
    177831, 148659, 169210, 15064, 177850, 168613, 166241, 177868, 129138]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [173394, 98558, 168797, 177875, 31618, 156125, 6518, 177888, 57479, 124108, 146178, 118201,
    49194, 15475, 63386, 177913, 6633, 175432, 172185, 97264, 43347, 106403, 177931, 76071,
    168250, 27743, 177937, 85369, 154256, 88925, 133051, 102046, 177955, 49526, 177969, 177994,
    178008, 172272, 178029, 178034, 178059, 178076, 178087, 178101, 49774, 178125, 33380, 140116,
    105400, 95357, 67783, 105409, 111914, 135759, 154444, 173577, 101908, 33416, 161875, 68589,
    16283, 172484, 178143, 178146, 178172, 178190, 38104, 178197, 178220, 173914, 95630, 95639,
    169881, 175694, 90845, 58930, 178237, 158414, 126756, 85657, 178253, 178257, 175535, 178279,
    124795, 16775]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [23969, 22283, 59125, 44123, 67, 63766, 25025, 33551, 39839, 24059, 169383, 63990, 38484,
    178294, 165, 40510, 28553, 95813, 168364, 124862, 67973, 95836, 28413, 31198, 50417, 70600,
    137416, 59488, 44423, 260, 169343, 68329, 25566, 28652, 163928, 50789, 141680, 24091, 127156,
    72730, 28686, 167865, 84501, 41145, 25382, 19590, 59832, 91584, 168928, 18091, 146912, 51343,
    1187, 50602, 136058, 172781, 90723, 44827, 1083, 164201, 50653, 164060, 164230, 51167, 17086,
    129339, 141757, 17830, 22983, 86041, 71104, 65042, 164246, 79757, 81722, 60939, 167762, 86521,
    18900, 1788, 79718, 18334, 91859, 81461, 84615, 66028, 84625, 163288, 121759, 26411, 178309,
    78353, 127770, 164329, 151591, 91925, 45293, 178333, 164703, 145547, 73523, 169005, 19792,
    39023, 81610, 84848, 61056, 30993, 80059, 44026, 68086, 8445, 178344, 178365, 168965, 169416,
    85690, 45635, 175908, 151913, 141859, 169067, 45419, 66766, 150939, 175586, 168980, 42241,
    134505, 53635, 61579, 138455, 109253, 106695, 178368, 46233, 42503, 41298, 79066, 164983,
    32610, 29001, 169026, 26950, 73457, 29735, 65593, 119947, 60063, 45213, 178392, 65917, 102685,
    91954, 128838, 70848, 121832, 119887, 134481, 178413, 114460, 77031, 38799, 45988, 84684,
    38841, 45559, 10917, 115484, 178428, 99566, 134716, 29820, 178440, 53725, 157455, 178463,
    89904, 89933, 66458, 134743, 64250, 163406, 53802, 66954, 81948, 53896, 52858, 112520, 10224,
    159029, 147967, 19407, 18665, 178467, 173128, 70418, 163428, 122055, 47178, 10685, 4051,
    82584, 127466, 157395, 178492, 178508, 178516, 150391, 178539, 178552, 178569, 169436, 169345,
    169135, 165264, 163470, 165309, 178588, 129016, 160588, 178599, 178608, 178634, 149493,
    169194, 128682, 62586, 178647, 178656, 116518, 178677, 178703, 178705, 178729, 143534, 158725,
    21067, 178746, 56067, 178762, 178782, 178784, 119534, 123536, 178804, 178823, 149575, 178839,
    56805, 178852, 178875, 178894, 178910, 178924, 168773, 117288, 178929, 169277, 49250, 37851,
    178958, 57610, 15644, 87054, 146896, 135707, 156238, 178968, 145064, 158291, 168296, 178976,
    179006, 40741, 179021, 68592, 151493, 89652]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [26, 59102, 44107, 6846, 59148, 118223, 167136, 27951, 163968, 59384, 145443, 451, 29190,
    127135, 164032, 179038, 64283, 17991, 50894, 81440, 50682, 72673, 164442, 62093, 97959, 22351,
    45040, 45232, 141205, 169406, 179052, 164341, 130167, 46515, 91026, 146449, 12487, 62525,
    169171, 179061, 153482]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [179081, 59109, 44432, 22351, 72409, 417, 135881, 44326, 16905, 68797, 102093, 17100, 30923,
    173943, 179093, 80722, 25448, 81491, 179108, 84332, 179132, 17050, 64283, 81377, 100399,
    51126, 44800, 18138, 95940, 120846, 38597, 40333, 91648, 1288, 179137, 86002, 50833, 25504,
    179161, 170062, 970, 136266, 50863, 50864, 25214, 25269, 71019, 179168, 179189, 59842, 170138,
    1561, 168456, 68096, 136085, 40678, 179201, 53667, 28569, 45040, 17785, 17991, 61292, 18368,
    179218, 712, 43939, 170181, 84667, 117624, 162341, 66335, 92230, 164442, 45860, 160338, 46646,
    179245, 138424, 102800, 179259, 164786, 120439, 72516, 52957, 35087, 3924, 179277, 122132,
    145524, 91370, 122245, 179281, 179298, 179325, 169944, 179341, 144233, 27498, 171849, 171932,
    179346, 124279]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [59102, 44107, 179081, 6846, 118223, 173943, 127365, 27951, 167136, 135881, 30923, 417, 16905,
    451, 29190, 179093, 59842, 179108, 51126, 179132, 163968, 17062, 71019, 100399, 95940, 60741,
    120846, 38597, 170062, 40333, 68431, 64283, 81440, 179218, 136085, 33778, 53667, 67985, 29580,
    45040, 17991, 50864, 61292, 25448, 169406, 170181, 84387, 1561, 142090, 130167, 145565, 8597,
    156620, 179374, 54343, 138424, 106782, 179259, 54215, 145524, 91370, 179281, 179386, 179403,
    116529, 48779, 171849, 72326, 154253]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26, 118223, 50275, 24013, 16905, 167136, 163968, 135881, 44291, 27951, 179038, 145443, 44326,
    417, 22669, 16971, 22710, 72397, 59842, 86002, 451, 120846, 64283, 8396, 25448, 50682, 81377,
    119837, 100399, 170138, 22351, 970, 45040, 45232, 712, 43939, 169406, 170181, 51495, 108920,
    164341, 130167, 164442, 68096, 164536, 60982, 73341, 179259, 157318, 164786, 42268, 10195,
    52957, 54215, 118343, 145524, 91026, 136996, 13503, 179341, 165752, 166239, 72326, 95556,
    179423]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [31759, 16825, 22228, 169383, 40761, 44164, 141093, 22298, 33558, 173664, 44351, 50417, 68329,
    16997, 16905, 135881, 16892, 95940, 417, 78558, 44451, 80694, 22669, 68818, 17050, 30923,
    29580, 44479, 63859, 173951, 17100, 72409, 141688, 175251, 100399, 91584, 100759, 7320, 50789,
    172781, 31275, 28553, 163928, 72730, 50833, 173681, 702, 170130, 70600, 65947, 91648, 164097,
    91581, 40488, 18291, 146806, 119010, 25606, 114926, 33614, 7620, 50863, 164094, 44648, 65899,
    95855, 59891, 151012, 156433, 170181, 128607, 134679, 50954, 45262, 61292, 1288, 170153,
    178392, 81319, 79613, 40333, 1165, 84497, 970, 41145, 136266, 64283, 136735, 174442, 1137,
    28183, 168456, 167904, 128838, 39023, 164592, 175567, 137482, 170359, 19859, 69615, 38713,
    22822, 68834, 70333, 129339, 45040, 17783, 60257, 18334, 1066, 170078, 18368, 25214, 137757,
    179426, 43618, 60874, 45306, 162341, 134226, 73178, 107940, 92230, 77031, 2217, 52051, 68096,
    115243, 65233, 179161, 86523, 84684, 172821, 89776, 179453, 73538, 170728, 179456, 30993,
    174697, 138175, 147788, 154749, 69560, 69583, 164620, 43682, 90033, 174084, 173227, 112576,
    121684, 35242, 981, 59832, 60300, 25452, 66028, 18138, 96242, 9094, 45635, 107207, 170281,
    179473, 121241, 151917, 141859, 35314, 100835, 80856, 112879, 174310, 179494, 175586, 45988,
    19851, 121943, 179509, 92566, 45559, 19926, 87790, 11820, 26122, 141400, 86608, 170750,
    172939, 10968, 46874, 53725, 157455, 106695, 35413, 179259, 154720, 86717, 82334, 179527,
    53834, 72516, 53841, 174710, 79066, 115560, 179544, 121488, 9496, 10195, 118529, 19360, 3480,
    173199, 117907, 179552, 93313, 170560, 12069, 20445, 175349, 175362, 71710, 157516, 47796,
    179571, 179589, 48158, 158725, 158751, 179341, 56067, 171505, 175406, 72027, 175156, 67394,
    5411, 146013, 143833, 43120, 146023, 165828, 111181, 179607, 178839, 155197, 156954, 166154,
    174824, 178910, 156511, 100022, 179629, 174133, 123677, 166268, 97179, 171932, 175409, 6650,
    49250, 179639, 179650, 179669, 37851, 172247, 179695, 174213, 15900, 15908, 173540, 179346,
    172418, 23877, 89216, 95518, 58326, 179710, 50195, 50234, 42296]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [33551, 63766, 22351, 38484, 126884, 63787, 64962, 59488, 165, 44432, 44423, 167789, 28051,
    25504, 16971, 170023, 102093, 179189, 84332, 124910, 67973, 175276, 137876, 68797, 170062,
    44827, 81479, 73523, 138058, 179713, 42241, 172963, 35849, 31198, 79718, 50533, 19590, 98972,
    90723, 70848, 140348, 119887, 179735, 60939, 145547, 120968, 168040, 81610, 68855, 61064,
    98778, 178440, 115680, 66863, 89904, 179749, 9486, 44026, 41491, 92479, 179762, 107816, 52986,
    19407, 29001, 11424, 101846, 29735, 68197, 61255, 130149, 169944, 93751, 21067, 103929,
    149575, 80355, 179783, 62962, 37432, 168773, 132359, 153702]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [14, 33533, 24013, 126884, 63766, 22351, 44219, 28051, 60126, 50381, 25504, 63969, 31202, 44262,
    16971, 22813, 33640, 102187, 17382, 65024, 59362, 18245, 84596, 81477, 138056, 121297, 120841,
    44827, 59633, 44946, 173997, 175276, 33767, 113374, 179805, 121207, 52045, 134255, 115680,
    154695, 54360, 78086, 10038, 170576, 53983, 34890, 125349, 42050, 24824, 179815, 179830,
    171566, 111157, 80355, 117133, 179783, 57515, 175759]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [14, 33533, 22640, 63787, 126884, 22351, 63828, 31202, 33551, 50381, 150461, 25504, 44423,
    102093, 22813, 98156, 179851, 99005, 179862, 33640, 138056, 134424, 79718, 44827, 17991,
    102187, 19590, 98972, 18920, 175276, 33767, 113374, 70848, 140348, 179735, 60939, 145547,
    150556, 179875, 115680, 66859, 154695, 78086, 89904, 92445, 9486, 44026, 92479, 107816, 35087,
    11424, 35849, 130149, 160792, 143243, 117133, 179783, 179896, 153702, 179917]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [24013, 22351, 38484, 63766, 59488, 44217, 50381, 22813, 44262, 167789, 28051, 31202, 173997,
    25504, 16971, 170023, 102187, 81477, 67973, 179189, 65024, 30945, 91859, 98156, 98129, 175276,
    137686, 172859, 9699, 138056, 121297, 172963, 35849, 100161, 79718, 1048, 81461, 19590,
    128624, 17382, 51452, 90723, 113374, 121203, 60939, 134255, 168040, 134505, 61064, 170576,
    35527, 52986, 9531, 11368, 18665, 11424, 101846, 29735, 42050, 93751, 143579, 68290, 165796,
    131477, 94240, 149575, 80355, 62962, 37432, 49102, 153702, 87127, 172389, 179934, 154561]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [59102, 179081, 59109, 44123, 33551, 65808, 30923, 64962, 16905, 22298, 141093, 126884, 38484,
    68329, 417, 124862, 70600, 31275, 173943, 169383, 135881, 40761, 63787, 22669, 16893, 31198,
    165, 44423, 95940, 137416, 81319, 59488, 50417, 44461, 33614, 68818, 102093, 31202, 17050,
    179945, 80722, 167865, 179137, 141688, 50833, 136058, 18091, 150461, 179093, 72730, 86002,
    70337, 179218, 99005, 63887, 50789, 50602, 51126, 44800, 59872, 141266, 28553, 702, 179108,
    40923, 91584, 40488, 170062, 71019, 44648, 179132, 25606, 18138, 24059, 19590, 7501, 79757,
    179955, 29580, 60741, 51343, 38597, 40333, 70333, 84596, 7474, 119010, 170181, 90723, 84387,
    134679, 95883, 44827, 84497, 136266, 141757, 64283, 17991, 91648, 33767, 59891, 178392,
    168456, 39023, 79612, 38713, 79718, 129339, 45040, 17785, 981, 59832, 1288, 127156, 78353,
    119213, 164296, 1561, 179426, 45635, 128836, 151913, 52051, 68096, 66766, 150939, 136085,
    138058, 179161, 84684, 61049, 156620, 101648, 179374, 134716, 178440, 35087, 90033, 35849,
    68086, 25382, 7801, 18334, 25566, 45184, 50863, 84623, 61292, 65180, 178344, 25214, 1137,
    77151, 8686, 18473, 169416, 78407, 117807, 164329, 179980, 81722, 117624, 91925, 70848,
    140348, 162341, 119887, 35250, 179473, 121241, 179735, 53491, 60939, 145547, 140428, 120968,
    175586, 160338, 42241, 86523, 19851, 81610, 8597, 46646, 84848, 61056, 40678, 134512, 61086,
    118470, 178428, 150367, 29820, 115680, 66863, 138424, 106782, 53667, 165012, 118502, 178463,
    89904, 106695, 52240, 89933, 154720, 179749, 134743, 147778, 69562, 69583, 179985, 179762,
    107816, 98810, 29001, 3924, 11424, 101846, 180013, 179277, 44056, 61255, 173227, 20445,
    102975, 109550, 175362, 130149, 119947, 91364, 122245, 117956, 180022, 170828, 12428, 180035,
    168492, 135030, 179281, 180052, 178552, 178677, 175156, 37012, 173798, 180075, 178782, 99993,
    123536, 56616, 144233, 179607, 149575, 178839, 179896, 178910, 156511, 113784, 179917, 49250,
    179650, 37851, 15644, 87054, 174213, 180091]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [59125, 22283, 67, 63990, 6846, 50381, 25105, 95836, 40510, 22478, 76849, 40909, 28413, 127365,
    180100, 169406, 17086, 68431, 17830, 98778, 157455, 22695, 18900, 8445, 50653, 511, 96018,
    101631, 87732, 31686, 1489, 180127, 24384, 150556, 168988, 19792, 66420, 33778, 175943, 26708,
    180136, 163428, 29735, 35737, 126931, 178823, 56805, 104543, 180148]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [14, 31759, 22228, 63828, 100759, 50381, 72409, 65899, 95855, 170130, 44262, 33640, 45262, 7320,
    78558, 63859, 17100, 81491, 180168, 113374, 134424, 970, 41145, 136735, 115176, 26447, 92230,
    150556, 179875, 19926, 66420, 179456, 154695, 179209, 157455, 53749, 154749, 175349, 5411,
    143833, 117133, 180188, 5855, 132264]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [22283, 22228, 63828, 6846, 50381, 95836, 40510, 72409, 22478, 33640, 25105, 80694, 95855,
    63859, 17100, 17086, 136735, 81491, 25269, 511, 180100, 180168, 180206, 169406, 113374,
    175567, 137482, 98778, 157455, 28413, 173664, 22695, 34119, 68834, 1027, 28622, 60257, 84625,
    101631, 87732, 180127, 96242, 43618, 101700, 26447, 24384, 150556, 168988, 73538, 19926,
    66420, 179456, 10968, 154695, 179209, 151032, 180136, 61882, 163428, 29735, 77512, 180214,
    180234, 99922, 5411, 143833, 178823, 117133, 166800]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [22283, 22228, 67, 63766, 63990, 22478, 72409, 40510, 100399, 163928, 17830, 95855, 170138,
    78558, 45262, 28413, 63859, 17100, 60063, 81491, 25269, 141239, 28686, 712, 178333, 137482,
    157455, 22695, 970, 41145, 91859, 81461, 128607, 1489, 180127, 151591, 121832, 92230, 150556,
    99566, 98778, 179456, 10968, 179209, 102800, 151032, 52986, 163428, 179552, 169026, 122055,
    77512, 142522, 67394, 143833, 165866, 178823, 80355, 180188, 179639, 57610]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [16867, 24013, 67, 22228, 63766, 22351, 39839, 24059, 16905, 38484, 16997, 44351, 68331, 50417,
    67973, 95813, 44326, 22669, 260, 16971, 44479, 17100, 59488, 170023, 17050, 167789, 33614,
    72409, 24095, 95940, 72397, 179137, 163928, 169343, 170138, 28051, 25566, 25269, 118672,
    84332, 80722, 98129, 81377, 40948, 167857, 84497, 1083, 970, 141239, 71019, 100399, 91581,
    72751, 81479, 7346, 164096, 72730, 86002, 18091, 17830, 25504, 170181, 100165, 25452, 164094,
    59842, 44508, 28183, 146806, 7620, 50533, 71104, 81461, 1288, 25214, 712, 146912, 170153,
    134679, 1788, 41145, 25382, 91859, 65180, 59891, 51670, 180245, 168456, 45262, 60300, 72478,
    59756, 168437, 164296, 81722, 8522, 167912, 164592, 138175, 99569, 168475, 11424, 35849,
    179277, 79718, 1187, 65042, 137838, 18392, 65917, 18473, 129513, 1489, 180260, 77031, 35322,
    145547, 68096, 45419, 164536, 60982, 168040, 39023, 134505, 164578, 61064, 40679, 180282,
    30993, 47421, 157455, 134567, 35413, 28209, 69583, 79066, 164620, 53888, 43682, 52911, 172963,
    32317, 52990, 9529, 29001, 18665, 101842, 169026, 96885, 73457, 61254, 173227, 169092, 175362,
    19590, 34458, 1838, 78353, 45306, 73178, 66335, 107940, 92230, 178333, 136085, 45860, 73523,
    160338, 19851, 164500, 52545, 136759, 66859, 138455, 179201, 109253, 101162, 53725, 89904,
    102800, 179259, 69227, 151223, 3335, 121480, 54453, 52858, 10195, 87934, 107816, 3909, 39116,
    173120, 11959, 170760, 172993, 173199, 52345, 11481, 12069, 10685, 29735, 108186, 4051, 54311,
    170671, 39970, 145524, 165090, 170818, 77512, 141426, 168492, 180299, 54942, 179281, 169135,
    129016, 116269, 83123, 62491, 131037, 180314, 152831, 180331, 180339, 122842, 106896, 160776,
    4996, 20884, 20903, 180357, 116518, 47796, 103781, 165668, 21067, 171505, 168164, 165752,
    180374, 180390, 165796, 43120, 158148, 165866, 180405, 174805, 56872, 150776, 37432, 166179,
    166260, 128301, 153702, 180416, 166360, 175423, 132848, 180435, 154152, 57610, 15597, 72326,
    99206, 179695, 140040, 180461, 173491, 57950, 173540, 172445, 16172, 158273, 70214, 173590,
    179423, 58495, 145434, 151493, 89652, 167100]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [26, 22283, 23969, 33551, 44123, 25025, 167136, 22710, 165, 451, 44217, 28413, 40777, 44423,
    41046, 145443, 44306, 17151, 17202, 40418, 28553, 120846, 164201, 167794, 51167, 27951,
    141680, 59813, 164060, 60939, 8445, 7776, 141757, 50863, 60328, 96071, 59868, 18098, 95855,
    91954, 42241, 42503, 23529, 91026, 164683, 127156, 22983, 90723, 86409, 180472, 164329,
    164341, 151591, 128838, 164525, 119887, 134481, 141859, 3707, 164695, 98177, 19792, 86521,
    180494, 80059, 66458, 64254, 20207, 53802, 66954, 44026, 147967, 19407, 11368, 61925, 122055,
    119947, 169345, 149493, 175156, 178894, 168196, 168773, 132359, 6679, 156238, 180503, 145064,
    158291, 166894, 180517]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [31759, 16825, 169383, 33558, 68818, 44217, 173666, 44164, 40872, 173951, 64955, 50383, 40761,
    41042, 50789, 172781, 70600, 28553, 79703, 141680, 50833, 44451, 50863, 7320, 25606, 173681,
    17202, 40333, 45040, 136266, 17382, 95855, 151012, 81319, 81329, 50954, 1165, 70333, 64283,
    17783, 18368, 174442, 79757, 128838, 162341, 141859, 60939, 52051, 1757, 170404, 20207,
    170576, 35242, 129339, 1066, 179189, 18138, 115243, 175586, 65429, 65233, 134309, 86523,
    39034, 92566, 170728, 70374, 172939, 10968, 175608, 82334, 53834, 72516, 53841, 179544, 35527,
    11368, 90033, 174084, 61964, 42050, 175349, 171395, 36872, 158725, 179341, 68290, 175156,
    67394, 171520, 143833, 146023, 111181, 166154, 156511, 49102, 97179, 171932, 6650, 49250,
    179669, 124168, 37851, 83736, 174213, 180539, 172389, 136519, 95518, 16329, 154561]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [33551, 44123, 16825, 63908, 165, 169383, 64962, 28413, 70600, 68818, 22298, 30923, 173943,
    44423, 81319, 141093, 68797, 17151, 28553, 34063, 50833, 417, 63926, 135881, 120846, 40761,
    17368, 50789, 51167, 44800, 136266, 141757, 91648, 124892, 28686, 25606, 44451, 81329, 40333,
    129339, 64283, 18368, 7320, 141680, 164060, 124910, 95855, 31198, 70333, 45040, 45184, 50863,
    61292, 79757, 121759, 180125, 84667, 128838, 60939, 52051, 42241, 179762, 44827, 59832,
    136058, 137757, 178392, 90723, 179955, 170271, 180472, 180558, 91954, 70848, 140348, 162341,
    119887, 134481, 1639, 35250, 175586, 65233, 86523, 45988, 81610, 87790, 172939, 10968, 46874,
    106695, 89933, 53802, 66954, 53834, 72516, 44026, 179544, 121502, 19407, 90033, 61925, 85090,
    61964, 159838, 82584, 178492, 74509, 142522, 169345, 4713, 180563, 180578, 122809, 180600,
    149493, 180618, 158725, 178746, 179341, 175156, 67394, 56297, 173798, 146023, 180628, 166154,
    178910, 156511, 168773, 132359, 171932, 49250, 179650, 179671, 37851, 87054, 174213, 145064,
    158291, 95518]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [23969, 16825, 25025, 63908, 44182, 28413, 169383, 44217, 44306, 40781, 167808, 22710, 67985,
    451, 64955, 63926, 145443, 40418, 40872, 7776, 6959, 50383, 41046, 17151, 17202, 40761,
    140246, 120846, 7320, 137761, 81329, 147516, 59813, 136058, 9688, 93068, 8445, 164193, 91648,
    65071, 59868, 18098, 18138, 95855, 80773, 2838, 18570, 42241, 170576, 42503, 53841, 136920,
    40333, 43509, 79757, 170271, 86409, 34952, 121779, 120371, 70848, 164525, 134481, 2259,
    134255, 19792, 70374, 172939, 52628, 115421, 150060, 20207, 53802, 66954, 2455, 164803, 72537,
    11368, 170560, 91026, 180648, 136028, 88822, 156396, 145890, 122855, 152864, 36893, 171520,
    143767, 56297, 118124, 180667, 111181, 180628, 168582, 168601, 148572, 97179, 180675, 49250,
    49655, 180693, 76216, 83736, 158290, 16329, 180517, 154561]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [167713, 33532, 16867, 100711, 39789, 72639, 25114, 28891, 77913, 70615, 95813, 141092, 44306,
    65780, 59424, 40510, 145443, 17288, 6959, 33623, 17062, 79688, 59488, 70656, 167835, 44439,
    40428, 180718, 44326, 40872, 17319, 167808, 17234, 59337, 44353, 41042, 50496, 50383, 22688,
    44282, 78726, 136281, 180724, 99313, 164032, 40948, 7515, 41147, 22835, 50545, 41012, 32019,
    8177, 100148, 137809, 172767, 44621, 7801, 1048, 8445, 29444, 175823, 78765, 164161, 59917,
    172793, 134134, 59868, 120345, 18266, 180740, 102163, 168402, 968, 33750, 45088, 125063,
    164230, 164254, 180756, 120792, 60262, 29478, 7664, 66041, 117578, 65913, 17948, 7759, 1187,
    24148, 112347, 19590, 81662, 81477, 17647, 73081, 24341, 24289, 173969, 71104, 25566, 164132,
    7206, 66030, 81042, 151691, 40557, 65947, 1083, 168814, 7217, 100165, 7776, 18895, 96059,
    180779, 168437, 125189, 170387, 10835, 34952, 180787, 134640, 45306, 91891, 173718, 180809,
    2838, 9699, 130172, 121275, 80856, 120999, 127852, 23337, 149348, 121317, 163739, 125606,
    121927, 180829, 47326, 102707, 96163, 80911, 173761, 92320, 46219, 176273, 129685, 61811,
    54025, 64542, 180842, 10489, 112423, 107385, 82073, 120392, 162331, 180850, 23281, 10859,
    160357, 19068, 172867, 169899, 141366, 2867, 180868, 180882, 142110, 92153, 45799, 45821,
    125285, 108043, 51801, 108611, 80874, 41397, 92259, 30008, 61064, 109102, 70374, 81220, 81785,
    86652, 172939, 96541, 130007, 54381, 82313, 47490, 150060, 35767, 10050, 26204, 106062,
    108984, 3316, 10176, 3821, 130296, 109411, 125348, 96864, 180906, 71287, 29876, 173128,
    103043, 142209, 159838, 101254, 157464, 114201, 54082, 93341, 100852, 54173, 73632, 19466,
    86776, 157384, 180912, 112408, 93365, 31101, 176297, 1410, 103009, 60859, 77212, 45678, 65398,
    137854, 164525, 134255, 172908, 180933, 180958, 92204, 174668, 136759, 9837, 98778, 140457,
    29256, 115687, 129937, 9924, 10966, 112493, 77311, 77355, 84933, 101171, 134567, 92679, 66918,
    69313, 108972, 42494, 46232, 180961, 136920, 72537, 170539, 53932, 35060, 52957, 164827,
    52990, 105978, 30132, 84751, 9529, 28154, 82437, 173199, 180986, 180995, 107833, 12020,
    118824, 90133, 121599, 28594, 121637, 175575, 73503, 160338, 178440, 52628, 29826, 11119,
    172951, 52773, 99029, 99569, 121480, 181018, 12109, 82686, 170784, 181034, 170828, 181048,
    78130, 54754, 181064, 170898, 74567, 77546, 74655, 4290, 103402, 181073, 150099, 181099,
    181119, 181124, 151333, 122436, 130643, 181151, 181163, 168105, 130745, 181177, 181192,
    181213, 39395, 159903, 27146, 181216, 20560, 181246, 178608, 181263, 157708, 146605, 181273,
    181295, 142934, 181297, 126077, 148241, 20712, 62394, 181322, 86894, 129050, 181337, 171216,
    181351, 181365, 181381, 83323, 143084, 143088, 110233, 152842, 93477, 113522, 110390, 173246,
    47796, 181392, 20959, 171384, 13786, 93549, 173268, 181417, 158647, 181439, 55821, 160279,
    181449, 181463, 181475, 36739, 110530, 36753, 131264, 181488, 64757, 181518, 135294, 181523,
    131385, 21162, 169736, 165791, 143767, 43000, 43102, 43120, 159312, 181548, 181552, 181569,
    99951, 181588, 62657, 181604, 169991, 181628, 165893, 94062, 131602, 169777, 165924, 114059,
    176042, 181633, 181650, 104123, 32939, 126273, 153513, 56842, 5794, 68507, 181675, 168590,
    5863, 181694, 111339, 181705, 166158, 174824, 14916, 75647, 173360, 166179, 181726, 94527,
    43180, 15081, 97179, 75741, 104670, 15200, 148769, 181733]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [57019, 68519, 172001, 63181, 94748, 181753, 168636, 181774, 170008, 174361, 169850, 181786,
    181803, 181811, 181826, 181844, 57315, 181864, 181880, 181903, 181911, 33163, 49458, 33258,
    67743, 181929, 70544, 101525, 49551, 77788, 33326, 95255, 57782, 181942, 49673, 163045,
    133337, 168287, 57954, 166619, 181955, 181981, 76216, 181987, 182001, 89068, 182024, 172356,
    172410, 37906, 150860, 182033, 182059, 39590, 182064, 182089, 163904, 173892, 158290, 16247,
    166838, 182099, 168313, 133684, 168335, 173607, 182122, 145154, 182129, 145181, 182154,
    105589, 182163, 176384, 172547, 58688, 156267, 176198, 105651, 124527, 182181, 173625, 182204,
    89471, 182213, 38349]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [50275, 22281, 28375, 22393, 25025, 22228, 67, 118221, 28413, 33961, 16825, 29380, 44182, 6916,
    126791, 188, 120519, 59191, 70702, 59388, 16971, 22494, 39839, 163968, 168387, 30922, 22502,
    127106, 155305, 22710, 31793, 44219, 44988, 158910, 72730, 59511, 101954, 40777, 60026,
    163928, 65071, 69104, 18311, 43476, 66283, 43498, 68004, 100370, 151106, 59813, 18098, 38717,
    167249, 17492, 117556, 112931, 73101, 164025, 86041, 91867, 34239, 59618, 28664, 29645, 65008,
    29535, 149929, 712, 124997, 44827, 28626, 45232, 84820, 25359, 8712, 91961, 35264, 34779,
    120846, 80710, 7620, 164193, 34574, 98972, 168821, 60311, 29919, 91542, 18473, 40029, 160015,
    182231, 73304, 60837, 8731, 99337, 66737, 45727, 182247, 112879, 52493, 2335, 167949, 23378,
    169496, 182258, 173054, 106761, 182275, 182296, 164191, 101940, 97546, 34615, 77151, 115338,
    164296, 100441, 26009, 107052, 8822, 114352, 2977, 8875, 19177, 19713, 45942, 60483, 19851,
    182313, 20082, 82289, 35369, 71271, 105957, 182331, 169520, 168731, 53024, 32629, 11368,
    35872, 53109, 88184, 165065, 164879, 182343, 99529, 60063, 45213, 65370, 7939, 182367, 129885,
    60928, 2259, 128925, 141930, 182370, 68612, 45887, 134309, 129454, 24646, 66398, 84699,
    182393, 134717, 151167, 174526, 92593, 138581, 61624, 182415, 46152, 164764, 35351, 157454,
    3084, 61742, 115710, 109270, 86690, 47597, 182429, 90971, 182432, 99050, 73990, 113877,
    107816, 66552, 10318, 169914, 35096, 39178, 10418, 115757, 41543, 125780, 182451, 182470,
    23133, 102957, 53284, 182490, 91385, 182506, 182519, 182537, 35938, 141442, 177090, 36069,
    165230, 165242, 182552, 157666, 169613, 169859, 160674, 20636, 182574, 103599, 162455, 36568,
    110248, 182588, 107413, 160800, 114772, 182597, 182613, 182629, 56006, 182647, 108398, 168875,
    159962, 182659, 169807, 176345, 171632, 182684, 107880, 118132, 182697, 150776, 156958,
    182705, 161499, 132271, 182727, 6288, 132580, 136229, 182747, 182756, 94769, 182768, 182784,
    182812, 37730, 83676, 89001, 63514, 182818, 182844, 182860, 16158, 158262, 182871, 83888,
    182883, 178221, 23894, 58670, 182902, 182919]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [16808, 44108, 59097, 97484, 149842, 33549, 25086, 59169, 31198, 163985, 124858, 67985, 182932,
    17229, 28526, 59260, 41244, 1237, 91849, 69406, 81364, 173967, 42568, 61203, 164649, 24013,
    31356, 65042, 18011, 78780, 125170, 164359, 140401, 170325, 54540, 35663, 182953, 169633,
    165471, 20852, 41735]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22251, 16855, 167730, 24013, 34011, 176243, 29367, 22580, 38519, 367, 38546, 59235, 70601,
    17157, 65355, 31824, 45258, 22765, 72778, 182962, 182978, 86148, 91849, 145475, 34189, 28104,
    60126, 32008, 140246, 170063, 17719, 1788, 45122, 1066, 7407, 147516, 72847, 7886, 32043,
    40332, 2680, 141810, 72925, 920, 45068, 141239, 7701, 183006, 34155, 124912, 24280, 127538,
    170295, 61499, 18570, 151528, 183009, 32579, 183035, 27982, 31346, 175842, 1237, 38725, 17830,
    59708, 66049, 80823, 60377, 42568, 92230, 61472, 183050, 183063, 125581, 45860, 23396, 51903,
    170750, 73577, 35482, 113418, 96705, 130207, 42277, 39088, 40118, 145615, 140522, 74346,
    79496, 145703, 183087, 12896, 12975, 93559, 108331, 183096, 116798, 15254, 137471, 83932,
    183113]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [16808, 33549, 23969, 22351, 38519, 25086, 31198, 29367, 76849, 59169, 59260, 163985, 22580,
    176243, 44351, 67973, 260, 34079, 124912, 147516, 67985, 1788, 91849, 167278, 45258, 81364,
    145475, 595, 34189, 24280, 24013, 2680, 31346, 65042, 17830, 66049, 78780, 80823, 129513,
    119546, 164359, 42568, 127538, 66307, 168836, 142090, 170325, 73577, 39088, 92916, 20302,
    142177, 145615, 107369, 121033, 54540, 74346, 157638, 183133, 165773, 183140, 137471, 166406,
    111882, 112017]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [44108, 59097, 22251, 97484, 33549, 17157, 126871, 59169, 25086, 29367, 176243, 70601, 38517,
    67985, 182932, 65355, 124912, 72778, 28104, 182978, 31198, 167204, 7701, 34189, 140246, 43447,
    170063, 40332, 17719, 1788, 45021, 91849, 69406, 59708, 170295, 102848, 183009, 78558, 451,
    141810, 27982, 31356, 45258, 1237, 78780, 80823, 34385, 61499, 170325, 164536, 81543, 31583,
    92350, 73577, 183164, 114517, 3756, 35482, 107369, 74346, 79496, 183087, 12388, 93559, 183177,
    183140, 148591, 183189, 85455]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [31757, 169383, 63766, 16825, 64955, 33558, 137403, 29352, 44164, 31890, 22669, 168387, 44217,
    170023, 38517, 29367, 158466, 140246, 176243, 29580, 59217, 64052, 44351, 40524, 86148, 70601,
    78558, 22365, 146641, 17165, 38546, 34011, 101962, 50765, 100370, 34189, 102101, 22874, 59511,
    112931, 41113, 120519, 163928, 72730, 72847, 31887, 124956, 24272, 30922, 118265, 45122,
    164095, 72751, 159750, 23204, 175825, 108784, 183212, 151012, 127328, 79718, 72925, 650,
    164096, 168429, 137761, 25606, 22995, 170153, 80823, 175869, 101717, 38568, 27982, 1066,
    25452, 65899, 65370, 7061, 183231, 64271, 170063, 18307, 66283, 2680, 920, 91849, 98173,
    30963, 18920, 51205, 35314, 18570, 68612, 167949, 164576, 32133, 87720, 79965, 183233, 11469,
    66260, 51339, 992, 91647, 31346, 149929, 175842, 98972, 164211, 38725, 45068, 60300, 1288,
    8319, 108027, 33729, 127538, 61449, 183251, 45728, 112848, 113352, 32440, 183063, 45860,
    79942, 32124, 45896, 134309, 34777, 32043, 66398, 105852, 121943, 174684, 129551, 10959,
    129998, 47421, 149416, 183278, 10038, 182275, 105917, 32571, 86570, 82383, 101842, 88128,
    60629, 175978, 53262, 11652, 34574, 45262, 170078, 43498, 175271, 32008, 52436, 45293, 1946,
    10865, 167904, 114352, 2164, 72484, 53504, 2977, 99013, 46531, 8879, 134279, 19713, 65451,
    24646, 134505, 182393, 172821, 45547, 170404, 134717, 151167, 141400, 182313, 134399, 86658,
    73577, 154695, 11004, 183284, 46874, 35752, 46894, 96588, 88094, 102800, 102842, 154761,
    183302, 92835, 183314, 86753, 26813, 183333, 52968, 52291, 40118, 11368, 113444, 183350,
    61862, 149443, 142177, 183362, 125770, 175900, 142011, 11598, 108131, 121083, 89942, 158592,
    175996, 178660, 174730, 113992, 101761, 160800, 103829, 182613, 183391, 183396, 5411, 14119,
    21235, 168569, 98846, 116798, 176019, 171608, 183413, 32896, 176345, 183429, 171632, 112710,
    179629, 173388, 41706, 183455, 166294, 176357, 183467, 173394, 183485, 68939, 123777, 182747,
    183488, 172031, 157056, 94769, 137471, 176373, 166447, 176110, 172214, 174199, 183517, 172373,
    111824, 111854, 128488, 83932, 98906, 172476, 183527, 124464, 126641, 172634, 176216]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [118221, 22228, 24013, 44182, 135850, 68969, 22784, 127106, 126791, 167730, 155305, 81329,
    17151, 7886, 67973, 16997, 59235, 34155, 182962, 141084, 16971, 990, 183542, 367, 40332,
    86041, 25909, 24584, 66737, 125539, 60483, 2455, 172993, 163968, 7620, 31991, 18334, 68004,
    73101, 99337, 91961, 61418, 128925, 147646, 182370, 45845, 125146, 169496, 173054, 183561,
    174526, 114407, 109270, 136628, 142381, 101202, 47597, 81928, 145568, 66954, 182331, 164616,
    174078, 183580, 182296, 122333, 98817, 82475, 165065, 93353, 183595, 176006, 153009, 182629,
    183605, 183616, 183641, 168875, 143860, 119161, 15254, 136229, 183655]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [12, 30867, 22351, 135850, 22228, 24013, 68329, 81329, 44800, 25167, 7886, 43920, 7043, 28388,
    67973, 72666, 43439, 1273, 151796, 170098, 31468, 7462, 25399, 25909, 24584, 175923, 1787,
    86041, 23168, 59987, 990, 44927, 96117, 19023, 175293, 101996, 183679, 154629, 170728, 35413,
    101202, 86724, 11882, 174055, 11288, 73933, 26258, 170700, 176486, 153009, 110687, 183605,
    176565, 176589, 48889, 101464, 171948, 124007]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [22351, 24013, 44182, 22228, 127106, 68331, 25167, 43439, 28388, 17151, 81329, 43920, 44927,
    7886, 67973, 16997, 1273, 25909, 16971, 34155, 170098, 170207, 164193, 125118, 990, 73107,
    28488, 24586, 175923, 25657, 46561, 2455, 172993, 95891, 7620, 44970, 59682, 60311, 68004,
    151796, 41038, 73101, 91961, 175293, 101996, 154625, 125146, 19851, 173046, 81928, 121449,
    90971, 79066, 164620, 174078, 26258, 92933, 165065, 170700, 176006, 75138, 153009, 182629,
    183616, 118124, 143860, 48983, 151448, 119165, 57225, 183692, 174229, 97803, 112144, 172643]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 30867, 50402, 68969, 135850, 24013, 95798, 43920, 118221, 25167, 65807, 7886, 155305,
    59235, 43439, 125118, 183705, 97983, 1956, 72666, 24584, 45610, 86041, 7620, 18334, 990, 1237,
    96117, 1273, 68004, 174442, 99337, 91961, 9726, 101996, 147646, 182370, 45845, 174526, 134545,
    35413, 142377, 101202, 86724, 66954, 96705, 2455, 174078, 66239, 183580, 182296, 122333,
    183595, 183718, 110687, 183605, 143860, 37107, 153493, 113142]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [6849, 22351, 25025, 63766, 22228, 24013, 28413, 33961, 38519, 44182, 170023, 22669, 168387,
    44217, 16971, 59191, 22580, 44351, 67973, 22710, 22365, 38546, 127106, 16997, 86148, 17151,
    127328, 34011, 40781, 140246, 34079, 7407, 72730, 31793, 24280, 81329, 44988, 141239, 7346,
    182962, 31824, 73107, 145475, 146666, 65071, 18307, 164025, 2680, 25269, 7701, 34189, 91581,
    72751, 25909, 164094, 118672, 163928, 147516, 712, 59813, 7886, 80823, 95895, 45262, 51022,
    164096, 124912, 23204, 51205, 79718, 28626, 31991, 1066, 45068, 60311, 17830, 18098, 65899,
    101717, 120846, 43476, 66283, 164193, 137838, 168429, 164308, 149319, 18570, 170078, 25452,
    183740, 173710, 125447, 85690, 168024, 8712, 35322, 164578, 105917, 2455, 174078, 130207,
    52995, 11481, 7620, 167249, 45232, 65180, 100406, 7939, 26411, 51495, 183750, 120371, 99337,
    167912, 127538, 100441, 168836, 142090, 134309, 167949, 125146, 19851, 164592, 151529, 173046,
    86456, 134717, 129925, 154695, 47421, 86547, 182275, 69583, 81932, 121451, 90971, 182331,
    164620, 3895, 169520, 11368, 101842, 3997, 88128, 39170, 172993, 102911, 164879, 60629, 93352,
    99706, 175996, 68004, 91412, 183772, 160015, 170295, 92230, 66737, 61472, 113352, 125581,
    45860, 79942, 45896, 2335, 134505, 23062, 183791, 32165, 151167, 174526, 170750, 73577, 84901,
    11017, 142377, 183800, 71271, 105957, 32579, 66954, 30087, 54453, 68174, 99042, 26813, 172963,
    141978, 168475, 68187, 142177, 11959, 24442, 3509, 35096, 167900, 182451, 165065, 142011,
    164884, 23133, 109484, 170625, 18777, 99740, 74346, 103186, 12284, 183813, 183836, 183087,
    183850, 170956, 165242, 55071, 154833, 169613, 183865, 79183, 83204, 138877, 83266, 128120,
    183882, 165526, 143057, 183897, 139083, 116518, 183910, 176006, 165693, 104063, 98838, 143860,
    165866, 183922, 176029, 165906, 153313, 111066, 183140, 161247, 107880, 183946, 150776,
    183967, 168601, 112710, 166214, 183975, 151448, 173394, 75782, 166360, 136229, 168234, 172031,
    183992, 15352, 166406, 184007, 98689, 184028, 83736, 183517, 16015, 33402, 166728, 173560,
    111985, 112017, 98906, 172499, 58431, 172514, 89496, 166990, 182902, 182919]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [16808, 22281, 50275, 118221, 22393, 67, 25086, 260, 126791, 67985, 68331, 39839, 24091, 155305,
    164004, 163985, 64000, 167789, 70716, 91504, 120519, 1788, 91867, 39856, 29645, 59169, 101954,
    18091, 59618, 91961, 164191, 70738, 72925, 29535, 91702, 44521, 86226, 146912, 137761, 60928,
    60483, 2443, 32629, 54540, 164661, 60026, 124997, 73101, 167883, 109210, 60837, 164359, 8731,
    99347, 2259, 128925, 150543, 68612, 19713, 142121, 52485, 34779, 23378, 84588, 61624, 46156,
    106761, 47597, 79066, 147415, 113877, 107816, 66552, 98221, 182296, 115757, 99529, 169859,
    162455, 182588, 80138, 183641, 168875, 184037, 41706, 83676, 89152, 91241, 178221, 23894,
    184053]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [31757, 169383, 16825, 44164, 40524, 68331, 31888, 33558, 25194, 17165, 40761, 25165, 64955,
    164000, 59511, 112931, 30922, 120519, 31817, 101954, 72847, 59217, 72925, 22874, 31887,
    151012, 70716, 170063, 31346, 920, 151796, 137761, 25606, 7061, 28051, 64271, 38568, 91647,
    175842, 91849, 38725, 18920, 25359, 33729, 91961, 61427, 183063, 68612, 19713, 92566, 26258,
    98221, 11652, 149929, 1288, 34155, 32008, 157287, 61449, 114352, 77031, 183251, 34777, 46068,
    170404, 11004, 41432, 10038, 102842, 154761, 26762, 79066, 86570, 82383, 184078, 52968, 52291,
    40118, 183350, 92933, 170700, 121083, 113992, 101761, 168569, 118124, 116798, 171608, 183413,
    176345, 171632, 37290, 171873, 171902, 173388, 41706, 176357, 183467, 100262, 182747, 137471,
    183692, 166447, 99206, 174199, 133225, 49831, 111824, 97803, 149001, 172643]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [50275, 169383, 67, 63910, 38484, 39839, 16825, 68331, 64000, 24095, 64978, 260, 67985, 451,
    40761, 16952, 163985, 91504, 25194, 70738, 77949, 25165, 167789, 164004, 70716, 64955, 95940,
    1788, 22874, 95855, 28051, 86002, 18091, 117556, 2778, 119058, 164191, 45122, 91859, 86226,
    167857, 146912, 137761, 32008, 31479, 168456, 167924, 60483, 26258, 52291, 32629, 165002,
    170063, 70727, 25359, 167883, 29949, 1489, 164406, 149873, 175293, 134481, 2259, 150543,
    182370, 23378, 61599, 71486, 41432, 136886, 154761, 79066, 107816, 66552, 98221, 35849,
    130235, 164833, 11598, 54540, 12454, 184084, 184110, 169662, 165472, 184117, 20903, 168504,
    165638, 168569, 111009, 171632, 117166, 168613, 171902, 166283, 49102, 171971, 70073, 166447,
    184134, 133013, 168250, 184151, 99206, 49831, 178220, 184059, 172643]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [118221, 22393, 169383, 63910, 126791, 16825, 22784, 39839, 30922, 40524, 29352, 70601, 17157,
    155305, 7061, 137403, 167789, 367, 120519, 115133, 72847, 176243, 16952, 29367, 1788, 64955,
    141770, 59511, 29645, 60126, 45122, 29535, 920, 184174, 69104, 151012, 59217, 28051, 170063,
    149929, 175842, 91849, 22874, 101954, 59618, 141084, 137761, 163968, 91647, 72925, 27982,
    31346, 91794, 25359, 40029, 60377, 127791, 33729, 91961, 68612, 60483, 145568, 86041, 43498,
    117556, 8319, 65370, 17709, 73101, 29949, 109210, 38668, 114352, 183251, 60928, 2259, 128925,
    183063, 147646, 182370, 39001, 121280, 34777, 24646, 169496, 141400, 182313, 182415, 96588,
    102842, 154761, 47597, 82383, 147415, 157356, 184078, 150560, 52968, 107816, 66552, 40118,
    182296, 183350, 175900, 182470, 152212, 35938, 184191, 4539, 88529, 147056, 169859, 162455,
    79192, 184203, 184218, 113992, 101761, 160800, 183641, 168875, 116798, 183413, 32896, 176345,
    171632, 173388, 41706, 173828, 166283, 176357, 132580, 182747, 137471, 184134, 174199, 182860,
    111824, 178221, 23894]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [44108, 22251, 16855, 22393, 118221, 91490, 70601, 22784, 38517, 29352, 137403, 135850, 44182,
    44219, 176243, 59388, 30922, 41113, 17157, 16825, 29367, 64955, 68969, 44351, 158467, 163968,
    126791, 155305, 140246, 22502, 7061, 127106, 168387, 59231, 40524, 127328, 59235, 43920,
    86148, 163675, 31824, 65071, 7407, 101962, 72847, 59813, 117556, 65807, 65355, 163928, 147516,
    59708, 184239, 97983, 38541, 17492, 59511, 28104, 184240, 69074, 60126, 120519, 95861, 72778,
    100370, 124956, 159750, 40332, 650, 7701, 182978, 151012, 32008, 33961, 68004, 184259, 25359,
    17709, 78558, 38717, 43447, 170063, 17719, 7462, 91647, 1168, 108784, 80823, 73101, 34385,
    101717, 61273, 18307, 86041, 45122, 29535, 920, 1237, 91849, 96117, 168429, 65370, 18570,
    167949, 51339, 183230, 7620, 31346, 149929, 1066, 43498, 38725, 175271, 60026, 160015, 85690,
    162303, 33729, 127538, 26009, 107052, 24584, 170295, 112848, 61499, 2977, 68612, 8875, 32043,
    66398, 34795, 92350, 157454, 183164, 184274, 109270, 96705, 2455, 82383, 101940, 43476,
    164267, 72925, 27982, 44988, 91794, 98972, 30963, 45068, 97546, 168829, 137838, 178365, 26411,
    41196, 115338, 2737, 159449, 8712, 8731, 8750, 77185, 99337, 91961, 61418, 25774, 114352,
    61472, 182247, 183050, 128925, 183061, 147646, 182370, 46531, 45845, 121280, 65451, 34777,
    60483, 169496, 134505, 182258, 23396, 81543, 151528, 173054, 79974, 150356, 174526, 92593,
    182313, 65458, 138581, 114407, 86658, 182415, 129984, 47421, 149416, 26644, 3740, 78994,
    118509, 115710, 86690, 3756, 142381, 101202, 35482, 183009, 184301, 145568, 66954, 184312,
    113418, 182331, 164616, 174078, 67007, 130207, 184326, 108131, 60629, 93353, 138224, 121601,
    183595, 175996, 79496, 145703, 99529, 79090, 103133, 103186, 182506, 157542, 103236, 183087,
    157608, 54920, 170946, 101761, 160800, 183718, 108331, 103829, 182613, 182629, 184346, 37107,
    32896, 176345, 171632, 161499, 41706, 184362, 173828, 106249, 182768, 184379, 184394, 182786,
    174199, 182818, 182860, 184405]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [28375, 22281, 25025, 29380, 97484, 25167, 115027, 22494, 188, 76892, 44291, 129283, 39839,
    126871, 184426, 78780, 65008, 45021, 712, 134717, 136628, 172725, 164191, 80710, 34239, 7293,
    184444, 8349, 184454, 184472, 120371, 127789, 184482, 8830, 9726, 23378, 184502, 52694,
    152037, 102848, 99626, 73990, 165065, 152103, 128881, 137073, 182597, 182647, 133738]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [12, 31757, 63766, 95798, 102101, 25167, 34011, 137761, 24272, 170153, 28388, 72666, 25452,
    22874, 146641, 29580, 38546, 22765, 68454, 101996, 45610, 66283, 2680, 24522, 98173, 9726,
    113325, 45860, 134717, 10959, 117831, 183284, 134545, 52694, 183278, 35413, 32587, 121083,
    176513, 178710, 110687, 184526, 179629, 183467]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [22281, 63766, 25025, 22228, 29380, 76892, 34011, 188, 34189, 72730, 712, 137761, 24280, 29580,
    25452, 39839, 146641, 38546, 45213, 22765, 25269, 141239, 17830, 69104, 2335, 87720, 134717,
    172725, 66283, 2680, 164193, 60311, 175869, 120371, 127789, 60837, 9726, 141930, 45860,
    170750, 9434, 3084, 136628, 183278, 102842, 32587, 81928, 183314, 73990, 169520, 113877,
    152212, 183850, 182597, 153009, 184526, 183429, 107880, 173388, 183467, 166360]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [22281, 63766, 95798, 97484, 25167, 22494, 188, 34011, 76892, 72666, 115027, 64052, 137761,
    146641, 65008, 38546, 98173, 22765, 141239, 7293, 184426, 78780, 51184, 68454, 101996, 87720,
    79965, 134717, 136628, 39839, 31890, 172725, 29173, 992, 1100, 38577, 164211, 29919, 8349,
    184454, 127789, 184482, 8830, 9726, 45728, 53504, 38982, 113325, 174684, 9434, 183284, 52694,
    183278, 35413, 102842, 32587, 99626, 115736, 73990, 165065, 74488, 184536, 183850, 182597,
    110687, 37468, 179629, 183467, 166750]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,4,4) (2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,4,4) (2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,4,4) (2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (0,4,4) (8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (0,4,4) (4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (0,4,4) (2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo2.R01.PosX
