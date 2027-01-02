/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R02Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R02.PosX
/-- Packed bitset 0 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask0 : Nat := sunMask% [
  "fa298ffffffff2181fff888ff6ff4ff248fff2084ff6f8fff20f0ff399bfffa88ffb88fff7991ff20b8ff6",
  "fe5ffffffff2f80ffffffff54cf4fffffff54ffffdccfcf5f4f4fdcefcf554f4f5fff5ff44f4ffcff4ff44",
  "f4fddcfcf575fdf546fcf546g13/cf5e4f5f2f2a7fffffff2f23ffbfbbff6f223faf2f3f6f677f6f2f3fff",
  "f27f3f22ffff2f3fbfafbf3f333fffaabfff66ffffffff2f223faffbbf000b5fffffff0003ff8c8a9f8f8a",
  "ff048f1f00f25fef8f9f40021f2a223ff1171fffffff11f31f0ffa9f5667g14/0e021fcc4f4fffffff8001",
  "ff88888f8f080f840f0fffffffcf8fffa262ffc8028fff222fbaefaf9111ff80380g13/8f020f881f4g121",
  "/a009fffa88cfcf08ffc40f5f90084fdf1f5f80f84f990a4ff048cf988fcf91b95ff028ffc4fcffffffffa",
  "f2aef88084f20084fffffff8889ff8a8c8f0f488f440f1f00084f4f0f1ff0088ff80afff14c0f998f8ffff",
  "fff80280f44edffffffff9f888f8a280f8f884fffffff0f81ffffffff1fc00f0faf1f0f804f4f8f1fff800",
  "f3f937fffcf2fdf8f8fffd11f0fa80fcffcffffffff0f80ffff800f1159ffffffff1111ffd99fff1ff1fff",
  "fffff1515ff5f1fff33f3ff5f57fff1f1ffbbbfffbbbbg20/1f15fff911ff4e6ccfffffff4475ffccecff4",
  "f644f467fcf7f7f5f4fef5f446c4g13/ddffdfddffdf446e4f4464g10/66cf4c664f11997ffffffff009ff",
  "a888af0f04ff044f0f00044f4fff1f00000f08030ff0001fffffff19f91f00380f5464g10/111f08402f40",
  "f84fffffff4019ffc8dc8f6f3f2f443f0f4f185fff5f1f40180f485b0ff2180fd8bfcf519b1f40380f447c",
  "ffffffff4f180f489a0faaeaefffffffaaebffffeaafafebafaeffefaaeaefefefbfeafaefbbfbbffaeaaf",
  "baffffbffbbfaaeaffeefeffffffffeffaafeaeaaf1308ffffffff332bff9999ff5f08ff9d8fff119cffdf",
  "8fff332aff194effffffffd99fff1539ff11b9fff57cg10/08ff3b3fff0f584fffffff0f41ff8fca9f0f40",
  "ff0f4f0fafefefdf5f1f8fcf8f0f52ffff480f9fcf8f3f733f0f690f5f66ffffffff4f400f0f614f11395g",
  "13/99bddf4f200f062f1f00204f6f2f3f22faff08220ff0a03ffeefef11311f446c4f4564ffffffff0f20f",
  "ffc200f13195fffffff5313fffbf9df3ff37f171f5f13195f5f1f7f9b99ff1b5b5ff31f5f9b9fdf13115f1",
  "3395f7777ffffffff1f115f3b1d5f1a0cffffffff9f41ff9888ff1f02fffd0fff1f00ff7f0fff1800ff181",
  "afff820ffbaefff1919ff1828ff5c74g10/20ff1880g15/2ffffaaafaf2fff2f262f7fa26fef6fff3ff22f",
  "2fffffffff2f2fbaafbf333f7ff2af2f666fffffffff6fff7f2a2f2"]

/-- Packed bitset 1 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask1 : Nat := sunMask% [
  "f2298ffffffff2181fff888ff6ff4ff248fff2084ff6f8fff20f0ff399bfffa88ffb88fff7191ff20b8ff6",
  "fe5ffffffff2f80ffffffff544f4fffffff54ffffdccfcf5f4f4fdcefcf554f4f5fff5ff44f4ffcff4ff44",
  "f4fddcfcf575fdf546fcf546g13/cf5e4f5f2f2a7fffffff2f23ffbfbbff6f223f2f2f3f6f677f6f2f3fff",
  "f27f3f22ffff2f3fbfafbf3f333fffaabfff66ffffffff2f223faffbbf000b5fffffff0003ff8c8a9f8f8a",
  "ff040f1f00f25fef8f9f40021f2a223ff1171fffffff11f31f0ffa9f5667g14/0e021fc44f4fffffff8001",
  "ff88888f8f080f840f0fffffffcf0fffa262ffc8028fff222fbaefaf9111ff80380g13/8f020f881f4g121",
  "/a009fffa88cfcf08ffc40f5f90084fdf1f5f80f84f990a4ff048cf988fcf91395ff028ffc4fcffffffffa",
  "f2aef88084f20084fffffff8889ff8a8c8f0f488f440f1f00084f4f0f1ff0088ff80afff14c0f998f8ffff",
  "fff00280f446dffffffff9f888f0a280f0f884fffffff0f81ffffffff1fc00f0faf1f0f804f4f8f1fff800",
  "f3f937fffcf2fdf8f8fffd11f0fa80fcffcffffffff0f80ffff800f1159ffffffff1111ffd99fff1ff1fff",
  "fffff1515ff5f1fff33f3ff5f57fff1f1ffbbbfffbbbbg20/1f15fff911ff466ccfffffff4475ffccecff4",
  "f644f467fcf7f7f5f4f6f5f446c4g13/ddffdfddffdf446e4f4464g10/66cf4c664f11197ffffffff009ff",
  "a888af0f04ff044f0f00044f4fff1f00000f08030ff0001fffffff11f91f00380f5464g10/111f08402f40",
  "f84fffffff4019ffc8dc8f6f3f2f443f0f4f185fff5f1f40180f485b0ff2180fd8bfcf511b1f40380f447c",
  "ffffffff4f180f481a0faaeaefffffffaaebffffeaafafebafaeffefaaeaefefefbfeafaefbbfbbffaeaaf",
  "baffffbffbbfaaeaffeefeffffffffeffaafeaeaaf1308ffffffff332bff9999ff5f08ff9d8fff111cffdf",
  "8fff332aff194effffffffd99fff1539ff1139fff57cg10/08ff3b3fff0f584fffffff0f41ff8fca9f0f40",
  "ff0f4f0fafefef5f5f1f8fcf8f0f52ffff480f9fcf8f3f733f0f690f5f66ffffffff4f400f0f614f11395g",
  "13/99bddf4f200f062f1f00204f6f2f3f22faff08220ff0203ffeefef11311f446c4f4564ffffffff0f20f",
  "ffc200f13195fffffff5313fffbf9df3ff37f171f5f13195f5f1f7f9b99ff1b5b5ff31f5f9b9fdf13115f1",
  "3395f7777ffffffff1f115f3b1d5f1a0cffffffff1f41ff9888ff1f02fffd0fff1f00ff7f0fff1800ff181",
  "afff820ffbaefff1919ff1828ff5c74g10/20ff1880g15/2ffffaaafaf2fff2f262f7f226fef6fff3ff22f",
  "2fffffffff2f2fbaafbf333f7ff22f2f666fffffffff6fff7f2a2f2"]

/-- Packed bitset 2 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask2 : Nat := sunMask% [
  "fffddg10/dg12/dffffdfffffddg11/dffffdg11/dffffffdfffffdg28/cfcg15/efefffeg11/efdfffffd",
  "fffcfdfffffdfffdfcfffdfffffdfdfffffffffeg13/dfffffdfffeeg10/bg11/aebfffffbfffefffffbfb",
  "ffffeg10/bfbfffeg11/aebfffeeg11/ebg21/dg17/dfffffffdfffdfdg15/dfdg17/dg27/cfdfffffffff",
  "cdffffeeffffddg16/dfffffeeg11/eg10/ddg22/cfdg129/efffffeeffffeeg10/eg17/efffffffefffef",
  "eg16/eg10/eeg226/ddg15/bbffffffdg10/ddg16/dffffbfdfffbg35/bfffffffddg10/dg11/dffffffdg",
  "11/dffffdg24/dfffffdg17/dfffffffffddfffffffffeddfffeeeffffdfffffdffffecg10/ecefffecfff",
  "fedcg11/dfffffdfffeeg11/ddfffefdfffefcfffffffffedffffeg18/dfffffdffffefcfffffffffedcg1",
  "7/cfffeg12/dcfffeg17/aefffffefafffeg10/eefffffffbffefffffbffbffaffag11/bg23/afffffffff",
  "eg35/bfffffbg11/eg23/bdfffffeg10/eeg22/cdffffefffffeeg10/efffffdfffffcfffffdg11/cg11/e",
  "fffffeeg10/dg12/dg15/bg17/efdfffffffffefefffbfffffafcg17/eg17/dg22/9ffffbg18/9dffff9ff",
  "fffddffffdg24/dg16/ddfffffdg17/dg23/dg23/dg17/dg23/dg48/bffeffbfffffffffbfaffaffbfffff",
  "ffffbfaffeg17/affa"]

/-- Packed bitset 3 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask3 : Nat := sunMask% [
  "fffddg23/dg10/ddg16/dg11/dffffffdg280/dg11/dg65/dg12/dg10/ddg16/dg29/ddg22/dg443/ddg15",
  "/bfffffffdg10/ddg16/dffffbfdfffbg35/bfffffffdg23/dg82/dg23/dg29/dg41/dg172/bg90/bg41/b",
  "g42/dg34/dg17/dg29/dg136/bg18/9dffffdfffffdfffffdg24/dg16/dffffffdg17/dg47/dg17/dg88/b",
  "ffffbg12/bg22/bfff"]

/-- Packed bitset 4 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask4 : Nat := sunMask% [
  "fffddg34/dg29/dg77/eg11/eg35/eg47/eg11/eg29/eg11/efffffeg35/dg17/dg11/dg17/dg60/dffffe",
  "effffddg16/dfffffeg12/eg10/ddg22/cg443/ddg15/bg18/dg22/bfdfffbg150/dg11/dfffffeeffffdf",
  "ffffdfffffcg11/dfffffefffffdg23/eg11/dg12/eg45/eg13/eg21/eg17/eg17/aeg11/eg10/eg11/eff",
  "fffbfffffag84/bfffffbg11/eg23/bffffffeg10/eeg22/dg29/dfffffdg17/dg29/dg12/dg35/dg23/cg",
  "35/dg22/bffffbg18/9dffff9fffffdg47/dffffffdg17/dg47/dg41/dg51/eg12/bffffeg12/bffffeg17",
  "/afff"]

/-- Packed bitset 5 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask5 : Nat := sunMask% [
  "fffddg23/dg10/ddg16/dg18/dg34/dg47/dg23/dg173/dg90/dg11/dg47/dg466/ddg15/bg18/ddg16/df",
  "fffbfdg47/dg23/dg82/dg23/dfffffdg23/dg41/dg348/dg34/dfffffdg41/dg12/dg35/dg23/dg35/dg2",
  "2/bffffbg18/9dffff9fffffdfffffdg41/dffffffdg17/dg23/dg23/dg41/dg64/bffffbg12/bg22/bfff"]

/-- Packed bitset 6 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask6 : Nat := sunMask% [
  "g111/efeg15/efefffeg11/eg11/eg13/eg21/eg47/afbfffffffffefffffffbg21/eg11/afbfffeg13/bg",
  "135/eeg28/eg12/eg34/eg460/bbg46/bg168/eeg16/eg17/effffffeg22/eg155/eg10/eg17/bfffffeff",
  "eg11/bg23/bfffffffffeg35/bg17/eg23/bg17/eg29/efffffeg23/eg29/efffffeeg39/bg29/efffffbf",
  "ffffeg65/bg18/bg223/bffeffbg14/ag12/bfbffeg21/"]

/-- Packed bitset 7 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask7 : Nat := sunMask% [
  "ffafcg11/bfffaeafffffffffeaffffecefffffffffaf9fffbbbfffab8ffffdffffbfbfffabg17/eeg12/c",
  "fffffffdfffffffefefffffdfffffffdfefcfffffffffdfcfffffffffdfcfdfffdfffffffdfefcfdg15/eg",
  "115/caffdfffffffcacbffeeefffffffffce8fffcefedfefcfdffababffababg14/bfbbfffffdfdeg16/ee",
  "fbg15/bf9fffbeaafff99dfff8f8fffffffff8ffffbfafffbfaffffbaaffbefaffbfbg22/aaeffbffdg122",
  "/bdg11/bfffdf9fdfffdfdfffbfffdbffdffbbffffbdfdfdb9fdffbg10/dg18/bg16/cac9ffeaefaffff9d",
  "ffe9f9fffffffcfaf9ffa998ffabbfffbfdafdbg10/ceefcfdefdg15/afd8fcffcefffffffcfd9g14/cfff",
  "ffcfcdcfcfcf9fffdc8fffbbffffdfafdf8fcfffffffcfef8fdffcffffffffefeefffff98fdbfdffffffff",
  "dbf9fffbffffdg11/dfdfffdf9ffffbfbfffffffffbf9ffffbffffbfbg29/dffdffddfffffffcefdffeeee",
  "ffdffddfceffdfffffdfdfffffdefcg14/dg11/ceefdfdefdg10/eeffefffdfdffdg11/dffefeeffdfdfff",
  "cfcf8fcfcfdfefffdfffdcafffffafffdd9g11/bfdfffffdffdg14/effdaffefcefffffffffd9ffffffaff",
  "fbffffeffeffffcffffdffffebafffffbafffd8affeffeffffbbffebfaffefcg10/bafffffbffeaffeffff",
  "ffffbffffffffbfffffffeeffefeeefefefffbffaffeffbffbffaffaffaffffffffbfeaeffffeg16/eafff",
  "fdffcg10/ebfffffbffdf99ffdf9fffdfdfffdf8g12/eg10/9fffffffffdfbg17/aaffffffffeffccfffff",
  "ffefcffffffebfffffffefef8fefefefffdf9fffdf8ffffefffffeafffcfffffffbfffef8ffffeg14/efff",
  "cg20/bffffdfbfffdfbffffeecffffaffffafafffabafffab8fffeefffffffffdeefffdffcg10/abfffeg1",
  "6/dbdffffffbg14/dfddffdf9ffffb9ffffbfbfffbdfffdf9fffffffffdfbg24/dffdbg10/dfc9fffaeeff",
  "df9bffff8fffdfeeffff8fffdad8fffabafffafcfffaeffffbfffffafffffefcg10/aafffaf9g15/bffffe",
  "affafffffffeebffffeffefefffbffabfafffffffffbfbffebfbffbfffffabfaffeg10/efffffeaffa"]

/-- Packed bitset 8 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask8 : Nat := sunMask% [
  "g39/dg12/dg16/dg61/eg15/eg13/cg11/cg15/eg149/dg17/dg49/dg40/dffffeeffffddg16/dffffffef",
  "ffffefffffeg34/eg460/bg18/dg22/bg174/eeffffdfffffdf9fffcfffffffdfffdeafffffafffdf9g11/",
  "bg29/ag50/efeg11/efffeg17/efeg33/bg23/eg11/effeffbffbffaffaffbffffffffbfffeg53/bfffffd",
  "fffffdfffff9g12/eg10/9g11/bg17/eeg22/cg23/efffffdfffffdffffffeg10/cg11/effffffeg57/efd",
  "g17/efffefcg58/dg23/ddffff9fffff9g17/bg36/dg16/edg10/bg22/efcfffefffffefcfffeg17/efcg1",
  "7/dg48/bffebfafffffffffbfbffebfbffbffffffbfaffeg20/a"]

/-- Packed bitset 9 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask9 : Nat := sunMask% [
  "g38/ecg22/abcffffdffffbfffffeg40/dg15/dfffffffdfeg13/cg11/cfffffdfffffffffefcfdg143/da",
  "cg15/eeafffceg12/bebg20/bffffffffdffeg37/dg11/ddg15/effffffefffffefffffeeg164/bdg11/bf",
  "ffdf9fffffdfffffffffdfffdfffffffffdfdffb9fdffbg66/bfffffffffcfaf9g17/eg19/defdg17/d8g1",
  "3/dfddg14/dfffffdfddffdfcf9fffdf8fffffffffdfafffafcfffffffffefcg15/eefffffd8g13/dbfdff",
  "fbg16/dfdfffdf9g16/bfdg41/dg140/cfcg17/dcafffffeffffd9g11/bg10/dg46/bg23/beffffffeffff",
  "fefffffeg11/effffeg10/bg22/bg17/efffffeffffffffbfffffeffffffffaffaffbg11/eeg41/eg11/9d",
  "ffff9fffdfdfffdf8g12/eg10/9g11/bg17/aeg22/eg17/efffffefffffdfffffdg17/cg11/effffffeg46",
  "/bg11/edg11/efffffeffffbffffeeg10/eeg17/ag47/ddffdf9fffffbg11/dfffff9g11/bg24/dg16/cg1",
  "1/bfffff8fffffefffffdfffffdefffffffffbfefffbfffffbfffffbfffffffeg10/aeg39/efffffeg14/e",
  "g29/eg23/e"]

/-- Packed bitset 10 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask10 : Nat := sunMask% [
  "ffafcg15/bg17/ecg17/bffffbffffffdffffbfffffabg39/dg25/eg11/dg29/eg135/ceg11/ecg15/dfff",
  "ffeeg64/eeg19/dg10/bdffffbg11/affffbfffffffefffffffffbfffffbg191/bg11/bfffffbg35/bg36/",
  "9fffffffffcfbfffff9g16/bg11/efffffeg17/affffcg11/dg17/dfffffeffdffcg56/efffffdfffbfdg1",
  "5/bg18/dfffdf9g16/bfdffffbffffbg37/dffffffffeefdg11/dg21/eg29/eeffffeg16/eg29/dfffffdf",
  "dfffefeg11/dg51/effffffefeg45/eg13/efffeg11/efffffefeg21/eg35/eeg10/eg11/eg17/eeg57/dg",
  "11/dg79/eg23/efffffdfffffdffffffefffffeffffcg11/effffffeg59/dg17/eg29/eg58/ddffdf9ffff",
  "fbg10/bffffff9g11/bg24/dfffbg12/cdg16/9g16/bdffffffefffbfcfffbfffffbfffffbfffffffeg10/",
  "eefffbfdg51/abg17/bffffbfffffabg22/afff"]

/-- Packed bitset 11 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask11 : Nat := sunMask% [
  "g16/bfffffbg34/bbg15/bfbfffbbg65/eg13/eg11/eg15/eg148/bg36/bbbg20/bfbg83/efffffefffffe",
  "ffffeg29/eeg142/bg17/bg11/bg11/bg274/bg31/bg23/bg178/eg12/eefffffeg64/bg34/bafffffbfff",
  "ffeg16/bffffffeg11/afffffbg15/bg17/efffffeg14/eg11/effag12/eg42/bfffffbffffbbg16/bg23/",
  "bg11/bg17/eag22/eg17/eg19/effffeg22/efeffffeg39/bg18/efffffbffffffafffffefffffeg16/eg1",
  "7/ebg21/bfffffffbg22/bfffffbg17/bg53/ebg11/bffffeg30/effffeg18/eg10/eafffffbg15/bg23/e",
  "ffffffffbfffbfag15/bfbffbffffffffaffeg20/b"]

/-- Packed bitset 12 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask12 : Nat := sunMask% [
  "feffcg16/eefffffdffffffffefcfffffffffeg14/effffdffffffdffffffffefefffffffffefeeg30/eg1",
  "5/efcfffffdfffdfcfffffdfffffcfffffffffdfdfffefffffeg23/aeffffffffbfbfffbfffffffbfffbff",
  "fffefefffffbfbg17/bfffefffbfffffffafbfffeeffffffffbfffbfffffffdfffdfffffffdfdg17/dffff",
  "fffdfffffffdfdfdg11/dg17/dg38/bfdfffffcfffffddfffffbg20/bff9ffffebffbfffffffdg30/dg121",
  "/abeffffbeg17/efffffffffabffeffbfffffbffeffbefeg25/afefffabg22/bfdf9fffdfffffdf9fffdfd",
  "fff9fffffdf9g11/dfff9fdfffffffbfbf9g13/bfffbfffff9fcg11/dg17/dfffffefffffcg32/dffdg26/",
  "cfffbfdg15/bdg17/ddffffdfffbbffffffdffffbfdfffbbfffbg23/bg14/ccg10/dffffecfffffddfffff",
  "dfffffffffefdfffffcg17/dfffffdfffffeg15/eeeffffeg16/efffefeeaf9fdfff9fdf9fefcfcfffffff",
  "9fdfbfcfef8fffff9fffffffdfff9f9g23/affeafffffeg47/eg10/effffffeg11/effffeg12/effffefff",
  "beeeffffffffbfffffffeag15/efefffffbffbfffffbffbffbffaffbg31/eag25/9ffdffffffff9g11/dff",
  "fffbfffffdg17/9fffff9ffffffffeg11/effbfffffdfffdfffffffdfdfff9fdf9f9fddffdfffdfffffffd",
  "fdf9fdfdf9fdfdfffffffbfffdf9fbfffbfdfff9g17/bfffffdf9ffddg13/9ffddfffffff9fff9ffffdcfe",
  "fffbfbfffffefff8ffffcffffffefbfffbfdfffcfeffeg34/9ffffbg18/ddffff9fffffdfffffdfffffbff",
  "fff9g36/dfffbag11/edg33/beffffbfffffbfcfffbg19/eg10/effffbfcg40/efeg11/eg11/efffeg11/e",
  "fefffeg19/e"]

/-- Packed bitset 13 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask13 : Nat := sunMask% [
  "ffffdg23/dg130/dg23/dg264/dg11/dg47/dg465/bfdg15/bg18/ddfffffffffbg11/bfdg47/dg23/dg10",
  "6/dfffffdfffffdg437/dfffffdg60/dg35/dg23/dg63/bg18/ddffff9fffffdg58/bbg12/dg39/bfffffb",
  "fdg39/bfdg109/"]

/-- Packed bitset 14 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask14 : Nat := sunMask% [
  "feffcg23/dg118/eg35/dfffffeg135/dg13/dg108/dg11/dg237/bg11/bfffffbg28/bfffffbbg30/dfff",
  "ffdg11/9g75/dg17/dg11/cg62/cfffbfdg34/dfffffdg11/dffffbfdfffbffffbg23/bg14/dg11/dg11/d",
  "g70/eefffffeg16/efffffffff9fffff9fdfffefcg33/dg29/ag68/eg82/eg99/9g11/dg29/bg29/bg49/d",
  "g11/dg90/dg23/dg23/eg59/dffffbg60/dfffbg12/edg45/bfcfffbg19/eg10/effffbfcg40/eg41/eg26",
  "/"]

/-- Packed bitset 15 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask15 : Nat := sunMask% [
  "ffffdg23/dg344/dg74/dg11/dg27/bg294/dg11/dfffff9g75/dg29/dg62/dfffbfdg34/ddffffdfffbg1",
  "2/bfdg47/dg23/dg104/9fdfff9fdfffffdfffffffff9fffffdg47/bg251/bg11/dfffffbfffffdg17/9g2",
  "9/bg152/dg23/dg83/dffffdg64/bbg12/dg39/bfffffbfdg41/dg109/"]

/-- Packed bitset 16 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask16 : Nat := sunMask% [
  "ffffcg16/eefffffdg10/cg24/effffdg17/eg11/eeg30/eg15/efdfffffffffdfcg11/cfffffffffdfdff",
  "fefffffeg24/eg34/eg29/eg11/efffffeeg34/dg17/dfffffffdg23/dg17/dg40/dfffffefffffdg35/eg",
  "473/dfffbfdg15/bg18/dg17/dffffbfdfffbg43/ddg10/dg11/dffffffdg11/dg29/dg51/eeffffdfffff",
  "dfffffcg11/dfffffeg114/eg48/eg17/bg15/eg19/bfffffag130/eg11/eg22/dg29/dfffffdfffffdg11",
  "/dg42/dg35/dg23/cg58/9ffffbg18/ddffff9fffffdfffffdg11/bg36/dfffbg12/edg34/effffbfffffb",
  "fcfffbg19/eg15/bfdg54/eg11/eg17/eg23/e"]

/-- Packed bitset 17 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask17 : Nat := sunMask% [
  "g15/bbffffbbg16/bg17/bbg22/bbg17/bg28/efefffeg11/eg11/efffffffefffefeg15/efffffeg142/b",
  "bfffffbbbg23/bfffbbbg20/bfffffffbg39/efffffeeeffffeg23/eefffeeefffffefffeeg29/eeg130/b",
  "g11/bg29/bg11/bg11/bg262/bbffffffbg10/bg12/bg15/bfffffffbg29/bg130/eeffffeg11/eg11/eee",
  "fffefeffffeg17/eefffeeg18/eg40/eg11/eg11/eg17/efffffeg11/eg21/aeg11/eg10/eg14/effbffbf",
  "feefeffaffffffffbfffeg19/bg22/bffffbbg16/beg16/eg18/bffffbbfffffeg10/eag22/ebffffebbff",
  "feg19/bfffefaffffag12/bfffffffffebafffeeg10/eaafffffeg20/bg17/efeg11/efffafffffefeg17/",
  "eg17/eg22/bffffffbg16/bg11/bbg15/bbg30/bg22/ebfffeeeffffebg22/effffefbfffefffffeefffff",
  "fbfffffbfffffeg17/bg30/affffffffeffffffffbfffbfag14/abffffbffffffbfaffeg20/a"]

/-- Packed bitset 18 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask18 : Nat := sunMask% [
  "g129/eg17/eg11/eg13/eg21/eg143/bg66/bg46/eeg28/eg47/eg131/bg11/bg29/bg286/bbffffffbg10",
  "/bg12/bg15/bfffffffbg29/bg130/eeg16/eg17/effffffeg22/eeg142/eg22/eg23/effeg11/bg23/bg4",
  "5/bg17/eg23/bg17/eg23/ebffffebbfffeg19/bfffefbg27/efafffeeg10/eaafffffeg20/bg17/eg17/a",
  "fffffeg60/bffffffbg16/bg11/bbg16/bg30/bg144/ag17/bfffbfbg14/abffffbffffffbfbffeg20/a"]

/-- Packed bitset 19 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask19 : Nat := sunMask% [
  "g16/bffffbbg16/bg17/bbg22/bg18/bg28/eg17/eg11/efffffffefffefeg15/efffffeg257/eeffffeg2",
  "3/eeffffeeg10/eg29/eeg130/bg11/bg29/bg11/bg274/bbg17/bg12/bg23/bg166/eg11/eg11/eeefffe",
  "feg27/eeg71/eg11/eg23/eg11/eg21/aeg22/eg14/efffffffffefeffag12/eg47/bg17/bg17/eg41/eg2",
  "3/eg11/eg23/efeffffeg22/efefffeg11/eeeg26/bg35/bg66/bffffffbg16/bg11/bbg16/bg30/bg22/e",
  "bffffeeffffebg40/effffffbg11/eg17/bg30/bg17/bfffbfag15/bffffbffffffffaffeg20/b"]

/-- Packed bitset 20 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask20 : Nat := sunMask% [
  "g129/efefffeg11/eg11/eg13/eg15/efffffeg143/bg35/bbbg75/eeg28/eeg11/eg34/eg460/bg31/bg1",
  "5/bfffffffbg160/eeg16/eg11/eeffffeg29/eg72/eg11/eg23/eg11/eg22/eg11/eg10/eg17/bffbffef",
  "feg11/bfffeg65/bg17/eg23/bg17/eg23/effffffbbfffeg19/bfffefbg17/bfffffffffefafffeeg11/b",
  "ffffffeg20/bg17/eg13/efffafffffefeg58/bffffffbg16/bg11/bbg16/bg30/bg22/eg35/effffeffff",
  "fefffffeg19/eg66/bfffbfbg14/ebffffbffffffbfbffeg20/a"]

/-- Packed bitset 21 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask21 : Nat := sunMask% [
  "g129/eg17/eg11/eg29/efffffeg257/efffffeg23/efffffeg10/eeg161/bg11/bg29/bg11/bg275/bfff",
  "fffbg10/bg12/bg23/bg29/bg136/eg11/eg17/effffffeg22/eeg142/eg22/eg23/effeg11/bfffeg19/b",
  "g27/bg17/bg17/eg65/effffffbbfffeg23/effffffag22/efafffeg12/aag62/bg66/bffffffbg16/bg11",
  "/bbg15/bbg30/bg144/ag17/bfffbg16/abffffbg11/eg20/b"]

/-- Packed bitset 22 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask22 : Nat := sunMask% [
  "222f3fffffff5f28f8466f5fffffff08f85f447c7c00281a3bff3b2f281802a89841f83caaaabaf8fa1a44",
  "6cdd5f7dfdffffff002b1f226f3f1ff0184f61f844645ffff119f0601f45747c00e01819f119fae898g12/",
  "22623af8621800e8184f66fcaaff9ffffffffeffbff6f45cfff0fcf2f01ffff1fbf2f03ff6f47cf2f83afb",
  "f119fffffff2f098f2f0f8fff73bfbf719f2f818fff6fefefedff6f65c33bf3fffffff5f20f804203f1f31",
  "3d0020ff54747c802078ffffff0222388fa0bf81213822223eff33392028384f64fc8afabf0823f8f32fff",
  "a3223acf20fc81f83f9f31f981281fc57f7c81201899ff998ba898f3a2fa81203ca322fafd675cffffffcf",
  "64fccffcff812359g108/622fff4020f9ff20f9f46fff5f39ff4028ff4f74ffffffff59fff97135f942f0f",
  "94120ffe2f2fbfd66fdffffffef66ffcafcff6022ff222f3f31311b7f31f9a0211f3f337bffffff64f57d2",
  "22f183ff33bffffff23a3baf0253c22a33af827182f6b187ffffcaff99ff42318733f3f44745e4f32f8fff",
  "fff1f311f40f05f44f67c003ff919f11900711c0fbf9800303fffffffff321808381c5f74fc8af89f003b1",
  "8222fbfffffff5f31ff2028ff3f73bfffffff447cff0020ff9bf99f8aa89f22aabff0f4ff222ffff8229f0",
  "0389f4f64ff8af89fcceeff222f3fffffffff20f888b89f1f311f0020ffcffcfc11391f19f1990020ff02a",
  "f9800223862a23af8fa1a102a1c5f6cfcdbf99fffffffeeef7fc4201ccf20f984249f9f3119c4201ffffff",
  "f842ffa9df1198422f88eaf9884203fe6223aff2a18f6aa3acfecfc8ef89fffffffffafbfff30f8ff20f8f",
  "fa89fff399fffb11ffffefdff2018fff13fffa23affaff8ff2f38ff223aff2218ffff18ff64fcfff89ffff",
  "fffe3af3f41ac184fa0f8ffffff5fb15d61af3f45f47cffe11959f11d61a018c3b1f841a07863a23af9a21",
  "f43a8184fe4fcdbf89f61a21ef3ff3fffffffff60f9f722bfff3119ffad9ff5fc7df12119fffffff32019f",
  "3a2bbf13139f766fff9aa99f1af39fffffffbf9dff9221da26f3f0f62194f60f84f601fff711d00701fc47",
  "47c00e0181df1190060fc22e2bb00e03826e2baf87218806a1f4f64fcfaf99f88ea98faffff2fff5f6ffff",
  "f26ff5fffff5f2aff7f6fff7f22ffdffbff5fa6ff5f62ffff62ff7ff2fffffeff5f22ff5f7ffffffbffdf2",
  "6fffff3fffff3f418fff2faf1f41ffffb3bf5f01ffdfcfcf1f81cf9fb99fff418fbfc98f1f038f3f23afff",
  "25af3fa3afffcfcfffcdff3f23affbffffababafff8fafcbf9ffff99ff8f89ffefffefabf98fbffbffffff",
  "ffbb999f9bdb8fabefaf8ba98fffffffffefcfaf89ffcba99ff2f3ff2623aff2ffaf2223fff333bff263ff",
  "6767efaafbafff7fff2af3af2a2baf2ff3af2263afe667efaaabaff66fefffabff6767e"]

/-- Packed bitset 23 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask23 : Nat := sunMask% [
  "222f3fffffff5f28f8466f5fffffff00f85f447c7c00281a3bff3b2f281802a89801f83caaaabaf8fa1a44",
  "6c5d5f7dfdffffff002b1f226f3f1ff0184f61f844645fff7119f0601f45747c00601819f119fae898g12/",
  "22623af862180068184f66fcaaff9ffffffffaffbff6f45cfff0fcf2f01ffff1fbf2f03ff6f47cf2f03afb",
  "f119fffffff2f098f2f0f8fff33bfbf319f2f818fff6fefefedff6f65c333f3fffffff5f20f800203f1f31",
  "3d0020ff54747c002078ffffff0222380fa0bf01213822223eff33392028384f64fc8afabf0023f8f32fff",
  "a3223acf20fc81f03f9f31f981201fc57f7c81201899ff198ba898f3a2fa81203ca322fafd675cffffffcf",
  "64fccffcff812359g108/622fff4020f9ff20f9f46fff5f31ff4020ff4f74ffffffff59fff97131f942f0f",
  "94120ff62f2fbfd66fdffffff6f66ffcaf8ff6022ff222f3f31311b7f31f920211f3f333bffffff64757d2",
  "22f183ff33bffffff23a3baf0213c22233af823182f2b187ffffcaff99ff02318333f3f44745e4f32f8fff",
  "fff1f311f00f05f44f67c003ff919f11900311c0fbf9800303fffffffff321800381c5f74fc8af89f00331",
  "8222fbfffffff5f31ff2020ff3f33bfffffff4474ff0020ff9bf99f8aa89f22a2bff0f0ff222ffff8229f0",
  "0389f4f64ff8af89fcceeff222f3fffffffff20f888b89f1f311f0020ffcffcfc11311f19f1190020ff02a",
  "f9800223822223af8f21a102a1c5f64fc9bf99fffffffe66f7f84201ccf20f984201f9f311984201ffffff",
  "f842ffa9df1198422f886af9884203fa6223aff2218f62a3acfecfc8ef89fffffffffafbfff30f8ff20f8f",
  "fa89fff311fff311ffffefdff2018fff13fff223affaff8ff2f38ff223aff2218ffff18ff64fcfff89ffff",
  "fff63af3f41a0184fa0f8ffffff5fb11d61af3f45f47cffa11959f11d61a01843b1f841a07863a23af9a21",
  "f43a8184fe4fcdbf89f61a21ef3ff3fffffffff20f9f3223fff3119ffa99ff5f47df12119fffffff32019f",
  "3a2bbf13139f766fff9aa99f12f39fffffffbf9dff1221d226f3f0f62194f60f80f601fff711d00701f447",
  "47c00601819f1190060fc22e2bb00603822623af87218006a1f4f64fcfaf99f88ea98faffff2fff5f6ffff",
  "f22ff5fffff5f22ff7f6fff7f22ff5ffbff5f22ff5f22ffff22ff7ff2fffffaff5f22ff5f7ffffffbffdf2",
  "2fffff3fffff3f018fff2faf1f01ffff33bf1f01ffdfcfcf1f01cf9fb99fff018fbf898f1f038f3f23afff",
  "25af3fa3afff4fcfffcdff3f23affbffffababafff8faf8bf9fffb99ff8b89ffefffefabf98fbfbbffffff",
  "ffbb999f9b9b8fabafaf8ba98fffffffffefcfaf89ff8ba99ff2f3ff2223aff2ffaf2223fff333bff223ff",
  "6767efaafbafff77ff22f3af2a2baf2ff3af2223afe667efaaabaff66fefffabff6767e"]

/-- Packed bitset 24 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask24 : Nat := sunMask% [
  "ffafbg15/7f7g10/affff7c7cff28ffffff3fffffffffeddcfffdffffaebffffffeff6fddg14/2f5f7f7ff",
  "fffffff4f6ffe5f75fffff5fdff66ffdffcfc4fe4fffff7g22/66feff66fe6ffffcffffffeg137/9fbfbf9",
  "fbbbd9faaffdffefcffeeg16/efffbfbbfbffaebeffbbfbffafbag12/8faffbffffffafff3acffffc9fff3",
  "f9ff3f9bg16/bffffbbfffffffff3fabffbfffff6fafff7feg18/9fff5g115/dffffdff35f9ff7fff7f3bf",
  "ffffbffdf7dffffffff7ffffbffffff5ff1f95f39fffff7fbff7g21/7f3fff6f6fff3fff5b7f75f9bf751f",
  "3f737bffffff6ff57f2feff9fff33bffffff6feffaff6dfeffff3aff77ff2f6f19g14/ef1a7f7fbf6fff7e",
  "4f7ff8ffffff5f71ff5ff0ff4ff67c0f7fff7ff37bffffff4fffda0f7ag14/0f7f1cffffffcffcdf0fff1a",
  "2f3fffffffff5fb5ff3f3dg14/4f7cff0f20fffffbbfffffff7faffffffcg11/2ff0f3f9fffffff9ff89fc",
  "fefffafag11/26fddfffdf1f331f1f26ffcffefd1fbfff7ff3bfffffffffbffdcfaaffffa73ffffaffff2f",
  "1dffffffdffbbfffffffefffffcfff1ccffff99ff59f9ff3f9dff0g18/7fffffffcfffd8cff8ffffff3aff",
  "faffffffbbffffff8ff89g11/bffffffefff6fefffffffffbbffff3fffffefffff2fffff33g12/efffffef",
  "ff67efffafeffff3eg10/bfffffffffbg11/bdfbffffffffb9fd7fbfffdffffdfff9f97ffbffffffffdfb9",
  "f9ffb9fbffbffbffbbff5fbff9ffffffdfffff7fbfffffffbfffffffff64f9ffb7bfff3119ffadfffffcfd",
  "ff21f9g21/9fbffeeffffbbfbffaff9fffffffff9dfff6f5fefffff5fffff6ff6ff5ff55ffff77f5ff6ffe",
  "ffeffdffcg14/6ff7ff4ffcfffff7fffff6ffcfff7g10/ddfcg11/6fff5g11/7fffffff7fffff6fff7feg1",
  "7/7fffff6g17/eg15/df6g15/1ffff7fffff5fffffbfffff3fffffdfffff9fffffbg11/ddffff9ffffffbf",
  "fff3ffffff7g10/ddfffff3fffbfffffffbafffcfaffbfbffffbbffff8g10/bff9ffffbg15/bffbffbffef",
  "fbbfag15/9ffffbfbbffafbfffffbbff2ffbff373fff333bff26ffff76ffffaffbfff7g10/a3fbfffffbff",
  "26fbff66ffffffbbfffffffffabfff7f7f"]

/-- Packed bitset 25 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask25 : Nat := sunMask% [
  "g33/affff7c7g11/3fffffffffedg10/bfbg43/eg14/5fdfffffffffeff6ff4fffff7g22/77fffff6feeg1",
  "1/eg149/9feffffffeg26/bfbbfbffbfbfffbfffffafbg13/dffffbffffffafffbacg11/9ff3f9g22/bg12",
  "/ebffffffff6fafff7g20/dg119/dffffdfffdffffffff7f3bfffffbffff7dffffffff7g11/dff9fd7f3bf",
  "ffff7g26/7g11/bffffbg12/3f73fbg12/3ffffbg12/effffaff7g15/af6f3g17/3bffffffeffffecg11/7",
  "f7fff5fffffffff7f0fffff7fff7bffffffcfffda3f7ag14/af7fbg13/5fff1bg12/dffdg23/cff0ff1fff",
  "fffbfffffffffag18/2g17/effdg19/eeffffffff5f33df5f6ffffffeff5fffff7fffbg13/efabffffaf3f",
  "fffaffffaf1g10/bbg13/cffffceg11/bff3fbdff0g18/7fffffffcfffd8g10/3afffbffffffbfffffffaf",
  "fabg18/eg15/bbg10/efffff2fffff3bg12/efffffefffefefffffeffffbg11/bg22/dg10/b9fdg15/9f9g",
  "12/dfb9f9ffbbfbffffffffbbffdfbg36/cg11/b9ffffdfffffcfffffdfdg21/bfbfffefffffffbg15/bg1",
  "4/dffffffffeg11/7ff5ff6fffffeffdffcg14/efffff6ffefffff7fffff6ffcfff7g13/dg11/eg23/7fff",
  "ffffff7g25/6g51/bg16/bfffff3fffffdfffff9fffffbg11/ddffffbffffffbffff3g24/bg11/bffffcg1",
  "1/bbffff8g18/bg15/bfffffbfffffbg25/bg33/eg29/eg11/eg33/"]

/-- Packed bitset 26 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask26 : Nat := sunMask% [
  "g22/7g17/7g65/5g13/effffe7ff5fffff5fffff6fffffeff6ff4fffff7g32/effffeffffffeg143/9ffbf",
  "dfffbg11/eg23/bfbg17/eg17/bffffffafff3afffffcdfffff9ffff9g23/bg23/eg24/9fff5g115/dffff",
  "dfffffdffffff7g38/1fffffbfffffffbg24/7g11/3fff7bg10/7fbffbfbg10/7f3g17/eg10/effff3afff",
  "fffefff7g17/7g11/7efffffdfffffffff9fffff1fffff67g10/3g12/dffffeg18/5eg16/1g13/dfffff7g",
  "23/0ff1fffffbffffffff7g23/cfffdg10/effdg23/dfffdf5fffdg13/1g33/3g11/5g11/bg13/cfff5cef",
  "ffffdff5dg10/0g26/cfffdg11/3ag21/abg18/efffffefffffffffbfffff3g11/2g25/efffffeg22/bg34",
  "/9g17/dg14/dff9fffffbg32/7g20/efffff7fffff7g17/3g23/bg36/5fffffff5g15/5g19/dg17/7g23/d",
  "g17/dg11/7fff7g11/7g37/7g23/eg141/bafffefefffffffffbfffff8g73/bg21/7g29/7g47/effffff7f"]

/-- Packed bitset 27 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask27 : Nat := sunMask% [
  "g33/bfffffdg23/dg24/dg19/7g11/eg14/5g11/efe4ff6fffff7g23/6ffffffff6ffffeffffffeg143/9f",
  "fbfd9ffffffffefcg33/efeg11/ag17/bffffffaffffacg11/9ff7f9g45/6fag24/9fff5g115/dffffdg12",
  "/7ffffffffbfffffdg13/bfffffffff9g11/7fbg24/7g11/bffffbg12/3ffbfbg17/bg12/effffbg10/7af",
  "fffff2ffffbg16/7bg11/eg15/bg11/e7cfffffffffbg12/dbg23/eg16/5g13/dffdg26/1ff0fffffbg47/",
  "effdg29/5ffbdf5g11/5ffffffff3g24/7g11/5g25/cffffceg11/bff3fbdff0g26/cffff9g11/ag11/bff",
  "ffffaffag19/eg27/efffff2fffffbg23/6feg45/dg11/9ff7g10/dfffdg14/dff9fbg11/bg24/7g33/dg1",
  "2/dfffff9g41/9g18/efffffdg23/5g11/dg17/eg23/cg17/cg35/7g71/6g128/eg11/bfffff8g101/7fff",
  "ff6fffff6g11/7g23/6g30/7f"]

/-- Packed bitset 28 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask28 : Nat := sunMask% [
  "g22/7g17/7g11/7g11/dg55/6ffffe7ff5fffff5fffff7ffffffff7ff5fffff7g25/effffffeffffefffff",
  "feg149/9ffag11/eg23/bfbg17/ag12/dffffbffffffafff3acffffcffffff9ff3f9g47/eg24/dg119/dff",
  "ffdfffff9ffffff7ffbg20/7ffffbffffff5ff5fffff9fffffffbg24/7g11/3fff7b7ff5f9bffddfbff3fb",
  "g12/3ffffffff37bg30/bfff1bg16/dfffffffefff7eeffffbg18/efff7fafffffffff7fffffffefffffff",
  "fag18/bg17/bg13/5ff5ff3g17/6ffeff2ff1fffffbffffffff7g23/8fffdg10/cdfdg23/dfffdf5fff5f1",
  "fffffefffff1fffff7g39/1fffffffdfffbg13/cfff7ceffffffff7fffff7ffdff6g26/eg15/7eg18/cffe",
  "dg18/efff6fefffffffffbg17/2fffff3g19/efffffeg10/beg10/bg22/dg11/9g17/dg14/dffdfffffbg2",
  "6/dg26/cffffffbffffd5ffffdg35/9g29/9dg13/5ffffffffeff5ffd7fffff7f5fffffefffffdffcg14/6",
  "ffffffffeg14/cfff7g10/ddg29/7fffffff7fffffefffffeg17/7g23/eg141/bbfffcfbfffffffffbffff",
  "fbg65/9ffffffbbg11/bfffffbfffffffffbfbg41/bfffffbg11/bg18/"]

/-- Packed bitset 29 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask29 : Nat := sunMask% [
  "g22/7ffffffffbfffff7ff7ffbg23/7g17/7g17/3ff7g13/effffe7ffdfffff1fbf2f2fffff6ff2ff0g27/",
  "6fffaffffff67fffeffffffaag19/c5cfffcfffffd7ffff3fbfff2bffff67efff8fffffffbg10/dffff5fb",
  "ffff7g11/5g10/efffff67g28/bfdfffaffffffffcffeg23/bfbfeg15/effffff8efffffefbfbffffffeff",
  "e3ffffeffdffdg12/9fffff7f8ffffffbg22/eg23/dffdfff3f77g140/2fbg15/bg11/6f5fff3f3ffe6fff",
  "bg18/cafdfff2f3ffffffff7ffd5ffffdfdffff5ffff7fffffffffef77feeg16/effffffff5ffefff7efff",
  "fff6fffdefffffffffdfffef77ffffffff7ff7ffffffdg13/7f3dffff77ffffffffbg14/dg23/7g14/7ff3",
  "g13/dfffff7ffffffff3g14/4ff5g14/6g11/eg11/4fffdfffffff8ffcg26/dfffdg19/1g18/6ffdff7fff",
  "fe6ffbffffffff7ffdfffffffdg17/c7fc5ceffeffdffddffffffff7f29fffffffag21/dfffffffe7ff3af",
  "ffffff7ff7g10/8g17/afafffffefffffffffbfffff3bg10/2g31/eg57/7fff3ffbff7ff7ffff5fffbg10/",
  "dffdfff3f5g33/3f7bg16/dg11/5g15/bf1g15/3f6fff3f1g29/dfffff6ffffffff5fff5dffffff5fff5ff",
  "ffffff7fffff7ff7f5g17/7g12/7g46/efffff7fff7fffff7ffeg10/aafffffbg10/73fffff3g16/6g18/6",
  "g121/bbafffcfefffffffff9dffbfbdffffffffbg23/bfdg27/bfffffffffbfffffffffabbg21/6bffffff",
  "ffag23/bfffbg27/bfffff67f"]

/-- Packed bitset 30 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask30 : Nat := sunMask% [
  "g22/7g83/7g13/effffe7ffffffff1fffff3ffffffff2ff1g38/6ffffeffffffag21/dcfffdg11/7fffff3",
  "bffff7g48/dg46/bfdfffbg11/eg43/effffffbg17/efff3fffffffdg15/9g71/7g172/5g50/7fff7g11/7",
  "g17/7g35/7fffffff7g21/7g11/7ffffffdg15/3dffff77g23/dg23/7g17/bg13/dfffff7g23/4ff5g14/6",
  "g23/4fffdfffffffaffeg26/dfffdg19/1g33/bg11/dg25/cfff5cefffffdfffdg10/2g30/dg11/3eg10/7",
  "g10/ag19/efffffefffffffffbfffff3bg10/6g31/eg64/bg25/dg45/bg28/7g17/3g17/7g50/5fff5dfff",
  "fff5fff5g19/dg17/7g65/7fff7g19/eg17/7g23/eg141/befffefefffffffffbfffffbg180/7f"]

/-- Packed bitset 31 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask31 : Nat := sunMask% [
  "g126/7g12/2f2ffffffff2ff2g27/efffeffffff67fffeffffffbag19/efefffcg17/2g71/6g35/affffff",
  "ffcffeg27/eg22/bffffffefbg11/efffffeg89/7g141/2g17/bg23/6g22/eefffff2f7g117/7g23/7f3ff",
  "fff7fffffffffbg53/7g16/dfffff7g23/4ff7g14/7g23/4g11/ag53/1g42/7g28/e7fefeeffeg15/7f3ff",
  "ffffffag30/7fffefffffff7g13/bg17/efeg21/3g11/6g31/eg61/3g17/bg10/dg42/3g19/dg27/bfbg17",
  "/eg41/effffffff7g11/5g12/7g10/dg17/7g12/7g52/7g12/eg11/bfffffbg10/7g23/eg18/6g121/bfef",
  "ffcg15/bfbfffffffffbg172/"]

/-- Packed bitset 32 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask32 : Nat := sunMask% [
  "g120/efffff7g12/2f2ffffffff2ff2g27/eg10/67fffeffffffbag19/efefffcg17/2fffff7fffffag53/",
  "eg41/bg11/eg27/eg15/effffffaffffffeg13/eg237/2fbg15/bg11/6f5g32/eefffffag41/effffeeg33",
  "/effffffeg18/eg11/7g23/7f7fffff7fffffffffbg70/dg29/cff7g26/eg23/affeg50/1g30/7g11/7g34",
  "/effeffdg12/7f2g38/e7fffefffffff7g13/ag17/afeg21/3g11/6g31/eg61/3fffff7g11/bg53/3g47/b",
  "fbg15/3feg170/7g23/ag17/7g23/7g140/bfeg19/bfbg63/bg118/"]

/-- Packed bitset 33 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask33 : Nat := sunMask% [
  "g22/7g17/7g85/7ffdg11/7fffff7ff6ff7g31/effffffeffffeffffffeg20/e5efffcfffffd7g10/6g35/",
  "5g18/5g16/7g35/effffffffcffeg43/effffffdg17/effe7ffffeffdffdg12/dfffff7g55/dffdfffff7g",
  "179/7g35/7ffffffff7fff5ffffdffffffdg46/5ffffff7g11/dg16/7g12/7g22/7fffff77g47/7g31/dff",
  "fff7g23/6ff7g14/6g23/cg11/cg29/dfffdg19/5g21/dg23/dfffffffdg17/cffe5eeffeffdffddg10/7g",
  "42/7eg10/7g10/dg17/efeg21/7g11/6g31/eg75/7g14/dffdfffff5g35/7g17/dg29/7g17/7fffff5g29/",
  "dfffff7ffffffff5fff5fffffff5fff5g17/7f5g17/7g59/efffff7g23/eg17/7g23/eg142/efffcg53/dg",
  "47/eg98/"]

/-- Packed bitset 34 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask34 : Nat := sunMask% [
  "g31/bff5fffffff9bfffafbg10/9bg23/7ffdddffffdffffff83ff1g13/effffefffffffff1fbf2f0fffff",
  "ffe0ff2fffff3fbg18/36f7ffffffff6ffffe7ff7feaag142/9ffbbffffbg11/eg17/bbffffffffeffbeg1",
  "1/edg12/afffbffffffe3ff3afffffdffffff9ffff9ffff1fffffff8fff19g24/a7f7fag12/dff7fcfffff",
  "f93ff59g125/dffffff7ffffff2f8fffffefffffffffbg11/2f1g11/7fbg18/eaffff6ag10/b3ff7bg12/3",
  "ffbfffffffff6ff7f3afffag12/a3fbffffffff7fff7affffff6ffffe7fffffbffffff6ff7bfffffff6ff5",
  "efffffcfffffffff1dff6f45ffff67efffffffbfbg12/9g23/5cfff7fcg10/1g13/dffdg26/1ff0fffffbf",
  "fffffff7g11/3g11/5fffdfffffffbffaffdg29/1ff1dg13/1ff91g29/3g11/5f5ffdg20/c6ff7ceffeg15",
  "/6f03g16/7ffffffff8effbfffffffe6f73afffffff7ff7fffffffaefag19/efffffeg10/bffff33ffffef",
  "ffff63g28/77eg10/7g29/19dffffdffffff5ffffff3ffbff7ff7fffff5ffbg10/dg15/bbg12/7g11/73ff",
  "bg18/dfffffffff7f9ffffbffffe7ffbf319g13/3f3bg24/dg16/5dg136/dfffff7fffffffag17/7g23/7f",
  "ffff7g11/2g123/bafffffefffffffffbbffaf89ffeffffffffdeg13/bf99ffffffffeg21/cfbfffffeffd",
  "9g10/7g23/7g71/7f"]

/-- Packed bitset 35 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask35 : Nat := sunMask% [
  "g89/dg30/effffefffffffff1fbg11/e0ff2fffff3g20/bff7ffffffff6ffffeffffffag143/9g52/eg11/",
  "eg17/bg11/afffffdg11/9g45/7feg155/dg15/9g29/1g38/7g11/bg17/bffbg35/bg13/affffff6g22/bg",
  "11/efffffcfffffffff3fffff4fffff6feg81/dg26/1ff0fffffbffffffff7g11/bg23/bffaffdg29/dffd",
  "g14/5g80/eg17/0g17/7g25/ag21/ag19/efffffeg21/efffff6g29/7feg107/bg24/7g94/dg17/dg168/7",
  "g23/7g17/6g124/afffffefffffffffbfffff8g73/9g108/"]

/-- Packed bitset 36 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask36 : Nat := sunMask% [
  "g89/dg30/effffefffffffff1fff3f2fffffffe0ffffffff7g32/6ffffeffffffbbg191/eg15/eg13/ag79",
  "/7g171/2fbg15/bg11/efdg11/7g27/ag11/3g29/6fffffag17/bg15/effffff6ffffeffffffbffffff6g1",
  "1/7fffefffffcg13/7f7fffff6fffffffffbfbg37/cg30/dffdg26/dffffffffbg20/bg23/bffeg35/7g14",
  "/1g77/effeg15/7f2g17/7ffffffffdg11/e7f7fefffffff7g13/ag19/efffffeg15/3fffffeg35/7feg61",
  "/3fffff7g11/bg53/3g21/dg11/dg13/bg17/bg27/dg168/ag41/7g158/bfffbfbg63/bg118/"]

/-- Packed bitset 37 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask37 : Nat := sunMask% [
  "g60/dg28/dg30/eg14/1g13/e0ffffffff3g20/3ff7ffffffff6ffffefffffebg143/9g48/eg15/eg13/bg",
  "77/7f7g171/2fffffffefffffffffbg11/ef9g32/ebffff7bg41/6fffffffffeg12/bg16/effffff6ffffe",
  "g13/7g31/5fff6fffffff6feg51/7fcg27/dg26/dffffffffbg20/bg23/bffeg50/1g80/eg15/7g19/7g21",
  "/7f7fefffffff7g13/ag47/eg35/7feg132/7g52/dg41/dg210/7g17/7g140/bfffbg15/eg13/bf9g31/ef",
  "bg118/"]

/-- Packed bitset 38 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask38 : Nat := sunMask% [
  "g89/dg16/7g13/effffefffffffff1fbfff2ffffffff0ff2fffff7g23/7ffffffff6ffffeffffffag143/9",
  "ffbfffffbg11/eg30/bg12/eg17/bg10/3g23/9g40/7g30/7g133/7ffffffffbg29/1g11/7fbg24/7g11/b",
  "fff7bg12/3ffbg12/7fbg17/eg15/7affffff6g21/7g11/7efffffcfffffffff9fffff7dffff67efffffff",
  "ffbg12/dg23/5cg16/3g13/dg29/5ff4fffffbffffffff7g23/5fffdfffffffbffag32/7ff7g14/1g33/bg",
  "11/dg25/cfff7ceg20/2g26/cg15/3ag21/ag19/efffffeg15/3bffffefffff6g29/7feg54/7fffffffffb",
  "fffff7g61/7fffbg18/dfffffffff7f9g15/3g17/3g25/dg168/eg17/7g23/7g141/bafffffefffffffffb",
  "fffffag73/bg106/7f"]

/-- Packed bitset 39 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask39 : Nat := sunMask% [
  "g17/cffff5g11/dfffff7g11/7g11/dffffffdg34/dg18/e7ff5fffff1fffff7ff7ff7ff2ff1ffbff3g25/",
  "effffffaffdfeffffffag20/e5cfffdfdfff81ffff7fffff2bffff67ffff9ffffff7g16/cfdg15/91eg10/",
  "dffff7dg16/efcfffffffff3fd1ff2ff7ff6ffcff4g23/bg17/9feffffff9ffbff5ffbffffffffaffa3eff",
  "fcff9ffcbfffffffbfff9fffff7fffffffbg20/8fffffffeg18/dffdff9ff3dg115/5ffffdfffffdffffff",
  "fffbg20/7g11/5ff5fffff9g32/7ff3ffffffff7fff5f7ffdfdfff55ffff7g14/7ffffffff77g16/dfffff",
  "f7g11/5g16/7dfffffffeffe7feg20/3ffeff77fafffffbff37fffffffeffffffffeg14/effb3effffffff",
  "fbbfffffbg13/5fffff3ffafffff3ffffffff6ffeff2ff3ffbffbffffffff6g23/8ffbdfffffffcfffdfdg",
  "23/dfffdfffff5f3fffffefffff1fffff7g27/3fffffff9fff1fffffffdfff9g13/cffe5cefffff9ff59ff",
  "ff35ddff2g26/eg15/3eg10/3g10/99g16/afefffffeffffbffffbfffff3bg10/2fffff37g23/3eg10/3ef",
  "ffffffffbbg34/1ff7g14/5ff7ff3ffffffffdffdfffff9g14/dff9ffffffffdffbff7ff3g17/dfffff7bf",
  "fff57fffff9g10/3g17/7fffff9g29/9dffff39fffffff5fff5d6fffff5ffd5fffff7f5fffffefff7f4ffc",
  "ff7g11/6g23/dg14/ddg19/efffff7fff7fffffff7g11/6g17/7g23/eg140/abefffcfefffffffff9fffff",
  "bg35/dfdg27/9g17/abg10/afffffbffffffbffffeg47/bbg10/bbfffffff"]

/-- Packed bitset 40 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask40 : Nat := sunMask% [
  "g22/5g17/7g11/7g11/dg41/dg18/e7ffdfffff1fffff7ffffffff3ff1ffbff3g25/effffffaffffeg153/",
  "7fffff6ff7ff7fffff6g56/dg11/bfff3fffffffdg21/7fffffffbg53/9fffdg115/dffffdfffffdffffff",
  "fffbg20/7g11/5ff5fffff9g44/7fff5f7ffdfdfffddffff7g14/7ffffffff77g35/5g17/dg11/7g22/bff",
  "ffff7fbfffffbfff7g35/3g17/bg13/7fffff3ffefffff3ffffffff6fffff2ff3fffffbffffffff7g23/8f",
  "ffdg11/dfdg23/dfffdfffff5fffffffefffff1fffff7g39/1g11/dg13/cfff5cefffffdfffdffff7fdfff",
  "6g26/eg15/7eg22/dg18/efffffeffffbffffbg17/2fffff37g23/3eg10/3eg45/9g17/dg14/dffdfffffb",
  "g14/dg45/bfffff7g77/9fffffff5fff5d6fffff5ffd7fffff7fffffffefffffdffcff7g11/6g23/dg15/d",
  "g19/eg29/6g17/7g23/eg141/befffffefffffffffdg41/dg29/dg18/bg16/bg60/bg19/"]

/-- Packed bitset 41 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask41 : Nat := sunMask% [
  "g22/7g17/7g23/dg41/dg18/e7ffdg11/7fffff7ff7ff5g31/effffffeffffeg28/5efffdfffffd7g10/7g",
  "35/dg18/5eg15/7dg34/effffffffcffeg68/effffffffeffdffdg12/dg34/dg29/dg133/dg87/7fffffff",
  "f7fff5f7ffdfdffff5g46/dffffff7g11/5g16/7dg11/7g22/7fffff77g47/7g31/7fffff7g23/6ff7g14/",
  "7g23/cg41/dfffdg19/5g45/5g25/cfff5eefffffdffddg10/7g42/7eg10/7g10/dg19/efffffeg15/7g11",
  "/6g30/7eg10/7g64/5g14/dffdfffffdg35/7g17/dg29/7g17/7fffffdg29/dfffff7ffffffff5fff5f6ff",
  "fff5fff5g17/7f5g17/eg59/efffff7g23/eg17/7g23/eg142/efffcfeg51/dg146/"]

/-- Packed bitset 42 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask42 : Nat := sunMask% [
  "g22/7g17/7g23/dg41/dg18/e7ffdfffff1fffff7fffff7ff2ff1fffff7g25/effffffeffffeffffffag14",
  "6/bfdfffag11/eg23/bg19/effffffdg17/efff3fffffffdg21/7g61/9fffdg115/dffffdfffffdg45/5ff",
  "fffbg44/7fff5ffffdfdffff5ffff7g14/7ffffffff7g17/dffffff7g11/5g17/dg11/7g22/3fffff77g10",
  "/bg36/7g17/bg13/dfffff7ffffffff3g14/6ff7fffffbffffffff7g23/cfffdfffffffdfffdg25/dfffdg",
  "19/1g33/3g11/5fffffffdfff9g13/cfff5cefffffdffddg10/2g26/eg15/3eg10/7g10/9bg18/efffffef",
  "ffffffffbfffff3g11/2g30/7eg10/7g11/bg34/9g17/dfffffbffffffffdffdfffff9g26/dg38/7g17/3g",
  "17/7fffffbg30/dfffffdfffffff5fff5dffffff5fff5fffff7g13/dg17/7g39/dg25/7fff7g19/eg17/7g",
  "23/eg141/befffcfefffffffffbfffffbg35/dg48/bg88/bbfffffff"]

/-- Packed bitset 43 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask43 : Nat := sunMask% [
  "g40/7g11/7g11/dffffffdg34/dg18/e7ffdg11/7ff7ff7ff7ff5g31/effffffeffffeg27/e7eg21/6g54/",
  "7g34/eg17/6ff7ff7ffcg59/dg15/7fffffffdg21/7g61/dff7dg126/dg102/7ffffdfffdg30/7g16/dfff",
  "fff7g11/5g16/7dg11/7g22/7fffff77g47/7g31/7fffff7g17/6fffff6ff7g14/7g23/cg15/dg25/dg23/",
  "5fffff7g39/5g28/e5eefffffdg14/7g42/7eg10/7g11/dg16/efeg33/7ffffff7g23/7eg10/7g64/dg17/",
  "dg20/dg123/dfffffdg11/5g29/7ffffeg54/dg19/efffff7g23/eg17/7g23/eg142/efffffeg51/dfdg27",
  "/dg116/"]

/-- Packed bitset 44 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask44 : Nat := sunMask% [
  "caa8c8cffff8666f6fe2226a533fdd422048f664fc42f248f330f842f2cfcaa8f87f3d59cfa8fa4230c842",
  "6c58f331f9f3f3ffffffff0160f889fff8656fff4d65fcf1f1fdfffffff5f6fc01f2f8ff60f81ffff98be8",
  "ff7f79f98160ff41f0f809f8f8fbf9f9a3f3g116/4ce44c88ffc8fceccfffffff1975df882f48fcecdcfff",
  "ffffd64fc0af44888acca2f2d48c8acea0f35c81f2c48fd3ffffaf66ff82e49ffffff88ffc8ecefcff8224",
  "81133dd00a248ffffff20f25ff522f891ff59aaaaea2faa4f80226a4132cf00fe48f577fdffffff1173799",
  "f315fbfffefef644fffffff9f31df8fa2cfffe4ff8ff0cfff30ff8ff04fffedcfef6d4f8f206f8f20ff9f3",
  "95fffb9ffbffb7f8f224ff4204f88ffc964644faf226b5131dd00204bff644f0ff049f124f911f15988a8c",
  "92f2849g19/139f9aaff6f00224bffffffccffceffffff8028c81531dd0220d8f474cc00f0f8f520f810f0",
  "c888b8c8ff6cccf2f0ea4224c8202cf8f131f9a2faef0822c8ffffff88ffc864646f00f0f8f333ff44f64c",
  "f4f44c00f0f8ff20f822f26e89a8ca2faa4f802f6a0028c8fffffff533f9e7f66f043a48133048bbffdb76",
  "644f1228f8ffffff12aff8f6644c13f048f360f812f1689ba8c8ff2a48b22f6a12f0c8fffffff333fbb2f2",
  "6f9faaca11b15dcdffcc64644f00344d1139df006ffcf4f44c01f05ff128fcg14/284cf02f6e00f0cc002e",
  "4cf531fda2f26f20324cffffff88ffe8e6f66fa2f26a11f3fd00f0f8fcfcedfffffff5f4fc08f2f888fff8",
  "2ff86888faea0ff1ff33fbfbf1f1f9a2f26f00f26cafaaeefffffeefffefffffffbfbfffaf2f6efff66f2f",
  "f26fffa2ff3fff6eafabfe2f2a6eef666e6f27ee3f6a6eff3bffaff26fffffff8fa8c9ffffc8fffdff8faf",
  "ca9fb9ddafafeaffecccfff9c8ffaff88ff8c88fa9c8bfb9d98fa8ea8fafcf9fb9ddffb9f9fffaefafaaea",
  "f8ff5fafffffefff5f9aff5ff9ffdf88ff7fffff5fa8ffdff9ffff98ff5f8fffffbfff5f89ffff89ffdf98",
  "fffffdffffefff7f88ff5fcf214fcfffff6f6e6fff214f7f33ff4f324fffeecf5ff04fffa8ff4ff14fcfa8",
  "cfffa85fef236f4f20cfcfa8cfff33fffff37fcfaacfffffffcfffcfffffffcf60485f73df4f6448ff644c",
  "fff76aff60f9dff8e8dff9f96f6a6acfe8ea4f64cc6f7848ffffffeff67f4f6fcaf068498affc974644f00",
  "30f91331dd00204bff744d00f04df120f9f1f04998a8eb2f284d88e8eb0020cb222a6bf131f9aff66f02fa",
  "49ff20fcffffeafff4cfffa8caff7bffff2048fff66cfff44eff20f8fff26affa8c8ff2848ff2ffaff2fc8",
  "ffffffff31f9fff26fff2f4f41234acbffca65744f49204a5131dfff644bf5745e49ffcaf120faffffffc9",
  "a8ca6ff84ac324fe4120da49b84af131fbe7f26fc1224a"]

/-- Packed bitset 45 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask45 : Nat := sunMask% [
  "caa8c8cffff8666f6f62226a533fdd422048f664fc42f248f330f842f24fcaa8f87f3959cfa8fa4230c842",
  "2858f331f9f3f37fffffff0160f889fff8656fff4565fcf171fdfffffff5f6fc01f2f8ff60f81ffff98be8",
  "ff3f79f98160ff01f0f801f8f8fbf9f9a3f3g116/4c644c88ffc8fceccfffffff1935df082f48fcecdcfff",
  "ffffd64fc08f44888acca2f2d4888acea0f35c81f2c48f93ffffaf66ff82649ffffff88ffc8ecefcff0224",
  "81133dd002248ffffff00f25ff122f811ff59aaaaea2f2a4f80226a0132cf00fa48f577fdffffff1133799",
  "f315fbfffefef644fffffff9f31df8f224fff64ff8ff04fff30ff8ff04fffedcfef6d4f8f206f8f20ff9f3",
  "95fffb9ffbff37f8f224ff0204f88ffc964644f2f226b1131dd00204bff644f0ff049f120f911f15988a8c",
  "92f2849g19/131f9a2ff6f00224bffffffccffceffffff0020c81131dd0020d8f474cc00f0f8f120f810f0",
  "c888b8c8ff6cccf2f0ea0220c80028f8f131f9a2f2ef0022c8ffffff88ffc864646f00f0f8f333ff44f64c",
  "f4f44c00f0f8ff20f822f26a89a8ca2f2a4f802f6a0020c8fffffff133f9e7f66f0032481330489bffdb76",
  "644f1220f8ffffff122ff8f6644c13f048f320f812f1689ba8c8ff2a48922f6a12f0c8fffffff333fbb2f2",
  "6f9faaca11315dcdffcc64644f00304d1131df002ffcf4f44c01f05ff120fcg14/284cf02f6e00f0cc002a",
  "4cf131fda2f26f00324cffffff88ffe866f66f22f26a11f3fd00f078fcfcedfffffff5f4fc00f2f888fff8",
  "2ff86888faea0ff1ff33fbfbf1f1f9a2f26f00f268afaaeefffffeefffefffffffbfbfff2f2f6efff66f2f",
  "f26fff22ff3fff6eafabfe2f2a6eef666e2f23ee3f2a6eff33ffaff26fffffff8fa8c9ffffc8fffdff8faf",
  "ca9fb9ddafafeaffecccfff9c8ffaff88ff8c88fa9c8bfb9d98fa8ea8fafcf9fb9d9ffb9f9fffaefafaaea",
  "f8ff5fafffffefff5f98ff5ff9ffdf88ff7fffff5f88ff5ff9ffff98ff5f8fffffbfff5f89ffff89ffdf98",
  "fffffdffffefff7f88ff5f4f214fcfffff6f666fff214f7f33ff4f324fffeecf5ff04fffa8ff4ff14fcfa8",
  "cfff285fef236f4f20cfcfa8cfff33fffff37fcfaacfffffffcfffcfffffff4f60485f73df4f6048ff644c",
  "fff36aff60f9dff8e8dff9f96f6a6acfe8ea4f64cc4f7848ffffffeff67f4f6f4af0204988ffc974644f00",
  "30f91131dd00204bff744d00f049f120f9f1f04998a8eb2f284988a8eb0020cb222a6bf131f9aff26f02f2",
  "49ff20f8ffffeafff44fffa8caff33ffff2048fff66cfff44eff20f8fff26affa8c8ff2848ff2ffaff2fc8",
  "ffffffff31f9fff26fff2f4f41234ac9ffca65744f41204a5131dfff204bf5745e41ff4af120faffffffc9",
  "a8ca6ff84ac320fa4120da41384af131fbe3f26f41224a"]

/-- Packed bitset 46 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask46 : Nat := sunMask% [
  "fabacffffffffeg14/dg14/eff6ffff3fff6f3efffbg18/2fff6fc7ffffffff7f7fffffffff57g10/dg25/",
  "eg10/7g22/5f5fffff6fffdfcg129/dff5g10/ddg14/dfffffffdfffffffffd77fffff55fffffdg16/7fff",
  "ffd7g17/5g17/dg11/dg17/7fff3fffffff5g17/7fff7fffffff7g21/3b5g11/dg10/9dffff6fffffdffff",
  "f8efff77fffff24g21/73fffffd7g11/7fffb64g14/efcfffffffffdfdfff8f4fffff4fffffdffffbffffd",
  "f5ffffbg34/afffffab7g27/df9fff3f1ffff7cfff4f8ffff3bg29/efff5fefffffffff6feffffb6g15/dg",
  "11/bfffff4ffffffff5ffcg11/7ff7fffffcg32/7ff6ff6ff4ff33b5g33/7c5ff7f8fffbfffff6f56fffbf",
  "cffffffffbg25/66fffffcffbfbdffffffffefcdffffffffbfddffag13/cfffbg23/bfffffffbffffffeg1",
  "0/eeffbbecg14/efefffffffff9fbfff8fcfffffcfffffffff5fffffcfag15/9g11/7g11/3ff7ff2fe7fff",
  "baeg34/6fffffeffffb3g28/77g17/6g11/aeg22/bg11/effffffeg10/ag41/eeffffeeg32/9g11/dfffff",
  "bfffffdffdg14/dg29/bg145/cfffff5dfffff6ffff7fffffdeg16/dfffff6fffffc6g10/67ffffffff57f",
  "5ffffffffdg11/bffdff1f3ffffffdff5fffff9fffff5f75g14/9g25/77ff7ffffffbag11/cdg16/8fffff",
  "efffffcefffbfffffffefffbfcg34/eefffbfcg14/dfcg17/5fffff4fffdg29/7f7fffff6fffdfcfffffff",
  "ff7fefff7f6ff"]

/-- Packed bitset 47 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask47 : Nat := sunMask% [
  "ffffdg23/dg26/7g29/7fd7g69/7g181/dg32/d7ffffff7ffffffdg16/7fffffd7g17/5g17/dg11/dg47/7",
  "fff7fffffff7g21/bbdg40/9g60/dg26/dfdfffdf5g11/dffffbffffdf7ffffbg40/bbg28/dfdfff3g13/9",
  "fffffbg33/7g35/dg17/5g23/7g50/5fffbb5g40/dfffbfffff7ffffffbfdg35/7fffffdfffffdg22/ddg1",
  "6/dg60/dg26/9fffff9fdg15/dfffffdg17/dg26/7ff3ffffffbg47/bg29/77g17/7g147/bg17/bfffffdg",
  "17/dg29/bg200/7g11/7g11/5g23/dffffbg66/7fffffffffbbg12/dg16/dg28/bfdg41/dg34/7g41/7g27",
  "/7ffff"]

/-- Packed bitset 48 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask48 : Nat := sunMask% [
  "fbffcg23/dg26/7g29/6ff7g20/77g47/7g24/5fffffeg135/dff5g10/dg15/dfffffffdg10/77ffffff5f",
  "ffffdg16/7ffffff7g17/5g29/dg29/dg17/7g11/7g142/dg11/dfff8f4fffff4fffffdffffbffffdf7fff",
  "fbg34/afffffbbg36/bffff7efffffag35/eg15/7ffffffbg34/4g23/7ff7fffffcg32/7ff6fffff5ff33f",
  "5g40/8fffbfffff7f77fffbfcffffffffbg25/6efffffdfffffdg10/eg11/ddg16/cg42/eg17/dg16/eg15",
  "/9fdfffffcfffffffff7fffffdg17/dg23/7ff7ff3ff7fffbfeg34/efffffeffffb3g29/7g30/eg94/eeg3",
  "8/bg23/dffdg14/dg29/bg145/cfffffdg35/dfffffeffffff7g11/7ffffffff57f5g26/7ffffffffdg14/",
  "5ff5g14/dg26/7fffffffffbg30/8fffffefffffcffffbg11/bfdg35/efffffdg16/eg17/7fffff6g33/7f",
  "7fffff6g15/7g10/"]

/-- Packed bitset 49 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask49 : Nat := sunMask% [
  "fbg44/7ffffbfff7f7g23/7g17/7g58/7g36/dg129/dff5g44/d77ffffff5fffffdg16/7fffffd7g17/5g2",
  "9/dg29/dg17/7g11/7g21/bf5g40/dfffff7fffff7dg22/7fffffd7g15/bf5g28/dfffdf5g11/dffffbfff",
  "fdf7ffffbg40/bbg34/3fbg11/bg93/5g23/7ff7g47/5ff3bf5g40/dfffbfffff7f77fffbfdg34/7ffffff",
  "dfffffdg22/ddg16/dg60/dg32/9fdg15/dfffffdg17/dg29/3ffffffbg47/b3g29/7g165/bg17/bfffffd",
  "g17/dg29/bg145/dg17/7g23/dfffff7fffffdg11/7fffffffff5ff5g23/dff5g17/9fffff5ff5g14/bg36",
  "/bg30/9g11/dffffbg11/bfdg41/dg34/5g39/7f7fffff7fffffdg20/"]

/-- Packed bitset 50 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask50 : Nat := sunMask% [
  "feffcffffffffeg14/dg26/7g29/6ff7g20/77g10/dg25/eg10/7g22/5f5fffff6g135/dff5g10/ddg14/d",
  "fffffffdfffffffffd77fffff77g29/7g17/5g17/dg11/dg29/5g17/7g11/7g140/efcg15/cf4fffff4fff",
  "ffdffffbffffdf7ffffbg40/abg28/dfdfffff9fffffdfffff9g39/7g35/dg11/bfffff4ffffffff5g14/7",
  "ff7g41/7fffff4ff33f5g33/7dfffff9fffbfffff7ff7fffbfdffffffffbg26/7g11/dffffffffeffdg11/",
  "dffeg13/eg42/eg17/cg16/efffffffff9fffff8fcfffffcfffffffffdfffffcfbg15/dg11/7g14/7ff2ff",
  "7fffbfeg34/7g10/bg30/7g17/7g12/eg34/eg66/eg32/9g17/bg23/dg29/bg152/dg17/eg29/6g20/57f5",
  "ffffffffdg11/bfffff7f3ffffffdffffffff9fffff5f7dg14/9g26/7ff7ffffffbg12/cdg16/8fffffeg1",
  "0/bfffffffefffbfcg39/bfcg34/7fffff6g33/7f7fffffeg21/7ffff"]

/-- Packed bitset 51 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask51 : Nat := sunMask% [
  "cbafcg26/26f4ff66fffffff4fff7fffffffffdaadg20/c66f5ff73dg26/eg14/bfffffffffdffff8ff2ff",
  "ff7g11/edffffffff8ff4ffffffffa9g10/abg118/ceefdg19/9fffdfacaffffcfeg21/dafdfffffffcafe",
  "ffffffff9fefdffdfffffefffff9bg15/eg17/e6afffffffffefff5g25/e6g10/c2ff4ff77fffffffffdf7",
  "f7g123/ecg10/bffff0f8ffffe4ff8ff0fffbbfffffffff9cfdg27/dbdffaafffff9bg36/bfff6feeffffe",
  "g14/bfbfeg10/eefffffffafeffff7g12/bg34/4f64ff4f47g23/cg26/5f7g12/5f933fdg10/dg26/9ff0c",
  "ffbfbffffffff9badcfffffffb2ffeg19/bafaffdfffdf9fbf5fffffffeffeg10/b9dg10/47f9ff15fff3g",
  "25/6g11/4fff3dg10/3f5g16/eg15/4f0g15/7f7fffffffffcg11/dg11/7g11/efafff5ff7fffafeg19/bf",
  "ffffffbf7ffffeefaff26fffbfffffffffbg11/eff66fffffffbf6f7fff3fffeg15/dg41/dg41/dg50/aff",
  "ffffff7fffffdg26/dg11/8fffffdg11/dg139/bdfef6c4fff6dffffffefff7g21/cffcefffffffff7f5g1",
  "5/7g113/bg24/bfffff9cfffffeffffccfffbg11/bddg41/dfff6f4fffffffeg11/dfffdfffff5ff5ffffc",
  "fffeff77g11/efeffffffff7g10/cdffeffdg16/"]

/-- Packed bitset 52 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask52 : Nat := sunMask% [
  "ffffcg41/6g16/dg24/dg56/dfffffffeg16/edg11/4fffffffffdg131/eefdg23/dffefffffcfeg22/afd",
  "ffffffffbg14/dg14/9g92/dg15/7g126/dg15/0f8ffffe4fffff8fffbbg12/dg33/afffff9bg36/bfff6f",
  "efffffeg18/eg21/eg17/bg34/4fffffdfdg24/eg41/7ff33fdg40/8fffbg12/afcffffffff3g25/ag10/b",
  "fdg10/eg10/b9dg10/6fffffd7fff3g25/7g11/cg15/3f5g16/eg15/5f1g15/7g23/dg23/efafff5ff7fff",
  "afeg34/efffffaffffbg35/eg109/dg50/bg41/dg29/dg145/cffff6dg10/7g24/cg28/7g113/bg24/bfff",
  "ff9g11/cefffbg11/bdg72/dffffffffdffffffffeg38/dffeg19/"]

/-- Packed bitset 53 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask53 : Nat := sunMask% [
  "g60/dffdg56/eg14/bg14/8g29/bff6ffffffffedg10/ebg142/9fffffffbg29/bg10/eg10/dg18/9bg76/",
  "7g30/7g126/cg10/bffff0fffffff4fffffffffbg11/cfdg28/bffffefffff9bg40/6g22/bg23/eg19/bg3",
  "4/4g91/dg26/dffffffffbffffffffdfbdg35/affdg31/b9g11/5ff9g49/3dg29/eg15/7g19/7fffffffff",
  "eg35/efbg40/bffffffeffeg29/eff6g16/bfffeg204/dg17/dg144/7g71/7g138/bg34/bdg129/dg22/"]

/-- Packed bitset 54 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask54 : Nat := sunMask% [
  "g63/dg56/eg29/8ffeg17/dffffffffbff7ffffffffag131/cg23/9fffffag31/bfffffffffeg11/9g12/e",
  "fffff9bg107/7g126/dg10/bffff0fffffff4ffcff8fffbbg45/eefffff9bg63/bg23/ag19/bg34/4fffff",
  "ffdg83/dg26/dff8fffbfbffffffffdbbdfffffffff7g25/affdfffffdfbfffffffffeffeg11/9g14/dffd",
  "ffff3g53/3g18/eg15/7g17/7f7fffffffffeg35/efbg47/effeffeg50/eg150/ag71/dg142/efffffff7g",
  "11/7g21/eg31/7g113/bg24/bg17/cffffbg11/bdg56/eg11/dg17/cg41/cg23/"]

/-- Packed bitset 55 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask55 : Nat := sunMask% [
  "ffag35/6g11/7g11/bdg89/6ffff7g24/4fffffffffdg131/eg35/efeg22/ag12/eg10/eg16/9g108/7g12",
  "6/cg10/bffff0f8ffffe4fffffffffbbg10/efdg33/afffff9bg40/6g24/bg23/eg17/bg34/5fffff7f7g8",
  "3/dg29/0fffffbg10/ag36/ag10/bg23/b9g11/cfffff1ffff3g72/eg15/4f0g17/7fffffffffeg11/dg11",
  "/7g11/efag10/ag36/efffff2ffffbg35/6g202/dg11/9g17/dg198/7g17/7g113/bg24/bfffff9g16/bg1",
  "1/bdg106/eg22/dg22/"]

/-- Packed bitset 56 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask56 : Nat := sunMask% [
  "fbfbcfffffffeg15/dff2g14/6ffffbfff7f7fffbg22/cffddffffffff7f7g20/eg29/8ffeg14/9befffff",
  "ffff9ff5ffcffcff8ffcffffffffa3f7g117/df75g19/bffddfbbfffffffdg10/77ffffff5ffbbfdffffff",
  "ffbfffffff5ffbffddg10/7fff9bf7g25/dfffdfeg11/eg15/dg19/dfffffcfffdg13/dfffffff335fffff",
  "ffffeg11/b9dffff2ffffecfffff8effff3fffff7dfffffdg11/7fffe5fffff9dg10/bffffff5g28/9fff8",
  "f0ffffe4ff8ff8fffbbffffdf7ff9fag33/aaffffd9bg34/3fbffff7efffffag14/bg19/eeffbfeeffffff",
  "ffb2ffffffbg34/4g23/7ff7f9bffefffffff9fff7fdg18/7ffffdfff7fd3335g26/ag10/dff86ffbfbfff",
  "7f77fdbafcg11/7g22/2ffdfffdfdfffdfffffffeg14/ddg13/dffc7fff7g25/7fffffffdfffcg17/dg32/",
  "1f5fffffcfffffffff7fffffdfffffbg11/9g23/2f3fff1ff7fffaeeg25/effffffff67feffe7fffb3g26/",
  "eff7ffffefffffffffeg13/eaeg25/ag14/9eg31/efeffffff9dg10/eg20/eg17/aaffffffffdfbffffffb",
  "fffffdffdg13/cdffffcfffff9g18/9g142/eff4fffff5g11/7g20/cff9ffcff4fffff9g11/7fffffffff5",
  "7f5g19/dfffdff5g10/dg12/5ff5fdg12/dg36/aag29/8fffffefffffcefffbg11/bg57/eg11/dfffdffff",
  "5fffffdffcfffeg26/7f7ffcff5ffcffdeg19/"]

/-- Packed bitset 57 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask57 : Nat := sunMask% [
  "fbfbdg23/dg17/7ffffbfff7f7g29/dfffffffff7f7g89/dfffffdg129/dff5g46/7ffffff7fffffdg16/5",
  "fffffdg18/7g29/dg29/dg51/bb5g40/9fffff3fffff7dg22/5fffffdg18/5g28/dfff9fdg11/dffffffff",
  "fdf7ffffbg34/bfffffbbg34/3fbg11/bg51/7ffffffbg34/5g23/7ff7g17/7g20/7ffffffff7ff3bb5g40",
  "/dfffbfbfff7f77fffbfdg34/7ffffffdfffffdg22/ddg16/dg60/dg32/9fdg15/7fffffdg17/9g23/3fff",
  "ff3ffffffbg48/3g29/7g29/bg135/bg17/bfffffdg17/dg29/bg145/dg17/7g23/dfffff5fffffdg11/7f",
  "ffffffff5ff5g23/dff5g23/5ff5g14/dg36/bbg29/9g11/dg16/bg78/dg39/7f7fffff5fffffdg20/"]

/-- Packed bitset 58 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask58 : Nat := sunMask% [
  "fffbg116/eg29/8ffeg26/9ff5ffffffffag11/bbg142/bfffffbbg30/bg21/bg18/bg114/bbg23/dfffff",
  "ag11/8fffff3g47/bg39/8f8ffffffff8ff8fffbfffffdffffbg35/aeffffd9bg36/bg11/eg14/bg23/bg1",
  "2/affffffbg34/4g28/dg41/dg47/dff8fffbfbfff7ffffdbbg36/affdfffffdg11/eg14/dg14/dffdg93/",
  "3fdg15/7g11/bg35/afbg10/beg38/effeg50/eg150/ag23/dg17/dg29/dg142/effeg38/cffbg142/bag2",
  "9/9g11/cg16/bg57/eg11/dg17/cg41/cg23/"]

/-- Packed bitset 59 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask59 : Nat := sunMask% [
  "fffbg47/bg35/dg32/eg29/8g17/9g23/8ffdffffffffbbg336/bbg41/8fffff3g35/9g51/8f8ffffffff8",
  "ff8fffffffffdffffbfbg33/aeffffd9bg34/3fbg11/ag14/bg23/bffefffffffffeg41/4g70/dfffffdbb",
  "bg27/ag10/dffcfffbfbffffffffdfbg36/effdfffffdg11/eg14/dg14/dffcg38/dg54/1fdg15/7fffffd",
  "g17/dg23/afffff1ffffffbeg26/eg11/effefffff3g176/eg17/eg11/bg12/dg17/dg10/9g18/bg142/ef",
  "feg17/7g23/bg11/bg21/dg29/7g10/dg12/5ffffdg12/dg36/bbg29/9g11/cg16/bg57/eg29/cg30/7g10",
  "/cg23/"]

/-- Packed bitset 60 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask60 : Nat := sunMask% [
  "fbffcg41/6ffffffff7g32/dg94/5g141/dffdg23/dg29/dfffffdg23/dg14/dg62/dg29/dg21/3f7g22/d",
  "g11/dfffffceffff7g54/7g32/8f4fffff4fffffcfffbbffffdg41/afffff9bg36/bffff7efffffeg51/ef",
  "fffffbg34/4g23/7ff7fffffeg41/7ff33f5g40/8fffbfffff7ff7fffbfcg11/7g22/affffffdfffffdg22",
  "/ddg16/c7fff7g25/7g11/eg17/dg32/1f5g15/7fffffdg17/9g23/afbfff1ff7fffbfeg34/efffffeffff",
  "bbg144/dg50/bg23/dffdg14/dg29/bg145/cfffffdg35/dg33/57f5g26/7g23/5ff5g14/dg36/bg30/9ff",
  "fffefffffcefffbg11/bg91/eg26/7g14/eg19/"]

/-- Packed bitset 61 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask61 : Nat := sunMask% [
  "faafcfffffffffefeg15/effff66cfffefffff33ffff6ffcfffa9ffffbdffffacfffefefff6ff5g20/77g1",
  "0/deg10/7f7fdfffffffdfefcfffeffff65fcfffffdffedfffffffdf564fff5f6fcfdfffcg127/cef5ff9f",
  "ff9ffeccffffffff9f5dff86ffbfcecddfffffffd65fdfef54dffafcffffdfdf9affbffb7f9ffaf4bg13/8",
  "6f49g10/eaffffcfffffffff33ddfff2f8fffffffffag12/ddfffbeaffbfffff377bfff7ffffff58g14/7f",
  "79g115/dfffdfffdfffffffff733fff1f1fbff75fffff9f9f1bff9f5f5fdffb9f9ffb9f9g25/bfffff93g2",
  "8/73bfffffbfbf67eeef6fafafffffff6ffeeffbbeaffeefefffffbfeeefef2effag14/afeafffffffafff",
  "afdfceffffffff37bfff4fffef4fc4cf4f9f8ff79f8f7ff7ffffdcafffaffff7ffef3fafag13/7feefff7f",
  "48f33f4ffbffffffffdg20/66cfff7f0fff36ffff6f56fffafcffffafff32f7ff3f2g15/2f26fffefeff9b",
  "fdffdffedfdecdffffffff139dff0fffdf5f4fdf5f0fff12ffdg19/1af7ff0fafdf0af4ffffffff3f37ff0",
  "3f4dfffffff8fffcfffeeffffffff1f3fdf0f0f8g13/5f5fefcf7fcfffffffff8fffdfffafff3fff3fffbf",
  "ffffff6f26ff0ff6cffafeffffffeffffeg15/6ffefffeeffff2ffffa3ffffffeeffbffeffaefeffffffff",
  "effeffefeefffffffff6g10/efefffffeafffdg11/9fdffeffaffecccfff9f8ffeff8fffdccffe9f8fff9f",
  "9ffecfaffefffffffddfffffffffaefffefeff9ff5g20/9ffdffbg11/dg14/dg14/dfffff9fffff9g14/7f",
  "fbffffffff4g10/eg11/7fffff6fffffefffffcfffffdfffff5ffffffeffffcfffff77ffff6ffffffcg10/",
  "77fffffdg11/eg15/73ffff64f8ff644cfff7faff61f9fffdeefffbfbffeefeffffffffe6ffffff59fffff",
  "ffff67fff6ffaf5fffffbg17/bfbfff7f3fffffddff5f9fff9f9fff5f55ffffdfffff9fff9fdfff1f3fff3",
  "g13/77ff3ffdfffbfffffffeffffccg10/bfffff8fffffeeffffcffffb9g10/b9dfffbaffffbfffffbg19/",
  "efffbfcg12/efdfefffffffff77fffff66ffff76fefdfffeffe7feffffffffeffefffefef766feffe6fefd",
  "fffefffffff7fffff56ffe"]

/-- Packed bitset 62 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask62 : Nat := sunMask% [
  "faafcg32/66cfffffffff33g11/bg22/7g23/77g10/deg22/dfeg10/6g11/eg10/5f5fffff6fffdg131/ce",
  "fdfffffffffecdg14/cfffffeecfffffffffd65fffef77g29/7g14/eef4g17/dg11/dg29/dg17/7g154/dg",
  "15/df5fffff5fffffdfff9bffffdf5ffffbg34/bfffffbbg36/bfffffffff6fag34/eefff7eg17/ag16/dg",
  "11/bfffff4fffff5ff5ff4g11/7ff7g38/7ffefffff4ff33fdg34/dfff7f9fffbfffffffdffffbfdffffff",
  "ffbg23/3fb7ffffffffbbfdg11/dffffffffbffdffag17/beg22/bfffffffaffffffeg17/eg16/efffffff",
  "ff9fbfff8f4g15/5f5fffcg17/dg11/7g13/37ff2ff7fffefeg34/efffffeffffe3g34/efeg10/6g10/eg3",
  "5/eeg10/eg11/eg17/eg23/eg28/bfffffbg11/dg14/dg14/dg29/bg151/75ffff7fffff3ffffffeg22/6g",
  "17/67ffffffff5g23/bfffff7f3ffffffdff5fffffffbfff5f7dg14/9fffffffbg17/77ff3ffdfffbg12/c",
  "g17/8fffffeg10/b9g10/bg17/bg19/efffbfeg34/7fffff6g11/7g21/7f7fffffeg15/7g10/"]

/-- Packed bitset 63 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask63 : Nat := sunMask% [
  "faag34/66dfffffffff3g12/a9g21/6ff5g20/77g11/eg12/7fffffffffdfffffffeg16/edg11/6fffffff",
  "ffdg131/eeg29/effffceeg22/afdffffffffbeg11/efdg14/8eg30/7g17/eg29/7g30/7g116/dfffffffd",
  "g10/bbfff1f9fffff5fffffffffbg13/9g33/bfffff9bg29/3bfffffffff67efff6g18/bbg22/eg17/ag18",
  "/cg15/5fffff5fe7ff5g20/dg41/5ff33g34/eecfff7f0fffbg12/ag10/36g22/afaffffefffffbg12/eg1",
  "0/3bdg10/eg34/ef7g11/5g15/bg18/eg15/4f0g15/7f7g33/7g13/bg47/efffff2fffffbg71/dg11/9g11",
  "/dfffff9g17/9g24/dg62/dg41/9g156/7fffff6fffffff7g63/6ffff7fffffbg23/7g11/5g29/bg11/3g1",
  "7/3ffffffbg12/eg11/bfffff8g28/b9g70/7ffffff7fffff6fffdfffffff7g10/eg10/7e6fffffffffdg2",
  "2/"]

/-- Packed bitset 64 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask64 : Nat := sunMask% [
  "faafcfffffffffeg22/66g11/3ffff7ffffffbg22/6ff5g20/77g34/dg12/7g11/eg12/4fffffefffdg131",
  "/cefdg23/dffcfffffeeeg18/dfffafcffffffffbffffffbfffffffdg14/bffdg29/dg29/dg29/5g142/dg",
  "11/bfff9f1fffff5fffff9fffbbffffdf5g39/bfffffbbg36/bfff67efffffeg34/eeffffeg17/bg34/4ff",
  "fff5ff7g14/7ff7fffffcg35/efffff5ff33f5g40/0fffbfffff7f57fffafcffffffff3ff7g22/aeffffff",
  "fffbfdg10/cg11/9dg10/6fffff4ffff7g25/7ffffbffffff4g15/bf5g16/eg15/0f4g15/7fffffdg17/dg",
  "11/7g13/bfff3ff7fffafeg34/efffff2ffffbbg34/eg36/dg41/dg30/dg10/bfffffffffdffdg53/dg14/",
  "dg29/bg145/cfffffdg11/bfffffdg23/effffff5g20/5g29/7g26/5g14/dg11/7g17/7ffffffbg30/8fff",
  "ffefffffcffffbg11/bg17/bg19/eg40/7fffff6g33/7f6fffffefffdg22/"]

/-- Packed bitset 65 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask65 : Nat := sunMask% [
  "faafeg11/eg20/66cfffffffff3g12/a9fffffdffffbffffefffff7g23/77g10/dg13/7fdfffffffdfefcf",
  "ffefffff7g11/dfffffffff776fffdfefcfdg131/eeg28/ceffffcecfdg31/baffffffffdffefcg14/affc",
  "9g16/cg10/3ddg15/ag18/eefffffffff7fbg153/dg11/bfff9f1ffff75fffffffffbg13/dfdffb9g27/bf",
  "ffffbg31/bg15/6fffbg16/eefffffefffffffeeefef7eg19/eag13/dffeg10/bfff5fffff5fc7cf5fff9f",
  "ffbfbg10/cafffafffffffffbfefag15/eefffff4af33g13/dg20/eecfff7f0fffbg12/afcffffefff32f7",
  "g20/afaefffffeffbbg10/defdg11/dff0fffffdfffdf5fffff3g23/3af7ffcfafdf5ef4g14/affedg16/e",
  "g10/3fff0f4g15/7f7g17/8fffffffafffffff7g13/bg12/eg11/eg22/eeffff2fffff3g13/efffffeg11/",
  "effffeg66/bg17/bg11/bg31/bg26/dg14/dg35/9g32/eg10/eg11/7fffff6fffffefffffcg18/effffcff",
  "fff77ffffeffffffeg46/3ffff77fffffe6ffff7fffff3g11/bffffeg11/eeg17/efffffffff7g25/bfff7",
  "f3fffffdfff5f9fffffbg11/dfffff9fffbfffff9fbfff7g17/3ffdfffbg12/ceg10/bfffff8fffffeeg21",
  "/bbffffbfffffbfffffbg19/efffffeg33/66ffff76fefffffffff7g17/efef766feffeefeg19/7fffe"]

/-- Packed bitset 66 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask66 : Nat := sunMask% [
  "ffffff3f11f3aff9883f2082ffffff3ff2ff2f002f2f00f12ff0402f22226ff4442f0c20ff888fefabfa2f",
  "14f2ffffff2f008g19/2f1f206f10a66f10207f54ff3ff02f3f50f1aff060ff322a6f5e64fff820ff31206",
  "f32f22f1022ffffffafb8af3fff31g114/8f1020ff2020fff0a20f10201f40ff0f212f1f40f12ff2622f22",
  "3affffff2f0820ff01346f22f62f082affffff6f222f1ffb71ffffffaff6288fff00cff6e68ff2109ff2ff",
  "9fff1f8ff2f18ff244fff222dff6468ffe20fff22aeff2f2g12/8ff20f9ffb5fffffff8fd8afffdf8fcff8",
  "8f9fd9df9fc8ff9fc88fafc8ff8ff8cfeffeefcfcccfffeaafffc8ffefeaffafefefffffff8fc88ffff99f",
  "ffffff5f13f1ff11f1ff1ff35f11f55f5fff5f11ff7f3bf35ffff17f33f35f75fd5f39f1ff11f17f33f75f",
  "51fbffffffff3fff5ff9f1ffffff0f50e01f40808fc88a0f5f80bf62ff2ff2af0f42f10ff0c02f62a34f4f",
  "c40f6fafff44d4ffffff0f408bg12/5ff9d9ffffff1f393b1f1931ffffffdf5dff1f5bff1f191f1f3df91f",
  "fd513ffb337f7ff71f19b1ffffff7f7ff71f1993ffffffff399f1ff911ffffff4fd6640f00000f00c20f10",
  "101f4fff0ff01f0f01f1fff060afa2224f4f660f0c20ff4000ffffff0f8102ffffffff444f5ff911ffffff",
  "2f122fff020fcfd6cf0f120f1f42ff4f030f0f4aff0ff24fffffffff474f0f0a2fff83ff7f22ffff020fff",
  "ffff0ff20f3fff3fffffff4ff564cfffcc5ff5df4ff4555ff4ff4fff4fffffff4ff4447ff6f6effeeeg10/",
  "44effefefff446ffffff4ff45g13/4ff03a4ff0024ff4a24ff00fdff0ff4ff08ffff0f76ff14f6ff2224ff",
  "4664ff822fff802effbfa4ff202fffffffff80f5ffd13g14/88f8ffffffafb9f89fcfff8f8fff8fd8f9fff",
  "ff8afaafacfdcfcff8af8ff88ffefeafa8f88faffffff9fdfff9ff9f9ffffff4f5c648fffa80f08820f180",
  "09fc8ff1f080f0f48f9ffffff6f7e764f4c441f1931ffca00ffbbfbff0803ffffff0ff80f1ff915ffffff4",
  "f546c6ff66e4f55ee4f546c5fd4ffcfdfcf4f54fd5ff4ccff7f6e4f544c4f5c6cff54fc6f76fecf547efff",
  "fff4f544fdffdddffffff4ff02ccff8ac4ff1b64ff6347ff2ff5ff02f6ff2f7cff8ec6ff6664ffc654ffe6",
  "4ffffff7ff6f6cffcfefffffffff02ffffd35ffffff0f152f2f23ff0ff58fafbbff7f45ff0ff10f0f01ff0",
  "ff14f2f63afcfcdcf0f096fff012f6f23ff0f194fffffff1f010f5ff99fffffff1f1f201f04201f05e21f5",
  "42fff45ff9f8cff1f0cf11ff4603f27325f46e41f0c20ff04287f3ef21f06a2ffffff1f042f1ffd31fffff",
  "fafbbaabfbfaaefefeeafbbaabfebffafabefafbffbaffbeaffabafefefefaffbaaffabaaeffffabfabaaf",
  "fffffbfafafbfffbb"]

/-- Packed bitset 67 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask67 : Nat := sunMask% [
  "ffffff3f11f3aff9883f2082ffffff3ff2ff2f002f2f00f12ff0402f22226ff4442f0c20ff888fefabfa2f",
  "14f2ffffff2f008g19/2f1f206f10a66f10207f54ff3ff02f3f50f12ff060ff322a6f5664fff820ff31206",
  "f32f22f1022ffffffafb8af3fff31g114/0f1020ff2020fff0a20f10201f40ff0f212f1f40f12ff2622f22",
  "3affffff2f0820ff01346f22f62f002affffff6f222f1ffb71ffffffaff6288fff00cff6e68ff2109ff2ff",
  "9fff1f8ff2f18ff244fff222dff6468ffe20fff22aeff2f2g12/8ff20f9ffb5fffffff8fd8afffdf8fcff8",
  "8f9fd9df9fc8ff9fc88fafc8ff8ff8cfeffeefcfcccfffeaafffc8ffefeaffafefefffffff8fc88ffff99f",
  "ffffff5f13f1ff11f1ff1ff35f11f55f5fff5f11ff7f33f35ffff17f33f35f75fd5f39f1ff11f17f33f75f",
  "51fbffffff7f3fff5ff9f1ffffff0f50e01f40808fc88a0f5f803f62ff2ff2af0f42f10ff0c02f62a34f4f",
  "c40f6fafff44d4ffffff0f408bg12/5ff9d9ffffff1f393b1f1931ffffff5f5dff1f5bff1f191f1f3df91f",
  "fd513ffb337f7ff71f19b1ffffff7f7ff71f1993ffffffff399f1ff911ffffff4f56640f00000f00c20f10",
  "101f4fff0ff01f0f01f1fff0602f22224f4f660f0c20ff4000ffffff0f0102ffffffff444f5ff911ffffff",
  "2f122fff020f4f56cf0f120f1f42ff4f030f0f42ff0ff24fffffffff474f0f0a2fff03ff7f22ffff020fff",
  "ffff0ff20f3fff3fffffff4ff564cfffcc5ff5df4ff4555ff4ff4fff4fffffff4ff4447ff6f6effeeeg10/",
  "44effefefff446ffffff4ff45g13/4ff03a4ff0024ff4a24ff00f5ff0ff4ff08ffff0f76ff14f6ff2224ff",
  "4664ff822fff002effbfa4ff202fffffffff80f5ffd13g14/88f8ffffffafb9f89fcfff8f8fff8fd8f9fff",
  "ff8afaafacfdcfcff8af8ff88ffefeafa8f88faffffff9fdfff9ff9f9ffffff4f5c648fffa80f08820f180",
  "09fc8ff1f080f0f48f9ffffff6f7e764f4c441f1931ff4a00ffbbfbff0803ffffff0ff80f1ff915ffffff4",
  "f546c6ff66e4f55ee4f546c5f54ffcfdfcf4f54fd5ff4ccff776e4f544c4f5c6cff54fc6f76fe4f547efff",
  "fff4f544fdffdddffffff4ff02ccff8ac4ff1b64ff6347ff2ff5ff02f6ff2f7cff8ec6ff6664ff4654ffe6",
  "4ffffff7ff6f6cffcfefffffffff02ffffd35ffffff0f152f2f23ff0ff58fafbbff7f45ff0ff10f0f01ff0",
  "ff14f2f63afcfcdcf0f096fff012f6f23ff0f194fffffff1f010f5ff99fffffff1f1f201f04201f05e21f5",
  "42fff45ff9f8cff1f04f11ff4603f27325f46e41f0c20ff04287f36f21f06a2ffffff1f042f1ffd31fffff",
  "fafbbaabfbfaaefefeeafbbaabfebffafabefafbffbaffbeaffabafefefefaffbaaffabaaeffffabfabaaf",
  "fffffbfafafbfffbb"]

/-- Packed bitset 68 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask68 : Nat := sunMask% [
  "g15/bbffffbbbg15/bg13/bfffbbbg16/bffffbfbg15/bbg28/eg17/eg11/eg17/eg11/eg263/eeffffeg2",
  "3/eeffffeeg10/eeg29/eg130/bffffbffffffbg11/bg16/bbg11/bffffbbg29/bg16/eeeg15/eg18/efef",
  "feeeffffffeffffeg159/bbbfffbbfffffbg11/bg17/bbfffffffffbfbfffffbfffffffffbg18/bbg125/e",
  "g10/eg12/eg16/efeffffeg18/effffeg34/bffffffebg15/beg10/beffffbbbffffefffffeffffffbfffb",
  "fbffffeg17/bg15/aeg13/bffefffffag26/effaeg11/efaffag20/bg16/bffffffaffffbbg29/eg10/bff",
  "fffbbg22/bg22/eeg10/eg23/effffffeg22/efeg16/eg28/bfffffebg23/effffeefffffeffffeeg28/ba",
  "fffffbg15/abffffffafffffffffeffffffbg11/befffebefffffffffabefffffffffefffffbg11/abafff",
  "fbbg17/bg11/bg41/bfffffbg23/bfffffbg15/bfffffeffefffffbfffffffffbg11/bfaffffffffefffff",
  "fbffffbbfbfffffag14/efffffffff"]

/-- Packed bitset 69 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask69 : Nat := sunMask% [
  "g15/bfffffbg17/bg17/bg23/bfbg45/eg17/eg11/eg29/eg473/bg11/bg29/bg11/bg35/bg239/bfffffb",
  "g11/bg36/bg28/bbg125/eg10/eg12/eg16/effffffeg23/eg142/eg16/efffffag26/eg15/efaffeg20/b",
  "g23/eg99/eeg10/eg23/effffffeg22/efeg16/eg28/bfffffeg29/eg65/bffffffag16/bg11/bffffefef",
  "ffffffffabg28/afaffffbg139/bg21/bg10/effffffbffffbffbg20/efffffffff"]

/-- Packed bitset 70 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask70 : Nat := sunMask% [
  "g15/bbg40/bbg17/bg22/bg563/bg11/bg11/bg16/bbg11/bffffbg30/bg16/eeeg34/eg179/bbffffbfff",
  "ffbg29/bbg46/bg126/eg42/effffeg18/eg39/bfffffffbg27/bg25/bfffffbg22/bg15/eeg16/eg32/ef",
  "feeg11/efbffag20/bg16/bffffffafffffbg29/eg16/bbg45/eeg10/eg23/effffffeg22/eg18/eg28/bf",
  "ffffeg41/eg29/bg22/ebg16/effffffbg11/bffffefefffffffffabg10/efffffbg13/effffbbg17/bg59",
  "/bg23/bfffffbg21/effefffffbfffffffffbg11/bg10/effffffbffffbffbg30/"]

/-- Packed bitset 71 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask71 : Nat := sunMask% [
  "g15/bbffffbbg16/bg17/bbg22/bg17/bbg28/eg17/eg11/eg29/eg263/eeffffeg24/effffeeg10/eg30/",
  "eg130/bffffbffffffbg29/bg11/bffffbbg29/bg232/bbbfffbbfffffbg11/bg65/bbg125/eg10/eg29/e",
  "feffffeg82/beg10/beffffbbfffffeg16/bffffffeg17/bg15/aeg16/efffffeg26/effag12/effffeg20",
  "/bg23/eg35/eg63/eeg10/eg23/effffffeg22/eg18/eg28/bfffffeg29/eg41/bg22/bbffffffbg16/bg1",
  "1/bg16/bbg28/bbbffffbg18/bg59/bg23/bfffffbg15/bg14/bg21/bfag15/bffffbbfffffffag24/"]

/-- Packed bitset 72 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask72 : Nat := sunMask% [
  "g15/bg41/bbg40/bg29/eg17/eg11/eg503/bg11/bg29/bg16/bg30/bg53/eg18/eg166/bfffffbg29/bbg",
  "17/bg28/bbg125/eg10/eg12/eg16/efeffffeg18/effffeg141/eeg16/efffffag26/effeeg11/efaffag",
  "20/bg23/afffffbg29/eg17/bg45/eeg10/eg23/effffffeg22/eg18/eg28/bfffffeg41/eg29/bg22/ebg",
  "16/effffffbg11/befffebefffffffffabg16/bg11/abaffffbbg138/bg21/bg10/eg11/bffbg20/efffff",
  "ffff"]

/-- Packed bitset 73 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask73 : Nat := sunMask% [
  "g20/6ffeg14/7f7fffefffffff7effff3fffff7fffffffffefbffffffeff7g33/afbffefffffefffbg20/a",
  "ffbfefffbfeg14/bffeffbbfeaffffeffffffaffbg130/67g10/77fffff6fffff7ffff67ffffffffef67ff",
  "ffffffef6effff7fffff76ffff6fffffffffefeg15/bfff3fbg11/bff3g12/7g16/bbfffff7g11/bffff7g",
  "14/bffbbfbffbg11/abg13/bffbffffeefffffeffefffffeffeffefffffefffffffeaffffeffffffbg14/e",
  "feffffffbbg15/37ffff7fffff3bffff7g23/bfffff77fffffbffff3g30/bffffffff7f7fff7f77g10/7g1",
  "8/7ff7ff7g16/7fffff7g41/3f3fff3g17/7bffff7f7fff7fffffff7ffffb3fff7fffffbg11/7fffffffbf",
  "ffffffffbbbg19/6fe7ff3f2bffbf33ffffffff6ff7ff6f67fffffbffbfabbf7f6fff6fffffff6ffffffff",
  "fafafbg25/3g17/bfffff3g11/7fffff7g15/7f7g21/3g29/7eeffffefff7fffff77ffff7g23/7feeg15/7",
  "efffefeg12/eg20/afefffbfefffffeg27/b7g23/3efffffeffff3efffffffffbffffffbg15/bg11/bbg40",
  "/bbffffbffffffbffffbg18/bffffffff6f7f7fefffffbf2fffff3f7fbfefffffffff6f6fffffffff6f7f7",
  "fefefff7f3fffffff3fffbg21/bfffbg16/7fffff7fffff77ffff6g17/6fffffffeg15/efffff6ffffff7g",
  "31/efffff7g11/7g11/6g11/6fff7f6fffff6g17/eg15/bfffffbfffffff7f7fff7f67ff7ff7ffffffff7f",
  "67ff6ff77f7f7fff7ff7ff6f67ffefefff7f6fffffefffff67ffff7g11/eg17/bfffffbg53/bfffffffbff",
  "fbfffffffbfffffffffbfffffffbfffffffffbbbefffffeffeffeffbbffffeg20/effafbg15/affefffffe",
  "g14/afbfffffff"]

/-- Packed bitset 74 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask74 : Nat := sunMask% [
  "g40/7g11/7fffffbg17/bg365/3g16/3g12/7g16/bbg17/bffff7g17/bbffffbg12/bg16/bg41/bg11/bg2",
  "3/bbg15/37g10/7bg28/bfffff77fffffbffff3g30/bg28/7g18/7fffff7g16/7fffff7g41/7f7g21/7fff",
  "ffff7fff7fffffff7fffffffff7g60/7fffffbfffff3g11/7fffff7g11/bbg137/7g29/7efffffffff7fff",
  "ff7g31/eg16/7efffffeg35/efffbfffffffeg27/b7g23/3efffffeffff7eg16/bg15/bg53/bfffffbg11/",
  "bg31/7g17/7g47/3g46/7fffff7fffff77ffff6g17/6fffffffeg21/effffff7g119/bfffffbg16/7fffff",
  "7g11/7g17/7g29/7g102/bg39/bg11/effffffbg28/eg17/ag33/"]

/-- Packed bitset 75 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask75 : Nat := sunMask% [
  "g23/eg16/7g11/7g298/7fffff6fffff7g78/7g29/7g295/7g105/7g29/7g79/6fffff7ffffffff7ffffff",
  "ff6ff7ff6ff7g38/eg53/7g17/7g39/7g29/7eeg14/77ffff7g42/7eg39/efeg11/eg28/7g23/7eg10/7g1",
  "55/7g47/7g59/7ffff7g86/efffff7g11/7g11/eg17/6g23/eg347/"]

/-- Packed bitset 76 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask76 : Nat := sunMask% [
  "g40/7g11/7g72/eg59/efffffeeffffeffffffeg152/6fffff7fffff7g68/bfff3g29/7g202/bg35/7ffff",
  "fbg44/7g44/7g66/7g29/7g11/7g35/bg10/bbg31/bff3ffffffff6fffff6ff7fffffbffffffff7g23/ag5",
  "3/3g11/7fffff7g39/3g29/7efffffffff7fffff7fffff7g26/eg15/7efffffeg12/eg22/eg39/b7g23/3e",
  "fffffeffff3efffffffffbffffffbg28/bg41/bg66/7g47/7g29/bg29/7ffffeg54/7g49/7g11/6g17/eg2",
  "3/eg44/7g11/7g150/bg58/bg80/"]

/-- Packed bitset 77 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask77 : Nat := sunMask% [
  "g40/7g11/7g11/7g377/7g29/7g190/7g47/7g162/7g29/7g94/7g11/7fffff7g180/7efffffefffffffff",
  "77g30/eg16/7eg39/efeg11/eg28/7g23/7eg10/7eg136/7g17/7g47/7g46/7g11/77ffff6g25/eg171/7g",
  "17/7g290/"]

/-- Packed bitset 78 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask78 : Nat := sunMask% [
  "g16/aeffffaefffffffff2ffff766fff22ffffff6effabaeffffeeffffffffaeafffabfeff7ffeffffffff",
  "baag19/7f7ffefffefeff77fffffefffffeff7f76fffff7feg11/effffffff77fe7f76fefffffeg12/7g12",
  "7/266afffeeaffffff3f6affff7f6fff66fb3ff36abfabfaffffff3f3bfbffaf7e7ffffeff2f7ag12/7fff",
  "7bg10/3affff6afffeeefff3bbg15/afbffffeffffbaaffffeefffefafffe2afff7g17/bbg123/3fffff37",
  "ffffffff7f3bg10/7fffffffff7fffffffbbffffffff7f3bffff37ff7f7g17/bfff7g11/3f7ffaffeeaaff",
  "eeaa3f7fbbbf73ffffffff3ff2fb3ff3eabffbfbffefeeff7g15/bfffebg12/7ffffbffffff7f7f7f7fff3",
  "bffffffff7fff7fffff7f7f7f3f7ffb3fff7bbffbbbffffff3f7bfbffffff7fffffbf7g12/bbf7fff7bfff",
  "fff7fff7fffa73fffafff3f73ffbf7fff7ff7ff3f23ffffff7fbffbbfffefff7fffffff677fffffffbfaf7",
  "g13/7fff7fffffff3fbf3fff273ffffeef3f337f3f63ffffffff3fffff3ff76g13/3f2bffffa7ff7f32fff",
  "f2f6fffffffbffbbf7fff3fffffff7fff7effffeeffffff7ff7ff7ff6ff7g11/7fff6efffffeffffeeg10/",
  "6efffeffffff7g25/7ffffe7ff72afffeaa7ffbbffff2ff7ff6effff2ff7ff36ffffbbafffffefffffafff",
  "f3afffbfaffff6afffffffffaafffff3bg14/aefaffffffffbffbbfefffffffffbffefbfffffebfaffafff",
  "ffeffaefaffeeffffeefbbfaffaffffffbg10/bg16/aafffeaafffb3bfffaff7ffeff7ffeg13/effffff7f",
  "fbfbfffe2afffbfbfffffbfffffffffaef7fff3g16/6feffffee7ff77f7ff6g14/7ff7feffffefffffff7f",
  "fefffff7fe7ff6ffffff7g25/7fff3g11/bf7ff7ff7ff2ff7ff66f7ff6fffffbefffffefffffff7ffeg11/",
  "6g17/aag13/bf3f3fff27ffffffbfbfbbffff67ffffffffbf2bffbff3ffffefbfffefffff2bffffafbffff",
  "3ffbf3g19/bfffffffffbf3bfffeabffafefffff3ffff7fffffeffffbffbfff76fffafffffefefffaefbff",
  "a72fffbffbffffeg10/eafffff3bffffffbfbffaffbffaffeffebfbbfbbfefffffffffbfbffbfffffeffef",
  "ffffefffbffbfaffaffafffffabffffag17/b"]

/-- Packed bitset 79 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask79 : Nat := sunMask% [
  "g16/bfffffbg53/bffffbg17/bbg28/eg11/efffffeg41/eg263/eeg29/efffffefffffeefffefeg158/bg",
  "12/bg41/bffffbg47/eeeg36/eg10/eeg164/bfbfffbffffffbg204/eg42/effffeg83/effffbfffffbeg2",
  "3/bffffbffffffeg10/bafffffbg15/aeg13/bffeg20/eg11/effag11/eeffffeg20/bg16/afffffbffffb",
  "fffffeg25/efffffffffbffffffbg22/beg22/eg17/eg19/effffeg22/eg59/efffffeeg11/efffffeg10/",
  "eg11/eg17/bag21/bfffffffbg22/bfffffbg16/bbg36/bg16/eafffffeg29/eg16/effffffbg11/eg11/a",
  "fffffbg15/bg14/bg17/bfffffeg15/bffffbffffffffag24/"]

/-- Packed bitset 80 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask80 : Nat := sunMask% [
  "g17/effffbg10/afffffe7ffffeffffff7g12/eg17/eg41/eg59/efffffefffffeg141/6g14/3ffeg11/6g",
  "25/bg11/efffffag17/bg10/3afffffffffefffff3fbg29/efffffefffefafffffefff7g149/7g11/bg20/",
  "7g20/bg44/3ffffbg12/bffffbg12/7ffffffff3fbg30/bffffbg28/7ffffffbg22/7fffffffbfff7bg15/",
  "bfbg12/bg22/bg15/7ffffffffbffbffffffff7fffff7ff7g38/bg29/3g17/bfff7f3g11/7fffff7g39/7g",
  "11/bg17/7eg15/7ff7ff6g25/efffffeg10/7efffeg37/efff7feffffbg22/6fffff37g12/efffffeffff3",
  "efffffeffff7efffffffffbbfffffbg16/efag47/efffefafffffffffefffffffag40/bfffff7g77/bg16/",
  "eg11/77f7ff6g35/efffffffefff6ffffff7g49/7g11/7g80/7ffffffbffffbfffff7g17/bg17/bffffffb",
  "ffff3g24/bg11/bbfffffbg53/bffffbffffffbg22/bbg11/bfffffbfffffffffbfbg39/bfbfffffbg30/"]

/-- Packed bitset 81 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask81 : Nat := sunMask% [
  "g16/bfffffbg10/bffff7f7g11/7g21/bfbg43/7f7g12/7g11/eff7ff6fffff7feg11/effffffff77ffff7",
  "6feg162/3f6ag11/eg28/bg11/2f7g13/7fff7bg27/3fbg35/efffffbfffe3afff7g148/3fffffffff7ffb",
  "g10/7fffffffff7g19/3bffff3fffff7g21/7g19/eebfffffff3ffffbg12/bffafb7ff3fag11/eff7g38/b",
  "g122/a73fffbg21/3ff3g16/eg11/6f7g29/7g15/27ffffffff7ff77f7f63ffffffff7fffff7ff77g15/3b",
  "ffffa7ffff3affff2f7g10/bbg31/7ff7ff7ff6g14/7fff7efffffeg16/7eg10/7g34/7bg10/bfffff7fff",
  "ffefffff2fffff3g13/efffffeffffbefffffeg15/abfffffbg15/bg14/bg17/bg20/bg17/bg37/bfffffb",
  "ffffb7g10/eg29/bfbfffefffffbfbg15/ag23/eg11/77f7ff6g35/efffff7fffff6ffffff7g41/bf7ff7f",
  "f7ff2fffff67ffff6fffffbg17/eg11/6g17/abg22/7g11/bfffff7g11/bfffffbg17/bg11/3g24/bg16/e",
  "bfffbg18/eg28/bfffffbfffffbg18/effffffbg15/bg14/bffeg14/bfffffeg15/bfbffaffafffffeg24/"]

/-- Packed bitset 82 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask82 : Nat := sunMask% [
  "g16/bfffffbg10/7fffff77g11/7ffffbbg17/bg22/bg348/7g10/7g53/7g148/3g12/bg28/bg12/bffff3",
  "g78/7fffff7g16/7g161/a7bfffaffffff3ffff7ffffff7ffff67g11/bbfffeg11/67g10/ag156/7g31/eg",
  "17/eg46/3bfffffbg15/eg11/b7g23/3bfffffbffff7g17/3bg14/aefbg14/eg32/effaeffffeeffffeefb",
  "ffag20/bg22/bfffff7bg46/3bg45/6g11/77ffff6g17/7g29/effffff7g41/bffff7fffff6fffffefffff",
  "7g23/eg11/6g17/bbg22/7ffffffbffffbfffff7g17/3g17/bg11/3g24/bg17/bbg58/bffffffbg22/bbg1",
  "4/bffbffeffefffffbg23/effffffffeffffffbffffaffafffffeg24/"]

/-- Packed bitset 83 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask83 : Nat := sunMask% [
  "ffffffff73fffffbbg16/7fffff77g10/37ffffbbffff77g11/bg21/73g29/bfffffbg11/bbg10/bfffffb",
  "bg15/bfffffbbg17/bbfffffbg226/77fffff7ffff7fffff77g11/7ffff7fffff7g12/7fffff7g10/7g35/",
  "bbfffffbg10/bffffeeffffeabfffeffffffeg16/eabfffeefffffbg16/efbffffbbfffffffff33ffff73f",
  "fff7fffff7bffff7ffffffbg16/bbffff77g10/37fffff7ffff7g11/7ffffffbg28/7fffff77g11/7fffff",
  "7g16/7fffff77g40/7f7fffff7g15/7fffffff7fff7fffffff7fffffffff7fffff7g29/7g18/77ffff3bbf",
  "ff3fbfff3fbfffffffff7fffff7fffff77bfffbbbffff7fffff7ffff73bg10/7bfffffffff77ffffbfbg11",
  "7/77g10/7fffff77g11/7g16/efeg16/7efffffefffffeg46/7g23/7g17/7fffff7g11/7g33/effbg14/eg",
  "35/aeffffaeffffeffaffaffag17/bg10/7fffffbbfffffeffff7bg29/eg10/bfffff3ag22/7g22/77ffff",
  "7fffff67ffff6g17/6fffffffeg10/7g17/7g10/77g16/bg11/bfffffefffffeg35/e7g28/bbfffffbg16/",
  "3fffff7fffffbfffff7fffffbbg10/37ffffbg11/bg11/3g17/7fffffbbg11/3bffff3bfffffffff7fffff",
  "7g17/7fbfffffbg10/3ffff73bg11/bfffffffff73ffffffbg17/bffeffefffbfbffeffffffbg11/bfaffa",
  "bffffeg11/affag20/afffffffff"]

/-- Packed bitset 84 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask84 : Nat := sunMask% [
  "g15/bg41/bbg17/bg22/bg467/bffffefffffeag28/eag11/bg16/effffffbg10/bbfffffbg11/bg11/bg1",
  "6/bbg16/bg30/bg239/bfffffbg29/bbg17/bg28/bg167/efeg23/eg146/effbg14/eg35/eeg13/ag23/bg",
  "17/bfffffeg35/eg17/bg57/eg31/eg57/bg11/bfffffeg41/eg29/bg23/bg23/bg17/bg11/bg35/bbg132",
  "/efffffbfffffffffbg22/eg11/bffbg20/efffffffff"]

/-- Packed bitset 85 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask85 : Nat := sunMask% [
  "g40/7g11/7g11/7g376/77g10/7fffff77g11/7g23/7g160/7fffff7g47/7g89/7g72/7g29/7g76/7g11/7",
  "g17/7fffff7g53/7g125/77g10/7fffff77g30/eg16/7eg58/7g23/7g23/7g11/7g88/efffffefffffffef",
  "ffffeg28/7g17/7g47/7g23/7g22/7fffff7fffff67ffff6g17/efffffffeg28/7g10/7g131/7fffff7g30",
  "/7g46/7g224/"]

/-- Packed bitset 86 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask86 : Nat := sunMask% [
  "g15/bg17/7fffff77g11/7ffffbbffff77g11/bg22/3g341/77g16/7g53/7g53/bg11/bg29/bg11/bg23/b",
  "g17/bg11/bg77/bg35/7g11/7fffff7g23/7g149/7fffff7fffffbfffff3g11/7fffff7fffff7fffffbbg1",
  "6/7g23/7fffffbg119/77g16/7g31/eg16/7efffffeg76/7g23/7g11/7g36/bg51/efffffefffffffbffff",
  "fag17/bg10/7g17/7g47/3g23/7g22/7g11/67ffff6g17/efffffffeg28/7g10/7g29/bfffffefffffeg35",
  "/eg29/bbfffffbg16/7g17/7g17/7g29/7g17/7g18/bffffffbg58/bg12/bg17/bg17/bfffffefffffbfff",
  "ffffffbg11/bfag23/ag30/"]

/-- Packed bitset 87 in the quad geo1r02pos x certificate. -/
noncomputable def certificateQuadGeo1R02PosXMask87 : Nat := sunMask% [
  "fffffffff7g23/7fffff77g11/7g10/77g34/7g341/77g10/7fffff77g11/7g23/7g16/7g275/7g11/7g72",
  "/7g29/7g76/7g11/7g17/7g59/7g125/77g10/7fffff77g11/7g18/eg16/7efffffefffffeg70/7g17/7ff",
  "fff7g100/efffffefffffffefffffeg141/7fffff7fffff67ffff7g25/eg10/7g17/7g10/7g35/eg41/eg5",
  "3/7g36/7g28/7g17/7g139/eg84/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R02PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R02PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R02PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R02PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R02PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R02PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R02PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R02PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R02PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R02PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R02PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R02PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R02PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R02PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R02PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R02PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R02PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R02PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R02PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R02PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R02PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R02PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R02PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R02PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R02PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R02PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R02PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R02PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R02PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R02PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R02PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R02PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R02PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R02PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R02PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R02PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R02PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R02PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R02PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R02PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R02PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R02PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R02PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R02PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R02PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo1R02PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo1R02PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo1R02PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo1R02PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo1R02PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo1R02PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo1R02PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo1R02PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo1R02PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo1R02PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo1R02PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo1R02PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo1R02PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo1R02PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo1R02PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo1R02PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo1R02PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo1R02PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo1R02PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo1R02PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo1R02PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo1R02PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo1R02PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo1R02PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo1R02PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo1R02PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo1R02PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo1R02PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo1R02PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo1R02PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo1R02PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo1R02PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo1R02PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo1R02PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo1R02PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo1R02PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo1R02PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo1R02PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo1R02PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo1R02PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo1R02PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo1R02PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo1R02PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [134827, 17178, 13557, 33664, 55434, 103309, 25189, 130734, 33392, 46220, 46167, 30778, 97321,
    92132, 13777, 13716, 70712, 46137, 195, 5699, 17304, 349, 13662, 65899, 17959, 13865, 21545,
    46279, 71955, 154598, 50880, 21581, 153733, 13710, 62926, 79169, 22583, 17601, 34637, 62413,
    67638, 161546, 144188, 55922, 17393, 26089, 60508, 30910, 17775, 149295, 62814, 120842,
    155365, 110198, 49422, 39803, 86157, 113769, 80660, 53241, 70759, 103750, 34240, 19865, 708,
    150124, 87005, 168462, 33524, 6008, 80536, 62972, 46550, 67792, 96851, 96934, 819, 31076,
    50982, 633, 46720, 34331, 86139, 39312, 189681, 61224, 67608, 61360, 111540, 39507, 38962,
    39096, 112135, 101707, 40074, 179462, 1695, 155507, 24395, 31884, 77847, 145287, 1670, 145800,
    1701, 76784, 150426, 40098, 26181, 50408, 34823, 189707, 126957, 155558, 90584, 131230, 62117,
    189723, 131380, 27373, 105329, 102179, 51641, 7484, 7494, 77061, 155482, 41673, 41052, 161862,
    159473, 92845, 112010, 90180, 20744, 51217, 122972, 101826, 77435, 164791, 56522, 60767,
    103437, 87832, 155066, 149602, 20500, 141801, 50555, 26173, 7616, 130267, 141836, 90944,
    41003, 72575, 40660, 154266, 98174, 34971, 70795, 67934, 53465, 131826, 7938, 141602, 77344,
    73708, 111825, 93064, 82547, 159523, 155798, 79402, 2727, 2746, 2091, 140802, 51432, 79454,
    54787, 126083, 110682, 109109, 189730, 179536, 80338, 98276, 66499, 20881, 87705, 122303,
    155654, 9367, 80365, 64168, 155679, 114248, 73551, 113928, 98878, 93132, 102491, 110511,
    53044, 29941, 39942, 155459, 97205, 24528, 155576, 17816, 101807, 35854, 40702, 91344, 155761,
    110803, 9578, 1943, 20332, 60054, 54768, 20842, 99049, 19124, 189755, 115887, 30258, 183838,
    172002, 131848, 26515, 32533, 66526, 69062, 8159, 101647, 27295, 98445, 115549, 111970,
    127016, 115943, 31091, 15834, 68983, 92248, 142052, 109383, 54158, 189770, 116011, 42305,
    9753, 163173, 189611, 155941, 145704, 155955, 174146, 155995, 189789, 189799, 189812, 64492,
    87918, 69661, 123101, 156047, 60232, 177403, 128003, 189838, 151091, 189846, 99219, 189863,
    189876, 137837, 189903, 69811, 156058, 135602, 71195, 110730, 106272, 130609, 189908, 189934,
    142278, 189944, 189966, 156105, 30490, 128611, 185053, 189983, 19215, 189986, 178699, 88282,
    156148, 190001, 190020, 156227, 110387, 93553, 106806, 116620, 190033, 156277, 190055, 36799,
    156309, 160005, 88492, 180158, 83317, 154033, 28222, 86102, 164960, 4161, 142545, 88627,
    127589, 43663, 116854, 138407, 93758, 33075, 10962, 43719, 4391, 86746, 156399, 93875, 43830,
    43860, 190064, 190083, 190104, 190121, 43918, 190131, 117009, 163738, 190148, 93988, 146915,
    156463, 132989, 118417, 83570, 107200, 156565, 190168, 169943, 190183, 94169, 58412, 58444,
    37357, 129021, 44293, 162380, 156627, 161391, 190206, 156677, 179837, 187896, 11854, 156697,
    170887, 83916, 75236, 167393, 190213, 154505, 183442, 123720, 190227, 190243, 156716, 174579,
    75328, 190264, 31413, 32372, 190280, 143058, 23853, 156739, 139659, 190290, 12019, 96039,
    80082, 156758, 118540, 92115, 190319, 154470, 190332, 162051, 118572, 133524, 190343, 152321,
    185669, 18534, 172991, 186340, 113117, 16651, 147387, 156831, 107877, 44958, 100536, 190359,
    179073, 124485, 156873, 156883, 182733, 113384, 154891, 156924, 190375, 154213, 190398, 38268,
    156969, 67522, 133793, 190402, 190416, 111141, 157013, 122533, 185712, 190434, 160910, 140251,
    152614, 133832, 190452]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [127675, 141454, 157066, 157078, 133911, 182843, 84636, 157114, 157126, 100870, 157136, 190471,
    190480, 65577, 190499, 67179, 65718, 178088, 66964, 45761, 122586, 65775, 113673, 178114,
    134724]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 55392, 46010, 46029, 18693, 14062, 46118, 96608, 50330, 130743, 25494, 5659, 76474,
    77864, 29751, 17205, 50899, 101201, 13847, 13929, 54189, 62542, 13829, 141670, 266, 80706,
    153160, 21930, 72180, 147799, 51146, 128366, 25698, 39213, 51077, 39359, 87273, 136900, 46268,
    30118, 158179, 25629, 121726, 92346, 97418, 31822, 20053, 67676, 56187, 20070, 14293, 131062,
    51044, 144840, 115504, 485, 5990, 52894, 14191, 47296, 78119, 53097, 72300, 34529, 38915,
    97678, 54055, 1052, 81714, 30884, 39549, 25243, 190516, 15008, 66101, 144443, 157491, 166516,
    26573, 7922, 164850, 3088, 153817, 23047, 36053, 176067, 54917, 32154, 161202, 69017, 46303,
    921, 51173, 39104, 17534, 96841, 5924, 1575, 34393, 50462, 154640, 22688, 51259, 167860,
    96865, 32820, 51286, 105602, 131368, 98072, 32016, 40178, 190532, 144375, 35793, 111958,
    112172, 92703, 112192, 140384, 46712, 40728, 78219, 162068, 168398, 127737, 63485, 159613,
    112037, 92859, 49608, 150611, 69197, 115803, 56829, 47473, 15796, 98260, 30215, 66446, 21675,
    162143, 79459, 18215, 155887, 155811, 153849, 9315, 3218, 98319, 42267, 149670, 157610,
    190558, 158787, 158531, 110712, 68211, 159116, 88193, 177546, 91460, 186803, 151505, 61664,
    154444, 58019, 93653, 36909, 129689, 158636, 156343, 168414, 85566, 18453, 58091, 190564,
    159005, 190577]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [24144, 16, 5668, 13907, 19472, 61353, 52508, 72004, 60848, 135028, 54661, 30762, 136945, 297,
    38883, 17463, 7561, 149877, 57303, 113988, 63519, 30962, 102270, 190594, 53563, 60655, 177848]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 25477, 140, 5668, 32493, 60848, 153721, 135028, 119081, 110150, 52508, 61353, 21605, 38721,
    46751, 120963, 1280, 95272, 134957, 34022, 161835, 18080, 22049, 190609, 69156, 63519, 66367,
    187426, 77399, 150755, 63586, 53563, 163082, 9336, 141931, 146208, 190626, 3624, 27885, 60655,
    36873, 190647, 189093, 190661]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [24144, 16, 5668, 119081, 84967, 52508, 55833, 32493, 60848, 23749, 71919, 135028, 54661, 90127,
    17463, 30802, 66025, 34022, 149877, 57303, 190609, 102270, 53563, 60655, 48825]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [23499, 25477, 94634, 49218, 153713, 21605, 13907, 136078, 72004, 1280, 30762, 126868, 136945,
    297, 22456, 23522, 46751, 134957, 148463, 33980, 71576, 92601, 137154, 141234, 82398, 102270,
    158202, 63586, 141273, 190679, 137624]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 32476, 46031, 158141, 94617, 17205, 25477, 38747, 118843, 32493, 50903, 18813, 19458,
    110150, 29764, 153721, 13929, 72180, 84984, 38857, 25702, 25715, 6107, 34022, 136971, 121726,
    39213, 171084, 157449, 223, 968, 136900, 14195, 56123, 17236, 131062, 50530, 740, 754, 21930,
    14507, 6566, 848, 62846, 144915, 6674, 128366, 6816, 166491, 39407, 62676, 31822, 61200,
    34393, 155455, 190516, 80257, 124657, 52894, 1575, 81714, 155034, 127793, 29957, 54733,
    157491, 149112, 18926, 7039, 153804, 150540, 41702, 3147, 162129, 53097, 72300, 39104, 46751,
    71576, 15008, 96882, 40054, 47283, 7252, 141740, 26572, 40174, 190609, 7691, 41641, 50568,
    109002, 72415, 153865, 166392, 90087, 171716, 176109, 140398, 61470, 46712, 8476, 56772,
    73280, 143714, 69197, 115802, 153817, 187426, 158744, 157513, 82407, 120963, 163082, 111841,
    122306, 150185, 50469, 154661, 22688, 51259, 122811, 78293, 119779, 49589, 92703, 174652,
    176120, 178145, 162068, 174853, 49608, 67072, 66367, 112050, 23047, 128470, 77399, 60073,
    150755, 126053, 64023, 66429, 184891, 54917, 55578, 186720, 105716, 155887, 176135, 8712,
    9315, 64129, 190702, 47547, 9336, 141931, 71050, 41447, 140432, 8815, 68591, 111596, 124272,
    97813, 91760, 174890, 102451, 18309, 190710, 137624, 145485, 157610, 120173, 146208, 190728,
    142164, 149454, 158235, 184973, 190740, 190760, 190781, 3624, 120285, 163450, 91460, 77542,
    190791, 145565, 109594, 153625, 181501, 190647, 85566, 190815, 58091, 186276, 158845, 136471,
    190564, 159005, 83438, 190824, 190577, 161326, 151744, 148403, 28648, 172612, 123539, 11590,
    86361, 58450, 155177, 107434, 190833, 79017, 44585, 11894, 190857, 190868, 190893, 94342,
    190908, 178353, 123740, 190915, 190661]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35, 46010, 55392, 18693, 136481, 38721, 130745, 25494, 54189, 5659, 29751, 13829, 50330, 76474,
    101201, 14062, 136078, 266, 5668, 158179, 141529, 141670, 119081, 51146, 80706, 130852, 62542,
    30118, 147799, 153255, 25629, 51044, 115504, 81245, 5990, 30802, 56187, 14191, 144840, 61353,
    40433, 166516, 26307, 7922, 63485, 32154, 96841, 19713, 1280, 1052, 154640, 130540, 96865,
    131368, 92820, 190532, 98091, 112192, 141234, 168398, 69156, 127735, 41247, 8024, 63586,
    161202, 3218, 42267, 137752, 158787, 69728, 9982, 190626, 159116, 88193, 177546, 61664, 28173,
    36909, 18453, 160688]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [55392, 136481, 38721, 90, 98, 17340, 130745, 31508, 25494, 78268, 136078, 31318, 141529, 5668,
    19598, 34747, 19506, 25619, 39444, 158038, 137049, 29830, 31589, 150028, 61064, 54652, 999,
    30802, 5917, 127767, 81824, 67570, 130760, 34353, 6518, 78080, 49258, 19565, 59845, 76874,
    61353, 81245, 96867, 91605, 9486, 7323, 161729, 14715, 63485, 8505, 53563, 59595, 34413,
    19713, 67597, 66025, 153255, 55882, 154640, 130540, 1344, 1373, 39959, 102040, 39991, 122835,
    129549, 86054, 154339, 96697, 92820, 26344, 98091, 78306, 90100, 69156, 105692, 105528, 57153,
    63586, 71397, 173594, 53574, 150842, 141266, 47962, 41430, 103536, 30065, 163088, 146034,
    24747, 15453, 190936, 57608, 9980, 3498, 190947, 42767, 48469, 10810, 10823, 88686, 10871,
    190973, 158118, 190985, 160509, 11944, 143083, 160675, 160688]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30, 55392, 90, 54189, 60848, 71919, 67570, 335, 31320, 13829, 50330, 135028, 111224, 5668,
    90883, 72268, 76474, 5691, 19598, 87273, 6424, 39444, 90113, 25619, 80706, 62542, 19506,
    31589, 150028, 61064, 119081, 90048, 34353, 30802, 95272, 127775, 6520, 158223, 130760, 59845,
    56187, 158168, 62996, 149514, 26307, 161729, 77377, 36059, 2013, 158422, 158384, 179503,
    115742, 20053, 24344, 61323, 31047, 29891, 76874, 66025, 30118, 153255, 154538, 144840,
    154640, 63008, 130540, 96867, 91605, 110768, 102040, 149874, 86054, 26344, 69156, 158383,
    41247, 8024, 92889, 53563, 173594, 53574, 119979, 68601, 9982, 185013, 191000, 88193, 191014,
    61664, 191031, 10823, 10871, 138727, 191047, 147155, 100364, 158485]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [23499, 35, 46010, 18693, 25494, 90, 49218, 136481, 17340, 5659, 29751, 14062, 38721, 136078,
    115504, 25170, 55636, 39444, 39456, 130852, 141529, 78268, 29830, 141670, 29891, 51044,
    144840, 126841, 25629, 147799, 191064, 91508, 49258, 19713, 71562, 190532, 1540, 51753, 59802,
    128487, 59595, 96841, 30118, 154640, 92601, 91624, 131368, 92820, 7922, 141234, 63485, 22845,
    32154, 8024, 158202, 63586, 190594, 71397, 161202, 53574, 148984, 26867, 41430, 157628, 42767,
    190985, 160509, 191080, 58613, 143042, 58739, 191103, 134667, 160688, 179011]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [3, 55392, 46045, 46031, 94617, 5668, 5641, 50330, 140, 76474, 335, 38747, 18813, 62542, 84967,
    84984, 31510, 101201, 54189, 134993, 71919, 5659, 32493, 31589, 50899, 31277, 55731, 60848,
    13829, 61064, 22109, 21930, 29764, 51146, 72378, 80706, 153721, 25505, 25619, 119081, 128362,
    19506, 90048, 17236, 25698, 39161, 147799, 54661, 122792, 101408, 46268, 32518, 87273, 127775,
    39733, 266, 38859, 135028, 153255, 56187, 6424, 90883, 144915, 144840, 20053, 76874, 95272,
    31709, 121726, 115504, 921, 23566, 19598, 81714, 14507, 6564, 25243, 34022, 63316, 161835,
    159056, 59789, 153804, 24344, 72300, 31047, 38915, 30802, 66025, 34395, 30118, 154538, 154661,
    15008, 112157, 59649, 137123, 131140, 22049, 105602, 54723, 26315, 80257, 7330, 96349, 1765,
    40178, 150506, 111958, 113902, 7922, 70967, 140347, 56772, 47473, 2013, 157513, 158223,
    163082, 73503, 56954, 150185, 34413, 51173, 53097, 953, 61323, 34529, 5924, 1575, 61200,
    46751, 154640, 122811, 40433, 127793, 110768, 8985, 73108, 15607, 166516, 129991, 154339,
    190609, 131368, 46899, 26344, 190532, 54877, 171716, 49589, 47401, 112172, 20665, 60710,
    73223, 59971, 82398, 115771, 68911, 9043, 168398, 69156, 9135, 127735, 49608, 67080, 139392,
    69197, 153817, 22345, 56829, 150755, 36053, 115977, 109307, 66429, 27474, 41247, 30240, 55578,
    162129, 8024, 53563, 158422, 30042, 155887, 9315, 126161, 119979, 3218, 115720, 41447, 111841,
    174890, 92980, 155685, 126206, 104020, 68601, 42267, 149670, 157610, 120173, 146208, 191106,
    9982, 69777, 88095, 53722, 190626, 33539, 191014, 139455, 190791, 148123, 188350, 116685,
    61664, 36909, 181501, 190647, 191031, 85566, 4219, 4252, 151696, 28367, 190564, 159005, 52945,
    89053, 11631, 83764, 191047, 102986, 147155, 159196, 191120, 159238, 155237, 159248, 22284,
    89413]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16, 35, 24144, 46010, 49236, 17205, 90127, 52508, 23749, 25494, 125746, 55833, 18693, 26573,
    111224, 5691, 34442, 33599, 129921, 157491, 57303, 21784, 102270, 32154, 92889, 73438, 48825]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30, 60423, 158141, 60689, 23749, 130760, 150028, 25477, 31320, 14334, 90113, 111224, 54517,
    223, 19458, 67570, 124657, 33599, 72136, 92509, 72180, 136007, 158168, 26572, 5691, 968,
    155032, 62846, 25715, 166491, 95283, 94654, 60591, 91605, 29957, 51286, 86054, 177281, 158383,
    77377, 66367, 186720, 92889, 47933, 73438, 115742, 27597, 191148, 10871, 100364]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30, 24144, 49183, 60423, 52465, 158141, 49236, 31320, 130760, 14334, 90127, 72136, 111224,
    23956, 125746, 55833, 5691, 55447, 29868, 33599, 155032, 136007, 30886, 95283, 26557, 57303,
    21784, 78460, 92889, 73438, 9379, 115742, 191156, 191175, 121674, 159322, 100364]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35, 46010, 130745, 77864, 13929, 96608, 52508, 25477, 141670, 17205, 25494, 90127, 14062,
    19458, 131062, 31822, 72180, 14293, 72136, 46349, 14191, 158179, 157491, 26572, 5990, 30884,
    62676, 71576, 47283, 92703, 174652, 141234, 176120, 63485, 159613, 66367, 32154, 69728,
    110712, 177546, 18453, 191194]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23499, 3, 35, 46010, 136481, 18693, 158141, 62542, 25477, 55636, 25494, 38721, 49218, 54189,
    5659, 29751, 13829, 17340, 72180, 136078, 266, 50899, 13929, 38857, 191064, 14062, 97418,
    147799, 31822, 6695, 29830, 153713, 148463, 121726, 30762, 115504, 141529, 141670, 30118,
    144840, 39213, 17236, 29891, 52894, 131062, 51044, 130852, 19713, 67676, 1280, 55895, 1540,
    20053, 46303, 72300, 76846, 34393, 1052, 1646, 92601, 131368, 166378, 109002, 190532, 164850,
    168398, 59802, 161202, 39104, 96841, 71576, 154640, 51259, 32016, 150510, 119768, 7922,
    161855, 112192, 141234, 78219, 8476, 162068, 63485, 23827, 140789, 63505, 56829, 60073, 64023,
    66429, 66463, 8024, 158202, 63586, 150639, 82407, 120963, 72953, 47547, 41430, 3218, 71050,
    42259, 137624, 82719, 151056, 137752, 157628, 3441, 158787, 69728, 88048, 11590, 160509,
    191080, 141135, 177084, 44585, 58613, 191194, 191209, 160688, 179011]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [46118, 101201, 297, 94634, 13847, 72004, 136945, 77864, 46264, 153189, 20070, 136900, 71562,
    39066, 25698, 1853, 69017, 23522, 51173, 53097, 54055, 22456, 22688, 96865, 7195, 66101,
    115935, 127735, 92859, 158744, 98260, 54917, 9315, 30339, 190679, 159697, 191227, 158531,
    27768, 172783, 16551, 191247]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [17163, 25170, 297, 32493, 72004, 144175, 136900, 126841, 39456, 71566, 47756, 53574, 39053,
    53097, 60866, 25629, 62676, 22688, 7195, 111680, 190609, 92820, 115935, 51753, 187426, 122948,
    163082, 9315, 148984, 30339, 191255, 146208, 191227, 27768, 190985, 143042]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [101201, 297, 13847, 32493, 80706, 136945, 77864, 46264, 153255, 20070, 34022, 136900, 190516,
    97678, 25629, 25698, 62676, 69017, 96865, 2383, 66101, 190609, 72415, 35793, 178145, 127735,
    112037, 187426, 158744, 150755, 54917, 9315, 190679, 159697, 157610, 146208, 9982, 158531,
    190740, 88193, 191247, 190661]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [17163, 46118, 101201, 297, 94634, 13847, 22309, 72004, 39826, 126841, 136945, 46110, 110188,
    39456, 32493, 77864, 31532, 71566, 39066, 25698, 47756, 47416, 69017, 23522, 39053, 17462,
    6776, 119516, 111680, 162614, 30339, 14826, 191255, 191227, 27768, 157681, 143042]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [33664, 153140, 46031, 13591, 5601, 18813, 150012, 94617, 118843, 134174, 60435, 46245, 33392,
    130517, 17434, 13838, 29766, 17725, 49465, 130769, 50306, 59595, 78264, 49258, 139284, 19458,
    13796, 17361, 19565, 135039, 13710, 38859, 141148, 61113, 13929, 50880, 17710, 5800, 5699,
    17340, 54652, 6044, 150185, 46720, 34493, 150054, 31046, 19631, 150070, 130818, 34413, 67597,
    38962, 62986, 1280, 6010, 50930, 67762, 105222, 144188, 17567, 105173, 171668, 76859, 25867,
    126858, 113756, 6156, 139308, 6331, 6700, 79993, 76676, 150265, 38915, 34072, 39444, 136912,
    101487, 150143, 168460, 72102, 46768, 63007, 70759, 6637, 167825, 150245, 101424, 97531,
    95225, 18861, 52833, 5917, 60486, 130919, 81805, 191271, 150313, 101363, 150298, 59845, 52894,
    39330, 633, 150195, 150083, 32865, 51617, 7545, 35070, 98595, 90139, 90484, 190609, 97720,
    7039, 105441, 139345, 102166, 150346, 26469, 21770, 87305, 105813, 112157, 66167, 24528,
    54723, 50408, 150454, 110216, 35728, 86545, 46876, 94753, 150492, 20200, 86001, 162902, 56684,
    70879, 26664, 191288, 34969, 164781, 95564, 57153, 63552, 36141, 122972, 53539, 68981, 150639,
    18285, 105576, 18311, 131614, 150691, 105594, 50638, 149514, 7160, 18075, 97895, 82140, 56576,
    105281, 145858, 143635, 150438, 191307, 39991, 103834, 56427, 131230, 34844, 7323, 129567,
    161129, 46894, 2509, 30913, 72781, 66056, 23948, 24576, 98249, 82158, 137463, 40702, 150564,
    9027, 82179, 150399, 105528, 143776, 66340, 2608, 27463, 61503, 165409, 95804, 154961, 19124,
    52673, 125421, 41861, 53401, 135730, 51231, 175570, 158221, 148728, 150787, 36218, 110674,
    9280, 67307, 87595, 109322, 53574, 64129, 162182, 47960, 119968, 14847, 69323, 47104, 64243,
    120140, 174056, 102451, 98894, 150675, 153607, 9397, 180296, 36257, 124293, 52579, 24799,
    20996, 55083, 144222, 8197, 27351, 94743, 115549, 62072, 191326, 140259, 161729, 119779,
    188888, 59755, 77847, 52651, 169044, 52851, 49585, 129598, 61470, 81303, 82074, 118235, 8430,
    77331, 77358, 56772, 124737, 36469, 22789, 139393, 105684, 47460, 60052, 124256, 54768,
    120909, 51432, 36545, 90968, 150842, 82424, 91384, 126118, 87028, 96081, 14866, 111841,
    150889, 174890, 87737, 146034, 90715, 20037, 60120, 73075, 61590, 49616, 41625, 14987, 49748,
    150902, 109249, 49600, 35974, 67080, 150748, 47477, 140802, 8019, 150851, 69286, 20881,
    155060, 153371, 53658, 86030, 191343, 110886, 50007, 177358, 9755, 187493, 163229, 191356,
    191373, 128003, 191376, 191393, 191422, 189876, 9980, 42573, 172071, 151132, 191432, 9990,
    158227, 129638, 53763, 191441, 30479, 151215, 163420, 91853, 151240, 99515, 151248, 191467,
    151273, 186625, 169369, 70071, 48311, 169428, 53828, 151305, 182024, 173921, 106680, 172313,
    134622, 55236, 151407, 191474, 10551, 191489, 176167, 191504, 191527, 151450, 106916, 151475,
    151494, 156309, 151539, 151583, 106992, 191546, 151605, 185174, 154782, 130468, 151651,
    151669, 166236, 182189, 175662, 74203, 132652, 4237, 151696, 116793, 10823, 136471, 191565,
    128855, 191579, 124850, 130507, 50120, 50135, 48528, 123505, 43991, 146925, 11281, 48591,
    191584, 151850, 74708, 123567, 77644, 4814, 169874, 28714, 85710, 107289, 151920, 151941,
    81346, 21289, 160501, 11630, 83765, 129003, 44193, 58412, 58444, 44248, 109752, 152037,
    113032, 83813, 152069, 44364, 152108, 48688, 162096, 37533, 94284, 48727, 44488, 177783,
    44562, 152170, 149053]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [140299, 152192, 110995, 32364, 100211, 89210, 129074, 164035, 190241, 191194, 58683, 94342,
    31413, 37816, 178353, 138727, 94386, 96039, 164111, 95620, 184221, 178992, 107725, 12081,
    184264, 149501, 141563, 152298, 189282, 130682, 84148, 159330, 89375, 159212, 117458, 159240,
    58892, 100556, 48869, 50739, 125582, 129205, 143163, 37987, 138850, 182594, 50752, 191604,
    45114, 140962, 38053, 55372, 152463, 191626, 133812, 152553, 160910, 152566, 191636, 152601,
    12765, 23333, 16778, 152630, 66860, 152668, 81410, 61741, 78713, 157114, 59312, 100870,
    164479, 84648, 162438, 152691, 152716, 38473, 191652, 89714, 12905, 152736, 45516, 89806,
    31231, 29451, 65598, 66958, 152773, 147675, 191664, 152784, 121186, 78782, 16895, 49022,
    191694, 191704, 13100, 152879, 152924, 152995, 191715, 122022, 89915, 134082, 153034, 19358,
    153045, 182914, 118758, 153100, 175961, 13472, 121204, 191734]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 5519, 17178, 158141, 25170, 32493, 59551, 13893, 159356, 17249, 250, 46139, 90, 13777,
    68525, 153721, 205, 25477, 21545, 223, 21930, 29830, 50903, 72180, 5668, 134150, 46279,
    130745, 136971, 21571, 130964, 119496, 78080, 121726, 150220, 30778, 61931, 17658, 278, 1210,
    59643, 62814, 34047, 34022, 60508, 81824, 51127, 25702, 155381, 6674, 19865, 6518, 6640, 848,
    62413, 14140, 19951, 66025, 76573, 14024, 21618, 120858, 78879, 33526, 62926, 86592, 76874,
    39036, 19646, 137049, 72415, 34353, 79183, 96867, 26534, 7691, 77224, 137294, 153887, 7484,
    153910, 23047, 128470, 22345, 136035, 82407, 63649, 72985, 8183, 22069, 115854, 67638, 29941,
    111916, 96882, 22049, 76784, 8273, 90584, 26572, 40174, 86054, 134428, 54862, 47807, 175750,
    164766, 72744, 105353, 40268, 191751, 178194, 7494, 15697, 153804, 8379, 73280, 147973,
    112050, 153817, 131732, 31101, 9225, 159531, 184891, 71397, 131460, 120963, 109109, 173594,
    51843, 53593, 154639, 18341, 187464, 86276, 56964, 103815, 50469, 154661, 91605, 94825,
    145002, 26173, 26187, 149860, 125827, 85882, 129549, 1728, 1765, 18926, 14715, 101743, 109002,
    1860, 153264, 77020, 153891, 47831, 115571, 90100, 176120, 137602, 73248, 162068, 168389,
    63477, 35447, 143714, 82537, 69197, 162614, 2689, 79402, 186720, 2193, 145947, 73094, 73919,
    191764, 64338, 172022, 18359, 69739, 66688, 137837, 88023, 191787, 71256, 191797, 88394,
    110232, 159980, 191809, 110395, 181442, 116630, 74030, 36799, 160005, 10810, 136872, 159005,
    37036, 83438, 10871, 21257, 191829, 171369, 175875, 160563, 79017, 154099, 160670, 78603,
    123752, 176594, 180009, 141003, 191855, 190432, 153652, 76049, 12895, 59333, 16862, 162661,
    70539, 70550, 162472, 84735, 25117, 108794, 29632, 191862, 68491]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [60423, 136481, 31508, 17269, 38747, 70712, 134197, 154598, 17304, 80625, 38770, 136078, 141529,
    50870, 25459, 65899, 17236, 39096, 126841, 55694, 34393, 34747, 31822, 111224, 13716, 17393,
    61200, 19774, 80660, 13865, 96859, 78172, 110198, 81779, 52830, 39213, 150124, 15550, 61224,
    59692, 76927, 162129, 105716, 34637, 819, 968, 140718, 131025, 187400, 59710, 9486, 25290,
    80257, 46918, 145662, 40245, 71610, 127016, 90180, 30240, 85785, 63611, 92889, 179536, 53097,
    6816, 30802, 114022, 22688, 51259, 154339, 135306, 67047, 20655, 130594, 41702, 7938, 141602,
    2528, 174853, 77377, 35476, 157513, 82547, 154300, 105983, 15834, 115887, 47918, 166699,
    51978, 154713, 71069, 186421, 159868, 27728, 159875, 190947, 184981, 42767, 189934, 189944,
    120285, 16155, 99693, 190564, 95041, 11590, 162041, 182408, 11944, 156716, 123730, 190290,
    190332, 133793, 45263, 133911, 89791]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [33654, 68658, 19397, 22423, 81760, 33806, 38747, 103306, 136481, 52483, 31508, 134748, 71998,
    134233, 22088, 134188, 55694, 17269, 33927, 134197, 71935, 111224, 22002, 126841, 147813,
    115478, 38770, 161579, 25263, 19774, 141529, 17952, 52830, 51077, 6996, 140, 13617, 141058,
    140718, 97630, 76927, 96859, 34747, 34754, 61224, 154349, 191876, 21676, 35522, 153344, 77463,
    150715, 82513, 8950, 61003, 76644, 14277, 77176, 153215, 34521, 91320, 1130, 23567, 34227,
    49501, 187400, 174793, 59692, 67742, 34854, 163050, 7713, 135306, 31386, 105384, 153940,
    35268, 63383, 130594, 78196, 174853, 77377, 52569, 35476, 105969, 15826, 136182, 8622, 32166,
    63619, 54792, 53410, 124754, 71414, 67283, 166699, 51978, 60218, 159875, 127027, 191894,
    99693, 128316, 10898, 191906, 142817, 130665, 144295, 130105, 89243, 184193, 80136, 45440,
    154912, 161081]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [33654, 55392, 52465, 60423, 19397, 68658, 70712, 38747, 22423, 134197, 71919, 17269, 25459,
    31508, 50870, 71998, 55694, 65899, 46401, 60848, 39096, 19774, 13865, 14277, 6502, 15550,
    80660, 13617, 61002, 34747, 49711, 87182, 34227, 105716, 153344, 73614, 34629, 34521, 968,
    61200, 14507, 187389, 78168, 186148, 61224, 9486, 25290, 76927, 82167, 141237, 71610, 127016,
    162129, 32162, 85785, 92889, 46490, 30802, 91320, 154538, 119081, 97630, 6996, 114022, 67734,
    29957, 80257, 154349, 31386, 22771, 35268, 125314, 130594, 78196, 141602, 164853, 112245,
    77377, 73312, 99049, 35476, 2033, 122165, 154300, 15834, 63611, 163138, 53410, 67283, 150715,
    51978, 154713, 71069, 184981, 21218, 163724, 190564, 10898, 58361, 89243, 45263, 157098,
    154169]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [33654, 19397, 22423, 81760, 25451, 33806, 136481, 55636, 134748, 52483, 134231, 33927, 153229,
    80625, 71935, 126841, 17952, 22002, 5634, 141058, 161579, 19757, 155425, 49218, 13716, 141529,
    153733, 34393, 35029, 115478, 14041, 131025, 80660, 76644, 17393, 968, 81779, 52830, 94685,
    31822, 110298, 140718, 61224, 76927, 23567, 78168, 187400, 191925, 78836, 25290, 129991,
    154349, 191876, 105308, 102206, 24479, 115941, 105983, 85785, 105716, 67283, 71069, 61003,
    34691, 34637, 14277, 96859, 39066, 153260, 34227, 49501, 31843, 59692, 1701, 191950, 7679,
    87361, 34854, 141836, 145662, 159395, 98677, 153940, 35268, 78196, 7938, 90180, 174853,
    115783, 154570, 3147, 15826, 158202, 136182, 8622, 63619, 166699, 47658, 112114, 154713,
    82364, 60218, 159875, 190947, 172107, 159913, 175714, 99698, 154033, 183595, 90359, 142817,
    130665, 154505, 156716, 123730, 89243, 184193, 80136, 45263, 154912, 161081]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [33652, 5519, 19397, 22423, 17178, 61770, 136481, 103306, 25170, 65, 153171, 68658, 17249,
    52483, 90, 33927, 81760, 46139, 33806, 159346, 59551, 140, 22088, 111224, 19451, 21545,
    134188, 5759, 110457, 134233, 25525, 13893, 17269, 19408, 21571, 71935, 33963, 134748, 365,
    5668, 71998, 134197, 223, 55717, 77879, 187367, 13617, 61002, 296, 39036, 19632, 22002,
    166352, 124164, 17626, 31059, 25735, 130964, 25263, 147813, 115478, 34047, 166491, 161579,
    136445, 53246, 97630, 930, 153215, 6816, 34754, 20490, 62392, 191967, 91591, 14195, 149284,
    101382, 168472, 14277, 95472, 1210, 35029, 90903, 17952, 141058, 6746, 96851, 19951, 34521,
    97669, 187389, 76623, 6640, 140718, 27474, 22068, 19808, 77176, 1130, 150220, 49501, 108850,
    101455, 154349, 35476, 136045, 77463, 191981, 150715, 39104, 29933, 46311, 59643, 34227,
    61222, 67709, 91605, 26572, 17781, 134428, 54862, 163050, 101743, 98064, 7713, 76944, 40622,
    26363, 54876, 72415, 135300, 98121, 115637, 35226, 63383, 140125, 9212, 9225, 122165, 2053,
    105969, 53522, 53410, 137550, 97821, 153246, 90230, 136838, 8185, 8950, 76644, 97690, 134288,
    91320, 153260, 23567, 40349, 61392, 174793, 154661, 175440, 111654, 135245, 9484, 141751,
    24547, 56617, 34854, 1765, 95523, 109002, 175750, 77224, 78306, 40268, 101800, 15129, 171971,
    153940, 35268, 144861, 78196, 135871, 137602, 7968, 63485, 174853, 77377, 92869, 114008,
    20775, 154570, 52569, 98715, 79394, 184891, 136182, 8622, 32166, 71397, 124754, 71414, 67283,
    109109, 47567, 73521, 26520, 155836, 47988, 57207, 173898, 146017, 73854, 91700, 92991, 85255,
    174097, 137698, 159875, 120227, 191998, 93474, 99672, 153449, 106932, 151464, 192004, 10810,
    192027, 128843, 192039, 116884, 74857, 130665, 94174, 144295, 130105, 175875, 44422, 155312,
    190856, 133261, 58696, 184193, 192061, 114777, 58856, 85420, 84333, 192074, 121123, 153652,
    31435, 164566, 165872, 45700, 153532, 108601, 154912, 192092]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35, 52465, 50903, 13577, 38747, 250, 5634, 119048, 55694, 134150, 31261, 71979, 31508, 110298,
    51077, 64067, 115854, 76874, 66025, 137049, 6996, 96257, 192097, 35522, 73919, 25477, 145340,
    5894, 33599, 67638, 25702, 78879, 144988, 63327, 129549, 7409, 178194, 7101, 130594, 9578,
    153817, 19140, 63619, 82407, 120963, 191894, 27751, 68211, 192118, 10898, 23850, 111092,
    108695]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [13525, 52465, 18716, 38747, 13577, 5634, 81623, 13653, 29779, 25542, 31568, 70713, 144192,
    33779, 31261, 134150, 71979, 110188, 131034, 34641, 17544, 23931, 144988, 101681, 96257,
    49896, 27249, 47594, 55694, 46490, 5894, 67638, 39258, 98014, 40513, 17669, 178194, 121546,
    148035, 63619, 137244, 42650, 180439, 192129, 163961, 23850, 85364, 165188, 192146, 192172,
    108697]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [13525, 52465, 18716, 50903, 49183, 38747, 13577, 130760, 79127, 25542, 31568, 70713, 29779,
    144192, 31261, 61893, 81623, 33779, 71979, 819, 76874, 23931, 39252, 131034, 111624, 96257,
    57400, 49896, 73919, 55694, 31508, 46490, 67638, 127767, 51077, 18951, 114022, 31994, 192178,
    98014, 98089, 166392, 17669, 130594, 120963, 60767, 47577, 110784, 64338, 191894, 166831,
    16082, 180439, 175848, 23850, 165188, 103156]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [54004, 35, 18716, 5634, 19757, 70713, 134150, 144192, 31792, 52830, 126841, 110188, 54616,
    6838, 110298, 25451, 34641, 970, 76784, 35522, 115854, 25477, 848, 46479, 145340, 76874, 5894,
    25702, 137049, 79107, 144988, 59654, 26698, 192097, 113909, 137244, 42650, 90359, 154901,
    121300, 59247]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [33654, 49183, 52465, 5519, 19397, 60423, 158141, 22423, 136481, 61770, 103306, 68658, 71979,
    250, 33806, 38747, 17249, 59551, 81760, 111224, 134178, 21581, 29779, 71935, 60848, 130760,
    25525, 17269, 134197, 31508, 50903, 55731, 13893, 5668, 13617, 55694, 223, 61002, 147813,
    54603, 19451, 528, 77879, 121726, 166352, 150220, 76874, 19774, 127767, 14195, 186148, 62413,
    14277, 819, 19646, 17626, 76776, 6640, 25901, 77176, 34521, 66025, 35029, 34227, 6518, 6958,
    6996, 101455, 186107, 46540, 134288, 29933, 25702, 166491, 175519, 51077, 72415, 62926, 1130,
    33599, 1210, 59643, 187389, 119081, 81824, 97630, 154349, 76944, 98089, 98121, 41776, 60767,
    153344, 150715, 187464, 34353, 25594, 34747, 46490, 34775, 111624, 7594, 129549, 40174, 54862,
    163050, 7691, 77224, 166392, 40268, 35268, 63383, 130594, 141237, 176120, 63485, 77377, 66414,
    35476, 9225, 21676, 30254, 136045, 19140, 57400, 67283, 155836, 139410, 97821, 91700, 153242,
    92991, 85255, 90691, 8183, 134533, 110788, 174097, 73919, 8950, 35686, 19808, 91320, 67638,
    87182, 61392, 87281, 1335, 114022, 174793, 91605, 7573, 14640, 155576, 101743, 135300, 101800,
    15654, 171971, 105384, 78196, 135871, 109102, 146049, 137602, 164853, 68911, 73280, 112245,
    147973, 2633, 82537, 140125, 2033, 122165, 36081, 126053, 154300, 32162, 71399, 163138, 53410,
    124754, 131462, 120963, 109111, 47577, 57207, 8159, 146017, 73854, 48106, 42341, 192203,
    191894, 120227, 42906, 191014, 183964, 192218, 93474, 175848, 99672, 172300, 99693, 10418,
    163542, 93664, 192232, 163724, 21257, 58361, 144295, 130105, 44528, 162041, 155184, 23850,
    184195, 58856, 192249, 84333, 192074, 192269, 164448, 103156, 105105, 183717, 108601, 154912,
    108794, 124155]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [13525, 35, 17178, 31568, 33927, 62852, 159356, 71919, 25477, 61200, 19660, 62392, 18951, 96718,
    39096, 24344, 61323, 19951, 67676, 39036, 79127, 78879, 15550, 90100, 186720, 85785, 73614,
    848, 164687, 30802, 39252, 416, 153756, 14024, 80257, 22771, 36433, 51978, 64338, 142473,
    142817, 92177, 117257, 154169]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [13525, 17178, 13577, 183770, 187367, 365, 25459, 25542, 55717, 31568, 79127, 29868, 25735,
    33927, 159346, 53246, 91591, 71919, 62040, 19951, 95472, 96718, 61893, 110457, 141058, 39252,
    14024, 191967, 158038, 103750, 18951, 40622, 49896, 136838, 77463, 73614, 55979, 114794,
    62392, 192178, 24547, 26363, 54876, 144861, 184891, 96441, 61828, 126241, 159906, 127027,
    180439, 106932, 190856, 117257, 165872]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [13525, 13557, 226, 13577, 183770, 31568, 46064, 126834, 25459, 55717, 25540, 62852, 61064,
    110457, 6907, 55999, 19660, 91591, 22570, 71919, 61200, 53246, 18951, 26048, 61893, 24344,
    164687, 55979, 127219, 96718, 78879, 24547, 49896, 101891, 73614, 848, 39096, 61323, 33526,
    67676, 39252, 61077, 416, 110342, 56196, 1419, 54876, 32067, 67451, 144861, 7952, 184891,
    102344, 150640, 143819, 51978, 87766, 98528, 180439, 190856, 117257, 192277, 154169]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [35, 17178, 46139, 110457, 55717, 31568, 33927, 124164, 134150, 159356, 39036, 25735, 130964,
    25477, 296, 19951, 161579, 18951, 24547, 166699, 141058, 14024, 61222, 108850, 26363, 54876,
    186720, 77463, 848, 39066, 137049, 49501, 78879, 134428, 191876, 47807, 144861, 7968, 174853,
    192097, 114008, 128470, 184891, 136182, 82407, 71414, 64338, 127027, 106932, 175875, 44422,
    155312, 117257, 80136, 191855, 153652, 65400, 45440, 192092]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35, 33654, 5519, 13577, 19397, 17178, 22423, 136481, 17249, 52483, 46139, 159356, 81760, 25170,
    49218, 25451, 134748, 134233, 153171, 126841, 21545, 134150, 21571, 33927, 72180, 13895, 365,
    71935, 5668, 33806, 80625, 6582, 25477, 136971, 119496, 141529, 76644, 62795, 19632, 110188,
    154620, 25735, 22002, 153229, 31608, 115478, 161579, 124164, 136445, 5634, 23567, 25702,
    155381, 76573, 52830, 155425, 19757, 137049, 79107, 78879, 61003, 6838, 49501, 141058, 6816,
    39066, 46311, 150220, 110298, 140718, 136045, 17952, 96859, 145340, 76874, 91320, 970, 95472,
    35029, 67218, 26572, 86054, 154349, 76927, 77463, 22069, 115854, 34691, 848, 5894, 39036,
    84995, 34227, 145002, 76784, 149860, 78836, 17781, 72415, 137294, 135306, 171971, 109276,
    73280, 192097, 2713, 2095, 71397, 8631, 42025, 154639, 86276, 8950, 27522, 137244, 19951,
    153260, 31843, 67709, 144988, 154661, 59692, 59654, 7679, 2419, 40174, 56617, 98064, 1517,
    111947, 7409, 153264, 72744, 35226, 98677, 98147, 153940, 63081, 35006, 63383, 159584, 150540,
    41702, 168389, 174853, 115783, 35447, 93064, 69197, 92869, 153817, 154570, 9212, 98715,
    105983, 184891, 8622, 35522, 63619, 140823, 124754, 82407, 131460, 67283, 109109, 166699,
    73094, 69419, 69490, 60218, 192203, 137698, 192299, 159875, 192307, 190947, 159913, 175714,
    127027, 190740, 116260, 68211, 83071, 185091, 10432, 159980, 128316, 174683, 10871, 192328,
    192347, 90359, 191829, 130105, 175875, 122455, 155312, 81036, 192358, 174743, 172766, 133261,
    89243, 184193, 16532, 188458, 48885, 90458, 48903, 154901, 70344, 119142, 154912, 25117]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [158141, 97289, 71908, 134188, 250, 19408, 50903, 223, 205, 13632, 149, 55636, 13716, 153189,
    6518, 20490, 96709, 80660, 59643, 34047, 34022, 167900, 31822, 14041, 191062, 105308, 153910,
    115941, 23047, 85783, 57395, 8183, 73919, 17393, 134401, 1210, 6640, 32820, 178194, 24479,
    9578, 113909, 3147, 32166, 54442, 172107, 88388, 110232, 99698, 154033, 19244, 183595, 180033,
    156716, 123730, 191853, 191862, 68491]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [54004, 18716, 19408, 134188, 13632, 19451, 250, 187367, 134197, 33963, 154937, 25263, 90, 223,
    71998, 54616, 20490, 38797, 59551, 13617, 153189, 31792, 34047, 65, 55717, 296, 34641, 59643,
    6746, 14277, 46479, 34754, 1130, 1210, 6640, 174793, 131197, 1469, 102067, 1765, 15129, 26690,
    115941, 113909, 35476, 32166, 8183, 73605, 42650, 27751, 88388, 110232, 99698, 151464, 192004,
    192027, 192039, 116884, 180033, 192373]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [158141, 103306, 134188, 50903, 250, 22088, 19408, 13617, 205, 59551, 140, 147813, 134197,
    25263, 20490, 51077, 6518, 90, 17269, 223, 71998, 1210, 51127, 55717, 59643, 34047, 167892,
    7691, 54876, 35476, 21676, 150715, 73919, 65, 68658, 97690, 34353, 6746, 14277, 34754, 1130,
    67638, 6640, 97630, 61371, 174793, 129549, 24547, 1765, 54862, 163050, 101743, 26363, 15654,
    15129, 178194, 9578, 31101, 9225, 2053, 32166, 54792, 53410, 120963, 153344, 8183, 191797,
    88394, 93609, 192027, 192039, 12320, 84333, 143367, 68491]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [54004, 18716, 81177, 46167, 376, 19408, 149, 13632, 71908, 13716, 154937, 134188, 130909, 6518,
    90, 205, 219, 153189, 31792, 6094, 54616, 20490, 39655, 96296, 34641, 59643, 55826, 31822,
    14041, 98973, 97690, 46479, 62827, 90476, 167900, 174793, 26127, 105417, 15654, 15129, 15234,
    186691, 145031, 26690, 115941, 81318, 32166, 85783, 57395, 54931, 8183, 73605, 172107, 88388,
    99698, 171764, 183595, 192027, 180033, 192392, 59253]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [158141, 46031, 55392, 13591, 30725, 94617, 38747, 18813, 111224, 25459, 50870, 5668, 13716,
    19506, 13617, 71919, 31589, 130760, 150028, 55770, 61115, 5699, 67570, 17308, 60848, 250,
    46064, 134197, 130745, 17959, 140038, 21571, 61064, 29764, 17236, 153713, 5804, 278, 59595,
    70712, 34637, 39096, 24344, 34413, 53097, 61323, 23566, 136007, 14507, 46751, 150185, 31076,
    26091, 76874, 30802, 61200, 154538, 155034, 86577, 416, 19774, 119496, 168983, 819, 72136,
    144915, 55922, 62392, 34072, 158168, 139277, 101408, 86157, 155338, 17995, 139308, 119479,
    127767, 6520, 81824, 6977, 19598, 105236, 103750, 186148, 96718, 26041, 78879, 26048, 46513,
    95225, 18861, 62926, 66025, 15516, 119081, 120858, 39407, 39330, 81245, 33419, 34353, 67638,
    150298, 111540, 19874, 34715, 50469, 29957, 154640, 154661, 130540, 96882, 91605, 67717,
    24542, 103931, 80257, 143698, 166392, 162902, 103970, 115571, 92509, 115285, 15008, 112149,
    127793, 162949, 35070, 50408, 155576, 86569, 129991, 1765, 62157, 149009, 20192, 153887,
    102164, 105355, 56684, 105499, 162940, 169044, 157513, 2689, 154300, 41861, 148500, 2727,
    51432, 63611, 35549, 14866, 157558, 153344, 62182, 82364, 24070, 77531, 190516, 92486, 92665,
    7573, 7616, 102052, 129549, 26572, 125960, 7691, 101743, 163068, 1827, 77224, 1853, 86789,
    67451, 31386, 72791, 22771, 77050, 171143, 7494, 56296, 73155, 56323, 139314, 51345, 40702,
    153804, 113902, 9027, 162979, 78386, 92708, 141612, 192407, 27463, 68929, 73312, 61503, 36020,
    22345, 60052, 114208, 47477, 9212, 109285, 126053, 115837, 57153, 174834, 15834, 85785, 92889,
    183838, 30042, 109111, 163082, 155887, 51446, 67307, 63653, 145947, 53574, 192423, 9356,
    30065, 111841, 80565, 69062, 87832, 8159, 163088, 102451, 98894, 102491, 110788, 143819,
    158070, 24799, 98517, 55083, 82517, 35686, 54459, 122811, 51212, 150426, 86054, 154339, 35728,
    134434, 163050, 24393, 98089, 36339, 26642, 7484, 9525, 130594, 81301, 54908, 73280, 112245,
    8481, 147973, 49600, 77377, 143776, 2633, 131732, 1988, 2681, 54917, 68981, 2197, 47918,
    66499, 164791, 172002, 69286, 86230, 82426, 20895, 87697, 8828, 73854, 126206, 103873, 102509,
    8174, 36576, 2933, 105594, 124293, 22189, 51978, 47671, 20468, 78467, 95523, 79312, 61456,
    115771, 8430, 112037, 67080, 150748, 73307, 105684, 154961, 163138, 120963, 141931, 155654,
    27520, 191764, 93202, 157577, 9753, 145475, 163173, 163184, 82778, 157604, 64488, 82808,
    116143, 42460, 175764, 146208, 163274, 159769, 181878, 145188, 57679, 163290, 104059, 186421,
    189863, 192442, 88023, 192450, 42573, 172071, 163306, 172091, 156058, 174967, 3498, 9990,
    190740, 190636, 184981, 163324, 106272, 190781, 82922, 31169, 189908, 154003, 192467, 161956,
    189944, 124808, 178609, 88193, 138012, 64764, 163420, 42844, 91853, 120285, 71256, 191014,
    16074, 42996, 129664, 146427, 192483, 174017, 163450, 43074, 192503, 192520, 145504, 192530,
    93475, 106615, 3832, 192555, 192568, 158328, 116518, 110232, 192586, 3884, 71313, 57924,
    146525, 80390, 151407, 57938, 110387, 192595, 163542, 191527, 106836, 192612, 43418, 62246,
    141585, 163590, 151494, 88466, 185141, 163625, 36916, 181501, 93664, 127853, 191027, 85566,
    192631, 192232, 74203, 58076, 167080, 10810, 151696, 28367, 163724, 192647, 158845, 16347,
    190564, 159005, 138407, 161281, 132747, 10871, 4349, 163738, 117066, 192671, 192680, 151775,
    192690]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [48532, 85336, 192712, 11303, 172651, 191584, 104942, 151865, 192728, 176897, 180578, 44155,
    192750, 163861, 192754, 169943, 192782, 58412, 44248, 11740, 11894, 32320, 83972, 163989,
    89186, 11944, 32364, 89210, 164048, 100251, 143083, 138727, 179948, 172877, 191047, 189218,
    164147, 139671, 100364, 164191, 103007, 149491, 192788, 192801, 192057, 89334, 164192, 164208,
    94461, 85740, 192820, 155237, 103491, 12337, 192836, 5381, 5395, 45016, 192851, 75866, 113438,
    170680, 185712, 192878, 180888, 164374, 192881, 192903, 170815, 164422, 16778, 70344, 108286,
    192920, 152648, 164448, 135648, 126778, 192938, 154169, 191652, 78724, 164495, 192954, 45497,
    66958, 164522, 154191, 13008, 139127, 161040, 77823, 189505, 16895, 67179, 191694, 178088,
    100919, 192962, 183717, 192989, 29550, 164643, 122599, 184371, 193002, 193015, 120784, 184421,
    191862, 193029, 13476, 29680, 33519, 161103, 121204]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [134827, 30, 60423, 46045, 52465, 17178, 49183, 13557, 17269, 5691, 195, 84984, 50340, 30778,
    55434, 97350, 31320, 333, 5659, 103309, 32493, 13662, 38859, 134847, 153733, 31510, 59577,
    84967, 46245, 32518, 46220, 14334, 13777, 25715, 144188, 349, 90048, 148467, 79169, 120842,
    144840, 122792, 140703, 72268, 25619, 113776, 39161, 81916, 49422, 76474, 31047, 6566, 121726,
    17601, 188873, 54517, 87273, 70759, 61224, 87230, 71955, 103710, 61360, 46387, 17393, 33599,
    56187, 80706, 90113, 46550, 53561, 135028, 34331, 18824, 5924, 38962, 67676, 34395, 95272,
    72154, 145287, 77847, 52649, 66056, 73519, 114248, 50518, 62413, 14123, 97678, 80536, 54091,
    193042, 1670, 39959, 26263, 7330, 20578, 40660, 40245, 51641, 72641, 21784, 56772, 51381,
    72932, 41247, 162129, 2770, 41447, 80365, 155066, 98408, 173899, 97813, 17534, 34529, 94654,
    14589, 155459, 165356, 110768, 22049, 1701, 26146, 129921, 32848, 35110, 126957, 189723,
    190609, 177281, 41641, 26344, 78331, 15147, 7853, 153910, 109063, 90180, 69156, 114191,
    158383, 57108, 69197, 23026, 153817, 60073, 125421, 109299, 51762, 155798, 122947, 20346,
    30240, 115887, 51217, 24027, 55578, 79454, 158422, 8712, 77435, 15334, 98276, 26515, 115742,
    27597, 193067, 193078, 68200, 3412, 87998, 165487, 191110, 120208, 55125, 71170, 193093,
    128563, 99446, 181969, 176034, 169537, 132652, 167102, 117076, 83580, 31413, 165584, 193106,
    121674, 23853, 28866, 139659, 172843, 117250, 102986, 147155, 165778, 165610, 165046, 96515,
    123838, 113090, 100536, 138817, 168904, 89651, 166275, 164479, 193132, 108561, 193151]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [24144, 17080, 31277, 55711, 46268, 92132, 101201, 23956, 13829, 33392, 22109, 22568, 55833,
    168462, 98, 46137, 50899, 25505, 70733, 30886, 125746, 24236, 140063, 78460, 29868, 46490,
    130906, 149295, 76605, 68601, 17383, 55447, 6424, 95283, 31352, 26557, 57303, 53428, 54877,
    86215, 78442, 9135, 20744, 73758, 21675, 158223, 57374, 189730, 159619, 73438, 60767, 92980,
    4092, 132657, 12019, 191120, 156831, 139744, 157066, 79866, 193157]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [33664, 126834, 22568, 223, 19458, 25420, 92132, 130517, 46137, 55694, 168, 59672, 17361,
    130551, 125746, 77889, 168462, 17249, 98, 50903, 33891, 34747, 80650, 134241, 46490, 6416,
    14103, 149514, 105416, 9225, 57400, 101891, 122306, 22549, 55731, 101521, 22027, 59845, 17383,
    52894, 26074, 55979, 6502, 49494, 6996, 94743, 114022, 97903, 126931, 125827, 26557, 57303,
    53428, 26664, 23948, 115659, 112050, 99049, 35476, 36081, 140802, 63593, 19146, 57374, 60767,
    18285, 185053, 164937, 157791, 123539, 85608, 191122, 193181, 79866, 68422]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [24144, 17080, 92132, 22568, 23956, 19443, 19458, 121247, 17361, 13907, 22109, 130551, 98,
    50903, 33891, 125746, 24236, 55694, 76441, 130517, 25505, 70733, 14103, 22549, 72005, 134241,
    29868, 46490, 101521, 22027, 55447, 34747, 26074, 55979, 6996, 26557, 53428, 115296, 26664,
    68811, 193193, 78442, 20744, 41768, 9225, 57374, 60767, 92980, 50065, 75346, 133274, 191120,
    58892, 156831, 193205, 79866, 68422, 160944, 141468, 193157]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [33664, 23805, 13829, 22568, 19458, 92132, 50903, 223, 46137, 23956, 97321, 101201, 33392,
    25505, 168462, 125746, 62996, 19865, 46490, 62846, 6424, 14103, 30910, 149295, 76605, 145800,
    40174, 20744, 66367, 21675, 158223, 60767, 122306, 6816, 34747, 1052, 6996, 34823, 125827,
    7749, 41768, 112050, 82547, 57374, 149602, 137837, 110730, 61664, 130507, 123539, 12019,
    191120, 58892, 156831, 122533, 125256, 157066, 193157]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30, 22423, 19397, 60423, 52465, 5519, 33664, 49183, 13557, 161522, 126834, 55731, 29779, 19458,
    32518, 60435, 17269, 55694, 150012, 50340, 22570, 38857, 71979, 84967, 139284, 49465, 62852,
    17249, 17361, 13893, 223, 68658, 31508, 46245, 130517, 59551, 50903, 71954, 59672, 55843,
    19443, 101252, 148447, 25702, 39252, 90113, 38962, 105222, 101424, 150143, 131019, 101521,
    848, 76859, 79183, 25762, 6996, 164693, 46540, 77176, 34521, 5917, 95272, 166502, 6640,
    101315, 18951, 168462, 54091, 25901, 134288, 29933, 121726, 25943, 81779, 77889, 39959, 34747,
    46490, 55979, 46311, 60486, 81225, 6502, 39444, 81805, 105393, 62072, 49565, 52649, 63940,
    18285, 155836, 101891, 8183, 59845, 31335, 164687, 1210, 59643, 94743, 149514, 114022, 7545,
    82140, 102040, 164748, 26631, 23948, 153910, 127008, 36469, 90607, 35476, 9225, 21676, 24027,
    53561, 53408, 57400, 131462, 95568, 15334, 150842, 26868, 53593, 60767, 49896, 47108, 150640,
    173899, 122306, 153607, 183786, 187464, 73614, 87762, 86284, 98528, 169006, 168954, 55805,
    52894, 67676, 110342, 97903, 26265, 165676, 125948, 7330, 57303, 53428, 54862, 34868, 164719,
    161820, 105441, 72596, 30913, 34969, 56772, 124737, 139393, 82537, 47460, 140125, 2033,
    122165, 2053, 19124, 36141, 122947, 30254, 51231, 140802, 162143, 8019, 19146, 57370, 30340,
    98791, 134975, 164800, 22890, 155621, 141943, 42237, 155749, 61590, 153391, 27351, 27597,
    186564, 142164, 128516, 193099, 159906, 64831, 43064, 164937, 145532, 170626, 193225, 182189,
    117076, 114439, 83603, 151836, 74708, 21257, 109725, 135499, 11982, 148859, 165046, 117393,
    159331, 177883, 170152, 192277, 44892, 148282, 29081, 161666, 143163, 85448, 191636, 66860,
    84648, 78782, 103156, 175405]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [134827, 17170, 195, 121229, 134241, 25540, 134847, 113776, 13662, 84984, 80536, 121760, 140703,
    13777, 72005, 17534, 25619, 101455, 115659, 26515, 46387, 18892, 137047, 122778, 105416,
    126931, 105716, 73519, 62413, 56187, 70759, 61360, 61224, 63008, 63246, 15697, 90180, 51381,
    141884, 1943, 155798, 102270, 115887, 41886, 101609, 41396, 193067, 94910, 3412, 190952,
    191148, 61666, 166205, 193244, 179636, 158125, 28866, 190319, 166329]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [13525, 136481, 183770, 46045, 226, 25540, 13796, 118843, 103306, 134241, 25525, 31568, 141148,
    121229, 90888, 158179, 39815, 55514, 134178, 13838, 67597, 167825, 6785, 23791, 101455, 6044,
    1130, 34775, 22619, 63007, 70759, 115659, 92991, 134533, 150715, 54652, 62413, 39118, 150054,
    91320, 166352, 6161, 171668, 87182, 105416, 143635, 1419, 7776, 32067, 155798, 101609, 85172,
    64243, 91700, 146034, 153246, 77477, 174097, 184921, 190952, 99672, 191565, 165190]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [13525, 17170, 46045, 226, 121247, 59577, 118843, 31582, 134241, 25540, 49711, 34641, 140703,
    134847, 84986, 23791, 55514, 13838, 67916, 17534, 5924, 63007, 6785, 121229, 46387, 18892,
    166352, 193250, 15550, 97531, 101455, 60598, 73519, 92991, 134533, 54510, 1130, 108866,
    113756, 105416, 126931, 193267, 115659, 155798, 101609, 184921, 190952, 100045, 23850, 28866,
    165333, 165076, 25365, 165190, 166329]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [13521, 134827, 17170, 25540, 134847, 25525, 84984, 13838, 13777, 67597, 90888, 113756, 63007,
    101455, 54652, 6044, 17534, 150054, 91320, 80536, 49711, 70759, 158038, 158221, 105716,
    179536, 92991, 62413, 62986, 34775, 145768, 18892, 166352, 171668, 191307, 26469, 41941,
    146034, 190952, 185013, 71292, 191565, 190319, 171496]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 60423, 52465, 49183, 17170, 161522, 13557, 126834, 30778, 22549, 5659, 55731, 17269, 5691,
    98, 134847, 50340, 195, 32518, 84986, 55694, 168, 25420, 150012, 19443, 32493, 22568, 136423,
    121229, 333, 62852, 31508, 17249, 92132, 38859, 84967, 13907, 31320, 59577, 46245, 33891,
    17361, 50903, 134241, 148447, 121247, 130517, 72005, 71954, 80536, 79169, 120842, 39252,
    113776, 25762, 110171, 121760, 130551, 140703, 59672, 49422, 14103, 25619, 39161, 81779, 6502,
    23791, 951, 17393, 38883, 26074, 125746, 113756, 31813, 94718, 56153, 193250, 55514, 131019,
    101521, 34747, 5924, 95272, 131007, 46387, 135028, 22027, 34331, 17534, 77176, 5889, 115495,
    81225, 6996, 46550, 68570, 114249, 55805, 34521, 55979, 122778, 18951, 90113, 61360, 52649,
    9225, 53561, 73519, 47100, 101891, 33524, 46490, 134288, 33599, 137047, 54091, 94743, 114022,
    95669, 105393, 60598, 97903, 14589, 105416, 39959, 126931, 26265, 73108, 26146, 49565, 41641,
    105441, 72641, 66056, 15697, 82537, 35476, 2033, 36081, 125421, 51772, 8602, 19146, 15334,
    60765, 173899, 188934, 87766, 86284, 55102, 54510, 90048, 17383, 34529, 31047, 29933, 67676,
    14987, 51259, 40043, 63251, 82140, 165676, 102040, 32848, 26557, 7330, 53428, 190609, 56449,
    26201, 34868, 148377, 34903, 61441, 119179, 26664, 115659, 7853, 98207, 127008, 90180, 36469,
    27437, 57108, 141884, 119882, 23026, 109299, 159523, 155798, 122947, 102270, 51217, 24027,
    162129, 158422, 41886, 57374, 95568, 101609, 22890, 41396, 155621, 141943, 150640, 166700,
    155717, 137410, 35621, 187464, 73614, 155749, 61590, 98528, 153391, 8951, 168954, 27597,
    193067, 94910, 3412, 184921, 120208, 165324, 193093, 165494, 193293, 64831, 164937, 182028,
    175533, 193304, 145532, 83250, 170626, 166201, 179674, 117076, 158125, 179998, 179744, 100045,
    109725, 48609, 135499, 139659, 165030, 165610, 159331, 192277, 193205, 81410, 79866, 68422,
    160944, 100851, 184349, 141468, 166329, 13293]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [24144, 134827, 17080, 76474, 87273, 17341, 13662, 55860, 70733, 6566, 103309, 144840, 103710,
    24236, 80706, 97350, 29868, 34395, 40660, 55578, 50518, 13777, 62413, 55447, 18824, 38962,
    97678, 121726, 61224, 87230, 177281, 78331, 78442, 41768, 51381, 98408, 169537, 182153,
    125527, 75346, 193151]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [13521, 19397, 17080, 223, 22423, 60435, 46045, 49465, 49711, 25540, 31582, 17341, 71979, 55860,
    157465, 6785, 71887, 101339, 29779, 76859, 38962, 47174, 166352, 34251, 164748, 145020, 21676,
    122306, 134533, 13893, 59551, 52894, 59643, 150143, 77889, 101455, 7545, 62072, 153784, 54862,
    42103, 193267, 122902, 140802, 150842, 47108, 8183, 42237, 159906, 180437, 21257, 11982,
    190319, 165190, 44892, 123895, 140922]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [13521, 19397, 17080, 60435, 46045, 76474, 71887, 134145, 71979, 25540, 31582, 17341, 55860,
    101339, 157465, 13662, 29779, 144840, 34251, 29868, 62940, 47174, 177281, 145836, 145020,
    134533, 47141, 86263, 59551, 52894, 97678, 59643, 166354, 56540, 153784, 125827, 125842,
    122902, 79454, 82299, 98408, 193316, 159906, 146341, 116387, 180437, 99869, 193329, 75346,
    165190, 108533]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [134827, 19397, 223, 46045, 60435, 19458, 76474, 72364, 59551, 13662, 157465, 29779, 13893,
    80706, 77889, 179378, 50518, 5917, 38962, 6640, 61224, 145020, 51381, 55578, 122306, 13777,
    18824, 52894, 97678, 46311, 121726, 70759, 165356, 125827, 92393, 177281, 131159, 23948,
    69197, 112050, 115887, 140802, 79454, 53408, 150842, 159906, 166464, 99871, 193106, 11982,
    133274, 21454, 157098]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [134827, 60423, 17178, 33664, 30778, 21545, 55694, 31508, 84984, 17269, 19458, 195, 98, 25477,
    13865, 50888, 46137, 13777, 32493, 50903, 65899, 46279, 223, 153733, 46245, 13662, 21930,
    19565, 25715, 38859, 121760, 144188, 189681, 25702, 90113, 25170, 39779, 6674, 17710, 34747,
    46490, 62846, 78172, 110198, 14103, 39444, 80650, 121726, 17601, 17658, 80660, 6996, 168462,
    848, 62413, 17534, 25208, 5917, 18892, 55882, 188873, 130919, 70759, 39118, 60486, 136900,
    38962, 80536, 79183, 61224, 39959, 59845, 19646, 149514, 1670, 82140, 66167, 40174, 161729,
    18926, 14715, 150560, 115864, 105528, 1943, 66367, 115887, 53563, 60767, 114248, 50518, 52894,
    114022, 63246, 40043, 39974, 1701, 98550, 102040, 54733, 125827, 131230, 134428, 7039, 131380,
    124968, 153264, 40660, 77847, 66056, 153910, 76821, 68857, 15697, 90087, 94795, 176120, 56772,
    139393, 9578, 69197, 124256, 99049, 35476, 155798, 79402, 30240, 51217, 140802, 162129, 64129,
    126179, 41447, 64168, 155836, 73551, 97813, 91760, 51259, 96867, 26534, 97895, 1344, 22049,
    26173, 165163, 127823, 90139, 190609, 32865, 105441, 50568, 20578, 77020, 40245, 137107,
    178465, 26664, 178194, 47378, 23948, 49589, 82179, 127016, 69156, 2528, 114191, 153817,
    140125, 150755, 159531, 64023, 95564, 105716, 179536, 53593, 22890, 40804, 122306, 115742,
    155995, 193067, 120196, 42518, 93318, 177403, 106268, 3624, 165859, 132308, 99638, 165519,
    191809, 193356, 190791, 109594, 148123, 61666, 60961, 166205, 36992, 190577, 161326, 130507,
    114439, 172612, 83580, 123539, 44364, 184563, 190893, 156716, 94342, 174579, 190319, 178992,
    148623, 164167, 85608, 191122, 58892, 100536, 133793, 193367, 81410, 78713, 157126, 52392,
    164479, 38460, 162661, 29443, 143550, 108406, 193386, 103156, 108561]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [30, 52465, 49183, 50340, 97350, 32518, 13557, 97321, 31320, 5691, 335, 134847, 72268, 46220,
    84967, 103309, 135028, 120842, 76474, 46387, 25619, 87273, 54517, 55434, 33392, 349, 72180,
    968, 95272, 49422, 34240, 19865, 76605, 90048, 6816, 34393, 166491, 6566, 137049, 149295,
    80706, 157449, 46550, 145287, 31047, 60508, 63008, 145800, 34823, 26315, 193396, 20012, 51641,
    70879, 52649, 67047, 20744, 51762, 24027, 158221, 186720, 111596, 71955, 101521, 14123, 46720,
    34331, 34529, 56187, 94654, 61360, 54091, 71576, 101707, 40054, 129921, 32848, 26344, 72744,
    62438, 119179, 179372, 109063, 90180, 174853, 158383, 23026, 82547, 79454, 158422, 30258,
    41886, 110682, 95568, 155621, 71050, 155635, 9367, 26515, 105576, 69357, 57608, 137837,
    193093, 128563, 110730, 193293, 185013, 191148, 190055, 117076, 94024, 121674, 23853, 139659,
    117250, 12019, 165778, 156831, 122533, 157066, 193151]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [30, 153140, 19397, 5519, 52465, 55731, 17340, 60435, 49183, 17361, 13838, 17249, 118843, 13893,
    134174, 33891, 59551, 29830, 485, 139284, 54652, 105222, 68525, 101521, 158038, 19865, 97630,
    130517, 71954, 1210, 79127, 110342, 54091, 186720, 18285, 92991, 46728, 77176, 67597, 34393,
    150070, 81225, 60508, 137049, 101424, 145287, 61443, 67047, 63477, 158221, 148728, 71397,
    57370, 63679, 141266, 26868, 62986, 67676, 59643, 50930, 6502, 6640, 81805, 145858, 191307,
    54862, 51617, 77243, 52649, 26469, 124737, 36469, 165409, 31101, 9225, 2033, 122165, 36141,
    24027, 53539, 8019, 19146, 110674, 164890, 95568, 150842, 30340, 47962, 155621, 101891,
    111596, 69357, 146034, 128563, 190055, 191565, 10898, 178353, 157098, 84648, 38477, 165962,
    175405]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [30, 55731, 52465, 49183, 50340, 32518, 126834, 60435, 13557, 5691, 13893, 31320, 33891, 333,
    25420, 22568, 59551, 17249, 134847, 17361, 84967, 150012, 120842, 103309, 59672, 49422, 17418,
    25619, 105222, 130551, 349, 135028, 6566, 6640, 77889, 168, 130517, 46387, 6502, 46550,
    145287, 34331, 26074, 1210, 137049, 63008, 52649, 55578, 57400, 73519, 18285, 101891, 120140,
    173899, 90048, 71955, 101521, 951, 77176, 34521, 31047, 67676, 55979, 61360, 54091, 94743,
    95669, 26263, 145858, 32848, 125948, 53428, 20012, 26344, 77243, 119179, 90180, 36469, 27437,
    9225, 51772, 122947, 102270, 24027, 79454, 63593, 19146, 158422, 41886, 57374, 110682, 95568,
    15334, 150842, 155621, 26515, 146034, 27597, 193093, 128563, 193293, 185013, 64831, 191148,
    179636, 117076, 94024, 28866, 11982, 139659, 165778, 29081, 168904, 166067, 157098]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [5519, 13557, 13893, 17249, 60435, 17340, 17361, 78268, 136078, 46220, 17418, 154598, 349,
    134174, 118843, 13929, 29830, 54652, 103309, 59551, 968, 1210, 149295, 150012, 33392, 6816,
    67597, 105222, 19865, 68525, 34323, 62814, 166491, 6566, 60508, 39213, 158038, 137049, 150124,
    145287, 26344, 186720, 71397, 46728, 76859, 34393, 34240, 46550, 59710, 40054, 149860, 20012,
    46918, 61443, 26469, 67047, 90100, 63477, 174853, 158221, 53539, 148728, 131460, 141266,
    17393, 34493, 62986, 26263, 25290, 54862, 92820, 109002, 52651, 129598, 162068, 90180, 36469,
    9225, 51762, 164781, 3147, 36141, 110682, 82407, 77435, 80338, 150842, 47962, 71050, 26515,
    111596, 69357, 146034, 137624, 142164, 137837, 9980, 151113, 159903, 110730, 189934, 146535,
    190055, 160005, 43663, 11590, 160509, 190183, 58444, 190868, 190241, 190264, 178353, 139659,
    117250, 75546, 29081, 89701, 38473]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35, 17170, 136481, 158141, 126841, 17217, 110150, 49218, 80625, 13716, 55711, 19408, 25477,
    25170, 55636, 33392, 59595, 141529, 78268, 46139, 205, 17340, 134150, 135039, 29830, 68525,
    32493, 21930, 61003, 136078, 153713, 38857, 72180, 140038, 60486, 19632, 155381, 72063, 848,
    46720, 52894, 126858, 19970, 119496, 6816, 6008, 78168, 31822, 31938, 191062, 62814, 115478,
    140083, 22002, 110198, 55937, 91572, 19865, 150265, 39213, 23632, 6518, 78879, 23784, 97531,
    6528, 131025, 80660, 39104, 26089, 39036, 140718, 59629, 193409, 34331, 999, 76859, 1280,
    34286, 111540, 34637, 96851, 159363, 135076, 137049, 46620, 78080, 56123, 49501, 633, 76874,
    54652, 115539, 125917, 86054, 144375, 159395, 134374, 178523, 76999, 72827, 29941, 47756,
    67749, 101723, 78836, 149112, 97986, 131230, 161729, 76927, 137294, 105308, 40660, 72744,
    137105, 56684, 59755, 7834, 98147, 35880, 7494, 68857, 24479, 63081, 15171, 35246, 41702,
    82074, 174853, 115941, 35549, 159546, 109109, 41316, 2136, 153964, 92738, 47547, 154405,
    51490, 8183, 54442, 15977, 8197, 27522, 71576, 96787, 15028, 76784, 86183, 7655, 157491,
    155578, 122835, 96697, 56269, 159427, 72781, 77020, 35203, 90100, 20655, 159584, 61456,
    118235, 3085, 159504, 60073, 159531, 3147, 79394, 184891, 15834, 51217, 63586, 87582, 68981,
    63619, 150639, 161202, 2774, 120963, 54931, 22867, 102312, 86228, 47962, 98319, 71050, 153371,
    77975, 47658, 42025, 20045, 18341, 2958, 22069, 52579, 22199, 174920, 169094, 103815, 22396,
    87388, 165671, 154678, 46693, 131380, 91508, 35822, 111947, 102164, 34969, 159461, 77331,
    143790, 63505, 112050, 128470, 1988, 81334, 31101, 126053, 94866, 158202, 150787, 82407,
    53574, 126155, 87605, 121377, 166699, 193425, 69078, 134551, 30878, 67472, 144222, 27351,
    24393, 8476, 63485, 20746, 99051, 51434, 110674, 71034, 193451, 64338, 137624, 116011, 193464,
    181387, 159731, 191255, 153977, 48184, 137752, 157628, 57608, 91797, 159798, 159818, 137780,
    64552, 159836, 193482, 116188, 186427, 137837, 191787, 166781, 159868, 193499, 69811, 156058,
    193511, 159875, 159903, 172107, 159913, 191227, 53749, 142240, 190740, 193530, 193544, 178600,
    42748, 42767, 165501, 151215, 193565, 69954, 186468, 93360, 91853, 120285, 21881, 95584,
    123247, 3765, 193582, 106594, 193585, 157701, 193608, 57859, 99698, 115279, 193620, 57887,
    159980, 193632, 193657, 193667, 169496, 50018, 151475, 193694, 160005, 28129, 160031, 28173,
    169561, 190647, 160067, 154033, 193697, 130468, 60963, 191031, 165734, 90307, 167872, 142545,
    193726, 183595, 43663, 160134, 186276, 138407, 83438, 132747, 160191, 193741, 193757, 126603,
    156385, 160297, 127180, 160307, 193773, 176280, 116982, 104895, 146808, 11146, 77644, 11360,
    88957, 88978, 104261, 189170, 37167, 160457, 151920, 144286, 11590, 160501, 193787, 58450,
    75092, 160534, 155177, 152104, 153690, 160563, 11785, 160579, 107516, 161399, 44585, 160649,
    154099, 193806, 143019, 174038, 5003, 89186, 143042, 191194, 156716, 164048, 123730, 190915,
    58739, 96039, 80082, 95620, 37877, 117290, 193817, 134667, 160675, 154470, 160688, 136851,
    12067, 12081, 193832, 160745, 133454, 149501, 107918, 91302, 124394, 12320, 75797, 160773,
    94578, 144307, 45170, 193855, 114527, 193866, 144363, 193886, 156914, 123979, 65093, 160837,
    52733, 160851, 181176, 193890, 193909, 133793, 193367, 170684, 193921, 45263, 124008, 193942,
    122533, 143302, 124017, 160924, 193966]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [77729, 193972, 133911, 84636, 193986, 29291, 30622, 157114, 29311, 84688, 194011, 29451, 70509,
    29467, 161061, 71685, 127712, 134082, 157388, 25107, 120798, 45902, 101161, 23904, 103268]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 23499, 134827, 17163, 13557, 38721, 33664, 46118, 13777, 97321, 29751, 18693, 55434, 103369,
    153171, 25494, 71908, 70712, 153733, 154598, 23522, 219, 17236, 21581, 30908, 144175, 60866,
    72170, 158175, 149295, 65899, 50880, 25702, 51044, 129874, 55895, 349, 46110, 71566, 110188,
    150124, 13929, 14162, 67638, 526, 115504, 158144, 72300, 31076, 91320, 148463, 161824, 81633,
    72095, 5990, 19713, 134401, 968, 51259, 92601, 7195, 111680, 131368, 56278, 69167, 137490,
    2746, 30339, 39053, 33524, 47197, 39935, 115564, 90484, 141836, 109002, 171716, 161862,
    140398, 47039, 7938, 127016, 2528, 77371, 51753, 93064, 20332, 51400, 162614, 153833, 30215,
    2727, 115887, 140802, 54787, 30258, 163145, 128487, 71764, 67315, 92248, 92758, 26867, 42305,
    97102, 69661, 82824, 170744, 182999, 175804, 189863, 27768, 189934, 189936, 122477, 162030,
    157925, 167393, 190213, 184564, 149777, 84123, 190332, 117415]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [46010, 62542, 149, 72004, 94634, 13847, 136945, 297, 39578, 103309, 22309, 141670, 144840,
    34292, 21545, 77864, 31532, 30118, 56187, 121722, 27373, 47416, 69017, 266, 96841, 1575,
    22456, 33980, 190532, 36375, 164850, 64023, 189903, 37413, 161391, 156739, 191209]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [149, 72004, 94634, 21545, 110298, 22309, 31532, 380, 34538, 62846, 14014, 86592, 161129, 5894,
    71376, 161577, 121722, 47416, 154661, 39959, 47269, 14709, 14743, 194017, 35915, 109249,
    35967, 121337, 143714, 115802, 36545, 157484, 155921, 145090, 152037, 48690, 37533, 11942,
    31413, 75403, 100351, 162117]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [46010, 30778, 72004, 21545, 14062, 297, 86592, 103309, 34292, 30118, 27373, 40702, 96841,
    34493, 71376, 161577, 97418, 154661, 22688, 166378, 92820, 190532, 35915, 147852, 164850,
    115802, 56829, 175570, 124757, 41927, 189903, 88173, 161391, 37533, 156739, 191209]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [62542, 149, 72004, 94634, 13847, 297, 22309, 31532, 380, 25505, 14014, 86592, 30114, 56187,
    121722, 56576, 47416, 266, 25604, 34493, 1103, 119516, 14709, 166378, 92820, 194017, 35915,
    164850, 35967, 69171, 121337, 141893, 36545, 41927, 145090, 153991, 99279, 156739, 75403,
    191209, 100351, 162117]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [23499, 153140, 13577, 13591, 18813, 46245, 76477, 32594, 5634, 168, 134231, 94617, 60435,
    46118, 71935, 159356, 13895, 149, 103369, 13838, 19536, 153171, 21545, 130769, 219, 81177,
    68658, 139284, 71908, 141148, 154937, 46279, 61113, 110298, 194034, 155410, 50888, 153189,
    161579, 105186, 81805, 17434, 13929, 76644, 121722, 136445, 72170, 154620, 161553, 76676,
    33806, 376, 19757, 32625, 150143, 23522, 17952, 21571, 34538, 39066, 110188, 25867, 167900,
    19659, 81633, 38962, 35029, 25702, 51044, 6137, 87160, 31046, 72102, 1599, 150070, 62846, 547,
    52816, 131152, 1539, 47373, 64105, 64129, 6044, 19713, 71566, 5917, 970, 62986, 17995, 23567,
    50930, 87322, 39931, 190609, 94753, 147904, 78332, 98107, 20200, 153264, 105355, 20211,
    171692, 26664, 102206, 26469, 171971, 73280, 154965, 63520, 164781, 175570, 85783, 18231,
    67315, 162182, 30323, 150879, 69390, 184651, 150185, 34413, 25604, 34493, 153213, 150054,
    17462, 67597, 95472, 153260, 130818, 154661, 14574, 59692, 92601, 105417, 111680, 90484,
    150492, 1517, 119779, 19088, 18989, 115637, 70879, 52651, 98176, 73178, 137463, 35915, 92707,
    47039, 67973, 168389, 69167, 145031, 35967, 147972, 150748, 105692, 51753, 105528, 143714,
    69197, 153817, 85133, 150772, 98715, 153833, 68570, 135730, 136035, 8622, 35522, 71397,
    163145, 8631, 131460, 82317, 2152, 72953, 2193, 131479, 70996, 3179, 95350, 150851, 98791,
    41422, 158319, 20425, 154639, 124293, 73083, 61568, 73605, 137569, 47671, 98973, 191343,
    69419, 69490, 27817, 192466, 161957, 181025, 88388, 159956, 173640, 173921, 3886, 116600,
    86380, 48690, 37533, 11942, 194053, 172762, 37818, 175911, 165010, 124354, 84123, 133438,
    143163, 45241, 191853, 161456, 160906, 152566, 152601, 152614, 103128, 65434, 78713, 38473,
    191652, 89714, 194071, 70550, 84735, 194086, 168805]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [134827, 17163, 19565, 31532, 17236, 78097, 31553, 13777, 46110, 46225, 29751, 150210, 144175,
    250, 526, 149295, 153733, 46753, 6156, 6907, 165143, 32649, 66056, 70795, 76846, 6080, 71376,
    141836, 167995, 9088, 127008, 23047, 190594, 105918, 26867, 53593, 8744, 189863, 184564,
    194105, 194120, 194130]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [33654, 54004, 22423, 5519, 19397, 33664, 49632, 134748, 49465, 6582, 150210, 6156, 150012,
    13632, 130909, 20490, 52483, 46479, 34641, 46311, 67772, 19631, 6094, 62827, 15654, 15129,
    186691, 109276, 148728, 96296, 61566, 73094, 194146, 163229, 175714, 194160, 171855]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [33654, 5519, 33664, 111237, 13745, 17725, 49465, 13777, 134748, 6582, 150220, 150012, 155425,
    49258, 50903, 250, 46053, 46311, 6156, 46876, 153733, 19631, 6700, 66056, 52483, 34393, 67772,
    62827, 34022, 136971, 81779, 31843, 144988, 40535, 105441, 51617, 7822, 77847, 105657, 186691,
    36469, 115783, 23047, 148728, 105716, 73094, 163229, 130105, 80136, 164479]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [33652, 134827, 54004, 17163, 49632, 46225, 150210, 31553, 13745, 29751, 130909, 20490, 38721,
    66057, 150012, 52483, 134274, 46311, 98677, 15654, 70795, 186691, 109276, 148728, 190594,
    71414, 150957]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [23499, 144120, 13591, 33664, 18813, 46225, 13777, 60435, 25459, 21545, 223, 94617, 250, 130734,
    61113, 50888, 153733, 17236, 159356, 21581, 154947, 62846, 25715, 121726, 136971, 25702,
    94685, 150124, 141704, 50903, 34393, 86592, 131019, 39507, 13929, 526, 150229, 602, 6810,
    46279, 150070, 52830, 62413, 25867, 34022, 105190, 17658, 17393, 71376, 81779, 191271, 149295,
    67597, 968, 782, 161129, 26469, 46053, 17462, 67638, 1599, 67762, 26534, 96882, 150492, 51617,
    105353, 77061, 70795, 82547, 71397, 8712, 77435, 64129, 34493, 19713, 33524, 130818, 149514,
    67709, 154661, 51259, 94825, 1373, 7545, 39959, 141836, 94753, 7039, 167995, 145662, 154352,
    66056, 153910, 99005, 56772, 73280, 121337, 69197, 115802, 153817, 187426, 150755, 164781,
    115887, 175570, 140802, 173594, 72953, 85065, 92248, 87461, 41430, 20895, 124293, 73919,
    34413, 122811, 56353, 190609, 32865, 92820, 109002, 119779, 72879, 137463, 35915, 153804,
    150540, 53164, 161862, 150902, 7938, 8438, 90180, 2528, 150740, 105692, 143714, 93064, 9578,
    1943, 66367, 91375, 23047, 19124, 162614, 153833, 155798, 186720, 35522, 105716, 36545, 2193,
    105918, 157484, 53593, 8744, 154639, 57255, 189575, 180260, 62180, 86276, 47671, 56964, 55083,
    71069, 71428, 155921, 151010, 189812, 194176, 69661, 120196, 191422, 184920, 66688, 71144,
    88023, 27728, 71195, 184981, 110728, 106292, 189934, 30490, 21289, 171369, 58444, 86380,
    48690, 37533, 194207, 162041, 37644, 31413, 77692, 143075, 16508, 178990, 190332, 141561,
    140962, 152566, 152601, 152614, 194210, 174602, 12895, 78713, 157126, 59333, 117701, 157136,
    192938, 152716, 38473, 45566, 194229, 70539, 162681, 84735, 108472, 38545, 29632, 162716,
    171035, 68491]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 134827, 17163, 38721, 29751, 98, 55434, 13557, 70712, 153171, 25494, 144175, 18693, 154598,
    51044, 30778, 97321, 158144, 34292, 81824, 17304, 349, 65899, 46110, 14162, 110188, 115504,
    103309, 161577, 30908, 72170, 97205, 67570, 72300, 30114, 161824, 111680, 161855, 56829,
    137490, 5699, 39053, 71566, 105260, 22688, 92601, 90484, 131368, 40702, 147852, 140398,
    141234, 127016, 105673, 2746, 32154, 162129, 190594, 54787, 30258, 163145, 67315, 26867,
    189770, 42305, 97102, 82824, 175804, 189903, 194247, 135602, 88173, 189944, 190183, 167393]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [33654, 153140, 98, 103369, 139284, 13838, 49258, 134231, 134748, 71908, 32594, 17952, 150012,
    46245, 19659, 153229, 5634, 52483, 72102, 19757, 167900, 150220, 81824, 161579, 110298, 46118,
    17434, 141148, 17725, 130769, 81805, 76644, 59845, 62986, 35029, 150143, 168460, 85783, 49465,
    34353, 39066, 6700, 96709, 7691, 7484, 102206, 139330, 60004, 36469, 150778, 63520, 8622,
    73094, 6044, 81633, 150054, 71566, 34538, 5917, 38962, 14162, 23567, 50930, 110188, 59692,
    90484, 191876, 97720, 14715, 105441, 1517, 40268, 77847, 40675, 90087, 40702, 92707, 168389,
    115783, 148728, 136035, 163145, 8631, 98973, 191343, 69480, 69490, 163229, 9990, 142817,
    152037, 113049, 11942, 143163, 191853, 160906, 164479, 164495]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [153140, 13557, 18693, 98, 90, 70712, 19565, 13893, 29751, 154598, 17304, 134750, 349, 46245,
    72102, 1210, 17434, 161579, 81824, 15550, 61224, 65899, 141148, 17725, 130769, 39096, 96934,
    62986, 66025, 39444, 150143, 49258, 49465, 59845, 189681, 168462, 67570, 130745, 34353, 38962,
    150313, 110765, 96867, 14715, 105441, 61443, 7484, 73155, 127016, 56845, 136035, 5699, 150185,
    72300, 34538, 5917, 61200, 21618, 22688, 59692, 20500, 63251, 62074, 90484, 97720, 72415,
    153865, 1860, 40268, 77050, 77847, 52651, 98174, 23948, 90087, 40702, 130594, 140398, 141602,
    71610, 168389, 49608, 22345, 41861, 162129, 54787, 179536, 9397, 87041, 51978, 57427, 155737,
    20996, 54158, 42305, 9980, 158227, 88173, 189944, 190183, 92012, 154505, 11944, 94386, 117250,
    113553, 81410, 70358, 164479, 164495, 185948, 192087]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [134827, 17163, 153140, 38721, 13557, 18693, 19565, 29751, 103369, 153171, 25494, 71908, 5634,
    149, 32594, 144175, 154598, 23522, 46245, 6907, 349, 46110, 158144, 110298, 81805, 194034,
    46118, 71566, 72170, 34538, 51044, 161577, 115504, 150313, 76846, 39066, 62986, 110188,
    165143, 110765, 19088, 98176, 102206, 127008, 190594, 67315, 39053, 72300, 31076, 134401,
    22688, 92601, 62074, 111680, 90484, 97720, 14709, 47039, 168389, 69167, 35967, 2746, 54787,
    163145, 8631, 71764, 26867, 42305, 152037, 156609, 162030, 190213, 184564, 11942, 37818,
    84123, 191853, 190416, 161456, 194120, 194130]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [23499, 134827, 153140, 17163, 13593, 38721, 144175, 62542, 78097, 32594, 19567, 29751, 5634,
    153171, 31532, 25494, 46225, 219, 149, 94634, 17236, 103369, 46118, 46110, 71908, 23522,
    110298, 19532, 46279, 153733, 105190, 72170, 194034, 121722, 149943, 150124, 77889, 19757,
    86592, 380, 71566, 6907, 60866, 33234, 25702, 161577, 149295, 81633, 39066, 91320, 46401,
    110188, 51044, 526, 115504, 46757, 14014, 76846, 67638, 165143, 92401, 78159, 34493, 19713,
    1103, 134401, 5894, 153260, 17995, 1599, 6080, 547, 162249, 161129, 94753, 194017, 81942,
    98176, 66057, 70795, 47416, 20308, 69197, 66367, 150772, 188123, 2746, 190594, 36545, 67315,
    30339, 72095, 87160, 39053, 25604, 19951, 33524, 17462, 968, 95472, 47197, 87322, 92601,
    14581, 47269, 40074, 111680, 90484, 174415, 144101, 14709, 92820, 109002, 7749, 7822, 20211,
    73208, 137463, 137595, 35915, 131826, 47039, 9088, 127016, 109249, 69167, 35965, 2528, 9563,
    69171, 105692, 51753, 153817, 187427, 154965, 57328, 18198, 141893, 66463, 137515, 71399,
    57395, 125055, 2152, 18231, 105918, 71764, 87461, 54988, 92758, 41428, 152037, 156609, 48690,
    162030, 107558, 194105, 193106, 75403, 84123, 133438, 170920, 167584, 191853, 161456, 130414,
    175336, 21471, 152566, 45318, 194269, 114632, 194120, 174602, 78713, 59333, 38473, 194130,
    194229, 194283]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 13777, 13847, 55434, 50880, 76545, 33963, 154598, 297, 31076, 129874, 22309, 121744, 72004,
    119516, 266, 72217, 130818, 6776, 55895, 141836, 131368, 114826, 71613, 54787, 30258, 71414,
    95350, 26867, 190332, 100351]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [54004, 33652, 46245, 81805, 71935, 31553, 130909, 21545, 139284, 13745, 17952, 13838, 161553,
    150210, 5917, 1574, 62986, 62846, 154661, 15654, 40676, 136035, 71414, 150957, 66802]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [33652, 13777, 168, 46245, 21545, 139284, 50888, 17952, 81805, 130734, 31553, 110765, 76545,
    18693, 130818, 140802, 31076, 35029, 72217, 62846, 154661, 96900, 1539, 153264, 53164, 150902,
    168389, 143714, 115802, 91375, 20322, 23047, 175570, 136035, 54787, 155921, 171369, 44336,
    37533, 37818, 66802, 68356, 152614, 143409]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [54004, 33652, 46245, 33963, 144084, 110765, 31553, 297, 139284, 17952, 129874, 161553, 22309,
    72004, 930, 1574, 166573, 15654, 40676, 68544, 20322, 32154, 136035, 8047, 71414, 143868,
    66802]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (1,0,3) (2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,0,3) (2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (1,0,3) (2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (1,0,3) (8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (1,0,3) (4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (1,0,3) (2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo1.R02.PosX
