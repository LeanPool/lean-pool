/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R02Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R02.PosX
/-- Packed bitset 0 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask0 : Nat := sunMask% [
  "g13/4ff5ffcfffcf5ff55f4fff4f4ff44f7fff5f4ffeff4ff64ffff64fdfffcf5ff55f6ffe6fcff4ffffff",
  "ff4ffc4fdffccf08495fffffff0f0fff99999f4f00ff042f1f22a67f4f0f1ff0001f19131ff2081f988f9f",
  "19f15f00281g13/1f001f0c081g109/54ee4fffffff4025ff98a88fffffff0c6f2f84a04f4f2f9f0f200f4",
  "c666ff0240f9caf8fffffff14a80f4c6fffffffff8faf8f08200f40084fffffff8889ff88f88f0f160f440",
  "fffa2226f4f0f1fc0004f0802fff00f0ffaafaf33333f002c0f4464ffffffff1f111f0800ffd8a8cffffff",
  "ff8a9ffd8a8cfbfb9df9cafcfb8a8cfdfafff9ca8cf98aafff9a8cffabfeff9b9df98a8cfdceg11/a8cf98",
  "f8cg13/0fc1ff8a98ffafeaffffffffcfccffffffff46c4ff8afafff280ff9a8fff139fff06a9g14/4ff4f",
  "f0a80fff22b7ffffffff223fffaabbfff23fff62f3ff2237fffafbffffffffa33ffff6f3g14/62bfff767g",
  "10/233ffa2f3f4c5ccfffffff66e7ffccdccf4f444f644f4f4f464f5f5f5f45f4cf4c464ffccccfdecfefd",
  "ddddf456c4f4f64ffffffff4f464ffc464f0f9a4fffffff2fa3ff8fcbff0ff2ff0f8f2f0fa26f4f8f3f1f9",
  "f5fffffffff8a8f9fafff1ff35fffaa0fdff7ffffffff6fcf5f0fe24f54ff5fffffff0001ff88fa9fff23f",
  "ff50f5f04f0df6f2f3ff0015f08221ff0021f988f9f111fff006a1f4464ffffffff1f001ff8001f555d5ff",
  "fffff5557ffcccccf4f444ff64f4f44f44f4f4f5f44f64f4cf64ff4444fffffff555d5fccfccf6666g10/4",
  "44f6e666f0f98ffffffff0181ff8889ff4fa8ff048fffa8faffcf9fff0080ff999bffffa2g14/01bag14/4",
  "f80ff088fff08184fffffff9911ffccccef0f0f0ffc0f0f49006f4f0f1f0c200f2b222ffa0f0f988f9f1d1",
  "15fc8280f4cf5ffffffff4f040fffffff00b94fffffffafa3ffffffff0fa10ff4af0f00a14f6faf1f11b11",
  "f28e30ff0a50f98afff11bf1f00a90f45efffffffff9fb9ffffffff11595g13/88c8cf0f40ff264f4f1359",
  "5fcfcfdff2626f28434ff8c8cf9ccfcf1f515f08684g13/0f404fffffff11395fffffff0021ffcceccf0f2",
  "03f8cef8fffffff4f2f1f00204f08220ff0322f98af8ff1311f0ff80fe46fffffffff4f6f4f4c644f9119f",
  "fffffff3b33ffbf9fff3f33ff9f9fffd999ff5f1fff1111ff1d13fff51fff999g15/5575ffffffff3f11ff",
  "1f13fffaf8g16/dfcfff100ffffffff2304fff3f3ffb119ffb122ff2110ffa9f8ff3111ff3388ff775g10/",
  "540fff999f55dd5fffffff64c7ffffdddf4fc44f44cfcf4fc44f4fcf5fffffffeccecff4cf7g13/44ff4f4",
  "7e4ffffffff4fc44fcccecf01084fffffff0011ff8888af0f000f446f4f00004f4f0f3f00000f2a6a2g13/",
  "11911f88a8ff4474ffffffff4f040f88001f010c4fffffff1115ffcdfccf8f8c8f050f0f0104cf4f0f1f89",
  "fc8fa9060ff1840f9f8f8f11151f0f2c0f45f4ffffffff4f454f898dcf555d5ffffffffccdffdccccf4f44",
  "4fcccfcf55555fffcf5f55555f4c46fff4444fdccfcg13/4464ffffffff4f444ffc46g110/ad99ffffffff",
  "25f5ffafabbf6f81ffac0f1f34115fef8fbg14/40fffbcff9f353f1faeafff6465ffffffff6ff55f2e011f",
  "000bffffffff4201ff8889ffffffff040f1f00f94f4f0f1f00010f4cf75ff0090f98cf8fffffff002d0f66",
  "67g14/08010f24g10/a8fbffecffff6ff2ff24ffff21f2ff6fffff20f2fff8f2fff1f3ffb9ffffb9fbffa8",
  "faff64f6ffffffff2ff3ffa8ffff222a7fffffff222fffaffabf2ff23f262f3f2f2a7f6f2f7fffffff2a22",
  "3ff2223fffafbfbbbbbf223a3feeeeffffffff2f2fff2a2a7ff00a4g14/8989fff8f0ffc0f0ff480cfff0f",
  "1ff2f22ff80a0ffffffffabfaff9f99ff02f0ff464g10/888ff8000ff8084ffffffff0f9fff8888fff0f0f",
  "f60f0ff00f4fff1f1ff0000ffa822ff0040ffaafaff3373ff4380ff464g10/800ff8000"]

/-- Packed bitset 1 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask1 : Nat := sunMask% [
  "g13/4ff5ffcfffcf5ff55f4fff4f4ff44f5fff5f4ff4ff4ff64ffff44fdfffcf5ff55f6ffe6f4ff4ffffff",
  "ff4ff44fdffccf00095fffffff0f0fff99999f0f00ff040f1f22227f4f0f1ff0001f19131ff0001f988f9f",
  "11f11f00281g13/1f001f08001g109/446c4fffffff0021ff98a88fffffff042f0f00204f4f2f1f0f200f4",
  "c664ff0200f98af8fffffff10280f446fffffffff8faf8f08200f00084fffffff8889ff88f88f0f100f040",
  "fff22226f4f0f1f00000f0802fff00f0ffaafaf33333f00280f4464ffffffff1f111f0800ff98a8cffffff",
  "ff8a9ff98a8cf9fb9df9cafcf98a8cfdfafdf98a8cf98aafff9a8cfbabfeff9b9df98a8cfdceg11/a8cf98",
  "f8cg13/0f81ff8a98ff2fa2ffffffffcfccffffffff46c4ff8afafff280ff9a8fff139fff02a9g14/4ff4f",
  "f0a80fff22b7ffffffff223fffaabbfff23fff62f3ff2237fffafbffffffffa33ffff2f3g14/22bfff767g",
  "10/233ffa2f3f445c4fffffff6667ffccdccf4f444f444f4f4f444f5f5f5f45f44f4c464ffccccfdccfcfd",
  "ddddf456c4f4f64ffffffff4f444ffc444f0f9a4fffffff0f83ff8f8bff0ff2ff0f8f0f0f824f4f8f1f1f9",
  "f1fffffffff8a8f9f8fff1ff31fffaa0f5ff7ffffffff4fcf5f0f820f54ff5fffffff0001ff88f89fff23f",
  "ff50f1f00f05f6f2f3ff0011f08021ff0001f988f9f111fff00281f4464ffffffff1f001ff8001f555d5ff",
  "fffff5555ffcccccf4f444ff44f4f44f44f4f4f5f44f44f4cf64ff4444fffffff55555fccfccf6666g10/4",
  "44f6e666f0f98ffffffff0181ff8889ff0f80ff048fff88f8ff4f9fff0080ff999bffffa2g14/01b8g14/0",
  "f80ff088fff08184fffffff1911ffcccccf0f0f0ffc0f0f09004f4f0f1f08000f2b222ff80f0f988f9f191",
  "11f08280f4cf5ffffffff0f000fffffff00b94fffffff2fa3ffffffff0fa10ff4af0f00a14f4faf1f11b11",
  "f08a30ff0a10f98afff11bf1f00a90f45efffffffff9fb9ffffffff11595g13/88c8cf0f40ff044f4f1151",
  "5fcfcfdff2626f08434ff8c8cf98cfcf1f515f00684g13/0f404fffffff11395fffffff0021ffcceccf0f2",
  "01f8caf8fffffff4f2f1f00200f08220ff0300f98af8ff1311f0ff80f446fffffffff4f6f4f4c644f1119f",
  "fffffff3333ff9f9fff3f33ff9d9fff9999ff5f1fff1111ff1913fff11fff999g15/5575ffffffff1f11ff",
  "1f11fffaf8g16/dfcfff100ffffffff2104fff3f3ff3111ffb120ff2110ffa9f8ff3111ff3380ff775g10/",
  "100fff999f55dd5fffffff44c5ffdfdddf4fc44f44cf4f4fc44f4fcf5fffffffcccecff4cf5g13/44ff4f4",
  "5e4ffffffff4fc44fcccccf01084fffffff0011ff88888f0f000f444f4f00004f4f0f1f00000f2a222g13/",
  "11111f88a8ff4474ffffffff0f000f08001f010c4fffffff1115ffcdfccf8f8c8f050f0f01044f4f0f1f89",
  "fc8f09060ff1040f9f8f8f11151f0f2c0f45f4ffffffff4f454f898d8f555d5ffffffffccdffdccccf4f44",
  "4fcccfcf55555fff4f5f55555f4c46fff4444fdccfcg13/4464ffffffff4f444ffc44g110/ad99dfffffff",
  "25f1ffafabbf2f01ff240f1f34115fef8f9g14/40fffbcff9f351f1faeabff6465ffffffff6ff55f2c011f",
  "0009ffffffff0001ff8889ffffffff040f1f00f14f4f0f1f00010f4cf75ff0010f988f8fffffff00290f66",
  "67g14/08010f20g10/a8fbffecffff2ff2ff24ffff21f2ff6fffff20f2fff8f2fff1f3ffb9ffffb9fbffa8",
  "faff64f6ffffffff2ff3ffa8ffff222a7fffffff222fffaffabf2ff23f262f3f2f227f6f2f3fffffff2a22",
  "3ff2223fbfafbfbbbbbf223a3feeeeffffffff2f2fff2a223ff0084g14/8989fff0f0ff40f0ff0004fff0f",
  "1ff2f22ff8020ffffffffabfaff9f99ff02f0ff464g10/888ff8000ff0084ffffffff0f1fff8888fff0f0f",
  "f40f0ff00f4fff1f1ff0000ff8020ff0000ffaafaff3333ff0380ff464g10/000ff8000"]

/-- Packed bitset 2 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask2 : Nat := sunMask% [
  "g110/effdg14/bffffffecfffffffffeeg28/bcfdffffddfffecdg20/eg125/bbffffag17/ebfffffbg16/",
  "ebffffeg12/bffffeg17/effffffeceg16/effffbfbfffffffffbfffffbfbffffcg28/ac9ffffeg12/9fff",
  "fdfffeeg10/aaffffbbfffffbg17/bffffeefdffaaffffbbfeffaffeg14/eg12/effffaffcg16/dffffbef",
  "fffeeg10/edg11/cg10/bdffffeg12/dg17/cfffffdg16/afffffafbg11/bfffafffffbfbfffffffffbfff",
  "ffffbg15/efffffeg13/bfffffbg111/dfdg22/eg22/dfdfffffffffbebfffefffffffdffffeag23/eg15/",
  "dg17/dg17/dg11/dg35/dg13/dg14/eefffffefeffffffffeg11/eg26/dfffffdffeg12/dfcffeffeg20/a",
  "efffffacfffffffffeg12/ccg11/eg16/bg17/ccfffafffffeffeffffffffbbffffeefefffafafffffffff",
  "afffffbf9ffeef9ffbbfbffabf8ffeefbfffffffffaffffeg12/efag11/dfffffffffag12/defffffffffb",
  "ddfffbfdffffddffffffffbbdfffaefffffffdfffedcfffeg12/dg129/aag11/efffffffbg14/eeffffeaf",
  "bffabfeg20/eeg23/ddfffffffffbg24/ddg22/dffffbg30/ddg64/dfffffffdffedfcfffdddffffdg16/d",
  "ccfffffffffdfdfffffffffcg11/efffffdfdfffeg16/ecfdg23/cg15/cccffeffeg111/dddg10/dfffffe",
  "efffccffffdfdfffdddg10/cdfffffffffdecfffcfefffdddfffeccffffeg10/cdcffffdcg14/edffffeg1",
  "2/dfffffdfffffdfffffdffffedg10/ecg29/cg119/ddg16/afbfffffffffdfdffedfdfff9g22/eff9ffff",
  "f9fffffffffeg16/effffffcg10/baffffbag11/dfbfffffdfff9f9fffcf9g14/bg12/efcg23/8g28/eg53",
  "/eg27/eeeg24/bfffffbfffag37/bfffffffffeg11/effffeg23/efeffffffeg10/ddfffffdffefeg30/cf",
  "fefeg11/ccg114/"]

/-- Packed bitset 3 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask3 : Nat := sunMask% [
  "g136/dg47/dg178/bg23/bg17/bg30/dg76/bdg23/dg28/bg28/bbffffbfffffbg35/bg19/dffffbg18/dg",
  "22/bg18/dg23/dg268/dg11/bg95/dg155/dg35/bdg22/dg29/bg17/ddfffbg30/bg11/bg22/bbg17/bg88",
  "/bfffffbg204/bffffbbg47/ddg34/ddg27/bg30/dg77/dfffffddg22/ddg10/dg29/dg23/dg41/ddg118/",
  "ddg11/dg10/ddg10/ddg28/dfffffddfffffdg16/dg228/dg28/dg11/dg65/dg251/bg108/dg59/dg115/"]

/-- Packed bitset 4 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask4 : Nat := sunMask% [
  "g110/eg17/bfffffffdfffffffffeg29/bfffffffdg27/eg125/bbffffbg17/ebg22/ebg17/bg30/dg17/e",
  "ffffbg11/bfffffbg35/affffffeg17/dfffeeg11/eg34/eeffffeeg10/eg17/eg12/effffeg19/dfffffe",
  "ffffeg11/edg22/bfffffeg30/cg22/afffffeg17/eg17/bg23/efffffeg179/dg71/dg17/dg29/dg35/dg",
  "29/efffffeg71/dg28/aefffffeg10/eg12/cg12/eg16/bg17/eefffag18/bfffffefffffag11/afffffbf",
  "ffffeg11/bfffffeg11/ag17/eg23/ag12/dg10/bfffffbg17/bdfffeeg11/efffffeg12/dg129/aag11/e",
  "g22/eeffffeaffffabg22/eeg23/ddfffffffffbg24/ddg22/dffffbg30/ddg75/edfffffddg22/dcg10/d",
  "g11/dg17/dg22/eeg46/eg114/dg18/effffcfffffdfffffdg23/deffffefffffdg12/eg10/cg22/edffff",
  "eg12/dfffffdfffffdfffffdffffeg11/ecg29/cg120/dg16/eg11/dffffedfffffdg22/eg18/eg16/efff",
  "fffcg10/bbffffbeg11/dg11/9fffffcg16/bg12/eg173/ag47/eg11/effffeg25/eg17/dfffffffffeg35",
  "/efeg11/cg115/"]

/-- Packed bitset 5 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask5 : Nat := sunMask% [
  "g128/bfffffffdg39/bfffffffdg153/bbffffbg18/bg23/bg17/bg30/dg34/bfffffbg35/bg24/dg15/bb",
  "ffffbffffffbg17/bg10/bbg10/bg35/bg19/dg23/dg22/bdg41/dg16/bg23/bfffffbg11/bg209/dg263/",
  "dg35/bdg22/dg29/bg22/bg30/bg11/bfffffbg17/bg17/bg88/bfffffbg204/bffffbbg47/ddfffffffff",
  "bg24/ddg27/bg30/ddg106/ddg10/dg53/dg161/ddg22/ddg10/ddg34/ddg22/ddg226/dg29/dfffffdfff",
  "ffdg65/dg11/bg17/dg221/bg108/dg59/dg115/"]

/-- Packed bitset 6 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask6 : Nat := sunMask% [
  "g110/eg17/bg17/eg43/eg171/ebg22/efffffeg12/bffffeg43/effffbg11/bfffffffbg33/aebffffeg2",
  "1/eeg23/bg22/eeffffaag10/ag17/eg12/eg30/effffeg11/eg29/eg30/eg28/efbg11/bfffefffffffbg",
  "33/efffffeg192/eg17/ebg159/eg73/eg26/bffffffeg10/eg12/eg29/bg17/eeg28/efefffafafffffff",
  "ffafffffffbffeeg10/effeffeeg11/affffeg12/efag74/aeg11/efffffeg304/bg107/eg31/eeg398/ee",
  "g29/eg139/bg87/eg17/ag25/bfffeg166/efeg34/ag37/bfffffffffeg70/eg35/efeg11/eg115/"]

/-- Packed bitset 7 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask7 : Nat := sunMask% [
  "g13/dffdffffffffdffddfdfffdfdffcdfffffdfdffeg47/efffffdfffafdffffffffcfdffffbfbffdf9df",
  "fceffffeefeffffdffffabafffbbbfffa9fffda9ffffbfbffcfbg18/affeefbg110/deg10/cbfffffeg11/",
  "eg10/cfffffffbffffefffffbbg15/debfffdg18/affffdefecg10/9ffeefaafdfbg10/eeeefcfaf9fdeb8",
  "cffefafffebfcffeeffffffbbfceaf8fdefcg10/bbffeef9fffefccg10/dfffeeeeffffddfffffeg13/def",
  "ccffefefffffffffeg16/deg12/eeeffefdcg13/cfc9ffeafafffffbffffffffcfedffffffffdfdcfffafa",
  "fffa98ffda8ffffbffffcg17/effeffeafbfffbg11/bfffffffbbfffbbffffffbg20/bbbg40/bbfffbffbg",
  "109/cffecfffffffefebffffffffdffbffcfffafffffffcfffbfdf9fdg13/dfaffffffbffffef8fdg17/ef",
  "fbcg113/dfffffffdfdfffefefffffdfdfffefcfcfffefefefffdfffefffffeg19/dfffdg15/efefefffef",
  "cffcffffffffcfefffeafbffdfffffcebfffffffffcfbfffdab8fffbbbfffffag14/cbbg15/efeeffeafff",
  "fcffccg13/effeffdfdfdfffbfafcfdcefcf9fbfffffffffbaafffdg12/bffcfbf8g13/effeeffffffffef",
  "fdfffffffffebg16/afbfffffdfffaf9ffff9dffefbbffeff9ffeeg29/bbffffffffdg17/eeeaefdff9ffe",
  "effefdfdfffcfcg10/bfbfffef8efdecfefffffffdg17/efebeg19/eefbffeeeeeffffbffeeefag11/bffe",
  "bffffefaaffebaeffeffaffffbbfefffeffeg10/efefffeeffeffbg11/bg16/df9fffdfdfffdfbg12/bfff",
  "f9fffdb9g15/dg13/bbfffffbg24/efffdddg11/efffffffffdddffffeffffdfdffedfcg16/dg11/eeffff",
  "ddfdfffdfffffffeedfffffffffdfdfdffecfcfffffffdfdfdffffffffefeeg19/ceffcfdffeg14/eeffeg",
  "13/cadfffeafaafffffffeeffefffdcffcf9fbfda98affafaag14/bffffcabg15/efbeefeafbbfcffedfff",
  "ffffdfdffffffeffdfdfdfcfcfffcfcedfffdf9fdffe9ffffebfffdebfdfef9fffffffcfffdfdffeffffff",
  "ffefefffefffdfdffddffffffffeeffffefeefffffffcecfcfffffffffdfdfdfdddffefeffffdccfffefeg",
  "14/efcffffffffefefeg130/dffffefbfff9ffffe9fbffedddfffcg16/ebfffffffdffffffffeaffffefdg",
  "15/ef9ffdbg10/dbf9fffbfbffffffffdfbfbfdffdffffbfbfdbffbg13/dbffbfffffffdg24/bf9bg130/a",
  "bffffbffeeafbfffffffefeg10/ebabg16/bbfffbfbg13/efafffeefffffbfecg16/abfffffdffeffaffff",
  "fdfffff9ffafaaffafafffffffffaffaffffffffaff8ffffcg11/aeg114/"]

/-- Packed bitset 8 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask8 : Nat := sunMask% [
  "g128/bfffffffdfffffffffeg29/afffffbg155/bg36/bg11/bg17/bg46/efebfffbg10/effffffbf9ffeb",
  "cfffefefffeffcg15/afbffefcg39/eeg28/effcffeg11/eg17/eg12/efffffffcg16/dfffffeg17/dg11/",
  "cfffffeg41/eg30/bfffbfffffffbg21/bg49/bg155/bfff9fdg15/bg11/ef9g23/eg129/eg61/dg15/efe",
  "fffffeg20/ag31/cg28/bg17/eeg42/bfffffffffbfbfffffffffbfbg21/bf9g17/eg21/eg19/bg11/9fff",
  "fddffeffbfffff9fffeg160/eg20/bg14/ebffffefeaffebfeg11/bffffffffeg35/bg24/dg23/dffffbg9",
  "2/dffffeffffdfdffedfcg28/eeg20/edg11/dfffffdg22/efeeg23/eg23/eg45/dfffffddg77/effffdff",
  "fffdfffffdfffffffdffffedffffeffffdeffffeg13/dffffeg10/efffffffdg14/eeffffeg12/dfdfffff",
  "ffffdfdffffffffeffffffdfdfffeg29/eg137/efbfffffffffdfbffeddffffdg16/effffffffdg50/bfff",
  "ffbg14/bffffdffffbfbfffffbg14/bffbg34/dbg131/bg11/bg41/bfffbfbg46/ebg23/bffefebg17/bg1",
  "1/8ffffcg11/eeg114/"]

/-- Packed bitset 9 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask9 : Nat := sunMask% [
  "g13/dffdffffffffdffddfdfffffdffdffffffdfdg83/dffdffdg216/eg10/efffffffbg10/bbg17/bg53/",
  "bg21/dfbccffffeffffbfcg11/bfffafafdg17/eg33/dg23/eg14/eg16/deg12/eg21/dffdg20/dffdffff",
  "ffffdffcfffffefffafcfffefffffbg25/eg21/bg84/bfffffffbg123/eg27/dfffbfdfffdg15/ag11/efd",
  "fdg21/eg121/dg23/dfffffffefffdfffeg45/efffffffeg13/dfefffffffffdfffffceg10/cfbfffdffcg",
  "28/bg15/effeffeg29/dfdfdfffbfffffddffef9fbg10/effffdg17/bf9g13/effeg40/ag13/9g21/eg63/",
  "dffdfffeffffdfdfffffeg16/efffffecg160/bg16/df9fffdfdfffffbg17/dg21/dg13/bg35/dfdg23/df",
  "fffeffffdfdfffdg37/dg14/eg17/ecfffffffffdfdg12/eeg20/effeffffeg14/efffeg13/dffffffbg26",
  "/bffffdbg20/bfffffbg26/bg13/dfdfffffffffdfdfffffffffdfdfffffff9fdg13/dfbfffff9g11/dfdg",
  "21/dg31/cg15/dfdfffdffffefffffccfffffeg16/dffffffffeg134/dg10/dfffffdfffffddg30/dg34/d",
  "g21/bg12/bfffdfffffffbfbfdfffbg14/bffbg34/dbg141/bfffffffffefeg12/eg18/bg19/efafffeg36",
  "/eg14/bg20/affaffffffffaff8ffffdg127/"]

/-- Packed bitset 10 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask10 : Nat := sunMask% [
  "g110/efdg22/bdfffffffffeffffffdg11/bffffefffffe9g11/bg18/efffeg112/dg11/cg29/efffffffb",
  "g10/bg18/bg27/dffeg20/dfbg15/cfafffdfbffffffeg22/ag21/effffffefcg11/dg11/dg21/eg17/eg1",
  "7/eg12/eeg20/effdg20/effdffffffffdffffffffefffffcg32/effeffeg31/bg203/eg35/dg17/ag11/e",
  "g147/dfdg29/efffdg49/eg23/effffbffffdfffffdg11/dfffffdfffffffbffffffeg15/bbg18/efffaff",
  "ffeffcg20/dfffffffbfffffffffefbg11/beg22/bg18/eg22/eg17/bg35/eg39/dg37/dg22/efeg93/ebf",
  "fffffefffffeg21/eg17/efffffbg28/dfffffffdfffffbg120/efffffffffedg30/effffffffdg23/dfdf",
  "ffffdfffffffffdfdg34/eg22/eeg46/cfdfffdedffffffeg21/eg22/eeffffcg11/dg11/dfdfffdfdffff",
  "fcfffffdfffdffffffffefffffeg23/effffffffefefffeg62/eg38/eg134/dg10/9fffff9ffffedfffffc",
  "g58/efdffdbg10/dffdfffbg12/bffffffdffffbfffdbg17/bg35/bfdg152/efeg51/efefffeg54/ag17/a",
  "g11/bg135/"]

/-- Packed bitset 11 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask11 : Nat := sunMask% [
  "g100/eg29/bfffffffffefffffeg13/afffffbfffffffffefffffffbg171/eg18/bg29/bg42/bfffffbfff",
  "fbg23/bafffffaffffffeg15/afaffffeg11/bg60/effeg29/eg12/eg23/ebfffffbfffffbg10/eg12/eff",
  "fffag10/ag30/efffffbg15/bfffffffbg33/bbbg41/bffffffbg123/ebg11/bg18/bg21/ag11/efbg165/",
  "eg65/eg28/bg11/eg18/beg28/bg18/eg52/bfbfffffffffbfbg21/bfbg39/ebg16/eg11/bfbffffbfffff",
  "bbfffffffffeg30/bg39/eg31/efffeeg70/eeg17/bffffefebfffffefffffbfffffbfffffeg15/eg22/bg",
  "30/bg120/eg63/eg17/eeg24/eeg20/effeffffeg39/bfbg22/bfbfffbbbffbfbbg14/bfffffbg25/bbg12",
  "2/eeg16/eeg22/efefffffeefffefeg27/eg244/bfbg22/bfbfffffbg14/bffbg34/bbg130/bfffffbg27/",
  "efeg17/bbfffbfbg46/bfffffffffeg14/bffffffffefefffffffffaffaffffffffaffaffffeg11/ag115/"]

/-- Packed bitset 12 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask12 : Nat := sunMask% [
  "g110/bffdg14/bddffffbdg10/efffff8fdg14/bfcfffb8fdffffddfffafdg16/efffffeg110/dg11/cbbf",
  "ffdfffcfffffffdfffbfefffcfefffbfffff8fcfffffffbf8fffff9fffffff9fbf8feg15/affbff8fcbace",
  "g13/8bfc8fdf9fffffdfffffffefcf8f9fcfcg13/cg13/dfaf9g19/abfcffffecfffffffffbfdffdbecffb",
  "ffddfbg17/9fefcfdbeg10/bffeg11/cfffeg11/eefffffccg13/bffdff8ffcffbg11/efedffffffffcfff",
  "ffcfffffffbdffffafffbfffff9g17/effeffafffffffbg11/bfffffffbg11/bfffffffffbg11/bg23/bg1",
  "9/bg119/dg15/eg11/dfffffefefff8fbfffdg17/afffffffdfffefag15/effffffeeg13/bfafffbg25/eg",
  "11/ag21/bfefffffeg11/efffffffffdfffdfffffffdfdfffefefefffffdfffffffefffffcfcfdfcfffffc",
  "fffcg13/dfdfffdfffdg15/efefefffeg14/b8dffbbcdffdfbdff9fdfffffffffdfffffdfcffffb9ffffff",
  "eg14/dfbg17/eeffbbffffeffeg10/bdffcfeeffdfbfdfffffffefefffdfbfbfffefbfefafbfffbf9fffaf",
  "9fdffdffdfbfffeg13/eeffffffffbfbfffffffffafag19/bfefffdfefffdfbfffbfefefbfffbd9fffafff",
  "ffffdfffffffefefffffffffbg120/bbg21/bfffffbfffbg13/abeg10/bbfag11/bfffffffffeg15/effee",
  "f9bg10/bbffffffdfffbfffff9fffffffddffdg11/dg12/bg28/bg51/efffffffffdfdg10/dcfffdfcg28/",
  "eefffffffdffddfffffffefcfffffffffdfdfdfffdfdfefedcfdfdfffffffffefcfcg19/dfffcfeg17/eff",
  "eefcfeceg13/cffcffffffffdfffdfffedefcfcfffefefefefefeg19/dfeg21/efffffdg11/dfffffcffee",
  "fdfdfffdfdfffffcfefcfefffcfffefefcfeffffeffffcfefffdfffdfefeffffeffffffffefefffefffeff",
  "fffdfffffffffefffffeeg10/dfdfffdfffffdfdfffffdfefdfffffffdfffcg29/eeg118/bdg11/dffffef",
  "bfff9dffffdfbfffdfdfffcfbg23/9fffff9fffffffffeg21/cbg11/bbfffabeg11/dfbfefffefef8fbf8b",
  "ffaffffffffbffaffbdfbfffffffdfefeg19/afffafag11/afffffeg17/efffffeg35/bg17/ag11/bfbfff",
  "ffffffafbfffffffffbfffffbfffbfffffffffefffffffffefafbg13/bfffbfffbfbfefeeffffffffafeff",
  "fag24/bfcbg16/dffffffbffbffbffbg11/bffbffffdbfffffaffffeg11/eag114/"]

/-- Packed bitset 13 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask13 : Nat := sunMask% [
  "g110/bg17/bfffffffdg39/bfffffffdg250/bdg40/bg60/dg21/bg35/bg11/bg79/dg23/dg100/bg209/d",
  "g113/bg185/bdg75/bg19/dg10/bg17/bg11/bg18/dg249/bbg46/bg96/ddg27/bg174/dg215/dg11/dg35",
  "/dg65/dfffffdfffffdg173/bg29/dfffffdfffffdg95/dg11/9g318/dg35/dg139/"]

/-- Packed bitset 14 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask14 : Nat := sunMask% [
  "g135/bdg16/dg54/eg146/dg11/eg65/dffeg20/dfffffffdfffffffffcf8g35/eg21/effcfffffcg23/dg",
  "70/eefffffcg38/effdg23/dg32/efffffeg326/eg122/dfdg27/cfcg27/dg25/eg23/eg11/bg29/bfffff",
  "feg35/efffbfffffffeg34/efffffbg11/bg42/effffffffbg11/efeg27/eg53/bg120/bg28/bg18/bg55/",
  "eg40/ddg27/bg139/effffffffdg11/efefffffffffdfdfffffdfffffffffdfdg11/dg45/effeg32/dg11/",
  "cfcg35/eg21/eg29/dfdfffdfdfffffdfffffeg11/dffffffeg10/dg12/effffffffefefffeg104/eg119/",
  "dg11/dg10/9dffffdfffffdfffffcg171/bg11/eg23/efffffeg89/bg19/eg27/bg14/effffffffafefffa",
  "g54/bg37/eg11/eg115/"]

/-- Packed bitset 15 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask15 : Nat := sunMask% [
  "g135/bdg16/9g274/bffffffbdg20/dfffffffdfffffffffdf9fffdg54/bfdfffffdg20/bffdffbg17/bff",
  "fffdbg91/dffffffffdfffffdffffffffdg46/bg257/dg294/dg10/bg29/bg46/bg30/bg17/bg11/bg51/b",
  "g47/bg168/bbg27/bg17/bbg96/ddg131/dg44/dffdg20/dfdg12/dffdfdg63/dffdg26/dg11/dfdg87/df",
  "dfffdfffffffdg35/dg264/dg10/9dffffdfffffdfffffdg171/bg131/bg47/bg29/bg44/dg175/"]

/-- Packed bitset 16 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask16 : Nat := sunMask% [
  "g110/bg17/bfffffffdg35/cfffbdg160/bbg47/bg17/bg30/ceg16/eg22/bf9g17/cg15/af9g22/dg22/e",
  "g29/efdfffeg13/eg27/efffffffcg16/dfffffeg17/dg23/dg35/eg22/bfffffffbg11/bg21/bg163/dg4",
  "5/dg17/afffffffdfffffag23/eg15/ag41/ag29/eg11/eg13/dg15/eg61/dg17/efffffeg20/beg11/dg1",
  "7/cg12/eg16/bg17/eefffbfffffffeg16/eeffffbg11/efffffbfbfffefbfffbfbfffbf9fffeg11/bg17/",
  "eg23/ag19/bfffffdfffffdfffffffffefbfffbd9fffag17/eg130/bg32/bg15/eg10/bbfeg21/eg34/bg2",
  "4/ddg27/bg104/dfffdfcg28/eeg11/dfffffffffcg11/dfffffdfdg21/cg25/cg23/eg45/dg84/effffdg",
  "11/dg17/cffffffeffffcfffffdg12/eg10/eg29/eg11/dfffffdfffffdg11/dg11/cg29/eg120/dg16/ef",
  "bfffffffffdfbfffdfdfffdg25/9fffff9fffffffffeg22/bg11/bbffffbg14/bfffffffffbfbfffffbg14",
  "/bg38/bg123/bg19/bg41/bfffbfffffeg11/eg30/ebg23/bffffffffbg14/bg11/affffeg11/eeg114/"]

/-- Packed bitset 17 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask17 : Nat := sunMask% [
  "g23/eg16/eg11/eg11/eefffffeg28/eg27/bfbfffffbfffffffffefeg11/afffbfbfffffefffafffffbfb",
  "fffffag23/bg124/eg22/eaeg10/aafffffefffeeefffeag11/aag40/bbfffffabfffbg11/beffffffbfff",
  "bafffffaffffefeg15/aebfffeeg11/bbg20/aafffffafefffbg23/afeffaag10/abfeffbg11/eeg11/eg2",
  "3/ebfffabaffffebg10/eg12/efffafafffffffffaaffffbffffffabg17/efffffbg15/aabffffabbfffab",
  "ffffffbfffefffffffbffffffffbbbg22/efffffeg11/ebffffffbg124/bg11/bg18/bfffbg17/bffffffb",
  "ffffaabg22/beg135/efeg10/eg11/eg29/eeffffeg10/efefffffeg20/affffffeg10/efeg10/eeg10/eg",
  "17/bg17/eeg22/bffffeefefffafafffffbfffafffffffbfffefeffbbfbfffefeffeeg11/afbffeg12/efa",
  "g21/abg11/bafffffbfffbfffffffbffffbfffafbaffeeffffeeffffbffffffafffffeg12/bg237/bfbg11",
  "/bg10/bg28/bg37/bg30/eg28/eeffffffffeffeg28/eeg33/efeg27/eeeg23/efffeeg18/eg20/bbbbg15",
  "/bfffffffbfffbbbffbfbbg14/bfffffffbg18/bffffbbg122/eeffffeffffffeg28/eefffffefffffeg29",
  "/eg138/bg12/bg35/bg50/babfffbabg24/bfffebag14/befag15/eg18/bag136/bffffffbfffaeg28/bfb",
  "ffffbbfffbabfffeg41/bbbfffafafffffffffafffffffbffffaaffeeeg10/bfafffffffffaffffeeeg10/",
  "eaaffffbag108/"]

/-- Packed bitset 18 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask18 : Nat := sunMask% [
  "g128/bfbg15/eg13/bg11/efffffffffbfbfffffeg171/ebg12/bfffffffffefeg16/bag40/bbfffffabff",
  "fbg11/bfffffffbfffbbg28/aebffffeg11/bbg21/ag11/bg23/affffaag10/abffffbg11/eg12/eg24/bf",
  "ffffaffffebg10/eg29/ag30/efffffbg16/afffffafbfffafffffffbfffefffffffbffffffffbbg23/eff",
  "fffeg19/bg124/bg11/bg18/bfffbg17/bffffffbfffffabg22/bg136/eg73/efffffeg20/bffffffeg10/",
  "eg12/eg29/bg17/eeg22/bfffffefefffafafffffbfffafffffffbfffeg16/eeg11/affffeg12/efag21/b",
  "bg11/befffffffffbg12/bg15/eeffffbffffffafffffeg12/bg251/bg39/bg37/bg60/eg41/eg65/eg23/",
  "eg23/eg285/eg29/eg244/bg26/bg20/bg38/ag147/ag29/bfffffffbfffffffffeg59/eg16/eg29/eeeg1",
  "0/eeg115/"]

/-- Packed bitset 19 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask19 : Nat := sunMask% [
  "g23/eg40/eeg62/bfbfffffbfffffffffeg13/afffbfbg15/bfbg177/eg12/bag11/efffebg11/bg41/bbf",
  "ffffabfffbg11/bg11/bafffffaffffefeg15/afbffffeg11/bg58/efeffeeg28/eeg11/eg23/ebfffbfaf",
  "fffebg10/eg12/efffefafffffffffbaffffbg25/efffffbg15/bbfffffbfbg83/bg124/bg11/bg18/bfff",
  "bg17/bffffffbffffafbg159/eg55/eg15/efeg26/affffffeg10/eg12/eeg10/eg17/bg17/eeg22/bffff",
  "fffeg15/bfffffffbfffffffffbfbg21/bfbg17/eg21/abg22/bfffffffbffffbfffffbafffffffffeg17/",
  "eg12/bg237/bg24/bg28/bg37/bg59/eg106/eeeg23/efffeeg39/bfbbg23/bfffbbbffbfbbg14/bg155/e",
  "effffeg35/effffffeg35/eg138/bg99/bfbfffbfbg24/bffffbbg14/bg37/bbg136/bg58/eg42/bbg23/b",
  "ffffaaffeg29/efeg11/aeffffbg109/"]

/-- Packed bitset 20 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask20 : Nat := sunMask% [
  "g128/bfbg15/eg25/efffffffffbfbg29/bg147/eg12/bg10/eg18/bg48/effffbg11/bfffffffbfffbag2",
  "8/afbffffeg11/bg28/eg29/effffeeg10/effeg14/eeg11/eg24/bfffffaffffebg10/eg12/eg16/ag30/",
  "efffffbg16/bffffffbbfffbfffffffbg21/bg42/bffffffbg124/bg11/bg18/bfffbg17/bffffffbfffff",
  "fbg22/beg135/efeg69/efefffffeg20/affffffeg10/eg12/eeg28/bg17/eeg22/bfffffffefffbfaffff",
  "fbfffbfffffffbfffffffffbfbfffffeg15/bg19/eg21/abg18/bfffbg12/bfffeffbfffffffffeg17/eg1",
  "2/bg291/bg37/bg60/effffffffeffeg28/eeg63/efeg23/efffeeg18/eg231/effffeg35/eg12/eg29/eg",
  "187/bg51/bbfffbfbg24/bfffffbg14/bg37/bbg143/bfffag37/bfffbfbfffeg42/bbfffffag17/bffffa",
  "fffeg14/bg14/efeg11/aeg114/"]

/-- Packed bitset 21 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask21 : Nat := sunMask% [
  "g128/bfbfffffbfffffffffeg13/bg11/efffffffffbfbg154/eg22/eg13/bfffffefffefefffeag11/eg4",
  "1/bffffffabfffbg11/bg11/bbfffffbffffffeg15/afbfffeeg11/bbg21/ag11/bg23/affffeag11/bg16",
  "/eg41/bfaffffebg10/eg16/efafffffffffbaffffbg25/efffffbg16/afffffafbg15/efffffffbg33/ef",
  "ffffeg19/bg136/bg18/bfffbg17/bffffffbffffbfbg159/eg55/effffeg12/eg26/bffffffeg10/eg12/",
  "eg29/bg18/eg130/bg12/bafffffffffbg19/efffffffffeg17/eg12/bg251/bg39/bg37/bg59/eg108/eg",
  "23/eg478/bg105/bg26/bg20/bg38/bg136/bg40/bg17/eg59/ag12/bfffeg12/bg11/effffeeeg11/aeff",
  "ffbg109/"]

/-- Packed bitset 22 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask22 : Nat := sunMask% [
  "622f3ff222194fa6f960225f5fb31950221f447e7d402a1fffffff502239ffffff60223fe2237bfb223b40",
  "2f194f66fdfbfb9f402619g114/802f18ff28f8a22a3f9f3919ffffffc47e7fa02818fdff5d802ff8a2a89",
  "88028bab23a3af82a1f91b919cfecfc8af89f802f18622f3f4024194ffffc4020ff7f31f940a41fffffff4",
  "02018d9f9b95f205af3b3fbf8a9b862223afaf27a4028184f66fcffffff402a1a22effff46ffc4feff8016",
  "f1f1f7f1900ff1fcd7f7c88ef9819ff19006f1846ffdc006f3822ef3ef97f19006ff8ffffff9aff9f086f1",
  "8f6ef7ff4e45efffffff5f55ffff5fdf5f55ffcfdfcf4ef7efff55df6ee7ff6efdcf4e47cfffffffcef5cf",
  "4ec5cfff5fdfefcdffce65cffffff1120f84f20f92fff3fbfbbbb23201f45f47c0f3058ffffff4520b803a",
  "09f01303833333bffffff212c18fffffffffcdg13/006118cfabf800211f5f755f802f1fc4757c802918ff",
  "ffff10a118ffffff002fb8fffffff8631820291f4f6ffc9af99f153719333fff1139197f3ffb33333f1f31",
  "1911f11f7d757d113f1919f15911315913b19911393fbf33fff9b3191f39195f75ff9ff99f1f731b262f3f",
  "00241f6f26fa91351f9fbd990f241fffffff00241819ff1911351922afbf00243fa2263afcff5c0f2c1ccf",
  "ecfcfffc9f00661feaafffc9a89dffffffc8a99fdfb999ffffffdcfdfdc8b89bd9f99dffffffcaa89bffff",
  "ffeaaabffaafbbc8ac99cfecfdcaf89fc9abf9f32f3f2f22fcffffff0122bf1f333d01223f4df67e11223c",
  "19f3bd01223c03a2bc05223c2f227ff9aabc132e3f4ff6fc8ffabf01233c326f3f00703fcfecff00e13f1f",
  "7f3f806f3fffffff00603f99f1bf66667ff2e4bfffffff66667ffa623f80f83f4f64ffeafcbf88eaff2f2f",
  "3f012038ffffff01203f1f35f921603f4f7f7c8bacb85fff7d23223affffff0120382322faf92238012838",
  "4f64fccffcfffffffff32g11/b8fcf3383fff3919ff281ffd7cfef56f5cf9f919f93858fffffff56c7cf3a",
  "b3fff6e5ff12818ff7dfffbffbffffffff32f3ff12018ffa0f9ff201fff3119f1201ff5747cf3223af9f91",
  "9f3a218f3a498f9f438f3333bfb2238fffa3fffe4fffbff9g115/733f7f5331195f35fb513f1f7fb5595f7",
  "11f5fff7dffffff5df519ffbbbb53f1bd5131397f33fbf93f39ffffff5f7dfdfbf99f513319f62f3ff4647",
  "cffa0fff0203fff3139f0203ffdf47cf2223af9ff3df0f138f6ecfcf2223afffffff83f38f0b838ff64fcf",
  "af8bff1f339abafbf8faf98dfbff988aa9f9fff998fa89fccfffcf8a8989df9d988a8988aaa98ccecfcbaa",
  "abaf8aa9888a898cfecfccfffdf88aa98ffffff313fff6f2fff313f1f3fff1f646f5fffffff20af1fb9ff9",
  "f2f2f1f26afbf202f3f222f3ffc6f5fff3f3f6fffffaaffbf20ff1f33bf3fffffff5ffffd513f1f1f3f191",
  "fbf1f55ff7d193f1b19ff1f113f191bbf99313f39f3bf3bf9ff19f33f3b5ffffd9bff9f113f1d323f3f103",
  "21a5f32f810321fffffff10321fffffff10321a5ff7fd103f1812bf9c137a383a363afff65c103a587f7ef",
  "eg12/a26fbf0061984f65f800619f5f719f0061df6475fcff61985df5dd0071f942e19818f5b82f63baf86",
  "398207f984f65fc9bf99f006398333f3fffffff5f31f913f11f1fb1f9bbb99f57757g13/13b119ffffff93",
  "f13933333bfb333b133d195f7ffd9bf99fdfffdf632f3f63233a6f23fa23f33f3f3b3b2f237fe777fe6323",
  "3a3bf33babbbba23a3ba2b273a67e77eff3b7a233b3aefeffeg120/222f3f446c5c7f33g14/11311f44747",
  "c00201c5df55d00201c02a19e11313d2222beffffff8029fe4f64fc8af89f02221fafafbf002418dfacf8f",
  "8341f1f3dff04265fecfcfc31351919f5f900241802a598f0243c2a263ag12/4f64fc8bfc9f10261faf2f3",
  "f8ff018cf20f88f201f9f39f9afa15fdffcfc8f2418bff33b8f2858ffa8b8af223aff227aff22188f28f8c",
  "f64fcfff89fcfa218"]

/-- Packed bitset 23 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask23 : Nat := sunMask% [
  "622f3ff022194f22f940221f5f331940221f44767d40221fffffff402219ffffff40223f62233bfa223b40",
  "2f194f66fdfbfb9f402219g114/802f18ff28f8a22a3f9f3919ffffffc47c7f802818fdff5d802ff882a89",
  "8802838a22a3af82a1f913919cf6cfc8af89f802f18622f3f4020194ffffc4020ff5f31f940201fffffff4",
  "02018d9f9994f2018f3b3bbf8a9b862223afaf23a4028184f64fcffffff402218226ffff46ffc4f6ff8006",
  "f1f1f7f1900ff1f447f7c88ef9819ff19006f1846ffdc006f38226f3af97f19006ff8ffffff8aff9f006f1",
  "8f6ef7ff4e45cfffffff5f55ffff5fdf5f55ffcfdfcf4ef5cfff55df6e67ff6efdcf4e47cfffffffcef5cf",
  "4ec5cfff5fdfefcdff4e65cffffff0120f84f20f92fff3fbfbbbb01201f45f47c0f2018ffffff01201803a",
  "09f01203833333bffffff012818fffffffffcdg13/002118cfa9f800211f5f755f002f1f44757c002118ff",
  "ffff002118ffffff002f38fffffff8231800291f4f6ffc8af99f113319333fff1131197f3ffb33333f1f31",
  "1911f11f55757d113f1919f11911311913b19911313f3f33fff933191f39195f75ff9bf99f1f3319222f3f",
  "00241f6f26fa11351f9fbd990f241fffffff00241819ff1911351922afbf00243f22263afcff5c0f2c18cf",
  "ecfcfffc9f00261feaafffc8a899ffffffc8a89fdfb999ffffffccfdfdc8a899d9f999ffffffcaa899ffff",
  "ffeaaabffaafbbc8a899cfecfdcaf89fc8abf9f32f3f0f22fcffffff01223f1f333d01223f45f67c01223c",
  "19f33d01223c03a2bc01223c2f223ff9aabc012a3f4ff6fc8ffabf01233c226f3f00603fcfecff00603f1f",
  "7f3f006f3fffffff00603f19f13f66667ff2e0bfffffff66667ff8623f00f83f4f64ff8af8bf88eaff2f2f",
  "3f012038ffffff01203f1f31f901203f4f7f7c89a8b85fff7d23223affffff0120382322faf92238012838",
  "4f64fccffcfffffffff32g11/28f8f1281fff3919ff281ff57cfcf56f5cf9f919f12818fffffff56c7cf32",
  "b3fff6e5ff12818ff7dfffbff9ffffffff32f3ff12018ff20f9ff201fff3119f1201ff5747cf3223af9f11",
  "9f12018f3a098f1f038f3333bf92218fffa3fff64fffbff9g115/733f3f5131195f31f9513f1f5f31195f3",
  "11f5f7f7dffffff59f119ffbbbb53f1995131397f33fbf93f19ffffff5f75fdfbf99f513319f22f3ff4647",
  "cff20fff0203fff3139f0203ff4f47cf2223af9ff39f0f138f6e4fcf2223afffffff82f38f02838ff64fcf",
  "af8bff1f339aaafbf8faf98dfbff988a89f9fbf998fa89fccfffcf8a89899f99988a8988aa898ccecfcaaa",
  "abaf8aa9888a898cfecfccfffdf88aa98ffffff313fff6f2fff313f1f3fff1f646f5fffffff202f1fb9ff9",
  "f2f2f1f22afbf202f3f222f3ffc6f5fff2f3f6fffffaaff9f20ff1f333f3fffffff5ffffd113f1f1f3f191",
  "f3f1f55ff7d113f1919ff1f113f1913bf99113f39f33f3bf9ff19f33f3b5f7ffd9bff9f113f19323f3f103",
  "2185f32f810321fffffff10321fffffff1032185df7fd103f1812bf9810323832323afff65c103a187f76f",
  "eg12/226fbf0061984f61f800619f1f719f00619f4475fcff61985df5dd0061f902e19800f1b82f63baf86",
  "398006f984f65fc9bf99f006398333f3fffffff5f31f913f11f1f31f99bb99f57757dg12/133119ffffff1",
  "3f13933333bfb333b1339195f7ffd9bf99fdfffdf232f3f23233a6f23fa23f33f3f333b2f233f6777fe232",
  "33a3bf33bababba23a3ba23233a67677efb233a232b3aefeffeg120/222f3f44645c7f33g14/11311f4474",
  "7c00201c5df55d00201c02a19c11313d22223effffff0029fc4f64fc8af89f00221fafafbf002418cfacf8",
  "f0241f1f35ff00241fccfcfc11351919f5f900241802a598f0243822263ag12/4f64fc8afc9f00261faf2f",
  "3f8ff018cf20f88f201f9f31f98f201fcffcfc8f2018bff33b8f2018ffa098af223aff223aff22188f28f8",
  "cf64fcfff89f8f2218"]

/-- Packed bitset 24 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask24 : Nat := sunMask% [
  "g222/effffeff6ffeff7f7fdf7d5fffffffef7f7fef6cg17/ddcdf6cfeff7e7efffeffffff5dfffffffffd",
  "dfffef5eefafbf5fff9f4fffff5f75ffffb1ff5fa4ffffffff4f20fffffbbfffffffffb3ffffa9g11/2ff4",
  "f2f9g19/2g10/c5ffffa1fff3f3fff3fdfffffeffffcaffffb7ffffbffffffcfffdc0ffffbffff3effffff",
  "1ffff8ffffff9fff9f0ffffaffefffffff5efffffffff55ffff5fdfff7fffffdffffeffffff77g12/efffc",
  "g10/effeffef7efffffffffcg14/5fffff6f25ff3fff3fffbbbf3f63ffcff57f1f31g16/a1df4f7fffff37",
  "3fffffff2f2f1g10/ddg13/5fff1bfffffbdfff9f7f777fdfffffdf75ffdf7dg20/5f7ffbffffffff73fbg",
  "15/99f5f7f1b3f3g15/3f373f1f75191ff1ff7f757dffffff7ff37bffffff5fbfd91f39g10/b3fb1f3f19f",
  "fffff9ffd9f5f7f5fafffff0ffffffff6fabff7ffffffff1g11/1ffff97ffffbffffff6fffff0ffcfffff6",
  "fafffffefffffcg12/0g11/cfffddffffffdfbd9g13/dffdffefbafbffffbfffffffcfabdbffffffffaebf",
  "ffaffbffbfbbffffffcff8ffefafffff2fffeffffcffffffffbfff5f3bffdfaaff4ffefe5faafdfffbg16/",
  "2ffeff7fffffffff5f6fffffffffcffaff4f2ffebfffbfbfffffdffeff3ff73f1f7fff9f6g11/eafffffbg",
  "11/7g17/ag17/ebf9fefff6fffbf4fff7cffffffdff57f7ff5fdfffbff4fff7ecffdf9g18/cff9fafffffa",
  "fff3fag12/cffdg23/dfdfffd3g10/afffffcfefffffdfffb7bg15/cfeffff3g11/3ag10/bfffffffff2fb",
  "fffff9fffffffffbd9fff319fffa2ffff74ffffaag16/affffffcffff37bfff22ffffffbg11/9g117/3fff",
  "5ffffd5fbffb5f3fff7fbff95f71ffdffffdffffff7ff7g11/1fd5f7dffff77ffff3ffbg15/9ffdfbffbg1",
  "0/7fffffffff75fffff57dffe7fffff47fffe6ffffff7fffffffffedfdfffeg10/7fffffff7dg16/7fffff",
  "ffcffffcdffffddg10/ddfecg10/ecfdg12/cfeffedffdffffeffeffeffecfeffcg12/efeffeffffff7fff",
  "ff6f3fff3f3f9fffffffff7fffffffff2fbfffffffbfffffff6fbfffff7fffff3fbfff7g15/afffbf2fff9",
  "f3fbfbfffffff5ffffddf3f3f1f3f393fbfffdffffd1fbffb7fff3fffffff5fbffbff3ffbffff7ffffffff",
  "f3fbbffffffdfffff5f7f7fbfffbf3fff1afff6fabfffbfffffff3ff3ffffffffbff7fb7ff7ffffffff7ff",
  "fde3ffafaffff3afffffebfffdag18/af6fbf8fffffcf65fcbf759fdf739f9f6g12/1fdfff7ffffffffdff",
  "3dddffdffffe7beff63ffaf7ffeffffffbffbdf8fefbebg11/5ffffb1fff1f5ffdf9fffdffff757g25/9ff",
  "fffff777bfff7fb1f7f3g13/dfffdfff3fbf7g11/bff7ff3f3bff3f33ffff77ffff33fbg17/b3f3ffbfff7",
  "ffff3bfbbfbfbbg128/6fff4fff5cg18/7f77g26/6fe3feffffffffeebeffffff8ffffeffffff8ff8bf2f6",
  "fbfffafffffff5fffaff8ff3f5fff7fffff6ffffffffcffbffbfffffbffffffffafd8ff2ffeff6f7eg26/2",
  "f5fffffffcfffddcfecfddffddfdffdfdffefffdffcfcdffffdg14/edfcefeefeffeefeffffffcfeffcfff",
  "ffffffeffffffff"]

/-- Packed bitset 25 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask25 : Nat := sunMask% [
  "g334/bfeg17/5feg18/bbfffffffffbbffffbg12/3ffcf3f9g43/3fffbg19/7ffffbffffffcfffdcafffff",
  "ffff3effffff9g11/bfffbf5g32/dfdfffffffffdg29/eg16/eg12/eg14/dfffffffedg10/bbbfbfebffff",
  "fdff1ff1g16/a9dfefffffff377fffffffafff9g29/bbg12/7f7g11/7g27/7ffffbfffffffffbfbg15/bbf",
  "7ffffbg114/dffffffffeg14/1g16/9fffffbg12/effefffffefefffffeg18/5g119/effffcg14/7g18/eg",
  "22/7ffeff7g11/7fffffffffeffeffdg20/eg10/7fffff6g12/ag54/bg13/cffffcg12/7ff5fdfffbfffff",
  "f7fcffdf9g18/effbfafffffbfff3fag12/eg44/ag13/dfffbg17/effffffbg11/bg11/bg17/bg15/bf9ff",
  "fe7ffff77fffffeg16/affffffeg10/26g18/bg121/dffffdg12/7fbffd5f79g29/dfdg14/3g18/bffdg32",
  "/5fdfffffffff7fffff7ffffff7fffffffffedfdg14/7fffffff7g25/cffffcdg16/ddfecg11/cfdg12/dg",
  "13/efffffeffeg76/bfffffffefbg11/bfbg19/afffffffffbg139/bg33/de3ffffeffffbeffffffbfffdg",
  "25/cfffffcg13/7fffffeg27/dg13/effeff6fffff7g15/dg17/dg11/7ffdfffffdffff75g26/bfffffff7",
  "7fbfff7ffdf7g15/dfffdg31/7f77ffff7ffffff3fbg18/3f3ffbfff7ffffffffbfbfbg133/eg53/effbg1",
  "1/effffffffag11/affabg21/eg11/7fffffeg14/bg16/ddff3fffff7f7g139/"]

/-- Packed bitset 26 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask26 : Nat := sunMask% [
  "g222/eg17/dfffdg11/7feffeg18/dffffffefffffeg28/dg11/9g10/7fffff3fffff6g11/2fffffbg17/b",
  "g18/dg31/dfffff5g23/eg17/cfffdg11/7g19/bfffff9g16/efffffffff55ffff5fdfff7g54/7efffffff",
  "ffeg23/dg11/bfffffbffffffff9ffbg17/ddg23/dg25/5fff9bffffffdfffdf7g17/dffdg25/bg27/bbff",
  "fff1bg24/5ff5ddfffffffff7g11/3g50/5fffdfffffff9ffffffffefefff7g20/1g17/6ffffffffefffff",
  "ffeg11/eg12/1g11/cfffddg30/effbg17/bdg11/bg37/eg32/efffffeg38/dg11/effeffdg11/bfffffdf",
  "feffffffff3g20/ag17/7g36/bf9g15/7g10/57f7ff5fffffbg11/dg23/bfbfffffbg45/dfdfffdg11/ag1",
  "7/bfbg22/bg23/bg17/9g10/ddffff1dffff7fffff7g29/eg30/bg121/5ffffdffffff5fffff7ffff9fff3",
  "g29/7g35/bfffffffbg114/dffffcffffffdg14/cg11/cg14/cg16/eg36/7g11/7g41/6g35/afffbf3fffb",
  "g115/3fff9g60/bffffbag10/dg25/9g10/dffffdfdfffdg31/dg35/bfffff9fffbg13/dfffff5fff5f5ff",
  "dfffffdfffff77g36/bffffffdfff7g17/dfffffff7g17/3ffffffff7fffff7fffff7g25/bg207/bg13/eg",
  "11/efffffffffbbfffffbg18/effff7g41/dg11/7eg36/cfffddcffcfddffddfdffdg11/eg29/efffffffe",
  "ffffffeg14/effffffff"]

/-- Packed bitset 27 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask27 : Nat := sunMask% [
  "g240/dfffdg11/7feffcg29/e7eg10/5dg16/dg52/bg11/bg24/dg19/2g40/eeg10/bffffffcffffdg10/7",
  "g12/8ffffffbfffff0ffffbg27/5fdfff7fffffdg48/7g10/eg14/dg23/bg11/9g21/dg54/bg12/7ff7ffd",
  "ffffffff5ffdffdg53/bff5fff5b7g23/5fffdd5ff3fffffffdfffffffff3g32/5ffff9g12/5fffdfaffff",
  "f8ffffffffeg14/1g16/9g27/efeg24/0g119/eg32/efffffeg38/7g11/effeffeg17/dffeffffffff7fff",
  "ffdg14/ag56/dfffff6fffffeffffeg12/7ff5fdfffbffffff7ecffdf9g29/ag45/dg17/ag13/dfffbg37/",
  "bg46/dffff7fffff5fffffeg176/dffffdg17/9dffbg31/dg33/bffdffffbg114/cffffcg18/dffcg11/cf",
  "dg54/eg65/eg41/afffff3g11/dg29/1ffffbg17/bg10/7g12/bg12/5g35/bg11/bg21/dg12/effffffbff",
  "fdg25/cfffffcg11/dfffdg18/dg12/dg16/effffffeffffeg12/dg143/7ff7g11/7fbg17/bfffffffff7f",
  "fffffffbffffbg156/7g29/effbg11/efeffffff8ffffeffffffbffaff2g52/bfffffbg10/d9g10/7eg138",
  "/"]

/-- Packed bitset 28 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask28 : Nat := sunMask% [
  "g375/bg17/bg18/bg31/5fffff1fff7f3fff7fffffffeg23/cfffdg11/7g19/9fffdg28/ddffffdfdg69/c",
  "g14/5fffff7ff5g11/bff3ff3ffeff7fffff1g17/ddg11/7fffffffafff1g11/dg17/3bfffffbg53/bg27/",
  "bbf7ffffbg114/1ffffffff6ffbff7ffffffff1g11/1fffff7ffffbg15/efffffffeg11/eg12/5g11/cfff",
  "fdg30/effbg18/dg11/bg11/bbg24/effffdg12/7ffffffffeffeffeff7ffeg25/eg24/cffeff5g17/dffe",
  "ffffffff5fffffdg14/afffffbg47/effdg26/57f7ff5fdfffbg11/dg23/9fbfffffbg47/dffff3g10/ag1",
  "7/b7g16/efeffffbg12/ag10/bg17/bg10/d9ffff1dffff6fffff6g29/cg30/9g121/5ffffd7fffff5ffff",
  "f7ffffd5ff1g14/7ff7g11/5g35/9g122/dffffcdffffddg10/ddffcg11/cg14/dffffffffdg19/eg24/7f",
  "ffff7fffff7fffbg19/2g17/6g35/ag134/7ffbfffbfffffff3ff3g35/bffffff3fffffffbfffdg25/8fff",
  "ffdfffffbff59ffff3df9g14/1fffff7ffffffffdff7fffffdffffffbfffffffag11/bffbdfdfffbg13/5f",
  "ffff1fff1f5ffdfffffdfffff77g35/7bffffffdfff7g13/dfffdfffffff7g11/bff7ff7fffff7ff7fffff",
  "7fffff3g25/bg12/bfffbbg186/eg23/8g11/9ff8g25/8ffff7g41/dffffffeffff7eg28/dg109/"]

/-- Packed bitset 29 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask29 : Nat := sunMask% [
  "fffffffffb7bg10/7ffffbfbf6f2fff6fe7g26/3f3fffefffbfffffff7ff7g16/63bg114/e7ffbbg15/b5b",
  "g34/dff7f9fbffffbafffffff7ff7fffffffdffcffffff3bfffffff7ff1g16/3fffff69ffffffffaf2fffb",
  "g11/3fffffbfbg45/6fffcfffffc5fff5fffff7bf3ffdffffffecefffffffffbffffffceffdffbfffbe6ff",
  "7g12/effffffdg10/bfffffff6fc5eg10/5ffff5fdf7f7fffffffefeg17/6fffffff5g15/7ff7efffffffe",
  "fcfffff6fffffffffbffffdg18/bffbfffffff9g17/efffdg11/bg11/dg25/53f919fffffe5ffd5ffff7df",
  "fffffff7f7ffcffdg21/3fffbg24/dbf9fff7f73bffffff5ff9bbg15/5fff3f39ffff7fffffffffbg17/bg",
  "28/dff9fffff7bbfffffffafc1ffffefeffff7ffffffbfff79g26/efffffbfffffefffeg11/efffffffffe",
  "g35/9d9fffffffeffffeafcg14/eafag12/bg37/eg21/7ff7fefffffeg20/e7fefff7ffffffff7ffffffff",
  "7ff7fffffffeffeffffff7fffffffeffeffeffeg12/7ffbffbfffffff2ff2g15/af7ffffffffefff7g22/e",
  "fffefaffffffffb3fb3fffffff7fff7ffff7fff3f3bfffffffbbfdg21/bf9fbfffffbffffff77ff7g34/df",
  "dfffdfffffffbfffbbg18/bg13/7fdfff7ffbffffffff7g11/bg19/89g10/ddffff1fff7ffdg34/dffffff",
  "bg146/7ff7g11/7ffffff9fff3g27/7f3fff7f7fffffffbg19/bfbfff3ff3bg222/3bffffefffff7g12/6g",
  "10/2eg17/6g10/e6g23/afffffaffbg13/dffffddfffdfffffdfffff9fffffff9g18/bg14/bbg18/dfffff",
  "fbffbfffffff5bffbg22/7ffffffffdff7g21/bfbfbffffbbg36/9bfbffffffffdfffdffff1fff3f3dg10/",
  "1g14/dffdfffbf5fbg13/7ffdfffffff9ff9fff3f3bbg12/dffffd5fff7ffffff9g41/bffffbbffffff5ff",
  "f7fffffffdg38/bfffff7fffffffefbg25/7fbeffffeffffffeffffeg157/bf3g27/af9fffbf1fffefffeg",
  "11/efffffffbf9fffaff3fffffffaag14/7ffffffff7ffdffeffff3bg17/2fffff7ffffefff7g19/ebffff",
  "f3g10/cffcdffffcffdffddffffdfffff7dffffeg23/efffff7g14/eg14/cfffff7bf"]

/-- Packed bitset 30 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask30 : Nat := sunMask% [
  "g222/eg21/5g35/dg12/eg28/7g11/9g23/9g91/5fffffffff7g13/cg17/cg15/7g42/eg10/5ffff5fdfff",
  "7g54/7efffffffffeg42/bfffffff9g17/efffdg11/bg11/dg25/5fff9fffffff5fff5fffffdg13/cffdg5",
  "3/bffffff3g28/5fffff39ffff7g66/bg16/efeg15/7g43/eg11/efffffffffeg50/eg20/bg12/bg37/eg2",
  "1/7ffffefffffeg20/eg15/7g11/7fffffffeffeffffff7fffffffefffffeg29/ag92/7fffffbbfffffffb",
  "ffdg77/dfdg15/bbg41/bg41/9g11/dffff1ffffffdg41/bg168/dfff3g29/7g35/bg230/7g11/7g87/bg1",
  "3/dfffffdg15/bfffffffdg33/bg37/5fffbg31/dg33/bg53/dg11/dg25/dg188/7g43/effffffeffffeg1",
  "89/9g13/eg11/efffffffffbffffffbfffffffeg15/7g11/dfffffff7g33/7g19/eg17/cfffdfffffffdff",
  "fdffffdffffffdg49/eg23/"]

/-- Packed bitset 31 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask31 : Nat := sunMask% [
  "g31/6f6fff6feg33/eg11/7g245/7g35/bg71/6fffeffffff7g12/7g10/ceg29/6g41/efeg21/7f7ffffff",
  "fffeg41/7g19/eg14/dg29/9g83/5g80/bg14/7ffbg21/3f3g15/bg49/bfffff7fffffffffeg69/eg11/eg",
  "61/ag19/ag77/efffffeg183/7fbffffffff7g12/bfbffffffffbbg40/77g37/dg17/bg83/ag239/3g29/7",
  "g35/bfff3g251/6g41/6g23/afffffag16/dfffffdg23/dg107/dg83/dg12/7g28/dg24/7g34/dfffffdg1",
  "22/7fffffffffbg33/effffffeffffeg157/bg31/9g13/eg36/eg35/3bg52/ebfffffbg10/eg11/dg65/eg",
  "23/"]

/-- Packed bitset 32 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask32 : Nat := sunMask% [
  "g315/eg15/7g35/bfffffbg11/bg53/6fffeffffff5g12/7fffffffffeceg16/deg10/e6g41/efefeg19/7",
  "f7fffffffffeg17/6g23/7fffeg30/dg18/bg10/9g71/7ffbffffffff7g20/7g59/bg39/3f3g65/bg15/eg",
  "53/eg15/eg67/effffeafeg15/afag50/eg26/efffffeg23/eg32/effeg123/7fbffffffff7g14/bg50/77",
  "g37/dg17/bg51/7g11/bg19/ag213/7g25/3g27/7f7g33/bfbfffbg251/7g29/7g10/e7g46/dfffffdg23/",
  "dg60/bg10/7g35/dg83/dg12/7g28/dg24/7g163/7fffffffefbg28/effffeffffffeffffeg157/bg29/bf",
  "9g13/eg11/efffffffffbg14/eeg34/3bg17/bg10/eg23/ebfffffbg10/effefffffeffdg20/eg23/eg20/",
  "eg14/effffffff"]

/-- Packed bitset 33 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask33 : Nat := sunMask% [
  "g10/7g11/7g10/6fffffe7g47/7g226/dg42/dg91/7fff5g11/dfffffffcg17/efffdg11/7g19/dg21/7g1",
  "1/5g10/7g35/5g18/7g61/dg17/efffdg23/dg25/5fff5fffffff5ffd5g73/dffdg14/7g26/7dffff7g56/",
  "dffffffff7g17/eg17/7g43/eg11/eg159/efffffeg74/efffffeg29/6g83/7g14/7g35/dg155/edg10/dd",
  "g11/dg34/dg179/7g29/7fffff7g266/efffff7g23/6g179/5g26/7ffffffffdff7g84/dg10/7g11/7g14/",
  "dffffffff5g29/dg20/dfffff5fff7g65/7fffffffdg44/7g35/7fffffffeffffffeffffeg195/dfffffff",
  "eg36/eg15/7g11/dfffffff7g33/7g19/eg17/cfffdfffffffdffddg11/dg49/eg23/"]

/-- Packed bitset 34 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask34 : Nat := sunMask% [
  "g222/d7ff5dg12/dfffddfffffff7ff7feffe7g14/7fddffffffff7ff7efffffff7ff5dfffffffffefff7f",
  "fddfffffff7ff1dg15/3fdfff61ffffffffaf21efbfbfffffffffbg11/6ff3eg15/7fcg41/9f7ff7ffffff",
  "ecefffcfbfffbffffff46g10/2fff7g12/dg12/0fff79fffffffeg19/5fdf7f55ffffffffeg17/6ffdg20/",
  "7ff7ffffffffefeg15/bffffcg11/bfffbffbffbfffffff9fffdg13/efffdfffffffbfffbg11/dg25/5fff",
  "99fffffeffffff5ff5dg10/7fecffd5eg42/7ffffcfffbff5fff19g24/5ff5fdf3f19g16/3ffffffff5ff5",
  "dg10/7ffffffff5ffffddffdfffffbff5fffdfffffff0bff1feffefeg15/45fffffff2ff518g12/2bg10/e",
  "ffffeg15/dfcffffff6fff5fffffffcbffddg25/effffcafcfffbg10/cafb9fffffffeeffbfffffffdfffd",
  "g13/cg11/eg17/7g14/efffbfafffbfbffffffffe3fbffffffff7g11/77g10/effaff6g11/8fffbfcffcff",
  "ffffff3fffbfffff3fffffffaff8bffff7g11/7g29/5ffffffff8g11/e3ff7ag12/7ff5fffffbbfffff7ec",
  "bfcb8g24/67fffag12/dffdfeg27/dfdg15/89g11/ddfbfbfbg22/bffffffff7g11/bg17/bff99g15/199f",
  "ffffffff7fefbf2bbg15/dg29/5g128/53fffbdg11/7ffff9fffbg27/7g10/7ffffbg12/dffffdfbfbffdf",
  "fff9g114/cffffcg21/cfffefffefefcfcg13/eg11/efffeg12/dffdfcffffffeeg10/bbg16/bffffff6g1",
  "1/eg17/6ffbfffffffa6ffbg25/a2ffbg13/dffffdg16/9fffffff9fff9bg12/bbffbg11/bbg25/bff9fff",
  "ffff5aff9afffffeg16/dfffffffdfffdeg12/daff9g11/baffffff57ffdg43/dfffdff7ffdg11/ddg12/d",
  "g24/7ffdddffffdffffffdffffdg114/67fffeg12/3ffffbfff7fffffffe6bf3bag12/a7f3bfffffff6ff7",
  "feffffffeffffefffffeg154/5g26/af1fffffffff6f7fefffffff7fffefff5fffffbfff2ff1ffffffffag",
  "16/3ffffffeff5ffeffff3bff7bg13/bffdfffffff6fff7g19/ebffff3bg10/efffddcffcfcffffffdffdf",
  "dfffddffffefeg42/effffcdffdfcfffeffffffff"]

/-- Packed bitset 35 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask35 : Nat := sunMask% [
  "g240/dffffdg12/effeg43/dfffffffffefffffffdg149/ecg17/5g11/ag16/dg12/4ffff9g27/5fdfff7g",
  "65/eg20/eg29/9g29/bg46/bg15/7g11/7ffdffdg53/bff5ffffbg24/dffffdfff3g17/3g32/dffffdg12/",
  "dg11/affffffffefeg24/3g17/7g11/effffeg24/6g119/eg32/efffffeg38/7g11/effeg23/eg29/affff",
  "f7g11/7g38/dg16/ag15/5fffffbfffffffeg30/effffag45/dfdg15/ag17/bg95/7fffffag203/bg43/bg",
  "21/bffdffff9g114/effffcg21/cg11/cg31/eg24/eg77/ag29/eg22/dg24/9g76/afffffeg24/dg17/dg1",
  "6/affffff7g47/dg35/dg41/dffffdg132/bffffffff7g11/7g29/7g203/1g11/7feg11/efffffffffbg50",
  "/7g29/eg23/eg119/"]

/-- Packed bitset 36 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask36 : Nat := sunMask% [
  "g222/dg35/eg46/dfffffffffeg15/7g35/afffffbg11/bg77/7fffffffffecefffffbg10/deg10/eg42/e",
  "g19/5fdf7f7fffffffffeg17/eg53/bffffcg18/bg10/9g29/bg41/5g10/efffffffff7g11/7fecg56/bg3",
  "5/7fff3f3g17/3g32/7g14/bg15/bfffffffffeg59/eg72/ebg17/bfbg50/eg32/eg11/bg11/bg21/7g10/",
  "effag14/efffffeffeg35/7g83/7fffffbg89/dfdg15/bg15/bfbg33/7g65/bg178/dg22/dfffbg63/bfbg",
  "122/dffffdg103/bg23/7g40/a7g46/dffffdg24/dg60/bg10/5afffeg30/dg18/ag15/eg61/7g28/dg24/",
  "7g163/7fffffffefbg28/eff7feffffffeffffeg187/bf9g11/7feg11/efffffffffbg15/ag34/3bg17/bg",
  "10/eg23/ebg37/dg80/"]

/-- Packed bitset 37 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask37 : Nat := sunMask% [
  "g240/dffffdfffffff7ffffeg30/7g11/7fffdfffffffffefff7g33/dg19/bg11/bg15/eg17/eg43/7ffff",
  "fffffeeffffefbg11/eg10/2g29/7g32/5fdf7g29/eg58/eg18/bg10/9g29/bg59/dff5g11/7fecffffeg4",
  "7/eg36/dffffffbg19/3g23/7ffffffff7ffffdfffffffffbg55/cg13/bg15/eg17/cg159/eg32/7g11/7g",
  "11/effeg20/effeg35/7g83/7g44/7ffffeg17/eg27/dg31/dfbfbg85/dg11/eg271/bfbg163/dg84/bfff",
  "fff7g40/a7g29/7g46/dg107/dg17/dag15/effffff5g47/dffffff7g15/dg12/dg24/7fffdg150/bg22/e",
  "g15/bffffffffeff7feffffffeffffefffffeg181/bf9fffffffff7f7fefffffff7fffffff7fffffbfff3g",
  "28/bffffffeg10/3g18/bg10/6g23/ebg118/"]

/-- Packed bitset 38 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask38 : Nat := sunMask% [
  "g240/dfffdg13/effeg18/dg12/eg10/7dfffffffffeg18/1g23/9g115/cg17/cg15/7g25/bg32/5fdfff7",
  "g54/7g10/eg32/bfffffffffbfffffff9g21/dg11/bg11/dg25/5fff9g13/7ff7g11/7ffdffdg53/bfffff",
  "f3bg24/5ff7fffff39g16/3g32/7ffffdg12/7g20/efeg15/7g43/eg72/effcg14/effbg12/bg37/eg17/7",
  "g14/eg44/7g11/effeff6g11/bffffffffeffffffff3fffffffffbfffffffbffag17/7g38/bg15/7bg12/7",
  "ff7fffffbbg10/dg31/bg45/dfdg15/bbg16/bfbg22/bg41/9g16/1dg16/ag176/5g17/7ffff9fffbg43/b",
  "g21/bfffffffbg114/dffffdg33/dg68/bg17/bg77/afffbg13/dffffdg16/bfffffffdg33/bbg36/5fff9",
  "g23/dfffffffdg17/dfffdg11/bag10/dg43/dfffdfffffdg25/dg179/3ffffffff7fffffffeg18/eg14/7",
  "feffffffeffffeg189/1g11/7feg11/efffffffffbffffffbg35/dfffffff7g21/dg11/7g19/efffff7g11",
  "/efffddcffcfcffffffdffdffffffdffffefeg42/effffdfffffffffeffffffff"]

/-- Packed bitset 39 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask39 : Nat := sunMask% [
  "fffffffffb5g10/35ffffbdffff2bffffe7ffffag23/ag18/7g11/dffff79g115/afffbfffffffbffabfff",
  "fbdfffffffefffffaffcg23/9ffffffbefffffffff99fffffff9ff99f9fff9g22/2fffffbfffff69g10/2f",
  "ffffbg17/bg17/bbg31/5fffff1fff5fffff7f1fffdfeg11/bg11/efffdg11/7fffffff8g11/9fffdg16/e",
  "5g10/55ffff5fffff7g17/77g16/dg18/7g10/dg14/1ffafc7ffcg11/bff3ff2bf6fff7ffff0g14/6ff5df",
  "fffafdffff3fffffffaffd1efffffffffddg13/5ffb1dffffff5ff95fffffffdfff9fefffffcff9g25/dg1",
  "2/eg14/99f7fff9fffffff3ffbbf7fffff3ff3bffff5df1ff39f7ff7ff1fffff3ff3g35/99fffffff9fff9",
  "f1ff3dfffffff9ffffffffefe9ff5ffffffff1ff7ffffffff1g26/efffffffefffffffffdfeg12/1ff7fff",
  "fffffcffeddg15/bg14/effbg30/bg11/bg16/bg11/efdfffffffff6fffff77ffffefffffefffff6g17/7f",
  "ffffefdg16/7g16/7ffffffffcffeffcffcff9ff9ffffffff9g11/8ff8ffbffbg24/7fffffff8ffd7fffff",
  "ffefffff9ffbffffffffbffb3g10/57ffff5fd3ff3bfffffffbffdff7fff7g16/9g55/dfffa3fffff7ffff",
  "fbffffeg11/b7g16/efdffffbg10/bfeg10/bg16/a1ffffcfffff09ffff1fffff7dffff67g11/7g11/dfff",
  "fcffffff3g23/9g121/5ffffd7fffff5g10/d5ff3g14/7ff7ffffffffdff5fffffdfdg27/9fffffbg11/e7",
  "cfffffffff07ffff7fdfff3fffff67ffff2ffffff7g10/dfffffag17/9feg15/3g116/7fffff6fffff7fff",
  "bg19/2fffffbg11/eg35/efffbf3fffbg115/1ffb1fdfffff1ff33fffffff5ff7dfffffff5ff7g23/bffff",
  "ff3fffffffbffbdg25/1ffbfffffdfffff19ffff1df1ff3dg10/1fffff7ffffffff5ff7fffffdg14/bg11/",
  "9ff99f1fff9g13/5ffdff1fff1ffffdfdffffdg34/dfdffff3g19/9ffd9fdfffdfffffff6fff7eg15/b7f7",
  "ff7fffff7ffffffffbffbg24/7effffffaffbbeg156/bffbbfeg23/effffffffdfdg12/8ff9feffffff9ff",
  "99fbfffbg18/cffff7g11/dg29/dffffffdffff3eg22/bfffff9fffffffcfffdfcffdff9ffd9ffffdffbff",
  "fdfffffff9fffffbg35/ag17/dfff9f"]

/-- Packed bitset 40 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask40 : Nat := sunMask% [
  "g10/dg11/5fffffdffff7fffffe7ffffeg23/eg18/7g11/dg121/afffbfffffffbffebffffbdg13/affcg2",
  "3/9ffffffbeg10/9g10/ddf9fff9g28/bfffff6g11/3fffffbg17/bg18/bg31/5fffff1fff7fffff7fffff",
  "ffeg23/efffdg11/7g23/dg17/dg10/ddffffdg41/dg29/dg14/dffffffffcg11/bfffffag11/8g23/ag14",
  "/bfff9g10/ddg13/7fff3fffffff7fff7g83/bg115/dffffffffeffbg23/1g26/efffffffeg11/eg12/9g1",
  "1/cfffddg30/effbg30/bg11/bg30/dg15/77g16/7g68/cfffffcfffff9g29/bg53/9g26/dfffff5fdg12/",
  "bffdg23/9g59/e3g16/eg11/b7g16/effffffbg12/eg28/1g10/c9ffff1fffff7fffff6g29/cffffff3g23",
  "/dg233/7g10/cfffff7fdfff3fffff67ffff2ffffff7g10/dfffffag152/7fffff6fffff7fffbg19/2ffff",
  "fbg11/eg161/bfff9fffffffbfffbg10/7g35/bffffff3fffffffbg29/1g14/d9ffff3dffff3g11/1g14/5",
  "ff7fffffdg14/bg14/ddf9fffbg13/5ffdff1fff1ffffdfdg39/dffffff7g22/ddfdfffdfffffff7g26/7f",
  "ffff7g44/bfffbg160/bg26/effffffffdg19/efffffffffdffbfffbg18/cffff7g41/dg11/7eg28/9ffff",
  "fffcfffffcfffffffff9g19/9fffffbg35/ag17/dfffff"]

/-- Packed bitset 41 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask41 : Nat := sunMask% [
  "g22/7g10/6fffffe7ffffeg42/7g16/7g209/dffffffdg34/7dg10/6g74/5fffff7fff5g37/efffdg11/7g",
  "41/7g11/5g10/7g35/dg18/7g107/dg25/5fff5fffffff5ffd5g76/dffffffdfffffff7fffff7g20/7dfff",
  "f7ff5g62/7dg16/efeg15/7g43/eg11/eg60/eg153/7g25/cfffffefffffdg23/cg98/7g11/dg23/dg156/",
  "5g10/ddg11/dffffe7g28/dffffff7g268/dg11/7fffff6g23/dg41/7g116/7fffff6fffff7g23/6g17/eg",
  "161/7fff5fffffff7fff7g10/7dfffffff7g86/ddg37/dffffffffdg29/dg20/5fffff5fff7g53/7g64/7f",
  "ffff7g245/dg55/dffff7g11/dg41/7g37/cfffdffffdffdffddg11/dfffffffdg41/eg23/"]

/-- Packed bitset 42 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask42 : Nat := sunMask% [
  "g222/eg21/dg13/effeg23/dfffffffeg18/dffddfdfffdg28/bfffff6g11/2fffffbg17/bg50/dfffff5f",
  "ff7fffff7g31/efffdg11/7g19/9fffdg17/5g11/5ffff5fffff7g17/7g17/dg18/7g10/dg72/dg11/bg11",
  "/dg11/dg13/5fff1dffffff5ffd5g19/dffdg53/99fffff9fffffff7g20/5dg10/7g11/3g44/dfff9fdfff",
  "dfffffff9ffffffffefeg15/7ffffffff1g34/eg11/eg12/dg32/bg14/effbg30/bg59/7ffffefffffeg48",
  "/7g25/cfffffeg29/ag59/9g11/bg20/7fffffbffffffffbffdg23/9g55/dg21/eg11/bg24/bg12/eg10/b",
  "g17/9g10/ddffff1fffff7fffffeg29/dffffffbg23/bg445/7fffffefffff7g23/2g17/eg35/efffbffff",
  "fbg115/5fff1g11/7g10/7ffffffffdff7g23/bffffffbg11/dg25/9g15/dffff1dg16/1g14/dffffffffd",
  "g26/bff9df9fffbg13/dfffff5fff5ffffffdg46/7g19/9fff9fffffdg34/7fffff7g37/effffffeffffeg",
  "159/bg35/dg19/efffffffff9bfffffbg18/effff7g41/dg11/7eg22/bg13/cfffdffffdffdffddffffdg5",
  "6/eg17/dfffdf"]

/-- Packed bitset 43 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask43 : Nat := sunMask% [
  "g10/dg22/6fffffe7ffffeg42/7g172/dg23/dfffffffeg21/ddfdfffdg34/7g11/7g74/5fffff5g41/eff",
  "fdg11/7fffffffcg32/eg59/dg47/efefffeg17/eg11/cg25/dg16/defffffffffddg13/5fff5fffffff7f",
  "fdg14/efffffcffdg38/eg14/ddfffffdg124/eg26/7g34/eg11/eg24/cffedg31/eg110/7g59/7fffffff",
  "fcfffffefffffdg23/cg59/dg38/7g11/dg23/dg77/eg12/7g18/dg17/eg27/edffffefffffdg11/7fffff",
  "eg24/dffffdffffff7g268/dg11/7fffff67g11/7g10/dg41/7g332/7fff5fdg20/7ffffffff7g33/7g52/",
  "dg41/7fffffdg29/ddg19/5fffff5g57/7g23/dfdfffdfffffff7fff7g22/7fffff7g212/eg23/efffffff",
  "fdfdg27/dg25/cg46/dffffffdffff7eg28/dfffffffcfffdfffffffdg23/dg59/dfffff"]

/-- Packed bitset 44 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask44 : Nat := sunMask% [
  "g108/8f684889ffc8ffffff0568c8117bdd01fa48f56c4e05f848f169fa09f8588becd8efe8c8ffffff09f",
  "8c8016948f179f9effe6f016f4844664cccfffc64645f44645c7d75dd446f4cf4644c44f44ffdeffcccfcc",
  "cfefcfc6f6c4ec4646e44f6ccf4ec4df5f5fdf6f66ff4664c00f14898ffc8646f4f44654cffffff002148f",
  "6676ef0f148f9a9f846f54c8aa9c83f3f5f88ffea00f1c800f949f333fbfff36ff033484420f8g12/5120e",
  "85131dff0205cfeeeeec8f048f160f8f8ffcfccecccffffffc0f06a4020ccg15/37f482348002449g12/04",
  "244a1335dd022648f5f55d02ff48f32efa00f448ffffff2f2c49ffffff002fe8546d4cf13ff9a6f66f08f6",
  "481f3ff988fffb646f4f002f49733fdd222f6bf46f4d00ff4ff12ffb40ff4988bfcb6f6f4d913f7f002fc9",
  "202f49ffffffa6ff6f002ff91fb15b9fffdbff755f9ffbdb3f37ff1fbfdbff75ff5ff55fffffff5ff55fff",
  "ffff3f3f5b9f3f7b1f31db3f395bff75ffbff37f1f335b022f48ffffff7f7f5f022ff813fbdd0a2248f666",
  "4cffffffff22f88afac88eaacc2ffa488a226a02a2e8022f48f333fba2f26f46664e01614889ffc86766ef",
  "f5a058ffffff012048fd64fc01f14af13fff01f0f889a8c8afa8dfcfecfe2f26ea01aa48f139f9ffffff01",
  "2248g108/c5644ccdffdc75654fffeeeef57fdffffffffd655ef5f44df5e5fc45ff4cfdecfc6f6fccc574e",
  "f4564cc456c4cf577fdeff66g13/cffff86f664f6f225c7fb3fd5f3f59ff664cfff248ff32fecff2cccffe",
  "cafffb59ffffff5f33d9fffffffff7fdefffef4f22484f2048cfffc86f664fcf284a5f31ddcfa8c8ff644c",
  "4ff048ff60fafff048cfecccef28c8cf216a6f21cg10/1fbefff6ffffacf00f0cd8cffc966f4ef99f9d9ff",
  "ffff00f0c9f4ffcd02ffc9f3f3fb00f4cb99f9d9aff8c98ff1ebffffff22fafbf1f1f9abf3ef02f2cf4020",
  "c8f8ffc8f57fdfc8a8c8f13fdde223eaf465fc48f0c9ffffff40f0c8c8a8f86f28c8ffffff4020c8ffffff",
  "f131f9f3f3ff4022c863726aabfffa67766fffffff3777ff23e26ef7666eg12/23f66aabfaeaafefeaa3e2",
  "6affffff636efaf373fba3f26f23636af838f8cfffc8647cef4038c871b9df4438c8f47ccc40f8c8ffffff",
  "40f8e8f8f8d86f3aeac038ea5038c8403cc8f139fff2faefc4fbc8ffffffccffccffffffc4644ed5f5ddff",
  "fffff464feeef66ef564fcc4f44fccecccefecccffffffc664cff7ff7ff57ffde6f66fc4674cc9acc8c9ff",
  "c8ececcfeaaeeedbbdfdc9acc8fceeccf8fcd8f9acf8c8fccfd9bddbffaedcc8aceae8adc8fffffffbbffb",
  "ffffffc8aecc04a84c8cffccf57dff042f4cffffff04a84cffffff04f84cf528fc04f84caca9ccff395f84",
  "3f6ec42acdfffffffdbbfdffffff042a5c0024698affe975757f0064fd1935fdff2469f5f46d00f479f125",
  "f900f469f8ace92f2c6981246b2425ef002c69f135f9e6f66f082f6d4cfffcffffff6eff6ff8ff48ffffff",
  "08ff4afcff4f19ff59f9fff84cff4c88ffc83fff5998ffea08ffc808ff4ff9ffffaaffefffffccffffffcc",
  "ffce64ff4f446f4c557fdf64ef4cf46f4cf4ff4ef57fff45ff4ccfefce6f6f4fe46f6e4c6fcc447f4cf57f",
  "ffe6ff6fcfefcc1f31d99fffc86f7fcf0f24cf7f31df8fa8c8ff64cc0ff0c8fff0fa0ff0c8ffffff2f2fcc",
  "9f33fb8fa8c84f6ccfff31f9aff2ef0f22cef22f6aeaffea76667f22226a333fff2f226af66f6ff2f26af7",
  "6ffe22fa6aaeaaea2f2a6aa22a6a3333fb222a6af333fbf3ff7f22226af2204ffaffc8feeccff22258f733",
  "fff22148f666fcfaf45af320f8f2f048ffa8d8ff2848ff22eafaa8c8f3284af331f9fff26ff222f8113359",
  "88ffc875755f0030481131dd003048ffffff44f44cfdfcfcffffff88b8e8ffffff80b46a4474cc80f848f1",
  "31f9a2f26f02b6f8002148faffea6465ff0021483b33ff4c654cf4f7fc10f958f723fa2ff14ca8a9c8ffff",
  "ff80256a0f31c804f948f131f9e2f36g115/"]

/-- Packed bitset 45 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask45 : Nat := sunMask% [
  "g108/0f684889ffc8ffffff0168481179dd01f848f56c4c01f848f168f801f84889e8d8afe8c8ffffff01f",
  "8c8016848f179f9effe6f016f4844644cccfffc64644f44644c5575dd446f4cf4644c44f44ffdeffcccfcc",
  "cfcfcfc6f6c4cc4646e44f4ccf46c4df5f5fde6f66ff4664c00f14888ffc8646f4f44654cffffff002148f",
  "6676ef0f148f9a9f844f54c88a9c83f3f5f88ffea00f1c800f949f333fbfff36ff023484020f8g12/40204",
  "85131dff02048feeeee40f048f120f8f8ffcfccecccffffffc0f06a4020c8g15/37f402248002449g12/00",
  "24481135dd002448f5f55d00ff48f326fa00f448ffffff2f2c49ffffff002fc8446c4cf13ff9a2f66f00f6",
  "481f3ff988fff9646f4f002f49113fdd222f6bf46f4d00ff4ff12ff900ff4988afc96f6f4d913f7f002fc9",
  "002f49ffffffa2ff6f002ff91f315b9fffdbff755f9ff9db3f33ff1f3f5bff75ff5ff55fffffff5ff55fff",
  "ffff3f3f5b9f3f7b1f31db1f395bff75ffbff37f1f335b022f48ffffff7f7f5f022ff813f3dd022248f666",
  "4cffffffff22f88afac88aaac82ffa4882226a0222c8022f48f333f9a2f26f46664c01204889ffc867666f",
  "f12048ffffff012048f564fc01f048f13fff01f0f889a8c8afa8dfcfecfe2f22ea012848f131f9ffffff01",
  "2248g108/45644ccdffcc65644fffeeeef57fddfffffff5644cf5f44df564fc45ff4cfdecfc6f6f4cc5646",
  "f4564cc456c4cf575fdeff66g13/cffff86f664f4f22485f33fd5f3f59ff664cfff248ff22f84ff248cffa",
  "c8fffb59ffffff5f33d9fffffffff7fdefff6f4f22484f2048cfffc86f644f4f20485f31ddcfa8c8ff644c",
  "4ff048ff20f8fff048cfeccc6f2848cf206a4f20cg10/1f9efff6ffffacf00f0c988ffc964f4cf99f9d9ff",
  "ffff00f0c9f4ffcd00ffc9f3f3fb00f0c999f9d92ff8c98ff0ebffffff22fafbf1f1f9a2f2ef00f2cf4020",
  "c8f8ffc8f57fdfc8a8c8f13fdd6222eaf464fc40f0c9ffffff40f0c8c8a8f86f28c8ffffff4020c8ffffff",
  "f131f9f3f3ff4022c823626aabfffa67666fffffff3373ff23626af7666eg12/23f26aabfaeaafefeaa362",
  "6affffff236afaf373fba3f26f23626af038f8cfffc8647ccf4038c85139df4038c8f47ccc40f8c8ffffff",
  "40f8c8f8f8d86f3aeac038ea4038c84038c8f139fff2faef40fac8ffffffccffccffffffc4644cd575ddff",
  "fffff464fce6f66ef564fcc4f44fccecccefecccffffffc464cff7ff7ff57ffde6f66fc4664cc8acc8c8ff",
  "c8ececcfeaaeead9bdfdc8acc8fcecccf8fcc8f9acf8c8fccfd9bdd9efacd8c8aceac8acc8fffffffbbffb",
  "ffffffc8aec804284c8cffcc757dff042f4cffffff04284cffffff04f84cf528fc04f84c8ca8ccff395f84",
  "2f6e0428cdfffffffdb9fdffffff042a5c00246988ffe975757f0024f91135fdff2469f4f46d00f469f124",
  "f900f469f8ace92f2c6980246b0024ef002c69f135f9e6f66f002f694cfffcffffff6eff6ff8ff48ffffff",
  "08ff48fcff4f19ff59f9fff84cff4c88ffc83fff5988ffea08ffc808ff4ff9ffffaaff6fffffc8ffffffcc",
  "ffcc64ff4f446f4c557fdf446f4cf46f4cf4ff4cf57fff44ff4ccfefcc6f6f4fc46f6e446fcc446f4cf57f",
  "fde6ff6fcfefcc1f31d98fffc86f6fcf0f20cf1f31df8fa8c8ff64cc0ff0c8fff0f80ff0c8ffffff2f2fc8",
  "9f31fb8fa8c84f6ccfff31f9aff2ef0f22c8f22f6aaaffea66666f22226a333fff2f226af66f6ff2f26af7",
  "6ffe22f26aaaaaea2f2a6aa2226a3333fb222a6af333fbf3ff7f22226af2204ffaffc8feeccff22048f333",
  "fff22048f664fcf2f048f320f8f2f048ffa8d8ff2848ff206afaa8c8f22848f331f9fff26ff222f8113159",
  "88ffc875755f0030481131dd003048ffffff44f44cfdfcfcffffff88b8c8ffffff80306a4474cc00f848f1",
  "31f9a2f26f0032f8002148faffea6465ff0021483333ff44654cf4f5fc00f148f323fa0ff14888a9c8ffff",
  "ff80216a0f21c800f948f131f9a2f36g115/"]

/-- Packed bitset 46 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask46 : Nat := sunMask% [
  "g111/e5g22/bdffffafffffe7ffff8eg10/c5g22/afffffd6g11/7fffffdffcfeeffffffffcfcfffffffff",
  "dfdfff4fffffff57ff4fc6ffdfffffcfceg26/4fc7ffffffff6ff6ffff66ff6g29/4g11/4fdffffbbfff6f",
  "5ffffbg18/bfff4fdg16/b7fff43ag21/9ffdffff0fffffefffcf8effdf3g12/cffffffff9f57fff7ag17/",
  "77ffab74ff57e4g20/bfffff3f6fffffffff7ff6ffffffff5f65g21/7ffffdff6g10/66ffbg17/eg11/bg1",
  "4/dff4ff7ff5fffff4ff5fffffdffffffffbff7g20/6ff7ff2fffffffb5g10/ddg22/5fffffdg11/55g22/",
  "7g17/7ffffffdffaffeg20/bfffffaf3fffffe7g14/efaefffbfeg16/6fff6ff6ffffffff6f66ffff66g16",
  "/eg17/8fffffefffff96g10/8g23/eg23/eeg110/57g10/dfdg22/7ffff5fcfffdfffff5g17/7f5ffff77f",
  "ffffeg11/6g23/edg10/bg12/dfffffefff7ffffffacfffffeg15/7bg18/efffbefffffa4g11/dg10/9dg1",
  "0/4fffffd7ffff3fffff06fffffcg11/7ffff3g18/6ffffffff3fbfffffffffefeg15/2f2fffffffff6fff",
  "ff3f3fff6f6ffffffdg20/6fefffffffffbfffff2f7dffefecffffffffdffdg14/ef7ffff75fffcfceg10/",
  "5dg22/6g27/37b7g26/bfefffffeg24/eg22/eg18/efff7bg23/bfffff9fffffddffffbg11/9g17/dffff7",
  "bfffffdg18/dg39/77ffffff7ff5f7fff4ff4fffffcg15/77fff7ff7ffffffff6f76ffffffff9bfdffffff",
  "ffefeg11/dg11/edffdfdg16/bfdg38/abeeff4fe4g26/5fdfffffffff5fd7ff7fffff4fccfffffcg16/eg",
  "21/efe7ff4feg11/dg17/4fffff47ff4fc7ffff7fffff46g14/5fdfffff7fff4ff6ffffffff6f66ffeffff",
  "fdg11/eg17/8g17/9fffffdffeg14/bg11/cffeffffffffbffeg117/3bdg11/dg10/9dffff8ffff7dfffff",
  "cg11/0dg16/7fffffafffffcg16/b6g111/3ff7ffffffffeg17/6fffffff7fffeff7ff3f7fff6f76g26/7f",
  "f6g14/ag29/bg17/efeeg26/bffffff77fffeffeffffffff6f66ff2b6g48/7fff3fffffffdfffbfcg11/7f",
  "ff7fffffff6g11/eg115/"]

/-- Packed bitset 47 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask47 : Nat := sunMask% [
  "g112/7g22/bdffffbg11/9g60/dg140/dg19/bg10/bg41/bfffffbbg29/3g11/bfffffbg28/7g18/77fffb",
  "f7ff5ff5g20/bfffff3f7g21/df7g30/7g10/77ffbg53/5fffff5ffffffffdffffffffbff7g26/3fffffff",
  "bg77/7g59/7g28/bg18/7fff7ff7g10/77g40/dg11/dg294/dg10/bg52/7g23/bffffffb7g22/bg17/dfff",
  "ffbfffff7ffffffdg11/7ffff7g27/3g29/3g17/bfffff7g29/7g55/7g11/dg35/7g27/3fb7g26/bg109/d",
  "g53/dg69/5fffff5ffffffffdg20/7ff7g11/7ffffffffdffdg22/dg17/dg63/dff5g26/dg13/dfff7g14/",
  "dg100/7g17/dfffff7g17/77g239/dg10/9dg16/dg11/7g17/7g11/dg129/3ff7g26/7g23/7g29/7g47/bg",
  "47/bffffff77g17/7g58/3g11/bfdg11/7fff7fffffff7g127/"]

/-- Packed bitset 48 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask48 : Nat := sunMask% [
  "g217/dg13/cg11/dg11/57g44/7ff7ffffffff7ff6ffffffff6g29/4g13/dffffbbg10/bg22/7g18/bg67/",
  "eg11/7g23/7fffff7ff57f4g26/7f7g21/5f75g29/6g10/66g47/dffffffff7fffff5ffdfffffdffffffff",
  "bff7g20/6ff7g11/5g10/dg23/5fffffdg12/5g22/7g17/7ffffffdffbg29/bfbffffff7g21/bg18/7fff7",
  "ff7ffffffff7f77g22/eg17/8fffffefffff9g35/eg257/eg11/bg22/7g13/eg35/efffbfffffff6g22/bg",
  "11/4fffffdg11/77fffffeg16/7g18/effffffff3g29/ag17/bg35/6g23/eg29/ef7fffffdfffffeg35/6g",
  "57/bfefffffeg24/eg70/bg12/dffffbg60/dg39/7g10/7fffff5ff5fffffdg23/7ffffffff6ff6g34/dg1",
  "7/dg16/bg40/bbffff5ff4g26/7fdg11/dg12/dfffffeg16/eg24/7ff6g31/4fffff47g17/7g14/7ffffff",
  "f7fff6ffeffffffffef67ffffffffdg29/8g17/bfffffdg17/bg14/effffffffbffeg332/3ff7g34/7g11/",
  "7fff7f77g26/7ff7g14/bg49/eg35/7ffffffeg10/6efffbg53/bfffffffdfffbfdg11/7g23/eg115/"]

/-- Packed bitset 49 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask49 : Nat := sunMask% [
  "g135/bdffffbg11/9g12/dg28/dg18/dffdg25/dfff5g13/d7ffdg37/d7g64/dffffbbg10/bg41/bg109/7",
  "ff5ff5g50/5f75g29/7g10/7g57/5fffffdff5fffffdffffffffbff7g35/dg40/dg12/5g22/7g24/dg89/7",
  "g10/7g41/9g11/d7g389/5g22/bdg17/7g10/77fffffdg16/7g27/3g29/3g17/bfffff7g85/7g11/dg35/7",
  "g57/bg182/dg50/5fffff5ffdfffffdg70/dg17/dg63/dff5g26/dg13/d7ffffffffdffdg106/77g14/7ff",
  "fffff7g17/7fffffffffdg29/9g17/9fffffdg17/bg169/9g17/dg11/7g17/7g11/dg129/3ff7g26/7g14/",
  "7ffff7fff7f77g44/bg85/7g72/7fff7fffffffdfffffdg151/"]

/-- Packed bitset 50 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask50 : Nat := sunMask% [
  "g112/7g22/bdffffbffffff7ffffdg12/5g22/bg18/7fffffdg110/7g29/4g19/bfffeffffffbg18/bfff6",
  "g18/bffff7g31/2fffffefffffafffff3g29/ag17/77ffeff6ffdffcg50/dffdg29/eg44/bg14/dfffffff",
  "f5fffff4ffdfffffdffffffffbff7g23/7g11/7g34/7g17/77g22/7g17/7fffffffffaffeg26/af3fffffe",
  "7g14/efbefffbfeg16/6fff6ff6g10/77fffff6g16/eg17/cfffffefffff9g35/eg24/eg232/edg10/bg29",
  "/bcfffffeg16/bg22/bfffffff4g22/9g11/4fffffdg11/36fffffcg16/3g18/7ffffffff3g11/eg35/3ff",
  "fff6g29/6g53/ef7ffff75g17/7g23/6g27/37f7g26/bfeg30/eg41/efff7g30/dfffffddg105/77ffffff",
  "fff5f7fff4ff4fffffdg16/7fff7ff7g10/77ffffffffdg25/dg17/dg57/effeffeff6g40/dfffffffffef",
  "fefffffcg16/eg21/efffff4g31/4fffffc7ffffcg11/76g14/5fdfffff7fff6ffeg10/77ffefffffdg11/",
  "eg17/8g17/9fffffdffeg14/bg146/dg11/dg10/9dffff8ffff7dfffffcg11/3g17/7fffffag135/3g11/e",
  "g17/6g17/3ffffffff6g26/7g17/ag49/eg27/bfffffff7fffeffeg10/7ffffbg53/3fffffffdfffbfdg11",
  "/7g11/6g127/"]

/-- Packed bitset 51 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask51 : Nat := sunMask% [
  "g231/cg21/575ffcff46g16/dfffffffff5f57ffffffff5ff7ff7f7fffffefff57fffe0ff4g26/8254g10/",
  "15ffbbbfffffffffbbfffffffffe8g11/9ff5fff37g14/eg30/6ff7ffeffefefffeff3g11/effeffffffff",
  "bff7g29/7ff56f6g21/bdfff3b75ff5f57fffffffffbg34/56f4ffd3ffffffeg20/efeg11/bfffb33fffff",
  "6fffdfffdg14/8ffdfffffff91g11/06fdg15/7fffbg29/bfffffff75ffdff55g25/9fff7g19/bffbffdff",
  "fdfd77f5g19/dfffdffbfbdff77f7g19/dfbfdfffffffdff77fffffffdf7f7g10/bffdf7f5fdf7f4ffffff",
  "feffeg14/afb84fff7cfffff94g13/9fbfcfffffffeg19/3dg122/c5eg34/d6ffffffefff7g11/deffffff",
  "fffdg12/76ffff77fffeffeg20/efeeg16/7f7g10/26fff77g12/eg31/efffffdfffffef6f6g21/bdffefe",
  "8efff646g34/7g17/5g15/2ffeg10/dg15/af2effcffefffffcff3f3g23/dfffffffff2fffffff5g14/cba",
  "fdg21/bfdfe323effdf5fffffeeg13/d9ag28/7b7g14/e37f7fffffffeg11/bfffffa3f3g26/bbffefffff",
  "ffa3fe6ffffffff3g17/7ff7ffbg10/effeg11/bffeffafffdg23/dg10/cbfefffffffff9g11/bfaffddg1",
  "12/d9bg23/bfffe9aceffceffffffdg15/9bdffffffffdafceg15/bg10/bbfffa5af6g26/7bf7g11/7fffb",
  "g11/afefffffffa7ff6g25/d5ff7g33/7f7ff7ff7fdfff7g26/7g11/77ffff77fffffffffdf7f7feeg28/b",
  "ffffffeffff9g17/9affefffffff9fffefffffff8affeg50/6ef6g11/6ff77g11/efefffffffeeffefffff",
  "ffefff6g128/33g21/bfbfffbf33g11/3g14/bfbfffffffffbg11/bbfffff737g15/b7f7g21/bbffffffff",
  "f777fffff77ff333g39/737fffffbfffb3g49/5g13/9fbdffffffffaff4ffffffff8fff4ffff5fffffeffd",
  "fbfffag23/bfffffecefdffcffffbfff5g14/9ffdfffffffefff7fffffffecg10/ebg118/"]

/-- Packed bitset 52 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask52 : Nat := sunMask% [
  "g231/cg21/5fdfffffc6g38/dg17/d7g48/dffffbbg10/bg76/6fffffeffffffffeg17/eg11/7g29/7ff5f",
  "f6g22/dfff7f7fffdfdg46/efcg10/eg39/3g32/dffffffff3g11/eg60/75fffffdg53/bffffffdg32/bfb",
  "fff7ff7g21/bg13/7g22/bffff7fdfffff4g41/6g170/5g35/d6ffffffeg16/eg23/eg12/eg22/eeg29/ee",
  "fff77g12/eg47/6g28/afffff47g68/eg29/efafffcffffffffeffffbg23/dfffffffffeg24/efdg28/7ff",
  "fdfdfffffeeg15/eg76/bf3g30/effffffffbfeg33/bg25/bfffffffffdg47/9g11/bfbfffdg138/bg10/c",
  "fffffffdg16/bdfffffffffbg29/bbffff5ff6g26/7g14/7g15/afeffffffff7ff7g29/7g38/7ff7fffff7",
  "g26/7g35/eg35/eg47/affeg50/7g14/eff77g11/efeg152/77g30/7g75/b7f7g21/bbfffffffff7f7ffff",
  "ff7ff333g47/bfffb7g65/bdg11/4g12/eg10/effffbg34/dg14/7g17/dg11/7ffffffffdg11/bg118/"]

/-- Packed bitset 53 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask53 : Nat := sunMask% [
  "g231/cg21/7ffffeg20/dg35/efffd7g35/3g29/bfffffffffeg19/3g46/6g10/effffffbg11/eg72/bdff",
  "f3bffff7f5g52/bg27/eg13/bffffbbfffffffffdg18/8g10/bg12/dg60/75ffdg29/bg59/dffffffbffff",
  "f77g21/dg23/dg14/bffdf7g15/eg25/7g23/bfffffffffeg19/bg219/effeg20/effeg16/7g18/7g82/bg",
  "11/7g84/dg33/bfbg95/dg21/dbg29/bg150/bg33/dg35/bfbfffdg144/bffffeg23/bbdg11/eg16/bg10/",
  "bbg34/7g30/bfffffffffa7g29/5g36/7ffff7ffffdg30/7g28/df7g40/effffdg17/dag22/dg54/7g216/",
  "7g243/dfbdffffffffeff6ffffffffcffffffffdfffffeffdg36/cfffffeffffbg18/9g10/eg23/ebg118/"]

/-- Packed bitset 54 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask54 : Nat := sunMask% [
  "g231/cg23/dffcffcg53/efffdffffeg49/bg11/bg45/eg30/6g10/effffff3g11/eg47/5g24/bdfff3fff",
  "ffffdg10/bg48/eg20/eg13/bfffb3g10/dg18/bg10/b7g34/bg29/bfffffff75ffdffdg26/bg36/7g29/b",
  "g67/bffff7fffdg11/eg17/ag41/eg144/7g36/7ffffffeg50/effeg20/effeg29/effff77g50/dg35/eg7",
  "8/bg13/dg33/bfbg95/dfffffeg92/ebg40/effeg33/bg13/eg11/bg47/eg21/bfaffdg139/bfffeg14/dg",
  "15/bbdg39/bbfffa5bg28/7g30/bfffffffffag77/dg30/7g28/dfffffeg41/dg17/dag77/7g17/77g33/e",
  "g132/77g144/7g130/bdffffffffeff6g23/effffbfffag29/ecg29/bg10/eg23/ebg118/"]

/-- Packed bitset 55 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask55 : Nat := sunMask% [
  "g231/cg21/77ffffffcg39/7g17/77ffffag29/cg18/bbfffffffffbbg10/dg11/9g53/6g17/bg11/eg48/",
  "eg24/dfff7f7fffffdg45/5eg12/eg34/bffff3g29/ag11/5g11/16g17/7g41/75fffffdg53/bg39/bfbff",
  "f77g47/7g12/bffff7g264/eg16/eg22/76g12/eg23/eg29/affff77g83/dfffffag89/dg17/ag17/bg23/",
  "dfffffffff7g24/ag23/bg12/5fffffeg15/bag154/bg25/bfffffbg63/bfbfffdg145/dfffefffffffdg1",
  "7/dg46/ag28/7g18/bg11/ag10/7g29/dg41/7g35/7g11/77g82/ag23/bg53/6g18/7g166/b3g30/3g11/3",
  "g16/bg22/bg192/bdg11/4g23/effffbg34/dg29/bg35/bg118/"]

/-- Packed bitset 56 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask56 : Nat := sunMask% [
  "g110/eedg19/9ffbdfffffffffeeff9ff8g12/dfbfeg15/cffcffffe9cg13/dfffdff5e6efffffffeg14/d",
  "g11/5ffcffc6g31/efffffffedeffffffff7f6ffffffffaff34g33/effffffd6fffbbffffffdfbfbffffff",
  "fffbfffffeg20/bffffbfffeg30/6g10/efffeff7g14/effffffffbff7g29/7fc5664g19/dffdfff3f7fff",
  "ffd7fffffffffbffff5f75g19/cfefffdfedcfffffffe7f6ffffffff9f3g11/eg11/bfffb3ffffffefdfcf",
  "ff7fff3ffff5ff5f9bffdfffffffb3ff7fefefffffeg10/7ffffffbfff9fb35g21/bfffbfffffff75ffdff",
  "dg12/5g13/9ffffffff5fffff9ffffffffbff3ffdfbfdfdbefeg33/ee5g21/afeg11/7fdfe6ffffefcffff",
  "ffff7f3ffdfffdfdfff4fffffffeg17/aff8fffffcfffff96g25/cfffffeffeg134/dfffdg33/6ffffffcg",
  "12/dfffefffffffffdffcffdffdffcfefcfffffffeffeg22/eg23/effffffeefff77fffff7ffdfffeg13/d",
  "ff7g14/efffffdffffffff26g34/4ffdfff7g10/77fffffeg16/7g27/bfbg27/8f8ffffffdfefffeffbfbf",
  "ffffffffbffdfffffffaffdffffffffbffag11/bffffffffcefecg25/eef7fffffdffcffceffffffffdffd",
  "fffeg15/efe6g20/ddffdg25/bfffffabf3ffff667g23/efffffffabfag33/bg25/bg12/dfdffbg18/dfff",
  "ffffdbfbffdfffffffffdffffffffbfbffdfffdg39/6g10/77ffff5ffdfffefeg15/eg16/7fffff5ffdg27",
  "/bfffeffffffffefffffdg15/bbg17/edg21/bbfffe5ffeg26/7fdg11/dg16/efeg13/efeeg26/e6feg29/",
  "4fffff4ffcffc7ffffffff7ff7g14/7f7ffefe5ffcfeceffffffff6f6ffdfff7fecg28/b8g10/9ffffffbf",
  "ffffdffff9bg10/9g11/afffefffffffag42/6ffffffff7fffff6ff77ffff7ff7fffefefffffffeg11/eff",
  "feffffffff7g227/3f37g22/bg11/7fffffd7ffff3fff7f77g16/bfffffdfffffdeg10/3fffbg46/effcg1",
  "4/bfbfffffffffaff6ffeff4ffafffcfffffffeff6ffffbfffaag22/bfffffecg10/dfff7g11/dffbffdff",
  "fffff8fffffdfffffcg11/ebg118/"]

/-- Packed bitset 57 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask57 : Nat := sunMask% [
  "g112/dg22/bdg16/9g12/dg47/dffdg25/dg17/d7g40/dfffffffff7g55/dfffffbg10/bg41/bg34/7g41/",
  "bff7g29/7ff5ff5g50/5f75g38/7f7g39/3g14/7ffffffffdff5fffffdffffffffbff7g20/7g14/dg40/dg",
  "12/5g22/5g24/dg100/7g54/7g214/dg29/dfffffdg137/b7g41/7g10/77g22/7g27/bg29/9g17/bg103/d",
  "fffffffffdg25/7g161/bg17/bg111/7fffff5ffdg38/7ffffffffdg46/dg16/bg18/dg21/bbffff5g29/7",
  "fdg11/dg95/dg11/dg12/7g14/7fffffff5g17/7g39/9g17/bfffffdg377/3ff7g41/7ffffffff7f77g44/",
  "bg66/bg18/7g27/bg29/dg14/7g11/dfffffdg32/bg118/"]

/-- Packed bitset 58 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask58 : Nat := sunMask% [
  "g258/cffcg53/effffffffbg61/bfffffffffbg66/6g10/effffff7g59/dfeg23/dg27/dg43/effffffff9",
  "fbg23/bfffb3g10/dg12/5ffff9bg10/b7g34/bfbbg26/bg11/dffdg26/9g29/dfbg102/bffffffffdg11/",
  "eg17/eg41/eg143/dg44/cg26/dffdffffffffeg11/effeg53/efffff7g44/efffffdffffffffag212/dff",
  "eg41/efffffffffdg46/ddg28/bfffffabfbg38/affag33/bg25/bg17/bg29/bg21/bfbg142/bfffeg14/d",
  "g15/bbg40/bbffffdg29/7g118/dg12/7g17/7g28/dg47/dg17/dbg10/dg66/7g17/7fffff7g28/eg240/b",
  "fbg23/bg23/bfff7g19/bg23/bfffbg46/eg19/bfffffffffeff6g23/effffbfffbbg28/ecg29/bg10/eg1",
  "1/eg11/ebg118/"]

/-- Packed bitset 59 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask59 : Nat := sunMask% [
  "g132/9ffbg14/9ff9g14/bg41/dffffffdfeffffffffeg29/cffcg41/dg11/effffffffbg61/bg41/bg34/",
  "6g17/7g113/5g43/effffffff9fbg27/b3g10/dg12/dffff9g47/bffbg26/bg11/dffdg41/bg14/dg113/d",
  "g29/eg230/cg29/dffffffffcg14/eg53/efffff7g59/ag212/dffeg26/eeg10/effefffffffffdg46/ddg",
  "34/ag44/ag59/bg17/bg111/7fffff7g82/eg14/dg16/bg40/bbg34/7g118/dg12/7g17/7g28/dg47/9g17",
  "/9g23/ag11/ag42/7g17/7fffff7g269/bg53/7g47/bg46/eg19/bg12/6g33/bg28/ecg52/eg11/ebg118/"]

/-- Packed bitset 60 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask60 : Nat := sunMask% [
  "g243/dg11/5fffffc6g41/eg64/dffffbbg10/bg36/bffffbg34/6g14/eg17/effffffffbff7g29/7ff5ff",
  "6g26/3f7ffffff7g14/5ff5g29/cg10/eg39/3ffffffffdg14/5ffffffffdffffffff3g36/bg35/75fffff",
  "dg12/5g40/bffffbfdffbg38/5g21/bg13/7g11/dg23/6g41/6g207/7ffffffcg29/dg23/eg53/eefff77g",
  "12/eg47/6g34/4ffffff7g11/7fffffeg44/bg29/ag17/bg89/ef7fffffdfffffeeg92/bg32/eg10/eg33/",
  "bg25/bg12/dffffbg18/dffffffffbg14/dffffffffbfbffffffdg154/dg16/bg40/bbffff5ffeg26/7g32",
  "/eg89/7g11/7g14/7g35/dg53/dg32/eg50/7g14/eff7fffff7ffffffffeg260/3ff7g34/7ffffff7fffff",
  "fff7ff7g44/bg66/bg12/6g12/eg10/effffbffffbg29/dg14/7g11/dfffffdg32/bg118/"]

/-- Packed bitset 61 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask61 : Nat := sunMask% [
  "g223/cfffcfdecdffffffffd75ddfffffff4654df4f4fffffffffcfdccffffffffecfef56f7ef4f6fcf5ff",
  "5dfffffff6f76ff46f4cf0fffffafffffdeg16/46g10/4ffffffa9fffefdffffa9ffffbffff9fffff0f3ff",
  "f0g18/3ffff5g23/3f5dff4f4fcfffeeefcfcf9f9f5f8fcffcffffdccfffffffff47af1fffdg15/77ff8ff",
  "48f5ef4g20/7f5fdf7f7fdfdfdddf7ffffffeffff7ff6fffffffffecfdfffffff5effdf5ef4dfffffffff6",
  "6fffffffff3ffff8fffffdeg10/b3ffffaeffffcffcff7fffff5affff4ffcfffbfcffffffff33f7ff0efff",
  "f0ag10/6ff6ff42fffffbf5ffffffbfffddg10/7fffffffbff75fffffdg11/55fffffffffbffbffbffffff",
  "3g17/3ffffbfdbfbbg22/bffddfbf3f9f7f75dffffffffbff9ffffddffbbddfffbffff377ff7b3f9ffbf5b",
  "fffffffff77fff7f5ff5ff6ffbffeafffeeg14/1f0f8fff4fef5f1faf1fffff5f5fdfffffffff8fffffcfe",
  "fff6fag19/1ff68g109/57ffffffffcfdfdfffffffff77g10/d6ffef5f4fdf5effef5fffcfffdfdffeffcf",
  "f74fff5f7fdf7effefffffffff6g22/eedfffffffffb3ffff7g12/affff77fffff7cfffffcg15/b3g18/ef",
  "ffafcfffff6fffffe8g15/1fdfffafafff46cfff8fafffffffff76efffdecfff8f8fffffafff3g18/6ffff",
  "feffefffffeffeffffeg17/afbf4fffdf6fff9f7fbfffcfdcg10/afffffdfffffffff6fffbfffffffffbef",
  "fffffff13fdff9ffeg14/1bfdff367fffd75fffffefffffffff7f5dfffafffffacfffffffff3a6g15/3f7f",
  "ffffffff37f7g11/effffffff7f7fffbeafeg19/7f76efffbeaffeffaf3ee7afffffffbfffafffffff3f2f",
  "fffefeefb3ffffffff8fffefffffffff1bbfff57afaf5fefcf7fafag11/efffffdg14/bff8f1bff8ffffff",
  "f3fafff5fff9fffffffeg19/5ddfffffff567fffff7fff5effff4ff4fffedddffedfffffffff6fffff7ff7",
  "g14/4ffcdfdffffffffecg15/dfdffecfcfcfefcfcfcfcfffffffefdfffffdffffeefcffeffffceffcg19/",
  "eefeefcaf4ffeffeffdfdg15/eedfffffffffcfcffffa9fffeffefffafcfffbffffdbf7ffcaag21/eaf7ff",
  "2fffffaffe9fffdg16/74fff7fc6df6fff9f335f9fef56dffbdebfffcf9f77c7ff7f7fff2bfebfffffffef",
  "e7ffabffdfdg14/eg14/8fffeg11/df9fffcfcff6cffffecfffffdf9fffefffffdf8ff6ffffffffaffeg14",
  "/cffeefdffcffffffff77ffff4effef46fccfcfffef57ffff7ffccffffdffffffff5effeffeffcf5ffddff",
  "fffff7ffffffefecffffdg11/dg10/1dffff9fbff75dffffdfbfffffffff5fdg11/dff77fbfffbffffffdg",
  "15/7fdff33g29/73fbff7ffff7f3fbf77ffff7ffffffbffbffbffbf3bffbf7f7fffbbffbg13/33ffbf37f7",
  "g20/733fff77ffff777fffffffbf373fbf7f77fffbbfbffffffff37fbfbbbfbg15/bfff33ffbf13f5fffff",
  "f9g31/dfdfdg14/bbebfffffff9bcfbfffffff8ffe9fffffff2f2eff2bfffffff5ffffffaffeg11/3fffff",
  "effefffffdfffff9ff2ffaffff5cffbfd9ffffffff2f7affbff8ffff58g126/"]

/-- Packed bitset 62 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask62 : Nat := sunMask% [
  "g325/4g11/deg16/4g11/4fffffff9fffefdffffbg18/bfff5g18/bffff5g23/bfdfffff4fffffefffcfcf",
  "ffdf5g12/dg10/77g23/7ffaff4fffefcg45/eg29/effffdeg12/eeg32/bg11/cffdffffffff5fffff4ffd",
  "fffffdffffffff3ff7g20/6ff7g45/77g17/77g40/3g131/eg65/eg24/eg110/57g10/dfdg21/d7ffff5f4",
  "fffdfffff5g19/5g23/6g23/edg28/affff7fffffffcfffffeg15/bbg18/efffafffffffeg22/9g11/47ff",
  "ff9g11/76g22/3g18/6g22/eg17/afff5fffff7fffff7fbg33/7g13/bg41/7fffd75fffffeg11/5dfffeg1",
  "7/e6g27/37g28/bfeg30/eg11/7g27/efeffb7g22/bfbfffdfbfffdfffffffbg34/bffff5g11/3fbg35/dd",
  "ffffffff5f7fffff7fff5fffff4ff4fffefdg20/7ff7g14/7ffdffdg25/dfffffcfffdfffffdfdffffffff",
  "fefdg22/eg22/eefeg44/cfcfffffdfffeffefffffcg16/eg21/eff7ff2g13/dg17/4fffffc7ff6fffff7f",
  "ffffef56fffffeffffffff7fdfffff7fff7ffeffffffffefe7ffafffffdg29/8g17/dfffffdffeg14/9g23",
  "/ag227/73g30/3ffff7ffff7f3fff77ffff7g17/7fffffff7g22/bg184/bg23/6f2fff2g54/2fffffffdff",
  "fbfdg11/7fffbfffffff7g127/"]

/-- Packed bitset 63 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask63 : Nat := sunMask% [
  "g223/dfffffffcg10/7g10/57f7ff5fcg39/5ff7g14/56ffff2fffffag24/6g10/4fffffffbg10/bbg21/0",
  "g23/7g29/6g11/eg32/7g33/eg24/5fff7f7fffdfdfff7g41/5ef5g10/eg15/8ffffffeg11/bffffbg32/d",
  "ffffffff37g10/0eg10/effffff2g30/7g10/75fffffdg53/bffffffdg29/dffbf3fff7ff7g21/bbdg23/7",
  "g15/7f5g16/eg59/eg30/7g110/77g35/6ffff7feg28/7g10/7eg12/eg23/eg16/7g12/afffff7g52/eg30",
  "/5fffffbffffff7ffffdg95/afffdfffff7fffff7fbg33/7g23/bbffff9g18/bfdff367fffd75fffffeg16",
  "/ag154/bg25/bfffffbg51/bg11/bfbfffdg144/edfffffffffdfdg17/dg10/eg28/eeg34/eg11/eg18/bg",
  "13/7g26/eff7ff3g30/7ffff7ff7ffffffff3g12/bg10/7g11/7g17/bbg76/bg11/ag29/cg23/4eg16/7g1",
  "4/dfffffffffeg10/5g18/eg112/33g29/73fffffffff7f3g39/bg173/dg18/bbfffffffffbfefffffffff",
  "8g11/efafff2bg17/eg17/eg29/bfdfffffffff6f7g139/"]

/-- Packed bitset 64 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask64 : Nat := sunMask% [
  "g231/cg11/dfffffffff5757g44/5ff7g20/6g29/4g18/bbfffffdffffbg10/9fffffffbfff4g18/bg34/6",
  "fefffffefffffefffff7g23/77g29/7ff5ef6g26/7f7fffdg17/7ff7g21/efffffef4g10/eeg38/bg17/7f",
  "ffff5ffffffffdffffffff3ff7ffffffff6g11/eg12/bg35/75fffffdg11/55g40/bffffbfdffbg26/dffb",
  "fbfff7ff7g21/bg13/7fffbfffffff7g23/6g10/eg17/8fffffcfffff9g11/dg23/eg24/7g110/57g34/d6",
  "ffffffcfffffffff5g19/dg10/eg12/eg22/eeg29/affff77fffff7ffffffeg35/eg11/6g22/dg11/47fff",
  "fdg11/77g22/bg18/effffffffeg31/afffcg11/7fbg23/dfffffffff6g14/eg11/dg28/7fffdf5fffffeg",
  "11/5dfffeg17/eeg27/37f7g26/bfeg30/eg10/e7g32/bg25/bfffffbg51/7g11/bfbfff7g31/ddfffffff",
  "f5f7fffff7fff7fffff5ff5fffeg25/7g14/7ffdffdg25/dfffffdfffcfffffffdg34/eg28/cff6g57/afe",
  "g15/eg25/7ff6g35/7ff7fffffffff7fffffff7g14/7g11/6ffeffffffffeg11/dg53/dg17/9g11/cffeff",
  "ffffffaffeg224/73g30/3g11/3fffffffff7ffffffbg10/3g35/37f7g22/bfffffffff7f7fffffffff373",
  "fff7f77fffbg18/bg17/bfffbg66/bg12/eg12/eg10/eefffbg53/bfffffffdfffbfdg11/7g139/"]

/-- Packed bitset 65 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask65 : Nat := sunMask% [
  "g325/7g12/eg17/6g10/4fffffffbg10/bbffffbg10/bfbfff5g23/7g25/7fff4f4fffffeeefefefbfff7f",
  "bfffffffffddcfffffffff67afbg23/aff6fffefeg24/dfffffffdfffdg26/eefffffffffdeffffdeg12/e",
  "eg20/deg22/cffeg21/bfcffffffff33f7ffafffff5g11/effeff6g31/7g10/77g41/bg17/bfffffffbg11",
  "2/eg10/eeg26/5fffbfbg19/cfffffefefffffeg19/3ff6cg109/77g34/d7ffef5f6fdg23/cff77fffffff",
  "ff7g13/eg23/eg16/7g12/ag18/eg16/bg18/efffffefffffeg22/dfdfffbffffff6efffdfbg21/9f8ffff",
  "fafffbg18/eg40/afffffffdfffff9fffbg48/effffffff33g25/dff367fffd75fffffeg16/efffffacfff",
  "ffffffbaeg15/bg119/b3g30/bfffffffdg23/dg14/bffdf7g11/bfbfffffffdg27/5fdfffffffdf7fffff",
  "7fff7g12/edfdfffdfffffffffefffff7ff7g14/7fffdg29/dffecfffffffffdfdfdg15/dg15/ceffcg19/",
  "effeeg43/eg18/bfefffffffffbf7ffcbg22/eff7ff3g39/dfffffbf3g12/bffbfffff9f7g11/7g21/dg16",
  "/eg47/eefffffffbfffeg10/effffffffag134/dg10/dfffffdffff75g31/dff77fbg28/dff33g29/73fff",
  "f7ffff7f3fbf7g15/bffbffbf7g143/bg61/bfffffffffbfeg21/afaeffag36/effffffffdfffffbfffffb",
  "g10/ddffffffff7f7ffffffcg132/"]

/-- Packed bitset 66 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask66 : Nat := sunMask% [
  "ffffff0f5162ff40004f44c68fda981f40ff1ff00f0f48f10ff0ff6f66664f5f460f4820ff40286f62f20f",
  "4023ffffff4f400g19/1fffbf1f1f9f1f1f1fdf5fff5f5f5f1f1fff1fff5f3f3fff5f5f5f9f9fbfff1f9f7",
  "f3fff7f3f3fffffff1f1f3f3fff1fffffff1f35331f3f151f11931f119f5f55ff1f111f9f11f19ffbd93f3",
  "7337f77771f1935ff33337fb3fbff1193ffffff1f119f1ff91fffffff0f16af4f56ffffffff0f9a8f1fc2f",
  "f0fff8f0f82ff8ffacf2ff3ef4f5fcfff0aafff22af6ffaff0f1b8fffffff9f53ff7fffdg13/1ff3192fff",
  "aa3ff33fffffffaffbafffffff0ff34f2ff62a4ff6fc0ffa69fff2086ff2fa0ff20affffff1fff1g15/d8e",
  "8fffffffffccaffd8c8ffeafffff8cfffc8f9fff8c8ffeaeafffffffff8e9ffc9g10/c8faffffffffc8cff",
  "ff9ddffffff1f10203f10000ff082af98881f40ff0f049f1ff0f12ff2622f2f22cfcccc0f0830ff00f0ffa",
  "afa0ff002ffffff4f444f1ff911ffffff7f3a226f3a236ffaa2ef3a227ffaffef7e6f6f3af3fffa627f3a2",
  "2ff7e666f3a22ff3a26ffbefa6f3f22ffffffff3a2f7ffbf3g114/5f1bb10f080f1f99932f1a011f68ffff",
  "ffff0f89f31ff8506f2a22ffffff4f0a21ff08106f2af30f0802ffffff2f2aff1ff9f3ffffff4f5c640f18",
  "000f0882ffffff1f48ff0fc80f2f2bf30ff8403f3b33ff4c440f0f2fff8c806f2af21f1913ffffff1f19ff",
  "bff9f1ffffff6ff4644ff4444ff4c77ff6665ff4ffcffccf6ff6ffcffcceeff6g17/4f56ff6f64ff4cffff",
  "fffcff44f5ffd55ffffff0f1e604f4e448f0bc20f1a409f4aff0f0a4fff0af1affacfffffff4f4ef40f0a6",
  "0ff0a506ffaf2g12/6ffe6f1ffbf5ffffff4f5564ff99888f11c24f556c3f73ff0ff10f8f11f9ffffff2f3",
  "3224f554f0f1922ff33226f33f3g12/0f110g13/0ff62f0ff2006ff6e6afffa23ff6ff1ffa2f0ff2f10ff2",
  "442ff262ffffff0ffea4fffa8fffffff0ff2f2ffffff1ff20g13/0f14220f08038f888e1f90061f40ff0f0",
  "0ffff00f36ff4463fb3334f54473f0822ff00fa6f62f2g12/1f001f1fff53ffffff5f5ff1ff50400f48820",
  "f7f019fc8fffff8cfff50f50ff0402f6fa24ff4f40f49a0ff40806f62f2ff4002ffffff4f400f1ff911fff",
  "fff5f55751f1f911f1f931f1f111f51ff1f111fff11f95ff5d53f33335f55753f3f33ff1111ffffff9f999",
  "bffffffff111f9ff999ffffffaff667g12/cf5441bfe2ff9ff24faf40f38fff55afeaefcf4cf5affafbfff",
  "0f1ef6ff38f404bffffff9f5f5f9ff951ffffff0ff0e00f00401f5fd30f1f601f40ffffffff0f40f11ff04",
  "82ff262ffffff0f0870ff00606f23f20f0042g12/9ff9d9ffffff5f55755f55551ff1935f5555ff53ff1f1",
  "11f3f33f3fff3737f3333g14/11117f33f3fff193ffffff1f111f1ff911g114/0f10240f00008f89aa0f10",
  "001fc0ff0f000f1f19f10ff4402fa2224f46442ffa22g12/2f4002ffffff1f001f1ffd11ffffff0f10342f",
  "2f36af00960f30141f40ff2f223f0f00f54ff4543f3f374f44540f083fff02146f22ff2f3276ffffff1f11",
  "5f1fff15g10/2aff644eff848eff1c08ffccffff040g15/37ffff444cff2c2cff0448ff26faff666ffffff",
  "fff051ffffd5dffffff5f5775ffffffbf33b31f131f1f53ff1f131f1f33f19ff3d1ff777fffffff1f1ff1f",
  "fd3f1ffffff3f33b3ffffff1f131f1ffb1dffffffff1022ff0000ff828aff10f0ff44ffff00ffff00f9fff",
  "f60ff2222ffccdcff0c21ff0010ffaafaff0002ffffffff020ffff911ffffff8fd8a8ffffff8fc88a8fd8a",
  "f9fd8ff8fcf8f8fc8f98ff8f8afefafefeeee8fcca8ffc888ffeaff8fd8aaffffff8ff8ffbffbbbfffffff",
  "f10a0ff8f88ff00a2ff3201ff40ffff02ffff00f3ffffffff6622ff6f66ff08f0ffffffffaefaff0002fff",
  "fffff222ffff911ffffff8ffff18fff80ffff828fff849fffff9fff8f8ffff1afffe2bffff3efffe6afffa",
  "2ffffc4effff6affff2ffffff8fffcf9fff91"]

/-- Packed bitset 67 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask67 : Nat := sunMask% [
  "ffffff0f5120ff40004f44c68fd8981f40ff1ff00f0f40f10ff0ff6f66664f5f440f4820ff40006f62f20f",
  "4003ffffff0f400g19/1fff1f1f1f9f1f1f1f1f5fff5f5f5f1f1fff1fff5f3f3fff5f5f5f9f9fbfff1f1f7",
  "f3fff3f3f3fffffff1f1f1f1fff1fffffff1f11311f1f111f11931f111f5f55ff1f111f1f11f19ff9d93f3",
  "3337f77771f1931ff33337f33f3ff1113ffffff1f111f1ff91fffffff0f12af4f56ffffffff0f128f1f42f",
  "f0fff8f0f02ff0ff2cf2ff3af4f5fcfff0aafff22af6ff2ff0f138fffffff1f13ff5fffdg13/1ff3192fff",
  "aa3ff33fffffff8ffb8fffffff0ff34f2ff22a4ff6fc0ffa29fff2086ff2fa0ff20affffff1fff1g15/d8e",
  "8fffffffff8caffd8c8ffeafffff8cfffc8f9fff8c8ffeaeafffffffff8e9ffc9g10/c8faffffffffc8cff",
  "ff9d9ffffff0f10200f10000ff0828f98881f40ff0f001f1ff0f12ff2622f2f22cfcccc0f0830ff00f0ffa",
  "afa0ff002ffffff4f444f1ff911ffffff6f3a226f3a236ffaa26f3a227f7aff6f7e6f6f3af3fffa627f3a2",
  "2ff7e666f3a22ff3a22ffbafa6f3f22ffffffff3a2f7ffbf3g114/1f19310f080f1f19930f18011f48ffff",
  "ffff0f09f11ff8502f2a22ffffff0f0821ff08106f2af30f0802ffffff2f2aff1ff9f1ffffff4f5c640f18",
  "000f0882ffffff1f48ff0f080f2f2bf30ff8403f3b33ff4c440f0f2fff08006f2af21f1913ffffff1f19ff",
  "1ff9f1ffffff4ff4644ff4444ff4c77ff6665ff4ffcffccf6ff6f7cffccc6ff6g17/4f56ff6f64ff44ffff",
  "fff4ff44f5ffd55ffffff0f1a604f4e440f0bc20f1a401f4aff0f0a4fff0af18ffacfffffff4f4ef40f0a6",
  "0ff0a506ffaf2g12/6ffe6f1ffbf1ffffff4f5564ff99880f11824f55443f73ff0ff10f0f11f1ffffff2f3",
  "3224f554f0f1920ff33226f33f3g12/0f110g13/0ff22f0ff2006ff6e62fff221ff2ff1ff20f0ff2f10ff2",
  "402ff222ffffff0ffa20fffa8fffffff0ff2f2ffffff1ff20g13/0f10220f00038f888a1f10021f40ff0f0",
  "0ffff00f34ff4463f33334f54471f0822ff00f26f22f2g12/1f001f1fff13ffffff1f5ff1ff50000f40820",
  "f5f019fc8fffff88fff50f10ff0402f6f224ff4f40f4920ff40006f62f2ff4002ffffff0f400f1ff911fff",
  "fff5f55751f1f111f1f931f1f111f51ff1f111fff11f15ff5553f33335f55553f3b33ff1111ffffff9f999",
  "bffffffff111f9ff999ffffffaf7263g12/8f5041bf62ff9ff04f8f40f18fff51afeaefcf44f5affafbfff",
  "0f1ef6ff38f4043ffffff9f5f5f9ff951ffffff0ff0600f00401f1fd30f1f401f40ffffffff0f00f11ff04",
  "02ff262ffffff0f0870ff00406f23f20f0042g12/9ff9d9ffffff5f55755f55551ff1935f5555ff51ff1f1",
  "11f3f33f3fff3733f3333g14/11117f33f3fff113ffffff1f111f1ff911g114/0f10200f00008f898a0f10",
  "001f40ff0f000f1f11f10ff0402f22224f44442ffa22g12/0f0002ffffff1f001f1ff911ffffff0f10342f",
  "2f360f00960f10141f40ff2f223f0f00f50ff0543f3f374f44540f083fff00146f22ff2f3236ffffff1f11",
  "1f1fff15g10/2aff444cff048aff1408ffccffff040g15/37ffff444cff0c28ff0408ff26faff666ffffff",
  "fff051ffffd5dffffff5f5775ffffff3f33b31f131f1f53ff1f131f1f13f11ff3517f777fffffff1f1bf1f",
  "f13f1ffffff3f3333ffffff1f131f1ffb11ffffffff1020ff0000ff0082ff10f0ff44ffff00ffff00f1fff",
  "f40ff2222ffccdcff0821ff0010ffaafaff0002ffffffff000ffff911ffffff8fd8a8ffffff8fc88a8fd88",
  "f9fd8ff8fcf8f8fc8f98ff8f8afefafefeeee8fc8a8ffc888ffeaff8fd88affffff8ff8ffbffbbbfffffff",
  "f1020ff8f88ff0082ff1001ff40ffff00ffff00f1ffffffff2222ff6f66ff08f0ffffffffaafaff0002fff",
  "fffff222ffff911ffffff8ffff18fff80ffff828fff809fffff9fff8f8ffff1afffe2bffff3efffe6afffa",
  "2ffffc4effff6affff2ffffff8fff8f9fff91"]

/-- Packed bitset 68 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask68 : Nat := sunMask% [
  "g16/afffffeeffffbbg10/eg17/eeffffeeffffafffffbffffffaffffeg35/bg11/bg27/bg17/bfbfffbg1",
  "9/bg130/eg16/efffffffeg11/eg11/efffeaag10/effffbfeg35/bfffffaafffbg11/beg10/beffffeaaf",
  "ffffefffaeg10/afaffffeg11/bg28/eeefffbffffeffffffaefffeffffffaeaffeaeg10/bg16/eg12/bef",
  "fffbg17/eafffffaffffebfffeffffffeg11/eefffefafffffffffeabfffbbg22/efeffffbbg15/bafffff",
  "afag15/eg11/afaffbafffffffeg14/befag15/bfffffbfbg123/aafffffbffffabbg21/bg17/aaffffbbb",
  "fffafbg159/eg12/eg11/eeg29/effffeg35/efffafeafffeffffefffffafefffeffffffaeg12/efffafff",
  "ffbfbfffbfbg16/effffbg125/bbg11/bbfffffffffbg19/afffffffffefffffbg23/bbg21/bbffffeefef",
  "ffaffffefffffaaffffeffffffeffffbbfbffffffffeaffffbbfffffbfbg14/abfffffffbg124/bg11/bff",
  "fffffffbbg28/bfbg15/bg11/bbffffffbg45/eg13/eg21/eg41/abeg15/eg18/aeefffaeeg20/abfeffaf",
  "eg16/bg23/bfbg15/bg11/bfbfffffbg15/bfffffbg17/bg130/eeefffefeefffeffffeg23/eeeefffffef",
  "fffeg15/efefffffffffeg137/bfbg15/bg41/bffbg14/bfbg27/bbbg15/bbg28/bg17/bg18/bbg136/abg",
  "11/efffeg17/efefffeeafffffffffeeg23/bg16/afaffffbbbfffaffffefffffaag16/eeeg10/ag10/aef",
  "fffafefffffffffabaffffbbbg108/"]

/-- Packed bitset 69 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask69 : Nat := sunMask% [
  "g16/eg12/bg10/eg17/eeffffeeg10/bg262/eg16/efffffffeg23/efffeeg11/eg48/abfffbg11/beg17/",
  "aefffffeg15/afeffffeg11/bg34/bffffeg18/affffeag11/bg16/eg18/bg17/eefffffeffffeg11/eg11",
  "/effffefafffffffffeaffffbg23/efeffffbbg16/afffffafbg15/eg11/ag29/eg25/bg124/efffffbfff",
  "fffbg21/bg17/bffffffbbfffafbg172/eg42/effffeg39/bffffffeg10/afeg10/eg29/bg18/effffbg12",
  "5/bg13/bfffffffffbg19/efffffffffeg30/bg262/bg28/bg29/bfffffffbg59/eg81/eg26/eg23/effeg",
  "475/bg105/bg47/bg187/eg40/eg23/bg18/effffffbfffag41/bg11/effffffefffffffffbfaffffbbbg1",
  "08/"]

/-- Packed bitset 70 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask70 : Nat := sunMask% [
  "g29/bg28/eeffffeeg10/bg11/eg250/eg16/efffffffeg11/eg11/efffeg12/effffbfeg35/bg10/bg11/",
  "beg11/efffffag22/affffffeg11/bg28/eg17/effffeffffffeffffefeg27/eg13/eg22/eag10/effffef",
  "fffffeg18/bfffffffffeag30/efffffbg16/bfffffbfbg33/bg22/bffbg15/bfffffbfbg123/eg13/bg39",
  "/efffffffbg221/effffeg35/efffeffbfffeg16/effffffaeg28/bg18/effffbg125/bbg12/bfffffffff",
  "bg19/afffffffffeg29/bbg27/eefffffeffffefffffaeffffeffffffeffffbg12/effffbg23/bg155/bbg",
  "46/bg11/bbg88/eg41/eg17/eg18/eefffffeeg23/effefeg42/bg27/bfffffffbg21/bg17/bg352/bg59/",
  "bffbg14/bfbg27/bbg46/bg17/bg18/bbg136/ag16/eg17/efffffeeg35/bg18/affffffbffffffffeffff",
  "fag17/efeg21/eg17/bfafffffbbg108/"]

/-- Packed bitset 71 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask71 : Nat := sunMask% [
  "g16/afffffeefffffbg10/eg17/eeffffeeg98/bg17/bfbg154/eg16/efffffffeg11/eg11/efffeag11/e",
  "g42/bfffffabfffbg11/beg10/befffffaefffffeg15/afeffffeg11/bg58/efeffeeg28/eg36/eafffffa",
  "ffffeg11/eg11/eefffefafffffffffeaffffbbg24/efffffbg15/bbfffffbfbg75/bfffffbfbg123/eag1",
  "2/bg39/effffffbffffefbg159/eg25/eg29/effffeg35/efffafeffffeffffeg18/aeg28/bg18/effffbg",
  "125/bbg12/bfffffffffbg19/afffffffffefffffbg23/bbg27/eefffffeffffeg18/effffbg11/eeg28/b",
  "g156/bg28/bg29/bbg66/eg63/efeg15/eg19/eeffffeeg23/effefeg42/bg27/bfbfffffbg15/bg23/bg1",
  "30/eeefffefeeffffffffeg23/efeefffffeg172/bg105/bbbg45/bg36/bbg149/eg64/bg16/afaffffffb",
  "ffffffffeg23/efeg29/efffffffffbfafffffbbg108/"]

/-- Packed bitset 72 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask72 : Nat := sunMask% [
  "g16/eg12/bg28/eeffffeeffffbfffffbg262/eg16/efffffffeg11/eg11/efffefag10/effffffeg46/bg",
  "11/beg11/efffffag22/affffffeg11/bg28/efefffbffffeffffffaffffeffffffaffffeag11/bg16/eg1",
  "8/bg17/eeg10/effffeffffffeg11/eefffefafffffffffeabg27/efefffffbg16/afffffafag15/eg11/a",
  "g13/eg15/efag15/bfffffffbg124/eg10/efbg39/eafffffbbg178/eg42/effffeg35/eg10/eg10/bfeg1",
  "0/eeg12/efffag11/bfbg16/effffbg125/bg13/bfffffffffbg19/efffffffffeg29/bbg22/bg11/affff",
  "efffffaaffffeffffffeffffbbg11/ag11/bfbg14/abfffffffbg147/bg46/bg11/bg149/eg26/eg23/eff",
  "ag102/bg17/bg352/bg77/bg29/bg47/bg17/bg156/ag34/eg18/eg23/bg25/bfffbg71/bbffffbbbg108/"]

/-- Packed bitset 73 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask73 : Nat := sunMask% [
  "ffffffff7ffeg15/bffff72fffffe7g16/77eff7f7fff7affffff3eff72feffffbg11/bg231/7ffffff7g1",
  "0/bbffffe2g11/7g11/bffff7fffffabg11/affffbfbg10/bg20/3fffff3fffffbffb7fffffffeg11/efff",
  "7f2fff3fefffff6ffffffffe7ffffaffag11/bfffbg16/eg11/eg11/eg10/effffffeffffeg12/eg28/eg1",
  "5/3fba3e3ff3g10/bfff3f62ff7ff6fffff7ffffffff2f2f3effffff7f6affff3fffffffffafff3eg27/b3",
  "f6f3bff7ffbfeg12/ef7f7fefffffffff7e7ffb3effffffff3g11/bffeff3f3g10/bbffffbg116/7ffffff",
  "f2fff3fffffbf3fffbfefffffffff7fefff3ffefe7f3fffffffff6f2effff2effff6fffff2ffeffffffffa",
  "fffbg14/efeaffbfeg18/efffffefeg17/eg11/aefeffffffbfbfbg16/bffffffff6ffffeffffff7ffffff",
  "ff77f7fffffefffff6fffffeffffefff7g25/eg12/eg17/effeffefefffbfebffbf7fffbf7g11/efffaffa",
  "g10/7g11/6e7ffffag14/efffffbffbg122/7ff3fffff6feffffff7fffff7ffe7f6ff7fffff27eeff37eff",
  "ffff7ffeffffffbfffffffeffffefffffffffbbg13/bfffbfffebffbfeaffbffbff7feeff7f7eg11/e7f3f",
  "fbbf7fff7f7ffeffff6effff6ag17/bbfbg26/ag11/bg14/effaffeg11/effbg29/bfffffbffffffff7f7f",
  "ff3fffff3f3fffbfffff3f73ffff7fffffffff7ff7ffbfbbff7ff7ff7f7g15/bfbg11/bbg17/e7g15/77ff",
  "ffe3fffff67fffe7ffffff7fffebffff6g17/6g24/bffffffff3ffffe2faffeffffffbfbfffbfe2g10/e7f",
  "ffffefeaffbfeffffff7fbbffffaffeffe7feafag29/7fffff7fffbff7fffff7ffff77g10/77fffffbffff",
  "fbbg15/7ffffff3g17/bbg121/3fbb3fbfbbffbfbbffffbb7f3ff3ffffffff7f7fffffffff3fff3fffffff",
  "7ffbg14/bg29/7fffff3fbfffbfb3ffffb3ff3ffbff7ff7ff7ff7ff7fffff3fbfbffff7ff7fbbffffffbff",
  "fb3ffbfbfffffffffbffbffffffbg15/77g10/bg47/3f7fff37g16/bfbg13/7f7f7fffffffbf33ffbf3b7f",
  "7ff7ff7f77ffff77ffbff3g14/7f3g15/bfbfbg13/bg119/effeffffffffbfeag11/bffefffffefefffaff",
  "effffffffefefffffeeg14/ag11/affbffbffbbg15/effefffffeffff7fffeg23/ef3effef7fffag11/eff",
  "eg14/afbfffffbfffffffag17/bfffffbg17/afffffbg11/eg29/ag11/"]

/-- Packed bitset 74 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask74 : Nat := sunMask% [
  "g11/eg28/7g18/eg16/3ffff7feg248/7ffffff7g46/7fffffag12/affffbg49/7g23/7fffffbg17/7g23/",
  "bg28/eg22/effffffeffffeg59/bf3g21/6eg24/bfffffffff6affff3g13/7g33/7bfffffbg35/bg22/bff",
  "fff3g12/bg167/efeg15/efffffeg43/efffbg28/eg29/befeg27/bg29/77g24/eg29/eg44/ebffff7ffff",
  "f7g11/effffffag22/6e7ffffag23/bg125/3g29/7g11/bfefffffffffeffffffbg12/efffffffffbbg17/",
  "bfffebffffeefffffbffffeefffffeg17/bbg10/effff6efffffbg17/bg29/ag29/ag47/bfffffbg10/7g4",
  "8/bg10/7g17/bg11/bg19/7g15/77fffff7g10/e7g10/ebffff6g17/6g24/bg13/effeg17/eeg10/efffff",
  "fefefffffeg23/effeg42/7fffff7fffff7g11/7g11/bg23/3g17/bg149/7g95/3fffff7g11/7g18/bffff",
  "7g12/bffff3g17/bffffffbg75/7fffff37g16/bfbg15/7g12/3g17/7ffff77fffff3g16/3g17/bg173/ef",
  "fffffeg10/effffffeg29/bfffffbg25/effffffffeg23/efbfffffffffag11/eg17/bfbfffffbg109/"]

/-- Packed bitset 75 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask75 : Nat := sunMask% [
  "g33/6fffffe7g316/7g86/7fffff7fffffffff7g47/7g40/eg107/e7f7g17/7ff6ff7ffffffff7g42/7eg2",
  "8/7fefffff7ffffeg12/efff7feg262/eg27/efeeffffeg24/eg92/77g85/efffffeg224/eg17/eg12/7g3",
  "6/eg39/eg11/efffffeg311/7fffff7fffff67ffff7ffffff7g385/7fff7g19/7ff7ffffffff7g92/7ffff",
  "ffff7ff7ff7g20/7g120/7g37/7fff7g17/7f7ff7ff7ff7g212/eg23/eg23/eg51/7g85/eg101/"]

/-- Packed bitset 76 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask76 : Nat := sunMask% [
  "g33/7fffffe7g59/bg311/bg43/bfff7g47/7fffffffbg11/bg125/7fffbg19/3ff2ff7ffffffff7g23/bg",
  "14/bfff3g29/3g29/7g47/3g10/bbg145/bg11/7g76/efffffeg24/eg45/bg46/77g54/eg30/eg23/bg17/",
  "bffbg44/eg140/eg17/eg11/bg24/bg12/eg10/bg17/bg10/efffffbfffffeg66/bg145/3ff3g14/7ff7ff",
  "ffffff7g38/bg18/7g16/7fffff3fffff67ffff7ffffff7g263/bg145/3ff3ffffffff7g26/bg14/bg44/7",
  "fffff7fffffbff7ff7ff7ff7g17/7g12/bfffffffbg11/bffbffffffbg101/bg13/7g14/7ffffffff7ff7f",
  "f7ff7fffff7ffbffbg32/bfffbg160/bffeg23/eg23/ag11/affbffffffbg18/eg82/bfffffbfffffffeg1",
  "7/bfffffbg17/bg59/"]

/-- Packed bitset 77 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask77 : Nat := sunMask% [
  "g11/eg28/7g18/effff7g18/eg255/7g120/7g47/7g52/eg95/e7g22/eg54/7g42/eg35/eg23/eg249/efe",
  "fffffeg117/77g54/eg279/e7g48/eg39/eg11/efffffeg12/7g11/7g64/eg203/eg17/7fffff7g11/7g95",
  "/6g11/7g89/7fffff7g11/7g305/7g11/7g23/7g191/7g312/7g35/7g151/"]

/-- Packed bitset 78 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask78 : Nat := sunMask% [
  "g10/7afffeaafffeeebfffbbfff7ff7ff67f3ffffb3ff7ffffffeeffffee3ffefffff6fa7ff6fabfffebg1",
  "0/ag19/7fffbfffffff7f7f3fff7fff7f7f7f7f7fff7fff7g35/7g11/bg121/3f3fbf7f76g14/3fefff7ff",
  "fef3fafffbffbeg11/efff2bffffffff7ffaffbf3feg13/7g17/7ff73fffffaa3ffb7g11/efffffff3ff36",
  "fbfffaafffffe3ffffffff62a7ff2fabfffeaffffffbfffbg18/efffffffffeeeg15/eefffeffffffffeff",
  "efeg27/effefffffffffeeg13/7f3fbb7f3e2bffffabffbbbb3f6aff7ffeg12/6fbfafabffefef3f2afbff",
  "3efbfffbfbbfff6bfffffffffeef7fff3bffffffff3f3b7f3f3bffffbbg14/7f7fffbfffffff7fffbbbbg2",
  "3/bff3f7bffffffffbbbf7ffffbg114/7ffffbfffefffffffbffffff3g16/b3ffffefffffbffffff7ffefb",
  "fffefeg11/ag12/7g20/efbffafabffffffffefffffffefbfabfbbfffebbfbbbbffefefbfbfffffbeabffa",
  "ffbbfbffbffffffbffbfffffffbg11/eg10/ef7ff7ff7ffeffffffff7ff6fffffffeg21/6ff7ff6feffffe",
  "g10/eef7g13/7ffbff7f6fffefebff7fffff6ag10/eafffffbeg21/6ffbfffbfbg15/eeg13/7g15/ee7ff7",
  "ff3ff3ff7fff6fbfbffbffffffbfbbabffffff7fffffffbf2b7fb3fbg12/bfbbeg13/3fff3f7ffe2afffee",
  "effffff3ffeff7fffff3ffefb3ffbffbfffeaffffff3ffefeffffafffffffbffffaffffffbffbbg13/3f3f",
  "3fffffffffaeaf3fb73f3fe6ff7f77ffffaeffffffffbfffbfffffef3f2efffff7g20/bfbfbg123/7fff7f",
  "bfffffbfff3fbfffbffbffff77ffff3bff7ff7ffbffbffffffff7f7g15/bfbg11/bbg34/777bfff3fffff6",
  "ffffe6fbffff7fffebg11/afbfffefbff7fffffff6bg16/7bffffff7ffffe7feffeffffff7fff7fffeefff",
  "fffff7feeff7fff6effffeeffffff7g11/7feffeffef6eg24/7f7f7f7f777fffffbbffffffff77ffffffff",
  "3f33fbfffbfbffbfbbg14/373fffbbg14/bfbbffffff3bg120/7fa62affafaafff73f3fe6ffffffffbfbff",
  "b3ff7fabfafaafffffe3ffefag12/bfefeaffffffbfbebg13/3f7fbf7f6fbfffefbf3f73bfff67ff7f77ff",
  "3ff3ff7ff7ffffffbfffffff3f7fffffe7bf7f6bffbf7fffffffffbffbff7fffbg15/777fffffbfffbg11/",
  "777g15/bg17/77ffff37fbff7f7fffffffffbfbfffff7fffffff7f7g11/bfbbffffff7f77ff7f77ffff33f",
  "bbff7fbg12/3f3ffbg12/bfbffbg12/7fffbg129/eeabffffffbffbffffffefbfeafbffffffffefafffefe",
  "fffeeg14/bffffbffffffbffag16/3fbeffafaaffffaaff7fffff6fffff7fffffaffbffffffffefaffffff",
  "fff2ffaffffffffaffag14/bfafffff3g109/"]

/-- Packed bitset 79 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask79 : Nat := sunMask% [
  "g16/afffffeffffffbg17/bg10/efffffeg18/bg124/bg147/efffffffeg10/beg15/ebg11/ag42/bfffff",
  "affffbg12/eg10/befffffeg22/affffffeg11/bg28/eeeg29/effffeg27/eg13/eg22/eafffffag16/eg1",
  "2/efffffefffffffffaaffffbg25/efffffbg15/bffffffffbg75/bfffffffbg123/eg31/bg21/eg53/eff",
  "ffefbbg21/bfbg14/efffffbfffffbfffffeg18/bg41/eg19/eg70/efffefefffffffffeeg11/bfffffbeg",
  "28/bg18/eg54/bg28/bffffbfbg39/ebg30/bg11/efffffffffeg30/bg27/eeg10/eeg34/eeg191/bg53/b",
  "g130/eg17/eeg24/eeg20/effeffefeg41/bbg21/bfbfffbfbg20/bfbfffbbg17/bg130/eeefffefeeffff",
  "ffffeeg24/eefffffefffffeg14/efeg149/bg105/bfbg22/bfbfffffbg14/bffbg34/bg131/bbg16/eg17",
  "/efffefefffeeg60/bbffffffffeg14/bg10/efffffffffaffaffffffffaffag16/afffffbg109/"]

/-- Packed bitset 80 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask80 : Nat := sunMask% [
  "g10/7bfffffffffefffffffbfff7fffffe7g28/efffffffbfff6fbfffffbg10/bg238/7g35/bg17/bg11/a",
  "g38/7fffffffffbfbfff7g19/bfff7g23/3fffffffbg11/bfffbg46/eg74/7fffbf7ffeffffffbfffffff3",
  "ffaff7ffeg29/ag14/bg33/3bfffffbg22/7g11/7g30/bg15/bbffffffbg114/7ffffffffeg14/bg17/3g2",
  "0/efffffffeg45/efbffffbg53/bg12/bg17/bg11/eg15/7fffffeffffffff7g110/efffffbg29/bg32/7g",
  "20/7g48/bbg42/7ffffffffeffffffff7fffff7fffff7ffffffffbfffffffefffffffffefeffffbg12/ag1",
  "0/bg13/bfff3g10/ebfffffffbffeff7ffffffffeg23/eg30/bg127/7g20/bg14/7ff7g47/bg35/7fbfff3",
  "fffff6fffff6ffffff7g35/7bg24/7ffffe7ffffeg10/7ffffeg11/eff7fff7ffffffeg23/effff7eg40/b",
  "g73/bg131/7ff7fbffffbfffffff3ff7g37/bg12/bffffbg24/3fffff7fffffffffbffff3fffff7ff7ff7f",
  "f7ff7ff7g27/bfffffffbg11/bffbffffffbg23/bg58/7fbg16/bg13/7g23/7ff7ff7ff7fffff7g25/bg12",
  "/bffffbg156/bffbg50/bg11/bffbg25/ag53/eg11/ag132/"]

/-- Packed bitset 81 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask81 : Nat := sunMask% [
  "g36/7fff7f7g77/7g11/7fff7fff7fff7f7f7f7fffff7fff7g175/7f7g15/7feg18/bg16/7bg11/affffbg",
  "15/7g17/7fff3fffffbf7fff7g19/7fff7g12/eg10/3afffffbg16/bg60/eg32/eg12/eg20/7f3e3fffffb",
  "g16/eg22/efffffaaffff3effffffffbg17/7g19/bg23/7g44/bg15/bff7ffffbg123/eg14/bg16/bg21/e",
  "fffffefeg162/7ff7fffffeffffffff7ff6fffffffeg21/7g23/eff7g37/6g12/ag35/bg50/7ff7fffffbf",
  "f7fff7ffffffbg29/bfff3fbg36/7fff3g13/3ffeff7fffff3ffffb7ffbg17/eg14/bg11/bfffbg29/bfff",
  "f77fbfe6ff7f77fffffeg22/6efffff7g20/bfffbg127/7fbfffffffff7ffffffffbg14/7g37/bg12/bg35",
  "/77g10/7fffff7ffffff7g27/7fffffff7g31/7fefffffffff7fffffffeeg11/eg13/eg20/effeffef7g31",
  "/7f7fffffffbfffffffff7fffffffff3g31/3f3fffbg15/bfffffffff7g123/ef7g15/eg15/7g10/efffff",
  "efffffeg14/eg33/7g11/7ff7ffff6fff7ff7ffffffff7ff7g16/7fffffe7ffff6fffff7g15/7g19/7ffff",
  "fffbg15/77g34/77fffff7ffff7g41/bfbfffffff7ff7g11/3fbfffffbg14/bffbg12/bfbg19/bg131/bff",
  "fffffbffbg11/eg16/eg21/bg11/bffag40/eg14/bg20/2ffaffffffffaffag22/7g109/"]

/-- Packed bitset 82 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask82 : Nat := sunMask% [
  "g29/bg10/7g18/efffffeg17/ag254/76g16/eg35/6bg11/effffbg37/3fffffbfffff7g23/7fffffbg41/",
  "bg28/eg17/effffeg11/eg29/eg36/e3bffffbbfffffbff6efffffeg16/efbbffffffffeaffff3ffbg28/3",
  "bg14/3ffbfffffbg33/bfbg23/bff3g12/bfffffffbg123/eg37/eg15/efffffeg47/efbffafbbg20/efff",
  "fffffbffffffffeg11/befbg29/bg27/7g25/eg21/7fffffffeg38/7f7fffeffbffffffff6g11/effffffb",
  "g22/6ffffffbg150/3g42/afffffffffeg29/bbg27/eeg10/eeg10/eg23/6eg28/bg174/bg10/7g17/bg11",
  "/bbg35/77bfff7g10/e7g10/ebg19/bff7g41/eg13/7fffeeg10/effffffffefffffeg20/effeffef7g42/",
  "bffffffff77g10/77fffffbfbfffffbg14/77fffffbg17/bg131/77g16/7g88/7fbfffffbffff7ffff7fff",
  "fff7fffff7g12/bfffffffff7ffffff7bffffbffff7g12/bffffffbg15/7fffffffbg51/77ffff37fbg14/",
  "bfbg27/bfbbg15/7fffff7fffff7fbg14/bg17/bg173/eg11/efffffefffffeeg52/efbbg14/eg23/efbff",
  "fffffff2g11/eg17/bfbfffff3g109/"]

/-- Packed bitset 83 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask83 : Nat := sunMask% [
  "ffffffff7ffbg15/bfbfffffffffb3g18/eff7f7fff7b3fffffffff73fefffffbg242/77ffff77g24/bg21",
  "/7fffffafbfffeebffffbffffbg37/3g10/b7g10/bbg11/7ffffebg11/7ffffe7ffffbffffff7g11/3g28/",
  "efffffaffffeeg10/effffffaffffeag11/bffffeg11/eg11/effffffbg10/bb3fffff3g10/effffeeffff",
  "eeg18/bfffffffff6a3g17/7fffffffff6fffffffbg10/bfbff7bfbfffafafffffffffefffffeg11/afaff",
  "fefeg14/befeffbffaff3ffafffffffffbfffffffbg135/efbfffeg17/efefffffafffffffffefffffefbf",
  "ffffbfffffbg17/bg15/bfbffeafbg15/bffffeffffffafag20/befag27/bfbfffffffff77g16/77g24/eg",
  "21/7fffffffeg15/77g15/7fffff7f7fffffffff7e7fff7effffbf7g10/ag10/7fffff3b7ffffe7efffbfa",
  "g16/7ffffbg125/33g12/bfffffffffa3g16/bfafffffffffeffffffbg12/afffffffff33g15/bffbff6bf",
  "bffeefefffaffff6effffaag11/efeffbbfbfffffffffaffff2efaffebfbg14/abfffffffbg15/7g29/7ff",
  "fff7g23/7g23/7g16/7ffffffffbg11/bffffffffbbg17/bfbff7fffff7g17/bffbffffffff37fffffffbf",
  "ffffffff77g15/77fbfff6g10/77g10/eaffff6g17/6ffbfffffbg15/bg11/3ffff63g10/7fffff66g10/e",
  "7fffffafefffafeffffffff3bg13/eff2g36/7fffff7fbfff7fffff7g11/7fffff7fbfffffbg21/3fbg15/",
  "3g232/777fff7f3fffffffff777g10/33fff77ffffff7fffbfbfff777fff3b3fff37bfffb3ffff3f7fffff",
  "ffff337fffffbg22/7g40/777fffff7fff7fffff37fbg14/373g15/77g10/73fbfffbg11/bffff77fffff3",
  "g16/3g17/bffbffffffff333g124/bbbg15/ag10/efffffeg17/eg26/bfffffffffbfffffbg18/bbffffff",
  "ff7f7fff7fffffbg19/bbffffffff3g29/3f3fffffbbg40/bg29/bg37/"]

/-- Packed bitset 84 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask84 : Nat := sunMask% [
  "g11/bg17/bg29/eg10/bg321/efbfffffbg58/bg11/bg18/bg22/bg18/bg34/bffffeg11/eg11/ebg11/bg",
  "35/bg29/effffeffffffeg18/bfffffffffeabg35/bg10/bfbfffbfbfffafag15/eg43/ag15/bfffffffbg",
  "135/efbg39/efffffffbfffffbg23/bg191/eg93/bg11/bfag21/bg125/bg13/bfffffffffbg19/effffff",
  "fffeg29/bbg22/bfbfffffffffaffffefffffaag16/bbg11/affffbffbfffbfbg14/abfffffffbg147/bg5",
  "8/bg65/eg60/bfffffbg16/eg24/ag131/bfbg15/bg415/bg14/bfbg233/bbg15/ag34/eg42/bg19/bg82/",
  "bfffffbbg108/"]

/-- Packed bitset 85 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask85 : Nat := sunMask% [
  "g40/7g18/effff7g18/eg255/7g120/7g23/7g22/e7g11/7g40/efffffefffffeg17/eg66/7g16/efffffe",
  "g35/eg18/7g40/efefffffffffefffffeg11/efefffffeg23/efffffeg153/eg23/efefffffefffffffffe",
  "fffffeg53/eg53/efeg39/77g16/77g24/eg29/eg15/77g84/efffffeg147/7g23/e7g28/eg19/eg45/eff",
  "fffefffffeg29/efffffeg239/7g17/7g17/7fffff7g11/7g71/7g35/7fffffeg389/77g16/77g10/77g22",
  "/77g34/77g106/77g16/7g11/7g221/eg108/7g71/7g115/"]

/-- Packed bitset 86 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask86 : Nat := sunMask% [
  "g11/bg17/bg10/7g18/effff7g18/efffffbg249/7g119/b7g10/bg12/7fffffbg16/efffffbg18/3g28/e",
  "fffffbg23/afffffbg11/bg35/bg12/7g16/efffffefffffeg18/bg10/ag18/7g17/bg10/bfbfffbfbfffb",
  "fbg27/bg31/bfffffbfffffffffbfffffffbg135/efbg21/efefffffefffffffffefffffefbg45/bfbfffa",
  "fbg15/bg11/afag21/efag27/bfbfffffffff77g16/77g24/eg21/7fffffffeg15/77g34/efffffeffffff",
  "7g10/ag17/bfffffe7ffffbfbg16/7ffffbg125/3g13/bfffffffffbg17/bfafffffffffeffffffbg12/af",
  "ffffffffbbg22/bg11/afffffefffffag11/efffffbg11/afffffefffffbg17/bg53/7fffff7g23/7g23/7",
  "g47/bg17/bg41/7g18/7g16/7fbfff7g11/7g11/bg25/bfffffbg15/bg11/3fffff3g17/6g11/7fffffefe",
  "fffbfefffffffffbg13/eg39/7fffffffbfff7fffff7g11/7fffff7fbfffffbg21/3fbg15/3g233/7g17/7",
  "g11/3fffff7g12/bffff7g11/7bffffbg17/3ffffffbg64/77g16/7fbg15/73g16/7g11/bfbg21/7fffff7",
  "g37/bg153/ag61/bfffffffffbfffffbg19/bg10/7g29/bg41/3fffffbbg108/"]

/-- Packed bitset 87 in the quad geo3r02pos x certificate. -/
noncomputable def certificateQuadGeo3R02PosXMask87 : Nat := sunMask% [
  "g40/7g23/7g274/7g59/eg60/7g23/7ffffeg12/7ffffeg12/7g137/7g58/e7g17/7g40/efeg15/eg37/ef",
  "ffffefffffeg153/eg41/efffffeg53/eg53/efeg39/77g16/77g54/eg15/7g85/efffffeg147/7g23/e7g",
  "28/eg19/efffffffff77g34/eg11/eg29/efffffefeg45/7g191/7g18/7g22/7g11/7g71/7g431/77g16/7",
  "7g10/77g11/7g10/77fffff7g10/7g17/7g71/77g16/7g17/77g16/7g11/7g23/7g53/77g142/eg108/7g7",
  "1/7g115/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R02PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R02PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R02PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R02PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R02PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R02PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R02PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R02PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R02PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R02PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R02PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R02PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R02PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R02PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R02PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R02PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R02PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R02PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R02PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R02PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R02PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R02PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R02PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R02PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R02PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R02PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R02PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R02PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R02PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R02PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R02PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R02PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R02PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R02PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R02PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R02PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R02PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R02PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R02PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R02PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R02PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R02PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R02PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R02PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R02PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R02PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R02PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R02PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R02PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R02PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R02PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R02PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R02PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R02PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R02PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R02PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R02PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R02PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R02PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R02PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R02PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R02PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R02PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R02PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R02PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R02PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R02PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R02PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R02PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R02PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R02PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R02PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R02PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R02PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R02PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R02PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R02PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R02PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R02PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R02PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R02PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R02PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R02PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R02PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R02PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R02PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R02PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R02PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [204283, 25306, 20101, 58964, 69955, 84762, 154029, 38709, 198478, 107448, 70009, 147, 8243,
    25384, 349, 20270, 230854, 31673, 118671, 76704, 31740, 8390, 27380, 150797, 212482, 92304,
    70260, 240402, 20504, 49480, 59168, 214126, 95177, 20956, 8553, 82263, 59195, 74592, 115895,
    183642, 85282, 92380, 231925, 74734, 59515, 95870, 240058, 217116, 33463, 165430, 70791,
    207302, 59552, 25713, 36569, 224143, 59821, 129819, 49982, 47211, 145520, 100340, 59622,
    151227, 145614, 47293, 96193, 8934, 70806, 32794, 168070, 52906, 230406, 60419, 137776, 52221,
    50905, 75930, 26113, 59916, 39625, 1098, 76811, 52199, 9656, 28969, 27678, 52938, 9367,
    168356, 103089, 165683, 168795, 237481, 60076, 26380, 9442, 128990, 50025, 47229, 47340,
    52477, 48569, 85456, 96008, 70486, 82919, 27403, 3088, 32812, 829, 154786, 116225, 110386,
    131117, 21547, 168042, 28693, 33209, 165473, 70633, 1429, 166086, 20854, 30008, 232067, 35647,
    102412, 60816, 145698, 274197, 179062, 34006, 168934, 33787, 39988, 205783, 21755, 26491,
    85747, 241897, 54364, 216327, 46046, 189216, 76265, 259574, 22446, 48834, 10229, 50147,
    166145, 181998, 143117, 169518, 218747, 21824, 124076, 80857, 203425, 79885, 53389, 50077,
    196411, 198052, 71290, 232031, 94514, 1844, 110777, 72640, 146864, 22399, 152101, 232054,
    265377, 34051, 71469, 122522, 136756, 49602, 61134, 123163, 229565, 175305, 154977, 23216,
    230907, 36914, 146304, 252260, 219603, 218122, 169569, 237092, 137316, 37422, 168486, 232147,
    12191, 100919, 194256, 232463, 236087, 4082, 229439, 77661, 232161, 175567, 129734, 186113,
    131730, 146432, 111871, 37706, 232297, 93252, 124542, 112562, 206715, 151360, 71781, 74897,
    10086, 194156, 91265, 12993, 239401, 21798, 252221, 146014, 2083, 213659, 224541, 168955,
    128410, 229514, 22377, 281582, 47460, 30149, 146905, 53593, 111239, 179079, 172314, 71960,
    79393, 33555, 221741, 72686, 214296, 274118, 11864, 208446, 13111, 229358, 54703, 163415,
    136788, 54765, 232220, 118762, 53754, 124643, 232234, 158553, 230836, 109592, 2527, 117114,
    112240, 96452, 86899, 204802, 3669, 62204, 112286, 107794, 232389, 158286, 13293, 23483,
    41400, 101741, 93742, 63307, 236951, 47493, 111594, 117241, 23512, 111066, 96529, 103002,
    87034, 83752, 257172, 62417, 4159, 62521, 62545, 79294, 117334, 33917, 232499, 175709, 111194,
    143087, 112417, 248744, 97513, 46454, 151738, 86723, 112550, 61789, 138383, 259488, 224227,
    72533, 281597, 206397, 197062, 51204, 95318, 199211, 45898, 180434, 86853, 230748, 78017,
    205076, 137946, 181000, 63131, 11450, 230486, 13218, 231296, 116638, 53838, 117146, 37022,
    30384, 53899, 83694, 29848, 230710, 72115, 105136, 48137, 131883, 48647, 93708, 248161,
    188367, 224784, 112358, 4195, 152361, 96630, 185953, 5055, 281613, 105350, 105394, 93784,
    74889, 223609, 281617, 119176, 41384, 224832, 229449, 281640, 155311, 46400, 62748, 143678,
    257011, 81254, 237310, 164090, 208782, 237919, 266778, 271325, 281663, 41858, 184149, 232671,
    200121, 281677, 281688, 14370, 142605, 125250, 281703, 254229, 232723, 5353, 238032, 242461,
    232736, 78372, 229653, 281713, 245178, 165571, 186423, 240846, 232815, 225498, 232816, 166927,
    232842, 65035, 281736, 254298, 159508, 258905, 274469, 145092, 257079, 268286, 225615, 232909,
    147960, 148013, 5608, 84171, 232918, 281751, 281762, 281790, 109226, 242507, 281804, 281808,
    281826, 106268, 232995, 155456, 233049, 233068, 233097, 182567, 155538, 200669]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [225813, 205384, 229715, 112819, 66176, 66198, 225926, 222260, 233322, 233343, 225953, 15493,
    244136, 281841, 233366, 73586, 66372, 242722, 122719, 265216, 281860, 281877, 281889, 233386,
    281918, 221965, 281934, 277390, 222781, 236893, 133321, 88558, 137608, 113062, 209479, 267198,
    220358, 194929, 281949, 281958, 280293, 15750, 281975, 233477, 281991, 233532, 204429, 238344,
    280862, 176961, 6688, 130081, 212677, 233561, 113363, 24402, 192301, 250596, 193396, 192346,
    233573, 198260, 180837, 187156, 170513, 226316, 67150, 245276, 155721, 282005, 282031, 282039,
    88811, 233632, 198300, 170589, 233658, 282055, 73684, 282069, 233676, 188656, 226580, 226608,
    215374, 182759, 95555, 251053, 282080, 281036, 174477, 282106, 233811, 134110, 233830, 262450,
    16728, 282113, 16747, 226740, 16760, 129237, 226799, 278680, 34738, 228686, 251186, 272961,
    118426, 184783, 282132, 282157, 57632, 183952, 282162, 128702, 233993, 17025, 234003, 275987,
    234041, 206907, 282178, 17087, 255313, 179819, 74023, 187685, 255362, 81626, 260206, 149432,
    7805, 24695, 282206, 17363, 134514, 89918, 234118, 234131, 256854, 282208, 153550, 134619,
    191143, 161842, 243398, 282226, 227165, 243431, 234197, 279914, 243445, 121943, 282251,
    117917, 115104, 282261, 18156, 184128, 282274, 58286, 282290, 282306, 234358, 234374, 183168,
    31513, 171493, 167837, 234384, 282334, 68936, 18529, 282349, 282367, 234403, 173375, 212908,
    162506, 128879, 282378, 81713, 227491, 106968, 90764, 247656, 282390, 150154, 221304, 234533,
    38605, 197878, 123398, 99638, 24984, 234605, 115441, 282407, 216861, 47556, 244558, 282417,
    171592, 282436, 282456, 282465, 210850, 234678, 244751, 234694, 212465, 234748, 282495,
    282510, 190484, 282520, 228015]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 69917, 84736, 69932, 8161, 73, 20180, 82189, 76739, 25333, 198461, 142196, 8372, 80413,
    218, 311, 118523, 228168, 79669, 470, 39458, 76772, 75868, 33277, 70401, 70326, 79237, 28449,
    51925, 92342, 492, 35204, 175152, 25442, 20757, 39389, 138154, 38763, 20871, 25415, 218104,
    188955, 76867, 60237, 236934, 70140, 20671, 282541, 59341, 28662, 198550, 184446, 104493,
    236058, 138202, 130985, 145194, 91303, 76122, 135320, 52597, 122349, 49542, 693, 235683,
    60471, 52588, 28730, 93407, 39804, 71187, 116312, 224118, 230683, 145551, 123876, 52426,
    92711, 48526, 147431, 1016, 151093, 198626, 25647, 31917, 39899, 165698, 48464, 27570, 1604,
    1561, 28621, 183694, 131286, 263180, 85787, 224478, 163553, 192727, 21342, 120272, 9305, 1407,
    1412, 52694, 110060, 52710, 52844, 50923, 1071, 234902, 143747, 33980, 21399, 46215, 208001,
    10075, 21723, 154874, 41197, 32005, 166196, 10910, 76218, 60598, 172212, 77078, 123938, 29210,
    207854, 86228, 141511, 97086, 119874, 55185, 111567, 55305, 236153, 55365, 191380, 108964,
    63347, 60105, 184084, 208110, 93045, 102353, 71073, 74818, 21139, 82462, 52492, 52621, 237030,
    102739, 9990, 10272, 198079, 248670, 142244, 154845, 235702, 26455, 77882, 124049, 235722,
    146029, 2097, 199470, 23026, 197002, 130497, 241784, 10393, 263759, 54370, 240989, 154693,
    136606, 260671, 261504, 211356, 212604, 138422, 199506, 172450, 23404, 241400, 131502, 111016,
    12034, 53734, 184849, 97139, 120547, 3722, 229288, 62227, 30363, 259596, 32077, 63259, 163926,
    129446, 197644, 29875, 12282, 117222, 163687, 236136, 26804, 62377, 55338, 63881, 103437,
    13920, 23563, 145014, 242186, 4996, 184107, 97801, 282555, 282562, 214606, 64322, 249966,
    41988, 208871, 282583, 269521, 263894, 282602, 84086, 249451, 235781, 219965, 191694, 282612,
    264086, 282624, 181188, 237339, 280694, 236298, 282651, 261972, 56155, 73512, 130047, 282659,
    282682, 125654, 135540, 220225, 118810, 233393, 236326, 271253, 282699, 259840, 282718,
    265141, 236399, 282724, 161204, 255185, 44185, 201716, 217826, 51138, 230603, 230031, 7718,
    189607]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [36304, 16, 20451, 47178, 137995, 207889, 32328, 92976, 82869, 9869, 20426, 60126, 3112, 131074,
    189325, 60013, 1035, 76007, 1582, 116094, 193441, 146069, 232014, 2494, 86475, 41281, 208501,
    2614, 96515, 78122, 147118, 13438, 152475, 220257, 125991, 176916, 282750, 157215, 114655,
    220985]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 224042, 49453, 92976, 8455, 229244, 222351, 8527, 59124, 52006, 224157, 165446, 26155,
    71673, 224199, 100650, 172176, 9182, 116094, 60529, 93558, 147443, 151879, 189325, 151509,
    163378, 2614, 34257, 33845, 2777, 282765, 223074, 13438, 4166, 282782, 276171, 42128, 282795,
    282813, 225588, 242521, 125739, 6436]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [36304, 16, 137995, 49453, 92976, 109813, 52006, 32328, 131074, 35541, 20426, 8455, 82869,
    224157, 21369, 228225, 1594, 172176, 78122, 85225, 1035, 71673, 76850, 193441, 146069, 189325,
    2494, 261609, 147118, 282823, 43094, 125991, 138099, 255234, 114501, 114655]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [35099, 47097, 25424, 74562, 20451, 206558, 25492, 47178, 207889, 192660, 8712, 222351, 35138,
    224063, 8527, 33304, 59124, 9869, 100644, 189325, 20426, 155084, 3112, 20999, 224281, 20168,
    60126, 228225, 212089, 76007, 151082, 116094, 131074, 60529, 86133, 61043, 282836, 163378,
    112100, 118715, 72000, 194063, 173987, 100841, 83595, 71541, 97217, 254077, 241981, 152475,
    236801, 254191, 14696, 133899, 251022]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 69919, 49436, 69932, 49823, 75, 58987, 25333, 141161, 27309, 49453, 76743, 136955, 28354,
    20168, 123742, 165446, 311, 224042, 80403, 75858, 492, 8431, 145170, 39462, 92342, 8731,
    189169, 8455, 207947, 207696, 198550, 9030, 95902, 245963, 33277, 123777, 175, 39475, 59439,
    204599, 184446, 52006, 157604, 28770, 8530, 218163, 25966, 9182, 188955, 272326, 229244, 442,
    71187, 21246, 71673, 74738, 48066, 49568, 79693, 222690, 9988, 79663, 91303, 50923, 123876,
    120071, 59635, 104478, 185629, 224199, 95700, 116312, 28730, 143747, 20999, 60211, 282541,
    224147, 121693, 228225, 198683, 33980, 38875, 168773, 85615, 61188, 1412, 52694, 224118,
    35942, 21155, 21386, 48526, 1553, 144444, 110202, 2002, 40443, 259296, 26155, 29506, 2097,
    77078, 207854, 80886, 112289, 62377, 55338, 1016, 1052, 52710, 116342, 96280, 198079, 21723,
    83118, 172154, 154874, 77876, 165828, 230423, 22994, 144637, 122064, 3318, 53365, 130497,
    10409, 61335, 235008, 203576, 163378, 189913, 23324, 211356, 240565, 138422, 75508, 234991,
    93671, 185920, 111567, 80920, 26804, 120573, 282782, 235595, 154185, 102462, 152589, 112620,
    100719, 60105, 102665, 59702, 93558, 72518, 21591, 76218, 151954, 136075, 237041, 197000,
    120449, 224732, 118689, 61043, 77500, 154693, 53025, 229525, 116951, 82508, 230887, 54716,
    111414, 23404, 71549, 184177, 2469, 184849, 228418, 3654, 3722, 237721, 136975, 131828, 34257,
    33845, 78074, 232412, 62299, 163926, 53905, 199278, 225020, 87015, 166579, 245472, 55304,
    46152, 12294, 282765, 223074, 248846, 105225, 81014, 63330, 13357, 2816, 242186, 112385,
    108984, 63382, 97404, 96656, 152458, 244783, 175376, 147260, 37078, 172122, 208366, 282857,
    100694, 139109, 237866, 139261, 64322, 235126, 237946, 142957, 41984, 238026, 276171, 235177,
    152825, 98252, 282877, 282893, 282900, 276596, 282795, 225588, 147997, 148031, 192953, 236703,
    98524, 236298, 282917, 65692, 98736, 282941, 282956, 229711, 56245, 228505, 214062, 197259,
    229738, 194807, 282961, 233354, 130050, 125739, 128526, 88583, 282990, 43124, 6436, 235414,
    282993, 215192, 43377, 223032, 258201, 280005, 235446, 43812, 76439, 282724, 283016, 244659,
    283032, 236405, 283041, 226837, 235498, 283065, 114190, 283080, 255185, 283097, 153384,
    119462, 44185, 138099, 44221, 201716, 220894, 235519, 220950]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35, 84736, 207105, 82189, 20180, 206558, 95475, 92332, 198461, 8527, 32433, 35204, 213929,
    79669, 218, 70401, 20671, 175152, 8372, 70326, 76772, 218104, 235683, 93407, 95976, 192771,
    60237, 147431, 39389, 52588, 180617, 116094, 135320, 25647, 165698, 76122, 91336, 110097,
    154845, 172450, 2614, 4996, 236971, 192727, 21342, 9305, 60471, 1407, 198626, 102353, 52844,
    48478, 1071, 82462, 204608, 52426, 92711, 237030, 36645, 39804, 1604, 208015, 60529, 235702,
    10910, 235722, 257673, 197565, 110578, 10393, 263759, 92760, 123902, 75345, 23059, 23354,
    199506, 241400, 219659, 167218, 120547, 229288, 97217, 12282, 27883, 163687, 185802, 236153,
    191366, 103437, 108964, 236161, 283116, 235775, 236801, 97801, 282555, 64249, 249966, 188987,
    254191, 235781, 219965, 282612, 282624, 181188, 237339, 220184, 225943, 236326, 66683, 197798,
    7718]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [84736, 207105, 106, 47095, 118940, 47590, 92328, 114, 206558, 76943, 20586, 8527, 213929,
    102546, 25532, 32433, 116003, 118187, 91147, 28386, 224063, 79669, 74618, 39689, 472, 85194,
    70731, 192771, 116094, 235540, 150900, 20356, 39379, 198770, 70682, 91502, 77158, 60169,
    71001, 224215, 180617, 198897, 228207, 154772, 151102, 70941, 224179, 32463, 265536, 95218,
    151434, 175445, 62106, 83648, 228990, 191291, 185802, 48310, 74653, 151049, 142836, 217677,
    52810, 52844, 96042, 91336, 204608, 52754, 1604, 131349, 208015, 86811, 257673, 197565,
    110578, 61309, 36215, 173755, 10393, 29225, 2286, 48789, 23059, 72624, 2452, 1878, 111016,
    97217, 199636, 34233, 240817, 86949, 11457, 276749, 221767, 163687, 2787, 124762, 97351,
    55420, 63404, 40912, 111898, 203440, 242234, 145930, 235775, 236801, 87468, 219965, 147980,
    246654, 225945, 125996, 277552, 16147, 173085, 283128, 244223]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30, 84736, 106, 82189, 47592, 102546, 92976, 8235, 198461, 36456, 95475, 35204, 472, 32433,
    136211, 28386, 116003, 9048, 235540, 39379, 130985, 218104, 156420, 168008, 70731, 74653,
    1407, 198770, 94474, 46215, 28621, 241877, 60161, 60237, 21050, 20356, 154772, 93376, 93405,
    76122, 91338, 92711, 151212, 77158, 283143, 222639, 110097, 124197, 3216, 151434, 92760,
    23059, 185802, 191366, 192727, 9305, 29426, 52588, 25647, 31917, 107489, 1604, 123801, 131349,
    208015, 96223, 257673, 95218, 36215, 11056, 241784, 120050, 79889, 4865, 204859, 259596,
    124719, 128358, 72141, 11457, 163687, 236153, 124762, 40754, 103437, 107975, 50127, 40930,
    41016, 48306, 203440, 179362, 257852, 208971, 219965, 282813, 282612, 42183, 237343, 167508,
    282651, 65456, 180712, 229855, 282718, 16147, 173110, 283167, 16199, 283181, 7556, 230603]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [35099, 35, 106, 207105, 118940, 206558, 74562, 25424, 25532, 92332, 91147, 224063, 35204,
    175152, 74618, 472, 218104, 192617, 36348, 70326, 8527, 76772, 213929, 70941, 198753, 235540,
    76729, 79669, 74653, 39389, 165698, 228207, 60471, 102353, 39689, 85440, 91502, 28909, 208015,
    22223, 198897, 37223, 75345, 110362, 142836, 1407, 25647, 52844, 52426, 25989, 131349, 235702,
    136660, 2452, 1878, 103157, 199506, 172450, 241400, 86016, 184525, 229288, 97217, 2614, 34233,
    11457, 206423, 46327, 236153, 35358, 225046, 107975, 63404, 79909, 50127, 236971, 51035,
    163970, 235775, 236801, 283185, 254191, 219965, 264032, 238134, 167508, 89257, 283203, 7556]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [3, 69919, 69901, 84736, 69932, 73, 20180, 58987, 141161, 198461, 76739, 82189, 27309, 8372,
    95475, 109813, 75868, 49453, 92976, 36456, 223960, 311, 492, 28386, 39458, 39379, 70140, 8530,
    48397, 82869, 59353, 175152, 243858, 38763, 218, 33277, 136211, 218104, 188955, 49462, 130985,
    9028, 9048, 185656, 60396, 236934, 151118, 92342, 272326, 145170, 20871, 184446, 52006, 1604,
    283223, 156420, 229244, 60237, 25415, 21246, 135320, 79237, 218163, 70925, 154354, 20911,
    222639, 122349, 21050, 49542, 51925, 8455, 25442, 35204, 71187, 52588, 25647, 71673, 228225,
    38875, 1594, 28621, 9990, 224199, 93376, 224157, 92543, 48464, 50923, 76122, 45947, 123876,
    59635, 21401, 95976, 20999, 147431, 263180, 9305, 198626, 21369, 52694, 28730, 92711, 21285,
    237030, 46215, 208015, 173792, 26155, 85736, 156925, 92760, 54391, 207854, 123902, 229525,
    253457, 37078, 192727, 184084, 121693, 1407, 93053, 102353, 76106, 224118, 71073, 35942,
    82425, 204608, 33980, 1561, 248670, 172152, 143132, 151879, 124049, 131286, 166196, 10910,
    230423, 76218, 265536, 11056, 130497, 211218, 263759, 244807, 23059, 3575, 211356, 224478,
    199506, 172450, 131502, 167218, 129175, 188452, 111567, 46152, 185802, 236153, 77612, 108964,
    77642, 156998, 175376, 132102, 87045, 83828, 203440, 12724, 188374, 60105, 31917, 102665,
    198079, 93558, 142244, 154845, 72518, 40443, 3216, 165828, 32005, 235722, 61911, 77458,
    136075, 197000, 241784, 10409, 120449, 110724, 154693, 146112, 224304, 260671, 71905, 23324,
    278020, 118715, 212604, 23336, 54716, 138585, 111410, 94229, 33812, 71541, 234969, 237110,
    2469, 117050, 97139, 120547, 4865, 229288, 259596, 234991, 124719, 100933, 55093, 53905,
    129446, 12282, 199278, 212186, 151601, 166579, 27883, 2777, 236136, 55318, 259074, 191366,
    40754, 147094, 191380, 103437, 4166, 63347, 40930, 172576, 246132, 283236, 63947, 49030,
    154142, 237011, 41016, 102462, 152589, 132125, 26983, 283116, 97801, 282555, 206177, 64249,
    230537, 263894, 283250, 261884, 84086, 219965, 208976, 237219, 65456, 283274, 98614, 198150,
    233039, 98736, 261972, 73512, 15424, 66171, 66229, 214062, 283293, 197259, 229738, 233354,
    181607, 242768, 135540, 262090, 220225, 278395, 246763, 264261, 271253, 66683, 235414, 113184,
    242896, 282718, 15854, 265715, 280005, 235446, 166376, 16199, 283181, 260586, 255025, 283304,
    183855, 134036, 283032, 283080, 244698, 44185, 114361, 138099, 255234, 201716, 234016, 7718,
    114575, 89922, 283316, 17459, 283338, 272057, 17549, 228924, 237248, 283349, 121182, 264859,
    155977]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [36304, 35, 16, 168008, 25333, 35541, 142179, 8235, 20426, 142196, 79669, 94146, 282541, 8161,
    35171, 52426, 85615, 204599, 52597, 234902, 62377, 32328, 85225, 93405, 1071, 168344, 39804,
    38814, 102739, 138202, 85787, 154681, 77255, 166647, 3722, 63259, 214484, 163687, 261609,
    55338, 147118, 218141, 43094, 125991, 262534, 230603, 212408, 114655]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30, 92295, 25344, 168008, 35541, 189169, 92689, 47592, 28354, 95902, 102643, 142179, 49823,
    116003, 211194, 39475, 175, 8235, 108575, 224042, 245963, 20574, 109928, 49568, 85615, 235540,
    120340, 62377, 102546, 91338, 144444, 204599, 137185, 82490, 3405, 112289, 147118, 40953,
    235595, 93797, 32328, 32433, 59995, 1016, 49562, 93405, 143747, 21386, 107489, 168773, 240178,
    38814, 71705, 157619, 241877, 246195, 154874, 242102, 10312, 86223, 79889, 77255, 53025, 3722,
    136975, 33845, 102107, 2709, 11457, 55185, 29875, 55338, 50127, 41070, 282857, 276171, 235781,
    98732, 282956, 88581, 43124, 244486, 44221, 230603, 128762, 264777, 243413]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [36304, 30, 92295, 168008, 79153, 47592, 25344, 35171, 102643, 142179, 108575, 8235, 116003,
    25611, 20574, 35844, 211194, 109928, 94146, 120340, 142196, 85225, 38814, 235540, 147118,
    49823, 32332, 20716, 93405, 91338, 107489, 212524, 168773, 240178, 71705, 85615, 276493,
    95218, 172212, 154681, 79889, 86228, 77255, 169545, 3586, 33845, 261609, 55338, 50127, 218141,
    83283, 120784, 43094, 125991, 259957, 128762, 264777, 243413]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35, 80413, 92328, 25333, 76772, 28354, 79669, 123742, 123777, 28449, 8431, 198550, 39804,
    224042, 32433, 20757, 20671, 282541, 138202, 109928, 235683, 93407, 52426, 49568, 60211,
    204599, 70401, 59341, 70429, 95700, 116312, 91303, 168773, 144444, 77078, 235008, 86228,
    214484, 21342, 1016, 60471, 1412, 208110, 1071, 234902, 143747, 21723, 235702, 137185, 77876,
    2097, 85787, 3318, 3405, 163378, 261504, 166647, 136330, 230887, 163553, 194282, 23404,
    265403, 184849, 3722, 136975, 33845, 197644, 175484, 55185, 29875, 163687, 62377, 282765,
    55338, 147118, 4996, 236971, 218141, 282782, 272459, 64322, 249966, 282583, 276171, 249451,
    235781, 191694, 282682, 264240, 236326, 125991, 197798, 282724, 244659, 255185, 230603]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [35099, 3, 35, 207105, 69932, 49821, 47097, 25424, 82189, 74562, 20180, 73, 92332, 311, 20168,
    76739, 206558, 218, 8527, 79669, 25532, 80413, 76772, 47178, 472, 85159, 175152, 213929,
    70326, 198550, 218104, 222351, 224063, 8431, 145194, 184446, 93407, 76867, 28909, 36645,
    28449, 70401, 59124, 155084, 25647, 48526, 116094, 75345, 116312, 1412, 28730, 224118, 71673,
    143747, 123876, 21399, 151082, 39804, 141327, 142244, 235008, 236586, 2452, 60471, 116324,
    102353, 91303, 52710, 228225, 74818, 165698, 52844, 59702, 9182, 27570, 208001, 10075, 21723,
    235702, 154874, 86133, 136660, 23044, 71429, 282836, 1878, 72000, 34081, 71541, 55305, 55365,
    254077, 108964, 4996, 152458, 225056, 110362, 151049, 1016, 1052, 82462, 76007, 52426, 237030,
    38888, 9988, 71725, 1910, 10272, 94193, 60529, 83132, 77876, 259296, 61043, 151509, 163378,
    86324, 141511, 230887, 138422, 199506, 172450, 23404, 219659, 100841, 2469, 54885, 184849,
    86926, 97217, 136975, 97232, 119227, 206423, 78105, 12294, 63330, 63881, 194332, 63382, 81067,
    236971, 51035, 184107, 147618, 282782, 111170, 283373, 235775, 236801, 97801, 282562, 249966,
    254191, 263894, 179397, 283385, 280597, 191660, 249451, 219965, 282795, 35780, 225588, 147993,
    181188, 280694, 236298, 173165, 244659, 252972, 231637, 283394, 235925, 89336, 255185, 283412,
    7539, 283428]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [8163, 142196, 70136, 35138, 33304, 207889, 95828, 35204, 39389, 39458, 188955, 198461, 198529,
    28662, 151093, 145551, 48600, 79312, 8712, 203255, 3112, 236058, 189325, 33277, 60126, 283453,
    55185, 71187, 70776, 230683, 48478, 33980, 92711, 764, 135320, 60692, 198079, 93558, 29165,
    124049, 261086, 112100, 224478, 194063, 173987, 12034, 83595, 117087, 78074, 232412, 197644,
    146321, 199278, 27888, 280390, 241981, 63404, 158429, 282583, 269521, 282602, 159420, 84086,
    191694, 236256, 251022, 161204, 283464, 235498]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [49453, 492, 224042, 35138, 145170, 48066, 123742, 39389, 93010, 188955, 118940, 198529, 74653,
    192617, 8455, 95700, 33277, 95828, 21246, 203255, 26050, 52860, 38875, 3112, 25989, 165828,
    172247, 120053, 53025, 249186, 280433, 217679, 151143, 70680, 70776, 25966, 39689, 91336,
    33980, 85440, 72402, 261086, 219588, 173987, 86016, 112289, 34233, 232412, 54031, 47516,
    97351, 241981, 79909, 159125, 208829, 282602, 84086, 65160, 148031, 240652, 283032, 226837,
    275341, 201742, 165670]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [8163, 49453, 70136, 492, 224042, 123742, 145170, 48066, 198461, 35204, 39389, 188955, 207889,
    8455, 39458, 92342, 28662, 95700, 52006, 71187, 38875, 33277, 21246, 52694, 60126, 76122,
    1604, 283453, 224199, 261504, 55185, 111567, 25442, 230683, 48478, 33980, 92711, 20999,
    135320, 198079, 93558, 124049, 165828, 224478, 163553, 194282, 12034, 167218, 75508, 37459,
    78074, 232412, 199278, 47516, 236161, 282555, 282602, 84086, 42128, 282624, 134036, 283032,
    161204, 226837, 235498, 114190]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [115792, 8163, 49453, 35163, 35138, 33304, 123742, 39389, 49516, 207889, 218543, 74653, 156684,
    198461, 192617, 118940, 198529, 39458, 32693, 79312, 3112, 25989, 48600, 36700, 95828, 8712,
    151093, 21246, 203255, 26050, 60126, 52860, 48478, 85440, 764, 27888, 249186, 47516, 280390,
    52108, 151143, 192712, 39689, 135320, 72410, 124049, 261086, 216389, 12007, 173987, 12034,
    83595, 86016, 54965, 241981, 79909, 159125, 132301, 283478, 246450, 159420, 236256, 65160,
    95569, 44112, 283496, 165670]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [228148, 69919, 20119, 20168, 47095, 25465, 8193, 27309, 224028, 141161, 136955, 203150, 92355,
    198005, 25402, 224042, 198509, 47114, 91147, 118936, 74618, 20340, 211140, 28354, 25473,
    224063, 76935, 92304, 203202, 51737, 118187, 224069, 32682, 79842, 51831, 20504, 8504, 25532,
    25806, 8243, 20807, 515, 217488, 95177, 192698, 157526, 25711, 171820, 8588, 70240, 157493,
    253508, 39499, 51960, 217116, 283511, 211164, 60105, 59821, 116218, 247963, 70776, 102657,
    116342, 116075, 21401, 166086, 76969, 21209, 36569, 224143, 1429, 47432, 96042, 21140, 76957,
    52267, 9219, 76834, 151102, 203255, 76106, 165786, 60439, 118963, 60363, 231294, 70682, 49828,
    60169, 71009, 137984, 224179, 257653, 204599, 33341, 95928, 217138, 21369, 31917, 70787,
    52938, 36592, 218207, 143755, 21386, 203491, 52654, 168773, 204140, 224166, 129325, 48536,
    77158, 131067, 32463, 33970, 21411, 173686, 224213, 192771, 52444, 82609, 77008, 29453, 10047,
    52199, 198683, 21155, 74738, 102738, 157600, 104520, 163262, 47233, 9521, 25972, 52906, 28746,
    123842, 231981, 1052, 9367, 145668, 39629, 21653, 93053, 91336, 240178, 136660, 76249, 182020,
    47209, 258752, 94202, 151829, 283521, 151860, 191323, 131409, 240989, 23046, 131567, 256541,
    2340, 282836, 10141, 266615, 72624, 137089, 116473, 104581, 248156, 10667, 224245, 224345,
    47671, 224371, 116279, 206715, 93550, 131798, 198897, 77876, 242102, 124037, 53200, 40046,
    60598, 180637, 203425, 203522, 92572, 151434, 128410, 223970, 137308, 206740, 120384, 120453,
    22377, 2286, 136311, 123902, 54437, 145838, 281582, 10513, 224352, 173878, 181709, 74961,
    124762, 158627, 219515, 263229, 172621, 86689, 235560, 242234, 129458, 13664, 119274, 138887,
    141310, 46242, 75181, 224511, 49988, 243983, 84933, 183685, 192736, 77068, 11014, 252221,
    146000, 27769, 236123, 206399, 26519, 224442, 198052, 122414, 23146, 206789, 136757, 196930,
    35968, 102067, 185787, 36884, 224410, 219588, 75447, 179258, 122589, 54699, 256637, 128992,
    83615, 222432, 184863, 83648, 100910, 188343, 12191, 100919, 93671, 191345, 122612, 224652,
    122463, 230497, 86949, 224758, 181032, 86596, 96514, 40680, 182299, 163687, 182203, 55318,
    179286, 248846, 55386, 26847, 241980, 152258, 107911, 224831, 37615, 107971, 4246, 41441,
    158687, 40912, 188497, 107725, 112417, 158120, 23641, 131985, 72290, 152585, 81162, 93252,
    146548, 96789, 147692, 232189, 158462, 239943, 29406, 208244, 123498, 214247, 4747, 31970,
    205006, 21798, 198103, 189949, 53682, 93117, 128423, 26763, 34081, 230887, 55878, 22537,
    63754, 62106, 34112, 124907, 173987, 110997, 124324, 82628, 32950, 224634, 204842, 199636,
    194260, 53872, 77553, 3873, 163924, 55958, 221639, 244028, 26789, 123202, 3933, 117196, 97276,
    225007, 175484, 55190, 54012, 55290, 203610, 191291, 185794, 50232, 111610, 97351, 55420,
    179309, 224832, 208580, 124460, 225027, 62545, 72878, 108984, 36022, 132095, 40323, 224876,
    281640, 224917, 175403, 156708, 158445, 224937, 156466, 136138, 48310, 203440, 188526, 40381,
    207738, 224960, 2935, 62910, 75000, 102183, 211409, 197086, 53235, 189913, 1878, 23324,
    185394, 93606, 23336, 13111, 230942, 137938, 63131, 137312, 240817, 34257, 72115, 143849,
    72180, 152396, 30531, 179025, 96656, 138781, 229441, 128382, 22777, 248742, 283545, 80796,
    253457, 197678, 55468, 41111, 190781, 224693, 105522, 283558, 97927, 268821, 5291, 179380,
    225418, 219933, 280583, 166268, 64785, 132461, 283581, 225456, 159470]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [223138, 276596, 257348, 65124, 98336, 225558, 5559, 42195, 225615, 109684, 65167, 106118,
    235202, 225624, 5663, 65249, 283591, 205335, 32617, 108275, 193883, 225722, 283604, 27964,
    283621, 98736, 186573, 225784, 98812, 200685, 159909, 283634, 5818, 87978, 24100, 94814,
    283649, 176559, 88016, 179560, 98878, 196577, 172877, 170152, 144803, 225872, 283670, 170195,
    194766, 125620, 88256, 125635, 225926, 170312, 170327, 283687, 225961, 189386, 225971, 194807,
    226070, 226086, 283700, 92008, 226133, 139975, 88443, 226169, 193005, 283723, 283732, 133301,
    209457, 76388, 15742, 283755, 283773, 176909, 280840, 226294, 192158, 94013, 177251, 113439,
    133664, 283789, 155721, 173039, 16147, 130462, 88824, 226384, 160704, 164735, 216659, 226428,
    118402, 226437, 283797, 226469, 226505, 241211, 140563, 140586, 233763, 113584, 226527, 67343,
    174387, 283820, 16457, 238617, 283831, 226580, 133929, 283853, 226655, 270018, 226668, 283858,
    282080, 235911, 67681, 38183, 16728, 215470, 226736, 57169, 57190, 226799, 226805, 134185,
    89381, 184250, 226821, 222033, 122866, 161448, 259175, 209960, 140782, 226837, 279833, 226933,
    283877, 137728, 114225, 283900, 245945, 283915, 257635, 114330, 282134, 283923, 283946,
    283962, 44185, 233971, 34763, 47865, 128700, 89805, 283979, 17044, 39071, 283996, 284013,
    260148, 73975, 282178, 284020, 284045, 201883, 244502, 284061, 280141, 188799, 68264, 149677,
    171032, 265185, 227081, 227091, 275487, 284066, 153677, 177842, 284084, 273203, 227241, 17743,
    121221, 217847, 84728, 17938, 31472, 18457, 102269, 227392, 284100, 189118, 18640, 284127,
    90646, 270784, 210659, 109735, 244314, 284139, 119694, 227491, 227535, 121321, 103987, 58598,
    190406, 227574, 150154, 222900, 270894, 239838, 284158, 178363, 79562, 252369, 227621, 284174,
    243712, 45195, 24961, 35016, 19113, 273296, 99690, 107095, 227685, 284190, 227743, 115486,
    282407, 69398, 227775, 210807, 284193, 162750, 284209, 45332, 227796, 239262, 49386, 268152,
    284232, 243800, 227840, 247748, 284247, 25065, 247780, 227881, 184817, 153812, 90968, 227941,
    228792, 258716, 212465, 150454, 211001, 58700, 102031, 183503, 25143, 45492, 35076, 228095,
    228108, 228118, 256605, 69799, 118123, 79142, 91114]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 8111, 25306, 198461, 25361, 202, 157, 70011, 184399, 230, 115882, 8390, 49453, 175, 31673,
    203158, 106, 311, 145148, 8555, 76743, 123742, 8455, 85105, 80413, 91182, 74653, 228207, 488,
    145170, 20956, 76729, 20356, 33277, 472, 94459, 52095, 95870, 52006, 115981, 198596, 184446,
    181816, 1317, 231909, 92380, 224118, 35199, 35942, 74864, 21220, 198717, 189029, 39462,
    207947, 20968, 70718, 52866, 207963, 9988, 119826, 31810, 47293, 145459, 38875, 82930, 144444,
    165473, 110099, 9886, 228282, 118311, 120272, 52694, 213634, 223825, 25989, 48066, 100446,
    9255, 229219, 109952, 52810, 47330, 59635, 52754, 91502, 168070, 229244, 85615, 205976,
    154772, 121693, 9182, 85579, 217475, 116094, 60774, 11306, 252516, 9953, 8934, 48526, 145648,
    38896, 180807, 46272, 141448, 223609, 30036, 54286, 61019, 29225, 110425, 74937, 246068,
    77500, 37223, 48789, 169036, 239389, 62154, 137337, 111052, 62381, 40731, 55338, 224808,
    101024, 129628, 30621, 228297, 224147, 142836, 1016, 74849, 25966, 1561, 93427, 151359, 86811,
    32933, 168932, 95280, 192795, 10948, 136296, 239935, 199470, 224541, 23026, 129894, 60613,
    157909, 229514, 84950, 154925, 77255, 119116, 206080, 152125, 231007, 154959, 22438, 79393,
    185100, 173858, 71487, 123429, 55823, 146318, 26720, 22516, 245122, 117095, 117126, 271085,
    33827, 33845, 144670, 63827, 147075, 54041, 232440, 225020, 63330, 111637, 229439, 194332,
    225046, 13966, 63404, 131734, 257292, 118371, 63614, 22925, 37808, 54156, 55672, 269342,
    21246, 116051, 261624, 72518, 141497, 137204, 185770, 21591, 110479, 128300, 237041, 197000,
    53365, 241252, 130497, 204724, 257429, 224732, 71390, 224304, 4861, 110531, 53025, 259574,
    229525, 229551, 3547, 157652, 34051, 75404, 116494, 156771, 284258, 146243, 261534, 129915,
    141524, 217709, 229574, 230283, 71549, 117001, 228990, 12196, 179107, 30384, 62272, 158581,
    62299, 97304, 93742, 2777, 23533, 244766, 175505, 12382, 78209, 79909, 205928, 232175, 242246,
    229466, 12493, 147358, 55497, 63573, 163786, 23689, 41579, 103537, 23714, 4721, 61848, 64017,
    284276, 237866, 272439, 219760, 284299, 284318, 238046, 78354, 214823, 284331, 275752, 35780,
    14776, 148013, 284337, 242507, 284359, 284375, 109721, 176564, 274666, 268697, 274185, 229711,
    229715, 225945, 254628, 229738, 15493, 88307, 229750, 15548, 15567, 245260, 112913, 229804,
    284391, 228566, 133396, 233450, 31132, 143314, 211463, 284402, 143975, 233680, 34683, 265797,
    284422, 144006, 7123, 284436, 31205, 140606, 272021, 284459, 170711, 76439, 284472, 284490,
    284509, 275258, 271477, 16929, 233942, 153416, 255251, 281188, 153452, 44441, 230035, 149877,
    218916, 284513, 149940, 253080, 240008, 234356, 68872, 244279, 284534, 45008, 221306, 239155,
    284551, 227669, 241594, 284567, 227698, 216133, 230176, 230198, 216162, 230236, 167953,
    216861, 251824, 150592, 69770, 163086, 156339, 183587, 45608, 79121, 19965, 240544, 284580,
    75765]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [92295, 75, 25424, 69955, 207105, 69932, 49823, 59010, 25384, 192617, 76646, 230854, 107448,
    58987, 51871, 25573, 203189, 39187, 27380, 32740, 213929, 76704, 20551, 116003, 206558,
    118556, 70260, 79630, 59622, 168008, 93271, 123747, 155084, 145644, 151219, 198666, 1098,
    205988, 223074, 118671, 165430, 28606, 27661, 39689, 204608, 85456, 230406, 110410, 79274,
    91515, 93064, 21483, 52228, 21709, 110970, 107885, 152336, 86798, 112024, 13682, 120419,
    71187, 116312, 198770, 110386, 29106, 123801, 28770, 151381, 71760, 205950, 77078, 71123,
    120689, 172002, 54570, 221741, 232212, 230486, 204307, 259074, 243918, 146674, 50025, 27678,
    91301, 71673, 228225, 70941, 50923, 120071, 1604, 96074, 20999, 188955, 33773, 124182, 93558,
    274197, 3216, 145761, 230423, 239401, 230435, 196411, 197062, 168097, 53485, 168289, 23059,
    40107, 87203, 247995, 167193, 241390, 146220, 229317, 175305, 252260, 119176, 100780, 240565,
    2471, 234991, 11457, 199278, 232463, 103002, 237762, 37826, 41148, 64183, 282877, 225596,
    284598, 94821, 133222, 233522, 113600, 88988, 129057, 244659, 134110, 7252, 244223, 195878,
    171193, 167791, 18386, 19154, 234605, 115471, 82401, 69628, 129075, 272191]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [51542, 25424, 28277, 204108, 203180, 207105, 58987, 123712, 154026, 32296, 32238, 51630, 48369,
    51871, 51799, 192617, 104156, 32720, 153972, 59010, 79171, 203189, 116003, 95800, 168008,
    20368, 196991, 25573, 20241, 27382, 175174, 240075, 213929, 79630, 145558, 60076, 93064,
    32711, 32386, 28606, 60013, 27661, 75999, 95273, 38919, 53666, 111618, 86798, 93271, 39549,
    75077, 94474, 20999, 228252, 60063, 52155, 166048, 60344, 52228, 112212, 169351, 279511,
    248705, 236789, 142575, 95405, 37826, 146674, 46514, 240479, 145644, 52927, 203344, 47344,
    204608, 1573, 1692, 96051, 165821, 71760, 138470, 284610, 3216, 145761, 53189, 22319, 83519,
    29211, 93441, 11737, 53485, 175426, 168289, 32521, 40107, 10491, 172012, 130572, 61496, 10179,
    53632, 222423, 107773, 194283, 163429, 169336, 55905, 91460, 183712, 204802, 228421, 230761,
    4874, 124739, 11457, 79995, 179126, 143835, 30499, 259074, 55356, 118631, 27641, 123476,
    230964, 122054, 34420, 105620, 284637, 249532, 155418, 196467, 282877, 284598, 231043, 142450,
    267145, 284644, 15795, 239973, 284668, 121008, 284673, 239692, 284688, 7252, 244223, 283429,
    122887, 178094, 284709, 192432, 18854, 129075, 255983, 228846, 69854]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [51542, 92295, 79153, 84736, 28277, 69932, 49823, 35862, 58987, 32238, 107448, 76646, 203189,
    32433, 104156, 51871, 39187, 25573, 51451, 70289, 118552, 20241, 20559, 48369, 102837, 27380,
    27459, 116003, 277997, 30028, 166048, 196991, 27661, 75999, 145554, 110410, 223074, 92976,
    28606, 118229, 59622, 151219, 241834, 1098, 107885, 123476, 86798, 112024, 32711, 71187,
    93376, 184464, 198666, 29106, 20999, 230699, 60063, 93064, 100636, 11737, 10491, 172012,
    91608, 259074, 243918, 27641, 41820, 46514, 104595, 145644, 71673, 52927, 198800, 204608,
    94474, 1604, 228252, 60205, 60344, 21709, 3216, 135860, 241897, 29211, 196411, 168289, 61496,
    144196, 167193, 10707, 175305, 222423, 100780, 13131, 163429, 2494, 183712, 97165, 230761,
    11457, 129801, 62390, 232333, 37826, 41829, 146674, 116766, 131551, 196467, 282877, 143284,
    164419, 284598, 94821, 239969, 284730, 113600, 284673, 244659, 244223, 283429, 122887, 178094,
    18854, 150085, 69628, 129075]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [51542, 75, 25424, 69932, 69965, 28277, 204108, 32238, 207105, 32720, 123712, 104156, 51799,
    192617, 51630, 76704, 79171, 95800, 70260, 283, 93271, 118552, 74562, 123747, 27382, 60013,
    60076, 110410, 95122, 240075, 79630, 95273, 9162, 145558, 38919, 30028, 213929, 32386, 85440,
    237481, 79274, 52155, 53674, 223074, 280505, 175174, 28525, 110362, 26050, 110055, 71673,
    39549, 39689, 47352, 230693, 228252, 28909, 71123, 172012, 199173, 129410, 146220, 240249,
    232212, 108935, 231300, 107885, 4109, 12811, 123476, 95405, 104595, 50025, 70941, 120071,
    36645, 1626, 85470, 52221, 52228, 284610, 21705, 154874, 145761, 239401, 144608, 213659,
    77078, 123945, 10393, 196411, 11737, 172247, 40107, 130568, 266641, 29049, 11267, 188435,
    230922, 100770, 2471, 230486, 109596, 228421, 3654, 230761, 236789, 22618, 231011, 41148,
    116766, 14194, 155418, 164419, 284750, 284762, 284598, 231043, 246730, 284644, 230563, 281975,
    182759, 244659, 134110, 7252, 89466, 284779, 68539, 18558, 68982, 239129, 69628, 231403,
    228838]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [51540, 8111, 28277, 94138, 25306, 207105, 35556, 32238, 154026, 32296, 203180, 70011, 204108,
    25361, 277975, 51799, 365, 79171, 123712, 31673, 81, 28331, 51630, 106, 32433, 166041, 27382,
    168008, 25573, 175, 488, 153972, 188276, 20241, 47603, 203189, 51787, 51843, 20368, 48369,
    31745, 52095, 198596, 245792, 25738, 51756, 104156, 28554, 283, 80413, 240075, 206989, 95800,
    77115, 175174, 32386, 240479, 82740, 236036, 39271, 95160, 228207, 115999, 20956, 75999,
    100597, 116806, 245963, 145558, 51451, 8530, 45768, 26044, 20968, 151133, 21220, 60013, 59876,
    180765, 151006, 118311, 9917, 294, 91301, 203344, 1317, 60063, 228208, 228282, 196991, 109952,
    110055, 35942, 131135, 60076, 38919, 180807, 29136, 95185, 277997, 47293, 145459, 116785,
    96051, 185677, 207813, 222628, 110202, 196907, 52571, 205976, 60344, 93064, 9471, 9473, 35199,
    229551, 260769, 33190, 60377, 39549, 9128, 95273, 45973, 52550, 228252, 52155, 119826, 145504,
    29197, 158511, 284791, 110425, 37223, 40107, 129153, 230922, 30460, 225012, 143835, 62381,
    194309, 112447, 112610, 182239, 123476, 32711, 217677, 82921, 52477, 213634, 223825, 91498,
    168070, 116145, 120044, 166048, 165821, 60506, 154861, 131173, 96355, 30036, 120370, 268746,
    29225, 60613, 171992, 11737, 229514, 84950, 175426, 168289, 54421, 206639, 77255, 10491,
    61496, 29276, 231007, 10179, 27833, 75404, 29633, 228351, 10707, 53112, 53666, 55823, 62154,
    245122, 169351, 221759, 279511, 144670, 63811, 13895, 179126, 236789, 78125, 185814, 137357,
    12546, 246132, 112484, 152565, 83320, 63550, 118631, 104263, 231346, 23689, 14041, 155389,
    249722, 122054, 104593, 217969, 27711, 198800, 47344, 1573, 75077, 1692, 9106, 38896, 239919,
    151359, 83420, 60907, 104639, 239921, 22319, 199470, 83519, 197002, 241252, 11722, 93441,
    71290, 29565, 48789, 32521, 172012, 40117, 130572, 80607, 53025, 154959, 10628, 167193, 61134,
    184459, 13131, 23354, 194283, 217709, 163429, 86004, 230283, 112212, 97111, 3584, 137337,
    231300, 183712, 105077, 228421, 2606, 230761, 228990, 4903, 143814, 249386, 237659, 212631,
    55361, 4078, 168496, 284813, 124793, 263204, 12528, 40991, 76305, 82333, 49054, 147247,
    138791, 111898, 156811, 37697, 235595, 146502, 204204, 63553, 211979, 163786, 23714, 55686,
    284637, 186340, 284818, 225446, 159482, 186441, 284843, 257939, 284850, 284865, 284882,
    104333, 284359, 148427, 284598, 66304, 228540, 284905, 267145, 278412, 269790, 250495, 284644,
    284915, 15674, 15837, 239973, 258093, 34699, 238540, 257146, 67268, 273439, 284932, 161479,
    238861, 258334, 17002, 213046, 273052, 262589, 44536, 17528, 157292, 127084, 256330, 153550,
    179885, 140995, 31352, 276012, 7903, 184262, 171535, 284534, 284951, 284960, 284985, 171587,
    263054, 285003, 258661, 227863, 178640, 285018, 69770, 228846]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35, 20153, 79153, 202, 58987, 198461, 51871, 35862, 207912, 109833, 32720, 91182, 76743,
    203158, 47965, 115882, 76729, 173674, 45784, 39224, 52866, 229236, 60205, 29124, 53389, 86798,
    213929, 20559, 116003, 39462, 52228, 248705, 129801, 184399, 85105, 9210, 198717, 121635,
    93427, 198867, 3216, 224541, 95641, 23077, 169036, 173858, 193826, 117126, 184603, 124739,
    55356, 95405, 87548, 155418, 245556, 140606, 170711, 252696, 16929, 233942, 244223, 78830,
    234356, 192432, 19965]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20085, 79153, 27260, 20153, 20261, 50, 58987, 123591, 20559, 107449, 168710, 51871, 109833,
    156684, 47965, 203158, 59195, 59322, 45784, 213929, 36627, 217072, 173674, 228869, 27452,
    32867, 59048, 81946, 116003, 20395, 245974, 1182, 77121, 60154, 52228, 93075, 173858, 23467,
    129801, 86798, 396, 9210, 29426, 26338, 1192, 171943, 70698, 48086, 263678, 145499, 141341,
    218702, 1986, 95641, 30056, 235038, 122375, 157652, 54677, 228905, 22582, 175505, 32548,
    47681, 83828, 168886, 112578, 277929, 102192, 97780, 155418, 169915, 284765, 31169, 285032,
    244223, 285051, 161843, 78830, 247606, 285064]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20085, 79153, 27260, 20153, 50, 58987, 198461, 123591, 20559, 107449, 168710, 76743, 171847,
    35862, 109833, 47965, 51871, 36627, 59195, 59316, 32867, 217072, 173674, 48086, 93075, 228869,
    59048, 116003, 84866, 1182, 52866, 141341, 173858, 129801, 86798, 85105, 245974, 93384,
    184464, 29426, 171943, 70698, 263678, 218702, 205950, 40437, 137204, 3216, 100636, 144097,
    95641, 229109, 157652, 152125, 228905, 83828, 147225, 73013, 124542, 244223, 285080, 285051,
    161843, 78830, 69516]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [81876, 35, 27260, 25424, 207912, 107449, 8790, 28525, 203158, 156684, 32720, 91182, 109833,
    217072, 45784, 85105, 81946, 20395, 237481, 29124, 192617, 93271, 32867, 76729, 396, 39462,
    79630, 1168, 1626, 145499, 52228, 213929, 59048, 39228, 82888, 154772, 25694, 118228, 28589,
    76754, 218702, 145761, 10948, 54278, 95641, 138325, 157652, 117126, 23467, 22582, 47782,
    240440, 36231, 141413, 277929, 97780, 155418, 248977, 117539, 143314, 34683, 31169, 140606,
    285032, 170711]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [51542, 8111, 79153, 92295, 28277, 94138, 207105, 198461, 32238, 154026, 203170, 25361, 202,
    35862, 58987, 123712, 51630, 115882, 8390, 153972, 20559, 175, 92976, 76743, 48369, 184399,
    20368, 108575, 104156, 20241, 51756, 168008, 488, 25573, 59195, 32433, 28331, 203189, 51871,
    76729, 245792, 25738, 20956, 33277, 82763, 258831, 51451, 592, 1317, 85105, 52866, 116003,
    184446, 28606, 145459, 70698, 21220, 118311, 39462, 245963, 198717, 184464, 203344, 52754,
    59876, 144444, 74864, 35199, 228869, 277997, 35942, 102837, 145554, 196907, 60013, 60377,
    145644, 185677, 71001, 60205, 60063, 168728, 229219, 52155, 166048, 205976, 60344, 180807,
    21483, 32711, 154772, 93376, 52410, 27661, 109952, 47330, 213634, 204608, 1604, 96051, 29106,
    20999, 230699, 228252, 239919, 9886, 119826, 228282, 93064, 196991, 93075, 9473, 53389, 74849,
    168070, 60076, 95280, 147459, 83519, 158511, 144987, 168289, 40502, 32521, 40105, 119090,
    77255, 10491, 119116, 285092, 23077, 61496, 206080, 169036, 173858, 237636, 86742, 112610,
    123476, 104263, 46514, 83081, 104595, 168835, 52927, 91498, 45973, 94474, 9095, 165821,
    131173, 100636, 21591, 71819, 136296, 239935, 120370, 254051, 29211, 10409, 171992, 129717,
    11737, 130544, 246068, 229514, 84950, 152125, 110941, 107538, 231007, 167193, 53632, 61134,
    10707, 228905, 13050, 222423, 55905, 169351, 158561, 228990, 13242, 129801, 284813, 137357,
    246132, 97529, 2912, 257292, 122648, 118371, 231346, 29957, 22925, 122054, 224157, 39531,
    1016, 96246, 93349, 217969, 223825, 80821, 151359, 173800, 205950, 137204, 169228, 185085,
    60907, 3216, 96355, 85638, 22319, 241252, 93441, 172012, 157652, 180286, 146201, 154970,
    247995, 29633, 284258, 230922, 184459, 111328, 129915, 231440, 13131, 194283, 217709, 163429,
    254094, 172079, 62154, 245122, 183712, 105077, 230761, 158080, 143812, 12204, 197948, 144670,
    248705, 105153, 97304, 239426, 2777, 259074, 55356, 40754, 40991, 76305, 169434, 83828,
    111898, 73013, 86723, 235595, 152567, 124542, 147358, 63553, 111201, 27641, 63573, 163786,
    86798, 37826, 55686, 158947, 284299, 272476, 274386, 214872, 196467, 236257, 284359, 65884,
    148427, 215026, 259703, 73557, 205400, 284905, 245260, 250495, 205431, 211463, 249592, 239969,
    240909, 6997, 34699, 67268, 233747, 267366, 31205, 284673, 67438, 252696, 226771, 7312,
    247227, 161499, 16929, 184745, 244223, 7531, 283429, 17002, 188754, 285051, 285106, 17528,
    127059, 127084, 161843, 31352, 276012, 7903, 178094, 171580, 192432, 285126, 285141, 18854,
    150085, 263054, 90925, 174660, 69516, 285153, 174704, 69607, 285010, 104070, 115617, 115632,
    251824, 189700, 69770, 228846, 128213, 240544]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [20085, 35, 25306, 51799, 69932, 49823, 123742, 109833, 28572, 154549, 95160, 76646, 228207,
    27380, 59316, 624, 123747, 75999, 84866, 9255, 145170, 80413, 20968, 30028, 55338, 243918,
    229196, 59995, 217475, 85615, 241834, 121635, 61019, 144219, 71549, 232440, 62381, 71187,
    9953, 9182, 59635, 218702, 197000, 77500, 229551, 230283, 225020, 143835, 23689, 269342,
    285183, 130610, 176564, 274185, 186753, 66747, 238540, 233942, 122887, 149940, 188188, 202729,
    275708, 285199]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [20085, 25306, 20153, 277975, 272314, 365, 39187, 51799, 51843, 25503, 145164, 95792, 39271,
    95160, 166041, 59048, 109833, 59316, 171847, 211194, 100597, 116806, 20911, 229208, 82740,
    228207, 80413, 36627, 245974, 243918, 27459, 20968, 173674, 47293, 75999, 27734, 48086,
    116145, 9917, 141341, 154959, 23693, 37808, 294, 71187, 118221, 29426, 9953, 84866, 122328,
    241834, 95189, 60506, 218702, 40437, 76178, 30036, 199444, 29197, 268746, 29225, 53513,
    229109, 229551, 199496, 193826, 225012, 143835, 185814, 23621, 168865, 37697, 5157, 105620,
    228540, 186753, 15837, 238540, 277447, 273439, 285080, 173260, 157288, 114750, 177922, 78830,
    171587]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20085, 20101, 272314, 69932, 20153, 178, 49823, 39187, 166041, 33434, 192610, 51843, 28572,
    25503, 93285, 69968, 75029, 27380, 8372, 109833, 59316, 624, 123747, 84866, 8779, 171847,
    243918, 85279, 71187, 75999, 48086, 30028, 81953, 141341, 27459, 36627, 211194, 59995, 77369,
    48555, 203333, 85342, 118221, 263678, 217475, 85615, 241834, 70853, 9471, 218702, 72518,
    40437, 21778, 51189, 50193, 268746, 61945, 111278, 163351, 136773, 219632, 144219, 225020,
    143835, 185814, 23621, 130893, 23693, 37808, 205182, 186190, 285211, 285231, 277447, 149940,
    202729, 162789, 178602, 275708]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [35, 25306, 51799, 70011, 166041, 203158, 51843, 109833, 25503, 188276, 95800, 32720, 39271,
    228207, 91182, 198596, 75999, 82740, 27382, 116806, 9255, 145170, 80413, 240075, 100597,
    121635, 61019, 110425, 20968, 47293, 30036, 29197, 112212, 193826, 232440, 78125, 62381,
    23689, 294, 33190, 9953, 224118, 47344, 9128, 229244, 241834, 38919, 199470, 129894, 197000,
    268746, 74937, 229551, 154959, 10179, 116494, 79393, 199496, 169336, 230283, 117001, 137337,
    117126, 228421, 62272, 225020, 143835, 185814, 142575, 30621, 208638, 34420, 105620, 225446,
    159482, 268635, 284598, 285231, 267145, 278412, 238540, 277447, 273439, 239692, 170711,
    233942, 78830, 234356, 284534, 255983, 150592]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35, 51542, 8111, 20153, 25306, 28277, 35556, 207105, 25424, 70011, 25361, 204108, 79171, 365,
    123712, 31673, 203158, 74562, 51799, 20395, 192617, 51630, 91182, 488, 145148, 93271, 104156,
    95800, 76729, 188276, 26044, 27382, 175174, 206989, 95851, 8790, 39271, 213929, 240075,
    181816, 48440, 28525, 20368, 115981, 207947, 8614, 283, 156684, 32386, 79630, 85105, 180761,
    32720, 39462, 231909, 230876, 59048, 31745, 80413, 119826, 60013, 1391, 198717, 1317, 1573,
    145558, 45784, 196991, 228207, 110362, 75999, 95273, 207125, 237481, 60076, 9809, 28909,
    116094, 81946, 9162, 96051, 1626, 228252, 38919, 52155, 180807, 52221, 52228, 280505, 21220,
    50029, 91301, 110055, 118228, 39549, 39689, 27711, 91502, 216251, 32910, 30036, 54286, 29197,
    53389, 138325, 110425, 129153, 259574, 231831, 231300, 53818, 279511, 62381, 154772, 142836,
    26050, 47293, 223825, 47352, 21551, 38896, 86811, 131173, 192795, 10948, 53189, 239921,
    224541, 129894, 158511, 284791, 61019, 171996, 40107, 172012, 40117, 130568, 29276, 206094,
    260769, 3547, 152125, 146220, 10685, 188435, 53112, 53674, 55823, 62154, 117126, 212631,
    144670, 189811, 47782, 128436, 179126, 225020, 78125, 203622, 124941, 63330, 111637, 252516,
    118631, 63573, 12865, 23689, 230964, 104593, 121693, 71673, 228225, 198800, 9106, 116145,
    93427, 165821, 198867, 151359, 284610, 75208, 145761, 104639, 110479, 172176, 22319, 197000,
    130497, 152006, 10393, 29225, 11737, 48763, 175426, 37223, 203580, 61496, 119134, 229551,
    231007, 154959, 168998, 29049, 27833, 204754, 228351, 156771, 169036, 284258, 230908, 117001,
    228421, 34214, 230761, 143814, 30376, 30460, 86965, 236789, 2777, 23533, 249186, 244766,
    55361, 194332, 231011, 269360, 55497, 95405, 29974, 269342, 55686, 87548, 14194, 284637,
    249532, 155418, 284331, 282877, 159482, 88072, 106465, 284598, 274666, 250334, 15548, 231103,
    229804, 246730, 128526, 170459, 284644, 228566, 15674, 281975, 31132, 143314, 205431, 15820,
    239973, 76415, 238540, 67268, 31169, 140606, 239692, 170711, 136170, 16679, 89297, 95574,
    89466, 238861, 255164, 275341, 213046, 149327, 285243, 115024, 68539, 234403, 171535, 285256,
    69214, 221306, 239129, 69742, 203080, 190534, 19965, 228846, 69854]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [75, 203180, 94363, 145129, 157, 202, 175, 76704, 48369, 52006, 28554, 207912, 20224, 70260,
    76743, 52095, 123742, 203378, 248220, 21444, 145170, 20956, 31898, 142677, 205976, 29124,
    11577, 118371, 123476, 37808, 39228, 151049, 213634, 168070, 25989, 60613, 172247, 54496,
    239389, 240249, 30331, 117454, 224118, 109992, 74849, 25966, 35942, 9128, 38875, 70718, 36645,
    138391, 10409, 204724, 84950, 116437, 199173, 173858, 146964, 266662, 108935, 109596, 136114,
    228990, 131828, 30384, 30430, 22618, 4109, 235193, 285277, 251958, 245260, 133396, 284402,
    240879, 226570, 130186, 284509, 7252, 140856, 281155, 171185, 240008, 221185, 196785, 69770]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [81876, 27260, 94363, 203180, 32433, 277975, 28554, 28331, 20224, 203189, 207912, 52095, 81,
    106, 48369, 175, 202, 123742, 82888, 240479, 141194, 51787, 236036, 95818, 77115, 153972,
    82921, 1168, 116806, 203378, 52550, 118311, 20241, 294, 20956, 396, 142677, 8998, 100597,
    28589, 185677, 25989, 29124, 29633, 13362, 123476, 155389, 39228, 51843, 151133, 109952,
    25694, 131135, 75077, 205976, 218702, 154861, 60560, 285284, 213109, 83519, 11722, 199153,
    247995, 231328, 96332, 266662, 30331, 169351, 136114, 183712, 184603, 2606, 228990, 96479,
    199653, 22582, 240440, 22618, 194309, 168496, 23714, 122054, 97780, 285277, 248977, 117539,
    240879, 226570, 285032, 157199, 130186, 255887, 18917]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32238, 32296, 203180, 198461, 154026, 94363, 32433, 157, 202, 115882, 207912, 28554, 20241,
    203189, 52095, 48369, 153972, 106, 76743, 248212, 81, 25573, 175, 77115, 240479, 100597,
    116806, 166048, 20956, 82921, 228282, 118311, 145170, 184399, 145459, 168070, 205976, 93064,
    29124, 35199, 268746, 60613, 169351, 40731, 111618, 123476, 14041, 155389, 122054, 32711,
    39224, 213634, 109992, 203344, 75077, 239919, 83420, 83519, 11722, 206726, 93441, 10409,
    144987, 84950, 77255, 261089, 247995, 29633, 173858, 183712, 228990, 55356, 4078, 168496,
    4109, 63553, 30621, 225446, 245260, 112913, 279618, 267145, 133396, 284668, 34683, 233747,
    157199, 284490, 284509, 16929, 202099, 18917, 69770]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [81876, 27260, 75, 328, 94363, 203180, 48369, 28554, 157, 20224, 207912, 95883, 106, 141194,
    123742, 70260, 82888, 85218, 228866, 171, 203378, 92328, 248220, 82921, 142677, 77115, 151049,
    25966, 8998, 28589, 25989, 154861, 285284, 11577, 51078, 155389, 51451, 39228, 31898, 198621,
    151133, 108883, 224118, 74849, 9128, 29124, 138391, 60560, 3261, 100635, 116821, 144469,
    213109, 11722, 231328, 146964, 239389, 96332, 266662, 108935, 30331, 109596, 136114, 184603,
    63153, 131828, 248704, 240440, 22618, 168496, 21646, 3021, 122054, 97780, 285277, 251958,
    233308, 279618, 240879, 226570, 285298, 157199, 130186, 221185, 185310, 247569, 255887, 18917]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [69919, 84736, 20119, 69932, 49823, 198461, 47157, 141161, 58987, 27309, 168008, 39187, 76646,
    28386, 20241, 145170, 51737, 75858, 8243, 102546, 25388, 69968, 92976, 202, 203189, 20559,
    311, 27380, 115882, 198509, 116003, 32433, 8530, 211194, 108575, 75852, 107448, 8508, 91147,
    230, 51871, 59195, 20356, 74653, 85282, 28606, 157508, 109928, 249735, 95160, 130369, 624,
    59439, 218163, 211164, 181816, 51960, 71187, 121693, 50025, 29426, 145644, 93045, 9694, 93405,
    145459, 21246, 28621, 27661, 198717, 82919, 228225, 110386, 204608, 118172, 1561, 60419,
    59995, 198626, 49562, 52694, 25647, 188955, 217475, 145334, 222690, 9471, 47330, 123777, 9711,
    71001, 229244, 241834, 1232, 70853, 29453, 59940, 21483, 21369, 31917, 74849, 45947, 35942,
    52754, 151219, 21547, 240178, 1604, 46215, 25864, 20999, 100355, 189865, 151118, 80252, 9886,
    50923, 91338, 60169, 283143, 85615, 82686, 36193, 91515, 95941, 93064, 212308, 59635, 38875,
    198666, 96074, 80534, 241877, 235540, 30028, 21653, 145392, 52866, 29106, 123801, 228282,
    1016, 79663, 93376, 21081, 9521, 102665, 33980, 52938, 259488, 1920, 21709, 224157, 10286,
    249271, 179013, 32505, 137204, 175215, 180393, 3216, 91248, 242009, 26149, 10893, 119841,
    136296, 77203, 206399, 237055, 173755, 265505, 156925, 246068, 120050, 168289, 224304, 229525,
    230467, 192820, 131349, 50157, 131798, 93558, 29167, 72518, 218721, 242102, 242117, 241897,
    11086, 241252, 129717, 71123, 138262, 123902, 189216, 145838, 169265, 154693, 157652, 241926,
    167193, 111278, 166704, 157864, 181930, 284258, 173858, 123429, 11306, 214296, 191291, 185802,
    128394, 83828, 97567, 72290, 54099, 117433, 13682, 41820, 14041, 199429, 138470, 21778, 50193,
    144609, 79875, 265536, 95218, 266724, 61019, 224442, 265526, 41226, 71865, 48791, 30112,
    156753, 79889, 77255, 144196, 95316, 71469, 26680, 241390, 33737, 40575, 196930, 30208,
    116279, 111299, 229335, 222423, 224478, 54699, 204775, 218116, 94229, 72709, 229369, 2471,
    230836, 188452, 242048, 136975, 158311, 234991, 158341, 76294, 91663, 4920, 221639, 2709,
    11457, 54012, 105168, 241962, 93742, 236951, 55304, 55318, 259074, 248846, 175539, 243918,
    77612, 62403, 229439, 77642, 36015, 152290, 2816, 123679, 107971, 61705, 242073, 111700,
    13511, 143087, 40953, 132102, 49030, 203440, 256291, 97650, 100719, 257292, 63573, 232333,
    79728, 23693, 119274, 37808, 37826, 41829, 4721, 61848, 86127, 10409, 229514, 79382, 10206,
    112091, 231440, 269048, 22516, 83582, 211356, 32021, 100806, 54716, 222747, 172079, 11416,
    112240, 228990, 86928, 3730, 131824, 143812, 76274, 185920, 62272, 122463, 172574, 55093,
    32085, 112328, 285320, 21953, 53930, 105161, 183736, 239426, 80920, 54039, 181032, 199278,
    46152, 143849, 232463, 124762, 55356, 40754, 13362, 158627, 4195, 105263, 206169, 242186,
    13966, 120573, 4978, 104245, 232175, 184107, 179025, 182212, 222371, 237762, 242095, 246132,
    111871, 169446, 41004, 73013, 55451, 174001, 101024, 22925, 96889, 163786, 4582, 208244,
    83918, 146674, 83081, 83362, 143117, 169518, 276502, 247995, 23336, 32859, 179264, 35334,
    232212, 110997, 144217, 71541, 231300, 100933, 33845, 2683, 179309, 143178, 111102, 12424,
    152396, 50127, 242246, 4323, 152458, 248744, 265599, 147225, 41073, 169501, 55470, 49853,
    55672, 224709, 55694, 285328, 30719, 64128, 237866, 158947, 35769, 205182, 230537, 248863,
    167399, 197692, 242342, 237972, 242357, 41966]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [232717, 225359, 200156, 242390, 205228, 248881, 276122, 208881, 142605, 125250, 218801, 98145,
    263861, 101137, 200264, 14525, 242435, 285355, 285365, 283473, 208932, 276171, 238046, 283250,
    219933, 214802, 200274, 165920, 237191, 261928, 214872, 196467, 159449, 105939, 282877,
    200347, 258905, 282813, 98336, 42183, 239594, 14776, 5593, 237343, 109226, 167508, 42373,
    254384, 283274, 276331, 242559, 274593, 285383, 186573, 154442, 98812, 284359, 183817, 285401,
    172844, 285420, 103719, 133141, 88125, 276027, 160154, 268697, 261953, 283670, 242595, 215026,
    112805, 242614, 125620, 94821, 229715, 242652, 225917, 56229, 194790, 66229, 211440, 242676,
    242694, 285431, 133222, 233343, 229742, 194807, 265663, 226001, 229750, 285444, 242722, 78511,
    285458, 242748, 56393, 285485, 88484, 81476, 133396, 94902, 6256, 285502, 281476, 226247,
    56575, 56594, 81507, 15750, 285515, 285522, 176862, 242896, 66747, 280862, 282718, 6635,
    143975, 126013, 136886, 143990, 94013, 285544, 285552, 133687, 43703, 43727, 81566, 282031,
    235651, 201367, 283128, 285577, 233662, 264512, 113506, 226428, 118412, 88909, 88927, 247040,
    250925, 275924, 285584, 67294, 113600, 88988, 283820, 284673, 180325, 113656, 272021, 236399,
    267390, 226580, 242960, 143415, 76439, 130363, 187376, 183855, 67599, 167021, 235463, 231605,
    243018, 285614, 243036, 285627, 57458, 195587, 218896, 283080, 285637, 182969, 44185, 243135,
    210064, 183952, 258378, 201716, 243158, 285657, 260206, 114575, 243226, 285665, 188754,
    243274, 285681, 49225, 114678, 285106, 270384, 127084, 153577, 243388, 243398, 243413, 263559,
    234197, 237268, 285700, 282251, 276002, 136915, 90216, 141024, 227241, 284513, 149940, 84728,
    33148, 101308, 243557, 285725, 31513, 243571, 285743, 243584, 243621, 227443, 264928, 259217,
    202614, 46835, 45086, 18854, 272156, 202729, 180041, 118902, 285755, 284174, 243712, 285764,
    245339, 244350, 115471, 115500, 162719, 239245, 216162, 227775, 178475, 252430, 202926,
    107168, 74299, 284232, 243802, 285783, 248513, 255937, 190433, 255965, 285796, 153831, 285815,
    101563, 228792, 234733, 171645, 69539, 210971, 285826, 285851, 228015, 285867, 211001, 285881,
    285892, 45511, 156332, 150678, 247915, 19965, 219031, 45668, 268068]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [204283, 30, 92295, 69901, 25306, 79153, 25344, 20101, 58964, 147, 25573, 47592, 8235, 91129,
    75812, 49453, 20270, 84762, 204303, 102643, 154029, 49462, 92342, 492, 49480, 118671, 36460,
    36348, 33277, 171824, 223960, 92318, 59353, 74734, 222355, 154574, 213071, 349, 39379, 217116,
    130985, 123772, 8372, 39475, 20574, 280361, 95475, 183642, 9030, 218104, 192629, 1213, 35204,
    184446, 185656, 25713, 8332, 79237, 8553, 75930, 192727, 36569, 9305, 165489, 107489, 38814,
    143735, 1228, 8455, 154786, 168279, 70925, 28693, 33209, 230406, 154337, 52221, 9656, 25442,
    154354, 82955, 76850, 157619, 222639, 237481, 137776, 60344, 145295, 132125, 59817, 184464,
    92543, 116225, 9952, 70806, 82425, 131117, 92711, 103107, 181510, 83118, 221605, 86223,
    271504, 22446, 21945, 11293, 41277, 163521, 137312, 3586, 169631, 107885, 120272, 109952,
    28730, 71673, 70791, 102837, 151212, 205988, 172152, 91409, 143132, 232195, 10312, 168934,
    33787, 32005, 239401, 77466, 54364, 168955, 92760, 154681, 54391, 23059, 71905, 281617,
    154933, 146176, 34051, 243964, 285918, 33559, 102067, 33759, 154985, 2494, 124719, 128358,
    105136, 199262, 131883, 83710, 97304, 151601, 236153, 103002, 261609, 147118, 40930, 112417,
    175376, 263215, 120784, 152589, 93797, 60105, 39525, 1429, 47293, 76122, 91348, 168795,
    243893, 246195, 198079, 101706, 169228, 194152, 34006, 205783, 10910, 230423, 21591, 22298,
    61911, 281597, 276493, 85736, 197000, 128410, 196411, 216327, 39929, 94619, 172282, 47452,
    152101, 110839, 111247, 51204, 179079, 169036, 86853, 34078, 229565, 221741, 108621, 2557,
    4865, 158286, 259596, 53886, 53905, 147048, 248161, 23512, 96533, 208201, 87034, 62390, 13357,
    175709, 281613, 283236, 63947, 97513, 197678, 37078, 41070, 281663, 219813, 159090, 159134,
    179362, 281705, 214776, 5353, 186423, 109662, 237219, 245507, 257972, 88524, 278395, 279639,
    235414, 233522, 204429, 250726, 67150, 155721, 244972, 155758, 244486, 44136, 138099, 47865,
    255234, 282162, 149436, 128762, 161705, 268578, 153550, 228924, 153621, 165154, 234374,
    285928, 234384, 282334, 99315, 46818, 117960, 128879, 202666, 230143, 285944, 150085, 123398,
    24984, 252631, 171592, 259239, 19557, 244384, 234678, 227912, 244751]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [36304, 25240, 69955, 70140, 35171, 33432, 75029, 94146, 70009, 35844, 20716, 142179, 114,
    228178, 76704, 8390, 198618, 36412, 21050, 76739, 135322, 31740, 9048, 224141, 102353, 94163,
    47229, 59758, 168070, 71705, 165473, 61481, 128256, 112413, 154142, 175753, 27459, 32332,
    240402, 85225, 1035, 60377, 27678, 52348, 168773, 221536, 80857, 172212, 11056, 120680, 86228,
    260671, 169545, 137795, 46065, 123633, 40546, 151585, 117050, 117059, 109592, 97139, 232389,
    194256, 224484, 37564, 83716, 117250, 285966, 175567, 156998, 223625, 179198, 281877, 43094,
    264261, 125991, 176945, 245056, 264777, 121182, 90538, 285976, 285986, 174698, 35047, 286007,
    91010]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [35862, 39180, 33432, 25465, 192610, 35171, 224069, 70009, 28354, 203202, 20716, 94146, 198005,
    25473, 20695, 75029, 25824, 114, 175, 9040, 25361, 33413, 76743, 94163, 198023, 1361, 151790,
    59876, 472, 224141, 123842, 60063, 39207, 224042, 25966, 116075, 144444, 221536, 52444, 75959,
    219441, 157666, 78047, 2787, 12314, 130000, 172621, 175753, 179198, 32332, 70463, 39857,
    39780, 212524, 94474, 171847, 49587, 205950, 243983, 100501, 221717, 53235, 151434, 53448,
    40546, 184350, 191237, 189949, 163351, 122596, 32950, 236070, 83716, 117241, 50232, 23621,
    97529, 41858, 200121, 64613, 23931, 176945, 286018, 215598, 165181, 167797, 90538, 68872,
    227392, 245379, 127864, 35047, 286043]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [36304, 25240, 35171, 33432, 224069, 184063, 94146, 28323, 35844, 25473, 20716, 20695, 33413,
    114, 75029, 76743, 28354, 8390, 198023, 36412, 228178, 20451, 70208, 31874, 94163, 25824,
    224141, 76020, 151790, 60063, 135322, 94382, 198005, 33230, 472, 49496, 102353, 59758, 71705,
    1361, 221536, 80457, 165473, 221717, 203610, 130000, 175753, 32332, 25611, 154772, 60377,
    71062, 39857, 59591, 144444, 53235, 172212, 120680, 40502, 86228, 61481, 128256, 40546, 10229,
    151585, 163351, 117050, 117059, 122596, 78047, 97139, 158054, 32950, 63169, 265415, 22590,
    37564, 83716, 48977, 117250, 285966, 111898, 179198, 125991, 176945, 245056, 264777, 262885,
    286059, 285986, 162828, 35047, 286007, 91010]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [69955, 33432, 35171, 35597, 70009, 28354, 76743, 70260, 75029, 95902, 94146, 20716, 35844,
    76704, 175, 20695, 8390, 135322, 9048, 49568, 224042, 240402, 472, 102353, 144444, 221536,
    112413, 30571, 130000, 93252, 32332, 47229, 25966, 94474, 165473, 208015, 39988, 80857, 3405,
    219441, 97139, 46454, 27678, 96193, 207302, 21155, 52654, 52348, 212524, 168070, 168773,
    205950, 137185, 124049, 151434, 11056, 260671, 189949, 146304, 117050, 109592, 32950, 3748,
    194256, 230710, 117241, 117250, 285966, 175567, 200121, 143264, 208971, 64972, 282956, 225813,
    281877, 271253, 286018, 44221, 264777, 121182, 68872, 227392, 153738, 285986, 286007, 91010]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30, 92295, 28277, 8111, 79153, 240034, 20101, 25465, 35862, 192610, 33434, 25573, 28354, 32238,
    92355, 75812, 49462, 203202, 123742, 25824, 76935, 76743, 211140, 175, 75029, 39207, 8372,
    36460, 51831, 198005, 51160, 224028, 492, 25361, 523, 224069, 28323, 25473, 20807, 33277,
    59316, 39298, 76729, 472, 85139, 39399, 27459, 150852, 107489, 192629, 28746, 118187, 39462,
    157526, 84866, 116075, 184464, 60063, 184446, 123747, 36569, 21220, 21386, 39780, 102388,
    21041, 75959, 166048, 205976, 118569, 223825, 52654, 38810, 93075, 151133, 9305, 70776, 70731,
    157619, 108604, 59876, 222639, 228252, 144444, 224179, 80457, 33341, 184953, 118311, 70463,
    21209, 154772, 145668, 52370, 109952, 70682, 82955, 36592, 21140, 94474, 52906, 171847, 77158,
    75930, 123842, 52444, 143735, 196907, 165461, 32463, 110099, 60344, 11289, 25966, 168773,
    9656, 49587, 102045, 218702, 151829, 96296, 21729, 144064, 169228, 185770, 232205, 109427,
    243983, 168932, 151434, 197000, 123627, 45844, 33559, 163351, 158080, 130000, 40991, 112506,
    40381, 86798, 112026, 39531, 48555, 213634, 217969, 70802, 52927, 9095, 31970, 156500, 258752,
    205950, 21591, 11001, 50042, 239401, 157892, 72566, 180637, 29211, 61325, 39929, 137800,
    71905, 248156, 154935, 94643, 231007, 163402, 189949, 243964, 10707, 86875, 74961, 108621,
    78047, 105077, 32950, 107650, 103373, 224831, 120754, 147173, 30571, 266764, 12564, 158120,
    76305, 169434, 224937, 179198, 224960, 274265, 27641, 30621, 47209, 104595, 1052, 85342,
    151169, 102837, 45973, 172152, 269346, 85638, 93581, 53200, 221717, 53235, 128410, 54370,
    119859, 216327, 216892, 184497, 84950, 2340, 77513, 36851, 61496, 72624, 85915, 180286,
    179079, 191237, 224352, 122596, 2557, 158561, 158328, 124696, 237636, 53872, 128358, 224485,
    3925, 225020, 55290, 50232, 111610, 55386, 13357, 208580, 26868, 50259, 104819, 111142,
    132095, 107987, 111737, 4405, 40930, 175370, 112417, 137357, 23621, 13541, 46422, 156466,
    197678, 86742, 81162, 104263, 231346, 29957, 13664, 37782, 54179, 41579, 185215, 23714,
    211409, 218779, 221860, 286067, 219859, 286093, 64613, 214823, 109379, 98274, 236257, 225720,
    286103, 164419, 5818, 87978, 285211, 65884, 148427, 170152, 286124, 286134, 73624, 230772,
    286158, 239969, 15857, 192158, 43620, 136405, 286164, 226320, 286018, 43812, 155758, 263521,
    6918, 261401, 266424, 187248, 272852, 31205, 133866, 272927, 269950, 286186, 283429, 128700,
    283979, 201883, 17363, 267528, 188799, 17528, 161843, 68872, 178151, 31551, 230143, 188188,
    150085, 267839, 79562, 244364, 115505, 127853, 286203, 286209, 150281, 244384, 285153, 227941,
    286043, 69566, 107318, 207692]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [204283, 25298, 147, 204303, 184045, 20270, 25611, 36637, 115831, 171824, 36348, 35204, 213071,
    92342, 8455, 184400, 168279, 92318, 100208, 151790, 33327, 224042, 8553, 39379, 1361, 60155,
    102067, 41277, 27516, 71673, 271504, 21945, 82316, 261609, 107885, 222448, 77338, 152589,
    33230, 9550, 27678, 118229, 151204, 52348, 95928, 217138, 145295, 33773, 205783, 230423,
    213483, 53365, 197062, 82294, 285918, 169036, 157666, 2494, 97165, 4865, 163924, 97304,
    229411, 4062, 244604, 193516, 232499, 175709, 136359, 97529, 104886, 284318, 244630, 286224,
    286254, 220567, 286260, 255234, 215598, 73952, 234064, 49235, 153550, 165181, 218056, 135095,
    171592, 248127, 227912, 244751, 107223]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [20085, 207105, 178, 20168, 69901, 272314, 47095, 136955, 184045, 203170, 154026, 25611, 136216,
    115831, 8593, 20340, 92304, 48369, 20368, 36637, 245963, 245792, 253508, 70698, 235683,
    239919, 179286, 59527, 247963, 168279, 104520, 244421, 188974, 61945, 51451, 109835, 79842,
    77369, 168835, 96246, 47393, 9219, 118221, 71009, 60439, 237494, 52199, 217138, 60363, 141341,
    60598, 83519, 40502, 281582, 110529, 23146, 121457, 206789, 157666, 97304, 229411, 4062,
    151617, 138771, 132068, 259321, 152585, 93252, 63553, 98736, 176909, 265336, 121010, 155761,
    244502, 260230, 127059, 135095, 248127]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [20085, 25298, 69901, 184063, 178, 91129, 136955, 204303, 25611, 115831, 79192, 36340, 171820,
    213071, 184045, 8332, 36637, 245792, 239919, 79842, 1361, 151790, 887, 207324, 100208, 109835,
    8455, 8553, 21678, 179286, 51451, 27516, 163122, 168279, 71673, 52894, 110169, 188974, 243893,
    230423, 61945, 152589, 93252, 33230, 77369, 116218, 247963, 118229, 70698, 70972, 110241,
    217138, 102849, 100477, 205783, 53522, 40502, 75386, 110529, 271504, 263760, 21945, 157666,
    221741, 97296, 229411, 4062, 244604, 77338, 168865, 63553, 5157, 218981, 98650, 244630, 27020,
    87992, 30988, 191958, 238539, 234064, 101417, 99752, 244549, 171592, 248127, 107223]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [20081, 204283, 25298, 204303, 20168, 47095, 8390, 36637, 136216, 154513, 171820, 203150, 8455,
    92304, 245963, 245792, 253508, 168279, 70698, 33327, 224042, 8553, 27516, 104520, 223074,
    179286, 219224, 9219, 60155, 52199, 217138, 60363, 102067, 82316, 107885, 138771, 229449,
    247963, 118229, 198683, 59622, 141448, 205783, 40502, 169036, 97304, 229411, 232499, 37078,
    152589, 100999, 124826, 284318, 240639, 98736, 176909, 249592, 153239, 265336, 237248, 103987,
    69293, 244549, 171592]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 92295, 79153, 240034, 25298, 20101, 25344, 35862, 192610, 39180, 33432, 147, 47592, 25573,
    184063, 204303, 91129, 8235, 75812, 49453, 33413, 28323, 49462, 114, 224069, 184045, 92318,
    224028, 25361, 76743, 492, 25824, 171824, 198005, 25473, 165419, 20451, 25611, 75029, 8372,
    79237, 184400, 59316, 39298, 20695, 51160, 36460, 94146, 95475, 8553, 39379, 59353, 36348,
    94163, 74734, 183642, 198023, 100208, 70208, 171820, 213071, 8455, 175143, 472, 168279, 1361,
    151790, 123747, 38814, 27459, 25564, 223960, 32682, 27516, 9305, 184464, 60377, 1209, 92422,
    60063, 110169, 166048, 33230, 116225, 107489, 39780, 59892, 123842, 143735, 118311, 154772,
    92543, 59591, 52654, 222639, 110245, 60244, 9656, 145295, 118569, 71673, 82955, 116075,
    151189, 165683, 228252, 144444, 52444, 75959, 60439, 165461, 80457, 36721, 180800, 52450,
    93075, 32005, 205783, 151133, 9550, 70925, 217969, 82425, 52348, 157619, 47732, 75930, 60344,
    94382, 198079, 221605, 232195, 54370, 21945, 33559, 33759, 41277, 147048, 97296, 229411,
    48977, 107881, 130000, 11591, 112026, 269079, 70463, 224141, 60473, 50905, 70802, 25966,
    102837, 94474, 59876, 95912, 243893, 31970, 61889, 205950, 101706, 151829, 169228, 109427,
    243983, 165735, 10312, 21591, 146776, 221717, 61911, 213483, 276493, 77466, 54364, 29211,
    54391, 39929, 53522, 61481, 85915, 71905, 271504, 163402, 219441, 243964, 157666, 221741,
    108621, 192839, 78047, 169631, 128358, 189835, 107855, 83710, 248161, 261609, 4062, 40930,
    175370, 263215, 22758, 40991, 169434, 172621, 175753, 29906, 152589, 179198, 51050, 224960,
    27641, 41584, 185201, 83388, 39525, 165489, 59692, 39857, 76122, 92711, 151204, 91348, 45973,
    171847, 205988, 72402, 266633, 224497, 102045, 172152, 91409, 143132, 144087, 274197, 230423,
    72566, 231808, 180637, 119859, 216327, 53448, 36851, 110839, 154933, 179079, 82294, 40546,
    191237, 169026, 224352, 163351, 137312, 122596, 53812, 97165, 158054, 2557, 32950, 158561,
    4865, 169074, 124719, 4899, 237663, 53886, 236070, 83716, 96533, 211282, 104819, 232499,
    244816, 107987, 111737, 4401, 222448, 244783, 23621, 156466, 72259, 111898, 197678, 121652,
    274265, 118624, 286285, 207207, 72310, 101023, 104263, 29957, 87145, 54179, 83934, 23714,
    218981, 32579, 22136, 169728, 78319, 281705, 164246, 98274, 109662, 176200, 225720, 286103,
    286297, 170060, 65884, 30988, 5931, 191949, 170152, 125538, 284598, 286124, 279639, 160478,
    286254, 137903, 286308, 191037, 286018, 155758, 6918, 238539, 266143, 28116, 286321, 43923,
    133858, 182944, 275322, 255234, 215598, 57773, 161705, 188799, 153550, 161843, 252355, 258507,
    268949, 78842, 58026, 275529, 165181, 234384, 218056, 106846, 178151, 248491, 46818, 150085,
    101417, 286349, 25028, 99752, 127853, 286203, 171592, 286354, 244384, 107223]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [36304, 204283, 25240, 58964, 20716, 25533, 130985, 154574, 20270, 218104, 92342, 36637, 35204,
    85236, 1228, 192629, 25442, 102643, 221536, 52221, 154029, 118671, 115915, 33277, 49496, 9030,
    184446, 76020, 76850, 137776, 83011, 349, 8332, 32332, 36412, 109952, 71062, 9952, 22186,
    71705, 53200, 40502, 152101, 146176, 22446, 253485, 163521, 2494, 22590, 37564, 199262,
    167235, 138959, 243921, 246285, 282162, 245056, 262885, 286059, 202666, 245379, 19557, 234678,
    162828, 244751]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [20081, 28277, 25240, 69901, 115850, 92355, 25465, 109775, 76935, 25533, 82830, 175, 239919,
    32238, 36637, 234889, 20807, 109835, 523, 245792, 115915, 163122, 85236, 21041, 196907,
    188974, 8332, 118187, 70698, 76022, 28746, 151434, 61945, 103373, 86742, 192629, 116218,
    21220, 145676, 21678, 84866, 1903, 237494, 102849, 53200, 239401, 61325, 84950, 40502, 2340,
    110529, 72624, 137800, 131445, 253485, 13664, 190781, 37782, 211409, 214823, 244630, 164419,
    27020, 148427, 266424]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [20081, 28277, 25240, 69901, 203153, 115850, 92355, 109775, 76935, 25533, 82830, 20807, 36637,
    218104, 234889, 20270, 515, 245794, 1228, 349, 109835, 163122, 85236, 21041, 144392, 115915,
    8332, 118187, 25442, 102643, 21678, 76022, 1653, 137776, 196907, 121634, 151434, 167235,
    103373, 86742, 49496, 116218, 163314, 84866, 85356, 1903, 85594, 83011, 188974, 237494,
    219308, 71798, 107631, 53200, 38961, 61325, 61945, 154922, 40502, 253485, 22590, 62341,
    246285, 253844, 83333, 265568, 13664, 119290, 87406, 214823, 244630, 164419, 148427, 200894,
    125964, 282162, 245056, 244537, 134723, 19557, 162828]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [204283, 69901, 28277, 28354, 92355, 25465, 20807, 32238, 20716, 36637, 92342, 35204, 175,
    20270, 234889, 203202, 33277, 163122, 1228, 32332, 28746, 221536, 95920, 184953, 11293, 86742,
    349, 76935, 118187, 184446, 137776, 224485, 103373, 39207, 192629, 36569, 163314, 60155,
    168795, 21729, 151434, 197000, 94619, 2340, 253485, 154985, 2494, 117059, 158299, 50232,
    77338, 97513, 64613, 284318, 214823, 244630, 286224, 230772, 155721, 282162, 149432, 36288,
    234678, 244751, 207692]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [204283, 92295, 25306, 25465, 25573, 28354, 70009, 147, 39207, 25806, 203202, 123742, 31673,
    76743, 49453, 20270, 114, 224063, 49480, 80403, 175, 8390, 228207, 192629, 95177, 92342, 8553,
    8455, 492, 224042, 33277, 472, 217488, 20956, 76729, 20695, 59491, 95902, 165430, 184400,
    39462, 217116, 280361, 107489, 118556, 25713, 27678, 75959, 52654, 102388, 36569, 184464,
    103089, 39475, 27516, 184446, 207302, 28746, 85456, 75930, 276355, 85194, 71673, 21155,
    116075, 25989, 230699, 77158, 123842, 60063, 110410, 205976, 142836, 151102, 102837, 94474,
    70731, 1098, 33590, 165473, 33327, 154772, 198770, 70682, 70806, 25966, 198683, 21386, 144444,
    95928, 52199, 60105, 109952, 116051, 59622, 230406, 60363, 203522, 207854, 175376, 118229,
    8934, 48526, 109972, 222639, 205988, 33773, 258752, 198079, 224497, 141448, 80857, 197000,
    77500, 71364, 80509, 271504, 22438, 221741, 102067, 41277, 97165, 286376, 23500, 2787, 223074,
    107885, 40930, 156708, 199688, 97529, 96781, 47211, 120272, 1052, 168070, 168773, 76957,
    168795, 31970, 205950, 1993, 96296, 243983, 168932, 230423, 21591, 239401, 54286, 203425,
    36215, 151434, 53365, 118344, 204726, 77476, 54391, 216327, 23059, 169281, 206080, 248156,
    154935, 146176, 34051, 45844, 82294, 219441, 166177, 285918, 154985, 110970, 119176, 229358,
    55878, 163470, 2494, 93465, 2527, 34257, 102107, 128358, 225005, 82316, 97304, 63851, 205099,
    151601, 163687, 23512, 103002, 224832, 175370, 30571, 158120, 112454, 224937, 80796, 37078,
    93252, 41048, 166086, 85579, 124182, 261624, 83118, 283521, 151860, 141497, 40443, 274197,
    33779, 205783, 192795, 53200, 146776, 136075, 128410, 196411, 197062, 286390, 224732, 119090,
    281582, 4861, 72624, 111239, 231007, 71964, 79393, 47669, 169036, 86853, 224352, 146304,
    199009, 62070, 78017, 100780, 230887, 230942, 175445, 163369, 163586, 32950, 3748, 204859,
    124688, 229393, 131859, 163924, 224758, 225020, 62341, 208201, 62390, 13357, 50259, 50272,
    232499, 175709, 229449, 82654, 111737, 112417, 281613, 46422, 156466, 111898, 86723, 203653,
    152589, 96789, 147692, 164032, 286408, 286429, 221819, 41858, 200121, 105873, 30914, 64613,
    284318, 246491, 263980, 225615, 276412, 274561, 244912, 283621, 98736, 231596, 282956, 206251,
    229711, 160261, 228505, 222260, 214062, 189386, 244136, 282961, 233354, 112863, 130050, 73569,
    245260, 286224, 117535, 286254, 229860, 233522, 286164, 286260, 140453, 245276, 155721,
    265483, 286018, 235446, 286443, 133776, 286449, 43812, 188656, 238665, 226668, 244659, 236405,
    233942, 282134, 244698, 244223, 195628, 138099, 7653, 282178, 17087, 245280, 44388, 17363,
    286479, 188799, 127053, 268578, 237248, 153677, 167791, 167797, 285928, 68872, 282334, 227392,
    243650, 117960, 202666, 31551, 227535, 153738, 69293, 45195, 284551, 24984, 24999, 284190,
    234605, 108480, 69394, 82401, 286491, 245379, 90849, 282436, 234678, 184817, 245411, 244751,
    243835, 243840, 285153, 273454, 282510]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [30, 69955, 58964, 20168, 73, 79153, 47592, 35862, 20101, 35204, 75812, 36456, 204303, 154029,
    49462, 70260, 8235, 76704, 36348, 118671, 95475, 92380, 84762, 245963, 92318, 9305, 82930,
    9656, 442, 39379, 9030, 70925, 154354, 38814, 104520, 145295, 349, 183642, 123876, 157619,
    28770, 52221, 77458, 55338, 132125, 130985, 74734, 154786, 92543, 47293, 28730, 82425, 131117,
    151212, 33209, 110097, 60344, 206715, 172152, 137185, 82490, 92760, 3405, 137312, 117241,
    62377, 175567, 96656, 75555, 130000, 97513, 59821, 39531, 96193, 35647, 48569, 76850, 237481,
    137776, 9990, 208015, 71781, 143132, 232195, 26491, 281597, 168955, 54370, 172282, 76253,
    163378, 152101, 152125, 136756, 87203, 156771, 77549, 229565, 72686, 108621, 109592, 184863,
    116638, 2557, 4865, 37422, 248161, 117250, 205930, 63947, 41016, 100694, 235126, 143264,
    179362, 147843, 148031, 242507, 245507, 113062, 282990, 204429, 223032, 16195, 155758, 282162,
    128762, 285051, 244530, 227062, 153550, 264859, 165154, 234384, 243675, 128879]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [30, 8111, 28277, 228148, 79153, 20168, 47095, 32238, 92355, 35862, 25532, 203150, 25473,
    224069, 36456, 20807, 136955, 25361, 27459, 693, 92380, 198005, 76935, 75029, 223825, 92304,
    51451, 118187, 118569, 104520, 59876, 143735, 21209, 168279, 38810, 82930, 55338, 211140,
    157526, 9953, 9182, 143755, 48066, 217138, 62381, 130000, 86742, 112620, 70463, 21220, 145668,
    247963, 74738, 52906, 52444, 32463, 110099, 118311, 172152, 109427, 137800, 108621, 179286,
    55386, 151660, 137357, 235560, 112506, 39531, 47293, 70776, 213634, 36592, 21140, 91348, 9095,
    228252, 60344, 184953, 151829, 169228, 192736, 180637, 61309, 29211, 76249, 2340, 156771,
    10707, 222400, 181709, 137337, 122596, 117126, 2557, 86949, 103373, 244766, 224831, 205928,
    104819, 4405, 23641, 131985, 136138, 81162, 154199, 100694, 214823, 240639, 236257, 242507,
    286134, 239969, 192158, 223032, 197163, 47865, 283979, 285051, 243312, 153550, 150085, 24961,
    271426, 153812, 227941]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [30, 58964, 79153, 47592, 33432, 20101, 192610, 39180, 92355, 75812, 35862, 49462, 75029, 20807,
    204303, 154029, 36460, 35204, 25824, 25770, 8235, 25473, 118187, 36348, 224028, 8372, 143735,
    25361, 198005, 92318, 39379, 74734, 349, 9030, 38814, 52444, 9656, 70463, 183642, 157526,
    21209, 9305, 168279, 70925, 145295, 77466, 12314, 86742, 118671, 39857, 213634, 82425, 157619,
    59876, 228252, 137776, 32463, 60344, 118311, 78047, 169631, 224485, 248161, 222448, 136359,
    97513, 136138, 112506, 81162, 198023, 70776, 165489, 59692, 82955, 21140, 39780, 151204, 9095,
    102045, 166633, 101706, 151829, 172152, 143132, 169228, 232195, 109427, 157892, 213483, 39929,
    3428, 122414, 172282, 2340, 152101, 281617, 179079, 191237, 10707, 163351, 108621, 122596,
    271280, 2557, 228418, 4865, 3722, 158299, 86949, 204307, 83710, 229411, 50232, 55386, 13931,
    224831, 72857, 193516, 147173, 107987, 4405, 130000, 137357, 263215, 120784, 179198, 143264,
    214823, 240639, 236257, 207508, 281889, 286134, 230772, 192158, 197163, 220567, 155758,
    244486, 44136, 47865, 282162, 283979, 73952, 234064, 161705, 153550, 264859, 165181, 234384,
    150085, 134987, 234586, 127864, 178596, 227912, 227941]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [8111, 69955, 58964, 75, 20101, 20168, 47095, 25770, 118940, 203150, 154029, 206558, 25532,
    92355, 20807, 25361, 25473, 136955, 92304, 207696, 349, 76943, 70260, 118187, 230854, 92380,
    76704, 9030, 9182, 224028, 118671, 245963, 30008, 70776, 143755, 74738, 48066, 38896, 55338,
    93271, 95870, 157526, 21209, 21140, 131117, 82930, 28770, 192771, 52444, 224179, 137776,
    116094, 9988, 23026, 76253, 252260, 62381, 86742, 242234, 112620, 109883, 247963, 52810,
    102412, 96042, 52906, 231981, 79274, 206715, 151381, 172154, 110578, 29225, 3428, 84950,
    120689, 72686, 116638, 79995, 179286, 55386, 96656, 136138, 59821, 116225, 1429, 47293,
    224118, 36592, 35647, 48569, 21411, 102738, 118963, 32463, 166633, 151829, 232195, 86811,
    11014, 213659, 53235, 180637, 61309, 92760, 168097, 74937, 2286, 71390, 2340, 53025, 152101,
    152125, 154959, 116494, 156771, 229317, 10747, 62106, 184863, 93671, 86949, 55190, 97351,
    63330, 152336, 112385, 63404, 205928, 41016, 81162, 235126, 143264, 214823, 242507, 155470,
    225821, 79514, 225945, 170327, 15493, 286506, 284391, 223032, 197163, 286519, 226616, 47865,
    235519, 153550, 221306, 24961, 115486, 153812, 90968, 228821]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35, 25298, 207105, 25424, 75, 192617, 25313, 165446, 74562, 91147, 213929, 118940, 70011, 157,
    25532, 203158, 49453, 206558, 93271, 70260, 123742, 92328, 92304, 217033, 20586, 27380, 76704,
    31898, 145148, 75852, 31700, 237446, 74653, 472, 80413, 8527, 515, 59124, 8431, 192698,
    118552, 32386, 85297, 175174, 212067, 165430, 28530, 181816, 109871, 95870, 70718, 21551,
    204532, 231909, 50025, 198717, 82919, 237459, 237030, 224147, 1412, 3088, 9182, 143747, 52710,
    71673, 165698, 25966, 36645, 48526, 91502, 29106, 116094, 52267, 237481, 52228, 52477, 48066,
    60211, 85615, 282541, 60076, 119826, 240488, 166485, 21085, 224118, 240178, 9398, 80474,
    189029, 79663, 79936, 33624, 52571, 93427, 52221, 9656, 59821, 151049, 50905, 70680, 70941,
    185694, 9988, 36700, 224143, 232067, 100340, 141289, 266600, 110362, 91301, 70787, 96042,
    39689, 25989, 79693, 185634, 9809, 28909, 21246, 228225, 253534, 155084, 27403, 120071,
    116312, 151359, 83118, 131277, 179062, 77876, 54286, 53274, 199153, 46046, 236586, 53025,
    2452, 206094, 119134, 229551, 54496, 3539, 237523, 11267, 181709, 53112, 278011, 72402,
    151335, 102714, 137172, 165716, 41197, 259296, 145751, 145761, 192795, 230725, 151918, 72566,
    154883, 29506, 27769, 144608, 110602, 85731, 2122, 61309, 224533, 286532, 10393, 204724,
    22379, 237587, 182261, 232038, 189913, 1878, 10616, 91572, 155273, 156771, 30208, 11289,
    239389, 123429, 185785, 230885, 71513, 142718, 54757, 108935, 163466, 231296, 3654, 112286,
    136975, 158319, 131828, 72779, 230522, 163687, 97351, 81039, 48171, 152336, 237685, 152432,
    40914, 207012, 102183, 147418, 37782, 37808, 218978, 97757, 31970, 50157, 237568, 72518,
    110479, 12993, 197565, 259549, 22319, 92572, 77078, 128300, 53365, 158507, 29225, 211218,
    155214, 190580, 71123, 71429, 203576, 151509, 219166, 266641, 30149, 152125, 180427, 95318,
    87203, 10206, 33737, 188435, 284258, 154985, 216413, 94686, 32021, 80886, 172450, 100841,
    230283, 117001, 124324, 86016, 109596, 117095, 13218, 222432, 63153, 3642, 34214, 129371,
    3722, 229288, 97217, 168486, 34233, 224739, 224758, 36172, 62329, 245472, 47493, 249186,
    47516, 63330, 55365, 78147, 26847, 62417, 180466, 4109, 194332, 219474, 29895, 2844, 225046,
    107975, 179151, 63382, 50127, 51035, 163970, 96664, 186066, 144546, 82032, 186121, 78237,
    55468, 239943, 63573, 95405, 12894, 54169, 41579, 117454, 56082, 172176, 61251, 146014,
    130497, 286546, 152026, 136660, 61335, 151467, 123921, 29049, 116494, 116281, 26763, 136333,
    111390, 103157, 166743, 137316, 230486, 117114, 116638, 79970, 55926, 3748, 63187, 104758,
    111516, 248310, 30430, 2683, 189811, 276383, 276749, 128436, 80936, 236789, 46327, 183748,
    13390, 40792, 79909, 103484, 4323, 152458, 225056, 136338, 55497, 96910, 190634, 64012, 53189,
    11149, 80509, 22516, 62087, 167140, 54716, 71549, 158076, 63404, 34392, 286573, 235775,
    236801, 225146, 14115, 91765, 237866, 272439, 141731, 91785, 237919, 237926, 64322, 283558,
    87548, 284299, 41854, 235126, 237946, 159116, 286577, 167399, 197692, 49669, 14307, 237968,
    238006, 223738, 238026, 5260, 286594, 179397, 238032, 256073, 78391, 280597, 249451, 155418,
    214870, 219965, 282900, 276596, 190059, 35780, 98336, 225588, 238134, 148031, 286619, 84187,
    194066, 167508, 5737, 193385, 236296, 238154, 65814, 286638, 47550, 170068, 246603, 283649,
    88034, 235889, 148426, 98878, 88090, 280777, 148447, 82559, 42659]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [284598, 268719, 144803, 246654, 250334, 286654, 228505, 225945, 286661, 233343, 15548, 286672,
    186758, 136373, 235348, 286238, 128526, 286689, 238217, 193005, 197784, 278395, 259783,
    238293, 119369, 84311, 284644, 228566, 261276, 240882, 229829, 281975, 286706, 286721, 285522,
    233532, 238348, 215208, 140204, 286750, 6635, 238377, 195097, 286762, 279192, 286772, 140346,
    142982, 286788, 286801, 218378, 233680, 82604, 238485, 238540, 238570, 238604, 155808, 286823,
    284422, 226558, 67416, 180325, 140606, 170711, 283831, 173136, 286847, 233782, 238665, 76439,
    161129, 238684, 283858, 244659, 226694, 228623, 16586, 252972, 238691, 126702, 144276, 286856,
    239697, 16679, 284490, 286873, 284509, 34727, 134185, 184250, 238762, 238793, 226908, 238863,
    272945, 44112, 255185, 195605, 275341, 57595, 282132, 283412, 283097, 261207, 165620, 138082,
    275351, 259362, 281142, 286891, 149327, 286898, 122899, 126882, 183040, 286924, 284013,
    114529, 140923, 7670, 220894, 236758, 161634, 123686, 24695, 187730, 286936, 267595, 215706,
    195876, 286957, 195903, 149930, 286973, 286984, 287001, 171185, 58081, 119957, 128797, 287019,
    273274, 212257, 18096, 287024, 227297, 18114, 219072, 287049, 259474, 227360, 188052, 221185,
    284709, 178134, 238998, 103945, 239033, 239046, 227391, 231142, 252622, 18558, 239062, 215980,
    58553, 210653, 287061, 18713, 259038, 44977, 128879, 119694, 18868, 106972, 58598, 255893,
    221304, 239129, 24929, 227615, 239180, 45195, 99627, 239184, 99690, 102286, 101525, 239226,
    99762, 230176, 239237, 282407, 82401, 230236, 167940, 135118, 252430, 178551, 287080, 180208,
    166453, 47023, 239280, 128129, 196296, 228072, 239321, 228114, 69799, 183615, 239347, 234836,
    45608, 190534, 19965, 47057]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 35099, 204283, 20101, 20168, 47097, 49821, 58964, 154041, 84762, 115792, 69965, 31740,
    224063, 69932, 171, 230854, 35138, 82263, 198529, 107448, 8553, 196914, 175152, 20956, 222351,
    76772, 349, 231902, 156684, 542, 85159, 311, 115895, 93010, 39462, 21399, 33209, 197467,
    96193, 74592, 405, 50741, 203255, 30008, 8934, 230406, 86133, 26050, 27678, 47293, 102412,
    145520, 93407, 74818, 192712, 85440, 151227, 61188, 60816, 145698, 287095, 116416, 217679,
    145614, 116239, 1429, 60112, 142677, 59622, 52426, 38888, 32794, 151082, 27726, 259488, 10272,
    169518, 91248, 91265, 172245, 61043, 74771, 75345, 163378, 40190, 72000, 205076, 137946,
    78105, 27888, 96529, 241981, 4996, 104245, 229441, 1016, 1052, 154786, 47229, 49982, 52844,
    1302, 1071, 27570, 85456, 21723, 154874, 74897, 261086, 246089, 120053, 216389, 23044, 189216,
    1844, 53560, 208446, 96995, 63107, 138422, 118746, 173987, 214330, 124643, 2469, 41281,
    184849, 3669, 182054, 163875, 100919, 287108, 54031, 107869, 23512, 103002, 254077, 35358,
    96575, 240272, 232175, 103011, 33917, 253384, 282782, 194362, 111194, 218586, 231361, 272289,
    236844, 232736, 229653, 282795, 236256, 147993, 5608, 242507, 188656, 226608, 173165, 251022,
    281026, 170944, 57486, 272961, 126775, 134317, 7539, 233993, 17025, 234003, 177528, 177561,
    277242, 74023, 34797, 187685, 165670]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [20180, 35163, 31673, 8163, 218, 49516, 8390, 33304, 240073, 32693, 206503, 95177, 218104,
    25465, 154029, 25384, 79669, 184442, 207889, 95828, 52860, 96008, 764, 165473, 79312, 52108,
    116326, 52689, 166086, 25647, 28730, 123876, 3112, 218182, 48600, 146366, 87034, 83752,
    108964, 8712, 1407, 131117, 39804, 203388, 1910, 60529, 71290, 116437, 78017, 96452, 186049,
    55305, 184107, 235754, 21603, 236623, 249966, 159125, 78372, 159420, 143420, 95569, 161529,
    283886, 187562, 283428, 283496]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [35163, 31673, 332, 488, 145170, 8390, 224042, 1098, 25465, 32720, 240073, 118963, 32693,
    228207, 184442, 91182, 95902, 108576, 20830, 247963, 21155, 76729, 151102, 116326, 166086,
    36592, 9106, 166607, 138169, 151844, 221767, 199269, 81946, 47715, 27711, 91336, 218182,
    203388, 32463, 2286, 37223, 145840, 116437, 61605, 3762, 29832, 208299, 102944, 55190, 83752,
    168181, 4246, 235002, 235754, 107986, 239574, 248881, 240610, 139504, 106192, 98524, 287124,
    144290, 89684, 201742, 44339]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [31673, 488, 145170, 218, 224042, 1098, 8390, 240073, 145194, 118963, 25384, 95177, 79669,
    154029, 228207, 108576, 76729, 79312, 166086, 25647, 28730, 52860, 21155, 3112, 165473,
    208015, 94193, 274197, 145840, 96965, 87034, 60471, 1407, 145644, 47340, 91336, 123876,
    131117, 33980, 168070, 1910, 71290, 78017, 96452, 2581, 29832, 13293, 206423, 55305, 232463,
    83752, 2816, 184107, 249966, 248881, 5353, 84086, 98524, 143420, 182759, 262396, 95569,
    283065, 144290, 201742]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [35163, 48320, 332, 218, 49516, 32693, 32720, 79312, 240073, 184442, 118963, 25465, 79669,
    20830, 52689, 26087, 764, 95828, 52108, 25647, 52860, 28754, 131401, 76729, 116326, 138169,
    199269, 247963, 145644, 47715, 27711, 91336, 218182, 203388, 48600, 1910, 30064, 2286, 136313,
    37223, 116437, 119180, 234969, 86039, 3762, 29832, 37544, 55190, 97317, 55305, 146366, 108964,
    63360, 4246, 155287, 184107, 235754, 21603, 287148, 240610, 139504, 280694, 144290, 89535,
    244181, 50566, 283428, 283496, 201742]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [35099, 20119, 20153, 228148, 20168, 69965, 115792, 92355, 27309, 25465, 171, 154041, 141161,
    20368, 283, 75905, 47112, 31673, 211140, 104156, 26044, 224063, 488, 25402, 184442, 240075,
    328, 32682, 8841, 76772, 240081, 206989, 47994, 611, 35138, 76729, 156684, 28571, 118963,
    51630, 230876, 28525, 248220, 79616, 224166, 123822, 39720, 91182, 79870, 224042, 463, 39462,
    95902, 36592, 110047, 31952, 95928, 287161, 8415, 166086, 203388, 31745, 39499, 95273, 9162,
    887, 180807, 52249, 228866, 228207, 81946, 32720, 29086, 94433, 247963, 80232, 203255, 1429,
    47293, 26066, 21155, 76969, 85470, 166607, 47209, 145668, 110055, 93405, 198683, 203491,
    85440, 218180, 21411, 9106, 239372, 32463, 189983, 287176, 60013, 151102, 26050, 76106, 31917,
    71073, 49982, 218207, 27711, 131798, 60774, 283521, 172247, 216884, 137091, 224345, 146220,
    230908, 55823, 224709, 269342, 60105, 52672, 1391, 198626, 27678, 151143, 102665, 142677,
    21140, 39549, 91336, 52654, 21285, 76957, 60735, 86811, 4831, 172262, 94543, 116437, 172012,
    130568, 121726, 110816, 154959, 168998, 21922, 172314, 240231, 86853, 146964, 36884, 83648,
    221767, 40680, 27888, 124941, 124754, 55420, 152258, 108984, 4246, 235002, 249926, 194362,
    111194, 104863, 158462, 21646, 252516, 72353, 13664, 224672, 232350, 208244, 121693, 21369,
    93053, 131349, 137120, 151860, 138391, 198897, 185716, 131173, 2286, 116416, 37223, 2340,
    145840, 281582, 110531, 217257, 260769, 11234, 228351, 189949, 169036, 60652, 146243, 53674,
    62154, 30331, 93643, 184849, 136114, 228421, 62204, 240817, 93671, 30376, 212631, 77553,
    141582, 86965, 204690, 55190, 55218, 33865, 79422, 111610, 41774, 103408, 248846, 55386,
    111637, 26859, 199283, 13357, 217196, 204334, 249515, 257744, 239491, 12424, 152396, 11480,
    158429, 287198, 229441, 138992, 281640, 124957, 225082, 188497, 231011, 269360, 224960, 77748,
    29406, 51078, 241647, 23689, 280505, 41148, 272278, 27003, 168196, 93886, 97927, 78354,
    287213, 219933, 166268, 225456, 284331, 159482, 225573, 144380, 106192, 98524, 283591, 139658,
    33056, 287227, 139698, 106461, 88072, 176564, 15249, 251958, 95689, 231043, 66061, 57486,
    283946, 57608, 287236, 233993, 201742, 134408, 44339, 287253, 34797, 129773, 284061, 177842,
    187902, 285243, 271828, 114983, 149940, 58062, 99283, 234403, 247569, 196785, 227510, 150043,
    190406, 150131, 69214, 222900, 221316, 276464, 79060, 27187, 239868, 108463, 227698, 230198,
    69394, 234611, 180105, 284209, 115556, 279056, 287266, 239877, 241676, 231407, 163086, 287281,
    100185, 228850]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [204283, 8553, 31740, 70033, 175152, 202, 198529, 8390, 257653, 50741, 115895, 542, 192712,
    145170, 224069, 70225, 244407, 145570, 28969, 8779, 8588, 27570, 21399, 9711, 21444, 76811,
    405, 108576, 240105, 49801, 116239, 102412, 74849, 205976, 61188, 60560, 72686, 37056, 1052,
    217679, 25942, 145520, 31798, 76007, 39614, 151227, 151844, 154874, 240143, 61043, 189216,
    199173, 40190, 241349, 96174, 46099, 240249, 72000, 63107, 138422, 254025, 2469, 240147,
    204802, 34257, 100919, 37544, 80920, 199269, 93755, 223074, 203622, 105225, 107885, 229439,
    168181, 152354, 232175, 253384, 107986, 214547, 229653, 250112, 242507, 89535, 283923, 50566,
    287297, 234003, 81626, 165670, 236019, 18510, 211748, 18846, 255887, 167970]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [81876, 51542, 8111, 224028, 28277, 204108, 35556, 94363, 20395, 95883, 51831, 79171, 118187,
    51843, 8614, 20224, 79842, 8588, 28554, 27520, 48320, 198621, 145558, 157600, 203622, 47095,
    39228, 207912, 109992, 74849, 52938, 1317, 33970, 21401, 28589, 52199, 243983, 60560, 183685,
    3261, 27833, 10685, 231328, 224410, 13111, 254025, 214347, 53818, 34257, 78125, 223074,
    230964, 14194, 285277, 196577, 185310, 255887, 184833]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [51542, 8111, 35556, 224028, 20273, 69989, 168021, 204108, 202, 52006, 20395, 95883, 47095,
    118187, 79842, 207947, 76743, 79171, 51831, 145170, 123747, 8614, 8588, 157600, 27520, 21444,
    52199, 107885, 74618, 33970, 9711, 205976, 199173, 129410, 240249, 2581, 203622, 232189,
    12865, 54179, 39228, 224069, 1052, 9219, 76834, 74849, 52938, 1317, 52754, 151227, 21401,
    145558, 28589, 52155, 47233, 274197, 243983, 183685, 48763, 145838, 163378, 29276, 231831,
    13111, 204802, 33827, 34257, 100919, 230497, 86949, 199269, 93755, 223074, 29974, 83965,
    214547, 14194, 235193, 285277, 196577, 283923, 287297, 268664, 240008, 215921, 287312, 69854]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [81876, 204283, 51540, 224028, 70033, 20273, 95883, 79171, 102562, 48320, 198529, 28554, 28969,
    35157, 94363, 27570, 9711, 52199, 244785, 39614, 107885, 39228, 198621, 1548, 192712, 76007,
    21401, 145558, 96075, 145570, 243983, 240143, 10685, 46099, 254025, 204802, 2659, 78125,
    223074, 203622, 37056, 229439, 214547, 191516, 241031, 249566, 185310, 255887]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [35099, 20119, 217016, 20168, 47095, 69955, 92355, 70033, 27309, 141161, 31673, 175, 39187, 202,
    69932, 8390, 198478, 224063, 145170, 8555, 47114, 488, 115895, 224042, 184446, 91182, 231187,
    69989, 228207, 39475, 32740, 542, 79630, 52006, 123747, 76729, 257653, 76743, 207947, 283511,
    9711, 39462, 95902, 79274, 235536, 32682, 39499, 59622, 168070, 118963, 95928, 79870, 95122,
    247963, 47293, 166086, 198666, 85456, 9367, 165786, 1098, 21444, 70633, 116239, 35647, 198683,
    85440, 21411, 166607, 204630, 168441, 108576, 26050, 102412, 151227, 32463, 76811, 28969,
    60105, 47211, 1429, 74849, 91336, 21155, 59635, 52199, 235008, 151102, 27678, 145520, 8934,
    52654, 38875, 52754, 76949, 205976, 52450, 60774, 1844, 110531, 29578, 137091, 122522, 241349,
    72686, 2581, 223074, 107885, 79294, 1016, 1052, 145614, 9694, 138383, 61188, 143117, 154874,
    194156, 61043, 26588, 37223, 189216, 145840, 172002, 163378, 259574, 194250, 154959, 41241,
    189949, 96174, 79393, 86853, 166564, 22537, 138422, 199636, 234991, 93671, 102944, 175484,
    221767, 87312, 12424, 112385, 108984, 282782, 23689, 112024, 54179, 232365, 272278, 214247,
    121693, 93053, 27726, 131349, 261624, 22965, 141448, 21723, 283521, 274197, 198897, 2286,
    281582, 231007, 21922, 246250, 47669, 169036, 146243, 219588, 53682, 208446, 211356, 240565,
    137946, 232212, 224584, 97111, 2469, 184849, 204802, 242157, 4874, 37422, 3762, 29832, 34257,
    100919, 194260, 33845, 131859, 62286, 86965, 55190, 97304, 242175, 2777, 282765, 55318, 33902,
    103002, 55338, 105225, 26859, 257172, 241980, 55420, 35358, 50879, 37624, 232175, 77701,
    229449, 253384, 281640, 225086, 252516, 179208, 175762, 180310, 269342, 83965, 116766, 64183,
    81254, 87470, 208829, 239574, 248881, 240610, 219877, 242461, 287340, 104302, 219933, 229653,
    166268, 225456, 284331, 235193, 225615, 250112, 164284, 284337, 98524, 242507, 226608, 173161,
    182759, 281026, 113879, 283032, 228653, 287345, 89257, 134110, 262450, 34738, 247252, 283923,
    57632, 183952, 7539, 287368, 38265, 47865, 262525, 265965, 287377, 282178, 81626, 149449,
    266233, 236776, 149940, 240008, 234374, 287395, 215935, 68982, 287312, 234416, 69180, 192485,
    69214, 117989, 284551, 227669, 241594, 227698, 230198, 69394, 234611, 227775, 115537, 216861,
    69628, 287421, 163086, 287281, 240544]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 204283, 114, 20101, 25384, 230854, 84762, 58964, 107448, 31740, 8243, 311, 32720, 76772,
    102546, 20956, 156684, 154029, 95800, 231902, 82263, 175152, 349, 48569, 157600, 70981, 95177,
    33277, 198529, 240073, 32794, 8455, 217679, 142677, 70806, 123876, 131117, 33209, 198079,
    86133, 172247, 2263, 154693, 120272, 154786, 203255, 151143, 27570, 38888, 165473, 259488,
    60816, 169518, 120449, 40190, 119176, 78017, 13111, 63107, 229358, 54703, 124643, 232234,
    96452, 3669, 62204, 167310, 41353, 13293, 86949, 54031, 12294, 124941, 188367, 117372, 185953,
    194362, 111194, 142957, 188987, 106000, 287428, 215374, 282080, 126775, 233993, 74023, 187685,
    149493]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [51542, 228148, 114, 154041, 204108, 74618, 211140, 79171, 25465, 104156, 283, 20956, 32720,
    224069, 28571, 25402, 118187, 248220, 157600, 156684, 240075, 28525, 31952, 224028, 229219,
    95177, 52810, 151143, 213634, 218207, 76969, 29445, 47233, 287161, 228866, 217488, 145668,
    109952, 27711, 47352, 33970, 21401, 9106, 230693, 9886, 10047, 180807, 86811, 110689, 2340,
    146220, 173858, 79422, 124762, 116218, 60013, 1391, 80232, 203255, 21369, 36592, 1317, 231981,
    94202, 183685, 124599, 172247, 120453, 22429, 60652, 71487, 146964, 224410, 13111, 54703,
    62154, 228421, 30376, 212631, 179107, 144670, 37049, 86949, 33865, 185794, 111610, 124941,
    229439, 208244, 41148, 83914, 214547, 106000, 281344, 133929, 226655, 282080, 235911, 215443,
    89466, 50520, 281155, 233993, 271828, 287452, 50679, 190406, 256439, 231407, 153950, 247915,
    100185]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [228148, 20101, 114, 49823, 25384, 204110, 31740, 106, 230854, 20551, 212482, 82263, 74618,
    107448, 349, 224069, 116003, 118187, 8243, 25402, 311, 198529, 102546, 131117, 20956, 31810,
    157604, 230406, 229219, 91515, 206320, 217488, 240075, 52810, 47330, 70806, 29453, 9886,
    36207, 33341, 74845, 154693, 8455, 109952, 52694, 48569, 20999, 21483, 173858, 36884, 224410,
    188452, 32950, 124762, 158627, 78209, 237762, 83918, 95177, 120272, 60473, 47229, 198770,
    36592, 21140, 21386, 110386, 33980, 38888, 224497, 93558, 60816, 169518, 137204, 86811,
    172247, 120453, 23059, 146905, 22429, 54570, 224371, 229565, 221741, 175305, 71487, 119176,
    218116, 3669, 100933, 185920, 13293, 86949, 11457, 48137, 111567, 46152, 185794, 232463,
    40731, 229439, 152428, 2946, 208244, 13682, 23714, 214823, 270008, 233993, 74023, 187685,
    220952, 255880, 197878, 234605, 153892, 150665, 228108, 247915]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [204283, 228148, 20101, 154041, 115792, 230854, 283, 31740, 25465, 82263, 32720, 224069, 349,
    198529, 35138, 405, 76772, 244407, 20368, 231902, 156684, 175152, 8779, 21399, 239372, 91515,
    287161, 189983, 240073, 80232, 230406, 203388, 74845, 203255, 33980, 32794, 9106, 230693,
    217257, 72000, 63107, 167310, 111194, 60013, 217679, 1391, 25942, 151143, 76106, 142677,
    49982, 96193, 192712, 36592, 1302, 21140, 27711, 27570, 76007, 38888, 218182, 131798, 86133,
    86811, 172247, 216389, 40190, 146905, 168998, 22429, 11234, 54570, 146220, 240231, 229565,
    61605, 93643, 3669, 62204, 204690, 33865, 27888, 79422, 124941, 124754, 229439, 199283,
    211282, 235002, 103011, 117372, 194362, 93886, 281344, 287124, 170944, 235907, 283203, 126775,
    287297, 233993, 134408, 44339, 74023, 34797, 187685, 165670, 129773, 18510, 18846, 150131,
    234607, 99788]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [35099, 204283, 20121, 228148, 20168, 35157, 69965, 115792, 154041, 171, 70033, 25465, 48320,
    20368, 8553, 35138, 224063, 35907, 28316, 20958, 198529, 184442, 175152, 47112, 76729, 31745,
    405, 231902, 94433, 91182, 488, 50741, 32720, 76772, 81946, 50786, 611, 240073, 70229, 8415,
    463, 156684, 123822, 197467, 118963, 287161, 332, 244407, 28969, 39462, 542, 240105, 20830,
    145570, 28754, 36137, 93010, 28525, 116239, 9106, 203388, 244785, 52249, 29086, 70289, 8779,
    217679, 80232, 26050, 192712, 21399, 247963, 27678, 47715, 102412, 8934, 27711, 27570, 85440,
    26087, 189983, 1052, 203255, 21369, 52689, 76106, 36592, 52426, 26355, 32794, 218180, 76957,
    76969, 79894, 121726, 287176, 46099, 168181, 4246, 142836, 60013, 1391, 25942, 151102, 145614,
    92536, 151143, 145520, 93407, 218207, 91336, 76007, 39614, 151227, 38888, 21411, 60782, 60560,
    172245, 61043, 74771, 110777, 163378, 260769, 110816, 168998, 21922, 111278, 77546, 10706,
    231328, 72686, 221767, 199269, 27888, 96529, 103408, 124941, 241981, 249515, 96575, 83782,
    193274, 52672, 121693, 31798, 102657, 142677, 49982, 1302, 21257, 39560, 204619, 21285,
    151082, 96075, 85470, 32505, 151844, 138391, 198897, 60918, 172262, 116416, 37223, 23044,
    189218, 116437, 131343, 217257, 40190, 11234, 121481, 241349, 82294, 240231, 169026, 86853,
    60652, 229565, 110970, 230922, 53682, 272398, 72000, 173987, 30331, 2469, 93643, 204802,
    62204, 182169, 30376, 34299, 93491, 2659, 62286, 141582, 37544, 204690, 232430, 93755, 107869,
    33865, 30500, 223074, 87312, 107885, 229439, 217196, 143635, 108984, 11480, 235754, 152428,
    175358, 253384, 117372, 249926, 282782, 194362, 111194, 214547, 287463, 93886, 237135, 219933,
    229653, 237178, 254266, 225456, 5559, 250112, 139504, 281344, 182750, 287124, 251022, 281026,
    170944, 235907, 215443, 135679, 247252, 57486, 144290, 89535, 244181, 50566, 287297, 233993,
    201742, 234003, 44339, 277242, 229990, 34797, 81626, 165670, 162258, 229061, 18510, 196785,
    121300, 213443, 190406, 221345, 287475, 276464, 210759, 35035, 239868, 287502, 167970, 279056,
    239877]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 49821, 58964, 84762, 51787, 230854, 115824, 196914, 32693, 184416, 52108, 85159, 218, 311,
    82263, 49516, 74592, 193257, 131401, 29024, 102562, 30008, 52860, 32463, 251901, 69932,
    116326, 1429, 74818, 1071, 118253, 230406, 203306, 21723, 154874, 91248, 216389, 75345, 54723,
    3669, 78105, 55305, 63360, 239491, 4996, 155287, 184107, 33917, 21603, 229441, 287507, 280694,
    126775, 57724, 187685]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [81876, 51540, 59939, 31673, 211140, 75905, 95902, 39228, 203306, 20273, 102562, 228207, 240081,
    47209, 1429, 31917, 26066, 51204, 261602, 198621, 108883, 47293, 1626, 131401, 71973, 128273,
    117126, 78125, 203622, 241031, 84113, 284331, 159482, 231167, 185310, 255887]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [51540, 145170, 31673, 211140, 228207, 95928, 85159, 74592, 82263, 95902, 47209, 198478, 137091,
    47293, 166607, 29026, 51204, 59622, 230406, 154874, 74897, 131401, 2286, 216389, 157643,
    94543, 138422, 167310, 34257, 33845, 55338, 105225, 13357, 54070, 204334, 226608, 133929,
    126637, 283923, 7539, 89684, 287395, 234416]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [81876, 51540, 51787, 196914, 59939, 32693, 39228, 211140, 240081, 193257, 102562, 116326,
    52860, 203306, 131401, 9305, 108883, 165494, 1071, 230406, 45910, 71973, 128273, 54723,
    184563, 54885, 117126, 167310, 35713, 241963, 203622, 261602, 54070, 241031, 214621, 152855,
    278981, 255887, 34928, 188198]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,0,3) (2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,0,3) (2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,0,3) (2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (1,0,3) (8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (1,0,3) (4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (1,0,3) (2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo3.R02.PosX
