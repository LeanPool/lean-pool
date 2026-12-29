/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R02Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R02.PosX
/-- Packed bitset 0 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask0 : Nat := sunMask% [
  "fcff65f6ffc4fcff64f4ff65f4ff44f4fff4f5ff55f6fff6f4fffcf4ff44f5ff44f7fff6f4ffd4f6ff7fff",
  "fffff4ff44g10/45fffffffcfffdf6ff66f4ff44f4ff6ffeffcff322f3f75d55f80f05f40021f0ff0ff000",
  "09f13171f51153f000f1f888a9f110f1f722f7f600f1f31f1ffffffff0f303fffffff31111fffffff898f9",
  "f33b33f40001f0808ffc4df5g145/44e65ff4e44f99f9dfc8aa9f0f300f2f222f13351f02240f402f0f002",
  "00f20200f32ff2f446d4f6465ffffffff0f282fffffff00300fffffff8baf8fa3e62ff0208f0060ff44744",
  "fcccedf75d55f90f24f40229f1f111f5555ffb3155f2214ff888f8f2622ff88888f32af2f444f6f2021fff",
  "fffff3f22afffffff88d98fffffff898f8f66e66f51111f4048ff44554f99bbffffeccfbafaeffabbfffff",
  "ccf98a8cffbbddff8aecf98afcf98aaff99b9dffaafefffffffbeafffffffff9fa8cfffffff98f9cffffff",
  "ff9afcfbaaaefd8a8cfd8acfffcfccf2282ff77d5ff83f0g10/d4ffffffff1395ff0a86ff1f8fff02a4ffc",
  "280ff3aafff4289ff2281ffffffff0fa0ffffffff2295ffffffff8b8fff77f7fff6c4ff8a8fff46d4fff23",
  "33ffffffff2ff7ff2733fff3b3ff223fff3373fff2f3ff22f3ff3333ff223bfff2f3ff22b3ffa23g10/233",
  "ffffffff2333ffffffffbafbff6a33ff2233ff2a3fffff77fffffff64465ff5f55f454f7f5f555f4444cf5",
  "7557f44444f464f4fcccccf44444f766f6f66ef6g13/4f664fffffff4454cfffffffcdcfcf66e76f44444f",
  "4444ff44544fcfaabf6fc64f8ff24f4f8fff4f920f0f928f9f9f9g15/9b9f0f824f3faf2f4f8b0f2fa3fff",
  "fffff2fe62fffffff0f920fffffffcfcfcf2fa26fcf8aff0f8fff6fff5f00039fecccdfbaf2ffc0021f8f3",
  "01f00001fbbbf9f4f5c5f002f3f40201f42001f776f7f400d1g13/0ff01fffffff0f101fffffff89af9f22",
  "a23f66263f0408ff46545f44f65ff4444fc4f64f44465f6f766fc44f4f5f555f444c4f464f4f44c44ff444",
  "5g14/ddfffffffff4f666ffffffff6766fffffffcdcfff67e66ff4444f44c4ff44554fffffff64c4fff8fc",
  "ffc88fffcff4ff44c4ff1395ff2fa6ffffffff0880ff55f5ff32afff40cfff2f81g20/3390ffffffff899f",
  "ff22a2ffc88fff0081ff44d4ff2a223f7d555ff8ffdf48821f0f100fffffff1f15ff08040f888f8f4f080f",
  "08040f3e2f2f48090f2af3ffffffffafa88g19/898fff2fe32ffc101ffc44ff6e766f00ab1f64e55f88f14",
  "fd8ab9f8fb98fffffff9bbd9f02a50ff9bf9f00a18f11b11f32af3f44edff20a1ffffffff1fb11ffffffff",
  "4f54fffffff89af8f22a33fc8a9cf00a9ff44f54f00425ff4544f82f04f40c25f0f584f03404f17dd5f004",
  "4cff24f4fffffff00414f3f6f6ff049cf2263ffffffff0f604fffffff00d04fffffff89cfef22e26f40424",
  "f0040ffffffff00629f64745f82f44fff33ff0ff00f00200f33373f44644f102fff1f311f20201fb22f2ff",
  "02b0f2021ffffffff0f200fffffff44744fffffff89ff8f22aa2fc82f2f1173ff44f44f1153ff7557ff91f",
  "1ff555fff3f11ff1d11ff5775ff1155ff555fff1111ff5119ff733fff5119ff3f11ffffffff1f3ffffffff",
  "f1111ffffffffbbbfff33b3ffd9b9ffb999ff7f55fff2169ff6545ff2ff4ffa323fff310ff2104ff3155ff",
  "3151ff2ff0ff2180ff6322ff23f2fff9f8g16/45ffffffff2322ffffffffb9faff3f3fffffffff210fff6d",
  "44fcccedf74cf4fc4f44fc4f65g13/77ff7f66e66f66ef6f44e44f5dd55f76ef6f4fcfff74c5g21/5d44ff",
  "fffffcdcfcf6ef66f44f44f44c4ff44d45f00025f66666f80f44fc00f5f0f100f00000f131d1f44f54f800",
  "f0f1111ff10000g13/2001ffffffff0f34ffffffff00104fffffff89af8f66e66fffffff0000ff6454ff21",
  "f61fffffff83f44f61061f0f142f01042f17151ff1f60ff10fff01f48f810c0f336f2fffffff21f5ffffff",
  "ff0f240fffffff01940fffffff8bffff23ef3f41040f0104ff4554ff4446ff755d5fc4f44f4466ffff544f",
  "45444fdf555f44f45f45ff4f4c464fdfdddf766f6f544d4f666fffffffffcf644fffffff45544fffffffcf",
  "dfcf66e6fff4644f4444g152/ac8bdf644f7fa4f15fffffff6ff55fffffffbf9d9ff4051fffffff2401ff2",
  "4411f366fbf74291f2403ffffffff2f311fffffff64555fffffffad8fdf26f73f64051f64c5ff64df5ff13",
  "35f754f4f80f14f60831f0ff10f40f10f9b9ddf0005ff0f0f0fffffff8081ff333f3f40090f2021fffffff",
  "f0f618fffffff00310fffffff898faf22a32f400f0f0001ff55555facfaff6cfeffa2f2ffffffff2ff2ff2",
  "1f2ffbbg10/22ffff60f2fff0f2ff32ffff60ffff60f3ffffffff2ff2ffffffff60f3ffffffffafffff2ff",
  "2ff71ffff20f2ff66f6ff67667f66667fa6f27ff2223f2ff23f66667f33373f222e3f22ff3f23223ff3223",
  "f322f3f622b3f3a2fffffffff2f227fffffff22323fffffffabefbf2faf3f6a223fff22ff66767ffffffff",
  "cccdff8ffcff2223fff1f4fff000ff3151ff1050fff0f8fff082ffffffff62f2ff089fff001g21/4544fff",
  "fffff98f8ff2a22ffffffff0f0ffff54fff2221fff4f4ff1f0cff1021fff1f2ffffffffb9d9ffffffff02f",
  "0ff02ffff0001ff72f3ff0090ff111g10/644ffffffff0102ffffffff98f8ffaaaafff0ffff0f2fff4544"]

/-- Packed bitset 1 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask1 : Nat := sunMask% [
  "f4ff65f6ff44fcff44f4ff65f4ff44f4fff4f5ff55f6fff6f4fff4f4ff44f4ff44f7fff6f4ffd4f6ff7fff",
  "fffff4ff44g10/44fffffffcfffcf6ff66f4ff44f4ff4ffcffcff222f3f75555f80f05f40021f0ff0ff000",
  "01f13151f11151f000f1f88889f000f1f322f3f400f1f31f1ffffffff0f201fffffff11111fffffff898f9",
  "f33b33f40001f0000ff445f5g145/44665ff4644f99f9dfc8aa9f0f300f2f222f13351f00240f002f0f002",
  "00f00200f32ff2f446d4f6465ffffffff0f200fffffff00300fffffff89af8f22a22ff0200f0020ff44744",
  "fcccedf75555f80f04f40021f0f100f5555ff13151f0004ff888f8f2222ff88888f322f2f444d4f2001fff",
  "fffff2f222fffffff88988fffffff898f8f66e66f51111f0000ff44544f99bbdfffeccfbafaeffaaaffdff",
  "ccf98a8cffbbddff8accf98afcf98a8ff99b9dfbaafefffffffb8afffffffff9fa8cfffffff98b8cffffff",
  "ff9afcfbaaaefd8a8cf98a8ffdcfccf0282ff77d5ff82f0g10/d4ffffffff1395ff0284ff0f8fff0280ff0",
  "280ff32afff4289ff2281ffffffff0fa0ffffffff0290ffffffff8b8fff77f7fff6c4ff8a8fff46d4fff22",
  "33ffffffff2f37ff2233fff333ff223fff3373fff273ff22f3ff3333ff2233fff2f3ff22b3ff223g10/233",
  "ffffffff2333ffffffffbafbff2a33ff2233ff223ffff777fffffff64444fd5f55f444f5f5f555f44444f5",
  "7555f44444f444f4fcccccf44444f766f6f666f6g13/4f644fffffff44544fffffffcdcfcf66e66f44444f",
  "4444ff44544f8f8a9f6fc64f8ff24f4f8fff0f920f0f820f9f9f9g15/9b9f0f820f3faf2f4f8b0f2fa3fff",
  "fffff2fa22fffffff0f920fffffffcfcfcf2fa22fcf8aff0f8fff4fdf4f00021fecccdfa2f27f40021f0f1",
  "01f00001f9b9d9f4f445f000f1f00001f00001f766f7f40091g13/0ff01fffffff0f101fffffff898f9f22",
  "a23f62223f0000ff44545f44f65ff4444fc4f44f44465f6f766f444f4f57555f44444f444f4f44444ff444",
  "4g14/ddfffffffff4f644ffffffff6766fffffffcdcfff66e66ff4444f4444ff44544fffffff64c4fff8f8",
  "ffc88fff4fd4ff44c4ff1395ff2fa6ffffffff0080ff55d5ff32afff408fff2f81g20/0090ffffffff898f",
  "ff22a2ffc88fff0080ff44d4ff2a223f7d555ff8ffcf48021f0f100fffffff1b15ff08040f888f8f0f000f",
  "08000f3a2f2f48090f28f1ffffffff8fa88g19/898fff2fa22ff8000ffc44ff6e766f00a31f64e54f80f14",
  "fc8ab9f8fb98fffffff9bbd9f00a50ff9bf9f00a10f11b11f32af2f44edff20a1ffffffff1fb11ffffffff",
  "4f54fffffff89af8f22a32fc8a98f00a1ff44f54f00425ff4444f80f04f40425f0f504f00404f13555f004",
  "44ff04f4fffffff00404f3f6f6ff0494f2263ffffffff0f604fffffff00504fffffff89cfcf22e26f40404",
  "f0040ffffffff00221f64644f80f04fff33ff0ff00f00200f33373f44644f002fff1f311f00200f322f2ff",
  "0290f2021ffffffff0f200fffffff44744fffffff89ff8f22a22f402f0f1131ff44744f1113ff7555ff91f",
  "1ff5557ff1f11ff1111ff5755ff1115ff555fff1111ff1111ff333fff5119ff3f11ffffffff1f3ffffffff",
  "f1111ffffffffbbbfff33b3ffd999ff9999ff5f55fff2121ff6544ff2ff4ff2323fff100ff2100ff3151ff",
  "3151ff2ff0ff2100ff2322ff23f2fff9f8g15/744ffffffff2322ffffffffb9f8ff3b3fffffffff210fff6",
  "544fcccedf64cf4fc4f44f44f65g13/77f77f66e66f66ef6f44c44f55d55f76ef6f4fcdff64c5g21/4d44f",
  "ffffffcdcfcf66e66f44f44f44c4ff44d44f00021f66666f80f04f400f1f0f100f00000f13151f44f44f00",
  "0f0f1111ff00000g13/2001ffffffff0f20ffffffff00100fffffff898f8f66e66fffffff0000ff4454ff0",
  "1f61fffffff81f44f41061f0f140f01040f13151ff1f40ff10fff01f40f01040f332f2fffffff21f5fffff",
  "fff0f240fffffff01140fffffff89ffff23af2f41040f0104ff4554ff4446ff75555fc4f44f4446ffff544",
  "f44444f57555f44f44f44ff4f44444fdddddf766f6f444d4f666fffffffff4f644fffffff44544fffffffc",
  "dcfcf66e6fff4444f4444g152/ac8b9f644f5fa4f15fffffff6ff55fffffffbf9d9ff4051fffffff2401ff",
  "24011f362f3f64091f2401ffffffff2f211fffffff64555fffffffad8f9f26f33f64011f6445ff645f5ff1",
  "131f644f4f80f14f40031f0ff10f00f10f9b9d9f0005ff0f0f0fffffff0001ff333f3f40090f2001ffffff",
  "ff0f210fffffff00110fffffff898f8f22a32f400f0f0001ff55555fa8faff64f6ffa2f2ffffffff2ff2ff",
  "20f2ffbbg10/20ffff20f2fff0f2ff32ffff60fbff20f3ffffffff2ff2ffffffff20f2ffffffffafffff2f",
  "f2ff71ffff20f2ff66f6ff66667f66667fa2f27ff2223f2ff23f66667f33373f22263f22ff3f22223ff222",
  "3f322f3f622b3f222fffffffff2f223fffffff22323fffffffabafbf2faf3f62223fff22ff66767fffffff",
  "fccccff8ffcff2223fff1f0fff000ff3151ff0040fff0f0fff000ffffffff22f2ff009fff001g21/4544ff",
  "ffffff98f8ff2a22ffffffff0f0ffff54fff0021fff4f4ff0f04ff0021fff1f0ffffffffb9d9ffffffff00",
  "f0ff00ffff0000ff22f2ff0090ff111g10/644ffffffff0100ffffffff98f8ffaaaafff0ffff0f0fff4544"]

/-- Packed bitset 2 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask2 : Nat := sunMask% [
  "g147/effffffdfffefffffbffdffffffffbdg10/bg17/beffffaffffffdffffffdg22/ddg10/eg10/afcff",
  "ffddffffdg154/eg11/bffffffbfffffbg22/ebffffbbg29/bg11/bg10/bbg29/effffffddfffffeffffff",
  "fffbf9g15/bg11/aeg12/efffffeffffdg10/afag21/bf9ffffeg11/cg10/bfffffffcffffffffbbffffff",
  "fdfffbfdffffffffaafcffffffffeaffffbbg29/afcg27/afeffaffdg15/bg24/dg28/aeffffaeg10/bfff",
  "ffbg11/bg11/bdg40/bfbg27/bg13/bg47/bfffffffffbfbfffffffffafbg11/bfffbg155/aebfffffefff",
  "ffefffdg35/9fbfffbg17/bg23/beg28/9g11/dg17/dg23/dg89/dfffffdg10/effcffeffefffdfdg11/dg",
  "14/edfdffecfeg21/dg11/eg23/cfffffffeffeffdfffdg16/efdfffffffffbdffffffdg27/e8cffffffff",
  "fbffffffdfffffddg22/bg11/9ffffbbffffafffffffdg18/dffffffffbbfdg21/afafffffffffafaffaff",
  "fffeg24/ag22/bafffffffbg21/afffffffdfffffeffbbfdfffbdg15/aadcfffffdfffaffffbfffffag13/",
  "dg12/dg21/efcffffffffafdcfffbdg154/eg17/bfffffffbg15/efefffffffffbfbffaaffffbffaffbffa",
  "ffebg11/bfbg10/efffffffffbffbffbbfbfffffeg15/dg17/dfffffddg15/bdg11/dffffbg11/bffffffd",
  "dg22/ddfffffffffbg13/dg10/ddffffdeg23/ddfffdfdg14/efffffefeeffefefffeffeg34/eg28/dcg10",
  "/ceg18/dg20/eeefffeffffffeeeg21/ddg22/dcg10/cfcffffeeffefccfffdcg155/eg12/eg15/dg13/cf",
  "ffdfffffffefffeeg17/dg12/cfffffffffddg23/ddffffcffffddffffcg10/eg12/dfffffdg23/cg17/dg",
  "41/dfffffeg11/dg160/efffffeg41/e9dffffeg12/dffff9g11/bg11/dg11/8fffffffbffefffffffdfff",
  "fdfffffbfffffffcfffffeg11/9ffbffdffffffffb8fffffdfdffffffffbaffffbfffffbbfbg15/efcffff",
  "fffffbfbffffffffb9fafffafefffffffff9fffffdffffffeg142/eefffeg14/bfffffbg14/eeeg10/eeff",
  "ffaefffeffffffbffffeg12/bg11/beg10/efbffffffffefebg20/efddffeffeg11/dfffffdg10/dg11/df",
  "ffffffffeffeffffdfffffdg23/dg12/dg16/cg151/"]

/-- Packed bitset 3 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask3 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg10/bg17/bg19/dg45/bffffffddffffdg166/bffffffbg34/bg30/bg11/bg10/",
  "bg54/bg17/bg36/dg10/bg23/bg18/dg10/bg16/bg12/bg10/bbg47/bg34/bg43/dg76/bdg328/bg131/9g",
  "143/dg89/dg35/dg17/dg18/dfffffffffbg37/dfffffffffbg12/ddg22/bg11/dg10/bfffffffdg69/bg3",
  "0/bg22/bbg46/bg41/bfffffbg59/bg221/bfffffbg24/bg22/bg30/dg23/ddg15/bdg16/bg18/ddg22/dd",
  "fffffffffbg24/ddffffdg24/dffffdg101/dg11/dg77/ddg22/ddg10/dg17/ddg184/dg17/dg30/dg22/d",
  "dg29/dffffddg347/dg17/dg28/dg30/dffffdfffffbg41/9fffffdg53/bg11/9g17/dg245/bg60/dg35/d",
  "g11/dg23/dg23/dg181/"]

/-- Packed bitset 4 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask4 : Nat := sunMask% [
  "g154/dg57/bg13/dg45/afcfffffdg159/eg84/bg11/bg10/bbg29/effffffdg16/bg17/bg36/dg10/ag42",
  "/cg52/eg10/eg36/eg29/effffeg18/bg24/dg29/eg16/bg29/bdg40/bg29/bg71/bg11/ag17/bg155/aeg",
  "76/bg53/bg53/dg149/dg29/dg11/eg23/cg82/efefffffffffbffffffdg29/bg11/dffffbbffffag60/ag",
  "47/ag23/ag29/eg23/bdg15/eedg21/eg13/dg45/efdg160/eg41/eg22/bfffffbfffffebg11/bg12/efff",
  "ffffffbfffffbbg23/dg24/dg16/dg35/ddg23/dfffffffffbg13/dg10/ddffffdeg28/dg16/efffffefef",
  "ffffffffeg37/eg29/eg10/ceg39/eeefffefffffffeg22/dg24/eg10/cg10/efefffffeg155/eg28/dg17",
  "/dg84/effffdfffffdg29/dg83/dg178/eg47/eg19/dffffdg35/cg10/efffffffdffffdfffffbg28/bg12",
  "/8g22/bfffffbbg17/eg11/bg10/b9g17/bg155/eeg39/eeeg11/efffffffffeffffffbg17/bg12/eg10/e",
  "g12/eg21/efdg35/dg21/eg13/dg53/cg151/"]

/-- Packed bitset 5 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask5 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg10/bg30/dffffffdg45/bfdfffffdffffdg166/bg36/bg35/bg11/bg10/bg54/",
  "bg17/bg11/bg35/bg23/bg18/dg10/bg16/bbg11/bg10/bbg11/bg35/bg29/bffffbg43/dg28/bg17/bg29",
  "/bdg70/bg71/bg11/bg17/bg155/bg53/9g23/bg53/bg173/dg35/dg23/dg35/dg54/dg28/9g10/bg12/dd",
  "g22/bg11/dg10/bg72/bg35/bg23/bg46/bg23/bg23/bg59/bg180/bg35/bg23/bg11/bg22/bfffffbbg23",
  "/dg17/dffffffdg15/bg12/dg23/ddg22/ddfffffffffbg13/dg10/ddg34/dg113/dg77/ddg22/ddg10/dg",
  "12/dfffffdg184/dg17/dg30/dg22/ddg29/dffffddg346/bg18/dffff9g11/bg11/dg11/9g18/dffffdff",
  "fffbg41/bg29/bg29/bg11/9fffffbg11/bg227/bg17/bg60/dg95/dg181/"]

/-- Packed bitset 6 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask6 : Nat := sunMask% [
  "g206/bfffffbg59/afeg165/eg24/bg22/efffffbbg29/bg11/bg10/bg30/eg13/efffffffffbfbg47/eg1",
  "5/afag28/eg11/eg40/bg11/ag10/efffffbg30/afeg27/effffbg18/bg59/aeg28/bg11/bg133/bg21/ef",
  "bg11/bg159/aebfffffeg47/bfffbg41/beg28/bg163/efffffeg41/eg33/eg106/efefffffffffbg36/bg",
  "11/bg10/ag60/ag13/affbg30/ag22/bag29/eg40/eg17/bfffffag59/ag365/bg11/bg41/bg31/eg45/ef",
  "ffffefeeffffefffeffeg34/eg904/bg13/eg11/bg15/ag31/bg15/eg11/bg11/bfbg171/eefffeg20/bg1",
  "4/efeg11/effffaefffeg24/bg11/beg10/efbg11/bg20/effffffffeg50/effeg216/"]

/-- Packed bitset 7 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask7 : Nat := sunMask% [
  "fdffedffffcg11/effffffdfffffdfdffddfffffffdfffdg19/dffddg13/dfffdg10/edg19/dffeffdffef",
  "ffffdfffaffffffddffeaffffeefefffff9ffcfdeffffbfffdfddffcf9g21/ea9ffffbg10/effeg10/bbff",
  "ffffffcf9fffffbfffdadaffcfffffcedg147/effffffefffffbffffeg11/efbfffdg11/cfbffffbbg15/e",
  "effffeg11/cfbfffffffffeebg10/bbg10/bffffcfffffceffffceefdffffdffffffefefeeffffbf9fdffd",
  "g10/bfffcfafcffeaeg14/ceefefeeeg11/aaafffffffeef9ffffffffefefeffefffffff9ffcfe8ffdeffc",
  "fdfffffffeefffeffeffefffffffddfdeedcfffffffffefffdfefcffeeeg34/eccfffffffdefdcffffffff",
  "fefefffefefdeecffdfeffffefddfefaefffffffffbg12/ddffffffffdb9dffdf8effdf9ffffabeg14/ca8",
  "9ffebag11/aag10/bdffffffffebag10/eccffcfeg10/bbfbffffffffbg12/bbbffbbbfffbffbfffbfffff",
  "bfbg21/bbbffbbg23/bfbffffffffbbfbfffbfbffbfbffffbg153/efaabfffcfffefffefffffffff9bffcf",
  "faffffbfbg15/9f9g19/efafffffffffefeeafffffffdfbbdfffffffefefefffabefffffffdfbfffefffdg",
  "145/cfffdfffefffefffefefeg15/dfdfffffffffcfefcfffcfcg21/dfffffffffcfeg13/efffffffcfcff",
  "fffefefffcfffcfffffdfdfdfffffffffeffffaffffeeeffffffdffceecffdfbdg15/bag15/cfffffffeg2",
  "3/bdffffffffcfbg10/aefffeffbffeeffffefbabfffddg26/df9dffdfffffcf9fefff9e8g16/9g14/efb8",
  "8g19/cfbg11/d9ffffffffeffffffeefdffeedfffefffffeefffffb99fffffffffbd9fffffffffbf9ffeff",
  "9g14/eeg17/b99ffffffffefdg10/afbffebbbffee9g15/bfbfffedcffefffefeefeffffddffcfceeffffd",
  "g10/efeg20/acbefebefffffffffcfe9efffffffcef8efffffffcbeffffbebefffffffcfecffffffffeeea",
  "fffefeffeeffeg10/bbg15/eeg10/bfbg14/ebbafeeafffffffffefabbfffffffeefeeg11/affeabafeeef",
  "fffffbffeeffefdbdbffffdg17/bbffdfffffdfffffffdfffdfdffffb9g16/bfbffff9fffffffffdfbffff",
  "fffffdffbfffffffffbbfffffffffdbfbg10/dfffffdedffefefffeffeffefefffffddffefccfffdg13/cf",
  "fedecg34/cdg10/eg12/eg16/efffffffffecedffeffffffffefeefeg22/eeffefefefffeecg15/cg30/eg",
  "10/cfeffeffefcefeffeffeffcedfdfca9adfffffffeaffffeeffffff999fca988fdb9fffdffdffff9f8ff",
  "b9g21/eag10/cffcffffffffeff8fffffffffbg16/dfb8ffeeddffeffe9g13/efeeffffdfffcfcebfdfdf9",
  "fffffffffcffffffeg20/eg11/cfee9fffffffcffe9fffffffcfffffffefbfcfceffcfeeffcfdfffcfceff",
  "ffffffeeffeffeeeffffffffcfffcfdfdddfdffdffefffeffececg13/dfcdcfeeefffffffffdfecg11/eef",
  "ffffffffdfefffefffffffffcfecg153/e8bdfffdffffeg24/bd9fffadfffffffffe8g16/ea99fff8g11/b",
  "99ffffffffefddfffffffff8ffffeffbffecdffffedffffdfdffbbg10/bg13/9ffdbf9bffbbdffdffdffdg",
  "23/dbb9fffbbfffffffffdg13/bbbfffffffdbbfbg13/dfbfffdg149/efeeffffeefffffffffeeefffffbb",
  "g11/bfffaeg10/aebg13/eeabbg15/bbffffffffeefaffffffffefefbfffffbfeeeaffffbaffeeg11/efcf",
  "ffeffeffefeffffffdffffccg10/dffffffaffffeag14/af9fffag35/bffbffbfbbg10/cfffffdg145/"]

/-- Packed bitset 8 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask8 : Nat := sunMask% [
  "g154/dfffeg31/dg27/eg53/efeg165/eg24/bg40/eg18/bg22/bbg29/effffffdffffffefffffffffbf9f",
  "fffdg10/bfffffefeffefeg15/effeffeeg11/aeag21/efeg16/cg16/effffeg14/dfffffdfffffffffeff",
  "fffeg41/efcg27/efeffeeg42/dg29/eg17/dg70/bfbg21/bfbfffbg41/bg29/bfbfffffffffbfbg15/bg1",
  "55/aebfffcfffffffefffffffffbg53/ag11/eeg10/bfdfffffffffefeg15/bg161/efffffffeg33/efeff",
  "fffeg21/dg11/eg23/cfffffefefffdg23/eg18/dg52/eg23/bg22/aeg17/bg55/eg33/bf8g21/bg29/eg1",
  "0/eg12/bg28/eg38/dg27/bfbffeedg160/eg25/bg15/eeg27/effaffeag11/bg12/eg12/bfffafafffeg1",
  "7/dfffffdg35/dg35/dg59/dfffffdeg24/dfffffdg17/effefeeg46/eg29/eg10/ceg40/eeffffefeffff",
  "eeg46/eg10/cfefffffeffefefffffeg36/dg16/dffffdg84/dfffffdfffffeg28/dg17/cffffffeg34/ee",
  "dg10/edg21/dffffffeffffdfffffdg31/dg39/dfdg39/dg184/eg41/eg17/efddfffcg13/9g21/cffffff",
  "fbffeeffffffdffffdfffffbg24/dfffbfdg11/dg27/bbg29/bfbffffffffbbfbg15/bg155/eeffffeg19/",
  "bg15/aeg11/eg16/bg17/bg23/efbfffffffffeeg21/efffffeffeg11/dfffffdg10/dffffffeg62/bffff",
  "fbffbg10/cg151/"]

/-- Packed bitset 9 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask9 : Nat := sunMask% [
  "g10/cg30/dg11/dg19/dffddg17/dg11/dg22/eg11/dg11/dg17/dg14/dffdffdg65/dg23/dg156/eg22/e",
  "fbg15/efbffffbbg15/eeg41/bg16/efffffeeffffdfeffffffdffffffeg16/dg10/bfffcfafefffaeg14/",
  "cfefefefeg11/bfbg23/eg13/efffffffffefdg12/effeg13/deefdfffffffffefffdfefefffeg37/dffff",
  "fffdg15/efffefefdfeg10/eg31/dg17/efffffffffafeg14/dafdfffbg65/bg24/bffffbbfffffffbfffb",
  "g29/bffffbbg23/bfbffffffffbffbfffbfbfffffffffbg155/eg13/efffffffff9fffdfffffffffbg15/9",
  "fdg21/ag13/bfffffffdfbg13/efffafeg179/eg31/dfefffffefcg47/efffffffdg13/eg28/eg13/dffce",
  "ecg22/ag15/cfffffffeg23/bfffffffffdg13/efffefffffeeg13/dg28/dfffdfffffcf9fefff9fdg33/b",
  "d9g19/dg14/dg16/eg23/bg23/bg23/eg18/dbg23/bfffbfbffffdg21/eg18/ddffdffeg39/ecffffbeg12",
  "/dg194/dbdg23/bg28/b9g16/bffffffbg11/bfffffffffdg12/bg10/dg19/dg31/dg17/dffededg86/ecg",
  "13/eg27/eeffefefefffeeeg59/effeffefdfffffefffffeeffffdbg35/bffffdffdfffffffffbg85/dg28",
  "/dfffdfffbfffff9fffffffffdg43/9g11/9g17/bfdfdfffffffffdg17/efffeg13/cfffcfffffdfffffff",
  "eg23/dfffcg41/eg171/dg37/9g35/9fffdg12/dbg29/bfffddg41/dffdbfdbfffffffdffdffdg23/dbbdf",
  "ffbbg23/bfbfffffffdbg18/bfffdg158/eg34/aeg10/aeg14/efag49/bfeffeffffbg16/efdg23/dcg10/",
  "dffffffefffffeg14/afffffbg35/bg171/"]

/-- Packed bitset 10 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask10 : Nat := sunMask% [
  "g146/effffffddfffeg18/dfffffffffdfddffdfdg22/e9g39/df9fffffbffffedg10/eg155/eg40/cffff",
  "fffbg15/eeg16/dg24/bg16/effffffeffffcfeffffffdg16/bg17/bfffefefffffeg15/cfefffefeg11/b",
  "g23/eg15/effeffffffffdg12/eg30/efffdfeffffeeg45/dg19/efffdeeefffffffffefdffeg26/dg44/c",
  "ffdffeg53/eg13/bg23/bfffffbg41/bg29/bg11/bg17/bg155/afffffcg17/bg29/bg23/ag23/bg11/eff",
  "fffag165/dfffffffeg39/dfefffffcg23/dg33/dfcfffffefffffcg23/eg18/dfffffdg22/ag23/eg23/b",
  "fffffffffdg12/aeg10/effffefbg45/cfffffffbg18/dg16/bg23/bg12/dg16/efffffedg16/bdg46/eg1",
  "7/bg23/afffffbfffffedg21/eg18/ddffffdg40/ecfffffeg21/dg11/dfeg28/eeg41/eeg10/bg16/ebff",
  "ffeag11/bg29/affffeeg15/dbdfffffdg35/dfffdfdfffff9g23/bfffffffffdfbfffffffffdg23/dbg18",
  "/dg30/dg21/eg79/efffffffffecg45/efefffffeg17/dg41/effffeffffdfffffeffefffeffffdfdg10/e",
  "g28/dffdg10/dg21/eeg10/dg11/eg38/dffeg31/dg17/cg27/eg11/dg23/dfffffffefffffffffeffefff",
  "fffffeg11/eg35/eg83/effeg153/ecg52/e9g16/eedffffcg11/bg23/8g11/eg17/bg24/dfffbg10/dffd",
  "ffdg24/bbfffffbfffffffffdg13/bfffffffffdbbg17/bg155/efffffeeg34/aeg10/ag15/eg19/bg23/e",
  "fffffffffefeeg21/efdfffeg19/dg11/dg27/afdg39/bg25/dg145/"]

/-- Packed bitset 11 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask11 : Nat := sunMask% [
  "g130/eg15/eg25/bfffffeg93/efefffffffffeg161/bg18/bg17/bg22/eg18/bg22/bg23/effffffeg23/",
  "bfbg15/bfffffafeffffeg18/efffeg11/bbbg10/bg12/eg15/ebffffffefffffffffeffffeg17/eeg11/e",
  "fffffeg55/eg11/efffefeffeeg10/efffffffeg40/aeffffbg24/bffffag23/bg23/eeg15/bffbfffffff",
  "fbg12/bbbffbbbg16/bfbg22/bfffbg24/bfbffffffffbffbfffbfbffbfbffffbg155/eabfffefffffffef",
  "ffffffffbbfffffbg24/bg21/ag23/bbg12/efffabg10/bg161/efffffffeg33/efffffffeg47/eg15/eg2",
  "9/eg71/eg23/bg23/eg10/effffffffbg53/ag33/bfbg51/efffffeg17/bg23/bg78/bg47/eg39/effffff",
  "eg24/eg28/eg11/eg13/eg11/bg15/eeg12/bg14/effaffeag11/bg12/eg12/efffafafffeg10/effeffbg",
  "71/bffffffbg11/bg22/bg11/bg19/efffeg23/efeg21/efeg47/eg39/eeg41/eeffffefeffffeeg46/eg1",
  "2/efffffeffefeg17/bfffffffffbg14/bfffbbg16/bfbffbg79/bg204/eg23/effeeg24/eg12/efffeg16",
  "8/bg89/bbg29/bg32/bg13/bfffbfbg39/bfbfffbbg23/bbbffffffffbg18/bg156/effffeg18/bbg15/ae",
  "g11/ebg14/efbg16/bbg11/bg21/efaffffbbfffeg17/effeg16/eeg17/affffeg17/bfffbg35/bfffffbf",
  "bg163/"]

/-- Packed bitset 12 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask12 : Nat := sunMask% [
  "g146/bfffffffdfffffffffbaedfffffffff9g11/ddg22/effffbdfdffffdg34/8fffffbffffbccffffbdf",
  "fffdg159/bfffffcbff9g25/cfffcf8fbfffffffffbbffbfcfffcg13/cfbfag19/bbffbfbg11/8bg10/cfc",
  "efffffdffbfffefcffebfff9fbfffddg10/beffefefefffeeg10/efffcfcfefffafffffffffbfaeaffffff",
  "feg11/8b8fafefefefffffffcffcffffdfffdffffffffcdfbfffeffbfffffffdffbffddfffffffffefcfdf",
  "efcfdfeefffffffffbefeg19/9feecfffffffbg17/bfefefdbecefdbfffffffdffafag24/dg14/9fafffff",
  "ffffbfaeg14/efafffffag21/bfbfffffffffafag15/cg13/bfbg17/bfffbfbfffbg13/bg29/bg27/bfbff",
  "fffffffbfbfffffffffbfbfffbg155/aebffffedfffffefffffffffbfbg27/bg23/ag11/eeg11/eg16/afe",
  "fffffffffbfffffffffbfafffffffffbfffffffefffbfbfffbfbg17/efffffeg11/efffffbg29/bfffffff",
  "ffbfafffbfag21/cfffffffffcfefffefcfcg27/cfefcfcfcfcg21/dfffffffffcfeg13/efffffffffcfff",
  "efefefffefefefffffffdg12/eg10/cffffffdffffddg10/afffffffff9f8effffffffbfag11/cdg20/bfb",
  "effffffff9fdg10/bag11/ddffafaebg13/dfff9ffffdg16/acffffffffefaeffffffffbfafffcffddg15/",
  "ae9g19/bfafffbfffbfffbfbffffcg10/afbffffddfeg11/bfbdbg13/9faf9fffffffafafdg15/effffffd",
  "ffffffff9fbf9g19/8fafbfafbfbfffadff9fbg153/ebeg21/bfffbg15/eeefffffffffbfffffffffbbafa",
  "fffafafffafffffffffbfbfbfffffffeffeffffffffbbffbfbbbfbfebafaffbg10/9bdfffffffffbffffff",
  "fdfffbffdg16/ddffdfdfff9fdg10/bffffdffdffffddffffffff9g11/bg17/bfffffdffdffbbffffffddf",
  "fffdefffffeg11/eg11/ddg17/cffffeeg46/eg12/eg16/eg10/ceffffffcfffffffcffedg21/eeefefefe",
  "fcfeecg15/efffffcdg23/eefffffffcfcfefffffefcffcefeffcffffffffcffeffeffeefefffffcfffdff",
  "fdg15/dffdcfdfcfcfdfdg23/efffffffffdg11/effeefffffffcg17/dffcfffffdffeffeffffffffeffff",
  "fffceg10/dg12/eefffcfffcffeeg31/cfeeeg10/effffffffefffffefefffffffffcffeffffdfffffceff",
  "ffffffefffffffeeg10/dfdg11/dfefffffefcedg15/cfdg28/effffffffefdfffffefffffffffeffeg154",
  "/cg53/9g11/efffffeddfff8g11/bf9g21/8fffffffbfffeffffffdffffdffffbbfffffffefffffeffffff",
  "fbffffffbg10/9fafffeg17/bbbfbfebag15/cfffefffffffafbfafffffffcb9fafefafafcb8fff8bbffff",
  "fdfffeffefffffeffag35/efffffeffeg14/eg17/affeg38/bg13/eeffeffeg10/eebfffffbg13/bfeeffe",
  "fffffafaeg14/efafbg13/bfbfffffffffaffebfffffffafefbfbfffbfefaebg22/cffffffeffbfebg10/d",
  "g11/dbfffffefffffeg11/affbfdfffffdg23/eeffffffffbffffffffeg10/cfffffdg145/"]

/-- Packed bitset 13 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask13 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg41/dffffffdg47/dfffffdg171/bg47/bg24/bg40/bg19/dg16/bg17/bg47/bg",
  "42/dg27/bg113/bg12/bg24/dg16/bg11/bg17/bfffffbg65/bg23/bfffffbg101/bg155/bg53/bg23/bg6",
  "5/bg23/bfffffbg89/bg192/dg28/bg24/dg118/bg18/dg16/bg42/dg10/bg23/bg17/bg11/bg35/bg29/b",
  "g221/bg23/bg11/bg28/bbg10/bg12/dg17/dffffffdg22/dfffffdg10/bg12/dg48/dfffbfffffffdg148",
  "/dg77/ddg47/dfffffdg172/dg11/dg17/dg95/dg29/dg23/dg17/dg269/bg18/dffff9g11/bg42/dg10/b",
  "g41/bg29/bg47/bg11/bg227/bg78/dg71/dg53/dfffffdg145/"]

/-- Packed bitset 14 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask14 : Nat := sunMask% [
  "g154/dg11/eg10/9g41/dffffffdg40/bfffffdcg176/eg29/cfffffcfbg15/cg17/cg41/cbg10/cfcefff",
  "ffdffbfffffcffeffff9fffffdg11/beffefefffffeg15/cfcfffffefffffffffbfaeg26/eg11/cffcffff",
  "ffffdffffffffeg23/dg10/efffffefffdfeg65/efffffeeffdffffffffdffeg26/dg44/eg59/cg13/bg23",
  "/bfffffbg101/bg155/aeg22/bg29/bg23/ag11/eg29/ag165/cg11/efffffcfcg27/cfffffefcg23/dfff",
  "ffffffcfeg27/efefffffefffeg20/eg10/effffffdfffffdg22/ag23/eg46/beg12/dffffaeg52/ag18/d",
  "g16/beg41/cg10/efffffffffeg11/bfbg17/afffffffffeg35/9fbg27/afbfffffeg161/eg21/bg19/eg1",
  "1/bg17/afffffafffffffffbfbg27/bbbffffbeffffbg11/bdg17/dffffffdg22/dfffffdg18/dg53/dfff",
  "bfffffffdffffdefffffeg11/eg11/dg101/eg10/ceg14/cffeg26/efefffcg19/efffffcg51/effefffff",
  "fffcffefffffeffffffffeg29/dfcfffdg25/efffffffffdg41/dffcfffffdffeffeffffffffefffffffce",
  "g10/dg12/effffcfffdg35/dg41/dg14/effffffffeg35/eg83/effeg208/9g17/edffffcg11/bg42/dg15",
  "2/effeffffffffag35/efffffeg35/affeg38/bg13/eefffffeg10/eeg22/eeffffffffafag15/eg17/bfb",
  "g27/bfffffefeg24/cg11/eg11/dg39/bfdg59/dfffffdg145/"]

/-- Packed bitset 15 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask15 : Nat := sunMask% [
  "g154/dg10/bg11/9g41/dffffffdg40/bffffffdffffbdg171/bg113/bg19/dffbfffffdfffffffbg17/bg",
  "27/dfdfffffbfffffffffbfbg39/dffdffffffffdg11/bffffffbg13/dg20/dg35/9g29/bg11/dg38/dg10",
  "4/dg13/bg23/bfffffbg101/bg155/bg23/bg53/bg41/bg336/dfffffdg10/bg11/bg24/dg59/dffffbg41",
  "/bg11/bg18/dg16/bg42/dg32/bg65/9g29/bg11/9g179/bg31/bg17/bfffffbfffffffffbfbg27/bbbg10",
  "/bg12/dg17/dffffffdg22/dfffffdg18/dffffdg48/dfffbg43/dg112/dg15/dg35/dg25/ddg47/dfffff",
  "dffffffffdg17/dg29/dfdfffdg35/dg41/dffdg28/dg11/dg17/dfffdg35/dg41/dg355/bg18/dffffdg1",
  "1/bg42/dg164/bg77/bg41/bg85/bg45/bg32/dg23/dg101/dfffffdg145/"]

/-- Packed bitset 16 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask16 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg41/dffffffdg45/bfcfffffdffffdg166/bg36/bg35/bg22/bg30/effffffdff",
  "ffffefffffffffbfbffffdg10/bg11/eeg18/efffeg11/aeag40/cg42/dfffffffffeg11/eg35/efcg27/e",
  "fefffffeg40/dg29/eg88/bfbg21/bfbfffbg71/bfbfffffffffbfbg15/bg155/aebfffffdfffffeffffff",
  "fffbg29/bg23/ag12/eg40/bg11/ag23/bfffffbg23/eg47/bg11/ag37/cfffffeg39/cfcg21/dg11/eg23",
  "/cfffffefeg28/eg17/dg28/8eg22/eg23/bg11/dg10/bg18/aeg40/acg10/aeg17/dg16/ae9g21/ag18/c",
  "g10/effffffddg15/bdg16/eg11/afdg22/dg12/dg21/afbfffbfbffffdg160/eg25/bg15/eg11/bg19/af",
  "ffag11/bfbg10/efffffffffbffbffbbfbffbg18/dg24/dg16/dg11/dg18/dffffddg47/dg10/ddfffffef",
  "ffffeg23/ddg22/eeg46/eg29/eg10/ceg40/eeg10/eecg21/cg24/eg10/cfefffffeffffeeffffeg53/df",
  "fffdg84/dfffffdfffffeg28/dg17/dffffffeg34/eeg11/eg29/effffdfffffcg29/dg23/cg17/dg41/df",
  "ffffeg221/9g18/dffffcg11/bf9g21/8fffffffbg10/dffffdfffffbg28/bg12/bg28/bbg29/bfbffffff",
  "ffbbfbfffbfbfffffffffbg12/eg53/eg88/eefffffeg12/bfffffbg15/eeg10/eeg16/bg17/bg12/eg10/",
  "efbg10/eg23/cffffffeffbffbg10/dg11/dg29/dfffffdg33/bg19/cfffffdg145/"]

/-- Packed bitset 17 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask17 : Nat := sunMask% [
  "g35/eg17/eg10/eg12/eg17/eg10/eg17/efffffefffffeg35/bfffffag21/efefffbfffffbfffffeg19/b",
  "g33/efefffffag154/eefffffffffbg18/aag10/aeffffaffffefefffbbbfffffffffeg18/abg10/baffff",
  "fffffbbffffbfffffffbffffeg11/eg13/efffffffffbbbg15/bfffffafeffffeffffaaffffffafffffeg1",
  "5/abag21/efeffffeg10/eeg16/effffag17/aag11/afffffag10/bfffffbg24/afeffffffffeg18/afeff",
  "bg18/bg47/bffffafffffaaefffafffffffbg16/aag10/bg41/bfbffffffffag17/aabg15/eafbffffffff",
  "afbffffffbffffbg28/bg10/bafbfffabbffbebffffag155/aaffffefffffffeg16/beg23/bfffaaffffff",
  "ag21/eeg10/bag10/efeg15/ag161/efffffffeg33/efeffffeeg33/eeeg21/efffffeeeffffeffffeeg16",
  "/eg58/afffffeg30/bg10/bbffffbfefffaeg17/ag40/eag13/affaafffffffbffffffffeg12/afag20/ba",
  "fffffffeffeg18/effffeffffffffefffffffffbg16/efffffbbfbffeffbffffffffaffbffffffffeg47/a",
  "ebg305/bg23/bffffbbg27/bbbfffffffffbfbg39/bbg10/bfbffffbbg11/efffeg23/efeeg14/effeffef",
  "eeffffeg12/eg28/eg40/eeg39/eeefffeefeffefeeg46/eg10/efeffffeeffefeffffeeg11/bfffffffff",
  "bg14/bffffbg15/bbfbffbfffffbbbg28/bg23/bg18/bg195/eg29/eg53/eg163/bg89/bg30/bg21/bbfff",
  "feffffbffeg10/bbffbfbg16/ag19/bffbfbbg15/eg11/bbfffffffffbbfag15/ag155/eefffeeffffeg13",
  "/bbg14/eaeg11/ebfffaefffefffffffbg16/abg10/bbg10/efbg10/affffaag16/effffeffeg15/efeg15",
  "/affffffefffffffffeffaffffbg39/bafbffbbbg11/eg151/"]

/-- Packed bitset 18 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask18 : Nat := sunMask% [
  "g178/ag27/bg67/efffffbg184/bag21/efffffbfbg28/bg11/bafffffffffbbffffbg24/eg13/efffffff",
  "ffbfbg47/eg15/afag40/eg16/eg23/ag11/ag16/bg30/afeg27/afeffbg18/bg59/aeg11/bg16/ag11/bg",
  "41/bfbg26/aag28/ag42/bg10/bafffffbffffbffffffbg155/aaffffeg49/bfffbbg40/bag10/efeg15/b",
  "g161/efffffffeg41/eg33/efeg29/eg123/bg11/bffffbfffffag60/ag13/ag20/eg12/ag22/bag43/eff",
  "fffffffbg16/eg83/bfbg329/bfffffbg27/bfbfffffffffbg41/bg19/bg11/efffeg23/effeg20/efeeff",
  "ffeg123/eg74/efffffeffeg347/eg83/eg284/bg35/eg11/bffbg41/bffbg38/bffbg172/efffeeg48/ef",
  "fffaeg28/bg11/bg13/bg10/eg22/efffffffeg15/efeg81/eg18/eg151/"]

/-- Packed bitset 19 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask19 : Nat := sunMask% [
  "g35/eg41/eg17/eg28/efffffeg41/bfffffag27/bg11/eg19/bg35/eg161/efffffffffbg18/beg10/bg1",
  "6/bfbfffffffffeg18/bg11/bafffffffffbg13/bg16/eg25/bg28/efffffag12/eg15/abag57/eg22/eeg",
  "11/eg47/efeffffffffeg18/efeg74/efffffaaeg11/bg16/aag10/bg43/bffffffffbg17/bbg28/bg42/b",
  "g10/bffbfffbfbffbffffffbg155/eaffffefffffffeg41/bfffabg28/eeg10/bbg12/eg15/ag161/effff",
  "fffeg41/eg33/efeg27/eg29/eg119/eg59/bg13/ag33/bfag29/eg21/eg13/efffffffffbg31/bg70/bg3",
  "05/bg23/bffffbg28/bbbfffffffffbfbg39/bg11/bfbg17/efffeg23/efeg21/efefffffeg41/eg40/eeg",
  "40/eefffffffffefeeg46/eg12/effffeeffefeg17/bfffffffffbg14/bffffbg58/bg42/bg279/eg163/b",
  "g89/bg30/bg22/bfffffffffbg13/bbffbfbg39/bfbg29/bg185/effffeg18/bg16/aeg11/effffaeg11/b",
  "g16/abg11/bg12/bg10/affffbbg21/effeg17/eg22/eg17/bg39/bffbffbfbg163/"]

/-- Packed bitset 20 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask20 : Nat := sunMask% [
  "g206/bg65/efeg190/bg28/bg30/bg11/bg10/bbg29/eg23/bfbg15/bg31/eg15/abag28/eg11/eg16/eff",
  "ffeg30/efffffeg41/efeg27/efeg21/bg59/aeg11/bg16/aeg10/bg41/bfbg27/bbg29/bg11/bg28/bg11",
  "/bfbg10/bffffbg155/aaffffefffffffeg16/bg24/bfffabg29/eg10/bbg10/efeg15/bg161/efffffffe",
  "g33/efefffffeg33/eg23/efffffefeg27/eg95/bg22/ag18/bg41/bg13/afffbg29/bfag21/bg29/eg23/",
  "bg16/eg14/bg68/efbg305/bg23/bg33/bfbfffffffffbfbg39/bg31/efffeg44/effefeeffffeg12/eg28",
  "/eg40/eeg39/eeeffffefeffffeeg46/eg10/efeffffeeffefefffffeg677/bg30/bg21/bbg23/bfffbfbg",
  "39/bfbg28/bbfffffffffbbfbg15/bg155/eeffffeg19/bg14/eeeg11/ebfffaeg28/bg23/efbg10/eg27/",
  "effeg58/bg39/bffbffbfbg11/eg151/"]

/-- Packed bitset 21 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask21 : Nat := sunMask% [
  "g172/bfffffag21/efefffbg31/bg35/eg160/eefffffffffbg30/aeg15/bbbg28/abg10/bafffffffffbf",
  "ffffbg24/eg59/eeg12/eg15/abag57/eg23/ag11/ag47/afeffffffffeg18/afeg74/efffffaaeg11/bg1",
  "6/aag10/bg43/bg26/bag28/bg42/bg17/ag11/ag155/eaffffefffffffeg17/eg23/bfffaeg29/eg10/bb",
  "g12/eg15/ag161/efffffffeg40/eeg33/eeeg27/eg12/eg123/bfffffbfeg180/efffffffffbg25/bffff",
  "fbg434/bfbfffffffffbfbg39/bg35/eg23/eg23/efefffffeg135/eg62/efffffeffeg685/bg30/bg32/b",
  "g14/bffbg41/bffbg38/bffbg172/efffeeffffeg13/bg29/effffaeg11/bg16/abg11/bg12/bg10/eg22/",
  "effffeffeg15/efeg22/eg17/bg39/bfffffbbg12/eg151/"]

/-- Packed bitset 22 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask22 : Nat := sunMask% [
  "cceefdffffff40a239f0235950223f44e65f55bffbc9aaf9446f5df42619f33bbf45665dffffff50231f59",
  "33f9ffffff44a219492f19d9bf994a2f5b446e5df6e65d76263fdcfefdg145/46ffcffffff80a818ffffff",
  "f22a3f84a858953f1f99bf99b33b3bc42f18a32a3fc5681aa23a7a88291ad13d19ffffffe4281fffffff9f",
  "fd59cd6f5e802b18c4ed5cffffffd46cfc44f4fcffffff40a1194f2fd8f0201f48a05a553ffbffffff4020",
  "185f3119e2aaffffffff62367a41211a533119ffffff46301dc9a898513519482f5a402218f4e47c72623f",
  "ffffff646ffcffffff20ff98f07f58ffffff05ef59ffffff99ff9f0f6f18046f18aaefbf4f6fdc62ff7aff",
  "ffff377f3bffffff046f5801ff18157f194d6f5e446f5cccef5cb26f3f7f6ffff4e4fcffffffffe57cf5f5",
  "5df4e45ff4e4fcffffffffecfcf4e4fcf4ec5cf6fe7ff7f45cf6ff7ffffffff7f55ffffffffcecdcffecdc",
  "f5f55dfcef5ef6f65ef4ec5df6e67ffcecfc4564fcffffff01a01843215c99a01f11a058ffffff8ba89801",
  "2018153119a32a3f1560182332fa81a11a9f7139ffffff67223a0120181f351f092ffaf12719c5e6fdf332",
  "3fffffff5465fcffffff00e11860295810219f88a9df153f1b88abf8002118ffffffa22b3ff5611a3733fb",
  "10211a953539ffffff262b1845755c55755d082f5a012318d5fd5d32233fffffff557fffffffff11b119d1",
  "f15955755f57f57d173f1b99b99f113f1d1df119b73f3f157f5933337b11351b11b119ffffff15311999b9",
  "f91135593f7fdbf13319ffffff77777f5575fdg12/c8ae9850255a9f249f0fa458153f1baabeba00249804",
  "2719b33f3f05641e66f67e00251a1f3f1dffffff04e41811261fb3373f082f5aaaaebecfe45cffffff5464",
  "fccceffdffffffeaaabbc8f9f9faaabfe8a8dfffffffc8ac9dc8b8f9fcb89feaeaffede999eabafbc8f9bb",
  "d9b9d9ffffffccecfdc9f8d9ffffffdcefdfc8aad9ccecddfbbabfffffff45fffcffffff01a23c63237e19",
  "223f01a2fc153f3f89aabc4122fc85223ca32a3ff5f23c27327e11333e1133fdffffff0f223c0f233cf137",
  "3d096f7effffffc5ee7df3227f55f6fc4f64ffffffff20e03f40617f32623f02e47fffffffcfe8ff00607f",
  "35713fef6e7f057f3f327f7f01653f11713fffffff1c603f11603ffffffff8ff7f117fffcfe47f3262ffff",
  "ffff676ffeffffff11a0384121785d64ff89a9f83f3f3bffffff27233af5313bbbaaff0f65392332feffff",
  "ff113139ffffff0d2f3801a038513539092f7a0122ffc7e47dffffff7f6efef56cfcfffffff1a81fffffff",
  "f1f85ffffffff53f1bf9e898f53b3ffffffff32f3ff56c5ef33a7af12fbag13/52818f12898f3bd19ff2f5",
  "bf13b19fdfd5dfbaabffdfdfdf577fffffffff9a898f7677ef1601ffffffff53f9bf9a898fffffff52418f",
  "32a3ffdf898ff327af5a91af1f119fffffff7227aff3818f9bf99fffffff12218f5e45cf32ffff574fcg14",
  "5/575fdffffff51f519533159d1311f59b159553f1bddbf9b7777ff553159f33bbf7f733b73337b73fb3bg",
  "12/55311955395951b519593f5bd9bbf9d5f55dffffff5575fdg13/0b03cf02178f0f03ff6e27ff53f3bfa",
  "b8b8f93139f42838ff2a3fff71f9f2f67af0f53af13139fffffff42039f13139f1353ff8af7ag13/2223ff",
  "664fcccecfcffffffaaaafadca9d898a89f88a8d89dbf9f8fa8fa88a8988cb898abafbffff999ffffff88e",
  "fdaf9b999ffffff8ca8988fe8d8fdfdfdf8bfda98af98ccecdcbbaabfdcecfc757fffffffffa8af1f602f5",
  "fffffff64ff5fffffffb8afbfffffff242fffa32fbf256f1f223f7fa9ef9f313f1fffffff2c2f1f313f1f3",
  "1bf1f382f5f30af3ffdff5f322f3f746fffddfffdffffff11bff9513f5999bf9f11bf59153f1fffffff113",
  "f19153f59b33f3f1f7f19ffffff15ff1b117f39ffffff55ff19313f1d513f19193f5b11ff19d5ff5f33ff3",
  "fd57ffddcfffcffffff10b61872377a1ff61fffffff953f1ffababf10329914331ff33f3f15f71933737a1",
  "0f31b57775dfffffff43218113218113ff9183f5a1133f9fffffe323f7f5477fcf465fcffffff00e798406",
  "1f810619f00f3d8157f9b88f99800619a046398a26bbf056fb8637ffe0061da11719fffffff8fe9ff216f9",
  "811759f0a7ffa2f6398c4e5dc3263bf5465ff5ff5fdffffff13b91973ff7bf3bf1f13f159bfbf9b9fb999f",
  "fffff173119ffffffb7711933337b33351bg12/9fb99f13f1f9133d991b3f5f133f19d7f55dbbfbbf57f5f",
  "d7f77ffffffffafabbff323faf7677f27a37ab77f3bebfbbf63233ff7233aa32fbf2f63faa3377a23ab3af",
  "3733fffffff2723ba23633a33373bfb2f7e23233fe7e77efffffff77g147/4665fcffffff22a23e40215c1",
  "0a89f44e57c9dbf9f99b99d082f1c0f2f1ca22a3fc76c5c23367e113f1f11311dffffff04201c81a01ef13",
  "51dffffff00231de6e67f77667fffffff4474fcffffff8fa41ffffffff0241f11f559153f1f89ac9908241",
  "824241af33f3f156418aabefa00251a113519ffffff0424180f6f181335190aff7a11771fc4e55cf2273f7",
  "464fccf6ffcffffffcfa019cf21589f281f8fa05f9fbf1b8fa8988fa0f88f2218af6a3f9f7159af327a8fa",
  "9ba9fb119ffffffff209a8f2038bf373b9f2f5ag12/bff23fdf75fd"]

/-- Packed bitset 23 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask23 : Nat := sunMask% [
  "cceefdffffff40a219f0235950221f44e65d553ffbc8aaf9446f5df42219f33b3f45665dffffff40231b51",
  "33f9ffffff442219412f19d9bf99482f5b44665dc4e65d72223fdceefdg144/c46ffcffffff80a818fffff",
  "fb22a3f80a858953f1b99bf99b33b3b842f18a22a3f856818a23a7a80291a913919ffffff84281fffffff9",
  "ffd19cc6f5e802a18c4ec5cffffffd46cfc4464fcffffff40a0184f2f5850201f40a058553ffbffffff402",
  "018553119e22affffffff62327a40211a513119ffffff442018c9a898513519482f5a402218c4e45c72223",
  "fffffff446ffcffffff00ef18f06f58ffffff00ef58ffffff99ff9f0f6f18046f18aaefbf456f5c227f7af",
  "fffff337f3bffffff046f1801ff18117f194c6f5e446f5cc4ef5c326f3f5f6ffff4e4fcffffffffe45cf5f",
  "55df4e45ff4e4fcfffffffcecdcf4e4fcf4e45cf6ee7ff5e45cf6ff7efffffff5f55dfffffffcecdcfdecd",
  "cf5f55dfcef5ef4e65cf4e45cf6e67ff4e4fc4564fcffffff01a01841215811201f01a058ffffff89a8980",
  "12018153119a32a3f05601823327a01211a1f3119ffffff27223a0120181f351f092f5af12218c5e4fc332",
  "23fffffff4465fcffffff00a11840215810211f88a9df153f1b88a9f8002118ffffffa22b3ff5611833337",
  "b00211a113119ffffff04211845655c55755d082f5a002318d5f55d32233fffffff557ffdffffff11b1195",
  "1315955755f55f55d153f1b99b99f113f19153119b33b3f157f1933337b11311b113119ffffff15311999b",
  "9f9113519193f5bf13319ffffff77777f5575fdg12/88ac984025581f241f0fa458153f1baaaeba0024180",
  "42418b33f3f05641866767e00251a1f3f19ffffff04241801241f33373b082f5aaaaebacfe45cffffff546",
  "4fccceffdffffffeaaabbc8a9d9faaabfc8a8dfffffffc8a899c8a8f9cca89feaaabfcde899eabafbc8f99",
  "bd9b999ffffffccecddc9f899ffffffccefdfc8aa99ccecddfaaabfffffff456ffcffffff01a23c63237e1",
  "1223f01a27c153f3f89aabc0122fc05223ca32a3ff5623c23327e01233e1133fdffffff05223c0f223cf13",
  "73d092f7effffffc5e67c33223f55f6fc4f64ffffffff00e03f40617f32623f00e07fffffff8fe8bf00603",
  "f15713fe66e7f056f3f227f7f00613f11713fffffff04603f01603ffffffff8ff7f117fffcfe47f3262fff",
  "fffff676ffeffffff01a03841217855647f89a8f8373f3bffffff23223af53139abaabf05603823327afff",
  "fff113139ffffff052f38012038113539092f7a0122ffc5e47cffffff7766fef56cfcfffffff1a81ffffff",
  "ff1f81ffffffff53f1bf9a898f1391ffffffff32f3ff56c5cf33a7af12f1ag13/52818f12818f13d19f92f",
  "5af13b19f5fd5dfbaabff57dfdf575fdfffffff9a898f7677ef1201ffffffff53f1bf9a898fffffff52018",
  "f32a3ffde898f3327af1211af1f119fffffff7223aff2018f9bd99fffffff12218f5e45cf32ffff564fcg1",
  "44/5575fdffffff51b11951315951311f51b159553f1bd9bf9977777f553119f33b3f77733b73337b73f33",
  "bg12/553119513119513519593f5bd9bbf9d5f55dffffff5575fdg13/0a038f02178f0f03ff2a27ff53f3b",
  "f8a8b8f13139f42038ff2a3ff571f9f2f27af0f13af13139fffffff42038f13139f1353ff82f7ag13/2223",
  "ff464fcccecfcffffffaaaabac8a9d898a89f88a8d89dbf9b8fa8f888a8988ca898aaafbf9df999ffffff8",
  "8af9a99b999ffffff8ca89889a898ddfdddf8afda88af98ccecdcbaaabfdcecfc757fffffffff20af1f602",
  "f5fffffff64ef5fffffffa8af9fffffff242fffa22f3f256f1f223f7fa8af9f313f1fffffff242f1f313f1",
  "f313f1f282f5f202f1ff5ff5f322f3f746fffddfffdffffff11bff9513f5999bf9f11bf59153f1bffffff1",
  "13f19153f19b33f3f157f19ffffff11ff1b113f19ffffff15ff19113f19113f19193f5b11ff19d5ff5d33f",
  "f3f557ffddcfefcffffff10b21872337a1f321fffffff153f1bbababf10321814321fb33b3f15731932327",
  "a10f31a55775dfffffff432181132181137f9183f5a1133f9f6ff7e323f3f5476fcf465fcffffff00e1984",
  "061d810619f00e1d8157f9b88e998006198046198a26bbf056f98227ffa00619a11719fffffff8ce9ff016",
  "f9811759f086fda0f6398c4e5dc3263bf5465ff5775fdffffff13b119733f7bf33f1f13b1599fbf9b9bb99",
  "9ffffff173119ffffff17711933337b13311bg12/9fb99f13f1f91335191b3f5b133f19d7f55dbbbbbf577",
  "5fd7777ffffffffababbf63237a77677f23a37a373f3bababbf23233ff7233aa32b3f2763fa23337a23233",
  "a33333bffffff27233a23233a33373bfb2f7a23233fe7e77effffff7777g146/4464fcffffff22a23e4021",
  "5c10201f44e45c9dbf9f99b99d002f1c0f2f1ca22a3f45645c22327e113f1f11311dffffff04201c01201c",
  "f1351dffffff00221ce6e67e76667fffffff4464fcffffff0fa41ffffffff0241f11b559153f1b88ac9800",
  "2418042418b33f3f056418aabefa00251a113519ffffff0424180f2f1811351908ff5a11371fc4e45c3226",
  "3f5464fccf6ffcffffff8fa018cf21589f201f8fa05f9f3f1b8fa8988f20f88f2018af2a3f9f7119af327a",
  "8fa99a9f3119ffffffff20188f2018bf373b8f2f5ag12/bff23fdf75fd"]

/-- Packed bitset 24 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask24 : Nat := sunMask% [
  "cceefdffffff40a239f0235950223f44e65f553ffbc9aaf9446f5df42619f33bbf45665dffffff50231f51",
  "33f9ffffff44a219412f19d9bf994a2f5b446e5df6e65d76263fdcfefdg145/46ffcffffff80a818ffffff",
  "f22a3f84a858953f1f99bf99b33b3bc42f18a32a3fc5681aa23a7a80291ad13d19ffffffe4281fffffff9f",
  "fd59cd6f5e802b18c4ed5cffffffd46cfc44f4fcffffff40a1194f2fd8f0201f40a05a553ffbffffff4020",
  "185f3119e22affffffff62367a41211a533119ffffff46301dc9a898513519482f5a402218f4e47c72623f",
  "ffffff646ffcffffff20ff98f07f58ffffff05ef59ffffff99ff9f0f6f18046f18aaefbf4f6fdc62ff7aff",
  "ffff377f3bffffff046f5801ff18157f194d6f5e446f5cc4ef5c326f3f7f6ffff4e4fcffffffffe57cf5f5",
  "5df4e45ff4e4fcffffffffecfcf4e4fcf4ec5cf6fe7ff7f45cf6ff7ffffffff7f55ffffffffcecdcffecdc",
  "f5f55dfcef5ef6f65ef4ec5df6e67ff4ecfc4564fcffffff01a01843215c11201f11a058ffffff8ba89801",
  "2018153119a32a3f1560182332fa01211a1f7139ffffff67223a0120181f351f092ffaf12719c5e6fdf332",
  "3fffffff5465fcffffff00e11860295810219f88a9df153f1b88abf8002118ffffffa22b3ff5611a3733fb",
  "10211a153539ffffff262b1845755c55755d082f5a012318d5fd5d32233fffffff557fffffffff11b11951",
  "f15955755f57f57d173f1b99b99f113f1d15f119b73f3f157f5933337b11351b11b119ffffff15311999b9",
  "f91135593f7fdbf13319ffffff77777f5575fdg12/c8ae9850255a1f249f0fa458153f1baabeba00249804",
  "2719b33f3f05641e66f67e00251a1f3f1dffffff04e41811261f33373f082f5aaaaebecfe45cffffff5464",
  "fccceffdffffffeaaabbc8f9f9faaabfe8a8dfffffffc8ac9dc8b8f9fcb89feaeaffede999eabafbc8f9bb",
  "d9b9d9ffffffccecfdc9f8d9ffffffdcefdfc8aad9ccecddfbbabfffffff45fffcffffff01a23c63237e11",
  "223f01a2fc153f3f89aabc4122fc05223ca32a3ff5f23c27327e11333e1133fdffffff0f223c0f233cf137",
  "3d096f7effffffc5ee7df3227f55f6fc4f64ffffffff20e03f40617f32623f02e47fffffffcfe8ff00607f",
  "35713fef6e7f057f3f327f7f01653f11713fffffff14603f11603ffffffff8ff7f117fffcfe47f3262ffff",
  "ffff676ffeffffff11a0384121785564ff89a9f83f3f3bffffff27233af5313bbbaaff0f65392332feffff",
  "ff113139ffffff052f3801a038513539092f7a0122ffc7e47dffffff7f6efef56cfcfffffff1a81fffffff",
  "f1f85ffffffff53f1bf9e898f53b3ffffffff32f3ff56c5ef33a7af12fbag13/52818f12898f3bd19ff2f5",
  "bf13b19f5fd5dfbaabff5fdfdf577fffffffff9a898f7677ef1601ffffffff53f9bf9a898fffffff52418f",
  "32a3ffdf898ff327af5291af1f119fffffff7227aff3818f9bf99fffffff12218f5e45cf32ffff574fcg14",
  "5/575fdffffff51f51953315951311f51b159553f1bddbf9b7777ff553159f33bbf77733b73337b73fb3bg",
  "12/55311955395951b519593f5bd9bbf9d5f55dffffff5575fdg13/0b03cf02178f0f03ff6e27ff53f3bfa",
  "b8b8f13139f42838ff2a3fff71f9f2f67af0f53af13139fffffff42039f13139f1353ff8af7ag13/2223ff",
  "664fcccecfcffffffaaaafadca9d898a89f88a8d89dbf9f8fa8fa88a8988cb898abafbffff999ffffff88e",
  "fdaf9b999ffffff8ca8988fe8d8fdfdfdf8bfda98af98ccecdcbbaabfdcecfc757fffffffff20af1f602f5",
  "fffffff64ff5fffffffb8afbfffffff242fffa32fbf256f1f223f7fa9ef9f313f1fffffff242f1f313f1f3",
  "1bf1f382f5f30af3ff5ff5f322f3f746fffddfffdffffff11bff9513f5999bf9f11bf59153f1fffffff113",
  "f19153f59b33f3f1f7f19ffffff15ff1b117f39ffffff55ff19313f1d513f19193f5b11ff19d5ff5f33ff3",
  "f557ffddcfffcffffff10b61872377a1ff61fffffff153f1ffababf10329914331ff33f3f15f71933737a1",
  "0f31b57775dfffffff43218113218113ff9183f5a1133f9fffffe323f7f5477fcf465fcffffff00e798406",
  "1f810619f00f3d8157f9b88f99800619a046398a26bbf056fb8637ffe0061da11719fffffff8fe9ff216f9",
  "811759f0a7ffa2f6398c4e5dc3263bf5465ff5775fdffffff13b91973ff7bf33f1f13f159bfbf9b9fb999f",
  "fffff173119ffffff37711933337b33351bg12/9fb99f13f1f9133d991b3f5f133f19d7f55dbbfbbf57f5f",
  "d7777ffffffffafabbff323faf7677f27a37a377f3bebfbbf63233ff7233aa32fbf2f63fa23377a23ab3af",
  "3733fffffff2723ba23633a33373bfb2f7e23233fe7e77effffff777g147/4665fcffffff22a23e40215c1",
  "0289f44e57c9dbf9f99b99d002f1c0f2f1ca22a3f476c5c23367e113f1f11311dffffff04201c01a01ef13",
  "51dffffff00231de6e67f77667fffffff4474fcffffff0fa41ffffffff0241f11f559153f1f89ac9900241",
  "824241af33f3f156418aabefa00251a113519ffffff0424180f6f181335190aff7a11771fc4e55cf2273f7",
  "464fccf6ffcffffffcfa019cf21589f281f8fa05f9f3f1b8fa8988f20f88f2218af6a3f9f7159af327a8fa",
  "9ba9fb119ffffffff209a8f2038bf373b9f2f5ag12/bff23fdf75fd"]

/-- Packed bitset 25 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask25 : Nat := sunMask% [
  "g290/6g27/cfefdcdf7f5fdfffddffff7fcf7ffcff6effffffffef7fffdf7d5g15/6c5fffffffdffdffcfe",
  "ffeef6ffedffd5fffffffdf6cfc4ffcffffffffefabffcfefdffff3bfcfaaffff3fffffffffcfe8bf5f319",
  "fffaeffffffff6f77ff7f23bg15/71bfcffaffffffff4fafff6ffabffff6ffffeabfffffff6g11/effffef",
  "fffdcffffffefffd9ffffffbfffbf9fff985fff18ffffbfffffff6ffffag24/0fffffffff394ffffeg10/5",
  "fffff3f7fffffffecg10/e7fefffdddfff55fffeefcfffffffffefcfff4fcffecfcffff7g33/eefefffefc",
  "ffff5dfffffffffe7efffc7fffeeffffecfc6f6fffffffff7fbbffcfeddfbfb55fffefdfffffffcff99f1f",
  "f11f9f311fffabbfffffff3f33ffffb11g13/efe77f9ffbff1f351f0fafffffef7fcffffffffbbfffffff7",
  "g14/bffffffdf5ff19fdffbdfdf7f1bfffbfb7ff33bffffffff7b3fffffff7f73fb5f711bg14/7b7f5ff7f",
  "f5f755ffffffb7f7bfbfffd5fff7bffffffff5g11/7fb3ffdffddd5ff55fdffffd5f3ffbffffff1fff1d1f",
  "f119ff3f3fffffffbf37g20/9fb1199ffbf9ffffff7fffffff3b3bffffff7f7f7f5f75fdg12/effffeffff",
  "ff9ffdff8ffeff1ffffbaffefb4ff4f81ff7f9g12/6ff7fe1ff5fbg12/aff4f81ff7ffffffff4ffffeaffe",
  "feg12/5ffffddfefffffffffefbg11/bbffefaadfffffffeffc9deffaffffb8bfffeaffffffffefbbfffff",
  "bg14/cfecfdcffbf9ffffffdfefffefaafbdfffdfffbbbfffffff5g11/6faefeefefff5fbbffefaafedf3f",
  "ffcffefccffaffef2afcff2affffffff6ffbfedfbbg14/cf2bfc4ffbfcff3fff4feffeffffffcffeffffaf",
  "ff5ffefcff6g11/e2ffdfefff3ff33f9feeg20/3f7bffffee7fffffff3fffffff7f7g13/9f623f1ff3g20/",
  "dff67f7f62ffffffff6g11/7ff3fedffdfd5ff5fffffbf87fff3fffffff6ff37efff1bbg36/cffff8cffbf",
  "8dfffb94ffffa6fffffdff57fffffff7ffffefffcg11/ag11/95g11/1bfff8f8fffbbg22/bfag21/898g11",
  "/bfffffbfffb3ffffd5g10/dffff7g12/affffeffffff5dfffffffff7f9g15/26bfff2abfffffffff77fff",
  "fb99g16/2fffffaffffffdg16/5ffff6fffff74g148/7fffffffff7ff7ffdffdfdffb1ffdfbfff5f3fffdf",
  "fffb7ff7ffdfb9f9g12/7f33fb7ffbg14/df31ff5ffbf9dfbdf9dfbffbffbbfbdff5ffffffff5ff5fdg20/",
  "effffffd7fffefffff7ffffffcfdfff57dff6c7dffef7g10/7g22/e47dfff7ffff7fffffeg17/667fff64f",
  "dcfecffffffffefeefeffefffdffdffcfeefcdg11/cfeefccffffcg18/dg17/cfecffeffefdfffffdfffff",
  "effeffecffcffffffffdffcfc7f7g11/bfffefffdfffffffefffdg11/bfffffff6f3fffffffbg13/bfff9g",
  "13/efbfbf3fffffffff9f3fbfff3fbg15/7f7fffdg13/bfffffffff9fbfbfffbffb1g11/1fffb93f3f7fff",
  "3f3g13/1fff3bg12/dfff3f3ffffd5f7f7ddffffb3fff3fdfffff7fff3fdf7ffdg15/6fefffffeg12/bfff",
  "1fffffff7ff2bbg10/3fffffffbff3fag21/65e7ffefe3ffffb7ffffa3ffbfbffffff7g13/6dffffffffef",
  "effeffffffbff3bf8ffbff9f7f9faffbbe8fe79fcfefdcffebbfffffffeffffefff1g14/8febffaffffcff",
  "fddfaffffeaf6bbeeff5dfffffffdf67ff5ffdffffffff7g27/9b9ffd99g24/bf77fbff7f5g13/9ffd9f1f",
  "f7f99ffd991fffff7fff7fdffdffffffbf5ff5fd7f7g11/bbg11/7ffbfbbfbbf7fbbffffbf7fffbffff7ff",
  "ffffbfffffffbf37ff3fbbbbg14/37bbfff3fb3f3fbbffbfff3f3bbg15/7g147/6f6fffffffff6ff2ffcfe",
  "ddc9ff99fcfeffc9fff9g13/8fef9cff6abfffffffff7ffeg20/601f9ff3ffff759dffffff3f7fbfefff7f",
  "7f667g35/5fffffddff3f5fffffd9ffffffff3f7ag14/bfffffaffbg14/2f7afffffeffff5dfffffaff7f7",
  "fffffdfff2f7fff7ffcdfefffffffffefeeffefeddcdfffdfffffffdfffdfcffcdcffecfcffffffffeg14/",
  "edg19/eefecffefdffffffdfeffeg15/effffffff"]

/-- Packed bitset 26 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask26 : Nat := sunMask% [
  "g290/6g27/cfefdcdf7f5fdfffddffff7fcf7ffcff6effffffffef7fffdf7d5g15/6c5fffffffdffdffcfe",
  "ffeef6ffedffd5fffffffdf6cfc4ffcffffffffefabffcfefdffff3bfcfaaff7f3fffffffffcfe8bf5f319",
  "fffaeffffffff6f77ff7f23bg15/71bfcffaffffffff4fafff6ffabffff6ffffeabfffffff6g11/effffef",
  "fffdcffffffefffd9ffffffbfffbf9fff985fff18ffffbfffffff6ffffag24/0fffffffff394ffffeg10/5",
  "fffff3f7fffffffecg10/e7fefffdddfff55fffeefcfffffffffefcfff4fcffecfcffff7g33/eefefffefc",
  "ffff5dfffffffffe7efffc7fffeeffffecfc6f6fffffffff7fb3ffcfeddfbfb55fffefdfffffffcff99f1f",
  "f11f1f311fffabbfffffff3f33ffffb11g13/ef677f9ffbff1f351f0fafffff6f7fcffffffffbbfffffff7",
  "g14/bffffffdf5ff19fdffbdf5f7f1bfffbfb7ff33bffffffff7b3fffffff7f73fb5f711bg14/7b7f5ff7f",
  "f5f755ffffffb7f7bfbfffd5fff7bffffffff5g11/7fb3ffdffddd5ff55fdffffd5f3ffbffffff1fff1d1f",
  "f119ff3f3fffffff3f37g20/9f31199ffbf9ffffff7fffffff3b3bffffff7f7f7f5f75fdg12/effffeffff",
  "ff9ffdff8ffeff1ffffbaffefb4ff4f81ff7f9g12/6ff7fe1ff5fbg12/aff4f81ff7ffffffff4ffffeaffe",
  "feg12/5ffffddfefffffffffefbg11/bbffefaadfffffffeffc9deffaffffb8bfffeaffffffffefbbfffff",
  "bg14/cfecfdcffbf9ffffffdfefffefaafbdfffdfffbbbfffffff5g11/6faefeefefff5fbbffefaafe5f3f",
  "ffcffefccffaffef2afcff2affffffff6ffbfedfbbg14/cf2bfc4ffbfcff3fff4feffeffffffcffeffff2f",
  "ff5ffefcff6g11/e2ffdfefff3ff33f9feeg20/3f73ffff6e7fffffff3fffffff777g13/9f623f1ff3g20/",
  "dff67f7f62ffffffff6g11/7ff3fedffdfd5ff5fffffbf87fff3fffffff6ff37efff1bbg36/cffff8cffbf",
  "8dfffb94ffffa6fffffdff57fffffff7ffffefffcg11/ag11/95g11/1bfff8f8fffbbg22/bfag21/898g11",
  "/bfffffbfffb3ffffd5g10/dffff7g12/affffeffffff5dfffffffff7f9g15/26bfff2abfffffffff77fff",
  "fb99g16/2fffffaffffffdg16/5ffff6fffff74g148/7fffffffff7ff7ffdffdfdffb1ffdfbfff5f3fffdf",
  "fffb7ff7ffdfb9f9g12/7f33fb7ffbg14/df31ff5ffbf9dfbdf95fbffbffbbfbdff5ffffffff5ff5fdg20/",
  "effffff57fffefffff7ffffffcfdfff57dff6c7dff6f7g10/7g22/647dfff7ffff7fffffeg17/667fff64f",
  "dcfecffffffffefeefeffefffdffdffcfeefcdg11/cfeefccffffcg18/dg17/cfecffeffefdfffffdfffff",
  "effeffecffcffffffffdffcfc7f7g11/bfffefffdfffffffefffdg11/bfffffff6f3fffffffbg13/bfff9g",
  "13/efbfbf3fffffffff9f3fbfff3fbg15/7f7fffdg11/7fbfffffffff9fbfbfffbffb1g11/1fffb93f3f7f",
  "ff3f3g13/1fff3bg12/dfff3f3ffffd5f7f7d5ffffb3fff3fdfffff7fff3fdf7ffdg12/7ff6fefffffeg12",
  "/bfff1fffffff7ff2bbg10/3fffffff3ff3fag21/65e7ff6fe3ffffb7ffffa3ffbfbffffff7g13/6dfffff",
  "fffefeffeffffffbff3bf8ffbff9f7f9faffbbe8fe79fcfefdcffebbfffffffeffffefff1g14/8febffaff",
  "ffcfffddfaffffeaf6bbeeff5dfffffffdf67ff5ffdffffffff7g27/9b9ffd99g24/3f77fbff7f5g13/9ff",
  "d9f1ff7f99ffd991fffff7f7f7fdffdffffffbf5ff5fd7f7g11/bbg11/7ffbfbbfbbf7fbbffffbf7fffbff",
  "ff7ffffffbfffffffbf37ff3fbbbbg14/37bbfff3fb3f3fbbffbfff3f3bbg15/7g147/6f6fffffffff6ff2",
  "ffcfeddc9ff99fcfeffc9fff9g13/8fef9cff6abfffffffff7ffeg20/601f9ff3ffff759dffffff3f7fbfe",
  "fff7f7f667g35/5fffffddff3f5fffffd9ffffffff3f7ag14/bfffffaffbg14/2f7afffffeff7f5dfffffa",
  "ff7f7fffffdfff2f7fff7ffcdfefffffffffefeeffefeddcdfffdfffffffdfffdfcffcdcffecfcffffffff",
  "eg14/edg19/eefecffefdffffffdfeffeg15/effffffff"]

/-- Packed bitset 27 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask27 : Nat := sunMask% [
  "g432/4ffdffffffffefafffeg13/bbffff7fffffffffcffdffdfbdg16/7g39/efbfff6fffbffff7ffffebf",
  "fffffffeg11/effffefffffeg10/dfffffffbfffbf9ffffcdffffcg17/ag24/8fffffffffbbeffffeg10/5",
  "fffffbf7ffffffffdg10/eg13/dfffeefdfffffffffefdfffcfdffecfdg63/efffffcffffeeffffeffdeg1",
  "3/bfffffefffbg17/dff9bfffffffbfbg17/bbffffb3g18/7fbffbffbfffbfefbfffffff7fcg17/7g23/7f",
  "fbbffffbffff7ffbfffbfbg26/7bfb7f7bfbg18/7g16/b7f7bfbffffffff7bg164/effffeffffff9ffdfff",
  "fffff3ffffbaffefbcffcf89ffffdg15/7fe3ff7fbg17/81ff7ffffffffeffffeaffeg14/dffffdg144/5g",
  "11/6ffffeefffff7g11/dg11/cffefffffffcg17/edg22/ecffffcffffffeg11/cffeffffffff5ffffcg14",
  "/efffffeffffff77fffeeg66/bffff3g23/effff62g32/5ff5g20/eff7fefffdg43/8cffffcffffbbeffff",
  "fefffffdff57g16/cg23/bg17/8f9g27/bg37/bfffffbfffbbffffddg15/7g17/effffff5dg46/7ffffbg4",
  "8/5g170/7g14/bffffffff5f3fffdg35/7ffbg20/5g13/bfffffbbfffffdffffffff5g25/efffffff7fffe",
  "fffff7g12/7fdffedfdg40/7dfff7g28/677fffefffcfecffffffffeffffeffeg15/dg11/cffefedffffcg",
  "18/dg23/effffdg11/effeffedg11/dffffd7g13/bfffeg15/dg11/bfffffffffbg21/bg23/3fffffffffb",
  "fbfbg188/eg18/bg40/eg24/7ffffebg10/e3g11/7g13/7fffffffffefeffeg18/dfffffefffffdg28/eg2",
  "4/effffeffffffeffffeefeffeeg11/dfefffdffdffffffff7g28/b9ffdb9g26/77fbff7g21/1ff7fdffff",
  "bbbfffff7fffffdffdffffffbf5fffffff7g11/bg17/bffbff7fffffffbg27/3fffbfbbfbg16/bbfff3fbb",
  "fffbbffbg171/eg17/efffffbffbbg25/bg45/bfbfffffffffbfffffffbfffbfeffffffffeg36/5fffffdd",
  "ff3fffffffd9g11/eg14/bfffffbg20/bg20/7f7fffffdfff6f7g151/"]

/-- Packed bitset 28 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask28 : Nat := sunMask% [
  "g318/effffedfffffffffddffff7fcffffcg12/efffffdffdg17/cdfffffffdffdffcfffffeg17/dffeg29",
  "/3bffffag17/abffff7bg40/7bg22/efffff6fffffabg29/dg29/df5fff5g55/cg15/7g40/77g16/efcfff",
  "4fffffcfcffff7g47/7g10/e7efffc7g12/dg22/dfbg20/ddfffffff9ffd9ffffbbg10/bfffff9g14/eg11",
  "/dfffbfcg11/cfffffffffbg31/dff9bffffbffffff3bg21/b3fffffff7ffbfb5ff9fbg24/5ffd7ffffffb",
  "fffffffffddffffbg29/ddg13/5ffffbg10/dfdff59dg36/dff599g12/7g17/7g35/9ffdffaffeff1ffffb",
  "fffefbfff4ff1ff7f9g12/6ff7fe5ffdg14/eff4f8g12/6g23/5ffffdg30/effag12/9dfffafffffcbg16/",
  "bfffffbg14/cffcfdg12/dfffffeffeffdfffdffffbbg25/efffff5fffffeffeffdffffffffefffffeg20/",
  "6fffffdg17/cg17/5g14/effffffff5ffeg20/dfffff3ff33ffffeg30/7fffffff3g23/9ffebg25/dff67f",
  "7ff2g29/dfd7ff5fffffffb7fff3g10/37ffff5bbg41/9g11/9g15/57fffffff7g32/bg17/8f9fffbbg22/",
  "bfbg21/c99g69/5g12/bg16/6bffffbbg34/6g29/5g11/eg169/dfffbffffffff5g14/7g20/7ff3fb7ffbg",
  "14/dff7ffffffffdffffddffffbffffffdff7ffffffff5ff7g170/dffdffeffeffdg14/effcffffeg18/dg",
  "17/cffcg25/ecffdffffffffdffefcg18/eg11/eg15/bfffffff6fffffffffbg13/bg17/efffbg13/bg196",
  "/eg12/bfffbg11/bg11/bfffffffbffffeg22/deffffff3ffffbg18/7g41/bfffff9fffbfffffbfffff9g7",
  "7/dfffffffdg45/bbfffdb9g24/bff7fbg18/9ffd9fffffffdfffbb1fffffffff7fdffdffffffff5ff7g29",
  "/7ffbffbfbg10/bfffffbg11/bfffffffbfffffbffbfbg15/7bbg10/bbg195/dfcfff9fffffffeg23/cg17",
  "/eg21/c9g10/dbdg58/7g17/d9g10/7ag41/ag10/7dfffffbg23/eg22/dddg20/ddffffcg25/edg20/efeg",
  "12/dg20/effffffff"]

/-- Packed bitset 29 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask29 : Nat := sunMask% [
  "g318/cfffdcg10/ddffff7fdffffcg18/dffd5g17/7g13/cffffeg18/dffffcg33/bg47/3g17/bg23/bfff",
  "ff7fffffbg31/cffffffeffffbg12/bfffffdffffcg12/7g40/bcffffeg10/7fffff7g28/dddfff75ffffe",
  "fdfffffffffefdfff4fdfffcfdg39/eg12/7g10/e7ffffc7g12/dg22/dfbg21/dfffffff9g27/dg25/bfff",
  "ffag11/dg39/dfdff9dfdffbdffffffbfffffbg24/7ff3fb5ff1fbg15/bg19/b7ffbfbfffd5ffffbg30/dg",
  "13/5ffffbffffff7fffdddffffdg65/bffffff7g35/9ffdff8ffeg11/efb6ff6fe9ffffdg15/7fe5ffdg17",
  "/efag12/6ffffeg18/5ffffdg162/efffff7fffffeffeg14/effeg20/7g41/7g14/effffffff7g23/dffff",
  "f7ff37fdffeg65/ag26/dff67ffff2g32/5ff5fffffff87g11/7ff77eg47/ag11/b6fffffeffffffff57g4",
  "0/9g17/8f9g27/bg23/afbg17/bfffbfffffddg40/5dg52/ddg46/5g181/dfffbffffffffdg10/bffffffd",
  "g26/bg17/bg14/dffffbfffbfbg12/dg179/cffeffdg11/effefedffffeg18/dg20/eg19/efffffedffdff",
  "ffffffdffffdg18/eg11/eg47/bg35/bg64/b1g11/3g33/7bg16/7g13/dfffff3fffffdg11/dffffdg36/b",
  "g35/bffffeg23/effffffbfffff7ffffe3g11/7g41/cg21/dg24/eg41/eeffffeg12/dg176/7ffbffbfbg1",
  "2/7g23/bfffff3ffbfbg17/bffffff3ffffbffffff3ffbg182/cffdfc9ff9ffeffffcg18/dffffcg17/eg2",
  "1/a7g10/7ffffffff3fffffffff7ffff67g35/5fffffddg10/d9g11/eg64/7fffffdfffff7g151/"]

/-- Packed bitset 30 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask30 : Nat := sunMask% [
  "g465/ag17/ag47/3fffffeg23/eg56/bg11/5fff7g13/6g29/8g11/eg15/7fffffff7g32/dg17/efdfffdf",
  "ffffcfdg45/effffffdg10/efffffcfffffefffffcfdg27/5g14/dffdfffffdff9ff5g17/bfffffbg17/77",
  "fbfffff1fff9f6g11/cg44/bbffffbffffff7bfffbfbg16/7fffffff7ffbfb7ffbfbg18/7g16/bg15/bg17",
  "6/9ffdffafffff1ffffbaffefbfff5f91ff7f9g12/6ff7fe1ff5fbg15/7f91ff7ffffffff6g23/5ffffdg2",
  "7/bffeffaffffffffefffddfffafffffcfffffeg35/dfdcffff9g12/effeffdfffdffffbbg31/7fffffeff",
  "effdg14/eg11/effffffff6ffffedg23/4ffffcffffff6g11/cffeffffffff5ffefcg27/b7ffffeg29/e7g",
  "34/bff5g26/e7f7ffag32/7ff5fffffffbg15/bfffff5fbg41/9fffffbfffff97g14/57fffffff7g32/bg1",
  "2/7bfffaf8fffbg23/bfeg21/b99g22/7fffff5g40/5g12/dg16/6fffffeg35/3fffffeffffffdg16/5g11",
  "/4g173/9ffffffff5fffffdffffffff7g23/3ff7ffbg17/1ff5ffffdfffdfdg12/dffdffffffff5ff7g179",
  "/effdg14/efcdffffcg18/dg26/efdg17/ecg11/dffcfcg46/bfffffff7g23/bg23/3g11/bg209/bfff5g1",
  "0/bg12/7g10/7g23/75f7fffffbfffff7g17/7g41/effbff9fffdfeffbbg25/effffffff1g20/affffffff",
  "ddfafffffeffffffff5dfffffffdff7g42/dbdffd99g24/bff7fbg24/1ff7f99ffd9b3fffffffff7fdffdf",
  "fffffff5ff5g32/bffffbg10/bg10/7g14/bfffffbffbfbg15/7fbfff7fb3fffbbg198/9ff9ffefffff9ff",
  "fdg13/9ffffdfffeg35/99g10/d9dg12/effffffffeg36/7g11/dfffffd9g10/7ag40/7bg10/ddg10/7g11",
  "/7ffffffeg144/"]

/-- Packed bitset 31 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask31 : Nat := sunMask% [
  "g21/bfbffff7ff7ff7g10/afbfffffffff6bbfbfbbff7feg11/7fffbf3fbg25/bff7bg13/ef6bffeg178/e",
  "7ff7adfffffffffbbf7fb3fefff3bfffa3ff7fb1bfffbfbg10/bbg18/dfff7bcfff7ff7fb5fc7ff7cfffff",
  "fd7fdfdg27/77ffbf37ff7g11/bfb9ffff73ffefag18/dg26/3ffbfffff7ff6f21ff6f6fffbffbg37/77g1",
  "4/dfffff5f7fff7afaffff6fffddg12/3ffffbg18/1ffffbcfff5fffffffeeff7efaffff7g32/77ffef6fe",
  "fffffffffcfcf7f4g12/7g46/7fffffffff6ffdefffc5dfef6fffefffdg22/dfdfffffbbg14/dfffffdfbf",
  "ffbffbffbfffffdg11/dfbfffbg19/dfffbf8bffffffffdfcffffffbffbg25/effffedffdffebfbfffffff",
  "ffbfffffbf99g11/7ffffbfb7ff3fb5ff5g26/5ff57fdfffdff7f3fff7ffff7bg31/9dbffffff77f7fff7f",
  "fbbfffd9ff7ffdffff7bfffffff77ffdb7ff7fffffffffbfbg20/dffdff7fffdbfff39fffffff7ff7g35/5",
  "fffff67fffff1bfffebag10/3bfbff3ffffefefff7fefffdffffffbg26/eff5g10/e7g12/dg30/eefeffff",
  "fffffbff9dfafafffffebffefefffffb99fffbffdffdfffbg28/deffdffefaddcefcddfbfbbg25/effffff",
  "fff7ff7feffffff7ffffefffffeg11/e7ff7feffeg45/7ffffffff7fe7g31/efffff7ff77feefeg17/6g11",
  "/e7f2fff3f7ffffffff7g36/7g10/67f7af2g29/9fd7ff5fffbfffb3fff3g10/33ffff73bg10/7dg12/bbf",
  "fbbg19/bfffbg15/57dffffff7g32/dg17/999f7fbbg14/7ffdg38/3ffbffffffff7fbbg46/5g17/cdg10/",
  "ebfffffbffffebg11/dffff3bg34/ebff7f5dg10/5g167/bfffffffffbf37fffff3bffffbg12/bfbfbbfff",
  "fb3ffff3fbg40/7bfffffdfff7fffffffff7f7fdg306/eg11/66g11/effbfffffff2ffffffbffbf27ffbg1",
  "3/7fffbg20/bg11/6g17/eg22/dfffd9ffffffbffffbg13/bff9ffffffbffffffbfff9bffffffdfffdfbff",
  "fbbg18/dbffbg11/9fdfffdfffffffdffffdg24/5ff7ffffffffdfffbg16/7bffbffbf7ffffb7ff3ff5ff7",
  "g26/5ffffbdbfffbg12/7bg28/dff9f9ffffffb3fffb9fffbbfffffff3f59ffff7fffbfbffb7ffb9ffffff",
  "fffddffff7g21/7fdfffffffbfff79dfff5ddfbfbbfdff7g30/7f3fff7bffffbbffffb9g18/bfff393ffff",
  "bg30/1fffbb9fffffffff7ddffffdffffff7g32/7fffffffbf7fffffbfbbff3f3bg13/2ffbfaaffffag31/",
  "bffbbfffffff7f3bfe7f7feg177/9fcfffffffef77efffffffff9bdfbff7ffffffffafa7ffffe7efffffef",
  "ffffffbfbbg20/bfdbffffffffefbbg47/7fb7fffbfffffffbffd9ffffff2fff7bffffff37ff19afffff7f",
  "fffffbffbg19/73ff3beeff7fffffffeefffdfbffbf76g26/dfdfffffaff6ffffffdg10/4g12/bfbfffdfa",
  "ff7ffdffdfffff7bg25/9fffdg19/dff5ff"]

/-- Packed bitset 32 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask32 : Nat := sunMask% [
  "g21/bfbfff77ff7ff7g10/afbfffffffff63bfbfbbff7fe7g10/7fffbf3fbg25/bff7bg13/ef6bffeg178/",
  "e7ff7adfffffffffbbf7fb3fefff3bfffa3ff7fb1bfffbfbg10/bbg18/dfff7bcfff7ff7fb5fc7ff7cffff",
  "ffd7fdfdg27/77ffbf37ff7g11/bfb9ffff73ffafag18/dg26/3ff3fffff7ff6f21ff6f67ffbffbg37/77g",
  "14/dfffff5f3fff7afaffff6fffddg12/3ffffbg18/1fff7b4fff5fffffffeeff7efaffff7g32/77ff6f6f",
  "efffffffffcfcf7f4g12/7g22/7g23/77ffffffff6ff5efffc5dfef6fffefffdg22/dfdfffffbbg14/dfff",
  "ffdfbfffbffbffbfffffdg11/dfbfffbg19/9fffbf8bffffffffdfcffffffbffbg25/effffedffdffebfbf",
  "ffffffffbfffffbf99g11/7ff7fbfb7ff3fb5ff5g26/57f57fdfffdff7f3fff7ff7f7bg31/9dbffffff77f",
  "7fff7ffbbfbfd9ff7ffdf7ff7bfffffff77ffdb7ff7fffffffffbf3g20/dffdff7fffdbfff39fffffff7ff",
  "7g35/5fffff67fffff1bfbfebag10/3bfbff3ffffefefff7fefff5ffffffbg26/eff5g10/67g12/dg30/ee",
  "fefffffffffbff9dfafafffffebffefefffffb99fffbffdffdfffbg28/deffdffefaddcefcddfbfbbg25/e",
  "fffffffff7ff7fefff7ff7ffffefffffeg11/e7ff7fe7feg45/7ffffffff7fe7g31/efffff7ff77feefeg1",
  "7/6g11/e7f2fff3f7ffffffff7g33/bff7g10/67f7af2g29/9fd7ff5fffbfffb3fff3g10/33ffff73bffff",
  "ff7fff7dg12/3bffbbg19/bfffbg15/57dffffff7g32/dg17/999f7fbbg14/7ffdg38/3ffbffffffff7fbb",
  "g46/5g17/cdg10/ebfffffbffffebg11/dffff3bg34/ebff7f5dg10/5g167/bfffffffffbf37fffff3bfff",
  "fbg12/bfbfbbffffb3ffff3fbg40/7bfffffdf7f7fffffffff7f7fdg306/eg11/66g11/affbfffffff2fff",
  "fffbffbf27ffbg13/3bffbg19/bbg11/6g17/eg22/dfffd9ffffffbffffbg13/bff9fbffffbffffffbfff9",
  "bffffffdfffdfbfffbbg18/dbffbg11/9fdfffdfffffffdffffdg24/5ff7ffffffffdfffbg16/7bffbffbf",
  "7ffffb7ff3ff5ff7g26/5bfffbdbfffbg12/7bg28/dff9f9ffffffb3fffb9fffbbfffffff3f59ffff7fffb",
  "fbffb7ffb9fffffffffddffff7g21/7f5fffbfffbfff79dfff5ddfbfbbfdff7g30/7f3fff7bffffbbffffb",
  "9g18/bfff393ffffbg30/1fffbb9fffffffff7ddffffdffffff7g32/7fffffffbf7fffffbfbbff3f3bg13/",
  "2ffbfaaffffag31/3ffbbfffffff7f3bfe7f7feg177/9fcfffffffef77efffffffff9bdfbff7ffffffffaf",
  "a7ffffe7efffffefffffffbfbbg20/bf53ffffffffef33g47/7f33ff7bfffffffbffd9ffffff2fff7bffff",
  "ff37ff19afffff7ffffffbffbg19/33ff3b6eff7fffffffeefffdfbffbf76g26/dfdfffffaff6ffffffdg1",
  "0/4g12/bfbfffdfaff7ffdffdfffff7bg25/9fffdg19/dff5ff"]

/-- Packed bitset 33 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask33 : Nat := sunMask% [
  "g318/effffeg16/7feg57/7fcfffffffff5g13/dffffdg52/9fffffbg23/dg29/bg83/7f7fff7g49/3ffff",
  "fcg15/7g40/77g16/efcfff4g73/efffc7g35/dfffffffbg15/dfffffffbfffbfffffbg17/dg25/dfffbf8",
  "fffffffffdfcfffffffffbg25/effffedffdffeffbg38/7ffbff5ffdg26/dffd7g10/bffffffff7g32/9dg",
  "29/dfffffbfffffff7ffffffff7g38/7ffffffffb9fffffff7ff7g35/dfffffeg11/eg25/efff7fefffdg4",
  "7/eg13/dg30/effeg12/9dfffafffffebg16/bffdffdg32/dffffffffaddcfffdffffbbg25/eg14/eg11/e",
  "fffffeg20/eg56/e7g31/efffff7fffffeg35/6fffff7g59/7g32/9fd7ff5ffffffff3fffbg10/3fffff7b",
  "g70/5ffffffff7g32/dg17/99dffffbg59/bg10/bbg46/5g17/cdg10/effffffbg17/dg41/bffff5dg178/",
  "bg53/3g49/dfff7g11/7g308/eg11/eg15/bfffffff6fffffffffbfeg107/bg21/bg25/dg29/dg15/bfdg1",
  "1/dffffdg24/5g11/dfffbg23/bg43/5fffffdg17/7g47/dg15/dg71/dfffffdfffffffdg176/7g17/bbff",
  "fffbg13/6fffffbffffeg34/bg10/bbfeff7g179/9fcg11/eg27/bfffffffefffffeg33/dbg11/bg47/7g1",
  "7/ddffffff6fff7g13/eg35/7fff7feg11/efffffffffbf7g27/dfdfffffeg20/dg20/efffffdg35/dg29/"]

/-- Packed bitset 34 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask34 : Nat := sunMask% [
  "g57/6fffbfffff7feg11/7fffff7g51/eg183/eg107/dg31/bfffff7g71/3g88/7ffffeg24/7g23/bfffff",
  "cg11/eefffeg39/7fffeg17/7feg77/cfffffffffeg28/dfffffbg23/bg53/dfffff8bg46/effffedffdff",
  "effbg17/bg26/5ffdg32/dg17/7g48/7g11/7g16/77g40/dg23/7ff7g79/eg71/dg49/afafffffefffeg16",
  "/dffdg32/dg11/defffffffbg41/eg17/eg17/eg241/dfff5fffbffff3g14/bfffff7g51/bg19/5fdg39/d",
  "g39/7g41/3g61/5g41/eg17/7g39/7f5g179/bfffffffffbg29/bfbg65/7fffffffff7g322/eg23/afffff",
  "fbffffe7g41/bg52/dffffdg25/bg28/dg29/dbg16/dg16/dg24/5g11/dg24/bg16/5g29/5fffffdbg16/7",
  "g60/7g59/7g142/9fffff9g11/dffffdg39/7fffffffff7g11/3fbg14/6ffffeg37/bg16/eff7feg177/df",
  "cg25/bg11/bfbfffffefeg37/bg64/bg23/3g53/7bg16/effffdg36/dfffffag47/dffffffff7g26/9g29/"]

/-- Packed bitset 35 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask35 : Nat := sunMask% [
  "g342/eg59/cg23/dffdfdg37/7g71/3g88/7ffffeffffff6g41/1fffffcg12/eg43/7g17/cfdf7feg59/7g",
  "17/cfffffffffefffdg24/dg29/bg53/dfffff8bg46/effffedffdg41/bffffffff5ff5g26/5ff7g20/7g4",
  "8/7g11/7fffffff7g157/eg71/dg43/bfffdfafafffffeg11/bffffffffdffdg32/dg12/efcfffffbg53/e",
  "fffffeg259/dfff5ffffffff3g14/bg57/bg19/5g59/9fdg19/7g41/3g61/5g17/cg81/7f5g11/dg215/bg",
  "59/7fffffffff7f7fdg306/eg35/ag11/a7g41/bg52/dffffdg25/bg16/bg11/dg29/dbg28/dffffdg24/7",
  "g11/dg29/7g41/5fffffdbg16/7g29/dffffdg25/7g59/7g28/dg176/7fffffffff7fffffffbfff3g16/2f",
  "fbfeg55/7f7g179/dfcg21/9fdg21/efeg37/bg81/dffffff3g23/7g29/7bg17/eg10/7eg28/dg26/eg14/",
  "bg11/dffdg32/9g23/dffdff"]

/-- Packed bitset 36 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask36 : Nat := sunMask% [
  "g28/7g28/6g77/7g187/eg27/eg60/dg143/dg73/7fff7g55/cfff5g11/7g40/77g22/6g77/c5ffff6g30/",
  "dg85/dfffffcfffffffffdg37/effffeffffffeg47/5ffdg26/dffdffdfffdg13/7g32/dg44/7g41/dffdf",
  "f7ffffffff7ffffffff7ff7g35/dfffffeg37/efffffffffdg47/eg13/dg33/eg17/efffffefffffefffff",
  "ffdg42/dfffdffffedddfffdg46/eg17/eg11/eg98/eg47/6g98/dfd7ff5ffffffff7g14/7fffff7g71/5g",
  "185/5g101/5dg282/dfff7g332/eg23/7g11/6g245/5ff7ffffffffdg20/7g50/5fffffdg17/7g47/dg14/",
  "7fffff7g23/dg29/dg12/dffff5dg84/dg36/5fffffdfffffffff7ddg44/7g23/7g14/6g62/7g181/cg11/",
  "eg27/efffffffeg39/dg86/7fff7g49/7fffffeg11/eg39/dfdfffffefffffffffdg37/dg35/dfffdg25/"]

/-- Packed bitset 37 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask37 : Nat := sunMask% [
  "g303/cfcg12/e7fe7eg13/7ff7fc7ff5cffffffe7fe7ee7ff7fdffd5g14/7fd5fffffffdffd7fcffffecff",
  "fdg13/d7fefdg27/31ffbf37ff7g11/3f31dfff73g14/2ff7efbfb1g14/7f33ffffffff3f7bffffffff6fe",
  "5ef6f67ffffabg19/72fff8fefffefffffff7fffbfffffffbffff7fff7f46ff78g12/66ff7g31/9ffffbcf",
  "fffefffffffeff7eg27/dfdfffdddfff75ff6f6g11/cfdf6f4fdg13/7g29/efeg12/7ffffffff6ff7ffffc",
  "7dfffffffefffdg13/bffffffffdfbfffffbbg11/bff9fffffff9fff9g14/bfffffbffdg13/eg11/9fffbf",
  "8bffffffffdfdfffffffffbg29/dcdff99feffbg13/9g21/bfa7ff3fb5ff1fbg12/effbfaffffff5ff57ff",
  "ffffadfffffdffd5d7ff3bg19/73f5f9fffddfffffff77f7fff7fffbffffff77ffdddff59dffffff77fffb",
  "73fffbdffddg13/d7f5ddg17/bffffdfffffff7ff7g21/bfef8dffdfe9ffd9f2ff67efffffffbfebb6bf6b",
  "e0ff759ffffff2ffe3efff77e5ffddg13/aff498g12/0bfffefffffffff65fffffff5ffffdg13/afefbg12",
  "/eafafffffffffbff9deafafffefcbfffffffeffbbbfefbffcaf9bbg12/cefcfdg12/dfffffcefedfdefcd",
  "dfffabg19/73feffffffff7fffff63faff7ffffffbffffeffag20/67ffff7bfbg14/effag14/7bg11/7fef",
  "fffffff7ffeg17/6ffcffdff3ff33f6ff67g13/2g21/3g10/d3g13/9ff8bg25/dff4fffff2g26/cffdfc5f",
  "f5fffbfbfa7fff3fffffff7ff33ef7ffbbffffff6fff3g25/cffff9ffffffdbffbbffffffcffefffff47df",
  "fffff7ffefeg13/bfcg11/9g17/8b9f7fbbg14/7fefff3fbfbfbffbg16/899fffffff3fdbffffffff7ffdg",
  "32/bfcfffffffefff19g11/bbg13/7f5f9fffffffffabafffffefffd9bg13/7f2fag21/edef7f5ddffffff",
  "fffefcg156/73fff9ffffffdffbffffffff5g10/b77ffffdffff9ffffff7ffbffffffff7bfbg14/dffbf9f",
  "fffffdfffffdffffbdfffffd7g11/7fffdg157/efefedefdfcdffdffeefeffdg11/eefefecefffeg18/ceg",
  "16/cffcg19/efefffedffdfdffffffdffefcg13/affffeeg10/e6g11/affbfffffffa6g10/afffbff3ffff",
  "abffbg14/effbfffffffb3ffffbffffff6g17/eg21/9dfffddg11/bg12/bbff99dfffdfffffffbg11/9fff",
  "9bg12/dfff99fffffffbffbbffffffdfffdfdfffdfffffbfdffffdg13/2fffafefffe7fff9fffffffd7ffb",
  "ffffffff2ff99f7ffbfffffff77ffbbfbfffeg19/6ffdcffffff53fffb5bfffed7g10/7g24/7ffffdffffd",
  "fffffff7fffff7g11/7ffdg14/7fffff7ffffffffdg26/7g14/dg13/d7g175/7ffaffffaf7fffffbffbf63",
  "ffbg13/2ffbfabffffe2bfbbbg12/a7f7bafffffff7f7bbffffffe7fffff7f7feg169/2fefffffdfcfff9f",
  "ff6ff7g10/99dffff5dffff1cfffffff7fe7efffffeffff5g14/6f01cfffffff3f5fffffffff7fffffef67",
  "ffff6g36/5g17/d9ffffff2eff7bffffff7fff7baafffb2aff7bg12/bfffd9ffffff3bff7g14/effddffff",
  "ff7eg19/cfdcfffdcdfffdfeffeg14/effcfdg23/edffdg17/cdg13/dffffeg15/effdffffd"]

/-- Packed bitset 38 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask38 : Nat := sunMask% [
  "g342/cffffcg18/dffdg32/cffffedg17/dffffdg167/eg11/bg12/7fffffdffffcg12/7g40/bcffffeg11",
  "/eg33/dfdfff7g17/cfdfff4fdg45/eg29/eg13/dg24/bg29/9g41/eg17/8g53/dff9fffffbg13/bg24/7f",
  "f3fb5ff1g17/bffffffff7ff7fffffffbdffffffffdfffffbg38/7g10/bffffff7ffffddffffdg12/7g95/",
  "9ffdff3g14/efb6ff6fe9ffffdg15/7fe5ffdg14/affefag12/5g23/5ffffdg168/7fffff7fffff7g11/ef",
  "feg20/7g23/eg17/7g14/effffffff7g23/dg11/7g68/ag29/7fffff2g32/dff5fffffffb7g11/7ff7feg4",
  "2/effffbg11/bg15/4g13/eg27/9g17/8f9g51/afbg69/5g53/dg41/efffff5g182/dffbg19/bffffffdff",
  "ffdg21/bg17/bg14/dffffbdg22/dg162/dffffcdffdffffffffdg11/effefecffffeg18/dg17/effeg19/",
  "efffffefffdg13/dg18/eg35/eg23/bg35/bg64/bg12/bg29/9g22/bg11/bffffffdg17/dffffdg23/e7g2",
  "8/bg23/eg23/effffff7ffffb7ffffedg11/7g149/dg176/7ffbffffbg12/7g23/bfffff3ffbg14/bffffb",
  "g27/7g179/dfcfff9g17/9fdg11/cg17/eg21/ag11/7g17/6fffff6g55/9ffffffeg46/bg186/"]

/-- Packed bitset 39 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask39 : Nat := sunMask% [
  "g342/effffeffffffeffefeeg26/dffffffffdfffffcffffeg18/dffffdg37/7g11/3g47/7g11/7g17/eg3",
  "5/eg34/7ffffeg48/9fffffcffffefffffffefffeg33/dfdfff7g17/cfdf7feg77/efffffffffefffdg54/",
  "bg41/eg11/dfffff8bg51/cdffdg41/bg38/5ff7fffffffeg12/7g48/7g11/7fffffff7g14/7g23/d7f7g6",
  "7/eg47/efffffeg23/cg17/eg23/dg43/bfffdfbfafffffeg11/bfffffbg20/cffcfdg12/dg14/cfdfffag",
  "59/ag20/eg23/eg18/bg11/7feg32/eg80/eg35/2g31/dfff5ffffffff7g14/bg49/dg27/5fdg57/9fdg19",
  "/7fffffffbg23/dfdfffffff3g61/5g29/7g39/7f6g27/7f5g182/dg44/bg26/dffffdg12/dg28/dg162/d",
  "ffdfddffdffffffffdg59/dffdg29/dg13/dg18/eg35/ag11/ag41/bbg52/dffffdg25/bg16/bg29/dffff",
  "dfffffffbg28/dffffdg24/7g11/dg12/ag27/eg19/efffeffffff7fffffdbfffeg12/7g29/dffffdg25/7",
  "g17/7g41/7g28/d7g175/7fffffffff7g11/3g16/2ffbfebffffeg18/e7f7fefffffff7g17/7f7feg177/d",
  "fcg21/9fdg21/efefffffeg21/cfffffffffbf7g23/6g55/dffffff3g17/eg28/dffffff3bg17/eg10/7eg",
  "28/dg74/dg14/dg23/dfffff"]

/-- Packed bitset 40 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask40 : Nat := sunMask% [
  "g305/dg36/effffeffffffeffefef7g23/7g16/cffffeg18/dffffdg37/7g35/3fffeg19/7g11/7g17/7g2",
  "9/2fffefefffeg30/effffeg48/bfffffeg12/efffeg29/dfffdfdfff7g17/cfdg81/eg27/bg40/bg18/bg",
  "40/8bg51/edg46/eg36/7ff7fffffffefffffffffdff7ff3g21/3fffdg19/7g34/73g83/bfffcfffffeg47",
  "/efffffeg37/bg27/dg157/7g10/7g11/7g35/77g22/effeg14/7g12/7feg32/cg80/eg35/2g26/effffed",
  "ff5g68/eg32/4g13/eg13/bg31/9fdg61/3g47/bfffffffffefff5g43/eg25/7g29/7f5fdg11/cg161/dff",
  "ffffdg89/dg28/dg162/dffdfddffdg101/dg13/dg54/ag11/effffff7g34/b7ffffbg46/ddffffdg114/d",
  "ffffdg13/efffefefffe7g48/bfffeg19/eg10/7fffff7bfffeg12/7g29/dffffdg49/7g35/7g28/d7g175",
  "/7g38/effffebffffeg18/e7g11/7f7g15/7f7feg177/dfcfffdg17/9fdg11/efffffffffefefffffeg19/",
  "7fefffffffff3f7g17/6fffff6g55/dffffffbg18/eg53/eg160/"]

/-- Packed bitset 41 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask41 : Nat := sunMask% [
  "g318/effffeg16/7feg11/effe7eeg26/d5fffffffdffd7fcfffffffffdg13/dffffdg28/7g23/9fffffbg",
  "41/7g35/bg59/7g55/bfffffcg15/7g40/77g16/cfdfff4g60/7g16/c7g12/dg22/dfffffffbg15/dfffff",
  "ffbfffbg23/dg13/eg11/dfffbf8fffffffffdfdfffffffffbg31/dffdfffffbg38/7ff3fb5ff5g26/5ff5",
  "7g19/7ffbg30/dg18/bg10/dfffffbfffffff7fffff7g23/dff7ddg17/bffffdg46/dfffffeg11/efbg11/",
  "bfffffffffefefff7fefffdg17/4fcg41/dg30/effeg12/9dfffafffffebfffffffeffffffffbffdff9g14",
  "/cffcfdg12/dffffffffedfdfffdffffabg31/7fffffeffeff7g14/eg20/6g23/eg17/7g14/effffffff7g",
  "29/7ff77ffffeg48/bg16/eg29/7fffff2g29/dfd7ff5fffffffb7fff3g10/33fffffbbffffff7fff7g30/",
  "dg11/bg15/57fffffff7g50/9b9fffbbg22/bfbg21/dddg22/dg46/5g41/eg12/9g16/6g23/efffff5dg19",
  "3/5g22/bffffff7g11/7ffbg14/dg17/dffffbffffffdg16/dg162/dfffffdffdffffffffdg41/dg17/dff",
  "dg26/dffdg13/dg18/eg11/eg15/bfffffffeg11/eg11/bfffbg31/bg64/bg16/bg25/9fffbbg12/dg16/b",
  "g12/dg11/dffffdg24/7g11/dfffbg11/9fffffbfffffff7g10/eg22/deffffff5ffffbg18/7g63/dg71/d",
  "g13/dg176/7ffaffffag10/bfffffbg13/6fffffbffffebffbbbg12/eff7feg10/bbg15/7g179/dfcg45/e",
  "fefffffeg21/45g10/5g18/7g41/7g17/d9ffffffeffffbg12/efffff7g29/7fff7g25/7g27/dddfffffef",
  "feg17/cg25/edg20/eg14/dg23/dffffd"]

/-- Packed bitset 42 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask42 : Nat := sunMask% [
  "g22/dffff33ffffeg11/affffff7ffff6fffffbbg16/7g18/1g11/9g10/edg10/7bffffeg173/bbfaffffe",
  "9fffffbfff9dffffffdffffdfffebfdfffffbffbffdffdg18/9g10/dfdefffdfcfffdcdg14/cg29/3fffff",
  "ag17/a9ffff3fffffag36/bffffefffff7bg10/6dffffeg36/dfffffffbg11/9fffdfffffdf5fff5g13/6g",
  "29/0fffffbfffffefff5g11/7g40/57g16/efffff4fffffc5g46/efffff75g10/67ffffc7ffff6fffffcg2",
  "0/cffbdcbff9ffbffafeffffffdffdddfff4de9ff1ddfffabffffffefffbffdffdfeg16/7f1ff7fd5fff1f",
  "6fffffffffddcff6fffffebg25/effffedff9bfeffbffffff3fcffbg26/7ffbff5ffdg18/3f6ffffcdffd5",
  "defffdfffff7fffffdf7ffbg29/9df7ff7ffffffff3fff9fdffddfffff9f9ff9dfffffff5fffffbff3g20/",
  "9fff9fbfffffdffddf3fffdffff7ffffffff7g35/9ffdffffffff1ffffffffefefff4ff1ff7fdffffff5ff",
  "ffe7ff6fe5ff5feg12/dffffd1ff7ffbg20/eg11/cfdg18/effffdfffbbfeffeffffffffefff9dfffaffff",
  "f8dffffefffffffdfffag26/cffffdg10/dfcffeddcfffdffffbbg34/77ffffeffffff7ffffefcfff6ffff",
  "ff7ffffefffffffcfff6fefff7feg17/dfff7fcfff77fffff7g10/e7ffff6fffffefcg18/cff9fffffb7fa",
  "ffeffffffffdff9ffffff7g10/eff4fffff3g29/1ffeg20/cffc7f7ffag29/9fd7ff5ffffffff3fff3g10/",
  "37ffff17fffffff7ffffdg28/3dbff7ff7g14/7fffff57g40/bg12/3ffffadffffb3g18/efffbfeg22/9dg",
  "22/7fffff5ffffag35/57g16/89g10/45ffffabg10/ag36/dg16/55g10/cg164/dff9fdfff9fffffbff5ff",
  "fffdffffffff7g14/7fffff7ff3ff7g17/dffffd5ffffd7ff5fd7g10/ddff5g37/efffdg17/9fdfff1ffff",
  "f97dfffefffffffdfffefefff5feg16/7dfff7g29/2fffffeg164/eg11/eg11/bfffbfffffff7fffffffff",
  "bf6g29/bfffbf3g11/bg17/7g179/1ff73fffffff9fff9ffffbfffff3g20/7ff7g24/5f1ff7ff1ffffffff",
  "fdg13/7g41/bffbff9fff9g10/5dffffbdffffbffffffff7ffffffff5g20/bffffffff5dg10/7dfdff5dff",
  "fffbg37/bfffffbfff9fdfff9dg23/dbff7g20/dfff9f1ff7fd9ffd9f3fffffffff5ddff5g37/efff77faf",
  "fbfeffffffeffbbffff33ffff3ffffffff6fffffaffffefffffeg21/7fe3fff3fffff7feff77ffff7g176/",
  "cff9fc9ff9ffeffffe9fff9g13/9ffffcfffeffcffffceffefeg22/9g10/d9dffffffdfffddeg45/3g11/7",
  "fffffddg10/7eg11/dg11/eg16/3ffffffeffff1dg10/5g18/eg18/efffdfdg15/df8ffd9ffffdff9fffff",
  "ffffbfdfffffafffffdg21/bfag11/bfffdg17/bfffffff"]

/-- Packed bitset 43 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask43 : Nat := sunMask% [
  "g27/73ffffeg18/7ffff7ffffffbg16/7g18/1g22/edg10/7fffffeg173/bbfaffffeffffffbfff9dfffff",
  "fdffffdfffebfffffffbffbffdffdg18/9g10/dfdffffffdfffdcdg14/cg29/3fffffag17/adg10/bg36/b",
  "ffffeg18/dffffeg44/bg11/bfffffffffdf5fff5g13/6g29/8g11/eg15/7g40/dg17/efffffdfffffcdg4",
  "6/effffffdg10/efffffcfffffefffffcg32/bg11/dffdfffffddf9ff9fffffabg10/bfffffdg20/bfffff",
  "dfff9fefffffffffdffffefffffebg34/bbffffbffffff7ffffbg26/7ffbg24/bf7g32/bg197/efefff5ff",
  "1ffffdg12/7fffff5ff5g14/dffffdfff7g37/dg27/bffeffeffffffffefffddfffafffff8fffffeg11/eg",
  "26/cffffdg12/cffeddcfffdffffbbg35/7g11/7ffffffcg10/7g16/7fffff7g19/dfff7fcfff7g18/7fff",
  "f7fffffffcg30/ag41/bg29/1g23/cfffff7g35/7ff5g23/bfffff1g42/bdbfffff7g14/7fffff5g41/bg1",
  "2/7ffffadffffbg23/bg24/9dg22/7fffff5ffffag35/5g17/99g10/67ffffabg10/eg36/dg16/55g10/cg",
  "317/dg19/dfff1fffffb7ffffeg11/eg25/dfff7g35/eg188/bfffbfffffff7g47/3g11/bg17/7g195/dg1",
  "0/bg20/7ff7g24/5f1ff7ff3g23/7g41/bffbffffffdg11/dg10/bffffffff7ffffffff5g20/bffffffff5",
  "dg10/7dg11/bg47/dfdfff9dg24/bff7g20/dfff9f1ff7fd9ffd9fbfffffffff5ddffdg44/bg15/bffff3f",
  "ffff3g14/bg32/7ff3fffbg199/9ff9ffefffffffffdg13/9ffffcfffeffffffffeg27/9g10/d9dffffffd",
  "fffddg46/3g11/7fffffddg10/7eg40/3g11/9dg10/5g18/eg24/dg15/df9fff9g17/bfffffffafffffdg2",
  "3/bg11/bg29/"]

/-- Packed bitset 44 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask44 : Nat := sunMask% [
  "g28/7ffffeg18/7ffff6g65/eg11/7g215/eg47/dfdg10/dg46/7fffffeg17/edg52/eg17/6dffffeg66/d",
  "f7fff7g43/6g11/efff5g11/7g40/5g23/5g53/efffff7g12/7ffffc7ffff6g30/dg29/dg55/dfffffefff",
  "ffffffdg37/effffeffffffefffffffff7g31/7g29/6ffffedffdfdffffdg11/df7g33/dg29/dg13/5ffff",
  "ffff7g32/dffdff7ffffffff7ffffffff7g62/7g19/eg33/7g23/eg44/effeg17/efffffefffffeg54/dff",
  "ffeddcfffdg41/7g89/7g11/7g31/eg47/cfffff7g29/7g62/dfd7ff5g23/7fffff7g47/7ff7g14/7fffff",
  "5g54/7g11/7g71/7g46/5g101/55g328/dg23/5g11/efffffffdfffffffff5g53/6g182/eg23/7g11/7g35",
  "/7g29/7g179/5ff77g43/7ff7g26/7fffff5fffffffffdg13/7g51/dg10/5dg19/7ffffffffdg29/dg12/d",
  "ffff5dg84/dg36/dg15/7ddg44/7g23/7fffff7ffffffff7g38/7g17/7fffff7g181/cg11/eg27/effffff",
  "feg39/dfdg10/dg90/dg41/dg52/dfdg15/dg10/dg14/dfffffefffffdg39/dg25/"]

/-- Packed bitset 45 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask45 : Nat := sunMask% [
  "g318/effffedfffffffffddg15/eg47/dfdg10/dfdg14/eg29/7fffffag17/a9ffff7fffffag41/eg17/6d",
  "ffffeg36/dg23/dfffffdf7fff7g43/2g11/eg15/7g40/57g16/efffff5fffffe7g46/eg18/7ffffc7ffff",
  "6g30/dfffffffbg15/dfffffdfbfffffffffbg43/dfffbfefffffffffdfcfffffffffbg31/dffdfffffbff",
  "ffff3g31/7ffbff5ffdg20/7fffffdffdfdg16/df7g33/dg29/9g13/7ffffffff7g38/7ffffffff7ffffff",
  "ff7g35/dffdffffffff1ffffffffefffff4ff3g11/7ffffe7ff7fe5ffdg20/3ff7g23/eg13/dg30/effeg1",
  "2/9dfffafffffefffffeg59/eddcfffdffffbbg40/eg11/efffffeg77/e7g10/eg20/cg11/eg41/3g29/3g",
  "29/7g35/7ff5ffffffff3fffbg10/bfffff7g44/bg26/5g59/adffffbbg22/bfeg93/5g17/ddg10/efffff",
  "bbg64/5dg10/eg596/eg11/eg15/bfffffff7fffffffffbfeg35/3g209/5ff77fffffffdfff9g10/3g23/7",
  "g26/7fffff5g23/7g41/bffbff9fff9g10/5dg10/bg17/dg20/bffffffffdg11/7dffff5dfffffbg37/bff",
  "fffffff9fffff9dg24/bg29/3fffffdfffff3fffffffff5ddg44/7ffbffbg12/bfffffbg13/6fffffbffff",
  "eg27/7ffffffbg10/7fffff7g179/dfcg11/effff9g22/efffffffefffffeg33/dbdg10/dg47/7g17/ddg1",
  "0/7eg47/efffffdg29/eg22/dfdg15/dffffddffffdg20/efffffdg23/eg41/"]

/-- Packed bitset 46 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask46 : Nat := sunMask% [
  "g22/dffff77ffffeg11/effffff7ffff7g42/5g22/edg210/dffffffdffffdfffeg36/dg10/dfdffffdfdf",
  "ffdcg51/eg17/edg52/eg18/dffffeg36/dg29/dfffff5g13/eg29/cg27/7g40/dg17/efffffdfffffedg4",
  "6/eg17/efffffefffffeg26/cfffdcg21/dfdfffcdfdffffdfffeg14/dffdg26/dfffffefffffffffddfff",
  "efffffeg26/effffeffffffefffffffff7g31/7g29/6ffffddffdfdefffdfffff7fffffdg208/7ff7g17/7",
  "fffff7ff7g23/7g23/eg32/effffdffffffeffeg12/ddfffefffffedffffeg11/eg26/dffffdg10/dfcffe",
  "ddcfffdg41/7g22/7ffffff7g22/7g23/7g24/7g31/cg11/eg41/7g53/cg41/7ff5g29/7g47/7ff7g14/7f",
  "ffff5g54/7ffffedfffff7g47/ddg22/7fffff5ffffeg35/5g17/ddg11/dffffeg11/eg53/55g328/dg19/",
  "dfff5ffffff7dfffeg11/eg25/dfff7g494/5ff77g22/7g20/7g27/5f5ff7ff7fffffffffdg65/dg11/dg1",
  "9/7ffffffff5g29/5g11/7dg65/ddg48/dfffffdffffddg15/5ddg45/7g22/77g52/7g200/cffffcffffff",
  "efffffffffdg13/dffffdg40/dg10/dfdg10/ddg58/7fffffddg52/7g12/dg10/5g37/efffdfdg15/dffff",
  "fdg31/dg39/dg25/"]

/-- Packed bitset 47 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask47 : Nat := sunMask% [
  "g144/616f4811684aa1ef58676f6e9f795b117b59377bff9df9c805fc48g12/656cfc1f6948117f5951795",
  "9cffeecffffff337bfb0f6c580168ca11f95b05f8c8636afa55effe6666fe54644cfcef7d44655cffffff4",
  "f6c4c5575fdddfddd44e54cccecdcffffff44644e74644f447f4c546f5ddeffccffffff55fffd47645f446",
  "44ed575df55f55d66f66ed4ef4c44f94810214b20af58cefdccf3315baabbea1531f9ffffff00a54899b9d",
  "ffffffff47f4c106d4800216850b149ceffccg12/05a558232b6af0215af6f168aaabee54ef4c402048d9a",
  "8c860aff8f4f54c5379fb4f6d48ffffffcff8cc42a44ac8a8fcfffffff664cd54644c402048542049cafac",
  "8ffffff5131f9c1345840204a44205a66f04ae2226affffff51355d982e4820af5855755d57775f402c48f",
  "fffff8cfcc804a448dcecfcffffff5665ccffffff0024485fa4498afec8ffffff1535f909265800244b22f",
  "67a04f468222efa54ef4c402f4f102f5971bf59546f4d333f5b113f59fdfff98effc9ffffff89afdffffff",
  "fdcefcd102f49f02f49f13f79aaffebffffff193ff90f2f5d082f6f506f5bffffff66ff6fffffffff337b3",
  "f337b3fbf5b5f755f1f735b9fb95f3f33fb9ff9dbffffff9fffdfffffffdff55f1f335b1f31fbdf315f9ff",
  "bdfffffff1f31fb5f755fff35db1f31fb1ff15bff33fbg12/1bf24873bf59f6675f13375b022e481733f9f",
  "fffff22a6488aaadcffffff47674c132f48ceeecc53a249cafac8ffffff1f3ff9ffffff02224a12225a8ff",
  "ac8666f6e56ff4c63226a91704c21af5845654c1f31db012848ffffff8df8c941a44889a9dcffffffc5644",
  "cf5644c012048ffffff8bfafaffffff1131fff12f7801644a21a05a0ff048ffffff55effcg144/55665c55",
  "644c65ef5c45654e57755f676efe5575fdffffffcdeecfcdecdcg12/55645cddfdfdfdeccdcffeecffffff",
  "5f75fdc5645c45654f65645e47f44c77ef6e55ef4c4f22685f2248ffef58cf674e7f775f4f6e4c7f77ffef",
  "faea4fafe8cfaadcg18/5ffecc5fb359cfffc8ffffff5f33f9ffffff4ff24affffff4ff25f6f226b5fef4c",
  "ff224cdfa8d8ffffff6f6f6e5f315b4f28485f31fdcffff85fa64affa8dcffffff4f644f5f2148ffffff7f",
  "226fcffac8ffffff5ffdfddfbdd96f226affffff4ff0496f226a5fef6c44f0c934f0c92fffdffffffff3f1",
  "db44fffdffffff8cf8f940f5c98cffddffffff44f4cd5cf4cd00f0d950ffcdfbfbd9fffffff1f1f901f4d9",
  "08f0cb80f1db8cf8c9f3f2fbffffff4020ca702fc860afd84565ccd371db40f8f8fdbbf9g12/c8b8fcffff",
  "ff4464cc5fe4ccd8acc8f065c9eefafaffffffd9bff94124d84420ca6226fa75f1f9fffffffcefcc63627f",
  "3373fb37ff7bffffff33737b236a7affffffeffaee23e6efabeafeffffff67667e3ff26e2362fe7b666bab",
  "fafbffffff337ffb2366ffabeaea2bf27aaffaea23736afffffff03cc8f038c860bfd94f7dcc537bdbffff",
  "ff5539ffcff8d844bcccd8b8dcffffff447cfc5238c84138f85f38cfcafac8ffffff513fffc9bcd84038ca",
  "4038fa64f8c8623aea54ffccc464fff6f66ee4ff5cc4676cd7755fc46f4cd575ffeefeefcce54cccecdcg1",
  "2/d4644cffffffde644dg13/575ffcdefdfc4664ec4645fcfff4ef6666efeef6ec8acc9d8ace8efbfd8cce",
  "dccdbbddbc8fcc8dffffdffffffc8aecacaaddcffffffcffccddfacc8c9fcc8f8acf9caffe8fffffffdfdf",
  "dcfacf8fafeead8acdadffdd9ebfeefdeefcd44284c1f284c24af5c446ffcffbfff446cfc153dfd8cffdc0",
  "4ec4fccacddffffffd57d5d14fc4c04686c546d4fcfffccffffff373fff8daddc04294efffffff4f94faff",
  "aee56ff4c482f69f2f6fba0affd44f56d13357bf82c6915f5f98cfce900a479c9bffdffffff44f46d102c6",
  "900a469502fe98afee9ffffff1f35f90124f9002d6b002c7f04f46922266f54ef6d4cff4c38ff482cff584",
  "cff4e7fff5f0cffca1dfff98cffc86aff6b88ffdcffffff4cff4c18fff8ffffff58ff49caffe8ffffff5df",
  "ffd09ff582aff4a19ff5fffffff2effeaffffff4c7f4c556f4f64ef5c456f4c57ff5f446f4f577ffdccffc",
  "f54ef4g13/446fcd546f5c446f4cf46f4dceffccffffff777fff456f5c446ffe446f5e66ff6effffff54ff",
  "4c4f64cc1f60c82fafda4ff5ccg12/9f31f98ff8c80fa5cf8fa9dfffffff4f64cc1f22c86f64ccff64fdff",
  "fac8g12/0f24d80f30ce9ff8db0ff0cfaf22ee5fefccf2227b32226a2faf7e7f77ff33337b262f6a3733fb",
  "eefaea22af7bg12/6f666e32226e22226aff666feaffeaffffff3333fb37267aaaaafa22227a26f26af2a2",
  "fa76ff6ef220c8ffa068f6af58feedccg13/775fdfef8cff2a6eafaa8dcfffffff6644ef22848f220faf66",
  "45dfafac9fffffff33ff9f32458f3604af2f05af6f248f2226af6ef4e42b04a103048ffffff4f754c9bf9d",
  "b007c48ffffffddf9d944ff4cc8b9dcffffff44744cf03f48203f48d333598afac8ffffff9135f90134588",
  "8b8ca1135db04f26a66766e76ff6ef02f49102148a0afdfc4654c13355b44fd4d1d31f98ffdc800a548aaa",
  "bfeffffff44654c18a148202148542149cfffccffffff1131fdfffffff2f14a44655f0ff14862636a54ff4",
  "cg144/"]

/-- Packed bitset 48 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask48 : Nat := sunMask% [
  "g144/416f4811684821ef58676f6e13795b117959377bfb8df8c801ec48g12/456cfc1f6848117f5951795",
  "9cffeccffffff337bfb0f6c5801684a11795b05f848236afa55effc6666fe54644c64ef5c44654cffffff4",
  "f6c4c5575fdddfddd44e44cccecdcffffff44644c54644f446f4c546f4dcefeccffffff557ffd45645f446",
  "44e55755f55f55d66f66e54ef4c40f14810214820af58ccedccf3315baaabea1531f9ffffff00a54899b9d",
  "dfffffff46f4c102148002148502149ceffccg12/01255822236af0215af4f148aaabea54ef4c402048d8a",
  "8c860af58f4654c5331fb4f2848ffffffccf8c840a448c8a8dcfffffff4644c54644c402048502049cafac",
  "8ffffff5131f941245840204a40205a44f04862226affffff51355910244820af5855755d57755f002c48f",
  "fffff8cfcc800a448ccecdcffffff44644cffffff0024485f24498afec8ffffff1135f901245800244a22f",
  "67a04f4482226fa54ef4c402f4f102f4931bf59446f4d133f5b113f59f53ff98cffc9ffffff88afddfffff",
  "fccefcd102f49f02f49513f59aaffebffffff113ff90f2f59002f4b002f5bffffff66ff6fffffff7f337b3",
  "f337b3fbf5b5f755f1f315b1f395b1f31fb9ff9dbffffff9fbfdfffffff5f755f1f315b1f31fb5f315b9ff",
  "bdbffffff1f31fb5f755fff315b1f31fb1ff15b3f337bg12/12f24833bf59f6674f13335b022a481733f9f",
  "fffff02a6488aaadcffffff46664c122f48ceeecc5222498afac8ffffff133ff9ffffff02224a02225a8ef",
  "ac8666f6e56ef4c63226a11204821af5845654c13315b012848ffffff8df8c801a44889a8dcffffff45644",
  "c55644c012048ffffff8bfaf8ffffff1131fff12f5801204a01205a05f048ffffff55effcg144/45644c55",
  "644c65ef5c45654c57755f676efe5575fdffffffcdeccfcdecdcg12/55644cddfdddddeccdcffeccffffff",
  "5575fd45645c45644e45645e45f44c676f6e55ef4c4f22485f22486faf584f674c5f775f4f6e4c5f77fdef",
  "faea4faf48cfaadcg18/4ff64c5f3359cfffc8ffffff5f33f9ffffff4ff24affffff4ff24f6f226a5fef4c",
  "ff2048dfa8c8ffffff6f676e5f315b4f28485f31f9cffff84fa448cfa8dcffffff4f644f5f2048ffffff7f",
  "226bcffac8ffffff5f75fddfbdd96f226affffff4ff0486f226a5fef4c40f0c910f0c92fffdffffffff3f1",
  "db44fffdffffff8cf8f900f4c988ffddffffff44f4cd54f4cd00f0c950ffc99bfbd9fffffff1f1f901f4d9",
  "00f0cb00f0db8cf8c9f2f2ebffffff4020c8502fc860afd84465cc5331db40f8f8ddb9f9g12/c8a8dcffff",
  "ff4464cc5f64ccc8a8c85020c9eafaeaffffffd9bff94124d84020ca6222fa55f1d9ffffffdcefcc63626f",
  "33737b33ff7bffffff33737b236a6affffffaffaea23e66fabeafeffffff67666e33f26a2362fa73626bab",
  "faeaffffff337ffb23667fabeaea23f27aaffaea23626afffffff038c85038c860bfd84f7dcc5339dbffff",
  "ff5539ffccf8c840bcc8c8b8dcffffff447cfc5038c84038f85f38cfcafac8ffffff513fffc9bcd84038ca",
  "4038da44f8c8623aea54ffccc464fff6666ee4ef5cc4654cd7755fc46f4cd575fdeefeeec4e44cccecdcg1",
  "2/d4644cffffffd4644dg12/d575fdcdefdfc4644ec4645ecfff4ce6666ef6ef6ec8acc8d8acc8efafd8cc",
  "edccdbbddbc8acc8ddfdfdffffffc8acc8c8acdcffffffccecccdfacc8c8fcc8d8acf9cafec8ffffffddfd",
  "fdc9acd8eafeeac8acdaddfdd9eafeefdcefcc44284c1f284c24af5c446dfc9fbfdf446cfc1539fd8cffcc",
  "04ac4f8ca8dcffffff557d5d14f84c04284c546c4dcefeccffffff373bff8dacdc04284efffffff4f84fae",
  "faee54ef4c402f6932f6fb20af7944656d13357bf02c691535f98cfce900a46988affdffffff44646d1024",
  "69002469502f698afee9ffffff1f35f901247900246b00247b04f46922266b54ef6d4cff4c18ff4828ff58",
  "4cff4c5fff5f08ff481dfff98cffc82aff6a88ffdcffffff4cff4c18fff8ffffff58ff498affc8ffffff5d",
  "fffd09ff5808ff4a19ff5bffffff2aff6affffff446f4c546f4f64ef5c446f4c577f5f446f4f557ffdccff",
  "cf44ef4g13/446f4c546f4c446f4c546f4dceffccffffff777fff456f5c446ffe446f5e66ff6effffff54e",
  "f4c4f64cc1f20c82fafd84f65ccg12/1f31f98ff8c80fa4cf8fa8dfffffff4f64cc1f20c84f64cc5f64fdf",
  "ffac8g12/0f24d80f20ca8ff8da0ff0cf2f22ea5fefcc62226a32226a2faf7a77777f33337b222f6a3733f",
  "baefaea22af6ag12/66666e32226a22226a76666faaffeaffffff3333fb23267aaaaaea22227a26f26af22",
  "2fa76ef6ef22048ff2048f2af58feedccg13/775fdfef8cff2a66afaa8dcfffffff6644cf22048f220f8f6",
  "644dfafac8fffffff33ff9f32458f2204af2f05af6f048f2226af6ef4c403048103048ffffff4f754c9bb9",
  "db003848ffffff9df9d944ff4c88b8dcffffff44744cf03f48003f485131598afac8ffffff1131f9013458",
  "88b8ca11315b04f04866766e76ff6ef02f4810214820af5f44654c13315b446d4c1531f98cf9c800a548aa",
  "abfeffffff44654c102148002148502149ceffccffffff1131f9fffffff0f14a44655e0ff14822236a54ef",
  "4cg144/"]

/-- Packed bitset 49 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask49 : Nat := sunMask% [
  "g144/616f4811684a21ef58676f6e1f795b117b59377bff9df9c805fc48g12/656cfc1f6948117f5951795",
  "9cffeecffffff337bfb0f6c580168ca11f95b05f8c8636afa55effe6666fe54644cf4ef7d44655cffffff4",
  "f6c4c5575fdddfddd44e54cccecdcffffff44644e74644f447f4c546f5ddeffccffffff55fffd47645f446",
  "44e5575df55f55d66f66e54ef4c44f94810214b20af58cefdccf3315baabbea1531f9ffffff00a54899b9d",
  "ffffffff47f4c106d48002168503149ceffccg12/05a558232b6af0215af6f168aaabee54ef4c402048d9a",
  "8c860aff8f4f54c5379fb4f6d48ffffffcff8cc42a44ac8a8fcfffffff664cd54644c402048542049cafac",
  "8ffffff5131f941345840204a44205a66f04a62226affffff51355d102e4820af5855755d57775f402c48f",
  "fffff8cfcc804a448dcecfcffffff5665ccffffff0024485f24498afec8ffffff1535f901265800244b22f",
  "67a04f468222efa54ef4c402f4f102f5971bf59546f4d333f5b113f59f5fff98effc9ffffff89afdffffff",
  "fdcefcd102f49f02f49f13f79aaffebffffff113ff90f2f5d002f6f506f5bffffff66ff6fffffffff337b3",
  "f337b3fbf5b5f755f1f735b1f395f3f33fb9ff9dbffffff9fffdfffffff5f755f1f335b1f31fb5f315f9ff",
  "bdfffffff1f31fb5f755fff35db1f31fb1ff15bff33fbg12/13f24873bf59f6675f13375b022e481733f9f",
  "fffff22a6488aaadcffffff47674c132f48ceeecc532249cafac8ffffff1f3ff9ffffff02224a12225a8ff",
  "ac8666f6e56ff4c63226a11704c21af5845654c1f31db012848ffffff8df8c941a44889a9dcffffff45644",
  "cf5644c012048ffffff8bfafaffffff1131fff12f7801644a21a05a0ff048ffffff55effcg144/55665c55",
  "644c65ef5c45654e57755f676efe5575fdffffffcdeecfcdecdcg12/55645cddfdfdfdeccdcffeecffffff",
  "5f75fd45645c45654f65645e47f44c77ef6e55ef4c4f22685f2248ffef584f674e7f775f4f6e4c7f77ffef",
  "faea4fafe8cfaadcg18/5ffecc5fb359cfffc8ffffff5f33f9ffffff4ff24affffff4ff25f6f226b5fef4c",
  "ff224cdfa8d8ffffff6f6f6e5f315b4f28485f31fdcffff85fa64affa8dcffffff4f644f5f2148ffffff7f",
  "226fcffac8ffffff5ffdfddfbdd96f226affffff4ff0496f226a5fef6c44f0c934f0c92fffdffffffff3f1",
  "db44fffdffffff8cf8f940f5c98cffddffffff44f4cd54f4cd00f0d950ffcdfbfbd9fffffff1f1f901f4d9",
  "00f0cb00f1db8cf8c9f3f2fbffffff4020ca702fc860afd84565cc5371db40f8f8fdbbf9g12/c8b8fcffff",
  "ff4464cc5f64ccd8acc8f065c9eefafaffffffd9bff94124d84420ca6226fa75f1f9fffffffcefcc63627f",
  "3373fb37ff7bffffff33737b236a7affffffeffaee23e6efabeafeffffff67667e3ff26e2362fe73666bab",
  "fafbffffff337ffb2366ffabeaea23f27aaffaea23736afffffff03cc8f038c860bfd94f7dcc537bdbffff",
  "ff5539ffcff8d844bcccd8b8dcffffff447cfc5238c84138f85f38cfcafac8ffffff513fffc9bcd84038ca",
  "4038fa64f8c8623aea54ffccc464fff6f66ee4ff5cc4676cd7755fc46f4cd575ffeefeefc4e54cccecdcg1",
  "2/d4644cffffffd6644dg13/575ffcdefdfc4664ec4645fcfff4ef6666ef6ef6ec8acc9d8ace8efbfd8cce",
  "dccdbbddbc8fcc8dffffdffffffc8aecacaaddcffffffcffccddfacc8c9fcc8f8acf9caffe8fffffffdfdf",
  "dcfacf8fafeead8acdadffdd9ebfeefdeefcd44284c1f284c24af5c446ffcffbfff446cfc153dfd8cffdc0",
  "4ec4fccacddffffff557d5d14fc4c04686c546d4fcfffccffffff373fff8daddc04294efffffff4f94faff",
  "aee56ff4c402f69f2f6fb20affd44f56d13357bf02c6915f5f98cfce900a479c9bffdffffff44f46d102c6",
  "9002469502fe98afee9ffffff1f35f90124f9002d6b002c7f04f46922266f54ef6d4cff4c38ff482cff584",
  "cff4e7fff5f0cffca1dfff98cffc86aff6b88ffdcffffff4cff4c18fff8ffffff58ff49caffe8ffffff5df",
  "ffd09ff582aff4a19ff5fffffff2effeaffffff447f4c556f4f64ef5c456f4c577f5f446f4f577ffdccffc",
  "f54ef4g13/446fcd546f5c446f4cf46f4dceffccffffff777fff456f5c446ffe446f5e66ff6effffff54ff",
  "4c4f64cc1f60c82fafda4ff5ccg12/1f31f98ff8c80fa5cf8fa9dfffffff4f64cc1f22c86f64ccff64fdff",
  "fac8g12/0f24d80f30ce9ff8db0ff0cf2f22ee5fefccf2227b32226a2faf7e7f77ff33337b262f6a3733fb",
  "eefaea22af7bg12/6f666e32226e22226aff666feaffeaffffff3333fb37267aaaaafa22227a26f26af2a2",
  "fa76ff6ef220c8ff2068f6af58feedccg13/775fdfef8cff2a6eafaa8dcfffffff6644ef22848f220faf66",
  "45dfafac9fffffff33ff9f32458f3604af2f05af6f248f2226af6ef4e42304a103048ffffff4f754c9bf9d",
  "b007c48ffffffddf9d944ff4cc8b9dcffffff44744cf03f48203f485333598afac8ffffff1135f90134588",
  "8b8ca1135db04f26a66766e76ff6ef02f4910214820afdf44654c13355b44fd4d1531f98ffdc800a548aaa",
  "bfeffffff44654c102148202148542149cfffccffffff1131fdfffffff2f14a44655f0ff14862636a54ff4",
  "cg144/"]

/-- Packed bitset 50 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask50 : Nat := sunMask% [
  "g154/4g11/6g10/b7ffffbfffffdeffffdg23/9ffffffdg10/eeg17/7g10/bfffffccffffafffffffffeff",
  "fff6ff6ffcff7ff7f77g10/dfffffffffdg11/efcg15/6f67fffff6ff5g25/67g14/dfdfff7f77ffcff6ff",
  "4fdfff77g10/efffffffbg10/73fffffffff5b5fffdb9g15/47dfffff1fff5bg40/6f7ffffbbfff4fffff4",
  "7dffffffdff9fffff5ff4ff3f9ffff7f7g10/beff7b7fffffeg15/6747fffb17fffbffffffaeg14/33e7ff",
  "ffffffebafffef6fff7777ffffffff93fffffffcffbff7ff7775fffff7fffffdffffffffdfefff5f7fffdf",
  "eg51/bbg10/bfefff7f6eff3feffffffcff0g11/bff5ffeffffffffdg26/9g17/5ff5fffff7g29/7ffffff",
  "ffeg11/6ff7g10/bg17/d5ffff3dffff9dffff3fffff9g29/35ffff1g47/5dffffbg18/6ffbff7fff77fff",
  "7fffff33f7ffff3fffffffff7f7fffefeg15/77g10/7fffffffbeg26/abffffffeeffe7f6ff6fffffffbff",
  "ffffeg10/deffffbfffff97g40/cfffffa6g10/ag29/afffffcg159/57ffff77ffffdfffffd75fff7f5fff",
  "f7g16/dfffffdfcg23/dfffdg23/776g11/efffff6fff7fffff5g12/7f6g17/5fffffdg10/ag10/beg23/e",
  "cfffbg42/efffffa7fffffcg23/7ffff55g10/3g17/ag17/15g16/aeg34/5dffff26ffffffff4fbg21/3f3",
  "dg14/dfafffffffffcg26/dff1fffffffbg15/3f6fffffffffafbfffffedff7f6fffffffffefdffff7fcff",
  "ffffffdfffffff5dffffdg41/4dffffcdffd7g23/76g15/df5fffffffffcffcff37g13/7ffffffff3ff7ff",
  "37b7g10/eeg10/ag17/27ffffaffff7ffffffbg15/b7g10/bfbfffffeeffb7f6fffffffff3dffff7ffffff",
  "fdffffddffffbdfffffffff3bfffff9ffffbdffffb9g18/dffff9ffff3ffffffbg29/bfffffddfff3bffff",
  "ffdff47dfff7ff6ffcfffff6f76ff7f5ffff7f5g20/efdg28/7g34/eg11/77f6ffeff6fffbdg12/dffcffc",
  "ffffdfffbfddg15/bffffabg18/cfffffccff9g24/bg10/abefffffddffbfeeffffffff4fdffffff5fffff",
  "7ff4g23/dg11/dfdg23/cg45/4fdcffffefff6ff6ffeg19/57ff7f57ffffd7g11/effff5fffdg19/e7ffff",
  "57g10/eg27/efeg15/6ff6ffcfffffeffeffeg29/dg29/dg11/9ffffffffeg14/bg11/bg11/effeg154/df",
  "fff7fdg28/bfffff8ffffb5ffffbbg16/76dffff4ffff7ffffffbg16/bg18/7ffff76g153/affffffffeff",
  "eff7g29/eff7fffffag17/6fffffff7fff7ffffffffeg14/bff7g14/7fffff2f76fffff7g11/6fffffffff",
  "776ffbfffff77f7g20/bbbg15/63g10/33ffffffbg15/336fffffffffbbffff6f6fffffffff6ff6fffbfff",
  "ffffcfffffffff7f4g11/5fffbg11/bg23/bfdfffffffff7g43/cfff7f7fffffdg145/"]

/-- Packed bitset 51 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask51 : Nat := sunMask% [
  "g154/5g22/b7g40/dffffffdg29/7g10/bfffffddffffbg155/dg23/bg21/dfdfffdg17/dfffffffdg75/b",
  "fffff7fffffffbffff7f7g10/bfff7f7g21/77ffffff37g10/bg15/33f7g21/77fffffffff97g10/bff7ff",
  "777ffffff7fffffdg20/dg53/bbg10/bg20/dff3g26/dg26/bg20/5fffff7g29/7g34/bg23/bfffffbg11/",
  "bg29/b7ffff7g47/7fffffbg18/7fffff7fff77fffffffff73f7g38/77g18/bg40/7g12/bg23/bffffff7g",
  "46/b7g40/bg316/7f7g17/5fffffdg10/bg36/dg52/b7fffffdg28/55g28/bg18/7g16/bg35/5fffff77g3",
  "2/3g29/dg53/3g11/bg25/dg15/dfffffff5fffffdg41/dg51/df5g15/77g13/7ffffffff3ff7ff37b7g22",
  "/bg17/b7ffffbg11/bg15/b7g10/bfbg10/7f7g10/dg24/dg22/dg24/dffffdg48/dg14/77ffff7g11/7ff",
  "fff7ffffff7f5g99/7f7g10/dg77/ddg47/dg14/5fdffffff5fffff7ffdg35/dg25/dg45/5fddg34/5g11/",
  "d7g16/5fffdg26/7g59/7g292/dffff7g48/bg16/7fdffff5g11/bg35/7ffff7g169/7g32/7g59/bff7g14",
  "/7ffffffff7fffff7g11/7fffffffff77g10/7f7g38/77g34/33g10/bg20/7g11/dfffffffff7g13/5g99/",
  "7f7fffffdg145/"]

/-- Packed bitset 52 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask52 : Nat := sunMask% [
  "g301/dg19/dfffffffffdg13/dg24/6ffdg26/7g32/cfdg23/bg10/7g10/5f7fffdbdg15/cfffffff1fffd",
  "bg40/7f7fffffbfff4g17/bfffff7ffeff3ffffffff7g11/eg26/effffffff7g11/eg17/7ffffffffeg14/",
  "7ffffffffdg17/777ffffff7g14/dfffff5f7fffdfeg65/efff7f7g12/cff8g11/bg14/dg44/dffdfffff7",
  "g29/7g23/7g10/bg23/3dfffffdg10/9g29/bdffff5g47/5dffffbg28/77fff7ffffffff7ffffbg53/bg27",
  "/bbg11/7f7ff7fffffffbg23/bfffff97g40/dfffffa6g10/ag29/afffffdg358/beg23/eeg52/a7g34/57",
  "g10/bg35/bg17/eeg34/5fffff77ffffffffcg41/dg11/cg53/3g11/bg23/eg25/5g47/dfffffeg45/df5f",
  "ffffffffcffeg26/3ff7fff7b7g10/eeg28/bfffffag11/bg27/bfbg10/7f6g34/bdg10/bg41/bg41/bg11",
  "/bfffffffffcg11/cfffff7fffff7ffffff7f5g20/eg65/eg12/7f6fffff6ffffdg18/effffdfffffdg21/",
  "ebg25/eff9g35/efefffffdffffffeffffffffdg17/5g23/dg13/dg23/cg45/5fddffffffff7ff6ffeg19/",
  "7fffff57ffffd7g11/effff7g29/57g10/eg27/efeg15/6ff6ffcg71/dg11/bffffffffeg14/bg11/bg14/",
  "eg440/bg47/7fffffbg25/7g30/7g14/7fffffff77fffff7g21/77eg11/7g21/bg29/bffffffbg16/37g10",
  "/bg19/6fffbg17/7g17/bg35/bfdg53/dfff7f7g151/"]

/-- Packed bitset 53 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask53 : Nat := sunMask% [
  "g177/bg11/dg29/9ffffffdg40/bffffffdg26/dfffff7f7g11/dfffffffffdg13/dg24/7ff5g26/7g34/d",
  "g23/bg53/dffffbg70/bfffff7g14/7g47/7g29/7g32/9bg13/7ff777ffffff7g14/dg11/dg53/bbg10/bg",
  "20/dff9g11/bff5g11/dg44/dffdfffff7g64/bg17/dfffff3dfffffdg10/9g35/5g47/5g34/77g12/7g58",
  "/bg53/bg23/bfffff97g46/b7g40/bfffffdg336/dg47/dg59/dg28/55g100/5g15/dg53/dg29/3g23/bg3",
  "7/dg15/dfffffff5fffffdg41/dfffffdg28/77g15/df5g30/7ffffffff3ff7fff7b7g40/bfffffbg11/bg",
  "27/bfbg36/dg11/dg101/dg32/7fffff7ffffff7fdg51/7g60/dg23/dfffffdg41/dfffffdfffdg43/dg15",
  "/dg14/7ff5g23/dg11/dfdg69/5fddg34/7fffff57fffff7g16/7fffdg25/57g59/7ffdg41/dg29/dg11/d",
  "g35/bg211/9fffff5g29/5ffff7ffffffbg35/7g174/7g32/7fffffbg25/7fff7g26/7g14/7g14/7g21/77",
  "g12/7g51/bffffffbg16/3g11/bg41/7g65/7g201/"]

/-- Packed bitset 54 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask54 : Nat := sunMask% [
  "g154/4g22/b7ffffbfffffdfffffdg23/dffffffdg11/eg28/bfffffdcg160/dfff77g29/7g10/5f5fffdg",
  "17/47ffffff5g52/bbfffffffffeg11/bfffff7ff6ffffbffffff7g10/beffff7fffffeg15/6f6fffff77g",
  "10/aeg26/eg11/7f7fffffffffdffffffffeg34/efffffffffdfeg65/efffffeeffffeffffffdff2g11/bg",
  "14/dg26/9g17/5ff5fffff7g38/eg11/eg13/bg18/7ffff3fffffbfffff3fffffbg29/37ffff7g47/7ffff",
  "fbg18/6fffffffff77fff7fffff73f7ffff3fffffffff7f7fffefeg15/77g18/beg26/abffffffeeffe7f6",
  "g10/bffffffeg16/bffffff7g46/a7g10/eg29/afffffcg310/7f6g17/5fffffdg10/ag11/eg23/eg47/ef",
  "ffffa7fffffdg23/7ffff55g10/3g17/bg17/9dg16/aeg34/5fffff66ffffffff4g23/3g17/dg11/eg65/a",
  "g23/effffff7feffffffffdfffffff5fffffdg41/4fffffeg45/df5g15/37g22/3ff7ff37b7g10/eeg10/b",
  "g17/2fffffag11/bg27/bfbfffffefffb7f7fffffffff3dffff7g12/dffffffdfffffffff3ffffffdfffff",
  "dfffffdg18/dg53/dfff3fffffffdff47dfff7ff6ffefffff6f76ff7f7ffff7f5g20/efdg75/77f6fffff7",
  "ffffdg15/cffeg32/eg19/cfffffcg39/eg14/effffffff4fdffffff5ffffffffcg23/dg11/dfdg23/eg60",
  "/7ffeg19/57g10/d7g11/effff5fffdg26/7g10/eg27/efeg18/7ffcg11/eg29/dg29/dg59/effeg154/df",
  "fff7g30/bg17/bg17/edffff4g11/bg35/7ffff7g154/eg11/eg35/7fffffag38/eg32/7fffff6ff6fffff",
  "7g11/6fffffffff776ffffffff77f7g20/bg17/63g18/bg27/bfffff6f6g12/7g11/cfffffffff7f6g11/5",
  "fffbg35/bfdg53/cfff7f7fffffdg145/"]

/-- Packed bitset 55 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask55 : Nat := sunMask% [
  "g294/d7757fffeg19/7ffffffffdfdfff7f77fcdeg16/7756fdd7f7fddeg24/77fcd65ffddfdg14/dfeg10",
  "/a216fe0bg12/95ffffffff57g10/5f77fffbddg14/06d5fe9b9eff8bbcg20/7b7ffef2bfff8b9dff6f76f",
  "efebeg14/bffffe2fffff6ffeff7ffffffff7g11/efefff7feg18/6ff6g35/7fefffffeefffffeffffefff",
  "6g14/baeffffaffff5f5dff7775ff7g11/dfceff5e4fffdecg28/aeg22/3f7ffffffffbfefff7f66fff6g2",
  "2/3bffff6efffbfbfdg25/99ffdg13/912fdffdffdg25/bfbfff8d2fffdfefffffffffeg17/bffbg12/dff",
  "f73df9fffdfbf7g39/9f71ffdg25/777fff77ff9ff9fffffd5fff73g14/dff75ff3bffff7f7dffffffff3f",
  "f7fd77bfffffffff7f75fdbffdg13/d33f5fdfffdfdbbbdg27/33ffdbbbdg25/dffccfffffffcffdef9ff9",
  "df9fbb5g10/aefeffe4f8fbfdg16/dcfcf7c4g37/effcdffffc4fffffffdg156/76efff7effff7ffffd7ff",
  "fff7ffffdf7fffffffffedfeg21/76fffddfffffdfeg26/cd6g10/7feffffeffff5g12/626fffffffcff7e",
  "fffffffdfff7g13/efffefcfeeg20/dffeefdffbg26/eff3g11/6ffff62eg13/dfa8g14/df757fffbb7fff",
  "3bg10/e76fffbg15/df65g10/aaeg21/bfffeff3g11/46fffffffffefeffffffff6f2eg14/7f1g17/8ffff",
  "f7cg26/8ffffffffcg20/3f7fffff9fff9f9dffcfccg20/36fffffffffe7efefff71dff3fbfffdbbg32/df",
  "efeffdbccff9ffcg20/337ffffffffefaefff5f5fffffffffdffcfffffffb373fff7g10/b7737fb3fb7g10",
  "/aefa3e6efbffeg14/bff3efabfafffbeeeg25/afebffabfaffffffffef7f6g14/bfaffedg10/dffbfffff",
  "ffffdfbffffffffedfeffd9g23/bfag32/cdfbffc9fafffdffffeffffffdg154/daadefffffffdfedefdfb",
  "dffdbg16/e8eeeffebg21/c9ffeff8aeg33/aaffffffdffefffefdg11/9f3f7fe5bfffc5efffffffffd7g1",
  "1/dg10/efbg15/dfffef8f6f6fddefeg19/bfbfff8fag10/dff6fffffffd7ffeg19/dg15/7fd7g14/7fdg2",
  "3/dfff7fdg24/77fffdfffffdg17/dg11/bfffeffeffffceg10/9fffffbg11/eaffefcg17/9ag11/affeg1",
  "9/bbffffafffff9bg10/afffeg14/76f6fffffffefefeff7ff7ff7ff7ff77fffffffeff6ef6g20/7ff7fee",
  "6f6ffeg23/77f7fff6fffffeg172/3f3ffffbg10/777ffbfbffff73bffffffffb3g22/b3bfffbbbbg26/b7",
  "37ffbfbbffbbfbfff7f7fffffffff7g13/37ff7bg22/77ffffffbfff7f7ffffbg22/b73g27/33f7fff73ff",
  "fbfbfff7ff7g19/9f304fffffffcff5ffbff9dfdg14/9ffffff5fffbg17/3f4fff7f5fdfbbdg21/37ff8ff",
  "bff9fffdffff6ffff766g14/e6f7fffffffecffdfbf7f7fffffffbdg10/a8efdfaaeg15/b8efdffffffffd",
  "efdg41/5fff6f7g151/"]

/-- Packed bitset 56 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask56 : Nat := sunMask% [
  "g295/77d7fffeg19/7g20/dg20/efffff7ffdg26/7g27/eg11/31g28/7g12/7ffffbdg16/eg11/bbg35/bf",
  "ffff7ffffebg15/bfffff2fffff7ffeff7ffffffff7g11/efffff7g20/effeg35/7ffffffffeg14/7g26/5",
  "f5dg20/dfefff5f5fffdecg65/efff7f7g27/3fffffeffffffffdg53/dg83/dffff3dfffffffff7g42/1g4",
  "7/ddfff73g17/75ff3fffff7f7dg11/7ff77g16/bg17/bffffffffdffbbbdg32/bbg31/dg35/eg29/effff",
  "f6g47/dg164/7fffff7eg10/7g12/7g10/dfeg22/eg10/dg53/5g12/777g23/7g21/eeg23/eeg51/66eg16",
  "/9g17/57ffffbg18/6g34/bg41/5g23/bg17/dg17/8ffffffeg70/bfffdfddg21/7g11/effffff5dffffff",
  "ffdg36/efeffffccffdffdg21/77g10/effffdf5fffffffffdffcffffffff373fff7g11/7ff7ffffb7g10/",
  "aeff7f6fffffeg17/beffffafffbg35/bfbg10/7f6g14/bfffffdg13/bfffffffffdg17/9g25/bg39/bfbf",
  "ffdg11/dg155/bbdg10/efeffffdg21/eeeeffebg25/eff9g35/aaffffffdffffffeg15/bf7ffffffff5eg",
  "22/dg12/bg19/efffff6ffdg41/dg11/7ffeg35/7ff7g44/7g74/eg35/effeg20/bg11/bg23/bg11/bg14/",
  "eg14/7g12/effff7g11/77g10/6efeg29/eg39/eg172/7f7g15/7f7g10/7g10/7g59/7g17/7f7fffffffff",
  "7g13/bfff7g23/77g10/7ffffffbg24/3g28/7f7ffffffffbfbfff7g25/15g10/5ffffffdg27/bg29/bbg2",
  "2/37g51/dffdg14/dg11/dfffffbg17/beg55/dfff6f7g151/"]

/-- Packed bitset 57 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask57 : Nat := sunMask% [
  "g342/cdg58/cf7g21/dg17/eg25/7g17/bg29/bg23/bfffef3g39/e2g40/eg18/eg40/eg43/bffffdfdfff",
  "ff7g15/dfcg40/bg23/bg16/7g29/bfffffeffffbfbg46/bbg33/bfbfff8fbg54/bg82/77ffff7g12/dfff",
  "f73g14/dffffff3bg22/77g15/dg18/bbg10/bbbg28/7g33/dg11/dfffffdg29/cfbg81/dg162/7g24/7g7",
  "7/7g10/7g34/cg95/eg19/76g14/dg17/df75g10/3g47/bg23/bfffeg14/5g23/bg35/8g63/3g41/bg19/1",
  "g10/bg70/bbg16/7f5g165/bfbfffdg10/dffbg26/ddg58/dg12/dg11/dg154/dbg10/dffdffdfbdg27/eb",
  "g28/bbg42/dg20/bfffffedbffffdg23/dg10/efbg51/bfbfffbfbg10/dg34/dg17/d7g16/dg54/77g46/e",
  "ffffdeg34/dg18/ag11/bg95/77g70/77fffff7g198/7g10/7g70/777g15/7f7g164/dffbffffffffcffdf",
  "ffff9g17/9g10/bg17/bg11/bbg22/37g17/7ffff76g32/bg29/bg18/eg60/7g153/"]

/-- Packed bitset 58 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask58 : Nat := sunMask% [
  "g294/d7fdg45/dg19/dffdg59/dg13/3fffffbg23/7g17/bg29/bg23/bg40/bffffe2fffff7g53/eg84/bf",
  "fff5fdg21/dg43/eg22/3g16/7f7g27/3bffff6ffffbfbg46/dbg33/bg62/bffffffffbf7g39/dffbg28/7",
  "7g17/dffff73g17/7fff3bffff7g17/77g16/bg17/bbg10/bbbg62/dg11/dfffffbg53/cg59/dg156/77ff",
  "ff7g24/7g48/eg39/7g24/77ffffffffcg38/eg26/dg49/76g14/dff9g14/dff5g47/dg53/5g23/bg35/8g",
  "63/bg42/7g17/75g53/eg28/7g18/5fffffffffdg11/373fff7g12/73g17/ag11/eg17/bffeffafffffeg4",
  "4/ef7g16/bffffeg11/dffbg27/bg25/ag212/dbbdffffffffdfffffdfbdg27/ebg21/cffffff8beg41/df",
  "fffffffdg11/bfbfffe7bffffdg23/dg12/bg21/ag48/dg11/7g22/dg17/d7g40/dfffffdg24/77g51/eeg",
  "53/ag11/ag23/bg41/77fffffffffeg18/77g39/effffffeg23/77g184/7f7g17/7g10/7g70/777g15/7f7",
  "fffffffff7g13/7fff7g23/7g89/7g25/3ffffffffeffdg23/9g10/bg29/bbg22/37g22/76g16/7fffffff",
  "ffecffffbg11/bdg17/bg17/cg60/7g153/"]

/-- Packed bitset 59 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask59 : Nat := sunMask% [
  "g343/dg17/77ffffd7g40/dg18/eg10/aabfff5g23/57g10/5f7ffffbdg15/67ffff9b9g39/cfffff6f7ff",
  "ffebg15/bfffff2g59/6g53/eg25/effffeffffdfdfffff7fff7g13/efff5f4fffdecg65/efff7f6ffffeg",
  "22/3bfffffefffffbg28/dg17/73ffffdg30/bg11/eg30/bg17/bg10/7g41/71g28/77g17/dffff73g21/3",
  "bg16/7fffff77g10/7f7g21/33g366/efff7eg16/7ffffff7g12/eg21/77g52/7feffffeg17/eag119/6ff",
  "ff62g35/5fffffbg17/7g77/5g23/ag17/dg17/8g63/7g11/dg29/beg11/effffff1g10/bg40/dbdg40/ef",
  "fff7f5fffffffffdg155/bfffffdg13/bfffffffffdg17/dg23/bfbg39/dfffffdg11/dg155/eeg18/dg21",
  "/cfefffeg23/dg41/eeffffffdg22/bffffdbffffdeg10/7g11/dg12/bg23/eg29/bg16/dg53/7g119/eg3",
  "5/eg23/bg35/bg42/eg11/eg10/7fffff77g10/6g29/eg42/eg172/bfbffffbg12/7ffffbfffff7g10/7g2",
  "3/3bffffbbbg27/73g16/7f7fffffffff7g157/ag11/dfffff9g17/9g10/bg17/3g35/37g17/6ffff76g16",
  "/eg64/bg60/6g153/"]

/-- Packed bitset 60 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask60 : Nat := sunMask% [
  "g156/efefdg19/bfffffbff9effffdg14/efecffffe9efffffffdffbffeffeeg15/eeffffffffdfffdffff",
  "fdfffeag21/def7ff7f7g11/c6ffffffffdfdfffffffffdfdffffffffeffefffffdefdfff7fddef7g21/e6",
  "7fffffffddfdg11/76fdfefeg13/bfff5g10/bdfffffffff7g12/7ffffbdg12/efffefcfffffffffbbffef",
  "ffcg28/9dffff5ffffabefffef4g13/e2fffff7ffeff3ffffffff7fffffffefffefffff7g14/effeffeffe",
  "fffff7fffff7fefffeg17/7fffffffeefffff7ffffffff7g20/7ff7ff5f5dfdfffffdffcffffffffedffff",
  "f5f5fffdecg20/eff66fffeeffffffdg14/bbfffffffffebfefff7f7ffeg24/3ff5ff4efffbbbfdfffffff",
  "fdffffag24/ceffffdafdfffff5ff97f7fag29/ddg14/7g28/dffff735f9fbf7fbf7fffbff9g32/dff1g12",
  "/dg25/bfb9fffffddfff33g21/3ffdff7efdfd33fdfdffe5fd777g16/eeg10/efeffbefcfdffecfdfee4ff",
  "ffacg25/dbafdfffffffffefeff7g20/dfcfffef9ff9ff9ff84fffffffefffefffff7g22/dcfeffe6fffff",
  "ffbffag26/effcdffffddfffffffdg163/efdg10/dffff7fffdf7dg16/ecg16/eg12/ecfeffeeg16/effff",
  "ffffeffcdg11/efffefcg19/cfffefffffffdffeeg43/dffeefdfff7g40/7ffff666g31/dff57ffffbefff",
  "f5g12/7g16/ceffffbeg10/befffffeg34/5fffff37g23/dg10/9dg13/adf8fffffdfffdg25/9fff8ffcff",
  "ffbdg14/bg10/bbfbfffdfddg31/efefffff75dffffffffdg28/eeefefffedcffffccfff7fdg21/76fffff",
  "fffefeffffdf5fffffffffcffcg13/b7ff7fffffffb3737fbf7a7fffffffeffeeff7f7fffffeffffffffef",
  "fffffffbefaffaffff6e6fbffbg26/bbfbffffffffef7f6g23/dfffffffdffbdg26/bg25/bffdffbfffffb",
  "dg14/bg10/dffbffffffdffffbffffffdg14/6fffff4efeff77fffff7fdffdg17/ceg28/e6fcg32/cefdff",
  "fffdfff6fefffefeg19/efefefdbbdffdffceg20/aag21/cffceff8aeg34/effffffdffeffeefdg17/e7ef",
  "fff5eg21/edfffff5fdfffdfcg17/deffffffffdefffefffeg32/5fdfffffffff7ffeg15/efffdff7ffff7",
  "57fff7d6ff7fdffeffeeffff77g16/dfffffdffcff56fde6fefeffeg15/766ffffffffceeg16/6efeg19/e",
  "g11/9fffffbg30/dffeff8g10/d8ffefefffeg14/bg10/99g10/bfffeg25/e7ffeff7ff7fffff6ff77g10/",
  "7ff7g14/eefefffefffefff6ffeef6g20/76f7ffffffffeeg322/6ff7g20/7f5fffffffff7f7fffafdg11/",
  "deg10/1fffeff7fffffeg17/7ffffffffaf9fff7g14/7g19/eff7efffffffbffeeg21/bfffffffffeffeef",
  "ffffffefffdfffbbdfaffadg15/36ffffffffbfbddfffffffff76eg19/bbffdfcdefcfbb7fffffffff9dff",
  "ffefffeffdfffffag10/efffeff8efdfffffffdc6f4g31/deefffffffdfef6f7g151/"]

/-- Packed bitset 61 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask61 : Nat := sunMask% [
  "g156/efefdg19/bfffffbff9effffdg14/efecffffe9efffffffdffbffeffeeg15/eeffffffff9fffdffff",
  "fdfffeag21/def7ff7f7g11/c6ffffffffdfdfffffffffdfdffffffffeffefffdfdefdfff7fddef7g21/e6",
  "7fffffffddfdg11/76fdfefeg13/bfff5g10/9dfffffffff7g12/7ffffbdg12/efffefcfffffffffbbffef",
  "ffcg28/9dffff5ffbfabefffef4g13/e2fffff7ffeff3ffffffff7fffffffefffeff7ff7g14/effeffeffe",
  "fffff7fffff7fefffeg17/7fffffffeefffff7ffffffff7g20/7ff7fd5f5dfdfffffdffcffffffffedffff",
  "f5f57ffdecg20/eff66fdfeeffffffdg14/bbfffffffffebfefff7f7ffeg24/1ff5ff4efffbbbfdfffffff",
  "fdffffag24/ceffff9afdfffff5ff93f7fag19/bfffffffffddg14/7g28/5ffff735f9fbf7fbf3fffbff9g",
  "32/9ff1ffff7ffffffbdg25/9fb9fffff5dfff33g21/3ff5ff7efdfd33f5fdffe5fd737g16/eeg10/efeff",
  "bafcfdffecfdfee4ffffacg25/dbafdfffffffffefeff7g20/5fcfffef9ff9ff9ff84fffffffefffefffff",
  "7g22/dcfeffe6fffffffbffag26/effcdffffddfffffffdg163/efdfffffffdffdffff7fffdf7dg16/ecg1",
  "6/eg12/ecfeffeeg16/effffffffeffcdg11/efffefcg19/cfffefffffffdffe6g43/dffeefdfff7g40/7f",
  "fff666g31/dff17ffffbeffff5g12/7g16/ceffffbeg10/befffffeg34/5fffff37g19/bfffdg10/9dg13/",
  "adf8fffffdfffdg25/9fff8ffcffffbdg14/bg10/bbfbfffdfddg31/efefffff75dffffffffdg28/ecefef",
  "ffedcffffccffd7fdg21/76ffffffffefeffffdf5fffffffffcffcg13/b7ff7fffffffb3737fbf7a7fffff",
  "ffeffeeff7f7fffbfeffffffffeffffffffbefaffaffff6e6fbffbg26/bbfbffffffffaf7f6g23/dffffff",
  "fdffbdg26/bg25/bffdffbfffffbdg14/bg10/dffbffffffdffffbffdfffdg14/6fffff4efeff77fffff7f",
  "dffdg17/ceg28/e6fcg32/cefdfffffdfff6fefffefeg19/cfefefdbbdffdffceg20/aag21/cffceff8aeg",
  "34/effffffdffeffeefdg17/e7effff5eg21/edfffff5fdfffdfcg17/deffffffffdefffefffeg32/5fdff",
  "fffffff7ffeg15/efffdff5ffff757fff7d6ff7f5ffeffeeffff77g16/dfffffdffcff56fde6fefeffeg15",
  "/766ffffffffceeg16/6ef6g19/eg11/9fffffbfffffbg24/dffeff8g10/d8ffefefffeg14/bg10/99g10/",
  "bfffeg25/e7ffeff7ff7fffff6ff77g10/7ff7g14/eefefffefffefff6ffe6f6g20/76f7ffffffffeeg322",
  "/6ff7g20/7f5fffffbfff7f7fffafdg11/deg10/1fffeff7fffffeg14/7ff7ffffffffaf9fff7g14/7g19/",
  "eff5efffffffbffeeg21/bfffffffffeffeefffbfffefffdfffbbdfaffadg15/36ffffffffbfbddfffffff",
  "ff76eg19/b9ffdfcdefcfbb7fffffffff9dffffafffeffdff7ffag10/efffeff8efdfffffffdc6f4g31/dc",
  "efffffffdfef6f7g151/"]

/-- Packed bitset 62 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask62 : Nat := sunMask% [
  "g189/dg29/9g54/dg26/dfffff7f7g11/dfffffffffdfdg39/dg25/7g59/bg10/7g12/7g34/bg36/bfffff",
  "7g27/3fffff7g14/7g77/7g44/7ff7ff7f7g21/dfffff5f7g57/bbg10/bg35/3ff5g11/dg44/dffdg94/35",
  "g16/9g35/9g47/ddg47/7g58/bg28/bg55/7g280/dffff7g282/57g100/5g99/9g23/bg61/5g47/dfffffd",
  "g28/77g15/df5fffffffffdg17/7ff7ffffffff7ff7fff7b7g40/bfffffbffff7ffffffbg29/bg101/bg11",
  "/bg29/bg33/7fffff5fffff7ffffff7fdg51/7g84/dg53/dfff9g43/dg27/7fffff5g23/dg31/dg51/5fdf",
  "ffffffff7g25/7fffff57fffff7g16/7g23/dfffffdg57/7g77/dg11/9g35/bg467/7ff7g32/7g62/7ffff",
  "ffffbfffff7g14/7g22/7g64/bffffffbg16/3g11/bg34/bfffffdfffffbg47/dffdg211/"]

/-- Packed bitset 63 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask63 : Nat := sunMask% [
  "g363/dffdg59/dg43/7g47/bg69/e2fffff7g53/eg53/7g35/5fdg21/dfffff5f5g35/eg21/bbg16/7f7g2",
  "7/3fffff4ffffbg48/dbg10/9g79/dfffff3ffffffffbf7g39/dffbg47/dffff73g21/3g23/777g33/bg88",
  "/cg119/dg176/dffffffffdf7dg47/eg74/cg65/dg49/76g32/dff5g11/7g89/5fffff3g170/effffffff5",
  "g53/eg28/7g18/5fffffffffcg17/7g10/bff3g17/efff7f7g23/bffaffafffffeg44/ef7g90/bg53/bg17",
  "6/dffdg50/cffffff8beg41/dfffffeffdg17/e7fffff5g23/dg41/dg41/dg11/7g22/dg18/7g40/dg30/7",
  "7g51/eg54/ag10/dag23/bg52/e7g17/77g10/7g28/effffffeg23/77g334/6g23/7f7fffffffff7f7g29/",
  "bfffeg41/7g34/eg67/bbg22/37g22/76g26/edffffbg11/bdg11/dg23/cg60/7g153/"]

/-- Packed bitset 64 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask64 : Nat := sunMask% [
  "g180/bg14/dg17/dfffff9ffffffffdffbffeg72/7g23/dfdg32/dfffffddg52/dg43/7g47/bg69/e2ffff",
  "f7g53/eg47/efffff7g29/7g29/dfffff5f7g29/eg27/bbg10/bfefff7f7g27/3fffffeffffbbbg40/dfff",
  "ffdbg96/3ffffffffbg41/dffbg38/bffffffffdg52/7g83/bg39/cg101/eg17/dg176/dffffffffdg53/e",
  "ffeg17/effffffffeg41/cg65/dg44/7g38/dff5g41/dg17/bg41/5g176/efffffff75g47/dfffffeg28/7",
  "fffffffffeffffffff5fffffffffcg17/7g10/b7g19/efff7f7g23/bffaffaffffffffbg134/bfffffbg35",
  "/bg33/6fffff6fffff77g135/effffffbbdg50/cffefff9bg42/dffffffffdg17/e7fffff5g23/dfffff5g",
  "40/eg36/5g11/7g22/dg59/dg83/eg54/ag10/dbffffeg30/bg40/e7fffff7g12/7g10/7g28/eg30/77g33",
  "4/6g35/7g19/dg51/afffff7g34/eg59/efffffffbbffeffeg16/37g50/edfffffb7g46/cg47/eg166/"]

/-- Packed bitset 65 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask65 : Nat := sunMask% [
  "g301/dg19/e6ffffffffdfdg11/dg18/efffff7ffdg25/67g58/bg10/7g12/7ffffbdg28/bg36/bfffff7f",
  "ffffbg21/2fffff7ffeff3ffffffff7g11/efffff7g20/effeg17/eg17/7ffffffffeg14/7g26/7f7dg10/",
  "efffffffffdfffff5f7fffdfeg51/bbg10/bfefff7f7g27/3fffffcffffffffdg44/dffdfffffdg88/3dff",
  "fbg48/1g47/ddfff3bg21/3ffffffffdg11/5ff77g34/bffffffffdg38/bbg43/eg29/7g23/efffff6g232",
  "/dffff7ffffffdg17/cg53/eg54/eg10/eeg47/eg46/7ffff766g34/57fffffeg17/7g22/bg18/eg34/5ff",
  "fff37g50/dg11/dg29/9g23/bg11/bfffffdg43/5fffffffffdg37/deffffcg28/76g15/df5fffffffffcf",
  "feg14/7g11/3ff7fff7a7g10/eeff7f7fffffeg17/beffffag39/bfbg10/7f6g34/bdg26/bg25/bg27/bg1",
  "3/bg11/bg174/effbfdfffffeeg20/ebg25/eff9g43/dfffffeeg20/7fffff5g23/dg50/eg32/5g11/7ffe",
  "g29/7fffff7ff7g44/7g56/7g77/9g11/bffffffffeg14/bg11/bg14/eg26/7fffff7ffffffffeff77g10/",
  "7g32/eg38/eg323/7g35/7fffffbg25/7g30/7ffffffffbfffff7g37/7eg11/eg21/bg29/bffffffeg16/3",
  "6g10/bg34/bfffffdffdffbg11/dffffffffeffffffffbg17/9ffdg53/dfff7f7g151/"]

/-- Packed bitset 66 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask66 : Nat := sunMask% [
  "g289/66efff6644efdg18/eeccf575fdfdffddfffffffefdfcg13/4644ff47f4g11/ccfffffff5fffff777",
  "7ffdfcfef77ffff5f55ffffffff5effcf4fdfffa21fff1bg16/abbfff57g10/4e5fff9bdg15/46dfff121g",
  "33/bbffff2fbfff6f7fffaebfff4effff6fefffbfddbf0fffaf4f54cf3ffffffffdbfffffffffeeffff44e",
  "fcfcfcg13/6f44cf4f44g10/eeafffffff9fff9f3f77bfdfefeffff7bfef55ef3f66ffffffff5fdfffffed",
  "dffeffff5f55dfff75ffdeefdfffffffffefdf5e44dfdecfdg19/deccg10/ecdfffffffdffffffff7ffffe",
  "fff7fe7ff5f46fffeefff7ef4df0g11/1bfffff6fcfffff5ffffffffdffffffffcffffffff9ag16/52f4ff",
  "62f6g11/effffffff9ffffff3f7ffbbffffb6f7ffffffffeffefffffffff3bffffbbfbffffffff7f5ffff3",
  "dfffbbdfff33fbfffbfbg26/33fbff31g12/dg10/3fbff777fffbdfbff3bfbfff55fff3bg17/359f3bffbf",
  "7f7fff7f75ffbbff9f733f9fffffff7f75dfbfffdg13/33ffdffffdg10/bf9g11/9g13/33f7bfffffff77f",
  "7ff7ff5df3fafffff4edf1fffafffffffff9fff9faeg10/aebfdfce8f9fdfdg13/5f46cf3f2ebfffffffff",
  "bfafffffff1f3fff3ff7bfbfefaf3fafafffceg12/cg145/56efff7f4fcf7effef767fef7f5ffffeefef57",
  "5fffffffffdfefffdecfcg13/766fefdfdg25/df777fffdfdfff7fffefff4fef7effff5fffcffffffff226",
  "fffefffffeffffff75ffffecffff7g16/aeg23/eeg22/3g11/ag11/65fff22ffffef4ffffafffff8g12/7f",
  "fff5g11/1fdfffff9fff66efffdfdg15/9e8g15/ae8g11/dfffffbfffag11/57g11/6df4fcfff6f8c9g13/",
  "7f9dg14/df8f9ffffddfcg17/cfefdg15/bdbg11/9f7fffbfff8fbf6fbfbfcfccg14/32efff32ffff1afff",
  "f76feff7f5dff9fffffdbg35/e4eff9bcdg20/9fffff777fffdbcffff2efff5f5fffffffffdffcff36efff",
  "373fbf7fffbfffffff7ff7ffbeafafffffffffeeefffefffbfefeg15/2eefbfag11/afbfffffff7fffbfff",
  "ffffbfffefbfa7afffefefb736ffffffff13efff33ef8f1bffbfffffcf3fbfffffffff53bfffffffaf7fef",
  "ef9beg15/b3af8f3fag11/af8fffffff5fffffbfffbf9bbfafbbafaf5fefef33bfff7fffcf46dfff6f76ff",
  "4fffff6676ff7f7fffdffdff575ffffffefffff5dfeedfdg43/5f7fffffffffdg17/6676fffef6fffecfff",
  "fedecfffffefcefecfffffffcfeecfffffdfffffffceeeefefdfcg15/dfffdffeg11/effffffffdfffdfff",
  "ffffffefefeeefefffdffffffeffeefedfdbbffffb95ffdaffffceg10/ceefffffffffdg11/eacg21/de8e",
  "g11/cg15/bfffffb9g21/eff4ffa3ffff2fefbfabffffff77ffbf57ffabee9f7fdf9fffffffff4fffbbg16",
  "/33f7bf2fd6bfffffffffeebfffffffff7f9fffffffbbffbf2fefffefceffabeeff6ff6dfcfffffbffeefc",
  "fffeffff6ffffffffcfffefdfffdfffffffeff6g20/9fffcg16/effffffffdfffdfbff7ffffffefbff7g11",
  "/effffffffc7ffff7ffcff7effff57fddf7fffffcffcff77ffdfdffcff4efcg20/cffdcf46feg11/ccffff",
  "fff7g15/effeffef6ffeefffffff4fffffffdffff71dbfffffbfffffdg14/71f9fff9d9fffffffffdg16/7",
  "3d9ff75dg11/dbg17/bg11/bfff7dfff73fffffffdfb7bfff3f3fbffbfffff7ffff3f3ffffbffbf733ffff",
  "fffff7g23/33ffff33bfbg19/3f3fbfffffbfbbbfbf33bfbf7f7fffffffff7fffff37bffffbbfbf7bffbg2",
  "7/bfff7ffffffbg23/33fbg11/bfffffff7fffbfb377bfbfbfbfffffff7ff7ff3337ff7ff7ff6fcfffff04",
  "9ffffffff756dfbffdffcffedfffffffdf9d9ffffffffbffdg13/23f6bg15/ae9fffffff9fff9f3377bf9f",
  "8fff33ffbf6f66ffffffff6ff6fffbfffffafd8ffafffff7f5fffff7fffffddff3ffdffffd8ffeffafffff",
  "eg14/afdcg44/7f7fffff5fff6f7fffff5cg144/"]

/-- Packed bitset 67 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask67 : Nat := sunMask% [
  "g289/66efff6644efdg18/eeccf575fdfdffddfffffffefdfcg13/4644ff47f4g11/ccfffffff5fffff777",
  "7ffdfcfef77ffff5f55ffffffff5effcf4fdfff221fff1bg16/abbfff57g10/4e5fff9bdg15/46dfff121g",
  "33/bbffff2fbfff6f7fffaebfff4effff6fefffbfddbf0fffaf4f54cf3ffffffffdbfffffffffeeffff44e",
  "fcfcfcg13/6f44cf4f44g10/eeafffffff9fff9f3f77bfdfefef7ff7bf6f55ef3f66ffffffff5fdfffffed",
  "dffeffff5f55dfff75ffdeefdfffffffffefdf5e44dfdecfdg19/deccg10/ecdfffffffdffffffff7ffffe",
  "fff7fe7ff5f46ff7eefff7ef4df0g11/1bfffff6fcfffff5ffffffffdffffffffcffffffff9ag16/52f4ff",
  "62f6g11/effffffff9ffffff3f7ffbbffff36f7ffffffffeffefffffffff3bffffbbfbffffffff7f5ffff3",
  "dfffbbdfff33fbfffbfbg26/33fbff31g12/dg10/3fbff777fffbdfbff3bfbfff55fff33g17/359f3bffbf",
  "7f7fff7f75ffbbff9f733f9fffffff7f75dfbfffdg13/33ffdffffdg10/bf9g11/9g13/33f7bfffffff77f",
  "7ff7ff5df3fafff7f46df1fffafffffffff9fff9faeg10/aebfdfce8f9fdfdg13/5f46cf3f2ebfffffffff",
  "bfafffffff1f3fff3ff7bfbfefaf3fafafffceg12/cg145/56efff774fcf7effef767fef7f5ffffeefef57",
  "5fffffffffdfefffdecfcg13/766fefdfdg25/df777fffdfdfff7fffefff4fef7effff5fffcffffffff226",
  "fffefffffeffffff75ffffecffff7g16/aeg23/eeg22/3g11/ag11/65fff22ffffef4ffffafffff8g12/7f",
  "fff5g11/1fdfffff9fff66efffdfdg15/9e8g15/ae8g11/dfffffbfffag11/57g11/6df4fcfff6f8c9g13/",
  "7f9dg14/df8f9ffffddfcg17/cfefdg15/bdbg11/9f7fffbfff8fbf6fbfbfcfccg14/32efff32ffff1afff",
  "f76feff7f5dff9fffffdbg35/e4eff9bcdg20/9fffff777fffdbcffff2efff5f5fffffffffdffcff36efff",
  "373fbf7fffbfffffff7ff7ffbeafafffffffffeeefffefffbfefeg15/2eefbfag11/afbfffffff7fffbfff",
  "ffffbfffefbfa7afffefef3736ffffffff13efff33ef8f1bffbfffffcf3fbfffffffff53bfffffffaf7fef",
  "ef9beg15/33af8f3fag11/af8fffffff5fffffbfffbf9bbfafbbafaf5fefef33bfff7fffcf46dfff6f76ff",
  "4fffff6676ff7f7fffdffdff575ffffffefffff5dfeedfdg43/5f7fffffffffdg17/6676fffef6fffecfff",
  "fedecfffffefcefecfffffffcfeecfffffdfffffffceeeefefdfcg15/dfffdffeg11/effffffffdfffdfff",
  "ffffffefefeeefefffdffffffeffeefedfdbbffffb95ffdaffffceg10/ceefffffffffdg11/eacg21/de8e",
  "g11/cg15/bfffffb9g21/eff4ffa3ffff2f6fbf2bffffff77ff3f57ffabee9f7f5f9fffffffff4fffbbg16",
  "/33f7bf2f56bfffffffffeebfffffffff7f9fffffffbbffbf2fefffefceffabeeff6ff6dfcfffffbff6efc",
  "fffeffff6ffffffffcfffefdfffdfffffffeff6g20/9fffcg16/effffffffdfffdfbff7ffffffefbff7g11",
  "/effffffffc7ffff7ffcff7effff57fddf7fffffcffcff77ffdfdffcff4efcg20/4ffdcf46feg11/ccffff",
  "fff7g15/eff6ffef6ffeefffffff4fffffffdffff71dbfffffbfffffdg14/71f9fff9d9fffffffffdg16/7",
  "3d9ff75dg11/dbg17/bg11/bfff7dfff73fffffffdf37bfff3f3fbffbfffff77fff3f3ffffbffbf733ffff",
  "fffff7g23/33ffff333fbg19/3f3fbfff7fbfbbbfbf33bfbf7f7fffffffff7fffff37bffffbbfbf7bffbg2",
  "7/bfff7ffffffbg23/33fbg11/bfffffff7fffbf3377bfbfbfbfffffff7ff7ff3337ff7ff7ff6fcfffff04",
  "9ffffffff756dfbffdffcffedfffffffdf9d9ffffffffbffdg13/23f6bg15/ae9fffffff9fff9f3377bf9f",
  "8fff33ffbf6f66ffffffff6ff6fff3fffffafd8ffafffff7f5fffff7fffffddff3ffdffffd8ffeffafffff",
  "eg14/afdcg44/7f7fffff5fff6f7fffff5cg144/"]

/-- Packed bitset 68 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask68 : Nat := sunMask% [
  "g433/4fdffff6dfff9g23/57g10/4e5fff9bdg15/46dffff65g39/afffff6f7fffaebfff4effffefffffff",
  "ddff9fffff4ff6ff3g25/efffffeg15/6f5fffff7g47/5fff7f7fffffffffdg12/eg30/efffdeefffdeeg3",
  "6/dg28/efffffeefffeeffffefdff2g11/bg14/dffffffffdg17/9g17/5ffdg56/eg13/bg18/7ffff3ffff",
  "fbffff73fffffbg28/73fffff7g47/7ffff7bg155/bfffffcg17/bg53/ag41/ag165/57ffffff4g10/77ff",
  "f7f7fffffffff5fdfffffffffdfefffffcg23/dg47/6fff7fffff5g12/6e6g17/5fffffdg21/beg23/eg47",
  "/effff2affffefdffffbfffffcg12/7ffff5g11/1g35/9g17/bg35/5g12/7ff5fffffffeg17/bdg14/dfag",
  "47/bdg28/bfffffedg15/efffff6ffffdffffff6ffffff5dffffffffdg36/e5fffffeg40/effffdf5g15/3",
  "6fffff77g15/7ff7ffbfbg11/eeg28/3fffffag11/bg27/bfafffffefffb7f7ffffffff13g10/9g11/3fbf",
  "ffffffff53bfffffffff7fffff9bg24/bg11/bg27/bfbfffdg11/7fffff46dfffffffffcfffff6e76ff7f7",
  "ffffffdff5f5g15/eedg75/7676fffef7fffedffffedfffffffffcefeg26/eeefffeg19/dg45/eeg13/eff",
  "ffffffdfffffffd5ffdfffffeg23/dg13/dg23/eg12/dg44/eff5ffag11/afffffff77ffff57ffbfffff7f",
  "dg11/4fffbg65/bfefffffffffbfeeff6ff7ffcg11/eg35/eg23/dg62/eg297/7bg21/3ffffffbffff733f",
  "ffffffff7g23/73fffff3bg41/bg15/7g157/66fffffffff776ffbg19/bg27/67g18/bg27/bfffff6f6fff",
  "ffffff6ff7fffffffffefdfffffffff7f7g11/dfffbfffffffdg27/afdg53/dfff6f7fffff7g145/"]

/-- Packed bitset 69 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask69 : Nat := sunMask% [
  "g320/eg10/dg29/77ffffd7f7g29/7g26/5eg11/abfff9bg22/57g10/5f7ffffbdg15/67ffff9b9g39/2fb",
  "fff6f7ffffebg21/afffffefffff7g26/7g20/6g38/7g14/effffffff7g16/effffeg12/75ffdeeg11/eff",
  "f5e4fffdecg54/7ffffffff7fe7ff7f67fffefffffeg16/3bfffffefffffffdg17/dffffffffdg17/73fff",
  "feg30/3g10/beg30/bg12/dffff3dffffbdfff7g35/73ffff71g28/777fffffffff7bfffffd5fff7bg18/d",
  "ff3bg22/73g10/7f75g20/73fffffffdg38/33f7fffffffff7f7g16/eg17/dfffffeg11/efffffcg71/eg1",
  "73/efff7eg17/eefff7g13/eg21/7g36/7g18/effffeffff7g12/eaffffeg12/77ffffeg23/eg71/6ffff6",
  "2g35/5g23/77g76/57g22/ag15/7f9dg16/8g63/7g11/7fbfffdfcdg21/affff9ffffffeffffff5dffbg47",
  "/dbddg39/2ffff5f5fffffffffdg161/dg13/bfffffffffdg17/dg23/bfbg27/bg11/bfbfffdg168/eg10/",
  "ceg10/cfeg15/ceefffeg23/dg41/eeefffffdg22/bffffdbffffeg11/cg11/dg11/ebg82/eg18/bg16/bb",
  "ffff7g18/bg25/7g38/3g35/eg35/eg59/bg11/bg32/dff7g11/7fffffcfffff77g11/efdg26/cg42/eg16",
  "/4g157/bffffbg10/7f7ffffbffff77g10/7g23/7bffffbbbg39/3fbg15/7g157/adg10/dffffffdffcg13",
  "/9dfffffffffbg16/73g34/337fffffffffb3ffff6f6g42/7fffffdg11/dg27/bg47/7f7fffff5fff6f7g1",
  "51/"]

/-- Packed bitset 70 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask70 : Nat := sunMask% [
  "g295/7656ffdg29/dg29/7756fffff7g28/77g26/5eg10/b21fff9g23/57g10/5f7fff9bdg15/46dfffff1",
  "g39/afbfff6f7ffffebfff4eg10/bfffff3fffff7ffeff3g20/effff6fffffeg15/6f76g16/eeg17/7g14/",
  "efffffff77g21/effff5f7dffff77g16/efff5e6fffdeeg35/ecg28/efff7f6efffffffffefcg14/3g14/d",
  "g44/5ff5fffff7g29/7g53/dffff3dfffbbdfff7g35/33fffff1g12/dg34/ddfff3bg17/37ff3fffff7f7f",
  "ffffffffbfffff7fbfffffffff7f7fffbg17/33fffffffdg38/bbg11/7f7ff7g13/deg16/9fffffbg11/ae",
  "g28/deffffaeg40/afffffceg164/7fdfff7effff77ffff7fdfffffffff5fdfffffffffdfefffdecg23/dg",
  "28/7g18/efffffffff5g12/636g45/eeg23/eeg46/effff62g17/9g17/5g11/bg35/9eg16/eeg34/5g12/e",
  "ffffffff6fbeg14/7f9dg14/df8fffffffffcg38/dg14/7g13/bfffcfccg21/6g11/6ffffff5dffffffffd",
  "g36/e5effffcdg27/77g10/effffdf5fffffffffdffcffffffff373fff7g11/7ff7ffbfbg11/eeffffefff",
  "ffeg17/3effffag39/bfag10/7f6g14/3fffff5g13/bfffffffff5fbfffffffff7fffff9g25/bg27/bg11/",
  "bfbfff5fffffffbfff7g11/6f76ff4fffff7efeff7f7ffffffdff5fdg15/eedg76/67efffefefffffffffe",
  "defffffffffefeg26/eeefffeg26/eg11/eg26/eeefffffdffffffeg15/bf7ffffffffceg22/dg11/ebg25",
  "/eg11/eg15/bg28/effeg29/7ffffffff7g44/6g38/eg14/eff6ffeffffffffbffeffeg35/eg23/9g20/eg",
  "14/bg11/bg14/eg302/3f3g15/3f7ffffbffff73bfffffffff7g23/3bffffffbg39/bfbfff7f7fffffffff",
  "7g12/bbfff7g31/bfff7ffffffbg24/3g28/7f7g14/7fffffff77g16/36fffffffff77eg33/bg17/3g35/3",
  "7g10/bffffff6g22/afffffefffff7fdg15/bg35/afdg53/dfff6f7g151/"]

/-- Packed bitset 71 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask71 : Nat := sunMask% [
  "g433/4fdffff2ffffbbg16/afbfff77g10/cedffffbdg15/67ffff323g33/bbg10/6f7fffaebfffceffffe",
  "feffffffdffbfffefeffeff3ffffffffdg16/cfefffefeg13/efffeg25/bfffffffffbfffffefffffffeff",
  "fff7f6effffffffdg12/eg16/deefdfffffffffefdfdeefdffeefdg43/dg19/efffdfeefffeeffffeffdf2",
  "g11/bbfffffefefffff5ffffffffdffffffffefffffffffag16/73ffff63g22/bffffffbffffbbfffffff7",
  "ffffffffeffeg34/3fffffbffff7ffbfffbfbg26/73fbff73g23/7g13/bff7bfbffff7fff7bg165/bfffef",
  "ffffffffdfff9ffeg10/efbg11/dg13/7f7fef3f7g21/1f7fffbfffffbfffafffefeg17/dg145/5g15/eff",
  "fffffff7fffffefef5g11/dfeg63/dg13/efff7fffff5fffcg14/efffffeffffff77ffffeeg22/eg47/3g2",
  "3/effff62g35/5g25/efffdg49/dfffffbg15/57g16/cffffffeg16/bg17/8f9g65/bfffffbfffbfbfffdd",
  "g14/33fffff2ffffbffffffefeff7f5dffbg43/7fffbbdg45/5f5g159/33fffffbffffbg11/3fbffffffff",
  "f53g10/7ffffffbg17/3ffff3fbg21/5fffffbfffff9bg10/dg11/7fffff47dfffffffffeffffffefeff7f",
  "7fffdfffff5ffffffffeffffffdffedfdg43/7f7fffffffffdg17/667efffefffffecffffefeffffffefee",
  "feg26/eeefefffffcg47/dg11/effeffeg10/effffffdfdbg11/bffffeg11/cg11/dg12/bg59/bg22/efff",
  "ffbbg10/bbg10/bfffffbbffbf7fffbg14/bg22/7g27/dfffffffbbffbg13/bfffff7fffffcg11/efffeff",
  "ffeg26/eg27/eg25/dfffffbfffffffffeffff7g11/eg154/dffff7fdg30/bfffdd9g26/77fbff7dg31/bg",
  "11/bffffdg12/dfb7g11/bg10/7ffffffbffbf77g10/7g23/73ffff3bbg21/3f3fbfffffbfbbg22/7g149/",
  "effffffffeg11/effbfffffeffeg10/bg27/eg29/bfffffbg17/efeeg21/eg19/7fffffddg10/d9fffffef",
  "ffffeg14/bg47/7f7fffff5fff6f7ffffffcg144/"]

/-- Packed bitset 72 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask72 : Nat := sunMask% [
  "cf4444ffffff2f62f6ffffff1f4000cfcecc3f57f10ff022cfff449f40f00fcc0fffffff2f62a20f40f0df",
  "d8f84f40f4df5755cfc8f81f40802f5f000f60000fff0f5fc4544f44dcff5f1fffffff3f7fffffffff1f1f",
  "1f9f9f9fbfff3f1fff9f9fffdf1f1f7f1f1f1fffffff1f1f1f1f3fffdf9fff5f1f1f9f1f3f3f5f9f1f5f9f",
  "3f1f9f1f1fff1f1f1f9f9fff5f5f5f1f3511ffffff3f33f7ffffff1f11119f9bd91f15111ff111ffffff9f",
  "9bf91f199fffffff3f33331f11f9df99f91f11119f5191ffffff1fd1f5ff5f551f31115f555f1f11115fd5",
  "5d0f068fffffff3f33ffffffff3ff2af8f9a8f9f5fff0ff2ff8ffacf1f02ef8f8b9fffffffff66efffffff",
  "cf8aff0f128f9f139f3feaaf1ff2ff2f1f8f0f268f1f068fffffff6f66ff8ff658ffffff2ff2feffffffff",
  "f319dfffdd1ff7192ff2fa8ff2481ff2680ffa0fffffff0ffa184ff2ffcffafa3ff208dff75d8ff288ffff",
  "ff2fff0cfffffffff71f0ff29a4ff65cffccc8ffffffffeafeffffffffc8c8ffcac9ffdfdffffac8fff8ca",
  "ffc8e8ffc8cfffffffffccccffc8f8ffc8ffffe8c8ffffffffccc8ffcdc8ffdff8fff8c8ffccefffc8ffff",
  "ccdc2f2762ffffff2f22f6ffffff5f44449f9b991f15511ff1208ff8401f91f1cfa88fffffff8ff8892f22",
  "f2cf8af82f2222df57553f73b31f68806f1f805ff5554f444f8ff418ef545c6f3f62ffffffff3af6ffffff",
  "7f3a22efbaaaff3f337ffa32effafbffffff6f3a2fffffff6ffaa26f3af2ffbafa6f7e66ff3b3f6ffee6ff",
  "feeaefbfaa6f3a22ff3f3fff3ab2ff7e7eg144/0f0c00ffffff2f2afeffffffff2800af8b9c1f1d110ff90",
  "09ff9511f19710f882fffffff0f08001f08f0cf8ff88f0800ff1b111f5b913f6aa26f7f668f888f0f0c0f0",
  "f08184f4c5c1f1d11ffffff2f2ff6ffffff3f88f28f8aa81f1f114ffdc48ff840ff08e00f080fffffff4f4",
  "c4f4ff8f0ef88f88f48009f5d110f6980fffccf2f1f180f08000f0f0f1f1911cfccdc4ff444ffffffeffef",
  "effffff7ffe66cffeccdff55feff666cff44f5ff4644ffcffffffff4ff4445ff5f5dffcfc5ff464dff5d54",
  "ff5c45ff5f56fff444ff447cff44f4ff5545ffd5dff1f51ffffff2f2af6ffffff3f3a628fcac81f1f510ff",
  "a608ffa401ffb714f4e4fffffff0f2a40ff6ef6cfcaf84f4e449f5b510f4ae07f6ae22f1f42ffffff2f2e6",
  "f0f0a586f6e7e0f1700ffffff2fb3f6ffffff1f11808f9b88ffffff0ff1008ff9c8ff31600f190g15/11f8",
  "cf99ff0f1140ff15110f51801f53802f1f080f110c0f152f0f31104f577dcff60cffffff2ff6f6ffffff3f",
  "f2f28ffa881ff7110ff2408ff24f1ff3f0g12/0ff202ffffffcffaf85fff559ff311ffffff3ff2f2ffff32",
  "1ff3113fff1f8ffa9f4ff65cg12/2ff2f6ffffffff44038f8bcf9f9d9bfff1138fffca1f0062af2a2fffff",
  "ff1f002f2f22f2cf88fb0f0012df55578fc88a1f4282ff7ff2ffffff0f040f0f00124ff45f0f440fffffff",
  "2f6af6ffffff9fc8998fca881f55190ff021ffffff1f40700f4f0fffffff1f48000fc8f0dfd9fd1f4008bf",
  "73330f60c03f4080efff8a0f40002f4c0f1f553fef6efeff9d99ffffff3ff3f7ffffffff11119f9b9d1f15",
  "511ff311fff7f7ffffff1f999fffffff1f13111f11f9ffffffff5111ff11111f5f911f51913f1f913f11f1",
  "9f9d9f1f11315f555f9f5551ffffffaf72f7ffffff9f40518fcfd99f57f19ff3518ff0c1df48618f4c4fff",
  "ffff8ff041ffffffcfe9f98f41419fd1f1af72e3ffffffaf5f41ffffff9f5f5fff4051ef667f0f0c40ffff",
  "ff2fa2f6ffffff1f00f08f8ac85f55550ff0408ff8401f00600f294g13/0f00ffcfccfc2ff240df11f5ff5",
  "cc49f42c02f1f401f0f400f0f4f0ff0506f767e1f1515ffffff3f37g10/19119ffb99ffffff1ff1119ff9f",
  "95f11713f191fffffff1f11931f1ff5df99f97f777fdf55751ff1911ff9913f1f111f1115ff151f1f5f117",
  "f555g145/0f1400ffffff2f2af6g12/9f9b999ff5110ff0008ff040ffffff0ffc1fffffff4ff4442f00f0f",
  "fffff4f00009f99990f50803f50f02f1f100f00000f040f1f1f514f447c0f0614ffffff2ffffeffffff1f0",
  "0148fcbfc1ff5150ff0148fff54ffffff0f081fffffff0f2f14fff0f4cf89fc2f0034ffffff8f4f949f409",
  "42f1f1c0f80140f841fff0f944f445dff8c88ffffffffa6feg16/ccff1719fff408ffffffff26ffff5f1ff",
  "fffffff0428ff0ff8ff8cf8ff8c89ff5519ff6498ffcc8aff1ff8ff1408ff0c4fff445cff545cff1715fff",
  "fff3f33f7ffffff1f1f119f9f9b1f57111ff311dff3511ff3g14/1f1b119f9bf9df9bf95f5757df13f13f7",
  "3b33f5f913f1f11g12/9f9b99dfdffdff8400ffffffff22f6fffffffff0ffffaaaaff1511ffff80fff444f",
  "f0060ff191g10/8f0ff08f0ffc8fdff4000ff11ffff4888ff4084ff3f04ffffffff84g10/667e8fcc88fff",
  "fffafebfeffffff9fc88a8fcaff9fdd99fff88fcff8fa9fc8e88fd88fffffff8fc88c8fcff8cfc8f8ffc88",
  "c9fd9999fd99dffc888afdf899fd9998fcf8f8fc8b8cfccdcff1511ffffffff22f6g14/8a88fff51fffff0",
  "0fff040fff260g14/802fff20ffff88f9ffffffff7333ffffffffc888ff3ff2ff000fff14ffff0054ff445",
  "c9fffc0ffffffag11/dffff48fff8f9fff998fff809fffc09ffff08fff8fffffff9fff808ffff8cffff8ff",
  "ff809fffb3afffa3ffffffafff888fff848fff8fffffffeffffe"]

/-- Packed bitset 73 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask73 : Nat := sunMask% [
  "4f4444ffffff2f62f6ffffff1f4000cfcecc1f55f10ff000cfff441f40f00f480fffffff2f62220f40f0cf",
  "c8f80f40f0df55558fc8f81f40802f5f000f40000fff0f4f44544f445cff1f1fffffff3f3fffffffff1f1f",
  "1f9f9f9f3fff3f1fff1f9fffdf1f1f7f1f1f1fffffff1f1f1f1f1fffdf9fff1f1f1f9f1f1f1f5f9f1f5f9f",
  "3f1f1f1f1fff1f1f1f9f9fff5f5f5f1f1511ffffff3f33f7ffffff1f11119f9b991f15111ff111ffffff9f",
  "99f91f191fffffff3f33331f11f1df99f91f11119f1111ffffff1f51f17f5f551f11115f555f1f11115f55",
  "5d0f068fffffff3f33ffffffff3ff2af8f8a8f1f17ff0ff2ff8ffacf1f02ef8f8a8fffffffff66efffffff",
  "cf8aff0f028f9f139f2f62af1ff2ff2f1f8f0f028f0f068fffffff6f66ff0ff608ffffff2ff2feffffffff",
  "f319dfffdd1ff7192ff2fa8ff2481ff2680ffa0fffffff0ff2080ff2ffcffaf80ff208dff75d0ff288ffff",
  "ff2fff08fffffffff71f0ff2184ff65cffccc8ffffffffeafeffffffffc8c8ffcac8ffdddffff8c8fff8c8",
  "ffc8e8ffc8cfffffffffccccffc8f8ffc8ffffc8c8ffffffffc8c8ffc8c8ffdfc8fff8c8ffcccfffc8dfff",
  "ccdc2f2622ffffff2f22f6ffffff5f44449f9b991f15110ff0008ff0401f11718f888fffffff8ff8882f22",
  "f2cf88f82f2222df55553f73b31f40802f1f005ff5550f040f0ff0104f445c6f3e22ffffffff3af6ffffff",
  "7f3a22efbaaa7f3f336ffa22effaf2ffffff6f3a2fffffff6ffa226f3af2efbafa6f7e66ff3b3f6f7ee6ff",
  "faaaefbfaa6f3a227f3f3fff3a32ff7e7eg144/0f0c00ffffff2f2af6ffffffff08008f8a881f1d110ff80",
  "09ff9511f19710f080fffffff0f08000f08f0cf8ff80f0800ff19111f59913f6aa26f7f668f888f0f0c0f0",
  "f08104f4c5c1f1d11ffffff2f2ff6ffffff1f08f08f8a881f1d114ffc448ff840ff08600f080fffffff4f4",
  "c4f0ff8f0cf88f80f08009f19110f4880fffccf2f1f000f08000f0f0f1f1911cfccdc4ff444ffffffeffef",
  "effffff7ff666cffecc5ff55f6ff666cff44f5ff4644ffcffffffff4ff4445ff5f5cffcfc4ff444dff5554",
  "ff4c45ff5d56fff444ff4444ff44f4ff4545ff55dff1f51ffffff2f2af6ffffff3f2a628f8ac81f1f510ff",
  "a408ffa401ffb714f4e4fffffff0f0a40ff6ef6cf8af84f4e449f1b510f4ac03f6ae22f1f40ffffff2f2e6",
  "f0f0a506f6e7e0f1500ffffff2f33f6ffffff1f11008f9b88ffffff0ff1008ff9c8ff11600f190g15/11f0",
  "cf99ff0f1100ff11110f51801f51802f1f000f11000f150f0f11104f555c0ff600ffffff2ff2f6ffffff3f",
  "f2f28ffa881ff7110ff2008ff24f1ff2f0g12/0ff200ffffffcffaf85ff7559ff311ffffff3ff2f2ffff22",
  "1ff3111ff71f8ffa9f4ff65cg12/2ff2f6ffffffff00028f8a8f9f9d9bfff1138fff421f00622f2a2fffff",
  "ff0f000f2f22f2cf88fa0f0002df55578fc88a1f4082ff3ff2ffffff0f040f0f00124ff45e0f440fffffff",
  "2f62f6ffffff9fc8888fca881f55110ff000ffffff1f40600f4f0fffffff0f40000f40f0dfd9f90f4000bf",
  "73330f40801f4080afdf880f40000f440f1f511f6f667eff9d99ffffff3ff3f7ffffffff11119f9b991f15",
  "111ff111fff777ffffff1f191fffffff1f11111f11f1ffffffff1111ff11111f5f911f51913f1f111f11f1",
  "9f9d9f1f11115f555f9f5551ffffffaf62f7ffffff9f40418fcfc99f55f19ff1518ff0419f40618f484fff",
  "ffff8ff041ffffffcfc8f98f40419f51f1af62e3ffffffaf5f41ffffff9f5f5fff4051ef667f0f0440ffff",
  "ff2f22f6ffffff1f00f08f8ac85f55550ff0408ff0401f00600f084g13/0f00ffcfccfc0ff0409f11f1ff4",
  "4c41f40c02f1f400f0f400f0f4f0ff0506f667e1f1511ffffff3f33f7ffffffff11119ffb99ffffff1ff11",
  "19ff9d91f11711f191fffffff1f11111f1ff1df99f97f7777df55551ff1911ff1913f1f111f1111ff151f1",
  "f1f115f555g145/0f0400ffffff2f22f6g12/9f9b991ff5110ff0008ff040ffffff0ff80fffffff4ff4440",
  "f00f0ffffff0f00009f99990f40801f40f02f1f000f00000f040f1f1f114f445c0f0414ffffff2ffff6fff",
  "fff1f00148f8afc1ff5150ff0148fff54ffffff0f081fffffff0f0f14fff0f4cf88fc0f0014ffffff0f4f9",
  "41f40942f1f140f00140f041fff0f144f445cff8c88ffffffff26feg15/eccff1519fff408ffffffff26ff",
  "ff1d1fffffffff0408ff0ff8ff8cf8ff8c88ff1519ff4488ffcc88ff1ff8ff0408ff040fff445cff445cff",
  "1711ffffff3f33f7ffffff1f1f119f9b991f17111ff3119ff3511ff37g13/1f13119f9bf9df9bf95f57559",
  "f13f13f73b31f5f913f1f11g12/9f9b99dfdfddff0400ffffffff22f6fffffffff0ffffaaaaff1511ffff0",
  "0fff444ff0060ff191g10/0f0ff00f0ff88f8ff0000ff11ffff4080ff4080ff1f00ffffffff04g10/667e8",
  "fcc88ffffffafeafeffffff9fc8888fcaff9fdd99fff88f8ff8f89fc8e88fc88fffffff8fc8888fcff8cfc",
  "8f8ffc8889fd9999fd999ffc888afdf889fd9998fcf8f8fc898cfccdcff1511ffffffff22f6g14/8a88fff",
  "51fffff00fff040fff060g14/000fff00ffff88f8ffffffff3333ffffffffc888ff3ff2ff000fff04ffff0",
  "010ff445c8fff80ffffffag11/dffff48fff8f9fff998fff808fffc09fffe08fff8fffffff8fff808ffff0",
  "cffff8ffff809fff91afffa2ffffffafff888fff808fff8fffffffeffffe"]

/-- Packed bitset 74 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask74 : Nat := sunMask% [
  "g28/bbg16/ag12/bffffeg11/bbg11/efffffeg28/afffffeg17/bg23/bfffffbg11/bfffffffffbfffffb",
  "g17/bg13/bg27/bg168/eafffffffffbbg29/ag17/bbfffffffffeg11/affffffaaffffbfffffaafffffff",
  "ffbfffffbfeg22/eg54/effffaag12/afffefffffffafffabafffffffffeg41/eg10/eafefffffffffbeef",
  "feaeg10/ag12/eg21/eafbffefffffffeaffffffffeeg13/afffaeag32/bbg18/bg10/bbfffffffffbffff",
  "faaeg11/bfffbaffffaffffffaag10/bg10/bg11/eeeffffeg13/bg23/effbag28/bag17/afffffffeffff",
  "fefffbg19/afffafafffffffffag155/eag10/efeg10/effffffefffffffffbg13/bfffaeg11/bbfffag11",
  "/eeefffffffffbbg12/efffaag10/abg166/efeg10/eeg15/eeg11/eeg33/eeeg10/eg16/eefffffeg40/b",
  "eag23/bg20/effbffeefeffeffag11/bfffbg10/bg12/efffffffbg153/eg11/efefffffffffbfaffffbeg",
  "23/bg29/afffffffffbg59/afeg11/bffbg20/bffffffffaag10/ag11/effffffafafffffffffag29/afbg",
  "165/bg12/bfffbbbg10/bbg15/bbbfffffffffbfbfffbbg17/bg16/bg59/eg31/eg41/eg40/eefffffffff",
  "aefeg27/ag10/efeefffbg17/affffeg12/bfffffeefffffffffbffeffffeeffefeg42/bg29/bg77/bg165",
  "/eg30/eg16/eg13/effeefefffffffffeeeg10/eg12/effffefffeg163/bg51/bg17/bfbbffbffbg10/bff",
  "ffffbffffbg15/bfbbg22/bfffffffffbbg12/bbffbfbg10/bbg27/bfbbffbbfbg21/bbg28/bbbg153/eef",
  "ffffffffebg12/ag16/aag11/effffaefffffffffefbg12/bfffabffffbfbfffbbg12/bffffffffefeffff",
  "abbg20/eafeg15/eeeg10/bg11/eg17/bffffaffffaffbfffffffffbg16/bffbffbbg164/"]

/-- Packed bitset 75 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask75 : Nat := sunMask% [
  "g28/bg35/eg11/bbg17/eg28/afffffeg304/eefffffffffbg30/ag18/bfffffffffeg18/abffffbfffffb",
  "afffffffffbfffffbg24/eg54/effffaag12/bg15/abag51/eg29/ag11/ag49/effffffffeg18/afeg74/b",
  "fffffaaeg28/bbg10/bg43/bg26/bag28/bag35/bg23/ag11/ag155/eag12/eg17/eg27/aeg28/eeefffff",
  "ffffbbg12/eg15/abg168/eg40/eeg34/eeg122/efffffeg35/bg12/eg175/eg16/beg429/bg12/bg15/bb",
  "bfffffffffbfbg22/bg16/bg59/eg31/eg93/effeg38/effeg59/efffffeffeg667/bbg16/bffffffbg23/",
  "bg32/bg14/bffbg44/bg214/efffffffffeg13/bg29/effffaeg11/bg16/abffffbfbffffbg12/bg10/eg3",
  "0/eg15/efeg10/bg11/eg17/bg22/bg16/bffbffbbg164/"]

/-- Packed bitset 76 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask76 : Nat := sunMask% [
  "g28/bbg65/eg339/eefffffffffbbg29/eg18/bfffffffffeg18/aeffffbfffffaafffffffffbfffffffeg",
  "22/eg54/effffabg28/abg10/eg41/eg10/eeg12/eg16/eg12/eg35/efffffffffeeg17/eeg53/bg11/bff",
  "fffffffbfffffaaeg40/bg22/eefffffeg40/bbg28/bbg17/bg17/bg19/bg15/bg155/eg11/efeg45/eg31",
  "/eg27/eg181/eg40/eeg34/eeg10/eg23/eg41/ebg44/eg30/bg23/efffffffbg153/eg25/ag69/bg59/eg",
  "46/aeg10/ag18/eg11/eg29/eg167/bg16/bbg29/bg10/bfffffbbg17/bg16/bg59/eg31/eg82/eeffffff",
  "fffeefeg27/eg12/eeg45/eeg17/eeffffeg593/bg51/bg17/bfbbffbg13/bffffffbffffbg41/bfffffff",
  "ffbbg12/bbffbfbg11/bg27/bfbfffbbg23/bbg28/bbbg164/ebg12/bg34/eg10/efbg16/abffffbfffffb",
  "bg21/effffffbbbg20/effeg16/eeg10/bg11/eg57/bffbg168/"]

/-- Packed bitset 77 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask77 : Nat := sunMask% [
  "g28/bg30/bffffeg30/eg28/afffffeg41/bfffffbg21/bfffffbg59/bg168/eefffffffffbg30/ag17/bb",
  "fffffffffeg18/aeffffbfffffbafffffffffbg30/eg54/effffaag12/bg15/abag51/eg10/effeg11/eff",
  "eeg11/eg49/effffffffeg14/efffefeg74/bfffffaaeg11/bg17/ag10/bg22/eg20/bg26/bbg28/bbg35/",
  "bg23/bfbfffffffffbg155/eag12/eg10/eg30/bfffeg30/eeg10/bg12/efffebg10/eg169/eg10/eeg28/",
  "eeg33/eeeg10/eg16/effffffeg41/eg45/eg30/bg10/bg12/eg185/bg71/bg76/bg29/aeg10/ag60/eg18",
  "5/bg28/bbg10/bg24/bg16/bg59/eg31/eg41/eg41/eg53/eeg46/eg12/effffeeffefeg42/bg304/eg16/",
  "eg42/eg12/effffefffeg163/bg71/bbg16/bffffffbffffbg17/bbg22/bfffffffffbg13/bbffbfbg39/b",
  "fbbg27/bbg28/bbg155/efffffffffeg13/ag16/eeg11/effffaeg11/bg16/abffffbffffffbg23/effffa",
  "bg21/effeg16/eeg22/eg17/bg39/bffbffbg165/"]

/-- Packed bitset 78 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask78 : Nat := sunMask% [
  "g28/bg17/eg48/eg28/ag310/eafffffffffbbg29/eg28/eg18/eeffffbfffffaag40/eg54/effffag29/a",
  "bg10/eg41/eg11/afeg11/efffeg11/eg49/affffffffeeg17/afag64/bfffffffffbfffffaag41/bg10/b",
  "g11/eeg43/effbag28/bag31/efffbg23/ag11/ag155/eag10/efeg17/eg27/eg13/bg16/eeg27/eag180/",
  "eg28/eg12/eg34/eeg28/efffffeg41/eeg86/bg12/efffffffbg153/eg11/eg13/afffffeg123/afeg35/",
  "bfffffffffag10/ag60/ag184/bg29/bbg10/bg24/bg16/bg59/eg125/effeg38/effeg56/bffffffffeff",
  "eg44/bg107/bg512/bfbbg16/bffffffbffffbg15/bffbg32/bg14/bffbg104/bg153/eg10/eg13/bg34/e",
  "g12/bg16/abffffbfbffffbg52/bg30/bg52/bg16/bfffffbbg164/"]

/-- Packed bitset 79 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask79 : Nat := sunMask% [
  "g15/2g11/33efffefffff7fffffe7fffff7fff77feg27/bg12/7ffffffeff7abefffffffff6g11/77g299/",
  "bg27/bag11/efffffag11/bbg10/eg22/7fbfffeabfffffffffbg11/eeg14/effeffffffffaffag26/3fff",
  "fffffaffbffag14/effabg25/affag24/7f6ffag10/eeg10/eeg10/eeg17/eg10/eg47/eeffffeg12/efff",
  "feeffffefffffffffbg11/2fa2feg12/bfbbfffff7ff3fff3ffffaff3fb3ffefaabg10/bbfbfbbfffffbg1",
  "2/7f3ff3bf3fefbfefbffffff77fffe6fffffebfffffffeg23/7fbb3eefbbffffff7f7ffffeg12/6f3bbff",
  "fffff7ffbbf7f3bffffbbfeffffffff7f3f7g10/eefbfffef7f7fffff7fff3bg164/efeffeg12/eg11/2ff",
  "ffeffffff3f3fff3faeffffffff2ffeff3f3fffefeffeg18/3f6ffeeg29/bfffbfffffffefeffeffffffbf",
  "aafeefeefeg11/efffaffffaaffefeeg11/effffffffefaafeg12/bffbfeg18/efefffffbbbfffffffeg23",
  "/7fff7feffffffff77feffffefff77f7fff7f6g11/6ff7ff7ff7fffffffeg12/6ff7fefff7ffeg11/efff7",
  "ffff77g19/2feag11/a7fafeeffffffff6ffeffffff7ffffbff6f6effffffffaf7ag22/7f7fffeafffffff",
  "fbg11/efee7f6f6ag152/effebfffffff6ff7g11/afefffffffff77g10/37g19/6ff2bfffffffeffag12/b",
  "g10/3g11/77fffff7ffffag20/effag10/eeffefeg13/3fffffff3f7f7fff6abfffffffbffabfffffffeff",
  "ag14/afeabf7f6g19/7ffffa3g10/effffffffeffag14/effag23/eg17/bfffffbfffffbg14/effafffffb",
  "ffefffffeffeffeffeg16/bg12/3g10/bbffbfbbfffff7ffbffffffff7ffffffff3ffbffffffff3f33ff3f",
  "3bg16/3fff3fffff3ff3ffbfbg42/2g11/bffffeffffff7ffffff7ffff2ffff7b7fff6eg11/6g11/bg17/3",
  "g38/afaeffffffff3fa6feffffff3ff2febfaafffff7ff2ffefeffffffbffafe3fbg15/bfffffefeefefff",
  "fffffbffffffefeffffffffbffffffffeefffff6ffag12/bfffffffbff7g17/bffffffffbfffbfffffffff",
  "73g14/bf73bfbg26/3bffffbbfbfffffff77g10/7g153/bfbfbfffffff3g27/7f7fff3ffffbffffffff7g1",
  "1/7ff7ff7f33g14/bfbfbf3fffbf3f7fffbg14/7ff7f3f7g11/bfffffffbg17/bffbfffff7ff3fffbg13/3",
  "fbbbfffffff3fbfbffff3g20/bfffbffff3bfbffffffff7g10/bfbg11/bfffffffffbg31/bg27/bfbfff3g",
  "19/bffff7bfffffbfffffffff7f7g21/bfbfffffff3fb3ffffffff3fbf3fffbfffffffffbfff3ffff37fff",
  "fbg14/3f3bbfbfbbg16/3ffffff3bf3f7fbg21/bbbg151/afefbfffffffafebffffffffbfeabfefeg21/bf",
  "eaffeffeffffffffaffabfbg17/bfffbffffbbfffebbg15/efffeffbbfffffffffbfbg12/eg14/bfffffff",
  "7fffff3fffff7fffff7eg14/bfffffbfffffag13/3fffffffffefbeffbfffffff7fffffffffef7g49/eg11",
  "/bfffffafffbfffffffbfffbfbg21/bfbfffbfffffffag29/"]

/-- Packed bitset 80 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask80 : Nat := sunMask% [
  "g28/3efffffffff7ffffff7fffff7ffff7g42/7g12/efffffffff7g353/efffffag12/bg10/eg22/7fffff",
  "eabfffffffffbg12/eg90/bg53/7g15/eeg10/eeg29/eg58/eeg17/effffeeg60/3ffffbffffbfffffaabg",
  "10/bbg23/7ffffbg10/bfffffff7fffeefffffeg34/bfffffbbg28/3bg11/bg46/7g12/bg169/eg45/eg11",
  "/eg37/eg34/bfffffffffeffeg11/effeefeg15/affffafffffeeg11/eg29/bg22/effffffbg36/7g10/77",
  "g10/77fffff7g16/7g29/7g24/7ffff7g22/eag12/7fffeeg18/7fffffffff7g11/7ag22/7f7ffffbg23/e",
  "7ffffbg155/eg11/7g13/eg21/bg23/2bg23/bg29/7g28/ag30/3g11/7fff6abg10/abg28/abg28/a3g10/",
  "eg11/ag59/bg29/ag17/efffffeg29/3g16/bbg17/7g11/bg10/33g22/3g17/bg42/2g16/effffff7fffff",
  "f7ffff3ffffff7fff6eg11/6g70/eeg10/eefeg14/eeg11/eg11/efeg45/eg19/efffffffffeg23/7g17/b",
  "g23/7g17/3g29/3g17/7g204/7fffff7g34/7g54/7g11/bg34/7ffffffbg16/bbg11/bffff7g24/bg16/7g",
  "24/bg41/bg27/bfbg23/bfffffbg15/7f7g23/bfffffffffb3g10/bfbfffbg13/bffff3g22/3bbg28/3bg2",
  "8/bbg155/bfffffffffebg12/bg28/efffffeg11/bbg23/bffffbbfffeg17/effffffbbg24/eg22/7fffff",
  "3fffff7fffff7g41/3fffffffffeffeffbfffffff7g11/7g83/bg29/bg37/"]

/-- Packed bitset 81 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask81 : Nat := sunMask% [
  "g28/7ffffeg11/e7fffff7ffff7g42/7g10/eg11/6g341/eg17/eg53/eg23/eg56/7g87/7g58/eg59/eg17",
  "/efffffeg56/7fff7ffffeff7ff7ffeffeg36/7fffffff7fffffeg14/efffffeg38/eg11/7g17/6g11/7g2",
  "9/7g10/eefffffffff7g210/eg65/eg60/effefeg11/efffefffffeffeffeg11/eg50/eg45/7g18/efff7f",
  "fffff7g16/7fffff7g23/7fffff7g18/7g43/eg11/6g17/6g65/eg201/7g11/7g22/eg48/7fffff7ffffeg",
  "54/7g11/7ffffeg11/eg29/eg29/eg342/7ffff7ffffff7ffffeg11/eg542/7fff7g13/7g11/7fffff7ff7",
  "g20/7fffff7g77/7g17/7g11/7ffffffff7g29/7g11/7g144/7g47/7g17/7ffff77g19/7g32/7ff7g209/e",
  "g26/eg126/7fffff7g53/7g23/7g61/eg17/eg53/eg29/"]

/-- Packed bitset 82 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask82 : Nat := sunMask% [
  "g27/73ffffeg18/7ffff7g42/7g11/bg10/6g341/ag17/ag11/bg11/eg29/abg22/eg56/3g11/bg47/bg27",
  "/7g58/eg59/eg17/efffffeg44/bg11/3fff3ffffbff3ff3ffeffabg10/bffbffbg18/7f3ff3bf3fffbfef",
  "fffffff7fffff6fffffebg34/bbffffbffffff7f7g29/7ffbfffffbg18/bf7g21/7g10/bg194/3ffffefff",
  "fff3fffff3g11/3ffeff3g29/bg62/bfeeffefeg11/efffafffffaffeffeg11/eg29/bg20/effffffffbg3",
  "6/7g11/7ffffffeg10/7g16/7fffff7g23/7fefff7g18/7g40/bffaffeg26/6ffeffffffffbg32/bffffff",
  "ffbg11/effefffffag179/bfeg10/7g10/bg23/ag24/bg10/bg12/7fffff7g59/3g11/7ffffebg10/ag29/",
  "abg208/bffbffbffffffffbffffffff7ffffffff3ffbffffffffbff3ff3g23/3fffff3ff3ffbg75/7ffff3",
  "fffffb7ffffeg11/6g254/bfffbg31/bg27/bfffffffbg213/7f7fff3ffffbffffffff7g11/7fffff7ff3g",
  "18/bf3fffbfbg77/7g17/7g11/7ffffffff3g20/bfffbffff3bfbffffffff7g12/bg53/bg53/bffff7bfff",
  "ffbg11/7g61/bfffbffff3fffffbg14/3fffffbffbg23/3bf3fffbg199/bffbffeg23/bfffffeffeffffff",
  "ffaffag24/bffffbbffffbbg22/bbg47/7fffff7g11/7eg40/3g11/bg11/7g61/eg17/afffbfffffffbfff",
  "ffbg23/bfffbfffffffag29/"]

/-- Packed bitset 83 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask83 : Nat := sunMask% [
  "g28/7g17/7fffff7ffff7g42/7g12/efffffffff7g359/eg23/eg29/eg89/efffffeg17/eg29/eg24/7fff",
  "feg53/eg59/eg17/efffffeg60/7g16/eg36/7g28/efffffeg55/eg65/eg221/eg15/eg25/eg23/eg63/ef",
  "eg11/efffeg11/eg11/eg96/7g11/7ffffffefff7g23/7fffff7fffffffeg15/7fffff7g18/7g46/eg29/e",
  "g11/eg29/eg23/efffffeg204/7g22/eg54/7g59/7g11/7ffffeg11/eg101/eg71/eg17/efffffeg204/7f",
  "fff6ffffff7ffffeg11/eg101/eg11/eg11/eg47/eg29/eg65/7g17/7g29/7g17/7g389/7g29/7g11/7g19",
  "2/7g17/7ffff77g52/7g239/eg126/7fffff7fffff7g47/7g187/"]

/-- Packed bitset 84 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask84 : Nat := sunMask% [
  "fffeefffffff3ff6ffffffff7ff7aafffeff3ff7fb3g10/ebff6fabfffbg13/3ff6g17/77ffffffabfffbb",
  "bffffa3ff7bfffff6f7ff77ffffeffff7fbg19/7fffbg11/7f7fffbfffffff7f7f7f7f7g15/7f7g19/3f7f",
  "7fbfffffbfffffffff7fffff7fffffffff7f7f7g145/7f7eefffffffbfbbg16/baefbf7fff7ffeffbffaff",
  "ffffffbfabbfffffffff66g23/3ffbfeaafffffffbfbfff3fffaffff6efffffffffeefffffe7fffffffbff",
  "afefffffffff33bg12/3ffbffbffafe3ff26afffaag10/eba7ff6g20/bffabg12/efffffffff77f7ff2bf7",
  "ff67effeeg10/eefeg10/eeffeeg11/efffffefeffeeeg21/eeg22/eefeg11/efffeeeffeeeffffeffffef",
  "febfff6bffffffbfbbg12/6ffffffb7f3ffb3ffb2fbffbfb3fbbfbffaaag10/abb3f3ag18/7f3f7bfbbffb",
  "bfffbfff7fff7fff6efffffeffffffff7f3f7bffffffffbbffffffff7ffb3bffbbffff7f7b7ffbg16/3b3g",
  "10/bbb7f3bg17/bbf7g10/bffbffb7f3b7bff7f7ffffbg152/bffefbfffffffffefeg11/effffff3ffffb3",
  "fffffbfffffbffffb3ffeg11/efe3ffeg19/bbfffffbg10/ebffeg14/7fffffbfbfbbffffffffaffffffff",
  "fbffbfbffaaebbfbffbffffefbffafbffaeebbfeaefffffffffeeg24/bbbffbabffffffbfbffbffffffffe",
  "feffffbbfffffff7fffeg10/efeffffff7fffeefffffffff7g11/6ffffffee7ffeg11/6fe7ff7g17/7ff7f",
  "f7eeg12/7ffffffffeeffff7ff7fffffffff7bffffffffeag11/b6bffeeebg21/bfbff6e6fffffffff6ffb",
  "ff6eg17/b7bff7bfbfffbfbfffffbffffffff6e6fffffffff6e7f3fbf2bffffff3ffbfeg14/bbeeffffff3",
  "ffb3fbffbfeffb3ea3fbb6g15/bbg17/73bffffeebfffbbbfbfff3fb3bffff77g11/7ffffe7fffffff3ffe",
  "g11/bfaffffffbffffbbfffeffffbff3g20/afeg21/bffffffffbffbfbfffffa3ffb3bffff7fffffff7ffe",
  "7g13/3ffeg11/76fffffffbg21/6fbf2e2fffffffff26bf3fb6g17/77fbfeeag25/7fffff7ff67g147/bff",
  "fffffff3ff3g11/3ffffbbff7f77ff3ffffffff7ffffffff3ffbg10/33ff3f3bg17/bff3f7fffbffbffbfb",
  "g21/7ff7ffff7f7bfffffffff2g11/37bffeffbff77fffffb7ffff2ffff6a6bff6e6g10/2fbg21/7ffff72",
  "ebg11/bg15/a7fff6e7fffeeefffffff7feefeg18/7fffff7ffefffffefe7ffe6e7g17/7g26/efeg11/e7f",
  "ef6effff6f7fff7ffffe7effbfbfffffffffb7g17/bffffffff3ffb3fbffbfb7f337f7ffb3fffffffff33b",
  "bbfbg21/3ff3bffffbbbbfbffb3f3fffffffff7fff7f7f777g145/bfff2g12/eg18/bff77b7ffe2fbffffa",
  "ffffff3fff3g10/6feff26g20/3f76aabffffbbffffa3f262aff666f7fff7f7ff6fe3f6fbfffffff3g11/3",
  "ff3bfffebff3ff7ff3ffbbfbg11/3f6bbg11/bffff3g20/bf6fbfbffbbfffffff3fe3bffff7ffffffff7f6",
  "7ffffffbfffffffffbg31/bg15/7f3fffffffff37bbff3g19/bbff77bfffffbbffbffbff3f3bff7f7g10/7",
  "ffffffbfffffffffb3ffffffff3fffbbffbffb3f77fbbfffbg10/3g16/3bbfbfbbg19/bff73bbbfffbbffb",
  "g18/bbg151/bfffabffffffbfebffffffffbffbabffefffbffffbfffeafffffffbfeaebfffeefffffffffe",
  "abg22/bbfbffbbffffbbbg14/efeffffabfffeg17/effeg14/efeeffff7fffff3ffffffaffff6ag14/afbf",
  "ffag19/3bg10/bbffbffbff3f3fff7fffffff7g151/"]

/-- Packed bitset 85 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask85 : Nat := sunMask% [
  "g28/bbg11/bg65/bg16/bfffffeg41/bg262/eefffffffffbg18/aeg10/efffffag22/eg24/bffffebafff",
  "ffffffbfffffffeffffeeg16/eg23/bbg22/affffffeg22/eg24/bg28/abfffffffffeeg10/effeg10/eef",
  "feeg11/efffffffeffffeg21/eeg22/effeg11/efffeeeffeeeg17/efffffffffbg23/bffffffbeffffbff",
  "ffbfffffeeeg11/bfffbag23/bg22/eefffffeg10/bg11/bg12/bfbffbbfffffffbg39/bg17/bg19/bfffb",
  "fbfffffffffbg169/eg23/bg17/bfffeg17/eg37/efffeg24/bfffffffffbg12/bffffaaffffbffbffffff",
  "fffafbffaffbfffeg10/eg30/bg10/bg11/effffffbbg24/eg11/eg21/efffffffefffeg43/eg64/eg52/e",
  "g17/bfffffbg23/eg18/bg40/bfffffbfffffffbg64/bg22/eg23/bg13/bfffffffffbg47/bg106/eeg10/",
  "ag29/eg185/bg30/bg40/bffffffbg17/bg16/bg59/eg29/efeg41/eg39/eeeg12/eg27/efffffefeffffe",
  "eg59/effffeeffffeg17/bfffffffffbg18/bg17/bfbffbg23/bg253/eg30/effeeg24/eg12/efffeefffe",
  "g163/bg71/bbg23/bffffbg17/bbg22/bfffffffffbg13/bbffbg41/bfbfffbbg23/bfbg27/bbg155/eg23",
  "/abg11/bfffeeg11/ebfffeefffffffffefbg22/bffffffbg21/efeffffabg24/eg16/eeg17/effffeg17/",
  "bfffag35/bffbffbfbg163/"]

/-- Packed bitset 86 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask86 : Nat := sunMask% [
  "g12/7ff6g11/7fbfffefffffffbg15/6fbg18/7ff7g17/77ffffffbg11/bfff7ffffffff7ff77g298/eg11",
  "/bg17/ag17/ag23/eg23/3fffffag23/eg56/bfffffbfffff3fff7g43/bg27/7g16/eg11/eg29/eg11/eg4",
  "7/eg17/efffffeg29/bg26/bfffbfbffbff3ffbfffffeg11/bffbffbg18/7f3ffbg23/efffffeffffffff7",
  "g23/7ffbbbfffbffffff7bg33/bfb7ffbg20/7g16/bg15/bg169/eg23/bbg11/bffffb7g14/eff3g22/bg6",
  "9/bfbfffag17/afbfffefbfffeg11/eg29/bfbg27/bbfffffff7g23/7ffffeg21/effffffff7ffeg11/6ff",
  "7ff7g17/7ff7ff7feg27/7g23/ag11/b7ffffeg23/bfffffeg35/b7ffffbg23/e7g13/7g11/7ffbg35/bff",
  "fff3fbg41/bg21/7fffff77g16/effffffff7g14/bfag11/bfffffffffbg23/ag23/bg24/7fffff7g28/eg",
  "12/7g29/7ffffeg11/eff3g23/bffeg194/7ff3g11/3fffffbg17/7g23/3ff7ffbg17/bff7g56/2g11/bg2",
  "3/3fffffb7bfffeg11/6fbg27/3fbg39/effffffff7ffefeg27/efffffefffffefe7g17/7g26/eg19/efff",
  "f7f7fff7g49/bfffbg31/bg23/bg11/bg173/bg39/7fffffffbffffbffffff7g14/7g26/7ff7g13/bg12/7",
  "fff7g19/7g20/bffffffffbfffbfbg11/7g20/3g20/bg20/7g66/bg30/bg27/7g18/7g34/bffffffff7g10",
  "/bfffffbbfffbg10/7g17/bffbffbg23/3fbg195/bffffffffbffbbg25/bffffffffeg11/ag23/bbffffbg",
  "29/abg24/eg22/7g17/7ag40/7bg17/bffff7g11/7g151/"]

/-- Packed bitset 87 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask87 : Nat := sunMask% [
  "g12/7g23/7g41/7g21/7g29/7f7fff7fffffffff7g25/bg11/7g13/7f7f7fff7g17/7g19/3g39/7g147/7f",
  "feg10/bg17/bag17/ag10/eg11/76g29/bg10/bfff7ffffffff6g10/eg56/e7fff7ag16/bag52/7fffffbf",
  "ffffffffeeg10/effeg14/eeg11/efffffefefffeg49/eg15/efefffefffffeffffeg17/bg23/bfffbffff",
  "fbffbff3fbbffffeeg11/abf3fbag18/7f7ffbg10/bfffffff7g10/effffffff7g13/bfffffffff7ffbfff",
  "fbbfffffffbg20/7g12/bff7fbbg20/7g13/bffb7f7bfbfffffffffbg169/eg18/bffffbbg11/bffffbg15",
  "/efebffeg19/bg18/bffeg164/7g16/effffff7g26/efffffffefffeg11/6feg24/7ff7feg21/eg28/eg13",
  "/7fffeeg23/bffffef7g16/eg23/bg23/eg65/bfefff3fbffff7g36/bg18/7fffbffff77g16/effffffff7",
  "g14/bffffffffbffffbbffffffffbff3g20/ag43/b3ffb3bffff7g25/7g15/7g33/6e7fffffffff76ff3fb",
  "6g18/7g31/7ffffffff7g148/bfffffffff7g14/bg46/3bff7ffbg34/bg54/77fffeg18/7ffff6fffffef7",
  "g40/7g34/6fffffeeffffffff7ffffeg18/7ffffffffefffffefe7ffe7eg18/7g41/7fef7effff7f7fff7g",
  "21/bg39/7f3g21/bg35/bfbfff3f3g17/7g187/7g36/eg24/7ffffeg24/7fff7ffffffeff6g21/7ff7ffff",
  "efff7g25/6g18/7g38/7feffffff7g10/6g77/77bbff7g24/7g16/7g35/bfffffffff7fffffffbffbbffff",
  "bbg31/bbbfbfbbg23/3fbffffffffbg18/bbg175/bfffbfffeg12/effffffffbffag17/abg23/bg34/abg2",
  "4/eg35/efffffag14/bfffffbg19/7bg20/3f7g11/7g151/"]

/-- Packed bitset 88 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask88 : Nat := sunMask% [
  "g28/bbg29/bg40/7g18/bg16/7g297/7eg10/bbg29/efffffag11/bbg34/3ffffeabfffffffffbg12/eg72",
  "/7g17/bg53/7g15/eeg10/eeg29/eg11/eg46/eeg17/effffeeg28/bbg30/3ffffbfbffbffbffaabg11/bb",
  "ffbbg18/7ffffbg10/bfffffff7fff6efffffeg35/bfbffbbg28/3bg17/bg17/bg19/bff7fffff7ffffffb",
  "g167/efeg41/bfffeg37/bg21/eg24/bfffffffffeg12/bffffaag17/afbffaffbfffeg41/bg22/effffff",
  "bbg46/7g11/7g47/7fffff7g29/7g35/b7bffeeg28/7g14/bg27/bg13/bfffffffffeg161/eg23/bfag21/",
  "bg47/bg30/7g28/eg46/2eg10/bg30/eg197/3g11/7ffffbbg17/7g11/bg10/bfffffbbg17/bg16/bg42/3",
  "g11/bfbffeffffff7ffffff7ffff3ffff7f7bff6g14/bg41/bg26/eeg10/eefeg27/eg11/efeg45/eg18/7",
  "effff7fffff7g22/7g40/77g47/7g16/7g205/7fffff7g34/7g46/7fffffff7fffffffff7fbg22/7g11/7f",
  "fffffbg15/7bbg11/bffff3g24/bg16/7g24/bg41/bg27/bfbbffbg24/7bg15/7fffff7g19/bfffffffffb",
  "3g12/bbffbg13/bg27/bfbfffbbg23/3bg28/bbg165/ebg11/bbg28/efffffeg12/bg22/bfffffbbg21/ef",
  "fffffabg24/eg14/effeg10/3g33/bg20/bg14/bffbff7fffff7fffffff7g151/"]

/-- Packed bitset 89 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask89 : Nat := sunMask% [
  "fff77g10/bg12/3afffffffff7fffff77fffff7ffff7g31/afffbfeffff7ffffbffff7ffefffffbfff7feg",
  "11/eg297/ebg40/6fffffeg22/e6g17/effffbfffffeabffff7ffffbg30/e7g46/efffffefffffeg11/abg",
  "16/abg10/eg24/7g15/eeg10/eag10/eg18/eg16/eg41/eeg17/eg10/eg23/6eg18/bg11/3fffff7fffbff",
  "fffaag11/abfffffffffbg11/7f7ffffbg10/bg11/6efffffeg34/7ffaffbag28/3ag11/afbg15/efeff3f",
  "fffffefffffefeffffffff7effff7fffff3afag153/eg11/efeg45/eg11/efbg15/efefffffbg11/efffff",
  "ffffefffffeg18/bfffffffffeffeffffffffbfffffeefeg15/efbffaffeffeeg10/eeg10/affefffafaff",
  "fffffffbfffffeg16/efffffbbg11/77g12/eg10/7g10/77g10/77ffffffeg15/7g19/efffffffff7fffff",
  "7g17/77ffff7feg20/3bg10/3f7ag15/e7fffff7fffffffff7g12/affff7ffffffffafffffeff7ffffffaf",
  "fff7efeffbg12/e7fff3a7ag153/eg11/6g13/afffefeg10/7ffff77ffff7g17/23bg11/eg10/7bfffffff",
  "ff7feg16/7g28/afeg14/eg30/ag10/aag13/bfffffaff7g11/7efeg20/aag47/7fffff7g59/7fffff7g23",
  "/7g23/3g10/7ffbffbg12/7fffff7g11/bg10/b3fbff77fbg14/3ffbffffffff77ffffbffbff7g24/7g11/",
  "2g13/bffeffffff7ffffff7ffff6ffffff7ffffeg11/67bg15/bfffffffbg17/bg26/eeg10/a6feg14/baf",
  "ffff7fffff6g10/eefeff3bg16/77fffffffefffafeff3ffffffeg10/bfffff7ffeff6ffffff2feg21/7g1",
  "7/bg11/7g11/7g17/3g29/3g13/bfff7fffff7g305/77g21/7f7g10/77fffff3fffff7fffffffff3g11/bf",
  "fffff7g11/bbg11/bfffffffffbffffff7g10/3g13/bg40/73g27/bfbbfffffbffbffbffffbbfffffffff7",
  "bg15/77ffff7f7g16/73fffffffff33g10/3f3bffbfbg10/73ffff77g21/bbbffffffbg21/3bfff7g24/bb",
  "bg153/ebfffffffffebg10/efbbg23/bfffefffffeg11/bbg12/bfffabffffffbfffbbfffeg17/effffffb",
  "bbg10/7fffffffff7g31/3fffff7fffff7g17/7fffffffffbffbffffffff7f7bg14/bffbff7fffff7fffff",
  "ff7g113/bg37/"]

/-- Packed bitset 90 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask90 : Nat := sunMask% [
  "g28/bag59/efffffeg339/ebg40/eg28/eg18/effffbfffffeabg40/eg59/eg29/abg10/eg52/ebg10/eg3",
  "5/eg115/bg11/bfffffffffbfffffaag41/bg10/bg11/eeg43/efffbg28/bag13/bg17/eg27/eg11/ag155",
  "/eg13/eg45/eg13/bg15/efefffffbg21/eg181/eg41/eg35/eg77/ag59/afffffefffffffffbg31/bg153",
  "/eg11/eg13/ag46/bbg11/eg69/afeg45/ag10/ag20/eg39/ag215/bg10/bg23/bg17/bg174/eg10/eeg40",
  "/effffffbg41/eg10/bg11/effffffag588/bg69/bfbbfffffbffbffbffffbg11/bg328/ebfffffffffebg",
  "10/eg36/eg12/bg12/bfffabffffffbfffbbg21/efffffffbbg92/bffbg11/bg14/bg171/"]

/-- Packed bitset 91 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask91 : Nat := sunMask% [
  "g28/7efffffffff7ffffff7fffff7ffff7g42/7g12/efffffffff7g13/eg339/efffffeg23/6g29/eg41/e",
  "7g52/eg17/eg54/7g16/eg11/eg29/eg77/eg35/eg30/7g16/eg11/eg53/efffffeg37/efffeg29/eg11/e",
  "g29/efffffefefffffffffeg11/efeg153/eg13/eg45/eg11/eg37/eg47/eg15/efeg15/eg11/eg11/eg35",
  "/eg35/77g12/eg10/7g10/77g10/77g22/7g29/7fffff7g18/7ffffffeg35/eg59/eg23/eg23/eg153/eg1",
  "1/7g13/eg21/77g22/6g13/eg40/7g28/eg47/eg11/eg227/7g35/7g23/7g35/7g35/7g11/6g23/7ffffff",
  "7ffff6ffffff7ffffeg11/eg71/eg11/6g17/eg11/eg11/eg47/eg29/eg443/77g34/77fffff7fffff7g28",
  "/7g41/7g143/7g23/77g10/7g12/7g17/7ffff77g52/7g239/efffffeg84/7g95/7g187/"]

/-- Packed bitset 92 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask92 : Nat := sunMask% [
  "g28/3ag16/7fffff7g36/eg10/7g376/efffffeg53/abg40/e7g52/eg18/bg28/eg24/7g16/eg11/ag29/e",
  "g59/eg17/eg66/3fffff7g10/ag36/7ffffbg23/efffffeg37/bfffbg29/bg13/bg57/bg155/eg11/efeg4",
  "5/eg37/bg46/bg12/eg15/efeg15/efbfffffefffeg25/eg15/bg29/bg12/7g12/eg10/7g10/77g10/77g5",
  "2/7g24/7ffff7g36/7bg22/7g36/bg15/bg23/e7ffffb7bg153/eg11/7g13/afffefeg21/7g18/bbg11/eg",
  "69/ag47/ag71/ag143/7g23/3g35/7g11/bg17/7g77/3g13/bfffffffff7ffffff7ffff7ffffff7g18/bg2",
  "3/bg45/eg11/6feg27/eg11/efefffbg25/eg15/eg19/efffffffff2g23/7g89/7g17/7g347/7ffffffbg3",
  "4/7g24/bg16/7g24/bg41/bg29/bbfffffbfffffbg15/7bg16/7g24/bg10/3g12/bbg16/bffff7g24/bfff",
  "fffbg21/3bg28/bbbg154/bg10/bg12/bg28/efffffeg12/bg12/bg15/bbg28/bbbg52/3fffff7g36/bg10",
  "/7bg34/7g151/"]

/-- Packed bitset 93 in the quad geo8r02pos x certificate. -/
noncomputable def certificateQuadGeo8R02PosXMask93 : Nat := sunMask% [
  "g29/efffffffff7fffff77fffff7g42/effff7g12/efffffffff7g13/eg339/6g59/eg41/e7g125/7g172/",
  "eg30/7fffff7g10/eg65/efffffeg37/eg33/eg41/efffffffefffffffffeg11/efeg153/eg13/eg45/eg3",
  "1/eg17/eg15/eg31/eg45/eg25/efffffeg51/77g12/eg21/77g10/77g42/efffffffff7g23/77ffff7feg",
  "35/eg59/efffffeg17/eg177/eg11/7g13/eg16/7ffff77g23/7g12/eg10/7g12/eg45/efeg45/eg31/eg9",
  "3/7g113/7g29/7fffff7g95/7g35/7ffffff7g11/7g17/7g70/eg11/6g29/7g35/7g23/eg29/6g443/77g3",
  "4/77fffff7fffff7g28/7g41/7g65/7g59/7g17/7ffffff7g16/77g10/7g29/77ffff77g52/7g245/eg84/",
  "7g47/7g23/7g23/7g35/7g151/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R02PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R02PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R02PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R02PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R02PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R02PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R02PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R02PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R02PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R02PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R02PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R02PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R02PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R02PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R02PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R02PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R02PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R02PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R02PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R02PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R02PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R02PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R02PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R02PosXMask23
private noncomputable def m22c450 : Nat := certificateQuadGeo8R02PosXMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R02PosXMask25
private noncomputable def m23c0 : Nat := certificateQuadGeo8R02PosXMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R02PosXMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R02PosXMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R02PosXMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R02PosXMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R02PosXMask31
private noncomputable def m28c0 : Nat := certificateQuadGeo8R02PosXMask32
private noncomputable def m29 : Nat := certificateQuadGeo8R02PosXMask33
private noncomputable def m30 : Nat := certificateQuadGeo8R02PosXMask34
private noncomputable def m31 : Nat := certificateQuadGeo8R02PosXMask35
private noncomputable def m32 : Nat := certificateQuadGeo8R02PosXMask36
private noncomputable def m33 : Nat := certificateQuadGeo8R02PosXMask37
private noncomputable def m34 : Nat := certificateQuadGeo8R02PosXMask38
private noncomputable def m35 : Nat := certificateQuadGeo8R02PosXMask39
private noncomputable def m36 : Nat := certificateQuadGeo8R02PosXMask40
private noncomputable def m37 : Nat := certificateQuadGeo8R02PosXMask41
private noncomputable def m38 : Nat := certificateQuadGeo8R02PosXMask42
private noncomputable def m39 : Nat := certificateQuadGeo8R02PosXMask43
private noncomputable def m40 : Nat := certificateQuadGeo8R02PosXMask44
private noncomputable def m41 : Nat := certificateQuadGeo8R02PosXMask45
private noncomputable def m42 : Nat := certificateQuadGeo8R02PosXMask46
private noncomputable def m43 : Nat := certificateQuadGeo8R02PosXMask47
private noncomputable def m43c0 : Nat := certificateQuadGeo8R02PosXMask48
private noncomputable def m43c450 : Nat := certificateQuadGeo8R02PosXMask49
private noncomputable def m44 : Nat := certificateQuadGeo8R02PosXMask50
private noncomputable def m45 : Nat := certificateQuadGeo8R02PosXMask51
private noncomputable def m46 : Nat := certificateQuadGeo8R02PosXMask52
private noncomputable def m47 : Nat := certificateQuadGeo8R02PosXMask53
private noncomputable def m48 : Nat := certificateQuadGeo8R02PosXMask54
private noncomputable def m49 : Nat := certificateQuadGeo8R02PosXMask55
private noncomputable def m50 : Nat := certificateQuadGeo8R02PosXMask56
private noncomputable def m51 : Nat := certificateQuadGeo8R02PosXMask57
private noncomputable def m52 : Nat := certificateQuadGeo8R02PosXMask58
private noncomputable def m53 : Nat := certificateQuadGeo8R02PosXMask59
private noncomputable def m54 : Nat := certificateQuadGeo8R02PosXMask60
private noncomputable def m54c0 : Nat := certificateQuadGeo8R02PosXMask61
private noncomputable def m55 : Nat := certificateQuadGeo8R02PosXMask62
private noncomputable def m56 : Nat := certificateQuadGeo8R02PosXMask63
private noncomputable def m57 : Nat := certificateQuadGeo8R02PosXMask64
private noncomputable def m58 : Nat := certificateQuadGeo8R02PosXMask65
private noncomputable def m59 : Nat := certificateQuadGeo8R02PosXMask66
private noncomputable def m59c0 : Nat := certificateQuadGeo8R02PosXMask67
private noncomputable def m60 : Nat := certificateQuadGeo8R02PosXMask68
private noncomputable def m61 : Nat := certificateQuadGeo8R02PosXMask69
private noncomputable def m62 : Nat := certificateQuadGeo8R02PosXMask70
private noncomputable def m63 : Nat := certificateQuadGeo8R02PosXMask71
private noncomputable def m64 : Nat := certificateQuadGeo8R02PosXMask72
private noncomputable def m64c0 : Nat := certificateQuadGeo8R02PosXMask73
private noncomputable def m65 : Nat := certificateQuadGeo8R02PosXMask74
private noncomputable def m66 : Nat := certificateQuadGeo8R02PosXMask75
private noncomputable def m67 : Nat := certificateQuadGeo8R02PosXMask76
private noncomputable def m68 : Nat := certificateQuadGeo8R02PosXMask77
private noncomputable def m69 : Nat := certificateQuadGeo8R02PosXMask78
private noncomputable def m70 : Nat := certificateQuadGeo8R02PosXMask79
private noncomputable def m71 : Nat := certificateQuadGeo8R02PosXMask80
private noncomputable def m72 : Nat := certificateQuadGeo8R02PosXMask81
private noncomputable def m73 : Nat := certificateQuadGeo8R02PosXMask82
private noncomputable def m74 : Nat := certificateQuadGeo8R02PosXMask83
private noncomputable def m75 : Nat := certificateQuadGeo8R02PosXMask84
private noncomputable def m76 : Nat := certificateQuadGeo8R02PosXMask85
private noncomputable def m77 : Nat := certificateQuadGeo8R02PosXMask86
private noncomputable def m78 : Nat := certificateQuadGeo8R02PosXMask87
private noncomputable def m79 : Nat := certificateQuadGeo8R02PosXMask88
private noncomputable def m80 : Nat := certificateQuadGeo8R02PosXMask89
private noncomputable def m81 : Nat := certificateQuadGeo8R02PosXMask90
private noncomputable def m82 : Nat := certificateQuadGeo8R02PosXMask91
private noncomputable def m83 : Nat := certificateQuadGeo8R02PosXMask92
private noncomputable def m84 : Nat := certificateQuadGeo8R02PosXMask93

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [267835, 69629, 52555, 100643, 78788, 93971, 94238, 149, 69332, 66902, 208157, 266350, 78961,
    45775, 53422, 248, 34471, 264, 124464, 94404, 161391, 104048, 42540, 10230, 37652, 205437,
    280290, 26872, 66344, 79008, 129693, 499, 315970, 282302, 128537, 27788, 10473, 79035, 111559,
    157831, 100752, 293187, 217531, 221356, 70036, 220378, 311419, 254641, 303769, 303788, 37859,
    27604, 115574, 180223, 37740, 115499, 205522, 11481, 64605, 302495, 210891, 128626, 79631,
    129899, 79956, 269913, 48946, 10888, 103196, 277867, 80613, 103242, 312129, 104235, 70445,
    11400, 39433, 196106, 70510, 299127, 35137, 189120, 80156, 80179, 938, 70423, 70686, 115747,
    229068, 1817, 44759, 115728, 11271, 129816, 357204, 140033, 312841, 34988, 11570, 95081,
    299085, 1037, 301782, 220339, 222539, 80284, 94678, 95468, 68465, 299118, 28703, 284660,
    185753, 268140, 43772, 222010, 45305, 53673, 220129, 196119, 1198, 12079, 95428, 39157,
    176846, 39662, 104440, 147420, 61734, 169597, 158237, 35211, 101570, 107956, 266647, 150853,
    70594, 79969, 49644, 286170, 96144, 112612, 142847, 111579, 101660, 268112, 97433, 286913,
    36188, 229408, 266949, 303926, 303939, 2663, 115976, 54148, 82935, 4020, 63367, 117425, 13144,
    71912, 217666, 196443, 130452, 142284, 164215, 81511, 367316, 67469, 80851, 123659, 211910,
    167388, 130267, 130537, 269937, 304124, 272513, 63743, 198295, 239754, 210969, 54773, 303913,
    36151, 46785, 62184, 136656, 103568, 168494, 303995, 127429, 82892, 177966, 271554, 270893,
    319425, 187092, 2036, 179449, 312180, 112692, 101198, 2165, 50507, 17760, 367341, 279326,
    81360, 164453, 300426, 178789, 12453, 243745, 35637, 243662, 50107, 331057, 108974, 97641,
    29864, 316699, 107381, 152217, 116454, 127838, 290180, 229665, 127442, 136801, 228251, 262350,
    261965, 159242, 280099, 304326, 55718, 304438, 304768, 72468, 3151, 159280, 294578, 243881,
    278170, 40997, 367351, 236715, 132012, 16940, 55123, 300541, 4512, 273170, 118125, 84967,
    102219, 152664, 179578, 304565, 102224, 268449, 144405, 304623, 220857, 199952, 56201, 147263,
    303974, 200787, 116071, 288068, 96213, 180430, 169866, 229376, 301881, 344046, 29539, 29556,
    163995, 81257, 209062, 250283, 116246, 97540, 163116, 167042, 197392, 2796, 237073, 52976,
    71361, 35610, 40077, 109712, 107940, 253973, 304268, 242339, 236635, 181309, 96597, 304067,
    130072, 301625, 209595, 209609, 116787, 304101, 273003, 74343, 233714, 217820, 243814, 159213,
    188450, 304409, 101971, 97719, 102019, 357176, 362118, 299274, 243344, 131828, 304757, 362050,
    45531, 56368, 304492, 367362, 84737, 243897, 241307, 72504, 153284, 137402, 229563, 312200,
    206021, 206648, 84859, 367384, 4655, 221224, 53146, 186023, 48932, 272955, 304876, 30213,
    144182, 304543, 320084, 131136, 107550, 304902, 179598, 101476, 304602, 56461, 108859, 49021,
    132360, 15821, 85194, 309063, 346283, 65689, 85228, 199931, 83879, 83914, 303221, 143622,
    62419, 83969, 117871, 84031, 252940, 117236, 82759, 266689, 147284, 170125, 286932, 310183,
    300604, 188444, 13159, 221392, 221361, 130517, 304090, 131588, 304710, 73215, 40188, 101984,
    261615, 82564, 212302, 180923, 107424, 304426, 65364, 53085, 347841, 236686, 351912, 73498,
    304469, 102144, 73630, 241359, 326644, 243910, 66807, 68716, 286241, 4624, 167181, 244106,
    255944, 344151, 149077, 108436, 304889, 190223, 162365, 171011, 117167, 123851, 181152,
    102311, 294724, 208952, 30391, 322242, 317821, 50289, 211660, 101160, 221481, 108009, 137029,
    136843, 4155]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [242375, 140406, 335601, 166859, 98013, 118076, 30025, 64197, 209286, 313005, 301994, 3487,
    153361, 196653, 84078, 305071, 85897, 305077, 367403, 367415, 190655, 305126, 362294, 295208,
    300748, 212930, 221550, 43374, 268747, 292827, 305174, 351758, 118246, 293043, 44396, 190860,
    139608, 367424, 118279, 367453, 213010, 194486, 288485, 237255, 282887, 315800, 305244,
    309332, 274121, 242489, 227041, 237470, 310932, 218729, 18913, 258585, 365688, 256245, 138898,
    113982, 56897, 234095, 344453, 295632, 133453, 323102, 344476, 182277, 218822, 295666, 202002,
    114045, 367464, 305485, 62562, 367484, 305494, 213568, 305529, 141250, 137967, 6615, 295830,
    19678, 344628, 195572, 305593, 367492, 263144, 133710, 230647, 305701, 223946, 367511, 114200,
    211237, 87296, 145997, 230660, 207111, 263309, 244992, 367530, 102488, 202586, 367549, 159610,
    367559, 280191, 274827, 367572, 323499, 291056, 367598, 318117, 153789, 182928, 306106,
    367614, 269117, 306124, 74870, 354029, 47399, 74992, 360573, 6917, 306156, 306172, 341687,
    316334, 99009, 311357, 288977, 191712, 362919, 253216, 367623, 367639, 306284, 296486, 228653,
    119330, 245312, 367653, 183137, 320940, 306307, 187878, 251697, 75353, 67770, 32710, 21111,
    164996, 306329, 296569, 367664, 306341, 317158, 267423, 367692, 253342, 47443, 231319, 306384,
    367698, 367715, 231330, 58314, 367740, 367757, 183347, 88705, 168993, 176396, 306437, 367764,
    359421, 21777, 154525, 33006, 194821, 202869, 58652, 363080, 21829, 366015, 367776, 367805,
    270690, 172882, 306518, 306531, 321719, 114406, 21975, 306549, 275447, 306560, 89087, 306601,
    99161, 58893, 367820, 257155, 99199, 33162, 364737, 22252, 343197, 367828, 306643, 22648,
    199061, 120338, 106507, 313994, 367842, 364822, 326107, 354563, 227447, 306949, 238041,
    108188, 314090, 307001, 120632, 328596, 106563, 367858, 307008, 59398, 367885, 307043, 51644,
    188930, 241634, 59566, 367890, 23274, 280876, 367912, 194912, 307126, 367925, 322282, 367949,
    367959, 367981, 346199, 8858, 367992, 162697, 318557, 194933, 307158, 192867, 194983, 188977,
    307221, 199330, 334542, 269297, 179996, 232108, 90640, 307280, 307353, 307375, 307386, 368014,
    99719, 368021, 360131, 108656, 297407, 68052, 91047, 307445, 368037, 368063, 361106, 99780,
    225451, 106650, 102869, 321147, 297536, 47734, 307519, 368065, 307548, 297589, 346165, 208426,
    286555, 307909, 330647, 174761, 232675, 156771, 111117, 91914, 307939, 174820, 368093, 307971,
    238617, 24939, 254243, 156855, 148422, 308003, 156898, 342664, 326235, 77996, 368096, 368120,
    368129, 358913, 174977, 368154, 175014, 368175, 238783, 25164, 227623, 336929, 92408, 368176,
    246687, 259975, 368204, 257936, 308140, 122154, 308149, 342824, 25273, 60765, 204409, 69317,
    368219, 242072, 308160, 366588, 287875, 366619, 60867, 281358, 368225, 92606, 366640, 308236,
    368254, 277305, 342958, 308309, 366751, 319956, 122415, 252602, 25628, 350092, 135241, 308350,
    308422, 308438, 25763, 102928, 368260, 308451, 298408, 280718, 265905, 298474, 138533, 135483,
    138565, 277476, 308602, 148568, 93315, 267611, 354374, 48067, 308668, 217211, 93447, 135866,
    93503, 242797, 93506, 368273, 100451, 34208]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 93949, 114800, 10001, 93932, 26628, 45163, 105, 260653, 42621, 34491, 43855, 34656,
    109197, 94129, 188, 10212, 199, 161243, 115380, 52613, 235276, 412, 34518, 78803, 125509,
    10271, 68234, 38849, 103100, 124454, 69957, 53642, 486, 94353, 45357, 106965, 34690, 104116,
    48228, 195236, 107829, 311045, 94127, 94454, 139921, 27319, 311029, 189514, 27480, 312118,
    185736, 95088, 199474, 269873, 70172, 166973, 368301, 112131, 311066, 12102, 66374, 285636,
    287347, 150382, 80269, 109254, 53502, 158260, 247819, 34583, 222018, 39495, 315703, 70780,
    112569, 158930, 142781, 104547, 299060, 254480, 95622, 150899, 95678, 104298, 35027, 150788,
    39126, 150715, 205837, 193461, 163898, 28410, 129916, 161375, 12269, 200812, 220158, 255636,
    95944, 31179, 53966, 293943, 35185, 11126, 101069, 28368, 12010, 150892, 123236, 79941, 35262,
    63706, 11252, 28569, 105261, 11532, 167019, 271379, 195268, 103543, 101129, 331694, 205891,
    290805, 294050, 80673, 208852, 269662, 180451, 357357, 261320, 96301, 311119, 67389, 14843,
    223583, 288166, 252855, 261169, 189336, 48342, 14051, 210991, 29893, 131679, 162122, 302349,
    365455, 340664, 236846, 15277, 188498, 170443, 74545, 368306, 164640, 167524, 152729, 79681,
    272043, 104425, 12219, 196015, 35056, 103512, 168461, 1396, 261044, 291505, 310441, 70836,
    150962, 61722, 2294, 28125, 39143, 160800, 70738, 151050, 260851, 311100, 280363, 149038,
    260171, 299155, 84336, 189314, 209004, 13527, 198647, 12695, 101686, 308911, 320450, 104807,
    200111, 45459, 200157, 114995, 49174, 113019, 67375, 228341, 222617, 67120, 2712, 177261,
    43048, 178127, 71299, 308979, 82975, 226799, 169263, 44839, 200232, 72968, 166267, 2903,
    212477, 84431, 31114, 84434, 53027, 73258, 341089, 178130, 84517, 95978, 282536, 181648,
    329991, 193728, 72363, 164542, 194146, 153191, 317770, 188348, 55814, 72457, 66552, 97932,
    180978, 83511, 163576, 127648, 16851, 223048, 310239, 41045, 16879, 111652, 166345, 53109,
    29034, 206639, 180712, 16918, 304511, 288212, 181037, 73859, 236890, 365461, 115144, 105109,
    85749, 167224, 211130, 309145, 267133, 295068, 132196, 132238, 313035, 167238, 171212, 31602,
    309214, 144606, 98435, 368323, 244405, 98465, 368349, 310324, 118293, 5736, 353889, 65802,
    133225, 362633, 182146, 368364, 368372, 213336, 262803, 309469, 368395, 368404, 368422,
    295731, 368437, 360325, 6497, 87077, 368455, 87989, 368471, 311338, 330197, 311373, 296514,
    368485, 88560, 256848, 346669, 324125, 368501, 313968, 231905, 368521, 76288, 299747, 173987,
    203483, 342246, 169300, 59745, 320525, 155951, 155985, 240190, 207599]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [49200, 16, 310419, 227, 189107, 220107, 27194, 43704, 189275, 11597, 205400, 94959, 303814,
    180242, 136446, 157982, 66479, 70892, 108358, 44052, 108810, 293874, 140332, 36023, 28421,
    286201, 13689, 71715, 279332, 48969, 209133, 2099, 115028, 199892, 209510, 177404, 196550,
    15258, 54629, 72616, 73928, 190417, 151984, 3528, 366207, 368533]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 63079, 310419, 100633, 104284, 293770, 10303, 79044, 300268, 311429, 633, 163350, 198476,
    176824, 157982, 10423, 10601, 12273, 368551, 293991, 299369, 26648, 66479, 70892, 2280,
    260957, 136446, 44052, 163794, 36023, 5306, 38979, 28421, 180775, 139376, 357330, 312060,
    104844, 327164, 71715, 311542, 4010, 2099, 177404, 71946, 40940, 5446, 309087, 112819, 5482,
    190417, 179610, 151985, 18065, 259074, 182104, 311487, 310682, 309535, 32872, 59694]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [49200, 16, 63079, 104284, 189275, 180242, 78847, 27194, 43704, 150245, 176824, 10423, 136446,
    48969, 66479, 108358, 268209, 44052, 108810, 112532, 150875, 293874, 36023, 38979, 150638,
    357330, 312060, 311542, 209133, 2099, 115028, 199892, 200271, 82296, 127637, 40940, 15258,
    54629, 309087, 112819, 5482, 72616, 85696, 167214, 73928, 190417, 151984, 346899, 21268,
    32872, 345109]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [48107, 63129, 310419, 34644, 100633, 34400, 293743, 27194, 48502, 128481, 79044, 11597, 163350,
    180242, 205400, 220107, 10303, 311429, 303814, 27975, 114834, 199753, 157982, 136519, 4014,
    26648, 108358, 368551, 2280, 163794, 38979, 189607, 193926, 170687, 180530, 64135, 193550,
    142862, 139376, 48969, 82296, 81431, 152263, 196550, 162197, 5446, 54629, 197682, 117026,
    67559, 179610, 151985, 329667, 123970, 190868, 182104, 255087, 310682, 366207, 195014]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 93951, 63079, 66316, 66783, 107, 93932, 38763, 26648, 44732, 34518, 169438, 78803, 260667,
    199, 109187, 103090, 293770, 124454, 412, 293756, 52613, 128481, 103108, 46038, 26853, 42587,
    535, 100697, 272000, 199442, 10383, 45357, 104284, 199374, 266429, 247819, 243533, 300179,
    10423, 104263, 125197, 176824, 633, 317006, 10601, 308885, 368301, 10434, 157964, 63618,
    95622, 11252, 142766, 66384, 39042, 355270, 150442, 115903, 458, 80095, 107901, 300268, 80243,
    107919, 293991, 211524, 291474, 12219, 158292, 12100, 43776, 53966, 272042, 28509, 260957,
    150899, 272342, 169537, 27975, 268087, 12273, 70690, 368551, 124517, 198476, 143039, 69410,
    103282, 35056, 71516, 163794, 1438, 28368, 35248, 193461, 112573, 272418, 5306, 180775,
    209004, 45459, 50454, 177261, 13970, 14050, 71946, 73258, 84517, 85633, 126132, 95321, 38094,
    269631, 112496, 43744, 61722, 2294, 28410, 1786, 1675, 28571, 150638, 151050, 3723, 111863,
    71053, 285714, 254477, 103543, 200026, 95703, 269639, 180451, 312060, 223549, 195656, 327150,
    42911, 209468, 28846, 220158, 69457, 252855, 49684, 4010, 308979, 291531, 72991, 280475,
    270123, 282571, 97733, 256068, 97815, 189795, 311584, 65465, 300510, 163576, 130839, 15277,
    186009, 132017, 346770, 304511, 31349, 161979, 127129, 233916, 72626, 137434, 181037, 82699,
    151985, 344094, 50274, 187144, 244120, 261787, 249787, 206744, 236946, 132623, 16087, 291505,
    38979, 260171, 189314, 169847, 308911, 97399, 308940, 180578, 357330, 180482, 196518, 200157,
    35507, 222617, 13823, 211808, 2030, 158320, 35564, 280401, 178127, 13057, 169263, 261362,
    255715, 31114, 50628, 341089, 29965, 83152, 102047, 137182, 153191, 317770, 198595, 16648,
    131870, 112487, 4255, 131963, 50884, 280817, 236849, 144031, 29034, 188480, 206639, 309087,
    67222, 31298, 137388, 73767, 5482, 73831, 187190, 83629, 55864, 368568, 151823, 200538,
    268436, 105111, 85749, 167224, 211130, 309145, 267133, 167547, 110244, 85040, 167584, 51086,
    321455, 255000, 261739, 18065, 259074, 206723, 262166, 132392, 312763, 179118, 111688, 250551,
    85876, 368591, 368323, 113632, 41345, 290938, 177510, 18606, 313226, 368604, 65802, 227015,
    268881, 259113, 362633, 254366, 368609, 368635, 315195, 315227, 256325, 111718, 309475,
    309497, 111729, 337473, 292621, 368395, 256414, 255104, 6497, 133577, 309535, 285056, 57198,
    309541, 241529, 368645, 334950, 244902, 309605, 258701, 202252, 227059, 188742, 274619,
    202524, 287087, 283348, 182888, 368660, 368679, 309766, 368699, 368709, 323661, 344920, 99041,
    309818, 245385, 75390, 338626, 309843, 286333, 47437, 249827, 32872, 365960, 178489, 172903,
    368730, 309856, 358540, 368740, 275471, 368765, 224931, 368768, 313968, 231905, 301109,
    309910, 328516, 320329, 155416, 301151, 280914, 8681, 243278, 99616, 128367, 8799, 368797,
    368802, 368828, 207597, 321101, 90955]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35, 114800, 45163, 26628, 310419, 100633, 43713, 42621, 260653, 129139, 10303, 94129, 68234,
    107829, 94353, 188, 48228, 150382, 124492, 10271, 94454, 287347, 104116, 269873, 79485, 70020,
    94858, 129784, 157982, 10212, 53642, 199474, 112131, 109254, 53475, 315703, 185736, 27480,
    39495, 299060, 2280, 80269, 150497, 82870, 293943, 35185, 150715, 70780, 1396, 261044, 158260,
    161375, 42745, 252755, 195268, 269662, 320450, 261320, 201636, 82975, 162122, 187620, 104298,
    79681, 35027, 11126, 150788, 199234, 80630, 168461, 44052, 310441, 70836, 96134, 63706,
    160800, 105261, 70738, 11532, 311100, 129908, 3788, 290805, 243140, 198647, 201584, 139376,
    211753, 200111, 114995, 71299, 166820, 282500, 226799, 189336, 200232, 304307, 53027, 84451,
    368846, 178130, 95978, 181648, 329993, 72363, 233744, 17960, 102189, 152461, 177416, 127648,
    16851, 259392, 5446, 166345, 288212, 164640, 261639, 3281, 167524, 190417, 344258, 113411,
    15748, 309214, 244405, 368848, 113735, 5736, 315155, 310778, 352679, 368485, 7508, 325712,
    59694, 342246]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [114800, 63127, 100633, 112236, 34684, 43713, 217457, 104191, 124488, 293743, 27226, 199186,
    160763, 94083, 27144, 125506, 300220, 10303, 107872, 157875, 64490, 37758, 125498, 107829,
    287209, 103130, 331054, 100845, 488, 112131, 157982, 299007, 269873, 108743, 94858, 45843,
    34965, 104486, 10271, 368869, 96134, 94809, 293971, 53642, 94651, 80313, 293959, 252755,
    310164, 82870, 205588, 26724, 27419, 272093, 35185, 49882, 80630, 310439, 70560, 115818,
    293895, 35264, 95692, 189676, 40643, 310198, 189728, 101391, 84451, 312972, 278081, 140796,
    79681, 260914, 70930, 199234, 1396, 261044, 80361, 35987, 101012, 68517, 161337, 158260,
    188393, 39143, 38123, 129908, 158145, 1234, 42745, 235289, 43839, 149105, 294281, 3788,
    198647, 211753, 200111, 96263, 111889, 368888, 189288, 201636, 272481, 104904, 82175, 304307,
    95959, 31121, 239678, 95978, 170259, 152373, 346060, 152460, 301924, 53106, 339703, 4449,
    212744, 367310, 31494, 117079, 54661, 344258, 310271, 143582, 261435, 281630, 368898, 109937,
    226540, 330361, 212121, 137589, 327383, 368919, 86148, 355418, 256190, 368937, 57210, 309574,
    244955, 153723, 368952, 331502, 368974, 310991, 288954, 352679, 327895, 214479, 311814, 88537,
    260593, 312521, 318400, 120446, 155341, 368990, 317401, 297375, 368999, 321895, 349636]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30, 114800, 45163, 100633, 112236, 42621, 43713, 217457, 199186, 139825, 260653, 129139, 79611,
    125498, 157875, 39285, 103130, 10271, 48228, 53475, 108743, 100845, 188, 488, 150497, 49228,
    53642, 268209, 317541, 310164, 49304, 104486, 80305, 369015, 80269, 27450, 26724, 39495,
    112131, 158260, 42745, 95692, 315703, 293943, 35185, 80630, 112532, 158277, 158140, 35264,
    94651, 291327, 201584, 143055, 261320, 114995, 282500, 140796, 30120, 368898, 260845, 54050,
    267659, 260914, 35027, 150715, 70780, 35964, 70966, 261044, 70560, 68517, 161337, 36023,
    105261, 70738, 311100, 210756, 3778, 14724, 112350, 269662, 80746, 286829, 101299, 108389,
    189288, 67381, 344100, 236504, 189728, 272481, 71835, 189336, 62253, 54166, 73397, 17960,
    166299, 152460, 40940, 137266, 55115, 54629, 164640, 261639, 17070, 280426, 55209, 346554,
    105090, 190417, 312210, 281630, 98296, 85376, 230311, 262803, 230499, 244955, 295953, 213850,
    202594, 214308, 166526, 344973, 369030, 7508, 325712, 365138, 318400, 59694, 281818, 342246,
    369042, 349636]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [48107, 35, 100633, 112236, 34684, 43589, 310419, 34400, 220107, 293743, 124492, 49228, 100845,
    48228, 287209, 488, 109254, 368869, 299007, 94454, 260993, 10271, 104089, 34965, 310164,
    10303, 39124, 96134, 160800, 157982, 82975, 107829, 199474, 104298, 63706, 311100, 139376,
    189336, 181648, 31507, 187620, 35027, 150788, 49882, 2280, 80630, 136446, 95364, 45391,
    109998, 11532, 129908, 1744, 1238, 39581, 149105, 294281, 3788, 253728, 269662, 201598,
    166820, 13940, 54868, 270911, 226613, 162105, 304307, 95959, 31121, 365488, 368846, 95978,
    170259, 312972, 278081, 329993, 72363, 15137, 194172, 162197, 152461, 17988, 105555, 111652,
    301924, 310490, 267080, 164640, 117079, 68748, 167524, 193776, 54661, 144202, 344258, 143582,
    113411, 15748, 167256, 138829, 4920, 312917, 56082, 327383, 86148, 113735, 288461, 256190,
    145093, 98693, 369070, 310778, 368937, 309469, 369076, 155203, 120446, 364852, 342246, 369097,
    369042, 297375, 349636]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [3, 93917, 93951, 114800, 63079, 45163, 26628, 105, 93932, 260653, 78818, 42621, 188, 78803,
    34518, 10212, 150245, 94129, 129139, 199, 293640, 412, 103100, 49304, 125509, 125120, 124454,
    53642, 45357, 10434, 104274, 112131, 95088, 125189, 211442, 94929, 27823, 185736, 205662,
    10271, 26853, 27319, 10601, 269873, 157964, 53475, 176824, 315703, 39495, 247819, 312118,
    150382, 27450, 199442, 139825, 129784, 166973, 69957, 79611, 308885, 94858, 210756, 80269,
    66374, 34690, 268209, 158930, 369111, 291327, 293991, 34583, 35027, 44052, 95622, 158260,
    28410, 27975, 106965, 48228, 104298, 80630, 158252, 150899, 112573, 1709, 355270, 300268,
    10423, 12219, 11126, 28509, 168461, 112532, 52867, 150892, 63706, 80476, 319298, 12102,
    290805, 2903, 35185, 112500, 254480, 70780, 28368, 28679, 205837, 158140, 39143, 11252, 38979,
    150638, 200812, 209004, 269639, 3933, 220158, 14051, 31837, 53966, 293943, 43895, 196015,
    150715, 1396, 163794, 161337, 36023, 151050, 11532, 44105, 280357, 243321, 149038, 36069,
    101129, 369131, 85587, 312060, 261320, 266941, 81859, 114995, 113019, 67389, 71254, 344100,
    13823, 261160, 252855, 178127, 189728, 282500, 2099, 308979, 189336, 72968, 199892, 62253,
    200271, 81431, 95944, 304307, 73258, 162122, 45516, 102013, 163639, 189795, 369138, 62311,
    16918, 31349, 5482, 181037, 170956, 73859, 3281, 200538, 85206, 55351, 267719, 98244, 206744,
    31718, 179118, 98296, 237217, 31780, 16087, 85376, 272042, 261044, 101069, 300278, 35262,
    2294, 70857, 28569, 5306, 105261, 70738, 205841, 3723, 260171, 149048, 243140, 80691, 101686,
    308911, 269662, 320450, 104807, 357330, 357357, 101299, 195656, 180482, 200157, 228341, 28846,
    311542, 43048, 212175, 71803, 71299, 291531, 13057, 151156, 240417, 116728, 54166, 212477,
    117491, 365488, 239678, 84451, 341089, 189745, 302349, 312973, 193736, 304726, 137182, 83288,
    194146, 153191, 317770, 320171, 112487, 4255, 50867, 17964, 152460, 40940, 163576, 137266,
    16851, 259392, 310231, 186009, 188480, 206639, 54629, 309087, 357816, 304511, 304828, 310508,
    164640, 368568, 85696, 236890, 63416, 218363, 115144, 284888, 105109, 85749, 167224, 211130,
    190417, 344250, 171214, 151984, 368898, 97019, 187527, 226525, 337903, 136891, 294355, 226707,
    35777, 212123, 273799, 244405, 365564, 41345, 98479, 287272, 144687, 250867, 368848, 319596,
    190868, 118293, 5736, 227015, 315165, 368635, 182146, 113931, 145277, 256260, 262803, 334950,
    369162, 358011, 349048, 309605, 19854, 258701, 202252, 369180, 327675, 263224, 274619, 57476,
    254115, 202594, 182957, 312444, 369187, 293157, 368471, 153891, 346899, 309818, 369202,
    281148, 309843, 167864, 32872, 7508, 346669, 172903, 21986, 312521, 119928, 345375, 326791,
    320965, 360797, 301109, 225193, 76288, 320329, 76743, 356287, 339998, 59694, 281818, 173987,
    342246, 169300, 76871, 369218, 320525, 368802, 155951, 307242, 207597, 369234, 358815, 179281,
    312550, 345555, 369252, 203994, 312579, 193085, 204128, 24167, 174477, 227943]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [49200, 35, 16, 48123, 34656, 108743, 78847, 27194, 157737, 10001, 107829, 115380, 300220,
    43704, 53502, 115903, 368301, 189514, 48163, 68234, 195236, 260914, 299060, 108810, 150875,
    293874, 193461, 95678, 161375, 12269, 180451, 177261, 169263, 200232, 166267, 48342, 250671,
    344117, 288212, 46484, 53133, 167214, 330197, 21268, 355087]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30, 48123, 34368, 157737, 38763, 66783, 140003, 39285, 78847, 43713, 157875, 293770, 108743,
    277818, 266429, 44732, 43704, 115903, 208513, 64552, 12273, 198476, 310164, 195367, 148655,
    158277, 193461, 161375, 66384, 317541, 163732, 351078, 95692, 130351, 158316, 189288, 30120,
    161979, 233916, 260914, 70966, 129940, 70836, 61722, 189589, 148751, 299369, 177261, 211808,
    272481, 71835, 169263, 71946, 126128, 53064, 162181, 65465, 162237, 140777, 166345, 29034,
    72616, 261639, 360539, 369272, 140529, 105801, 86232, 133225, 259113, 369287, 110471, 118598,
    213850, 344973, 369030, 172586, 368765, 196969, 365272, 369308, 346135, 368797, 184588,
    312656]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [49200, 30, 48123, 34368, 140003, 38763, 66783, 78847, 34779, 48163, 27308, 157737, 108743,
    34656, 43713, 300220, 43708, 157875, 277818, 115903, 764, 64552, 195236, 148655, 28434,
    310164, 163732, 158316, 48342, 103491, 260914, 70966, 108810, 49932, 95636, 161375, 177261,
    211808, 272481, 71835, 170024, 250671, 53133, 51018, 261639, 167214, 5579, 360539, 152887,
    312451, 344973, 369030, 21268, 172586, 369323, 355087, 312660, 319859]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35, 38763, 34656, 43855, 43713, 128481, 260667, 169438, 124488, 107829, 109197, 104116, 285636,
    139921, 368301, 52613, 189514, 68234, 94353, 222018, 79485, 100918, 27480, 299060, 198476,
    4010, 293770, 38849, 294030, 193461, 160800, 129916, 161375, 169537, 80243, 205891, 180451,
    299369, 14843, 82975, 71946, 12273, 150788, 71516, 260957, 66384, 103543, 189314, 180775,
    147268, 200111, 96301, 177261, 211808, 71835, 169263, 200232, 48342, 177404, 31114, 53027,
    178130, 95978, 181648, 72363, 256068, 164542, 365455, 233744, 83511, 236846, 140777, 166345,
    29034, 288212, 46484, 261639, 167214, 365461, 187620, 362209, 144606, 113735, 65802, 133225,
    259113, 362633, 368372, 172586, 368485, 313968, 299747]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 48107, 35, 100633, 63129, 66781, 93932, 26628, 34400, 105, 26648, 124492, 199, 205400,
    43589, 94129, 310419, 52613, 115380, 109197, 220107, 42587, 78803, 68234, 293743, 10303, 488,
    114834, 107829, 293756, 128481, 94454, 94127, 311045, 300179, 266429, 317006, 163350, 94353,
    79044, 104547, 38849, 10383, 109254, 199474, 12100, 100697, 368551, 63706, 39126, 299060,
    2280, 104298, 70780, 35987, 199753, 163890, 157982, 12273, 12219, 150788, 35056, 95622,
    193461, 28544, 160800, 39581, 369332, 196149, 103543, 12695, 82975, 13970, 2252, 236577,
    210991, 71946, 260957, 300278, 123244, 79941, 35248, 61722, 205839, 112573, 158292, 71031,
    38979, 11532, 260851, 311100, 129908, 1744, 189607, 369131, 3788, 294048, 170687, 80673,
    180348, 269662, 166820, 4014, 54868, 187436, 308983, 189336, 72991, 181648, 239689, 29965,
    153212, 223048, 15277, 111652, 46215, 188498, 74545, 190179, 73831, 127129, 164640, 187620,
    110244, 161023, 144202, 344258, 313035, 167238, 151985, 31602, 167256, 38094, 35027, 103512,
    136446, 168461, 1398, 95121, 163794, 261044, 101069, 70836, 12010, 196131, 80238, 96134,
    45391, 44105, 1238, 149105, 188265, 189314, 116639, 200026, 243140, 169847, 97399, 253728,
    139376, 211640, 212174, 178127, 71795, 270911, 200232, 304015, 201135, 35630, 81431, 226613,
    31114, 317829, 280475, 53027, 152263, 131679, 95978, 329993, 72363, 233744, 196550, 16648,
    16677, 131870, 188348, 311584, 162197, 102189, 152461, 17988, 105555, 301924, 5446, 29034,
    322794, 117830, 181037, 369354, 3281, 365461, 193776, 105111, 167226, 54661, 309145, 136877,
    267133, 259751, 190236, 295070, 132196, 67559, 179610, 194292, 113411, 138829, 259074, 368323,
    181865, 98465, 368349, 369365, 86148, 113735, 18503, 311715, 369383, 369404, 368604, 256190,
    362633, 369070, 335869, 310778, 369411, 182146, 326705, 309469, 311485, 310652, 292621,
    258667, 369076, 255104, 310682, 369439, 120446, 368525, 328516, 316483, 106550, 301151,
    165915, 316511, 128367, 369453, 369097, 369042, 317401, 207597, 215833, 9324, 311926, 264679,
    163670, 90955]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [38763, 310124, 10003, 188, 235276, 260653, 53642, 195236, 972, 129716, 260737, 369469, 64712,
    45357, 48228, 311029, 311429, 112131, 35128, 151023, 247819, 185736, 34656, 107168, 293943,
    189309, 150899, 28410, 12269, 208852, 71299, 31179, 66552, 368306, 171212, 10271, 11126,
    49568, 28368, 70738, 161375, 260907, 311066, 294281, 101129, 331694, 325681, 357758, 80929,
    193926, 209004, 293226, 193550, 320450, 142862, 111384, 178271, 85633, 96808, 118049, 163576,
    65161, 53109, 248045, 117081, 170972, 211130, 132230, 152729, 171421, 118293, 5736, 182104,
    312069, 65825, 368372, 369485, 6497, 195638, 247465, 369489, 297250, 195014]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [38763, 310124, 34684, 188, 293770, 199442, 287209, 129716, 100845, 10423, 260737, 247819,
    45357, 368869, 63618, 26853, 412, 104536, 34965, 96464, 39495, 95321, 28509, 109998, 150899,
    368306, 31507, 169438, 12122, 49568, 189309, 287235, 35128, 151050, 294281, 180775, 2963,
    178271, 85633, 126132, 194172, 126190, 186416, 280817, 163576, 144031, 309087, 248045, 117081,
    85749, 211130, 167547, 82699, 187516, 18065, 327383, 288461, 369514, 254366, 368609, 369485,
    301109, 247465, 48722, 215518, 195014, 293390]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [38763, 10003, 42621, 188, 124454, 260653, 199442, 293770, 53642, 10423, 369469, 169438, 45357,
    412, 34690, 63618, 48228, 311029, 247819, 185736, 150715, 34656, 535, 112131, 293943, 28509,
    150899, 28125, 205891, 71299, 126132, 66552, 368306, 10271, 95321, 28336, 28410, 39143, 70738,
    151050, 161375, 27975, 293991, 149038, 101129, 180775, 209004, 293227, 308911, 320450, 341089,
    163576, 309087, 248045, 85749, 211130, 132230, 18065, 288461, 369514, 5736, 182104, 368372,
    6497, 309535, 301109, 320329, 364852, 243278, 59694, 320525]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [157744, 38763, 310124, 10003, 34684, 269867, 260653, 161393, 972, 129716, 100845, 64712,
    260737, 311029, 293943, 151023, 36016, 34656, 107168, 368869, 34965, 109418, 185736, 49676,
    48219, 169438, 12122, 109998, 329636, 126132, 26853, 39495, 95325, 160790, 49568, 189309,
    287235, 123529, 124616, 115716, 260907, 287375, 180771, 12774, 2963, 111384, 178271, 97783,
    211962, 170041, 316165, 96808, 193745, 280817, 40290, 163576, 16828, 65153, 309085, 117081,
    31507, 171212, 187516, 327383, 171421, 288461, 182104, 368609, 368372, 369485, 195638, 247465,
    283976, 195014, 293390, 23631]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69647, 108707, 298900, 93951, 26615, 26648, 63127, 34505, 66898, 269867, 10075, 10024, 180168,
    94238, 217471, 199400, 34490, 64503, 293770, 34684, 260685, 63162, 293743, 104183, 124464,
    266354, 69737, 26872, 44554, 107810, 69863, 26911, 27144, 160763, 293781, 547, 285984, 128537,
    27175, 226450, 125498, 78961, 94127, 53540, 169473, 308861, 10675, 10915, 248562, 293871,
    94775, 79933, 52629, 272151, 28168, 157964, 79467, 198482, 279252, 311026, 115540, 27881,
    293814, 10836, 115499, 104359, 311054, 369533, 10545, 37766, 72783, 293904, 35248, 68361,
    64060, 115531, 291505, 208756, 53677, 80327, 129848, 70235, 123236, 266545, 28718, 335509,
    43839, 268087, 39421, 63217, 11823, 70423, 79755, 68517, 177309, 64696, 142744, 293957,
    252755, 70364, 45405, 303070, 293875, 11271, 211520, 66788, 220362, 104486, 80313, 112017,
    293971, 104384, 303869, 161811, 285650, 35043, 39504, 35102, 266632, 29277, 1809, 28410,
    293926, 228054, 95153, 169506, 189264, 217646, 180283, 11696, 280392, 70930, 70560, 269913,
    1709, 112382, 272093, 64760, 38094, 260914, 320587, 70539, 104618, 39557, 100899, 272042,
    61745, 35397, 11689, 28261, 64783, 123181, 115757, 272418, 28730, 95321, 95483, 64789, 101068,
    310439, 66984, 268232, 196107, 80224, 112330, 70882, 79657, 337981, 116313, 103543, 236741,
    170143, 2470, 272561, 222756, 259696, 95726, 12805, 294176, 310198, 67147, 294204, 3949,
    178941, 271554, 321280, 82901, 255897, 294316, 294246, 71361, 241312, 101810, 196533, 268536,
    14050, 97598, 294070, 72028, 104936, 335530, 235736, 254502, 147617, 228214, 1675, 130086,
    331694, 64828, 38174, 294048, 294147, 208853, 254675, 189676, 294163, 112932, 67075, 97399,
    229408, 165844, 101733, 39709, 302516, 198356, 189288, 261543, 169168, 2700, 43978, 294223,
    294239, 294300, 104879, 187092, 82935, 36277, 72948, 200193, 81360, 117425, 95845, 3003,
    253973, 109736, 181256, 54566, 142262, 13360, 80855, 109746, 139439, 239824, 13385, 117466,
    158338, 35694, 252886, 31360, 30140, 312200, 294649, 199943, 209694, 252940, 206799, 273252,
    322667, 294380, 171119, 315572, 294415, 1850, 107288, 193512, 294281, 200769, 29329, 282414,
    147301, 355284, 54773, 285502, 286932, 143055, 69411, 97507, 71715, 2739, 311490, 4010,
    199879, 294479, 2903, 50079, 167095, 300091, 14958, 71454, 294083, 272865, 164213, 140297,
    277885, 189350, 239678, 116851, 31163, 14430, 15112, 261601, 222905, 170810, 190378, 140714,
    131841, 176152, 170328, 212015, 181426, 73540, 3188, 140812, 105016, 137303, 36539, 326674,
    180716, 73763, 130955, 150099, 211008, 132070, 167181, 236884, 209639, 46508, 55245, 55974,
    15705, 40384, 369550, 187144, 110294, 229843, 47054, 144318, 109937, 117167, 190283, 171032,
    190305, 206075, 294691, 337903, 140992, 64404, 117264, 201447, 29189, 63484, 109973, 322836,
    139197, 294748, 40512, 181208, 226732, 273649, 326501, 206214, 168970, 147263, 198350, 97388,
    112612, 107995, 130580, 237095, 226613, 294521, 236758, 362107, 179076, 128886, 327268,
    284844, 29965, 312972, 159242, 115049, 261980, 280099, 277986, 239866, 317117, 83341, 131815,
    48556, 364420, 222922, 243843, 127872, 249764, 44274, 226934, 74448, 217873, 351927, 218030,
    82639, 4239, 166859, 102148, 166299, 187183, 68716, 16884, 46215, 151735, 346770, 16920,
    291673, 15420, 270412, 50988, 158777, 212748, 294847, 41139, 73893, 53146, 15565, 166370,
    369566, 187207, 98069, 369579, 211130, 319488, 229604, 102223, 55254, 67540, 132153, 188544,
    131130, 30213, 105729, 190221]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [288115, 321418, 288237, 50245, 167603, 163255, 164686, 270622, 262166, 85188, 40423, 188376,
    199931, 15892, 15912, 143620, 132524, 51120, 170548, 181715, 209372, 294677, 102311, 267170,
    123444, 294979, 186727, 38539, 14692, 41309, 131464, 304641, 267212, 31977, 97287, 237039,
    117512, 294528, 46925, 115056, 107404, 167440, 316152, 55760, 236825, 4179, 50867, 56368,
    40950, 152489, 294597, 176162, 105540, 43208, 273444, 14497, 339896, 56401, 17086, 268436,
    280520, 244344, 105109, 291704, 335416, 295068, 304543, 268449, 271623, 149284, 143582,
    255000, 261737, 105769, 105778, 190297, 294952, 84031, 309243, 117308, 131487, 17685, 295011,
    30674, 18205, 305077, 144598, 244370, 98435, 244387, 273770, 244426, 295146, 369592, 295180,
    295237, 295274, 368919, 270232, 132984, 147961, 369602, 313287, 182133, 213283, 235769,
    369620, 220890, 218742, 244646, 309392, 295593, 316045, 369636, 283035, 369662, 6158, 295610,
    213435, 311291, 355569, 313359, 369672, 369688, 41476, 196256, 142489, 369710, 256383, 369718,
    295731, 334379, 171817, 6497, 348993, 87071, 177639, 19525, 369738, 285070, 57210, 137981,
    305644, 19733, 57252, 295884, 369751, 47325, 337933, 188742, 295957, 207001, 141306, 367511,
    114200, 182600, 19991, 369764, 98814, 138100, 323304, 296031, 369790, 67722, 57577, 267404,
    285080, 256602, 115274, 296054, 337240, 302708, 296078, 182739, 66680, 253113, 202713, 68871,
    369803, 309681, 141417, 74641, 287745, 355748, 36979, 74738, 355794, 296240, 20767, 296272,
    153789, 119073, 74825, 278299, 357268, 296307, 98972, 343303, 254152, 256651, 258704, 315343,
    153935, 228613, 369822, 164926, 154061, 296470, 128080, 102631, 300993, 369833, 166883,
    296486, 119359, 126638, 343997, 255191, 183137, 251714, 296518, 296559, 296569, 7466, 7487,
    358445, 154363, 369844, 296640, 253370, 296656, 289165, 257014, 260593, 356049, 89047, 369864,
    309857, 119772, 245605, 369885, 257091, 119820, 364734, 231640, 58854, 296720, 207513, 318400,
    106368, 296794, 281767, 296805, 173112, 369896, 296816, 296842, 166162, 159917, 33271, 306718,
    203286, 296917, 129400, 215001, 33323, 186509, 75905, 369908, 339021, 8249, 173387, 324107,
    197050, 199060, 228717, 120338, 296998, 369927, 297024, 129020, 120425, 155254, 225186,
    347314, 76278, 365315, 339174, 321224, 76369, 90056, 311895, 155424, 297098, 328609, 324344,
    369943, 369955, 76435, 59455, 297151, 297164, 90313, 355197, 297171, 238230, 215482, 241634,
    369982, 286424, 90392, 369984, 312087, 370011, 370030, 339243, 276232, 345441, 370034, 203483,
    47633, 192855, 155727, 336539, 33475, 370060, 370075, 174044, 370089, 370099, 370115, 276269,
    336577, 59899, 370135, 284097, 316833, 297295, 370150, 337568, 314256, 259606, 9151, 370163,
    370178, 219516, 333058, 370199, 297375, 234459, 178648, 23713, 203774, 264733, 368999, 297376,
    215841, 370216, 187461, 297475, 53265, 318771, 370235, 60314, 204077, 297535, 370241, 370268,
    342455, 370275, 297561, 297589, 24100, 297609, 24141, 66090, 370289, 114699, 297695, 121580,
    370315, 340327, 184880, 248508, 297731, 297747, 284161, 103969, 370321, 339617, 297774,
    370338, 204378, 9881, 336892, 370353, 134551, 297984, 282024, 298010, 265426, 122055, 370372,
    78120, 25097, 25131, 370386, 175012, 363591, 138278, 317222, 259975, 249376, 232812, 257936,
    298128, 78263, 353511, 92539, 370401, 169116, 25323, 188056, 161163, 47982, 52184, 60867,
    370430, 298204, 204505, 134948, 252500, 122381, 135062, 298233, 78491, 254285, 298271, 111801,
    370443, 185407, 161752, 277377, 370455, 298335, 319999, 370473, 64326, 370484, 106805]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [148512, 298342, 298380, 370500, 63575, 370525, 269847, 298421, 350872, 279540, 298508, 370529,
    258251, 321981, 370559, 176758, 149820, 370562, 370587, 26054, 324820, 226158, 370596, 370620,
    370632, 252668, 258290, 61306, 298627, 122732, 298649, 334880, 205086, 298688, 350247, 135922,
    351732, 298815, 34268, 298822, 208629, 324954, 142672, 37440, 279159, 329579, 104022, 139290,
    298860, 233529, 208048, 160649, 78735, 298864]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0,
  1, 1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23c0 : List Nat :=
  [35, 38763, 100643, 260653, 10103, 34518, 241183, 10230, 199186, 157786, 199420, 149, 94209,
    199, 10267, 42587, 44732, 499, 78803, 94083, 10423, 10475, 169438, 199442, 408, 27788, 100845,
    299007, 109197, 123070, 115361, 108728, 104089, 26853, 293756, 26724, 488, 45357, 633, 27419,
    370642, 221356, 94531, 128621, 101012, 48271, 300220, 104115, 109316, 10888, 37859, 163053,
    94714, 79718, 101571, 61722, 64739, 150499, 163074, 160711, 193383, 61734, 136350, 112178,
    300268, 272411, 12100, 101104, 79295, 300358, 198476, 247957, 220129, 66951, 34857, 261044,
    11806, 269928, 125155, 179217, 49882, 163794, 286832, 96134, 151023, 34965, 115903, 157982,
    193886, 158401, 5306, 39620, 63618, 11319, 286019, 299034, 28475, 54050, 12219, 103512, 35987,
    158277, 272342, 44759, 79956, 52640, 49568, 12061, 235431, 327246, 206416, 228176, 95468,
    12273, 28509, 150853, 229068, 64888, 115818, 193461, 28569, 150638, 3778, 80795, 185795,
    229311, 13734, 223187, 71687, 201015, 316683, 197482, 96423, 45503, 2136, 71835, 40060,
    302599, 13159, 14136, 261383, 261287, 14245, 73258, 85633, 17975, 118076, 85749, 300668,
    181168, 294389, 220436, 29235, 118172, 70775, 1438, 43923, 36069, 304139, 169847, 269639,
    180578, 300373, 179373, 288109, 12884, 13823, 261160, 29621, 288166, 300604, 38247, 49766,
    158320, 2796, 13014, 247098, 64856, 299455, 104904, 255715, 29000, 158190, 370667, 299216,
    272840, 201229, 108974, 250400, 290168, 97641, 13340, 270922, 209609, 179461, 220517, 300442,
    127442, 282571, 278081, 117635, 303256, 151691, 147720, 198595, 125846, 241335, 74408, 50815,
    162220, 4160, 4255, 129211, 109868, 301924, 369138, 273435, 111594, 180732, 175956, 5482,
    15527, 311461, 4870, 159494, 370680, 3430, 108330, 294880, 261435, 344094, 370692, 363940,
    63807, 193825, 85503, 340803, 278253, 16362, 180767, 269631, 128626, 158924, 185753, 170654,
    13426, 180506, 260171, 189314, 180775, 200026, 266689, 188313, 142843, 239754, 252775, 310872,
    29539, 222597, 128774, 340638, 28846, 13834, 177027, 13057, 367341, 14025, 166331, 72991,
    269674, 30975, 107368, 235542, 40734, 48543, 181309, 95932, 272100, 226863, 138764, 310884,
    228224, 163429, 181334, 254953, 95604, 151634, 131759, 261997, 300457, 189795, 300118, 309017,
    65105, 50884, 300489, 3182, 144031, 56391, 195902, 186009, 107519, 162272, 30074, 30112,
    158760, 370716, 73831, 368568, 137434, 43261, 4618, 151826, 63392, 212353, 344151, 4738,
    17099, 196630, 309145, 212371, 82699, 300697, 313034, 370729, 313120, 300709, 281070, 261771,
    3583, 170566, 17576, 152960, 144499, 105831, 153050, 16318, 5251, 267227, 153612, 140591,
    144655, 113632, 132923, 171431, 311741, 370749, 19221, 288638, 300915, 256414, 288674, 255104,
    87006, 234185, 320858, 322069, 370763, 32443, 263353, 87556, 370778, 370791, 191398, 271127,
    315829, 271146, 370813, 302033, 269117, 341687, 214308, 57911, 306193, 370827, 321503, 370847,
    362942, 119407, 58106, 41677, 370850, 370878, 370888, 75563, 301077, 264219, 154992, 75782,
    347936, 224998, 22400, 59235, 285590, 120204, 231805, 275867, 366055, 352916, 102697, 173493,
    314033, 370907, 301109, 324210, 309910, 370923, 299743, 301151, 370930, 301167, 370948,
    370966, 367981, 318542, 336558, 249195, 184328, 192915, 318646, 301180, 370988, 203647,
    371000, 108660, 45698, 165922, 297667, 24290, 174551, 99983, 315628, 220729, 365041, 371008,
    24473, 315424, 371035, 124878, 42213, 318934, 232743, 314496, 314517, 25164, 371047, 287875,
    277187, 235935, 25345]
private theorem eq23c0 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -1, -1) (0, 1, 1)
  c23c0 = m23c0 := by decide +kernel
private noncomputable def c23c450 : List Nat :=
  [134852, 319001, 285920, 301455, 301487, 298304, 316880, 233018, 92907, 319983, 371059, 371073,
    371091, 48044, 185537, 252696, 122918, 371115, 124350, 235635, 371134, 314879, 317289, 136165,
    26540]
private theorem eq23c450 : m23c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -1, -1) (0, 1,
  1) c23c450 = m23 := by decide +kernel
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -1, -1) (0, 1, 1)
  (c23c0 ++ c23c450) = m23 := (fastChain eq23c0 eq23c450)
private noncomputable def c24 : List Nat :=
  [107, 93971, 66783, 34400, 63079, 93932, 205386, 301759, 260667, 27276, 64490, 248, 178925,
    64038, 103011, 175716, 94048, 108743, 27255, 37652, 46038, 53422, 125479, 161391, 104048,
    266350, 302155, 43668, 303795, 69903, 157875, 210778, 247819, 107050, 300179, 211434, 368551,
    80361, 48899, 39042, 94404, 331595, 161398, 112573, 42745, 150410, 70452, 103160, 94858,
    12322, 45391, 161337, 28703, 48946, 115728, 535, 254641, 303788, 176824, 229264, 112496,
    28095, 129899, 38979, 27975, 301782, 124888, 27579, 264, 79681, 267659, 12148, 158292, 284660,
    266647, 260851, 268140, 938, 95692, 301881, 101160, 220158, 201636, 178127, 46827, 239797,
    40077, 221392, 143099, 304307, 243814, 72282, 82564, 301919, 16785, 159414, 50274, 170613,
    163747, 260957, 28368, 123528, 188393, 293893, 61813, 39143, 151050, 123115, 111828, 116080,
    198647, 71119, 193673, 179357, 14769, 200157, 50454, 177958, 272468, 294461, 301808, 250146,
    40106, 301803, 130452, 139091, 73044, 61910, 152206, 130052, 130267, 126094, 130537, 217717,
    162105, 40188, 152246, 84451, 109825, 212302, 153212, 66807, 309087, 31298, 105576, 105600,
    3239, 4655, 38400, 152664, 179578, 206703, 321455, 67596, 62083, 305071, 85876, 198807,
    234095, 371136, 57198, 171903, 118818, 118898, 251537, 253131, 361296, 371160, 371169, 183036,
    306284, 317158, 371186, 231319, 32872, 194803, 371208, 22422, 306893, 352989, 328516, 371229,
    346199, 366285, 349500, 321101, 44514, 115351, 368120, 371246, 371255, 25495, 308329, 319077,
    321943, 147090, 165824]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [69606, 157729, 160675, 34400, 38781, 43566, 63588, 69673, 301584, 64529, 100685, 46038, 79093,
    69903, 208116, 142076, 26752, 44615, 44576, 298944, 293173, 79392, 115426, 310152, 331595,
    129672, 157875, 53653, 259247, 37654, 125479, 43867, 10571, 43967, 52823, 70491, 70452, 53968,
    80541, 161337, 103385, 124888, 299071, 45391, 123529, 227842, 27975, 80156, 220752, 79672,
    239797, 240719, 45216, 35924, 1175, 260866, 30725, 115760, 44090, 293893, 12163, 115829,
    54809, 130384, 222856, 340648, 113078, 72048, 15216, 105576, 250675, 126023, 162382, 18133,
    3664, 136321, 70662, 1547, 2280, 80554, 142184, 79631, 124523, 188393, 37982, 299052, 193933,
    268114, 188424, 261150, 331656, 201636, 96323, 299427, 180369, 55651, 12453, 301808, 209539,
    67429, 108023, 139091, 61910, 371278, 335587, 338008, 109768, 217717, 15019, 181322, 158729,
    44717, 123723, 322621, 137139, 84557, 83354, 127465, 302169, 3164, 16780, 40989, 250360,
    41034, 111651, 43195, 105600, 105044, 164651, 309107, 31479, 159414, 41124, 16160, 233977,
    241425, 5148, 206857, 262294, 368577, 290296, 145181, 219076, 361296, 371282, 306037, 199308,
    354026, 291820, 183036, 44973, 194803, 75628, 371303, 371324, 324183, 227410, 225208, 184162,
    245922, 371339, 44514, 115351, 216160, 257671, 371246, 141524, 301740, 78091, 333355, 371348,
    371366]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69606, 157729, 114800, 160675, 48806, 66783, 38781, 301759, 127364, 93932, 43566, 43713, 27276,
    63079, 108743, 142076, 27263, 64490, 69371, 37603, 64529, 175716, 79093, 157875, 37652, 44615,
    79437, 39237, 302155, 69903, 103160, 176824, 94858, 103385, 100960, 148687, 331595, 123528,
    247819, 150410, 80541, 299071, 125788, 80045, 43967, 39340, 259247, 161398, 53968, 290991,
    48899, 27975, 299052, 220752, 124888, 113052, 29800, 290886, 152996, 79683, 112496, 150800,
    1264, 12322, 161337, 188393, 105258, 266647, 38979, 317578, 80156, 938, 68401, 223212, 81981,
    169726, 222856, 239797, 160916, 109768, 243814, 316141, 262350, 84557, 223383, 3664, 136321,
    129522, 53829, 70966, 112532, 142184, 129899, 44090, 112573, 293893, 299012, 39143, 284660,
    37982, 79672, 95692, 193933, 101309, 223549, 195656, 371381, 299427, 301808, 40106, 108023,
    72048, 73044, 217717, 181322, 35708, 212302, 282644, 16780, 17988, 16787, 40989, 111651,
    260297, 130917, 105600, 105044, 164651, 309107, 67596, 16117, 266843, 16160, 117293, 132721,
    233969, 149387, 362197, 67335, 206857, 262294, 305071, 85876, 198807, 218783, 371401, 199308,
    371169, 371411, 248429, 194813, 371208, 371436, 89557, 203367, 352989, 371441, 340797, 174626,
    92235, 141524, 371469, 333355, 346441, 371348, 157480]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69606, 107, 34400, 160675, 93981, 100633, 38781, 43566, 93932, 220089, 63588, 69673, 301584,
    27080, 46038, 53422, 104048, 142076, 175716, 44576, 10714, 125479, 302495, 129672, 128498,
    303795, 37654, 94404, 300179, 302149, 79406, 331595, 10571, 107050, 70452, 299, 103160,
    176824, 112573, 312841, 39340, 70445, 43867, 136240, 115829, 52823, 150410, 160790, 299071,
    12148, 45391, 38979, 115742, 80156, 70491, 80361, 123529, 61813, 266647, 39581, 282385,
    178127, 52835, 113078, 239797, 143103, 14437, 127465, 66807, 105576, 126023, 267189, 2280,
    80554, 260957, 1175, 299118, 48898, 115760, 109998, 12163, 268112, 188424, 266941, 261150,
    28786, 179357, 151409, 235527, 200157, 81964, 177958, 167042, 248210, 294461, 311512, 229468,
    178789, 301808, 243662, 29800, 72048, 73044, 61910, 254937, 371278, 149152, 209179, 96605,
    338008, 301625, 109768, 217717, 304307, 181322, 158729, 109825, 84557, 83212, 83354, 302169,
    15187, 162197, 16780, 16785, 310249, 288306, 248045, 3239, 5496, 309107, 4655, 41272, 194333,
    233977, 356718, 303084, 251166, 234095, 219076, 251541, 57765, 302747, 361296, 306037, 371160,
    331502, 306284, 371472, 44973, 313680, 371501, 352989, 371229, 366285, 44514, 60668, 77295,
    371518, 368120, 371246, 227577, 371521, 232848, 49066, 122308, 60976, 247032, 371348, 157480,
    359323, 78573, 220076]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [69604, 126922, 160675, 52544, 157729, 38781, 48452, 43566, 205395, 10103, 301584, 63588,
    208502, 94245, 266335, 26983, 208661, 100685, 79093, 64529, 69836, 37654, 69875, 26752, 120,
    408, 43713, 103108, 38919, 108728, 311012, 299007, 208116, 27788, 109197, 104331, 44015,
    42513, 142076, 129672, 10389, 277867, 109282, 61672, 293173, 79392, 280331, 139870, 217481,
    10505, 299, 298940, 49377, 44615, 303768, 240719, 48271, 34620, 303830, 160711, 10434, 195803,
    298982, 331595, 104115, 179217, 27929, 235421, 269928, 124888, 259247, 112084, 208164, 169590,
    199771, 70283, 128577, 43867, 124523, 165980, 70342, 70491, 220752, 310, 69371, 311408, 53968,
    49568, 35924, 147227, 162038, 12061, 272181, 315599, 79672, 235431, 95468, 44021, 108762,
    52803, 12230, 101571, 286832, 101012, 115760, 193886, 243517, 299052, 150442, 43967, 80156,
    205678, 299034, 1547, 35880, 299071, 161411, 163819, 35976, 35987, 30725, 79631, 299078,
    72797, 293893, 103385, 79908, 291316, 259163, 52823, 299136, 163074, 199552, 11613, 39472,
    71548, 13993, 151374, 261383, 12273, 45216, 71516, 70775, 64869, 63280, 229068, 44090, 1647,
    115818, 115829, 158938, 227842, 158017, 11455, 11457, 189988, 176855, 261150, 206420, 96323,
    3993, 64856, 299427, 351844, 223585, 71863, 239797, 370667, 168543, 160852, 13340, 301600,
    284738, 137139, 198595, 128931, 189841, 50910, 118172, 103282, 2280, 44039, 43931, 35123,
    193461, 151036, 170654, 221441, 140221, 80673, 28776, 209443, 200910, 1939, 250271, 187082,
    209085, 108925, 167063, 67158, 2796, 158539, 241223, 14885, 50496, 46191, 127779, 371540,
    180369, 325267, 242321, 229468, 95820, 113078, 12453, 104710, 13142, 301808, 269674, 235484,
    81441, 14169, 107372, 371560, 14245, 151552, 71471, 338008, 109768, 15019, 85633, 16573,
    299274, 222948, 15216, 102174, 118076, 41034, 175946, 343435, 3218, 83587, 4508, 126019,
    371580, 43251, 371599, 212403, 190502, 16160, 18133, 131395, 233977, 5148, 3664, 70662,
    104536, 142184, 188392, 267674, 105258, 158924, 299129, 40549, 37982, 52640, 13426, 325690,
    193933, 223104, 180409, 189663, 30771, 116671, 268114, 130384, 188424, 206315, 72846, 185795,
    13628, 13749, 327192, 223187, 316683, 312186, 299455, 44839, 55651, 112452, 200271, 55681,
    136684, 163160, 123332, 14140, 67429, 108023, 159137, 61910, 303177, 187768, 163423, 95932,
    299498, 130048, 335587, 73180, 290181, 116830, 228224, 163429, 371601, 181322, 130631, 96711,
    290825, 127442, 95600, 327362, 44717, 322621, 240577, 127311, 83354, 147720, 42824, 127465,
    302169, 237133, 128697, 3164, 170845, 165999, 84737, 250360, 109868, 161568, 40331, 334472,
    36523, 247128, 237138, 142375, 105576, 250675, 105600, 158760, 143394, 164651, 273168, 309107,
    4618, 41124, 181060, 151826, 240506, 319529, 201390, 116529, 309061, 153427, 261787, 29130,
    126305, 361428, 15963, 196643, 180040, 181593, 31771, 226539, 218465, 294707, 112840, 65275,
    85350, 41272, 282600, 162382, 17576, 50333, 195440, 105829, 193825, 220436, 206168, 241425,
    85506, 16318, 201522, 55574, 16362, 212718, 262294, 368577, 290296, 144687, 331734, 331757,
    18455, 267242, 341460, 201883, 213623, 334946, 371630, 355648, 202402, 335990, 334496, 219076,
    370791, 371636, 371648, 296448, 98992, 358271, 371678, 154065, 154100, 371688, 58104, 231193,
    194813, 371698, 352916, 227410, 225208, 299735, 99397, 299747, 371723, 371743, 249145, 22951,
    292242, 8600, 165916, 184162, 59544, 325415, 99548, 248123, 322283, 357061, 343202, 289440,
    184328, 371749]
private theorem eq28c0 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1, 1)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [358854, 23910, 371764, 165419, 211353, 184801, 193124, 121387, 184827, 99905, 297667, 216160,
    165511, 174626, 315628, 371246, 371788, 42213, 174950, 232743, 216600, 141524, 291444, 299913,
    336912, 232783, 265476, 134816, 371799, 371817, 371834, 336979, 333320, 333355, 308288,
    135628, 371841, 371870, 204878, 333578, 93470, 226376, 371348, 45139, 240363, 371366, 371882]
private theorem eq28c450 : m28c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1,
  1) c28c450 = m28 := by decide +kernel
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1, 1)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat :=
  [35, 26665, 129693, 100643, 48806, 260653, 94209, 499, 69903, 27164, 272232, 150281, 293756,
    123070, 157786, 27263, 123161, 69332, 157875, 300260, 241183, 115380, 104089, 53653, 123528,
    151023, 39172, 70452, 115361, 310152, 80541, 158401, 166003, 125155, 53448, 37859, 79718,
    261044, 62098, 12163, 39620, 61640, 80045, 288166, 175935, 111651, 369138, 5482, 44576,
    298944, 136321, 160790, 123184, 64888, 61722, 161335, 281643, 299012, 284651, 96152, 80795,
    364380, 247098, 209539, 201229, 81511, 226863, 217717, 300133, 125283, 4160, 17975, 18012,
    186009, 55104, 111594, 30074, 266794, 363940, 31881, 30554, 295224, 171431, 274676, 230849,
    214308, 302777, 321503, 75563, 366055, 177774, 370948, 347580, 99983, 333648, 371115, 124350,
    61496]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26581, 26665, 63060, 74, 34386, 82, 94209, 109172, 69903, 27164, 64641, 380, 150281, 169408,
    69332, 108736, 49283, 27263, 78888, 53653, 115584, 94319, 111322, 157875, 79035, 103130,
    27662, 125171, 299957, 270066, 157786, 44563, 150050, 217741, 80541, 62098, 101088, 61640,
    79994, 64022, 344030, 284651, 111651, 369138, 85696, 241148, 38523, 37644, 100753, 26747,
    35844, 150800, 158219, 123184, 1164, 39536, 129888, 12018, 268475, 53894, 199547, 70452,
    170625, 364380, 187610, 38288, 248003, 136715, 201229, 181311, 73187, 30074, 170899, 266794,
    4601, 250487, 147867, 117293, 30554, 67333, 212974, 111754, 371888, 300016, 22546, 347580,
    176992, 265978, 298586, 333648, 241941]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26581, 26665, 195200, 63060, 74, 100643, 82, 260653, 37676, 69903, 48806, 64641, 340031,
    293756, 150281, 49283, 69332, 44732, 78888, 53653, 115584, 94319, 27263, 157786, 157875,
    79035, 103130, 27662, 123184, 44563, 261044, 226487, 125171, 299957, 223623, 95907, 111651,
    115361, 136321, 35844, 150800, 79718, 49644, 64888, 129888, 123528, 268475, 299012, 344030,
    36171, 290872, 209539, 240970, 248003, 181311, 181466, 164303, 63387, 5482, 266794, 229582,
    171172, 85696, 241148, 117293, 363940, 31881, 67333, 171431, 194415, 371888, 225139, 318735,
    371907, 60407, 298586, 241941]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [111268, 35, 34386, 74, 94209, 129693, 34400, 94319, 293756, 272232, 380, 78888, 108736, 123070,
    150281, 100643, 169408, 44563, 115380, 46038, 279562, 39172, 125155, 111322, 53452, 261044,
    62098, 39620, 70452, 100798, 104089, 103160, 123184, 61640, 199547, 284651, 288109, 49750,
    369138, 38523, 115361, 125479, 44576, 26747, 150050, 30700, 35844, 49882, 158219, 129888,
    12018, 12163, 71014, 28569, 53894, 312841, 188265, 96152, 364380, 13771, 39602, 136715,
    201229, 97641, 226859, 217717, 284820, 279374, 30074, 151775, 261652, 30554, 356718, 295224,
    110442, 371927, 323582, 302777, 214439, 366055, 371950, 371959, 333648]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [69606, 126922, 157729, 100643, 260653, 48806, 63079, 43566, 38781, 69671, 301584, 10103, 69332,
    27263, 42581, 241183, 10230, 64529, 157786, 208116, 26752, 44732, 69836, 64641, 38919, 408,
    499, 79093, 142076, 43713, 27788, 104089, 79035, 157875, 148655, 44615, 69903, 115361, 45357,
    298940, 27407, 293173, 79437, 48271, 78803, 195219, 298944, 70080, 370642, 217481, 123528,
    259247, 160711, 100960, 115482, 128617, 193886, 94809, 27579, 79295, 104115, 34857, 302155,
    315599, 269928, 310152, 272342, 260851, 79908, 222584, 64739, 220752, 124888, 125171, 299957,
    69371, 331595, 240719, 37859, 49568, 150800, 261044, 35987, 198476, 80156, 101104, 163074,
    11457, 80541, 35924, 79718, 1647, 43967, 235431, 299034, 103130, 10563, 95468, 286832, 115760,
    125788, 124623, 243517, 259163, 79672, 27929, 53968, 12230, 12322, 79631, 161337, 299078,
    158401, 199771, 103385, 12061, 28592, 80045, 70491, 11806, 179217, 129522, 52803, 48899,
    39143, 105258, 27975, 299052, 222856, 261383, 31436, 220436, 12273, 45216, 299071, 112532,
    107956, 49644, 44090, 115818, 158277, 193461, 124523, 72797, 293893, 299012, 37982, 95692,
    28780, 200910, 229311, 223212, 299455, 169726, 360455, 239797, 72991, 187768, 301600, 290886,
    228274, 125877, 223383, 363940, 85503, 31912, 1547, 104536, 44039, 170654, 180506, 325690,
    116081, 304139, 112423, 116671, 261150, 221125, 206420, 250271, 201015, 299427, 45489, 187687,
    104904, 17760, 290872, 209539, 29785, 370667, 72048, 236451, 14241, 95932, 109768, 290181,
    300442, 282571, 198595, 167465, 74408, 189841, 125283, 16780, 16787, 109868, 111651, 111594,
    105044, 175956, 63387, 5482, 84894, 126019, 212403, 303201, 137611, 18135, 212139, 118172,
    132721, 233969, 5116, 85506, 201522, 3664, 103282, 136321, 54050, 70690, 28505, 2280, 80554,
    1175, 188393, 158924, 158930, 36069, 193933, 80673, 268114, 36171, 188426, 252775, 72826,
    282484, 128647, 115966, 103596, 128774, 340638, 166810, 292397, 303141, 12453, 55681, 301808,
    14136, 269674, 40106, 139091, 127006, 40734, 130048, 226863, 12599, 73180, 15019, 293477,
    130623, 181322, 302320, 95604, 316141, 151634, 327362, 302349, 131759, 84557, 16573, 282644,
    300457, 304768, 127465, 222948, 170845, 17975, 165999, 17988, 3182, 40989, 118076, 250360,
    144031, 343435, 107519, 105600, 83587, 118091, 73831, 164651, 255821, 273168, 4618, 31479,
    41120, 151826, 309217, 201390, 309063, 15858, 153427, 261787, 29130, 190502, 126305, 361428,
    17370, 140968, 181593, 123432, 218465, 294707, 65275, 98307, 85350, 208954, 212102, 266843,
    117293, 17576, 144499, 193825, 206160, 362197, 5148, 67335, 278253, 16362, 206857, 262294,
    354837, 140591, 290296, 319562, 126445, 309284, 144687, 371972, 171431, 123964, 212974,
    218783, 355642, 360344, 202402, 126601, 313477, 146170, 87556, 274676, 219076, 371401, 191398,
    296209, 199308, 371987, 371169, 182928, 369187, 214308, 362919, 370847, 291820, 372012,
    301040, 372024, 370888, 367692, 194813, 75659, 371436, 372040, 347936, 225139, 366055, 371324,
    120369, 314033, 301109, 227410, 353007, 225208, 309910, 370923, 371441, 299743, 194894, 59463,
    372063, 303422, 8600, 372072, 245922, 318538, 23478, 184306, 76973, 318735, 99765, 60382,
    184786, 372080, 174626, 315628, 365041, 372110, 315424, 42213, 141524, 291444, 372123, 345734,
    25164, 265476, 319001, 333355, 346483, 252570, 252585, 372142, 146908, 333618, 252696, 371348,
    372156, 371115, 371366, 371874, 281387, 136165]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35, 26581, 160675, 38763, 66783, 127364, 93932, 42623, 150281, 299007, 301759, 169438, 27276,
    340031, 108743, 211442, 94858, 39237, 166003, 199442, 37652, 45774, 148687, 28032, 42870,
    37603, 109197, 193383, 71516, 61734, 150638, 115903, 317578, 113052, 161398, 12219, 70836,
    39620, 286019, 96162, 269639, 288166, 223623, 262350, 130917, 79683, 53829, 70966, 101571,
    129899, 61722, 11319, 52640, 39340, 68401, 158316, 168884, 2796, 13014, 302599, 255715,
    108974, 159175, 179461, 254953, 309107, 67577, 3583, 181168, 74102, 305071, 372174, 370749,
    370778, 370791, 301077, 187908, 22400, 173493, 237965, 324210, 297667, 216160, 99983, 287875,
    25345, 61372, 241941]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [26581, 160675, 195200, 34365, 26665, 63060, 69875, 208661, 94245, 34655, 63594, 49283, 150281,
    48822, 103108, 94319, 266335, 129664, 199436, 340031, 299007, 112084, 37603, 11455, 128581,
    78888, 27662, 226487, 52823, 310, 108743, 288039, 27823, 11613, 115584, 260867, 30725, 169590,
    42870, 40549, 64022, 300248, 317578, 71548, 158316, 223623, 95907, 179461, 175946, 301924,
    355328, 181466, 109197, 277818, 64664, 123184, 52640, 158017, 189663, 30771, 271500, 161852,
    67158, 2796, 166325, 113086, 248003, 67429, 107372, 167357, 181311, 299498, 272898, 254953,
    137139, 334472, 266794, 4635, 171172, 85696, 196643, 136891, 67581, 218166, 74102, 331734,
    18455, 370749, 355648, 371888, 370791, 371501, 352916, 371764, 23939, 60407, 184801, 193124,
    216160, 372177, 185238, 240363, 241941]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26581, 34329, 195200, 34365, 26665, 63060, 66783, 127364, 69875, 249, 94245, 93932, 279246,
    27276, 34655, 301759, 48822, 266335, 49283, 27164, 150281, 303690, 340031, 64544, 226487,
    37603, 108743, 148687, 39237, 11455, 310, 26786, 53829, 70836, 288039, 30725, 151050, 286019,
    94869, 113052, 355328, 101045, 37652, 79683, 104739, 260867, 42870, 64022, 344030, 158316,
    223623, 10212, 277818, 39852, 70976, 158427, 115903, 317578, 96162, 327246, 271500, 198178,
    168884, 372199, 35625, 240970, 299498, 272898, 29890, 291008, 167425, 130917, 181466, 171172,
    319354, 62407, 226525, 103821, 67577, 74102, 31949, 299605, 283197, 118887, 371888, 6864,
    154380, 371764, 166676, 193202, 216160, 372177, 359306, 241941]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [35, 160675, 48822, 94245, 27164, 69875, 266335, 34655, 150281, 63594, 94209, 27276, 129672,
    299007, 100685, 26983, 123070, 293756, 112084, 79392, 199442, 44576, 300268, 10505, 151023,
    120, 43867, 52823, 166003, 310, 37654, 10389, 311408, 101571, 63280, 227842, 71548, 109197,
    12219, 30725, 123184, 61722, 169590, 39620, 150638, 11319, 317578, 130384, 300373, 179373,
    288166, 96323, 163131, 223623, 179461, 137139, 175935, 41034, 301924, 369138, 300358, 260867,
    52883, 12163, 40549, 52640, 206315, 185795, 13668, 108925, 158539, 186696, 2174, 113078,
    67429, 61910, 108974, 13340, 220517, 127442, 322621, 85633, 151691, 83354, 125846, 302169,
    65105, 15216, 102174, 334476, 30074, 105576, 309107, 43261, 4635, 171172, 67577, 5251, 295224,
    331734, 331757, 267242, 372174, 370749, 370791, 302033, 321503, 214382, 301077, 187908,
    371501, 340179, 352916, 324183, 370907, 324210, 301151, 177774, 372208, 297667, 216160, 99983,
    371246, 371788, 174950, 350001, 287875]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35, 69606, 26665, 160675, 100643, 48452, 38781, 34400, 205377, 301584, 63588, 46038, 199186,
    129693, 115380, 94209, 10103, 199420, 26747, 69673, 220089, 205395, 293756, 142076, 34620,
    123070, 26752, 104089, 408, 129672, 125479, 108728, 300179, 111322, 169408, 37654, 299007,
    44576, 115361, 42513, 109197, 303768, 633, 10714, 10389, 79392, 303795, 240719, 123161, 27164,
    79485, 128621, 78888, 43867, 70058, 10571, 101012, 271397, 44702, 235417, 179217, 61640,
    158017, 52823, 11873, 125155, 70452, 299, 193383, 96134, 151023, 115829, 163074, 259247,
    70445, 45391, 123529, 284651, 52640, 80156, 103160, 115760, 299052, 312841, 70491, 235431,
    160790, 108762, 49882, 49568, 34857, 101571, 35987, 193886, 157982, 35924, 268255, 103512,
    261044, 62098, 61722, 39620, 150638, 3788, 200026, 188313, 140221, 1915, 72846, 206416, 96323,
    151374, 101396, 113078, 125846, 31438, 17576, 63807, 118172, 241425, 35880, 299071, 2280,
    70775, 158219, 64869, 1175, 38097, 142184, 169226, 44759, 28569, 227842, 39581, 325690,
    189988, 314948, 169866, 288148, 1939, 71119, 176855, 261150, 13628, 364380, 179373, 222597,
    299369, 288109, 179439, 300604, 52835, 340648, 71863, 229468, 239797, 338238, 255715, 67429,
    14169, 168543, 136715, 143099, 81511, 123372, 315606, 284820, 14437, 241244, 137139, 83354,
    147720, 84594, 302169, 181409, 102174, 50910, 4340, 369138, 180732, 3239, 126023, 368568,
    43261, 16160, 153554, 31881, 267189, 294389, 116581, 193825, 302563, 30554, 206168, 5148,
    350900, 356718, 103282, 28509, 260866, 1438, 80361, 229068, 199753, 64888, 43931, 35123,
    12163, 13426, 188265, 96152, 316104, 180771, 81032, 30771, 268112, 80795, 188424, 80812,
    185795, 310872, 123318, 294427, 29539, 28786, 300373, 221125, 13668, 340638, 28844, 223187,
    72888, 81964, 30872, 167042, 167063, 64856, 299455, 2136, 303141, 71851, 180369, 55651,
    104710, 2963, 351857, 13159, 128877, 29000, 107372, 136492, 40734, 72048, 61910, 254937,
    371278, 290168, 97641, 13340, 299498, 338008, 301625, 226859, 109768, 372239, 217717, 163429,
    179461, 127442, 127870, 278081, 83212, 85633, 261997, 320171, 304763, 176141, 248287, 127465,
    241335, 15187, 116922, 3151, 15216, 372254, 4160, 50884, 16780, 16785, 40989, 41034, 301924,
    161568, 48642, 334476, 107511, 30074, 105576, 105600, 117045, 309107, 41124, 167511, 151826,
    250487, 16141, 170566, 96076, 252970, 105829, 220436, 233977, 241444, 16362, 5251, 262294,
    85896, 293303, 132859, 295224, 331757, 372258, 110442, 341460, 311741, 201799, 201883, 234095,
    263353, 202618, 219076, 372280, 306037, 370813, 291757, 214308, 296448, 98992, 323582, 302777,
    291812, 253244, 102652, 58104, 371476, 254801, 44973, 231193, 75563, 323855, 372298, 75628,
    166178, 371501, 259910, 299674, 285590, 296965, 155085, 366055, 352916, 328367, 155416,
    301151, 347394, 184162, 372313, 328644, 370948, 99548, 347471, 314143, 248123, 292731, 372335,
    371333, 215644, 372345, 184328, 62696, 307233, 45698, 44514, 297667, 372360, 216160, 24290,
    372368, 257671, 99983, 315628, 60668, 371246, 227577, 258946, 78053, 134600, 225980, 129641,
    269419, 126799, 372395, 134793, 134816, 232848, 49066, 315648, 247032, 371348, 333648, 302880,
    372408, 122918, 124350, 235635]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [100633, 107, 38763, 127259, 43589, 104048, 94404, 272232, 64529, 169438, 499, 266514, 107781,
    27788, 5306, 199442, 142111, 39172, 120, 136240, 129529, 53452, 157899, 294000, 95678, 208251,
    27732, 269928, 85444, 42762, 300358, 129971, 150861, 286832, 48898, 109998, 67389, 12884,
    13823, 279914, 118076, 310249, 201289, 5496, 196209, 38523, 266350, 35018, 44021, 269631,
    12219, 368551, 150950, 260957, 111849, 115818, 193461, 116060, 282385, 169847, 136552, 54809,
    142221, 304191, 179357, 82013, 104904, 311512, 178789, 187611, 299216, 73044, 209179, 181309,
    96605, 95932, 294323, 198595, 268685, 162197, 3182, 30112, 143394, 73831, 273170, 4655, 3583,
    242945, 365727, 6121, 44928, 197891, 57765, 370847, 306284, 120122, 371698, 240173, 193275,
    284305, 368203, 235935, 314645, 359323, 149884, 220076]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [111268, 34386, 94245, 127259, 52544, 100798, 78818, 43713, 108736, 208116, 69875, 169438, 380,
    44615, 27788, 272232, 160711, 104115, 104331, 266514, 193322, 107781, 142111, 243517, 269928,
    39172, 64529, 53452, 1520, 129888, 120, 310, 311012, 26983, 45216, 1547, 30725, 1647, 103385,
    12061, 70342, 49750, 15019, 343435, 282600, 38523, 3664, 129738, 30700, 39385, 48598, 63280,
    79634, 44090, 109998, 162038, 124523, 188392, 281643, 71014, 267674, 53896, 34965, 223104,
    40603, 2445, 206254, 12695, 282385, 136552, 55597, 130384, 13749, 13771, 187082, 209085,
    39602, 81441, 303177, 169937, 116830, 198595, 279374, 190128, 116967, 36523, 31269, 151775,
    201289, 143394, 261652, 241143, 41272, 18133, 331734, 371927, 330832, 371678, 371698, 354509,
    368203, 371834, 333355, 308288, 372420, 240363]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [52544, 127259, 94245, 43566, 260653, 43713, 266335, 79093, 78818, 69332, 272232, 208116, 499,
    293173, 44615, 27788, 241183, 160711, 199442, 157786, 331595, 136240, 26983, 104331, 104115,
    220752, 310152, 124888, 39172, 44732, 64529, 53448, 79295, 315599, 269928, 299034, 12273,
    1547, 79718, 300358, 63280, 30725, 52883, 158401, 103385, 36046, 12061, 209443, 95820, 15019,
    17975, 343435, 5482, 282600, 18133, 3664, 54050, 45216, 12230, 39530, 79631, 44090, 115818,
    124523, 293893, 281643, 158938, 48271, 170654, 40603, 29453, 206254, 54184, 136552, 130384,
    67158, 247098, 104904, 311512, 12453, 13142, 40106, 261383, 299216, 303177, 163423, 96605,
    116830, 15037, 198595, 18012, 250360, 109868, 175946, 111594, 31275, 143394, 73831, 164651,
    4635, 241143, 41272, 181168, 16318, 201522, 331734, 171431, 355531, 197891, 274676, 371698,
    372445, 336558, 115351, 371834, 333355, 371115, 61496, 240363]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [111268, 38763, 127259, 107, 100798, 193322, 108736, 79093, 94404, 44615, 169438, 64529, 272232,
    38839, 266514, 107781, 320148, 104331, 39172, 120, 266350, 142111, 129529, 53452, 1520,
    124488, 227, 42762, 27480, 368551, 189309, 39530, 63280, 79634, 284659, 267674, 299954, 46750,
    55597, 49750, 163423, 310249, 201289, 5496, 38523, 113529, 131534, 94129, 285647, 294000,
    44021, 269631, 44039, 300358, 48898, 109998, 281643, 71014, 208251, 38979, 36046, 34965,
    116060, 40603, 12695, 112416, 282385, 136552, 142221, 71188, 200138, 200997, 73050, 286209,
    96605, 123391, 294323, 162197, 236838, 4275, 190128, 151775, 105629, 143394, 196209, 4655,
    163264, 209395, 18133, 85444, 331734, 372455, 365727, 357938, 44928, 197891, 87556, 344868,
    306284, 127155, 120122, 372473, 284305, 368203, 33897, 216802, 289800, 314645, 372420, 359323]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [52555, 63079, 93951, 114800, 26615, 93932, 66783, 260653, 43603, 94234, 78803, 217471, 66902,
    27164, 44732, 34706, 27276, 64503, 199442, 248, 69737, 103090, 27263, 199, 37652, 157786,
    260685, 10434, 277818, 148655, 103036, 108743, 300220, 157875, 43713, 79035, 26724, 100845,
    69903, 199186, 64490, 34471, 26853, 330331, 10601, 129755, 39285, 95088, 68361, 39095, 148687,
    199578, 27407, 157964, 94929, 70080, 211434, 94531, 28168, 369533, 335502, 94858, 28032,
    180223, 312803, 338032, 37758, 308885, 27881, 161398, 107956, 39143, 95428, 312131, 64552,
    79933, 112496, 68517, 300268, 80179, 11455, 28025, 53829, 79718, 124592, 169537, 27975, 11199,
    317541, 80313, 369015, 286019, 115903, 291505, 94809, 199702, 248841, 108796, 39340, 49137,
    123115, 124888, 267659, 247819, 42745, 317578, 291474, 912, 107919, 310164, 39421, 11806,
    129861, 27579, 279844, 260914, 150853, 300278, 49644, 161337, 108379, 79956, 136291, 109462,
    205662, 94869, 112062, 299034, 80292, 71516, 112532, 28509, 11689, 80630, 261044, 151050,
    70690, 35185, 52883, 150899, 272342, 28410, 188393, 125788, 136321, 158277, 158401, 1675,
    272418, 1709, 272042, 199234, 293895, 70857, 28569, 95468, 79631, 123528, 112573, 205841,
    260851, 103282, 1396, 48899, 158924, 1786, 260845, 2445, 301881, 317754, 95692, 180506,
    148982, 68401, 96213, 147284, 2468, 272561, 81789, 61864, 285502, 340638, 220158, 261160,
    82892, 54322, 252853, 2030, 317644, 321294, 82901, 189728, 360455, 200193, 72991, 14136,
    38329, 223289, 72042, 29844, 108974, 236451, 272100, 211910, 50609, 100899, 36069, 272513,
    112579, 288068, 236741, 304191, 46785, 201584, 178244, 71119, 372484, 206314, 128647, 286829,
    180482, 299354, 196518, 175870, 28846, 69457, 113052, 206460, 178127, 109707, 272481, 291531,
    13030, 221156, 71835, 104904, 50507, 17760, 290872, 44198, 109726, 163160, 123332, 143074,
    151495, 107368, 158631, 261383, 13248, 299487, 149008, 95932, 130052, 110081, 211888, 259193,
    304288, 125924, 180716, 30120, 17070, 35760, 372503, 330360, 31799, 85400, 186727, 55510,
    228307, 152960, 85503, 278253, 200783, 223151, 266887, 292431, 109655, 80746, 180578, 101309,
    193673, 108389, 42897, 365083, 303987, 116278, 49766, 294246, 96423, 55632, 46827, 54400,
    13057, 240417, 109522, 228204, 167093, 12453, 268316, 40077, 54166, 50107, 71995, 370667,
    212477, 262324, 163454, 127288, 222905, 304426, 243344, 55760, 319479, 346060, 3116, 124754,
    367362, 4309, 313081, 162272, 255343, 140835, 68459, 30110, 105044, 161979, 312200, 367384,
    233916, 372527, 118115, 200538, 304876, 105109, 55245, 211122, 159494, 51086, 110267, 131187,
    262166, 143592, 144293, 229841, 312174, 368898, 206744, 143620, 317628, 273604, 208952, 35777,
    237217, 317727, 109952, 105801, 31851, 248023, 363940, 98368, 3605, 29235, 5116, 38067, 16326,
    5276, 267214, 262294, 326507, 112902, 97287, 170613, 82944, 268168, 2951, 71926, 209539,
    211929, 244225, 362107, 309007, 181334, 152246, 239678, 40827, 151634, 302349, 304409, 143874,
    180884, 261957, 278081, 282449, 131759, 117635, 282644, 170802, 190096, 317664, 153191,
    185966, 97815, 189795, 126128, 198595, 162181, 338132, 170078, 250671, 194182, 223383, 84666,
    4255, 65465, 109010, 372539, 56368, 163576, 317776, 4324, 109868, 56391, 273435, 31298,
    285753, 140433, 170870, 144058, 357816, 130936, 55133, 229567, 300541, 127112, 5482, 31436,
    273168, 368568, 105647, 261639, 262141, 4738, 17099, 236904, 346554, 105090, 15593, 309145,
    152664, 344248]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [170080, 294880, 310271, 268449, 43277, 167603, 320126, 348528, 309214, 110296, 178189, 117167,
    233799, 181564, 303221, 190297, 294944, 123434, 179104, 136891, 206799, 217907, 3583, 259288,
    147876, 152040, 235504, 152059, 132721, 40512, 355344, 140591, 74204, 340528, 67628, 62083,
    226613, 304710, 228224, 73215, 40188, 40205, 73288, 131687, 83132, 45516, 83152, 73340, 96780,
    261601, 320171, 50734, 364420, 55744, 178289, 236829, 243866, 4155, 152460, 152493, 3188,
    67222, 137388, 139477, 50181, 170956, 85696, 170452, 55209, 167224, 162308, 198172, 3444,
    360539, 65674, 140503, 312225, 200648, 54707, 4951, 14700, 41309, 50397, 208986, 305071,
    317881, 305077, 218516, 212860, 18277, 177510, 196714, 287272, 144687, 348844, 250867, 368919,
    295285, 171431, 300782, 356868, 47204, 291402, 188622, 372555, 315751, 113775, 18598, 313226,
    190990, 327490, 98644, 295356, 258540, 258557, 372571, 133193, 309332, 171650, 309349, 290367,
    218716, 145079, 177896, 5867, 98695, 372587, 372603, 107593, 368635, 309363, 267919, 352277,
    295509, 295528, 372611, 372632, 145277, 201852, 300867, 249039, 262803, 110471, 283035,
    372650, 317909, 19075, 317925, 317939, 274278, 288638, 372668, 86789, 67659, 57055, 237612,
    317978, 87006, 258680, 372686, 145610, 288717, 371136, 57198, 114121, 57210, 372692, 171903,
    334950, 19733, 369162, 19794, 258701, 337211, 305701, 57381, 357541, 305748, 357560, 327675,
    202483, 20135, 312376, 87423, 357571, 20237, 256528, 296017, 171929, 210013, 372709, 372722,
    207176, 315323, 352479, 182739, 332203, 351207, 102501, 118898, 371401, 372737, 253131,
    315829, 318063, 312777, 318079, 274801, 20572, 20688, 309736, 372752, 306062, 296272, 371169,
    368660, 368974, 372781, 235815, 230981, 312444, 372787, 41655, 372813, 74959, 343303, 313567,
    372820, 214308, 254152, 315343, 88100, 288954, 318179, 316320, 7055, 154061, 372846, 214382,
    110687, 253216, 318204, 318234, 318271, 367653, 344008, 227324, 372850, 372868, 313667, 67757,
    119495, 231193, 318288, 306329, 372894, 370888, 21296, 309853, 317183, 249827, 254181, 372899,
    32872, 154380, 194803, 372918, 88646, 283467, 51388, 172882, 202974, 318360, 372932, 321741,
    89047, 119748, 214685, 126676, 58815, 224931, 296734, 372945, 319780, 365138, 318400, 309882,
    318431, 346135, 369896, 371208, 347147, 214909, 356746, 89362, 187908, 75782, 372964, 199046,
    89512, 173276, 129400, 372976, 328302, 220672, 278472, 89557, 225139, 363209, 366055, 364808,
    373002, 259331, 59358, 349329, 173407, 155138, 120338, 348454, 102697, 360797, 275963, 318483,
    89815, 301109, 302053, 89966, 128220, 99388, 299743, 90068, 318512, 373015, 225325, 178614,
    248134, 343202, 373027, 373043, 368533, 203465, 373069, 23478, 373072, 33475, 373092, 373105,
    360063, 203568, 373134, 9026, 199115, 373149, 334542, 349500, 370988, 9117, 333050, 99697,
    297375, 315410, 356392, 260411, 189074, 271913, 311566, 215841, 373163, 195146, 278626,
    373170, 373196, 246221, 373213, 178677, 318735, 23939, 331245, 60284, 215990, 370235, 312656,
    91250, 343838, 210844, 297591, 318828, 174454, 193202, 121453, 48402, 91336, 259692, 373216,
    276678, 373232, 307724, 314348, 246399, 340797, 174626, 99983, 220729, 373262, 365041, 77272,
    339617, 373264, 373288, 317337, 156639, 371035, 124878, 318921, 42215, 318934, 326847, 225877,
    25029, 371469, 298038, 25078, 25097, 242910, 318959, 92356, 298099, 232812, 78228, 78263,
    259985, 373303, 277187, 284368, 219940, 204434, 25412, 319001, 78349, 336994, 25495, 204666,
    286807, 252606, 106755, 298304, 100203, 25688, 298335, 345994]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [370484, 373319, 373332, 290749, 360201, 319077, 141754, 319093, 373349, 135483, 302128, 298480,
    373369, 373379, 373395, 303597, 373410, 208621, 319187, 247657, 319205, 252668, 141844,
    329474, 66234, 319273, 373425, 308718, 373446, 205103, 205156, 34237, 351732, 63042, 239391,
    160609, 372156, 34268, 48446, 298820, 61496, 373468, 157510, 122985, 373477, 373502, 236037,
    93816, 353793, 78735, 26540, 373509, 373531, 326361]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1,
  1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [267835, 30, 93917, 48123, 38763, 34368, 157737, 78788, 125509, 128468, 125120, 53422, 125498,
    217, 38896, 149, 301759, 66344, 140003, 42621, 208157, 310123, 264, 49308, 293640, 124454,
    10212, 45357, 412, 161391, 49228, 208652, 217531, 34690, 107876, 124478, 10423, 48228, 252741,
    106965, 10473, 250098, 266428, 163053, 136225, 239556, 53485, 373543, 210891, 180168, 330953,
    11481, 10172, 658, 79611, 112131, 28368, 845, 208513, 351558, 125189, 39157, 222539, 189120,
    908, 319333, 199679, 129139, 100879, 293943, 268209, 70510, 103242, 197543, 312841, 101069,
    196119, 11400, 139939, 111828, 103196, 70836, 211475, 291327, 79672, 70445, 70966, 129899,
    169227, 1198, 48946, 284660, 70738, 71053, 301782, 1264, 300358, 35242, 163794, 70560, 299127,
    150912, 268140, 351078, 267694, 29312, 71795, 293513, 62253, 71912, 217666, 160916, 373563,
    169958, 73630, 16918, 17413, 369272, 239932, 16087, 115757, 196015, 52858, 101570, 49932,
    158140, 36023, 79973, 311100, 124623, 29299, 12079, 280357, 45305, 136625, 303974, 260171,
    209004, 130351, 196488, 111579, 261320, 261150, 286959, 2659, 46339, 250295, 151105, 270893,
    167042, 95744, 82112, 189328, 117442, 239591, 29000, 244009, 181309, 80855, 223643, 315606,
    236447, 81560, 73144, 152217, 168561, 73366, 244246, 304469, 294578, 40940, 302653, 278170,
    84767, 68716, 260297, 304511, 206648, 4512, 244106, 63416, 5579, 190417, 152752, 110280,
    343872, 85206, 15963, 132434, 211148, 144405, 55485, 212100, 117258, 140529, 278225, 61985,
    150715, 104440, 158237, 49915, 35211, 35964, 61734, 169597, 112330, 269917, 286170, 189589,
    200814, 369131, 85587, 290805, 3803, 209025, 308911, 169866, 3868, 269639, 36188, 108898,
    266941, 29532, 158316, 252771, 101160, 200157, 71644, 71254, 168494, 3933, 13823, 294300,
    300604, 30872, 3961, 54340, 311542, 312180, 82076, 209499, 300426, 261213, 188444, 351644,
    196443, 229340, 351880, 136492, 54568, 46411, 228214, 13312, 103740, 304067, 335592, 96652,
    209595, 271422, 200353, 81585, 116787, 130267, 317658, 107424, 53064, 152373, 167465, 190116,
    242375, 140406, 96884, 50867, 105507, 162237, 241359, 243881, 107479, 241307, 137266, 36481,
    55115, 117776, 43199, 111594, 4415, 175956, 115122, 64220, 117026, 51018, 4624, 325044,
    255948, 151823, 284888, 85749, 4809, 30213, 144182, 179578, 68759, 153361, 209313, 18065,
    218128, 346283, 15858, 47054, 226525, 152929, 181152, 220857, 250728, 84078, 322242, 171507,
    320243, 86232, 337719, 118279, 373575, 230202, 237341, 244496, 373584, 305244, 227015, 373610,
    133308, 373621, 365688, 56893, 149564, 56897, 19752, 367511, 373640, 274619, 209972, 321484,
    213850, 367530, 202586, 319732, 305823, 312451, 368471, 311357, 346899, 172424, 344973,
    309818, 369030, 106289, 320940, 21268, 373661, 7508, 318324, 231330, 214715, 320958, 173094,
    183700, 192364, 290496, 367828, 311004, 346199, 173987, 45039, 368802, 343616, 269305, 321068,
    156122, 291977, 292259, 321087, 321100, 276604, 204128, 187970, 343853, 373672, 373688,
    321920, 373700, 253485, 373718, 259012, 257936, 287875, 221895, 60850, 373736, 322156, 106740,
    373749, 254285, 238985, 322185, 265905, 135529, 139017, 300062, 217121, 370559, 175392,
    337031, 135866, 100441, 226322, 324894]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [49200, 100643, 48163, 93971, 53430, 298914, 26900, 64641, 104048, 94479, 101045, 10230, 27308,
    78847, 185738, 139825, 28304, 126931, 289952, 34518, 188, 39495, 105261, 43708, 95636, 42540,
    267995, 315970, 764, 44018, 49579, 108810, 61796, 28703, 44105, 28434, 27450, 14807, 169673,
    48342, 326894, 132012, 53133, 181037, 166438, 226707, 31837, 43589, 315703, 103491, 70686,
    12219, 35027, 53846, 196106, 95622, 158260, 267665, 266647, 303711, 150638, 220129, 81257,
    228341, 211810, 179449, 270911, 163132, 2165, 255636, 116728, 187107, 217953, 261106, 105360,
    82580, 102091, 304334, 335601, 41045, 66807, 118090, 200425, 65591, 247207, 272955, 331419,
    304628, 206801, 85376, 153891, 373765, 251697, 281148, 172586, 183293, 119984, 306643, 322282,
    355087, 76871, 373790, 297536, 373796, 165483, 368120, 279728, 373819, 204829, 93506]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [108708, 48163, 49505, 48806, 34505, 293781, 37559, 64641, 69696, 314906, 27308, 34912, 42587,
    272257, 94479, 488, 53399, 43967, 266354, 293770, 104115, 70036, 26847, 126931, 331595, 79908,
    45868, 289952, 70364, 10024, 101045, 43708, 66951, 226487, 198476, 169506, 35397, 80541,
    40537, 53846, 320587, 28385, 61796, 193461, 150755, 150638, 28718, 30744, 316123, 137231,
    346770, 50995, 139123, 361428, 209708, 206801, 79683, 103491, 64769, 54050, 80554, 310439,
    12322, 115818, 42868, 37982, 28434, 103207, 29329, 304126, 101660, 189676, 303666, 261102,
    81257, 14807, 186365, 223218, 104879, 49684, 299412, 36300, 229446, 13049, 163132, 242150,
    187107, 42824, 166299, 144031, 111651, 301923, 247135, 118090, 212744, 200498, 83628, 151826,
    3283, 200582, 113433, 319510, 319354, 97100, 16036, 320793, 249046, 20127, 231267, 312498,
    119820, 231619, 173075, 358659, 297295, 373790, 227520, 165483, 93418]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [49200, 166778, 49505, 48163, 108708, 53430, 314906, 293781, 26900, 34912, 34779, 10230, 66328,
    27308, 94479, 488, 43967, 331595, 126931, 185738, 298914, 139825, 39495, 198476, 289952,
    109401, 101045, 43708, 35988, 95636, 188, 45198, 94368, 26847, 80541, 40537, 288039, 28385,
    150755, 42868, 127278, 326894, 50995, 139123, 361428, 209708, 226707, 42834, 79683, 272092,
    103491, 70686, 44018, 282188, 68510, 108810, 12322, 95622, 61796, 80600, 266605, 161374,
    220129, 373829, 186365, 74298, 186389, 169673, 299412, 229446, 270911, 116313, 163132, 2165,
    163140, 187107, 300610, 151529, 159137, 54547, 82580, 348079, 166299, 170374, 15296, 247135,
    118090, 53133, 65591, 181059, 3281, 200582, 97100, 206801, 153891, 373844, 231267, 312498,
    231619, 119984, 373790, 373871, 122134, 373876, 319177, 93418]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [69629, 93971, 100643, 48163, 94129, 94404, 104048, 27308, 101045, 10230, 42587, 185738, 139825,
    488, 128626, 293770, 39495, 289952, 188, 70036, 105261, 43708, 293187, 35027, 11126, 158260,
    66384, 198476, 85376, 315970, 129940, 196106, 95622, 1817, 150638, 3723, 13159, 17785, 317600,
    212050, 41045, 132012, 53133, 55864, 181037, 226707, 34518, 54050, 12273, 168461, 70594,
    28703, 267665, 266647, 38979, 39662, 185753, 269937, 200787, 101660, 189676, 303913, 81859,
    189288, 81257, 299369, 211808, 49684, 261581, 179449, 82935, 163132, 169263, 2165, 116728,
    130537, 304438, 335601, 166299, 140777, 144031, 66807, 16890, 118090, 30132, 272955, 102311,
    337673, 373891, 153891, 373765, 251697, 231319, 119928, 365272, 306643, 368797, 194933, 76871,
    281905, 373796, 165483, 368120, 284327, 93418, 93506]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30, 315666, 38773, 38763, 34505, 43566, 69647, 48806, 157737, 42623, 301759, 128468, 69696,
    104183, 497, 53399, 169438, 101045, 266354, 34912, 10212, 10024, 68984, 340031, 79093, 412,
    42587, 64641, 49308, 293781, 488, 45357, 555, 160763, 69863, 27175, 94479, 252741, 104089,
    322200, 272257, 272151, 217485, 103207, 269867, 79787, 373908, 279252, 103130, 79437, 101068,
    197543, 43967, 249554, 11485, 49444, 70966, 293971, 45405, 331595, 66951, 71053, 226487,
    198476, 150499, 45868, 38094, 95483, 94651, 148700, 79908, 70364, 27441, 259163, 220752,
    37603, 104115, 373543, 27419, 129899, 70560, 284660, 95556, 139364, 103242, 220117, 269928,
    11400, 288039, 103385, 28718, 150912, 291327, 169506, 160711, 79611, 370642, 64760, 70775,
    129940, 70836, 66984, 299052, 109401, 125171, 10701, 104739, 104430, 35397, 80541, 254484,
    40537, 29277, 310439, 44090, 299012, 37982, 211475, 104486, 242137, 125189, 129522, 72783,
    196107, 105258, 158427, 43839, 79672, 28780, 104879, 16920, 181152, 79683, 139033, 64769,
    53968, 61745, 54050, 12273, 12230, 266632, 12322, 11696, 35248, 193461, 36023, 42868, 136625,
    103543, 170143, 269639, 142870, 282484, 45484, 355302, 222856, 268536, 48360, 97655, 82639,
    278193, 189370, 17198, 117180, 199943, 140992, 150755, 303711, 11532, 64828, 189676, 112932,
    116671, 36171, 266901, 158316, 189288, 29573, 67147, 107995, 81981, 2739, 54340, 187687,
    255647, 242150, 117442, 14050, 319445, 128851, 160916, 223623, 30975, 315606, 81585, 53064,
    152379, 50165, 73483, 166299, 40989, 140796, 316710, 84763, 346770, 105600, 83587, 211008,
    212744, 164651, 151826, 212371, 313121, 15762, 319354, 361428, 171032, 253994, 369272, 226517,
    294677, 98307, 206815, 206131, 84197, 322827, 272093, 268232, 80554, 115818, 112330, 28261,
    269917, 104618, 158938, 311100, 12079, 29329, 209025, 229412, 252775, 250639, 294204, 168884,
    127429, 223218, 103618, 107323, 311542, 218214, 312186, 299427, 14885, 117425, 35625, 201194,
    108025, 228214, 101886, 103730, 67474, 301600, 139439, 226863, 259256, 239638, 137231, 304438,
    304768, 55735, 167465, 142352, 72425, 17988, 162237, 144031, 111651, 272914, 229519, 186009,
    16884, 117780, 111594, 175956, 63387, 143395, 73831, 83628, 55864, 50995, 151823, 187207,
    115145, 206045, 45561, 319488, 132153, 294858, 131140, 321418, 56025, 82740, 139123, 365480,
    3511, 189922, 147521, 110280, 319423, 294649, 15858, 40423, 29149, 126305, 47054, 211140,
    83937, 144405, 294707, 239932, 209385, 201435, 137611, 211043, 267180, 16117, 266843, 286286,
    16174, 63474, 159548, 113549, 5157, 74102, 16362, 337915, 313151, 354837, 3664, 309251,
    165890, 325326, 327074, 290326, 373932, 352186, 133148, 145015, 373951, 319625, 86618, 369662,
    111714, 313359, 218822, 63543, 202131, 256414, 319653, 319676, 107610, 6497, 322069, 263080,
    87125, 373956, 373972, 244982, 295957, 141306, 373640, 335238, 146170, 373985, 68871, 75040,
    344920, 362942, 119345, 301040, 374000, 219251, 326386, 260205, 358445, 283419, 231267,
    334026, 326755, 341809, 224958, 173075, 173112, 374028, 290496, 347162, 374040, 356214,
    374055, 366312, 297295, 203622, 370199, 319824, 106620, 215858, 328889, 358816, 204077,
    361134, 297536, 227520, 204128, 60349, 184786, 368065, 121514, 374076, 33794, 374088, 291444,
    303535, 284327, 321928, 257936, 25321, 374099, 298204, 343672, 269804, 33979, 106805, 374116,
    366888, 217035, 359237, 258251, 370559, 355144, 111244, 207972]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [267835, 48123, 142, 49505, 180168, 34779, 37559, 157815, 49293, 125122, 149, 199400, 49228,
    10423, 94201, 26847, 124454, 264, 136208, 239556, 293770, 48228, 129848, 303885, 293943, 188,
    112131, 79995, 199679, 124478, 45198, 136225, 45844, 52858, 61796, 169227, 142984, 10473,
    1264, 300358, 150836, 163794, 80366, 28385, 38979, 45279, 285650, 136547, 250271, 299412,
    158190, 373563, 152217, 200353, 241287, 117026, 4624, 244106, 5579, 18065, 150715, 69441,
    320587, 150638, 286171, 111828, 267694, 148764, 282390, 197561, 189715, 101160, 168494,
    310198, 151105, 13312, 109747, 209595, 73366, 190116, 97957, 294578, 302653, 73630, 301923,
    355328, 55115, 260297, 115122, 64220, 255948, 362169, 85749, 195331, 179578, 31633, 346283,
    103821, 227015, 320262, 374132, 320858, 374159, 374163, 367511, 274619, 209972, 154021,
    374190, 312024, 369030, 75563, 358722, 192886, 210345, 321068, 373790, 291977, 374207, 371047,
    317222, 25345, 163685, 175392, 100441, 343115, 334880]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [26581, 34365, 63060, 34329, 93917, 195200, 63127, 27056, 34779, 34685, 49505, 26648, 208502,
    199400, 157815, 142, 10103, 37559, 150283, 180168, 49293, 94290, 38919, 64052, 315599, 69371,
    26911, 270737, 94775, 80327, 45198, 199386, 70930, 115760, 28385, 1647, 266545, 95153, 79755,
    109736, 171172, 124464, 64529, 45230, 124523, 199771, 286171, 247838, 312822, 250271, 109768,
    26752, 107810, 66468, 52803, 205880, 70423, 285650, 193933, 197583, 108898, 95730, 13014,
    14074, 301808, 101912, 244298, 355328, 3218, 18017, 107541, 320106, 315050, 132340, 319529,
    201390, 103821, 67577, 233977, 201522, 357503, 299605, 209972, 67722, 371888, 6864, 119717,
    328178, 371764, 337295, 166676, 349769, 372177, 188056]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26581, 48123, 63060, 34329, 93917, 195200, 34779, 45169, 49505, 157815, 125122, 150283, 49293,
    142, 94048, 160727, 37559, 49220, 107016, 38919, 10423, 69371, 136208, 150561, 80327, 10172,
    160774, 315599, 199679, 45198, 26911, 1647, 150665, 823, 37812, 45230, 69441, 80366, 28385,
    286171, 247838, 285650, 271484, 200123, 250271, 109768, 142984, 3218, 200498, 4624, 171172,
    18065, 10473, 107810, 150836, 53756, 111828, 319333, 35457, 267694, 261102, 62184, 108898,
    320473, 299367, 72939, 294300, 151105, 14007, 209499, 101912, 244024, 301923, 355328, 273444,
    46962, 255948, 5579, 320106, 162365, 201390, 103821, 331342, 294979, 348155, 299605, 209972,
    305845, 374223, 41504, 6864, 369803, 321518, 119713, 231619, 210345, 347647, 373790, 166676,
    374207, 195188, 175392, 100441]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [267835, 26577, 48123, 100643, 63127, 27056, 26648, 69671, 49293, 10423, 10103, 10230, 199400,
    38919, 26911, 311026, 270737, 94714, 79995, 124464, 293770, 534, 115540, 94775, 45230, 69371,
    10473, 100879, 300358, 1438, 280392, 70423, 285650, 109736, 311054, 1264, 115760, 38979,
    79755, 250271, 299455, 14074, 158190, 18017, 4870, 163794, 35987, 193886, 169227, 124523,
    266545, 142744, 45279, 111828, 260171, 36095, 62184, 327246, 310198, 196533, 301808, 109768,
    55115, 319407, 18065, 162365, 201390, 102311, 103821, 16036, 234185, 320858, 374225, 367511,
    274619, 209972, 75563, 301077, 119713, 328200, 192886, 210345, 368999, 374207, 178706, 25345,
    277572, 334880]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54c0 : List Nat :=
  [16, 315666, 48123, 108708, 38773, 157737, 34368, 48806, 310123, 301759, 128468, 125120, 279246,
    49505, 37559, 26847, 45169, 94201, 64641, 101045, 68984, 124478, 34779, 10212, 188, 412,
    293781, 94048, 208652, 340031, 94368, 10423, 34912, 126931, 10473, 488, 27703, 106965, 49308,
    49228, 136225, 79251, 259226, 34604, 193443, 303830, 79437, 239556, 272257, 303885, 129139,
    346677, 322200, 94479, 373543, 266428, 103207, 293640, 139870, 43967, 44554, 104115, 27630,
    272275, 125189, 10701, 331595, 841, 198476, 70364, 197543, 136208, 10736, 104739, 80366,
    220339, 150565, 112131, 79683, 211475, 79908, 129832, 127278, 45198, 37603, 45844, 40537,
    68510, 52867, 299012, 284660, 150912, 226487, 291327, 299052, 49537, 70966, 129940, 28368,
    70836, 169227, 66984, 267665, 70738, 37982, 158427, 124502, 169506, 109401, 79672, 70290,
    160711, 11400, 139033, 64769, 104430, 80541, 310439, 71091, 150892, 129899, 28385, 150755,
    158140, 36023, 38123, 64116, 103242, 80020, 150665, 80196, 220752, 235424, 125171, 199679,
    351078, 220797, 104879, 142984, 54050, 268209, 80554, 52858, 104440, 12322, 288039, 61796,
    193461, 280392, 42868, 79973, 124623, 80327, 220117, 319333, 136625, 130351, 127029, 3868,
    36171, 233600, 127725, 282484, 259386, 101160, 13712, 2739, 250295, 82112, 160916, 373563,
    315606, 236447, 244246, 50165, 181387, 166299, 5579, 369272, 80344, 12273, 49915, 35211,
    112330, 303711, 311100, 30744, 267694, 200814, 29329, 304126, 311440, 29371, 290805, 293227,
    196492, 54757, 80673, 294164, 48327, 197561, 308911, 206303, 261102, 189715, 62184, 29532,
    158316, 81876, 217943, 29569, 123580, 168884, 170168, 103618, 294300, 186389, 270893, 316123,
    355302, 14885, 222860, 293513, 288181, 242150, 300610, 223623, 151529, 223643, 73366, 142352,
    190116, 84763, 166344, 260299, 248951, 49832, 181466, 63387, 117026, 200498, 55864, 50995,
    85749, 45561, 168658, 139123, 110280, 361428, 153499, 226525, 206801, 212100, 322827, 325326,
    272092, 44018, 129522, 268232, 69441, 268253, 12230, 49932, 67006, 11532, 111828, 82800,
    250135, 3803, 304175, 40643, 268114, 269639, 108898, 229412, 80811, 189288, 14807, 13749,
    45484, 186365, 168494, 261336, 169168, 2700, 294204, 127429, 292399, 151105, 312186, 299412,
    14007, 209499, 187687, 300426, 117442, 35625, 163140, 128829, 159137, 279900, 46411, 103740,
    109747, 169958, 81560, 209595, 55735, 143941, 72425, 97896, 320665, 138813, 221205, 4263,
    294578, 40940, 18012, 162237, 302653, 111651, 272914, 16884, 55115, 117780, 111594, 36512,
    304812, 118090, 357834, 181487, 175956, 64220, 291611, 212744, 83628, 139507, 325044, 255948,
    181059, 241148, 362169, 294858, 159481, 137487, 309167, 55997, 179578, 131140, 200582, 149284,
    209313, 365480, 313121, 181109, 189922, 319510, 319354, 361646, 40406, 15858, 47054, 211148,
    17413, 253994, 294665, 279412, 144405, 152929, 181152, 97100, 303302, 209708, 239932, 211043,
    16117, 266843, 124908, 286286, 84172, 348155, 113549, 346803, 117315, 302563, 50370, 74102,
    31949, 337915, 350917, 313137, 354837, 3664, 309251, 165890, 320243, 86232, 311720, 230202,
    374250, 373932, 322063, 133132, 230237, 258575, 267249, 295556, 149564, 357939, 374257,
    295610, 313359, 182273, 374283, 251239, 300931, 319676, 107610, 141306, 373640, 358063,
    296005, 274619, 209972, 305845, 41504, 335091, 374291, 224221, 354979, 6864, 374318, 374334,
    75040, 172397, 288964, 293703, 119345, 374190, 312024, 369030, 159775, 301040, 322108, 374000,
    373844, 172556, 7419, 231267, 189215]
private theorem eq54c0 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1, 1)
  c54c0 = m54c0 := by decide +kernel
private noncomputable def c54c450 : List Nat :=
  [318324, 165053, 312498, 334018, 231619, 224958, 374347, 176428, 290496, 89298, 356198, 186182,
    110904, 374357, 108134, 173987, 358722, 343616, 347647, 370199, 373790, 291977, 106620,
    321893, 374207, 204128, 121514, 247566, 60532, 195188, 340367, 297770, 374374, 342700, 308085,
    219808, 373700, 259012, 374391, 122134, 25321, 322156, 254285, 160416, 160436, 175392, 93418]
private theorem eq54c450 : m54c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1,
  1) c54c450 = m54 := by decide +kernel
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1, 1)
  (c54c0 ++ c54c450) = m54 := (fastChain eq54c0 eq54c450)
private noncomputable def c55 : List Nat :=
  [49200, 267835, 166778, 37522, 149, 217, 78788, 160727, 264, 27308, 66328, 10172, 26900, 124454,
    49293, 38763, 107876, 157851, 38896, 235266, 53422, 289952, 222539, 43708, 34690, 1264, 35242,
    70560, 189120, 53430, 45357, 103196, 150836, 908, 112163, 139939, 326894, 244009, 244106,
    226707, 161391, 252741, 48228, 140003, 43658, 70686, 115757, 150715, 282190, 35988, 293034,
    80600, 48946, 80432, 29299, 70445, 252771, 200157, 222617, 74298, 46339, 261213, 188444,
    54547, 73144, 170374, 15296, 115122, 65591, 153361, 152752, 85206, 132434, 224758, 281519,
    183700, 368802, 321068, 373871, 374415, 253485, 373718, 370559]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [26577, 93917, 63060, 195200, 37522, 38763, 157770, 34505, 26808, 27175, 43566, 38919, 79093,
    264, 49293, 150283, 69696, 10024, 10172, 37812, 27889, 160727, 104183, 266354, 160763, 555,
    370642, 160774, 150836, 157851, 70560, 27441, 259163, 315599, 200123, 250271, 164651, 252741,
    53968, 35964, 266632, 1443, 101068, 35988, 28261, 80432, 28718, 95556, 312822, 64828, 299367,
    95730, 107995, 72939, 299427, 84774, 355328, 273444, 247128, 339703, 3218, 346770, 46962,
    83587, 319409, 55485, 140992, 209385, 98827, 374223, 68871, 119713, 161666, 374423, 297295,
    166676, 258251]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26577, 93917, 195200, 166778, 37522, 157770, 149, 61552, 27175, 180168, 79093, 66328, 49293,
    107876, 69696, 26900, 150283, 104183, 10172, 37812, 27889, 160727, 160763, 34690, 547, 370642,
    160774, 27441, 259163, 279338, 266354, 157851, 43658, 44052, 35242, 64921, 103385, 908,
    166002, 247838, 312822, 139939, 273444, 247128, 164651, 244106, 226707, 198424, 79045, 140003,
    282190, 279572, 1112, 150836, 1443, 35988, 293034, 80432, 95556, 29299, 189120, 112163,
    200786, 268484, 299367, 222617, 72939, 46339, 226805, 73144, 15293, 4415, 273163, 46962,
    115122, 294907, 319409, 132434, 209385, 363955, 56808, 351716, 119713, 183700, 161666, 173314,
    203622, 166676, 314290, 291466, 234916]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [267835, 93917, 217, 38763, 43566, 34505, 149, 42587, 27175, 180168, 27308, 49293, 264, 124454,
    266354, 104183, 53485, 69696, 160763, 129840, 53399, 38896, 45357, 27889, 293943, 101068,
    289952, 189120, 252741, 45868, 35397, 103385, 79995, 222539, 43708, 27419, 150715, 1264,
    35242, 70560, 28718, 908, 242137, 158190, 241287, 346770, 164651, 244106, 48228, 373908,
    103491, 53968, 35964, 150836, 163794, 29279, 1198, 28261, 139939, 303666, 252775, 286959,
    222617, 107995, 188444, 304067, 73144, 137231, 42824, 131905, 73483, 96884, 46962, 115122,
    255821, 309108, 151826, 153361, 132434, 55485, 140992, 373584, 320262, 56808, 367511, 119820,
    173075, 173094, 183700, 297295, 321068, 227520, 371047, 253485, 257936, 287875, 100309,
    370559]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59c0 : List Nat :=
  [267835, 100643, 38763, 34505, 301759, 266350, 53399, 169438, 125498, 266354, 66344, 149, 94209,
    293743, 94083, 499, 10024, 42587, 269867, 10267, 299007, 109187, 10230, 293770, 412, 128537,
    488, 124454, 10423, 10473, 252741, 208652, 45357, 78961, 264, 285984, 27788, 104089, 163053,
    37859, 103130, 79467, 176824, 11485, 28368, 103207, 27144, 303104, 331595, 303788, 211442,
    633, 27419, 163794, 169227, 28718, 302155, 94651, 103242, 43967, 100879, 1438, 115728, 139364,
    150410, 45942, 129848, 359955, 66951, 150638, 34965, 140033, 269928, 79295, 70560, 71053,
    104486, 198476, 222539, 125189, 293943, 129940, 70510, 61722, 48946, 301782, 220129, 70423,
    35397, 128626, 1264, 70966, 169506, 938, 45279, 79755, 61745, 38094, 196015, 39504, 129899,
    115818, 150979, 38979, 268140, 111828, 40537, 284660, 291327, 14724, 13014, 160916, 54050,
    12273, 115757, 300358, 104440, 35964, 1809, 193461, 66984, 269913, 36095, 221464, 67075,
    40643, 229394, 266903, 36188, 143055, 46335, 29573, 294204, 13823, 104879, 71914, 30975,
    46411, 261407, 152206, 304067, 209595, 97655, 85633, 83288, 137231, 55864, 85749, 50274,
    206075, 369272, 181152, 16036, 140529, 35211, 61734, 124623, 260171, 189676, 303666, 3868,
    269639, 62184, 327246, 223549, 281650, 29556, 101160, 200157, 71644, 222617, 310198, 288166,
    300604, 2739, 49684, 169628, 4010, 299455, 169263, 117425, 128851, 13159, 221361, 72028,
    29000, 158190, 40687, 14958, 130452, 317600, 244009, 152217, 200353, 130580, 304307, 243814,
    194114, 15054, 14430, 35708, 262350, 3043, 131815, 112487, 96884, 72440, 166299, 40940, 73630,
    241359, 140796, 374447, 286241, 346770, 105600, 206648, 212744, 4624, 244106, 41139, 151826,
    369579, 220844, 195331, 30213, 212371, 179578, 18065, 15762, 31633, 294649, 15858, 83879,
    17387, 144405, 199943, 199952, 140992, 16087, 268232, 260957, 5306, 266647, 35459, 103543,
    189981, 210969, 54773, 259696, 252775, 195656, 114967, 189288, 299369, 103618, 201015, 294300,
    35550, 311542, 308979, 13970, 62253, 67173, 300426, 242150, 255715, 14050, 71946, 217666,
    196447, 250146, 301803, 54566, 228214, 101886, 226863, 96652, 168561, 130267, 195405, 290180,
    46865, 84451, 233862, 105394, 159213, 282571, 170259, 29965, 159242, 280099, 102047, 212302,
    107424, 304438, 53085, 97957, 166859, 300510, 97997, 144031, 272914, 68716, 53106, 260297,
    153284, 54629, 111594, 304812, 147480, 30132, 115122, 73831, 294847, 255821, 31494, 151823,
    236884, 187207, 206045, 4809, 131136, 321418, 85040, 149284, 209313, 164686, 162365, 319510,
    374450, 346283, 244120, 40423, 132403, 152943, 102311, 84078, 239932, 273252, 201435, 85876,
    18408, 132984, 355431, 319596, 316238, 373584, 227015, 230250, 230311, 352267, 211214, 368371,
    149564, 249046, 368937, 111718, 313351, 202131, 256414, 6497, 320858, 374163, 322069, 374225,
    137981, 133661, 374468, 373956, 337933, 295957, 367511, 373640, 274619, 63866, 213850, 255151,
    202586, 153723, 368952, 357268, 269124, 371410, 303395, 47399, 293157, 320299, 348580, 99009,
    321503, 344920, 166883, 296486, 119345, 126638, 159775, 119463, 21047, 245412, 358445, 154363,
    75563, 231319, 301077, 183328, 306518, 306541, 321719, 369864, 341809, 214715, 173075, 320958,
    173094, 59013, 374028, 155203, 314033, 237965, 324210, 321002, 309910, 76278, 328516, 339174,
    326107, 162673, 210345, 269305, 297295, 219523, 91047, 349636, 368063, 53265, 91122, 361134,
    374207, 178706, 297536, 165443, 343853, 349975, 345734, 284327, 371047, 238831, 257936,
    374495]
private theorem eq59c0 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 1, -1) (0, 1, 1)
  c59c0 = m59c0 := by decide +kernel
private noncomputable def c59c450 : List Nat :=
  [308149, 326595, 287875, 25345, 298204, 219990, 322146, 277305, 111146, 308329, 163685, 135529,
    300062, 374504, 370559, 321683, 334425, 175392, 277572, 374523, 308675, 93540, 374542, 207972,
    205086]
private theorem eq59c450 : m59c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 1, -1) (0, 1,
  1) c59c450 = m59 := by decide +kernel
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, 1, -1) (0, 1, 1)
  (c59c0 ++ c59c450) = m59 := (fastChain eq59c0 eq59c450)
private noncomputable def c60 : List Nat :=
  [30, 93971, 78788, 48123, 105, 69629, 157737, 48806, 26648, 208157, 125120, 42621, 128468,
    112236, 53422, 46038, 94404, 49304, 43776, 48228, 250098, 161391, 104263, 49228, 458, 210891,
    124478, 104048, 217531, 150497, 104115, 79611, 239558, 39042, 189120, 129139, 103196, 221356,
    95321, 142744, 312841, 70445, 70036, 112131, 268209, 112178, 199679, 12219, 196119, 1198,
    36023, 35264, 211475, 12102, 11400, 68465, 269631, 101069, 169597, 45305, 136625, 267694,
    111579, 97399, 2663, 2165, 162237, 84767, 64220, 4655, 190417, 61985, 150715, 196106, 70836,
    95622, 2294, 158938, 311100, 12079, 185753, 269937, 196488, 101660, 169866, 314970, 97433,
    266941, 29532, 158316, 81859, 81257, 71254, 344100, 168494, 3933, 168884, 177966, 163116,
    54340, 211808, 312180, 351880, 243662, 97641, 103740, 301625, 315606, 140367, 317658, 31093,
    130537, 53064, 152373, 335601, 294578, 302653, 241307, 66807, 55115, 316553, 132012, 304511,
    181037, 280426, 115145, 284888, 304565, 153361, 189922, 31597, 261435, 85206, 132392, 226525,
    97100, 56201, 259113, 218729, 133577, 213639, 19752, 118598, 367530, 296421, 306284, 344973,
    369030, 164996, 367664, 7508, 231330, 119928, 196969, 369308, 192364, 290496, 306643, 346199,
    342246, 368037, 345555, 281905, 204128, 368120, 106740, 238985, 319956, 308438, 62916, 265905,
    217100, 100441]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [30, 38773, 298900, 48123, 43566, 63127, 157737, 10103, 27056, 26648, 48806, 293781, 199400,
    69647, 26911, 49304, 104183, 226450, 37603, 69371, 101045, 43776, 64641, 160763, 124464,
    94479, 270737, 217485, 150499, 27175, 311026, 103196, 221356, 80541, 104115, 94775, 49444,
    101068, 112178, 161811, 64760, 36023, 103385, 142744, 197543, 242137, 160711, 311054, 196107,
    299012, 176007, 79908, 70364, 43839, 79672, 163116, 109736, 17198, 147840, 272093, 269631,
    129522, 12219, 29277, 44090, 124523, 208756, 39620, 95556, 63618, 11400, 285650, 136625,
    28780, 142870, 158316, 206420, 196533, 29785, 48360, 82639, 115145, 4870, 56025, 344094,
    361428, 64769, 53968, 95321, 72783, 49568, 12230, 12322, 35987, 11696, 49932, 193886, 28261,
    105258, 266545, 299052, 36171, 116145, 168884, 223218, 292399, 54340, 211808, 268536, 35625,
    140297, 138764, 209609, 53064, 304768, 152379, 167465, 111651, 55115, 175956, 211008, 164651,
    43261, 18017, 196630, 319488, 370680, 153361, 189922, 319423, 29149, 47054, 293523, 83937,
    226517, 294677, 218465, 294707, 111688, 212100, 209385, 319653, 133577, 207001, 141306,
    369833, 119363, 374000, 248429, 231267, 369308, 290496, 374055, 176511, 368999, 108656,
    204077, 25321, 346441, 233019, 106805, 366888, 370529, 374559, 355144, 122732]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [30, 38773, 48123, 78788, 157737, 48806, 125120, 42621, 128468, 101045, 53422, 94201, 64641,
    27175, 34912, 49308, 10212, 94479, 48228, 373908, 69002, 239556, 272257, 104115, 45868, 49228,
    160763, 27889, 197543, 124478, 161391, 79611, 112131, 211475, 160711, 199679, 189120, 80541,
    29277, 299012, 103385, 70364, 52858, 101069, 196119, 36023, 79908, 299052, 43839, 11400,
    136625, 373543, 64769, 268209, 150715, 12322, 70836, 28385, 42868, 150912, 12079, 286170,
    267694, 209004, 28780, 54340, 261581, 299412, 190116, 84767, 64220, 291611, 361428, 303302,
    206801, 79683, 272093, 12230, 310439, 49932, 67006, 28261, 150755, 158938, 311100, 79672,
    29329, 290805, 3803, 36171, 80811, 29532, 158316, 71254, 168494, 168884, 107995, 292399,
    151105, 107323, 312186, 35625, 221180, 221392, 373563, 103740, 315606, 53064, 167465, 97896,
    294578, 162237, 302653, 111651, 229519, 113214, 55115, 117776, 175956, 211008, 117026, 164651,
    83628, 167507, 304835, 362169, 5579, 115145, 159481, 153361, 139123, 189922, 31597, 110280,
    29149, 47054, 17413, 226525, 212100, 230202, 352186, 56899, 319676, 107610, 374159, 263080,
    20127, 209972, 367530, 305823, 369030, 374000, 306307, 224792, 231267, 224958, 290496, 289513,
    106620, 321893, 204128, 374568, 321928, 25323, 373736, 238985, 49074, 366888, 62916, 289882,
    265905, 374591]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [93971, 107, 63127, 78788, 69647, 26648, 125506, 10103, 199400, 103011, 100697, 226450, 34684,
    199374, 260667, 103108, 43776, 26911, 104191, 124464, 53422, 46038, 161391, 125479, 94404,
    34518, 150499, 272000, 210891, 27175, 160763, 205522, 39042, 161811, 217531, 198482, 196107,
    169597, 28703, 107050, 104048, 311054, 104115, 95321, 112178, 189120, 303869, 311026, 103196,
    368551, 49882, 29277, 196119, 44090, 12100, 45775, 27604, 10888, 368869, 221356, 12219, 35987,
    208756, 111863, 70364, 293971, 157982, 43839, 293756, 269631, 35056, 49568, 95483, 103512,
    293875, 124517, 35264, 63618, 136625, 294281, 97399, 69411, 2659, 201636, 337981, 268536,
    294070, 221392, 13340, 73258, 152373, 130839, 113214, 38400, 261435, 344094, 259074, 109937,
    150299, 272093, 68465, 64769, 72783, 70930, 101068, 101012, 185753, 52640, 252755, 97433,
    205728, 229412, 29539, 303926, 179357, 13734, 168494, 168884, 13834, 223218, 107323, 211808,
    177027, 158320, 82175, 319444, 54894, 243662, 97641, 80855, 277885, 304101, 130537, 74343,
    95959, 127442, 312972, 82564, 374600, 66807, 304511, 175956, 64220, 4655, 117079, 53146,
    196630, 304565, 153361, 56461, 255000, 270622, 261771, 199931, 111688, 85897, 270232, 259113,
    218729, 234095, 255104, 133577, 241529, 20127, 367530, 263535, 119073, 269117, 306284, 369030,
    214479, 7487, 368730, 368740, 199060, 296998, 369927, 346199, 176511, 368999, 108660, 368037,
    297475, 60314, 208426, 374568, 368120, 235935, 169116, 25323, 160362, 374622, 106805, 62916,
    217100, 374638, 122732]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35, 38763, 100633, 108707, 34400, 107, 220089, 94238, 34518, 66902, 69696, 94209, 293756,
    94127, 46038, 34684, 535, 26853, 104048, 37652, 169438, 124488, 124464, 285625, 27226, 125479,
    94404, 199420, 103036, 42676, 217, 42587, 42762, 109197, 312790, 100845, 488, 547, 10303,
    10383, 79044, 176824, 300179, 157899, 136240, 115602, 27419, 10888, 266429, 45843, 368869,
    229264, 317006, 103368, 104359, 104263, 287209, 303795, 312803, 128621, 210778, 39504, 49882,
    28509, 310439, 35987, 5306, 303788, 79251, 103160, 158145, 163074, 115525, 80243, 312841,
    368301, 80156, 268255, 48898, 96134, 63618, 115903, 221061, 11400, 70452, 70235, 196015,
    104440, 150861, 71014, 28571, 109418, 107901, 247957, 12100, 107919, 49676, 108304, 46024,
    70445, 104425, 243582, 193481, 157982, 316024, 70283, 125155, 368551, 49568, 260957, 103512,
    2294, 66984, 61813, 34965, 243538, 39581, 348600, 28029, 160790, 293904, 1175, 45391, 11846,
    11873, 150950, 70952, 1438, 80361, 229068, 269631, 199753, 43923, 35248, 169226, 35018, 64869,
    1809, 266632, 260866, 36069, 304124, 3788, 180771, 200026, 253728, 304191, 140239, 142928,
    211753, 71115, 200083, 95726, 29539, 179357, 179384, 368888, 42911, 286959, 28816, 158320,
    312180, 294461, 169701, 2136, 308983, 82944, 52835, 311512, 188436, 312892, 143103, 228107,
    130052, 101921, 126094, 149105, 269937, 13426, 312869, 29329, 288068, 45414, 294163, 210969,
    112932, 282385, 142221, 268112, 335536, 12774, 211660, 180451, 116193, 327150, 179373, 200157,
    12869, 310198, 177329, 71715, 177958, 82013, 2796, 36277, 82063, 209140, 2148, 82975, 304239,
    13970, 13057, 367341, 178789, 13144, 95845, 55681, 300083, 243662, 104936, 72042, 14169,
    13248, 312848, 139045, 61910, 226613, 109825, 162148, 127442, 312972, 83231, 153187, 83354,
    65364, 176141, 84594, 109569, 311584, 242375, 236846, 105502, 17988, 3182, 4340, 16890, 36537,
    291673, 5496, 267080, 158779, 190179, 67279, 4738, 17099, 169285, 4870, 105737, 301979,
    312997, 179578, 15686, 313120, 16141, 370692, 194333, 193825, 128951, 285714, 294281, 130084,
    130304, 96213, 299173, 130356, 169866, 3844, 62184, 80795, 180476, 266941, 223549, 185795,
    294427, 14769, 81249, 299369, 35507, 206411, 69457, 12936, 167042, 28948, 337981, 82086,
    81360, 71361, 2951, 187611, 338238, 236623, 136478, 54515, 148992, 29800, 83054, 250400,
    158659, 96605, 312902, 130267, 294496, 300630, 72242, 162105, 164515, 218233, 131687, 84480,
    16526, 167430, 95604, 127870, 278081, 116864, 85631, 15112, 294323, 364420, 16648, 140714,
    143941, 194172, 55789, 15187, 223411, 186416, 73540, 255754, 105505, 140812, 105555, 66807,
    310764, 31298, 151731, 180716, 180732, 132017, 31394, 63392, 4731, 311660, 4830, 168658,
    167547, 190221, 161023, 300697, 144202, 201363, 206703, 301994, 50264, 344094, 4951, 85400,
    110336, 105215, 131381, 260635, 109607, 40526, 304641, 50364, 153065, 355346, 5251, 313151,
    240520, 354973, 62083, 180767, 163954, 96152, 97473, 104818, 13823, 201636, 29621, 55632,
    107209, 67173, 241312, 29000, 38383, 254953, 304407, 102047, 190049, 50704, 83277, 126132,
    125846, 241335, 300464, 116510, 262076, 180978, 181409, 139461, 5414, 50884, 181426, 300489,
    159280, 301924, 313081, 369138, 334476, 368568, 4655, 311461, 38400, 105111, 196630, 161987,
    110244, 167584, 271623, 143582, 255000, 72656, 3583, 63484, 102335, 250585, 252970, 311685,
    220436, 84179, 74171, 97287, 111889, 304285, 13340, 209197, 29864, 233714, 217717]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [97671, 229673, 137182, 189795, 211977, 3151, 372254, 162197, 139107, 4179, 4449, 117021, 55864,
    170566, 348153, 181755, 85876, 327383, 218544, 144655, 313183, 273826, 374647, 313206, 352033,
    268733, 113672, 86148, 327460, 316216, 288474, 315784, 374658, 102444, 329956, 313226, 300806,
    218699, 241032, 5754, 295440, 312068, 256190, 274123, 118538, 362633, 368609, 251098, 244646,
    311733, 18997, 240463, 295547, 313321, 242945, 374686, 113982, 357938, 374689, 6175, 305417,
    368937, 234095, 295650, 344476, 309469, 57019, 300915, 133503, 374717, 274337, 374728, 295676,
    202002, 292621, 244846, 251274, 62562, 371137, 305564, 57210, 374739, 87496, 87505, 296017,
    118818, 229137, 6706, 313459, 234240, 32467, 313477, 87556, 41543, 323342, 313514, 194689,
    251541, 271127, 374764, 194742, 234257, 353970, 306037, 36979, 374772, 98939, 159680, 374795,
    274910, 331502, 166088, 361694, 296344, 230973, 368679, 228580, 313567, 374815, 6965, 306156,
    153896, 214308, 374824, 374845, 7026, 306193, 313612, 374850, 316334, 352679, 327895, 344920,
    313621, 321700, 374872, 306284, 119301, 313637, 374886, 41677, 231169, 154278, 296514, 313680,
    67783, 316391, 374900, 313702, 177112, 154342, 313733, 32820, 75544, 75563, 47437, 88537,
    47441, 109075, 313756, 306403, 283467, 281163, 167885, 58387, 359387, 355982, 183403, 335023,
    192042, 374915, 330492, 345177, 21627, 361472, 68921, 374930, 374955, 21743, 253405, 374971,
    313843, 69537, 313875, 183775, 33241, 264231, 166178, 222117, 120122, 356763, 306724, 374990,
    22355, 8027, 51531, 75832, 215036, 22497, 188882, 89584, 155117, 349354, 155175, 369439,
    313936, 173456, 199086, 313958, 313968, 215197, 313994, 275944, 173516, 314025, 106516,
    120446, 99393, 194894, 314090, 120634, 238089, 155416, 155424, 106573, 215421, 307029, 22998,
    238188, 314143, 245964, 23220, 8681, 240602, 155598, 128367, 8799, 192657, 307126, 371333,
    346199, 121012, 374993, 367992, 8886, 375017, 339825, 215644, 360954, 366285, 249216, 59909,
    375037, 302067, 195059, 368990, 307318, 307342, 203656, 297323, 375048, 215754, 361046,
    375062, 375084, 184456, 161742, 368999, 321101, 174275, 90943, 215841, 165383, 276510, 47791,
    350980, 44514, 339577, 314313, 24290, 314332, 314348, 348340, 276753, 179881, 228784, 9766,
    99983, 307762, 68143, 103969, 121772, 148881, 297820, 375096, 51825, 24647, 279497, 100084,
    125402, 314425, 375109, 91846, 134281, 77681, 265233, 24864, 375131, 241973, 77829, 53304,
    375145, 238650, 302271, 124878, 368120, 235220, 370353, 225877, 134600, 78091, 303535, 370372,
    281327, 175014, 314517, 52052, 129641, 325493, 375153, 92408, 336952, 238831, 69323, 60774,
    235935, 122202, 25300, 375179, 49066, 298162, 375192, 314585, 25463, 343672, 78349, 122308,
    375201, 374622, 122381, 308271, 60976, 291198, 314645, 345917, 92802, 324814, 139222, 277346,
    277368, 61102, 308329, 49081, 141737, 265764, 319983, 374116, 360201, 314691, 329300, 100278,
    157233, 157346, 135447, 333519, 314723, 93104, 208011, 150231, 324904, 136002, 314793, 217336,
    146981, 302880, 359323, 363837, 106921, 375223, 235661, 314847, 139290, 371134, 314879,
    317291, 26526, 375233, 168383, 157716]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [48107, 3, 267835, 69629, 66781, 63129, 26648, 157744, 78788, 93981, 93932, 42540, 293743,
    94129, 310124, 43589, 220107, 128481, 38896, 10473, 310419, 499, 269867, 114834, 199, 27788,
    111559, 68234, 260737, 52613, 264, 303758, 34471, 161393, 217531, 303769, 220334, 115574,
    100752, 389, 259579, 68245, 157831, 279278, 104298, 115728, 178925, 140018, 28703, 160814,
    36016, 311100, 199474, 12122, 158237, 129899, 124616, 301782, 12273, 150788, 39124, 109998,
    193461, 28544, 158292, 38979, 45305, 189607, 196149, 189314, 375256, 198295, 239754, 270911,
    72991, 236577, 29744, 95325, 80095, 12219, 35056, 104536, 95483, 2280, 28512, 70788, 95121,
    35102, 124600, 163794, 158903, 107956, 185753, 103543, 142847, 314956, 236480, 180582, 139376,
    211640, 285510, 221156, 266983, 14885, 200232, 2963, 210991, 71912, 317829, 375274, 212204,
    72318, 105395, 188450, 95978, 181648, 101984, 97719, 188348, 374600, 236715, 144031, 15277,
    111652, 201253, 127129, 164640, 105647, 35738, 131117, 309145, 187620, 189309, 136446, 1398,
    270034, 163835, 70510, 196119, 80238, 111849, 79941, 115760, 61722, 70560, 123529, 272342,
    208251, 268140, 1238, 142119, 193926, 116639, 375287, 12695, 180348, 101686, 1915, 97399,
    178127, 54148, 54868, 187436, 169263, 2256, 164453, 261213, 71946, 81431, 217666, 170736,
    116802, 280475, 169977, 72282, 131679, 73286, 217848, 110096, 178271, 29965, 117609, 329993,
    261615, 107394, 167153, 256068, 15137, 316153, 304768, 170041, 335601, 72468, 223438, 304492,
    65153, 223048, 50934, 5454, 310249, 31269, 73730, 197682, 84859, 117838, 143426, 4624, 31507,
    109876, 136877, 273231, 67559, 344258, 268449, 36674, 151985, 17259, 113411, 194382, 368323,
    375311, 375320, 295198, 368349, 288461, 18505, 237255, 311715, 369383, 56734, 227015, 335869,
    310778, 213337, 258667, 65881, 255104, 305494, 6615, 375330, 120512, 328516, 247465, 375352,
    307001, 316483, 59398, 367885, 324376, 165915, 283976, 316511, 162697, 195014, 155915, 369097,
    369042, 215706, 238517, 375361, 307280, 23631, 207599, 215833, 318685, 9301, 90955]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [26628, 100643, 205400, 48219, 248, 78803, 34505, 311045, 64712, 128537, 107168, 972, 107829,
    94849, 293943, 299060, 151023, 115396, 129716, 254641, 129816, 266524, 11570, 220129, 10003,
    10230, 95622, 163890, 13520, 102144, 78961, 142111, 70780, 287235, 125632, 101069, 112573,
    1198, 284660, 44105, 260907, 270567, 369131, 101198, 196443, 113112, 111384, 72363, 211962,
    48556, 226629, 316165, 96808, 16677, 102189, 280817, 40290, 16828, 309085, 117081, 164319,
    259751, 187516, 113735, 369404, 369070, 221622, 311485, 241518, 215305, 316636, 249184,
    307221, 317401, 328745, 297407]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [100643, 48219, 69673, 120, 123070, 34505, 199442, 293770, 235442, 299007, 189481, 10230,
    111322, 104089, 408, 938, 44576, 94849, 266524, 161811, 12163, 45775, 115396, 43867, 129993,
    70539, 151023, 269913, 180555, 241003, 83420, 102144, 310490, 94087, 260914, 108762, 72783,
    70930, 48599, 11044, 112573, 221087, 43839, 167063, 220506, 340648, 325267, 233661, 255670,
    196447, 179461, 212222, 85633, 170802, 48556, 316553, 117079, 262149, 375382, 295408, 254361,
    253830, 182269, 6497, 301109, 339751, 48722, 155532, 316636, 249184, 317401]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [100643, 205400, 248, 120, 199442, 293770, 64605, 299007, 128537, 107168, 107829, 161811,
    104089, 254641, 938, 78961, 408, 11532, 220129, 189956, 142111, 95622, 70539, 112573, 269913,
    72363, 310490, 10230, 70930, 49916, 163890, 284660, 44105, 260907, 369131, 40077, 196447,
    111384, 179461, 101971, 170259, 85633, 170802, 131828, 48556, 316165, 65078, 102144, 72504,
    309085, 316553, 73831, 117079, 85749, 259751, 375398, 369514, 369070, 221622, 311485, 6497,
    215305, 48722, 320518, 307221, 317401, 297407]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [100643, 205400, 48219, 120, 279560, 34505, 235442, 64448, 64712, 107168, 107829, 189481, 972,
    44576, 104089, 43867, 248849, 94849, 293943, 49916, 266524, 161811, 115396, 129716, 260914,
    97321, 70539, 151023, 44105, 180555, 272480, 113112, 83420, 310490, 153347, 94087, 108762,
    48599, 287235, 101012, 284660, 95678, 39442, 177046, 211846, 220506, 340648, 325266, 233661,
    44198, 117445, 40077, 304246, 151461, 35630, 140637, 212222, 151672, 170802, 48556, 16685,
    112789, 16828, 309085, 316553, 137425, 85749, 259751, 187516, 213034, 86405, 369070, 311485,
    241518, 301109, 215305, 307009, 283941, 155532, 316636, 184193, 249184, 328745]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [48107, 26665, 26615, 298900, 69647, 9955, 157744, 93981, 26648, 34505, 314906, 120, 69673,
    269867, 266350, 26752, 103041, 43589, 299, 293743, 34620, 408, 63160, 142076, 205377, 63588,
    123070, 235442, 104089, 44554, 43867, 293850, 53540, 179217, 52629, 94714, 266524, 293926,
    823, 78961, 94087, 479, 142111, 285647, 308861, 221356, 123163, 300229, 28168, 169566, 161811,
    235398, 299954, 293770, 107781, 314940, 70473, 127345, 311026, 10545, 10571, 42592, 375417,
    111322, 39278, 80554, 115829, 221087, 150495, 235431, 10367, 294000, 260914, 101088, 109998,
    208251, 43839, 42513, 44576, 199474, 95321, 11689, 1608, 70539, 112382, 129848, 107870,
    299007, 147227, 35976, 140018, 111849, 11696, 269913, 95678, 38979, 115742, 53768, 64090,
    292431, 180369, 12219, 35880, 72783, 294016, 300358, 70879, 158905, 101012, 208756, 39557,
    124616, 28596, 180507, 299455, 340648, 104712, 294070, 254937, 113529, 299071, 70930, 104536,
    189309, 38097, 29277, 80224, 61722, 151023, 95023, 142806, 44767, 12163, 250135, 116639,
    239612, 375424, 188313, 142843, 314956, 97399, 222756, 130416, 375451, 71851, 343405, 117425,
    233661, 2963, 255670, 13159, 72028, 147631, 17785, 371278, 149152, 143115, 303187, 209179,
    73080, 123372, 301625, 166859, 310249, 43208, 153323, 31269, 326674, 346770, 244081, 267071,
    31438, 244106, 142409, 315103, 291704, 375458, 30284, 261435, 50274, 51180, 123446, 29189,
    29216, 63807, 85444, 295076, 294748, 262414, 356718, 158895, 98399, 123181, 129529, 128626,
    115757, 108762, 64789, 129971, 35102, 299118, 107958, 70560, 123529, 272418, 116060, 282414,
    123268, 147301, 254675, 54773, 101687, 1907, 180555, 212174, 167063, 285510, 220506, 193611,
    2256, 255715, 270764, 40734, 315020, 54566, 286209, 97641, 31034, 73097, 80879, 140299,
    117466, 138764, 113110, 317828, 14437, 284834, 241244, 163187, 84556, 83212, 85633, 261601,
    107404, 170810, 320171, 131815, 143308, 147720, 316152, 48556, 286987, 116922, 50815, 50867,
    292946, 111652, 68716, 273444, 162274, 117000, 313096, 270412, 3239, 4559, 288324, 255821,
    15511, 113300, 212353, 117079, 229740, 196238, 209286, 102223, 300668, 144154, 3381, 132153,
    152665, 262149, 15705, 55291, 333764, 261771, 262166, 248023, 294979, 38523, 158859, 109973,
    67603, 233977, 16271, 168970, 113571, 113607, 41386, 18505, 254361, 110442, 312295, 373618,
    315194, 201883, 315232, 365727, 251166, 255087, 375479, 244742, 253830, 375490, 249652,
    182269, 171817, 6497, 145613, 256433, 36959, 182649, 256591, 375513, 219076, 171963, 305966,
    329749, 302747, 375520, 172162, 301151, 240121, 155532, 184193, 375536, 336539, 307187,
    370089, 370115, 215706, 375556, 9168, 371000, 219516, 370199, 234459, 9303, 301215, 162769,
    264792, 310037, 248144, 297667, 336778, 42043, 160140, 297731, 297774, 370338, 179916, 77347,
    100038, 77441, 9881, 189432, 60728, 258946, 269419, 126799, 368203, 335468, 169116, 232848,
    25389, 204507, 289800, 238954, 375577, 161752, 33979, 371073, 100495, 375591, 220076, 26463,
    302970, 123021]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [267835, 100643, 115396, 34631, 293781, 52613, 103011, 42540, 10230, 260737, 10473, 331584,
    64613, 315696, 39433, 128481, 199602, 114834, 389, 221966, 330953, 10650, 764, 36016, 269928,
    180578, 199442, 68245, 12273, 39124, 48599, 28520, 11254, 335509, 104235, 189314, 198295,
    241003, 63235, 181309, 316699, 193461, 28544, 280392, 185753, 27732, 80904, 46750, 180348,
    67075, 169847, 315712, 72991, 71946, 196447, 142953, 73044, 12551, 242425, 181648, 167153,
    268671, 304326, 268685, 187183, 15318, 201296, 260272, 371581, 143426, 31507, 193776, 38439,
    309126, 109876, 187620, 151946, 344258, 36674, 17259, 374283, 367492, 375602, 364845, 367885,
    371229, 249184, 23631, 311558, 375621, 375633, 216802]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [111268, 69606, 160675, 48452, 26747, 100643, 63127, 38839, 69875, 127259, 272232, 38781, 26911,
    115396, 293781, 27144, 53452, 160763, 107810, 70423, 27480, 64060, 64448, 69863, 39530,
    211520, 37920, 46750, 109768, 48599, 1520, 142184, 79634, 193886, 28410, 281643, 208853,
    67075, 142953, 73044, 137139, 351927, 112812, 187183, 48642, 15318, 201289, 138863, 295011,
    372455, 375659, 302708, 371246, 227577, 372395, 324659, 216802, 315648]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [69606, 160675, 48452, 38781, 100643, 63127, 26747, 169473, 38839, 293781, 160763, 199442,
    26911, 107810, 303769, 10024, 53452, 271397, 70423, 64060, 193461, 211520, 269928, 164079,
    69863, 61749, 12273, 48599, 37920, 27732, 63217, 71863, 151374, 268536, 95932, 109768, 105016,
    73763, 30140, 163794, 286832, 115760, 193886, 28410, 189314, 208853, 67075, 169847, 375671,
    351857, 142953, 73044, 181309, 83341, 127465, 268685, 217873, 102148, 16780, 187183, 31340,
    371581, 143426, 294389, 139197, 118172, 295011, 305112, 6121, 302708, 364845, 371229, 99548,
    155727, 23535, 45698, 371518, 371246, 227577, 216802, 157480, 298815, 149884, 78573, 375689]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [111268, 267835, 69604, 160675, 115396, 26911, 38839, 139842, 38781, 48213, 260737, 27144,
    38896, 53452, 249574, 199602, 70423, 39433, 127259, 114834, 64448, 267658, 12273, 11126,
    48599, 97321, 43683, 79634, 28410, 36016, 12643, 46750, 180348, 169847, 142953, 316699,
    351927, 15318, 201289, 201296, 260272, 15473, 372455, 375697, 315648]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [48107, 26615, 69647, 285608, 63127, 93971, 26648, 100643, 93932, 10024, 266350, 10230, 269867,
    103011, 293743, 10475, 199442, 63162, 123070, 408, 128481, 264, 52613, 94048, 78961, 53422,
    499, 45775, 178925, 43668, 293770, 157831, 104089, 293848, 64038, 303769, 161811, 222297,
    217531, 299007, 115574, 302495, 179225, 221356, 163053, 308861, 10545, 39433, 44554, 28168,
    938, 294016, 109998, 107050, 268054, 27732, 70290, 70423, 107870, 128498, 71031, 221087,
    11271, 129848, 104235, 95081, 220362, 310160, 35056, 38979, 115728, 175716, 38094, 70539,
    142806, 272418, 269913, 185753, 11199, 335509, 43839, 79681, 193461, 28703, 104618, 269928,
    30887, 46826, 272042, 95321, 12273, 128626, 107956, 101012, 61722, 61734, 112330, 280392,
    158292, 180506, 189314, 239754, 340648, 196447, 54894, 142953, 161963, 102144, 85749, 108081,
    50274, 70882, 100899, 260914, 115747, 70930, 300358, 28095, 129971, 34857, 163794, 299118,
    95364, 272342, 112573, 208756, 266647, 103543, 142843, 254675, 180578, 299455, 101391, 169737,
    35610, 72991, 217666, 253973, 294070, 299216, 147631, 54566, 164215, 169656, 73080, 316699,
    138764, 209609, 116454, 317829, 243814, 73258, 170259, 83341, 48556, 300118, 301919, 72468,
    4239, 166859, 105016, 15277, 117738, 53106, 310249, 73763, 244081, 3239, 5482, 206021, 127129,
    255821, 209249, 193776, 212371, 113411, 206723, 63807, 115175, 294748, 85546, 5276, 153587,
    309251, 153612, 12219, 68517, 42986, 260171, 54773, 169847, 241205, 97399, 167063, 178127,
    193592, 4010, 169263, 255715, 71946, 13159, 96520, 130452, 254502, 73044, 201229, 236635,
    97641, 31034, 117466, 35694, 310884, 131588, 189350, 95959, 40188, 40195, 270123, 239678,
    179461, 72282, 101971, 101984, 29965, 117609, 83152, 85633, 261615, 107404, 170810, 107424,
    302627, 131815, 73397, 316165, 50815, 292946, 166299, 304492, 50934, 205966, 118076, 250361,
    144031, 68716, 107511, 326674, 346770, 339896, 161983, 73831, 143426, 15511, 113300, 117079,
    17086, 53146, 268436, 344151, 209286, 102223, 309145, 262149, 36674, 164688, 67596, 123446,
    73983, 181635, 303084, 85897, 368323, 18505, 367453, 375382, 274004, 237255, 282887, 305244,
    227015, 86490, 110442, 305304, 6121, 182269, 256414, 255104, 6497, 367492, 316757, 296998,
    348452, 306893, 221313, 301109, 352989, 339751, 225219, 309910, 328516, 155341, 306965,
    339211, 307001, 120613, 375602, 301151, 90197, 367885, 371229, 324376, 241634, 369982, 318542,
    375713, 375731, 369219, 320518, 307221, 370115, 107698, 203774, 108660, 321895, 90955, 349636,
    310037, 375752, 297667, 246411, 373262, 297774, 216257, 91646, 77441, 9881, 189432, 375765,
    258946, 298057, 25164, 246687, 292051, 219854, 289777, 204409, 92539, 326281, 169116, 25436,
    375789, 204507, 134970, 375798, 92829, 148512, 375820, 265927, 375824, 135940, 375689, 329579,
    26463, 147090, 373508, 229016, 330167, 165824]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 267835, 69629, 27080, 248, 94129, 220107, 78788, 310419, 199, 42540, 129672, 128537, 44576,
    64605, 27788, 254641, 279278, 303758, 10423, 94661, 94087, 45357, 211520, 220129, 111559,
    39124, 70510, 160800, 301782, 198295, 260737, 199474, 104298, 2280, 140018, 314956, 54868,
    181648, 72363, 187620, 104536, 136446, 28512, 70788, 196119, 95622, 43744, 28544, 48946,
    208251, 311100, 112382, 1238, 45305, 12695, 236480, 46752, 139376, 54148, 285510, 72950,
    164453, 40077, 71912, 304710, 280475, 286960, 212204, 31121, 131642, 169977, 280812, 188450,
    95978, 278104, 178272, 256068, 15137, 316153, 304768, 335601, 72504, 111652, 309087, 16940,
    368306, 84859, 164640, 4624, 31507, 54661, 30213, 152664, 136877, 82699, 44326, 344258,
    268449, 56461, 261435, 321455, 312917, 333764, 113632, 368919, 295408, 335869, 310778, 251166,
    305494, 370763, 120512, 59398, 90241, 59441, 367981, 162697, 195014, 369042, 307280, 23631,
    317401, 297407]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [69606, 298900, 9955, 69629, 27080, 69673, 293781, 64501, 125498, 107781, 34505, 299, 10571,
    199186, 160763, 169473, 370642, 94087, 44576, 123163, 26911, 128537, 120, 27788, 302149,
    129672, 235442, 115829, 211520, 63217, 142076, 39413, 11806, 11823, 375417, 299954, 285984,
    43867, 142111, 294000, 303869, 268536, 285647, 61745, 35880, 12148, 11696, 151023, 39557,
    112382, 64739, 235431, 130416, 96423, 72948, 143115, 123372, 74408, 30140, 168970, 129529,
    108762, 299071, 2280, 261044, 291505, 29277, 64888, 193886, 70560, 115818, 293875, 28410,
    79657, 12163, 208251, 124616, 42592, 282414, 188313, 208853, 314956, 67075, 222756, 180572,
    285510, 209110, 311490, 228176, 71914, 17777, 149152, 272865, 95932, 13385, 140299, 140378,
    14437, 46925, 277986, 239866, 143308, 147720, 316152, 198595, 116922, 236849, 111652, 187183,
    252886, 288306, 309107, 212353, 51180, 85444, 208310, 113632, 310778, 251166, 253830, 375490,
    192555, 301167, 336539, 45698, 336778, 365045, 195971, 371246, 301718, 227577, 257936, 232848,
    134868, 351732, 324954]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [298900, 66783, 69629, 27080, 248, 293781, 64501, 27255, 42540, 199, 280290, 125498, 157875,
    10267, 205386, 300220, 27144, 111559, 169412, 160763, 226450, 37766, 199186, 260737, 64605,
    94566, 370642, 128537, 27788, 43867, 301782, 10423, 300229, 26911, 311419, 311026, 220129,
    11806, 94087, 254641, 70510, 45405, 27579, 235442, 211524, 64739, 39421, 49151, 123115,
    158590, 270368, 285984, 37859, 64783, 54050, 12148, 261044, 79631, 188393, 48946, 39557,
    112382, 95703, 222756, 316683, 104904, 268536, 108974, 74408, 30213, 152664, 261771, 272093,
    294000, 72783, 161411, 80613, 136442, 28512, 291505, 29277, 28368, 80224, 129899, 70560,
    169597, 28410, 124517, 151050, 28730, 27975, 303869, 100957, 198647, 208853, 189676, 82175,
    164453, 40077, 71912, 221392, 142284, 95932, 67469, 12551, 40143, 137029, 237095, 304710,
    304307, 95978, 15137, 316152, 170328, 16785, 130854, 109868, 195902, 309087, 164303, 64197,
    137434, 4624, 82699, 344258, 261435, 321455, 312917, 262166, 294381, 67613, 250561, 117320,
    208310, 168970, 170613, 305071, 368591, 113632, 368919, 305174, 288461, 309497, 305494,
    120338, 59398, 367981, 307280, 375842, 297375, 297407, 24462, 195971, 371255, 370386, 368175,
    238783, 60765, 277278, 345943, 308438, 298342, 371091, 48044, 351732, 236037, 123021]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [267835, 298900, 9955, 157744, 220107, 69629, 293781, 69673, 34505, 299, 111559, 43589, 114834,
    260737, 389, 120, 44576, 235398, 42540, 94087, 303758, 94603, 311026, 331584, 52784, 330953,
    300229, 301782, 314940, 26752, 43867, 104298, 235442, 285647, 279278, 123163, 266524, 142111,
    764, 36016, 311100, 302149, 375417, 158590, 294000, 48599, 80224, 70560, 151023, 12163, 39557,
    124616, 303869, 123115, 198295, 285510, 220506, 39744, 221392, 123372, 181648, 375458, 199474,
    129529, 108762, 39124, 104536, 2280, 28512, 140018, 70510, 111849, 101088, 79629, 115760,
    124517, 28544, 95678, 208251, 28730, 112382, 314956, 180348, 12359, 180555, 236480, 130416,
    54868, 72948, 180369, 2256, 82175, 71912, 143115, 67469, 12551, 280475, 286960, 128886, 95978,
    14437, 178272, 143308, 316153, 170041, 286987, 211996, 280132, 111652, 187183, 31269, 260272,
    288324, 371581, 117838, 31507, 109876, 136877, 187620, 44326, 151946, 344258, 261435, 17259,
    261771, 251166, 253830, 240123, 155532, 369042, 375556, 23631, 162769, 368175, 232848, 134868,
    375633]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [48107, 267835, 26617, 298900, 48213, 26648, 157744, 9955, 93981, 34505, 69673, 34707, 34631,
    115396, 10473, 120, 43589, 293743, 26752, 48883, 128481, 38896, 279560, 408, 266350, 269867,
    94087, 205377, 114834, 68245, 63160, 123070, 127345, 235442, 27790, 42513, 111322, 389,
    104089, 331584, 44576, 64448, 260737, 161393, 34471, 303758, 64613, 479, 94849, 199602, 764,
    266524, 169566, 104298, 53540, 300229, 64632, 39433, 70473, 43867, 115742, 39442, 39278,
    315696, 235398, 94603, 375417, 279278, 249574, 294000, 161811, 10367, 142111, 10650, 285647,
    95325, 80554, 124616, 259579, 49129, 11126, 70539, 109998, 36016, 28596, 199474, 12273,
    260914, 12114, 48599, 97321, 28520, 158905, 28544, 160814, 12163, 208251, 112416, 104712,
    294070, 153347, 30284, 129529, 115757, 294016, 104536, 43907, 112283, 95121, 270034, 124592,
    35976, 140018, 107958, 101012, 123529, 151023, 142806, 95678, 39557, 180507, 189607, 46750,
    314956, 142133, 285510, 272480, 221162, 14885, 180369, 72991, 233661, 44198, 39744, 241003,
    63235, 82375, 158190, 147631, 17785, 73097, 316699, 123372, 242425, 239847, 140637, 178272,
    304326, 149212, 111652, 4435, 310490, 201253, 127129, 35738, 38439, 132153, 67559, 375458,
    315041, 108762, 39124, 72783, 70930, 95483, 2280, 38099, 128730, 163794, 299118, 129993,
    80224, 111849, 79629, 115760, 70560, 68517, 299085, 124517, 272419, 44767, 158292, 38979,
    268140, 12643, 292431, 239612, 142843, 198295, 304175, 180348, 12359, 169847, 97399, 180555,
    212174, 167063, 220506, 270911, 340648, 329647, 82175, 255670, 255715, 115995, 268548, 71946,
    162076, 142953, 315020, 201229, 72068, 227815, 286209, 143115, 116414, 303187, 97641, 12551,
    80879, 161963, 113112, 375274, 128886, 73288, 110096, 72318, 105395, 212222, 29965, 117609,
    84556, 85633, 261601, 107404, 167153, 170802, 268671, 48556, 286987, 188348, 280132, 40862,
    273101, 83420, 73498, 312696, 292946, 223048, 310249, 162274, 153323, 3239, 260272, 312204,
    31438, 117071, 196209, 164640, 4559, 371581, 137425, 143426, 15511, 31507, 229732, 309126,
    102223, 144154, 151932, 136879, 187620, 262149, 151946, 108081, 344258, 36674, 15705, 85111,
    17259, 14586, 50274, 18503, 254361, 312295, 365637, 375862, 247301, 201883, 315232, 19075,
    251166, 249652, 374283, 65885, 334673, 182441, 367492, 316757, 350577, 375873, 275963, 285150,
    301109, 375889, 225219, 324240, 375602, 364845, 367885, 184149, 155532, 184193, 162697,
    336539, 23512, 369452, 249184, 215706, 90608, 215833, 9301, 311558, 373163, 90955, 162769,
    375697, 126799, 375906, 375924, 260516, 25385, 375633, 122457, 252602, 298303, 289841]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 66781, 220107, 157808, 69629, 78788, 199, 139842, 52613, 161230, 100752, 253609, 220334,
    266506, 310124, 310419, 111559, 314926, 248849, 43839, 68234, 158237, 301782, 180582, 30927,
    93932, 12219, 61722, 112302, 28703, 311100, 116639, 81004, 149149, 177046, 54868, 211846,
    201055, 266983, 82138, 210991, 35630, 116802, 317829, 131679, 335601, 223438, 41034, 322794,
    117838, 212353, 273231, 369070, 375943, 375330, 316636, 76743, 365290, 9168, 90971]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [111268, 69604, 69647, 293848, 266506, 80291, 38839, 139842, 53452, 103041, 221356, 299007,
    1238, 149149, 267658, 12219, 299071, 300358, 43683, 101088, 79634, 11696, 112302, 70983,
    115829, 250135, 81004, 375424, 80704, 46297, 375451, 40734, 31034, 73080, 317828, 14437,
    147720, 236658, 270177, 273444, 15318, 66828, 346770, 31340, 151787, 212353, 117079, 269419,
    169116, 375953, 315648]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [69604, 69647, 220107, 69629, 293848, 199442, 111559, 100752, 129848, 220334, 248849, 163053,
    269928, 221356, 301782, 299007, 308861, 193461, 28703, 221087, 181309, 93932, 128626, 12219,
    299071, 44673, 101088, 61722, 70983, 1784, 311100, 185753, 1238, 80904, 189314, 180578,
    375451, 54868, 196447, 50107, 40734, 72088, 123352, 31034, 73080, 116802, 317829, 179461,
    72282, 14437, 147720, 346770, 151787, 117838, 117079, 253830, 375330, 339751, 247463, 316636,
    169116]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [111268, 69604, 220107, 267995, 235675, 310419, 139842, 53452, 253609, 80291, 310124, 314926,
    375975, 266506, 1238, 301782, 12184, 267658, 299071, 44673, 101088, 79634, 112302, 70983,
    1784, 80904, 288062, 375424, 80704, 149149, 270064, 46297, 375451, 50107, 169805, 201245,
    317828, 97692, 14437, 236658, 223438, 66828, 31340, 212353, 375943, 355569]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,0,3) (2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,0,3) (2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,0,3) (2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (1,0,3) (8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (1,0,3) (4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (1,0,3) (2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo8.R02.PosX
