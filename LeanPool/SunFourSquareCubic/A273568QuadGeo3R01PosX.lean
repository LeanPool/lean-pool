/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R01Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R01.PosX
/-- Packed bitset 0 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask0 : Nat := sunMask% [
  "g216/00006c00f02e01002d8888af00002c1f9f3dfffffff999bd11f82cefccecff00fe50302cffffff64f",
  "5fd393ffd1f113f139f3d00247c4f4f744f44e64f466fcfccef4f4565cfcffcffccffffccec5ffdf5cffce",
  "cff446f5f6f645ff5756f55757f55f55f557f4ff4e54f4474000fe40000a60000a4ffffff1000b4118fa48",
  "888fcfeaaaef1f9b59f99bdff00efffffff0305a4263fbff111f595f5bf0024a751f9b5ffffff8c0f262c8",
  "124ffffff0c42240e8f24cca8fcfcccefffffff8f88acff32f6cca8ac0e042cacd9bdffffffff333f2e01a",
  "5fc0034f2226ef2f227f23236ffaafff262f6f3bf3ffaaafefaafaefafaafffaaaeff22f6f33f37f3f626f",
  "63337f333f7f7333ff22227f22f3e0000f4ffffff0000f48888ff1111f5088ff48f88fff888fc00f9f48f8",
  "8fdff88fe4020f50204f42611ff3199f51591ffffffff000ff4a8f064ffffffa04224aa8cafa41824g13/8",
  "88ace0f824afaafeff456fe020a4aa8cacac9bbdff55f5ffffffaf0025e4103cffffff00002f11113ff888",
  "ff00002f009f2f8888fff888bf80f82f8f88afff88ef40202f02043f6411ff3119ff15993f00f02fffffff",
  "898bec8c89aebfbbbf8a89afa8f9bc9f8ffc8f89fdff8bad88f9fc8fc9acff89fecca9fc8a8dacacb9bfb9",
  "99fdfffffff889fdffffff840064faaaaea10125ffffff81a024808f24c888fffffffff1f93f8f8aacff0f",
  "66c02024e2f626b61135f555f595193f900025a4003fa898ec98d8ae8c9fadf898bffdddfd889fafc898fc",
  "f89aacf9f8afffd8bcff98efc8b8acaa9cafac9dfdffffff9d99bfffffff8f98bff80066ffffff80222e88",
  "88af808026a1df26d8c8feffffff80f8f68f88aeff1177c02026fa2e26g12/9515ffa80127a000f6cfccec",
  "280026180c248a88ff1c10341f9ff5fffffff8c8ac08f824fffffffff0664e6f640a04246d11353991f53f",
  "333f2c00f509003491f57711f53f33f7b7ffffff11f537ffffff99fdfffbfdff11fd3fbfffbffff77g14/5",
  "f73731fff755f53f11f53711f53fffffff8f00660808648b8aef0844e4088f6f8888fcf888ec1cfb64ffff",
  "ffff1177cfe4640a0464ffffff3931ffffffff0c006f8c1074113ff5193f77113f7599bfff557f7d11bff5",
  "fffffffdfffdffffffdfbfffff7ff7g12/3f7f75333ff515ff7f113ff5113f7544546c454c6e5f557dcccc",
  "ef64f46c54cf6ccfecfcfcccec4efc6fcfcfecff547e7666fef6446c64557dg12/5755ff44457cffffff88",
  "88be8888ag13/88cfafc88ffcf888ad88f8ac8f88acffcceecaa8ac8a8cacbc99bdb9f9fd9dfdbfaaaaaf8",
  "888bc32a2e62223a6262fa6faaeaff333b7e2aff6aaaafefafaae23faa6afaaaeff23e76f22a66766ef263",
  "3b7g12/2232a77333fff40064804066000064fca8ef00006c008f7ec8c8fcf8f8ef40f8648f88ecff80664",
  "020640a0c64241175ffffff9d99ff1000751111758888edg12/8af8af8888fc888facfffffff888ac88faf",
  "c8f88bcffaaeec8a8acca8cacad99bdb9bffd9d9fbf8888adccccfc4ff5648fffae2ff2368ff8af0ff0253",
  "fff3f8ff8fcffffaf8ff8fc8ff8acfff0ef6ff266ffffff6ff5753ff3ff1ff1ff0ff13d0ff03c0802662f0",
  "0260000a68a8aaf000026028f26af8cfef888ae00f8e78f8ffeff0866c0a026020426241137b999fffffff",
  "f111137010037f8ffecf23f26f00f34f88faff44f65f88faff88ffcf88facf5fff5fffffcff0ffefffffff",
  "64f66f63f37f11ffff55ffff00fa5f01fb5000064000026028234ccccef000024119f35c888fdf8cfbc13f",
  "9358f8fadff08664026245644642c1535b113f515113f000025800f340000640000260000248a88bf40482",
  "5519f35aaaafef8f8bc11f9358ffaadff8066632226026424a431353111f51d513f08f025000034000f641",
  "00826402024888aaf800124ffffff8888fcf8caacffffff8f8faeff0f664029248afcaeacd9bff131f5151",
  "13fffffff100fb401806400f0260810248888af020424ffffff88c8fcf8f8ecffffff8fcaacfff066c8afe",
  "c029424ac9bfd3111f51f153f01f02dffffff"]

/-- Packed bitset 1 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask1 : Nat := sunMask% [
  "g216/00006c00f02e00002d8888af00002c1f9f3dfffffff999bd00f82ccfccecff00fe40202cffffff64f",
  "5fd311ffd1f113f111f3d00003c4f4f644f44664f446fcfccef4f4465cfcffcffccffffccec5ffd75cffce",
  "cff446f4f6f645ff5756f55757f55f55f557f4ff4654f4474000fe40000a60000a4ffffff0000a4008fa48",
  "888fcfaaaaef1f9b59f99bdff00efffffff0204a4263fbff111f515f1bf0000a511f1b5ffffff0c0f260c0",
  "024ffffff0c00240c8f248c88fcfcccefffffff8f88acff22f6cca8ac0e0424ac99bdffffffff333f0c002",
  "5fc0034f22266f2f227f22226ffaafff222f6f3bf37faaafefaafaefafaafffaaaeff22f6f33f37f2f626f",
  "63337f333f7f7333ff22227f22f360000f4ffffff0000f48888ff1111f5008ff48f88fff888fc00f8f48f8",
  "8fdff88fe4020f50204f42411ff3111f51511ffffffff000ff4a0f064ffffffa00024a888afa00024g13/8",
  "88aca0f824afaafeff446fe02024aa8cacac99bdff55f5ffffffaf0025a00034ffffff00002f11113ff888",
  "ff00002f008f2f8888fff888bf00f82f8f88afff88ef40202f02043f2411ff3111ff15113f00f02fffffff",
  "8889ec8889aebfbbbf8889af88f9ac8f8ffc8f89fdff89ad88f9fc8f89acff89fec8a9fc8a8dacac99bfb9",
  "99fdfffffff889fdffffff800064faaaae800025ffffff800024808f248888fffffffff1f93f8f88acff0f",
  "66c02024a2f626a41135f555f595113f80002580003f8898ec8898ae889fadf898affdddfd889faf8898fc",
  "f898acf8f8afff98bcff98efc8b8ac8a9cafac99fdffffff9d99bfffffff8f98bff00066ffffff80002688",
  "88af800026808f268888feffffff80f8f68f88aeff1177c02026f22626g12/9511ff8000278000f6cfccec",
  "0800260800248888ff0800341f9ff5fffffff888ac08f824fffffffff0664c6f640a04242c11353911f53f",
  "333f0800f508003411f57711f53f33f737ffffff11f537ffffff99fdfff9fdff11fd37bfffbffff77g14/5",
  "f53731fff715f53f11f53711f53fffffff0f00660800648888ef080064088f6f8888fcf888ec08f864ffff",
  "ffff11774f64640a0464ffffff3911ffffffff08006f080074113ff5113f77113f7599bfff557f7511bf75",
  "fffffffdfffdffffff9fbfffff7ff7g12/3f3f75313ff515ff7f113ff5113f7544446c44446e5f557dcccc",
  "ef44f46c44cf6ccfccfcfcccec44fc6fcfcfecff447e6666fef6446c64557dg12/55557f44447cffffff88",
  "88ae8888ag13/888faf888ffcf888ad88f8ac8f88acffcceec8a8ac8a8cacac99bdb9f9fd9df9bfaaaaaf8",
  "888bc2222e62222a6222fa6faaaaff333b722aff6aaaafefafaae22faa6afaaaeff22e76f22a66666ef263",
  "3b7g12/2222a73333f7f00064000066000064f888ef000064008f748888fcf8f8ef00f8648f88ecff00664",
  "02064020464241175ffffff9d99ff0000751111758888edg12/88f8af8888fc888facfffffff888ac88f8f",
  "c8f88bcffaaeec8a8ac8a8cacac99bdb99ffd9d9fbf8888adccccfc4ff4648fffae2ff2268ff8af0ff0251",
  "fff3f8ff8fcffffaf8ff8fc8ff8acfff06f6ff226ffffff6ff5753ff1ff1ff1ff0ff0350ff0340000660f0",
  "0260000268888af000026008f268f88fef888ae00f8278f8ffeff0066402026020426241137b999fffffff",
  "f111137000037f8ffecf22f26f00f24f88faff44f65f88faff88ffcf88facf1fff5fffffcff0ff6fffffff",
  "64f64f63f37f11ffff51ffff00f25f00f35000064000026000024ccccef000024119f358888fdf88fbc11f",
  "9358f8fadff00664020244644642411353111f515113f000025000f340000640000260000248888af00002",
  "5119f35aaaafef8f8bc11f9358ff8adff00666222260204242411353111f515113f00f025000034000f640",
  "000260000248888af000024ffffff8888fcf888acffffff8f8facff0f664020248afcacac99bdf111f5151",
  "13fffffff000f3400006400f0260000248888af000024ffffff8888fcf8f8acffffff8f88acfff066c8afa",
  "c020424ac99bd3111f51f113f00f025ffffff"]

/-- Packed bitset 2 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask2 : Nat := sunMask% [
  "g218/affff4fcg34/99fffffeffffddg27/dffffffbbg14/efefffffedffffffffeg13/cffffffdffffddg",
  "20/7g17/7fddg20/2faffffffcg22/eg11/bbg10/99g28/ddffbg62/dffffffffbffbg20/bffbg11/bg16/",
  "befffefeg10/bg16/eg13/affffbbg15/7g17/7bbg14/66feg16/9g27/effbffffbbffffffff6ffefff7ff",
  "ff7f99ff75dfff77bbg57/ddg11/bg22/ddfffffdg27/66eg22/edffffff9ffffddg20/7ffffff6effff79",
  "9ff77ddff37fbg16/bg15/efdg35/dg16/effffedbffffddg21/bfag28/eeffffcf9g14/bfbbg15/effffb",
  "eb9g35/dg27/efbfffffbg20/eg11/befdffffffffbffbg15/eeeg14/eg12/ddffffcg28/effffffeeg40/",
  "dfcffffffffaf9g22/dddffeffeg14/eg11/ed9dg32/75fdg27/dfffffffdg33/5g34/efeeffffffffag18",
  "/eg10/bffbg14/effefffeg34/37bg15/bg37/bg21/3g29/effeg14/efdg10/ddg36/effffeg40/dfdg33/",
  "d9dffbg29/bfbffffdfdffbg24/eeg28/efbffffffffbffbg17/effffeg35/efffededg21/ddffffffdg14",
  "/bfdbg16/efffbdd9ffffffffbffbg14/bfbg28/dg22/bfb9g21/dfdfffdffffbfbg21/eg11/eg20/dg11/",
  "effbg11/6g11/6g11/3g17/bebefffffeg10/bg22/ddbffbffbg17/effffffffbd9bfffddg22/eg18/bg11",
  "/effffefffffdg29/6fffff6fffff5g29/6feffffffffefdg10/ddffffcf9ffffffffbffbg17/efff6ffff",
  "6cfdfff5dfff3fbbg14/6feg15/af9g10/ddffffefbffffffffbffbg14/6fffffffefffa6bffff5ddff3ff",
  "bg15/6ag15/afbg45/effffffeffffaefffff7ffffb7bg21/6ffcg27/cfdg26/effffffeffffecffff7dfd",
  "ff7g17/"]

/-- Packed bitset 3 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask3 : Nat := sunMask% [
  "g223/6g77/dg106/7g23/6g89/bg216/7g100/7g222/7g101/dg53/efffffcg160/bg54/dg88/ag29/eg65",
  "/7g30/dg88/bg90/7g16/bg107/eg174/dg59/eg268/bg107/7g210/7g29/7g29/cg47/5ffffbg17/7g17/",
  "ag66/dffff3g18/eg16/eg71/bg23/eg30/eg47/dg22/"]

/-- Packed bitset 4 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask4 : Nat := sunMask% [
  "g218/bffffffcg34/bg12/dg34/bg54/dfffffdg41/dg22/affffffdg34/bg12/dg29/dg65/dg82/bg35/b",
  "g35/bg18/eg65/eg11/dg82/bg59/eg65/efffffbg29/bg107/ag36/dg40/bg36/dg100/eg71/eg42/cg10",
  "/bg60/dg35/dg35/dg71/eg59/eg40/bg53/bg54/eg65/eg154/eg65/eg41/edg29/dg34/eg180/dg70/be",
  "g16/bg48/eg58/bg96/eg82/bg17/eg84/dg22/ag17/bg71/bg24/cg29/dg47/dg20/"]

/-- Packed bitset 5 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask5 : Nat := sunMask% [
  "g225/cg41/eg65/dg29/dg47/dg20/6ffffffffcg77/dffbg95/bg137/effeg44/eg20/effffffff7ffdg2",
  "15/dfffffdg98/eg68/dg41/dg35/dg68/bg11/bg134/cffffffffag29/effeg26/effdg32/7g119/bg197",
  "/effeg14/eg50/eg86/bg41/bg65/bg65/effdg29/dg50/bg143/eg32/eg26/6g11/3g20/efffffeg38/bg",
  "20/effffffffbg146/eg29/dffffffffbg20/effffffff7ffdffffffffbg17/7g17/ag59/affffffffdff7",
  "g35/bg71/bg23/effcg29/dg47/dg20/"]

/-- Packed bitset 6 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask6 : Nat := sunMask% [
  "g218/affff6g77/dffffffbg125/ag29/eg185/bg17/bg71/bg95/bg11/bg94/dg35/eeg22/eg42/effff7",
  "bg29/bg76/dfffffdg24/ag28/eeffffcg41/ebg106/eg65/dg90/bg59/bg244/7g137/dg191/eeg28/eg3",
  "6/eg35/efffffeg22/dg42/effffdg59/dg53/dg131/ebg17/bg64/dg54/effffeg41/6fffff5g29/7g29/",
  "cg41/cfffff7ffffffbg17/eg17/bg10/dg42/effff7bffffdg23/eag17/bg71/bg52/dg47/dg22/"]

/-- Packed bitset 7 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask7 : Nat := sunMask% [
  "g218/8bfffff2g10/bg11/9ffdffffffff9bfdfffeecffdeecff06fefff66cg14/3ffdff137g15/5fffff5",
  "4g12/efffffffffdffcfffcffffdceffffffdfffcecff566ffffffcffffffff55fdff77f5ff557g15/4fff",
  "ffd8g22/efaefffdffffebaefff9bfffd9bfff60efffffffff6fa6ffffffff51f7fff5bg47/effffffefff",
  "feg11/bcfffff6ffffacffff6effffbdg10/3g15/23fffff3g10/ag13/bffffffeffafaefffbafffabfeff",
  "63f6g10/afff33bfff33f7ff773g16/7g28/dffcfffffffffefefffdfcffdfffffdefefff6f5ff7ff4ff55",
  "ffffdff5ffddg36/eg23/adfffffefffffeffff6fffffe6ffffacffffbdfffff5g26/7g23/bfag10/bffff",
  "fbafffefefffebeffff72fff6f3fff33ffffbbfffffb3g15/9fffffbg11/bfbfffffffff9ffdg17/cffdff",
  "cffdffefffffeffffacffbfbfff9ffdg20/01ffffbg30/dg17/abeff1f76fff777ffff36ff1fbfff57f7ff",
  "1f3g16/dfffff9g24/affffdfdfffbaffff9bg10/befffffacffffeffffdfdfffffffff9bg15/0g17/bfbg",
  "11/aeg15/dfeffceag10/73fffff66g14/95g17/dffff10g10/bg23/cfedg15/167ffff65ff7f77fff1fdf",
  "ff1f5ff737g16/5g35/dg23/77g16/7fffffff7fff57g22/0g22/bfeffffdfdffeafcffffecg16/66ff7ff",
  "5ffffffff39g28/3g11/bg41/7ff7g14/7fffff3ff7ffff7g15/d5fffffeg10/efefffffffffcfecfffffc",
  "ffceecffffefffcfecfffcfefffffeffef6effd5fdg32/b8g22/efaffffffcffa8bdfff9fdffe8fffffcee",
  "fffeacffefefffbbbdfffdfdg20/efffff3bg12/ag12/efffefefffaaefffaaeffeaaeffafeffffee6ffff",
  "efff3bbg27/75fffffdg12/efffffffffeffffffdfefffdeffffdecfffdecffeff6ffffffff6f6fff77fdf",
  "ffffffffdg16/8dg18/afffffffff9fbfffffffff8efffffefcff8cbdffafeefffefeffefacffddbdfffff",
  "fffbfbg16/dg35/dfcfffffffffafcfffffcfff8effffff6fffffffffdfdfffbfffff9g16/bfffff37g10/",
  "bfefffffffffbfaefffffeffbfaefffeffffbffefffe6ffff6f6ffffffff77bfffbg29/bg11/bfafffffff",
  "ffcfag11/ag15/8ffeg10/6fffbfbfff9fffffdg23/72g12/eg11/bg11/befffbbfffffeffffaeefff737f",
  "f7f66ff77bfff77f7ff773g15/47g28/dffdfffffefffffefffffdffffedffcfeefff766ff7f75ff77fdff",
  "77f5ff777g15/2fffff3g30/efeffeaaeffffffffafaeff2ffeffffbg10/bbfff33ffff333g16/5fffff4g",
  "10/efeg22/cecffffffffceecfff4eg12/dffdffdff55f5ff55g14/"]

/-- Packed bitset 8 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask8 : Nat := sunMask% [
  "g218/bffffff6g34/9bg10/dg12/7g16/bfffff9g17/7g36/dffffddg47/dg16/6ffffffdg35/bg10/d9g1",
  "6/7g12/9fffffdg131/7g10/bg35/bbg28/bg90/6g11/5g11/dg196/6fffff3fffffbg23/bg53/dg23/bff",
  "fffbg23/bg36/dg17/bg22/bg36/dg35/bg35/dg11/dg16/6g66/7g22/ddg23/dg10/bg23/dg36/dg29/7g",
  "77/7g11/dg23/6g64/7g11/bbg28/7g71/7fffffbg30/eg10/eg53/eg143/eg36/eg29/eg40/77fffffdg2",
  "9/dg17/dg16/eg18/dg161/dg41/dg28/bfffff77g10/bg23/bg24/eg16/bg41/bg59/bg35/76g64/7ffff",
  "f77g28/67g65/7g10/77g28/2g36/eg16/bg35/bg24/4g10/eg24/dg41/dg20/"]

/-- Packed bitset 9 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask9 : Nat := sunMask% [
  "g218/bbfffff7g34/bbffffffefffffffff77g22/bffffffbg36/eg12/cg17/dfffffdfff66ffffffcffff",
  "fffff7fdfffffdg20/7fffffddg25/eg20/ddffff77g22/dffffffdg79/6ffffacffff7fffffbdg58/bfff",
  "fffeffffbfffffafffffffff6ff6g10/afff7fbg11/bg185/6ffffff7ffffacffffbdg140/bg26/dg23/df",
  "ffffefffffeffffffffbfbfffbg24/dg53/bffff1ff6fffff7fffff6ff1fffffdfffff9g18/dg42/bfffff",
  "bg11/eg11/effffdfdfffffffffdg16/7g67/7fffff66g15/dg22/bg35/dg18/16fffff6fffff7ffff1fff",
  "ff9fffffbg131/7g60/66fffff7ffffffffbg132/dg48/eg23/6g147/bg26/eg35/6g38/75g49/dfffdfdf",
  "feg20/dfffffffffdg175/dfffffdg11/efffffffffdfdfffffffff9g22/37g24/bfffffffffbfbg16/eg1",
  "8/bfffbg55/bg11/bg29/efffbfbfff9g453/"]

/-- Packed bitset 10 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask10 : Nat := sunMask% [
  "g218/dffffff2g34/dbfffffefffffeg11/6g23/7g124/5fffffdcg46/ddg28/dffffff5g125/7fffff3g4",
  "1/bfffffbg35/7g65/dg17/6g23/dg167/bg28/eg12/bfffffbg179/eg11/7g10/7g36/9g29/dfffffbg35",
  "/dg11/9g16/5g48/dffffeeg11/7g23/dg58/dg36/9g143/2g64/7g12/bg100/7g29/ddfffffeg46/cg17/",
  "eg78/9fffff9g17/effffeffffffbfffffdg28/7bg29/eg11/bg17/eg10/7g29/75fffffdg41/dfffffdg1",
  "6/6g18/dg161/dg11/eg29/dg11/dg22/77g424/7g36/eg16/eg30/bg29/5g35/dg10/cg29/ddffff5g15/"]

/-- Packed bitset 11 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask11 : Nat := sunMask% [
  "g218/abfffff3g34/bbg40/3ffffffbg16/5fffff7g23/dg11/dg41/7g23/4ffffffbg22/eg11/eg11/dbg",
  "16/6g11/7g293/dg12/eg16/dfffffdg155/bg41/6g11/bg23/9g17/bg35/dg23/bfffff9g78/bg22/9g13",
  "7/4g66/7g22/dg59/eg29/7ffffff7g107/7g35/3g22/bg11/eeg28/7g11/bg131/d7g16/eg11/dg41/eff",
  "ffff7g136/efffffbbg35/ag23/eg40/77g136/9g23/9g12/effffefffffdg11/bg125/bfffff37g22/bg1",
  "1/bg24/6g16/bg41/bg11/eg47/bfffffbg239/3g42/ag10/bg30/3ffffbbg23/7g10/eg24/eg46/dg15/"]

/-- Packed bitset 12 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask12 : Nat := sunMask% [
  "g218/bffffff0g10/aag22/bffffffafffffcg10/36g16/bfffffb9g11/4ff7f7fff6fe5ffffffffefedff",
  "ffffffeffffffffdfffffdffffffffeffdg34/75ffffffff6ff5ffaf2fffeff8g34/bbg11/dg16/3g11/b9",
  "fffff5g20/af2g21/efffffeffffffffdg10/e9g10/afffff2fffbffbg10/7bg11/1fffff7fffff3g11/bg",
  "29/bfffffbg23/7g11/7g14/effeg14/effeg26/efffffeffcg11/6ffffffff7ff5g11/dg128/6f6g11/ac",
  "ffffffffefffffeffcfffffbffeffeg22/2fff6f31ffbfb9ffbff9g16/bfffffbg27/ag11/ag19/bffffff",
  "fffefbfffffbg21/bf33g32/eff8g11/bffefeeg22/75g23/0ffffffffbff8g11/effffffffefffffeff8f",
  "ffffbg11/8g11/effffffffaffdffffffffbff9ffffffffeff8ffff2g36/effffffffeffaffafaag11/7ff",
  "ff2g15/bfb5ffffffffaff0g10/ecffffffffafbcg26/bffeg16/efffffafffeffdg20/afffffbfffff3ff",
  "5g26/bffffffffdffbg32/7ffbfffff7ff5ffffffff3ff7ffffffffaf22ffffffffbffbg14/effeg28/eff",
  "fff3fffffffffbfbbg22/bfffffbg47/bg23/7fffffbg21/effeffefecffffffffefeg15/eg19/eg12/eff",
  "ffeg30/dg46/b9ffbffbg16/bfffffbfffbfbbfffffdffbg19/eeffafabg10/eg15/affaffffffffbffbg1",
  "6/afffffffffafbg30/7ffefe5g11/dg14/effdffffffffeg19/6fffff6fff6g14/dffffffff7ff5g128/e",
  "ffcg14/effdffffffffaffeffaffeg20/6ffdffbfffff3ffdffffffff6ffcffafaaffaf20g10/aafffffff",
  "fefffffaffcffffbbffag19/aeffffafff3f39g20/3g13/3g11/ag53/6g33/bfffffbf72g11/cg17/8ffff",
  "ffffbffbffbg19/7fff7f75ffbffbffbff9g16/6eg17/cg17/eg17/eg10/6eg10/7ffffffdffff7g12/dff",
  "bf2g15/afag15/eg31/3fffffffffeg11/bf37ffffffff3fffff2ff3ff2ff1g10/edg14/aff9fffffdffff",
  "ffffafebg20/bfffffbfb9ff3f3g15/"]

/-- Packed bitset 13 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask13 : Nat := sunMask% [
  "g225/cg41/efffffeg11/6g47/dg29/dg14/eg38/7g14/affffffffcg47/dg29/dfffff7g125/7g89/7g14",
  "/effeg44/efffffeffeg11/6ffffffff7ff5g173/dg41/5g215/dg35/dg29/dg17/dg20/bffdg80/affeg5",
  "9/dffffffffbg62/dg74/bg68/effffffffbg197/effeg14/eg50/eg86/bg38/dg26/eg41/bg65/effdg29",
  "/dffffffffeg185/eg32/effaffeg20/7fffffbg23/bffefffffeg59/effffffffbg146/eg29/dffffffff",
  "bg29/7ffdffbg110/dg38/bg128/dg14/eg32/dg20/"]

/-- Packed bitset 14 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask14 : Nat := sunMask% [
  "g225/ag41/efffffeg11/6g155/cg47/dg29/dfffff7g125/7fffffbg47/bg35/7g71/cg11/6g11/5g173/",
  "dfffffbg35/5g11/bg125/7g77/5g35/9g29/dfffffbg35/dg11/bg53/eg17/eg11/7g23/7g23/eg71/dg1",
  "43/ag29/eg47/bg137/eg143/9g41/dg29/bg29/eg11/bg59/7fffffdg245/dg11/efffffeg23/dg95/eg1",
  "55/ag41/bg29/5fffffbg275/dfffffdg41/dg20/"]

/-- Packed bitset 15 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask15 : Nat := sunMask% [
  "g225/eg11/eg29/efffffeg11/6g44/6g23/eg23/eg47/7g11/effdg47/dg29/dfffff7g44/eg74/7g95/7",
  "g35/eg26/efffffeffcg11/6ffffffff7ff5g140/7g14/eg17/eg11/eg26/7ff7ffbg71/ag140/5g23/7g1",
  "1/dg29/dg17/dg23/dg65/effffffffeffeg17/7g23/7ffffffffbg23/bg83/bg122/effffffffbg20/eg1",
  "82/effcffffffffeg50/eg86/bg38/dg26/eg41/bg65/effdg11/dg17/dffffffffeg188/cg17/dfffffff",
  "faffeffbffeg26/bg20/eg11/dg11/eg47/eg11/dg143/eg11/cg17/dffffffffbfffffbg23/7ff5ffbg14",
  "9/bg110/dg17/dg47/dg20/"]

/-- Packed bitset 16 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask16 : Nat := sunMask% [
  "g218/bffffff6g10/bg23/bffffffeg17/6g16/bfffffbbg23/5g29/dfffffdg47/7g16/affffffcg34/bb",
  "g11/dg28/b9fffff7g125/7fffff7g41/bfffffbg35/7g17/eg65/6g11/5g142/eg65/efffffbfffffbg23",
  "/bg77/bfffffbg23/bg36/dg41/dg35/dg35/bg35/dg11/bg16/eg66/7g23/7g22/ecg10/bg60/dg71/dg3",
  "5/7g34/eeg76/bbg131/eg70/eg77/bdfffffbg28/bbfffffdg28/eg42/bg28/bg35/edg29/dg34/eg180/",
  "dg11/eg29/dg28/befffffeg10/bg23/bg24/eg10/bg47/bg96/6g41/bg29/7fffffbg22/eg84/dg22/ag1",
  "7/bg71/b7g23/5g29/dfffffdg41/dg20/"]

/-- Packed bitset 17 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask17 : Nat := sunMask% [
  "g217/e8ffffcf4g34/bg11/ddg11/5g16/3fffff9dg16/5fffff7g23/dfffffdfffffdg35/7fffff7g23/0",
  "ffffffdg22/cfffffccffffag12/dg16/65g10/9dfffffdffff2g118/63efff7f7g10/bg16/ebefffebfff",
  "feffffffbg29/37fffffffff63g10/6f6g15/eag10/eefffffacfffffffffeffffffdg12/4fffffffff615",
  "fffd9ffffd9dg15/cf4g15/eg24/9efffeffffffbg12/4fffffcfffddfffffd7g10/1g16/eeg22/efffffe",
  "effffeag29/6ffff73fffffbg22/d8g16/e8g17/efffff8ffffeffffffdg17/effffcbffffd9g10/e8g11/",
  "aeg27/deffffcadg29/cfffffefffebg16/cg13/dfffffdfffffffffcg11/cg43/dfffefdg11/dg15/c44g",
  "15/eeg16/ddg30/5fffffeg15/dddg21/d55fffffffffe8g11/dg10/eeeg34/37g16/0g12/dfffffdg35/d",
  "g35/7g11/dg23/4g10/eg10/ecg10/cccg23/4ffff7g10/d3dfffffffffc0g10/53ffffdg11/dg11/dg24/",
  "bg23/7ffff73ffffdfffff57g10/cdcffffeefffffffffccg10/ddffffffeg35/cfffcfdg135/eaefffeeg",
  "10/eg17/efefffffeg23/effffeg23/bg10/c04fffcccfffffffffcag10/cffffffccfffffffffeffffffd",
  "dg11/cffffecfff595g15/5g41/ddg23/9dg11/dfffffdfffdddfffdffffffbg18/5g35/cg29/6g39/e3ef",
  "fff7g10/ebg10/effffffbg30/6fffff6fff6ffffffbg10/73g28/ebg10/ceffffeaffffceg34/6bffff5b",
  "ffffdfffff6ag17/e6g10/eg17/afffffeg29/e6fffff7fffff7ffffbfffffbg10/d47fffdg12/8g10/ddf",
  "ffffaffffdg25/7fffffffff737fffd9ffffddg16/41ffff45g10/c9g17/befffcdeg10/bg22/dfffff5f5",
  "fffd9dg21/df4fffffffffeg17/cfcg35/5fffefffffd75fffffffff5g10/"]

/-- Packed bitset 18 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask18 : Nat := sunMask% [
  "g218/affffcg36/bg41/7fffffbg23/7g77/7g23/ag29/eg11/eg29/6g143/bg17/bg22/eg42/7g41/bg59",
  "/3g142/eeg22/eg11/eeg29/6ffff73g29/bg17/bg23/bg34/dbg29/bg34/dg42/bg137/eg34/dg150/bg1",
  "78/ceg94/dg77/eg29/dg191/eeg28/eg36/eg35/effffdeg65/effffdg59/dg60/bg124/ebg17/bg10/eg",
  "108/effffefffffceg34/7g11/dg108/bg17/eg17/bg10/dg47/7bg10/dg36/bg22/eg48/bg52/dg70/"]

/-- Packed bitset 19 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask19 : Nat := sunMask% [
  "g218/ag41/bg41/7fffffbg17/dfffff7g35/dg41/7g23/cg29/eg11/eg29/6g269/bg35/dg23/3fffffdg",
  "173/ag29/6fffff3g29/9g17/bg35/dg23/bfffffdg23/eg77/bg137/cg17/eg71/dg23/7g71/3g155/eg2",
  "3/eg29/7g11/7g131/dg17/eg11/dg185/eg179/eg89/9g35/bg125/bfffff7g119/bg11/eg11/eg35/bg1",
  "37/cg29/dg47/3g11/dg35/bg35/bg35/bg123/"]

/-- Packed bitset 20 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask20 : Nat := sunMask% [
  "g218/affffffcg34/bg11/ddg28/7fffff9dg16/7fffff7g23/dg11/dg41/7g23/6ffffffdg22/effffffd",
  "g17/dg16/6g11/ddfffffdg124/3g17/bg35/bg29/7g24/eg65/eg11/dg11/dg130/eg65/6fffff3g29/bg",
  "53/dg23/bfffffdg23/aeg35/dg40/bg36/dg71/dg11/dg16/eeg88/ddg23/dg10/bg59/bg144/eg64/7g1",
  "1/7g77/bg23/7g30/eg28/dg48/dg142/eg60/eg40/efffffedg29/dg17/dg16/effffffdg58/dg23/bdg2",
  "2/ddg10/bg54/dg70/beg16/bg48/eg58/bg11/eg47/bg36/eg82/bg17/6g29/dg47/7g11/dg17/3g17/bg",
  "35/bg35/bg24/cg29/dg46/7dg20/"]

/-- Packed bitset 21 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask21 : Nat := sunMask% [
  "g217/ebg41/bg41/7fffffbg101/7g23/eg29/efffffefffffeg29/6g142/6g41/efffffeg47/7g11/7g18",
  "/eg11/efffffeg40/77g10/dg65/eg48/7g40/effffffeffffeag29/6ffff73g29/bg17/bg23/bg35/bg64",
  "/dg59/dg41/cg78/eg17/eg16/dg150/3g17/7g137/eg10/eeg41/7g11/7g10/dg119/eg29/dg185/eag34",
  "/eg36/eg35/bg35/eg35/efffffbg58/dg60/bg124/ebg17/bg10/effffffbg89/bg10/cefffffaffffdeg",
  "46/dffffffeg119/eg17/bg10/dffffffaffffdg35/73g10/dg36/bg17/bg53/bg52/dg70/"]

/-- Packed bitset 22 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask22 : Nat := sunMask% [
  "g12/00f40208f44208af0a000212f00f028a889a222223400ff2000042fbf99b9f9f9b020c02b111f30411",
  "4g25/80fcc00ff040002f40444454802f4202f04f004041c888c9000042f9f9d9df9fd940a0402011f21d1",
  "15g25/33ff3f2af26ff2ef2f23223fffffff62a22f23f22f672a6faf226g13/22f2ffa622ff26f22g25/90",
  "f40288f0fa98af8ac00012800f02828002b11193e80813800442f9f99bff9f9f800102a000f284042g25/4",
  "ffef4ffffff55fff5544ff4c44ff676c4f65444f5464cf4fc44f6g12/444fff644ff46c44g26/00f5f608f",
  "256ffffff22f23f91fff746f57610f09751f93f80f857f9f9dfffff9f00f01621f0f626f2g26/89fcc808f",
  "040092f401d1159880fcf8e80510a0041480840082042fff9f99f9fd90810402820f40c004g139/19ff7f0",
  "03f6f010f79804f63139ff5444ff5623f67088f73fffff99f9ffb000f61644fff140f6g133/89fc8ea8fce",
  "ca8ff8c88fc9cfaffaeffffff88fc8fc9ff8c88fcdff9fd9d9fff9d89fc8ca8fcg33/0f41008f050f02f10",
  "ffffff8f0f138a889c22223340f8304f0052fff9999f9f990040302000f0f62f3g25/8cffa8cfffec98afe",
  "888aff88cafae9affa888afa9ffffff88affbf9ffb99fbfb998afa8ffffff8cag27/44fc64fffc44446f45",
  "555d55c44f4646ec44ffffff4c4c4f444c4effffffdfdfdd4c4e44ffffffccfccg25/0ff401f8f0510f2f0",
  "1444455800f03028f05ffffffc888a9f20043f9f999ff9f990002056ff4f504000g25/31f51128f44061ff",
  "8231f111f0ff0222f50020f00160f80020f04eg12/24f00fa0f0f0f6f00g25/22f6322af26222af26fffff",
  "fffaf22a2a2f233b33362ae2222a2e2fbfbbbffffffa2e222aaaffag30/16ff480fff40153f11040f10842",
  "f02068f00151f11443f00040fe2g12/240ff06f0ff00c0f0g25/46fe464ffc4446ff4446fcf4f6ff56ffff",
  "ff46fdf546fc4466fc47fffddddfffddcefdfd66fff6c6fccg25/04fc000ff8f014af105ccc5f95df1ff6f",
  "8880488015599f944cc46fdf9f99fdf990fa80064ccf437bb3g25/62ff226fff6362ef6262bf3ff2af2262",
  "af2262af2fffffff66af72fbffbbffbfbbeabfbf6aaffa66ff6g25/66f666eefeee7f7f77eeeefeffffff6",
  "6e6676e66f7666e66g19/6f666ff66f6f7777g25/21fc0139fbf120af00208810f08f0f33999fa3aaf36f8",
  "f8822aa62f9fb99bf9f9ff08c0075ddf526aa2g26/6f66ff8f26af06f28f4f4fcfa8faaf28028f0003bf0f",
  "8a8f391fbf9f9b9fffffff08028f040fcf511g27/7f777ffffff666f66e6667feeefee66e666eeeeef666e",
  "76g18/6f6f667f77f7ff666g25/0ff684cff8cc6f6ff60f00d58f4fc60f8f8c2f2faf4f08845f19dffffff",
  "f9f9f9d0f08843f11ff0f02ag25/01f41009f05089bf88010f18a32f2ffffffff1010141090121f0c2ffff",
  "ff9fdf9fffffff2100f0fd001g25/98fd885cf4f4102f011f1010900f0312901010f081ffffff140f4af9f",
  "bf9g12/bf00f114000g25/64f444fffffffcef4475f55de4ef46eee4f465e4f56cec4475f5d7fdfdddffff",
  "dfececcc64e5f464f45g25/affe222efe62262f22362e3fffffffa6ae22373fb3ee2e2f373f7bfffffbbfb",
  "fbbaeaeaa262ff3263e2g13/"]

/-- Packed bitset 23 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask23 : Nat := sunMask% [
  "g12/00f40208f042002f02000012f00f028a889a222223400ff2000042f9f99b9f9f9b0000023111f30411",
  "0g25/00f4400ff040002f40444454800f4202f04f000041c888c9000042f9f9d99f9fd90000402011f0151",
  "15g25/33f73f2af26ff22f2f22223fffffff22a22f23f22f632a2f2f226g13/22f2ff2222ff26f22g25/80",
  "f40288f0f288af8a800012800f02828002911113c00813800042f9f99bff9f9b800102a000f284000g25/4",
  "ff4f4ffffff557ff5444ff4c44ff646c4f44444f5444cf4f444f6g12/444fff644ff44444g26/00f5f608f",
  "056ffffff22f23f91fff746f55600f01751f91f00f057f9f99fffff9f00f01621f0f626f2g26/88fcc808f",
  "040082f40191151880f4f0a8051080041480840080042fff9d99f9fd90810402800f00c004g139/19ff7f0",
  "03f6f010f71800f63139ff1444ff5623f63000f73fffff99f9ff9000f61644fff040f6g133/88fc8c88fcc",
  "c88ff8c88fc9cfaffaeffffff88fc8fc9ff8c88fcdff9fd9d9fff9d89fc8ca8fcg33/0f41008f050f02f10",
  "ffffff8f0f138a889822223340f8100f0052fff9999f9f990000102000f0f62f3g25/88ffa8cfffec88afa",
  "888aff888afaa8affa888afa9ffffff88affbf9ffb99fbfb988afa8ffffff8cag27/44fc44fffc44446f45",
  "555d55c44f4646cc44ffffff444c4f444c46ffffffdfdfdd444c44ffffffccfccg25/0ff401f8f0510f2f0",
  "1444455800f03028f01ffffffc88889f00043f9f999ff9f990000016ff4f504000g25/31f51128f04020ff",
  "0031f111f0ff0222f10020f00160f80020f042g12/20f00f20f0f0f4f00g25/22f6322af26222af22fffff",
  "fffaf2222a2f233b33362aa2222a262fbfbbbffffff22a222aaaffag30/04ff000fff40153f11040f10840",
  "f02068f00151f11441f00040f42g12/040ff02f0ff0040f0g25/46fc444ffc4446ff4446fcf4f6ff56ffff",
  "ff46fdf546fc4446fc47fffddddfffddcefdfd66fff446fc4g25/04fc000ff8f004af1044cc5f959f1ff6f",
  "8000488015599f144cc46fdf9f99f9f990f880064ccf437bb3g25/62ff226fff6362af2262bf3ff2af2262",
  "af2262af2fffffff62af72fbffbbffbfbbeabfbf62aff266ff2g25/66f666eefeee7f7f77eeeefeffffff6",
  "6e6676666f7666e66g19/6f666ff66f6f7777g25/20fc0139f9f120af00208810f08f0f33991f23aaf36f8",
  "f0022aa62f9f999bf9f9ff0880075ddf526aa2g26/6f66ff8f068f02f28f4f4fcf88faaf28028f00039f0f",
  "828f1117bf9f9b9fffffff00028f000f8f511g27/7f777ffffff666f6666667feeefee66e666eeeeef666e",
  "76g18/6f6f667f77f7ff666g25/0ff4848ff8cc6f6ff60f00958f0f860f8f842f2faf4f08841f11d7fffff",
  "f9f9f9d0f00843f11ff0f008g25/01f41009f05089bf88010f10a32f2ffffffff1010141090101f042ffff",
  "ff9f9f9fffffff2100f0f5001g25/98fd885cf4f4102f011f1010900f0312901010f001ffffff100f42f9f",
  "9f9g12/3f00f114000g25/64f444fffffff4ef4475f555e4ef4666e4f465e4f564ec4475f557fdfdddffff",
  "dfececcc64e5f464f45g25/2ffe222efe62262f22262e3fffffff26ae22373f33662e2f373f73fffffbbfb",
  "fbbaeaeaa262ff3263e2g13/"]

/-- Packed bitset 24 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask24 : Nat := sunMask% [
  "g18/5bffff7bbfffff3f3ff73fbffbbffff77f7fdfdfff531f7ffbffbfdf9fbffffffff73fff77bf7g25/d",
  "7fdff7ff5fdffffff7ff7f7d3fffffbfbfffff5f5dffdff53f1f7fbf9fddffffdffffff77fdf77ff5g27/7",
  "ffff7bfbfff3g17/bbbbg15/377g20/73bff77f33g25/dff7ffdff5g11/777dfff7ffffdfffff5f7fffdff",
  "dff5f7fffdg11/5fffffdf7fff57g25/5g11/7g11/d7dg15/dfddfdff75f7g18/775ff57fd5g26/57fff7f",
  "bg10/7fff7ff3g16/dfffbfd3fff7fbffffffffbf77ffbffffffff7g35/bfff7fb7fffff3f7ffb3fffffbf",
  "ffff7f77ffbffffb3f7fffffffffbfffff3fffff3ff7ffbf7g139/5fffff73ff7fffffffdffffffbfffdf7",
  "fff7ffffff5bff7ffffffddfffff77fffd7g143/dffdfffbfdfdfbg11/bffbg10/dffdffffddffffffffdb",
  "fffffbffffdfffffdg33/7f5f7fbfbf7fb3f7fffffffdf3f7ffffffff77777dffdff5f1177fffdffdf9fff",
  "775ffff75ff7ffbg27/dfffffdffffdfbbfffffbfffdfbfbffbffbg14/bfffffffffdffbffdffbg11/bg27",
  "/7ffff7fffdf57fff7fffffffdf5f7ffffdfdffffffffddffdfddffffffffdffffdg15/dg26/dff5f7fbf5",
  "f77f3f7f7f7777dfdf7ffbbg16/31177fbf9ffffbfff77f3fffffdff7ff37g134/7fff7fbf3f7f7ff7ffff",
  "fffffbf3fffbbg10/bfbffbbbfffbffbg15/bg141/57fff75ffdf5f7fffffffff7ffff7ffffffff7fdf5df",
  "fffdfffdfffffdfddffffffffdff7ffff7f7fdg26/5ffdfd5ffdf57fffff7fffffdffffffff9fdfffff5df",
  "fdfd5ffdf7fffbffdfffffffbbfd7ffdf5g30/7g10/773ff7f7fbf3ff3bf3ffbffbfffff7fffffffffbfff",
  "fbffffffbfbfffbfff7fbffff7ff7g63/77f7g37/7ff7g26/7fffffbfffff3bfbfffff3ff3bf3ffbbfbff7",
  "ffffff9fbff3bf7ffbffffffdfffffddbffffffff7bf3g28/7fffff3ffff7f3ffff7ffffdg12/7ffffffbd",
  "ff9ffffff9fdfffffffff1fdff5bfdff91g46/777g49/7ffff7g33/7f5fffbffff7fffff7fffff5fffffff",
  "bdff7g12/9g10/9fbfff1fbfff19ffffd3bg241/7ff7g12/7g11/7g10/7f7ffffff7ffff7g18/7ffff77ff",
  "77g30/7fffff7f77fffff7f7g26/7ff7g20/77ff7f7ff7g13/"]

/-- Packed bitset 25 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask25 : Nat := sunMask% [
  "g18/dbfffffbg17/bg10/dfdfffffdfffffffffdg47/dg23/dbfffffbfbffffffffdffffffffbfffbg58/7",
  "bg25/bbg15/77g22/7fff7ff3g29/7ffdg17/dg26/7g17/7fffffff7fff77g49/d7g18/dffdff77g21/75f",
  "fffff7g26/57fff7fbg17/3g27/7fbg10/77ffbg44/bffffff7g10/bg24/7g17/7fffff7ff7ffff7g139/5",
  "fffff73ff7fffffffdg27/7fffffffdfffff77fffdg151/bfffffbg11/bg21/dg10/bg50/7f7f7fbfffffb",
  "7f7fffffffdg17/dfffffff5f77g12/775ffff75ff7g30/dfffffdg17/dfffffffffbg30/dg66/dg83/dff",
  "7f7fbffff7f7f7fffffffdffffffbg19/377g12/77f3ffffffff7ff37g140/bg209/7ffff5ffffff7g28/d",
  "g17/dg11/7g59/dffffffffbfdfffffddffffdfffffffffbffdffffffffbfdfffffdg30/7g11/7g12/3fff",
  "ffbg23/bg23/7g107/7g35/bg14/bffffffffbffbfffffffffdfbffffffffbffffffdfffffdfbg11/bg39/",
  "7f3g29/bdg11/dg11/dfffbg104/7g38/7f5g28/bdg28/bfffffbfffffffffdg243/7ff7g12/7g61/7fff7",
  "g30/7fffffff77g58/7fff7g18/"]

/-- Packed bitset 26 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask26 : Nat := sunMask% [
  "g34/3g17/7g41/7g48/7g17/5g35/7g39/bg23/bbg15/77g22/7ffffff77g159/dg17/dffdff77g22/7ff7",
  "fff7g31/7g58/bg275/7g42/dg267/7f7fffff7g16/7g11/77g35/7g143/7g20/5f7g21/dg14/dg53/7ff7",
  "f7fffff77ffff7g53/7g142/3f7ffff7g34/bffffffbg162/7fffff7g16/7g12/7g35/7g35/dg35/dfffff",
  "dg23/dfffff7g41/7ffff7fffff7fffff7g53/7g66/7g40/7g41/bfffffbg11/bg35/bg11/7g34/bg59/bg",
  "60/7g54/7g56/dg41/dg336/7g100/7g21/"]

/-- Packed bitset 27 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask27 : Nat := sunMask% [
  "g18/5g15/bg21/dfff7fdf7fffffffdg17/7fff7g28/dff7ffdg23/bfffffdfdfffdff7ff9f7fff9fdffff",
  "fdg12/7ffdg35/bg23/bg16/777g25/7ff77g133/dg23/dg17/dfddfdff75g22/dffdfff7g26/7ffff7g47",
  "/7g12/7fffbg259/5fffff7fff7fffffffdg23/7fff7fffffffdfffff7g260/5f7ffffffff7f7g11/7g13/",
  "dffdff7f5577ffffffdfdfff7f5fffffdg61/bg79/7ffff7ffffff7fff7fffffffdfff7ffffdg16/dfffff",
  "ffffdffffdg15/dg40/7f7g11/7g23/77g28/7g142/bg18/7g22/bg170/5ffdg29/dffdg17/dg20/dg29/d",
  "fdg18/dg16/ddffdfdfffffffffbffdffffffffbfffffdfdg30/7g11/7fff7fffffbfffff3fffffbg29/bg",
  "17/7g107/7g142/bg36/bdffdffffff9fdfffffffffdffffdfffffddg137/7f5g45/dg16/dg255/7ff7g44",
  "/7ffff7g59/7g90/"]

/-- Packed bitset 28 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask28 : Nat := sunMask% [
  "g26/bfffffbfbff7bfffffbg11/dffff79f7fffffbfff9fbffffffff7bg58/3fffffffbfffffffdfffffff",
  "7fbf7fbg17/7fff7g37/bfffffbg17/bbbbg15/37g22/7ffffffbbg159/dg17/dfffff77f7g19/77ff7g31",
  "/7fff7fbg17/3g23/7fff7fbg11/7g269/7ff7g35/7g14/7fffdg155/dg99/7f7fffff7g40/77g23/7g149",
  "/7g14/dg23/dg60/7f7fffff7ff3f7g14/bbg16/73377fbfbfffffffff7f3g11/bg135/7fff7fbfff7f7ff",
  "7g27/bffffffbfffbffbg15/bg142/7fff7fffff5f7g27/dfffffdg11/dg17/7g158/bffff3bffffbg23/b",
  "g18/bg148/bffffffbfbfffffbffffffffbbfbg20/bffffffdfffffdg11/bfbg39/7f3g33/bg18/bg115/7",
  "g56/dfffffffbdg15/bg10/9fbfffbfffffbbfffffbg258/7g104/77g34/7ff7g43/"]

/-- Packed bitset 29 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask29 : Nat := sunMask% [
  "g21/7g12/77g16/77ff7ff7fff7g22/7ff7fff77g47/77ff7ffffff77fffff77ffffffff7g23/7ff7fff77",
  "g29/3ffff3g23/33g10/b7fff73g17/7ffff7ffffff77g150/5ffffffff5fffffdff7ffffffff5ff5ff57g",
  "16/7fffff7ff7fff7g31/7fff3g11/b3ffffff7fff7f7fffff7fffb3ffffbfffffbg11/377fffbf7fff3g2",
  "52/7fffff7fffff7fff5fffffdff5ffdff5ff7f7fffdg11/dfffff5f77ff5fffffdf7g204/dg40/77ffff7",
  "7fffffdg10/77g10/77ffff75fff7g17/775fffff7g100/bg63/7f77g14/7g67/bfffff77ffff77ffff77f",
  "fff77ffff37g14/7g17/7f37g10/7g29/75fff777fffff7fffb77g10/3fffff7g10/bg17/33ffffff5fffb",
  "3g34/777g21/7g78/7g11/37fffff7ff7f77ffffffffdf77fffff5ffdg17/5ff5ffdff5ffff3g29/7fffff",
  "7g17/7g12/dffff7dg17/dg47/5fffff7g14/dg11/dffdffdffdfffffffffbffffdffdfffbf5fffff7g41/",
  "7fffff7ffffbffffff7ffffb7g22/bg65/7g24/7ff7f77g34/7g34/bffffff3ffffbbfffff7ffffbbg22/b",
  "bfffdfffffdf3g11/7g138/7g16/7g10/777g41/7g383/7fff7f7fffff7fffff7g29/7fff7g36/7g11/7g1",
  "1/7fffffffff7f7g27/7fffffff7g13/"]

/-- Packed bitset 30 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask30 : Nat := sunMask% [
  "g34/7g17/7g41/7g48/7g17/7g35/7g34/7g29/3g47/7g150/7g29/5g29/7g35/7g16/bffffff7g11/7g29",
  "/7g262/7fffff7fffff7g18/dg28/7g216/dg40/77ffff77g16/77g10/77fffff5g22/75fffff7g100/bg6",
  "5/77g88/77ffff77ffff77ffff77ffff3g35/37g10/7g30/5ffff77fffff7fffff7g10/3fffff7g29/3fff",
  "fff5ffff7g35/77g100/7g11/3ffffff7ffff77g10/7ffffff5g23/5fffff7ffff3g29/7fffff7g17/7g12",
  "/dfffffdg17/dg47/5fffff7g29/dfffffdg17/dfffff5fffff7g41/7fffff7ffffbffffff7ffffbg23/bg",
  "90/7g40/7g41/3fffffbfffff7fffffbg23/bg11/3g11/7g155/7g54/7g395/7fffff7g29/7g52/7g11/7g",
  "47/7g13/"]

/-- Packed bitset 31 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask31 : Nat := sunMask% [
  "g232/bg29/bg198/dg29/dg82/bg342/dg299/dg310/bg108/dg28/bg42/dffffbg149/bg30/dg29/dffff",
  "bg138/dg35/dfffffdg17/dg274/bfffffbg11/bg23/bg793/"]

/-- Packed bitset 32 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask32 : Nat := sunMask% [
  "g262/bg198/dg14/dg14/dffdg79/bg333/dfffffdffdffffffffdg17/dfffffdfffffdg421/bg215/bg71",
  "/bg47/bg149/bg21/dffffffffdffdg31/bg138/dg32/dffdffdffdg14/dffdg1110/"]

/-- Packed bitset 33 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask33 : Nat := sunMask% [
  "g232/bg29/bg10/bfffffbg211/dg81/bbg22/bfffffbg17/bfffffbfffffbg283/dg245/dg107/dg365/d",
  "g15/bg12/bg16/bg25/dg185/dg29/dg478/bffffbbg10/bbg22/bbg793/"]

/-- Packed bitset 34 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask34 : Nat := sunMask% [
  "g18/1ff57fffffffdfff37g15/777ffdfffbff5g10/dfffff5dffffffff3f777g31/3g11/7ff7f7bfffff3",
  "ffffffff7f7ffffff3ff7g20/7ffff73ff7g32/3ff37g22/b3g13/bf73g22/7fff7ff77g133/dffffdffff",
  "ff7ffff5fffff7dfffff7fddfffff5ffdfdffdff55g20/7f5ff5fff7g26/7ff7f75ff3ffffffff7fff7fff",
  "fff77ffd7ffff5f7ffffffbff9fffff9g13/7fff9f7fff3g248/1fff7fffff7f1fff7f9fff773fdg15/3fd",
  "ffffffffdffdfff3fdf7f7fdg141/dffdg13/ddffdg17/dg17/dg11/dfffffdg158/bfffffbfffbg19/bg1",
  "1/bfffffffffbg37/5ffdf5ffffff7fff7fdffdffdfff7f7ffdg11/dffffdg14/dg52/7fffff77ffff77ff",
  "ff37g38/7f37ffffffff7f3g28/7f7fff77ffffff7fffbf7ffff7fffff3ffff777fffffffffbg17/3fffff",
  "ff7fff77g31/3ff37f7fff7g11/37g16/bf3ff3fffffbbg49/5fffff9fffffffff3f1fffb7ffff77ffdfff",
  "ffdf77dfffbdffdg17/5ff77f7ff73fff3g31/5ffd7ffffffdfffdffffff7g10/dfdfffdfdg17/dffffff7",
  "ffffffffdg29/dfdffffffbfffffdffdffdg14/dfddffdfdfffffffffbffffffffbff9fffffdfdbffbg36/",
  "7f7fff777fff3fffff377fff3g13/7fffffffffbg11/bf7fffff7fff7g55/7fff7ffff7f7g27/77fff7ff7",
  "ff7f7g142/bfffffffdg15/bbg10/dbdffdffffff9bdffffffffd9bfffddfdffd9g47/77fffffff7fff7g3",
  "9/7ff7g30/5ff7f7dffdff7ffff7dfffffdffff7g18/7ffdg14/7f5g272/77ff7fffffff7fffffffff7f7f",
  "fffff7ff7g20/7ffff7fff7g31/7g11/7g16/7g15/7g23/7ff7ffff7g13/"]

/-- Packed bitset 35 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask35 : Nat := sunMask% [
  "g18/1g15/3g17/7fffdfffbg19/7g45/3g11/7ffff7ffffff3g10/7ffffff3g29/3g38/bg23/b7g16/7g26",
  "/7ff77g150/dg26/dffdff75g25/dfff7g26/7ffff77g11/7fff7g11/7g13/bg281/1fffffffff7fffffff",
  "9fffff3g17/7g17/3g149/dffdg35/dg17/dg17/dg168/bg79/5ffdf5ffffff7fff7fffffffdfff7f7ffdg",
  "11/dffffdg73/77ffff77ffff7g51/7f7g139/3ff3ff7g15/7g19/7ffbg78/b7g22/bfffdg17/7g13/3g31",
  "/5ffdg29/dg41/dg29/dfdg33/dfddffdfdfffffffffbffffffffbffbfffffdfdg177/7f7g28/7ffffffff",
  "f7f7g150/dg27/dbdffdffffff9bg10/bffffddfdffd9g47/77fffffff7fff7g76/7f7fffdfffffff7g33/",
  "dg289/7fff7g17/7f7ffffff7ff7g61/7g11/7g78/"]

/-- Packed bitset 36 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask36 : Nat := sunMask% [
  "g461/dg14/dg14/dffdg23/dffdg404/dg23/dg385/bg41/bg215/bg71/bg101/bg29/bg65/bg21/dg11/d",
  "g31/bg66/dfffffdg17/dg47/dg35/dfffffdg1128/"]

/-- Packed bitset 37 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask37 : Nat := sunMask% [
  "g18/9g11/dfffbg21/dffffffdg173/bg223/dg21/dfffffffdg29/dg36/dg41/bg281/9g17/9g23/bg13/",
  "dg11/dg141/dffdg17/dg17/dg17/dg186/bg41/bg367/bg44/bg94/dfffffffbfffdg31/bg31/dffdg11/",
  "dg17/dg41/dg29/dfdg33/dfdfffffdfffffffffbg11/bfffffdfdbffbg566/dfffffdffdffffffffdffff",
  "fdg26/dg476/"]

/-- Packed bitset 38 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask38 : Nat := sunMask% [
  "g34/7g17/7g27/7g13/7g48/7g17/7g35/7fff7g35/b7g22/b3g15/73g22/7ffffff77g150/5g26/dffdff",
  "75g22/5ff5fff7g31/7g16/7ffffff7g11/7g29/7fffff7g262/7g12/7ffdg17/dffffffffdffffffffdf7",
  "fffdg144/dg35/dg17/dg11/dfffffdg210/bg42/7g22/7ffffdg16/dg67/7fffff77ffff77ffff77g38/7",
  "f37g10/7g28/7f7fff77ffffff7fffbf7g10/3fffff7g10/bg17/3fffffff7fff77g34/37fffff7g34/bff",
  "fffbbg65/3fffffb7ffff77ffffffffdf77fffffdffdg17/5ff7ff7ff7ffff3g34/d7g17/7g10/dg41/dg2",
  "9/dfdg35/dfffffdg27/dg42/7fffff77ffff3fffff77ffff3g23/bg23/7g66/7g40/7g263/7g51/7ff7g3",
  "3/7f7g11/7g11/7g21/dg16/5g272/7g23/7fffffffff7g25/7fff7g60/7g15/7g23/7fffffff7g13/"]

/-- Packed bitset 39 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask39 : Nat := sunMask% [
  "g19/dg12/7f7ff5g11/77f7ff5fffff57g22/57ffff7ff7g45/7f77f13ff7fffbfffbff75fffffffd3ffff",
  "ffbg10/b3fff577f7g31/7ff3ffbfffffbffbfff3g10/bfbbfffff7ff7bbffff33g22/7ffff7f33g158/55",
  "ff7g14/dff5fd57g21/77ff7fff7g31/7f9ff77g13/1fff7fffffff1fff7f5fbfff5fbfffffbffffffbff5",
  "fbf7fffffff7fbg252/7ff77f7fff3f7ff35g10/7fff7f7bff7fd9g11/9fffffff7fff5fffff9f7g140/df",
  "ffdg25/dg11/dfffffdg15/dg40/77ffff75g17/7g10/77g27/775fff7f5g34/bffffffffbbfffffbg16/b",
  "bg23/bfffffbg11/bg28/7fff7ffff75g13/55ff7fffffdg13/55g11/dffdg155/5ffff77f3fffffffb77f",
  "9fffffbffbdf1ff7dfffbfffffbg17/37ff5fff5f7f77g26/7fff7fbfff7f3bf3g15/bffffbbffff7bffff",
  "ffbffffffbg53/7ffffff7ff7f7fff7f77ff7ff7ffffffffdf7ffffff5ffdg17/5fffff7ff7ffff7g26/7f",
  "f77ffff75g17/7fffffff7fff5f7fff5f7g15/dfffffdf7fff7f7g140/bffffff7ffffffffbfbff3bff7ff",
  "bfbfffbg19/bg15/bffff7g66/7ff7f7fff7g33/77g26/dfffffbffffffbfbfffbfbffffffffbbfbffbbg2",
  "3/dffffd9ffffddfffffbfbg26/7ff7ffbff7ff37f7ffffffffbbg10/bg11/7bg16/7f3g58/7f7g20/7fff",
  "7g20/7ff7fff7f7fff77g29/bg21/dfffffbfbdffffffffdffdfffbg10/9fbdff9bfdff9bffffbbbg245/7",
  "g11/7g30/7fff7g25/7fff77g29/7fffff7fffffffff7f7g14/77g10/77g23/7ffff7ff7g13/"]

/-- Packed bitset 40 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask40 : Nat := sunMask% [
  "g34/7ff5g11/7ff7ff5fffff5g23/5g57/7f1fffffffbfffffff5fffffffdg19/7g42/bg28/bbg15/37g22",
  "/7fffffffbg159/dg17/dff7ff7g22/77ff7g35/7f9g17/1g17/5fffff7g17/5g269/7ff7ffffffff7g11/",
  "7fff7fffff7fdg177/dg100/77fffff7g28/77g33/7f7g43/bbfffffbg41/bg17/bg28/7fffffffff7g13/",
  "55g22/7dg200/dffff7dfffffffffbg17/7fffffff5g31/7fff7fbfff7f3bf3g15/bg10/7bffffffbg400/",
  "bffff3bg47/bg71/7ff7f7fff7g74/bfbfffbfbffffffffbbfbg27/dffffddg11/bfbg29/7fffffffff7f7",
  "fffffffffbg23/bg77/7f7g48/7fff7f7g34/bg27/bfbdg15/bg10/9ffdffdfffff9bffffbbbg245/7g11/",
  "7g95/7g15/7f7g15/7g10/77g45/"]

/-- Packed bitset 41 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask41 : Nat := sunMask% [
  "g232/bg29/bg10/bfffffbg29/bbg292/bg29/bg469/dg59/dg107/dg155/dg53/dg155/dg15/bg29/bg25",
  "/dg185/dg298/bg11/bg23/bg173/bfffffbg11/bg817/"]

/-- Packed bitset 42 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask42 : Nat := sunMask% [
  "g34/7g17/7g33/7fffffff7g48/7g17/7g27/7fffffff7g34/3g28/bbg15/37g22/7ffffff33g159/dff7g",
  "14/dff5ff57g22/7ff7fff7g31/7ffff7g34/bfffffbg12/bffffbf7fffffffffbg252/7fffff7fffff7g1",
  "8/7g28/7g11/7g204/dg40/77ffff77g17/7g10/77g27/775fffff7g44/bfffffbg41/bfffffbg11/bg32/",
  "7g20/5ff7g20/dg11/dffdg155/5ffff77fffffffffb77g10/bfffff7dfffffffffbg17/37ffffff5fff77",
  "g36/7ffff7g27/bffffffbg60/7fffffffff7f7ffffff7ff7ff7ffffffffdf7ffffff5ffdg17/5fffff7ff",
  "7ffff7g29/77ffff77g17/7g11/5fffff5g17/dg11/7g149/7ffffffffbfffffbff7g44/bg74/7g39/77g3",
  "9/bfbfffffbg11/bg45/bg31/7fffff7fff7f7g33/bg18/3g60/7g54/7g401/7fff7g25/7fff7g30/7g17/",
  "7g27/7g23/7fffffff7g13/"]

/-- Packed bitset 43 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask43 : Nat := sunMask% [
  "g145/9fffffffbfffbfffdffffffffbg61/bg15/bg13/bg47/bg159/dg88/9g17/9g23/dfffffffbg23/bg",
  "267/bg23/dg177/dg59/dg157/bbfffffbg17/bg23/bg70/dg24/dg186/bg13/dg15/bg25/dg482/bffffb",
  "bg11/bg35/bg155/bfbfffbfbg11/bg27/dfffffdffffddfffffbfbg32/bfffffbg11/bbg10/bg12/bg693",
  "/"]

/-- Packed bitset 44 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask44 : Nat := sunMask% [
  "ff51ffff42226f66f60fff2f0f41328ff0228ff222ff483a6f6222cfccab2f4022ff55330f44223f51f7ff",
  "ffff0f40228fc8ab8ff8abfff9ffffffffcffffc8ffcff8ff9f8cffcfd9ff8fa8ff8ff8ff8f88ffcffaff8",
  "f8fff9f99ffdf9ffffffeff9fc8ffcf88ff8f9ffffffffdbff2f42706fc6f42f5a2f3f43a0g12/2fc2682f",
  "4220afeeac2f4230ff4220ffc62fffffffafcff86f4664afcaa9effeecffffff0fff206fffff8fff2f0fff",
  "f0cfffa88fff2f8fffa80ffff08fffa86fff6fffff20ffffff1fff718ffff84fff20cfffed8fffafff55ff",
  "cf446ccf46fcff446fcff56ceff66ecfff6fef666edff46fcfccfcff777fffe46cff557ddf557dcfcffdff",
  "c46cefeeefcffcedff51ff8f41204f45f44f456fcf456f4ffd649ff1224f412f0f4120ffffff2f49f0ffcf",
  "a80f4d301f5131ffc9f80f41228fc9f98ff9afff53ffff422fffffffff422fff5333fff23ffff222ffcbaa",
  "ff422fffcefbff6a32ff42f2ffc62fff5733ffebfaff4222ffcafbfffaaaff55ff4f44664f5ff44f446fff",
  "ffff4ff464dff57f4ff46c4f44f4cfccef6f4464ff44644f44645f5ff5ffffff4fc464ffccedcffcecfffb",
  "ff8ff9ef4ffff40ff96f0ff9610ff9ff8ffb620ff979ffffffafffea6ffd7ffffd66cffdec1ff9f9cff9f8",
  "9fffe89ff9e98ff9e8fffbff8fc8accfccfc9fddbf9fc9a88ff8a88ff8ea8ffba8afeaab8fcfa8efccedff",
  "ffff8fecf8dfddfd8fc9f99fc8a88ffaa9ffffffffd9ffaffaaacfdcfcaffaaf8fd9a89ff9b99ff8aa8fdf",
  "a88ff8f88fddf8afdaa8ffd8a8ffffff9fd9b98fd9ffffd8a8ffffff9ff9b9ff51ffff4022ff45f6ff402f",
  "ff6122fff33ffff333ffc0feff4026ffdeaaff4022ff5122ff4522ff557fffc9ffff51f3ffc8abfff8faff",
  "51ff1ff1a04f55f54f51afff55a10ff1a08ff1a28f71a81f71b18fdfb82f51a0ff5fa04f55a01fd1f98fd9",
  "ff8f59f28fd9adffffffff5fffcff460cf4ef4ffffff8f47609ff5718ff4629f45f8af666a8fcee8af4460",
  "fff5718f75649ffff1ffffff8f44628fcce98fffe8ffd9ffaf62e2cf44f48f407f9f4164g12/8f50688f42",
  "e0cfcce8afc060ff44648f44609ff1f18fc9f88f40688ffaed8ff9e8g110/73ff2f62627f6fff3f737f6f6",
  "7e63ff373affa62ef666e2f6262efeeea6f6262ffef62g12/afebfa3fe2f2afeaefaffaeaffffffff6232f",
  "f44f6ffc8bfff55f6fff433fff2b2ff44beff4032fffcbaff403affc9fafff5ffff53f7ffd9faff4032ffc",
  "8bbfffcfeffddff6f4e6f5f4eff4f4d7fcfcf6f4ffc6fcfffef4f4c6f4f4d6fcfcfefffffffff4f6f4f4f6",
  "fffffffcfedffff4c6fcfcdefcfffefff71ff0f6020ffe4f4g15/4609ff13b8fe8a80f64208feca86f7020",
  "ff60200f64249f7131cfedfd0f6022dff9b9affaaaffffff2f6a2f6f6ef6ff6a2f2f6b222ffa22affa262f",
  "6a2e3f6a2faffeafafebaaff6a622ffe233f7b33afebff2ffa22afeaafaffaaaff55ff8f41244fc5f50f41",
  "2f8fc9bc0ff1248ff1260f412c4f45268ffdacg12/0f452f1f53358fc9ff8f4d268fcdadcff9aeg110/d9f",
  "fffffff6f66f6ff446f0f4f200ff0208ff0622f622a0ff22f8feea82f4f20ff4020ffffff1f5131cfcdfc0",
  "f4020afc8f9cffcefffffff1f412fdfccff1f406f1f413f1ff02f9ff02f3f662f9fccffffffff7f40afffc",
  "8ff1f4c2fffffff9fd9ffffffff9fc8af9fffaffff5ff4fc6205ff5f54fcc3f4fc520cff46fcff467cffca",
  "8g12/6fccf2ffcfaf4fcdef5fdf33ffffff4fc4f0cfccf9dffdb9fffbff0f42ffcfcfff4f44ffff45ff0ff",
  "0ffeff2ff0ff0ff0ff1ff8fccffff40ffffffff0f44ff5f55ff8fc9ffffffffcfc8ffcg115/51ff2f4f206",
  "ff4f42f4f2f2f43302ff020aff0222ff6282f4020efcfe82f4220ff4120ff4422ff5575ffc9f82f5f20afe",
  "aa9bff9b9ff5fffffc8aaff44f4ff40ffff51a0ffffa0fff1b3ffc8a8ffffffffcca8ff51b1ffffffffc4a",
  "4ff59b1ffc9f8ff40b0ffc8f9fff8a8"]

/-- Packed bitset 45 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask45 : Nat := sunMask% [
  "ff51ffff40226f66f60fff2f0f41320ff0228ff022ff403a2f62228fccab2f4022ff51330f44221f51f3ff",
  "ffff0f40228fc8ab8ff8abfff9ffffffffcffffc8ff8ff8ff9f8cffcfd8ff8fa8ff8ff8ff8f88ffcffaff8",
  "f8fff9f99ffdf9ffffff8ff9f88ff8f88ff8f9ffffffffdbff2f42306f46f42f422f2f4320g12/2f42282f",
  "4220afcea82f4230ff4220ff462fffffffafcff86f4664afcaa9effeecffffff0fff204fffff0fff2f0fff",
  "f08fffa88fff2f0fff280ffff08fffa86fff6fffff20ffffff1fff318ffff80fff20cfffed8fffafff55ff",
  "cf446ccf44fcff446fcff56ceff66ecfff6fef666ecff46fcfccfcff777fff446cff557ddf557dcfcffdff",
  "446cefeeefcffcedff51ff0f41204f45f44f456f4f456f4ff5648ff1220f412f0f4120ffffff2f41f0ffcf",
  "a80f45301f5131ffc9f80f41208fc9f98ff9afff53ffff422fffffffff422fff5333fff23ffff222ffcbaa",
  "ff422fffcefbff4232ff42f2ff462fff5333ffcbfaff4222ffcafbfffaaaff55ff4f44644f4ff44f446fff",
  "ffff4ff464dff57f4ff46c4f44f4cfccef6f4464ff44644f44645f5ff5ffffff4f4464ffccedcffcecfff9",
  "ff8ff9ef4ffdf40ff96f0ff9610ff9ff8ff9620ff979ffffffafffea6ffd7ffffd648ffde81ff9f18ff9f8",
  "8fffe88ff9e98ff9e8fffbff8fc8a8cfccfc9fd9bf8fc9a88ff8a88ff8aa8ff9a8afeaab8fcfa8efccedff",
  "ffff8fccf8dfddfd8fc9f98fc8a88ff8a9ffffffffd9ffaffaaacfdcfcaffaaf8fd9a89ff9b98ff8aa8fdf",
  "a88ff8f88fddf8afd8a8ffd8a8ffffff9fd9b98fd9ffffd8a8ffffff9ff9b9ff51ffff4022ff45f6ff402f",
  "ff4122fff13ffff133ff40faff4022ffccaaff4022ff4122ff4522ff557fffc9ffff51f3ffc8abfff8faff",
  "51ff0ff1a04f55f50f51afff51a10ff1a08ff1a20f51a81f51b18fdfb82f51a0ff5fa00f55a01f51f18fd9",
  "ff0f51f08fd9a9ffffffff5fff8ff460cf44f4ffffff8f45609ff5718ff4628f45f8af66628fcce8af4460",
  "fff5718f45609ffff1ffffff8f44608fcce98fffe8ffd9ffaf6262cf44f48f407f8f4160g12/8f40688f40",
  "608fcce8af4060ff44648f44609ff1f18fc9f88f40608ff8e98ff9e8g110/73ff2f62626f6fff3f737f6f6",
  "7663ff373aff2626f666e2f6262afeeea2f6262ff6f62g12/afebfa2f62f2afeaefaffaeaffffffff6232f",
  "f44f6ffc8bfff4576fff033fff032ff403aff4032fffcbaff4032ffc9fafff5ffff51f3ffc9faff4032ffc",
  "8bbfffcfeff5dff4f4c6f4f4cff4f4d7f4f4f6f4ffc6fcfffef4f4c6f4f4d6fcfcfefffffffff4f6f4f4f6",
  "fffffffcfcdffff4c6fcfcdefcffdefff71ff0f6020ff64f4g15/0209ff1338fe8a80f60208feca82f6020",
  "ff60200f64201f7131cfedfd0f60209ff9b9affaaaff7fff2f6a2f6f6ef6ff6a2f2f6b222ffa22affa222f",
  "6a2a2f6a2faffeafafebaaff6a222ffe233f7b33afebff2ffa22afeaafaffaaaff51ff0f41244f45f50f41",
  "2f8fc9bc0ff1248ff1260f412c0f41248ffdacg12/0f452f1f51358fc9ff0f41248fc9ad8ff9acg110/d9f",
  "fffffff6f66f6ff446f0f4f200ff0208ff0222f622a0ff02f8fcca82f4f20ff4020ffffff1f5131cfcdfc0",
  "f40208fc8f9cffcefffffff1f412fdfccff1f402f1f413f1ff02f9ff02f3f622f9fc8ffffffff3f402fffc",
  "8ff1f442fffffff9fd9ffffffff9fc8af9fffaffff5ff4fc4205ff5f54fc43f4fc5204ff42fcff467cffca",
  "8g12/6fc4f0ffcfaf4fc56f5fdf31ffffff4fc4f0cfccf9dffdb9fffbff0f40ffcfcfff4f44ffff41ff0ff",
  "0ffaff2ff0ff0ff0ff1ff8fccffff40ffffffff0f44ff5f55ff8fc9ffffffff8fc8ffcg115/51ff2f4f206",
  "ff4f42f4f2f2f41302ff020aff0222ff0282f4020afcfa82f4020ff4120ff4420ff5575ffc9f82f5f20afc",
  "8a9bff9b9ff5fffffc8a8ff44f4ff40ffff41a0ffffa0fff1b3ffc8a8ffffffffcca8ff51b1ffffffff44a",
  "0ff51b1ffc9f8ff40b0ffc8f9fff8a8"]

/-- Packed bitset 46 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask46 : Nat := sunMask% [
  "g225/e7fffe6f4fffeg25/dff7e64ffeeecffffffff7664g17/dff77f5g18/cfff74ffffff8fffafffffff",
  "cffffc9fffbfffffb98ffff0afffa8g10/24ffffffdffffd9ffffdfffff1ffffff9g13/edecff66ffff66g",
  "12/eeg15/eeffffdfdg14/7ffdg11/dfff5fdfffffffffcedffffff8f6965ffe5f4g12/cfffee9ff9aefff",
  "dg22/efac2f6ff4g14/7bbg10/9bg10/b6g10/bg18/aafffbbbffff6ffffffbg11/7fffffffff7bbfffffb",
  "fff7b3g10/aeg17/47ff67g22/dfdcffdfccffcg11/6766ffff45g11/dffdg13/eg17/6g40/eeg11/6ffff",
  "fdfffffdfffffdfffffdg10/ecffffffefefeg19/efffefeffeeffffbbfafeaafafefag15/efffffffffbf",
  "ffffbffbbg19/afffeaffffffafffafffffffdffffd9fffaeffffffcffffccg16/effffffdfffbg19/bfff",
  "bg11/6ffff5fffff52g16/bbg10/92fffffeg11/7g10/5g23/9ffffffff9ff9fbfffffffff1ffffffffdff",
  "fff9ff9fffffbfb9ff9fffffffbg11/77fffffdff9ff9ffbff9ff9g29/efeg18/effefefffdffef6e6aafe",
  "eeg10/57fff7ff6g12/bf75f3ffffffbfffeeg222/2f6ae2ff6fff3f7bg14/affaeaffffffff6ee6g14/ef",
  "e6g15/bff3ff3f3g10/eeg17/7g62/7g14/7g18/6f6e6fff7fff4f6f7fffffffcfffefefffefffffffff6f",
  "6g15/7fff7f7fffffffffdffdg18/eg15/eeg20/9ffffbfffbb98feef8g14/eaacafefffdffffddffffd9f",
  "fbbbg18/affbeffffefffffbffffffffefffffbffafffffbbfbffbbfaffeag10/befaffffffffbfbg22/af",
  "ffffff8fe964ffe5fd1f793fffffffcfffeccff9feffffffdffd379fffbdg12/2f6fff5f7fbdffffff9ffd",
  "bfffffffdff9bg123/6ef7ffec7g13/cffdeeffffbb8ffe3fffeefaffffffff6f6eg18/1f7db7ffffffdff",
  "cefffffff9f696fffffffffeaefffffffdfffef9fffag27/ecffffeg27/9fffafffffffffef60fffff5ffe",
  "f3g11/efffffefffffb9g26/efffffffbbg11/9g10/bdffffff1ffaffffffff5ff4g17/bfffff9ff9ff9ff",
  "bffeg16/7fff5f75ff9ff9g134/3f7f7bffffff3f7f3g23/bbbf7b3ffffffbffffffff7f3ffffffbff7fff",
  "fffbfb7f7fbbffffffbfffbg15/65f4ff65g17/9bbfff9b9ffffffffeda8g17/cff7ffbfffdfdff71b3g12",
  "/"]

/-- Packed bitset 47 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask47 : Nat := sunMask% [
  "g226/7g41/7g61/cg15/afffffffcg17/9fffffag29/9g17/9g15/eg23/eg79/afff6g19/cfffffdfffeg6",
  "5/bg11/7g29/efffffbg47/bg61/cfffffcg23/dg171/efffffeg43/bfffffffffbg23/eg25/9fffefffff",
  "ffcfffffeg23/dfffbg47/eg29/bg61/9g23/dfffffdg41/dg77/eg53/bg231/efffffffbg17/afffeg181",
  "/efffefffffffeg11/efffefefffeg113/bf8g29/dg15/bg19/afffeg25/bg11/bfffbfafffbg55/efffeg",
  "11/bg13/eg15/bfbg27/bg23/bg145/cfffefffffff8g65/bfff6g11/eg11/efffffeg65/bg11/7g11/bg1",
  "1/efffffeg41/bg23/bg19/dg29/9fffffbg23/5fffff9g149/bfffbg23/bg47/bfffffffbfffbg59/bg35",
  "/bg13/"]

/-- Packed bitset 48 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask48 : Nat := sunMask% [
  "g268/7g15/7f7g48/7g41/7ffffeg11/7g51/7ffffff6g13/eg21/dg35/dg11/cffffffffbff9f7fffff7g",
  "17/efff9beg28/bfbffff4g15/bbg10/9g11/bg11/bg19/efffbbbffff6g28/7bbfffffbfff7bg11/eeg17",
  "/5fffeg25/dfffffffffcg19/4g15/dg13/eg17/7g40/eeg17/dfffffdfffffdg16/eeg119/eg18/dffffd",
  "ffffeeg81/dfffff7g17/bbg11/2fffffeg11/7g10/7g23/9ffffffffbff9fbfffffffff5g14/9ffdfffff",
  "ffbg11/bg24/bffbffdg32/eg23/efeg11/bfffeeg10/57ffffff6g12/bffdfbffffffbfffeeg225/bfbff",
  "ffff7g68/bff7ff3fbg29/7g96/7f7fffffffffdg11/dfffefffffeg11/6g15/7g18/dg56/9ffffbffffb9",
  "fffffbg16/bg12/dfffffd9ffffbg18/bffbfffffefffffbg17/afffffbbfffffbg16/bffbffffffffbg24",
  "/efffffffbffbffffffffbffbg12/eeg22/bg13/bfffffffffbfffffffbfffbg10/bg124/7g21/dfffefff",
  "ffbfffff3g15/7f7g19/1f7g13/efffffffbf7g25/efbfffag61/bfffeg12/3g22/efffffefffffb9g34/b",
  "bg11/9g11/dffffff1ffaffffffff5ff5g17/bfffffbg11/eg20/7f77ffbffbg134/3f7ffbffffff7g27/b",
  "bg11/bffffffff7fbffffffbg11/b7g11/bg19/75f5fff5g17/9bbfffbb9fffffffffdag18/cfffffbffff",
  "fdff75bbg12/"]

/-- Packed bitset 49 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask49 : Nat := sunMask% [
  "g226/7g41/7g277/bfff77fffff7g17/effffbeg35/4g16/bg23/7g29/aaffffbbffff7g42/3g11/eg17/7",
  "g59/6g29/eg17/7g40/eeg17/dfffffdfffffdg16/eeg10/eg23/efffffeg43/bfffffbfffbg24/ag18/df",
  "fffdffffag12/eg28/bg19/bg45/bg11/bfffffeg55/bffffbg24/9g10/bg11/bg89/eg11/ag23/6g12/bf",
  "fff3ffffffbfffeeg222/bffffbffffffbg17/bg53/3ffff3g29/7g77/7g18/7fff6fffffffdg11/dfffef",
  "ffffeg65/eg37/9fffffffffbffffffeg29/dfffffdbg23/bfffeg41/bg307/dfffefffffbfffffbg37/3f",
  "ffbg11/efffffffdfff6g19/dfffefffffag61/dg15/62g22/efffffefffffb9g34/bbg11/bg11/dffffff",
  "3g11/dg59/7fffffbg177/bbg11/bg17/bg24/bg22/5g23/bfffff9g35/bfffffdg18/"]

/-- Packed bitset 50 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask50 : Nat := sunMask% [
  "g225/eg41/e6ffffeg11/7g23/7g20/cg11/cg11/cg71/dg13/edg47/dg35/5g11/dffffffffag23/cffff",
  "fffffag53/bg22/bg11/bg18/affffbbfffffeg28/7g11/7bg58/dfffffdfffffcg11/7g20/dffdg128/ef",
  "eg21/efffeffffeeffffbfffffaag21/efffffffffbfffffbffbg44/dfffffbfffag41/bg46/dg17/bbg10",
  "/9bg28/5g23/9ffffffff9ff9g26/dff9fffffbg35/dffffffff9ff9g53/eg11/effffeeg11/7g20/bff5f",
  "fffffffbg227/7f6ag11/bg14/effeeg10/eeg34/bff7ffbg94/7g33/6f6effffffffeg11/efffefefffeg",
  "46/dg56/9ffffffffbbffffeg17/bg20/9ffbg20/affbg11/bffffffffeffffffffag11/bbg16/bg44/dff",
  "dffffffffdffdg29/dg22/eg15/dffdffffffffdffdg131/dg14/cffdeg10/efffffeg32/1ffdg11/cffff",
  "ffffbf6g25/efbfffag33/eg27/bg39/efffffefffffbg27/efffffffbg31/3ffaffffffffdffdg17/bfff",
  "ffbfffff9g26/7f75ffbff9g174/bg43/7g11/bg44/9bffff9bfffffffffedbg28/dffff7fbg13/"]

/-- Packed bitset 51 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask51 : Nat := sunMask% [
  "g12/7f7ff79g11/9ffd37ffffffffddfffff777ffdffb3f5573fffdffbffdfbff77g43/dbg14/dffbfffff",
  "bff9fffffdfdfffdffbff9fffff9g17/dffbffdfffff9f9g24/7ffbffbg17/3fdb7g13/7fdf7fffdbbg13/",
  "bfffff7g35/bfffffbffffbffffbfbfff7fbfffbffffff7fffffbffff7fffffbg12/bbffffbg32/7ffdfff",
  "5g11/7g17/5ffffddfdff77g25/dfff7g26/5ff5f75ff7ffffffff7fff77ffff3bfff93ffff57dffffff3f",
  "f9f3ffffbffffdf9fffffffff9fbfff1f7fff9g29/3ffff7f73fff37g10/bfffff77fffffffff7f7bfffbg",
  "10/77fbffffffff73fffffbfbg20/7ff7fff5g11/577ffff7ffffd7fffddffffddffff7777fffffffffdg1",
  "6/d5f7g24/7ffff71fffff3fff7fffffff9fff7b3fff7g17/7g13/7ffffbg17/9g126/dffdg14/dffdfdff",
  "ffffdffffffffdg17/dg160/75f7fff5ffffffb3fff1f5ffffbbfffdbffff5f5ffdfb9ff71f3ffffffffdd",
  "f9ffffffffd9ffff5ff7fffbbdg18/df7ff5ffffffff7f7fdffdfddfff7fdfddg16/dg12/dfdg15/dg248/",
  "3ff7ff7fffff3ff3f7bfff7bffff7g13/7ffbfbg24/3ffbf7fffbg34/7ff7ffffb7ffffffffdfbfffdf7ff",
  "fffbbffdffbg14/7ffffffffbffffb7g30/5ffdffffffffdffd7fdg14/d7g34/dfffffdfffffdg23/dfdg1",
  "5/dffffffbbfffffffffdfdfffffffffdfbfffbffbffffffffbfbfffdfdbff9fffffdb9g135/bffbfffff7",
  "ff3b7ffffff3ffb3ffff7f7ffffbg13/bfffff7f7bbffffbffff7fb7g144/3f7fffffffffdfffff3fff3ff",
  "fff7fffffbf3fdfffffdfbfffffffff7fbfffffff3f5fbg28/dff1ff5g11/53f9fffbf7fff7g25/bg11/bf",
  "fdg11/dg20/dfffffdffdff7ffff7dfffffdfffffdffdg14/7ffdf7g12/7g13/dffdfffdfdg246/7ffff77",
  "ff7g17/7f7ffffff7ff7f7g15/7ffffffff7ffff7g26/7ff7g10/b3g10/bbffffbg11/bfff7ffbg28/b7ff",
  "fffbffffff"]

/-- Packed bitset 52 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask52 : Nat := sunMask% [
  "g260/df7g15/dg98/7g10/7g64/7g34/ddfdff77g25/dfff7g26/dff5f7g22/bfffff7g13/7ffdg13/dfff",
  "ffffff9fffff5g35/bg11/bg18/7g11/7g16/7fbfffffffff7g35/7g11/dg23/dfffff777g27/dg32/9fff",
  "ffbg11/9fffffffff7g17/7g13/7g167/dffffdg197/7fff5fffffffbfffdg19/7fffffbg27/bg362/3g11",
  "/bffbffbg23/7g29/3ffbg48/bg17/7fffffbg35/bg31/5g11/dg21/7g34/dg73/dg29/bfffffdbg146/bg",
  "11/bbg23/bg13/bfffffffffbg11/bg145/bg11/dfffffffff7fffff7fffffbfffdfffffffbg19/3f7fbg3",
  "1/3ff7g12/bfbfffbfffff7g25/bg56/dg41/df7g26/dffdg288/7g29/7g34/7g10/bbg10/bbg16/bg35/b",
  "g13/"]

/-- Packed bitset 53 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask53 : Nat := sunMask% [
  "g30/dfffbfffffffffdg11/dffbg177/bffbg250/dg29/dg36/dg34/dffffffbg16/dg59/bg53/bg150/9g",
  "17/9g191/dg238/dg17/dg23/dg372/bg11/bffbg29/bg26/bg61/dg13/bfffdg31/bg31/dg11/dg94/dg2",
  "2/bg12/dg29/bfffffdbg569/dfffffdg11/dfffffdg423/bbg28/bg49/"]

/-- Packed bitset 54 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask54 : Nat := sunMask% [
  "g30/dfffbfffffffffdg11/dffbg200/dg17/dg209/dg32/dg30/dfffffdg21/bbg11/dg23/9fffffffffb",
  "fbg47/bg204/9fffffbg11/9g64/dg126/dg236/bg40/dg12/bffffdg357/bg14/bffbg105/bfffffffffd",
  "fffffdfffffffbfffdg31/bg31/dg11/dfffffdg124/dg35/dg10/bdg366/dg25/dfffffdfbg11/bffffff",
  "fffdfbg31/bg53/bg47/dfffffdg11/dg429/bbg10/bbg16/bg42/bffffff"]

/-- Packed bitset 55 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask55 : Nat := sunMask% [
  "g12/7fffff9g11/dfffbfffffffffdfffffff7fffdffbbfff7g15/7g45/bg17/bfffffbg17/bg29/bg35/7",
  "ffbffbg20/b7g13/7fff7g19/bfffff7g146/7g29/5ffffddfdff77g25/dfff7g26/7ffff75g27/7g13/3g",
  "16/dg56/7ff3g22/7fffffffff7f7g15/7ffbffffffff7g141/1fffff3fff7fffffff9fff7b3g21/7g13/7",
  "ffffbg365/7g22/bfffffbffffff5g23/dg372/3fffff7fffffbffbffffff7g19/7ffbg26/3ffbg40/7fff",
  "ffffbfffffffffdfbg11/bfffdg17/7ffffffffbffffbg31/5ffdffffffffdg20/d7g34/dfffffdg29/dfd",
  "g15/dffffffbg10/dfdg15/bg11/bfbfffdfdbffbg173/7f7g38/7g159/dg21/bfffdfffffffbg21/dg33/",
  "7ff7g14/bfffff7g29/bg11/bg44/dfffffff7g33/dg311/7ffffffff7ff7g26/7g34/7g11/3g16/bg11/b",
  "g35/bg13/"]

/-- Packed bitset 56 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask56 : Nat := sunMask% [
  "ffffffffdffbff7ff7g12/dg13/df7fffffffffdffb7f5f77ffff7fbffff37f7ff7g18/9ffffbg152/df7f",
  "ffff7fffffffffdfffff5f7g153/dfffff7g20/eg20/dfffff7g26/dffdg14/dffffffbfdffbfffff7g17/",
  "effffbbffdf7fffdf7fffffff7fdg11/dff0g11/81fdfbeffffffdg15/eg29/aag10/6g11/76g16/b3g10/",
  "a6g11/ag17/7g46/77ffff7ffffff6g17/eg11/eg10/effffff5g10/eg11/eeffff7g11/eeffff7g12/dg1",
  "1/dg11/dffffeeg10/eg13/bfffafffffafffffeg11/efffffafffffeg19/bfffffbfffefffffeg18/eg18",
  "/dffffdffffeeffdffffffffeffdfffffdfecffdg23/dffdg40/afffffbfffffbg11/efffffefffffeg35/",
  "eg13/bffffbff7ff7g18/bg16/7fffffbffffffff7fffffdfffffffffbfffffff5ff7ffdg26/5g17/dffff",
  "eeffdg13/e8ffffeeffff7ffffff6fffff3ffffffff5ff6ffdff9ffffe8g222/bffffbffffff3g17/bg52/",
  "b3ffff7g29/7g16/bg17/7fffffbg35/b7g20/dfefff7fff5fffffffffefdfffefdfffeg11/6fffdg11/5f",
  "ffffdfffffffffdfffffff7fffffdfffffffeg18/dg23/bg11/eg10/ecffffbfbg16/d9ffffefffff9g354",
  "/bg11/dfffefffff7fffff6fffffefff5fefff7f3fffffff7f7fbfffffff1f7fafffdfffffffefffffffdf",
  "ffefffffff1fffffffffbf9fffafdfffafffff7g53/ef9fffeg19/dfffffffffeedfffefffffeg19/7ffff",
  "6g12/7ffff7ffffffdffffdfffffddffffdffffff9g11/5g43/5g15/7f7fff9g137/bffffbg12/bfffffbg",
  "28/b7f7fffff7ffffffffbg11/b3f7fffffffffbffffbg17/5g23/bg14/dffffffff5ffffffffdffcff7ff",
  "ffffffdff5fffffdffbffffff"]

/-- Packed bitset 57 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask57 : Nat := sunMask% [
  "g262/7fffff7g15/7f7g159/7g20/eg78/bffffbfffff7g17/effffbbffff7g30/2g11/9ffffbg53/aag10",
  "/6g30/7g23/eg17/7g52/7ffffff6g29/eg17/5g10/eg17/7g11/eeg17/dg11/dg16/eeg28/afffffeffff",
  "feg11/efffffag25/bfffffffffefffffeg37/dffffdffffeeg11/eg82/bg11/bg11/efffffeg41/eg13/b",
  "ffffbg24/bg22/bg24/bg40/5g17/dffffeeg16/eg18/6g14/7g13/ecg341/7g34/7g69/7fffdfffffffff",
  "efdfffefffffeg27/7g15/dg21/eg90/dg366/bg11/dfffffffff7fffff7g15/7f7fffffffff7fffffffff",
  "7f7fbg41/bfdfffefdfffafffff7g53/efdfffeg29/efdfffffffffeg37/7ffff7g23/dffffff9g11/5g59",
  "/7f7fff9g190/bffffffff7ffffffffbg11/bff7fffffffffbg22/5g62/7ffffffffdg18/"]

/-- Packed bitset 58 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask58 : Nat := sunMask% [
  "ffffffffdffbg18/dg13/dg11/dffbg200/dg17/dfffffdg155/dg47/dg91/bbg35/bg11/bg112/bg222/d",
  "g341/bg47/bg14/dg17/dg32/dg17/dffffffffdg14/dg23/bffffffffdffffffffbg228/bg11/bg17/bg1",
  "05/bg23/bg35/bg193/bg16/dg366/bg11/dg25/dfffffffbg11/bfffffffbfffbg31/9g15/bfdfffbg85/",
  "dg11/dg442/bg59/bffffff"]

/-- Packed bitset 59 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask59 : Nat := sunMask% [
  "ffffffffdffbg32/df7fffffffffdffbg10/7ffffff7ff7g179/df7g21/5f7g153/dg26/eg20/dg57/bfff",
  "fbfffff7g17/eg10/7g30/2g11/bdfffbg53/aag10/eg30/7g41/7g52/7ffffff6g47/7g10/eg11/eeffff",
  "7g11/eeg29/dg156/dffffdfffffeg94/bg11/bg11/efffffeg60/bff7g44/bffffffff7fffffdg17/5fff",
  "ffdg26/5g17/dfffffeg17/cg17/6g14/5fffffdffdg347/7g34/7fffffbg63/7g13/efffffeg17/eg15/7",
  "g23/7g87/bg16/dg366/bg11/dfffffffff7fffff7g15/7f3fffffff7f7fbfffffff5f7fbfffdg43/efdff",
  "fafffff7g53/eg25/dfffffffffefdfffffffffeg49/dg23/9g11/5g59/7f7fff9g137/bg85/7g32/5g62/",
  "7g11/dfffffdfffffffff"]

/-- Packed bitset 60 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask60 : Nat := sunMask% [
  "g260/df7g21/5f7g153/dfffff7g20/eg20/dg57/bg10/7g22/bfffff7g30/4g40/eg30/eg10/6g29/bbg1",
  "0/a6g29/7g52/7ffffff6g17/eg22/effffff7g10/eg11/eeffff7g11/eeg29/dg137/eg18/dffffdffffe",
  "eg94/afffffbfffffbg11/efffffeg55/bffffbg24/bg22/bg24/bg40/5g17/dffffeeffdg13/ecg10/7ff",
  "ffff6g14/dg237/bg11/3g17/bg53/3g34/7g34/7g42/7g20/dfefff7fffdfffffffffefdfffffdg15/6ff",
  "fdg11/5fffffdg122/d9g365/bg11/dfffefffff7fffff7fffffefffffffff7f3fffffff7f7fffffffff1f",
  "7fag19/dfffeg17/bfffffbfdfffafffff7g79/dfffffffffefdfffffffffeg37/7g11/dffffdg296/7g21",
  "/7f7g32/5g23/bg35/cg11/dff5g15/"]

/-- Packed bitset 61 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask61 : Nat := sunMask% [
  "g111/9ffffffffeffffeffffffaffffeefffffbffffebff9fffff8ffeffcffbff9fffff9ffbg11/effffeb",
  "ffdg17/bff2f4ef6fffff52ffbff3f4ffcg12/bfdbfdff4225efeeec2f46f6fff334ffdf3fffffffafeffc",
  "7ff77dg18/cffff6efffffcfffefcffffdcffffcdfff6fdffffdfffff5efffecefff6fffff7cg11/deffff",
  "cdfff7dg14/7dffcf4cffcffefcfff7ffdffffdfffffedg14/4ffcfccfcff77g20/efcffdffd5fdg18/8ff",
  "ff64ffff4g12/cfffffffff3edg17/2ffff6ffffbc8fff743fffbdg10/7g15/73ffff6g12/bffff7ff7fff",
  "fbffffffefffbbfff632fffffffff6b76fffff7ffefafff77bfffebfeff773g16/dffffffff4ffff44fffe",
  "fffffffcffffcffffffdffdfdff55f5cfdcef6f5466fff575cfff64g12/dfddg20/9fffffeffffe1fffff0",
  "fff65afffff8fff6e9ffffdffffffefffee6fff7ffffff7cfffec3ffffdeffffcg132/affffeffffffafff",
  "efaffffc9fffbdbfffaeg11/dcffffcaffffeffffbeffffffbfffbfag25/71ffff4ff6fff5f7fff3ffffff",
  "76g10/7fffffffff4077fffefeff5276fff177ffff76ff55ffffcbffff5g18/1ff9ffdfecff7ffcff5efff",
  "ffa7effffe8fffaf9ffbbffff1b7ffffffbff1ffffffb6efffa6fff5ffbff9ff9ff9g16/7fffcffcf6cffe",
  "f4ffffff8fcf649ffffdcfff7e9ffdfdff666fefceefafcceefff57fffff64bffffdffffff9ffdg20/afef",
  "ffcff4f79ff1ff9f5ff7g12/9fdfffffffffefeeefaff167fff577afef77fff1ffaff9ff9f517g123/7fff",
  "7f6ef67fffff7ffbff6f6feeffffffefff6effffffff7777ffffff6f626effff76g12/efeffe7ff3g22/7f",
  "f7fffff7ffffffff5fffffffbfffffffffdfbg11/bfff5g17/5g11/5f3g19/6f7eff5ffeff4fffffffdfef",
  "cfffffcfffefffffffff5d6fcfdfeg11/7fcfdf6fffffffeffdffff7d7g16/9g11/cg20/9fffbf9ff9bdff",
  "ecfdffffffeffceefffbfecfefefbffbbdffedfd9ff9g20/2f6fff6ffefefffbef2f6fa7efffbeffffaebf",
  "fbbfff6aafffffffafeffefffbf6afffa73f7bbfbfebff3ffbg16/75ffffffff4ff5f54ff5effffffdcfff",
  "fcg15/5f7cffdecg12/cfef6f7f7ffdffffffdf7d7g124/bffffffffeffefffffdff0f4f2c8fffff8fff6e",
  "fffffffffa2fcfeeac3f5fffffff7cffffffffddfdffcfff1f59fdg18/bf6fffffffff3ff7ff3f6f3fffff",
  "bfbfffafbfffbfffeeg12/efffffffbfefffffffffbg31/dffefffff5ffffffffef66g10/6fffffbdg22/b",
  "fffcfefffffbfffffffffdffdg231/7ff6feffe6ff6ffffffff6fef7effffffefff6efffffffff67fefefe",
  "e6fe77eg10/eeg12/7fff7g22/cfefffcf4fffdffff5ff4ffffbfffffffffd9bdffffffffccaffff9g10/d",
  "fbdffd9fdffdffdff5dbg13/"]

/-- Packed bitset 62 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask62 : Nat := sunMask% [
  "g225/eg34/dbfffffa6ffffeeg10/3g23/7g26/efffffcfffefffffffcg23/efffeg51/7fffdfdcffcffeg",
  "38/dfddg28/dffffff5g20/8fffff6g17/cg45/7g34/7g30/bg10/bbfffffeg21/efeffff7bg10/7bg16/d",
  "ffffffff4fffffdg11/cg14/dfffffdffcffcg11/5g20/dffdg72/eg17/eg145/ag11/afffefffffffbfff",
  "ffbg41/bfffbg28/1ffffdffffff5g35/bfffffeg11/1g10/d5g29/dff9ffdffdg23/dffffffffbfffff9g",
  "29/dffffffff9ff9g16/7g12/eg14/bg21/6fefceeg10/5ffffff6g13/bffdg20/effffffffeffdg25/dg2",
  "4/dffffeffffffdg136/7fff7f7eg42/7g37/7g97/7g33/6f7eff5fffffcg11/cfffffcg15/6fffdg17/df",
  "6g10/dg35/eg20/9ffffffffbbffffeg17/bffffefefbffbbfffffff9ffbg20/6fffffeffeg14/eg20/bbg",
  "16/bffffffeffffbg28/75ffffffff4ff5ffdg11/cg20/dffcffdeg15/ef6f7f7fffffffffdffdg134/eff",
  "eg14/bfffffcg14/effcffeg23/dffffffff1ffdg22/7g25/bfbg14/eg22/efffffffffbg69/bg27/efeff",
  "fffbg247/7fffff7ff7g20/eg17/efefeg17/eg13/7g32/dg29/dg10/cfeg21/ddffffdfffff5dg14/"]

/-- Packed bitset 63 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask63 : Nat := sunMask% [
  "g150/bffbfffffdfffffdffbff9fffff9ffbg17/bffdg32/7ffbffbg20/bg14/7f77g20/bfffff7ff7g54/",
  "7g12/7g10/7g55/dg11/dffffdffffffdg14/5ffdfddfdff77g22/dffffff7g26/5ffff5g42/3ffff7ffff",
  "fdfffffdg264/1fffff3fff7fffffff9fffffbg17/7fff7g13/3g166/dg93/dg12/7g11/7g10/77fffffff",
  "ffd3g16/d5ffffdbg32/dfffffdg10/7ffffff9fffbfffffbg13/bg59/dffff5ffffffdfdf7dffffffdfff",
  "7g21/dg14/dg15/dg29/7f7fff7ffff7g54/7g10/77g140/7ffbff7g15/7g10/777fffffffffbg26/7ff3g",
  "31/7ffffffff5fffffffbfffffffffdfbg11/bfff5g17/5g13/bg31/5g32/d7fdg32/dfffffdg29/dg20/d",
  "ffffffffbfffffdfdfffffffffdfffffbffffffffbffbfffffdfdg42/7ffff7ffffbfffffbfffffbg112/7",
  "f7g38/7g147/1f5ffdffffffdg21/bd3fdffffffffdffffffffddffffdfff3f59g40/7f7fffffbfbfffbg3",
  "1/bg11/bg40/5g11/7g62/dg243/7ff7g35/7ffffffff7g29/7g34/7g11/7g78/"]

/-- Packed bitset 64 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask64 : Nat := sunMask% [
  "g237/bg22/dbg16/dffffffb3g55/efffffeg28/7g10/7fffff7g52/efffff7g13/eg20/ddfdff77g22/df",
  "fdfff7g26/cffff6g12/efffffffffbeg23/7ffffbffffff5g51/bg19/efffbbfffff6g11/77g15/7bg10/",
  "7bg48/cg15/dfdfffcfffff5f7fff7fffffff4g15/dg42/eg11/eeg16/eeffff7g12/eg11/dg156/dffffd",
  "ffffeeg81/dg35/d7ffffefffff7ffffff7g10/7fffffbg32/cffffffff5ffffffffeffffecg14/df7g18/",
  "effff6ffffffbffbffbg32/ef4ffffffafefefbffffdeffffeg14/eeeg11/7ffffff4g12/bffdg248/7fff",
  "ffefefeeffffffefffeeg48/7ff3g31/7g44/7g17/7g42/eff4fffffffffefcfffffcg15/6fffdg17/dg12",
  "/dg35/eg29/bbfffeffdg15/bffefeffffffbfffffffdbffbg29/efefffbffefffafeg10/efffbbg22/bff",
  "effffffffbg38/eg17/effffeg17/7ffffeeg12/efeg153/eg11/afeffe8fffffcfffeeg10/7fffefffffd",
  "fffffff7g15/dfff3f7g41/efffffffbfbfffag31/bfeg50/7ffffffffefeeg10/efffffbg27/efffffffb",
  "g12/dg243/7ffffffffefeffeffffffefffeeg21/7g13/eg12/7g34/6g27/bbfffffffffefag22/bg12/bg",
  "13/"]

/-- Packed bitset 65 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask65 : Nat := sunMask% [
  "g120/eg17/eg10/ebffbfffffcffeffcfffff9fffff9ffbg80/bg16/77g29/7g26/efffffcfffefffffffe",
  "ffffeffffffdg11/efffffffff7fffff7eg22/7g25/cffeg19/edg14/dffdfddfdff77g22/dffffff5g26/",
  "6ffff4g12/eg11/dg22/7ffffbcffff77bfffbdg58/bffffffeffffbfffffefffffffff7ff7ffffffffefa",
  "fff7fbfffffffff7f3g139/3g28/dffffffefffffffff7ffffff7efffefbffffdg150/afffefffffffbg10",
  "/eg17/dg10/beffffffbfffffbg38/5f7g39/efeff5f77fff977ffff76ff5fffffdfffff5g27/cg17/efff",
  "fecfffffffffbffffdg11/dfffffffeefffeefffdffffffffbffdg26/cffefeg12/bfffffdg17/efceeg11",
  "/7fffff66g12/bffdg29/6f79g23/9fdg18/177ffff77ffef77fff1fffffdffbf737g191/76g159/eff4g3",
  "3/efcg21/6g10/dg35/cg20/9ffffffffbbdfffcfdfffffffffdfffffbfecfefefbffbbdfffdfdg30/6fff",
  "feffffefffffffeg10/effffbfffffeg18/6efffe7g42/efffffeg11/eg23/effffeg12/efeg153/effeg1",
  "4/bfffffcffffefffffffffeffefffacg11/cfffffffffdfdffffff3ff9g48/bfbfffffbfffbffffeg20/b",
  "g11/bg40/5g28/bdg26/cfefffffbfffffffffdg243/6ff7g20/eg17/efefeeg30/7fff7g28/ef6g38/eee",
  "g49/"]

/-- Packed bitset 66 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask66 : Nat := sunMask% [
  "ffffffff9ffff89f8ff98fcffaffaff88f8ff8affff8affffaafbff88ffffc8f8ff9bf9fff9f9ffffffff8",
  "af8ffe9faffffffff88f9fff4244ff13fff01245f84f44f6666ff64644f0fff4faaadcf80f44ff82c5f402",
  "44f02244ff3355f5137ff00244fffffff88fdcf88adcfa22a6ff33fffa3fa6fafff6fa62affb2ff6ff22f6",
  "faaaaffe6fe6fe66e6ff77f7ff33b7ff2ea6fb33b7ff2aa6fafabffaafbefeeefeff42f4ff53ffff5355ff",
  "4f44ffffffff42f4ff42f4ffeadfff4ff5ffdaccffc645ff6af4ff424fff7355ff4244ffdecfffcfccffca",
  "dff44207ffdbfff5520cfffffff66a2ff44204f4c3f4fceeacfffffff44a86f44205ff6af4ff4204ffffff",
  "f66226fcfa8ffeefaefcca9cf89ffeffdffff09f16f8df46f2ff2ffffffff09ff6fcffcef09ffff09f97f6",
  "bff7fabfaeffbf66f19f9ff9ff8efa9f8ff89f8ef99f9ef0ff04fffffff0ff0ff8fff4f6fffff0ff0ff8ff",
  "f4f8ff8cfaff8cf8ff8cf6fff6g10/04f1ff17f2ff04f8ff8ff8fffcfaffbef88aacffdffff99a8cf88fce",
  "faaaaffccedcf9bbfdf8fa8cf88f8cf8df8cfeaabef8ae8ffffffffbbbbff98a8cf89a9ffffffff8cf9cf8",
  "1204ff13fffa32f6f91f44f2322ff01204f232f6fffffff2bf26f212f4f4920ff0b205fffa8cf11315f012",
  "44ff9a8ff89ffcf89a9ff22266ff33fffffffffb3ff7f2f32ff2222ff222f6faaafef22f26f22fa6f62226",
  "f22226ff2226f3f33ff22a26fffffffaafaeffaabef11f0cff13ffff331cf81f4cf2333ff1171df213fcf8",
  "fb8df01f0cf8178cf4130cf2330cfff30cf11b9ff8934ff89bfffffffff89bbcfc464eff9bfff91226ffff",
  "fffa222ff8420ef802f7faaa8efffffff80386fc0a06f82206ff2226f91f1ff80286f89a8ff89f8ef8cfbe",
  "fccfccff9bfff89b8cf98fccfaabaff88f8ffccffcf8bb8ff99f9df8fb8cfccb8cffffffff8b8cf99b9dff",
  "8b8cf89bfff99f9dfffffff44646ff57fff6766efccf46f7f6fff44646f557f7feeecef55f57fe66e6f646",
  "46fffffffffe46fffffff54e4ffcdecffccfcefccefeff0244ff13ffff1644ff5f55ff326fff0264ff02f4",
  "ffebccff5ff5ff0aefff0244ff3244ff1344ff33f7ff135fff9affff8fcfff8adcff4645ffffffff336fff",
  "4f4dff226fff0245ff8afdffafcdff2f55ff22edff02c5ff3fffff9acfff537fff0245ff9bcfffafefff8a",
  "ddfa2f06fff3fff87206f82f46fae22ffc66c6fffffff8ea8ef93f17f9328ffc2206f83726ff3f17f9ff1f",
  "f82246fffffff8ff8ef8aa9eg109/4c6f4fffffff4d644fccf64f6e66ff5c6f4ffc6f4fceffcf4cf44f4c6",
  "e4fcdeccf4ef54ffc646f5d755f4cf44fcdefffccfccfccefcg109/6e2f6ffbbfffafaf6fafffef3e2fff2",
  "b2f6f2b2f7fafafef2aff6f2a2f6fffffff2f2f6fff2f6ffffffffa2f6fabefffafffefabafef112f4ffff",
  "fff112f5f90ff4fbaafff9aafff102f6fffffff10ff4f566f4f702fcf1a2f4ff8ag15/99bfff9fffcf98af",
  "cf00604ff17fffffffff91fd5ff2e2ff02604fffffff8ae8cff2f06f88e8cf60704f02624ff0604f91715f",
  "00644fabebffccfccfb9f9df26a04ff3ffff23a04fa2f76f33f3ffffffff2aaf5fffffffa2ff6faaf8cf6a",
  "a4ff2bafefffafcf3fb55f22a0ffffffffbbf9dfaaa9ff81224ff33fff89aadf81f64f23a3ff23264f012f",
  "4f8bfacf01f24f012a4fffffff032f4fffffff15335f8b264f89afffa9fecf8babcffffffff9bfff0f204f",
  "80f46f6666ff04ff4ff22f6f8ee8cf00f04f446c4f4f204ffffffff0204f11315f00204fabaaffaaffefc8",
  "a9g110/042ffffdfffff32fffe4ffffafafff01ffff222fff8aafff00ffff00fffff02fff022fffffffff3",
  "33fffffffff89afffafffffa8affff8accfff3ffff130cff1f5dff222fffffffff02ffffaa8cffff0cff8a",
  "8cff131dff2a2cffffffff931dff020dff9a8fff8f8cff8a9ff4f204ff13fff45205fc0f44f62f2ff40204",
  "f4f2f4fefa8ef40f04f46f84f44204ff2244ff1204ff3337f4f304ff9a8ffd9f9dfcce9c"]

/-- Packed bitset 67 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask67 : Nat := sunMask% [
  "ffffffff9ffff89f8ff88fcffaffaff88f8ff88ffff8affffaafbff88ffffc8f8ff9bf9fff9f9ffffffff8",
  "8f8ff89f8ffffffff88f9fff0244ff13fff01245f80f44f6666ff44644f0fff4f8aadcf00f44ff02c5f402",
  "44f02244ff1355f1135ff00244fffffff88fdcf88adcfa22a6ff33fffa3fa6fafff6fa22affa2ff6ff22f6",
  "faaaaffe6fe6fe66e6ff77f7ff33b7ff22a6fb33b7ff22a6fafabffaafbefeeefeff42f4ff53ffff5355ff",
  "4f44ffffffff42f4ff42f4ffeadfff4ff5ffcaccff4245ff62f4ff424fff5355ff4244ffdacfffcfccffca",
  "dff44205ffdbfff45204fffffff6622ff44204f443f4fcea8cfffffff44284f44205ff62f4ff4204ffffff",
  "f66226fcfa8ffeefaefcca9cf89ffeff9ffff09f16f89f46f2bf2ffffffff09ff6fcffcef09ffff09f97f6",
  "bff7f8bf8effbf26f19f1ff8ff8ef89f8ff89f8ef89f9ef0ff04fffffff0ff0ff8fff4f2fffff0ff0ff0ff",
  "f4f8ff8cf8ff8cf0ff84f6fff6g10/04f1ff15f0ff04f8ff8ff8fffcfaffbef88a8cffdffff89a8cf88fcc",
  "faaaaffccedcf99bfdf8fa8cf88f8cf88f8cfeaabef8aa8ffffffffbbbbff88a8cf89a9ffffffff88f9cf0",
  "1204ff13fff232f6f81f44f2322ff01204f232f6fffffff23f26f012f4f4120ff03205fffa8cf11315f012",
  "04ff9a8ff89ffcf89a9ff22226ff33fffffffffb3ff7f2f32ff2222ff222f6faaafef22f26f22fa6f62226",
  "f22226ff2226f3f33ff22226fffffffaafaeffaabef01f0cff13ffff131cf81f4cf2333ff1131df013fcf8",
  "fb8df01f0cf0138cf4130cf0330cfff30cf1131ff0130ff89bfffffffff89b9cfc4646ff9bfff81206ffff",
  "fffa222ff80206f802f7f8aa8efffffff80386fc0206f82206ff2226f91f1ff80206f89a8ff89f8ef88f9e",
  "fccfccff9bfff89b8cf88fccfaabaff88f8ffccffcf8ab8ff99f9df8fb8cfc8b8cffffffff8b8cf99b9dff",
  "8b8cf89bfff99f9dfffffff44646ff57fff67666fc4f46f6f6fff44646f557f7fceecef55f57f666e6f446",
  "46fffffffff646fffffff4464ffcdecffccfcefccefeff0244ff13ffff1244ff1f55ff226fff0244ff02f4",
  "ffabccff1ff5ff02cfff0244ff3244ff1344ff33f7ff135fff9affff8fcfff8adcff4645ffffffff3367ff",
  "0f45ff226fff0245ff8afdffafcdff0f55ff02c5ff0245ff3fffff9acfff135fff0245ff9bcfffafefff8a",
  "ddf82f06fff3fff83206f82f46fa222ffc6646fffffff8aa8ef93f17f8228ffc2206f83306ff3f17f9ff1f",
  "f82206fffffff8ff8ef8aa9eg109/4c6f4fff7fff4d644fccf44f6e66ff4c6f4ffc6f4fceffcf4cf44f4c6",
  "c4fcceccf4ef54ffc644f5d755f4cf44fcdefffccfccfccefcg109/2a2f6ffb3fff2f2f6fafffef2a2fff2",
  "a2f6f2a2f7fafafef2aff6f2a2f6fffffff2f2f6fff2f6ffffffffa2f6fabafffabffefabafef102f4ffff",
  "fff112f5f90ff4fbaafff98afff102f4fffffff10ff4f546f4f502f4f122f4ff8ag15/99bfff9fffcf98af",
  "cf00604ff17fffffffff91f55ff262ff00604fffffff8ae8cff0f04f88e8cf40704f02604ff0604f11715f",
  "00604fabebffccfccf99f9df22a04ff3ffff23a04fa2f76f33f3ffffffff22af5fffffff22ff4faaf8cf62",
  "a0ff23af6fffafcf3fb15f22a0ffffffffbbf9dfaaa9ff01224ff13fff89aadf81f64f2323ff01224f012f",
  "4f8bfacf01f24f012a4fffffff032f4fffffff11335f01224f89afff89facf89abcffffffff9bfff0f204f",
  "80f44f6666ff00ff4ff22f6f8aa8cf00f04f446c4f4f204ffffffff0204f11315f00204fabaaffaaffef88",
  "a9g110/002ffffdfffff12fffc4ffffafafff00ffff222fff8aafff00ffff00fffff02fff022fffffffff3",
  "33fffffffff89afffafffff88affff8a8cfff3ffff130cff1f5dff222fffffffff02ffffaa8cffff0cff8a",
  "8cff131dff220cffffffff131dff020dff9a8fff8f8cff8a9ff4f204ff13fff41205fc0f44f62f2ff40204",
  "f4f2f4fcfa8cf40f04f40f84f40204ff2204ff1204ff3337f4f304ff9a8ffd9f9dfc8a9c"]

/-- Packed bitset 68 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask68 : Nat := sunMask% [
  "g218/beaeg20/66ffffeffeff66ffffbfbfffffeeg15/7bg15/3fbfffffbfffafbeffffffffdff6g16/ccg",
  "11/6ffdfffffffdfffffffffdfddg16/7fff7fddff7f5dffffdfffffecffffffffeff7g20/6e2fffe726ff",
  "efffffeeaeg10/bg15/6726ffffffff773fffffbg41/6g17/eeg22/bfffff6fffffbfffffbfffffbfffffa",
  "efffffffaff27g13/9fffdfffffff8ff0ff8fffcfcff8cfaffafffff9dg16/24fbffbfffff1ff9ffbff9g1",
  "1/efefeg13/eeffefffffffccefcfffffffcfefcfefffeffdffdfffffffffeg15/ddffdfdg17/89636g13/",
  "99fecff3e2g20/affeeffbg10/4f62ffffeacffffffffd7fdffffffff9ffdg34/2ffabfaff76ff7faag11/",
  "bfbffffffff6ff2fff6f67f3fffffbbg13/effffffff99fdg14/99g10/99fffff1fffffffdffbffffffdfd",
  "ffffffff7ffffffff7ffb9ffff99ffff9dg124/cffceg13/9ffecfffffffaffaffcfffcfafffffbffbg23/",
  "effbfffdg13/dfffdfffffff4c64eg13/ccfcefff6ffffe66ef5d7g35/e6efffffff55f5fffdfffffffeeg",
  "11/6g14/dffdff3fffff9ff4ff3ff4fffffeg29/7ff3g17/9g37/7g52/7ffffff7g38/eefefffefeffee6c",
  "6fffffffceefeffffffffbg12/76fff3ff7fffffffd375ffffffffdffeeg115/cdffeg13/dcfffffeffffd",
  "dffdffdffffceffcfeffffffdffdfffffffcffffffdffeffdfdg18/cg115/6e6f6g13/efffefff7fffff6f",
  "6f2f6f7fffffffafffeg13/7f7fffff7g15/bbffffffffefffffff996f6g13/9fffcg14/cefefffffffbff",
  "feg15/effffaeg21/9fffcg25/9ffdfffeefff8ee8g21/df9dfffffffcfeffffceacfbffbff9dfddfbffbg",
  "16/e06g17/effff3g10/ef5g11/effff9dfffffffffeg12/ddffff9g11/bdfffffff89e26g13/a9fefff3e",
  "bffbbf75f197f5f9ffbdfaffaeg13/4f6fffffffff3f7bdf9bffdfffffffb9ffdg25/abfeeffe67ff8eff5",
  "ffaef7ffeecg11/ddg15/6e6fffffff1b77dfffffffbaffeg115/1cg17/dg10/99ffff32ffffdeg11/9g12",
  "/7fffffffff337fffffffff99g35/9fddff362fffffffff36ffffbe8cffffffff9f9dg10/ag10/7dfff175",
  "dffbfbg14/5f7d7g25/dd7f5f5f7f5ffffdg11/ddg10/dffff7f5fff7fff7f7ddffdfdffdfffdffffff"]

/-- Packed bitset 69 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask69 : Nat := sunMask% [
  "g221/eg47/eg59/7g17/eg35/dg29/dg23/7g29/7g181/ag29/9fffffffffcfcfffffag41/9fffff9g33/e",
  "g29/eg35/dfdg17/cfff6g13/bfffeg25/ag51/dg37/ag11/ag35/bg29/9g17/bg29/bg29/bg141/eg13/9",
  "fffefffffffag11/eg35/bfffdg29/eg13/cfffeg13/dg105/dfffffeg205/eg65/dg119/cfffeg13/dg11",
  "/dfffdfffffffcfffdg169/efffeg13/efffeg13/eg11/efffeg55/dfff6g17/eg17/eg11/eg47/dg37/8g",
  "27/dg19/bfffffffffdg23/7g17/eg17/dg11/eg29/dg17/dfffffffefffeg13/eg15/dfffffdfdg39/dg1",
  "7/dg25/afffefffffff8g215/9fffffbfffffdg35/3g11/9g63/dg41/dg55/dfffdg17/dg29/dfffffffdf",
  "ffdffffff"]

/-- Packed bitset 70 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask70 : Nat := sunMask% [
  "g243/7g10/6fffffbfffffffeg33/bg11/ag11/dg19/eg12/6ffdg17/dfddg20/7fddff7ffdffffdfffffe",
  "eg41/7g39/7f7g58/7g17/eeg22/bg11/bg11/bfffffeeg10/7g29/7g12/eg29/7g139/d9f7g15/9fedfff",
  "f7g23/eg14/dff2ffffffdffffffffdffdffffffff9g37/3fffffffffefffffag13/bg11/2g15/bg13/eff",
  "ffffffd9fdg14/9bg17/3fffffffdg11/dg26/bfffffddg127/eg17/eeg25/bffbg57/dfdg32/7g47/75fd",
  "fffdg35/dffdffbffffffff4ff7ffffffffeg29/7ff7g17/9g37/7g99/efefffefffffffdfffffffffeffe",
  "g22/6fff3ff7fffffffdbfdffffffffdffeeg115/ddg17/cfffffeffffffffdffdg17/dffdfffffffdffff",
  "ffdfffffdg20/eg115/7f7g19/eg11/6fbg11/bfffeg21/7g16/bg16/df7g15/dfffcg29/eg43/dfffeg25",
  "/9ffdg11/dg23/9dg17/dffffbff9ffdfffffbg17/5g18/eg29/effff9dg22/ddffff9g11/bffffffffddg",
  "34/ddffffffffdffffeeg13/dg15/dfdfffdffffffffdg28/bfffefff7fffffff5g23/dg15/7f7fffffff1",
  "f7g13/eg115/1cg17/dg16/33fffffeg11/dg22/777fffffffffddg35/9fddff373fffffffff3fffffbffc",
  "ffffffffdf9dg10/ag11/dfff37ddffffbg14/5f7dg32/7ffffffffdg11/ddg10/dffff7fdfffffff7ffff",
  "ffffdffdg10/"]

/-- Packed bitset 71 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask71 : Nat := sunMask% [
  "g218/beg40/bg41/3g11/bg11/dg20/cg11/effdg17/dffdg20/7fffff7ffdg20/eg29/eff6ffffffffeg2",
  "9/7g11/7g130/ag35/ag11/ag47/bg11/efeg16/effeffffffffcffcg13/efffeffdg12/eg15/ddffffdg1",
  "7/cg21/cg25/ag39/dg50/bg11/ag11/bg17/7g10/bbg22/99g16/b9g35/dg23/bffff99g148/dfffcg25/",
  "bg33/dg25/7c6g15/eeffeffffffffeffeffdg46/7dfffffdg35/dffdffffffff9ffdffbg41/3g17/9g90/",
  "7g46/eg11/eg11/eeg28/7g10/d3g10/dg119/cdg17/cg11/dffdffdg10/eg24/dg142/6e6g15/efffeg13",
  "/eg11/efffeg38/bg16/df6g15/dfffcg29/eg15/eg27/dg29/9g12/eg23/dffdg14/dg10/9dg44/eg29/e",
  "fffffdfffffffffeg13/dg25/bbg29/bffffbbg30/eg15/bbg10/bbg28/abffeffffffffefffffbfffffeg",
  "40/1bg11/ag118/5cg17/dg11/9ffffbbg17/dg22/737fffffffffd9g35/9ffdg20/befdffffffff9ffdg2",
  "7/7fdffbg74/dg25/7g11/dg10/"]

/-- Packed bitset 72 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask72 : Nat := sunMask% [
  "g329/7g16/ccg11/7g22/ddg28/5g11/eg12/7g29/7g100/7g17/eeg22/bg11/bg11/bfffffeeg119/eg17",
  "/eg29/eg31/dfffdfdg17/dff77g16/edffff7g23/eg17/2g18/dg46/7g41/6g29/effffffffdffdg14/9g",
  "26/dg11/dg161/cg18/cg10/eg14/bffbg30/dg13/dg11/dffdg14/dg17/dg47/5ff5g42/dg11/dg11/eg8",
  "8/7g59/7g41/eg11/cg35/6g14/dff5ffffffffdffeeg115/dfffeg29/dg181/7fff6g17/eg13/bg11/bff",
  "feg47/efffffffbfff6g17/cg25/bfffeg43/bg29/9g14/eg24/dg22/bffdffffffffbg17/46g17/eg29/e",
  "ffff9dg22/ddffffdg11/bg134/bfffeg11/dg23/dg25/5fffdg11/eg115/5g35/bg41/7g11/dg38/dffff",
  "f3g29/9g23/dg11/bg59/dg11/ddg10/dg26/dg10/"]

/-- Packed bitset 73 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask73 : Nat := sunMask% [
  "g19/dffffffffbfffbfbffdffffffbfffffbffffd9ffffd9g11/9g10/dbfffffbg11/9f9g26/7f77fff7f7",
  "7f9fffffffbdff9bf75ffbbfff53357fdbfdfffbfffff77g53/7bfff3fffff3fffffbbbfff7g11/77g22/7",
  "fffffffbg28/757g14/7ff7ff5g11/5ff7ffdffffff7d7ffffffffdfffff77dfff57g16/dfdg14/dg23/7d",
  "g16/5dbf7f7fbf7ffffffffdbfdfffffff7fffffdg29/5fff7f9ffd7f7ff7ffffffff1g17/5fff7fffff7g",
  "13/7ffdg23/9g14/dffdffdfff7g10/7ffdffffffffdffffffdfdfffdfffff7g11/dffffdffffffffdffdg",
  "143/d5f33f7fff3fb7f37g10/7ff77ff9ff5f59f5fffbf9ffffffdffffffff1f7fff9fdfffffffff9g26/7",
  "fff77fffbbffff3fffffbbffff3f77ffbff7ff7777ffbg17/3b7g35/5dffffddff377fff3f3fff3ffffffb",
  "9dff1f3fffbffdff175fffbb9g16/37fff9bg10/dfbdg133/bbfffffbg16/bbfbffbg18/bg46/7fffffdff",
  "d7g13/57g10/55f7ffffff7f7dfdg20/5df7g15/dg126/77g16/bf7g10/ddffff7dfffbfdfffbdg16/7fff",
  "fff7dffffdg28/7f7fbfff7fbf73g20/bbfbffbbbfffffbffffbfbg15/bg364/bg12/bff7f3bg10/bbff7g",
  "32/bfffffbg11/bg22/9fffdffbg10/13g11/3ff5f7fff7fffffffdg23/dbg11/bg25/ddffbfbfffbfbg15",
  "/bg11/bfdffdffffffdfffffdfdffd9fffffbfbfffffffffbf9dg13/7ff7ffbfffffbg11/bbg10/bfffffb",
  "bffff7bf7g14/7fffffffbbg15/bfbg14/dg18/7f7fffdffffffffdf75f7df5dff5fffffffdg11/7d7fdff",
  "f77dffdg28/5f7fffbg15/7g11/dfffffff5fff5f5fbg11/bfdfff7fdf5f3fdg250/5dffffddfff77g18/d",
  "g11/dfff7dg23/7dg16/dg14/7ff7g15/7f7g14/77g10/77f7g15/7ffff7ff7g19/"]

/-- Packed bitset 74 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask74 : Nat := sunMask% [
  "g254/7fffffbbbg15/77g22/7fffffffbg48/7ffdg11/dg14/7g14/7fdfff7g78/bf7fffbg57/dfffff9g1",
  "7/9g21/7fffff7g13/7g62/7g30/7g173/dfb3f7g30/7f7bfffffffbg15/3fffff9g53/7fffffbfffffbg1",
  "1/7f77g20/bg37/dg11/7fffff7fff3fffffffdfffbg41/dg172/bffbg74/dg17/5g11/ddg10/7g23/5dg1",
  "64/7g11/dfffffdg35/dg485/7f3g11/bg42/bg34/dfffdg13/57g14/dfffff7fffffffdg74/bg47/dffdf",
  "fffffffbg51/bg23/bf7g22/bbg57/dffffffffdffdffdg13/dg15/dfffffdg31/dfffffbg15/7g11/dg11",
  "/7fffbg13/dfffffff5f7fdg250/ddffffddffff7g18/dg41/dg79/7g23/7g22/"]

/-- Packed bitset 75 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask75 : Nat := sunMask% [
  "g153/bdffbfffdfffbg96/bg47/bg29/dg65/dg38/dg24/dg88/9g17/9g320/bffbg23/dffffffffbg179/",
  "bg17/bg17/bg170/bg119/dg11/ddg11/dg22/dg177/dfffffffffbfffffbg25/dg487/bg11/bg189/dfff",
  "fbfffffbg47/dffdffffffffbg32/bfffffbg11/bg11/bg506/ddg29/dg168/"]

/-- Packed bitset 76 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask76 : Nat := sunMask% [
  "g19/dg17/dg17/dfffffdg23/dg47/7fffffffff7f9fffffffbdffbfffdfffbfffdfff7g15/7g58/3fffff",
  "7fffffbbbg15/77g22/7fffffffbg28/75g18/7g27/7f7g15/7dffff7g33/dg23/7dg17/dff7f7fff7g19/",
  "7fffffdg29/5fff7f9ffd7g13/1g17/5fffffffff7g13/7ffdg266/7ff7ffffffff3g21/7f5ffffffffbg1",
  "68/dffff7fffff3g24/dg10/bg266/7fffffffff7g13/5g11/ddg10/7dg22/5dg144/7g31/dfffffdfffbf",
  "dfffbg17/7fffffffdffffdg477/bff7f3bg10/bg36/bfffffbg34/dg17/77g16/7g11/dg23/dg39/dffbf",
  "bfffbfbg15/bg23/dfffffdfdffddfffffbfbg29/7g21/bg23/bg77/7f7g52/7g39/bg27/dg15/bg13/dff",
  "fffffffbg252/5g11/7g18/dg11/dg29/dg50/7g28/77g22/7g22/"]

/-- Packed bitset 77 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask77 : Nat := sunMask% [
  "g153/bdffbfffdfffbg95/bg48/bg29/dg148/bfffffbg57/dfffff9g17/9g68/bg239/ddfbffffffffbff",
  "bg32/9g21/dfdg171/dg18/bg17/bffffdg148/bg101/dg17/dg12/dg198/bg13/dfffffdfffbfffffbg25",
  "/dg469/bg17/bg11/bg95/dg29/dg74/bg59/bg11/bdg25/bg11/bg11/bg185/bg43/bg11/bfdfffffdfff",
  "bfdg250/ddffffddg23/dg58/dg109/"]

/-- Packed bitset 78 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask78 : Nat := sunMask% [
  "ffffffff9ffffcffeffdffeffeffefff8g10/eaffffefffffd9ffffd9ffffdffffff9g10/dbffffeffeg12",
  "2/aa2ffffb7fffbffbffbfffffaefafff2fffff7ffffaaaafffffefffffffff77g22/3bbffefabg16/6fff",
  "f57fffff77fffffefffffffff56f4ffdg14/dffdffdffd667fffefcffff7fff77fdff77f5ffdeeg14/4e26",
  "fffdffff5f2ag11/3fff4234f4dffffeeeaefffffffddbbff4626ffffbf5ff5f25fffffff77fb7fcfeag14",
  "/9g11/0ff36f8ffe6feffeffffffff1fffffeffeefcfffff9ffbff6fff7faffaeffff7ff5ffbffffffffef",
  "fag14/aff6ffffffffaffbffbfff6feffffffff3ffafffefeffaefaffaffbffbffefff6g10/a7ffffbffbf",
  "fb7feffag122/8ff6g17/e5f2ff2g20/afffffbfffff4ff6ff8ff27ffffadf5ffbdfffff7g26/bg16/2ff2",
  "fff333ff2fffefaabfefaffaffbbfbff62366faff26ff3f37fffffffbbbg21/9bfefff1fffffff7cf8fffc",
  "fa7fffff1f7dfa3ffefffffffeffeff9dffdfd1ffffeff6cffff6dff3ffff99ffffd9g16/cfefffffffff9",
  "f37ffffffffa2f7ffffffff91ffffeeefefffffff9fbfffc1f76fcfe77ff3f77ff1ffff913f7fc9g16/cff",
  "effffffffcffaffdffecg10/bffcfffefaffaff9ffbdfffffffcffeg11/edfdfffdfffffffcg17/7e66fff",
  "f7fff6f6eefeffe6f7ffffff7777f7dg22/646e6g10/67fffffff75ffffefeeg16/26fff17ffffff67ffff",
  "f7ff3f7fff0277ff5fffffefeg15/4367ffff67ff1f77ff33fffff3ffffdag17/77g10/3g12/7g18/dffff",
  "fdfffbfdfff3g17/3fffff3f5g19/aaf6ffff7fff8fa26faffe7faef2fff66f6fffffffeeafef9ffbff9bf",
  "bffcaaeeffff26ff3ff7fdffbff9bg130/4f6fffffffff4f67cffffecf6efefffc6fcffdffefffffffeffe",
  "dfddffdfcfeeffcff7cffdf6ff5d7fdf5dffffddeg123/6e7g11/bfefafffef3efffffb3f6f2fffffafbfe",
  "fag17/afbf6fffff7ffffffffb7f7febg16/df6fffffffff5f6f5fdfffcffffffffeefff57g14/dfdfffdf",
  "ffffefdfeg21/dg24/9g10/9fffdffafffffaebg20/99fbdfeafeefafefeffdfeffddfbdf99fffffbebg16",
  "/beg10/e66fffff6ffff3g29/bdfffffffffafefffffdfffffdfffbbg27/37ffffffbffffffff23f3fff3f",
  "7ff23ffefabfaefaffag14/afef6fffffff7f7bffbb7f7g26/dffff0f2a4f8ffe6feefffffcff4ffbffffa",
  "eeacf8g11/5f3g12/a7ffbbbff193bffffag232/afeg10/32fffffffffaf2fffffffffbfffffaafcfffffd",
  "ff9bbdff9ffffffbbdffffffff9bbfffb3fdfffbbg14/6feefff7ffff6fee7feffe6f66fffff6ff7ffffff",
  "fefeeeg13/67ee7ffffeeg13/7fff7g18/"]

/-- Packed bitset 79 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask79 : Nat := sunMask% [
  "g217/babfffff7g15/aeg16/bbbg40/3ffffffbg22/7g26/eg17/dffdffdfffffffffefeffffffff7ffdff",
  "7ffdg20/eg29/cff6ffffffffeffeffffffffdbg16/5g11/7g68/eg23/eg61/eg11/afffefefffefag167/",
  "8g23/6g23/ag21/7g44/bg16/2ffffffbffffbfffffaaffffaffffffbg17/3g10/bbg22/9bfffffbg10/bf",
  "ffffbffffff9g23/dg23/bffff99g22/eg24/eg10/bg19/bg11/effffbfffffbg28/cg17/dg17/cfffefff",
  "ffffdg29/dfffdg25/7e7fffff7g25/7g49/7g25/bffff1g17/3fffffdg11/eg29/1fffff3bg107/7g35/7",
  "g16/effffffff6fffffffeeafefdg21/6ff3g10/dbg130/6g23/eefffffdffdg13/eg21/effdfffffdg136",
  "/6e7g15/afffff3fffffffff6fafffffffbfffag19/bf6g20/bg18/7g15/dg12/eg20/dg15/eg21/dg35/9",
  "ffffffefffffeg23/dffdfffffffffefeffdffffddffdf9dg80/dfffffffffefeg11/dg32/37g15/23ffff",
  "fbffffbfffffabffefag19/ef6fffffff7f7fffbbg40/afffffeefffffeg10/aeffffdg30/bffff1bg263/",
  "bg18/afeffffffffbg23/bbffffb3fffffbg15/7g17/efffff77g16/efefeg23/eg13/7g22/"]

/-- Packed bitset 80 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask80 : Nat := sunMask% [
  "g32/bg11/bg10/ddffffd9ffffdffffff9g10/dbg142/bffbffbfffffbffffff3g10/bbbbg15/77g22/7ff",
  "ffffbg135/dg23/7dg17/dffff777g21/77ffffdg29/5fff7f9g17/1g17/dfffff7fff7g13/5g51/7g10/7",
  "g30/7g175/3ff3g32/5ff7fffffbfffffbg155/7ff9fffdfbg11/bg21/dfdg61/7g10/7f7fffffffff7g41",
  "/7fffff77g36/bg104/7fffffffff7ffffffff7f77f7dg23/dg22/75g38/7fffff7ffbfffff7ff7g26/5bg",
  "16/3bg10/dbg29/3g12/7g18/dfffffdfffbfdfff3g17/3fffffffdg31/bfbb7fbfff7fbff3g34/bffffff",
  "bg15/bg142/7ff7ffffffdg29/dfffffdg188/bff7f3fffffbg42/bfffffbg30/7f7fdfffdg29/dg13/dg2",
  "3/dg35/bffffffbfffffbfbg21/dfffffbg11/dffffddg11/bfbg29/7g11/3g58/bg52/7f7g52/7g33/1f3",
  "bffbg26/bdg13/5fbg12/bfffbbfff593fffffbg246/7g11/7g104/77fffff7g28/7g23/7g22/"]

/-- Packed bitset 81 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask81 : Nat := sunMask% [
  "g22/effeffffffag10/eaffffefffffddfffff9ffffdffffff9g160/bfffffaefffffbg10/bbbbfffffeff",
  "fffffff77g22/3ffffffbg36/eg12/eg17/dfffffdfff77ffffefcfffffffff7fdfff7f5g74/dfffff77g2",
  "2/7g58/5fffffeg14/bffffff7fefffeffff7ffdffbg50/eg11/afffefefffffeffeffbfffffffff7g10/e",
  "7g11/7g151/6ff2g20/efffffbffffffff7fffff77ffffadfdffbdg151/afffffaffffffbg16/effefffff",
  "fdffbffffeffeeffffefffbffffdbg47/6f7ffffffff9g17/9fbffff1f77fffe77ffff77ff1ffffd57f7ff",
  "bg37/eg14/cfffeffffbffdg26/edfdg11/dg92/67g56/3f7g15/efeg16/377ffff67ff9f77fff3fffff3f",
  "ffffbg141/bfffffaefeg14/eeafefdg20/66fffff7fffffffdbg151/eff6ffeffffffefffffefffffffef",
  "ffffffffdfffffffeff7effff6g165/effffffffef2fffffag27/6g20/bg34/dg12/eg20/dfdfffdffffff",
  "fdg23/dg35/9ffffffafffffafbg21/dfbdffbffffafefeffdfeffddfbdffffffffbfbg41/3g29/bdfffff",
  "ffffafeg11/dfffbg45/eg11/efffffeffeffeg17/efeg57/affeffeefffffeg10/effacfdg26/afffbfbf",
  "f59g263/ef6g15/eefeg79/efffff67g16/efeeeg37/7fff7g18/"]

/-- Packed bitset 82 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask82 : Nat := sunMask% [
  "g242/eg11/7fffffbbbfffffefffffffff77g22/7ffffffbbg35/eg12/6ffdg17/dffdffff77g14/7ffdff",
  "7ffdg56/dg17/dbfffffbg10/dff5g47/effffeeg22/eeg17/7ffffeg23/bg26/eg20/7ffeg27/7g11/7g1",
  "60/edfaff6g20/eg14/7fffff3ffffffdg62/bfbfffffffffafffffffafffffffff3f7fffff2fff7g11/bg",
  "40/afffffaffffffbf7fff3g10/effeg14/eff6g14/dfffffddg145/eeg25/bffbg68/efeeefeffeeg13/7",
  "g47/75g47/bfffffbff7ffffffffeg17/7g14/7ff7g11/dg43/7g34/7g17/7g39/cfefefeffefffef2g15/",
  "eefefdffbg17/2ffffff7fffffffdbg142/efffcffffefffefefffffffffdg10/effffffdffdfffffffeff",
  "ffffdfffffdg152/efaffffffeffffffff6f2fffffffbfffag19/bg22/bg30/efffdfffcg29/dg13/dfeg6",
  "4/effffffebg21/dffdfffffffefeffffdfffffdffffddfffffffbg28/eeefffffeffff7g30/dfffffffff",
  "eg13/dffffbg44/effffffff7g11/eefeffeg14/efeg51/cfeeffaffeefefffffffff7fffffffffefff8g1",
  "3/bg13/7fffffff5f7fffffbg258/6g16/efcffffffffdffdg20/dffffffffdg31/efeeffeffeeff7g35/7",
  "fffffffeg14/7g22/"]

/-- Packed bitset 83 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask83 : Nat := sunMask% [
  "g111/bdg22/77g16/bdffbfffffffbf7f7f377fdff5ffffff7f7f77g14/9ffdg10/bg23/7g17/bffffffeg",
  "10/7g23/bffffffbfffffbg12/eg16/ccg11/6g28/67g16/5dffff6cg10/cg42/7g21/bf7fffbg11/3f7g3",
  "5/eg11/effffeeffff3g17/eeg11/7fffff7ffffbg23/bfffffeeffffbg114/efffffffdfffcfffffeg11/",
  "eg11/cfffffcg11/eg19/dfffefdg15/efdfbdg17/ddffff7ffffbf7g16/effffbf7f7fbfffffb0g14/1fb",
  "edffff8ffbg38/7g35/77ffff6ffffff7g10/eg11/effffffffdffdg14/dfffffff77fffff7g11/dg22/bf",
  "ffff7g11/37ffdg13/bg114/eg17/eeg10/eg10/bfffbffbffffbfffffbaefffffffffbg11/bbg20/dffdg",
  "14/dg17/5g47/5ff7fffffdg30/cfffffdg11/eg11/efffffdg11/eg41/eg28/7ffffff7g11/dfffffdg34",
  "/7dg40/eeffff3g17/8effffbffffbffffffeeffff6ffffff7ffff5ffff36g11/8efffb9g328/bfeg11/ef",
  "bfffefff7fffffff6f3fffffffbfffbfffeg15/bfffff3g11/7fffbfffffffffefffbfffbfffeg11/dfbff",
  "fcg13/1g11/9fffcfffff7g37/9fffefffffeg22/dfffffbfffffeg29/aefdfffffffffdfffffff9ffefff",
  "ffbg11/9g17/eefffffeg13/bg11/bfffefffffff7ff6g14/7ff7ffbffbffffffffbffbfffffbg122/dfff",
  "ffbfffeg11/6g11/eg11/7fff3fefffffffff7f5f7f7fdf1f7fcg11/efffbg111/9g35/3g25/3g15/7f7ff",
  "fffffff9g38/dfffff3g16/bg18/3ffffbag10/7fffff3ffffffbg10/bdffdffdffffffffdg32/dffdg11/",
  "7f7ffffffdffff7fffffffff5f7ffffffdffdffdfffffff"]

/-- Packed bitset 84 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask84 : Nat := sunMask% [
  "g243/7g24/eg77/ccg11/6g46/7g17/eg42/7g23/7g15/7f7g47/eg10/3g17/eeg11/7g10/bg23/bfffffe",
  "eg131/cfffffeg11/eg11/cfffffeg35/efdg15/efdffdg17/ddffff7g23/effffff7g10/4g18/dffff9g4",
  "1/7g41/6ffffff7g22/effffffffdffdg14/dg26/dg44/dg146/eeg10/eg14/bffbg180/dfffffdg11/eg1",
  "1/eg59/eg28/7ffffff7g94/eeffff3g18/effffbg17/6g16/7g12/aeg347/efffffefff7fffffffffbg11",
  "/bfffeg21/7g15/bfffffffffeg23/dfbfffcg25/bfffefffff7g37/bfffefffffeg94/bg30/efffffeg25",
  "/bg29/7ff7g17/bg128/dfffffbg15/7g23/7g15/7f7fff7fff7f7fdg127/9g35/3g41/7f7fffffffff9g4",
  "4/3g52/7g12/bg59/dg23/dffff7g11/7ffffffdffdg10/"]

/-- Packed bitset 85 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask85 : Nat := sunMask% [
  "g111/bdg40/bdffbfffffffbg53/bg41/bg151/dg75/bfffffbg11/bg138/bg239/ddg46/dg23/dg125/dg",
  "41/dg22/bg17/bg237/dg17/dg17/dg225/dfffffdg35/dg46/bg17/bfffffbffffbg24/dffffbg18/dg45",
  "2/bfffdg13/9g15/dg121/dg26/bg50/bg11/bg179/dfffffbg43/bg13/dfffffdfdfffdg256/dg83/dg10",
  "9/"]

/-- Packed bitset 86 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask86 : Nat := sunMask% [
  "g219/bg23/7g17/bffffffeg60/eg16/eg12/6g46/ddffff6cg75/bf7g15/3f7g35/eg11/effffeeffff7g",
  "17/eeg11/7g34/bg230/dg21/dffff7g30/7g10/2g65/7g41/6ffffff7g10/eg20/dffdg14/dg26/dg44/d",
  "g128/eg17/eeg25/bffbg56/dg17/dg17/5g47/5g39/cfffffdg11/eg11/efffffdg82/7ffffff7g52/7g4",
  "1/eeffff3g17/aeffffbffffbg12/6ffffff7fffffffffbg347/bfeg11/efbfffffff7fffffff6fbffffff",
  "fbfffbg19/bfffff3g33/bfffeg11/dfbfffcg29/dfffff7g133/9ffffffffbg30/efffffeg13/bg11/bg2",
  "9/7fffffbffbg140/dfffffbfffeg11/7g11/eg11/7g15/7f5f7f7fff1f7fcg256/dfffff3g41/ag16/3ff",
  "ffffbg88/7fffffffff7f7g20/"]

/-- Packed bitset 87 in the quad geo3r01pos x certificate. -/
noncomputable def certificateQuadGeo3R01PosXMask87 : Nat := sunMask% [
  "g111/bdg40/bdg10/bf7g10/7ffffff7fff7g29/bg41/bffffffeg77/ccg11/eg46/7g82/bf7g15/3f7g47",
  "/effffeeffff7g17/eeg11/7g34/bg230/dffdg23/7g23/effffff7g10/4g14/bfffdffffdg41/7g41/6ff",
  "ffff7g34/dg22/7g18/dg22/bfffff7g11/3g17/bg132/eg26/bffbg180/dfffffdg11/eg11/eg88/7ffff",
  "ff7g11/dg82/efffff3g17/afffffbg17/6g16/3g17/bbg342/efffffffff7fffffffeg17/eg21/7g11/7g",
  "39/bfffcg29/efffff7g47/eg67/dg26/bg30/efffffeg13/bg11/bg35/bg143/dfffffbg15/7g23/7g15/",
  "7f5f7f7fdf3f7fdg15/bg111/9g35/3g41/7f7fffffffff9g44/3g52/7fffffbg17/bfffdg85/7g20/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R01PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R01PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R01PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R01PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R01PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R01PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R01PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R01PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R01PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R01PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R01PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R01PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R01PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R01PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R01PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R01PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R01PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R01PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R01PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R01PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R01PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R01PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R01PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R01PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R01PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R01PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R01PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R01PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R01PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R01PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R01PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R01PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R01PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R01PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R01PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R01PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R01PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R01PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R01PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R01PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R01PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R01PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R01PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R01PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R01PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R01PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R01PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R01PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R01PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R01PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R01PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R01PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R01PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R01PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R01PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R01PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R01PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R01PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R01PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R01PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R01PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R01PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R01PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R01PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R01PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R01PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R01PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R01PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R01PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R01PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R01PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R01PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R01PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R01PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R01PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R01PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R01PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R01PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R01PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R01PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R01PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R01PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R01PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R01PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R01PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R01PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R01PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R01PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [8129, 20147, 25461, 198459, 47167, 32269, 70039, 115781, 35518, 198464, 180, 25526, 20264,
    74582, 92310, 70100, 70199, 198486, 309, 59076, 28833, 198499, 20414, 47116, 189177, 51815,
    95838, 198524, 189000, 79830, 74608, 51666, 59039, 28493, 503, 50805, 36379, 198537, 25601,
    51951, 32286, 20604, 198544, 198562, 50784, 82846, 198590, 82891, 121665, 70546, 198592, 8725,
    39395, 150880, 33524, 20791, 184438, 8837, 198620, 70354, 110272, 48722, 28885, 52872, 151787,
    1654, 168283, 25641, 151131, 71209, 77128, 76854, 1158, 70933, 59716, 52727, 82452, 70950,
    198628, 21110, 103078, 85620, 930, 1088, 33199, 198653, 198656, 1374, 198685, 35902, 171950,
    9124, 21295, 151084, 3116, 1670, 85538, 79683, 128988, 129693, 198695, 39665, 52372, 9669,
    198707, 118214, 1127, 70901, 70927, 145545, 84877, 39563, 104487, 28757, 28804, 180806,
    154586, 95192, 100308, 198730, 198737, 198767, 27670, 145642, 198776, 9060, 80291, 75937,
    9925, 198793, 70647, 48427, 92405, 121687, 50925, 70703, 50887, 80263, 28677, 82917, 198815,
    9149, 124027, 198825, 198847, 180429, 49606, 10648, 156459, 168148, 75147, 198857, 72406,
    198873, 1963, 124213, 198888, 137218, 144593, 40410, 61230, 154852, 198911, 82476, 198916,
    107600, 31991, 198940, 198949, 191182, 198974, 198978, 91540, 2188, 163382, 47456, 152137,
    199003, 152153, 123643, 48840, 124634, 168863, 199021, 129337, 124235, 199025, 109439, 143065,
    71813, 110584, 26180, 38958, 27765, 23036, 29537, 53467, 199047, 10120, 145788, 61067, 23050,
    199070, 30143, 184460, 48862, 193331, 199084, 37548, 80938, 3974, 141411, 175677, 199097,
    199105, 40798, 97374, 32532, 199128, 107715, 37659, 124513, 63481, 104937, 76075, 63723,
    199138, 124012, 124253, 72570, 10347, 52968, 199165, 3369, 2241, 76245, 74948, 136100, 199171,
    199195, 199201, 199219, 39001, 192809, 124091, 146987, 31855, 111455, 124664, 199245, 83181,
    3850, 144120, 199252, 40274, 87257, 79994, 199270, 77592, 80973, 107676, 62339, 189070, 50228,
    199286, 35346, 199296, 4970, 163942, 49002, 40848, 131723, 116664, 146404, 197105, 137964,
    4298, 155295, 199326, 102148, 199340, 12470, 199352, 61746, 158111, 72997, 22039, 147669,
    34374, 111943, 112566, 199369, 169648, 116705, 72347, 199385, 112680, 199399, 79755, 199416,
    199433, 22130, 199448, 199464, 196373, 131237, 71402, 40506, 2379, 54519, 83555, 130416,
    199484, 199491, 111371, 78031, 82506, 29674, 111400, 103137, 22568, 104722, 163587, 142712,
    199512, 199520, 199538, 199565, 131492, 86015, 112179, 104748, 105024, 72030, 169313, 54861,
    13214, 117089, 199569, 185198, 41305, 119201, 199588, 78052, 199610, 2608, 119069, 3738,
    199618, 3744, 163679, 75506, 29806, 199644, 75523, 72753, 163914, 138662, 53871, 199654,
    119229, 55057, 40626, 53976, 111036, 118356, 32968, 151611, 2812, 131946, 62482, 72832, 13956,
    4986, 163982, 138441, 86613, 199673, 158114, 199682, 199701, 199724, 93258, 188522, 87080,
    199734, 199756, 62891, 123479, 63596, 199771, 37140, 87172, 116742, 77794, 83972, 110498,
    28976, 199791, 119154, 172400, 141528, 199794, 11985, 199812, 199836, 36961, 117040, 41293,
    199854, 3622, 158272, 199859, 3798, 63214, 55091, 33960, 83946, 199881, 142324, 64213, 199889,
    97844, 158920, 199916, 199933, 14154, 199939, 199955, 199979, 199985, 200004, 200025, 200045,
    105638, 200051, 200065, 200081, 93926, 200103, 41866, 167403, 200127, 175988, 200141, 169734,
    200154, 200162, 200191, 200205]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [14376, 98143, 188989, 142597, 200223, 98155, 200234, 200243, 132360, 14479, 200260, 14553,
    42086, 191585, 64773, 78380, 200272, 176129, 64876, 200289, 200306, 200333, 200337, 200364,
    197708, 200379, 144363, 176228, 194579, 65114, 189774, 200391, 200402, 148003, 200430, 108227,
    200435, 65326, 188592, 193391, 200457, 200478, 200490, 159697, 65447, 200501, 132760, 73333,
    200513, 148209, 200540, 200546, 200566, 24040, 200585, 106360, 200601, 200613, 200628, 185441,
    200644, 98794, 200663, 200677, 200696, 186591, 5831, 159946, 200706, 200731, 191875, 109715,
    31035, 31050, 191911, 200736, 176584, 200762, 200774, 200787, 106539, 200808, 106565, 42678,
    200819, 200836, 200849, 170219, 200878, 130052, 200891, 43220, 200898, 200913, 200931, 200956,
    200970, 140175, 200976, 201000, 201009, 66657, 15780, 201033, 141992, 186985, 201049, 50434,
    201065, 126005, 193030, 43433, 201076, 201097, 113317, 201107, 187052, 201126, 201147, 201164,
    34663, 201168, 201187, 201210, 15979, 201218, 43577, 201232, 128558, 201261, 201276, 201294,
    197153, 177279, 120971, 201303, 164660, 201325, 88756, 201331, 201344, 201375, 201385, 133758,
    201397, 201409, 67214, 88820, 201439, 179725, 126263, 32647, 128591, 201442, 201469, 201477,
    28174, 84464, 197313, 113606, 67333, 67395, 128631, 174429, 201493, 201505, 201528, 201550,
    201565, 57130, 34719, 201573, 201594, 201612, 57505, 201623, 114242, 201636, 201657, 44094,
    201669, 165602, 57597, 201691, 201698, 201724, 201736, 126873, 44256, 134425, 201754, 44348,
    126959, 201773, 198322, 201791, 165655, 201802, 44408, 201821, 201826, 201847, 201867, 7820,
    198342, 201887, 201895, 149483, 201909, 17272, 201930, 201946, 201959, 161727, 201968, 187783,
    130249, 17409, 201996, 202004, 127095, 202018, 68367, 202039, 153635, 114833, 174533, 202060,
    202067, 202090, 202111, 143726, 202112, 179907, 7933, 202137, 202153, 202170, 50625, 202178,
    117869, 141100, 202199, 202211, 202236, 157389, 114966, 156095, 114991, 115014, 202245,
    202267, 202282, 106604, 202290, 202305, 202324, 202339, 18035, 202355, 202382, 68742, 202384,
    202400, 58307, 202422, 202445, 202454, 178065, 202472, 58368, 202480, 92211, 188077, 202497,
    202516, 202530, 202556, 202564, 18658, 171537, 202591, 202597, 196042, 202608, 202638, 202642,
    202656, 24852, 202673, 127651, 202688, 202707, 202735, 202742, 202759, 202776, 181470, 202791,
    202812, 108416, 49748, 202830, 69343, 45230, 202838, 19181, 202862, 202872, 202889, 202909,
    107121, 47558, 202912, 202938, 202948, 202966, 202983, 150307, 76628, 190428, 128928, 107244,
    203002, 203022, 107328, 203030, 203053, 150568, 58662, 162921, 74452, 115677, 45494, 19870,
    203070, 203074, 203096, 171778, 150756, 118143, 203116]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 20088, 27249, 58931, 25252, 74550, 49892, 49430, 25273, 203126, 27240, 39177, 27323, 47954,
    109792, 203151, 118157, 28398, 203152, 154535, 154021, 92703, 203177, 79173, 20315, 47614,
    203184, 25374, 115820, 196962, 8704, 190978, 138156, 192651, 184393, 8481, 399, 272, 25490,
    144413, 76827, 585, 691, 203213, 8291, 51606, 45684, 75866, 59064, 28465, 203219, 70076,
    130974, 145563, 1493, 47138, 70528, 59859, 26097, 203244, 119838, 27443, 51745, 100220, 32878,
    79211, 45929, 96207, 1181, 156826, 100617, 52772, 74743, 194178, 84908, 8574, 102336, 203249,
    102901, 27555, 22151, 52912, 131122, 116811, 28613, 9720, 9562, 154650, 9410, 145304, 203274,
    131064, 203280, 1242, 131080, 59835, 9317, 49974, 91321, 20980, 9003, 120638, 21432, 203302,
    76884, 85473, 81923, 27610, 131416, 96759, 203317, 203336, 96255, 9226, 70893, 93363, 165706,
    110001, 1545, 203357, 59576, 144189, 110307, 203371, 76131, 141231, 1681, 100600, 116362,
    25862, 9188, 39819, 203379, 82281, 203393, 104525, 129615, 84849, 203411, 77421, 60543,
    131297, 203435, 135407, 33699, 135408, 11104, 3443, 51357, 75361, 10469, 2434, 3554, 103421,
    152276, 168431, 139014, 14008, 203445, 156488, 203456, 86111, 97658, 12838, 29979, 73060,
    141709, 203480, 11644, 75912, 51770, 46198, 27694, 110368, 71693, 71220, 92492, 203500,
    116079, 188947, 82897, 203510, 1940, 168372, 102039, 22966, 166613, 190609, 60895, 40033,
    79701, 53306, 203529, 193469, 85785, 151440, 203544, 123940, 146795, 50067, 11719, 203555,
    165511, 203578, 61974, 10137, 142900, 34023, 146129, 129861, 40159, 61115, 168990, 23142,
    181732, 116201, 163531, 128437, 53990, 48669, 203593, 203609, 185819, 203627, 22662, 107943,
    72852, 107967, 158409, 111147, 5049, 152473, 185412, 175802, 121797, 21624, 203638, 112495,
    102164, 203654, 104901, 4491, 11572, 179206, 63608, 56049, 4586, 63989, 203672, 81336, 203686,
    23818, 203700, 14930, 155532, 203724, 203736, 203753, 84268, 15216, 176620, 203770, 203787,
    137971, 203806, 203810, 203839, 203851, 51112, 203861, 203882, 203891, 187112, 133679, 203911,
    203921, 173064, 134321, 203946, 203962, 153415, 114408, 203969, 17180, 203984, 17213, 204005,
    149869, 204021, 161907, 204042, 99822, 150209, 204055, 104051, 204066, 180239, 115625, 115660,
    204081, 135280]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [69881, 51547, 47593, 25399, 76676, 204106, 109900, 31822, 8098, 28288, 59198, 51840, 145242,
    35880, 35919, 95805, 93082, 52264, 48539, 71007, 204121, 70589, 168832, 120356, 1378, 38774,
    35941, 21158, 52519, 95268, 204129, 52671, 9910, 74760, 192749, 204149, 48623, 1767, 13005,
    204175, 94655, 204189, 108852, 100582, 204207, 61853, 204209, 204237, 204243, 101199, 204257,
    187923]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47, 204273, 69909, 32215, 35160, 35562, 51783, 204293, 141190, 26312, 192627, 183649, 100436,
    9734, 3137, 74883, 83504, 151474, 55974, 204318, 185804, 204330, 179322, 78212, 77676, 168414,
    204344, 123256, 204361, 65013, 182460, 47531, 204375, 159650, 204386, 204412]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [47, 51547, 32215, 204106, 8098, 28288, 45773, 51840, 35919, 35880, 184037, 100436, 35164,
    48333, 95805, 909, 52264, 85120, 95268, 28587, 28873, 46284, 1767, 120403, 3434, 172267,
    37214, 174909, 50219, 94655, 100582, 55974, 204318, 23536, 204361, 204243, 101199, 194967,
    204421, 177907, 177953]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [204273, 69881, 69909, 76676, 28288, 8098, 104131, 59198, 95805, 145242, 82231, 9734, 35566,
    145167, 35919, 48095, 93082, 70450, 21158, 52821, 22181, 204446, 204149, 198033, 204456,
    204473, 77964, 53375, 34057, 204189, 108852, 78212, 77676, 158674, 47531, 204209, 204237,
    204481, 204499, 153433, 204523]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 204273, 27249, 58931, 25252, 74550, 25796, 51686, 79173, 20315, 47954, 109792, 51642,
    35528, 192627, 183649, 51606, 45684, 47138, 70528, 141190, 26312, 192651, 59098, 184393, 8376,
    28469, 36397, 203223, 33551, 47184, 204530, 198424, 85290, 190978, 204546, 138156, 560,
    144413, 691, 1526, 70772, 204575, 123857, 204577, 204607, 192708, 204618, 9720, 203302, 80526,
    9562, 76884, 80476, 116114, 116080, 39819, 82281, 110159, 130398, 33997, 204624, 21319, 74841,
    165706, 59576, 100436, 9734, 59946, 47636, 1332, 59610, 20997, 811, 204653, 32403, 39875,
    9837, 1418, 47291, 59768, 48057, 110368, 92482, 156668, 178958, 131031, 52565, 3137, 74883,
    22238, 185760, 204667, 157641, 10634, 100552, 204686, 91580, 13098, 35716, 204696, 183756,
    185804, 34330, 168414, 138766, 120364, 38782, 102901, 22151, 71085, 8991, 144189, 141231,
    122322, 168828, 91400, 26432, 71770, 71250, 21731, 131165, 151167, 147439, 29473, 204717,
    204732, 61319, 138245, 204750, 204766, 53660, 173979, 146280, 116201, 46121, 146314, 163531,
    13072, 100774, 32857, 23350, 36951, 23365, 163421, 204774, 97021, 23409, 62130, 204789,
    204804, 2565, 97198, 175652, 204823, 2599, 13839, 204847, 204851, 185888, 13863, 172532,
    53939, 13323, 80922, 166106, 83719, 163695, 204872, 204891, 54093, 179322, 204897, 79449,
    204920, 23576, 141637, 97437, 82042, 204344, 204933, 204959, 142521, 204967, 204990, 204998,
    93597, 29504, 205017, 135407, 193469, 54317, 53375, 146795, 205027, 50988, 61380, 205042,
    11167, 51357, 174909, 10137, 53547, 40159, 40207, 155233, 94655, 204189, 26213, 54551, 205057,
    137002, 205084, 163451, 97057, 169391, 30351, 123193, 86516, 37038, 128437, 203595, 205103,
    189960, 108953, 80745, 22636, 152276, 138692, 107943, 158409, 186081, 138987, 194347, 205114,
    23614, 12502, 139014, 205133, 132184, 205136, 205160, 205180, 205194, 205203, 105830, 179374,
    205222, 205234, 64548, 81336, 205253, 147784, 64894, 147837, 205276, 98224, 159443, 65013,
    23818, 137499, 205290, 139503, 205308, 205326, 139596, 205329, 204375, 205351, 205368, 172928,
    31077, 205390, 73546, 205407, 137573, 88309, 133429, 130790, 205409, 43281, 205439, 66629,
    6504, 6536, 6568, 6577, 205454, 205462, 24309, 203851, 205479, 187058, 205490, 205518, 205531,
    78704, 205545, 76502, 205553, 140772, 205579, 57387, 205589, 205600, 205616, 7627, 84584,
    205647, 205651, 205665, 205691, 32182, 167688, 68112, 205707, 205722, 205734, 44447, 204005,
    175097, 205755, 44966, 205768]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 20088, 25273, 35164, 35566, 82231, 184037, 203151, 118157, 51783, 204293, 39177, 27323,
    36638, 25452, 8907, 85145, 100220, 32878, 203249, 27555, 75866, 59064, 76827, 585, 79211,
    45929, 154650, 131064, 204330, 123256, 59835, 9317, 70076, 130974, 49974, 46198, 20980, 71220,
    110305, 1683, 156826, 52772, 188947, 82897, 9410, 203274, 203280, 131080, 102039, 166613,
    181905, 205779, 203435, 135408, 10469, 2434, 22444, 111258, 46094, 108840, 108852, 100582,
    167342, 48151, 55164, 55974, 107859, 185819, 123246, 2828, 205797, 78212, 205809, 5049,
    182460, 159650, 203839, 17213, 205837, 178337, 205843, 205871]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39177, 27323, 35164, 35566, 58946, 20160, 20223, 27277, 82231, 184037, 31681, 142195, 51783,
    204293, 51711, 25549, 8350, 28428, 70125, 403, 32445, 20495, 28661, 173655, 28314, 138008,
    94355, 20177, 75866, 59064, 118191, 25821, 60064, 181726, 91165, 109887, 8914, 142816, 181820,
    102322, 205874, 166080, 131021, 9587, 31830, 205892, 194214, 52452, 9890, 39724, 102039,
    166613, 41631, 205917, 146338, 205920, 180602, 48404, 79211, 45929, 100338, 163264, 71101,
    145471, 3158, 138484, 50938, 205944, 3388, 63086, 71461, 100523, 205965, 80655, 95873, 178931,
    49970, 20976, 1480, 21274, 204134, 120638, 52664, 21424, 36584, 33622, 205978, 33684, 181590,
    205992, 1700, 141446, 206015, 137206, 185073, 190564, 206021, 151981, 203435, 196397, 206040,
    206055, 29263, 10469, 206079, 206090, 11848, 120538, 11951, 91604, 206097, 206118, 206141,
    206154, 206175, 111096, 206181, 139216, 139251, 206203, 206222, 206237, 206241, 206267,
    206287, 206293, 188203, 206309]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 20088, 35106, 25273, 184037, 27323, 35164, 204293, 109827, 20160, 58946, 20495, 138008,
    20177, 100220, 25452, 28428, 206325, 165499, 203274, 25549, 75866, 45929, 203249, 91320,
    28873, 31830, 203280, 9317, 206347, 27694, 45783, 9410, 206361, 3388, 71461, 80655, 167342,
    101808, 206378, 111088, 96255, 59835, 96207, 52912, 71693, 20980, 71220, 1480, 110305, 156826,
    25862, 21424, 28613, 82897, 181590, 102039, 60521, 190609, 203435, 206393, 38967, 206409,
    3434, 2278, 131327, 10469, 61989, 63086, 110931, 23158, 108840, 54680, 100582, 55164, 206154,
    55974, 206421, 102432, 22662, 206432, 206175, 203686, 14682, 191031, 206462, 206469, 206484,
    205843]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26, 20088, 38700, 25273, 82231, 39177, 35566, 51783, 35201, 58946, 20160, 32445, 28314, 94355,
    32878, 36638, 8350, 76695, 102825, 131080, 51711, 59064, 79211, 27555, 9002, 22183, 9410,
    205892, 59835, 141257, 203500, 206501, 203280, 59851, 63086, 100523, 205965, 206146, 12402,
    2828, 130808, 9317, 70893, 49974, 46198, 1181, 131122, 116079, 21274, 1683, 100600, 120638,
    116811, 52772, 188947, 205992, 61899, 166613, 60895, 26475, 204456, 131188, 203435, 1809,
    3388, 38967, 206519, 10469, 61989, 46305, 111258, 172292, 108852, 108618, 206530, 206141,
    123246, 111096, 78212, 108871, 185938, 185412, 203700, 23912, 155642, 44124, 114439, 17305,
    205837]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [47, 26, 20088, 69909, 49892, 58931, 27249, 74550, 25273, 35164, 79173, 206546, 203152, 184037,
    109792, 115820, 27323, 204106, 183649, 26312, 8376, 47138, 385, 25374, 28469, 25490, 130974,
    100220, 35206, 70076, 203151, 153968, 45773, 204293, 144413, 33551, 138156, 102336, 45684,
    25452, 156826, 131080, 203223, 206560, 96207, 183666, 9720, 909, 203280, 204577, 21336,
    100436, 82281, 76884, 131064, 21199, 59835, 102901, 27555, 166497, 110305, 45783, 188947,
    21319, 192651, 75866, 1378, 93363, 49970, 165499, 28873, 120630, 28613, 193252, 111550,
    152276, 52685, 9317, 48504, 144189, 95268, 21424, 21095, 147439, 205779, 37214, 131327,
    151472, 23090, 204750, 50219, 46121, 146314, 179322, 22662, 206585, 5020, 185412, 77364,
    96255, 45929, 22149, 26055, 59768, 1545, 27694, 28587, 25862, 206592, 190609, 206614, 1767,
    61380, 174909, 206630, 10469, 129861, 61989, 138245, 94655, 22404, 100582, 192849, 2694,
    167342, 55974, 80922, 54037, 107859, 12304, 204872, 103421, 138692, 107967, 206644, 206658,
    204933, 206678, 206694, 56049, 152686, 146696, 37860, 11644, 184094, 70893, 109958, 205874,
    71693, 20980, 71220, 9003, 59576, 1181, 203371, 204618, 131122, 151797, 206707, 46284, 203518,
    203411, 102039, 71770, 10293, 185713, 151408, 141357, 204990, 131297, 79701, 53306, 203435,
    135407, 50055, 206720, 206739, 116408, 11104, 2169, 188292, 3434, 3443, 206760, 206779,
    142900, 129850, 188310, 40159, 168990, 40207, 23142, 206799, 10634, 108840, 54680, 116201,
    163531, 144682, 40258, 55164, 49623, 206421, 203593, 185804, 146360, 185819, 203627, 138672,
    107702, 2828, 34330, 35271, 79449, 141637, 5049, 12502, 4469, 4491, 206815, 175829, 41814,
    56066, 14483, 204361, 203686, 98224, 206819, 206842, 23818, 42257, 139503, 205326, 205329,
    204375, 159650, 206850, 65977, 176620, 203770, 88137, 130790, 43281, 137979, 206877, 203851,
    6653, 143971, 205600, 161613, 34757, 134348, 17035, 206484, 206891, 7641, 206909, 206915,
    204005, 206929, 149869, 57978, 114948, 17820, 8059, 206954, 205837, 106901, 205768, 205843,
    162766, 205871, 49385, 25045, 180239, 108551, 206975, 100206]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [51547, 32215, 25252, 203184, 47954, 154533, 69980, 196962, 206991, 85101, 118157, 51840, 28288,
    203177, 184393, 299, 20477, 85120, 36488, 100617, 52772, 39819, 26097, 194178, 51745, 51770,
    32878, 20392, 29979, 73060, 203480, 48333, 27443, 203249, 116313, 70793, 52912, 1493, 74743,
    9188, 203377, 110021, 59777, 4846, 207005, 61400, 122407, 172271, 51357, 61974, 141595,
    203609, 23536, 207015, 203672, 37841, 203317, 15216, 204243, 203787, 207032, 203810, 207043,
    203839, 207070, 207076, 135280]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [204273, 51547, 25252, 47954, 154533, 206991, 58946, 184393, 36397, 109827, 20177, 138008,
    20477, 560, 116080, 59098, 28428, 165706, 203377, 80526, 123857, 178958, 141595, 585, 47325,
    203249, 192708, 110368, 1480, 36488, 207101, 207005, 204732, 3388, 206409, 172271, 2278, 1848,
    10137, 101808, 13323, 22636, 206378, 64894, 205276, 65013, 126833]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [51547, 32215, 207111, 203184, 20177, 166038, 154533, 69980, 20477, 109827, 85101, 118157,
    206991, 58946, 27360, 299, 109856, 141191, 28288, 8306, 51745, 32348, 173774, 203377, 26097,
    207130, 27443, 123857, 207148, 22636, 61813, 48333, 20392, 203249, 70793, 192708, 36488,
    110021, 207165, 168923, 207180, 207198, 207005, 157650, 207015, 207211, 164025, 37841, 118394,
    65013, 182459, 207228, 207237, 207261, 207043, 134675, 207274]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [204273, 27240, 25252, 47954, 118157, 20315, 39177, 154535, 36638, 8704, 196962, 691, 184393,
    59064, 36397, 560, 59098, 100617, 9562, 116080, 192627, 51745, 32878, 70528, 165706, 122322,
    74743, 39819, 203302, 123857, 27443, 75912, 585, 203336, 9226, 203249, 192708, 110368, 141231,
    52772, 9734, 26432, 135408, 10137, 13323, 83719, 203609, 158409, 204920, 194347, 26942,
    203839, 205589, 207284]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [204273, 26, 20088, 32215, 49430, 27249, 58931, 25252, 25273, 35566, 59200, 20315, 28398, 82231,
    47964, 25374, 39177, 76676, 192627, 141190, 59098, 70528, 8495, 115820, 203223, 272, 70076,
    32878, 109828, 130974, 118157, 70174, 104131, 51783, 691, 36397, 190978, 8574, 51606, 36638,
    52772, 203274, 28469, 185042, 1181, 207308, 9562, 48095, 204575, 9410, 104602, 39819, 203302,
    9734, 154650, 207313, 9317, 203249, 22151, 1427, 1683, 206501, 82897, 74841, 184393, 59064,
    168832, 203357, 102825, 20976, 116811, 22183, 21432, 79926, 207340, 139014, 145665, 59835,
    26054, 21158, 141231, 120638, 21493, 131165, 181905, 77964, 1809, 83506, 135360, 204732,
    34057, 173979, 146280, 77575, 40642, 22662, 204344, 185412, 1014, 70893, 79211, 102903, 1418,
    48505, 203371, 203500, 100600, 52821, 146722, 60895, 204149, 10308, 204998, 203435, 53375,
    207348, 11719, 38967, 61319, 204189, 48822, 108852, 48669, 191274, 62352, 204891, 40819,
    40292, 2828, 78212, 83239, 204920, 72914, 205809, 82042, 168431, 12502, 23624, 154168, 112495,
    158140, 41018, 203470, 132006, 48556, 96255, 70868, 166080, 49974, 91321, 46198, 165706,
    96207, 1545, 192708, 52912, 116079, 154373, 207361, 204446, 1948, 84849, 91400, 168455,
    166613, 138513, 155122, 37195, 120662, 204456, 131297, 11018, 53306, 36217, 193469, 151440,
    54317, 91432, 207384, 169535, 50988, 3443, 165511, 51357, 61093, 142900, 10469, 207394,
    207409, 3554, 53578, 181732, 26669, 111258, 100552, 116201, 108618, 163531, 167342, 204696,
    97321, 13323, 83719, 185819, 138692, 62456, 123246, 135468, 62537, 108871, 158409, 168414,
    102114, 207434, 5049, 152473, 30548, 97473, 121797, 169643, 207448, 207468, 168891, 207485,
    81336, 147837, 205276, 159443, 65013, 182460, 207501, 47531, 106168, 207505, 203700, 139596,
    14944, 155532, 207531, 179547, 203736, 207543, 125957, 144851, 43373, 203851, 187058, 207559,
    207577, 148719, 155614, 155642, 153251, 133679, 43752, 207590, 149022, 173129, 84584, 205651,
    68131, 203977, 126979, 195741, 204005, 44966, 205837, 127719, 207611, 109312, 178337, 207620,
    205843, 207643, 150209, 207660, 207669, 207681]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [69881, 69909, 74550, 47614, 109792, 154021, 184050, 8704, 36401, 85103, 203151, 59198, 8098,
    92703, 192651, 27433, 75903, 70450, 156826, 84838, 74743, 82281, 59859, 84908, 27443, 75912,
    100220, 207702, 203445, 156488, 97658, 145167, 51745, 71067, 27555, 207723, 131122, 145563,
    100617, 116362, 203393, 118619, 70515, 75228, 51194, 204477, 2053, 135407, 123940, 182271,
    145033, 111147, 158674, 72985, 203654, 96759, 207731, 204209, 203724, 203753, 207750, 203984,
    17185, 17213, 207772, 207786, 204066]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 69881, 74550, 109792, 154023, 36401, 20160, 192651, 33551, 35201, 94355, 28314, 75903,
    204544, 116114, 8350, 8376, 59576, 203395, 80476, 156668, 204607, 145033, 76827, 21679, 27555,
    92482, 204618, 21274, 84838, 26475, 204477, 131188, 146795, 110886, 32847, 182271, 204750,
    63086, 12402, 79449, 23614, 130808, 205308, 205326, 204375, 140307]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47, 203126, 74550, 109792, 203151, 79173, 27323, 154021, 25452, 196962, 8704, 144413, 192651,
    75866, 33551, 204546, 8376, 74743, 9720, 116114, 183649, 27443, 100220, 47138, 59576, 100617,
    168828, 82281, 76884, 204607, 51745, 51770, 76827, 203336, 9226, 27555, 144189, 92492, 204618,
    156826, 100436, 71250, 146795, 2434, 203593, 80922, 80745, 12348, 79449, 141637, 111147,
    205479, 207798, 17213]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [69881, 69909, 20105, 47614, 94355, 145124, 154021, 184050, 75903, 35201, 85103, 203151, 36401,
    20160, 49486, 27433, 121698, 26313, 8098, 27376, 27441, 193246, 45948, 203393, 59859, 207816,
    51745, 204607, 62466, 23614, 158795, 145153, 207702, 27555, 207723, 204618, 84838, 118619,
    50159, 182009, 207838, 207852, 182271, 96304, 72985, 143493, 112503, 207731, 48712, 204375,
    159653, 148286, 207863, 159825, 43585, 17185, 207876]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [25252, 74550, 20105, 207111, 20223, 27277, 84761, 91, 51588, 38710, 59039, 28493, 51711, 20293,
    25549, 207895, 31681, 59098, 79216, 70195, 75866, 8350, 142195, 8354, 8376, 305, 59064, 28428,
    20414, 47116, 8476, 95138, 79173, 20315, 76676, 204106, 503, 47138, 50805, 70528, 59253,
    70279, 207918, 25420, 118191, 25821, 28661, 173655, 8891, 207929, 151100, 39758, 93397,
    141239, 192708, 204618, 198590, 180602, 198592, 48404, 193974, 48008, 121679, 39405, 59678,
    52044, 120011, 207945, 25958, 70436, 82243, 85569, 39665, 198707, 91320, 165706, 9002, 59576,
    1332, 59610, 144418, 9424, 31911, 1285, 52438, 95714, 26388, 207959, 77824, 52324, 9440,
    85397, 75122, 142854, 80263, 82917, 9124, 1670, 31938, 32908, 196909, 119788, 207970, 10015,
    36584, 205978, 27494, 9492, 20997, 811, 157586, 107520, 168126, 207997, 9616, 180767, 1480,
    21274, 9383, 77029, 9890, 9646, 76809, 39724, 130999, 79856, 27666, 9056, 20922, 138184,
    181590, 205992, 80213, 70507, 50938, 205944, 72494, 72524, 27781, 40135, 163514, 151592, 1123,
    145642, 70897, 198776, 10811, 124136, 91383, 50169, 208010, 1909, 1700, 141446, 93034, 206015,
    199025, 137191, 76180, 185073, 109439, 100484, 4804, 60585, 151894, 91254, 21782, 208019,
    146076, 23020, 208042, 137828, 208049, 129150, 208078, 3528, 198847, 180429, 184336, 61560,
    23202, 60650, 208085, 154999, 208111, 21133, 131143, 155093, 83137, 208121, 72531, 80431,
    41193, 208139, 204998, 71813, 21854, 151949, 199448, 52968, 207101, 130501, 61380, 199047,
    53487, 71372, 71402, 208151, 136102, 32847, 110931, 46305, 122518, 53060, 208162, 23241,
    10780, 36907, 208179, 80660, 97181, 54982, 41423, 78119, 185804, 208207, 208209, 4277, 168414,
    191393, 146457, 11505, 86686, 147293, 96744, 76324, 12712, 208239, 23679, 144710, 208240,
    146678, 26995, 155066, 102352, 168283, 25641, 25682, 137206, 190564, 54317, 3339, 199165,
    199171, 40207, 34037, 208263, 22489, 141530, 163848, 137002, 23409, 208276, 11410, 12020,
    185169, 172464, 72030, 97099, 158243, 3620, 204851, 188339, 199644, 30354, 41366, 86516,
    208289, 122118, 72784, 122614, 92617, 53939, 206154, 118358, 40674, 46340, 46156, 119236,
    111096, 204897, 13956, 208310, 208320, 2870, 130590, 169116, 47693, 12609, 138787, 124986,
    208341, 208360, 13618, 208371, 208399, 139069, 208411, 138870, 208420, 199484, 11951, 123175,
    208438, 208462, 96986, 143617, 208471, 208495, 204789, 185198, 206097, 93141, 208504, 48912,
    208516, 13853, 13863, 208531, 143141, 48948, 206141, 208553, 208564, 208582, 206175, 62555,
    142310, 72225, 120595, 151705, 96693, 40337, 97546, 80032, 208606, 26980, 13569, 145910,
    91722, 55517, 2943, 49111, 83883, 55567, 208612, 87360, 22126, 54175, 103064, 12920, 208628,
    172421, 142697, 137942, 91596, 55891, 48907, 97227, 208644, 158366, 188481, 206530, 206432,
    63501, 41039, 37729, 62851, 3007, 208657, 34426, 97784, 208680, 208690, 142362, 132173,
    158920, 208717, 108086, 208731, 208743, 208755, 175875, 208772, 199985, 93914, 82700, 103603,
    105626, 182372, 175956, 105766, 208796, 142372, 137395, 208805, 208825, 188550, 169734,
    208835, 132328, 208850, 191581, 208868, 208893, 208909, 200223, 30900, 191612, 208922, 208938,
    147769, 182444, 208944, 84098, 167470, 208975, 152819, 208988, 200364, 209000, 209016, 209038,
    209047, 98402, 5629, 106129, 209058, 194076, 5692, 209086, 65312, 209099, 14928, 209115,
    209122, 155501, 14994, 24042, 209136]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [209159, 209178, 209192, 209210, 15063, 155556, 166313, 84270, 209218, 209237, 209257, 209264,
    209295, 46592, 200760, 42648, 139765, 176598, 148472, 209306, 209320, 209333, 194777, 209358,
    34610, 209371, 209380, 209402, 34646, 130646, 209418, 209437, 125783, 192995, 140040, 198231,
    209455, 209461, 209483, 193020, 209498, 56577, 137897, 209505, 209535, 113247, 209544, 15840,
    209556, 43416, 209572, 209597, 209604, 148533, 209629, 209647, 133561, 209656, 209679, 28071,
    209690, 209699, 189446, 143553, 209727, 84442, 209737, 209757, 209773, 209791, 67249, 56833,
    209794, 209812, 38126, 7106, 128631, 209826, 209844, 31224, 113823, 209861, 113841, 209879,
    134037, 123306, 209901, 209913, 113934, 209926, 209947, 78727, 57260, 135674, 209952, 209972,
    209988, 210009, 210022, 210039, 210063, 7533, 210074, 210091, 210109, 119509, 210116, 68039,
    140943, 167679, 210129, 177601, 195718, 210158, 210170, 210182, 119562, 210195, 49261, 210211,
    155939, 171024, 210224, 210246, 189616, 210268, 174533, 210276, 210289, 210312, 210323,
    164989, 17784, 210347, 210367, 142511, 210382, 210395, 90401, 202355, 210415, 210418, 210435,
    101270, 210460, 210465, 210495, 183137, 190334, 202388, 38443, 210506, 58349, 178108, 58453,
    210527, 202497, 210529, 210556, 210574, 180579, 210589, 210595, 210620, 202534, 210628, 58481,
    18552, 180751, 210649, 210661, 210683, 210690, 210707, 162623, 210732, 210743, 210763, 101429,
    19196, 210781, 210786, 19313, 210805, 19409, 99808, 210831, 210847, 45383, 210848, 174668,
    99900, 210877, 178667, 210893, 210900, 210917, 210939, 210944, 210973, 210981, 95629, 210995,
    115660, 119757, 121629, 69646, 102542, 211022, 211029, 211042, 100089, 211071, 91103, 211078,
    211099, 211119, 211127]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [36317, 94128, 47938, 8129, 20147, 58946, 20160, 94355, 20177, 70039, 115781, 75803, 48297,
    198486, 59076, 25776, 211138, 45703, 20249, 36397, 33551, 82257, 59139, 192651, 184393, 32445,
    20495, 189000, 79830, 198424, 85290, 109917, 85311, 70546, 150880, 28454, 29076, 173476,
    168010, 211162, 79588, 20742, 185652, 8808, 25674, 131021, 32403, 9837, 9587, 59236, 25601,
    746, 51951, 211183, 189197, 71693, 116079, 49486, 27360, 1256, 116330, 130398, 204624, 131054,
    94188, 71085, 8977, 211196, 70082, 198634, 21112, 102901, 22149, 145545, 39563, 204766, 53660,
    37316, 173862, 152198, 147016, 120364, 52368, 38782, 118210, 1160, 82458, 211208, 9114, 11096,
    29002, 189331, 91281, 30214, 116292, 23226, 23272, 204696, 146338, 34330, 205920, 198703,
    9677, 1402, 116776, 59716, 70950, 143063, 83473, 10367, 211224, 156923, 53461, 71341, 211235,
    54490, 2393, 211255, 167204, 12213, 80694, 55174, 211267, 211284, 211297, 111924, 165566,
    75252, 211324, 205017, 23028, 155186, 211342, 27798, 124622, 199062, 53547, 40160, 110812,
    96947, 211350, 172414, 13074, 100774, 103137, 185157, 62130, 104748, 167223, 189243, 211361,
    158260, 199840, 97196, 175652, 119059, 185888, 29792, 211383, 103253, 12185, 80922, 183756,
    151611, 30486, 13906, 204920, 138766, 138441, 211396, 72960, 135473, 158124, 111888, 131748,
    146539, 83306, 105419, 199746, 4511, 13704, 169198, 73077, 55670, 211413, 174263, 211427,
    205351, 31077, 211450, 27044, 43220, 133429, 43281, 211465, 6568, 205454, 211478, 43435,
    177080, 205490, 211495, 28174, 155793, 73716, 211519, 211529, 211549, 205531, 205545, 211556,
    211578, 211594, 205616, 211605, 201754, 7627, 205651, 211631, 68112, 211640, 205734, 201909,
    201996, 211651, 211674, 24781, 189663, 211687, 211704, 115207, 99159, 211713, 211733, 211749,
    211770, 173365, 211786, 99468, 90812, 211798, 202742, 69316, 211810, 49374, 19284, 202872,
    19428, 127866, 156635, 211825, 90966, 19696, 211844, 211862, 211877, 156387, 81860, 211890]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [38700, 35106, 51606, 45684, 74608, 51666, 20266, 74580, 70214, 28340, 47954, 109792, 28833,
    198497, 70125, 403, 21493, 21095, 211916, 196349, 28914, 184495, 21319, 74841, 71101, 145471,
    70818, 1584, 198737, 77385, 198765, 85499, 131029, 33622, 52567, 33684, 3974, 199128, 211928,
    30662, 91165, 109887, 205874, 166080, 1526, 70772, 198685, 21295, 9925, 70647, 13005, 124243,
    72570, 203435, 204175, 2241, 74948, 10469, 23142, 184554, 181732, 189928, 199501, 104722,
    54861, 199583, 2608, 53871, 101808, 40274, 203595, 79994, 87271, 40848, 12402, 158409, 116664,
    4229, 86613, 211947, 35741, 102164, 211963, 62891, 118629, 211969, 4586, 4693, 211992, 205390,
    113532, 113685, 212013, 67798, 78704, 212030, 212047, 212055, 202422, 202564]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 204273, 38700, 35106, 69943, 51557, 20714, 59128, 115858, 47120, 51167, 115837, 51622,
    32308, 212079, 85153, 51795, 70129, 51783, 204293, 31753, 141211, 110130, 9765, 116044,
    138199, 8306, 82736, 27376, 118514, 85247, 59521, 131029, 52567, 26475, 206409, 10055, 145381,
    145601, 47411, 212084, 47426, 82953, 1062, 145408, 198685, 207308, 85380, 76027, 116129,
    70818, 21295, 183666, 27718, 48563, 1584, 206029, 11700, 13005, 61924, 212109, 203435, 204175,
    206063, 212118, 116911, 61446, 10469, 152216, 212138, 212150, 54996, 103336, 212164, 212183,
    72186, 72886, 105289, 212195, 56202, 180656, 212221, 212232, 212254, 212267, 212281, 58577,
    212291]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 35106, 45684, 184037, 51606, 51557, 74608, 35164, 20714, 109792, 115837, 135779, 47120,
    28469, 69943, 82736, 198499, 51839, 51795, 70125, 168395, 118514, 141211, 94455, 198765,
    212306, 21095, 27376, 184094, 47426, 71101, 1062, 21295, 52567, 74841, 11700, 206409, 30662,
    8306, 45929, 145601, 52707, 163264, 145408, 85380, 183666, 1584, 33622, 175196, 91540, 110654,
    204175, 206063, 212118, 2241, 61446, 10469, 181965, 53114, 212138, 199501, 101808, 122465,
    13323, 54037, 137268, 4229, 86756, 4693, 205390, 43269, 212329, 6536, 212351, 212360, 135605,
    78704, 57196, 114112, 212254, 202564, 24943, 212291, 19310, 212375]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [204273, 38700, 51606, 82231, 45684, 69943, 51666, 35566, 59128, 47964, 51167, 120305, 115858,
    203223, 51557, 118514, 28833, 25553, 70129, 403, 75881, 82736, 31753, 36505, 198737, 175196,
    21493, 8306, 48556, 212084, 145408, 145471, 198685, 131029, 21319, 26475, 212118, 211928,
    27376, 79211, 47411, 110049, 100338, 47426, 207308, 70818, 27718, 33684, 212306, 206029,
    11700, 13005, 124243, 61924, 203435, 163382, 61500, 152216, 40595, 191256, 199583, 117190,
    87271, 12402, 26879, 79449, 83239, 174938, 211963, 205390, 181790, 212398, 180656, 78704,
    114397, 68011, 212407, 205722, 153578, 212423, 202422, 58577, 212432, 212461, 212469]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [36317, 47, 204273, 8129, 20147, 38700, 35106, 69943, 51557, 58946, 20160, 25357, 58975, 75803,
    48297, 8306, 27376, 28454, 29076, 185585, 212483, 51622, 32308, 20714, 59128, 198615, 70361,
    211162, 79588, 20448, 338, 192651, 82736, 184393, 118514, 9765, 138199, 28815, 180813, 212079,
    85153, 85247, 59521, 31753, 141211, 52089, 116023, 198634, 21112, 85520, 21150, 212502, 36132,
    1402, 116776, 1257, 116331, 49970, 71693, 20976, 85380, 116079, 85345, 70818, 27718, 1584,
    168771, 198695, 9669, 212084, 1062, 52419, 92718, 211208, 212513, 50140, 9112, 26475, 206409,
    37316, 157667, 173862, 152216, 82013, 212136, 118743, 37360, 62126, 12032, 211255, 103234,
    63804, 212533, 12213, 212546, 120364, 59829, 38782, 9323, 1264, 205874, 35250, 166080, 85515,
    145529, 110049, 52707, 47426, 145408, 116129, 70719, 123118, 48563, 39793, 46220, 76796,
    178962, 11700, 110584, 168956, 212118, 10122, 212562, 212578, 189331, 61132, 91281, 30214,
    116292, 211350, 212593, 138571, 36154, 86404, 86420, 191339, 37400, 212615, 158260, 29375,
    54968, 3817, 34282, 212629, 62266, 212646, 83689, 111038, 212183, 80749, 62480, 105289,
    194351, 212195, 212667, 56202, 170281, 198221, 212675, 212696, 212713, 212221, 212725, 212232,
    212743, 212755, 114257, 212778, 212795, 212806, 212267, 212822, 102500, 212839, 202400,
    188043, 183997, 212852, 173348, 212873, 212895, 212281, 173382, 212901, 18658, 69054, 36106,
    90812, 212912, 212932, 49374]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69886, 51548, 51795, 70129, 118593, 59219, 173476, 168010, 135358, 152044, 107542, 96116,
    166191, 152189, 23226, 23272, 91604, 206118, 171255, 68702, 212959, 58317, 212965, 90604,
    212989, 171551]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [12, 69886, 51548, 51805, 70129, 70118, 408, 94455, 36505, 52838, 21252]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [14, 69886, 35164, 35173, 168010, 51795, 70143, 109806, 49931, 70118, 408, 94455, 21252, 135358,
    213006, 213019, 195086, 187074]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [12, 51548, 35566, 115847, 173476, 51805, 70129, 47964, 109785, 70118, 408, 36505, 52838,
    152044, 112112, 213033, 180876, 213040]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [36317, 47, 8129, 20147, 35106, 69943, 51557, 35173, 58946, 20160, 35164, 70039, 185585, 20249,
    8306, 211138, 51795, 198499, 48297, 115837, 74608, 204293, 192651, 47120, 82736, 27360,
    109806, 49931, 118514, 79840, 20714, 51839, 51622, 32308, 338, 70546, 211162, 213059, 168010,
    59219, 94455, 168662, 135779, 59521, 138199, 82200, 59445, 142810, 8808, 20742, 145381,
    198634, 116079, 213076, 28815, 29076, 189197, 52368, 21112, 116799, 9114, 130398, 141211,
    184094, 1402, 22149, 71085, 123118, 21295, 21448, 59139, 198695, 102903, 1256, 71101, 145398,
    82953, 85380, 52419, 211208, 48563, 1584, 206409, 53547, 173862, 23226, 147016, 54010, 145601,
    163264, 47426, 1062, 21252, 145408, 183666, 50140, 213097, 11700, 75252, 135358, 10367,
    213110, 110654, 152044, 212118, 10469, 213133, 29002, 212578, 91281, 30214, 45915, 82013,
    23272, 36912, 172454, 55907, 213006, 12101, 169402, 12213, 146338, 211271, 137268, 62480,
    205920, 105289, 199746, 83348, 51061, 78251, 105444, 12884, 13704, 169198, 54209, 63696,
    30662, 9323, 205874, 35250, 166080, 52707, 85520, 1160, 75071, 52727, 45960, 77931, 146793,
    168956, 21897, 206063, 71317, 27798, 83061, 116911, 61446, 54490, 61132, 85934, 10702, 212138,
    191256, 96968, 100774, 213143, 191339, 104748, 12032, 212615, 54968, 3817, 212629, 206118,
    122465, 111038, 55174, 13323, 36233, 55300, 105228, 213160, 62446, 131707, 204920, 211297,
    63467, 138766, 86756, 122642, 4469, 41521, 62922, 22921, 175838, 22936, 83946, 77794, 4693,
    211413, 213178, 31085, 170281, 180656, 213191, 212329, 211465, 6568, 212351, 73716, 212360,
    213210, 212232, 213224, 212743, 212254, 212755, 202216, 68504, 68574, 213240, 171237, 171255,
    213251, 102500, 58317, 213269, 212965, 202556, 212989, 213287, 183248, 211786, 213309, 213324,
    115605, 118077, 213343, 45574, 183589, 156387]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [184037, 8174, 20177, 36397, 75803, 25322, 45773, 79830, 109917, 321, 82257, 32766, 70125,
    33551, 32737, 213347, 212306, 143023, 198424, 50925, 70948, 198765, 35147, 120364, 71693,
    8991, 20976, 39692, 33622, 131054, 52567, 29252, 59716, 103078, 70719, 1600, 204653, 74841,
    40506, 199193, 40159, 181965, 212593, 53853, 199840, 213369, 101808, 80922, 151611, 122158,
    34330, 4235, 132039, 213378, 205490, 213403, 213411, 211529, 114112, 90233, 58000, 190299,
    34913, 212895, 165270, 202564, 213424, 213454, 211798, 211810, 213467, 58826, 212375]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [14, 69886, 204273, 58975, 408, 25322, 115805, 9765, 35147, 212483, 21136, 92718, 70719, 204653,
    77095, 2393, 211255, 212533, 96602, 72917, 212195, 212725, 57240, 188698, 114112]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [14, 58975, 115805, 36397, 25322, 45773, 154036, 8174, 70125, 32737, 168442, 20177, 115852,
    32766, 198765, 94144, 109856, 39692, 70948, 151981, 130400, 29252, 35147, 165417, 213347,
    25947, 21136, 103078, 70719, 1600, 204653, 213481, 77095, 199193, 80922, 81045, 122158, 4235,
    97701, 213378, 146641, 187074, 161485, 213493, 90233, 190299]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [204273, 58975, 36397, 82257, 198615, 75803, 85153, 110130, 31753, 94145, 85247, 79588, 9765,
    70129, 9669, 116776, 131054, 23028, 11096, 103336, 212483, 120364, 71693, 20976, 21150, 70818,
    70719, 211224, 189331, 157667, 116292, 212593, 118743, 91604, 86404, 211255, 158260, 103253,
    92592, 83689, 212164, 212183, 30486, 96602, 212195, 205490, 212725, 90604, 173348, 212873,
    213507, 211798]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [36317, 204273, 8129, 20147, 38700, 51557, 69943, 115847, 20160, 58946, 35566, 115781, 212483,
    45703, 27376, 25776, 70129, 28833, 75803, 51167, 51666, 51783, 184393, 115858, 118514, 49486,
    47964, 82736, 109785, 102654, 59128, 25553, 51622, 32308, 20448, 150880, 79588, 59517, 173476,
    118593, 36505, 32392, 120305, 85247, 9765, 35146, 70375, 213528, 25674, 185652, 10055, 21112,
    71693, 60394, 180813, 28454, 211183, 118210, 198634, 48477, 211208, 204624, 31753, 48556,
    116776, 102901, 8977, 198685, 46220, 213546, 82257, 9669, 22149, 116330, 145471, 82420, 76027,
    116129, 70818, 27718, 212513, 9112, 26475, 205017, 37316, 152198, 23272, 96584, 47411, 100338,
    212084, 52838, 47426, 145408, 207308, 92718, 151015, 11700, 135358, 203435, 72607, 11096,
    152044, 212118, 27798, 71341, 46036, 61500, 189331, 61132, 157667, 116292, 23226, 30226,
    180777, 112112, 213563, 213576, 211255, 55028, 213585, 117190, 111038, 146338, 212183, 205920,
    211301, 124970, 158124, 97499, 213609, 163738, 197610, 111888, 211928, 83306, 213631, 93790,
    59829, 1264, 205874, 166080, 110049, 70933, 213642, 21150, 82458, 110397, 206029, 77931,
    75252, 61924, 213655, 212109, 211224, 71317, 10139, 213675, 212562, 212578, 36876, 54588,
    152216, 53114, 138571, 36154, 91604, 212615, 213686, 175652, 29792, 212629, 53893, 83689,
    212546, 53961, 80922, 183756, 211267, 175545, 62480, 26879, 211284, 79449, 213707, 191422,
    213722, 213734, 144556, 174938, 152508, 169643, 22815, 173524, 86663, 71574, 168880, 199724,
    211963, 146539, 33960, 56202, 170281, 24262, 180656, 198221, 213754, 213772, 201418, 89332,
    205531, 212743, 212254, 114397, 50601, 212407, 211631, 205734, 211674, 153578, 213784, 171255,
    212959, 202382, 190306, 99129, 213803, 213818, 212965, 213825, 173382, 171551, 213847, 213858,
    69316, 213875, 213903, 213915, 102013, 32196, 19623, 211825]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [82231, 32236, 94355, 33551, 48297, 33416, 104131, 189000, 85311, 213923, 59139, 29088, 403,
    36397, 102383, 47217, 175196, 51453, 85290, 59718, 70703, 198739, 82201, 38782, 71085, 49970,
    39870, 116079, 131029, 33684, 94188, 151974, 70950, 1890, 85620, 39793, 39875, 21319, 199464,
    193469, 3371, 40595, 94579, 172414, 96399, 29375, 63276, 204696, 87273, 12402, 204920, 138441,
    49065, 112652, 174263, 212398, 16139, 213945, 78610, 205616, 44201, 188813, 213955, 183997,
    179940, 202422, 99468, 213973, 213998, 214000, 19284, 214024, 212469]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [12, 51548, 47, 25357, 70118, 33416, 47103, 138199, 82201, 185585, 85520, 50140, 39793, 39875,
    156923, 157797, 118743, 12213, 138968, 12311, 212667, 212398, 214038, 214052, 212221]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47, 25357, 33551, 59139, 70361, 48297, 212079, 116044, 141211, 70307, 211162, 59521, 138199,
    51795, 198695, 1402, 94188, 199062, 29002, 72186, 185585, 38782, 49970, 85520, 116079, 1584,
    39793, 54490, 91281, 30214, 82013, 211350, 86386, 191339, 167223, 29375, 212533, 12213,
    206118, 62266, 138968, 72886, 105289, 211396, 212667, 212221, 205616, 68702, 212806, 214065,
    188043, 19284]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 25357, 47103, 33551, 33416, 104131, 165450, 32236, 403, 102383, 27416, 94355, 35182, 29088,
    198739, 121698, 70306, 39870, 59718, 151974, 29263, 2338, 82201, 33431, 85337, 47217, 85534,
    1890, 85620, 39793, 39875, 3371, 214091, 157797, 63276, 87273, 204920, 4343, 166139, 156815,
    112652, 139795, 214107, 16139, 213945, 213040]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [47, 8129, 35106, 58946, 35164, 20177, 85101, 138008, 32667, 92361, 184037, 70039, 168010,
    74608, 204106, 25796, 109792, 204293, 27292, 70199, 75866, 109827, 305, 26312, 28428, 47116,
    206325, 70214, 214122, 91165, 27360, 45773, 20392, 51951, 206546, 28493, 211138, 35528, 70125,
    79302, 33551, 20495, 59219, 59139, 48443, 82214, 32286, 184438, 189197, 180602, 135779,
    214143, 207929, 213636, 28587, 122341, 123857, 1127, 1285, 103078, 82953, 92482, 26097,
    204653, 32403, 32376, 32908, 196909, 214148, 198765, 214165, 178958, 59768, 54252, 1160,
    21295, 180361, 203303, 193252, 9837, 9616, 184487, 173707, 59946, 181590, 198703, 116079,
    85445, 48591, 28763, 76884, 130398, 168142, 39661, 208111, 35902, 183666, 9720, 163208,
    151131, 60011, 47325, 22149, 205874, 47291, 71085, 71101, 9124, 33622, 74841, 21095, 94501,
    1402, 166497, 52567, 47259, 70647, 92395, 198707, 145381, 163264, 184094, 198634, 49970,
    109958, 48504, 21565, 45929, 1256, 52664, 168828, 102039, 41631, 23226, 80831, 145944, 214191,
    141322, 143048, 10293, 76167, 50938, 137189, 143790, 185713, 185073, 204967, 147439, 77884,
    151877, 22261, 191433, 60999, 213110, 23028, 199165, 3388, 205027, 188292, 63063, 206409,
    3434, 2278, 152070, 53547, 214206, 10215, 124632, 204766, 163514, 61575, 13072, 214216,
    163555, 103151, 104722, 35340, 104748, 172492, 214231, 101808, 146338, 175507, 138672, 81045,
    204891, 4616, 3040, 11629, 83946, 182246, 214253, 214260, 1973, 142521, 173489, 173813, 61237,
    96110, 21599, 151981, 52970, 208042, 50055, 146793, 21897, 214287, 77988, 47752, 206055,
    61380, 37214, 10469, 3528, 199193, 29002, 53558, 107542, 48840, 108840, 10702, 26247, 146991,
    82013, 214300, 23272, 60667, 172348, 11877, 214307, 11951, 13098, 32857, 185157, 143617,
    199836, 199565, 80660, 112179, 54781, 214329, 124664, 116564, 214337, 180951, 199583, 97211,
    199610, 119069, 12141, 34243, 191353, 199084, 111550, 55246, 80922, 55274, 214363, 214379,
    214394, 56001, 107927, 206378, 50289, 211297, 63467, 96645, 147153, 22025, 179166, 4377,
    107993, 179046, 147373, 4448, 83348, 55524, 63976, 146616, 77794, 4693, 3087, 207101, 36847,
    71275, 83046, 3443, 23050, 11167, 40506, 10454, 135968, 47456, 40159, 47480, 104699, 46121,
    35990, 199013, 163531, 53700, 214411, 116513, 26759, 172445, 214418, 205084, 172454, 107776,
    181524, 214439, 116580, 2502, 184574, 97125, 141553, 62183, 206097, 211361, 97181, 12101,
    82624, 184519, 35716, 185888, 158301, 30351, 75523, 12115, 3817, 92592, 206118, 207148,
    142726, 55174, 214453, 147066, 4938, 13323, 138968, 77592, 151611, 214475, 204872, 166784,
    13359, 96554, 179322, 50992, 97374, 208582, 34330, 112382, 79449, 21997, 206585, 138987,
    194347, 138766, 141637, 83275, 55503, 4469, 62891, 14048, 50169, 2169, 76245, 146939, 181965,
    172361, 130416, 94579, 86007, 53853, 41337, 199854, 213369, 86916, 54919, 4881, 206154, 40284,
    214487, 118778, 214505, 206658, 214526, 4384, 61750, 41124, 22875, 214532, 81223, 168202,
    214559, 214566, 214577, 105512, 214592, 97883, 214612, 214628, 205136, 205180, 214649, 214662,
    82061, 214685, 109049, 214700, 105638, 175940, 214706, 137395, 214734, 214736, 200141, 214757,
    132332, 98085, 172702, 75650, 98112, 5258, 206222, 206237, 208909, 125282, 200268, 214782,
    147712, 214797, 214810, 214821, 78380, 214842, 159386, 108117, 200272, 5381, 84098, 167470,
    214858, 214864, 159424, 206842, 200339, 65013, 214880]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [147899, 78423, 214909, 137499, 98465, 214924, 65292, 42350, 143931, 159615, 141894, 164444,
    214932, 166313, 190106, 209233, 214959, 196587, 214971, 190115, 200774, 214981, 214993, 91971,
    215020, 106561, 56122, 88200, 88221, 215034, 24180, 215046, 174261, 200849, 205390, 215069,
    215086, 160356, 215092, 143521, 186916, 215117, 15676, 205409, 120910, 141971, 211465, 215129,
    6536, 200976, 6568, 215141, 66657, 206877, 215154, 191031, 136866, 215172, 215190, 215210,
    176953, 209572, 126005, 193030, 209597, 215226, 140227, 215238, 215251, 43454, 126031, 153100,
    209610, 177141, 215264, 215285, 209639, 215301, 206469, 215327, 66872, 201226, 34681, 160813,
    28129, 212013, 38150, 133874, 215329, 215351, 136487, 182737, 170775, 187333, 215368, 215389,
    215400, 215409, 113862, 161192, 123306, 170877, 215438, 215446, 215462, 205545, 67855, 114112,
    215472, 215501, 209952, 44008, 205579, 215509, 215535, 135694, 211594, 142654, 215541, 161613,
    203944, 126833, 215561, 138101, 189082, 215572, 215586, 57681, 215600, 17035, 215617, 215637,
    215648, 46727, 215664, 215686, 36088, 215705, 215718, 215738, 44755, 215756, 90233, 215768,
    156027, 215787, 141071, 202178, 215799, 166425, 141090, 210347, 215808, 215838, 215841,
    215866, 171251, 162049, 215879, 90478, 215892, 215916, 215923, 215951, 215959, 34913, 165270,
    202564, 215978, 127611, 211786, 215990, 216012, 46841, 188880, 69103, 210700, 216026, 210707,
    58592, 99509, 216038, 216058, 211798, 216075, 216095, 108416, 213324, 118015, 69343, 216102,
    46905, 202838, 216116, 212301, 216131, 216154, 216172, 127806, 216180, 127825, 202912, 19381,
    216198, 19818, 211877, 91103, 36115, 102307, 45574, 156387, 216209, 171766, 216229, 171778,
    118143]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [25275, 27249, 69909, 74550, 198459, 115852, 27323, 47167, 25461, 180, 207111, 115781, 35518,
    168024, 45684, 32269, 82200, 79173, 115820, 48323, 503, 198499, 51815, 141191, 102336, 28469,
    70076, 32707, 115878, 192651, 79830, 20477, 59716, 59482, 47138, 36379, 59123, 25452, 32348,
    206991, 92310, 35206, 197448, 174816, 198620, 116313, 95838, 32766, 165499, 28873, 59549,
    198424, 206560, 28885, 59445, 3116, 77128, 130493, 109856, 85290, 25641, 198737, 52318, 385,
    110272, 36488, 100436, 909, 39217, 203223, 52675, 70927, 216240, 38924, 79279, 85434, 129693,
    203280, 131031, 50748, 70793, 131122, 92998, 203377, 82281, 9440, 21319, 50887, 1388, 9677,
    102901, 20980, 45958, 821, 216256, 216277, 129850, 71976, 59835, 80263, 118210, 70901, 50917,
    59576, 52727, 76131, 45783, 198734, 110021, 9492, 207165, 206592, 216302, 198888, 151408,
    154084, 172271, 174909, 94655, 54680, 185846, 96435, 55057, 54037, 22636, 199756, 194390,
    92405, 121687, 70893, 39563, 171950, 144189, 156459, 169204, 190609, 178994, 151894, 198825,
    191182, 216311, 207198, 144476, 146039, 50067, 144105, 216325, 122313, 2241, 35926, 1848,
    136100, 54482, 188310, 138245, 110825, 152137, 119804, 10634, 55811, 216349, 172400, 100774,
    29674, 137002, 142712, 54861, 211254, 192847, 199588, 78052, 216354, 204847, 123193, 41723,
    86529, 80709, 76300, 182066, 144682, 49621, 55974, 203593, 32968, 35346, 54093, 111175, 37659,
    76075, 206815, 41549, 199771, 199385, 216379, 199420, 9003, 110305, 52872, 71250, 168923,
    198949, 141272, 71813, 77095, 151440, 152028, 91540, 110688, 216392, 74778, 131327, 77238,
    23090, 23142, 26213, 191202, 29649, 116201, 216411, 96930, 216431, 111369, 78031, 53725,
    29753, 92874, 72753, 63214, 119229, 193331, 216446, 37548, 144120, 141595, 55164, 97320,
    163691, 203627, 152276, 62482, 211284, 35271, 131723, 4211, 151646, 77713, 111979, 4491,
    207015, 207211, 13640, 175829, 4653, 146696, 216448, 216472, 103603, 216489, 216505, 188548,
    216526, 205234, 216542, 216544, 204361, 200289, 98224, 206819, 197708, 182459, 42257, 200391,
    216571, 168558, 31035, 216584, 207251, 24171, 216597, 31077, 216621, 191011, 43220, 216629,
    137979, 43350, 15780, 203851, 6653, 216642, 216671, 209812, 216673, 123275, 133937, 173157,
    216695, 216704, 182806, 57130, 121046, 201573, 76502, 7361, 205600, 126850, 134348, 216727,
    202111, 171116, 171129, 216736, 57978, 202199, 17820, 216765, 216769, 101874, 103875, 202422,
    206954, 216792, 24943, 216810, 167936, 216820, 216836, 216851, 107121, 162766, 206975]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [26, 69886, 51547, 31679, 69980, 203152, 198464, 198544, 59306, 33302, 216875, 85153, 207130,
    59098, 95268, 51747, 130974, 70933, 156826, 154635, 164025, 141709, 37841, 33199, 82917,
    173774, 96207, 27694, 120638, 206626, 29806, 87172, 37860, 27555, 8991, 71220, 203371, 203500,
    29131, 52452, 75980, 199024, 96338, 85785, 172248, 216883, 206760, 2419, 192809, 185198,
    93150, 12171, 216906, 103293, 37044, 216919, 41814, 79755, 200191, 216935, 191911, 126396,
    94935, 216952, 216969, 216980, 184246, 201612, 67872, 217001, 134675, 136723, 202211, 157389,
    156095, 130310]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [69893, 217017, 51686, 79216, 35147, 20223, 321, 150911, 51776, 59076, 20249, 59253, 35918,
    51747, 217036, 118514, 51865, 217044, 100252, 165417, 59098, 110158, 25549, 95133, 79325,
    8447, 28661, 8781, 217057, 217077, 102322, 59521, 121679, 70546, 881, 70279, 217093, 217104,
    95154, 91320, 217120, 217150, 217155, 163848, 70536, 95873, 82891, 1480, 77029, 116084, 85553,
    52237, 110931, 83180, 97237, 217183, 163710, 217185, 13704, 198537, 52368, 27402, 217202,
    217223, 217237, 77908, 198033, 130501, 156923, 205042, 217253, 40207, 217265, 198847, 180429,
    37317, 217291, 156962, 86366, 217308, 86415, 184968, 217323, 185198, 72722, 188338, 13853,
    206530, 53961, 54079, 13409, 206432, 111088, 216919, 3007, 12920, 159027, 217341, 180656,
    180698, 217356, 56902, 216952, 170756, 217362, 217378, 114242, 165602, 217404, 217421, 89745,
    213493, 217432, 162742, 178521, 217448]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [69886, 51547, 51557, 25433, 217017, 35147, 31679, 321, 20249, 59253, 35918, 32733, 203152,
    33302, 217044, 154533, 165417, 95133, 198464, 217468, 8781, 70546, 121679, 156826, 217487,
    197456, 70279, 77029, 163848, 217093, 82891, 93353, 91320, 96207, 70933, 120638, 206760,
    217155, 86336, 12920, 13704, 217036, 217493, 8447, 82917, 173774, 217202, 1537, 71220, 95268,
    29131, 52452, 151799, 168148, 77908, 141386, 130501, 11104, 206626, 217253, 217506, 39001,
    37317, 217291, 86366, 172043, 172399, 217535, 86415, 188448, 72722, 217536, 119903, 216919,
    86767, 3007, 37860, 199979, 216935, 180656, 180698, 197313, 217356, 56902, 216952, 217378,
    217001, 134675, 217432, 136723]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26, 58931, 198464, 20249, 51686, 31679, 51651, 165417, 203152, 8376, 25526, 321, 20315, 36397,
    59306, 59076, 70546, 25549, 59098, 217565, 102322, 121679, 70536, 95873, 881, 51747, 70933,
    1480, 156826, 167342, 70279, 198524, 82917, 91320, 96207, 1537, 27694, 71220, 95268, 154635,
    116080, 217237, 29806, 83181, 13704, 41814, 37860, 144413, 33199, 206347, 8991, 84877, 811,
    217576, 131064, 52452, 75147, 61230, 54317, 91432, 206720, 11104, 206760, 217253, 40207,
    198847, 180429, 192809, 185198, 37038, 216906, 206421, 80973, 206432, 111088, 216919, 3007,
    87172, 200191, 139503, 200457, 191911, 193713, 217596, 217612, 217356, 216952, 217378, 217621,
    217637, 165602, 217421, 157389, 217649, 205768]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [36319, 20105, 115852, 35173, 25252, 20223, 8174, 20160, 207111, 173477, 51588, 25322, 48297,
    38710, 51711, 142195, 118514, 79216, 31681, 503, 32737, 25549, 198499, 35147, 321, 192651,
    95129, 20293, 20236, 20249, 51795, 51865, 165417, 59064, 59253, 70536, 47138, 8447, 174824,
    150911, 25821, 143458, 109917, 198424, 121991, 213059, 59521, 213347, 82200, 59445, 198593,
    48008, 115837, 734, 85290, 198590, 8808, 121679, 52120, 109856, 180767, 198482, 141211, 70279,
    25420, 31911, 217487, 119788, 116313, 1062, 85380, 45960, 52419, 168389, 116084, 21448, 9492,
    9692, 165499, 9002, 190993, 9890, 80213, 217150, 39724, 53114, 217673, 157560, 102352, 145398,
    1480, 70948, 48563, 205978, 70507, 11700, 130501, 71317, 26610, 23142, 91281, 217291, 147016,
    217683, 32766, 33287, 21358, 80263, 52368, 102903, 145601, 47426, 52727, 211208, 21767, 25903,
    144476, 198060, 29252, 77238, 213133, 110931, 212578, 191202, 173862, 30226, 10780, 141516,
    123175, 97103, 211383, 13883, 217183, 204309, 211267, 62480, 111088, 199746, 132039, 213378,
    13704, 30662, 100411, 25947, 206347, 168283, 70897, 144451, 198776, 25641, 70793, 25958,
    82243, 59610, 1584, 151913, 135358, 191220, 10367, 77095, 2229, 122311, 27798, 211235, 61446,
    54490, 30214, 208263, 45915, 23241, 22489, 217308, 123134, 163848, 138571, 137002, 108920,
    217707, 55891, 12020, 191339, 72030, 55907, 212615, 72722, 93141, 208516, 163886, 54982,
    13853, 97237, 107654, 188481, 72102, 12213, 37555, 122467, 55164, 55257, 123228, 46340, 62446,
    131707, 206175, 122158, 217721, 4235, 104255, 13487, 205920, 83793, 62851, 2943, 207205,
    105444, 55567, 12920, 211413, 160181, 37907, 209333, 194777, 217730, 180656, 27044, 34646,
    180698, 128535, 212329, 66629, 209556, 43416, 201164, 217758, 120930, 212351, 148636, 88994,
    31224, 133937, 217774, 209879, 217782, 118841, 57260, 130206, 217804, 217809, 217404, 213493,
    217829, 119572, 217843, 190299, 210395, 81696, 189663, 217856, 210495, 213269, 202501, 210556,
    217873, 162387, 202556, 217654, 213424, 213454, 217890, 162623, 178331, 19196, 213467, 19310,
    217906, 216851, 156306, 211071, 100121, 217931, 217950]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [198459, 74550, 45684, 115805, 25461, 154036, 75810, 51776, 74571, 59076, 79325, 100252, 51815,
    203219, 59098, 79830, 35518, 115878, 25452, 217077, 130493, 79173, 39217, 28469, 35206, 385,
    3116, 930, 9440, 20315, 207895, 150926, 59716, 79279, 85434, 131031, 110021, 217965, 35346,
    8402, 92405, 1388, 9677, 27402, 92815, 217983, 20980, 8962, 85569, 216256, 144105, 152028,
    91540, 2241, 205042, 206079, 152137, 94655, 217985, 29674, 11985, 116977, 208471, 53725,
    54861, 23444, 211254, 3738, 55974, 32968, 218011, 62555, 32532, 49111, 51083, 22126, 216635,
    6653, 130710, 7361, 205600, 218026, 218035, 218048, 24943, 216810, 210763]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [14, 38701, 154036, 74550, 58975, 51557, 8376, 115805, 25461, 51622, 8354, 32441, 165706, 27277,
    8350, 79325, 207918, 36397, 20922, 189012, 9440, 59098, 39217, 20742, 25682, 116346, 1332,
    79279, 85434, 116911, 54225, 59037, 8402, 50925, 52481, 1600, 110654, 61500, 208471, 71151,
    208289, 3897, 137268, 62922, 22112, 54175, 146641, 187074, 218066, 78727, 218088, 68504]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [14, 38701, 154036, 74571, 51557, 8376, 115805, 25461, 115878, 32441, 130493, 39217, 189012,
    79325, 25452, 218107, 197456, 85434, 51815, 31884, 33248, 79279, 10017, 110681, 116911, 54225,
    59037, 184429, 8402, 1388, 92815, 25682, 116346, 94605, 1600, 120657, 206760, 205042, 218112,
    71151, 54861, 137268, 218129, 146632, 146641, 182688, 218066, 7361, 218026, 218156, 136723,
    119588, 68504]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [45684, 74550, 27277, 115805, 51557, 207918, 36397, 51622, 8376, 185585, 47120, 32441, 59037,
    82257, 79830, 203219, 59098, 28469, 189012, 10017, 207895, 8350, 31884, 9440, 138199, 168662,
    25682, 165706, 50925, 59716, 20980, 1332, 85569, 131031, 131054, 116911, 208289, 105289,
    22936, 20315, 8402, 217077, 20742, 76838, 52707, 8991, 1600, 21782, 152028, 91540, 110654,
    2241, 205042, 136102, 186000, 199814, 208471, 37389, 185198, 86516, 208644, 12185, 3850,
    218011, 137268, 62555, 49111, 22126, 54175, 146641, 208628, 78727, 209988, 68504, 58317,
    24943, 211810, 213343]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69886, 217017, 69893, 25433, 115852, 8174, 51557, 76640, 35147, 75810, 25461, 51805, 25322,
    173477, 321, 45684, 82200, 74571, 48297, 51815, 25549, 35518, 207111, 118514, 59253, 141191,
    95133, 141211, 102336, 20249, 32707, 168024, 198499, 20237, 35918, 25518, 59123, 165417,
    36373, 39217, 70279, 217468, 25452, 35206, 382, 115837, 8447, 27323, 184429, 48323, 734,
    143458, 92310, 217057, 48008, 60394, 28924, 174824, 102322, 59521, 115878, 8781, 59445, 52120,
    130493, 217487, 154036, 20477, 218169, 59482, 95154, 116313, 821, 77029, 207997, 217036,
    213347, 28873, 9410, 190993, 930, 36187, 85434, 131031, 48347, 52675, 165499, 79279, 32879,
    32766, 82891, 109856, 45960, 216256, 385, 217093, 217044, 85290, 110272, 60031, 52368, 31911,
    25958, 85380, 76131, 218187, 36488, 28885, 60355, 189329, 91281, 11252, 86336, 116977, 163848,
    217673, 1388, 27402, 102352, 92815, 218202, 9003, 52727, 70821, 59610, 3116, 124152, 29462,
    216311, 218211, 130501, 216325, 172271, 129850, 23142, 212578, 104707, 172399, 218231, 100774,
    29674, 185846, 217535, 72722, 13883, 111088, 13487, 32532, 213378, 13704, 4653, 25947, 206347,
    102903, 70927, 217202, 145398, 131115, 8962, 72406, 218251, 87190, 216302, 198888, 146705,
    137206, 92518, 41193, 141272, 77908, 151913, 72570, 10347, 146039, 32826, 131237, 122313,
    131327, 54490, 213133, 151498, 206079, 26610, 217506, 138245, 94655, 119804, 26213, 22489,
    217291, 217707, 86415, 53725, 184968, 188448, 91456, 71554, 41307, 199588, 216354, 3738,
    123197, 2670, 119889, 40801, 40292, 62480, 103448, 4211, 4229, 218129, 4298, 77713, 111979,
    207015, 41549, 13640, 55567, 51083, 146632, 12920, 218265, 199416, 218274, 34426, 218297,
    216448, 64292, 159027, 218304, 216489, 101149, 218324, 212399, 180656, 34646, 180698, 130710,
    24382, 218349, 217758, 212351, 218353, 148636, 218383, 88869, 126386, 216952, 218386, 182688,
    133937, 218414, 217637, 76502, 218421, 7361, 145108, 217432, 171129, 136723, 119588, 119610,
    68504, 216765, 218440, 217856, 202501, 218048, 218450, 213467, 178498, 217906, 216851, 178521,
    218477]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [69909, 25275, 198459, 59037, 47092, 91137, 28305, 115820, 671, 9407, 154533, 203219, 59549,
    137002, 146696, 48365, 21110, 93353, 1537, 171950, 110158, 129693, 206760, 121721, 217536,
    32269, 25783, 115986, 92405, 27694, 59716, 1343, 1568, 76952, 197456, 22233, 151440, 2241,
    54861, 29753, 86487, 218489, 76075, 86767, 199756, 207211, 208639, 81292, 81463, 67244,
    134675, 218507, 19030, 217448]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [14, 36319, 25252, 144396, 31681, 142195, 20160, 20223, 70536, 25420, 8808, 35173, 32737,
    121991, 59037, 51622, 8402, 197456, 206760, 116911, 61515, 217683, 116346, 52419, 76952,
    110158, 120657, 198974, 21767, 11700, 75293, 198060, 110681, 189322, 123175, 12020, 71151,
    93141, 208516, 97237, 199756, 146641, 37907, 81463, 218522, 218156]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25275, 25252, 20223, 59037, 144396, 47092, 28305, 115820, 70528, 25420, 671, 9407, 218530,
    70331, 32737, 26032, 93353, 146696, 28661, 155073, 21110, 197456, 206760, 218545, 166568,
    217536, 32269, 25783, 49558, 59716, 1343, 52419, 1600, 76952, 110158, 184949, 120657, 198974,
    11700, 53190, 75293, 85657, 198060, 50955, 203555, 116911, 189322, 100759, 26235, 116485,
    30214, 96968, 29753, 208516, 182164, 218489, 86767, 218575, 217683, 208639, 218583, 208850,
    81292, 218598, 37907, 81463, 218522, 209663, 16491, 19030, 217448]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25275, 25252, 198459, 74550, 20223, 20160, 142195, 203219, 70536, 25420, 9440, 8402, 173655,
    198424, 129693, 199756, 146696, 28661, 110931, 97237, 217683, 32269, 25783, 121679, 92405,
    80263, 59716, 110158, 197456, 11700, 198060, 2241, 110688, 205042, 189322, 120505, 198839,
    116485, 30214, 216431, 54861, 29753, 93141, 208516, 35271, 14094, 218621, 218634, 188548,
    208850, 37907, 194777, 192299, 217362, 217448]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [20147, 74550, 198459, 25252, 20223, 20160, 27323, 47167, 51711, 45684, 20249, 51686, 115781,
    25549, 207895, 20315, 20293, 79173, 180, 198499, 503, 192651, 8376, 36397, 79830, 70536,
    142195, 28469, 59098, 217057, 85311, 100252, 59076, 203223, 28661, 173655, 109917, 95838,
    47138, 198424, 70279, 8914, 70546, 92310, 217565, 198590, 198592, 206991, 121679, 142816,
    165499, 77128, 131021, 130493, 95873, 85290, 102322, 204134, 168389, 198486, 48404, 52044,
    192708, 28873, 20997, 211916, 95154, 116114, 31830, 9587, 131031, 39724, 82891, 811, 218642,
    881, 180806, 21319, 9492, 102901, 70927, 50925, 59716, 1480, 156440, 206347, 25641, 91320,
    165706, 59576, 82243, 100436, 80476, 116084, 36584, 9890, 141446, 91281, 52368, 9677, 8991,
    20980, 9002, 39563, 59610, 91400, 218665, 51333, 206015, 100484, 208139, 77462, 2241, 110931,
    94655, 11848, 204804, 97237, 53939, 199756, 199771, 165562, 80263, 118210, 102352, 144189,
    21424, 77029, 218686, 218696, 1700, 76180, 92745, 41193, 190564, 198949, 211324, 10367, 3339,
    91540, 198060, 205042, 206079, 54551, 102807, 205965, 100582, 199501, 100774, 36951, 163848,
    137002, 185169, 105024, 72030, 204789, 54861, 185198, 13853, 123197, 12185, 117159, 3850,
    12213, 206530, 203595, 32968, 185804, 80753, 54093, 107684, 111088, 204897, 116664, 32532,
    199128, 151646, 218714, 107715, 3007, 13704, 73077, 1332, 185750, 71770, 71250, 138484,
    151167, 217223, 218727, 218743, 151894, 91275, 135358, 124243, 54317, 110610, 156923, 152028,
    206040, 27798, 71402, 199070, 174909, 136100, 213133, 188310, 23090, 40207, 198847, 180429,
    26213, 23241, 55811, 172414, 11985, 53725, 189243, 29753, 184968, 216354, 158272, 199859,
    3738, 158366, 93682, 55974, 205103, 112352, 206175, 131723, 217721, 205920, 23576, 168414,
    63446, 204933, 207205, 41521, 211413, 34426, 64209, 216472, 218758, 200045, 103603, 218781,
    139371, 208796, 218789, 216526, 205234, 64578, 218807, 64795, 218827, 147784, 200289, 197708,
    14682, 42171, 205290, 218836, 200457, 15088, 78478, 85053, 174221, 200762, 217596, 218861,
    24171, 218875, 31077, 43220, 133429, 43269, 43281, 143548, 15780, 6653, 140218, 32164, 24382,
    201164, 209656, 148820, 28174, 73716, 209812, 217356, 67378, 128631, 209926, 217621, 206287,
    57130, 78704, 201573, 67826, 218880, 114242, 205600, 218906, 165602, 205616, 7933, 218918,
    115014, 68589, 175097, 210395, 202355, 81696, 58317, 213269, 18228, 211704, 134835, 218939,
    205753, 202497, 217873, 211770, 24943, 216810, 162623, 210732, 218959, 210763, 202872, 217950,
    206974]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [26, 25275, 27249, 51666, 25461, 25526, 203152, 47954, 102336, 32269, 31679, 51815, 198620, 385,
    204530, 174816, 184393, 143023, 20477, 100220, 52318, 198464, 198524, 38924, 198537, 116023,
    145545, 129693, 142854, 20933, 206361, 20414, 82917, 116313, 28885, 45783, 9410, 930, 203280,
    198888, 143065, 29806, 39217, 50748, 25452, 50887, 92405, 70893, 168283, 70933, 71220, 77385,
    52452, 216302, 190609, 151408, 218965, 197056, 1848, 204847, 37659, 203480, 59835, 121687,
    9323, 21110, 84877, 110305, 36488, 33997, 131265, 40410, 61230, 21731, 131165, 124012, 198825,
    206720, 110674, 77238, 54482, 155232, 152137, 192809, 54680, 116201, 158260, 72753, 138662,
    80709, 55164, 163695, 175677, 12365, 199097, 22662, 62482, 40848, 35271, 4298, 4491, 206815,
    95386, 175829, 87172, 146696, 218979, 12971, 64894, 139503, 207251, 106539, 218992, 200808,
    203787, 200970, 219015, 43350, 113606, 201493, 206484, 157389, 217649, 219039]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [36319, 20105, 27277, 69943, 207111, 31681, 38710, 79216, 207918, 8306, 150911, 51588, 8350,
    143023, 118514, 48297, 184393, 174816, 75803, 142854, 59064, 118191, 25821, 94455, 20742,
    59521, 51795, 32707, 141211, 8808, 59445, 189331, 59039, 82200, 115837, 59253, 29076, 217077,
    120364, 116313, 21274, 20933, 85920, 147016, 50748, 25682, 47426, 25958, 151079, 205978,
    11700, 27781, 166170, 77238, 122421, 30214, 30226, 10780, 208289, 13883, 54037, 62482, 30662,
    82917, 145601, 70948, 211208, 1670, 1584, 70507, 208019, 211235, 29252, 54490, 129150, 208263,
    156962, 123175, 55891, 219054, 97099, 211255, 158260, 29806, 103253, 55257, 131707, 62555,
    192909, 122642, 49111, 95386, 55559, 208240, 37814, 22126, 208628, 185987, 211992, 194777,
    212329, 209544, 212351, 7086, 78727, 209972, 209988, 17784, 202216, 58000, 190299, 219057,
    219077, 219089, 99468, 19196, 19310, 107409]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [20105, 115852, 74692, 75810, 25461, 207111, 82200, 35147, 102336, 31681, 32269, 173477, 165417,
    79216, 74582, 25322, 51815, 48297, 59253, 8447, 150911, 118514, 198620, 35518, 59123, 39487,
    174816, 217036, 32707, 39217, 59521, 150926, 52318, 51795, 321, 51865, 25452, 385, 150860,
    142854, 70076, 8808, 129693, 198537, 32766, 59445, 109856, 25958, 930, 38924, 216256, 217150,
    206361, 154839, 198888, 11700, 23444, 54037, 50748, 217077, 20728, 92405, 116313, 70772,
    151079, 217120, 45783, 82906, 145489, 216240, 9410, 85553, 3158, 218965, 122421, 71976, 10780,
    147016, 185846, 211254, 204847, 86529, 13883, 217183, 55257, 217965, 213378, 199416, 50887,
    1388, 121687, 70793, 52727, 85569, 169204, 216302, 190609, 178994, 60573, 92518, 29462,
    151408, 144476, 130501, 77238, 54490, 152137, 119804, 37317, 191202, 30214, 156962, 55891,
    172464, 199588, 72753, 55164, 163691, 219107, 35346, 131707, 62480, 62555, 4211, 146696,
    185991, 30662, 188426, 105520, 93915, 208825, 188548, 208850, 218992, 194777, 180656, 180698,
    216629, 130710, 212351, 121046, 118841, 126736, 7361, 219127, 217404, 213493, 219145, 157389,
    219089, 213454, 19196, 135026, 213467, 135172]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [27249, 20105, 27277, 74692, 51606, 51666, 207111, 32269, 31681, 47954, 74582, 79216, 94355,
    48297, 8350, 217036, 75803, 25526, 184393, 118191, 198524, 31938, 8808, 20414, 109887, 32445,
    385, 25682, 142854, 70082, 1526, 145545, 84877, 171950, 205892, 198888, 59039, 25821, 181820,
    120364, 9383, 198737, 80291, 147016, 92405, 10053, 82917, 1418, 168283, 70772, 25958, 110368,
    70950, 21274, 100308, 3158, 131265, 131165, 143065, 93597, 197056, 208049, 100523, 211255,
    204696, 3974, 72347, 83883, 208240, 37814, 22126, 199416, 30662, 50887, 21112, 70901, 48057,
    85569, 9562, 77385, 33684, 205992, 141462, 61230, 21731, 137206, 124012, 110674, 53467, 61067,
    211235, 54490, 219154, 152137, 152153, 123643, 10780, 55891, 91604, 97057, 172464, 93141,
    158260, 97196, 199588, 2608, 163679, 29792, 72753, 138662, 79994, 55257, 80938, 183756,
    163691, 131707, 40848, 95386, 12920, 87172, 208717, 219172, 87713, 208825, 142597, 219186,
    200736, 106543, 206241, 211992, 194777, 28002, 211478, 7086, 201493, 211549, 205531, 219145,
    17765, 157389, 202422, 58453, 217649]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [204273, 38700, 20147, 20160, 35566, 94355, 85103, 28314, 32667, 92361, 82231, 115781, 173476,
    51666, 76676, 51686, 51783, 47964, 219214, 309, 59064, 35201, 70195, 141190, 8350, 20414,
    76695, 28340, 51912, 109887, 49486, 104131, 207702, 25601, 59200, 59039, 25776, 51642, 403,
    20532, 32445, 36397, 118593, 82257, 166073, 219220, 198544, 33524, 211183, 48404, 120305,
    52077, 8891, 45960, 52821, 204607, 142667, 70901, 31911, 85620, 110368, 76027, 59859, 165803,
    198739, 156668, 39875, 9837, 219246, 207970, 10015, 219254, 1418, 77822, 198685, 82458, 95991,
    76885, 79926, 32403, 168126, 196341, 21305, 205992, 47636, 9677, 71693, 85591, 203302, 104489,
    219277, 52556, 204624, 60355, 21133, 207308, 151084, 9562, 33674, 94501, 71209, 21679, 102901,
    166080, 48057, 8977, 145471, 1670, 33684, 21319, 21493, 60011, 116776, 1427, 131029, 9925,
    219289, 217673, 39665, 10055, 100338, 48556, 21112, 20976, 70868, 26054, 151231, 79211,
    116330, 204134, 122322, 166613, 205917, 23272, 137156, 35293, 31978, 219297, 219322, 168455,
    1973, 205944, 206015, 138513, 142521, 131165, 143790, 96087, 60587, 77884, 120662, 22261,
    26475, 204456, 131188, 219336, 205017, 198060, 63063, 46036, 199062, 219355, 219365, 199171,
    155233, 63086, 10165, 48842, 53660, 166693, 151592, 13809, 97196, 219382, 2608, 119069, 29792,
    219406, 218494, 96485, 12402, 205920, 152401, 102114, 4343, 204933, 154150, 219422, 111912,
    105379, 33960, 100707, 124198, 76165, 143115, 204967, 86131, 218727, 165740, 110458, 86822,
    206021, 204998, 77964, 203435, 208042, 54324, 3371, 11096, 85853, 29263, 61093, 10139, 136100,
    213675, 3528, 219437, 96116, 111258, 124634, 54588, 219445, 192813, 157667, 172334, 23226,
    74969, 199501, 219461, 111400, 103151, 138017, 54783, 12059, 91470, 97125, 206097, 72065,
    35716, 204823, 163679, 54982, 12141, 211383, 208531, 63214, 3850, 55057, 55083, 29862, 37507,
    55125, 40663, 46323, 214475, 4043, 129795, 211267, 175545, 46363, 219484, 107684, 40798,
    207340, 163964, 204920, 147144, 218137, 151667, 49641, 4392, 130808, 219493, 124970, 219507,
    12590, 93770, 62742, 112470, 199724, 211963, 219521, 131297, 26180, 93597, 54292, 199464,
    198988, 193469, 53410, 32847, 137097, 219540, 71901, 219562, 173979, 54644, 168855, 116201,
    219577, 219590, 62060, 53700, 122531, 11879, 219605, 96947, 169557, 11951, 208179, 213563,
    13098, 219618, 11365, 138571, 86386, 62130, 219647, 91604, 97057, 169313, 219649, 2502, 75497,
    71555, 53801, 219667, 32050, 3776, 37038, 55028, 194262, 124924, 37548, 48948, 41404, 204696,
    77575, 13323, 219695, 183756, 83719, 108953, 80745, 4153, 62466, 184196, 211284, 77655, 72872,
    79449, 96602, 40308, 4298, 138441, 22025, 39026, 62637, 81128, 82042, 204344, 147633, 86613,
    169643, 219710, 10811, 37195, 10347, 163401, 40595, 112135, 94579, 172400, 219722, 96391,
    97001, 172067, 217323, 13214, 53853, 119221, 62352, 124764, 214386, 199300, 40862, 111096,
    119925, 108008, 130603, 147210, 152533, 142346, 219740, 132173, 139182, 219756, 132219,
    108082, 164119, 199949, 139216, 139251, 175875, 219772, 219790, 214700, 219172, 97996, 219802,
    219817, 219828, 219841, 139352, 73238, 49679, 144766, 179374, 186292, 141839, 219861, 189994,
    73286, 75650, 14376, 205234, 218807, 219875, 98167, 219897, 219906, 219935, 78389, 205253,
    186414, 219939, 219961, 219981, 219186, 219996, 5458, 65106, 179472, 189774, 220008, 109672,
    220023, 176319, 220040, 220055]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [200402, 220072, 220082, 181186, 65227, 106168, 194076, 5692, 200433, 204375, 65432, 220110,
    220118, 209099, 148237, 220136, 209155, 220145, 84254, 220169, 148329, 65745, 200628, 193591,
    188639, 200659, 56216, 205351, 212398, 209358, 220182, 220193, 137573, 220222, 139875, 220235,
    220252, 186815, 141957, 88437, 220259, 192037, 220279, 220298, 179631, 92920, 220314, 140040,
    220330, 220351, 56479, 220364, 6340, 130093, 220380, 177080, 195052, 220395, 192299, 220407,
    220424, 220438, 220448, 207577, 192307, 187112, 140307, 148719, 193411, 220466, 220487, 94005,
    220498, 220514, 220542, 220551, 220564, 220584, 220596, 140446, 67105, 16139, 220619, 209737,
    220634, 16153, 220649, 220669, 220672, 201344, 220693, 133744, 220716, 217780, 220726, 38179,
    220740, 220762, 134152, 211531, 78704, 34719, 7267, 220780, 128650, 119450, 188733, 220798,
    210024, 7479, 220811, 57614, 7525, 50548, 122891, 114439, 220829, 44264, 220842, 177539,
    220850, 220879, 205647, 220880, 220909, 211623, 201791, 68131, 220920, 134475, 205722, 201826,
    205734, 220939, 119562, 149483, 17272, 210195, 220956, 17305, 220972, 220986, 221000, 167707,
    221008, 221028, 221053, 161688, 221069, 221083, 221103, 89987, 212047, 221108, 216774, 171282,
    221133, 221141, 221153, 213955, 179940, 202422, 221176, 90521, 221199, 221208, 212961, 221231,
    178165, 180908, 119969, 202638, 213858, 221241, 24852, 221258, 202673, 221271, 90728, 58577,
    188173, 221284, 221296, 221322, 117999, 221330, 221355, 181470, 69316, 180052, 218450, 221367,
    221390, 221393, 19196, 210781, 221412, 221438, 221448, 25032, 19284, 27205, 135127, 221464,
    178612, 156635, 210893, 190461, 162817, 32196, 211825, 221479, 221491, 221508, 107328, 203053]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [25273, 58931, 32215, 25252, 25461, 35182, 39177, 32269, 198459, 25526, 20105, 70039, 198464,
    25478, 51606, 47167, 35146, 20315, 25374, 145153, 50805, 28833, 189177, 26313, 8574, 203223,
    130974, 32321, 75032, 184393, 189000, 75903, 70948, 20676, 70528, 198537, 20705, 36638,
    193246, 36401, 70100, 109828, 109926, 123602, 70354, 71067, 198524, 29088, 102825, 22183,
    39247, 85290, 185042, 151787, 70375, 171950, 76854, 9613, 121698, 198424, 168283, 198767,
    221520, 8495, 48722, 84838, 9734, 48095, 20867, 28469, 145665, 84877, 79683, 221549, 221560,
    9410, 48606, 83022, 52565, 94174, 52912, 207723, 31928, 39819, 203395, 95714, 74841, 198703,
    168846, 28677, 22151, 49974, 213636, 221579, 221586, 157739, 91432, 185094, 52368, 9317,
    82917, 1127, 165706, 70933, 110001, 70695, 206501, 100308, 118619, 27494, 50159, 146722,
    221612, 154858, 155122, 204477, 53375, 94518, 204189, 108618, 112179, 221620, 221633, 83239,
    23614, 158114, 86712, 92405, 96255, 121687, 145545, 141231, 3116, 198857, 179014, 60895,
    100484, 124027, 198940, 221648, 21767, 85637, 124243, 52970, 221668, 110886, 211216, 207384,
    61319, 22363, 61333, 207852, 168302, 154697, 146129, 151499, 199003, 10606, 100552, 158209,
    131613, 82506, 29674, 94684, 97021, 112167, 96414, 102080, 163451, 72713, 86435, 13807,
    199840, 175652, 78052, 86516, 138662, 53871, 12212, 81029, 199097, 62456, 62539, 78212,
    158409, 4986, 199340, 204959, 63481, 97473, 86643, 199701, 22039, 34374, 82517, 91321, 1683,
    1654, 26432, 31991, 182009, 221682, 221706, 221720, 151992, 1809, 135360, 39930, 199047,
    157797, 123918, 163382, 168990, 181732, 54551, 221731, 146960, 163531, 172392, 163587, 199836,
    86015, 54905, 41307, 221744, 183725, 119201, 117159, 37487, 111036, 55174, 87257, 97321,
    221761, 131932, 147571, 199105, 193852, 97374, 49002, 145033, 123246, 35270, 97433, 152473,
    139014, 221781, 72985, 121797, 143493, 147238, 111875, 168891, 41018, 221799, 205180, 221808,
    208774, 221824, 221854, 221862, 221886, 191581, 84071, 207485, 64773, 221897, 47531, 207505,
    108227, 139596, 200478, 159653, 221916, 159825, 200585, 172794, 200836, 221928, 170219,
    205368, 181615, 221945, 42755, 221955, 221979, 164578, 164613, 221988, 187058, 222009, 166336,
    155614, 201261, 222030, 195223, 16162, 153295, 43752, 201397, 149022, 73877, 161307, 205531,
    222035, 67933, 201754, 222053, 201802, 203977, 126979, 222072, 149468, 204005, 222093, 210246,
    215891, 178128, 222097, 202564, 104002, 222118, 24918, 118893, 202735, 109312, 207620, 222138,
    212461, 222148, 207681]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [20088, 51548, 69881, 70017, 184050, 28398, 35518, 32286, 95860, 222164, 222185, 212079, 207816,
    8376, 21158, 27441, 70076, 52727, 52772, 70857, 112503, 86111, 207731, 198653, 80263, 45948,
    1181, 203500, 21432, 207344, 104748, 188522, 132006, 203249, 71085, 46198, 1545, 27694, 76905,
    194214, 9486, 109438, 46016, 40010, 222193, 11018, 222209, 61115, 146987, 199484, 123180,
    108921, 163432, 37007, 29350, 163993, 207448, 147669, 199933, 222233, 200613, 33383, 200878,
    160242, 222251, 222266, 66264, 43585, 201409, 222273, 201439, 179725, 149044, 89950, 222293,
    222314]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [20135, 25291, 25796, 8354, 82201, 27277, 213923, 51725, 204290, 198486, 45703, 70279, 95804,
    27441, 28414, 82736, 20423, 85258, 222322, 33431, 8376, 33996, 51711, 49551, 20367, 36449,
    8751, 173655, 222339, 39451, 181820, 85247, 39405, 150880, 80275, 59253, 75835, 222366, 36464,
    9002, 157630, 104528, 36929, 41366, 47146, 178931, 8725, 21274, 9383, 116118, 35667, 79955,
    46305, 111454, 182135, 78205, 222380, 105299, 83306, 36379, 118210, 39576, 976, 157717, 10887,
    29504, 33639, 54317, 222390, 120403, 208151, 2393, 10579, 198847, 180429, 173863, 222409,
    120096, 172361, 199484, 222416, 185168, 208495, 222444, 96462, 62257, 55108, 206530, 206146,
    131707, 206432, 222461, 22739, 163993, 37729, 145910, 222477, 222495, 24204, 222502, 186848,
    187052, 201168, 222526, 214107, 222543, 148787, 197834, 212254, 222548, 24766, 90132, 222314,
    222568, 127671, 222586]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [20088, 27249, 35518, 45703, 25796, 70017, 91137, 33431, 28398, 59098, 180, 213923, 79173,
    33551, 95860, 198486, 150880, 51711, 8376, 39503, 181820, 39405, 47146, 178931, 80275, 27441,
    52727, 21274, 52772, 2828, 59253, 95838, 80263, 46198, 9002, 1181, 21158, 203363, 203500,
    116114, 70857, 10887, 104748, 111455, 207448, 83306, 132006, 691, 198653, 141257, 71085,
    70927, 20997, 102682, 154650, 194214, 198873, 107600, 11018, 33639, 54317, 129850, 207394,
    40207, 3554, 198847, 180429, 146987, 199484, 205084, 163432, 206530, 206146, 108871, 155295,
    163993, 37729, 188522, 199933, 147837, 200379, 200613, 222595, 49694, 24204, 135511, 222619,
    201168, 222541, 201439, 140946, 24766, 222314, 44966, 79039]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [51548, 69881, 69943, 35867, 25291, 82201, 70017, 213923, 45701, 70279, 95804, 28511, 28398,
    222164, 85258, 154023, 33431, 49551, 35518, 51886, 222339, 150880, 39405, 52772, 222626,
    131089, 59253, 9383, 41366, 75835, 8725, 49559, 9002, 1181, 52727, 21424, 11018, 36929, 78032,
    145910, 83306, 28414, 95815, 36449, 80263, 46198, 45948, 976, 21158, 203363, 76905, 194214,
    154373, 72406, 33639, 207344, 119856, 222390, 156760, 208151, 3554, 124091, 173863, 222409,
    116962, 222416, 29314, 222653, 131641, 92877, 222444, 222669, 62257, 163993, 174929, 37729,
    132006, 222233, 142597, 24204, 222251, 43585, 197834, 222273, 212254, 222548, 24766, 153635,
    90132, 222314]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [36317, 207111, 35182, 115847, 74550, 27277, 32236, 58946, 20105, 168011, 38710, 33416, 75803,
    51588, 25549, 31681, 82736, 8354, 142195, 50805, 102383, 51711, 28833, 82201, 213923, 184393,
    49547, 207895, 192674, 45701, 70129, 20423, 33431, 75866, 70279, 47146, 70528, 36449, 123610,
    51725, 118191, 130976, 85311, 85290, 123765, 85247, 59517, 47217, 35146, 198591, 70375,
    193974, 51167, 150940, 198424, 554, 121698, 198592, 39405, 25674, 207997, 59072, 31753, 59253,
    207918, 1285, 31938, 131089, 71067, 212084, 213642, 27718, 212513, 116118, 213546, 75881,
    27494, 222686, 91320, 102825, 222691, 9890, 39724, 70507, 104528, 191256, 92395, 76838, 25682,
    59718, 82420, 116129, 21274, 36584, 80213, 77931, 92576, 212118, 208151, 181732, 189331,
    152198, 222409, 120797, 29088, 36565, 110364, 82917, 118210, 22149, 47411, 70933, 145408,
    9114, 151974, 151992, 72607, 216325, 168302, 222717, 214206, 46305, 61132, 37316, 208162,
    146960, 36912, 185157, 86889, 117070, 93141, 92621, 111036, 206146, 78205, 77671, 211297,
    158124, 49065, 211928, 112652, 83306, 76089, 85337, 141257, 1123, 102593, 145642, 168283,
    25641, 1332, 207723, 70436, 70818, 85569, 85637, 75252, 222727, 83473, 61924, 211224, 85867,
    152044, 71341, 48774, 157797, 208271, 116292, 22489, 180777, 36907, 222416, 123175, 96986,
    54740, 55891, 222748, 80660, 208495, 182135, 95364, 211255, 97164, 96462, 199644, 41366,
    86516, 3817, 12170, 104777, 188481, 212629, 122614, 83689, 213585, 63276, 53961, 206141, 3953,
    101729, 13899, 87273, 146338, 107891, 141601, 123246, 26877, 26907, 165538, 2870, 144556,
    72229, 63501, 143499, 163738, 40345, 146539, 145910, 56120, 222759, 34610, 170368, 209418,
    221955, 222780, 209461, 222798, 129555, 222526, 214107, 133591, 195238, 136001, 213945,
    195485, 209947, 195499, 78727, 161372, 212254, 209988, 211578, 222548, 44094, 114364, 164892,
    114397, 222814, 222825, 212407, 205691, 210170, 210182, 222832, 202359, 210418, 115089,
    202382, 222863, 58453, 222878, 211713, 210589, 222882, 213847, 210690, 213973, 222896, 118893,
    212432, 79032, 213998, 214000, 19260, 19313, 181493, 222912, 210877, 45435, 25129, 222940]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [25461, 25252, 51606, 47103, 198459, 165450, 25568, 204290, 80361, 198486, 20367, 222322,
    189177, 28465, 8376, 189000, 198464, 75032, 36638, 39451, 9603, 20315, 20867, 109828, 203223,
    8481, 171950, 95714, 1088, 79173, 20293, 173468, 70950, 221549, 221560, 52565, 118619, 111667,
    199340, 70320, 198703, 168846, 121687, 39576, 9965, 49974, 59757, 82243, 9088, 221586, 124243,
    29504, 196397, 151499, 123918, 163382, 199003, 204189, 102079, 22568, 78052, 199859, 103219,
    53871, 62246, 12212, 143141, 37487, 208553, 80938, 78212, 4986, 116681, 151705, 155045, 80032,
    181601, 222952, 187058, 157153, 222968, 222053, 126979, 167090, 210661, 212461, 222148]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [12, 35107, 165450, 25252, 25357, 69943, 59098, 47103, 198459, 32308, 79216, 20491, 59576,
    20223, 28428, 20367, 25420, 33551, 128230, 95714, 138184, 8376, 20867, 185652, 102352, 52600,
    59610, 221549, 221560, 212109, 222991, 28495, 70320, 74851, 70703, 1890, 110654, 61500,
    158243, 55949, 143141, 117190, 119259, 173524, 156815, 80032, 13569, 223004, 194777, 73638,
    213754, 213040]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [51606, 25252, 20223, 47103, 69943, 25420, 33551, 32308, 59098, 212483, 115858, 20491, 28495,
    59139, 189000, 28465, 8376, 203223, 128230, 70739, 20293, 28428, 70062, 95714, 9765, 32392,
    102352, 49974, 59576, 70703, 70950, 82243, 59610, 52565, 94188, 212109, 158243, 212183, 71574,
    79173, 70320, 39451, 185652, 157560, 110049, 71085, 1890, 124243, 29504, 52968, 135858,
    137828, 123918, 163382, 61500, 199484, 137002, 137942, 189243, 124664, 3796, 143141, 166783,
    117190, 208553, 116681, 151705, 156815, 80032, 13569, 91722, 194777, 34646, 213754, 171551,
    99468, 212461, 102013]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 35107, 165450, 80361, 69943, 59098, 47103, 198459, 75032, 20491, 9603, 20867, 128230,
    36638, 20367, 223017, 222626, 221560, 189177, 70062, 221549, 70739, 70610, 22999, 212109,
    222991, 28495, 76671, 70320, 168846, 9965, 102352, 52600, 47631, 1890, 11018, 29504, 188291,
    55949, 37442, 53871, 117190, 214355, 156815, 138838, 223004, 181601, 139902, 222952, 223038,
    223046, 213754, 222273]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [8129, 25252, 25461, 74550, 27277, 58946, 39177, 32269, 25549, 51606, 45703, 25796, 70039,
    51711, 20293, 79173, 207895, 20315, 25526, 28833, 50805, 184393, 59098, 33551, 189000, 47146,
    31681, 203223, 8376, 8751, 109917, 222322, 198486, 28469, 28661, 173655, 85311, 198524, 70528,
    85290, 59253, 142816, 150880, 70100, 39503, 198590, 198592, 36401, 8914, 39405, 102825, 76854,
    9587, 9603, 178931, 198424, 181820, 52664, 75881, 59076, 180602, 59678, 204618, 22183, 811,
    28914, 36464, 131021, 116080, 205892, 52565, 9890, 8725, 20997, 104476, 80275, 28804, 74841,
    27494, 22149, 84877, 70703, 70950, 21274, 109354, 141257, 168283, 165706, 9002, 59576, 85569,
    80526, 9734, 116118, 205978, 39724, 1700, 189331, 198703, 118210, 71085, 49974, 91320, 145545,
    1332, 71770, 1723, 144311, 185073, 41193, 151894, 124243, 223064, 46305, 204189, 120538,
    23350, 182135, 204897, 158124, 199701, 111924, 52368, 82917, 25682, 141231, 120638, 9383,
    167164, 35690, 141446, 93034, 137206, 31991, 91275, 208139, 29504, 196397, 71341, 124622,
    163382, 214206, 34037, 26213, 116917, 108852, 80655, 199484, 208495, 163455, 189243, 29753,
    211255, 124664, 199583, 2565, 175652, 188339, 75506, 199644, 13863, 41366, 86516, 53871,
    53939, 206146, 79994, 80938, 3974, 131932, 37592, 175677, 206432, 158409, 4986, 168414,
    175683, 179046, 204959, 37729, 83306, 105419, 59610, 124152, 91400, 26432, 3158, 157717,
    173813, 1749, 100484, 92745, 204717, 75252, 199448, 52970, 23036, 135360, 54317, 53375,
    207384, 72607, 152044, 2241, 118272, 2393, 123918, 40207, 206090, 198847, 180429, 54551,
    36907, 158209, 94684, 199794, 11985, 22568, 91596, 111472, 199840, 199859, 12185, 117159,
    37487, 55114, 206141, 87257, 13899, 146338, 166106, 185804, 223076, 204891, 78212, 186081,
    223090, 143499, 22815, 146539, 223107, 30741, 208690, 205180, 214649, 103596, 223127, 221824,
    182372, 167407, 221862, 191581, 87800, 200243, 159337, 147784, 223142, 200379, 106089, 223161,
    205290, 108227, 200478, 23912, 223170, 223199, 223212, 24040, 223231, 49694, 176495, 135511,
    209320, 206241, 200836, 170219, 223244, 205390, 181262, 126036, 187052, 187058, 201168,
    205490, 177279, 148948, 88756, 113471, 73877, 119397, 205531, 44094, 223248, 210074, 57750,
    201754, 7627, 68011, 205651, 223266, 201802, 126979, 223284, 223306, 201996, 24766, 211674,
    210246, 223312, 174533, 223337, 175097, 202355, 222863, 211704, 205755, 58453, 202497, 222878,
    211770, 171551, 213847, 223350, 162449, 210661, 202742, 212461, 222148, 210786, 19313, 223361,
    222940, 207680]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [20088, 25273, 58931, 74608, 198459, 180, 28398, 109792, 8574, 47167, 70017, 189177, 70354,
    8495, 47184, 123602, 192651, 51453, 75903, 32878, 221520, 35518, 95838, 83022, 36379, 52089,
    39563, 79683, 26388, 52203, 59851, 47116, 80263, 71067, 151787, 206501, 9410, 203280, 1088,
    154852, 53467, 104748, 20867, 94174, 36638, 96255, 121687, 28677, 25641, 46198, 52727, 85499,
    194214, 221612, 155122, 60895, 92519, 110886, 223378, 97021, 199097, 97658, 92405, 59829,
    9317, 198628, 70927, 1683, 84838, 110159, 199138, 223395, 198916, 107600, 124027, 147439,
    29473, 23004, 151992, 211216, 205026, 207394, 199003, 146987, 108618, 163531, 211350, 163587,
    142712, 112167, 111036, 40274, 97321, 77592, 123246, 97437, 107715, 223423, 185412, 37659,
    97473, 121797, 154404, 168891, 41018, 223437, 188522, 96841, 147837, 205308, 159825, 46562,
    200601, 98794, 203753, 155642, 201439, 44408, 68169, 222072, 202004, 202039, 79039, 150445]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [36317, 207111, 20223, 51557, 20105, 142195, 51588, 8354, 25420, 27376, 51725, 38710, 28428,
    51453, 82736, 75803, 192651, 123602, 48297, 26388, 75866, 118191, 25821, 36505, 185652, 85247,
    70129, 31753, 32321, 25674, 70375, 91281, 35146, 28493, 51167, 28454, 70279, 39451, 38782,
    71067, 1480, 52203, 36876, 152198, 94174, 102352, 145408, 35893, 70436, 36584, 151992, 174855,
    212118, 40135, 11188, 208162, 116292, 36912, 158243, 86889, 111036, 83239, 211928, 80263,
    47411, 59718, 9124, 70818, 9114, 80213, 83473, 151974, 146076, 211224, 208049, 120096, 22489,
    211350, 104748, 167223, 93141, 188481, 12213, 223452, 92617, 53961, 208553, 26907, 26959,
    152508, 151705, 154404, 40345, 86686, 223464, 41053, 80032, 91722, 194777, 209402, 34646,
    84442, 213945, 201418, 78610, 67798, 78727, 114397, 212407, 195718, 223484, 165103, 175123,
    190391, 210690, 212432, 211810, 223503]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [58931, 207111, 20223, 74694, 45684, 74608, 20105, 47167, 142195, 109792, 20264, 8354, 20177,
    75803, 28428, 28414, 48297, 180, 192651, 95838, 25821, 119788, 25674, 47116, 91165, 20495,
    8495, 102352, 26388, 211196, 70772, 70927, 39563, 3116, 31830, 154852, 28493, 118191, 102322,
    38782, 77029, 198767, 75937, 152198, 80263, 121687, 145383, 59768, 25641, 1526, 59716, 1480,
    70436, 92482, 198730, 138484, 223395, 147439, 208019, 53467, 11167, 223378, 71461, 12213,
    34330, 199128, 72997, 96693, 86686, 223464, 34374, 211928, 80032, 28677, 198628, 1127, 47291,
    82243, 9720, 85499, 33622, 181590, 199138, 40456, 107608, 29473, 190564, 143065, 23004, 83473,
    27765, 211224, 223504, 199003, 152153, 123643, 208162, 123175, 211350, 13072, 82506, 104722,
    163587, 142712, 199565, 104748, 30351, 30354, 188481, 206118, 53961, 40274, 26907, 116664,
    32532, 138766, 97433, 154404, 145910, 188522, 223535, 208743, 199979, 208835, 5258, 65292,
    200546, 200605, 211427, 31077, 223543, 223559, 201439, 206287, 67798, 78727, 223580, 211640,
    223484, 202039, 210395, 202564, 79039]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [207111, 35182, 74694, 25568, 198459, 20105, 35146, 82201, 8574, 142195, 47167, 168011, 33431,
    8354, 20264, 33416, 189177, 75803, 70279, 36449, 82736, 51725, 70354, 198464, 20705, 138141,
    123602, 28414, 20867, 32321, 85247, 173468, 221520, 213923, 70129, 36638, 20423, 8495, 223598,
    26388, 130974, 25674, 79683, 36379, 29088, 121698, 70375, 70436, 1088, 83022, 221586, 59851,
    104528, 223605, 154858, 212118, 62246, 83239, 94174, 175162, 39451, 121687, 71067, 1526,
    35893, 157630, 188952, 206501, 156419, 48606, 203280, 35667, 138484, 92519, 174855, 208162,
    185094, 152198, 97021, 86435, 86889, 221620, 12212, 78205, 26907, 111667, 34374, 112652,
    168846, 92405, 28677, 70933, 207723, 82243, 179014, 185827, 221612, 155122, 60895, 221648,
    218964, 86164, 151992, 211224, 168302, 208151, 199003, 10606, 173863, 146960, 116292, 120096,
    82506, 163587, 30354, 188481, 53961, 111036, 208553, 221761, 123246, 97433, 124769, 199340,
    41018, 211928, 41053, 223620, 208751, 208774, 82700, 223646, 30901, 46562, 222759, 221928,
    190814, 112837, 181615, 222526, 214107, 223543, 201439, 78727, 212254, 222548, 222968, 114397,
    222053, 165103, 210690, 223660, 213973, 214000, 156186]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [51548, 25291, 20135, 35867, 35182, 32236, 69943, 109762, 82201, 25568, 198459, 70143, 33416,
    168011, 213923, 51606, 35146, 80361, 75803, 189177, 51711, 198464, 20105, 82736, 70279, 26313,
    31753, 49551, 8574, 45701, 32321, 25478, 28833, 192675, 95804, 20588, 20705, 33431, 20867,
    59253, 198537, 51886, 36638, 109828, 26016, 51167, 36449, 39177, 76671, 145153, 130976,
    150940, 70100, 8751, 193974, 211906, 213076, 123610, 181820, 85247, 75032, 222339, 554, 70375,
    9603, 131089, 165450, 75903, 20676, 198027, 36464, 71067, 221577, 9383, 180767, 28414, 47217,
    22183, 221560, 203280, 222691, 1088, 120329, 52565, 115973, 145665, 102825, 221549, 100221,
    29088, 121698, 8725, 213642, 221586, 8481, 85258, 75835, 198424, 9949, 48722, 118210, 1285,
    110001, 145449, 70436, 27718, 84838, 151787, 39661, 189331, 91283, 55766, 78034, 103219,
    41366, 92395, 168846, 39576, 9965, 25682, 91321, 70933, 1332, 171950, 151192, 1591, 185750,
    86164, 21769, 204477, 91432, 61333, 53521, 208151, 181732, 61132, 222416, 86889, 92877,
    184593, 86905, 175652, 78052, 221620, 222669, 206146, 101729, 80938, 111875, 112652, 83306,
    85337, 141257, 22149, 26345, 84877, 976, 82420, 9088, 168148, 60681, 108820, 221612, 154858,
    80579, 190564, 218964, 208139, 85637, 196397, 1809, 211224, 72607, 144104, 92576, 119856,
    61319, 39930, 222390, 85867, 76245, 74948, 154697, 223672, 54519, 204189, 10606, 54551,
    208271, 222409, 172338, 116962, 116512, 111369, 82506, 94684, 22568, 163455, 223692, 222653,
    104777, 62257, 37487, 55108, 30451, 2694, 111036, 175338, 221761, 87273, 77592, 214355,
    147571, 221781, 72985, 86643, 147238, 40337, 155045, 34374, 138838, 145910, 41063, 223699,
    182372, 92887, 223724, 221886, 223734, 222477, 81310, 84071, 222619, 205368, 223751, 181601,
    186796, 139902, 221955, 43052, 166358, 197834, 195223, 223046, 223764, 213754, 153295, 222273,
    130842, 114113, 212254, 209988, 222548, 222968, 223248, 195615, 114364, 114397, 223779,
    222814, 57805, 44491, 89936, 222314, 202359, 167090, 223798, 222882, 216012, 213973, 150156,
    222896, 31555, 118893, 127671]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [32215, 25273, 25461, 28495, 115798, 51651, 138003, 25374, 9053, 92721, 154023, 28465, 39247,
    86516, 41018, 157507, 198628, 49559, 203363, 3116, 79683, 33996, 11018, 2155, 29314, 47167,
    211141, 223820, 121687, 223826, 203500, 70948, 59601, 71702, 222626, 185767, 124243, 168990,
    55865, 35339, 53871, 117159, 63481, 174929, 158114, 143493, 91713, 223842, 43585, 177349,
    223865, 223886, 223896, 222586]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [12, 36317, 74550, 95486, 31681, 142195, 58946, 27277, 47146, 207918, 25674, 115847, 102383,
    123765, 28495, 32308, 70320, 222626, 11018, 212109, 172233, 120797, 52600, 212513, 71702,
    33996, 22999, 223912, 188291, 2188, 216325, 212118, 11791, 214206, 123175, 96986, 182135,
    93141, 55949, 122614, 158114, 156815, 223038, 195485, 223865, 16900]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [25273, 74550, 25461, 25252, 27277, 58946, 31681, 28465, 47146, 207918, 95714, 70320, 28661,
    85290, 79683, 158114, 41018, 173655, 46305, 182135, 120797, 47167, 211141, 39405, 121687,
    82917, 70950, 222626, 33996, 124243, 221682, 29504, 223912, 212118, 214206, 30203, 180421,
    54599, 116292, 123175, 96986, 183725, 53871, 117159, 97321, 208774, 82700, 223920, 159075,
    223940, 186848, 195485, 78727, 215561, 222586]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [25273, 74550, 27277, 28495, 95486, 115798, 138003, 25374, 47138, 207918, 9053, 92721, 52528,
    8409, 102383, 223954, 49559, 41018, 173655, 101683, 198628, 222626, 11018, 223971, 22474,
    29314, 47167, 211141, 93352, 70948, 1890, 59601, 212513, 71702, 33996, 32919, 110441, 40033,
    212109, 223912, 188291, 2188, 83540, 212118, 11791, 75383, 214206, 10565, 120297, 54597,
    116292, 96986, 35339, 142550, 213686, 117159, 174929, 34353, 120797, 91713, 30697, 82700,
    223852, 223989, 224004, 195485, 223865, 16900, 210077, 223896, 222586]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,4,4) (2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,4,4) (2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,4,4) (2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (0,4,4) (8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (0,4,4) (4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (0,4,4) (2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo3.R01.PosX
