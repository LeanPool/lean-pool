/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R01Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R01.PosX
/-- Packed bitset 0 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask0 : Nat := sunMask% [
  "g288/4c547c8000fc02022e3f232e20422cg12/89cfbc8ac8aeddfcec08816cg12/232f2effffff4f826c8",
  "0002cc4546c1ff02f44446fffffff90a12d8e406c111f3d4ff4744f44f46f66666f66667f46744f44ecfff",
  "fff4fff744f4fff5ff46cg18/6fefe64f44656f4464ff4464efef664ff465ff44efffffffcf65654f4f6c4",
  "f4564091cb42222f611f1b52a23a6e802a60800a4fffffff10ff4f248a654f4e4g18/bbafae8018a6c88ae",
  "cfffffff554e498faad0800afffffffa223a70442a44040e40c1035ffffffac04a43f22663d13352e2226f",
  "fffff0c0f348e80265cf4648c0024g12/bfafbefc88ad4c0064ffffffff44646efff7fc80ag13/0c50265c",
  "4664fa3636ff22fef23226fefe66f2f2a6ff2226fffffff22f36f62226f6fe6ef22236g13/32fa6fffffff",
  "2f2fff222aef66666f2ff27f2222ffffffff22f27f76227f6666608f0f40101fc0208f4g12/08f0fffffff",
  "f402ffc0f41f655fdf50000f4g12/2b2ff60000ff6402f4c000f4e666f60ff4f50000ffffffff8201ff044",
  "0ff0003f4ffffffaf08fca36226ff2226a00364g12/e6ff7fa20026fdfcedaf88bcg12/a32f26a80024e80",
  "864e44464f54466a0f025g12/a00135b55135ac202c4810ff0000ff00502f6e666f2002ff0a002ffffffff",
  "02f3f26402fd4f46f0000g14/33bf3f00002ff0126f800fffffffff02f4af1010afffffff800f2fffffff4",
  "0802f8a99fc8889fc88c9aebaabaeac8bad88a9acffffff888fbccecdeedcfdfc8889bcg12/afafae8889b",
  "fd999fd9999bdffffff88f9af9999bfffffff8889adaeebae888fac8c1034a2ffffc8002faa22ffa00634f",
  "a2226ffffffb00f34ffffffd4f46c80012g13/a32f268f88acc0086c800024d4f46480f22f82002g13/844",
  "02f84002e8898bc9999fd88f8acffffffecdeec9999bdffffff889ffc9b99bffcfcec8898fdg12/abbfaf8",
  "898adeabaee889caccddcec88f8ad8898afffffffc899afacd8bc889aec8f1036g12/af723ff88fae88f42",
  "7ffffff804f37e22226f4f4f6g18/a3aff6c00426c000f6810026d4446688f8af800f2fffffff840127e67",
  "32680f026ffffff4800f42800e42b2f262802f4080024ffffff084ff40a80a65cf464f888acg12/2b2fa60",
  "810f4ffffffcf4464cc44ff0df0254cg10/a801250c60258a00f4g12/15f5777ff77731f7f719ff37fffff",
  "f11ff3713f5ff7ff77799fdg14/33ff3719ff3751f5f7fffffff7f77711f537g18/95f53791ff372810740",
  "8f0f4080f642b22666e5764180064ffffff888ffc0a006f5cfc6f0a2064g12/2f2f6fffffff4e4464882f7",
  "4fc47f508f275g13/801658ff8ecg18/19ff757f7f77393f75g12/113f75133f7f55ff7591ff75g13/77f7",
  "799bfff513fff91ff75f77f7711ff75g18/157f7f313f774cff7cf444fc464f6cfeee6ef44f6c5d557dfff",
  "fff444f7ccfcfef54f46cf4446cg12/776f6e44447f54546ccccdeec4446c4ff46d44f46fffffffc4456d4",
  "4f46e44456c8f98bc8a88fc8c88acaaaaffecceff8889bcffffffabafbeca88aeffffffc888fcg12/abafa",
  "e8888acf888ec8888acddddfd98f8af888fffffffffaaabaf8cc8ac99f9bd2a32b6222ff62232a62a22a62",
  "22fe6aabaeefffffff22fb62323a677f6e62222f7g12/232fa62f22a6fafafeb333b7efeee622f2a72f22a",
  "fffffffa2ffa72ff2a662f2a66ff4741808f4000164af226f644664080064ffffff002f748a88eff4f4640",
  "04064g12/273f6f40806ff888ec900064c456f400f0f5001f6ffffffff0ff6544406c000064ccdcfc88f8f",
  "f999fbdbbbbbfa88aac8888acffffff898ffc8f88aedcfcec8888acg18/8a88afca88ec8898adccccffdcf",
  "cedc888affffffff889adaeeaffa888ac8ff434ffffff6ff824ffffff2ff2241ff024g12/0ff0265ff46c0",
  "ff0f4g12/2fffa61ff137fff0648ff0a4cff4f4ffffff0ff02fffffffaff9a50ff0242ff2660fff3600f1f",
  "60000262a632f2202a6090026ffffff000f3f8f88ae74f5f60208f6g12/2f2f26000226c888fe800026fc4",
  "4f600f42781802ffffffff62f27266226001026fc9f3cf00ff4f44f66fa2f2ff00f24f80f2cg14/0f26f4f",
  "f6cf11f75g13/32fa6f00f2ff00f64f10f24g25/82f25f44f24f68f24381034020ff40000242a233e20026",
  "c2aa024ffffff222f3e13933754f564000064g12/afafaf111535480064898faecff46f08f2b5g12/80012",
  "5c44464004024081034ffffff000224fa2ff62a222698f8ecffffff804f3d820026fcfcfc113135g12/233",
  "f26000026515975c40c24c454e544f4e540f02fffffff8501250440a60000248898bc1111f500f5242a632",
  "62002250800a4ffffff000f34960f2754f46c0000f4g12/232f26c888fef81064800024ffffff44f465008",
  "82ffffffff08125144824f402240f18340088f42f4024ffffff218224080024ffffff222f368f012654f46",
  "48a88eg13/232fa600002f69f07480002cc4566400f02511113fffffff8889ad044034003f24"]

/-- Packed bitset 1 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask1 : Nat := sunMask% [
  "g288/4c547c0000fc00002c2f222e20022cg12/888fbc8a88aedcfcec00002cg12/232f2effffff4f006c8",
  "0002cc4446c0ff02d44446fffffff80012d04402c111f3d4ff4744f44f46f66666f66666f46644f4464fff",
  "fff4fff744f4fff5ff464g18/6f6f664f44644f4464cf4464ef6f664ff465ff446fffffffcf45654f4f644",
  "f44640810b42222f611f1b52a22a62002a40800a4fffffff00fb4f200a654f4e4g18/abafae0000a4c888e",
  "cfffffff444e488f8ad0000afffffffa223a70440a40000a40c1034ffffff0c00242e22263d13352e2226f",
  "fffff0c0f340e00265cf4640c0024g12/afafaefc88ac4c0064ffffffff44646efff7fc002g13/0c40244c",
  "4464fa3236ff22f6f22226fef666f2f226ff2226fffffff22f36f22226f6f666f22226g13/32f26fffffff",
  "2f2fff22226f66666f2ff27f2222ffffffff22f27f66226f6666608f0f40000f40000f4g12/08f0fffffff",
  "f000ff40f00f655f5f50000f4g12/232ff60000ff4000f48000f4e666f60ff0f50000ffffffff8001ff044",
  "0ff0000f4ffffffaf00f4a22226af2226a00224g12/e6ff7fa20026fcfcecaf88acg12/a32f26a00024e00",
  "064e44464e44464a0f025g12/a00125b55135a000240810ff0000ff00002f6e666f2002ff08002ffffffff",
  "00f3f02002f54f46f0000g14/333f3f00002ff0006f800fffffffff00f02f00002fffffff800f2fffffff0",
  "0002f8899bc8889fc8889acaaabaea88bac8889acffffff888fbccecdeedcfdec8889acg12/abafae8889a",
  "fd999fd9999bdffffff88f9ad9999bfffffff8889adaeebae888fac881034a2ffff80002faa22ffa00224a",
  "a2226ffffff800f34ffffffd4f46480002g13/a32f268f88acc00064800024c4f46480f02f80002g13/844",
  "02f8000248898bc9999fd88f8acffffffecdeec9999bdffffff889fbc9b99bfdcfcec8898fcg12/abbfae8",
  "898aceabaee8898acccdcec88f8ad8898afffffff8899ad8cd8ac8898ac8f1036g12/af222fa88fae88f02",
  "6ffffff800f36a22226d4f4f6g18/a32ff6800026c000f6800026c4446688f8af800f2fffffff800127a66",
  "22680f026ffffff0800f40800242a2f262802f4080024ffffff080ff40a00265cf464f888acg12/2b2f260",
  "800f4ffffffcf4464cc44ff08f0254cg10/8801250c40240800f4g12/11f5377ff77731f7f719ff37fffff",
  "f11ff3713f5f777f77799fdbg13/33ff3711ff3751f577fffffff7f77711f537g18/15f53711ff37081074",
  "08f0f4080f642a22666c4664080064ffffff888ffc0a006f5cf46f080064g12/2b2f6fffffff4c4464880f",
  "64fc44f408f065g13/801658ff8ecg18/11ff757f7f77313f75g12/113f75133f7755ff7511ff75g12/777",
  "f7799bffd513f7f91ff75f77f7711ff75g18/157f7f113f754cff7cf444fc444f6c6e666e644f6c5d557df",
  "fffff444f7c4f4f6e54f46cf4446cg12/676f6e44446c44446cccccecc4446c4ff46d44f46fffffffc4456",
  "d44f46c44446c8f98bc8888fc8888acaaaafeecceef8888acffffffaaafbe8a88aeffffff8888fcg12/aba",
  "fae8888acc888ec8888acddddfd88f8ad888fffffffffaaabaf8cc8ac99f9bd2a32b6222ff62222a62a22a",
  "6222fa6aaaaaefffffff22fb62222a676f6e62222a6g12/232fa62f22a662f2e6b333b7ef66e622f2a72f2",
  "2afffffffa2ffa72ff2a622f2a64ff4740000f40000642f226f644664080064ffffff000f748a88ee54f46",
  "4000064g12/232f6f00006fc888ec800064c444f400f0f5000f6ffffffff0ff65044064000064ccdcfc88f",
  "8ff999fbdbbbbbfa88aac8888acffffff888fbc8f88aedcfcec8888acg18/8888afc888ec8888acccccefc",
  "cfced8888affffffff889adaeeafe8888ac0ff034ffffff0ff024ffffff2ff2240ff024g12/0ff0265ff46",
  "40ff0f4g12/2fff261ff135fff0648ff024cff4f4ffffff0ff02fffffff8ff1250ff0242ff2260fff3600f",
  "0f60000262a222f200226080026ffffff000f3f8f88ae54f4f60000f6g12/2f2f26000026c888ee800026f",
  "444f600f02700002ffffffff22f27266226000026f81f34f00ff4f44f64fa2f2ff00f24f80f24g14/0f26f",
  "4ff64f11f35g13/32f26f00f2ff00f64f00f24g25/00f25f44f24f00f24081034000ff40000242a2226200",
  "224080024ffffff222f3613113754f464000024g12/abafae111135400064888faccff46f00f025g12/800",
  "125444464000024081034ffffff000024fa2ff622222688f8acffffff000f34020026dcfcec111135g12/2",
  "32f26000024511175800024c4446444f46500f02fffffff8001250440240000248898bc1111f500f0242a2",
  "226200224080024ffffff000f34020f2654f4640000f4g12/232f268888fcf00064800024ffffff44f4650",
  "0002ffffffff00125044024f000240f10340000f40f0024ffffff200224080024ffffff222f360f002654f",
  "4648888ag13/232f2600002f40f064800024c4446400f02511113fffffff8889ad044024000f24"]

/-- Packed bitset 2 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask2 : Nat := sunMask% [
  "g288/4c547c0000fc02022e3f232e20422cg12/89cfbc8ac8aeddfcec00016cg12/232f2effffff4f026c8",
  "0002cc4546c1ff02f44446fffffff90a12d06406c111f3d4ff4744f44f46f66666f66667f46744f44ecfff",
  "fff4fff744f4fff5ff46cg18/6f6fe64f44656f4464ff4464ef6f664ff465ff44efffffffcf65654f4f6c4",
  "f4564091cb42222f611f1b52a23a66002a60800a4fffffff10ff4f248a654f4e4g18/bbafae0018a6c88ae",
  "cfffffff554e498faad0000afffffffa223a70442a44040e40c1035ffffff2c04a43f22663d13352e2226f",
  "fffff0c0f340e00265cf4640c0024g12/bfafbefc88ad4c0064ffffffff44646efff7fc00ag13/0c50265c",
  "4664fa3636ff22fef23226fefe66f2f2a6ff2226fffffff22f36f62226f6fe6ef22236g13/32fa6fffffff",
  "2f2fff222aef66666f2ff27f2222ffffffff22f27f76227f6666608f0f40101fc0208f4g12/08f0fffffff",
  "f402ffc0f41f655fdf50000f4g12/232ff60000ff6402f4c000f4e666f60ff4f50000ffffffff8201ff044",
  "0ff0003f4ffffffaf08fca36226ff2226a00364g12/e6ff7fa20026fdfcedaf88bcg12/a32f26a00024e00",
  "864e44464f54466a0f025g12/a00135b55135a4202c4810ff0000ff00502f6e666f2002ff0a002ffffffff",
  "02f3f26402f54f46f0000g14/333f3f00002ff0126f800fffffffff02f4af1010afffffff800f2fffffff4",
  "0802f8a99fc8889fc88c9aebaabaeac8bad88a9acffffff888fbccecdeedcfdfc8889bcg12/afafae8889b",
  "fd999fd9999bdffffff88f9af9999bfffffff8889adaeebae888fac8c1034a2ffffc0002faa22ffa00634f",
  "a2226ffffffb00f34ffffffd4f46c80012g13/a32f268f88acc0086c800024d4f46480f22f82002g13/844",
  "02f84002e8898bc9999fd88f8acffffffecdeec9999bdffffff889ffc9b99bffcfcec8898fdg12/abbfaf8",
  "898adeabaee889caccddcec88f8ad8898afffffffc899afacd8bc889aec8f1036g12/af723ff88fae88f42",
  "7ffffff804f37e22226f4f4f6g18/a32ff6c00426c000f6810026d4446688f8af800f2fffffff840127e67",
  "32680f026ffffff4800f42800e42b2f262802f4080024ffffff084ff40a00a65cf464f888acg12/2b2fa60",
  "810f4ffffffcf4464cc44ff0df0254cg10/a801250c60250a00f4g12/15f5777ff77731f7f719ff37fffff",
  "f11ff3713f5ff7ff77799fdg14/33ff3711ff3751f5f7fffffff7f77711f537g18/15f53711ff372810740",
  "8f0f4080f642b22666e5764180064ffffff888ffc0a006f5cfc6f0a2064g12/2f2f6fffffff4e4464882f7",
  "4fc47f508f275g13/801658ff8ecg18/11ff757f7f77313f75g12/113f75133f7f55ff7511ff75g13/77f7",
  "799bfff513fff91ff75f77f7711ff75g18/157f7f313f774cff7cf444fc464f6cfe6e6ef44f6c5d557dfff",
  "fff444f7c4f4fef54f46cf4446cg12/776f6e44447f54546ccccdeec4446c4ff46d44f46fffffffc4456d4",
  "4f46e44456c8f98bc8a88fc8c88acaaaaffecceff8889bcffffffabafbeca88aeffffffc888fcg12/abafa",
  "e8888acf888ec8888acddddfd98f8af888fffffffffaaabaf8cc8ac99f9bd2a32b6222ff62232a62a22a62",
  "22fe6aabaeefffffff22fb62323a677f6e62222f7g12/232fa62f22a6f2fafeb333b7ef6ee622f2a72f22a",
  "fffffffa2ffa72ff2a662f2a66ff4741008f40001642f226f644664080064ffffff002f748a88eff4f4640",
  "04064g12/273f6f40006ff888ec900064c456f400f0f5001f6ffffffff0ff6544406c000064ccdcfc88f8f",
  "f999fbdbbbbbfa88aac8888acffffff898ffc8f88aedcfcec8888acg18/8a88afca88ec8898adccccffdcf",
  "cedc888affffffff889adaeeaffa888ac0ff434ffffff6ff824ffffff2ff2241ff024g12/0ff0265ff46c0",
  "ff0f4g12/2fffa61ff137fff0648ff0a4cff4f4ffffff0ff02fffffffaff9a50ff0242ff2660fff3600f1f",
  "60000262a632f2202a6090026ffffff000f3f8f88ae74f5f60208f6g12/2f2f26000226c888fe800026f44",
  "4f600f42701802ffffffff62f27266226001026fc1f3cf00ff4f44f66fa2f2ff00f24f80f2cg14/0f26f4f",
  "f6cf11f75g13/32fa6f00f2ff00f64f10f24g25/02f25f44f24f68f24381034020ff40000242a233e20026",
  "c2a2024ffffff222f3e13133754f564000064g12/afafaf111535400064898faecff46f00f2b5g12/80012",
  "5444464004024081034ffffff000224fa2ff622222698f8ecffffff004f3d020026fcfcfc113135g12/233",
  "f26000026515975c40c24c454e544f4e540f02fffffff8501250440a60000248898bc1111f500f5242a632",
  "62002250800a4ffffff000f34160f2754f46c0000f4g12/232f26c888fef01064800024ffffff44f465008",
  "82ffffffff08125144824f402240f18340008f42f4024ffffff210224080024ffffff222f360f012654f46",
  "48a88eg13/232fa600002f61f07480002cc4566400f02511113fffffff8889ad044034003f24"]

/-- Packed bitset 3 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask3 : Nat := sunMask% [
  "g289/dfffffffcg15/6g23/efffffffefffeddg15/7eg11/ag10/6g29/eebg14/efddg16/dg65/efffffff",
  "ffefeg11/eg12/dff7g29/6fffffefdeg23/cff7ffeg22/efffefbbffeg25/afffffffffbfffff6g14/bg1",
  "4/bg32/dff7g32/bg17/dg11/bg14/7g13/bffffffefffffffffefefff7g25/eg63/ebbg17/bfffffffffd",
  "fbfffdddg41/bff77g22/efeg51/77g18/dg11/bffff7g36/dg16/7g12/bg10/dg24/dg39/77g29/efeg20",
  "/77g12/dg21/bfbbffffffffbfdg22/ddg11/bg28/efffffefffffddg15/efffffbfbfffff9g21/bfbg15/",
  "aeg28/beg43/dg20/bfabg15/cg10/beag15/beeg16/dfdg14/ecg25/9fffefffffdfdg14/efffffbffbff",
  "eg14/dffffffffbffbg44/effffffccg22/efeg26/efefffffffffeg12/cedfffffffffeg13/dffeeg16/e",
  "dfcffffffffafffffedfeg33/ddcg22/bg15/edg58/7fffff77g23/7g28/7fffff7g18/7g28/b7g12/bfff",
  "eg11/afbeffeeg23/efffffefeg32/efeg10/eg28/affag26/7fffff7dg29/7fffff7g28/7g12/7g28/77g",
  "11/dffffffeeg11/eg35/eg34/dg42/eg10/bfffffdg11/bg40/dddg22/bfffff9g21/bfbg15/bg37/eg24",
  "/bg28/eg23/eg11/eeffffffffbg25/ddffffffffag32/dfffffffffdddg14/efffffefebffffcffffffff",
  "fedg10/bg17/efebg15/dfdg15/dg25/9g11/dg20/bfbbg17/dg11/bg11/dg65/cff7ffeff7ffcg14/6fff",
  "ffbg17/effdffffffffbffeffffffffbfffffeffeg15/dg10/befffffedeg23/afffefffffedeg20/bfbbf",
  "fffbg10/cg12/bbg27/dfffffdeg10/ebffffeeg28/6fffffdg17/7effff7afffffag59/dfffffffff2fbf",
  "ffecdeg21/7fbff7g29/b7bfffefdg12/dg26/eeg30/bfffeeg23/efbffffffff7dfdg15/7g10/7fdg10/4",
  "fdg11/bg14/aeebg32/67feg21/6g11/eg16/efeg34/eg34/eg48/efeg26/efffff6g41/76efffffffff"]

/-- Packed bitset 4 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask4 : Nat := sunMask% [
  "g313/7g35/eg17/7g23/6g29/eg16/eg95/eg29/7g29/6fffffeg29/7g29/eg47/7g174/efffff7g89/eg4",
  "67/dg47/eg22/eg35/bg17/ag29/beg64/bg18/dg10/bg18/eg17/dg17/cg29/eg22/eg35/bg54/dg77/dg",
  "47/dg10/bfffffeg36/dg40/edg58/7fffff77g52/7fffff7g18/7g58/bg113/bg29/7g36/7fffff7g41/7",
  "g28/77g11/dg203/dg70/bg137/bg35/ag42/dg16/eg24/dg10/bg17/eg36/dg58/bg113/7fffff7g90/dg",
  "10/bffffffeg29/eg28/bg18/cg119/7fffff7g83/cg58/bg120/dg70/ag35/eg36/eg16/eg36/eg34/eg4",
  "8/eg28/eg48/eg10/"]

/-- Packed bitset 5 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask5 : Nat := sunMask% [
  "g351/dg28/eg41/eg18/dg161/eg23/eg34/bg162/dg154/bg191/bg287/bg95/bg90/dg22/eg29/ag17/e",
  "g18/dg95/dg64/eg24/eg53/dg23/dg23/cg17/eg35/eg22/bg203/bg17/bg71/eg42/eg161/eg11/eg113",
  "/eg178/eg77/eg11/eg36/dg76/eg47/eg204/eg11/dg41/dg29/eg35/eg35/eg52/bg47/bfffffeg59/bf",
  "ffffeg71/bffffffeg58/bg120/dg41/dg28/eg36/eg250/efffffffff"]

/-- Packed bitset 6 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask6 : Nat := sunMask% [
  "g297/cg140/effdg92/eg26/dff7g29/6fffffeffeg56/eg41/bfffff6g29/bg86/dg191/dg536/bg17/eg",
  "29/bg65/bg29/bg38/dg74/bg20/dg143/dg23/dg20/effcffffffffafffffeffeg35/eg38/eg59/7fffff",
  "7g59/7g77/bg290/eg113/eg269/effffffffbg35/ag65/eg17/eg11/bg17/eg215/7ffeg20/bg17/effdf",
  "fffffffbg11/bfffffeffeg26/bffffffffeg278/3ffffffffeg56/bg83/eg35/7g44/dg26/eg35/7g125/",
  "eg77/eg59/"]

/-- Packed bitset 7 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask7 : Nat := sunMask% [
  "g289/dg23/6g35/eg41/6g29/eeg269/ag173/bg16/efffff7g89/ebg191/bg82/dg156/bg47/bg40/dg54",
  "/bg46/eg66/eg16/cg11/eag16/eeg16/dg17/eg221/dg47/dg53/dg41/dg186/bg17/bg184/7g41/7g29/",
  "7g11/dffffffeg305/eg77/eg142/dg30/eg304/dg11/efffffeg35/eg41/cg41/dfffffdg11/ebffffeeg",
  "34/dg23/7eg77/bffffeg59/7g47/eg71/dg41/5g30/eg70/eg53/eg161/7g10/"]

/-- Packed bitset 8 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask8 : Nat := sunMask% [
  "g290/577ffffaffff6f7efffbfffff66eg17/cfffafeffffffff8b6cg26/efefff33ffffdefcffff6fff4e",
  "7fffffffffb3fdffcfecff1f7dfff5fffff6f7ff7676ffffefff7676ff54ecg11/4g44/55edfffeeefffff",
  "effff6fff5eg16/5f7dffddfdff5dbfffe2f7fff1b7ffebaffffaaeff55g13/6fffefeg32/d8a6ffcfefff",
  "ffffffdfffffffafffcg11/73f7ff6fe6fff6e7g16/b4ffffefffff37ffff76g11/4ffff3g11/26g22/adg",
  "17/eg28/efffff65ffffffffe3ffffbbbfffffeffff3b7ffefeeg11/6ff33beg44/23aefffffeffff2fff6",
  "f7fffffffff3fffff6767ff6767fffffffff7ffff5cf5g15/5g13/cfff7g10/5cf4g21/6ffff5ff5ff76f6",
  "g26/55fffff5g24/36ffffeffffffeg34/bcg22/64fffff5ffff67fffffeffff2g23/75ffff2dff33g22/3",
  "fffff676g16/33fffffffff6g23/a32fff7fffff3g13/afff7g23/a33fffdg14/effbfefffbfbfffffecg1",
  "1/cfffffeffffffff9fbdg20/9fbfffdffdffbfbg11/afffdg23/bfadffb3bfffffffff003fffaaffff373",
  "7ffeefeg11/6g14/093g21/98beffcdfffff236fffcfeffff7fff4e7g15/46ffff00bg10/bfffffdbcg15/",
  "dfdg11/cfffbbg10/9fdg21/9bdffffefffffaefffdfeffffag16/bfffffdfdffffefff1f3g16/ebfffafa",
  "efff467g11/7ffb63eg32/8426fff5f7ff2626fffdffffffafffff7fffffffff7ff7ff7766fffd27ffffff",
  "ffe2f7ff00fdffafefff62ffff4f65g11/7ffbag10/89edg20/90f5ffffffffeeefffccffffff6g15/5dfd",
  "ff7575ff00f5g15/577fffffffff7f7fffff7g11/7g40/77fff5f7g16/7g22/577ffff77fff77ffffff7ff",
  "bf74ffbfffff7766ff6464g11/cff3f7fffffffff2864g26/6de5ff2f76ffeffdffff7g16/1f5fffcecg22",
  "/77ffffffff3f77g17/7ff3f7g11/77g34/7g11/7g21/7f7fff3f77ffff7fffe6ffffcf7cffeeefffef6ef",
  "fd57g12/cg14/eeg22/c47ffff5edffefeg16/eg11/7fffff46effff6dfffdffffefffffafbdffffffffee",
  "ffffedfdg14/babeffffffffb8fdg20/a8ffffededffbaaefffffdffffbfffeg17/eefefff9bdff7fffffe",
  "fffffffb6ffffffff2fe6fffefeg14/3fbeffffffff2af7g20/eeg10/3bf7ffeefeffffafff6eg13/7fffe",
  "e6fffaa7ffffffffeff7ffff74ffffffff6f66ff65e6g50/e56g18/cffffffff7f7g15/656eff6767fffff",
  "ffffeffff9fbdffffbfffeeefffcdecg11/dffbebeffffffff8cg22/8dbfffcdedffbebg16/eg10/bfffff",
  "eefffffcbdfffd7g10/a36fffffffffa26fffc64g15/abeg33/937fffffffffaa6fffcfdg21/9fffffe6ff",
  "ffb77fffffffff7f7ff7676ffffafff36e6g32/3ef6g32/366eg15/e7g16/666ffff27ff9g11/df77ffafb",
  "fffeff6ffcf6cg26/9f75g26/cfedffaf26g26/bff7ffcf64ffcf65ff777ffffff7ff7236fffbffff766ff",
  "ff676g15/33g34/7f7ff7fe7ffffbffffeg29/666ff7e67g14/e776ffefffff6f66fffffdg15/77effffff",
  "ff7f7g27/5ff5ff6f67ffdg13/7fffffffff77f7ff67f6ff4765g15/73effebafff222ffff7eg12/eff3f3",
  "fffffffffabfeg20/aafeff77ffff222eg10/7fffeg11/b3ffff7ffffff22fff5dfffffeffff4ff4ffffff",
  "fff7ffff44e4g11/7ff77g10/cceg21/dceffff5f5ff7ffeffdefcffffeg21/44f4ff7fe5"]

/-- Packed bitset 9 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask9 : Nat := sunMask% [
  "g290/77fffffeffff7g12/7g23/eg11/bg28/eg41/efffff3g17/77g10/7g65/5g41/5g24/5g11/eg23/eg",
  "34/dfffffeg23/eg11/77ffff7ffffff7g173/3g23/3g83/7ffff77g53/7g11/cg65/5g160/3g83/afffff",
  "7g71/bfffffbg59/9fffffdg47/bg17/ecfffffeffffbg36/9g52/eeg16/eeffffaag17/dg35/bg11/9g41",
  "/dg29/dg34/eg24/6g53/dg28/77g16/eeffffccg10/eeg58/9g17/eg30/dffffaeg17/7g11/7g107/5g28",
  "/bfffff77g64/6g42/eg34/3g107/7fffff7g11/efffffdffffffeffffeg108/cg178/ag77/eg12/eg17/e",
  "fffffbg28/6g59/eg47/65ffff6g162/eg11/eg23/eg53/dg29/eg23/6g10/36g35/eg71/6g28/bfffffeg",
  "65/eg41/efffffeg17/77g11/eg23/bg83/effff7eg16/e7g10/eg65/dg41/efffff77g17/7g10/36g58/a",
  "fffff7g23/eg11/bfffff7ffffffefffffdfffffeffffeg12/7g23/7g11/cg70/65ffff7fff"]

/-- Packed bitset 10 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask10 : Nat := sunMask% [
  "g290/77g17/bfffffefeg17/efffag11/bg34/b3fffffefeg21/7ffffefeeff3ffffff7fffffff7fff67ff",
  "fffefffff76g17/6g45/7efffffeffffffeffffeg33/7g12/5ffffefeffffeeeff5dg52/dfffffcg11/dff",
  "fffffeg15/77ffffefeg35/37ffff76g11/4ffff7g35/bdg53/7g22/eg12/eg11/eff7ffeg53/effff6fff",
  "ff7fffffffff7fffffff67ff6ff7g160/7g47/bdg29/7ffff67g10/2g23/75g170/bfefffbfbffffffdg11",
  "/cfffffeg34/bg11/bg11/ag33/bbg10/00ffffaaffff37f7ffeefeg11/6g15/bg22/dfffffedg11/cfeg2",
  "6/77ffff00g37/dg11/cg17/dg28/efffffbffffdfeffffag22/dfdg39/c77g11/7fff67eg32/df77fff5f",
  "7ffe667g10/efffff7fffffffff7ff7ff7766fffff7g14/00ffffafefff77g22/beg11/bg22/dg11/eeeff",
  "fccffffff6g15/ddffff757fff00g149/77ffffff7ffff7fffffffff7766ff6e76g11/eff3f7g10/b77g26",
  "/6fe7ffaf77g10/7g179/7g11/7ffffeffffff6ffffd7g58/dffffffeg34/c6g177/aff6fffffeg14/bg47",
  "/bff7ffeg26/7fffff6fffff7g26/6ff6ff6df6g71/cg26/65feg154/7g10/a7g10/afefffe7eg52/3g10/",
  "bbffffcg23/dfffffe6ffffbg24/afff36eg69/b66g34/66fffffffffbg11/dfffffafffffeff6ffdffdg2",
  "9/5g32/efe7g29/7ffcfefffcff7g304/7fffffefffe6eg64/7ffffe66g28/7g11/effff7g11/eg17/6ef6",
  "g14/7g56/eg26/6efefffff7"]

/-- Packed bitset 11 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask11 : Nat := sunMask% [
  "g290/77fffffag11/bg29/eg10/ebg28/eg11/deg23/3ffffcfffffdg162/5ffffeg30/eg34/dg17/dg23/",
  "77g11/eg155/bg41/3g83/7g23/eg35/7g11/eg227/bg137/bg160/64ffffeag40/6bg41/cg11/eg16/66f",
  "fffe8g11/bg41/bg11/bg41/dg23/bfffffdg10/7g48/6g53/dg28/77fffffdg16/ccg47/bg22/dg17/ceg",
  "22/dffffffdffffc8g196/7g41/6g11/eg24/bfffffeg142/7g17/efffffcfffffeeg40/eg30/dg41/cg16",
  "/efffffeg78/dg40/effffff9ffff7g47/7g11/6ag40/eg12/eg17/efffffbg10/eg125/65g167/eg89/dg",
  "29/eg22/76g46/7eg71/6g142/efffffeg311/eg29/7g11/eg29/77g40/7ffffffag16/cg35/77g10/cg23",
  "/dffffffdg40/65ffffffff"]

/-- Packed bitset 12 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask12 : Nat := sunMask% [
  "g290/77g10/effffffbg41/bg28/eg12/eg34/3g29/7g65/5g23/dg29/5g12/bffffebfffffag23/eg34/d",
  "effffeg11/dg11/cg11/77g316/dg113/dg245/efffff7g47/efffffdg17/bfffffbg59/dfffffdg23/dg3",
  "0/bg10/8affffeaffffbg36/bg22/dg53/aag148/dg18/effffeg24/6g41/7g58/efffff8effffafffff66",
  "g58/d6g16/ceg34/26g29/7g130/bfffffbfffff77g64/6g36/7g166/efffffdffffffeffffeg59/c6ffff",
  "f7g35/7g184/ag23/bg36/eg16/eeg11/eg23/ag28/6g59/e7g52/67g16/9g12/eg22/bg66/eg23/eg17/e",
  "g11/eg142/36g89/eg46/bfffffeg113/eg317/36g22/bg12/bg23/affff77g47/ag16/cg12/7g22/77g35",
  "/efffff7g11/eg38/"]

/-- Packed bitset 13 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask13 : Nat := sunMask% [
  "g290/76fffffafffff7ffff37fffff7g22/eg11/abg28/ag12/dg22/b9ffffecffffbfff7fffffefffff6f",
  "67ff6f77ffff77g20/ef6g39/6f7ffffff7ffefeg11/eg11/7dff6f6fffefeg18/5ffef77ffef76g22/eeg",
  "32/af3fffefag33/bf33ffef76fffffeff2f33ffffffffef67ff3fbfff7f77g22/a3ffffffffbf2bg22/bg",
  "17/edg10/abg22/eg12/bg17/7g23/3g11/bg35/3g35/7ffffffff6g11/effcg32/6ff7ffffffff7ffeg20",
  "/6fffff6ffffffff6g29/7ff6g155/6f32g14/6ff6ff6ff6g20/6f66g32/7f3fffff7g21/bffag10/3ffff",
  "fffffeffaffffffffafffffefffffffbg27/eg35/afffffffbg21/bfbg15/efffffefbfffffffffbfffffe",
  "f64ffaf36ffff77g32/bfabg20/afffffeg14/dffffffffbfaeg14/ef66ffafaafffffeffbffbffeffcfff",
  "fffffeg23/bffbffffffffbffag20/bg14/efffffdg23/bfffffcffefffffeff2g14/bf77ffffeg21/ef22",
  "g47/3fffffdg26/ef77ffaffbffffffffefeeffffecffafffffefeeg22/ag11/aeg22/bg12/effefeg29/e",
  "dffffaeg14/7ff5ff7ff7ff7ff7g20/7g35/7g50/5ffffffffbf3fffag11/af36ffff77g20/af23g38/ef6",
  "g11/eg23/bbffeffeg28/7fffff7g23/3g41/3g41/7g23/effffffeffffeg21/efeg66/eg17/cffefffffb",
  "fbbffbffffffffdg34/bg11/bbg22/bg29/bg18/dfffffbffeffeffbfffffeg13/eg23/afffffffffbfaag",
  "35/bffeg13/eeffffffffbffffffffefffffbg10/efffffffffef7g29/eg33/6feg15/eg29/6f65ffffeg1",
  "47/affeffffffffeffcffffffffeffeg20/affeg32/3g17/effdffffffffbg11/bfffffeffcffaffeffbff",
  "fffbffbffef64ff2f77ff6f66g32/3f2ag20/2f2fffefaffffff2ffffefffffffffbfabg14/6f66ffag19/",
  "6fffff3fffff6g23/3g11/3g23/2fffff2g41/6fffffefff3f7fffffffff7f75ff3f7fff7f76g20/3ff3ff",
  "ffffffbg23/bf7fff7f7g12/dg29/6fffffeffff7eg10/6effff7fffffeeg22/eeg10/7g36/efffffdg11/",
  "eg16/6dffffeeffffffffbfffff6ff7ff2f7fff6f66g20/bf2fffffffffbfag23/afffff7ffffff6g16/ee",
  "g10/bg12/effffffffafffff6fe5g11/7g20/ef67ffffffffbfabg20/afbfff7g35/bfbbffff65ffafffff"]

/-- Packed bitset 14 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask14 : Nat := sunMask% [
  "g291/6fffffeg11/7fffff7g107/eg35/7g74/eg26/dff7g26/5ffeff7ffeff6g23/eg38/eg35/bff7ffef",
  "f6g20/efffff3g86/dg65/7g23/7g83/7g20/eg38/7g32/6g230/7g89/eg38/eg71/ag29/bg17/eg26/dg1",
  "43/dg68/bg20/dg89/eg53/dg56/bg287/affeg68/eg41/effeg173/eg113/eg155/effffffffeg89/eg14",
  "/effffffffbg35/eg65/eg17/eg29/eg167/effeg35/eg32/bg17/effdffffffffbg11/bfffffeffeg23/e",
  "ffbffffffffeg86/bg185/7ff5ff3ffffffffeg56/bg164/dg50/7g11/7g131/eg38/7g32/eg59/"]

/-- Packed bitset 15 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask15 : Nat := sunMask% [
  "g291/7fffffag11/7g41/bg65/bg173/5g35/eg77/7fffffefffffeg155/bg41/3g83/7g59/7g11/eg227/",
  "3g17/7g95/bg23/bg161/5g47/bg41/dg29/7fffffbg11/bg41/bg11/bg41/dg23/bfffffdg11/7g17/7g2",
  "9/6g53/dg29/7g23/cg119/dfffffeg167/7g107/bfffffeg173/eg113/cg11/bg11/dg125/bg65/ag53/e",
  "g23/bg137/5g167/eg35/eg53/dg29/cg23/6fffff7g41/eg71/6g203/3g83/eg347/7g83/5ffffffff"]

/-- Packed bitset 16 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask16 : Nat := sunMask% [
  "g291/6fffffeg152/eg71/6g11/eg29/6g29/eg32/eg77/7ffeff6g59/7ffffffffbg44/dg89/7g83/7g20",
  "/eg35/6ff7g11/eg20/7fffff6ffffffffeg209/eg92/bffeg38/eg35/eg35/bg29/bg17/eg146/7g56/bg",
  "11/bg44/dg41/6g17/7g26/eff6g53/dg29/7g26/bg317/ag41/eg41/effeg173/eg26/eg86/cg143/dg11",
  "/effffffffeg47/bg41/eg14/eg44/eg83/eg32/dg164/eg35/effeg32/3g17/effdffffffffbg17/effcg",
  "26/bg41/bg38/eg14/bg20/eg170/bg32/7g32/bg50/eg164/7g47/bg134/7g83/dffffffff"]

/-- Packed bitset 17 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask17 : Nat := sunMask% [
  "g291/7fffffeg17/7g64/eg41/eg36/7g131/5g11/6g23/eg34/bfffffeg35/b7g185/7g23/3g83/7g59/7",
  "g77/7g160/bg125/bg35/bg95/bg41/edffffbg95/ag17/eg24/dg35/bg53/dg29/dg34/eg24/6g53/dg29",
  "/7g16/eeffffeeg10/eeg35/eg22/bg17/eg30/dg23/7g11/7g107/5g28/bg71/eg35/bffffffeg173/eg1",
  "13/cg10/bbg82/bg29/bg53/eg89/eeg17/eg142/edg167/eg11/eg23/eg53/dg29/eg23/eg11/eg35/eg2",
  "2/bg29/bg41/efffffbfffffeg65/eg41/eg24/7g11/eg23/bg106/eg90/dg28/edg23/7g11/6g58/bg29/",
  "eg11/bg29/eg12/7g23/7g82/e5ffffffff"]

/-- Packed bitset 18 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask18 : Nat := sunMask% [
  "g289/d55g10/eg10/e67g21/efcfffffffffcf5g28/eefffffffffe77g27/e67ffff3g29/7fffff5g53/df",
  "ffff5g23/dg17/7g11/9dg11/dffffbfffffaeg23/cg34/dcfffffeg10/75g10/cg11/67ffff7fffff7g14",
  "9/b7fffffefffefefffefefff6f6ffff7g16/6f7g39/ef6fffffffff677fffffffffeg11/7ffffff77fff6",
  "76fffff5fffdcffffecg36/7fffffffff7f5g27/666fffffffff66g22/645fff66g17/dcfffffeffffbeg4",
  "1/dg21/dd4ffff5cfffffffff5fdg21/455fff777fffe76ffff7g22/6ffffff6g16/6g11/6g23/7effff67",
  "g34/6g11/eafffffdg10/effffffbfffffafffffeg28/dg23/dcffffddg22/ddg11/effffefffffeag17/e",
  "cfffefeffffbeffffeg30/dg22/ecfffffcfffffffffcg11/eeeg15/eeeffffaefffffffffdfdfffefdfff",
  "ffffffeg25/dfffffffffcg29/eg13/dfffffffffcg23/effffffddg17/efffeeg22/ef6g39/c54fffffff",
  "ffc65fffffffffcg11/df5ffff77g15/decfffcccffffbffffe66g21/eg11/cg23/ddcg15/c65fffffffff",
  "dg18/77fffe26g29/7g23/5g41/5g11/7g29/7g21/cdfffffbffffe77ffff5g58/e44fffffffffd77g21/e",
  "4ffffffeg34/3g34/7g29/7g11/77g28/77ffff73ffffdffffffeeffffdffffeffffffefffffdg52/dccff",
  "fffcg21/dg11/eeffffffefffeg156/effffeg12/ag64/efeg10/eg30/efffffefffffffffddcfffcfffff",
  "ffefff666ffff4g16/efcfffffffff4f4g21/5c4g15/477fffffffffddg10/dfffff666fffe26g11/dffff",
  "dg11/bg36/dg22/ddfffffdg21/dg11/dddg10/bg18/eg11/6g23/4g11/4g23/5fffff5g11/5g29/6fffff",
  "6g17/efffefffff636g33/6feg29/efffffffffef7g11/eg27/dfffffdfffffceffffebffffeag34/5g29/",
  "ceg34/ceffffeeffffeag11/efffffeeffffbfffffb6ffffeg54/7ffffeeg11/7g22/e7ffffeeffffe6g16",
  "/efffffbfffff6g22/7f7fffffffffdf7g21/dfffff55g10/5f7g21/5f7fff767fff737fffdddfffffffff",
  "cg12/36g21/7g11/cfdg21/ddcfffe76g21/cg18/7ffff63efffffdffffeeffffeg17/6g18/7g11/cg21/d",
  "fcfffdf4fffffffff4f7fffffffffdg17/666fff67fff"]

/-- Packed bitset 19 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask19 : Nat := sunMask% [
  "g289/d7g22/e6g22/eg42/eg10/e7g28/e6fffff3g29/7g65/7g41/7g35/eg77/7g11/eg11/6fffff7g155",
  "/bg16/efffff7g108/7g17/eg125/7g29/bg82/5g35/eg65/6g30/7g46/eg24/bg40/dg78/bg106/dg47/d",
  "g17/eg35/cg77/eg29/eeg22/eg53/ceg179/bg167/bg71/eg196/dffffffeg10/eg108/eg10/eg174/eg7",
  "7/eg46/dg95/dg30/efffffeg310/efffffeg35/eg41/eg41/dfffffdg11/ebffffeeg34/dg30/eg46/eeg",
  "23/bg184/dg41/5g30/effff73g64/eg30/7g46/eg137/7fffff7ffff"]

/-- Packed bitset 20 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask20 : Nat := sunMask% [
  "g290/7g11/eg11/eg65/eg47/3g29/7g65/5g23/dg29/dg83/dg17/7g11/cg11/7g311/dfffffdg89/7g23",
  "/5g245/efffff7g53/dg17/bfffffbg59/dfffffdg23/dg41/eg11/bg113/ag149/dg23/eg77/7g53/dfff",
  "ffbfffff7g59/dg53/3g167/bfffff7g65/6g11/7g23/7g167/efffffdg71/cg227/ag77/eg65/6g59/eg1",
  "7/7g35/6g17/dg113/dg11/bg173/3g137/bfffffag65/eg47/eg173/eg65/5g77/3g65/7g195/"]

/-- Packed bitset 21 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask21 : Nat := sunMask% [
  "g290/7dg47/eg11/dg28/eg41/6fffff3g29/7g65/5g41/7g36/eg23/eg64/eg11/7fffff7g287/7g12/dg",
  "125/dg160/7g89/7g71/bfffffbg65/dg47/bg24/effffbg36/dg22/eg29/eeg16/eeffffeeg11/dg95/dg",
  "41/dg22/eg24/eg53/dg47/cg17/eg77/dg34/beg166/bfffff7g65/6g42/eg34/3g107/7fffff7g11/eeg",
  "16/eg108/eg178/ag77/eg48/dg53/dg22/eg47/efffffeg12/dg53/dg64/ddg41/eg23/eg53/dg29/efff",
  "ffeg28/beg136/bfffffeg65/eg41/efffffeg23/bfffffbeg113/eg94/dg41/efffff7g29/3eg64/7g41/",
  "7ffffffefffffdfffffeg53/dg70/6fffff7fff"]

/-- Packed bitset 22 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask22 : Nat := sunMask% [
  "g290/7g22/e6g65/eg10/eg66/7g65/7g167/eg11/6g178/efffff6g23/6g53/eg47/deg95/eg59/bg64/d",
  "ffffff7g83/eg16/6g11/7g24/effff67g46/eg24/bg64/dfffffdg155/dg47/dg17/eg35/dg29/eg47/eg",
  "29/eeg22/eg41/cg78/7g281/bfffff7g64/e6g11/7g23/6g167/eg10/eg65/dg42/eg10/eg174/ag64/eg",
  "12/eg46/dg18/efffffeg52/dg17/dg66/bg280/effffffbg76/eg47/dg11/ebffffeag34/5g29/eeg46/e",
  "g174/eg34/dg30/7g10/dg66/bg65/7g136/dg53/7ffff"]

/-- Packed bitset 23 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask23 : Nat := sunMask% [
  "20f822a2227f62f32000092220012f4f44617f19301860260f002ffffff908f0f202402002042ffffff45f",
  "c4642010637333323266f002883cc44ffe88f8bc88a8a0f80020f01028ac8c8aa22fff010405464f6f0084",
  "07555558ef8d8008458421060ffffff32af62000442042440ffffff09f8f0060f402f2f62000049106840c",
  "44474711f5940f0484400416ff44522662f2f226ff232af2222af22f22f6f66ff26f2af3ff73ff23a2ffff",
  "fffbaafbf22f62f22226fffffff23fe2f22232f26bfff62322ff22a2fe6667fffffffe222ff22222f2f2f2",
  "f900002fa2227f00002cf888a800f02cccccef6f492808406c83f0fffffff908f42f0040680214fffffff8",
  "9ff02e64546a22322c6c44e98a88ac54476f04f0a88280fe2322a9f11134e44ff6e66f7f4f4f44645f4444",
  "4f464fdffffffff4fc4f44454f4ffffff54eff44444f6446ff4ffffffcdfcfd4fc5f4f666ff4444fcf57ff",
  "5f444f6644ffc4466f4444ff44f45fc00f4163af2b7f8f89e2ff2b600f016f4f4d69ef89ef4f41640f117f",
  "fffff54ff5600ff1f02f056ffffff01f81602f11633f33700ff1e2ffa37ccfcfee0ff1e00f01611f9172ff",
  "2368884f03a2267f911516a2ae24e45c44c54440ff2c0898cc86e3262ffffff98ff400814f20f2060fffff",
  "f09f8428af5f0aaaaeafa88c8082860cf44746f2f4909004008f0400f0040g144/000f61aaafeff44f6500",
  "ffe1119f71555f750effe1f4cf75401f61ffffff108f61400f6300fff1ffffff23ff63021f712f2f6bf44f",
  "6d2f2f61c54f7de98fe9002f61000f618f8fe9g144/88fcacaafeaffcfcfe8cff8c88fc8dcffccc8efc8c8",
  "8fc8cf8fd8cffffffbaffae8affaef8fcccffffff8ffc8f8afdfcaefeae99fd9d88fc8cccfcfcf8ff8c8ff",
  "d8c88fc8cfffcecfbaaba6e6677f000104444f4ffffff6f667606ff90008c50531010ffffff988fbf20041",
  "2113151ffffff41f8100f051033fb33f004380f6f11c44ff4711f190020100200110f0410f8bfa8aaafaff",
  "fafae99bfb988afa8ecefec8fffa888afa8c8bfaffffffff8aff88fafaac8ffecffffffcdffec8fbfa8faa",
  "faaa8ffa888afa8cceffce8afa888afac88afb8afafefc4fc446e6fe7ffffff755dd5f77f7f444c4546ffc",
  "444cd4446dc64fffffffcdfcccfccce446c74ffffff45fc45ffffff666e66666f7e446c4fc44c74644f4c4",
  "44c44444c445fff440004012af22ff020010f208540001155df5517f191f0f611f03001ffffff128f01111",
  "513042041ffffff89f8fd530101f6666722222f00a803e6667760ff09dfcccdffffff0f000164f4452af22",
  "7f6f66621f0c820f800f5f77526f082ffffff60f000ffffff3fff01ffffff22f262ffffff6ff80222ffa0e",
  "ff33224f00831ff11e4f47671ff99fff44434f8042ff00022a2222aa227f3ff2266f6e722a22266e66626f",
  "2a222a6f2g12/32af3222a627faaaeaffffffaffbaa62ab2622a23237b33b22ba22e6f67e62ff2a2aaf227",
  "ff7f7ffffffff2f222e2f67f40f00240f80258f20fe5f4517ff9915ff1144ff0cfffffff68f40444f46g13",
  "/5ff10060f003f7f37140f8affffffc44f74640f48262f32048f006f6f6656fc446eff77f6fc44ffffff46",
  "fc5f46fc4457fddd4ffe4446fcf4g12/46fc4f66fc44ffffffcffccc6ffd44eefeee46fc4c46ff46c6fc74",
  "66ff6e46fc4646fc446ffe6effffff3fbb37f4af00f6aef206880044cc4406ff8004ac00g12/1cff0fffff",
  "fff4a84fffffff05f9000e99c026af32148a1804aa00c4cef4fffffff4c80f24a8000f880262af626aaf27",
  "f6efe662afa262af22eeefee66ffe662ff62f6bf22fffffffaafaa66af2262aff2g12/62af2f62af22ffff",
  "fff2ef22e6ff7773bfbb63af2262aff36faf226666666e667ff6f66e6f66ef666666766e66eeffee76e666",
  "66f6f6fffffff6ef666666fe666667ffffff67fe66e76766ffffffe6666e7f7f77e6f676f66f6f66e6666f",
  "6666ffffff2f8af02aea2ff0884021c881248c0064fc45ffffff20cc00e0990affffff309f002f8cf2g12/",
  "a1fff0ffffff22aa226fec4f20ac00f5dd7560ff08ffffff6088002ffc00f2222affafaff00028f001a8f2",
  "222af4446df6f2a8g25/54f6ff8a2e8fffffff5f828f2f32ef2f22af08028f06828f6667ef00f68f888a8f",
  "2222aff0428666e666e6f67ffffff6e66e6f66666ffffff6ff6f6f7f7777e7666ffffff76ef66666676666",
  "6efffffff6ffe66666f6f67e666f666fe676e66e666f7eeffee6666666666666f6fe68f888c6f66e7ff208",
  "40f08844f44c44f4fc40ff0860f86844f5fe4ffffff3f8f848f4c8e3ff2f6g18/2f22b60f108cfffffffff",
  "cfc6f4f8c4f44c44f44c40f00842120002b2227f10f40214f800100084554442fff80018448411002fffff",
  "f11ff402104420330f0ffffff01f8f0230140b3f333410408ffffffd55575731f190f8f800100000f0000f",
  "0f8083b3337f000001220801000005d5f5557f191ffffff541002ffffff108f0f50050f142042ffffff11f",
  "f0212014032232214f208102882d44474f4ff081404001000801ff00264e44f6ee6f7f4e44464e4f474e44",
  "566e66666f4f4ecfecc64f445ffffff74ef4c64ef4f64e444ffffff6ffc4566e74466e6666ce4fcf5fd55f",
  "5fd7565ff6c64e44464e4446ffc4f262e223fbf37f6aff2a62eaf262e22666e6636ffa63fbf33667e22fff",
  "ffff6af32262e2226fef2ffffff27fea2262f32666e66262e2faeefaae66e7f662f2f262ef2272e322f2e2",
  "2"]

/-- Packed bitset 24 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask24 : Nat := sunMask% [
  "f022a2227f22f22000082000002f4f44617f19300840240f002ffffff108f0f000402002042ffffff45fc4",
  "602010233333322222a002802c44476e88f8a88888a0f00020f00028888c82a2267f000404444c4f000405",
  "555558ef8c8008440401040ffffff32af62000442002040ffffff01f8f0020f402f2f62000048002840c44",
  "474711f5900f0400000404ff44422222f2a222ff2222f2222af22f22f66666f26f2af33b73f62322ffffff",
  "fbaafaf22f62f22226fffffff23fa2f22232f222fff22222ff22a2fe6667fffffff2222ff22222f2f2f2f8",
  "00002aa2227f000028f888a800f02cccccef6f082808402c01f0fffffff908f02f0040280204fffffff81f",
  "f02c64546a22222c4444e88a88ac44476e00f0a80000fa222229f11134444ff6e66f7f4f4f44444f44444f",
  "444f4ffffffff4fc4f44454f4ffffff54cff44444f6446ff4ffffffcdfcfc4645f46666f64444fc557df5c",
  "444f4644ffc4444f4444ff44f44f400f0162af237f8f89e2ff2b600f016f4f4568ef89ef0f41640f016fff",
  "fff54ff5600ff1600f056ffffff01f81602f11633f33700ff1e2ffa36ccfcfe60ff1e00f01611f1172ff23",
  "60800f02a2267f911512a22e24c44444c44440ef0c0888cc86a3262ffffff18ff400804f20f2040ffffff0",
  "9f8400af1f0aaaaeaf888c8082840cc44746f0f4808004008f0400f0040g144/000f61aaafeff44f6500ff",
  "e1111f71555f7506ffe1f4cf65401f61ffffff108f61000f6300ff61ffffff23ff63020f612f2f63f44f6d",
  "0f2f61c44f75e88fe9000f61000f618f8fe9g144/88fc8caafeaff8fcfc88fc8c88fc8cccfccc8efc8c88f",
  "c8cc8fc8cffffffbaffae88fc8ef8fcccffffff89fc8c8afdfcaafeae99fd9d88fc8cccfcfce8ff8c8ffc8",
  "c88fc8cfffc8caaaaba6e6677f000104444d4ffffff66667606ff90008410401010ffffff988f9f0004121",
  "13151ffffff01f8100f0110333333f000180f2f10c44f74711f190000100000100f0010f8afa8aaafafffa",
  "fa899bfb988afa8ccefec8effa888afa8c8bfafffffff98afa88fafaa88afe8ffffffcdffec8aafa8aaafa",
  "a88afa888afa8cceffce8afa888afa888afa88fafaf44fc446e6e67ffffff555dd5777f77444c4446fcc44",
  "4cc44445c44ffffffdccfccccccce446c44ffffff45fc44ffffff666e66666e6e446c4fc44c74644f4c444",
  "c44444c444ffc440000012af227f000010f008100000155555517f191f0f401f01001ffffff108f0111151",
  "3002041ffffff89f8f902010166666722222b002801e6667760ff09cccccdffffff0f000164f4442af227f",
  "6f66620f08020f00075f55526f080ffffff60f000ffffff3fff00ffffff22f262ffffff2ff80022ff002ff",
  "22220f00831f911e4f47471ff196ff44420f0002ff00022a2222aa227f2af2266e6e622a22266e66626f2a",
  "222a6f2g12/32af2222a622aaaaeaffffffabfaaa22a32222a22233b33b22aa22e6e67662af2a22af2277f",
  "777fffffff62f222e2f27f40f00040f80040f00f44f4417ff91159f1144ff00fffffff48f00444f46g13/5",
  "ff00060f00373f33040f08ffffffc44f74640f08262f22040f006f6f6646fc446efe67f6fc44ffffff46fc",
  "4f46fc4457fdd546fc4446fcf4g12/46fc4646fc44ffffffcffccc46fd44eefeee46fc4c46fc44c6fc7466",
  "ff6e46fc4446fc446ffe66ffffff3fbb37f48f00f6aaa204880044cc4406ff80048c00g12/14ff0fffffff",
  "f4a84fffffff05f80006890026aa2204880804a800c4cc74fffffff4880f0488000f880062af226aaf27f6",
  "ef6662afa262af22eeefee66ffe662af2262bf22fffffffaafaa62af2262af62g12/62af2f62af22ffffff",
  "62af22e6ef7673bf3b62af2262aff26faf226666666e6667f666666666e6666666666666eefeee66e66666",
  "7666ffffff76ef66666666666666ffffff67fe66666766ffffff66666e777f77e66676666f6e6666666666",
  "66ffffff2f88f02aaa27f0880020888020880064cc44ffffff208c00609800ffffff308f002f8cf2g12/21",
  "fff0ffffff22aa226fcc4c20a800f5dd7560ff08ffffff2088002ff800f2222afaaaaff00028f000a8f222",
  "2af4446cf6f0a8g25/44f6ef02068fffffff1f828f2f32af2f22af00028f02828f6667ef00f28f888a8f22",
  "22aff00286666666e6667ffffff6666e6666666ffffff66f6e677f777667666ffffff76ef6666666666666",
  "6ffffff67fe6666676666666666666e666e66e66676eeefee6666666666666f66668f888c6f66e7ff00840",
  "f00844f44c44f4fc40ff0840f84844f5fc4ffffff1f8f840f04862ff2e6g18/2f22a60f008cffffffcfccf",
  "c6f0f8c4f44c44f44c40f00840100002b2227f10f00010f8001000045444407ff80018400411000ffffff1",
  "1ff000104020120f0ffffff01f8f0030100333333010008ffffffd55575711f190f0f000100000f0000f0f",
  "0003b3337f0000010008010000055555517f191ffffff501000ffffff108f0f10040f102040ffffff11ff0",
  "012010032222210f008102800d4447470ff081000001000001ff00064e44f6ee667f4e44464e4c464e4446",
  "6e66666f4c4ececcc64f444ffffff74ef4464ef4664e444ffffff65fc4466e54466e66664e4fc75fd55f5f",
  "57564ef4c64e44464e4446fe44f262e223f3f37f62ef2262eaf262e22666e6626fea237bf33663e22fffff",
  "f36af22262e2226fe62ffffff27fe22262f22666e66262e2aaeaeaae66e7f662f2f262ef2262e222f2e22"]

/-- Packed bitset 25 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask25 : Nat := sunMask% [
  "20f022a2227f22f32000092220012f4f44617f19301860260f002ffffff108f0f202402002042ffffff45f",
  "c4602010633333323266f002803c4447fe88f8b888a8a0f00020f01028a88c82a22f7f010405464f6f0004",
  "07555558ef8d8008450421060ffffff32af62000442002440ffffff01f8f0020f402f2f62000049106840c",
  "44474711f5900f0400000416ff44522262f2f226ff2322f2222af22f22f6f66ff26f2af3ff73ff2322ffff",
  "fffbaafbf22f62f22226fffffff23fe2f22232f223fff22322ff22a2fe6667fffffff2222ff22222f2f2f2",
  "f900002fa2227f000028f888a800f02cccccef6f492808406c03f0fffffff908f42f0040680214fffffff8",
  "1ff02e64546a22322c6444e98a88ac54476f04f0a80200fa232229f11134644ff6e66f7f4f4f44645f4444",
  "4f464f5ffffffff4fc4f44454f4ffffff54eff44444f6446ff4ffffffcdfcfd4f45f4f666ff4444fcf57ff",
  "5f444f6644ffc4466f4444ff44f45f400f4163af237f8f89e2ff2b600f016f4f4569ef89ef0f41640f117f",
  "fffff54ff5600ff1f02f056ffffff01f81602f11633f33700ff1e2ffa37ccfcfe60ff1e00f01611f1172ff",
  "2360804f03a2267f911512a22e24e45444c54440ff2c0898cc86a3262ffffff18ff400814f20f2060fffff",
  "f09f8420af5f0aaaaeafa88c8082860cf44746f2f4909004008f0400f0040g144/000f61aaafeff44f6500",
  "ffe1111f71555f7506ffe1f4cf75401f61ffffff108f61000f6300fff1ffffff23ff63021f712f2f63f44f",
  "6d2f2f61c54f75e98fe9002f61000f618f8fe9g144/88fcacaafeaffcfcfe88ff8c88fc8dcffccc8efc8c8",
  "8fc8cf8fd8cffffffbaffae8affaef8fcccffffff8ffc8f8afdfcaafeae99fd9d88fc8cccfcfcf8ff8c8ff",
  "d8c88fc8cfffcecfbaaba6e6677f000104444f4ffffff6f667606ff90008450531010ffffff988fbf20041",
  "2113151ffffff01f8100f051033f333f004380f6f11c44ff4711f190020100200110f0410f8bfa8aaafaff",
  "fafae99bfb988afa8ecefec8fffa888afa8c8bfaffffffff8aff88fafaa88ffecffffffcdffec8fbfa8faa",
  "faaa8ffa888afa8cceffce8afa888afac88afb8afafef44fc446e6f67ffffff755dd5f77f77444c4546ffc",
  "444cd44465c64fffffffcdfcccfccce446c74ffffff45fc45ffffff666e66666f7e446c4fc44c74644f4c4",
  "44c44444c445fff440004012af22ff020010f2085000011555f5517f191f0f611f03001ffffff128f01111",
  "513002041ffffff89f8fd130101f6666722222f002803e6667760ff09dfcccdffffff0f000164f4452af22",
  "7f6f66621f0c020f000f5f77526f082ffffff60f000ffffff3fff01ffffff22f262ffffff2ff80222ff202",
  "ff33220f00831ff11e4f47671ff19fff44430f0042ff00022a2222aa227f3ff2266f6e722a22266e66626f",
  "2a222a6f2g12/32af3222a627faaaeaffffffabfbaa22a32622a23233b33b22ba22e6f67662ff2a22af227",
  "ff777ffffffff2f222e2f67f40f00240f80250f20f65f4517ff9115ff1144ff04fffffff68f40444f46g13",
  "/5ff10060f003f7f37140f0affffffc44f74640f48262f32040f006f6f6656fc446eff77f6fc44ffffff46",
  "fc5f46fc4457fdd54ffe4446fcf4g12/46fc4f66fc44ffffffcffccc6ffd44eefeee46fc4c46ff46c6fc74",
  "66ff6e46fc4646fc446ffe66ffffff3fbb37f4af00f6aef206880044cc4406ff8004ac00g12/14ff0fffff",
  "fff4a84fffffff05f90006994026af32148a1804aa00c4cef4fffffff4c80f24a8000f880262af626aaf27",
  "f6ef6662afa262af22eeefee66ffe662ff62f2bf22fffffffaafaa62af2262aff2g12/62af2f62af22ffff",
  "fff2ef22e6ff7773bf3b63af2262aff36faf226666666e667ff6f6666f66ef666666766666eeffee76e666",
  "66f6f6ffffff76ef666666f6666667ffffff67fe66676766ffffff66666e7f7f77e6f676766f6f6666666f",
  "6666ffffff2f8af02aaa2ff08840218881208c0064fc45ffffff20cc00609902ffffff309f002f8cf2g12/",
  "21fff0ffffff22aa226fec4f20ac00f5dd7560ff08ffffff2088002ffc00f2222affafaff00028f001a8f2",
  "222af4446df6f2a8g25/54f6ff02268fffffff1f828f2f32ef2f22af00028f06828f6667ef00f68f888a8f",
  "2222aff04286666666e6f67ffffff6666e6f66666ffffff67f6f6f7f777767666ffffff76ef66666676666",
  "66fffffff67fe66666f6f676666f666fe676e66e666f7eeffee6666666666666f6f668f888c6f66e7ff208",
  "40f00844f44c44f4fc40ff0860f86844f5fe4ffffff3f8f840f44863ff2f6g18/2f22b60f108cfffffffff",
  "cfc6f4f8c4f44c44f44c40f00842120002b2227f10f40210f8001000045544427ff80018440411002fffff",
  "f11ff402104420330f0ffffff01f8f023014033f333010408ffffffd55575731f190f0f000100000f0000f",
  "0f0003b3337f00000122080100000555f5517f191ffffff501002ffffff108f0f10050f102042ffffff11f",
  "f0212014032232210f208102802d4447470ff081004001000001ff00264e44f6ee6f7f4e44464e4f474e44",
  "566e66666f4f4ecfecc64f445ffffff74ef4464ef4f64e444ffffff6ffc4566e74466e66664e4fc75fd55f",
  "5f57565ff6c64e44464e4446ff44f262e223f3f37f62ff2262eaf262e22666e6636ffa637bf33667e22fff",
  "ffff6af32262e2226fef2ffffff27fe22262f32666e66262e2faeefaae66e7f662f2f262ef2272e322f2e2",
  "2"]

/-- Packed bitset 26 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask26 : Nat := sunMask% [
  "fb3fff7bff3fff3f3fdf9fff773f3ff7ff7f5fffffd3bf3f7fff7g13/733fff533f7g15/5f7f7f3f3ffbbf",
  "ff53ffbfffffffffdfbfdb9fff7fdf7fdf7fffdbf9fffffffffbf7ffdffdfff7fbf7f7f5f5fffbfd53fffd",
  "fff3f7g12/53f5f757f5g15/7fff77ffff7fbf9ff5bfdf5d7fff5f3ffffdff5ff77f5f5fff5f57f777f7ff",
  "f7ffbffbffffbfffffbbffff7ff7ffbbf7fff3fff7b7ffffffffbffbf73f73f73737g20/7bffffbbbfff3f",
  "b3ff77f7ffffffff333g10/7fffdffdfffff777fff77fdffdffffff77dffdfffff7f7dfff77g12/dfff77f",
  "ff577fff57fffffffdfff77fff57ffff777ffffffdffdffdffdf7ffff7g13/dff5f75f55ff7ff7f7fff7ff",
  "dfddffffffff7ffdffffffff5fdff5g18/5757f7577ff5ffffffdffffdffd7f7ff7fffffdffff7fff5f7ff",
  "f7f7dffdf777f7ffdffddffffdffffff7bfff7fbffbfffffff77ff37f7fff7dffffff7fff77fff77ffffff",
  "57ff7753ff3f57ff77ffffff53ffbg19/7ffff7dffffff3ff3g18/7fffffffbbf7ffb3f7g15/7f77fffff7",
  "fbbfffff3ff7fffffffbff77ff3ff7ff3f77fffffffbff77fffffffbbffffbbffffbff77ff7f77ff7f7ffb",
  "bfffffff77ff7ff7g151/bffffffff7g19/5ffff5f7ff7g13/53fffd73ff7753fff5ffffff73ff77f7ff77",
  "7fff7fffffff7fff7fd7ff7ffbg10/77ff75dffffdg151/bffbg17/bfdffdfddfffbg20/bffbfdbffbffbf",
  "dfdffffffdfffbffffdffffffbfffffffdbfdbdg10/bdfffffffffdfffffffdfbbbg10/1b7fdfddg10/7f7",
  "75ffff7f39f777f3f7fffffffdbg10/53bd77ffffff53ff77ff75777ffbf7fb9dff5fff77f75ff7fb5f7fd",
  "3f5ffff777fdf55g18/bfffffffffbffffffffdffffbddbbfbdffbg10/bfffddfbfbfdbfffdffffffdffff",
  "dfffffffbbfbg13/dffffdfbfffdg11/dffffffdfffff7ffff7ffffffffddffff7f7f5ffd755ffff57fff7",
  "77fff77g11/ddfddff7f7d77ffffff7fff75ffffffff7f77ffffffdffd7fdf5f75ff5f7fdfffff7f7f77df",
  "fff55b3fff7ff37ffb33ffdfb9ffff77f7f7df7fdff3f7f3ff77ff3777ffffff53ff7753bd77g12/dbffff",
  "f7f5f7fff777fbbbff5ff977fffffff3ff7fdfddg10/d1f7g145/bfffffbf337fbff3ffffffff7f777fff7",
  "77fff3f7fbbff7g13/7ff37f7b777fbbbg12/bff7ff77f3bf37ffbbfff7ff77f7ff7ff3ff3ffbfffffff7f",
  "7g150/5fff7fffff77g12/77ff7ff7fd7f5ffffdffff757ffff7g12/57fdfff7ff7fffffffdffffdfffd77",
  "fffffffffdfffffffff7fdf5ffff7fdffdf777fd77g15/bf7ffbfffffbfff7fbbf75ffdf55ffffd5fbff7g",
  "12/7g13/b9ffffffff5ffffffffdf7ffffffffbbff5ffbfddffffdfffffffff9ff7ffff7dff9f7fbbf7f7f",
  "bf3fffffffffbfff77bf77g11/7ffffffffbf77fffffffbffbf7ffff773bg16/7ff7f7fbff7g10/37ffff7",
  "7f3ffbff3fff777fff7g12/7ff77fffff7fffffff777f77f77f77ffffff77ff7f7ff7f7fffffff7fff7777",
  "7ff7ff777ffffff7fff77f777f7g12/7fff77f7ff7ff77f7ff7f7f77f7777ffffffff9ffffbffbffb9f7ff",
  "fddfff7ff7g14/3dfbfffbf7ffffffff3ffffff9dg15/7g11/3bf3ffffdfff3fd7fffdf7ff3ffbffffffff",
  "7dd7ffffdfffffbg10/9bbfff99ffff33g11/3bg27/5f7fffb7fdg10/3dfffffffff33fff99fffff9bdfff",
  "fffff5ffffff9ffff77ffff55fd7f7f7f7ffff7g13/77777ffffff7ff7f7f7ff777f777ffffffff7ff77f7",
  "7f777777ffffffff7fff7ff77f7f7ff777ffffff77fff7f77ff7g12/77f777fffff7ff9g11/33bfff99fff",
  "f77ffff5ff5fff3ffff9fbdg16/b5ff7dbffff3f7g26/99g16/5ffdffdfffff55ffffd9fdg291/77g19/7f",
  "f77fffffff7ff7f7ffffff7ff7f7ffffff7fff7g19/7fff77fff7777ff777g10/77g10/7ffff7ff7ff7f7f",
  "fffffff7g22/77f7ff77f77fffff7ffff77ff7f77fffffff7ff77g19/7fff7f77f7g26/77f7fff7ff7f77f",
  "f7ffffff"]

/-- Packed bitset 27 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask27 : Nat := sunMask% [
  "g43/bg28/dbg18/dg15/dg13/dfffdbdfffffffffdfffffdbfbfffffffffbg25/bfffbfffffffbg14/dbg4",
  "0/dg48/bffbffffbg17/bbg20/bffbfffffbg41/bg14/bf3g10/7fffdg14/77g13/dffffffff7ffdffff7g",
  "12/dfff7g19/dfff77fff77ffff777ffffffdg10/7g18/dfffffdf5g12/7g31/dg29/dffffffdffffdg14/",
  "dg17/dffdg12/dffffdg13/bffbg14/7fff7fffffff7fff7ffff77g18/dg12/3ffbg19/7g12/bg21/7g10/",
  "7ffbg18/7f77fffffffbffffff7ff7fffffffbff77g19/bfff7fffffffbg11/bff7fffffffff7ffffbg12/",
  "7ff7g160/7g19/dffffff7g16/5ffffdfbg26/777fff7fffffff7fff7g25/dffffdg184/bg23/bg23/bg20",
  "/bffbg12/dg17/dfbfbg10/5b7g19/dffffff3fff7g12/dbg10/dbg10/dg23/5fff7ffffff7fb7fffd3g10",
  "/df57g18/bg23/bfdffffdg17/dg23/dg35/dg18/dg10/7g22/77g11/7g40/77ffffffff7f77g16/7fffff",
  "ffdg11/dffff75bffffffff7ffb73g20/dff7fff3fff7g13/bffffdbg16/dbg22/5fff7ffffffffbffffdf",
  "dg11/d3f7g145/bfffffffff7fbff7g16/777g28/77g34/77g10/7fffff7ffffffffbg160/5fff7fffff7g",
  "20/7ff7fdg11/7g17/dg27/7g31/dg47/dg44/bffffffffdg23/dg10/dg18/dffbfffbg51/7g19/bg17/7f",
  "fff7ffff7g17/7fbfffff3fff7g43/77g15/7ff7f7g30/7g23/7g13/7ffff7fff7g22/bffbdg28/bg17/bf",
  "fffffdg28/bg49/bg35/bbg47/7g10/bg12/bg16/bg13/d7fff7g34/7fff7g17/7g29/77f7f7ff7g46/dg1",
  "3/bg15/dg14/dg17/7g56/dffdffdg306/7g35/7g20/7fff7g28/77f7ff77g11/7g16/7g16/7g28/77ff7g",
  "11/7ff7ff7g31/7fff7g32/7fffff7g15/"]

/-- Packed bitset 28 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask28 : Nat := sunMask% [
  "ff7g11/7f3g17/7g11/3g21/7g23/7fffffff7g23/bg54/7fffffdfffffffff7g23/7g25/7g11/5g15/7g1",
  "1/7f5g16/bffffbg17/bbfffffbg23/3ffff77g28/bfffffbffffff7g10/3g10/7g149/5ffffffff7fff7f",
  "fffdg23/dg23/7ff7fffff5g26/dffffffffdffffffffdffdg17/dg11/7g40/77g11/7g11/7g10/bg24/7g",
  "10/3g18/7g304/7g24/5ffff7g18/dffff7g17/7fffff77g22/7g294/dg17/dg16/7g17/77g10/7fffff7g",
  "35/7g24/7g10/7g35/bg23/bg114/7ffffffffdg13/77fffff7ffff7fffff77g11/dg10/77g22/77g17/5f",
  "fdf7g60/7ffff7g18/7g29/7ffff77g11/7g29/7g154/3g23/77fffbf7g28/77g16/bfffff77ffff77fffb",
  "fffffff7ffff7fffff7g167/7ffffff7g34/7ffffff7g22/7g17/77g23/7ffff7g54/7fffffdg63/bfffff",
  "bfdfffffdfffffffffbg13/7g10/7g30/7g10/77g17/7g22/7g18/7ffff7g12/7g22/7g21/7f7g33/77fff",
  "ff777g10/7g24/7g15/7g16/dfffffffbfffff7fffdg23/dfbg53/7g23/bg22/bg36/bg64/bg23/bg16/7g",
  "43/7g18/7ff7f77ff77g23/7f7g17/7g26/dg17/dg104/dffdg306/7g89/7fffff7g29/7g16/7g29/7g17/",
  "7g77/7g15/"]

/-- Packed bitset 29 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask29 : Nat := sunMask% [
  "g16/3g17/7g37/dg19/df7f7fff7fffffff5g17/dfdg18/9g29/df5fffffd7ffffdfffbg23/dg20/7ffff7",
  "ffffff7ffff5g15/dg13/5g10/7fffffbffffbg17/bbf7fff3g23/bg34/bg22/73g10/7g147/df5dfffff7",
  "fffff7g17/dg10/dffdg29/dffffffdffffdg14/dffffffffdffffffffdffdg17/dg11/7g24/dg10/7ffff",
  "77ffffff7ffff7dfffbfdg11/dfffbg24/7g29/7g304/7g29/7g13/7ffffdg28/77g12/7fff7g30/dg174/",
  "dg53/dg28/dg11/dg17/dg16/7g15/7f77fffff7ffff7f7f7f7g19/dffdg16/7f77fffffffffdff5ffff7f",
  "fffffff7fffdff5g30/bg23/bfffffbg23/bg84/7g18/7fff77fffff77fff777fff77g11/dg23/dg10/77f",
  "fffffdg13/5fffdg31/7g26/7ffff7g18/7g46/77g29/7g153/37g23/77fffff7g58/77fffbfffffff7g17",
  "4/5fff7fffff7g25/dfffffffff7f7g17/dffdg23/d7g10/dg20/dffdg23/bg20/dffdfddffffddg32/dff",
  "ffffffdffffffffdg11/bffdffffdfffffdg21/dg12/7g30/7g10/77g40/7f7ffff7g10/3g18/7g21/77g2",
  "1/7f7g13/7ff7f7g30/7fff77g18/7fff77ffffffff7g168/bg17/bg17/bbg36/dg27/9g23/9g14/7fff7g",
  "41/7g37/7fff7fffffff7ff77fffffff7g37/dg12/7g16/dg32/7fffdg55/dg309/7g37/7ffffff7g44/7f",
  "77ff7f7g11/7g15/7g16/7g29/7ff7fffff7fffff7ff7g38/7ff7g29/7fffff7g15/"]

/-- Packed bitset 30 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask30 : Nat := sunMask% [
  "ffbg13/3g14/7ff7ffffffff7ff3g21/bg23/dfffffbf3ffffffff7ffbg11/bfff9g16/bfbg27/7fff7fff",
  "ffff3fffffffbf7g13/bg33/7g41/5g16/bffffbg17/bbfffffbg14/bffbfffffbg27/bg12/bbfff7g10/b",
  "b3g10/7g149/57g11/7ffffdg56/dg26/dffff7fff5fffff7ffdffdg17/dg16/bg26/7fff7ffff77g31/7f",
  "fbg24/7g29/7g304/7g29/7g14/bfffdfbfffffbfffdfffffff7ff7fffff77g16/7fffff7ffbg243/dg35/",
  "dg11/dg17/dg16/7g29/77g40/7g24/7g10/7g16/7g18/bg23/bfffffbg14/bg35/bg66/dg13/77g10/7g5",
  "3/77g14/5ff7ffff7g20/b3g17/bg18/7fff3ff7ffff777g13/bbg22/7f7f7fff777g11/7g10/7g18/7g14",
  "5/bg32/77fff3fffbg20/bg23/bff7ff77f7ff77fffffff7ff77ffff7fffff7g167/7g26/7ff7g12/5ffff",
  "f7g40/77g23/7ffff7g164/bbg17/bg29/bff7g19/bbg16/7g21/7fffff7fbfffff3fff7g43/77ff7fffff",
  "ff7g17/7fff7g47/7g13/7fff7g22/bfffbfffffdg22/bffbfffbg10/bffffffbg28/bbfbffffffffbffff",
  "ffdffffbffbg59/bg33/bg13/7g10/bg29/bg10/7g42/7fff7ff77g13/7ff77g25/77f7ffff7f7g14/7ff7",
  "g26/9g17/9g49/bg33/dg17/dffdffdg306/7g35/7g11/7g12/7g28/7fffff77g11/7g11/7ffff7g16/7g2",
  "8/77f7g11/7fff7f7g38/7g32/7fff7g15/"]

/-- Packed bitset 31 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask31 : Nat := sunMask% [
  "ffffffff77f7ff7f7g17/77g10/7g45/777fffff7g12/7g29/7g16/7g18/7g10/7fff77f7g46/77g11/7ff",
  "777g22/7f7ff777fff737ffff7fffffbfffffbg11/bfffff73g17/bfffff3fffff7g33/7bffff777ffffff",
  "fff73fffffbbfff7g149/57ffff77f7fff7g10/dffdg14/d7g25/7fffff5g11/dg14/dfffff7ff5ff57f7f",
  "fdfffff77f7ffdfffff7g14/7fffffffffbg17/bg11/3f7g10/7g12/7g10/bffff33ffff37fffffbffffbf",
  "7g10/3g10/bbffff7f7g302/7f7ffffffdffdffdff5ff7fffff5ffdf7fff5ff5g11/dffff7g18/7ff5f7ff",
  "fffffffdg13/7fffdg188/dg17/dg11/dg23/dg65/dg16/7ffffffdg10/77fffff5g47/5fff77g18/5g10/",
  "7ffff7f7g28/bg53/bg23/bg11/bg17/bg24/5g17/dffffffff7f77fffff5ffff7ffffff5g20/7f77g11/5",
  "g10/77ffffffff7g13/7g21/7f7g36/7ffff3fff7ff7g10/3g35/77ffffbg17/3g18/7fffffffff33g10/b",
  "fdg15/bf7fffffffff3g12/3dg10/77fffffffffbb7ffffbfffff77ffffbffffff5fff777ffffbffff777f",
  "ffffffff7f7g34/77fffff7fff7g18/3ffff777g22/3ffff777ffffbffffff7g10/3fffff3g15/7f77ff7f",
  "77ff7f7ffffffdg10/77fffffdffff3ffffffdffffffffdf7dffff77g16/b5ff5g11/dfbfffffffff5ff5f",
  "fdf7g23/7g36/dffff7ffffffdg16/7fffff7g17/7g23/7dffff7g28/bg16/dffdffdff7fffff5g47/5ffd",
  "bfffffff7fffbfffffbf5ffdff5ffffffffdbg10/dg13/b7g29/7g11/7g17/7fffff7g16/bg18/7g10/bff",
  "ffff7g20/7f7g21/7f7g11/7g27/7f77g11/7ff7g17/7ff7ffff77g10/7g15/dbfffffb3ffffbffffdg13/",
  "7fffffffffdf3fffdbg12/3g34/b7g15/dfffffff3g10/bbg156/7ffff77g33/77ffff7g12/7ffff777g27",
  "/7f7g11/7fff7f7g459/7g37/7g47/7fff7fffff7f7g11/7fffff7g11/7g16/7fffff7g21/7f7g11/7fff7",
  "g13/7g59/7fff7g15/"]

/-- Packed bitset 32 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask32 : Nat := sunMask% [
  "g16/7g17/7g11/7g198/7g11/7g29/7g46/bg23/3fffff7g282/7fffff5g35/dg83/7g23/7g16/bg18/7g1",
  "0/7g18/7g304/7g24/7ffff7ffffffdg16/7g23/7g246/dg89/dg16/7g17/7g78/5g10/7ffffff7g28/bg7",
  "7/bg54/7g28/7ffffff7ffff7ffffff5g22/77g46/7g23/7g36/7ffff3g54/7g41/7g10/bg30/7g23/dg10",
  "/77g16/bg29/bfffff77g11/7g41/7g28/77g22/3ffffff7g11/7g10/7fffff7g17/77g10/7g24/dg11/dg",
  "16/77g16/bg30/dffff7g23/7g36/dffff7ffffffdg22/7g17/7g24/dffff7g60/5g59/7g11/5fffffdg34",
  "/bg30/7g11/7g17/7g22/bg18/7g10/bffffff7g88/77g35/7g16/7g23/bg23/7g11/3g77/3g168/7g40/7",
  "g23/77g545/7g59/7g76/7g89/7g19/"]

/-- Packed bitset 33 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask33 : Nat := sunMask% [
  "g334/bg89/bg180/dg83/dg124/bg11/bg29/bg318/dfffffdg23/dg257/dg17/dg11/dg113/dg89/dg124",
  "/bg11/bg17/bg42/dg29/dg136/bg59/bg47/bg54/dg22/bfffffbg11/bg17/bg113/bg11/bg60/dg17/dg",
  "11/dg11/dg22/bg30/dg197/dg11/dg71/dfffffdg322/bg35/bg77/bg11/bg1015/"]

/-- Packed bitset 34 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask34 : Nat := sunMask% [
  "g334/bg23/bg65/bg153/dg41/dg32/dg11/dg14/dffffffffdffffffffdg11/dg103/bg29/bg11/bg327/",
  "dg11/dfffffdffdg38/dg11/dg17/dg206/dg11/dg89/dg214/bg23/bg102/dg35/dg100/bg59/bg47/bg8",
  "3/bg11/bg17/bg113/bg11/bg17/bfffffbg54/dg11/dffffffffdffdg22/bdg14/dfbg12/dg200/dfffff",
  "fffdg50/dg20/dfffffdg20/dg1443/"]

/-- Packed bitset 35 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask35 : Nat := sunMask% [
  "g309/bfffffbg11/bffffffbg17/bfffffbg40/bg17/bg187/dg47/dg35/dg51/bg17/bg11/bg41/bbffff",
  "bg11/bg349/dg11/dg11/dg287/dg23/dg89/dg89/dg46/bg77/bg29/bg24/dg17/dg17/dg11/dg244/bg1",
  "0/bfdg40/bdg21/bbfffffbg29/bg83/bg29/bg72/dg17/dg11/dg65/dg610/bffffbg30/bffffbg47/bg2",
  "4/bg1027/"]

/-- Packed bitset 36 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask36 : Nat := sunMask% [
  "ff7fb73ff7f7ff7f3f9ffdbg10/d771fffb7g20/dfff3f77375f7ff7g14/55377fff7fffffff1ffdbg11/b",
  "fffdfff7fd577bffff7bg14/7g14/7ffff7bfffff7ff7fffff7g13/7ffffff7ff7g20/3ffff7bfffff3fff",
  "f7ffffff7ffffffff7ff7ffff7fff7f7ffffff3ff37ffff7ffbffbbg13/3ffbbf7ff73fff7bg14/3ff73f7",
  "ff77fffffff7g11/3ffffffffbbg21/73ff3f733fff7g147/5f5dff7ff7f7fff7g17/dffffffff5fd7g22/",
  "7ff75ffff5ffffffdffdfdfffffffff7ffffdffffffffdffffff7f5fffff77f7ffdffdfff5fdffffff3fff",
  "f7ffffffbffbbg13/9ffbffffffffdff1f7g11/75fff3f5ff577ffffff1ffffffff9bf7ff377g11/7fffdf",
  "fffff3fffffffbff9bfbff7f7g288/1fff7g11/7g27/df7g15/dff75fff7g13/3ffff7ffdf75ffffffffdf",
  "ffbg10/dffdfffbfffff7fff77bfdffdg174/dffdfddffffddffdfffffdfdg30/dffdfffffdfdfffffffff",
  "dfffffdfdg15/dg11/dfdg150/bfffbfffffbg19/bfffbg25/bfffbg23/bfffffffbg29/bfffffbg10/77f",
  "fff7ffffffffddfdffffff5f5d757ffff77fff7fdfddf5g12/dffdff7f7f77ffffff5ffdf5ffffff7fff77",
  "ffffffdffd7fffffff7f5f7ffffdff7f7f75g10/37ffffbg11/bg17/b7ffff3g18/7g34/77ffffbfffff77",
  "g29/7fffffffff33g30/7fffffffff3f7g21/777g10/b7ffffb7fff77ffffbbfffff37g10/bffff7f7ffff",
  "77fff7f7ffffff3ff33g19/7fff773ffff7fff7g23/737g12/bfffbg11/77bffbbf3fffb7g10/3fbffff77",
  "ffff7ffffffff7f377fff77ff7f3fffffbfffffffffdff59ffffddfffbffffffdffffffffdff55f7f77g16",
  "/bfff7ff7ffffffbfdfbg12/d7f7f7fffffff7fdff5ff7ff75ffd7f7fffffffff7g19/5ffffdffff7fdg20",
  "/dff7ffd7dffffffdffdfdfffd7dg12/dg15/7ffffdff7ffd7dg12/bffbg20/dffdfdbffffddffdg38/9ff",
  "dfffff9ffbfffffbffbff9ffffdfffffdfffffffff9ffbffdffbffdfffffff7ffff3g11/bg18/77g10/7g1",
  "2/7fff777g21/3g17/3fffffff7fffbffffff77ffff7ffffffff7fff7ff77g21/7f7g16/7f7g12/7f77ff7",
  "f7777ffffff7ffff7ff77f7g12/7fff77ffffffff7ffffff7f77f777g155/bfffffbfffffffffd9bg16/bb",
  "g36/dg27/9g16/dfffffd9fffffbbfffffff7f7f777fff77g33/77g18/77f7f777f77ffffffff7g11/7ff7",
  "ffffffff7fff77g18/7f7777ffffffdfdg11/77ffdfddfdffffff5f7fff5fffffdfdg20/7fffdg50/7g13/",
  "55g299/7g26/7fffff7ffff7g30/7ffff7ffffff7ffff7fff7f77ff7f7g11/7g17/7g14/7g29/7f7ffffff",
  "7ffffffff7ff7g11/7g23/7g32/7f7fff7ff7ff7f77ff7ff7"]

/-- Packed bitset 37 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask37 : Nat := sunMask% [
  "ff7fbg11/bf9fffbg11/7f3g29/bfffff5f7g17/df7g13/1g23/7fdf7fbfffffbg34/7bfffff7g29/7g23/",
  "3ffff7bfffff3ffff7ffffff7g29/7ffb7ffff7ffbffbbg13/3ffbbf7ff73g19/bfffff7ff77g28/bg22/7",
  "g161/7g12/7g17/dg10/d7g31/dg11/dg14/dffffffffdffffffffdfffff7fffffdffdfffdfdffffff7fff",
  "f7g10/bg13/9g11/dg16/7ffffff5fff77ffffff1g28/7g24/bg293/3fff7g11/7g29/7g47/75g12/bg23/",
  "7fff77bg179/dffdfffffffdfffffffffdg32/dffffffffdfdg15/dfdg27/dfdg160/bg23/bg109/7ffff7",
  "ffffffffddffffffff5f7d757ffff77fff7fdfddg20/7f7f77g11/dffffff7fff77ffffffdffdffffffff7",
  "f5fffffffff7f7f75g47/7ffff7g18/7g34/77g10/77g180/7ff37g23/773ffff7fff7g54/77bffbff7fff",
  "f7g12/bffff77ffff7g16/77ff7fffffffbfffffffffdff7g10/bg18/7g22/bg15/dg17/7g14/7ffffff7f",
  "ff7f7g29/5fffffffff7fdg23/7fff7g16/d7g40/d7g37/dffdfdbffffddffdg38/dffffffffdffbfffffb",
  "ffbff9ffffdfffffdg15/dffbffdg148/7fff7ff77g21/7f7g16/7g20/7f7777ffffff7ffff7ff77f7g12/",
  "7fff77ffffffff7fffffffff7f777g155/bfffffbfffffffffd9bg17/bg36/dg27/9g16/dg21/7f7f7g40/",
  "77g25/7f77ffffffff7g11/7ff7ffffffff7fff7g19/7f777g22/7ffffddg22/dg20/7g68/d5g299/7g32/",
  "7ffff7g30/7ffff7ffffff7ffff7fff7f77ff7f7g11/7g62/7ffffffff7g47/7g32/7fffff7ff7ff7ff7ff",
  "ffff"]

/-- Packed bitset 38 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask38 : Nat := sunMask% [
  "g310/bg17/bg29/bg35/bg29/bg153/dg41/dg32/dg11/dg14/dffffffffdffffffffdg11/dffffffffdg2",
  "2/bg47/bg23/bg29/bg11/bg339/dg17/dg29/dg26/dffdg17/dg188/dg101/dg160/bg23/bg29/bg23/bg",
  "215/bg17/bg65/bg47/bg113/bg29/bg59/bg35/bg17/bg41/bg39/dg25/bg15/dfbg78/dg35/dg107/dg7",
  "1/dfffffdg746/dg17/dg113/dg585/"]

/-- Packed bitset 39 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask39 : Nat := sunMask% [
  "g16/bf9ffdbg13/bfffbg21/dfffffffffdg19/ddg14/9ffdg22/dfffbg158/bffffffffbfffbg13/bffbb",
  "g10/bg14/bg29/bffffffffbbg25/bffbbg184/dg10/dg32/dg26/dffffffffdffffffffdg11/dffdfffdf",
  "dg22/bg13/9g11/dg17/dfffffdg11/dg47/bfffbfbg293/bg43/dg17/dg29/dffdg12/bg10/dffdg15/bf",
  "dg177/dffffdfffffddffdfffffdg32/dffffffffdfdg15/dfdg27/dfdg154/bfffffbg23/bg544/bg26/b",
  "g65/bffbffbg17/bg39/bfffffffffdg29/dg25/bg15/dfbg27/dg45/dg11/dg20/dg23/dg41/dg38/dffd",
  "fdbffffddg41/dffffffffdffbfffffbffbff9ffffdfffffdg15/dffbffdg740/dfddfdffffffdfffffdff",
  "fffdfdg24/dg64/ddg584/"]

/-- Packed bitset 40 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask40 : Nat := sunMask% [
  "g14/7f7g17/7g57/7f7fffff7g78/7fffffffff7fffff7g49/7g11/7g27/7f7fffffffff37ffff7fffffbg",
  "17/bbffff7bfff7g19/3ffff77g28/bg22/73fffffbffff7g149/5g12/7g17/dg10/d7g22/7ff7fffff5ff",
  "fffffffdfdg14/dffffffffdffffffffdfffff77f7ffdffffffffdg11/7g41/7g11/7g10/77g16/bg18/7g",
  "10/3g18/7g304/7g29/7g23/7g21/df7fffffffffdg17/dg17/dg180/dfffffffdfffffffffdfdg39/dg49",
  "/dg160/bg23/bg29/bg23/bg54/7fffff7ffffffffdg11/7f77fffff7ffff7ffffdf5g20/7f77fffffffff",
  "df5g10/77fffffffffdg10/5f7g23/77ffffbg29/b7ffff3g18/7g34/77g41/7fffffffff33g30/7ffffff",
  "fff7g23/777g11/7ffffbfffff7g12/7g10/bffff7f7fffffffff7f7fffffffff33g23/77fffff7fff7g24",
  "/77g28/77fffbfffffff7g10/3ffffff7g14/7f77ffff77ff7g20/7fffffdffffbffffffdg11/7ff7f77g1",
  "6/bfff7g11/dg14/dff7f7g23/7g41/7g29/7g16/d7g29/7ffffdfffffdg17/bg31/dg45/dfffff9g11/bf",
  "ffffffdfffffdfffffffff9fffffdfffffdg12/7g30/7g11/7g17/7g22/3g29/bffffff7g21/77g21/7f7g",
  "33/77ffff7777g11/7ff77g19/7g15/7g304/7ff7ffff77g33/77g18/7ff7f77ff77g23/7g13/7g32/dg11",
  "/7fffffddg10/7g32/7g68/ddg299/7g37/7g47/7fff7fffff7f7g11/7g62/7f7g15/7g71/7f7fff7g15/"]

/-- Packed bitset 41 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask41 : Nat := sunMask% [
  "ff7g11/7f7ffdfffff7ff7ff5ff7ff7fffff5ff7g20/77g19/7fff7ffff7ff7ffffffff77g10/dfffffdg1",
  "2/7ffffffbfffffffffdff7ffffffff73b77f7fff7fffffdf1bffdff3375g13/3f77ff57775fffffffffbg",
  "10/bf77f9bffdfffffff57f7ff1ff7dfff77dfffffffff7f5ff777fffffffff3fbffffbfffffbbfff7ffff",
  "7f3ffffffbg14/bbfbff3ff3ffff77g21/bg10/37bfff77f7ffffffff3b3g10/7g149/57g11/7ffffdffdf",
  "557f5f5g29/7fffff77ff7f57ff5g14/d7fffffffffddffdf77ff5f55ff7f5dffdg14/7ffffdffffffffbf",
  "fdfbbffffbfff7ff77fffffffffbfffdfffffffb37fffffff5ff7ffffffff3fff7fffffffffb7g22/bf7g1",
  "3/1fff7g11/7g296/bffffd7f7ffffffffd9ffdf75f77fffff5ffff7fff9ffdfffffff1fffff33f77f3fff",
  "5g10/7ffb1f7ffffffffddffdfffffff5ff7ff9dg178/dfffffdfffffdg27/dg19/dfffdg37/dfffdfdfff",
  "dg17/dg16/7ffffffdg10/77g10/77g40/7g18/dfffff5fffffdffff7dffff75g14/bg11/bfbfffbg23/bf",
  "bfffbfbffffffffbbg29/bfbffbbfbffffffffbbg10/bffbg20/dff7g14/ddffdf7ff7fffff77fffff5f5f",
  "f7dg13/dfffdffffffff7f75g19/7ff77ffffffff7ffff55ff5f5ff7g173/bffff77ffdfbfdf7fb3ffffff",
  "ff7f7f7fffffffff77g12/dfffffff3f777fffffffffb3fffffbffffb3ffffffdfbfffdf7ff77f9ffbffff",
  "775fffffffff7f5ffbg22/7f737f7ff77f7f3f7fbbff7g13/3bf3ff7f777fbbg16/bbb3ff3b337ffbbbff7",
  "fff7f7ff7ff7ff7fffff7g15/7f7fffffffff7f7fffdffdffff77ff7ff7fffffdffff75ffff7dg10/7dff7",
  "f77g20/5f7g21/5ff5ffff7g23/7g20/7ff7ffffffff7fffdfffff5fffff5g13/7fffff7ff77g16/7g12/d",
  "f7fffffffff5ffff7fffff7g159/bg22/7bfb7g11/7fbffffffbfb7fffffffbbfbff7bfb7ffbg16/bg21/7",
  "f7fffff3ffbff3bff7g11/7g25/77777f77g10/7ff77g13/7fffff777fff7f777g10/7g21/7ff7f7ff77ff",
  "fffff7f777g14/9fffffffbffdbffffddffffdbffffdg11/9ffbfff9g10/9bg34/bbfbffffffffbbffffdd",
  "ffffdffbg45/33fffffffff7g36/bg13/7ffffffff3f7fffbbbbffbfbfffffffff3fffffbfbg10/77ffff7",
  "f7g20/777f7fffffffff7fff7ff77ff777ffffffff7ff7ff77777f777g16/7f7ffff7f7g13/77ff7ffffff",
  "fff7g16/9bg16/9fffffdffdfffffffffbg30/bg33/9bfdg11/dffdffdfffffdg303/77g10/77g10/777ff",
  "fffffff7f7g22/7g23/7ffff77ffff7f7g22/7ffff7g18/7g26/77f7g11/7fff7f7ffffffff7ff7ff7ff7g",
  "26/7g23/7ff7fff7g15/"]

/-- Packed bitset 42 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask42 : Nat := sunMask% [
  "g19/dg11/5ff7ff7fffff5ff7g20/7g32/7ffffffff7g11/dfffffdg29/dg11/7fbf7g13/1fffffffbf7g1",
  "3/3f7fffdg27/7f9fffdg13/5fffffff7fdg11/dfff7g10/bfbffffbfffffbbg10/bffffffbg17/bfffffb",
  "g27/bg11/7bg17/7g10/7g150/7g16/dg46/77ff7fdg29/ddffdf77ff5f7dff7f5dffdg14/7g16/dg11/7f",
  "f77g13/dffffffff37g59/7g13/5fff7g11/7g301/dg32/7g14/1fffff3ff77g16/7ffbg15/dfffffff7ff",
  "7ff9g291/dg17/dg34/77g10/77g40/7g24/7g10/7g33/bfbg27/bfbfffbfbffffffffbg30/bffffbbg25/",
  "bg20/dff7g14/ddffff7ff7fffff77fffffff7ff7g53/77ffffffff7ffff75ff7f5ff7g184/bffffff7g10",
  "/7g25/dg22/7g10/b7ffffffdfffffdffff77g21/7g27/7f737f7ff77f7f3fffbbg19/bff7f777g19/bbbf",
  "ff3b737ffbbfff7fff7f7ff7ff7ff7g477/bff7g20/bff7g13/7fff7g19/bg21/7f7fffff3fffff7fff7g3",
  "7/777f7f77g10/7fff7g13/7fffff777g40/7ff7g13/7f7f7g22/bffdbffffddfffffbffffdg11/9ffbfff",
  "bg10/bg35/bbfbffffffffbbg10/dffbg45/3bg60/7g15/bbfffffbg28/7g28/777f7fffffffff7fff7ff7",
  "7ff777ffffffff7ff7ff77777g20/7ffffff7f7g13/77ff7fffffffff7g34/9g18/bg30/bg33/9bfdg11/d",
  "fffffdfffffdg303/77g22/77g10/7g24/7g34/7g24/7g50/77f7g11/7fff7f7ffffffff7ff7ff7ff7g50/",
  "7ff7fff7g15/"]

/-- Packed bitset 43 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask43 : Nat := sunMask% [
  "g304/bffffbfffffbg11/bffffffbg17/bfffffbg40/bg17/bg181/dfffffdg47/dg29/dg17/dg28/bffff",
  "bg23/bg11/bg35/bg23/bg349/dg11/dg11/dg23/dg29/dg233/dg23/dg47/dg17/dg23/dg83/dg17/dg34",
  "/bg107/bg42/dg17/dg35/dg41/dg189/bfdg41/dg21/bg19/dg221/dg77/dg382/bg53/bg173/bg35/bg7",
  "7/bg46/bg77/bg23/bg878/"]

/-- Packed bitset 44 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask44 : Nat := sunMask% [
  "g14/7f7g17/7g11/7g45/7fffffff7fffffffff7g68/7g15/7f7g47/7g39/7f7ff777g11/bffffbfffffbg",
  "11/bffffffbg15/bfbfffff3ffff77g21/bg11/7bg17/3g10/7g149/57g11/7ffffdfffffdg41/7ff7ffff",
  "f5g15/7g10/dfffff7ffdff5ff7ffdffdg14/7g18/bfffffbg17/bg11/bf7g23/7g35/7g29/7g304/7g24/",
  "5ffff7ffffffdg16/77g16/7fffff7g23/7g222/dg23/dg47/dg17/dg16/7g17/77g52/7g24/5fffffdfff",
  "f7dffff77g28/bg33/bg41/bfbfffbg25/bg23/7g15/dg13/77fffff5ffff7g29/77g22/77ffffffff7fff",
  "ff5ff5ffff7g173/bg10/bg17/7f7fffffffff7g13/dfffffffff777g10/7fffffbfffff7g12/dffff77ff",
  "ffbffff777fffffffff7g36/77fff3f7ffbg17/bf3ffff777g20/bf3ffff777fffbfffffff7ffff7fffff7",
  "fffff7g15/7f7fffffffff7f7g18/7fffffdffff7ffffffdg10/7fff7f77g20/7g23/5ff5ffff7g23/7g36",
  "/dg11/5g22/7g17/7g24/7ffff7g165/bg23/bg14/7ffffffffbff7g17/7g41/7g17/7g44/7g13/7g21/77",
  "fffff777g10/7g21/7ff7ffff77fffffffff77g15/9fffffffbfffbfffffdfffffbg19/bfff9g11/bg53/d",
  "fffffffbg45/bbg60/7g10/7ffffbbg23/bg11/7ffff7g43/7fff77g12/7fff7777ff77g23/7f7g14/7ff7",
  "g459/7g35/7f7g51/7fffff7f7g74/7f7g11/7fff7g13/7g59/7fff7g15/"]

/-- Packed bitset 45 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask45 : Nat := sunMask% [
  "g157/dg13/bg15/9bfffffbbg15/bg19/bg15/9bffdg13/dfffdg17/dg14/bfbffffbfffffbbg10/bfffff",
  "fbg23/bg27/bg12/bg196/dffdfddffdfdg41/dg18/dg10/dfffdffffffffdffffddffdg28/bffdfbg23/b",
  "fffdfffffffbbg34/bg23/bg15/dg317/dg11/dfffdg31/bfffffbfffffbg17/bg15/dg13/9g285/dfffff",
  "dg17/dg158/bfbg27/bfbfffbfbffffffffbg30/bffffbffbffffffffbbg13/bg20/dg17/ddg22/dg72/df",
  "fffdg187/bfdfffbg37/dg21/bg11/bfffffffdg638/bg23/bg23/bg16/bg29/bg176/bffdbffffddfffff",
  "bffffdg11/9ffbfffbg10/bg35/bbfbffffffffbg11/dffbg45/bbg46/bg22/bfffffbbbbffbfbffffffff",
  "fbg886/"]

/-- Packed bitset 46 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask46 : Nat := sunMask% [
  "8f442f0fc2622f6223aff222ffffff4ff677ffffff6f72f2ff40220ff0230f42263f62224f4f36bf5f3bff",
  "ffff4ff5662fe322ffc8ea0ff1ff8fffaa4f40fa8f41fb7f5f778fc8ab8ff8ffcfffff8ff8f9affafaffff",
  "fffffdfcffffffcff8f8fffafa8ff8f88ffaf8bffafa8ff8ffbffff9ffffffcffcfcaffafabff9f99ff9fa",
  "8ff9f8cffbf88ff9fbcffcfc8ffcf96f466f2ffa202ff2a3af6226g18/6f42f0afcaaa6ff620afeaa83f42",
  "2a3f43343f5ff9bfdfff6f46742fe222bfdaaa2ff322affbaa6f62faaf43f3efcfecffcaf99fff2f4ffff4",
  "2fff23afff23ffffffcffffcffffff4ffff0ffffff2fff220fff201fff220fff3f3fff391fff314fff6c2f",
  "ff22afffaa8fffa8afffac4ffffa8ffff34fff6c8fffa9cf4c6fdfc66ccf446defefeeffffffcff47cffff",
  "ffcf46fccf446eg12/dfff6ecf447cffdffddfdf7dcf446cffe66effdcfcffffecffffffdf55fdcf47ffcf",
  "446dcffcedcf452f0fc320afebabaf6322ffffff4f4574ffffff4f67f48f41263ff1b10f4f205f41324f45",
  "743f5f799fdfb95f557f6fe32aafc9aa6ff1f28ff9af4f49f8ffffffdfddfdbfebabffffffffc262ff5333",
  "ff6666ffffffff4ef6ffffffff42f2ff42a2fffa22ff5333ff422fff4236ffff3bffdf33ff666effeaaaff",
  "dfaafffffffffbaaff4afaff43f3ffc666ffcaab4f4f6f4fd664cfccedef6666ffffff4f447fffffffdfcc",
  "fc6f46664ff4644f46655f446fcf447c7f5f7d7fdf754f4e647fe666ffffff6ff766ffffff4f64fcffffff",
  "4fc464cfcced0fff6f0ffb600ff961efff6g19/4ff9f0ffffff9ff9f90ffb601ffb7fffffff3fff79fffff",
  "ffffd756fff66ffffff0ff9608ff9f84ff9f8affff34ffd748ff9e98fc8af8fcaa8ffffffafeaaaffffffc",
  "ffcfcffffffcfcaf8dfdfff8ff9a88fcfe8ffffff8fc9bcbfdfb99fffb9cfdcecafeaabafc8e98ff9a88ff",
  "9acffeafa8fedfbffffff8fc8a98fd8afaffaaacfdcefffffaaffffffdfddfdffffffdfd9f98fd8ba8ff9a",
  "9g10/eeffffffbfdfb99fffb9cfdcecaffaaaafdca89ff9b98ff9aacfd8f8ffffffcfdcecffd8a9ffc8aff",
  "fffffff4223ff6a22ffffffff6676fffffffff8f2ff5133fff022ff4a2fffffffff5036ffffbbffdf33ff4",
  "466fffffffffcaafff132fffdaaff51fbfff1ffff666fffc8abff51af0fd3a00ff7a1ff73a2ffffff4f5ff",
  "4ffffff4f51f02f51a2fff5e48ff3a01f51a20f59b47fdfb95fdfb14ff5e42ff3baafd9a80ff1a0fffffff",
  "f51f8ff51f35f55f5affbaf8f466f8fc6608f4461af667fffffffcf4475ffffffef64f08fc462ffffff8fc",
  "ee89ff46abf7777bf5f799fdf71ffffffafe666bffdf98ffdea8ffde8ff44f8cf4ff7cf46648ffde98fff6",
  "fffffff8f4061af6362ffffffcf4575ffffffcf40f0ffccea9ff0648ff2609fc8628f5f74bf5ff99fdf71f",
  "fffffafeeeaafcaea8ff160ffffffcfd8f88f45fbcf4464ffc8e9g144/3f626f2ff2622f6263ef6676ffff",
  "ff7f7777ffffff6f62fa3f6f622fff662f62623f6a622f62febf7f7bfffffb6f66662fe272afeaea2ff362",
  "affbef6f6afabffffb6f66e7ffeeg10/ea32ff4433ff6a32ffffffff44f6ffffffffc8faff4032fff032ff",
  "4233ff4032ff603fff5f3bffdf3fffffffffe232ffc8bafff132fffffeff40fafff3f3ff46f6ffccff4f4c",
  "6f4fce6f5f4c6fefeeffffffff4f4e7fffffffff6cff4fcc6fffffff4f4e6f5f4c6f6f6e7f7f5f7fffffff",
  "4f5c6f6feeefffddffffffffeffdef4f4fffcf4dffcf4c6fcfcfef0f602f0fef21af60a1af6623ffffff4f",
  "6474ffffff4f68f00f61260ff0ff0f6f201f60220fe0343f7f391fffff5f74f42fe622afeaa81ff13f8ff9",
  "f86ff2fa8f61f34f65649fe8a96f6a2f2fea2f6f6fa7af6a32ffffff6f7efeffffff6f6af2ff6e22fffa22",
  "2f6a223f6a262f6a3f3f7fbbffffffff6ef62fea22afebaa2ffb22affbab6f6afaaf6bf37f6ef6afeaaf0f",
  "412f1fc32fafcfag13/4f4d74ffffffcfc9fc0f41260ff12fffffff1f612f3f51353f5f3d1fdf35ff67f7f",
  "fe3a6afcbfc1ff134aff9ae4f49fcffffff4f456c9fd9bdg144/0f402f0fcf208fc8a9ef6222ffffff7f6e",
  "76ffffffff60ff0f402a6ff020ffffff1f5f333ff23e3fdff91fdf31ffffff6fe2a2afc8feffff208fffa8",
  "6f62fa8fc9ff4f646f8fc8a91f402f9fcfaf5f446fbf632g19/5f40ffffffff1ff0ef1f422f1f603f5f40b",
  "f3f7f3f1fdf3f5f446f7fe66fffccef5ff56f9ff9ff5f40ff9f41ff7f666fffdfafcfccafffffff5fd533e",
  "fe622ffffff4fcffcffffffcfccf8ffffff4ff4204fc6705fc56f4fc4b47fdf795fdf7f4fc4646fe622fff",
  "db9cffdf8ffffffffc4f8ffffff4fc46fcfccedffffff4fcfff0f40ffaf6fffffffff4f44ffffffff4f40f",
  "f1f40ff4ff0ff0f4fff9f40ffff40ff3f5fff1fdfff4f44ff2fefffffffff0ff1ff9ff9ff4f40ffffffff4",
  "fc4ffcfccg149/02f3fc3f02fff31af6322ffffff6f4774ffffff6f40f02f40226ff5642f42203f5f332f6",
  "0343f5f393fdff16f44646fe222ffffff2ff160aff9a8fff1f9ff45f3fffdfdafcaa9ff40ffffcaacffc1a",
  "3fff2afffffffff44f4ffffffff42f3ff40a2fff8aaff42afff62a2ff40b6ff7fbfffdfb9ff44g18/b0fff",
  "fffff60f8ff41f3ff54e4fff8ad"]

/-- Packed bitset 47 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask47 : Nat := sunMask% [
  "f402f0fc2222f6223aff222ffffff4ff476ffffff6f62f2ff40220ff0220f42223f62220f4f363f5f3bfff",
  "fff4ff4662fe222ffc8aa0ff1ff8fffaa4f40fa8f41f35f5f778fc8ab8ff8ffcffeff8ff8f9affafafffff",
  "ffffcfcffffffcff8f8fffafa8ff8f88ffaf8bffafa8ff8ffbffff9ffffffcffcfcaffafabff9f98ff9f88",
  "ff9f8cff8f88ff9fbcffcfc8ff8f96f466f2ff2202ff223af6222g18/6f42f0afcaaa2ff220afcaa83f422",
  "22f42343f5ff93fdfff6f46642fe222afcaa82ff322affba86f62faaf43f3efceecffcaa90fff2f4ffff42",
  "fff23afff22ffffffcffffcffffff4ffff0ffffff2fff220fff201fff220fff3f3fff391fff314fff642ff",
  "f22afffaa8fffa88fffa84ffff88ffff34fff648fffa9cf446fcfc66ccf446defeeeeffffffcff47cfffff",
  "fcf44fccf446eg12/dfff6ecf447cffdffddfdf7dcf446cefe66eefccecfffdecffffffdf55fdcf45ffcf4",
  "46ccffced0f412f0fc320afebabaf6322ffffff4f4574ffffff4f45f40f41221ff1310f4f201f41224f457",
  "43f5f399fdfb95f557f2fe322afc9a80ff1f08ff9af4f41f8ffffffdfddfdafebabffffffffc222ff5333f",
  "f6666ffffffff4676ffffffff42f2ff4222fff222ff5333ff422fff4236ffff3bffdf33ff6666ffeaaaffc",
  "faafffffffffbaaff42faff43f3ff4666ffcaab4f4f6f4fc664cfccedef6666ffffff4f447fffffffcfccf",
  "c4f44664ff4644f46645f446f4f44747f5f7d5fdf754f44646fe666ffffff6ff766ffffff4f44fcffffff4",
  "f4464cfcced0fff6f0ffb600ff961efff6g19/4ff9f0ffffff9ff9f90ffb601ff97fffffff3fff79ffffff",
  "fffd756fff66ffffff0ff9608ff9f84ff9f88ffff34ffd648ff9e98fc8af8fcaa8ffffffafeaaaffffffcf",
  "fcfcffffffcfc8f8dfddff8ff8a88fcfa8ffffff8fc8bcbfdfb99fdfb9cfccecafeaaaafc8a88ff9a88ff9",
  "a8efeafa8fc9fbffffff8fc8a98fd8afaffaaacfdcefffffaaffffffdfddfdffffffdfd9f98fd8aa8ff8a8",
  "fffffffffeeeffffffbfdfb99fdfb9cfdcecaffaaaafd8a89ff9b98ff9a8cfd8f8ffffffcfdcecffd8a9ff",
  "c8afffffffff4023ff6222ffffffff4476fffffffff0f2ff5133fff022ff422fffffffff4036ffdfbbffdf",
  "33ff4466fffffffff8aafff122fff9aaff51fbfff1ffff666fffc8abff51af0fd3a00ff1a1ff73a2ffffff",
  "4f5ff4ffffff4f51f00f51a2fff5e40ff3a01f51a20f51b43f5fb91fdfb14ff5e42ff3a2afd9a80ff1a0ff",
  "ffffff51f8ff51f35f55f5affbaf8f446f8fc6608f4461af666fffffffcf4474ffffffcf44f08f4462ffff",
  "ff8fcee89ff462bf7777bf5f799fdf71ffffffafe662bfddf98ffde88ffde8ff44f8cf4ff7cf44648ffce9",
  "8fff6fffffff8f4061af6262ffffffcf4474ffffffcf40f0ffc8ea8ff0608ff2609f40628f4f74bf5f799f",
  "df71ffffffafeaeaafc8e88ff160ffffffcfc8f88f41f3cf4464ffc8e9g144/2f626f2fe2622f6263ef666",
  "6ffffff7f7777ffffff6f62f22f6f622fff622f62623f62622f62763f7f7bbffffb6f66662fe262afeaea2",
  "ff362affbef6f62fabffbfb6f6666efeeg10/c232ff4033ff6232ffffffff44f6ffffffffc8faff4032fff",
  "032ff4232ff4032ff403fff5f3bffdf3fffffffffe232ffc8bafff132fffdfeff40fafff3f3ff4476ffccf",
  "f4f4c6f4fce6f4f4c6fefeeefffffff4f4c7fffffffff4cff4f4c6fffffff4f4e6f5f4c6f6f6e7f7f5f7ff",
  "fffff4f4c6f6fee6fffddffffffffcffdef4f4fffcf4dff4f4c6fcfcfef0f602f0fef200f6021af6222fff",
  "fff4f6474ffffff4f60f00f60220ff0ff0f6f201f60220f60343f7f391fffff4f64f42fe222afe8a80ff12",
  "f8ff9f86ff2fa8f61f34f64648fe8a92f6a2f2fea2f2f6f23af6a22ffffff6f6ef6ffffff6f6af2ff6a22f",
  "ffa222f6a223f6a222f6a3f3f7f3bffffffff6ef62fea22afeaaa2ffb22affbaa6f6afaaf6bf36f6ef6afe",
  "aaf0f412f0fc32f8fcfadg12/4f4574ffffffcfc9fc0f41260ff12fffffff1f412f1f51353f5f3d1fdf35f",
  "f67f6ffe326afc9fc0ff1248ff9ac4f41fcffffff4f45649fd9bdg144/0f402f0fcf208fc8a9af6222ffff",
  "ff6f6676ffffffff40ff0f40220ff020ffffff1f5f332ff2363f5ff91fdf31ffffff2fe222afc8f8ffff20",
  "8fffa86f62fa8fc9ff4f446f8fc8a91f402f9fcfaf5f446fbf622g19/5f40ffffffff1ff02f1f422f1f402",
  "f1f403f3f7f3f1fdf3f5f446f7fe66fffccef5ff56f9ff9ff5f40ff9f41ff7f666f9fcfafcfccafffffff5",
  "fd531efe622ffffff4fcff4ffffffcfccf8ffffff4ff4204fc6205fc46f4fc4347fdf395fdf7f4fc4646fe",
  "622ffddb9cffdf8ffffffffc4f8ffffff4fc46fcfccedffffff4fcfff0f40ffaf6fffffffff4f44fffffff",
  "f4f40ff0f40ff0ff0ff0f4fff1f40ffff40ff3f5fff1fdfff4f44ff2fefffffffff0ff1ff8ff9ff4f40fff",
  "fffff4f44ffcfccg149/02f2fc2f02fff21af6222ffffff6f4474ffffff6f40f02f40226ff4642f42203f5",
  "f332f40343f5f393fdff16f44642fe222ffffff2ff120aff9a87f51f9ff41f3ffddfdafc8a9ff40ffffcaa",
  "8ff40a1fff2afffffffff44f4ffffffff40f0ff40a2fff8a8ff42afff62a2ff40b4ff5fbfffdfb1ff44eg1",
  "7/a0ffffffff40f8ff41f3ff44e4fff8a9"]

/-- Packed bitset 48 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask48 : Nat := sunMask% [
  "g290/767ffffe67fff6e7g26/77f5ffefeefff775ffefecg14/7ffdfffffffff775fffffffffeeeg14/66f",
  "eff77f7ffefedffffffbg10/7effff7afff2g24/3g10/77g23/dffffffcfff6dffffffafffaag10/efefff",
  "fa9ffff3cfff6dcfffb9ffffffffe6efff66fdffffeg10/5g10/77fdffeeeeg29/dg23/dg14/7dfdff77ff",
  "ffecedfffcefefffbfffe7e7efefefffe367ffffff4f6574ffffff5f7ff5ffe32e7ff5f59f6fa4g17/dfff",
  "fbdg14/e9ag11/ef4ffdfdffffffdffdfdffefeg10/363fffffffff767g21/3f3fff3aaffff7ffffbb3g52",
  "/effffbfafff3f3fff777fffffb6ffffffff7ffeffefdg15/57fffffffdffdfd6ff6ffffffff5fff75g18/",
  "7fff7f6fff75g24/cffcfcg12/dffdfdffff7fffff6g48/dffff64g16/7dg10/77g40/75ffffedaffabg13",
  "/afeaafffffffeffeg11/bg42/bfffffefffffffbfeaffffffffbffbefffeaffbg11/efefefbfffffffffa",
  "fcfffefffffbbg11/dffffffdffff9ffffffdg28/d9fffbddg23/bfffbbcffff8ffffffefffffffffa9g15",
  "/7effffbg11/77g10/9fffff77fffff7ffffb2g23/bfffffeg10/dag11/affff1g11/77ffff9affff7ffff",
  "f3f35ff7f7g24/5ff9fb3ffbfbfff5f79ffbf3g18/dfffff5ff5f7fffffffff9g17/1fbfff3f3g12/aff6g",
  "14/bf777fffffffeff4g10/7ff3efe66ag28/7g19/bffdfbg10/ebfff6faff7ff7ef76e7affdeg289/3f77",
  "fffff2e36ff6e7ff77f7g18/7f73fb3f6febffffff3fffe2g14/7g23/eaebg12/6f6afafffffbefeeeffff",
  "eg16/7ff7ff7f77ffffffff7ff7g14/7f7fffff77ff7f77g16/7fffff7g45/7fffffffff7f7f7fffffffff",
  "6fefefeeg23/dffefeg11/6e6g15/7f7fffffff4ffd6g23/ef4f6fffdf7dffff6c6fcfffffbffbffffffff",
  "efeefdg14/eefcffffffdffbfbefebaeffffff9fefe8g18/9fffffdffffdg23/bg14/efed9ffbfbeffafff",
  "ffaffefffeg13/effeg11/bfbffffafffffffbffag38/affbabfffffffffbabeffafbfffffbg20/e32g19/",
  "4f6d76fffffffff9fd6f676e5ff57g21/7f7f7fff35g12/affbfcffffffbfffaf4f79g10/65fd9ff9bdg14",
  "4/2ffe3fffffffeffeffef6f23ffffffff6e76g48/1fff3bg12/affcfeffffffbfffabef6ffabffdffff6c",
  "6fffffff3f7f3fffffaf5fffefbf632g19/5f71g11/dff7f6eg16/7f7f1fff3fdfedg10/eeffffffffbffb",
  "ffff65ffffffff7f666fffffafffffbg12/7ffff3fffffffffeg25/75ffeff9g17/dffffffffef67g26/ef",
  "faffffffffef6fffefedg20/7g21/7f73ffff73ff5ff5g26/1fffff5ff5g20/bfffff5f74ffffffffdffeg",
  "161/bfb7fffffbf7bfbffffff7f7f7fffffff7f7bfbff7f3b7fff7f3fff7bg18/7ffffbffff7g28/bfbff7",
  "ffbffffffbffbbbfffffffffbefffe7e7g14/65f4ffffffff73f3ff63aefffdffffebag15/7fffffffbg33",
  "/61f8ff73fbfffdfdfffffd"]

/-- Packed bitset 49 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask49 : Nat := sunMask% [
  "g292/7g11/eg35/eg11/eg41/eg29/efffffffbg11/efffffefff2g35/7g31/cfff6fffffffeg15/efffff",
  "ffdfffffcfffeg59/eg91/efffbg17/7g19/7g11/7fffff9g27/bg17/eg11/ef5g45/6g29/afffff7fffff",
  "bg53/eg25/eg11/eg29/dfffffeg41/eg147/7g53/bg17/eg65/bfffffeg19/bfffeg25/bg11/efffeffff",
  "fbg61/bfffffdg23/bfffbfdg117/eg11/eg11/ag37/dg29/dfffffbg11/9g83/eg17/bg99/eg313/3g11/",
  "efffeg25/7fffffffffefffffff3fffeg41/eg13/7g11/efffeg29/7g35/7fffff7g95/eg31/eg41/eg27/",
  "eg17/efffffffbg11/eg29/dfffffefffbg31/bg59/eg11/efffeg35/afffffffbg41/eg15/eg77/eg35/b",
  "g13/eg11/bg173/2fff3fffffffeg71/3fff3g13/eg11/bfffag17/efffffff3fff3fffffff7fffefbfff2",
  "g19/7g17/7g23/3fff3g43/7fffeg11/bg17/3g35/7g35/7g41/eg49/7g11/7g29/bfffff7g23/bfffff5g",
  "11/dg167/7g39/3fffff7fbg33/7g65/eg35/ag11/eg23/bg55/"]

/-- Packed bitset 50 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask50 : Nat := sunMask% [
  "g332/7g13/7g35/7g27/7fffff7g26/7g10/eg24/7g10/77g34/6g23/eg12/7ffff6g21/77g17/5g10/77f",
  "ffffeg70/7dffff77fffffcg17/7f7fffffffff3f7ffffff5ff574ffffff5ffff7fff33f7ff5f5dffff5g5",
  "4/5ffffdfffffffffdg18/6g10/7e7g23/3fff3ebffff7ffffbf3g52/effffbfafff3fffff777fffffbg33",
  "/dg11/dfffffeg13/5g29/5g29/cg22/7fffff6g48/dfffff5g28/77g40/75ffffedg154/efffffeg18/df",
  "fffffdg11/dg29/dg35/dffffdg16/edg21/bg12/7g10/9fffff77fffff7ffffbg24/bfffffeg10/dg12/e",
  "ffff1g11/77fffffbffff7fffff7f3fff7g26/dff9fbfffbfbfffdf7fffbfbg18/dffffffff5f7ffffffff",
  "f9g17/1fffff7g14/bff7g16/77g11/4g10/7ff3fff77bg48/bffdg12/ebfffefaff7ff7ff76e7ffffeg28",
  "9/7ff7fffff3f3fff7fffffff7g20/73fb7f7ffbffffff7ffff3g59/bfffffbg26/7fffff7g11/7ff7g14/",
  "7f7fffff77ff7ff7g68/7fffffffff7f7f7fffffffff7feffffeg40/7eg29/d6g23/ef5f7g12/d6g42/cff",
  "ffffdg17/9ffff9g18/9g10/dg23/bg27/afffffaffffffeg16/eg11/bfbffffafffffffbffag38/bg14/b",
  "abfffafbfffffbg21/bag41/eg35/bg13/bffbffffffffbfffeffffbg164/3fff3g27/7f7g49/1fff3g13/",
  "bg11/bfffbfff7fffbfffffff7f6fffffff3f7f3fffffafffffefbf77ag19/7ff7g14/7f7eg20/3fff3g25",
  "/bfffffff77ffffffff7f766fffffafffffbg17/bg35/75fffff9g28/67g29/ag10/6g27/7g21/7f7bffff",
  "73ff7ff7g26/1ffffffff5g20/bfffff7f75g11/eg161/bffffffffbffbfbffffff7g11/7f7bfbffffbb7f",
  "ffff3g28/bg33/bfbff7ffbg10/bg10/beffff7eg27/73fffff3affffdfffffbg24/bg33/79f8ff73fbfff",
  "dfdfffffd"]

/-- Packed bitset 51 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask51 : Nat := sunMask% [
  "g346/7g377/bg18/7g18/7ffff7ffffff7ffff59g22/dg22/bg13/5ffffdffffffdffffdg17/bg10/e7g23",
  "/bffffabffff7ffffff3g59/afffff3ffff7g72/7g22/7fffff77g29/eg77/dfffff5g28/77g40/75g10/b",
  "g17/eg71/efffffffbg15/eg25/bg15/effffffbg18/dffff9g35/ddfffffdg29/dffff9g106/bfffffeg1",
  "1/bg11/eg37/5g29/5ffffb3ffffbfffff79ffffbg18/dfffffdffff7g35/3g12/bg17/bg28/3fffffbg48",
  "/bffffbg10/effffffafffff7fffff7g294/3g10/bg11/7g18/7ffffbfffffbffffff3ffff3g59/bfffffb",
  "g35/7g34/77fffff7g78/7fff7g11/eg73/dg27/ef5g23/bg41/dg17/9ffffdg18/dg52/dg22/eg35/afff",
  "ffffbg41/bg15/ag313/3fff3g17/ag61/1fff3g13/bg11/bfffag17/6fffffff3fff3fffffff5fffeffff",
  "fag19/dg17/7g23/1fff3fdg41/7fff6g11/bg53/77fffff9g17/dg10/77g29/ag10/6g49/7g11/7g29/9g",
  "29/bfffff5g11/dg173/bffffbg18/7fffffffff3b7fff7f3g28/bffff7g30/bfffffbg137/8g11/dfffff",
  "f"]

/-- Packed bitset 52 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask52 : Nat := sunMask% [
  "g290/767ffffeffffffeg33/efefffffffffefeg28/77g10/eg16/77fffff7ffffefeg19/efffffefffeg6",
  "7/cfff6fffffffeg15/efffffffdfffffcfff6fcg13/eeffff77g28/77ffffeeg70/7dffff77fffffeffff",
  "fcg14/efffefffffeg19/5fffffffff2fffffff9fffag23/bg29/ef5g21/eg10/bg11/7eg28/3ag10/bbg5",
  "3/effffbg11/77fffffffeg11/eg29/dffdfffff6ffffffffdg29/eg147/7g41/7fffffefeffag14/efeee",
  "g22/bg42/bg28/beffffbg14/efffeg13/cfffeg25/dg41/9fffffdg29/dg11/efffffffffag16/7g29/9g",
  "17/bbg23/bg16/dg12/bffff1g11/7fffff9bg10/bffdg29/dff9fffffbffffffffbffbg20/dg20/dg17/9",
  "fffffbg14/eg17/bf77g22/7fffefe66g52/dg12/effff7ffff7fffef77efaffdeg289/7g11/6ff7eg25/7",
  "f73ff7f6fefffffff7fffeg39/eg15/7g11/effeeg21/7fffff7g29/7g13/7g69/7fffffffff7fff7fffff",
  "ffff6fefffeeg26/efeg11/6eg26/6ffd6g23/ef7f7fffff7ffffffc6feg17/eg29/dffbffefffag83/ef9",
  "ffbffeffafffffbffefffeg28/bffffffafffffffbffag38/eg14/bag33/eg36/dffffefeg49/eg15/efdg",
  "13/edffdffdg146/2ffe3fffffffeg71/1fff3g13/effcffffffffbg20/c6fffffff3fff3fffffff7fffef",
  "bf67ag19/7ff7g14/7f6eg20/3fff3fffeg21/bfffffff77ffffffff7fe66fffffafffffbg17/bg69/ef6g",
  "39/ef6fffefeg21/7g21/7f73fffff3g32/9fffff5ff5g26/5f75ffffffffdffeg164/7fffffbg23/7f7ff",
  "fff7f3fffffff3g33/7g47/bg10/bffffefeg27/73ffff63afffffffffebeg23/bg33/7bffff73fffffdff",
  "ffffff"]

/-- Packed bitset 53 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask53 : Nat := sunMask% [
  "ff77bffff7f3ff7fffbfffbbffffffdff777g15/77fbfffbfffdffffffffb5f7ff7bf5ffbfffffffff577g",
  "12/1ff5ff9fffbf7fffffdf55fb7fdf7fbffdfbbffbg29/dfdfffffffffdffffffffbffbfffffff9ffffff",
  "fffdffbffffbg11/dbffbffbff9ffbffdfbbff9f9fffffffffdg11/dfdfffffffffbbffffbffbf7bbg19/7",
  "fffffffdbff7fff3g13/7f7b3fffffffbfdfffff5f7g10/bbf3fff3fbffbbfffffffff5bffffdfffffdfff",
  "bfff3g13/bfffb3g30/bfff3ffffff3g10/7fbffffbbfff33ffff7ffffffbg10/bg13/bffffbffff7fffff",
  "bbff7g12/7g17/dfdffffffffd7ffff55g23/dfdg21/7ffffdffffffffdffffffff5fffff57ffffddfdfff",
  "dfdfffffffff7f3fffffffff3b3ffffffdffdfdffffff7ff7ffdff17f3ff7bffffff1ffffff5ff5757ffff",
  "9dffffdfff57ffff3fbbfffbf7ffdf3dff9g17/dffbfffbbfffffffff37ffff3ffff7ff7g11/7g14/73g11",
  "/7f3ffffffff73f7g10/77ff777ffffbfbg15/bfbff7ffffff3fffff777fffffbff7f7g27/77g10/ddffff",
  "77fffff57fff57f7ffdffffff57fff5ffffffff7ffff77fff777g10/77ffffffff7g13/77ffddff3fff7ff",
  "fff7g54/3g12/7ffff9g10/7d7fff7fffffff9fffff9ffff97g10/b7fff77bffff9g174/dffffdffffffdf",
  "fdfffffdffdffdg25/ddffffdfffdfdg15/dfdg27/dfdg153/7b3fff7fffff3bbffffffff5ff5ffffffffd",
  "5ffff51fffffdfffff7f1ffdffbffffbdffdff9fffffffff5f5fff3fbffd9g16/7fffff55f3ffddfdfffff",
  "fff7ffffffff7ff7fffff7fffffffffdf7d75g12/dfdd7fffffffffdffdffffffff7f77ff7fffdfdffdg10",
  "/77fffdffdffdg10/5fffdfffffff7ff5g294/3ff3fffff373g11/7ffffff7fff77fffffffff7g17/7g14/",
  "bffffbfffffbg10/77bfffff3ff7f3bg11/bffffb7ff7f7g16/77ff7fffffffb3ffffffff5ff7g14/5f7ff",
  "fff3fff5ff7g14/5fffffdf3g15/dfbg27/5ff7ffffff7fff7fffff7g34/dffdffd7g16/dff7fff7f7g14/",
  "d7g10/dg14/7fffffdffdfffffd7g30/bffffffdffdfdffffffdffdfffffbff9ff9fffffff9fffffffff9b",
  "dffffffdffffffffdfdbffffbbffbbf9fffbf9ff9f9fffffffff9fffffdffbffdbg145/bf7b3ffff33g19/",
  "7f7f7g16/3ff3ff77g13/7f7337ff7fff3fff37ff77f7ffffffbffbff3fff77bffbffff7fffffffff7f77g",
  "152/3f7f3fffff3fffffffff7fbfffffffff7f7g49/3fdf3fffffff7fffffbfffffffff3f9fffbfff7fff9",
  "fdfff7fff7fffffff3f773fffffbfffffffbf77bg19/5ff7ffffffff9fffffff77fffffdff5f75ffff7fff",
  "1fff3fffffff7ff77fffffff5ff57fbfffff7f7fff9ffdff7f777fffffbg16/7fffffff7ffffff5g11/dfd",
  "dffffffff5ff5ffffdffdfffdffffffff7fdffdg38/dg11/d5g299/7g17/7f7ffffff7ff7f7g18/7ff7fff",
  "ff7ffffffff7ffff7ffffff7ffff7fff7f77ff7f7fffffffff7f7g15/7f7g22/bg11/bfffffffff7ff7g22",
  "/bg15/7fb7ff7fffffffbbg23/7ffffffff7fffff7ff3ff7ff7ffffbf"]

/-- Packed bitset 54 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask54 : Nat := sunMask% [
  "g308/7g37/7g15/7g19/7g17/7g15/7fffffdfffffdg61/7ffffff7g10/7g11/77ffff7g41/7g22/7g17/d",
  "g10/d7g31/dg26/dffffffffdffffffff5fffff77fffffdfffffffdg11/7fffffffff3f7ffffffdffdfdff",
  "ffff7ffffffff37f3ff7bffffff5ffffffdg20/77fffffffbfffff7ffff7g21/dg18/7g12/7g11/7g15/3g",
  "13/3fffffffff7f7g10/77g27/bfbfffffffff3fffff777fffffbffff7g28/7g11/dfffff7fffffd7fffff",
  "f7fffffffffdg18/77g52/7fffff7g83/7g13/9fffffbg17/7fff77fffffdg179/dffffffdg41/dffffdg2",
  "3/dg29/dg153/7f3fff7fffffbfbg21/5fffffbfffffdfffffff3g27/5f7fffffffff9g23/7f7g444/3ff7",
  "fffff3g35/7g62/7g17/bfffff7ff7g22/7fffffffbfffffffff7ff7g16/7fffff7fff7ff7g22/7g45/7ff",
  "fffffff7fff7g64/dff7fff7g16/d7g25/7fffffdffdfffffd7g37/dffffdffffffdg11/dg10/9g18/dg10",
  "/dg12/9fffbffffffbg22/bg154/33g21/7f7g16/3ff3ff7g14/7f7337ffffff7fff37g12/bffbff3ffff7",
  "bfffffff7g11/77g152/3fff3fffff7fffffffff7fbfffffffff7f7g49/3fff3g13/bfffffffff3fbfffbf",
  "ff7fffbfdfffffff7fffffff3fff3g13/bf77bg19/7ff7ffffffffbfffffff7fffffffff7f77ffffffff3f",
  "ff3g19/7fffffbfffffff7fffffffff7f777fffffbg16/7g28/ddg11/5ffffdffdfffdg52/dg11/d5g326/",
  "7g23/7g17/7g11/7g69/bg21/7ff7g22/bg15/7fb7g10/bg24/7ffffffff7fffff7ffbff7fffffffff"]

/-- Packed bitset 55 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask55 : Nat := sunMask% [
  "ffffbg13/bfffbbg38/dffffffffbdg35/9g22/bffffffbffffbg153/bfffffbffbfffbg28/bg32/bg20/b",
  "ffbg223/dg32/dg26/dffffffffdffffffffdg20/dg22/bg25/dg16/dffffffdffffdg24/bg35/bfffbg66",
  "/bg35/bg41/bg144/bg94/dg23/dg18/bffffdg174/dffffdffffffdg41/dg10/dg17/dg29/dg209/dg29/",
  "dg489/bg92/bfffffbg17/bg39/bfffffffffdg29/dg25/bg15/dg87/dg125/dffffdffffffdg34/dfffff",
  "fdg11/bffffbbfffff9g10/dg18/bfffbg751/dg11/dfdg17/dffdg520/bg11/bg108/bg10/bf"]

/-- Packed bitset 56 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask56 : Nat := sunMask% [
  "ffffbffffffbg46/bfffdffffffffbdg41/9fffbfffffffdfdffbg206/dg35/dg53/dg182/dffffffffdg3",
  "2/dg26/dffffffffdffffffffdfffffdg14/dg11/bg42/bfffbffffffdffffffdg29/bg11/dg28/bg65/bg",
  "53/bg23/bg144/bg94/dg18/9g28/dg179/dffffffdg41/dffffdg23/dg29/dg188/dfffffdbg16/dg35/d",
  "bg470/bffbfffffbg116/bg49/dg17/dfffffffbfffdg23/dg105/dg77/dg47/dffffdffffffdg22/dg11/",
  "dffffffdg10/dg12/dfffffbg465/bg81/dfbg25/dfffbg109/bg29/bg11/bg47/dg11/dfdfffffffffdff",
  "fffffdffdg56/dg463/bg77/bg42/bg12/"]

/-- Packed bitset 57 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask57 : Nat := sunMask% [
  "ffffbg13/bfffbbg10/7g27/dffffffffb5f7g19/7g13/1fffffdfffff7fffffffdffb7fdf7fbfffffbg64",
  "/bg30/bfffffbfffffbffffbg39/bbffffbffbf7fbg19/7ffffffffbg20/7g11/bg20/bff3g19/7g161/7g",
  "12/7g17/dg10/d7g31/dg26/dffffffffdffffffff5fffff7fffffddfdfffdfdg11/7g10/b7g28/7g12/5f",
  "fffff5ffff5ffffffdffffdffff7g18/7dg23/bg25/7ff7g11/7g14/7g14/3ffffffff7ff7g11/7g11/bg2",
  "0/7g13/77fffffbg144/3fff7g60/bg28/7d7fff7fffffffbfffffdg17/7fff77fffffdg174/dffffdffff",
  "ffdg41/dg10/dg17/dg29/dg166/bg12/5g29/5g29/7g41/dg438/3ff7fffff37g23/7g10/7g62/7g17/bf",
  "ffff7ff7g18/77ff7fffffffb3ffffffff5ff7g16/7g12/7g22/bg15/dg29/dff7ffffff7fff7g64/dff7f",
  "ff7g16/d7g25/7g14/d7g37/dffdfdffffffdffdg29/dffffffffdffffffffdffbffffbfffbff9fffbfdff",
  "dfdg15/dffbffdbg154/77g21/7f7g16/7g20/7f7777ffffff7ffff7fff7f7g12/7fff77ffffffff7fffff",
  "ffff7f77g156/bfffffbg11/bg105/dg15/3f7g15/bf77g23/7g26/7f77ffffffff3g11/7ff7g26/bfffff",
  "7f77g23/7g28/dg24/dg64/d5g299/7g17/7ffffffff7ff7g38/7g11/7ffffffff7ff7ff7g54/bg21/7ff7",
  "g52/bbg32/7fffff7ffbff7ff7ffffff"]

/-- Packed bitset 58 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask58 : Nat := sunMask% [
  "ffff7ffffff3g11/3ffffff5fff77ffffff7f7ff7ff7f7b3fff77ffdffffffff35f7f77g12/dfff77fffff",
  "fffdfffffffffbffffb5f5fff9f5ffbffdfffffdg191/7g13/7g15/7f7g17/7fffffffffdg17/7fffff7g1",
  "1/dg161/7g20/dffffffff5ffeff7g23/dffdg26/dffdg14/5fffff7fffff7ffffffffdffffbffffff7g10",
  "/b2ffffff5fdf74ffffff5ffff6ffff3f3fffb5ffdff1fffff2dfdfffffdffdg10/7fffffffbfdfbbg12/5",
  "g13/dffdfffffbg10/63g10/e6g11/6g11/6ffffebffff67fffff3g11/7g10/77g16/aag10/eag16/6ffff",
  "ffbffff7g53/7g29/77ffff77g52/7fffff6g36/eg11/dfffff5g17/dg10/75g35/7ffff75ffffedbfffag",
  "53/bg35/efffffffbfffeg11/efffffffbg21/efffffefffffeffffffeffffffffdffdffffffdfdg13/eg1",
  "2/effffffffdffddfffffdfffeg12/cg10/efdfdg17/dfefffffag17/ag29/bfffffbg29/bfffffeg11/ag",
  "11/eg17/efffffbfff7ffffffff3g11/3ffffffffdfffffffff7f5fff3f7ffbg11/bffffff7f5ff77fdg14",
  "/7ffffffffdffbg14/5fffff5ff3g22/73ff7fefff7g11/5f7fffffffff7ff7ffff7bffffffffdff9fffff",
  "aff7ff7ff5ffffffffbg17/9g10/ebff7fffff5ff7ff7fe7ffffeg289/3g10/3ff7ffffffff7ffffffff7f",
  "f7ffffff7f7fffff7ffbg11/3fffff7ff7g14/bg17/bg18/bffffb7f7ff7g16/77ff7fffffffbfffffffff",
  "7ff7g14/7f3fffff37ff7ff7g68/7fffffffff7f7f6g11/eg35/6fffffffff5fffffdfff7f7f7fff7fffff",
  "ffffdfff6fffffffffdg13/ef5f5fffdfffffff5fffffffffbfffag25/dffffcffffffdg22/9fffffaffff",
  "fdffffffdfffffdffffdg10/bbg11/bg16/edg438/3f7f2fffff6fffffffff7fafffffffff7f7fffffffff",
  "7g39/1fff3g13/bg11/bfffbfff7fffffdfffff7f6fffffff3fff2fffffafffffefff7fag19/5g11/9fffe",
  "fff7fffffffff5f7fffffffff1fff3g33/7fffffffff7f7f6fffffag31/5g11/dffffeffffff5fff75ffff",
  "fdffffffdffffdfffffdg10/67g36/7fff6g27/7g21/5f5fffffffff7g19/5fffffdfff1fffffdg23/bfff",
  "ff7f7g11/dg171/bf7ffbg18/7f7ffffffffb7g17/7f7fff7f7ffffffffbg24/bffffbg11/bg56/5ffffff",
  "ffbffffffffdg11/5ff7ff7g41/7fffff7ffbfffffdffffff"]

/-- Packed bitset 59 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask59 : Nat := sunMask% [
  "g332/7g13/7g63/7fffff7g173/7g29/7ffeg74/7fffff7fffff7g13/bffffff7g11/7g10/76ffffff7fff",
  "f6ffffff7ffff5g11/3g30/bfffbbg12/5g16/dg17/3g10/e7g23/effffebffff77fffff3g23/7g142/7g5",
  "9/7fffff6g48/dfffff5g70/75ffffffbfffag89/efffffffbg15/eg29/efffffefffffeg18/dffffffdg2",
  "8/eg11/ddfffffdfffeg53/eg83/bfffffeg11/bg11/eg36/3g11/bg18/7fffff3ffffbg11/bg65/3g22/7",
  "7ff7fefff7g23/7ff7ffff7bg26/7g26/9g10/ebff7fffff7ff7ff7ff7g452/7g17/7ff7g14/7f7fffff77",
  "g74/7fffffffff7f7f6g11/eg45/7g17/7fffffffffdfffeg23/ef5f7fffdfffffff7fffffffffbg34/cff",
  "ffffdg22/dg18/dfffffdffffdg41/dg438/3fff3g15/7fbfffffffff7f7fffffffff7g39/1fff3g13/bg1",
  "1/bfffbfff7g11/7f7fffffff3fff2fffffafffffefff7fag19/dg19/7g21/1fff3g33/7fffffffff7f7f7",
  "g37/dg11/dffffeffffff5fff75fffffdg17/dg48/7fff7g27/7g21/7f7fffffffff7g29/5g29/bfffff7f",
  "7g183/bffffbg18/7f7ffffffffb7g34/bg41/bg56/7g35/7g41/7g14/dffffff"]

/-- Packed bitset 60 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask60 : Nat := sunMask% [
  "g11/bg18/dg31/dffffffffbdg31/dfffffffffbfffffdfdfff9fdffbffffffffdg287/dg191/dg59/dg17",
  "/dg25/bg49/bfffbffffffdffffffdg29/bfffbg13/dg22/bg65/bg40/bg36/bg227/dg59/dg179/dfffff",
  "fdg40/ddg214/bg32/dg20/bg14/dg50/bg23/bg50/dff9g23/bg342/bg125/bg75/bg259/dffffdffffff",
  "dg22/dg11/dffffffdg10/dg10/bg469/bfffbg79/bfffbg13/bg11/bfffbg25/bfffbfffffbg31/dg11/9",
  "g17/dg11/bfffbg53/bg31/dg11/dg11/dg10/dg17/dg623/bg12/"]

/-- Packed bitset 61 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask61 : Nat := sunMask% [
  "ffff7ffffff3g22/77g26/dg11/7ff7g26/dg14/bffdg209/7g13/7g15/7f7g51/7g173/7g29/5g29/dg29",
  "/dg17/5fffff7g19/bffffff7g22/76ffffff7g11/3fffb7fffff1ffffffdg29/bfffbg13/5g34/3g40/ef",
  "fffff7fffff3g23/7g29/eg28/7g83/77g58/7fffff6g54/5g70/77g154/efffffefffffeg18/dffffffdg",
  "28/eg11/ddfffffffffeg53/eg53/bg29/bfffffeg11/bg11/eg27/7ffffffff3g38/7g14/bffffffff7g4",
  "7/7ffffffff3g23/7ff7g17/dg11/7g17/dffdfffffaff7ff7ff5ffffffffbg29/bff7g14/7g470/7ff7g1",
  "4/7f7fffff37g84/7f7f6g11/eg45/7fffffffff7f7f7fff7g37/ef7f7g21/bg34/cffffffdg22/dg11/df",
  "fffffdg10/dg10/bg469/3f7f3fffff7g21/7f7fffffffff7g39/3fff3g13/bg11/bfffbfff7g13/7fffff",
  "ff3fff2fffffag31/dg19/7fffffffff5f7fffffffff3fff3g33/7fffffffff7fff7g37/dg11/dg11/5fff",
  "f7fffffdffffffdffffdfffffdg48/7g53/5f5fffffffff7g19/7fffffffff5g29/bfffff7f7g219/7g25/",
  "7g33/bg73/5g17/dg17/7g41/7ffffffffbg12/"]

/-- Packed bitset 62 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask62 : Nat := sunMask% [
  "g332/7g13/7g63/7fffff7g11/dg161/7g29/5ffeg56/dg17/5fffff7g19/bffffff7g11/7ffffff5fff74",
  "ffffff5ffff6ffff7f7g10/5g36/bfffbg13/5g33/6g11/e7g23/6ffffefffff7ffffff3g23/7g28/ebg16",
  "/6ffffffbffff7g143/7fffff6g54/5g17/dg52/75ffffedg148/efffffefffffeg18/dffffffdg28/eg11",
  "/ddg57/efffffag83/bfffffeg11/bg11/eg17/efffffbg12/3g11/bg41/bg65/3g22/77ff7fefff7g23/7",
  "ff7ffff7fffffffffdff9g14/5ffffffffbg29/bff7fffffdfffff7fe7ffffeg289/3g125/bfffff7g25/7",
  "g17/7ff7g14/7f7fffff7fff7ff7g68/7fffffffff7f7f6g11/eg45/7fffffdg11/7g13/efffffffffdg13",
  "/ef5f5fffdfffffffdg39/dffffcffffffdg22/dfffffeg12/dg10/dg10/bg469/3fff2g15/7faffffffff",
  "f7f7fffffffff7g39/3fff3g13/bg11/bfffbfff7g11/7f6fffffff3fff2fffffafffffffff7fag19/5g19",
  "/7g21/1fff3g33/7fffffffff7f7f6fffffag31/5g11/dffffeffffff5g10/dg17/dg48/7fffeg315/7g33",
  "/7g133/7g17/dg17/7g41/7fffff7ffbfffffdffffff"]

/-- Packed bitset 63 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask63 : Nat := sunMask% [
  "g144/affag11/cffeg14/dffffffffeffdfefffafeffffffaffafefffefeg21/dffaffafeffffffbffffef",
  "fffffeffffefffdffeffcffaffdff6f666faffa27fffaefbf73b7g18/6fc7f4efeaaeffffffafebacfff72",
  "eg12/bfffffff5775ffffffbfdeff2fff36affbae6f6ffeff73f7efcfecffcffdffffefeffff7ffff7feff",
  "fefffffffcffffcffffffcffff4g12/dfff75ffff66g12/dfff75ffff6dffff66efffffdfffefffffeceff",
  "ffedfffffcfff6cdffffdef6effffe6fffff4ffefeg12/5g10/c7fcefeefeg17/eg12/dffffdff47fdffff",
  "ffffdffffffffcffffffff5ffdff77ffcfccfddffcfdffffffaffff7g11/7ffffff4fff74ffffff5ffff4f",
  "fff37ffffffcfff74ffffbeg12/9fffbdg18/6ffff7cfffff6ffffdffffffdfffffbg13/e36fff737fff67",
  "e7ffffffff7ff6ffffffffeff6ff63a6fffffffffb37ff672g18/7fffffffffbfeg15/bafff6ffeff73fff",
  "ff766ffebef6fff6feff66fffdceg13/5ff57fffffffdfddfcff76e7ffffff4f5e65ff557g13/7ffffffff",
  "f657ff676ffffff6fff66ffffff6f7ffeffffffcff464g10/6fffff6fffff6g30/eg12/0fffecffff7g23/",
  "756fff67ffffff0fff6f8fffffeffffeffffff5fff75cfffedg144/efffefafffafffffefffffefffffffd",
  "ffffdffffffdffffdefffbeg16/eeg12/9fffbdfffffdafffaeffffff9fffbdg11/cffffffefffffffffad",
  "ffeag10/427fff6af7ffffffff6e76fffffffffdf6ff7377ffffffff4a7g27/4f7g10/cffffff76fffdfef",
  "f7ffffff1ffff667fffc8ffffffffbff3f7fff7effffbafffffffeffff6ffffffcff5f6eff3ag10/bf6g18",
  "/dfffb7fff5e7aff7beeff9ff9fffbg12/efff3f7dff5f7affbafaf66ffaff7f7ffffffff77ffffffffcff",
  "475ffffffefeff7efe666ffffff8ffefcg18/9fff75ffffffafe666bffdff8fffee8fffecfffffcdf7ff7e",
  "f66669fffedg14/60efaf63e7ffffffcf4f7fffffffcff5f7ffeeefffffffaffbe7ffec77g12/9ffff7fff",
  "fffffeeefefcaff8fff67ffffffefffffdf5dffff7777ffc8eg145/7ff66feff267ff6a6fff7ff7fffffff",
  "f7777ffffffefe7fe7f6f6fffffff6f6a66ff6e66g24/6fef76ffebff6fff76efffef6ffffeffffffefeee",
  "g17/77ff5f7fff7fb7ffffffff5ff7ffffffffdfffffff3fffffffff7f77ff5f77g16/3g11/7fffdg17/7g",
  "11/5fffffdfff7fff6fffff7fff5f6feffeg11/e7g13/6ffeg10/7f6fff5cg22/7d6feffeefffddfffffff",
  "feffdef6f5fffdf5dffffdd6fcfdg17/e8eg13/cfecfcffffffdffdffffebfeffffff8fffedffecaeg12/9",
  "ffffffffdfdafffaebffbff9fffbf8ff9fceg13/effe9ff9bdff6affafeaafffffefaf6bb7ffffffeffefe",
  "ffffff6feff6ff6eafffffff2f6aa7ff6ee6g20/6fff3ffbf7afebffafffaeeffbaf6f6ffefffff77ffeff",
  "afeaaf6ff76fffe76fffefeg15/6d7fffffffdfedff6f67f6g14/65g14/5fff75ffffffffeff6efefff5ff",
  "f74effdeeef6fffffffff4f656eg150/2ffa2fffffffffc8eg15/6e7eg32/5f3g13/3fff3dffffff6feaae",
  "aff8ffffff2c8ffffcef6ffebfd9ff6f6e6fffffff3f6f2fbfefefffffffbf67ag19/7ff7g14/7f6effff7",
  "f3g13/3fff3fffffff7fe66fffffff7fffffbfffffff7fffffffff7f666fffffafffefafffffffffdf7fff",
  "efafffffffffcffcffffffffcffcg14/df75ffef6g27/ef36g20/cffcffffffffcf6fffcfedg291/6eg11/",
  "7fefe7efffffff6fe77effffff6fefffefef6effffff6fef6eg18/7ffffffff76f6fe66effffff6fff6eg1",
  "5/7g11/eefff6affffeaafffcfeffffeefffffffff4cf4g11/7ff6ba6ffffffffcaefff6ea6g16/bdff4dg",
  "19/4ffffffff6ffeff59ffff7cf4fff8ed"]

/-- Packed bitset 64 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask64 : Nat := sunMask% [
  "g290/777ffffag11/bg40/ebeg28/77fffffffffdeg16/7ffffff3ffffcfffffdg19/7fefffefffffffeg1",
  "1/eg51/6fffffffeg15/eg13/efff6fdg13/e6fffff5ffefeg12/5g17/eg52/dg17/5fffff77ffcfefffdf",
  "feg32/6fff7fffffff7fffffffff7fffffffdg27/bg63/e3g11/7eg28/3g11/b3g53/eg10/3fffff77fffe",
  "fff7ffffffff7fffffcg14/5ff5ffffffffdffffffff6ffffffff5ffeg20/7g47/cff5g24/7g77/7g41/7f",
  "ffffeg167/eg25/eg35/bfffbg43/efffffffffaffffbg10/c2ffffeag40/cbg28/cg12/cg28/e6ffffc8g",
  "11/bg32/dffffffffbg11/bg20/dffffffffdg11/dg23/bfffffdffbfffffbg19/77ffffffffeff4ffffff",
  "ffefffffeff67g52/dg12/efffffffff7fffef77efbfffeg15/ecffefefefffffffcfcfffffffffcffffff",
  "ffeg12/eg19/dg17/efceg34/ccg146/7ff77g11/7g25/efffff7f7f7fffffff7fff6g39/eg27/effeeg23",
  "/7fff7g31/7fffffffff7f7g69/7fffffffff7fff7fffffffff5f7feffeg12/7g13/eg13/7g30/d6ffffff",
  "fffdg13/efff5fffff7ffffffd6fcg19/eag16/efffffffffdg41/9g49/efff9ffbbffffbg26/effeg26/7",
  "ffag38/eg15/eg33/e7g22/6d7g13/eg35/7fff7g13/eg15/efff7fffffffff4f65eg151/3fff3g10/cg17",
  "/e7g49/3fff3g13/effcg20/bffdffeffe6fffffff3fff3g13/bf67ag37/7f6eg20/3fff3g33/7ffffffff",
  "f7fe66fffffag17/7fffffbfffffffffeg101/ef6fffefeg307/efe7ffffffffefefffffffff6g17/7feg3",
  "0/7eg34/7g11/eeg15/cg17/4dg16/7g11/cfeg28/dg28/7fffff7fffff7dffffffff"]

/-- Packed bitset 65 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask65 : Nat := sunMask% [
  "g144/bffbg29/dg17/bg44/bg11/bg20/dg11/dg11/bfffffbffbf73bg19/7ffffffffbg76/73g30/7g30/",
  "7g17/7g22/77ffff7fffff77g44/7g12/7g17/dg10/dffdg36/dffffdg14/dffffffffdffffffffdfffff7",
  "7ffffdffdfffdfdg11/7g11/7g11/dffffff7ffff5ffff7g12/5g18/dffffdg18/7ffff7dg23/bg297/7g1",
  "1/7g48/dg28/757fff7fffffff3fff7fdg17/7fff75fffffdg179/dg11/dg47/dg17/dg11/dg17/dfffbg1",
  "1/37g17/7g16/37g39/df7g10/dffffff7g16/1fffff77fffddg37/7ffffffdg22/7g18/dg10/7g41/7bff",
  "fffff7ffffffff7ffffffff7fffffffffdffd75g11/7ffff7g12/dg23/dg10/77ffffffdg16/ddfffffff7",
  "ff7g21/7fffff7g12/7g77/77g14/7g159/7ff7fffff377g11/7g10/77g60/7fff77ffffff7ffff7g40/77",
  "ff7fffffffb7ffffffff5ff7g16/7g12/7g22/bg15/dg39/7fff7fffff7fffff7g31/7g20/dg23/d7g10/d",
  "g20/dffdfffffd7g37/dffdfdffffffdg41/9ffffffffdfdbffffffffbff9fffffdffdfdg18/bffdg24/bg",
  "73/7ffff7g10/bg18/7g15/77ffff77g21/7f7g13/7ff7g32/7fff77g18/7fff77ffffffff7fffffffff7f",
  "777g151/3ffb3g10/bg16/7f7g33/dg15/3fff3dffffff7fffffbff9ffffff3fdffffdffffffbff9ff7f7f",
  "7fffffff7f7f7g13/bf77bg61/3fff3fffffff7ff77fffffff7g23/7ff77fffffbg33/dg11/dffdg74/dff",
  "dffffffffdg300/7g17/7g62/7ffffffff7ff7ff7g29/7g46/7ff7g11/7ff7g71/7fffff7fffff7ff7ffff",
  "ff"]

/-- Packed bitset 66 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask66 : Nat := sunMask% [
  "g297/bbffffbfffffbbg69/df7fffffffffdg12/bg10/7bffffdfffffdg21/efffeg19/effff7g23/7g16/",
  "77ffff6fffffffeg15/efeg11/efff6g15/eefffff5ffffeg12/dg11/7fefffefeg50/dg17/5fffff77fff",
  "fecfdg17/7g11/7ffffffcffffcffffff5ffff6ffff7g12/4g18/dffffdg30/effffdg12/bg14/36g10/7e",
  "7g11/eg11/6fff3eeg11/7fff7g19/7g27/bfffffffefff3fffff767g21/dg17/7g11/dfffff6g13/5g29/",
  "5g29/efffffffffcg12/7fffff6g36/eg46/77g29/eg10/75ffffedg154/efffffefffffeg12/dffffffdg",
  "10/eg17/eg12/dffffdfffffdg29/cg16/edfffag17/ag12/7g10/dfffff37g41/7g10/cg29/67g16/7f7f",
  "ff7fffffbffffffffeffffeffffffcff5feeff3g13/7g18/dffffffff5f7fffffffff9g19/efff3fffffff",
  "fefffffaf7ffffffff7ffffffff7fffffffffeffcffffffffeffff7efee6eg11/cg18/bffffdg12/bffdff",
  "ffffffbg10/cffffffef6ee7bfffeg289/7ff6fffff2e7ff6feffffff7g21/7fe7f7g14/6ffeef7g32/eg1",
  "5/effffeffffffefeeeg21/7ffffffff7ffffffff7ff7g16/7fffffffff7ff7g22/7g45/7fffffffff7fff",
  "7fffffffff7feg31/effeg10/7fffffdcg23/d6fffffffffdg13/ef6f5fffdfddffffdd6g21/ebg14/cfee",
  "fcffffffdfffffffebfeg14/eefeg12/9g10/dfffffffffbg11/bg16/efffbfffbffffafffffaffffffefe",
  "ffbbfffffffeffefeg11/effffeg16/efeg30/eg14/bafeffffeg12/efffefffffffffe77g21/6f7g13/6f",
  "f7feg14/e7g14/7fff77g12/eg15/efef7g11/67g152/2fff3g11/eg15/6f7eg48/3fff3g13/ag11/bffff",
  "fff6ffebfdfffef6f6fffffff3f6f3fffefefffffffbf67ag19/7ff7g16/6g21/3fff3g25/bfffffff7fff",
  "ffffff7f666fffffafffefbg17/bfffffffffeg32/dffeg53/effcffffffffefeg313/efe7ffffffff7fef",
  "feffffff6fffffffefeeg30/7ffffffff7eg34/7g12/effffbfffffbafffefeg15/6ff6g11/7ff7beeffff",
  "ffffeg25/bg33/6ffeff7bffff7fffffffff"]

/-- Packed bitset 67 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask67 : Nat := sunMask% [
  "g144/bffbg11/cg17/dffffffffeffffefffafeffffffeffffeg27/dffaffffeffffffbg56/bg29/bg77/3",
  "g30/7fefffefffffffcffffeffffffcffff6g36/dfff77ffff6fffff66efffffdfffeg19/efffffdffffff",
  "f7fffffe6fffff4ffefeg12/dg13/cg36/dg19/dg17/dffdff77ffefeffddffeffffffffbffff7g23/4fff",
  "fff7ffff4ffff7fffffffefff76g22/bdg18/6fffffeg10/dg12/bg13/eg13/eg12/eg11/6ff7ffeg10/37",
  "g23/7g11/eg20/6g13/67ffeg163/7g43/afffedg28/77efff6fffffff2fff6feg17/7fff75fffffdg166/",
  "eg12/dg11/dfffffeg30/bfffbfffffffafffaeffffffbfffbg12/cffffffeg10/dfffbg10/427fffeag25",
  "/6g16/7g27/eg12/cffffff7fffffffff7g11/77ffffccg32/effffeffffffcffffeeg35/dfffbffffdefe",
  "fffbeeffdg19/efffffffffdffbfffffbf7g27/cffc77ffffffeffff7effe7effffffaffffeg30/afee66f",
  "fffff8fffefcg10/edf7ff7ef6e67dg19/60ffafefefffffffdfdf7g12/7fffeffffffffafffeg19/9ffff",
  "7ffffffffeeefefeeff8fff6g13/df5dg10/c8g149/77ffff2f7ffff7g15/7777g11/eff7f7g11/66g32/e",
  "f76g10/7g12/eg162/7fff7g11/7g17/7g13/6ffeg41/d6feffeeffffdffffffffeffdffffffffdffdffff",
  "fd6g21/eg15/cfedfdffffffdffffffffbfeffffffcg23/9ffffffffdffbfffbfffffff9fffbfcffdg16/e",
  "fff9ff9ffffffffefeg13/bfffffffeffffeg24/eg31/effffffff7ffffffefffafeg16/77g19/e7g22/6g",
  "15/eg35/7g13/eff7efffff7fffffefffffff7fffffffff6f67g156/3g10/8g17/e7g49/3fff3fffffffef",
  "feeeeffcffffffefcg11/bff9ffeffe6fffffff7fff7g13/bfffag37/7g38/66fffffff7g23/7ff66g27/e",
  "fafffffffffcffcg29/5g32/eff6g20/cffcffffffffcfefffcffdg291/7g12/7feg23/6fffffeg11/6fff",
  "6eg27/76fffe66effffff7fff7g16/7g11/effff7g11/eg17/6ef6g11/7ff7ffeg68/6fffff7fffff7efff",
  "fffff"]

/-- Packed bitset 68 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask68 : Nat := sunMask% [
  "f89fdff89f8ff8af9ffd9f9ffaafaffccfcffadf8ff99fcffaafaffdff9ffffffff88ffffdcfcff88f8ff8",
  "cf8fffcfcfffbfaffccfcffa8f8ffag11/88g10/88f9ff812dff8ffccf88adcff8acef7f377f45e44f202c",
  "ff01ffff23f66fdf3d5fffffff2f265f54644f00f54f04264ff0244f26f77fc4f44f6474ff04a46fffffff",
  "822f4fffffff44654fa72fffffffffaafbeffabaffa22b6ff6ee6fb33bfffffaefa22a6fffbbffbfbb7fa2",
  "2a7fbffe6g13/a22e6fa2fa7fefeeefa62affb6aa6fffffffaa2f6fffffffa22b6ff525fffdfccffcadcff",
  "fbccff6a66ffceccffc2cfffffffff66e6ffffd5fffb55ff4265ff42f4ffcf44ff5355ff424cffe26fff66",
  "66ff424fff4a46g20/5355fc525ffcdfccffca9ffdcbccfefaaef44e44f646cff45f44f66227f5f39ffdfb",
  "fff55225f542c4f66f04fcce8cfccaccfffffffc4664f6420ff4cf04fffffff662f6fffffff44f5cfcff5f",
  "f89f8ff89f9efffffff2bf27f6ff66f29f8ff09f06ffbf37f5ff97g13/1dff7f99f9ff0df06g13/efff6f2",
  "9f0ff0df06fffffff0fff6fffffff09f16f8ff5ffcffacf8ff9cfcffccf2ffa6f4ff44f2ffcff8ff8cf2ff",
  "a6f5ff95f1ff15f0fff5f1ff44f4ff44f0ff04fffffffaffaffcff54f2ff0ff2ff2ffffffff9fff4ffffff",
  "f4ff54f8bedff89facf88a9cfc8a9efffffffccedcffcecff89f8cfaabaefdfb9df9ff9df89aadfffffff8",
  "9f8cf8fa8efbfbfffaafaffcceccfaca8ff8ca8cfffffff88afcg19/89ffcfddedcfc9accfbbbbff65ec4f",
  "2928ff61f4ff333f7f5f397f9fb9df23227f31245f51f1df0f204f81264f23227fc5644f2762ff05a04fff",
  "ffffa32f4fffffffcdedcg13/aaabefffffff22a26f76e66f226aff67f66f2e226f7f3b7f7fb37fa22a7f3",
  "22f6f22f26f26236f66266f222f7fe6666fbaaaff26b26fffffff2f2f6fffffffaaabeff135ffffffffcdf",
  "fcfc9b8cf3333ff45fcdff138ff01f0cf23f2ef7fb9df3fb1df0932df1134cff3f2ef85f0cf4134cf2f32f",
  "ff574cf2130ff05b0cffffffff13fcfffffff07f1cf832dfffffffff8a9efccacefa2226fceecefa8b8ff8",
  "1f06fffffffdf39ff9fb17f8f327f98a46f90f26f84f06ffaacefa3237fc5646fa020g14/8fff6fffffff8",
  "0216fffffff89fccff8b9cfcab8cfaabaefccfccfa8b8ff99f9dfaabaefdfb9df9ff9dg10/eef89f9cffff",
  "fff88bcdfbbbbfffffccfb9b9ffccfccfffffff88bfcfffffffaabfefdffdffcdffeffeefffccecef6667e",
  "f44e47f6c6cff45f46f66666fdf7d7ffffdff446eff5c646f4ff66f44646f5f646f77777fe6667f646cff4",
  "4f46fffffff546f6fffffff44656ff1fffffbfccff8adcffafccff66f6ffffffff13dfff1f45ff2266ffff",
  "ddfffb55ff0365ffffffff0f44ffc2f4ff1355ff6667ffc644ff8f4g15/8afcffffffff4254ff5f5fffffe",
  "fffaaffff8acdff626fff4e45ff02cfff1f45fffffffff3d5fffbf5ff06f5ff0245ff0f45ff4255ff0245f",
  "f226fffc645ff8acfffce45g20/2255faf27ff8bf8ef8bf9efdbf9ffa6226fc6e66ff228ff8bfcefffffff",
  "df397f9fb17fd7777f92fc6fffffff8ea8ef82a46fa2237fc66f7fe260ff86a06fffffff862f6fffffff82",
  "216g145/cd65ffcdfdcfccefcfcdeccf7e66ff4ce44f6c6cff4df44ffe66ff5f7ddfffffff4c6f5f5c664f",
  "fcf44f4c644ffe644f6e7effcc645f6c64ff4cef4fffffff6c6f4fffffff6f67cg145/ab2fffebffefafaf",
  "effbbfffaa2f6f6eefef2f2fffffffff2a3f6f7f3f7fffffff6e6f7f3a2f6fffffff2e2f6f2aaf6f2e2f7f",
  "eeeffffa6fff2eaf6fffffff2a2f6fffffff3a2f6f912fff99ffffffbfcffaafef766f6f76ef6f302fff33",
  "ff6f322f6f5f7f5f1fbf5f302fdf106f5f10ffef142f4g13/d56f4f302fff9fafcfffffff102f4fffffff3",
  "22f6f8165ff89f8ff98e9cfcce8cf23626f46e44f64fcff11ff5f3272ff5f795f1fffff00e25f10644f00f",
  "fff0f604f01664f22627fc6654f2860ff0fe14fffffff006f4fffffffc061cg13/aaabeffbf9df22af6f66",
  "e44ff2a8ffabf8ff22a26f7fb97f3fbf7f22a2df33af6f22f04f26a07fffffff2faaffe6e44faaa8g14/aa",
  "afcfffffff33b55fffffffc9fecf99bbdfcdaaff232a6ff5e6cf292aff11f25ff767ff5f3b5f1fb35f5133",
  "5f116f4f01ff4fffffff01264f2b227fffffffa9aaff15af4fffffff012f4fffffffcfafcf89afff8ff8cf",
  "88a9cfc8aeff226f6f64e4cf646cfffff04fffffff5fb9ff1fb15f54fe5f1f355f60f04fffffff002c4f7e",
  "667fe4644ff06fff0fa04fffffff002f4fffffff88a9cg151/99ffffaaafffffffff22afff4fefff202fff",
  "01ffff222fff5f3fff1fbffff02fff902fff20ffff0f2fff102fff222fffcf6fff202fff2fag21/002ffff",
  "125fffffffff8fbcffffffff232effffffff068fffff0dff22fffff7fdfffb9dff026dff464cff8fccff42",
  "fcff024cff222fff4ffcff425fffcaacffffffff02g10/1a5cff325ffc9f8cfcca9cffffffffbfbff64e44",
  "ff1f9ff41f06f62226f5f395f5fb1ff40625f5f355f63f26f44204f40244f67227fc5644f6020ff55a0fff",
  "ffffff0ff4fffffff4ff15"]

/-- Packed bitset 69 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask69 : Nat := sunMask% [
  "f89fdff89f8ff88f9ffd9f9ffaafaffccfcffa8f8ff89f8ffaafaffdff9ffffffff88ffffdcfcff88f8ff8",
  "cf8fffcfcfffafaffccfcffa8f8ffaeg10/88g10/88f9ff8125ff8ffccf88adcff8accf3f377f44e44f202",
  "cff01ffff22f66f5f3d5fffffff0f265f54644f00f44f04244ff0244f22f67fc4f44f6464ff04a44ffffff",
  "f002f4fffffff44654fa32fffffffffaafbefeaaaefa22a6fe6ee6fb33bfffbfaefa22a6fffbbffbfbb7fa",
  "22a7fbffe6g13/a22e6fa2fa7feeeeefa22affa6aa6fffffffa22f6fffffffa22b6ff525fffdfccffcadcf",
  "ffaccff6266ffceccff42cfffffffff6666ffffd5fffb55ff4265ff42f4ff4f44ff5355ff4244ff6267ff6",
  "666ff424fff4a44g20/5355fc525ffcdf8cffca9cfcca8cfeeaaef44e44f646cff45f44f66226f5f39ff5f",
  "bfff44225f54244f44f04fcca8cfccaccfffffffc4644f6420ff44f04fffffff662f6fffffff44f54f8ff5",
  "ff89f8ff89f9efffffff2bf26f6ff66f29f8ff09f06ffbf37f5ff97g13/19ff7f99f9ff0df06g13/efff6f",
  "29f0ff0df06fffffff0fff6fffffff09f16f8ff5ff8ff8cf8ff9cfcffccf2ff26f4ff44f2ff8ff8ff8cf2f",
  "f26f5ff95f1ff15f0fff5f1ff44f4ff44f0ff04fffffffaffaffcff44f2ff0ff2ff2ffffffff0fff4fffff",
  "ff4ff54f89adff89f8cf88a9cfc8a8cfffffffcceccfececff89f8cfaaaaefdfb9df9fb9df88aadfffffff",
  "88f8cf8fa8cfbbbfffaafaffcceccfa8a8ff8ca8cfffffff88afcg19/89ffcfcdedcfc9a8cfbbbbff45e44",
  "f2128ff01f0ff333f7f5f395f9fb9df23227f11244f11f15f0f204f01244f23227fc5644f2322ff05a04ff",
  "fffff012f4fffffffcdedcg13/aaabefffffff22226f66e66f222aff67f66f22226f7f3b7f3fb37f22227f",
  "322f6f22f26f26226f22266f222f7fe6666faaaaff26a26fffffff2f2f6fffffffaaabeff135ffffffffcd",
  "ffcfc9b8cf3333ff45f4cff138ff01f0cf23f2ef5f39df1fb1df0132df1134cff3f2ef05f0cf0134cf2f32",
  "fff574cf2130ff05b0cffffffff13fcfffffff01f1cf8125fffffffff8a9efc8a8efa2226fccecefa8a8ff",
  "81f06fffffffdf397f9fb17f8f227f90246f80f06f84f06ff8acefa2227fc4646fa020g14/8fff6fffffff",
  "80216fffffff89f8cff8b9cfc8b8cfaabaefccfccfa8b8ff99f9dfaabaefdfb9df9fb9dffffffffefeef88",
  "f8cfffffff88bccfbbbbfffffccfb9b9ffccfccfffffff88bfcfffffffaabfefddfdffcdffefeeefffccec",
  "ef66666f44e46f646cff45f46f66666f5f7d7fdffdff44667f54646f4ff46f44646f4f646f77777fe6666f",
  "6464ff44e46fffffff446f6fffffff44656ff1fffff9fccff8adcff8fccff66f6ffffffff13dfff1f44ff2",
  "266fffbddfffb55ff0265ffffffff0f44ff42f4ff1355ff2267ff4644ff0f4g15/8afcffffffff0254ff5f",
  "5fffbfefffaaffff8acdff2267ff4e45ff02cfff1f45fffffffff3d5fffbf5ff02f5ff0245ff0f45ff4245",
  "ff0245ff226fff4645ff8acfff4a45g20/0255faf27ff8bf8ef8af9efdbb9ffa2226fc6e46ff228ff8bf8e",
  "fffffffdf397f9fb17fd7777f92f46fffffff8ea8ef82246fa2227fc66f6fa220ff86a06fffffff822f6ff",
  "fffff82216g145/cd65ffcdfccfccefcfcceccf6e66ff4ce44f6c6cff4df44ffe66ff5f7d5fffffff4c6f5",
  "f5c644ffcf44f4c644ffc644f6e66ffcc644f6c64ff4cef4fffffff4c6f4fffffff4f654g145/ab2fffabf",
  "fefafafeffbbfff2a2f6f6eef6f2f2fffffffff2a2f6f7f3f7fffffff6e6f7f3a2f6fffffff2e2f6f2a2f6",
  "f2a2f7feeeffffa2fff2eaf6fffffff2a2f6fffffff2a2f6f912fff99ffff9fafcffaafef766f6f76ef6f3",
  "02fff33ff6f322f6f5f7f5f1fbf5f102f5f102f4f10ff4f142f4g13/d46f4f302fff9fafcfffffff102f4f",
  "ffffff322f6f8165ff89f8ff88e9cfc8e8cf22626f44e44f64fcff01ff4f2262ff5f795f1fffff00625f10",
  "644f00ffff0f604f00644f22627fc4644f2060ff0fe04fffffff006f4fffffff00614g13/aaabeffbb9df2",
  "2af6f66e44ff2a8ffabf8ff22a26f7fb95f3fbf7f22a25f32af6f22f04f26a04fffffff2fa2ffe6e44faaa",
  "8g14/aaafcfffffff33b15fffffff89facf99bbdfc9aaff23226ff5e64f212aff01f24ff766ff5f3b5f1fb",
  "35f11335f112f4f01ff4fffffff01264f23227fffffffa9aaff05af4fffffff012f4fffffff8fabcf89adf",
  "f8ff8cf88a9cfc8a8ff222f6f44e44f646cfffff04fffffff5f39ff1fb15f44f65f1f355f00f04fffffff0",
  "0244f66667fc4644ff02fff0fa04fffffff002f4fffffff88a9cg151/89ffffaaafffffffff222fff4feff",
  "f202fff01ffff222fff5f3fff1fbffff02fff102fff00ffff0f2fff002fff222fffcf6fff202fff2fag21/",
  "002ffff125fffffffff8f9cffffffff222effffffff028fffff0cff22fefff3fdfffb1dff022dff464cff8",
  "f8cff42fcff024cff222fff4ffcff020fffca8cffffffff02g10/021cff125ffc9f8cfc8a9cffffffffbbb",
  "ff44e44f7139ff41f04f62226f5f395f5fb1ff40225f5f355f62f26f44204f40244f62227fc4644f6020ff",
  "44a0fffffffff0ff4fffffff4ff14"]

/-- Packed bitset 70 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask70 : Nat := sunMask% [
  "g290/77g10/affeffffbfffaebeffffffffb7bg17/bg33/eeeeff3ffffffffeff77bfff6efeg20/66bfff5",
  "f5ffffffeffffdfffffffff7f77ffffffffdfcg42/7ffdf5dff5fccffffffff7f76ff5f5fff5f56g26/777",
  "g15/efeefffebeffffffff66efffffffff7f37fff7bg21/7f37fffeaefffeeeg14/773fffef76ffffffff6",
  "7f7ffffffff6f7eg16/beg10/37g22/77ffffb7g22/bfffff26g29/6g11/7g13/9ff5ffffffefaff9dfcff",
  "ccfaffb6fffffffeffcffffffffaffb6ffffbg23/77g19/cfff4ffff5fffff7ffffffffdg11/eff7ffdfff",
  "ffddffefefefefdceg16/ceg13/eg11/dg31/eeffffccefcffdg16/ccffdg23/efffefeff9efcfbbfbffff",
  "ffff2bfbg17/bfffffbdg13/73f3ff9f62cff5ee4f23627ff5e76f3f73fff7e7efffffffefffdfffffffef",
  "efeg13/bbfbg20/aafaffffffff6ff37fffffff7fff7g19/3ff37f66fffff3ff7fffffffbbfbfff7g10/6g",
  "11/eefbfff5f5g15/9g17/1fdffffffff33f7ffffffffbg18/3f7ff9df5ff5dfdg14/39fdfff5f5fffffff",
  "ff7g10/37f7g152/dffddffff9cfffffffeg11/aff8ffffffffbffffffffbff9ffbdg13/bg20/bfffffddf",
  "bff9ffffffcfffffffdg11/afffeffffdfffffffffefffffcedefeeefefffffff6c6cg16/7g27/5ff4ef5f",
  "6deffffffff777ff757dfff4f5efffffff577fffffffff66f7eg11/cff9ffcffbffcff7ff7ffffffff1g14",
  "/eg11/dg17/7ffdff4ff7ff7ff7ff7ffdfffff9g29/7ffeg27/7g31/7fffff7g16/77fff777fff7f7fff77",
  "ffff777g33/77ffff77fffffdefcbffefdbfdffe677effffffff6fcg18/7g31/e6ec6fe2ffffd77f7fff75",
  "g14/c6g163/dfffdfdcfffffffcdfdcg13/ecfdg44/dcffffffffcfeeg11/dfdfffcg10/ecg10/efffeg14",
  "5/bb7fffffffefag12/a6f6fffffff2f6fffffffff2bff6fff7f7g26/e6f6fefefffffffffeeeffffbg16/",
  "7f7f7fffffffff6fefffffffddffffffffcffeefff766f6ffffffff36fffffffffbbefffff7f7f1fff5g14",
  "/bffff7e6g15/d56f4f317fffffffcfffffff5f7f5fffffff3fffeg10/dff9dfdg10/ebeg19/bffbffffff",
  "ff9g23/9fe8efedeecffeeaffffffffbdfdg14/ddg10/eeebg16/ebefffffffffef6fffffffffecg10/e76",
  "ffffbg23/37fffe9g10/efffffff5g23/dg10/7ffffffffdfffcf99fbdfcdfafff36bffffffff297g17/7f",
  "7f7ff35g13/33ff7fffffff676e6f2b667ffffffff9fbfff5ef4g25/dbffffdffdcfffffffcafefffa6f6f",
  "ffffffef6cg20/1ffd5g32/e667fef654g19/4eff5fffffffeeg154/dg17/beg10/327fffffffff33g10/1",
  "g17/33g11/57g11/7fff757g34/57dg11/bfffffffffbfbfffffffff168g16/7fffffffdg14/bfffffdefc",
  "ff56ecff362fffffffff575fffdffeg20/7e7efff7dffffffffddfddg20/dfdg12/7fffffff7ffdg14/7ff",
  "f7f5ffd7fff7d5f7f7f7fdd7dff7d7dfffdfdg20/7ffff"]

/-- Packed bitset 71 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask71 : Nat := sunMask% [
  "g383/eg59/eg71/7fffffdfffffcg11/6g59/efffffeg59/efffffeg35/7g11/eg53/7g91/bfffffffffef",
  "ffffffefffffafffeg19/afff6g29/7g19/efff4g19/dg11/eg11/dfffeg41/eg11/dg41/eg23/dg23/eg1",
  "1/eg13/3g27/dg13/7fffff9g21/7f7g17/efffdg61/eg41/eg17/bg17/eg11/eg89/9fffffdg17/bg29/b",
  "g155/dfffdg25/bg11/bg11/dg45/dg19/dg11/efffeg23/efefffefffffff7g47/5fffefffffeg13/7g17",
  "/5g11/efffeg11/cg11/eg29/eg173/7fffff7g17/7g47/eg91/dg23/eg171/efffffffeg65/dfffffffff",
  "cg31/eg11/efffeg155/eg17/eg19/eg41/eg51/eg25/7fffeg31/5fff5g19/7g17/dfff4f7g17/5fff5ff",
  "fffff7fffeg61/dg29/efffdg13/bg17/dg11/eg33/eg23/7g29/7g23/5g23/dg19/dg11/eg45/dg29/eg5",
  "5/dfffcfffffffefffffffffeg31/5fff5g61/4fff5fffffffeg155/dg17/bg11/3g11/7g11/dg17/7g29/",
  "7g99/dg23/efffffcg47/eg53/7g29/7fdfffffffff5g43/7ffff"]

/-- Packed bitset 72 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask72 : Nat := sunMask% [
  "g290/77g22/ag11/b7g52/efffff3g11/77g28/77ffff5ffffffffeffffdfffffffff7f77ffffffffdfcg4",
  "2/7ffdf5fff5fdeffffffff7f7effff5ffffff6g27/7g35/7g13/7g29/7g27/7g48/beg10/37g22/77g28/",
  "bfffff3g30/6g11/7g16/7ffffffeg17/6g23/6g28/77g23/effff7fffff7g195/bg10/3ffbg38/73f3ffb",
  "ff3fff5ff5f33f27ff5f7ff3ff7fff7f7g65/ag11/3g35/3fffefffffbg11/bg35/7g17/9g17/1g11/3f7f",
  "fffffffbg18/bf7fffdfdfffdfdg14/b9fdfff7f5fffffffff7g11/7g163/beg19/bffbg20/bg17/bg20/b",
  "ffffffffbfffffffffeg23/effffdg35/dg44/7ff5ff7f7dg11/7fff57dfff5f5ffffffff77g11/7g14/ef",
  "ffffdffbfffff7ff7ffffffff1g14/eg11/dg17/7ffdfffff7ff7fffff7ffdfffff9g60/7g54/77fff77ff",
  "ff7f7fff77ffff7g35/7fffff77fffffdefffffefdbfffff677effffffffefcg51/7fd7ff2fffff77fffff",
  "75g14/d7g163/dfffdfdcfffffffdg18/cfdg44/dcffffffffcffeg11/dfdfffcg11/cg14/eg155/eg14/b",
  "ff6fffffff3f7g10/bff6g32/e7g16/eg22/7f7f7fffffffff7fefffffffdfffffffffcfffffff767f6fff",
  "fffff77g21/5fff5g19/7e7g15/d77fcf77ffffffffcfffffff5f7f5g11/eg10/dg41/bffffffff9g23/9f",
  "f9g11/affffffffbg63/6g10/cg11/76g28/37ffff9g18/dg23/dg19/dfffefffffffddg17/dg26/dg29/e",
  "g20/dffcg25/dfffffdfffdfffffffdfffffff7f6fffffffff7g21/1fff5g33/7f7g25/5fff5g163/dg18/",
  "eg10/737g10/3g10/1g17/77g11/57g11/7fff7d7g34/57dg11/bfffffffffbfbfffffffff978g24/dg14/",
  "bfffffdfffff5ffcg14/57ffffdffeg20/7ffefff7dg12/dg20/dfdg23/dg14/7fffff5ffffffffddf7fff",
  "ffddfdff7d7dfffdg27/"]

/-- Packed bitset 73 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask73 : Nat := sunMask% [
  "g290/77g10/ag11/eg11/b7g52/eeg16/77ffffeeg22/77g13/eg14/7ff7ffffffffdg47/dffdff5ffcfff",
  "fffff7ffeffffffffdg29/7g17/effffffefeffffffff77g10/7ff7g33/efefffefeg20/eg11/67f7g11/e",
  "g17/eg11/7g23/7g91/bfffffffffefafffffefffffafff6g19/afff6g49/efffeg31/eg12/dffefefffeg",
  "20/dg26/dg37/eeefeffdg16/ecg26/efffffeg19/3g27/dg19/9fffcfffff4g11/ef3g29/efffeg49/eg3",
  "5/bffffff6g16/bbg16/eg11/effffffdg17/bg17/9g22/bg23/ddfffffdg16/b9fffffdg22/bg165/cfff",
  "ffffeg11/bg11/bg11/9g47/bg29/afffeg21/efffeeffefffffff7g47/7fffef7f6feg13/757g15/7g11/",
  "67ffeg11/dff9ffdffbfffff7g11/1g26/dg20/dffdg20/9g29/7g30/7g61/7fff7g11/7g35/7fffff7fff",
  "ffffefcbffeffbffffe77feffffffff7g52/e6ef6fffffffd77fffff7g15/eg168/dffcfffffffeg65/dcf",
  "fffffffcg14/dfffffdg10/ecg10/efffeg147/7fffffffefeg12/aff6fffffff7f7fffffffff6bff6g32/",
  "e6fffefeg10/eeg21/7fff7fffffffff6fefffffffdfffffffffcfffffff76ef6ffffffff77g11/effffff",
  "fff5fff5g19/7e6g15/d76fcf77g16/5fff5fffffff7fffeg13/9dg14/eg61/efffcg13/bdg28/eg19/efe",
  "fffffffffef6g21/ef6g53/dg23/dg23/efbbffffeffffffbefffffffffbg55/efeg14/bffffffeg33/dg1",
  "1/eafffffaff6g31/1fff5g61/4eff5fffffffeg173/beg10/337fffffffff33g10/9g30/5g12/7fff757g",
  "34/57g22/bg11/d7g25/dg20/defeff56fcg14/57ffffdg24/efeg17/dg35/7g31/5fffffff7f5fffffffd",
  "fffff7f7g27/7ffff"]

/-- Packed bitset 74 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask74 : Nat := sunMask% [
  "g436/5g24/7g10/cg42/7ffff5fffffdcg10/7effffdfffffdg108/7g88/37g22/77g28/bfffff3g210/ef",
  "ffffffdg33/eg53/eg23/dg35/dfbffbffffffff3ffbg17/bg20/7ff3ff9g20/7ff7ff7g18/dg52/eg11/7",
  "7g11/7g22/7g59/5g44/bff7ffffffffbg20/7ff9ffdff5ffdg14/3ffdg26/3g185/bff9ffffffffbfffff",
  "fffbffbg44/dffbff9g14/dg15/effffdg35/dg44/5ff5fffffdg11/7ff7ffdfffffdffffffff5g27/eg11",
  "/dg29/eg11/dg160/77ffff7g17/7g41/7ffffffefffffffdffdfffff7g11/cg53/dffffffffdffffffff5",
  "g14/dg171/cfffffffdg65/dfffffffffcg47/eg155/eg25/3g11/bg77/7fff7g11/eg25/7fff6g19/bg11",
  "/1fff5g19/7g21/cfbg17/5fff5fffffff3fffeg28/bg32/bg23/9ffbg20/bg17/dg45/6g10/cg11/77fff",
  "fbg23/77ffff9g42/dg163/dfffcfffffffdfffffffff6g31/1fff5g41/cg19/5fff5g163/dg17/bg11/3g",
  "23/9g17/7g29/7g62/bg11/8g107/dg35/dg12/7g10/dg14/7fff7f5ffffffffd5fffffffdffdff7g34/"]

/-- Packed bitset 75 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask75 : Nat := sunMask% [
  "ffbffffd9f9fffbfbffd9g10/ddg10/dbfdfffffbffdffdfffffffffbg10/ddfffffff9fffffffffbfbfff",
  "ffffffbg16/ddg16/b33dff9fffdfdbfdffffffff7fbf7fffffff7fffff13fffff3f77fdf3dffffffff3f7",
  "7fffffdffdfffdfffbffff7ff7fb7f77fdffddffffffff7f5fffffffff77fdfffffffff7ffff73g10/bfbf",
  "fffbffffbbbfff7ffffff3ffffffbg21/bfbg21/33ffffbfbfffffffff7bg17/7g10/7fffff5fffffdfdff",
  "fffdfffffffff7f77ffdfdffff7g10/77f7g10/77ff577g15/7f5fff57ffffff7ffff77fffffffff5ff7g2",
  "0/5fffffd3fffddffdfffbffffdffdfffbg15/5fff5fff3f7fffffffdfbfff7d7f5fffffff7fff5fffffff",
  "fdbfffffffffdd7fdf7ffffffdffdg20/dfffffffdff9ff9ffdff9ffffffff7ff77f7fff7f7fffff9fffff",
  "fffb7f7ff9g29/5g30/7fffffff5fff7g13/dffdg11/ddg11/7ffffdg12/dfffff7fdffdffdff55fffff7f",
  "ffffffdfff5ffff5g14/dff5dg19/dfff5g163/b9ffffdffddfdfffdffbfffff5fdffffffff7bf5fff3ff7",
  "f7ff9ffbffbff33f37fffffff57ffdffff1ffb1ff7fbbfbfff5f5df77fffff7f5g39/bbg12/77ff7f77fff",
  "7ffffff77ffff77fff3ffffff7fff3ff7fffbffff3ff7ff737fff77ffff77g10/bbg17/7f7g14/335g15/9",
  "bffffbbbfff5fdffff7g10/3f3ffffb9g11/bdfffbdfffbfffff7f1fff13fffff33fff5fddff3bffff7f5d",
  "g20/7g161/bfbg27/bfbfffbfbfffffbffbffbg14/bbg11/bffffbffbffffffffbbg34/dffdffdg11/dfff",
  "ff77f7fffff77fffffff57f5ffffffffdffdfffffdg21/7g10/7ff77ffff7fff7fffff5f57fffffff55g18",
  "0/bfdfff37g28/3fffffbf5g17/5fff37ffff3f7fff37fffff5dg10/77g21/7fffbg18/bffffff73fffff7",
  "7fff3fffbbg12/7fffbfbbffff777g15/bbffbbbf7fbb737fff7g12/7g10/7g11/7g435/bbg17/bfffffbf",
  "f7fffffff7g12/bff7f7g11/7fff7ffbg16/bbff7g14/bffffffff7fffffff7fff7g13/9bffffdffffffff",
  "fdfffffff777f7f77ff7f7f7fff33ff7fffffffff7fff1fff5f337ffffbffff9ffffff77g15/d77fdf37ff",
  "ffffffdfffffff577f5g14/9ffff99f9ffdbffdfddffdffbffffdffdffffffff9fffdffbfbffffffffbfff",
  "fff9fbdfffffff99fffffff9fffdffffbbfbfffffdffbbg59/3bg11/bg15/7fbbg15/bffff33ffffffbbff",
  "ffffff3ffffffff7ffbbbg28/7g10/ddg10/ddffff777g11/7fff5ff77ff777ffff7fff5ff75f75775ffff",
  "fff57ff7ffffffff5ffff7f7f7g14/5ff5fffffffdd7f5g13/9fbfff9fffdfffffffdfffff7fff7f7fffff",
  "ff7fffffff5g13/5fbf5g33/7f7fff7fdg11/5fffffff5f7f5g303/75g12/dfffffffff77g10/7ffffff7g",
  "10/7ffffffddfff77dg11/dg15/77ffffffdg11/dg26/7f7g26/77f7fffffffff7f7fff7f7ffffffff7ff7",
  "ff7ff7ffffffff77fffff7g10/77f7fff7f7g21/7g15/"]

/-- Packed bitset 76 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask76 : Nat := sunMask% [
  "g290/77g12/bffffbffffbg12/3ffffffbg23/bg27/bg11/7bg28/7fffff5fffffdfdfffffdfffffffff7f",
  "77g34/77ff7f7g17/5fff5fffffff7fffff7g12/7g27/7g11/bg11/bg19/7fffff7g15/7g13/7g21/7g45/",
  "dffffffffbffffffff7ff77g13/9fffffffff7g65/7g11/7g41/7g23/7g10/77fffff7g11/7ffff7g218/d",
  "ffffffbg16/7ff7fff7ff7g13/bg11/57ffdffff3fff5ff7fbbfbfff5f7ff7ffffffff7g77/77g14/bg11/",
  "bff7ffff7fff7fffff7g11/bg20/7g14/7f7g15/9g29/3f7g27/bfffffff5fffdg11/dfdfff3fffff7f5g2",
  "1/7g163/bg29/bg14/bffbg35/bffffffffbg35/dg23/77g16/7g66/7fffff5g10/57g186/7g37/7g17/7f",
  "ff77ffffff7fff77ffffffdg33/7g579/bbg23/bff7fffffff7g12/bff7g13/7fff7ffbg52/7fff7g19/df",
  "ffffffffdfffffff777f7fffffffff7fff7g17/5fff5f777fffffffffdfffffff7g15/d77fdf77g16/5fff",
  "5g22/dffffffdg25/9fffdffffbffffffffbg17/bffffffff9ffffffffbffbffffffffbg60/3bg11/bg34/",
  "bfffff3ffffffbbg21/bbg28/7g10/dg11/ddfffff77g11/7fff5ff7g14/7ff75f75775fffffff57g11/5f",
  "fffff7f7g14/5ff5g25/dfbfffdfffdfffffffdfffffffff7fffffffff7fffffff5g13/5fff5g33/7f7fff",
  "7fdg11/7fffffff5fff5g303/7dg22/7g11/7ffffff7g18/dfff77dg11/dg15/77g18/dg85/7fffff7g11/",
  "7g17/7g46/"]

/-- Packed bitset 77 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask77 : Nat := sunMask% [
  "g148/dffffffffdffdg26/9g23/bffffffffdg10/bg15/dffddg23/dg28/bffffbg17/bffffffbg23/bg40",
  "/bg48/dg17/dg53/dg75/dg22/dg17/dg30/dg10/dfffdffffffffdg23/dg13/bffdffbg35/bg74/dg317/",
  "dfffdfdg47/bffbg17/bffbg15/dg232/bg35/bg215/bg29/bfffffbffffffffbg35/bffbffffffffbg35/",
  "dg17/dg23/dg72/dg192/bg43/dg21/bg11/bfffffffdg703/bg206/bffdfffdfdg11/dffdffffffff9g17",
  "/bffffffffbg26/bffbffffffffbg121/bbffffffffbg11/bfbg612/dg12/dg89/dg11/dg168/"]

/-- Packed bitset 78 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask78 : Nat := sunMask% [
  "g19/dg11/dg11/dffdg41/dg38/dg19/bdffbfffffdg11/7fbf7fffffff7fffff1fffffffff7g13/3f7fff",
  "fffdg10/bg13/7fdffddg23/dg15/7g10/bfbffffbffffbbbg10/3ffffffbg23/bg27/bg11/7bg17/7g10/",
  "7g19/dg11/77ffffdffff7g24/7ffff77g17/5ffff7ffffff7ffff77g40/7g16/dg22/5g17/dfffff7g24/",
  "dg10/df7fdf7ffffffdffdg20/dg10/bffffffffbffffffff7ff77f7fff7fffffffdffffffffb7g34/dg38",
  "/5fff7g307/bfffffdg32/7ffffff7fffffffbffbff3ff3g17/3ffffff7g10/7dg10/7g197/bg23/7g35/3",
  "g11/3ffffffdg196/bg29/bfffffbffffffffbg35/bffbffffffffbg35/dg23/77g16/7g57/7ffffffff7f",
  "ffff5ff7fffffff57g180/bfffffb7g36/dg22/7ffffff7fff37fffff5dg10/77g21/7g604/bff7fffffff",
  "7g12/bff7g13/7fff7ffbg52/7fff7g13/dg23/777fff77g28/5fffff777g33/d77ffff7g16/5f7g21/bbf",
  "bffdbffdffdfffffbffffdffdffffffff9fffdffbg10/bffffffbg28/bbfbffffffffbbg59/3bg46/bg36/",
  "bg28/7g28/777g11/7fff7ff77ff7f7ffffffff7ff7ff77777g20/7ffffff7f7g14/7ff7g27/bg103/dg11",
  "/dg11/dg303/7dg22/77g10/7g24/ddg33/77g18/dg55/77g17/7g10/7fffff7g29/77fffff7g23/7g15/"]

/-- Packed bitset 79 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask79 : Nat := sunMask% [
  "g145/bfbdff9fffdg55/bffffffffdffffffdfffbg30/dg12/dg15/bg12/bffffbg17/bffffffbg23/bg29",
  "/bg10/bg42/dfffffdg71/dg70/bg47/bg29/bg57/9ffffffffbg35/bg74/dg311/bffffffffdffdg47/bg",
  "11/dfffdffffbg29/dg189/dbg53/bg16/dbg17/bg192/bg29/bg14/bffbg35/bffffffffbg35/dg114/dg",
  "10/ddg222/bg19/dfffbfffffbfffffbg621/bg89/bg53/dfffffdg53/dg89/dg35/bffffffffbffffffff",
  "bffffffffbg17/bffffffffbffbffffffffbg73/bg39/bfffffffbbffffffffbg11/bfbg183/bfffdg51/b",
  "fdg65/dg304/dg60/dg53/dg168/"]

/-- Packed bitset 80 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask80 : Nat := sunMask% [
  "ffbg10/cbg10/eaffffccfeffeffeffdffefffbg23/efeffffffffccfefffcfefffbffffefffffebfeg14/",
  "ccg11/ag149/77fffffffffbafbffffbfffaaabg10/3bfffffafff72bffffffffbffbg11/eg14/eeeefff3",
  "ffffefeffff7aafff6efffffffffee6g10/2fffff57ffffdffcffdefeffffffff7f66ffdfeffff6eg23/7f",
  "ffffffff76f4ffffffffdf75ff566cfff76fff767efffe6fff5ef6g20/57f7ff577ffcdfecfffabffdebff",
  "fefaaefffffff6f6eff4ff65ff7337fffffffdg12/7fe4fffffffcdeacfeceecfffffffd577df67a2ffccf",
  "74fffffff666f6ffffffffcffefffffff8fffffaffbefffffff3ff37f6ff76feffeff0fff6ffff37g23/7f",
  "ffffff0ffaeg22/effffff6g11/6g11/6fbffffffffaefbffbffefffffaffa6ffff66feffeffbfffeffffb",
  "6fffffffbff37g10/66fffffffbff37fffffffaffaffefffefaff2ffeff7g12/eg11/7g151/afffffdg11/",
  "bg11/6ffbff6ff7g14/9ffbdg10/edfffffffaff27ffff75f2ff27ffff7ff3ff2ffcff7g50/a2f26f76f67",
  "f6f7eff6ff66ffff36fffffff7g12/33f7fffffff2e336ff677ef33ff7fffffffbbbaffe6ff6fffffff6ff",
  "f6ffffffffabfeff5f7ffffffffcdffcfe9ffffb3f7ffc7fedffffeff9fffdff3f7efffffffbff7dg20/df",
  "6ffe5ffcfeff6fffdffcfa3f6ffd5f7g21/7ffefbb3g10/8afefecaffff7777ffeefefefffff8ff76g13/9",
  "ff7fffffffffae77fffffffcdf7effeefefaf2f7fc567efa3f7g27/06feg16/bcfffffffefffffcffecfff",
  "faff9ffbdffffbffffffff9ffbdg10/eeg13/effedfbffbffffffefbffbffcfffcfffffffefffeg11/efff",
  "ffffefffeffffffffdefffeeefef6fe67f6ffeff6ff67g26/e666fffffff6c666f7f6f6ff7777fff77ffe7",
  "eeffe4f76fffffff76ff6ffffffffc6f6ff1fffffbfefff8affffafffff66f7fffffffff7ffffff67fff2f",
  "7g32/c2f7ff5777ffe667ffc67fffbf6g15/ceg10/42f7g15/bfffffbfffff3fffffff7fff7g25/5ffffff",
  "fff377fffffffff777fffff5fff37ffff77dfffbffffff77g21/3f7fbf77ff8ffaef9ffbefdbffffe6666f",
  "c6e66ffffaff8ffeeg13/9ff37g19/8efaffe6e66fa2f37ff77fffefe7ffc7f7ffffffffc66g162/7ffedf",
  "fcfccefcfcdefff7effff5df7ff6f6effcffecfff6g22/e66efffffff4c67cffe6fcfeefeffcd67df6fe6f",
  "fccefcffffffffc6g13/eg145/bb3fffebffefafbffffbbffffbbf6feeffef6f3g10/b7f6g20/a3g11/7f6",
  "f6efffffeff7feeg14/7fffffff7fff6fffffffff3f6fffffffdfffffffffcfffffff766f6f76ef6fff7ff",
  "f7g17/5fff5fffffffff7f5fffffff7e6g15/d76fcf77ffffdfefefffffff5f6f4g19/89faff99fbdfddff",
  "ffffeeffcffecfefffff9fffdffbfbffffffff9g12/aeecfffffff8ffbeffdeeffaaeaffffffffbbg29/8e",
  "feg15/abefffffffffaf6fffe65fffaag34/ef6fffffffffb37fffffffffaaffffefcfffaag16/efcfffff",
  "ffffbf7fffffffebfeefffffffefefff236e6fffe6ffef6fff3ff27g13/3ff37ffffffff36g15/6766fffb",
  "6f7fffffffbbeffff7ef6fffffff67ff6fffffffffefefd9bfff8ffaffffffffc8ffff6e6f6f6ceecfef6e",
  "fffffa4g13/5ffb5fffffffff3f5g20/e6e7g25/4cff4ffffffff8afeg290/93g10/8fbeffffffffa72g10",
  "/6efffff2fffb2g12/bdffffffffe66cffffffffcafeffd66cffa22fffeffeffff7fffcefcffffffffc6g1",
  "1/afeff7g11/effeg13/66ee6fffffff6ffe6ff7ff6fffffff7g23/6fee6fefee6f67ee7fe7efef6feg16/",
  "6ffeg11/7"]

/-- Packed bitset 81 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask81 : Nat := sunMask% [
  "g290/77fffffffffbeffffffbfffafeg11/3g52/efffff3ffffefeg10/6eg22/3fffff5ffffffffefffeg1",
  "0/7ff7g56/dff5ff5g11/7ffeffffffff5eg28/5g12/bffffebfffffag11/7g10/7ff7g32/defeg14/dg11",
  "/cg11/77f7g29/eg11/7g23/7g89/7g11/efbfffffefffffefff6g23/6g43/efffffefffefeg33/7g209/d",
  "g19/bfffffffff7f6fff7fffffff7g59/a3g34/7g23/3efffff6ffff33g10/bffffff7g10/7g12/afffffd",
  "g10/dffffffbfffffbg23/bg10/bg24/dfffffdg16/bffffffdg41/aafffeeag39/bg27/effeffffafafff",
  "efefefag30/aeg19/cfffffffeg35/dfffdg25/eg15/eg57/efffeeffeg55/7fff6f7f7f7g13/eg17/77ff",
  "7g11/7g14/8affffafffff6eg23/ag34/dag16/ceg22/dg11/4ag29/7g59/7f7fffff7fffffffff7g37/7f",
  "ff7fffffffefdfffeffbffffe77feg61/e6ff7fe2fffff77fffeg17/dg171/efffffffeg65/7cg10/eeg29",
  "/dg162/7fffffffefafffffffbffffbff6fffffffff3g10/bff6g33/7fffefffffffff7feeg22/7fff7fff",
  "ffffff3f7g17/cfffffff76ef6fffffffff7g21/5fff5g19/7e6g15/d76fcg19/5fff5g25/9dffdfffffff",
  "ffeg33/9g37/efffffffffbg30/ceg17/efefffffffffef6g69/efffffffdg35/7g11/efffffffefffff23",
  "6fefffffffff7g21/7fff7g25/effffffb6f7g14/7eg27/dbg16/eaffffeeff6g31/5fff5g32/eff7g25/5",
  "fff5ffffffffag294/7g22/b7g11/7g10/bg36/afefff7ffffb2g41/affff7g11/effeg32/7ffeg31/7fef",
  "ffffffffefefffe7efff6g34/"]

/-- Packed bitset 82 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask82 : Nat := sunMask% [
  "ffbg11/bg16/dg11/dg48/dfffffbg28/ddg161/77g10/bfbffffbfffffbbg10/bffffffbg14/bffbg33/b",
  "g12/bbg16/7g10/7g149/57g88/dg10/d57fdf7ffffffdg23/dg10/bffffffffbffffffff7ff37f7fff7ff",
  "fffff5fff7ffff37g34/bg42/7g11/7g34/77g17/7g10/77g22/7g23/7g30/7g151/bfffffdg29/7ff7g14",
  "/bffbg23/3ffffff7ffffbfffff7ff7ff3fffff7g182/dg14/7g23/7ffffffffbg26/7g11/7ffffffffbg3",
  "7/7g42/77g53/7ff7g35/7g19/bg23/bfffffbfffffbg47/bg11/bg62/7ff77fffffff7ff7g53/77ffff7f",
  "ffffffff5f77fffffff77g17/1g11/bbffffbfffff7ff7g17/7fffbf7g38/5ff7fffff7g26/dg11/5ff7g2",
  "1/bg43/dg22/7ffffff7fff37fffff7dg10/77g21/7fffbg25/77fffff77ffffbffbg20/bg23/bffffff7f",
  "bbf37fff7ffffff7fffff7g10/7g162/7g26/7ff7g12/dg59/dg181/bbg17/bfffffbff7g20/bff7g20/bg",
  "16/7g27/7fffffff7fff7g11/7g17/dfffffff77ff7f77ff7fffffff7g17/5fff5g37/d77fdg19/7f7f7g1",
  "9/bbfbffdbfffffdg10/dg11/9ffffffbfbffffffff9g35/bbfbffffffffbg61/bg11/bbg58/bg11/bbg56",
  "/777f7fffffffff7fff7ff77g13/7ff77g25/77ffffff7f7g14/7ff7ffffffff7ff7g13/d9ffffbffbffff",
  "ffffd9ffff7f7f7f7g15/5g13/5ffb5fffffffffbg23/7f7g25/5dff5ffffffffdg294/7g23/77g10/7g53",
  "/7fffff77g11/7g33/7g28/77g17/7g10/7g42/7g23/7g15/"]

/-- Packed bitset 83 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask83 : Nat := sunMask% [
  "g31/cffeffffffffdffffffbg34/effefffcfefffbg10/effeg14/ddg11/ag149/77fffffffffbeffffffb",
  "fffefebg10/bbg20/bg36/bffffefeffffffafff6eg11/7g10/2g18/eg12/76ffffeffff6g24/7g23/75ff",
  "f7efffffeffffffeffff6ffffeg28/5g89/dg11/dg46/effffffffbffffffff7ff37fefff6fffffff4fff6",
  "ffff77g31/cffbeg53/7g13/bfffffefffffeffffffff66fffffffbfffefffff6fffffffbff77g31/affef",
  "fefffefaff6g30/7g151/efffffdg26/bff6g20/bdg19/eff67fffff7ffff2ffffffff7ff2ffdff7g182/d",
  "fffffebfffffbffffeffedffffefffffffffbffefffffffbfffdg25/efffffeffeffffffffaffeg32/bb3g",
  "10/8afffeeeg10/eefefffffff8fff6g13/9ff7g20/cfffeffeffffbfbf7fcfefeffff7g27/06g18/bffff",
  "ffffefffffcffecffffaffdfffdg13/dfffdg28/efffffbffffffeffffbg64/e67ffffeffffff7g40/66ff",
  "f7f7ff7777g10/efff4f7fffffffff7ff7g11/7g14/aaffffafffff77g11/7fffffff7fffeg37/7g14/cef",
  "fffff6g15/dg11/42f7g145/bf77ffafffffbg11/ee676fcee66ffffeff8fffeg37/cffeffeefe7faaf77f",
  "ffffffeff7g14/df7g162/7ffeg17/7ffffffff7ffffffffefffcfffeg33/eg11/effeffffffdfffffffef",
  "eg171/bbffffebg11/bfffffbff6feeffeg14/bff6g37/6effffffff7g25/7fff7g11/7g25/76ff6ff6ff6",
  "fffffff7g41/7g17/dfffcg19/7fff7g19/abffff99g12/efffdfffdfffffff9fffdffbg10/9g23/afffff",
  "fdfeffabebffffffffbg31/eg17/abg10/afefffe6ffffaag47/3g10/aaffffefcg43/eg11/efffff676ff",
  "fffe7ffff7fff7g17/7g29/efffffff6g16/7eg27/d9ffffag11/eaffffeeff6feefeeg11/eg13/5fff5g3",
  "2/eff7g29/5ffffffff8g294/7g22/e7g11/6g53/7efffe66g11/7g16/7g11/effff7g11/eg17/6ee6ffff",
  "fff7fff7ff7ff6g31/6ffe6feg11/efffff6g18/7g14/7"]

/-- Packed bitset 84 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask84 : Nat := sunMask% [
  "g290/77g17/bffffaebg10/3g52/efefffbffffffeffff7fefffeeg22/3fffff5fffffdg17/7f76g10/eg2",
  "3/7fffffffff7g13/7fff5feeffffefff7f7effff6fff5ff6g26/d7ffffdffffffbfffffbfffffbg23/bf7",
  "g50/dffdffffffffdffdg20/dg19/beg10/37g10/eg11/77g58/effffff6g11/7g23/efffffffefffffeff",
  "f6fffffffeg15/6g10/77g10/7g26/efffefeff7g188/dg23/effbg20/bffbg23/2ffffff7faffafffff7f",
  "f3ff6fffff7g51/ag13/eg11/3g35/3fff6fffff7g11/bg29/bfffff5g10/effffff9g19/efffffffff3f7",
  "ffffffffbg26/7ffe5ffffeffefffdffffa3fefff7f7g21/7g163/beg22/ag11/bffffffffbffbg11/eg17",
  "/efffffbffffffefbfffffffffeg23/eg21/efffeeefefffffffeffeg33/ee7g11/6ff7f7g12/7fff7feff",
  "f4f7efffffff76g12/6feg20/afffff6ff7g23/7g38/5ff7fffff7ffcfffffbg17/cg42/7g37/7g21/77ff",
  "ffff7fff77fffff7g34/7fffffffffdfffffdfffefdbffffee67eg10/ag20/dffbg23/affeeee6feafffff",
  "f7fffeff7fffff7ffffffffcf7g166/dffcfefffefeg17/effeg33/efeg18/efeefeffedffdffffefffcg1",
  "1/cg14/eg145/bbbfffffffefffffffffbffffbbf6fffffff6f3g10/bff6g20/abg11/7fffeeg34/7fff7f",
  "ffffffff7fefffffffdfffffffffcfffffff766f6fffffffff7g21/5fff5g21/6g15/d76fcf77ffffffefe",
  "fffffff5f6f5g20/dffffdfffdffdffffffeg24/bffffffff9g12/eeeg15/deeffaeeaffffffffbg30/deg",
  "29/efefffffffffeag34/eg12/bg10/efffffffdg21/efdg23/efffffffeffffff76fffffffffef7g21/7f",
  "f77ffffffff7eg15/67feffff6f7g14/7ef7g25/dfbfffdg11/cfffffef6f6fffffffff6eg20/5fff5g33/",
  "6e7g25/4fff5g11/eg290/d7g23/7g11/6eg24/dg21/effffd7eefff66g11/7fffdffcffffffffdg12/efe",
  "ff7g14/eg32/7ffefffffff7g31/eeef7feeffe7efff6g34/"]

/-- Packed bitset 85 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask85 : Nat := sunMask% [
  "g145/9f3dffdffdffffbfffffbfffffbfffffffff3f3fffffffffbff77g13/3f777ffff5ff5ff77fffbfff",
  "ff7d7f3ff77ffff5ff7f77fffff5g12/7g15/7g12/bffffbbffff7g11/3g29/bbg22/7ffffffbg10/3eg28",
  "/7g12/ceffffdfffffccfffff6g34/77ffff7g11/76ffff5fffffdeffff6fffff6effff6fffff56g27/7g1",
  "1/bfffffbg17/7g13/7g15/7f7g11/7g27/7g36/7g11/beg10/37g22/37ffffbg23/bfffff3g23/effffff",
  "6g11/7g157/dfffffffffefffffffdfffeg29/eg29/dg43/dfffcg28/dffdfbddfffbbffffffff3g15/7ff",
  "fbbffffffffbfbffffff4ff5ff3dfffb1ffffff5f3fb27ffff4df3ff6fffff7g12/dg64/77g10/77g17/7g",
  "47/7g15/35g16/bdg16/3g12/7ff7fbfffffffff7f37g17/dff5f7dffffbffffff5ff7f3ffffff5g10/7g1",
  "69/efffbfeffffag14/bfbfffffffffbfffefffbbffbg14/effffffeg15/bbfffffeffbfbfffffffeg11/e",
  "g11/efdffdg17/dff7f77g35/dffff7ffffff7g11/5ffff7dffff77fffff7ff7f7ffffff5ffffffff5g13/",
  "7g13/efffffdfffffcfffffeg23/eg11/dg17/dg11/dg11/cg23/cg39/7g54/75fff77ffff7f5fff77ffff",
  "ffdg10/77g21/7fffff37fffffdefffffeffff9ffff77efffffffff7g17/3ffffffdffff77fffffcg10/b9",
  "fffffd7fff3f7fff7fffff77fffff57g21/7feg433/bfffffffffefffffffffbfffff3fffffffff3f3ffff",
  "fffffbfff6fff7fffffffff7f7f7fffbg11/3fffffff6g31/7f7f6g11/eg17/cfffffff7f7f6fffffffff7",
  "g21/1fff5f3f7fffffffff9fffefff7g17/7fcf3fffffffffcfffffff5fff4g11/eg10/dg11/ddffffbeg1",
  "9/bffbffffffffbffffffffbfffffcg11/9ffffffffbffaffffffffbg17/dfffcg37/7fff6g22/76ffffbf",
  "fffffffbffbffffffff3ff37ffffbffffffff3g11/bffeg178/bfffdfffdfffffffdfffffff7f6ffffffff",
  "f7g21/1fff5g33/7f7fff7fcfff7fffffff6fffffff5f7f4g163/dg19/bfffffffff7f7fffffffffbfffff",
  "ffbfff1fffffff3fffffffff7g25/7fff3f3g35/7dg23/bg10/7g17/7g11/37g16/bffffffdg16/3g36/df",
  "fdffdg44/7f7ffffffdff7f7fffffffff7g14/dffffffffdf7dff7f7g32/"]

/-- Packed bitset 86 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask86 : Nat := sunMask% [
  "g291/7g23/7g11/7g71/7eg28/7g66/7g17/77ffff5fffffdeg10/7effffefffff5g28/7g35/7g43/7g27/",
  "7g60/37g52/bfffff3g30/6g11/7g167/efffffffdg33/eg73/dfffcg31/dffddffffbffffffff3g38/5ff",
  "7ff3g17/67ffff7ff7ff6fffff7g12/dg77/7g82/5g83/dff5ffdg11/dff7ffffffff5g218/bfffeffffbf",
  "fbg14/eg23/bffffffffbfffffffffeg11/eg11/eg155/eg11/dg29/eg11/dg65/eg39/7g54/77ffffffff",
  "f7f7fff77g40/7fffff77fffffdeg10/9ffff77g10/7g17/7g36/d7fffffffff7fffff77fffff77g21/7fe",
  "g433/bfffffffffeg15/7fffffffff3f7fffffffffbfffefff7g29/7g39/7f7f6g11/eg25/7f7f7fffffff",
  "ff7g21/1fff5g21/7g17/7fcfbfffffffffcfffffff5fff4g11/eg28/bg20/bffbffffffffbg26/bg11/af",
  "fffffffbg17/dg41/7fff7g28/bg20/3ff37ffffbffffffffbg11/bffeg182/dfffdfffffffdfffffff7f7",
  "fffffffff7g21/1fff5g33/7f7fff7fdfff7g15/5fff5g163/dg29/7f7g21/3g17/7g25/7fff7f7g60/bg1",
  "0/7g17/7g53/7g36/dg59/dg14/7g14/dffffffffdffdff7f7g32/"]

/-- Packed bitset 87 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask87 : Nat := sunMask% [
  "g145/9fbdffdfffffffbfffffbg15/bfbg27/bffffffffdg10/bfffffffffbg20/dg46/bg17/bg71/bg48/",
  "dffffffdg64/dg70/bg144/bg41/bg389/dffdfffdg13/bg29/bg11/dfffdffffbg42/dg160/dg52/bg30/",
  "dg22/bffffffdg227/bffbg38/bffffffffbg35/dg125/dg243/dg124/dg22/b9g29/dg618/dg43/dfffdf",
  "bg11/9g29/bfffffffffdfffffffdfffdg35/dg28/bffffffffbffffffffbg17/bffffffffbffbffffffff",
  "bg92/bg20/bffffffffbffffffffbg11/bg185/dfffdfffffffdg41/dfffdg61/dfffdg304/dg283/"]

/-- Packed bitset 88 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask88 : Nat := sunMask% [
  "g291/7g17/bg17/3g71/3eg28/7g12/deffffdg12/6g34/7g18/7ffff5ffffffeg10/7effff6ffffff6g27",
  "/7g11/bg23/7g43/7g27/7g48/beg10/37g28/bg29/3g30/6g11/7g319/dfffdg13/3g41/7ffffffff3fff",
  "fff7f3ff27ffff7ff3ff6fffff7g12/dg143/7g16/5g83/dg17/dg11/5g186/eg40/bffbg14/eg23/bffff",
  "ffffbfffffffffeg11/eg11/efdg23/7g101/5g27/efffffdfffffdfffffeg23/eg11/dg65/cg39/7g55/7",
  "fff77ffff7f7fff77g40/7fffffbffffffdffffffefffffffff77efffffffff7g17/3ffffffdg22/b9ffff",
  "ff7fffffffff7fffff77fffff77g21/7feg433/bfffffffffefffffffffbfffffbfffffffff3f3g13/efff",
  "7g17/bg11/7g39/7f7f6g11/eg17/cfffffff7f7f6fffffffff7g21/1fff5g21/7g17/7fcf3fffffffffcf",
  "ffffff5fff4g35/dg28/bffffffffbg14/eg11/bffffffffbffaffffffffbg59/7fffeg28/bg20/3ffffff",
  "ffbffffffff3g11/bffeg182/dfffdfffffffdfffffff7f6fffffffff7g21/5fff5g33/7f7fff7fcfff7g1",
  "5/5fff4g303/7dg23/bg10/7g17/7g29/bg23/7g111/7g25/7g38/"]

/-- Packed bitset 89 in the quad geo8r01pos x certificate. -/
noncomputable def certificateQuadGeo8R01PosXMask89 : Nat := sunMask% [
  "g154/dg10/bg17/bg29/77g16/bg12/77g16/5g12/7g15/7g17/bg17/3g29/bg41/3g29/7g12/eg53/7g17",
  "/7fffff5ffffffeg22/5g28/7g65/7f7g11/7g27/7g60/77g58/3g30/6g11/7g319/dfffdg13/3g29/bg11",
  "/5ff7dffff1g11/67fffffff7ffffffff7g12/dg76/77g65/7g16/5g34/7g29/7g18/dffff7g24/5g10/7g",
  "211/effffbffbg14/eg23/bffffffffbfffffffffeg11/eg11/eg155/eg11/dg29/eg11/dg17/dg47/eg94",
  "/75fffffffff7f7fff77g53/dg17/7g10/7g17/3ffffffdffff77fffffcg10/bbg10/bg11/7ffffff7g22/",
  "7g445/eg25/7f7g17/7fffffffff7f7f7g15/7g39/7f7f6g11/eg25/7fff7fffffffff7g21/5fff5f3f7g1",
  "7/7g21/bfffffffffcfffffff5fff4g35/dg28/bffffffffbffffffffbg17/bg11/affffffffbg17/dg41/",
  "7g32/bffffffffbffbffffffff3ff7fffffbffffffffbg11/bg185/dfffdfffffffdfffffffff7ffffffff",
  "f7g21/5fff5g33/7f7fffffffff7fffffff7fffffff5f7f5g163/dg29/7f7g21/3fffffff7fffffffff7g2",
  "9/3f3g36/dg34/7g17/7g29/bg23/3g39/dg49/7g21/7g64/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R01PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R01PosXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R01PosXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R01PosXMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R01PosXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R01PosXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R01PosXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R01PosXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R01PosXMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R01PosXMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R01PosXMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R01PosXMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R01PosXMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R01PosXMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R01PosXMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R01PosXMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R01PosXMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R01PosXMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R01PosXMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R01PosXMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R01PosXMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R01PosXMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R01PosXMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R01PosXMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R01PosXMask24
private noncomputable def m22c450 : Nat := certificateQuadGeo8R01PosXMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R01PosXMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R01PosXMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R01PosXMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R01PosXMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R01PosXMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R01PosXMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R01PosXMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R01PosXMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R01PosXMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R01PosXMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R01PosXMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R01PosXMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R01PosXMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R01PosXMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R01PosXMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R01PosXMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R01PosXMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R01PosXMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R01PosXMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R01PosXMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R01PosXMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R01PosXMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R01PosXMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R01PosXMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R01PosXMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R01PosXMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R01PosXMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R01PosXMask53
private noncomputable def m50 : Nat := certificateQuadGeo8R01PosXMask54
private noncomputable def m51 : Nat := certificateQuadGeo8R01PosXMask55
private noncomputable def m52 : Nat := certificateQuadGeo8R01PosXMask56
private noncomputable def m53 : Nat := certificateQuadGeo8R01PosXMask57
private noncomputable def m54 : Nat := certificateQuadGeo8R01PosXMask58
private noncomputable def m55 : Nat := certificateQuadGeo8R01PosXMask59
private noncomputable def m56 : Nat := certificateQuadGeo8R01PosXMask60
private noncomputable def m57 : Nat := certificateQuadGeo8R01PosXMask61
private noncomputable def m58 : Nat := certificateQuadGeo8R01PosXMask62
private noncomputable def m59 : Nat := certificateQuadGeo8R01PosXMask63
private noncomputable def m60 : Nat := certificateQuadGeo8R01PosXMask64
private noncomputable def m61 : Nat := certificateQuadGeo8R01PosXMask65
private noncomputable def m62 : Nat := certificateQuadGeo8R01PosXMask66
private noncomputable def m63 : Nat := certificateQuadGeo8R01PosXMask67
private noncomputable def m64 : Nat := certificateQuadGeo8R01PosXMask68
private noncomputable def m64c0 : Nat := certificateQuadGeo8R01PosXMask69
private noncomputable def m65 : Nat := certificateQuadGeo8R01PosXMask70
private noncomputable def m66 : Nat := certificateQuadGeo8R01PosXMask71
private noncomputable def m67 : Nat := certificateQuadGeo8R01PosXMask72
private noncomputable def m68 : Nat := certificateQuadGeo8R01PosXMask73
private noncomputable def m69 : Nat := certificateQuadGeo8R01PosXMask74
private noncomputable def m70 : Nat := certificateQuadGeo8R01PosXMask75
private noncomputable def m71 : Nat := certificateQuadGeo8R01PosXMask76
private noncomputable def m72 : Nat := certificateQuadGeo8R01PosXMask77
private noncomputable def m73 : Nat := certificateQuadGeo8R01PosXMask78
private noncomputable def m74 : Nat := certificateQuadGeo8R01PosXMask79
private noncomputable def m75 : Nat := certificateQuadGeo8R01PosXMask80
private noncomputable def m76 : Nat := certificateQuadGeo8R01PosXMask81
private noncomputable def m77 : Nat := certificateQuadGeo8R01PosXMask82
private noncomputable def m78 : Nat := certificateQuadGeo8R01PosXMask83
private noncomputable def m79 : Nat := certificateQuadGeo8R01PosXMask84
private noncomputable def m80 : Nat := certificateQuadGeo8R01PosXMask85
private noncomputable def m81 : Nat := certificateQuadGeo8R01PosXMask86
private noncomputable def m82 : Nat := certificateQuadGeo8R01PosXMask87
private noncomputable def m83 : Nat := certificateQuadGeo8R01PosXMask88
private noncomputable def m84 : Nat := certificateQuadGeo8R01PosXMask89

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63069, 67, 38753, 45167, 9969, 26659, 34501, 260651, 45716, 260657, 233539, 100710, 124470,
    94036, 39073, 260675, 26782, 63164, 64470, 260692, 94391, 260710, 197, 78916, 106993, 515,
    69793, 26931, 247944, 108278, 129726, 260732, 34769, 70015, 49275, 260745, 423, 68277, 43736,
    114857, 189255, 260758, 136372, 260774, 79487, 260794, 260801, 175752, 147128, 103162, 43647,
    260819, 737, 68257, 247671, 53570, 64077, 10559, 63600, 128613, 260839, 158046, 70814, 35132,
    101100, 260853, 260870, 34863, 95508, 208829, 101563, 151001, 35853, 195828, 101007, 3699,
    79707, 63213, 260881, 3737, 260911, 95430, 39588, 235430, 260924, 71086, 142775, 39445,
    136356, 260938, 260951, 1461, 115698, 107891, 882, 176844, 177933, 928, 208746, 128584, 35232,
    80370, 108883, 103297, 11957, 260969, 94903, 64731, 68372, 101209, 95654, 49977, 260977,
    261007, 104540, 261012, 39622, 127406, 44601, 80085, 95479, 28325, 125699, 39137, 12039,
    11077, 147431, 158155, 261028, 53791, 68541, 49654, 261054, 11836, 136627, 64961, 243338,
    261070, 68567, 209002, 261087, 2449, 81736, 40645, 3832, 252812, 261089, 139395, 83042, 96542,
    65328, 80834, 261116, 31008, 80926, 200839, 205912, 148762, 140069, 81100, 261121, 178769,
    39922, 261146, 2589, 39950, 261166, 255522, 218213, 28923, 261175, 36281, 211852, 169712,
    261196, 261203, 40067, 261219, 71920, 261240, 152152, 151480, 71430, 140153, 261261, 29852,
    163371, 123629, 261279, 151536, 243673, 261295, 261307, 67476, 116442, 72202, 2368, 116106,
    112600, 142850, 38210, 124637, 261312, 166028, 14777, 54862, 261328, 115978, 159067, 164009,
    211547, 81337, 247100, 261346, 198232, 101394, 261360, 71887, 168507, 195308, 261381, 136718,
    140131, 261395, 81467, 81505, 228105, 229367, 206588, 54577, 117717, 153286, 4369, 15348,
    137347, 261415, 118108, 62331, 73875, 3310, 55217, 206041, 221413, 181510, 98161, 261431,
    177428, 36691, 131233, 47050, 15933, 261455, 201438, 261457, 261472, 261491, 241443, 228116,
    255691, 170121, 261517, 43037, 261524, 12892, 261547, 163843, 261555, 261569, 97569, 96441,
    65006, 107942, 3007, 30959, 40144, 116810, 109808, 261588, 73266, 117514, 176076, 84478,
    143228, 110114, 261605, 143272, 241066, 131879, 40270, 65088, 96912, 188366, 261624, 229084,
    17986, 163224, 40978, 255926, 144001, 67500, 147766, 252877, 206014, 200414, 153326, 170427,
    206650, 17010, 261641, 261650, 105694, 15533, 67047, 55880, 167208, 55215, 83659, 250522,
    261669, 162298, 131068, 261692, 233928, 261708, 194300, 200581, 261726, 261731, 53164, 261756,
    69076, 261775, 261781, 31688, 109918, 132446, 261794, 261817, 261829, 113468, 171247, 261842,
    149342, 261871, 16083, 261879, 124768, 39821, 85825, 46681, 55532, 96091, 56498, 3617, 17643,
    261888, 105244, 153046, 206192, 74235, 36419, 105377, 167419, 31129, 261918, 261933, 143190,
    96713, 160962, 261950, 15086, 261967, 165858, 50673, 261978, 167167, 83253, 17906, 112761,
    104988, 261985, 262002, 143932, 262029, 128896, 262034, 178291, 159272, 131851, 40839, 147728,
    46462, 262051, 16733, 83408, 170048, 65140, 255915, 262064, 40912, 97980, 138815, 4249,
    116945, 193771, 262083, 262100, 262126, 250469, 67204, 195890, 111584, 36548, 147490, 130996,
    151797, 31466, 113304, 68746, 262135, 82680, 218378, 262144, 229778, 85798, 254998, 38460,
    53173, 198758, 262160, 262187, 55315, 109921, 105790, 41221, 262199, 262220, 132592, 152933,
    147868, 239920, 228404, 55473, 206819, 205822, 55488, 144494, 62010, 262239, 72701]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [262242, 170578, 262267, 85470, 85529, 212711, 45605, 85581, 262287, 262288, 262317, 262322,
    16477, 143813, 262336, 152295, 170285, 84626, 262357, 4143, 262375, 56367, 105519, 212528,
    17389, 262386, 30348, 200608, 5102, 143699, 40524, 262412, 262427, 149430, 262443, 262452,
    262477, 41369, 141116, 262490, 218628, 125306, 171390, 262507, 262512, 262529, 144689, 18414,
    262550, 262574, 262577, 262601, 262614, 262624, 118287, 260232, 118367, 195504, 147991,
    118392, 5695, 262640, 213125, 262670, 171607, 243186, 243204, 137898, 262676, 262691, 191053,
    256200, 262709, 262730, 262742, 230356, 262754, 262780, 145197, 6005, 262791, 6088, 86584,
    262805, 86625, 262826, 86661, 262845, 256318, 262860, 258604, 262878, 244766, 244780, 213408,
    262887, 262911, 256323, 141212, 139653, 57021, 86844, 237582, 262913, 262942, 141246, 201980,
    262956, 262962, 262976, 19359, 171763, 32200, 262999, 145493, 263018, 263030, 65895, 253847,
    263054, 263071, 263076, 263094, 195568, 263111, 32276, 57300, 263127, 263138, 263166, 244951,
    237761, 263182, 263184, 223902, 87323, 57419, 263208, 263230, 224099, 263244, 114216, 263259,
    263279, 263290, 57488, 263311, 263317, 118742, 20165, 263329, 228484, 98824, 263347, 251447,
    133890, 263361, 263385, 263402, 66642, 263421, 263431, 133933, 148844, 208345, 202681, 263450,
    102524, 263461, 6819, 263484, 245106, 196309, 263488, 202748, 214069, 150022, 263510, 263525,
    263545, 249978, 74627, 20536, 41602, 159616, 263555, 263573, 32610, 230903, 263595, 263603,
    263624, 172208, 98941, 263636, 263660, 263666, 263693, 263709, 263715, 263728, 119441, 88318,
    251733, 263747, 21061, 41686, 253270, 186476, 263766, 263791, 263794, 263810, 263837, 263855,
    251818, 32881, 263865, 202753, 263884, 263899, 154429, 231416, 263914, 51397, 69128, 263934,
    58633, 263946, 263958, 192139, 253698, 219276, 263975, 263991, 264015, 264029, 264036, 154695,
    264051, 119814, 264076, 207484, 99155, 264094, 264100, 126726, 264123, 264137, 264149, 89224,
    264175, 165196, 264181, 59072, 89300, 264203, 264215, 264227, 219320, 264255, 264270, 264286,
    264303, 176440, 211302, 235171, 8287, 186845, 177165, 8350, 264310, 264331, 264338, 245868,
    264355, 264378, 160025, 264389, 99517, 76534, 99534, 76563, 264412, 264430, 8667, 264444,
    192628, 264461, 264470, 264493, 8731, 264503, 264523, 264532, 121016, 264553, 37184, 264570,
    68012, 41947, 76969, 59875, 264590, 156015, 264602, 195032, 102799, 264615, 264632, 264641,
    264668, 264673, 90883, 264700, 264715, 264727, 264749, 9388, 33568, 264760, 264770, 232168,
    160083, 162781, 264798, 264815, 264817, 60145, 264847, 246207, 60176, 215924, 257577, 246298,
    179796, 204061, 60304, 121354, 264861, 264876, 264889, 264898, 264918, 227541, 264929, 264955,
    264969, 225562, 264980, 265001, 33751, 265021, 45710, 265036, 265046, 184878, 9694, 265057,
    265080, 232533, 265089, 165526, 77381, 265118, 77429, 91679, 265133, 265140, 246467, 265152,
    265182, 141424, 232610, 187997, 265191, 124276, 121892, 265213, 100134, 185109, 265224,
    265247, 141475, 265261, 91963, 121926, 265273, 265291, 265307, 160244, 265320, 265335, 24969,
    257817, 265355, 219770, 235110, 265365, 232751, 265389, 221877, 174969, 238676, 246619, 51997,
    92282, 265407, 265414, 265428, 265450, 134695, 129647, 265461, 265474, 255504, 265490, 265516,
    265526, 92465, 265542, 25285, 265553, 157015, 185243, 134880, 265568, 265591, 146608, 64312,
    265614, 92634, 265618, 265645, 265657, 92789, 238966, 265672, 216918, 141633, 111136, 239000,
    146696, 265692, 265702, 175176, 265718, 135266, 258175, 169134]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [265734, 265755, 265768, 265783, 265792, 106820, 109164, 265815, 265830, 265842, 265870, 265881,
    265902, 141765, 239144, 265913, 139007, 265931, 265943, 265957, 265975, 265984, 175398, 93273,
    42453, 227653, 26020, 139766, 266013, 176794, 266025, 266037, 210856, 266057, 217250, 100430,
    266068, 26153, 138625, 246982, 266091, 93643, 266096, 266124, 266131, 266154, 93768, 266171,
    266187, 266199, 78615, 266214, 266228, 175631, 266244, 266263, 266283, 226437, 266290, 241957]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [26, 26584, 66868, 66310, 266310, 37512, 9964, 160686, 52557, 195215, 69627, 34393, 208511,
    27085, 79081, 539, 37563, 63977, 217456, 266322, 208649, 63591, 94248, 205402, 288, 34642,
    34551, 10409, 266340, 27062, 266365, 10131, 125598, 266368, 10321, 383, 252731, 241177,
    254643, 42945, 79189, 189447, 150388, 266394, 266414, 208683, 11235, 266425, 10732, 266440,
    157994, 70145, 205605, 45901, 79247, 35815, 37635, 69825, 94028, 180190, 103098, 78904, 38881,
    63138, 266451, 94832, 1602, 124604, 96115, 266476, 1153, 158110, 11112, 11290, 79891, 115841,
    142749, 35281, 111331, 177871, 103048, 136220, 69850, 44574, 112284, 266494, 97337, 169595,
    53707, 266502, 266515, 247811, 111529, 266529, 104372, 112241, 70667, 39380, 48601, 80514,
    1297, 11027, 105257, 266550, 53897, 150624, 255586, 208778, 11202, 196024, 180280, 266560,
    922, 114892, 143003, 180569, 10462, 139296, 61754, 54052, 44024, 64169, 45229, 266579, 35969,
    39549, 115832, 198630, 205873, 49595, 266602, 27955, 266618, 180248, 105319, 247109, 252857,
    67163, 68735, 29085, 28487, 1284, 39527, 266638, 35220, 1773, 107974, 53804, 44079, 266645,
    40552, 37973, 266668, 163086, 266684, 221442, 96173, 123274, 266693, 266712, 123287, 180558,
    169872, 136655, 71182, 71537, 266730, 179426, 46166, 185856, 3988, 112472, 226828, 236595,
    73008, 266750, 49795, 201227, 211553, 266761, 266770, 143132, 144036, 158751, 158763, 266791,
    266805, 140905, 266822, 242461, 117865, 83985, 176962, 164767, 101497, 266839, 144513, 68791,
    143679, 159564, 266861, 80538, 95186, 53874, 195357, 210944, 11711, 61792, 163775, 28440,
    82812, 14709, 266868, 220400, 149040, 266891, 38145, 54097, 198291, 81721, 111571, 196510,
    36130, 242023, 266902, 80782, 266927, 266931, 266959, 113004, 109507, 200979, 81271, 54306,
    151092, 201619, 28928, 266966, 3969, 12962, 206496, 266981, 267006, 229457, 267009, 115997,
    208941, 164145, 235731, 267038, 267041, 103696, 101427, 254928, 163410, 236625, 243298, 13324,
    151565, 180625, 170394, 175943, 67029, 248969, 66817, 83612, 197688, 250391, 267058, 267086,
    159448, 5534, 15547, 84932, 170966, 55238, 209292, 189369, 267088, 28652, 51070, 267114,
    267125, 161464, 256105, 162345, 244273, 181127, 46619, 132370, 41204, 267136, 190525, 51089,
    228301, 17394, 15984, 55415, 123825, 200631, 267165, 97107, 206102, 164780, 30447, 267177,
    4947, 248029, 85858, 16177, 267192, 131406, 41305, 74063, 131507, 72732, 206837, 72764,
    267210, 267219, 74143, 74208, 267239, 267253, 105929, 182180, 267269, 267287, 267297, 189381,
    267315, 267335, 182421, 267355, 267371, 267384, 145949, 208588, 219009, 32414, 267395, 108559,
    183172, 267413, 267435, 267449, 267462, 267487, 21903, 267501, 267516, 203208, 76749, 189409,
    59711, 203531, 267524, 267547, 222213, 260442, 267558, 267582, 242710, 267591, 267603, 93485,
    176913, 66293, 258353, 267620]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [93897, 69611, 69638, 34324, 48895, 129677, 79038, 69872, 64031, 64699, 797, 267641, 267655,
    80437, 11606, 101240, 136677, 101911, 104421, 28068, 49862, 150746, 128727, 147217, 43694,
    1454, 101582, 199749, 140108, 108867, 35260, 1644, 267671, 95670, 103380, 227844, 94815,
    95213, 267691, 205933, 130367, 267705, 16387, 71809, 267717, 209356, 209697, 250745, 267731,
    206142, 123455, 16173, 29184, 85431, 138850, 98411, 57253, 267755, 267767, 241561, 267776,
    154942, 267804, 216274, 267813, 136059]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47, 267825, 93941, 43543, 34367, 37533, 48216, 48458, 94304, 208482, 136340, 11558, 44904,
    51050, 252739, 239537, 11130, 28221, 1823, 187048, 267855, 36157, 267870, 267881, 64207,
    158793, 83675, 152651, 267901, 15772, 267914, 6078, 6412, 267928, 110756, 203706]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [47, 69611, 43543, 37533, 34324, 34367, 69638, 267951, 10034, 48895, 48220, 61677, 69872, 797,
    64461, 129677, 136340, 28068, 49862, 112518, 1478, 43694, 70232, 130367, 54412, 267866,
    152572, 29184, 65843, 267767]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [267825, 93897, 93941, 34367, 69638, 37533, 34324, 10897, 108336, 129677, 48462, 142051, 79038,
    64031, 199439, 48895, 11558, 140108, 95670, 103380, 1684, 28132, 125178, 205933, 267966,
    30190, 15768, 206142, 267969, 57253]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 267825, 34367, 37533, 267997, 26863, 124429, 10111, 127368, 27050, 94089, 268011, 107771,
    69689, 94304, 108336, 10034, 208482, 49261, 45791, 63138, 94832, 268016, 103074, 252731,
    252739, 241177, 239537, 139970, 95100, 27499, 94917, 235664, 27858, 37563, 63977, 38885,
    266455, 268033, 103263, 193318, 35176, 78938, 10216, 27606, 568, 127389, 39023, 37685, 104365,
    10627, 109243, 136340, 11558, 150388, 157994, 11112, 11290, 107079, 70277, 53707, 109454,
    111529, 109420, 35096, 29290, 266502, 104372, 125695, 179070, 268048, 268065, 27751, 100953,
    35983, 39549, 27973, 1019, 158162, 157968, 28528, 1602, 266476, 79954, 150543, 45997, 80298,
    63716, 48601, 163817, 63691, 53899, 210908, 233582, 100901, 11130, 199735, 187048, 169569,
    268095, 64169, 128711, 1096, 28221, 268106, 1823, 95541, 49595, 43795, 11901, 105319, 236420,
    268118, 247109, 54890, 40724, 176054, 12566, 151572, 36376, 123169, 12196, 42728, 112284,
    95186, 61792, 266494, 185747, 53910, 268138, 268157, 54003, 266684, 267855, 180558, 36157,
    165846, 71182, 209068, 268174, 226828, 95880, 170207, 268189, 152239, 226895, 127325, 153277,
    268198, 105641, 229595, 110203, 243175, 15547, 186025, 209257, 239733, 189369, 3371, 176180,
    268219, 266861, 268234, 158003, 268243, 199236, 80514, 80401, 74278, 150624, 176001, 161369,
    163775, 150936, 220458, 221442, 149121, 127019, 143033, 169872, 206291, 97412, 108899, 35320,
    259702, 200979, 158451, 3947, 166809, 268262, 268281, 268299, 82020, 236545, 267009, 268314,
    268321, 116724, 211878, 164468, 158714, 73290, 217853, 179476, 268338, 96838, 170064, 268367,
    83480, 159336, 268380, 83581, 144036, 65210, 229719, 268388, 268404, 268421, 5534, 73891,
    250504, 268438, 131015, 4758, 167521, 170986, 209292, 268453, 266822, 15742, 56079, 56088,
    61703, 95133, 44058, 68527, 268472, 151013, 69220, 80908, 268486, 97347, 268498, 136958,
    266891, 81721, 136556, 268516, 142909, 130368, 29474, 180586, 116690, 250192, 266931, 151419,
    126056, 71739, 197277, 199849, 151327, 82122, 268528, 96489, 268546, 164145, 101849, 108949,
    96545, 268573, 49795, 211553, 72103, 181299, 97647, 158699, 268580, 268593, 72244, 143780,
    220542, 131658, 268613, 268638, 268649, 82562, 72359, 16596, 268661, 55766, 268683, 56320,
    96828, 189815, 124764, 109016, 189859, 250454, 73574, 149222, 267870, 158751, 4499, 49184,
    268690, 66593, 15772, 242461, 47185, 132829, 268717, 212952, 268723, 18380, 268749, 137809,
    268757, 268777, 268786, 194432, 98528, 268814, 212978, 268827, 259783, 113756, 268834, 221571,
    268863, 223693, 213114, 268879, 268883, 268899, 268926, 255041, 267253, 105929, 268932,
    268944, 86560, 56970, 244697, 249086, 268972, 268984, 213499, 268994, 269010, 269034, 269043,
    267355, 269068, 267371, 188119, 269072, 269103, 269107, 269128, 269139, 88298, 269156, 269171,
    183353, 37093, 58334, 269197, 269209, 33049, 59425, 269229, 120742, 269241, 99614, 211323,
    269259, 269275, 269292, 33499, 269311, 269316, 9466, 269341, 174301, 24613, 269359, 269375,
    232653, 156804, 269383, 225861, 269397, 92198, 216583, 269423, 176653, 269431, 269453, 92518,
    92531, 25308, 175076, 248528, 269469, 269482, 78481, 207842, 269493, 135203, 52252, 100251,
    269510, 269534, 269540, 135395, 269560, 269581, 52370]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 26584, 52557, 195215, 38906, 64520, 48220, 48462, 79081, 539, 111822, 269596, 136220,
    44574, 254643, 42945, 266340, 27062, 49294, 34700, 208683, 266425, 165, 208151, 266414, 10732,
    247811, 112241, 266618, 180248, 103098, 78904, 208778, 11202, 180280, 266560, 94028, 180190,
    45229, 80538, 266579, 35220, 107974, 205873, 27955, 28440, 266750, 269607, 143132, 116789,
    175943, 72576, 177283, 200519, 98061, 164309, 4834, 256105, 269619, 1297, 11027, 12081,
    149935, 170638, 266868, 196471, 269637, 117389, 269660, 266902, 71165, 50041, 95575, 29759,
    269673, 143084, 267038, 13324, 269691, 151614, 67029, 248969, 266791, 84932, 170966, 266805,
    162347, 181127, 269696, 267239, 269722, 267287, 65843, 189381, 267969, 182421, 251298, 269736,
    183172, 110756, 21586, 59808, 203706, 260442, 249702, 269759, 269767, 269790, 269795, 269821,
    269824, 269849, 146840, 135441]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [48220, 48462, 78770, 26640, 26687, 37549, 157940, 226454, 38906, 64520, 127251, 26625, 125510,
    111540, 180162, 94416, 42561, 195235, 103098, 78904, 217510, 66360, 10190, 38796, 43725,
    27215, 160767, 34573, 28044, 147202, 78849, 269859, 123101, 150303, 269885, 43875, 269901,
    269919, 46022, 46068, 94333, 387, 249560, 28458, 49496, 255606, 269930, 70292, 222449, 157903,
    53937, 44785, 180237, 11907, 11362, 53772, 267951, 10897, 95356, 11989, 95383, 136622, 80144,
    236158, 236086, 111832, 269947, 43001, 212450, 181440, 147217, 108867, 42662, 269956, 46132,
    269980, 3799, 269989, 209454, 117958, 270001, 2115, 143084, 151614, 270023, 236661, 65177,
    242189, 17089, 18059, 96109, 270045, 111855, 104111, 270056, 196471, 200047, 270077, 229386,
    269637, 72814, 36194, 28792, 50528, 188432, 188138, 54899, 50111, 270087, 270101, 161937,
    54989, 270113, 237108, 270143, 180894, 31210, 123724, 218008, 270148, 153210, 84596, 270174,
    40876, 83432, 270189, 73587, 167482, 270195, 270211, 243947, 243959, 218053, 212761, 3505,
    15745, 147901, 270236, 86098, 213054, 144860, 270251, 220904, 56986, 145448, 270266, 270287,
    270303, 75653, 270313, 66737, 215537, 240633, 270331, 270346, 270360, 249702, 146840]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 26584, 48130, 195215, 34341, 52557, 38906, 111540, 78770, 48220, 26640, 235253, 78849,
    150275, 34700, 180162, 267951, 26625, 27062, 27215, 266618, 269596, 136220, 270373, 11202,
    61639, 103098, 38796, 1737, 112241, 42662, 266560, 236086, 270393, 150730, 1410, 205873,
    27955, 175943, 270400, 31406, 266791, 36649, 209656, 18059, 266579, 95356, 270045, 35220,
    1153, 136622, 28440, 136461, 170638, 266868, 46721, 269637, 266902, 116366, 54899, 269673,
    143084, 269691, 67029, 270421, 15367, 83612, 84896, 243958, 84932, 98061, 170966, 181074,
    266805, 236916, 162347, 270439, 269722, 18948, 270451, 221658, 270470, 65843, 189381, 57059,
    270486, 183172, 75653, 270510, 32929, 21586, 270514, 155646, 270536, 59808, 270547, 146840]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26, 26584, 52540, 52557, 166775, 195215, 64520, 125510, 26640, 48462, 78770, 52567, 269859,
    48225, 49294, 94416, 10897, 127251, 266340, 43725, 180248, 111822, 44574, 104071, 266560,
    270565, 10190, 78904, 80107, 247811, 11202, 269956, 80075, 111832, 45229, 266579, 2288,
    112376, 65177, 3227, 161610, 266805, 151890, 270588, 256105, 80538, 95356, 96115, 111855,
    107974, 136622, 205873, 266868, 196471, 170131, 112351, 269660, 266902, 50428, 269673, 161937,
    269691, 151614, 248969, 4438, 266791, 84896, 177283, 84932, 218052, 170966, 181074, 51070,
    270597, 181127, 270619, 18948, 86641, 267287, 267969, 270628, 270648, 270661, 270486, 270673,
    269736, 162570, 21586, 270700, 192768, 59808, 199107, 270331, 270704, 260442, 249702, 138973]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [47, 26, 26584, 66868, 93941, 195215, 69627, 34367, 34393, 48220, 79081, 37533, 38906, 178923,
    269596, 235253, 266322, 10034, 266340, 27062, 37563, 124429, 175724, 34642, 63138, 45791,
    34700, 94028, 208112, 369, 10216, 48230, 267951, 136220, 125598, 254643, 42945, 94304, 35176,
    270732, 165, 35815, 180190, 270749, 239537, 139296, 111822, 79247, 10732, 157994, 104365,
    136340, 61677, 11112, 38885, 266455, 253604, 104372, 797, 1153, 27955, 61639, 247811, 111529,
    180280, 268065, 188174, 1823, 199735, 28440, 266560, 27567, 64169, 189298, 95186, 105257,
    266494, 205873, 180248, 27751, 1410, 1297, 35220, 35969, 53897, 185747, 252731, 266861,
    158007, 112518, 48601, 269901, 35073, 63691, 29290, 53908, 28199, 180558, 151327, 67163,
    55675, 270755, 226828, 211878, 175943, 5553, 84932, 266805, 36649, 103098, 44024, 269619,
    12196, 42728, 266579, 1602, 270045, 108867, 95541, 170638, 105319, 148726, 270775, 247109,
    269637, 266902, 268281, 270794, 82016, 3988, 116366, 112472, 208941, 164145, 73008, 170207,
    143084, 49795, 211553, 270815, 269691, 268380, 65210, 229719, 72563, 31406, 68735, 268404,
    15547, 250504, 186025, 98061, 189369, 256105, 266822, 15743, 15744, 18059, 241408, 241078,
    270824, 68791, 270847, 270855, 200764, 84264, 100901, 112284, 1284, 80514, 28221, 266638,
    53804, 44111, 187048, 270056, 269980, 266883, 239605, 270868, 29474, 196510, 117389, 140084,
    136655, 3877, 110030, 266927, 71182, 266931, 71537, 270887, 268299, 95575, 199849, 71343,
    270899, 266981, 267009, 169934, 269673, 13324, 72103, 97647, 72171, 270924, 55094, 67029,
    270421, 267870, 66817, 270943, 83612, 267058, 267086, 266791, 270948, 84896, 194220, 152535,
    84927, 268421, 159448, 5534, 200519, 218053, 239733, 170966, 83675, 161996, 268698, 267901,
    162345, 15768, 242461, 181127, 67572, 54713, 4947, 248029, 266839, 98341, 29184, 270961,
    270991, 113520, 131406, 41305, 30582, 267210, 74143, 117336, 199992, 84278, 180757, 268926,
    254352, 271005, 269722, 271018, 267277, 267287, 237527, 65843, 271034, 189381, 244840, 268998,
    269010, 57137, 267355, 267371, 267928, 267382, 271042, 271063, 271084, 271088, 148308, 172104,
    271110, 271135, 69513, 87715, 271142, 271163, 271169, 88298, 191932, 183172, 59697, 271189,
    269259, 108195, 267547, 195112, 203706, 235351, 51805, 121663, 271211, 271222, 232861, 271246,
    135203, 269824, 161774, 269849, 108245, 271257, 146840, 176913, 271276, 66293, 252716, 271295,
    78686, 271299, 271320]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [69611, 43543, 9964, 63591, 10409, 43625, 52557, 217456, 37635, 26744, 27081, 315, 26829, 69872,
    35281, 64461, 115408, 53707, 69850, 44574, 266513, 205623, 79873, 69825, 103048, 37973, 28605,
    241177, 104421, 28068, 97337, 70876, 158110, 169595, 115832, 266550, 150624, 150421, 70232,
    143132, 229595, 177283, 73919, 144513, 70667, 54052, 150730, 80538, 1478, 95342, 12081,
    255586, 30742, 221442, 266868, 130367, 266712, 180569, 3894, 266730, 166809, 54412, 136677,
    266770, 248969, 243175, 72764, 271340, 58272, 271351, 269788, 258353]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [69611, 267825, 34341, 52557, 49261, 78770, 63977, 26625, 266513, 109454, 26829, 150275, 169569,
    157968, 233582, 64461, 241177, 64931, 268198, 229595, 177283, 78938, 38796, 199725, 139039,
    54052, 150730, 1478, 39549, 1737, 266868, 36157, 35320, 166809, 54496, 54899, 152198, 81579,
    270400, 243958, 243175, 267253, 86568, 75653, 61030]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69611, 43543, 34343, 244, 9966, 10409, 43625, 26744, 37568, 26625, 37635, 78770, 180162, 315,
    26829, 39247, 53593, 64461, 169595, 35281, 69825, 271374, 266513, 169569, 103048, 150275,
    28068, 28605, 36157, 73919, 62016, 10146, 54052, 30689, 150730, 1478, 95342, 124604, 70876,
    266468, 268472, 266550, 64931, 271391, 12081, 271402, 30742, 266868, 46721, 130367, 266712,
    54412, 13045, 82169, 188138, 136677, 54496, 13307, 271416, 81579, 161824, 71503, 248969,
    147553, 271424, 267253, 271443, 271351, 61030]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [267825, 37512, 9964, 539, 27081, 52557, 49294, 10111, 49261, 94832, 11290, 63977, 208482,
    189447, 266425, 266440, 53707, 266515, 11558, 180162, 37635, 44574, 266502, 169569, 252739,
    241177, 78904, 103048, 170394, 144036, 229595, 177283, 78938, 69825, 70667, 11130, 80538,
    124604, 158110, 198630, 28605, 157968, 266684, 266868, 266712, 36157, 269660, 242023, 116690,
    35320, 166809, 50041, 221158, 143132, 151614, 248969, 268198, 110203, 243175, 161464, 244275,
    56088, 267253, 105929, 267315, 182421, 58272, 269790]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [267825, 26, 26584, 66310, 43543, 52557, 34393, 37533, 69627, 48462, 539, 34367, 64520, 107033,
    111822, 52567, 217456, 108336, 266340, 27062, 63977, 10111, 26834, 288, 94832, 49261, 49294,
    180190, 94110, 10335, 78938, 150276, 10897, 44574, 266368, 254643, 42945, 208482, 193318,
    271458, 208151, 205605, 94028, 45363, 252739, 10462, 269596, 45901, 150388, 266414, 10627,
    11558, 142051, 11290, 38885, 266455, 266502, 107126, 64031, 45229, 96115, 53707, 270565,
    112241, 125695, 208778, 129772, 100901, 80538, 28221, 11202, 271473, 70667, 112284, 266579,
    61792, 64944, 49595, 266618, 100953, 123169, 48601, 11027, 107974, 39549, 2288, 241177, 12198,
    163817, 35096, 269919, 63315, 53899, 176005, 28132, 163775, 27765, 266684, 271489, 71182,
    271513, 252857, 197277, 164468, 3227, 266791, 143443, 170966, 256105, 78904, 128711, 147217,
    266476, 111855, 205873, 266602, 12081, 53908, 268138, 105319, 266868, 196471, 271525, 271540,
    247109, 269660, 266931, 266959, 266730, 50428, 3947, 271560, 46166, 268258, 269673, 49795,
    159149, 211553, 266770, 268189, 151614, 268381, 270194, 65177, 175943, 144036, 229506, 229595,
    177283, 15547, 268440, 170986, 189369, 29085, 46561, 270588, 268453, 15742, 56088, 85142,
    271569, 271593, 178210, 117865, 211030, 212696, 64765, 11130, 266638, 53804, 1823, 40550,
    150624, 199735, 266494, 149935, 30742, 80908, 82812, 260167, 39670, 96173, 81713, 243623,
    209454, 229386, 151404, 200979, 81271, 71681, 186909, 166809, 50041, 71739, 211097, 97596,
    115997, 226828, 164145, 236595, 55689, 250158, 267038, 108949, 268573, 269691, 67029, 267866,
    158751, 248969, 64207, 167518, 49192, 243959, 243175, 158793, 84932, 131015, 186936, 164309,
    55238, 209292, 181074, 144142, 229605, 271613, 267088, 28652, 266805, 51070, 271629, 244275,
    271640, 15772, 181127, 270619, 83830, 105770, 201384, 41204, 271659, 51089, 226952, 15984,
    55415, 267165, 97107, 101497, 55457, 271678, 17514, 30407, 206142, 31823, 139547, 267253,
    105929, 267914, 182180, 271683, 268948, 86560, 86682, 267287, 254744, 57029, 189381, 267969,
    267343, 202200, 191234, 271711, 269068, 269736, 19754, 213693, 230603, 271713, 271732, 271753,
    271764, 57426, 202358, 271790, 271792, 202565, 110756, 267413, 271814, 271837, 269209, 267501,
    254855, 271844, 33113, 271869, 271887, 271893, 271919, 269316, 271922, 260442, 249702, 269767,
    271943, 254267, 134912, 269790, 78481, 165795, 62928, 271965, 135565, 271980, 25946, 42478,
    267591, 271998, 93475]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [93897, 93941, 160684, 208649, 34551, 199383, 195215, 266322, 69825, 272006, 208507, 37593,
    103071, 79038, 79891, 199439, 94466, 111529, 103048, 136220, 266529, 272025, 94883, 37635,
    69850, 272047, 39527, 252731, 61752, 39380, 80514, 97337, 124604, 112558, 169595, 267671,
    95670, 161355, 125178, 266750, 186025, 98061, 102205, 164767, 269619, 61724, 105257, 198630,
    1684, 112376, 28440, 114892, 143003, 272052, 205933, 123274, 270868, 169872, 266902, 267966,
    268299, 112472, 73008, 101911, 239733, 162347, 132370, 166581, 234434, 272078, 269824, 267603]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [93897, 47, 166775, 195215, 45791, 26640, 37563, 127251, 266531, 109420, 103071, 48225, 158162,
    210908, 268095, 199439, 252731, 272081, 186025, 98061, 176180, 10190, 10216, 80107, 35983,
    198630, 1684, 151055, 54029, 112376, 267855, 266902, 268299, 268314, 241129, 142964, 272098,
    161937, 218052, 239733, 151890, 269018, 267349, 270331, 239080]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47, 266310, 160686, 79081, 208507, 195215, 34700, 124429, 63138, 45791, 11112, 37563, 94304,
    79189, 208683, 266394, 136340, 111529, 266529, 94416, 69825, 136220, 104372, 268095, 252731,
    103098, 239537, 69850, 186025, 98061, 161464, 266822, 10216, 37635, 272047, 54052, 124604,
    158110, 105257, 187048, 28440, 158162, 170638, 14709, 267855, 123274, 180558, 266902, 272116,
    268299, 95575, 268528, 268314, 266750, 143084, 170394, 65210, 66817, 209257, 239733, 176180,
    162347, 267239, 267297, 267355, 267371, 272078, 269824]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [93897, 93941, 166773, 272134, 160684, 34551, 199383, 272006, 66350, 127251, 69825, 26640,
    94416, 37593, 103071, 272145, 243131, 199425, 97337, 79891, 37633, 125548, 266529, 268095,
    69850, 48225, 272047, 95670, 267855, 102205, 152894, 37648, 272081, 53981, 269619, 39380,
    44058, 1610, 158110, 112558, 61724, 198630, 272163, 1684, 112376, 272184, 205933, 123274,
    170131, 270868, 266902, 28792, 12827, 267966, 101319, 151493, 272202, 130450, 241129, 116745,
    101911, 272098, 162347, 233794, 226963, 267355, 166581, 272209, 239080]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [34367, 37533, 26687, 37549, 127370, 107771, 69689, 27048, 26782, 63164, 42561, 78938, 106976,
    94387, 103098, 10190, 195235, 10194, 10216, 193, 78904, 38796, 69983, 129697, 42931, 34461,
    139828, 26794, 10316, 128562, 423, 63138, 68277, 94832, 79157, 94263, 160767, 34573, 272238,
    34588, 268033, 103263, 205604, 35814, 272240, 128599, 129154, 272261, 210937, 107195, 235664,
    27858, 12281, 70700, 61703, 95239, 71093, 151013, 199787, 169246, 272287, 48193, 168454,
    80388, 150052, 53626, 49437, 272290, 125581, 42775, 103168, 169475, 79925, 272319, 11175,
    104453, 37744, 272322, 107058, 272336, 27973, 1019, 49496, 269930, 37830, 11652, 12328,
    123210, 211506, 147152, 221998, 42786, 44700, 198434, 70358, 129458, 11856, 70372, 11568,
    11728, 163068, 272354, 272381, 27546, 259165, 235423, 189496, 11791, 11362, 236086, 108821,
    53772, 111832, 95291, 35889, 53791, 95346, 136608, 68541, 80419, 34900, 196038, 104400,
    101026, 1410, 2288, 104233, 180311, 104347, 272393, 260839, 260853, 272407, 115637, 11390,
    107856, 34868, 235446, 163817, 63691, 95503, 28528, 79954, 39645, 242852, 272422, 53937, 1297,
    11027, 44785, 269947, 272445, 130296, 196471, 242393, 54815, 54202, 81787, 43001, 269637,
    185893, 28792, 158493, 261166, 177256, 249715, 46348, 268262, 272458, 82020, 96417, 272478,
    211852, 272495, 188138, 71895, 50111, 54535, 54989, 272501, 69220, 101253, 272527, 272541,
    40589, 211580, 96187, 40601, 127019, 130116, 272555, 96235, 29449, 12718, 272569, 147447,
    211741, 143033, 272582, 149145, 194027, 180586, 272607, 12383, 36194, 13587, 104824, 13635,
    272619, 177033, 54363, 235701, 188432, 38305, 54474, 272625, 272650, 272657, 130491, 116761,
    72120, 110083, 270056, 272679, 112386, 2326, 272688, 180791, 190005, 193984, 272708, 209045,
    229386, 38194, 71113, 3914, 116690, 115958, 166028, 115004, 272723, 101319, 272738, 201009,
    163104, 50041, 28909, 151129, 95575, 205951, 96399, 272763, 101794, 201024, 13045, 272782,
    201073, 101394, 268528, 272795, 211864, 95860, 272801, 236180, 71991, 82366, 163170, 272816,
    270087, 272846, 140131, 116029, 29833, 272850, 222655, 272871, 36352, 270101, 31061, 136508,
    38396, 54577, 211916, 272883, 200370, 180644, 272910, 159205, 179478, 29922, 96836, 139440,
    198695, 73708, 272922, 272938, 5484, 17010, 255797, 15496, 242179, 194220, 64231, 36604,
    180741, 17089, 46526, 272951, 255834, 144142, 55934, 261708, 164680, 164712, 15846, 29143,
    17328, 132505, 98286, 17501, 212117, 272971, 127667, 17616, 18167, 181225, 138878, 189944,
    71122, 71209, 209515, 14928, 223295, 14215, 206565, 272989, 273002, 268576, 130597, 137060,
    229679, 242364, 273017, 143228, 273037, 273043, 165858, 82562, 85655, 83242, 273070, 273078,
    102069, 55724, 197636, 105448, 56320, 273089, 83408, 40256, 116943, 242379, 222942, 241265,
    50854, 40312, 149218, 223051, 144001, 144036, 229509, 273105, 273130, 273142, 239900, 4438,
    273161, 67261, 117799, 66846, 41079, 137417, 130959, 181482, 241386, 273174, 110203, 118108,
    273184, 209257, 3310, 233778, 201736, 218068, 152683, 273213, 167560, 55989, 209311, 273221,
    36668, 236916, 69067, 218120, 98180, 144238, 266822, 261731, 36719, 241415, 55334, 181699,
    271659, 181535, 126309, 190525, 51108, 62413, 212660, 271593, 56135, 166443, 273235, 136881,
    222700, 273262, 82763, 236981, 31887, 54722, 171120, 46237, 38069, 273273, 270855, 55563,
    168953, 36858, 152099, 178234, 267219, 273288, 97293, 180757, 180804, 54839, 273305, 107926,
    273317, 273328]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [212192, 273358, 31133, 273374, 136777, 131674, 96713, 168617, 143826, 36460, 273386, 112761,
    131851, 273392, 131918, 96888, 226681, 255915, 273416, 188471, 222411, 73564, 193775, 212060,
    177410, 116978, 268380, 270195, 273433, 273452, 43228, 73791, 67282, 255813, 105641, 105058,
    273464, 139521, 105088, 4771, 273482, 142416, 273495, 3371, 82701, 3467, 273518, 273534,
    15742, 15745, 153403, 85203, 273547, 271569, 131258, 96049, 273563, 273576, 170556, 65701,
    273588, 98334, 97057, 273602, 239920, 153549, 30445, 62493, 273619, 201455, 16179, 105815,
    181178, 144494, 17600, 116591, 3596, 200674, 117925, 17718, 270847, 273636, 206179, 273653,
    223525, 74257, 180457, 4075, 228234, 261588, 147687, 262002, 270150, 72371, 84596, 128896,
    273665, 96869, 74488, 255926, 16906, 147482, 229595, 186025, 221112, 212616, 55315, 17302,
    273693, 131560, 147587, 85581, 273708, 273723, 273735, 273752, 273760, 171325, 273786, 273797,
    144613, 273816, 85961, 85984, 273834, 244446, 273850, 273869, 273883, 273903, 262529, 86079,
    273915, 273927, 132969, 262550, 262574, 262577, 273938, 273954, 273977, 262624, 118287,
    273991, 274012, 274028, 213077, 118377, 118392, 244487, 5695, 86353, 144881, 274037, 274051,
    223748, 274064, 274084, 274107, 237398, 118503, 251006, 56755, 274117, 274137, 118550, 274158,
    274162, 171700, 18859, 269703, 145133, 18909, 5968, 230408, 69485, 220904, 274180, 274205,
    274210, 274233, 86643, 274245, 251158, 86693, 56918, 274265, 274272, 274299, 274317, 244780,
    65843, 106105, 274329, 244820, 274347, 267969, 106139, 133511, 274367, 262990, 218850, 57057,
    213535, 256388, 274379, 274396, 19446, 274415, 141258, 274431, 270266, 274434, 251301, 241103,
    274463, 274468, 271713, 271753, 274495, 47298, 274502, 258695, 124024, 274523, 274539, 133684,
    274557, 274560, 20015, 202424, 98812, 274584, 209960, 274606, 32335, 274615, 20131, 146054,
    274625, 251428, 125441, 41523, 274650, 237814, 274668, 118806, 57630, 98869, 196865, 241165,
    274674, 274694, 102543, 210058, 274717, 274720, 146265, 274742, 221769, 274757, 194724, 87715,
    271163, 274778, 274794, 274815, 274817, 274844, 250072, 274849, 214128, 179968, 263595,
    172231, 274869, 274893, 274902, 274915, 214267, 274939, 245208, 274954, 20946, 263667, 224615,
    75046, 88123, 274970, 274986, 274996, 154139, 275009, 275035, 275051, 154168, 275064, 99053,
    275074, 275097, 275117, 88344, 275132, 41679, 41682, 164974, 269156, 275138, 275167, 275168,
    167868, 32818, 275192, 21337, 275213, 275222, 275232, 188823, 275255, 275270, 275282, 159837,
    231416, 275309, 154467, 275327, 245550, 275342, 275356, 275365, 252165, 275378, 33026, 275401,
    167902, 275417, 202940, 21992, 275436, 275449, 275459, 227921, 275476, 22104, 275491, 110808,
    275508, 275524, 203133, 275543, 275560, 275578, 275598, 275600, 275617, 275643, 275648,
    275667, 275690, 275698, 259633, 275716, 275735, 275748, 264270, 275760, 275784, 275793,
    275811, 275824, 75880, 203351, 275843, 33400, 275869, 8216, 76043, 194862, 275887, 106426,
    275898, 8348, 179184, 89723, 173503, 275913, 275930, 275946, 275961, 275971, 99334, 167945,
    89960, 275993, 120548, 276008, 90105, 245869, 187964, 8501, 128246, 109124, 47597, 23064,
    276021, 276035, 264389, 276057, 240139, 120838, 276079, 59598, 276092, 59604, 276100, 110991,
    90562, 276113, 276139, 276156, 276171, 65982, 69143, 76777, 276176, 276192, 155676, 276210,
    276236, 76877, 276255, 276261, 59857, 121144, 264600, 276272, 276303, 276313, 276323, 276344,
    276366, 23650, 276380, 199126, 276391, 276414, 276417, 276444, 276449, 9388]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [276464, 9466, 210402, 276487, 276502, 276521, 276540, 60178, 23873, 203965, 91128, 23960,
    276554, 276575, 51786, 276581, 62738, 276602, 186634, 24019, 47713, 276610, 276629, 60358,
    264876, 276655, 91280, 99830, 174488, 276666, 247560, 276684, 42025, 63905, 276690, 276716,
    276723, 225573, 276742, 257686, 276767, 24337, 165944, 276778, 276787, 276806, 42050, 276826,
    38705, 276839, 134071, 276849, 265182, 246487, 174745, 219610, 216423, 276875, 221340, 276890,
    276905, 276921, 265261, 276935, 276949, 276967, 265290, 276984, 276992, 134499, 277012,
    277029, 277053, 257816, 257834, 24999, 277063, 249365, 277078, 232751, 47909, 51970, 277099,
    225931, 277112, 277134, 246649, 277141, 265516, 277157, 219891, 238859, 277176, 78309, 249702,
    156923, 277193, 232858, 265553, 277204, 248542, 277227, 277236, 33927, 141629, 277259, 277275,
    277284, 277301, 238968, 277312, 33950, 277333, 277354, 277374, 217004, 277385, 277403, 265766,
    277411, 25717, 277434, 175253, 269520, 277450, 277465, 108679, 146840, 139007, 165796, 277480,
    61188, 277501, 277504, 204742, 277529, 277547, 277555, 277570, 277598, 93391, 277612, 242081,
    135836, 226198, 277619, 277637, 258300, 175497, 277654, 247012, 277678, 277684, 277697,
    102979, 277721, 277735, 217358, 235629, 277758, 122892, 277772, 100551, 37481, 277777, 138676,
    185698, 78767, 277802, 165830]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0,
  1, 1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [49213, 78770, 26640, 9969, 26659, 126912, 63938, 127251, 26625, 124429, 10111, 260710, 78916,
    108336, 10034, 94304, 208482, 49261, 111553, 45791, 79059, 157940, 226454, 43725, 27215,
    252731, 241177, 61586, 26812, 94089, 268011, 247944, 108278, 38854, 39268, 64466, 260688,
    210893, 79343, 38906, 64520, 66350, 37568, 180302, 126956, 277820, 94002, 43795, 11901, 34769,
    70015, 79124, 778, 64073, 10555, 70840, 49642, 277837, 27514, 186579, 49448, 180237, 11907,
    114841, 53435, 37685, 109243, 107884, 26978, 211452, 277842, 222449, 10862, 169451, 39216,
    157903, 277865, 670, 198448, 260870, 95508, 179070, 268048, 268243, 70814, 163838, 101100,
    11052, 80401, 170207, 268189, 268234, 195828, 2276, 11683, 209412, 28666, 150781, 163887,
    28116, 140321, 150758, 11094, 95430, 150936, 211878, 54899, 247745, 228208, 14226, 164468,
    161937, 277875, 115786, 158003, 43916, 158223, 95186, 61792, 176001, 115714, 68397, 28424,
    124637, 2710, 270001, 96408, 2115, 71887, 55689, 277888, 116418, 72171, 42728, 11130, 104540,
    49900, 28325, 1096, 28356, 123190, 268106, 12039, 54046, 127406, 268138, 187048, 35320, 72814,
    277912, 277935, 197600, 166818, 277937, 268314, 50528, 113098, 66481, 101849, 43090, 277952,
    130515, 158699, 212450, 217853, 277975, 261978, 277992, 159272, 143338, 181397, 268367,
    181440, 65177, 278005, 15348, 72619, 243175, 113357, 84931, 126293, 239733, 15583, 170961,
    278023, 17161, 181510, 18059, 55287, 54673, 278041, 252913, 56255, 51255, 152079, 96109,
    44058, 268472, 104111, 261146, 250222, 116225, 107203, 198540, 261240, 97611, 151385, 233726,
    104956, 40158, 268593, 195393, 108999, 195682, 278058, 248258, 17849, 270141, 278069, 117540,
    278091, 226895, 278110, 212257, 152316, 242433, 278113, 278136, 218008, 226899, 16631, 240579,
    278147, 127610, 153210, 226915, 153228, 218289, 248277, 127325, 226670, 97865, 74454, 83463,
    270189, 73520, 17996, 189859, 278172, 278190, 278203, 16803, 218304, 66565, 212072, 67500,
    65210, 4369, 72624, 268404, 167208, 73891, 268438, 250522, 167521, 143490, 261726, 36691,
    56088, 186600, 85182, 144303, 261781, 51089, 278209, 179413, 102274, 15959, 140972, 15975,
    212697, 278235, 241079, 51189, 82786, 84185, 16249, 62044, 278255, 68811, 5270, 74143, 74235,
    112896, 278257, 74627, 278285, 102571, 227171, 245173, 278297, 129243, 278308, 278332, 278346,
    269171, 278367, 263810, 278376, 278388, 270315, 202831, 278410, 278424, 278436, 124228,
    278455, 245712, 128121, 278464, 278494, 278507, 257349, 278519, 278543, 90467, 187317, 90493,
    264461, 278550, 278570, 278589, 184308, 240633, 278598, 278614, 264700, 156177, 269341,
    278634, 156194, 278644, 247778, 278668, 232281, 225387, 278674, 165429, 278694, 24592, 278706,
    278725, 216407, 278751, 232645, 240204, 156767, 278755, 225798, 253429, 278781, 278799, 43495,
    278804, 278817, 278845, 238766, 269415, 278853, 278877, 146519, 278882, 219904, 278911, 25482,
    278916, 25524, 247637, 246818, 207842, 278937, 269493, 278950, 252598, 278971, 52252, 278984,
    279000, 100219, 100251, 25708, 279014, 188090, 25748, 279025, 122464, 175371, 279049, 61210,
    258266, 279070, 279085, 279094, 207951, 279105, 279128, 205048, 242780, 61406, 106867, 249466,
    279146, 279165, 279176, 279193, 129115, 279215, 61532, 43524, 279224, 157714]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [52540, 48130, 166775, 34341, 49504, 279234, 94374, 38804, 27122, 100800, 268016, 103074,
    260657, 233539, 39073, 260673, 94333, 387, 125510, 111540, 279262, 94732, 43788, 94162, 37700,
    222516, 123101, 150303, 49359, 279265, 11989, 95383, 258397, 104473, 241199, 115659, 46022,
    46068, 267997, 26863, 28221, 1823, 260977, 261005, 107077, 70279, 11957, 94903, 96545, 29842,
    151536, 181299, 35030, 269901, 101567, 70519, 158117, 151005, 269919, 70648, 279292, 39314,
    27751, 100953, 27765, 28199, 40724, 12566, 66476, 80504, 161517, 35096, 101584, 28107, 49618,
    52889, 29290, 63711, 158430, 1754, 223176, 35523, 279297, 279322, 54890, 28992, 65328, 80834,
    136588, 36376, 249532, 108446, 261817, 17643, 266861, 70910, 112518, 34863, 270045, 111855,
    11420, 208829, 28132, 163775, 82849, 14796, 97501, 115978, 250275, 107989, 44134, 170173,
    279335, 29652, 198232, 14865, 222835, 13999, 2222, 236611, 65037, 261381, 136714, 140153,
    261307, 229367, 206584, 13391, 176076, 50703, 279347, 279361, 279389, 188366, 255766, 261415,
    68724, 190192, 105694, 107522, 261692, 221413, 29078, 36724, 279405, 47050, 178210, 279422,
    205760, 31729, 131321, 249751, 51231, 16208, 201486, 200764, 228116, 279427, 263603, 192031,
    279455, 8133, 107633, 99517, 241821, 215955, 248791, 279469, 279472, 279491, 134373, 121926,
    238676, 279511, 259997, 228914, 279520, 265692, 135266, 279550, 42453, 78615]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 267825, 52540, 48130, 166775, 34341, 93959, 69653, 128486, 100788, 27306, 79048, 27021,
    279567, 157794, 63168, 68991, 157821, 112080, 161234, 125510, 111540, 42521, 193355, 49359,
    279265, 107077, 70279, 11349, 189511, 69328, 48466, 10146, 37648, 45866, 28044, 34724, 147202,
    35030, 279570, 169216, 70648, 96542, 96545, 261116, 181299, 66476, 64668, 279589, 196116,
    70519, 70529, 52870, 158117, 206227, 1831, 158430, 167010, 150514, 158060, 193702, 110164,
    39206, 242116, 142826, 189298, 68378, 129973, 269901, 46119, 28349, 35096, 28107, 52889,
    29290, 168479, 95656, 48615, 269919, 12165, 44808, 64944, 1983, 97501, 107989, 253642, 279335,
    279608, 13999, 112365, 211726, 105335, 129486, 206520, 29006, 136588, 80853, 223660, 239644,
    103754, 137050, 117475, 168447, 15042, 193716, 143864, 50689, 29972, 17927, 178979, 152389,
    74394, 279617, 279389, 84650, 279638, 279648, 130824, 16817, 55069, 255766, 55140, 261414,
    14525, 190192, 115151, 107522, 221412, 167576, 36724, 279679, 279680, 279702, 279716, 141570,
    279741, 279758, 279772, 279780, 265692, 279802, 135266, 279808, 279826]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 48130, 166775, 34341, 69653, 49504, 279234, 93959, 48220, 27306, 260657, 266340, 100800,
    112080, 260675, 279567, 69871, 157821, 94333, 222516, 94732, 63168, 267997, 123101, 222251,
    161234, 222493, 193355, 46022, 279842, 229292, 94162, 279265, 45866, 142826, 1823, 70648,
    70279, 48466, 10146, 37648, 38885, 279869, 279880, 66476, 139039, 28221, 11989, 70618, 71004,
    158430, 261005, 100953, 28199, 170173, 279894, 29842, 181299, 111540, 147202, 64668, 268219,
    266861, 35030, 68378, 136438, 269901, 46119, 279589, 161517, 279570, 70519, 49618, 168479,
    95656, 48615, 107989, 40724, 65328, 261307, 136588, 82546, 241339, 110164, 15365, 31618,
    242116, 269619, 70910, 101567, 28349, 270045, 28107, 206227, 29290, 269919, 12165, 208829,
    167010, 271390, 1737, 101305, 197595, 185816, 14803, 1991, 97501, 193693, 44134, 187088,
    279608, 13999, 261381, 80834, 239644, 193702, 83087, 143864, 239684, 50703, 239856, 178979,
    279904, 55069, 206629, 261414, 68724, 249532, 55154, 4582, 115151, 229728, 107526, 279934,
    261692, 36724, 103842, 16208, 5110, 200764, 228116, 49840, 75293, 32704, 192031, 7797, 279938,
    279965, 279472, 279973, 279702, 279999, 280015, 280016, 280038, 280061, 265692, 279550,
    280069, 108267]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [267825, 52540, 34341, 166775, 93959, 279234, 49504, 69653, 48462, 79048, 233539, 27062, 27122,
    161234, 39073, 27021, 34593, 68991, 387, 37700, 279262, 157794, 26863, 150303, 103145, 112080,
    11023, 42521, 46068, 279842, 229292, 43788, 49359, 34724, 35030, 28221, 44808, 107077, 69328,
    10146, 37648, 266455, 115455, 199498, 66476, 12142, 30712, 95383, 1823, 54029, 158416, 260977,
    27751, 27765, 222835, 96545, 280084, 151536, 125510, 28044, 68378, 129973, 28349, 101584,
    158117, 1831, 63711, 169216, 95656, 269919, 12165, 28580, 167010, 161369, 163775, 70648,
    279335, 28992, 140153, 80834, 12566, 193702, 280105, 249772, 5424, 270599, 39206, 64668,
    53980, 80107, 269901, 46119, 34863, 35096, 70529, 52889, 111855, 151005, 168479, 11420, 12081,
    97501, 253642, 280126, 35583, 29652, 13999, 44841, 175873, 127785, 2250, 163627, 211726,
    65328, 229367, 168447, 74370, 279617, 279389, 280130, 40858, 84650, 50845, 110164, 255766,
    14525, 55154, 17040, 190196, 105694, 108446, 229728, 280148, 221412, 29078, 229831, 280174,
    47050, 178210, 30360, 279422, 17484, 280179, 192711, 241821, 203854, 280195, 280208, 280015,
    100148, 280226, 280253, 280061, 280263, 279716, 228914, 279520, 135266, 280281, 26087]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [49213, 47, 267825, 9969, 26659, 52540, 48130, 78770, 26640, 93959, 69653, 34381, 78799, 38833,
    10083, 124429, 10111, 243473, 280291, 128494, 100796, 157940, 226454, 27306, 79048, 10146,
    37648, 38854, 39268, 112080, 161234, 280313, 247083, 252731, 241177, 220096, 34434, 42521,
    193355, 11349, 189511, 52747, 280329, 78963, 69777, 280342, 49124, 104172, 233586, 222449,
    157903, 28044, 147202, 39599, 235437, 48507, 114841, 64489, 53435, 49359, 279265, 211452,
    277842, 45866, 34724, 195828, 28666, 28116, 95430, 44601, 35930, 280360, 158153, 39206,
    242116, 142826, 35831, 268228, 79722, 70840, 196116, 95372, 70529, 52870, 49642, 206227,
    196142, 161528, 44808, 49989, 150936, 247745, 35365, 280375, 277875, 103502, 64668, 97305,
    158003, 80107, 158223, 1586, 269901, 279570, 28349, 70519, 158117, 169216, 168479, 280384,
    269919, 167010, 150924, 176001, 1737, 68397, 1243, 80810, 96257, 222825, 209075, 280411,
    239777, 163144, 201683, 278091, 97865, 280431, 201357, 70754, 12312, 115786, 158194, 43916,
    209412, 129973, 46119, 34863, 279589, 163838, 150781, 108807, 150821, 163887, 11052, 1831,
    142800, 150758, 48615, 12165, 208829, 49946, 95564, 115714, 28424, 261130, 1983, 206371,
    277935, 14803, 189140, 280440, 72909, 280462, 108844, 169711, 36298, 35350, 277937, 175873,
    96477, 112365, 261208, 211726, 201154, 125824, 239644, 233726, 117475, 108997, 280465, 17849,
    193702, 181312, 256087, 278069, 193722, 131738, 239684, 163440, 50689, 178285, 17927, 16620,
    83291, 163461, 131823, 211959, 152389, 102126, 115081, 279379, 40858, 3074, 44264, 279640,
    83463, 16738, 164597, 278172, 73667, 278203, 110164, 16817, 66567, 65177, 74526, 50955,
    126242, 55140, 261414, 72619, 3270, 280481, 4660, 280505, 163232, 194260, 280512, 244342,
    144102, 17139, 30196, 280539, 221412, 17161, 167574, 109024, 151993, 18059, 167260, 224306,
    230951, 280545, 280564, 258870, 280585, 245980, 280598, 280612, 280627, 138225, 240204,
    265245, 280640, 188026, 280664, 219746, 51997, 238766, 280675, 134813, 280692, 258047, 279772,
    279826, 280705, 280730, 280739]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [93902, 69612, 266340, 27062, 27021, 279567, 280761, 280779, 10862, 39216, 166775, 34341,
    161249, 78995, 53851, 95401, 102035, 73409, 150378, 94692, 35030, 28107, 52889, 70648, 81271,
    107989, 187084, 279335, 159102, 266981, 29006, 96545, 175901, 280796, 53022, 181299, 12527,
    136588, 195393, 128880, 140667, 280803, 190045, 50175, 50914, 280825, 166033, 16803, 129243,
    257349, 280835, 279680, 279702, 279716, 252337, 141570]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [12, 93902, 69612, 27021, 279567, 94326, 392, 222025, 70135, 53851, 95401, 107989, 193693,
    187084, 104867, 187088, 280126, 279335, 35583, 159102, 187425, 190045, 50175, 280863, 280865]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [14, 93902, 48220, 34341, 10862, 279567, 48165, 111540, 94326, 392, 66923, 100769, 150378,
    96109, 28107, 95401, 280888, 280898, 107989, 187084, 190045, 73409, 110157, 50175, 176219,
    257349, 280916, 280865]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [12, 69612, 48462, 166775, 39216, 27021, 157767, 125512, 94326, 392, 150265, 10067, 94692,
    53851, 52889, 104111, 279335, 159102, 103648, 280938, 140703, 190045, 102035, 50175, 280863,
    129243, 280954, 90341]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [49213, 47, 9969, 26659, 48130, 34341, 78770, 26640, 48165, 93959, 69653, 48220, 243473, 10111,
    124429, 266340, 10146, 260675, 26812, 157821, 252731, 161234, 63168, 37568, 112080, 108722,
    66923, 128486, 27306, 226454, 157940, 268011, 279567, 69871, 107808, 247083, 10559, 280964,
    48466, 79343, 210783, 193355, 79059, 78995, 189511, 27736, 272025, 39268, 27514, 280329,
    39599, 94162, 79420, 279265, 157903, 109243, 150936, 48507, 114841, 169445, 701, 45866, 28044,
    147202, 66476, 28116, 49989, 111540, 260688, 211452, 277837, 279869, 70618, 95508, 70648,
    150378, 670, 222493, 27875, 46084, 269619, 195828, 279570, 28666, 268106, 71004, 48615,
    179070, 1586, 161517, 101567, 150781, 70519, 52870, 206227, 61792, 161528, 209075, 39206,
    242116, 139039, 108363, 44601, 68378, 46119, 142174, 163838, 70826, 70840, 150821, 168479,
    104111, 176001, 54046, 158153, 14803, 2710, 270001, 211878, 54899, 247745, 168537, 277888,
    235546, 175901, 261116, 136588, 84329, 64668, 39131, 104540, 35930, 43916, 11683, 96109,
    209412, 279589, 1096, 28107, 101100, 280384, 269919, 12165, 208829, 158430, 167010, 150924,
    271390, 68397, 28424, 178768, 280989, 280898, 197595, 97501, 107989, 254962, 187088, 3969,
    280403, 82003, 222835, 35350, 200261, 201683, 211726, 158629, 53022, 181299, 81544, 130204,
    80853, 239644, 158699, 212450, 40821, 82546, 159272, 241339, 278190, 110164, 74526, 281004,
    55140, 280431, 239733, 170961, 115151, 103842, 220566, 5110, 56255, 115786, 189298, 28349,
    123190, 29290, 95564, 268138, 280888, 1991, 252844, 197608, 279608, 169711, 2151, 36298,
    13999, 277937, 112365, 3007, 82260, 151493, 13293, 12548, 103754, 233726, 147458, 29896,
    53038, 83087, 159196, 281012, 128880, 140667, 256087, 15042, 278069, 151630, 117540, 277975,
    193716, 143864, 131718, 239684, 152288, 278110, 212257, 50703, 226899, 178979, 16620, 53080,
    40847, 279379, 3074, 50175, 281028, 102171, 73520, 280825, 73667, 278203, 16803, 55069, 66565,
    84761, 206629, 281042, 164282, 15348, 50955, 126246, 261414, 206653, 249532, 113357, 280512,
    229728, 107526, 279934, 31611, 18059, 36724, 281056, 281081, 281089, 229103, 136921, 5128,
    278255, 74143, 112896, 278257, 74620, 176219, 74800, 281114, 281133, 280954, 7278, 41700,
    269171, 281137, 67859, 278388, 281164, 281169, 281189, 207381, 279938, 38663, 22452, 281207,
    281229, 257349, 281242, 280916, 187317, 280598, 281248, 156008, 281273, 174563, 281293, 24520,
    9905, 279680, 240204, 279702, 134478, 242888, 253464, 92130, 141488, 281305, 280038, 51997,
    281317, 252337, 78189, 146537, 281337, 134813, 281359, 278916, 92843, 265692, 279802, 279826,
    175269, 280705, 157445, 61453, 281374, 165820, 106867, 279193, 281391, 281397, 157669]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [279232, 26625, 10014, 49261, 34669, 235253, 10034, 100800, 44638, 111553, 108278, 61677,
    100675, 180302, 69328, 78849, 196415, 45791, 70150, 38906, 123101, 94333, 70135, 268157,
    208482, 43665, 147431, 261005, 279842, 170207, 11989, 46022, 100953, 71452, 100769, 94089,
    10862, 39216, 129958, 35073, 27949, 95133, 140321, 70279, 279894, 242420, 128673, 126219,
    268219, 268234, 268243, 28325, 270045, 163887, 11052, 150758, 129914, 115714, 205878, 277935,
    81271, 44134, 96408, 82085, 261381, 243805, 80834, 63747, 261307, 239849, 137050, 195393,
    17849, 239856, 279904, 278172, 68724, 14525, 144102, 66855, 4947, 49840, 152088, 68811,
    271424, 167638, 281408, 278455, 90493, 281438, 278755, 278911, 269493, 100219, 281448]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [14, 267825, 93902, 78799, 157757, 280291, 268157, 392, 11349, 103074, 222449, 78963, 100796,
    49359, 100675, 10862, 150746, 270045, 95656, 1737, 115714, 1983, 72909, 4104, 137050, 83383,
    4142, 44264, 110157, 126217, 144102, 215561]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [14, 157757, 78799, 49261, 26625, 78849, 157772, 43665, 268157, 261005, 10014, 34669, 94333,
    61677, 70150, 222298, 208482, 38906, 70135, 44638, 100800, 103074, 100769, 100675, 100796,
    268243, 28325, 150746, 270045, 11989, 70866, 196142, 129914, 1243, 277935, 44134, 82085,
    209491, 4104, 137050, 126217, 167488, 84864, 65610, 132718, 152946, 132769, 49840, 271424,
    281467, 281485, 281438]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [267825, 38833, 78799, 49261, 100796, 111553, 180302, 280291, 42521, 53435, 39216, 280313,
    150514, 49359, 11349, 69328, 78963, 222449, 10862, 125599, 70117, 277842, 103502, 158117,
    196142, 1831, 205878, 1983, 81271, 170173, 71452, 126217, 65177, 70754, 35831, 42728, 97305,
    158194, 28325, 34863, 270045, 11989, 108807, 95372, 70529, 163887, 95656, 158275, 140321,
    115714, 95430, 1243, 277935, 163843, 72909, 281488, 266981, 175873, 103648, 277875, 137050,
    195393, 117475, 17849, 181312, 44264, 278172, 16817, 262126, 68724, 144102, 109024, 83756,
    7340, 281506, 281530, 279965, 278755, 265245, 188026, 278845, 141570, 258047, 279758, 279772,
    281545, 279780, 100219, 280739]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [49213, 267825, 9969, 26659, 52540, 166775, 26640, 78770, 157767, 69653, 93959, 48462, 280291,
    124429, 10111, 27062, 37648, 39073, 61586, 68991, 112080, 241177, 157794, 66350, 161234,
    63964, 150265, 100788, 79048, 157940, 27021, 94089, 226454, 34593, 140014, 280313, 64077,
    80474, 69328, 281565, 210893, 42521, 111553, 161249, 281578, 11349, 205623, 38854, 49448,
    52747, 235437, 43788, 222449, 49359, 64590, 37685, 268234, 64489, 53435, 281599, 277865,
    28044, 34724, 147202, 35831, 28666, 158416, 64466, 125510, 277842, 115455, 186579, 35030,
    30712, 260870, 27798, 281601, 94692, 198448, 11023, 12142, 129973, 1096, 28116, 169216, 12081,
    95430, 268048, 79722, 95186, 196116, 70529, 158117, 163887, 63711, 151005, 280384, 239777,
    39206, 242116, 44603, 158003, 49900, 96109, 28349, 108807, 1144, 49642, 11052, 193872, 95656,
    12165, 11513, 54029, 158155, 96408, 2115, 175873, 29006, 96542, 12527, 82459, 116418, 31076,
    164468, 161937, 277875, 281623, 66476, 103502, 64668, 53980, 115786, 158223, 1584, 269901,
    46119, 34863, 70814, 52889, 268106, 1831, 140321, 281641, 150758, 104111, 167010, 127406,
    280360, 115714, 96257, 72855, 189140, 170173, 222817, 201619, 103633, 280126, 279335, 281488,
    13999, 127785, 103648, 40066, 109727, 211726, 105335, 101849, 158186, 109730, 96545, 280796,
    149943, 239644, 104956, 193702, 261978, 280105, 249772, 222967, 181440, 14525, 243175, 84931,
    201357, 167576, 66622, 167260, 54673, 236952, 30360, 17484, 70754, 42728, 35096, 28356,
    168479, 64944, 28424, 281654, 1983, 43037, 277935, 97501, 280440, 253642, 72909, 68617,
    166826, 44841, 200224, 280938, 235482, 206520, 17807, 71499, 195393, 168447, 108999, 153109,
    229126, 248258, 280465, 17849, 140667, 190045, 163440, 281674, 50689, 83261, 226915, 153228,
    218289, 102126, 279617, 279389, 40858, 262354, 123412, 84650, 279640, 281680, 74454, 181397,
    83463, 279648, 50845, 4270, 223030, 50914, 280825, 164597, 244048, 278172, 82668, 16858,
    130873, 65177, 255766, 107490, 55154, 17040, 190196, 163232, 15583, 108446, 221412, 233935,
    109028, 181510, 151993, 255963, 181112, 229831, 30288, 85182, 144303, 17322, 51089, 278209,
    281703, 14657, 212095, 144471, 102571, 172292, 129243, 230963, 280954, 154426, 41730, 280564,
    281715, 281738, 281759, 281761, 281787, 90243, 280916, 168878, 160004, 90341, 281794, 281815,
    281831, 203471, 281854, 278598, 281869, 197151, 281872, 281896, 269341, 281909, 60278, 281929,
    280208, 281947, 280835, 281967, 281975, 265245, 100148, 281995, 282010, 146400, 51954, 282026,
    228860, 279716, 238766, 141570, 258047, 92607, 279772, 279780, 282037, 135266, 279014, 62881,
    282055, 280739, 135607, 175371, 122519, 242749, 279105, 242767, 282076, 282094, 282103]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [49506, 127251, 43564, 45791, 68239, 52567, 108336, 27122, 38944, 79059, 247944, 142051, 235265,
    126956, 269859, 48466, 69373, 49261, 11236, 64520, 150303, 387, 222025, 54003, 94304, 139343,
    80085, 260979, 229292, 268189, 95383, 46068, 27751, 123694, 10067, 268011, 10862, 39216,
    11683, 68527, 63315, 38127, 95524, 107077, 282118, 201187, 280084, 97673, 158376, 43916,
    266580, 209412, 163838, 150781, 111855, 80401, 12039, 161369, 150936, 179335, 2710, 29652,
    266981, 277937, 73035, 110049, 140153, 65328, 164223, 229367, 233726, 74370, 280130, 130824,
    278203, 16803, 194197, 4660, 115151, 29078, 280174, 282136, 233794, 177446, 179413, 267165,
    227171, 282156, 210322, 165429, 278817, 241898, 247637, 100251, 279025]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [12, 47, 69612, 34381, 63135, 243473, 54003, 94326, 189511, 268016, 157903, 128494, 69777,
    279265, 235265, 39216, 80107, 43916, 68378, 111855, 227844, 123562, 169711, 112365, 97673,
    140703, 131738, 170284, 16565, 130824, 4660, 282171]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47, 10083, 34381, 45791, 128494, 79059, 126956, 243473, 193355, 114841, 10862, 247083, 158060,
    279265, 189511, 48466, 69777, 211452, 94939, 39216, 157903, 266369, 266580, 279589, 70519,
    95372, 150924, 222835, 266981, 112365, 123694, 97675, 18059, 195828, 97305, 43916, 68378,
    282177, 11683, 150781, 150821, 206227, 196142, 111855, 95383, 142800, 208829, 12039, 95564,
    49989, 268138, 1243, 280898, 14803, 81271, 254962, 97569, 169711, 277937, 247745, 233726,
    117475, 131738, 16738, 130824, 278203, 16803, 16817, 282206, 126242, 4660, 29078, 38460,
    280179, 111016, 282220, 220994, 279680, 156767, 280664, 51997, 278817, 134813, 247637, 282231,
    279802, 279808, 279826, 280705]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 63135, 34381, 45791, 127251, 269859, 48174, 139343, 260979, 54003, 43564, 68239, 387,
    142051, 11236, 37720, 94304, 64520, 222025, 38944, 268016, 27122, 10067, 128494, 235265,
    97305, 158376, 95372, 111855, 95383, 112544, 80401, 12039, 227844, 123562, 179335, 189185,
    29652, 277937, 97673, 130824, 55906, 31544, 282242, 280174, 233804, 282271, 252928, 132684,
    231455, 282156, 282277]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [47, 9969, 48130, 45167, 34341, 78770, 48220, 26625, 180162, 124, 235253, 266340, 124429,
    127370, 260657, 10034, 208482, 27048, 94089, 63164, 270373, 94374, 94391, 103098, 268011,
    100800, 103074, 150275, 37568, 61677, 26744, 70015, 260688, 26931, 282298, 123101, 94333,
    38906, 69797, 35176, 38796, 45791, 27215, 193, 107094, 111540, 79059, 78995, 136380, 249560,
    236395, 217521, 66360, 139970, 43736, 282311, 267951, 270749, 210742, 211452, 49437, 79487,
    112152, 147202, 10631, 109243, 169451, 282335, 272240, 150331, 272319, 701, 10559, 53593,
    35281, 259165, 282340, 63691, 29290, 268106, 266503, 64015, 253604, 39451, 104372, 179070,
    233582, 80298, 236086, 53869, 63195, 94903, 28199, 54046, 11112, 268157, 43795, 43816, 44700,
    166965, 169569, 168430, 261005, 11901, 282357, 11728, 46022, 70279, 217576, 235129, 241191,
    228043, 1096, 1737, 101567, 1410, 49642, 1823, 100953, 260951, 44079, 199735, 195828, 150886,
    108867, 101100, 61792, 208829, 74278, 11090, 266603, 268219, 112518, 39381, 269901, 28107,
    70519, 268472, 260924, 64169, 2276, 209412, 95133, 198158, 79954, 147431, 187048, 269619,
    150730, 104540, 158388, 150746, 80514, 150781, 95508, 42728, 158007, 1478, 11989, 205701,
    112284, 189298, 268243, 1297, 105319, 282380, 2402, 267855, 282384, 73008, 211878, 170207,
    206565, 261307, 72171, 239644, 270924, 272883, 270045, 163838, 270056, 103541, 36085, 282400,
    130339, 80642, 81036, 193967, 240493, 170700, 282426, 97412, 180457, 71122, 127515, 101737,
    114975, 14796, 14803, 270001, 270887, 279322, 2920, 48297, 116366, 4075, 282441, 272871,
    181299, 136578, 13352, 16477, 15086, 233901, 282455, 84843, 281004, 243958, 126289, 17580,
    143689, 282478, 180757, 136461, 80908, 2334, 255658, 116079, 136958, 221470, 103555, 236732,
    65286, 270077, 180586, 38220, 282482, 124642, 277935, 1991, 252844, 250275, 28905, 101332,
    95575, 185784, 282498, 104888, 101186, 217781, 169712, 107203, 188138, 96489, 168507, 268321,
    178006, 3031, 261240, 236182, 143084, 261381, 270087, 40724, 272657, 29833, 163371, 81505,
    81546, 130204, 110083, 81579, 128673, 180646, 54989, 212450, 152239, 103788, 281012, 270143,
    117514, 217853, 282516, 242364, 282530, 193716, 282550, 143218, 282569, 261605, 83242, 104988,
    270150, 226899, 159272, 279904, 55023, 177410, 268380, 16906, 61950, 170427, 137417, 130959,
    55146, 72563, 270400, 201311, 268198, 273174, 194220, 62331, 139521, 5534, 250504, 177951,
    278023, 193794, 282576, 164347, 209656, 190463, 98180, 144238, 261439, 18059, 55276, 36724,
    241078, 236981, 282594, 63659, 47148, 65761, 107554, 262402, 270847, 270855, 62044, 282615,
    56255, 112896, 272052, 72814, 71560, 127529, 282626, 117423, 164009, 268273, 268299, 151327,
    198540, 129486, 136714, 108968, 81467, 266761, 206596, 158699, 40158, 195682, 217824, 185937,
    40821, 180865, 117540, 176098, 277975, 189755, 131707, 282652, 194156, 102069, 84598, 128910,
    282661, 40847, 147728, 3074, 262357, 65070, 170048, 170064, 282676, 282690, 189839, 44315,
    16803, 83581, 167488, 65210, 131993, 117758, 267870, 281042, 151727, 16972, 197689, 243946,
    105058, 268404, 268421, 273464, 166380, 218053, 3310, 239733, 17106, 261692, 153332, 17196,
    212373, 113393, 152772, 15715, 17246, 38460, 242461, 281081, 124768, 40467, 181178, 281089,
    170578, 262267, 16207, 68811, 282707, 74143, 81040, 13597, 282728, 14777, 42901, 13690,
    222638, 71739, 221158, 2222, 169934, 233726, 268580, 158714, 101451, 107448, 279361, 83527,
    124764, 280825]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [73587, 229509, 153298, 73791, 240731, 107522, 268698, 36691, 129506, 72701, 3596, 177493,
    147893, 273797, 282744, 147946, 282756, 18315, 282775, 282799, 32058, 18380, 282815, 262548,
    282824, 262601, 44913, 282834, 133079, 282853, 213054, 282875, 221571, 56582, 282895, 118392,
    256116, 5695, 282904, 274051, 118492, 56671, 86455, 282913, 282937, 262722, 282957, 268926,
    270439, 267253, 201785, 270451, 251110, 282963, 282989, 283006, 69493, 283020, 182234, 283033,
    270470, 56970, 201930, 249057, 258594, 244766, 251203, 244770, 283048, 283071, 57021, 64262,
    283077, 268972, 262962, 262976, 57059, 32200, 262999, 283089, 283109, 6535, 253849, 283128,
    283140, 245033, 228484, 271084, 283157, 213912, 283182, 263361, 57630, 149645, 283191, 57658,
    219058, 41557, 62657, 283207, 230827, 194691, 263486, 283224, 283238, 150022, 283251, 283267,
    271163, 283284, 74689, 283297, 283319, 98926, 167727, 283329, 270287, 283346, 51280, 283374,
    214230, 283378, 20813, 20925, 263660, 167746, 263709, 20999, 7278, 275113, 283396, 41682,
    186476, 269156, 183172, 263794, 172542, 283423, 267435, 21325, 191982, 75555, 67859, 108589,
    283427, 88566, 281467, 75653, 283454, 283459, 283484, 41713, 283498, 283516, 235570, 183388,
    283521, 283538, 183424, 283557, 283574, 283588, 283604, 58557, 270514, 58614, 283622, 252117,
    154542, 21841, 283645, 283648, 283669, 173214, 283681, 124228, 155009, 110851, 210252, 283696,
    257201, 75930, 283725, 283734, 59280, 283757, 283772, 242590, 120383, 245786, 283777, 283800,
    283819, 283826, 228727, 283851, 283860, 283885, 283903, 257316, 228744, 283916, 283935,
    283944, 109124, 59508, 283962, 99517, 283977, 283985, 45695, 284000, 284016, 155646, 284034,
    284050, 59697, 276176, 76825, 238430, 284067, 284093, 269259, 240635, 59857, 284105, 33499,
    276272, 59993, 107714, 91426, 284120, 284143, 174563, 281438, 60598, 60612, 91503, 216194,
    281293, 284152, 204304, 284173, 284187, 187037, 189437, 77501, 265152, 265182, 24613, 284205,
    284211, 138227, 284226, 232653, 284241, 284267, 216445, 174779, 91859, 51916, 160181, 279999,
    121926, 284279, 281305, 257834, 238676, 284295, 284309, 255405, 265428, 92297, 277134, 284321,
    284341, 284356, 269423, 232795, 277157, 78243, 219895, 284374, 260526, 37312, 188072, 269482,
    284390, 279758, 25524, 78406, 265645, 33915, 33927, 243424, 141629, 284405, 284423, 61030,
    111162, 269493, 265692, 135203, 135230, 269821, 234732, 284432, 284458, 284475, 25748, 265870,
    269534, 146840, 284493, 284505, 220060, 100527, 284527, 284534, 284555, 175631, 284567,
    239529, 284579, 157714]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [93941, 38753, 67, 52559, 69627, 260651, 157772, 34501, 284598, 43625, 63118, 269596, 260675,
    100710, 205406, 64451, 94028, 423, 157782, 193319, 139296, 38885, 108278, 26829, 165, 78849,
    129726, 94304, 44611, 37563, 124470, 252731, 34700, 260758, 48230, 44638, 49275, 79043, 369,
    260774, 63138, 235664, 136622, 268041, 284616, 179245, 220330, 79247, 139039, 80370, 260977,
    107079, 150421, 27006, 68252, 27499, 27606, 148659, 28068, 1284, 111529, 107769, 43870, 35815,
    277837, 127389, 61639, 284624, 53441, 266455, 35983, 260853, 53908, 266513, 107055, 28325,
    35132, 35260, 108381, 48615, 95541, 260881, 1029, 136340, 70270, 115674, 11568, 260942,
    104365, 12196, 161517, 48901, 53897, 64929, 127406, 177933, 266560, 11652, 30689, 35889,
    95186, 279570, 35220, 49977, 266495, 125206, 797, 27751, 266861, 39527, 35232, 266468, 36029,
    1461, 129914, 52828, 3988, 152152, 142156, 161824, 199725, 35853, 3707, 261020, 28221, 44058,
    1153, 208844, 101634, 185747, 284640, 170638, 136627, 36157, 269637, 206291, 211690, 2072,
    81337, 101784, 127795, 242415, 261196, 136677, 83052, 71503, 255926, 73875, 16143, 147553,
    112856, 1523, 95654, 68541, 284670, 104111, 44111, 11079, 27955, 28440, 284672, 64961, 149121,
    268118, 61856, 97446, 178769, 261328, 284690, 270794, 177051, 284705, 14112, 54496, 54899,
    226584, 201227, 261395, 284720, 97647, 284749, 269691, 228234, 248258, 73266, 284757, 84478,
    261978, 82550, 83261, 284776, 212493, 180932, 138797, 97833, 188366, 241265, 73565, 82663,
    73667, 212067, 117717, 15365, 31406, 3233, 55169, 15513, 108446, 105119, 36649, 181510, 17248,
    15744, 132718, 4947, 96073, 62010, 262239, 17643, 261888, 223099, 62016, 200764, 284797,
    271424, 117336, 54052, 44601, 268234, 266579, 163817, 158046, 11836, 82812, 2368, 271551,
    81736, 130368, 136655, 3877, 266927, 266931, 200922, 284808, 81146, 12827, 158994, 54277,
    116221, 2718, 237051, 54449, 270755, 208941, 29852, 123629, 61916, 254928, 48356, 80834,
    143757, 284829, 36419, 40201, 140645, 153124, 136797, 284841, 180894, 143917, 97764, 82562,
    284863, 169988, 240579, 131851, 16696, 84626, 273089, 105536, 55059, 55081, 66567, 212528,
    218334, 67204, 284870, 113225, 153286, 206014, 66817, 83612, 261415, 206650, 68735, 15533,
    167208, 131014, 284892, 284909, 221413, 170507, 56056, 50271, 177428, 241408, 46681, 29184,
    270961, 113520, 96091, 3617, 284919, 179966, 273636, 159588, 31955, 212826, 262460, 284942,
    284955, 284972, 268723, 56546, 284976, 113756, 171607, 251046, 285005, 285021, 5852, 5885,
    69096, 6088, 262826, 274317, 65843, 285027, 86844, 285043, 201997, 230538, 285061, 267371,
    267928, 285084, 6727, 87715, 271142, 274794, 74604, 285090, 278297, 269107, 271169, 191932,
    41700, 264223, 264255, 161664, 285108, 264286, 228699, 33402, 8287, 285133, 285146, 285162,
    155315, 241602, 285170, 168062, 8610, 76534, 90353, 264493, 90556, 240872, 199098, 285187,
    271189, 269311, 285213, 121567, 166704, 184878, 9694, 232533, 265089, 279472, 285221, 285237,
    185109, 285255, 160244, 265320, 285279, 285286, 285308, 285327, 285330, 241994, 285348,
    277176, 156962, 270547, 285362, 162869, 25574, 285384, 285400, 25732, 106822, 265902, 271257,
    239183, 128438, 285421, 266171, 124373, 266228]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [93902, 26, 69611, 9966, 515, 195215, 233539, 285438, 69827, 180190, 240706, 208511, 103340,
    34367, 26782, 39622, 94248, 78938, 260745, 271374, 208715, 70292, 82629, 271391, 271402,
    39179, 30742, 62146, 261219, 211553, 74394, 223420, 236696, 285441, 285460, 43893, 49862,
    158233, 266638, 266550, 95430, 285483, 270775, 285498, 130429, 72838, 12833, 39950, 13805,
    271560, 285515, 67163, 243673, 228105, 151565, 72127, 83322, 143297, 73444, 40876, 223365,
    44283, 97876, 162264, 131406, 131507, 30582, 262287, 144869, 285532, 285539, 243204, 285563,
    285568, 285595, 160025, 276839, 271222, 265133, 66293, 136191]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [93909, 285609, 26687, 69827, 279559, 34367, 106976, 79157, 48894, 161234, 78916, 26812, 285628,
    157940, 108749, 128509, 169421, 69897, 272261, 78938, 10351, 285634, 104453, 285662, 114841,
    26794, 44754, 205599, 94263, 107181, 70176, 115681, 260745, 94840, 79302, 568, 39216, 39622,
    157972, 817, 70461, 69347, 285676, 27514, 66466, 96109, 79802, 70648, 150542, 210728, 62146,
    71182, 285692, 262322, 278058, 123725, 16631, 241253, 113290, 4694, 50192, 17718, 272330,
    53939, 100901, 199236, 136405, 169246, 150936, 285696, 285725, 272679, 35320, 13191, 49820,
    96624, 273002, 72244, 186406, 129198, 50703, 83316, 123411, 285743, 285747, 49192, 105088,
    143544, 108855, 56088, 131404, 74112, 190617, 190932, 285770, 285785, 56996, 285793, 187247,
    32818, 285816, 219383, 285831, 248777, 186267, 285853, 90443, 23354, 285856, 76807, 285881,
    23591, 91560, 174869, 285893, 285910, 285926, 285948, 246818, 66164, 138970, 285957, 93009,
    165820, 285977]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [93902, 69611, 285609, 9966, 69653, 34409, 195215, 279559, 79157, 515, 157940, 10351, 128509,
    272261, 48894, 44589, 46044, 285989, 285634, 104453, 27062, 285628, 286012, 286031, 106993,
    94263, 79302, 136275, 70292, 285676, 271374, 43916, 158233, 259568, 13805, 261217, 117589,
    123725, 196555, 73444, 40876, 241253, 82629, 285460, 124604, 136405, 101568, 95564, 95430,
    39179, 30742, 62146, 130429, 71182, 12833, 285692, 206391, 271560, 285515, 82085, 16402,
    167322, 49820, 151565, 52759, 17826, 186406, 196600, 83322, 223365, 123411, 97872, 153555,
    131404, 190617, 177545, 286043, 285532, 225101, 286054, 285831, 188920, 248777, 22911, 285853,
    99614, 156574, 184971, 265133, 149695, 66293, 26469, 136191]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26, 195215, 37533, 285438, 515, 233539, 69827, 34367, 26782, 10216, 94840, 49261, 272261,
    78938, 568, 69347, 78916, 260732, 1019, 180280, 103340, 27062, 94263, 286072, 208715, 260745,
    10732, 39622, 817, 70292, 271374, 100901, 43916, 199236, 101209, 169246, 150936, 157968,
    72838, 39950, 261219, 206588, 55766, 83480, 195890, 113290, 15547, 83659, 41305, 285441,
    272330, 260839, 101007, 266638, 151005, 95430, 112600, 139395, 266902, 110030, 71182, 164145,
    269673, 243673, 96624, 97872, 96912, 65140, 262083, 67029, 117740, 49192, 229595, 84932,
    98061, 82680, 105102, 262144, 108855, 69076, 198758, 56088, 261465, 153555, 85470, 131406,
    30582, 74080, 262287, 223693, 243204, 262780, 145197, 56996, 189381, 88318, 286088, 286099,
    32828, 286124, 160025, 99614, 285856, 270536, 271222, 265133, 286133, 285893, 246868, 286145,
    52252, 135266, 265842, 285957, 66293]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [49215, 157772, 10014, 48165, 26640, 26687, 279232, 260675, 195235, 106976, 161234, 78849,
    69983, 107769, 128486, 157940, 125534, 108722, 26794, 423, 252731, 69897, 43665, 42561, 79157,
    78904, 46044, 34573, 48507, 279567, 26812, 52590, 128505, 94840, 43625, 205599, 100675,
    114841, 63138, 10351, 272261, 260706, 27736, 157821, 129687, 284616, 235423, 95291, 43875,
    11362, 34588, 27514, 279265, 157903, 53626, 249953, 108821, 285662, 94263, 277837, 222493,
    272393, 193355, 42775, 235446, 53772, 11652, 27875, 249489, 70830, 286031, 157972, 44638,
    39206, 242116, 272322, 11683, 27949, 95346, 222245, 163068, 104347, 189118, 210783, 279570,
    107058, 35073, 279589, 163817, 63292, 136608, 268138, 277888, 169962, 66466, 139039, 53791,
    1586, 161517, 70705, 1518, 12328, 48901, 11497, 48615, 286175, 169246, 150936, 70648, 101305,
    166818, 222835, 209491, 38305, 286189, 168537, 169648, 242929, 73122, 284757, 53939, 129958,
    44601, 35071, 242852, 43916, 70866, 71093, 125773, 12020, 70618, 44787, 167010, 176001,
    129914, 269930, 178768, 286196, 13635, 13703, 2633, 71276, 168482, 112659, 198198, 205951,
    177051, 247988, 272478, 54899, 247745, 142237, 176061, 279894, 17805, 130491, 286216, 284720,
    130019, 72120, 250332, 278058, 159196, 143864, 137197, 16631, 96905, 278203, 175936, 272938,
    73775, 170961, 229728, 286231, 272971, 105839, 152992, 55563, 103503, 261020, 199236, 28325,
    142174, 150821, 1148, 49618, 2288, 205826, 271390, 205878, 1754, 280989, 158451, 71681, 2718,
    13805, 82085, 13045, 82135, 65002, 189340, 186925, 65310, 151493, 167322, 140131, 80834,
    254982, 63747, 143757, 72244, 272910, 29896, 212192, 40787, 16493, 233728, 82550, 50703,
    97833, 40225, 149201, 223401, 273416, 101462, 193775, 110164, 66565, 270195, 206629, 286253,
    286261, 285747, 15348, 273161, 31366, 50968, 126002, 113290, 4582, 65610, 49192, 110203,
    273184, 4758, 279934, 162316, 140912, 82701, 190225, 55989, 36668, 221112, 69067, 273518,
    36680, 159532, 261731, 66855, 152946, 286282, 152979, 233836, 229103, 117912, 18167, 273636,
    5128, 267219, 271424, 274794, 74620, 286295, 281114, 41679, 269171, 21178, 286307, 254396,
    286335, 278388, 281164, 286338, 286367, 281197, 281408, 279938, 286372, 219383, 76186, 286386,
    99334, 198038, 167945, 240084, 245869, 286401, 186267, 103966, 177770, 120797, 286430, 110991,
    23354, 210316, 286444, 76877, 286462, 286464, 278598, 23591, 286491, 285213, 42025, 276690,
    211362, 286511, 24411, 286519, 60745, 286541, 286559, 257758, 286565, 276890, 92031, 285279,
    280038, 134619, 286580, 285340, 238859, 227644, 219906, 78309, 286600, 148491, 281359, 285926,
    241874, 277259, 277301, 238968, 92843, 286617, 277354, 279000, 92967, 286624, 25882, 157445,
    277684, 277697, 102979, 286648, 286662, 61548, 157669]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [260651, 157757, 34501, 52559, 34367, 157782, 78916, 107181, 94304, 78938, 266451, 10354, 34700,
    150421, 165, 107079, 38885, 48230, 108278, 104365, 53908, 179245, 882, 11568, 369, 115674,
    82444, 267997, 169421, 53441, 39216, 28221, 108749, 42931, 52863, 44058, 136405, 44111, 11079,
    284624, 136977, 110065, 97647, 4694, 50215, 178417, 30689, 12196, 3707, 52889, 160813, 1461,
    95541, 28440, 107055, 266931, 261138, 101784, 96408, 35591, 67017, 164121, 82366, 209597,
    211916, 239654, 36419, 286685, 153124, 73266, 82562, 83261, 180932, 127325, 178295, 140410,
    286693, 241265, 212067, 15408, 236916, 69087, 16143, 96073, 29184, 194322, 62014, 278255,
    152088, 31955, 285090, 286713, 286721, 41700, 286736, 183263, 32818, 58334, 263914, 264223,
    225101, 89723, 128239, 23100, 264493, 286752, 169032, 269311, 9694, 286773, 270346, 279472,
    134232, 278755, 174869, 286794, 265628, 162877, 285400, 286809, 33950, 239183, 258306]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [14, 52541, 69691, 34367, 37533, 69653, 34501, 78799, 157757, 10216, 10194, 100769, 48466,
    52616, 247972, 11568, 43721, 27546, 37549, 78938, 10190, 94162, 10354, 272238, 39216, 107181,
    49261, 115674, 53441, 94494, 79722, 136405, 12165, 49989, 220168, 29922, 34669, 42931, 103168,
    30689, 112528, 28116, 160813, 107055, 286685, 15042, 96713, 82562, 151681, 285743, 115151,
    236916, 178234, 281485]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [14, 52541, 100628, 34367, 34501, 10216, 157782, 69653, 157757, 52559, 34624, 52616, 107181,
    43721, 45248, 179245, 11937, 169421, 42844, 34700, 247972, 115674, 48466, 10354, 39216,
    129524, 136405, 11836, 12165, 259568, 286817, 53441, 49373, 3707, 79722, 45238, 286837, 28116,
    160813, 161362, 266930, 249728, 101784, 209513, 180615, 164121, 131590, 286685, 17849, 153124,
    73266, 180932, 286850, 194322, 62014, 200764, 31955, 178234, 286721, 263914, 225101, 128239,
    23100, 267535, 121686]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [37533, 157757, 34367, 37549, 69653, 69689, 272238, 49261, 63168, 43721, 243473, 10216, 111553,
    266451, 10354, 42844, 78938, 94304, 107079, 48466, 34669, 247972, 11568, 10190, 267997, 39216,
    11937, 180302, 129697, 38885, 108278, 79420, 280329, 148659, 189511, 42931, 48193, 28116,
    12165, 97501, 71991, 29922, 241339, 103168, 115786, 268234, 68378, 96109, 44058, 28666,
    112528, 80388, 168479, 161528, 95541, 115958, 81271, 96408, 13999, 30934, 54535, 82366,
    272650, 286876, 242420, 239654, 72189, 206614, 131590, 17849, 15042, 96713, 159205, 82562,
    83261, 279638, 286693, 241265, 117710, 41079, 115151, 152683, 236916, 53175, 178159, 103842,
    194322, 62010, 131560, 278255, 152088, 178234, 20705, 41700, 167868, 32818, 159837, 259633,
    231899, 90151, 128239, 246031, 281485, 269311, 204202, 279472, 232668, 278755, 146537, 278911,
    33950, 277333, 175265, 93683]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [93902, 285609, 93909, 69627, 52559, 69653, 157772, 34409, 10014, 34501, 260675, 48507, 79157,
    205406, 129687, 107769, 279559, 52590, 108722, 157940, 26794, 193319, 128509, 78849, 44575,
    161234, 94304, 43625, 193355, 48230, 34700, 48466, 26829, 34750, 48894, 169421, 49269, 94263,
    44611, 10351, 286012, 139296, 157782, 165, 272261, 286883, 11202, 107079, 46044, 228018, 882,
    64451, 124470, 366, 70176, 49373, 136275, 79747, 285628, 157821, 39206, 27514, 127389, 284616,
    1029, 80474, 179245, 53441, 285634, 268041, 148659, 104453, 286031, 272381, 249953, 107055,
    100831, 44638, 220330, 43875, 369, 27499, 136405, 136622, 115674, 39324, 284624, 79043, 79302,
    44754, 48615, 49115, 111297, 285676, 94848, 30693, 48901, 108381, 95541, 63246, 139039, 43893,
    12198, 279589, 163817, 150821, 52889, 11497, 129914, 82444, 284749, 66466, 53964, 100976,
    44058, 124604, 70705, 63292, 158900, 266476, 11836, 49977, 266495, 286175, 70648, 261066,
    61856, 124637, 158994, 2633, 249728, 101784, 82135, 261217, 14112, 136677, 136977, 167322,
    279894, 227810, 17805, 206530, 169648, 143757, 278058, 284757, 82550, 97764, 138797, 196555,
    123411, 241253, 73667, 66565, 41278, 96073, 131404, 223099, 62016, 285460, 199725, 44603,
    35071, 3707, 261020, 199236, 161517, 279570, 70866, 70814, 1518, 1148, 125773, 62101, 104111,
    64929, 79802, 101644, 28440, 136627, 285725, 80993, 149121, 62135, 286898, 62146, 268118,
    286923, 286930, 127735, 266927, 39922, 261146, 284808, 206342, 175868, 200134, 286947, 285692,
    71276, 82085, 65310, 54449, 164121, 104919, 54496, 13191, 61916, 261395, 110065, 286216,
    284720, 49820, 13307, 63747, 161824, 71503, 273002, 131598, 36419, 17826, 286685, 272902,
    286973, 17849, 153124, 73266, 101961, 143826, 186406, 190351, 284841, 83111, 123725, 129198,
    83261, 137197, 42919, 286986, 223401, 101462, 105536, 278203, 285743, 110164, 131035, 279934,
    102211, 170488, 3384, 47004, 85791, 55989, 170507, 36647, 56056, 159532, 108855, 189930,
    17248, 14583, 43280, 66855, 69087, 241408, 178159, 16143, 286282, 85858, 29184, 153555,
    194322, 62014, 113524, 5075, 105839, 18167, 200674, 97198, 141063, 200764, 286992, 159588,
    152088, 31955, 271424, 206218, 287022, 287026, 18414, 123962, 18461, 190932, 86427, 251046,
    287055, 285007, 287069, 274794, 280862, 287081, 286721, 32929, 58334, 214482, 287088, 263914,
    287108, 287133, 220943, 287146, 192098, 286367, 285816, 234391, 225101, 247916, 99334, 248777,
    128239, 285853, 285170, 168062, 90443, 287158, 184971, 60745, 279474, 285255, 287177, 174869,
    285279, 122059, 285330, 287198, 48007, 25732, 185485, 138970, 265842, 285957, 93009, 37378,
    285421, 122903, 124373, 266228]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [93941, 260651, 67, 63124, 9966, 34718, 287204, 100710, 266451, 39527, 259568, 63118, 27606,
    11855, 117589, 27006, 168415, 28325, 49618, 35132, 284670, 11079, 150542, 177933, 3988, 12492,
    109749, 40201, 241265, 82629, 255926, 287226, 55081, 271374, 268228, 43916, 1284, 287246,
    35220, 101568, 35260, 127406, 80685, 12833, 13718, 261328, 13805, 284705, 14096, 82281, 13152,
    151480, 201227, 97647, 96624, 84478, 261978, 16696, 74420, 218334, 40482, 287248, 284797,
    152104, 287264, 177545, 286043, 285532, 285090, 287295, 286054, 155315, 287299, 264493, 91477,
    149695, 92027, 239183, 26469]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [14, 49215, 100628, 26640, 114841, 198428, 100675, 48165, 94840, 26687, 34588, 42561, 195235,
    10354, 125534, 26812, 287320, 150542, 259568, 104347, 157903, 70830, 169246, 255525, 52616,
    43665, 129524, 35831, 35930, 287246, 49618, 160813, 266930, 13703, 13718, 13805, 68442,
    209513, 212192, 16631, 162316, 40482, 285090, 281114, 286338, 281408, 287338, 286372, 198038,
    121686]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [100628, 63124, 9966, 34608, 34718, 114841, 52616, 26687, 128486, 198428, 287204, 100675, 94459,
    94832, 43665, 34588, 287320, 242133, 63118, 26812, 287358, 157903, 35831, 108759, 28367,
    287362, 259568, 279232, 168415, 39527, 284670, 11079, 11855, 150542, 269930, 255525, 12492,
    242929, 71458, 72120, 241265, 31504, 179596, 287248, 27006, 129524, 268228, 287246, 53874,
    101568, 35260, 70618, 160813, 44787, 961, 208211, 80685, 13718, 250647, 223171, 13805, 68442,
    14016, 14096, 82281, 151480, 163173, 143090, 97647, 109749, 287388, 104998, 96905, 82629,
    287226, 162316, 152660, 187631, 40482, 248614, 284797, 287264, 177545, 286043, 285532, 285090,
    286338, 287338, 286372, 198038, 22794, 287398, 91477, 286565, 234758, 26469]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [260651, 67, 26640, 10354, 266451, 34718, 114841, 26687, 195235, 125534, 100710, 466, 34588,
    94840, 100675, 11568, 63118, 26812, 27606, 157903, 169246, 259568, 210728, 568, 49618, 284670,
    127406, 11079, 150542, 269930, 72120, 16631, 241265, 255926, 43870, 272330, 129524, 268234,
    43916, 39527, 95346, 35260, 44787, 961, 177933, 80685, 35320, 13718, 54862, 14096, 54899,
    164205, 97647, 209597, 72244, 29896, 261978, 273089, 74420, 162316, 131108, 40482, 196791,
    285090, 253681, 281408, 286372, 264286, 264493, 134232, 286580, 241994, 66164, 287419, 287439,
    239183, 286648, 285977]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [26659, 67, 37533, 260651, 26687, 26640, 34367, 69983, 260675, 26794, 78849, 52590, 267997,
    94304, 107771, 124470, 26812, 94840, 10216, 195235, 252731, 38885, 49261, 37567, 78938,
    157940, 423, 114841, 129726, 78916, 94263, 108278, 266455, 114958, 272261, 27606, 27499,
    268033, 63138, 235664, 287442, 109420, 42931, 568, 235446, 53626, 94732, 35073, 136622,
    107079, 43875, 139039, 11362, 260710, 42775, 39216, 272393, 39622, 104453, 817, 260853, 27973,
    1019, 136340, 180237, 179245, 279292, 42662, 11907, 104365, 100901, 127406, 169246, 158162,
    222245, 235430, 53772, 210728, 272330, 43916, 95346, 161517, 49618, 52889, 95541, 49979,
    44787, 11652, 254338, 260870, 279589, 44058, 129914, 157972, 49496, 68567, 266861, 34863,
    28221, 260903, 268138, 27751, 266684, 206291, 152152, 53939, 12196, 107058, 136438, 150936,
    136627, 272541, 130101, 261066, 12689, 142909, 268118, 36157, 269637, 35320, 54822, 124637,
    159196, 50703, 188366, 15348, 108446, 55989, 181510, 261731, 261888, 17718, 55563, 278255,
    152079, 178417, 260839, 268234, 53791, 199236, 28325, 96109, 68541, 104111, 176001, 69220,
    243338, 195388, 30773, 112600, 130368, 142860, 116690, 178769, 261138, 2710, 166818, 101784,
    30942, 38305, 164145, 54899, 107366, 29852, 164207, 97647, 54577, 209597, 228234, 17849,
    180894, 261967, 273043, 226895, 55766, 127325, 236661, 74420, 226681, 74454, 255915, 273416,
    241253, 241265, 137278, 278203, 55069, 66565, 144001, 15367, 261415, 105641, 229595, 15533,
    73875, 262135, 105088, 279934, 286231, 181103, 218120, 287469, 98161, 56079, 55287, 53175,
    56088, 4947, 17600, 74080, 228116, 271424, 278257, 44601, 95186, 163817, 123190, 68397,
    149121, 3799, 54815, 54202, 81787, 266931, 280888, 72838, 158451, 81271, 54862, 163843, 82020,
    40008, 247988, 277937, 201073, 186925, 82262, 248005, 82366, 167110, 80834, 211916, 36419,
    268593, 72244, 278058, 131658, 229679, 170285, 152316, 82562, 83261, 137197, 16631, 240579,
    83316, 226641, 273089, 40270, 179491, 270195, 67204, 4369, 270943, 43228, 113290, 49192,
    167208, 186025, 4758, 17089, 250522, 255834, 273221, 36668, 236916, 144251, 198758, 261775,
    261457, 132718, 96073, 55532, 62010, 262242, 141061, 200764, 159588, 152088, 74112, 74235,
    273723, 273752, 195736, 212826, 212838, 273816, 287486, 268717, 171390, 212952, 268723, 86079,
    270236, 18400, 86208, 113756, 195504, 144860, 213077, 118408, 287492, 5852, 18859, 287518,
    285770, 145197, 287530, 268944, 221658, 86568, 6088, 86625, 287537, 287567, 65843, 106105,
    274347, 213499, 145448, 171763, 270266, 251428, 271063, 237814, 118806, 210058, 182796,
    287581, 87715, 188119, 74659, 214109, 20687, 278297, 269171, 263810, 32818, 32929, 269197,
    263914, 192031, 269209, 202831, 278410, 253681, 275417, 264223, 286372, 279455, 33400, 275869,
    90151, 8409, 128239, 120742, 287586, 160025, 90353, 287610, 99614, 264493, 287619, 110991,
    246031, 287643, 37184, 278598, 269311, 204202, 121567, 42025, 166704, 9645, 232448, 287650,
    91562, 225716, 279472, 265191, 134232, 278755, 287177, 265320, 286580, 287677, 238762, 285340,
    265526, 228914, 269453, 25308, 278916, 92663, 25574, 246818, 92810, 246868, 66164, 160562,
    128438, 277684, 26324, 266171, 78615, 285977]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [26, 52559, 38753, 69627, 63977, 34501, 515, 285438, 43625, 26863, 69689, 68252, 95100, 64470,
    369, 233539, 136220, 139296, 94917, 27858, 165, 26829, 241177, 260745, 260732, 79247, 35815,
    27589, 196415, 157903, 26782, 61639, 11202, 70292, 270393, 26978, 34700, 882, 52828, 115681,
    148659, 53897, 70270, 53441, 35853, 279570, 44111, 53908, 104473, 266560, 170638, 71182,
    211690, 31008, 142156, 15547, 54052, 35220, 35983, 35132, 80370, 151005, 80401, 177933, 45997,
    81766, 61856, 266927, 54972, 161824, 83480, 144036, 31406, 68735, 118100, 243175, 67047,
    221413, 36649, 15744, 17643, 285441, 284797, 11130, 3707, 266579, 70866, 39137, 1461, 12039,
    208844, 260881, 185747, 95430, 28440, 196038, 64961, 82812, 40645, 139395, 136655, 110030,
    36194, 200979, 284690, 255522, 211547, 81337, 65328, 284720, 180932, 241066, 138797, 96912,
    65140, 159336, 117717, 55094, 270421, 206650, 131014, 83659, 82680, 284892, 284909, 108855,
    85798, 254998, 177428, 66855, 69076, 241408, 266839, 223099, 261491, 131560, 287689, 171607,
    243204, 5819, 262780, 255041, 262791, 262826, 262845, 86844, 267371, 269139, 41700, 58334,
    287709, 264227, 161664, 228699, 159967, 287717, 76534, 270536, 287743, 285279, 227595, 285327,
    241994, 286145, 52252, 135266, 176913, 266228]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [49215, 37549, 93959, 279234, 272238, 108722, 42561, 205599, 10146, 34573, 69689, 106976, 79157,
    241177, 161234, 279567, 196415, 64466, 27589, 78904, 160767, 108821, 64520, 193355, 196038,
    10190, 129687, 26978, 44611, 68252, 222493, 157903, 129697, 43625, 277837, 39206, 27514,
    279265, 127389, 12281, 279570, 70648, 104473, 95291, 11683, 28666, 269930, 169962, 157821,
    39268, 242116, 66466, 2288, 80401, 167010, 101305, 209491, 54170, 279894, 54972, 241339,
    144102, 31887, 54052, 129958, 115786, 70910, 242852, 1586, 142174, 70814, 71093, 125773,
    80388, 48615, 12039, 1754, 3914, 45321, 28792, 97501, 211690, 205951, 279608, 13045, 71895,
    71991, 272650, 277888, 142237, 272850, 284720, 222655, 151536, 72120, 72189, 50613, 143757,
    29896, 16493, 284757, 96713, 29922, 143864, 82550, 244033, 153210, 126219, 82663, 117710,
    144036, 206629, 273105, 285747, 239900, 273161, 4582, 110203, 170961, 284892, 221112, 273518,
    159532, 31611, 66855, 194322, 233836, 116591, 131560, 152099, 274794, 287749, 87795, 287769,
    259633, 278455, 159967, 245869, 90562, 280015, 285255, 287787, 285279, 280038, 227595, 227644,
    219906, 277259, 52252, 100219, 277454, 93097, 102979, 157669]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [52559, 69627, 157772, 285628, 34501, 129687, 108722, 279559, 79043, 68252, 108749, 205599,
    129697, 43625, 42561, 165, 26863, 69897, 260745, 79157, 10351, 260758, 53441, 79247, 284616,
    286883, 106976, 94028, 44611, 44638, 369, 220330, 157903, 34700, 139296, 127389, 61639,
    112250, 11202, 882, 108821, 285662, 270393, 43870, 69347, 70176, 279570, 70270, 161234, 30689,
    53908, 285696, 52828, 284624, 148659, 66466, 53964, 35853, 150821, 28440, 199537, 196038,
    115681, 142156, 169962, 39206, 48615, 39645, 208844, 79802, 44111, 11079, 286175, 185747,
    70648, 177933, 140607, 61856, 209491, 279894, 116810, 82550, 97764, 97833, 82663, 50968,
    36649, 221112, 66855, 147553, 222493, 27514, 54052, 35889, 242852, 3707, 70866, 1148, 125773,
    62101, 80370, 95654, 36019, 1461, 101644, 1754, 284640, 269930, 80685, 81766, 198198, 211690,
    270794, 287800, 13191, 284720, 284749, 151572, 161824, 239654, 50613, 143757, 29896, 262322,
    284757, 186406, 29922, 180932, 138797, 73565, 105536, 285747, 68735, 212349, 284892, 284909,
    221413, 170507, 159532, 108855, 50271, 286282, 29184, 194322, 113524, 223099, 153046, 31955,
    273883, 262507, 287816, 123962, 196791, 177544, 171700, 262826, 56996, 285043, 287835, 114110,
    267371, 287849, 194683, 6815, 274794, 74604, 87795, 285090, 281114, 41700, 58334, 168062,
    287863, 76807, 23591, 270346, 285255, 285279, 241994, 227644, 287887, 277259, 287419, 176913,
    165820, 277697, 266228]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [38753, 37549, 63981, 285628, 127251, 268016, 10111, 515, 26782, 226454, 129697, 26978, 42561,
    69689, 64520, 94002, 233539, 64470, 26863, 43725, 95100, 106993, 160767, 260732, 34573, 27858,
    10190, 106976, 369, 94917, 241177, 150303, 42786, 220330, 103263, 157903, 127389, 150758,
    196038, 108821, 68357, 27514, 128613, 35220, 269956, 222449, 12281, 35096, 151005, 80401,
    11290, 260977, 104473, 108883, 136356, 269930, 111832, 129958, 35853, 11683, 80370, 260881,
    70648, 11175, 45997, 269947, 229320, 269989, 81766, 268573, 31008, 12566, 110203, 29078,
    152099, 95503, 11027, 95654, 1461, 39645, 12039, 28132, 1754, 53910, 46132, 101253, 272445,
    149145, 198658, 272607, 126056, 279608, 54170, 96545, 222655, 151572, 36376, 153210, 144036,
    239900, 118108, 221413, 15745, 17643, 181225, 168966, 53964, 11130, 70910, 242852, 115714,
    95430, 46068, 272527, 196471, 40645, 104787, 82849, 281652, 185893, 28792, 205951, 2115,
    46361, 67017, 113098, 71991, 140153, 65328, 151536, 243673, 273317, 287898, 223332, 16493,
    176076, 96713, 29922, 268661, 65140, 270189, 166303, 73564, 159336, 117717, 65186, 273105,
    105694, 243175, 55215, 3505, 85798, 15742, 69076, 273636, 131560, 287913, 262507, 262529,
    287926, 273915, 137809, 223748, 171607, 262845, 285043, 262956, 224206, 221769, 274794, 74604,
    263603, 98941, 269139, 58334, 270315, 275401, 75880, 159967, 120701, 76534, 276171, 156015,
    287941, 216188, 265080, 270346, 43495, 277259, 52252, 279000, 135266, 100219, 277454, 176913]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [267825, 52540, 26659, 166775, 63069, 26640, 48462, 127251, 94416, 63118, 10111, 52567, 27062,
    127368, 94304, 108336, 233539, 27048, 268011, 26782, 104071, 38804, 197, 78904, 268016, 27122,
    94089, 48225, 66350, 142051, 272006, 34769, 69793, 64466, 69944, 150303, 387, 64520, 26935,
    193318, 10190, 43725, 49261, 94387, 27284, 125510, 111553, 161249, 199225, 28458, 260782,
    217510, 27391, 104265, 95100, 260758, 45363, 10897, 287956, 193450, 260801, 169475, 277842,
    37685, 104361, 28044, 94781, 277865, 115625, 129154, 281599, 125581, 243131, 64077, 79891,
    11791, 287974, 1096, 163817, 35096, 266502, 142777, 104373, 107126, 287997, 210908, 268048,
    111832, 63716, 79747, 11957, 288009, 27765, 49900, 11290, 220395, 260979, 43795, 221998,
    70348, 54003, 11901, 288030, 272354, 268095, 195819, 107077, 46058, 46068, 129799, 258389,
    27849, 80107, 268106, 28221, 70840, 2288, 151005, 27751, 100901, 1773, 1461, 44025, 2272,
    199236, 34863, 95186, 147217, 70814, 288036, 95430, 44058, 52889, 158117, 269919, 266551,
    28132, 161369, 80085, 11130, 28528, 63292, 68527, 150758, 71086, 11094, 49595, 260870, 163887,
    28406, 150624, 227844, 127406, 12081, 112376, 68503, 95383, 1684, 176005, 268138, 11027,
    80401, 266494, 64944, 288050, 247109, 13550, 229404, 36157, 55689, 211726, 250158, 272801,
    140153, 14215, 266770, 164468, 268189, 111855, 11052, 220458, 126964, 288078, 250175, 288094,
    142205, 28752, 127057, 222727, 12731, 229386, 198658, 180457, 50428, 81242, 288107, 223176,
    211097, 2115, 2222, 175873, 103357, 239801, 95835, 4075, 14928, 28992, 136490, 96545, 29833,
    130507, 282661, 170048, 136847, 56367, 218052, 278019, 288121, 66622, 271659, 288128, 166459,
    227826, 69220, 130100, 200047, 127054, 95697, 195388, 136556, 288152, 272716, 29474, 248909,
    112351, 108899, 261146, 195652, 243973, 28792, 151419, 14777, 116225, 2698, 74295, 255522,
    288160, 50041, 28890, 209088, 205947, 209126, 14865, 44841, 200238, 277937, 288176, 226800,
    261374, 236180, 50111, 201187, 158184, 109730, 241129, 272657, 261395, 272871, 243673, 229367,
    270101, 12566, 110083, 180644, 151614, 273328, 171149, 261978, 74370, 84596, 218289, 105448,
    46448, 131879, 40256, 233767, 149200, 279638, 288196, 222942, 261624, 268367, 66550, 270189,
    223030, 153277, 181440, 117710, 117725, 65177, 72526, 255766, 4397, 273142, 239900, 161610,
    288210, 197657, 65584, 113361, 126293, 170986, 206041, 4771, 209292, 144142, 218068, 176180,
    46561, 151890, 162013, 152683, 273213, 167576, 212616, 288236, 200581, 15742, 85182, 132409,
    54673, 271569, 271593, 102274, 171056, 30348, 41253, 288242, 288259, 82763, 212696, 187548,
    3894, 250222, 3939, 166809, 197277, 211547, 13085, 201067, 52992, 54442, 50528, 101849,
    288278, 201227, 125240, 228105, 206584, 223660, 195393, 40201, 15086, 268338, 72346, 127856,
    97725, 163440, 153180, 152295, 282455, 85655, 83261, 17906, 262012, 270148, 129358, 288302,
    130777, 112793, 74454, 97904, 181397, 222967, 179507, 212017, 17996, 137278, 218304, 262126,
    158751, 137309, 65532, 288310, 237139, 241371, 53122, 17000, 288332, 105694, 243959, 118108,
    243175, 268438, 131015, 178350, 273482, 142416, 212760, 267115, 85006, 152748, 282242, 229821,
    56077, 15772, 30288, 56088, 17275, 51089, 97021, 179413, 262220, 152933, 84001, 273588,
    288349, 212095, 144471, 149342, 256034, 151404, 14796, 272116, 199849, 95788, 151208, 54423,
    112458, 168507, 272625, 270113, 116853, 220542, 140667, 124730, 279347, 143289, 278172,
    149222]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [159336, 4369, 190192, 49192, 288361, 82701, 4912, 241415, 46652, 273602, 206829, 149411, 41359,
    262460, 288375, 288393, 218609, 273869, 288402, 262529, 132934, 270236, 18389, 268749, 288424,
    262548, 288442, 195499, 132993, 288457, 288476, 268834, 147991, 288495, 118394, 129377,
    239958, 288501, 118425, 288513, 127140, 288538, 105876, 288555, 270251, 223846, 18859, 288570,
    288581, 6011, 145319, 288595, 86641, 262826, 86661, 247355, 288612, 244770, 249086, 213408,
    262911, 288634, 6321, 141232, 262956, 6353, 262976, 268984, 288648, 288659, 270628, 244862,
    288680, 288699, 177607, 196863, 87036, 288705, 6603, 237684, 270661, 267349, 270673, 269068,
    254042, 288733, 271753, 288740, 57300, 47313, 288765, 263180, 259813, 288777, 288799, 237776,
    288807, 288824, 288844, 224099, 98812, 149623, 288853, 271790, 209983, 126550, 288875, 118742,
    148282, 153697, 74718, 263603, 288887, 224367, 43398, 288900, 20813, 167734, 274954, 288914,
    288934, 258714, 7021, 288950, 99023, 288960, 288981, 224693, 289001, 289018, 289027, 224764,
    289053, 289064, 289083, 183353, 275282, 289099, 154467, 269209, 270313, 289119, 289132, 21841,
    275378, 88939, 289138, 267491, 270700, 67968, 33072, 289155, 289171, 88991, 289193, 231674,
    289202, 289231, 281759, 289245, 210192, 282156, 289256, 41814, 250000, 183658, 165149, 281761,
    289264, 215347, 99452, 264338, 283935, 289292, 166920, 114560, 289297, 184207, 23226, 215537,
    289324, 289342, 192640, 287619, 246031, 242633, 289359, 240884, 289364, 289383, 240156,
    284067, 192768, 289407, 289414, 289432, 289446, 47651, 289456, 59762, 241783, 207536, 289474,
    207566, 289502, 289507, 156024, 289520, 270331, 47677, 289539, 23677, 90736, 281869, 289555,
    257485, 178888, 282277, 222213, 289569, 289584, 264668, 9388, 68042, 281872, 215849, 264770,
    9466, 260442, 160083, 276487, 184595, 289614, 289618, 204017, 204036, 121267, 216040, 289634,
    156306, 121377, 156407, 289650, 289667, 278694, 246381, 289692, 289697, 134071, 276853, 24697,
    232653, 91831, 289718, 289739, 221340, 91859, 24833, 100132, 121926, 51925, 284279, 281995,
    276984, 280253, 238676, 284309, 257879, 284321, 216718, 289753, 92335, 289769, 249475, 269423,
    225984, 238785, 280673, 265490, 265516, 269431, 289791, 249702, 265568, 248528, 25482, 138333,
    289806, 78420, 135106, 78481, 204640, 269795, 135266, 25652, 100251, 138425, 277385, 289813,
    239080, 289838, 277411, 289851, 162936, 265811, 279808, 188090, 100264, 269540, 289864,
    108224, 289878, 157310, 253513, 289899, 289905, 122464, 266013, 122601, 204804, 135773,
    135819, 289934, 210589, 226255]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [43543, 67, 38753, 195213, 34393, 34501, 48174, 260651, 10020, 199383, 124, 111822, 39073,
    45716, 94252, 199425, 180190, 68277, 101048, 35177, 10462, 266455, 247944, 103071, 269859,
    208151, 260732, 208482, 43697, 63977, 94036, 241177, 49294, 43736, 150276, 38944, 260745,
    27297, 10335, 136372, 94832, 27858, 95356, 103263, 103370, 11933, 193412, 45901, 35232, 54029,
    261007, 70277, 161355, 103104, 126942, 568, 94917, 115597, 95670, 40550, 53707, 69691, 109248,
    205605, 186579, 39023, 270565, 289938, 27315, 38885, 260839, 12198, 39549, 266531, 289965,
    3699, 128711, 11167, 129973, 158046, 1454, 12039, 289979, 11558, 129458, 289992, 290000,
    136356, 10627, 272081, 104540, 48603, 290023, 63711, 53908, 107891, 11202, 37830, 112285,
    101209, 107974, 61792, 169216, 80419, 272163, 42968, 64031, 100953, 158376, 260951, 39841,
    1610, 80370, 37973, 163775, 112174, 46166, 130450, 43118, 116442, 147246, 104736, 123169,
    96115, 1823, 268472, 39630, 151055, 260889, 260911, 64718, 196471, 267855, 149121, 261089,
    269660, 35501, 39950, 52945, 186392, 159067, 81306, 253626, 151493, 31008, 101911, 261588,
    55217, 290038, 290049, 226963, 64765, 45229, 80538, 95477, 53791, 68372, 96109, 115868, 49921,
    149028, 61826, 236420, 206291, 193538, 139395, 250626, 243587, 271560, 43049, 261346, 198512,
    40067, 269673, 40767, 268573, 39762, 266761, 81505, 130074, 272098, 161937, 278049, 280465,
    53029, 273359, 229679, 176076, 290075, 222906, 130751, 159272, 40847, 286986, 48639, 249768,
    96912, 222983, 229084, 74488, 73520, 290082, 270194, 15348, 3221, 249532, 108061, 113387,
    102211, 270588, 144163, 270597, 261431, 83830, 233794, 290099, 137525, 152894, 178210, 132446,
    261817, 226703, 252928, 267165, 228404, 55473, 261054, 63691, 35132, 198630, 205873, 158153,
    150936, 260167, 96173, 268498, 209002, 148733, 196510, 142850, 271489, 266959, 229635, 290121,
    96400, 180615, 290143, 82169, 62256, 290152, 208906, 229480, 115997, 164145, 65328, 151536,
    261295, 290174, 254982, 243298, 127810, 84411, 168433, 108997, 262322, 290188, 262336, 273043,
    278113, 112761, 164538, 137174, 116909, 143350, 56320, 40876, 15215, 140395, 130799, 170838,
    116945, 176167, 140767, 41009, 44315, 54621, 229506, 153286, 105028, 290201, 261415, 132094,
    41151, 268420, 55215, 250522, 221413, 233928, 29085, 51070, 290212, 244275, 18075, 177428,
    53164, 198758, 290234, 290253, 131258, 55392, 205785, 261829, 171247, 271678, 206142, 31823,
    261887, 290257, 290274, 290291, 48712, 41369, 290318, 268786, 190844, 237282, 223693, 290325,
    290340, 262722, 290352, 105929, 267914, 290375, 19096, 290385, 256318, 290415, 290417, 267969,
    274367, 32200, 263018, 19578, 290447, 271713, 271732, 118693, 32366, 224346, 263555, 290460,
    219151, 263624, 228540, 163292, 41648, 153985, 251624, 179672, 269197, 21800, 290465, 290490,
    254855, 154695, 264051, 264076, 207484, 290511, 290514, 119997, 278519, 269229, 242268,
    276100, 90530, 271919, 271922, 281894, 60145, 290543, 290553, 276552, 156294, 60304, 290562,
    264861, 227549, 162806, 219610, 77640, 290576, 290605, 24798, 290612, 290637, 219770, 235110,
    290645, 290663, 134695, 25127, 228912, 33825, 271943, 146608, 92632, 290682, 135288, 290694,
    290710, 290727, 290748, 138973, 290752, 139766, 266025, 290775, 204927, 290788]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [69612, 26584, 93897, 160684, 106993, 52557, 260657, 94236, 37633, 94028, 107232, 27085, 11470,
    37533, 63164, 261012, 205402, 10216, 49275, 125548, 94873, 255606, 16507, 53981, 272184,
    104153, 290800, 270868, 2589, 49795, 176094, 290826, 29972, 98250, 290847, 195828, 39380,
    53804, 162043, 42875, 103380, 290857, 107295, 81672, 271525, 206457, 252857, 270794, 241231,
    290867, 261196, 13128, 272653, 267055, 163371, 81467, 233866, 43145, 44246, 180894, 290895,
    290904, 228259, 290918, 109921, 226952, 228301, 15984, 290937, 290957, 262490, 132914, 290971,
    230903, 271844, 264015, 275449, 60233, 121218, 254301, 267593]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26599, 34315, 37549, 37633, 27013, 37533, 10194, 94263, 129676, 112080, 260710, 61586, 38830,
    226454, 287, 66383, 94067, 27191, 128599, 10216, 49297, 95308, 11175, 142784, 53435, 139828,
    290976, 69821, 79157, 26735, 94494, 48483, 49275, 63146, 27606, 42696, 10862, 261012, 158166,
    108771, 108291, 104193, 290994, 49448, 103288, 35030, 104111, 158416, 45996, 149898, 290800,
    187694, 226828, 194117, 248277, 270175, 212528, 212072, 260308, 160994, 168664, 273576, 37752,
    70700, 268234, 46699, 74278, 44785, 199735, 211486, 190005, 46303, 268314, 243762, 136574,
    161957, 291021, 131713, 290904, 140716, 279389, 50772, 250454, 40312, 65210, 291033, 152522,
    67282, 268698, 3521, 175854, 15986, 123978, 148039, 19270, 256427, 291048, 291061, 47397,
    291075, 291099, 228645, 194789, 88725, 45675, 291106, 291125, 7928, 224920, 276380, 291139,
    106609, 291162, 134587, 148475, 291183, 270548, 291194, 25666, 25708, 291208, 291227, 291240,
    291259, 282094]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [26584, 52557, 34367, 94236, 106993, 260657, 37633, 37533, 63164, 78938, 63146, 45791, 128599,
    10216, 27606, 104193, 260710, 129726, 27973, 208778, 11470, 266340, 79157, 140058, 94873,
    49275, 266414, 261012, 108771, 255606, 125548, 70700, 268234, 74278, 49979, 199735, 115714,
    158162, 2589, 261196, 13128, 136718, 73290, 16596, 261641, 189369, 168664, 262160, 290847,
    55415, 37752, 195828, 101567, 53804, 260853, 63213, 64961, 266868, 116106, 266931, 97596,
    226828, 243762, 163371, 269691, 105377, 73266, 143190, 44242, 147766, 67204, 65210, 291033,
    147490, 67292, 31466, 177283, 186025, 170966, 268698, 85038, 181127, 109921, 226952, 97038,
    15984, 132592, 261455, 137581, 262490, 268723, 267287, 19270, 263054, 263071, 269072, 230903,
    162570, 291106, 271844, 264015, 276380, 259494, 257517, 33568, 291278, 291291, 148475, 134880,
    207842, 265692, 291306, 135247, 291227, 267591]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [69612, 93897, 34315, 160684, 93959, 48811, 52557, 27013, 94263, 106993, 226454, 49297, 66383,
    128599, 129676, 38879, 125534, 129735, 95308, 11175, 266340, 38830, 69918, 180257, 515, 79157,
    42696, 53553, 255606, 125548, 290994, 162043, 115712, 291314, 2591, 241231, 194117, 16507,
    180894, 151657, 290918, 270175, 237127, 98250, 70754, 195828, 46699, 158110, 1644, 104153,
    107295, 290800, 270868, 193664, 179335, 206457, 270794, 187694, 291333, 290867, 226828, 14149,
    267055, 136574, 291352, 131713, 44242, 290891, 290904, 291370, 50772, 254704, 15984, 137581,
    132914, 291381, 291399, 148039, 269072, 291075, 291099, 88061, 228645, 154218, 291412, 264015,
    257065, 291436, 216029, 291453, 254301, 291463, 267593]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [49213, 48174, 43564, 157767, 78770, 37549, 49506, 39073, 42561, 10194, 112080, 269859, 34461,
    69689, 226454, 100788, 46044, 139828, 63964, 68277, 241177, 27191, 139343, 195235, 94263,
    103098, 125534, 160767, 27021, 64489, 208656, 61586, 66379, 63146, 199383, 69821, 235265,
    53435, 94832, 49297, 128599, 78912, 281578, 68991, 10245, 103370, 272381, 108821, 269885,
    53772, 272238, 222449, 49359, 49448, 150052, 291475, 95291, 142784, 79157, 104347, 186579,
    11023, 42521, 34868, 79925, 11362, 37830, 281601, 34819, 1148, 158166, 180257, 38944, 39206,
    37744, 242116, 136608, 140321, 38127, 42786, 103145, 291500, 272393, 281565, 169216, 42728,
    95356, 63691, 198158, 1831, 272336, 63315, 129332, 116418, 70700, 268234, 35030, 254493,
    129973, 290023, 291515, 123210, 79619, 96140, 63711, 68541, 280384, 54029, 158416, 13635,
    189185, 170173, 197600, 163627, 96524, 140162, 46419, 82459, 221199, 222983, 53937, 64668,
    158003, 158376, 30712, 101062, 95239, 101087, 112544, 53745, 272422, 95524, 44785, 115714,
    158155, 49496, 2678, 46348, 28909, 43049, 50052, 2832, 291521, 2190, 291541, 291563, 40066,
    38305, 164134, 272650, 233710, 39762, 96589, 13295, 116761, 291578, 280084, 291599, 151583,
    161937, 277875, 17849, 233739, 111647, 248277, 84650, 4270, 212072, 291605, 55154, 84931,
    166061, 256110, 164680, 126309, 291630, 117185, 212117, 53980, 80504, 266580, 1410, 1120,
    108807, 70830, 101584, 193872, 39630, 74278, 12039, 150925, 81215, 13740, 12862, 179335,
    101319, 291637, 12888, 96408, 241231, 270899, 236545, 109727, 110049, 65328, 48356, 291352,
    54577, 71499, 108999, 193702, 31133, 223348, 131674, 282531, 143851, 290075, 291651, 279389,
    249772, 96898, 17953, 166303, 250454, 140767, 116978, 73708, 16858, 144001, 194197, 273452,
    140446, 239882, 147482, 273161, 66846, 291667, 41079, 73791, 31410, 268388, 17040, 73870,
    209257, 233778, 168664, 268698, 280148, 31544, 131120, 291684, 291706, 69067, 162327, 181510,
    3521, 15745, 229831, 144255, 17322, 190525, 233804, 131258, 132505, 140989, 103812, 14657,
    55446, 291712, 132684, 274817, 291728, 291747, 178020, 263667, 291773, 47397, 291776, 291798,
    274996, 88164, 154139, 291808, 199016, 194789, 278388, 88725, 291833, 67964, 291842, 291870,
    275327, 291886, 7928, 291895, 229189, 291913, 214781, 290511, 59024, 275643, 275648, 160004,
    238281, 281794, 276100, 291933, 281839, 210322, 291936, 281854, 278598, 99693, 174205, 291954,
    291980, 276449, 269341, 291990, 280208, 278704, 246487, 174745, 91774, 290590, 292006, 100148,
    24937, 290637, 292029, 277112, 292039, 219820, 292063, 292077, 292084, 292110, 292121, 292135,
    277284, 252598, 282037, 277403, 265766, 25717, 233100, 291208, 62881, 149782, 146789, 135607,
    292148, 122590, 292170, 242081, 226198, 277619, 282103]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [34501, 63135, 260651, 195213, 37533, 101048, 260710, 26735, 208482, 10216, 38881, 94448, 49294,
    161355, 208151, 70277, 150276, 266455, 247944, 10627, 12198, 129458, 11923, 928, 10321,
    289992, 95904, 26863, 94067, 27315, 10862, 1823, 129697, 287, 64765, 95477, 46699, 268472,
    1185, 289938, 268573, 170723, 226851, 151781, 260308, 212415, 80538, 260951, 128711, 38111,
    28107, 272163, 260889, 53910, 289965, 292187, 116187, 81253, 2710, 253626, 164145, 261232,
    108020, 40719, 272846, 136508, 278049, 229679, 212248, 96759, 50677, 226895, 222906, 40847,
    56320, 96912, 170838, 116945, 152479, 147773, 4438, 164658, 278209, 177446, 290253, 226695,
    290049, 30368, 228404, 206142, 263555, 292194, 292221, 275097, 269197, 7770, 292226, 192231,
    207484, 292247, 215487, 242268, 269292, 195032, 276380, 9281, 292270, 281894, 216031, 227549,
    121832, 134587, 278817, 259002, 270360, 228912, 33825, 217004, 234791, 290710, 290735, 109154,
    292272]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [12, 48131, 107769, 37533, 34367, 93959, 260651, 34381, 63135, 78938, 106976, 69328, 10067,
    115402, 175782, 129458, 27211, 189496, 26687, 10216, 38796, 43788, 94448, 34588, 10862, 26735,
    45791, 289992, 27315, 70176, 35831, 46119, 46699, 161528, 111418, 139440, 129697, 68239,
    272290, 38111, 28666, 61778, 272163, 289965, 291021, 84611, 56320, 255915, 279648, 152479,
    4438, 14525, 212660, 231455]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [34367, 63135, 37533, 26687, 93959, 107771, 34588, 45791, 157794, 27211, 78938, 280291, 38881,
    79059, 93998, 94448, 10216, 208482, 70277, 69328, 68239, 175782, 129458, 38796, 26863, 10862,
    94739, 126956, 42931, 266455, 247944, 64590, 52747, 115597, 11349, 129697, 272287, 46119,
    28666, 13999, 31061, 280105, 139440, 272290, 79722, 128711, 168452, 28349, 61778, 28116,
    268472, 95656, 104111, 28424, 150936, 292292, 97501, 2710, 266981, 95860, 282118, 108020,
    292319, 14180, 72120, 136508, 109758, 272501, 103788, 229679, 193716, 96759, 40847, 56320,
    198695, 255915, 279648, 292324, 278203, 250469, 85693, 4438, 137417, 14525, 55989, 17302,
    278209, 177446, 212660, 17484, 30368, 228404, 283297, 248413, 292221, 255193, 269197, 231455,
    292344, 292367, 276303, 23650, 276380, 281894, 276655, 281947, 278817, 238734, 228912, 92607,
    277275, 217004, 279025, 100385]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 48131, 157734, 37533, 260651, 78938, 101048, 93959, 63135, 195213, 78834, 115402, 26735,
    27211, 94546, 94739, 11923, 94067, 93998, 49294, 175782, 289992, 69328, 94448, 10862, 46119,
    261054, 46699, 127414, 291314, 292371, 27315, 161407, 268208, 38111, 28666, 70971, 161528,
    64916, 260889, 292187, 71209, 54277, 292386, 253626, 164144, 222906, 96912, 170838, 152479,
    292324, 278203, 151808, 290253, 212660, 178210, 30368, 228404, 292194, 292221, 267469, 58836,
    215487, 195032, 216031]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [9969, 38753, 34367, 34501, 37549, 78770, 37533, 34461, 39073, 139828, 269859, 208656, 26863,
    208482, 69689, 94036, 61586, 63146, 78938, 42561, 241177, 266455, 45791, 63981, 10216, 226454,
    68277, 53435, 260732, 260710, 79157, 247944, 38885, 292412, 128599, 568, 103263, 94917, 94832,
    27858, 142764, 109454, 129697, 27606, 34868, 150052, 279262, 95356, 63315, 70277, 269885,
    54029, 53772, 78916, 10862, 104347, 79925, 261012, 11175, 108771, 260839, 27973, 1019, 11558,
    180237, 11907, 11923, 39314, 269956, 10627, 70700, 104540, 199735, 157968, 103145, 39588,
    11362, 149898, 37752, 53937, 128711, 101209, 101584, 28107, 136608, 63711, 115714, 37830,
    158376, 1831, 268472, 95508, 189552, 158166, 269930, 40645, 35845, 42728, 1823, 208829,
    163775, 100953, 149121, 180558, 116442, 268234, 272336, 28580, 44785, 53910, 97347, 196471,
    267855, 236420, 292419, 65287, 252808, 261089, 272607, 268314, 71887, 292436, 176076, 279389,
    4270, 144001, 15348, 41079, 249532, 181510, 212415, 126309, 278209, 252913, 132446, 273576,
    158003, 53791, 96109, 68541, 74278, 12039, 104111, 260853, 150936, 2368, 268498, 116106,
    221470, 292455, 3832, 180586, 266931, 292300, 13635, 253626, 197600, 96408, 268528, 40067,
    261232, 40719, 140131, 268573, 124669, 151536, 292468, 161937, 168447, 108999, 217824, 17849,
    131674, 194119, 229679, 96713, 168619, 117540, 292486, 226895, 270023, 16596, 127325, 40876,
    16733, 273089, 74488, 278203, 83581, 278005, 250469, 65210, 273130, 72543, 137347, 73757,
    291605, 67282, 151797, 17040, 186025, 55215, 55217, 3371, 221413, 270597, 261731, 144303,
    47050, 233794, 97038, 98334, 267165, 158223, 28356, 63691, 61792, 158153, 272445, 130296,
    242393, 269989, 206291, 281652, 81215, 277935, 272733, 2678, 14858, 268262, 247100, 97569,
    266981, 236545, 280938, 13128, 164145, 272846, 65328, 292504, 136508, 35383, 143793, 143228,
    273043, 292515, 278113, 290902, 111647, 248277, 40847, 226670, 56320, 4143, 241265, 109016,
    116945, 189859, 250454, 212072, 67204, 252877, 286249, 4438, 117799, 66846, 15496, 268388,
    242179, 229595, 167208, 250522, 168664, 268698, 271629, 273534, 15745, 36691, 198758, 261781,
    175854, 290238, 177446, 85243, 178210, 226695, 147868, 252928, 228404, 261455, 261842, 290274,
    273797, 292538, 18400, 86098, 273915, 292550, 268786, 292574, 213054, 195518, 223693, 86353,
    213114, 262640, 237398, 292588, 47222, 290340, 268883, 274117, 118550, 292600, 220904, 86625,
    274265, 244697, 56986, 267969, 106139, 292611, 292637, 171763, 268994, 270648, 269018, 263018,
    237672, 291048, 263071, 182460, 271713, 292655, 124024, 118622, 202424, 209960, 146054,
    202565, 74689, 274817, 283297, 269072, 263555, 230903, 219151, 191556, 269128, 292668, 248413,
    292221, 87975, 278388, 269197, 253698, 183561, 292672, 224920, 186959, 292690, 292344, 290514,
    119997, 275643, 278519, 292705, 292733, 292739, 269241, 276171, 292755, 278589, 184308,
    269259, 241821, 199107, 269311, 195032, 276380, 264700, 269341, 276554, 276575, 279469,
    291990, 227549, 265140, 279472, 269359, 290590, 219647, 240200, 292006, 219770, 216603,
    278817, 259002, 265461, 292774, 228912, 291194, 292788, 291306, 37353, 135288, 25708, 279014,
    52370, 291259, 42453, 266025, 290788, 226198, 125110, 292800]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [26584, 195213, 67, 34393, 37563, 260651, 106993, 94236, 199383, 267997, 107771, 126942, 139970,
    260692, 10335, 260657, 44574, 10462, 27499, 235664, 208151, 103071, 252731, 49275, 129726,
    205605, 45901, 70427, 69373, 222449, 63164, 270565, 266560, 255606, 80075, 107884, 49294, 928,
    112174, 48483, 115597, 48601, 290000, 27315, 64765, 12196, 169216, 260911, 11202, 115659,
    269660, 186392, 226828, 43118, 83042, 189369, 268243, 101567, 158046, 35232, 107974, 39549,
    198630, 107891, 150543, 61826, 255540, 115997, 130450, 150078, 73290, 270194, 3227, 261415,
    3302, 239733, 261669, 29085, 270588, 266822, 290099, 290847, 261817, 147246, 123169, 195828,
    80538, 3699, 260951, 28325, 125699, 112544, 260889, 205873, 187048, 34900, 64961, 96173,
    68567, 196510, 139395, 159067, 164009, 198512, 169712, 267009, 97596, 188432, 39762, 80834,
    158714, 73266, 143190, 222906, 143272, 130751, 262100, 194197, 147766, 229506, 153286, 291033,
    36548, 132094, 261641, 31466, 41151, 268420, 233928, 261431, 271640, 270619, 17302, 137525,
    15933, 101497, 144649, 41369, 262490, 292823, 105929, 256318, 19359, 32200, 145493, 263054,
    269043, 263624, 162570, 269292, 292847, 281894, 174301, 290553, 292861, 292871, 290562,
    264929, 77640, 290605, 146341, 168205, 290637, 207842, 265692, 135247, 139766, 93475]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [49213, 26687, 69653, 49504, 34588, 63964, 195235, 69821, 37648, 160767, 107771, 10194, 94263,
    252731, 112080, 27021, 69373, 260688, 70427, 103098, 34573, 95291, 38906, 42521, 34900, 38796,
    10245, 107884, 43697, 126942, 222449, 11023, 42931, 199383, 49359, 242116, 186579, 49448,
    39023, 35030, 169216, 199787, 115659, 108821, 28116, 140321, 49496, 129332, 68991, 38854,
    39206, 64668, 268243, 1410, 158416, 158984, 189185, 163627, 150078, 280084, 280105, 4660,
    136881, 80504, 28325, 129973, 168454, 95239, 101087, 101100, 193872, 11420, 272422, 280384,
    198630, 95524, 28424, 185893, 101319, 253642, 186392, 28909, 13999, 292891, 188138, 211864,
    292319, 40119, 272650, 39762, 116029, 29842, 36352, 72120, 31061, 291599, 116418, 97673,
    53029, 103788, 218008, 16675, 249772, 139440, 84650, 255915, 222983, 166303, 140767, 16858,
    130873, 194197, 273452, 140446, 147482, 132094, 84931, 209257, 280148, 69067, 144238, 266822,
    3521, 229831, 36719, 17302, 62413, 97057, 30368, 291712, 274844, 263667, 292907, 292925,
    276100, 184395, 292861, 165429, 276655, 278704, 91774, 146341, 100148, 290637, 280061, 290645,
    292937, 37339, 277204, 247637, 207842, 25717, 135607, 242081]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [67, 26687, 37567, 38830, 26625, 103074, 124429, 106993, 63164, 157940, 42931, 107884, 195235,
    107771, 38906, 277820, 260657, 267997, 260692, 27215, 139970, 515, 129726, 160767, 34573,
    235664, 38796, 10194, 10335, 27499, 252731, 123101, 163068, 268033, 193412, 222449, 39023,
    209412, 34900, 95291, 260151, 49448, 247671, 107974, 42662, 157903, 268243, 101567, 29290,
    199787, 11112, 261007, 115659, 103297, 49496, 260938, 236086, 35030, 3699, 35232, 140321,
    95524, 260911, 104453, 150543, 255540, 3799, 253738, 43001, 40724, 83042, 97647, 68724,
    209257, 62413, 12196, 112518, 80504, 68372, 260951, 95503, 28325, 1297, 39645, 272541, 282400,
    272555, 54815, 147447, 117958, 158984, 253642, 82122, 54890, 176054, 116029, 181299, 218008,
    270195, 261415, 3310, 144238, 266822, 98216, 29143, 261817, 195828, 43916, 11420, 272422,
    79550, 187048, 46022, 13457, 68567, 211741, 269637, 116187, 277912, 71243, 270001, 28909,
    188138, 71895, 82262, 236611, 29842, 163371, 80834, 261307, 31061, 158714, 273358, 16493,
    270143, 143190, 72359, 139440, 188366, 255915, 188471, 292950, 181432, 166303, 268380, 147766,
    270211, 36548, 15533, 239733, 261692, 261431, 43280, 36719, 17302, 131258, 273834, 41369,
    213077, 268863, 5695, 5704, 213125, 5799, 290385, 244766, 19359, 274523, 292972, 263624,
    292979, 154429, 275417, 119814, 293006, 293015, 99517, 76563, 276100, 90530, 276139, 240633,
    269292, 174301, 292861, 276602, 253429, 270360, 277204, 247637, 207842, 265692, 252598, 25717,
    93475]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [195213, 34393, 48174, 38830, 260651, 10245, 63964, 27013, 27297, 126942, 287, 69821, 42931,
    199383, 195235, 208151, 267997, 27191, 49275, 94263, 49297, 43736, 27315, 45901, 103370,
    28317, 10194, 180190, 43697, 10335, 38944, 193412, 222449, 49294, 10462, 39023, 247816,
    270565, 266560, 928, 80075, 95291, 142784, 109248, 104193, 94494, 169216, 290000, 112080,
    12198, 272163, 211486, 112174, 289938, 115597, 80538, 108807, 158416, 79550, 260911, 210755,
    34900, 48483, 43118, 129332, 242116, 147246, 103288, 64765, 123169, 35030, 95477, 254493,
    95503, 129973, 107891, 61826, 12625, 189185, 280084, 53029, 290075, 249772, 143350, 163224,
    194197, 147482, 3221, 291706, 226963, 49448, 11023, 104750, 80504, 68372, 260951, 39841,
    35232, 70830, 101087, 293031, 112544, 80419, 272422, 198630, 260889, 64718, 49496, 255540,
    247871, 229418, 186392, 271560, 50052, 108020, 40119, 130450, 40767, 176054, 39762, 161957,
    127810, 273359, 222906, 130751, 50772, 139440, 222983, 140767, 16858, 212528, 54621, 140446,
    291033, 290201, 261415, 132094, 41151, 38063, 29085, 3521, 31688, 290253, 137525, 103812,
    30368, 271678, 206142, 273786, 293049, 291398, 293060, 213125, 198870, 274037, 293083, 105929,
    293097, 293116, 290385, 19270, 32200, 293129, 293149, 293161, 41648, 88725, 291125, 160004,
    242268, 292925, 276100, 90530, 269292, 281894, 91774, 77640, 290637, 290645, 270360, 122453,
    25717, 146817, 139766, 282094, 277619, 93475]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [69612, 34315, 26599, 34393, 195213, 93959, 48174, 48811, 43564, 260651, 39073, 64489, 94263,
    94252, 10245, 69691, 27013, 208656, 63964, 226454, 139828, 35177, 66383, 269859, 136221,
    112080, 208482, 199383, 42521, 150276, 49294, 69328, 103071, 27228, 129676, 94067, 260745,
    79157, 43697, 49297, 69918, 10462, 101048, 208151, 128599, 28317, 266560, 70277, 125534,
    293168, 928, 199425, 94036, 34944, 94494, 161407, 53553, 53869, 38830, 68991, 242116, 49448,
    103370, 39023, 289977, 280964, 11923, 27315, 103263, 95308, 115597, 11175, 289965, 180257,
    235423, 291475, 61565, 38944, 193412, 269885, 10321, 94917, 95356, 46699, 279282, 289992,
    289938, 27297, 42696, 290976, 129973, 163721, 293199, 109474, 290994, 128711, 11167, 290023,
    272167, 217708, 158376, 291515, 108807, 28107, 63691, 1831, 42875, 54029, 53908, 40767, 95904,
    35030, 254493, 112285, 101211, 1610, 261054, 158110, 79619, 198158, 150902, 268472, 158416,
    79550, 124610, 61826, 252808, 250626, 2591, 291637, 292386, 253626, 291563, 62256, 71887,
    140162, 13295, 50112, 142256, 280084, 291352, 101911, 226851, 108997, 280465, 194117, 131713,
    151657, 130751, 249768, 143350, 222981, 140767, 212072, 137525, 152894, 98250, 15986, 226703,
    56204, 272081, 103288, 104736, 80538, 96109, 70830, 101087, 293031, 101100, 112544, 96140,
    63711, 169216, 53745, 39630, 74278, 151055, 260889, 158153, 42976, 189605, 28745, 236420,
    290800, 293205, 293216, 242003, 206291, 261089, 46303, 292187, 111893, 229635, 13740, 179335,
    187694, 2190, 2897, 108932, 293246, 293252, 208906, 115997, 71920, 261240, 151489, 130450,
    110049, 39762, 136574, 116745, 170723, 291578, 290174, 81505, 272098, 161957, 127810, 17849,
    291021, 193702, 223348, 143851, 151701, 284776, 111647, 270175, 140716, 40847, 50772, 140395,
    65117, 128693, 273392, 96912, 293271, 170838, 116945, 254704, 152479, 40312, 292332, 130847,
    278203, 73700, 290082, 259401, 65186, 194197, 147773, 229506, 85693, 105028, 140446, 291033,
    137320, 290201, 3221, 105053, 41079, 164298, 14506, 63390, 17040, 55169, 209641, 233804,
    83892, 47070, 290234, 177446, 290253, 85241, 178210, 211152, 132505, 170556, 206077, 117185,
    103812, 290049, 30368, 228404, 271678, 206142, 164780, 137581, 290257, 48712, 293281, 293301,
    123978, 195504, 293060, 190963, 293312, 41468, 291061, 292221, 291075, 163292, 41648, 291099,
    274996, 293342, 291895, 257065, 22260, 215487, 293351, 177171, 276100, 280864, 291933, 192848,
    293368, 155789, 203542, 234415, 199107, 293376, 269292, 189026, 195032, 216031, 184789,
    291162, 290576, 293401, 290637, 290645, 216603, 134587, 228912, 293420, 148475, 291183,
    270548, 134880, 293427, 252512, 204617, 290682, 139766, 290775, 204927, 293445]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [43543, 34501, 38753, 157750, 160684, 123052, 293466, 45716, 38881, 37973, 291314, 124, 568,
    124929, 237127, 103104, 10797, 95477, 115868, 158046, 101584, 12039, 107891, 45996, 46164,
    286871, 54558, 84411, 293480, 261588, 229679, 16507, 44315, 125548, 104540, 1454, 107974,
    1634, 40550, 12060, 115714, 150936, 247871, 123307, 293490, 243587, 261344, 241231, 293508,
    290867, 243762, 268573, 266761, 236434, 72202, 290188, 292486, 164538, 159272, 229084, 290099,
    62406, 293534, 293548, 132914, 291381, 291399, 144974, 263555, 293553, 153985, 291412, 293575,
    293585, 242268, 291453, 292025, 33825, 291463]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [12, 49213, 157734, 78770, 53435, 129150, 235265, 157767, 63146, 37549, 272238, 42561, 195235,
    94448, 46044, 61586, 107798, 291314, 45996, 222449, 272393, 70700, 1148, 169719, 115402,
    139343, 38111, 101584, 12060, 280360, 127414, 49989, 71211, 293608, 241231, 291541, 293508,
    164144, 248277, 116978, 73870, 293548, 88164, 58836, 160004, 242268, 210322, 291936, 291990,
    293624]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [34501, 38753, 78770, 94448, 38881, 123052, 53435, 37549, 42561, 46044, 45716, 107840, 272238,
    63146, 235265, 129458, 124, 61586, 568, 222449, 70700, 291314, 149898, 27606, 104540, 95477,
    115868, 101584, 45996, 49496, 272650, 261588, 229679, 248277, 109248, 37752, 53937, 1454,
    136608, 37973, 115714, 127414, 150936, 129791, 107891, 247871, 293490, 247100, 293508, 268314,
    40719, 268573, 124671, 161937, 292486, 273043, 159272, 250454, 16858, 117818, 73870, 293548,
    293049, 263555, 242268, 210322, 292755, 60304, 291990, 77640, 292006, 259002, 33825, 148497,
    291194, 122453, 291259, 292170]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [157734, 157750, 160684, 293634, 123052, 53435, 115402, 37549, 100788, 129150, 293466, 235265,
    10361, 63138, 139343, 272238, 107798, 42807, 124, 61586, 222449, 79440, 123197, 49989, 64389,
    70320, 291314, 49506, 10797, 95477, 115868, 37973, 124929, 45996, 49496, 169719, 272650,
    136752, 54558, 46419, 229679, 107166, 15554, 293534, 103104, 53937, 30712, 38111, 1454,
    210944, 1634, 12060, 127414, 150934, 129791, 247871, 112625, 123307, 293490, 293650, 293608,
    241231, 199877, 279313, 293508, 209550, 286871, 268573, 66528, 38395, 72202, 293480, 16507,
    233739, 293668, 212573, 260278, 73870, 290099, 293688, 293548, 132914, 291381, 291399, 144974,
    32580, 88164, 293704, 293575, 242268, 291936, 291990, 293624, 292039, 293720, 291463]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,4,4) (2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,4,4) (2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,4,4) (2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (0,4,4) (8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (0,4,4) (4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (0,4,4) (2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo8.R01.PosX
