/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R04Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R04.NegY
/-- Packed bitset 0 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask0 : Nat := sunMask% [
  "ff402ffff0a0fff0a0ff88a8fff5f5ffd8a8ff0fa0ff3131fff024fffdffff1131ffcceefff0f4ff7022ff",
  "262affffffff1420ff003fff007fffffffff40ffff0430ff113dff2020ffd51f7f113d7f51d9ffbf3bffff",
  "ffbfd999ffffffbf9119bff999ff99g10/557ffff1fd3f731b3f3f19ffffff3f11193f11ff3f511f3f313f",
  "3f33bb7f33bb3f373b3f355f7ff23f3fff33fffffffff2226ff667effeee2fff32ffffff2ff222fffbfa3f",
  "f333fff6663ff2ff2ff6a36ff666g12/2ff22f2ff2ffaff22f2ff2aa6ffa322ff2ff2ffaa2ffcf9fff0f5g",
  "11/12ffffffffcf98ff0f14ffbf99ff3f30ff8ff8ff1f11ff4ff6fffffcffff1fff2ff4ffffffff1f10ff0",
  "f3fff4f5fff0f30ff0f98ff0ff0ff0f1aff2f90ff4f0f2f1f03afcfceffcf026fff46afcf8aaf2f263f5f1",
  "32f6f23ffaffa3f1f33ff6f6e2ffff66f6f462f2f12ffffff2fbf63ffffff2f0f1f2f0f222fffff6f0f12f",
  "fffff3f2f226f62ff3f77332f62b2ffa22a6ff666affaaa2ff6227f7ff76ff2f2ffabfa7f3333ff66e67ff",
  "7ffafeafag12/2f32222f262f2f223f2f22623f33bb6f27323f222aff2f227f5f5f7f5f577f5fd7ffdf5ff",
  "fffffffdfdf7fff577f5f577f5ff7ffdfff7f5f57ff5ff77fffff7f7f5fff7ff7ffffffff5f57ffff5f7f7",
  "f7fff5f77ff5fdf7f5f577f5f5f7f7f57ffffff7ff5456ff0f0fff0207ff4c6ffffff2ffc003ff111fffff",
  "ffffdf8fff999fff4666ff4ff3ff4227ff711g18/3ff01ffff0202fff886ff0902ff2082ff000g291/22ff",
  "ff002fff082ffff02fff4f6fffffffffc8affff53fff002fff9fag15/2f6fff202fff702fffffffff002ff",
  "fffffff01ffff122fff0cafff85afff08afff446ff551f6f2f40afc080ffc0086ff444efccccaff600bf99",
  "993f0080ff99f8ffffffff5c662ff0f42f60022fa600ffffffaf300ffff22f2f009f2fa2222f0f896f809f",
  "2f1f0c2f20006ff00f2f80102ff080ffffff6fff44affa882f04203f1113ff0104ff89f8ff1119ffffff6f",
  "f0f42fe00a2f2e20ffffffefdcccaf00ff2ff09fff02202f008f6f22322f02083f31116f60ff2f20f42f68",
  "f4ffa0f46ff4f4afe8fc2f25ff3f31f52f20f4ffa9fcffffffff64f62ff0f4afe8fe2f76f4ffffffef74f4",
  "2f20ffafaaff6f6cf4af20fdfff2f42f2ffcffffff7fc00f7f801f7fc081ff81f8ffffffffca887f84007f",
  "91f17f8800ff89f87f9111ffc4667ffff67fef0a7ff711ffffff7fb2a27f801fff821f7f91337f8088ffff",
  "ff7fc44cffe0006f4fff6f4ffc6f4ff4fffff66ffff4fffffc6f4ff47f5ff57f4ff4ffeffe7f5ff5ffffff",
  "7g11/6f6ff4ffffff6f5ff4ffffff6f4fff6ffff46fcffc6f6ff4ffffffff6ff46f404fffffff2fc0c1ffa",
  "2496ff465afc8c92f04413f11593f0041ffcffd3ff153ff44672ffff72f65432f2e69ffffff7f55552f0a4",
  "f6ff45f3f51732f00cf6f22512f0ff92f20c16f622f6f00242f62a4ff8024fff464bfc8ec2fff243f9135f",
  "fffffff89fc3f1175ff55776ff2ffaff8af3f3735ffffffff54642f002f6f44ff2f0124ffffff6f2f362ff",
  "02cffffffff555fff454f6f45cfffcdcfefff4fefcdcf6f654ffff77f6f454fffffff7f557fff67ff6ff5f",
  "f7f654f6f674g13/efcddf6f45ff6f456f6f45cf6f455g13/eff00fefff44aff190fff00feff44ceff898a",
  "ff420bff111fff444fff9f8bff111ffffffaff8f4aff023affe00ffffffaff100aff00faff01faff8afaff",
  "888ffffffbff119bff080ff731g10/080ff8000fff644ffc8f8ff8c88ff9f99ff1111ff89f8fffffffff4f",
  "6fff0f4ff6002g20/008fff0f1fff2222ff028fff0411ff0818ff2000ff441fff441cff4493ff8418fff45",
  "4ffdd9g21/8ff8ff1f13ff5577fff6f4ff6412ff2610ffffffff9d9cff0f1fff051fffffffff04d8ff0418",
  "ff8498fff490g144/6f50cf2f00412f40c1ff81416ff545afc8cbaf04413f1151ffffffff8df9ffffffff4",
  "4ff3ff1f5af60f72f2665ffffff3f11512fcf4f2f185f6f08612f40c96f005f3f0f496ff041g144/6f4fff",
  "6f44ce2f6f88ff81886ffcccafcaa86f45887f55df2f0488fff9f93f11b9ffc4eeeff8fc2f608a2f2688ff",
  "ffff2f30882f408faf889g13/7f62baff4f8c2f208f6f609f2f00802f62a3ffc48f6ff4c4afc8f82ff58f3",
  "f1191ffffffffaffa3f11f1ff45effffff4afe88e3f3791ffffff2f1280af008f6ff4dfef4ce42f00f8fff",
  "fff2f22ba2f20806f4f0f2f0f102f4ff0ff8f00ffff66afefaaffffff3f1f13ffffffffdffcffffffff4f6",
  "7fffff46f6f462f2f0fffffff2f1f002fff0f2f0fff2f0f34af8f886f4f546f0f282f2f00g147/04ffffff",
  "f2f48c0ffa6626ff44fafc8c8af044fbf99d96f00f0ffffff3f11f1ff6f662ff2f4efe4466f2641ffffff2",
  "f19402f004f2f00df2f0f60bf88c86f20503f004f2f2040"]

/-- Packed bitset 1 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask1 : Nat := sunMask% [
  "ff402ffff020fff0a0ff88a8fff5f5ffc8a8ff0f20ff1131fff020fffdffff1131ffcceefff0f4ff6022ff",
  "2620ffffffff1020ff002fff003fffffffff00ffff0030ff1139ff2020ff511f3f11193f5199ffbf3bffff",
  "ffbfd999ffffff3f1119bff999ff99g10/557ffff1fd3f711b3f3f19ffffff3f11193f11ff3f111f3f113f",
  "3f33bb7f333b3f333b3f311f6ff22f3fff33fffffffff2226ff666effeee2fff22ffffff2ff222fffbfa3f",
  "f333fff6662ff2ff2ff2226ff666g12/2ff22f2ff2ff2ff22f2ff2aa6ff2322ff2ff2ff222ffcf9fff0f1g",
  "11/10ffffffffcf98ff0f10ff9f99ff0f10ff8ff8ff1f11ff4f76fffffcffff1fff2ff0ffffffff1f10ff0",
  "f1fff4f5fff0f30ff0f98ff0ff0ff0f18ff2f10ff4f0f2f0f02afcf8aff8f026fff46afcf8a2f2f223f1f1",
  "32f2f22ffaffa3f1f13ff4f662ffff66f6f462f2f02ffffff2f3f23ffffff2f0f1f2f0f222fffff6f0f12f",
  "fffff2f2f026f62ff3f33332f62a2ffa2226ff666affaaa2ff6227f7ff72ff2f2ffabfa3f3333ff66667ff",
  "7f7afeafag12/2f32222f222f2f223f2f22223f33bb6f22322f222aff2f227f5f5f7f5f577f5fd7ffdf57f",
  "fffffffdfdf7fff577f5f577f5ff7ffdfff7f5f57ff5ff77fffff7f7f57ff7ff7ffffffff5f57ffff5f7f7",
  "f7fff5f777f5fdf7f5f577f5f5f7f7f57ffffff6ff4442ff0f0fff0006ff444ffffff2ff4003ff111fffff",
  "ffff9f8bff999fff4666ff4ff2ff0023ff711g18/2ff01ffff0202fff886ff0102ff0082ff000g291/22ff",
  "ff002fff082ffff02fff4f6fffffffffc8affff13fff002fff9fag15/0f6fff002fff602fffffffff002ff",
  "fffffff01ffff022fff08afff012fff00afff4467f511f2f0f002f4080ff80006ff444efcccc2ff400bf99",
  "992f0000ff89f8ffffffff44662ff0f42f60022f2600ffffff2f100ffff22f2f001f2f22222f0f896f001f",
  "2f0f082f20006ff00f2f00002ff080ffffff6fff44aff8882f04003f1111ff0000ff89f8ff1111ffffff2f",
  "f0f42f60022f2600ffffffefdccc2f00ff2ff01fff00202f008f6f22322f00083f31116f60ff2f20f42f60",
  "f4ffa0f46ff4f4afe8fc2f24ff3f31f52f20f4ffa9fcffffffff64f62ff0f4afe8fe2f26f4ffffff6f74f4",
  "2f20ffafaaff6f64f42f20fdfff0f42f2ffcffffff7fc00f7f800f7fc080ff80f0ffffffffc8887f84007f",
  "91f17f8000ff89f87f9111ffc4667ffff67fef027fb711ffffff7fb2227f800fff801f7f91317f8088ffff",
  "ff7fc44cffa0006f4fff6f4ff46f4ff4fffff66ffff4fffffc6f4ff47f5ff56f4ff4ffeffe7f5ff5ffffff",
  "6g11/6f6ff4ffffff6f5ff4ffffff6f4fff6ffff46f4ffc6f4ff4ffffffff6ff46f404fffffff2f40c1ff8",
  "0416ff445afc8c92f04413f11512f0041ffcdfd3ff151ff44672ffff72f60432f2641ffffff7f55552f004",
  "f6ff45f3f11712f00cf6f00512f0ff92f20416f402f2f00242f40a4ff8024fff464afc8ac2fff243f1135f",
  "fffffff89fc3f1135ff55772ff0ffafe8ae3f3735ffffffff54642f002f6f447f2f0024ffffff6f2f362ff",
  "02cffffffff555fff454f6f45cfffcdcf6fff4fefcdcf6f454f7ff77f6f454fffffff7f555fff676f6ff5f",
  "f6f654f6f674g13/efcdcf6f45ff6f456f6f45cf6f455g13/eff00fefff44aff080fff00feff444aff888a",
  "ff400bff111eff444fff9f8bff111ffffffaff0f4aff002aff600ffffffaff000aff00faff01faff8afaff",
  "888ffffffbff119aff000ff511g10/080ff8000fff444ffc8f8ff8c88ff9f99ff1111ff89f8fffffffff4f",
  "6fff0f4ff6002g20/000fff0f1fff0020ff008fff0011ff0008ff2000ff441fff0410ff4490ff8410fff45",
  "4ffdd9g21/8ff8ff1f11ff5577fff4f4ff6412ff2610ffffffff9c98ff0f1fff041fffffffff0498ff0410",
  "ff0418fff410g144/6f404f2f00412f40c1ff80416ff445afc8c92f04413f1151ffffffff89f9ffffffff4",
  "4ff3ff1f52f60f32f2641ffffff3f11512f0f4f2f005f2f00612f00c96f005f2f0f492ff041g144/6f4fff",
  "6f44cc2f4f88ff80886ff4ccafc8882f04887f55df2f0088fff9f83f1199ff44eeaff8fc2f608a2f2688ff",
  "ffff2f10882f008faf889g13/6f22baff0f882f208f6f408f2f00802f62a2ff808f6ff4c4afc8f82ff48f3",
  "f1191ffffffffaffa3f11f1ff44effffff4afe88a3f3791ffffff2f10802f008f6ff4df6f44e42f00f8fff",
  "fff2f22aa2f20806f4f0f2f0f002f4ff0ff8f00ffff66afefaaffffff3f1f11ffffffffcffcffffffff4f6",
  "6fffff46f6f462f2f0fffffff2f1f002fff0f2f0fff2f0f20af8f886f4f542f0f082f2f00g147/04ffffff",
  "f2f40c0ffa2626ff44fafc8c82f044fbf99d92f00f0ffffff3f11f1ff6f662ff0f46f64462f2641ffffff2",
  "f10402f004f2f005f2f0f60af88c86f00502f004f2f2040"]

/-- Packed bitset 2 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask2 : Nat := sunMask% [
  "fffffffffbfbg21/bbbffffb3fffff7g14/bbbbg11/7fffbb7g17/bfffbbfffbbg11/bffffbfb7ffbbffff",
  "fbg149/77ffffff3fffffffff323ffffffeg32/bfbffffffbff3ffeff7eg19/aff3efefffffbffbafbffba",
  "bg12/affbg150/efffbffbafffefffffeeg10/aaffffbg30/eg14/bffbg10/eg13/afffeabfffffefffbef",
  "fffffbffffeffefffffffffafefbg13/afffaf7fff3g21/bfffffefff7fffffeg27/6fffbf7fffffffbfbf",
  "bfffafffbfaf6g598/bffffff2g52/bfffffb3g28/bffffffeffffbg12/eg15/affaafefag13/efffeefff",
  "fbbffffffffbfag18/ebffbffffffffeg14/bafffffefffffffffabaabfafabg12/affbfeefffeffffffee",
  "fffeg13/efffeebffffbg20/bfbbffffffefffffffffabefeffag18/bfffbfffbfbfffefafefafbfffffff",
  "bfffff7fe7ffffeffe7fffffffeffeffffffffeffe7ffffffff7g26/7ffffefffffffff7g11/7g10/effff",
  "feffeffeg25/effff7fffff3bffffbfafffffffffbbbfffff3fffff7fffbag17/76fffff7ffff2bfffff7f",
  "ffffffff7f7ffff3ffff33ffffbbbfffbabg10/eefff3feg146/e7efffffffffe3efffafebfffffffffbfb",
  "g14/bbeg15/effffffff7fff7f3fffffbfffffffff7f7fffbeffff7fffffbfbffabg22/e7ffffffff3febg",
  "14/bffbff3ffff7fff7g14/bffbfffff7ff6ff3fffffbfffff7f7fffffffff7f7affbffefefffafebg13/7",
  "aff3g12/7g15/efefffffffffefefffff7g11/eg15/eg13/6g33/efefffffffffeg19/eg17/bg10/bbbg24",
  "/bffbbbffffffbfffffffffabfffffbfffffffffbabffffag13/bffbabffffffbffbfbbg25/bbbffffffff",
  "feffag35/efffffeffffeg21/bbafffafbfffafeffffbafffaffffffbfag71/bfffff7fffffefffffbffff",
  "fbg35/afffffefffffefffffeg144/eff7effff7ff6ff7ffffff6fffffffefefeg10/77g31/efffffefe7g",
  "14/6fff6fefffffefefefffefffffff7fffef6ffff7g146/efefffffefeeafefafffefeeffffffbfffbfff",
  "ffbbffffffafffag12/bffeffefffbfeeffbbbg16/eaffffefbffbbg15/efbeffffffaffbffffefffffeff",
  "a3fefafffefefffffffefeffeg29/bffeffffffffeefffafffbff3g10/a2efffefeg29/6ffffeg11/a2fff",
  "ffffff22g18/7fff77g22/77fffffe6fff67eg16/3efffefffffffbfffbfbfffaaffffffefff6eg154/6ff",
  "fffff7g19/eg49/67ffeff7g10/7f7fff7fffefffffeffeffefefffef7effef6f7ffffe"]

/-- Packed bitset 3 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask3 : Nat := sunMask% [
  "g41/7fffff7g29/7fffff7g215/7g11/7g54/eg389/7g35/7fffffeg929/eg34/eg53/eg54/7g10/e7g23/",
  "7ffffffff7g41/7g11/7g19/eg65/7fffff7g29/7g11/7fffffffff7f7g39/7g223/7fffff7g72/7g32/7g",
  "26/7ff7g11/7f7fffffffff7f7g29/7g371/efffffeg59/eg83/eg53/efffffeg150/effffffff7ff7g65/",
  "effffffff7g14/7g11/eg26/7g146/eg10/eg59/eg29/eg53/e7g88/6g36/7g305/7g76/7g12/7g35/7fff",
  "ff"]

/-- Packed bitset 4 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask4 : Nat := sunMask% [
  "g318/eg71/eg201/eg83/eg17/efffffffeg29/eg17/efffeg33/eg37/eg21/efffffeg721/eg15/efffef",
  "ffeg13/efffeg65/eg15/efefffeg15/eg35/efffeg117/eg23/eg83/efffffeg377/eg53/eg137/eg271/",
  "efffffeg153/eg327/eg17/efefeg51/eg15/efffefffffffefffefffeg173/efffefffeg31/eg19/eg31/",
  "eg51/efffffffeg83/efeg35/eg17/eg89/efffeg29/eg295/"]

/-- Packed bitset 5 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask5 : Nat := sunMask% [
  "g318/eg47/eg23/eg35/eg171/eg11/eg65/eg13/efffefffffffeg47/efffeg43/eg27/eg29/eg605/eg9",
  "5/eg17/eg181/efffeg89/eg215/eg71/eg185/eg83/eg139/eg11/eg17/eg255/efffffeg17/eg125/eg1",
  "1/efffffeg329/efffffffefffeg43/eg23/efffefffffffefffeg17/eg173/eg25/efffeg25/eg21/efff",
  "ffeg59/eg77/efeg35/eg27/eg55/eg23/efffeg17/eg11/eg275/eg11/efffffff"]

/-- Packed bitset 6 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask6 : Nat := sunMask% [
  "g41/7fffff7g29/7fffff7g47/7g167/7g11/7ffffffeg71/eg35/eg275/eg911/eg113/eg29/eg113/7g3",
  "5/7ffffffff7g41/7g11/7g59/7g25/7fffff7g29/7g11/7fffffffff7f7g201/7g67/7g72/7g28/7fff7g",
  "26/6ff7g11/7f7fffffffff7f7eg29/eff7g737/7ff7ff7g71/7g338/eg17/7g17/eg70/7eg35/6g107/eg",
  "29/eg167/7g76/7g48/7fffff"]

/-- Packed bitset 7 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask7 : Nat := sunMask% [
  "fffffffffbfafffbbaffabbafffffffffbfaffffbbg26/effefffbfffffbbfffag14/affffffffabg10/ef",
  "ffffafbeffbbbfffebbg156/bfffffffffbfbffffffefffffbffffbfffffffffbg26/bffffbg18/afffffe",
  "fffffaffbffeg10/bbfffffaffbfbffffffffag13/bg17/bfffffffffbfbfffag11/effffffffeffffbfff",
  "bg13/baffbfffffefffffafffffefffffaffaffafbaffffbbg14/efffffefbbffffffbfefbbbfffbg15/af",
  "fbg26/bffbffffffbffffbg17/beg17/bfffbbg12/afefbg13/afffbfffffbfffffffefffffffag11/efff",
  "ffffffbg17/bfffbfffffffffbfbg15/afffbfafbfffeg731/affaafebbbg12/effffeffffbbffffffffbf",
  "bfffbffbg12/bffbg23/bbfffffffbfabbfffaffaefefffeg11/afebbag11/ag18/effffebfffbbfffffff",
  "febbg19/effffebffbbbg18/afffffbffbbfffbbbbffeg12/bbabffbbbffffffffeffeeffffeffeg11/eff",
  "eg20/eg15/effffeg11/eg12/efffffffeg11/eg36/bfbffebfaffffffffebbbffffbbffffffffebbfffef",
  "fbffffffffeffeg10/bffffffbg20/efbffffbbbg23/eg158/ebfbffabfbg11/bg14/bbffffeg11/eg14/b",
  "fffffbg27/bfbffefffffaffbffag17/efffbffbffffefffffffffbffbg44/bffbg20/bfffffffefffbfeb",
  "g14/bffbg163/ebffbbffffbbg10/bbbg36/bffffebfffbbfffffeg11/eg12/bffbbffffffeffffffbffbb",
  "bbffbbeg21/bg10/ebffffffbg10/bbg28/bbg27/efbfffeg11/efbffffbbg15/effeffffbbffeg13/bg21",
  "/eg32/eg10/beffffffffefbg15/efbffffffeg158/efffeg17/efeg53/eg15/efffffefffffefffffefeg",
  "15/eg157/effeefefbaffafbeffffffefefbaffffbbg17/bffffffffeffeeffffeffffbbg17/aefffffffb",
  "fbg15/efbaffeffeefefbfffffffffeffabfefbbffeg35/ag20/ebffbbfffbffbffffffbffbfaafffffeg1",
  "1/effffeffffffafabbaaffbbaffffffffaffaefeffeffafbaffffffafeg35/effffffffeffffffffaffff",
  "fffffbffffbefffffafafffafafbeefeffeffffffffafbaffeffag156/bffbfbg12/bfeffebg13/ag17/eg",
  "17/affbffffffbffffaffbfffbfabffffeffeffeffefffffbbfabffffebfa"]

/-- Packed bitset 8 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask8 : Nat := sunMask% [
  "fffffffffbfbffffbg16/bffffffbbg44/bg14/bffffffffbbg16/bfbffffbg163/bg11/bg54/bffffbg18",
  "/ag11/affbg20/bffbg10/bg31/bg45/bg13/bbffbg23/bg13/bg24/bg62/bffbg29/bg18/bg17/afefbg1",
  "3/bfffbfffffbfffffffeg19/efffffffffbg21/bfffffffffbg17/afffffag737/affbafefbg23/bfffff",
  "ffffbfbg19/bffbg23/bbfffffffbfffbfffaffbefeg15/affbbg37/bfffbbg10/bg19/efffffbffffbg24",
  "/bfffbfffbfbg19/bfffbfffffffffeg11/eg11/eg89/eg36/bfffffbfbg17/bg261/bg34/bbg16/eg14/b",
  "fffffbg27/bfbffeg33/bffbg14/bffbg44/bg35/bfebg17/bg174/bg10/bbg37/bfffffbffffbg51/bfbb",
  "ffbbg113/bg17/bffffbg16/eg11/eg107/eg171/eg19/eg53/eg15/eg11/efffffefeg173/efffefeffff",
  "fefbg11/bfffffbbg26/efffeg10/bg17/bg10/bg21/eg17/effbbfffbfffeg57/bfffffffbffbg12/ag31",
  "/bffbeg13/bffbffffffffbfbg63/bg14/bffffffbfffffbfbfbg15/bg297/"]

/-- Packed bitset 9 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask9 : Nat := sunMask% [
  "g68/eg53/efffffeg11/eg158/bg24/bffffbfffffffffbg50/bg11/affbg13/bffffffaffbg24/bg17/bg",
  "15/bg29/bg13/bfffbg23/bffbg10/bg21/effbffffffbfefffbg49/bffbg29/bg18/bg17/afeg15/bfffb",
  "fffffbfffffffeg19/eg27/bfffbg11/bg15/efffffefbfffeg917/efbg19/effffeg30/bfffbfffbfbg17",
  "/bebfffbfffffffffeffeg20/eg23/eg20/eg11/eg32/eg41/eg11/efbfffffbfffffffffefbfffeg11/eg",
  "233/ebg40/eg11/eg20/bg27/bfbffeg11/ag17/efffbffbg14/bffbg101/bg163/eg65/eg11/eg206/eg1",
  "1/eg35/eg243/eg101/efffffffeg176/eeg21/bfffffbg30/eeffffeg34/bg24/eg14/effaffffffffeg3",
  "5/eg20/effffffffbg38/effffffffabbafffbg13/effffffffbfbg54/effffffffbg29/bfbffffffeffff",
  "ffffbfbag294/"]

/-- Packed bitset 10 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask10 : Nat := sunMask% [
  "g68/eg53/efffffeg11/eg158/bg11/bg54/bg23/bg11/ag16/bffffffaffffbg22/bg27/bfbfffbg11/eg",
  "13/bfffbg13/bfffbg17/efffffaffbffefffffffbbg20/effbffffffffeffbg50/bffbg29/bg18/bffffb",
  "g12/afefbg17/bg33/efffffffffbg17/bfffbg11/bg15/efffffefbfffeg878/bg29/bffffffffeg30/bg",
  "29/bfffffbfbg15/bfbfffbg10/eg11/eg11/eg23/eg65/eg41/eg11/eg17/efbfffeg11/eg234/bffffab",
  "g13/bg14/bbffffeg11/eg14/bfffffbg27/bfbffffffffbffbffbg17/efffbffbffffefffffffffbffbg4",
  "4/bffbg35/bg17/bg164/bffbbfffffbg10/bbbg42/bfffbbg30/bffbbg16/bbbbffbbg153/eg11/eg35/e",
  "g239/efffeg101/efffffffeg15/eg157/efffefefffffafbfffffffffefbbfffffbg17/bffffffffeg13/",
  "bbg26/bfbg15/effbffefffefeg11/effbbfefbfffeg35/eg21/bffbbg13/bfffffbg29/efabbbeffbg22/",
  "bfbfffffffbg55/bfffffffffbg13/bfffbfffbg15/bfbbfffffbg156/bffbg14/bfefffbg13/ag17/eg17",
  "/bfffffffffbg37/abffffebfb"]

/-- Packed bitset 11 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask11 : Nat := sunMask% [
  "fffffffffbfbg21/bfffffffbg44/bg14/bffffffffbbg16/bfbfffbbffffffbg156/bfffffffffbffffff",
  "ffeg71/afffffefffffaffbg20/ag171/bg11/bbg50/bffbg29/bg18/bg17/afffbg13/afffbg65/bg918/",
  "bg18/efffffbffffbg41/bg24/bg29/bg13/eg11/eg11/eg77/eg11/eg36/bffffebg11/bg17/bbg15/eg4",
  "1/efbffffbbg183/ebffffabg13/bg14/bbg16/eg14/bfffffbg27/bfbg32/efffbffbg14/bffbg47/bg20",
  "/bfffffffefffbffbg17/bg164/bfffffffffbg10/bbbg46/bbg51/bfbbfffbg153/eg101/eg17/eg171/e",
  "g17/efeg69/efffffefffffefffffffeg173/efffefefffffefffffffffefefbffffffbg26/eg13/bbg17/",
  "bg10/bg15/efbfffeg17/effbbfefbfffeg60/bbfffbffbfffffffffbfbafffffeg33/bg13/efffffffffb",
  "fffffffag70/befffffefffffafffbg181/bffbg14/bfefffbg13/bg50/bffffffbfabg10/eg11/abfffff",
  "fff"]

/-- Packed bitset 12 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask12 : Nat := sunMask% [
  "fffffffffefffffeffffeeg11/effffeg29/eeg40/eeg16/eg11/eg23/bfbg10/bbg13/bffbbg25/bfffff",
  "ffbg15/bfbbffbfffbfbffbbg11/bfbfbfbfbfbfffffffffbg15/bfffffffeg17/afffbg25/afffbg19/bf",
  "ffffefffffafffbg11/bfbfffffag161/afffffffefbfffffffffefbfbfafffffffffafffbfffag29/bfff",
  "ffffffeg11/afafffafffbfffffffffbfbfffffffbg11/bfffffafffbg13/afffbfbg41/ag17/afffbffff",
  "fffafffffag11/efffffbfffbg879/affffffag22/ag11/efffffbg23/eag17/efffffbfffffag11/eg16/",
  "bbg10/eeffeffbffffefffffffffafeag22/eg11/eeg34/bfffafaaffeffeffffeeg28/aafffffbbfffabg",
  "11/bffffaeg10/aabfffag23/eg23/bbffffaabffffbbg183/ebffffaag11/bffffeeg10/bbffffeg11/ee",
  "g10/eg23/bbg11/bg10/bg11/eg11/abffafeabfffaabfffffffbfeag22/ag21/affabg19/bfbbffefeeff",
  "eg11/efbfbfbffabg163/bfffbfffffbg10/bbfbg41/bfffbg31/bffbbg13/bffbbfbffbg154/eeffffffb",
  "fffaeg12/bg21/ag23/eebg15/bfbfffffffffefbg15/afbfffbebg159/efffefffffffefffffffffefeff",
  "fffeg29/efffffffffefeg27/efffffefffffffefffefefffffffffeg157/efffafefbfffefffffffffafe",
  "fbg13/afefbg15/efffffffffafefbg13/afbfffbfffffbfbfbg15/efbfffefffafbg11/aaffffeabfffee",
  "ffffffffefeg23/ag11/efffffffffefeabfffbg11/bfbfffbbffeffeffeffeffffeeffffffffefaabfffa",
  "bg14/afffffffffbfffffffag47/eg17/ag17/afffbg183/eag14/bfefffbfeeg10/aag16/eg11/efffffb",
  "fffffffffbfbbffbffbffbfaaffbffffffffeffffffffbfafffbfabff"]

/-- Packed bitset 13 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask13 : Nat := sunMask% [
  "g318/eg47/eg23/bfffffefffffbg23/ag161/efffffffefbg11/bfbfbg47/bg27/ag23/bg17/afffbg13/",
  "efffbg43/eg21/bfffffffeg23/bg956/bg23/bfffffbg40/eg11/eg11/eg77/eg11/eg36/bbfffabg11/b",
  "ffffbg12/bbg51/bfffffafbffffbbg184/bffffabg28/bbg16/eg36/bg11/bg34/efffbffbg17/bg47/bg",
  "20/bffbffefefffeg17/bffbg164/bfffbfffffbg10/bbg47/bg31/bffbg14/bffbffbg157/eg101/eg17/",
  "ag167/efffeg19/eg45/eg29/efffffefffffffeg15/eg161/efffbfffefffffffffefefbg13/efffbg15/",
  "eg43/bg15/efbfffffffeg13/eg11/eg57/effbg23/bffeg47/efffffffffbfffffffeg47/eg35/afffbg1",
  "84/bg16/efffbg13/bbg16/eg36/bffbfabg20/bg11/"]

/-- Packed bitset 14 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask14 : Nat := sunMask% [
  "g38/eg29/eg41/eg17/eg11/eg23/bfbg10/bbg13/bffbg26/bg23/bfbfffffffffbffbbg13/bfbfbfbg35",
  "/eg47/bg23/bfffffefffffag17/bfffffag161/efffffffeg17/ag47/bfffffffffeg17/ag23/bg17/aff",
  "fbg13/efffbfbg41/bg17/afffbfffffffeg23/bfffbg879/ag41/eg30/bg29/bg29/bg10/eg11/eg11/eg",
  "23/eg51/efeg11/eg37/bfffeg17/eg11/efbfffeg61/bg184/bffffabg28/bbffffeg11/eg48/bg10/bg1",
  "1/eg11/efffbfebffffebffffffffbfebg44/bffbg28/eg21/bffbg164/bfffbfffffbg10/bbg43/bfffbg",
  "31/bffbbg13/bffbbfbffbg154/efffffffbfffag13/bg21/eg43/bfffffffffefbg15/bfffffbg161/eff",
  "fefffffffeg17/eg69/efffffefffffffeg15/eg157/efffefefbfffefffffffffefefbg33/eg13/bg13/e",
  "g13/bfbg15/efffffefffeg13/efffffefffffeg35/eg51/efffffeg17/efeg21/efffffffffbfffffffag",
  "65/eg17/afffbg184/bg14/bfefffbfeg11/ag17/eg27/bg13/abg20/bfafffbfefff"]

/-- Packed bitset 15 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask15 : Nat := sunMask% [
  "fffffffffefffffefffffeg89/eg66/bg43/bg23/bg11/bffbbg13/bfffbg37/eg17/eg29/ag23/bfffffe",
  "fffffbg17/bfffffbg161/eg25/efffffffffeg47/eg11/afafffag23/bg17/afffbg13/efffbg43/ag17/",
  "eg11/afffffag11/efffffbfffbg879/affffffag22/ag42/bg17/efffffbfffffeg11/eg16/bg11/eefff",
  "ffbg52/eeg34/bfffffaefffffeffffeeg36/bg21/ag65/bfffffbfffffffbg190/eg16/eg29/eeg70/eg1",
  "1/ebffefffbffffbg10/eg45/afffbg19/bffbffefeeg18/bfbffbbg163/bfffbg17/bfbg41/bfffbg31/b",
  "ffbbg13/bffbbg172/eg12/bg65/bg11/bg183/efffeg19/efffffeg39/eg29/eg13/efffffeg167/efffa",
  "fffbg13/efefbg33/efffffffffafffbg13/afffffbfffffffbfbg15/efbfffffffffbg159/eg65/eg17/e",
  "g17/eg188/ag16/efffffeg12/eg16/eg27/bffbg10/eeg11/effffffffbfffffbfffff"]

/-- Packed bitset 16 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask16 : Nat := sunMask% [
  "g318/eg17/eg29/eg221/eg35/eg47/eg17/eg1052/eg65/eg17/eg11/eg11/eg29/eg59/eg41/eg11/eg3",
  "29/eg47/eg671/eg59/eg506/eg17/eg17/eg47/eg62/efffffeffffffffeg47/effeg29/effeffefffffe",
  "g32/eg17/eg47/eg17/eg17/eg188/eg35/eg71/eg20/"]

/-- Packed bitset 17 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask17 : Nat := sunMask% [
  "fffffffff7g53/7g41/7fffff7g17/7fffff7g10/dfffff77ff7f57g52/777g13/7f7g17/57ffff577f7ff",
  "7g10/7fffffffff7fffffffff7fffff7g10/76fefffefeg33/7fffffefffffffeg23/efffeg11/effff7eg",
  "13/eg151/7fefffff6fefffefffdf6f7fff7fffffefffff7fffffffefffefffffff7f7f7fffff6fffffff6",
  "fffff6f7g27/6fff6g11/7g311/efefffffffffeg13/efffeg77/efffffffefffffefffefeg303/7g11/eg",
  "59/7g35/6fffffefffff7fffffeg151/6fff6fffff7feff7eg11/6fefffef6ff76g21/7f7g21/7g31/7f7f",
  "5fefff777fffffff7fffff7g23/7g11/7ff7g29/7g14/7g14/7ff7g26/7g16/dg11/d7efffdg11/dfffffd",
  "7g10/dfefffffff7fffffffdfefffffff7fffff7g14/7ff7fdfffffd7ff7ff7ff7ff7eg10/7g10/dffffff",
  "fff6g11/eg11/6g13/dfffffffff7f7g21/6f7g11/7g11/5fff6g11/eg19/5fefffffffffdfffffffeffff",
  "fefffdfeffff7efffffffffdg12/7ffff77eg17/efffffffff77ffff7feffff7ffffdg29/7fffff77ff7f7",
  "g45/7ff7g22/7g11/77ff6f77g22/7fffeff7g156/6g10/7ffffffefffff7g10/7g23/77g17/7g16/7ffff",
  "f76ffff7ffffffefffffeg11/7g29/efffff6fffdfffffdfefffffffffdg53/57efff5ffffff76ffff7eff",
  "f777fffff7fffffffff7g11/7g47/7fffff7g35/7g17/7g169/efffffeg11/eg11/eg53/eg17/eg11/eg17",
  "/eg153/dfffffffefefffefffdfefeg11/efffefffffffefffeg15/dg37/efffdg27/efffffff7fffff77f",
  "f6f77efffd7efffffffefdfffefffeg19/7f77ffff57efffffffeg19/77ffef5feffff7ffefdfeg37/6fff",
  "ffffff6fffffefeg39/7fffffffefffff7fffeg17/6fffffff6fff7fffffefffffffeg167/7f7feffff76f",
  "7fff6fffdfefffd76fffffffffdfffffffff7ff7g20/7f7g11/7f7fffdfefff57ffffdfffffdfeffff77ff",
  "fff6f7fffff"]

/-- Packed bitset 18 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask18 : Nat := sunMask% [
  "g312/efffffeg71/eg35/eg173/7g23/eg35/6g1211/7g23/7g11/7g32/7g14/7g14/7g59/7g83/7g11/7f",
  "ffff7g17/7g20/7g23/7g263/7g86/7ffeg29/eff7g1040/eg113/eg17/7ff7fffff7ffffffffeg68/7ffe",
  "ffffffff7g332/7g125/7fffff"]

/-- Packed bitset 19 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask19 : Nat := sunMask% [
  "g292/7g17/6fffffffeg47/eg23/efffeg11/effff7eg13/eg151/7fefffffefefffefffff6g11/eg35/7g",
  "15/7g27/efff6g11/7g1021/efffefffffffeff7eg13/efffeg89/eg19/7g35/7g32/7g29/7g59/7g36/eg",
  "46/7g11/7fffff7ffffffeg165/7feg17/eg11/eg64/7ffffffeg39/7fffff7fff7f7g71/7g12/7ffeg29/",
  "eff7g156/eg101/eg17/eg123/77efff7ffffff76fffffefffff7fffff7fffffffff7g11/7g53/7g519/ef",
  "ffefffffeg25/efffeg53/eg31/efffffff7fffffffff7f77effff7efffffffeg37/77ffffffffeg20/7ff",
  "ef7feffff7g44/6fffffffff6g47/7fffffffeg27/efffffff7fff7fffffeg175/7f7feg69/7g23/7g13/e",
  "fffff7fffff6f7fffff"]

/-- Packed bitset 20 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask20 : Nat := sunMask% [
  "g298/7g19/eg33/7g59/eg13/eg151/7fffffff6fefffefffdg13/eg13/efffefffffff7f7f7g19/7g45/7",
  "g1021/efffefffffffefffeg13/efffefefffeg83/eg19/7g35/7g47/7g17/7g61/dg11/dg17/dfeffffff",
  "f7fffffffdg33/7fdfffffdfffffffff7fffeg31/7g47/7g37/7g11/5g35/5feg27/dg17/dg37/efffffff",
  "ff7fffff7g11/dg29/7fffff7fff7f7g45/7g41/7f7g23/7fffeg159/7g77/7g23/7g17/eg11/7g47/efff",
  "ffffffdg53/5g19/efff7f7fffff7g585/dfffffffefefffeg19/efffeg11/eg15/dg41/dg63/efffffeff",
  "feg19/7g383/7f7feg15/dfefffffefffffffffdfffffffff7g37/7f7fffdfffff5g11/dfefffff7fffff6",
  "f7fffff"]

/-- Packed bitset 21 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask21 : Nat := sunMask% [
  "g292/7fffff7g19/eg71/efffeg17/eg13/eg169/dfff7fff7fffffeg13/efffeg31/6g45/7g311/eg125/",
  "efeg303/7g71/7g47/7g301/7g23/7g11/7g253/dg107/dg35/dfeg23/efffdfeg15/dg19/eg17/eg17/ef",
  "ffffffffdg129/eg29/eg159/7g23/7g53/7g23/6g17/eg11/7g47/efffffffffdg53/dg19/efffff7ffff",
  "f7g299/efffffeg23/eg53/eg17/eg29/eg161/eg13/eg11/eg15/eg15/dg37/efffdg63/efffffffffeg2",
  "9/eg31/efffeg469/"]

/-- Packed bitset 22 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask22 : Nat := sunMask% [
  "feeeffeeeefeeefeg16/eefeeeeefeefeefeeeeeffeeeffefeeefeefeefeffffffeeeeffeffffeffeefeee",
  "eeffffffffefeefefffefefeeefeeeeffefeeefeeeefffbbbbbg13/bbbfbbfffffffffbbbbbbbbbbfbbfbb",
  "bbbbg13/bffbbbfbbffbbbbbbbbbbfbbffffffbbffbfbbbbbbffffffbfbbbbfffffffbffbbbbbbbbbfbbbf",
  "baafffabaffafeefffaaaffaaafffefffffbaaaffaafaffaaeafffbaaffaffeffeaefffaffffffaeafffaa",
  "bffaffffffaaefffbbfffbafaffaabeffffeeffefaaffaaaaffeaaaffaaaafffaaaebaaaeebfaaeebfaaff",
  "bfffffffaaafbeafeebaafafbfbbbfbbffffffaeeebafbbfbbaaaebfaabfbeabaebaffeebfbbbfbbafeeba",
  "fffffffeeefeeaaebaeeeefefaafbaaaafffffffffefefffaaaffaaffffeffeffaaaaffeafaffaabffffba",
  "affafeeffebffffbfbbfffaabffaafbffbffffffebefffffffffbfaffaabaffag12/aaaffaaeefffabaabf",
  "aaaafaaaeabfaaaefafafffeffaabfaaaabaafaabaabaabfeaffbafeeefeefeabafbbbbbabaabaaaffbaab",
  "aabaaafebfbbfbbbffaebaabafbefefffeefaefaaaaabefaafbebbffbfaaffbaaeffbfbbfffbaaffbfffff",
  "ffaaffbaffffbaaaffbfaaffbaffffffaeffbafbffbbaaffbaaaffbaabffbfaaffbfffffffafffbabbffba",
  "fefffeeaffbaaaffbaaaffbag294/affabaaffaffeffefeffffbffffabbaffabafffababffbbfafffbafff",
  "ffeaffabaffffffaffabaafffbaaffbbbaffebfbffbbbaffebaaffabaffffffeffebaaffabeafffbag288/",
  "eeeeffaaafbaaaeabfaaaebaaaffbeffaefaaaaabaafbabaaaaabfbbbfbbfeeffeg12/aaaabffabfbaabaa",
  "faeeeeffbbbbbbafeebaebaabafefefeffffffbfbababaabbbabaeffaaaefeaaeefffaaffaaafffeffaffa",
  "aafefaafaefaabfeffaaeffag17/baabefaeefffeabaefaaaeeffbbbffbafaefaabaefafeeefeg12/aafff",
  "faaafbfaaafbebbffbfefafbeeaffbeffafbeafafbeafaffeaaafbfaaafbefeeffeaeefbefbbfbfaaafffa",
  "affbeabafbeffffffbfbfbfafafbeabefbeg18/eeeffeg145/ababffffabafaebbffaaebafaffbeffaabbf",
  "eeffeffaabafbbbbffeeffefefefefeeabfffbbbffeaabafaffbafbbbbbfaeg16/baafafeeefffabebafea",
  "abaffabbaaaeaffaaeabfaaeebfbaeebfeaffbeffeababbfbbbbfefbaaeeabfaaffbffeeefeaeeabafffbb",
  "fafeababbffbbabeabafaeebfbbfbbbafefbeffebbafeeefefbffbbaafabeg150/aabfbfaaffbabffbbfea",
  "bfbaafffbeffbbbbaabbbfafbbbababbbfaabfbffefffefefbfafbbbbbaabbbbaabfbeeffffeeg13/bfbea",
  "fbbbafefffeeebfbaaabbbaaebbbeg146/eefffaaefafaeefffaafbafeffbeffaebffeaebaffaefafaeebf",
  "feafbafeeefefeefbefbbfbffafebafabfbefbbfbbffeebfffffffffafbafffefefffffffbbfbbfaaeffff",
  "fffffaaabfbfbbbfaaeabfbaaebbeeffffffaabbaaaabbafeafbaaafbfaaafbbfeefffbffbbbfbbbbbbbbb",
  "bbabbfbbfbaabbeaeefffbbbbbafeefbefeeffffeefffafefbeeeeffaabbbbafaaffaaaafaeefeffaaaefa",
  "aaffffffbbfbeeeefeefaafafaaafffffffffeeefefffffffbbbffeaaafaaabffaabaaffaaeefffbfffbaf",
  "aefaebbafafeeefefaaefaaffafaaaabfaaaffbfaafffeffffffaaffbabbffbffffffaaaffbabfffbaaaff",
  "bfafffbaffffffaeffbafbffbbbaffbaaaffbfabfffafaffbfbbffbbffffbaabffbefeffffeaffbaaaffba",
  "aaffbaaaafbfaaafbaaaefbfaeafbafffffeffefbbaaffbaefeg10/aafbafeeffefffffffbbfbbaaafbaaa",
  "bfbaabafbaaaefbfbbffbbbfafbbebaffbffffffeaafbaaaafbeafafbfefeeffeeeefefeeeffeeeefeeeff",
  "feg12/efeefeeeeeffeeeffefeeefeeefefeffffffeeeefeeffffeefeffeefeeffffffffeffefeefeefefe",
  "fefeeeeefeeeeefeeefffeaaaeffeaaebaeeeeffaaaebafaffbeffaebaffffffafaebaafafbfeeeffeffef",
  "ffaeeebafbbffbaaaebaaabfbaabeefbaaeebfbfbfbbafaebaabaebafeeefefbffbbaaaebaaaafbaaafbbf",
  "afabbaaaeabfaaafbaaaffbeffffffaaafbaafaababbbbbfaaafbeffffffaeefbafbfbbbaaaabaafbfbaab",
  "aababbffbfbbbbbbafaefabbbbbbfeeefeeaaefaaefebaaaabbaaaaebfeefefeaaeabfffffffaffffeffab",
  "baaaaabaafafbaaaaabfaaaffaffffffaeefbafbbbfbaaabbaaabfbbfbaebeabeeffffffffafaebaefeefe",
  "fefefeeafebaaaaabaaaafba"]

/-- Packed bitset 23 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask23 : Nat := sunMask% [
  "feeeffeeeefeeefeg16/eefeeeeefeefeefeeeeeffeeeffefeeefeefeefeffffffeeeeffeffffeffeefeee",
  "eeffffffffefeefefffefefeeefeeeeffefeeefeeeefffbbbbbg13/bbbfbbfffffffffbbbbbbbbbbfbbfbb",
  "bbbbg13/bffbbbfbbfbbbbbbbbbbbfbbffffffbbffbfbbbbbbffffffbfbbbbfffffffbbfbbbbbbbbbbbbbf",
  "baafffabaffafaefffaaaffaaafffefffffbaaaffaafaffaaaafffbaaffaffeffeaefffaffffffaaafffaa",
  "bffaffffffaaefffbbbffbafaffaabaffffeeffefaaffaaaaffeaaaffaaaafbfaaaebaaaeebfaaaebfaaff",
  "bfffffffaaafbaafaebaafafbfbbbfbbffffffaeeebafbbfbbaaaebfaabfbeabaebaffeebfbbbfbbafaeba",
  "fffffffeeefeeaaebaeeeefefaafbaaaafffffffffefefffaaaffaaffffeffaffaaaaffaafaffaabffffba",
  "affafeeffebffffbfbbfffaabffaafbffbffffffabefffffffffbfaffaabaffag12/aaaffaaaafffabaabf",
  "aaaafaaaeabfaaaefafaffbeffaabfaaaabaafaabaabaabfaaffbafeeefeafeabafbbbbbabaabaaabfbaab",
  "aabaaafebfbbfbbbffaebaabafbefefffeefaefaaaaabebaabbebbffbfaaffbaaaffbfbbfffbaaffbfffff",
  "ffaaffbaffffbaaaffbfaaffbaffffffaeffbafbffbbaaffbaaaffbaabffbfaaffbfffffffafffbabbffba",
  "fefffeeaffbaaaffbaaaffbag294/affabaaffabfeffefeffffbffffabbaffabafffababffbbfafffbafff",
  "ffeaffabaffffffaffabaafffbaaffbbbaffebfbffbbbaffebaaffabaffffffeffebaaffabeafffbag288/",
  "eeeeffaaafbaaaeabfaaaebaaaffbeffaafaaaaabaafbabaaaaabfbbbfbbfeeffeg12/aaaabffabfbaabaa",
  "faeeeeffbbbbbbafaebaabaabafefefeffffffbfbababaabbbabaeffaaaefaaaeefffaaffaaafffeffaffa",
  "aafefaafaefaabfeffaaaffag17/baabefaeefffeabaefaaaeeffbbbffbafaefaabaefafeeefeg12/aafff",
  "faaafbfaaafbebbffbfafafbeaaffbeffafbeafafbeafaffeaaafbfaaafbefeeffeaeefbefbbfbfaaafbfa",
  "abfbeabafbeffffffbbbfbfafafbeabafbeg18/eeeffeg145/ababffffabafaebbffaaebafaffbeffaabbf",
  "eeffeffaabafbbbbffeeffefefefefeeabffbbbbffaaabafaffbafbbbbbfaeg16/baafafeeefffabebafaa",
  "abafbabbaaaeaffaaeabfaaeabfbaeebfaaffbeffeababbfbbbbfefbaaaeabfaaffbffeeefeaeeabafbfbb",
  "fafeababbffbbabeabafaeebfbbfbbbafefbefbebbafeeefefbffbbaafabeg150/aabbbfaaffbabbfbbfaa",
  "bfbaafffbeffbbbbaabbbfafbbbababbbfaabfbffefffefefbfafbbbbbaabbbbaabfbeeffffeeg13/bfbea",
  "fbbbafefffeeabfbaaabbbaaabbbeg146/eefffaaefafaeebffaafbafaffbeffaebffaaebaffaefafaaebf",
  "faafbafeeefefeefbafbbfbffafebafabfbefbbfbbffeebfffffffffafbafffefefffffffbbfbbfaaebfff",
  "fffffaaabfbfbbbfaaeabfbaaebbeeffffffaabbaaaabbafaafbaaafbfaaafbbfeefffbffbbbfbbbbbbbbb",
  "bbabbfbbbbaabbaaeefffbbbbbafaefbefeeffffeefffafefbeeeeffaabbbbafaaffaaaafaeefeffaaaefa",
  "aaffffffbbfbeeeefeafaafafaaafffffffffeeefefffffffbbbffaaaafaaabffaabaaffaaeeffbbbffbaf",
  "aefaabbafafeeefefaaefaaffafaaaabfaaaffbfaafffaffffffaaffbabbffbffffffaaaffbabfffbaaaff",
  "bfabffbaffffffaeffbafbffbbbaffbaaaffbfabfffafaffbfbbffbbffffbaabffbefeffffeaffbaaaffba",
  "aaffbaaaafbfaaafbaaaefbfaaafbafffffeffafbbaaffbaefeg10/aafbafeeffefffffffbbfbbaaafbaaa",
  "bfbaabafbaaaefbfbbffbbbfafbbabafbbffffffeaafbaaaafbeafafbfefeeffeeeefefeeeffeeeefeeeff",
  "feg12/efeefeeeeeffeeeffefeeefeeefefeffffffeeeefeeffffeefeffeefeeffffffffeffefeefeefefe",
  "fefeeeeefeeeeefeeefffeaaaebfaaaebaeeeeffaaaebafaffbeffaebaffffffafaebaafafbfeeeffeffef",
  "ffaeeebafbbfbbaaaebaaabfbaabaefbaaeebfbbbfbbafaebaabaebafeeefefbffbbaaaebaaaafbaaafbbf",
  "afabbaaaeabfaaafbaaaffbeffffffaaafbaafaababbbbbfaaafbaffffffaeefbafbbbbbaaaabaafbfbaab",
  "aababbffbfbbbbbbafaebabbbbbbfeeefeeaaebaaafabaaaabbaaaaabfeefefeaaeabfffffffafffbeffab",
  "baaaaabaafafbaaaaabfaaafbaffffffaeefbafbbbbbaaabbaaabfbbfbaabeabeeffffffffafaebaefeefe",
  "fefefeeafebaaaaabaaaabba"]

/-- Packed bitset 24 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask24 : Nat := sunMask% [
  "g32/efffffeg11/eg17/eg29/eg23/efffffeg11/eg158/ag11/ag12/bffffaffffffbg17/effffag17/eg",
  "12/bffffbg17/efffffbfffffeaffffag10/bg11/bg15/bg11/bfbfffbg14/bg14/bg13/bfffbffbg23/bg",
  "10/bbg20/effbffffffffefffbfag27/bffffbg14/bfffffffffefeg39/bg17/afefbffffffbg10/bfbfff",
  "faffffffefeffffffffbffffffeffffaffbfbg12/affffffafffbfffffffffbfbg13/efeffaffafbeffeff",
  "eg443/ebg10/efffffffffbg14/bffbfffffffbffffffbffbfag17/ag12/bfffffbg22/afffbfeg302/afb",
  "effffffffaffeffffffffeffffffffeffffffffabbfffbg29/bg25/bg12/eg11/efffbbfffffffffeffeg2",
  "0/effffffffeg14/eg32/eg32/effeg41/eg47/eg231/bffffafbg11/bfffeg17/eg11/ebffffbfbg45/ef",
  "ffffffbfffabbfffffbfffffffffefffbfffffffeg11/ebffbffbffffffffbffbg14/bfebg28/eg36/bg16",
  "3/eg59/eg17/eg53/eg152/effbffffffffeg13/bg21/eg19/bg23/bg11/bg43/affbffffbg12/bg14/afb",
  "g15/bffbg16/bg65/efffefffffffeffeg65/eg47/eeffffeg155/eefffbg17/bffffffag17/bg16/bg12/",
  "effffffeg15/bg18/afffffeefffbfffffffffeffeffffffffeg29/efffffeg14/eg24/efeg26/effffffe",
  "feffeeffffeffffffffaffaffffffffafbfffffffffefbg33/efffffbg11/bg11/efbfffffffffbfbfffff",
  "ffffeffeffffffffafbaffefbag156/bffbg16/efffbfabfaffffffafaffffffffbffffffafeffbg14/bff",
  "bffffffafeg26/eefffffffabffefeffe"]

/-- Packed bitset 25 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask25 : Nat := sunMask% [
  "g50/eg17/eg53/efffffeg11/eg158/bg29/bg89/bffffffeffffbg22/bg15/bg17/bg29/bg13/bg30/bg1",
  "1/bg20/effbffffffffefffbfbg47/bg51/bg19/effffffffbg10/bffffffbg17/bg40/bg11/bg15/effbf",
  "fefffffeg919/bg59/bg24/eg14/effeg20/eg23/eg32/eg32/eg324/bg40/eg11/eg53/eg11/ag17/efff",
  "bfffffffeg12/bg34/eg66/bg163/eg77/eg53/eg152/eg11/eg79/bg11/bg43/affbg17/bg52/bg69/eg1",
  "25/eg160/eeg21/bg54/eg22/bg24/eg14/effeffffffffeg29/efffffeg68/effffffffeffeg17/efffff",
  "fffbfbg63/bg13/bfffffffffbg14/effffffffbfbafffffag156/bffbg20/bfbffbffffffffbffffffffb",
  "g26/bffbffffffbg37/bbffffffff"]

/-- Packed bitset 26 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask26 : Nat := sunMask% [
  "g32/eg17/eg17/eg29/eg23/efffffeg11/eg213/eg71/eg43/bg17/bg29/bg13/bg42/bg23/bg14/bg47/",
  "bg11/eg39/bg28/bg10/bffffffbg17/bg16/bg12/bg10/bg27/effbffeg881/eg11/effeg28/bg33/bg25",
  "/bg12/eg11/eg14/eg23/eg56/eg32/eg44/eg47/eg250/bg21/eg11/eg53/eg11/afbfffffbfffffffffe",
  "g11/eg12/bg14/bg19/eg29/eg36/bg223/eg224/effbg88/bg11/bg64/bg14/eg37/bg77/effeg113/eef",
  "fffeg296/eg11/eg29/efffffeg14/eg26/eg26/effffffffeffefffffeffffffffaffbg20/efbg63/efbf",
  "ffffffffbg11/effeffffffffafbafffffbg183/bfbffffffbg10/bg29/bffffffbg38/bffffffff"]

/-- Packed bitset 27 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask27 : Nat := sunMask% [
  "g38/eg11/eg17/eg53/efffffeg11/eg213/eg35/bg35/bg15/bg27/bg17/bg29/bg13/bg81/ag47/bffff",
  "fffffeg41/bg39/bg65/bg11/bg15/efffffeg507/bffbg38/bg26/bg304/afbfffffffffeg11/eg108/bb",
  "fffffffffeg23/eg89/eg329/eg35/eg11/eg53/eg11/bg17/eg11/eg12/bg34/eg515/eg11/eg79/bg11/",
  "bg64/bg14/eg17/bffbg16/bg77/eg419/eg11/eg29/efffffeg77/eg17/eg91/bg21/eg11/afbfffffbg1",
  "84/bg56/bg38/bffffffff"]

/-- Packed bitset 28 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask28 : Nat := sunMask% [
  "g68/eg53/efffffeg11/eg183/bg11/bg53/bg35/ag27/bg15/bg11/bfbfffbg29/bg13/bfffbg37/bg21/",
  "eg17/bg47/bfffffffffeg41/bg17/afefbg17/bfbg59/afffbg11/bg15/efffffefffffeg917/efbg59/b",
  "g28/bbfffffffffeg23/eg89/eg324/bffffag35/eg11/eg53/eg11/bg17/efffbfffffffeg11/ebg34/eg",
  "66/bg448/eg11/eg13/bg65/bg11/bg43/affbffffbg27/bfbg35/bg65/efffefffffffeg117/eg161/eg2",
  "1/bg61/eg15/bg25/efffbfffffffffeg11/eg35/eg39/eg35/efefffeg13/eg11/afbfffffffffeg35/eg",
  "17/bg13/bfffffffffbg11/eg11/afbg163/bffbg80/bg38/bffffffff"]

/-- Packed bitset 29 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask29 : Nat := sunMask% [
  "g32/eeffffeefffffeffefeeffefefffffffffefeg39/effeg10/efffefefffffeeffefeg155/effffffff",
  "fefeffeg18/efefffafbfffbfaffeffffffaffffeg14/bffeg12/bfffffefeffeffffffffeffeffffffffb",
  "fffbg15/bbffffffbg19/bfffffffffbfbfbfbfbfbfffffffbffffbfffffbffffffffbg56/bg20/effbg14",
  "/ag32/bg14/bg23/effbg26/eg26/bg10/bfffaffaffefffffefffffffbag11/afffffbg11/affffbg15/e",
  "fbg18/bffeffffffffeg10/bg30/ag12/afffbaffffffaffffag17/affffbg13/ag21/baefffbg304/eg13",
  "/eg15/afbfffeffbffbfffffffaffffffbffbfag17/efffbg13/bbffffeg15/efafffbfffffffeg296/bfb",
  "fffffffffeg11/effffffffeg10/bfffbfbg27/bg23/efbeg11/eg26/eeg22/effffffffeg35/bg11/eg14",
  "/bg20/eg36/effffeg17/effffffefffffeg16/eg17/eg18/effffeg183/ebfffffffffeg11/bfbfffeffe",
  "g14/effeffffffffeg20/eg32/efffffffbeffaebfffffbfffffffffeaffffffffbfeg12/eg10/efffbfeb",
  "ffbg13/eg20/bg20/eg20/bg452/befbg20/eeg10/eeffffeeg42/bg15/bfbbg21/eg31/bfffffffffafff",
  "fffffefffffeg17/bffbfbg14/bffbfffeg10/bfffaffffbg27/bfbg18/efeffeg65/eg18/effffeg14/ef",
  "feffffffffeffeg296/eeg10/effeg26/efffffeffeg11/eg41/eg14/eefeffeefffffffeffffffffaeg22",
  "/aebg75/eeg10/eg11/aebfffffbg19/ag23/eg13/bfbfffffffafffffffffbfffffffffbfffffffbg13/e",
  "g29/bfffbg34/bffffeafaefefffafffffafeffaffffffffeffbg17/bffffbg13/efeefeg11/eeffebfefe",
  "afbefeffe"]

/-- Packed bitset 30 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask30 : Nat := sunMask% [
  "g32/eg17/eg17/eg53/efffffeg11/eg165/effffeg26/bfffffafffffffffeffffeg14/bffeg32/effeff",
  "ffffffbg27/bg19/bg17/bg29/bg56/bg23/bg14/bg47/bg80/bg10/bfffbffbg17/bg29/bg41/bg467/eg",
  "24/bffbfffffffbg11/eg21/bg14/bg22/afffbfffffffeg320/eg19/bg33/bg25/bg12/eg107/eg35/eg4",
  "1/eg47/eg17/eg230/bfbg21/eg11/eg53/efffffffbfffafbfffffbfffffffffebffffffffbg29/bg538/",
  "bg82/bg17/bg64/bg14/eg37/bg75/effffeg65/eg53/eg296/eg41/efffffeg14/eg62/effffffffeffff",
  "ffffeg23/afbg87/eg11/afbg184/bfffffbfbffffffafffffffeffbffffffffeg20/bg35/eefffffffebf",
  "fffffff"]

/-- Packed bitset 31 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask31 : Nat := sunMask% [
  "g32/eg17/efffffeg11/eg53/efffffefffffefffffeg165/eg23/eg13/efffffffffeg55/eg39/bg19/bg",
  "17/bg29/bg95/bg101/eg37/bfffbg19/bg565/bffbg412/eg19/bg33/bg499/bg23/bg95/bfffffbg16/b",
  "ffffffffbg35/bg615/bg17/bg64/bg14/eg113/eg121/eg341/efffffeg71/efffffeg41/efbg87/eg11/",
  "afbg25/ag37/bfbfffffffefffffffffbg17/bg82/bfffffbffffffffafffffafeg11/eg25/bg31/efffbf",
  "fffbffffffff"]

/-- Packed bitset 32 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask32 : Nat := sunMask% [
  "g32/eg12/effffeeffffeg54/eg10/efffffefffffeeffffeg165/eg29/efffffffefffffffffeg41/eg13",
  "/eg39/bg19/bg17/bg29/bg95/ag47/bg91/bfffbg19/bg35/bg103/afffbg35/bg13/bg21/bfffffbg340",
  "/eg47/bg14/bg20/eg334/eg53/bg219/eg29/efffffeg53/eg189/bg23/bg95/bfffffbg16/bffffffffb",
  "g602/efffffeg42/bg17/bg22/eg56/eg113/eg89/eg19/eg479/bg78/eg10/eg11/aebg25/ag37/bfbfff",
  "ffffeg27/bg13/eg73/eaffffffffefffffafeg51/eg17/effebffffbffffffff"]

/-- Packed bitset 33 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask33 : Nat := sunMask% [
  "g32/efffffeg11/eg17/eg53/efffffefffffefffffeg155/efffffffffefeg35/afffffffffag19/bg15/",
  "bg19/eg11/bfffbg15/bfffffffbg19/bg17/bfffffffffbg19/bg95/ag47/bg91/bfffbg73/bg529/bffb",
  "g23/bg14/bg331/bfbfffffffffeg11/eg53/bg65/eg23/eg71/bg347/eg11/bfbfffeg17/eg11/eg53/ef",
  "ffffffbfffafbg15/ebffffffffbfeg47/eg601/bg17/bg64/bg14/eg17/bffbg16/bg75/efeg419/eg11/",
  "eg29/efffffeg77/eg17/ag23/bg89/eg11/afbfffffbg19/ag23/eg13/bfffffffffag27/bg87/ebffeff",
  "fffefffffefeg11/eg57/efffbffffbffffefff"]

/-- Packed bitset 34 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask34 : Nat := sunMask% [
  "g32/efffffeefffffefffeefffefeffffeffffeffeg14/eg23/effefffffffffeeeffefefffffeeffffeg2",
  "1/bg15/bffbbbg26/bffbbg13/bbg16/bbbg25/bfbbbbbg14/bafffffffffbfbfffabg11/bbfffffffffef",
  "efffbfafffffffffeg18/bbg15/bfffffeg13/efffffefffbfbfffbg12/affbfffffffaffeffaag11/aeff",
  "feffeg20/aefebg13/abffffffeeg28/eeffefeebffffffffeeg23/ag17/ag47/bg47/bg34/effffffffbf",
  "febg19/bffeffffffffbg21/bfbg17/bffffffffeg29/effbfffffffbg18/eg10/eeffffafffbfffffffbf",
  "ffbg13/bfffffffffbg31/efffbg335/bffffbg14/bfffbg25/bffffffffbbg13/bfffbg19/bfffffbg300",
  "/eeg11/aeg10/effffefffffffefffeefffffbfbffeg23/bbg16/bbg16/efeg11/efffeeg10/eaeg10/aff",
  "ffeffffffeffffeg13/eg40/ag11/bg17/eeg15/eg11/eg10/efeg11/efffffefffefffffeeefffefeg27/",
  "efffffffeg204/eg10/eeg10/effffeeffffffeg10/effffefefffefeg51/eeg10/eeg17/eabfffffffbfe",
  "efffeg32/bffffefffefeg14/bbffffffefbg13/bg21/bfbaffbg446/efeg27/efffffffefffefeffffffb",
  "ffefefffeg26/bg17/bg20/efeg26/bfbeg26/eeffffaffffffeffffbffbg15/bbfffffbafffffffffbbff",
  "faffeg20/eeg18/abffffffffbfbfffeeg11/eeg45/abbfffffabfffffffffbffffeg19/efffbffbfffbg3",
  "00/eg11/eeg28/eeffffeffffffeg47/eg11/eg10/eeg28/bg24/effffeg41/eg11/bffffffeg10/eeffff",
  "fffffeaebg15/bfbfffffffafafffbg12/aafffeg11/afbfbfffffffaeffbg13/afffffffaabfffffffbbb",
  "g18/effffeeg38/bfffffffffbfffeaffffffffeeefffefeg27/ag23/eg12/efeffeffebfbbfbffbaefff"]

/-- Packed bitset 35 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask35 : Nat := sunMask% [
  "g38/eefffffeffffefffeg11/eg41/effeg10/efffefefffffeeffffeg155/eg11/bg27/efffffbfafffff",
  "ffffeg19/bg15/bfffffeg23/bfbfffbg15/bg153/bg17/ag47/bg91/bfffbg73/bg502/bg14/bg38/bg14",
  "/bg23/bfffffbg313/bg11/eg23/bg78/effffeg11/aeg22/eg71/bg336/eg28/eg17/eg65/eg11/eg17/e",
  "ag122/bg452/eg35/eg48/bg17/bg22/eg28/bg27/efffffag11/bffbg16/bg17/bfffeg143/eg19/eg311",
  "/eg42/effffeg77/eeg28/bg24/eg58/bg17/eg11/aebg15/bfbfffffffefbg21/eg13/bfffffffffag26/",
  "bbg33/eg53/eaffffffffefefffefeg51/eg17/efffbfbffbffffefff"]

/-- Packed bitset 36 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask36 : Nat := sunMask% [
  "g32/eg12/efffeefffefeg27/eg23/effefffffffffeefffefefffffeeffffeg171/eg23/efffffffeffff",
  "fffffeg41/eg13/eg39/bfffffbbg11/bg28/bg18/bg78/eg17/ag47/bg47/bg43/bfffbg19/bg35/bg17/",
  "bg49/bg35/afffbfffffffbfffbg23/bg391/bg38/bg14/bg23/bg348/eefffffbfbffeg24/bg16/bg17/e",
  "g47/eg25/eg52/bg34/eg22/eg29/eeffffeg29/eg248/eg17/eg89/bffffffffbfeg42/eg68/bg492/efe",
  "g42/bg17/bg49/bg29/efffffag11/bffbg98/eg59/eg23/eg19/eg497/eg53/bffffffeg10/eg10/eaebg",
  "25/afffffbg17/eg13/bfbfffffffbg17/effffffffbbg73/bg13/eaffffffffeeefffefeg51/eg17/effe",
  "bfbbfbffffffff"]

/-- Packed bitset 37 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask37 : Nat := sunMask% [
  "g45/effffffffefeg27/eg23/effeg10/eeffefefffffeeffffeg195/efffffffefffffffffeg41/eg42/b",
  "ffbfffffffeffeg16/eg27/ag17/abffffffeeg28/efffefefbffffffffeeg23/bg17/eg47/bg47/bg130/",
  "eg76/bfffbfffffffbg17/bg381/bg58/bg358/bg28/effffffbfbg45/bg16/eg17/eeg23/bg83/bg34/eg",
  "22/eg19/efffeffffffeffffefeg27/efffffffeg216/eg23/eg17/eg89/bg11/eg62/bfffffffeg39/beg",
  "491/efeg146/ag11/bffbg41/eg20/eg31/bg17/eg45/ebbfffffebfffffffffbffffeg19/efffbffbfffb",
  "g456/bg24/eg46/eg11/bg17/eefffffffffeaebg25/efbfffbg29/afbfbfffffffbg17/ag17/bbbg23/eg",
  "39/bfffffffffbfffeaffffffffeeffffefeg27/ag23/eg12/efeffefffbfbbfbffbaefff"]

/-- Packed bitset 38 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask38 : Nat := sunMask% [
  "g45/eg20/effeg14/eg23/effeg10/eeffefefffffeeffffeg154/bbg11/bg16/bg10/efffffffefffffff",
  "ffeg18/bg16/bfffffeg23/bfbfffbg12/bffbg26/bg28/bg17/bbg44/bg33/bg17/eg47/bg47/bg43/bg7",
  "7/bffffffffeg32/bg26/eg10/eeffffag11/bg63/bg335/bg58/bg358/beg10/effffefffffffefffefff",
  "fffbg64/efeg15/eeg11/bg28/eg13/eg40/ag11/bg17/eeg15/eg22/eg13/efffffefffeffffffeffffef",
  "eg27/efffffffeg216/eg23/eg23/eg83/bbg10/eg47/eg14/bfffffffeg15/bg21/bfbfffbg502/efffeg",
  "67/eg57/effffag11/bffbg15/bbfffffbg10/bbfffaffeg20/eeg18/bbg10/bg17/eg45/abbfffffeg10/",
  "bffffeg19/efffbffbfffbg456/bg24/eg46/eg11/bg17/eeg38/efbg21/eg11/afbg10/eg16/afffffffa",
  "eg34/eg53/eaffffffffeeffffefeg27/ag23/eg12/effffefffbfbfffffbaefff"]

/-- Packed bitset 39 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask39 : Nat := sunMask% [
  "fffffffefeffeeg22/efeefffffffffeefffeeg12/eeffffffffeeffffeg11/eeg10/efeefffffefffeeef",
  "feeeffffeeeffffeg23/bfbg10/bbfbbbbg26/bffbbfffffffbfbbbfbbbfbfffffffbfffbfbbbfffffffff",
  "bffbbffffffffbffffbbbbbg14/beg11/ag15/aag10/eefffffaafffffffffeeg10/aeaffffag10/aaffff",
  "bfffffefafffbbfffffeeffffaafffbbbfffbaag10/bffbfffffffffefbg14/bag11/effffbbg11/efbfff",
  "fffffbafbffbbg13/bfffbfffffeg11/effffbafffffeffffbafbg13/efefffffeg15/efafffffffffeg37",
  "/bfffffffffeg11/bfafffag17/afafffbg12/affffaeffbg17/bfaag16/eag10/efffbfffffffabffbfaa",
  "ffbfffffffaaffbfbbffffffffbfafffbffeg17/affbg872/aafbffaeabfffaebfffffffffeffffaag10/e",
  "effffbbg23/abg15/efffffbfbfffffebffffebffefeg10/babffaabbffffffffaaefffaeeffffag11/eff",
  "ffeg41/eg23/bbg12/effffeeg15/eg11/aafbffbffbfffafbfffffffffefffffag10/eefffffag11/efbf",
  "ffffffffaffffbffbg26/bffbg178/effffefffffeeg15/eeg16/eeg10/eeefffffffffeeg36/efffeefff",
  "feg12/eg11/eabfafefbfffeebfffffffffebg14/eg17/efeeffffffffafebbfbfffbg11/bfffffffefeg1",
  "9/bfbffabg158/effbfbffbbfffbfbg10/bbfaabg15/eabg21/abbfbfaaffbfffffffeg17/affbbffeffff",
  "efbfbfffffffbfbbbg152/aeefffbffffffag13/bg20/eag10/eefbffffffffefffffeg14/bfffffffffaf",
  "bg14/bbfffffbeg16/bfffeefeffffbg28/effffeag10/bffbbffffffffbbbbffbbfbffffffffbg10/effe",
  "fffffeg14/eefefffeg12/eeffeffeffffeeg14/efeeg38/efffffeg23/efeeg16/efffeffeg164/afffbf",
  "ffffbg11/bfag41/afffbfeg11/afffffbfffffbfffbfeg11/efffbfafffffffffbfffffffffeeg10/eeg2",
  "6/effeffefefffffffffeffeffffffffefeg15/eg11/effeffeffefffffeffffffffefeeg20/eeeeffffae",
  "bg31/eeg22/eeffffaebfbfffffffeeffbfbfbfffffffffaffebffeeeffffffffaeaebfbfbfbfffffffffa",
  "fbfabffffffafbg13/eeg17/abg10/eefbfffffffaaafffafffbfffffffbbffbfffffffbfafffbbfbbfffe",
  "effeaeg10/aabbffffffffeffffaaeabg15/effffaeaffffffffeeeeffeeefffffffffaeefbg13/aag10/b",
  "bg10/efeebfeffefffefeffeaffbfbbffffbfefbf"]

/-- Packed bitset 40 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask40 : Nat := sunMask% [
  "g38/eeg28/eeg40/eeg10/eeffffeg11/eg23/bfbg11/bg61/bfffbfbfbfffffffffbffbbg13/bfbbbg109",
  "/bfffffefffffbg17/bfffffbg15/bg11/bg15/ag17/bg11/eg17/bg13/bfffbfffffeg11/efffffeg11/e",
  "fbg21/eg17/ag47/bfffffffffeg35/bfffffbg17/afffbg17/bfbg59/afffbg11/bg903/afbffffabfffa",
  "g29/efffffbg54/ebfffffbffffeg17/bg10/eeg10/ag11/eg71/bg17/eeg30/bfffffbfffeg11/efffffe",
  "g11/efffffeg11/eg49/bg189/eg17/eg17/eg11/eeg52/eg17/eg11/efbfbfffffffefbfffffffffebg76",
  "/eg19/bfbffabg447/eeg10/ag13/bg21/eg43/bfffffffffafbg21/beg20/effeffffbg45/bg19/bg21/e",
  "g23/effeg16/efffefffffffeg17/eg69/eg331/eeg10/eg27/effeffffeg51/effeg11/effffffffefeeg",
  "22/eeffffafbg63/bg31/bfffeg19/bg160/bg16/efffffeeffffffffefeg15/bfeg27/bg11/efeeg14/ef",
  "ffffbfffffbfefff"]

/-- Packed bitset 41 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask41 : Nat := sunMask% [
  "g38/eeg10/eg17/eeg40/eeg10/efffffeg11/eg213/eg29/efffffbfffffeg23/bfffffbg15/bg27/bg17",
  "/bg29/bg95/ag47/bfffffffffeg35/bg45/bg77/bg903/afbfffffffffbg11/eg23/bg78/eg16/eeg22/e",
  "g71/bg17/eg347/eg17/eg11/eeg52/eg17/eg11/eabg57/eeg40/eg19/bfbfffbg448/eg102/bg22/eg28",
  "/bg45/bg19/bg21/eg43/eg99/eg19/eg311/eg42/effffeg54/eg22/eeg28/bg83/bg17/eg11/aebg15/b",
  "fbfffffffffbg35/bg11/eg57/efeg11/ebg40/eaffffffffefeg17/eg39/efeeg14/eg13/efff"]

/-- Packed bitset 42 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask42 : Nat := sunMask% [
  "g38/eeg28/eeg14/eg11/eg11/effeg10/eeffefefffffeeffffeg37/bffbbbg26/bffbg14/bbg16/bbbg2",
  "7/bbbbbg14/bg40/eeg17/eg17/bg10/eeffffbfffffeg12/eg10/bfffffbbg11/bffbg26/bg47/bg96/ag",
  "47/bg21/bg23/bfbg16/eg26/bg19/eg29/bg27/bffffffffeg893/eeg12/eg10/effffeg11/effffffbg4",
  "0/eg13/ebffffffffefeg15/eeg10/eaeg94/bg17/eeg28/eg23/efffffeg10/effffffeg11/eg240/eg15",
  "/eeg17/eg10/eeeg51/eeg17/eg11/eabg10/eg10/eg35/eg15/bg45/bfbfffbg446/eg59/eg44/bg22/eg",
  "16/bg40/effffeg11/bffbg15/bbg21/effeg20/eeg18/eg29/eg45/eg23/eg19/eg468/eg75/effffffbg",
  "17/eg17/bg11/afbg45/bg10/eg16/ag38/efffeg11/efbg39/aeaffffffffeeffffefefffffffffbeeg15",
  "/abg22/effefffffffffeffffeeffbfbfffffbfefff"]

/-- Packed bitset 43 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask43 : Nat := sunMask% [
  "fffffffffeg28/eg10/eg18/eefffffffffeg17/eg12/eefffffefffffffffeeg11/eg25/bg11/bg31/bff",
  "bffffffffbfbffffbg10/bfffffbbbfffffffffbffbbffffffffbffffbbbbbg14/bg40/eg18/eg10/aeg22",
  "/bfffffefffffbbfffffeg10/bbffffbag186/eg57/eg11/bfafffag17/afeg16/bffffbfffbg17/bfbbg4",
  "0/affffffbg28/ag24/ag876/effffffbbffffeg16/ag41/abg29/ebfffffbffffeg10/bbbfffbbg10/eeg",
  "93/bbg12/effffeeg28/efffffffbg21/ag10/eg18/eg11/affffbg29/bffbg190/eg15/eeg28/eeg10/ee",
  "g36/efffffffffeg12/eg11/ebffffffbffffebfffffffffeg45/afeg27/efeg19/bfbfffbg163/bfffbff",
  "fffbg11/bfbg41/bbfffffbg28/bffbbg203/bg65/bg11/bg14/bfffffffeg160/eg29/eg39/eg29/efeg1",
  "7/efffeg171/bfffffbg11/bg43/eg17/eg15/bg17/bg178/ebg55/eeg16/eeffffbfbfffffffffafffbff",
  "feg15/bg162/bfbg16/effffaefffffffffeefeg14/beeg16/bg10/bbg10/efeefffffefffefeffefffffb",
  "bffffbfefff"]

/-- Packed bitset 44 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask44 : Nat := sunMask% [
  "fffffffa6232fbf333eaf2bfef62f2ea7f32ff63f3eaf232eef676fae232ef63f2fae23aff733fea6f32fb",
  "fbbbef62f2ffffffeb763fea7632fbf333faeabaea6f32ea6a32ff62f2fffffffb3b33bb3b3ffbfbbfbb7b",
  "3fbb7f3ffb3bf3bb3bf3bf3b37fbfb3ffffffffbbb33fb3f73fb3b33bbbbbbbf7f73ffffffbbbfffbb3f33",
  "ff7f77bf3b33bb3f73bb3b37bb3ff3fffffffa2332ff3333fbf7bfaa2733aa6f32faabffaa2333aa7336ea",
  "a333af2bf2faf332fbf3ffaeabbafbabbfae6373ffffffbb333fef77f6bb7333faf332ae2f32ab2f32ba23",
  "f2fffffffa6232ff7777ebf2bfffffffeeff76fa6ff3aa6272aa7336fbe2f2af6272fa6232ff73b3aa63bf",
  "abeafaaf6272ffffffab723faa7632bb7333aa6fb2aa6f33ab6632ba62f2ffffffff2632bb3777eaf6bfbf",
  "37f3aa6f32fe67f7aaa632fa7e36eae633ff267afb3733fb3773aa3f32afaebeae6672ffffffabbebfaa36",
  "32bb3733aa2632bb3f33aa3732fefefefffffffe7676ff7777eef6fffe767fee7f76fe77fffefefeef7676",
  "eef676ef76f6fefffeff7777ee7f76effefefe7676ffffffff77fffe7676ff7777ee7676eefff7ee7676fe",
  "f6f6fffffffb2233bb3333fbf2bfffffffab6ff3fb2ff7efa233ef7677eba2b3af2273fb33f3fbb33fef6f",
  "77abaafbaf72f3ffffffabbabffb37b3bb33f3abf23fabff33eb2233bb22f3ffffffff3333bfbbfffef2bf",
  "fff777ae6f32ff23f3aea232ffffffeea732ff2f72ff2272ff3733ae2f32afffbaae6272ffffffff7f7fae",
  "36f3bf3333ffffffbf3f33ae223abe22f2g13/bbb3beff2bfea223aea6f3ffaabfbefa23aea32befbb33bf",
  "fffffffe67efb3f3beff7feebaebag12/eb3fffea3e3afb33ffea22baebff3afa223afaaafafffffffb7f3",
  "3fbbbbbfbf3g10/7f33fb3bf3fb3733fffffffbb37fffb3f3ff777ffbf33ffbf33bfbbbbbff7373fffffff",
  "b333ffb373bfbf333fb3b3ffb3f33fb37f3fb33f3fffffffa22b2fb33b3fbf3fffbf2b6fb7fb3faabfbfa2",
  "3bffaf2bffbb3b3fff2fffa32b2fb33b3fa67b2ffeffefe66f6g13/a76b2fff7f7fffffffa2fb3fa2fb2fa",
  "22f2g151/eef76fbfb33fafbbfff2b32fa6f3ffa2ff3fafa32fe7f76fbbbbbff2a72fa2e32fb3b33ff2bf3",
  "fbeafafe6a76fffffffb3a3ffabebafb3b33fa2a3ffbff33fffffffeeef6fffffffa2236ff7f77faf3bffa",
  "2276fbff36fa63f7fb3337fb7236ffffffff2f76g13/e67f6fffffffe6f76fffffffb363ffffffffb3337f",
  "e6676fa2f36fb33fffa22fffffffffeeffffbbbbbebfbbfeaabbaeaeffafaabfbeeabbafabbbfeaabbeefe",
  "ffafaabbafbbbbfeaabbaebabbaeeebfaffffffefbbbfeefffefbbbbbfffffffabfbeffebbfffeffag163/",
  "efefffee676feef76fee7f7fee676fef676fee676ffe6f6fee676fff777fee776ffeefefee6fefffffffff",
  "77ffef676fff7f7fffffffeef76feeefefee6f6ffffffff3333bb3333fbf3bfbb3f33fb7f33fb3ffbbb33f",
  "3fb3337fbb333ff777fff7f77fb3f73bb3337bbbbbbbf7373ffffffbb333fbb3f33bf3333bb3333bb3f33b",
  "bbfbg14/aafffbb3f3feaffbfaa2f3faa6f3ffa2fffae2f3faa3f3feaaf3faf2f7ffa2f3ffb3f3faa2f7fb",
  "bbfbfae6f7fffffffabbf3fee7f7fff3f3fffffffabafffaa2f3fbf3g10/bb333bb3f33fbf3bfbf333bbbf",
  "f3bfb33f3bfb33bbf3337ffffffff3373fffffffbf33bbb3333bbbbbbbf73f3g12/bb3fb7bfbbbbbb37bbb",
  "b3f33bf333bff77f7fffffffe667fff777ffef6ffff667ffe6f7ffe67fffee67ffe7e7ffff77ffff67ffff",
  "fffff777ffe677fffeffffe66g10/777ffe767fff777ffe667ffe6f7ffff7fffe6g10/efffeffffffeaffb",
  "faafebafafffafafffbffffffeefefeeefebbfffefafafebffbfffbfbffbbabfebaaefffbffffffebfebfa",
  "bfebabffffbaafebaffffffaafebafafffefffffffaaffabbbbfbeaf3ffaaa2faaaeffafaaffbbbf3ffbab",
  "2feeaa2faafaafafaa2fafbbffbaaa3fafbaafafeeffaffffffebb2ffaabefbbbf3fbg12/aaaffag13/e2f",
  "32fbf333fbf3bfea2332ee6f33fe6ff7eabb72fa333feaa332ef2372faabbafb3337ea2332ebabbaee6776",
  "ffffffeb333fee777ffb3733faff3fea2f32eef372fbf3f3g151/a2632bb7f33faf7bfba2632fa6f36fa67",
  "f3ae2676aa36b6eba633afaefbfffffffb3737aa2732abaebaae66f2ffffffabbebfaa363fff7777fa2f32",
  "aa2f3ffa2632bab6fafffffffff3b2fff3b3eff2bfeff2f2fffff2ffffffeff2b2eff2b6eff2b2eff2f2ff",
  "ffb2fff3f3eff3b3effabaeffff2ffffffeff2bfeff6f7fffbbfeff2bfffffbfeff2b2fff2f6g14/77ffef",
  "f2bfffbabfffffffff3fffee667faebabfeea63faf227fffffffff333fae233fbffabfae62ffffffffaf32",
  "3fbf373fbf333fae6a3fae2f3fffffffbe22fffffffffa2232bb33f3eaf2bfbf3333g12/ae2232aa323eea",
  "bf32bf3f73faaabafb7333aaabfaabaabaee6677ffffffabba3faab6f2bb3333aff23fea3f32fffffffaf2",
  "g15/b7b33fbf3bfaf667faa6f72fa63f3aa62baaaf2b6eee676fffffffa6232fbf373ffffffabeafaae637",
  "2ffffffab723faa7632bb7333aaf232ea7fb2ba62f2bae2f2"]

/-- Packed bitset 45 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask45 : Nat := sunMask% [
  "fffffffa6232fbf333eaf2bfef62f2ea6f32ff63f3eaf232ee7676eae232ef62f2fa6232fb733fea6f32fb",
  "fbbbef62f2ffffffeb723fea7632fbf333eaeabaea6f32ea6232ff62f2fffffffb3b33bb3b3ffbfbbfbb3b",
  "3fbb7f3ffb3bf3bb3bf3bf3b37fbbb3ffffffffb3b33fb3b33bb3b33bbbbbbbf7f73ffffffbb3fffbb3f33",
  "ff7f77bf3b33bb3f33bb3b33bb3bf3fffffffa2332bf3333fbf3bfaa2332aa6f32faabffaa2332aa3336ea",
  "a332af23f2faf332fbf3ffaaabbafbabbfae6372ffffffbb333fee7776bb3333faf332aa2f32aa2f32ba23",
  "f2fffffffa6232ff7777eaf2bfffffffeeff76fa6ff3aa6232aa7236eae2f2af6272fa6232fb7333aa633f",
  "abeafaaf6272ffffffab723faa7632bb7333aa6f32aa6f32aa6232ba62f2ffffffff2632bb3733eaf6bfbb",
  "37f3aa6f32fe67f7aa2632fa3636eaa632ff2672fb3733fb3733aa2f32afaebaae6672ffffffabbebfaa36",
  "32bb3733aa2632bb3f33aa2632fefefefffffffe7676ff7777eef6ffee767fee7f76fe77f7eefefeee7676",
  "eef676ef7676fefefeff7777ee7f76effefeee7676ffffffff777fee7676ff7777ee7676eefff6ee7676fe",
  "76f6fffffffb2233bb3333ebf2bfffffffab6ff3fb2ff3ab2233ef7677eba233af2273fb33f3fb333fef6f",
  "77abaafbaf6273ffffffabbabfbb3733bb33f3abf23fabff33ab2233bb22f3ffffffff3333bfbbfbeef2bf",
  "ff7777ae6f32ff23f3ae2232ffffffeea232ff2f72ff2232ff3333ae2f32afffbaae6272ffffffef7f7fae",
  "36f2bf3333ffffffbf3f33ae2232be22f2g13/b333beff2bfea223aea6f3ffaabfbef223aea323efbb33bf",
  "fffffff667efb3f3beff77eebaabag12/eb3fffea363afb33ffea223aeaff3aea223afaaafafffffffb3f3",
  "3fbbbbbfbf3bffffffffb7f33fb33f3fb3333fffffffbb33fff33f3ff7777fbf33ffbf333fbbbbbff7373f",
  "ffffffb333ffb3733fbf333fb333ffb3f33fb33f3fb33f3fffffffa22b2fb33b3fbf3fffaf2b2fb7fb3faa",
  "bfbfa22bffaf2bffbb3b3fff2fffa22b2fb33b3fa23b2ffeefefe66f6g13/a36b2ff77f7fffffffa2fb2fa",
  "2fb2fa22f2g151/e6f76fbfb33fafabfff2a32fa6f3ffa2bf3fafa32fe7f76fbbbbbff2a72fa2a32fb3b33",
  "ff2bf2fbaabafe6a72fffffffb3a3ffabebafb3b33fa2a3ffbff33fffffffe6ef6fffffffa2236ff7777fa",
  "f2bffa2236faff36fa23f7fb3337fa3236ffffffff2f76g13/e6776fffffffe6f76fffffffb323ffffffff",
  "b3337fe6676fa2f36fb33fffa22fffffffffeeffffbbbbbeafbbfeaabbaeaefbafaabfbeaabbaeabbbfeaa",
  "bbaefaffafaabbafbbbbfeaabbaebabbaeeebfaffffffebbbbfeefffefbbbbbffffffeaafbaefabbaffabf",
  "ag163/ef6fffee676feef76fee7f7fee676fef676fee676ffe6f6fee676fff777fee776ffeefefee6f6fff",
  "ffffff77ffef676fff777fffffffeef76feeefefee6f6fffffffb3333bb3333fbf3bfbb3f33bb7f33fb3ff",
  "3bb33f3bb3337fbb333ff7777ff7f77fb3f33bb3333bbbbbbbf7373ffffffbb333fbb3733bb3333bb3333b",
  "b3f33bbbfbbg13/a2fffbb3f3feaffbfaa2f3faa6f3ffa2fffaa2f3faa3f3feaaf3faf2f7ffa2f3ffb3f3f",
  "aa2f3fabafbfae6f7fffffffab3f3fee7f7fbb3f3fffffffaa2fffaa2f3fbf2g10/b3333bb3f33fbf3bfbf",
  "3333bbff33fb33f3bb3333bf3337ffffffbf3373fffffffbf333bb3333bbbbbbbf7373g12/bb3f33bbbbbb",
  "bb3333bb3f33bf3333ff77f7fffffffe667fff777ffef6ffff667ffe6f7ffe67fffe667ffe767ffff77fff",
  "f67fffffffff777ffe677fffeffffe66g10/777ffe767fff777ffe667ffe6f7ffff77ffe6g10/efefeffff",
  "ffeafebfaafebaaafffafafffbffffffeefefeeafebafffefafafebffbffbbbbffbbabfebaaefefaffffff",
  "abfebfaafebabffffbaafebaffffffaafebabafffafffffffaaffabbbbfbeaf2ffaaa2faaaeffafaaffbbb",
  "f3ffaab2feeaa2faafaafafaa2fafbbffbaaa3fafbaafafeeffaffffffabb2ffaabefabbf3fbg12/aaaffa",
  "g13/a2f32fbf333fbf3bfea2332ea6f32fe67f7ea2332ea333feaa332ef2372faabbafb3333ea2332ebabb",
  "aee6776ffffffeb333fee777ffb3333eaff3fea2f32eaf332fbf3f3g151/a2632bb3733eaf6bfaa2632fa6",
  "f32fa27f3aa2632aa3636eaa632afaefafffffffb3733aa2732abaebaae6672ffffffabbebfaa363fff777",
  "7fa2f32aa2f3ffa2632ba26f2fffffffff2b2fff3b3eff2bfeff2f2efffb2ffffffeff2b2eff2b6eff2b2e",
  "ff2f2ffffb2fff3b3eff3b2effabaeffff2ffffffeff2bfeff6f6fffbbbeff2bfffffbfeff2b2fff2f2g14",
  "/77ffeff2bffeaabfffffffff3fffee667faebabfeea23faf227fffffffff333fae233faffabfae62fffff",
  "fffaf323fbf373fbf333fae223fae2f3fffffffbe22fffffffffa2232bb33f3eaf2bfbf3333g12/aa2232a",
  "a3236eaaf32bf3f73faaabafb3333aaabfaabaabaee6676ffffffab323faa36f2bb3333aff23faa2f32fff",
  "fffbaf2g14/bb7333fbf3bfaf623faa6f32fa63f3aa6232aa7236eee676fffffffa6232fb7333ffffffabe",
  "afaae6272ffffffab723faa7632bb7333aaf232aa6f32aa62f2ba62f2"]

/-- Packed bitset 46 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask46 : Nat := sunMask% [
  "ffffffff767ffff77feff6g12/7fff67g11/77fffffffef67ffffe67fffffffef6g12/6g12/7fef777ffff",
  "77fffffffef6f7fff6effff67g10/7f7ffb7b7ffbffbffffffffbff3ffb7bg29/b3ffffffffb3bffbbbg15",
  "/bbbg11/7f7fffffffff3f7fffffffff7g10/b3f3fff7f7ffbffbffffffffeef3g13/ee7f7fffffffaf2ff",
  "fffff7fffffffaeag21/bb7f7fef7ffffb7f7ffefffffe2fffbb3fbfbeag155/2f3fffff7fffffbg15/7g1",
  "3/7fffffffffbfffff7f3g13/bfbfbg19/afbfffff7f3fffffffbf3f3faf3fbg14/ef6fffff77g14/eff7f",
  "fff7g20/eff6fffeg10/efff7g10/77g16/67ffff77ffeffffeeffffeffefffef6g10/777fff7g23/7g11/",
  "777g29/7g10/7g16/7fffff77g12/7fff77ffff77g14/bg77/eg17/ag29/bg18/bfb3ffff2bffffffffeff",
  "7ffeg11/e76g29/7ffffbfbg23/bffffffffefffffbff3ffa76bg446/eef7ffbfbbffafbbffffffffaefff",
  "fabg10/eff7fffffffffaa7g15/abg23/b7ffffebfffff3ffeg17/eeefffffffffa22fffffffffef3fffff",
  "ffffbfffffff7g11/eg10/7g16/e67fffffffffeg11/b3g10/b73fffefeg27/eefffffffbfebg11/bfffff",
  "fag10/eg10/efefffffefbfffffffefaffffbbfbg26/bffbffffffffbffbg176/efeg12/7ffee7g11/77g1",
  "0/7fffeef7ffffffffee77g10/7g23/7fffffffffeff7ffffffffee7g10/333ffffffffbf3g12/3g16/77f",
  "ffffffff777fff7f7fffffffbfbbffbbbfbg15/bbffbfbffffff77fffffffbb3f3fbbbfbg158/bbf3fbf7f",
  "3ffbf3bg11/3ffff7g23/37g14/b377fbbbfbffff7g16/7ffffffbbfffffffbf3f3fbf33ffff77g153/eg1",
  "0/eaffbffffffffbfffffeg10/eefeg11/efffafefffffffffbffffeg23/affebg19/aefebffag12/affff",
  "fffffeag11/effffffag10/ef6ffffffffafabfffee6ffffffffebe3fffbbffffeg16/afbefffff3g14/ae",
  "ag16/e2ffffff3fffbf3fffffffffeeffffe6g21/ef23fffaebffffffffee67ffebbffffef7fffffffffb3",
  "bffef77fffb77ffffffffea2fffeffbfffbf3g154/2f3fffff3fffffbfffffffffef3g13/ef7fffffffffe",
  "fag15/efff7fffffffeg13/bfffff3f3fff7f7fffffffef2f3fff2fffffbg168/ebg55/eeefffbfffbfeef",
  "effffffffbfbb7g10/b3fffeffffeg10/beaafffffffffa2f3fbb7ffffaf2bg26/e777g14/aeg15/bfffbf",
  "fef6g14/bfb7fffb73bffffefffaff7ffffffffaf2g15/b7b3ffbf3bffffffffafffffafbffffffffeef6g",
  "15/a7f3g13/abfffffef7ffffffffbbfbffef76ffff73fffefeffeaffbfbb7fffbef6ff"]

/-- Packed bitset 47 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask47 : Nat := sunMask% [
  "g38/eg29/eeffffffffeg14/eg14/eg17/efefffffefffffeg25/bg11/bffbg31/bbffffffffbbfffbbg16",
  "/bbbg46/bg40/eeg28/aeg22/bbffffeffffffbg11/efffffbffffbeg256/afbg21/afbg16/efeg68/eg32",
  "/efffffffffefffffefffffffefffeg875/eeffffbfbbfffffbg14/abg10/eg30/abg23/bfffffebfffffb",
  "ffeg29/aaag93/bbg10/bfbg33/eefffffffbg21/ag10/eg18/efbfffffffefaffffbffbg26/bffbg190/e",
  "g15/eeg28/eeg10/eeg59/eg12/bg68/bg26/bg24/bfbfffbg158/bffffbfffbfffffbg11/bg44/bbfffbb",
  "ffbg28/bbfffffffffbg166/eg14/bg46/efffffffffbg55/eg159/eag23/effffeeg28/eebffffffffeee",
  "fffebg17/bbfffeffffffbg11/bbfffeffbfffbg156/efffffffbfffffbfffffffffefbg43/eg25/bfffff",
  "bfbg15/afbfffafffffbg168/ebg61/bfffbfeffeffffffffbfbg17/effffeg10/bg12/bbfffbbffffffff",
  "bg61/bfffbg19/bfbffffbfbbffffffffbg11/bg19/bg32/effeg32/eg23/effeg11/effefffffbfffffbf",
  "ffff"]

/-- Packed bitset 48 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask48 : Nat := sunMask% [
  "g15/7fffff7g16/e7g22/effffffeffffffffef6g12/7g17/7fffff7ffffffffef6fffff6effff67g12/7f",
  "fbff7g17/bffbfbg29/b3ffffffffb3bffbbbg15/bbbg11/7f7fffffffff7f7fffffffff7g10/b3fffff7g",
  "33/ee7g11/eg15/aeag21/bf7fffef7ffffb7ffffeffffff6fffbf3fffbfbg233/bg21/afbfffff7g15/bf",
  "3g16/efffffff7g23/7g23/7g14/eg14/7g17/7fffffffffefffffeffffeffffffff7g303/bfbbffffeg12",
  "/7g14/efeg36/bg23/bffffffffeg11/affbg446/eef7ffbfbbg15/effffeg11/eff7fffffffffef7g15/e",
  "bg23/bfffffebfffff7ffeg17/eeg10/a2eg11/7g17/7g39/e67g21/b3g12/7fffefeg27/eefffffffbfeg",
  "19/ag10/eg20/bfffffffefaffffbbfbg26/bffbffffffffbffbg178/eg12/7ffee7g11/77g10/7fffeff7",
  "fffffffffef7g10/7g46/eg12/b3g10/7g12/7g16/7g11/77fffff7fffffffbfffffbfffbg19/bffffffff",
  "77g11/3fbfffbg158/bffffbf7ffffff7g17/7g23/7g15/b37ffbbg24/7ffffffbg10/7g11/77g153/eg29",
  "/eg11/efeg11/efffeg67/eg57/eg12/effffff7fffffffffbf3fffbbg21/afbefffff7g14/afag16/e2ff",
  "ffff7fffff7g10/effffeeg23/67g14/ee67ffebfffffff7fffffffffb3fffeff7fffb77g14/effbfffbf7",
  "g154/afbfffffbg15/efbg69/bfffffbfbg15/efbfffefffffbg168/eg66/bg15/bg17/eg17/bg11/afbff",
  "bg53/eg16/bfffbffffeg14/bfbffffbfbbffffefffag11/efbg15/bfbbg20/afbffffffffeefeg15/eg16",
  "/ag36/efeffeaffbfbfffffbeffff"]

/-- Packed bitset 49 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask49 : Nat := sunMask% [
  "g15/7g35/7g10/6ffffff6ffffffffef6g12/7g23/7ffffffffefefffff6fffff67g33/bffbffb7bg29/b3",
  "ffffffffb3bffbbbg15/bbbg11/7f7g21/7g10/bffbfffff7g14/eeg15/ee7g11/6g15/aeag21/bb7fffef",
  "fffffb7f7ffffffffeefffff3fbg167/7g35/7g17/3g13/bfbg21/afbfffff7f7g13/af3g24/7g23/7g53/",
  "7g88/7g11/7f7g29/7g10/7g16/7ffffff7g16/77g20/bg95/ag29/bg18/bfb3g17/7g14/ef6g60/bg20/a",
  "f7g447/eeg22/bfffffabg10/eg12/eeg16/ebg23/bffffffbg38/aaag21/bfffffff7g11/eg10/7g16/e6",
  "7g21/b3g10/bf3g34/efffffffbfeg12/bffffffag23/eg15/efag37/bffffffffbffbg195/e7g11/7g11/",
  "7fffeg12/e7g11/7g23/7g21/eeg11/bbbg23/3g16/7g11/77fffff7fffffffbfbbg22/bbffbffffffff77",
  "g11/bffbbfbg159/bfffbf7g24/7g23/7g20/bg25/7ffffffbg22/77g153/eg10/eg18/eg10/eefeg11/ef",
  "ffffeg62/affeg39/effffffbg10/eg12/eg15/effbfffbbg21/afbffffffbg14/afag16/eaffffff7g16/",
  "effffeeg23/6ffffafbfffffffffeffffebbffffff7fffffffffb3g10/b77g14/effbfffbg156/bfffffff",
  "3g15/ef3g47/7g21/bfffffbfbfffff7fffffffffefbfffafffffbg251/bbg21/eg12/bg16/bg53/bg20/b",
  "g21/bg16/bg32/bg34/eg32/ag41/efffbfbfffffbffeff"]

/-- Packed bitset 50 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask50 : Nat := sunMask% [
  "g18/eg19/eg21/ef6fffffefffffffffef6g45/ef6fffffefffff6g22/bffbg11/bffbg31/b3ffffffffb3",
  "fffbbg16/bbbg11/7f7fffffffff3f7fffffffff7g10/bffffffff7ffbffbg25/eeg10/ag17/aeg22/bbff",
  "7ffffffffbff7ffffffffefffffbffbg159/afffffff7g53/3g13/bfffbg21/bfffff7f7fffffffbf3f3fa",
  "fbg309/bg125/bg18/bfb3fffffbg65/bg23/bg20/bg449/eeffffbfbbffaffbg14/abg10/eg12/aag48/b",
  "g38/aaafffffffffeg42/7g16/e6g22/b3g10/bfbg34/efffffffbfebg18/ag10/eg12/efffffeffffffff",
  "fefag37/bg188/eg18/eg28/eeg70/eeg11/bbfffffffffbg14/3g29/7g13/bfbg23/bbffffbfffffff7ff",
  "fffffbfbf3ffbbfbg159/bfffbg71/bg25/7ffffffbffffffffbf3fffbfbbffff7g154/eg10/eaffbg25/e",
  "eg13/efffffeg62/affebffag22/eag18/ag10/eg10/afag15/effffffbfffffeg18/bg21/afag24/bg16/",
  "efffffeg23/abffffebg34/bbg22/bffffffbg160/afffffff3fffffbfffffffffef3g15/7g11/bg19/7g2",
  "1/bg11/7f7fffffffff6f3fffafffffbg169/bg68/efeg10/bbg32/beeg10/bbffffbfffffbffbg27/7g37",
  "/bg21/bffffb7bbg20/bg19/bbfffffbg61/ag17/bffbg11/bffffffffefffbfbfffffbfffff"]

/-- Packed bitset 51 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask51 : Nat := sunMask% [
  "g15/7fffff7g34/efffffeffffff6ffffffffef6g30/6g10/eeffef6fffff6effff67g10/7f7fbfff3ffff",
  "fffbbfb3ffbffbffb3bg10/7fffffff7ffffffffbfb3ffffffffbfbffbbbfbg13/bbbg15/bfbbbfff7f7fb",
  "b3bbfff7g10/b3f3fff7fffffffffbbff3ffbef3ffbbfffffffffef7fffefef7fff6fffffff7fffffffbfa",
  "ffffbag15/bf7fffeg12/bffbfefefffbfbfbfbf3g12/33ffff77ffff7g15/bg29/bf77g13/bbffffbff37",
  "g10/7ffbfff3fffffffbbffbffbff3ffbf7bfbff3g14/bf777ffff7ffbff7ffffff3fffe7g11/e7g10/eff",
  "fff73g13/bfbfbfbffeg14/afbebfffffffafaeffff7f7fbf37fffffeg10/77fffff7ffeffffffff7fffeg",
  "22/eff7ffff7g15/eg13/7g18/7fffffffffeg10/ef7ffffff7g11/63g10/eg26/efff7g16/7ffffffffef",
  "ff7fbfffffbff7g17/7bg22/7bffff6g10/bfbfbffbfffffeg10/efbg21/efffffeffffffaffffffffbfaf",
  "ffefffbfffeag14/afbeg18/bfafbabfbffag15/bfbbffff6g12/7ffbfbg11/7fffff77g44/bffffffff3f",
  "fffffffafafffffffffaffbg14/bff7g10/7g12/3ffbbg18/77ffff7fffff77g14/bffbffffbfffffffffb",
  "33ffff37fffffffffbbbbffbfffffbf7fffb33g11/bfffbf3fffff7fffbf3fffbfffffbg13/7fffff7ffff",
  "f7fffff3bg56/bfffffbffbffff7g153/eef7ffbffbg10/bfffafffffe6g10/e7f7fffffffff6e7g21/eff",
  "fff7bg10/7ag15/aaabg14/eeefffffffffa26g11/7fffbf7fffbfffffe67g11/eg27/e67g10/eg10/b36g",
  "33/a27fffffffffeg10/eg12/eefffffeg10/effffefeg21/efefffefefffffefffffffffeg24/eg181/ef",
  "fffff7fffff7ffff7g11/67ffff67ffff7fffffe7g10/77g10/7g58/b33g10/7g12/3g16/77fffff7ffff7",
  "7fffff7fffffffbfbbffbbbfbfffff7fffffffbbbfffbg21/3fbfbfbg14/bbffffbffbffffffffbff3ffbf",
  "fbg15/7f7fffff7fff7f7g14/b3f7ffbbfbfff7f7ffffffffbbg22/bfffffb3fbfff3g10/bffffbb7fffff",
  "f7fffff7fffffffffbf3g10/77g11/7g15/bb3ffbbg24/7fffffffffbfbffffb7g11/77g11/7ffffff7fff",
  "f6fffff77fffef7fffeg11/7efffff77fffff7g21/efffff66g11/7fffff67fffffffffeeffff7f7ffff7g",
  "15/eg10/eg12/efffffeg10/eefeffeffefffffefffeg22/bg41/aefebg19/bbfbg11/7fffafffffbbg10/",
  "effffefefffffeffffbfbfffffffffbf3fffbafffffefffffffffebb2ffafbeg20/abag16/e2f7ffbf37ff",
  "ff7g10/ef7ffeeg23/6f7g14/ee7ffebafffff677fffffffeb3fffeff77g17/7ffff3fffbg157/effffff7",
  "ffff7g10/ef7ffff7g16/e77g21/efffffefffffe6g17/67fffffffffefffffef7fffe6g29/eg29/efffff",
  "efffffeg47/eg11/eg11/eg23/7fffff6g40/ef7g23/bfffe3g10/b2fffff77fffffffffeeg16/b7g15/bf",
  "fffeffeffbfffbg25/eg12/bg10/bbbbffafffbg13/abbbffeg18/bffbg26/bfbbfffffffbffffffaeffff",
  "aebffffffffeefeffefeefffffffffaffbg13/afefffffebg18/bfffffffaafaffeaffbfbffbffbaeeff"]

/-- Packed bitset 52 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask52 : Nat := sunMask% [
  "g21/7g40/effffffeffffffffef6g30/7g14/ef6fffff6effff67g12/7g20/bffbffbfbg29/bbffffffffb",
  "fbffbbg16/bbbg23/7f7fbb3bbfff7g10/b3g25/bffbbfffffffffef7g11/eg15/bfaffffbg16/bf7fffeg",
  "19/efffbfbfbfbg15/3g10/7g47/77g13/bbg41/bff3ffbfffffff3g40/eg47/bg23/bg23/bg27/eg12/eg",
  "46/eg32/7fffffffffeg10/effffffff7g12/3g37/eg29/eg11/bg21/bg23/bg172/eg12/7g68/bfffffff",
  "fbffffffffeg11/affbg17/7g10/7g12/3fffbg24/7fffff77g17/bffffbg10/3ffffff7g23/7ffffbg298",
  "/eef7g20/efffffeg11/eff7fffffffffef7g28/bg11/bg15/eg17/eeg10/a2g12/7fffffffffbfffffff7",
  "g39/e67g10/eg10/b3g34/eeg10/eg10/eg19/eg10/eg28/efeg11/eg216/eg12/7ffff7g23/7ffffff7g1",
  "0/77g10/7g59/b3g10/7g12/7g16/77g10/77fffff7fffffffbffbffbfffbg19/bg21/3fbfffbg158/bg13",
  "/7g17/7g10/77g11/7g15/bb7ffbbg24/7g17/7g11/77g153/eg23/efffffeg11/efeg11/efffeg65/efeg",
  "39/efffffbg11/eg29/bf3fffbg22/affeg20/abg18/2g12/7g15/eeg23/6g16/ee7ffebbfffff67ffffff",
  "fffb7fffeff7g23/3fffbg498/ef7g23/bfffeg11/bg17/eg17/bg87/bfffbg38/bg47/afffffaebffffff",
  "ffeefeg15/eg16/afffffffeg19/bffffffffefeffeaffbfbfffffbaefff"]

/-- Packed bitset 53 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask53 : Nat := sunMask% [
  "g56/efffffeg15/efeg30/eg10/eeffefeg11/eg27/bbfffffbffbffbbbg27/bffbffffffffbfbffbbg16/",
  "bbbg18/bbg26/bg16/bbfffffbfffffbbfffffffffefffffffefffffeg15/bfaffffbbg15/bfffffeg12/b",
  "ffffffefffffffffbg15/bg56/bg17/bg44/bg51/eg47/bg249/eg29/efffffbg27/bg196/eg15/bfbg63/",
  "bg17/afag113/bg10/bbg16/bbg16/bg322/bfffffeeg10/eg12/eg58/abfbg14/eeg10/bg17/bfffffbg1",
  "07/bg22/eg12/effffffeg10/effffefeg21/efefffefffffffeg216/eg300/bg45/bfffffffbg15/bg76/",
  "bfbg39/bbbffbbg36/bg42/eg29/eg40/eg18/eg10/eeg51/efffffeg11/efeg15/eg107/afffffbg16/eg",
  "12/bg11/bfffffbg17/bfbffaffeg69/eeg23/eg16/eefffebbfffffeg10/bffffeg30/bg313/eg29/eg11",
  "/eg142/eg29/eg11/bg17/eeg16/bg70/bg11/bbbffffffbg14/bbbg62/bffffffafffffaebffffffffeef",
  "fffefeg10/ag16/ag36/afaffefffbfffffffbaefff"]

/-- Packed bitset 54 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask54 : Nat := sunMask% [
  "g62/eg15/efeg30/eg14/efeg11/eg27/bbfbbfffffbg32/bffbffffffffbfbffbbg16/bbg20/bg26/bg16",
  "/bbffbffbffbffbbfffffffffeg13/eg15/bfaffffbag15/bfffffeg12/bffbfefeg197/eg47/bg36/eg17",
  "/eg156/bg37/eg35/bg27/bg278/bg17/afag113/bg11/bg16/bbg335/bfffbfffffeeg10/eg12/eg23/ef",
  "fffffbg11/bg15/eg17/eeefffffffffbg23/bg108/eg21/eg12/effffffeg10/eg28/efeg502/bg17/bff",
  "fffbg47/bbffffbbg16/bg36/bg42/bg41/bffbg234/efffffeg10/eefeg15/eg107/efffffbg47/bg17/b",
  "fbffaffeg69/eeg23/eg21/ebag16/bffffeg30/bg498/eg60/eg16/bg70/bg11/bfbffffffbg14/bfbg24",
  "/bg37/bffffffafffffaebffffffffeeg17/ag16/afeffffffbg26/eafaffefffbfffffffbaeeff"]

/-- Packed bitset 55 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask55 : Nat := sunMask% [
  "g15/7g46/eg15/ef6g45/efeg11/67g14/bfff3g14/bffbffb7bg30/3ffffffffbfbffbbg16/bbg16/bfff",
  "bg15/7g10/bffbfff7g16/bff3g13/ef7g11/6fffffff7fffffffbfaffffbg16/bf7fffeg12/bffbfefeg1",
  "74/7g22/e7g44/bfbg21/ag32/eg17/7g176/efff7g29/7g58/7g14/bg95/ag29/bg18/bfbbg17/7g16/7g",
  "51/bffffffff3ffffffffag461/eeg22/bfffffeg11/eff7fffffffffee7g28/bg11/bg15/affbg14/eeef",
  "ffffffffaag22/bfffffff7g40/67g80/eg19/eg39/efeg246/7g11/6g11/7g17/7g11/7g84/7g16/7g11/",
  "77fffff7g229/bg26/7g10/77g11/7g20/bg25/7g29/77g153/eg10/eg18/eg10/eefeg11/efffeg107/ef",
  "ffffbg47/bg22/ag42/eeffffff77g17/7ffeeg23/6f7g19/ebaffffff77ffffffffb7fffefff7g26/bg15",
  "7/effffff7g17/7ffff7g46/effffff7g34/eg299/bg16/bg53/bg20/bg38/bg29/bffbg14/afffffeeg10",
  "/eg17/ag16/afeffffffbg26/bafeffeaffbfffffffbaeeff"]

/-- Packed bitset 56 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask56 : Nat := sunMask% [
  "g26/7g24/effffefffef6g15/ef6g21/ef7eg20/efeg11/6efffffffffbffbfbfffbg14/bffbfff7g11/7f",
  "7fffff7ffffffffbff3ffffffffbfbffbbbg15/bbg16/bfff3g15/7g10/bffbfff3b7fffffffff7ffffbg1",
  "6/ef7fffefef7fef2bffffff7fffffffbfabffffefffffff7fffffffbbfbffeffffffbfbfffbffbfefffbg",
  "169/bg13/7fffffff7fffeg11/7f7feffe7g11/3g13/afaefffffeg11/effafffffff7fffafbeg17/eg28/",
  "7g126/ebg26/b7fffffffffef7f7g27/6f7fabeag15/bfaffff7fbfff7bg20/bbebg12/bfffbg41/efffff",
  "ag15/afefffeg23/eg21/bfffffffbfag16/bfbbg17/3ffbebfffffffffe7effffff7g27/eeg15/bffffff",
  "7f3fff7bfffafefffbg23/bfffffbbbg18/7ffbfbg18/7fffbbffffff7ffffffffbfbffffbg16/b7b7fff3",
  "ffffbfb7ffbbf7g14/bg17/bffbg20/ag32/bg41/bg14/bffbffffffffbg155/eeg22/bfffffeeg10/eg12",
  "/aafffeg18/eag17/affffbfbffffffffefffffbg11/efefffffffffaefbg20/bff3ffffbg22/af7g50/bf",
  "bg39/bbbbfeg12/affffffabg22/eg15/ebabg26/effffffffbfffffffffaffbg188/efffffeg13/eg11/e",
  "fffeg19/eg90/7g29/7fffff7g23/7g17/7fffff7fffff7g26/aefffbbbg16/afffffeg10/ef7fffefefff",
  "ff3g15/abg28/ef7fffff7g10/bg10/bf7g15/bfbg24/bg10/7g11/7g21/bffbg22/7ffffffbg22/7g154/",
  "eg29/eg10/eefeffeffefffffefffeg16/bffebg13/effeg51/bbbg15/efffffbbg17/efffffbag14/efff",
  "fffbaag14/ebfaffafbffffbfbg41/b3fffffffff7fffffff3ffeeg19/7fef2ffffeg16/ebabffffff7fff",
  "fffffb7b7ffffffffb7f7g20/bg164/7g17/7g21/ef7g23/7fffeg31/7fffff7g82/bg17/bfffffbg29/bg",
  "23/bg20/eg29/eefeffffffffefeg15/eg31/bg12/effeeeg11/bg17/3g11/7g31/7g21/bbfffffbbg16/b",
  "7fffbffffffbg12/bg26/bffbg14/afffffeeg10/effffefeefffffffffag16/afebg14/abfafffffffffb",
  "fbffaafeffeag11/aeeff"]

/-- Packed bitset 57 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask57 : Nat := sunMask% [
  "g78/ef6g45/efeg11/6g15/bfffbg14/bffbfff7g31/bffffffffbfbffbbbg15/bbg16/bfffbg15/7g10/b",
  "ffbffffb7g14/bg16/ef7fffffffffefffffffff7fffffffbfabg20/bbfbffeffffffbfbfffbffbfeg173/",
  "bg37/7f7g17/3g13/bfbg18/effafffffff7fffafbeg17/eg184/7fffffffffef7f7g27/6f7fffeg23/7g2",
  "9/eg111/eg29/bg18/bfbbg17/3g68/bffffffff3ffffffffafeg54/7g35/7g33/7fffff7fffffff7fffff",
  "7g314/eeg22/bfffffeg11/eg13/efffeg18/eg18/affffffbg38/aeg22/bg83/bg46/eg12/affffffabg3",
  "8/ebabg26/effffffffbfffffffffaffbg208/eg11/eg114/7g29/7fffff7g23/7g23/7g181/bg37/7g33/",
  "bg25/7ffffffbg22/7g154/eg29/eg10/eefeg11/eg38/effeg75/bbg24/eg14/effffffbag15/ebfaffaf",
  "bffffffbg41/b7g20/eeg21/effffffeg17/bbfffffff7ffffffffb7bfffffffffb7f7g185/7g17/7g47/7",
  "fffeg31/7fffff7g212/efeg71/eg108/bg16/bffffbg19/bg157/"]

/-- Packed bitset 58 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask58 : Nat := sunMask% [
  "g51/eg26/efeg47/eg11/eg15/bg21/bg32/bffbffffffffbfbffbbbg15/bbg16/bfffbg26/bffbg20/bg1",
  "6/eg11/eg17/bfabg20/bffbffeg12/bffbg201/eg31/bg15/bg18/eg17/eg17/eg155/ebg37/eg31/efff",
  "ffeg25/bg27/ebg12/bg67/bfefffeg23/eg21/bfffffffbfag16/bfbg18/bffbfbg63/bffffffffbfffff",
  "fffafeg57/bg65/bfbffffbg10/bbg316/eeg22/bfffffeeg10/eg13/efffeg18/eg18/ag15/eg17/efeff",
  "fffffffaeg153/eg12/effffffeg39/efeg27/eg230/eg11/eg231/bfffffbg17/bg47/bg76/bg26/bg44/",
  "bg210/eg29/eg10/eefefffffefffffffffeg34/effeg69/efffffbg25/eg21/bg16/ebfaffag50/bg21/e",
  "eg21/effffffeg17/bbg16/bg35/bg234/eg250/efeg71/eg108/bg16/bg24/bg26/bg17/afffffeeg10/e",
  "fffffffefffffffffag16/afeg33/aafeg15/aeeff"]

/-- Packed bitset 59 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask59 : Nat := sunMask% [
  "g26/7g51/eg23/effeg34/7eg83/bffbfbg15/bg37/7g10/bg18/7ffffbg16/eg11/eg17/bfbg34/bg184/",
  "bg37/7g33/bfbg18/effbg11/afbeg17/eg183/b7g11/7g29/7fffabg17/bfaffff7fffff7bg20/bbfbg80",
  "/eg59/bg20/bg23/bg77/bfffffeg130/7g328/eg23/bfffffeg11/eg13/afffeg19/bg22/bg40/eg31/bg",
  "75/bfbg44/eg12/affffffbg39/ebbg46/eg191/eg35/eg376/bfbg24/bg10/7g36/bg22/7ffffffbg22/7",
  "g154/eg40/eeg34/bg17/eg54/bbbg21/bbg24/ag14/effffffbbbg14/ebfaffbfbffffffbg41/bg21/eg2",
  "2/effffffeg17/bbbg15/bfbfffffffffbg509/eg73/eg46/7g60/bg17/bffffbg177/"]

/-- Packed bitset 60 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask60 : Nat := sunMask% [
  "fffffffffeffffff7g15/7f7fff6fffffffffeg19/ee7fffffffef6g25/7fffff7g13/efefffff6f7fff6e",
  "fffffffffbfbfbfffffffbffbffffffffbffbffb7bf3ffffffbfbg18/bbbfbfffbfb3bf3bbfbfbg12/bbff",
  "ffbf3fb3ff7fffffffffbfbg11/7g10/bffffffff3bfbg11/e6ffbg12/eeg10/affffbg12/aebffbffffff",
  "feff7fffffffbbff3fef7ffffb7f7bffffbbaebfffef7f7g159/eeffbfff77ffffbg18/7ffffffff7ff7ff",
  "fffffffeffff7f3bfffff3af3ff3afeg15/bfffbfafbffbff7f7fbfbf33bfbfbfef7f7ffffeg19/7g35/7g",
  "59/7g11/7g11/7g18/bbfb33ffffbg14/b7ff7ffffffff7g13/77fffffbfbfbffff7f77bbfbfbg13/bfbbf",
  "ff7fb3bb7bfbfbff3fffffffff7f77bbfbfbg14/bffffeg11/e7ffbff3ff7g23/bff7f7bffffffee7f7fff",
  "fffffeff7g11/7faf7ff3bf3f7bffffffbfbffffe7f7fbe3ffbg13/bfb3bffffbg11/3g14/eg20/7ffbfff",
  "bg25/bffffffff3bfbfbfffbffbbfffffffefefffafafbg32/7f7fff7ff7g23/7ffff7g35/7fff7f7fffff",
  "7g15/7ff7g301/eeg10/affbffffffffbffbffabffbfffffffeg13/afbfefefffbfbfbg27/bbfffbfbbg37",
  "/eeafffffffffeg11/bfffffbfbg39/e6g22/bg11/bbbfffffffffeafffff7g17/efffffffffebg11/bfff",
  "bfaabfbg23/bffebfbfbffffeaabfbg21/bbfefffffffbbbbg187/eg18/eff7g11/7g11/7feeg22/eg21/7",
  "g13/eeg11/eg12/bfbfffffffbg14/3bfbfffbffffffffbff7g10/7fffff7ffffff7bbbb77g10/7fffffff",
  "fbfbbfbfbffbbfbb3fbbbf33bfbfbg166/bfbbfbg20/bfffbfbffffffbf3ff7g30/bffbg22/7ff7fffbfbf",
  "fffffbfbfffff7fffff7g154/eg11/bffbffffffffbfffbg12/eeg23/bg10/bbffbbfeg11/bffbg25/efff",
  "fffag22/eag18/bffbffffffbeg10/affffbfffffffbffffaffffbfbeffbg13/bffffafbffbbbfffbg12/e",
  "feg24/bbffbffbffffffffeefbbfeeg10/ebfffffffffeffbfbfaebbbffffffeeffffebebfbfeg11/bfbbf",
  "fffffffbbfbbffffffffbfffeefffffffbfbg155/bffff37ffffbfffffffffef3ffffffbffffffffbg14/b",
  "g11/7ffff77ffefbbg28/7fffffffffefbfffefffffbffbg192/aebg27/afag10/eg13/bg33/eeeg11/bfb",
  "fffbf3ffffbg27/bg14/bfffbfbfffff3fffffffffbbbg15/bbfffbff3ff7fffffff3fffffbg29/bfffffb",
  "g46/bfffffff7ffffffag17/bffbbfaffff7bffbffbfffffefffbffffff7bfffff"]

/-- Packed bitset 61 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask61 : Nat := sunMask% [
  "g16/7g15/7f7fff7g31/7fffffffef7g25/7g19/eg13/7g22/bffbffffffffbffbfff7g30/bbffffffffb3",
  "fffbbg16/bbg24/bg22/bffffffff7g14/e7g46/ebg10/eff7g15/7g13/bffebg168/effffff7g46/effff",
  "ff7g13/bg21/bfffbg15/bfbfbfeffffffffeg184/7g11/7g31/7g27/7g13/7g38/eg11/eg47/eg46/bfff",
  "fffeffffbeg20/7fffffbg26/eg20/7g41/bffffffffbg11/efefffafag34/7f7fff7g31/7g35/7fff7g34",
  "0/affbffffffffbffbffabg10/eg13/ag46/bfbg38/efafffffffffeg11/bg47/e7g22/bg58/ebg11/bfff",
  "fffbg30/bffffffffefbbg23/bbg200/eg47/eg23/eg61/bfffffffffbg14/3g29/7g15/bf7g22/bffffbf",
  "ffffffffbbff3fbfbfbg166/bffbfbg69/bffbg22/7g17/bg11/7g154/eg11/bffbffffffffbg16/eeg53/",
  "bffbg32/ag22/eag18/bg21/ag17/effffffbg17/bffffffbg21/eg26/bg47/bfffffbg17/bg17/bg22/bg",
  "12/bg162/3fffffbg11/3g53/bg41/bfffffffffbg195/eeg41/eg13/bg33/efeg71/bg17/bbg16/bbfffb",
  "g19/bg82/bg14/ag17/bffbg14/bfffffeg11/bfffff"]

/-- Packed bitset 62 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask62 : Nat := sunMask% [
  "g69/effffffffef6g45/efefffff6fffff6g25/bffffffffbffbffb7bg30/bffffffffb7fffbbg16/bbg24",
  "/bg11/7g10/bffffffff7g14/eg28/eg17/afbg21/bbg11/b7f7fffffbfeebfffff7g169/7fffffbg27/7g",
  "19/3g13/bg23/bfbfffff7fffbfbfffffbfffef7ffffffeg184/7g11/7g29/7f7g27/7fffff7fffffff7ff",
  "fffffff7g117/bg29/bg18/bfb3fffffbg11/7g68/bffffffffbffffffffbg11/efeg42/7fff7g31/7g35/",
  "7fff7fffffff7g320/eeg13/bffffffffbfffffabg10/eg13/ag41/bffffffbg38/eeeg21/bg48/6g22/bg",
  "11/bfbg34/efffffffffeg12/bffffffag39/efag274/eg110/3g29/7fffff7fffffffbbbb7g22/bffbfbf",
  "ffffff7fbbbf3fffbfbg169/bg37/7g33/bffbg22/7ffffffbg16/7fffff7g154/eg14/bg25/eeg82/eg49",
  "/bg39/effffffbeg16/bffffbfbg21/efeg24/bg21/eeg21/effffffafbg14/ebebg15/bfbfffffffffbg1",
  "2/bfffeeg170/3fffffbg11/3g47/7fffeg31/7fffffffffefbfffefffffbg196/eg181/bbg16/bffffbff",
  "fff7fffffff7fffffbg157/"]

/-- Packed bitset 63 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask63 : Nat := sunMask% [
  "g69/effffffffef7g53/7fffff7efffffffffbg11/bg11/bg39/bfffffffbfffbbbfffbg38/bg22/bg23/e",
  "g48/bg34/bg11/effffff7g165/bffff7g23/7ffffffff7ff7g17/bg12/bg23/bffffbffffffbfbff3ffbf",
  "ffef7ffffffeg19/7g107/7g55/b7g11/7g29/7fffbbg24/7fffff7g17/7fffbbg23/eg11/eg33/bg12/eg",
  "54/effffbefffbg117/bfffffffbfffffffffeg46/7ff7g68/7g340/ag11/bfffffabffbfffffffeg13/af",
  "bfefeg40/bffbg39/efffffffffeg11/bfffffffbg75/bfbg44/ebg11/bfffbffbg40/bbffbg223/eg33/7",
  "g11/7feg87/bfffffffbg33/7g24/bffbf7g24/bfbffbfffbffbbfff3ffbg170/bbfbg20/bfffbfbffffff",
  "ff7g36/bg22/7ffffffbg16/7fffff7g154/eg40/eeg34/bffffbg42/effffffeg22/ebg18/bg21/eg17/a",
  "ffffbfbfffbg18/bfbffbfbg16/eg26/bg19/bg24/effffbfffbfbg15/bg40/bfffeg10/bg155/bg53/bg1",
  "7/7fffffbg50/bffbg193/eg28/eg60/efeg19/7g51/bg17/bg22/bg177/"]

/-- Packed bitset 64 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask64 : Nat := sunMask% [
  "g16/7g15/7f7g13/eg21/7fffffffef7g59/7g22/bffbffffffffbffbg13/bg21/bffffffffbffffbbfbg2",
  "0/bfbfbg13/bfbg22/bg23/e7g58/eff7g29/bffeffffffff7g167/7fffffbg27/7g17/7f7fffffffafbff",
  "fbg23/bfbfffffffffbfbf3fbfbfbfefff7ffffeg158/bfff7fffffbg14/b7g11/7g13/7g15/7fffbbg24/",
  "7fbg11/3g11/7g26/eg11/eg46/eg29/bg17/bffffffeffffbeg20/7fffffbg47/7g41/bg11/bg10/eg40/",
  "7f7fff7g31/7g35/7fff7f7g338/affbffffffffbffbffabg10/eg13/afffefefffffbg34/bfbg40/eg21/",
  "bg48/7g46/ebg33/ebg11/bfffffabg41/bg370/bg14/7ffbg12/bg13/7g15/bf7g11/7g13/bfbffffffff",
  "fbbff3fffbfbg169/bfbg69/bg25/7g29/7g154/eg11/bffbffffffffbg16/eeg34/bbffbffeg47/ag22/e",
  "bg18/bfffffffffbg11/ag17/affffffbg22/bfbg21/eg26/bg34/bg18/bg17/bg40/bg181/bg11/3g95/b",
  "fffffffffbg195/eeg28/eg12/eg47/efeg17/bg34/bg18/bg40/bg19/bg157/"]

/-- Packed bitset 65 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask65 : Nat := sunMask% [
  "1fb2f0ffb0f00fb0f00fb0fffffff4fff8ff0ff0f4ffb8f80fb2fffffff00fbfff0fb1f31fbff20ffff88f",
  "b8f44ff4f11fb1f11fb1f00fb0f44ff4fffffff0fff0ff4ff1f02fbff115fbf197b1f115b1f115fbffffff",
  "f5fff9ff15f1ff97b1f91fb1fffffff117f3ff17b1f337bff717fff99db9ff55f5f575f5f915f1f135f3f1",
  "17b1fb15b1f115b1f11ff1f115fffa00a2f313f3f20fa2f200a2fffffff6f2fffffffff2aff2fa0fa2ffff",
  "fff202a2fffceffffffff283a2fa8daef666e6f229e2f333b3f200b2f300a6f220a2f240aaff1fb3fac8ag",
  "148/0a2f0f2a0f4ffe4f4f4e6fffffff4fffcfff4f4fffffffff1a8fffffff4f7a0ffffa1f3f1bff2f2e0f",
  "8fca8f6f7eff2fba8f1f9f9f0f8a0f2f0a0fffffff1f1b1f2ffa2f0f1ag146/100f2f282a0f001a6f004a0",
  "fffffff4f0f8ff0ff0ff82a0f8f1a0fffffff546e4ff8da9f311bfff06a0f89caff44ce6f211a1f311b1f8",
  "84a0f502a0f000a0f000a2f40fa0f080fff021f2f646f4f801afff00a0fffffff6f2faff40f0f092a0ffff",
  "a2fffffff48aa0ff26a3f331bffa02f0fffffff557f5f889f8f555fdf200a0f088a8fffffff111b1ff0fa0",
  "f004aff2f2a2f002e0f403a0f2a2b2g14/44f4f082a1f801a0ffffffff0ff0ff14b1f311bffffffff88cae",
  "f444e4f001e0fffffff0c0a2f011a0f400a0f010a0f00feff000aff000a2f0f3e0f889aff00fa0fffffff4",
  "f0ffff22f2f082e0f80fa0fffffff022afff0ca1fffffffaafa8f88fa8fcccecfffffff111b5f22fb2f000",
  "a1f113fff000a4f11fb1f001eff159b3f113b1f111bff111b3fffffff5f1f9ff11f1f1d3b1ff19b1g15/5b",
  "1ff33bffffffffb9db9fdfdfdf195bff333bffffffff5f5f5f999b9f111b1f11fb9f191bff0f8fff4f6f4f",
  "0f1f0f1f1f1fffffff4f4fdfffff1f1f3f1f8f1f0fffffff0f2f2fff4fffbf9fff2f2f0fffcf8fcfff4f1f",
  "1f1f1f1f1f1f2f0f2f0f1f2f2f2f8f8f8f0fff0f1f0fff8f8aef8faf8f8ffa8f8f8b8fffffffef8f8fff9f",
  "8f8faa8f8f9a8fffffff8faaafffda9fbf9bffbfaa8fffca8fcfcecf8f9a8f9ffb9fff8a8f9f9f9fafaeaf",
  "8ffa8fffffff9f9bff100a2f32aa2fdcdb8ff54e4fffffff5f4faff00f2f393f1f9f9a8ffffffff42a0ff2",
  "4affffffff302a0fb8daff555f5f101b0f511b1f100a8f100a4f1f2a0f722b3f18fa0g13/002a8f841a8f0",
  "10a8fffffff5f1fdff00f8f092aff801a8fffffff402b8ff04a9ff33fff242a8f88da8f446ecf201a8f111",
  "b9f200a8f322baf0ffaafffffff00fa8f444eff128bff1ffa4f109a0g13/5f0f8ff9af8ffffffff03f8fff",
  "ffff322a2ff04a1f337bff3f3b1f98ca8f54fe5f111a4ff31bff3f0a0f100a0fd44f4f1ffa0ff0fe0f544e",
  "fff04eaffffa8ff29b8ffa8a9fffffffff9fdff00f8ffc2a8fff1b9ffffffff02a8ff04e9ff31bfff02f8f",
  "ffca8ff64eeff11b8ff11b9ff0fe8ff04a8fffffffff2afffffffff00aff012a3f2f2b2f6f3a2f89aa8fff",
  "ffff5f2f8fffffff393b1g13/49fa0fffffff313fff313f1f89ea8fc56f4f1f3e4f1f3b1f012a8f41aa0f1",
  "13b1f093a0f09ff0ff1fag146/911f3f002b6f841f2f000e2fffffff4f4faff80f2f88aaaf801a2g14/04a",
  "3f311bffa02e2f88caaf7f7f7f445e6f11fb3ff00aaf22aa2f000a2f000a2f04fa3f000eff444e6f446e4f",
  "4f5e5f44ce4fffffff4f6fcff44f4f6cee4fd55f5g16/e5f755fff646e6fcccecf445e4f445e4f555fdf6e",
  "4fcf6f6eef544e4f474f4f44fe4f444eff888aaf88abff889a8fa88a8fffffffdf8f8g13/88da8fffffff8",
  "8aa8ff9ca9fbbbbffa8aaaf88ca8fcccedf8f9a8f999b9f88fb8fffffff888a8f888a8f8bfa8fc88afff99",
  "fffffffffccffcf8acf8fffffffcfffcfff8f8f88ff8fa8df8fffffff88af8fffffffb99fffa8afcf88cf8",
  "feccfcf8a9fffbbbfbfc88fff88cf8fa88f8f89af8f8cff8fbbbfff120a2f122a0f12fa1f520a0ffffffff",
  "f8f8ff20f0f3afa0f921a4fffffff1f2afff2ca1f331bff32aaff9aca8f564e4f131b1f337b3f121a0f120",
  "a0f130a0f120a0f12fb0f120aff3fff3f1fff1f9fff1f3fff1fffffff5fff9fffff1f1fff1f9fff1ffffff",
  "f5fff1fffff9f7fffff3fff1f9fff9f5fff5f3fff5f1fffff1fff5f5fff1f1fff1f1fff1f5fff1f1g11/23",
  "3f2f233f2f23ff2fffffff6f2faff36f2f2baf2fa37f2fffffff232f2fff6f3ff33fff233f2fffffbf7f7f",
  "ffaf3f2fb33f3f333f3f676f6fffffff332f2fffffffff3ffff22a6f513b7fffffff466e4fffffff4f2fdf",
  "f02f4f6f2affc03a4fffffff406a6ff06f5f717fff602a4ff9fbdf446fcf443f4f513f5f442e4fcceecfc8",
  "aacf513b5f40fa4ff02eff888fafffffff001a8fff0a0fffffff4f0f8fffffff2a2a6f801a0g14/15f3fb9",
  "9fff202e4f99ca8f444eff001a2ff33b3fffffff44ee4f0f1b2f446e4fffffff004aff511b3f513b1f51fb",
  "9f557f5fffffff5f1g10/93b9fd11b1fffffff513b1ff17b1f715fffffffffd9db9fdddfdf71fb3fd9db9f",
  "511b1f511b1f511b1ff11b9fddfb9f513bg14/6f3a2f0f0a0fffffffcf0f8fffcfef8fba8f8f1affffffff",
  "0ffa0fff4a1f3f1bffafaaffcfceffcf4e4f1f1b0f9fdb9f2f0a0f3f6a2f0f1a0f4f0b0f2fff0f1ffaff"]

/-- Packed bitset 66 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask66 : Nat := sunMask% [
  "fb2f0ffb0f00fb0f00fb0fffffff4fff8ff0ff0f0ffb0f80fb0fffffff00fbfff0fb1f31fbff20ffff88fb",
  "8f44ff4f11fb1f11fb1f00fb0f44ff4fffffff0ffb0ff0ff1f00fbff115b3f117b1f115b1f115f1fffffff",
  "5fff9ff15f1ff97b1f91fb1fffffff117f1ff15b1f337bff317fff99db9ff55f5f555f5f115f1f115b1f11",
  "5b1f115b1f115b1f11ff1f115bff200a2f313f3f20fa2f200a2fffffff6f0fffffffff28ff2fa0fa2fffff",
  "ff202a2fffceffffffff202a2fa8caaf666e6f201a2f333b3f200a2f200a2f200a2f200a2ff1fb3fa88ag1",
  "48/0a2f0f2a0f4ffe4f4f4e4fffffff4fffcfff4f4fffffffff1a0fffffff0f2a0ffffa1f3f1bff2f2a0f8",
  "fca8f6f6eff0f1a0f1f1f1f0f0a0f0f0a0fffffff1f1b1f2ffa2f0f0ag146/000f2f002a0f001a0f000a0f",
  "ffffff4f0f8ff0ff0ff82a0f8f1a0fffffff446e4ff8ca9f311bfff02a0f88caff444e4f001a1f111b1f00",
  "0a0f000a0f000a0f000a0f00fa0f000fff000f2f446e4f001afff00a0fffffff6f2faff00f0f082a0ffffa",
  "2fffffff002a0ff26a3f311bff202f0fffffff555f5f889f8f555f5f000a0f000a0fffffff111b1ff0fa0f",
  "000aff0f0a2f002a0f001a0f222a2g14/44f4f082a1f801a0ffffffff0ff0ff04a1f311bffffffff88ca8f",
  "444e4f001a0fffffff000a0f000a0f000a0f000a0f00faff000aff000a2f0f2a0f889aff00fa0fffffff4f",
  "0ffff22f2f082a0f80fa0fffffff002afff04a1fffffffa8fa8f88fa8fcccecfffffff111b1f22fa2f000a",
  "1f111fff000a0f11fb1f000aff111b3f113b1f111bff111b1fffffff5f1f9ff11f1f193b1ff11b1g15/5b1",
  "ff33bffffffff99db9fdddfdf111bff333bffffffff5f5f5f999b9f111b1f11fb1f111bff0f0fff4f6f4f0",
  "f1f0f1f1f1fffffff4f0f9fffff1f1f3f1f8f1f0fffffff0f2f0fff4fffbf9fff2f2f0fffcf8f4fff4f1f1",
  "f1f1f1f1f0f0f0f0f0f1f2f2f2f8f8f8f0fff0f0f0fff8f8aaf8faf8f8f9a8f8f8a8fffffffcf8f8fff8f8",
  "f8faa8f8f9a8fffffff8faa8fffca9fbf9bffafaa8fffca8fcfcecf8f9a8f9ffb9fff8a8f9f9f9fafaaaf8",
  "ffa8fffffff9f9bff100a2f322a2f989a8ff44e4fffffff5f0f8ff00f0f193b1f9f9a8ffffffff02a0ff04",
  "affffffff302a0f98caff555f5f101a0f111b1f100a0f100a0f1f0a0f322a3f10fa0g13/002a8f001a8f00",
  "0a8fffffff5f1f9ff00f8f082aff801a8fffffff002a8ff04a9ff33bff202a8f88ca8f444ecf001a8f111b",
  "9f000a8f222aaf0ffa8fffffff00fa8f444eff100aff1ffa0f101a0g13/5f0f8ff88f8ffffffff01f0ffff",
  "fff322a2ff04a1f333bff3f3b1f98ca8f54fe5f101a0ff11bff1f0a0f100a0f544f4f1ffa0ff0fa0f544ef",
  "ff00aaffffa8ff01a8ff88a8fffffffff1f9ff00f8ff82a8fff1b9ffffffff02a8ff04a9ff11bfff02f8ff",
  "fca8ff44ecff01a8ff11b9ff0fa8ff00a8fffffffff2afffffffff00aff012a2f2f2a2f2f3a2f89aa8ffff",
  "fff4f2f8fffffff193b1g13/01fa0fffffff313fff313f1f89ea8f456e4f0f3a0f1f3b1f012a0f012a0f11",
  "3b1f012a0f01ff0ff1fag146/111b3f002a2f001f2f000a2fffffff4f0faff00f2f88aaaf801a2g14/04a3",
  "f311bff202a2f88caaf7f7f7f445e6f11fb3ff00a2f222a2f000a2f000a2f00fa3f000aff444e6f446e4f4",
  "f5e4f444e4fffffff4f4fcff44f4f4c6e4fd55f5g16/e5f755fff646e4fcccecf444e4f445e4f555f5f444",
  "f4f6f6e6f444e4f444f4f44fe4f444eff888aaf88aaff889a8f888a8fffffffcf8f8g13/889a8fffffff88",
  "aa8ff8ca9fbbbbffa8aa8f88ca8fcccedf8f9a8f999b9f88fa8fffffff888a8f888a8f88fa8f888afff99f",
  "ffffffffccdfcf888f8fffffffcfff8fff8f8f88ff8f889f8fffffff88af8fffffffb99fffa8af8f88cf8f",
  "cccfcf889fffbbbfbf888fff888f8f888f8f888f8f88ff8fbbbfff120a2f122a0f12fa0f120a0fffffffff",
  "0f8ff20f0f1afa0f921a0fffffff1f2afff24a1f331bff322aff9aca8f564e4f131b1f333b3f120a0f120a",
  "0f120a0f120a0f12fa0f120aff3fff3f1fff1f1fff1f1fff1fffffff5fff9fffff1f1fff1f9fff1fffffff",
  "1fff1fffff1f3fffff3fff1f9fff9f5fff5f1fff1f1fffff1fff1f1fff1f1fff1f1fff1f1fff1f1g11/232",
  "f2f233f2f23ff2fffffff6f2faff32f2f2b2f2fa33f2fffffff232f2fff6f3ff33fff232f2fffffbf7f7f7",
  "f2f3f2f333f3f333f3f676f6fffffff232f2fffffffff2ffff22a6f513b5fffffff446e4fffffff4f2fdff",
  "02f4f4f2affc03a4fffffff402a4ff06f5f713fff602a4fd9fbdf446e4f403f4f513f5f402a4fcceecfc8a",
  "acf513b5f40fa4ff02aff888fafffffff001a0fff0a0fffffff4f0f8fffffff2a2a2f801a0g14/15f1fb99",
  "bff202a0f88ca8f444eff001a0ff33b3fffffff444e4f0f0a0f444e4fffffff000aff511b3f513b1f51fb1",
  "f555f5fffffff5f1g10/93b1fd11b1fffffff513b1ff15b1f711bffffffffd9db9fdddfdf51fb1fd99b9f5",
  "11b1f511b1f511b1ff11b1fd9fb9f511bg14/2f3a2f0f0a0fffffff4f0f8fffcfcf8faa8f8f1affffffff0",
  "ffa0fff4a1f3f1bffafaaffcfceff4f4e4f0f1a0f9f9b9f0f0a0f2f2a2f0f0a0f0f0a0f0fff0f0ffaff"]

/-- Packed bitset 67 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask67 : Nat := sunMask% [
  "7fffefffffeffeffeffeg10/7ffffff7ffef7ffffffeffefffffff7g18/efffffeffeff6ffef77g35/6fff",
  "f76ffff7f5ffffd7f7f777fff77g10/7g15/7ffdg10/757ffffdg23/5df7f77ffffffdffff75f7fff7g10/",
  "77f7ff5ffff757ffffffefff7ff7g19/eg17/effe6ffffffff7ff7ffffefffffffffefeffffffffe6ff6fe",
  "g12/6g28/eeg150/5f6fffffffefffefffdg13/eg17/efffffff7f7f7g15/7f7fefffeg41/7f6fffffefdg",
  "298/7ffffe6fffff6g17/6ffff7g36/6g29/eg17/7fffff6ffffeeffff6f7ffff57f6f66ffef6g18/4df6f",
  "ffffffec5f7ffffffff5ff7ffddg15/eeffef65df6f777f7ffffffffcff7fffffff77ff7fffffff64g166/",
  "777fff7fdg16/5dfffff7fffffdg41/dg23/5ffffdfffff7fffff7fffffddg157/efeffeeg13/efffefffd",
  "fefffffffffdg18/eg20/efdeeg15/deffffdg23/dfff7ffefffffffffefffff5feg15/5ffff7ffffffffe",
  "g17/eg15/cffff75fffff5fffff5fffffefefffffeff7ffffff6ffff7cg17/dffffeeffefefdg11/dffffd",
  "g11/cdeeg14/ddeg11/effedffffecfeefeffeg32/eg23/7ffeg16/dffffdg12/7fefffffff777f7g15/7f",
  "7ffcffef74fe7ff57e7fffffffff5e7fffdffff5ff7ffffe7fffffef745fffff5eeffffffff7fffffffeg1",
  "0/dffffddg11/5g10/dfffffdfefffffffff57fffffffeff7feeff57fffff7ffffffeffff5eg21/77fffff",
  "7f7fffffff7f7ffffdg10/7f7fffffffff7fff7g13/7dff7g14/57f7ffffffff7ff7f7f7f7f7f7f7ffdg10",
  "/75ffffff7f7f7dff7ff5g152/7ffdff6ffffffffdfeffffffff7g48/6fe7ffdffff7fff7f75fefff5ff7f",
  "f4fefffffeg14/75ff7f77ffff7g18/cfeffffffff7f7ffff5df6fffff7g32/47efffeffeffcdeeff57f7f",
  "755ffffefffffffeff757f7fff7f7f7dff7f755g294/eeffffeeffefeg18/eg14/efeeg14/efefffffffff",
  "efffffeffeffefeeg14/efefffffefffffffffefefffeffeg159/7f6f6f7fef7g11/7f7fffffff6f7fff7f",
  "ef7f6fffffff7f7g27/7fffffef7f7fffffffff7f7g15/7f7g16/e6fffff7fffffff6ffeffffffff6fffff",
  "ffff6f7g17/7g20/effffffffefffef6fff7fffff7ffffe7ffffeg326/7ffeff7ffeg16/dg11/defffffff",
  "f7ffffffffeg11/eg10/deff7fffffffdfffffdfffffffff7g11/7fffff7fffff"]

/-- Packed bitset 68 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask68 : Nat := sunMask% [
  "g37/7g95/7fffff7ffffffdffffd7f7ff77ffff7g29/dg12/7ffffdg26/7fffffffffdffff77f7fff7g10/",
  "77g10/5g11/7ff7g53/7ffffefffffffffeg11/eff7g14/6g29/eg150/df7g15/dg31/efffffffff7f7g38",
  "0/eg23/eg41/eg29/eg23/efffffeg312/dg16/7g78/5ffffdfffff7g11/dg264/dg30/efffffffffeffff",
  "fffeg15/7g13/eg17/eg15/cg11/dfffff7fffffefeg15/6g192/dg29/7g22/dfffffefffffdg12/7g28/5",
  "ffffff5eeg27/dg17/5g16/dfefffffffffdffffffffeffffeeffdffffff7g11/5g41/7g17/7g46/5g24/7",
  "g34/5g152/7fffff6ffffffffdfeg57/7fefffdffffffff7ffffffff5ff7ff6feg21/7ff7g26/cfeg10/7f",
  "fff7ff7g52/eeffffffff55ffffeg11/5g14/7ff7g295/eeffffeeffefeg18/eg14/efeeg14/efefffffff",
  "ffefffffeffeffefeeg38/effeg161/eg41/eg94/eeg35/eg53/eg16/efffffeg458/"]

/-- Packed bitset 69 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask69 : Nat := sunMask% [
  "7g29/7g29/7g35/7g41/7g13/7f7f7f7g15/7g29/7f7g33/7g13/7f7fff7g11/7fffffffff7g15/7g19/eg",
  "17/efffeg11/7g14/eg59/eg150/7f7fffffffefffeg35/efffffff7f7f7g19/eg45/7g313/eefffffeg17",
  "/eg41/eg53/efffffeg592/effeeg13/efffefffffeg28/eg41/eg32/7ffefffffffffefffffffeg29/eg1",
  "7/eg41/eg15/eg65/efeeg16/eg29/eg32/eg23/7g47/7f7g47/7g27/7effffff7eeg64/eg18/effffffff",
  "f7fffff7g41/7fffffffff7f7g15/7f7g27/7g37/7fff7f7g23/7g163/7fffff6g10/eg59/e7g23/7ffffe",
  "fffffeg18/7g452/eg53/eg11/efffffeg41/efffffeg162/7fef6g17/7f7fffffffefffffffefffefffff",
  "ff7f7g33/ef7g11/7g17/7g18/eeg16/effffffff6fffffffffeg19/7g20/eg29/efffffeg326/7ffeffff",
  "feg29/effffffff7g59/7g17/7fffff"]

/-- Packed bitset 70 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask70 : Nat := sunMask% [
  "g13/effeg20/7ffeffffffffeg29/eg53/6fffff7ffffff7fffff7g10/7g41/77g28/7ff7g14/77f7g15/7",
  "f7ff7fffff7g11/7g56/7g14/eg11/6ff7g14/6g182/7g57/7f7g65/7g308/7fffff6fffff6g17/6g41/6g",
  "29/eg17/7fffff6g23/7g47/7ff7g26/7ff7g26/7g11/7g482/eg28/eg24/eg16/eg35/efffffffffeffff",
  "f7g17/7g31/eg21/7g11/7fffffefeg15/6fffffeg23/effeg52/eg11/eg11/eeg110/77g28/6g18/7g10/",
  "7g18/7g53/7g28/77fffffffeff7ffefffffffff7g34/77g17/7g17/7g46/77g23/7g187/7g16/eg72/7ff",
  "ffffff7ff7ff6feg21/7ff7ff7g732/7g23/7fffffff6fffffffff7g77/7f7g17/7g35/7g65/7fffff7g46",
  "3/"]

/-- Packed bitset 71 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask71 : Nat := sunMask% [
  "g16/eg20/7ffeg92/7fffff7ffffff5fffff7g10/7g26/7g14/57ffffdg23/dff7fffffffffdffff77f7g1",
  "5/7ffff5fffff5g65/7ff7g14/eg11/eff7g14/6g180/df7g57/7f7g380/6fffff7g17/6g41/6g29/eg23/",
  "6g23/6ffeg20/4ff6g26/dg17/effffffff6g14/eff7ffffffff7g11/4g476/efffdfeg53/eg45/dffffff",
  "efffffffffefffff5g17/5g31/eg21/dfffffdfffff7fffffefeg15/6g29/effeg15/dg35/deg15/dfffff",
  "cfeeg81/dg28/77f7g20/dfffffcfe7ffdg12/7g10/5g14/efff5g82/7ffffffffefffffefffffffff7g53",
  "/7ffffdg12/7g46/5g24/7g16/5g11/dfffff5g152/7g14/dfeg63/dffffffff7ffdfffff5ff7ff6feg21/",
  "7ff7g26/efeg10/7ffff7ff7g44/efffffefeefffffffff7ffffeg11/7g17/77g294/eeg10/eg18/eg34/e",
  "g18/eg22/efffffeg11/effffffeg159/7fffff7g17/7g13/7g81/7g55/eg53/eg16/efffffeg458/"]

/-- Packed bitset 72 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask72 : Nat := sunMask% [
  "67ff7ffffbffeafbffeafbffffffff6fffbffbg11/6fb3fffffff66fbfffefbbfffffff62ffffeeffbff7f",
  "fff73ff3f73fb7ffffb7f66ff7fffffffefff3ff6ffbf7ffffff37fbfff7bffffffff73g10/7fffbg13/bf",
  "fbbfffffff377fffff7b3fffffff737fffbbffbff7ff7f77ff7fb37fffff7f3f337b3fffffffff7f7f33ff",
  "bf777ffff6ff3ff3g10/73g10/6g17/afff3fffffffa7ff3g13/2aff3fffffff66ff7f22ffbfbbffffffff",
  "7fb2ff7f3bff3faefffff3ffffbeg150/2f3fff6fff6fff7f6g19/ef7g11/bfffffff6f7f3g23/bfffffff",
  "2fbfbfffffffffaf7faf7f3fffffffbf3f3f2fffbfbg293/22fffff7ffffe2fffff2g47/eg11/6g10/77g2",
  "2/2g11/b7fffff2ffff36ffff3f3bfffffffff3fb3f7ffbg26/b73fbffffffff7ff3fff7b3g13/bfffff77",
  "ff7f333f7g10/bbfffffff73ffffff7f7fb3ffffb33g443/effffffag22/bg23/aafffffag10/aag17/eff",
  "fffbffffeag28/bfff362afff2aafffefbfff7g17/7g10/bfbag10/6fffff6ag20/77ffff33bbff733ffff",
  "f2aff327aff3faffff62fff7efeg15/2abfff7bbbfebfbg15/aag10/6bbbfffffff66efffffebbfffffff6",
  "fabfffbffbfffffff72bbbffbbbffffbbff72fbbf7fffbfffffff6g12/aafffffffff32g35/73fffffffff",
  "36ag21/bbffff76ffffbbg12/2fffbbfffff66g15/766ffff76eg15/efeg15/6eg11/7g11/7ffffe6effff",
  "fffff66g10/6fefff77ffff77ffffffefff6feg10/7g10/66g11/3bff7f3b3ffbg10/7fffbg25/7fff7g13",
  "/333f3g13/3f3f7f7f3b7g13/333f3fbf3f3f3bffbffbg148/b33f3ff6efffb73f3ffafeffffffff7fefbf",
  "ffaf7g37/b22e3fbaffbf7fff7f7f7eff77ff7fff6eff3ffa3fffffffbeafff36fabf777g147/eefefffeg",
  "10/eafag12/bg13/eefeffffffffeefefffffabfffffffaffaffaag10/affabfbbfbfffffbbfffffffbafe",
  "bffeffbfaffabffag149/afbffffbbfffefbfffffbg10/effffaag10/ebbg10/abfffeeg10/eeffffaffff",
  "fefffffbbbfffbfbffffbbfffbfffffbaffffeaffffefbfffaefff7g17/7g41/7g29/7g23/7g17/7fffff7",
  "g12/33fff23ffbf67g10/6fefbff3g10/a77fbfffffffafafbfff6g19/bf7fffffef7fffbbbfffff3fbf67",
  "7fffffffffb76fbfffffffff3fffff7fffff7fffffffff7g11/7g19/7fffffffff7f7g35/7fff7f7fffff7",
  "g21/7fffffff7fffaaffbfffffff66g16/6g47/66ffffbbffbf66ffff62ff3ffbff7fffffff66ff7ffffff",
  "ff6g10/32fffff3bbfff33bff73fbff77g10/7g18/73b3fffffff773f3ffffbbg14/bffbg16/bffffbb3f7",
  "37b3f7f3f3ff7fffffffbbff33g15/6fbaff7ffbffffffffeg17/efbag17/affffffffeffeffeffffffffe",
  "ff3fbbffbffbffffbaff3ffaff3fbeffefffff3fffff3fffff"]

/-- Packed bitset 73 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask73 : Nat := sunMask% [
  "g13/efffffeg29/eg29/efffffeg47/eg184/eg17/eg30/eg59/eg160/eg101/eg329/eefffffeg47/eg11",
  "/eg34/eg18/efffffeg595/eg95/eg35/efffffffffeg37/eg17/eg41/efffffefffffffffeg53/eg11/eg",
  "82/eg24/eg125/efffffffeg17/eg47/eg383/eg57/eg31/efffffeg471/eg53/eg11/efffffeg41/effff",
  "fefffffeg160/eg17/eg17/eg47/eg203/eeg65/eg16/eg42/eg163/eg35/eg92/"]

/-- Packed bitset 74 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask74 : Nat := sunMask% [
  "g30/eg47/efffffeg41/eg36/bg14/bg34/bbg13/bbffbg13/bbg47/bg11/bg10/eg17/eg29/aeg22/bbg1",
  "0/bg12/efffffbffffbeg244/eg13/afffbg17/ag312/bfffffag59/eg34/bg18/affffbeg588/effffffb",
  "g22/bg41/abg17/efffffbfffffeg28/bg11/eeg58/eag33/bbg12/bg33/babffffbbbffbfbg16/ag10/eg",
  "18/ebbfffffffefabfffbffbg15/bbg11/bbg188/efeg15/eeg28/eeg10/eeg59/eg12/bffffffbg61/bg2",
  "6/bg24/bfbfffbg163/bfffbffbg14/bg43/bbffffbbffbg25/bffbbg13/bffbbg170/afeg12/bg50/eg13",
  "/ebg11/bg22/ebffeg156/bbfffffbg16/effffeeg28/eeg10/eeffffag11/bfbfffbg23/eeffffffbfffb",
  "g160/bbffbg15/efbffbg10/eg19/eg27/efffffbbffffffbfbg15/efbfffffffffbg225/eeffffbfffbff",
  "fffffeeg29/eg10/beg163/bg14/eg17/effeg17/eg14/eg11/bffbffbffbfffffeffbg11/efffffbfffff",
  "bfffff"]

/-- Packed bitset 75 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask75 : Nat := sunMask% [
  "g18/eg11/6g29/eg17/eg23/7fff7g19/efff7fffffff7g14/bffffffff7bg10/7fffbg34/b3fffffff7b7",
  "fffbbffbg13/bbffffff7f3g15/7f7fffffff7g12/bg22/eg17/eg11/afff7g13/aeffbfffffffeeff7fff",
  "ffffbbg20/bffefffffbffffbeg160/7fff7f6g43/7f7g23/bg21/bg15/bf7f3f2fffbg308/bfffffag59/",
  "eg10/7g35/bffffffaffffbeg20/7f7g50/b3g13/bg27/bfffffff7bg10/bbffffbbg451/bg22/bg23/bag",
  "76/bg10/abag52/7g40/bbg22/e7ffffeg18/bbfffffbbfebg18/bg10/eg19/bffffffffefbbg23/bg334/",
  "bbff7fff3ffbg10/7fffbg29/7g15/bfbg21/bbg24/3f3bffbg163/bf7f7g13/7g49/3f7fbfffff7g19/7g",
  "15/bfffff3ffbff7f7g154/eg10/eag28/eeg28/afffffeeg34/bbg10/bfffbffag163/bg46/bbg41/bg29",
  "/bg159/bbfff3bffbf7g15/bffbg12/7fffffffffbfbg25/bf7g12/bbg21/bf7fbfffffffff3g21/7g83/7",
  "g29/7g89/eeg11/eg46/beg11/bbfff7bffff7g31/7g11/3f7g20/bffbg21/bfffffffff7fff3g14/bg19/",
  "bg14/eg53/effffffffeffffffffbffbg14/bfffffefffffbfffffbfffff"]

/-- Packed bitset 76 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask76 : Nat := sunMask% [
  "fffffffffbg24/bg53/bg22/bg24/bfffffffff7fbfff7bfffffffff7g14/bg27/7ffffffbbg17/bff7ff7",
  "g15/7f3g15/7f7ffffffff7g11/7g56/3g14/effbffffffff6ff7g17/7g26/eg150/7f7g35/7g21/7f7g47",
  "/7g17/7g308/7g11/6g59/6g11/7g35/7fffffefffffefffffffbfffffffff7g35/7g14/3ffffbbg20/7ff",
  "7g16/bbffffffff7g17/7g474/bg24/bfffffag41/eg28/bfffff7eg15/7g17/7g12/bg18/ag21/7g11/7b",
  "g22/6fffffeg19/bffffbg22/ebg11/bg18/bg10/bbg22/bbg51/7g36/3g11/bg28/6g18/3g10/7g17/e7f",
  "ffff7g47/7g28/77g10/7g12/7g34/77g12/bffffbfbg17/bg29/7g14/7bfbg21/bbg24/3fffffbg155/3f",
  "f7g13/eg12/bg59/7g16/eg21/efbbff7g167/eg29/eg35/eg38/bg11/bffeg151/bg46/bg11/bbg41/bg2",
  "9/bg159/77ffff7g20/bff7g11/77g76/77fbfffffffff7g294/bfff73bg40/3g11/3f3ffffbbg17/bg16/",
  "bffffbf3fffffffffbf3ff7fffffffbbff7g73/bg23/eg11/bfffffag32/"]

/-- Packed bitset 77 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask77 : Nat := sunMask% [
  "6g17/6g11/6fffffffff7fffffffeg21/7fffffffeg47/6fff7fffff7f7fffffff7ffffbfbffffffff3bg1",
  "0/7fffbff77f7fffffffbg11/bf7f3ffbfbbff7g10/bbfbbg13/bbffbff77f3g13/3f7f7fffffff77fffff",
  "efffffbfffffbg16/ef7g27/af7f3g13/aag11/6ff7fffffffbbffbff67f7g11/bff6fffffbff3fbeg150/",
  "7e7fffbbff7fff7f6g19/7f7fffffffff7fffffffffef7ffffffafffffbffafbeffaffbbg13/bfbfbfffbg",
  "15/bfbf3f2ffa3f7ffeg147/77f7fffffff3f3f7f3g18/3ff7fffffffff3g11/7f7fffffbff7fffff77f7f",
  "bbffff77ff7fffffffbbbfffff7fbfffffff37ff3fffffff7fff7fffffff66g11/bbffffag12/bfffff7g2",
  "9/7f7ff7ffffe67f7fffffff77ff7ffffffff77ffffeg16/373f7ffaff7fbeffff6ffe7ffafffff7ff7f2g",
  "18/7g10/a6g20/3ff7g10/aeffff76fe7g17/bfffffff73ffbfffffffaafeffbafaff7f7f7g13/7g11/7f7",
  "ffff77f7g21/7g39/777f7ff7ff7g13/777f7f7fff7f7g308/bg16/bfbfffbg23/babffffabffffbg34/bf",
  "bg17/bfffffffffbbffff7efffbbag27/3g24/3efffa7efffffffff67efffffffff7g11/33bg21/63ffffa",
  "fag16/bbffffffffebg12/bffffabg11/bg18/bffffffffefbbg22/bbg39/6g10/77g16/7f7g16/77g17/7",
  "ffff7ffff7ffffffeffff76g11/77fffff7g10/7g17/efffff77g59/7fffff7ffff7fffff77g10/7g11/77",
  "ffff7g18/7g10/77g11/bbff7fbf7fbbg10/7fbfbg29/7ffffffff7ffff77bf7ffffffff7ff7fffffffffb",
  "bffffbfffffffff33ff3f7fbf3f3bff3g153/7f7fffbbffbf3f7g15/7fbg33/7b3fffffffff3f7fbffffff",
  "fff7fffffffbffb3fff7g17/3f3fbffb3fff7g154/eg10/aag28/eeg10/effffffbg16/aaffbffeg10/bbf",
  "fbffeg10/bbffbfffffffbbffbffag22/aag18/bfffffffffag11/afbfbg13/afffffaaffbffeg10/bbbfb",
  "ffebg11/bfbfffffffafffbg22/bg18/bfffbg11/bg11/bbfffffbg11/bfffffbg17/bbg21/bfbffffbg15",
  "9/bbfffb3ffff3bg10/7f7fbff3ff7fffffffb77fffffffffbfbfbg25/7g12/bbfbg19/377f3fffffffff3",
  "fffffff7g13/7g45/7fffff7ff7fffff7g22/7fff7ff7ff7g19/7fff7ff7g150/7f7fffbbff77fbff7g31/",
  "3g11/3f3ffffbbff7g13/bbg16/bbff7bf3g14/7ffbfffffbg22/bffbg11/eg38/bffffffffbffbffeffff",
  "ffffeffffffffbffbg14/bfffffefffffbfffffbfffff"]

/-- Packed bitset 78 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask78 : Nat := sunMask% [
  "g253/7ff7g17/7ffffffff7fffffeg62/7g14/eg11/6ff7g14/7ff7g14/6g164/7g11/7g23/7g21/7g67/7",
  "fffff7g296/6g17/eg59/6g11/7g17/eg17/7fffffeg13/efffffffff7ff7g32/6g35/efffff6ff7g26/7g",
  "11/efeg503/efffffeg76/7eg33/7g24/7ffffffeg21/7g11/7g23/77ffffefeg45/eg107/eg11/7g36/7g",
  "40/eg11/7ffffff7g10/7g84/7g16/77g10/7g12/7ffff7g29/77g19/7g47/7g14/7g41/7ff7fffff7ffff",
  "f7g153/7f7g27/7g61/7g15/7g25/7fff7g196/eg35/eg23/eg479/7g18/7ffff7ff7g86/77f7fffffffff",
  "7g353/7f7g44/7ff7g14/7g109/eg50/"]

/-- Packed bitset 79 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask79 : Nat := sunMask% [
  "g70/7g59/7fffff7g119/7g17/7g14/eg30/7g29/7f7g14/eg11/eff7g15/7g16/effffffff7g153/7f7g1",
  "1/7g45/7g67/7ffffe7g314/eg59/eg53/efffffeg20/7g32/eg20/7g14/eg47/efefffeg499/efffffeg7",
  "6/7efffffeg52/7g64/e7g52/eg410/7g47/7g17/7g41/7fffff7g159/7g107/7g17/7g11/7g154/eg41/e",
  "g35/eg53/eg23/eg65/eg476/7g303/7g47/7g11/7f7g223/"]

/-- Packed bitset 80 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask80 : Nat := sunMask% [
  "g30/7g17/eg29/eg47/efffffffff7f7g42/7g71/7g28/77fffffeg30/7g29/7g16/eg11/eff7g14/77g16",
  "/effffffff7g153/7f7fffffff7fff7g21/7g11/7fffffffffef7g21/eg47/effe7ffffeg290/7g18/eg18",
  "/7g31/7fffffffe67f7fffffff77ff7ffffffff7fffffeg23/eff7fffffff6ffe7g11/7feg51/7g49/7g14",
  "/eg10/7f7g25/7f7ffff77g64/7ff7ff7ff7g25/7g356/efffffeg76/7ffffffeg52/7g17/7g46/eg34/eg",
  "18/eg323/7g17/7g11/7fffff7g29/7g16/7fff7g13/7g33/7ffffffff7ffff77ff7ffffffff7ff7g25/77",
  "ff7g165/7g107/7g29/7g154/eg40/eeg10/eg24/efffffeg70/eeg40/eg24/eg23/eg22/eg389/7g155/7",
  "g187/7fffffffff7g51/7ffffffff7g35/7g118/eg59/"]

/-- Packed bitset 81 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask81 : Nat := sunMask% [
  "g253/7g29/7fffffeg30/7g29/7f7g14/eg11/eff7g14/67f7g14/6g164/7g11/7g21/7g23/7ffffffeg11",
  "/eg48/7fffff7g333/7g40/67g10/7ff7g14/eg17/7ff7ffeff7g10/e7g11/7g77/7g544/efffffeg76/7e",
  "g58/7g65/7g52/eg191/efffffeg11/7ffffff7g10/7g84/7g28/7g17/7g29/77g19/7g47/7g14/7g11/7f",
  "f7g26/7ff7fffff7g159/7g29/7g61/7g11/7g21/7f7fffff7fff7g154/eg77/efffffeg17/eg119/eg23/",
  "eg452/7g17/7g74/7g26/7g29/7ff7g161/7g113/7g160/"]

/-- Packed bitset 82 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask82 : Nat := sunMask% [
  "f7g11/effeff7g14/eff6ffefffffeg14/6g17/eg53/6fffff7fffff77g16/7g41/77g28/7g17/77f7g15/",
  "7f7ffffffff7fffff6g11/effeg15/7g29/7f6g14/effffffffeff6ff7g14/67f6g179/7g11/7g23/7g21/",
  "7f7g15/7g49/7g302/effeffffffff67ffffeg14/eff6ff6fffff6g14/eff6ffeg11/67g10/7ff7g14/eff",
  "eg14/7ff7ff6ff6g10/e6ffffffff6fe6g20/6g47/efffff6ff6g14/efe6ffffffff7g11/6g445/eeg11/e",
  "g17/efffffeffffeg17/eeffffeg24/eg16/eeg17/eg15/7efffffffffeffeff7g14/eff7ffffffff7g14/",
  "67feffefeg11/efffffffff7ff7ffffffff7ff7ff67eeg14/77f7ffeff6g23/effffeg15/effeg23/eg26/",
  "effeg58/eg51/77e7g26/efeg16/7e7ffffffff7ff7g11/7fff7g49/eg32/77fffffffeff7ffefffffffff",
  "7fffffffeg26/77g19/7g29/7g17/7g14/7g11/7ff7g26/7ff7fffff7fffff7ff7g149/77f7g14/7feg10/",
  "7g12/eeg22/eg24/7ffffffff7ff7ff6feg21/6ff7ff77ffffefffffffefffffffffefeg12/eg10/eeg32/",
  "efefffeffeffefeeg14/effeg20/eg301/eeg10/eg18/eg34/eg18/eg22/eeg16/effffffeg165/7g17/7f",
  "efffff6fffff6g81/7f6fffffffff7ffff7ff7g14/7g17/7ff7g20/7g17/7g26/7ff7ff7g26/7g275/7g11",
  "/7g148/"]

/-- Packed bitset 83 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask83 : Nat := sunMask% [
  "g16/eff7g17/7ffefffffeg14/7g77/7g66/7g49/7g15/7g16/eg77/eg11/eff7g14/6ffeg179/7g57/7f7",
  "g15/7g364/67g19/eff6ff6fffff6g17/7g14/67g13/7g14/effeg20/6ff6g11/6ffffffff6ffeg20/6g47",
  "/effffffff6g14/eff6ffffffff7g11/6g446/eg29/efffffeg53/eg17/eg34/efffffffffefffff7g17/7",
  "g29/efeg39/efeg48/eg74/effeg110/77f7g26/efeg18/7ffffffff7ff7g15/7g82/77fffffffefffffef",
  "ffffffff7fffffffeg26/77g49/7g17/7g14/7g14/7g26/7g14/7ff7g152/7g64/eg24/7ffffffff7ff7ff",
  "6feg21/7ff7ff7g38/eg11/eg34/eg11/eeg17/eg323/eg29/eg53/eg23/eg23/eg165/7g17/7g13/6g81/",
  "7g34/7g17/7g23/7g47/7ff7g26/7g275/7g11/7g148/"]

/-- Packed bitset 84 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask84 : Nat := sunMask% [
  "g34/efffffeg164/7g29/7g17/7ff7g26/7g68/7g14/eg11/6ff7g14/6ff6g179/7g57/7f7g15/7g364/7g",
  "23/6g41/6g11/7g17/eg23/eg13/e7ffffffff7g23/6g47/efffff6ff6g14/efeeffffffff7g11/eg482/e",
  "g71/eg34/eg33/7g29/efeg21/7g11/7g23/7fffffeg47/eg56/eg110/7g29/eg18/7g10/7g18/7g82/77f",
  "ffffffeff7ffefffffffff7fffffffeg26/77g67/7g14/7g11/7ff7g26/7g14/7ff7g152/7g64/eg24/7ff",
  "ffffff7ff7ff6feg21/eff7ff7g470/eg77/eg23/eg183/7fefffff6g87/7g19/7g32/7ff7g20/7g44/7ff",
  "7ff7g26/7g275/7g11/7g148/"]

/-- Packed bitset 85 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask85 : Nat := sunMask% [
  "g34/eg170/7g47/7g20/7ffffffff7fffffeg30/7g29/7f6g14/eg11/6ff7g14/67f6g179/7g57/7g17/7g",
  "49/7g335/eff6g23/effeg14/67g10/7ff7g14/eg23/eff6g10/e7ffffffff7g23/7g47/efffff6ff6g17/",
  "7ffffffff7g11/eg588/7eg58/7ffffffeg11/eg28/7g17/7g52/eg26/eg29/eg140/eg18/7g10/7g101/7",
  "7fffffffeff7ffefffffffff7fffffffeg26/77g67/7g14/7g11/7ff7g26/7ff7fffff7fffff7ff7g150/7",
  "f7g27/7g61/7g11/7g29/7fff7g469/eg101/eg185/eg95/6g74/7g17/7g26/7g32/7g275/7g160/"]

/-- Packed bitset 86 in the quad geo8r04neg y certificate. -/
noncomputable def certificateQuadGeo8R04NegYMask86 : Nat := sunMask% [
  "g34/eff7ffffffffeg14/7g77/7g149/eg62/7g14/eg11/eff7g14/6ff6g179/7g57/7g17/7g364/77g19/",
  "eff6ffefffff7g17/6g14/67g13/7g14/effeg20/eff6g10/e7ffffffff7g23/6g47/efffffeff6g14/eff",
  "6ffffffff7g11/eg482/eg106/eg30/eg11/7g22/eg11/eg12/7g33/7g79/eg26/effeg58/eg52/7e7g26/",
  "eg20/7ffffffff7ff7g11/7g86/77fffffffefffffefffffffff7fffffffeg77/7g17/7g14/7g14/7g26/7",
  "g14/7ff7g152/7g64/eg24/7ffffffff7ff7ff6g23/eff7ff7g13/eg24/eg10/eeg34/eg11/eeg17/eg353",
  "/eg101/eg197/6g134/7g23/7g17/7g29/7ff7g26/7g275/7g160/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R04NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R04NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R04NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R04NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R04NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R04NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R04NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R04NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R04NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R04NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R04NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R04NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R04NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R04NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R04NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R04NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R04NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R04NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R04NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R04NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R04NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R04NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R04NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R04NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R04NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R04NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R04NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R04NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R04NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R04NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R04NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R04NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R04NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R04NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R04NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R04NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R04NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R04NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R04NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R04NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R04NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R04NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R04NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R04NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R04NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R04NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R04NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R04NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R04NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R04NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R04NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R04NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R04NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R04NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R04NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R04NegYMask55
private noncomputable def m54 : Nat := certificateQuadGeo8R04NegYMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R04NegYMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R04NegYMask58
private noncomputable def m57 : Nat := (sunMask% ["g4320/"])
private noncomputable def m58 : Nat := certificateQuadGeo8R04NegYMask59
private noncomputable def m59 : Nat := certificateQuadGeo8R04NegYMask60
private noncomputable def m60 : Nat := certificateQuadGeo8R04NegYMask61
private noncomputable def m61 : Nat := certificateQuadGeo8R04NegYMask62
private noncomputable def m62 : Nat := certificateQuadGeo8R04NegYMask63
private noncomputable def m63 : Nat := certificateQuadGeo8R04NegYMask64
private noncomputable def m64 : Nat := certificateQuadGeo8R04NegYMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo8R04NegYMask66
private noncomputable def m65 : Nat := certificateQuadGeo8R04NegYMask67
private noncomputable def m66 : Nat := certificateQuadGeo8R04NegYMask68
private noncomputable def m67 : Nat := certificateQuadGeo8R04NegYMask69
private noncomputable def m68 : Nat := certificateQuadGeo8R04NegYMask70
private noncomputable def m69 : Nat := certificateQuadGeo8R04NegYMask71
private noncomputable def m70 : Nat := certificateQuadGeo8R04NegYMask72
private noncomputable def m71 : Nat := certificateQuadGeo8R04NegYMask73
private noncomputable def m72 : Nat := certificateQuadGeo8R04NegYMask74
private noncomputable def m73 : Nat := certificateQuadGeo8R04NegYMask75
private noncomputable def m74 : Nat := certificateQuadGeo8R04NegYMask76
private noncomputable def m75 : Nat := certificateQuadGeo8R04NegYMask77
private noncomputable def m76 : Nat := certificateQuadGeo8R04NegYMask78
private noncomputable def m77 : Nat := certificateQuadGeo8R04NegYMask79
private noncomputable def m78 : Nat := certificateQuadGeo8R04NegYMask80
private noncomputable def m79 : Nat := certificateQuadGeo8R04NegYMask81
private noncomputable def m80 : Nat := certificateQuadGeo8R04NegYMask82
private noncomputable def m81 : Nat := certificateQuadGeo8R04NegYMask83
private noncomputable def m82 : Nat := certificateQuadGeo8R04NegYMask84
private noncomputable def m83 : Nat := certificateQuadGeo8R04NegYMask85
private noncomputable def m84 : Nat := certificateQuadGeo8R04NegYMask86

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 66879, 69637, 9990, 48805, 48221, 26685, 103, 94430, 284606, 27154, 266331, 27271, 94223,
    27245, 27220, 201, 49221, 69811, 268030, 114842, 94085, 10385, 10273, 346, 10186, 157871,
    293776, 150280, 94456, 61607, 34576, 34697, 34530, 136226, 115419, 267, 303755, 70216, 68305,
    64153, 142068, 34616, 112113, 94324, 43715, 52581, 45170, 136308, 272248, 249576, 284609,
    79471, 49425, 112159, 138723, 129754, 272292, 193440, 322201, 301783, 280340, 291477, 37961,
    53520, 291494, 150355, 189549, 136612, 123261, 28278, 280362, 94830, 42598, 53815, 61690,
    10695, 46095, 45855, 315700, 271470, 112140, 756, 103488, 64174, 104542, 27837, 222570, 43817,
    150539, 280966, 150606, 260996, 377297, 368555, 35062, 48846, 94625, 79837, 115801, 236347,
    269932, 338033, 111867, 150440, 109356, 123129, 271373, 45218, 158209, 129981, 136935, 61726,
    123523, 188386, 12035, 317100, 136412, 79947, 1825, 72795, 107054, 64670, 12112, 52813, 1299,
    63683, 163881, 266853, 35078, 111843, 63301, 80515, 95104, 11059, 150977, 150608, 61773,
    294010, 52895, 101631, 1335, 53961, 42642, 35133, 28604, 108876, 286842, 49725, 1215, 267656,
    71089, 61780, 140026, 70747, 97323, 123214, 38987, 180386, 193895, 261086, 36102, 104793,
    12996, 220496, 292881, 198541, 95864, 72052, 103705, 261401, 404891, 73089, 208243, 107306,
    282382, 28741, 39666, 63632, 12645, 80660, 112633, 142872, 211646, 71528, 254906, 250201,
    266929, 82853, 103438, 67344, 161440, 54333, 108003, 95751, 299413, 299435, 177368, 222844,
    67413, 164111, 82252, 223262, 3018, 82412, 142232, 123617, 38359, 208282, 13300, 209189,
    149951, 54959, 195693, 343332, 44225, 137100, 73316, 111911, 189769, 151689, 72383, 163646,
    40226, 286977, 98023, 29993, 4348, 84764, 294787, 109859, 130892, 53110, 15294, 212558,
    105024, 36535, 137318, 16912, 105599, 288216, 84845, 105059, 167186, 55885, 113346, 144100,
    48313, 164322, 144127, 144128, 261683, 69069, 62359, 315109, 153360, 144278, 205698, 269971,
    13518, 256044, 220794, 64989, 236495, 143051, 12768, 310210, 285695, 220145, 50021, 335555,
    12951, 248222, 40029, 35352, 128790, 187680, 169253, 291549, 36307, 304264, 282445, 261382,
    67449, 123660, 250326, 138762, 360508, 143158, 158715, 168583, 127842, 317824, 357155, 299516,
    176096, 167428, 95974, 102031, 242435, 258516, 236642, 325218, 229927, 338114, 167470, 65421,
    181388, 282697, 212009, 82638, 4248, 212045, 124763, 3178, 229711, 113194, 159328, 50940,
    250355, 294831, 212575, 126017, 139488, 46990, 270951, 5527, 170463, 113379, 170967, 67517,
    67528, 132178, 36648, 300700, 313026, 85071, 229815, 56075, 38458, 43287, 66862, 15794,
    137617, 31852, 171113, 363941, 127679, 29233, 143688, 208811, 378819, 13589, 163969, 303923,
    206323, 304675, 12890, 3934, 71699, 261559, 104871, 402524, 96414, 372201, 96452, 107208,
    48345, 304038, 97608, 227809, 206599, 36401, 235490, 222206, 164492, 31106, 193704, 151637,
    130674, 229690, 389146, 50697, 311628, 309019, 241333, 74419, 236674, 412964, 74439, 84695,
    55823, 170853, 267880, 367382, 149262, 151803, 194244, 44902, 3348, 267127, 304547, 218104,
    310260, 51080, 209316, 54705, 73943, 250577, 201480, 17712, 43330, 5255, 74239, 74578, 340677,
    13618, 96305, 211784, 127534, 2662, 83039, 149158, 402381, 147693, 159236, 222936, 4264,
    236854, 229964, 16978, 300534, 200497, 56063, 171207, 152802, 241077, 188566, 5024, 171128,
    141016, 152050, 147597, 208332, 163964, 408433, 31990, 327389, 149456, 316744]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [424792, 408629, 132857, 149988, 406695, 132940, 44375, 86162, 194424, 317085, 98571, 32109,
    144800, 337718, 248661, 41433, 98620, 113808, 373930, 118477, 410072, 262698, 410767, 313259,
    392945, 352251, 402750, 335849, 344345, 344361, 211204, 105976, 424807, 253009, 145204,
    305341, 341504, 106036, 335890, 247335, 213401, 310630, 56943, 237506, 290409, 274309, 251205,
    86767, 141211, 378976, 171740, 391663, 392750, 344504, 383655, 305491, 235797, 145677, 333801,
    333809, 171902, 283149, 271057, 32401, 118764, 98833, 118779, 423215, 337216, 208348, 296058,
    323328, 41552, 309662, 230816, 148849, 102542, 87664, 224279, 352524, 419744, 392219, 167688,
    234263, 424816, 320901, 187229, 379930, 412071, 32691, 245218, 352597, 399785, 167747, 227255,
    362848, 374801, 376472, 393083, 339740, 88136, 75106, 154103, 424842, 191784, 338459, 362937,
    7167, 344943, 166525, 338509, 322111, 331173, 424851, 255210, 119477, 311820, 412859, 75359,
    245405, 397998, 263760, 21085, 88426, 340591, 88460, 410168, 177106, 183236, 245438, 256844,
    424865, 424895, 75571, 355959, 352839, 395247, 183340, 424908, 159805, 231401, 58340, 357002,
    387167, 397646, 21578, 21700, 275344, 363076, 278428, 356029, 88919, 275407, 172827, 7876,
    202932, 183573, 361961, 76143, 419454, 76170, 220688, 339116, 393925, 320981, 22774, 339148,
    324248, 306937, 227449, 414365, 173643, 332936, 413277, 8416, 367870, 309975, 328613, 103953,
    22988, 297162, 276049, 389679, 128332, 8763, 386875, 395003, 328681, 284025, 368795, 188970,
    23373, 424914, 367990, 173970, 47628, 342241, 192840, 23550, 347548, 215663, 412612, 421203,
    286488, 292833, 410428, 289526, 90612, 307254, 156051, 90706, 168125, 276387, 9145, 176526,
    385406, 339277, 90892, 398388, 369003, 276466, 260446, 358808, 339332, 156232, 404557, 165493,
    402607, 156534, 424942, 307755, 405192, 276776, 106677, 91556, 307783, 174652, 353399, 410547,
    307850, 77472, 9910, 384275, 310109, 421497, 324501, 401696, 342529, 391984, 424949, 406903,
    377468, 51890, 134364, 279998, 377803, 302462, 303516, 420797, 297982, 400288, 92049, 156879,
    146391, 342703, 77959, 375147, 413936, 216568, 287734, 368111, 389003, 371240, 318912, 384778,
    92250, 345703, 280051, 388761, 301348, 235382, 174992, 25072, 52042, 134741, 47966, 257942,
    342827, 278894, 342861, 175053, 160284, 271241, 415574, 60827, 396534, 371830, 315490, 291177,
    62844, 258095, 386262, 78358, 92591, 240322, 405001, 292129, 301461, 92824, 52270, 411763,
    420989, 52301, 277401, 424973, 424979, 422818, 284460, 409535, 330704, 383313, 269577, 366950,
    366979, 157429, 353662, 247721, 420870, 314787, 100502, 64433, 249470, 258321, 359746, 136058,
    147087, 124404, 157562, 34292, 371120, 354945, 425006, 258372, 168355]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [48101, 26601, 37510, 37539, 34509, 34340, 69662, 37521, 26627, 10053, 94224, 266336, 241169,
    123054, 124438, 27257, 26768, 157951, 44566, 94010, 226448, 215, 78906, 27325, 93965, 205444,
    111316, 104091, 34745, 260681, 43628, 315972, 49251, 175717, 439, 100847, 94016, 10071,
    157798, 448, 150289, 44556, 272142, 100677, 128471, 269960, 242276, 94198, 27168, 186642,
    124499, 126940, 79285, 136265, 35439, 11372, 53614, 70113, 196422, 139964, 284627, 221067,
    303058, 128504, 69862, 42708, 34671, 100924, 312809, 94509, 103360, 289948, 222547, 27870,
    42849, 400348, 161274, 30690, 217618, 195263, 44646, 199663, 178917, 34992, 160702, 104429,
    44036, 28558, 208176, 195990, 10547, 28048, 196009, 70781, 163820, 169218, 299013, 1469,
    227850, 45865, 272089, 35396, 44017, 80542, 100993, 101539, 150948, 38109, 150830, 28114,
    303710, 166950, 209452, 329639, 168514, 61750, 12178, 35421, 80558, 287245, 260874, 70811,
    28366, 30731, 49623, 95277, 79542, 220405, 198664, 198557, 350420, 198672, 211854, 161883,
    322347, 2248, 159122, 2945, 12449, 16409, 151463, 291568, 348516, 70577, 38082, 1256, 1169,
    38961, 1150, 168478, 66982, 1782, 39881, 35268, 28136, 42978, 140199, 357750, 80965, 2397,
    255544, 35477, 96211, 196491, 96227, 282427, 149151, 253879, 42881, 2556, 311496, 189239,
    178944, 186676, 117973, 112473, 201140, 28968, 300093, 40685, 82420, 299221, 17803, 181290,
    139417, 239855, 280473, 229883, 110110, 140687, 112763, 160990, 143321, 170836, 218028, 85665,
    149220, 212530, 407636, 49198, 168624, 262130, 278027, 105082, 17180, 294851, 229617, 51193,
    262233, 5242, 66626, 97295, 98430, 268241, 270044, 67005, 161534, 79653, 12071, 116058,
    126966, 205925, 136529, 96194, 294126, 12365, 211063, 46299, 108919, 107333, 53006, 54448,
    304019, 62299, 158178, 370661, 208263, 152165, 229369, 292505, 29856, 107387, 56290, 272887,
    14966, 200361, 229503, 220519, 136783, 360468, 212216, 327373, 143862, 322613, 82553, 170305,
    217865, 325289, 211958, 153220, 5375, 304460, 190390, 5382, 3121, 236691, 130787, 84724,
    39801, 241301, 259274, 152496, 188482, 247131, 351941, 180672, 151747, 126259, 16944, 180992,
    31400, 72615, 17006, 127121, 273180, 190204, 30167, 51049, 105130, 83695, 193815, 47035,
    50256, 259082, 85414, 47140, 103844, 194325, 400641, 30566, 220878, 200761, 282613, 334922,
    178409, 273280, 305073, 43358, 418645, 367417, 132819, 244447, 362312, 425022, 326540, 18552,
    194520, 221587, 18768, 285000, 145057, 373945, 414090, 393780, 253078, 87137, 194582, 197901,
    383823, 313455, 352478, 102558, 395957, 237872, 89732, 275957, 120419, 215391, 249157, 315909,
    238155, 76473, 411566, 238221, 312035, 342165, 203409, 342226, 8970, 413799, 59860, 318642,
    160038, 51736, 307265, 184461, 314278, 388050, 328882, 99861, 419060, 121636, 77319, 350998,
    9813, 279486, 24709, 139714, 91839, 185073, 379315, 350040, 134916, 232919, 45131, 138341,
    241953]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -4, 3) (1, 0, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [111272, 26586, 93918, 94143, 260271, 43579, 125483, 64036, 27035, 163042, 802, 28289, 285661,
    43601, 43847, 254, 340521, 94190, 199433, 267993, 94981, 129934, 35985, 27982, 63067, 70070,
    48867, 269623, 115784, 193500, 53880, 125774, 68531, 108383, 142203, 2511, 54529, 294081,
    97763, 43305, 74104, 212899, 381686, 110600, 397463, 276963, 204692]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -8, 7) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [111272, 8, 102998, 38771, 114, 43847, 199433, 43562, 10030, 10597, 283, 94190, 94921, 802,
    127347, 38868, 115784, 108383, 311096, 94799, 12285, 269623, 80585, 147219, 331688, 2378,
    2511, 189805, 388289, 102129, 165991, 301954, 250520, 300680, 16113, 16183, 43305, 190883,
    353912, 41486, 67710, 393882, 396903]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -8, 5) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [111272, 8, 93918, 102998, 27035, 38771, 48166, 293194, 43562, 340521, 38868, 94190, 66, 12285,
    115784, 53880, 108383, 388289, 16113, 18664, 353912, 67710]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -8, 5) (1, 0, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [111272, 26586, 93918, 102998, 125483, 267635, 27035, 27003, 163042, 285661, 26702, 340521,
    94190, 108744, 267993, 79242, 94981, 129934, 48867, 115784, 193500, 35985, 125774, 68531,
    286935, 243658, 243763, 294081, 137036, 299263, 211051, 43305, 74104, 397463, 204692, 302885]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -8, 7) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8, 48101, 26601, 298910, 34396, 69667, 27078, 38771, 34509, 66778, 37539, 114, 27257, 94224,
    26627, 78906, 34340, 111316, 43562, 94010, 285994, 100677, 94182, 43628, 136265, 39218,
    111305, 10718, 186587, 215, 178917, 49251, 10661, 42708, 412986, 35439, 241188, 314938,
    195263, 293987, 228033, 310425, 104091, 38868, 115784, 44646, 139964, 802, 114880, 199663,
    195990, 108383, 311096, 28048, 35036, 150948, 208176, 34671, 70781, 125641, 163820, 147219,
    195350, 268110, 28114, 36028, 1469, 71340, 12449, 53943, 70577, 38082, 44017, 100993, 35922,
    80558, 28366, 115766, 227850, 2053, 68667, 2945, 12285, 158202, 39125, 293025, 49623, 63705,
    95277, 69218, 42978, 220405, 80965, 2397, 250171, 96227, 253879, 185782, 108919, 189239,
    112065, 241320, 272787, 322569, 131591, 117485, 293476, 110110, 360468, 294333, 112763,
    212490, 303277, 63411, 84964, 278027, 51049, 17180, 294851, 259082, 3542, 266840, 51193,
    16183, 262235, 16212, 35825, 38961, 1150, 48908, 1782, 105287, 140199, 148978, 130096, 126966,
    35477, 375295, 255869, 228328, 140595, 2519, 211063, 282427, 198664, 308930, 46299, 320461,
    81336, 96395, 178944, 178060, 44843, 151202, 54452, 163396, 294504, 302334, 167151, 299534,
    233895, 147703, 211958, 160990, 348516, 5382, 255752, 170364, 367365, 84768, 188482, 273113,
    4395, 229725, 126259, 16944, 159405, 72648, 168624, 36591, 212579, 280524, 239730, 301954,
    262130, 304870, 105082, 131060, 105124, 142428, 85760, 300680, 164350, 108455, 50256, 255002,
    16113, 85414, 40465, 47140, 194325, 74020, 220878, 74104, 425033, 218533, 132819, 362312,
    295200, 392702, 282809, 341236, 18484, 86821, 41486, 145474, 322073, 421067, 393780, 253078,
    335089, 419991, 194621, 379048, 331484, 421323, 102558, 396903, 219387, 419506, 324171,
    128161, 353012, 44994, 22853, 347353, 332911, 120572, 249157, 285854, 315909, 245886, 420553,
    411566, 421385, 264497, 342226, 361360, 343613, 249206, 77021, 69164, 51736, 367249, 388050,
    328882, 216124, 91438, 364041, 419087, 77319, 350998, 259557]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -4, 1) (1, 0, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [102998, 93922, 37521, 10030, 42741, 46034, 70113, 169403, 27708, 10892, 34794, 34745, 27089,
    272228, 150289, 179221, 69799, 175717, 94269, 100847, 100924, 205855, 147156, 168514, 272142,
    315972, 101539, 2274, 112182, 196422, 124499, 151463, 12178, 269623, 35421, 287245, 268474,
    299013, 269915, 166950, 404024, 159122, 82189, 27870, 30690, 196009, 49572, 1579, 261022,
    169218, 66982, 28558, 303710, 37969, 331688, 117384, 42881, 211826, 53006, 222055, 30947,
    28968, 72234, 136783, 102033, 389549, 212335, 127584, 113167, 85665, 74518, 273122, 198380,
    45559, 351089, 229617, 161619, 5242, 416840, 269062, 87137, 67710, 393882, 349063, 194582,
    89732, 225175, 275957, 238155, 413799, 59860, 318642, 160038, 177199, 260396, 99861, 421353,
    9813]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -8, 3) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [48164, 93922, 280293, 34353, 10234, 10002, 34794, 42741, 169403, 303686, 27195, 208122, 103034,
    157950, 27089, 10030, 79117, 43606, 150289, 272228, 27708, 180241, 94269, 205855, 211534,
    247970, 49664, 42579, 42849, 179221, 269623, 261032, 198152, 169543, 404024, 169457, 2296,
    268474, 112334, 158936, 124499, 280120, 4089, 389549, 239, 115430, 268222, 2274, 1579, 287245,
    79617, 10944, 303710, 36036, 163786, 127400, 12608, 331688, 357750, 248907, 117384, 211826,
    187427, 71358, 83092, 278100, 212335, 127584, 344263, 97121, 381682, 19268, 57538, 283889,
    260396, 410472, 340759]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -8, 1) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [102998, 48164, 280293, 10002, 10030, 42741, 43667, 79117, 39577, 43606, 303688, 179221, 157950,
    64483, 150289, 42849, 27708, 180241, 61583, 49664, 66, 94269, 303789, 169457, 45369, 198152,
    404024, 247990, 299013, 4089, 15779, 115430, 2274, 39389, 10944, 163786, 269949, 200811,
    331688, 357750, 236747, 248907, 46756, 80747, 211826, 187427, 71358, 325273, 30947, 103464,
    268591, 127836, 83092, 143820, 140687, 389545, 362113, 212335, 127584, 304753, 40352, 344263,
    105195, 200761, 5242, 153626, 19253, 19268, 227398, 353067, 402327, 59860, 375085, 99861,
    186868, 340759, 9819, 373289]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [102998, 48166, 69662, 439, 10002, 37521, 94847, 34745, 10892, 104429, 39577, 169403, 69746,
    108744, 94509, 66, 64483, 175717, 150289, 272228, 42849, 179221, 79117, 100924, 70113, 27870,
    101539, 196422, 168514, 272142, 303789, 169457, 12178, 35421, 287245, 299013, 124499, 166950,
    220171, 335669, 45369, 30690, 150830, 169218, 303710, 200811, 149151, 42881, 16409, 30947,
    4089, 136783, 140687, 82553, 107406, 127584, 317763, 116525, 105538, 151769, 229617, 200761,
    5242, 258617, 32234, 67710, 313455, 237872, 89732, 238155, 353067, 402327, 312035, 59860,
    215704, 160038, 425052, 186868, 9813]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [8, 48101, 21, 298910, 48166, 38771, 10002, 37539, 69667, 34396, 27078, 43606, 66, 66778, 69662,
    280293, 27257, 34340, 43562, 94182, 49251, 61583, 439, 129719, 94847, 43667, 26627, 94008,
    34671, 39577, 220356, 27642, 61627, 226456, 39218, 103229, 42708, 35439, 365070, 64483,
    169457, 199570, 303789, 42849, 38897, 310425, 311416, 45369, 63705, 139964, 291517, 38082,
    30690, 125641, 400885, 1469, 282499, 294318, 71340, 14111, 103290, 12178, 12285, 115784,
    39125, 161418, 1256, 29273, 96153, 127696, 200811, 80965, 126966, 140595, 282427, 149151,
    308930, 46299, 185782, 325273, 116372, 16409, 223605, 322569, 3035, 367356, 14448, 170420,
    159405, 66581, 243945, 36591, 239730, 84964, 3542, 5242, 40533, 1497, 163820, 147219, 48908,
    95633, 1663, 299013, 227850, 63210, 170099, 29321, 148978, 178944, 198672, 159105, 304006,
    54452, 128822, 149172, 97819, 348516, 212517, 170364, 351941, 291035, 50956, 55132, 151769,
    180992, 140857, 85698, 110200, 301954, 142428, 170473, 17180, 164350, 144211, 290209, 3472,
    261736, 335669, 194325, 425068, 415864, 323039, 402015, 290426, 133438, 372669, 86821, 394477,
    19268, 425082, 258617, 417777, 133569, 313439, 253078, 365789, 36947, 213949, 102558, 108652,
    238155, 243024, 411566, 353067, 8664, 402327, 278563, 342226, 59860, 314211, 99687, 425052,
    176978, 361060, 422399, 381463, 184555, 388697, 349834, 340759, 384228, 204369, 310072]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26601, 34509, 37521, 272142, 94198, 175717, 94224, 78906, 150289, 228033, 52611, 104091, 38868,
    311430, 34745, 108744, 178917, 27870, 94509, 717, 150948, 124499, 327134, 199663, 28114,
    43628, 70113, 104429, 35036, 70781, 290019, 108383, 303710, 42978, 36712, 259082, 35396,
    35421, 100993, 1150, 49623, 166950, 140199, 211063, 68667, 220171, 2945, 201140, 163396, 4395,
    407636, 229725, 168624, 304870, 105124, 170495, 300680, 85052, 98191, 85414, 5092, 159595,
    393780, 32234, 305596, 197901, 379048, 395957, 329793, 315909, 249206, 77021, 69164, 51736,
    195081, 379835, 271934, 328882, 216124, 91438, 364041, 419087, 350998, 259557]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -8, 3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26601, 107012, 114, 180241, 228033, 78906, 293987, 104091, 94261, 38868, 10718, 199663, 186587,
    150948, 802, 178917, 268110, 43624, 70781, 30706, 28114, 108383, 42978, 247855, 41198, 85052,
    35036, 35922, 39389, 1150, 49623, 115766, 1782, 63321, 195277, 228328, 248907, 253879, 320461,
    68667, 187427, 220171, 112065, 151202, 2945, 304255, 201140, 163396, 304753, 65385, 125847,
    229725, 132060, 212579, 304870, 105124, 3423, 300680, 15755, 85414, 153626, 309511, 379048,
    331484, 343560, 47539, 418475, 8814, 249206, 210347, 396514, 91438, 265039, 419087, 9819,
    373289]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -8, 1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [53392, 107012, 187, 94281, 37521, 107038, 94198, 26922, 53429, 459, 354, 180241, 157828, 717,
    959, 27870, 311430, 104213, 310175, 108744, 94261, 38868, 311050, 68364, 27873, 199663, 52611,
    43624, 53635, 379751, 30706, 39389, 13943, 13963, 54445, 171190, 36712, 178916, 10906, 35036,
    1150, 196129, 268110, 28549, 63321, 208839, 140199, 2349, 249729, 205946, 68667, 112065,
    304255, 163396, 65385, 125847, 31332, 218058, 181507, 97126, 105195, 5140, 159595, 323087,
    417082, 309511, 20244, 197901, 343560, 47539, 281823, 396514, 114686, 265039, 350998, 347836]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -8, 1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [111272, 93918, 26702, 267635, 34745, 104315, 340519, 104213, 124497, 53635, 379751, 68364,
    107038, 104429, 261039, 290019, 140199, 96249, 4371, 5092, 86517, 417082, 197901, 395953]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -8, 3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [111272, 21, 52536, 9971, 26601, 93918, 48166, 43554, 26702, 34396, 93957, 63177, 69662, 157798,
    104069, 123054, 94008, 66, 104091, 439, 157828, 226448, 340519, 43628, 175717, 68977, 52611,
    293194, 163042, 158163, 284627, 27168, 267635, 124499, 150289, 35439, 124883, 221067, 303058,
    34745, 10420, 139964, 891, 108744, 115404, 577, 280334, 272142, 48867, 109318, 161274, 222547,
    38897, 42849, 27806, 39193, 10547, 178045, 37521, 94198, 300231, 30690, 196009, 11672, 287245,
    49599, 243763, 240978, 261039, 150948, 150830, 100770, 272089, 104429, 35396, 129967, 44017,
    35421, 80542, 49872, 163820, 70811, 151066, 125774, 169218, 1663, 299013, 79542, 1220, 30807,
    209452, 3850, 304275, 40125, 370661, 241133, 66515, 291568, 304073, 244019, 108983, 317653,
    149172, 304794, 241301, 212530, 105082, 344084, 335669, 267187, 51229, 193868, 356710, 66626,
    97295, 61750, 49572, 161418, 64799, 38109, 43682, 290019, 147421, 95138, 80398, 79653, 115833,
    303710, 49648, 260893, 140199, 46265, 96153, 220405, 2421, 136529, 36126, 149151, 188244,
    12765, 80772, 286935, 212158, 259379, 104822, 255886, 344234, 69031, 186377, 116252, 253646,
    56282, 383511, 167112, 315010, 153089, 29832, 294081, 272104, 160932, 107387, 137036, 242427,
    14966, 239855, 198602, 244269, 236826, 348516, 300466, 125899, 50782, 40905, 347853, 226936,
    170836, 218028, 127474, 255752, 222400, 153271, 140755, 116986, 55062, 367356, 14448, 247131,
    407636, 291035, 50956, 180992, 49003, 49198, 118099, 36587, 84960, 181492, 30167, 51041,
    17128, 107523, 170495, 164350, 241403, 262147, 290209, 85052, 98191, 151991, 261736, 393432,
    270966, 5050, 63508, 5242, 86244, 419883, 326540, 18664, 149538, 425096, 285000, 86474,
    145057, 197901, 313455, 316291, 352476, 395957, 416003, 202841, 254220, 88893, 347029, 388218,
    403796, 255400, 403832, 419112, 326590, 405284, 146567, 289789, 335463, 122216, 285913,
    345822, 280698, 298165, 210533, 204580, 165645, 308305, 45131, 204692, 216992, 308386, 414697,
    160541, 236022, 422834, 354626, 334229, 205334]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26586, 37510, 48101, 124436, 34509, 78781, 26769, 27035, 94173, 94224, 260681, 27003, 242276,
    63067, 45867, 37539, 94038, 94016, 11373, 70404, 26826, 69862, 82420, 34671, 11512, 285661,
    299221, 200361, 71472, 50329, 235509, 397463, 342896]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -8, 7) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [48101, 124438, 34509, 34340, 26627, 94224, 260681, 66778, 37539, 163748, 94182, 34671, 53614,
    45867, 217578, 178917, 69862, 242276, 210730, 52637, 1469, 82420, 215, 64483, 400348, 100993,
    29273, 28114, 139998, 181290, 200361, 12285, 101539, 40533, 28558, 11372, 170099, 357750,
    116058, 198664, 46299, 129480, 40685, 299221, 268680, 39801, 168624, 369575, 284911, 105124,
    18768, 353912, 102558, 156944, 185343, 371358]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -8, 5) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [266309, 34340, 34509, 78781, 26769, 53429, 106960, 43606, 500, 37539, 34410, 66778, 27003,
    163748, 53614, 229037, 42936, 37743, 107186, 64934, 34513, 279243, 79242, 196632, 35109,
    272429, 260904, 35477, 282427, 46299, 97447, 116167, 250623, 29856, 130063, 117680, 153359,
    18046, 97126, 50329, 235509, 362638, 397463, 154526, 58674, 363108, 353491, 381309, 53373]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -8, 5) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [266309, 37510, 93929, 160676, 157769, 78781, 500, 53429, 26769, 34509, 26826, 124436, 94173,
    106960, 27003, 229037, 103061, 199762, 104613, 158927, 338250, 15260, 205412, 100971, 258416,
    272429, 127412, 198343, 97447, 82420, 299221, 130063, 320667, 74476, 117680, 196632, 82720,
    18046, 97126, 235509, 338181, 62060, 362638, 352402, 397463, 58674]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -8, 7) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [48101, 8, 298910, 10002, 43562, 26637, 48164, 66778, 103, 37539, 107012, 280293, 69667, 27078,
    27222, 43606, 100820, 129719, 104335, 43715, 61583, 147107, 10471, 48239, 49307, 70216, 94008,
    303688, 100677, 157950, 94085, 49241, 26970, 26836, 64035, 267, 38897, 310425, 115404, 163748,
    94458, 94261, 38868, 103124, 37803, 100849, 286071, 199663, 42849, 35812, 293857, 271373,
    249491, 61627, 104213, 114864, 49463, 291477, 180241, 233576, 45944, 69388, 169457, 129777,
    301771, 10925, 112130, 311069, 311416, 266421, 27873, 115430, 10735, 188386, 1465, 103488,
    38082, 115784, 1579, 52895, 12285, 35825, 1150, 48908, 205882, 53943, 45218, 35036, 28664,
    94610, 49623, 268110, 150764, 40533, 39389, 1283, 125641, 36028, 343364, 68667, 44166, 322712,
    291529, 14089, 3035, 44686, 95277, 44791, 112368, 136512, 140199, 193996, 248907, 404024,
    44843, 48337, 304006, 290145, 208897, 208942, 158200, 30706, 1497, 39522, 95104, 28252,
    229060, 35133, 80371, 195277, 272533, 116087, 190325, 97376, 180533, 294167, 236747, 136971,
    97425, 2061, 371383, 151147, 38287, 291549, 292885, 128820, 368553, 39125, 49572, 95631,
    293025, 108383, 284661, 70747, 95520, 195360, 290804, 46723, 140595, 247855, 45454, 130158,
    46299, 71340, 220496, 268538, 268304, 261225, 304255, 14912, 195307, 299063, 39548, 130362,
    282399, 180570, 320600, 13576, 163396, 360508, 143756, 237091, 147462, 357165, 168936, 261924,
    278071, 143820, 299516, 140687, 211951, 233895, 35704, 187786, 50697, 130709, 16563, 212490,
    217863, 117767, 212575, 137409, 206020, 126286, 212738, 130990, 36591, 3308, 132096, 301954,
    84964, 408416, 131128, 344261, 83750, 144211, 290209, 3472, 31580, 36700, 55264, 103805,
    46595, 46612, 212411, 212630, 177463, 273559, 211141, 304951, 164737, 205799, 240436, 200638,
    237207, 226706, 17499, 199974, 31813, 149348, 123909, 105195, 304361, 117306, 103844, 127900,
    250581, 262249, 131379, 51229, 131458, 294736, 149383, 241446, 31929, 43330, 72763, 74124,
    74206, 113553, 2519, 235490, 131591, 164492, 302334, 167151, 218278, 299534, 176096, 299249,
    316129, 196621, 262008, 316156, 160986, 115083, 140710, 268680, 319383, 143356, 65051, 84624,
    15210, 143383, 56365, 84715, 4248, 223027, 46955, 40273, 162249, 167476, 243909, 317781,
    278205, 65158, 118074, 286263, 36535, 125987, 310496, 164288, 312196, 249528, 309109, 5527,
    200520, 212579, 144100, 143449, 40352, 273478, 288357, 107523, 85760, 140891, 17180, 152690,
    300680, 55995, 36648, 151987, 43287, 49012, 312211, 249784, 282134, 17374, 209359, 45569,
    236954, 196647, 205770, 62425, 290063, 144477, 206129, 131339, 311673, 39815, 163274, 140551,
    295019, 240516, 365521, 218525, 329668, 250806, 353881, 181868, 316744, 320205, 273842,
    424792, 137784, 397901, 369362, 362401, 292544, 390763, 391448, 302695, 110458, 421601,
    211204, 425107, 300861, 243380, 368379, 415864, 316592, 213356, 400684, 425133, 6143, 56959,
    258598, 405504, 267298, 402015, 283064, 206951, 145374, 425136, 19268, 19311, 258617, 331881,
    41486, 310376, 86951, 145532, 348981, 218915, 313439, 310805, 309565, 358007, 293148, 237763,
    141273, 319712, 255436, 330429, 19997, 305774, 381816, 355660, 224079, 251390, 356953, 381871,
    425161, 230733, 228494, 388366, 20244, 305898, 424109, 372723, 263391, 411308, 395762, 395177,
    191356, 370785, 332236, 309662, 358175, 172042, 38623, 332267, 102558, 419746, 309724, 219387,
    394814, 76143, 334769, 76146, 361251, 243250, 120344, 306842, 397124, 188901, 324136, 324171,
    128161, 320981]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [353005, 129286, 227449, 414365, 324311, 401488, 343560, 155469, 425180, 283931, 353067, 184148,
    307057, 406653, 184188, 155570, 8699, 339978, 23285, 307101, 184250, 8814, 414859, 198063,
    420419, 370123, 284101, 59979, 174090, 264608, 314215, 37286, 420582, 9131, 60060, 360083,
    176526, 379277, 264639, 385406, 232150, 425184, 361060, 333075, 276463, 203813, 393533,
    189085, 348566, 349675, 174316, 386604, 339799, 300040, 179294, 411263, 425209, 203963,
    165404, 225418, 393338, 410502, 396256, 384751, 409238, 91256, 382365, 399234, 400807, 376881,
    264906, 425218, 297658, 363856, 375744, 402607, 257644, 180124, 420594, 340759, 314344,
    333229, 281292, 121666, 77291, 333252, 276828, 385296, 417519, 156671]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 26603, 34353, 34396, 9990, 48117, 69637, 38775, 93965, 48805, 10234, 34511, 10030, 34340,
    27257, 196411, 34794, 94430, 94182, 43628, 112127, 78906, 34530, 45170, 27089, 27195, 104091,
    123062, 208122, 111305, 27642, 94359, 79517, 43667, 280966, 114880, 49251, 177301, 150400,
    266536, 247974, 215, 186587, 179221, 94625, 211534, 142068, 34616, 271470, 271405, 299100,
    228033, 199190, 129689, 136226, 64483, 112159, 169543, 107054, 10718, 125779, 3742, 139964,
    802, 266383, 95466, 64174, 198152, 61726, 2298, 80429, 158936, 311096, 195263, 412986, 27837,
    294442, 235715, 44019, 268222, 1169, 35078, 95247, 142186, 1825, 28114, 48925, 72795, 36036,
    163786, 3726, 267684, 42978, 44118, 126966, 285494, 253879, 208895, 2070, 247990, 178944,
    81351, 228206, 95864, 163625, 128857, 143158, 127836, 137092, 273009, 389545, 56428, 85071,
    103290, 64670, 28489, 35062, 80573, 261022, 128709, 38961, 70798, 30723, 150963, 96128,
    136612, 63705, 28278, 105287, 180386, 107306, 282382, 148978, 12608, 193895, 46155, 13518,
    63632, 266895, 64989, 282427, 46756, 117384, 308930, 80747, 320461, 81336, 96395, 299435,
    372203, 187427, 221160, 178060, 151202, 400923, 286682, 272906, 239666, 83092, 189769, 112763,
    151689, 190102, 163646, 304753, 325218, 170364, 73620, 131979, 288216, 132060, 159405, 170463,
    239730, 62351, 41163, 142428, 67546, 304547, 85052, 171207, 255002, 144278, 270826, 181182,
    348133, 153626, 295200, 311228, 86821, 334383, 305491, 425244, 253078, 271057, 393900, 118764,
    98833, 335089, 118779, 283201, 379048, 237907, 377381, 360830, 44994, 22853, 411566, 23268,
    59629, 203409, 249206, 238521, 210347, 203857, 358808, 410472, 179843, 364258, 297745]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26685, 199433, 27154, 94232, 557, 42741, 44646, 127347, 302145, 178917, 128504, 199566, 10385,
    10273, 103034, 12035, 114842, 42579, 79117, 272228, 10661, 42708, 45855, 269623, 123261,
    268474, 205855, 49664, 81382, 4089, 259082, 52581, 64779, 147219, 136412, 71089, 79617,
    101614, 115766, 1662, 127400, 331688, 112959, 272464, 321372, 222396, 103464, 130674, 278100,
    147703, 127584, 170816, 189805, 167470, 84764, 313026, 209316, 97121, 31990, 381682, 194545,
    274421, 333801, 393780, 283889, 332936, 8665, 388050, 307783]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26685, 34383, 199433, 160677, 27154, 44646, 94232, 557, 361411, 268037, 302145, 107787, 27905,
    959, 10272, 103034, 10673, 199566, 42708, 64779, 268474, 149928, 185867, 97573, 272464, 81382,
    82738, 10661, 80484, 158255, 101614, 44074, 115766, 1662, 74276, 205855, 127400, 49120,
    268124, 321372, 28968, 217843, 147703, 170816, 97890, 83454, 209268, 313026, 209316, 348538,
    31990, 218623, 274421, 419950, 245774, 90179, 22967, 307208, 76897, 232133]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [21, 160677, 187, 199433, 66, 557, 34383, 178916, 260996, 107787, 27905, 103034, 959, 68364,
    10673, 28549, 49120, 49664, 261347, 11693, 147219, 158255, 101614, 44078, 115766, 95633, 1663,
    1782, 127400, 149928, 269949, 268124, 185867, 272464, 321372, 2961, 4089, 170816, 316714,
    209268, 348538, 85445, 123469, 305014, 194545, 274421, 333801, 419950, 425256, 232133, 314368]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21, 199433, 26685, 66, 27154, 178917, 260996, 959, 94224, 52581, 42708, 45855, 123261, 95633,
    12035, 49664, 259082, 147219, 101614, 44074, 115766, 1663, 63321, 149928, 269949, 112959,
    185867, 151228, 30947, 4089, 147703, 167470, 84764, 69069, 209316, 85414, 5140, 145661,
    333801, 8664, 76897, 388051, 307783, 9819]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 34353, 48117, 38771, 34383, 160677, 10049, 52558, 34340, 10234, 34794, 34511, 27257, 94430,
    196411, 94182, 107787, 43624, 69916, 26802, 27290, 34467, 78986, 49251, 27089, 128484, 34641,
    272228, 208122, 104091, 268037, 123062, 220331, 94358, 400, 44634, 871, 43667, 557, 354,
    27905, 220358, 270574, 266536, 187502, 361411, 215, 103034, 186587, 177301, 247974, 129689,
    10272, 180193, 49120, 302480, 179221, 211534, 35293, 271407, 959, 239, 259174, 10673, 266383,
    169543, 299100, 199190, 272040, 35951, 802, 96128, 101614, 198152, 80429, 72795, 10718,
    300359, 44078, 193878, 61726, 161329, 36036, 3742, 195263, 412986, 64960, 208895, 247990,
    272464, 103290, 64777, 108367, 28489, 70698, 268222, 260945, 95247, 28186, 12003, 2296,
    151021, 70592, 68531, 293885, 48925, 1662, 299133, 74276, 176009, 3726, 189559, 105287, 29321,
    189614, 148978, 44118, 116677, 282427, 285494, 2068, 294442, 185867, 247092, 261347, 189238,
    187427, 81351, 81382, 235715, 321372, 128857, 127836, 179084, 158733, 316714, 166355, 132060,
    62351, 85052, 197727, 171207, 126373, 123469, 131514, 70684, 44019, 35063, 1366, 199232, 1117,
    158255, 150963, 210945, 63705, 70725, 142802, 28278, 127400, 243687, 149928, 85601, 266895,
    109501, 80726, 268124, 81336, 108919, 299435, 198673, 2842, 159105, 178060, 116372, 163608,
    12449, 2961, 14111, 17835, 212469, 82502, 322743, 31127, 330190, 83092, 136795, 327370,
    170267, 150088, 362113, 284769, 16629, 170816, 240587, 325218, 43168, 40888, 97890, 83454,
    279634, 288197, 273410, 39800, 131973, 229515, 117782, 339711, 49837, 210996, 115132, 84851,
    209268, 30198, 144128, 30246, 362178, 273528, 131358, 229626, 85445, 305014, 287257, 143721,
    16290, 348753, 244359, 212822, 295200, 390391, 408713, 365622, 221637, 67636, 320828, 56943,
    86821, 383635, 171740, 177594, 334383, 287833, 194545, 418730, 419922, 274421, 419950, 269729,
    420370, 118764, 133883, 182727, 305962, 406496, 245774, 297006, 129022, 44994, 90062, 420396,
    347576, 90759, 174178, 60066, 232133, 388051, 259501, 410472, 378235, 257701, 38707, 24556]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [26603, 93965, 10030, 27154, 9990, 94232, 284606, 94286, 45170, 10128, 111305, 34616, 150400,
    136226, 10419, 112159, 42708, 157995, 268474, 199566, 1848, 104179, 268030, 125779, 94629,
    27837, 107054, 280966, 303981, 42978, 272089, 95466, 128709, 95194, 125765, 115766, 64949,
    114880, 282382, 97573, 143158, 239666, 189769, 163646, 170463, 239730, 304547, 236914, 270826,
    126477, 379048, 307208, 179843]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21, 26603, 10030, 93957, 157784, 94296, 470, 27154, 94286, 26854, 34616, 94232, 124456, 459,
    27837, 10128, 26734, 10419, 79682, 115762, 1848, 38130, 71365, 54421, 272089, 11693, 95194,
    125765, 42978, 181238, 170135, 101681, 308908, 185782, 116300, 97573, 130838, 205972, 315730,
    140908, 18151, 126413, 50338, 425268, 194932, 215786, 260413]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 138, 187, 27154, 470, 53394, 292405, 157784, 34614, 26854, 94286, 314920, 459, 10128,
    34444, 302471, 38130, 94296, 124456, 26734, 10419, 115463, 115762, 151028, 1848, 315730,
    18151, 66, 79682, 11693, 168458, 49727, 82815, 337182, 81704, 181238, 101681, 308908, 97573,
    28963, 346177, 40856, 205972, 84765, 16900, 170463, 239730, 140908, 126405, 50338, 425280,
    8664, 425268, 404602]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 26603, 10030, 93957, 187, 26854, 34616, 136226, 459, 310725, 287994, 27837, 79682, 38130,
    66, 68364, 11693, 128709, 95194, 115762, 49727, 125779, 303981, 42978, 181238, 308908, 185782,
    163625, 40856, 205972, 159405, 170463, 239730, 140908, 304547, 348538, 425280, 379048, 8664,
    425268, 179843]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [21, 34353, 38771, 160677, 48117, 52558, 187, 34383, 48805, 10049, 66, 10234, 196411, 38934,
    107787, 43624, 26922, 26802, 34548, 459, 34641, 10121, 208114, 107038, 26854, 44634, 45875,
    292405, 215, 208654, 354, 43677, 557, 205614, 64483, 103034, 189455, 94770, 220358, 253610,
    226448, 186587, 287994, 199190, 34444, 94104, 68364, 107804, 10673, 177301, 10718, 271470,
    79904, 195808, 10324, 63210, 802, 959, 163729, 94358, 79682, 108365, 80429, 205649, 27984,
    266383, 300359, 35201, 205545, 38130, 221449, 35063, 158255, 3742, 189559, 94548, 181238,
    294442, 185867, 201086, 127546, 228206, 28963, 103290, 35951, 11693, 1130, 198152, 136612,
    268465, 1663, 5309, 28278, 3726, 266485, 149928, 82815, 29321, 303981, 44118, 81704, 308908,
    195666, 117956, 229403, 206298, 270789, 205946, 178112, 247092, 261347, 64858, 189238, 187427,
    272464, 39751, 316714, 166363, 229969, 46648, 326375, 153543, 317733, 17595, 159550, 346797,
    123469, 303086, 44019, 70698, 268222, 35882, 1366, 43921, 210945, 44078, 293885, 49727,
    267664, 208198, 105287, 303967, 64960, 267684, 147267, 268527, 268124, 81336, 198673, 272485,
    201099, 14042, 321372, 240587, 131831, 258473, 291361, 43168, 40856, 226685, 118048, 130855,
    205972, 84764, 229515, 305038, 16900, 49837, 132060, 31435, 190182, 367300, 140857, 152551,
    85719, 170463, 239730, 110224, 140908, 46564, 3423, 337422, 229814, 178170, 218439, 190475,
    15852, 299582, 62386, 85817, 293689, 164730, 47076, 144459, 211038, 97090, 199961, 229626,
    126373, 56213, 5024, 85445, 126405, 50338, 282612, 16290, 145148, 105998, 67636, 256229,
    335890, 213360, 323039, 56943, 302006, 400171, 335951, 234184, 133626, 6583, 419922, 425280,
    274421, 419950, 133637, 248335, 267391, 138037, 148196, 401105, 256459, 224001, 118764,
    365803, 197916, 207195, 182727, 103917, 242551, 65956, 238228, 8664, 128332, 425268, 90759,
    174178, 203871, 222160, 393976, 349685, 246307, 326574, 378254, 321579, 184841, 396514,
    404602]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [41, 34794, 34511, 93957, 34467, 94182, 27257, 42950, 180193, 34340, 136226, 239, 293815, 94430,
    104091, 266536, 27837, 129689, 123062, 259174, 34671, 168458, 112703, 201367, 131514, 142068,
    28489, 1256, 95194, 147219, 61726, 1825, 63705, 36036, 127400, 148978, 177385, 116677, 288144,
    64835, 282427, 208895, 299435, 325218, 39800, 117782, 62351, 338167, 142428, 304547, 197727,
    365622, 383635, 145661, 194545, 418730, 333801, 420370, 378235, 179843]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [34794, 34511, 157784, 138, 27257, 53394, 34467, 210871, 470, 180193, 27905, 312809, 104091,
    34934, 266536, 239, 123062, 115503, 10128, 124456, 259174, 260945, 124525, 243580, 317547,
    94296, 272228, 26734, 64777, 68494, 35188, 168458, 161329, 151028, 136297, 270574, 101038,
    1848, 12669, 208895, 18151, 131514, 28489, 35041, 101614, 151011, 150977, 80444, 176009,
    353843, 35461, 148978, 64835, 2068, 299435, 346177, 281681, 222944, 39800, 315730, 209315,
    132570, 50329, 365622, 418730, 312341, 296076, 404286, 305962, 60066, 225405, 42000]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [34511, 138, 157784, 53394, 210871, 78806, 42950, 37675, 27870, 260806, 293815, 161223, 115503,
    205490, 312823, 104091, 107824, 272228, 470, 34934, 259174, 34671, 94296, 26734, 124525,
    68494, 35188, 168458, 161329, 151028, 38987, 63625, 243580, 317547, 243528, 101038, 177385,
    228160, 13040, 18151, 1539, 1267, 101614, 150977, 1676, 176009, 268481, 12669, 101681, 299435,
    346177, 195415, 281681, 222936, 310255, 315730, 139530, 31525, 338167, 211176, 113941, 251193,
    296076, 404286, 296128, 87613, 253754, 51664, 372067, 397177, 189061, 203983, 204262]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [34788, 34511, 138, 34340, 53392, 136226, 42950, 293815, 37675, 27870, 260806, 470, 293948,
    312823, 140006, 70131, 124525, 317547, 112703, 34671, 94847, 147219, 1825, 151028, 176009,
    243528, 384870, 291554, 31321, 74570, 30690, 1539, 1256, 1267, 150977, 72795, 353843, 209021,
    200079, 195415, 39800, 367356, 41056, 315730, 280503, 338167, 142428, 3407, 304547, 197727,
    181507, 46576, 153401, 152050, 113941, 222447, 333801, 133883, 305924, 87613, 253754, 397177,
    189061, 9459, 232163, 203983]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 38771, 69637, 34396, 93957, 187, 48805, 26685, 34340, 66, 94430, 27257, 26922, 38934,
    43624, 34530, 94847, 27195, 49251, 10304, 354, 140006, 142068, 43667, 178916, 64483, 68364,
    205379, 10324, 311050, 303789, 136226, 94104, 39218, 353843, 344028, 177301, 42598, 150280,
    271470, 158086, 27837, 205545, 314920, 45369, 310725, 161499, 80429, 34671, 1256, 158255, 959,
    108365, 63210, 185765, 147219, 72795, 38130, 205946, 112703, 5348, 35951, 128717, 29273,
    44074, 1825, 28604, 269949, 29321, 308930, 185867, 159105, 187680, 201086, 82238, 103290,
    64174, 70698, 71089, 61726, 136612, 1663, 28549, 61773, 149928, 44118, 321266, 2349, 46155,
    117384, 282499, 294318, 299435, 211826, 187427, 221160, 112065, 408605, 151228, 140857,
    243957, 41198, 197727, 15779, 131211, 153401, 18106, 65246, 126042, 159550, 346797, 74570,
    5140, 35882, 52813, 35231, 80398, 63705, 95633, 63321, 136624, 13518, 126966, 63632, 35477,
    228328, 64989, 282427, 127765, 372201, 40029, 14042, 116372, 95864, 240587, 97819, 53063,
    65385, 325218, 50768, 181388, 127646, 140386, 39800, 162238, 170364, 363935, 367356, 305038,
    31435, 159405, 280511, 171190, 152551, 69050, 170463, 239730, 144127, 411341, 142428, 140908,
    3407, 143528, 337422, 304547, 236914, 201367, 144278, 178170, 360538, 299582, 46628, 144320,
    85817, 164734, 31787, 261462, 97126, 74015, 312938, 131514, 105998, 320828, 323039, 56943,
    188683, 341570, 86821, 309511, 171780, 344504, 234184, 305491, 145661, 418730, 333801, 396853,
    422257, 401105, 399708, 305699, 87387, 305799, 365789, 98833, 323288, 197901, 197916, 418748,
    118841, 354781, 87613, 103917, 47539, 411566, 128332, 402325, 177173, 59685, 281823, 192812,
    342226, 425308, 259660, 321070, 358808, 339332, 378235, 23918, 337256, 232291, 425318, 232368,
    333204, 396514, 179843, 388697, 265039, 267570, 160130, 314368, 297745, 9819]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 34353, 9990, 10234, 34383, 68222, 112113, 94182, 208114, 129689, 215, 239, 45170, 27642,
    210751, 220356, 34616, 293948, 280966, 293987, 186587, 63301, 802, 253879, 294442, 266383,
    70781, 35078, 163786, 139964, 267684, 282382, 80660, 199900, 41163, 85052, 10718, 45855,
    150963, 286842, 28114, 299013, 3726, 280362, 268053, 180386, 80909, 221451, 42978, 80747,
    320461, 81336, 178944, 198672, 177368, 151202, 14111, 348516, 98023, 73620, 41056, 132060,
    321306, 4708, 62351, 3423, 69069, 209316, 229815, 255002, 38458, 16183, 181182, 369630,
    365622, 335890, 290426, 133438, 171740, 145677, 253078, 118764, 213949, 379048, 245871,
    245978, 210347, 204369]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 34353, 160677, 48117, 34511, 10234, 34383, 112113, 94182, 42950, 48820, 107787, 459, 34794,
    196411, 45170, 180193, 129689, 239, 302471, 266536, 215, 208122, 103034, 10673, 186587,
    220358, 557, 34616, 802, 294442, 34641, 28489, 11693, 280966, 267684, 282382, 247092, 316714,
    41163, 85052, 123469, 107038, 10718, 266383, 286842, 28114, 36036, 3726, 189559, 268053,
    180386, 64835, 208895, 270789, 199850, 272464, 321372, 14111, 132060, 62351, 46560, 270826,
    181182, 365622, 335890, 400171, 133455, 244818, 182297, 171740, 194545, 419922, 274421,
    133637, 118764, 379048]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [34353, 160677, 48117, 94281, 48820, 10234, 53392, 34383, 112113, 34641, 196411, 107787, 45875,
    34788, 459, 208114, 70131, 226456, 215, 292405, 10673, 312135, 94770, 243528, 195808, 205614,
    293948, 220356, 103299, 27870, 210751, 30690, 270789, 28963, 107038, 260877, 299013, 802,
    27984, 267684, 247092, 228206, 316714, 186024, 10718, 95467, 64662, 35414, 124525, 28278,
    280362, 189559, 94548, 64960, 200075, 199850, 198672, 321372, 291363, 140807, 41056, 211007,
    132060, 131028, 110224, 46564, 3423, 181507, 46576, 190475, 278237, 261488, 369630, 417082,
    381768, 133626, 419922, 218957, 393816, 19773, 57461, 118764, 365803, 355702, 323313, 305924,
    174178, 264826, 393976, 203983]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [9990, 37521, 27024, 69662, 48221, 53392, 94281, 94182, 112113, 148644, 34641, 293948, 228035,
    226456, 459, 45893, 27642, 103229, 205614, 79452, 70131, 260877, 220356, 61607, 34616, 27870,
    210751, 42708, 35078, 63301, 107038, 10906, 161418, 299013, 280966, 282382, 379751, 11672,
    125774, 249729, 198672, 44218, 14111, 316714, 85172, 10718, 45855, 64670, 104542, 70811,
    291517, 150963, 123261, 28114, 208839, 280362, 180386, 80909, 148978, 193895, 405467, 200075,
    149143, 199850, 177368, 54445, 360434, 164130, 28963, 107469, 348516, 98023, 73620, 14452,
    31332, 55132, 357830, 110200, 181507, 209316, 62387, 153485, 85320, 223453, 31854, 369630,
    244617, 417082, 133438, 57461, 118773, 369781, 103953, 238155, 8586, 203615, 413324, 297454,
    174468, 204369, 347836]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [48101, 298910, 100610, 315678, 52558, 38771, 48805, 26637, 48164, 68222, 100820, 27024, 129144,
    26922, 293771, 69705, 34641, 124473, 10121, 27220, 69834, 136217, 114842, 69746, 34671,
    107038, 94281, 106960, 27290, 94324, 126936, 226456, 64483, 37675, 52581, 107787, 43624,
    94358, 459, 94104, 285994, 354, 43677, 64153, 272265, 10640, 260806, 290997, 27873, 63987,
    311050, 379751, 10832, 205614, 310708, 205490, 271470, 94057, 292405, 136265, 27870, 310725,
    293815, 45814, 68364, 205545, 176929, 236347, 241188, 291479, 45944, 959, 195808, 108305,
    139904, 80059, 70442, 279847, 180304, 95281, 123129, 39259, 11198, 293963, 365070, 11950,
    42598, 312823, 220762, 11821, 68305, 94010, 108365, 220356, 104213, 114825, 287994, 150708,
    38987, 158086, 208243, 30690, 294027, 94610, 49623, 123523, 28274, 222183, 293948, 35882,
    28244, 44074, 150764, 95467, 35947, 140313, 46701, 39513, 39125, 158255, 71089, 124525, 95679,
    63210, 103488, 70698, 1283, 35985, 11839, 169598, 150977, 268222, 11672, 28332, 35231, 163881,
    28549, 280362, 147421, 38019, 13084, 103554, 308908, 195666, 12765, 3853, 249729, 166255,
    311496, 189238, 158553, 360454, 201086, 127546, 151197, 229460, 210988, 14076, 44218, 28963,
    95277, 208839, 30745, 130090, 96155, 375425, 180533, 294150, 294167, 80708, 241206, 136644,
    270789, 199850, 39987, 64858, 236522, 211826, 337977, 408605, 186926, 14042, 325273, 178842,
    290145, 195859, 304255, 360434, 35642, 163168, 97608, 201218, 137022, 54938, 50122, 164199,
    284725, 82455, 117468, 270915, 167012, 220451, 407609, 46265, 268481, 405467, 111580, 270068,
    130388, 109698, 242412, 241318, 54445, 164130, 383511, 152151, 167112, 136722, 272843, 130461,
    13321, 123660, 335599, 272099, 272996, 14333, 95949, 226620, 82510, 116467, 127842, 159182,
    299516, 127582, 16534, 340911, 242435, 140807, 107231, 310255, 170871, 304807, 31321, 49837,
    229536, 170434, 74548, 132045, 69050, 186024, 301962, 105702, 164318, 110224, 311188, 38409,
    338167, 55995, 44327, 179597, 85100, 337182, 81006, 81704, 190001, 229403, 325017, 206298,
    299413, 384870, 187750, 272814, 254521, 226847, 65356, 143752, 162109, 287900, 236753, 282525,
    112725, 402381, 151637, 159225, 189748, 15103, 229694, 143879, 143918, 190074, 193737, 17900,
    357181, 189776, 240587, 406964, 131831, 325289, 279364, 346266, 270165, 50763, 127874, 65421,
    140386, 286690, 222936, 118048, 83516, 223027, 15235, 163571, 236854, 243884, 73670, 259397,
    84768, 222273, 284865, 130905, 142383, 142398, 151769, 72545, 304508, 105047, 83615, 187193,
    288320, 139488, 309102, 55857, 188519, 110200, 139530, 113335, 170463, 31513, 40352, 83666,
    46560, 85007, 312982, 255855, 144185, 291708, 167570, 108332, 331715, 362178, 181507, 56454,
    50260, 38459, 319511, 178356, 178170, 334199, 299582, 65246, 17474, 144459, 200638, 326375,
    51158, 55486, 148709, 31854, 63656, 161619, 137644, 159550, 346797, 17699, 131503, 181633,
    261488, 55568, 43330, 303971, 198343, 196473, 200817, 169204, 142279, 125830, 397524, 17841,
    188457, 312974, 115045, 150088, 72383, 160986, 74399, 65051, 262362, 40892, 311593, 50768,
    74427, 181388, 127646, 72454, 229085, 130787, 126189, 50917, 105493, 176164, 229711, 113192,
    290088, 316714, 140825, 65525, 273162, 313090, 112828, 5468, 140451, 211007, 50976, 31435,
    36591, 239730, 262130, 178343, 209293, 288357, 56045, 43276, 43283, 36744, 312655, 310279,
    164396, 102281, 211143, 54694, 200600, 206758, 144420, 212424, 136902, 211038, 267160, 237207,
    208953, 209391]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [317735, 261462, 149976, 248056, 73998, 17595, 103850, 131365, 153003, 285442, 149383, 138874,
    193844, 36862, 72763, 354844, 262420, 199277, 98442, 319556, 351115, 221507, 354654, 364314,
    282759, 230106, 125301, 341206, 284948, 406695, 391192, 327424, 331749, 32094, 273917, 44375,
    334987, 67636, 368363, 341508, 300874, 213360, 106093, 425133, 113977, 425339, 290409, 251193,
    405506, 267298, 407050, 400171, 417082, 372669, 271033, 189378, 32135, 374715, 417703, 376289,
    67689, 145532, 305484, 234184, 177633, 333801, 247399, 213665, 332015, 414104, 182501, 332023,
    344711, 408811, 87336, 381816, 355660, 327691, 218985, 390848, 263308, 373892, 32401, 383769,
    219037, 256553, 207157, 316295, 251457, 6776, 305924, 87613, 253754, 146263, 32532, 388391,
    253128, 260361, 425356, 334769, 183968, 364073, 22643, 313942, 397124, 399845, 377381, 314040,
    301110, 155251, 283854, 393171, 215271, 421996, 248099, 155384, 173647, 375611, 47539, 348282,
    238207, 184148, 339958, 336402, 369498, 297221, 406653, 403491, 372067, 90462, 173861, 409149,
    394377, 342100, 402325, 155570, 328669, 238374, 8763, 399154, 284025, 425268, 322281, 353160,
    246040, 163299, 276199, 231981, 184300, 169307, 76876, 219459, 8979, 347548, 417588, 417624,
    289494, 269285, 281474, 289526, 345512, 203624, 420582, 174163, 184461, 184503, 425198, 60112,
    368026, 234471, 349603, 90888, 264701, 369001, 320374, 307399, 301189, 373191, 353327, 297454,
    345614, 412652, 425209, 165404, 393338, 178715, 91187, 409238, 371913, 60402, 178899, 343649,
    60429, 399216, 342479, 24117, 219567, 348055, 174518, 347718, 121541, 349785, 399264, 179857,
    24422, 99988, 371014, 177002, 204369, 156643, 398551, 134133, 297836, 121788, 222234, 314430,
    357323, 156739, 376933, 91884, 350704, 425374, 174827, 425380, 403701, 276963, 351380, 383262,
    377807, 92210, 390146, 301724, 326240, 122019, 122041, 345686, 342738, 374407, 386936, 257876,
    277089, 342758, 290661, 134679, 134694, 122077, 285322, 225978, 324651, 325475, 227606,
    252339, 52135, 371797, 210496, 52145, 165627, 301419, 25554, 378611, 265660, 61003, 391113,
    342937, 157109, 301461, 281541, 92824, 204681, 385343, 265701, 410737, 135197, 239039, 176697,
    92908, 410878, 403971, 308381, 92946, 169357, 412472, 149766, 420357, 329308, 370503, 34045,
    359222, 333481, 102964, 146793, 135408, 298400, 425397, 93062, 235977, 217075, 135490, 366979]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [21, 34396, 34340, 37521, 69662, 66, 43562, 66778, 26685, 10002, 187, 69667, 69811, 280293,
    128471, 34697, 27245, 34472, 38897, 49241, 27118, 43606, 163748, 10304, 61583, 107012, 260741,
    293776, 10324, 64035, 129719, 208489, 53392, 94458, 272149, 169457, 94166, 94847, 39218,
    45369, 316922, 48155, 79452, 112130, 240705, 11059, 139316, 64662, 52881, 136396, 180241,
    228035, 255580, 139297, 70628, 27562, 79031, 10924, 53972, 129965, 70969, 139998, 42849,
    38082, 35825, 30706, 29273, 221981, 107122, 79706, 1256, 229060, 95633, 299013, 227850,
    112703, 3035, 12178, 115784, 40533, 128717, 150749, 28664, 70811, 300570, 39548, 136612,
    80398, 1663, 63321, 116669, 205946, 294318, 159105, 187680, 291342, 322305, 5348, 103707,
    367356, 212575, 152551, 140484, 12285, 158200, 161418, 95104, 279575, 96124, 29321, 195368,
    290804, 375263, 130346, 209021, 140595, 282427, 149143, 142872, 282499, 221160, 151181,
    201099, 116372, 196543, 370661, 168529, 136709, 243773, 82419, 222871, 149017, 164212, 96594,
    209189, 29856, 53063, 197635, 180957, 291363, 40273, 137409, 357830, 280511, 243957, 5527,
    131028, 143449, 273222, 290209, 96977, 3472, 18106, 164734, 196661, 240436, 206129, 3576,
    40457, 163274, 103290, 368553, 49572, 1497, 28341, 147219, 38130, 294285, 44118, 80965, 63632,
    35477, 200075, 30806, 46281, 163125, 14027, 151228, 163396, 201687, 300613, 169752, 55699,
    137036, 97819, 40856, 116525, 281681, 226685, 98004, 98023, 278205, 46208, 260288, 14452,
    153313, 55190, 159428, 84964, 149268, 108443, 46533, 28638, 144127, 140872, 411341, 142428,
    83694, 140908, 236914, 144211, 17224, 273532, 309043, 261736, 46595, 218439, 281627, 326695,
    83843, 241011, 273559, 304951, 153485, 229867, 223453, 344201, 56171, 311673, 167627, 5024,
    131379, 259291, 144546, 206197, 141193, 145127, 369630, 421601, 105998, 425413, 365649,
    316592, 355505, 323039, 19268, 274401, 362687, 133620, 311311, 19773, 227075, 32296, 57461,
    146027, 138131, 57669, 323313, 296058, 103917, 155454, 155469, 287858, 65956, 243024, 347986,
    386873, 8814, 413985, 342226, 425308, 155940, 402974, 334111, 379277, 9227, 422404, 339352,
    349685, 246218, 393999, 411259, 425424, 53271, 203983, 398140, 399234, 24143, 345654, 387473,
    264906, 174470, 339520, 396514, 421358, 160130, 317015, 77486, 371947, 384320, 280261, 387957,
    407928, 373680, 410620, 25232, 238871, 277194, 298338]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -4, -1) (1, 0, 1)
  c44 = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [8, 48221, 103, 26865, 94430, 38934, 64454, 112113, 26836, 27078, 108744, 94261, 70216, 10735,
    199663, 37539, 516, 10906, 280966, 38868, 140006, 37803, 293857, 271373, 161499, 163797,
    42985, 34530, 45855, 53943, 45218, 1267, 39389, 266639, 291517, 1825, 29306, 205882, 49463,
    149928, 180386, 35036, 268110, 63705, 72795, 189559, 140074, 248905, 68667, 13943, 299435,
    220171, 14912, 95864, 167491, 36535, 31332, 55132, 312211, 153401, 96023, 105142, 196645,
    369410, 344504, 309565, 64423, 352341, 98847, 118773, 323288, 392078, 343560, 353026, 128332,
    203615, 314211, 425446, 267570]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -8, -1) (1, 0, 1)
  c45 = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [93957, 38934, 115367, 248199, 26836, 39274, 94261, 27078, 38868, 48519, 34444, 10673, 10735,
    70216, 35812, 266383, 269932, 208654, 107824, 199663, 100958, 37539, 208114, 311416, 161499,
    108277, 293857, 10530, 300231, 253610, 53865, 45789, 140006, 271373, 268236, 39389, 205882,
    49463, 52918, 42985, 199190, 53943, 35414, 1267, 163797, 1150, 80429, 3724, 189559, 233576,
    149928, 64964, 382673, 190325, 97376, 248905, 228206, 169652, 164564, 206020, 199974, 35036,
    158236, 43921, 35133, 63705, 94548, 267684, 136512, 85600, 112599, 136971, 68667, 44166,
    209130, 187427, 14912, 72046, 208282, 82466, 220831, 53091, 205985, 56387, 117767, 36535,
    31332, 108035, 310496, 194270, 30198, 151926, 31580, 312215, 46576, 153401, 190475, 46628,
    85817, 85258, 262385, 196647, 30506, 194365, 256229, 213356, 258598, 309565, 218957, 352320,
    393816, 207093, 323288, 38623, 343560, 128332, 276129, 90618, 197527, 184484, 264826, 328936,
    267570, 286140, 345872, 61103, 401798, 420209, 265836, 388250, 239159]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -8, -3) (1, 0, 1)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [27071, 232, 78875, 38934, 26865, 10128, 27078, 115367, 64454, 39274, 10673, 248199, 285439,
    267992, 34444, 48519, 266383, 107824, 35812, 161499, 39076, 26769, 208654, 69945, 108277,
    1355, 266639, 1519, 29306, 94548, 284627, 100958, 45789, 271373, 1267, 320576, 163797, 151028,
    176009, 205882, 166011, 247834, 149928, 180386, 42985, 3991, 201139, 79123, 79266, 268236,
    68371, 39389, 49614, 3724, 140074, 360404, 170188, 303181, 222400, 130855, 115600, 53943,
    35414, 35036, 158236, 101577, 44110, 189559, 52918, 382673, 85600, 112599, 208868, 248905,
    68667, 13943, 209130, 4015, 82123, 29709, 14912, 221175, 272831, 282438, 38344, 291568, 50597,
    82466, 97834, 102084, 53091, 205985, 167495, 36535, 181017, 200469, 229584, 4791, 30198,
    151926, 4873, 188545, 18048, 374451, 153400, 190475, 111669, 83930, 262385, 181157, 288348,
    242927, 278234, 181736, 30506, 193828, 340800, 401020, 256229, 86647, 305596, 352341, 207093,
    394601, 138158, 38623, 166197, 215454, 90327, 23296, 173928, 47688, 184484, 378224, 328936,
    176545, 425446, 286140, 226008, 413387, 401798, 425467, 34078]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -8, -3) (1, 0, 1)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [266309, 26702, 27071, 112113, 26865, 340519, 247943, 64454, 232, 39274, 93957, 26838, 42936,
    222552, 285439, 63177, 53413, 108744, 157882, 94585, 266356, 516, 108277, 267635, 312799,
    79123, 312128, 53788, 29306, 199608, 284627, 26769, 267992, 139068, 300231, 266639, 163797,
    63265, 52918, 125483, 45855, 293859, 28167, 1355, 320576, 1519, 1774, 49614, 127401, 3724,
    166011, 70284, 180386, 13943, 68685, 102106, 222400, 45788, 44017, 45218, 1267, 287245,
    125774, 35109, 72795, 95509, 147156, 42985, 12628, 288048, 112599, 140074, 209130, 4015,
    112473, 291568, 82466, 102084, 53091, 31332, 55132, 30198, 4873, 188545, 164350, 374451,
    153401, 96023, 83930, 288348, 278234, 181736, 17557, 267187, 105247, 340800, 352341, 138158,
    166197, 90327, 203615, 307254, 347665, 176545, 60313, 282006, 401798]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -8, -1) (1, 0, 1)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 34396, 48117, 66, 187, 100705, 78806, 157817, 34788, 128471, 196411, 280293, 104069,
    193341, 27078, 48239, 115367, 49245, 38934, 199190, 38897, 267, 34444, 103061, 248199, 64035,
    39274, 61583, 45789, 107012, 10324, 208114, 10673, 10735, 208654, 34576, 45875, 79266, 266383,
    272149, 139316, 79762, 94458, 79452, 240705, 163729, 470, 103034, 112130, 253610, 94548,
    52918, 107824, 48519, 10304, 271373, 79904, 255580, 100958, 243496, 48155, 108277, 139305,
    317547, 150606, 319317, 160879, 35812, 176009, 205882, 163797, 70628, 161499, 38082, 1539,
    158200, 35063, 30716, 39389, 29273, 52881, 198152, 103391, 79996, 79031, 53972, 44019, 35825,
    1366, 1267, 95104, 233644, 158236, 28664, 1130, 63265, 80360, 210945, 48908, 136612, 115833,
    80444, 44110, 3724, 189559, 233576, 3035, 79682, 115784, 268236, 35188, 71513, 40533, 11693,
    39522, 28341, 1150, 300570, 39548, 95633, 199769, 1676, 151028, 149928, 38130, 42985, 190325,
    205946, 272466, 291342, 50558, 136709, 140348, 140144, 54560, 164212, 56387, 70582, 260834,
    268241, 96100, 35133, 80371, 268096, 268465, 1663, 267664, 105256, 82815, 29321, 189614,
    382673, 84347, 177385, 375263, 35477, 198640, 97376, 112599, 112935, 136971, 127070, 208868,
    46281, 248905, 266899, 335553, 30882, 247092, 261347, 36296, 159105, 82123, 222858, 129171,
    201099, 228206, 261210, 61918, 103707, 341073, 169652, 96594, 54959, 103442, 201244, 140356,
    258473, 197635, 195415, 40273, 189862, 170375, 130855, 36535, 31300, 212575, 137409, 164288,
    72584, 15458, 65572, 206020, 200469, 5527, 149078, 218340, 140908, 200560, 96977, 85030,
    55448, 53943, 103290, 12285, 35414, 44686, 101577, 43921, 188386, 36028, 64964, 267684, 44118,
    13532, 209021, 268124, 142872, 13040, 82154, 116372, 72993, 170198, 370661, 147384, 38344,
    331056, 248914, 167355, 53016, 299494, 130067, 82466, 137036, 220831, 116491, 338114, 143321,
    15210, 282699, 281681, 226685, 164585, 3178, 149216, 82660, 147755, 84764, 36515, 255336,
    164278, 166363, 61965, 310496, 181017, 197681, 200417, 250390, 53134, 312196, 315730, 105660,
    244098, 41105, 280503, 45539, 194270, 170976, 196632, 30198, 151926, 147808, 331669, 206676,
    273222, 144211, 290209, 273532, 209315, 56075, 187517, 167257, 15760, 229825, 312215, 138847,
    319348, 46576, 46595, 218439, 190479, 111669, 281631, 62386, 361639, 85262, 273559, 18106,
    153481, 164730, 255979, 164737, 240436, 242927, 56171, 252939, 327339, 16075, 50290, 311673,
    161027, 117306, 5024, 30506, 131379, 17634, 193828, 153038, 196254, 194365, 312281, 313271,
    268921, 145127, 105998, 425413, 244627, 256229, 133328, 316592, 417050, 323039, 106127,
    425473, 182315, 362679, 6583, 248335, 218957, 352320, 256497, 207093, 332131, 118764, 365803,
    138158, 207195, 296058, 146172, 103917, 38623, 166197, 367870, 349425, 342017, 65956, 348298,
    51664, 120875, 363373, 8814, 173928, 342270, 291942, 276257, 59872, 121125, 187572, 47688,
    60067, 379277, 9227, 393976, 328908, 328936, 343904, 203983, 204003, 422161, 24088, 403610,
    247554, 396514, 174607, 424928, 160130, 317015, 373680, 234712, 226008, 403123, 25222, 410620,
    353519, 277194, 424538, 279749, 345872, 238973, 324754, 378677, 135161, 61103, 135273, 420209,
    258179, 265744, 284434, 157211, 34078]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -4, -3) (1, 0, 1)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [160677, 37521, 37539, 34340, 43562, 69667, 10002, 34383, 66778, 293776, 43715, 26734, 43606,
    94261, 49307, 53392, 163748, 44634, 70216, 169457, 293857, 316922, 199663, 139998, 94847,
    10530, 27562, 112703, 166310, 300361, 2298, 136396, 46078, 140006, 311416, 300231, 161418,
    128717, 63625, 49463, 53865, 149143, 272485, 322305, 240961, 250155, 248935, 201329, 3323,
    42849, 35036, 49572, 1256, 10944, 294285, 63632, 187427, 151181, 151228, 168529, 222871,
    254929, 208282, 209189, 153208, 116940, 53091, 118074, 367356, 46208, 260288, 239721, 357830,
    46533, 3407, 3472, 31580, 223453, 211176, 153543, 123909, 163274, 152050, 369630, 365649,
    213356, 258598, 302006, 133620, 419922, 57461, 343560, 155469, 128332, 90572, 420419, 342226,
    425308, 381124, 345475, 176526, 316521, 422404, 121154, 411263, 247536, 24143, 336903, 269411,
    325636, 322175, 265836, 239159]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -8, -5) (1, 0, 1)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8, 166768, 37539, 160677, 150264, 138, 34383, 34548, 199413, 272228, 26734, 161246, 44634,
    43606, 49307, 169457, 114864, 27687, 10128, 161223, 115389, 94296, 94261, 38876, 70216, 61690,
    272309, 243580, 107804, 180270, 26802, 43715, 49572, 80608, 115404, 69945, 161322, 311416,
    42849, 53961, 64878, 2298, 63625, 304153, 304370, 140074, 272485, 83350, 175923, 143946,
    116940, 53091, 287220, 118074, 68696, 170402, 117782, 309086, 339711, 137382, 132060, 84903,
    85719, 201329, 3323, 4846, 132597, 309246, 211176, 123909, 163274, 152989, 17656, 201859,
    302006, 258617, 335951, 309573, 332236, 420419, 410383, 345475, 9101, 174178, 176526, 316521,
    291146, 156268, 333212]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -8, -7) (1, 0, 1)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [8, 166768, 37539, 160677, 78923, 150264, 138, 10002, 34383, 199413, 161246, 26734, 43606,
    34548, 44634, 317005, 232, 45177, 360399, 34472, 842, 10128, 115389, 26940, 161223, 94261,
    79123, 199485, 157995, 48960, 61690, 272309, 11886, 180270, 29730, 147121, 1355, 320590,
    53740, 322305, 69945, 161418, 64878, 80608, 44053, 279574, 291514, 49614, 101103, 71036,
    63625, 136346, 109405, 140074, 3869, 151228, 201128, 116940, 53091, 118075, 46208, 309086,
    339711, 132060, 268194, 98050, 3323, 4873, 3472, 83930, 132597, 309232, 331548, 409663,
    201859, 213356, 19099, 309573, 310838, 324340, 90572, 402922, 410383, 345475, 169068, 9101,
    174178, 316521, 291146, 121154, 397287]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -8, -7) (1, 0, 1)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [166768, 37521, 26685, 69662, 34340, 43562, 10002, 232, 150264, 27071, 66778, 267992, 34472,
    78875, 115389, 43606, 94261, 161223, 26734, 79123, 199413, 64662, 27118, 34697, 199485,
    317005, 10128, 69811, 260741, 303815, 49572, 284627, 27562, 139998, 53392, 69945, 1355,
    128717, 80608, 70969, 1519, 5348, 147121, 35896, 279575, 320590, 299013, 311097, 63625,
    112703, 29709, 322305, 14912, 3407, 3472, 39078, 94847, 42849, 161418, 64878, 44053, 147219,
    96124, 49614, 11059, 101103, 294285, 149143, 140074, 136661, 163125, 151228, 163396, 221175,
    282438, 222871, 303181, 209189, 116940, 53091, 46208, 260288, 309086, 339711, 132060, 229584,
    46533, 140484, 4873, 261736, 83930, 229867, 132597, 181157, 309232, 340800, 145108, 369630,
    422848, 19099, 133620, 146027, 312389, 310838, 155469, 410383, 425308, 9101, 174178, 316521,
    422404, 9472, 378224, 397287, 286140, 333510]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -8, -5) (1, 0, 1)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [21, 266309, 34396, 166768, 69662, 66, 266331, 187, 100705, 10002, 150264, 78806, 157817,
    280293, 34472, 78875, 10128, 34444, 27071, 161223, 38934, 49245, 232, 115389, 64035, 208489,
    53392, 26769, 199413, 66349, 10673, 115367, 104069, 10324, 39274, 34576, 208654, 69945,
    317005, 39219, 267992, 147121, 79266, 53541, 266383, 45369, 127269, 45875, 157987, 107824,
    38882, 79452, 303815, 34730, 94166, 375980, 222552, 52918, 79123, 108277, 139305, 266443,
    271373, 39548, 66799, 79904, 94548, 255580, 470, 10304, 199485, 64670, 44110, 180270, 247834,
    284627, 100958, 27118, 48155, 53972, 1355, 1366, 320590, 327134, 158200, 30716, 29273, 101103,
    107149, 35825, 70907, 80608, 1519, 299013, 11886, 236155, 35352, 10772, 35188, 1539, 71513,
    64878, 68371, 1267, 48592, 63265, 229060, 136612, 311097, 176009, 127401, 3724, 205882,
    149928, 42985, 209035, 112935, 205946, 48960, 116325, 291342, 29730, 55969, 85030, 79031,
    79682, 260834, 35896, 103519, 1611, 291514, 49614, 300285, 199769, 151028, 1204, 189559,
    63625, 312866, 270770, 199808, 304164, 208868, 209130, 294318, 294255, 82123, 272770, 294470,
    311121, 201099, 201114, 29709, 228206, 28976, 304050, 136709, 241132, 303181, 101885, 96594,
    137036, 14300, 338114, 222400, 309086, 164288, 98050, 140908, 143526, 188545, 200560, 96977,
    3472, 261736, 255979, 240436, 309232, 55448, 16074, 171126, 72689, 53943, 269628, 35414,
    161418, 70938, 96100, 44053, 28341, 1130, 299113, 300570, 95633, 188390, 1676, 71036, 103391,
    64932, 70628, 66431, 380106, 116046, 61825, 177385, 375263, 198640, 112599, 195280, 140074,
    3869, 38007, 46281, 142872, 151228, 302594, 13139, 272831, 282438, 38344, 82419, 235728,
    331056, 140348, 140144, 341073, 50597, 299494, 130067, 82466, 201244, 220831, 55717, 304773,
    102106, 116491, 83371, 73431, 195415, 96825, 137232, 116940, 250659, 53091, 281681, 226685,
    261627, 97931, 40273, 147747, 130855, 118075, 46208, 255336, 339711, 229964, 181017, 15458,
    132060, 261416, 206020, 200469, 229584, 194270, 280524, 55247, 161006, 30198, 151926, 140484,
    4873, 206676, 41198, 290209, 30279, 15698, 282244, 187517, 167257, 152832, 110303, 281631,
    62386, 85262, 85276, 190276, 83930, 132597, 152938, 17467, 181157, 144444, 242927, 327339,
    278234, 261845, 228425, 267187, 193828, 17683, 105247, 153038, 340800, 206209, 145108, 244627,
    133328, 396452, 413035, 413051, 365718, 19099, 220223, 222440, 19445, 305596, 248335, 358065,
    207093, 146027, 202617, 138158, 310838, 146172, 32484, 103917, 38623, 66728, 349425, 342017,
    243024, 159989, 215454, 360881, 90533, 8814, 173928, 8926, 48378, 410383, 59872, 347601, 9101,
    174178, 33562, 193004, 291146, 328928, 176545, 346159, 349696, 203983, 362034, 24088, 387473,
    424928, 160130, 347822, 307850, 318929, 371947, 373680, 286140, 226008, 78256, 383378, 258179,
    414907, 34078, 333510]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -4, -3) (1, 0, 1)
  c54 = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [93929, 43562, 52689, 37521, 64519, 38897, 69811, 66778, 267, 112130, 45789, 208114, 27078,
    94458, 107012, 199190, 34697, 233644, 44811, 317547, 126951, 28167, 44019, 70969, 150606,
    388258, 233576, 180386, 116109, 35477, 127070, 159105, 322305, 5348, 3035, 115784, 268236,
    35063, 28506, 79706, 39522, 279575, 28664, 96124, 70811, 63321, 71050, 30806, 253739, 185836,
    3991, 261347, 163125, 370661, 209189, 197635, 4791, 144127, 240500, 229867, 152050, 170601,
    145127, 323039, 133620, 352341, 296058, 425308, 425424, 243096]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -8, -5) (1, 0, 1)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [8, 48117, 38897, 27078, 196411, 193341, 161246, 44634, 189448, 34548, 112130, 26940, 208114,
    39389, 26734, 43882, 163729, 45177, 100971, 317547, 160879, 107012, 94458, 45789, 11693,
    39522, 233644, 70969, 1453, 116109, 127070, 159105, 5348, 50558, 3035, 103061, 100980, 44019,
    279574, 198152, 266485, 150606, 233576, 109405, 35477, 190325, 185836, 261347, 82139, 197635,
    36535, 315730, 243182, 147808, 3407, 14670, 331548, 170601, 145127, 201859, 207195, 296058,
    169068, 204003, 403610]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -8, -7) (1, 0, 1)
  c56 = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9949]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -8, -7) (1, 0, 1)
  c57 = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [26587, 93910, 93929, 43554, 52689, 64519, 66324, 79184, 293641, 37521, 66778, 107012, 139068,
    61583, 79248, 147156, 180243, 63179, 45788, 239544, 10256, 27170, 34697, 100971, 312128,
    293907, 70969, 44811, 180386, 15340, 261432, 18048, 94847, 310133, 44017, 240978, 279575,
    96124, 72795, 29306, 71050, 859, 116109, 35477, 253739, 3991, 163125, 261310, 209189, 51041,
    364413, 167587, 240500, 399640, 288348, 14670, 170601, 352341, 383367, 414449, 425424, 156465,
    69305, 401831]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -8, -5) (1, 0, 1)
  c58 = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [266309, 102998, 34396, 34340, 37521, 69662, 43554, 66778, 10039, 52689, 10002, 280295, 78875,
    27071, 285439, 64519, 208489, 64454, 107012, 63179, 26769, 10128, 34472, 27245, 10385, 10304,
    53413, 10256, 139068, 26865, 10273, 43606, 232, 10324, 45788, 49245, 108277, 39274, 280317,
    69945, 222467, 53392, 94458, 312799, 280765, 61583, 100925, 157987, 79554, 157882, 27118,
    10906, 103360, 28167, 79123, 11712, 516, 79266, 27708, 79442, 10924, 94981, 34730, 166011,
    126951, 267992, 107824, 48155, 79184, 303815, 312128, 717, 70628, 70284, 282289, 94847,
    100868, 64670, 1355, 180303, 100958, 52918, 34754, 139305, 320576, 1519, 109417, 136363,
    129719, 44017, 368553, 240978, 266639, 63321, 44811, 29306, 859, 388268, 236155, 284627,
    209130, 158200, 1267, 147219, 63265, 49614, 11059, 299013, 311097, 3724, 205946, 3991, 4015,
    291342, 5348, 27170, 45218, 35896, 28506, 1256, 53788, 11998, 96124, 70811, 70969, 1774,
    35109, 72795, 284661, 127401, 71050, 180386, 42985, 185836, 13943, 163125, 311121, 201099,
    13102, 322305, 136709, 103290, 12178, 129965, 35188, 70907, 52809, 279575, 1611, 1625, 310438,
    188390, 375263, 253739, 282427, 149143, 140074, 3869, 142872, 294318, 375675, 178060, 151228,
    312895, 211556, 13300, 209189, 95974, 303270, 402659, 222400, 117724, 140484, 188545, 96977,
    3472, 83930, 164734, 196661, 55448, 340800, 79682, 68371, 168458, 1130, 39401, 293025, 38130,
    116046, 12628, 81043, 30806, 46281, 81351, 371538, 82186, 201669, 29709, 3018, 170188, 304265,
    28976, 169752, 82419, 110063, 140348, 242299, 149017, 291568, 50597, 164220, 63745, 101885,
    348613, 96594, 261310, 29856, 82466, 286673, 105401, 299534, 299249, 72341, 130735, 31249,
    102084, 304773, 102106, 197635, 96796, 180957, 129351, 291363, 137232, 116940, 140726, 53091,
    281681, 98004, 98023, 300525, 167495, 339711, 180715, 125966, 229584, 98058, 334859, 131028,
    15598, 4873, 290223, 315109, 261432, 261736, 18048, 240500, 55305, 374451, 153400, 399640,
    241011, 304930, 15976, 279419, 229867, 17467, 181157, 288348, 56171, 16047, 278234, 3576,
    311675, 209403, 294376, 267187, 171126, 105247, 170601, 206197, 206209, 254539, 213471,
    222440, 413128, 87001, 295728, 191202, 133620, 305596, 311311, 352341, 57461, 207095, 146027,
    138158, 417273, 128175, 89784, 227408, 414349, 90075, 168046, 66728, 342017, 287858, 243024,
    90240, 215454, 303421, 90327, 155681, 356332, 412584, 307254, 90747, 377733, 422404, 176545,
    203983, 418318, 24143, 345654, 387473, 156465, 9599, 24243, 421358, 307850, 379688, 219655,
    377468, 331466, 300150, 278782, 148419, 318929, 371947, 345742, 382432, 253476, 421886,
    350109, 92927, 308419, 410645, 34078]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -4, -1) (1, 0, 1)
  c59 = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [21, 48114, 93918, 69811, 340519, 187, 34697, 247943, 382, 66, 94585, 163748, 260741, 286003,
    45855, 240705, 49572, 29273, 267635, 30716, 293907, 163797, 199608, 159105, 14935, 35825,
    1539, 287245, 52881, 95509, 18106, 240436, 150749, 290019, 125774, 80398, 169218, 1663, 28715,
    176009, 195368, 288048, 35477, 142853, 116372, 29730, 294488, 112473, 163396, 201687, 168529,
    222871, 250406, 116491, 279909, 42916, 229964, 31332, 55132, 243957, 233783, 164350, 144211,
    96023, 175828, 132597, 65733, 272964, 167627, 72689, 20200, 296058, 103917, 299774, 59955,
    314238, 422170, 160130, 114730, 221876, 25232, 298338]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -8, -1) (1, 0, 1)
  c60 = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 69811, 93929, 38934, 34697, 187, 39219, 66, 161223, 208654, 260741, 271373, 222552, 34444,
    163748, 147121, 79248, 266443, 180241, 45369, 53972, 30716, 163797, 29273, 94548, 94166, 470,
    79031, 240705, 35825, 149928, 53541, 10772, 79706, 52881, 169218, 151028, 205882, 35477,
    159105, 116372, 338114, 240436, 112130, 53943, 266862, 35414, 28664, 300570, 39548, 101103,
    136612, 61797, 1663, 44110, 189559, 147156, 29321, 282499, 247167, 221160, 196543, 163396,
    201687, 3035, 304050, 168529, 38344, 241132, 222871, 116491, 83371, 40273, 73562, 130855,
    309086, 229964, 55132, 137409, 65555, 181017, 144127, 18106, 132597, 242927, 193828, 17683,
    145127, 296058, 103917, 38623, 349425, 337827, 425308, 59872, 23711, 425424, 53271, 160130,
    221876, 416190, 138402]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -8, -3) (1, 0, 1)
  c61 = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [26587, 93910, 233536, 66, 34697, 93929, 27787, 187, 247943, 382, 66324, 107002, 45831, 29273,
    287372, 208654, 266443, 271373, 361411, 351557, 94166, 147121, 79252, 45369, 180243, 319323,
    94548, 161223, 53972, 30716, 29730, 239544, 260915, 35825, 1663, 44110, 109356, 294255, 14935,
    240436, 34444, 100971, 10772, 266862, 35414, 1366, 291514, 101103, 95633, 169218, 199769,
    151028, 28715, 205882, 116109, 35477, 293218, 142853, 28959, 294470, 303155, 38344, 159190,
    268346, 278111, 46926, 50702, 261610, 317106, 130855, 229964, 55132, 65555, 181017, 4709,
    55247, 51041, 161006, 30214, 132597, 309232, 193828, 5624, 274616, 260124, 103917, 393922,
    235073, 382138, 347329, 413270, 59872, 314238, 174178, 23711, 349696, 422170, 69305, 301251,
    292001, 77757, 375120, 416190]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -8, -3) (1, 0, 1)
  c62 = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [21, 48114, 93918, 233536, 93929, 34697, 247943, 382, 66324, 94585, 103199, 260741, 43882,
    266443, 239544, 147121, 79252, 45855, 317548, 267635, 319323, 351557, 163748, 80398, 199608,
    272035, 266862, 1539, 95509, 180243, 143991, 100971, 293907, 125774, 101103, 169218, 151028,
    28715, 288048, 35477, 293218, 142853, 28959, 116372, 29730, 303155, 294488, 14935, 163396,
    168529, 38344, 312849, 61909, 81466, 12596, 337635, 279909, 170057, 376089, 130855, 339854,
    31332, 55132, 65555, 181017, 50200, 18098, 132597, 30422, 65733, 274616, 240475, 260124,
    20200, 59477, 299774, 280628, 314238, 69172, 23711, 422399, 168791, 425496, 422170, 310854,
    114730, 265449]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -8, -1) (1, 0, 1)
  c63 = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [21, 52536, 266309, 37521, 34340, 43554, 26702, 69662, 43606, 100820, 208489, 69705, 226448,
    52611, 26838, 52581, 107787, 129144, 64454, 293742, 103061, 27220, 69730, 157828, 26865,
    148644, 34597, 10324, 39076, 69834, 10385, 94008, 147107, 10439, 26769, 107038, 129719,
    157882, 66894, 220371, 282334, 128514, 717, 150359, 27792, 281605, 39193, 10906, 10924,
    129451, 53614, 45855, 210774, 37961, 27870, 311430, 27851, 379751, 333725, 104335, 64700,
    139363, 198475, 197536, 327134, 45218, 150716, 1256, 49956, 199608, 267635, 124499, 282348,
    310175, 166011, 365070, 284627, 70799, 11059, 63210, 260904, 229037, 80166, 891, 101577,
    35109, 124883, 272351, 293948, 49572, 52809, 123261, 64934, 64670, 11672, 161418, 64799,
    150749, 96124, 150977, 70724, 28274, 1220, 111851, 108872, 188390, 368553, 299115, 299013,
    3724, 127412, 70969, 125774, 1663, 95509, 12178, 35985, 95631, 293025, 124525, 72795, 61750,
    30690, 49614, 303971, 130090, 104772, 29360, 288048, 261086, 96249, 142872, 97447, 12951,
    243985, 13943, 311496, 337977, 71340, 13102, 223605, 3018, 254474, 29321, 96153, 321266,
    220405, 12628, 136529, 81020, 112633, 12716, 241206, 139384, 229439, 111369, 104822, 95717,
    229647, 45468, 72849, 71688, 158527, 101174, 2061, 166255, 97556, 400885, 294488, 112473,
    5348, 163396, 13211, 13246, 254521, 169752, 73051, 110063, 248914, 140348, 341073, 96651,
    137036, 117468, 36390, 102084, 126161, 282697, 116525, 261627, 229085, 126189, 212011, 113192,
    218058, 181492, 255830, 164322, 153368, 310260, 98191, 209336, 96023, 181708, 181151, 62387,
    109891, 105142, 178205, 279419, 17467, 181591, 164764, 208945, 31813, 322243, 103830, 132662,
    17527, 137603, 3576, 311675, 117306, 65790, 31929, 206197, 354834, 340677, 130275, 180386,
    80965, 269971, 242392, 253901, 351574, 36126, 222707, 149143, 36160, 340034, 116167, 43010,
    250623, 286826, 193670, 163090, 29565, 299399, 12865, 54116, 50461, 198199, 56274, 39721,
    125255, 14852, 12996, 220171, 322305, 54452, 54473, 300615, 73011, 73024, 243773, 187772,
    149017, 404889, 130178, 130063, 304439, 96796, 140708, 131848, 83384, 319381, 362066, 65051,
    84649, 74419, 212517, 299281, 300337, 221206, 4250, 241288, 149216, 107484, 317781, 83552,
    322777, 344150, 31513, 17128, 3323, 280529, 143460, 218399, 266810, 132178, 164350, 241403,
    262147, 109036, 132301, 158817, 50237, 190249, 273532, 18046, 261432, 50260, 18048, 36700,
    4918, 175828, 212630, 273684, 164413, 17401, 140969, 255978, 47076, 171240, 137549, 112845,
    196661, 254664, 335669, 97126, 51170, 304998, 299309, 51229, 386182, 85500, 322848, 261488,
    153571, 66626, 272544, 140595, 282421, 325660, 266726, 200977, 71639, 272726, 211784, 49175,
    320612, 201099, 29709, 54445, 294081, 320039, 291568, 96604, 29856, 161562, 286991, 83425,
    50782, 102186, 222400, 65488, 367356, 316714, 170420, 288314, 108035, 142398, 229536, 56400,
    267083, 294846, 110200, 36587, 117073, 250509, 73921, 142428, 147808, 312982, 30264, 218104,
    56045, 151987, 261736, 103805, 261788, 105160, 290226, 190296, 30412, 317733, 17557, 124771,
    267187, 223473, 400641, 47181, 46226, 16281, 273645, 74092, 304667, 159595, 74124, 113561,
    160890, 339660, 325207, 13139, 73701, 126238, 167491, 67212, 55108, 4365, 14452, 105024,
    255336, 66826, 65527, 31332, 55132, 151769, 105599, 304508, 301938, 110182, 194240, 44900,
    208531, 36775, 181567, 14703, 259789, 171546, 423040, 248693, 400966, 383536, 230195, 313217,
    237405, 378942, 268876, 18743]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [282930, 285002, 249640, 127925, 425504, 295482, 310941, 369630, 376165, 424805, 221637, 5954,
    253009, 300861, 271017, 243380, 209748, 201853, 86575, 407050, 234103, 402015, 290426, 417082,
    111720, 133438, 141211, 148814, 372669, 425522, 57028, 394477, 425086, 242502, 415977, 171740,
    313385, 182315, 145494, 391663, 350400, 86935, 86999, 295728, 274398, 362687, 182394, 133620,
    305596, 372691, 383490, 213644, 320500, 271720, 182501, 351723, 274496, 354803, 400335,
    400176, 396870, 133715, 352341, 305752, 124086, 305777, 256524, 263308, 240475, 32391, 305838,
    259298, 118773, 323298, 369781, 358109, 305890, 197901, 194617, 418748, 118853, 316295,
    352476, 379029, 146263, 87664, 172174, 422624, 420680, 98996, 421117, 348399, 182999, 57950,
    172369, 231009, 164900, 99038, 372837, 191735, 251644, 179673, 275034, 58009, 253243, 129267,
    114319, 408924, 422899, 166127, 293340, 7240, 227327, 258840, 159817, 327965, 332539, 377922,
    67891, 183408, 387167, 336124, 220661, 202803, 332613, 396983, 254220, 154526, 88893, 58674,
    172786, 259860, 363098, 180083, 169016, 306506, 114415, 21956, 124163, 89034, 326045, 103923,
    281743, 22044, 319768, 348100, 264056, 422913, 124194, 154731, 345299, 345334, 110827, 208378,
    214793, 398964, 323973, 293022, 311001, 409030, 306671, 194835, 120035, 347172, 425541,
    124253, 222133, 99244, 347215, 300031, 59165, 403388, 75809, 317486, 363147, 376624, 394759,
    383990, 278454, 51527, 410268, 365304, 176905, 183883, 51581, 59287, 33407, 425563, 22584,
    76078, 356797, 257238, 388590, 401521, 287858, 372435, 283937, 269226, 287595, 297144, 120757,
    348298, 23122, 424444, 372317, 398363, 303427, 314154, 402327, 329865, 240618, 110972, 416636,
    417645, 59633, 342165, 345394, 284017, 418492, 413985, 424914, 321039, 332970, 289385, 278563,
    203431, 23450, 400533, 48378, 342226, 155710, 339857, 192852, 356332, 345467, 422695, 417588,
    59860, 378527, 374048, 174090, 269302, 410428, 203615, 99660, 60045, 90721, 168125, 347640,
    425052, 259600, 176526, 297312, 9251, 425184, 199149, 90802, 314276, 347665, 422399, 377733,
    333075, 369001, 425568, 9445, 156169, 9459, 156176, 163324, 278635, 184591, 349685, 300040,
    246218, 333101, 187456, 297454, 111075, 292862, 60252, 303465, 60329, 179827, 337323, 414975,
    264906, 174470, 225549, 91345, 386921, 9523, 174518, 347718, 339510, 193257, 358883, 60567,
    44512, 179843, 349834, 24422, 91496, 287659, 204285, 347751, 106679, 204296, 425598, 284176,
    204369, 347836, 310072, 317340, 368111, 282006, 235868, 129436, 326832, 403796, 345686, 92250,
    280245, 388761, 330123, 240231, 216660, 422967, 257876, 302288, 325500, 25183, 350016, 386947,
    405284, 78239, 122109, 289789, 350109, 234770, 157143, 410926, 425606, 425630, 424973, 25725,
    233119, 284441, 359173, 410645, 333463, 160493, 422485, 333481, 321653, 93031, 425643, 269579,
    25863, 280729, 25914, 52377, 188099, 175353, 204714, 246887, 241906, 135624, 425649, 417360,
    61216, 37408, 126865, 324824, 248550, 382907, 63010, 394176, 343144, 26165, 175520, 356658,
    337116, 205185, 236030, 388939, 233451, 234981, 106902, 375589, 149874, 37493, 271306, 284568,
    334229, 425672, 353824, 175700]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [111272, 9971, 66879, 93918, 93957, 26685, 78781, 34410, 48166, 9986, 48221, 63177, 66, 136217,
    94104, 94430, 284606, 285439, 48801, 279243, 124465, 199391, 500, 94153, 61605, 10420, 53429,
    43628, 34697, 94173, 340519, 94456, 112113, 27003, 260741, 34513, 286003, 106960, 10547,
    100770, 293776, 258391, 311016, 63136, 129754, 317526, 577, 222547, 108744, 38897, 42936,
    10311, 111337, 161349, 78842, 10186, 138723, 293194, 178045, 284623, 139964, 236323, 303058,
    53565, 317548, 35439, 27118, 217537, 45893, 148664, 300231, 69954, 53635, 258416, 111865,
    80398, 61773, 322201, 103290, 104429, 266853, 268237, 80542, 240978, 291517, 123214, 189549,
    70565, 70981, 63301, 28719, 268128, 97323, 28332, 70811, 151066, 71089, 158404, 272429, 1215,
    79542, 49648, 83039, 233705, 379856, 187815, 56108, 35396, 35421, 79698, 150948, 103519,
    80515, 95104, 38960, 290019, 35133, 280362, 260893, 28417, 1335, 407609, 46265, 250140, 2421,
    272712, 209452, 320604, 320461, 143051, 185793, 344234, 54333, 136468, 74333, 383511, 370661,
    241133, 312849, 40763, 142968, 244019, 108983, 250326, 242427, 71480, 143300, 15260, 409849,
    51049, 196632, 140874, 144211, 334199, 343442, 170528, 18106, 304616, 271666, 126352, 16074,
    294969, 137649, 112863, 5242, 326497, 64160, 104542, 136935, 266639, 147219, 43682, 147421,
    61780, 95138, 196129, 49725, 107306, 116113, 38184, 272576, 211757, 282493, 13618, 67344,
    258462, 71215, 71217, 116212, 127534, 400865, 161440, 162066, 108018, 327311, 261382, 315010,
    123631, 137022, 13300, 229369, 138762, 317653, 126135, 404040, 241333, 300466, 125899, 55823,
    3121, 72474, 170836, 127474, 124763, 140755, 244068, 55062, 212558, 255789, 16901, 72539,
    273136, 50188, 190204, 105692, 206669, 30167, 284889, 378159, 322221, 107523, 397877, 36648,
    209316, 108850, 189929, 301852, 144271, 393432, 412515, 240500, 124991, 175841, 83888, 31703,
    212777, 170552, 132570, 144444, 85320, 41257, 299597, 17500, 55486, 317726, 237000, 124901,
    260104, 212130, 51210, 208811, 237029, 86244, 144906, 223789, 148021, 362569, 262698, 222316,
    344345, 355478, 383625, 247335, 253828, 254035, 425690, 425700, 244968, 358065, 114225, 87387,
    321175, 365844, 355703, 253754, 388391, 422299, 401336, 263875, 7593, 58479, 202841, 424643,
    347029, 183573, 214561, 115326, 326937, 33107, 348353, 110802, 42227, 315964, 78093, 255400,
    403123, 353491, 413401, 350353, 308386, 330704, 383313, 160516, 160541, 387053, 330984,
    371860, 61245, 135798, 329467, 308698, 100502, 363783, 249470, 26341, 404857, 136137, 175663,
    413845, 410788, 334332]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [267834, 103, 157769, 26944, 34745, 157798, 93929, 205412, 26826, 272142, 303755, 111514,
    104091, 104069, 281561, 37675, 301754, 94198, 115419, 322419, 123129, 34396, 268010, 169218,
    83946, 10503, 35062, 49872, 1299, 42978, 351031, 229112, 228402, 249576, 129967, 44594, 1553,
    101539, 35925, 63321, 303710, 167013, 30750, 28741, 3769, 127028, 304370, 300310, 29494,
    310450, 126983, 186377, 201161, 304019, 351042, 74476, 376089, 41015, 132031, 194223, 49198,
    105082, 67517, 82720, 331720, 179401, 17360, 312224, 244172, 282911, 373930, 362638, 305315,
    305341, 305372, 392979, 398298, 305699, 257073, 239193, 62938, 157429, 406580]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [48101, 100614, 69637, 103, 10002, 34745, 34396, 303755, 220356, 34530, 104091, 163748, 123129,
    269932, 335494, 161274, 123054, 94198, 115419, 61583, 66778, 68364, 211425, 53815, 46291,
    12112, 35062, 35078, 35231, 29273, 136612, 63321, 30750, 28741, 3769, 63632, 169771, 376089,
    4371, 16912, 212575, 309043, 250577, 163964, 373930, 402750, 362638, 305341, 415864, 425725,
    148239, 305699, 213949, 118874, 318912, 333430, 157429, 353662, 26282, 277733]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [48101, 267834, 10002, 26944, 516, 266356, 53413, 247943, 220356, 53392, 104091, 303755, 66778,
    93929, 859, 163748, 115417, 48114, 61583, 79346, 1505, 1053, 45788, 1130, 34396, 220087,
    139068, 53788, 150774, 29306, 49988, 81466, 44594, 35062, 35231, 140026, 199751, 167013,
    147432, 127028, 140074, 209535, 168529, 222871, 200379, 17968, 376089, 311176, 85701, 233783,
    309043, 319528, 281627, 241011, 62442, 181157, 282911, 248087, 247310, 244791, 57512, 326240,
    25791, 62936, 277629]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [267834, 34330, 26944, 66778, 94390, 516, 93929, 103093, 104091, 247943, 281561, 43787, 243535,
    301754, 859, 268010, 94198, 45788, 272239, 1505, 1053, 123129, 220087, 61583, 79346, 249576,
    46703, 266337, 34472, 94281, 266395, 10503, 53788, 1099, 35231, 29306, 266604, 49988, 127028,
    304019, 74476, 319528, 15814, 83944, 42548, 44594, 150735, 1553, 35925, 1130, 150774, 1425,
    199751, 53749, 293890, 167013, 150927, 127401, 180509, 211571, 304370, 300310, 35327, 351042,
    149951, 102078, 348682, 189812, 237124, 376089, 311176, 206002, 132031, 194223, 85701, 239730,
    233783, 281627, 178218, 164734, 144374, 282911, 248087, 305372, 257073, 239193, 62936, 308563,
    252626]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [48101, 298910, 93957, 26685, 34396, 10002, 48166, 66778, 66, 48221, 63177, 266356, 26922,
    53392, 43624, 340519, 94281, 107012, 49241, 112113, 34697, 53429, 38897, 516, 439, 61583,
    124473, 293776, 10198, 94456, 303753, 260741, 115417, 459, 43667, 286003, 27118, 108744,
    34671, 34472, 10547, 94104, 39577, 163748, 157867, 35896, 11950, 123108, 377297, 293859,
    100868, 220356, 39218, 45965, 10820, 104213, 139964, 11811, 123129, 269932, 45369, 312128,
    291517, 42598, 303789, 303815, 80398, 147432, 161349, 271470, 293815, 300231, 79698, 290019,
    29273, 61773, 29306, 42936, 68364, 272149, 71089, 208839, 240705, 240978, 261039, 290988,
    61726, 221981, 42849, 302480, 28244, 103290, 97323, 136935, 70811, 140026, 222183, 268128,
    195307, 267656, 95104, 266639, 35231, 123214, 53749, 63301, 195368, 209021, 249729, 95747,
    179448, 61883, 294318, 299435, 55644, 2122, 128790, 291342, 371538, 2248, 242412, 304255,
    223262, 236612, 13178, 327311, 241133, 169771, 284725, 242427, 178170, 249784, 80515, 279575,
    63321, 136624, 63632, 130388, 206298, 46291, 42890, 205946, 30882, 220496, 187680, 163125,
    186926, 14027, 325273, 116372, 164130, 383511, 304038, 168529, 136722, 222871, 123631, 54938,
    209189, 108983, 107387, 250326, 317653, 294341, 338250, 72474, 55044, 409849, 131028, 46533,
    322221, 144211, 309043, 301852, 55293, 334199, 299582, 181547, 17360, 241011, 293530, 18106,
    65253, 85320, 223453, 136902, 299597, 31787, 85832, 259291, 144546, 131489, 112863, 237029,
    163964, 64160, 95230, 280362, 38130, 2349, 169813, 126966, 375263, 35477, 169824, 272576,
    140074, 320600, 136644, 200256, 209535, 239592, 370661, 208282, 44854, 236642, 53063, 197635,
    125847, 65421, 311593, 347853, 55802, 226936, 17968, 243884, 46208, 291035, 50956, 83615,
    170434, 72655, 239730, 84960, 140872, 290209, 3472, 181507, 344084, 153401, 281627, 164734,
    170552, 55486, 65733, 261462, 273621, 167627, 96074, 144486, 98373, 127900, 131379, 228129,
    369410, 247335, 267298, 19268, 309511, 64423, 332035, 148239, 337497, 19997, 57461, 87387,
    415375, 36947, 118874, 296058, 253754, 103917, 155469, 353026, 47539, 363316, 243024, 369945,
    22988, 293599, 339781, 353067, 8664, 312035, 246042, 194975, 366260, 425728, 307254, 60060,
    23680, 257547, 91019, 401563, 353327, 328973, 398140, 37303, 376881, 387473, 348053, 121501,
    380941, 421358, 265039, 267570, 307783, 307850, 326240, 425753, 78093, 227606, 47966, 258133,
    333430, 92908, 387010, 308386, 404757, 217051, 217075, 135521, 289901, 330984, 233238, 334879,
    135796, 248166, 277629, 337087, 148604, 61411, 371358, 314787, 277733, 26341, 398261, 421447,
    413845, 410788, 26562, 157635]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [111272, 8, 93918, 34410, 69637, 94430, 236327, 199391, 94153, 35439, 317548, 27003, 34530,
    311050, 217537, 45893, 285439, 53635, 80542, 38082, 12112, 44017, 266853, 104542, 40533,
    38960, 35078, 52881, 196129, 136612, 28549, 49599, 1335, 107306, 28741, 2421, 286922, 212558,
    212575, 41257, 86517, 305341, 321175, 118791, 355703]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 38771, 9986, 187, 26637, 103, 280293, 34641, 69667, 94430, 68222, 27024, 27078, 70216,
    69637, 291477, 178916, 48155, 271373, 285439, 94261, 27873, 266372, 79776, 35078, 34530,
    140006, 125641, 199663, 205545, 61607, 311050, 45893, 79452, 129965, 35947, 38017, 40029,
    14111, 312799, 38082, 35825, 52881, 1825, 220451, 290145, 95864, 240436, 354, 12285, 40533,
    30706, 1497, 163820, 158086, 136612, 63705, 28549, 1469, 195277, 220794, 30806, 2760, 199850,
    64858, 211826, 159105, 360434, 3035, 65385, 348516, 212558, 36535, 357830, 190204, 171190,
    144127, 393432, 46595, 206758, 163274, 250581, 55568, 309565, 303421, 128332, 289436, 9145,
    165404, 393338, 425318, 340759]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [100610, 52558, 48114, 38771, 93918, 187, 26637, 280293, 247943, 267992, 27024, 27170, 34641,
    37769, 48155, 35062, 95281, 27071, 125483, 317548, 232, 106960, 45788, 358, 290997, 266372,
    243537, 70237, 303058, 48805, 112130, 129965, 95052, 52918, 136217, 53413, 79123, 53788,
    63265, 49623, 205545, 14935, 285439, 64483, 139068, 37669, 312799, 108365, 268222, 35947,
    1497, 1283, 320576, 158086, 52881, 163881, 127401, 859, 68685, 159105, 82419, 96563, 103707,
    270165, 186024, 110224, 240436, 278234, 163268, 103488, 44017, 268237, 39125, 71513, 68371,
    1267, 287245, 94610, 150764, 28549, 28719, 375425, 199850, 211826, 112703, 290145, 360434,
    74323, 136709, 137022, 243666, 53084, 279909, 281681, 50917, 137409, 243957, 171190, 152551,
    233783, 311188, 411341, 96977, 399640, 83884, 304951, 206758, 161619, 63798, 260626, 141029,
    17699, 105247, 181633, 340800, 193844, 55568, 262783, 254539, 20200, 383769, 303421, 90327,
    289436, 393338, 310854, 114730, 318929, 374407, 277089, 134668, 298326, 308381, 149766,
    100522]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [267834, 66318, 93918, 52558, 48114, 94153, 27170, 48155, 78781, 53413, 61605, 247943, 139068,
    37675, 115487, 38789, 45788, 106960, 279243, 317548, 52916, 27024, 10735, 49381, 1505, 260893,
    859, 166950, 312799, 284623, 35062, 35947, 11896, 222547, 285439, 136217, 45893, 266372,
    63265, 53635, 10503, 34730, 268222, 53788, 68371, 1283, 151066, 196129, 11525, 127401, 211826,
    351637, 233705, 404040, 4331, 94430, 311050, 129965, 266853, 35421, 268237, 80542, 70907,
    71513, 287245, 163820, 199751, 35133, 70981, 28719, 2421, 360405, 14935, 74323, 82419, 270915,
    178292, 170069, 50917, 376089, 233783, 170967, 30167, 36648, 206688, 36712, 393432, 55271,
    412515, 175841, 206758, 171100, 304616, 288348, 322657, 254539, 376339, 321175, 358577,
    303421, 376773, 345430, 276199, 360946, 220999, 69192, 146714, 298326, 418638, 217266, 303626]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [48101, 298910, 93918, 48114, 52558, 34396, 78781, 66778, 10002, 48164, 10073, 27071, 52689,
    63177, 48801, 280295, 49223, 27024, 26922, 340519, 79123, 37669, 27245, 136217, 10121, 107012,
    53392, 247943, 115366, 27170, 53429, 53413, 267992, 10273, 139068, 94057, 43624, 48155,
    285439, 94281, 94458, 232, 61583, 45788, 43677, 34641, 358, 124473, 106960, 43882, 266421,
    37769, 516, 178765, 27118, 79442, 303815, 312128, 103199, 11950, 34472, 303753, 459, 79184,
    302480, 34730, 10820, 53569, 68302, 286003, 79266, 100868, 49381, 290019, 220356, 317548,
    319323, 42598, 53814, 303058, 115417, 312799, 68364, 268237, 35188, 29306, 859, 11896, 79554,
    52916, 104213, 388268, 79682, 272035, 129965, 1539, 240978, 53788, 70698, 268222, 35896,
    35947, 266639, 320576, 70811, 1625, 151066, 28244, 169218, 284661, 28719, 95052, 272843,
    95467, 103488, 64160, 35231, 63265, 94610, 80398, 150764, 147432, 199850, 408605, 163125,
    209540, 74323, 29801, 136722, 241133, 233705, 81466, 52754, 70907, 28506, 299063, 68371,
    287245, 279575, 28341, 1130, 147219, 46701, 95277, 63321, 208837, 44811, 127401, 71050, 53911,
    266688, 249729, 205946, 95747, 178112, 294318, 371538, 186926, 14935, 272810, 82419, 312849,
    137022, 54938, 116772, 284725, 35679, 270915, 12596, 242427, 338250, 66553, 368318, 131028,
    3472, 309043, 399640, 83930, 164734, 206758, 136902, 55482, 30422, 278234, 261880, 163268,
    340800, 103290, 267656, 80094, 71513, 310438, 169598, 268128, 38130, 46265, 250140, 260094,
    375263, 375425, 169824, 253739, 130388, 136644, 211826, 189238, 13084, 375673, 242412, 325273,
    95838, 29730, 360434, 164130, 168529, 136709, 130461, 13300, 103713, 209189, 197635, 178292,
    402659, 279909, 42916, 48629, 137232, 170069, 319474, 128937, 17968, 50917, 376089, 311176,
    236706, 46469, 105047, 125987, 150100, 83615, 50976, 171186, 151859, 98058, 239730, 233783,
    31524, 4873, 188545, 315031, 31558, 290223, 96977, 149295, 181507, 374451, 334199, 281627,
    109910, 83884, 56476, 241011, 18098, 303208, 98266, 200600, 15976, 171100, 132597, 288348,
    16047, 31787, 206144, 131339, 304983, 272964, 39828, 161619, 63798, 131365, 141029, 105247,
    131503, 112901, 228129, 150129, 237029, 163964, 230330, 254539, 422568, 376339, 57461, 207095,
    260124, 20200, 383769, 220636, 253754, 382754, 375611, 47539, 243024, 59477, 238253, 303421,
    8814, 276128, 280628, 231981, 370068, 386589, 425728, 307254, 314238, 370989, 90747, 60112,
    349611, 90888, 393533, 257547, 401561, 281908, 425496, 398140, 422170, 310854, 421358, 114730,
    329119, 385304, 307850, 156643, 326240, 318929, 342738, 425760, 122176, 359645, 92908, 217051,
    160478, 291242, 319100, 25929, 402390, 135647, 211396, 61411, 325127, 26341, 407554, 100522,
    415655, 373476, 396376, 26562]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [111274, 267834, 93957, 26685, 279243, 66, 293776, 79346, 123129, 351557, 48221, 260741, 34697,
    291517, 112113, 94104, 222547, 10503, 266853, 63303, 11525, 49988, 222871, 348613, 108744,
    300231, 35396, 35421, 1283, 80515, 1505, 260893, 222183, 195360, 3869, 267053, 101885, 317653,
    72474, 55044, 409849, 317703, 170434, 144211, 55271, 175841, 170552, 304616, 322657, 164774,
    288721, 344711, 148239, 289819, 298326, 160516, 62936, 277629]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [111274, 267834, 100610, 93957, 26685, 26637, 39274, 95281, 123129, 260741, 34697, 351557,
    64483, 49241, 100958, 140313, 291517, 49623, 108744, 30745, 10256, 311050, 300231, 28167,
    1355, 168458, 1519, 71089, 163881, 222183, 195360, 180533, 3869, 222871, 270165, 55044,
    409849, 170434, 144211, 43276, 139546, 67636, 19245, 6240, 281308, 374407]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [111274, 78875, 93957, 26637, 66324, 53594, 39274, 123129, 95281, 64483, 161277, 351557, 109430,
    129769, 10256, 382, 79346, 140313, 49623, 100958, 53921, 311050, 27708, 38089, 1239, 126951,
    3869, 139546, 28167, 210882, 168458, 11998, 1519, 1774, 1425, 71089, 61797, 49988, 304153,
    180533, 46281, 3897, 383511, 242299, 101885, 82466, 131831, 270165, 181402, 130787, 55044,
    143991, 253924, 170435, 320081, 43276, 17301, 29172, 16152, 85447, 159550, 55568, 206209,
    6240, 344711, 219037, 138158, 251491, 263445, 87613, 141413, 281308, 374407, 329291, 329308,
    135681, 330166]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [111274, 267834, 93957, 26684, 66324, 279243, 66, 34330, 351557, 129769, 64483, 10256, 79346,
    38929, 10311, 53635, 10503, 115688, 126951, 100958, 108744, 61708, 1774, 49623, 11525, 49988,
    222547, 53775, 304153, 325250, 139546, 38089, 35396, 35421, 80515, 168458, 1505, 63303,
    286922, 267053, 38359, 55821, 253926, 317703, 170435, 102199, 222072, 401998, 175841, 126354,
    6240, 288721, 281308, 422983, 160516, 62936, 135681]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [111274, 48101, 267834, 93918, 48114, 34330, 93957, 26684, 78781, 27071, 26944, 93929, 279243,
    34410, 63177, 94023, 220087, 48164, 53392, 66, 53429, 285439, 136217, 48221, 66778, 124473,
    247943, 516, 293776, 106960, 48801, 859, 317548, 34472, 61583, 293194, 45788, 10503, 53775,
    52916, 38897, 27118, 10311, 79346, 988, 1053, 222547, 300231, 108744, 94281, 43787, 53635,
    266853, 34730, 11525, 26854, 26974, 193352, 268237, 80542, 1505, 46703, 150927, 1130, 199751,
    70981, 29306, 49988, 250140, 29801, 241133, 233705, 31094, 104429, 35396, 64174, 80094, 35896,
    240978, 53788, 97323, 80515, 1099, 320576, 150774, 1425, 151070, 158404, 66977, 63303, 28719,
    167013, 147432, 116046, 2421, 357476, 29452, 197562, 38184, 74333, 54514, 267053, 38359,
    12596, 17968, 376089, 66574, 4331, 56108, 62442, 35421, 71513, 35231, 147219, 290019, 63265,
    147421, 196129, 127401, 260893, 193519, 127028, 61849, 189693, 320461, 351903, 136709, 312849,
    137022, 206590, 322722, 73125, 242427, 317659, 102078, 143300, 56318, 404040, 236826, 42916,
    237124, 55821, 72454, 72474, 50874, 127474, 117688, 55064, 311176, 355331, 317703, 170435,
    190204, 85701, 268416, 151859, 239730, 233783, 102199, 30167, 222072, 107523, 315031, 36648,
    181507, 61979, 319528, 187815, 281627, 399640, 401998, 343442, 170528, 109910, 175841, 56476,
    294947, 206778, 288348, 55482, 322657, 31796, 206144, 86244, 421018, 282911, 341384, 262698,
    56870, 247310, 383625, 253828, 244791, 415965, 369157, 288721, 334963, 114161, 209926, 318039,
    321175, 57512, 396084, 381870, 326240, 315964, 134668, 379359, 386161, 298326, 160516, 319100,
    62936, 135647, 61245, 135796, 217266, 63039]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [94430, 94456, 268010, 243503, 281561, 64076, 220358, 272239, 10420, 243535, 409793, 63136,
    61605, 112113, 369526, 284623, 52673, 293890, 61773, 1335, 142906, 74476, 68224, 150735,
    70811, 291517, 95138, 35133, 112548, 95012, 272429, 111865, 49648, 266604, 107306, 211571,
    209452, 300310, 162066, 261382, 103682, 299221, 123631, 108983, 189812, 206669, 15814, 309058,
    178218, 222316, 248087, 309433, 42227, 374406, 345754, 308589]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [10002, 27024, 260741, 48155, 34396, 94430, 268010, 94153, 94456, 38929, 303753, 10420, 220356,
    351557, 115417, 272239, 61605, 112113, 260765, 284623, 49381, 232, 34697, 112580, 150735,
    70811, 291517, 95138, 35133, 272429, 375263, 140074, 261382, 168529, 123631, 137232, 85664,
    206669, 309043, 241011, 42227, 217051]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [10002, 27024, 34396, 277817, 48155, 64483, 94456, 79123, 267992, 303753, 260765, 100958,
    351557, 38929, 115417, 272239, 284623, 220356, 34641, 49381, 150735, 61708, 266604, 260094,
    270915, 232, 79682, 68478, 68371, 28341, 70811, 95277, 375263, 30772, 140074, 13300, 52754,
    304773, 384839, 50763, 17944, 137232, 255904, 66553, 241011, 98283, 139546, 207095, 217051,
    211392]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [27024, 277817, 268010, 243503, 267992, 281561, 38929, 64076, 272239, 260765, 52673, 49381,
    243535, 100958, 232, 68224, 284623, 220358, 409793, 61605, 112113, 260834, 38089, 35133,
    293890, 351557, 142906, 74476, 68478, 150735, 80608, 70811, 95138, 95012, 272429, 266604,
    112580, 375263, 239770, 139074, 211738, 209452, 140074, 229339, 103682, 384839, 17944, 137232,
    189812, 255904, 66553, 4433, 98283, 387588, 337497, 148297, 42227, 345754, 425760]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo8.R04.NegY
