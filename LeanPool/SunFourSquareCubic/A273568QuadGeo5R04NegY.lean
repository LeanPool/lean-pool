/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R04Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R04.NegY
/-- Packed bitset 0 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask0 : Nat := sunMask% [
  "6f4f0feff5ff7ff11feffccfefc89f6fc44f6ff00f7f5f1f7fc18f7f551g27/e88fef401g13/ef6f0fffff",
  "ff6f0f012f01f02ff10f2ff600af88986f454f2f0f887f1f13afc1853f0008g24/3f22236f444effffff6f",
  "44f52f0821ffffff6f4fd52f49c4fffdcc2ff490ffffff6fccc42f40803f5f912fe1a4g30/3f51932f4080",
  "g26/cf01ffa322fff100ffff22ff8c88ffcf4cff8420ffdf31ffcff4ff8008g26/8402ff8008ffffffffc4",
  "f5ff8801ffffff6fff456ff7666ff5456ff667effccc6ff446eff444ffffd56fffe67ff44cg24/7ff5466f",
  "f444ffffffeff6f5effcedffffffffdf99afcd98efffa8fffc8cffffffefccccffffffbfdf99aff98cffdd",
  "ddg24/bfc88abfd999ffffffefccfdafeeabffffff7f0f016f0f002ff5f02ff400ff9c886f44442f0400bf",
  "1f112ff58f3f0428g26/24022f4f00ffffffff44f52f0cc1ffffffff1ff13f11993ff3f1fff511bfbbbbff",
  "ffff3f1113bf1f1f3ff395g30/3f1f13g14/55f73f1915g18/3ff11b2fff00af88886fc4442f0000ffffff",
  "2fc1acbf8c88g24/3f04122f8020ffffff6f44f52f0821ffffffffbff9ff89f8fffffffffdfcff99f9ffcd",
  "fcff89f8ff9ff9ffebfeff89f8g26/89feff8bf8ffffffffcdfdffebfbffffff7f1f11g15/593bf99997f5",
  "555ffffff3f3f117fd595g30/3f11133f9393ffffff7f57f5g14/4f67ff4566fffffffff466fffceeff45e",
  "eff4466ff5ff7ffc5e6g32/4466ff4c66ffffffff44f7ff6fe7ffffff6ffff5aff1ff2ff1f42ff6f4aff8f",
  "c6ff4f42ff0f43ffff56ff5f43ff1fdg24/7ff0f62ff8f4ffffff6ffffd2ffaf5g12/2f690f2ff1433ff5f",
  "3afeacaff664f6ff0f6bfff9b2ff1863f600ag30/2f6402g12/2f6823ffffff6f2f41ff3f113ff7002ff62",
  "aafae886fff44af2e007f3f51bfe7863f26f8g24/3fa6022f2e0fffffff6f66f76f6f45g138/aff9883ff5",
  "11af98887ff444ffffffff1f116fd984bf9fa8g24/3f94022f1010ffffffeffcfd2f1801ffffff6f0f8f2f",
  "038f2ff98f2ff40fafaaaf6f4f4faf200fbf1f9fafd1ff3f001g25/3f000f2f2f2fffffff6f46ffff088ff",
  "fffffef8f9faf8f9f2ff99f2ff41faf8f9f6f445f3f111f3f1f1fffc1dfbf889g25/3f00ff3f121fffffff",
  "6f45ff2f2f3g13/2f0120aff1203ff6afaf88a86f6666ef64743f9f353fd1b5fff028g26/4666g12/6f44f",
  "53f1931ffffff7fff993f15992ff189ffffffaf88886f44fc2f02883f1f9f6fc5efff0088g30/2f0088fff",
  "fff6f44fdaf8af9ffffff7fff51ef8df8fff33f6ff6b2efeefe6f46df6ff0147f1f117fc1f57f8018g24/7",
  "f2f326f001fffffff6f64f56ff811ffffff6f0f0d2f0908fff5086ff4fcaffff8efcfcc2f201fff1f192fc",
  "18c3f10f8g24/3f008a6ffd4cffffff6ffffd2f4809ffffff6fff01ffa9883ff300affc88afe9fc6f64442",
  "f2042bfbf99ffffff3f2408g24/bf32222f2f00ffffff6f64f5g12/"]

/-- Packed bitset 1 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask1 : Nat := sunMask% [
  "6f4f0f6ff5ff7ff11feffccfefc89f6f444f6ff00f7f5f1f7fc18f7f551g27/e88f6f401g13/6f6f0fffff",
  "ff6f0f012f01f02ff10f2ff600af88986f454f2f0f887f1f132fc1853f0008g24/3f22236f444effffff6f",
  "44f52f0821ffffff6f4fd52f41c4fffdcc2ff490ffffff6f44c42f40803f5f912fe1a4g30/3f51932f4080",
  "g26/cf01ffa322fff100ffff22ff8c88ffcf4cff8420ffdf31ffcff4ff8008g26/8402ff8008ffffffffc4",
  "f5ff8801ffffff6fff456ff7666ff5456ff667effccc6ff4466ff444ffffd56fffe67ff44cg24/7ff5466f",
  "f444ffffff6ff6f5effcedffffffffdf99afcd98efffa8fffc8cffffffefccccffffffbfdf99aff98cffdd",
  "ddg24/bfc88abfd999ffffffefccfdafeeabffffff7f0f016f0f002ff5f02ff400ff9c886f44442f04003f",
  "1f112ff58f3f0428g26/24022f4f00ffffffff44f52f0cc1ffffffff1ff13f11193ff3f1fff511bfbbbbff",
  "ffff3f11133f1f1f3ff395g30/3f1f13g14/55f73f1915g18/3ff11b2fff00af88886f44442f0000ffffff",
  "2fc1acbf8c88g24/3f04122f0020ffffff6f44f52f0821ffffffffbff9ff89f8fffffffffdfcff99f9ffcd",
  "fcff89f8ff9ff9ffebfeff89f8g26/89feff8bf8ffffffffcdfdffebfbffffff7f1f11g15/513bf99997f5",
  "555ffffff3f3f117fd595g30/3f11133f1393ffffff7f57f5g14/4f67ff4566fffffffff466fffceeff45e",
  "eff4466ff5ff7ffc5e6g32/4466ff4466ffffffff44f7ff6fe7ffffff6ffff52ff1ff2ff1f42ff6f4aff8f",
  "c6ff4f42ff0f43ffff56ff5f43ff1fdg24/7ff0f62ff0f4ffffff6ffffd2ffaf5g12/2f610f2ff1433ff5f",
  "3afeacaff664f6ff0f6bfff9b2ff1863f600ag30/2f6402g12/2f6823ffffff6f2f41ff3f113ff7002ff62",
  "aafae886fff442f26007f3f513fe7863f26f8g24/3f26022f260fffffff6f66f76f6f45g138/aff9883ff5",
  "11af98887ff444ffffffff1f116fd184bf9fa8g24/3f14022f1010ffffffeffcfd2f1801ffffff6f0f0f2f",
  "030f2ff10f2ff40fafaaaf6f4f4f2f200f3f1f9f2fd1ff3f001g25/3f000f2f2f2fffffff6f46ffff088ff",
  "fffffef8f9faf8f9f2ff11f2ff41faf8f9f6f445f3f111f3f1f1fffc1dfbf889g25/3f00ff3f121fffffff",
  "6f45ff2f2f3g13/2f01202ff1203ff62faf88a86f66666f64743f1f353fd1b5fff028g26/4666g12/6f44f",
  "53f1931ffffff7fff993f15992ff189ffffffaf88886f44fc2f02883f1f9f6fc5efff0088g30/2f0088fff",
  "fff6f44fd2f0af9ffffff7fff51ef8df8fff33f6ff6b2efeefe6f46df6ff0147f1f117fc1f57f0018g24/7",
  "f2f326f001fffffff6f64f56ff811ffffff6f0f0d2f0108fff5086ff4fcaffff8efcfcc2f201fff1f192fc",
  "18c3f10f8g24/3f008a6ff54cffffff6ffffd2f4809ffffff6fff01ffa9883ff300affc88afe9fc6f64442",
  "f2042bfbf99ffffff3f2408g24/3f32222f2f00ffffff6f64f5g12/"]

/-- Packed bitset 2 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask2 : Nat := sunMask% [
  "6fff6feffffffff7ffffffefeg17/7fff7fffefff7g57/7fffffffffbfe3fffffffff7fffff7efffeffbg1",
  "7/3ffe7f7g32/bbfbg17/7g12/6fffffag11/7fffbg25/6ff7g32/bffbbf3g33/abg16/22ffafabg17/bff",
  "effffffffeg26/bfbbffffaaffffffffeffffffb23g131/bffffffefffffffffaeg66/bffffbg24/7g10/b",
  "3fffff7ffff7ffffbg13/bfff737g39/bb3fff33g11/7g17/7ffffff7ff7f7g28/7f7ff7g53/7f7ffff7g2",
  "5/bfffafafbbag19/eg35/bfbfbfbfffbfffffffefffffffffeg131/bbg16/bbg18/bffffbg42/bfffbbg2",
  "9/7g15/777g26/eg54/7fffffff7ffffff7ffff7bffffffff3f67ff7f7bffbg14/bfffff6ff7f67g32/bff",
  "bffff7ffffff6ffffffffbg14/efffff6ff7f7fffffbeffbebg18/6g45/2g40/7f6g11/bg20/eff6fffffe",
  "g26/bffbffefffffffffefe7f7fffff7g141/bfbfff7b3ffffag17/73g40/bbffff32g15/bf3ffffffefff",
  "efafbfff6ffbffffffffaffbag19/eff7ff7g29/bffbbf3fff6g10/7fffffbafffffffefffffafbg12/73f",
  "efeg23/e7g35/bffbfffbfffffffefefffffff3g13/afbffbeffbfabfffbfbfababg72/efeffffffbfbg10",
  "/bbbfbffbbffbfbffffffbfabebg60/bffffaffffffffeffffffbg16/bg13/b6g26/eg35/bfffffff7ffff",
  "fffeffff7ffff77g17/bfffffafff7g24/7fefe7feg30/bffbfbffff6effffffeffffffffb6bg21/7febff",
  "ffeaffbg14/bg11/7g32/bff3g29/"]

/-- Packed bitset 3 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask3 : Nat := sunMask% [
  "7g41/7g11/7g70/7fffffffff7g35/7g68/7g47/7g41/7g142/7g149/eg96/7g46/77g41/7ffff7g11/7g2",
  "7/7f7g33/7g53/7f7g60/eg53/eg362/7g14/7ffff7fffffffff7f6g30/effffeg48/6g29/6ffff7g30/6g",
  "86/7f6g35/6fffffeg45/7f7fffff7g173/7g65/7g57/7ff7g35/7g14/7g151/eg84/eg239/effff7fffff",
  "7g23/eg30/effffeg48/eg107/7g29/"]

/-- Packed bitset 4 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask4 : Nat := sunMask% [
  "g170/eg69/eg47/eg323/efffffffffeg385/eg53/eg307/eg171/eg187/eg357/eg63/eg139/eg89/efeg",
  "119/eg183/eg53/eg137/"]

/-- Packed bitset 5 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask5 : Nat := sunMask% [
  "g142/eg329/eg139/efffffffffeg359/eg25/eg53/efffffffffeg499/eg35/eg479/eg63/eg229/eg305",
  "/eg53/efffffffffeg127/"]

/-- Packed bitset 6 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask6 : Nat := sunMask% [
  "g24/eg17/7g92/7g37/7g53/7g60/7g41/7g142/7g138/eg154/77g41/7ffff7g11/7g27/7f7g87/7f7g60",
  "/eg53/eg362/7g29/7f7g77/7ffffff6g34/7g117/7f7g35/7g51/7f7fffff7g173/7g47/7g17/7g30/eg2",
  "3/efffff7g35/7g14/7g476/effff7g60/eg53/eg41/eg65/7g29/"]

/-- Packed bitset 7 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask7 : Nat := sunMask% [
  "g122/bffbfffffffffbfffffffeg14/affbfffffbffefffffabg28/eg24/bffffffffeg10/efffffebg17/",
  "affbfbbfffbbeffffeg30/bffbbbbffbfbg39/bfefffffbg14/affbffffbbffffffffbbbbg26/afbafffbb",
  "bffffffffeffffffbbg132/bbffffbeg10/eg18/bfffbbeffffeg32/ebbag35/bfffffbbffffbg24/bffff",
  "bg40/bfbfffbbg182/abbfffffffefefffbfbfbg25/bfefbfbffbffffffffeg19/bffbg35/bfffffbfffff",
  "fffaffbg203/eg14/eg11/eg35/effeg30/efffffbfffffeffbfeg18/afffffbg10/ebffbg29/bfebg20/b",
  "g14/bg11/bffffbg15/bffbfffbfffffffbffbbbg30/bfffbbg62/ag11/effeffaffag26/affag162/bffb",
  "fbbffffbg22/bbg40/babffbbbg15/bfbffffffefffffafbfffag23/bg11/efffffffbg27/bfbfffbg11/e",
  "g17/efbfffafbfffffffffbg31/efffbfabbg25/bfebffbfffbfffffffefefffffffbg13/bfbfffaffbffb",
  "g23/bfffbg42/eg12/efeffffffbbbg18/eg35/eg53/efeg21/efbffeg11/ag12/efffbg45/afbag22/bbf",
  "fffffefffffbffffbfffffafffffeg12/afabbfffffffefeffeg32/ebfag12/effffffffbbbg17/afffbfa",
  "bffffag14/ebffbfffbbg39/bbabfffbg25/"]

/-- Packed bitset 8 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask8 : Nat := sunMask% [
  "g158/effffffffbffefffffeg63/eg35/affbffffffffeg35/bffbbfbg67/affbfffffbg38/bfbbg14/eff",
  "fffffbg133/bg35/bg82/bfffffbbg29/bffffbg40/bfbfffbbg192/eg35/bfffbg13/eg307/eg84/bg20/",
  "afffffbg44/bffbg35/bg11/bffffbg18/bg52/bg74/efffffeg29/bffbg165/bfbfffffbg23/bg40/bbg2",
  "3/bg12/afbfffeg23/bg11/eg35/bfffffbg11/eg23/bfbfffffffffbg68/bffbfffbg17/bg19/affbg86/",
  "efeffffffffbg110/eg21/efbg27/efffbg45/bg25/bg18/bfffffbg18/efafffffffffeg38/bfbg12/eg3",
  "5/bg20/bffbg47/bg29/"]

/-- Packed bitset 9 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask9 : Nat := sunMask% [
  "g158/eg11/effffffbg28/eg33/eg17/bg17/affbffbfffffeg35/bffbffbffbg43/eg20/affbffffbg11/",
  "bbg26/afbag14/eg177/bg43/ebg37/bfffffbg30/bg45/bfbfffbbg182/efbfffffffefefffffbfbg43/e",
  "g58/bg248/eg35/effeg47/eg18/ag16/ebg32/bfebg202/eg32/bffag162/bfffffbg69/bfbfffbg61/bg",
  "47/bfffffbg35/bfbfffffffffbg65/bffbffbfffbg37/bffbg26/bg59/efeg119/eg21/efbg27/efffbg4",
  "7/beg41/bfffffag18/efafffffffffefeffeg32/ebfag12/eg35/bg19/ebffbfffbg43/bfffbg25/"]

/-- Packed bitset 10 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask10 : Nat := sunMask% [
  "g135/bg22/effbffffffffeg87/bg17/affbffbfffffeg35/bffbbfbffbg41/bfffffffbg14/affbffffbg",
  "39/bfbbfffbbfffffffffefffffffbg138/bg30/bg44/bfbg41/bbffffbg24/bg47/bffffbg182/effffff",
  "fffefeg39/bffbffffffffeg58/bg248/eg195/bg11/bffffbg15/bffbfffbg43/bffffbg110/bffbg162/",
  "bfffffbg27/bg41/bfbfffbg61/bg47/bfbfffbg35/bfbfffffffffbg65/bffbffbfffbg17/bg13/bfffff",
  "affbg86/efffffffffbbg110/eg21/efbg14/bg16/bg45/bffbg22/bg18/bfffffbg18/efafffffffffefe",
  "g36/bfbg12/eg10/bg24/bffffbg14/ebffbfffbg40/bfbbfffbg25/"]

/-- Packed bitset 11 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask11 : Nat := sunMask% [
  "g167/bffefffffeg54/bg56/eg35/bffbbfbg115/bfbfffffbfffffffffeffffffbbg138/beg29/bffffbg",
  "83/bbg29/bffffbg42/bffffbg192/eg35/bfffbfbg11/eg307/eg212/bg70/bbg110/bffbg165/bfbffff",
  "fbg23/bg40/bbffffbbg15/bfbg12/afbfffeg35/eg35/bfffffbg11/eg23/afbfffffffffbg31/eg36/bf",
  "fbfffbfffffffefefffffffbg13/bfffffaffbg86/effffffffbfbg110/eg21/efbg77/bg44/bfffffbg30",
  "/efeg36/bfbg12/effffffffbfbg24/bg23/bg45/bfbfffbg25/"]

/-- Packed bitset 12 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask12 : Nat := sunMask% [
  "g132/bffbfffffeffbfaaffffeg11/bg39/bffbg16/eefffffag16/efffffffffbfffbfffffffffeeg14/e",
  "g35/bffbbfbffbg34/effffffbbfffffbfffaeffffeg13/bg39/bfbffffbbg10/efffffabg139/efffffff",
  "febfffffffffeeffffffffbfffbg37/bffbffbffbffffffffefffffaffebg28/effffbefffffeffffffffb",
  "fbg41/bfffbg17/bg179/efeg39/bffbbfffffffefeeffaffabg15/eg17/bfffffeg11/bg41/bg161/eg12",
  "/efffffeg22/eg53/eeg140/bfefffaffbffbfffffbfeaffffeeffffffffbfffbfeg41/bfffbg13/ag37/b",
  "g17/bg41/bg165/affbbfbfffbfafbafffffeg10/bfbfeg35/bfbfbfbffbbfffffffeffeffaffag23/bffb",
  "fffffbfbbg62/bg20/bg14/afafffafffbfbffebfefafffffeg17/eg33/bffbffbfffbfffffffefefffaff",
  "fbg13/afffffaffbbfbfffbfaffafffffeg68/effefffffbbg33/eeg22/eg53/eefffffeg14/efafffffff",
  "bfefffbg21/bfbfffeg35/bfffffffbg13/efffbg15/afffffffbfeffeffefffffffeg15/efeg33/bfbbbg",
  "13/effffffffabg15/afffbffbffafffffefefffffefffffffffbfbg39/bfbbffbg11/efeg15/"]

/-- Packed bitset 13 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask13 : Nat := sunMask% [
  "g135/bg28/bg66/bg30/bg25/eg35/bffbbfbg44/bbfffffbfffbg59/bfbfffffbg16/bbg139/effffffff",
  "fbg123/bg15/bg43/bfffbg197/eg41/bg11/eg307/eg201/eg14/bg20/eg45/bg69/bg41/bg168/bbffff",
  "fbg65/bfffffbg16/bg23/bffffffffbffbg62/bg20/bg14/afbfffefffffffffbfeg25/eg36/bffbfffbf",
  "ffffffefefffffffbg13/afffffaffbbfbfffbfbffbg74/effffffffbg58/eg53/eg21/efbfffffffbffff",
  "fbg21/bg41/bg81/eg35/bffbg14/effffffffbg26/bfffffeg65/bg29/"]

/-- Packed bitset 14 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask14 : Nat := sunMask% [
  "g135/bg11/bg16/bg66/bg26/bg29/eg35/bffbbg46/bbfffffffffag19/bg39/bfbffffbbg16/bbg139/e",
  "g29/bfffbg37/bffbg14/eg43/bg15/bg43/bfffbg197/efeg39/bffbffffffffefeg41/bg17/bg41/bg20",
  "3/eg195/bg11/bfffffbffbg14/bfffbg43/bg55/bg17/bg41/bg165/affbbfbfffffag21/bg41/bfbffbb",
  "fffffffeffffffffbg32/bg65/bg35/afbfffffffffbfffffefeg23/eg33/bffbg14/efefffffffbg13/af",
  "ffffaffbbfffffffaffbg74/effffffffbbg57/eg53/eg21/efbfffffffbg27/bg41/bg25/bg15/bffffff",
  "fbfffffffeg23/efeg33/bfbbg14/effffffffbbg19/bffbffbfffffffeg15/bg44/bffbg11/eg17/"]

/-- Packed bitset 15 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask15 : Nat := sunMask% [
  "g135/bg11/ag16/bg66/ag26/bfffbg25/eg86/bg77/bg17/ag160/eg13/bg55/efffffeg37/bg15/bg47/",
  "bg17/bg179/eg53/efffffeffeg256/eg18/eg22/eg53/eg153/bffffffffbg14/bfffbg43/bg284/bbfbf",
  "ffbfaffefffffeg12/bg43/bffbg14/bffbg32/bfbbg98/afafffffffbfffffbfefafffffeg17/eg61/bg1",
  "3/affffffffbffbfffbfaffafffffeg68/eg67/eg75/efag35/bg63/efffbg23/bfeg83/effffffffbbg15",
  "/afffffffffbfffffffefffffeg11/bg59/eg15/"]

/-- Packed bitset 16 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask16 : Nat := sunMask% [
  "g147/eg77/efffffeg56/eg98/eg77/efffffeg140/eg95/eg299/eg53/efffffeffeg269/efffffeg224/",
  "eg14/eg20/eg59/eg263/eg11/effeg77/effeffeg149/eg104/eg17/effeg74/effeg41/eg77/efffffeg",
  "14/eg101/eg113/eg137/"]

/-- Packed bitset 17 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask17 : Nat := sunMask% [
  "ffffffefffff7fff7fffffeg19/7f7g65/7f7g22/76fffffeg21/7g41/777fff7f6g10/7g20/efdfefffff",
  "eg31/6g35/7f57ff6f7feg40/76fffffefffdfeg15/dfffffdg36/77fffffeg10/7ffffdf6g13/efffef6f",
  "ff6fffffffefffeg19/6g39/7fefffeg13/efffeg19/efffeg75/dg15/efffeg13/efdfeg11/efffffeg15",
  "/dfff6g39/7f6fdg11/dg157/eg25/efdg35/dg15/efdfffefffeg213/777f7g14/7g22/dfeg17/eg21/dg",
  "36/77g163/6fff7g31/6g45/7g13/eg23/7fffeg11/eg13/7f7g39/7fffff6f7fefffffff6f7fffff7feg2",
  "14/7ffff7f7g15/7g15/efdfeg13/efffeg19/efdg39/6f7f6fffffffff77ffffdfeg15/dg17/dg17/7fff",
  "ffdg35/57g16/5fffff7f7g13/efffeffff76fffffffffdfeg13/7fdg57/6fdfff7fff7g15/dffffff7g10",
  "/dfeg19/7fdg53/dfffffdg33/eg19/7g41/7fffff7f7g10/7ffeg21/effff76g31/eg38/7ffefff6fffff",
  "ffefffffefffeg31/eg65/eg29/"]

/-- Packed bitset 18 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask18 : Nat := sunMask% [
  "g12/7g29/7g92/7g89/7g104/7g161/7g11/eg305/7g197/eg53/eg659/7g59/6g281/eg23/eg41/7g413/",
  "eg143/eg53/eg41/eg95/"]

/-- Packed bitset 19 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask19 : Nat := sunMask% [
  "ffffffeg15/eg19/7g69/7g22/7ffffffeg21/7g123/eg41/7g57/eg65/eg17/6g139/eg197/7g171/eg25",
  "/eg53/efffffffffeg499/6g35/eg45/7g69/7g59/7g229/7g31/eg17/efffeg19/eg41/7fff6fffffffff",
  "77ffffffeg51/7g59/7fffffff7g13/eg21/eg13/7g59/6g32/7g12/eg115/eg69/7g41/7g31/eg45/6fff",
  "ffffeg41/eg95/"]

/-- Packed bitset 20 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask20 : Nat := sunMask% [
  "g12/7fff7fffffeg19/7f7g67/7g29/eg21/7g49/6g171/dg17/dg303/eg17/eg15/efffffeg233/eg79/e",
  "fdfffefffeg255/dg325/7g53/eg13/7g59/6fffffffffeg221/7g119/7g33/dg17/dg17/7g59/5fffffff",
  "7g33/dg119/dfeg75/dg59/7g49/7g41/7g77/7fffffffeg41/eg95/"]

/-- Packed bitset 21 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask21 : Nat := sunMask% [
  "ffffffefffff7fffffffffeg19/7g69/7g29/eg65/7g177/dg17/dg65/dg21/7fff7fffffffefffeg61/ef",
  "ffeg117/dg15/eg17/efffeg11/efffffeg19/7g41/eg171/eg79/efdfffefffeg255/dfeg323/7g53/eg1",
  "3/7g41/7g17/6fffffffffeg221/7g31/efffeg13/efffeg61/efff6g15/dfeg15/dg17/dg77/dfffffff7",
  "g51/dg103/eg185/7g35/efffff7g77/7fffffffeg41/eg95/"]

/-- Packed bitset 22 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask22 : Nat := sunMask% [
  "fffffffeeefffffffffaaaffbbbbfffeeeffaeabbfbaaabfefeeffbbbbffbbbbbfeeefffffffffeeefffaa",
  "aabfbafabffeeffffeefffaafabfaaeabfeaaafbbbaafabeaabbeffabaabaafaffffffaeaffabfaabafeee",
  "fefbbbbbfffffffeeffeffffffeeeffeaaaabafffefeeeeffeffffffeaffbaaaeabfeafafffaeaffbaeebf",
  "bbfbbfffffffbaeabfaeffbfbaeabfeeeeffbbfbbfeaefbfeeg10/eeefffabfabfbbfabfeeefffefefffaa",
  "fabfaaeabfeafefbbaaefabaaebeaaaefaabeefabaaebaafafbabaaebaffffffbbfffbeaaebfeeeffeffff",
  "ffeeeffeafaebafefeffeefffeeeeffefafebeafaebffafffffafffeffffffaaffbeabfffebaffbeaeffff",
  "baffbeeefffebbffbfeefffeg12/eefffeaaffbebaffbefefffeffffffaaffbebaffbfffabfbffabfbffff",
  "feffaabafffafaffaafaffabbafffabag14/afbaffeg11/effeffabfaffffffffeffeffeffffffabfffeff",
  "ffabafbbaeafabaaabaeeeefeabaafaffffffaeabbabafafaeeeefffbbbbbaaaabaeeeffeffffffeeefffa",
  "aaabfbafebafffffffeeffeaafafaaaaaffffffffbfbbfbbfaabaafaabfafaafafffffeafabbabfaabbefe",
  "efeffffffafaabaefeffeffffffefefffafaabefffafaefefffefeffeffffffaffabfffaag21/bbbffbaaa",
  "bfaeabbfbaaabfeeeefffbbbbfaaaabfeeefffffffffeeefffeeeeffbafabfefffffeeefffaafabfebaaff",
  "eaaffbfefffeg12/abaffbbaafbaffffbbbaafbaeeeffebbbffbaaafbbeefffeffffffeeeffeaaafbabaff",
  "bag12/aaffbaeeeffffeeffffeeefefffffffefefeffeefefeeefefefffefeeefeffeefefffffffeeffefe",
  "effefffffffeeffefeeefefefefefeeffefeeffefefefefeeeffeeeefbbffbfbfeeabfaeeabaeffffabeff",
  "baffffffbeeabaeeeefebffbbbeeeefeeeeffeg12/aeeafabffabaeeeffeefefffaeffbaaefefffffffffb",
  "bbfbfbbfbbfbbbbffbbbfbfbbbfbffbfbg14/bbbbbfbbbbbg19/bbffbfbffbbg13/bfbbbfbbfbffaaafbba",
  "fafafeeefeababbaabaafafaaabaaeabbabafabafefefebbbbbbbaaabaeeeffeg18/bafafaffffffeeeffe",
  "g12/eeg10/babfbaeefffefbbffababffafebfbababfbaeefffeffffffaaffbafffffeffffffeefffeaabf",
  "bafaffbfeefffeffffffeefffefabfbfebabfbbbabfabbaabaffffffabaafbffeefeafabbabbaabaefeefe",
  "bbbbbbffffffefeg11/effeabaabfffffffffefffffefffabfabafffbbfefeeffbaeeffbbeebfbeeebfabe",
  "fffbafebfafefbffafebfeeeeffbfffbfaaeeg14/effffffaeebfbafebfeeefffeeefffbfffbfaaefbg13/",
  "bbbfbfbbbbbbbbbbfbffffffbffbbbfbbbbbfffffffbbbbbbbbbbbg18/bbbfbbbbfbbbg13/bfbbbffffffe",
  "feefbbfaefabfaebfafaebaefeffebfafbaafafbabfaebaefeefebfbfbbbfaebfefeg11/effeafeebabffe",
  "baffeffeefefffaffebbafffbfebaffbbbbafebfaabfabaebaabfafafbaabaafabbabbfabaffeefebbbbbb",
  "ffaabaffefffffffffefeffefffffffffabaefeffeefeffeabfababbaabffffffffeeefefeeefeffffffff",
  "eefefeeffefeeffefeeefefeeefefffffffeeefeffeffefffffffeeffefeeefeg13/eeffefefefefeeefff",
  "ffffffaaefafaaebaeaaebag12/eeafbafaaebafffffffbbfbbfaaebaefeffeg12/eaafbafefefeeeeffef",
  "eeffeeafefeffffffeaaafbbaaafabaaabaeeeefeabaafabaaabaaeabbaffffffefeefebbbbfbaaaabaeee",
  "ffeffffffeeeffeafbabaffffffeeeffeefefffbbfbbbaaaabfffffffbaabffbaabbaaaabbaababfabaabf",
  "ebeabbfbeafbaffeffefffffffafbfafeeffeffffffeeeffeaeabbabafbbaeeeffeeefffeffffffbbbbbf"]

/-- Packed bitset 23 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask23 : Nat := sunMask% [
  "g128/bffbfffbbffffbg16/afffffbfbeffeffffffbbbg26/eg25/bbffffffeg11/bfffbffffbffffffffb",
  "febbfafffffbfffbfefffffbffbg26/bffbbfbffbg14/afffbg23/befffffbffffffffafbfffaffbffbfbe",
  "g11/bg26/afbag14/efffffffbg159/ebg52/ebg24/bg12/bbffffabffbfag18/bfabfbbffffeffeg33/bf",
  "afffbffffbg12/bffffbg156/bfabbfbfabbfbfbfbfefefffffffbg25/efefffbffbffefffffeg49/affbf",
  "ffffbffbg44/bg23/bg126/efffffbffffbfffbg14/bffffag12/efeg33/afebfabffbfbefffffefefffaf",
  "fffbg22/bg15/bbffffbfbg16/bbg216/affbffbffbffffffffeg35/ag11/eg144/bfffffbfffbg13/bfff",
  "bg11/bfefeg37/bfbfffffefffffefeg51/bffffbffbg11/bffbg24/bfbfffbffffbg17/bg12/bfbfffbff",
  "fbg13/bfffbfffffffffbfffffffffbfbfbg25/bfffffbg17/bfffbg144/eg20/eg11/eg53/effeg23/aff",
  "ffbafffffbg12/efffbg17/bg25/efffbaffffffeffffefffffeeg11/effffbffbffbffffbag14/afbaeff",
  "ffbffffffefeffeg33/bfag12/eg10/bg18/bfffbffffbfbffffffbfebfebfebffbfffbg39/ebfabffbffe",
  "fffffeffffeg12/"]

/-- Packed bitset 24 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask24 : Nat := sunMask% [
  "g135/bg22/eg11/effffffbg28/eg33/eg35/afffffbfffffeg35/bffbffbffbg43/eg20/affbffffbg12/",
  "bg26/afbag14/eg221/ebg37/bbffffbfffffbg24/bg43/bfffbffffbg182/abffbfffbg11/bg37/efffff",
  "eg307/eg35/effeg323/eg35/ag162/bg75/bfbg65/bg19/bg27/bfbfffbg35/bfbg45/bfbfbg25/bfffff",
  "bg253/eg51/eg51/beg30/eg16/ag18/eg11/efeffeg33/bfag12/eg55/ebffbfffbg43/bfffffeg23/"]

/-- Packed bitset 25 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask25 : Nat := sunMask% [
  "g131/bfffbg34/eg35/eg170/eg20/effffffffeg11/bg26/effag14/eg168/bg52/ebg37/bfffffbfffbf",
  "bg68/bffffffffbg190/bg11/bg31/bffbffefffffeg49/bffbg53/bg200/eg38/effffffefffffefeg48/",
  "bg24/bg216/bg17/eg35/bg11/eg144/bg23/bfffbg55/bg13/eg71/bffbg24/bfbg39/bg23/bfffbg19/b",
  "fbfbg25/bg172/eg32/eg53/effeg48/eg51/bag30/effffbg10/bag14/bfbbeg11/efeffeg33/bfag12/e",
  "g38/bffffffffbffbffffefffffffbg43/bffbg13/eg12/"]

/-- Packed bitset 26 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask26 : Nat := sunMask% [
  "g135/bbg21/bfffffbfbfffefffffffbg27/eg191/eg47/eg186/bg52/ebg47/bg22/bg11/eg35/ag237/e",
  "fefffffffffefffffeg49/bg11/bg210/bg14/bg17/efeg36/bfffffbffefffffefeg293/bfffffbg201/b",
  "fffffffffbg31/eg39/bfbg11/eg53/bfffffffbg11/bg27/bfbfffbg35/bfbfffffffbg13/bfffbffffff",
  "fffbfffffffffbfbfbg25/bg193/eg11/eg53/eg51/eg21/bg25/efffbfffffffeg31/bfffffffbg15/bfb",
  "feg11/efeg36/bg14/eg47/bffbffbfefffffffbg43/bffbg26/"]

/-- Packed bitset 27 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask27 : Nat := sunMask% [
  "g135/bg34/eg35/eg69/afffffbfffffeg35/bffbbg47/bg21/afffffffbg39/afbg15/efffffffbg213/e",
  "bg38/bg35/bg43/bfffbg185/bfabbfffffffefefffffffbg27/efffbffbffffffffeg307/eg35/eg17/eg",
  "293/bg217/bg29/bg41/bfbg11/eg53/bg19/bg27/bfbfffbg35/bfbg45/bfbfbg25/bg27/bg177/eg53/e",
  "g55/bg47/bg47/bg19/eg11/efeg36/bg14/eg33/bg21/ebffbfffbg40/bffbffbffffffffeg17/"]

/-- Packed bitset 28 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask28 : Nat := sunMask% [
  "g128/bbfbffeabg27/eeffffefffffffbbg20/efffffeeg24/bbffeg129/bfffffffeffefffffbg12/efef",
  "ffffeffeffffffbffffbeg10/effffffeffffeafeffaffffffeffffeffeffeffffffffeg125/efffffbbg2",
  "3/bg11/eg22/eg17/abg10/eg12/ebg10/efffffffaffeafag27/effffeg12/effffeffeffffffffefffff",
  "ag17/effefffffbffeg23/eg27/efeg15/efefffffffffeg17/efeg51/bfbfbg23/bfeffeffefeffffffff",
  "fefefffefeeffffffffefffffffeffffffeg19/eg18/bfbffbffffffffeffeefeffeg12/effffeffffffef",
  "effeffbfbbg22/bbffeg125/effffffbffffebg14/bffffbg21/bfbeffffeefeffeg15/bfaffffffefffff",
  "ffeg32/bg15/bfbg21/bbbg29/bg21/bg145/ag14/bffbg17/eg11/eg17/efffffbg11/eg14/bg12/bffff",
  "feg71/ebg22/bg184/bffbg24/bfbffbg23/bg12/bffffaffeebfffefffffffffbfffbbg12/effffebfbfb",
  "g25/afeefaffffffffeffeffeffffffebbg140/effeg20/effffffffeffeg20/effffffffeffeffeffeg14",
  "/effeffffffffeg14/ag24/efefffffeffeg10/bffffffeeffffeg12/efffbaffffffefeffefffffffffef",
  "fffffffefeg11/efbbg14/bfbbeg11/efefffffbbfbefffffffeg18/abbffffffffefffffeffffffbg14/b",
  "g16/bffffffbffbffffefffffeffffffffeg11/efffffeffffffffeffeefeffeffffffefeffffffffeg12/"]

/-- Packed bitset 29 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask29 : Nat := sunMask% [
  "g131/bffebg34/effffffffbg56/eg129/bg10/efffffbg12/eg10/effffffbffffbg18/effffeaffffaff",
  "ffffeffffeg146/bg24/bg52/abg43/bfffbfbg68/bg211/bg19/eg17/eg55/bffbg14/eg29/effffffffb",
  "g164/eg74/effffffefffffffeg48/bg24/bg198/eg14/bffbg17/eg35/bg11/eg14/bg91/bg207/bffbg2",
  "4/bfbffbg36/bfffffffffbg13/bfffbg19/bfbfbg25/bg169/effeg29/effeg29/effeg20/effefffffff",
  "feg39/efeg19/bg25/efffbaffffffeffffeg18/eg13/efbbg14/bfbbeg11/efefffffbg30/bfbg36/bg16",
  "/bffffffbffbffffeg14/eg29/eg12/eg10/eg12/"]

/-- Packed bitset 30 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask30 : Nat := sunMask% [
  "g135/bbg229/bg29/eg17/bg23/efffffag11/eg151/bbg23/bg34/eg17/abg10/eg36/bg70/bg99/eg11/",
  "eg17/eg101/eg17/eg53/bfbg15/efeg15/eg13/efffffbfbg165/eg51/efeg27/eg56/bg238/bg83/bg12",
  "/bg78/bg277/bfffffffffbg13/bfffbg19/bfbg27/bg169/eg35/eg29/efffffeg29/eg39/efeg45/efff",
  "bfffffffefeg21/eg13/efbg15/bfbfeg11/efefffffbg11/eg18/bbfffffffffeg27/bg23/bffbffffeg5",
  "7/efeg21/"]

/-- Packed bitset 31 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask31 : Nat := sunMask% [
  "g366/bg29/eg23/eg181/efffffbg77/ag11/eg24/eg11/eg29/effffeg29/efffffag111/eg17/eg83/ef",
  "feg14/efefffffeeffffffffefffffffeffffffeg38/bfbg11/efffefeg29/efffffbfbg27/eg183/eg35/",
  "eg295/bg83/bg12/bfffffeg71/ebg277/bffffffffeg14/bfffbg21/bg30/eg23/eg166/eg11/eg29/eff",
  "fffeg29/eg41/efffffeg43/bfffffffefeg12/eg10/eg29/bfbfeg11/efefffffbbffeg26/bbfffffffff",
  "efffffeffffffbg14/bg23/bffbffffefffffeg35/eg17/eg21/"]

/-- Packed bitset 32 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask32 : Nat := sunMask% [
  "g135/bbg33/efffffffbg21/efffffeg29/eg129/bg29/efeg39/efffffag31/eg131/bg24/bg52/abg10/",
  "eg36/bg34/eg29/efffffag81/eg29/eg17/eg101/efffffefefffffffffeg55/bg15/efeg27/efefffffb",
  "g29/eg138/bg14/bg26/bg29/bffffffffefffffffeg287/bg83/bg91/bg277/bfffffffffbg13/bfffbg2",
  "1/bfbg25/bg193/eg11/eg29/eg35/eg39/efeg19/bg25/efffbfffffffefeg37/bg15/bfbfeg11/efefff",
  "ffbbg29/bbfffffffffeg27/bg23/bffbffffeg41/efffffeg11/eg21/"]

/-- Packed bitset 33 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask33 : Nat := sunMask% [
  "g135/abfffffffffeefffffffffebg10/eeffffbbfbg21/efffffeg11/eg13/bffaeag128/bfaffffffeff",
  "afffffffefffffbfffefag21/efaeg14/efefffafbg15/efeg22/ag10/eeffffabffffbbffffeeg17/bg22",
  "/eefffffag22/affffffag66/eg23/eg11/efffffefffffffbfffeg10/aeffffffafffffffffbfag10/bg1",
  "0/eeg10/abag16/effffaag24/afffaeag17/effffffffeffeg35/eg14/eg17/efffffeg53/eeeffffffff",
  "feeefffffffffeffeg14/eeefffeeeeffffffffefffffeeeffffffeffffeg29/bfffbfbg15/efeg29/efff",
  "bfafbg19/afffffffeg10/eg11/efffffffefffffffffeg23/eg23/efeg15/efffffffefffefeffffffffb",
  "g12/effffeg32/bffeefeg21/efbffffffffefffffefffffafffbffffeg260/effffffbbffffbbfffffbff",
  "fffffffeg11/ebg16/efffffbbg10/eg11/efffffffbg11/bffffffeg10/aag10/ag11/eg35/aeg16/eg15",
  "9/bbbg28/bfffffbbg63/bfbffffffeffffffffefffffbfffbfefbfffffffffefffffffbfbfbfbfbg19/af",
  "feg14/efffffbffebg142/eg21/eeg11/eg29/effffeeeg23/efffeeeg10/eg29/eg19/bfffffbg19/efef",
  "bfffffffefefffffffffeffeg23/bbg13/bfbbbfeeg10/efeffffbbbffafag24/bbfffffffffefffefefff",
  "bffbfffaeaffffffffbeeffffffbg10/efffbbfbfffeeg22/ag17/eefffbfebg10/effffeg13/bff"]

/-- Packed bitset 34 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask34 : Nat := sunMask% [
  "g135/abg33/eg29/efffffeg11/eg13/bfffeg155/bg27/eg17/efffffefbg215/eg35/eg13/bfffeg18/a",
  "g34/eg12/eg16/efffffag111/eg101/effeg14/efefffefeeg16/effffffeg38/bfbg15/efeg29/efffff",
  "bg21/afffffffeg129/bg50/bffeg26/bg20/ag283/bg83/bg90/eg278/bfbffffffeg14/bfffbg13/efff",
  "ffffbg27/affeg23/ebg165/eg11/eg29/eg35/eg11/eg75/efffbg19/eg26/bbg13/bfbbbg13/efefffff",
  "bbffefeg24/bbfffffffffefffffefffbffbg14/bfeffffffbg14/bffbffffeg41/efffbffbg10/eg21/"]

/-- Packed bitset 35 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask35 : Nat := sunMask% [
  "g235/bg130/bfeg27/eg23/efeg41/eg22/eg11/eg10/bbffffeeg17/bg22/eefffffag29/ag66/eg23/eg",
  "11/efffffeg11/eg10/bfffffffeg34/eg29/effffbag111/eg17/eg83/effeg21/eeeffffffffeffffffe",
  "effffffeg38/bfbg15/efeg29/efffffafbg19/afffffffeg22/eg17/eg23/eg23/efeg15/efffffffefff",
  "eg61/bffeg26/bffffffffeg11/ag282/bbg15/eg11/eg17/effffffbg10/eg11/eg26/eg71/eg207/bg70",
  "/bffffffffeg14/bfffbfeg19/bg30/eg20/bffeg178/eg34/eeg28/eeg11/eg79/bg19/effeg40/bbffeg",
  "11/efeffffbbbffefeg24/bbfffffffffefffffefffbffbfffag10/beeg21/bbfbfffeg23/eg17/eefffff",
  "ebg10/effffeg16/"]

/-- Packed bitset 36 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask36 : Nat := sunMask% [
  "g235/bg156/bg27/effeg22/bg57/bbffffbbg53/bg29/bg131/beg16/bfag22/eg29/effffbag24/bfffb",
  "g28/effeg35/eg32/eg83/effeg21/efeg15/efffffffeg34/bfffbfbg15/efeg35/afbg19/afffffffeg3",
  "0/eg83/eg32/eg32/bffeg26/bffffffffeg11/ag276/bbffffbbg27/eg24/bg10/eg50/ag22/eg35/eeg1",
  "6/eg159/bbbg101/bg21/bfffbg25/bfffbg46/eg178/eg34/eeg24/efffeeg11/eg55/bg21/efbg19/eg4",
  "3/bbg14/efefffffbbg29/bbfffffffffefffffefffbffbfffag10/beeg17/efffbbfbfffeg41/eeg17/ef",
  "fffeg16/"]

/-- Packed bitset 37 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask37 : Nat := sunMask% [
  "g175/bbfbg53/bffffbg154/bg29/bg39/eg235/efffffefffffffbfffeg10/aeg16/bfag21/eeg11/bbg1",
  "6/eg30/afffffbg26/effeg129/eg10/eg53/eefffffffeg34/bfffbfbg75/afffffffeg30/eg83/eg14/b",
  "g12/effffeg32/bg44/efffffag269/effffffbbffffbbg75/eg37/bag22/eg53/eg159/bbbg101/bg21/b",
  "fffbg23/bg43/effffffffebg177/eg60/efffeeg11/eg49/bfffffbg43/eg43/bbg14/efeffffbbbg40/e",
  "fffefefffbffbfffag10/beeg17/efffbbfbfffeg41/eeg17/effffeg16/"]

/-- Packed bitset 38 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask38 : Nat := sunMask% [
  "g135/abfffffbffbeafffffffffebfffffbbbffeefffffbfbg20/eeg12/effffeg13/bg14/aeffffffeffb",
  "fffbfffffffbbfbbfaeffbfbffbfffeg10/eaeg15/eeefffbbfbbfffffffffefffffffffaffag16/efffff",
  "febfffbfffffefffffafbfffafffffbfbg15/aebg15/efffffbfbffffeg17/ebg149/bffffbffffebffffe",
  "fbffffbbg15/efbg22/bg10/efffffefffffffbg13/bafffffffafffefffffbfaffffffffafbfffbbfbffe",
  "eefffffffffbaaag15/eefffbbbbffbag16/ag162/eeeffeeefffffffffefeg27/eeeg10/efeffffffffee",
  "effffffeg15/eg18/bffffaag10/bbfffeeefffffbfffeaag15/eeeffffbbffffag16/eg137/bffffffffa",
  "bfeeg22/bfffffeeeffffffbffeffeg20/bffbffbffabfffefffffefffafffbg133/bag10/afbfbfbbabff",
  "fabbbfeeafbfbbffbffeffffffbfbfbaabg26/bag53/bbfffbabffffebfbffbbfbg13/aaffbg13/efffffb",
  "bfffffaffbg13/eg138/affffffffbfbeffbfabffffbaffbffffffffbffffeg29/effffffbffbfbaffbfff",
  "fffffeffffbg35/bbbbffffffffbg19/bbfffbbbg20/bbbfffbbg34/bfafffffffbfafbfbfefefffbfafbf",
  "ffffffffbfbfefefffffbfbg25/bg13/efffefefffffffbg13/bbfffffffabfbfffbfabfafffbfabfafffb",
  "fbbffbg10/bbg19/eg23/eg24/eeffffffeg21/eeg10/eeg10/eeeg16/eg22/eeg22/aafffffffbg23/bff",
  "bbfbfffffffffbfbffaafbg20/bbfbfffffffffefffffffffeg17/baaffffffbbfefffffefeeffbaabbfae",
  "afbfffffffefefffffbbffafafbg19/bfbbbg13/efffffbffbbg13/baaffffffbbfbfbfbfffefffbaabffb",
  "eafbfbfbfbg14/ag17/eefffbfbbbfbafbbfffeffffeg16/"]

/-- Packed bitset 39 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask39 : Nat := sunMask% [
  "g135/bbg10/ag10/bfffffbfbfffefffffbfbg53/bg25/bg11/bffbbfafffffbg41/bffbbg47/bffffffff",
  "fefffffafbfffafffffffbg39/bfbg23/bg159/eg54/bg24/bg34/eg14/bg43/bfffbg187/efffffffffef",
  "eg51/efeffffffeg34/bfffffag11/bg41/bg159/bg43/eg33/bffbg16/efffbg277/bg11/bfffffbg211/",
  "bfbfffffafffffbfffbg13/eg39/bfbg53/bg11/bg19/bg33/bg35/bfbfffffffbfbfffffefefffbfefbff",
  "fffffffbfffffefffffbfbg25/bg17/efefffffffbg13/bffffffffbbfffffffbffbfffffbbfffffffbfff",
  "bg111/eg11/eg85/bg23/bg17/bg29/bg19/eg17/bfbfffffffbfffffffefffffbfafbfafafbfffffffefe",
  "g35/bbg14/efffffbffbbg22/bbfbfffffffefffbfebffbfefffbfffbg40/bffbg29/"]

/-- Packed bitset 40 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask40 : Nat := sunMask% [
  "g135/abfffffffffeeg10/bfffffbfbfffefffffffbg53/bg159/bfffffbfffffbg307/bg22/ag11/ag10/",
  "bg249/efeg51/efeffffffeg34/bfffffbg11/bfffffeg195/bffffffffag41/bg46/efffag277/bg11/bf",
  "ffffbg219/eg23/eg95/bfbg99/bfafffffffbfffffffefefffbfffbfffffffffbfffefefffffbfbg43/ef",
  "efffffffbg135/eg29/eg11/eg77/eg37/bg11/bg49/eg17/bfbfffffffbg13/bfbfbg13/efeg51/efffff",
  "bffbg14/bfeffffffbg10/efffbffbffffeg81/"]

/-- Packed bitset 41 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask41 : Nat := sunMask% [
  "g157/eg11/eefffffbfbg39/eg13/bg190/eg240/bg33/efffffefffffffbg14/ag17/bfag21/eg11/aaag",
  "213/eg10/eg53/eefffffffeg34/bfffffbg27/eg47/eg137/bg50/bfffffeg40/efffbg276/bbffffbbg2",
  "7/ebg46/eg138/eg16/eg23/eg95/bbbg34/bg66/bg21/bfffbg13/efffffffffbg53/bg134/eeg28/eg12",
  "/eg77/eg31/bg17/bffeffbg43/eg17/bbbg23/bbfffeg18/bbg44/effffffffbbg13/baag17/efffbbfbf",
  "ffeg23/ag36/effffeg16/"]

/-- Packed bitset 42 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask42 : Nat := sunMask% [
  "g145/bfag22/eg76/bg14/bfffffffbbfbbg26/bg92/bg28/eg29/eg17/ebg231/eg22/bg17/bg23/eg11/",
  "eg29/eg16/bg179/eg42/efeffffffffeefffffffeg254/bg56/eg29/eg10/efffbg155/bbabffffbbg15/",
  "eg10/beebg27/eg53/bfffffbg29/bg185/bg14/bfabffffbbffbg13/eg42/eg11/effffbg35/bbbg34/bg",
  "64/bfag13/bfefefffbfbfbg15/eg61/bg14/bg14/bfaffafffbfbbg67/eg66/eeg77/ag52/aeg45/eg17/",
  "bbag21/bbbbbg67/effffffffbbg13/bbag17/efffbbfbg27/ag29/eg11/eg16/"]

/-- Packed bitset 43 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask43 : Nat := sunMask% [
  "g127/b373ffffffffe6776fffffffa63f2fef632fb33f3faa232faff33fe2236ff777ffabf33faaabfffff",
  "fffe6f76fa26f6fee232ffffbafef6ffffffffbbb73fffffffbbbbbfbbb3fbbb3337fbff3bbbfbbbbbf333",
  "fb3b33fb33f7fff7f7bbbfbbfbf733ffffffbf373fbb377fffb333ffffffff77fffffffffaf6bffffffffb",
  "f3bffffbbfeeffbffaf6bffff3bfeaf2bffaf2bfeaf2bffff7ffeaffbfeaf2bfffffffeaf6bfeaf6ffeef2",
  "bfeffabffef6ffffffffaa263fffffffba2236abf23aaa2232faf6f3bbb3f3baf332fb2332ba3232ff7ff7",
  "eeef77eaaabaffffffaafe32aa2676eeaff2affebafee6g12/7fffffffee6f76abef3aaaff32ffffffbbff",
  "33aaeff2fa6f32aaff32ff7f7fbaef32ea6f36ffffffaa6f32aa6f7feeef3faffffafe6g10/a27ffffffff",
  "fe23f7fbabfbfa23f3fff7f3fb3bf3fae3f3faabfffa23f3ff77fffafff3fa23fffffffffa67f3fe67f7ff",
  "a7f3fffbfbfe67ffffffffae2fbeffffffef667fafa33faa223ffaf632bf333faaa232fa2a32aa623aff77",
  "77abffbeeab232ffffffba2632ab26ffeea233effefefe67g26/abb2beaa3a36fbf73fbb3337aabf3ffa33",
  "36eb3236ff7777aabf36ea3236ffffffaa3636bf7777eef676bffabefe76ffffffffeab63effffffeaa236",
  "fbb33beaaafafaf632fbb333ffb333faa232eaba32fff777eaaf32eaa232ffffffeaa632faae76eea232ef",
  "fafafef6ffffffffafaffeffffffaf2276afe27afffffffff6f2bf3373afa272fff272af2276fff777efaf",
  "f2ef22f2ffffffaf2672ff2676efa2f2fffafaff66g10/663efffffffe6676fbfebag13/b3333faaabafa2",
  "232fa2632ff77f7faafbag14/6676fa2676fee677ffffbafee6fffffffffb3f3ffffffffbbbbffbb3bffb3",
  "333fbf7f7fbbbbbfbb3fbfb3333fb333fff7777fbbf33fbbbbbffffffff3733fb3777ffb333ffffffff77f",
  "fffffffaa273effffffbbb337aba33aae23f2faf7f2bff3bbaaa332fe2f3aaa2332ff7777aaef32ef2337f",
  "fffffaa2732aa3776eeab32effffffe67ffffffffabaefeffffffabaabebbafbeabbabafbfebabbbbbbefe",
  "efeffffffebfabaffffffabafbbebaabeffffffabaebaabaefeefaabaaffafaffeeffffffffae667efffff",
  "fae6276ffef7aae6272fff672ff77f7aeeafafe6276ae627fff7777aeef72ff62f2ffffffbe667fee6676e",
  "fe672bffbfbfe6g129/ab3fbfffffffab323fabba3ffb327ffbf63fffffffabf23fffffffab723fff777fa",
  "fbfbfeff67g13/ab367fefb2ffafffbffffeffffffffaabefefffffffa3636abbe3aaa3f3afaff33bb3773",
  "aeb6b2faf63fbb3632ffffffaabf32g12/aa7633fafe76eeb6b2fffebafe76fffffffffb37ffffffffbb33",
  "b7bbf73bbb3333fbf737bb3333bbb337fb7333fb333fff7777bfbf33fbbbbbffffffff7777bbb77ffff333",
  "ffffffff77ffffffffaa263fffffffaa2f36ffffffaa2232faf632bb3333aaaa3fffffffaa2332ff777fbb",
  "bfbbea2232g12/ab767fffffffaffabefe66ffffffffab2f3eg12/afaf3faaff3fffff36bb3f33aaaf32fa",
  "afbaaaff32ff7f77aaaf36g12/afaf32faff76ffffffaffffafe6fffffffffaa263effffffee6e76ffffff",
  "aa22b2fff632fb333faea332fa2232g12/aaaf32ea2232ffffffbbff3baa267feeaf36affabeff66ffffff",
  "ffba26fffffffffb33ffffeffeba22f2faf6f2bb33f3fffffffaaafafa32f2ff77ffbaaff2fa2af2ffffff",
  "fa66f2ba27fffea3f2bffafffe66ff"]

/-- Packed bitset 44 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask44 : Nat := sunMask% [
  "g127/b373ffffffffe6776fffffffa63f2fef632fb33f3faa232faff33fe2236ff777ffabf33faaabfffff",
  "fffe6f76fa26f6fee232ffffbafef6ffffffffbb373fffffffbbbbbfbbb3fbbb3337fbff3bbbfbbbbbf333",
  "fb3333fb33f7fff7f7bbbfbbfbf733ffffffbf373fbb377fffb333ffffffff77fffffffffaf6bffffffffb",
  "f3bffff3bfeeffbffaf6bffff3bfeaf2bffaf2bfeaf2bffff7ffeaffbfeaf2bfffffffeaf6bfeaf6ffeef2",
  "bfeffabffef6ffffffffaa263fffffffba2236abf23aaa2232faf6f3bb33f3baf332fb2332ba3232ff7ff7",
  "eeef77eaaabaffffffaaf632aa2676eeaff2affebafe66g10/7f7fffffffee6f76abef3aaaff32ffffffbb",
  "ff33aaeff2fa6f32aaff32ff7f7fbaef32ea6f36ffffffaa6f32aa6f7feeef3faffffafe6g10/a27ffffff",
  "fffe23f7fba3fbfa23f3fff7f3fb33f3fae3f3fa23fffa23f3ff77fffafff3fa23fffffffffa67f3fe67f7",
  "ffa7f3fffbfbfe67ffffffffae2fbeffffffef667fafa33faa223ffaf632bf333faaa232fa2232aa623aff",
  "7777abffbeea3232ffffffba2632ab26ffeea233effefefe67g26/abb2beaa3236fbf73fbb3337aabf3ffa",
  "3336eb3236ff7777aabf36ea3236ffffffaa3636bf7777eef676bffabefe76ffffffffeab63effffffeaa2",
  "36fbb33beaaafafaf632fbb333ffb333faa232eab232fff777eaaf32eaa232ffffffeaa632faa676eea232",
  "effafafef6ffffffffafaffeffffffaf2276afe27afffffffff6f2bf3373afa272fff272af2276fff777ef",
  "aff2ef22f2ffffffaf2672ff2676efa2f2fffafaff66g10/663efffffffe6676fbfebag13/b3333faaabaf",
  "a2232fa2632ff77f7faafbag14/6676fa2676fee677ffffbafe66fffffffffb373ffffffffbbbbffbb3bff",
  "b3333fbf7f7fbbbbbfbb3fbfb3333fb333fff7777fbbf33fbbbbbffffffff3733fb3777ffb333ffffffff7",
  "7ffffffffaa273effffffbb3337aba33aae23f2faf7f2bff3bbaaa332fe2f3aaa2332ff7777aaef32ef233",
  "7ffffffaa2732aa3776eeab32effffffe67ffffffffabaefeffffffabaabebbafbeabbabafbfebabbbbbbe",
  "feefeffffffebfabaffffffabafbbebaabeffffffabaebaabaefeefaabaaffafaffeeffffffffae667efff",
  "fffae6276ffef7aae6272fff672ff77f7aeeafafe6276ae627fff7777aeef72ff62f2ffffffbe667fee667",
  "6efe672bffbfbfe6g129/ab3fbfffffffab323fabb23ffb327ffbf63fffffffabf23fffffffab723fff777",
  "fafbfbfeff67g13/ab367fefb2ffafffbffffeffffffffaabefefffffffa3636abb63aaa3f3afaf733bb37",
  "73aeb6b2faf63fbb3632ffffffaabf32g12/aa7633fafe76eeb6b2fffebafe76fffffffffb37ffffffffbb",
  "33b7bbf73bbb3333fbf737bb3333bbb337fb7333fb333fff7777bfbf33fbbbbbffffffff7777bb377ffff3",
  "33ffffffff77ffffffffaa263fffffffaa2f36ffffffaa2232faf632bb3333aaa23fffffffaa2332ff777f",
  "bbbfbbea2232g12/ab767fffffffaffabefe66ffffffffab2f3eg12/afaf3faaff3fffff36bb3f33aaaf32",
  "faafbaaaff32ff7f77aaaf36g12/af2f32faff76ffffffaffffafe6fffffffffaa263effffffee6676ffff",
  "ffaa22b2fff632fb333faea332fa2232g12/aaaf32ea2232ffffffbbff3baa267feeaf36affabeff66ffff",
  "ffffba26fffffffffb33ffffeffeba22f2faf6f2bb33f3fffffffaaafafa32f2ff77ffbaaff2fa22f2ffff",
  "fffa66f2ba27fffea3f2bffafffe66ff"]

/-- Packed bitset 45 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask45 : Nat := sunMask% [
  "g140/6g19/bffffffffeeg11/6a3ffffffffaff3ffaaabffffffffefffffa6ffffeef3fffffbg14/bf7g12",
  "/bfffffffbb733fffffbg20/b7g10/bffffffff3g14/b7f7g28/6g12/bg11/bg13/eeg10/eafabffff7fff",
  "ffffffeffbffffffffafefffaffffeeffbfeffabg137/7g11/7ffbef7ffbff3g26/eff7fffff7ffeff3ffa",
  "ef3ffffffffafffffaef7ffeef3g20/b27g15/babfffb33g15/eeg10/aabffff7g10/e67fffffffffag19/",
  "bg160/7f7fffff7fffffffeeg12/777fff777feeff7fff767fffffffeef6ffff7f7feeff7ffffeg134/afa",
  "fffffffffefffffefee7g19/efefffffffffaf227ffff77fffffffffaag11/6ffffafffffaffffffag16/6",
  "63fffffffff6f7ffbfeg22/eg10/e667fff77ffffffbg16/6fffa6f7ffeef7fffffbg135/677fffffffffb",
  "f7fabab7fbf33fffag10/eg12/e677fff777faaff7ffff7ffffffffaafffffa3fffeeef7feg35/bbbfffbb",
  "bfffffffbg19/ebffbfffffffabffbffbbfbg14/bbfffefffffag29/efff7fffff7ffff77fffff7fffffff",
  "eeg11/ef6fffff77feefffffff6fffffffffef6ffffffffefff7g141/7g11/7f7fbbbb7fffff7fffff7g20",
  "/b7bffff7f7fbg24/bbf7fffbg21/afbg11/3fbfefbe7fbf3f3fffffbfffffffeg23/afff3g13/eff6ffff",
  "ff7fffbfbfffffbg14/bg12/7ffffbff7ffb7b3ffbff3g27/777fffffbffbfbbg23/3g21/eg28/eg11/eeg",
  "10/eeg17/eeg29/eg14/ab2g15/afff7g11/3g19/baff3fff7f7faaff7g13/affffffaff7fffffffag17/a",
  "b26bfffffffff6g10/bb3ffffffbg31/aaffbffa23bg14/e6fffefafbffffabg13/bbe6g10/3fffffefffb",
  "b33fffag23/af2ffff77ffbafffffe2g10/af6fffaeffffeefffbffaffffffff"]

/-- Packed bitset 46 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask46 : Nat := sunMask% [
  "g170/eg22/bg24/effffeeg22/bg14/bg50/bg68/bg11/bg58/eg18/bg225/efffffeg22/bg17/baffffbb",
  "g16/eg41/ag241/effffffffeefffffffeg256/eg18/eg22/eg25/bg16/effffefffffefffffffbg147/bf",
  "fffbabffbfbbg27/eeg10/bg28/eeffffeg35/bbffffbbg28/eg12/bffbg25/efffffag104/effffffffeg",
  "161/bbbbg98/bfbg13/bfffffffbfbfbg41/bg16/eg18/bg14/bg17/bfffffbfbbg93/eg40/eeg60/eg15/",
  "bag52/eg11/bg34/eg17/bbag22/bbbg68/effffffffbg14/bbeg11/bfffffefffbbg29/eg29/affffffef",
  "fffeeg15/"]

/-- Packed bitset 47 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask47 : Nat := sunMask% [
  "g169/eeg13/7g14/eeg23/efffffffbg37/bb7f3fffffbg20/bg160/eg165/7g51/ef7g15/ef7fffef7g21",
  "/eg16/bfbg21/eeg10/bbbg15/ee7g29/bg160/7f7g13/eeg13/77g15/7f7g15/7f7feeff7ffffeg154/ee",
  "7g34/77g33/eg12/eg35/eg35/77g41/7fffffbg147/bfffbbabffbf3ffffeg43/7g16/7fffeeefffeg35/",
  "bbbfffbbbfffffffbg20/bffbg37/efffffeg39/7g52/7g24/7g153/7fffbbbbg33/bg78/7fbfffffffbf7",
  "f3g13/eg51/7g11/bg27/7ffffbff7fffff3fffffbg129/eg60/eg16/6g31/bg20/bff3g35/7fffffffeg1",
  "9/6g23/bg47/77g20/efeffffffbbg15/eg11/3fffffefffbbfffffeg23/bf7g16/7g17/effffeeg15/"]

/-- Packed bitset 48 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask48 : Nat := sunMask% [
  "g170/eg25/bfffaebg14/bffffffefbfffffbg16/7g20/bb7f3g47/3g139/eg162/bg44/7fffff7fffef3g",
  "15/effffeef7g21/77g15/babfffbg17/eeg17/7g11/67g29/bg160/7g16/eg18/777fffff7g25/eeff7ff",
  "ffeg154/eeg41/77fffffffffeeg22/effffffeg17/7g15/bfeg41/7ffffffbg20/bffffffff7fffffbg13",
  "5/77g14/ababffbfbg35/77ffafff7ffff7g15/bbfffeeef7feg35/bbbfffbbbg39/afffbfffffbg15/bff",
  "fefffffeg45/7g34/7g11/7g24/7g153/7fffbbbbg44/bg24/bbfffffbg35/7fffffffffbf7f3g69/bfbff",
  "fffbg41/3g33/777fffffbfffffbg23/3g205/eg35/eg19/76g10/6g10/bbg47/b7bg15/efffefafbg22/6",
  "g10/3fffffefffbbg36/77g27/beg21/"]

/-- Packed bitset 49 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask49 : Nat := sunMask% [
  "g193/affffffag10/efffffafffffeeg37/bg74/bff7g41/bg11/bg56/afffffbffffeg159/7g11/3g41/3",
  "fffeg19/7fffeg40/baffffbg17/eeg29/eg10/ag197/eg40/efffffff7fffeeg160/efeeg22/eg29/aag2",
  "2/affffffag16/7eg10/7ffffffeg22/eg25/bg16/effff7f7fffefffffffbg149/7ffbabffbfbbg38/aaf",
  "f7g20/a3fffeeffffeg35/bbffffbbg40/abffbg20/bffffefffffag33/7g11/7g14/eg23/eg17/efeffff",
  "ffffeg157/7f7g11/7g37/bg67/7fbfffbfffff3f3g65/7fffbfffffffbg40/b3g41/bffffbg166/7g15/a",
  "g47/aeff7g13/eg17/eg20/eg21/bbbg38/bbffbfffbbg20/efag35/3fffffefffbb3g47/6g10/efffffag",
  "10/bg11/"]

/-- Packed bitset 50 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask50 : Nat := sunMask% [
  "g157/ef7fffffffffee7fffbffbfffbb3fff777ffffffffaafbg14/befffffefbfffffbffef6g11/7g20/b",
  "b7f3g16/7fffb7bbffbg17/bff3g23/7g22/6g29/7g29/7g68/bfffffbbfb7fbbg19/7ffffffbfbg18/bff",
  "bg25/bfffbg26/efffffbff3ffbg23/bffbg11/7fffffffffefbg15/effffeef3ffffffffeeg10/e77ffff",
  "fffffe6ffffbabg11/7fffffffffee7fffffffffbb3ffff77fffffffffa2g30/bfffeeg157/7ffff77ffff",
  "fffeeffffff77fffff77fff777g31/eeff7ffffeffff76g11/6g18/7g35/7ffff77g27/efffefff7feffef",
  "ffff6g28/ee7g28/7fffff77ffff77fffffffff6g17/efffffeffffffeffff66g11/7fffffffffefffffbf",
  "ebg26/bf3fffbf77ffff7g27/bffffffff7fffffbffff6g129/ef7ffffffffbfffffababffbf3ffffef7ff",
  "fffffffef7ffff3g11/777fffffffff2g17/bfffeeefffeg31/efffbbafbfbbbfbg15/eg10/bffbg14/bef",
  "bg13/afafffefffffeg37/efffbfff7ffff77fffffffffefffff77g11/77fffffffff6g23/ef7g153/7fff",
  "abbaffff7ffffff7ffffffffeff7fffffffffbg34/abbfffffbg12/eg11/eg10/7fffffffffbf7f3fffff7",
  "fffffffeff7fffff7bfbfbfbg39/bfbffffebfff77g140/beg30/efffffffffbbbbbg14/bbg27/bffefffe",
  "eeg10/7g19/3fffffbfffff7ffffffffeeffffbffbffbff3fff7f7g37/eg43/bffffff7ffffffffeee7fff",
  "b33g22/7g15/bbafffefafbfbffbbfff7g10/ef7g10/3fffffefffbbfffffef7g21/bb3ffff77fffffffff",
  "b3g15/bbafffffbg15/"]

/-- Packed bitset 51 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask51 : Nat := sunMask% [
  "g157/eg11/eefffffffbffffb3g14/eeg23/efffffffbg166/7g225/bff7ffbg26/bg21/eg17/effffeef7",
  "ffffffffeeg10/eg17/bfbg11/7g10/eg11/bbg15/eeg30/bfffeeg157/7ffff7ffffffffeeffffff77fff",
  "ff7g38/eeff7ffffeffff7g149/ee7g28/7fffff77g33/eg12/effff6g60/3fffff77g41/7fffffbg134/e",
  "g10/bfffffababffbf3ffffef7g16/3g45/eeefffeg35/bbbfffbbbg31/bg37/eg43/efffbffffffff7g10",
  "/efffff77g22/6g23/ef7g153/7fffbbbbffff7g107/7fffffffffbf7f3g13/effffffff7bg53/bg177/eg",
  "60/efffeeg11/7g49/bfffff3g43/eg43/bffffff7ffffffffefefffff77g22/7g17/efffefeffffffbfff",
  "f7g10/eg12/3fffffefffbbfffffef7g23/7g16/7g17/eg21/"]

/-- Packed bitset 52 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask52 : Nat := sunMask% [
  "g183/bbg319/bbg82/bg36/bg77/eg11/eg11/eg17/bfbg22/eg29/eg30/bg176/eeg61/efffffeg100/ef",
  "ffffffffeg37/eeg70/eg12/effffeeg21/efffffbg221/eg16/abfbffffbffffeg18/bg46/eeg39/bbbff",
  "ffbbg31/bg31/eg49/eg23/eg53/eg159/bbbbg122/bfffbg25/bfffbg46/eg147/eg30/eg60/efffeeeg3",
  "6/bg29/bg182/eg18/efffbbfffffeg60/eg21/"]

/-- Packed bitset 53 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask53 : Nat := sunMask% [
  "g178/bg325/bbfbg30/bg49/bg30/efffffbg32/bg44/eg11/eg11/eg17/babg22/eg28/eeg30/bg177/eg",
  "61/eg154/eeg52/eg17/efffffeffffffeffffeeg21/efffffbg238/abfbffbfbg71/efffeg31/efffbbaf",
  "ffbbbfbg63/eg51/bg233/bbfbg101/eg20/bfffbg23/bg200/eg91/efffefeg36/bg15/efffffffbg188/",
  "eg12/bfffffefffbbfffffeg60/efffffbg15/"]

/-- Packed bitset 54 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask54 : Nat := sunMask% [
  "g157/eg11/eefffffffbg20/aafbg14/bffffffefbfffffbffeg13/7g20/bb7f3g22/bbg23/3g302/bg32/",
  "bg11/7g11/bg20/eff7ffffffffeg12/77g15/babg11/7fffffffffeeg17/7g10/a2g30/bfffeeg162/77f",
  "fffffffeffffff77g10/777g31/eeff7ffffeffff77g148/eeg29/7g11/77fffffffffeg17/efffffeffff",
  "ffeffff7g28/bg71/bffffffff7fffffbg136/7g14/abfbffbf3ffffff7g28/777g27/bfffefefffeg35/b",
  "bafffbbbg49/bg15/afffeg47/bfff7ffff77g28/77g35/7g153/7fffbbfbg68/bbg42/7fffffffffbf7f3",
  "fffff7g17/bg45/bfbfffffbfff7g202/bbg30/efffeg62/bg190/7g10/3fffffefffbbfffffeg30/77g26",
  "/bbag21/"]

/-- Packed bitset 55 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask55 : Nat := sunMask% [
  "g157/efefffffffffaeeffffffbg14/effbffaeebg14/bfffffeefbg37/bbfbffbb3f3g20/bfbbg23/3g23",
  "/7g165/7g23/7g88/bffffffffbg23/bg11/7ffeff3fffffbg20/eff7g21/7g11/6ffffbabfffbg17/aebf",
  "ffbabg10/7ffffefffffa2bg16/eg12/bg152/efffffff7fffffff7ffffffffeg18/7f7fffff7g34/eg64/",
  "eg15/efeg31/7ffffeg32/efeeg11/eg10/aefffffbg12/7fffefffff2g17/afffffaffffffag18/7g14/b",
  "g29/bffbg14/effbg20/bfffffeff7g141/7g12/bffabfbffbf3g18/bg20/efffffff2b7g21/ef7feg31/a",
  "effbbafffbbbffffffeg32/efafbffffabg15/afffffffffaffag42/7ffffe7g65/7g153/7effbbfbfffbf",
  "fffffff7fffffffbbfag20/eg23/bbg10/ag31/7fffffffffbf7f3fffff7fffffffbfffbfffffbg13/eg31",
  "/bfbg21/7g25/7g14/bfbfffb7bg10/7f7ffffffffbfbg24/7g43/bbff3g13/bbbebg17/7ffffffffbbf7g",
  "28/eg32/efffffffffbg15/efbffbefbg13/eeefbg171/7g11/3bffffefffbbfffffefeg28/7fffffag21/",
  "bfafffffbfffbffaffffffff"]

/-- Packed bitset 56 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask56 : Nat := sunMask% [
  "g199/aeebg14/bffffffefbg37/bbfbffbbff3g47/3g302/bffffffffbg35/7ffeff7fffffbg20/eff7g21",
  "/7g11/6ffffbabfffbg36/7ffffefffffa2g17/eg12/bg152/eg43/7fffffff7g34/eg152/effeg42/7g40",
  "/eg18/7g14/bg50/bg20/bfffffeff7g141/7g15/abfbffbf3g39/eg31/ef7feg35/bbafffbfbg39/efffb",
  "fffffbg15/ag55/7g71/7g153/7fffbbfbfffbg40/eg23/bbg10/ag31/7fffffffffbfff3g37/eg31/bfbg",
  "47/7g44/bg26/7g83/7ffffffffbbf7g28/eg80/eeeg185/3fffffefffbbg36/7fffffag21/bfag21/"]

/-- Packed bitset 57 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask57 : Nat := sunMask% [
  "g157/efefffffffffbeg28/aefbg14/bffffffefbg43/bbg353/bg77/eg41/babg21/bebg27/aag30/bg17",
  "7/eg61/eg119/eg32/effeg83/eg33/bg71/bfffffeg160/abfbffbfbg47/ag23/efffeg31/afffbbafffb",
  "fbg49/bg15/ag60/eg224/bbfbfffbg16/bbfbg44/bbg10/ag41/bfffbg254/bbfbg26/bbg30/eg42/bg15",
  "/efbg207/bfffffefffbbfffffefeg56/bfafffffbg15/"]

/-- Packed bitset 58 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask58 : Nat := sunMask% [
  "g193/efffffag23/eg41/bfbffbbbg352/bg47/eg29/eg36/7ffffbbbfffbg36/7ffffefffffe7g30/bg15",
  "2/eg43/7g195/effeg83/ag33/bg77/eg144/7g12/bffeffbffbfbg39/effffffffbg26/eg36/bbfffbfbg",
  "39/efbffffffbg16/bfffffffffaffbg269/efffbfbfffbg40/eg23/bbg10/ag31/7fffffffffbg73/bg23",
  "/7g59/7g10/bfbg68/bbg47/bbg30/eg81/eg174/7g11/7bffffffffbbg36/7fffffbg21/bfbfffffffffb",
  "ffaffffffff"]

/-- Packed bitset 59 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask59 : Nat := sunMask% [
  "g151/beffbg23/bg13/afffbffeg10/eeffffafffffeebfbfffffbg16/7g10/bbfbbfbfbbbbf37g19/bfbg",
  "13/7g10/37g16/7fffbbf3g34/bg11/bg20/bg26/bffffffffag10/efffbfeg141/7fffffffff6f7ffbfff",
  "bffffbbg20/eg11/7f7ffaef3bff6f3ffffffffaeffffa6f7ffeef7ffffffbg14/eg11/2bf7fbabfbfbeff",
  "bg19/bebg10/7g11/6g10/bfffffe6g12/bfbg150/afbfffef7ff7g20/7g11/7fffbfbff7g12/afffffbf7",
  "fffeeffffbg155/affafbg27/ag12/77fffff3fffag13/bffffffeffbfffffag17/e7fffffffffeefffbfe",
  "fbg25/bfffbffffffff7ffffaefbg15/eefffb6f7ffeef7fffffbbg31/bfbfffbfff7g19/bfbfbg13/bfff",
  "bg17/bfbfffffffbf7g20/6g12/b77ababffafbff3g23/bffffffff7ff7aaef77fffb77g14/7f7feeff73e",
  "g35/bbefffabfffbg36/abefbbfffbbg14/befffeffbfbaffbfbg27/e7g11/7g22/eg15/eff7g14/efeg12",
  "/7g154/b3fbbfbffffff7g35/7fbfffbg19/bbfffffffbffbfffbg27/3fb7ffbffbaf3f3g55/efffffffff",
  "7fffbfbbffffbbg36/bfbffbg19/b7bg10/7f7fbfbf3ffffbbg13/bbbffffffb3bg42/bbff33g34/7fffff",
  "ffffbf37g24/bfffbg15/eg15/afag29/eg15/aeag15/afag15/eg19/6e7fffffffff6e7fffffffefeg23/",
  "eeg18/7fffff77g13/e6f7fefef77g20/6eg10/3bffffefffbb2ffbg20/eeg10/7fffffefffff6g10/eeff",
  "fbaaffffffbfbbffaffffffff"]

/-- Packed bitset 60 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask60 : Nat := sunMask% [
  "g193/bg17/efffffbfffffefbg35/bbffbfbg72/7g41/bg68/ag10/efffffeg153/7g47/7ffbffbfff7g10",
  "/affffff7f7ffeg36/7ffffbbg41/7g11/7g10/bffffff7g209/7g21/efffffff7fffeeg206/7g10/ag20/",
  "effbfffffag17/eg11/efffffeg40/7fffffffbg16/effff7f7ffeffffffffbg148/b7ffbbbg40/7fffbbf",
  "ffffffbg20/eeffffeg35/bbg46/bbffbffffbg15/bffffeffbffag32/e7g11/7g56/efeg167/b7g11/7g3",
  "5/7fbfffbg28/bffffffbg27/7fbfffbfffffff7g65/7fffbfffffffbg197/7fffffffffbg27/bfffbg31/",
  "ag47/bg17/efbg15/eg20/eg11/eg80/eg26/eg10/3bg46/7g22/efffffbg10/bffaffffffff"]

/-- Packed bitset 61 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask61 : Nat := sunMask% [
  "g193/effffffeg16/bfffffeeg40/bfbffbbff3g47/3g71/bg47/bg19/efffbg158/bffffffffbg35/7ffe",
  "ff3fffff3ffffffffag11/eff7g33/6ffffbabfffbg36/7g11/6g10/bffffffeg12/bg152/efffffff7g35",
  "/7g21/eg11/eeg160/effeg42/7g10/eg29/ag17/e7g14/bfeg48/bg16/efffbfffffeff7fffffbg135/7g",
  "15/ababffbfbg35/7fffafffffffff7g19/efff7feg35/bbefffbbg40/afffbfffffbg14/befffefffffaf",
  "fbg42/7g58/eg12/7g157/bbfbffffff7g37/bg23/bbg10/bg31/7fffffffffbfff3g69/bfbfffffbg75/7",
  "f7g35/7g83/7fffffffffbg27/bfffbg31/eg47/eeag15/efag15/eg19/7eg10/6g77/efffefeg35/3ffff",
  "fefffbb3g35/7fffffeg16/effffbbafffffffffbffaffffffff"]

/-- Packed bitset 62 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask62 : Nat := sunMask% [
  "g179/bg17/bg25/efffbg36/bbfbfffffff7g19/bfbg46/bg70/bg35/ag16/eg156/bfffbg47/bg13/ag11",
  "/eg36/7bf7fbbbfbg25/bfbg10/7g11/7g10/bg19/bg152/eg10/7g32/7ffffffff7g12/eg173/effeg43/",
  "7g23/bg15/ag17/eg11/efffbfefbg25/bfffbg33/efffbfffffeg157/bf7abbbfffffff7g23/bg17/7fff",
  "bg25/beg35/bbg51/bfffbg15/bg10/affbg29/eg71/eg286/7fffffbffbg74/bffbg67/bfbg10/7g12/bg",
  "15/bg57/7g44/bg113/bg17/bg36/eg10/7eg35/eg70/7g11/7bg35/eg10/7g22/effffbfbfffffffffbff",
  "affffffff"]

/-- Packed bitset 63 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask63 : Nat := sunMask% [
  "g223/eg37/bfffbfbg54/7g21/bbg96/bg182/bg42/7f7fffffbfff7f7g15/7ffffeg36/7ffffbbg41/7g1",
  "1/7g17/7g165/afbfffeg37/7g21/afffffff7ffffeffffbg201/7g34/bg23/eg11/efffbfeg40/7g24/ef",
  "fff7ffffeffffffffbg34/bg113/bffabbbg44/bffffffffb7g61/bbffffeg41/bfffffffffbg14/bg10/b",
  "g32/eg12/7g58/eg180/7g105/3fffffbfffffff7g69/bfffffffbg161/7g35/7fffffffffbfbg25/bfffb",
  "g31/bg47/bfbg17/bg36/eg11/effffffffeg51/7g45/7g11/bbg46/7g36/bffbg11/"]

/-- Packed bitset 64 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask64 : Nat := sunMask% [
  "g18/4d4e6f9b9bbf019f2g13/dcceeffffffff44e6ff40aff45fe7f0f0fff142a2f880a2fff0a2ff00bfff",
  "f1b3fffffff002f0ff12a0fffffff232baff8aa8f412b0g13/98fa8ffffffff47e4fffffff22fa0f0fafff",
  "1f2a0f806f4ff82aff222aff0f2a1fffffff001f0f401affffffff019a8fc8da9g19/dcdecfffffff445e4",
  "ff45f1f80faff0f1fff143a0fc01a0ff85a0f80fag14/080f0f004a0fffffff090b0f888a8f110e0g13/99",
  "dbfffffffff44e4ff40a4fffffff6fffff3f7b3ff8fa8ff91b1f4f1aff8f4a0g127/4f0f8f5f1f9fffffff",
  "4fffcfcfff8f4f0f8g13/df8f8fffffff4f5fcfff0f8f5fff8f6f2fff5fff8fdf1f9fff2f8f5fffff4f0f8",
  "ffffffff11f1ff00f0ffffffff14f8ff8af8ff12f0g14/88f8g14/40f0fffffffff4ffff4ff0ff00f0ffa2",
  "f3fffffffff0f0fffffff193f1f082a0fffffff192a0f99bb9f092a8g13/98aa8fffffff4c6ecffc2a0f89",
  "fa4f1f2fff1c2a0f8c2a0ff8aa0f282aff0f6a1ffffffff01ffff01a0fffffffc55f4fffffff811a1g13/9",
  "89affffffffc55e5fff1a0fc6fe4f8f1fffd47e4faf3a2ffa1a0fa01bffaf3aag127/322f2f043b0ffffff",
  "f99ba8f88aaeg19/d8aa8fffffff44fe4ffffa0ff1fe0f0faffff42a0ff82f0ff83a0f822affcfaaafffff",
  "fff06ffff04a5ffffffff14afffcce9g20/8ca9ffffffff44f5ff64a1ff0fa1fffcffff46a1ff15bffff4f",
  "1ff15bg15/19fff331bg14/b9fbff311bg15/bbg10/55ffff51bff75ffff3f1fff35bbffb17ffff9bbff3f",
  "1bff3f3bg26/21fa2ff8aa8f21aag14/baaa8fffffff646e4ff42a4f22ff0fbf3fffbcef8fa0aa0ff82e8f",
  "20ffff2f2a0fffffff88cfcf98fb8ffffffffbfabf98ca8f89df8g13/9fcaffffffffcccecffcca8f88ff8",
  "f8fcfff9cea8ffffffff8ca9faaeaff8fca8fffffff544f4fdddfdfffffff454e4fffffdf4f4e4g13/dcce",
  "cffffffff44e4ff46ecf64ff4f5f5fff566e4fc44e4fffffff6f6eff4f4f4fffffff003fff081f1fffffff",
  "011a2f889e8f111a0g25/445e4ff45e4f22ff2f0f1fff143aff80fafff81a0ff09aff0f1a0fffffff99bf9",
  "f113b9fffffff111b1f99bb9f55ff5g13/999bffffffff555f5ff51b3f9dfb9f1f1fffffffff911f1ff9fb",
  "9f11fbff9f9b9fffffff000f2f880a0ffffffff10e8fca8a8f0b0a0g14/88a8ffffffff55ffff40a1f18fb",
  "0f4f4fffff2e0f8afa8ff80a1f000aff0f0f0g13/80faffffffff010a0f889aaf010a0g13/988a8g14/59b",
  "1f00fa2f2f0fff942e2fa66a2ff88aff222aff0f0a0fffffff000f0f002a0g13/888acf236ag14/bc8f8g1",
  "4/40a0f00fa1fef8g16/81a0f888aff9f8a8fffffff100f0f200e0fffffff2f0a0faaaaeg19/999bffffff",
  "ff544e4ff51b1f22fb6f0f1fff362a6f800a0fffffff002aff0f0a0fffffff04ff0f00fa0fffffff01faff",
  "ffffff03fa0g13/9dfb9g14/5fb1f13fb1f2fffff14fa1f91fb1ffcfa0f01fag14/880fff000affffffff0",
  "18aff888aff010bg14/d98bffffffff444efff41aff44feff0f4fff943fff800bfff84aff004aff0f1afff",
  "fffff"]

/-- Packed bitset 65 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask65 : Nat := sunMask% [
  "g18/454e6f9b9bbf011f2g13/dcceeffffffff44e6ff40aff45fe7f0f0fff142a2f800a2fff0a2ff00bfff",
  "f1b3fffffff002f0ff12a0fffffff232b2ff8aa8f412b0g13/98fa8ffffffff47e4fffffff22fa0f0f2fff",
  "1f2a0f806f4ff82aff222aff0f2a1fffffff001f0f401affffffff011a0fc8da9g19/dcdecfffffff445e4",
  "ff45f1f00faff0f1fff143a0fc01a0ff85a0f00fag14/000f0f004a0fffffff010b0f888a8f110e0g13/99",
  "dbfffffffff44e4ff40a4fffffff6fffff3f7b3ff8fa8ff91b1f4f1aff0f4a0g127/4f0f8f5f1f9fffffff",
  "4fffcfcfff8f4f0f8g13/df8f8fffffff4f5fcfff0f8f5fff8f6f2fff5fff8fdf1f9fff2f8f5fffff4f0f8",
  "ffffffff11f1ff00f0ffffffff14f8ff8af8ff12f0g14/88f8g14/40f0fffffffff4ffff4ff0ff00f0ffa2",
  "f3fffffffff0f0fffffff193f1f082a0fffffff192a0f99bb9f092a8g13/98aa8fffffff4c6ecffc2a0f09",
  "fa4f1f2fff1c2a0f8c2a0ff82a0f282aff0f6a1ffffffff01ffff01a0fffffffc55f4fffffff811a1g13/9",
  "89affffffffc55e5fff1a0fc6fe4f8f1fffd47e4faf3a2ffa1a0fa01bffaf3aag127/322f2f043b0ffffff",
  "f99ba8f88aaeg19/d8aa8fffffff44fe4ffffa0ff1fe0f0f2ffff42a0ff02f0ff83a0f022affcfaaafffff",
  "fff06ffff04a5ffffffff14afffcce9g20/8ca9ffffffff44f5ff64a1ff0fa1fffcffff46a1ff15bffff4f",
  "1ff15bg15/11fff331bg14/b9fbff311bg15/bbg10/55ffff51bff75ffff3f1fff353bffb17ffff9bbff3f",
  "1bff3f3bg26/21fa2ff8aa8f212ag14/baaa8fffffff646e4ff42a4f22ff0f3f3fffbcef8fa02a0ff82e8f",
  "20ffff2f2a0fffffff88cfcf98fb8ffffffffbfabf98ca8f89df8g13/9fcaffffffffcccecffcca8f88ff8",
  "f8fcfff9cea8ffffffff8ca9faaeaff8fca8fffffff544f4fdddfdfffffff454e4fffffdf4f4e4g13/dcce",
  "cffffffff44e4ff46ecf64ff4f5f5fff566e4fc44e4fffffff6f6eff4f4f4fffffff003fff001f1fffffff",
  "011a2f889e8f111a0g25/445e4ff45e4f22ff2f0f1fff143aff80fafff81a0ff01aff0f1a0fffffff99bf9",
  "f113b1fffffff111b1f99bb9f55ff5g13/999bffffffff555f5ff51b3f9dfb9f1f1fffffffff911f1ff9fb",
  "9f11fbff9f9b9fffffff000f2f000a0ffffffff10e8fca8a8f030a0g14/88a8ffffffff55ffff40a1f10fb",
  "0f4f4fffff2e0f8afa8ff80a1f000aff0f0f0g13/00faffffffff010a0f889aaf010a0g13/988a8g14/51b",
  "1f00fa2f2f0fff142e2fa66a2ff80aff222aff0f0a0fffffff000f0f002a0g13/888acf236ag14/bc8f8g1",
  "4/40a0f00fa1fef8g16/81a0f888aff9f8a8fffffff100f0f200e0fffffff2f0a0faaaaeg19/999bffffff",
  "ff544e4ff51b1f22fb6f0f1fff362a6f800a0fffffff002aff0f0a0fffffff04ff0f00fa0fffffff01faff",
  "ffffff03fa0g13/9dfb9g14/5fb1f13fb1f2fffff14fa1f91fb1ffcfa0f01fag14/000fff000affffffff0",
  "10aff888aff010bg14/d98bffffffff444efff41aff44feff0f4fff143fff800bfff84aff004aff0f1afff",
  "fffff"]

/-- Packed bitset 66 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask66 : Nat := sunMask% [
  "g21/eeg11/eg27/dfefffdfffffffff7f7g29/7f7g14/dfeg12/effdfefff5ff6g14/dffeg33/7f7ff57f6",
  "g10/eg20/eefeg11/eg27/effeffffffff6fffffeg16/777fffe67fefffffffeg23/eedg15/efdefff5g17",
  "/dg11/cfffff5g10/7fffff7g17/efdeffefdg153/efffffffffeg17/efffffff7fffffffdfefffffff7f7",
  "fff7fffffff5g15/ef5g16/cdfeg14/cffeff7ff7g14/cg35/5ff7ff4dg17/dfeg85/7f7fff7f7f7g21/7g",
  "16/cdeg12/effffffffdff7g25/eddfffff5eg10/7ffffdffffef7f6fffffffecdfffefffeg134/dg41/dg",
  "10/7dffffffff7fffffff7ffffff57f7fffff7g32/cdg12/efffcdeg39/efeg15/dg17/ddg160/dfffff5f",
  "eg15/eg11/4fffff47e7g20/4ff7g15/7f7g14/cffeg14/cffeffdffeg32/cffeg31/efffffffffeg15/dg",
  "12/eeg26/cg11/6dffff4feeg13/77ff7fe4g16/6fdf7g31/effefff5feg26/657fffff7f7g13/75ffffe5",
  "g11/dfeff7f7f7g14/dg23/5ff7g14/dg10/755g15/7f7g11/5f7g15/dg16/cdg12/efffedffffffeg15/d",
  "g17/c5e7g15/7ffffeg11/ddfffff7f7g16/eg17/efffffeg34/dg11/7g24/effff7g16/dg17/dg23/dg17",
  "/5g35/dg37/efffefeg33/7ffffff7f7g14/77ffff77f7g10/eg21/dffeg38/dg17/5ff7fffffff7fffff7",
  "5ff7ff5ff7fffffffedg40/ecdffff5g17/dg10/e45ffff67fffffffff7f7ffff77fffe4dg10/cdg15/"]

/-- Packed bitset 67 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask67 : Nat := sunMask% [
  "g22/eg87/7f7g29/effdg23/dffeg33/7f7ff5ff6g32/eg13/eg27/effeg38/67feg51/dg22/dg55/effff",
  "dg181/eg39/dg17/5g16/effeg38/eg38/7ff6g155/cg14/eg45/5g16/dg17/cdfffffffeg213/7f7fffff",
  "7g32/cdg12/eg63/dg17/ddg184/eg41/4g35/dg17/dg86/eg29/eg68/eg113/dfffffdg11/dfeg21/dg41",
  "/dg42/5f7g15/dg30/eg69/eg20/7g117/7g34/dg23/dg91/eg46/7g17/7fffff7g12/eg24/eg80/7ff7g5",
  "0/dg77/cg16/"]

/-- Packed bitset 68 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask68 : Nat := sunMask% [
  "g21/eeg87/7f7g29/effffeg24/eg33/7f7g37/eg14/eg27/effeg31/7f7g60/eg77/eg186/eg17/eg13/7",
  "g23/eg21/eg14/effeg20/eg38/7ffeg20/eg229/eeffffefffeg197/7g15/7f7g52/efffefeg261/eg17/",
  "eff7g20/eg20/7g32/effeg38/effeg31/efffffffffeg151/effeg40/7f7g13/7g20/eff7f7g150/eg46/",
  "7f7g15/7g23/7f7g34/eg77/effff7g154/eg42/7f7g15/7g43/eg59/7g31/eg42/eg41/eg23/eg11/eg16",
  "/"]

/-- Packed bitset 69 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask69 : Nat := sunMask% [
  "g21/eeg11/eg29/eg45/7f7g38/7g54/7g42/eg11/eg27/effeffffffff6fffffeg17/77g64/7g29/effff",
  "f7g37/eg168/eg17/eg27/7g49/eg20/7ff7g14/eg35/7ff7g219/7g11/7g22/eg206/7g14/77f7g52/eg2",
  "49/7feg27/6fffff6feg60/eg23/eg32/eg44/eg28/eeg26/eg11/7fffff6feg15/7ff7g23/7g158/7ff7g",
  "26/77g17/7g60/eg11/eg33/e7e7g39/7f7g194/7g73/eg39/7ffffff7f7g59/eg74/7ff7g62/7g35/77g1",
  "1/7ffff77g33/"]

/-- Packed bitset 70 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask70 : Nat := sunMask% [
  "g21/eeg87/7f7g16/eg76/7g40/eg13/eg165/5g37/eg186/eg39/dg17/dg16/cdfeg14/dg23/eg35/5g24",
  "/dg95/7g23/7g256/dg62/7g14/77g41/dg12/efffdg59/dg17/ddg262/cffeg14/dg41/cg74/eg26/eg17",
  "/cfeg42/7g92/dg17/dg23/dg84/5g17/dg16/eg13/eg45/efe7g41/7g16/eg135/dg41/5g73/eg70/7g37",
  "/eg56/5g17/5g17/dg41/dg60/7g16/ddg15/"]

/-- Packed bitset 71 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask71 : Nat := sunMask% [
  "g18/ef6e7fbfbbffabbf7g26/e6f7fff6fff77ff7faf2fffff7f7ffafaffffee7fffffffff7f3g27/2ffff",
  "ffafffb6bg15/eg12/7g10/3ffffffafffff7ffff6fffffe6efffeaaffff6ag14/63beffffffffaffebfef",
  "feg21/eg10/6e7ffff67fffb2ffffafbfff777g10/e7e7feffag20/67feffffffff7ffffffffaff7g30/ef",
  "ffff7g10/efffff7ffffffafaffffffffeffafffffag134/7g17/efffffffffbg25/7fffffffefff7fffbf",
  "efefff7g13/efffffffffefeg16/3af7g15/affffbaf7g14/eg30/effff7ff7ff2fffffeef7fffffffffeg",
  "136/7g25/b3g27/7f7fff7e7ff7ff7faf3ffff77f7fbffafffe7e7feeffffaffabg145/bfbebg26/eg10/6",
  "eff7ffffe7fffffffafaffff77f7ffeffffff7e7feeaaffefeabg15/6e7fffffffff6efffffeg22/eg11/6",
  "f7fff6e7fffffbg11/7ffffbffffef7g157/3fffffffaaffffbag26/6e6f7ff66e7f32ff3fbg11/bafafff",
  "e7fffeeffff6fff7g13/bbffbg13/bfffffabg28/effffffefffffaffbfag18/effffefffffag32/e7g10/",
  "eg15/eg11/efffff6feff76ff7fffffff77fffff6feffffffffeffeff7fff7g31/afbeff3b3a3g25/7e7f7",
  "fffffff33ff3fffffff77ffffb2faffffff7ffebaff3f7b3g13/777fffffffff3f7f7fffffff7fff7g27/7",
  "f7ff77f7fffffffbg26/bg22/2g11/2ebfffafffff2f7g15/eg17/6e7fffff3fffffffff7f7ffffeffff6e",
  "7fffbbffff6f3g13/a3feffffffff3f7fbfaffaff2b7a3g32/7ff7fffffffag20/effeefag20/372e3g38/",
  "eeg16/66eff33ff3fffag16/eff7fffffffbfeebg13/a72f3g13/afag35/7f7fff7f7fb6ff7faf3ffff77f",
  "7ff6g16/afff3g14/3ffbfffffff6ffeffffffff2bfabg37/33ffbfafffff77g16/eg23/33afffffffff3f",
  "afffffeffffb2g28/efffff67fff76ffffbf6ffff77fffb2fffffe6ffffeeg15/"]

/-- Packed bitset 72 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask72 : Nat := sunMask% [
  "g21/effffffffeg116/eg77/efffffeg29/eg27/eg10/eeg119/eg43/efffffeg152/eg83/eg60/eg41/eg",
  "250/eeffffeffeg269/efffffeg273/eg29/eg58/eg71/eg161/effefffffeg71/eg155/eg104/eg17/eff",
  "effeffeg68/effeg140/eg101/eg113/eg78/eg29/eg11/eg16/"]

/-- Packed bitset 73 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask73 : Nat := sunMask% [
  "g147/affffeg40/bg24/eeffffeeffffeag15/bbg13/bg50/bg107/eg29/afbg11/efffffag152/eg51/bg",
  "21/efffffffffefeg16/bg18/afffffeg16/eg41/ag250/eefffffffeg256/eg18/eg22/eg11/eg30/bfff",
  "feg167/abg33/eeg10/bg16/bafffffeg10/eg35/bfffffeg42/affbg20/effffefffffag155/affefffff",
  "eg42/bg13/bafbfffffffffefeffbffbg136/ag13/bfffafffffeg17/eg25/bg22/eg10/efbg13/bg15/bf",
  "bffbg218/efeg64/eg34/eg18/bg10/eg14/eg68/eg23/bbeg17/efffffeg28/eg29/afffffeeffffeeg15",
  "/"]

/-- Packed bitset 74 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask74 : Nat := sunMask% [
  "g193/bffffffbg10/eg11/efafffffag14/7g53/7g39/7g49/7g30/eg29/ag10/eg143/7g17/eg35/7g15/",
  "bg31/eg37/bg22/eg41/ag210/7g17/7g17/7fffeeg196/efff7g15/bg17/7fffefbafffffag16/7g11/7f",
  "fffffeg34/7f7g11/bg23/7g165/bbg32/6e7f7ffffffffbffbg25/eeffffeg35/bg48/bffbg25/efffffa",
  "g33/7g26/eg41/efeffffffffeffeg140/7g13/7f7g11/7g27/7f7g40/bg34/3fbfffbfffffff7g65/7fff",
  "bfffffffbg133/7fff7g62/bffbg23/7fffffffbfffbg13/ef7f7g13/ag39/7g43/eg41/7g42/bffbg25/e",
  "g23/7g13/bg40/eg18/7g10/effffff7ffffeg16/"]

/-- Packed bitset 75 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask75 : Nat := sunMask% [
  "g21/effffbg35/7g49/bg27/3ffffffbfffffbg71/eg81/77g11/bg100/efffff7g23/eg13/eg210/bg69/",
  "bfffffff7g14/eg41/eg216/7g11/7g22/eg156/bg49/7fffffffffbg31/bg28/eg54/bg189/bbfffffbg2",
  "7/efffff77fffffffbg14/eg11/eg92/bg64/e7g26/eg17/7fffff7g17/eg13/eg142/7g11/7f7g11/7g27",
  "/7g77/3ebfffbfffffff7g33/7f7g41/bg137/7g62/7ffbg111/7f7fffffffff7g10/eg20/bg83/bg63/bg",
  "40/efffff77ffff7ffffff7g10/eg11/eg16/"]

/-- Packed bitset 76 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask76 : Nat := sunMask% [
  "g20/7e7fffffffeg30/67f7fff7fff77g16/effeffffff7g39/bbg51/bffffffbg16/bfbfffebafffffaff",
  "ffffff7f3f7f777g12/bfffbfbg32/77fffff77g11/3g16/bfb7ffffbg14/bg29/7g30/eg40/efffffeg13",
  "3/bfff7f7g15/efffff6g29/6fffffff7fffffffbfff3g11/bfffff3fffffffffeg31/7ffffbbffff7ff7g",
  "32/77f7fffffffff7g16/b3f7g141/bffff7g12/7fffffffffe7g29/77fffff7g11/7fffffffffafffffff",
  "3fffeeffffbg131/bf3f3fef7f7fffffffffbbg38/efff7fffff7fffffffffbg17/3bbfefbafffffabffff",
  "fffff7ffffffeg10/7afffffeg33/e7f7fff7g29/7f3g46/bfff7g29/7g37/bg41/b7ffbbbff67feg26/66",
  "7f7ff77fff3bg28/eeffffeffeg32/bbffffeg41/bbffbg20/bffffeeffffaffbffffffff7g21/7fffffff",
  "7ffe7g26/7fffff7fffff7g19/eg11/eg134/bfbfbf777g11/7b7ffffffff7ff7g26/77f7fffffffbfffbg",
  "20/bfbfffffbffbffbbfffffffff3f3fff7g11/3fbfffbfffffff7g26/7g36/3f3fffbfffffffbg127/3fb",
  "f3f77ff7g13/bbbfff77g40/33ffbfffbg16/bffbfffffffbfffbfffffffff3f3f677e7g13/afbeg32/7ff",
  "f7fff7f7fbfffffff3fffffffffefbeg14/effebfffffff7fff7f6ffeg11/effffffff7ffe7g37/3bfbbg2",
  "3/7feffag14/bfffff777eg10/baffbbbefff7g29/efffff77fff7fffffff7g16/b7bfffffbffbffafffff",
  "fff"]

/-- Packed bitset 77 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask77 : Nat := sunMask% [
  "g21/eg39/77g10/7g19/effffff7g122/efeg21/7g53/7fffff77g11/7g19/7g80/eg258/7g17/7g52/7ff",
  "7g65/7g146/7g23/7g29/77fffff7g11/7g17/7ffffeg146/7g59/7g27/7ffffffeg35/eg249/7g29/67ff",
  "ff7g194/7g10/eg27/7fffff7fffff7g19/eg153/77g11/7g10/7ff7g26/77g65/7g11/7g13/7g63/7f7g1",
  "46/7ff7g20/7g41/7g53/77eg58/7f7fffffffff7g12/eg47/eg11/e7g70/eg21/7g23/7g35/77g11/7g39",
  "/"]

/-- Packed bitset 78 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask78 : Nat := sunMask% [
  "g20/7e7g45/7g24/effffff7g122/efeg114/7g339/7g17/7g329/7g29/7ffffeg206/7g27/7ffffffefff",
  "ffeg28/7eg46/7g29/7f7g161/7g80/eg119/eg38/7g11/7g58/eg11/eg156/7g11/7g105/7g13/7g63/7f",
  "7g149/7g117/7f7g57/7f7g58/eg11/eg12/7g70/eg82/7g11/7g17/7g21/"]

/-- Packed bitset 79 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask79 : Nat := sunMask% [
  "g21/eg50/77g16/effeffffff7g122/efeg14/7fff7f7g93/7g121/eg143/7f7g21/7g37/7g11/7g17/7g4",
  "1/7g10/7g35/77g11/7g17/7g171/eg37/7g21/efffffff7fffeeg142/ef7f7g59/7g27/7fffeffeg16/7f",
  "fffffeg11/eg46/7g31/7g50/7g110/7fffffff67g40/7g30/eg46/eg71/eeg16/7g21/7fffffff7fff7g3",
  "2/7fffff7g19/eg152/77g23/7ff7g87/7f7g15/7g13/7g63/7f7g139/7fff7g25/77g94/eg17/eg65/eg3",
  "3/7feffeg11/eg12/7g65/7feffeg20/777g22/7g35/77fff7fffffff7g39/"]

/-- Packed bitset 80 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask80 : Nat := sunMask% [
  "g21/eg51/7g19/effffff7g122/efeg81/7g32/7g327/7g11/7g17/7g52/7g48/7g17/7g451/7g27/7ffff",
  "ffeg35/eg249/7feg239/eg33/7fffff7g19/eg177/7ff7g119/7g63/7f7g170/7g41/7g114/7g11/7g12/",
  "eg60/7g65/7g50/7g35/77g11/7g39/"]

/-- Packed bitset 81 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask81 : Nat := sunMask% [
  "g21/eeg11/eg26/77feffffffff7g19/effff7f7fffffffff7f7g16/eg95/eg23/eg11/eg39/6ffeff7ff7",
  "fffffffff7ffffefefffffeffff7f7ffeg47/7g29/eg31/eg11/eg198/eg15/7fffffffefffffffff7g52/",
  "7ff7g50/6ffeg11/7g29/eg10/eeg10/eeg29/effffe7g16/eeg16/eg264/eg50/6ffefffff7ff7g11/77g",
  "11/7f7ffefeffffffeg28/eg63/eg185/7feg27/67ffff6feg40/7g19/eg23/eg29/effeg17/effeg23/eg",
  "29/eg38/7ffeff6fefff7g11/6fefffffeg18/6g158/7ff7g26/77g17/7g48/eg11/eeg10/eeg26/7fffff",
  "7ff7g16/eeffffeffff7f7fffffffff7f6g158/7g35/7fffff7g55/eg11/eeg38/7fffff7ff7fffffffff7",
  "g12/eg18/eg17/eg23/7g38/7g11/7g65/7g35/7g12/7ffff77g33/"]

/-- Packed bitset 82 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask82 : Nat := sunMask% [
  "g21/eeg41/eg47/7g148/eg39/6g89/7g29/eg329/7ff7g50/7g139/eg324/7g14/77g54/eg249/7g29/6g",
  "125/eg44/eg29/eg44/eg44/7g158/7ff7g26/77g78/eeg10/eg36/7g41/6g158/7g35/7g73/eg39/7g143",
  "/7g65/7g53/77g33/"]

/-- Packed bitset 83 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask83 : Nat := sunMask% [
  "g21/eg40/7g47/7f7g16/eg95/eg75/7g18/7g359/7g70/7ff7g50/7g464/7g15/7g54/eg249/7g29/67ff",
  "ff6g42/7g19/eg23/eg29/effeg44/eg29/eg38/7fffff6fffff7g11/7g26/6g158/7ff7g26/77g17/7g60",
  "/eeg10/eeg26/7ffffffff7g39/7f7g158/7g41/7g107/7g18/7g49/eg140/7g35/7g12/7ffff77g33/"]

/-- Packed bitset 84 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask84 : Nat := sunMask% [
  "g21/eg39/77g10/7g19/effff7f7fffffffff7f7g112/eg81/7g12/7g343/eg15/7fffffffefffffffff7g",
  "52/7g53/6g464/7ff7g12/7g11/7f7ffefeg35/eg63/eg185/7g29/67g47/7g43/eg29/effeg17/effeg53",
  "/eg38/7ffeff7fffff7g13/efffffeg18/7g158/7ff7g26/77g17/7g61/eg11/eg26/7ffffffff7g27/7f7",
  "fffffffff7f7g158/7g41/7g116/7fffffffff7g12/eg60/7g116/7g48/7ffff77g33/"]

/-- Packed bitset 85 in the quad geo5r04neg y certificate. -/
noncomputable def certificateQuadGeo5R04NegYMask85 : Nat := sunMask% [
  "g21/eg90/7g207/7g359/7fffffffeg62/7ff7g50/effeg118/eeg16/eg315/6ffefffff7ff7g12/7g16/e",
  "feg35/eg63/eg185/7g29/67g124/eg17/effeg53/eg41/eg22/eg24/7g158/7ff7g26/77g17/7g61/eg38",
  "/7ffffffff7g200/7g41/7g107/7fffff7g12/7g190/7g48/7fffff7g33/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R04NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R04NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R04NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R04NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R04NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R04NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R04NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R04NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R04NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R04NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R04NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R04NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R04NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R04NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R04NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R04NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R04NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R04NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R04NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R04NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R04NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R04NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R04NegYMask22
private noncomputable def m23 : Nat := certificateQuadGeo5R04NegYMask23
private noncomputable def m24 : Nat := certificateQuadGeo5R04NegYMask24
private noncomputable def m25 : Nat := certificateQuadGeo5R04NegYMask25
private noncomputable def m26 : Nat := certificateQuadGeo5R04NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo5R04NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo5R04NegYMask28
private noncomputable def m29 : Nat := certificateQuadGeo5R04NegYMask29
private noncomputable def m30 : Nat := certificateQuadGeo5R04NegYMask30
private noncomputable def m31 : Nat := certificateQuadGeo5R04NegYMask31
private noncomputable def m32 : Nat := certificateQuadGeo5R04NegYMask32
private noncomputable def m33 : Nat := certificateQuadGeo5R04NegYMask33
private noncomputable def m34 : Nat := certificateQuadGeo5R04NegYMask34
private noncomputable def m35 : Nat := certificateQuadGeo5R04NegYMask35
private noncomputable def m36 : Nat := certificateQuadGeo5R04NegYMask36
private noncomputable def m37 : Nat := certificateQuadGeo5R04NegYMask37
private noncomputable def m38 : Nat := certificateQuadGeo5R04NegYMask38
private noncomputable def m39 : Nat := certificateQuadGeo5R04NegYMask39
private noncomputable def m40 : Nat := certificateQuadGeo5R04NegYMask40
private noncomputable def m41 : Nat := certificateQuadGeo5R04NegYMask41
private noncomputable def m42 : Nat := certificateQuadGeo5R04NegYMask42
private noncomputable def m43 : Nat := certificateQuadGeo5R04NegYMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo5R04NegYMask44
private noncomputable def m44 : Nat := certificateQuadGeo5R04NegYMask45
private noncomputable def m45 : Nat := certificateQuadGeo5R04NegYMask46
private noncomputable def m46 : Nat := certificateQuadGeo5R04NegYMask47
private noncomputable def m47 : Nat := certificateQuadGeo5R04NegYMask48
private noncomputable def m48 : Nat := certificateQuadGeo5R04NegYMask49
private noncomputable def m49 : Nat := certificateQuadGeo5R04NegYMask50
private noncomputable def m50 : Nat := certificateQuadGeo5R04NegYMask51
private noncomputable def m51 : Nat := certificateQuadGeo5R04NegYMask52
private noncomputable def m52 : Nat := certificateQuadGeo5R04NegYMask53
private noncomputable def m53 : Nat := certificateQuadGeo5R04NegYMask54
private noncomputable def m54 : Nat := certificateQuadGeo5R04NegYMask55
private noncomputable def m55 : Nat := certificateQuadGeo5R04NegYMask56
private noncomputable def m56 : Nat := certificateQuadGeo5R04NegYMask57
private noncomputable def m57 : Nat := (sunMask% ["g2880/"])
private noncomputable def m58 : Nat := certificateQuadGeo5R04NegYMask58
private noncomputable def m59 : Nat := certificateQuadGeo5R04NegYMask59
private noncomputable def m60 : Nat := certificateQuadGeo5R04NegYMask60
private noncomputable def m61 : Nat := certificateQuadGeo5R04NegYMask61
private noncomputable def m62 : Nat := certificateQuadGeo5R04NegYMask62
private noncomputable def m63 : Nat := certificateQuadGeo5R04NegYMask63
private noncomputable def m64 : Nat := certificateQuadGeo5R04NegYMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo5R04NegYMask65
private noncomputable def m65 : Nat := certificateQuadGeo5R04NegYMask66
private noncomputable def m66 : Nat := certificateQuadGeo5R04NegYMask67
private noncomputable def m67 : Nat := certificateQuadGeo5R04NegYMask68
private noncomputable def m68 : Nat := certificateQuadGeo5R04NegYMask69
private noncomputable def m69 : Nat := certificateQuadGeo5R04NegYMask70
private noncomputable def m70 : Nat := certificateQuadGeo5R04NegYMask71
private noncomputable def m71 : Nat := certificateQuadGeo5R04NegYMask72
private noncomputable def m72 : Nat := certificateQuadGeo5R04NegYMask73
private noncomputable def m73 : Nat := certificateQuadGeo5R04NegYMask74
private noncomputable def m74 : Nat := certificateQuadGeo5R04NegYMask75
private noncomputable def m75 : Nat := certificateQuadGeo5R04NegYMask76
private noncomputable def m76 : Nat := certificateQuadGeo5R04NegYMask77
private noncomputable def m77 : Nat := certificateQuadGeo5R04NegYMask78
private noncomputable def m78 : Nat := certificateQuadGeo5R04NegYMask79
private noncomputable def m79 : Nat := certificateQuadGeo5R04NegYMask80
private noncomputable def m80 : Nat := certificateQuadGeo5R04NegYMask81
private noncomputable def m81 : Nat := certificateQuadGeo5R04NegYMask82
private noncomputable def m82 : Nat := certificateQuadGeo5R04NegYMask83
private noncomputable def m83 : Nat := certificateQuadGeo5R04NegYMask84
private noncomputable def m84 : Nat := certificateQuadGeo5R04NegYMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 7291, 23949, 35368, 43512, 70605, 53775, 45759, 47269, 7356, 128, 26179, 53779, 100453,
    7599, 18527, 107669, 85776, 64158, 192590, 18791, 64127, 18850, 180219, 181486, 78362, 64165,
    7601, 7569, 24114, 92546, 299, 35429, 31154, 96092, 54593, 150370, 134423, 19038, 100583,
    24656, 154571, 106211, 47931, 119927, 36167, 54338, 68930, 28042, 19534, 106317, 79194,
    140103, 161268, 225537, 215712, 246109, 69010, 131393, 180296, 77060, 68959, 54298, 192649,
    92496, 54585, 1350, 33581, 47078, 92611, 109120, 48305, 19080, 113673, 19306, 34081, 131520,
    93795, 88842, 54543, 8775, 198438, 92468, 19705, 27850, 183892, 77135, 183277, 231441, 27352,
    36416, 100739, 183928, 220009, 44110, 119851, 41370, 31567, 31535, 740, 169080, 192609, 1961,
    106206, 26297, 214884, 183342, 142148, 77084, 267212, 145067, 65593, 112019, 242439, 56255,
    43243, 26605, 173099, 254210, 222005, 200381, 80301, 184039, 140483, 211551, 36559, 177254,
    204661, 101211, 74732, 69751, 163816, 89082, 109689, 44230, 48791, 198254, 92579, 21505,
    248018, 114059, 166200, 44243, 249149, 56785, 21609, 120653, 114310, 96337, 111403, 49538,
    161668, 12243, 84855, 122670, 96817, 4082, 183259, 37843, 20868, 248930, 75361, 89649, 66874,
    259671, 76290, 206545, 65527, 86020, 85869, 10706, 133126, 3106, 184249, 171508, 20441, 83969,
    206584, 49871, 21396, 163832, 80630, 206524, 101638, 56855, 206799, 99814, 189875, 102103,
    204567, 57840, 56339, 65817, 203845, 127613, 102164, 193677, 69892, 49561, 65931, 80051,
    195645, 168393, 190838, 122156, 12339, 87239, 58678, 267282, 114798, 58691, 72567, 57040,
    34686, 42652, 65970, 4218, 26882, 99170, 121056, 34775, 107085, 95987, 21267, 55890, 45939,
    19914, 69698, 106595, 65569, 86060, 11918, 222420, 21597, 127772, 209925, 169436, 206882,
    80452, 161718, 2681, 122308, 200855, 176931, 176950, 10382, 169866, 24850, 114474, 195657,
    31745, 95280, 220434, 34744, 225378, 145547, 215208, 145552, 102615, 57585, 21159, 140384,
    128670, 231597, 136317, 58559, 212541, 189504, 2438, 2596, 80473, 92774, 75355, 89533, 3814,
    140867, 181330, 12879, 197730, 67262, 261076, 243260, 285997, 240267, 280960, 242099, 268673,
    242454, 191075, 192868, 171570, 99923, 235718, 196009, 257414, 201315, 44885, 75511, 229545,
    59331, 250309, 217034, 274696, 215709, 210951, 149840, 72944, 99472, 72968, 73885, 123288,
    288009, 195107, 75630, 285357, 238954, 168688, 157859, 178173, 60058, 207749, 146638, 81400,
    242196, 22675, 249002, 259906, 194815, 198535, 112401, 285238, 234171, 233508, 268593, 173010,
    118668, 244933, 244952, 160764, 288028, 150587, 269502, 185477, 121194, 86813, 167113, 103362,
    180806, 5474, 205523, 285394, 261445, 263345, 244981, 192984, 192998, 281915, 255559, 266973,
    208007, 282286, 103471, 60723, 5635, 126163, 171733, 208028, 246516, 215997, 247921, 171779,
    276683, 232783, 236282, 258631, 267010, 121643, 103989, 15627, 194574, 75873, 237619, 162659,
    215398, 15889, 73264, 249952, 124556, 167264, 281600, 235232, 197956, 252813, 234555, 191994,
    232234, 16068, 238353, 264727, 158732, 208716, 165812, 45172, 196806, 147770, 82604, 233094,
    134316, 112685, 196834, 244224, 288038, 182099, 288055, 232293, 288078, 276293, 280095,
    147985, 143742, 284543, 82894, 47211, 42153, 243122, 247331, 118960, 62514, 204359, 186816,
    282679, 105245, 156568, 265998, 107440, 267881, 91529, 277795, 251852, 17119, 230674, 241924,
    199212, 62824, 166002, 203193, 264817, 179519, 278565, 33490]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [273513, 256952, 62955, 205321, 253595, 63015, 95699, 40535, 267158, 230752, 144799, 165123,
    197178, 267721, 286335, 253665, 182805, 139203, 282731, 105377, 98246, 261860, 248840, 253694,
    270906, 187162, 179749, 98388, 107611, 76125, 266111, 53538, 41008, 41024, 259645, 181174,
    188207, 288088, 35335, 284294, 144045, 268549, 193203, 63740, 273395, 205906, 256976]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [32757, 55, 47244, 18393, 26150, 78691, 41300, 23924, 24102, 108083, 85647, 29707, 45676, 26161,
    7413, 64032, 100497, 193379, 30300, 29647, 180240, 84614, 193254, 8258, 83710, 327, 106063,
    118309, 197451, 35943, 54227, 105921, 36103, 47422, 43586, 68917, 242717, 139957, 88039,
    24093, 154496, 610, 7431, 31351, 126866, 8579, 107726, 24527, 1130, 71796, 88376, 46846,
    69132, 64445, 183678, 26347, 69205, 36359, 45496, 212329, 108170, 24480, 189157, 36302, 19854,
    29777, 29844, 132934, 70768, 273420, 31625, 3174, 77434, 181109, 100800, 194390, 20302, 54613,
    92521, 45544, 204611, 21438, 32908, 194284, 3286, 31597, 120565, 64214, 1000, 8126, 33940,
    77034, 96151, 32853, 88090, 41627, 47729, 65466, 176658, 163785, 128139, 114216, 260704, 9660,
    36989, 131930, 65662, 101509, 168963, 183346, 94825, 171982, 102764, 28494, 149476, 129179,
    79978, 172883, 229794, 134586, 44664, 94185, 135591, 11766, 98872, 71143, 54402, 70975, 69272,
    87345, 200200, 33530, 183758, 98778, 55084, 131845, 41649, 211022, 216112, 55454, 240215,
    242310, 19903, 94760, 3245, 2352, 88948, 101558, 194047, 219457, 183020, 10911, 69854, 56266,
    151998, 125933, 216145, 50097, 258682, 56867, 102122, 12156, 86242, 28618, 11263, 118457,
    212014, 132870, 161688, 93977, 11362, 164412, 57060, 231474, 128556, 72630, 188842, 194954,
    3766, 101884, 102950, 46160, 108382, 222113, 33363, 211633, 77805, 210067, 277207, 97162,
    285673, 212967, 137688, 172213, 201881, 272212, 202409, 52205, 61646, 104240, 30141, 275729,
    214665, 274907, 257794, 179095, 78279, 16443, 158875, 230451, 202913, 209151, 270812, 121411,
    243840, 62569, 268534, 148245, 221723, 203222, 83194, 225206, 197137, 288096, 246289, 285534,
    281270, 285708, 139697]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [76152, 18330, 63854, 83670, 18346, 76835, 106, 183779, 65685, 64063, 30305, 30343, 53970,
    65029, 18747, 181449, 366, 233209, 64078, 43124, 26446, 131804, 47894, 33603, 109010, 49185,
    112887, 89170, 206637, 96702, 44313, 133862, 94979, 97133, 248663, 203289]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [76152, 8, 18346, 70614, 30343, 76835, 27187, 106, 7534, 194, 35998, 100864, 64649, 8597,
    221985, 98749, 94979, 168669, 175464, 281707, 269628]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [76152, 8, 18346, 23866, 82, 27187, 70614, 63854, 106, 18747, 233209, 64078, 76835, 161961,
    133862, 94979, 281707]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [76152, 18330, 63854, 70614, 83670, 23866, 278, 18683, 76835, 100955, 233209, 53970, 54458,
    94979, 18747, 74712, 64078, 133214, 77111, 131804, 33603, 109010, 144997, 114231, 89170,
    206637, 14352]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8, 32757, 203630, 18393, 18346, 47244, 106, 108083, 47347, 24028, 85647, 193379, 27187, 18614,
    64032, 54380, 105946, 30300, 54227, 30368, 23924, 35943, 68917, 29647, 24093, 64070, 64303,
    35998, 610, 242717, 194, 71578, 54402, 27730, 210841, 71143, 87345, 76217, 29844, 8494,
    132934, 24527, 189863, 69272, 74696, 92521, 327, 1130, 106559, 8757, 126699, 156692, 56123,
    195794, 9660, 77434, 180416, 24398, 33940, 111649, 100800, 47974, 96151, 32853, 88090, 189157,
    161424, 73664, 1646, 129088, 183983, 163785, 21438, 260704, 142577, 36989, 151998, 274513,
    200952, 79978, 212201, 90176, 89761, 136292, 99271, 120565, 1000, 100864, 8126, 25062, 88376,
    41394, 41627, 55062, 9041, 98749, 248013, 161961, 88476, 56536, 140145, 2352, 209886, 101509,
    73801, 30014, 10962, 150501, 102764, 50097, 149476, 199596, 149284, 206293, 129025, 3286,
    254640, 66606, 28618, 98991, 169836, 169664, 37777, 25334, 11362, 66815, 57060, 132003,
    188842, 109781, 114492, 57272, 94185, 101884, 46160, 57520, 211633, 97162, 177822, 133377,
    177840, 4883, 38500, 285673, 281707, 269628, 172213, 201881, 204034, 285043, 202409, 126294,
    202473, 234440, 15906, 30141, 214665, 246388, 78279, 16443, 259336, 230451, 232457, 174373,
    256849, 52840]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [70614, 78691, 24102, 8258, 7534, 252656, 26161, 113467, 100497, 18817, 8380, 118309, 69132,
    36947, 8597, 1087, 48370, 100996, 19854, 19100, 120805, 142512, 144969, 3174, 149704, 45442,
    47463, 183678, 45496, 46846, 94706, 221985, 47729, 129358, 192659, 94760, 176999, 3245,
    144437, 114216, 10841, 127595, 49485, 129179, 89939, 86242, 72630, 102950, 108382, 194797,
    13151, 31597, 175464, 201752, 104240, 245245, 179095, 208893, 143781, 209151]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [18468, 23969, 203649, 126681, 7534, 113467, 106062, 30310, 18817, 206310, 1235, 131461, 197500,
    351, 64906, 181064, 113681, 29731, 1087, 48370, 100996, 29777, 78998, 120805, 176999, 144969,
    1893, 45988, 90137, 37379, 24969, 48219, 46846, 94706, 19100, 129358, 94760, 184072, 114208,
    10841, 127595, 49485, 129179, 198471, 56942, 95228, 150781, 72630, 182592, 2853, 149704,
    232929, 13151, 225418, 234317, 202525, 119317, 279124, 260896, 245245, 179095, 239404, 208893,
    7227]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [70614, 78691, 23866, 82, 24102, 95964, 7534, 206312, 252656, 30310, 134864, 106062, 29777,
    36947, 43635, 113681, 19100, 78998, 120805, 79438, 3245, 114208, 1893, 109879, 206461, 31209,
    10841, 220489, 77389, 66532, 152295, 86242, 56942, 149704, 50911, 13151, 225418, 147306,
    288126, 202525, 6289, 279124, 245245, 208893]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [55, 70614, 78691, 23866, 24102, 82, 8258, 113467, 100497, 47442, 64445, 118309, 29777, 69132,
    8380, 3174, 26161, 43635, 74712, 113681, 45496, 206461, 19854, 47729, 31209, 120805, 176658,
    3245, 129179, 86242, 72630, 190314, 108382, 11766, 13151, 61646, 104240, 179095, 209151,
    121411, 283887]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [8, 32757, 21, 203630, 55, 7296, 23866, 108083, 24102, 82, 27187, 64303, 193379, 24028, 47347,
    30310, 23924, 18614, 443, 36066, 36103, 29647, 24093, 64070, 203739, 24527, 135170, 190257,
    27730, 154504, 29777, 19338, 29844, 43635, 210841, 206461, 70861, 27409, 8160, 41394, 96151,
    106559, 211512, 113681, 31209, 79438, 79286, 77149, 24398, 190240, 214303, 77035, 42518,
    88476, 183979, 3245, 182320, 1893, 12284, 102441, 85032, 98872, 99271, 31179, 112148, 131804,
    32853, 9041, 161476, 165268, 240213, 209985, 21438, 209886, 9674, 142577, 36989, 152027,
    12156, 86242, 44439, 89422, 90022, 37777, 198757, 184405, 164402, 45894, 2901, 77410, 11766,
    288135, 129759, 285673, 281707, 262357, 115644, 230864, 97884, 234470, 214665, 6289, 16443,
    46739, 265925, 71451, 121410, 283887]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [18393, 85647, 47244, 118309, 54227, 183703, 64445, 125767, 100497, 183678, 26161, 35475,
    120565, 30300, 242717, 47729, 781, 74712, 19854, 163785, 260704, 77434, 88376, 55084, 98749,
    9382, 3174, 156688, 204611, 9660, 254640, 57060, 2888, 194954, 44664, 94185, 101884, 46160,
    108382, 50541, 33371, 211633, 137688, 61646, 104240, 30141, 257794, 162907, 158875, 209151]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [18393, 85647, 47244, 54227, 105946, 194, 120565, 30296, 242717, 8494, 126699, 189863, 1976,
    163785, 279525, 260704, 9660, 92789, 77434, 181282, 8126, 203769, 98749, 156692, 204611,
    121994, 254640, 66606, 28618, 2888, 194954, 46160, 90380, 13151, 177822, 133377, 256530,
    172213, 30141, 288126, 257798]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [181048, 70650, 47433, 235, 78779, 63935, 26161, 36037, 35475, 64185, 73582, 64214, 46524, 781,
    120564, 71128, 1130, 1976, 214316, 203769, 88855, 211386, 259815, 19854, 8394, 161383, 216174,
    92789, 133792, 74712, 30296, 69600, 181282, 101059, 8126, 150746, 181115, 8219, 19293, 36371,
    211526, 9900, 98749, 279525, 121994, 9660, 44413, 28618, 42564, 161829, 37869, 2888, 87731,
    209970, 50541, 84704, 33371, 13506, 16043, 270171, 257798, 261706]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [76152, 47244, 26161, 63854, 73582, 233207, 8126, 181115, 242717, 36371, 259815, 46524, 55084,
    9900, 87731, 133862, 13549, 250337, 137596]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [76152, 21, 35384, 7331, 63854, 18393, 47244, 55, 7296, 23866, 83670, 45676, 24028, 82, 83710,
    278, 30300, 24102, 47418, 233207, 125767, 100497, 118309, 242717, 35475, 154496, 27673, 26161,
    29777, 119917, 8579, 992, 8168, 199546, 19230, 108170, 69058, 46927, 26347, 24969, 189182,
    204551, 74712, 27409, 78828, 183678, 71796, 33530, 190257, 131804, 801, 192825, 49180, 133214,
    74395, 34135, 190240, 183758, 8219, 20302, 74438, 98778, 41649, 240731, 88948, 96200, 194047,
    197557, 65936, 161876, 232921, 94185, 135591, 102950, 94979, 64214, 181642, 181109, 100800,
    33603, 109010, 131845, 211022, 36496, 240213, 192659, 19903, 36615, 76246, 142768, 171494,
    36892, 106586, 77335, 177402, 235162, 25140, 1735, 55586, 144997, 243212, 142611, 101558,
    106737, 3286, 86242, 189953, 57982, 269851, 33318, 197657, 238564, 72484, 106885, 231047,
    11362, 164412, 93055, 93100, 31735, 233361, 257199, 11766, 222113, 84704, 211633, 133862,
    98872, 281707, 137596, 262357, 137688, 278873, 187795, 111744, 248440, 146998, 130602, 193548,
    197137, 288159, 264364, 236775, 268052, 98581, 264537]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [18330, 32757, 26150, 41300, 85647, 36103, 76835, 203804, 87331, 64013, 84612, 18683, 42347,
    64032, 18747, 24527, 72093, 45496, 215962, 168963, 12728, 122599, 281270, 46462]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [32757, 41300, 23924, 520, 64032, 64303, 85647, 64070, 29647, 85489, 193379, 36103, 327, 84614,
    45496, 113195, 273420, 206652, 24527, 77434, 36302, 35501, 65470, 161961, 199062, 168963,
    210657, 96420, 99271, 59034, 288096, 281270, 163425]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [41300, 23924, 180197, 87331, 30310, 64303, 193379, 36037, 31256, 29647, 36103, 131509, 230980,
    85489, 404, 139902, 26415, 73618, 29688, 18683, 69115, 54458, 24065, 131577, 35576, 36302,
    223401, 65470, 113171, 219485, 66531, 44413, 96420, 194073, 195728, 85032, 99271, 185775,
    119539, 92375]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26150, 180197, 107636, 87331, 36037, 131509, 31256, 64013, 139732, 404, 230980, 174864, 18683,
    8594, 131577, 87199, 139902, 69115, 9030, 223401, 210657, 188219, 84612, 18600, 77445, 72093,
    76773, 113171, 219485, 44413, 106838, 134252, 96420, 122599, 119547, 225135, 62987]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [32757, 8, 203630, 43512, 128, 156, 63869, 78682, 108083, 134864, 30310, 69044, 47347, 18614,
    83725, 193379, 64303, 27409, 210841, 78828, 33865, 18778, 18724, 43123, 206312, 68917, 106062,
    64165, 299, 29647, 35998, 203739, 36103, 176294, 443, 131469, 76836, 36167, 47433, 18480, 266,
    94304, 231211, 222105, 225957, 225537, 70740, 26491, 113681, 180373, 19617, 78998, 8511,
    211512, 29777, 24436, 69137, 200305, 183277, 168947, 205387, 8525, 77074, 106317, 176415,
    24969, 19388, 24398, 131427, 150746, 33300, 70732, 1130, 32918, 41394, 68930, 92666, 109879,
    31179, 76804, 96151, 113195, 47904, 215466, 77035, 140103, 88090, 41627, 215741, 71578, 54585,
    32853, 65429, 190576, 2409, 65632, 21438, 9660, 69192, 189863, 1235, 180416, 48219, 71715,
    98749, 65595, 79438, 161973, 101384, 255678, 26654, 1893, 181282, 21186, 34045, 27529, 135227,
    1350, 27850, 145596, 9041, 96114, 55372, 20362, 161499, 88476, 56536, 135485, 101211, 118438,
    144969, 34469, 74732, 9674, 142591, 101970, 101505, 128773, 100864, 181642, 100926, 24224,
    100978, 47043, 44019, 161383, 211220, 155498, 131659, 176659, 260813, 36496, 114009, 176799,
    119754, 204611, 176843, 56775, 56785, 190611, 10962, 109041, 101673, 199596, 84062, 274513,
    28519, 25310, 77389, 92774, 49595, 93938, 232974, 215031, 184543, 4146, 112301, 136539, 44641,
    195728, 145825, 2888, 89609, 119415, 10450, 163945, 177315, 102484, 206071, 149317, 110148,
    218309, 95301, 94965, 80573, 144523, 127310, 90380, 145529, 223565, 101898, 222113, 58532,
    28452, 92825, 107844, 220489, 188817, 87692, 21576, 121716, 56863, 215500, 21620, 110041,
    197632, 74516, 96334, 49524, 66686, 65909, 98991, 106869, 161649, 93930, 102831, 225404,
    152321, 114597, 258995, 177434, 25334, 183259, 95195, 140266, 187539, 37843, 198757, 80516,
    72567, 37869, 150781, 176931, 41496, 162088, 3692, 131702, 2853, 109781, 122354, 90176,
    195657, 93131, 132017, 95280, 142903, 119199, 273632, 273631, 144357, 35680, 149302, 12551,
    12580, 209957, 200986, 28861, 94945, 154689, 121056, 90353, 58785, 72769, 134604, 25617,
    37534, 34757, 122572, 184579, 132032, 57520, 232929, 3874, 93866, 71116, 209970, 93182,
    145552, 126110, 102615, 67161, 21175, 99271, 102664, 11841, 80716, 151135, 269508, 260122,
    114900, 252696, 273140, 240965, 212764, 274212, 286853, 285997, 191008, 288172, 157313,
    288191, 177727, 137048, 44948, 214807, 137106, 157441, 170494, 171613, 4738, 177822, 150277,
    218944, 97466, 45569, 227327, 72968, 157541, 173686, 284994, 177939, 168300, 46242, 157672,
    152597, 137386, 152617, 287332, 210126, 254478, 222612, 152681, 81094, 59851, 261379, 196294,
    277926, 132184, 281707, 155730, 152707, 170684, 256515, 215223, 91277, 178123, 155785, 146520,
    84933, 162537, 88510, 146638, 178199, 147306, 204034, 239947, 82148, 237636, 82232, 202473,
    15906, 61641, 124556, 30141, 288126, 202508, 283859, 202525, 128393, 126804, 234497, 232853,
    141340, 132477, 6509, 246388, 138322, 138367, 288207, 131057, 126596, 272482, 117042, 16443,
    180967, 256819, 220153, 104822, 224906, 73373, 158938, 62254, 221600, 257924, 232443, 288216,
    211176, 209063, 138857, 186731, 228174, 195366, 264460, 284401, 68360]
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [41, 18395, 53775, 18346, 32773, 7291, 47269, 24028, 23969, 27191, 35368, 70605, 23924, 7534,
    18527, 64158, 7599, 190388, 18817, 24114, 63933, 105946, 31154, 30300, 54227, 126681, 64070,
    113530, 54973, 24093, 181415, 131393, 251092, 54380, 610, 252656, 476, 77135, 120805, 134774,
    242240, 47617, 88729, 92546, 76217, 126699, 180399, 183342, 327, 43635, 119927, 19338, 8494,
    156688, 71143, 44110, 74696, 192649, 56123, 77149, 27352, 106512, 87345, 68959, 183758, 1048,
    74972, 100996, 216764, 200005, 163785, 48631, 36989, 89897, 177289, 200952, 212201, 129063,
    46160, 25062, 47976, 48364, 25081, 19080, 19306, 89039, 78385, 173099, 1646, 184039, 56569,
    121994, 127595, 190594, 184316, 10936, 152255, 75165, 77527, 21597, 96702, 94354, 50097,
    127772, 149478, 199553, 49485, 114310, 206293, 129025, 66532, 152295, 66606, 203853, 28618,
    2587, 56942, 89313, 169836, 169666, 193696, 161718, 72616, 34686, 66815, 90137, 220141,
    102373, 58221, 37379, 257131, 75361, 57272, 215674, 151839, 12754, 136317, 248109, 197730,
    223650, 288135, 177840, 99450, 129867, 100043, 285043, 259945, 164061, 247373, 52220, 116835,
    279124, 232268, 245245, 112685, 78279, 110522, 70412, 278521, 111858]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [47244, 18468, 18850, 29707, 35943, 64040, 35429, 1087, 195794, 203649, 53887, 78362, 161268,
    134423, 8757, 95964, 85633, 29731, 120565, 7664, 64906, 47931, 8742, 8220, 106559, 29844,
    176999, 198471, 7601, 7569, 54402, 111649, 73588, 36410, 79194, 180296, 31535, 184072, 260704,
    163816, 151998, 99822, 149284, 11094, 96817, 188842, 149704, 66851, 94185, 34744, 89761,
    136292, 195874, 280960, 133377, 234313, 15627, 249952, 260896, 208893, 7227]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [107637, 68815, 18468, 18850, 43549, 35943, 64040, 74043, 1087, 131634, 8993, 203649, 70650,
    8220, 180296, 8757, 29844, 71521, 85633, 85551, 7664, 8742, 19649, 198471, 7568, 64906, 54402,
    8126, 111649, 100795, 36410, 24589, 181509, 55053, 159893, 279525, 184072, 209886, 260706,
    50062, 151998, 11094, 166464, 66851, 94185, 42935, 50881, 2982, 196132, 157597, 59904, 15946,
    124845, 186498]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [21, 107637, 235, 82, 18468, 43549, 74043, 8993, 19649, 70650, 23866, 78779, 85633, 120564,
    8742, 111945, 46524, 30333, 93164, 53887, 85551, 100795, 36410, 8220, 106559, 144318, 279525,
    135792, 184072, 20229, 129759, 149854, 196132, 262163, 157597, 208760, 6965]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21, 47244, 35429, 35943, 82, 85647, 70650, 105900, 29844, 64032, 18850, 78779, 195794, 23866,
    120565, 1976, 47931, 19705, 180296, 77434, 28042, 54402, 8126, 111649, 8220, 79194, 106559,
    31535, 279525, 260704, 163816, 37337, 66851, 34744, 89761, 50911, 157597, 6289, 208760,
    208893]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 18344, 32773, 68815, 203647, 68791, 128602, 107637, 23969, 35454, 27187, 64158, 23924,
    43549, 139754, 7409, 189696, 85633, 78779, 190388, 24003, 41257, 18817, 27218, 53946, 488,
    150363, 181509, 278, 70650, 54227, 105946, 18530, 64070, 74043, 188238, 24155, 88020, 351,
    30296, 131393, 251092, 169402, 54380, 150370, 7568, 36410, 8220, 121905, 175446, 135792,
    134774, 88729, 200200, 69648, 8993, 19649, 156688, 181064, 54567, 126699, 180399, 120805,
    128881, 184011, 182519, 327, 41610, 151733, 26451, 1222, 74892, 8742, 183758, 48258, 100795,
    198867, 88857, 1048, 8885, 74972, 19298, 205760, 8494, 55053, 44350, 55437, 76290, 71021,
    163785, 31844, 127595, 206293, 89422, 56974, 119396, 243192, 93164, 33557, 25054, 24624,
    88888, 107738, 223111, 48364, 1494, 75295, 159893, 79604, 94155, 168551, 211580, 184041,
    256389, 121994, 49322, 109988, 184316, 10936, 79917, 84830, 21597, 94354, 149478, 89897,
    114310, 132660, 66532, 189546, 203853, 166464, 20822, 122300, 193696, 161718, 95249, 10382,
    12412, 145421, 42614, 170029, 90137, 122698, 37379, 177179, 47115, 24872, 129063, 219405,
    172852, 151839, 76622, 3871, 177247, 20229, 75404, 2982, 58576, 177524, 157146, 288234,
    229934, 177840, 196132, 235929, 137213, 47126, 184987, 28977, 262163, 157597, 250454, 268734,
    270309, 250483, 120281, 259945, 164061, 52220, 82409, 238353, 232578, 208760, 6736, 217676,
    78279, 110520, 70412, 278521, 124845, 192087]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [18395, 70605, 18468, 7534, 64040, 53775, 18850, 192590, 64190, 181415, 35943, 76217, 77135,
    24093, 181486, 31154, 1087, 131634, 610, 71521, 64906, 29844, 198471, 92546, 47990, 111649,
    106187, 64979, 214390, 190594, 75165, 50097, 66606, 34686, 66815, 220141, 212201, 42657,
    136083, 102398, 186112, 52195]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21, 18395, 18468, 7534, 64040, 64232, 64190, 18850, 43755, 53775, 18806, 134467, 35939, 131634,
    610, 71521, 1087, 8168, 64906, 8442, 64979, 194965, 131921, 102398, 182603, 77774, 166785,
    59501, 277382]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 70605, 218, 68892, 73531, 18523, 64190, 43755, 18850, 109450, 198981, 82, 235, 18806,
    79031, 105905, 24204, 214280, 131921, 212311, 131788, 69614, 77149, 8168, 20257, 128059,
    76819, 46524, 131590, 94778, 194965, 182603, 58815, 50903, 207305, 277382]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 18395, 70605, 18468, 7534, 18527, 113530, 53775, 23866, 235, 24093, 82, 18806, 105905,
    8168, 46524, 92546, 69614, 77149, 106559, 210981, 131590, 34686, 66815, 220141, 102398,
    182603, 58815, 129759, 4796]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [21, 107637, 27187, 32773, 23969, 35454, 203647, 23866, 68791, 7356, 82, 70605, 7409, 235,
    43549, 18523, 43618, 7511, 189696, 78779, 24093, 74043, 24132, 27334, 18530, 30296, 53887,
    278, 198981, 18806, 128703, 204516, 105946, 139934, 73582, 88888, 181115, 126699, 105905,
    70650, 24204, 70816, 134973, 46524, 180399, 183342, 134774, 69648, 111945, 31603, 8993, 43635,
    142350, 74172, 8494, 64498, 156688, 327, 1060, 131788, 8168, 74892, 200200, 223111, 142148,
    106559, 169402, 127179, 238620, 184191, 182320, 223148, 154496, 69614, 77149, 85817, 54567,
    112148, 88857, 8220, 64627, 184011, 165240, 155343, 211422, 168551, 211580, 31844, 56974,
    20822, 129063, 212356, 43283, 151839, 93164, 257198, 204433, 57628, 33557, 181064, 68959,
    198867, 192648, 48364, 154585, 55053, 132585, 159893, 77184, 79604, 194965, 1611, 30881,
    183983, 256389, 121994, 140637, 200754, 212623, 86087, 44469, 114407, 190290, 207012, 172122,
    156978, 122300, 93826, 161829, 69918, 42681, 182603, 233659, 66889, 44678, 36786, 44727,
    37899, 140838, 161942, 58815, 240828, 50903, 119790, 177247, 58527, 59258, 207305, 229345,
    254422, 4796, 238797, 217080, 133040, 262163, 157597, 250454, 123326, 288240, 22525, 67451,
    288266, 129867, 268734, 271056, 277382, 214521, 284334, 206151, 164999, 116828, 82409, 232578,
    241773, 205569, 217676, 110522, 278521, 40313, 35786, 167604]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [41, 18344, 128602, 41257, 24003, 64070, 23924, 24155, 68815, 29958, 205933, 222131, 43755,
    121905, 200327, 64158, 351, 8742, 89422, 190388, 88729, 92546, 24527, 41610, 100795, 45699,
    175446, 131590, 128881, 44350, 36989, 243192, 244756, 90137, 220141, 37379, 102441, 133792,
    172969, 177840, 149854, 272090, 266807, 192087]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [18344, 128602, 190403, 218, 41257, 68892, 73531, 24155, 24003, 144247, 109450, 190388, 109862,
    8742, 43755, 121905, 79103, 19649, 351, 20257, 100795, 89422, 166151, 64232, 41610, 128059,
    76819, 111658, 175446, 131590, 219503, 44350, 254450, 243192, 41510, 244756, 90137, 102441,
    203869, 66030, 121739, 22085, 80680, 20229, 172969, 6313, 124845, 286261]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [210820, 190401, 53814, 218, 41257, 68892, 78738, 26267, 88340, 108071, 31440, 19854, 29958,
    109450, 43706, 205933, 111221, 144247, 190388, 1020, 43755, 139858, 128059, 8742, 79103,
    24527, 64232, 48107, 88571, 109862, 76819, 111658, 194019, 175446, 200327, 131590, 211837,
    219503, 254450, 73705, 162072, 243192, 41510, 244756, 190314, 121739, 133792, 166151, 80680,
    122714, 20229, 282815, 191163, 13567, 149854, 266825, 84249, 6313, 231125, 286261, 213771]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [27158, 23924, 134343, 210820, 190401, 218, 26267, 43682, 222131, 78738, 43706, 205933, 19854,
    29958, 8207, 1020, 200327, 131590, 161476, 24527, 43846, 88571, 76819, 111658, 194019, 47747,
    219503, 161961, 109175, 36989, 74458, 244756, 190314, 140043, 180491, 121739, 133792, 3816,
    43318, 266825, 285357, 6313, 247661, 205083, 16599, 144748, 276311, 286261, 213771]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 7291, 27187, 23866, 47269, 24028, 24102, 23924, 7356, 70605, 235, 82, 64158, 18527, 24093,
    7511, 43618, 78779, 24114, 27334, 30296, 278, 161289, 70650, 222131, 111230, 27730, 105905,
    70816, 92546, 120564, 111945, 206461, 210981, 43635, 127179, 31209, 183342, 71128, 1976, 8207,
    27431, 74696, 211386, 24527, 88855, 46524, 247999, 156688, 182320, 209985, 139763, 1961,
    106215, 151733, 26546, 190240, 119927, 112148, 106559, 214280, 37614, 77149, 27352, 200200,
    47931, 214303, 203769, 100814, 55053, 211422, 279525, 121994, 49944, 89422, 20822, 75361,
    212356, 43283, 133792, 57585, 106512, 26451, 87345, 68959, 168547, 240213, 183979, 36989,
    190645, 203845, 12198, 2596, 169836, 188650, 42564, 37777, 4082, 122156, 93826, 44589, 161829,
    184405, 34686, 198770, 257131, 102441, 96974, 231565, 96986, 180491, 70082, 140838, 22056,
    87731, 34393, 240828, 12754, 50911, 189564, 13506, 168935, 254882, 196115, 254422, 129759,
    97478, 262163, 157597, 275543, 59684, 123326, 84236, 129867, 4982, 130005, 285357, 75638,
    115644, 137710, 269898, 234470, 245210, 288277, 116828, 288288, 6289, 193324, 238353, 264727,
    241773, 124684, 104494, 32396, 110522, 158874, 236522, 138711, 47211, 243122]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 53775, 23969, 35368, 105946, 181415, 54593, 54227, 126699, 46510, 63933, 28042, 36064, 476,
    180399, 64070, 242717, 19338, 31535, 7599, 327, 88729, 31154, 26347, 8160, 71143, 69272,
    192649, 144111, 8494, 42518, 242439, 195794, 351, 69614, 44110, 25062, 92496, 142148, 200005,
    48631, 152295, 66606, 28618, 2587, 56942, 169666, 96817, 58691, 169866, 31745, 4218, 194954,
    92789, 46160, 151839, 34744, 34775, 13151, 136317, 177840, 100043, 235232, 82629, 257311,
    112685, 276293, 278521, 233321, 213715, 62514]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 53775, 27158, 32773, 23969, 107637, 35368, 35400, 43549, 33508, 205933, 181415, 53887,
    190388, 74043, 126699, 105946, 36064, 8993, 73582, 181115, 29958, 180399, 7599, 85551, 88729,
    351, 64070, 31154, 71143, 54567, 476, 205751, 8494, 129063, 327, 69614, 181064, 100795, 8220,
    121905, 94155, 1646, 223148, 66532, 2587, 56942, 182603, 37379, 169866, 177840, 82629, 112685,
    278521, 111858]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [23969, 27158, 63821, 68791, 107637, 32773, 210820, 35368, 43549, 190401, 33508, 205933, 64185,
    74043, 1012, 198981, 105946, 1382, 144111, 78754, 181115, 31603, 8993, 8494, 180399, 184191,
    327, 73582, 69600, 54567, 169402, 19854, 139934, 211863, 64498, 9900, 161476, 1646, 33363,
    154504, 48017, 181064, 192648, 194019, 47747, 154585, 216174, 235522, 1834, 261071, 244756,
    170029, 42681, 231497, 190314, 169866, 177190, 161942, 85032, 119790, 2948, 217056, 67451,
    285817, 6313, 205083, 278521, 35786, 286261, 167604, 213771]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [55, 27158, 63821, 210820, 26161, 35400, 35368, 7296, 43549, 18736, 142377, 181415, 64185,
    41356, 1012, 64070, 120430, 31451, 144111, 7599, 78754, 24635, 181115, 145093, 73582, 28042,
    69600, 54567, 259815, 19854, 139934, 19338, 54924, 29844, 8494, 8394, 216174, 9900, 177018,
    154504, 31461, 47747, 31535, 80301, 184039, 164300, 44413, 12327, 136125, 231497, 169866,
    177190, 92789, 169934, 85032, 34775, 2948, 33363, 110585, 288316, 82780, 288323, 62514]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [32757, 203630, 68754, 214878, 27158, 210820, 23866, 35454, 27187, 43565, 78682, 43528, 7356,
    63990, 46510, 69044, 18736, 47385, 181463, 190401, 78362, 47442, 24527, 73582, 64185, 43618,
    105905, 205933, 193379, 83725, 154504, 43635, 26267, 35429, 74043, 30296, 8131, 47686, 88313,
    128676, 8358, 100541, 24252, 111945, 255985, 93790, 176355, 54338, 121902, 204516, 54106,
    200139, 121833, 27647, 222105, 132822, 1012, 183961, 46913, 26451, 41394, 31510, 211386,
    259815, 176518, 198293, 135227, 70973, 112148, 92521, 9008, 139934, 139858, 183342, 43091,
    69600, 68959, 29759, 181115, 203769, 140103, 198981, 210996, 63977, 27529, 88855, 19854,
    46524, 210981, 200327, 8672, 1382, 78896, 101059, 109879, 19617, 48017, 1235, 190240, 192648,
    20523, 223401, 161476, 142402, 27802, 182320, 65632, 204690, 71128, 28042, 54807, 1230,
    211837, 31635, 211422, 168547, 80301, 183979, 56569, 10125, 118438, 101015, 135507, 65593,
    44390, 49944, 209884, 188604, 48737, 140218, 135907, 94818, 165449, 55797, 20660, 1494,
    199987, 161961, 195688, 190560, 135816, 164300, 28153, 114231, 37031, 56748, 173410, 176635,
    44243, 33028, 107846, 11980, 12050, 84830, 21587, 189875, 20719, 168393, 21673, 93826, 149505,
    114794, 282271, 33269, 244756, 109765, 42673, 57137, 37380, 212500, 142829, 199045, 49220,
    112209, 198460, 27993, 9810, 165281, 184316, 108583, 69433, 65733, 21527, 87692, 84798,
    112006, 111359, 92923, 216145, 206797, 145336, 77547, 84062, 168977, 165525, 12198, 190790,
    102146, 165472, 49538, 96364, 106869, 131996, 80429, 122259, 37761, 190290, 42564, 92774,
    49595, 12327, 101770, 198757, 86417, 21840, 58078, 247523, 246634, 42652, 11410, 244561,
    238655, 131702, 231497, 190314, 189296, 145825, 219404, 95280, 229836, 85022, 121739, 70082,
    140838, 22077, 133792, 35710, 80680, 58785, 89750, 156919, 89803, 33363, 189185, 88390, 76363,
    89872, 209890, 87471, 263828, 161805, 145657, 162063, 77389, 28018, 87722, 200754, 44413,
    190774, 3316, 114069, 94397, 96739, 96765, 12965, 80376, 233339, 86335, 20729, 101721, 229523,
    127925, 31688, 127814, 20943, 20953, 257131, 89609, 161876, 119415, 145746, 41522, 144357,
    20984, 149302, 195544, 43300, 75251, 70125, 84087, 145529, 215208, 204433, 240239, 269508,
    22315, 114900, 210054, 226074, 84887, 80773, 85435, 199307, 129552, 207176, 274212, 22378,
    59258, 288343, 207289, 157399, 170443, 162270, 220675, 220716, 201408, 274696, 288359, 254570,
    177750, 250337, 254921, 211276, 160173, 235929, 183465, 137218, 217056, 244398, 22445, 168300,
    185016, 73902, 59674, 59684, 207583, 271995, 288382, 22525, 288389, 143164, 285817, 129867,
    81221, 185226, 97814, 256515, 205837, 178123, 201831, 240130, 268134, 288402, 253003, 120279,
    103973, 165741, 156080, 234349, 112622, 248521, 82184, 186097, 116586, 147400, 229075, 70351,
    75873, 155203, 237636, 234411, 124481, 225508, 165019, 116877, 280035, 52366, 141375, 263114,
    257773, 116933, 16237, 252504, 186389, 283789, 237797, 224823, 268913, 270207, 190356, 288078,
    117103, 205083, 265443, 238478, 70445, 198003, 119822, 250792, 236448, 224906, 133645, 82688,
    226513, 257871, 209021, 127734, 253380, 282107, 275388, 224951, 288316, 237195, 257912, 16819,
    131262, 261706, 7096, 126662, 35786, 229128, 228174, 167604, 288323, 258659, 248634, 277862,
    182206, 256883, 260570, 105245, 234743, 171152, 203032, 264088, 288420, 171184, 242644,
    275938, 266622, 62924, 53174, 234888, 156285, 17305, 273513, 253593, 63015, 17350, 255348]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [91717, 150198, 117739, 281567, 139149, 174649, 264126, 234984, 218012, 125345, 139177, 17508,
    45382, 223179, 53467, 270547, 73450, 174688, 239579, 107499, 260657, 17608, 113296, 264892,
    203411, 209513, 205637]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [21, 7296, 24028, 23924, 26161, 63821, 7291, 108083, 82, 43549, 47347, 235, 47433, 78779, 64303,
    18480, 88039, 63935, 113312, 41314, 85489, 33865, 105900, 24008, 78754, 43123, 30310, 142121,
    27409, 203739, 43706, 26546, 8207, 96092, 142377, 113681, 77074, 164353, 106559, 41356, 27730,
    54924, 183835, 29777, 31209, 25039, 31179, 150746, 32853, 215962, 183717, 26630, 64006, 34041,
    131577, 25046, 100814, 9900, 98749, 218366, 34469, 190576, 188278, 1893, 177018, 31951, 31700,
    142903, 57231, 77149, 27352, 1166, 92666, 1976, 84965, 190257, 247999, 176659, 30885, 65247,
    119081, 1886, 36989, 9233, 66438, 9302, 89223, 206882, 182540, 50417, 232974, 44641, 89628,
    80179, 154689, 85032, 58485, 106215, 1350, 8524, 216174, 65498, 279525, 121994, 142605,
    197468, 101558, 48754, 200604, 69379, 206759, 101602, 34570, 89307, 201053, 215510, 169836,
    247396, 80452, 122146, 11282, 161829, 102348, 4170, 99766, 93109, 235549, 29910, 58333,
    136185, 177359, 56462, 22164, 107011, 22208, 80580, 240828, 164643, 2948, 59364, 166757,
    152597, 123326, 144604, 146387, 91277, 155785, 285357, 97884, 286638, 6313, 232853, 33150,
    68076, 32409, 250741, 284812, 237812, 288442, 138616, 208966, 179208, 288463, 255261, 270786,
    256847, 286261, 71451, 192194, 221770, 263636, 17218, 223063, 53193, 159334, 98059, 246246,
    192417, 288478, 266059, 151014, 189796, 250960, 148792, 92021]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [8, 35368, 128593, 64158, 156, 176255, 55, 128, 18724, 70816, 154516, 74712, 27334, 131509,
    180229, 1372, 214316, 183277, 18614, 24093, 24114, 194019, 161289, 36103, 76836, 26491, 31535,
    29647, 388, 24635, 128048, 8394, 102441, 84704, 68930, 106512, 24279, 176415, 77035, 33300,
    8511, 200305, 145596, 154585, 164383, 66531, 161607, 225404, 34686, 144495, 198770, 169866,
    177190, 10451, 177315, 273631, 145457, 12551, 96974, 180491, 223997, 269834, 219818, 258757]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [43512, 68791, 70605, 134343, 63869, 18450, 156, 7482, 24093, 128, 24204, 70816, 220166, 134774,
    94304, 18614, 18724, 27334, 194019, 76836, 94646, 54169, 8993, 29647, 68930, 131425, 77035,
    225957, 54466, 24436, 106512, 211892, 48196, 26479, 8511, 183277, 204551, 154585, 169526,
    238620, 9148, 225404, 149678, 177190, 212356, 177315, 142350, 19388, 180416, 111658, 74696,
    43212, 106357, 64627, 33581, 161289, 200305, 145596, 219503, 77184, 101211, 149438, 83999,
    56353, 44469, 261071, 161649, 173169, 77609, 24845, 10450, 273631, 21993, 161942, 209970,
    25731, 67451, 115644, 241773, 109310, 278521, 219818, 26003, 148428, 83091, 274160, 63307,
    288482]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [53764, 68791, 55, 18450, 7482, 85567, 24204, 53777, 105946, 70816, 154516, 100491, 54232,
    121454, 131509, 193279, 18614, 344, 245795, 53915, 76836, 8993, 18639, 29647, 27334, 68930,
    8594, 65420, 194019, 199254, 54466, 183277, 142654, 134230, 24436, 1514, 111343, 37183,
    225404, 177190, 142350, 7675, 211892, 26479, 79168, 154585, 238620, 28332, 219504, 83954,
    210600, 101211, 164383, 71895, 20654, 66642, 152089, 77609, 149678, 24845, 10451, 140333,
    3740, 273631, 21993, 72260, 100114, 115423, 223997, 166248, 248557, 269834, 226373, 278523,
    46328, 219818, 16639, 26003, 273492, 287511, 261814, 117861, 274160, 108960, 288482]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [53764, 180197, 55, 18450, 70605, 107669, 85567, 100574, 53777, 18726, 54232, 233207, 214316,
    54223, 193279, 74712, 131509, 344, 29688, 1372, 64857, 1859, 18639, 36021, 94124, 8594, 7675,
    88909, 161289, 76836, 31535, 204551, 190387, 388, 181448, 19293, 200307, 1514, 219504, 83954,
    164383, 37183, 72530, 84704, 106512, 84976, 113719, 211856, 19271, 154585, 89039, 28332,
    165268, 2316, 79419, 44128, 229781, 71895, 142654, 269845, 96445, 182572, 194073, 144495,
    45894, 101850, 10451, 3740, 162104, 156862, 145457, 165538, 41570, 123130, 14031, 223997,
    46328, 219818, 26003, 35038, 193111, 167734, 274160, 108960, 288482]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 68791, 24028, 43512, 63821, 108083, 32773, 82, 18450, 43549, 134343, 100521, 78779, 134864,
    47433, 68897, 235, 53814, 18480, 88039, 7482, 105946, 68815, 24204, 299, 100491, 33869, 18614,
    27334, 43123, 113599, 245795, 29647, 134774, 231211, 70816, 76836, 220166, 43706, 96092,
    54232, 154571, 48196, 242714, 127179, 8993, 77074, 194019, 183835, 31603, 27409, 43846,
    183717, 142350, 70732, 19388, 214303, 69650, 54924, 8511, 183277, 47904, 68930, 100926, 71582,
    200200, 131425, 54585, 223111, 33300, 26479, 54466, 24436, 164353, 56654, 1060, 132956,
    131788, 211892, 88571, 134230, 180416, 73588, 150746, 64627, 106559, 180399, 145596, 154585,
    1514, 169526, 238620, 219503, 176659, 210600, 10131, 34289, 119081, 190576, 121994, 26654,
    246118, 142640, 253818, 89223, 161645, 225404, 177046, 74458, 21782, 232974, 108668, 112309,
    177190, 228924, 142903, 31954, 121056, 58478, 34041, 54567, 111658, 32918, 106357, 44019,
    216174, 132585, 89038, 30881, 101211, 250952, 223448, 21438, 140189, 149438, 44195, 200604,
    94808, 156401, 72411, 140667, 33021, 65817, 44469, 161649, 152111, 173169, 41510, 4170, 24845,
    10450, 3740, 235549, 177315, 44678, 169229, 273631, 21993, 110128, 72260, 140043, 212030,
    161942, 135584, 266283, 240828, 194794, 209970, 67161, 157313, 59420, 288505, 100114, 43318,
    238752, 72970, 157672, 67451, 137577, 268734, 75630, 285357, 187905, 186287, 126804, 116828,
    6313, 16016, 192008, 109310, 32401, 284812, 226373, 278521, 219818, 271931, 16639, 247281,
    188469, 286261, 148428, 263636, 53193, 192417, 288478, 105355, 53360, 280183, 150892, 236741,
    278171, 148792, 248884, 179746, 92021, 288482]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [70605, 63869, 107637, 156, 23924, 26161, 128, 47347, 24093, 278, 43682, 139904, 35953, 176396,
    113681, 30310, 78754, 203739, 94646, 8207, 204551, 98749, 56099, 31700, 212356, 48107, 19560,
    31179, 77035, 200305, 215962, 8850, 77184, 211580, 66438, 12176, 184543, 112301, 149678,
    44641, 44689, 85032, 111467, 168935, 25731, 222612, 261330, 206151, 232853, 241773, 237812,
    118999, 209355]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8, 111616, 63869, 156, 218, 78738, 107637, 128, 30310, 27225, 43755, 113681, 109450, 108071,
    88340, 203739, 111221, 24093, 78813, 183861, 41370, 131590, 98749, 211580, 101365, 127243,
    160003, 212356, 78828, 18530, 48107, 1130, 140060, 128059, 85817, 76819, 19560, 211373, 48364,
    169402, 55372, 77184, 140637, 181536, 119790, 102615, 238797, 288240, 261330, 22532, 232853,
    241773, 273492]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [8, 53764, 111616, 63869, 156, 218, 107637, 30310, 109450, 24008, 108071, 88340, 203739, 111221,
    98689, 107666, 78813, 41370, 131509, 135165, 216045, 183861, 131590, 211580, 127243, 160003,
    344, 18700, 24132, 31161, 48107, 140060, 211373, 55372, 133847, 140637, 80452, 72069, 111467,
    254678, 32018, 13877, 261330, 22532, 273492]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [53764, 111616, 23924, 26161, 78813, 85489, 24008, 30310, 53915, 18639, 35953, 78754, 181448,
    344, 108071, 43682, 203739, 98689, 65420, 216045, 31700, 53777, 190387, 142377, 131509,
    135165, 98749, 72069, 160003, 57231, 111467, 48107, 27352, 31179, 131634, 100814, 215962,
    66438, 155383, 149678, 156817, 93109, 136162, 142744, 164417, 32018, 13877, 22532, 248557,
    232853, 68076, 179208, 273492, 163163, 246246, 273292]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [21, 180197, 53764, 68791, 63821, 24028, 111616, 18450, 7291, 82, 43549, 68897, 180219, 235,
    53814, 105946, 47433, 68815, 24008, 24204, 190387, 100495, 33869, 27334, 344, 108071, 18639,
    43123, 113599, 53777, 142121, 69096, 131509, 121454, 154571, 7482, 26195, 7966, 70816, 88346,
    203739, 33223, 245795, 43706, 53915, 78813, 65420, 54232, 161300, 127179, 8993, 181448,
    142377, 36389, 31209, 216045, 109442, 71582, 31491, 54924, 24266, 64006, 106291, 88571,
    109860, 98689, 180399, 106179, 183277, 181696, 100926, 211892, 182421, 54567, 111658, 73588,
    194019, 144883, 135165, 206439, 257356, 72069, 140060, 19371, 84976, 134230, 176481, 106357,
    64627, 33644, 19745, 31603, 27731, 180331, 8532, 1512, 219503, 83954, 65145, 129073, 250952,
    21438, 37183, 177126, 4170, 112309, 201061, 156817, 99766, 177190, 160003, 31954, 175913,
    142744, 111467, 142350, 7675, 1166, 100968, 150746, 33300, 26479, 154585, 69232, 89038, 28332,
    176659, 248013, 71895, 1886, 121994, 44195, 48754, 266378, 20654, 34570, 149623, 129217,
    152311, 156951, 113267, 152089, 227147, 96869, 149678, 142854, 30497, 93109, 89628, 228924,
    140333, 3740, 101870, 76412, 58333, 72260, 136162, 165538, 133721, 66025, 177359, 21028,
    22208, 12743, 209970, 214932, 136980, 59420, 288505, 4708, 238752, 13877, 67451, 22532, 14240,
    248557, 187905, 232853, 82599, 138367, 52554, 32401, 23243, 104622, 70418, 237826, 278523,
    46328, 275349, 219818, 270154, 16639, 179208, 256047, 26003, 273492, 221770, 239553, 179534,
    62994, 167736, 93572, 100083, 274160, 288482]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26132, 7296, 55, 43671, 27409, 26161, 214303, 78779, 68930, 199254, 31700, 48107, 69250, 46133,
    164239, 18614, 299, 27352, 31179, 131634, 77074, 19271, 242831, 210600, 30477, 219838, 29910,
    21993, 80179, 286638, 269834, 68076, 16741, 263636, 253512, 92021]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [8, 43512, 78696, 100521, 18614, 128696, 78779, 48107, 96092, 32773, 68930, 214303, 54585,
    76819, 30586, 133849, 27409, 18700, 33557, 200200, 131425, 77035, 77074, 211580, 56679,
    225404, 72239, 126902, 21993, 194794, 67161, 288517, 261330, 223997, 16741]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [7277]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [18331, 63846, 26132, 78696, 55, 8147, 43671, 176434, 54432, 218366, 26161, 169405, 54283,
    69115, 31700, 94124, 7552, 8177, 54624, 131890, 200623, 72530, 68076, 156127, 16741, 62350]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [180197, 53764, 26132, 70614, 63821, 23924, 26161, 24028, 55, 18450, 7291, 63947, 7399, 193254,
    193279, 7482, 85567, 78754, 24008, 43671, 18639, 142121, 7569, 30310, 7601, 344, 33869,
    190387, 36021, 53915, 7552, 69096, 18972, 94124, 203739, 69020, 18950, 181448, 131577, 1372,
    53777, 43706, 26195, 199269, 8394, 7966, 142377, 183822, 19100, 781, 189117, 24266, 63935,
    19371, 84976, 113719, 43802, 69316, 388, 77149, 84965, 25039, 31179, 1350, 31491, 54432,
    54466, 54914, 70768, 151699, 189357, 164383, 100926, 71810, 109860, 69133, 106179, 211856,
    65029, 19271, 219504, 108483, 189415, 195507, 71895, 31700, 8594, 1166, 1976, 33644, 206439,
    8524, 1512, 96114, 55864, 83954, 44128, 279527, 229781, 218366, 74727, 244748, 20650, 190202,
    114262, 167998, 37183, 37757, 72530, 58029, 144495, 72069, 94458, 58745, 111467, 58485, 37593,
    7675, 112129, 47974, 26479, 64627, 216174, 28332, 2316, 190576, 142605, 66438, 85902, 273438,
    200623, 266480, 89849, 165516, 122250, 65287, 190278, 233620, 107894, 31876, 34570, 65884,
    152311, 66642, 269845, 204634, 182572, 50417, 4170, 149678, 57085, 93846, 164239, 3740, 29910,
    24884, 165538, 66025, 22208, 177688, 59364, 123130, 32018, 275543, 137322, 152597, 141038,
    201603, 278127, 268720, 288528, 166248, 14339, 224710, 78246, 82172, 87944, 237610, 153637,
    202452, 248557, 286638, 232853, 253185, 52554, 68076, 252171, 23243, 237830, 46328, 250041,
    26003, 273492, 35038, 287511, 221657, 217887, 213806, 156259, 221770, 179534, 159334, 62994,
    189796, 117861, 99648, 225784, 148792, 274160, 108960, 197315]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [21, 63854, 26177, 7296, 32770, 100574, 131344, 235, 107669, 82, 18509, 43549, 36355, 85631,
    8155, 31535, 164353, 64857, 1859, 105900, 27352, 84704, 41314, 233207, 88909, 65420, 214303,
    214316, 190257, 19293, 96445, 182540, 212014, 11384, 89628, 235549, 156862, 80179, 86127,
    33429, 217555, 250741, 219818, 198028, 286186, 247898, 256847, 193111, 125086, 288558, 167734,
    251961, 92021]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 7296, 108071, 43549, 105946, 47433, 78779, 235, 24204, 100495, 121454, 54232, 70816, 82,
    214303, 199254, 245795, 164353, 64006, 36389, 31209, 183277, 142350, 27334, 77088, 65420,
    98689, 27731, 77074, 1886, 219838, 89628, 182421, 134230, 150746, 194019, 54624, 154585,
    21438, 71074, 48754, 149623, 182540, 197665, 277119, 46133, 142854, 58333, 72260, 80179,
    22164, 187905, 219818, 125086, 167736, 92021]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [18331, 63846, 26177, 82, 131344, 159824, 235, 47433, 88346, 193621, 245795, 18509, 43549,
    121454, 33223, 7989, 18429, 108071, 169405, 8155, 69115, 1886, 176481, 92611, 54283, 31209,
    183277, 102734, 177126, 73546, 24204, 142350, 64006, 140060, 77088, 65420, 106357, 19293,
    98689, 54628, 31543, 96177, 10136, 69483, 92738, 197665, 89628, 72260, 142744, 165723, 132427,
    270154, 156127, 285651]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [21, 63854, 26177, 7296, 32770, 159824, 131344, 105946, 200073, 107669, 63877, 100495, 88346,
    121454, 18509, 111253, 36355, 85631, 8155, 64857, 105900, 206391, 69115, 54628, 31535, 70879,
    177126, 65420, 8177, 214316, 19293, 98689, 30586, 180331, 10136, 190749, 71074, 56216, 20050,
    198741, 80440, 96445, 182540, 190833, 197665, 89628, 235549, 156862, 214531, 269667, 238143,
    250741, 198028, 270154, 286186, 156127, 193111, 125086, 167736, 164168]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [21, 7291, 7296, 63821, 55, 210820, 35384, 180197, 26161, 23924, 128593, 85489, 53779, 107669,
    100574, 41314, 43618, 85567, 105900, 88755, 30310, 69044, 142121, 35475, 154496, 18726, 35429,
    74043, 47385, 100514, 100453, 7601, 73582, 139902, 33874, 140012, 85673, 18972, 161300,
    230980, 19293, 35576, 180296, 131509, 46913, 31179, 29745, 214316, 1350, 48305, 113671,
    215741, 19534, 28042, 131577, 25039, 190257, 26297, 7675, 25054, 24635, 26546, 112148, 259815,
    19854, 189845, 88050, 8126, 36302, 211526, 19216, 27673, 31535, 8394, 8524, 781, 8168, 181115,
    150403, 100743, 190462, 88523, 8594, 1020, 228589, 144118, 1166, 128048, 47974, 133214, 77149,
    84965, 79612, 136322, 36496, 30885, 181696, 66401, 190576, 46620, 55726, 98778, 89039, 223401,
    19870, 219504, 25093, 128919, 98749, 165268, 37971, 183386, 106586, 238628, 36559, 65569,
    79430, 88129, 109660, 46943, 101606, 89223, 122103, 184621, 114069, 262767, 189953, 201053,
    131996, 161668, 37761, 182540, 155542, 232640, 164402, 37316, 128555, 12457, 235549, 29910,
    162104, 87731, 90353, 22208, 33371, 25660, 55084, 278196, 267212, 20312, 9900, 183979, 94884,
    142768, 113171, 136782, 189518, 20400, 106595, 235162, 176706, 176732, 2290, 48993, 164383,
    48612, 49069, 109675, 243212, 32999, 49180, 88390, 205428, 12980, 28605, 248060, 169436,
    269845, 11263, 194073, 144495, 112322, 58720, 206817, 3636, 93055, 20941, 10451, 3740, 12522,
    156862, 127280, 145457, 12568, 44727, 102922, 122407, 96986, 43169, 206957, 58485, 107011,
    108382, 233361, 164647, 107046, 50517, 207060, 93224, 66164, 11845, 28332, 55372, 1693, 11880,
    79264, 88948, 101558, 71074, 120928, 209925, 102164, 80452, 204634, 258499, 182574, 12327,
    73705, 77599, 49605, 231528, 31679, 120053, 10341, 2673, 96490, 42604, 26874, 45894, 93109,
    10433, 134261, 24890, 41522, 166422, 129465, 120460, 34777, 89803, 84704, 129325, 57652, 1678,
    227073, 218366, 225364, 200709, 44186, 25334, 110983, 25352, 136493, 57040, 164225, 110154,
    28301, 170247, 59101, 191071, 99906, 279489, 170258, 166656, 87808, 261157, 177592, 235696,
    97324, 269546, 201266, 67335, 177638, 235793, 13549, 4603, 177688, 288564, 173221, 282495,
    170462, 274698, 211725, 281362, 250337, 4708, 250378, 265330, 129759, 211276, 115423, 149840,
    260309, 47122, 100356, 32051, 22445, 248202, 238852, 137342, 100009, 152597, 262185, 271995,
    251346, 22521, 254478, 196294, 137577, 137596, 268272, 166248, 205833, 91277, 168688, 14339,
    268134, 137742, 284329, 180784, 253008, 267579, 14429, 121126, 233005, 38881, 220938, 239103,
    244975, 78093, 231768, 283509, 60603, 256642, 208028, 283112, 15065, 270844, 137834, 229611,
    161040, 146998, 185775, 119539, 193793, 158432, 278889, 185815, 183505, 224439, 265197,
    175625, 235355, 196598, 227599, 156555, 258727, 221212, 271620, 158553, 277020, 120246,
    279624, 263785, 216241, 167213, 287030, 221281, 265095, 51794, 214995, 250591, 158593, 230253,
    104270, 286638, 283170, 288591, 178918, 265867, 275748, 274907, 68042, 16043, 235480, 16068,
    127148, 273005, 180936, 6525, 165973, 132500, 257798, 283789, 33754, 196844, 167373, 196858,
    68076, 250741, 110485, 259981, 224843, 30746, 144701, 180945, 239311, 29291, 190368, 237830,
    275349, 198028, 231131, 204126, 31281, 249718, 226513, 127734, 276857, 247898, 110645, 256356,
    117300, 264437, 233141, 159048, 288592, 230618, 213711, 82894, 237972, 71451, 125086, 192194,
    91574, 288558, 261822, 278547, 154179, 159334, 83194]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [165074, 98059, 253593, 236764, 107499, 209404, 218071, 161130, 264375, 288608, 26060, 108960,
    107611, 164168, 285966, 252001, 273531, 17847, 285557, 92168, 277642, 203493, 99701, 197421,
    235066, 187351, 105574, 268052, 87126, 41024, 180091, 53614, 288634, 262061, 35841, 98633,
    46993]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [76152, 7331, 45759, 63854, 23866, 43512, 23949, 45676, 83670, 24102, 18429, 139874, 192590, 82,
    64158, 183190, 120490, 193279, 64137, 24065, 134911, 31256, 63918, 190387, 36037, 27400,
    69058, 188219, 180229, 404, 100497, 278, 149155, 53850, 111255, 64013, 233207, 29725, 88842,
    199546, 18683, 30300, 93795, 801, 149169, 119917, 119064, 74712, 134237, 168492, 176415,
    69115, 27409, 68930, 8207, 8967, 69219, 31461, 174864, 220009, 8579, 29688, 1186, 43212,
    54585, 36371, 192623, 204551, 36333, 71796, 1961, 26347, 77060, 24215, 79198, 211022, 77202,
    19889, 122221, 144997, 194047, 9287, 220281, 92679, 258208, 197557, 161621, 231499, 57369,
    177466, 26952, 96974, 180491, 90305, 80254, 106206, 106211, 24969, 106317, 1205, 34135,
    214303, 36355, 46545, 161379, 131845, 85977, 42518, 240213, 80301, 76246, 86020, 69698,
    214904, 155509, 171508, 242070, 216189, 204717, 220294, 2526, 44413, 86242, 145776, 215510,
    44478, 11205, 164398, 149641, 33318, 89363, 181626, 101732, 114798, 72567, 176950, 44634,
    41717, 96546, 2760, 25387, 170036, 122698, 20958, 42681, 58319, 159872, 86455, 77395, 200963,
    142226, 232921, 94185, 142945, 98872, 164897, 154911, 193293, 99334, 4524, 269948, 146084,
    151199, 281693, 229545, 41889, 195073, 149814, 285800, 137384, 33105, 59744, 146397, 32084,
    155730, 97846, 171733, 111744, 265243, 260699, 171049, 130602, 39305, 265012, 217424, 103732,
    241924, 281886, 259480, 234923, 193159, 125467, 98246, 68512, 251961, 260778, 23599, 95769,
    17943, 159628, 139362, 198207, 267128, 286751, 288641, 159697]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [181194, 53775, 47244, 53895, 113, 27275, 139732, 206242, 35368, 205338, 266, 183678, 220211,
    76474, 18656, 150370, 24028, 26267, 77445, 64214, 8279, 140483, 181434, 992, 25006, 54005,
    24610, 106559, 167928, 189833, 156662, 41649, 255752, 171494, 66355, 2264, 55975, 204661,
    151778, 9251, 66604, 106885, 3522, 111425, 110065, 260961, 43248, 95280, 69952, 58401, 83915,
    140967, 14209, 241428, 260467, 261860, 125484, 262304]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32757, 68758, 53775, 35368, 47269, 47244, 63935, 142377, 64303, 24114, 24028, 266, 150370,
    36103, 24527, 229718, 64214, 144897, 83710, 27352, 1976, 92496, 41394, 46524, 108170, 156662,
    190472, 164631, 140483, 66604, 154037, 99634]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [32757, 181194, 200073, 113, 63935, 18656, 142377, 64303, 32770, 388, 24028, 36021, 131365,
    54722, 150231, 94124, 48230, 54807, 8279, 190476, 45479, 78896, 54495, 19561, 106559, 156662,
    9251, 12416, 97198, 177997, 99634, 32687]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [181194, 53775, 47244, 200073, 23914, 113, 35909, 204496, 63935, 35368, 205338, 85715, 176481,
    18656, 64185, 131365, 388, 24008, 30363, 48230, 54005, 48240, 54722, 189833, 190476, 22077,
    150231, 180241, 181434, 64214, 78896, 77445, 1976, 19561, 8279, 200446, 156662, 164631,
    131885, 55975, 9251, 44083, 111384, 106885, 3522, 111425, 110065, 145431, 95280, 36786, 97198,
    160957, 14209, 241428, 265255, 260467, 266435, 99634, 125484]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32757, 203630, 23866, 24028, 156, 108083, 82, 181048, 78682, 24102, 18429, 64303, 78754, 63935,
    64185, 30296, 181463, 233207, 33865, 74712, 8131, 24008, 176373, 127031, 36037, 27409, 222105,
    142377, 24431, 388, 24527, 228987, 43059, 79062, 203739, 255985, 54106, 278, 134423, 180229,
    71128, 36103, 29688, 214303, 88855, 46545, 79194, 33581, 46524, 24279, 204551, 183717, 69600,
    203769, 36355, 106559, 206461, 164353, 106211, 1976, 24224, 31209, 200327, 8708, 8579, 78896,
    106206, 92666, 24215, 29725, 27730, 205760, 68930, 101059, 24969, 41394, 183342, 211856,
    200307, 10125, 1859, 1893, 102615, 98872, 106512, 26451, 34135, 29777, 31437, 69316, 161383,
    216174, 144318, 85977, 42518, 240213, 80301, 190560, 182320, 189123, 96765, 49561, 86327,
    71247, 168393, 198757, 72567, 20868, 12416, 127814, 31700, 44641, 101850, 92789, 69953, 90262,
    155595, 28913, 11803, 128670, 135227, 54807, 8207, 68959, 100814, 206439, 1494, 31635, 83955,
    242831, 247999, 222005, 176659, 161961, 113997, 101015, 65595, 188278, 65632, 36989, 197460,
    220281, 20660, 44413, 145776, 215510, 12198, 2613, 42564, 12284, 195645, 122685, 101732,
    114798, 243171, 176950, 58142, 149652, 65936, 99766, 169866, 219404, 57231, 86455, 58323,
    188399, 80179, 203784, 96974, 136185, 177359, 180491, 121056, 127310, 41449, 24903, 240830,
    204433, 90829, 149814, 160173, 100185, 275543, 123279, 137384, 137400, 97670, 33105, 38586,
    146387, 164659, 97846, 288667, 225508, 197935, 232853, 195348, 186335, 119822, 104709, 250041,
    288316, 237195, 104978, 193111, 186676, 255297, 241924, 175632, 154104, 266601, 171219,
    273505, 179656, 105408, 91957, 248840, 108931, 92023, 205637, 163534, 17943, 288641, 105638,
    159697, 108448, 149093]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [8, 76152, 63854, 23949, 70605, 64158, 35368, 47269, 100497, 43512, 24093, 190387, 18683,
    149169, 31461, 193279, 64137, 24114, 27352, 8967, 54585, 211386, 134911, 1961, 77035, 36371,
    131845, 177458, 232921, 42714, 99271, 177750]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 35368, 26179, 70605, 27187, 18736, 64158, 128, 46510, 47269, 47347, 7599, 193279, 41356,
    235, 176255, 36066, 77035, 31461, 18614, 29647, 78779, 24093, 24114, 1961, 34045, 32853,
    211386, 183277, 211837, 161829, 102441, 120564, 83946, 54924, 180388, 54976, 87722, 161607,
    184514, 246634, 145477, 232704, 11553, 42714, 129735, 59684, 274084, 129867, 155785, 262368,
    234470, 264727, 288442, 261706]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63854, 68754, 35454, 27187, 70605, 32770, 18450, 27158, 26177, 43706, 18736, 18509, 176255,
    190387, 344, 63990, 235, 85631, 131344, 43549, 78779, 1372, 18639, 26261, 193279, 36021,
    43635, 181448, 94124, 27529, 1382, 8155, 198293, 44128, 27352, 84976, 24252, 211386, 180388,
    77074, 24266, 26329, 32895, 209884, 44243, 176119, 87722, 37183, 96445, 44634, 246634, 11384,
    96891, 42681, 142903, 35710, 42714, 156919, 59684, 177997, 223997, 129867, 253003, 39801,
    237797, 35038, 156259, 95769, 288482]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [181194, 63854, 23949, 35454, 45438, 27158, 32770, 43528, 100497, 18450, 128, 111255, 43738,
    63990, 120490, 18736, 188219, 85631, 64158, 149155, 131344, 63947, 113, 36021, 64137, 134237,
    8967, 31461, 193279, 54495, 180388, 24266, 80630, 43243, 94124, 140402, 206391, 19542, 176415,
    43212, 109106, 36371, 211386, 8511, 8279, 33957, 42868, 20598, 216189, 220294, 44243, 200623,
    37183, 66705, 89363, 80151, 44634, 41717, 42681, 166414, 200894, 177997, 239324, 30763,
    260778, 23599, 95769, 222904]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32757, 203630, 63854, 27158, 24028, 35454, 32770, 26132, 18454, 26177, 35973, 78682, 43706,
    200073, 18429, 190387, 131344, 63990, 63947, 78754, 18509, 43528, 7433, 18639, 18736, 233207,
    193279, 36037, 344, 8131, 64185, 176373, 54106, 181448, 63935, 26261, 85631, 94124, 7569,
    30296, 222105, 142377, 203739, 36021, 121868, 46524, 8155, 63977, 88855, 24252, 24008, 78896,
    36355, 206439, 388, 1372, 84976, 1382, 70917, 183779, 54432, 54466, 54914, 24266, 33957, 8708,
    36337, 1859, 1230, 205760, 30586, 180373, 120445, 26329, 110930, 56216, 45479, 220294, 200623,
    101059, 1205, 100800, 211856, 70879, 1512, 10125, 65247, 108483, 44128, 128763, 20598, 46955,
    127814, 99170, 204433, 76630, 69600, 106206, 71810, 92666, 1976, 26451, 54495, 206391, 54807,
    176415, 69316, 216174, 85977, 247999, 80301, 280925, 56569, 2316, 10136, 101015, 42868, 65632,
    176843, 151932, 190749, 85894, 176119, 44413, 65884, 114364, 37183, 96765, 145776, 66642,
    80376, 12198, 66705, 86335, 96445, 89396, 99046, 190833, 99071, 277151, 157063, 149652, 96891,
    149678, 57085, 42681, 37348, 231497, 69953, 165538, 200894, 25520, 155347, 207041, 35710,
    41570, 111296, 42714, 155595, 156919, 44968, 137057, 177997, 129867, 262370, 253003, 225508,
    256777, 33429, 264688, 227900, 116967, 288687, 263154, 288078, 104709, 250041, 62144, 257912,
    35038, 193111, 75984, 156259, 171184, 97969, 182790, 91957, 95769, 23610, 270610, 222904,
    17943, 209610, 198184, 83590, 287159]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [76154, 181194, 23866, 188219, 111255, 149155, 204551, 113, 82, 74712, 29725, 80630, 92805,
    1961, 106512, 24610, 8207, 41394, 211386, 54722, 8279, 195481, 140646, 189123, 206880, 243171,
    44634, 181522, 86455, 238869, 268176, 32687, 251961, 92023, 209513, 205637]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [76154, 181194, 68754, 53764, 23866, 74712, 24527, 204551, 43635, 98665, 19271, 7552, 33581,
    106512, 27529, 41394, 134981, 211386, 142654, 44243, 44634, 97373, 32687, 251961, 92023,
    209513]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [76154, 53764, 63877, 53915, 19271, 108173, 7482, 43635, 24527, 222447, 7552, 19371, 134981,
    19100, 36330, 144258, 20050, 80630, 102006, 92805, 109860, 24610, 41394, 36202, 24731, 168547,
    140646, 44243, 197665, 281066, 268176, 105416, 197315]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [76154, 181194, 53764, 188524, 23866, 83670, 23914, 63877, 113, 188219, 43635, 36371, 29725,
    19271, 20050, 82, 74712, 92805, 1961, 24610, 140646, 189123, 200803, 86455]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [76154, 32757, 181194, 63854, 23866, 23914, 32770, 45676, 113, 63947, 18509, 27211, 83670,
    131344, 18429, 150231, 18656, 204496, 18639, 36037, 188219, 200073, 142377, 180229, 193279,
    63935, 82, 85715, 85631, 111255, 120490, 131365, 149155, 388, 48230, 1186, 36371, 74712,
    27409, 24008, 18806, 64185, 18782, 199546, 54722, 29725, 24610, 43212, 204551, 181561, 30363,
    78896, 54807, 8279, 216174, 184147, 190476, 85977, 280925, 144997, 151932, 135894, 56216,
    45479, 220294, 68930, 92805, 1961, 106512, 77060, 106317, 26451, 1205, 54495, 218328, 164631,
    195481, 113905, 140646, 190749, 9251, 20598, 165436, 2526, 44413, 3316, 96726, 145776, 225403,
    33318, 89363, 206880, 86327, 120991, 114798, 3522, 156807, 44634, 58078, 41717, 42681, 37348,
    231499, 86455, 11484, 165538, 166414, 155347, 161937, 97198, 38154, 4524, 146084, 160406,
    195075, 229345, 38351, 171587, 149814, 33105, 177997, 238869, 241924, 234923, 99634, 95769,
    222904, 267128]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [24102, 23949, 188526, 100501, 35368, 43512, 64158, 160876, 181434, 176481, 189833, 46480,
    194390, 139950, 1121, 8207, 168492, 8967, 252822, 192623, 35617, 43116, 31580, 156662, 44083,
    92679, 215510, 250148, 44478, 164897, 193293, 162358, 220085, 260778, 17943, 159628, 139362,
    198207]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [24102, 23949, 24028, 64158, 18736, 100497, 181434, 176557, 27329, 64137, 139950, 33957, 344,
    8967, 88855, 192623, 19889, 215510, 44478, 176950, 200894, 59062, 162358, 17868, 163534,
    17943, 159628, 139362, 198207]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [24028, 18736, 188524, 63877, 181448, 43635, 176481, 176557, 344, 27329, 88855, 192623, 33957,
    144407, 58364, 36134, 139950, 44083, 96891, 200894, 111443, 162358, 152645, 17868, 17943,
    159628, 198182, 198207]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [23949, 188524, 18736, 63877, 100501, 206243, 160876, 181448, 176481, 189833, 181434, 46480,
    27329, 71651, 194390, 139950, 176557, 43116, 344, 1121, 36134, 168492, 8967, 88855, 192623,
    33957, 156662, 44083, 92679, 250148, 44478, 58364, 200894, 111443, 162358, 220085, 152645,
    159628, 139362]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo5.R04.NegY
