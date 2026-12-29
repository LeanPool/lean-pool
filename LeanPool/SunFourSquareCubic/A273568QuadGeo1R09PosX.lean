/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R09Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R09.PosX
/-- Packed bitset 0 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask0 : Nat := sunMask% [
  "f1008ffffffff0909ff8888ff444cff644fff060cfff88fff898cff040eff8a8aff89afff7fbbff88a8ff0",
  "f29g14/0888f236fe6fffffffd4fd401cf80454fccdfeffcf9df8f094ff68fdfca9fcfe0c54ff4f9dff8f3",
  "7ff389cfc8014f8g13/414f8fe32085ffffffa20099fffffff64cc7de44f5cec4d58200f5afb889ff40ef8",
  "af0a1bbfbf9f333f38a8a898f068g13/ea8fa9600facffffffa00fb811dfb9eccfff7e6ffe915fb9ffffff",
  "a89fa8f06fe8111fb9fffffff33fbf88cfa8002fag13/42ffa82890ffffffffa8409fffffff5d5ddffe66f",
  "f19519ff808ffaabaaf1840ff0900affffffffbbbbfaaaaag19/58898g109/ac8fcfffffffa8889cg12/dc",
  "ccfd98c98c9999fd889f8c98c8ec8a88acb88afcfbbbbf8f9f8c889a8g13/c8888c6f44e4ffffffef4cf4c",
  "fecee6f44ecdf44ffff44e44f44f4ffdcec5f44e44f44f4efcefcff77f7dffeec4f46eg13/4f5ee42ff18f",
  "ffffffaff0900ff0f04ff4f4dffcff1ff0800ff0f48ff8885ff5f50ff4f2affbf8fff7b38ffe895ff7dg13",
  "/4ff880bfbd9ffffffff1b19f11b1ff777fff5f75fff1719f19f1ffbbbfbf91f1ff113fbffffffffbbbbf9",
  "9bb9f11f39g19/a022f4ffffffe447f40082ff4467f45466fc4043f4400af4889afcg12/b9fbfdfbbbff9c",
  "8afc184g15/404af4311195ffffffb111911080824454cf5c44fc0040c0000ff488988810c0e09111b5fff",
  "ffffbbfbb8f8a8801028g14/22ea22000c4fffffff003d40090c46666fe5447f50040c500a0f49999dd104",
  "0e40020e4a88afcf733ff888acca003cg13/4008e4f2a6a6fffffffaafb2ffa6e2f6eee6f6e6f6f6f6a2f3",
  "aff6fabfaef2e6e2f2a6a2feeffff3fff3faaeabffa7eg14/2aea3ff10a4fffffff454f4f191b5fff4e6f4",
  "d4fcf1f8aff030fff898e8f050e1ffffffff9af8f373b3f99bb9ff17ag14/a3af6300586ffffffa0049062",
  "8c806454c47f4cf4ecccfc3115f5a89c88b045efa8aca8a88ef8fbffbba89e882106ag13/e00e84711795g",
  "12/119395444fc45446f4ff4292f262f6889f8811f3f1000aa2aaaafbf333b7999f9900228g13/4f4a80b1",
  "1995ffffffb511959f9b9dd55dd57d55f5115195f3f3f7dddddd3155f5f119f5b99bfdf333b7ffffff333g",
  "15/5319d521af8cffffffb9f59901808845c4ec5fd4fc01f0880780fc99999f99c9e80182a8ad8efcf3b3b",
  "f898acc81828g14/188882a23ffffffffaf2ff63bb3f77f7ff77e66f73a66f6aaf2f6afbafe3a66fffb33f",
  "7aaaafefb33f7aaeafeaa22g14/6a2afe"]

/-- Packed bitset 1 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask1 : Nat := sunMask% [
  "f1008ffffffff0109ff8888ff444cff644fff060cfff88fff898cff040eff8a8aff89afff7f3bff88a8ff0",
  "f29g14/0088f236fe6fffffff54fd401cf80454fc4dfeffcf9df8f014ff68fdfca1f4fe0454ff4f9dff8f3",
  "7ff389cfc8014f8g13/414f8fa32085ffffffa20091fffffff644c7d644f5c644d58200f5afb889ff40ef8",
  "2f0a1bbfbf9f333f38a8a898f068g13/ea8fa9200facffffffa00fb811dfb9eccfff766ffe115fb9ffffff",
  "a89fa8f06fe8111fb9fffffff33fbf88cfa8002fag13/42ffa82810ffffffffa8409fffffff5d55dffe66f",
  "f19519ff800ffaabaaf1840ff0900affffffffbbbbfaaaaag19/58098g109/a88fcfffffffa8889cg12/dc",
  "ccfd98c98c9999fd889f8c98c8ec8a88acb88afcfbbbbf8f9f8c889a8g13/c8888c6f44e4ffffffef44f4c",
  "fecee6f44e45f44ffff44e44f44f4ffdcec5f44e44f44f4efcefcff77f7dffeec4f46eg13/4f5ee42ff18f",
  "ffffffaff0900ff0f04ff4f4dffcff1ff0800ff0f48ff8881ff5f50ff4f2affbf8fff7b38ffe895ff7dg13",
  "/4ff880bfbd9fffffffb1319f11b1ff777fff5f75fff1719f11f1ffbbbfbf1171ff113fbffffffffbbbbf9",
  "9bb9f11f39g19/2022f4ffffffe447f40082ff4467f45466f40043f40002f4889afcg12/b9fbfdfbbbff9c",
  "8afc104g15/404af4311195ffffffb111911080824454cf5444f40040c0000ff48898881040e01111b5fff",
  "ffffbbfbb8f8a8801028g14/22ea22000c4fffffff003d40090c46666f65447f50040c50020f49999dd104",
  "0e40020e4a88afcf733f7888acc2003cg13/4008e4f2a6a6fffffff2a7b2ffa6e2f6e6e6f6e6f6f2f6a2f3",
  "aff6fabfaef2e6e2f2a6a2feeffff3fff3faaeabffa7eg14/2aea3ff10a4fffffff454f4f191b5fff4e6f4",
  "54f4f1f0aff030fff898e8f050e1ffffffff9af8f373b3f99bb9ff17ag14/23af6300586ffffffa0049022",
  "84806454c47f44f4ecccfc3115f5a89c883045efa8aca8a88ef8fbffbba89e882106ag13/600e84311795g",
  "12/119395444fc45446f4ff4292f262f6889f8811f3f10002a2aaaafbf333b7999f9900228g13/4f4a8031",
  "1195ffffffb111959f9b9d5555d57555f5115195f3f3f7dddddd3155f5f111f5b99bfdf333b7ffffff333g",
  "15/5319d521af8cffffffb1f59901808845c4ec5fd4fc01f0880780fc99999f99c9e80182a8ad8efcf3b3b",
  "f898acc01828g14/188882a23ffffffffaf2ff63bb3f77f7ff77e66f73a66f62af2f6afbafe3a66fffb33f",
  "7aaaafefb33f7aaeafe2a22g14/6a2af6"]

/-- Packed bitset 2 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask2 : Nat := sunMask% [
  "fff9dg15/bbffffffdg28/dffffb9ffffbg37/dg24/bffffdfdffffdg23/dg18/9fffd9dg26/dg23/dffdf",
  "fffdg42/9ffbfdg156/dfffdg73/dfffdg169/bffbg263/ddg15/bbffffffffdffdg23/dff9fbg21/dg26/",
  "bfdg15/bffffffffdffffdfffbg38/9ffbfddg26/dddg17/bfffddffffdfdfffffbg18/9ffdg14/bffffbd",
  "g26/9g16/bg14/dg21/dg23/bdg24/dg20/bg20/bg20/bg50/dg29/dfffbg19/dg21/bfbg27/dg23/dffff",
  "fdfdg21/dffbfbdffffbfffffffffbfffddg22/dg112/9g16/bbffdfffdffffdg23/dg44/dfffdg63/bbg1",
  "52/"]

/-- Packed bitset 3 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask3 : Nat := sunMask% [
  "fff9g53/dffffbg73/dg82/dg23/dffdg47/dg161/dfffdg73/dfffdg436/ddg15/bfffffffffdffdg23/d",
  "ffdfbg48/bg17/bg17/bg38/dg32/dg23/dfffffdg26/9g50/9g16/bg36/dg24/dg309/bg13/dg23/dg112",
  "/bg20/dfffdg73/dfffdg63/bg153/"]

/-- Packed bitset 4 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask4 : Nat := sunMask% [
  "fff9dg23/dg34/dg72/dg49/dfffdg28/dg23/dffdg47/dg161/dfffdg73/dfffdg169/bg266/ddg15/bff",
  "fffffffdffdg26/dfbg48/bg26/dffffffffbg41/bffdg26/dg23/dg32/9g50/9g16/bg60/bdg87/bg156/",
  "dg23/dfffffdg34/bg13/dg23/dg112/bg20/dfffdg73/dfffdg63/bg153/"]

/-- Packed bitset 5 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask5 : Nat := sunMask% [
  "fff9dg23/dg28/dg78/dg49/bfffdg28/dg23/dffdg47/dg161/dfffdg73/dfffdg169/bg266/ddg15/bff",
  "fffffffdffdg23/dff9fbg48/bg35/bg38/bfffffdg26/dg23/dfffffdg26/9g17/bfffffdg26/bg16/bg6",
  "1/dg244/dg23/dfffffdg23/dg10/bfffffffffbfffdg23/dg112/bg20/dfffdffffdg23/dg44/dfffdg63",
  "/bg153/"]

/-- Packed bitset 6 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask6 : Nat := sunMask% [
  "fffbdg16/bffffffdg102/bffffdfdffffdg42/dffffdg54/dg47/dffbfdg156/dfffdg73/dfffdg172/bg",
  "264/dg15/bfffffffffdg29/dfbg48/bfdg15/bffffffffdffffdfffbg41/bfdg28/ddg22/dffffffdg24/",
  "9g50/bg16/bg14/dg46/dg24/dg62/bg215/bfffffbg13/ddg22/dg112/bg20/dfffdg73/dfffdg63/bbg1",
  "52/"]

/-- Packed bitset 7 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask7 : Nat := sunMask% [
  "fffa8g16/eafffffdffffefffffadffffag11/affffffeffffefffffbbffffa8g23/dffffffeg14/effedf",
  "fffdg12/9g11/bfeffadfeffefffffdffffffdffff8bfeg23/aafdg24/dffffddfeeff9ffffdffffffffef",
  "ffffffffbffbffffffff9faef99fbg17/efffffafag17/bbffffffffeffe9g19/efeag14/bfffdfefecffa",
  "fag13/dffffeg24/dfffdfffefff9ffbfffffaffffffffbfffff9fabafffffffffbbbffffeeg19/dfffdg4",
  "35/bf9g25/dffffffffbff9g11/bfffffdfbfbfffffffffbbbfffffff9fff9g22/bfdg14/aefffffffddfe",
  "efcg11/eg18/bffbffffbfffbfaafc9feg15/dfeffefffb9g16/eefdfffdfdffefcfffbg17/afa9ffbbdg1",
  "0/bb9ffb9g22/efeffeecdg24/dfeffddffecffffeg10/eeeefffffffffefcffffffdfefccffefcg13/dff",
  "ffeffffbeg14/bffbffffffffeffefffeaffffffeg14/afeag11/bffbeabffafeg15/eefffffaag28/efef",
  "ffaaffffag11/aebfffffffffbfafffbfbffbbbbffbg18/efeffff8eg14/aeaaffffffffeefcffeeffbfff",
  "fdffffffbfefffbfafeaffbeffffffbbbfbea8bfbfbg15/eedeg20/bfbfdfffffdfffffffea9ffffbg11/b",
  "ffdfabaffffaffffffffdfffffffefeg15/eedfffbbbg15/bfbfdfffdfffffff9ffffffffbg16/bg39/dff",
  "fdfffbfacg14/bffbfffffdfffefcfffa8ffffafcffffffffebeaffaba8ffbffcffbbffffefccffbf9g15/",
  "efdeffabg16/bg11/eeffbfeeffbg11/bfffffffbbffbffbffffbbffbfeaffbfag17/eeff"]

/-- Packed bitset 8 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask8 : Nat := sunMask% [
  "fffbdg23/dg10/bg17/bg92/9g11/bffffbg18/dffffdg54/dffffddfffffdg23/bffbffffffffdffffddg",
  "155/dfffdg31/dg41/dfffdg437/dg25/dffffffffbff9g11/bfffffdfbg21/dfffdg22/bfdg14/bffffff",
  "fffdffffdg38/bffffffbfddg58/dg24/9g16/bg65/dffffdg41/dg87/bg14/bg158/bg21/bg11/bfffffb",
  "fbfffffbg37/dg25/dfffffdfffffffffdg19/dfbg15/dg27/dffffbg20/dfffdfffffffdffffffffbg56/",
  "dfffdffffffdg41/dg11/bffbg19/ddg22/dg109/"]

/-- Packed bitset 9 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask9 : Nat := sunMask% [
  "fffacg34/adffffeg11/affffffeffffeg11/acg49/dffffdg12/9g13/effbg18/dfffffbg25/eefdg30/d",
  "feeff9ffffdg18/bffbffffffffdfaefd9fbg17/efffffefeg31/9g21/eg15/bfffdfffefffafeg13/dg29",
  "/dfffdg16/eg14/dfffeg16/eeg19/dfffdg435/bfdg34/bff9g11/bfffffdg23/9fffdg22/bfdg14/bfff",
  "fffffdg17/eg26/bfffffaafc9g17/dfeffeg24/dfffdg10/bg17/bfa9ffffdg15/bdg29/cdg33/edffffe",
  "g11/eeeg22/ccg29/eg33/efffffffeg16/eag15/eefffbg18/eg114/dg15/bg21/bg11/bfffffbfffffff",
  "bg11/bfffbfbg41/bfffdg13/eedg19/dffffffffeffffffffdfffffffeg17/effffffbg20/dfffdffffff",
  "fdg65/dfffdfffbffcg14/bg18/afffffefcg17/bfffffffffbffffefecg20/effeffag17/bg15/bfefffb",
  "g11/bg11/bffbffffbbfffffaffbg19/eeff"]

/-- Packed bitset 10 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask10 : Nat := sunMask% [
  "fffacg23/dg10/afffffbg11/effffffeffffeg67/dg12/9g13/eg21/dffff9bg26/efdg32/eeffdg23/bf",
  "fbffffffff9faefd9g105/ecg23/eg24/dfffdg10/bfffffag14/9fbg18/eeg19/dfffdg437/dg37/9g17/",
  "dfbg21/9g26/bfdg14/bffffffffdg17/eg30/bfaafc9g19/effeg24/dg35/9ffffdg12/9g28/efffecg34",
  "/efffffeg10/eeeefffffffffeg12/cfffefeg24/eg14/bffbg15/efffffffeg14/bffag15/eebffbg101/",
  "bffbffbg25/dg15/bg39/bfbfffffbfffffffffbfbfffbfbg45/dg13/eg21/dfbg15/dfffffffefeg15/ef",
  "dffffbg20/dfffdg16/bg56/dfffdfffffecg17/bfffffdfffffffffafffffffeffffffffefefffbffbg14",
  "/efccffbg17/efdeg108/"]

/-- Packed bitset 11 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask11 : Nat := sunMask% [
  "g22/bg16/ag17/affffffeffffeffffffbg36/eg18/dg17/9g19/effeg12/dffffeffeg24/eg32/dfeeff9",
  "ffffdffffffffefffffffffbg11/dfaefd9g27/ag17/bfffffffffefff9g37/bfffdfffefffafag13/dg29",
  "/dfffdg16/eg14/dfefeg16/eeg19/dfffdg437/9g25/dffffffffbff9g11/bfffffdfbg12/bbfffffff9f",
  "ff9g22/bfdg14/bfffffffffdg35/bffbffffbfffffbbfd9g17/dfffffffff9g19/dfffdfdffeg25/a9fff",
  "bg47/cg25/dfffffdfffcg17/eg23/cdg18/dfffffffffbg34/eaffffffeg14/afeag15/eafffbg133/8eg",
  "14/bfbfffffffffeeffffffffbffffdffffffbfefffbfafebffbfffffffbbffbffcbfbfbg59/bg23/ag46/",
  "bbg15/bfbfdfffdfffffffdg65/dfffdffffffcg27/efffffefffffefcg16/eafffffeg10/ecg57/effbfe",
  "fffbg19/bbffbffbffffbbfffffaffbfag21/"]

/-- Packed bitset 12 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask12 : Nat := sunMask% [
  "fffbdg22/ddffffdfffbfbfffffbfffffffffdg13/bg56/ddfffdfffffdg12/9fffff9g10/dg18/dffff9f",
  "dg27/dffffffbffbg11/dffdffffdffffffdg17/9bfffffffbffffffff9ffbfddg24/dfffdg43/dfffdg29",
  "/dg48/dfffdg10/bfffffbffbfbbffffffff9g41/dfffdg121/bg32/bfffbbfffffffffbbbfffbfbbg33/b",
  "g51/dfffffdfffffdg23/dg36/bffffbbffffbg17/bffffffbg11/bfffffbg16/bg28/dg10/bff9g11/dff",
  "dffffffff9bf9fffbbffffffdff9bbg21/dg26/bfdg12/bfbffffffffdg15/bff9fbffdg24/bffbfddg35/",
  "bffffbfffffffffdffddfdfdfffffbffffff9dfdfdffffff9g17/9fffffddg21/bf9fbg11/bfffdbfdffff",
  "ffffdfffdfbfffff9fbfdg13/bbfffffbbfffffffffbfbdg20/bfffffbg15/bffbffbg17/bfbfffffbbg11",
  "/bg50/dg29/dfbg11/bbff9fffffdg19/bfffbg19/bbg24/ddffffddffffdg11/dffbfbdfffffdffbfbfff",
  "ffbfffffffffbfffdg21/bfdfffffddg12/dfffdddffffddffffdg14/bff9fffffddg17/dffffdg22/dbfb",
  "fbg20/dfffdffdfdfffbfffffbfbffddfdfffdfdfffbg40/dbffdg19/bffffbg18/bfffffbfbbg10/bg41/",
  "bffbg108/"]

/-- Packed bitset 13 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask13 : Nat := sunMask% [
  "ffffdg23/dg214/dffdg47/dg161/dfffdg73/dfffdg169/bg267/dg25/dffdg23/dffdfbg21/dg43/bg57",
  "/bfffffdg50/dffdffdg26/9g17/9fffffdg105/dg268/ddffffdg23/dg10/bfffffffffbfffdg21/bfdff",
  "fffdg19/dfffffdg29/dg17/dg27/dg25/dfffdffffdg23/dg44/dfffdg217/"]

/-- Packed bitset 14 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask14 : Nat := sunMask% [
  "ffffdg23/dg108/dg12/9g16/dg18/dffff9g29/dg21/dffdg11/dg17/9bg16/9ffffddg106/dg48/dfffd",
  "g10/bfffffbg14/9g41/dfffdg264/dg11/dg160/dg25/dffdffffffff9bf9g11/dff9bbg21/dg43/bffff",
  "ffffdg48/bffffddg50/dffdg29/9g17/9g28/bg35/dg46/dg26/bg18/bffbg19/bg18/bg82/bg41/bfffb",
  "g19/bbg36/dg11/dg11/dffbfbfffffbfffffffffbfffdg21/bfdg25/dfffffdg29/dg17/dg27/dffbg22/",
  "dfffdg14/bfbfffffffffdfffffbg40/dbffdg217/"]

/-- Packed bitset 15 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask15 : Nat := sunMask% [
  "ffffdg22/ddg102/dfffffdg53/9g29/dg21/dffdg47/dffffdg107/dg48/dfffdg10/bg10/bbffffffffb",
  "g41/dfffdg451/dg14/dg15/bfffffffdffdbbg21/dg41/bfbffffffffdg48/bffffddg50/dffdffdfffff",
  "ffbfffffffdfdffffffff9g17/9fffffddg21/bg35/dg46/dg48/bg17/bfffffffbg63/dg43/bbffffffff",
  "dg19/bfffbg19/bg116/ddg12/dfffdfdffffddffffdg14/bfffffffffdg17/dffffdg22/dbfbg22/dfffd",
  "ffffdg21/dfdfffbg40/dbffdg217/"]

/-- Packed bitset 16 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask16 : Nat := sunMask% [
  "ffffdg23/dffffdfffffbg127/dg18/dffff9g51/dffdffffdg42/dffffddg155/dfffdg31/dg41/dfffdg",
  "169/bfffffbffbg258/dg25/dffdg23/dffdfbg21/dg28/dg14/bg57/bffbfddg50/dffdffffdg24/9g17/",
  "9g49/bg14/dg32/bbg11/bdg274/dg23/dg10/bfffffffffbfffdg23/dfffffdg19/dfffffdg29/dg17/dg",
  "27/dg25/dfffdg28/dg44/dfffdg63/bg153/"]

/-- Packed bitset 17 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask17 : Nat := sunMask% [
  "fffb8g16/bbfffffdg10/aeg17/effffeeffffeg11/e8g47/aadfffdeffeffeffffbfdg13/effedfeffeg1",
  "1/bdffffdffefcg21/aag23/effffeffddfeeffdffffdg21/bfbffffffdffafd9ffeg22/afag17/bffffff",
  "fffefff9fffbg33/bfffffffefdfefag43/dfffdg16/eg11/effdfefeg16/eeg19/dfffdg172/bg20/bffb",
  "g238/bf9g15/bbffffffffdffffffffbffdg17/dfbg13/bfdffb9fdfff9g22/bfdg15/bffffffffdffffdf",
  "ffbg29/bg11/bfd9g17/dfffffffff9g16/eaffffedfffeefc9feecffffffcg12/9g15/bbffffafffef8g1",
  "5/effefffbg17/befffffffdffffd9ffbcg17/eg19/dffbcdg18/dfffffffbfbg27/effefffeaffffffeg1",
  "4/afeag11/bfffeafffbg149/aebbfffefeffeefcg11/dffffffffefefffaeeaffbffbfffffffffe8dffbf",
  "bg17/dg111/bbbg15/bbbfdfffdfffffffdg31/bbg32/dfffdfffafcg15/eeeffffefffffeffbffafffffe",
  "g10/efefbfaabg16/acg23/dfffeg30/effffeefffffeg10/eg24/effffeg17/effe"]

/-- Packed bitset 18 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask18 : Nat := sunMask% [
  "fffbg17/bg126/bg37/dffffdffffdg55/dg32/bfbffffffdffbfdg28/bg31/dg95/dfffdg73/dfffdg437",
  "/9g15/bbffffffffdffffffffbg36/bg11/dg22/bfdg24/dffffdfffbg29/bg13/dg18/dfffffffffbg71/",
  "bbg33/bg31/dffffdg40/bdg29/bg233/bg45/bg13/9dg135/bbg15/bfbfdfffdg73/dfffdg82/bg134/"]

/-- Packed bitset 19 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask19 : Nat := sunMask% [
  "g22/bg16/aeg22/eeg16/e8g47/effffffeffefffffffffdg19/effeg12/dfffffffefeg22/eg28/efffdf",
  "eeffdffffdg23/bffffffdffefd9ffeg24/ag17/bg13/9g37/bfffffffefffefag43/dfffdg28/effdfefe",
  "g16/eeg19/dfffdg193/bffbg240/9g25/dffffffffbffdg17/dg15/bfdffb9fdfff9g22/bfdg24/dfffff",
  "fffbg44/9g27/bg22/efffffeg104/dfffffdfffcg17/eg19/dfffcdg18/dfffffffffbg34/eaffffffeg1",
  "4/efeeg15/eafffbg149/bfbbfffffeffeg23/efefffefeeffbg14/dg135/bbg15/bfbfdfffdfffffffdg6",
  "5/dfffdg28/effffffffbffefffffeg17/eg18/eg58/efffffeg16/eg24/effffeg21/"]

/-- Packed bitset 20 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask20 : Nat := sunMask% [
  "fffb9g17/bfffffdg10/bg92/dfffdg11/bfdg35/dffffdffffdg54/ddg32/bffffffffdffbfddg27/bg12",
  "7/dfffdg31/dg41/dfffdg172/bg264/9g15/bfffffffffdffffffffbffdg17/dfbg13/bg11/dg22/bfdg2",
  "4/dffffdfffbg29/bg11/bfddg27/9g17/bfffffdffffffdg24/9g15/bbffffbg28/bg31/dffffdg40/bdg",
  "29/bg57/bg14/bffffbg155/bg12/dg11/dg14/bfffffbg13/9dg22/dg112/bbg15/bfbfdfffdfffffffdg",
  "65/dfffdg64/bg152/"]

/-- Packed bitset 21 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask21 : Nat := sunMask% [
  "g21/bg17/aeg17/effffeeg17/cg47/effffffeg12/dg35/dfffffffffeg21/aeg28/efffdfeeg38/dffef",
  "ffffeg22/afag17/bg13/9fffbg41/efffefeg43/dfffdg28/eg44/dfffdg437/9g25/dffffffffbffdg33",
  "/bfdffb9fffffdg22/bfdg24/dffffffffbg72/bg17/bffffeg11/eeg47/eg59/dg41/ddg26/bfbg27/eff",
  "ffffeag21/efeg16/ebg155/bffffffeffeg23/efefffeg20/dg134/bbbg15/bfbfdfffdg73/dfffdg37/b",
  "g69/dg40/eg16/eg24/effffeg21/"]

/-- Packed bitset 22 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask22 : Nat := sunMask% [
  "ffb014cfc453ffe2b1afa1fffffff18f80948f82f08ff03bbfbbb28f801ffffff48f8f7b8f8aff9fa0908f",
  "c8599f9f1ffffff08fd01f8e3038ff8010fe10f98e01f59f5591ae00d08f02f08ef9119f11ff8e889fffff",
  "f0de0e53fe0f1ffe20188e80588e401baf889ffffff8efb990af8234ff8051af81f1bfdf31af88f4efc6f0",
  "fff21fbf919g12/4af8f5bffc21fbfe090af805bbfb33aafaab0af8014e676fffffff4f64651b213f1b357",
  "11a20291f313fce6f65ffffff0a2221ffffff0bf0653b3175fff7752a28258a20218ffaa90a2121fc23f18",
  "c28419f2045dcf01f9d35d19c28098c2fafffffffddf1d98c2401ffffff8c2065bca0f1fde645ffffff8d2",
  "803cffced9c2149g324/4823111939131f2031ffffff19355f18f05948f03f082ff119f159082117ffffff",
  "2a227f382031f9a691082815b82051fffffff82811082f4f08a84f1f315f3a22ff3b377f9ca8cf08287f08",
  "2f6fb9f95fcceccfffffffff256f382f6ff9a2cf08284fffffff8af8cf88a8cf082301ffffffff2001baaa",
  "fff935591c20fdcfecef3f3f3319f11908600fffffff2a22673a2023ffa20108280588f809dffddfffffff",
  "1c23595c284d1f20491c24dfffffffdc22491c206f1c2ff91df1599c22f9ffffff1c206ffc2069fdaa59ff",
  "ffff9d20499ef8c9ffffff0f2301ff391f1f20019fa89f3f3ff31f20098fa8af0f2f011ff1392f2223ffff",
  "ff1f3175ff20a1ffa2010ff805ffffffaff88ffffffff8af05f8a901ffa001fffffff9b5f5f8af3df9a02f",
  "f8af01f9f11df8a041fffffff8a065f8a029f9f201f8aa05f8e081fbf889ffa205f8f30ff8a801ff6401fe",
  "223fff355ff8a989f8f82ff82f01f9f319ffa889fffffff93175f82061fdb311f8a925fffffffaf8c9f820",
  "054cff454c6d45ffffff5c645f5d7d555c744dcc666f4cef455df55d6e6667ffffff4c64657ef667ffffff",
  "4c6c45cc6445cefcddccefcdfafbffffffff4ff0cf1eff5ffff55f1af06f0ff86f0aff4ffbf15f8af54fff",
  "ffff2ff36fbafffffff64f2af85faaf44f8af8cf3aff6f0923f3ffffff0f201759201f9fbdd95d645d4920",
  "3f092f1119f1198f2419g12/7b2031f9a253fb2a37cd2811dffcdd092f11f8bbf9faababffa9a9fdbfbff9",
  "fdfff8b9a9f8afaff8aff9fbfbbff9b9bbfffffff9abedf8a9f9f9aba9fef9adf8abf9faf9a9fca9a9fa23",
  "2ffa2a23fff223fa223ffb3773fa222bfe22fffa2f23fff7fffaf223fffffffaff77fa262bfbe223faaef7",
  "fb22a3fffeeffa7223"]

/-- Packed bitset 23 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask23 : Nat := sunMask% [
  "ffb014cfc453ffe231afa1fffffff18f80948f82f08ff03bbfbbb28f801ffffff48f8f7b8f8aff9fa0908f",
  "c0599f9f1ffffff08fd01f8e3030ff8010fe10f18e01f59f5511ae00d08f02f08ef1119f11ff8e889fffff",
  "f0de0653fe0f1ffe20108e80588e401baf889ffffff8efb990af8234ff8051af81f1bfdf31af80f4efc6f0",
  "fff21fbf919g12/4af8f53ffc21fbfe090af805bbfb33aafaab0af8014e676fffffff4f64651b213f1b357",
  "11a20291f313f4e6f65ffffff0a2221ffffff0bf0653b3175fff7752a28258a20218ffaa90a2121fc23f18",
  "c28419f2045dcf01f9d35519c20098c2f2fffffffddf1598c2401ffffff8c2065bc20f1fde645ffffff8d2",
  "003cffced9c2149g324/4823111939131f2031ffffff19355f18f05948f03f082ff119f159082117ffffff",
  "2a227f382031f9a611082815b82051fffffff82011082f4f08284f1f315f3a22ff3b377f9ca8cf08207f08",
  "2f6f39f15fcceccfffffffff256f382f6ff9a24f08284fffffff8af8cf88a8cf082301ffffffff2001baaa",
  "fff935511c20fdcfecef3f3f3319f11908600fffffff2a22673a2023ffa20108280588f009dffddfffffff",
  "1c23595c284d1f20491c245fffffff5c22491c206f1c2ff91df1591c22f9ffffff1c206ffc2069fda259ff",
  "ffff9d20499ef8c9ffffff0f2301ff391f1f20019fa89f3f37731f20098fa8af0f2f011ff1392f2223ffff",
  "ff1f3175ff2021ffa2010ff805ffffffaff88ffffffff8af05f8a901ffa001fffffff9b5f5f8af3df9a02f",
  "f8af01f9f11df8a041fffffff8a065f8a021f9f201f8aa05f8e001fbf889ffa205f8f30ff82801ff6401fe",
  "223fff355ff8a989f8f02ff82f01f9f319ffa889fffffff93175f82061fdb311f82925fffffffaf8c9f820",
  "054cf7454c6d45ffffff5c645f5d75555c744d4c666f4c6f455df55d6e6667ffffff4c64657ef667ffffff",
  "4c6c45cc6445cefcddccefcdfafbffffffff4ff04f1eff5ffff55f1af06f0ff06f0aff4ffbf15f0af54fff",
  "ffff2ff36fbafffffff64f2af85faaf44f8af8cf3aff6f0923f3ffffff0f201759201f9fbdd95d645d4920",
  "3f092f1119f1190f2411g12/7b2031f9a253fb2a37cd2011dffcdd092f11f8bbf9faababffa9a9fdbfbff9",
  "fdfff8b9a9f8afaff8aff9fbfbbff9b9bbfffffff9abedf8a9f9f9aba9fef9adf8abf9faf9a9fca9a9fa23",
  "2ffa2a23fff223fa223ffb3773fa222bfe22fffa2f23fff77ffaf223fffffffaff77fa262bfbe223fa2ef7",
  "fb2223fffeeffa7223"]

/-- Packed bitset 24 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask24 : Nat := sunMask% [
  "fffb8dffffd7g10/bg10/bfffffaafffff87g23/7fffaaffffa8dffff87g16/d7ffebf3cffff7ffffffdff",
  "fff5ffffb3ffbffffffff0feff1g21/bf7ffffffffeaf1afeffdffffffbffaf9ffffff8ffb990fffa3ffff",
  "ff9fff9f1ffff31ffbbfdffeef0fffa1g21/bf7fffeedfffef90fffa5ffffffaffaabfffff3cfffeg13/9f",
  "ffbfffffff9fbbbf9fbbbg28/bffffbbfdfffffdffafadffffffcfffa98fababffbff9g18/9ff7dbbf3fbf",
  "9f2fag33/aafdfffecdg12/dffeed9ff3dbg432/afafcf1fffdfffffff3ff7ffffffff9fbbffffffff0f2f",
  "eg33/aacf0fffcfffffff9ffaef8fffef8fb385g12/bfbffffff7df1f33ffffffff3f3fb7g26/26a7ffaa8",
  "50faf85ffffffdg14/3df5fffdfffffff5ff7dfffffffdff3ff1ff3g29/bg11/adg13/9ffad9g10/c5ffff",
  "dfffffffdfffdf7ffff7dfffffdffeefefffeg22/7f7fff6e5fffecdg26/bf95g21/7f7ffbfbfffbbbfffb",
  "fd1g20/bbf7ffb3bdfffb91ffbf95fffffffffbb9ffb397fff3affffff3ffffffff77bfffffffffbfbffff",
  "aafff6fa3g21/bffffeaefffbbb3ffag12/bfbff22a7g135/7ff5ff3ff5ffaffcg26/3g14/6g14/affffff",
  "ff5fb3g14/5ff7ff9fffdf7f77ff5ff3bf5f3f9g28/bbg25/dfff9fffbffdffffabffffffffbfbffffffff",
  "fbbbfffafafffbff9g20/abffffabfdffefedffffag10/bf9ffafabffe7ffffffb3ffffffffb7bffffff3f",
  "fb3bfffa2ffffafbg24/7ffb6ffffeab3fffff7fffffffffefffff2bf"]

/-- Packed bitset 25 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask25 : Nat := sunMask% [
  "fffb8g34/ag35/ebffffa8g27/eff3dg35/0feff7g35/bafeg26/99g22/7fffffffffeff0ffffdg27/efff",
  "ffef90g22/bffffeg17/bg15/bg35/bffffffffdffafag17/bbg24/dff7dg45/aafffffecg19/dff3dg435",
  "/afcf9g14/7g20/0g38/acf0fffcg22/3f5g14/bffffff7g14/3f3ff7g26/afffffaafd0g26/7dfdg32/3g",
  "41/bdg29/c5g18/7ffff7fffffffffeefeg32/6fdffffcdg26/bfb7g23/7ffffffffbbbfffbff7g27/7fff",
  "ffbbbffbfbg15/b7f7fff3ag34/aaffffff7g27/affffbfbbg20/33b7g135/7g11/ag44/7g25/b3g20/dff",
  "fdg10/3bf7f3g30/bbg25/dfff9fffbffdg14/bg19/ag27/afffffabfdffefedffffag21/e7g16/b7g16/a",
  "7ffffag29/b6fffffag23/bff"]

/-- Packed bitset 26 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask26 : Nat := sunMask% [
  "g10/d7g28/bffffff7g23/7ffffbg12/7g16/d7fffff7cffff7ffffffdg23/8ffffbg36/eg11/bffefbg16",
  "/e7ffffff9fff9f7g14/eef8fffa1g23/7ffffefffffff4fffeg10/eabg107/9fffffbg24/dff7dg11/ag5",
  "5/dfffef9ff3dg439/1fffdg31/0fffeg37/4fffcg10/eef9g23/bfffffffffdg13/3fffbg29/afffffff4",
  "fffcfffffffdg17/5fffdg85/9g15/e7g33/eefffffeg24/7fffff7g35/7g21/7g18/dg24/7g28/b9fff7b",
  "7fff7eg16/7bg17/bfffffbg58/3bg136/7g11/eg44/6g14/effffffff7g17/5fffffdfffdg11/bg61/dff",
  "f9g41/ag60/9fffffffff7fffffff7fffffffff7g17/6ffffffbg24/7g17/7g15/3bf"]

/-- Packed bitset 27 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask27 : Nat := sunMask% [
  "fffbg42/dg28/bg12/dg24/3dg11/dg23/8g41/ag11/bffffbffffff8ffbf9g18/9g14/eff0ffffdg27/ef",
  "fffffff0g14/afbfffff7cg17/bg58/dg23/9fffffbg24/dff7dg11/eg34/ag20/dffeef9ff3dg439/9fff",
  "dg31/0fffeg37/0fffcfffffffdffeef8fffefdffbdg13/bfffffffffdg13/3g41/1fffdfffffffdg17/dg",
  "32/7g56/bffeg12/e5g33/eefefffeg22/7f7fff6f5g34/d5g21/7g43/7g27/bf9fff7f7ffffeg42/7g59/",
  "7g135/7g11/eg29/7g14/7g14/eg26/dfffff9fffdg73/dfffdffffffdg71/dg23/9fffffbfff7g17/7g17",
  "/7g35/6g29/2ff"]

/-- Packed bitset 28 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask28 : Nat := sunMask% [
  "g10/dg11/bg17/afffffc7g23/7ffffbg12/7g16/d7fffbf3g36/8g41/ag11/bffbfbg11/b4g32/eff0fff",
  "fdg23/7g12/0ffff7fffffffffefbfffff3ffffeg28/bbfbfffbg47/ag18/bg24/dff7dfffffbfbfffbg55",
  "/dfffeddff3dbg436/ef5fffdg22/bffffffff0fffeg37/0fffcg10/eefdffffffff3g14/bffffffff7dg1",
  "3/3fffbg37/0fff8fffffffdg17/5fffdg25/3g59/9fffd9g10/e7ffffdfffffffdfffdf7g14/eefffffeg",
  "24/7fffff7g34/b7g21/7ffffffbg36/7g27/bbbfff3f7fff3ag16/7bg11/bfffffafffffag29/eg28/3bg",
  "136/7fffff3fffffaffeg41/6g14/bg11/bg14/5ff7ffdfffdffff7fffff3bf7fffbg29/bg25/dfff9g34/",
  "bffffffaffffffdg40/ag10/bf9fffffffff7g17/7g11/3fffff2g31/7g17/7g15/bff"]

/-- Packed bitset 29 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask29 : Nat := sunMask% [
  "fffff77fffd5bffffbbfffbg17/bf7fffffbg22/7g17/7g12/3ffff3g18/dffdg17/6ffffffff9ff9g17/7",
  "f7g12/eg11/bffffbg15/cf7effebf1ffd9f7g14/effcfffb1ffff99g15/df7fffff7ffffff5fffdg10/eb",
  "bffffffeg83/eg11/9ffff9fffffbg15/dffdffd9ffff5dg11/bfffffffdffddg43/dffdffbff3g329/7f7",
  "fffbf39fffb9g21/7bfffffff9ff9d9g22/bg28/bb3ffffff5ff8df9fffdg25/cfffffbg35/5fffdg19/7g",
  "15/dfbg23/7fffbfbg27/bg11/dfffffffdfffdg13/5fffdd9fffd91fffdg19/7ffff9g48/9g26/edg22/e",
  "ffdfffdfbg20/7g14/5fffdfffffffafffdg22/bbbfffffffff7g12/bfffffdfffffddg15/7g35/3bffff7",
  "g11/dg11/dg41/dg35/2g122/dff9ff3ffffffff7g11/effcg26/7g14/6g14/effbg130/9g22/bffffffdf",
  "ffbbg46/df9fffffffff7fffffaf3fffabbg21/6ffffffb3g23/7ffffbg12/7fffffffffefffff2bf"]

/-- Packed bitset 30 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask30 : Nat := sunMask% [
  "fffff7ffffddg59/7g17/7g17/7g18/dg65/eg11/bg29/1fff9f7g17/dfffb5g23/7g12/5g15/bg103/9ff",
  "ffdg33/7dg11/bg55/dffffffff3g329/7g103/7ffffff5fffdg31/cg41/5fffdg37/bg23/7fffbg29/bg1",
  "1/dfffffffdg17/5fffddbg83/9g26/eg23/eg83/bbg10/7g18/dg58/3bffff7g101/3g128/7ffffffff7g",
  "11/effcg26/7g14/6g14/eg156/bffffffdg53/dfffffffff7g11/eg23/6g31/7g17/7g15/7ff"]

/-- Packed bitset 31 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask31 : Nat := sunMask% [
  "ffffff7fffffbfffffbg23/7g28/7g17/7g12/bg23/dg20/6g44/eg215/eg128/7g329/7ffffffffdg26/7",
  "g67/7ffffff5ffbffdg29/dg41/5g41/bg23/7g53/dg17/5ffffd9fffff1g23/7ffffdg75/eg23/eg44/5g",
  "11/ag26/bg89/bg107/bg128/3g20/effcg26/7g14/eg17/bg160/dg53/dg77/7g17/7g18/"]

/-- Packed bitset 32 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask32 : Nat := sunMask% [
  "g11/7bg35/bg22/7g17/7g12/bffff7g18/dg29/9g35/eg11/bg22/7g30/dffff5g21/df7fffff7ffffff5",
  "g119/9ffffdg111/3g329/7fffffbf7bg35/bffbg53/bf7ffffffdff9g32/dfffffbg35/dg41/bg23/7g53",
  "/dg17/5ffffdbfffff1g77/dg26/eg23/effdfffffbg20/7g14/5g11/ag26/bg89/7g107/ag128/3g20/ef",
  "fcg26/7g14/7g14/effbg164/bg47/dfdg53/7g23/7g17/7g18/"]

/-- Packed bitset 33 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask33 : Nat := sunMask% [
  "g10/ddg10/bg17/bg30/7g17/7g36/dg20/7g44/eg41/5fffdg19/dffff5g23/7fffff7ffffff5fffdg145",
  "/dg21/bg55/dffffffff3g329/7g35/7g67/7ffffff5ffbdg31/dg41/5g65/7fffbg41/dfffffffdfffdg1",
  "3/5fffddbg83/9g26/eg23/effffffdg49/bg26/bbg29/dg58/3bffff7g101/3g128/7g20/effcg41/eg17",
  "8/dg53/dfffffffff7fffffbfffffabg22/6ffffffbg24/7ffffbg12/7g15/bbf"]

/-- Packed bitset 34 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask34 : Nat := sunMask% [
  "bffff55fffd5bfffbbg24/5ffff3g23/7bfffbg11/d79g11/9fff91ffffffcffff3bfffbfdfffbg17/ag29",
  "/e7g12/efffe7bffff3bffffbffffff8fff99ffffe7ffffaf3fff9f1ffdf3fffffffffeef4fffa1fff9g17",
  "/cf7bffdadffffff5fffffbffff3fffeabffff95cg17/9g53/bffbfdg12/dffeff8ffff9fffbf9ffffffcg",
  "17/dff7dg11/ag31/bff3g14/9fffffcffeef9ff3dg325/eff3b3fffff3bfffbbffffffbff7g11/ebg10/b",
  "g17/7ffbffbffffffffeffff7bff6f3fffffffffbb3ffffff5fffcffffbg26/4fffeg23/ef7fffefffffff",
  "4fffcfffffff8ffeef8fffcffffb9g13/bffffffffddg13/7fffbffff9g24/afffffff5fffcf9ffdffdffd",
  "g14/5fffedbfffeb1g21/eg35/eg18/bbfffeg10/7e7fffffffffeefffffffbg14/eef6fffeg22/5f7fff5",
  "f5ffffff5fffd5ffffffafffeg11/95fffff1fffbbbfffffffff5g11/7bg10/7g19/7fffdfdg17/3ffffff",
  "fff7b7fff3ag11/efffffbg17/bffffff3g27/bg29/2ag127/3ffffffff7g11/effcg26/7g14/7fffffbff",
  "7fffffeffbg10/3ffffffbfffbf5fffff9fffd9g10/bffffff1g41/7fffff5dfffff9fff91fffffdffffef",
  "fffbfbffffbg17/ag10/bg23/dfdg17/dfffda9ffffe9ffffefffffebffffabg11/bg16/a3g23/7g17/7ff",
  "fff3ffffefffffaf"]

/-- Packed bitset 35 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask35 : Nat := sunMask% [
  "fffffdg65/7g17/7g17/7g11/bffffffdg52/7g12/eg11/bffffbffffff8ffffdg18/9ffdg11/eff4ffff5",
  "fff9g17/cfffffdffffffff5g14/effffffffcg17/9g53/bffffdg23/9fffffbg27/7g47/bg29/3g476/cg",
  "29/7g11/5g11/8ffeffeffffffffbg14/bffffffffdg14/7ffffffff9g44/dffdg119/7f7g33/eff6g28/7",
  "fff7f5ffffff5g28/7g21/5g11/7g31/7g33/7f7g47/3g195/7g11/eg29/7g29/eg13/3g12/dfffff9g22/",
  "1g54/dffff3fffffdg71/dg23/9fffffbg11/bg35/7g23/7g17/7g18/"]

/-- Packed bitset 36 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask36 : Nat := sunMask% [
  "fffffdg65/7bg16/7g17/7g18/dg65/effff7ffffffbg11/dffffdfffff7g30/dffff5g21/dfffffdfdfff",
  "fff5g23/cg71/bffbfdg18/8ffffdfffbg77/3g29/3g337/7g27/eg11/bg17/7ffbffbffffffffeffff7g1",
  "5/bf7ffffffdg35/cg41/dg17/ag23/bg23/7g53/dg17/5ffffdffffff1g92/7g11/eg23/effeg26/dffff",
  "f5ffffffff5g11/ag38/7g77/7g49/7g186/3ffffffff7g11/effcg26/7g29/eg121/dg95/dg53/7g23/7g",
  "17/7g18/"]

/-- Packed bitset 37 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask37 : Nat := sunMask% [
  "fffffdg65/7g17/7g36/dg65/effff7fffff7bg11/cg38/effcffffffff9g17/dfffffdffffffffdg14/ef",
  "fffffffcg17/9g53/bffffdg23/dfffbg107/7g476/cg41/dg11/8ffeffeg23/bg23/7ffffffff9g44/dff",
  "dg119/7g35/eff6g32/7ffffffff5g11/eg116/7g257/eg29/7g29/eg26/dg28/5g41/7fffff5dg10/7fff",
  "ffdg89/dfffffdg53/7g23/7g17/7fffff7g12/"]

/-- Packed bitset 38 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask38 : Nat := sunMask% [
  "fffffdffffd7g59/7ffffbg12/7g17/7g18/dg52/7g12/eg11/bffffbffffffcffffdfffff7g10/9f3g14/",
  "effcfffb1g23/7fffffdffffff5g14/ebbffffffcg17/bg56/bfdg18/cffff9fffbfbg27/7dg11/bg34/bg",
  "29/3g440/5fffdg31/cg41/5fffdg13/ag23/bg23/7fffbg29/bg11/dfffffffdg17/5g89/bg50/eg29/7f",
  "ffff7ffffffff5fffdg24/5g21/7g12/bg30/7fffffdg27/7b7fff7g18/bg17/bffffff3g27/bg29/2bg12",
  "7/7ffffffff7g11/effcg26/7g14/7g14/eg121/dg71/dg23/9g17/bg34/b3g23/7g17/7g16/bf"]

/-- Packed bitset 39 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask39 : Nat := sunMask% [
  "ffff77ffffdfffff7fffff1g11/3fffff3ffffff7g23/7ffffbg12/7g16/55g18/dg14/7fffff7ff8g41/a",
  "g11/bg21/6f6ffbf71fff5f7ffffffffaeffffeef9fff75g23/5ffffe7ffffff0fff47ffffffbg15/6ffff",
  "fff5ffe6dffffff5fff7ffffa2f3ffb3fcffffdg23/dg16/2fffffffbfffbddfff7dg15/bf7dff7ffdff7d",
  "fffff1fbfffag55/dfffef9ff35g328/7ffffffffdffe7dg15/75ffff77fcffffdg58/75ffffff0fff5f5f",
  "ff5g11/7ffffadfbffaff0fff6g37/0fff4fffffffefffef9ffbffffff6g11/0dbfffffffff5g11/ef3fff",
  "3g29/3fffffff0fff0fffffffdfffdg11/7f5fff4f9fff4dg16/4f3g59/9fffddg10/e7fffffffffe47dff",
  "fdg10/75ffffeefffff6dg23/5ffffe7g34/77fffffffffa37fffffffff7ffffff3g11/5g24/5ffff7g11/",
  "1g11/9dfff395fff76g10/e6ffff77ffff77fffffdfffff6fffff6g29/6g23/cffff35fffff775fff5ffff",
  "fff5fff5f7fff7ffff7fffff77f4fff4g30/7ffffff5g11/cfffddg18/dfffdf5fff5ffff7fffffa6ffffa",
  "ffeg41/6g35/2ffb3f5ff71fdfffdffffe7ffff23f0fff3g29/3g11/7g13/dfff1g17/edg15/bffffffaff",
  "ffffdg40/ag12/dfffffdfff77fffffbffffa37fff77ffff7fffff27ffff2ffffff3g24/7ffff3g12/7g15",
  "/bb7"]

/-- Packed bitset 40 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask40 : Nat := sunMask% [
  "g10/dg11/9g11/bfffffbffffff7g23/7ffffbg12/7g16/dg43/8g41/ag35/7g26/eefdffff5g23/7g12/4",
  "fffe7g22/eg29/bf3fffbg47/ag13/dg23/dfffffdff7dfffffffbfffbg61/9fffdg328/7g35/7ffdffffd",
  "g66/5fffdf5fffdg19/bfffff1fffeg37/1fffcg11/efdfffffffffeg11/8dbfffffffffdg13/3fffbg37/",
  "0fff8g11/dg13/5fffdf9fffcdg18/3g63/ddg10/e7g12/dfffdg16/eefffffeg24/7fffff7g45/bbg10/7",
  "ffffffbg53/bg16/3bffff7eg10/eeg23/efffffeg29/eg23/effff3ffffffff5g11/5fffdf7g17/4fffcg",
  "37/5g15/ddg18/dfffffdffffffff7g11/effeg41/6g35/3ffbff5fffdfdfffdg10/3ff5g59/dfffdg17/e",
  "dg22/affffffdg40/ag12/dfffffffff7ffffffbffffab7g15/3fffff2ffffffbg24/7ffffbg12/7g15/bb",
  "f"]

/-- Packed bitset 41 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask41 : Nat := sunMask% [
  "g10/dfffff7fffff7g11/3fffff3g30/7g17/7g16/5g19/dg14/7fffff7ffeg41/eg35/6fffff5fff5g10/",
  "effffffffdfff75g23/7fffff7ffffffcfff57g22/eg28/eag53/eg34/bffdg15/1fffffag59/eg343/dff",
  "f7dg15/75ffff77g66/5ffffff5fff5f5fff5g25/dg41/dfff7g23/6g11/4dg22/ef7fff3g37/cfff4g11/",
  "dg11/7f5fff5f9fff4dg16/4g65/dg11/eg10/e4g16/77ffffeffffff6dg23/7fffff7g34/7g10/a3g17/3",
  "g11/5g29/7g28/3bffff76g10/e6fffff7g17/6g64/37fffff7f5fff7fffffff7fff5g10/7fffff77f4fff",
  "4g30/7g22/ddg18/dfffff7g14/efffffeffeg41/eg148/dg29/dg53/dfffffdfff77fffffbffffa3g16/2",
  "7ffff6ffffff3g24/7ffffbg12/7g15/bbf"]

/-- Packed bitset 42 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask42 : Nat := sunMask% [
  "g10/dg11/bg17/bffffff7g23/7g17/7g16/d5g18/dg23/8g41/eg11/bg23/efffff1fffdf7g14/eff9fff",
  "f5g23/7g12/4ffff7g118/bdfffffdg18/dfffffdff7dg11/ag55/dfffef9ff3g329/7g35/7g67/5ffffff",
  "1fffdg31/4fffeg37/4fffcg23/eg11/efbg23/3fffbg29/bfffffff4fffcfffffffdfffdg13/5fffcfbff",
  "feg79/9ffffdg10/e7fffffffffeeg22/effffffeg24/7fffff7g35/7fffffffffbbg10/7g18/dg24/7g28",
  "/bffff3b7fff7eg10/eeg88/3g128/7ffffffff7g11/effeg41/6g171/affffffdg53/dfffffdfff7fffff",
  "fbffffabg22/6ffffffbg24/7ffffbg12/7g15/bbf"]

/-- Packed bitset 43 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask43 : Nat := sunMask% [
  "g10/dfffff7fffff7g11/3fffff3ffffff7g23/7g17/7g16/5g34/7ffffffffcg41/eg35/7g20/efffffff",
  "fdffff5g23/5g12/cfff77g22/efffffffdffe6g16/e2f3fff3fcg45/6g17/7g16/bffdg17/bfffbg65/dg",
  "341/7g22/77g65/75ffffff5fff5f5fff5g16/edfbfffffdfffeg37/dfff6g11/eg11/eg11/5dbg21/ef7g",
  "41/cfff6g11/dg13/5fff5f9fff4dg16/5f7g63/ddg10/e7fffffffffe4fdg15/5ffffeg31/5fffff7g45/",
  "b3g17/3g11/dg29/7g11/7g11/dffff39ffff7eg10/eefffff7g11/dfffff6fffffeg59/dg11/5g11/5g10",
  "/7ffffff7fffffcg53/ddg18/dfffdf5g14/e6ffffeffeg41/eg35/efffffdfffdg10/efffffaffcg63/dg",
  "17/edg29/dg40/eg12/dfffffdfff7ffffffbffffa37g15/27ffff2g31/7ffff3g12/7g15/bb7"]

/-- Packed bitset 44 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask44 : Nat := sunMask% [
  "e8a9fcc8ffc8g12/d1355ffffffff022ff4ff0405920f84022f4c8acca6024f0cfa8dcc8a8c8426f40f931",
  "fff8f8c8c8a8da23eff399fff9ffffff4d6ff5d1fff5g12/01fff11f6fff0feff1ddeffff57ff5ffffffc9",
  "fff98bfff1ff7fff9bfff9ffffff04a144baffeeffffff602c4491fd55fffffff0224700f0f4f120f4ffff",
  "ff88becc31204f00204f8fa8cc022f6ff131ffa8f8ccffffff4fe5648fffe8ffffff0f24609f3577ffffff",
  "ffaaebcff46f8feaf81f20628facfaaff8e89fbdfd8ff9e8ff2f62ff3ffffffce8ff62e2ffffff88ffcfff",
  "ffffffaecf9137dffffffff0226f00f25f0123ff333f7f88aecf20f24f012a4febbaef0fff4ff1b3ff89fa",
  "cf11335ffffd5fdfffdfffffff4f644fdf755fffffffff664f4ff4cf4f64ffffffffdfeccf7f644f4f644f",
  "cfeccfffffffff75fffffddfcff64f14a14f98ffd8ffffff902441d13555ffffffff22421ff0405120f011",
  "315998acc9b8a8c81f204cffffff122f40ff39ff9bffe81020c21fa1c0dfffdfffffff0f24409fbdddffff",
  "ffff32420ff0f00f20f99f28408facc8ff20404f20448facdf0f2ff0ff31ff9ff9df0f2043g108/03a1c09",
  "bffdbffffff036440g18/03f042fbe8f9032040dbacc8f32050072f448ff8c803ff40f333ff8bf8e88bffc",
  "a5fb155cfffdcffffff2f2455ffbdddffffffffaf560ff25f0f28f41f20f4ffffffff20540f2f548fa8dc0",
  "fff54fff1ff8ff8fc4f64f6ffffffccffecffffffe6666e91357dfffffff0276bffffff01e0f822a2fa88f",
  "ef8202068c8aaec88a8ff133ff9f131ffaafaef02206ec5e745fdffccg25/5664767f66f67e6ff676e66cd",
  "efcc6d664455664ccfefcc676f46ffffffcdfeccffffff10e141ffffc8ffffff102f409535f5ffffffff2a",
  "4af0ff60312ff09020c09cafc8313f51ffffff98a8c8133f59f9b9ff98f8c83232f209af61affffbffffff",
  "182f67g13/9ff738cff61092ff10faf698fafe928ff698daffd89aff91a2ff9fdffffdffffd082f73g114/",
  "cbffc8ffffffc72448d33f5dfffffff3265af3f7486324f8d3357fdbbdfb67266a43244fcfeccc6b2f6af3",
  "3fffcffcdc432f4af1a9c0g12/8dbcf8913d55ffffffff3243f1f0400120f1f1214f99acecffffff012444",
  "abaaea032f42f131ff8ffccf03f842cfb1f4afffeaffffffbf3d539f7d55fffffffff242cff466af22f28f",
  "20409fbddbaf20408f20f48fafcc8f2fcfff31ff8ff8cc8faf42c0a140ccffc8ffffff49a450d1b55dffff",
  "fff0a35248f04063a3f240b040d9bdd961f04062a6fec8e8d842af60f1b1ffccfcc8c0e04a"]

/-- Packed bitset 45 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask45 : Nat := sunMask% [
  "e8a9fcc8ffc8g12/d1355ffffffff022ff4ff0405120f04022f4c8acca6024f0cfa8dcc8a8c8426f40f131",
  "fff8f8c8c8a8da23eff399fff9ffffff456ff5917ff5g12/01fff11f6fff0f6ff1ddeffff57ff5ffffff89",
  "fff903fff1ff7fff9bfff9ffffff00a144baffeeffffff20244491f555fffffff0224700f0f4f120f4ffff",
  "ff88becc31204f00204f8fa8cc022f6ff131ffa8f8ccffffff4fe5648fffe8ffffff0f24609f3577ffffff",
  "ffaaeb4ff46f8feaf81f20628facfaaff8e89fbdfd8ff9e8ff2f62ff3ffffffce8ff6262ffffff88ffcfff",
  "ffffffaecf91375ffffffff0226f00f25f0123ff333f7f88aecf20f24f01224fabbaef0fff4ff133ff89fa",
  "cf11335ffff55fdfffdfffffff4f644fdf755fffffffff664f4ff44f4f64ffffffffdfeccf7f644f4f644f",
  "cfeccfffffffff75fffffddf4ff64f10a14f98ffd8ffffff102441913555ffffffff22421ff0401120f011",
  "315198acc9b8a8c81f2044ffffff122f40ff31ff9bffe81020421fa140dfffdfffffff0f24409fbdddffff",
  "ffff32420ff0f00f20f11f20408facc8ff20400f20448facdf0f2ff0ff31ff9ff9df0f2043g108/03a1409",
  "bffdbffffff036440g18/03f042fbe8f90320409bacc8f32050032f448ff8c803ff40f333ff8bf8e88bffc",
  "a1fb155cfffdcffffff2f2455ffbdddffffffff2f560ff25f0f20f41f20f4ffffffff20540f2f548fa8dc0",
  "fff54fff1ff8ff8fc4f64f6ffffffccffecffffff66666e91357dfffffff0276bffffff0160f82222fa88f",
  "ef820206888aaec88a8ff133ff9f131ffaafaef02206e45e745fdffccg25/5664767f6676766ff676666cd",
  "efcc656644556644cfefcc676f46ffffffcdfeccffffff10e141ffffc8ffffff102f409135f5ffffffff22",
  "42f0ff60312ff010204098afc8313f51ffffff98a8c8133f51f9b9ff98f8c83232f209af61affffbffffff",
  "182f67g13/9ff7308ff61092ff10f2f618fafe928ff618daffd89aff91a2ff1fdffffdffffd082f73g114/",
  "cbffc8ffffff432448d33f5dfffffff3265af3f7486324f853357fdbbdfb63266a43244fcfeccc632f6af3",
  "3fffcffcdc432f4af1a140g12/89bcf8913555ffffffff3243f1f0400120f1f1214f99acecffffff012444",
  "abaaea032f42f131ff8ffccf03f0428fb1f4afffeaffffffbf35539f7555fffffffff242cff466af22f28f",
  "20409fbddbaf20408f20f48fafcc8f2f4fff31ff8ff8cc8f2f4240a140c8ffc8ffffff41a450d1b555ffff",
  "fff0a35240f04063a3f240b040d9bdd961f04062a6f6c8e8d842af60f1b1ffccfcc840e042"]

/-- Packed bitset 46 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask46 : Nat := sunMask% [
  "eg23/d7ffdg13/dffffffff7ffe6f6ffcaffcfeg12/8facfc2ffeg19/2feff7g12/4feff5f7fff5g12/1ff",
  "ff3ff7fffcfeffddg17/cffff9cg23/4fe7f5g18/d7fff5ffffffffe6f71bfbfff777ffffffff8ffffdfbb",
  "fffffffff8feafd4fag21/6feffcg32/eg17/6ffefffffeg12/effffdg44/efffdfffdg10/2ff3ffbffff7",
  "7ff7f7fff8fbfffbg11/effaef4fffeg13/5fffdg19/7fffcfff7g11/77fffffdfffffdg12/cfffefeffff",
  "fffefefcg19/efffcg111/ag17/aff8g14/3ff2fffff1ff3fffff6ff4ffbff8g20/bff0g14/3g111/6fa7c",
  "g13/cfefcg19/5bf9fffbffff4765cfdbbfcg19/c3ffeg23/ddg12/afbfdfffffddffffffffbffedffbg32",
  "/bffbfcdffffeg12/effffeg22/efdffffdfffffffff7fbfffffff3f1ff66f6ff8afffdaeffefffffff9bf",
  "bffdbfff9g13/2ffffffe7eg33/66f7g12/6f6ee6cfffceefefefffffffefefef6fefeg19/32f7f7g12/3f",
  "aff2g14/bafaf3fffbf3bfffffffffbfbffbg13/afaff7fbg15/72bff2ffffe5g43/bbfffffffedfffffdf",
  "fffeffffffffbfffbffbff9g13/bbff7g126/dfffddf77g11/27fef3fffbf33fffd7f5ffdfffffffffefff",
  "ffffdfffddg18/6f7fcef3g16/bfffffd7ffdfffffffff7ffff3fffffbfffff5f7df9bg19/bffdg17/d3ff",
  "dg217/"]

/-- Packed bitset 47 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask47 : Nat := sunMask% [
  "g25/7g87/7g12/7g23/3ffff3g35/bg48/dg35/dg17/dg161/dfffdg25/7f7fffbg41/5fffdg23/dg22/df",
  "ffffdg12/dg17/dg23/dg147/7ff7fffff7ffffffff7ff7g44/7g129/dg23/7bfbfffbfffff7ffffdbbfdg",
  "19/dg27/dg13/bfbfffffffdg16/bg32/bfffffdg64/bg18/9fffffbg11/dfffffdg18/7g42/7ff7g14/7f",
  "f7ffffdg44/7fff7g12/3ffff3g17/bf3fffbfbg34/7g17/73fffffffff7g43/bbg28/bfffbg19/bbg129/",
  "dfffffff7g11/7ffff3fffbfbbffff7ffffdg17/dg30/3g22/d7ffdg14/3fffffbfffff5fffffbg40/d3ff",
  "dg217/"]

/-- Packed bitset 48 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask48 : Nat := sunMask% [
  "eg23/d7ffdg13/dg17/eeffcfeg12/cffcfc2ffeg19/2feg15/dffffdf7fffdg12/1ffff3ff7g27/cffffd",
  "eg23/cg23/dffffdfffffffffeff9bg16/affffdfbbfffffffffcffefdcfbg21/6feg35/eg44/dg48/dfff",
  "dg37/bg11/efffffcfffeg13/dfffdg433/7fbg15/dg23/5bfbfffbg11/bffcg19/d3g26/dg13/bfbfffff",
  "ffdg13/dffbg38/dg47/dffffdg11/bfffffff3g10/bffffdag11/dg24/2ffffffefeg34/eg24/ceg12/ef",
  "ffef6fefeg19/b2g16/7fbffbg17/af3fffbf3bg28/efeff7fbg17/bff3ffffeg44/bbg52/bbff7g126/df",
  "fffdf7g12/6ffef3fffbfb3g27/dffffdg18/ef7ffef3g16/bfffffd7ffdfffffffff7ffff3fffffbg11/b",
  "g40/d3ffdg217/"]

/-- Packed bitset 49 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask49 : Nat := sunMask% [
  "g25/7g29/7fffffbg64/7ffffff7fff7g12/7ffff3ff7g81/dg17/9bg16/bffffffbg10/dg161/dfffdg25",
  "/7f7fffffffffbg17/dg17/5fffdg19/7fffdg15/7ffffffdfffffdg12/dg17/dg23/dg129/bffbg17/bff",
  "fffbffbg53/bg129/dfffdg19/7bfbfffbg11/bbfdg19/dg27/dg15/bfdfffffdg13/dffbg38/dg64/bfff",
  "ffffbffff77ffffbbffffbg11/dfffffdg18/3g45/7g14/7ff7ffffdg44/3g16/7ffffbg17/bf3fffbf3g3",
  "4/7g17/73g53/bbg52/bbg129/dffffff7g12/7ffff3fffbfb3fffd7fdg20/dg25/7ffff3g22/d7ffdg14/",
  "3fffffbfffff7ffdffbg22/dg17/d3ffdg217/"]

/-- Packed bitset 50 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask50 : Nat := sunMask% [
  "g25/7ffdg56/3g27/7g12/5ffffdf7fffdg12/1ffff7ff7fffdffffdg18/dffff9g29/dg18/dg17/9bg16/",
  "9ffffdg12/9ffffddfbg26/dg77/dg48/dfffdg25/7f7fff9fbg39/5fffdg240/dg14/7ff7fffff5ff7fff",
  "ff7ff5fffffdg23/dg14/7g129/dg23/5bf9fffbg10/dbbg21/d3g40/bfbffffffffdg15/bg32/bffbfddg",
  "47/dffffdg11/bfffffffffdffffffff9ffffdbg11/9ffbg21/7g42/7ff7g14/7ff7g49/3fff7g14/bffbg",
  "17/bf3fffff3bg11/bffbg13/bffffffbg16/3bff3fffff7g43/bbg28/bfffbffbg16/bbff7g126/dffffd",
  "g14/7ffff3fffff33fffd7ffffdg17/dffffdg18/7f7ffff3g22/d7ffdfffffffff7ffff3fffffbfffff5f",
  "fdffbg40/d3ffdg217/"]

/-- Packed bitset 51 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask51 : Nat := sunMask% [
  "fffbfdg31/377ff7fffd1fbfbfffffffff9ffdbf7f7ffdff9fdffffff537fd3ff3dfffffffff9ffdbg18/d",
  "ffffff3g16/0ffff3ff7g10/dfffff7g16/abfff3ff7fffbbfffbffffff8ef9ccg13/bffdffffffdffffff",
  "fefeef8ffffdfffdffffffffbaffccffffffcffcefffffff8affeffffffffafafeffffffcg17/9fbg17/bf",
  "fbg18/ag11/9ffffdffffffffeg14/8fffffag24/d7ffdffffffffe2feg31/27g10/0fffcff7bfffcfffff",
  "dfbfdg433/53ffdg13/b37fdg19/0fffcg14/bffcfffe6ff47ffefffffff93ffdfffffff8bfaffebffcfff",
  "b9dg13/bfbfffffbfdg13/1fffdfff39g32/1fffdffffdffdff9ffff6g22/7ffffdffffdfffffffeffefff",
  "fffff7g10/aefff8f7ffefceffeeffffff57fff9f7g10/cfffeeffe7eg34/eef6fffeg17/ceffffffdff6e",
  "cffffff7f6fcfffffffcffffcfffffff3fff3g20/bg11/bg10/5g11/dffd9f7g17/bffdg15/b7f3fbafe3g",
  "14/3g16/bfff3fffffffbbg13/eg20/a6ffbg13/b3ff7g127/73ffff33g10/b2eg10/35fffffffffbfffff",
  "7e7g21/33fffdffcfff76ffff3bff3g12/ddbfff9fbfddffffffff3ff7ffffd1f33fffffffffbffffdg25/",
  "57fffdfffffdfffd3ffbffcg14/bg20/effffffffbg14/bg11/dffffffffeg14/cfffffac5efc5g12/5dff",
  "dff7ffddfffffff4eff6cfffedf7g11/dffddf7ffeff6fffeffffff4efffff5ffffccfffeefefcf"]

/-- Packed bitset 52 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask52 : Nat := sunMask% [
  "fffbg33/3g26/dff7fffffff9ffffffffd3ffdg44/7g16/1ffff7g19/7g16/eg11/bffffbffffffcffffcg",
  "23/dfffffffffeffdffffdg12/bffffcffffffcffcffffffffcg14/affffffffcg59/eg11/9g28/9fffffa",
  "g24/dfffdfffffffff3g33/2g11/4fffcfffffffcfffffdfffdg433/73g40/5g18/bffcfffefffc7g10/d3",
  "ffdg10/ag10/bbdg23/dg13/1fffffff3g33/5fffdffffdg10/7g27/dffffdfffffffeg11/7g10/aefff8f",
  "fffffcg18/7g15/effe7eg34/eff7g21/ceffffffdff6ffffffff7fefcfffffffdffffdfffffff3fff3g32",
  "/bg10/5g17/7g20/dg15/b7f3ffffe7g31/bg11/bbg52/bbff7g133/3g12/2eg10/35fffffffffbfffff7e",
  "g22/37fffdffcffff7ffff3g22/9fffdfffffffff7g10/3g10/bg31/7fffdfffffdfffdg217/"]

/-- Packed bitset 53 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask53 : Nat := sunMask% [
  "fffbg45/bfbg15/7fffffff9fffffffff7fffffffdfffffffff9g46/4g24/7g16/eg11/bbg10/8efdg35/e",
  "ffcffffffffdg23/cffffffffdg12/afaffffffffcg71/bg60/7g11/e3g34/7g508/4g25/efff7g11/dg11",
  "/cffag10/b9g22/bg15/7fffffff79g32/5ffffffffdffdffdg45/eg11/7g17/7g23/7g18/e7g35/eff6g3",
  "2/6ffffffff7f7fffffffffeg12/3g47/5g17/7g37/7fffbg35/bg65/bg137/73g11/2eg10/75g16/eg22/",
  "37ffffffefff7fffffbg36/7g10/3g42/7fffdg13/bg83/eg22/deg35/eg34/eg17/dg16/"]

/-- Packed bitset 54 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask54 : Nat := sunMask% [
  "fffbg57/bfffff7fffffff9g74/5g24/7g16/eg23/cg38/effdg17/bg11/cffcffffffffdg12/afaffffff",
  "ffcg59/eg11/9g107/7g11/5g11/dg485/5g18/bffffffefffe7g10/dg14/ag10/bbg22/bg15/7fffffff3",
  "bg32/7ffffffffdfffffbg57/7g10/beg10/dg11/5ffffff7g18/e7g35/eff7g29/dff6ffffffff7feffff",
  "fffffeg12/3g47/5g17/7g37/7ffffeg100/bg137/7g12/2eg10/35g15/7eg22/37fffdffcfffffffffbg3",
  "6/7g10/3g10/bg31/7fffdg227/"]

/-- Packed bitset 55 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask55 : Nat := sunMask% [
  "fffbg33/3f7fffffffffbfbg15/7f7fffff9fffffffff3ffdg37/dg23/4ffff3g19/7g16/affff7ffffffb",
  "ffffbffffffcffffdg33/effcffffdg27/cffffffff8ag11/afaffffffffcg17/9g19/bg33/bffffdfffff",
  "fffeg14/9fffffbg24/dfffdfffffffff2g33/bg11/dfffefffbfffdfffffdfffdg475/4g25/eg15/9fffd",
  "fffffff9ffag10/bbdg13/bfbfffffffdg13/7fffffff39g32/1fffdffffdffdg30/7g17/eg11/7g17/7g2",
  "3/7g18/e7eg34/eef6g32/6fdffffff7fffdg20/3fff7g32/bg10/5g17/7g20/dg15/b7f7fbffeg15/3g16",
  "/bg12/bg34/aeg16/b3ff7g127/7bffff7g12/2eg10/35g16/e7g21/33ffffffcffff6ffffbbg15/ddffff",
  "9fffdfffffffff3g10/33g40/77fffdfffffdfffdfffbffdg14/bg29/bg26/dffffffffeg14/dfffffbfde",
  "fcg23/dfffffffffeg46/eg18/efcf"]

/-- Packed bitset 56 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask56 : Nat := sunMask% [
  "e9ag21/d17f7g17/7g13/eabdeff3afffeff9fffcefefcfff6fff7ffffcfdg33/5g16/1fffff3g18/7g10/",
  "efffffdg11/bg11/cg23/dg14/aff9ffbg14/bffefffbffffcff8ffcffcffdg14/8ffffffff6g37/eaffff",
  "fd7ffffbg11/dffbfffffbffffffffdg17/cfffff7g26/dfffdg37/3fff7f6fffffefffff4fff4fffffff8",
  "fffffdf3f5fffff5g19/df7f5fffffffff7f7f5ffdfffffdg14/7fff7f6fff7fcfedcg10/5ffffffffcfff",
  "4fffbf5g19/df3f7fffffffff227f1ff97f7f31ffffffffbfbfcfbfafff1ff05fffffff7fef6fff79fffff",
  "fffdf37ff9fag21/9fbg11/b6ff1ffdff3fbfffffffffbffdffffffff5ff4ffdffcff7feffffff5fffffff",
  "fdfb6g110/73bg39/5ffb7ffbfbfffffffffbbfcff3bf7fcfff5fffffffdfff5ffbfffffffag10/bfdg21/",
  "bfdg11/7f1ffb7fff7g21/2fffffffffdf5fff5ffff9fffffeffff7eg26/93ff7g19/33g10/aaffffafffe",
  "fcfffffdfffffdffffff3g10/e2ffffffef6g34/67f7fff7f7ff7g12/cf6fff6f5ff65fefffef6fef4ffff",
  "fffcg11/b2ff6g33/afffffff7ff1bg16/3bf7fffffffdcfcff5fff5fffffffdcfcffffb6ff6fffeg44/bb",
  "g11/bfffffffffefffffffeg22/bbg136/33g11/2fffffffff7f35g15/7efffffffffcffefffffffff3fff",
  "fdffcfff77ffff3g22/d3ff5g19/b3g10/bg23/dg11/dfffffd3ff5g217/"]

/-- Packed bitset 57 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask57 : Nat := sunMask% [
  "ffbg21/d37f7g32/bffffffbg10/dffffdg12/dfdg33/7g16/5g41/dg11/bg11/dg23/dg14/bff9g17/bff",
  "ffffbg10/dffdffdg14/bffffffff7g45/7g85/dfffdg37/bg17/dg11/bfffffdfffdg27/7f7fffffffff7",
  "f7f7ffdfffffdg29/ddg23/5g111/bg35/bg11/bg53/bg111/73bg39/7ffbfffbfbfffffffffbffdg19/df",
  "ff7g10/bg10/bfdg21/bfdg13/dg39/dfdg48/bff7g20/3g11/bg16/dfffffdg18/3ffffffff7g34/77g23",
  "/dg19/7fff7g20/3ff7g33/bfffffff7ff1bg27/ddfdff5fff7ffffffffdfdffffbg52/bbg52/bbg136/3g",
  "12/3g11/3g27/dg20/dffff7ffff3g22/d3ff5g20/bg10/bg23/dg17/d3ff5g217/"]

/-- Packed bitset 58 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask58 : Nat := sunMask% [
  "ffbg22/77g34/bfffff7g24/7g40/7g16/3g24/7g28/bg11/eg38/ag20/bg11/effeg23/affffffffeg37/",
  "eag11/bg20/bg107/7g15/eg45/7g11/7fff7g29/6g33/eg39/66ff7fffffff7g24/eg16/7g273/7ffbg15",
  "/bffefffffffeg26/ag10/bg23/bg15/bfffffff7g106/7g10/aaffffffffeg20/3g18/eg36/eff7g32/6g",
  "10/efffffffffeg12/bg47/7g62/eg44/bbg52/bg137/3g12/2g11/37g15/7eg22/3fffffffefffffffffb",
  "g47/3g10/bg263/"]

/-- Packed bitset 59 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask59 : Nat := sunMask% [
  "fbbg22/77g34/bfffff7g65/7g16/3fffff3g18/7g28/bg11/eg38/afffffbg14/bg11/effeg23/affffff",
  "ffeg37/eg141/7g15/eg15/3g29/7g11/7fff7g29/6g33/efffbg35/22ffbffbffff3fffffffffbfffffff",
  "efffbffag10/eg17/3g261/7ffbg18/efffffffeg26/ag10/bg23/bg15/bg90/7g22/77g10/eaffffffffe",
  "g39/eg36/eff7fffff7g26/6g10/eg22/bg47/3g58/efffeg44/bbg21/eg30/bbg136/3g12/2g11/3g16/7",
  "eg30/efff77ffffbg47/bg10/bg42/3g220/"]

/-- Packed bitset 60 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask60 : Nat := sunMask% [
  "g25/7g35/bg13/dffffffffdg48/7g16/1g24/7g28/bg11/cg23/dg14/effdg17/bg11/cffcffffffffdg1",
  "4/affffffffeg37/eg93/dfffdg43/6g11/4fffcfffffffcfffffdfffdg39/7fff7ffffffffdg50/efffeg",
  "325/73g40/5ffbfffbg11/bffcfffffffcfffdfffffffdfffdg10/ag10/bfdg23/dg13/1ffbffff7g21/2g",
  "11/5g19/7g52/3g10/aag10/dg11/dg25/efeg34/eg24/cfffffffdff6dfffffff7fefcfffffffcg12/3g3",
  "6/bg10/5g17/7g20/dg15/bfffffffeg44/bbg52/bbg136/3g12/2g11/35g15/7eg27/dffcffff7ffff3g2",
  "2/dbffdg20/bg10/bg35/dfffffd3ffdg217/"]

/-- Packed bitset 61 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask61 : Nat := sunMask% [
  "effbg33/0faffcff5fff9f3ff60f2ffceffef60f6ffcff8fff8facf42ffcg19/afeff3g12/ddfffff7fffd",
  "g12/0ffff5ff7fffafeff9fffffff5g10/cffff9ag11/bffff9ffffff4ff7f4g18/d7fdf7fffffffe76ff0",
  "afffdf373ffffffff8afffc33f3ff0374ff8fbefc02bfffffffffaafafcffffff4fefeg13/1fbg17/afeg1",
  "3/1f2fea8fffffbfffff9fbfff8fffe8ffafeag10/e8ff6feag24/d7f7dffffffff522g14/373fff8effef",
  "35ffff25aaffeffeef2fffcfffffff8ffacfd5f3dg433/03afcg13/13f5g20/0bf5fffbffff4764cfdbffe",
  "fffa2ff472fffaffacf03ffcffffffffbfaefffffffffb3d5g12/bfbffffffdddg12/2ff7ffff3fff9fbdg",
  "14/0faffeafaadc0fffd6ffffffdfffffcf6ff6g19/7f7ffdff5fdfffffff0f7fffffffff1f5ffa2f2fa8f",
  "fffc20f2ffc9fffc99fbg21/2f0eef5e7c5g31/deecf67f7fff7f7ff676eeecfffee7ff7ff5566fcefffcc",
  "67efc6ffffffddfffdffffffb2efe3g12/3fbffff7f7f7ffffffffbaeff2fff7f77fffffffffbeffea77g1",
  "0/bafaeb3fbffbffffffbafaeaff36f3ffffeg15/bg16/bg11/bbg29/bffbfabffbg13/a3ff3g126/d7fff",
  "ff7fffdffffffff26fff3f7fff335ffd335ffdbfffbf7a6fff36fffdffffd7bbffbffffffdffcfcef6ffaf",
  "3bbg14/9dbdffdffddfffffffff33dff3fffff931fff135df9bg10/9ffdffbbbbg20/d3f9dfffbffcg14/b",
  "ddffffdddfffffffffacffffdffffbbffffffdffffffbffaaffffa8fdffefccffafcg10/8cfffafcac0a3g",
  "14/59b7ffd7g12/a3ffc8ffffffb3ff40b6ffdbffff71f3ff63b6ffc8eaff42g10/dcffffe0e2ff"]

/-- Packed bitset 62 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask62 : Nat := sunMask% [
  "fffbg33/2fafffff7fffffffff6f6fffeffeffffefffffffff8facff2g24/eff7g19/7fffdg12/0ffff7ff",
  "ffffefeffdg18/cffff9eg26/7f5g18/dffff7fffffffef6ff0afffdg12/8afffdfbfbffffffff8fbefd4f",
  "bg23/eg53/6feeg18/efffedg22/eeg24/dfffdfffffffff62g14/7f7fff8g17/effeeg19/dff7dg435/bf",
  "dg13/b7f7g20/1bf7g14/dbg22/d3g25/bfdg12/bfbffffffffdg12/eg35/bfaafcdg17/efeffeg19/7f7f",
  "fdffffdfffffffaf7g20/9ffffdaefaffffffff9bg23/2f6fef7e7eg34/effeg11/676eeeefffeeg12/eff",
  "fefe7efeg20/2ffe7g14/bffffffff7fffffffffefff3fff7g17/bg13/afeefffbg17/b6f3ffffeg32/bg4",
  "2/bffbffbg16/b3ff7g127/7fffff7g12/67fff3f7ffffffffd7f7ffdffffffffeffffffffdg23/ef6ffff",
  "3g16/bfffffdfffdg14/3g11/5f7dffbg40/d3ffdffffffcg23/dfffffffffeg40/efecffefeg15/efeeg1",
  "08/"]

/-- Packed bitset 63 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask63 : Nat := sunMask% [
  "fffbg33/1g11/bfbg15/7f7fffffbfffffffff3ffdg21/eff3g12/dffffff7g16/0ffff7g19/5g16/ag11/",
  "bffffbffffffcffffcg18/dffff7fffffffefeff0ffffdf3fbfffffffffafffcf7fffffffeffffffff0g12",
  "/afafeffffffcfeg15/9fbg17/bg21/ag25/efeag10/e8ffffeag24/dfffdfffffffff26g34/eaffffffff",
  "efffefffffffcffeefdff3dg433/43ffcg13/33f7g20/0bfffffbg11/bffefffeffff76fffffffff0bffcf",
  "fffffffbfaefffffffffbbdg13/bfbfffffffdg13/3g31/efffffffff1fffdg15/eg22/7f7g15/ef7fffff",
  "ffff7f7ffffffffbffffcf7f6g41/7e5g33/eef6g21/eefff7fffff6fcffffff7fffdg20/3fff7g23/7fff",
  "fffffbffff3fffff7g15/bf7g29/bfbfbffb7f7ffffeg15/bg16/bg11/bg35/afffbg13/b3ff7g127/7fff",
  "ff7g12/2efffbfffff3f7fffffffffbffffffe7g26/dffeffefeffff3bg15/ddbfffdfffdg14/3g16/bbg4",
  "0/dfffdfffbffcg14/bg44/bffffffffeffdg29/af0a3g15/9b7fff7g12/a7fff8fffffff3fffffffffbff",
  "fff5fffff3f6fffffffff2g17/8e2ff"]

/-- Packed bitset 64 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask64 : Nat := sunMask% [
  "effbg33/2g22/eeffeg14/8ffcfc2ffcg21/eff7g12/dffffff7fffdg12/1ffff5ff7g16/7g10/cffff9eg",
  "23/cffffdg18/dg12/efeff9ffffdg12/bafffdfbg10/9fbefdcg23/cfeg35/ag21/ag17/dffffdfffffbg",
  "16/eag24/dfffdfffffffff2g39/efffff6fffcg13/dfffdg433/6fag16/3g22/5bfffffbg11/bffefffag",
  "15/d3ffdg21/bbdg13/bfbfffffffdg13/3fffffff3g27/bfbbdf5fffdg15/6g22/7ffffdffffdfffffffa",
  "f7fffffffff3f5ffffffffaffffcf7g10/9bg23/2f5feffe7eg33/eeff7g21/eeg12/efffef7fefcg20/3f",
  "ff7g32/bffff3fffff7g17/7g11/bfbg22/b7f3ffffeg32/bg11/bbg32/bfffffbg13/bbff7g127/7fffff",
  "7g12/2ffffbfffff335g15/7efffffffffdg23/ef6ffff3g16/dfffffdfffdfffffffff7ffff3fffffbg10",
  "/bbg40/d3ffdffffffcg74/efffffeg20/eg108/"]

/-- Packed bitset 65 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask65 : Nat := sunMask% [
  "fffbg33/8fag21/effeffff6fffffafff8facffag22/afeff3g23/dg12/0ffff7g19/dg10/cffff9ag23/e",
  "ffffdg23/7fffffffefeff0ffffdg12/8afffd7bfbffff7eff8fbefd0fbg21/efefeg61/bfffffffbfffcf",
  "ffecffafeg17/eag24/dfffdffffffffd62g20/cfffefffffffffaaffeffeeg19/dff3dg433/2fafcg14/b",
  "f7g20/0bg16/dbg12/6fffffffff0bffcg22/3f5g14/bffffffffdg12/3g31/affeffaafc0g17/cfeffeg2",
  "1/7g15/8f7g20/9ffffda9faffffffff99g32/c5g33/eef6g17/cffffefff7fffff6feefffccg25/bfff7g",
  "23/7g13/bfff7g17/bg13/bfffbffbg17/b7f3ffffeg32/bg42/bffbffbg16/a3ff7g146/6efffbg16/dbf",
  "ffffff7fffbefffdfffff7g17/efeffffbbbg16/bfffdfffdg10/3fffbg17/bg40/dbffdfffbffcg14/bg1",
  "9/eg24/bffffffffebffffefecffffeg15/efeefaa3g15/bb7g16/e7fffag23/bf3fffbb6ffffeafffag17",
  "/ae2ff"]

/-- Packed bitset 66 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask66 : Nat := sunMask% [
  "ff42003f5f5f2ff3083f2202ffffff3ff22f3f020f2f0280fffaf82fa22a2f0601af2ff2ffaeafef8a8c2f",
  "12f23f331f2f0280bf1313fff220ffffff0fff284fa2264ff6643fe2ffffffff8f8aa8fffaa8ffffff4fc6",
  "64ffff20ffe3224f8a360f832f1f93bf0f8260dfdf7fff26500f0f4f4ff6fcfffffffff755ff666f9f8ecf",
  "0f0fc1fffec82f266fffffff0f8f60ff266a4f0ecd0f8642ffffff0f0640ff17f3ff0a21ff0f2f1ffa28ff",
  "fb334ffe649f4a2f1f0f2f9f4aa0fffaaa2ffa2affffff2f0f20ff3af64f4f64ff0a2a1f1b3fffffff9f1b",
  "73ffffffaf0f0f8fff20cf66f6cff644ffffff9f1f1f8f4290fffb88ffa22a8f0200ffffffffaaaacf2a04",
  "ffffff9f933f8f02009f1313ffaaaf8f9f8fffff8f8faa8feffeef9fca8f9f8a8f8f8a8ffffa8fffffff8f",
  "8e8fff8fafffeaffcfaacfffffffbfbbbf8f8a8f9ffb9fff5ff11f1fff1ff3f11f7ff35ff7f55f5fff1f13",
  "ff1f1bf1fffbfb3f33fb1ff3f11f3ff1ff77f75f1bf51f53fb1f13ffbf3ff39ff3f3g110/539f1f7f1f1ff",
  "331fffffffff7ffffffff1f571f1f57b1fffb993f733b1f53f31f5f3fff73f35f5fd51f57931f531fff53f",
  "f9f531bffaf8f4faf0f0ff20f2ff26ffff64f1f6a1f1f221f0f238ffffaafaf662f4f220f0f2f2fff622fc",
  "f2a0f0fa30f3f3f1fff666fdf331ffff2002f0f0ffff2008fa202fff6445f464f5f030f0f0a80fffa8afff",
  "fffff02021f0f2fff22f2ff0a050f020f9f9b9f4f0240bf3333ff02024f6f4f9ff3119fbb9f4ff6561f420",
  "f1f220g10/a883f222a9f8a88g12/ef8a8c4f0f0f1f135f0f0218fffffffff6444fff5f4ff6464ff6464ff",
  "6465fff4f5ff64f6ff6e6fffecf6ff66e4ff66f4fff64fff666cffeccffffff7ff77f4ffe4fdff757ffa32",
  "6fffffffffa22ffffff7ff7773fff3fffaaafafb2a2ffffeeefeeeeafbaeaffaf23ffa22f6fea262faf2a3",
  "ff3ffafefaabfb3b3ff02008f8f8fcffeec1f3313ffffff9fca8f1f020f0ff288fffac82f223a0f02009f9",
  "fb9ff62225f1b150ff2021f131f0f0200bf3337ff02080f0f0f2ff22a0f220a4ff66c1f420fffffff0f028",
  "8fffa88af23aa8f8a8a0f0f28ff222a6f1ffc0f022b3f131f0f02089f13fbfff2004fff0fcffaa84ff3124",
  "ff6547ff22f5ff21f6ff2a2fffa886ff22a4ffa004ffff0ffffff4ffe446ff6f67fff1fcffa88fffbbfff0",
  "a2fff0f2f0ff2ff0f220fcffecf7f464f1ff2ff0f038ffffecf2f62af0f020f0f0f6fff222f4f0aff0f024",
  "f3f131fffffff9f1f1ffff6f0ffffff1ff6201ff7625ff6fffff76f1ff62f1ff6e0fffef83ff72a1ffee09",
  "fff30fff6225ffe241ff6225ff7ff1ff731dfff77ff266fafafaf3ff2226f66667ff7773f622f3f226f3f2",
  "faffffbaa6f666f7f76e62fff22ff2222efbaae3f23223f333f3f2222bf3b33"]

/-- Packed bitset 67 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask67 : Nat := sunMask% [
  "ff42003f5f5f2ff3083f2202ffffff3ff22f3f020f2f0280fffaf82f222a2f06012f2ff2ffaeafef8a8c2f",
  "12f23f331f2f0280bf1313fff220ffffff0fff284fa2264ff6643fe2ffffffff8f8aa8fffaa8ffffff4fc6",
  "64ffff20ffe3224f8a360f832f1f93bf0f8260dfdf7fff26500f0f4f4ff6fcfffffffff755ff666f9f8ecf",
  "0f0fc1fffec82f266fffffff0f0f60ff266a4f0e4d0f0642ffffff0f0640ff17f3ff0a21ff0f2f1ffa28ff",
  "fb334ffe641f4a2f1f0f2f1f4aa0fffaaa2ffa2affffff2f0f20ff3af64f4f64ff0a2a1f1b3fffffff9f1b",
  "73ffffffaf0f0f8fff20cf66f6cff644ffffff9f1f1f8f4290fffb88ff222a8f0200ffffffffaaaacf2a04",
  "ffffff9f133f8f02009f1313ffaaaf8f9f8fffff8f8faa8feffeef9fca8f9f8a8f8f8a8ffffa8fffffff8f",
  "8e8fff8fafffeaffcfaacfffffffbfbbbf8f8a8f9ffb9fff5ff11f1fff1ff3f11f7ff35ff7f55f5fff1f13",
  "ff1f13f1fffbfb3f33fb1ff3f11f3ff1ff77f75f1bf51f53fb1f13ff3f3ff39ff3f3g110/531f1f7f1f1ff",
  "331fffffffff7ffffffff1f571f1f57b1fffb993f733b1f53f31f5f3fff73f35f5f551f57131f531fff53f",
  "f9f531bffaf8f4f2f0f0ff20f2ff26ffff64f1f621f1f221f0f238ffffaaf2f662f4f220f0f2f2fff622f4",
  "f2a0f0f230f3f3f1fff666fdf331ffff2002f0f0ffff2000f2202fff6445f464f5f030f0f0280fffa8afff",
  "fffff02021f0f2fff22f2ff0a050f020f9f9b9f4f0240bf3333ff02024f6f4f1ff3119fbb9f4ff6561f420",
  "f1f220g10/a883f222a9f8a88g12/ef8a8c4f0f0f1f135f0f0218fffffffff6444fff5f4ff6464ff6464ff",
  "6465fff4f5ff64f6ff6e6fffecf6ff66e4ff66f4fff64fff666cffeccffffff7ff77f4ff64fdff757ffa32",
  "6fffffffff222ffffff7ff7773fff3fffaaaf2fb2a2ffffeeefeeeeafbaeaffaf23ffa22f6fea262faf2a3",
  "ff3ffafefaabfb3b3ff02008f8f8fcffeec1f3313ffffff9fca8f1f020f0ff288fffac82f223a0f02009f9",
  "fb9ff62225f1b150ff2021f131f0f0200bf3337ff02080f0f0f2ff22a0f220a4ff66c1f420fffffff0f028",
  "8fffa882f232a8f8a8a0f0f28ff222a6f1ffc0f022b3f131f0f02089f13fbfff2004fff0fcffaa84ff3124",
  "ff6547ff22f5ff21f6ff2a2fffa886ff22a4ff2004ffff0ffffff4ffe446ff6f67fff1fcffa88fffbbfff0",
  "22fff0f2f0ff2ff0f220fcffecf7f464f1ff2ff0f038ffffecf2f622f0f020f0f0f6fff222f4f0aff0f024",
  "f3f131fffffff9f1f1ffff6f0ffffff1ff6201ff7625ff6fffff76f1ff62f1ff6e0fffef83ff72a1ff6601",
  "fff30fff6225ffe241ff6225ff7ff1ff731dfff77ff266fafafaf3ff2226f66667ff7773f622f3f226f3f2",
  "faffffbaa6f666f7f76662fff22ff2222efbaae3f23223f333f3f2222bf3333"]

/-- Packed bitset 68 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask68 : Nat := sunMask% [
  "g21/bbbg12/bfeaefffeefeffffffbffaafffefedfffffeffffbffffa8cg10/9fbfebfag11/eg16/afffff",
  "febfefffffffffdfeffeg14/cfecfffffeffffffff8ffeffcfefff9fbf9f8ff8ffffffffaeg28/efff9fce",
  "ffdg35/cf8eff8ffeffffffff8f8g11/8fag17/bfffffff9fffff9fdfbfdg15/ag15/bfffdfcfefffafaff",
  "f9fbg33/eefecfffdcg12/efeffcfffffffffeffefefecg26/dffffffffedfdfdg111/dg44/dfffffffffb",
  "fffffffdg14/9ffdbfdbffff9fffbfbg227/bf9g25/9fffff9ffbffdg32/bbfdffb9f9fff9fffbg18/bfbg",
  "17/bfffffddfdffffffbg35/bfbffffff9fdfffffdfffdfdbf9fffffffffebag16/bfeffeg11/eag17/aag",
  "28/ag12/ag10/cg17/efefffffdfffffdfffcfeg15/efffffffeg11/cfffcdg12/cfffffdfffffffbfbg34",
  "/eaffffeg18/eg11/bfffeebfffafefffffffffeg121/8ag14/bfbbfffffdffeg23/efafffcfeeffffffff",
  "bfbbff9ffcff9fbfff9f9fffafffffdg113/aabg15/efbfcffedfffefff9ffag16/eabfffffffeg25/bfbf",
  "ffffffdfffdffffffbg17/bdg11/9g10/dffffffbffffbfffffdg10/bfdfffbdg17/9ffffffffaeg26/bff",
  "fffbffeg16/effffffffeg12/efbafeffffffffbfffffefffffffff"]

/-- Packed bitset 69 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask69 : Nat := sunMask% [
  "g21/bg14/bfeaeg17/efffefedg15/ecdg14/eg31/effffffebfefffffffffdg19/cfecg20/efeffffffff",
  "feg11/aeg28/efff9fceffdg35/dffeg30/ag17/bfffffff9fffff9fdfbfdg35/dfffefffefag43/dfffdg",
  "73/dfdfdg156/dg17/dg17/dfffbg240/9g25/dffffffffbg38/dffb9fffffbg42/bg15/bg37/bg34/bg17",
  "/bffffeg11/eag47/ag23/dg25/dfffffdfffdg37/dfffddg18/dfffffffbfbg34/eaffffeg18/eg11/bff",
  "fffbfffbfeg131/8g17/bbffffffffeg23/efefffefeeg17/dffbfbg15/dg113/aabg15/efbfdfffdfffff",
  "ffdffag16/eeg44/dfffdg37/bg10/dg17/dg17/dg17/dg36/bffffffffeg16/eg24/ag16/efffffffff"]

/-- Packed bitset 70 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask70 : Nat := sunMask% [
  "g38/efffffeffeg10/bfffeffdfffffeffffbg24/eg11/eg23/ebfefffffffffdfeg17/cffcg14/8ffeffe",
  "fffffffffbfbffaffffffffeeg28/efffdfceffdg55/dg11/afag25/9fffff9fdfbfdg15/ag19/dfcfefff",
  "ag45/dfffdg73/dfffdg156/dg17/dg262/bg25/dfffffdffbffdg35/dffbbfffffbg42/bg15/bg59/bfbf",
  "ffffffffefag33/eg18/eag78/dfffffdfffdg37/dffffdg18/dfffffffbfbg40/eg30/bfffffbfffbfeg1",
  "31/bag14/bffbfffffdg26/efafffcfefffffffffbfbfff9ffdffbfbg129/aag20/cfffdfffffff9ffag16",
  "/eeffffffffeg35/dfffdffffffbg41/dg17/dg10/bffffffdg17/9fffffffffeg35/eg16/effffffffeg1",
  "4/bafeg24/"]

/-- Packed bitset 71 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask71 : Nat := sunMask% [
  "g22/bg16/aeg16/aefffffedg15/a8dg53/ebfefffffffffdg19/cffcfffffeg11/effcg23/aeg28/efffd",
  "fceffdg35/dffeg16/dg11/8fag17/bfffffff9fffff9fdfbg33/bfffdfffefffafag43/dfffdg28/effff",
  "efeg37/dfffdg111/dg44/dg17/dg20/dg239/bf9g25/9ffffffffbffdg32/bbfdffb9fffff9g22/bg26/d",
  "ffffffffbg35/bg10/dg11/dffdg10/bg22/eg30/eag41/eg10/cg25/dfffffdfffcg17/eg19/dfffcdg18",
  "/dfffffffbfbg34/eag23/eg11/bffffebfffbfeg131/8g15/bfbbffffffffeg23/efefffefeg18/cff9fb",
  "g129/bbbg17/bfdfffdfffffffdffbg62/dfffdg24/bg23/dg17/dg17/dg17/dffffffffag27/bfffffbff",
  "eg16/eg24/afeg24/"]

/-- Packed bitset 72 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask72 : Nat := sunMask% [
  "g38/eg19/bfffeffdfffffeg11/cg10/dfffeffeg11/eg23/ebfefffffffffdg19/cfecg17/effefefffff",
  "ffffeg11/eeg28/efffdfceffdg55/dg13/ag25/9fffff9fdfbfdg15/ag19/dfffefffafffffbfbg37/dff",
  "fdg63/dfffffffffdfffdg111/dg44/dfffffffffbfffffffdg21/bffffbg235/9g25/dffffffffbg38/df",
  "fbbfffffbg58/bg71/efag21/eg11/eeg17/eeg52/dg25/dfffffdfffdg37/dffffdg18/dfffffffbfbg34",
  "/eaffffeg30/bfffffbfffbfeg131/8ag14/bffbffffffffeg23/efafffcfefffffffffbfbffffffdffffb",
  "g129/aabg19/dfffdfffffffbffag52/bfbfffffffdfffdg37/bg10/dffffffbg10/dg17/dg17/dfffffff",
  "ffeg35/eg16/eg24/afeffffffffbfffffefffffffff"]

/-- Packed bitset 73 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask73 : Nat := sunMask% [
  "ffffffff5fdfffff2fff7f17g10/2fffff2fffefcdg10/2g12/7ffefafffdfadffdff7ffffffffdfffffff",
  "5ffff3ffffffff0ffffdffffff7ff7ffffe7ffffffffcfeg26/dffefffff8bf78f8fffffffffafbbg10/ee",
  "ff6f6f7f5ffffdfffffffff77fff666fffeeef5f7fd5g23/5ff66efffffffcfef47ffffffdfffdffffffff",
  "feeefffffff5fff6fffffffdfffffdffe2f3f2f2fdf6fffffffff2ffe2fffffff6f4fffffbfffffcf6fff8",
  "g15/9fff7g13/bfff37dff7f7dff7dfffffffbfbfbfdffff7ffffffffbf3g15/bfbfffbf37g12/9fbbbfdf",
  "ffdfffffff9f9fbfffffbfdg11/dfceefffaaafcfffeg27/effffffbg14/cfefeg12/7ffdffffffff5ff7f",
  "f7ffffffff7g14/7g23/5ff77f7ffdff5ffdg18/7f7g114/7f7f7f7fff77g18/7f777f5f7ffdffffff7f7f",
  "7g15/77ffffdffddfdfd7g12/dfff7fffafef5faf5f5fff4g10/77f5f6e5f3fa27f5f6fefffffffffefeg1",
  "5/eeffffaaff9faf4fffffffffefefdff37ffff3ef2ffffffffb1dbfffffffffdf5ffe4ffffbaf5fffddg1",
  "8/5ffffffff6ffffffff8fff0fffffffcffbcg10/2ff6fff7ffffb7g16/37ffffeg17/a6g37/eg15/e7g10",
  "/47dfffdf7fffff5fff5ffff66fffffeg19/dffff5fffff7ffffedg12/dg13/afag10/b2fffffff7ff7ff7",
  "fff3g11/efffffffefeeefffffffffefffffa62fffea2fefff2fffffffefefaffff3bfffbaef8f9fdfcfff",
  "efbg11/dfdfdfbfffefefffeg19/dfdfffffeeefffbbff8g11/8f8befbffffffffeg12/6fff775fffff7ff",
  "f7e6g21/6feg15/e66fffffffffdf6g31/cfffef5ff7fffff7ff7ff77ffffeff6fffefffffff6fff7fffff",
  "ff6g15/7g27/2affff0fff2ffbff1ff75fdfffdf7f467f3ff2ff4f6fdfffffffafeaffffffffef4fffff26",
  "7fff8affffag15/dfff5g18/dg29/dg28/bg11/bg12/dffffffffe6ffffbfbffffb37ff77f7fff7ffff627",
  "ffff2ffff6g26/7ff2f3fffbafffffff7g15/b37"]

/-- Packed bitset 74 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask74 : Nat := sunMask% [
  "g16/3g17/3fffff3fffeg13/3g15/efbg29/7g18/dg14/efffffffffdfeg26/dffefffff8fffdfcfffffff",
  "ffbfbg11/eeg23/7ffff6effffeeffdf7g29/66ffffffffcg11/dg13/eeeg11/6g13/dffe2fbf7f3g13/bf",
  "fe2fffffffef5g11/cfefffag15/dg21/7ffff7ffdff7dg29/3g15/bfbg19/bfbbffdfffdg17/bg15/ceef",
  "ffeaafeg38/bg14/efffeg24/dg53/dff77g10/dg145/7g21/777fdf7ffdffffffff7f7g21/dffddfdg15/",
  "dfff7g17/5g10/77fdfff5fbff3ffdg38/bff9fff7g13/dfff7ffff7g11/b9dg10/dfdffecffffbg35/6ff",
  "ffffff8fffafffffffcffbeg10/2g11/bg23/eg18/eg53/eg11/4g13/dfff5ffff66g25/dffffdg10/edg1",
  "2/dg13/afbg11/3g10/7ffffff3g39/ae2ffffeafffff2g11/eg118/eg12/6ffff7ffffff7ffffe6g21/6f",
  "eg15/e66fffffffffdf7g129/2ag17/7ffdfffdfff6e7fbff2g14/bfeeffffffffef5fffffaeffffcg21/d",
  "fffdg18/dg29/dg28/bg24/dfffffffff6g11/bfffff7g11/efffff6ffff7g35/bag26/"]

/-- Packed bitset 75 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask75 : Nat := sunMask% [
  "g10/dfffff7g17/3fffff7g30/7ffffbg12/7g16/5g13/3g20/7ffffffffdg41/9g26/effefffff5g14/7f",
  "ffff6ffffffffdg41/cfff7g22/eefffffffdfff6g16/e2f3fff3g61/dfff7g19/dfffffdff7dfffffffbf",
  "ffbg61/dfffdg341/77g21/77fdffffdg58/7fffffff5fff5f5fff4g11/7ffffedfbffeffdg41/dfff6g11",
  "/efdff37fffffeg11/1dbfffffffffdg11/eg43/8fff2g11/dg13/7fff7fffff7g17/7g77/e7g10/4fdg15",
  "/5ffffeeg30/5fffff7g45/b3fffffff7ff7ffffff3g41/7fffffffefff3g16/3bfffffeg11/eg17/dffff",
  "feg35/eg34/eg24/7g47/eg43/dfffff5ffffffff7ffffff7ffffeffeg68/effffffff6fffff5fffffdfff",
  "dffffe7ffffaff4g33/7g25/dfff5g18/dg29/dg28/bg11/bg12/dfffffffff6ffffffbffffb37fffff7ff",
  "fffffff27ffff2g31/7ffff3g12/7g15/bb7"]

/-- Packed bitset 76 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask76 : Nat := sunMask% [
  "g10/dfffff6fffffdg11/2fffff2g30/7ffffafffffaffffff7g16/7g18/dg24/cg28/dg11/7eg11/bg14/",
  "effeg10/dg15/efffffeffdffff5g23/5g12/cffff7g21/eeg11/6g13/dffe2f3fff3g41/6g19/dfff7g18",
  "/7fff7ffdff7dfffffffbfffbffffff7g34/77g12/dfffffdfffdg331/7fff7fffff77g18/7ff77f5ffffd",
  "g35/dfffff7g16/7fffffff5fff5fffff5g11/7fdfffdfbffbff5g38/bff9fff5g13/dfff7g17/1dg10/df",
  "5g11/7g41/8fff0fffffffdfffdg13/7fff7fffff7g17/7g77/e7g16/df7fffffdfff5ffffeefffffeg24/",
  "5fffff7ffffedg28/bg10/b3g10/7ffffff3g41/7ffffa3fffff3g11/bg118/eg17/75fffff7g47/eg47/e",
  "g10/7ff7ff77ffffeffeg39/7g28/ag11/bfffff75fdfffdf7ff67ffff2ff4fffdg34/bg20/dfff5g18/dg",
  "29/dg28/bg11/bg12/dfffffffff6g11/bf7fff7g11/2fffff6g31/7fffffffffafffffff7g17/7"]

/-- Packed bitset 77 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask77 : Nat := sunMask% [
  "g16/7g17/3fffff7fffeg13/bg15/efbfffdfffffdg11/dfffffff7g43/dg28/dg12/dfdg23/eeg23/77ff",
  "f6f7fffffffdf7g29/efffffffffefff7fffffffdg13/eeeg11/6g13/dfff2fbf6f2fdf6fffffffffbfff3",
  "fffffffff5g11/cf6fff8g19/7g25/dfffdfffffffbfffbfdg13/bf3g15/bfbfffbf3g19/dfffdg17/bg15",
  "/cfefffeabfeg31/effffffbg14/efefeg27/7g11/7g41/7g11/dg145/7g21/777fdf7ffdg32/dffdg18/d",
  "fff7g17/5g11/7fdfff5fbff3ffdg38/bff9fff7g13/dg21/9dg10/dfffffefffffffdffffdg36/cfffeff",
  "fffffcfffeg10/2g11/bg23/eg17/beg53/eg11/4g13/dfff5ffff66g30/dg10/edg12/dg13/afbg11/3g1",
  "0/7ffffff3g33/efffffaf7fffef3fefff3fffffffefeg120/eg12/6fff7fffffff7fffff7g21/6feg15/e",
  "fefffffffffdg48/7ffffff7ffffeffeg39/7g28/ag20/dfffdfffff7ffffaffdg11/bffag18/7g25/dfff",
  "dg18/dg29/dg28/bg11/bg12/dfffffffff6g11/bg16/6ffffff2ffff6g35/bag26/"]

/-- Packed bitset 78 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask78 : Nat := sunMask% [
  "g21/696fffffffff2fffff28ffffafefffffffff2eeffffedfffff6fffeaffffa8cfffff6fffffffffa8cf",
  "ff7f7fffff2g14/eff65ffffdbfefffffffff8faffeg14/effcfffff4ffeffa4faff66fefffffffffafbff",
  "affffffffaef92f2g18/7f7ff66ff9feeff0f2ff5g18/1ffff5ff66ff4ffefd0fbff3ffffff8fbef9ff7ff",
  "7ff6feg17/bfffffff9f6fff9f7fbg13/2fffefffffff3fffffff3fff4fefefffafag13/df7g27/dff7d5g",
  "17/4ffffffffb2ea8faba8ffffffffaaaaeffee6g12/9fbae8dff7dg111/7ff5g18/dfffff5fffffdf7fff",
  "5f7ff5ffffff7f77ffdffffd5f7ff5ff77f77ffff75g17/dff7g220/af9f6fafbg10/7fffff7df1f6bff1f",
  "63ff0f27ffffffffafefffcfafbfffffffff63bfcfab9f0fff9g13/df77fffff3f12f2g11/a6f2fff7f55f",
  "66ffdffbff3f3ff7g14/bffb1fffffffa2faffaaf50fefffffffffdffffdff7ff7fff2ca6g17/5ff7df1ff",
  "2fffff3g14/bff2ea9ffbfdg30/8ffad8g10/c5g15/6d65fffd7dfffffdff6cf6ff6feffffffeffeeecfff",
  "ffdffff5fffff6cfffccg12/dfffffdffff7ffafb6g21/7f7ffffffffeeafffb6f6ffffffffeeeeffbfeaf",
  "feff7ffeeaffffea6ffafaag10/aafff7f7g111/28ag14/ae9a7fffff1f7ag20/af23ef8fabeb0f2ffffff",
  "aaa6fbffc1fbfbbffffffafba8fdff7g23/79fdff7ff7ff3ff5ff29f7ff7ffffffff6ff7ffcffbaf6g11/5",
  "fffdf6g11/cffa8fffffffff2affffafbg10/69fdfffdf7f66ff1ff2ff6f2bg10/66ff8fafbf0f2fffffaa",
  "bg25/dfffdffffff0g27/7fffff6affff6f4fffffffff7efffffe8fffff4fff6afffffe4ffffag12/9ffff",
  "f7ffa6ffafag11/e6f6fffff7bf62ffbf66ffbf2fffffffffef67fffffffebfffffff22f2efbafebffff2g",
  "11/eff7ff7"]

/-- Packed bitset 79 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask79 : Nat := sunMask% [
  "g22/bg16/aeffffeg11/affffffeg11/bffffa8g30/eg24/bfefffffffff9faffeg14/effcfffffefffffb",
  "dfaffeffeg23/aeg32/dfeeff9fbffdg30/dffefd9g25/efeg17/bfffffff9fffff9fffbg17/eg15/bfffd",
  "fefefffafag13/dg29/dfffdg28/effdfefeg16/eeg19/dfffdg435/bf9g25/9ffffffffbff9fbffffffff",
  "fbfffffdfffbg10/bbfdffb9fdfff9g22/bfdg23/ddfeeffffffffbg32/bffffeafd9feg24/efag27/eg25",
  "/ag52/cdg18/dfffffdfffffdfffcg17/eg19/dfffcdg18/dfffffffafbg33/eeafffbg17/bfeg16/eafff",
  "afeg131/8ag14/bfbbffffffbffeg20/bfefffbfafebg10/bbffbffcbfbfbg41/bg16/abg22/bag45/bbg2",
  "0/dfffdfffffff9ffbg62/dfffdffffff8g33/eeffffefcg17/8fffffeffffbfffffecg26/ag27/bffeffb",
  "ffeffbg13/eg17/bbffffbag26/"]

/-- Packed bitset 80 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask80 : Nat := sunMask% [
  "g22/9g10/bfffffaag16/aeg17/affffaadg29/3g18/7fffffbg11/cg28/dg11/76g11/bffffbfffffffff",
  "eff2g29/dffeff5ffffdg23/7fffffffffefd0ffff7ffffffbg10/7ffffeg25/9fffff9fffbg13/2fffeg2",
  "3/efffffag13/dg29/dff7dg18/5fffffffffeebg21/ee7g12/dfffeddfffdg439/7g14/7ffffffff1ffbf",
  "f1ffbff5g38/bff1fffdg13/dff7fffff3ff3g23/5g11/7g38/aff0g11/dg14/2fb7g23/dff3fffff3g17/",
  "afbg39/bd9g10/e7g16/df7fffffdfffffdffeeg30/5fffff7ffffedg28/bg52/eeg17/affffeafffffag1",
  "1/effff7g113/eg18/df7fffff5g23/eg21/efffffff5g11/efffdg29/dffff7ff7ff3ff5ff2ff7g11/eg2",
  "9/6g26/ag17/7dfdfffdf7ff7ff5ff2ff6g14/eg44/dfffdffffffbg34/bffffffdg28/bg11/bg12/9ffff",
  "fffff6g17/7g11/3fffff6g41/ag26/"]

/-- Packed bitset 81 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask81 : Nat := sunMask% [
  "g22/bg10/3fffff2eg16/2ffffffeg10/ebffffa8g22/7fffffff3g18/5g17/8feg17/effffffffdffffff",
  "ffefffefeg23/aef9g23/7ff77ffdfeeff0f2ffdg18/3fffffff66fffffefd0fbg23/efeg17/bfffffffbf",
  "7fff9fffbg13/3fffeg15/bfffffffefffafag13/dg29/dff7dg28/2ff8fafafffffffffaabffffeeg19/d",
  "ff7dg435/afdg16/7ffffffff1f7bffff7bff0f6fffffffffafefffdfbg11/6fffffabdf0fffdg22/3f5g1",
  "4/bffffff7f75f77ffffffff3f3ff7g14/bg11/a2feffaafd0feg24/6dg19/5ff7df5ff3fffff3g17/3fa9",
  "ffffdg46/c5g18/7fffffdfffffdffeef6ffffeg12/cg10/5fffffeffffccg18/dffff7ffbfb7g23/7g10/",
  "bfffbff7g14/bffbfffff7g10/bfffbfbg16/7f7g111/39g17/bf7fffff3f7bg20/bf73ffbfffff3f7ffff",
  "ffbbfffffff3fffbg40/7bffff7ff7ff3fffff2bg16/7ffffffbf6g17/6g25/bbg20/dfffdf7f77ff1ff3f",
  "fff3g11/77ffffbg39/dfffdffffffcg33/eaffffffcg16/e8fffffcfffeffffffecffffag21/a7g17/7g1",
  "0/73ffff66g34/22fffffag22/7fff"]

/-- Packed bitset 82 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask82 : Nat := sunMask% [
  "g22/bg16/aeffffffefffffffffaeg12/efffeaffffeeg16/bfeg11/6g18/7fffffbfefffffffffdfeffeg",
  "23/cffeffeffaffeffefffffffffbfbffaffffffffeeg23/7ffff6fffdfeeffdf7g21/dfffffff66fffffe",
  "ffcg11/dg13/efeg25/9fffff9f7fbg13/3fffeg15/3fffffefefffag15/dg29/dff7d7g17/5g48/dffffd",
  "dfffdg111/7ff7g24/7g11/5ffff5g18/5ffff5ff77f7g24/dg223/ag24/7df1f6fff1f63ff4f6g11/eg17",
  "/67ffffebff8fffdg13/dffffffff3f7g17/bffffff5ffefffffbff7ffff7g18/5ffffffff6feffffff8g1",
  "1/dffffdfffff7fff2fag18/7ff7ff7ffeg24/eag39/bfag10/e7g15/7f77fffffdfffffdff6eg25/dffff",
  "5fffff7ffffedg12/dfffffdffff7ffafbg69/eeaffffeafffffeg132/eg26/7eg22/6feg16/eeeg140/2a",
  "g20/dfffdf7f6eff1ff2g16/eeffffffffef7g33/dfffdffffffbg41/dg28/bg24/9ffffffffe6g25/7fff",
  "efffff6ffff7g35/bafeg23/7"]

/-- Packed bitset 83 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask83 : Nat := sunMask% [
  "g16/3g17/3fff7f3fffeffeg10/3fff6f5dfffffeffefbfffdffffffffeffffffff4ffeffff7fffff7g11/",
  "7ag11/ebfefffffffffdfeffeffffbg18/cffef3eff8ffeffef7fffffffbfaffaffffffffeeg11/7g11/77",
  "fff6f7fdfcedfdf7g21/cfdf7fffe67fffffffefff7fffffffdf57g10/ae2g11/6g13/9fff2f9f4f2fdfff",
  "ffffffbfbffe2fffffffff5fffffffffdfcfefffafff9f9fbg29/7ffff7ffdfff5g13/dff7ffffffdfffff",
  "7fffdf5g25/dfdfffffffffdfffdg17/9fffffffeffeffffcfcfffea8fefeefffffadg28/bffffffffbfbf",
  "bfaf8fffffffdfff7g12/3fdff7ffffffffdff7g18/bffffbbfffff7fdfffffdff77ffff9ffdfffbffffb7",
  "ffff7g133/7g19/df575fff77fdffffdfffffffff57ffff5f7fffffffdfdffdfff7ffdf5fdfffffffdfff7",
  "fffffbg10/35g10/7ffdfff1fdff3fffff7g18/dg10/7ffdffbbfffff3g10/7ffdffffffff7g11/3beg11/",
  "effffeffff3g11/ebg17/effff6feffffffaff2afbfffbfeff3faffffffff22fafffffffff3g11/7ffff7f",
  "ffffeeeg15/2feag63/75ffff7ffffff7fdfff5fdff75g22/7ffdfff7dffffffdffffdfffffffff7ffdfff",
  "ffffff7fffbf3g11/2g10/77fbfff3g10/6g14/eg13/ae2fffefbfbfff2fbfffffefeg119/aebaffffffff",
  "f72aff77fbffff7dffff2g17/9fff2faaffcfcfffffffff262eff9ffdfff62g130/a6g10/7fffff7ffcfff",
  "dfffff6fbffaffdffffffffeffbffaefffffffcfffffffff6fffffffafffffbg11/dfffdffffffbg10/39f",
  "fffffdff7ffffff7f9g10/dffffffbffffbg10/7ffff73fdffffdffffffdfffff9ff7f9dffffffff6g11/3",
  "fbg14/6ffffff6ffff6g11/6effff77feg14/bafefff7ffff3fffffabffffffff"]

/-- Packed bitset 84 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask84 : Nat := sunMask% [
  "g58/bg12/effffbg21/effeg36/bg11/dg53/bfbffbffffffffeeg28/efffdfeedfdg53/dg15/ag25/dfff",
  "ff9fcfafdg11/bffeag19/dfffefffffffbfbfbg37/dfffdg61/dfdfffffffffdfffdg28/effffefffffea",
  "8feffeg35/bffffffffbfbfffaf8fffffffdg57/bbg25/dfffbffffbg235/bg25/dfffffdffbg38/dffbbf",
  "ffffbg13/dg44/bg50/bffffffffbfbffffffffaafag33/eeg15/afeeg78/dfffffdfffdg37/dffffdg12/",
  "dg13/bfbg25/bg14/eg30/bfffffbfffffeg129/afbag17/bfffffdg26/afaeg14/bfbffffffdffffbg130",
  "/ag20/dfffdfffffffbffag26/eg23/bg11/dfffdg37/bg10/dffffffbg28/dg17/9fffffffffeg35/eg16",
  "/eg24/afeffffffffbfffffefffffffff"]

/-- Packed bitset 85 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask85 : Nat := sunMask% [
  "g16/7g17/3g23/bg15/efbfffdg17/cfffffff7g43/dg28/dg38/eeg23/77fff6f7fffffffdf7g29/e6fff",
  "fffffefff7fffffffff77g10/eeeg11/6g13/dfff6fff6f6fdg15/7fffffffff5g11/cfefffeg37/7ffff7",
  "ffdfffdg13/dg15/7g43/dfffdg17/bfffffffeffeffffcfefffeaafeg38/bffffffffbfbfbfefcg26/dff",
  "7g11/7g38/dff77fffffffdfffffffff7ffff7g133/7g21/777fff7ffdg20/dg11/dg25/7fffffbg11/5g1",
  "0/7ffdfff1ffff3g41/bbfffff3g10/7ffdg21/bg17/eg49/efffefbfffbfeg13/22g11/bg16/7fffffeeg",
  "16/afeg65/5g11/7fdfff5ffff77g25/dffffdg11/dfffffffff7g16/bfbg11/2g10/77fffff3g39/ae2ff",
  "fefbfffff2fffffffefeg120/eg12/6fff77ffffff7fffff7g21/6feg15/e6eg11/6g130/bg17/7ffcfffd",
  "g10/affdg11/bffaeg17/6g25/dfffdg18/dg29/dg28/bg24/dfffffffff6g28/6ffffff6ffff6g35/bag1",
  "0/3g15/"]

/-- Packed bitset 86 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask86 : Nat := sunMask% [
  "g38/7f7fffeg13/3g15/efbg21/6fffffff7g31/bfefffffffffdfeg29/efffff8fffffefffffffffbfbff",
  "bffffffffeeg23/7ffff6fffdfeeffdf7g29/e6ffffffffeg11/df77g10/aeag25/9fffff9f5f3fdg11/bf",
  "fe2fffffffff7g11/cfefffag45/dfffdg73/dfffdg25/effeffffcfffffeaafeg38/bg14/af8g11/7g71/",
  "77g22/7g229/bg22/7ffdfffffdff3g41/bbfffff3g10/7ffdffffffff7g35/bg35/6ffffffffafffaffff",
  "fffeff3g11/2g23/7g11/eg18/eg77/7fdfffffdff75g42/dg12/dfffffffff7fffbfbg69/be2fffffbfff",
  "ff6g155/7g27/6feg15/6f6g11/7g130/ag20/cfffdfffffffbffag17/affffffffefffffffff7g25/dfff",
  "dffffffbg41/dg28/bg24/9fffffffff6g35/6ffff7g35/bafffff7g20/"]

/-- Packed bitset 87 in the quad geo1r09pos x certificate. -/
noncomputable def certificateQuadGeo1R09PosXMask87 : Nat := sunMask% [
  "g58/bg15/efbg21/4fffffff7fffff7g11/7g25/dg28/dg24/bfbffbffffffffeeg11/7g11/77fff6f7fff",
  "eeffdg23/dfff7fffe6ffffffffefff7g10/7g10/ee6g11/6g13/dfff6fff6f6fdg15/7fffffffff5g11/e",
  "fefffffffdfdg31/7fffffffdfff5g61/dfdfffffffffdfffdg33/efcfffeaafefeg36/bffffffffbfbfff",
  "af8fffffffdfff7g12/7fdg14/7g23/bg17/77g16/bfffff7g155/777fff7ffdg20/dg43/bg11/5g10/7ff",
  "dfff1ffff3g41/bbfffffbg10/7ffdffffffff7g11/3g23/3g35/6ffffffffefffffbfffffeff3g10/22g1",
  "1/3g16/7ffffffeeg15/afeg65/dg11/7fdfff5fffff7g25/dfff7dg11/dg22/7fffbf3g11/2g10/77ffff",
  "f3g39/be2fffffbfffff6fffffffeg121/eg13/6g11/7fffff7g21/6feg15/6f6g11/6g130/bg11/7fffff",
  "fffdfffdfffffffbffaffdg33/6fffffffafffffbg11/dfffdg18/9g29/dg53/9fffffffff6g11/7g23/6f",
  "fff6g35/bag10/3g15/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R09PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R09PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R09PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R09PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R09PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R09PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R09PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R09PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R09PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R09PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R09PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R09PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R09PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R09PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R09PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R09PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R09PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R09PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R09PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R09PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R09PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R09PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R09PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R09PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R09PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R09PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R09PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R09PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R09PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R09PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R09PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R09PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R09PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R09PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R09PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R09PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R09PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R09PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R09PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R09PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R09PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R09PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R09PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R09PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R09PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo1R09PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo1R09PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo1R09PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo1R09PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo1R09PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo1R09PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo1R09PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo1R09PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo1R09PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo1R09PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo1R09PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo1R09PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo1R09PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo1R09PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo1R09PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo1R09PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo1R09PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo1R09PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo1R09PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo1R09PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo1R09PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo1R09PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo1R09PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo1R09PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo1R09PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo1R09PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo1R09PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo1R09PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo1R09PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo1R09PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo1R09PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo1R09PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo1R09PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo1R09PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo1R09PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo1R09PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo1R09PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo1R09PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo1R09PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo1R09PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo1R09PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo1R09PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo1R09PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49192, 17178, 13565, 33664, 25399, 55434, 118845, 76450, 126, 17412, 25189, 33726, 30778,
    97321, 33392, 46220, 153175, 154598, 61025, 55778, 17447, 71955, 5739, 49465, 159352, 21545,
    46137, 55723, 13865, 90626, 31677, 50880, 19501, 195, 134150, 15527, 67638, 153733, 819,
    26089, 46720, 33526, 1309, 46324, 97422, 30808, 14308, 155365, 25666, 25879, 19972, 96851,
    76893, 144188, 435, 39312, 81779, 32649, 120842, 155381, 161546, 127927, 86587, 416, 120817,
    101499, 53241, 103750, 126894, 97444, 150205, 17775, 149295, 47181, 62972, 50982, 101448,
    97681, 62628, 96934, 96733, 150298, 19683, 39507, 79997, 1067, 34240, 55965, 81832, 72276,
    34318, 67792, 46670, 111528, 633, 19865, 113769, 150124, 23976, 120858, 47185, 20109, 40074,
    179462, 1695, 79229, 62117, 62417, 20502, 95496, 141801, 47246, 148366, 39942, 155459, 96795,
    92644, 178180, 66103, 131176, 46801, 128436, 155507, 47777, 124621, 90944, 19092, 15095, 7494,
    29941, 19997, 7019, 97205, 70843, 1701, 24536, 56392, 155558, 155578, 166514, 210967, 34845,
    61426, 164744, 136136, 102151, 124521, 17848, 22781, 31884, 153918, 77061, 145623, 59771,
    20263, 161862, 155525, 122972, 8657, 159560, 179540, 40770, 56522, 26515, 69351, 174882,
    80587, 115850, 57427, 1670, 7616, 90503, 158733, 102179, 51641, 101807, 122673, 113873,
    155482, 24479, 91352, 109016, 7970, 148695, 112010, 110803, 36450, 114208, 54768, 20842,
    109303, 79400, 51231, 110682, 119707, 109333, 82456, 32533, 14878, 155665, 68583, 98385,
    69062, 166660, 24743, 27295, 155696, 104729, 26974, 51978, 155737, 136203, 35662, 7069, 98178,
    30029, 159461, 150902, 128141, 155775, 63431, 54908, 127008, 20746, 9578, 128472, 60054,
    121352, 162612, 2746, 55570, 41876, 98763, 111277, 214711, 127937, 124788, 157550, 66490,
    41368, 66499, 150861, 64154, 20895, 73551, 113930, 8159, 93132, 73895, 101647, 110511, 68603,
    98932, 2948, 48073, 136124, 73102, 15501, 73644, 153389, 63378, 144850, 22978, 73708, 77374,
    3105, 20332, 144801, 23074, 159523, 17880, 15834, 115887, 54797, 126083, 64113, 154713, 69394,
    155929, 196840, 60775, 189770, 106088, 9753, 163173, 164913, 155955, 190932, 64492, 21084,
    183550, 156047, 128003, 151091, 189846, 222150, 99219, 209086, 69811, 156058, 159903, 198189,
    69835, 64689, 137896, 184981, 110730, 163324, 106272, 218130, 146365, 42721, 30465, 197319,
    142278, 221012, 93396, 156105, 30490, 142308, 21867, 88209, 128611, 211771, 189983, 19215,
    67108, 48251, 156117, 116472, 164941, 192218, 182028, 93443, 106596, 27960, 97136, 126470,
    203134, 156201, 93542, 206125, 106699, 156237, 110387, 139457, 174221, 209259, 43397, 151444,
    116620, 202833, 90286, 156277, 170765, 160005, 83317, 86102, 164960, 43663, 116854, 33075,
    194603, 138445, 86746, 77612, 93875, 43830, 187794, 142696, 219185, 116958, 28455, 190064,
    146792, 156416, 190083, 190121, 190131, 88843, 163738, 178893, 83552, 146915, 202596, 44037,
    133022, 156464, 4711, 218088, 156512, 142737, 104261, 156540, 11472, 156565, 151924, 37287,
    144328, 130664, 207524, 58412, 58444, 162380, 156614, 161391, 160571, 202453, 211383, 139595,
    37550, 219078, 62315, 124543, 191086, 156697, 83916, 122125, 178292, 37692, 123712, 28843,
    209697, 215190, 190866, 190227, 190243, 174579, 172798, 31413, 120498, 156739, 156758, 182477,
    118540, 92115, 148846, 164139, 134663, 174269, 154470, 190332, 16577, 118572, 100401, 75546,
    100482, 185669, 172932, 113122]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [188631, 124485, 103491, 94535, 23250, 75797, 38049, 100765, 12413, 16759, 80488, 59010, 123965,
    147498, 189405, 38268, 183042, 156969, 211895, 207569, 168214, 147570, 84636, 157114, 157126,
    100870, 186356, 152691, 117721, 218488, 29355, 196370, 157158, 139854, 192958, 70468, 210817,
    30624, 70501, 157200, 157231, 197617, 157242, 84721, 65694, 65718, 191698, 16900, 45725,
    104596, 197671, 152980, 139163, 193137, 198657, 65775, 113673, 175496, 84855, 25381, 196439,
    65820, 16995, 153061, 199676, 31482, 157388, 101111, 157417, 162716, 45892, 195174, 45983,
    221777]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [24148, 3, 35, 46031, 55392, 30717, 38715, 19380, 17147, 18693, 81761, 17205, 103307, 21528,
    5591, 100, 13761, 50330, 46004, 19604, 5540, 33799, 266, 130774, 25492, 76474, 18728, 38772,
    92346, 87273, 6137, 6271, 21930, 6526, 128362, 34333, 145332, 195417, 55915, 51077, 56153,
    50907, 5990, 19742, 14191, 213663, 92075, 195614, 102125, 141670, 150189, 39748, 54804, 18929,
    54059, 154488, 39359, 144100, 32016, 19536, 46303, 921, 51173, 53097, 34520, 29891, 38915,
    34594, 167928, 96976, 7707, 56278, 32033, 77235, 166679, 111958, 79409, 140277, 82209, 20723,
    20776, 36053, 115979, 119949, 63644, 30262, 183828, 9315, 150921, 87481, 8930, 98528, 114389,
    83228, 50048, 104932, 154790, 220446, 158933, 221185, 117235, 75394, 191209, 165293, 80088,
    37892]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 71991, 72063, 13746, 187353, 25575, 101250, 46158, 19472, 19715, 22119, 72500, 54661,
    140713, 71918, 144408, 2420, 78340, 109002, 57314, 119931, 150716, 43684, 143197]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 110150, 72063, 34022, 134253, 19715, 101250, 19373, 119081, 52508, 34629, 17378, 61200,
    1280, 80699, 125827, 78340, 87744, 163687, 86724, 21257, 160415, 143197]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 13746, 34022, 134253, 19715, 101250, 140713, 46158, 54661, 119081, 158016, 52508, 71919,
    34629, 80699, 2420, 78340, 87744, 160415]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [25154, 19373, 72063, 187353, 134253, 141529, 22119, 166029, 110150, 1280, 144408, 6979, 175758,
    82395, 8476, 57314, 57149, 150716, 207847, 61684, 160415, 143197]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 43, 30717, 46031, 38715, 25154, 144114, 52, 18689, 46004, 5591, 94617, 62530, 17205, 141531,
    17308, 61113, 21601, 21571, 110150, 223, 13929, 153721, 134253, 131062, 34030, 46053, 18728,
    25702, 76571, 34323, 6816, 6413, 21930, 17378, 19742, 145332, 71563, 78879, 33752, 59614,
    76866, 61200, 181345, 47283, 7039, 72300, 39104, 5928, 155034, 46751, 22688, 92546, 29957,
    30167, 20162, 150540, 150185, 14119, 54059, 40020, 39880, 40062, 135252, 199086, 118852,
    87396, 26572, 46693, 144100, 24393, 175758, 20573, 153804, 68886, 47069, 73280, 174853,
    119885, 115802, 66367, 91375, 54917, 51434, 186720, 64067, 15374, 2216, 154639, 96589, 29864,
    50469, 61192, 105835, 15008, 101682, 32033, 109002, 120940, 20192, 20665, 92703, 8476, 67072,
    57090, 153817, 9212, 56865, 157513, 154300, 53490, 119949, 68981, 71403, 15299, 176129, 47910,
    68078, 164785, 14847, 105937, 51888, 62182, 40923, 157577, 42361, 69538, 57533, 209739,
    123091, 137762, 57727, 87970, 186421, 175817, 197264, 71155, 213457, 210573, 10125, 154003,
    208347, 157683, 211053, 197876, 187742, 190039, 58019, 3981, 190815, 50048, 151832, 21257,
    160415, 185502, 186319, 146984, 146994, 156661, 89140, 44585, 100211, 164035, 94342, 165584,
    75357, 157967, 190661, 5226, 188555, 5395, 158000, 143197]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [24148, 55392, 5540, 19373, 103307, 25494, 130745, 76474, 13829, 128362, 33799, 266, 19604,
    130774, 72063, 38772, 14191, 166029, 119081, 56153, 39748, 6052, 25214, 18929, 1280, 80699,
    102125, 153191, 34629, 18850, 113847, 54804, 62916, 101250, 55915, 125949, 7707, 40219, 24568,
    32050, 79409, 120065, 20723, 36053, 115979, 41861, 30211, 41247, 158223, 162143, 8930, 176160,
    83228, 104932, 158858, 220446, 158933, 221185, 160688]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [55392, 5527, 19373, 130, 62763, 90, 25494, 130745, 153191, 23533, 72063, 72148, 29830, 22750,
    137049, 5687, 25619, 166029, 30756, 56137, 1344, 49258, 54652, 113847, 25214, 154538, 80699,
    154640, 97889, 32050, 173594, 34629, 14157, 38919, 62916, 60486, 1280, 39371, 60591, 167863,
    91605, 153873, 53164, 82074, 63477, 47477, 41861, 41247, 189734, 72953, 95582, 2197, 128482,
    51831, 71022, 42229, 52579, 110906, 143869, 88139, 169233, 42767, 192467, 149464, 142423,
    151508, 116673, 158858, 190985, 176449, 149805, 100324, 160688]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [55392, 5527, 5540, 130, 21528, 100, 71919, 81761, 90, 19604, 23533, 13829, 130745, 124990,
    39748, 25619, 22750, 128362, 76474, 29891, 87273, 119081, 50899, 25214, 54804, 101250, 56137,
    56153, 80699, 154640, 63008, 97889, 79409, 158223, 20053, 921, 34629, 134344, 38915, 59678,
    150313, 154488, 39371, 60591, 91605, 137123, 7707, 40219, 24568, 32050, 53164, 139392, 158383,
    176077, 212980, 95582, 2197, 128482, 81697, 92938, 42229, 137435, 192467, 142423, 163538,
    176160, 83228, 116673, 104932, 221185, 218889, 113267]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [19373, 126841, 90, 78268, 25494, 19604, 144171, 96608, 13825, 55412, 153191, 18865, 39748,
    60550, 30908, 191062, 29830, 31723, 166029, 72063, 137049, 128362, 38772, 49258, 14191,
    158144, 39456, 113847, 14157, 29891, 96548, 130948, 30756, 14360, 154640, 24568, 53164, 92862,
    63519, 47477, 18850, 5990, 62916, 34472, 34594, 60486, 30118, 1280, 39371, 92601, 137123,
    2360, 102023, 125949, 86754, 174415, 167997, 20723, 162078, 63477, 51753, 131746, 41262,
    51466, 128483, 2849, 26867, 42229, 110886, 82781, 88139, 42767, 192467, 149464, 83228, 83691,
    190985, 190845, 204010, 176449, 149805, 160688]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [24148, 3, 46031, 55392, 81761, 33684, 21528, 103307, 100, 13761, 50330, 25454, 5540, 76474,
    150018, 55741, 130756, 130774, 130747, 71919, 19604, 84986, 50907, 266, 23533, 33799, 17308,
    18728, 136957, 39161, 101250, 34030, 60848, 130513, 61040, 54661, 21930, 31589, 87273, 113756,
    101435, 130983, 335, 61154, 34323, 59857, 76571, 55915, 18839, 134253, 105213, 49403, 195417,
    56153, 128362, 78879, 21571, 153721, 39748, 76874, 72500, 119081, 101408, 154488, 38772,
    21601, 13829, 20053, 34629, 54804, 54059, 158016, 6526, 80699, 129987, 76982, 40219, 921,
    150189, 51173, 25214, 29891, 18929, 29927, 61200, 23556, 154538, 104654, 39371, 103834, 51298,
    87396, 78340, 144100, 7039, 7707, 169016, 20573, 20192, 32050, 153804, 67902, 13938, 53097,
    38915, 46751, 6566, 86610, 24393, 131378, 46899, 175758, 24568, 22471, 79409, 36402, 68911,
    9043, 158409, 118168, 35945, 153817, 22345, 36053, 115977, 30240, 158223, 64066, 119949, 2766,
    63644, 30262, 120971, 163082, 47489, 8683, 98286, 92938, 66520, 30091, 61287, 68099, 101907,
    48015, 139408, 173901, 157558, 97813, 194303, 87481, 54443, 41599, 73631, 8930, 98528, 8945,
    114389, 176160, 58019, 28367, 33469, 192645, 219329, 177651, 169703, 169726, 151832, 104932,
    151865, 21257, 160415, 220446, 4859, 221185, 97248, 112929, 165251, 220461, 142898, 189541,
    117245, 75394, 191209, 194856, 165018, 180653, 5226, 16618, 188555, 208910, 175936, 177907,
    5395, 158000, 152412, 129267, 113267, 38076]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16, 35, 30717, 19380, 38715, 17205, 62530, 52508, 6271, 589, 55380, 18693, 46158, 25494, 23749,
    141670, 19715, 145332, 33599, 95283, 6137, 140713, 55514, 53561, 183828, 153849, 154790,
    199321]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30717, 62530, 17205, 38715, 52, 18689, 13842, 13929, 33752, 589, 79202, 141531, 23749, 17378,
    33599, 95283, 6271, 54517, 26572, 55745, 155034, 6420, 32848, 118852, 125827, 111790, 63910,
    82384, 87546, 47069, 186720, 162143, 53561, 183828, 163088, 85188, 86724]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [19380, 49183, 62530, 52, 13623, 38715, 22309, 55380, 18689, 52508, 59577, 29766, 589, 90127,
    55745, 140326, 140713, 55514, 23749, 31058, 33599, 15516, 30886, 95283, 8258, 32848, 1508,
    72547, 67950, 36397, 63910, 82384, 36419, 87546, 27169, 20346, 53561, 153849, 93143, 85188,
    176870, 208727, 178904, 19255, 154790, 199321, 100364]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 30717, 19380, 38715, 17205, 18689, 5591, 13929, 19373, 46158, 52508, 589, 6271, 46004,
    25494, 141670, 19715, 14191, 26572, 141531, 65891, 17378, 19742, 145332, 30886, 167928,
    125827, 109002, 20723, 183828, 86724, 143197]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 43, 30717, 46031, 38715, 25154, 144114, 17147, 18693, 46004, 19373, 5591, 25477, 65891, 100,
    96608, 50330, 31518, 266, 17205, 25492, 17310, 21605, 153191, 29830, 141529, 134253, 110150,
    72063, 30908, 18728, 18850, 131062, 158144, 46053, 121722, 30762, 76582, 6137, 38772, 50907,
    145340, 1280, 148463, 130887, 128362, 351, 38857, 141670, 19742, 76571, 166029, 39359, 113847,
    13938, 6816, 14526, 6413, 130948, 14191, 112137, 124734, 47296, 150189, 22815, 39880, 195614,
    102125, 63519, 36053, 14119, 72300, 76842, 5990, 29891, 38919, 96548, 62900, 62916, 34472,
    54571, 6979, 154640, 105835, 92601, 161795, 118852, 87396, 85874, 174415, 34891, 98064,
    175758, 112192, 8476, 57314, 119885, 66367, 115979, 51466, 15374, 20037, 20053, 46303, 921,
    50375, 34594, 46751, 39371, 61389, 50471, 59652, 137123, 102023, 167928, 126131, 125949,
    125827, 30167, 166378, 7707, 56278, 109002, 166679, 53378, 47047, 20723, 23827, 67268, 63976,
    173578, 51767, 53490, 66251, 66463, 119949, 68981, 63644, 183828, 54973, 26867, 32199, 51888,
    150716, 2286, 8930, 98528, 42361, 195873, 174154, 151056, 198532, 158787, 3469, 172032,
    197264, 71178, 191229, 130623, 158248, 220333, 83228, 190039, 158826, 160067, 50048, 21257,
    160415, 158911, 158933, 146994, 156661, 158965, 204010, 183444, 164008, 102961, 160688,
    115446, 48920, 143197]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [24148, 49222, 103307, 76484, 19604, 19380, 130774, 187353, 34323, 13761, 90476, 55915, 39578,
    92075, 7337, 20162, 51173, 18865, 39748, 18929, 23556, 137005, 92393, 135285, 198027, 155589,
    79409, 82395, 115935, 162078, 8047, 150921, 102517, 207847, 176404, 89140, 94309, 178337,
    117235, 165293, 80088, 172873, 37892, 191247]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [49222, 19604, 78268, 76484, 62530, 71991, 126841, 23746, 60550, 34030, 144175, 153721, 137049,
    92862, 17378, 18865, 983, 14157, 31723, 46620, 191062, 14360, 181345, 47756, 30154, 20192,
    17462, 76866, 23928, 60486, 30791, 2360, 56573, 111680, 92546, 87388, 86610, 7337, 155589,
    20573, 150540, 115935, 162078, 51753, 57090, 115802, 47477, 157513, 51434, 9315, 30339,
    150865, 170994, 42229, 220594, 213457, 159913, 149464, 190985, 89140]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [24148, 103307, 19604, 130774, 34030, 34323, 13761, 55915, 92075, 39748, 17549, 56153, 20162,
    20192, 33799, 144171, 17378, 29864, 76866, 18929, 23556, 6937, 144100, 79409, 68886, 115802,
    150921, 87744, 87481, 96589, 104932, 220446, 176404, 89140, 117235, 37892, 191247]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [46118, 49222, 103307, 78268, 110619, 76484, 62530, 71991, 126841, 94634, 187353, 76499, 130774,
    60550, 33799, 153721, 34520, 92862, 225, 141060, 71936, 31532, 18865, 983, 31780, 14157,
    90476, 46620, 39578, 191062, 14360, 47756, 115935, 150921, 23746, 144175, 31723, 17462, 76866,
    17549, 23928, 60486, 39016, 92075, 30791, 62092, 56573, 87388, 7337, 155589, 162078, 66306,
    3088, 47477, 8603, 51434, 8047, 30347, 109134, 102517, 161893, 220594, 149464, 178337, 172873,
    191247]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [17112, 46004, 52, 33664, 50274, 46031, 49204, 25172, 150012, 94617, 60435, 33392, 46245,
    183774, 17434, 49465, 31677, 13929, 50880, 130517, 135039, 13706, 134253, 29766, 61113,
    141148, 141531, 49258, 5699, 17340, 54652, 6044, 150185, 17378, 46720, 105213, 70820, 19631,
    150070, 95225, 25598, 46542, 38919, 6010, 150083, 25844, 30830, 137051, 6700, 147821, 150144,
    31707, 144188, 39161, 633, 101363, 31847, 101396, 97492, 150195, 168460, 79993, 56029, 59845,
    72130, 105222, 39704, 56011, 766, 150298, 90802, 6734, 65998, 23575, 35031, 49332, 155387,
    126858, 39193, 130132, 161581, 81866, 71819, 101424, 150265, 1280, 154610, 165796, 31640,
    139308, 150229, 72102, 60486, 14107, 136912, 17567, 136443, 30845, 97544, 134318, 150169,
    35816, 153873, 92644, 24528, 167944, 98595, 161129, 20014, 30167, 72407, 164843, 26430, 41010,
    102166, 68859, 149514, 7522, 87305, 59694, 115539, 167863, 7545, 82140, 119614, 68865, 60900,
    140259, 18973, 92567, 103834, 87396, 62113, 34844, 98002, 34862, 129569, 141832, 46876, 7039,
    27361, 150492, 90944, 162902, 178475, 70879, 150346, 23948, 26469, 98207, 24576, 21770, 61503,
    54768, 81538, 109285, 68061, 41861, 150787, 68981, 73760, 51243, 105598, 8197, 49616, 42066,
    29947, 105813, 1344, 150426, 150454, 129567, 35728, 56684, 34969, 52855, 150399, 71602, 77331,
    109218, 82238, 110859, 35413, 181371, 36469, 9559, 143776, 2608, 27459, 82535, 124256, 49877,
    53401, 94811, 9280, 53574, 142020, 188302, 150851, 69286, 82426, 119968, 158305, 14847, 55598,
    101899, 57186, 41518, 150691, 67902, 20425, 52579, 73075, 79043, 61588, 98532, 78471, 41625,
    7616, 72797, 14791, 95545, 159598, 36402, 82384, 82074, 63429, 47069, 60743, 49600, 22789,
    137474, 165387, 140119, 95804, 47477, 68971, 8019, 36218, 15299, 2800, 72953, 128482, 64113,
    15374, 149588, 26904, 30091, 150889, 15917, 120140, 134494, 174890, 87737, 8850, 24743,
    183499, 145079, 98249, 144491, 150560, 9031, 150902, 35974, 105899, 60054, 91386, 126118,
    98816, 14900, 19032, 151014, 151024, 116143, 151049, 57637, 91797, 197214, 199124, 223124,
    128013, 191376, 191395, 151091, 151113, 128244, 55133, 151132, 158227, 211963, 129638, 55175,
    10039, 53763, 156097, 30490, 163420, 122715, 211053, 42918, 106387, 217721, 121016, 151248,
    151273, 60251, 217101, 88306, 156162, 151282, 192216, 123247, 180443, 53830, 22540, 196029,
    145720, 172313, 180488, 151407, 16251, 212945, 151414, 93563, 191504, 151450, 118998, 151479,
    215812, 93573, 188344, 151508, 156309, 151539, 151583, 106992, 191546, 151605, 185174, 191027,
    85281, 86870, 151651, 166236, 125522, 10795, 151696, 116793, 151722, 16349, 86724, 202548,
    151744, 50078, 169746, 202596, 48591, 151836, 142733, 123567, 99953, 60318, 151865, 77644,
    28714, 100078, 151920, 151941, 160501, 58412, 58444, 44289, 182308, 152021, 152037, 119405,
    83813, 152069, 44364, 206615, 152108, 48688, 122185, 162096, 50191, 146984, 44504, 79019,
    213102, 152170, 37644, 86962, 107602, 135930, 5025, 138701, 89194, 215190, 190866, 100211,
    89210, 164035, 191194, 31413, 118524, 94375, 164111, 178971, 185620, 129092, 89273, 134663,
    107704, 149491, 152298, 130682, 188693, 220285, 89375, 172925, 23247, 152361, 173101, 152377,
    107877, 100556, 48869, 50739, 129205, 204681, 217931, 152412, 50752, 118615, 177115, 140931,
    140949, 45114, 160773, 104433, 138900, 12370, 152432, 55372, 152463, 12454, 38153, 38213,
    68277, 154855]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [152470, 197586, 118642, 211895, 38318, 152511, 65218, 191626, 214395, 84478, 154523, 198440,
    152553, 152566, 113527, 182827, 154248, 152601, 152614, 23333, 138980, 16778, 152630, 66860,
    66878, 152668, 152687, 89701, 100870, 164479, 162438, 194168, 152716, 215278, 45497, 152736,
    213799, 191664, 118944, 71687, 124456, 202829, 104546, 118758, 211623, 153075, 153100, 175961,
    219748, 124507, 170964]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 38715, 5519, 25399, 17178, 25154, 18689, 49169, 30717, 62530, 54184, 59551, 159356, 13893,
    21571, 153721, 134738, 223, 90, 78268, 254, 21930, 33752, 30776, 343, 278, 72013, 134150,
    29830, 34030, 52551, 1067, 59678, 53214, 25214, 39147, 113847, 23928, 34092, 196639, 78879,
    140072, 29864, 76571, 34047, 14157, 62417, 76874, 30808, 5928, 39036, 62829, 14189, 34196,
    55448, 1309, 185970, 24237, 120858, 86592, 87208, 144100, 111604, 21545, 14119, 62628, 66025,
    34391, 54621, 56535, 118852, 178174, 40268, 129943, 73684, 9544, 8683, 98763, 168954, 36331,
    130833, 167896, 14977, 121846, 105353, 41652, 153804, 53378, 20715, 168389, 73280, 22345,
    121887, 2018, 20842, 2053, 155887, 197938, 173594, 153964, 47537, 170994, 153361, 154639,
    67672, 155034, 188877, 50469, 47185, 15008, 67749, 32000, 125827, 85882, 1728, 1765, 98064,
    109002, 20573, 20192, 77020, 66281, 15131, 153891, 121547, 154372, 59771, 115571, 72879,
    147973, 115802, 9212, 85789, 71397, 54797, 8657, 189734, 150829, 51843, 97113, 159731, 42518,
    126286, 213457, 154003, 209761, 156091, 222690, 71292, 191797, 116502, 43282, 213533, 61668,
    93596, 62276, 36799, 219714, 74068, 21257, 191829, 37183, 11740, 175875, 44528, 149041, 77667,
    94388, 145608, 154468, 12075, 81074, 118573, 107916, 12320, 170283, 16736, 38184, 170366,
    160788, 75982, 174594, 173319, 70463, 216199, 120784, 191862, 221781]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [5527, 49192, 46137, 134197, 46053, 18720, 19501, 126841, 154598, 23746, 21601, 33810, 46216,
    126, 108911, 17412, 55723, 62916, 120817, 13865, 153733, 78172, 50870, 55778, 17447, 54059,
    121760, 81779, 50982, 53431, 56247, 174853, 41360, 59614, 147789, 85131, 154300, 95582, 63653,
    66499, 73644, 55073, 97681, 34629, 15516, 46751, 14360, 114022, 22692, 101682, 97908, 47777,
    155578, 158733, 98089, 139355, 2505, 102179, 145623, 20665, 90168, 93086, 64103, 47910, 96372,
    105937, 137762, 186421, 88139, 42767, 174506, 149464, 187725, 163542, 174221, 83639, 89140,
    83916, 44585, 185575, 176449, 156749, 190311, 123965, 216947, 195645, 59247, 117721, 29443]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [33654, 19397, 5527, 134168, 153155, 52483, 134197, 103306, 23746, 126845, 17518, 144833, 568,
    76648, 118845, 29748, 17952, 61006, 306, 54535, 115478, 2322, 126, 33891, 147789, 39016, 5972,
    141237, 55723, 134233, 919, 14277, 49371, 15518, 23567, 39774, 34227, 103521, 53431, 26685,
    47401, 57116, 41776, 153352, 2901, 15501, 51978, 55800, 72299, 5894, 153260, 6029, 49711,
    25637, 144980, 63251, 29957, 7573, 80289, 56617, 76927, 56247, 98089, 139355, 86009, 49811,
    56323, 163128, 174853, 67072, 22834, 52569, 174918, 64653, 163542, 4670, 163927, 185575,
    221527, 48975, 175435]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [33654, 55392, 19397, 5527, 134197, 71919, 50870, 17518, 21601, 110619, 29748, 568, 61006,
    55723, 13865, 33891, 120817, 79102, 76648, 147789, 49711, 59614, 17447, 14277, 945, 39016,
    154536, 19656, 96541, 34227, 34190, 153352, 2322, 80194, 15516, 119081, 96708, 47777, 76927,
    26685, 47401, 15240, 141237, 36576, 2901, 51978, 24070, 34629, 31917, 49371, 67772, 6029,
    130830, 128353, 114022, 63251, 103521, 97908, 29957, 7573, 86610, 171964, 95523, 34897, 86009,
    49811, 145623, 20667, 68886, 67072, 22834, 112276, 99049, 154300, 15501, 219434, 88139,
    182028, 163542, 112679, 166217, 168369, 156556, 124874, 44338, 185575, 81090, 5467, 195645]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [33654, 19397, 134168, 52483, 134184, 21601, 23746, 33810, 306, 126845, 17518, 18720, 81760,
    46216, 62411, 118845, 153733, 120817, 71935, 115478, 21591, 126, 17952, 147789, 39016, 23567,
    81779, 14360, 174853, 14277, 5894, 49371, 15527, 5972, 19632, 60550, 34227, 47777, 53431,
    76927, 26685, 115941, 136182, 2901, 73644, 55800, 31917, 153260, 54072, 46751, 110298, 96787,
    29957, 80289, 155578, 56247, 26398, 86009, 49811, 102198, 141237, 90168, 101832, 174918,
    102516, 194176, 42460, 99189, 64653, 83639, 153694, 211407, 155312, 160658, 221527, 180050,
    5455, 195645, 59247, 76093, 192958]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 33654, 25399, 153146, 5527, 5519, 17178, 19397, 22429, 49169, 52483, 153159, 134197, 209,
    134748, 17269, 110457, 134168, 306, 17952, 103306, 59551, 17518, 134233, 14061, 21571, 55717,
    33726, 61002, 71921, 110619, 81760, 19632, 144833, 568, 76623, 76583, 919, 34022, 72276, 88,
    118845, 19408, 72013, 39036, 39147, 115478, 53214, 24177, 126, 19808, 78120, 5860, 46670,
    153221, 29748, 1210, 5965, 62829, 34047, 95636, 20490, 6546, 76648, 97690, 134296, 15518,
    39774, 39851, 59619, 2462, 2322, 13893, 30808, 95472, 49371, 23567, 67772, 6029, 61992,
    134428, 153361, 8185, 31917, 29864, 54673, 39016, 5972, 49711, 114798, 6640, 144980, 180226,
    154316, 9484, 141740, 155560, 17781, 97774, 77226, 101775, 105318, 86009, 40330, 41652, 47401,
    141237, 7952, 174877, 41776, 9229, 105983, 2095, 57405, 71414, 131462, 153352, 2901, 168952,
    14277, 55448, 97669, 153260, 101665, 174793, 31992, 175440, 103521, 57006, 29957, 7273, 26189,
    129547, 211908, 24547, 56617, 1728, 1765, 98064, 35156, 20192, 102156, 7054, 17809, 118872,
    129943, 115637, 15129, 153890, 56323, 135871, 168389, 174853, 115789, 148711, 52569, 122943,
    141255, 9212, 21676, 32166, 126088, 189734, 51810, 134541, 186164, 153391, 8950, 36329, 64653,
    120227, 116502, 206716, 43286, 93609, 80850, 127586, 4252, 194603, 21257, 151885, 158911,
    128984, 107348, 130105, 175875, 44422, 44528, 107574, 221527, 220370, 194104, 208151, 48975,
    170366, 135575, 212168, 196463, 216199, 67393, 175433, 33519, 101184]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [30717, 13577, 25154, 33684, 31510, 78109, 61860, 159356, 147789, 153771, 250, 113847, 1309,
    126845, 18728, 76874, 25637, 78879, 34196, 118852, 62530, 55800, 5894, 33599, 67638, 110298,
    56535, 1539, 49811, 115661, 53378, 36450, 8526, 36035, 17880, 164779, 90833, 154639, 74068,
    160788]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [13525, 158130, 30717, 13577, 25154, 29779, 18716, 78109, 70713, 31568, 62411, 153769, 97320,
    17698, 18728, 67638, 131034, 51122, 49811, 126845, 67917, 110188, 167900, 22502, 130156,
    47313, 1539, 82146, 53378, 164779, 174918, 30571, 108697]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [13525, 13577, 29779, 33684, 18716, 61860, 17447, 31568, 25454, 6526, 186097, 23125, 97320,
    22315, 17698, 76874, 131034, 61893, 33752, 67638, 114022, 126994, 130156, 115661, 122237,
    17880, 79457, 154631, 36600, 53632, 8237, 24142, 163542, 185575, 30571, 100764, 165121]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [30717, 13577, 25154, 33684, 78109, 61860, 159356, 18716, 52503, 23746, 147789, 153769, 178,
    62411, 113847, 126845, 97320, 17698, 18728, 76874, 110188, 153294, 67917, 5894, 110298, 56535,
    122653, 1539, 49811, 82146, 53378, 26698, 63519, 90833, 154639, 174918, 24049, 62276, 175164,
    59247, 108697]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 33654, 25399, 5527, 5519, 19397, 49169, 33684, 134197, 17447, 306, 209, 134738, 17269,
    25454, 33891, 5804, 29779, 33752, 59551, 55723, 103306, 13623, 29748, 60848, 250, 13893,
    61006, 22315, 71935, 72013, 76648, 110619, 53214, 76583, 5860, 39774, 144833, 6526, 81760,
    15516, 25637, 55843, 568, 34227, 1309, 154536, 49711, 528, 175519, 6640, 72276, 153221, 39016,
    148447, 34047, 114798, 34190, 30776, 19808, 72299, 76874, 34391, 49371, 34022, 167896, 81832,
    168954, 8237, 88, 31917, 14277, 29864, 54673, 134288, 30808, 66025, 67638, 67772, 46620,
    118852, 168535, 141237, 2018, 20842, 21676, 153352, 111604, 153363, 53632, 2322, 24070, 25214,
    46490, 5928, 1210, 119081, 174793, 175440, 96867, 103521, 67835, 57006, 57022, 7573, 7594,
    177277, 56247, 19088, 101775, 102156, 105318, 40268, 118872, 129943, 56323, 41652, 47401,
    9525, 15240, 164853, 147973, 57116, 60040, 41776, 22345, 8526, 122943, 186705, 112276, 9212,
    9225, 154300, 17880, 105983, 131462, 51810, 2901, 9435, 134541, 110784, 15501, 39106, 59678,
    33599, 67672, 6029, 155034, 50471, 101665, 49756, 1314, 114022, 111638, 110637, 26534, 29957,
    14640, 86610, 155560, 129547, 211908, 1728, 62138, 101743, 50493, 97774, 98089, 34897, 86009,
    178174, 98121, 18120, 15662, 15131, 115661, 122237, 35902, 72879, 163128, 73280, 67072, 22834,
    52569, 24663, 1981, 2053, 175592, 96285, 161167, 79457, 8657, 64327, 154631, 21685, 189787,
    191367, 209086, 120227, 68211, 182028, 43286, 10527, 213533, 186757, 163542, 74068, 112679,
    80850, 127166, 4187, 10843, 168369, 21257, 156556, 48641, 124874, 163887, 44338, 11740, 75115,
    130105, 44392, 89114, 44528, 185575, 129076, 220370, 194104, 208151, 165030, 37893, 125591,
    144307, 100765, 177938, 38184, 160788, 75982, 155269, 135575, 101184]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [13525, 17178, 18689, 38715, 31568, 159356, 50870, 71919, 17518, 76571, 80194, 54621, 103653,
    81779, 154488, 36576, 62530, 945, 158016, 86592, 96708, 125324, 8185, 51978, 23125, 921,
    14119, 1243, 39036, 19660, 78879, 56535, 31994, 97908, 129987, 199069, 20573, 145623, 115571,
    20667, 68884, 7952, 15834, 42000, 77458, 64653, 74692, 187869, 89502, 170366, 174594, 12831,
    67393, 191862, 193029]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [13525, 13577, 17178, 22429, 31568, 111218, 110457, 14061, 71919, 61860, 134235, 78120, 130830,
    61893, 153159, 80194, 19632, 53288, 73639, 945, 95472, 39036, 2095, 8185, 23125, 33726, 17518,
    921, 39851, 59619, 186097, 31992, 140749, 56617, 171964, 199069, 207586, 98064, 102134, 72749,
    153890, 150557, 68884, 7952, 136109, 77458, 3011, 64653, 173183, 181146, 165121, 12831,
    218483, 216173, 216199, 175433]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [13525, 13577, 18689, 13557, 46064, 110457, 38715, 71937, 13741, 14061, 71919, 31568, 81779,
    23977, 153159, 80194, 34556, 53288, 61893, 36576, 62530, 945, 158016, 97628, 8185, 51978,
    87766, 73639, 47152, 30099, 1243, 61077, 78879, 26048, 31992, 140749, 129987, 199069, 20573,
    68755, 153890, 145623, 150557, 112203, 109016, 7952, 79384, 15834, 77458, 23125, 64653,
    119305, 164016, 89502, 181146, 174594, 12831, 191862, 193029]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [153146, 17178, 18689, 22429, 38715, 25154, 110457, 153155, 31568, 14061, 159356, 30717, 78120,
    19632, 17518, 134150, 79102, 147789, 39036, 34101, 62530, 21571, 919, 54621, 86592, 78879,
    8185, 23125, 62829, 95636, 56535, 31992, 24547, 171964, 98064, 153890, 115571, 7952, 174853,
    189734, 64653, 206716, 128984, 175875, 12320, 170366, 174594, 216199, 67393, 175433]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 33654, 25154, 5519, 17178, 19397, 30717, 13577, 52483, 23746, 134748, 18728, 21571, 134184,
    62530, 209, 159356, 126845, 21545, 134168, 153155, 254, 78109, 33810, 17518, 134150, 17952,
    306, 81760, 29748, 78268, 110188, 6582, 88, 118845, 185970, 115478, 34030, 21930, 919, 134233,
    144833, 46627, 24177, 31956, 113847, 196635, 24347, 23567, 39147, 78879, 21591, 34316, 126,
    5894, 95472, 5965, 120871, 76874, 147789, 84995, 153221, 2322, 34691, 49371, 39016, 67772,
    39036, 19632, 167896, 34227, 180226, 2462, 109276, 41776, 92869, 153294, 141255, 154639,
    174918, 71921, 130833, 14157, 55448, 5972, 6029, 49711, 46749, 110298, 56535, 144988, 63327,
    59654, 62074, 145002, 80289, 155578, 26572, 161735, 17781, 134428, 53431, 90076, 1539, 15131,
    26685, 102198, 67051, 121547, 40330, 150540, 91676, 141237, 168389, 47860, 63477, 73280,
    174853, 3073, 180314, 115802, 153817, 36035, 136182, 71397, 153361, 153391, 8950, 51197, 1067,
    153260, 135233, 114059, 63138, 57006, 26161, 7679, 56617, 76927, 20192, 7054, 49811, 15150,
    56323, 40289, 63081, 137467, 148019, 112189, 53378, 36450, 114191, 23826, 2006, 126088, 57405,
    115708, 189734, 102516, 35662, 186164, 159731, 145499, 209749, 183550, 182998, 159791, 221038,
    126286, 106225, 192307, 190947, 127027, 222718, 68211, 116502, 83071, 106674, 154026, 61668,
    211217, 62276, 180534, 95602, 222661, 154778, 221771, 128316, 60963, 4670, 21257, 153694,
    175875, 160563, 44422, 44528, 144893, 155312, 81036, 83933, 107574, 221527, 94388, 180050,
    107916, 90458, 154873, 154890, 75982, 108068, 199762, 192074, 154901, 203276, 153648, 213704,
    201957, 147566, 59247, 70370, 186497, 196371, 192958, 175435, 161103]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25399, 54184, 13632, 46216, 34092, 19777, 52503, 153189, 141060, 14370, 1210, 20490, 30776,
    15527, 76571, 186151, 97289, 19408, 149, 33752, 178, 30808, 34391, 154947, 34047, 96709, 6528,
    34196, 162926, 99037, 32166, 5928, 38987, 34472, 67672, 54072, 60550, 191062, 87208, 131138,
    118852, 56489, 7502, 41652, 22834, 115941, 66334, 113909, 2018, 85789, 120963, 73644, 137903,
    74068, 119094, 154052, 78620, 91302, 5455, 50775, 167496, 160790, 207569, 186356, 38450,
    191862]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22429, 18716, 13632, 103306, 97320, 59551, 141060, 134197, 153189, 72013, 52816, 620, 52503,
    568, 125406, 17698, 97690, 134296, 1210, 76583, 20490, 46670, 97289, 14277, 30808, 15518,
    34047, 40283, 82146, 67072, 115941, 60040, 63519, 99037, 90833, 19408, 178, 6746, 1130, 31792,
    136012, 154947, 191062, 96709, 7573, 147988, 1728, 1765, 102156, 41652, 7952, 70990, 163128,
    22834, 115789, 1925, 52569, 122943, 112276, 153352, 24049, 184032, 88477, 93596, 36825,
    138361, 154052, 174239, 154807, 167411, 78620, 5455, 111090, 110052, 121495, 12776]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [25399, 5527, 22429, 49169, 33684, 103306, 17269, 134197, 34047, 568, 620, 97690, 134296, 30808,
    20490, 166502, 33752, 78120, 34391, 15518, 7573, 1728, 13893, 19408, 31917, 14277, 5928,
    59678, 1130, 23928, 67672, 1210, 60550, 103521, 70843, 118852, 24547, 1765, 54876, 102156,
    105318, 41652, 163128, 67072, 22834, 115789, 60040, 153352, 2901, 112339, 43286, 171285,
    88477, 93596, 93609, 74068, 208151, 12320, 160788, 38450]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [18716, 13691, 81177, 103306, 103369, 13632, 23770, 60508, 141060, 153189, 15527, 620, 19777,
    87272, 52816, 97690, 134296, 38987, 34472, 20490, 186151, 97289, 149, 178, 52503, 96709, 6528,
    162926, 72422, 53274, 82146, 70990, 67072, 115941, 63519, 113909, 99037, 32166, 90833, 19408,
    55717, 31792, 23928, 54072, 136012, 60550, 154947, 191062, 26127, 105417, 131138, 118852,
    1765, 102156, 40283, 15171, 186691, 22834, 115789, 1925, 52569, 56820, 15278, 158202, 85789,
    153352, 120193, 137903, 160340, 167411, 78620, 94569, 5455, 160790, 207569, 110052, 12776,
    84948]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [5527, 38715, 49169, 18689, 46031, 55392, 30725, 94617, 60445, 17412, 25459, 50870, 62530,
    18754, 209, 134197, 55723, 31589, 55741, 90626, 55745, 60848, 71919, 17447, 17308, 46064,
    38817, 250, 55770, 140038, 21571, 5804, 5699, 278, 921, 945, 105213, 38915, 72500, 155034,
    154538, 76874, 59678, 46751, 19656, 95225, 15516, 86587, 53097, 150185, 29864, 66025, 118962,
    18907, 24237, 101363, 120858, 101250, 150313, 46670, 637, 101408, 26041, 30830, 39407, 76571,
    144915, 101396, 34030, 96541, 78879, 26048, 53214, 22750, 136926, 50536, 49719, 19678, 51108,
    119081, 6526, 155338, 1192, 6420, 113804, 103750, 158016, 154488, 150298, 819, 70820, 72148,
    72346, 140072, 67672, 150169, 50964, 87154, 23928, 95496, 162902, 68755, 56684, 115243,
    145623, 50469, 154661, 59694, 130540, 97889, 91605, 47246, 112149, 67717, 181345, 97928,
    26148, 22771, 77050, 29972, 52647, 56323, 153950, 115571, 25598, 61396, 154640, 7573, 22503,
    103834, 56237, 35108, 118852, 62113, 129987, 126994, 20573, 153873, 40258, 144449, 73155,
    73169, 201367, 72879, 111799, 146055, 54908, 9212, 154300, 41861, 15834, 55570, 47577, 157558,
    69351, 73870, 102451, 153344, 154631, 62182, 79043, 15501, 24070, 14977, 92486, 92665, 66161,
    29957, 162949, 199086, 56392, 7616, 168920, 150452, 141740, 35728, 125962, 61426, 193400,
    163050, 24393, 32033, 164744, 98089, 20192, 135304, 67861, 35902, 15240, 153804, 111790,
    20667, 68884, 36402, 81301, 131687, 112245, 49600, 137474, 57090, 2633, 73727, 73312, 47477,
    109285, 2018, 126053, 2681, 157513, 17880, 2766, 30042, 155887, 95582, 98763, 51446, 51843,
    47921, 66499, 150861, 41463, 114225, 8797, 66520, 8828, 80565, 41518, 69062, 8159, 163088,
    136606, 90691, 36576, 158070, 105594, 124293, 54443, 51978, 24799, 82364, 15008, 105431,
    95523, 79312, 72415, 86789, 47401, 73188, 213380, 67950, 61456, 111816, 90168, 168852, 73280,
    147973, 143776, 66342, 140119, 22345, 112276, 79384, 66251, 54917, 41876, 197938, 159629,
    94811, 2197, 63653, 53574, 142020, 87671, 178510, 9356, 103887, 2919, 98532, 35686, 78467,
    97041, 101665, 97908, 51212, 86610, 36339, 112037, 67072, 150748, 121887, 2828, 47910, 155654,
    98334, 112109, 2948, 109373, 211922, 145106, 142103, 220631, 157577, 137678, 9753, 145475,
    206286, 180331, 163184, 149670, 82778, 57533, 219434, 97113, 157610, 82810, 163242, 116143,
    69614, 42460, 165236, 146208, 3357, 159769, 181878, 183550, 64538, 137810, 87965, 186421,
    192442, 163306, 174667, 88087, 128107, 3498, 88139, 213457, 169233, 154003, 192467, 99346,
    208347, 138012, 64764, 42844, 211053, 207185, 10141, 16074, 42994, 129664, 102689, 153402,
    176014, 156117, 130455, 128299, 145504, 3816, 132478, 16174, 3824, 88394, 21170, 156180,
    189026, 116518, 201448, 23150, 53870, 192590, 174506, 184501, 140143, 123318, 142423, 156237,
    192595, 187742, 171309, 184081, 163542, 148097, 43418, 62246, 163573, 163590, 151492, 36799,
    219714, 79630, 170628, 74068, 185141, 163625, 203394, 112679, 163632, 188376, 165735, 58076,
    163687, 157829, 28367, 174695, 179890, 139527, 163738, 202571, 163782, 190158, 169703, 77619,
    4711, 4853, 162150, 91437, 112929, 156556, 48641, 163861, 83745, 37287, 176626, 163894,
    156622, 11740, 75115, 110978, 11894, 163968, 32364, 89210, 120475, 164016, 164048, 122495,
    129092, 190311, 164145, 134663, 174269, 117345, 100364, 220106, 149491, 188555, 222091, 89334,
    113096]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [175266, 172948, 114777, 208910, 138809, 176932, 48869, 117490, 103491, 129205, 5381, 5395,
    37995, 192249, 143197, 129267, 75866, 160773, 81090, 48941, 5467, 59010, 38184, 216104,
    154853, 123965, 164300, 154577, 223029, 52711, 154213, 206172, 75982, 60352, 155269, 113469,
    12635, 193935, 164341, 164374, 152612, 133854, 62657, 153672, 164422, 164448, 174594, 207368,
    168226, 126778, 31424, 192938, 152701, 29355, 31023, 119138, 192954, 220699, 220711, 118673,
    164541, 30624, 157200, 13008, 30649, 195092, 16895, 173793, 164566, 183717, 176020, 139144,
    29542, 164643, 184371, 193002, 186438, 124456, 118758, 118041, 162850, 13417, 153100, 191862,
    193029, 29680, 59515, 22405]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [5540, 52, 21528, 55380, 49192, 25399, 13565, 17178, 25189, 100, 18785, 13623, 46220, 38772,
    22315, 30776, 61154, 50894, 49465, 61040, 55778, 84986, 134253, 97350, 13865, 126, 50907,
    59577, 21930, 31255, 31058, 153721, 76474, 90048, 23749, 21601, 14308, 23533, 13741, 1243,
    71563, 23556, 124990, 34323, 15527, 25715, 17476, 140703, 29766, 113776, 148467, 188877,
    32649, 166502, 97681, 34629, 26089, 25702, 87273, 144188, 39161, 589, 50982, 104629, 56153,
    80699, 81761, 25619, 54661, 113756, 49403, 17646, 18839, 34318, 47185, 39312, 81779, 6478,
    46626, 130983, 79997, 40074, 33599, 54059, 95238, 62972, 54517, 150205, 55514, 186097, 22688,
    56605, 211908, 207586, 158733, 46899, 76982, 112189, 109016, 35945, 165455, 32533, 67902,
    98932, 6795, 111256, 141700, 63008, 165356, 32848, 78340, 92818, 104768, 1508, 35156, 169016,
    90944, 77235, 32050, 14770, 150346, 27067, 34991, 20254, 125324, 155525, 118172, 158383,
    153292, 20346, 2738, 115887, 162143, 119949, 8683, 68078, 23088, 186749, 26523, 82456, 68583,
    48015, 59830, 97813, 68603, 56954, 188934, 168952, 25214, 59857, 72315, 53048, 61279, 26534,
    19997, 51298, 47777, 155578, 125847, 179372, 63051, 24479, 176107, 148017, 79409, 68911,
    110803, 78440, 95754, 73305, 30240, 159560, 111277, 40770, 157550, 8734, 118126, 68081,
    121381, 2216, 56522, 96095, 30091, 139408, 173901, 26958, 35621, 109159, 26974, 2982, 8237,
    155929, 215490, 64360, 93273, 191110, 120208, 174961, 193093, 42718, 10125, 93396, 182028,
    106596, 214416, 93514, 83157, 165519, 114389, 153439, 176160, 174221, 166217, 33469, 116826,
    19255, 151832, 104932, 160415, 44149, 221185, 97248, 37172, 151924, 157880, 207524, 189541,
    162380, 121674, 136558, 48845, 96515, 124897, 182561, 152412, 23250, 50235, 195645, 65646,
    197617, 220213, 13285, 104596, 65756, 164635, 84869, 90012]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [24148, 54031, 134130, 153175, 33726, 52508, 18720, 103307, 17942, 95283, 140713, 90127, 159352,
    101435, 55711, 126866, 130774, 39748, 14351, 49494, 46268, 306, 84963, 38883, 54804, 195417,
    97422, 199048, 78859, 79106, 39371, 115850, 19604, 13829, 51173, 1067, 149295, 174765, 56107,
    24536, 175758, 72547, 105899, 60054, 27169, 155811, 98286, 92240, 153963, 155685, 153332,
    104729, 8930, 130380, 154790, 199321, 100635, 193855, 211895, 108062, 220753, 105150, 157388]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [5505, 46004, 33664, 22549, 17942, 90, 90477, 17698, 61006, 84963, 72013, 306, 17378, 51068,
    21545, 19463, 62763, 24328, 97418, 167896, 26265, 23948, 55598, 38883, 34521, 25844, 46576,
    31994, 167863, 20109, 63593, 33752, 343, 14119, 46490, 22578, 6502, 79106, 105813, 98002,
    175758, 14791, 82179, 60054, 27169, 64067, 81697, 64225, 82486, 104729, 69394, 213819, 165689,
    33335, 21257, 75901, 211895, 89697, 206576, 105150, 124507, 191732]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [24148, 54031, 134130, 22549, 103307, 17942, 90477, 76441, 18720, 1261, 140713, 90127, 147865,
    164695, 126866, 17698, 72013, 25844, 97418, 6260, 33799, 343, 19604, 121247, 306, 130774,
    34521, 46576, 84963, 13706, 38883, 46490, 79106, 149295, 174765, 56107, 27169, 64067, 101609,
    153963, 164787, 104729, 107134, 154790, 90358, 48596, 194946, 206584, 193157, 105150]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [24148, 134130, 153175, 33664, 17942, 18728, 1261, 31677, 101435, 33752, 159352, 39748, 72013,
    19501, 84963, 130774, 17378, 76893, 120817, 97422, 54804, 25844, 149295, 39371, 343, 19604,
    13829, 14119, 62628, 1067, 46490, 165797, 174765, 87396, 175758, 87546, 60054, 27169, 64067,
    124788, 101907, 155685, 104729, 151444, 130380, 21257, 220446, 100211, 84032, 193855, 211895,
    120601, 108062, 220753, 193157, 105150]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [5505, 52, 19397, 46004, 25399, 13557, 33664, 88, 150012, 110619, 29748, 38772, 17942, 31518,
    183774, 32518, 50880, 49465, 30776, 22570, 13623, 22315, 80194, 61113, 306, 13893, 49258,
    29779, 33891, 31677, 19443, 61006, 84963, 62763, 59551, 153721, 13929, 33752, 46245, 134738,
    79102, 72013, 90477, 23533, 13706, 29766, 14119, 72299, 60486, 150205, 101424, 39106, 148447,
    101315, 90802, 5687, 39777, 19808, 59845, 46540, 1243, 1280, 72130, 105222, 166502, 6795,
    13741, 47152, 34521, 25844, 167896, 34190, 79997, 49403, 568, 81225, 81779, 34227, 6640,
    199069, 110784, 70919, 46490, 34391, 62802, 22578, 167863, 26265, 78340, 23948, 68857, 179535,
    141237, 2800, 47567, 25214, 30808, 5928, 1309, 55843, 96708, 53048, 149514, 31994, 92644,
    60900, 98595, 1728, 98002, 207586, 62138, 97774, 76982, 34897, 14791, 191294, 21770, 40289,
    148017, 125324, 148039, 82179, 109016, 164853, 118172, 47069, 56865, 128154, 166650, 15299,
    164890, 56507, 55598, 73803, 166132, 150889, 97797, 49951, 67902, 82486, 77458, 2901, 183786,
    73639, 168952, 8237, 111638, 115539, 96867, 26534, 63251, 7545, 165676, 155560, 125948,
    129547, 211908, 161129, 46876, 161820, 50493, 86166, 7735, 18120, 41652, 181371, 36469, 22789,
    95804, 9225, 2053, 164780, 21676, 73774, 79457, 159560, 164906, 2174, 173594, 164787, 68081,
    79496, 49902, 9371, 57186, 48033, 8850, 155072, 15447, 97828, 136109, 166718, 55073, 42274,
    204527, 191376, 151117, 119305, 71284, 126445, 151282, 213877, 192538, 182028, 33335, 33354,
    95712, 213533, 186757, 153425, 193225, 166217, 127166, 206647, 19255, 220049, 99937, 151836,
    74692, 123567, 21257, 187329, 107289, 151920, 75010, 121087, 91990, 195304, 185575, 164035,
    194104, 165046, 165071, 220541, 195482, 190365, 143165, 161450, 89502, 104433, 29204, 211895,
    221508, 89701, 70468, 192968, 103629, 153516, 185921, 117905, 153532, 84871, 180963, 90014]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [5540, 60429, 55380, 21930, 13865, 21601, 18785, 343, 24328, 17378, 17476, 46187, 23749, 134253,
    84986, 97681, 38883, 113776, 141531, 34629, 121760, 25619, 80691, 130983, 77235, 47658, 95238,
    39161, 113756, 25928, 186097, 56535, 169016, 32050, 112189, 30240, 102327, 137339, 32533,
    59830, 98938, 18892, 120817, 188877, 50982, 55514, 111256, 63008, 51298, 20014, 47796, 175758,
    66286, 78440, 135680, 73305, 27169, 36497, 8683, 8734, 73519, 82456, 174890, 56943, 56954,
    155717, 177319, 21794, 196713, 144558, 182275, 37172, 117390, 216662, 214974, 52777, 166329,
    202745, 32451]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 13525, 60429, 17112, 103306, 141148, 31568, 136072, 101455, 25525, 39193, 158179, 23749,
    187361, 134253, 76583, 24328, 17378, 33599, 34556, 49332, 62769, 49371, 49711, 25928, 80691,
    65998, 186097, 175440, 14847, 126118, 137339, 91760, 1130, 147821, 55514, 174793, 63008,
    87396, 20014, 32067, 8726, 51934, 15917, 103349, 174890, 56943, 153363, 134541, 196713,
    104109, 80850, 142733, 37893, 107877, 121708]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 13525, 5540, 60429, 121247, 136072, 59577, 187361, 17476, 18785, 23749, 134253, 49711,
    76583, 80699, 55380, 84986, 113756, 61882, 165455, 47658, 62769, 34629, 67916, 24328, 34556,
    49371, 39161, 25928, 134318, 52535, 186097, 169016, 32050, 85082, 137339, 59830, 97681, 1130,
    33599, 147821, 18892, 188877, 63008, 203362, 56405, 51298, 87396, 154329, 47796, 77235, 66286,
    36497, 8734, 73519, 103349, 56954, 155717, 134541, 91882, 144558, 142733, 176899, 182275,
    200197, 107877, 45003, 52777, 166329, 202745, 121708, 32451]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [17112, 50274, 141148, 21930, 25525, 13865, 46137, 101455, 21601, 39193, 343, 59614, 17378,
    134253, 84986, 49332, 76583, 141531, 159356, 54652, 97681, 34629, 39016, 49711, 121760,
    130983, 21545, 6044, 147821, 30113, 18892, 39161, 165796, 188877, 61882, 65998, 150265,
    174795, 32050, 110859, 105983, 14847, 126118, 91760, 49371, 15527, 56535, 51298, 87396, 20014,
    91334, 95545, 115802, 91375, 36497, 8683, 47541, 95836, 82456, 15917, 103349, 174890, 56943,
    56954, 153363, 191797, 151444, 83269, 144558, 123490, 142733, 151941, 206615, 118573, 107877,
    204753, 202745, 121698, 32451]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 5505, 60429, 5540, 55380, 13557, 23749, 150012, 18785, 32518, 22549, 17942, 84986, 33891,
    19463, 25554, 306, 19443, 33752, 121247, 72013, 90048, 84963, 30776, 22570, 59577, 153721,
    38772, 50855, 90477, 13741, 21601, 13706, 34629, 124990, 17476, 39287, 25928, 140703, 188877,
    39777, 167896, 81779, 25619, 113776, 113756, 81225, 1144, 81761, 34333, 39106, 33599, 26074,
    148447, 121760, 95238, 6814, 97681, 72299, 38883, 34521, 34391, 166502, 131007, 78859, 150205,
    80699, 61360, 29766, 78148, 61309, 47152, 22436, 46490, 25844, 6502, 79106, 6795, 56153,
    55514, 164695, 186097, 850, 70919, 1243, 25214, 22578, 34078, 81916, 79997, 95669, 26265,
    165367, 199069, 26201, 1508, 169016, 131255, 66286, 27067, 36497, 165455, 55598, 155717,
    77529, 24328, 130983, 34190, 111256, 141700, 53048, 50457, 31994, 22688, 115539, 108984,
    96867, 165348, 63168, 26286, 56605, 165676, 98595, 78340, 207586, 41641, 47796, 76982, 34897,
    7419, 77235, 14791, 78440, 2528, 71630, 115938, 95812, 68570, 41222, 162143, 63593, 23088,
    164787, 102327, 166132, 59830, 49951, 166700, 82486, 47658, 77473, 2901, 188934, 109159,
    18341, 22198, 168952, 8237, 30099, 17646, 63008, 101998, 105813, 79229, 56405, 51298, 211908,
    20014, 131378, 32016, 164843, 32050, 14770, 18120, 80024, 36469, 73305, 119882, 115802, 91375,
    27169, 212980, 9225, 57329, 8602, 155798, 79400, 159560, 179536, 128482, 81697, 111277,
    164732, 2851, 101609, 8734, 153963, 118126, 68081, 14847, 2216, 73519, 30091, 97797, 56954,
    115319, 98475, 170834, 2263, 36600, 87766, 55073, 213819, 66648, 191376, 120216, 88071,
    106246, 193093, 209150, 198253, 71284, 164941, 213873, 182028, 91882, 83115, 33335, 93514,
    33354, 151620, 166217, 144558, 163650, 209783, 186045, 33068, 116826, 19255, 192708, 123567,
    192722, 160415, 104222, 91081, 182275, 37172, 5017, 117390, 212107, 124897, 200197, 124561,
    45003, 89502, 152412, 105091, 181324, 213639, 114613, 143341, 214958, 166275, 89697, 121515,
    108368, 166303, 52777, 166329, 84869, 32451, 191734, 202244]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [24144, 52, 21528, 25189, 61040, 17178, 97350, 13623, 55778, 61154, 87273, 34056, 104629, 62763,
    30790, 72315, 49403, 66033, 158733, 179372, 2738, 8683, 85082, 67902, 76474, 50907, 5687,
    49465, 59857, 125847, 115296, 51381, 186731, 64066, 64134, 141209, 48015, 55098, 151669,
    90358, 48596, 172964, 23250, 194946, 108205, 202745, 13285, 164635, 105150]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [23492, 25399, 46004, 19397, 49239, 110619, 29748, 13623, 136072, 71887, 13893, 134738, 52823,
    50907, 59564, 62763, 33281, 147813, 61882, 73803, 187361, 38857, 49465, 34556, 49711, 90127,
    103793, 85082, 56507, 5687, 31677, 46540, 47174, 55843, 183457, 105397, 46876, 98065, 166378,
    97774, 77226, 41000, 26652, 148015, 23948, 2053, 21676, 51231, 186731, 64067, 57186, 48033,
    67902, 222944, 42721, 180392, 192536, 194104, 216662, 202745, 180963]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [23492, 25399, 46004, 19397, 110619, 17178, 29748, 71887, 13893, 33966, 134738, 52823, 50907,
    62763, 59564, 55778, 33281, 61882, 90127, 80231, 30790, 34215, 73803, 187361, 38857, 47174,
    166421, 85082, 8850, 76474, 5687, 31677, 183465, 56540, 149508, 105397, 46876, 98065, 166378,
    77226, 7735, 41000, 103793, 148015, 23948, 186731, 79496, 73079, 24812, 192536, 75739, 49031,
    13285, 180963]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [52, 46004, 25399, 19397, 17178, 110619, 29748, 55778, 13623, 13893, 343, 134738, 31677, 62763,
    49465, 72364, 104629, 73803, 50907, 5687, 19808, 59845, 18830, 49403, 97774, 7735, 8683,
    67902, 76474, 59551, 134253, 14119, 105397, 167863, 92393, 46876, 166378, 90944, 41000,
    179372, 23948, 68857, 135680, 115887, 64067, 79496, 57186, 48015, 15447, 222944, 118831,
    192536, 166464, 151669, 189085, 21257, 48596, 164035, 216662, 157098, 202745, 13285, 180963]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [52, 46004, 25399, 13565, 33664, 17178, 90, 46216, 59614, 30776, 50880, 49465, 13623, 13865,
    55778, 61113, 22315, 134253, 23533, 126, 46245, 21930, 153721, 153733, 33752, 62763, 21601,
    49258, 141531, 46137, 71563, 21545, 14308, 5687, 72013, 25844, 150195, 34629, 80650, 90802,
    59845, 14119, 25715, 32649, 78148, 17378, 25214, 51047, 113756, 97681, 46490, 60486, 72130,
    144188, 39161, 30756, 188877, 39777, 167896, 50982, 51068, 343, 15527, 76893, 127927, 49403,
    130983, 34318, 130833, 62802, 121760, 120817, 81779, 56535, 47185, 1344, 27361, 105353, 87514,
    91760, 134344, 5928, 18892, 149514, 114022, 22688, 167863, 96867, 119716, 158733, 90944,
    32050, 23948, 112189, 56865, 68061, 55598, 67902, 47658, 36271, 33526, 30808, 1309, 162894,
    105835, 47777, 98002, 78340, 20014, 7039, 97774, 21770, 72850, 82179, 53164, 110859, 47069,
    159523, 41247, 30240, 115887, 64067, 73774, 15299, 2800, 8683, 173594, 128482, 56522, 82456,
    64193, 68583, 57186, 64225, 73551, 97813, 174890, 27295, 56954, 98932, 188934, 109159, 168954,
    8237, 34391, 26534, 19997, 63251, 51298, 155578, 87396, 144100, 175758, 150346, 18120, 153891,
    68857, 144850, 150399, 109016, 115802, 91375, 60054, 99049, 51434, 54797, 8657, 81697, 150829,
    124788, 14847, 98830, 30091, 61287, 15447, 97828, 80587, 26958, 42229, 61590, 55073, 69394,
    155929, 42274, 209761, 93396, 106453, 95584, 213873, 182084, 165519, 16251, 153425, 151444,
    62276, 144558, 127166, 151669, 33469, 99937, 151836, 123567, 130380, 21257, 83691, 160415,
    90351, 104986, 133056, 28714, 207524, 185575, 100211, 164035, 156716, 172798, 31413, 218389,
    84032, 92115, 171390, 154468, 157967, 107678, 157973, 136558, 172925, 38014, 216947, 195645,
    211895, 135575, 78713, 214974, 29443, 213799, 13285, 104596, 65752, 152980, 211623, 157417,
    195156, 124507, 191732, 13517]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [5540, 21528, 49192, 30717, 100, 25189, 25154, 97321, 18728, 76474, 159356, 13842, 17205, 97350,
    84986, 154598, 81761, 31677, 54804, 1261, 87273, 13929, 17476, 62628, 25619, 97422, 137049,
    38772, 13741, 19501, 1243, 46720, 34323, 81916, 62972, 56153, 179372, 32533, 62417, 39312,
    149295, 80699, 63008, 111638, 20109, 56605, 118172, 119949, 159560, 68078, 26523, 48015,
    68603, 104729, 1067, 6816, 26089, 54059, 23556, 79202, 6795, 56137, 79997, 53048, 92644,
    32848, 46899, 79409, 78440, 174853, 158383, 212980, 176810, 157550, 153964, 164785, 2216,
    105937, 139408, 155072, 105789, 26974, 215490, 64360, 193078, 193093, 48251, 182028, 106596,
    174221, 166217, 104932, 151924, 157880, 136314, 124897, 179077, 152412, 23250, 65646, 197617,
    117905, 16995, 84871, 90014]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [5505, 19397, 134150, 25154, 110619, 13893, 29748, 141148, 17340, 79102, 84986, 29766, 90477,
    61006, 80194, 31677, 54652, 13929, 134738, 33891, 81225, 485, 183774, 29830, 6734, 39106,
    14157, 568, 59551, 13741, 159356, 34521, 34227, 6795, 174795, 32533, 13706, 1243, 105222,
    101424, 92644, 25290, 46876, 52855, 105983, 164890, 153964, 79496, 56507, 126118, 150889,
    111596, 134494, 82486, 2901, 20435, 42066, 1280, 22578, 34190, 79993, 150265, 53048, 111638,
    7545, 60900, 125822, 98595, 129547, 1728, 91334, 7054, 61443, 14791, 15131, 95545, 148017,
    125324, 212980, 53401, 159560, 72953, 15917, 155072, 105789, 155717, 151117, 182028, 33335,
    16178, 156309, 83269, 166217, 220049, 142733, 107289, 151920, 151941, 206615, 104433, 29204,
    50235, 157098, 89701, 212873, 103176, 117905]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [5505, 21528, 5540, 49192, 17942, 23749, 13893, 134738, 33891, 13842, 79102, 61006, 90477,
    183774, 84986, 18785, 13741, 31677, 13929, 84963, 29766, 34333, 81225, 17476, 80699, 81761,
    31255, 23556, 48015, 34521, 62972, 6795, 55514, 63008, 95669, 105813, 59551, 1243, 26074,
    25619, 187272, 39312, 568, 6502, 128353, 79997, 31994, 56605, 30167, 76982, 169016, 125324,
    165654, 118172, 27169, 26523, 32533, 68603, 82486, 42066, 38772, 80194, 38883, 54059, 1280,
    22578, 34190, 111256, 186097, 53048, 111638, 98595, 129547, 1728, 131378, 46899, 14791,
    148017, 79409, 78440, 212980, 8602, 164890, 159560, 8734, 96095, 134494, 35621, 213819, 9915,
    193093, 192538, 182028, 199278, 33335, 33354, 166217, 19255, 187329, 107289, 37172, 151924,
    157880, 28913, 124897, 104433, 50235, 157098, 89701, 13325, 117905, 84871, 90014]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [5519, 49192, 49204, 30717, 134150, 25154, 46053, 13893, 141148, 159356, 154598, 54652, 118845,
    33392, 31677, 34323, 97422, 137049, 183774, 13929, 29830, 46720, 62417, 19501, 113847, 62628,
    6734, 13741, 1067, 6816, 435, 62972, 71819, 17205, 59551, 14157, 22578, 105222, 79202, 149295,
    20109, 92644, 25290, 53431, 46693, 30167, 61443, 66281, 52855, 174853, 72953, 51831, 68078,
    26515, 32533, 64166, 134494, 32237, 104729, 54059, 1280, 6566, 79993, 149528, 7545, 125822,
    50493, 98064, 109002, 46918, 7054, 72797, 121547, 82074, 105692, 81538, 189734, 159560,
    153964, 105937, 118207, 68603, 73644, 151117, 174221, 151920, 206615, 136314, 190243, 156749,
    182436, 100324, 118572, 173001, 152412, 89701, 168975]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 46004, 25154, 126841, 30725, 126, 33726, 62530, 55711, 19408, 25477, 118845, 110150,
    141529, 78268, 33810, 136957, 18720, 144171, 135039, 33392, 46216, 21930, 50894, 23746, 254,
    134150, 13623, 38857, 38817, 17340, 343, 29830, 140038, 62411, 46720, 6816, 145340, 76874,
    15527, 72063, 52551, 167896, 185970, 155381, 96851, 1067, 110198, 162894, 23770, 137049,
    46620, 130833, 1280, 46751, 166029, 31956, 191062, 65998, 26089, 96548, 6010, 76571, 633,
    59619, 79993, 31723, 34472, 115478, 126894, 14360, 17662, 78879, 54652, 14157, 23928, 140083,
    6528, 120871, 87154, 67672, 126858, 135060, 23632, 150265, 113847, 38987, 60486, 19632, 70918,
    39104, 1192, 39036, 29941, 97213, 47756, 46801, 124222, 26607, 164744, 167997, 121623, 134374,
    105308, 7834, 23666, 115539, 178180, 166551, 56573, 128436, 76927, 19092, 7757, 67028, 26447,
    159376, 35203, 137107, 7069, 56684, 129943, 15095, 35230, 121547, 34969, 63081, 15171, 92703,
    63477, 174853, 57074, 92862, 119885, 60073, 64103, 96372, 153964, 105937, 154631, 2948, 22069,
    8197, 35666, 77159, 70849, 96787, 2360, 67749, 1697, 87388, 76784, 8251, 155578, 118852,
    86754, 86054, 53431, 30167, 40593, 97774, 35816, 26398, 135306, 7054, 77020, 66143, 26685,
    153891, 68857, 122234, 113828, 59771, 95545, 41054, 143736, 200936, 112189, 20655, 9031,
    60712, 53378, 82074, 63429, 36450, 162078, 9134, 115941, 23826, 51729, 137474, 20746, 148711,
    62030, 153294, 36035, 85131, 47477, 41851, 63976, 51434, 120963, 109109, 47489, 53574, 22867,
    150834, 71022, 47962, 170994, 51888, 47658, 42025, 32237, 18341, 69078, 169094, 98532, 186164,
    15977, 103811, 22396, 2290, 135766, 125822, 154678, 85874, 34862, 102100, 80318, 46693, 24393,
    96697, 124621, 24003, 159584, 91344, 61456, 77331, 73684, 1894, 114191, 159512, 59794, 25336,
    128470, 81538, 31091, 126053, 79388, 162264, 131746, 64067, 150787, 101832, 68981, 85789,
    63619, 150639, 2774, 2802, 119707, 159629, 154405, 111604, 67472, 2286, 20472, 73644, 80289,
    199086, 143661, 157491, 20263, 159461, 8476, 9202, 81334, 15834, 92728, 94891, 159674, 48139,
    189764, 64382, 48149, 180354, 159731, 158991, 203527, 157628, 159769, 183550, 91797, 159791,
    159798, 159818, 159836, 193482, 223124, 172032, 116188, 193325, 192436, 159868, 69811, 156058,
    88095, 128107, 217489, 159875, 159903, 159913, 53749, 142240, 193530, 123162, 42748, 42767,
    30479, 187620, 88167, 151215, 93360, 159937, 95584, 3765, 19227, 138167, 16178, 157701, 43227,
    57859, 193632, 193657, 106674, 149464, 197876, 79058, 110387, 186813, 115350, 36740, 154026,
    190039, 151508, 159990, 160005, 160031, 169561, 160035, 221771, 160067, 178388, 119094, 60963,
    191027, 127566, 55301, 50048, 160198, 160224, 52144, 127180, 126659, 74464, 11146, 88843,
    151836, 182270, 99953, 208777, 160367, 213370, 158858, 11360, 104261, 133080, 37167, 160457,
    160464, 151920, 160501, 160534, 206615, 153690, 142920, 44392, 152112, 160563, 58529, 160579,
    190845, 156661, 62313, 123700, 107516, 155312, 44585, 160649, 220520, 107592, 174573, 176449,
    84030, 165272, 165586, 190915, 208610, 149805, 117290, 193817, 160675, 154470, 160688, 105061,
    44685, 136851, 139691, 5262, 160749, 162113, 176525, 130113, 220541, 91302, 143165, 161442,
    143197, 113294, 75797, 84281, 144307, 5455, 50775, 59035, 216106, 114527, 193866, 38213,
    160790, 160837, 199016, 207569, 84411, 38318, 192078, 170684, 202213, 160880]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [45263, 84478, 66827, 183195, 193942, 122533, 220356, 125451, 59247, 160924, 144718, 84636,
    157114, 29311, 183202, 157158, 192958, 118673, 84688, 161034, 220546, 222552, 65672, 161061,
    71685, 127712, 45829, 17028, 59431, 31482, 157388, 89996, 153092, 184417, 23904, 161103]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 19373, 38715, 33664, 17147, 30717, 13565, 103369, 18693, 5591, 55434, 49222, 96608, 110619,
    97321, 76484, 81177, 46118, 25492, 19442, 195, 38772, 46053, 46137, 46064, 71991, 17447,
    153721, 153191, 19501, 71936, 55778, 153733, 21605, 14119, 60550, 154598, 225, 31677, 139255,
    30908, 31780, 97422, 34156, 141060, 62628, 5990, 55853, 158144, 137035, 72170, 21537, 18865,
    148463, 6413, 13998, 54375, 33426, 22815, 38919, 110188, 25702, 90476, 128362, 17205, 97444,
    76893, 718, 150124, 149295, 30791, 161795, 141836, 18850, 13938, 983, 936, 72300, 71562,
    17462, 62900, 62916, 150231, 131176, 111680, 147837, 98046, 174415, 202130, 51466, 15374,
    97681, 46303, 150189, 19742, 34393, 25879, 39880, 105835, 20109, 39935, 59652, 92644, 47296,
    87396, 126131, 62117, 7337, 155589, 27361, 41037, 161862, 92706, 66367, 8047, 150865, 32199,
    158777, 921, 819, 34594, 47181, 39016, 95306, 92601, 19997, 47728, 47259, 102023, 77191,
    145972, 51212, 47777, 125949, 114838, 76814, 34845, 98064, 122270, 63378, 112010, 115935,
    57318, 51753, 3105, 63519, 109303, 173578, 162614, 41262, 36199, 57183, 98763, 54973, 30321,
    109333, 30339, 26867, 155696, 77465, 20037, 51514, 159417, 62182, 26974, 150979, 161893,
    199125, 3469, 197264, 220594, 27806, 161957, 93396, 116502, 205160, 106705, 174221, 191504,
    156277, 86746, 83477, 21257, 88971, 44157, 162010, 202453, 83916, 156749, 77707, 190332,
    103010, 29174]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [17178, 144114, 97282, 266, 100, 149, 38754, 25428, 94634, 187353, 14526, 39312, 55717, 76842,
    54571, 34056, 170714, 130887, 39578, 40845, 17310, 80504, 121722, 51005, 55505, 124734,
    109134, 31532, 141670, 1217, 78159, 6052, 29891, 14191, 144425, 39371, 63325, 95496, 137123,
    122856, 2392, 1695, 154316, 95691, 94769, 2567, 73375, 115828, 145953, 150921, 33326, 155737,
    42259, 21810, 42359, 71178, 163324, 77612, 37413, 211383, 178337, 164008, 102961]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [17178, 149, 94634, 71921, 38754, 380, 25428, 49239, 52503, 71376, 134168, 61113, 130811,
    127904, 766, 187353, 55717, 141138, 159356, 5894, 113728, 34056, 136072, 21571, 78159, 53214,
    121722, 51005, 86592, 19777, 55505, 47269, 154316, 35085, 94769, 105657, 121326, 109134, 88,
    223, 31532, 1217, 153260, 63325, 154669, 122856, 144101, 14709, 53164, 2567, 139399, 115802,
    115828, 30264, 145953, 202296, 21810, 110886, 42359, 106225, 163420, 31413]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [17178, 144114, 97282, 266, 30778, 55723, 187353, 71376, 61113, 25666, 88, 34056, 39312, 170714,
    17310, 21571, 76842, 54571, 49239, 136072, 134253, 159356, 17378, 14191, 120858, 154316,
    115802, 155737, 223, 29891, 30808, 147789, 34030, 51005, 86592, 39371, 101665, 95496, 137123,
    1695, 35085, 144100, 34891, 166378, 90944, 53164, 55570, 110886, 42361, 213457, 163324, 77612,
    190064, 31413]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [144114, 97282, 266, 149, 25428, 380, 71921, 38754, 94634, 187353, 81815, 49473, 127904, 766,
    55717, 150037, 113728, 34056, 130887, 144425, 40845, 52503, 136072, 17310, 31532, 141138,
    159356, 130811, 53214, 121722, 51005, 55505, 154316, 94769, 121326, 109134, 1217, 78159, 6052,
    14191, 33980, 86592, 63325, 154669, 95496, 137121, 122856, 2392, 143645, 8996, 35085, 95691,
    134356, 90942, 144101, 14709, 166378, 2567, 139399, 73375, 115828, 145953, 47537, 42259,
    202296, 21810, 110886, 42359, 91295, 83805, 28905]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [17112, 17178, 50274, 13577, 30717, 103369, 60435, 88, 25172, 17434, 46245, 19536, 29710, 81760,
    21545, 94617, 134168, 209, 154937, 136072, 71921, 153721, 81177, 159356, 149, 78109, 21571,
    141148, 17518, 76484, 183774, 178, 110619, 61113, 46118, 52503, 153189, 154947, 110188, 547,
    60508, 127902, 24177, 49239, 13929, 113728, 139253, 121722, 6578, 196635, 31847, 52816, 766,
    34030, 14107, 983, 38919, 39147, 25800, 188877, 72364, 72170, 141060, 6044, 134344, 5894,
    150070, 72315, 150229, 186151, 19777, 17952, 95227, 1217, 130811, 34538, 17462, 54072, 35029,
    1599, 60550, 96709, 30791, 21591, 55800, 80274, 62417, 31080, 39016, 84995, 76703, 131152,
    24576, 17378, 18865, 147821, 155038, 110298, 150143, 63327, 87322, 59654, 63138, 154316,
    24536, 56462, 47313, 51634, 102198, 56299, 26469, 52851, 35967, 121326, 63520, 30339, 150879,
    49968, 153391, 78471, 919, 5809, 97544, 31933, 23567, 136012, 150169, 56535, 47185, 7545,
    40062, 105417, 92567, 7679, 114838, 62113, 129567, 98002, 162926, 134428, 127001, 98046,
    78332, 1539, 26430, 153873, 17669, 115637, 121649, 70879, 98176, 171981, 7089, 73178, 155486,
    21770, 178319, 73280, 153821, 113915, 154965, 36111, 153833, 136182, 15303, 189734, 20395,
    162182, 150851, 47537, 20425, 174918, 61588, 34691, 150189, 56029, 95472, 95306, 59692, 92601,
    167863, 62074, 131138, 122653, 105431, 92420, 26161, 7620, 149116, 76814, 56617, 7337, 161735,
    127757, 121781, 27361, 178174, 51341, 77044, 187453, 49811, 171692, 103412, 82146, 144491,
    147854, 150540, 67973, 7988, 168389, 69167, 181371, 2567, 51753, 82535, 115802, 140119, 20027,
    150778, 98707, 99037, 57149, 68570, 20366, 163145, 67315, 124788, 30323, 54988, 95350, 63707,
    121383, 119968, 15374, 69044, 193431, 24799, 86254, 163258, 194176, 146225, 123110, 120193,
    22230, 106225, 199124, 55133, 174963, 33539, 64718, 27817, 206535, 161957, 82992, 163420,
    93439, 70045, 55613, 154741, 106705, 174223, 61668, 211217, 202085, 156309, 106992, 43521,
    222661, 58038, 85554, 28410, 93836, 161726, 161349, 175875, 152140, 91193, 144893, 142984,
    83933, 160658, 205849, 194053, 94375, 122484, 94388, 78620, 180050, 16563, 81074, 107916,
    94580, 12454, 154873, 75982, 52725, 110052, 45241, 214395, 154523, 154901, 203276, 152601,
    152612, 217630, 201957, 186356, 76093, 31231, 211569, 220580, 194086, 29513, 191692, 38628,
    168975, 211623, 173508, 219748, 215444]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [13565, 19373, 161525, 13593, 17147, 31532, 21601, 111237, 46137, 380, 153733, 50907, 46053,
    17447, 127904, 602, 71562, 55867, 32649, 105190, 17412, 71936, 936, 62916, 6413, 87272, 54375,
    33426, 104629, 62888, 108859, 105353, 5591, 31677, 14119, 31780, 71376, 97444, 31617, 115504,
    97422, 149295, 39935, 92644, 35085, 87396, 174415, 131374, 118867, 1939, 41262, 98302, 26867,
    18850, 18830, 34393, 25646, 39880, 29957, 102023, 147837, 18973, 47777, 125827, 14709, 94769,
    35833, 46994, 105657, 66367, 128482, 145953, 53593, 109134, 77465, 115850, 73919, 195902,
    57727, 9949, 210573, 186474, 191504, 86746, 37644, 31413, 156749, 194856, 160726, 12635,
    216398, 38460, 29471]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [33654, 5519, 19397, 33664, 49465, 52483, 46137, 13632, 134184, 86126, 380, 134748, 306, 97289,
    71936, 153155, 20490, 46627, 134233, 87272, 620, 127904, 153221, 49632, 55717, 19631, 67051,
    61503, 24347, 49371, 34227, 114059, 180226, 87396, 72422, 66057, 23948, 109276, 150755,
    141255, 51197, 31792, 25905, 67772, 134318, 149514, 92644, 26265, 60900, 126964, 76939,
    164843, 194023, 15129, 40283, 98207, 40330, 186691, 70990, 92869, 95804, 81318, 126088,
    115850, 73919, 102516, 8950, 151140, 191504, 143940, 11472, 44422, 107574, 75397, 90458,
    104433, 202640, 199762, 133822, 154248, 213704, 12776, 70370, 186497, 38450, 171855, 175435,
    84948, 153560]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [33654, 5519, 19373, 33664, 111237, 52, 52483, 21601, 134748, 46053, 153733, 306, 46627, 134233,
    17447, 5591, 602, 31677, 14370, 49258, 19631, 105190, 87396, 46876, 67051, 61503, 50907, 5928,
    134318, 6734, 149514, 114059, 9484, 23948, 98207, 41776, 150755, 141255, 102516, 34393, 49371,
    39880, 92644, 29957, 102023, 60900, 174415, 7039, 105353, 15131, 105657, 36469, 92869, 126088,
    73760, 115850, 73919, 209749, 9949, 180443, 191504, 143940, 142733, 21257, 44422, 167411,
    107574, 156749, 108114, 133822, 179206, 38450, 175435, 120784, 153560]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [13565, 19373, 161525, 13593, 19567, 225, 31532, 52483, 111237, 46137, 97289, 49632, 380, 46053,
    153733, 46627, 50907, 127904, 134748, 20490, 602, 134233, 17447, 97444, 87272, 620, 86126,
    71936, 936, 97422, 104629, 62888, 108859, 5591, 24347, 134857, 71562, 38911, 31792, 25646,
    105190, 149295, 92638, 2419, 96639, 174415, 109276, 1939, 141255, 78159, 34393, 67638, 39935,
    114059, 29957, 8985, 102023, 147837, 125659, 126964, 131374, 14709, 194023, 72422, 35833,
    118867, 32771, 66057, 105657, 109253, 66367, 115828, 126088, 36199, 71766, 145953, 41430,
    109134, 102516, 82839, 9949, 143868, 210573, 69927, 191504, 44422, 107574, 133822, 119444,
    38460, 52797, 29471, 45623]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [19373, 25399, 38715, 17178, 33664, 18689, 30717, 46031, 5591, 46053, 60435, 94617, 25463,
    46137, 49239, 13929, 19501, 134253, 223, 153191, 195, 153721, 61113, 159356, 17447, 153733,
    81630, 31677, 21545, 21601, 17462, 25702, 21571, 55778, 60550, 14119, 25666, 602, 62628,
    18865, 38919, 1599, 71376, 62417, 39147, 76893, 130132, 120817, 34030, 97422, 14107, 105190,
    25955, 17378, 1309, 155038, 150229, 149295, 62916, 150070, 188877, 62972, 86592, 766, 35031,
    150158, 32649, 7545, 141836, 56535, 149514, 39880, 47185, 56392, 20014, 7039, 26469, 103412,
    52851, 202130, 72879, 63378, 8438, 136039, 64113, 127937, 142020, 15374, 62182, 115850, 96589,
    34393, 150169, 105835, 167863, 19997, 20109, 94825, 101682, 92644, 29957, 154316, 35085,
    87396, 26572, 174415, 98064, 153873, 105353, 105456, 70879, 98178, 115665, 150540, 53164,
    161862, 115802, 66367, 153833, 8657, 189734, 173594, 98763, 80324, 63707, 98302, 47537, 42229,
    73919, 78471, 147789, 46324, 154947, 26534, 101709, 40062, 162595, 102023, 47777, 144100,
    158733, 175758, 20192, 17675, 77061, 7857, 66183, 49589, 77344, 105692, 153817, 124256,
    183475, 56865, 20842, 99049, 63552, 79402, 186720, 54797, 20366, 36218, 15299, 155887, 8683,
    128482, 124788, 53593, 110886, 57533, 194176, 146225, 57727, 66688, 186421, 197264, 55133,
    213457, 210573, 154003, 157683, 163420, 116502, 174221, 191504, 151444, 90286, 188344, 156277,
    61668, 62276, 156309, 83652, 21257, 4767, 207524, 206811, 86951, 146994, 94342, 31413, 118524,
    143075, 75357, 156749, 164139, 190332, 170283, 12454, 216947, 181156, 75982, 211895, 100830,
    216398, 78713, 59333, 186356, 192938, 152716, 218789, 29443, 29513, 168975, 211623, 173508,
    29632, 162716, 120784, 119038]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 49192, 144114, 55434, 13565, 52, 25494, 30778, 38772, 110619, 141060, 13865, 97321, 55412,
    55723, 76484, 59614, 115504, 22815, 17205, 5990, 158144, 30908, 96733, 120858, 17775, 128362,
    72300, 71562, 30791, 111680, 154598, 18850, 5928, 6413, 30756, 135252, 131176, 7337, 20723,
    109333, 155737, 97681, 19742, 25879, 19777, 59652, 92813, 161795, 125949, 34845, 98046, 90944,
    41037, 110803, 115935, 22978, 105673, 51753, 3105, 57090, 20332, 41262, 55570, 57183, 51466,
    72994, 66482, 30339, 26867, 150865, 32199, 26974, 209739, 123091, 199125, 163324, 106272,
    91847, 202453, 91193, 83916, 77707, 115446]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [33654, 50274, 17112, 52, 52483, 134748, 17434, 25172, 183774, 17518, 134168, 46245, 54184,
    141060, 141148, 80274, 127902, 88, 46118, 49258, 59845, 31847, 103369, 147821, 110188, 113728,
    53214, 186151, 21591, 168460, 34538, 5894, 105222, 154495, 19777, 30791, 39584, 46876, 34691,
    95227, 5928, 134318, 6700, 6734, 60900, 62113, 36469, 174918, 5809, 97544, 23567, 165796,
    31617, 120858, 63327, 59654, 7244, 73117, 26161, 34844, 7337, 27361, 90944, 49811, 23948,
    40675, 24576, 21770, 178319, 144491, 141848, 143776, 99037, 20381, 73760, 77465, 61588,
    151014, 209739, 106225, 199124, 180443, 10569, 142733, 94375, 177115, 167496, 189350, 195645,
    164479, 76093, 117721, 118758, 219748]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [49192, 52, 13557, 13893, 130, 17434, 30776, 55723, 90, 54184, 59614, 13865, 46245, 183774,
    55412, 130745, 141148, 22750, 101487, 105213, 96733, 31847, 17205, 49258, 5687, 34538, 17412,
    154598, 97681, 72300, 25214, 31080, 121760, 120858, 109333, 155737, 29864, 96934, 5928, 66025,
    14189, 105222, 86587, 24237, 150298, 91605, 149528, 62113, 2505, 61443, 102179, 68886, 41861,
    104729, 61200, 25879, 1344, 47246, 143665, 210967, 90944, 102166, 77050, 49811, 23948, 73155,
    145623, 24576, 21770, 30029, 20715, 22978, 73708, 143776, 3105, 57090, 22345, 159560, 40923,
    15501, 51978, 57427, 199124, 143869, 163324, 192467, 201448, 187742, 11740, 186319, 83916,
    134663, 89307, 45114, 123965, 195645, 183042, 164479, 117721, 29355, 124456, 118758]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [17112, 17147, 13565, 25172, 17434, 88, 103369, 149, 141060, 71936, 46118, 25494, 81177, 46245,
    19536, 936, 134168, 19442, 52503, 127902, 50907, 183774, 55867, 110619, 76484, 154598, 72300,
    52816, 17205, 17412, 136072, 141148, 34538, 5894, 110188, 115504, 31847, 983, 71562, 101548,
    6413, 14189, 113728, 54375, 30791, 125774, 97544, 31080, 62900, 97444, 105222, 53214, 121722,
    158144, 168450, 23976, 39935, 59652, 62117, 14709, 171692, 46994, 73178, 141544, 21770,
    105657, 121326, 41262, 20395, 30339, 26867, 150865, 55800, 18850, 5809, 96934, 47181, 39016,
    23567, 54072, 19777, 63325, 92813, 26161, 126131, 76814, 7337, 27361, 178174, 41037, 187453,
    49811, 121649, 56299, 178319, 92707, 8047, 67315, 54988, 77465, 106225, 199125, 27747, 106272,
    186474, 106705, 177017, 161349, 58498, 202453, 91193, 83916, 122484, 77707, 183042, 117721,
    191692, 38628]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [19373, 161525, 17147, 13565, 13593, 103369, 5591, 88, 49220, 110619, 94634, 149, 25428, 19567,
    19442, 71921, 76484, 153733, 46118, 25492, 22315, 111237, 31532, 17447, 19536, 81177, 78109,
    380, 225, 134168, 38754, 153189, 46137, 71936, 154937, 136072, 159356, 17412, 46053, 52503,
    141060, 127902, 1217, 78159, 22461, 50907, 139253, 55853, 118983, 602, 105190, 108859, 141148,
    18865, 936, 150054, 127904, 72170, 130811, 5990, 547, 121722, 34030, 188877, 104629, 766,
    62888, 55717, 81815, 38919, 17462, 5894, 72315, 60550, 148463, 25702, 6413, 113728, 186151,
    150124, 150037, 18850, 62900, 62916, 90476, 620, 39619, 54375, 86592, 17774, 96709, 55505,
    25892, 983, 71562, 34393, 110188, 53214, 97422, 162249, 19777, 87322, 56029, 819, 149295,
    30791, 154669, 20109, 14581, 7545, 47269, 29957, 154316, 98046, 174415, 94769, 178305, 52851,
    121326, 66367, 121352, 150865, 109134, 46303, 150189, 46542, 18830, 62417, 31933, 39066,
    153260, 136012, 97444, 63325, 95306, 92601, 59652, 105417, 47259, 47296, 111723, 147837,
    26161, 125949, 114838, 62117, 7337, 78332, 41037, 82039, 81942, 118867, 187453, 81275, 122909,
    56299, 141544, 169055, 122270, 105657, 67973, 35413, 2528, 2567, 69171, 35995, 60024, 51753,
    63519, 1939, 187427, 173578, 73375, 18198, 41262, 20381, 20395, 145953, 98300, 30339, 35621,
    31780, 19951, 34538, 101548, 95472, 39016, 59692, 105835, 135207, 59716, 39935, 111654,
    102023, 145972, 143645, 72521, 141741, 51298, 95691, 149116, 134356, 125827, 76814, 56617,
    162926, 144101, 131374, 14709, 27361, 26430, 35833, 162897, 66266, 134767, 49811, 70879,
    46994, 98176, 66057, 30029, 137467, 150540, 92707, 9088, 57318, 139399, 105692, 27160, 24672,
    57328, 63962, 96285, 115828, 153833, 66463, 26814, 2095, 158223, 96300, 8027, 30264, 163145,
    36199, 57183, 57395, 131462, 15303, 197140, 67315, 30321, 54988, 119968, 82099, 51514, 159417,
    24799, 41599, 86254, 202296, 110886, 149698, 169211, 161893, 120193, 22230, 106225, 174470,
    9949, 206535, 210573, 161957, 163420, 186138, 205162, 106705, 174221, 191504, 74026, 61664,
    211217, 169542, 85554, 161606, 43828, 88819, 4797, 88971, 83805, 197473, 210084, 205032,
    83947, 107558, 172739, 77692, 194105, 156749, 122484, 194856, 84113, 28905, 164126, 16563,
    129224, 110052, 154523, 203642, 152630, 162387, 143384, 52304, 216398, 38460, 194168, 38473,
    29419, 188034, 188252, 52797, 194229, 195331, 171482, 179269, 29471, 191692]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 38715, 55434, 17112, 30717, 195, 266, 18693, 49640, 38772, 96608, 130887, 187353, 49473,
    17310, 33980, 121744, 19501, 71991, 76703, 8996, 141836, 40845, 154598, 6052, 47181, 51005,
    19678, 33426, 39880, 19997, 137121, 2392, 47777, 96639, 155589, 119766, 215551, 121370, 26867,
    158777, 80376, 9874, 197264, 189023, 198612, 44149, 194779, 202453, 83916, 190332, 176541]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [17112, 50274, 25172, 81760, 76475, 134233, 30717, 13577, 103674, 6578, 97289, 46245, 49640,
    49239, 183774, 61113, 21571, 21545, 209, 17434, 31080, 33592, 60508, 72364, 150143, 17518,
    97544, 134857, 105212, 31792, 1574, 34051, 76703, 92638, 96639, 20425, 49968, 95227, 55800,
    5809, 147821, 25800, 60468, 137121, 114059, 114818, 1539, 34938, 162511, 51634, 115637,
    119178, 32771, 24576, 66334, 115802, 124256, 71766, 95350, 15374, 69044, 64327, 102516, 3535,
    91916, 83933, 107574, 133822, 152612, 31231]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [38715, 18693, 195, 17178, 17112, 50274, 30717, 25172, 38772, 153721, 61113, 130724, 46245,
    183774, 21601, 71991, 49239, 21571, 17434, 55800, 31080, 60508, 150231, 51005, 109303, 17518,
    21545, 14119, 97544, 72364, 76703, 33426, 53125, 150143, 92644, 35085, 34991, 26867, 5809,
    19678, 39880, 19997, 47777, 51634, 26469, 144491, 53164, 3105, 115802, 95350, 53593, 15374,
    62182, 64718, 186474, 44157, 202453, 83916, 152612]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [17112, 50274, 25172, 81760, 76475, 30717, 209, 61113, 46245, 130724, 49640, 183774, 19501,
    72121, 17434, 71991, 49473, 55800, 31080, 33592, 51005, 150143, 194036, 17518, 49265, 105212,
    1574, 34594, 62951, 59636, 34051, 33980, 76703, 92638, 15032, 114818, 115637, 124256, 71414,
    15321, 26867, 121744, 5809, 97544, 134857, 6052, 147821, 25800, 60468, 53125, 19997, 137121,
    114059, 2392, 176728, 96639, 155589, 103394, 215551, 51634, 17669, 119178, 32771, 130565,
    144491, 67921, 109221, 66334, 71766, 97238, 121370, 3535, 91916, 151532, 198612, 44149,
    194779, 202453, 83933, 37818, 152513, 179127, 178033, 194267, 164459, 210935]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,3,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,1,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,3,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,1,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,1,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,1,2) (2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-1,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-3,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-1,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-3,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,-1,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-5,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-7,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-5,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-7,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,-3,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-1,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-3,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-1,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-3,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,-1,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-5,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-7,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-5,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-7,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,-3,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,1,2) (2,-1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,7,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,5,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,7,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,5,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,3,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,3,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,1,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,3,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,1,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,1,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,7,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,5,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,7,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,5,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,3,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,3,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,1,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,3,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,1,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,1,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (4,1,2) (2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-1,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-3,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-1,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-3,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,-1,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-5,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-7,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-5,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-7,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,-3,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-1,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-3,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-1,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-3,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,-1,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-5,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-7,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-5,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (4,1,2) (8,-7,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (4,1,2) (4,-3,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (4,1,2) (2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo1.R09.PosX
