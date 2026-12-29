/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R05Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R05.NegX
/-- Packed bitset 0 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask0 : Nat := sunMask% [
  "bffbfbeeffffaafbffbafbffabfffbffffffaffbffbafffbabfbfffeg10/abfbfffafffbbbfbfbbffbffea",
  "fbfbaafbfbaafbfb88911389189fffffff981af3883653ba33bb899c9fffffff8b10dbbaf2b3ffffffab32",
  "7fd8103399f813c818178890b788101bdc54dfffffff999f9fb9f7179917f599f755fd57ddffffff991ff5",
  "99179f99ff9fffffff999f55b91737dddf5599bf9d9b9fbdb9171f9f1795898ff38818118f20139800f18c",
  "0f51ba2afbc9103f8cff11ffffffa8f851ffffff890f559911339988118a0815cec6759800198800919999",
  "13ab9c13883813ffffff881ed3d8189b8f185f895f93ffffff8af833ffffff8918f79b39339f9c138a1817",
  "efdc77881c1b8f18939c811d981a19de645f9a88ff98045d990099d9001fb80f19990099baf23bffffff99",
  "145d9c007b998a1bdc4c5fb8803998001b981099cce557dd7ddfcce457dc6ffdce6455ffffffcf645fcc6f",
  "55cd64ffccff55g13/c64f7ddec55ccfe55cce475ccefdddd75dd88c191c858118860139840f1994451d8f",
  "099cf4c5f8a4f138f40f98ff411g12/98c8bb99d91199591788c0318840198840f1ccd5dfce5c5f88f89ff",
  "fffff88545ffcd4df89501f9ddf1f8950bg13/89d8df9fdf3f99f81f88585facd0ff9df1ff88509f9f9f51",
  "dfff519f3f539f1fff9f1f51bf1fd99f1fff9f1f519f1fdfbfffdfffffff9f1f559f9f7b9fff59bf9fdd9f",
  "9f759f1ff99f1fd1999d99889cd98cad9bbaaefb8a8cdd988cb9f98cff888f9dbbaefb99ff99fffffff99f",
  "dd988fbbf9ac99fbaebf898cb9888c99ffffff8ff311cdff55cd77579f23ff89f751f9abb989231f8bff99",
  "ffffff89f311ffffff8b2355992337ffffff893f1589a3f189235d892391baff33f85f11987f139854f1ba",
  "7773fffffff954ff985f119fdc9dd8ff99ffffff995475d85433ffffff985c1f98f5319854199854b3fbff",
  "13f9f913f9f113f9f1fff9f553f9f1fbf9f1fffdfffbfdf19bf9f113fffffff9f9d7f9f133f9ff93f9f937",
  "fdf9bbf9f11bf9f19f88a99b99b999c8a8bb9fa8ffa8bcd9ddecdfcdecdf99ff9989a89d88f8b9ffffff89",
  "f8dd9ff9bb9fac9998a89ddfecfdffffff88a899eaa3f3aa3bfb8823f39803f1888ff99803fdg12/af2bfb",
  "b9fbf1fffffff9fbf5988bfb998ff1ac0bff8883f38803f9b91fff89c191a918b18920b39b00f1eb26f399",
  "0099c988ffcd4fd59900998df091ffffffa900d79921b399c8d18d0895aba2f38901998900d188811198f8",
  "5fa8f0139a01f5f80451ffffff89001f8c8f13cdc4dfa8ff11ffffff99115598f033998811ea6a37c88031",
  "8800198900918a8311881a19992213faa2f3880651f8029f89021ff82f118b0f99c8f251ffffff898addff",
  "ffff999b11880a1599937188021f8802919881f988195188655398a9f9ffffffd801db89c15fcd4f5dcd55",
  "ddg12/8b0155dc45f7998f5188097d8a8171ab23fb8801d1bbb7fbaa3e73ea2633fa26f3aa2e73ba26ffab",
  "f6bfaaff33ffffffaaf633ffffffaf267fffffffbbae33aa2e37aaef33bb37bbaafebbeefffffddfdfdcff",
  "dffcdfffccdfffdcdfffcddfffeg11/cdffdfffffffcfffdfdcdfffdddfdfcedfdffddfffccdfdfccdfdfd",
  "ca95199995188e15bf881f3888551g12/c88f558b81d998f359ffffffd9955598817ff9a951feab77c8817",
  "1f8815988a1d199f9f9ffffff997f33ffffff9d7f719971f999713f99fff9bf73bb99f13fffffff9d71759",
  "9f933bbfb33d9f9bd99fdb9f971399d71f1"]

/-- Packed bitset 1 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask1 : Nat := sunMask% [
  "bffbfbeeffffaafbffbafbfbabfffbffffffaffbffbafffbabfbfbfeg10/abfbfffafffbbbfbfbbffbffaa",
  "fbfbaafbfbaafbfb88911389181fffffff9810f3881453ba33bb89989fffffff89109bbaf233ffffffab32",
  "7f98103399f81388181788903388101bdc54d7ffffff999f9f99f7179917f599f755dd57ddffffff991ff5",
  "99179f99ff9fffffff991f55991737dddf55999f9d999fbd99171f9f1795898ff38818118f20139800f188",
  "0f51ba22bb89101f88ff11ffffff88f011ffffff890f55991133998811880815ccc4759800198800919999",
  "13891813883813ffffff881c5398189b8f181f891f13ffffff88f813ffffff8918f79919339f9813881817",
  "cfdc7788181b8f1893988119981819dc645f9888ff98045999009999001f980f19990099baf23bffffff99",
  "105d98003b99881bdc4c5f98803998001b981099cce557dd7d5fcc6457dc6ff5cc6455ffffffcf645fcc6f",
  "55cd64ffccff55g13/c64f7ddec55ccfc55cce475ccefdddd75d588c1118858118860139840f199445198f",
  "099cd445f884f138f40f98ff011g12/98c8bb99d91199591788c0318840198840f1ccd55fcc5c5f88f89ff",
  "fffff88545fdc54df89501f995f1f89509g13/89d8df9f5f3f99d81f88581f88d0ff99f1ff88509f9f9f51",
  "9fff519f3f539f1fff9f1f519f1fd99f1fff9f1f519f1fdf9fffdfffffff9f1f559f1f739fff519f9fdd9f",
  "9f719f1ff99f1fd1999d99889c9988ad9bbaaefb888cd9988c99f98cff888f99bbaebb99fd99fffffff99f",
  "dd988fbbf98c99fbaebf898cb9888c99ffffff8ff311cd7f55cd77579f23ff89f751f9ab9989231f89ff11",
  "ffffff89f311ffffff892355992333ffffff893f1589a331892319892391baf733f85f11987f139854f1ba",
  "7773fffffff954ff985f119fdc9998ff11ffffff995475985433ffffff985c1798f5319854199854b3f9ff",
  "13f9f913f9f113f9f1fff9f553f9f1fbf9f1fff9fffbf9f19bf9f113fffffff9f157f9f133f9ff13f9f937",
  "f9f9bbf9f11bf9f19f88a99b99b99988a89b9fa8ff88bcd9ddecdfcdecdf99bf9989a89988f899ffffff89",
  "f8dd9ff9bb9fa89998a89ddfecfdffffff88a899aaa3f3aa3bf38823f39803f1888ff99803f9g12/ab23fb",
  "99f3f1fffffff9f3f5988bfb998bf1880bff8883f38803f9991fff8981918918918920939900f1ab26f399",
  "00998988ffcd4fd599009989f091ffffff8900d79901b3998891890895aba2f389019989009188811198f8",
  "1f88f0139801f1f80451ffffff89001f880f13cd44df88ff11ffffff99115598f033998811aa2a37888031",
  "880019890091888311881a11992213ba22f3880651f8029f89021ff80f11890f9988f211ffffff898addff",
  "ffff999b11880a1599933188021f8802919881f18819518821539889f9ffffff9801db89015fcd4f55cd55",
  "ddg12/890155dc45f7998f51880975888171ab237b8801d1bbb7f3aa3e33aa2633fa26f3aa2673ba26ffab",
  "f63faaff33ffffffaaf633ffffffaf267fffffffbbae33aa2e37aaaf33bb373baafebbeefffffddfdfdcff",
  "dffcdfffccdfffdcdfdfcddfdfeg11/cdffdfffffffcfffdfdcdfffdddfdfccdfdffddfffccdfdfccdfdf9",
  "8815199995188a153f881f3888551g12/888f518981d998f151ffffff99915598817ff98951faab7788817",
  "1f881598881d199f9b9ffffff997f33ffffff997f719971b999713f99ffb9bb73bb99f13fffffff9971759",
  "9f133bbfb3399f9bd99f9b9f971399971f1"]

/-- Packed bitset 2 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask2 : Nat := sunMask% [
  "g15/bg67/bg11/bfffffbfffffbfff7fffffeg17/6g11/dg35/7fffffeg23/cg30/dg39/dffdff77ffffdf",
  "fffffffdffffffffdfdfffffddfffffffffeffffeafbfffbg25/bg20/dffdfffbbfffcafbfffffffffefdf",
  "fff99fffb99g26/dedfffffffff1ddg17/bg15/3bbfff9cffffff9ffffdffffffbffffa9g124/efffffffd",
  "fff4g11/5g35/6fffffeg11/5fdfffffffffdg113/7fffffefffffag10/d4dg10/5g29/dffffffbffffaff",
  "ffffdg39/7g17/5ffffffffdg10/dfffffffff5ffdg16/ddfffffdffdg23/bg11/eeg19/dg10/9g17/bfff",
  "eeffffbfbffffcfbg52/9g17/9fffffffff7fffffb3bfffffffff3fbfffffffffefdffffb9g24/9g23/9g2",
  "0/5dfdfff7g17/5fdffdff9fffefbg21/3g17/7fffffffbg10/bg16/3bg11/bfffffbbfffffffffbg16/ee",
  "g11/dg19/9g10/bg12/dffffffffeeffffafdffffdfdg14/efffff7fffff2bfbff3fffffcg44/dffbfffff",
  "cg14/bg122/eg23/cedfffffffffdg19/dfffffffffdffdfffbbfffcadfffefbfffffffffdf99ffff99g11",
  "0/efffff7fffff6fffffbg47/7g11/eg17/ag23/2fffff3fffffeg13/bg27/6g11/efffff3fbfffffffffb",
  "g35/dg55/dfffffdg11/dfffffdg15/ebfbffb1fbg23/dg20/d5fdffffffffa9ffffbffffffff9ffcff9ff",
  "fffdg17/bg50/77fffffbbffffbg12/bfffffbbfffbfb"]

/-- Packed bitset 3 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask3 : Nat := sunMask% [
  "g15/bg79/bfffffbfffffbg176/dffdff77ffffdffffffffdffffffffdfdfffffddfffffffffefffffbg59",
  "/bbg16/efdffff99fffb99g26/dg48/bbfffdg24/bg137/7g11/7g35/6g17/7fdg123/7g22/d7g11/7g36/",
  "bg51/7g17/7g29/5ffdg16/ddg94/bg11/bffffeg54/dg34/7g24/dfffffdg24/bg44/7g32/bfffffbg21/",
  "7g17/7g35/3bg17/bbg83/dg14/effffffffdg20/7fffff7bffff7g50/dg146/eg23/dg41/dffdg14/efbf",
  "ffffffffdf99ffff99g230/7fffff7g47/6g17/7fbg45/dg61/dg11/dfffffdg16/bg52/dffdfffffffffb",
  "g16/dg77/77fffffbbffffbg12/bfffffbbfffbfb"]

/-- Packed bitset 4 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask4 : Nat := sunMask% [
  "g15/bg67/bg11/bfffffbfffffbg136/dg39/dffdff7fffffdffffffffdffffffffdfdffffffdg15/bfbg5",
  "3/dfffbbg16/efdffff99fffb99g28/dg29/bg16/bbfffdg19/bffffbg133/dfff7g11/7g35/7g19/dg123",
  "/7g23/6dg10/7g36/bg11/dg39/7g17/7ffffffffdg20/5ffdg17/dffffffffdg36/eg19/dg10/9g17/bg1",
  "6/eg54/9g17/bfffffffff7fffffffbg11/bg17/9g24/9g23/dg23/dfff7g19/dfffff9g27/7g17/7g18/b",
  "g16/3bg17/bg10/bg16/eg32/9g10/bg12/dg14/eg29/7fffff6ffbff7g50/dg23/bg146/dfdg39/dffdff",
  "ffbfffffffffefbfffffffffdf99ffff99g230/7fffff7g19/bg27/7g19/bg45/dg55/dfffffdg11/dffff",
  "fdg18/bg29/dg20/dffdfffffffffbg16/dffffffffdg17/bg51/7fffffbbffffbg12/bfffffbffffbfb"]

/-- Packed bitset 5 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask5 : Nat := sunMask% [
  "g95/bfffffbfffffbg136/dg39/dffdff7g14/dffffffffdfffffffddfffffffffeg37/bg20/dfffffffbg",
  "16/efdffff99ffff99g26/deg10/9g19/bg15/bfbg166/7g11/7g35/7g143/7g22/d6g48/bg69/5fffffff",
  "fdg20/5ffdg16/ddfffffdffdg23/bg12/eg30/9g27/bfbffffeg54/dg17/9g16/7bg11/bg11/dfffff9g2",
  "4/dg23/dg20/dffdg23/dffdffdg27/7g17/7g18/bg16/7bg17/bbg59/9g10/bg12/dg14/ag23/efffff7g",
  "11/3fffffeg47/bg20/bg122/eg23/cfdfffffffffdg29/dffdg14/efbg11/99ffff99g110/efffff7ffff",
  "f7fffffbg47/7g29/ag23/3fffff3fffffeg13/bg27/6g17/bfbg45/dg61/dg11/dfffffdg22/7fbg23/dg",
  "20/dffdg14/bg11/cff9fffffdg68/7fffffffbg17/bfffffbffffffb"]

/-- Packed bitset 6 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask6 : Nat := sunMask% [
  "g15/bg79/bfffffbfffffbfff7fffffeg17/7g11/dg35/7g29/cg73/dfff7g13/dg10/dffffffdffffffff",
  "fefffffafbfffbg53/bbg16/efdffff99ffff99g38/7fdg17/bg16/bbg16/dffffffbffffa9g124/efffff",
  "ffdfff5g11/5g35/6g17/dfdg123/7fffffefffffeg23/5g29/dg18/dg39/7g17/7ffffffffdg20/7ffdg1",
  "6/ddg65/dg10/9g17/bg16/cg54/bg17/bg16/bbg11/bg16/bbg24/bg23/9g20/7ffdg23/dfffff9fffffb",
  "g21/3g36/bg16/3bg11/bfffffbbfffffffffbg16/eg12/dg19/9g38/effffffdfdg20/7fffff6bg55/dg1",
  "46/eg55/dg12/dfffbg10/efbg11/99ffff99g230/7fffff7g47/7g127/dg11/dfffffdg15/ebfffff9g25",
  "/dg21/dfdg53/bg51/7fffffbbg17/bfffffbbfffbff"]

/-- Packed bitset 7 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask7 : Nat := sunMask% [
  "bfffffeeg28/bfffffbeg11/eg22/bfffffbg11/aeffffaefffffcf3dba9df9fffffff99fffbg13/9fe9g1",
  "3/baf3bffffffffbf7ffdff3bf99fa9bdaff9ffddfff99ffdbdcf6ffffffffbfffbfffffff9df7fdg18/9d",
  "fffdffffff9fff9ffffffffdfffdbfffbfddfffd9fff9ddffffdfdf7dfdff7bfffffffbbffbfffffff99eg",
  "15/ddfeff8cfff9fffffffbfbfffffffffdcffd9ffbbfffffff9aea9defeeff98cadb8cca9b9dffdfbfdf9",
  "g25/9fffdffddfffffffff9ffbbffffffffddfff9ffbbfdfdedf9efaffffdfffbcdfdf9fdb9f9dffff9dg1",
  "0/9bg16/dfffffbf5fffffffffbbg11/95fffdf7fff99dg10/ddfffff7fffbb7fffceffdfdfffdfffffffd",
  "ffffdg12/dff7g14/cg20/7ffffffddfeffffcffffdcefffddff7dfccf7ddc85f9bfffffff966f9g12/df7",
  "fdf8b5ffbffffff8ff79g13/9fffbf99db9dfbff9fffceb9cc46dd88fffbcef7dfcedfdg25/9b76bf9fdg2",
  "2/bdfff9fffff9ffe9f9afadfffdg11/52bfbfffdbg30/9f7fffdf5fffffffffbfffdfffffffff5fff9fff",
  "ff9fffdbbfffffdfdfff9fdffb9f7fdb99ffdf99ffdfffffffbbg19/effecg11/9ff9ffffffff9ffff9fff",
  "bffbfebffbffbfc9febg13/8ff3f9dg11/9feg15/bf6fbfaffff9ffffff8ff3g10/67fd9ffbbfffffffbff",
  "fbfcfeff98f73fd8fe39bfbfffff85f9ffffffffdf6fdg13/9fefff85g10/cff9ffffffff9dffdff76bfff",
  "fffffafe9ffdfffdf85ed9f857bffffffffdffdbfffffff9f7g21/dfffbfffffffbf3fffffffff9fffffff",
  "3fff9ffdbfbfbfffdfffff9f7dbf9fbdf99fffb99fffbffffffffeg15/ddffff9ffff9ffffffaeg11/9fff",
  "d9fffffdfeffd9aeffddffffdg12/eafbfbea7ffbffffffd967fdg31/9fbfffffffff9ffffdffbfff9eff9",
  "fffbffc9cffbff43fdffffffb9ffffb9g11/bg16/d9ffffddg11/df3fffffffffbf7ff9ff3ff99fbffbffb",
  "ffffffffddf7fffff7ffddfffdg12/bbeg15/99feffdfdfffffffffa8ff9ffffffff9dffdbffabffffffff",
  "eeeffc9ceb9a8cad989cadb8af3d9aa7fbbfffffffbf7fbg12/9f669ff87ff9ffffffd8f3dffffffff9fff",
  "dffffff99dbb9ffea9ddffff988ffdfaa62bb9cfbf9af5fdbffffff9feff9g12/99ffdfcd5ffdg19/b5ffd",
  "df7fff99cfd9bffbffcbfff9ab6fff99ffdbfbfffbeafffbfffffffb7g16/bffbffag24/7g13/bbfaffbfe",
  "ffffffb7ffbeaffbfeefffffdg11/dg22/eg11/edg23/dg11/dffffecffffecfffffdfbf9b9fffbfffffff",
  "9fffbg19/9dffdffffffbffbfffffffff9dffdbffbfffbebfbfffbffe9cffff9dbf9adfbfbfdfffdg30/b9",
  "7fbff9fff9ffffffb9ffbffffffffdfffdbfffbfbbffbffbffbff9ffb9fb7ffdbf7ffb"]

/-- Packed bitset 8 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask8 : Nat := sunMask% [
  "g111/7ffffdfdg64/7fffffeffffffdg90/dg11/dfffffdg10/dg78/dfffbbg12/dfffeffffffdbfffb9bf",
  "fffffffdfdg29/dg17/bg16/bbfffdeg18/dffffbg133/dg15/7g35/7g19/dfffffdg14/dfdg29/dg17/9g",
  "17/bfffdbddffff9ffffeb9ffdfddfffffbfff7ffffdg30/7g41/e9fffffdg17/bffffffbg32/7g19/dfff",
  "ffffff5g14/bg14/dffffffffbg10/dg47/9g17/bffffebg10/eg17/7g36/bg27/6fffffffbg11/bg27/7g",
  "14/dg47/dfff6g19/dg22/dg10/7g25/bg27/3ffffffdg17/dffffbfffffffbg41/9g23/dffffffffeffdf",
  "feg24/bffff7g11/7g59/eff9g11/bfffffdg182/dffdffffbfffffffffefffffffbfffdfd9ffffdbfffbf",
  "bg17/bg23/9g23/dffffffffdbbbffef9dfffff9ffffdffffbbbfffbfbff7g59/7g11/eg14/bg32/7g19/b",
  "g27/7g19/bg17/bg112/bfbg17/bg23/dg20/dffdffffffffebg16/dffffffffbg76/bfffffbg11/bg12/b"]

/-- Packed bitset 9 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask9 : Nat := sunMask% [
  "g111/bffffdf9g29/9g16/bg18/bffffb9bg45/7fdg65/dg28/bfffffffffeg18/eg17/bg10/cffdfffbbf",
  "ffffffffeafdfffeg54/dfffdg12/bg10/dffffffbbfffdedffffaffffdg59/5g23/5g23/dg25/dg12/dg1",
  "5/7g35/7ffffffddg27/7fdffdfbfffffffff77f9g14/7fdfff5g12/7g18/bfffdf9dg62/76bg40/efffff",
  "eg102/dbg135/3g34/6fbg16/3g10/6ffffffbbg15/eg23/5g12/6fdg20/5g23/dffdfff6g11/eg102/dbg",
  "152/67fdg56/eg11/eg72/3g17/3g11/bg25/dg14/eg18/effffdg23/dffdfffabfffffffffefffffcebg1",
  "6/bfdff7fbg10/7fbg14/779fff7g12/3g13/dfffffffffbb9g27/bf9ffdg14/9g20/dg26/dffffffffdfd",
  "9g29/bg14/7g19/bg27/7g13/bbg155/bg20/dg12/bg10/dffdfffbffffebfbfffbffffcg53/7fbg53/bg1",
  "3/"]

/-- Packed bitset 10 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask10 : Nat := sunMask% [
  "bfffffeg35/bg35/bg17/afffffbffffffff7ffffdg31/dg43/dg44/7fdg65/dfffffffff7g18/bfffffff",
  "9g17/dffeff9g25/dffdg12/9feffdfffeff9feedbbffb9fbfffffbfdg27/9fffdg13/9g17/bffbbfffdef",
  "fdg11/bfffdf9ffb9fffffff9g11/bg17/dfffffbg25/dg57/dffffdg12/dff7g14/cg35/cfffffcffffdd",
  "ffffffff7ffdf5f9fffffffff77fdg12/df7fdg13/dg21/bfdfdb9g11/bfdf57fddffffbfff7ffcfdg27/9",
  "ff6bf9g25/dfffbfffffdffedf9g21/bfbg35/dg17/bg13/dfffbfffff9fffdfbfffffdfffff9fdfffbfff",
  "fbbfffff9fffdfffffffbg20/effeg29/bfffbffffebfffffffcffebg13/bff3g14/bg17/bf6fbfag11/ag",
  "13/6fffbffbbg13/efffffef77fffffbg23/7fdg44/dffdg26/dffdg16/dg71/dg17/dfffffdg112/bg16/",
  "7g59/eg18/7g184/dffdffffbfffffffffeg13/ddffffdbfff7ffeg14/7g17/7dg13/dg35/dfffffffffdf",
  "ffffffbffbfbafdfffffffff9ffffdg18/cg25/dfffffffffdfdfddbg11/afefff9fffdbfffffbg14/7g19",
  "/bg27/7g13/bg18/bffffbg55/eg41/eg17/bg16/bg30/bg13/dffdbfffffffefffffffffefffffffdff9b",
  "ffffbg36/bf7fbg30/dbfffffbg15/bffffffdbffffb"]

/-- Packed bitset 11 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask11 : Nat := sunMask% [
  "g43/eg59/efffffcfbfffddfdg26/9ffbg14/ag19/bfffbfbbbfffffffdfffff9ffdbfcfeg21/df7fdg43/",
  "dffffffffbffdfffffffffdfffffffdffdfffffbg72/dfffbbg16/effffffdbffffbbfdg38/dffdg23/dff",
  "fffffbbffffefffeg11/dffdffffb9g119/dg12/dg15/7g35/7fffffffdg17/dffffdffeffffff7g11/7ff",
  "bg14/7ffffbg41/bg21/bffffffffdg30/7g41/eg22/7ffffffffbg77/bg17/bfffffbg146/7fbg34/bbg2",
  "8/bbffffffffd5g10/df6fdg13/dfffffcg11/cg11/ddffdfff6fffffffffeg12/dffffe77fffffffffdg1",
  "1/bg23/dg23/dfffffffbfff9fffbfbfffffdfffffdffdff9fbfff9fffbfdg12/eg16/dg17/eg11/dfffdf",
  "fffffffeffdfaeffdg19/afbffff7g10/96ffdg31/9g11/dfffffffbfffbeffbfffffff9fffffffffdffff",
  "fff9g17/bg17/dg17/dg19/bg37/dg13/beg16/9g17/9g19/bbfffffffffeffff9febffddff9f9eedbfbf3",
  "f9ff7g10/bf7fbg14/77bffbg27/dfffffffbdbf9fffffdfffffffbffdffb73bffffbffff7g14/bg67/bg3",
  "5/b7g16/bffbffag41/ag11/bfffffaffbffefffffdg47/dg23/dg17/dfffffcfffffdfbfffdg11/9fffbg",
  "19/9g23/ddffdffffffffebfffffffffbfffff9dff9fdfffbg38/7fbg53/bfffffffff7fff"]

/-- Packed bitset 12 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask12 : Nat := sunMask% [
  "fffbfbfffffffffbg85/bfffbfbg124/5g11/5ffff7g13/dg23/dffff7g11/ddg16/ddg10/bfffeb9bg14/",
  "eaffffdfbffffff9g20/dffdfffbbg16/effffff99fffb99ffbfbfff9f9fffbbg10/dedfff9affff9bg18/",
  "bg15/bbbg11/9ffffeffffff9ffffbg118/7fffffefffff7ffdffe7g10/77g34/67g22/effdfffffffffbb",
  "bff5f1fff6b1bffffffffcg11/5f5g17/1g15/eabg11/1ffffebfff4f7dfffff9fff7ffff5ffffffb9ffff",
  "fffffd65ffffefffff31g27/dfffffff3g11/dg17/9fffbffbffff7g15/df5fff1ff9ff1ffffffffdg20/5",
  "ffdffff7fffffffff9fddffff7fff9g11/bfbfff9fdfffbfdg10/effff9eg24/9g17/bfffffffffbfbffff",
  "ebg16/73fffffdfff7fffff37fffff75ffffffdff3f3ffffffdg20/6f7fffb73fffffffffbfbffff7ffff7",
  "ffdfffffdg23/dg23/dg20/dffdff77g10/dffffff7ffffdffdg10/7fffff3ffffb3bfff7fffff77ffffff",
  "bfff3fffffffbg10/3g16/33g17/bfffff7fffffbfffefffffbf9fffabfbfffffffffeffffeeffffffdfff",
  "fff9g10/bg12/dg14/ag23/bbffffbfffff2ffbff3fffffefffff73fdg38/ag143/afbbffffdffffffbffb",
  "fffffcfdfffffffff9f9g27/dffdffffbfffffffffefbfffffffffbf99ffff99g10/dffffbdg23/dg59/df",
  "fffbdfffabfbff1f7fff6f5fffbffdffffffff0bfbffdb5ffffffdg20/4f7fff6g11/8f7fffff7fff2ffbf",
  "fffd9ffbffbffffffff2f7fff3ffbffef7g11/bg27/6f7g15/bf3g17/bbffffffffdg17/dg11/dg47/dg26",
  "/bffbfdfffffdbffbffbg23/dg10/dfffffffffdffdg14/bg11/cfd9ffffddg33/3f9ff737ffffff9g20/7",
  "f7dfffb3g17/bfff7f3dfffbfb"]

/-- Packed bitset 13 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask13 : Nat := sunMask% [
  "g101/bfffffbg136/7g42/dg17/dg16/ddg10/bfffeg18/eg34/dffdg21/effffff99ffff99ffffffffbfb",
  "g21/9fffff9g19/bg15/bfbg11/bg154/7g11/7g35/7g143/7g23/77g47/3g29/bg29/7ffffffdff5g29/d",
  "ffdffff7fffffffffdfddffff7fffdg36/effffdeg42/bfffffffffbfbffffebg41/7ffffffdffff7g29/7",
  "fffff3g11/bg18/dg23/dg44/dffdg14/dffffff7ffffdffdg10/7g16/7g13/bfff7g18/3g16/73g23/7g2",
  "1/eg17/eeg24/bg12/dg56/3fffffeg47/bg143/eg23/eg11/dg29/dffdffffbg11/bg11/99ffff99g110/",
  "efffff3fffff6fffffbg11/afffffff7g27/7f7fff7g23/ag23/6fffff7fffffef7g11/bg27/6g38/bg86/",
  "dg29/bg11/bffbg44/dffdg14/bg11/cff9fffffdg35/bg32/7f7fffff3g17/bfff7f3ffffffb"]

/-- Packed bitset 14 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask14 : Nat := sunMask% [
  "g249/7g54/ddg28/bg57/dffdg21/effffffdbfffb9fffffffff9g23/bbffffbg19/bg16/bbg11/bffffeg",
  "11/bg133/dg15/7g61/dg11/bff5f9g27/7fdg17/9g15/eabg11/9ffffebfff4ffdfffffbfff7ffffdg59/",
  "dg19/dg17/bffffffbg26/7fffff3g29/7g17/dfdfffffffff9g19/dg47/bg17/bg11/bg57/3fbg27/6fff",
  "ffbfbfffffffffbfbfffffffff7g32/dg44/dffdg14/dg11/dffdg27/7g13/bfff3g35/bg143/bffffbg11",
  "/7g11/73fdg38/ag146/bg62/dffdffffbfffffffffeg11/bfddffff9bg10/dg29/dg59/dfffffdffffbfb",
  "ffbg30/bg34/eg23/affffffffbfffffbg14/7g19/bg27/7g37/bg117/bg14/bg44/dffdg14/bg11/dff9g",
  "39/7f9ff73g31/dfffbbg17/bfff7ffdfffbfb"]

/-- Packed bitset 15 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask15 : Nat := sunMask% [
  "g232/5g16/7g55/dg28/bfffffbg16/effffdfbg27/dffdg21/effffffdfffff9g33/dfffffdg19/bg17/b",
  "g11/bg135/7g11/7ffdg50/6g23/effdg11/bffffbg27/7f7g17/3g15/eabg16/ebfffeffffffffbfff7ff",
  "ff7ffffffb9g16/eg34/dg37/9g33/7ffdff5g32/dffff7fffffffffdffdffff7fffdg13/bg11/dg16/eg4",
  "2/bg11/bg23/7g15/7g14/dg32/7f7g36/dg23/dg44/dffdg14/dffffff7ffffdffdg10/7g10/b3ffff7g1",
  "3/bfff3g18/3g16/b3g23/7fffffbg111/bbffffbg11/7g11/7ffdg38/ag359/abfbffbg23/bbfbfffbg28",
  "/efffffeg11/bg11/ag14/bg10/7fff7g19/bg27/6g125/dg29/bg14/bg34/dfffffffffdffdg14/bg11/d",
  "fd9ffffddg33/7fbff73g28/7f7ffffb3g17/bfff7f3dfffbfb"]

/-- Packed bitset 16 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask16 : Nat := sunMask% [
  "fffbg259/dg23/dg17/dg17/dg10/bffffffbg29/9g20/dffdfffbbg16/effffff99fffb99ffffffffdf9g",
  "27/dg19/bg16/bbg23/bffffbg133/dg15/7g35/7g25/dg117/7ffffdg30/7g48/dg17/bg39/5ffffffffd",
  "g20/5ffdg16/ddffffffffdg19/dg47/9g17/bg11/bffffebg16/7g36/bg27/7fffffffbg11/bfffffffff",
  "7g32/dg23/dg20/dffdg26/dffdg16/bg10/7g17/7fffffffbg10/bg16/3bg17/bg60/9g10/bg12/dg14/e",
  "g24/bg13/bff7g212/bg50/dffdffffbfffffffffeg13/99ffff99g111/bfbff7g59/7g29/6ffbfffffbff",
  "fffbg14/7g19/bg27/7g37/bg114/bg11/bfffffbg23/dg20/dffdg26/dff9fffffdg75/bbg17/bfffffbf",
  "fffbfb"]

/-- Packed bitset 17 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask17 : Nat := sunMask% [
  "fffbg11/bfffffbg71/bg17/1f7ffdcdfffffffffdbf3fff6f3fffffffffdbfffffffffd0dfffffbg10/6f",
  "ffff2f7g11/7fff8f7ffff9bfff4dg21/57f7g26/5f9fffff9fffffffffdff5fff7b7g11/dffffffffdfdf",
  "fff7b5fffffbfffcddfffafbfff9f9ffffdg10/dg31/dfffbbg16/efdffff99fffd99fffdfbffffdg17/db",
  "fffffffffddffffffbg10/bg16/bbg16/dffffffbbfffa9bg117/ddffffef7fffffdfff4f7fffffffff5dg",
  "34/6f7g15/df5ffffddg11/bg17/bffdffbg68/dffbfffffbfffdffffddfffffeg11/4dg10/5g10/57bg16",
  "/cg43/5fffff7ff7ff7ff5fffffdfd5ffffffff7ffffffff5ffffdfffffdfffffffff5ff5g17/dg11/dfff",
  "ff7fffdf9fffeffffeffffffffbffdcdg18/dffeeffffff9g17/bg16/cg54/bg17/bfffffffff77fffffbb",
  "fffffffff7ffffffbg11/bbffffffbff7ff5ff7ff3fff5f5fff7g10/75g12/bfffffbfffffffff7df5fff6",
  "f7ffffffff7ffffffdfdffffbffff7bffffff7fffddffffbf3fff1g29/19fffffbg12/7fff3bg12/7fff9b",
  "bfffffffff9fffff9fbfffdfdffeg12/dfbg17/9ffe9g19/dg14/effdfffdfdg15/3ffff7fffff6bf3ff5f",
  "f1ffdff9g20/eg20/5fffbg19/bfffff9g119/dg15/bfdffded9g20/ceffffff9fffffffffdffdfffbbfff",
  "ffffffeg11/df99ffff99fff3f1ffdfddfffafffff3f3ffd6d1g17/1g20/cefdg14/effdfffff1ffff9fff",
  "f2b7g111/7g10/7effff77fffffeg11/7bg27/76g35/ebfffffffffdfdg15/dg71/dfdfffffdffff9f9fff",
  "dfdffebfbffd9ffffddg19/dffc9g16/ddfdg14/effffffff9ffdffffffff9g17/3g11/3g20/7fffffffbg",
  "12/7ffffbg17/bbffffbbffffff"]

/-- Packed bitset 18 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask18 : Nat := sunMask% [
  "g93/bg17/5fffffeg13/7fff6g11/dg11/cg17/7fffff7f7g27/cg54/dg18/5fff7f7g11/dg10/dffff7f5",
  "fffffffffefffffefffffbg49/dfffbbg18/dffff99ffff99fffdg35/ddg34/bbg16/dffffffbffffa9g12",
  "4/ef7fffffdfff6g11/7g35/6g24/dg130/eg23/5g29/dg49/7ffffffff7g17/7ffffffff5ffffdg15/7ff",
  "5g35/7g27/eg19/dffeeg24/bg71/bg34/bbfffffffff7ffffffbg11/bbg18/7fffff7g28/bg18/5fffff7",
  "g17/dffffbg24/7fff3g30/bg18/7fffbbg12/7fffbbbfffffffffbg16/eg35/ebg19/dg14/effdfffdfdg",
  "20/7fffff7ff7g53/5g29/dg119/dg21/eg22/eg24/bbfffffffffeg13/99ffff99g230/7fffff7g47/7g1",
  "39/dfffffdffffdfdg15/9g25/dfff9g17/dfdg23/dg29/7g58/bg17/bfffffbbffffff"]

/-- Packed bitset 19 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask19 : Nat := sunMask% [
  "g111/dffffdfdfffffffffdg48/eg30/dffffcg22/57g28/7f9g15/dffdffffbg12/dffffffffdfdffff7b",
  "g11/dg60/dfffbbg16/effffffd9fffdbbfffdg36/dg34/bbg16/dg11/b9g119/dg12/dg15/7g35/7g25/d",
  "g11/bg17/bg77/bfffffbfffdffffdg30/7g10/57bg16/cg58/5g17/7g13/dg15/dg187/bg34/bbg16/bg1",
  "1/bbg22/5fdg45/dfdfff6g17/dfdfffffffff7g12/dg10/5g29/7g23/7g17/bfbfffffffff9fffffffbg4",
  "1/dg23/dg23/dg15/bffff7g66/bg19/bfffffdg119/dg69/bbfffffffffeg11/dff9ffffdbfff3f9ffffd",
  "g10/7fbg23/9g20/cefdg14/effdfffff9ffffdffff2bg129/7g19/bg65/bg112/9g17/dg25/dffddg16/d",
  "ffdg14/effffffffdffdg59/7g43/bbg12/"]

/-- Packed bitset 20 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask20 : Nat := sunMask% [
  "g111/7ffffdfdg64/7g24/dffff6dg69/dffdg17/dffffffffdfdffffffdg28/dg42/dfffbbg16/effffff",
  "99ffff99g10/dg17/dg11/dg17/bg16/bbg23/bffffb9g119/dg12/dg15/7g35/7g25/dg122/dg19/dg10/",
  "7g73/dg14/7g17/7ffffffffdg10/dfffffffff5ffdg17/dg65/dg10/9g17/bg16/eg54/bg17/bg16/bbg2",
  "8/bbfffffffff7g14/dg47/dfff7g19/dfffffffff7g23/3g36/bg16/3bg17/bbfffffffffbfffffffbg41",
  "/9g23/dg14/effdfffffdg15/bffff7g11/7g74/bfffffdg119/dg22/dg29/9fffffffffdffdfffbbfffff",
  "ffffeg11/df99ffff99g236/7g19/bg27/7g37/bfffffffffdg102/bf9g15/bg25/dg20/dffdg26/dfffff",
  "fffdg58/bg17/bg17/bfffffbfffffff"]

/-- Packed bitset 21 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask21 : Nat := sunMask% [
  "g93/bg17/dffffdcdfffffffffdg29/dddg16/efffffeg17/dg11/cg22/57g28/7fdg15/dff5fff7f7g11/",
  "dffffffffdfdffff7b5g111/dg36/dffffffbg27/bbg16/dffffffbbfffb9bg118/dg12/dfffff7fffffff",
  "ff7g35/6g143/dffffddg29/7g11/7bg16/cg49/7ffffffff5fffffdff5ffffffff7ffffffff5ffffdg15/",
  "dff5g29/dfffff7g148/bg34/bbfffffffff7ffffffbg11/bbg12/7g27/7g12/bg22/7f7g22/bg28/3g29/",
  "7bg18/7ffffbg12/7fffbbg10/bg13/dg17/bg20/eg20/dg23/dg15/7ffff7g17/dff9g20/eg24/bg25/9g",
  "119/dg15/bfdfffffdg20/eg24/bbfffffffffeg14/9fffffbfffffdffffdg10/7f7g23/5g20/cefdg14/e",
  "ffdg10/dffffeg113/7g35/7bg28/6g35/ebg130/bg25/dfffbg19/dg23/dg41/3g20/7g43/bg13/"]

/-- Packed bitset 22 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask22 : Nat := sunMask% [
  "g12/a3ffaa21fff86dffccedffcc2fff8821ffceabffaa39ffe821fffc65fffc27ffaff9ff8921ffc869ff",
  "8g37/ccddfcccfdcc88dd88g12/bafbeacdffefecdffcfeffaf889988efffeeccdfcg25/abfaaa80f2984c",
  "f4dcecffccf0f0c801f28faafaab1ff1f90ff0acf4f6ff26ffbf88f888ffffff88f9c8g24/a222aa2222aa",
  "6e67eeffffff6666eef3f7aeaabbaafaeaee322fae6e66fe2662afaaaaae222faa2222fag24/a232feffff",
  "ff4e54cfcfddec01718d11128eabbaae5850ed0810ac6c7ffca672afc8988c00509c2010ccg24/a22aaa00",
  "4a8f4c6cceccfdce00efaaf50a8eaabaaaffffff0008aeeccefe26eaafffffff444cde000cfag25/233faf",
  "05299fc54dcffdddcf9f098f5fedefababaf050f8f110bcf456fcff72bfff9a98ff1098f110b8g132/e66e",
  "ee2222aa6e66eeffffff3663aaa322aefabafa326ffa2a22aeg12/aaaeea2322aaa2afaag25/eebfafffff",
  "feccfcceccfcca8cda8a9cb8effffffbeebfaf8cdbcffdffdffffffeaebea88c9f8eaebaag132/a63ffe44",
  "46cc4ef4ccccfdecf0608c01428effffff1140eca8f8ac6c46fcf662af88888c2002fc00008cg24/e22faa",
  "0f06a86cf5efffffff2262aa1102aeaabfae1042e88c8fac6f46fca662af8888a80000a80440ag25/aefaa",
  "a8cba8cefdecg13/eddecfaefaaa9cdae88fbaadfffffffffbbfcedececedecc889a8g133/e666ee6556cc",
  "6ee6eecfcdcf4444cc45f6cfffffff5c44ecc444ecg12/ccecce4cfccc5444ccg24/a2a6ea00fecc4cc4cc",
  "cccdcc00c2f8ffffffaabfea3fc0e80080ec64cefcaeeaefffffff00a0cf22a2ebg24/e676ee6666ee4c44",
  "ccccddcc4444cccfceeeffffff5f7fec45f4ec6446fce666efccccec4444cf44f4ccg132/aabbaf88bb88g",
  "18/cddfceaabfaaffffffbafffeeffffcaefbaf889988aafbfafeffeeg24/af23ab9f0f894f55cfcfcdcd0",
  "f43990f038fffbbab3fefeb1f01adff47fd2f63afffc9891f018dff0189g24/b6ffaaf4ff885cffccdcffc",
  "c14ff8f95ff8ebeffaa14ffea14ffaf74fffc36ffaf9fff9896fff814ff8ag24/e223fa1017b84c45efdcc",
  "decffffff8303befabbae1141e88001ac6c47fca6f7af8a89a80401aa0003a9g24/a22fab0f0f8adccfccc",
  "ccfdc084f89f11f9faeffaa104ff8f00fac64fffd2f6fff888f88889f8ag18/"]

/-- Packed bitset 23 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask23 : Nat := sunMask% [
  "g12/a3ffaa21fff86dffccedffcc2fff8821ffceabffaa31ffe821fffc65fffc27ffaff9ff8921ffc861ff",
  "8g37/ccddfcccfdcc88dd88g12/bafbeacdffefecdffcfeffaf889988efffeeccdfcg25/abfaaa00f2984c",
  "f4dcecffccf0f0c801f28faafaab1ff1f90ff0acf4f6ff26ffbf88f888ffffff88f9c8g24/a222aa2222aa",
  "6e67eeffffff6666eef3f7aeaabbaafaeaee322fae6666fe2662afaaaaae222faa2222fag24/a232feffff",
  "ff4e54cfcfddec01718d11128eabbaae1050ed0010ac647ffc2672afc8988c00509c2010ccg24/a22aaa00",
  "4a8f4c6cceccfdce006faaf50a8eaabaaaffffff0008aeeccefe266aafffffff444cde000cfag25/233faf",
  "05299fc54dcffdddcf1f098f5f6defababaf050f8f110bcf456fcff72bfff9a98ff1098f110b8g132/e666",
  "ee2222aa6e66eeffffff3663aa2322aefabafa326ffa2222aeg12/aaaeea2322aa222faag25/eebfafffff",
  "feccfcceccfcca8cda8a9cb8effffffbeebfaf8cdbcffdffdffffffeaebea88c9f8eaebaag132/a63ffe44",
  "46cc4ef4ccccfdecf0608c01428effffff1140eca8f8ac6446fcf662af88888c2002fc00008cg24/a22faa",
  "0f06a86cf5efffffff2262aa1102aeaabfae1042e88c8fac6f46fc2662af8888a80000a80440ag25/aefaa",
  "a8cba8cefdecg13/eddecfaefaaa9cdae88fbaadfffffffffbbfcedececedecc889a8g133/e666ee6556cc",
  "6e66eecfcdcf4444cc45f6cfffffff5444ec4444ecg12/ccecce44f4cc5444ccg24/a2a6ea00f6cc4cc4cc",
  "cccdcc00c2f8ffffffaabfea3fc0e80080ec64c6fcaeeaefffffff00a0cf22a2ebg24/e676ee6666ee4c44",
  "ccccddcc4444cccfceeeffffff5f7fec45f4ec6446fc6666efccccec4444cf44f4ccg132/aabbaf88bb88g",
  "18/cddfceaabfaaffffffbafffeeffffcaefbaf889988aafbfafeffeeg24/af23ab1f0f894f55cfcfcdcd0",
  "f43990f038fffbbab3f6feb1f01adff47fd2f63afffc9891f018dff0189g24/b6ffaaf4ff885cffccdcffc",
  "c14ff8f15ff8ebeffaa14ffea14ffaf74fffc36ffaf9fff9816fff814ff8ag24/a223fa1017b84c45efdcc",
  "decffffff0303befabbae1141e80001ac6447fc26f7af8a89a80401aa0003a9g24/a22fab0f0f8adccfccc",
  "ccfdc004f89f11f9faeffaa104ff8f00fac64fffd2f6fff888f88889f8ag18/"]

/-- Packed bitset 24 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask24 : Nat := sunMask% [
  "g40/cg17/eg35/cg53/8g16/beaffffeffffffeffffaffffb9afffffeffdfcg34/7f9g15/7ffffff9g10/3",
  "f9fff3bdfff7ffffffbfffff9bg10/dg33/effag14/eeeffffffefffffffffbffffefeefffefeffebafffe",
  "aaeffeffeffeeg52/7fffff7aafffffffff7aefff7aafff7ffffffbaffffeeffffaffff7eeg33/6eg18/ef",
  "ff4acg15/4eeeffdeffffefefffffffffeefeff5g36/efdg15/6dg16/6fcff57fdff56fcff77ffffffdcff",
  "f6fcff5eg142/eeg16/67afff62afffffffff6g23/eeeffffaffffffbg53/affffb9efffffffffbfaffffb",
  "eg15/beafffbfaffffag159/66afff6faeffffffff66fefffaaeff76feffebg11/2g40/66fcg20/66eg10/",
  "6ecffcfecffdeffff67eg15/4g38/cg20/dfcfffffffffdfe9ffffedg14/dfcefffffcffdfcg141/76fcg1",
  "4/eefffff6g10/46fcg20/eefefffffdffcg38/eg14/e6g16/c2faffe2eefffefeffebg11/3ffffeeeg33/",
  "eefeg15/ecfffdg13/effffeeeffdefcffefefffceecffeefffffeeg144/8g20/dfceg17/efffffcffffef",
  "ffdfc9fffbfaffffeg33/6ffbg14/efbfff6fag15/73bfff77ffff63afffffabffe3ffff6fag36/ag23/eg",
  "41/ag39/7g22/c7feffffffffc7fcffc7fcffdffcfff7ffffeffeffe7feffcg35/7g17/7f9fff5f9g12/9f",
  "f5fbdfffffdff7fffffffd9fffffbg18/"]

/-- Packed bitset 25 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask25 : Nat := sunMask% [
  "g40/eg17/eg35/eg53/dg16/bfbg21/bbg46/7fdg35/dfffffffff7g58/eg18/eeffffffefffffffffbg28",
  "/effefffeg59/eeg10/aefffffag10/bfffffeeffffaffffffeg33/7g23/5fdg21/dg62/dg15/7g17/7fcg",
  "15/7fffffffcfffffcg164/67bffff7bg33/eefffffag66/dg42/bg164/6fafffffaeffffffff77ffffffa",
  "eff77fffffbg11/3g41/6fcg20/77g12/ecffffecffdfffff77g16/5g74/bg34/dg141/76fdg32/7ffdg20",
  "/eeg10/cg54/7g17/3fbg15/bg52/effeg15/effffdg13/eg27/effffffeeg144/bg20/dfdg33/dffdg44/",
  "7g19/bfff7fag21/7g13/ag11/ag36/eg23/eg41/eg62/cffeffffffffeffefffffcffdg11/effefffffef",
  "fcg53/7fbfffffbg27/7g33/"]

/-- Packed bitset 26 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask26 : Nat := sunMask% [
  "g189/bg49/9g22/9g10/bf9g22/bg48/bg33/bg107/bg419/bbg47/bg53/bffffbg11/bg23/bg12/bg161/",
  "bfffffbg84/dg35/dg71/dg20/dg11/dg23/dffffffffdg182/dffdg29/dg166/dfffdg251/dg287/dg103",
  "/9fffdf9g12/9g23/dg24/"]

/-- Packed bitset 27 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask27 : Nat := sunMask% [
  "g148/dg40/b9g46/7fdg15/7g17/bf9fff3bg17/9g11/dg33/effeg14/eeeffffffefffffffffbg28/effe",
  "fffeg71/aeg22/eeffffafffffeeg53/eg48/eg80/7g11/7g17/5g161/6fbfffffbfffffffff6g23/eefff",
  "ffag60/effffffefffffffffbfafffffeg15/beefffbfaffffeg159/67afffffaeffffffff76fffffbaeg6",
  "3/6fcg21/7eg11/ecffefeeffffffff6g17/5g71/dff9ffffeg15/dfcefffffdffdfcg141/76fcg32/5ffd",
  "g29/dg365/cg23/eg34/dffffbg40/7g19/bfffffbg15/73g10/7fffffffbg180/effffffffcffeg20/eff",
  "effffffffcg53/7g35/7g33/"]

/-- Packed bitset 28 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask28 : Nat := sunMask% [
  "g148/ag17/eg24/bffffffffdg36/7g47/7g191/aeg11/eg22/eeffffag151/dg15/7g19/dff57fffff7g1",
  "3/dg170/67affff3bg47/bg58/b9g18/eg15/beafffbfaffffbg159/6fafffffaeffffffff7ffefffeeeff",
  "f6g17/3g40/76fcg20/67g12/ecffdfecg65/eg20/dfcg11/efffffeg15/dfeefffffeffdfcg142/6fdg21",
  "/6g13/dg20/eeg10/cg38/eg70/eg33/eefeg15/eefffdg13/eg27/effffffeeg144/bg56/dff9g87/7fff",
  "ff7g17/3g172/cffeg32/effeffeffeffcg35/7g17/7fbfffdf9g15/5ffdg17/9fffffbg18/"]

/-- Packed bitset 29 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask29 : Nat := sunMask% [
  "g40/bg38/bffbffffffffbg94/999999g150/77g40/7g23/7ffffff3bg52/bg46/7fffffbfbg33/77g16/7",
  "3fffbg18/33g22/ddfddff3fffbg49/bfbg21/dg26/dffbbfbbg157/7g22/3bbbg20/7fffffbfffbbg52/b",
  "bg19/bg19/bfbdffffdffffbg139/7g20/bbg22/bg64/dffdg13/7g24/dg67/ddg36/dg19/dfdffffffdfb",
  "ffbg139/7g41/d5ddg21/dffddf7g34/57ffdg13/77g22/55g22/5fffdfbbbffbg48/77g23/7g22/5ffdff",
  "f7g202/999999g42/dfdg39/bg23/dffdddfffffbg35/dg54/dffffddg41/dg66/dfdfff7g124/"]

/-- Packed bitset 30 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask30 : Nat := sunMask% [
  "g40/bg41/bg106/9dbg332/bg56/bg45/dg112/bg217/bg53/bbg39/bfbfffffdffffbg161/bg90/dg106/",
  "ddg56/dfdffffffdffffbg210/dg40/dg69/bg311/9fdbg111/dg43/dg59/dg111/dg128/"]

/-- Packed bitset 31 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask31 : Nat := sunMask% [
  "g79/bg11/bg95/bg196/7g23/7ffffffbg108/bg33/77g16/7bg22/33g22/ddfdfff3fffbg49/bg50/dfff",
  "bg160/7g22/7bg22/7g10/bg73/bg430/dg173/7g41/d7g26/dff7g34/d7g16/77g22/55g22/5fffdfbbbg",
  "76/7g22/dffffff7g202/dg47/dg68/dfffffffbg90/dfffffdg110/dg128/"]

/-- Packed bitset 32 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask32 : Nat := sunMask% [
  "g40/bg38/bffbg103/dffbbg151/7g41/7g23/7ffffffbg108/bg33/77g17/bg22/33g29/3g53/bfbg21/d",
  "g29/bbfbg158/7g22/3bbbg30/bg53/bg20/bg19/bffdfffffffffbg160/bbg104/7g92/dg37/dg21/dg21",
  "8/dg40/57ffdg13/77g22/55g22/5ffffffbg310/dffb9g43/dg167/dfffffdg41/dg197/"]

/-- Packed bitset 33 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask33 : Nat := sunMask% [
  "g79/bg11/bg95/bdff9g277/bg88/77g16/73fffbg18/33g22/dffffff3g53/bg268/bg58/bg19/bg21/bg",
  "150/7g109/dffdg107/dg36/dg19/dffffffffdfbg142/7g41/d5ddg25/dg36/dg17/77g22/55g22/5g60/",
  "7g23/7g22/dffffff7g203/bdffdg42/dfdg39/bg23/dffdfdg41/dg54/dffffdg111/dg128/"]

/-- Packed bitset 34 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask34 : Nat := sunMask% [
  "g42/bg39/bg51/dffdg10/ddg36/dffb9dg42/dff7fdffffddffffddfff3f9bfffbfffffff5ff7fddff3g1",
  "4/9ffb9fffffffbg35/7g26/7bg37/7fbg57/3ff7g14/7ff7g17/7ffffffffbffbffbfbg33/7fffdfffffd",
  "fffffff3g23/3g11/7g17/bg39/dfffffdfffffdffffbbg21/bbg22/bbffffbfbg163/bffbbfffffff7fff",
  "ff3fb3g20/3fbbfbbfbg43/dfffffdfbfffbbfffbg35/bff9ffbf9ffffbg142/7g17/3bfbfffbg10/7g22/",
  "bbffbfbg66/7bfffffffffdffdg15/7g13/bg40/ddffdfdg25/dfdfffdg19/dfdfdfdffdg144/7ff7fdfff",
  "fffdfdfff7ff7fdg14/d7fdg29/dg36/5fffdfffffdfffffff3ffffbg18/5g23/1g257/dfffddg54/dffbd",
  "ffffbg42/dfffdfdfffffffbfff9dfff3bfffffff7ffffffff3ffffffff7ff7fffffb9dffdbffffffbg36/",
  "dffffffdffffd7g17/dg17/7fffffdfffffdffffdg36/dff7ffffdg15/bff3bfffffffdfd7g20/9fdbbf9f",
  "dbffbg51/ddffff9fffffbfffffffffdffdg20/9f9dffbffbg18/"]

/-- Packed bitset 35 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask35 : Nat := sunMask% [
  "g42/bg143/dffb9g43/dff7fdg15/7g14/dffffdfff7g14/dfffdg43/7g26/7g38/7fbg105/bffbg38/7g4",
  "1/3g11/7g293/bfffbg37/bffbfbg59/bfffbg38/9ffbfbg165/3bfbfffbg33/bbffffbg66/7g13/dg71/d",
  "g32/dfffdg19/dfdffffffdg147/7fdg17/dg14/dffdg29/dg59/bg18/5g23/9g262/dg54/dfffdffffbg6",
  "0/bfffffbg16/3g17/bbg48/dg30/dg23/dg47/dff7g23/7ffffffffdfdg21/bffbff9ffbg60/dg15/dg23",
  "/bg27/"]

/-- Packed bitset 36 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask36 : Nat := sunMask% [
  "g82/bg103/dffb9g151/7g65/7g149/7g41/3g11/7g74/bbg53/bg269/bbg39/bffdg170/bbg197/dg37/d",
  "g19/dfdg259/5fffdg18/bg18/5g23/5g317/dffbdg65/dg145/dfffffdg41/dg65/dg131/"]

/-- Packed bitset 37 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask37 : Nat := sunMask% [
  "g42/bg39/bg103/dffb9g43/dg15/dffff7g20/dff7g14/dfffdg70/7g101/7g128/3g11/7g17/bg51/dg3",
  "23/dfffffbbg42/dg170/3ffbfffbg33/bbg156/dg37/dg19/dfdfdfdg168/7g90/dg18/bg18/5g23/5g26",
  "1/dg55/dffbdg65/9ffffbbg16/bg170/dg26/7g32/bffbffdfdfffbg125/"]

/-- Packed bitset 38 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask38 : Nat := sunMask% [
  "g189/bdg333/bg384/bg46/bg55/bbfffbg35/bg12/bg160/bbfffffbg192/dg56/dfdffffffdg167/dg47",
  "/dg59/bg364/dg65/ddg89/dg300/"]

/-- Packed bitset 39 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask39 : Nat := sunMask% [
  "g19/7g20/bffbfffffbffbg14/7g11/bg11/bffbg50/bffbbg37/bdffbffffffffdg38/9g21/bbfffffbbf",
  "ffffdg21/9b9fffffffffddg136/bg21/b7ffffb7bfffffffffd5ffdg19/9dbfdfdfffff9dbg31/bf5ffdg",
  "14/3fffbg19/3g29/1g31/bfbfdffb9g17/bf7g12/5ffdff5ffff77g11/dfb9fffffdffdbg141/77fbg14/",
  "77fbfff7bbffbfbg42/bg28/bfbg22/bbfbfbg15/bg19/bfbfffffffbfbbg166/bbfffffffff7ffdffffff",
  "ff7g25/dg33/5ffdg14/7fffff7g10/dfffdg20/ddfffffffffdfdg31/bfdffddg29/bffdg23/dffffffff",
  "df9df9g164/7g11/ddffdf55dg21/dfdfff5dddg30/bf5g17/7fffbg19/5fffff7g17/dg59/7g18/7ffdg3",
  "1/7fdg137/bbfffffbbg55/bdfb9g41/bffdffdg17/bg11/bffffffffddg23/dfdffddg69/dg27/dg43/57",
  "g22/77g23/7g16/dfdfffddg31/bbff5f9g14/b7fbff37fbfffffbbfdfffdfb5g16/9dff9fdg22/"]

/-- Packed bitset 40 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask40 : Nat := sunMask% [
  "g40/bffbg35/bg68/bg38/bfffbffffffffdg38/bg21/bg35/dg171/b7ffffbfbg10/7g22/ddg10/9dg37/",
  "dg38/3g29/9g39/dg35/dff5g17/dffdg154/bg15/7fbffffbbg47/bg53/bffffbg15/bg19/bfbg10/bg16",
  "7/bfffffffff7g71/5ffdg31/dfffdg20/ddg11/dg36/dg33/dg34/9dfdg176/dfffdg31/ddfdg50/7g23/",
  "5fffff7g77/7g18/7g34/7fdg201/bdff9g187/dg143/ddg35/7g16/b7fbffbffbg15/7g16/bfffbg24/"]

/-- Packed bitset 41 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask41 : Nat := sunMask% [
  "g79/bg11/bg95/bdffbg277/bg53/bg38/dg14/3fffbg19/3g29/3g39/bg341/bg19/bg19/bfbg260/dffd",
  "g106/ddg56/dg10/bg269/7g23/5fffff7g77/7g53/7g203/bdff9g44/dffdg65/dg101/dg240/"]

/-- Packed bitset 42 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask42 : Nat := sunMask% [
  "g40/bg150/bg370/dg107/bbg214/bg71/bg53/bg40/bfbg10/bg249/dffdg35/dg70/ddg32/dg23/dffff",
  "ffffdg182/dg30/dg424/dffbg327/dg128/"]

/-- Packed bitset 43 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask43 : Nat := sunMask% [
  "g149/bg37/bdffbg277/bg18/7g22/ddffffdfffffbfbg36/dg18/bg19/3g29/3g39/9g32/dffdffdg173/",
  "7g128/bg19/bg19/bfbfffffffbfbg250/5g34/dfffdg20/ddg48/ddg29/bg37/bg293/5fffff7g17/dg78",
  "/7g238/bdff9g77/bg109/dg27/dg44/7g107/7g16/bg15/bfffffffb7g16/bfffbg24/"]

/-- Packed bitset 44 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask44 : Nat := sunMask% [
  "bfafafafbfafafffafafefefffffffafafafffefefbfbfffffffffbfefefafefafafafafafffafafbfafff",
  "efffefffefafafefafafafff1f1fdf9f3f9ffb11ff7f59ffffff9f1319df77d5bf1311ffffff9f3319g12/",
  "bf3333df9b9ddf5ff5ffffff9f1f59bfbbffffffff5fffcf7fff445ff654ffffff5fff4c7ff6f45fff55ff",
  "ffff5ff75d5ff6445fff6fffff66dffeccdffefcdff6cf7ff6f4ffffffff2ff2bf3fbf8ff2808f66c4ffff",
  "ff8f228a9f26848f2380ffffff8ffa88ffffff9f1fb1af22a2ffffff9f02f0eff2af8f02c28f8a8f1f0202",
  "0f1fff0ff2022f6f62ffffff0f020a1fb7172f0202ffffff0f020b3f2f22afaffa2f22228f8ace1f02f24f",
  "f20f2f22429f9b9bdfcfcc1fff0f3fff221f6f40ffffff1f4ff81fff441f0f0fffffff1f0f081fbf311f0f",
  "2f7f6f67df8f8c3f4ff27fff0f1f4f449f8f8a5f03946f1f1f4ff3f44f63f5ffffff4f031c5f2314g12/4f",
  "f31c4f23144f0f346f277fffffffff03f44ff31f4f8354ef8b9e1f0f084f1f0f0fff080f6ff8g12/7f6f4c",
  "ff0f08ffffff0f0f096fef4c2f2f2a2f2f2a8f8f9f1f0ffc4fff0fcf4f6d8f8f8b1f42100f5f1fcffa108f",
  "6250ffffff0ff2181f62140f4210ffffff0f42180f62f0ff4f312f6232dfcedd1f52f04ff21f1f5351ffca",
  "9e1f024f2f3f7g19/0ff2fa1f224f3f1353ffffff0f026f0f26428faffb2f226a8f8ace1f0afa4ff24f0f0",
  "2f6dfaacafffbafdfff9fdffb8fcffacfffffffcffa8ffffaafcffa8g10/b9fffffffcfffaffffaaffffab",
  "ffffaffffffffcffaefeffaffbf62a3g12/af6262ffffffaff72abf2226af2faaffffffaf22ffaf2222af6",
  "f22af33a2ffaafebfaafaeff2efaf22f2afaaea5f46444fff4f4ff6544ff644ffffffff4f4cffffff6f666",
  "6ffffff4f6f4ccfe6444f4f646f6666ffffff7f6ef65ff7ffcfdecccfcfce1f9f600fbf4f0ff2011fe240f",
  "fffff0f83091fa2050fc200ffffffff82080fa2000fffa06fa2228f8a8e1f9bf14ff28f2f8242af8a8ag10",
  "8/1f12f08f9fffeffaf80f62f4ffffff0f02f91f33f51f02f4ffffff2f02f8ff32f8ffffff2f2fffff8afc",
  "fffbf94ff2ff2f22f29ffbff1ff3f1bfff3f1ff7fffff755ffffff1ff3199ff3f51ff711ffffff9ff3191f",
  "f3111fff33bff33fdfffddbffbf9fff33f5fff55fffb9bg108/7f464f4f5f4f4ffe454fe645g12/5f664d6",
  "f4645ffffff5f464f4f66454fff656f6677cffecdffffff5ff75f4f4645cfcecf5f46442f1f2f0ff20f0f6",
  "240ffffff0ffa089faa8c4f4644ffffff8f8f8f0f22f00f0f202f2f228f9a8e3f32f24ff20f0f02448f8f8",
  "abfd311afff2f8ff2408f624fffffff8fca8f9f62049f4202g12/8f62f08f4f22ff62228fca8cff46f0fff",
  "fffcff2418fda8a1f0bf82f1f8f1ffa88ff6ac8ffffff0f0aa81f2f8d0f2a88ffffff0f0a8a8f2a8c0f0fa",
  "92ffaaa8f8a9f1f8ef84ffe8f0f1ad89f8f8e5ffe441f9f1f0ff6f00ff24fffffff0f82185fa2140f8200f",
  "fffff8fc208ffaa000fcf202fa223ffaaae1f92f04fff4f1fd3518f8afa1f13151f1f1g19/1f3f191f731f",
  "5f1351ffffffdf9b9fffffff1f1f313f3333bfbbbf1ff3ff5ffb1f5f13559fbbbb"]

/-- Packed bitset 45 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask45 : Nat := sunMask% [
  "bfafafafbfafafffafafefefffffffafafafffefefbfbfffffffffbfafefafafafafafafafbfafafbfafff",
  "efffefffefafafefafafafff1f1f9f1f3f9ff311ff7f51ffffff9f1319df7755bf1311ffffff9f3319g12/",
  "bf33339f9b9ddf5ff5ffffff9f1f51bfbbffffffff5fff4f7fff445ff654ffffff5fff4c7ff6f45fff55ff",
  "ffff5ff75d5ff6445fff6f7fff66dffeccdffefc5ff64f7ff6f4ffffffff2ff2bf3fbf8ff2808f62c4ffff",
  "ff8f228a9f26848f2380ffffff8ffa88ffffff9f1fb1af22a2ffffff9f02f0eff2af8f02c28f8a8f1f0202",
  "0f1fff0ff2022f6f62ffffff0f020a1f37172f0202ffffff0f020b3f2f22afaffa2f22228f8ace1f02f24f",
  "f20f2f22429f9b9bdfcfcc1fff0f3fff221f6f40ffffff1f0ff81fff441f0f0fffffff1f0f081f3f311f0f",
  "2f7f6f679f8f8c3f0ff27fff0f1f0f449f8f8a5f03146f1f1f4ff3f44f63f5ffffff4f031c5f2314g12/4f",
  "f31c4f23144f0f346f277fffffffff03f44ff31f4f0354ef8b9e1f0f080f1f0f0fff080f6ff8g12/7f6f4c",
  "ff0f08ffffff0f0f096f6f4c2f2f2a2f2f2a8f8f9f1f0ffc4fff0f4f4f6d8f8f8b1f42100f5f1f0ff2100f",
  "6250ffffff0ff2181f62140f4210ffffff0f42180f62f0ff4f312f6232dfcedd1f52f04ff21f1f5351ffca",
  "9e1f024f2f3f7g19/0ff2fa1f224f3f1353ffffff0f026f0f26428faffb2f22628f8ace1f02f24ff24f0f0",
  "2f69faacafffbafdfff9fdffb8fcffacfffffffcffa8ffffaafcffa8g10/b9fffffffcfffaffffaaffffab",
  "ffffaffffffffcffaefeffaffbf2223bg11/af6262ffffffaff32abf2226af2f22ffffffaf22ffaf2222af",
  "2f22af3322ffaafebfaafaeff26faf22f2afaaea5f46444fff4f4ff6544ff644ffffffff4f4cffffff6f66",
  "66ffffff4f6f4c4f66444f4f646f6666ffffff7f66f65ff7ffcfdecccfcfce1f9f600fbf4f0ff2011fe240",
  "ffffff0f83091fa2050f8200ffffffff82080fa2000fff202fa2228f8a8e1f93f14ff20f2f8242af8a8ag1",
  "08/1f12f08f9fffaffaf80f62f4ffffff0f02f91f33f51f02f4ffffff2f02f8ff32f0ffffff2f2fffff8af",
  "cfffbf94ff2ff2f22f29fbbff1ff3f13fff3f1ff3fffff755ffffff1ff3191ff3f51ff711ffffff1ff3191",
  "ff3111fff333ff33fdfffddbffbf9fff33f5fff55fffb9bg108/7f464f4f5f4f4ff6454f6645g12/5f6645",
  "6f4645ffffff5f464f4f66454fff656f6677cffecdffffff5ff75f4f4645cfcecf5f46442f1f2f0ff20f0f",
  "6240ffffff0ff2089faa8c4f4644ffffff8f8f8f0f22f00f0f202f2f228f9a8e3f32f24ff20f0f02448f8f",
  "8abf5311af7f2f8ff2408f624fffffff8fca8f9f62049f4202g12/8f62f08f4f22ff62228fca8cff46f0ff",
  "ffff8ff2418fda8a1f0bf82f1f8f1ffa88ff6ac8ffffff0f0aa81f2f8d0f2a88ffffff0f0a8a0f2a8c0f0f",
  "a92ffaaa8f8a9f1f0ef84ffe8f0f1ad89f8f8e5ff6441f9f1f0ff2f00ff24fffffff0f82181fa2140f8200",
  "ffffff0f8208ffa2000f8f202fa223ffaaae1f92f04fff4f1f93518f8afa1f13151f1f1g19/1f3f191f331",
  "f1f1351ffffff9f9b9fffffff1f1f313f3333bfbbbf1ff3ff5ff31f1f13559fbbbb"]

/-- Packed bitset 46 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask46 : Nat := sunMask% [
  "ffafag63/efeg15/efffefffefafafefbg119/7fffff7fffff5ff7fdffffff5g23/5g11/5fff7g13/dffff",
  "ddfffdffff7fdg16/bffffb9bffffdfffffffffeaffffffbg16/afbffffffffdffdg14/dffdfffefffffed",
  "ffffb9fffbfff8f9fffffffffbg11/cf9aff9fbg15/8ffabfffffffeg17/9fffffeffeefbfbbff9ffbffff",
  "efff1fffff7fffff9ffff9ffffff5fcff9dg29/5fdfffffefffffffff7fcfffffffffbfeg15/7f5fffdfff",
  "ff5f7ffdffffffff4ffdff7g15/cffffdffffffff5fffff6g11/dffdffffffdfcffdg10/ab6fff0g12/dg1",
  "2/7fff5g13/2fff19ffffff6fff6f7g11/3fffffefff9fefff6dfffffffff6ff6f5f5fdffb1g13/6ff2ff5",
  "f775g27/cf7f7g11/9fffffeffeg11/b9fffba6fffff7g19/4ff6ff5f3b5g13/0ffa7fffffffcfffff7f7e",
  "g10/dfffcff65f8f92fffffbdbfffbbfdfffdfdffb9g13/cffafffffbbg17/bg37/cffag10/eg17/7f7g15",
  "/7g15/eg13/6f7g27/7g21/5fffff5ffffdg30/5ffffdffffff5fdffdg18/5ff7ffdfdffdg10/6f1fff4f5",
  "ffb5b1ff75fffffff5ff3fb3ff35g16/b5bffffff5fffef7g11/1ffffffff7cffff74fffffdg111/baffaf",
  "bfffffffff1f77fdg14/7g15/3ffbf9g14/eg15/4fffffbf33g14/bfffffdffffffff7ffffffff5ff3ffdg",
  "20/bffffffff7g17/bffffffff7ffdg122/66f4fff4f5fff5f7ff77g16/75g13/5ffe5fffffffefffef7g1",
  "7/5fff5fdff64fdfffdffffeefafffaffffbbfbffffbffffffeffafbbffbbg25/efffeg13/bffffffffeaf",
  "affeefbfffbfffff3bg10/7fff7f7g17/bg25/ef6fffff6g31/bbffbffbff9f9fffff9bffffdfffffffef9",
  "ffbbfbg15/afff9fffffffefdg17/dfffffff9fafffdbbfffdffffeeg13/bfffdg31/bffa99ffffffffdfe",
  "dfffeffffffffbf9fffefffcfffdbd9fffbffffb37f1f3g21/5f3ff99f73g26/5f7f7d7g17/dfffbfdf3b7",
  "dbffbfb"]

/-- Packed bitset 47 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask47 : Nat := sunMask% [
  "g90/efffffafffffbg202/dg28/bfffffbg15/eeg34/dffdg21/effffffdfffff9fffffffbfdfffffffffb",
  "g13/dg21/8fffbg25/9fffffeg11/9g119/7f7fffdfffff5f7ffdffffffffeffdg18/effffdg14/6g21/df",
  "effdg11/b7fffbg43/2fff3bg24/3fffffffffbfefff7g10/6ffef5ffffffb9g16/eg34/cf7f7g11/9ffff",
  "feffeg12/9fffbg30/7g20/bg17/7g13/dfffdfffff9f9g13/bfdfffdfdfffdg16/eg76/eg17/7g33/eg13",
  "/7f7g49/7fffff5ffffdg30/7ffffdffffffffdffdg18/dff7ffffdffdg10/7fffffff7ffbff7ff77g12/b",
  "g22/7bg12/7g11/3g15/7g117/bbffffbg11/77g52/eg363/eg26/bfbg30/eg29/eg16/bg10/7fff7f7g45",
  "/6g37/bbffffffffdg77/dfffffffffeg65/bfffd9ffffffffdffdg14/bg11/dfd9g12/dg28/bg34/7f7g1",
  "7/dfffbfdfff7dfffbfb"]

/-- Packed bitset 48 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask48 : Nat := sunMask% [
  "g86/efffefffefafafeg133/dff7fdffffff5g23/5g11/dg27/dg30/bg41/bffffffffdffdg14/dffdfffe",
  "g44/cf9bg20/9ffbbg25/9fffffeffeefbffbffdg23/dffffdffffffdfcff9g30/5fdfffffeg21/bfeg21/",
  "dfffffdg35/dg19/7g11/dfffffffffdfdg32/dg34/79g34/9fffff6dg22/dg13/6ffbg34/dg15/9fffffe",
  "ffeg12/dg31/6g23/9ffbffffffffdfffff7ffeg14/effeff9ff2ffffffdg13/dfffdg13/cffbg62/cffag",
  "28/7g47/7g98/dffffffffdffdg26/dffdg18/dffffb5g11/7ffffbg22/7fffffff5fffff7g11/1fffffff",
  "ffcfffff6fffffdg127/dffffdg66/dg29/dg17/7g26/bg26/bg143/dfff7f7ff7g32/5fff7g13/7g17/5f",
  "ff7fdff66fdg35/effbfbg88/7fff7g53/7g49/9g41/bfffffffffdg25/9g11/dg55/bffbb9ffffffffdff",
  "dg12/bf9fffffffefffdbf9g36/dfbff9g30/5f7ffd7g17/dfffffff3f7fffffff"]

/-- Packed bitset 49 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask49 : Nat := sunMask% [
  "g90/efffffag137/dg11/5g23/5g11/dg34/dg23/bg50/dffdg14/dffdfffeg44/dfdg21/9fffbg25/9fff",
  "ffeffeffffffffdg37/effbg38/efffffffff7g11/bg23/dfffff5g13/dg35/7fffff7g21/dfdg63/3fff7",
  "bg12/7g11/3fffffefffffefff7g22/b5g13/6g37/cg15/9fffffeffeg12/dg31/5g23/1fff7fffffffdff",
  "fff7ffeg14/efffff8fffffffffdg13/dffbdg13/cg97/7f7g45/6g51/dg41/7ffffdffffffdfdffdg18/d",
  "fffffffdffdg18/dffbff5ff75fffffff5g27/5fffffffdfffff7g11/1g15/7fffffdg127/dg71/dg245/d",
  "fff7f7ff77g31/7fff7g31/dfff7fdfff7fdg20/bg14/effffbg88/7fff7f7g51/6g49/dfffffdg35/dfff",
  "ffffffdg25/dg11/dg59/b9ffffffffdffdfffeg10/9g11/dff9g38/bff9g30/df7fff7g17/dfffffff3f7",
  "fffffff"]

/-- Packed bitset 50 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask50 : Nat := sunMask% [
  "g90/efffffag208/dfffffffff7g18/bfffff9bg14/eeg34/dffdg14/dffdfffefffffedfffffdfffffffa",
  "f9g21/df9aff9fbg15/8fffbg25/9fffffeffeffbfffffdg11/9g11/bg11/dfcff9dg29/dfdfffffeg11/c",
  "fffffffffbfeg15/7f7fffdfffff5ffffdffffffffeffdff7g15/cffffdg14/6g21/dfeffdg12/6fff1g12",
  "/dg12/7fff5g13/6fff59g30/efffbfefff7dg12/6fdfffdfff9g51/cf7g13/9g21/dg11/7g19/7fffff5g",
  "17/bg11/dfffff7g17/dfffff9ff3g14/dfffdfdfffdg13/dffeg24/bg69/7g17/7g15/eg13/6f7g96/dff",
  "ffffffdffdg26/dffdg12/1fff5f5fff5b1g11/5ffffbg22/5bffffffdfffff7g11/3g15/5fffffdg129/7",
  "7g52/eg255/4fff5f5fff5f7ff7g17/75g13/7fff7fffffffeg23/dfff7fffff5fdfffdfffffffag11/bg1",
  "4/bfbbffbg26/eg17/bg11/ag27/7fff7g19/bg27/7g47/9ffffffffbg18/bfbg15/ag31/dfffffffffaff",
  "ffbg60/bfffd9ffffffffdffdg14/bfffefffffffdff9g12/dg25/7ff9df73g26/dfff7d7g17/dfffbfdf7",
  "b7dffffff"]

/-- Packed bitset 51 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask51 : Nat := sunMask% [
  "g20/efffffffffafafffffffefbfbfffffffffbfffffafefffffffffefffffffbfbfffefffefffefag51/d",
  "dbfbbbg31/df9b9dg12/9ffff9g24/dffefdffffff7ffffffff6fdg12/5ff75d5ff76dg12/dfffcg11/cf7",
  "ffefdg24/efeefeg15/efcefa7fefffffffffbfdg26/0ff8effeffeffffeg36/efaffffff73g13/3f73bff",
  "f2f2fffffff6f6effefeeef3f33ff6ffeef6ff2g26/dfffccg11/cfffffcffff7g13/1ffff9ffffff7g10/",
  "cbffffb7fffdffffffcg24/dg11/7ffffffffb3g13/dffb1f5f3b3fffffffff7g11/1bff5fffbf5ffbg134",
  "/efeefeffffffbffffeffff3eaf6f3effffffbf7f3b2f63feg14/eeff3ff3fbeffefffff7fbg36/6ffffeg",
  "18/1ff3ffefffeaffffff6ffffebfffff1ffafe4ffeff1ffffeg27/ecg16/aeg16/bdg22/afffffbffffff",
  "ffcffag26/efeefeffffffbffffffff3feaf6fbeffffffbf77g16/7ffeffaafeffaefeffffffbff3g40/5f",
  "fdffffffff77g10/7ffdg41/dg28/cfffffffffdffdfffffdefffeeffffffffdfdfcfffecg12/cfdfcedfd",
  "ff9cfffcg139/cffefcffffffcffffffff7fdg21/7fcg23/dg40/dg16/3fffff7ffffffffbffbfb1ff37g1",
  "7/dfbg11/5g245/efffccg17/eefffeeg12/dffbf8ffffffefffffcffb8efffbffffffefcffffcg28/dg17",
  "/9dff7f3g15/7ffdffffffff7fffffff9dg44/eecfffffff4f7ffcffff8dff6eefffffffff7f9fcfefefff",
  "ffff6ffefecfee9fdfeefd4ffe9ffffef8g24/dg25/e33effffff9ff33fffff2cffffffeffffffffbae9fd",
  "3ffdfffef9ff3fdg36/3f3ffdffff5fff3f7fffffffffdfdg13/7f7fffbfbfffbfffff7g17/"]

/-- Packed bitset 52 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask52 : Nat := sunMask% [
  "g32/afffffffeg19/eg19/bfffffefffefffefag51/dg37/dffb9g43/dffffdffffff7ffffffff6g14/5ff",
  "ffdffffedg12/dfffcg11/cf7ffeg47/eg17/bfdg26/bffbfffefffffffeg36/efbg21/bffbbfffffeg16/",
  "eefbfbbffeffeefeffag31/dg11/cg29/dffffff7g10/effffff7g10/eg24/dg11/7g23/dg19/7g21/7g14",
  "9/bffffeg45/effbffbffeffeg44/6ffffeg18/1ffbfffffffeffffff7ffffebfffffbffafeeffeff3g50/",
  "aeg17/dg22/afffffbffffffffeffag47/7g16/7g20/effeefeffeefefffffffff7g43/dg23/dg41/dg28/",
  "dfffffffffdg23/dfdfffffecg14/dfcefffffbffffcg139/dffffdg15/7g125/bffdg23/bg11/7g249/dd",
  "g36/dffffcg12/cffb8efffbg60/bg33/7g55/dg33/7f9g16/effffff9ffffefffffe9ffffeg26/dg35/9f",
  "fbbfffffecg15/baebffbffdfffeffffbfdg36/3f3ffdffff5g31/7fffffbfbfffffffff7g17/"]

/-- Packed bitset 53 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask53 : Nat := sunMask% [
  "g30/bg11/bg17/bg21/bg65/ddbfffbg31/df9b9dg42/dffffdg15/7fdg12/dfff7ddff7fdg12/dg74/7g4",
  "0/bg53/bfffffff7g21/bg36/7g30/dg12/dfffffdg18/bffffdg17/dbffffbg11/dg24/dg35/dfffdg319",
  "/dg29/bffbg158/bffffffff3ffbfffbg33/bbffffbg12/7g67/dg70/dg18/dg14/dffffffffdg14/dfdff",
  "ffffbg149/dg15/7g90/dg61/bg261/dg55/dffb9ffffbg60/bfffffbg187/dg26/33fffffffdfff7fffff",
  "fdg15/bffbffbg13/dg41/dffff7g15/dfdg21/bg27/"]

/-- Packed bitset 54 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask54 : Nat := sunMask% [
  "g30/bg11/bg105/ddbffbg32/df9b9dg42/dffffdg15/7fdg12/dffffddff7fdg12/dg74/7g11/bg31/bg5",
  "0/bg21/bffbbg40/7g31/dg11/dfffffdg23/dg17/dg42/dg35/dffbg28/bbg290/9ffbg26/bffbg42/dg1",
  "6/bg17/bdg22/bg56/bffffffff3ffbg11/bg25/bbffffbg12/7g43/dg23/dg41/dg38/dg32/dg14/dffff",
  "ffffbg149/dg15/7g23/7g89/7ffffffffbffbfffff7g20/bg261/dg37/dffffdg12/dffb9ffffbg60/bg1",
  "07/bg17/bg23/bg11/bg31/dg26/bffffffff9ffbbffffffdg18/bffbg13/dg36/bffffdffff7g37/bfbg2",
  "7/"]

/-- Packed bitset 55 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask55 : Nat := sunMask% [
  "g30/bg11/bg11/bfffffbg87/dg37/dffb9g43/dffffdffffff7ffffffff7g14/5ffffdfff7fdg12/dfffd",
  "g11/df7g56/7g11/bg28/bffbg50/bfffffffbg16/bffffbfbg19/bffbg38/dfffdg12/dg24/1ffffdffff",
  "ff7g10/dffffff7fffdg31/dg35/dfffffdg29/dg165/bfbfffbfffffffbffffbg24/bffbfbg72/9ffbg26",
  "/bffbg158/bffffffff3ffbfffbfffffffbff7g22/bbffffbg12/7g53/7g13/dg41/dg28/dg33/dfffdfff",
  "fdg12/dfdfdfdfdffdg149/dffffffdffffffff7g49/dg40/dg16/3fffff7g14/1ff3g20/bg11/7g249/dd",
  "g54/dfffdffffbg13/dg46/bfffffbg35/bg55/5ffffdg36/7g17/7g10/dg24/dg26/bbfffffff9ffbffff",
  "ffbdg15/bbf9fdbffdg10/dg36/3fbffdffffdg15/dg15/7fffffbfbfffbg23/"]

/-- Packed bitset 56 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask56 : Nat := sunMask% [
  "ffafafffffffbg19/afag25/efeg17/bfffffefffefffefafeg11/bfbg10/bf9g14/9fbbg18/9fbb99g18/",
  "df9b9dg41/7dff7f5ffffffdfff6eg18/dfffffdff74cg11/edfffccfffffffffecffffef4g11/afffffff",
  "ff7fbff77f5ffffffff7g26/9ffffffff5ff5g15/7fbfffefffffffeffffffffbffbg24/cf9fabg18/bffb",
  "bbffffeefffffefffeffff9aefbfbbffeffeefeffafedg17/bffff3ff7ff5ffffffffeff8g29/5ff7fffff",
  "eg21/bf6ff6ffffffff7fffffffffdfffffdg11/dg23/dg13/5fffff7g21/dfdg13/aag17/dg34/59ffff4",
  "ffffffefffffeffff9g11/dffffffdfffffffffe36ffffffdfffddg12/8ffffcg24/cf67f4ff5ff5ffffff",
  "dfcefdbff3ffeffeg12/dffffeeg25/dg23/9ffb7ffff756fffffffffefebfffffbffafeeffeff8ff2ffff",
  "ffdffffbffffffffdffbdfdfffdfffffffefffeg22/bdg22/ag14/cffag10/6ef7g14/7f7g11/7g21/7g11",
  "/7ff6ff7ff6ffeefeffeefeffffffff7g14/7ffffffdff7f5g14/7ffdg18/df7ffddfffffffdff5g18/dff",
  "fffffdffdffffffffbf62g11/1ffff5fffffffffcg23/bf1fffef4cffffffffefffff8f8efffffbffff8ff",
  "fcff7ffffdg112/6f6g11/ddffff5g39/7g26/dffeg26/9ff7g41/bfffff7g20/bg11/dg122/66fffffffd",
  "fff7fdff77g31/dfff7fdff7g14/cffeefffffffdfffffdffeffdffffffff667fffffffff71fffff55ffff",
  "ffefff2bg24/dffffdg11/7cffa8ffff2g18/dg16/37fff7f7g37/ef67feffffffff6ffebffaeeg26/6g17",
  "/7fdg33/7fdfffffffff5ffffffeffffcedfffeefffffedffffeffffffdffffeeeffffffbfffffdg11/bfe",
  "fbag18/9ffbbbffffecffdffcfffeffffffffbfbaffdfffefffdbf9ffffffff3777g24/bfbff9g32/5ff5f",
  "fffffbfbg27/"]

/-- Packed bitset 57 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask57 : Nat := sunMask% [
  "g86/efffefffffeg137/dff7fdffffffdg23/dg121/dffdg66/dfdg57/effeffffffffdg37/eg41/eg45/d",
  "fffffdg49/5fffff7g21/dg136/dg12/cg40/dg18/effeg44/dg23/dg20/eg20/cfffffffffdg13/dfffdf",
  "dfffdfffffffeg65/eg31/7g35/7g11/7g17/eg33/dg43/7ffdffffffffdffdg18/dg10/dg38/eg41/eg15",
  "8/ddffffdg66/dg251/dff7g32/dg35/dfffffdfffffdg35/eg97/7g53/6g55/dg45/dg25/dg11/dg69/df",
  "fdfffeg25/dg41/dg32/5g39/"]

/-- Packed bitset 58 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask58 : Nat := sunMask% [
  "g32/ag57/efffefag65/9ffb99g18/df9b9dg47/dg30/dg23/dfffeg11/effffef7g65/dg29/bg11/eg36/",
  "cf9g21/bffbbg21/9befffffffeffeefeffeffdg28/dg11/8g65/6g24/dg55/7g21/dg257/dg23/9ffbg17",
  "/efebfffffbffafeeffeff8fffffffffdg23/dg34/bdg22/bg14/cffag64/7g17/7ffefffffffffefeg50/",
  "7ffdg20/7ffdg41/dg38/dg23/bg25/eefffffbg144/dffffdg141/bg26/bg11/dg137/dg39/7g19/cfffe",
  "g13/dffeffdg86/bbffffbg94/7ffffffbg48/dg35/dg23/dg10/edffffeg26/dg35/9ffbg17/effffffff",
  "bffaffdffffffffbfdg36/bffff9g42/bfbg27/"]

/-- Packed bitset 59 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask59 : Nat := sunMask% [
  "g90/efffffeg142/dg30/dg44/eg23/7fffffffdg35/dg78/dg44/eg14/effeffffffffdg125/dfffffdg4",
  "9/7fffff7g21/dg131/dffffdg12/dg40/dg18/effeg44/dg23/dg20/eg20/cff6ffffffdg13/dfffdfdff",
  "fdg11/eg61/effeg64/7g11/7fffff7g45/dff7fdg17/dg20/7ffdffffffffdffdg18/dg10/dg23/dg215/",
  "ddffffdg69/eg26/dg221/dg35/dg35/dfffffdffeg23/7g14/efffeg88/7g58/7g55/dg70/edffffeffff",
  "ffdg72/dfffeg25/dg41/dg32/5ffdg36/"]

/-- Packed bitset 60 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask60 : Nat := sunMask% [
  "g86/efffefffefag43/dg21/9fbb99g66/dffffdffffffdg23/dg38/ecffffefdg65/9g29/bfffeg44/cf9",
  "g21/bffbbg25/bffbffeffeeffffbffdg28/dg11/9g32/7g57/dg35/dg13/7fffff7g21/dg34/dg34/59g3",
  "4/dffffffdg36/9g53/bffbffeffeg68/9ffbg17/effffffffbffaffeffeff9ff2ffffffdg23/dfffffffe",
  "g65/cffag64/7g11/7g17/eg53/7ffdg20/7ffdg41/dg62/bf7g30/bffffeg139/dffffdg141/bg26/bg11",
  "/dg137/dg35/dfff7g31/dfffffdffeffdg35/effffbg51/bg94/7g55/dg35/dg35/dg67/bffbbg16/efff",
  "fffffbffaffffffeffffbfdg36/bfbff9g72/"]

/-- Packed bitset 61 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask61 : Nat := sunMask% [
  "ffffffeg11/efeg11/afffffefefbfbg15/bfffffbfffffafffffefbfffffefffefffefafafefefefeffff",
  "fffffbfbg19/9f13fbffffdg13/bf3bfbg12/bf7bfbdffb9fdfdfffffffff9f1fdbg16/efffffffdff6fdf",
  "fffff5ffffdffffffdfffdfffffff5ffffdffffeddfffefffffffdfffcfffffffdfffcffffeg14/bfbfbff",
  "fffff8feg11/afffdffeff8ffbfeffffffcffaf8ffffff9f9ffdg12/9f8af8effeff9f8adacfcedfffffff",
  "afbfffffffffafefffffffffafabff9fff9fafcaffffffff8fbaffbfffafafafffaffbffcfcecf9ffaffcf",
  "fecfaffacfdfdfdfffffff3fffafffffff1f6fffffffff1f4ff81fffefff0f8g13/9fffbd1f1fef7f6fffd",
  "f8f8e7fcffe7fff8fff6feeffcffeffffff6f7fffffffff4ff7fdffffffff5ffc5f77g14/4ffffcdffffdf",
  "fffffff7g11/d7fc5fffdfcfdffdefdfdeffffffff7fbfffffffff7ff9g14/7fdfff5f9g12/9ffffffff7f",
  "ffff7ffbffdf9fffdffdffff9fff5ffdg12/6g29/1f629f9fdf9g21/4fffffffffdfcedf9ffag16/cedfff",
  "ffff2f3g21/6ff7fe7f6fef3f13dfffffff8fbafffffffe9fbfff2f6efaafaaeebf8bfa4ffedf9f82fedfe",
  "eceg18/eg11/cffbfffffaeg29/eg10/afffffaffffffffcffaefeffeg20/af66feffffffaffffebf66afa",
  "f2faeffffffaf32ffefffeeff6feeaffbfeffaafeffbafeffffffaf32ffefeefeg21/6fcg20/76eg12/cff",
  "ffecffdfecff7efefffffffffefeffffffffdeecffdfeeffffffafbfefffffff9fefffffffffaf8ffb9fef",
  "cf8fcffeffffffffbffb8fffeecfffeefffffb8f8fce9f9ffbefffcfff8fcaefcfceg114/eg11/4f66fcff",
  "ffff4f47ff5f77g14/7f7ffdg12/7f6fffffeefefffffddg23/bg23/7ff7ff9ffbff5ff7g11/3ff9g11/bf",
  "fbffffffffbffbffffffffdg137/4fe6fdg14/67dfff4ecfffffff5f76ffcfffefcfffed6f6effffffddff",
  "ffff5fffdfcf6fcfcfcecfffffffafffefffffff8ffff8ffffffeffffe9ffbcfcfffceffffffafffff9fff",
  "fc8fffecaffffe8fffcebffbffffffefafffeedfffceffffffefffefffffffff6fffffffffefefffffefbf",
  "ffefbeg20/6fefff6ffaefffaeffeffeg11/beg11/6f7g11/6ffaffffff4f7ffa5f6fffff6ffeffffff4f7",
  "fffdffffe6f6fff6ffffaefeffffffffe6fffffcf7ffadffffeffffffbfbfbfffffff9g25/8bbeffffff8f",
  "fbf8ffffec9fcffcaffbffffabae9f9bf8cfffefffdbf9cffffeffffff3f3fbg19/1f3ff91f7fbfff3ffff",
  "fffffdfbfffffffff1f3ffd3ffffbbfffbf9fffff5fffbfdf3ffdffffff"]

/-- Packed bitset 62 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask62 : Nat := sunMask% [
  "ffffffeg33/eg37/eg11/efffefag21/bg21/73ffffffdg13/bffbfbg14/7fffdffb9fdfdg39/dff7fdfff",
  "fff7g23/5g11/dg11/dg11/dfffdg19/bfffbfffffff9g17/dffeg17/afbffffffffdffdg12/9fcafdfffe",
  "ffdfceffdg11/ag26/bff9g17/8ffaffffffffefffffbffbffffdeff9ffbffeffeefafffcfdfffdfffffff",
  "bg11/9g11/9fdff9dg29/dfdfffffeg11/cg11/eg15/7f7fffffffff5ffffdffffffff7ffddf7g15/cffff",
  "dg14/7g14/dffffffcffffdg16/bg12/dg14/7fdg18/9ffffffff7g13/9g11/9fff7ffdg12/6g29/1f629g",
  "27/cfffffffffdfeedf9ffbg26/7g23/7fffff7g17/bffbffffffffdfffff3fffffbffbffbffbffdfffdf9",
  "ff3ffdfffdg31/dffffffffeg30/eg55/bf77g14/bf6fbg13/affbg10/6fffbffbg22/77g29/7fdg35/dff",
  "ffffffdffdg26/dffdg12/bg11/9g16/bg23/bffffffdg11/9fffdfbfffffffffdfffffdfffffdg115/eg1",
  "1/df77fdffffff5f77g20/7ffffdg14/eg15/dg23/bg23/7ff7ffdffbg17/bg14/bg11/bffbffffffffdg1",
  "37/7ff7g17/7dg13/5ffeffffffffefffef7fffffffffdfffffffdfffdfdfffcfdfffdfffffffag11/9fff",
  "f9g12/bffbeg25/cfffefffffff8fffcfbffbffffffefafffefdfffdfffffffefffefffffffff7g19/bg27",
  "/7feg11/ag18/bg60/eg23/eg17/eg65/bffbf9ffffffffdffdbffbffffebffbffbffefffffffdbf9g12/7",
  "f7fbg21/7ff91f7fbg25/dffffd3fffffbg11/dfffbfdf7ffdffffff"]

/-- Packed bitset 63 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask63 : Nat := sunMask% [
  "g40/efbg51/eg53/dg37/dffb9g43/dff6fdg30/5ffffdffffedg12/dfffcfffffffdfffcg33/eg18/efff",
  "ffffefffffffffbg28/effafffeg50/bfffbg16/affffffag16/eefbffbfffffeeg31/5f7g15/1fffffff7",
  "g15/9ffffdffffff7f7g14/e7fffdg87/7g11/dg165/3f6fbfbfffbg33/eeffbffag74/9ffafffffffeg15",
  "/aeebffbfefffeg158/bf67bfbf6fbeffffffbf76g22/eafefffag64/77g13/dg95/eg12/dfffeg13/dfdf",
  "ceffdfffffffcg141/76fcg65/dg54/dffbfffff7g14/9g23/bg257/dffffcg22/eeg17/eg12/dfffcefff",
  "bffffffeg33/7g19/bfffffbg27/7fffffffbg61/5g23/dg11/7g16/e7g61/effeffffff9ffbfefffffcg1",
  "4/ebfe9fdbffdg53/3f7fffff7fffffffffdg17/7fffffbfffff9g23/"]

/-- Packed bitset 64 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask64 : Nat := sunMask% [
  "g40/eg39/bfffffefffefffefafag41/dfffffffdg37/dffb9g43/dff7fdffffff5g23/5g23/dfffefffff",
  "ffdfffcffffeg47/eg17/bfbg26/9ffdfffeffffcffeg36/afbbffdfffbg13/9ffbg22/deef9ffbffeffee",
  "faffag26/dg13/5ff85g35/7f7g14/e7fffffff7ffeg24/dg17/dg17/dg19/7g11/dfffffffffdfdg153/7",
  "fffbg39/eeffbffbg50/effffe7fffeg13/9ffbg14/7ffffeaffaeebffbfecffeff9ff2g38/cffbfffffae",
  "g40/afffffaffffffffcffag28/7g56/effeffefffffeffffffff7g68/dg38/dffdg24/dg11/bffffbdfff",
  "cg37/9fffce9fffffffffcffffffeg132/dff7fdg12/5ff7g32/7feg15/dg53/dffbg17/bg26/bg11/dg24",
  "5/dffffdg16/eg36/ecfffcefffbffffffefeffffeg26/7g19/bg33/7fffffffbg55/effffa7g17/7g17/7",
  "ffffeeg17/effffag60/bffbf9g21/baebfdbffffffefffdbf9g36/1f3ff97g35/7fffffbg11/5g17/"]

/-- Packed bitset 65 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask65 : Nat := sunMask% [
  "ffffffeg33/efbg17/bg11/bg21/eg53/dg13/bffbfbg17/bdffb9g43/dff7fdg18/dg11/dg23/dg11/dg2",
  "3/bfffbfffffff9feg15/dffeffcffffefffffffffbg10/dffdg12/9feaf8effeg20/ag29/bfffbg13/eff",
  "affbfffafefffffbffbffeffeefbffaffeffeeg19/bg11/9feg15/dfffffff5g15/bfffffff5fffff6g11/",
  "eg39/dffffdg12/dff7g14/cffffcfffffdg23/cdg131/eg29/bf67bfbg25/7g11/eeffbffag62/bg11/bf",
  "fbg14/bffffbfffbffbffbfbdfffdg157/bf67afaffffeffffffaff3ffefffeeff7ffefffbfeffebfffffb",
  "g41/6fcg20/7g14/cffffecffdfffff7efefffffffffefeg77/bg22/dffffffbffffdg127/eg13/76fdg35",
  "/dg14/6fffffeeffffffffdg23/bg29/dfffffdg14/3ff9g11/bffbffffffffbffbg242/ag11/9ffff8g18",
  "/cffffeg12/bffffeeffffcbffffe8fffcebffbffffffeg19/efffefffffffff7g19/bg27/7g13/ag48/eg",
  "23/eg29/eg74/dffeffffffbffbf8fffffcffdffcbffbffffebfebffbffeg25/7fbg25/bf7fbg30/dbffff",
  "bbg15/bg13/"]

/-- Packed bitset 66 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask66 : Nat := sunMask% [
  "f4f1f8f1d08ffffffff1f4b8f1cf88ffffffffc68af0c0c8f0c08cf0c488f8c4a8f4cfccf0f09cf8c8f9f2",
  "eff8f1e88ff9f8e8f0c18bf4f1f4f36222fffffff9cca8f04ff0fffffff04602f8f8f8f0cf80f26222f044",
  "0ff4f444f0f004f8c9e8f24ff0f5454ff8f8c8f04022f1f1f1f15131fffffff157f1g19/bd9f9f1f591f35",
  "113fffffff55555f1f115fdddfdf3dff1f15ffff9ddddf35133g109/1f9f1f3ef22fffffff34c21f06f0ff",
  "ffffff04ff2f84a80f04881f04800ffcc00f44c54f0fa04ffccecf2fff2f1490ff8c8cff15b13fdfff5f15",
  "f1ffffffff95f3ff17g11/7f33f95f91f15f91f17f11f15f11fd5ff5f1ff55fbffbbff5ff5fddf9fffdfd9",
  "f3ff33fcfff4fd5b11fffffff94620f84f02fffffff846f2fffffff8caf8f94240f8460fff4644f8f244f8",
  "caa8ffffffff620ff8cbc8fa4f12f2f3f2f762f2fffffff366b2f2ef32fffffff26e32f362f2fffffff662",
  "32f26632f66677f2ff36faefbaf37ff3fffffffaeafaf26232f8f9fff1410ffffffff1553ffecf8fffffff",
  "f0462ff4408ff0409ff1402fff458ff4f4g10/c8aff24fffffdf9ff9dffff4444ff0fdf2f1f906fffffff1",
  "4c30f04f10fffffff14e02ff4880f05890f04a00f04c00f64c44f0ff0cf8c8e8f24ff8f1d91ffcc8c8f448",
  "42g109/2fff2f36222g13/26f23fffffff26f22f2f6a2fff2a2f66666fa6e22f66666f2f226fffffff37ff",
  "ff7e66ffafaeafaebaafffffffd465cfffffffd4464g13/c4646fc44fffc7fc4fcf4ccfc4444fc554cfcf6",
  "44ffcceffe4ffefdcccffccccefc444ff4f5f7f140f2fffffff144f2g19/040f6f04fcff55153f06442f44",
  "4c6f8fcdff8c8eaf24ff2f1c0cffbcccaf0406ffbfff9ffdffcffffffffcffcfbdff8fffffffacffaffdff",
  "9facff8facff8ffffffffcffcfafffcffcffdffffffffcffffecffffacffef0f3f1f14201fffffff14621f",
  "acf01fffffff84603f04281f04f81f04201f0460ff44645fff215fbeabbf24ff1f1430fffcae9f15313f1f",
  "ff0fbfaaafffffff1ff22f5ff44fffffff1f602f1f080f1f28ff1f0f0f1fd15f7f676f1f0f4fbf8a8f7fff",
  "0f5f24ff9f8c8f1f222fdf5fdfff44ffffffff96428f84f08fffffff8662af8cf88f844c8f85408fffffff",
  "c444cf9f11dfffffffe4ffcf9400ff8c8f8f8404af2f1f0f1f080fffffff7f6a2f0ff80fffffff0f68ff0f",
  "090fffffffff080f6fea2f4f4c4f4f4c4f8f8f9f2fff0f1f0aff8f8d8faf2b6fbf9f5fff1f1fffffffb773",
  "bf9df11fffffffff793f95591f95191fd5111fffffffd5555fffffffbd9b9fffffffbf33ffdddfff9f193f",
  "6f1f1f35029fffffff35421f25f2ffffffff2563ff25fa1f250a1fffffff25421f674f7f2f025fffffff25",
  "ff1ff502ffed8e9f25823fcfdfcfdfcfcfffffffffefefcfffcfffffffcfefefdfefefcfcfcfdfdfffcfef",
  "cfcfffcfcfcfcfcfdfcfefffefffefffcfcfcfcfcfef0f1fff14040fffffff17d71f04f40fffffff4f646f",
  "040d0f040c0f44040f5f444f44444fcfccff8c8eaf24ff0f1404ff9d9d9f44442f3fffag13/76f2ff7ff22",
  "fffffff36f23f37fb3f3ffa2f3ff33f36f22ffff66f3fff6fbefaafb6ffafbefaffffffff76f2f"]

/-- Packed bitset 67 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask67 : Nat := sunMask% [
  "f0f1f8f1d08ffffffff1f4b8f1cf88ffffffffc68af0c0c8f0c08cf0c088f0c4a8f4cfccf0f09cf8c8f9f2",
  "eff8f1e08ff9f8e8f0c18bf0f1f4f36222fffffff9cca8f04ff0fffffff04602f8f8f8f04f80f26222f044",
  "0ff4f444f0f004f8c9e8f24ff0f5454ff8f8c8f04022f1f1f1f15131fffffff157f1g19/bd9f9f1f191f35",
  "113fffffff55555f1f115fdddfdf35ff1f15ffff9ddddf35133g109/1f9f1f36f22fffffff34c21f06f0ff",
  "ffffff04ff2f04a80f04881f04800ff4c00f44c54f0fa04ffccecf2fff2f1490ff8c8cff15b13f5fff5f15",
  "f1ffffffff15f3ff17g11/7f33f15f91f15f91f17f11f15f11f55ff5f1ff55fbffbbff5ff5f9df9fffdfd9",
  "f3ff33fcf7f4f95311fffffff94620f84f02fffffff846f2fffffff8caf8f94240f8460fff4644f8f244f8",
  "caa8ffffffff620ff8cbc8fa4f12f2f3f2f362f2fffffff36632f26f32fffffff26632f362f2fffffff262",
  "32f26632f66677f2ff36faefbaf37ff3fffffffaeafaf26232f8f9fff1410ffffffff1553ffacf8fffffff",
  "f0462ff0408ff0409ff1402fff450ff4f4g10/c8aff24fffffdf9ff9dffff4444ff0f9f2f1f906fffffff1",
  "4c30f04f10fffffff14e02ff4880f05890f04a00f04c00f64c44f0ff04f8c8e8f24ff0f1591ff8c8c8f048",
  "42g109/2fff2f36222g13/26f23fffffff26f22f2f2a2fff2a2f66666f26622f66666f2f226fffffff37ff",
  "ff7666ffafaeafaebaafffffffd4654fffffffd4464g13/c4646fc44fffc7fc4fcf444fc4444fc5544fcf6",
  "44ffcceffe4ff6fdcccffccccefc444ff4f5f7f140f2fffffff144f2g19/040f6f04fcff15153f06442f44",
  "446f8fcdff8c8eaf24ff2f1404ffbcccaf0406ffbfff9ffdffcffffffffcffcfbdff8fffffffacffaffdff",
  "9facff8facff8ffffffffcffcfafffcffcffdffffffffcffffacffffacffef0f3f1f14201fffffff14621f",
  "24f01fffffff04603f04281f04f81f04201f0460ff44645fff215fbeabbf24ff1f1430fffcae9f15313f1f",
  "ff0fbfaaafffffff1ff22f5ff44fffffff1f602f1f080f1f28ff1f0f0f1f515f7f676f1f0f4fbf8a8f3fff",
  "0f1f24ff9f8c8f1f222fdf5fdfff44ffffffff96428f84f08fffffff8662af8cf88f840c8f85008fffffff",
  "c444cf9f11dfffffffe4ffcf9400ff8c8f8f8404af2f1f0f1f080fffffff3f6a2f0ff80fffffff0f68ff0f",
  "090fffffffff080f2f6a2f4f4c4f4f4c4f8f8f9f2fff0f1f0aff8f8d8f2f2b6fbf1f5fff1f1fffffffb773",
  "3f95f11fffffffff713f95191f95191f95111fffffffd5555fffffffbd9b9fffffffbf33ffdddfff9f113f",
  "2f1f1f35021fffffff35421f25f2ffffffff2563ff25fa1f250a1fffffff25421f674f7f2f025fffffff25",
  "ff1ff502ffad8e9f25023fcfdfcfdfcfcfffffffffefefcfffcfffffffcfefefdfefefcfcfcfdfdfffcfef",
  "cfcfffcfcfcfcfcfdfcfefffefffefffcfcfcfcfcfef0f1fff14040fffffff17571f04f40fffffff4f646f",
  "040d0f040c0f04040f5f444f44444f8fccff8c8eaf24ff0f1404ff9d9d9f04442f3fff2g13/36f2ff3ff22",
  "fffffff36f23f37fb3f3ffa2f3ff33f36f22f7ff66f3fff6fbefaaf36ff2fbefaffffffff36f2f"]

/-- Packed bitset 68 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask68 : Nat := sunMask% [
  "fff9f9fffddffffffffdfdffffffd9g11/bfcfff9fef9dg20/efbg13/9fffbfffdfffbfcffdbfcfffcffef",
  "fefffffffddffdffdffdfffffffdffdffffffffecfdg20/efffeffffffffeffcfdfffffdfffdfceffef1f5",
  "ffff5df7fffffff957g27/3f59g14/7fffff3f7b7fffffffbfffdfffffffddfdffbd5b7g116/effeg25/df",
  "ffbfdcf99g20/effffffbbefffffffefffafdf9ffffdfffffdb9bfdg17/bfffffbg12/7fffffdffff35g22",
  "/7g12/7ffffdg11/bg14/d5g11/dfffff7fffffffff7f7g27/6fffef6g24/ddfffffff2fff2ff6ff6fffff",
  "fff7ff3f3fff3fffffff77ff7f3eff3g19/7fffffefffefffffff3fff3fffffffbfffbfb6ff2fcfdffffcd",
  "g11/7g15/177bff5df9g22/eg15/2g17/d55fff1fff2fffff6fffffff55ff3f3dfd3fffffff17ff3ffdfd3",
  "f35fdg14/7fffff3fffeffffffff7ffaf1fffffffffbff7ff2g133/3g11/3ffbff3ffbg26/3fbbffffffff",
  "37g16/bfbbg10/eg11/7g17/7f7feg31/6f7g27/7fffffff7ffcdf6fffffff3d5f3g19/0cff7f26g16/7e7",
  "fffag11/a6ff3fffbffffdfdbf849fffbfffbffdffdffffffffdffdfbdff9g17/dfacg52/acffff6f3f3ff",
  "6g10/377f3fbdff1g19/64g16/7fffffffaf7fffffffeeffff9ffffffdff9fffffff1fffffffefffffffff",
  "bfffff7g11/9ff9ffffffff3fa9g16/efff3fbg15/7fafffffffffdfefffffffdg17/dffdfd9g11/bffcfd",
  "fffceg23/bbfffffffffeffffffbbfffdff9ffeffbf6fff0ffffdcfffffff7fff3g16/bff4ff91g19/7fff",
  "ff6fff6fffffffefff9f5g11/effb6g109/7f3g17/7fffbg11/3f7bffaffbffff2bg16/6fffff3g17/bbff",
  "ffffffbfabg10/cfcg63/efefffffffefffefffefffdfffffcfcfef8f9fffffdfffffffff9fdg15/dfffff",
  "8cffdfac9g21/eg11/eeffef9fffff9dffffdddfff7g23/7g11/37fbff3fffff3g23/3fff7fffffffbfffb",
  "fbffbfffffffff7fbf"]

/-- Packed bitset 69 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask69 : Nat := sunMask% [
  "fffbg89/bfffffffffefffffeg48/dfdg20/eg29/efffffbg50/dg14/7fffffffff7fffffffbfffdffffff",
  "ffdfdffbffb7g151/dff9bg27/bbg16/dg11/b9bg118/dg18/7fffffffff7f7g33/6g24/ddg117/dffffdd",
  "g28/77g29/eg49/7g13/7dg10/77ff7ffffd7ffffdg14/7g23/5g15/7g133/7g11/3ffbff7ffbg28/bbfff",
  "fffffb7g18/bbg10/eg29/7fffeg31/7f7g39/dg33/dffffff7g16/7g17/bfffffffbfffffffff9f9fffbf",
  "ffbfffffdg13/bfffbg20/eg58/ef3ffff6g17/dff9g20/eg16/7fffffffaf7fffffffeeffff9fffffffff",
  "9g119/dg23/dg20/eeg23/bbfffffffffeg14/9fffffbf7fffdffffdg32/4ffd5g41/df5g11/efff7g109/",
  "7f7g21/bg11/3f7bffeffbffffebg16/6g33/bfebg86/eg11/dfffffcfffffdfbg33/dfffff8fffdfffbg3",
  "3/efffff9fffff9g104/bg13/"]

/-- Packed bitset 70 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask70 : Nat := sunMask% [
  "g29/9g17/dg27/bg13/9g11/bg55/edfdg104/bfd9g14/7fffff3f7bffffffffbg19/5f7g151/ddf9dg27/",
  "bbg12/efdf9g10/db9g26/bg18/dffff7g41/dg45/7fffffffff7g29/7g63/bfff7fffffff77ffff3fff7g",
  "19/7g17/3fff7fffffffbfffffb6ff6g37/bffbg44/bg47/bffdffffffff3fffffffff7f7ffdg14/7fffff",
  "3g15/af1fffffffffbfffff6g154/bg28/bbg28/bbg40/7g35/7g75/9dffff6g17/7effffbg11/eeg14/bf",
  "94g28/bfffbg19/adg52/acg32/bg19/6dg24/bfffffffffeeffff9fffffffffbg43/bffbffffffffbfa9g",
  "16/efff3fbg27/dfeg30/dg17/dg28/bbfffffffffeffffffbbg53/bfffff97g41/9g16/b6g133/bg11/bf",
  "ffffbg25/7g23/bfffffffffbfbg87/efffefffefffffffffcfcfeg43/9dffdfad9g33/eeffef9fffffbff",
  "fffddg40/b7fbff3fffff3g23/bg15/bg18/"]

/-- Packed bitset 71 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask71 : Nat := sunMask% [
  "fff9g15/dfdffffffdg14/cg49/bfffffffffcffdffcg17/ddg16/dg12/dfdg20/eg17/dg11/cfffffbg17",
  "/b57g29/79g14/7fffffbffb7fffffffbfffdg13/bd7b7g151/dff9bg27/bbffffffffefffffffdg11/b9g",
  "132/dfffff7fffffffff7g35/7g33/2fff3g14/7ff3f3fff3fffffff77ffff7fff7g25/eg11/bfff7fffff",
  "ffbfffbfffff3g38/77g29/eg39/1fff3g19/3ffd3fffffff1ffffffffd3f3ffdg14/7fffffbg17/5fffff",
  "ffffbfffff3g154/bg28/bbg28/bbg22/7g17/7fffeg31/6f7g35/7g13/3g23/dfffff7g17/7fffffbg11/",
  "bg17/95ffffbfffbg19/bfffbg17/dfbeg58/6fbg21/bfff9g45/af7g13/9fffffffffbfffffff9g17/bg1",
  "7/dg11/bfa9g16/efffbfbg17/afffffffffdfefffffffdg22/d9g20/eeg23/bbfffffffffeffffffbbfff",
  "fffbffeffbf6fff1g13/7fff3g16/bff6ff93g37/efffdg13/effb7g109/7f7g17/7fffbg11/3ffbffaffb",
  "ffffebg16/6g33/bfebg86/eg17/cfffffcf9g15/9fdg21/8fffdfbc9g33/eeffff9fffffbfffffdg98/bf",
  "ffffffff7fff"]

/-- Packed bitset 72 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask72 : Nat := sunMask% [
  "g29/bg11/bfffffbg27/bg13/bg11/bg32/dg22/effdg106/d9g14/7fffffbf7fffffffffbg19/5f7g154/",
  "9dg20/effffffbbg16/9g11/b9g138/7fffffffff7f7g27/6g63/bfff7fffffff77ff7f7fff7g37/bfff7f",
  "ffffffbfffffbfff7g37/bg47/bg47/bdg10/37ff3fffff3f3g17/7fffffbg17/1fffffffffbfffff7g133",
  "/bg17/7ffbg26/bfbbffffffffbg19/bbg40/7f7g33/6g75/1fff7f3g17/7effffbg11/eg15/bf8g29/bdf",
  "fbg19/ag84/dff3g19/6g25/afffffffffeeffff9fffffffffbg57/edg16/eg21/7g11/dg32/dg46/bbfff",
  "ffffffeffffffbbg56/5ffd7g19/7g17/efffff5g11/efff7g133/bg11/3g13/bg17/7fffff7g27/bfbg87",
  "/eg17/cg47/9fffdfbfbg33/eeffff9fffffbg47/bfffff3fffff3g23/bg32/bf"]

/-- Packed bitset 73 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask73 : Nat := sunMask% [
  "g22/b8g14/eefafff7f9f2f7afffe6fefafefef6efeffffffffaeef9f2eff9fbeebfffffffffef8g23/eg1",
  "4/effaag13/effeefbdf8ffeg11/adfe8fffffeffdg10/affag24/3g21/bfbf5f5bffff5f7fffffff7f7ff",
  "fffffffdfdfff7fffffdg161/bfffff95ff5ffffffff5ee5ffffa4feg12/dfecfbfffef95bfffffffff95f",
  "bg21/5g20/bfddfdfffffffff7ffff15ff7g17/bfffffffdg11/3g26/b9g17/bg15/7f5fff7bffff7g12/b",
  "9g152/7fbg14/aefaffffffffag12/7fag29/bg35/bg18/afffbfbfffbbffeffeefaffaeg13/afbeafafff",
  "afbfb9g166/7bffff3bfff77g48/bg21/5feg14/eeeeffd77fffdfffffcf6edfffffffff7efffffffffcce",
  "fffffffffeceffffffffd5g46/15ffff6ffeffffffffeffcef6ffeffffffffdfffff2effff1cfeffffffff",
  "1ffeg21/cffeg14/effaffdffbg32/cg11/dg10/acg25/e5g13/eeeeffdf7d5fdffeffcf6e5f456eg15/ee",
  "fffeeffff55fdfffffffff7fdg23/ag14/bffaag10/affffff7f1ff9ff7g14/aff7fffbfdffdg11/ag21/e",
  "fag14/eeeefffdfbffffffffe7ceg26/eeffffff08ffffffffeffeg131/bbg31/dddfdg19/bd9b9g19/9ff",
  "9g21/dff5g13/bfffffbdff1f7g11/3d5f5fff7g15/3fffdffd1fffffffff3dg26/eg15/efffdfffffcfcf",
  "ffdfdfffcfefffeg13/dfdfefffefffefffffffffcg24/7ff5g19/557fdfefcg11/4f4f6e6fffffffffeee",
  "fef6effef555fffffffff64g23/6fbg14/befbff37fb3f7g11/37fb6g13/bfffafffffag13/7efbf"]

/-- Packed bitset 74 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask74 : Nat := sunMask% [
  "g41/bfff7f9g20/eg14/9ffeff9ffeg11/eg43/bbg19/bffag14/adfe8ffffffffdg38/3g25/5f5bg14/7g",
  "11/dfdfff7g167/bfffff9dffdg16/aeg14/dfecfbfffefddg11/dfbg45/dg16/bg29/dg11/7g27/dg45/7",
  "g166/7g16/bffbg108/bfffbfbfffbg12/aeg15/beafffffaffffdg167/bfffffbg53/bg21/7g24/7g24/e",
  "fffffffffeeefffffffffeeefffffffff7g46/1dffff6ffeg11/eff7ffeffffffffdfffffeeffffdcfefff",
  "fffff5g24/cffeg23/bg32/cg11/dg10/ecg52/dffeg27/effffeeffffddg55/bg11/ag11/bff7g14/eff7",
  "g20/eg21/eg23/dfbg39/effffffddg11/eg132/bg55/bdff9g61/bfffffbfffff7g19/7g33/7g27/eg27/",
  "cfffffffffeg19/dfffefffefffefffffffffcg47/ddffdfefdg13/eg14/effefeeffefdddfffffffffecg",
  "23/6g16/bffbff3ffbff7g14/beg13/bfffafffffag13/7efff"]

/-- Packed bitset 75 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask75 : Nat := sunMask% [
  "g149/bg37/bdff9ffffffffdg38/7g21/bfbffffbg28/dg171/bfffffbfff7ffffffff5ff5ffffbg15/dg1",
  "0/ddg13/bg42/bg49/dg39/dg35/dg176/7g19/bg89/bg18/bfffbg18/bg16/bfbg10/dg167/bg81/5g28/",
  "dfffffdfffdg20/ddg11/dg10/7g46/bg47/ddg253/bg18/bg10/bffffffffdffbg17/bffffffffdffdg11",
  "/bg57/7g36/dg144/bbg31/dfffdg19/bd9b9g61/bfffffbfffbg109/dfffffdfffffdg21/dg47/7g27/dg",
  "11/dg40/7g23/7fbg14/bffbffbffb7g13/b7fbg14/bg28/"]

/-- Packed bitset 76 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask76 : Nat := sunMask% [
  "g49/3ffbg14/7g17/7g20/bg41/bbg37/bfffbffffffffdg13/bg24/bg21/bfff5fdbg14/7g11/dfdfffff",
  "ffffdg161/bfffff9dg11/dffdffffbdg14/dffdfbfffff9dbg12/bg21/5g20/bg14/7ffff15g28/dg11/7",
  "g27/dg35/dg23/dg152/7g19/bffffffffbg44/bg54/bfffbg15/bffbg14/bfbfbfffffffbfbbg167/bfff",
  "ffffff7g49/bg21/5g22/d7ffffdfffffdfffdg20/ddg11/dg10/7g46/9dg46/ddg146/dg19/dffdffffff",
  "ffdfffdg31/ddfdg50/bfffbg10/bffffffff1ffbff7g14/bff7fffbg62/dg11/7g36/ddg144/bg55/bdff",
  "9g61/bfffffbg17/bg23/bg65/dfffffdfffffdfffffdg69/dg20/dffffffdg11/dfdg25/ddg35/7g16/bf",
  "fbff3ffbff7g12/7fbg14/bfffbfffffbg13/7ffff"]

/-- Packed bitset 77 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask77 : Nat := sunMask% [
  "g23/dg23/dg35/dfffffdg59/bg19/bffbg14/bdff9ffffffffdg38/7g25/dffbg26/dfdg171/bfffff9df",
  "fdffffffffdfffffffbg26/ddg13/bg44/ddg11/7fffff7g28/dg39/dg212/7g19/bg21/7g96/bg12/bg16",
  "/bg12/dg167/bfffffbg53/bg21/5g22/dfffffdfffffdg24/ddg11/dg10/7g46/9dg46/ddg35/dg20/bff",
  "dffbg32/dg157/bg17/bg11/bg11/bg17/bg69/dg11/7g37/dg143/bbg31/ddg22/bd9b9g61/bfffffbdg4",
  "7/ddg63/dfffffdg95/ddffdfffdg52/7g23/7fbg14/bffbffbffbg14/b7fbg14/bg28/"]

/-- Packed bitset 78 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask78 : Nat := sunMask% [
  "f6f7g15/3f6g17/6cff2f7fff2f7cffff6effbffeff6ffcff6f6fffefefff6ffffffffeffbffeffaf7cffc",
  "fffeg13/9dffag13/8ff8ffcfffffeffeffaffeaf9ffaffcffeff8ffaef8ffeafffffefddffffbffeafcff",
  "eef5f5fdg13/1f7fdg19/bfdfff1f59ffff5fffffffff5ffdff1f5bffdfffdf3fffdf9g11/bf5bg110/dfd",
  "fdg31/9fffff8df8fffffffffd8edffffaefcdffff9faafffdcecfafffef9d98ffaffefffdb9ffdg17/9dg",
  "23/5ffff77ffff37ffff9fffffddg22/ddg10/bfffffefffeg15/efdg15/6fffffffffefefffffeedfffff",
  "ffff6cffff6fefeffecfffffffffeeffeffffffffdg21/76fbg13/26ebff367g10/e2fafafffef6e6fffaf",
  "fbeffffbbf3fffbfffffffaeafafaf6fafeg17/377g15/266aff7f7bff272g15/7f6g10/eeeffbffffffff",
  "bg14/cfdfeg13/9fefag13/9fefffffddffcf8dff8faeff8ffeeffffdffaffeef8f8eafefffaf9f9dffefa",
  "eafff8cag146/6fafffffafffffffff67feffffaeffe7effffbaeg14/efeffffbeeffebaeg19/d66fcg13/",
  "c66effc45fffcffeffcf4ecfeffeefcdfeffff6eeffccefffffffffcdeffeeeeffc45fff4f5g15/7f6feg1",
  "9/8cdfff67feff551fbffffeff4e6cff9fdfffccceef2effbfdd8cffbeeeaf948eg21/cffeg13/eg11/adg",
  "26/effcg11/cffffeeffffacffef6g17/146f9g31/9fbf9g15/2fffbeafbfffffff9cfffffeafbfffffff5",
  "fffcg13/1fffeg13/1f6fffffffff1f28ffff0f8f9ffbdf7f6fff1f1fefbf8e8f7fff8f7faeffffaeffff6",
  "eefdfdfdg13/beg16/8fefffacf8ffffcfff8dfeg14/9f9bffffffffeeffff9c88ffaeafbf9c8cbfff7fdg",
  "15/7fbg15/79fffff9g10/3f9fffffffff7dffff7fffffbf9fffff9fffbbg10/3bffffdfdg17/bg19/dd5d",
  "ff951dg14/dd7dffffffffbdff9fffffffbfbfffffffff9f1dbf6f7g15/377g15/27fbff2ffaffff3affff",
  "ffffbffbffff7g15/3fffbff7baffefbebfafbbffeg19/efeg13/efeg11/cfffdfdfffdfffffcfffffdfff",
  "ffefdfffefffefffefffefefefcfcfefcfdg15/9fff9g13/cfefff8cdfffcdcfffccafffdfffcfcdffffcf",
  "cfffaeafafaeffaf9cffffbfbfbfccffafffffeg31/b6fbff3ffbff3ffbffbfffbffffbefffffffbfffefb",
  "fffafbfffag14/efff"]

/-- Packed bitset 79 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask79 : Nat := sunMask% [
  "g43/eg35/eg23/efffffcg17/ddffeg13/9ff9g32/afffef8fffafffffefddffffbfffbfcfffef7f7fdg13",
  "/1f7fdg27/79g14/5fffffbffbffdfffffbfffdg13/bf7bg152/ddf9g20/ddffffffbbfffdefffefffffdd",
  "g11/db9ffdg17/bdg23/dffff77g16/dg23/ddg10/bfffffefffeg17/dg15/7g35/7fefffffcg22/dg21/7",
  "ffbg13/77ffff3eg22/7fffffefffefffffbfbfffbfffffffbfffbfbfffafeg35/b77bff7ffbff377g17/e",
  "g15/bg23/dg35/9ffffffffdfffffdg20/bfffff9fffbfffffbfdfffffffffbfffffbg146/7fbfffffbg28",
  "/bbg28/bbg20/df6fdg13/d77fffcdg22/ddffffff6g28/77fff7g17/7g23/ddffff7g17/5fffffbfffffd",
  "dffffbfffbfddffffbfffbf95g23/eg28/bg27/eg31/6g17/146f9g51/afffbeefbfffffff9dg16/dg17/b",
  "g17/9g11/9fb9g16/efffbfbg17/ag11/efffdfffdg13/beg16/9ffffffcfdg28/bbfffffffffeffff9cab",
  "ffbfffffbeafffffffdg15/7fbg16/bfffff9g28/7fffffff9fffff9g15/7bffffffdg17/bg19/ddfdfff5",
  "7g17/7fffffffffbdff9fffffffbfbg15/7f7g15/bf7g15/3ffbffaffbffff7bg16/7g24/bffffffffaffb",
  "ffeg21/eg55/efffffefffeg13/cfffffcg17/9g23/8cfffffdg16/ddffffeffffffebfffeeffef9dffffb",
  "fffbfcfffag37/b7fbff3fffff7g23/bfffffbfffffbfffbg18/"]

/-- Packed bitset 80 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask80 : Nat := sunMask% [
  "g19/3g41/bfffff7g17/7ffffffffeg50/bffag17/eeffffeg14/bffeafffffeffdg34/5f7g21/bg13/7ff",
  "fffffff7g11/dg11/9g167/9dfeg10/eefffffag15/deeffbfffff9dbg33/bdg35/7ffff9g29/dg39/dg15",
  "/7g19/dfffffffff7g13/dg170/67ag53/bg71/effbfffeg13/bfbeafffffafffbg168/bfffffffff77g69",
  "/d76fdg19/d67fffffffffdf6edg20/ceefffffffffcg58/9cg19/eg15/cfeeffeffffddfeg140/5f6fdg3",
  "1/dfffdg20/eefffffffffdcg34/1g17/3f7g17/7fff9ffbff7f7g15/7fffbffffeg33/eg18/effffdg13/",
  "eg27/effffffecg144/bg55/bdff9g93/7g23/bg37/eg31/dg33/eg37/dfffdg20/cg20/cg14/effeffeff",
  "efddg52/b6fbff3ffbg17/beg13/bfffafbfffag18/"]

/-- Packed bitset 81 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask81 : Nat := sunMask% [
  "g40/eg17/eg11/eg38/cg35/9ff8g14/affeffdffeffdffeffeffaff8ffeafffffefddg18/7fdg13/df7fd",
  "g43/dffdfffffbffdfffffffffdg169/ddf8g10/befffffaffddffffffbafffdeeffefffffddg16/dg17/b",
  "g24/5g10/bfffff9fffffddg22/ddg16/efffeg17/dg15/7g35/7fffffffcg133/eg36/67bfffffbg22/6g",
  "10/eefffbg68/dg36/bfffffbffffdg159/6fafffffag10/7ffffffaeffe7effffbg16/efeg32/d76fcg19",
  "/c5g10/cffeffeffeeffdfeffff7efffdeg10/dg58/ddg10/dg11/dffdfffffffffdffffbfffbfddfdg122",
  "/eg17/d76fdg31/dg19/7ffffeefffffffffdcg16/dg17/bg17/9feg17/3fffdfffffff6fffff3g17/eg15",
  "/dfffdg13/beg16/9feffffdg10/affeg16/bbffffffffeeffff9ce8g144/bg19/ddfdg23/dffffffffbdf",
  "f9g43/b7g16/bffbffaffag17/bg20/bffffffffag14/eg21/eg31/dfffffdfffffdg21/eg19/cg17/dfff",
  "dg19/ecg16/dfffcfddffffefffffeeffefeeffefdcg52/b7fbffbg11/bg23/bfffffbg22/"]

/-- Packed bitset 82 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask82 : Nat := sunMask% [
  "g19/7g23/7fffffeffcg14/7ffeffffffffeg23/effcg24/eg13/bffbg29/effffffffaffeafffffeffdg1",
  "0/effeg20/7g29/1f59g14/7g11/dfffff3g173/ddf9g33/dfecfffffefddbg10/db9g20/bdg23/dg46/dg",
  "11/bg27/dg15/7g29/7g13/dg151/37g16/b7fbg26/7feg15/bg41/bfffag13/bg11/dffdg26/9ffeaffff",
  "faf9g14/eg155/bg58/bbg40/7g30/eg10/eeg11/eg10/7g21/7fffeg19/9dffffeffeg14/7ffeffffffff",
  "ccfeefaeffffddfeffffffff94g23/cffeg25/adg29/cg11/cg10/acg22/7fffdg56/eefffffffffddg34/",
  "3g17/bg13/38g14/7f7g15/7ffffffffeg10/7eg21/eg23/dfdg39/effffff9bg10/aeg132/bg27/bg27/b",
  "dff9g43/bg17/bfffffbg25/7g23/bfffffffffbfbg25/eg57/dfffefffefffefffffffffcfcg21/bfffdg",
  "19/9dffffcddg28/ebfefeeffef9dg10/ccg40/b7fbff3fffff3g29/bfffefbfffag14/efff"]

/-- Packed bitset 83 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask83 : Nat := sunMask% [
  "fffffffff6g29/7fbfff7fbg20/effffff3ffffeafbffeffbffeefffffffbffeg11/6f76g14/7ff1g10/33",
  "fffffffeffd4fffffffbffbfffff7ffffffffacff8ffffffff4ffffffffbg14/7577g37/dfd9g22/33ffdf",
  "dg142/efeeg13/dg11/bfffff9dfddfdfecdg10/aeffeffffffbaffffffffbfffefdcdg10/db9g26/97g17",
  "/dg17/7g28/dg11/bg30/5ff7fffffffff7f7g19/e76effff6effffffffdcfeeg32/6ff6g13/bfff7fffff",
  "ffb7ff7fbfff7g13/b7g16/aeffefbg11/bfffffbeg11/6f6g17/bffffffffbff3g21/7g22/beg30/d46g1",
  "6/1g12/3fffdf1fffag11/ea2fffeg11/8e8fffff8ffffdffffffbfffa7g119/7g14/b7f3g14/bf7bffff7",
  "bffffffffbg13/b3ffffffffbg19/bbfffffffffe67g28/7f7fff7fffffff7g15/76ffff76fffeeeffffff",
  "fffeeeg10/7g10/effeg31/9dff7fbg12/7f63ffefeffffffffdfffffeeffffdcfeffffffbf84g11/dg16/",
  "bdffbfffffffbfffbffdffbfefffeg26/cg22/acg11/ef65g13/bffbbg19/8ffaffffffffa762g10/33ffb",
  "eabffeeffffd5ffffffffbg31/dff5g10/73g10/e8g11/3ffffefffff7g27/df66g11/cg15/7fdffffffff",
  "f773fffff9ffff7g23/33fffffffffefffff7fdg11/eg11/ccg28/bfffff93g17/2ffffefffffeffffff9f",
  "ffffbg16/bg10/dfdg14/df9g14/9dd99fff9ddg25/bd9b9g33/7g15/bg11/bfffffbfffffbg19/7fffff3",
  "g27/bfbg11/cfcg13/dg25/cfcfffffffefeg17/dfffefffefffefffffffffcfeg11/ddg32/ddfddfaf9dc",
  "g10/eeffefffffffefffc9fefeeffefdddfffbfffffecfeg29/7ffffffffb7f3ffbfffffbffe6fffffffb7",
  "fa2ffffeffffffffbffaaffeffag14/ef2f"]

/-- Packed bitset 84 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask84 : Nat := sunMask% [
  "g41/bg33/bg13/bg11/bg55/eg110/bg22/3g208/effffffbbg29/bg148/7g29/6g75/b7ffffbg41/bg11/",
  "bfffffbg32/bffffffffbffbg44/bg73/eg17/eg171/bg19/7bg28/bbffffffffbg20/bg40/7fffff7g29/",
  "7g17/eg57/bfffffbg18/eg32/bfag29/bfffbfffffffbfffbfffffffeg53/eg32/bg20/ag26/bffffffff",
  "eeg72/eg17/eg113/bbg272/bg11/bg31/7fffff3g27/bg89/efffffffefffffffffeg53/bfbg33/eeg10/",
  "bg47/b7fbffbfffffbg58/"]

/-- Packed bitset 85 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask85 : Nat := sunMask% [
  "g41/bfffffbg35/bffeffbg14/eg83/dffdffffffffdg64/dff9g26/dfdg171/bfffff9dg23/eg16/bffff",
  "fdcg11/dfbg45/dg46/dg11/bg73/7g10/dg64/bfffffffff7g31/afffeg13/bfffffbeg40/bffbg112/df",
  "ffffbg30/eeg10/dg166/7bffff7bg53/bg46/7g23/7eg21/efeg56/9dffffbg18/efeffffffffdfffffee",
  "ffffdcfeffffffbf8g45/bffdffbg32/dg22/acg151/bg11/8g53/6g47/bg47/dg11/eg152/9df99g31/bd",
  "9b9g61/bg31/7g33/bg55/cg33/efffeg13/cg47/ddffdfaf9g28/d9fefeeffefffffffbfffffeeg43/bff",
  "bg35/bfffefffffeg14/ef7f"]

/-- Packed bitset 86 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask86 : Nat := sunMask% [
  "g41/bfffffbg41/bg67/effdg39/dg64/dfd9g206/ddffdg20/eg20/efdcg11/dfbg45/dg46/dg11/bg73/",
  "7g75/bfffffbfff7g37/bg11/bfffffbeg40/bffbg112/df7g41/effffdg166/7bffff7bg53/bg46/7g29/",
  "7g17/eg57/9dg23/eg16/eeffffdcffffffffbf94g44/bfffffffeg53/acg52/9g35/eeffffddg55/bg11/",
  "9g22/7g78/9g39/efffffffdg53/bfffff93g41/bg16/bg44/9dd99fffbg93/bfffffbg25/7fffff7g27/b",
  "g89/efffefffefffffffffcg47/ddffdfaf9g33/eeffefddffffbffffffdg40/bffbffbfffffbg36/effag",
  "14/efbf"]

/-- Packed bitset 87 in the quad geo2r05neg x certificate. -/
noncomputable def certificateQuadGeo2R05NegXMask87 : Nat := sunMask% [
  "g41/bg44/effbg11/bffeg29/7g22/efffeg106/bg22/3bg207/efffffffbg29/bg26/bg108/7g42/7g75/",
  "bfffffbg41/bg17/beg31/bffffffffbffbg45/eg49/bg212/b7fbg16/7bfffffbg22/bbffffffffbg20/b",
  "g46/7g23/7fffff7g75/bfffffbg18/eg32/bfa6g28/bfffbfffffffbfffbg11/eg49/eeg28/bffbg20/bg",
  "26/bffffffffeeg155/7g13/bfffffbg302/bg11/bg31/7fffff7g27/bg89/eg17/eg53/bg18/eg16/eeg1",
  "0/bg50/bffbg60/efff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R05NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R05NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R05NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R05NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R05NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R05NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R05NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R05NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R05NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R05NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R05NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R05NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R05NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R05NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R05NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R05NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R05NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R05NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R05NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R05NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R05NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R05NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R05NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R05NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R05NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R05NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R05NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R05NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R05NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R05NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R05NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R05NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R05NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R05NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R05NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R05NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R05NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R05NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R05NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R05NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R05NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R05NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R05NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R05NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R05NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R05NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R05NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R05NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R05NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R05NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R05NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R05NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R05NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R05NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R05NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R05NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R05NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R05NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R05NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R05NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R05NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R05NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R05NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R05NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R05NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R05NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R05NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R05NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R05NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R05NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R05NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R05NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R05NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R05NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R05NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R05NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R05NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R05NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R05NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R05NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R05NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R05NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R05NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R05NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R05NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R05NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R05NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R05NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [22277, 64943, 187297, 63753, 197483, 150, 50416, 168386, 28500, 221315, 86129, 176246, 420,
    59306, 183, 40501, 17112, 50367, 44231, 78309, 196877, 63858, 146640, 193212, 59358, 65009,
    17087, 22806, 43428, 129291, 72798, 198059, 91551, 699, 201257, 163289, 40901, 197568, 124953,
    68845, 1007, 188640, 27975, 18352, 61285, 87666, 90706, 29403, 159085, 64041, 188783, 39859,
    167793, 134154, 25288, 172751, 169334, 68337, 31800, 45067, 25209, 40886, 235524, 50541,
    31999, 50740, 189702, 68024, 17558, 28572, 183038, 120855, 17621, 81456, 60306, 50933, 72710,
    33572, 154583, 108844, 172770, 112940, 42354, 146919, 157203, 69041, 18101, 17695, 34305,
    24128, 189762, 73043, 98913, 129387, 51294, 34353, 118434, 183209, 8051, 187680, 168405,
    114923, 120700, 120760, 17594, 34489, 156605, 162777, 193563, 209179, 18271, 134107, 72940,
    90702, 17865, 101685, 174242, 34555, 73024, 175020, 175038, 59638, 59988, 120831, 72897,
    60080, 44702, 84614, 113181, 1263, 168820, 96097, 59951, 72435, 38897, 42435, 213277, 19008,
    10862, 51726, 60886, 130258, 71175, 10904, 180881, 42604, 80847, 52034, 170228, 106556,
    134329, 163724, 46602, 136728, 98170, 227337, 107050, 155372, 35272, 176796, 217129, 66760,
    167770, 193666, 180942, 19608, 9002, 61328, 184834, 173727, 138014, 81180, 32199, 197973,
    2139, 32099, 9734, 23327, 173741, 125303, 42472, 107737, 65109, 51790, 151213, 185092, 102273,
    8598, 81540, 183301, 46252, 159630, 71294, 3483, 119388, 135962, 121720, 18476, 26414, 229696,
    119970, 119989, 115278, 1532, 218359, 69279, 218381, 73217, 127483, 86522, 34776, 109065,
    45475, 109582, 91356, 46056, 42218, 179508, 19858, 45546, 183232, 51617, 187923, 102734,
    61601, 232247, 206864, 61647, 188861, 11100, 3221, 84979, 11869, 81858, 189263, 109001, 3814,
    212497, 26769, 9517, 86758, 157351, 10290, 113878, 10356, 19419, 201919, 53091, 159829,
    117908, 187891, 122052, 218384, 126916, 130097, 211241, 194805, 119067, 10619, 134842, 64599,
    40607, 194265, 93061, 53477, 184925, 184943, 86385, 227405, 175566, 151877, 79964, 109099,
    114377, 9867, 220620, 134365, 20022, 70386, 53650, 129995, 9998, 9452, 134727, 11065, 61707,
    102782, 26163, 176272, 246364, 30064, 147785, 61748, 28254, 81253, 164791, 147946, 20220,
    72513, 3289, 200915, 29855, 35071, 234850, 127896, 39093, 145694, 52315, 40115, 43997, 197789,
    146941, 19440, 11532, 102564, 182454, 220804, 254780, 142244, 12027, 128852, 20405, 206892,
    100549, 87482, 122146, 12058, 10680, 82090, 190234, 39234, 18850, 93082, 35701, 134859, 32376,
    52391, 203447, 81557, 61567, 96498, 200099, 77972, 46825, 109594, 11025, 164957, 212480,
    65510, 81233, 25864, 35467, 26723, 41479, 108979, 9479, 134789, 183573, 68669, 173209, 18722,
    185052, 212423, 24477, 10748, 85767, 185074, 68675, 141145, 165209, 12593, 177089, 39366,
    165231, 163452, 207604, 179305, 88553, 27147, 248419, 160589, 254308, 178611, 4734, 12907,
    217627, 148198, 62352, 13031, 110102, 152553, 122617, 20744, 192790, 169657, 110181, 77658,
    215159, 165525, 221589, 257114, 13269, 88728, 13287, 246492, 110247, 202297, 218421, 260110,
    88779, 122779, 209380, 165578, 90439, 156395, 227621, 159512, 4948, 116408, 210295, 4999,
    169189, 202347, 156405, 156030, 246551, 204394, 251209, 243469, 119083, 185954, 96974, 249037,
    32775, 113999, 13767, 119716, 205842, 13787, 55748, 249505, 47897, 209427, 143330, 214304,
    107979, 217246, 47983, 239908, 153018]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [116669, 236020, 204498, 193387, 262292, 36830, 143442, 236058, 131413, 241475, 262316, 36857,
    196001, 234404, 193904, 67351, 197093, 36980, 143690, 262056, 197133, 211474, 116755, 211501,
    43010, 44083, 204560, 21269, 14170, 67433, 5516, 208006, 236089, 249073, 204681, 204694,
    108425, 253098, 216505, 135387, 139336, 209004, 236248, 144038, 208036, 257574, 186268,
    123207, 215877, 183436, 239655, 259206, 30451, 111085, 167571, 240608, 111090, 178773, 177530,
    48415, 5581, 80250, 14423, 48433, 212873, 14494, 249121, 62739, 162575, 67479, 186340, 48606,
    5766, 128241, 221238, 216556, 14528, 197177, 32995, 227312, 149542, 137181, 80360, 75480,
    131920, 104364, 231494, 117103, 219776, 236561, 242967, 228566, 193417, 262334, 231107,
    242983, 5776, 63004, 48869, 262339, 132153, 155589, 161484, 228623, 181706, 166157, 210887,
    153578, 246729, 6014, 232933, 6028, 223965, 101439, 41664, 94544, 208191, 49041, 219886,
    123693, 201207, 200763, 229064, 114974, 161615, 111527, 23786, 250117, 97218, 249204, 200519,
    191478, 256886, 181816, 182779, 189379, 153829, 233960, 241343, 199693, 246768, 225531,
    186646, 262355, 212388, 201612, 215461, 75917, 249217, 132771, 250658, 226942, 206948, 200785,
    200539, 219972, 124091, 219995, 257343, 40823, 6536, 212693, 226983, 132888, 247300, 223286,
    218554, 258436, 128453, 179646, 132900, 244778, 49310, 259265, 186798, 132951, 15557, 111712,
    249234, 167649, 15601, 57669, 65731, 258529, 95104, 255232, 245102, 155090, 206768, 253615,
    15745, 196510, 249307, 144830, 205929, 15825, 57781, 199831, 135633, 249314, 238947, 249330,
    77836, 241107, 83773, 221186, 231136, 144940, 239641, 187619, 140119, 220539, 77868, 37905,
    158259, 76376, 257920, 259873, 255814, 233839, 105469, 101917, 262370, 39647, 235804, 95574,
    168301, 178175, 235699, 239519, 249374, 112192, 262392, 249389, 182147, 58450, 149041]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [38, 167720, 16840, 33946, 33543, 118213, 44127, 22397, 39800, 6826, 101928, 187322, 50503,
    168885, 167125, 97495, 252, 38510, 169, 126795, 22691, 172721, 192214, 22436, 114164, 107142,
    189690, 59208, 23991, 101, 77950, 6956, 29386, 63992, 44468, 22358, 28882, 77904, 70690,
    168352, 158481, 68995, 33588, 7126, 79698, 167849, 31820, 565, 44145, 131, 7330, 72816, 31268,
    41110, 95876, 61270, 7439, 87601, 744, 18174, 67989, 455, 17279, 7165, 95963, 25433, 81376,
    145474, 24342, 69128, 60187, 24313, 170077, 188666, 60303, 76920, 28716, 198258, 68425, 45019,
    70876, 29986, 3766, 170585, 26267, 167396, 43474, 25376, 45259, 91721, 23195, 25449, 1554,
    99351, 184491, 175043, 125512, 163365, 61488, 175057, 24393, 98181, 45930, 163759, 180827,
    70885, 205557, 149398, 74244, 202023, 3242, 119757, 20196, 19369, 227267, 26808, 54504, 43983,
    98214, 159089, 183371, 173194, 7956, 41126, 24116, 86198, 41242, 97540, 59652, 50888, 137814,
    178342, 91687, 96225, 41359, 42073, 18416, 79618, 223876, 38912, 9010, 125430, 65201, 115299,
    87709, 204047, 125242, 147576, 71242, 160392, 25985, 162307, 198780, 2804, 61432, 23311,
    125495, 121842, 60451, 79790, 45393, 2998, 120992, 193485, 189941, 1748, 84841, 138374,
    146692, 98027, 121412, 89830, 179238, 92359, 145653, 51892, 61080, 79996, 80927, 155359,
    174498, 29804, 92601, 86636, 182403, 20071, 73836, 142300, 3054, 3736, 214413, 3117, 102786,
    101186, 178455, 174556, 174565, 89921, 138510, 33838, 19313, 47071, 99619, 234663, 3864,
    92877, 217379, 180129, 125754, 113925, 202169, 12669, 222702, 4683, 207660, 201375, 116478,
    261299, 131216, 229982, 93646, 199320, 113538, 36938, 5356, 43063, 204844, 232556, 262412,
    186464, 106221, 153653, 57030, 249740, 242564, 262418, 186994, 253826, 49947, 67884, 58380,
    187045]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [33535, 30865, 117520, 16978, 6812, 25022, 43415, 71033, 120537, 17419, 30858, 68776, 89666,
    217296, 135897, 22459, 79727, 7629, 175841, 18371, 673, 44579, 51429, 98999, 187383, 97973,
    158432, 31250, 25140, 6934, 30881, 41999, 50517, 59399, 78213, 189719, 189849, 25339, 107098,
    1688, 107223, 87791, 212323, 179371, 26137, 47401, 26661, 61137, 183161, 96589, 3163, 102827,
    52952, 145610]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [33535, 30865, 43415, 71033, 30858, 68776, 628, 195318, 50517, 59399, 673, 44579, 158432, 31250,
    25140, 6934, 79713, 7619, 7374, 227376, 235457, 120723, 98999, 65896, 170154, 97973, 107223,
    87791, 26661, 96589, 141821, 50879, 151592, 60842, 45311, 42461, 113357, 46547, 187424, 87793,
    179371, 129980, 47442, 183161, 54403, 114574, 109307, 54484, 52952, 190309, 28582, 145610,
    116638, 249066, 260245, 224238, 165851, 216576, 48712, 230711, 166313, 209788, 85460, 243146]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [25006, 28369, 33535, 16978, 68776, 22459, 31203, 89666, 51429, 135897, 6934, 31231, 59444,
    80711, 7242, 235457, 189849, 87791, 158432, 50517, 189719, 192264, 141821, 45156, 65340,
    227376, 115140, 98999, 45311, 87793, 26137, 54341, 47401, 26661, 84956, 183161, 96589, 3163,
    217454, 109307, 52952, 196967, 260245, 158086, 216576, 173337, 57268, 243146]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [25004, 59123, 30865, 117520, 30858, 135897, 43921, 217296, 187383, 22459, 25140, 42013, 326,
    18901, 44840, 120723, 25339, 96589, 31250, 59399, 78213, 38618, 50879, 91838, 125062, 7374,
    51078, 97973, 113357, 138142, 107223, 87791, 179371, 53628, 26137, 54403, 3163, 114519,
    102827, 93253, 190309, 145610, 173271, 116638, 232042, 230711, 230148, 85460]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23972, 50278, 39792, 6818, 33535, 30865, 16840, 33946, 65777, 167695, 68072, 107658, 189690,
    59208, 275, 25169, 189645, 44399, 25187, 40865, 76909, 59287, 208765, 223583, 77950, 6956,
    59444, 326, 68786, 352, 7289, 507, 17258, 29144, 44468, 22358, 50633, 203019, 79713, 7619,
    95862, 158481, 7330, 673, 68995, 40920, 72816, 44579, 157027, 115117, 7374, 227376, 167849,
    571, 71008, 7710, 78766, 170124, 95876, 61270, 244921, 17851, 164112, 137754, 8312, 43522,
    120658, 8000, 180198, 18143, 51455, 51192, 32013, 41037, 25140, 6934, 17279, 59340, 7165,
    167838, 91687, 42073, 159438, 72972, 24342, 69128, 81376, 81397, 145474, 7575, 235457, 120723,
    8364, 229278, 7748, 95974, 193599, 60765, 60431, 2932, 108544, 45389, 34994, 207398, 91838,
    65340, 176703, 43627, 216111, 162307, 2972, 45737, 142109, 45393, 52077, 45966, 120443, 43676,
    96336, 3426, 107326, 42281, 54142, 108156, 216320, 69262, 79882, 9032, 1496, 120378, 125240,
    151592, 60842, 160392, 134462, 184491, 155474, 69425, 61434, 24223, 151839, 176711, 100780,
    24393, 1748, 154684, 31727, 149341, 71261, 80869, 240302, 51600, 87791, 52209, 149398, 96589,
    159587, 74244, 92447, 79054, 147708, 66237, 218640, 10446, 198761, 250926, 82469, 156636,
    164878, 60665, 180921, 90130, 122096, 195367, 73456, 226450, 68203, 10688, 138300, 40807,
    165079, 103006, 1795, 61297, 125200, 223826, 60405, 185283, 18536, 125512, 188327, 137562,
    38769, 45930, 66413, 187424, 129913, 134718, 19994, 115535, 47442, 190191, 212411, 157452,
    194232, 11261, 19313, 11264, 170583, 109307, 234663, 43693, 117895, 66198, 214437, 155890,
    217379, 26261, 190309, 103044, 173173, 88143, 113925, 226423, 112530, 198918, 109468, 194792,
    53233, 35629, 88280, 32348, 163126, 41570, 66627, 10799, 125888, 202169, 148142, 202176,
    209661, 4654, 233260, 4683, 217570, 20623, 20657, 222725, 250519, 210226, 62427, 219542,
    207767, 233295, 231433, 13461, 221600, 110308, 110353, 176422, 249021, 216766, 116638, 190933,
    249066, 186022, 186047, 262434, 48060, 114784, 171417, 157931, 256273, 186100, 196070, 56213,
    211450, 262459, 155547, 123077, 56441, 214537, 176336, 37223, 111065, 223094, 245991, 262465,
    230501, 97081, 171742, 180414, 191210, 139425, 117069, 254398, 97726, 123623, 131810, 216872,
    216576, 191275, 227040, 186388, 48712, 68912, 113117, 14734, 14811, 198146, 14822, 257283,
    117145, 75567, 153528, 248339, 222247, 15044, 37476, 229353, 115081, 107893, 208324, 139595,
    243607, 250307, 72248, 184012, 172060, 75932, 214367, 33139, 227082, 216016, 228693, 37756,
    119655, 15499, 21691, 154155, 230229, 37842, 262490, 101552, 85460, 186994, 161917, 218190,
    235236, 58380, 243146, 169315]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [38, 167720, 167125, 97495, 252, 192214, 38510, 22436, 28882, 77904, 169, 126795, 158432, 31250,
    23991, 101, 33588, 7126, 65004, 40862, 50517, 59399, 33543, 118213, 70690, 168352, 183710,
    179852, 31268, 41110, 65896, 170154, 31231, 42013, 141821, 50879, 107223, 98288, 88061,
    221375, 115378, 26661, 117871, 210109, 7956, 41126, 50966, 173972, 68425, 45019, 41007, 45229,
    98999, 97973, 1554, 1921, 45311, 2804, 121842, 210723, 61488, 113357, 2998, 120992, 180827,
    70885, 61080, 87793, 29804, 86636, 182403, 205557, 32296, 3736, 54403, 102786, 101186, 89921,
    202023, 11226, 3242, 96720, 19369, 227267, 54504, 85038, 159089, 183371, 233375, 202390,
    47995, 75162, 75449, 139560, 118145, 104488]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [38, 167720, 22231, 63765, 50380, 25166, 63792, 39810, 59491, 127105, 17473, 34287, 44287,
    31245, 44356, 17318, 189758, 119676, 6923, 178297, 167211, 17065, 70690, 43921, 31203, 168352,
    31231, 42013, 60042, 107672, 43819, 189833, 122272, 66802, 38561, 50947, 45243, 170077, 60303,
    65049, 60110, 98999, 248492, 97973, 170219, 138025, 25799, 84562, 32224, 35029, 192515, 82254,
    224419, 84934, 46897, 100484, 211281, 54428, 81905, 99614, 3296, 101235, 195580, 195182,
    116494, 262155, 157944, 188618, 246053, 202592]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [38, 63792, 167125, 22644, 33543, 126795, 158432, 50380, 25166, 38510, 22436, 28882, 252, 22425,
    17045, 114164, 192214, 178297, 43921, 7126, 50517, 101, 44287, 70970, 17473, 189758, 201680,
    34287, 44356, 164012, 183702, 119676, 929, 804, 167211, 17095, 63885, 196, 168352, 59322,
    167813, 41110, 1097, 45243, 179844, 197538, 118726, 17311, 31231, 96225, 155117, 248492, 1554,
    1921, 170217, 2804, 34751, 54428, 169072, 31203, 59983, 173972, 45019, 34531, 136260, 45229,
    65049, 7251, 79618, 31561, 46406, 1575, 65417, 115225, 61488, 60451, 99468, 2998, 219158,
    147715, 66802, 138561, 121355, 78039, 25799, 119218, 61082, 60546, 60572, 192515, 205557,
    32296, 224419, 115378, 84956, 35745, 101186, 100484, 11226, 201748, 96720, 19369, 196967,
    54505, 183371, 81267, 211296, 81094, 73741, 11791, 157654, 119253, 103604, 116494, 262155,
    188432, 216442, 158086, 5393, 155562, 137159, 111106, 256048, 188993, 27473, 139560, 246053,
    254427, 163885, 226964, 161722, 72323, 37990]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [167720, 39810, 97495, 50406, 118213, 169, 31250, 50380, 25166, 252, 192214, 77904, 38510,
    86155, 25367, 107142, 22436, 6923, 31203, 33588, 59399, 23991, 31245, 207336, 17473, 140258,
    119676, 34287, 41054, 17318, 189758, 179844, 216259, 175814, 17065, 38553, 43398, 38543,
    70690, 17128, 31268, 64983, 28619, 65049, 183702, 50716, 201748, 97629, 42013, 41359, 7919,
    60110, 66733, 210723, 61488, 2998, 138027, 82254, 54174, 43921, 118285, 50966, 68425, 41007,
    918, 112337, 45243, 22861, 18416, 69163, 25985, 1554, 19003, 200094, 2804, 24593, 45348,
    46451, 122272, 154661, 2196, 127835, 19209, 121381, 35029, 138142, 98288, 26115, 29804, 32296,
    84934, 3736, 61680, 213180, 46897, 84974, 202023, 211281, 11226, 3243, 93253, 19369, 118726,
    85038, 183371, 201789, 11550, 99496, 54179, 234113, 259771, 118020, 135146, 262155, 27333,
    192863, 75162, 237859, 216486, 69960, 183137, 131826, 226776, 246053, 202592, 209747, 230148,
    144565, 253252, 37680, 41778, 189427, 158248]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38, 167720, 33535, 16840, 118213, 33543, 25006, 68776, 39800, 168885, 164012, 59208, 50503,
    38510, 167125, 22691, 22436, 50380, 50517, 6956, 189690, 44287, 7126, 31231, 192214, 252, 101,
    23991, 65004, 77950, 6934, 25140, 352, 275, 41110, 228, 158481, 68995, 18174, 114164, 44579,
    28882, 167813, 59444, 44468, 72816, 107142, 139, 168352, 167849, 158432, 628, 7439, 227376,
    87609, 60123, 29386, 31203, 17279, 167838, 25433, 115140, 95876, 24313, 184653, 178342,
    170154, 24342, 61270, 137829, 248493, 929, 92205, 18894, 170077, 1317, 188666, 7251, 235457,
    98999, 159587, 59983, 41126, 34531, 141821, 78801, 7650, 65340, 96225, 42073, 45311, 162307,
    70876, 108544, 61488, 45389, 134248, 45966, 80869, 102296, 61063, 61080, 205557, 221375,
    149398, 115378, 26661, 47442, 84956, 183165, 86733, 2384, 11226, 203471, 92857, 196967, 54504,
    43983, 167396, 98214, 29007, 183371, 108114, 173194, 130082, 63885, 107672, 192264, 25376,
    45019, 45229, 91801, 59652, 25449, 18001, 79618, 223876, 79882, 9010, 31561, 137988, 227411,
    60405, 198780, 159008, 190056, 61434, 23311, 24223, 125512, 151839, 175930, 28130, 176711,
    2972, 60451, 193485, 1750, 31727, 188687, 219158, 45930, 121355, 84841, 179152, 9249, 188816,
    98027, 127590, 70885, 25799, 51892, 134718, 60572, 20071, 73836, 47416, 32296, 3070, 35745,
    61137, 183269, 10023, 89921, 114574, 82333, 28232, 105916, 213055, 19313, 19332, 201748,
    120443, 96720, 109307, 234663, 35539, 19369, 227267, 92877, 34891, 125356, 64525, 125773,
    91022, 113925, 28582, 4654, 4683, 244557, 247825, 110092, 116478, 178691, 188432, 260245,
    229982, 195962, 158086, 155545, 204844, 216576, 201197, 14734, 258203, 139560, 94358, 104488,
    80561, 174856, 14988, 5969, 238438, 209788, 115081, 57038, 242564, 262418, 206672, 159706,
    252935, 161917, 256101, 235236, 58380, 243146, 187045]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22397, 28369, 187322, 172721, 25022, 101928, 141089, 22459, 167, 22358, 38481, 89666, 63992,
    72647, 17545, 45156, 44127, 70690, 67989, 7165, 72661, 18898, 84359, 198258, 180827, 189719,
    17724, 91721, 97540, 7242, 45273, 145474, 189849, 78039, 68875, 74244, 26267, 1097, 41242,
    45259, 44922, 51429, 119849, 87709, 182364, 160392, 92231, 45883, 71444, 24645, 213244, 92359,
    19934, 79996, 137629, 47401, 3054, 3736, 46879, 61713, 3117, 200195, 211286, 11261, 2530,
    71307, 185682, 217570, 43063, 163559, 173337, 238643, 253677]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [33946, 23972, 63792, 170016, 172721, 25022, 167, 25169, 17016, 70565, 89666, 22358, 95862, 673,
    197496, 167211, 40865, 7710, 51192, 7165, 72647, 45156, 40920, 43921, 59340, 197538, 180198,
    51429, 194767, 24077, 38601, 18898, 1097, 8364, 121016, 74244, 26261, 22644, 180765, 91687,
    7374, 120723, 61297, 159779, 112356, 149341, 66802, 78039, 51600, 66413, 119218, 192515,
    137629, 194232, 54428, 149435, 26278, 190309, 173173, 217570, 110353, 216766, 131281, 162524,
    163559, 191275, 27473, 252128, 104687, 132485, 239554, 169315]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [23972, 95795, 63792, 170016, 101928, 25022, 167211, 167, 50401, 17419, 63992, 72661, 44127,
    89666, 40865, 45156, 51053, 72647, 108789, 197496, 8390, 59340, 24077, 18898, 34347, 84359,
    197538, 180765, 189719, 38601, 43493, 101644, 81587, 119218, 3103, 194232, 68875, 87911, 1097,
    41242, 119849, 61297, 121868, 66802, 78039, 213244, 84854, 84565, 66413, 152131, 19934,
    167953, 192515, 137629, 3054, 61713, 170681, 200195, 138510, 150074, 211286, 54428, 134772,
    71571, 2530, 20565, 207660, 231395, 110353, 93703, 162524, 163559, 191275, 6054, 104687,
    199868, 233883, 16450]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [30865, 33946, 22397, 6826, 23972, 169, 170016, 172721, 17016, 22358, 44127, 565, 7165, 7710,
    70690, 25169, 33588, 59340, 7330, 24116, 91721, 45273, 7374, 8364, 78039, 180827, 51600,
    96589, 74244, 202023, 63992, 40865, 18898, 45259, 91687, 145474, 120723, 61297, 29986, 163755,
    34994, 92359, 66413, 182403, 137629, 3736, 194232, 47071, 26267, 190309, 173173, 159089,
    202169, 217570, 207660, 216766, 116638, 131216, 47995, 157931, 43063, 252128, 85460, 37990]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38, 167720, 30865, 33946, 33543, 118213, 25004, 30858, 6826, 50503, 41054, 189690, 168885, 252,
    97495, 172721, 192214, 25166, 59399, 77950, 59208, 31245, 33588, 42013, 22436, 38510, 23991,
    101, 25140, 40862, 6956, 6934, 68786, 25169, 31268, 28902, 68995, 158481, 744, 107142, 673,
    77904, 326, 64983, 22358, 7330, 114164, 44153, 70690, 565, 31250, 195318, 7374, 7431, 87601,
    44805, 43921, 63992, 59340, 7165, 95963, 51078, 61270, 60187, 17743, 97540, 65896, 69128,
    95876, 65175, 60111, 216259, 113615, 18204, 24151, 60303, 76920, 22861, 120723, 97973, 52209,
    7956, 118285, 7635, 50879, 112337, 91838, 34336, 91687, 41359, 60429, 1554, 175290, 176711,
    2972, 45393, 113357, 29986, 34994, 18602, 173049, 138142, 187424, 107223, 98288, 179375,
    46162, 78095, 32296, 3736, 210109, 74244, 202023, 3242, 119757, 93253, 20196, 3766, 182333,
    67008, 19369, 26808, 115600, 122013, 90091, 38543, 60042, 68425, 43474, 38618, 41007, 45195,
    45259, 137814, 141215, 18416, 38912, 9032, 125430, 69163, 51681, 119862, 25985, 69425, 61432,
    23311, 125512, 45348, 19117, 188327, 79790, 66354, 193485, 1748, 60998, 149341, 138064,
    121304, 45930, 71261, 45966, 80869, 19209, 84841, 73234, 32211, 32032, 98027, 92292, 180827,
    179238, 35029, 46748, 212323, 26115, 69289, 179461, 182403, 138160, 129980, 77322, 11007,
    146685, 157452, 84974, 174565, 138510, 69578, 11226, 47069, 174062, 11289, 121981, 26220,
    9503, 234663, 54484, 42281, 118726, 217110, 217379, 190309, 85038, 159089, 183371, 113925,
    229281, 125888, 202169, 12703, 114675, 151614, 222499, 108270, 81085, 119610, 202390, 143347,
    116638, 131230, 48060, 239321, 75162, 190996, 199320, 36938, 207870, 5356, 224238, 242740,
    155545, 131826, 230711, 262412, 199496, 186464, 182717, 230148, 115083, 105176, 262490, 85460,
    186994, 49947, 259897, 89339, 169315]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [44127, 59123, 101928, 22691, 6812, 187322, 137407, 135897, 126789, 44468, 44179, 217296, 29386,
    7093, 72859, 125062, 22397, 168352, 17279, 455, 33639, 80704, 69029, 28716, 70885, 78213,
    38606, 44840, 23195, 178342, 17751, 81376, 25339, 121381, 52617, 149398, 170585, 28619,
    173992, 25449, 50888, 775, 187383, 102686, 204047, 125242, 178409, 121878, 45861, 45991,
    34814, 145653, 61080, 79996, 80927, 26099, 141405, 196941, 115535, 224420, 3054, 183292,
    102827, 114559, 28976, 93289, 185584, 202176, 173271, 153653, 211813, 95293, 16131]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [16840, 50278, 39810, 16994, 22691, 6812, 126789, 275, 442, 184555, 217296, 44468, 24550, 40920,
    44579, 17065, 25187, 71008, 180198, 17279, 7093, 125062, 95862, 31203, 167838, 50716, 187383,
    51192, 2093, 187743, 80704, 17723, 28619, 229278, 2058, 149398, 170583, 50406, 41231, 42073,
    227376, 235457, 1795, 45654, 151839, 122272, 155825, 121381, 240302, 19994, 82254, 61680,
    190191, 46897, 114559, 109307, 19348, 117895, 194777, 202176, 262510, 192863, 190933, 257159,
    207965, 239680, 227040, 230083, 75567, 234846, 211813, 161917]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33535, 16840, 44127, 39800, 50278, 126795, 16994, 22691, 442, 44468, 22397, 167849, 17279,
    71008, 168352, 275, 167838, 7126, 72816, 86198, 23195, 17751, 227376, 229278, 121381, 240302,
    70885, 87791, 205557, 149398, 29386, 25187, 80704, 25449, 42073, 81376, 235457, 1795, 70876,
    163365, 108544, 145653, 61080, 19994, 190191, 89921, 114559, 170585, 109307, 227267, 117895,
    92877, 222702, 202176, 4683, 262510, 204834, 216576, 227040, 75449, 117145, 153653, 158248,
    243146]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [50278, 63825, 39810, 16992, 187322, 6812, 17065, 126789, 120537, 22643, 29386, 33639, 22397,
    217296, 25187, 125062, 65987, 7093, 24552, 119015, 167268, 167838, 187743, 80704, 7657, 69029,
    50716, 78213, 41231, 17723, 59831, 112478, 201889, 115501, 19994, 52617, 61680, 209589, 28619,
    50888, 775, 1795, 122272, 24638, 182260, 34814, 121381, 32231, 79996, 26099, 196941, 119899,
    98312, 73836, 81830, 82254, 224420, 183292, 190191, 79809, 46897, 26675, 114559, 28976,
    197585, 177077, 222702, 55105, 114744, 190933, 207965, 239045, 75567, 234846, 211813, 196494,
    160197, 58144]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22231, 63765, 16816, 169390, 44116, 63792, 39810, 22390, 16840, 33946, 114160, 22493, 44145,
    107138, 95839, 131, 22569, 44179, 38481, 59491, 163988, 145446, 127105, 68786, 22807, 24077,
    187743, 352, 43429, 120503, 68377, 167211, 97629, 17311, 17065, 59170, 27948, 136260, 918,
    81456, 60306, 64069, 25879, 164016, 1074, 120851, 17617, 45243, 91838, 65340, 65049, 96128,
    112322, 162747, 17465, 126859, 120553, 119814, 201864, 17473, 189758, 119676, 34287, 119834,
    596, 141076, 124902, 179188, 34154, 28957, 51251, 108829, 50991, 207085, 64303, 38618, 192264,
    45059, 25201, 68317, 120579, 34489, 38654, 222620, 209179, 188640, 125106, 98144, 90706,
    22955, 1337, 156605, 18271, 44678, 194708, 17943, 89721, 963, 2673, 43819, 189833, 31875,
    173693, 31506, 80736, 51423, 60110, 248492, 64333, 24172, 26396, 80796, 227337, 45284, 218674,
    28757, 190041, 2885, 35303, 99408, 112870, 217131, 19150, 99483, 79803, 60259, 164209, 34957,
    164403, 34624, 34641, 138006, 113329, 151831, 225682, 42472, 47311, 149333, 51811, 60796,
    163694, 86412, 167886, 64217, 228183, 51577, 175771, 184759, 8933, 31065, 93002, 109165,
    256345, 121584, 99751, 54292, 4099, 176910, 93447, 86522, 34776, 81533, 69471, 99563, 101660,
    115515, 25828, 194745, 243798, 224441, 184286, 3081, 136651, 3766, 66959, 109305, 174069,
    109344, 159626, 46258, 162352, 157351, 158933, 107821, 167396, 190311, 69342, 11435, 2496,
    119384, 52327, 159829, 192450, 82487, 87446, 234494, 210815, 35629, 24477, 108169, 10728,
    77424, 66627, 122225, 68675, 173764, 173782, 92396, 151160, 192515, 176858, 29255, 106754,
    233067, 46162, 98312, 9998, 47416, 53722, 97646, 46897, 107957, 92680, 80048, 246364, 69578,
    150074, 2384, 2409, 182332, 35509, 164810, 67008, 99061, 29006, 24727, 85079, 108114, 164840,
    244593, 41317, 65534, 221422, 90796, 53283, 60683, 198843, 71681, 122192, 38688, 203195,
    208837, 127469, 125394, 9589, 9433, 54350, 52641, 114524, 151035, 141347, 170583, 3296, 69591,
    53905, 69614, 53935, 26261, 195182, 118745, 175709, 11468, 82035, 54174, 60665, 169072,
    165079, 134887, 74396, 71755, 134912, 259162, 236417, 205808, 262512, 157566, 249423, 245113,
    241445, 231238, 148026, 248265, 256773, 82814, 138708, 135022, 250479, 243403, 210930, 85784,
    70489, 146464, 262535, 142587, 214925, 249431, 169576, 169142, 207606, 235934, 83023, 130793,
    229749, 4783, 249469, 103556, 142858, 163628, 148196, 171158, 251021, 235951, 36408, 244137,
    203887, 199174, 262551, 128127, 13227, 148258, 184209, 130975, 122756, 248854, 249495, 230465,
    195860, 122797, 103696, 254981, 180595, 139001, 122845, 74986, 113529, 222480, 116494, 110393,
    152904, 222497, 55771, 55839, 220485, 36786, 139237, 242287, 143452, 250556, 108336, 160896,
    113539, 48269, 186217, 157124, 108383, 104017, 262459, 224607, 197872, 5453, 159684, 224092,
    158134, 256193, 21308, 67433, 37082, 204680, 203107, 56441, 143992, 249563, 238690, 262569,
    144081, 80250, 204789, 247394, 240633, 5711, 256048, 123484, 48606, 128241, 81021, 262579,
    123499, 123547, 62813, 148471, 68752, 249166, 131934, 48797, 147175, 67534, 177783, 94420,
    94455, 202592, 48936, 104501, 5971, 101443, 229353, 211773, 111471, 111484, 135526, 248888,
    200763, 250003, 226868, 15198, 132526, 132558, 249726, 249741, 193983, 37653, 99178, 6429,
    132679, 233960, 248928, 41778, 239805, 262355, 201612, 244091, 182793, 119118, 219961, 249793,
    139727, 139729, 219994, 191610, 15499, 6565]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [154128, 243075, 21723, 214159, 79561, 191891, 259939, 259455, 21841, 208599, 191981, 238401,
    249841, 124436, 58611, 166975, 133752, 205464, 63660, 105639, 141068, 172564, 228818, 201552,
    211125, 38267, 89517, 149158, 58874, 187262, 89546, 167069, 133998, 192165, 84256, 198514,
    16710, 222121, 222599]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [38, 167720, 23972, 50278, 39792, 6818, 33535, 30865, 176246, 420, 50380, 25166, 150, 43921,
    31203, 28500, 59340, 167838, 70667, 7017, 59306, 17112, 77950, 6956, 44356, 17318, 63858,
    146640, 610, 7552, 7374, 227376, 29223, 7973, 7330, 72816, 68845, 1007, 167849, 571, 96105,
    59943, 17279, 7165, 108802, 26368, 170077, 60303, 673, 44579, 108584, 192230, 164374, 164388,
    193599, 60765, 180198, 51192, 98773, 136635, 96797, 115633, 101685, 34555, 79882, 129553,
    248243, 9032, 170252, 1454, 66718, 174620, 46719, 87770, 96452, 101073, 129920, 119899, 86649,
    68395, 129979, 170681, 134562, 11849, 112507, 114569, 29720, 118531, 149441, 54026, 18536,
    2000, 172864, 114459, 137562, 9202, 172914, 129449, 84845, 98031, 9354, 61570, 52209, 152024,
    35360, 159587, 11289, 72513, 89984, 53846, 182426, 19348, 43685, 117895, 34891, 52292, 234530,
    40115, 26278, 178468, 173173, 88135, 170805, 229844, 260656, 170939, 242014, 262602, 12595,
    248417, 20876, 262155, 152927, 108320, 56261, 29318, 144226, 240162, 246053, 194449, 249671,
    229252, 85460, 186994, 58380, 243146]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [135862, 28164, 6968, 70308, 30912, 70594, 183, 40501, 43398, 196, 79713, 7619, 140258, 201680,
    235457, 120723, 25140, 6934, 44468, 22358, 193212, 59358, 162777, 193563, 51294, 187680,
    239195, 39881, 18092, 59810, 50416, 168386, 38561, 50947, 1097, 28617, 184586, 70330, 91640,
    45032, 120760, 17594, 84614, 168820, 34353, 8051, 86399, 227405, 61601, 149398, 84979, 74244,
    109005, 19423, 59638, 59988, 113181, 1263, 34305, 73043, 173727, 45319, 114354, 173741,
    174649, 175584, 19797, 39012, 167942, 23383, 129913, 220620, 78057, 134388, 232247, 137629,
    102782, 212411, 33819, 3221, 86710, 114559, 81905, 46252, 234663, 101235, 71294, 113925,
    202169, 12703, 194314, 179305, 4683, 244557, 162408, 12907, 14074, 49012, 257920, 249979,
    63557, 249374]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [31753, 167119, 23953, 127364, 126870, 50329, 6907, 44266, 28392, 140258, 201680, 184173,
    124895, 17241, 64027, 120795, 24329, 24533, 33687, 19030, 45319, 61445, 45796, 115239, 174649,
    114409, 179755, 50416, 168386, 120403, 164545, 232247, 137629, 3221, 114559, 20883, 183949]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [67959, 95799, 22435, 135862, 70594, 97839, 179035, 17241, 124845, 196, 31771, 25140, 7629,
    201680, 28430, 68072, 18043, 164089, 235457, 29584, 6907, 184173, 124976, 187680, 6934, 91640,
    39881, 28667, 65064, 59810, 164229, 188753, 41472, 50416, 59983, 38561, 24501, 42377, 120795,
    17594, 168820, 197538, 34353, 87757, 86399, 127739, 115239, 134718, 61601, 129995, 99587,
    109005, 113925, 168386, 70636, 173972, 1099, 184586, 7798, 24329, 1263, 34033, 189212, 41385,
    227405, 157224, 52435, 173727, 174649, 175584, 129913, 200940, 134388, 102782, 33819, 3221,
    168067, 101235, 145760, 194314, 244618, 4683, 244557, 162408, 20883, 171359, 171421, 117212,
    257920, 249979, 126611]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [27925, 63829, 192209, 28164, 30912, 124845, 59257, 64027, 97839, 43398, 121, 6934, 79713,
    140258, 102060, 107658, 42377, 164103, 120723, 23022, 50329, 124895, 86242, 51294, 25140,
    70330, 239195, 28667, 18092, 167862, 164229, 189199, 134786, 168386, 50947, 118285, 95991,
    18043, 120760, 24329, 84614, 50716, 8051, 189231, 155449, 227405, 61445, 157452, 84979,
    147785, 234663, 195553, 19423, 50416, 78734, 50966, 28617, 45032, 164260, 120795, 113181,
    155715, 8667, 117726, 86399, 213162, 45319, 114354, 174305, 173741, 220620, 78057, 232247,
    197822, 212411, 86710, 81905, 101729, 207470, 202169, 12703, 194314, 162408, 68232, 171342,
    14815, 183949, 171869, 256317, 63557, 249374]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [31753, 6811, 25017, 23972, 50278, 27925, 67959, 39792, 6818, 127364, 126870, 102060, 28430,
    167119, 23953, 6847, 97485, 70667, 7017, 76909, 59283, 44266, 28392, 237573, 39851, 50416,
    168384, 68845, 1007, 7330, 72816, 225268, 72694, 50966, 173972, 50367, 196877, 42377, 18043,
    19030, 45796, 124845, 97839, 66718, 66733, 2157, 34749, 174620, 102399, 80687, 44253, 108806,
    26372, 24533, 33687, 46424, 107211, 179801, 120403, 183675, 99017, 46506, 164545, 7798,
    164260, 119802, 60224, 773, 24135, 113047, 194722, 91748, 189765, 119851, 184677, 126841,
    97883, 87770, 223588, 98282, 96452, 71623, 130126, 40169, 170640, 22540, 7106, 108584, 192228,
    162307, 45393, 73234, 188816, 179375, 140469, 82184, 129979, 137629, 183165, 114559, 114569,
    11178, 52263, 146978, 81961, 66112, 44007, 82449, 182454, 39214, 18712, 170558, 102584,
    115777, 54545, 47616, 10680, 67087, 192646, 107398, 11760, 74191, 69391, 20876, 181464, 48093,
    212546, 210339, 29314, 5497, 199392, 120271, 177610, 249183, 240162, 229248, 200843, 209804,
    94765, 104925, 196386, 202890, 203629, 98104, 159423]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [38, 167720, 50380, 25166, 29223, 7973, 184173, 167849, 124895, 571, 101685, 34555, 19008,
    52034, 46756, 117766, 72513, 40115, 20883, 183949]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [70295, 72361, 16927, 301, 78546, 29568, 120516, 28554, 184173, 167849, 124895, 571, 17241,
    64027, 50525, 59407, 127343, 33601, 100378, 91592, 170102, 108846, 65028, 42352, 10871,
    100837, 42248, 227433, 51833, 60490, 80936, 100426, 125811, 54525, 121556, 11609, 147838,
    86794, 53379, 127965, 10800, 47239, 182604, 253425, 191133, 116887, 131803, 178830, 253363,
    94889, 27637, 191647, 150443, 255913]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [70295, 95799, 33535, 50380, 25166, 301, 29223, 201680, 120516, 167849, 91592, 167905, 100837,
    8634, 115767, 78546, 107658, 100147, 184173, 44776, 42248, 84845, 227435, 98031, 60488, 52550,
    165056, 54525, 20405, 147838, 127936, 86794, 53379, 127965, 61251, 182604, 253363, 114076]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [72361, 63829, 30865, 50380, 25166, 16927, 7973, 140258, 28554, 100378, 571, 10871, 35315,
    141892, 19545, 29568, 68072, 65313, 124895, 8090, 42250, 84845, 51833, 98031, 60490, 183784,
    125811, 54525, 121556, 54158, 93357, 53379, 29742, 10800, 134859, 253425, 239378, 178830]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [31755, 38, 23953, 33535, 50278, 39792, 28430, 95799, 67959, 121, 6907, 127364, 31771, 70667,
    402, 43921, 59283, 25166, 168384, 28392, 102091, 50416, 17241, 16994, 72816, 201680, 164089,
    184173, 7374, 39851, 50380, 172740, 196877, 22435, 107658, 167849, 124845, 34081, 44253,
    68845, 173972, 42377, 18043, 149926, 673, 108584, 60224, 146640, 170077, 1317, 24135, 184677,
    44776, 164545, 17316, 97839, 108802, 61285, 44859, 854, 119851, 68140, 97883, 35267, 174620,
    45796, 99017, 175584, 219158, 127965, 61251, 70636, 1099, 29223, 100147, 91640, 17594, 24329,
    175272, 73024, 120700, 113372, 45710, 99468, 34751, 46701, 46719, 223588, 96452, 190173,
    96797, 40115, 40169, 107398, 148011, 176760, 24501, 184586, 164260, 120795, 1263, 187382,
    34555, 51192, 192228, 167905, 179801, 2111, 45393, 183675, 60488, 24668, 46756, 134718, 98773,
    114408, 69532, 20122, 129979, 137629, 102782, 179755, 114569, 2378, 35801, 134591, 41472,
    109001, 118531, 109375, 168067, 66112, 101235, 234530, 127936, 19564, 35228, 185266, 74191,
    102653, 141145, 69391, 249021, 20883, 262155, 171359, 194955, 171421, 113757, 237256, 254181,
    120271, 144234, 249183, 253363, 217942, 240162, 194557, 229248, 200843, 144726, 15514, 106317,
    85460, 126611, 68561, 98104, 133963, 135808, 50153]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [23972, 6818, 167185, 59188, 168352, 28500, 150, 420, 7973, 507, 197538, 188753, 173727, 184898,
    31203, 38510, 24533, 7330, 187680, 66718, 29712, 103006, 50367, 7165, 59983, 60303, 180198,
    101685, 8277, 42354, 96105, 8116, 114459, 167942, 98031, 87770, 129913, 61601, 136635, 99587,
    72513, 88102, 72540, 53004, 115633, 29742, 67087, 211296, 128830, 113953, 20876, 162608,
    223564]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [97485, 126870, 70295, 25017, 6811, 167119, 23972, 167185, 6847, 22335, 6818, 7017, 50966, 7330,
    1007, 33687, 91748, 66718, 46506, 50367, 80687, 339, 24533, 189765, 52550, 11178, 187852,
    52263, 195558, 53379, 67087, 256951, 196386]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [70295, 126870, 6811, 23972, 22335, 167185, 168352, 6847, 163977, 28500, 80687, 212449, 50966,
    184898, 197538, 66718, 31203, 38510, 59983, 18898, 45204, 24533, 8277, 34422, 119566, 187852,
    52263, 88102, 53379, 141288, 103006, 120236, 159327, 203286, 256951, 166116, 95460]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [167720, 167119, 126870, 97485, 6847, 23972, 6811, 28500, 420, 6818, 7017, 50966, 7330, 91748,
    1007, 7973, 24533, 189765, 31203, 50871, 33687, 180198, 101685, 66718, 120403, 136635, 72513,
    20876, 183949, 111365]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [31753, 167720, 167119, 30865, 23972, 6818, 102060, 63829, 27925, 31771, 50329, 126870, 121,
    7017, 163660, 31203, 76909, 50380, 50416, 44266, 59237, 168386, 64027, 170016, 7330, 140258,
    164103, 124895, 227376, 237573, 25166, 68346, 50367, 192209, 68072, 571, 97839, 100739, 80687,
    50966, 1007, 42377, 18043, 129332, 44579, 194722, 192228, 63858, 24151, 60303, 113047, 189765,
    8090, 120403, 124845, 44358, 26368, 27975, 120809, 773, 28696, 8046, 126841, 66718, 19030,
    107211, 45348, 114354, 167761, 125811, 93357, 78734, 28617, 70330, 65313, 7973, 120795,
    120760, 986, 118434, 174242, 200094, 66733, 101998, 156764, 52527, 87770, 98282, 101073,
    134591, 72513, 115647, 71623, 102584, 86774, 86597, 95991, 7798, 45032, 24329, 113181, 108584,
    180198, 101685, 51428, 162307, 179801, 35315, 183675, 196925, 42250, 60526, 220620, 114409,
    23483, 190173, 66872, 129979, 117766, 157452, 136635, 96622, 179754, 114559, 114569, 137432,
    81905, 146978, 89984, 134786, 149441, 19419, 101729, 43757, 54158, 18690, 214754, 127724,
    243715, 115777, 212423, 54545, 20876, 100568, 116499, 108328, 253425, 48093, 29314, 5497,
    232020, 234552, 104111, 14815, 246053, 248339, 183949, 171869, 132313, 41695, 43242, 238487,
    104925, 243146, 256317, 218243, 202890, 230345, 58674, 187147]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [50278, 39792, 40287, 95814, 70690, 150, 28500, 176246, 29223, 7289, 50716, 189199, 115196,
    173741, 43921, 252, 33687, 72816, 51294, 174620, 54018, 122096, 196877, 17279, 118285, 170077,
    44795, 108844, 34555, 51192, 59943, 69142, 129449, 84845, 39012, 96452, 98773, 212411, 84979,
    99582, 96797, 195553, 192612, 40115, 130238, 11536, 82449, 165056, 35136, 260815, 240162,
    226914, 76622]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [6847, 127364, 72361, 6811, 25017, 23953, 50278, 40287, 44141, 97485, 39792, 70667, 173972,
    72816, 68845, 24533, 119802, 46424, 174620, 44253, 196877, 97889, 33687, 24135, 183784,
    129966, 140469, 82184, 99588, 82449, 54525, 239897, 199392]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [38, 23953, 127364, 6847, 97485, 50278, 25017, 150, 176246, 39792, 70667, 173972, 72816, 119802,
    68845, 29223, 33687, 24135, 43921, 141813, 24533, 34555, 51192, 174620, 164545, 98773, 40115,
    20883, 175623, 240162]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [72361, 127364, 25017, 50278, 44141, 40287, 70690, 97485, 31191, 150, 44253, 59471, 173972,
    115196, 50716, 174620, 43921, 252, 80704, 118285, 60054, 33687, 44795, 151684, 129966, 140469,
    102764, 192612, 54525, 122096, 10550, 239897, 165626, 132014, 129149, 156100, 83978]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [38, 39800, 23972, 33535, 95795, 63792, 28882, 22571, 114160, 50380, 44287, 25166, 38510,
    170016, 59306, 135862, 196, 22644, 31203, 168352, 78309, 196877, 31231, 275, 146640, 43921,
    50416, 59444, 40865, 41049, 68072, 107658, 352, 59340, 24077, 198723, 72710, 91640, 60765,
    65340, 203019, 223583, 70970, 95862, 158481, 507, 193599, 40920, 167793, 673, 201680, 107180,
    40945, 184173, 167849, 197496, 184653, 178342, 59810, 8422, 72428, 51251, 64098, 44776, 59759,
    7619, 184586, 235457, 17865, 118242, 42354, 149246, 8116, 34422, 192264, 164260, 170077,
    78801, 60080, 187680, 119849, 170186, 87650, 59943, 207010, 1263, 137829, 137814, 66153,
    173972, 86198, 72897, 180198, 201285, 184707, 59983, 107672, 68845, 38601, 44965, 38561,
    180765, 1795, 61297, 204029, 42472, 66802, 195491, 121355, 208795, 135954, 121712, 31561,
    125200, 1532, 173727, 66718, 172864, 138330, 19150, 137562, 92166, 175584, 138561, 32032,
    84854, 60526, 52527, 174469, 23100, 61570, 101130, 129979, 137629, 47416, 33819, 107957,
    35801, 150074, 54428, 54026, 194119, 142218, 61937, 53420, 80811, 130141, 113953, 121682,
    68685, 61342, 189212, 9032, 41385, 87753, 229696, 86412, 69423, 197774, 157224, 46406, 1575,
    218674, 113372, 156742, 162958, 178334, 176711, 108544, 142109, 45391, 138025, 34751, 107729,
    219158, 43966, 167942, 188816, 45475, 201994, 235518, 129913, 19957, 192515, 138576, 109594,
    159811, 224419, 84934, 87827, 136870, 61711, 84956, 201767, 159587, 246364, 2378, 154748,
    242778, 134599, 141347, 10158, 142306, 160429, 20196, 182426, 96720, 196954, 96797, 173092,
    10290, 113886, 196967, 53004, 11375, 218640, 31025, 88135, 108114, 91022, 10446, 216320,
    163126, 80077, 180250, 125240, 151592, 227337, 216111, 184491, 2018, 125512, 184977, 46451,
    52021, 99468, 25799, 119218, 98773, 60546, 170737, 196938, 61601, 134388, 232245, 190169,
    73419, 164928, 47442, 152024, 120016, 26163, 187852, 189263, 212523, 19313, 96344, 109307,
    146568, 109005, 130295, 230396, 193268, 53935, 66198, 150567, 32306, 167396, 195580, 113925,
    92969, 157463, 130082, 73710, 127965, 40169, 32348, 190234, 19564, 128653, 103006, 127987,
    69262, 10862, 184759, 102734, 154717, 183275, 112505, 109120, 92443, 118531, 127936, 39238,
    40807, 31598, 117952, 246368, 54596, 82689, 241434, 195605, 200747, 142456, 12226, 257879,
    236431, 259374, 227477, 103233, 259330, 241445, 213356, 62247, 185541, 256773, 4210, 103353,
    74652, 199049, 262612, 146464, 245606, 262639, 125888, 85253, 249431, 195787, 257099, 88553,
    55216, 252481, 253041, 257053, 181225, 4683, 20565, 12845, 119253, 90272, 244557, 210197,
    103532, 103556, 110092, 231906, 13322, 62461, 90419, 88806, 260499, 231433, 259690, 13461,
    251926, 237711, 210295, 88908, 110308, 93472, 110353, 262642, 20883, 110393, 231261, 32775,
    152906, 179404, 262668, 5074, 108289, 188432, 79547, 260245, 36816, 195962, 216442, 186100,
    239526, 204536, 196070, 196090, 162524, 224607, 147133, 191100, 241649, 175189, 237256,
    159049, 108410, 97070, 262685, 48394, 75346, 245991, 177528, 5581, 230501, 97081, 21481,
    136471, 62739, 30542, 256048, 191210, 67490, 197906, 161349, 219736, 14528, 99119, 97726,
    188993, 104242, 33015, 111209, 80333, 131854, 216576, 191275, 194147, 262694, 236111, 245746,
    257471, 198156, 217918, 80481, 75568, 177771, 217942, 63004, 240162, 248339, 234259, 171837,
    166157, 114977, 80575, 248548, 80602, 236579, 168777, 94508, 219864, 111484, 244692, 200843,
    238438]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [106250, 240686, 166313, 132526, 166374, 57038, 256454, 100065, 182740, 254698, 262714, 252797,
    186520, 182765, 94772, 186561, 123844, 223259, 196367, 218864, 118644, 226964, 15514, 6565,
    257352, 246181, 154985, 105081, 257412, 239100, 249234, 169281, 249253, 33251, 245088, 241862,
    15745, 222395, 154311, 178001, 249314, 140064, 239114, 77836, 221186, 144946, 197351, 215650,
    30727, 58078, 210608, 196667, 166751, 58107, 262725, 83919, 259455, 231640, 39647, 250727,
    252381, 172506, 33477, 262742, 163589, 249379, 179412, 262758, 219083, 158382, 124592, 253996,
    133963, 84211, 89567, 58947, 89597, 251731, 124784, 224006, 149204]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [25022, 22277, 25006, 64943, 16840, 68776, 6907, 101, 167125, 107142, 228, 158432, 86129, 23991,
    16978, 6934, 252, 167211, 70594, 17419, 25140, 44397, 167, 168885, 22615, 24037, 28502, 148,
    17148, 63885, 50365, 6956, 44468, 63858, 29144, 189731, 64045, 7126, 41110, 72647, 59358,
    34197, 176246, 22806, 201257, 18143, 164012, 120760, 50673, 72798, 229764, 203942, 189645,
    72816, 51455, 29584, 70636, 95974, 61285, 216247, 17279, 168820, 197538, 31800, 159747,
    227376, 209183, 51429, 18166, 17112, 136256, 34347, 91667, 7251, 44579, 25949, 117656, 129387,
    51292, 34353, 51192, 169970, 51480, 96196, 81456, 193581, 69041, 167813, 7748, 80711, 41126,
    25376, 34531, 120855, 90706, 98170, 76921, 7439, 85664, 34471, 34305, 170124, 34614, 225677,
    43627, 61488, 8585, 164545, 185092, 179154, 122370, 162370, 102656, 1097, 113181, 1317, 96225,
    42073, 117537, 197562, 121755, 86385, 149320, 61434, 2139, 176796, 2972, 115225, 101644,
    18559, 112356, 121016, 147715, 189958, 151213, 102273, 73217, 102296, 109582, 78039, 81540,
    46719, 102782, 200195, 89921, 138510, 10088, 134591, 138223, 102446, 11289, 81973, 147708,
    92879, 43975, 98214, 218384, 47623, 138300, 11791, 42773, 188894, 32376, 28572, 64268, 18898,
    98999, 180780, 218662, 201318, 115278, 218359, 227411, 60405, 25999, 176702, 118711, 18536,
    45737, 80847, 52034, 217129, 125303, 142274, 163724, 80869, 86522, 146692, 109065, 98027,
    39924, 8634, 61063, 109099, 152131, 114377, 200930, 86651, 129995, 149398, 74226, 32296,
    164957, 96554, 54393, 114574, 136896, 19332, 174062, 200915, 11321, 227267, 34891, 183573,
    115754, 155876, 88001, 134842, 12058, 169072, 47633, 10748, 18836, 86123, 211331, 85875,
    225761, 170922, 261449, 165231, 248419, 24846, 258214, 160589, 83048, 178611, 103604, 36601,
    165578, 90439, 212170, 96974, 13743, 113999, 178691, 131281, 262292, 48415, 48433, 14477,
    194429, 5766, 123584, 234226, 204844, 227040, 258203, 150724, 94358, 111299, 114833, 161484,
    6028, 223965, 6054, 222247, 132422, 115081, 260783, 258436, 161722, 199868, 220539, 77864,
    37866, 76414, 161917, 235804, 210649, 235236, 58380, 168301, 243146, 235823, 240856, 41947,
    248122, 235302, 162891]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22210, 44127, 118213, 187297, 167157, 168384, 50503, 29386, 192214, 17095, 17045, 33543, 40501,
    167838, 50401, 43428, 24128, 68140, 72661, 84359, 22768, 34555, 112940, 51053, 129408, 18894,
    198059, 119821, 156605, 114923, 8390, 89666, 25433, 61278, 24317, 59638, 7182, 31999, 34580,
    72462, 34489, 155760, 203447, 187923, 28254, 203471, 93131, 189719, 59988, 45019, 91801,
    39840, 146919, 44702, 168405, 929, 51700, 147576, 213277, 198780, 121868, 26470, 183254,
    65109, 196922, 45966, 127487, 8598, 70885, 183232, 86463, 61567, 167953, 129940, 205557,
    73836, 52701, 10023, 68875, 11226, 213055, 134772, 201748, 11934, 164818, 64527, 10680, 38699,
    134859, 207660, 152739, 4850, 192822, 30477, 111138, 162575, 56585, 128286, 32995, 139560,
    14988, 229064, 106328, 214099, 252935, 233883, 182138, 105777]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [16816, 22210, 169390, 6874, 33966, 27944, 59283, 50475, 28430, 420, 44356, 127105, 162747,
    43463, 17241, 34227, 189758, 17016, 17316, 17962, 7552, 124902, 59257, 184569, 34010, 7374,
    72838, 184243, 25432, 25879, 59988, 34580, 64302, 34555, 182987, 8390, 169393, 18435, 73751,
    45284, 203447, 34824, 137424, 61793, 87962, 2524, 179035, 963, 38618, 175272, 34489, 28010,
    51423, 188753, 151021, 68140, 90721, 192367, 79803, 84845, 34845, 183232, 61567, 114408,
    52701, 179524, 43685, 54505, 190327, 43757, 118341, 79481, 193497, 152739, 130975, 143766,
    123289, 191244, 62760, 48606, 128286, 72175, 166678, 201501, 233883, 98104, 50104, 223564,
    67945, 222599]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [16816, 22210, 169390, 6874, 268, 187297, 50503, 33966, 33543, 168384, 28430, 188245, 43463,
    155320, 22768, 50401, 27944, 17241, 34010, 124902, 184243, 127105, 17316, 43428, 51423, 59257,
    63850, 175272, 7374, 39840, 200850, 17962, 61278, 189719, 25879, 34580, 91801, 34227, 34555,
    182987, 90721, 73751, 45284, 34824, 70885, 137432, 190327, 50541, 963, 38618, 28010, 64302,
    188753, 8390, 51053, 68140, 18435, 167372, 198780, 2830, 190056, 34845, 167953, 129940,
    205557, 73836, 61713, 52701, 11934, 61793, 43757, 118341, 129789, 88614, 130975, 155273,
    158678, 143766, 30477, 111138, 56585, 128286, 5797, 72175, 183980, 201501, 233883, 182138,
    223564]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [169390, 187297, 6874, 33543, 17045, 192214, 167838, 17095, 59283, 40501, 44356, 420, 17316,
    45156, 198059, 59322, 44922, 24128, 127105, 17016, 43428, 61270, 91801, 34555, 31999, 189702,
    156605, 112940, 25433, 59638, 7182, 7374, 22768, 114923, 155760, 804, 79882, 190056, 65417,
    203447, 86463, 11869, 147785, 11226, 43676, 77464, 129789, 18894, 50541, 59988, 45019, 34580,
    84614, 175272, 60306, 39840, 34489, 120723, 44702, 929, 8390, 213277, 198780, 149341, 41273,
    8598, 70885, 183232, 61567, 129940, 205557, 9998, 73836, 52701, 10023, 30064, 11272, 182439,
    69600, 54504, 190309, 43757, 10680, 10688, 134859, 27231, 99800, 137159, 249105, 162575,
    48606, 32995, 139560, 72175, 14988, 233883, 182138, 169315]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [169390, 67959, 50278, 22231, 16816, 16840, 22390, 44116, 6907, 228, 33966, 31771, 6980, 163977,
    167185, 268, 25103, 179035, 91512, 28430, 63885, 70594, 59491, 44356, 127105, 97839, 167211,
    17316, 59257, 17279, 70667, 100147, 68786, 149926, 44649, 97629, 17065, 34010, 44468, 119676,
    70636, 59283, 7374, 61285, 197538, 136260, 81456, 96128, 72816, 141690, 176626, 156605,
    108584, 17241, 169393, 38618, 17594, 34033, 34154, 222620, 51192, 68140, 59934, 7126, 25432,
    24501, 1097, 34580, 7193, 45204, 34489, 137745, 97870, 167286, 167299, 184677, 29584, 97883,
    18898, 963, 98144, 34469, 8365, 187382, 188753, 173693, 192228, 854, 66687, 115239, 96196,
    25879, 120851, 1317, 60306, 51423, 182987, 73074, 197562, 28757, 138006, 35267, 174620,
    107782, 11158, 215979, 179524, 72540, 182439, 168067, 2524, 2537, 47195, 102012, 39270,
    102653, 41224, 108802, 65049, 124976, 248492, 90721, 60783, 117687, 38767, 60796, 201318,
    223830, 80796, 190041, 99017, 34984, 137873, 84494, 46701, 147614, 200940, 134718, 176859,
    114408, 170497, 129999, 52701, 138177, 92680, 119566, 46258, 4036, 108169, 61251, 79082,
    54316, 10795, 73741, 24805, 4099, 91033, 147843, 175272, 129553, 137978, 192294, 203752,
    52435, 113845, 2196, 61488, 101644, 35303, 73526, 61020, 121016, 84845, 34776, 146692, 78039,
    51577, 46719, 223588, 137888, 25828, 170722, 9402, 117808, 86649, 106754, 96290, 102782,
    11144, 89983, 73625, 134591, 136651, 11289, 88102, 200915, 79039, 47150, 34891, 105994,
    234530, 29006, 115631, 39118, 169072, 118341, 211296, 122180, 71681, 10728, 10748, 66627,
    176760, 46347, 141145, 69391, 211331, 147460, 226496, 206522, 183814, 67124, 250479, 177037,
    142587, 148137, 254682, 255459, 244618, 218349, 197841, 193497, 152739, 130975, 249495, 62533,
    262155, 171359, 178691, 176543, 244308, 55839, 226656, 139237, 171421, 159327, 104161, 108435,
    240633, 62760, 48606, 161365, 128241, 162608, 154855, 94226, 177667, 191282, 68752, 67534,
    112912, 153566, 219853, 49012, 212298, 101469, 148726, 135526, 68932, 57128, 193983, 256502,
    220023, 49306, 160050, 166678, 208498, 133681, 205380, 89517, 149158, 98104, 84254, 41947,
    16710, 149192]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [25022, 101, 33978, 63785, 6934, 176246, 212449, 50319, 17419, 28500, 44485, 76885, 184569,
    17076, 148, 64045, 25140, 70308, 41110, 17960, 43442, 120760, 159747, 209183, 10088, 29144,
    44397, 22615, 80711, 29223, 7973, 34531, 189731, 227376, 69041, 233199, 193434, 180780,
    217129, 89921, 81973, 40115, 92928, 134407, 189645, 33986, 482, 41126, 64122, 175841, 85664,
    101685, 18435, 43627, 45284, 176796, 125303, 109065, 61082, 61567, 69518, 136635, 183573,
    115633, 87962, 134842, 81094, 77428, 128830, 138300, 138708, 82934, 165231, 249037, 257192,
    132422, 58380, 240856]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [31755, 197484, 23953, 121, 22335, 50319, 120495, 127364, 28500, 28392, 44485, 148, 39810,
    124845, 159747, 22435, 8267, 7798, 60224, 168384, 184569, 102091, 212449, 163988, 44253,
    43429, 17076, 29223, 1337, 90706, 112323, 34374, 233199, 46321, 17960, 134430, 43442, 164016,
    64122, 69010, 24329, 189731, 172740, 172890, 61567, 80948, 9998, 74259, 149439, 213056, 93542,
    262777, 123547, 144234, 166116, 257192, 210880, 171920, 128314, 241814, 95460]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [31755, 197484, 23953, 22335, 63785, 50319, 120495, 127364, 25140, 41110, 44485, 148, 22435,
    8267, 34293, 159747, 60224, 28392, 184569, 212449, 175841, 69085, 163988, 29144, 44397, 43429,
    17076, 30942, 34531, 34374, 233199, 217129, 81973, 189645, 17960, 43442, 41126, 64126, 43493,
    189731, 239194, 18174, 43627, 172890, 125303, 42218, 114485, 77273, 69518, 80948, 136635,
    89921, 185379, 213056, 46321, 226356, 93542, 215314, 123547, 257192, 128314, 241814, 95460]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [31755, 23953, 33946, 120495, 28500, 6934, 167838, 176246, 39810, 17311, 44485, 148, 25140,
    22435, 7973, 189758, 137795, 163988, 120795, 17617, 112322, 34287, 43429, 200694, 29223, 1337,
    90706, 101685, 34624, 217131, 98031, 40115, 128830, 95974, 64069, 164016, 44922, 24135, 34555,
    43627, 45284, 112870, 61567, 9998, 136635, 72513, 29742, 213056, 107398, 20876, 253788, 48433,
    161326, 123547, 111471, 249726, 154128, 249979]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [25022, 22210, 197484, 16816, 6907, 101, 6874, 158432, 33966, 167125, 107142, 63785, 16978,
    25101, 50319, 268, 28430, 70594, 168384, 6934, 167684, 27944, 63885, 127105, 17148, 17419,
    70636, 17316, 148, 17241, 25140, 44356, 17076, 17065, 44397, 50475, 189645, 22615, 28502,
    29144, 212449, 59257, 184569, 167813, 7126, 164012, 34010, 120760, 7374, 34033, 44541, 197538,
    168885, 17962, 95974, 64045, 41110, 41224, 100147, 7552, 24037, 25432, 18898, 30942, 136260,
    168820, 72816, 159747, 28684, 209183, 184243, 96196, 43442, 1072, 34531, 189731, 76921, 51001,
    101961, 141690, 29584, 24501, 38618, 1097, 1317, 34347, 239194, 227376, 233199, 182987, 68140,
    90721, 175272, 107933, 28010, 51423, 51429, 193434, 188753, 8390, 197562, 66687, 108802,
    41126, 120855, 85664, 51178, 137745, 18174, 17761, 18435, 201318, 149320, 98228, 97575, 81231,
    137432, 87962, 81094, 25879, 17576, 64122, 65049, 34328, 151021, 60783, 117687, 180780, 61345,
    167372, 80796, 45284, 190039, 45691, 170318, 217129, 121016, 79803, 78039, 39924, 126951,
    51577, 34824, 183232, 220554, 159806, 61082, 200940, 179467, 200099, 114485, 61598, 114408,
    69518, 96290, 129999, 26156, 102782, 136635, 89921, 240357, 134591, 138223, 47558, 185379,
    147708, 92879, 90037, 2524, 115754, 134842, 71681, 77428, 138300, 39270, 169107, 134407,
    39327, 7748, 51480, 80711, 963, 34580, 34469, 184834, 218662, 218359, 25999, 43627, 118711,
    183254, 61488, 101644, 35303, 80847, 125303, 9218, 201343, 213244, 34845, 19934, 134718,
    80020, 117808, 74226, 52701, 84733, 35404, 136910, 179524, 88102, 200915, 43685, 169529,
    43975, 61793, 234530, 183573, 29006, 190327, 67039, 43757, 71317, 155876, 88001, 118341,
    46321, 102653, 79846, 147466, 206522, 225706, 74512, 170922, 138708, 237611, 69701, 255459,
    188058, 27183, 103604, 152739, 130975, 30300, 249495, 254981, 171359, 113999, 178691, 228341,
    178717, 244308, 224342, 215314, 161251, 30467, 48415, 104161, 230004, 153379, 162616, 211659,
    56671, 94226, 211686, 5797, 257192, 72175, 235043, 6054, 49012, 229064, 40351, 68932, 108510,
    37639, 256502, 49310, 133029, 221890, 100290, 235406, 85948, 252882, 255250, 89038, 89053,
    77864, 166678, 16233, 76455, 201501, 235804, 253970, 243146]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [70283, 22277, 25006, 169390, 64943, 16840, 33949, 6980, 252, 50503, 68776, 50401, 6956, 228,
    90864, 167, 7439, 69085, 50365, 63850, 33543, 188245, 33986, 22806, 482, 19577, 90706, 169970,
    17112, 189719, 61285, 98170, 229783, 69041, 51292, 34382, 91808, 198076, 61432, 77048, 167953,
    151180, 149398, 142300, 68875, 11289, 162370, 165231, 155273, 226356, 36770, 111138, 56585,
    128286, 58380]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [169390, 22277, 50278, 67959, 163977, 22335, 228, 22390, 6980, 43415, 167, 69085, 179035, 61285,
    176626, 17279, 8267, 39994, 222620, 51192, 215979, 167211, 97629, 7158, 97839, 59283, 98144,
    34382, 187382, 129819, 147620, 34984, 50365, 98990, 50815, 156605, 229783, 69041, 8365, 854,
    103016, 52435, 35267, 214386, 114524, 11289, 41285, 20317, 2537, 102012, 108169, 82120, 91025,
    147843, 142587, 198668, 165231, 226356, 262155, 176543, 186004, 14097, 80229, 56585, 161365,
    222236, 68752, 57128, 172029, 128314, 208498]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [70283, 22277, 25006, 169390, 64943, 16840, 33949, 6980, 167729, 163977, 252, 50401, 90864,
    68780, 167, 69085, 63850, 39994, 188245, 50365, 33986, 482, 97839, 189719, 19577, 98990,
    200735, 179035, 17128, 98170, 229783, 222620, 34382, 8365, 24135, 87683, 52435, 77048, 151180,
    68875, 175880, 42742, 69232, 190150, 91025, 142587, 62533, 155273, 226356, 36770, 211509,
    123303, 111138, 56585, 161365, 222236]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25006, 169390, 22277, 50278, 64943, 163977, 228, 50329, 16840, 6980, 22806, 69085, 167, 6956,
    61285, 18143, 50365, 76885, 17279, 59283, 98170, 222620, 17845, 187382, 51192, 225677, 34984,
    179035, 167211, 33986, 72647, 156605, 69041, 91808, 854, 52435, 151180, 149398, 114524, 11289,
    98214, 190311, 102012, 162370, 165231, 193497, 62533, 186004, 131281, 48606, 204822, 132422,
    58380]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [169390, 50278, 33946, 16840, 6874, 228, 178297, 101923, 6968, 70308, 127105, 70594, 70636,
    63858, 6934, 420, 44356, 148, 167838, 59283, 44468, 50475, 176246, 28500, 25140, 17279, 6956,
    22806, 189758, 167211, 189645, 68786, 40901, 136260, 97629, 120760, 61285, 17473, 169393,
    29144, 147496, 163289, 119676, 203942, 50673, 239195, 34287, 596, 7374, 167299, 38618, 59988,
    17594, 17621, 168820, 96128, 227376, 34489, 156605, 170124, 33978, 95974, 1097, 7193, 44922,
    112322, 72816, 197538, 176626, 50991, 25432, 81456, 193563, 129387, 51294, 101685, 8364,
    98913, 162747, 120579, 117537, 248492, 51192, 90706, 86491, 44579, 34353, 34555, 43627,
    108802, 25879, 7973, 113181, 51423, 34305, 182987, 168405, 184925, 60796, 19648, 86385,
    227405, 42435, 190039, 174620, 194767, 121016, 203447, 9990, 66921, 182439, 98214, 79481,
    77424, 10799, 73741, 4099, 162370, 46347, 29223, 65049, 60110, 9002, 79882, 163694, 170252,
    1454, 80796, 45691, 159779, 217129, 194073, 149341, 192367, 151213, 185092, 98031, 179508,
    134718, 86649, 96290, 129995, 149398, 11083, 102782, 3221, 11849, 43676, 200915, 72540,
    155890, 54505, 40115, 119388, 134842, 54225, 29742, 10748, 18836, 40607, 138300, 66627,
    194267, 11791, 134407, 7748, 38923, 223826, 60405, 138308, 138014, 176796, 100780, 80847,
    52034, 193666, 218381, 84845, 179154, 34776, 109065, 81540, 46701, 46719, 151877, 79964,
    51617, 66413, 9867, 61567, 134365, 200099, 198229, 61598, 52209, 106754, 115378, 11065,
    190191, 136635, 147658, 92680, 11289, 72513, 53846, 3814, 170542, 43685, 117895, 107798,
    107326, 34891, 52292, 234530, 183573, 29006, 26278, 115633, 43757, 169072, 211296, 128830,
    185084, 141145, 62117, 142402, 229844, 160492, 225761, 138708, 250479, 224183, 243403, 244524,
    249897, 261451, 142587, 219387, 165231, 157654, 209661, 4654, 171094, 248419, 178611, 12907,
    218349, 207767, 193497, 260110, 130975, 148382, 165578, 27231, 87524, 249495, 258594, 116494,
    249037, 262155, 139237, 171421, 242287, 262292, 157194, 262459, 5537, 253788, 94120, 48415,
    48433, 161326, 111106, 104161, 161332, 123484, 139425, 191244, 62760, 48606, 154855, 62809,
    208112, 118947, 6014, 222247, 200464, 132422, 94596, 132485, 63182, 97218, 132855, 6605,
    210568, 161722, 37842, 166678, 257920, 249979, 87219, 259437, 235236, 58380, 243146, 89271,
    112187, 249374, 169315, 50104, 16710, 222599]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [25022, 64943, 30865, 22277, 158432, 101, 40501, 70565, 50365, 183, 59322, 44397, 107142,
    168885, 164012, 64045, 68995, 43442, 18143, 63885, 17112, 17316, 61270, 162777, 51455, 7165,
    59358, 84614, 201257, 39840, 120723, 114923, 168386, 86129, 167813, 43428, 1072, 159747,
    69041, 175826, 24128, 29584, 101644, 129789, 41110, 41126, 24501, 1007, 120855, 34471, 209183,
    155117, 44891, 118711, 213277, 61434, 113845, 35272, 60451, 109582, 101186, 11272, 81094,
    77464, 80711, 59638, 71052, 34531, 60306, 91667, 22768, 98999, 197562, 60783, 117687, 218662,
    115278, 2139, 61488, 66760, 142274, 147715, 78039, 8598, 61063, 84562, 220620, 11118, 174556,
    11869, 30064, 41479, 73949, 234663, 69600, 190309, 12058, 41608, 35701, 169107, 134859, 32376,
    135060, 148142, 256648, 160589, 103604, 30300, 90439, 96974, 180355, 113999, 178691, 216766,
    143425, 43010, 249105, 14477, 262798, 162575, 128241, 94309, 246053, 210887, 97138, 226983,
    258436, 117492, 49310, 178957, 111712, 235823, 41947, 39773, 223564]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [63765, 179087, 6818, 67959, 22231, 16816, 44116, 30865, 6907, 22390, 31771, 63885, 179035,
    28430, 70667, 68377, 17311, 187743, 39810, 163988, 1074, 59491, 17241, 7165, 17316, 45243,
    91838, 60303, 59170, 149926, 84614, 17845, 68140, 64069, 24501, 963, 34580, 39881, 34469,
    222620, 164247, 192228, 29584, 115239, 200940, 168067, 17065, 120795, 175272, 209179, 188753,
    184677, 164374, 45284, 28757, 34624, 112870, 66959, 54316, 31506, 100147, 45204, 124976,
    187382, 129553, 117687, 137978, 52435, 99483, 99017, 47311, 78039, 9354, 176858, 117808,
    114408, 170497, 147785, 11158, 61793, 85087, 67087, 79082, 35228, 24805, 134859, 69391,
    259162, 183814, 244618, 171359, 55839, 224821, 123547, 94226, 68752, 49012, 148726, 191610,
    154128, 258436, 98104, 223564]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [25022, 67959, 22231, 16816, 22277, 44116, 101, 6907, 22390, 33966, 17419, 91512, 59358, 25103,
    17316, 179035, 22615, 72647, 1072, 28430, 86129, 17241, 189731, 64045, 72695, 63885, 59491,
    43442, 44397, 187743, 201257, 17845, 18143, 51455, 68140, 34984, 17065, 80711, 24501, 117656,
    188753, 29584, 180780, 101644, 115239, 168067, 102653, 41126, 34580, 98144, 98170, 175272,
    72838, 209183, 854, 90721, 201318, 73751, 118711, 28757, 113845, 109099, 200940, 43707, 2524,
    2537, 12058, 81094, 96196, 34531, 159747, 34469, 197562, 60783, 117687, 38767, 61434, 61488,
    73526, 78039, 102714, 137906, 61082, 66827, 114408, 52701, 79039, 61793, 105994, 39270,
    169107, 203634, 36601, 152739, 212170, 113999, 178691, 5181, 262438, 143425, 224821, 49012,
    101469, 240856, 98104, 41947, 39773, 223564, 67945]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [63765, 6818, 22231, 197483, 44116, 30865, 22390, 183, 40501, 59208, 17087, 44399, 187743,
    70667, 39810, 59491, 221315, 107138, 60303, 7330, 119814, 17112, 64045, 188783, 120723, 7165,
    17318, 45243, 64303, 27948, 1074, 7552, 7575, 28957, 162777, 137754, 18143, 86129, 22358,
    43428, 84614, 51455, 164374, 200940, 168386, 59358, 59638, 120855, 60306, 571, 18092, 34624,
    61434, 119899, 126993, 17065, 41110, 91838, 91667, 209179, 31875, 28757, 23383, 42218, 101073,
    109099, 220620, 9354, 93169, 179461, 176858, 65459, 212411, 100484, 52787, 3296, 190309,
    19419, 88280, 108169, 71681, 10728, 134859, 115798, 226497, 206525, 169576, 142858, 90439,
    113999, 262438, 27464, 108711, 162575, 123547, 68752, 246053, 257343, 191610, 226991, 154128,
    6651, 258436, 128453, 178957, 111712]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [167720, 6826, 50278, 30865, 39810, 63825, 77904, 22569, 107138, 50380, 25166, 31245, 252,
    16994, 43398, 28164, 17112, 70690, 43921, 50406, 50367, 44231, 42013, 25169, 63858, 168386,
    31203, 326, 25187, 164011, 107658, 68786, 68072, 167838, 187743, 33572, 31281, 70330, 193599,
    91838, 50633, 208765, 207336, 7289, 68995, 40920, 60765, 95862, 39859, 146671, 140258, 72462,
    44579, 24550, 124895, 571, 17743, 97540, 18092, 51364, 28957, 115042, 8144, 173709, 8090,
    79713, 45032, 120723, 51344, 134107, 108844, 97932, 151684, 69142, 38618, 7798, 7635, 60303,
    51294, 775, 44702, 80824, 8220, 96105, 40972, 113181, 59652, 65175, 129403, 50966, 24116,
    120831, 51192, 84417, 33719, 60042, 118285, 1007, 17723, 1047, 50947, 41231, 1795, 61297,
    79903, 138006, 122272, 198865, 19209, 32469, 135954, 121712, 69163, 223826, 115278, 80796,
    18536, 1604, 114354, 46451, 174620, 173741, 172914, 52120, 179154, 24668, 182260, 46701,
    76967, 184814, 78057, 29255, 23483, 98312, 82254, 35360, 89976, 114559, 114569, 69578, 196883,
    168008, 29720, 23509, 90770, 61187, 10517, 175980, 260815, 24467, 8667, 79882, 117726, 184844,
    189227, 192285, 129500, 167886, 119980, 213162, 60429, 176703, 66733, 170219, 8844, 45348,
    2131, 154661, 2196, 101998, 99408, 184996, 138092, 34994, 80869, 2332, 73217, 73234, 39012,
    154648, 121404, 138142, 114381, 25684, 101089, 114485, 10958, 52209, 81800, 52641, 89893,
    66872, 9998, 147921, 197600, 134540, 212411, 46897, 102555, 25864, 134738, 96641, 100484,
    211281, 93253, 99582, 79039, 79054, 79069, 26220, 67008, 43685, 147708, 98214, 85038, 178468,
    115620, 115647, 173158, 122060, 218384, 54142, 194792, 10531, 60842, 160392, 149320, 200094,
    52077, 217129, 24393, 60960, 129891, 45930, 216887, 138561, 35029, 187424, 9354, 140462,
    134365, 129966, 188861, 61680, 213180, 136635, 200196, 102815, 3223, 86710, 84979, 70409,
    134587, 96658, 3766, 99614, 234663, 115600, 176741, 3403, 3434, 217379, 34873, 190309, 175709,
    39142, 53070, 19423, 218410, 103044, 85093, 97685, 102896, 164848, 112530, 71623, 125811,
    18690, 142244, 24755, 159181, 122096, 108156, 42604, 8933, 179461, 86649, 11100, 35455, 3442,
    66233, 149441, 54158, 254780, 180921, 102620, 71739, 142423, 54652, 71755, 20514, 228262,
    157566, 243256, 195671, 243425, 4154, 4174, 157614, 140543, 165164, 138662, 138677, 74667,
    250452, 71776, 135027, 250465, 247769, 243403, 138770, 109771, 250784, 249897, 4359, 88483,
    242851, 39343, 202169, 177079, 82942, 259771, 221511, 12703, 237230, 169142, 109968, 151614,
    4654, 160599, 229749, 68217, 71913, 217627, 122547, 198370, 250495, 74744, 122625, 219460,
    230877, 130900, 250519, 110168, 62427, 255517, 261374, 221589, 219542, 152837, 47758, 20876,
    185954, 100568, 249021, 231261, 113999, 171379, 81085, 247871, 250068, 248410, 5096, 194189,
    116638, 190933, 181436, 195935, 237755, 152989, 137104, 236013, 202428, 114798, 239923, 5272,
    199320, 21048, 143519, 13924, 262804, 158730, 258243, 56070, 186186, 178755, 186198, 186255,
    207893, 56226, 168871, 245329, 204586, 197886, 37030, 180072, 122972, 21308, 165851, 5497,
    242740, 123062, 129090, 199389, 234552, 216486, 249563, 231479, 238474, 256406, 250603,
    176075, 169827, 240608, 104142, 131826, 80307, 56684, 254409, 104354, 230711, 14822, 226776,
    199496, 75567, 177758, 239468, 94455, 183949, 234259, 132153, 183186, 37394, 48936, 199512,
    15044, 219850, 21524, 211773, 234846]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [117271, 144371, 213851, 43242, 191390, 15135, 146136, 181816, 107893, 189360, 205044, 29075,
    189664, 139595, 243607, 241343, 186615, 186629, 72248, 203600, 41778, 215452, 249217, 250658,
    205114, 57447, 201104, 144661, 153952, 189427, 37756, 112829, 140002, 95104, 33251, 245102,
    240072, 206768, 137296, 140901, 111776, 200549, 230935, 178001, 77826, 140984, 241107, 218165,
    33369, 262825, 137379, 231163, 124296, 172436, 233825, 172455, 58181, 262840, 112026, 166801,
    89237, 221982, 38048, 98741, 248219, 16470, 249841, 16481, 149041, 232012, 150254, 230345,
    250750, 85565, 124497, 58719, 127297, 173618, 209540, 250753, 76710]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [6812, 22279, 25004, 187297, 33946, 30858, 50329, 23991, 97493, 114164, 28902, 31250, 221315,
    117520, 101, 25140, 38510, 17065, 30912, 120537, 6934, 189647, 126789, 50503, 17193, 180711,
    148, 28500, 167790, 38543, 196877, 77950, 22358, 146640, 17258, 18337, 29407, 31268, 33588,
    193212, 7093, 118999, 420, 43428, 198059, 32013, 41054, 17594, 81375, 63894, 197568, 203412,
    44399, 7330, 41037, 23022, 78734, 7748, 27975, 107589, 7165, 84614, 169334, 50716, 7374,
    40493, 34493, 744, 187383, 59306, 914, 7657, 22861, 18413, 673, 193583, 29690, 180198, 8051,
    187680, 168405, 25644, 28070, 184698, 60306, 157203, 25951, 64983, 95974, 7956, 18901, 43474,
    136728, 188640, 112337, 17621, 188667, 87601, 87433, 73022, 78766, 73043, 8655, 168964, 1554,
    120403, 45371, 9734, 45737, 32032, 217468, 23148, 113058, 28619, 24151, 1263, 91687, 41359,
    17823, 71080, 40025, 227395, 180250, 112478, 19003, 45654, 1597, 2058, 24593, 145496, 32099,
    23327, 1748, 180942, 107737, 45966, 18602, 45475, 8598, 121381, 91356, 101073, 220620, 196941,
    182403, 190173, 65261, 73836, 32506, 107068, 119749, 47069, 20196, 10290, 34891, 62007, 10446,
    39209, 90130, 113936, 53307, 234113, 87482, 183038, 80704, 1166, 97973, 38750, 203476, 9640,
    51681, 119989, 1532, 43627, 227339, 213277, 19008, 197973, 130258, 189920, 176711, 142108,
    60461, 188327, 92069, 137562, 84841, 127483, 138374, 34776, 79590, 173049, 151877, 141892,
    142155, 92376, 61567, 20108, 129980, 61707, 79809, 197808, 112505, 74244, 147785, 70896,
    11226, 11289, 9479, 147960, 217110, 125356, 197789, 159089, 41515, 126916, 100543, 125802,
    109455, 54174, 220804, 200245, 12010, 18722, 24797, 42097, 170772, 213327, 130469, 136396,
    12593, 188058, 177089, 165231, 254276, 160589, 254967, 135146, 20744, 110181, 251951, 207789,
    205842, 114744, 209427, 143330, 216766, 131230, 239321, 93622, 190996, 56213, 255572, 155545,
    123101, 69960, 259206, 230083, 228564, 5776, 225092, 194433, 182717, 166157, 189379, 199693,
    195299, 212388, 195039, 108000, 236482, 196494, 144826, 205929, 262490, 257649, 85468, 158259,
    186994, 206788, 39692, 16503, 58450, 169315, 150262, 133865, 189529, 38324, 256216]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [77888, 22397, 33543, 64943, 78203, 50418, 168885, 63992, 22436, 38553, 86155, 118213, 183,
    59340, 22643, 22806, 8046, 189762, 33639, 69029, 40434, 101685, 65987, 172770, 30910, 18204,
    201257, 201859, 18271, 167268, 183209, 217296, 95884, 95963, 60191, 50541, 71052, 59988,
    96406, 107180, 209179, 236642, 81557, 51617, 9452, 122013, 239721, 78213, 68425, 59638, 45195,
    237582, 18101, 129387, 60080, 216259, 71242, 237590, 32199, 2104, 2972, 79790, 80847, 24638,
    65236, 9764, 109069, 81540, 180827, 19858, 180285, 66431, 69289, 52617, 81830, 146685, 32296,
    164957, 26675, 46934, 138510, 202023, 121981, 118726, 130076, 87984, 182454, 65525, 20405,
    222702, 259488, 128081, 74804, 108270, 75162, 14170, 262863, 233979, 75917, 257392, 225420,
    200785, 243130, 226097, 160197, 135748, 259897, 218515]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [169390, 77888, 16816, 50296, 24060, 59174, 76909, 31909, 102060, 176246, 17318, 59491, 17465,
    24229, 64027, 50641, 119676, 442, 44358, 101976, 610, 141076, 179035, 72408, 78667, 227376,
    50840, 141265, 95962, 64069, 59638, 96406, 207084, 179125, 101685, 167268, 78771, 115281,
    187829, 112870, 127610, 81557, 20114, 73907, 23118, 233240, 59257, 192264, 2673, 986, 159576,
    209179, 189199, 25615, 8046, 64333, 73103, 2077, 2885, 98031, 155151, 19858, 66431, 164957,
    179754, 3243, 52825, 109361, 183334, 88135, 121035, 190279, 138823, 251021, 128081, 30337,
    168612, 75819, 201612, 226906, 57406, 225420, 160197, 166792, 39679, 202890, 166954, 211125,
    187659, 76622]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [16816, 64943, 50296, 118213, 86155, 22436, 59340, 76909, 38553, 183, 17318, 176246, 44358,
    125062, 201257, 17128, 173992, 189762, 59491, 442, 22806, 95876, 45195, 101685, 50541, 50740,
    18271, 172770, 95963, 71052, 59988, 227376, 40434, 183209, 175814, 236642, 9032, 60998,
    127835, 81557, 180285, 129995, 61647, 32296, 107326, 228195, 11638, 18204, 68425, 59638,
    31999, 96406, 81456, 986, 168820, 237582, 235457, 209179, 60080, 167268, 216259, 151839,
    79790, 80847, 81540, 52507, 180827, 19858, 66431, 69289, 53650, 164957, 46934, 138510, 246364,
    202023, 3242, 109307, 109361, 155898, 11458, 70421, 250926, 182454, 20405, 20733, 30337,
    108270, 75162, 153434, 144565, 75843, 201612, 75917, 200785, 160197, 135748, 161917]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [169390, 77888, 16816, 50296, 22718, 64943, 168885, 24060, 118213, 50418, 102060, 31415, 24229,
    172762, 40434, 22643, 59174, 72408, 64027, 141076, 141265, 59491, 22806, 44358, 64333, 179035,
    25252, 986, 227376, 237582, 106384, 78213, 95884, 101976, 64069, 45195, 96406, 50641, 179125,
    101685, 73103, 187829, 112870, 127610, 180827, 20122, 52825, 192264, 2673, 31999, 159576,
    207084, 189199, 65987, 167268, 8046, 115281, 64194, 79790, 151868, 60998, 155151, 66431,
    26099, 26675, 46934, 138510, 202023, 73907, 109375, 130076, 121035, 228195, 109816, 251021,
    13195, 103755, 30337, 103790, 225956, 168612, 262849, 233979, 257392, 225420, 160197, 135748,
    39679, 76622]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [16816, 27925, 23972, 63765, 169390, 33946, 44116, 22390, 50329, 28902, 24060, 121, 65830,
    31191, 40287, 22718, 158461, 59257, 40426, 102060, 38543, 30912, 127105, 17316, 59491, 124845,
    17065, 44358, 179035, 7165, 7017, 65313, 352, 129332, 651, 167211, 17311, 72408, 22358,
    189758, 78734, 76909, 227376, 27975, 50716, 918, 60306, 7330, 112322, 101960, 66044, 18271,
    192228, 64027, 78771, 192264, 120760, 155715, 179188, 38654, 180198, 69180, 8046, 33588,
    95962, 95991, 28617, 1211, 60054, 96406, 209179, 78909, 127444, 113047, 210092, 8307, 23022,
    126841, 80704, 2673, 125106, 87433, 108586, 31875, 189199, 51428, 28696, 229279, 86285, 61445,
    28070, 64069, 24151, 17617, 81456, 179125, 64333, 91760, 71080, 66718, 35303, 167761, 42472,
    194596, 241508, 23118, 28987, 183334, 152153, 130238, 101729, 70421, 137922, 32661, 243715,
    234680, 180762, 26368, 45243, 86242, 60110, 73103, 149269, 137965, 89757, 163694, 9640,
    125204, 107211, 60442, 19150, 99477, 183539, 52527, 23420, 207212, 66431, 46127, 176858,
    102764, 197822, 157452, 92681, 179754, 147789, 170515, 2496, 102922, 82487, 108564, 93357,
    109165, 114219, 53237, 54183, 54543, 18770, 109501, 986, 248243, 86376, 60358, 121796, 112478,
    1554, 46406, 28757, 2058, 19070, 66740, 174305, 193687, 138374, 86522, 98031, 121381, 175771,
    219186, 98282, 101073, 220620, 9402, 136795, 101133, 190173, 194745, 243798, 10044, 96604,
    11144, 53728, 80048, 112507, 11289, 89984, 147800, 182332, 196945, 68172, 34891, 192612,
    197789, 31025, 208816, 11536, 121035, 54174, 244607, 73658, 18722, 87446, 86774, 35629, 32181,
    24797, 115777, 212423, 130362, 236417, 181059, 114650, 74628, 214478, 180296, 71825, 262872,
    233259, 130793, 254637, 68232, 138823, 138847, 251021, 128081, 244137, 250807, 222480, 259022,
    140716, 261680, 181445, 55840, 131265, 36786, 179594, 48134, 48269, 204543, 179827, 225124,
    14074, 159684, 237844, 250580, 204725, 209000, 62813, 101878, 14815, 147175, 48802, 246053,
    182717, 171869, 111377, 129149, 206739, 63329, 262355, 104903, 201612, 226906, 244091, 226914,
    262880, 111919, 214202, 166792, 146316, 202890, 124436, 58611, 172564, 162090, 133865, 255308]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [6812, 23991, 33976, 68971, 25140, 420, 59471, 6893, 148, 120537, 50583, 22471, 78667, 65018,
    28500, 29407, 6934, 6970, 31268, 60736, 101978, 17594, 40493, 34493, 32506, 189647, 17258,
    17193, 18901, 29223, 7973, 18337, 112337, 7374, 157203, 34440, 154605, 38750, 227339, 182403,
    72513, 35522, 62007, 35897, 50448, 44399, 50480, 7956, 1112, 18371, 73022, 34555, 115281,
    197973, 45737, 112870, 180942, 127483, 98773, 164957, 3736, 35436, 9479, 233240, 96787,
    126916, 99496, 35136, 234490, 90130, 259162, 90280, 160589, 119590, 255572, 262339, 186994,
    150262]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [31753, 63758, 167119, 31771, 44141, 136253, 6893, 126870, 150, 44266, 50583, 28502, 63792,
    97839, 40493, 192209, 77001, 164260, 194722, 50418, 78667, 59237, 59471, 145446, 80687, 22807,
    65018, 7973, 188640, 22955, 96129, 113028, 154605, 53215, 60736, 45612, 101978, 1074, 1112,
    120795, 38880, 18337, 68346, 40040, 164957, 246364, 190086, 66529, 194781, 24750, 119590,
    165626, 47902, 108328, 119764, 116786, 236923, 148664, 182793, 252404, 83978]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [31753, 167119, 16840, 136253, 150, 25140, 59340, 420, 63792, 97629, 50583, 28500, 6934, 192209,
    29223, 119676, 24193, 145446, 120851, 24329, 17473, 96128, 22807, 31332, 7973, 188640, 22955,
    34555, 227337, 225682, 84845, 72513, 35136, 7748, 25879, 1074, 173992, 101685, 189765, 45284,
    45737, 112870, 98773, 164957, 246364, 40115, 165056, 24750, 102584, 108336, 5453, 238690,
    240162, 189379, 111582, 57340, 182793, 63557]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [31753, 63758, 167119, 44141, 68971, 136253, 6893, 126870, 6934, 31268, 50583, 28502, 192209,
    77001, 59591, 40493, 194722, 44266, 78667, 59471, 18371, 59887, 145446, 189647, 17258, 22807,
    65018, 96012, 112337, 113028, 154605, 227339, 62007, 44399, 60736, 101976, 7956, 1116, 18337,
    59831, 39880, 736, 197973, 45737, 40040, 46056, 98773, 182403, 201767, 35436, 190086, 99035,
    42705, 24750, 53215, 119590, 119764, 113130, 148664, 135504, 182793, 252404, 83978]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [16816, 23972, 16840, 33946, 50296, 28902, 6923, 187313, 70310, 6970, 59491, 30912, 78734,
    146640, 25140, 176246, 17318, 28500, 59340, 76909, 22358, 31909, 420, 150, 6934, 7165, 77950,
    43428, 119676, 17065, 44399, 352, 129291, 918, 17311, 27975, 17594, 34287, 78771, 17258,
    65978, 91551, 189758, 203412, 81375, 17473, 119834, 39881, 227376, 78909, 59638, 192264,
    120855, 120760, 84614, 112322, 7374, 209179, 18271, 78766, 33976, 7748, 28619, 1211, 173992,
    96128, 7330, 50716, 66044, 108829, 95962, 60306, 162777, 17695, 34555, 187680, 168405, 229278,
    17465, 68317, 17823, 180198, 60110, 188640, 18069, 673, 101685, 8051, 45737, 64069, 26368,
    29223, 1263, 129387, 179125, 64333, 73043, 184943, 87682, 163694, 86399, 227405, 66718, 2058,
    2093, 180881, 99477, 81557, 167979, 246356, 20196, 70421, 190279, 234494, 109165, 53233,
    54179, 23148, 32181, 7973, 45243, 248492, 19608, 9032, 60796, 170252, 1454, 227339, 194059,
    2077, 151839, 9734, 23327, 19150, 155825, 25673, 84845, 45546, 225625, 220620, 68395, 232247,
    157452, 53728, 112505, 74244, 147785, 3243, 11264, 72513, 159630, 107326, 197789, 130238,
    187407, 126916, 165056, 130097, 12010, 18722, 194805, 35629, 35897, 90130, 234113, 95974,
    9017, 125200, 134462, 213277, 19008, 155372, 188327, 42464, 99242, 180942, 69279, 127483,
    86522, 32032, 98031, 8598, 52527, 175566, 101073, 109099, 187923, 66413, 9867, 98288, 98773,
    80020, 176858, 164957, 11065, 190191, 81233, 26163, 115420, 93207, 159587, 80048, 43676,
    81892, 11289, 89984, 53846, 19348, 182332, 9479, 96787, 109361, 34891, 52292, 40115, 43740,
    10356, 173173, 88135, 11550, 54174, 35136, 185042, 212423, 142402, 213327, 259162, 209625,
    236417, 54770, 241445, 130469, 62247, 160492, 214843, 262602, 125888, 12593, 39348, 177089,
    71839, 179305, 157689, 130793, 160589, 20623, 118020, 62352, 138823, 222725, 251021, 20733,
    20744, 222780, 262908, 244137, 190698, 243501, 214304, 55835, 181445, 222898, 177440, 193904,
    56213, 197138, 257159, 255572, 209974, 165909, 193535, 111034, 176336, 69960, 14815, 228564,
    48797, 147175, 246053, 262339, 202592, 230120, 229353, 199663, 189379, 199693, 21594, 111582,
    37680, 206739, 57340, 211976, 201612, 226906, 57406, 33139, 119118, 262490, 85460, 186994,
    257920, 114117, 259437, 161917, 166792, 89271, 63557, 248237, 249374, 166954, 172564, 211125]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [6812, 187297, 33535, 22279, 31250, 23991, 183, 184555, 196877, 40501, 17128, 189647, 114164,
    50503, 41054, 29407, 158481, 60736, 32013, 59306, 38543, 44358, 95876, 193563, 41037, 17279,
    193212, 168820, 198059, 237582, 235457, 183209, 50416, 221315, 64983, 22806, 164018, 40493,
    157203, 189762, 18288, 23022, 112478, 228195, 31268, 7956, 68845, 95991, 17621, 87433, 34493,
    7919, 65129, 25985, 80847, 92069, 167770, 1748, 193687, 91356, 29804, 155898, 99496, 11638,
    18901, 7182, 59988, 112337, 81456, 18413, 40434, 97973, 71080, 149269, 137965, 203476, 1532,
    1554, 107048, 24593, 189920, 107737, 81540, 121381, 173049, 32224, 9836, 174498, 53650, 61647,
    102782, 109307, 134789, 11411, 11458, 113925, 220804, 53190, 106797, 12027, 20405, 87482,
    243306, 165231, 233260, 255494, 135146, 241054, 110181, 262155, 47897, 262919, 232496, 216505,
    209004, 216518, 259206, 111090, 182687, 227040, 235619, 5776, 183965, 182717, 166157, 94544,
    75843, 63280, 195299, 262355, 75917, 257649, 133865, 76622, 223807]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [22231, 22253, 39792, 27925, 63765, 169390, 22390, 33535, 50329, 44116, 121, 38543, 59257,
    102060, 7017, 120503, 97629, 24077, 63792, 145446, 164016, 127105, 64027, 17279, 44358,
    170077, 65340, 65049, 27948, 129332, 168820, 244919, 8046, 25879, 95991, 2673, 96406, 239195,
    87433, 84821, 38654, 108586, 23022, 61445, 197822, 101729, 167211, 24329, 986, 34489, 189199,
    113047, 164388, 45284, 35303, 112870, 225682, 107821, 18770, 80736, 65313, 60054, 86242,
    51428, 149269, 248243, 86376, 190041, 107211, 34641, 174305, 121381, 194596, 129995, 152024,
    96604, 92680, 179754, 170515, 73907, 99069, 82449, 108564, 214754, 114219, 115777, 20405,
    138708, 180296, 68232, 261680, 36786, 14074, 237844, 143992, 238690, 259206, 62813, 171869,
    182793, 212039, 202890, 76622]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [22231, 39792, 63765, 63753, 22390, 33535, 44116, 40501, 183, 189690, 65009, 189645, 24077,
    7017, 63792, 127105, 86129, 114160, 170077, 72816, 201864, 59306, 29407, 159085, 235457,
    17279, 44356, 65049, 207085, 59170, 164016, 610, 81397, 51251, 193563, 32013, 8312, 221315,
    22806, 44468, 168820, 41037, 164388, 197822, 50416, 193212, 59988, 17621, 81456, 167849,
    59810, 225682, 1748, 170681, 114447, 167211, 31268, 65340, 18413, 34489, 173693, 35303, 19797,
    46056, 46719, 151877, 129913, 207409, 84934, 152024, 102782, 185039, 183275, 52241, 92680,
    109307, 109001, 195182, 198918, 244593, 82487, 87446, 20405, 151764, 74627, 214479, 169576,
    142858, 110181, 262155, 36786, 249073, 143992, 216505, 171609, 238690, 239655, 259206, 111090,
    182687, 68916, 166157, 250634, 245061, 75917, 182793]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [6812, 27925, 63765, 169390, 22279, 22390, 23991, 50329, 44116, 24060, 120537, 40426, 193212,
    158461, 44358, 59257, 17193, 7093, 164018, 102060, 221315, 64027, 18337, 29407, 225269, 38543,
    127105, 60736, 189647, 24077, 198059, 244919, 8046, 32013, 41037, 60442, 167211, 18901, 95991,
    29690, 189199, 23022, 38750, 112478, 61445, 101729, 243715, 7956, 136728, 125106, 96406, 986,
    50840, 34493, 28696, 73103, 9640, 187829, 35303, 92069, 193687, 151877, 197822, 93273, 23118,
    28987, 220804, 99496, 28070, 112337, 40493, 87433, 71080, 149269, 137965, 89757, 1554, 66740,
    1748, 121381, 190064, 176664, 66431, 3736, 114425, 179754, 73907, 147800, 31025, 106797,
    234680, 4592, 254967, 128081, 179827, 14074, 68916, 101375, 235619, 225092, 182717, 166157,
    212039, 202890, 150262, 133865, 187659, 76622, 223807]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [6812, 77888, 63758, 169390, 50329, 23991, 50296, 31250, 24060, 97493, 114164, 68971, 117520,
    158461, 6893, 22718, 102060, 30912, 50418, 25140, 65786, 59174, 38543, 59491, 167790, 120537,
    44358, 78734, 28502, 64027, 6934, 17318, 65018, 167211, 189647, 31909, 44399, 17193, 148,
    17258, 59471, 179035, 33588, 64983, 78667, 41054, 72408, 17594, 227376, 155715, 187759, 50716,
    50503, 7748, 101976, 29407, 31268, 180762, 65313, 610, 180711, 95962, 80704, 96012, 918,
    84614, 7330, 40493, 69106, 34493, 141265, 60736, 28070, 164018, 18337, 112337, 188667, 25463,
    101960, 141691, 23022, 95991, 28617, 192264, 24151, 7657, 39880, 7374, 179125, 8046, 154605,
    73103, 986, 44563, 159576, 189199, 34440, 167268, 187383, 64333, 71080, 86285, 7956, 26368,
    17621, 73022, 736, 72984, 8307, 60175, 115281, 9640, 180250, 214374, 19189, 20122, 69309,
    233240, 99496, 64069, 17978, 1112, 45243, 120870, 25615, 149269, 38750, 137965, 135971, 64194,
    227339, 2058, 2885, 112870, 19150, 99477, 25673, 140444, 79590, 121381, 175771, 85701, 127610,
    19858, 198332, 96472, 220620, 98773, 96519, 182403, 190173, 65261, 52660, 3736, 197822, 81233,
    183269, 115420, 201767, 53728, 35436, 179754, 147789, 69326, 47069, 82379, 23118, 147960,
    42705, 10446, 126916, 244607, 234490, 35897, 106797, 234680, 90130, 73681, 184698, 95974,
    18901, 2673, 96406, 87433, 61328, 203476, 119989, 112478, 1554, 213277, 28757, 197973, 212464,
    45737, 60461, 92069, 65236, 45981, 34814, 155151, 66431, 93155, 52606, 20108, 183292, 157452,
    147658, 96604, 70896, 119749, 73907, 89984, 52825, 182332, 9479, 164973, 109375, 53943,
    183334, 192612, 197789, 88135, 169035, 100543, 125802, 121035, 53215, 243715, 19528, 170772,
    119397, 259162, 205799, 114644, 74628, 114660, 236706, 195741, 254637, 83048, 135146, 251021,
    128081, 241054, 244137, 262551, 103755, 119590, 231453, 30337, 114748, 98417, 224484, 261680,
    179594, 239737, 255728, 14074, 14170, 123053, 250580, 209004, 101878, 139540, 182717, 63051,
    166157, 171869, 132259, 135504, 262849, 249789, 199693, 206739, 30609, 135574, 226922, 225001,
    87072, 158863, 144826, 210576, 256071, 172290, 232640, 262940, 241488, 251568, 85468, 166792,
    39679, 201515, 87269, 161996, 58450]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30841, 22279, 25004, 16816, 187297, 33946, 16847, 65830, 38510, 168885, 30858, 22643, 77950,
    28902, 22638, 126789, 87601, 59887, 196879, 25252, 118213, 31415, 50448, 50480, 43428, 96043,
    188640, 25644, 59306, 78213, 136728, 27975, 157203, 84517, 113036, 187682, 207346, 45758,
    1748, 142138, 52617, 26675, 225054, 74244, 33838, 34891, 23148, 160589, 13195, 148512, 113130,
    233979, 257392, 225420, 186994]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [16816, 22279, 23972, 27925, 31191, 44141, 28902, 44116, 65830, 71033, 126789, 59887, 59257,
    27975, 66044, 7165, 77001, 70920, 38654, 180198, 152153, 17311, 17065, 17268, 124845, 76909,
    125106, 51428, 113036, 81670, 18953, 60442, 196879, 42412, 44605, 157203, 84517, 18271, 28696,
    229279, 176778, 9072, 174305, 167761, 54350, 92463, 28987, 114599, 34891, 137922, 82487,
    54543, 88214, 109501, 130793, 160589, 201630, 36786, 48134, 119764, 171507, 186378, 113130,
    246053, 111377, 246755, 250855, 104903, 233979, 114190, 146316]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [25004, 16816, 22279, 23972, 187297, 31191, 28902, 6907, 33946, 65830, 43428, 59887, 126789,
    77950, 27975, 32013, 22471, 196879, 7165, 76909, 136728, 244919, 38654, 180198, 51428, 8655,
    60442, 59257, 17065, 50448, 7093, 157203, 18271, 28696, 207346, 174305, 54350, 225054, 74244,
    20196, 109305, 34891, 137922, 23148, 160589, 138823, 250807, 255572, 186378, 230083, 201612,
    219940, 186994]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [30841, 22279, 25004, 16816, 187297, 33946, 16847, 65830, 44435, 31191, 38510, 22643, 22638,
    30862, 126789, 59887, 25252, 70920, 31415, 196879, 50448, 124845, 50480, 78213, 96043, 42412,
    155821, 59257, 59322, 136728, 38654, 84517, 113036, 189765, 229279, 19649, 174305, 142138,
    9914, 52617, 225054, 151048, 54120, 185406, 54543, 130793, 13195, 250807, 148512, 113130,
    224935, 202629, 104903, 233979, 257392, 114190]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R05.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,7,7) (0,1,1) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,5,5) (0,1,1) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,7,5) (0,1,1) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,5,7) (0,1,1) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,3,3) (0,1,1) R05.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,3,3) (0,1,1) R05.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,1,1) (0,1,1) R05.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,3,1) (0,1,1) R05.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,1,3) (0,1,1) R05.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,1,1) (0,1,1) R05.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,7,3) (0,1,1) R05.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,5,1) (0,1,1) R05.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,7,1) (0,1,1) R05.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,5,3) (0,1,1) R05.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,3,1) (0,1,1) R05.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,3,7) (0,1,1) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,1,5) (0,1,1) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,3,5) (0,1,1) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,1,7) (0,1,1) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,1,3) (0,1,1) R05.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (2,5,5) (-2,1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-1,-1) (0,1,1) R05.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-3,-3) (0,1,1) R05.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-1,-3) (0,1,1) R05.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-3,-1) (0,1,1) R05.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,-1,-1) (0,1,1) R05.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-5,-5) (0,1,1) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-7,-7) (0,1,1) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-5,-7) (0,1,1) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-7,-5) (0,1,1) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,-3,-3) (0,1,1) R05.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-1,-5) (0,1,1) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-3,-7) (0,1,1) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-1,-7) (0,1,1) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-3,-5) (0,1,1) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,-1,-3) (0,1,1) R05.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-5,-1) (0,1,1) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-7,-3) (0,1,1) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-5,-3) (0,1,1) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-7,-1) (0,1,1) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,-3,-1) (0,1,1) R05.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,5,5) (-2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,7,-1) (0,1,1) R05.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,5,-3) (0,1,1) R05.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,7,-3) (0,1,1) R05.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,5,-1) (0,1,1) R05.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,3,-1) (0,1,1) R05.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,3,-5) (0,1,1) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,1,-7) (0,1,1) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,3,-7) (0,1,1) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,1,-5) (0,1,1) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,1,-3) (0,1,1) R05.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,7,-5) (0,1,1) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,5,-7) (0,1,1) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,7,-7) (0,1,1) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,5,-5) (0,1,1) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,3,-3) (0,1,1) R05.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,3,-1) (0,1,1) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,1,-3) (0,1,1) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,3,-3) (0,1,1) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,1,-1) (0,1,1) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,1,-1) (0,1,1) R05.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,5,5) (-2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-1,7) (0,1,1) R05.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-3,5) (0,1,1) R05.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-1,5) (0,1,1) R05.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-3,7) (0,1,1) R05.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,-1,3) (0,1,1) R05.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-5,3) (0,1,1) R05.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-7,1) (0,1,1) R05.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-5,1) (0,1,1) R05.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-7,3) (0,1,1) R05.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,-3,1) (0,1,1) R05.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-1,3) (0,1,1) R05.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-3,1) (0,1,1) R05.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-1,1) (0,1,1) R05.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-3,3) (0,1,1) R05.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,-1,1) (0,1,1) R05.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-5,7) (0,1,1) R05.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-7,5) (0,1,1) R05.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-5,5) (0,1,1) R05.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (2,5,5) (-8,-7,7) (0,1,1) R05.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (2,5,5) (-4,-3,3) (0,1,1) R05.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (2,5,5) (-2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo2.R05.NegX
