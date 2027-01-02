/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R03Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R03.NegY
/-- Packed bitset 0 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask0 : Nat := sunMask% [
  "fffffff15f15f11515f9999df9999df55555fd99bdf33337f1f115fffffff5f555f755d5fffffff99ffdff",
  "fffff15115f9111ff11115ffffff115f51f55575f55d5f119f91555555999999313151g13/5f5555111951",
  "1f11f999999ffffff111f11f991f1117151g108/b9311f1f5f11g12/19f3115d555ddddddf391f11391311",
  "fffffffff5f559119519151fb999b9ffffff999999ffffff1d1111f1591f115f1fff151f31191f11d53f75",
  "557f99d99f31111f75555g13/51119f93f11g13/11111ff9111ffffffff3f33377ff3bf3ff33bbfbfbb3f3",
  "3377f7f7fbfbbbfbfbbb73f333fffffff7f7777ff7b7ffffffbbfbbbffffff3bfbfffbf73333f333911591",
  "g13/11993f5dfddf777f79999f9b11195b11191fffffff5f5d5d11f95d1f19f999999ffffff911191f9919",
  "1ffffff9f1111ffffffff3d3131191fffffff5555559f999b315151b99f99fffffff7f575ffffff11119fb",
  "fbbbbg13/999991191139f99b91f5f11f19553ffffff1191117f777f999999ffffff371119fffffff5f555",
  "511195ffffff999999ffffff111991f9111f99f99b91531f99ff9ff1553f31591f13d11f55557f99d99f75",
  "5d5ff1511ffffffff5f55f55d7dfffffff99d99ffffffff1711ffd551f1151ff91ff539dff99f1fff133ff",
  "1139ff335fff5fffffff35ff1171ff19fffffff5ff5555ff9511ff1fddffddffffff11ff11f9ff1351ff11",
  "91f91155dfd5ffffff39991133b33f55d555999b99f1b911b19f91fffffffff55f71f197ffffff9d9f99ff",
  "ffff119311f9f111119113fbbffbf77f33f33ff3f33f33f3b733ff77ffffffbbf33733fb3733g13/b37b7f",
  "3373ffbbfbbfffffff33f33fffffff77f7fddfdddbfffbbf9bdf9b9b999ddfddffffffffbbbbbb9b999b9b",
  "999g13/dfdfd9db99f99b999ffffff99b9fdf9bb999bb999d11315777f77f1151d711d17f5d5575f5555d9",
  "9d9d791115f591f5fffffffdfdddd9999d5111fffbbbffffffff551117ff111d5111f7df5f5f5f7f7fff5f",
  "5fff5f5f5fdf5f5f5f5fffffdf7fdfff7f5f5g11/5f5f5fdfdfdfffdfdfdfffffff5fff5fff5f5f5f5fff9",
  "99999555f55ffffff31193f1191117575d59999bb711111g13/5f55d5557df53131f9b99f9ffffff999d99",
  "f915f3111111f37333f37f33fbf7f3f33b33f7b3f3f77f7ffbbbbbf3f337f7333ffffffff7f777f777f7f3",
  "7ffffbbfbbfffffffbfbbbfb3333f3f333fbfbbbbbffbbg12/bbffbbffffffbffbbbbbfbbfbbfffbg15/bb",
  "fbbfbbffbfbfbffffffbbfbbbfffbbfbbffbb919511fffffff5d555f3fd1173b73377f77f999d9933b73b3",
  "5dd11fffffffffd5551d595119d1fd9fdd9ffffff91b511f99f11f3b7339315f5115ff1f55df5315df111d",
  "5f97777f799fdf93115f9f515f1fffffff5f5f55115f59b1dff999df9ffffff1315f1fb37f3ffffff9f1f1",
  "1ffffffff1f11ff1f111f9f115f5f55ffffffbf9f9f3f1f11g10/555f1f951f1f1f9f9f99ffffff1f1ff1f",
  "f1ff1ff1f1199d111ffffffffd5553bfbf359d1555dd55599f999bbd11139d911fffffffff55559d19559f",
  "11f99dd99ffffffffd9f9fff33b1bd131911113117ff1f1151ff31f1111f111555f55dfddddf1111131111",
  "1fffffff5ff57f1919511f13f9b9999g13/d7555f11311"]

/-- Packed bitset 1 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask1 : Nat := sunMask% [
  "fffffff15f15f11515f9999df9999df55555fd99bdf33337f1f115fffffff5f555f755d5fffffff99ffdff",
  "fffff15115f9111ff11115ffffff115f51f55575755d5f119f11555555999999313151g13/5f5555111951",
  "1f11f999999ffffff111f11f911f1117151g108/b9311f1f5f11g12/19f3115d5555dddddf391f11391311",
  "fffffffff5f559119519151fb999b9ffffff999999ffffff1d1111f1511f115f1fff151f31191f11d53f75",
  "557f99d99f31111f75555g13/51119f13f11g13/11111ff9111fffffffb3f33337ff33f3ff33bbfbfb33f3",
  "3377f777fbfbbbfbfbbb73f333fffffff7f7777ff7b7ffffffbbfbbbffffff33f3fffbf73333f333911591",
  "g12/b11993f5dfd5f777f79999f9b11195b11191fffffff5f5d5d11f95d1f19f999999ffffff911191f911",
  "91ffffff9f1111ffffffff353131191fffffff5555559f999b315151b99f99fffffff7f575ffffff11111f",
  "bfbbbbg13/999991111139f99b91f5f11f11553ffffff1191117f777f999999ffffff371111fffffff5f55",
  "5511195ffffff999999ffffff111111f9111f99f99b91531f99ff9ff1553f31591f13d11f55557f99d99f7",
  "5555ff1511ffffffff5f55f5557dfffffff99d99ffffffff1711ffd551f1151ff91ff539dff99f1fff133f",
  "f1131ff335fff5fffffff35ff1171ff11fffffff5ff5555ff9511ff1fddffddffffff11ff11f9ff1351ff1",
  "191f11155df55ffffff31991133b33f55d555999b99f1b111319f11fffffffff55771f197ffffff9d9f99f",
  "fffff119311f9f111119113fbbffbf77f33f337f3f33f33f3b733f777f7ffffbbf33733f33733g13/337b7",
  "f3373ffbbfbbfffffff33733fffffff77f77ddfdddbfffbbf9bdf9b9b999ddfddfffffffbbbbbbb9b999b9",
  "b999g13/dfdfd9db99f99b999ffffff99b9fdf9bb999bb999d11315777f77f11515711d17f5d5575f5555d",
  "99d9d7111157511f5fffffffdfdddd9999d5111fffbbbffffffff551117ff11155111f7df5f5f5f7f7fff5",
  "f5fff5f5f5fdf5f5f5f5fffffdf7f5fff7f5f5g11/5f5f5fdfdfdfffdfdfdfffffff5fff5fff5f5f5f5fff",
  "999999555f55ffffff31193f1191117575559999bb711111g13/5f5555557df53131f9b99f9ffffff999d9",
  "9f915f3111111f37333f37f33f3f7f3f33b33f7b3f3f77f77fbbbbbf3f337f7333ffffffff7f777f777f7f",
  "37ffffbbfbbfffffffbfbbbfb3333f37333fbfbbbbbffbbg12/bbffbbffffffbffbbbbbfbbfbbfffbg15/b",
  "bfbbfbbffbfbfbffffffbbfbbbfffbbfbbffbb919511fffffff5d555f3fd1133b73377f777999d9933b733",
  "35d511fffffffff55551d59511951fd9fdd9ffffff11b511f99f11f3b7339315f5115ff1f555f5315df111",
  "d5f17777f799fdf93115f1f515f1fffffff5f5f55115f51315ff999df9ffffff1315f1fb37f3ffffff9f1f",
  "11ffffffff1f11ff1f111f9f115f5f55ffffffbf9f9f3f1f11g10/555f1f951f1f1f9f9f99ffffff1f1ff1",
  "ff1ff1ff1f1199d111ffffffffd5553bfbf319d1555dd55599f9993bd11139d111fffffffff55559d19559",
  "f11f99dd99ffffffffd9f9fff3331bd131911113117ff1f1151ff31f1111f111555f55dfddddf111113111",
  "11fffffff5ff57f1119511f13f9b9999g13/d7555f11311"]

/-- Packed bitset 2 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask2 : Nat := sunMask% [
  "fffffffbff9dffffdfffbbbdf9b9ddg11/dfbfbbffbfbg11/dddg25/bfb9dfbfbg14/9bfff9g18/ddfffdd",
  "ffffdb9fbfbg13/dfffddffbfdfffffffbfbfbffffff9bfffff9fbfbg114/b9b9bg19/bbfbb9g18/bbbbbb",
  "g13/9fbbdfffffffdfffdffffffbbbbbbg26/bfbfffbbbfbfffbg13/bfbbbg21/bbbg21/bfbfffbfbfffff",
  "fffbfbbffffffbffffffbffbffbbffbbg13/bfbbbfbfbfbg16/bg10/bfbfffffffbffffffffbbg25/9bbbf",
  "fdffdffffffffdffffbbbb9fbbbbbbg13/9bf9df9fb9ffdffddffffffbbbb99g15/bb9g10/bbg13/dfffdf",
  "ffffffdffddffbfbbg11/dfffffffdfb9ffffbbbg14/bbbbffffff9fbdfd9ffffbf9bffbffffffb9bdffff",
  "ffffddfffdg21/dffd9bfffffffffd9fdf9ffffff9fbdg15/9fbbffffffff9ffbfbff9bf9bf9ffdffdffdf",
  "ffdffffffffbfbbg10/ddg16/99g10/99ffdg119/9ffbdffffddfffffffbbbbbfbbbbffdfdddfdffdfffb9",
  "9g17/dffbg11/dff9bg13/9fbbbg124/bbfdfffbfdbbbdddffdg15/bbffffbbg15/dffffddfb9fddg10/df",
  "fffdffbbbbg19/dffddg12/dffddfdfffddfffdfdg13/dffddddffddfffdg14/dfffdg121/99fbffffffdf",
  "ffffffb9f9ff99f9d9ffffffddfffff9ffdg31/dbf9f9g13/9fffbfffffffbfbbbg11/bfbbfbbffbbfbg13",
  "/bfbbfffffbg20/bfffffbfffbfffffffffbbbfffbfbg135/dbfffbfbg11/ddffbfbbg15/dddffff9dfffd",
  "dffffddfffffffffbd99ffbf9bffffff9bbdfd9bfff9ffffffbdfdf9f9fdf9ffffffddfffdf9fdf9g13/df",
  "dfdd9bffdfbfdffdffdf9ffffff9bbff9fbg14/bbffffffffbf99ffffb9ffbff9dg11/bfbf9fbfbfbbg10/",
  "ddffffbf9fff9fffffbdffffffdffffdfffffbffffffbffffbg12/bbffffd9ffdffdfffffdffdfffffdffb",
  "fffbg19/9ffdfd9fffbg24/bbbbffbbfffdfffffffbbffdb9f9fffdfffffffffdffffffbbg11/dfffffdff",
  "fdb9f9fffbg28/"]

/-- Packed bitset 3 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask3 : Nat := sunMask% [
  "fffffffbff9dffffdffffffff9f9ddg11/dfffbfffbfbg11/dddg29/dfbfbg19/bg33/bfbg21/bg20/bbg1",
  "24/bfb9g20/bbfbbg19/bbbbbbg13/bfbfffffffffdg10/bbbbbbg26/bfffffffffbg19/bbg22/bg23/bg1",
  "9/bg19/bfffbbg17/bfffffbg46/bbg31/dffdffffffffdffffffffdfbbbbbbg13/dfffdf9ff9ffdffdfff",
  "ffffbbbb99g16/b9g29/dg14/bfbbg19/dfffffffffbg16/bbg130/bfffffffbg15/dg11/bg29/9g11/9g1",
  "26/dffffddg14/bbfffffdddffffffffb9dg17/dg18/bg15/bfbg142/dg16/bffffbbg15/dffffffff9ffd",
  "g15/dg28/dg13/dffddfdfffddfffdg15/dffddfffffdg147/bg32/ddg40/dff9fbg13/bfffbg11/bg20/b",
  "g56/bg11/bg146/bfbg11/ddffbg19/dffffffdg10/dfffffffffbf99ffff9bg12/bg61/bg21/bfbg41/bg",
  "21/bfffbbg28/bg25/bg23/dfffdffffffffdffdg32/dffdfddg28/bfbbffbbg17/9f9g20/bbg11/dg10/b",
  "9fffffbg28/"]

/-- Packed bitset 4 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask4 : Nat := sunMask% [
  "fffffffbffbg38/bfbg39/bfffffbg40/dffffdfffffffffbfbg31/bfbfbffffffbbfffffbfffbg115/bg4",
  "6/bbbbbbg13/bfbfdg18/bbbbbbg26/bfbg27/bbbg21/bbg22/bfbg24/bg34/bbfffffbg46/bbg43/dffff",
  "ffffbfbbbbbbg13/dfffdfdfb9g13/bbbbbbg15/bf9g44/bfbg20/dfffffffbbbg15/bbbg115/dg14/bfff",
  "fdffffffffdffdffdfffdg11/bg28/d9g10/bbg131/ddg21/dddffffffffbbg37/bg15/bfbg137/dg49/df",
  "fffddg44/dg13/dffddfdfffddg25/dfffdg144/99fbg17/dg56/dff9fbg13/bfffbfffffffbfffbg11/bg",
  "61/bfffbg11/bg161/dffbffbg47/bg134/bfd9g30/bfbffbg18/9g35/bffffbg31/dffdg12/bg19/dffdf",
  "ddg28/bbfbffbbg40/bbg22/bdf9g32/"]

/-- Packed bitset 5 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask5 : Nat := sunMask% [
  "fffffffbg12/bbbg26/bfbg39/bfffffbg55/bfbg31/bfbfbffffff9bfffffbfbfbg114/bbf9g20/bbfbbg",
  "19/bbbbbbg13/bg22/bbbbbbg26/bfbffffbbfbfffbg15/bbbg21/bg23/bfbfffffbg25/bfffffbfffbbg1",
  "6/bbfffffbg46/bbg25/9bbbffdffdffffffffdffffffbbbfbbbbbbg13/dfffdfdff9g13/bbbb99g15/bf9",
  "g29/dg14/bfbg20/dffffffffbbg24/9ffdfdfffffff9fffbffffffb9fdffffffffddfffdg25/9g10/d9fd",
  "fbffffff9ffdg15/dg11/9ffbffff9bf9bf9ffdffdffdfffdg11/bg28/d9g10/99g131/dg15/bbbffffddd",
  "ffffdfffbbbg35/bbg15/bbbg127/dfffffdfffdddffdg43/ddffffddg10/dg30/dffddg12/dffddfdfffd",
  "dg25/dfffdg22/dg121/99fbg14/b9f9fff9f9fbg48/dbf9fbg13/bfffbfffffffbfffbg11/bfbbffbffbg",
  "52/bfffbg11/bfffffbg140/bg14/dffbg26/dg23/dg12/dbfdfd9bg10/bdfdf9f9fdf9ffffffddfffdg25",
  "/dg13/dfbffffff9bbffbfbg15/bffffffffbf99ffffb9ffbff9g18/bfbfbbg18/9fff9fffffbg18/bffff",
  "ffbg17/bbffffdfffdffffffffdffdffffffffbg23/dffdfd9g28/bbfbffbbg11/bbffff9f9g20/bbg17/d",
  "ffffbdg34/"]

/-- Packed bitset 6 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask6 : Nat := sunMask% [
  "ffffffff7f5ff7ff57ffffddfffffff57fd5fdfffdf7f777f7f7fdg14/77dffffffffdfffdffffffff77dd",
  "ff777g13/775f7ff5ff7dg18/dddffd75ff7g25/55ffffddfffdffffff555ffdg122/777f5f5f5g13/5dff",
  "55dd575dg12/7f777g13/7fffff7ff77ffffffdg30/777f7fffff7ff7ff7f77ff7ff7777fffffff77f77f7",
  "7777g13/777ffff7f77g14/77fffff7f7g10/77f7fff7fffff7g11/7g19/7ff7g17/7g20/7ffffffff77ff",
  "ffffff557fdg13/55fd7f5dfdff77ff7fddffff557d5f757ddg13/57fdff5f7dffdffddfffffff55fd5fff",
  "7ffffffffdf5f75g11/5755f5fffffffdddfddffdfdf755fd5fdfffdg19/5ffdg31/dffffd5f7ffffdg10/",
  "55fff5g36/55g10/ddfffdffffffddffffff7g10/5f77ffffffff5df7f755fff7fdf5ff557ffffffdf75df",
  "5ffdf75g13/7fd7dg11/dfffffffff77dg122/5ff75ffdfdfffffff7dff5577ff7ff5d755fddfdffffffff",
  "ddfddg12/7g12/dfffdg16/77g16/7ff7fff7f77f77ffffffff77g10/7f77ff7f7g20/7g17/7fff7g31/df",
  "fffddg17/dfffffdfffdg18/ddffffddg10/dg17/ddfffdfffffff7ff5d777f77f7ffffdff755dfffdd7ff",
  "7f5fff7fdg12/ddffdf77f7g14/77fff7g26/dfffffdfffdfdfffdg13/dfffffdg15/dfdfffffffffdg11/",
  "dg23/77ff5fffffff755f7ff5fff5f777ffdddg27/5557df57f7g16/dfddff77f7fffffff777g21/7fffff",
  "77g10/7fffff777g21/7g24/77g130/dfddffff5ffffff7f7f77ffdffddfffffffddf5dg13/5f7dff7ff7f",
  "fdffddfffffff7f7f7ffff77ffffffd757f5d75ffffddfff777ff755fffdf777ffddfffdfddffdf55g15/5",
  "557ffdg10/dffffff575ffdfff7f7ffffffff5f7g11/5fff5fdfffdf5fdfdg11/dfdfffdfdg13/5fffdf5f",
  "ff5fdg11/5f5fffff7fffffffffdddg11/df7f7fffff5fdf5ffddf7ffdffdfffdfdf7ddf5g13/7ffffffdf",
  "f5fddffdg26/77f7fdffffff7fffff75f55ffffffd75f55dfdfddff5ff577ff5g14/7dfdf57ff7fdfffddg",
  "24/"]

/-- Packed bitset 7 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask7 : Nat := sunMask% [
  "g198/ddfffdg145/dfffdg313/dfffffdffdffffffffdg29/dffdffdffdffdffddfffffffdffdg18/dg11/",
  "dg13/dfffdg37/dg34/dffffddffffffdg10/ddg40/ddg22/dg30/dg17/dg50/dg11/dg131/dg20/dffddf",
  "dffdg38/dg155/dffffddg46/ddffffddg10/dg34/dg12/dfffdddfffddg24/ddffdg164/dfffffdg46/dg",
  "292/dg41/dg24/dg12/dg11/dg10/ddg28/ddg22/dg33/dg13/dg35/dfffdfdfffdg13/dg41/dfffdffdff",
  "fffdg35/dffdfddg69/dg66/"]

/-- Packed bitset 8 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask8 : Nat := sunMask% [
  "b3fff333377f777f773b33b3333b337f777f3f7fbb3b333333f3b3g12/b3333333f33b73f733bfbbfbbbfb",
  "bb33f333fffffff1fff9111179ffffff53711b51191955555d151f99f19119g18/b3333b57f5fd99f99911",
  "19b911111937f3fbg114/91f1f555555f511f11111113111b1ff5557ff11fd9ffffff1111b3g12/9133311",
  "3f13955f55551519111331133f333ffffffd5f3ff1313757f1f15f11317911f1555f757131f9f111315g18",
  "/91133599fbdd11f3153f33b711131533f337ffffffb3f3ff33337b733f7b37337bf33bfb7777ff333ffb7",
  "3337b3333fbg12/b3337b3ff37bf3f3fff333fb33337bf3f37bffffff91f3f9f557ffffffff511333111b1",
  "1d57757f11f9f1113111113b1g12/91733911f31b55f75511139311131373f333fffffff9f3f9f9fbf9f51",
  "f79f9133ff1fb39f5577df11fb9f113b9f113bdg13/393f9f1f339fffffff113f9f313fff3f33bffffff99",
  "f9f1511153511f11f1f113111913ffffff99df99333333g18/91f3331ff31911f1193111911f1115bbfbbb",
  "ffffff91f3ff91f15fd9ff1fdff11f91f95fddfdffd7ffdf91f11ff1f1bg13/91f77f91f11f9ff11fbff3f",
  "fdff11fb7f3fffffffff3fff337ff73fbfffbf3ff3333ff3377ff773fffbb37ff3333ffb3g12/b3ff3377f",
  "f7f33ff3333fffb33fff337ff33ffffff91f3f1111151511f91555557111911555555111f99ff3b33g18/b",
  "b3f3793f11d15f331g12/bbfbbbg12/119171511ff1113f3b11193155d5f5111fb91f1131111fb1g12/991",
  "3f1ffffff11f1b13f33b399f9f9g12/b3fff3111f51511f11191f13111f11dfdfdf511f99111f3f111ff5g",
  "18/11ff3911ff1f111f99111f913bff33ffffff91f1f115315351ff11333333ffffff5575d51f3f9911b1f",
  "11f31b1g12/91bb3111f11933f337ffffff31f153g120/9ff1f77f11735fff3b1f11bf1f39337f7777ffff",
  "ff1f113f3f11b3g12/9f13339ff1bb1ff333ffffffff99bb3ff73bffffffd9f3f1511151d99f9951111351",
  "ddf1555555555fdd51f131551fb1g12/d1133151f919d3f11151199f55111173f3f3g120/dff5f5d91ff1f",
  "fffff9f1df1dd55ff9ffff99b1df1dd5ff7g18/d9f5f99bf5f1999ff19d55f1bbfff3ffffffd3f1f11111f",
  "1d99ff93733f311f9ff5555f5113ff9ffffff3b33g14/9113f155fdfd15f1f11111f11111f133f3f3fffff",
  "ff1fff1333f7f531f11111f1bf11f11dddfdd111ff9ffffff999fb9g12/9f3f3f11ff193fff33111fb3111",
  "f1133ff33ffffff91ffff55ff55591f71311f5f555f55f55f55115fd9131fd1111ff1g12/b33f77f1ff591",
  "1ff51fffffff11ff133ff73ffffffb3fbf79999ddf11f1515191799f99f575555511f9d9111151151b5g12",
  "/9193f511f11d11f915111195ff333733f33fffffff"]

/-- Packed bitset 9 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask9 : Nat := sunMask% [
  "b3fff333377f777f773b33b3333b337f777f3f7fbb3b333333f3b3g12/b3333333f33b73f733bfbbfbbbfb",
  "bb33f333fffffff1fff9111179ffffff53711b51191955555d151f99f19119g18/b3333b57f5fd99f99911",
  "19b911111937f3fbg114/91f1f555555f511f11111113111b1ff5557ff11fd9ffffff1111b3g12/9133311",
  "3f13955f55551519111331133f333ffffffd5f3ff1313757f1f15f11317111f1555f757131f9f111315g18",
  "/91133599fbdd11f3153f33b711131533f337ffffffb3f3ff33337b733f7b37337bf33bfb7777ff333ffb7",
  "3337b3333fbg12/b3337b3ff37bf3f3fff333fb33337bf3f37bffffff91f3f9f557ffffffff511333111b1",
  "1557757f11f9f1113111113b1g12/91733911f31b55f75511139311131373f333fffffff1f3f9f9fbf9f51",
  "f79f9133ff1fb39f5577df11fb9f113b9f113bdg13/393f9f1f339fffffff113f9f313fff3f33bffffff91",
  "f9f1511153511f11f1f113111913ffffff99df99333333g18/91f3331ff31911f1193111911f1115bbfbbb",
  "ffffff91f3ff91f15fd9ff1fdff11f91f95fddfdffd7ffdf91f11ff1f1bg13/91f77f91f11f9ff11fbff3f",
  "fdff11fb7f3fffffffff3fff337ff73fbfffbf3ff3333ff3377ff773fffbb37ff3333ffb3g12/b3ff3377f",
  "f7f33ff3333fffb33fff337ff33ffffff91f3f1111151511f91555557111911555555111f99ff3b33g18/b",
  "b3f3713f11d15f331g12/bbfbbbg12/119171511ff1113f3b11193155d5f5111fb91f1131111fb1g12/991",
  "3f1ffffff11f1b13f33b399f9f9g12/b3fff3111f51511f11191f13111f11dfdfdf511f99111f3f111ff5g",
  "18/11ff3911ff1f111f99111f913bff33ffffff91f1f115315351ff11333333ffffff5575d51f3f9911b1f",
  "11f31b1g12/91bb3111f11933f337ffffff31f153g120/9ff1f77f11735fff3b1f11bf1f39337f7777ffff",
  "ff1f113f3f11b3g12/9f13331ff1bb1ff333ffffffff99bb3ff73bffffffd1f3f1511151d99f9951111351",
  "ddf1555555555fdd51f131551fb1g12/d1133151f91953f11151199f55111173f3f3g120/dff5f5d91ff1f",
  "fffff9f1df1dd55ff9ffff99b1df1dd5ff7g18/d9f5f99bf5f1999ff19d55f1bbfff3ffffffd3f1f11111f",
  "1d99ff93733f311f9ff5555f5113ff9ffffff3b33g14/9113f155fdfd15f1f11111f11111f133f3f3fffff",
  "ff1fff1333f7f531f11111f1bf11f11dddfdd111ff9ffffff999fb9g12/9f3f3f11ff193fff33111fb3111",
  "f1133ff33ffffff91ffff55ff55591f71311f5f555f55f55f55115fd9131fd1111ff1g12/b33f77f1ff591",
  "1ff51fffffff11ff133ff73ffffffb3fbf79999ddf11f1515191799f99f575555511f9d1111151151b5g12",
  "/9193f511f11d11f915111195ff333733f33fffffff"]

/-- Packed bitset 10 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask10 : Nat := sunMask% [
  "fffff3f37f7ff7ff7fff37g10/7f7ffffffffb7773f3f7fbg14/3f33fffffff3fff3fffffbfffffffbff3g",
  "13/b35ffbffffffd37fffffffff575ffd9d9ff9f1fff9g24/57fffdddfffdf3fffb555ffdfffffbg114/9f",
  "f3ffd757g10/b33g14/ddffdffffff33f3bbg12/d1ff3313f73957f775f1f3bb5577f5fbfb3g13/bf737ff",
  "f3f3fff3b3fffffff7ff777bfffbf3f3377g20/3f37bffbg11/7bfff7f77ffff37ffffffbff3ffb3fb7bf3",
  "ff7b37f3g14/bbfffbf7f77f77f3g15/7ff7ffffffff3f3fffff3ff7ff77ffff37bffffff9ff7f9g12/511",
  "33ffffffff77f77f99fff3f135131f3b9g12/957f3b11f31b55f755f5f39b555757fbf333fffffffffbfff",
  "ffffff53f7ff91f3ffffffff55fffff9fbff55ffff9ffbg20/5fb7ffffffff5fbffff7g15/9ffbf1d7f7ff",
  "f9fffbg18/99fff9g24/91fff33ff3fffffffff1f3fbdffffdg12/9ff3ff93ff5ff9ff1fdff33fffffffdd",
  "g10/b1ff5ff7f3bg13/dfff7fffffff9ff31fffffffdff75ffff7g116/bff3f39bdbd9ff9f99d5d77fffff",
  "ff55d755dddfdg25/bbff37b3f3bf95f335g13/bfbbbg14/d779f15ff9f13f3fffffffffd7fdfbbfbbff17",
  "7ff1ffb9g13/91ff3fffffff3f7b1fffffffdfffdg17/7dbdff9f19ff95d5g16/bbffb733fff71fffdg18/",
  "51fff959g10/5f5ffffbfff3g12/977f5ff3ff3db3333fffffffd777d59fbf9db9b3f5bff3bdg12/91bf37",
  "93f7fdb3f337fffffff5f757g120/9fffffff5f7bffffff1f5fbfffffff7f7f77ffffff7f7fff3fffbbg12",
  "/9f5f339fffbbg14/dffffffffbfffffffff3f3g13/bbfbfffffff777ff7ffffff73f3f777ffbg15/bfb37",
  "7fffff3f3bbf3ffbffffffffbf3f3g123/7fdffdffdg13/dd7fffffffffbbg28/9fffffffffdf9fffffdd7",
  "f5fbfff7ffffffdffbf9fffffff99ffb3733fffffffff557ff99bg10/bfbg14/d55fffd7fffd1ff3f1f1ff",
  "fb555ff5fbf3f3g12/bbfffffb1f9fbbffbfffffffdddfdg13/b9ffbg13/9f7f3f19ff1f3fff3ffbffbfdd",
  "5ffffbg10/9g12/d5f7f31g11/5df5799dffbbb9fdb31fffbg12/b33f77f1ff5b11ff73g24/bfffff9ffff",
  "dff3f3dff1f3fffffff5f5f55ff9fbdff5f553ffffdg14/9fff1fff1dg10/9g11/3fffffff"]

/-- Packed bitset 11 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask11 : Nat := sunMask% [
  "ffffffff7f7ff7ff7g28/777f7g18/7f7g44/75g29/dffdf7g28/d7ffffdffffdg207/77f7fff75g139/7f",
  "f7fffff7g26/7ff7f77g20/7g56/5f7g27/5f7g21/5f7fffdffddg15/7g21/5fffffd5f7g20/77ffffdg23",
  "/5g47/dg27/dg33/7g39/7ff5ffdff7ffff7g21/7ff7ff7f7g14/dfff7fffffffdfffdg141/dfdffffffff",
  "dd77g15/dfdg29/7ffffffffdff7dg34/7ffffffff77f7g21/777g36/7g37/5g29/77ffff5g22/d5ffffdd",
  "g21/7g23/dg22/ddg184/7fffffffffdg129/77ffff7g24/7g156/dffdg65/dg17/7g19/ddg51/d55fffdf",
  "ffff7g20/7g24/dg49/dfff7fffff7f7fff7g39/dfff7g19/dfffffffff7g24/dffff5dg44/7dff5f7g25/",
  "7g19/dfffdfff7g31/"]

/-- Packed bitset 12 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask12 : Nat := sunMask% [
  "g144/dffffdg36/ddg479/dg17/dg35/dffdg44/dg59/dg34/dffffdfffffffdg22/ddfffdg24/ddg46/df",
  "ffdffdg16/dg47/dfffdg143/dg23/ddffffdg188/dfffffdg52/ddffffddg45/dg12/dfffdddfffddg24/",
  "ddg148/dg71/dg359/dffffdfffffffdg22/ddg28/ddg56/dg49/dfffffdg35/dg36/dg35/dg40/dg23/df",
  "ffddfffffdg30/dg35/"]

/-- Packed bitset 13 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask13 : Nat := sunMask% [
  "fffffffb7f7ff7ff7fff37g48/37g25/bg29/77g15/bffffdg31/7ffffdg10/bf77ffffffffbg181/3ff37",
  "f7f77ff7f77ff3fbbbf7f7f7fbff3g21/3f3fff3b3g13/bfffbfff7g23/bfbg21/7f7fffff3g236/5fffff",
  "f3f3g17/bff77ffffbffbg20/5g11/dfbg27/7fffffdg22/bdfffdg33/7fffffffff5g28/b3ff5ff9ff9fd",
  "ff77g20/7g22/dfff7fffffff9ffb1g10/77g127/bffffbffffddfff77g43/bfff77fff7ffbfff3g18/bg1",
  "6/7bfb7ffbff7f7g14/bffbfff3ffffbffbbg13/bg11/7f7bg36/df5fffffdg23/7fffff7g22/d5g27/7g1",
  "3/77f5ff3ff3df3333g17/ddfbbbf7fff3bg13/d5ff37g19/7ff7g139/df7g23/7g27/dg28/bg25/bbfbg2",
  "0/3fbf7ffffbg18/7f7fffff7f3bff3ffbffffffffbf3f3g158/bg48/7f7fffff7g19/dfffff73bg15/bg2",
  "8/d57fffdfffffdff3fff3fffff77ff7fbf3f3g20/7fdg53/7fdfffffffff7fffffffff7g28/d7fffbbg16",
  "/b9g11/bfffbg19/dffffbg35/bffffdff7f7fff3f3g17/bg31/dfff5g11/9g11/3fffffff"]

/-- Packed bitset 14 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask14 : Nat := sunMask% [
  "fffffff37f7ff7ff7fffbg28/3g18/bf7g26/bg17/bg10/dbg18/bff9g30/d7fffddffffdfbfffbg11/bg2",
  "30/7fffff3fffffbg21/7f77f7g20/bg18/7g13/7g235/57ffffbbf3g15/bfbff77ffff9ffbg20/dg11/df",
  "bg27/7fffffdfffbg23/9g33/7fffffffff5f7g27/7ff5fffffffdff7g21/7fffff7f3g14/dfff7fffffff",
  "dffb9g149/bbfff77g17/dg29/3ffff7fffffbbg16/bfbg16/7ff9ffffffbf7g15/bfbbff37fff1ffbbg13",
  "/93g13/b9g37/5bffbg25/73fff75g22/ddg27/bg23/dg22/ddg24/ddffffdffffdg146/7f7fffffffdfff",
  "bg19/7f7fff7fffbbg12/dfff3g30/bg25/bbfbg20/3f3ffffffbg20/7fffffffbbffbffbffffffffbf3g1",
  "59/bbg38/dfbg11/bg23/9bffff7bg17/bg27/d5ffffdffffdfffff9f3g11/bf7f3g55/dg16/df7ffffdg4",
  "7/d7fff7g22/bfbbffb7bfffbg13/bbffffdfffffffffbg38/7f3dffbf3g15/bfbfff7fff7g23/dfff5dg1",
  "0/9g19/"]

/-- Packed bitset 15 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask15 : Nat := sunMask% [
  "ffffffbbbg11/bbg26/bbfbg17/bg17/bffbbfffffbg40/dffffd9ffffdfbbbfbg20/bbffffffffd9fbfbf",
  "ffbfbbbbffffffbfbg119/dg42/bbbbbbg13/bfbfdg15/9bbbbbbbbfbffbbg20/bfbfffbbbg13/bfffbfbf",
  "bbbg21/bbffbg15/bfffbfbfffffbfffffffbfffffbffffbfffffbbg17/bg10/bfffffbg35/bfffffbffff",
  "fbffffffbffff9g13/bbbbg14/9ffbfbfbbbbbbbbbbg13/dfffffdfb9g10/b9bbbbbbbg15/bf9fffffffdf",
  "ffdffbfbg14/dffbfffffffffbfbg15/bffffdfbg11/bfbfffffffffbbbfffffffff9fdfbfdfbfdfffdfbf",
  "9g14/d9fffdg25/9fbffbffbffd9f9fbfff9fbbffbg14/9ffbff9bffdff9ffbfdff9bfffffffdffdffdfff",
  "dffffffffbffbg25/dff99g10/bbg126/bffbdd9g21/dddfffffffffbbg28/ddfffffbbg15/bfbg14/bffb",
  "fffffbfbbfbbg13/bffbfffbfbbfbffbbg13/bbg10/bffbbg34/ddfdffffdg53/ddffffddffffffffdg25/",
  "dfbfdff9ff9dg12/dffddfdfff9dfbfbffffbbbg14/dbffdfffffffbfbbffffffffbg124/9ffbg14/9ff9g",
  "50/bffbffdffbfbfffffffffbfffffffbg11/bg11/bfbbffbg19/bffffffbg28/bfffbffffffffbffbg131",
  "/dfffffbg23/dffbffbg47/bg12/dff9f9g12/bfbbg11/dffdffffdg26/bbfdfffdffdff9fffff9fbbfbff",
  "bfffbg13/dg10/dddg53/ddg34/bg12/dffffbbg16/b9ffdfffffffbbfffbg19/dffdffbfffbg13/bg10/b",
  "ffbffbbbfddffffffffbbbg10/dddfdff9dffffffbbfbbg19/bdf99g11/9g19/"]

/-- Packed bitset 16 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask16 : Nat := sunMask% [
  "fffffffbg41/bfbg17/bg21/bfffffbg40/dffffd9ffffdfbfffbg42/bbfffffffffbg162/bbbbbbg13/bf",
  "bg20/bbbbbbfbfffbg20/bfbg19/bfffbfbfbbbg21/bg23/bfbfffffbg18/bfffffbg29/bfffffbg47/bg4",
  "3/dffffbfffbbbbbbbbg13/dfffffdfb9g13/bbbbbbg15/bf9fffffffdfffdg32/bfbg20/dfbg23/bbbfff",
  "ffffff9fdfffffbfdg22/d9fffdg25/9fbg20/bffbg17/bfffffffff9ffbffffdffffffffdffdffdfffdg3",
  "7/dff99g10/bbg126/bffffddg21/dddfffffffffbbg35/bbg15/bfbg127/dg58/ddffffdg42/dfffdg12/",
  "dfffdfdfffddg25/dg148/9ffbg17/dg50/bfffffdffbfbg17/bg11/bg37/bg35/bfffbg11/bg161/dffbg",
  "63/dff9fdg30/dffffdg33/dffdff9g10/bffbfffbg24/ddg54/dg35/bg35/b9g10/bbfffbg19/dffdffbf",
  "ffbg24/bffbffbffffdg21/ddffffffdffffffbfffbg19/bff9bg31/"]

/-- Packed bitset 17 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask17 : Nat := sunMask% [
  "ffffffbbg40/bbfbg38/bbfffffbg40/dfffffdffffffffbfbg21/bfffffffffbfbfbffffffbbfffffffbf",
  "bg162/bbbbbbg13/bfbg20/bbbbbbg26/bfbg27/bbbg21/bbg49/bfffffbg29/bfffffbg47/bg43/dfffff",
  "fffbbbbbbbbg13/dfffffdfb9g13/bbbbbbg17/bfffffffdg36/bfbg20/dfbg23/bbbg127/9ffbfdffdfff",
  "fffffdffdffdfffdg11/bg28/99g10/bbg126/bg27/ddg11/bg35/bbg17/bg127/dg58/ddffffdg42/9ffd",
  "g13/dffddfdfffdfffffffffbg16/dbg10/bg11/bg124/9g17/dg53/bfffffdffffbg17/bg11/bg11/bg61",
  "/bfffbg11/bg164/bffbg47/bg48/dg31/bbfffffdffdff9ffffffffbfbffbfffbg24/dfdg53/ddg34/bg3",
  "6/dffdffffffffbfffbg19/dffdffbfffbg24/bfffffbbg25/dg14/bbfbg20/bdf9g32/"]

/-- Packed bitset 18 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask18 : Nat := sunMask% [
  "fffffffbg41/bfbg17/bg17/bfffbg59/bg24/bbg17/bffbbbffffffbg164/bbbbbbg13/bfbg17/9bbbbbb",
  "bbfbfffbg20/bfbg19/bfffbg27/bg31/bg152/bffbfffffbbbbbbbbg33/bbbbbbbbbg25/dg36/bfbg15/b",
  "ffffdg25/bg129/9ffbfdffdffffffffdffdffffffdg40/bg11/bbg154/dg42/dfffffbg18/bg124/dffdg",
  "64/dfffffffffdg25/dfffdff9ffdg13/dfffdfffff9ffbfbffffbbbg14/dbg22/bg142/dg59/dg22/bg23",
  "/bg25/bg35/bg12/bffbg137/bg26/bffbg47/bg80/bbfffffdffdff9fffffbffffbffbfffbg24/dfdg53/",
  "ddg70/b9g15/bg19/dfffffbg38/dg23/dg17/bg55/"]

/-- Packed bitset 19 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask19 : Nat := sunMask% [
  "fffffffbbg40/bfbg17/bg17/bfffbfffffbg46/bffffdfbfffbg41/bbbbffffffffbg162/bbbbbbg13/bf",
  "bg17/9bbbbbbbbfbfffbg20/bfbg19/bfffbg27/bg19/bg11/bg152/bfffffffffbbbbbbbg33/bbbbbbbbb",
  "g25/dg26/bg11/bg15/bffffdg13/bg11/bbg16/dfbfdfffffffdg15/9fffdg47/bbffbg20/dbffdff9ffb",
  "fdffdg56/dff9dg10/bbg196/ddfffffbg18/bg14/bffbfffffbg19/bffbfffbffffbffbbg13/bg11/bffb",
  "g35/ddfdg64/dfffffffffdg25/dfbfdff9fffdg22/9dfbfbffffbbbg14/dg166/dg59/dg22/bg49/bffff",
  "ffbg28/bg15/bg161/dffbg138/dffdff9g10/bffbfffbg24/dfdg53/ddg47/dg22/b9g10/bbfffbg19/df",
  "ffffbg36/bffdg28/bfffffffbfffbg23/dg11/9g19/"]

/-- Packed bitset 20 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask20 : Nat := sunMask% [
  "g16/7ffff7g18/bffffffff3f3g16/b33g16/bfffbffffffff3g43/bdbff9g27/3fbfff7fffdfffffffbfb",
  "bbbbfffffbfbg124/7ffbbf3bfff77g14/3bffbffffffbbbbbbg13/7fb3bf7f77ff7g10/b3b3bbf3ff7bg2",
  "0/bf3ffff77g17/bg27/bfbg16/bbg10/b3g152/bffbffffbfbbbbbbbg33/bbbbbbbbbfbfbbbg13/bfffff",
  "dg23/dbffff3fffffbffbg14/7bffff5g13/bfffffffffbfbbg14/bfffbddfffdg19/9fff9b7fbfbg27/7g",
  "13/bbffbg21/bffdffbff9fdff7g18/dff7fbg20/97f7ffffffff9ff9dg10/3bff7g130/dfffddfff77g15",
  "/bfbg27/bf7fdff75fbfff3g18/bg14/bff9dfbff9d7g16/b3bfbbbfbbffbbbfbg13/9df3f9ffffff9bf9b",
  "g35/5dddffffffff7g14/dffddg34/7fdfffdfffffdg11/7g15/bf5fffff5dg18/bfbf9df3fbffffbbbg13",
  "/97ff3ddg17/b3f3g138/7bdg23/bfffffbffffbg12/9g11/9fff7g12/bfffffbg43/7ffdff3fffbffbffb",
  "g17/bf7fffff3g11/7fffbf7g130/dbbg21/bffffdg30/dfffff9bg13/7g22/bffbdffffdg20/bg27/9fb3",
  "ffdffdff9ff9fffffbffffbffbfff3g20/dfff5fd7g17/5g34/d5ffffffff7ffffffff7ffffffff7g19/dd",
  "g22/bbfffbffffffbbg16/bffffffdffffbbg17/bg17/bbfddffff7fffff7g14/9bfbffffffffbffbg20/d",
  "ffdg11/9ffffffffbff3fffffff"]

/-- Packed bitset 21 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask21 : Nat := sunMask% [
  "g16/7ffff7g47/3g17/bfffbffffffff3g43/bdfffdg37/dfffffffffbbbbffffffffbg124/7g10/77g14/",
  "7g10/bbbbbbg13/7fbg20/b3b3bbf3ff7bg20/bf3fffff7g17/bg27/bg31/3g152/bffbffffbfbbbbbbbg3",
  "3/bbbbbbbbbg25/dg23/dg11/bffbg14/7bffff5g13/bfffffffffbfbbg19/ddfffdg19/dfffdg48/bffbg",
  "24/dffbffbfdff7g56/dff9dg10/3bff7g134/ddfff77g45/bfffffffdfffffbg18/bg14/bffbfffffbg19",
  "/bffbfffbbfffbffbg16/3fffffffffbfbbg35/ddddffffffff7g53/7fdfffdfffffdg11/7g17/5fffff7g",
  "23/9dfbfbffffbfbg18/dg19/3f3g140/dg59/dg22/bg43/7fffffbfffbffbg22/7fffffbg11/7fffbf7g1",
  "32/bg105/dg55/b3fffffdffdff9g10/bffbfff3g27/7g17/5g35/5g17/7g28/ddg22/bbg10/bbg23/dfff",
  "ffbg36/bffdffff7fffff7g17/bg11/bg23/dg11/bg19/"]

/-- Packed bitset 22 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask22 : Nat := sunMask% [
  "g16/7g32/3f3g35/bfffbg103/bg11/bg138/7g25/bbbbbbg25/7g10/bbbbbbf3ff7bg22/3g83/3g152/bf",
  "ffffffffbbbbbbbg36/bbbbbbg25/dg23/dg14/bg20/5g13/bg11/bg15/bffffddg23/dffffbffbfbg27/7",
  "g13/bbffbg21/bffdffbffbfdg62/9dg10/3bg137/dfffff7g52/75fffffbg18/bg14/bffbfffffff7g16/",
  "b3ffffbfbbffbbffbg26/bfbbg35/dfddg23/dg40/dg37/bf5fffff5g26/bfbffffbbbg38/bfbg138/7bdg",
  "59/dg22/bg43/7fffffbfffbffbg22/7fffff3g15/bf7g132/bg78/7g26/dg62/dffdff9fffffbffffbffb",
  "fff3g20/dfff5fd7g52/d5ffffffff7g17/7g19/ddg22/bbg10/bbg23/dfffffbg17/bg17/bbfdg11/7g14",
  "/dg11/bffbg20/dg14/bg19/"]

/-- Packed bitset 23 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask23 : Nat := sunMask% [
  "g91/bffffffffbg94/bg11/bg126/7g11/7g14/bg10/bbbbbbg36/bbbbbbf3ff7bg93/bg165/bg10/bbbbb",
  "bg36/bbbbbbg25/dg23/dg14/bg20/5g13/bg11/bg20/ddg23/dffffbffbfbg42/bg27/dffbffbfdg26/bg",
  "35/bg11/3bff7g134/dfffff7g53/5fffffbg18/bg14/bffbffbfffdg17/b3ffffbfbbffbbbfbg65/dfddg",
  "64/dfffdg35/5fffff7g26/bfbffffbfbg19/dg17/bbf3g138/7bdg82/bg43/7g35/7g23/7g132/bg101/b",
  "fffdg62/dffdff9fffffbffffbffbfff3g27/7g17/5g35/5g46/ddg22/bbg10/bbg23/dg44/dfffff7ffff",
  "f7g14/dg11/bffbg20/dg14/bg19/"]

/-- Packed bitset 24 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask24 : Nat := sunMask% [
  "g40/bg59/bg45/bff9g59/bg124/7fffff7ffff77g14/7bffbffffffbbbbbbg13/7fffff7ff7g13/b3b3bb",
  "f3ff7g21/bg72/bg11/bg153/bffbffffbfbbbbbbbg36/bbbbbbg25/dg23/dbffff3fffffbffbg14/7ffff",
  "f5g13/bfffffffffbfbg20/ddfffdg19/dfffdb7fbfbg42/bg27/dffbff9fdff7g21/7fbg32/bffbg11/3g",
  "134/dfffddffff7g15/bfbg31/dfffdfbfffbg18/bg14/bff9fffff9g19/bbfbbbfbbffbbbfbg14/df7g48",
  "/ddddg64/dg39/5fffff7g21/bfbdf3ffffffbfbg14/7fffddg17/b3f3g138/7bdg23/bg58/bg43/7fffff",
  "7g29/7g23/7g132/bg57/dfffff9g41/dg56/7ffdffdff9ffdg13/bfff3g45/5g35/5g17/7g29/dg22/bbf",
  "ffbffffffbbg23/dffffbg45/7fffff7g14/dg11/bffbg20/dg14/bg11/3fffffff"]

/-- Packed bitset 25 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask25 : Nat := sunMask% [
  "g13/7ff7ffbb3g18/bfff3bf7ffffbg14/7ff77g15/bfffbfbbff3ff37g12/bfbffbffffff53ffdg13/373",
  "f99g25/7ff7fd7ffffdfffdffffffd373f59fffffbg230/3ff5ff3ffdffbg17/3fffff7ff7g18/dffffddf",
  "ffff9fffffbff3f7bf3ff5fffbg237/57ffffbb3bg15/3fbff33ffff3ffbg20/5g11/5fbfffffffff3f7bg",
  "17/53ddfff9f5f3g14/bdffb937fbfbg27/77ffffffff5f7f73ff715g18/bfff5fdbff9fdff75g19/b7fbg",
  "20/dfff7fffffff9ffb9g10/3g20/bg12/bg22/bffffffbg28/bfffffbbg28/3f3f735f7fddffff5g15/3f",
  "99g26/7f77dfffdfbffbbg16/bbbg14/bf71f97fffffff7g14/b3fbbff3bfff33fbbg13/d7g12/bbffff3b",
  "ffdfffdg20/bfddddbfd9fdff5g20/77fff77g32/df7fffd9753fff7fff7bg12/bf7f5bf3ff3bb3b33g15/",
  "3fddfbbffbff3fbbg12/d7ff7dd7ff5g13/b3f3dg127/7f7f7fffffffdg23/3f3fff7f3fbbg12/dffff7df",
  "ffffdfffbfffffffffbfbbfffffbg16/d7fffffff3bb3g14/77fdff3fbf3ff3fbg15/7ff7f7fffffffb9ff",
  "3fb9ff7f333f3f3f3g126/d9bg57/dfffffdfffffbbfffffdfffdg24/d9bfffffbg15/3b3g27/dd7fffdff",
  "fff9dfbff3bfff7fbbbf97bf3f3g12/7f7fff577g21/75g30/7ffff5g10/77fffff77g21/7ffff5f93ff9b",
  "1g16/317ff9bbbffb733ffbg13/7fff7f5ffffbg12/13ff9g18/bffffdff7f7fffbf1g13/7f3fbfff3fff7",
  "f7g21/dfff5fffffff3fff95ffffff7fff3fffffff"]

/-- Packed bitset 26 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask26 : Nat := sunMask% [
  "g21/bg65/bfffffffffbg21/bffffffd3g18/bff9g30/d7ffffdg22/bg230/3fffff3fffffbg17/bffffff",
  "ff7g39/7g11/bg237/57ffffbbfbg15/bfbff77g28/dg11/dfbfffffffff3g23/dfffbg23/9g33/7ffffff",
  "fff5g32/5g10/7g21/7g26/7g10/bbg141/bffbg10/5g15/bf9g29/7fdfffdffffbbg18/bg14/bf79f9fff",
  "fffff7g15/bfbbff3bfff7g17/d7g12/bbg33/bffdfdbffffdg23/77ffff7g39/bg11/bg16/dg29/ddg24/",
  "dfffffdg151/7f7fffffffdg47/dg15/bg18/bg25/3bfbg17/dff3fbg27/7fffffffbbff3ff9ffffffff3f",
  "3g130/bg57/dfffffdffffffbg35/9g52/ddffffdg12/bg11/bf3f3g20/7g53/7ffffdg47/93ffbf5g21/b",
  "fbbffbf7g17/7fffff5g48/7f7fffbf1g15/bfbfff7g27/dfff5g11/9g11/7fffffff"]

/-- Packed bitset 27 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask27 : Nat := sunMask% [
  "g87/bfffffffffbffbg26/7g16/bfbff9g25/7fffff7g27/bg236/3g29/7g54/bg237/5g24/bfbff77g28/",
  "5g11/5fbfffffffffbffbg18/bddfffdf5f7g15/dfff9g33/7fffffffff5g32/5fdbff9fdff77g20/7g22/",
  "dg11/9ffbdg145/dfffddffff7g15/bfbg27/7f7fdfffdfbfffbg18/bg14/bff9fb7g22/bbfbbff3bfff7g",
  "17/dg13/bbg36/dddfffffdg23/77ffff7g66/7f5ff3ff3ff7f77g15/bfddfbg22/d7ff7ddg161/dg25/7g",
  "21/dg11/dg22/bg46/dff3fbfbg25/7fffffffbbff3ff9ffffffff7f7g128/dfbg57/dfffffdffffffbg34",
  "/dfbg23/bg27/df7fffdfffff9ffbg17/3fbg18/df7g22/dg35/dg47/dfffffdg16/bbfffbg31/dffffbg4",
  "0/dff7f7fffff7g15/bfbg31/dfffdg11/9g11/3fffffff"]

/-- Packed bitset 28 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask28 : Nat := sunMask% [
  "g40/bg86/7g16/b7fff9g25/7fffff7g27/bg309/bg11/bg237/7fffffff3g21/3fffff7g23/5g13/bffff",
  "fffffbf7g18/5g10/bg15/dffbfb7fbg30/7g41/dffbffbfdff7g21/7fbg20/dg11/9ffbg156/7g17/bbg2",
  "8/7fffffdfbfffbg18/bg17/9fbg26/bbfffbfff7g17/dg50/ddg76/dg29/5ff3ff3g24/dfbg22/d7ff7dd",
  "g161/dg23/bg23/dg11/dg22/bg25/bff3g14/7fffff3fffbg25/7ffffffffbfffffbffffffff7g131/bg5",
  "8/dfffffdg95/dfffffdfffff9g20/3fbg19/7g23/5g35/5g47/bfffbbg30/7g17/7fffff5g50/7fffff3g",
  "17/bg31/dg15/bg11/7fffffff"]

/-- Packed bitset 29 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask29 : Nat := sunMask% [
  "g21/bg23/bg41/bg31/bfffffffbg20/99g28/7g18/dg11/bg236/7g72/3g11/bg238/7ffffbf3bg50/dg1",
  "1/dfbfffffffffbf7g18/5ffffffffdf3g18/bffffbg39/dg32/5g10/7g59/bg142/7f7g11/5g17/bbg26/",
  "7f7fffffdffffbbg18/bg16/79ff7fffffff7g17/bbfffbg21/d7g18/3g31/dfffffbfdff5g66/9g10/7bg",
  "16/dfffffbg23/ddfbg27/dg245/bg16/dffffffffbff3g20/bg38/bg14/bg131/bg107/bg53/dg31/3fbg",
  "79/dg45/dfb7ffbfdg23/bfffbg25/dg48/7f7fffff3g17/bg59/7fffffff"]

/-- Packed bitset 30 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask30 : Nat := sunMask% [
  "fffffffc0fffdd9ff94e02ff5d13f76c02ffec8af84f82f04ffff2fffffffef3f2cc1ff0cc03f04c02f04f",
  "02f8ffffff4c0ff26f62f2ffffff6e1f02ce8f8f4e0f4f4f0f8f6e0f0fee8f89ffffff6eff22fffffffeff",
  "22ce0f20ce1ff0ce4f44fe9f08ffffff4e0fa24f0f02ffffff6cff4fcf8a884f464f4d4202ec9aafecaa88",
  "4d82424cf202fffffffef222cc4220cc0300cd9a88ce8a88ffffffccff226f2222ffffff7fffc4cffa884f",
  "f20f4ff2026ff60feffa98fff2404ff20ag12/cff221eff3234ff6444ff208ffffff4ff62ffff6f4ffffff",
  "6c0fa0dd9ff96e0a8f4d02826c028feeeaaf4d82c04cf382fffffffeffa2ce03a0cf8b884c1ff06c22faff",
  "ffff4c42a2cd0a80ffffff6f3f22efbaaa7ff33f6f32e26f3b2ffffeeeffb2626ff22g11/62ef3262ff3f3",
  "26f32667f333bffffff6f322a7ff22ag121/eafae6e122f6f22266c060fec8a8c6d82444cf206fffffffef",
  "226ce46f4cc0304ffffffcc8a8dffffff4f0f2fcd8a8cffffff7f5f55fd9b9b7f13ff7f13137f333ffddb9",
  "97d9359g15/333ffffffffb3337d575ffddfddffffff7f3333fd9b99ffffff6ccf00ffffff4ec6ff4d820f",
  "6ea22fffffffefaf666ef2a2fffffffef323dff775cc8bc84c82004c830ag12/6d8200ffffff6f2f2fffff",
  "ff7e322f6f22236e623feebaab6faf676ef22ffffffffef22bee7667ee6363feaafb6e26abffffff6e2223",
  "ef23f3ffffff7d1f1fdd9b9fff131f5d1b1f7d131ffd9b9fffffff5df31g10/bbffd933fdd131fff333f5d",
  "575fffffff5d133f5d131ffffffffc0f00fc8a8fff020ffd0206fe820ffc8a9afda240fcff02g13/c1220f",
  "f0308fc0312ff0249fffffffcf222fd1319ffffffec9ff8dd9bd94e035f4d0a5f6c025fec8ad8cd82505df",
  "3f3fffffffef2f2fc0274cc03d85df3514e0258ffffff4cf27a4f0250ffffff6c6f5eceaab85f331f4d221",
  "a6fa21fefaadc4daf594cfa3afffffffefabaee223acc2318cc2318ccfa9g13/4d221bg114/6f0f21fffff",
  "fcf8eafffffff6f272fffffff4f87617ff7bbfffffffffe27cf0625ff67f3ff8ff94f06e9ffffff6f062b4",
  "f0621ffffff6f2f2fccfbff4e0f0ffd47ff7e232fec8b8f6d834f4ef32g10/32feea3ffcc4f4ffd030f4e0",
  "31fffffff4c037fcd8bcffffffffe6f26dc8f8cde0f0fdd8f03fc6f4ffebfaadd8f40dcff12fffffffeff3",
  "2dc1f21dccf45fc0f00dc0f0affffffdc0f32dd0f00g12/cc8af8ffffffcf8afaec8affffffffcd8af8cff",
  "efefffffffffafaddfbf9cf8bf8cccefccc8affffffffcc8afacd8af8g12/cc8ac8fe0f4f4d0f42ec024fe",
  "eaaefcd8ac8g18/cc4664cc8bc84c06405c0a4cffffff4c0262g12/6c0f0fcc9a8f6eff2f4d020f6ccecfe",
  "c8a8ffdf24f4cf28ffffffffef22fcc022fed1b0f5df31f4e030fffffffccf66f4d0a2fffffff6e0f01cd8",
  "fa86ef32ffffffffc030fec8ba8cd8fc94efb0afffffffff722cc8ba8fc03044c23084c0308ffffff4c032",
  "24f0f20ffffff7f6f04ff8a8c5f0a0fffffff7f024fffbaaf5f82645ff24efffffffff22fdf8aacdf135d5",
  "f028c5f830cffffff5f02265f8205"]

/-- Packed bitset 31 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask31 : Nat := sunMask% [
  "fffffffc0fffdd9bf94e02ff5d13f76c02ffec8af84f82f04ffff2fffffffef3f2cc1ff0cc03f04c02f04f",
  "02f8ffffff4c0ff26f22f2ffffff6e1f02ce8f8f4e0f0f4f0f0f6e0f0fee8f89ffffff6eff22fffffffeff",
  "22ce0f20ce1ff04e4f44fe1f08ffffff4e0f224f0f02ffffff6cff4fcf8a884f464f4d0202ec9aafecaa88",
  "4d82424cf202fffffffef222cc0220cc0300cd9a88ce8a88ffffff4cff226f2222ffffff7fff44cffa884f",
  "f20f4ff2026ff20feffa98fff2404ff202g12/cff221eff3234ff6444ff208ffffff4ff22ffff2f4ffffff",
  "6c0fa0dd9bf96e028f4d02826c028feeaaaf4d82c04cf382fffffffeffa2ce03a0cf8b884c1ff06c22faff",
  "ffff4c02a24d0280ffffff6f3f22efbaaa7ff33f6f32226f332ffffeeeffb2626ff22g11/62ef3262ff3f3",
  "26f32667f333bffffff6f32227ff222g121/eafae6e122f6f22266c020fec8a8c6d82444cf206fffffffef",
  "226ce46f4cc0304ffffffcc8a8dffffff4f0f2fcd8a8cffffff7f5f55fd9b9b7f13ff7f13137f333ffd9b9",
  "97d9351g15/333ffffffff33337d575ffddfddffffff7f3333fd9b99ffffff6c8f00ffffff4ec6ff4d820f",
  "6ea22fffffff6faf666ef222fffffffef323dff775cc8bc84c82004c830ag12/6d8200ffffff6f2f2fffff",
  "ff7e322f6f22236e223feebaab6faf676ef22ffffffffef223ee7667ee2363feaafb6e222bffffff6e2223",
  "6f23f3ffffff7d1f1fdd9b9fff131f5d131f7d131ffd9b9fffffff5df31g10/bbffd133fdd131f7f333f5d",
  "575fffffff5d133f5d131ffffffffc0f00fc8a8fff020ffd0206fe020ffc8a9afda240fcff02g13/c1220f",
  "f0300fc0312ff0249fffffffcf222fd1311ffffffec9ff8dd9bd94e035f4d025f6c025fec8ad84d82505df",
  "3f3fffffffef2f2fc0274cc03505df3514e0258ffffff4cf2724f0250ffffff6c6f5eceaab85f331f4d221",
  "a6f221fefaa9c4daf594cf23afffffffefabaee223acc23184c2318ccfa9g13/4d221bg114/6f0f21fffff",
  "fcf8eafffffff6f272fffffff4f87617ff733fffffffff627cf0625ff27f3ff8ff94f0669ffffff6f06234",
  "f0621ffffff6f2f2fccfbff4e0f0ffd47ff7e232fec8b8f6d834f4ef32g10/32fee23ffcc4f4ffd030f4e0",
  "31fffffff4c037fcd8bcffffffffe2f26dc8f8cde0f0fdd0f03fc6f4ffebfaadd8f40dcff12fffffffeff3",
  "2dc1f21dc4f45fc0f00dc0f0affffffdc0f32dd0f00g12/cc8af8ffffffcf8afaec8affffffffcd8af8cff",
  "efefffffffffafaddfbf9cf8bf8cccefccc8affffffffcc8afacd8af8g12/cc8ac8fe0f4f4d0f426c024fe",
  "eaaefcd8ac8g18/cc4664cc8bc84c02405c024cffffff4c0262g12/6c0f0fcc9a8f6eff2f4d020f6c464fe",
  "c8a8ffdf24f4cf20ffffffffef22fcc022fed130f5df31f4e030fffffff4cf66f4d022fffffff6e0f01cd8",
  "fa86ef32ffffffffc030fec8ba8cd8fc94ef302fffffffff322cc8ba8fc03044c23004c0308ffffff4c032",
  "24f0f20ffffff7f2f04ff8a8c5f020fffffff7f020fffbaaf5f82645ff246fffffffff22fdf8aacdf13555",
  "f02045f030cffffff5f02265f0205"]

/-- Packed bitset 32 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask32 : Nat := sunMask% [
  "g20/bg12/7ffffffff7ffff77ffff3g14/7g11/7ff7fffffbg11/b7f7fffffffff7fff7fdf9fffffffffdf",
  "ff9fffffffff9f99ffffff7fff3bg18/df9ffddf5ffdff9f19ffffffff9ffbg18/efceff6fc6fffdffdfff",
  "fefffffede7dd7ff6ef656fffffffff677fe4fffeccfdefddffffecefffffffffcfffe6fe77g13/effafbc",
  "fffffcffafbfffeg12/ddg18/cfffffefffffcffefdfffbbbfffffffffeg16/efffff9ffffffbffff8edff",
  "f32ffffeaffffdfdfffffdg15/6fffff8fdfffffffff22g16/0fdg15/bbfbfff3fffffbfbffbbg11/7ffff",
  "fbbg12/bg14/7ff7g145/ebfffefdeffefbabfffbeg17/adg10/afffffffffcdfdffffffffd9a9dg13/d9f",
  "9g15/bbg10/bbg11/bfdfff7g28/b3f7fffffffdg13/7ffffbg13/7ffffffffec6ffff9e9fffbg13/77fef",
  "6f2fffffffff333ffffffff8bdfffcffdg20/871g115/7ddf7fdd9bffff93ffdd9bg10/9b9fffffff5ff31",
  "g10/bbfffffbfdd9f9ffffffffdd75ffffffffd9fff7f979fffffffffdf5ffe8affffd7g10/baffff8a9bf",
  "ff755ffff13g13/edfffff935dfe5ff7g13/effffff1f1fffffffecdfffdd9bfbfffffffd8affff32ffffb",
  "afbfddff7fff3fffffffffef3f7fe6fffcd8fff5dfff7g13/ef2fb6f17ffffffffecefdfeefefeffbbg11/",
  "affeffedcfdffddcffabag12/efefbfddffddcdeffdfcffdg13/edaf9g115/7f4fffffffffdfceg10/77g3",
  "0/77dfcfffffeg23/57ff7ff77g19/deaffffdefffff3fffffffff7df75f4ef37g10/b7fffffffcfef5fff",
  "fffffefbdffffffffc3fffedafdffffffffeff7fdcfffffeffffddff9g11/bffdff5fdeff1ffffffffeff3",
  "fdeffbffcff5ffcfffffcff1ffffffffcffffffff3g121/dcag11/8ffffff2ffefbag26/eecfffdf9bdf6f",
  "eefffc8a5fffffffffb6g14/7c5ffffcfefffefffffffbfffffeffefeaffffffffcefag14/ee6fffffdfff",
  "fdffffff4g10/cfeg16/4f5fdd8ffc7eg12/bffffffffefdffddfeff9eg10/3fffefbffc8f1f7c6ffdfc0f",
  "3ffffffffebffe7fff3fffffffffefffffbffeffbg11/bfffffbg14/eg26/efffffag11/bffeffafff"]

/-- Packed bitset 33 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask33 : Nat := sunMask% [
  "g42/7ffff77g107/7g74/efffff7g41/6f7fefffffffffeg267/7g23/7g37/7g285/7g29/7f7g51/7fffff",
  "eg35/7g273/efeg29/7g29/7fffefff7g30/eeg19/eg23/7fffffffffef7fffeffffefffff7g35/eeffffe",
  "efefeg21/efeffffffeffefeg12/eg155/7g143/7ff7fffeg22/eg264/eg52/eeg10/6g44/eg23/effffff",
  "ffeffeg14/eg59/7g30/eg23/effff7eg45/eg35/eg54/"]

/-- Packed bitset 34 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask34 : Nat := sunMask% [
  "g42/7ffff77ffffbg14/7g11/7ff7g17/bg12/7fff7fffbg23/bfbbg10/3bg20/bfffff7g17/bffbg18/ef",
  "eeff6fe6g19/e7ff7ff6ef6feg14/6fffeffffefffffffeeefffffffffefffeg18/effaffefffffeffag38",
  "/efffffefffffeffeg148/bffffff3fffffbg17/7ffffffbg27/7ff7g146/bg11/bbbg94/bg29/7g28/b3f",
  "7g21/7g27/ee6fffffebg17/7ffefffbg20/eg161/b3ffffbg11/bfbg10/33g17/bfffbfbg21/bg19/7ffe",
  "eag22/affbfff77fffff3bg20/b37ffe7ff7g13/eg16/eeffffffbg36/7g22/ag22/ef6g14/eeffffeefef",
  "eg23/effffffeffefeg12/eg18/eg136/7feg11/eeg46/efffffeg23/77g27/eafffffeg15/7ff7fffffbg",
  "20/efeg10/eg11/e3g239/bg11/bg11/bg35/bbff7g20/7g14/7f7ffffffeg11/bg10/eg12/bg14/efeg17",
  "/6g29/6f7fffafff7eg29/effbg15/efbffeaf3f7efffffeeg29/efffffbffeffbg17/bg14/eg26/eg17/b",
  "ffeffffff"]

/-- Packed bitset 35 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask35 : Nat := sunMask% [
  "g47/7fffffbg14/7g20/bg11/bg18/dg11/dfffdfffffffff9f99g10/bbg18/df9ffddfdffdff9fb9g11/b",
  "g27/7ffffffdg16/7fffff7dg15/7g272/bg14/bg19/bg12/bg163/effffeffefffffeffffbeg29/bfffff",
  "ffffcg11/d9abg60/dfff7g28/b3f7fffffffdg13/7g18/7ffffffffef6g24/77fef6fefffffffff337fff",
  "ffffffbg150/7g10/7fffdg12/bf9g29/bffdbf9ffffffffdg11/dg18/df5ffeefffffdg11/beffff8f9bf",
  "ff75fffff9bg13/edfffffd75dffdg16/eg16/efdfffddg29/ddff7g13/efff7fe6fffdd9ffffdg21/bg12",
  "/efffdffefffeg15/effffffdcfffffdcffefeg12/efffffdfffddfffffdg140/4fffffffffdfcg43/77df",
  "cg58/eaffffdefffff3g10/df7dfcff7g11/bffffffffcg12/effdffffffffcg238/ddg12/dffffff3g34/",
  "dfffdf9bdffffffffd9fdg10/7g16/5ffffcg19/effffefffffffffcefag14/ee6fffffdg11/4g10/cfeg1",
  "6/4f5fddeg17/bffffffffefdffddffffdeg10/3fffefbffd9f1ffdfffdg41/effbg11/bg20/eg32/ag14/",
  "effffff"]

/-- Packed bitset 36 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask36 : Nat := sunMask% [
  "g47/7fffff7g66/dg11/dg16/dg36/dffffdfffffdg39/7fffdg25/7g11/777g13/dg17/dfffffff77g142",
  "/7g53/7g103/7g235/dg49/7g29/7f7g21/7g27/ef6fffffeg18/7ffef7f6fffffffff7f7g39/77g119/7g",
  "14/dg59/dg11/dg20/7ffefffffff7g23/77g20/efffffff77ffefff7g22/7fffffffefffffddg19/effff",
  "fffffdfffffff7fffffffffef7fffeg11/dg19/7ffeff7ffffffffeffffffefffeg15/efffffefcfffffdc",
  "ffefeg12/eg167/dffeg11/7g30/77dg38/77g20/efffffdg17/df77fdg15/7fffffffefff7ffffffffeg1",
  "6/eg15/7fdcfffffeffffddg17/dff7fdeg11/effffdefffffefffffcfffffcg11/dg131/dg19/7g51/dg1",
  "3/7g21/dg19/efffffeffffffffcffeg14/eg12/dg17/dg135/eg35/eg54/"]

/-- Packed bitset 37 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask37 : Nat := sunMask% [
  "ffffffff7g11/bg11/3g12/7f7fffffbg14/3fffffbffffffff3fffffbg11/3g12/6e5f5fcf8fbffeff5ff",
  "fffff6f4fffef9f99g30/ce9ff8deffdcfe9fbaffffffffbffbg18/cfcfde4fc6df4ff6d6eedeffefeffe7",
  "fd7d74ef6deg13/e4fffcfcffecffedfcecedefffffffefff6g12/7fffdfefffbacffa9f4ffa16eff6g11/",
  "7d5g18/dfffbfeff7335ffe54cff39ag10/bg121/ef7f7fefbfba7ff33ffff2f2effbg11/77f6ff23g13/e",
  "f3g12/a76g14/b2bag127/ebfbf6e9e3f6fba3f6e3effef9fbf7ddf7f4cff3g20/cfb3fffffffcc9ag26/7",
  "f7ffffdbffbffffff7ff3f3g11/97ff7fdg26/b3f3fffffffdg13/3f3g16/5ffffffffef6fffdfb1ffef2g",
  "12/77fef2beg27/a14g138/7fff7fdd9f9fff931f7d9bff7d93ffff9f9g29/bfdd9f9ffffb3fddd7g10/b3",
  "bg15/cf5ffccf9fffff7ffd8397ff86ffffafbbfdf755fcff1bg13/c9fbfffc75dffff13ff57dffffffffe",
  "ffb3g12/eedfffdd9ffbg25/ddfff5dfffbg18/dd8ff87dg17/efffag12/eeefdfceeffcffffffffeedeef",
  "ffffefffdcfdfffdcffefeg12/eeffffddffddccffdccdffdg133/7f4f7fffffffdf8fbfffffff7f2g19/b",
  "bg12/df0fbfffeffbffffffff0ffbffffffffbffbg24/de8fdffdc7ff7e2fffffffff7dd7ff4ff3g20/ccc",
  "ffffdfbdffe8fdffffffffeag129/cfeffcffffffcfcaffeeeag14/cg17/ddffffcf8ffeccfffcdd9g10/e",
  "affeg18/dd9fdfffffff5dff5ffdd3ffffbg27/dddfffdd9bdf7fff7fdd9fdg10/7g14/6e4f7fceff9ffef",
  "fbf6f8f1f6cdfffef8f9fffffffccff9g13/ce0fbffd9f1f5fff1fce0f9ffffffffeg22/cd8fb87ef33fff",
  "fffffc93ffefcff8fdffddeefb9ag12/efafbffcf3144cfb18dc8b9g27/efffff8f9cffaa3fffffff7f02f",
  "fffbfbfffd77f5ff25eg14/8fffdfd35ddffa9cdfc39effffffffa2beffffff"]

/-- Packed bitset 38 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask38 : Nat := sunMask% [
  "g20/bg24/7f7fffffbg14/7g14/7g17/bg12/6eff7fefag23/bfbbg30/eefffefeg18/bffbg18/efeffe7f",
  "f7g14/efeffe7ff7ff6ef6feg14/6fffeg12/eeefefffffffefffeg33/abg43/effffffffeg148/bffeg11",
  "/eg22/bg30/7g14/bg130/ebfff7fffffefbabg13/7fff7fffff7g20/efbbg10/eg28/7g18/bg13/bfff7g",
  "29/3f7g21/3fbg27/7ffffffbg17/77fef2g29/eg154/b3ffffbg11/bfbg29/bfffffbg10/7g10/bg17/ef",
  "7ffeeg23/afbbfff777ffff3bg13/efffffff77ffffff7g13/eg17/effffffbg82/eg16/eefffffefffeg1",
  "8/effffeffffffeffefeg12/eg155/7feg77/7g41/bfffffeg15/7fffff6ff3g20/eg12/eg11/eag239/bg",
  "23/bg36/bff7g20/7g14/7f7f7feg13/bfbfffffffefafbg11/bg13/eeefbfffff3fffffffff6g10/eg24/",
  "affe7g22/efffffffeffbeg14/efbffeff3f7efffffeeg29/efffffbfffffbbg16/bg12/afeg14/eg12/ef",
  "fffeffeffffffffaefeffffff"]

/-- Packed bitset 39 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask39 : Nat := sunMask% [
  "ffffffff7g36/7f7g20/7g14/7g62/dffdg30/dffffddffffdg142/dg11/dfffff57g36/dffffffff7777f",
  "ff55fff7g138/7fffffff7g27/7f7g33/7g153/df7g20/ddffffdg23/dff7ffffffffdg30/7ffffdg15/7g",
  "45/7fffffffffdg32/dg10/7fffdffdg17/7ffff7g30/5g153/d75f7ddg11/dfdg41/7g35/7g34/77g35/7",
  "7g32/dffffddg28/ddfffddg22/ddfffdfdg45/dg22/ddfdfffddg23/ddfffdg146/5f7fffffffffdg45/d",
  "f5g81/7fffff7ff7g181/dg103/ddfffffffff5g41/dddfffdfffff7ffffffdg13/7g24/dfffffffffdf5g",
  "39/dfffffff7f7fff7g38/ddfff7g19/dffffdg29/dfff75dg45/dg26/dfffdg19/dfffdffffddfffddfff",
  "fdg19/"]

/-- Packed bitset 40 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask40 : Nat := sunMask% [
  "g20/bg24/7f7g20/3g32/7g44/9ff9g30/dffffddffffdfffffbg11/bg340/7ffffffb7fff7g23/7g54/bg",
  "134/bf3g15/9fbffffffffdffbg20/dfb3ffffffffdfbg26/7ffffffdfffbg23/97ff7g29/3fffffffffdg",
  "13/bfbg16/7g10/7g24/7ffff3g29/b9g149/bffff75g15/bf9g29/bfffffbffffbbg16/3g16/df5ffdfff",
  "fffff7g15/bfbbfff77ffdffbbg13/d9g13/9bg32/dfffddfffbg30/5dfffbg23/bfdg21/bg16/dg29/ddf",
  "fffffdg23/ddfffdg144/7f5f7fffffffdfdfbg29/bbg12/df5fbg30/bg26/bg21/7fffff5g23/dfffffff",
  "fbdfffffdg139/dg35/dg23/dfffffdffffdfdg34/ddg52/dddfffddg25/7g20/dg35/ddg16/df1ffffdg4",
  "6/ddfffb7g22/bg26/bffffdfffffffffbg40/bfffbf3g15/bfbfffffff5g23/dfff5g11/9g19/"]

/-- Packed bitset 41 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask41 : Nat := sunMask% [
  "g20/bg11/bg12/7f7g20/3fffffbg39/efffffcfefffffff7g15/9f99g30/ce9ff8defffcffdg14/bg18/d",
  "fffffdff7dfdff7d7g15/7f7dff7dg15/7fffdfffffdfffffffffdg252/affff7ffffff6g16/7g36/eg17/",
  "ag127/effffefbe3feffe7fff3effefbfbg32/cfb3ffffffffddeg28/7ffffffffbfffffffff7f7g11/9ff",
  "f7fdg26/b3f3fffffffdg13/bfbg16/7ffffffffef6g24/77fef2feg27/efcg142/7ffdff9ffff31ffdfff",
  "fffb3ffffbf9g29/bfddbf9ffffffffdg30/df5ffeeg17/9effffafbbfff755ffffbbg13/e9g28/eg16/ef",
  "dfffddg29/ddfffddg22/dd8ff9fdg21/bg12/efefdffefffeg18/efffdcfffffdcffefeg12/efffffdfff",
  "dddefffcg140/4fffffffffdf8fbfffffffff3g19/bbg12/df8fbfffeffbg23/bg25/eaffffdcfffff3g10",
  "/dd7ffcff3g20/cccg10/effdffffffffeg238/ddg10/dfffffffd3ffffbg29/dfffdd9bfffffffffddg12",
  "/7g16/5fffcefffffeffffffdfffffdfffefafffffffffccg16/ef0ffffd9g11/5g10/eg22/ddeffefffbg",
  "10/9ffffffffcfdfffdfffffeg14/effffdf7fffdfffcg40/beffbfbfffffffffbfffffbfbg12/eg29/eff",
  "fffeg11/effffff"]

/-- Packed bitset 42 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask42 : Nat := sunMask% [
  "g20/aag10/abffffeffeffaafefffffeg11/efffffeffabfeffeafffffafeg28/ebffefffffff4ffffffff",
  "fcfffff8f89g28/6fff1ff9ffcfedffffedg11/bffbfbg17/bbfff7dfffffffffbbg10/b3d3fdf7f7g13/d",
  "7ff5fdf391fdfbb9ffff99g11/bfff7bg117/affefdffffff9g23/c6f4g17/6ffcffcff8ffcfddffcfff2f",
  "eg26/3f7ffffffbffff7g21/bg19/73ff7f7g29/7bffff7g123/efffffb2bfffffffffefffff9fbfff8aff",
  "fff7g11/3fffffffffd233ffffffffdfag12/7g15/5f5dfdffdbfff3g11/bffffdfb9ffd3f9g15/333ffff",
  "fffff3f3fffffffdg13/bfbffffbg11/6efffffffff6g24/e6fff6f6fffffffff337ffff7g10/aacg21/77",
  "g11/eg11/ag23/efffffeg11/afffffeg29/eg15/3f7g11/5fffffffffbbffffbf9g26/dff7fff3b9ffffb",
  "bffdg14/7g17/59fdfffffff64g17/9bfff2cffdfff7g13/dffeg10/bbbfff2cg10/26bffff3fffffffff9",
  "ffcfdffdfffcf5g21/8ffffdfff7g11/afdff7fffaffafdfffdffffd8g10/7affff7fffffffffefdeffffb",
  "affbbbfffffffffabffffffdcffaff9fffefeg20/effcg26/bfbg117/0f6bffffffff8fafffffffffag31/",
  "37ff4f67ffefffffcffbffffebg11/bff3g13/7fffffffffaf2fffffffffabg10/83efffffeg10/33fffef",
  "fffd4ffffffbafffffdg10/3ffffbg143/8bg10/dffdfffefefffffffffbfeffffffffdffcffcefcfdg18/",
  "bg16/dfffbg15/bg33/ddff7g11/bg15/3fbg14/0ffffdg18/dfffff8g10/dg17/d4ffffd1g44/dfdeffaf",
  "ffbg10/8ffffffff8ffaff9fffffeg14/effffdf7fffdfbf8g35/effefaeffaf2g15/bfaffffff7ffffeeg",
  "20/3f7fffffafffffaeg10/7fffbfff"]

/-- Packed bitset 43 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask43 : Nat := sunMask% [
  "g20/bg11/bg41/bg47/eg23/9f99g32/3ffbffcffdfffffdg11/bg27/7g27/df7f7g14/7g10/dg144/afff",
  "fdffffff9g23/dg23/efffffag12/2g37/bg82/7bg134/b2bg15/bfbg10/7g22/bb3ffffffffdfag12/7g1",
  "5/7f5fffffdg23/bg34/3fffffffffdg13/bg18/7g10/6g29/6f6g27/abg141/3f7g11/7fffffffffbbfff",
  "fbf9g33/bbbffffbbffdg14/7g17/5ffdg26/9bffffdffdfff7g27/bbbfff2g12/7g15/dffffdg30/dffff",
  "dg24/affafdg21/ag14/efdffffffeg14/efffffffdcfffffdfffefeg20/effeg146/0g11/9fbfffffffff",
  "ag35/6fffffeg14/bg11/bg16/7fffffffffag11/abg10/dg204/bg17/efeg29/cg37/dg19/bg34/dg30/7",
  "g16/8ffffdg18/dfffff8g10/dg18/4fffff3g46/deffefffbg10/9ffffffffcfffffdfffffeg14/efffff",
  "f7fffdfbfcg40/beffbfbg15/bfbg12/eg20/3g14/eg18/"]

/-- Packed bitset 44 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask44 : Nat := sunMask% [
  "g20/bg98/bg10/dg15/bf99g35/dfffffdg17/bg230/affeffffffffbg47/effffffffefffffefff6g256/",
  "b2bg15/bfbg32/df77ffffffffdfag30/5dfdffdbg22/b9g33/7fffffffffdg13/bfbg16/7g10/7g29/7g1",
  "8/7g10/bbg141/3f7g11/5g15/bf9g29/7fffffdffffbbg17/7g17/79fdffffffff7g17/bbfffffffdg17/",
  "dg13/bbbfff3g28/bffcfdg35/dg27/eg11/ag11/bg14/efdefffffeg22/dcfffffffffefeg23/cg146/2f",
  "7bg56/7f7g12/bfffffbg11/bg26/ag60/bffffffdg10/3g169/eg23/efffffdg37/dg53/dg15/bg15/7fb",
  "g14/6g29/eg10/dg18/6ffffdg45/dfdfffag23/9g11/eg14/effffdfffffffffag35/effffbeffaf3g15/",
  "bfbg12/eg22/7g11/beg10/7fffffff"]

/-- Packed bitset 45 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask45 : Nat := sunMask% [
  "g20/abg16/effeffbafefffffeg17/efffffffffafffffafeg29/bg26/bf99g28/7g18/dg11/bg230/bffe",
  "ffffffffbg24/efeg39/2g256/b3bg15/bfbg10/7g33/dfag30/5g10/3g18/bffffbg39/dg13/bg18/7eff",
  "fffffff7g25/efff7f6g27/bg142/3f7g11/5g15/bf9g29/7g10/bbg17/7g17/79g10/7g22/afffdfff7g1",
  "3/dg19/2g28/bffeg32/effffdg39/ag10/7bg14/efdeffffbaffbbbg17/dcffaffbfffefeg170/affbg58",
  "/77g17/bg11/bg16/7fffffffffaf3g246/eg121/dg31/3fbg14/6g29/eg10/dg18/6g50/dfffffag26/af",
  "fbfffffeg14/eg50/effffbfffbfbg15/bfbg12/eg35/eg18/"]

/-- Packed bitset 46 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask46 : Nat := sunMask% [
  "g20/bg125/bf99g38/dffdfffffdg11/bg22/bbg31/dg18/7ffffffff7g11/9g11/bg122/bg11/9g47/dg5",
  "6/bg46/73g35/bg134/bfbg15/bfbg35/7ffffffffdg30/7f5g29/bg44/dg32/6g42/6g10/77g158/3f7g1",
  "1/7g15/bfbg41/bg17/7g17/7g11/6g26/dg20/eg29/6g15/9g40/dg15/eg11/eg11/eg10/7ag16/dfffff",
  "feffbfbg17/dcg11/eg23/eg146/9fefffffffff9fag41/37ff7g14/bfffffbg11/bg16/7fffffffffbf6g",
  "29/eg11/7g204/eg11/eg17/cfdg90/dg14/bg17/bg55/dg18/5g56/bg23/eg11/eg29/ag40/aeffffbg17",
  "/ag11/eeg28/affffffeg18/"]

/-- Packed bitset 47 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask47 : Nat := sunMask% [
  "g17/bffb7g10/bfffffbffbfff7f7fffff7g14/7ffffff7f7ffbffbff77fbg11/bff7g31/9fffdfffff9f9",
  "9g10/bbg10/33ffffffff3fffffdffdff9ff9g11/bg16/dfffffbbfff7g10/bbffffff9bfdf7f7fdff9g22",
  "/3b3fdbbfbffbffbg11/bfff7g118/eg11/8affff6fffffaaffffeefffddffffdg18/efffffbg11/22g37/",
  "bffffffff7ff3ffbg19/bg12/3ffffffffbff3g151/eg24/bg29/dffffebg10/c9g16/d9g11/7f5fffff9g",
  "11/bffffbffffffbffdf75g16/bg11/3fffffffffdg13/bfffffbbg11/6ffffffffef6g24/77fef6f6ffff",
  "fffef327fffffffffbfefffffffefffeg15/77g117/7f7g10/7fffd7g11/bf9g33/bbbffffffffd7g10/df",
  "f7ffdffdfffffffff5f5ffcefffffd6g10/8efffffffffdf75ffdff9bg13/edfefff337bfc8bfbff02f9ff",
  "fffffcf26ffd1f1fffffffffdffffdg18/8bfffffffffdd7fffdf3fffffffffef3f2fe4fffffbffafdfbfb",
  "g15/2faff93g10/efdffefffeffbbg10/aafffffedcffffddfffabag19/efffeffabf8g20/ab9g117/5g11",
  "/9eg10/ag18/7bg11/37ff6ffffffffbg11/9fffffffff77bff076g11/6ffffffffeaffffd6fffffabffff",
  "fffffdf75ffff7eg10/36g20/eg11/cffffffabeg11/effcffaffefffffdff8bg10/afffffddfcff9affff",
  "fffeffbafeffeffefffffdfffbfdfffbfffffffcfffefdffbg14/eg19/ag13/dfffefefffffffffbfeg13/",
  "efefcg13/dfefefdfbg15/dfffbffffffffdff3fffbffffbg29/dg11/bffbfd9ffdfffffffff7fbg14/cff",
  "ffcfffffefffffdffffffdeffffcefffffffffcfag15/e4fffff7ffffffbg15/cfeg16/5f4ffdefaffffbg",
  "10/8bffffffaefdffddffffdeg10/2fffefefffb72ffdfbfcg15/3ffffff3g17/aeg14/efffffffag11/ee",
  "g16/efff3fffffbffeffaffeg14/afaf"]

/-- Packed bitset 48 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask48 : Nat := sunMask% [
  "g136/dfffffffffdfddg23/7ffffffff7fffffdfffffdffdg28/dg10/7g18/dg11/dg22/7f7fdg25/7g118",
  "/eg11/dfffffeffffffeffffefffffdg23/eg17/66g249/eg59/eg11/ddg16/ddg11/7g36/7g29/7g51/ef",
  "6g24/77fef6f6fffffffef777g39/77g117/7f7g75/7g29/7f5ffceffffff7g21/df75g20/effffff777ff",
  "cffffff67fdfffffffdfffffd7f5fffffffffdffffdg29/ddffffff7fffffffffef7fffe4g10/dg25/7g10",
  "/efdffefffeg15/efffffedcffffddfffefeg26/eg23/efdg117/5g11/deg42/77ffeg35/677g20/eeffff",
  "deg16/df75ffff7g12/7g20/eg18/eg16/cfffffeffffffffdg17/dffeffdffffffffefffffefffffeffff",
  "fdfffffdg17/dg228/cffffcfffffefffffdfffffffeffffeefffffffffefeg15/eeg28/dg135/eg35/eg5",
  "4/"]

/-- Packed bitset 49 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask49 : Nat := sunMask% [
  "g17/bffbg11/bg50/bfffffbg11/bg34/dfffffffff9f99g32/3fffffdffdfffffdg11/bg22/bbfff7g10/",
  "bbfffffffffdf7ffffff9g22/bbbfdfbfbfffffbg11/bfff7g118/eg11/9fffffeffffffbffffeffffddg2",
  "3/efffffbg12/2g37/bg11/7g35/3g188/bg46/dg17/ddg11/7g36/7g29/3fffffffffdg13/bg18/6g10/6",
  "g24/77fff6f6fffffffff337fffffffffbg29/77g117/7f7g14/dg12/bf9g44/dg11/dfffffdffdg11/5ff",
  "dfffffff6g21/df75fffffbbg25/dfbfbfff2fffffffffdfffffdff1fffffffffdffffdg29/ddffffff7g1",
  "1/3fbff4fffffbffafdfbg17/2fafff7g10/efdffffffeffbbg10/abffffffdcffffddfffabag26/effcg2",
  "0/af9g117/5g11/dg11/eg31/77ff6g35/4f6g21/affffdefffffabfffffffffdf75ffff7eg10/36g32/df",
  "fffffafeg230/dg12/dffffffbg34/dg16/dg13/7g16/cffffdg24/eg12/ag16/4fffff7ffffffbg17/eg1",
  "6/5f4ffdefeffffbg10/abfffffffefdffddffffdeg10/6fffefeffff76ffdfbfcg22/7g18/eg35/eg20/b",
  "ffffffffefffffeg14/afff"]

/-- Packed bitset 50 in the quad geo2r03neg y certificate. -/
noncomputable def certificateQuadGeo2R03NegYMask50 : Nat := sunMask% [
  "g17/bffbg11/bfffffbffbg47/bg11/bg34/dfffdfffff9f99g22/7g15/dffffffffdg11/bg38/bg16/dff",
  "dg23/b3g11/bg11/bg134/9fffff7g17/dg80/bffffffff7ff7g35/3g188/bg46/dg17/ddg11/7f5fffffb",
  "g23/bg44/dg20/bg11/6g53/77g40/7g117/7f7g15/7g11/bfbg59/7g17/5g35/dffdg20/eg29/6ffdff1f",
  "ffffffffdg35/dffffdg15/eff5ffffffffafdg21/ag16/dffffffeffbg11/bfffffffdcffffddfffffeg2",
  "3/eg28/9g117/dg11/9g11/bg31/37ff7ffffffffbg11/9g11/bff5f6g11/7fffffffffbffffdffffffbg1",
  "9/eg11/7g41/eg156/dfffffeg11/eg37/dg144/dfffffdg10/dg18/dg71/9ffffffffefffffdfffffeg25",
  "/dg44/aeg22/ag11/eeg35/eg18/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2592/"])
private noncomputable def m2 : Nat := certificateQuadGeo2R03NegYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo2R03NegYMask1
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := certificateQuadGeo2R03NegYMask2
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R03NegYMask3
private noncomputable def m8 : Nat := certificateQuadGeo2R03NegYMask4
private noncomputable def m9 : Nat := certificateQuadGeo2R03NegYMask5
private noncomputable def m10 : Nat := certificateQuadGeo2R03NegYMask6
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := (sunMask% ["g2592/"])
private noncomputable def m13 : Nat := certificateQuadGeo2R03NegYMask7
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := certificateQuadGeo2R03NegYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo2R03NegYMask9
private noncomputable def m16 : Nat := certificateQuadGeo2R03NegYMask10
private noncomputable def m17 : Nat := certificateQuadGeo2R03NegYMask11
private noncomputable def m18 : Nat := certificateQuadGeo2R03NegYMask12
private noncomputable def m19 : Nat := certificateQuadGeo2R03NegYMask13
private noncomputable def m20 : Nat := certificateQuadGeo2R03NegYMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R03NegYMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R03NegYMask16
private noncomputable def m23 : Nat := certificateQuadGeo2R03NegYMask17
private noncomputable def m24 : Nat := certificateQuadGeo2R03NegYMask18
private noncomputable def m25 : Nat := certificateQuadGeo2R03NegYMask19
private noncomputable def m26 : Nat := certificateQuadGeo2R03NegYMask20
private noncomputable def m27 : Nat := certificateQuadGeo2R03NegYMask21
private noncomputable def m28 : Nat := certificateQuadGeo2R03NegYMask22
private noncomputable def m29 : Nat := certificateQuadGeo2R03NegYMask23
private noncomputable def m30 : Nat := certificateQuadGeo2R03NegYMask24
private noncomputable def m31 : Nat := certificateQuadGeo2R03NegYMask25
private noncomputable def m32 : Nat := certificateQuadGeo2R03NegYMask26
private noncomputable def m33 : Nat := certificateQuadGeo2R03NegYMask27
private noncomputable def m34 : Nat := certificateQuadGeo2R03NegYMask28
private noncomputable def m35 : Nat := certificateQuadGeo2R03NegYMask29
private noncomputable def m36 : Nat := certificateQuadGeo2R03NegYMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo2R03NegYMask31
private noncomputable def m37 : Nat := certificateQuadGeo2R03NegYMask32
private noncomputable def m38 : Nat := certificateQuadGeo2R03NegYMask33
private noncomputable def m39 : Nat := certificateQuadGeo2R03NegYMask34
private noncomputable def m40 : Nat := certificateQuadGeo2R03NegYMask35
private noncomputable def m41 : Nat := certificateQuadGeo2R03NegYMask36
private noncomputable def m42 : Nat := certificateQuadGeo2R03NegYMask37
private noncomputable def m43 : Nat := certificateQuadGeo2R03NegYMask38
private noncomputable def m44 : Nat := certificateQuadGeo2R03NegYMask39
private noncomputable def m45 : Nat := certificateQuadGeo2R03NegYMask40
private noncomputable def m46 : Nat := certificateQuadGeo2R03NegYMask41
private noncomputable def m47 : Nat := certificateQuadGeo2R03NegYMask42
private noncomputable def m48 : Nat := certificateQuadGeo2R03NegYMask43
private noncomputable def m49 : Nat := certificateQuadGeo2R03NegYMask44
private noncomputable def m50 : Nat := certificateQuadGeo2R03NegYMask45
private noncomputable def m51 : Nat := certificateQuadGeo2R03NegYMask46
private noncomputable def m52 : Nat := certificateQuadGeo2R03NegYMask47
private noncomputable def m53 : Nat := certificateQuadGeo2R03NegYMask48
private noncomputable def m54 : Nat := certificateQuadGeo2R03NegYMask49
private noncomputable def m55 : Nat := certificateQuadGeo2R03NegYMask50
private noncomputable def m56 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [6798]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 24 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [31755, 63732, 6811, 97485, 63786, 95829, 22560, 31191, 188285, 50394, 120538, 188254, 127107,
    65007, 97622, 59170, 287, 16888, 137409, 64027, 40873, 22534, 78546, 17274, 22807, 81337,
    63935, 70307, 7106, 127414, 50462, 50494, 97835, 22426, 59295, 163280, 170085, 31923, 44605,
    7585, 87610, 7388, 28072, 64073, 60036, 45124, 125104, 96400, 168819, 68010, 25715, 96215,
    17388, 31870, 50921, 7412, 25582, 7728, 65159, 46398, 31506, 38619, 31988, 60070, 91819,
    24303, 73105, 137815, 129253, 1178, 91676, 25923, 141210, 25463, 164015, 862, 71055, 115156,
    125039, 73031, 26384, 31961, 86350, 194732, 189769, 195329, 59948, 68634, 34405, 96010, 81054,
    179964, 134430, 71109, 41247, 108769, 137799, 18043, 195458, 99356, 1981, 45680, 122267,
    194484, 222640, 34729, 2281, 149334, 108045, 189588, 193689, 80878, 101003, 241186, 102318,
    1331, 129314, 179431, 61453, 129877, 113861, 34965, 169060, 25777, 225140, 214383, 19818,
    227435, 19227, 207213, 45568, 51886, 35033, 65313, 73768, 1620, 212466, 129535, 98176, 222667,
    134256, 19701, 138348, 31716, 197804, 23054, 106680, 3033, 46607, 81584, 42248, 89762, 19236,
    215962, 109088, 40673, 46730, 125669, 25697, 120961, 73345, 121900, 109573, 9886, 194592,
    221364, 174539, 92643, 73427, 165018, 193246, 79650, 79813, 80969, 138469, 35415, 141310,
    102441, 170582, 90965, 35522, 31731, 97613, 183572, 39948, 26287, 3919, 217405, 11660, 203177,
    71656, 82076, 138256, 28269, 3597, 216895, 192388, 101026, 201159, 175942, 88072, 154689,
    81057, 241509, 87842, 89956, 61722, 243792, 3141, 136634, 3152, 157307, 154730, 114557,
    185318, 68648, 77401, 137433, 92741, 125694, 184316, 99620, 151048, 47120, 121490, 230391,
    145665, 170599, 52282, 141995, 99638, 30134, 3490, 180012, 201916, 85101, 173195, 10422,
    187900, 19447, 100860, 114249, 136352, 102933, 175965, 176494, 93376, 93400, 71667, 109173,
    122142, 38860, 74126, 127471, 157398, 66630, 74159, 88293, 140387, 68684, 141288, 10821,
    90756, 82206, 151175, 233061, 100472, 136545, 3750, 53775, 52263, 183806, 226634, 253379,
    47110, 99044, 71539, 86585, 107823, 173159, 103071, 218389, 99691, 108673, 108564, 112404,
    185071, 35191, 66606, 113493, 46313, 4097, 42768, 112461, 146458, 71715, 29298, 110351, 20845,
    106102, 140659, 20863, 13660, 146876, 64722, 190897, 141533, 193517, 108271, 108286, 213611,
    65668, 220756, 253396, 253413, 98417, 186053, 5189, 116643, 230746, 110609, 93625, 55940,
    250547, 62631, 145973, 253425, 143484, 131450, 215257, 98436, 5262, 178720, 216088, 159922,
    48175, 253454, 211420, 175659, 240571, 191032, 42968, 30354, 56212, 217148, 183645, 253468,
    21225, 223003, 43150, 143861, 225565, 123039, 211521, 123055, 56431, 250580, 247616, 211555,
    247511, 216485, 232055, 227204, 253101, 176567, 14319, 56473, 37200, 238698, 252661, 64807,
    111068, 224745, 208061, 236888, 221074, 253477, 191242, 197934, 48633, 94172, 21515, 227039,
    48713, 230537, 14749, 135466, 253494, 177772, 117177, 236126, 56998, 154898, 188488, 183968,
    106990, 70029, 247586, 236154, 149656, 48972, 100040, 148699, 123690, 30585, 226836, 136489,
    23757, 132541, 218975, 195196, 218324, 153737, 195241, 228670, 250130, 253506, 234590, 144497,
    101823, 230179, 108644, 208323, 253530, 189672, 181832, 206940, 123943, 57355, 174370, 104903,
    244746, 240734, 30623, 156100, 253536, 21643, 107572, 238841, 67664, 186707, 216023, 6481,
    15481, 132872, 244464, 175740, 186756, 218529, 31145]
private theorem eq2c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [111684, 132920, 166493, 212117, 246850, 95058, 213898, 253555, 148797, 253572, 15717, 221913,
    253585, 63479, 253606, 97302, 213969, 245016, 189470, 15763, 218109, 89009, 133244, 140937,
    144888, 162664, 178084, 133401, 199918, 159701, 58095, 111813, 105394, 16125, 253625, 49897,
    16170, 234305, 49928, 98735, 253640, 198304, 198481, 16287, 253661, 67837, 145081, 250726,
    58244, 198707, 253670, 199992, 227957, 253684, 128553, 201651, 162045, 158345, 241401, 127320,
    172645, 238278, 210776, 167019, 133939, 167069, 253697, 126728, 84258, 16749, 16781]
private theorem eq2c450 : m2c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [6798]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -4, -1) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6798]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -4, -3) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [0, 59130, 22231, 24025, 39814, 22493, 31208, 70667, 44116, 68986, 140244, 97889, 44137, 33993,
    120516, 448, 91592, 183002, 44345, 59372, 33601, 44557, 17014, 40539, 28471, 119838, 180160,
    25251, 50475, 22858, 72782, 72453, 120615, 1103, 50871, 28936, 108800, 69010, 18926, 120633,
    24162, 137747, 44694, 97978, 8295, 42015, 1269, 100404, 777, 168901, 113028, 59934, 164223,
    84630, 7854, 188299, 793, 173693, 188307, 59418, 167319, 18255, 44891, 97870, 41166, 45696,
    102222, 34657, 45798, 1733, 95973, 86048, 45115, 28629, 18337, 45204, 81487, 91689, 69405,
    2803, 164518, 179483, 2147, 92057, 38946, 99483, 46490, 140421, 184908, 163723, 163108, 44954,
    72444, 91697, 79910, 9096, 217097, 216105, 173720, 125468, 200168, 159011, 180815, 9712,
    174303, 121274, 107259, 73508, 100847, 167765, 60993, 149347, 129646, 92394, 82168, 192408,
    61113, 80948, 82267, 26720, 92706, 85865, 3403, 109462, 18712, 24779, 53274, 11642, 127142,
    128650, 175373, 108201, 32758, 90746, 41224, 183039, 77007, 42383, 114280, 91712, 66740,
    136615, 125541, 19134, 66761, 107216, 25823, 86631, 81221, 198821, 10953, 54336, 84886, 82184,
    81810, 47384, 65261, 129971, 113396, 92631, 61692, 11113, 3131, 138177, 183274, 47475, 96608,
    10065, 211270, 176872, 129671, 130275, 150073, 118513, 11279, 20221, 73927, 3268, 121448,
    175306, 28987, 39066, 169527, 92870, 196966, 68666, 42750, 175705, 142204, 93300, 91471,
    82449, 100873, 35581, 9564, 102584, 180924, 109491, 115777, 10558, 24476, 134824, 53389,
    10711, 213057, 92501, 208834, 176760, 53463, 46383, 20890, 253720, 139092, 247607, 221648,
    139164, 110489, 81077, 253734, 205746, 217793, 230798, 47916, 204425, 228919, 5155, 203371,
    36734, 36810, 168373, 99852, 247365, 210347, 14015, 221165, 224688, 144029, 207041, 116883,
    226699, 215786, 94091, 210819, 212579, 48472, 251313, 246650, 171771, 197175, 94241, 178830,
    209725, 147175, 75519, 204907, 246678, 247520, 253247, 253755, 244504, 6051, 101445, 123652,
    248874, 27572, 37558, 57075, 101480, 186548, 6419, 33882, 253764, 253251, 231545, 153823,
    153838, 172110, 94936, 216015, 196386]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -4, -3) (1, 0, 1) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [6798]
private theorem eq6 : m5 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -8, -5) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [77893, 22321, 159, 68333, 63971, 7000, 193207, 27944, 29372, 29479, 34289, 67975, 76911,
    120503, 50525, 187352, 6982, 163655, 44425, 68076, 17076, 234016, 44717, 68450, 105828,
    102077, 50443, 120328, 17029, 18195, 79701, 91557, 91617, 18287, 146814, 2238, 192498, 17190,
    23170, 45228, 1385, 22515, 19667, 200720, 182369, 170450, 108621, 19768, 10977, 114416, 41411,
    142075, 167684, 1074, 914, 120871, 146839, 192483, 107211, 32093, 24211, 32428, 45450, 46609,
    9218, 247485, 20101, 185365, 84913, 88081, 182330, 11446, 11965, 32654, 64559, 74050, 23541,
    198842, 26933, 119463, 215185, 213759, 216596, 62942, 72177, 168611, 208224, 94768, 6352,
    126424, 111596, 226910, 228677, 124170, 169281]
private theorem eq7 : m5 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -8, -7) (1, 0, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [23968, 39788, 28430, 22321, 22284, 127364, 31771, 124863, 27944, 76909, 31245, 474, 29372,
    50418, 65960, 59717, 163655, 44425, 102077, 50525, 68076, 79701, 91557, 201864, 50296, 6982,
    120328, 17029, 86201, 225268, 91617, 71071, 44717, 25169, 173972, 118428, 1065, 24537, 105828,
    113383, 182369, 45450, 9218, 113886, 167684, 60220, 1074, 41146, 17576, 80742, 50854, 91800,
    184649, 120871, 146839, 24211, 32428, 214386, 108621, 29801, 170497, 84913, 114416, 193701,
    41411, 81894, 214597, 23492, 73965, 157494, 31598, 245135, 48022, 216596, 191275, 140852,
    15056, 246760, 208224, 6276, 6352, 111596, 226910]
private theorem eq8 : m5 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -8, -7) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22284, 31771, 124863, 474, 50418, 76909, 44286, 27944, 31245, 67975, 22547, 79701, 50525,
    68076, 480, 201866, 167684, 44425, 120328, 34124, 91557, 248502, 51817, 50296, 25169, 102077,
    50443, 1375, 65960, 115109, 91617, 71071, 155781, 6982, 173972, 50854, 118428, 1065, 24529,
    38733, 158915, 173036, 182369, 45450, 9218, 10977, 41411, 26339, 119949, 60220, 80742, 86201,
    1123, 91800, 50597, 108584, 200720, 108933, 138073, 99563, 200104, 185365, 114416, 81894,
    214597, 99614, 73965, 101252, 74982, 99779, 217833, 48022, 213759, 253779, 131771, 48455,
    120286, 140852, 246760, 6272, 226910, 124174, 197280, 212723]
private theorem eq9 : m5 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -8, -5) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [70272, 33530, 22231, 22284, 39814, 50296, 70667, 30920, 22471, 44286, 42015, 50443, 184566,
    220834, 33993, 125075, 297, 44553, 59372, 17014, 108800, 914, 38733, 50930, 7611, 183208,
    34440, 69088, 162278, 50871, 233209, 127444, 86201, 44859, 18926, 7854, 141691, 18287, 73060,
    72408, 29572, 97889, 68375, 896, 120633, 44748, 31485, 170055, 18337, 189794, 175019, 89784,
    19886, 91712, 45266, 22761, 7826, 162338, 200720, 91984, 179155, 99253, 78720, 28619, 1375,
    18413, 73093, 184726, 80791, 19667, 207383, 2851, 45710, 187704, 92057, 42614, 109564, 217324,
    97940, 32153, 101018, 189996, 86452, 164018, 45170, 91689, 192483, 159011, 9712, 66740,
    107259, 98274, 241182, 183247, 86536, 80948, 35371, 211270, 66449, 142380, 129671, 28211,
    69564, 99039, 68666, 175705, 106440, 185210, 82449, 165061, 9564, 54533, 92501, 82587, 175373,
    26339, 18177, 77003, 80742, 44913, 84638, 32108, 213143, 34838, 79993, 129646, 86639, 172937,
    33807, 54336, 84886, 82188, 109597, 129996, 226598, 72508, 84966, 10065, 154743, 69229, 46973,
    11279, 20221, 73927, 3268, 96736, 182330, 23118, 67020, 23515, 74281, 170543, 115596, 196966,
    42705, 134794, 195178, 61854, 85038, 42750, 71596, 248984, 218406, 71613, 163377, 35103,
    39165, 238989, 229038, 101252, 3522, 163439, 119051, 109462, 18712, 216278, 10500, 180920,
    129743, 109501, 73680, 190219, 23578, 127142, 78508, 10629, 121639, 127942, 53389, 35694,
    10773, 145534, 53463, 46383, 32758, 216852, 112882, 139164, 81077, 253734, 217793, 203371,
    217833, 193371, 171424, 80212, 93664, 237161, 237524, 245944, 223036, 162824, 244661, 94007,
    104090, 204715, 224696, 215337, 32900, 30423, 213759, 37279, 79407, 212587, 48453, 48472,
    246650, 197175, 123623, 247551, 253798, 83667, 15789, 83702, 175484, 91217, 76273, 137366,
    250182, 141016, 83821, 135729, 253818, 186995, 253833, 235430, 248044, 89311, 235254, 253852,
    105595, 105661, 124521, 192103, 154496, 202930, 151490]
private theorem eq10 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [6798]
private theorem eq11 : m10 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -8, -1) (1, 0, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [6798]
private theorem eq12 : m10 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -8, -3) (1, 0, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [0, 59130, 22493, 31771, 50418, 72453, 44137, 31274, 113728, 137747, 140244, 474, 164223,
    120516, 95991, 22936, 28629, 24529, 231718, 50475, 40539, 1065, 25201, 100404, 69405, 173964,
    200168, 60220, 45148, 1269, 7248, 22858, 108584, 158915, 44891, 97870, 174303, 73508, 108933,
    207113, 61113, 183274, 109287, 92706, 71623, 206891, 11642, 10711, 128650, 108201, 113516,
    253720, 110489, 5155, 229411, 241487]
private theorem eq13 : m10 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -8, -3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6798]
private theorem eq14 : m10 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -8, -1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [31755, 22231, 22284, 6809, 44124, 44137, 97485, 50296, 95831, 22684, 188254, 50418, 31245,
    44345, 17016, 297, 42015, 25169, 78556, 87407, 50475, 6980, 64027, 474, 97889, 22807, 44356,
    17316, 81337, 40865, 229764, 50813, 91576, 22783, 31870, 50597, 182965, 33578, 156356, 108800,
    50871, 81487, 17723, 118261, 188650, 18337, 27983, 125106, 173964, 158483, 125075, 50854,
    1123, 119838, 173709, 66006, 1167, 172810, 129261, 25201, 113028, 80742, 33689, 64323, 60133,
    184713, 175019, 64173, 17576, 44913, 651, 108584, 192228, 68052, 84496, 86161, 775, 44694,
    7826, 183039, 134430, 7854, 158915, 60110, 231718, 188299, 28696, 183208, 125039, 1065,
    129831, 225206, 52460, 51817, 73234, 34754, 86452, 113370, 198799, 99356, 188794, 108602,
    34657, 45796, 46490, 180948, 138547, 42636, 195346, 241190, 121375, 102705, 80905, 173764,
    162764, 10871, 51984, 162338, 159011, 107049, 187708, 9712, 107259, 151867, 66774, 167761,
    114466, 138073, 163108, 102236, 169000, 45508, 70775, 97940, 241182, 9315, 84562, 45696,
    92057, 107721, 183782, 137906, 151152, 86639, 129926, 54336, 52641, 10977, 82240, 142380,
    185318, 28987, 67012, 227264, 32309, 85038, 180012, 103044, 238989, 61969, 41504, 20363,
    82463, 71623, 18712, 211247, 173208, 54533, 129743, 109491, 11642, 203177, 38852, 92501,
    86806, 188885, 18867, 175373, 39301, 46383, 73403, 33807, 82168, 82184, 184501, 96290, 129971,
    194592, 179203, 9453, 66447, 197614, 77351, 61692, 61701, 79809, 89956, 214412, 82275, 35385,
    120064, 102423, 10089, 92741, 93244, 47088, 175306, 53905, 130210, 42705, 217405, 88151,
    85101, 106014, 169035, 102901, 179271, 224407, 109447, 39214, 151574, 244601, 190279, 53274,
    159181, 93371, 73680, 102008, 170562, 127942, 11712, 122176, 157398, 74159, 53463, 46347,
    71701, 147845, 121710, 115800, 32758, 69260, 129621, 46128, 164731, 65261, 221364, 92631,
    54401, 3077, 3101, 138177, 96608, 53775, 154743, 141310, 125686, 114599, 220810, 102948,
    108152, 84789, 13652, 113508, 20864, 176419, 171312, 139092, 101760, 110451, 178682, 201243,
    189651, 174757, 250085, 230794, 241945, 199307, 217833, 48022, 160840, 131262, 36784, 217845,
    183174, 48093, 93664, 253868, 216447, 36863, 253885, 236204, 240524, 191032, 110780, 180397,
    30354, 225124, 14086, 237136, 237161, 239421, 122956, 196155, 223036, 209973, 56379, 233504,
    234544, 110989, 241695, 247153, 72078, 214515, 238698, 193541, 30423, 233523, 111048, 56523,
    30446, 167577, 236888, 131771, 253899, 5673, 131803, 202513, 197175, 150663, 179604, 120286,
    80361, 253904, 147154, 75488, 140852, 226790, 253928, 214587, 62979, 94422, 67568, 156955,
    178905, 27524, 171883, 247596, 243173, 184354, 213882, 136493, 148775, 6272, 132550, 15263,
    15282, 238559, 107564, 181769, 210520, 70050, 128323, 205070, 189672, 249779, 250617, 153809,
    15376, 206936, 240734, 253536, 226914, 107572, 57449, 172110, 94936, 75993, 239077, 186707,
    100671, 232112, 139729, 206170, 132855, 57526, 253943, 172143, 111684, 100118, 197280, 212119,
    43359, 15599, 226406, 212723, 63416, 220430, 253957, 57690, 206960, 67749, 213987, 196494,
    161756, 83698, 178000, 133323, 230759, 250325, 175484, 91217, 105271, 133401, 15952, 49765,
    172366, 189127, 111828, 49846, 223383, 16125, 150862, 124257, 16198, 49928, 68559, 199936,
    253971, 16343, 198707, 85508, 224277, 245727, 16445, 58422, 145173, 105595, 242171, 162045,
    133752, 162076, 187147, 187177, 89484, 124547, 250399, 146427, 22060, 33495]
private theorem eq15c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [232226, 105732, 91306, 84150, 253998, 239155, 126748, 162214, 76840]
private theorem eq15c450 : m15c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [23972, 6893, 33530, 39814, 50394, 31191, 7007, 70667, 150450, 22718, 225218, 86144, 31226,
    16888, 33993, 137409, 64003, 29572, 59287, 184566, 80698, 448, 68796, 124845, 25251, 7106,
    7248, 78720, 97835, 1178, 31923, 234077, 59372, 120633, 50930, 7388, 480, 95991, 31506, 34294,
    156582, 187713, 180160, 184726, 60220, 96400, 101960, 115156, 73060, 164018, 96010, 71053,
    141792, 50921, 17388, 155781, 59932, 97532, 71109, 86201, 896, 41247, 164223, 91689, 69405,
    44523, 72453, 201955, 77003, 168819, 44891, 229273, 179954, 138530, 19818, 18177, 34124,
    26380, 31988, 120719, 91676, 25463, 68634, 113861, 155821, 173036, 84877, 98274, 95973, 64073,
    73105, 73031, 188307, 140349, 113329, 194484, 45348, 216060, 192499, 60993, 8560, 149334,
    73345, 151212, 179155, 34838, 40661, 86536, 52223, 138469, 194781, 30193, 9564, 118819,
    121096, 140397, 31332, 45148, 1331, 141210, 18413, 25715, 127558, 61453, 179483, 108933,
    219159, 196925, 96184, 96472, 180485, 26080, 192388, 99563, 129966, 109597, 92643, 193246,
    79650, 80969, 136634, 114557, 11279, 99588, 192444, 211204, 207436, 42750, 218406, 119051,
    54158, 109462, 32324, 10500, 176494, 107609, 147838, 78508, 10629, 74126, 127471, 81294,
    47239, 101711, 19070, 91984, 129860, 19134, 3007, 120961, 80878, 102318, 183247, 45572,
    170732, 46801, 200104, 175942, 250998, 84886, 226598, 211270, 73617, 109287, 68648, 102441,
    20221, 3268, 72515, 99620, 121490, 99044, 170543, 115596, 39066, 118556, 3490, 240253, 82467,
    127142, 10779, 66630, 4097, 139180, 253734, 220756, 216395, 5155, 160875, 80212, 241487,
    162824, 123039, 211521, 204680, 161119, 139287, 204715, 232055, 224688, 191159, 106202,
    254005, 79407, 224818, 123623, 62827, 56691, 135448, 228513, 230537, 254025, 182717, 233049,
    111446, 173378, 94576, 148699, 254035, 132541, 254056, 254075, 186548, 253506, 72219, 191481,
    194580, 231545, 250857, 21605, 195308, 33115, 132750, 226908, 57406, 238862, 254092, 218529,
    31145, 67715, 67739, 254109, 253606, 245008, 49640, 239119, 140108, 254113, 205961, 178963,
    254143, 191872, 253625, 135748, 146269, 240946, 230327, 133701, 254145, 235500, 128553,
    253308, 241401, 112234, 254168, 85593, 133939, 16767, 16781]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [70272, 6818, 22259, 169390, 44239, 63732, 22382, 31771, 120538, 68375, 30920, 68031, 129299,
    76864, 127434, 80723, 59170, 34081, 81054, 7165, 22364, 60013, 7611, 44286, 287, 68072, 28629,
    59831, 179088, 7412, 31789, 31961, 34413, 31274, 59399, 2673, 137815, 60255, 29433, 42209,
    72408, 22534, 46398, 18364, 914, 1290, 68010, 91819, 160367, 200720, 172881, 141892, 40673,
    106440, 24754, 41331, 45124, 91712, 45266, 8046, 189794, 60151, 59948, 206426, 207383, 169060,
    66384, 146707, 92272, 89847, 26693, 99039, 11878, 86745, 233232, 23515, 68666, 61854, 71613,
    3522, 163439, 136352, 32179, 71656, 35671, 205756, 5189, 193343, 216164, 143476, 244333,
    224685, 209000, 208061, 221074, 237317, 48472, 205980, 144888, 191890, 158345, 238278, 154496,
    242184, 202930]
private theorem eq17 : m16 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [0, 70272, 59130, 127364, 31771, 22493, 63732, 120538, 91557, 30880, 59170, 7412, 97870, 44286,
    33601, 68375, 76909, 7165, 173972, 91712, 91800, 38733, 137815, 45266, 66718, 22534, 120516,
    28629, 22858, 200168, 200720, 169060, 136615, 212466, 193701, 24754, 10558, 234122, 128650,
    119949, 90746, 20988, 205756, 5189, 143484, 208061, 48455, 48472, 251313, 246650]
private theorem eq18 : m16 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [29130, 6818, 118214, 59130, 169390, 197482, 6907, 127364, 168386, 30880, 124863, 31771, 22493,
    163988, 76909, 287, 86032, 167319, 28629, 2673, 18364, 118428, 34081, 127434, 120591, 195329,
    120538, 59170, 120516, 68010, 65960, 17274, 7165, 22955, 163280, 107171, 124915, 31281,
    175248, 31961, 184898, 17617, 120871, 91697, 28091, 172740, 64154, 207010, 174645, 71251,
    121900, 134325, 72444, 69010, 8046, 194732, 173693, 170147, 201852, 66718, 159119, 174305,
    8902, 149347, 60526, 11113, 193701, 61852, 3920, 91471, 54174, 234101, 234122, 22534, 41331,
    60036, 86048, 41146, 25927, 203859, 146838, 200168, 175919, 24211, 169060, 66740, 136615,
    129438, 43966, 193689, 79803, 125145, 87801, 190173, 47420, 47442, 41411, 47457, 11878,
    179524, 73927, 184316, 23492, 233232, 68666, 145509, 197789, 24750, 32179, 121594, 185266,
    141144, 69381, 127193, 205746, 254180, 48472, 161332, 62813, 67541, 253247, 117225, 155132,
    126473, 233736, 155628, 240072, 105322, 95352, 16225, 201651, 76536, 158345, 176228, 58821,
    202930]
private theorem eq19 : m16 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [29130, 6818, 63825, 40406, 22259, 118214, 59130, 22571, 169390, 68978, 44239, 6907, 168386,
    30920, 44400, 31771, 44286, 76864, 42182, 76909, 287, 118428, 34081, 127434, 80733, 8300,
    178337, 72408, 7165, 167824, 2673, 179088, 124915, 31961, 17617, 60013, 40920, 31281, 194722,
    174305, 121594, 22426, 28619, 72444, 91824, 31789, 66718, 146838, 146824, 174645, 8902, 89847,
    92214, 142299, 99069, 167211, 41331, 41146, 45266, 8046, 168404, 64154, 23014, 203859, 218674,
    172881, 169060, 19117, 159119, 45450, 51835, 125145, 61516, 92272, 182260, 60522, 141892,
    40673, 47420, 41411, 35430, 99039, 11878, 233232, 173092, 163439, 90097, 24750, 60576, 32179,
    35671, 141144, 127193, 178659, 205756, 209000, 48455, 254180, 237317, 62813, 94365, 214670,
    230555, 249671, 126368, 126473, 94897, 186727, 254204, 88956, 16377, 85993, 169305, 87293,
    154496, 39753]
private theorem eq20 : m16 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [0, 23972, 59130, 127364, 50394, 124863, 168386, 31771, 39814, 22493, 167686, 7007, 59170,
    120538, 70667, 149845, 225218, 33993, 120503, 33601, 118680, 150458, 76909, 163280, 107171,
    16888, 448, 120591, 201866, 91592, 137409, 68076, 68010, 120633, 120328, 50525, 17029, 79701,
    91557, 173693, 25251, 59372, 141792, 194732, 41166, 195333, 97835, 60220, 31506, 1178, 65960,
    225268, 115156, 27946, 120516, 59287, 7248, 72453, 862, 188307, 1103, 41146, 69010, 96400,
    118428, 137815, 168901, 137747, 793, 73031, 28936, 45204, 60277, 69405, 180160, 44891, 91617,
    113861, 60993, 480, 41224, 95973, 64073, 71053, 72444, 45124, 41247, 91800, 91689, 71071,
    97870, 66718, 136615, 184898, 193689, 149347, 77007, 60036, 26380, 173972, 96010, 86048,
    91676, 120871, 141210, 91697, 25715, 125468, 24211, 32428, 45397, 213099, 182369, 219159,
    73345, 121900, 79803, 45450, 138469, 66940, 23492, 113886, 9564, 82638, 50959, 31332, 167319,
    28629, 184649, 164223, 73105, 100404, 60070, 200168, 156743, 194484, 2147, 66740, 73508,
    19134, 138530, 149334, 121916, 107216, 25823, 80936, 92394, 101670, 175942, 82206, 109597,
    47384, 47442, 11113, 114416, 193701, 41411, 61749, 136651, 137433, 179524, 81894, 20221,
    73927, 3268, 170582, 214597, 184316, 66966, 10185, 145591, 73965, 121490, 85865, 211204,
    207436, 3403, 145509, 3490, 42750, 3920, 209873, 187900, 32324, 10500, 118819, 10558, 127142,
    10631, 53389, 128650, 209302, 24809, 96940, 140397, 93123, 119949, 31598, 13736, 193517,
    253734, 20988, 205746, 245135, 36734, 171421, 171438, 143484, 99852, 229566, 234207, 221165,
    224688, 48472, 131778, 246650, 240650, 191275, 178830, 230537, 220693, 14811, 81035, 75519,
    204907, 247520, 178877, 101430, 173378, 254035, 132541, 250125, 193973, 191481, 194580,
    155124, 33133, 114190, 216015, 15447, 196386, 175740, 218529, 155628, 212997, 37842]
private theorem eq21 : m15 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [28430, 63732, 31208, 68986, 95991, 78720, 86144, 84630, 7412, 314, 7106, 22858, 44523, 155781,
    95929, 287, 46398, 38619, 114280, 2803, 25777, 212466, 192499, 173036, 90746, 22534, 18177,
    45115, 31988, 168819, 120719, 25923, 34965, 2281, 46607, 101026, 92643, 35430, 109287, 114557,
    102441, 182330, 107823, 142204, 203920, 71656, 112461, 110489, 220756, 47916, 5189, 160875,
    241487, 158027, 143992, 253494, 250103, 48972, 123652, 248874, 208224, 6352, 226910, 234438,
    225176, 246850, 95058]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [28430, 22321, 70295, 63732, 31208, 24025, 140244, 124845, 314, 84630, 586, 29372, 59418, 84461,
    29536, 101642, 44425, 18220, 46398, 22858, 170147, 2803, 25777, 90746, 45115, 31988, 44954,
    114280, 34965, 113893, 212466, 214386, 23054, 101026, 100472, 35415, 44033, 107823, 142204,
    99691, 39220, 112404, 203920, 213057, 208838, 26992, 143992, 253494, 205658, 208224, 6352,
    246850, 95058]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [28430, 22321, 169390, 70295, 31208, 6905, 17289, 124867, 30880, 314, 86144, 84630, 34081,
    174645, 68796, 124845, 7106, 86032, 84461, 65028, 190037, 80698, 7165, 102095, 18220, 41123,
    22955, 896, 114280, 22902, 61421, 192499, 200876, 8267, 170147, 203859, 2803, 34965, 113893,
    2281, 182330, 29868, 142204, 218402, 99691, 88205, 24750, 24458, 203920, 99751, 208838,
    109527, 5189, 160875, 143442, 234131, 158027, 62805, 188261, 250103, 94463, 205658, 208224,
    6356, 154144]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [28430, 169390, 6818, 6907, 118214, 30880, 124867, 78720, 95991, 84461, 34081, 86144, 34294,
    80698, 124845, 7106, 86032, 2673, 44523, 155781, 174645, 7165, 68796, 18220, 22955, 141260,
    170147, 2803, 61421, 173036, 99588, 92426, 184566, 18177, 45148, 120719, 25923, 175919,
    192499, 52223, 190173, 114557, 102441, 182330, 107823, 197789, 61852, 178468, 71588, 218406,
    24750, 176494, 99751, 109527, 69381, 220756, 160875, 241487, 62813, 250103, 94463, 205658,
    208224, 6356, 181832, 94951]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [23972, 197482, 16838, 23953, 169390, 59130, 6818, 28430, 118214, 6905, 127364, 39814, 31771,
    283, 168386, 124863, 22493, 163988, 149845, 44253, 33993, 25059, 30880, 120503, 25251, 225218,
    68796, 25139, 50525, 76909, 124867, 448, 124845, 34081, 59170, 80698, 59516, 29411, 70667,
    150458, 120633, 34294, 68024, 203138, 31281, 124967, 102095, 120719, 225268, 175248, 134069,
    95991, 31506, 2673, 72453, 172740, 115156, 194732, 128770, 18220, 86032, 91689, 141792,
    155781, 173693, 73074, 184726, 134119, 7106, 60220, 22955, 84461, 25511, 862, 188307, 73060,
    7165, 480, 22426, 60036, 86048, 72444, 17617, 65960, 68317, 45397, 182369, 95973, 64073,
    26380, 71053, 41146, 896, 118428, 60277, 127167, 180160, 168901, 113047, 51364, 22902, 136615,
    3712, 174614, 192499, 184898, 42472, 174645, 149347, 134325, 77003, 7173, 69010, 120871,
    91697, 44789, 91617, 69174, 170147, 136745, 66718, 61421, 113329, 24211, 32428, 73345, 121900,
    29993, 79803, 60526, 68494, 96452, 200104, 193701, 138469, 137432, 215979, 179524, 81894,
    20221, 92426, 23492, 88205, 176296, 25927, 203859, 146838, 125468, 175919, 178334, 2196,
    35311, 45450, 45471, 77238, 179155, 45991, 84678, 174456, 78799, 79599, 102318, 107216, 25823,
    92394, 201159, 52223, 190173, 194743, 84886, 130014, 47416, 47442, 114416, 3152, 41411, 92697,
    242774, 11878, 10118, 214597, 146976, 10185, 145591, 182330, 121490, 66192, 107821, 145509,
    197789, 61852, 178468, 71596, 24727, 85079, 24750, 60576, 32324, 10500, 32179, 118819, 115777,
    147838, 10631, 99751, 53428, 195585, 185266, 109527, 176910, 2665, 69381, 127193, 125871,
    92535, 205746, 181464, 220493, 160875, 234131, 139287, 191172, 78268, 131778, 211665, 62813,
    249162, 131934, 249181, 250101, 94463, 253247, 178867, 117291, 67653, 250125, 250130, 253506,
    126473, 249217, 166432, 144747, 238862, 254082, 233756, 155628, 212997, 77810, 215491, 205264,
    49640, 220508, 178031, 137366, 250148, 253625, 235430, 97377, 16225, 245527, 250019, 76536,
    158345, 187165, 58773]
private theorem eq26 : m15 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [167686, 120538, 27946, 120591, 91592, 78720, 86144, 22571, 1178, 107171, 22888, 59372, 28936,
    163280, 180711, 167824, 212457, 59287, 1103, 96400, 91838, 120516, 33601, 41224, 73105, 7248,
    197546, 195329, 77068, 129438, 233232, 234101, 167211, 120328, 18177, 45243, 45148, 174305,
    60993, 138530, 164545, 219159, 19227, 96472, 80936, 175942, 102441, 99588, 31015, 192444,
    173092, 3920, 209873, 9564, 121594, 24809, 253734, 231936, 143484, 242085, 48472, 56802,
    67541, 101430, 173378, 194580, 57293, 127079, 239119, 235212, 76600]
private theorem eq27 : m26 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [67959, 70295, 44313, 120591, 91592, 107171, 25582, 22888, 120538, 97629, 59372, 28936, 38561,
    150982, 41166, 91909, 41224, 118284, 1103, 120516, 33601, 8267, 41247, 7248, 65028, 195333,
    129438, 11113, 45204, 60306, 100404, 51049, 97508, 147539, 2803, 2281, 164545, 138111, 223588,
    80936, 175942, 142288, 183165, 3308, 209873, 10558, 24809, 155910, 231936, 36734, 5189,
    143484, 254211, 242085, 48472, 56802, 188261, 101430, 208224, 194580, 127079, 254230, 250182,
    141035, 41825]
private theorem eq28 : m26 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [67959, 70295, 44313, 120591, 91592, 145448, 44400, 22571, 196877, 68845, 107171, 22888, 97629,
    180711, 59372, 28936, 38561, 197546, 25582, 150982, 91909, 167824, 212457, 41224, 118284,
    41166, 190039, 24077, 120516, 33601, 1103, 65028, 129436, 228183, 167211, 18177, 91838, 51049,
    187811, 2803, 77068, 26469, 174307, 45782, 2281, 164545, 227435, 223588, 80936, 142288,
    109250, 183165, 46897, 31015, 107353, 234101, 121594, 24809, 155910, 231936, 143484, 203432,
    242085, 56802, 188261, 101430, 208166, 57293, 21704, 141035]
private theorem eq29 : m26 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [107138, 196877, 44400, 145448, 68845, 22571, 167686, 78720, 97629, 180711, 28936, 129274,
    91909, 27946, 167824, 212457, 38561, 118284, 197546, 119851, 190039, 2281, 24077, 120516,
    45243, 91824, 8046, 80760, 41029, 77068, 129436, 164545, 167211, 18177, 41331, 60306, 7248,
    140258, 124915, 168422, 17766, 187811, 174303, 174305, 19150, 40661, 26088, 80936, 119899,
    52698, 183165, 46897, 102441, 99588, 31015, 107353, 107360, 107830, 9564, 121594, 18858,
    155910, 47262, 253734, 231936, 56802, 188261, 208166, 249669, 174869, 194580, 57293, 127079,
    238069, 21704, 239119, 235212, 76600]
private theorem eq30 : m26 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [23972, 63825, 29130, 6818, 169390, 118214, 59130, 107138, 22571, 33530, 6907, 180711, 168386,
    31771, 78305, 22493, 287, 86144, 59295, 30880, 150458, 44400, 64003, 22426, 25251, 7106,
    68796, 42182, 167211, 59170, 78720, 34081, 34294, 29411, 80698, 7165, 167824, 124845, 76909,
    127434, 91824, 124915, 156582, 31281, 31226, 59444, 480, 7312, 50930, 175248, 97532, 72444,
    120719, 7248, 8300, 59932, 24193, 151813, 184566, 60036, 95991, 31506, 100390, 80723, 113047,
    155781, 194722, 51192, 64154, 18177, 64073, 2673, 22955, 896, 73105, 28091, 182987, 60220,
    17617, 44795, 51364, 8046, 219116, 174305, 19150, 19801, 84877, 128959, 96472, 41331, 95973,
    31332, 86032, 71053, 41146, 127167, 77068, 45397, 42472, 174645, 43966, 71251, 134325, 183247,
    92214, 99563, 52698, 73879, 140397, 45243, 45148, 69174, 17766, 203859, 218674, 66718, 61413,
    127558, 175919, 113329, 45348, 136615, 159119, 192499, 8902, 149347, 3033, 45471, 77238,
    61516, 182260, 60526, 40661, 96486, 200104, 119899, 52223, 142299, 3152, 79011, 81894, 3268,
    99588, 31015, 121490, 233232, 99069, 173092, 107821, 11462, 71596, 122052, 30193, 234101,
    121594, 176910, 141144, 69381, 127193, 47262, 86048, 31988, 25927, 200094, 33731, 146838,
    151831, 19117, 198865, 2196, 35311, 3007, 150550, 196925, 45450, 40074, 141892, 241012,
    101089, 87801, 175942, 190173, 129966, 47420, 79654, 61722, 41411, 47457, 136651, 11878,
    102441, 147800, 23492, 79054, 115734, 178468, 194781, 240253, 107353, 229112, 147814, 24750,
    60576, 32324, 9564, 32179, 152113, 47195, 99751, 44049, 66630, 195585, 2665, 119939, 235970,
    253734, 108328, 99279, 160875, 114798, 211559, 139287, 232057, 186258, 254180, 237325, 161332,
    62813, 250444, 94365, 163339, 199487, 249601, 182717, 117225, 80557, 199536, 208166, 117291,
    94768, 194580, 57293, 250309, 250857, 126473, 246096, 166432, 154047, 238069, 21704, 231294,
    254204, 177932, 88956, 232626, 166560, 77810, 205264, 239119, 166610, 33375, 249823, 186963,
    250148, 111860, 232981, 16377, 85993, 169305, 183525, 241401, 76600, 187165, 176228, 112234,
    39753, 226304]
private theorem eq31 : m15 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [22259, 40406, 197482, 40758, 31191, 68978, 44231, 196867, 137409, 29572, 70667, 76864, 72408,
    22718, 448, 187713, 30920, 33993, 168819, 40920, 101960, 29208, 26380, 96400, 137808, 178337,
    141792, 180160, 119843, 201955, 39814, 914, 118428, 140258, 184726, 60993, 86536, 84886,
    99039, 78508, 86201, 91689, 168422, 168404, 73060, 23022, 125470, 151212, 125145, 89847,
    96184, 138469, 98346, 81905, 92426, 192444, 39066, 52342, 109462, 127142, 11732, 205756,
    220756, 48455, 104412, 173378, 249669, 254035, 254075, 169843, 94897, 230327, 246145, 235254,
    87293, 254248]
private theorem eq32 : m31 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22259, 197482, 28430, 16838, 40758, 31191, 196867, 29572, 120503, 70667, 25139, 25059, 124863,
    22718, 225218, 448, 33993, 96400, 84461, 184898, 39814, 26380, 141792, 72453, 180160, 22902,
    115156, 201955, 32428, 73345, 69010, 118428, 120871, 91697, 65960, 172740, 170147, 136745,
    184726, 24211, 60993, 138469, 78508, 96010, 7173, 91689, 173693, 188307, 73060, 125468,
    219159, 79803, 78799, 102318, 96184, 84886, 47442, 183275, 192444, 145509, 61852, 90097,
    185266, 205746, 220493, 191172, 14394, 94463, 111446, 173378, 250125, 253506, 31145, 155628,
    212997, 187056, 250019, 76536, 58773]
private theorem eq33 : m31 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22259, 23953, 30865, 197482, 44145, 16840, 40758, 149845, 196877, 60273, 25059, 50527, 70667,
    225218, 63858, 448, 120503, 97629, 72453, 40920, 39814, 124863, 24077, 26380, 141792, 140258,
    129274, 225268, 22902, 115156, 73074, 184898, 68835, 84461, 113167, 172740, 180160, 170147,
    41029, 136745, 32428, 96452, 46897, 138469, 91689, 120871, 197546, 168422, 173693, 125468,
    24211, 193689, 160341, 92697, 242774, 234122, 10728, 185266, 194274, 231936, 181464, 191172,
    94287, 94463, 249669, 94897, 167636, 15493, 155628, 212997, 250019, 76536, 231684, 203629,
    58773]
private theorem eq34 : m31 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [167720, 22259, 63758, 30865, 16840, 44145, 40758, 31191, 44231, 95818, 25166, 76864, 50527,
    22718, 63858, 70690, 196867, 140258, 40920, 22870, 60273, 115156, 72408, 68835, 81462, 178337,
    120871, 91699, 41029, 24211, 99039, 39810, 7173, 19599, 137808, 197546, 173693, 187690,
    168404, 65143, 23022, 1998, 66740, 60993, 46606, 78799, 194232, 183275, 92697, 211281, 98346,
    92426, 192444, 163439, 87976, 147979, 223927, 250894, 249669, 94897, 106516, 230327]
private theorem eq35 : m31 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [22259, 6809, 169390, 44141, 29130, 33530, 41978, 40406, 63758, 68971, 31191, 22796, 38533,
    193028, 98118, 64003, 22718, 22684, 188250, 287, 70307, 167211, 78667, 59399, 184566, 72408,
    474, 59295, 167790, 78720, 63935, 33588, 86144, 87407, 25367, 7728, 183039, 41331, 84496,
    188665, 34294, 40493, 80733, 22783, 34081, 34105, 127434, 44859, 29484, 610, 158483, 101960,
    126859, 179088, 225279, 7248, 141210, 247328, 64083, 34230, 72444, 178337, 72782, 184224,
    17617, 45148, 17525, 28096, 51276, 51192, 73105, 51135, 159578, 17851, 43506, 233161, 2673,
    1065, 34493, 120658, 183210, 8046, 113028, 45243, 141265, 91748, 72984, 65313, 18337, 134138,
    23236, 1112, 91635, 896, 25910, 25927, 158915, 51402, 219116, 8072, 33689, 163692, 164309,
    89757, 86285, 115311, 149995, 84666, 212349, 8796, 125541, 101003, 45981, 138100, 92271,
    81613, 71080, 9040, 64194, 23273, 170429, 157408, 146838, 127558, 175919, 24597, 127817,
    125260, 2933, 174305, 34749, 120949, 120961, 142277, 19193, 125313, 98021, 125145, 45477,
    92272, 34814, 29654, 84877, 99261, 81644, 141892, 96472, 52672, 197614, 11832, 84974, 185318,
    99039, 92870, 82009, 100516, 92917, 194781, 93300, 151244, 42207, 1881, 127775, 125470,
    207383, 121172, 160367, 19070, 172881, 142083, 151916, 122267, 108895, 150517, 3007, 45796,
    192499, 184996, 155821, 173036, 172899, 65430, 40040, 216895, 151212, 145558, 70775, 26088,
    134709, 155348, 250998, 233067, 20114, 65475, 142299, 11018, 136869, 96589, 101189, 35370,
    47457, 73879, 77401, 92774, 242797, 81892, 147800, 79069, 179540, 196945, 67020, 233232,
    115734, 112519, 192444, 197625, 47605, 99069, 180129, 192612, 11964, 187900, 159502, 125843,
    43563, 73733, 122225, 53473, 141144, 99381, 2089, 169060, 45348, 38931, 167761, 52100, 65236,
    8902, 138547, 89762, 175771, 92586, 53597, 81789, 167988, 129966, 46128, 222414, 3141, 198906,
    102419, 96608, 26752, 3241, 52835, 39066, 175336, 3442, 105981, 195178, 62007, 185406, 109447,
    220810, 60578, 12008, 121059, 106797, 109501, 93380, 107076, 11732, 92501, 46317, 4097, 53459,
    127193, 85884, 45696, 164453, 190173, 46208, 211281, 9464, 151048, 164973, 26789, 185176,
    222672, 9564, 108564, 102933, 118807, 18770, 73680, 250780, 102618, 88231, 71656, 35671,
    209302, 112453, 121710, 185425, 88323, 176931, 54630, 74438, 225716, 103172, 188012, 109625,
    130410, 115958, 198962, 74543, 246401, 157614, 229077, 118564, 88416, 254256, 165173, 184179,
    88469, 177051, 36022, 169439, 170999, 229739, 219391, 213445, 88501, 254276, 109877, 177114,
    163002, 254303, 177145, 162392, 145813, 12863, 163814, 110025, 181233, 27154, 188074, 160599,
    254308, 201630, 88636, 195839, 165386, 39431, 150612, 118016, 142877, 148211, 178629, 142981,
    171189, 215128, 254320, 152639, 210971, 208936, 122756, 138953, 219613, 116416, 180613,
    148405, 29298, 13585, 103755, 250874, 100568, 116507, 116559, 209410, 220756, 250085, 216395,
    98417, 186004, 239325, 110572, 110598, 245661, 143457, 187518, 93664, 241487, 253858, 93913,
    116762, 237844, 254337, 93945, 211525, 250588, 204680, 99966, 203109, 37122, 214515, 254360,
    209000, 116908, 32900, 140830, 250603, 79407, 248310, 254383, 123286, 249577, 111106, 237317,
    253477, 5673, 144151, 180668, 254398, 230044, 117074, 62813, 120286, 224873, 14675, 186403,
    254403, 117095, 236923, 250444, 104387, 139540, 144291, 186461, 75563, 112683, 182703, 243743,
    248515, 254419, 216683, 236130, 189327, 191345, 182717]
private theorem eq36c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [117225, 153572, 63111, 80557, 230148, 151433, 37464, 249671, 224122, 117330, 132491, 150834,
    104722, 119332, 254436, 176455, 242565, 57181, 181769, 253516, 254453, 186588, 254466, 239476,
    94844, 213898, 254494, 220430, 254204, 191755, 135614, 205980, 133038, 87026, 197309, 154279,
    228704, 173474, 160178, 95189, 232626, 57838, 162638, 162646, 191823, 223346, 231271, 186906,
    205941, 148880, 15952, 199904, 178963, 16046, 95279, 95303, 16107, 124296, 16174, 97376,
    230290, 197708, 39619, 49947, 68559, 146269, 166792, 112076, 174968, 183115, 168291, 230327,
    246145, 253854, 226241, 58422, 201534, 27887, 145323, 150883, 254509, 240875, 85597, 247042,
    39753, 198535, 95757]
private theorem eq36c450 : m36c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [187296, 39814, 30862, 64965, 30920, 24058, 29346, 158461, 228, 126891, 40771, 197, 420, 16888,
    225219, 44272, 31226, 164015, 50418, 168355, 146628, 70690, 167838, 25098, 41989, 167155,
    167818, 17268, 97495, 44239, 40862, 63941, 6958, 28164, 172721, 38516, 76864, 68786, 31274,
    25252, 29210, 33993, 31415, 97888, 96043, 31332, 115125, 102103, 125046, 26372, 81485, 86000,
    64947, 114280, 60013, 64140, 44605, 68031, 59652, 200668, 68998, 42182, 167268, 233211, 18364,
    91712, 184440, 118999, 40613, 44664, 29572, 113616, 101976, 174495, 914, 17448, 90673, 68450,
    229273, 1166, 1055, 19598, 84467, 134156, 120339, 78700, 187383, 81153, 179954, 140244, 42040,
    51103, 189724, 120719, 91689, 17388, 78611, 51294, 189185, 69174, 193429, 167302, 87657,
    23022, 31988, 86201, 44913, 59831, 168819, 22624, 51065, 87435, 8001, 7826, 40002, 209251,
    127800, 155894, 79713, 164018, 28619, 7468, 1123, 1229, 25516, 128600, 213250, 60369, 206424,
    134246, 113383, 29986, 51835, 213245, 134365, 97664, 69614, 128987, 173152, 101252, 38723,
    1142, 59577, 17832, 51935, 60384, 66169, 60429, 179431, 73770, 91901, 162338, 164519, 66746,
    77068, 183249, 198865, 32442, 225689, 180943, 219159, 71261, 147712, 81535, 34793, 203773,
    152166, 164599, 23416, 155137, 40673, 225311, 10958, 84983, 33838, 28227, 86745, 98344, 3829,
    99044, 117895, 39099, 34875, 168725, 32633, 39176, 122044, 218389, 203157, 10716, 82591,
    96917, 216343, 108200, 68684, 88032, 1375, 81488, 127167, 34601, 180783, 87692, 9619, 114310,
    9640, 28739, 134465, 9153, 2139, 9712, 192329, 122276, 108553, 115216, 45382, 136101, 193687,
    66384, 182268, 79592, 61040, 9286, 97948, 137475, 34838, 98274, 150352, 47338, 188843, 9893,
    149386, 101133, 86683, 11005, 120064, 93207, 35430, 109287, 142388, 47069, 41292, 47587,
    88109, 92792, 2457, 10314, 173118, 190311, 3490, 11421, 30154, 102894, 243631, 39165, 85119,
    117914, 163439, 106014, 52342, 198762, 147979, 198924, 109462, 18712, 194792, 200255, 26902,
    93004, 54533, 86607, 234113, 106803, 82516, 88022, 203195, 77464, 93447, 127994, 130247,
    219445, 229402, 165330, 254523, 110065, 83077, 39452, 150123, 83161, 130857, 41619, 24848,
    160698, 245273, 219468, 83207, 135206, 62560, 149502, 254543, 232440, 222482, 47837, 206078,
    47995, 171447, 157931, 222937, 254556, 224600, 251034, 204627, 21331, 199366, 199389, 232055,
    169803, 204778, 254562, 161305, 211636, 14450, 100342, 198683, 81021, 156938, 62894, 228965,
    63025, 132152, 204928, 254587, 56971, 230553, 219846, 132399, 234832, 224935, 148699, 123738,
    98545, 136489, 41715, 248910, 114909, 72200, 182751, 94820, 254603, 57982, 160199, 254609,
    233801, 98707, 16212, 133516, 245777, 223396, 206788, 223418, 58244, 101584, 133709, 105595,
    169320, 149041, 146520]
private theorem eq37 : m36 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [30845, 70272, 44104, 16804, 63772, 22231, 6816, 96, 28401, 63825, 6923, 25557, 22397, 17051,
    29668, 22382, 167194, 50437, 29461, 50930, 17766, 33601, 113174, 221019, 73962, 65014, 18255,
    112345, 112374, 91838, 70347, 201128, 120920, 19938, 64471, 52209, 176729, 145734, 32380,
    227517, 248807, 130895, 58147, 105801]
private theorem eq38 : m37 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [30845, 22231, 6816, 22284, 44124, 22382, 126866, 179035, 44345, 178288, 68978, 29668, 29467,
    50437, 97540, 50930, 182965, 80742, 102133, 41069, 73060, 33601, 18177, 223577, 234030, 29241,
    194212, 227091, 134322, 221019, 73962, 105993, 91824, 18926, 50892, 84638, 70347, 66070,
    178387, 29433, 187909, 150303, 201128, 170341, 52209, 176729, 179525, 41479, 121490, 128962,
    92843, 227264, 86585, 129708, 170688, 32179, 47649, 160562, 90298, 248807, 130895, 211057,
    227600, 94348, 243538, 217973, 146152, 194580, 159701, 38095, 105573]
private theorem eq39 : m37 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22231, 44124, 22382, 63825, 17114, 197483, 139, 179035, 44356, 6980, 17546, 22571, 17312,
    44345, 66006, 68978, 17016, 180711, 174242, 25605, 188650, 68072, 159436, 236649, 145474, 699,
    50930, 33578, 51364, 124845, 45032, 97540, 182965, 102133, 231718, 189801, 73060, 17717,
    100156, 91824, 1331, 50563, 223577, 59877, 66361, 52209, 121490, 108191, 80698, 18177, 1013,
    112374, 50888, 34037, 222451, 72798, 81674, 51984, 25764, 151827, 19117, 52077, 155833, 92214,
    184286, 3152, 69309, 142380, 99588, 41479, 115596, 227264, 105993, 113442, 107353, 32179,
    121091, 243269, 254637, 250485, 110201, 211057, 86982, 199307, 232102, 254180, 104412, 213849,
    117324, 208246, 186561, 100950, 148999]
private theorem eq40 : m37 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [44104, 70272, 6855, 100707, 17114, 197483, 63825, 114164, 179035, 178288, 31258, 180711, 33578,
    50337, 182965, 29668, 51364, 17766, 17016, 29461, 189801, 167194, 112345, 65872, 17943,
    184888, 99351, 52209, 95876, 17717, 1013, 91824, 84638, 64363, 112478, 151827, 86256, 221019,
    175562, 80905, 92214, 19938, 20042, 176729, 82298, 109127, 32179, 198843, 121091, 108191,
    79848, 252577, 211057, 227600, 86982, 116560, 14255, 250372, 254180, 254655, 232645, 89125]
private theorem eq41 : m37 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [22231, 187296, 22382, 44124, 39814, 22284, 24058, 297, 30920, 126891, 179035, 228, 16888,
    50418, 31226, 40771, 44272, 168359, 68978, 44239, 44356, 29208, 44345, 50296, 17016, 33993,
    76864, 29572, 22807, 17312, 31274, 80698, 86000, 31789, 87610, 96043, 18364, 182965, 68031,
    84375, 42182, 91676, 44605, 68444, 124845, 18177, 50605, 31923, 31332, 86201, 188650, 125106,
    1331, 18926, 141792, 17388, 120339, 236649, 31506, 91824, 97540, 60013, 233209, 7106, 174495,
    71109, 80742, 19598, 91712, 120633, 87435, 229273, 73060, 178387, 184726, 31988, 914, 44913,
    50930, 8001, 231718, 28619, 59831, 168819, 120719, 91689, 84467, 189185, 155781, 25516, 29788,
    40002, 66361, 50854, 1123, 1375, 7826, 23014, 179954, 51909, 206426, 162338, 61453, 141866,
    183263, 136816, 71261, 46090, 86452, 86639, 33834, 97664, 29006, 3522, 127994, 164018, 95991,
    59877, 10843, 159011, 113329, 45680, 222632, 9712, 159119, 45382, 219159, 163108, 170341,
    51835, 121375, 34793, 213245, 203773, 23408, 34838, 40661, 182401, 54336, 125694, 86745,
    179525, 121490, 99044, 227264, 113442, 238989, 117914, 163439, 18712, 54533, 78508, 151282,
    122176, 82591, 203195, 88293, 71701, 34601, 81674, 87692, 31562, 206282, 114459, 23054,
    169488, 45508, 61040, 97948, 155137, 98274, 40673, 101133, 84896, 79650, 184286, 3152, 35385,
    142380, 109287, 102441, 99588, 47088, 47587, 72515, 182427, 92792, 115596, 196966, 39099,
    197789, 3490, 39165, 164840, 172999, 244601, 32179, 86607, 107609, 217196, 90155, 10629,
    82516, 74126, 66630, 140397, 68684, 27026, 254664, 182504, 103257, 254677, 109915, 213546,
    207605, 20621, 190646, 157716, 218351, 68232, 83175, 160698, 248807, 245273, 152763, 83444,
    246511, 211057, 138997, 149502, 69893, 205756, 199307, 135241, 36784, 215238, 215261, 96994,
    251034, 209973, 21345, 139287, 37160, 204778, 37279, 30446, 230502, 254180, 100342, 198683,
    246031, 148451, 224886, 94348, 14867, 230846, 230555, 111446, 15085, 148699, 117324, 254035,
    57075, 126334, 114909, 72200, 107564, 123831, 209016, 6412, 197726, 94820, 194580, 233772,
    76096, 240803, 182028, 49956, 237475, 133701, 105595, 95778, 89659]
private theorem eq42 : m36 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [30845, 6816, 64965, 126866, 30862, 110, 29346, 420, 42015, 68072, 6958, 146628, 42018, 31415,
    41989, 17448, 42040, 125046, 25098, 225219, 97889, 234030, 40613, 59652, 68998, 134156,
    114280, 17836, 102133, 81153, 209251, 136807, 26372, 51069, 187383, 66070, 29433, 128600,
    115281, 201128, 51935, 29241, 60369, 86536, 134365, 98344, 216341, 140244, 1178, 81488,
    127167, 70347, 248241, 9640, 115357, 61495, 147712, 134322, 66384, 8602, 79592, 53600, 10958,
    86687, 78075, 120064, 142388, 169505, 23515, 47166, 92843, 117895, 168725, 11421, 173152,
    129708, 52342, 198924, 203157, 170692, 183591, 10716, 141134, 12122, 231240, 142763, 83161,
    41619, 219468, 135206, 86982, 167507, 156938, 219794, 204928, 254587, 161495, 56971, 6102,
    98545, 105358, 38095, 105573]
private theorem eq43 : m42 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [31755, 70272, 97485, 6816, 120538, 50394, 150450, 146628, 225218, 137409, 7165, 42015, 64027,
    448, 234077, 68072, 59372, 50475, 180164, 50871, 99356, 78556, 96400, 33578, 125075, 51448,
    140349, 146824, 97889, 97835, 22534, 17723, 118261, 172810, 41247, 651, 7412, 175019, 29433,
    163698, 195346, 96184, 52342, 141134, 134430, 66006, 50959, 26380, 81487, 96215, 25201, 45266,
    128600, 91901, 51984, 156782, 2851, 108602, 101016, 86536, 192388, 46801, 52223, 138469,
    66469, 52263, 46986, 98344, 23515, 175373, 241945, 5189, 193343, 244333, 56360, 162824,
    232055, 254562, 221074, 91217, 15942, 105358, 38095]
private theorem eq44 : m42 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31755, 23972, 6818, 63825, 97485, 150458, 42015, 167824, 31771, 22571, 7165, 68796, 448, 17546,
    225219, 68072, 6980, 97889, 699, 50475, 60220, 172810, 40920, 33578, 180160, 194722, 99356,
    64027, 97835, 192228, 61413, 140349, 151827, 146824, 51817, 78556, 134430, 17723, 26380,
    118261, 41146, 17576, 41247, 651, 50813, 168422, 174242, 113047, 188307, 66718, 77068, 195346,
    96184, 86536, 92214, 92749, 28987, 480, 66006, 1167, 25201, 119843, 203859, 51984, 19117,
    108602, 198865, 151867, 46490, 155833, 45450, 8976, 170737, 46801, 52223, 47420, 120064,
    35430, 66451, 23515, 173152, 223927, 80212, 222937, 234544, 91217, 124724]
private theorem eq45 : m42 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63825, 30862, 197483, 17114, 167824, 70690, 68786, 126866, 139, 7165, 68072, 29346, 225219,
    22571, 38516, 17546, 6980, 699, 172810, 59652, 140266, 174242, 25605, 146628, 167155, 64027,
    39996, 115125, 159436, 40613, 25098, 180711, 42040, 26372, 81487, 134156, 51364, 78700, 33578,
    187383, 192228, 151827, 134365, 69614, 66006, 38723, 81488, 72798, 51065, 194722, 115281,
    60369, 127800, 198865, 92214, 92706, 92741, 98344, 35834, 121517, 190311, 11421, 173152,
    216343, 17723, 79713, 127167, 235524, 184440, 69174, 151899, 9640, 115357, 66169, 51984, 9153,
    121242, 19117, 66746, 77068, 155833, 45450, 195346, 79592, 35020, 10958, 120064, 35430, 84983,
    66469, 47554, 142388, 41479, 176883, 168725, 106014, 107353, 198924, 173208, 60688, 234113,
    31090, 150123, 83161, 130857, 41619, 219468, 135206, 86982, 232440, 116681, 183603, 222937,
    248207, 126260, 161305, 161333, 14450, 224853, 156938, 104412, 56971, 211773, 254701, 100950,
    223396, 172455, 228776]
private theorem eq46 : m42 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [167720, 23972, 22253, 44124, 63825, 150458, 228, 158435, 6980, 136253, 22571, 107138, 17112,
    167824, 7165, 40758, 179033, 7091, 38481, 68796, 44356, 78305, 28164, 50418, 158461, 22807,
    70690, 44400, 44345, 196867, 80698, 44231, 31226, 17316, 17546, 81337, 68072, 51013, 183002,
    17016, 102103, 50296, 64027, 124845, 40873, 699, 40920, 31281, 42182, 76864, 38516, 31332,
    172810, 50605, 187727, 115042, 180711, 86032, 134156, 33578, 167866, 64333, 194722, 31506,
    914, 91824, 162747, 72798, 140258, 182965, 87435, 178387, 59444, 66006, 59632, 71109, 19599,
    174242, 25605, 17766, 17723, 1055, 45032, 164260, 1123, 113181, 231718, 155781, 42358, 18177,
    189724, 42383, 27983, 108584, 192228, 61413, 134246, 54350, 29006, 169035, 41146, 31988, 1331,
    137808, 651, 59877, 119843, 7826, 66688, 206426, 162338, 51817, 134365, 81221, 52223, 3152,
    52255, 92741, 47554, 31025, 178468, 173152, 88151, 3523, 122052, 52342, 113616, 95991, 17576,
    100156, 44991, 127167, 34037, 51364, 244153, 61315, 28739, 203859, 19034, 151831, 122278,
    53500, 213231, 52077, 19150, 66761, 42472, 174645, 71261, 102510, 195346, 81533, 61040, 60522,
    86452, 96486, 25849, 101133, 164947, 26643, 79650, 54401, 194232, 93207, 30070, 47088, 155894,
    152155, 66529, 20332, 30154, 174495, 188650, 125106, 120719, 84467, 69174, 23022, 108902,
    81752, 189227, 114310, 9640, 125204, 198799, 51984, 107049, 187708, 19117, 159119, 198865,
    53532, 2196, 45897, 196925, 45450, 102236, 182260, 35020, 92214, 150352, 174499, 170737,
    119899, 61580, 47420, 147921, 61692, 79809, 184286, 3101, 35430, 66451, 142380, 102441,
    253379, 98346, 99588, 81905, 53821, 66966, 82379, 28987, 35834, 69614, 130063, 173092, 105993,
    53027, 197789, 164840, 41504, 106014, 107353, 71755, 103164, 12208, 254712, 210129, 179385,
    249903, 190551, 254637, 225793, 169604, 244251, 218351, 137036, 231261, 250064, 99279, 199307,
    223927, 36784, 217845, 236043, 114798, 213706, 183603, 222937, 174098, 251034, 122979, 153230,
    234544, 139287, 241695, 248207, 78269, 177632, 104412, 199487, 183968, 211773, 117324, 254720,
    254075, 210520, 6412, 235406, 254603, 239119, 33375, 172455, 218190, 206788, 149041]
private theorem eq47 : m36 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [187296, 22284, 22239, 126891, 114164, 40771, 168359, 44272, 24058, 95818, 68978, 63858, 17268,
    29572, 70627, 184440, 44605, 229273, 30920, 25166, 72462, 31274, 96043, 164018, 81488, 120339,
    233211, 187383, 231871, 97664, 79721, 38723, 60013, 168819, 189185, 213245, 29811, 86745,
    227264, 71294, 39814, 50959, 60220, 24116, 28619, 44913, 51294, 25516, 34453, 115357, 151132,
    18536, 61453, 127800, 121242, 66188, 34793, 98274, 10958, 84983, 66469, 72515, 32633, 11421,
    142244, 157716, 254736, 83161, 224600, 126260, 156938, 230555, 254122, 249823, 87188, 242157,
    239609]
private theorem eq48 : m47 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [97485, 187296, 59130, 22284, 6818, 42015, 22239, 126891, 24058, 40771, 118214, 6907, 95818,
    31771, 29572, 70667, 68978, 78556, 134430, 180730, 60110, 30920, 297, 97889, 38654, 229273,
    168386, 76909, 168819, 141792, 50930, 25516, 129817, 66718, 43966, 227264, 39814, 480, 60220,
    80742, 86201, 60013, 91689, 50813, 113047, 151899, 10843, 218674, 98274, 86639, 53905, 121490,
    192450, 24750, 173208, 170787, 130421, 177200, 142763, 190642, 69893, 30446, 94365, 230555,
    173378, 77810, 249823]
private theorem eq49 : m47 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [97485, 187296, 59130, 22284, 6818, 42013, 22239, 30880, 59170, 118214, 44145, 95818, 63858,
    6907, 114164, 31771, 134430, 25166, 297, 50527, 72394, 180730, 97889, 81462, 170073, 60013,
    209179, 231871, 168386, 76909, 68835, 80742, 197546, 38654, 51294, 60110, 214457, 60993,
    43966, 184814, 146531, 180012, 39810, 480, 60220, 79721, 28619, 18267, 192252, 187690, 151899,
    129817, 151132, 218674, 66718, 66740, 200104, 10958, 174538, 41411, 183275, 53905, 227264,
    192450, 24750, 173208, 170787, 142763, 225833, 94365, 94768, 77810, 249823, 85993]
private theorem eq50 : m47 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [59103, 59116, 42013, 22239, 31771, 6818, 114164, 126891, 44272, 25166, 17268, 39814, 44145,
    63858, 40771, 6907, 184440, 44605, 72462, 69106, 24058, 30920, 65930, 687, 95818, 170073,
    81488, 25516, 231871, 43921, 168386, 68835, 60013, 51294, 187690, 66718, 29986, 184814, 29811,
    201767, 70627, 79721, 24116, 60110, 233211, 192252, 151132, 18536, 8812, 108602, 26565,
    175562, 10958, 20042, 26154, 32633, 11421, 64533, 24750, 243269, 254752, 74667, 233472,
    156938, 62828, 62889, 94287, 186561, 77810, 254122, 249823, 239609]
private theorem eq51 : m47 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [167720, 39814, 63825, 17114, 114164, 228, 6980, 22571, 25166, 420, 24058, 107138, 158461,
    126891, 179035, 197, 30920, 44272, 167824, 16994, 40771, 164011, 68786, 41989, 38481, 64983,
    28164, 50418, 17268, 97495, 41054, 38516, 44400, 70627, 17312, 44239, 76864, 70690, 31226,
    180711, 65007, 17016, 17546, 80698, 63868, 68072, 571, 59523, 42182, 66006, 96043, 29573,
    59652, 699, 40920, 184440, 178387, 170073, 145474, 174242, 233211, 81153, 113616, 68806, 1013,
    91824, 65175, 72798, 134156, 120339, 72946, 167268, 229273, 231871, 64027, 101976, 1055,
    188650, 81487, 60013, 200668, 159436, 25605, 187383, 164018, 45032, 914, 19599, 50563, 44605,
    51364, 155781, 189724, 50959, 79721, 7468, 97540, 33578, 87435, 59877, 42354, 134246, 155894,
    66537, 121517, 17717, 174495, 59632, 1123, 137808, 34037, 189185, 87657, 23022, 34453, 206426,
    53500, 187827, 19201, 81535, 34793, 33834, 92741, 168725, 173152, 85119, 24116, 28619, 100156,
    1375, 59831, 168819, 120715, 51294, 69174, 25516, 167302, 244153, 61297, 34601, 118451, 69163,
    9640, 66169, 112478, 127800, 92010, 198865, 155833, 46574, 71261, 29986, 195346, 182268,
    152166, 164599, 121398, 92214, 134365, 182319, 9893, 10958, 20042, 52209, 81800, 194232,
    52255, 35430, 47554, 142388, 253379, 86745, 98346, 185341, 146976, 3829, 9491, 69614, 105993,
    32633, 20332, 11392, 178468, 30154, 122044, 64533, 107353, 122052, 128852, 51103, 95991,
    50854, 81488, 127167, 248576, 9619, 203476, 189227, 1554, 198799, 51984, 162338, 18536, 8812,
    121242, 222632, 145496, 19117, 66746, 159119, 122276, 115216, 2196, 182249, 52077, 46469,
    164572, 45897, 34982, 147712, 193687, 51835, 61040, 60522, 51849, 175562, 23483, 182401,
    54350, 101133, 52668, 47420, 78083, 61657, 61692, 82298, 3152, 69309, 201767, 84983, 32561,
    102441, 101228, 47069, 99588, 41479, 66966, 68170, 180898, 71294, 190311, 197789, 11421,
    102894, 106014, 198762, 126916, 99692, 147979, 254776, 142244, 26902, 32179, 54533, 60651,
    60688, 234113, 142423, 243269, 103295, 114644, 74667, 236716, 195787, 165330, 254637, 218351,
    254736, 68232, 83161, 156368, 245622, 13031, 250485, 254793, 160698, 219468, 83207, 233369,
    188583, 216752, 114798, 147094, 183603, 222937, 224600, 251034, 122979, 56338, 199389, 228509,
    234544, 193541, 78269, 126260, 165969, 156938, 224886, 228965, 104354, 104412, 231112, 177758,
    63025, 132152, 111430, 230555, 41700, 135479, 211773, 132399, 234832, 213849, 123738, 117324,
    208246, 114909, 186561, 123831, 100950, 250691, 58107, 172455, 235220, 206788, 254808, 208599,
    239609, 149041]
private theorem eq52 : m36 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [70272, 100707, 187297, 30862, 196867, 31258, 115125, 65888, 64965, 148, 43921, 118999, 33993,
    30880, 50503, 64947, 25098, 167818, 29461, 112337, 65872, 31332, 43478, 150303, 146628, 25252,
    184688, 1166, 31988, 91689, 84638, 17766, 184834, 164519, 9153, 38838, 219092, 79592, 9286,
    155137, 225311, 188843, 30104, 149434, 173092, 152155, 86607, 4585, 254523, 116322, 116679,
    227757, 14255, 250372, 186291, 57982, 98707]
private theorem eq53 : m52 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [44116, 22253, 7091, 30862, 150458, 196867, 33993, 31415, 140244, 31274, 118999, 183002, 44702,
    64947, 25098, 124845, 172810, 162747, 102103, 87610, 44345, 46389, 71109, 113181, 1331, 97664,
    139, 18177, 125106, 91689, 28739, 24399, 225689, 219159, 213245, 96482, 152155, 88151, 146628,
    1166, 31332, 31988, 44991, 44913, 91651, 84467, 59577, 192228, 119843, 7826, 17766, 40002,
    114310, 9153, 213231, 19150, 113383, 136097, 225311, 86683, 120064, 109287, 173092, 29006,
    229112, 86607, 116681, 204778, 177632, 211811, 235406, 57982, 16212]
private theorem eq54 : m52 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [59103, 44116, 59116, 22253, 7165, 7091, 30880, 150458, 42013, 40758, 95818, 51013, 44145,
    43921, 129347, 31268, 183002, 50296, 196867, 139, 148, 113181, 172810, 71109, 1331, 225689,
    163740, 96482, 20016, 164947, 169035, 31332, 68835, 65930, 46389, 41146, 31988, 27983, 91651,
    84467, 187690, 119843, 7826, 61315, 114310, 108602, 19150, 219092, 184814, 225311, 79650,
    152155, 210129, 179385, 116681, 36784, 236043, 204778, 62889, 132632, 235406, 145173]
private theorem eq55 : m52 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [6789]
private theorem eq56 : m52 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-2,1) (1,0,1) R03.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-4,-1) (1,0,1) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-4,-3) (1,0,1) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-8,-5) (1,0,1) R03.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-8,-7) (1,0,1) R03.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-8,-7) (1,0,1) R03.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-8,-5) (1,0,1) R03.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-4,-3) (1,0,1) R03.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-8,-1) (1,0,1) R03.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-8,-3) (1,0,1) R03.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-8,-3) (1,0,1) R03.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-8,-1) (1,0,1) R03.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-4,-1) (1,0,1) R03.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-8,-1) (1,0,1) R03.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-8,-3) (1,0,1) R03.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-8,-3) (1,0,1) R03.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-8,-1) (1,0,1) R03.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-4,-1) (1,0,1) R03.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-8,-5) (1,0,1) R03.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-8,-7) (1,0,1) R03.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-8,-7) (1,0,1) R03.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-8,-5) (1,0,1) R03.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-4,-3) (1,0,1) R03.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-8,-5) (1,0,1) R03.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-8,-7) (1,0,1) R03.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-8,-7) (1,0,1) R03.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-8,-5) (1,0,1) R03.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-4,-3) (1,0,1) R03.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-8,-1) (1,0,1) R03.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-8,-3) (1,0,1) R03.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-8,-3) (1,0,1) R03.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-8,-1) (1,0,1) R03.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-4,-1) (1,0,1) R03.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-8,7) (1,0,1) R03.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-8,5) (1,0,1) R03.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-8,5) (1,0,1) R03.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-8,7) (1,0,1) R03.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-4,3) (1,0,1) R03.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-8,3) (1,0,1) R03.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-8,1) (1,0,1) R03.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-8,1) (1,0,1) R03.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-8,3) (1,0,1) R03.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-4,1) (1,0,1) R03.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-8,3) (1,0,1) R03.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-8,1) (1,0,1) R03.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-8,1) (1,0,1) R03.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-8,3) (1,0,1) R03.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-4,1) (1,0,1) R03.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-8,7) (1,0,1) R03.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-8,5) (1,0,1) R03.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-8,5) (1,0,1) R03.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-8,7) (1,0,1) R03.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-4,3) (1,0,1) R03.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,2,4) (0,-1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 17 23 dirs17 dirs23 (1,2,4) (0,-1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo2.R03.NegY
