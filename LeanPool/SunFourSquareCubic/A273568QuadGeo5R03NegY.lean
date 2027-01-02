/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R03Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R03.NegY
/-- Packed bitset 0 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask0 : Nat := sunMask% [
  "ff1335f55557f11155f11f15f15f95f151bfff99bdf91117f31f9dff55d5fffffff3991g14/9f9ddf7f575",
  "f3f337g13/3915f15113f511117911111911f71d555d51f55bf1f1331f9ff53f31f9f5f5555ffffffb1991",
  "3g12/1991f1f7f7773ffb33g138/191171f9111319f1199999995d55d5ffffff9f913ffffffffb119d5f55",
  "57ffffff3bbb33g12/19911f5fd5f53bf333g18/11513ff1111ff3333f9111ff999f9ff551bf1f3d3ff951",
  "1ff3159f5f55ffffffff33f95g13/11b11ff7d5ff33f33g13/9311ff3bf3fb73f373bffbbbbbf33f33f3f3",
  "33fbbffff3b7g10/bg31/33f3f377ff7777ff77g12/33f7739111b5d111b3ffffff913191f333b39151ffd",
  "f55f7g12/dff5d5ffffffb3bbb3g12/919195d7d5f5f3f3b3g12/b311d71f15315111f3ffffff911111113",
  "1911155bf5f5575f9511ff31fdf5f5f5dffffff3f9f11g12/1391f557d57f3bf3bg13/33135ffd557551f1",
  "3331113191f111111991ffffff1f1f31f91953f31f9d5f5f55ffffff319b19g12/15951f57f575f3f333g1",
  "8/5f513f53511ff1f11f99513f1f519f1155bf1ff13fff55fff3519f5f555fffffff33dd1g13/11f15f57d",
  "57g19/13515f11ff3151ff3311ff5191ff1911g10/3fff33f9ff93f7ffdddfffdfffffff31ff11g12/51ff",
  "195fff7533ff37g12/33ff53f5d5755f9117199f11d5991133fbb355d5ff1f9f31fdf5d7f7919d5ff555ff",
  "ffff319953g12/119191ffffff3bf333g12/139153f33733fbbfbff73737ffffffff37b3ffffffff3f33fb",
  "3773f7f7ffff7777fffffff3bf33g13/3b733fffffff3f733g13/33f73bbbfffd9b99bddfddd9bb99999b9",
  "9999fdbffffffff9b99bffffffdffdddfffffff9b999g12/99b999dffdfdfbfbbbg12/9bbddb7111355111",
  "ff711115d1111f519195g19/755ddff5555fffffff19995g12/51d155dfdffd73f337g12/7333775f5f7f5",
  "f7f5f5f5f5fdf7f5f5f5fdf5f5fffff7fffff5f5fff5fdf5f7f5fffffffffdg15/5fdf5f5fdf7f7fff7g13",
  "/5f5f5f1111b1d9999b5113119fb999311f911951ff9f9131fb1113f3319dff55dfffffff31f9f9g18/5fd",
  "f753ffb3g13/131553f73333fffffffbbbbbf77777f373f3f377ffff3f33fb3b33f333bfff7777fffffffb",
  "bbbg20/7f777f3f333g13/33373fffbbbfbfbbbbbfbbbbbfbbbbbfbbbbffbffbffbbbfbfbbbg18/bbfbbg2",
  "5/bffbbbg18/119d3155d5573bb733ffffff7fb7bb11d5bf1f9531fbb733f3b7bf5ff575ffffffb19f11g1",
  "2/33b73357d575f3f7b3g12/1795d31155f1515ffb1515f19115ff111ff11155ffff9df9f9dffbffffff5f",
  "d5f5ffffff31fff1g12/b3b7f377fff7g18/3337f31f9f31ffffff1f1f13ff1f111f1ff15f5fffff1f31ff",
  "9f13ff1f9d5f5fd5ffffff3f9f1g15/9f115fdff5ffff33g12/9fffdb19f1b159d99319f15199d11119d99",
  "919ffbf1fd1f1f9d11ffbf3bf5fd555ffffff7fdd55g12/19d1115fd575g18/3bd1f31911315111bf11151",
  "fdf9999315191115fbf1f1131f91193fb519d5f5d5fffffff3f9911g13/19115f7d57733ff33g12/131f53"]

/-- Packed bitset 1 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask1 : Nat := sunMask% [
  "ff1335f55557f11155f11f15f15f95f151bfff99bdf91117f31f9dff5555fffffff3991g14/9f9ddf7f575",
  "f3f337g13/3115f15113f511117111111911f715555d51f55bf1f1331f9ff53f31f9f5f5555ffffff31991",
  "3g12/1191f1f7f7773ff333g138/191171f9111319f1199999995d55d5ffffff1f113ffffffffb119d5f55",
  "57ffffff3bbb33g12/19911f5fd5f53bf333g18/11513ff1111ff3333f9111ff999f9ff551bf1f353ff951",
  "1ff3159f5f55ffffffff33f95g13/11b11ff7d5ff33f33g13/1311ff33f37b73f373bffbbbb3f33f33f3f3",
  "33f3bffff337g10/bg31/33f3f377f77777f777g12/33f7739111b5d111b3ffffff913191f333b39151ffd",
  "f55f7g12/dff5d5ffffffb3bbb3g12/919195d7d5f5f3f3b3g12/b311d71f15315111f3ffffff911111113",
  "1911155bf5f5575f9511ff31fdf5f5f5dffffff3f9f11g12/1391f557d57f33f33g13/33135ff5557551f1",
  "3331113191f111111191ffffff1f1f31f91153f31f9d5f5f55ffffff319b19g12/15951f57f575f3f333g1",
  "8/5f513f53511ff1711f91513f1f519f1155bf1ff13fff55fff3519f5f555fffffff33dd1g13/11f15f57d",
  "57g19/13515f11ff3151ff3311ff5191ff1911g10/3fff33f9ff13f7ffdddfffdfffffff31ff11g12/51ff",
  "1957ff7533ff37g12/33ff53f5d5755f9117119f11d5911133f3b355d5ff1f9f31fdf557f7919d5ff555ff",
  "ffff319953g12/119111ffffff33f333g12/139153f33733fbbfbff73737ffffffff37b3ffffffff3733fb",
  "3773f7f7ffff7777fffffff3bf33g13/3b733fffffff3f733g13/33773bbbfffd9b99bddfddd9bb99999b9",
  "9999fdbffffffff9b99bffffffdffdddfffffff9b999g12/99b999dffdfdfbfbbbg12/9bbddb7111355111",
  "ff711115d1111f511195g19/755ddff5555fffffff19915g12/51d155dfdffd73f337g12/7333775f5f7f5",
  "f7f5f5f5f5fdf7f5f5f5fdf5f5fffff7fffff5f5fff5fdf5f7f5fffffffffdg15/5fdf5f5fdf7f7fff7g13",
  "/5f5f5f111131d9999b5113119fb999311f911151ff1f1131fb1113f3319dff555fffffff31f9f9g18/5fd",
  "f753ff33g13/131553f73333fffffffbbbbbf77777f373f3f377ffff3f33fb3333f333bfff7777fffffffb",
  "bbbg20/7f777f3f333g13/33373fffbbbfbfbbbbbfbbbbbfbbbbbfbbbbffbffbffbbbfbfbbbg18/bbfbbg2",
  "5/bffbbbg18/11953155d55733b733ffffff7fb7bb11d5bf1f9531fbb733f3b7bf5ff575ffffff319f11g1",
  "2/33b73357d575f3f7b3g12/1795d31155f1515ffb1515f19115ff111ff11155ffff9df9f9dffbffffff5f",
  "55f5ffffff31fff1g12/33b7f377fff7g18/3337f31f1f31ffffff1f1f13ff1f111f1ff15f5fffff1f31ff",
  "1f13ff1f9d5f5f55ffffff3f9f1g15/9f115fdf75ffff33g12/9fffdb19f13159d11319f15199d11119d19",
  "919ffbf1fd1f1f9d11ffbf3bf5fd555ffffff7fdd55g12/19d1115fd575g18/3bd1f311113151113f11151",
  "fdf9999315191115fbf1f1131f91113f3519d5f555fffffff3f9911g13/19115f7d57733ff33g12/131f53"]

/-- Packed bitset 2 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask2 : Nat := sunMask% [
  "ffbfbg28/9bffffffffdffdg11/dffffffffbbg16/9fffdfffffffbfbg15/bb9dg10/bffffffff99g10/dg",
  "12/dfffffbffffdffffdffffffb9fbfbg12/99fff9fffffffffbg141/dbg15/b9b9bbg27/bfdg12/bbbbbb",
  "g12/bbfffffffffdfbffbbg22/bfffffbfffffffbfbbg11/bbfbg15/bg13/bffbg29/bg27/bfbfbffffffb",
  "bffbg10/bbfffffbg44/bfffbg24/bbffffffbfbdfbffbbffffffbbbbbbfffffffffbg32/bbbbbbg12/bff",
  "ffdfffffdg22/dfffbfb9fffbfffffffffdbb9bg17/dg16/dfffffffffbfbg18/dfffffffffbg21/dg16/9",
  "ffdfbg19/dfdfffbfffddffffdffffffb9bff9g12/ddffffdffffdg28/bffffbbfffffff9ffdbffffffffd",
  "fdff9ff9fffffdfffbf9fffffddg10/ddg13/9g29/dfffdg122/dfffdfffbfffffffffdb99bg16/b9fffff",
  "ffffdddfffdfdfffffffdb9dg14/9g11/bfbbbg13/bb9dg139/dfbb9bffffffddffbffffffffdffdffffff",
  "fdffffdfffffffdbbf9g18/dffffdg82/ddfffffffffdddg169/dfffffbfbfbffffff9ff9g14/9ff9g26/b",
  "bf9fbg18/dffffdfffbg15/bfddbffffbbg34/bbfffffffbfbg15/bbfbg29/bbg13/bg128/b9g33/df9g10",
  "/bg15/bf99g17/bfffdfdffffbbg14/bddffffffbfbfffbffffff99fdffffffffd9fdfffffdfdfdg13/dff",
  "ffffffb9fffdg12/bbfffbg24/bbffffffbfb9g14/bf9bg16/bdffffdfffff9dg14/bf9g18/9dffffdffff",
  "bbg12/bfffdbfdfffbfbfffbffffffbbfffbffffffd9ffffbffffffdfffffbg20/dg14/bfffbg24/bffffb",
  "fffffffffbg10/b9fffffffff9ffffbff9fdfdfdfffbf9fffffdffffffffbff9fdg13/bfffffffdfffbg22",
  "/"]

/-- Packed bitset 3 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask3 : Nat := sunMask% [
  "ffbg30/9g24/dffffffffbbg20/dfffffffbfbg17/dg20/bbg46/bbfbfbg27/bg142/bg15/b9bbbbg42/bb",
  "bbbbg23/dfbffbbg36/bfbg12/bg32/bg32/bg38/bfffbg99/bffdg12/bbbbbbfffffffffbg32/bbbbbbg1",
  "7/dfffffdg26/bff9g13/dbffbg34/dfffffffffbfbg18/dg168/bfffbffffffffdg38/dg174/dg14/bbdb",
  "g17/9g10/ddfffffdffffffffb9dg28/bfbg158/bb9bfffffffdg11/dffdg12/dfffffffdbbfdg23/dg93/",
  "dfdg186/dg17/bg29/bbf9fbg18/dffffdfffbg25/bg35/bg26/bg32/bg143/9g35/9g26/bf99g23/dffff",
  "bg37/bg121/bg47/bfbg30/bg48/ddg11/dg26/dg69/bbfffffffff9ffffbffbfffdfdg20/bff9g23/dfff",
  "bg22/"]

/-- Packed bitset 4 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask4 : Nat := sunMask% [
  "ffbg30/bbg32/bbg28/bfbg29/bffffffff99g10/dg12/dg22/b9fbfbg12/9dfff9fffffffffbg142/bg15",
  "/bbbbbbg42/bbbbbbg12/bg10/dfbffbbg28/bfffffffffbbg11/bbg31/bffbg29/bg38/bfffbg11/bg54/",
  "bg32/bffdfbffbbffffffbbbbbbg42/bbbbbbg12/bffffdfffffdg26/bff9fffbfffffffffdbb9bg34/dff",
  "fffffffbfbg18/dfffffffffbg149/bbfffffff9fffbffffffffdfdffdffdg29/ddg13/9g160/dg14/bffb",
  "g17/9g10/ddfffffdg10/dg30/bg14/b9g144/dfffffffddg11/dffdg12/dfffffffdfffdg18/dffffdg93",
  "/ddg176/bfffbffffffdg17/bff9g26/bbfdfbg18/dffffffffbg15/bfffbfffffbg43/bg17/bbg176/9g3",
  "5/9g29/9g17/bfffffdfffffbg14/bg125/bff9g14/bfdg23/dfffffddg14/bg20/9g11/bg17/bfffffbff",
  "fffbg11/bffffffddffffbg33/dg18/bg29/bfffffffffbg10/bbfffffffffbfffffffdfffdfdfffbfbg14",
  "/bff9g23/dfffbg22/"]

/-- Packed bitset 5 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask5 : Nat := sunMask% [
  "g33/bg33/bbg47/bbg11/bffffffff99g23/dg15/dffffffb9fbfbg12/9ffff9fffffffffbg142/bg15/bb",
  "bbbbg27/bfdg12/bbbbbbg12/bg10/dfbffbbg22/bfffffbfffffffffbbg11/bg18/bg13/bffbg29/bg38/",
  "bfffbg66/bg34/bdfbffbbffffffbbbbbbg42/bbbbbbg12/bffffdfffffdg22/dfffbfb9fffbfffffffffd",
  "bbbbg44/bfbg18/dfffffffffbg38/9ffffbg19/dfdfffffffddffffdffffffb9fff9g12/dfffffdffffdg",
  "28/bffffbbfffffffbfffbg10/dff9ffbg11/9g17/ddg13/9g160/dfffbg10/bbbbg16/b9fffffffffdddf",
  "ffdfdffffffffbfdg29/bbg14/bfdg139/dfffdfffffffdg12/dffdfffffffdg12/dfffdg18/dffffdg93/",
  "ddg170/dfffffbfbfbffffff9g17/bg29/bbf9fbg18/dg24/bfdfbfffffbg61/bbg176/dg35/dg26/bffdg",
  "23/dg31/bg10/99g10/dffdfffffffdg15/dffffffffbffffdg12/bffffbg32/bfb9g34/bfffffdfffffdd",
  "g14/bfbg47/dffdfffffbg10/bbg16/bg92/bg10/bg24/dfffff9fffffdffffffffbg26/dfffbg22/"]

/-- Packed bitset 6 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask6 : Nat := sunMask% [
  "fffffff7f777fffffffdffddf57fd5ff7g10/dffdff77fffff77d7fffffff7ff5g18/df7f775g21/7dff5d",
  "f7f57df7fffffffd55f7dd55ffd7f5g10/dfffff75fff7f5f7dfffffff7g16/5fdffdf7ff7g145/5ddf7g3",
  "4/77fffffffff57dd7f77f7g24/5fd77f5fdff5fff77g19/7fff7ff7ff7fffffffff7g19/7fff7f7ff777g",
  "14/77ff7g20/7f7fff7f7g15/777ffffffff7ff7g12/7f7ff7g59/7ff7fffffffff7g17/7ff5dff5f7dff7",
  "fffffff77ff7f777f7fffffffff7f7g15/7dg27/d7f5f7d7f5f7f7g15/757f75fdf755fdff7ffffffd55f5",
  "755ffd7555fffffff77g14/7f5fffffff7fdf7g13/57dff577dg22/75f5fffffff57fff7ffffffdg24/dff",
  "fff77ffd5f7ff5ffffff77fffdg12/57ffff5ffff5f7g22/7fdf7f7fd77fffffffff7f7f7f5fdffd5fffff",
  "f77fff5ffff75fdf7f575fffffff7fdf5g13/7ff77f77f77g20/7575g122/ddffd7fd777fffffff5df5d77",
  "fff775dfffffff77fffffffff7dd7ff755ffffff77df5g13/77d7f5g10/7g14/7df57ffff77g21/7f7g10/",
  "7ffffffff7f7ffff7777g10/7g14/7f77ffffffff7f7g16/7f77g18/dffffdfdfffdddg11/dg10/dg16/dg",
  "18/dffffdg30/57f7g46/7755g10/ddg12/57f775fffffdf7f7g15/7f777ffdfffdg11/dg11/dfdg17/dg3",
  "3/dfdfffffdg23/dfffd5dff5dfdfffffffffdfffddfddfdfddfffffff7f7ff7ff7ffffffff57ffffffff7",
  "7g22/5fdf7dg19/7d7fff7g29/77g16/777ffff7g34/7f7fffff7g15/7f7g123/5df75ffd777g15/7g11/7",
  "7fffff77f7fffffff775ffffffffdfddg13/7ff77f7df75f7f7g15/7d7df55fff557dfffffffffdd5fff55",
  "fff55f5g11/dfffffffff5fd7ffffffff7ffffdg13/7f7f7g26/77f75fdf7g15/df5f5f5fffdfdfffffff7",
  "fffdf5fff5fdf7g11/7fdf5g17/7f5fdfffffff7g17/df5dffffdfdg13/7fdddfdffdg34/7fdf7g13/7fff",
  "7g37/5fdfffffffffdfdfdfffffdd575fffffff77ff5fd7ff5fff5f5f5fffffff7fdf5dg14/dffdf7df77f",
  "7ff7g15/7f7f"]

/-- Packed bitset 7 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask7 : Nat := sunMask% [
  "g138/ddg39/dg24/dffffdg151/dg51/dg41/dg265/dfffdg83/dfffffdg29/dg13/dg69/dg48/dg24/dff",
  "fffffffddffffdg11/dg12/dfffffdffffdg82/dg11/dg170/dfffdg13/dffdg29/ddfffffdg10/dg47/dg",
  "139/dg24/dg10/dg16/dg18/dffffdg94/dg18/dg151/dg16/dg346/dg65/dg23/dg42/ddg10/dg111/dff",
  "fffffdg15/dfffffdg65/dffdg189/dg48/"]

/-- Packed bitset 8 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask8 : Nat := sunMask% [
  "g24/333f337f3bbfffffffb3b33b333333ffffff333733bbbbbb7ffff3ffffff37f373f77777337333b733",
  "3g19/111179ffffff19931f315519ff9999ffffff15115b1f559975555d1135f9bbbbbb1ffff9ffffff151",
  "f79d7575f13193911b119ffffffff3119g138/199911g18/1111135513d57777771ff5119b99991ffff1ff",
  "ffff151151d75d5513f131g13/31111ffffff511315ffffff5993f5ffffffdf1b95ffffff11531711131f5",
  "5575f191715bbbbbf1ffff5ffffffddffddffffd51313b511131dfffffff333f5ffffff333f7bffffff3bb",
  "77b33337bffbffbg13/7777f7f777f33377fffffff3ffffbfffffff7b37bff77ff33337b337f7bfffffffb",
  "337bffffff511311ffffff3bb3333113115f1f91ffffff11135b11f311ffffff999f99999b991ffff1ffff",
  "ff1ff351f7ff55131779111311fffffff31313fffffff11339fffffff99339f1f339ff9fb9fffffff5577f",
  "f3333bf55f7df137f9f99bb9fffff9fffffff517fdfffffff31339g13/3333bffffff11fff1ffffff19f19",
  "33ffb115f19b1ffffff11d993999f99555f551515119999d99ffff9ffffff555555d7755513133111f791f",
  "ffffff39111ffffff91f11fffffff9ff53fb1f11fdffdffffffff93fffff1f95ffff5df91f51f9ff99f9g1",
  "1/9df15ff7f55ff3f13g14/3f17fffffff37ff33ffffff3bff333bff337fffb3ffffff3fff3377ff7777ff",
  "f73fff3bffffff3ffff7ffffff37ff73f7ff7733ff3333ff33fffffff3ff33ffffff111115fffffffd9119",
  "75f555g18/111111555555f115119df9999ffff1ffffff155155d7d5d5139131151f11fffffff31115g19/",
  "99131333531g12/1311f35911f15d557511f5319b99bf1ffff1ffffff5511ffdf55751711f11f1331fffff",
  "fff5575g18/199f91311f155f1ff1ffffff111f13111f31555f55119f11d99ff91ffff1ffffff37ff7fd75",
  "f55131ff1f11f11g18/11311g13/3131115f3991ffffff113313557555fffffff5755599b9991ffff1ffff",
  "fff5b151d775551331b199f9b9fffffff33115g126/9f99bbffffff1f91333f11b3g12/7f33331f1133ff5",
  "5779f15339ff9bbdffffbffffff1f1173dff577ffffff1f1333ffffffff1133ffffff511111ffffff7ff77",
  "f7111355f1999ffffff51111b5111f1555575511511d9999fdffff1ffffff551151d7555f5f113f511111f",
  "fffffffdf11g126/9915f1ffffffd99ff1b9fdf1ff3ff3ffffffdd55f7991ff1g12/99bdf99ffff1ffffff",
  "bf37f3ff5ff59bf5f19f17f1fffffffb15f3ffffff1151f1ffffff1993f1315ff15f19f1ffffff5555f7ff",
  "ffff5555ff91bff9bbbbfb1ffff1ffffff1511f1f755f513fff91111f1fffffffb33f7ffffff111f95ffff",
  "ff999f99311f315f9fb1ffffff511f13111f1177ff77151f159f9fbd1g12/5ff51f7ff77f31f71111f1dff",
  "fffff31f9fffffff337f73ffffff199f73b99fd9g18/131f51dddfdd111f519f9fd91ffff1ffffff551f71",
  "ffffff1f1f71111ff1ffffffff1f51ffffff3ff39fffffff9f99dd3115355f19d5ffffff11119711519555",
  "5d5fffffff9999dd1ffff5ffffff1519f5f75575131335111115fffffff37337"]

/-- Packed bitset 9 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask9 : Nat := sunMask% [
  "g24/333f337f3bbfffffff33b33b333333ffffff333733bbbbbb7ffff3ffffff37f373f777773373333733",
  "3g19/111179ffffff19931f315519ff9999ffffff15115b1f559975555d1135f9bbbbbb1ffff9ffffff151",
  "f79d7575f13193911b119ffffffff3119g138/199911g18/1111135513d57777771ff5119b99991ffff1ff",
  "ffff151151d75d5513f131g13/31111ffffff511315ffffff5993f5ffffff5f1b95ffffff11531711131f5",
  "5575f111715bbbbbf1ffff5ffffffddffddffffd51313b511131dfffffff333f5ffffff333f7bffffff3bb",
  "77b33337bffbffbg12/77777f7f777f33377fffffff3ffffbffffff77b37bff77ff33337b337f7bfffffff",
  "3337bffffff511311ffffff3bb3333113115f1f91ffffff11135b11f311ffffff999f99999b991ffff1fff",
  "fff1ff351f7ff55131779111311fffffff31313fffffff11339fffffff99339f1f339ff9fb9fffffff5577",
  "ff3333bf55f7df137f9f99bb9fffff9fffffff517fdfffffff31339g13/3333bffffff11fff1ffffff19f1",
  "933ffb115f19b1ffffff11d993999f99555f551515119999d99ffff9ffffff555555d7755513133111f791",
  "fffffff39111ffffff91f11fffffff9ff53fb1f11fdffdffffffff93fffff1f95ffff5df91f51f9ff99f9g",
  "11/95f15ff7f55ff3f13g14/3f17fffffff37ff33ffffff3bff3333ff337fffb3ffffff3fff3377ff7777f",
  "ff73fff3bffffff3ffff7ffffff37ff73f7ff7733ff3333ff33fffffff3ff33ffffff111115fffffffd911",
  "975f555g18/111111555555f115119df9991ffff1ffffff155155d7d5d5139131151f11fffffff31115g19",
  "/99131333531g12/1311f35111f155557511f5319b99bf1ffff1ffffff5511ffdf55751711f11f1331ffff",
  "fff75575g18/199f91311f155f1ff1ffffff111f13111f31555f55119f11d99ff91ffff1ffffff37ff7fd7",
  "5f55131ff1f11f11g18/11311g13/3131115f3991ffffff113313557555fffffff5755599b9991ffff1fff",
  "ffff5b151d775551331b199f9b9fffffff33115g126/9f99bbffffff1f91333f11b3g12/7f33331f1133ff",
  "55771f15339ff9bbdffffbffffff1f1173dff577ffffff1f1333ffffffff1133ffffff511111ffffff7ff7",
  "7f7111355f1999ffffff51111b5111f1555575511511d9999f5ffff1ffffff551151d7555f5f113f511111",
  "ffffffffdf11g126/9915f1ffffffd99ff1b9fdf1ff3ff3ffffffdd55f7991ff1g12/99bdf99ffff1fffff",
  "fbf37f3ff5ff59bf5f19f17f1fffffffb15f3ffffff1151f1ffffff1993f1315ff15f19f1ffffff5555f7f",
  "fffff5555ff11bff9bbbbfb1ffff1ffffff1511f1f755f513fff91111f1fffffffb33f7ffffff111f95fff",
  "fff999f99311f315f9fb1ffffff511f13111f1177ff77151f159f9fbd1g12/5ff51f7ff77f31f71111f1df",
  "ffffff31f9fffffff337f73ffffff199f73b99fd9g18/131f51dddfdd111f519f9fd91ffff1ffffff551f7",
  "1ffffff1f1f71111ff1ffffffff1f51ffffff3ff39fffffff9f99dd3115355f19d5ffffff1111971151955",
  "55d5fffffff9999dd1ffff5ffffff1519f5f75575131335111115fffffff37337"]

/-- Packed bitset 10 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask10 : Nat := sunMask% [
  "g25/33fb3ff7fbffffffff3bf7g20/bbffbfffffbfffffffff77bg10/7ff7777g19/7f3fffffffffd99fff",
  "f15ff9ffdg17/5ffb755ffffbbff9bffffb9g11/179ff9ffffff57g161/99b31g26/13f57777ffffffffbb",
  "9bb99ffff9ffffff1fd37fdfdffd77f77g16/7f1ffffffff3f3fffffffffbbf7g10/bfffffffff7337ff37",
  "3f7f777fffbfbfbffbbfbg23/7ff7ff7f777fffffffff37f7ffffff73ff7bfffffffbff7ff3f7fbg21/7ff",
  "fffffffbg10/bffffbfffffff7f37bffffff77ff7f77ff7g19/733f33fffffffbbb33ffffff5f5f9ffffff",
  "ff9135g14/bff99bb9b9bg12/9ff35dffffddf7f77f7f7f77fffffff33733fffffffb3bfffffffff99f3ff",
  "1fbbfffdfbg20/57f7ffbbfffff9fbg14/79g10/7ff7g14/33fffffffff73fff3ffffffd9fbg21/1fbfffb",
  "fff957fffffffff9bbfbf99ffff9ffffff57fff5dffffdf7f7ff5ff7f5fffffff3fff1fffffff3f3g12/3f",
  "fff39fdg12/3fffff3fb5ffff7dffbff9fbffb9f9g11/9ff35ffffffff7f77g14/3f77g127/7fb377fffff",
  "ffd9b19f7fff7g19/3931955d75ffb9f9fbffbdf9ffff9ffffff57dfd5ffffdd57ff7f55ff75fffffffb9f",
  "9dg25/3f7b9g13/b17f3fb17f1ff577ffbffb9ff9fbg14/797ffffdffdf7f7ffffdffdffffffff5775g18/",
  "db9ff5f19ff5ff5g10/99ffff71ff1557ffffb9ff9fb9ff9g18/dfdffddffffff57ff5g19/b33g23/bbfff",
  "fffff9fb9g17/ddfbbb9f9ffffdfffffff7f355ffffddd7f7g15/3f715g130/bbffffffdfdfffffdfbg15/",
  "7f33ffffffff5f7fffffffbfffbbdffffbg24/7f7f77ffffffff5f33ffffff73f3b3g13/bbbff7f7g10/33",
  "3bff333f3777g10/bbbbg25/7fffff777ff7g10/b3g128/b7f7g33/7f7fb9ff5g13/bbffdfffffdfffffff",
  "fb7f7ffdffdfff7ffffd7g10/dfffffffff777bfbffffffd99bfff55ff5g13/ddg10/557fffbbffdbbfbfb",
  "9ffff9g14/dffdf7ffff5577g10/77f7ffffffff7g11/9f9ff91fffdfdfbffffffffd1f1fff1f1f7fff7ff",
  "f9f9fbf9fbf9g15/5g11/7f5d5f5g11/9fffffff737f7fffffffd99f73f99fdg20/33f73fffffffb9ffbbf",
  "9ffb9ffffbffffff5f9f73g12/575ff7ffffffff1ff3g10/bfffffffdf9ffdff5fb55f5fdfffffffff1f97",
  "ff5ff75f5f5fffffffbf9fdd9ffffdffffff9f9ffdffdffd5fff7f5fdf5fffffffff7f37"]

/-- Packed bitset 11 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask11 : Nat := sunMask% [
  "g25/77ff7ff7g70/77g21/7g11/dffffff75ffdffdg17/5fffff5g27/5fdffdffffff77g193/7f57ff7g26",
  "/7ff77fdffffd7ff77g145/77g14/7ff7g70/77ff7g26/7g62/dg16/7fdfffffff7f7g15/7f7g21/dff7ff",
  "5ffffffdg25/7fffffffffdg16/7dg28/77fffffffff77fff7ffffffddg34/5g16/dg12/57ffffdffffdf7",
  "f7ff7ff7f7fffffff7fff5fffffffff7g12/7ffff7g24/dffff7dg11/dg13/dff77g26/7f77g127/7ff77f",
  "fffffffdff5df7g25/7dd7ff75g11/dg13/77dffdffffff7fff7ff5fffdffffffffdfddg25/7g18/7ff7ff",
  "f7f7ff777g26/7f7g11/7g16/7f77g18/dffff5f5fff5ff7g21/dg16/dg18/dffffdffffffff7ff7g82/dg",
  "18/dfffffdg162/dfffffffdg17/7ff7ffffffff5f7g57/7f7g33/7g11/7g11/7g39/7fffff777g144/7f7",
  "g35/7fffff7g17/dg15/7f7ffdffdfff7g16/dfffffffff77g10/ddfffff55g30/7g34/dfffffffff5ff7g",
  "10/77g24/dfffdfffdfdg13/7fffdfdf7g13/dg19/7g11/7fffdfdg11/dg19/ddfff7g29/7g14/dg15/7ff",
  "ff7g12/5fdg14/7g18/dfffffff5ff57g13/7ff7ff5ff77f5f5fffffffffdfddg14/dffdffdfff7fff7f5f",
  "ffdfffffffff7f7f"]

/-- Packed bitset 12 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask12 : Nat := sunMask% [
  "g138/ddg64/dffffdg203/dg41/dg310/dg23/dg18/dfffffdg43/dg118/dg24/dfffffffffddg16/dg12/",
  "dfffffdffffdg82/dg11/dg13/dg178/dg28/ddg16/dg47/ddg138/dffffdg19/dg10/dg16/dg18/dffffd",
  "g94/dg18/dfffffdg162/dg412/dg23/dg42/ddg23/dg51/dg54/dg15/dfffffdg65/dg139/dg11/dg15/d",
  "fffffffdfffdg11/ddg23/dg24/"]

/-- Packed bitset 13 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask13 : Nat := sunMask% [
  "g25/b3fb7g13/bbg100/b7ff9g31/bbfffffffffdg11/dg12/7g193/3g25/bg21/77g16/7f3g10/bg23/bf",
  "ffffffff737fffffbfff77ffffbfffffffffbg26/7g16/37g251/bg15/9fbbfffffbg21/7g28/7g14/7g14",
  "/7g11/7fff3g31/dfbffffffffdg16/ddffffbffffffdffff5dffffff7f7g15/7fff1fffffff7g19/39fdg",
  "12/bfffffbfbdffff7dffbffffffffdf9g11/dg30/3f7g132/77g17/7g21/7dddff7ffffbfffffffdf9fff",
  "fbffffffdg31/bffdg25/bffbbg14/37fffbf7ffff77fffbfffbg19/7g11/7f7g19/7g25/dfff7g13/dfff",
  "ff7fffddg16/dg18/dg36/bfbg23/bbffffffffdffdg23/dg14/7fff5ffffddg19/3f7f7g131/bg44/7f7g",
  "13/dg43/7ff3g25/bbbg21/bfbffff7g194/7g33/7g25/dg17/7fffffdfff7g27/7fffbg13/d7ff5g13/dg",
  "13/7ffffbfffffffff9ffffbg17/df7g18/77g32/dg13/7f7fffffdfffff7g13/dg27/7g26/bg17/bg46/9",
  "ffffbg11/7g26/7ff3g10/bg15/7fbfdfffdg11/9fffffffff7f5g11/dd9g22/dg24/"]

/-- Packed bitset 14 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask14 : Nat := sunMask% [
  "g26/3ff7g13/bbg43/7g14/77g33/dffffff37ff9g20/7g21/dg11/57g10/57g306/7ff7ff37g44/7ff7ff",
  "ff77g10/37f7g249/bfffffffffdfffff1fbffffffbg20/dff7g26/7g29/33g14/bffffffddg34/57g15/d",
  "fffffbffffff5ffff7dffffff7f7ff7ff7f7fffffff7fff1fffffffbg19/3ffdg12/bffffffff5ffff7dg1",
  "1/dfdg15/5ffffffff7f7g15/3f77g130/bg13/dg26/b3195ff7g12/dffffffbg10/ddffffdd5fffff7g13",
  "/bf9dg25/3fffbg14/3ff3ffb7f1ff77g27/7fffffffffdf7f7g16/77f5g18/dffffdf5bff7g14/bfffff3",
  "ff155g15/dg18/dfffffdfffffff7ff7g82/dg17/ddfffffddg21/ddg130/bbffffffdg37/7f7g13/dffff",
  "bg38/7f33g10/bg14/bbbg15/b3fbfffbbfff77g46/77g185/bffdg17/dg23/dg33/bfbffffffddfffff5f",
  "ff5g25/5f7g14/dffffbg17/dffffff7ff7g11/7f7g25/dffffdg23/7g17/dg54/bg10/ddg30/3ff3g23/b",
  "ffffff7ffff7g14/7ff7ffffffff3ff3g10/bfffffffdffffdff7g17/3fb7fffff77f7f5g11/dddg11/dff",
  "ffdfffffddfffff7g15/37"]

/-- Packed bitset 15 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask15 : Nat := sunMask% [
  "g43/bbbbg14/bffffbbbg15/bffbg38/bffbffffffff99bffffdfffdg29/dfbbff9bfbbfbg12/9dfff9dg1",
  "67/bbb9b9g27/bfdg12/bbb9b9fffff9ffffffbff9f9fffffdg20/b9f9g10/bfffffffffbbg11/bbg10/bb",
  "fffffbfffffffffbfffbffbffbg43/bbffffffffbffffbffffffbffffbg48/bg16/bg29/bfffffffbffbbf",
  "fffffbbbbbbg19/9bfdffffffdfffffff9bff9b9bb9bg12/bffbfdffffddg33/bfffffffffdbbbbfdfffdg",
  "21/bfffffffdfffffffdbfbffffff9fffffffdbffdg48/9df9fbg19/9f9fffbfffddffffdffffffb9f9f9b",
  "ffff9ffffffdffdfddffdfdg19/bf9f9ffffffbffbbfffffff9ffdbffdfddffffdfffffffffbfffffbf9ff",
  "fffddffbffdffffddfbg11/9dfdg27/bfbg131/bg10/bbbbg27/dddfffdfdffbfdfffff9ffffff9g38/b9f",
  "dg44/bffffbg11/bfffbfbbfbg15/bg55/ddfdffdfdg12/dg15/dffffddfdfffdfffffdg12/dfffddg31/b",
  "fbg20/dff99ffffffffdbb9g17/ddf9b99ffffffdfffffffdfdfddffdddg19/bg130/bffbfbffffff9ff9g",
  "23/bg11/dffffffffbffdfbg18/dffdg23/dfbg49/bg17/bbffffffffbg41/bg131/bg59/9fffffbffffff",
  "ffbffbfffffdg20/bfffffffffbffffbffffff9fbbfffffffddffdg23/dfffffff9bffbffbffffbffffffb",
  "fbbfbfffdfdg21/bg27/dfffddg12/dffdfffffddfffffffdffdffffffdg17/dg37/bfffbffffffbbfffbg",
  "46/dfbffffbg11/bg29/bffffffbffbbfffffffbfb9dffdfffdffffdffffffff9f99ffbf9fdfffddffffff",
  "fb9b9ddbffffdffffffbfbbfffffdfdg24/"]

/-- Packed bitset 16 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask16 : Nat := sunMask% [
  "g45/bg15/bfffffbbg69/99g39/dfbfff9bffffbg12/9ffff9g168/bbbbbbg27/bfdg12/bbbbbbg12/bg10",
  "/dg34/bfffffffffbbg12/bg10/bbfffffbfffffffffbfffbffbg61/bffffffbg70/bg29/bfffffffbffbb",
  "ffffffbbbbbbg20/bfdg14/9fff9bbbbbbg12/bffffdfffffdg33/bfffffffffdbbbbg35/dffffffffbfbg",
  "18/dg48/9dfbg21/9f9fffbfffddffffdffffffb9f9f9g12/dfffffdffdfdg33/bbfffffff9fffbg10/dg1",
  "5/bf9fffffddffbffdffffddg13/9g164/bg10/bbbbg27/dddfffdfdffbfffffffdg45/b9fdg142/dg20/d",
  "g15/dfffffffdfffdg18/dffffdg88/ddfdfddg18/dg159/bfbffffff9g38/dffffffffbffdfbg45/dfbg4",
  "9/bg17/bbg242/dg23/dg35/bffffff9ffbffffffffdffdg23/dfffffffbbffbg80/dg21/ddg10/dg62/bg",
  "10/bbfffbg65/bg29/bfffffffffbbfffffffffbfdg22/b9ffff9fffffddfffffffbfbfddg21/dfdg24/"]

/-- Packed bitset 17 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask17 : Nat := sunMask% [
  "g45/bbg14/bffffbbbg15/bg44/bffffffffbbg41/bfffbbffbfbg12/bdfffbg168/bbbbbbg42/bbbbbbg1",
  "2/bg45/bfffffffffbbg23/bbfffffbg13/bffbg61/bffffffbg70/bg29/bfffffffbffbbffffffbbbbbbg",
  "19/9bfdg14/dbffbbbbbbbg12/bg55/bbbbg27/bg16/bfbg14/dg163/bbfffffffbfffbg10/dg15/bfbfff",
  "ffffffbffdffffdg14/9g175/bfbbg28/dffffdffffbg53/bdg152/dg12/dg20/dffdg22/dg36/bg22/dff",
  "dg30/dff9bdbg180/bg54/bffffbg18/dg28/bg49/bg17/bbg242/bg17/bg26/bg14/bffffffbffbffffff",
  "ffdffdg23/dfffffffbbffbg47/bg45/dffffffffdffffffffdffdg62/bfffbfffffffbfffbg65/bg29/bf",
  "ffffffffbg10/bbg21/9fdfffbf9fffffdffffffffbff9g14/bffffffffdg26/"]

/-- Packed bitset 18 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask18 : Nat := sunMask% [
  "g43/bfbg15/bfffffbbg57/bffbffffffffbbfffffdg35/bg22/bdg172/bbbbbbg42/bbb9bbg12/bffffbg",
  "26/b9g12/bfffffffffbbg23/bbfffffbg13/bffbg177/bfffbffffffbbbbbbg20/bg20/bbbbbbbg12/bg5",
  "5/bbbg28/bg16/bfbg14/dg160/bffbbfffffffbfffbffdfdfffffdfffffffffbfffffbfbfffffddffbfff",
  "ffffdg14/9g30/bfbg142/bfbbg28/dffffdg12/bg45/bdg147/dffdg14/dg23/dg22/dfffdg32/bfbg20/",
  "dffddg29/dg20/dffffdffddg151/bffffbffffffbg47/bffffbg18/dg28/bg49/bg17/bbg50/bg131/bg5",
  "9/bg17/bg41/bffffffbg11/dffdg23/dffffffffbffbg47/bg27/dg26/dffffffffdffdg62/bfffbfffff",
  "fbbfffbg65/bg29/bg10/bfffffffffbg25/bg11/dg61/"]

/-- Packed bitset 19 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask19 : Nat := sunMask% [
  "g43/bbg22/bbg18/bg38/bg11/bbbffffdfffdg31/bbg21/bg173/bbbbbbg27/bfdg12/bbb9b9fffff9fff",
  "fffbff9fffffffdg20/bdg12/bfffffffffbbg12/bg10/bbfffffbfffffffffbfffbffbffbg43/bg130/bf",
  "fbbffffffbbbbbbg20/bg16/bfffbbbbbbbg12/bffbg41/bg10/bbbg28/bg16/bfbg15/bg51/bffbg21/9f",
  "9fffffffddg11/b9f9f9bffff9ffffffdffdffdffdg21/bfdf9ffffffbffbbfffffffbfffbffffddffffdf",
  "ffffffffbfffffbf9fffffddffbffdffffddfbg11/9ffdg27/bg144/bfbbg28/ddfffdffffbfdfffffdfff",
  "fffdg38/bdfdg44/bffffbg11/bfffbffbfbg15/bg58/dffdg14/dg23/dfffdfffffdg12/dg36/bfbg20/d",
  "ff99ffffffffdfb9g17/dff9b99ffffffdfffffffffdffdffdddg150/bffffbffffffbg47/bffffbg47/bg",
  "49/bg17/bbg50/bg191/dg14/bffffffffdg35/bffffffbg10/dg27/dffffffffbffbg23/dfdg49/dffffd",
  "g21/dffffffffdffdg62/bg10/bbfffbg48/bffffbg11/bg29/bffffffbfffbfffffffffbffffffffdg16/",
  "9g11/dfffffffbfbfddbffffdffffffbg10/dg24/"]

/-- Packed bitset 20 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask20 : Nat := sunMask% [
  "g25/bbf3g14/bbg22/bbg16/7ff7ff7ff7g31/bffbfbffffffbbbbfff9f7f9fffbfbfffffffdfffffff7ff",
  "ffffffbbf7ffffffffbffffbfffffffdg172/bbbbbbg19/bfbbffff7ffffffffbff7ffbbbbbbfffffbg13/",
  "7ffffffff7g15/b7g12/bfffffffffbbg10/bfbg10/bbfffff3ffff7ffbff7ffbffbffbg43/b7g129/bfff",
  "bffffffbbbbbbg20/bffffbfbfffffffffbfffbbbbbbbfffffbg49/bfbbffffffffbbbbffbfb3fffbg16/3",
  "ff7ffffffffdfffff9bbbg14/5g14/7g14/7g22/bffbfbg19/dfffffdfffdffffff9ffff9fdfffd9ffff9f",
  "fffffdfffffd7g23/3f7fdffffffb7fbbfffffffbfffbffbf1ffdffdfffffffffbfffffbfbfffff7ffb3ff",
  "ffbff99f9g11/dffdfff7fffffffdg15/3f7g128/bfffbfffffffffbfbbfff5fdg22/5dfff7fffff5f9bff",
  "f9f9g11/dfff7g10/dg16/bdfdg25/bbfbbg14/b1fff9f1fdfff7ff93f5f9fbb9bfbg11/d5fdffdffdfdff",
  "fdg17/5fdg25/dff5g14/dff7fffff7g14/dfffddffffdg12/dfff7g31/bbfbg20/dff99g10/77g16/5fff",
  "fb99fbffffdfffffff7fd7fd7fd5dg150/bffffbffffffbg10/bg22/7g13/bffffbdffffbg12/dfff7g24/",
  "bg25/bbg16/bfffffbfffff7g11/bbfdg20/7ffdg152/bg24/bg10/dfffff9fffdg12/b9fffd9g22/dg35/",
  "bffffffbfbffbfffffddffdfbfffffffff5g11/7ffbfffffbffbg23/dfdg20/b7g27/dfffdg16/7ff5ffdf",
  "ffff7ffdfffffffffddg12/5fffff7ff7g20/7g11/bg10/bbfffbfbfffbg36/bffffbg12/ddg33/bg10/bf",
  "ffffffffbffff9ffbfffbfdffffffff9ffbff9fffdffff7ffffffff9bfdffffffdg16/7dg24/"]

/-- Packed bitset 21 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask21 : Nat := sunMask% [
  "g25/bbf3g14/bbg22/bbg16/7g40/bg11/bbbffff9fff9g30/bbg23/dg172/bbbbbbg27/7g11/7ffbbbbbb",
  "fffffbg38/b7g12/bfffffffffbbg12/bg10/bffffff3fffffffbff7ffbffbffbg43/b7g140/bbbbbbg20/",
  "bffffbg11/bfffbbbbbbbfffffbg49/bfbbffffffffbbfbffbfb3g20/bg17/9bbbg14/5g14/7g14/7g22/b",
  "ffbfbg19/dg16/9ffffffdfffdfffffbffffffdfffffdg24/3f7fdffffffbfffbfffffffbfffbffbf1ffdf",
  "fdfffffffffbfffffbfbffffffffb3fffffffddg13/dg14/dg15/3f7g142/bfbbg28/5g17/dg45/bdfdg25",
  "/bbfbbg14/b3fffbf3fffffffff3f7fbfbbbbg14/7g59/dff5g14/dffffffff7g14/dfffdg18/dg36/bfbg",
  "20/dff99g10/77g16/5ffffb99g14/7ffffdffdddg150/bffffbffffffbg10/bg36/bffffbg18/dg28/bg2",
  "5/bbg22/bg18/bg242/dg23/dg35/bffffffbfbffffffffdg15/5g20/bffbg23/dfdg21/7g27/dg23/5g11",
  "/dg23/5g41/bg10/bbfffbfbg40/bg17/ddg33/bg10/bfffffffffbfffffffbfffffdg11/bg21/bg26/dg2",
  "4/"]

/-- Packed bitset 22 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask22 : Nat := sunMask% [
  "g28/7g14/bbg22/bbg16/7fffff7ff7g31/bffbffffffffbbbbfffdf7g32/bbf7g21/dg172/bbbbbbg42/b",
  "bbbbbg28/7g15/bg13/bg10/bg23/bbfffff3ffff7ffbff7ffbffbg177/bfffbffffffbbbbbbg20/bffffb",
  "fbg13/bbbbbbbg57/bbfffffffffbbbfffff7g20/7ff7g15/bfbg14/5g14/7g14/7g22/bffbfbg25/dg10/",
  "9ffffffdg16/dfffffd7g23/3f7ffffffffbffbbfffffffbfffbffff5g15/bfffffbfbfffff7ffbbffffff",
  "fdg14/dg30/bf7g142/bfbbg28/5ffff7g12/bg98/bf3fffff7ffb3f7fbfbbbbg14/7g59/dffdg14/dg23/",
  "dg22/dg36/bfbg35/77g38/7ffffd7fd5g151/bffffbffffffbg47/bffffbg18/dfff7g24/bg49/bg17/bb",
  "g22/7g279/bffffffbg26/7g20/bffbg23/dg23/7g27/dg20/7fffffdfffff7ffdg23/5fffff7ff7g32/bg",
  "10/bbfffbg60/ddg33/bg10/bfffffffffbffffdg17/9ffbg11/7ffffffff9bg25/7g25/"]

/-- Packed bitset 23 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask23 : Nat := sunMask% [
  "g25/bbfbg14/bbg22/bbg57/bffbffffffffbbbbfffdf7g15/dfffffff7ffffffffbbf7g21/dg172/bbbbb",
  "bg19/bfbbffff7ffffffffbff7ffbbbbbbg44/b7g23/bg23/bg14/bff7ffbffbg188/bbbbbbg25/bfbg13/",
  "bbbbbbbg58/bfffffffffbfbffffb3g39/bbbg14/5g14/7g14/7g22/bffbfbg36/9ffffffdg16/dfffffd7",
  "g23/3f7ffffffffbfffbfffffffbfffbffbf1g15/bfffffbfbffffffffb3fffffffddg13/dffffff7g23/3",
  "f7g132/bfffffffffbfbbfff5g24/5g17/9g74/bbfbbg19/9f1ffffffff93f5fbfbb9bg13/d5ffffdffdg2",
  "3/7g27/dffdg14/dg23/dg22/dg35/bbfbg35/77g38/7ffffd7fd5g151/bffffbffffffbg10/bg22/7g13/",
  "bffffbg18/dfff7g24/bg91/7g279/bffffffbfbffbg21/5g20/bffbg23/dg23/7g27/dg23/5g11/dg23/5",
  "fffff7g35/bg10/bbfffbfbg40/bg17/ddg33/bg10/bfffffffffbffff9ffbg14/dg23/9bg25/7g25/"]

/-- Packed bitset 24 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask24 : Nat := sunMask% [
  "g26/bfbg15/bg23/bg57/bffffbffffffbbbffffbfff9fffffbg24/bbg196/bbbbbbg27/7g11/7ffbbbbbb",
  "g44/b7g22/bbg10/bg12/bg14/bff7ffbffbg46/b7g140/bbbbbbg25/bfbfffffffffbfffbbbbbbbg55/bf",
  "fbffffffffbbfbffbfb3fffbg16/bg11/dfffff9bbbg14/5g14/7g14/7g22/bffbfbg36/9ffff9fdfffdg1",
  "2/dfffffdg24/7f7fdffffffbfffbfffffffbfffbffbf1ffdffdfffffffffbfffffbfbffffffffb3ffffbf",
  "fd9g28/dg15/3f7g128/bfffbfffffffffbfbbg28/5g13/bfffdfdg11/dfff7g27/bffdg25/bbfbg15/bff",
  "ff9f1ffffffffb3f5f9fbbbbg14/5fffffffdfdfffdg17/5g27/dffdg14/dg23/dfffdg18/dg35/bbfbg20",
  "/dff9g11/77g38/7ff7fdffddg151/bffffbffffffbg10/bg36/bffffbdg17/dg28/bg70/dg23/dg177/bg",
  "33/bffffddg22/dg35/bffffffbffffbfffffdg30/bfffffbffbg23/dg23/7g27/dg23/5g11/dg23/5g29/",
  "7g11/bg10/bbfffbfbg40/bffffbg12/ddg33/bg10/bfffffffffbffff9ffbfffbfdg32/9bg51/"]

/-- Packed bitset 25 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask25 : Nat := sunMask% [
  "g25/b3f37g13/bbg43/77ffffffff777ff73f3g19/bffffbffffffdfffdffb7f19ffff9g13/7f7fdffffff",
  "f3bbfffffffff9ffffbffffff577f7fffffff7f7f7fb3bf3bffffffff3f1g250/bffffffffdg11/dfbffdf",
  "fffffbf73fffff3g20/9g22/dff77f7ff33g10/37f5g249/bbffffffffdfffffbf33fffbfbffffffffd7f7",
  "g14/777g21/57g11/777g14/337g20/ddfffffffb1g13/bdfbg14/37fff3ffffddfffffbffffff5fff75df",
  "ffffdfffffbff7b7fffffff7ff11ffffffbbg17/bf33fdg11/bbfffffbfb7fffffffb3ffffffffdf9g15/7",
  "fffffdffff77g14/3f77fffffffbg18/bg16/bg17/bg41/bg12/bg10/bffbbg12/dfffff7g20/7b55fffff",
  "fff3ffbdfffdd9ffffbffffffff7f75ffffdddffff7ffff7fffffffffbf9dg25/b3f33g13/b33fff973f1f",
  "ffffff3f7f3g11/bfffffff5fffffffffdff77ffff3333ffffffff7775g22/ddfdbf57ffbff9ffffff7d3f",
  "7f757ff1fffffff7bff3dffffdg18/dfffffdfffffff3f73g18/bbfbg15/bbb99fffbf9ffffffff775ffff",
  "fddfffffff777ffffffdfbffffbfffffff7ff7dffffddff77g15/7775dg126/bfffbbffffffdfffffff3ff",
  "3g18/bfffbbffffffbfbffbdfffffdffffbg12/dg11/bf3ff3ffffffff3f33g10/bbg13/b33ffffbbfbfff",
  "ffffbf31ffbfbfbfffffff777f7ffffdg23/dfff7f7fff7f77g138/bbg11/dfffdfdfffdffbg10/dffffb9",
  "fffdg12/dffffd9g22/ddfffffffbg10/bg13/bfbffffffddfffdfd7ff5g30/bg11/9ffffbg17/ddfffffb",
  "bf3g11/7f7g25/dg17/d7fff757g15/dfffffdg12/5g12/7g16/77fffffffffbbg17/bbg21/337ff1fffff",
  "fffbffbdffffdg12/557ff5g12/bf3ff3ffffffffbff1ffffffbfffbfffffffdffffdff3f3fdfbfddfffff",
  "f3f3f9f3ffff5g12/dfffdfdg11/dffffdfffffd5f7ff7bfff3g11/37"]

/-- Packed bitset 26 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask26 : Nat := sunMask% [
  "g43/bbg59/bg33/dffffffbfffbg20/7g10/bbg21/d7g12/7ffff3bffbg296/7bfffff7g46/77ffffbbg10",
  "/37g251/bfffffffffdfffffbfb7fffffbg26/77g22/dg29/33g21/ddg41/7fff3g18/dffff5ffffffdfff",
  "fffff7f7fffffff7fff1fffffffbg17/bf33g14/bffffffff7g35/7g10/7g15/3f77g130/bbg12/dfffff7",
  "g20/7b7dffffffff3g25/75ffffdddfffffffff7fffffffffbf9dg25/bff3g15/3fffff73f1fffffff3f7f",
  "3g19/5fffffffffdfff7ffff3333ffffffff77f5g23/dfdfffffffff9fffffffdbfffff7ff1fffffff7fff",
  "3g24/dfffffdfffffff3ff3g58/dg42/dfffffdg22/ddg130/bbffffffdg88/bg22/bg14/bfbg15/bfbbff",
  "ffbfffffffff777g30/dfffffffff7g154/dg23/dfffffffffdg41/dffffffffbg24/bfbffffffddfffffd",
  "fff7g65/dfffffffff3g11/7f7g25/dg18/7g53/7g28/bg17/bg24/7ff3ffffffffbffbg18/d5fff7g14/3",
  "ff7ffffffffbff3g10/bfffffffdfffffffff3fdfffdfffffffff3fbffffff7g30/dg11/dfffffffff3g11",
  "/37"]

/-- Packed bitset 27 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask27 : Nat := sunMask% [
  "g25/bbfbg14/bbg81/bg18/bfff9g30/bbbfffffffffbffffbg20/7g306/bg26/bg25/7g17/37g251/bg15",
  "/bfb3fffffbg27/7g22/5g12/7f7g14/7g47/dfbg14/bffffbfffffdfffffbffffffdfffffdg24/7fffdff",
  "ffffbg18/bf3ffdg12/bfffffbfb7fffffffb3ffffffffdf9g42/3f7g128/bg45/5dffffffff3fffffffdf",
  "9ffffbg10/7g27/bffdg25/bbfbbg14/33fffbf3fdfffffff3f7fbg19/5fffffffffdff7g17/77fdg25/dg",
  "17/d7ffff7g21/dg18/dg35/bbfbg23/bg10/775g14/777ffffffdfbg12/7ff7fffffddg150/bffffbg60/",
  "dffffbg38/7ffbg10/bbg13/bbbg21/bfbfffffffff777ffffffdg23/dg188/dfffffbfffdg17/d9g22/dg",
  "33/bfbg17/dg30/bg11/9ffffbg17/dg21/7g27/dg18/7g27/dg25/7g28/bg17/bg58/ddg33/bffffffbff",
  "fbg17/3fdfffdg11/9g23/dg24/dff7g21/"]

/-- Packed bitset 28 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask28 : Nat := sunMask% [
  "g28/bg97/bffffbg13/bfff9g30/bbg343/bg71/7g251/bbg14/bf33g34/7g21/5g29/7f7g29/b1g14/dg1",
  "6/bg23/dfff7g26/7g10/bbg17/bf3ffdg12/bfffffbfbffffffffbbg53/3f7g128/bfffbg41/5g35/7g30",
  "/dg25/bffbg20/9f3fffffffff3f7fbg19/5fffffffffdg21/7fdg25/dffdffffffdfffffffdg46/dfffff",
  "dg29/bbfbg15/bfb9dfffbfdg25/7f7g21/7ff7fffffdg151/bffffbg17/bg60/dg28/bg10/bbg13/bg17/",
  "bff3ffbg44/dg151/bbg35/dfffff9g45/dg33/bfbg17/dg30/bg34/ddg20/7g27/dg23/5g35/5g29/7g11",
  "/bg17/bg58/ddg40/bfffbg17/3fdfffdg61/dg23/"]

/-- Packed bitset 29 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask29 : Nat := sunMask% [
  "g145/bff19g20/7g10/bg26/7fffffffff7ffffbfffbffffffff7f1g276/dffffffff7bfffff3g43/dff7f",
  "fffffbg10/77g251/bbffffffffdfffffbf37g15/7f7g15/77g21/dg12/7g16/b77g21/dfffffffb1g76/7",
  "bg11/1ffffffffbg17/bf3g15/bfffffbff7ffffffffbg32/dg20/bf77g130/bbg12/dg26/7b5dffffffff",
  "7g25/7fffffddg10/7g11/9dg28/3g15/7fffff73f9fffffffff7fbg19/dfffffffffdffffffff733bffff",
  "ffff777dg22/ddfdffdffffff9fffffffd7f7ffd7ff9g11/bg38/7f7bg19/bfbg108/ddg131/bg53/bg41/",
  "bg22/bg14/bg17/bff1ffbg12/7g31/dfff7fffff7f7g140/bg11/dfffdfdfffdg13/dfffff9fffdg41/dg",
  "19/bg13/bfbfffffffdfffdfdfffdg65/dfffffffff3g11/7g27/dg18/7g53/7g17/7g10/bg17/bg23/b7f",
  "f9g31/dg18/7g14/dg10/bg17/3g15/7fbg59/3g11/3f"]

/-- Packed bitset 30 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask30 : Nat := sunMask% [
  "6ff2ff7ea6f2fff2f4ffffff4f12f04f42fcffffffeeaffa5f02f0dddg15/4c02f2ffffff4f82f0cd9bf84",
  "c47fc4c0ffffcfffffcfef86e8fa06eaf26ffffff4ffff04e1f10ff4f8g13/5f4f44ce4fcf6eaf224eff08",
  "4e0f43ffffff4e8f00cebf984e4ff44e0f80ceffafff1f1f4f9a206eb2224ff2044df201fc12106f46ccff",
  "ffffff3333ffffff4c4f4f6e222f4e466dcc020ag12/dd9bb9fccffc6c8280ccff8fff8e985ff2206ff372",
  "fff31dfff20g10/288ffffffeff2225ff6444ff64f6ff222fff2f84ff202ffffff6ff210cffa886ff7f64f",
  "faa0cfffaffff6104d8abfffffff4ff2ce4df2c14c1280df5f9dffffffee23e25f028fcc46cfffffffeeca",
  "a84c03a2ffffff4c8a80ec9a884c47f4ffffffccff8ffe26ba6fb62fefbaaa6ff2266ff2a26f32227fffaa",
  "ffffffeff2227ff6666f766f6f3222ff72fa6f3ff3ffffffefbaaaefbaaa6ff7f6fffaaaefffbg127/6fa2",
  "266fa2264ff2064df20f4c12444f428effffffee222ffffffffcc65f6e222e4ec28c5d1717ffffff4c82f4",
  "ffffff4c4ff4ffffffccff8ffe26f67d93317fbf337ff31f7df3bb7d1b117ffb9fffffffffbbbbfff391ff",
  "dfdf7f33f37f575dfd1393ffffff7d9311ffbbbb7d57f57d1391ffffbffd1f11cc8ef8eea2f34ff2046ff2",
  "024c920f4fc288ffffffeea2635f8f004cc64f6fb22f4ec28fcc8f12ffffffcc8200ecfa98fcd7f4cccefc",
  "fffffffd97316ee6676ea2236ff2ef7ff73bffffff6ff2abffffffeeaabf7f2227ffffff6e222f7f733b6e",
  "6667fffffffea223eebaaf7f77f76e22a3eeffaffebebfddf73f7fb33f5fff1f5df31f7f777f5f539g15/1",
  "31f5d575f7f333f5ff31ffd1f1ffffffffd9b1fdd9f9f5d5fff5d33bfddff9ffd9f9ffc8620ffa222fff20",
  "4fdf20ffcf218ffceccffffffff3f23fff201ff464ffe3223fe421afc0202fffffffca200fcfa88fc47fcf",
  "c0280ffff9fff0610cf8af8g12/5ff7d5cc9ad8ff4fd8ffffffee22765f02504cf65ffe22724e62d8g18/c",
  "f9adccdfffe5c02f0ccffdffd17514cb2386ea2fa4ff2fd4df258g19/e223affffff4c67ff6e6a3a6e621f",
  "6c231bffffff4ca218ccbab84c67fc6ea2baccff9ffe261dg120/4f86216fb6a3cfff254ff66f4f1621g12",
  "/ef27235f072f4f466fefaeab4f46294f0623ffffff4f8621ff9ead6f47f5cf8eabcfffafff263ffc832f6",
  "ee32f4ff30ffdf30fdd9b9fcf47ffffffffee232f7f474ffc474f6f232f4e43g14/4c830fdc9b8f5c47ff4",
  "c4f8fccff8ffc471fdc8f20feaf32dfff06ddff00de1f40dfcf8ffffffffeaf22df0f20de4f4ffe2f22fe6",
  "f08dc0f02fffffffc8f01dc9f88dc4ffcdc0f80dcffcffc0f10efabfaeeaafaffffffddfbfdcc9af8efebf",
  "affffffeeaafedf8afcccdfffefafffdecaf8cc8afafffffffc8af9cc9ff8eeeffecc8ff8dcfffffccff84",
  "cf2606ea26a4ff2657ff2664c5644g12/ee2262df9ac84cf64feeaffe4e424d4cf262ffffffeef26fec9ac",
  "94c47f44c02cfeeffeffc0650fc822feea22f4ff30fcff24ffc920fcfca8fffffffff333f5f820f4c465f6",
  "e222f4e420fcd8a9fffffff4ef20ffebaaf4c47ff4c028fccff8fff061f4d83216ea32a4ffb045df711fff",
  "fffeffb88fffffffe232f5f0300cccfcffeabaa4e43086e2322ffffff4c8b00g12/4e0390ccff8ffcf7f05",
  "f8a247fff26dff204dffafc5f1a245f42ccffffffff33b75ff2f65f4e4f7f222f5f4f0c5ff20fffffffdfd",
  "efcdf9bbd5f57f55fff8fdfff8fff2ff6"]

/-- Packed bitset 31 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask31 : Nat := sunMask% [
  "6ff2ff7ea2f2fff2f4ffffff4f12f04f42f8ffffffeeaffa5f02f0dddg15/4c02f2ffffff4f82f0cd9bf84",
  "c47f44c0ffffcfffffcfef84e8f206eaf22ffffff4ffff04e1f10ff4f8g13/5f4f444e4f4f6e2f224eff08",
  "4e0f03ffffff4e8f00ce9f984e4ff44e0f80ceff8fff1f1f4d92206eb2224ff2044df201fc12104f46ccff",
  "ffffff3333ffffff4c4f4f6e222f4e464d4c0202g12/dd9b99fccffc4c0280ccff8fff8e985ff2206ff332",
  "fff315fff20g10/288ffffffeff2225ff6444ff64f6ff222fff2f84ff202ffffff4ff210cffa886ff7f64f",
  "f280cfffaffff6104d82bfffffff4ff2864df2814c12805f5f99ffffffee23a25f028f4c46cfffffffceca",
  "884c0382ffffff4c8280cc9a884c47f4ffffffccff8ffe26b26fb22fefbaaa6ff2266ff2226f32227f7faa",
  "ffffffeff2227f76666f766f6f3222ff72fa6f3ff3ffffffefbaaaefbaaa6ff7f6ffbaaaefffbg127/6fa2",
  "266fa2264ff2064df20f4c12044f428effffffee222ffffffffc465f6e22264e420c5d1317ffffff4c82f4",
  "ffffff4c4ff4ffffffccff8ffe26f67d93317fb3337ff31f7df3137d13117ff39fffffffffbbbbfff311fd",
  "dfdf7f33f37f575d7d1313ffffff7d9311ffbbbb7d57f57d1391ffffbffd1711cc8af86ea2f34ff2044ff2",
  "024c920f4fc288ffffffeea2235f8f004cc64f6fb22f4ec20f4c8f12ffffff4c8200cc9a98fcd7f4cccefc",
  "fffffffd97316ee6676ea2236ff2277ff333ffffff6ff2abffffffeeaabf7f2223ffffff6e222f7f733b6e",
  "6667fffffffea223eebaaf7f77f76e22a3eeffaffebebb5df33f7fb33f5fff1f5df31f7f777f5f539g15/1",
  "31f5d575f7f333f5ff31ffd1f1ffffffffd931fdd9f9f5d5fff5d139fddff9ffd9f9ffc8220ffa222fff20",
  "4fdf20ffcf210ffceccffffffff3f23fff201ff464ffe3223fe421afc0202fffffffc8200fcfa88fc47f4f",
  "c0280ffff9fff0610cf8af8g12/5df755cc9ad8ff4fd8ffffffee22725f02504cf65ffe22724e4258g18/c",
  "f9ad8cdfffe5c02f0ccffdffd17514cb2386ea23a4ff2fd4df218g19/e223affffff4c67ff6e223a4e621f",
  "4c231bffffff4ca218ccba984c67fc6e22baccff9ffc2619g120/4f86216fb6234fff254ff62f4f1621g12",
  "/ef27235f072f4f466fefaeab4f46294f0623ffffff4f8621ff9ea94f47f5cf8eabcfffafff063ffc832f6",
  "ea32f4ff30ffdf30fdd9b9f4f43ffffffffee232f5f474ffc474f6f232f4e43g14/4c830fdc9b8f5c47ff4",
  "c0f8fccff8ffc071fdc8f20feaf32dfff06ddff00dc1f00dfcf8ffffffffe2f22df0f00dc4f4ffe2f22de4",
  "f08dc0f02ffffffdc8f01dc9f88dc4ff4dc0f80dcff8ffc0f10efabfaeeaafaffffffddfbf9cc9af8efebf",
  "affffffeeaafadf8af8ccdfffefafffdecaf8cc8afafffffffc8af9cc9ff8eeeffecc8ff8dcfffffc8ff84",
  "cf2606ea2624ff2457ff2624c5644g12/ee2262df9ac84cf64feeaffa4e42494cf242ffffff6ef26fcc9ac",
  "94c47f44c02cfeeffeffc0650fc822f6ea22f4ff30f4ff20ffc120fcfca8fffffffff333f5f020f4c465f6",
  "e222f4e420fcd8a9fffffff4cf20ffebaaf4c47ff4c028fccff8fff061f4d83216ea3224ff3045df311fff",
  "fffcffb88fffffffe232f5f0300cccfcffeabaa4e43086e2322ffffff4c8300g12/4c0390ccff8ffcf7f05",
  "f82247fff265ff204dffafc5f12045f428cffffffff33375ff2f65f464f7f222f5f4f0c5ff20fffffffdfd",
  "efcdf9b9d5f57f55fff8fdfff8fff2ff6"]

/-- Packed bitset 32 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask32 : Nat := sunMask% [
  "ffffff7ff7f3g32/bfff7f3ff3g44/77ff7f3g21/7fbfbfffffff5ffffddf1ffbffff9g21/dfdf7fbfbb7f",
  "ff7g19/dfbffd5f5ffd5f5fdfdg17/effeff6ff6f66df6f7ffffffeffedg19/7c4f5f6f677f6f677g20/dd",
  "g15/eeffdfffdfdfffffffeffffffffbbdfffbg13/9g18/dffedg31/dffffdffffffcfffbdcfffbg22/aff",
  "fff7ffff33ffffffdfffffffff2fffff62ffffe6g10/eg23/9affff67g16/37g10/bbfbfff3b7fffbf3g10",
  "/bbg10/b3fffff7ff77g34/bbbbfff7g12/bg133/efbabfcffabfedffdffdbbfffffabfffffffefbfbffff",
  "ffffcfedfeebaffeeg28/ecdffdffffffeeff9fffbg11/bff7fff7fffdf7ffffbbfffffbg17/3g11/7f7ff",
  "77g22/bbfffd77fdff3ff5fffffffdbffdffffffffe2fffff334fffff2g11/effffffffaf7fffafbafec7f",
  "ffff23ffef7g23/abafedffcffcffdffffffffb731g126/7ff33fffff7f5dffdffff7fffffb9g15/b33f5f",
  "d7fffff3g27/d9f9fddffff7fbg10/dbf9fffffffffa233fff675fffbdffff7ffffffddffffffff3f73fff",
  "233fff65fff3bb3ffeg24/a99ffdffdff4fd5ffff9ffff791g18/5ff7f7dd9bfbfffffbg12/7f33f7g12/7",
  "eg24/deffcdffff5f0ff7cefffffd17f3ffffffefeafbdffbfdcdfbd8g20/afbaffffffdeefffeefabaeeg",
  "22/edbafeg16/9fffff9g133/dfff7f5ff6ffffdg17/efffffffff5f467fffeeffffeg24/effffcffddfdf",
  "ffdg17/6fe3fffff3fffdf3ffdfbbg18/7fff6f7ffe775fff23ff7e67g26/5ce7ff4fffdfffffdg19/dfff",
  "7fddffdfdfffffffffbg11/3fffff3ffeff7ffeff3ffeff7g19/dfff9fdcffffffffdfdeffdffdff1g127/",
  "6faf7ffff3ff7ff3g22/af7fffbaff5cf6dfeeafff6ee7g21/d9affcccg16/d97g11/bff6ffbffcffafffd",
  "dfffdffag14/7feeff5f4fff6e6aff6f6g24/aff5f4fffff6g11/dfffffffff7fef3f7ffff45dffd5g24/7",
  "f2f37fffffffeaffe7f6ffeg30/5f0f95dfff9g42/effffffffbg17/bg29/bg23/bfff"]

/-- Packed bitset 33 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask33 : Nat := sunMask% [
  "fffffffff7f7g36/7g53/7g35/7g77/7g32/efffffff6fffeg11/eg21/eg13/7g39/eg265/7f7g29/7ffff",
  "fffff7g313/7g57/7g37/7g21/6fffff7f7fffff7g45/7g23/eg25/7g249/6f7fff6f7g29/7fffffffffeg",
  "49/7g11/7g18/7g29/7g18/eg25/effefffff7fffffeeg28/effffeg23/eg42/effefeg162/7ffeg32/7ff",
  "6g35/eg32/eff7fffff7g39/eg11/ef7g26/7fffff6g263/eg11/7g32/eff7ef6g11/7g23/eg44/effeg26",
  "/7ffeff7g38/eg38/7fffff7g29/7g106/eg84/"]

/-- Packed bitset 34 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask34 : Nat := sunMask% [
  "ffffff7ff7f7g32/bfffff3ff7g45/7ff7g23/7fbfbfffffff7fffffff3ffbg36/7g25/bfff7f7g27/effe",
  "ff6ff6f66ffef7ffffffeffeg20/7f6fffffffff6f67g38/eeg25/bg19/bg21/eg44/efffbfffffbg135/b",
  "bfffff3f7fffbf7g23/7fffff7g38/bbbg153/bbfffffbg10/bffffffbg10/bg71/bg11/bff7g14/bfffff",
  "fbg17/3g16/77g28/77ffffbff7g20/e6fffff377fffff3g20/af7fffafbfffeg10/ef7g23/eg10/eg12/7",
  "73g129/33fffff7g10/7fffffbg16/b33g51/bg11/bg11/a337fffefffffbfffff7g16/3ff3fff33ffffe7",
  "fffffffffeg35/efffffffbffff7f3g26/bg23/b7g15/eg25/effefffffffaffffeffffffb7g11/eg37/eg",
  "18/eeg22/effeg162/7f7ffeg32/7f66g35/eg32/6ff3fffff3g10/bg23/6fffff7g10/eeg27/7fe7ff6g2",
  "63/7fbf7fffffff7ffbg22/bf7fffbbff7ff7ffffffff7ff7g22/bg24/7g17/bffeffag11/ag17/eff7f6f",
  "ffffffff6feg24/ag10/eg23/efbf7g37/af3g13/7f6g35/afbfffffbg42/effffffffbg47/bg23/bfff"]

/-- Packed bitset 35 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask35 : Nat := sunMask% [
  "g11/bg32/bfffff3ff3g45/7ffff3g33/dfffffff1fffffffbg21/dfdfffbfbbg42/dg26/7f7fffff7g10/",
  "dg21/7fdfff77g54/dg249/bffbfffff7g16/bbg11/3fffff7g38/bfbbg150/efbafffffaffedfffffdbbf",
  "ffffabfffffffefbg10/dffffeefeg32/eeg10/efffffffbg11/bff7fff7fffdg13/bg29/7f7g26/bfffff",
  "f7fffffff5g21/2fffff376fffff6g11/eg10/7fffffbg10/33g29/bffefffeg15/737g129/33fffff7ffd",
  "ffdg10/b9g15/b33ffff7fffff3g30/bfffffffffbg10/dbf9fffffffffa333fffeg18/ddffffffff3ff3f",
  "ff33ffff6dfff3bb3g38/4ff5fffffffff791g18/dffff7fd9ffffffffbg14/3ff7g38/dfffefffffdf0ff",
  "7cefffffd1ff3g18/cfffdcg23/effffffdfffffeefeg26/effffeg22/dg139/dfffffffdg17/effffffff",
  "fdf4f7fffeg45/dg20/3fffffbg10/bg23/6fffff7fffff2g36/7ffcg265/bf7ffff7g28/bffffffbffddf",
  "7dg56/dd7g14/effbffcffffffddfffdffag16/eeffdf4fffeeeag52/dg11/efbffffff6g32/2fb7ffffff",
  "ffag41/2fb5dfffbg42/effffffffbg17/bg29/bg23/bfff"]

/-- Packed bitset 36 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask36 : Nat := sunMask% [
  "g53/7g84/dffffddg65/dg10/ddg36/dfff7g39/7g227/7fffff7g79/7g29/7fffff7g205/dg111/7fffff",
  "ffdg43/7f7g35/dfffff5g21/6fffff776fffff6g11/eg10/7ffffffefffffffff67g36/cfffffdg148/7f",
  "fdg32/7g38/dg23/dg13/777fff7f7g17/dg10/77fff77g12/7g29/dfffffdfffff5g11/7g18/dfffffddg",
  "25/7g41/effcfffffdfffffeefffffdg22/cffffcg23/eg12/effefeg24/effefeg162/dg38/6fffffeg29",
  "/effffffffdg23/eff7g14/dg21/7fffff7ffff7g38/deffffcg41/dg27/7g11/7g25/dfffffdeg17/dff7",
  "g131/7ffff7g41/7g33/dg23/dg22/cffffffdffffdffeg17/effffffffeffeg29/eg181/eg84/"]

/-- Packed bitset 37 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask37 : Nat := sunMask% [
  "fffffffff7f3fff7f7ffffffff37f3ff77g10/bfffff3ff3g32/b7f3ffbffffff7ffff3g21/6faf3ffffff",
  "f4ffff8ff1ff9ff4f9g15/4ffcee4fdf6eafba4eff18g12/4e8f1cffbfbb4eg18/3f1g10/eff4ff6f64ffe",
  "f7ff5fffef46dg19/4e4fdf6f67ff4e46g20/dg11/eefefeffffffffdfdg16/33dfffb5g11/dcg15/7746f",
  "f67g10/6f8g12/7ff21fcffedc6ff7fe4ffab0fffffffff733g128/bbfbfff3376ffaf2ff3ff3ffffbafff",
  "fffeffff2fff676g36/efbaba6ff7fefffefeg138/6fbaffeffabf6dff7ffdfbff5fdabfffffffeebg10/c",
  "ff7f6e3abf4fdebg13/4c9affffffffccg18/3fffffffff7fbff3fff3ff7dfbg22/bg15/7fb7f37f77fdg1",
  "2/7df7f7fffbfb7df7ff7ff3f1fffffffdbff1fffffffff2ffffff34fffa76fdf3fffffffcfffffffeff77",
  "ffff34fcf6fffffa3ffef69g14/cf216fefabefcfffeg13/df777g126/7ff33f5fff3f5dfb5ffff7ff5fdb",
  "9g15/933f5dd75fffb33f5ff75g14/ddf5fddff9f5dffff5fbfbffffffffd9f9fffffffffa333fffabdfff",
  "ffffdfffdffceddffffffff3ff3fff231ff565fff3bb3ff461bg13/ca61ffffb99fff7fffc46d5ffffffff",
  "1711g18/5ffff5fd9ffdff4ff8ffffffeeefffff0ff04cfffffe3ff25e6ff8g18/cfdffccffffe5c0ff0ff",
  "fffffd1ff1ffffffefeeffcffefdg26/effeffffffcceffffeeeffeeeedg13/ccfedcecfefcccg20/ddg12",
  "8/bfb3ffffff5fff7fff9g17/2ff3ffffffff4f7fffafbbdf4ffbg12/5fcff3ff9fbfffffffffbfbbfffff",
  "fff3f3fffffff7ff3ff5g12/d9bffcf47ffffffffef2fffff57fffc5fdf6f23ff5e47g14/4e8fdfdc9bdf5",
  "ff7ff4c4fdfffffffff77g128/efeeg15/dfbfdefebfeffffffeeeffeff8ffcccdfffefafffdecefcg13/c",
  "8afdec9ffceefffecccffcfffffffddfffffffff7fb37ffff37f7ffb7ffdd7g16/bffffffbff5df75fffbf",
  "ff5fd7g21/d9fdfffffff5d93dffffffffdd7g10/af3fffff3fcfffdffd9fffdfdfbg11/3fffdf7f4f4f5f",
  "6e2f3f4e4f7g13/4eff1ffebfbffcffff4c0f9fffffffffdf9fffffffefabbf4ffb345dff73g26/0330fff",
  "ffffeabba4f47f8g12/7fbb33g12/4e0f91fffffffff7f5g10/37dff674dffffcff5ff57feffeffffffff3",
  "fb7fff2f65f4e5fff667f5fdf5dg12/dfdefcff9bbddfffffdfff9fffffffff3ff7"]

/-- Packed bitset 38 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask38 : Nat := sunMask% [
  "fffffffff7f3g15/7f7g14/bfffff3ff7g38/bg11/7g21/6faf3fffffff6ffffeff3ffbg26/6fffffffff6",
  "efffeg20/bffb6g32/eff6ff6f66ffef7ffffffeffeg22/efffffffff6e67g65/bg41/eg44/effeg142/bf",
  "ffffffb7fffff6ff3ff7fffffeg11/6fffff7g38/bfbefffffefffffeg138/6fbaffeffabf6fff7ffffbff",
  "fffaffffffffefbg13/7fffffff6g29/eeg18/bg11/bff3fff7fffffbg46/77g23/bfbfff7fffffff7ffff",
  "ffffbg12/2ffffff37ffff77g22/7fffff37g15/7g21/efabg22/777g126/7ff33f7fff7f7fff7ffff7fff",
  "ffbg16/b33f7ff7g58/bfbfffffffffa333fffeg28/3ff3fff337fffe7fffffffff677g33/eeg11/7b3g23",
  "/7ffbffffffffbg14/3ff7g13/eg22/efffffeffffffe6ff7ffffffff3ff3ffffffeffeffeffeg31/eg18/",
  "eeg22/eefeg168/7g33/6f7fffffffff6g57/7fffff7g13/bbffeg13/2fffff7fffff7g10/eeg22/ebbff7",
  "ff7ff6e6g261/7fbf7fffffff7ffb7g21/bffffffbff7ff7ffffffff7ff7g22/bg24/7g10/bfffffff3fef",
  "ffffffbg19/3fffffff7f7fffffffff6fef7g20/effbffefffffe6g13/bfffffffffefbf7ffff6ffff77g2",
  "6/2f37g12/7f6ffeg30/7e6ff7g35/eg11/effffffffbffffffbg40/bbg22/bfff"]

/-- Packed bitset 39 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask39 : Nat := sunMask% [
  "g26/77f7ff77g53/7g16/7g21/7g11/5fffffff5ffdff5g17/5fffff5fffffffffdffffdg12/5fdffdffff",
  "ff7g194/7f77ff7g26/7ff75fdffffd7ff7g158/7g77/7g162/dff7ffdffffffdg25/7fffffffffdg17/dg",
  "29/7g14/7fffffffdg51/dg15/7g11/7fffffff7g11/5fffffffff7g12/7g34/7g12/dg16/75g28/77g127",
  "/7ff77ffffffffdff5fffffff7fdg18/7ff7ff75g11/dg15/dg29/dfdg45/7ff7fff7f7fff77g28/7g28/7",
  "7f7g18/dffff5fdfffdff5g17/5ff5dg16/dg18/dfdffdffffffff5ff7g11/5g70/dg17/ddfffffdg22/dd",
  "g138/dfff7fffdg17/7ff7ffffffff5f7fffffffdg25/dg23/7f7fffffff7ff7g22/77g10/7fffff77ffff",
  "7g27/7g11/7ff7ff7f7g12/7g175/dg14/dffdg20/dffdg20/dfffffffff7g11/7ffffffdd7g29/7g44/5g",
  "14/7g24/dfffdfffffdg13/7fffdfff7g13/dg15/7fff5g15/5fdg11/dg19/ddfff7g26/7ff7g12/dfdg15",
  "/7ffff7g12/5f5ff7g30/dffffdg32/dfdfffffffdfdfddg14/dffdffdfffffffffdfffdg13/"]

/-- Packed bitset 40 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask40 : Nat := sunMask% [
  "g26/37f7g14/bg42/7f7g14/7g21/7fbfffffffff5fffffff1ffbg20/5ffdff5g27/5fdfffffffff5g19/3",
  "g374/bg35/bffff7g195/bbfffffffffdff7ffdfbffffffbg20/dff7g26/ddg29/3g14/3ffffff7dg64/7d",
  "f7f7ffffff7ff7fffffff5g11/1g22/7ffff3g18/7fffff7ffff7g27/df75g28/77g127/7ff33ffffffffd",
  "ff7ffff7g22/b33f5df75g26/dff5fdfffdf5fffffdg13/bf9g45/3ff3fff3f1ff57dg26/df7ffffffddff",
  "f7fffddfddffffffff17d1g18/5ffff5fd9ffffffff9g14/1ff15dg34/dfdfffdfffffff5ff5g11/1g54/d",
  "dg32/ddfffffdg22/ddg130/bbffffffdfff7fffdg17/7ff3ffffffff5f7g33/dg33/7ff3g16/9bffdg13/",
  "3fffff77ffff5g27/dfdfdfdfdfdf5ff7ffdf5fdg160/bfffffbg16/9ffdddg36/dffdffffffdfdg11/dff",
  "fffffff7ffbffffffff7ffffffddg28/df7g34/dfffffffffdg14/7g10/bfffffffffdffffffd9fffdg23/",
  "7g29/5g17/ddg34/ddfff7g26/3ff3g30/7ffff7g14/5ff7g11/7g10/bfffffffdfffffff5g17/3fb7ffff",
  "f77fdf5g25/dfdfffffdfffdfffffdfffdfffffffff7ff7"]

/-- Packed bitset 41 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask41 : Nat := sunMask% [
  "g26/37f7g14/bfffff3ff7g45/7ffff3g21/efafffffffffcfffffff1ffbffff9g20/ecfdfeeafbag30/ee",
  "g45/7g10/dg21/7fdfff77g26/dg27/dg249/bffbg11/efffff3fffffag11/2ffff76g38/bffafffffeg14",
  "4/efbaffffffffedff7ffdfbfffffabfffffffefbg10/cff7fee7ag32/eeg18/3g11/bff3fffffffdg43/7",
  "f3g33/7fffffff5fffffffdfff9fffffffff2g12/76g11/eg10/7fffffbdfff7fffffb3g29/bffefffeg15",
  "/777g129/33ffffffffdff5ffff7ffdffb9g15/b33fdff75fffbg41/bg10/dbf9fffffffffa333g21/eddf",
  "fffffff3ff3fff231fff6dffffbb3g38/4ff5ffffffff17d1g18/dffff5fd9ffffffff9g14/1ff5fffffff",
  "efff3g24/cfdfffefffffdf0ff5fffffffdfff1ffffffefeeg34/effeffffffdefffffeeeg26/effffcg22",
  "/ddg138/dfff7fff9g17/affbffffffff4f7fffafbbg26/9fbfffffffffbffbg21/3g16/9bffcg13/2ffff",
  "f57fffe7fffff23g26/df9fdffff7ffcg265/bg42/bffddf7g34/9g22/dd7g10/bfffffffffcffffffd9ff",
  "fdg23/dfffffeeag34/eg18/dg11/abffffffffddfff7g26/0ff5ffffffffabg40/0ff5fffffffff7f5g10",
  "/bg12/eg11/effffffffbfbffffffeg38/bg13/bfffffffffbfff"]

/-- Packed bitset 42 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask42 : Nat := sunMask% [
  "g26/bafeffeeg10/affeffbbg34/eeg10/efffffag23/ag17/1f1bffcf8g15/4ffdffffffffaffbg20/cf6",
  "fffffffff6fffff6ff9ffffffff1f1g12/7fffffffdffdffdbfbbffffddffffffffbbfbg15/3g28/bfb9g2",
  "2/dg140/dfefdffffffffdffdffffffff2bf6ff42g33/dcffeff9ffcff67f6g14/36feffffffffbffbg34/",
  "73ffff77ffffffff3ff3g26/bffbfffff7g146/a2bffffffffdfefffdf37fffeebfffffffff3f7g15/62g2",
  "1/ddefffffffffd4g17/36g21/dffffff5b1g33/77f3g20/dfd5ffffbffd57f7fff7b5fffffffdff11g22/",
  "46fff22ffffefcg10/67ffff65g33/e46ffff9ffff7f6g15/777g10/ag23/ag11/bfffffbg53/ag11/bfff",
  "ffffffbb3ffffffffdff5fffff7fffff9g15/3b3fffffffff3g22/dff5fffffdffdffffff3g10/dbf9g29/",
  "3ffffecdg10/73fff221fffffffff2f3g19/dfef7ffff89fdf7fffdf2a1fffffffff6d1g22/d5fd9fdbfff",
  "ff8g14/0ff0g11/2g26/9ffffffffeff0ff0fffffffdff51ffffffffaafag11/eg20/eafag14/eeg24/dcf",
  "fbff8g22/9dg128/bfabg10/6fff1g17/ef67ff0f3fffffffffaffbg20/eff7ff9fag12/bg21/73g14/d9b",
  "ffffcg11/3b3ffff7g10/23g22/cfcfff9f8fff47ffff4feg141/aefefffffffdfffdfd9afeffebfefffff",
  "fffeffeffcffcg32/defdff9ffcffeffeff8ffcfffffffddffcfffffffff3g13/7fdd7f7g21/bg40/dff9f",
  "ddff7fffbfffffffffdd7f5ffffffffag16/d9fffffcg11/3fffffbg11/ag29/bffffd4g17/1g11/e3ffff",
  "fffffdfff7g11/8g14/07f0ffffffffabfbg20/eff7g14/0ff0fffffffff7f4g10/26g11/eff3f3fffefee",
  "ffffffff3fb7fffff6g38/bg13/afffffffffbff6"]

/-- Packed bitset 43 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask43 : Nat := sunMask% [
  "g26/bg17/bfffffbg53/bg23/ag17/1g35/affbg20/dg11/7g17/3f1g20/dg14/dg28/7g54/dg140/dfeg2",
  "2/2fffff42g34/dfffff9g23/37g10/bffbg35/3ffff77g38/bffbg152/b2fffffffffdfffffdfbfffffeb",
  "fffffffffbf7g16/2g21/ddg29/b7g21/dffffff7bg35/7g30/bffd77ffffffbffffffffdff1g23/56g11/",
  "eg10/7g41/57ffffbffffffeg15/777g129/b3ffffffffdff5g11/9g15/3b3fffffffff3g22/dff5fffffd",
  "ffdffffff3g10/dbf9g34/eddg11/3fff23g32/dffffffff99g11/5fffffffff7d1g23/7fd9ffffffffag1",
  "4/0ff6g11/2g26/dffffffffeff0ff2fffffffdfff3ffffffffeeg13/eg20/effeg14/eeg24/dffffffcg2",
  "2/ddg128/bfbbg14/9g17/eg17/affbg23/7ffbfbg12/bg21/77g15/9bg18/7ffff7g10/23g22/dfdfff9f",
  "dfffc7g149/eg15/dfbg19/efffffcg35/dfffffcfffffefffffdfffffffdg13/3g15/ddg24/bg40/dg22/",
  "dd7g10/ag16/d9g23/bg11/ag34/d4g17/9g11/e3g40/0ff4ffffffffabg25/7g14/2ff4fffffffff7f5g1",
  "0/b7g11/eff7ffffffffeffffffff3fb7fffff6g38/bg23/bff7"]

/-- Packed bitset 44 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask44 : Nat := sunMask% [
  "g44/bg59/bg23/eg19/1bffef9g15/6ffdffffffffag25/7fffffffff6fffff7g11/3f1g262/eg22/2ff6f",
  "fe2g43/eff67feg14/36feg248/eafffffffffdfffffff37fffeebfffffffff7f7g15/66g21/dg12/eg17/",
  "36g21/dg43/7f3g23/7ffffbffff7fffff7b7g10/11g22/5ffff33g17/7fffff7g35/7fffffbffff7g17/7",
  "7g130/bbg11/7fffff7g21/7b7fffffffff3g25/7fffffdg21/bf9g29/7g18/3fff2f1fffffffffef3g19/",
  "dffffffffb9fff7fffff6f7fffffffff6f1g23/5fdfffffffff8g14/6ff0g11/2g35/eff3ff2g11/1fffff",
  "fffeeg37/eg14/eeg25/dfffffcg22/ddg130/bbg10/7g39/affbg26/bfbg12/bg39/bffffeg11/3f7g15/",
  "27g28/bfdfff67ffff6g143/eefffffffffdfffdfffbfffffbg10/effeffeffcg35/dfffffcffffffffeff",
  "eg11/efffffffffbg15/dfff7g65/9fffffffffbg11/7f7ffffffffeg16/dg36/eg35/6g29/eg10/dfff7g",
  "26/6ff0ffffffffaffbg23/7g14/2ff2g11/4g10/bg12/effff7fffeffeffffffff3fb7fffff6g38/bg13/",
  "bg12/6"]

/-- Packed bitset 45 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask45 : Nat := sunMask% [
  "g32/eg11/affffffbg52/bg43/1g21/7ffdffffffffbg25/7fffffffff7fffff7ffbffffffff3f1g262/eg",
  "13/dffffffff3bfffff2g43/cg20/36feg248/eabffffffffdfffffff37fffeebg11/7g16/7g34/eg17/b6",
  "g21/dfffffffb1g34/7g30/bg10/7bg11/1g23/56fff3fffffffcg10/7fffff77g34/77ffffdffff7f7g15",
  "/777g129/bbg11/7g27/7b7fffffffff7g25/7fffffdg21/bf9g29/3g22/231fffffffff6g30/b9fff7fff",
  "ff2b3fffffffff6f5g22/d7fdffdffffffag14/6ff3g11/2g35/eff3ff2g10/53fffffffffbg35/eg16/ee",
  "g31/eg22/ddg130/bbg10/7g27/efbfffffffffaffbg28/bg12/bg22/bg21/eg13/3g15/2g29/bfdfff6ff",
  "fff6g143/eefffffffffdfffdfdfbg16/effffffffcg41/cg23/efffffffffbg13/7fdfff7g65/9fffffff",
  "ffbg11/7f7ffffffffeg16/dg18/7g17/eg35/6g17/7g11/eg41/6ff0g35/7g14/2ff2g11/4g10/bg12/ef",
  "fffbfffeffeffffffff3fbffffff6g38/bg26/6"]

/-- Packed bitset 46 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask46 : Nat := sunMask% [
  "g44/bg59/bg43/1g21/5ffdffffffffbg25/7fffffffff7fffff7g11/1f1g20/dg14/ddffffffffbg47/bf",
  "b9g22/dg171/dg41/9g23/3g14/bg34/73ffff77ffffffff3ff3g26/bffbfffff7g148/bffffffffdfffff",
  "fff7fffffbfffffffffbf7g69/bg22/dffffffff1g65/bffdffffffffbffffffffdff1g23/46g11/cg10/6",
  "fffffeg35/77ffffdffffff6g16/77g130/bg11/7g27/7f7g35/7g15/3g11/bfbg29/7fffffedg10/73fff",
  "f2g36/7ffffa9fdffffffffe7g11/1g22/d7fdffdbfffffag14/5ff7g11/2g26/dffffffffeff3ff2fffff",
  "ffdff53g11/bg35/ag47/eg22/9dg130/abg10/eg23/67ff5f3fffffffffbffbg23/7ffbfag12/bg58/7g1",
  "5/3g29/9fcfff5g166/dg21/efffffcg41/cg19/dg29/dfff7g62/dff9fddg16/ddff5g25/dg71/d5g17/d",
  "g53/5ff0ffffffffbffbg23/7g14/3ff2g11/5g10/aeg11/eg10/eeffffffff3fb7fffff6g38/bg23/bff7"]

/-- Packed bitset 47 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask47 : Nat := sunMask% [
  "ffffffffbffbg32/bffbff3ff3g44/77ffff3g26/7g11/5ff1f17ffffbg21/dfdfffbff3g32/7ff7ff5g11",
  "/1f1fffffffffbbfbfffffffdfff7g10/dg20/d7fdfffb3g28/bfbbg22/9bg135/afffdfeffff3bg22/42f",
  "fffe6g34/9g23/3g11/bffbffffb7g10/bfffffbbg10/b3fffff7g38/bfbbfffff7ffffbbg140/bg10/dff",
  "fffdbg17/bg10/cffffffbg34/eg18/bg13/7ffffffffdffffff7b1ffffbbg28/3g30/bffd77ffffffbfff",
  "fffffdff1ffffffffef2f7fff326ffff46fffffffffeeeg10/6fffffaffff7g36/9dfef7f4g16/37g129/3",
  "3fffff7ffdff5g11/9g15/333fff775g35/dffdffffff3g10/dbf9fffffffffa233fffaaffdffcffdff5ff",
  "ffecdffffffff3f73fff22fff56cfff3g31/89fcdffdff5fe5ffffffff1f91g23/7fd9bfbfffffag14/03f",
  "6g38/dffefffffeff1ff6fffffffdfff3fffffffeaafafffbffffffdcg20/eafafffffffeeffffffag28/b",
  "ffeg20/bf9dg129/6e7fffffffffeefff9ffbg14/af23ff173fff466fffaefbg26/bfafff47ffffdffbg21",
  "/37ffffbefffffffffbbg17/b6fff676fff67efff2g29/bfcffce7g27/effbaffffafffffefffffdg17/aa",
  "ffffa8ffffdffffffag29/dfcfffdffffe8fffffffdff9bfffffffefeg15/dfbg19/efffffcg41/cfefffe",
  "fffffdfffffffdg12/b3g41/bfffdf7g34/9ff9fddffdg13/ddff5fffffffffbfffffbfffffffffddfffff",
  "fag16/eafffccfffffeag34/4g17/dg11/e3aefffb26g26/2bafff0fa4ffffffffabg40/3fb4g11/5g10/a",
  "6fffff6fffffeff3fbfffffeeffffffff3fb7fffff6ffefefff3g29/bg23/bfff"]

/-- Packed bitset 48 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask48 : Nat := sunMask% [
  "g131/7g11/5ff5ff7g26/dfdg39/7ff7ff5g34/dfff7g10/dg20/d7fdffff7g54/dg136/eg10/7g23/eeff",
  "ffe6g34/dg23/7g20/7g29/7g211/dfffffdg29/cg41/eg41/dffffff7g36/7g33/d77g29/6fffff776fff",
  "ff6g11/eg10/7g10/7g43/4g154/7g87/7g23/e777fffffffdffdg11/ddffffffff7f77fffffffff7dfff7",
  "g31/ddfffffdff7ff5ffffffff7ff7g25/ddg65/dg11/dg10/dg26/dcg20/effefffffffeeffffffeg31/e",
  "g22/dg142/effffdg17/eg11/46ffffeeg34/47ffffdg24/77g35/7fffefffff67ffff6g34/cf7g117/cg1",
  "7/dffdg130/7g47/7g61/7g25/ddffffffeg16/eeffffcfffffeeg34/4g176/eg17/eg66/"]

/-- Packed bitset 49 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask49 : Nat := sunMask% [
  "g44/bffbffbffbg50/bg41/1fffffffbg27/bffbg32/7fffff5g34/dfff7g10/dg28/3g30/bbg22/dg140/",
  "dfeg28/42g40/9g23/3g11/bffbg23/bg11/3fffff7g38/bffbg152/bg10/dfffffdbg17/bg71/bg22/dff",
  "ffff7bfffffbg29/7g33/d77g42/66g11/eg10/6fffffag41/bffffffeg16/37g129/b3ffffffffdff5g11",
  "/9g15/3b3g41/dffdffffff3g10/dbf9g34/ecdg10/73fff22g41/89g10/e5g10/d3g23/7fd9bfbfffffag",
  "14/1bf7g38/dffffffffeff1ff6fffffffdfff3g23/cg20/effag15/eg28/bffeg22/9g131/e7g10/efffd",
  "g17/efeg15/eg35/4g30/37g15/bbg18/6ffff7g10/2g31/efffe7g269/3g41/bg40/dg22/ddg28/ddffff",
  "ffag17/ag10/eag34/4g17/dg11/e3eg39/0fe7ffffffffabg40/3ff4g11/7g23/eg11/effffffffbfffff",
  "fffeffffffffbg29/bg23/bfff"]

/-- Packed bitset 50 in the quad geo5r03neg y certificate. -/
noncomputable def certificateQuadGeo5R03NegYMask50 : Nat := sunMask% [
  "g44/bffbfffffbg50/bg43/1g33/bg35/7fffff7g11/1f1g20/dfff7g10/dg57/bfbbg22/9bg139/dg30/d",
  "g41/9g23/3g11/bffbg35/3g44/bffbfffff7g146/bg10/dg24/bg71/bg22/dffffffff1fffffbg59/bffd",
  "7fffffffbffffffffdff1g23/46g11/eg10/6fffffeg41/ddfffff6g16/77g142/7g11/bg69/3g11/bfbg2",
  "9/7fffffcdg10/73ffffag41/89fdffffffffe5g10/d3g23/7fdfffbfffffag14/dg41/dffffffffeff9ff",
  "efffffffdfff3ffffffffbffbg35/ag44/bffeg22/9g131/eg11/effffffbg16/67ffdfbfffffffffbffbg",
  "26/bfafff5ffffffffbg22/7g35/6g15/3g29/bfcg170/dg21/efffffcg53/dfffffffdg149/dg72/5g71/",
  "dffeffffffffbg41/bffcg22/a6g11/eg10/eeffffffffbfb7fffffeg38/bg23/bfff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2880/"])
private noncomputable def m2 : Nat := certificateQuadGeo5R03NegYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo5R03NegYMask1
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := (sunMask% ["g2880/"])
private noncomputable def m5 : Nat := certificateQuadGeo5R03NegYMask2
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := certificateQuadGeo5R03NegYMask3
private noncomputable def m8 : Nat := certificateQuadGeo5R03NegYMask4
private noncomputable def m9 : Nat := certificateQuadGeo5R03NegYMask5
private noncomputable def m10 : Nat := certificateQuadGeo5R03NegYMask6
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := (sunMask% ["g2880/"])
private noncomputable def m13 : Nat := certificateQuadGeo5R03NegYMask7
private noncomputable def m14 : Nat := (sunMask% ["g2880/"])
private noncomputable def m15 : Nat := certificateQuadGeo5R03NegYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo5R03NegYMask9
private noncomputable def m16 : Nat := certificateQuadGeo5R03NegYMask10
private noncomputable def m17 : Nat := certificateQuadGeo5R03NegYMask11
private noncomputable def m18 : Nat := certificateQuadGeo5R03NegYMask12
private noncomputable def m19 : Nat := certificateQuadGeo5R03NegYMask13
private noncomputable def m20 : Nat := certificateQuadGeo5R03NegYMask14
private noncomputable def m21 : Nat := certificateQuadGeo5R03NegYMask15
private noncomputable def m22 : Nat := certificateQuadGeo5R03NegYMask16
private noncomputable def m23 : Nat := certificateQuadGeo5R03NegYMask17
private noncomputable def m24 : Nat := certificateQuadGeo5R03NegYMask18
private noncomputable def m25 : Nat := certificateQuadGeo5R03NegYMask19
private noncomputable def m26 : Nat := certificateQuadGeo5R03NegYMask20
private noncomputable def m27 : Nat := certificateQuadGeo5R03NegYMask21
private noncomputable def m28 : Nat := certificateQuadGeo5R03NegYMask22
private noncomputable def m29 : Nat := certificateQuadGeo5R03NegYMask23
private noncomputable def m30 : Nat := certificateQuadGeo5R03NegYMask24
private noncomputable def m31 : Nat := certificateQuadGeo5R03NegYMask25
private noncomputable def m32 : Nat := certificateQuadGeo5R03NegYMask26
private noncomputable def m33 : Nat := certificateQuadGeo5R03NegYMask27
private noncomputable def m34 : Nat := certificateQuadGeo5R03NegYMask28
private noncomputable def m35 : Nat := certificateQuadGeo5R03NegYMask29
private noncomputable def m36 : Nat := certificateQuadGeo5R03NegYMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo5R03NegYMask31
private noncomputable def m37 : Nat := certificateQuadGeo5R03NegYMask32
private noncomputable def m38 : Nat := certificateQuadGeo5R03NegYMask33
private noncomputable def m39 : Nat := certificateQuadGeo5R03NegYMask34
private noncomputable def m40 : Nat := certificateQuadGeo5R03NegYMask35
private noncomputable def m41 : Nat := certificateQuadGeo5R03NegYMask36
private noncomputable def m42 : Nat := certificateQuadGeo5R03NegYMask37
private noncomputable def m43 : Nat := certificateQuadGeo5R03NegYMask38
private noncomputable def m44 : Nat := certificateQuadGeo5R03NegYMask39
private noncomputable def m45 : Nat := certificateQuadGeo5R03NegYMask40
private noncomputable def m46 : Nat := certificateQuadGeo5R03NegYMask41
private noncomputable def m47 : Nat := certificateQuadGeo5R03NegYMask42
private noncomputable def m48 : Nat := certificateQuadGeo5R03NegYMask43
private noncomputable def m49 : Nat := certificateQuadGeo5R03NegYMask44
private noncomputable def m50 : Nat := certificateQuadGeo5R03NegYMask45
private noncomputable def m51 : Nat := certificateQuadGeo5R03NegYMask46
private noncomputable def m52 : Nat := certificateQuadGeo5R03NegYMask47
private noncomputable def m53 : Nat := certificateQuadGeo5R03NegYMask48
private noncomputable def m54 : Nat := certificateQuadGeo5R03NegYMask49
private noncomputable def m55 : Nat := certificateQuadGeo5R03NegYMask50
private noncomputable def m56 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [7278]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 24 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [33851, 78319, 31125, 35360, 43504, 53765, 107645, 78337, 35406, 78699, 70671, 107766, 205341,
    53834, 134954, 205230, 142115, 188552, 36008, 96076, 85541, 181409, 69563, 24519, 88745,
    35959, 43673, 85602, 18842, 24134, 7618, 53966, 53950, 108075, 142342, 24042, 63983, 188234,
    215718, 256379, 154561, 223096, 92458, 27567, 54328, 151495, 33590, 222410, 113723, 8881,
    131798, 100606, 111241, 100630, 108992, 74100, 85181, 121855, 41608, 1070, 42838, 24983,
    225904, 135109, 206355, 188953, 47553, 135310, 127021, 100747, 94671, 48341, 100692, 187481,
    206441, 79015, 26358, 131646, 1309, 139807, 33961, 176223, 30529, 211884, 734, 28080, 64860,
    194380, 151719, 27384, 64938, 88366, 74442, 36341, 106522, 26341, 8172, 1286, 47972, 128708,
    21192, 24655, 70805, 212321, 100912, 19562, 8460, 29755, 66326, 155515, 169749, 172661, 71991,
    141917, 223142, 9652, 212713, 46001, 161368, 199820, 154708, 55539, 169608, 79734, 176801,
    215643, 119740, 161993, 133000, 195792, 121992, 88971, 114055, 33256, 48814, 10883, 101621,
    48151, 107709, 233703, 27910, 135716, 182454, 69347, 55258, 71049, 200549, 20515, 10798,
    194212, 101974, 36993, 109695, 108185, 212429, 161586, 55818, 222869, 21421, 11904, 56217,
    94995, 222188, 57801, 11989, 88607, 220501, 192690, 88190, 177293, 11144, 37155, 222448, 3976,
    251111, 197651, 155656, 44518, 76497, 149519, 58669, 187601, 144473, 44599, 136050, 95224,
    3515, 161722, 100331, 80156, 106917, 37292, 26822, 11446, 193714, 28793, 69961, 235566,
    206847, 154837, 73839, 22067, 180657, 58424, 21088, 46170, 106465, 50897, 140943, 78549,
    69723, 133956, 49115, 30833, 50017, 258980, 58604, 65747, 49467, 86202, 216159, 206785, 96292,
    125876, 77379, 252832, 109721, 44445, 152310, 131624, 261063, 87212, 188311, 272608, 46626,
    136013, 193698, 49660, 37821, 222495, 12385, 212663, 102340, 121025, 41759, 36769, 94432,
    30505, 93085, 90178, 11535, 70046, 247738, 96639, 169930, 114547, 98846, 31801, 80672, 214493,
    144531, 96045, 13088, 156898, 44330, 120128, 190869, 31977, 2963, 11829, 49756, 2976, 11843,
    239854, 28201, 56349, 12958, 128150, 93003, 95115, 164394, 80414, 50315, 152120, 102837,
    207076, 10335, 3580, 57080, 212205, 248934, 126505, 3702, 95294, 183412, 122389, 31765, 25579,
    85190, 46982, 144190, 187671, 107031, 37963, 75406, 279942, 243458, 218620, 279958, 121089,
    115683, 249194, 169256, 127313, 115787, 38955, 249292, 255692, 241371, 51360, 51389, 279968,
    202045, 189659, 272892, 230101, 191542, 22803, 210740, 202184, 173896, 111752, 15126, 175230,
    257641, 5832, 236264, 111497, 116251, 116256, 193781, 250574, 103605, 180855, 251463, 279992,
    126208, 137983, 81882, 39402, 228957, 278431, 103782, 188426, 138071, 73205, 6157, 275278,
    51870, 211659, 255170, 165707, 153587, 242227, 82150, 147351, 168314, 147476, 204060, 147571,
    227803, 280007, 124523, 245204, 52258, 45107, 162795, 280028, 276279, 205683, 116857, 116865,
    280045, 168344, 121320, 178961, 104333, 234562, 264696, 280048, 143484, 261622, 104337,
    208706, 275762, 253901, 34930, 104527, 6659, 116945, 255207, 134735, 258323, 138377, 280067,
    110524, 265133, 210433, 179149, 253305, 280081, 121676, 199431, 16588, 23252, 280097, 272265,
    219718, 280123, 264244, 236536, 209046, 269314, 232633, 265573, 228122, 255272, 16887, 238114,
    7021, 229162, 258775, 167602, 243003, 274544, 265956, 243887, 88656, 280140, 159169, 53031,
    154005, 272537, 262740, 203084, 203098, 204164, 186867, 83065, 160534]
private theorem eq2c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [205966, 30204, 62838, 230704, 179472, 87982, 234875, 86975, 17267, 118990, 194653, 280157,
    182789, 280164, 266688, 275455, 141550, 246420, 228268, 245967, 45601, 40606, 40619, 236700,
    98207, 280177, 267998, 45360, 144803, 276574, 63228, 182809, 175428, 239747, 209447, 32688,
    280195, 225223, 228435, 261927, 125658, 253696, 187246, 273530, 209595, 252055, 92182, 280213,
    95848, 63559, 99683, 235056, 95866, 255655, 221904, 76133, 63665, 63688, 163656, 163695,
    139664, 95943]
private theorem eq2c450 : m2c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [7278]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -4, -1) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [7278]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -4, -3) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [0, 63834, 18350, 210822, 203633, 29630, 42358, 100451, 100439, 212307, 47252, 33176, 74411,
    240, 74842, 154500, 23986, 108193, 53979, 105962, 135044, 47273, 100470, 36025, 384, 35425,
    64012, 151671, 200239, 424, 134900, 27315, 70730, 43822, 106319, 8112, 194768, 26386, 697,
    601, 126868, 105901, 64458, 106152, 34071, 20278, 209819, 151651, 47734, 188269, 8647, 34043,
    34141, 113496, 100812, 108158, 108266, 36913, 36981, 64234, 43852, 69579, 183754, 19285,
    88082, 47867, 182981, 205379, 169577, 48444, 28382, 113806, 135487, 108486, 119953, 131576,
    71139, 200202, 48268, 106543, 112146, 140097, 189152, 36654, 69710, 2202, 10736, 205257,
    166340, 55998, 111711, 212546, 101228, 36948, 108563, 21537, 200751, 242088, 129033, 66654,
    11197, 66932, 26930, 166060, 25588, 199631, 219081, 79559, 92658, 100096, 113667, 64446,
    111681, 118525, 10752, 194889, 101454, 79428, 164837, 190590, 9202, 109704, 75124, 205407,
    57771, 169800, 150500, 98915, 92928, 194285, 50165, 11161, 3314, 152038, 44482, 127609, 88495,
    169706, 28691, 50415, 90053, 101729, 122161, 58655, 247412, 10378, 3553, 183044, 228926,
    46669, 102464, 145756, 11509, 90331, 10541, 99212, 71301, 102577, 78532, 136291, 160102,
    259231, 280228, 178241, 273744, 190208, 280252, 280265, 167050, 244954, 266896, 103276,
    176064, 231798, 118814, 280277, 242923, 280288, 81865, 137942, 263060, 103873, 275232, 224689,
    217499, 15689, 208515, 259277, 75887, 280312, 52150, 196697, 214685, 61790, 112647, 261602,
    234532, 260540, 235476, 189775, 150692, 252676, 23174, 128434, 226355, 240455, 251697, 153664,
    273502, 245289, 232451, 32496]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -4, -3) (1, 0, 1) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [7278]
private theorem eq6 : m5 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -8, -5) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23905, 188523, 181051, 43554, 175, 69059, 74029, 210839, 35986, 64328, 83743, 54091, 106005,
    18676, 7726, 19263, 35970, 134776, 134887, 109477, 64265, 47757, 71535, 113469, 53931, 1243,
    180420, 48275, 18982, 100833, 160654, 118356, 9198, 4023, 53997, 73580, 18710, 18725, 41584,
    71913, 198865, 24182, 203688, 2240, 24774, 142568, 211602, 163847, 80359, 102801, 37247,
    145572, 238070, 208431, 213433, 15700, 32280, 52443, 280333, 249665, 250669, 250681, 247329,
    148172]
private theorem eq7 : m5 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -8, -7) (1, 0, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [42348, 23905, 53858, 139727, 35986, 83741, 204522, 33884, 7726, 64837, 189702, 410, 118356,
    71535, 35970, 134776, 18725, 902, 25068, 100833, 47757, 113469, 73580, 1243, 106350, 180420,
    18982, 192771, 56133, 142568, 250182, 53997, 24384, 198865, 64265, 121544, 77023, 172085,
    2240, 87590, 9610, 211602, 56187, 84773, 92875, 199555, 163847, 102801, 258507, 210610,
    237998, 30486, 46651, 156840, 102637, 60482, 280339, 78645, 208431, 194576, 116738, 196784,
    259790, 250669, 147836, 247329, 148172, 276335]
private theorem eq8 : m5 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -8, -7) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [53858, 139727, 78795, 33884, 7726, 410, 83741, 54091, 189702, 53931, 109483, 168501, 134776,
    88861, 106005, 274486, 113469, 73580, 1243, 215731, 24182, 255494, 100833, 77023, 192771,
    2240, 56133, 112059, 37247, 90034, 250182, 200895, 53997, 368, 34405, 24384, 198865, 8969,
    19304, 121544, 171859, 121966, 87590, 209857, 206702, 211602, 189235, 79843, 84773, 92875,
    199555, 102801, 258507, 89437, 210610, 142661, 156840, 220329, 127288, 109265, 108727, 60482,
    280367, 255131, 280378, 208431, 39643, 194576, 205016, 116738, 15925, 279913, 280385, 249665,
    259790, 250669, 269286, 240607, 276335]
private theorem eq9 : m5 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -8, -5) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [76144, 35386, 210822, 42358, 74411, 24375, 190415, 205923, 189700, 53931, 200054, 36025,
    222372, 255505, 24335, 64012, 100820, 64342, 24182, 259998, 85786, 64557, 200146, 163727,
    92424, 142324, 128735, 36440, 262514, 78890, 78360, 190259, 7784, 198440, 19263, 8818, 79172,
    74039, 88082, 200342, 33549, 45444, 108193, 85568, 100812, 189152, 36232, 257385, 189355,
    47884, 71139, 8112, 200274, 48268, 19718, 74992, 206418, 92658, 69287, 24384, 131437, 27610,
    79125, 113806, 113223, 136458, 113866, 80636, 48082, 183754, 19304, 215731, 174902, 48444,
    118525, 166340, 35649, 233615, 94830, 140075, 9782, 246456, 106319, 28056, 1262, 88377,
    160680, 2202, 11899, 205257, 184255, 209857, 101575, 216571, 33013, 28173, 113239, 150500,
    92921, 129033, 172755, 72678, 21043, 25588, 219081, 184599, 4274, 129331, 34405, 29715,
    106152, 19285, 66290, 36654, 57707, 199036, 233760, 256054, 55760, 80315, 25245, 92596,
    149562, 42474, 46949, 89247, 75124, 150487, 98915, 112974, 92928, 258680, 125968, 152038,
    96326, 195619, 44500, 34610, 2621, 37247, 177426, 258507, 89437, 181206, 28691, 4103, 149501,
    72603, 10376, 3553, 41507, 11436, 134259, 66866, 233651, 220329, 11509, 145469, 26930, 25532,
    43270, 114530, 90331, 156745, 10541, 3847, 102577, 160102, 58567, 280228, 178241, 109265,
    190208, 280252, 152878, 280410, 14642, 120717, 224129, 108727, 167050, 244954, 146952, 143223,
    243622, 270363, 116236, 255131, 61396, 246908, 280378, 39643, 88642, 259447, 97909, 71464,
    91538, 83049, 236561, 91598, 205899, 280425, 151344, 276224, 225764, 163115, 172461, 53374,
    63253, 245557, 270910, 262640, 209483, 225234, 163452, 273128, 204179, 168360, 198722, 241978,
    225343, 87110, 228853, 143914, 268574]
private theorem eq10 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [7278]
private theorem eq11 : m10 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -8, -1) (1, 0, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [7278]
private theorem eq12 : m10 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -8, -3) (1, 0, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [0, 63834, 18350, 53858, 29630, 78795, 212307, 154500, 105962, 47273, 53979, 255494, 151651,
    33194, 410, 1243, 121544, 108158, 134900, 131576, 200202, 1425, 34071, 171859, 47867, 121966,
    192771, 69710, 55998, 21537, 92875, 11197, 71301, 46686, 99228, 102613, 273744, 60482, 266896,
    103873]
private theorem eq13 : m10 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -8, -3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [7278]
private theorem eq14 : m10 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -8, -1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [33851, 78319, 35364, 53, 210822, 23856, 47260, 47273, 107645, 35406, 78697, 71497, 24172,
    205230, 53858, 83686, 181459, 41320, 41277, 78795, 189702, 85612, 69563, 410, 108193, 24519,
    47460, 18692, 53979, 96015, 88745, 43665, 33884, 424, 64280, 230982, 33888, 223096, 229656,
    8879, 45690, 183754, 118429, 36440, 28304, 27610, 127021, 139979, 225904, 259998, 100812,
    188953, 68967, 111636, 48113, 24655, 19285, 7877, 34405, 26552, 24384, 695, 189355, 8818,
    121544, 171859, 209819, 55016, 198440, 200361, 24538, 199816, 112156, 1309, 35570, 255494,
    126868, 69139, 70730, 1243, 200202, 8460, 64830, 139807, 64565, 73620, 69165, 902, 8969,
    34071, 20278, 209828, 188333, 47734, 92658, 69275, 77056, 48881, 118525, 101158, 20515,
    128878, 79310, 113223, 9308, 37053, 212346, 1286, 66326, 55932, 49793, 20425, 48444, 166340,
    56622, 161530, 212571, 149415, 142530, 3251, 121992, 182492, 149562, 161368, 160680, 192771,
    184255, 79428, 109533, 49115, 3239, 114055, 222869, 10752, 205257, 164837, 49272, 189235,
    84773, 150487, 113250, 11108, 109721, 94411, 127609, 251107, 197661, 71241, 169700, 90002,
    122675, 156988, 210610, 12385, 21867, 66808, 149654, 10390, 11399, 90138, 3632, 218336,
    131713, 169862, 119413, 150457, 58263, 37453, 69959, 12526, 189987, 136667, 11605, 90331,
    95331, 80672, 106465, 99228, 233234, 12830, 57624, 111681, 108573, 88538, 42881, 92596, 20694,
    50617, 28201, 88546, 49459, 150500, 112086, 108609, 94379, 194285, 77379, 98948, 89309,
    125972, 152294, 66640, 250151, 190792, 266144, 131988, 90028, 181214, 193708, 149501, 149519,
    80156, 102324, 210929, 206821, 142679, 109773, 76388, 41745, 94432, 46651, 95294, 193714,
    145756, 156840, 44699, 57321, 11500, 11517, 26930, 31765, 209955, 43270, 11581, 57412, 30060,
    98832, 199617, 12710, 42710, 156898, 177374, 89777, 11055, 50223, 37163, 50277, 233331,
    122144, 161737, 4162, 212485, 126904, 20988, 37492, 142915, 133719, 96035, 192852, 184466,
    13088, 276555, 73065, 30674, 22679, 51073, 14642, 172716, 84349, 210177, 225441, 252624,
    60482, 236077, 107195, 185499, 268620, 81664, 185507, 276993, 268173, 249292, 260426, 263384,
    221001, 263403, 280438, 280453, 185578, 280466, 14889, 280277, 218663, 272915, 276502, 103465,
    51591, 227448, 280486, 149972, 132381, 22924, 194551, 208103, 232758, 227523, 202231, 127125,
    110392, 121253, 219423, 190058, 61383, 5976, 120472, 280378, 253151, 132413, 277069, 224689,
    191818, 112566, 82150, 258914, 15672, 113055, 15739, 78267, 15884, 202450, 234438, 147571,
    126327, 279913, 280501, 147642, 61754, 280518, 61790, 280541, 116869, 191959, 239272, 187969,
    165192, 138220, 158747, 217600, 134735, 259790, 116975, 165840, 162901, 23174, 128434, 143554,
    240455, 104582, 219210, 6835, 265133, 188028, 196903, 253307, 280554, 158864, 230463, 16578,
    188463, 272301, 23276, 251697, 45257, 138702, 153664, 23369, 209046, 110647, 232461, 143743,
    256862, 247312, 153774, 167566, 213697, 280569, 256870, 52792, 167625, 276335, 62520, 68352,
    250827, 52921, 276763, 222803, 273084, 241882, 251808, 127902, 93535, 234764, 241892, 91548,
    164514, 225752, 91598, 205899, 53118, 151344, 179429, 193142, 218800, 203155, 255634, 86975,
    159325, 200037, 276869, 53211, 280157, 164540, 245967, 150196, 260026, 83232, 125304, 40606,
    139151, 53374, 236700, 139190, 276574, 280588, 63253, 250880, 236777, 105420, 260665, 110805,
    253688, 251941, 125519, 260779, 17653, 163437, 187183, 280606, 274392, 225234]
private theorem eq15c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [163452, 235047, 204179, 277626, 203450, 139411, 258560, 155418, 264505, 85471, 255485, 164744,
    276125, 46477, 159721, 270760]
private theorem eq15c450 : m15c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [35386, 144, 142, 134931, 42358, 63945, 53834, 29630, 74411, 96076, 85541, 188552, 43606,
    134913, 127060, 181409, 384, 36025, 200054, 94592, 45444, 88026, 139773, 368, 74716, 85568,
    27315, 43996, 71515, 108075, 63975, 19524, 100692, 128735, 150396, 100711, 74100, 256379,
    41352, 27567, 30537, 47972, 100820, 206355, 34141, 24182, 235505, 151495, 135109, 92458,
    163727, 220243, 8172, 24983, 69287, 113723, 194768, 8112, 200274, 7784, 47867, 168501, 79172,
    64012, 48268, 1425, 205379, 74442, 7618, 181288, 214289, 200342, 194370, 145039, 34229, 42848,
    42838, 106127, 84963, 108243, 71139, 190259, 128708, 79015, 252521, 168369, 41692, 85878,
    222188, 9782, 100868, 106522, 27429, 1111, 107709, 131646, 107724, 169749, 33694, 21519,
    11989, 88190, 121025, 170009, 73839, 87409, 77219, 144423, 135716, 182454, 55258, 169621,
    155515, 206702, 106661, 190590, 9161, 190739, 233615, 46929, 49329, 106772, 199950, 197622,
    169800, 102738, 98935, 258680, 84042, 11095, 252832, 2509, 254776, 195619, 88495, 155656,
    3367, 44518, 10376, 3553, 41507, 136117, 134263, 192841, 206065, 145455, 43177, 22067, 11631,
    144531, 11661, 225384, 102613, 64444, 101109, 36654, 33013, 113239, 75124, 238556, 92875,
    86209, 99798, 12098, 125860, 125876, 28028, 111380, 12984, 86085, 87212, 50315, 4014, 177077,
    21637, 258507, 206808, 58062, 161811, 144343, 90127, 30505, 11436, 31757, 65999, 86466,
    127288, 188397, 25522, 206847, 247941, 175917, 247738, 169930, 156745, 46686, 187671, 31977,
    106501, 25639, 11829, 210169, 280623, 169256, 185381, 185681, 198561, 187797, 141220, 143223,
    231942, 210325, 228957, 81989, 61396, 271660, 280635, 147351, 258532, 29226, 52150, 241680,
    227803, 162795, 252438, 235476, 280651, 253901, 117001, 269294, 110524, 180955, 6859, 108015,
    280081, 272265, 280665, 148091, 280675, 104988, 248649, 221687, 148269, 272537, 117606,
    199767, 203098, 62834, 225764, 179489, 251900, 99631, 222085, 228268, 83229, 265146, 172461,
    144803, 23479, 258038, 17669, 192479, 276249, 63450, 163553, 92125, 280701, 18041, 87110,
    125665, 259630, 187454]
private theorem eq16 : m15 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [76144, 23934, 43504, 53765, 78669, 35959, 134954, 47391, 7585, 24060, 88805, 64183, 88366,
    78337, 7488, 7645, 74039, 64342, 92424, 100747, 85786, 33194, 78360, 19718, 222410, 65031,
    64527, 73576, 1070, 48053, 21192, 19562, 64938, 100606, 154561, 206418, 64860, 142807, 24134,
    25011, 181107, 8990, 33961, 233703, 2202, 69347, 188765, 109695, 46056, 57801, 112127, 177334,
    133025, 106005, 43903, 100912, 26341, 92561, 28056, 8737, 36349, 31481, 66290, 113175, 140075,
    42474, 89247, 28448, 152038, 44500, 2621, 106893, 80104, 122185, 184420, 26846, 72071, 106972,
    65321, 10541, 101872, 46170, 57528, 133455, 50934, 279942, 280410, 170963, 257641, 243622,
    241430, 263783, 232041, 82037, 232083, 259447, 179472, 141550, 240558, 274245, 163393, 187135,
    280710, 214084, 231396, 280721, 253696, 209595, 143967, 105704, 187427]
private theorem eq17 : m16 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [0, 76144, 63834, 43504, 31125, 18350, 53765, 78337, 240, 35959, 134954, 100606, 106005, 35425,
    74039, 94671, 19718, 108158, 233703, 69710, 113806, 24134, 83741, 41608, 1070, 26341, 28056,
    19562, 88861, 2202, 69347, 21551, 57801, 3331, 11197, 30642, 219081, 160102, 280410, 158073]
private theorem eq18 : m16 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63834, 31146, 31125, 78686, 105833, 214874, 132550, 139881, 100470, 181050, 204522, 35959,
    35888, 240, 83671, 182402, 176196, 139727, 95952, 83741, 64938, 85181, 92424, 78930, 215718,
    200239, 176338, 94635, 105901, 154561, 78710, 134954, 120428, 47663, 222414, 69322, 2353,
    21192, 1036, 734, 142546, 7645, 24134, 69195, 26341, 34053, 43980, 106131, 211884, 188269,
    183939, 69710, 111711, 101349, 34214, 46056, 21551, 89281, 3331, 18842, 134900, 8737, 8990,
    212321, 226626, 33961, 233703, 2202, 69347, 150475, 34190, 101228, 255666, 55753, 92584,
    140079, 89247, 109704, 96254, 131937, 92887, 95018, 88205, 152038, 131624, 75356, 25361,
    122185, 102340, 177159, 140305, 101819, 89624, 267504, 102939, 44771, 251391, 134298, 60551,
    61272, 189666, 82037, 124572, 127422, 232400, 141533, 233440, 209102, 275890, 192311, 62890,
    167759, 141550, 218827, 117817, 209447, 187247, 280736, 209595, 139437]
private theorem eq19 : m16 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63834, 31146, 78686, 68769, 53765, 45673, 105833, 132550, 204268, 181424, 181050, 7488, 74834,
    47391, 43030, 43903, 47488, 83741, 78669, 83671, 180251, 78710, 85786, 78360, 78930, 100494,
    1036, 200239, 182402, 88805, 222414, 24262, 24042, 48082, 181107, 176338, 8990, 69322, 65031,
    89072, 55753, 7645, 78902, 8737, 211874, 8652, 142807, 46056, 89281, 3331, 216600, 93160,
    69195, 100912, 187524, 33961, 2194, 258111, 151893, 9610, 140644, 188765, 140079, 96254,
    131937, 80104, 129367, 122185, 177159, 140305, 72071, 177180, 106972, 89624, 21953, 177334,
    267504, 102939, 44771, 22159, 12695, 67105, 80698, 46182, 251391, 278047, 134298, 118689,
    158073, 189666, 82037, 52572, 275885, 84488, 192311, 274245, 163393, 187135, 240173]
private theorem eq20 : m16 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [0, 63834, 31125, 144, 35933, 29630, 53834, 78337, 182402, 134954, 74411, 139727, 127060, 96076,
    85541, 42358, 188552, 204522, 36025, 78972, 74100, 256379, 100470, 384, 134887, 83741, 215718,
    134900, 200239, 95952, 120428, 135109, 194768, 180225, 27315, 35425, 100692, 240, 35959,
    53997, 24983, 182981, 43822, 64012, 47972, 47867, 188269, 734, 134776, 108075, 18725, 42838,
    34053, 128734, 88861, 100833, 151651, 211884, 79015, 205379, 36913, 368, 26341, 84963, 19549,
    34141, 1425, 131646, 131439, 43996, 113723, 140097, 108158, 128708, 212325, 69710, 154708,
    28382, 169749, 87590, 111711, 119953, 168369, 2346, 73580, 63975, 43852, 8172, 71139, 106131,
    8112, 77023, 233703, 36654, 2202, 48974, 113806, 128827, 119740, 101349, 101228, 2353, 255666,
    1903, 169800, 102738, 92887, 101665, 88190, 195619, 206808, 250182, 3515, 87409, 27429, 48268,
    119853, 190259, 601, 121966, 188737, 69347, 204420, 155515, 150475, 75124, 21551, 209898,
    92875, 198325, 50165, 12984, 86085, 44482, 3331, 11197, 11206, 155656, 28691, 136013, 101729,
    75356, 136826, 106917, 102340, 10378, 3553, 57090, 36769, 30486, 30505, 212243, 206065,
    267504, 141979, 210031, 102939, 11631, 12742, 160102, 98875, 229020, 178241, 210169, 169256,
    134298, 280410, 120717, 185409, 207946, 22803, 271319, 280764, 147035, 130691, 185862, 198588,
    221199, 228957, 103873, 78645, 153496, 147351, 113282, 208515, 52150, 227803, 280028, 276279,
    235476, 167301, 143484, 196774, 280778, 196784, 6654, 258323, 226355, 247651, 46751, 198687,
    127422, 280665, 280785, 217824, 141533]
private theorem eq21 : m15 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [43504, 18350, 74842, 100439, 33176, 27567, 94592, 41608, 1070, 7726, 23986, 131576, 24182,
    26358, 168501, 106185, 85568, 24134, 7618, 69579, 19524, 94671, 105962, 100606, 27910, 55539,
    169608, 206848, 135487, 11989, 90034, 30642, 69287, 30537, 1036, 100630, 135716, 128609,
    206702, 205407, 112059, 57801, 88607, 98915, 84042, 125876, 11095, 111380, 46626, 161811,
    142661, 136119, 34692, 228926, 206847, 96639, 46686, 46170, 102613, 217270, 60551, 280806,
    162795, 252438, 250669, 269286, 196968, 167602]
private theorem eq22 : m21 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [76167, 23905, 43504, 139881, 18350, 33176, 100439, 139773, 154500, 27567, 94671, 160597, 26176,
    23986, 1070, 64234, 131576, 183939, 69579, 19524, 100606, 31552, 2240, 135487, 235552, 100630,
    27910, 135716, 169577, 55539, 169608, 133120, 45952, 65620, 194212, 11989, 125876, 161687,
    58076, 183044, 128172, 34692, 228926, 66932, 206847, 96639, 217270, 60551, 280831, 275232,
    124357, 162795, 280838, 258481, 196968, 167602, 247329, 148172]
private theorem eq23 : m21 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [76167, 23905, 43504, 139881, 74716, 33176, 100439, 139773, 64771, 139731, 18569, 94592, 94671,
    26176, 23986, 113487, 160597, 31452, 9590, 183939, 7618, 69579, 19524, 151623, 24342, 70836,
    88026, 94857, 27910, 206848, 133758, 133120, 45952, 65620, 259884, 251023, 93934, 200630,
    161687, 58076, 183040, 34692, 228926, 163939, 66932, 206847, 21019, 86527, 30642, 102613,
    107092, 217451, 275232, 252438, 272245, 275780, 269286]
private theorem eq24 : m21 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [139881, 74716, 139731, 132550, 139773, 88026, 94592, 235505, 100588, 71515, 19524, 24182,
    168501, 9590, 200054, 7618, 19361, 214289, 24342, 183939, 206848, 259884, 251023, 95018, 7645,
    85568, 108243, 45952, 96254, 11989, 131937, 28003, 84042, 11095, 93934, 161687, 58062, 161811,
    37328, 136117, 228926, 25522, 206847, 86527, 30642, 46686, 102613, 107092, 251391, 280623,
    263369, 60551, 280849, 217451, 258268, 158671, 162795, 252438, 275780, 269286, 108015, 275370,
    167600]
private theorem eq25 : m21 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [31131, 18374, 214874, 26145, 63834, 144, 132550, 29630, 139881, 181050, 119119, 42358, 182402,
    27240, 176196, 204522, 139727, 139731, 53997, 74411, 47405, 139773, 96077, 85541, 74716, 384,
    134887, 83741, 83671, 88026, 36025, 27315, 128734, 74100, 222414, 100472, 176263, 105901,
    43606, 150396, 31452, 215718, 235505, 107662, 176338, 95952, 100588, 200239, 94635, 27251,
    149243, 206346, 47663, 113487, 200275, 676, 182981, 168501, 79172, 1014, 34141, 126855,
    188269, 79234, 24042, 108243, 43996, 47972, 64343, 151623, 194768, 47765, 100833, 27735,
    200342, 149205, 149223, 144290, 66388, 9590, 42838, 26341, 19361, 131646, 140097, 8479, 54756,
    74902, 24342, 183939, 734, 205379, 142546, 7645, 64724, 24547, 27429, 43980, 131439, 190259,
    128708, 211884, 151049, 206848, 255666, 19524, 48268, 113723, 233703, 36654, 128611, 133758,
    204420, 133120, 155515, 151893, 45952, 111711, 168369, 161768, 164614, 190590, 1903, 176871,
    235578, 171981, 140079, 205779, 122240, 169800, 95018, 195629, 134247, 200638, 161687, 75356,
    206065, 267504, 210031, 368, 7618, 43852, 69195, 8172, 106319, 106131, 1036, 27384, 121966,
    247518, 69696, 26736, 79688, 48974, 184272, 65620, 9161, 41692, 160903, 48734, 9748, 94812,
    48788, 55753, 46056, 206628, 180582, 259884, 96254, 89878, 209898, 92875, 198325, 251023,
    28003, 101665, 89281, 95055, 11095, 88205, 86241, 66638, 12984, 44482, 3331, 131625, 11206,
    28218, 133014, 87212, 177077, 206808, 250182, 101729, 3459, 58062, 161811, 122185, 102340,
    10376, 3553, 36769, 30486, 30505, 101819, 31753, 33329, 145432, 207033, 86527, 102939, 30642,
    169930, 11631, 28269, 187671, 56497, 100281, 101906, 102613, 98875, 107092, 155477, 251391,
    229020, 75664, 169256, 134298, 263369, 264652, 221191, 217451, 189666, 276259, 147200, 215381,
    258268, 280028, 213533, 276279, 252438, 52352, 272245, 192037, 247112, 6654, 275780, 269286,
    127422, 276288, 237834, 272265, 230500, 275370, 217838, 141533, 209102, 275890, 159257,
    263207, 62890, 168841, 83156, 43013, 139164, 63450, 197353, 276206, 118061, 240173, 139437,
    163553, 35283, 87106]
private theorem eq26 : m15 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [134954, 63945, 7308, 94592, 78972, 85568, 134900, 181402, 35425, 78930, 256379, 240, 100692,
    214289, 119953, 200054, 181424, 134776, 64012, 63975, 71628, 212321, 169749, 34190, 1919,
    56231, 102738, 92887, 25350, 45673, 188552, 71808, 34053, 8112, 8737, 1425, 206702, 150475,
    49908, 2353, 36993, 125860, 88190, 166111, 258507, 177159, 152376, 46182, 52059, 227803,
    162795, 124572, 235476, 188008, 127152, 110551, 280870, 266608, 141550, 144803]
private theorem eq27 : m26 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [76167, 35933, 43504, 47247, 134954, 134900, 64771, 107773, 160597, 43822, 161315, 240, 35425,
    94857, 48209, 100692, 107796, 119953, 78337, 100439, 183849, 69579, 168491, 119740, 71292,
    175917, 35959, 134776, 64012, 34053, 70972, 8112, 19702, 1425, 70836, 54793, 212325, 169749,
    49908, 2353, 36993, 92887, 88190, 136013, 187601, 58098, 228926, 177461, 206847, 21019, 22803,
    235476, 280870, 141550, 144803]
private theorem eq28 : m26 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [76167, 47247, 7308, 33219, 78972, 159832, 134900, 214253, 64771, 113537, 43822, 107773, 47488,
    48209, 78337, 181424, 35425, 94857, 71628, 119953, 240, 134776, 183849, 69579, 168491, 70836,
    239808, 1919, 56231, 71292, 45673, 64012, 71808, 34053, 8737, 19702, 54793, 206702, 223142,
    36993, 92887, 125860, 166111, 58066, 2883, 177461, 206847, 21019, 269233, 52059, 127152,
    165361, 280870]
private theorem eq29 : m26 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [63945, 7308, 33219, 159832, 85568, 134900, 181402, 47488, 64771, 113537, 94857, 78930, 107773,
    214253, 100692, 214289, 71628, 132850, 8990, 88056, 43781, 136021, 181424, 168491, 33534,
    144917, 134491, 239808, 1919, 56231, 28225, 71292, 45673, 232905, 71808, 106127, 8737, 19702,
    48340, 182502, 69322, 19478, 101306, 55232, 169749, 122623, 109967, 56273, 125860, 145655,
    166111, 177159, 58066, 67105, 152376, 46182, 30697, 162795, 275769, 127152, 186723]
private theorem eq30 : m26 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [31146, 63834, 68769, 7308, 35386, 144, 78686, 132550, 105833, 45673, 63945, 204268, 35888,
    181050, 29630, 83671, 182402, 84609, 78710, 43606, 27240, 134913, 95952, 94592, 63983, 180251,
    83741, 27315, 88026, 24042, 47488, 139773, 200054, 74716, 34141, 78930, 181424, 85568, 150396,
    84640, 222414, 176263, 200208, 24671, 94635, 108243, 176338, 190423, 7645, 200239, 19524,
    8737, 69289, 1425, 235505, 168501, 64084, 368, 69195, 85818, 7784, 198299, 240716, 100868,
    1036, 214289, 131646, 64343, 8652, 19478, 49021, 142546, 106724, 7618, 106522, 33534, 47771,
    126855, 54756, 54920, 69322, 64444, 101013, 264272, 76329, 48734, 46046, 46056, 122623,
    106315, 24547, 74902, 8990, 166309, 45952, 168369, 9610, 255666, 41692, 190739, 233615, 9748,
    9806, 66526, 78902, 54955, 106127, 88861, 47972, 140097, 211874, 26305, 107724, 135716,
    169749, 113806, 206702, 184272, 9161, 194917, 140079, 239824, 106778, 102101, 89281, 125860,
    2509, 29899, 195629, 207000, 28218, 28225, 50315, 80104, 184420, 26847, 101819, 169219,
    267504, 93160, 46182, 50894, 247518, 156618, 55488, 26736, 133120, 151893, 109641, 216575,
    96254, 131937, 89878, 92875, 251023, 95018, 95034, 129153, 11095, 88205, 209844, 134247, 4014,
    56947, 3367, 21637, 4054, 3459, 215188, 58062, 161811, 122185, 177159, 140305, 12432, 212242,
    177180, 31757, 33329, 89624, 177334, 145455, 188397, 44771, 11631, 12695, 150520, 67105,
    11739, 86153, 65366, 33743, 102613, 13149, 107092, 251391, 169256, 134298, 263369, 244931,
    207946, 248336, 158073, 61272, 217451, 228957, 61396, 189666, 233399, 39557, 233524, 275233,
    246263, 153496, 280635, 104003, 258268, 213457, 213533, 252438, 52352, 52572, 269286, 232384,
    168120, 232400, 275864, 104988, 275885, 237895, 273565, 95591, 62560, 273060, 125132, 82999,
    275890, 280895, 251900, 43009, 40670, 43460, 161126, 276535, 179703, 192479, 209565, 244467,
    139437, 125665, 171398]
private theorem eq31 : m15 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [43030, 70604, 43506, 95976, 214874, 47383, 384, 7488, 214243, 74834, 36025, 41585, 256379,
    74411, 78360, 45444, 182502, 118329, 151495, 200342, 100494, 48268, 100820, 7903, 194768,
    42358, 42838, 27429, 8112, 200274, 187524, 79172, 220243, 89072, 65262, 258680, 33717, 31160,
    34027, 128735, 190259, 87191, 166289, 205379, 36654, 106576, 55232, 169621, 155515, 140644,
    188765, 141927, 21519, 9782, 149440, 102738, 88182, 21605, 50727, 44518, 129367, 136021,
    106449, 121025, 58175, 33102, 21953, 86527, 102939, 216600, 156745, 46686, 202013, 147035,
    249937, 81989, 165743, 155230, 227803, 246219, 253901, 6659, 272265, 276740, 148269, 117606,
    84488, 250968, 163393]
private theorem eq32 : m31 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [31131, 18374, 139881, 204522, 214874, 384, 139727, 128735, 74100, 121890, 188552, 100472,
    105901, 107662, 42358, 36025, 106131, 100590, 256379, 74411, 214243, 85541, 135109, 151495,
    96077, 45444, 27429, 48268, 215718, 734, 200342, 220243, 2353, 176871, 42838, 26341, 200275,
    194768, 24342, 188269, 183939, 205379, 79172, 155515, 111711, 235578, 200638, 75356, 27251,
    134887, 87409, 1014, 190259, 128708, 151049, 233703, 36654, 69710, 204420, 190590, 34214,
    92584, 9782, 169800, 102738, 258680, 205414, 44518, 25369, 3553, 121025, 145432, 141979,
    210031, 86527, 102939, 156745, 46686, 36830, 98875, 155477, 280623, 202013, 147035, 215381,
    227803, 235476, 127422, 272265, 141533, 205710, 117817, 250968, 209595, 276206]
private theorem eq33 : m31 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [31131, 26145, 32785, 18376, 43506, 70604, 139881, 204522, 214874, 181402, 384, 53999, 107662,
    42358, 100590, 74411, 107773, 100494, 96077, 85541, 68914, 7903, 79234, 139727, 214253, 26341,
    27429, 106131, 48268, 182502, 128708, 188269, 183939, 43781, 155515, 176871, 28629, 75356,
    134887, 34027, 1014, 200275, 194768, 24342, 151049, 233703, 36654, 106576, 69696, 204420,
    55232, 134444, 111711, 34470, 239808, 161768, 190590, 254456, 94812, 133014, 200638, 136021,
    210031, 86527, 102939, 102572, 144531, 98875, 30697, 202013, 155230, 272265, 276249, 209595,
    118019, 276206]
private theorem eq34 : m31 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [181192, 32785, 18376, 68766, 70604, 47383, 214243, 43506, 76754, 53999, 95976, 128735, 100494,
    68914, 41585, 107662, 151495, 70871, 78360, 26358, 100590, 42354, 200275, 7903, 188269,
    187524, 43781, 65262, 11178, 80425, 200638, 1014, 87191, 172050, 21306, 134444, 34470, 161768,
    89072, 140644, 149440, 205799, 258680, 50727, 92969, 156946, 28629, 133014, 95129, 129367,
    136021, 58175, 66840, 21953, 10507, 86527, 195546, 30697, 224526, 249937, 165743, 155230,
    227803, 246219, 205710]
private theorem eq35 : m31 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [35364, 53, 47277, 31146, 35386, 45434, 43030, 68766, 35888, 78669, 29630, 63984, 63945, 41285,
    210516, 158, 78699, 7585, 18521, 180251, 24172, 205226, 200054, 78360, 85595, 193389, 189700,
    100494, 92412, 71515, 64183, 181454, 85568, 410, 63983, 35460, 7488, 78795, 7509, 111257,
    94592, 96015, 27335, 54072, 256379, 48113, 181636, 106315, 54009, 106127, 181107, 128735,
    235505, 223088, 92424, 255505, 45650, 128015, 131517, 205655, 259757, 7962, 109006, 200146,
    222393, 88805, 151495, 200274, 69289, 48245, 183697, 161308, 7784, 48002, 78930, 149194,
    54719, 46514, 54636, 100852, 85818, 26366, 36381, 172730, 77056, 214289, 34071, 36442, 19285,
    87191, 135074, 54778, 126868, 24484, 92658, 24620, 36353, 45462, 29808, 19195, 79000, 106522,
    108243, 199536, 171859, 54920, 1425, 20278, 8990, 155441, 240716, 257353, 8680, 1453, 42848,
    92619, 198442, 850, 183754, 19401, 79591, 36876, 65460, 150421, 216130, 3014, 154714, 46046,
    20064, 194917, 101592, 149440, 79334, 64982, 259679, 121937, 27873, 111681, 172050, 189516,
    11858, 192771, 106576, 258097, 169749, 127579, 10098, 9505, 181689, 140622, 109641, 149415,
    187574, 184505, 214436, 89072, 164242, 190739, 257109, 233615, 75046, 20594, 182492, 198246,
    189203, 216575, 9782, 114055, 9841, 176647, 280896, 239824, 106772, 20694, 108609, 75198,
    215490, 120624, 232541, 37163, 194840, 31890, 195629, 95129, 243195, 180615, 184420, 145735,
    31715, 177180, 126505, 96142, 114566, 65143, 113936, 240221, 80295, 280923, 160680, 9924,
    184255, 135794, 66396, 31837, 204600, 65626, 9610, 25196, 10814, 9161, 128878, 41692, 197532,
    165457, 37053, 140075, 248022, 33019, 150434, 49329, 75155, 92875, 69462, 10996, 49430,
    205798, 216159, 31878, 102101, 95051, 84054, 127259, 11161, 252834, 2552, 31656, 28218, 4014,
    96414, 3367, 212010, 80104, 80112, 11300, 90034, 129367, 136023, 215745, 161737, 197669,
    90138, 11428, 112127, 72071, 161863, 134263, 66876, 12710, 20203, 57528, 184599, 102613,
    177239, 89777, 12801, 50548, 122579, 106501, 77807, 76636, 49760, 65065, 10609, 72326, 142776,
    101109, 10198, 37010, 112045, 166371, 96261, 112012, 79896, 206785, 163912, 12907, 2470, 2505,
    3303, 152294, 12183, 111401, 66779, 76497, 106893, 21637, 181214, 218375, 21744, 20142, 86401,
    58062, 161811, 21834, 26822, 11390, 228602, 220139, 46651, 89613, 3702, 109805, 101844, 37453,
    41769, 41777, 65985, 140767, 260817, 154823, 188397, 247943, 216600, 195678, 206947, 34727,
    46686, 140875, 93160, 233365, 80698, 21140, 86153, 50894, 45718, 184110, 89837, 152015, 98968,
    177077, 258507, 50796, 93014, 122163, 66816, 72717, 28859, 33717, 43177, 199631, 207043,
    44771, 58424, 21088, 13076, 11739, 70959, 215210, 216826, 132068, 129512, 238733, 84885,
    13189, 85433, 267811, 122824, 280940, 273584, 157123, 280944, 240259, 215541, 280974, 80812,
    133878, 218460, 152430, 276961, 152461, 115193, 242488, 280982, 170301, 242320, 280999, 93323,
    44846, 269354, 195996, 201276, 196015, 212832, 150534, 281019, 183201, 170413, 281039, 227247,
    136965, 38414, 197780, 227250, 123068, 90967, 252292, 164431, 281053, 149848, 217040, 217064,
    244835, 76669, 205475, 276482, 219425, 95493, 252313, 59654, 207537, 262858, 268031, 252331,
    173768, 244889, 276951, 95557, 222639, 281062, 137594, 84278, 97795, 156473, 146557, 91333,
    281082, 201893, 281101, 281105, 224108, 272002, 280623, 240372, 231682, 14642, 22764, 239039,
    222656, 172716, 121150]
private theorem eq36c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [118658, 185381, 272445, 210177, 118689, 60447, 51230, 281133, 110269, 130275, 111738, 81672,
    103286, 214961, 170963, 187797, 137788, 208042, 245879, 172378, 60833, 281146, 231942, 147035,
    86870, 210321, 277014, 228957, 116445, 275214, 256709, 221262, 5976, 5990, 76702, 232041,
    189666, 251035, 233397, 281162, 174107, 229392, 229293, 280635, 224684, 277069, 103952,
    265786, 272220, 15682, 258532, 70337, 165313, 194568, 202402, 281172, 132451, 82241, 281186,
    227803, 193835, 281210, 281230, 124572, 191959, 61822, 246219, 32278, 32294, 253197, 281241,
    178961, 6393, 52352, 6418, 39885, 6659, 167332, 16320, 158803, 182105, 230413, 131071, 39971,
    117028, 269294, 240463, 255227, 104582, 215918, 133608, 168452, 276740, 221675, 273060,
    125132, 264059, 182200, 117606, 262742, 83049, 176057, 87281, 203084, 209208, 203098, 257342,
    154128, 159294, 171201, 100390, 160448, 86975, 276869, 53211, 169152, 174572, 91694, 199512,
    222987, 251900, 168863, 175292, 281261, 141569, 105340, 40606, 139183, 45351, 276574, 281276,
    17538, 281285, 281311, 258807, 281321, 187107, 163350, 276535, 274245, 163393, 117907, 98328,
    249127, 214084, 76133, 105629, 87140, 41070, 262055, 164204, 105704, 187427, 270760, 203568,
    239702, 281342, 165926, 193232, 23842]
private theorem eq36c450 : m36c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [27155, 43506, 23856, 203616, 32782, 42358, 105850, 35911, 119, 134854, 160548, 43582, 181482,
    43903, 78686, 85786, 213, 176223, 7470, 182291, 29668, 47434, 120494, 43187, 47391, 181438,
    76754, 53858, 31162, 33511, 33194, 43073, 68869, 18836, 36025, 74706, 27316, 45444, 139948,
    78710, 108192, 48205, 281354, 8753, 96105, 920, 7741, 582, 54168, 19768, 210997, 126835,
    69612, 27354, 142375, 27740, 180390, 144120, 154500, 48322, 71139, 176147, 1338, 43722,
    118329, 54617, 113611, 203719, 8818, 43128, 69195, 42838, 211898, 203772, 85747, 134787,
    43157, 194370, 1111, 8112, 24384, 100934, 47961, 54583, 246107, 54542, 206017, 180356, 257387,
    47800, 74162, 1070, 8969, 79184, 31353, 100820, 85164, 74902, 252521, 88513, 24270, 182466,
    113866, 145137, 989, 41585, 70892, 133212, 54828, 73562, 100694, 88927, 161272, 19893, 19910,
    10134, 214329, 151085, 144973, 108563, 122447, 273431, 118557, 49709, 102340, 161850, 58213,
    101819, 133025, 142442, 94987, 21205, 111319, 113198, 8232, 200081, 210886, 200436, 88452,
    41462, 114758, 10653, 260959, 2115, 36654, 55184, 3083, 113357, 36681, 101449, 129109, 246618,
    235647, 101402, 36981, 37658, 151920, 200711, 87641, 160656, 183370, 25289, 169819, 34541,
    203829, 204331, 210656, 3336, 66687, 169686, 66733, 114790, 74540, 237993, 144343, 194071,
    136097, 133274, 10453, 209942, 207032, 121066, 102948, 240822, 21169, 89025, 1598, 205357,
    168556, 220357, 231016, 169509, 192669, 194225, 36627, 156622, 210927, 209857, 206576, 19958,
    161768, 182334, 49956, 69774, 36993, 55753, 55795, 181323, 145608, 239854, 25267, 88171,
    12098, 50674, 50727, 12949, 128150, 111380, 145786, 86094, 96776, 250150, 197651, 89371,
    13037, 188655, 127788, 2621, 216206, 4094, 72548, 126005, 133711, 37818, 136496, 49673, 41507,
    131697, 198775, 106972, 58744, 65321, 209954, 25532, 111452, 187727, 121579, 80213, 192852,
    150520, 28897, 93178, 268215, 226690, 38373, 123015, 164926, 97421, 266170, 90924, 281370,
    157432, 141003, 269450, 143066, 215819, 94524, 160961, 281383, 97632, 270299, 281404, 157790,
    178109, 204319, 22636, 115630, 248232, 30697, 173020, 213042, 198365, 224290, 270345, 257630,
    250020, 143223, 116255, 265195, 175250, 103666, 276841, 75856, 103803, 281413, 208367, 61396,
    280378, 143422, 275278, 281439, 208447, 147290, 191798, 61472, 61490, 239182, 251053, 253175,
    164054, 245193, 214651, 186276, 205687, 61875, 281445, 144680, 250686, 239287, 126454, 16504,
    230459, 158886, 257324, 243792, 84488, 163083, 163094, 281457, 62871, 205325, 165884, 254626,
    182245, 32652, 250968, 256134, 171393, 42335, 259635]
private theorem eq37 : m36 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [76144, 32765, 47224, 18324, 53765, 24029, 88767, 23934, 18587, 53925, 163727, 108141, 76219,
    68769, 7531, 41254, 18495, 31381, 111914, 70710, 35425, 85174, 100912, 32851, 183836, 49726,
    231593, 181288, 48151, 44096, 96157, 89010, 25115, 73661, 106413, 125887, 211436, 3472,
    129388, 80532, 11517, 200977, 140829, 80686, 172461, 216520]
private theorem eq38 : m37 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [32765, 53765, 23934, 47260, 192576, 193275, 74834, 31387, 93777, 53925, 163727, 76219, 71782,
    106005, 96076, 35425, 48151, 69092, 30382, 135015, 215718, 188234, 113685, 79172, 31481,
    140159, 56217, 74478, 26341, 48162, 107709, 100812, 128682, 192611, 226629, 42474, 80532,
    231593, 41615, 181288, 34405, 44096, 1035, 88377, 19718, 96157, 27610, 43933, 183308, 73661,
    206702, 118442, 106413, 85876, 125909, 44405, 266144, 56934, 44518, 102284, 3486, 129432,
    192841, 11517, 34374, 127306, 80686, 58553, 240890, 137121, 151245, 281478, 129841, 162811,
    193065, 196836, 165366, 281498, 276224, 87982, 172461, 216520, 188101, 91963, 244306, 182284,
    166078]
private theorem eq39 : m37 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [214875, 70604, 47260, 23934, 78337, 68769, 18746, 74834, 193275, 100509, 18688, 63896, 105833,
    181409, 183807, 163727, 73576, 223116, 139773, 47460, 181288, 48151, 69092, 225904, 43606,
    41615, 32851, 151610, 30382, 27653, 64485, 79172, 74478, 8737, 190259, 183836, 113685, 255494,
    188706, 261017, 206425, 192611, 57675, 144423, 135716, 184283, 131926, 106436, 125909, 89448,
    11373, 66808, 231486, 24538, 107709, 88377, 47972, 24590, 206332, 54756, 55094, 73661, 109167,
    206702, 118442, 65589, 48805, 28003, 125887, 194285, 44405, 266144, 56934, 44518, 3486, 49660,
    145715, 122334, 90127, 212242, 188841, 11517, 22159, 115006, 225560, 191225, 137121, 144567,
    268293, 130093, 146789, 155977, 276670, 202450, 194737, 52223, 162811, 131046, 220119, 192311,
    62906, 221778, 182788, 172461, 245659]
private theorem eq40 : m37 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [76144, 47224, 214875, 7335, 70604, 111619, 192576, 18746, 68769, 193275, 119108, 139980,
    163727, 41254, 18495, 113592, 71824, 19478, 18411, 53809, 31381, 71682, 220034, 32936, 176431,
    41615, 21217, 32851, 183836, 54756, 206425, 19495, 55094, 55269, 106436, 88026, 88377, 43911,
    24590, 96157, 89010, 131460, 187474, 210898, 55380, 200380, 177260, 212338, 188293, 48805,
    258980, 28185, 125909, 125887, 12199, 89448, 3486, 145715, 34374, 140829, 57414, 80686,
    162460, 281519, 81995, 116475, 221778, 150988, 216520]
private theorem eq41 : m37 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [43506, 23856, 203616, 47260, 23934, 42358, 78319, 193275, 24519, 43187, 181409, 119, 43903,
    85786, 182295, 47391, 53858, 74834, 134854, 31160, 36025, 18688, 96076, 47460, 33194, 43606,
    88026, 139773, 181288, 45444, 920, 163727, 1111, 281354, 166084, 8753, 31353, 166289, 206017,
    27740, 79172, 200342, 190259, 142375, 168501, 64485, 25011, 71139, 8969, 100812, 27610,
    150396, 582, 100820, 113611, 134787, 192611, 107709, 8112, 24384, 100694, 261017, 252521,
    8818, 194370, 7618, 100868, 24538, 1294, 8737, 47972, 24590, 257385, 24262, 2194, 100912,
    113723, 121544, 255494, 218330, 142807, 214329, 11989, 19524, 88377, 45542, 149362, 101076,
    36654, 135716, 129109, 144973, 106661, 79428, 176828, 113383, 135868, 74478, 42474, 145137,
    150487, 111380, 3507, 136496, 200861, 58263, 80686, 231593, 211898, 88927, 131646, 135405,
    114758, 10653, 57675, 183971, 71885, 144423, 118525, 19958, 182334, 235647, 114214, 194212,
    36993, 140644, 21519, 79321, 113866, 65723, 204323, 189955, 145786, 3976, 66683, 44500,
    266144, 56934, 233331, 44518, 168385, 90010, 95187, 149501, 114790, 74540, 142661, 144343,
    37863, 66808, 112332, 90127, 188841, 106972, 119413, 11517, 65321, 207032, 156898, 142442,
    34405, 65109, 84677, 209857, 113813, 206702, 140593, 246622, 3239, 172072, 188765, 92596,
    49272, 75126, 239854, 152225, 86209, 98935, 12098, 258680, 92736, 84042, 11095, 203829,
    167984, 89371, 2621, 216206, 49660, 122185, 11325, 20908, 21900, 58744, 145756, 273626,
    145455, 31765, 25522, 206847, 111452, 86537, 96045, 42710, 233234, 25639, 25673, 248099,
    281530, 226690, 38373, 164926, 281370, 137125, 141003, 137252, 160961, 218523, 281478, 257489,
    181141, 5053, 178109, 204319, 22636, 115630, 97891, 130093, 281546, 278047, 51073, 60482,
    185499, 268173, 280486, 143223, 249924, 227571, 130649, 61383, 61396, 280378, 208447, 219702,
    130837, 112582, 202450, 126327, 147642, 61737, 162795, 162811, 193065, 16178, 281445, 147858,
    265050, 236418, 196893, 243792, 163083, 278545, 281457, 255644, 221778, 254626, 281553,
    172461, 182245, 117757, 250880, 281577, 23597, 280710, 280606, 264945, 159699, 248927, 144067,
    92392, 187454, 203602]
private theorem eq42 : m36 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [32765, 53765, 27155, 32782, 142, 160548, 7470, 33511, 73576, 78710, 78686, 69092, 108193,
    43128, 139948, 214268, 246107, 54621, 76219, 19772, 71782, 106005, 144120, 42838, 27354,
    215718, 113685, 43157, 31481, 126835, 154500, 48151, 54828, 73562, 1035, 188560, 56217, 69195,
    41585, 1070, 48322, 100934, 47961, 113198, 88513, 41462, 205357, 169509, 101402, 85876,
    155465, 184290, 66733, 206890, 3486, 49709, 80532, 102340, 21848, 161850, 136097, 184340,
    133025, 989, 69612, 21192, 26341, 199820, 203772, 54583, 19718, 79184, 203719, 89025, 254381,
    260959, 73661, 19893, 161768, 49956, 69774, 122226, 200711, 25289, 210656, 3336, 209927,
    13037, 89437, 2662, 133711, 237993, 58213, 12524, 70046, 209954, 43270, 240890, 268215,
    272649, 94524, 185289, 226346, 164054, 68049, 132517, 230459, 84488, 276224, 179472, 62871,
    216520, 244306, 143967, 171393, 166078, 18254]
private theorem eq43 : m42 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [33851, 76144, 210822, 71497, 53765, 53834, 134954, 107645, 160548, 78337, 384, 35959, 85612,
    53979, 154561, 69563, 127021, 24182, 54904, 206418, 144120, 8879, 24983, 225904, 194772,
    189355, 113175, 7645, 1070, 28304, 188560, 31481, 188552, 106005, 108193, 73576, 24134, 64012,
    34141, 47961, 19718, 35570, 100606, 66326, 49793, 48444, 155515, 85876, 3613, 225384, 108075,
    989, 42838, 28056, 222869, 182454, 200711, 161368, 57801, 89281, 194285, 50223, 251107,
    206890, 89437, 102340, 121025, 172140, 94432, 126904, 248934, 58213, 160011, 177334, 133025,
    95331, 46170, 99228, 107031, 44330, 57624, 133455, 50934, 279942, 132286, 169256, 171877,
    185681, 191625, 257641, 60893, 243622, 116236, 241430, 82037, 221687, 84488, 62838, 179472,
    225764, 144803, 143967, 171393, 166078, 18254]
private theorem eq44 : m42 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [33851, 70604, 53765, 210830, 68769, 35406, 181050, 142, 107645, 181424, 384, 78710, 105833,
    85612, 28304, 176453, 190423, 7645, 69563, 53979, 127021, 139979, 118329, 225904, 108193,
    41585, 24983, 34141, 112156, 92506, 188706, 73576, 368, 35570, 188560, 182502, 194768, 126855,
    205379, 189355, 66326, 3613, 74716, 69195, 199820, 134483, 48444, 85878, 50223, 190792,
    177159, 11373, 225384, 57624, 108075, 48322, 24655, 211874, 209828, 222869, 182454, 21306,
    155515, 151893, 76875, 3251, 87450, 161368, 199950, 96254, 131937, 89281, 194285, 77379,
    89437, 12385, 121025, 26847, 126904, 248934, 21953, 57321, 177334, 57412, 22159, 95331, 99228,
    236077, 158073, 5814, 141277, 82037, 277038, 277077, 280518, 134735, 143554, 230463, 84488,
    192311, 280157, 23479, 182268, 279773, 73494, 166078, 18254, 253764]
private theorem eq45 : m42 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [70604, 27155, 210822, 32782, 214875, 68769, 181424, 18746, 160548, 78337, 76754, 43073, 100509,
    105833, 78710, 176453, 47434, 7645, 69563, 54617, 73576, 42838, 73562, 214268, 74706, 43128,
    41585, 48151, 176147, 43722, 225904, 11373, 126835, 69612, 203772, 47961, 35570, 246107,
    118329, 188706, 27653, 203719, 109167, 65589, 27978, 3613, 194071, 126904, 69195, 48322,
    100934, 151610, 43157, 74902, 211874, 209828, 160656, 118557, 194285, 84859, 25350, 189285,
    102340, 33102, 218336, 58213, 10453, 133025, 21205, 33534, 54583, 206332, 54756, 85164, 55094,
    1598, 260959, 19893, 36627, 21306, 36681, 101449, 135505, 161768, 37658, 200711, 55753, 87450,
    161368, 25289, 29899, 50674, 89951, 250150, 49709, 109746, 212242, 133274, 93069, 187727,
    57412, 121579, 22159, 150520, 240822, 57624, 177477, 115006, 268215, 225560, 191225, 123015,
    94520, 185289, 132247, 146789, 126913, 249052, 61472, 104003, 281598, 253175, 277079, 186276,
    132523, 265455, 84488, 163094, 192311, 245659]
private theorem eq46 : m42 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [181192, 43506, 23856, 70604, 47260, 7308, 210830, 23885, 68769, 181050, 78319, 27240, 105833,
    193273, 181424, 29668, 24519, 88745, 18744, 7645, 7571, 18692, 53858, 100509, 47488, 43673,
    78710, 47460, 47383, 88026, 74716, 139773, 76754, 214243, 69563, 73576, 118429, 27354, 163727,
    84609, 28304, 150396, 225904, 181514, 69195, 118329, 8818, 100868, 8737, 132764, 7903, 113611,
    134483, 45782, 100934, 92506, 166289, 176338, 188706, 168501, 64485, 211874, 78902, 77092,
    47972, 132770, 27653, 74902, 209828, 19478, 24270, 41585, 34405, 24384, 88377, 140097, 35570,
    151610, 192611, 206603, 64084, 24538, 48322, 45690, 33534, 131646, 255494, 69149, 98900, 2194,
    195222, 184067, 161768, 79500, 50223, 233331, 209844, 84859, 3459, 122185, 177159, 3613,
    33102, 114837, 58263, 902, 21205, 26552, 121544, 54756, 160023, 114580, 57675, 156618, 151893,
    135505, 212571, 3247, 140644, 165441, 96254, 21593, 258680, 66526, 211435, 11095, 29899,
    11178, 195001, 189955, 127609, 156946, 50315, 168385, 149501, 210620, 215188, 109746, 66808,
    45886, 55094, 181559, 149273, 144423, 36627, 55488, 26736, 21306, 101449, 76875, 134444,
    206702, 49021, 129109, 108563, 255666, 49178, 113219, 9832, 87450, 161368, 219048, 131937,
    28003, 94379, 89281, 194285, 108317, 203829, 50674, 89951, 50727, 154668, 131988, 50323,
    90002, 122675, 174991, 25350, 161722, 11325, 129414, 49709, 172002, 41507, 26847, 21900,
    188841, 95294, 145756, 21953, 57321, 177334, 145455, 11517, 80169, 11605, 58866, 233809,
    134041, 170121, 115006, 225560, 261126, 162209, 97238, 173614, 276463, 252282, 254562, 141003,
    137182, 150550, 281478, 166841, 275539, 130093, 240353, 266877, 281546, 237299, 51073, 152891,
    263369, 252624, 196491, 149972, 236315, 275159, 249924, 173921, 130641, 210757, 104003,
    281598, 277038, 155230, 277077, 126327, 280518, 281610, 205687, 162811, 6301, 165192, 281445,
    229623, 150854, 134735, 193503, 52572, 256807, 237801, 265455, 40096, 16504, 108015, 230463,
    148356, 84488, 222310, 281626, 63023, 76056, 105420, 245659, 117920]
private theorem eq47 : m36 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [203616, 43903, 76483, 24100, 120494, 68914, 182295, 18836, 74834, 43187, 33194, 42358, 134854,
    8112, 47434, 54542, 181288, 920, 73562, 203719, 36309, 119, 85786, 45444, 19688, 31353,
    183836, 134787, 257387, 27740, 125909, 194071, 100912, 8969, 223116, 113723, 100820, 206017,
    252521, 34441, 214329, 160656, 118557, 111355, 80425, 106972, 101819, 43073, 69586, 47961,
    54583, 126855, 255823, 19788, 10653, 36654, 133120, 36681, 246622, 182334, 36993, 200711,
    113866, 145137, 156422, 150487, 25289, 129020, 92969, 266144, 89371, 44518, 216206, 189285,
    136496, 144343, 133274, 58744, 65321, 157486, 276553, 280486, 276670, 250020, 264393, 253175,
    202450, 194737, 31067, 238368, 132523, 85095, 195328, 203223, 254626, 250968]
private theorem eq48 : m47 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [63834, 203616, 107645, 132550, 24100, 95976, 85612, 45673, 43187, 74834, 204268, 42358, 182402,
    139979, 74411, 8112, 64343, 127021, 200239, 45444, 108193, 190259, 24671, 119, 85786, 1036,
    8969, 199816, 31353, 111636, 100820, 27740, 214329, 368, 83741, 34027, 112156, 64830, 252521,
    190792, 12432, 24983, 24655, 100812, 41374, 126855, 156663, 222869, 36654, 155515, 140593,
    246622, 3251, 182334, 235647, 36993, 188765, 46056, 25267, 150487, 95018, 129020, 88182,
    266144, 44518, 12385, 144343, 109773, 106972, 212506, 212935, 146292, 123255, 276555, 278047,
    158073, 217451, 202450, 213533, 143554, 259973, 254626, 179703]
private theorem eq49 : m47 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 24 m49 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [63834, 203616, 107645, 132550, 24100, 47309, 95976, 95966, 68914, 45673, 200239, 42354, 204268,
    176263, 53999, 24671, 19211, 19688, 127021, 182402, 108193, 54542, 36309, 1014, 8969, 199816,
    31353, 134985, 368, 34027, 1036, 112156, 223106, 197452, 111636, 151467, 64830, 204394, 19788,
    44349, 140488, 215107, 122623, 111355, 80425, 12432, 101819, 83741, 69586, 24983, 24655,
    41374, 126855, 209804, 255823, 135367, 142463, 77288, 222869, 133120, 45952, 161528, 140593,
    246622, 34470, 142546, 3251, 264272, 69425, 150487, 95018, 129020, 96292, 129153, 11108,
    266144, 200638, 96480, 12385, 140305, 109773, 212506, 276580, 90934, 212935, 248182, 146292,
    123255, 276555, 30697, 158073, 217451, 202450, 194737, 275730, 213533, 238368, 193075, 259973,
    247183, 276795, 179703]
private theorem eq50 : m47 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [63807, 63852, 95976, 47309, 204268, 18836, 42358, 68914, 200239, 47009, 24671, 24100, 45673,
    76483, 182402, 120494, 54542, 36309, 134854, 119, 8969, 54583, 64830, 27740, 125909, 80425,
    69586, 94857, 79223, 223116, 113723, 204394, 34445, 214329, 215107, 160656, 111355, 101819,
    43187, 34027, 19688, 112156, 257387, 126855, 209804, 255823, 19788, 140488, 9451, 133120,
    151085, 246622, 101227, 182334, 235647, 36993, 264272, 9816, 88997, 69425, 95018, 25289,
    56332, 129020, 88190, 96292, 89371, 194071, 133274, 106972, 276580, 30066, 168261, 276553,
    30697, 217451, 253175, 194737, 203223, 179701]
private theorem eq51 : m47 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [181192, 27155, 43506, 23856, 70604, 68769, 42358, 78319, 119, 134854, 27240, 193275, 120494,
    105833, 181424, 176219, 29668, 18746, 47434, 213, 43073, 43662, 63896, 100509, 68924, 43187,
    70679, 76483, 74706, 70671, 18836, 47488, 18688, 53858, 47391, 69563, 73576, 76754, 88026,
    54583, 163727, 45445, 48205, 225904, 41254, 126835, 7903, 43722, 183836, 180390, 27354,
    100934, 88927, 8969, 134470, 118329, 166289, 180356, 27740, 45778, 19688, 71139, 32936,
    151610, 113611, 54542, 168501, 64485, 96105, 78710, 48322, 73562, 33534, 47961, 1338, 223116,
    21217, 134787, 206017, 188706, 257387, 203719, 88513, 36309, 69195, 41585, 100868, 94857, 920,
    176147, 79223, 203772, 88377, 24590, 96157, 27653, 255823, 69612, 8737, 27828, 1401, 113198,
    74902, 192611, 19893, 57675, 55269, 214329, 151085, 65589, 235647, 27978, 151920, 113866,
    74478, 125909, 200774, 66687, 3459, 3613, 101819, 69586, 24538, 21205, 113723, 54756, 252521,
    55380, 34441, 55488, 9451, 135716, 109167, 3083, 36681, 210913, 206702, 135505, 161768,
    108563, 131926, 175374, 140644, 200711, 160656, 9816, 48805, 145137, 106436, 25267, 258980,
    28003, 111355, 21593, 169819, 29899, 3345, 89448, 189285, 149501, 210620, 11373, 188841,
    10453, 209942, 172169, 902, 211898, 107709, 206332, 79106, 24270, 19788, 151057, 55094, 1598,
    10653, 149273, 2115, 121966, 21306, 246618, 3247, 204609, 49956, 215656, 36993, 55753, 55795,
    87450, 181323, 25289, 129020, 88190, 96284, 108317, 50674, 89951, 50727, 28629, 50315, 209844,
    89371, 2621, 182536, 84859, 126005, 145715, 129414, 49709, 109746, 194071, 66808, 212242,
    131697, 133274, 106972, 58744, 145756, 187727, 57414, 121579, 256422, 115006, 225560, 84164,
    30066, 168261, 162209, 166732, 123015, 220693, 252280, 90924, 157432, 269450, 218527, 262350,
    162460, 276553, 102962, 30697, 134280, 60521, 268620, 155977, 276670, 143223, 116255, 249924,
    276841, 61472, 208467, 239182, 253175, 194737, 214651, 205687, 31067, 186380, 238368, 150854,
    217658, 193503, 179113, 256807, 16504, 108015, 230459, 148302, 84488, 251887, 192311, 62906,
    281633, 203223, 182788, 254626, 182245, 250968, 105420, 245659, 95771, 182268, 270910, 256134,
    117920]
private theorem eq52 : m36 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [76144, 203617, 85488, 111619, 32782, 164, 181482, 47009, 31381, 43903, 160548, 71824, 42838,
    32851, 71696, 35911, 214243, 36025, 79184, 250170, 220034, 89010, 142375, 187474, 54168,
    36654, 118557, 65321, 207032, 85786, 27316, 41615, 31353, 113592, 260959, 168556, 231016,
    169509, 71954, 19910, 55184, 151893, 209857, 149437, 95018, 203829, 216206, 136496, 121030,
    58728, 58213, 94520, 281648, 182159]
private theorem eq53 : m52 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [7308, 47252, 210822, 32782, 33511, 7571, 43903, 36025, 32851, 28304, 160548, 139773, 42838,
    24384, 23885, 214243, 33194, 8818, 154500, 209828, 85786, 8112, 118429, 47972, 187474, 47742,
    206603, 177159, 100912, 35570, 31353, 150396, 100820, 134483, 19478, 260959, 36654, 195222,
    118557, 127609, 114837, 41615, 144423, 19910, 151893, 209857, 129109, 212571, 182334, 96254,
    194285, 203829, 233331, 50323, 216206, 136496, 122334, 41507, 20908, 45886, 11517, 65321,
    268215, 242460, 281478, 51025, 277077, 281445, 239287, 265455, 205139]
private theorem eq54 : m52 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [63807, 7308, 47252, 210830, 63852, 85488, 95976, 7571, 23885, 164, 47009, 7645, 24671, 209828,
    8818, 27252, 28304, 47972, 187474, 204394, 184067, 214243, 33188, 45690, 89010, 35570, 150396,
    134483, 151893, 206603, 149437, 160038, 96292, 34027, 24384, 140097, 144911, 140488, 144423,
    129109, 101227, 161368, 96254, 95018, 12087, 194285, 11095, 203829, 127609, 233331, 80425,
    193676, 50323, 121030, 41507, 45886, 51025, 149972, 116299, 217451, 277038, 277077, 265455]
private theorem eq55 : m52 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [7269]
private theorem eq56 : m52 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-2,1) (1,0,1) R03.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done3 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-4,-1) (1,0,1) R03.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-4,-3) (1,0,1) R03.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done6 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-8,-5) (1,0,1) R03.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-8,-7) (1,0,1) R03.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-8,-7) (1,0,1) R03.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-8,-5) (1,0,1) R03.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done5 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-4,-3) (1,0,1) R03.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-8,-1) (1,0,1) R03.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-8,-3) (1,0,1) R03.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-8,-3) (1,0,1) R03.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-8,-1) (1,0,1) R03.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done10 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-4,-1) (1,0,1) R03.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-8,-1) (1,0,1) R03.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-8,-3) (1,0,1) R03.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-8,-3) (1,0,1) R03.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-8,-1) (1,0,1) R03.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-4,-1) (1,0,1) R03.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-8,-5) (1,0,1) R03.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-8,-7) (1,0,1) R03.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-8,-7) (1,0,1) R03.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-8,-5) (1,0,1) R03.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-4,-3) (1,0,1) R03.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-8,-5) (1,0,1) R03.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-8,-7) (1,0,1) R03.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-8,-7) (1,0,1) R03.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-8,-5) (1,0,1) R03.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-4,-3) (1,0,1) R03.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-8,-1) (1,0,1) R03.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-8,-3) (1,0,1) R03.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-8,-3) (1,0,1) R03.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-8,-1) (1,0,1) R03.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-4,-1) (1,0,1) R03.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-8,7) (1,0,1) R03.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-8,5) (1,0,1) R03.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-8,5) (1,0,1) R03.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-8,7) (1,0,1) R03.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-4,3) (1,0,1) R03.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-8,3) (1,0,1) R03.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-8,1) (1,0,1) R03.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-8,1) (1,0,1) R03.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-8,3) (1,0,1) R03.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-4,1) (1,0,1) R03.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-8,3) (1,0,1) R03.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-8,1) (1,0,1) R03.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-8,1) (1,0,1) R03.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-8,3) (1,0,1) R03.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-4,1) (1,0,1) R03.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-8,7) (1,0,1) R03.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-8,5) (1,0,1) R03.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-8,5) (1,0,1) R03.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-8,7) (1,0,1) R03.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-4,3) (1,0,1) R03.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 23 dirs19 dirs23 (1,2,4) (0,-1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 19 23 dirs19 dirs23 (1,2,4) (0,-1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo5.R03.NegY
