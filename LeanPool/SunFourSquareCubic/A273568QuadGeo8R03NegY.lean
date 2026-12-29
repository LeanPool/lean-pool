/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R03Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R03.NegY
/-- Packed bitset 0 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask0 : Nat := sunMask% [
  "f333ff7333ffffffff3b337333333ff3f33fbf33b3333fb3333f3333733f3fff3373b333f33f37bbbbfb73",
  "f33f7f7f7ffbbfbff77333ffffff33b7333b3ff33f3ff33bf3333f333bff77775f5555ffffff5f55d55f55",
  "5fffffffdff5d57f777f5f5555dfdddf5fff555ff555ff7777dffddd5ff555ff5f5fff57f5ff7777ffffff",
  "7ff555fff5f55f5f557fd5555f5f55ff11f51f13f1ffffff1f1ff19f9fff3ff3f39f11f11f11f11f11f9ff",
  "ffff1ffff11ffff1ff37f39fb9ff5f33fd5f5fff1f11f9ff77f7ffffff1f95f11f15f17ffff15fd5f51f11",
  "fff5ff5fd5f5f5ffffff5df55555f55ff7f77fd5f5d5ddfdfdddfddd5ff55f55ff5557f5d7f7f777ddfddf",
  "55f5555fff5fd5f7f5g12/75f555ffffff5fff555ff55577f777f3f1159f1311ffffff99119195191fffff",
  "ff911f95b11113b11111g12/d19f15fb373399b999f3ff37ff5f5f911111fbbffbbffbbb91fd1f9117ffff",
  "ffff9fd111919191ff5f15935111fffffff9511355555f33f33f9151b11f5111f155111f511fffffff11f1",
  "11f3773399f99dd9fb9d5f5f5f155111f3f33bbbfbbbf1d511f15df9ffdf1159d511117113f911151f1111",
  "ffffff59151111311f73f333ffffff131f1d19115155555fd9ff9d119191ffffff99f9995153157f5fdf11",
  "1111f33333bbfbbb9195111115f11f1f11fffffff33333f33337333733ffffffbb3373b333fff3f3f3bf33",
  "b33ff33f3f333337733f33ff3f33bf3ff33f7bbbbfbb7777777fff7f33f333f33333bbfbbb33bf333737f3",
  "3f3f333bf333333333g289/5757d111111ffffff19151f91111f37f73395119f3111513373333b733f11ff",
  "11119131fffffffbb999f311157f5f5f131519f77f77fbffbb1395511d95ff1f9f157bf3b7333bf3f99ffd",
  "55f555ffffff19191119111ff7f333931191511f1111111115711f55ffd5119131g13/9999f5f5f5f11111",
  "1f373f3bbfbbbfbb7331955f1ff9f313bf33b111111f75f5dg12/5fff5d575f5fffffffdfdfdd575f5d57d",
  "fdd575f5f57ff5df7df5dg10/ddffdfdd7f5f5fd75f5df77fffffffff57df5d575ffd5f5f7d5fdf5d5f5f5",
  "df15135f37ff3g13/1551ff3f333f555d5f55f11f15311f1511ff9ff19f1d131f37733f9fb99ff513dff5f",
  "5ff15111f37333fbfbfbf1f511f15ff1ff5f11f9f111f3ff33ffffff9f1ff1ffffff991ff1911fffffffff",
  "911ff1ffffff911ff1915ffff1ffff919ff1fb3ff3fffffff31ff5df7ffff99ff9fbfffbbbfffbdffff191",
  "1ff1fffff199dff1911ff5ffdddg19/df555f77f77fd755dfdfdddfdfdddfff555f57ffff57f55fff7f7fd",
  "ffdff57555fff5fdf5755dff77f7fffffff77d55fd755ff5f5f5f5fd55ffffffff5f55dffdfddffffff5d5",
  "55ddddddf77f7ffdfddddf5555d5557df5555ff5dff5d75f55df77f7g13/5f5f5f55555df7ff7fffffff55",
  "d55d555ffddf5f5dfdd55d55555df11f17111d13ffffff5d5d579bf99f33fb33b3ffb31119d3f119133379",
  "1fffffff519b33f3ff3f9fb99b511917dfdfdf111913fbfb37fbfbbb75dd77311df35f1f1319d91311191f",
  "f7f33f17f519ffffff1dff199df99f77f77f95f1b9b5f11f15f15b15f11f1dff1915f11bf7f73bffffffff",
  "f15d5fff5f15f319f7f7ffbffbbff5f51b35f7f99fff191df3199df9f9f1f13fd5113ffffffff931bffd9f",
  "3g13/df1f3fd1113fdf553ff1ff3fd591bff3b73fddffffd111ffffffffd1113ff3333ffffbffd1957fd11",
  "5ffdfdf7fd9d9bfd1113fff53151f5311ffffff1f5311ffd33fffffffff5ff51f53111f73153f733f1fff1",
  "15fd315ff77f39ffb99ffffff5f5f5g13/bffbbb3ff7f71f57f39fff9d1fd7115fd319ff11ddff11d9ffff",
  "ffff119bff119ffff7bbg14/319fff55dfffff99ff9199ff37fbffffb9ff119dff5fdfff1199ff33bffffb",
  "bbffff99fff5fbff5f99fff3bbfffffff55d57g12/dddfdf555d5f77ff77d55df7fdddff555f57555dffd5",
  "ff57f5df57f77f77ddffdfffffff5f5g10/77f77ffffff55dd575d5df75f5fd75ffd5f555d57g145/191f5",
  "5111f5ffffff5b11f15555ffffffffd135f1711ff155f5f55351ff5dfff751f1f1f337f3dfb9f95111fd7f",
  "5fff5991f9g12/5195f15115f15f9ff3f9d1f1d999f9ff1115111111ffffff19f71111151f3ff33b931d95",
  "1f31991111111151ff11fff95ddd5dfbbffb99b99b5199157f7f7ff11151f33333ffffff119d111115f19f",
  "1f1319d111b377b3f11155f19151g13/1f15ffffffff911d1f11151f33373f1715fffff51f5d555f33777f",
  "9b9g10/5ffff1f15ff7777ffffffff3bf73f315ffff9fd9f9d15ff15351g145/51915911953ffffff99999",
  "9f11f1fb3fb339119d3b1991195191f99595fbfff119ff911ff3f33b9b99bffffffdf5f5ffffffff33b73b",
  "ffbbbb19d11911df19f9f9999d911911f11ff9d9df55555ffffff3f373315151f37f7f79515b1151551555",
  "557ffffff15ff1115df11f73f379dbd99ddfd9d7f5f5f15151ff77777bfffbb1595115555f1ff1f915ff55",
  "115151f"]

/-- Packed bitset 1 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask1 : Nat := sunMask% [
  "f333ff33333fffffff3b333333333ff3f33fbf33b3333f33333f3333733f3fff3333b333f33733bbbbbb73",
  "f3377f7f7fbbbfbff33333ffffff33b7333337f33f3ff33bf3333f3333ff77775f5555ffffff5f55555f55",
  "5fffffffdff5d57f77775f5555dfdddf5fff555fd555ff7777dffddd5ff555ff5f5fff55f5ff7777ffffff",
  "5ff555fff5f55f5f555fd5555f5f55ff11f51f11f1ffffff1f1ff19f9fff3ff3f39f11f11f11f11f11f1ff",
  "ffff1ffff11ffff1ff37f39fb9ff5f11f55f5fff1f11f1ff77f7ffffff1f95f11f15f11ffff15fd5f51f11",
  "fff5ff5f55f5f5ffffff5df55555f55f77f777d5f5d5ddfdfdddfddd5ff55f55ff5555f555f7f777ddfddf",
  "55f5555fff5f55f5f5g12/55f555ffffff5fff555df55577f777f1f1159f1111ffffff99111191111fffff",
  "ff911f91911111911111g12/919f11f3373399b999f3ff37df5f5f911111fbbffbbbfbbb91f51f9115ffff",
  "ffff9fd111911111ff5f15115111fffffff9511155555f33f33f9151911f5111f151111f511fffffff11d1",
  "11f3773399f999d9f99d5f5f5f115111f37333bbfbbbf1d511f155f1ff5f1119d111115111f111151f1111",
  "ffffff19111111111f33f333ffffff111f1111111155555f99ff99119111ffffff99b9995111155f5f5f11",
  "1111f33333bbfbbb1195111115f11f1f11fffffff33333f33337333333ffffff3b33333333fff3f3f3bf33",
  "b33ff33f3f333333733f33ff3f33bf3ff33733bbbfbb7777777f7f7f33f333f33333bbfbbb33b7333337f3",
  "3f3f333bf333333333g289/55555111111ffffff19111f11111f33f33391119f11111133333333733f11ff",
  "11119111fffffff9b999f111155f5f5f111111f77777bbfbbb1195111115ff1f1f113bf3333333f3f99ffd",
  "55f555ffffff19111111111ff3f333911191111f1111111111511f55ff55119111g12/d9999f5f5f5f1111",
  "11f333f3bbfbbbf3b7331115f1ff1f113bf333111111f75f5dg12/5fff5d575f5fffffffdfdfdd575f5d57",
  "5f5d575f5f57ff5df7df5dffffffdfffdddfdfdd5f5f5f575f5df77f7fffffff57df5d575ffd5f5f5d5fdf",
  "5d5f5f5df15115f37ff3g13/1511ff3f333f555d5f15f11f15111f1511ff1ff11f1d111f37733f9f999ff5",
  "115ff5f5ff15111f37333fbfbfbf1f511f15ff1ff5f11f9f111f3ff33ffffff9f1ff1ffffff991ff1911ff",
  "fffffff911ff1ffffff911ff1915ffff1ffff919ff1f33ff3ffffffd11ff5df5ffff99ff9fbfffbbbfffb9",
  "ffff1911ff1fffff199dff1911ff1ffdddg19/57555f77f77fd755dfdfdddfdfdddfff555f57ffff57f55f",
  "f77f7fdffddf57555fff5f5f57555ff77f7fffffff57d55f5755ff5f5f5f5fd55ffffffff5f55ddfdfddff",
  "ffff5d555ddddddf77f7ffdfddddf5555d55555d5555ff55ff5d55d55df7777g13/5f5f5f55555df7777ff",
  "fffff55d55d555ffd5f5f5dfdd55d55555df11f17111913ffffff5d5d5799f99f33fb33b3ffb3111913f11",
  "91311591fffffff119913f3ff3f9fb99b511917dfdfdf111913f3fb33bbfbbb55dd57111df31f1f1319d91",
  "311191ff7f33f15f119ffffff1dff199df99f77f77f95f19915f11f15f11915f11f15ff1915f119f7f73bf",
  "ffffffff11d5fff5f15f119f7f77fbffbbbf5f51915f5f91fff191df1199df9f9f1f13fd1113fffffffd91",
  "13fd11f3g13/df1f3fd1113fdf513fd1ff3fd1913ff3373fddfdffd111ffffffffd1113ff3333ffbfbffd1",
  "953fd115ffdf5f7fd9d9bfd1113fff53151f5311ffffff1f5311ff531fffffffdf57d51f53111f53113f73",
  "3f1fff111fd311ff77f39ffb99ffffff5f5f5g13/bffbbb3ff7f31f57f19fff991fd3111f5311ff119dff1",
  "199ffffffff1199ff119ffff3bbg14/119fff519fffff99ff9199ff37fbffff99ff119dff5fdfff1199ff3",
  "3bbfffbbbffff99fff5f9ff1f99fff3bbfffffff55d57g12/dddfdf555d5f77ff77d55df7ddddff555f575",
  "55dff55ff57f5df57f77f77ddffdfffffff5f5g10/77f77ffffff55dd57555df75f5f575ddd57555d57g14",
  "5/111f55111f1ffffff5911f15555ffffffffd111f1511ff155f5f55151ff55fff551f1f1f337f3dfb9f95",
  "111f55f5fff5111f1g12/5195f15115f15f1ff1f9d1f1d999f9ff1115111111ffffff19f11111111f3ff33",
  "39111911f11111111111151ff11fff155d555fbbffb99b9995111157f7f7ff11111f33333ffffff1195111",
  "115f11f1f1119d111333333f11155f11151g13/1f15ffffffff111d1f11151f33373f1515fffff51f5d555",
  "f33773f9b9dfffffffff5ffff1f15ff7777ffffffff3bf73f115ffff9fd9f9d15ff11151g145/119159119",
  "11ffffff999999f11f1fb3fb3391199191191191191f91591f9fff119ff911ff3f3399b999ffffffdf5f5f",
  "fffffff33b33bffbbb919d11911df19f9f9999d911911f11fd9d9df55555ffffff3f373315151f37f7f395",
  "1591151511555555ffffff15ff11159f11f73f339dbd99ddfd9d5f5f5f15151ff77777bfffbb1595111515",
  "f1ff1f111ff51115151f"]

/-- Packed bitset 2 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask2 : Nat := sunMask% [
  "fffffffbg10/bbbbfbbffbbffbffbfbfffbbffbfbbbbbffbbffbbffffffffbbbbbffffffffbbfbg21/bbbg",
  "12/bbbffbffbffbbbffffbfbbg13/dg11/dg17/dffffffdffffdfffdg11/dfdg29/dg24/dffffdg11/dg15",
  "0/ddfffdg25/dffddfdfffdffffffdffddg20/dffdg18/dg15/dddffffffdfffddffffdg155/dddffffdff",
  "fffffdfdfffffffffbfbfffffffdfffffffdfdff9fffdffffffff9ffd9g12/ddffdfffffffbffbfbg15/df",
  "bf9fdf9fffff9d9fffbfdfffffff9ffdg12/bfdf9ffbbg16/bffdfbbff9dffdfffffffffbf9f9g17/dffff",
  "ffbbf9f9fbbbfbffffffffbdf9fbffffffbff9fffffffbbbfffbbbffbbfffbfffffffbbffbbfbbfffbfbfb",
  "bfbbbbfffbbffffffbg26/bfbbg12/bbfbfbfbffbfffffffffbfbfbffffbbfbfbbfffffffbbbg436/bfffd",
  "dg16/bfbbfffffbg20/9dfdfffffffffbbbg15/dfdffffffffbbfbfffbfbg10/bffffdg10/bbffffbbbbg5",
  "0/dffffdg29/dg35/dfffffdfffffddg161/9ffffbfffffff9fff9g12/b9fff9ffffff99fff99g12/9fffd",
  "g17/dg29/d9bfff9ffffffddffffb9fffdffffdg35/dg10/dfffffddg10/ddfffffffdfffffdffddffffff",
  "fdg26/dffdg18/dfffdg35/dfdfffdddg46/dffffdg31/dfffffdfffdffffff9g20/bbffffbbbffffbbfff",
  "ffffffdfffffbg10/bbbbffffffdffb9bffffdfffffffdff9fbg15/dffbffffbffbfffbffffbbff9ffffff",
  "ff9ffffbffffffbffffbbffbbfffffffbdffbdfdfb9f9ffdfbfff9bg10/bbbg25/dfbf9g15/dbbfdfff9ff",
  "ffddbfffdbg154/9d9ffff9ffffffbfffbbffffbg12/dffff99dffffdg17/dffffffdffff9g36/bffffbbf",
  "ff9dbfffdbfffffdffbdddg20/bg24/dfffffddfffffffffbd99g15/dddfffffffff9dffffbbg11/99fffd",
  "ffffff99fffffbfffffffdffdg38/dffffdfffffddfdfffffffffdffdfffffffddffdg34/ddfddffffffff",
  "dfdfffdffffdg147/9f9fff9fbfdfffffffbb9g15/dbff9ffbffbfdfdfdg13/dfbf9ffffffffbff9fdfdff",
  "fffffff9fbf9g14/bdf9g11/bfbfffbf9b9ffffb9bdfffbf9g10/b9ffbfbffffbbffffffdffbfbdffbdf9f",
  "ffdg13/dffffffffbbg17/df9g14/bdb9fffdfdffbfbbg19/9fff9g25/9bfd9ffbffbffbffbf9fddffffff",
  "ffdfdddg27/ddg15/bffbfbbfffffbfd9ffffdffbfffdg145/dfffdfdg29/dfffbfdfbf9fffdfffdf9g13/",
  "9fffffffffbfbg21/bg15/dfdf9fffff9fffffbfffffdffbdfdg14/bfbbbfbfbg11/b9ffbff9dg22/dg24/",
  "9ffdg20/dffdffffbfbg13/"]

/-- Packed bitset 3 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask3 : Nat := sunMask% [
  "g167/dg17/dg27/dfdg259/dfffdg10/dg20/dg21/dg16/ddg16/dg155/ddg15/dg19/dg16/dg25/ddffdg",
  "43/ddfffffdg25/dfdfffbg16/bffdg21/9fdg17/dg14/bg11/bg11/bg11/bbg632/bg32/dg175/dg12/dg",
  "174/9fff9g13/9fff9g12/bg34/dg29/dg18/b9ffffffffdg53/dg25/dffddg56/dfffdg41/dg48/dffffd",
  "g31/dfffffdg10/bg20/bfffffffbfffffbg27/bfbfffffffffbdbffffdfffffffdff9fbg18/bg11/bffff",
  "fbg11/bg11/bffffbbffbffffffffbdffbfffff9g22/bfbg25/dfbfbg30/bfffdg155/bg13/bfffbbg17/d",
  "ffff9dg23/dg11/9g36/bfffffbfffbfbfffdg10/dddg52/dg10/dddg15/dddfffffffff9dg18/9g10/bg3",
  "02/9fffffbfbfffffffffbbdg15/dbff9ffbffbg21/bf9ffffffffbff9fffdfffffffff9fbf9g14/bff9g2",
  "0/b9g153/bfffbg25/9bfd9ffbffbfffffff9ffdg41/dg27/bffbffffdffbg294/bdfdg20/bg17/bffdg23",
  "/dg24/9ffdg44/"]

/-- Packed bitset 4 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask4 : Nat := sunMask% [
  "g155/dg11/dg33/dg11/dfdg59/dg162/dg47/dffddg23/dg43/dfffdfffffdg162/dg46/dg26/dffdg42/",
  "dfdfffbfdfffffffbffdg14/dfdfffbg16/bffdffffffdffdg11/9fdg17/dg26/bg11/bffdfffffffffbg5",
  "80/bg23/bg27/bffdg10/bg27/bg41/bg124/dg12/dg161/9g16/9g12/bffff9g12/9g16/dg17/dg48/bg4",
  "5/dg16/ddg25/dffddg37/dg64/dg48/dg36/dfffffdg10/9g20/bg29/bg20/dfffdfffffdfffffffdff9g",
  "32/bg17/bg11/bffffbbffbffffffffbfffbffffbbg10/bg13/bg27/bfbg30/bffffbg154/bg13/bfffbbf",
  "fffbg12/dffff9dg23/dffffffdffffdg46/ddg81/dddg15/dddg29/9g10/dg67/dg75/dfdfffdffffdg14",
  "9/bfff9fbfdfffffffbbdg15/dbff9ffbg24/bf9g11/dfffdfffffffff9fbfbg14/bff9g11/bffffffffb9",
  "g153/9g29/9bff9g13/9fddg10/dddg27/dg28/bfd9fffffffbg294/bg17/bffbffbg14/9ffbffdg23/dg2",
  "7/dg28/bg15/"]

/-- Packed bitset 5 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask5 : Nat := sunMask% [
  "g167/dg24/dffffdfffdg13/dg54/dffffdg162/dffffdg35/dffffffdfffdg23/dg36/dffffffdfffddff",
  "ffdg162/dg29/dg16/dg26/dffdg32/bfffffffffdfffffffdg10/dg14/dfdffbg17/bffdfffffddffdg11",
  "/9fdg17/dffffffbff9g16/bg11/bffdfffffffffbg580/bg54/dg10/bg30/bg16/bg75/dffffdg29/dg35",
  "/dfffffdffffffdg161/bg12/bfff9g12/bbfff9g12/bg16/dg17/dg35/dg12/bbg61/ddg11/dg13/dffdd",
  "g96/dfdfffdddg46/dg36/dfffffdg10/9g20/bg50/dfffdfffffdfffffffdff9g20/bg11/bfffffbff9ff",
  "ffffff9g11/bffffbbffbffffffffbdffbffdfbbf9ffdfbffffbg10/bbbg25/dfbfbg19/dfff9ffffddbg1",
  "59/bfbffffbffffffbfffbg18/dffffb9dffffdg17/dffffffdffffdg36/bffffbbfff9dg14/bg48/dffff",
  "fddg10/dfdg15/dddg29/dg10/99g55/dffffdfffffddg14/dffffffffdg41/dffffffffdfdfffdg158/9f",
  "bfdfffffffbbdg15/dbff9ffbffffdfdfdg15/bf9g11/dfffdfffffffff9fbfbg17/dg11/bfbfffff9bbg2",
  "5/dg17/dfffffffffdg19/dg27/dg19/dfffdfdg25/9g29/bbffdg11/bf9fdg11/dddg27/dg16/bffffbbf",
  "ffffbfd9ffffdg297/bg19/bbffbfbg11/b9ffbffdg23/dg27/dg23/dg20/"]

/-- Packed bitset 6 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask6 : Nat := sunMask% [
  "ffffff77g10/7f777777777ffff77fff77f7777ff7777ff7ff777fffffff77f777f7ff77ffffff77f77g14",
  "/777g11/777ffffff7f7fff7g17/5fff7fffffff5fffd5fff77g10/7d57fff7f5ffff5ffffdfffffff7fff",
  "55fff777dffffd5ff755fffffffff7f5fff7g17/7ff5fff5f7fffdf5fff55g145/5ff5fd5fffdg10/7f77f",
  "77ffff77ff5f7d5ddfffdffffff7ff75fffffff77f7f7fffffffdfffff5f7f5fffffff5f7f5g13/5f75dff",
  "ffff5fff5fdfffdf77fff7f7f755ffdffdfffffffd57ffff7f7ffffffff55fd5f77f77f57ff5g13/7ff77g",
  "11/dffffffffdffff55755g13/5ff5ff557g10/df5fffdfddff7f57d7ff7dfffffffd57f777777ffff77ff",
  "d57f5fffffffd7ff7g13/5f755g12/ddffdddfdfffdd57f5f7g11/5d757f7ffffffdf5f5ddf7f577fd7fdf",
  "fdf5f5ffdffffff5d575df77f7g13/575ffdfd7ff575575fffffff75d7f5ffffffddfffdf57755ffdfff57",
  "f755g13/5d75555f7ffdf5f5ffffffff7ff77g433/5f77df5fffdfffffffdf77ff7f77fffff7ffff7fff5f",
  "f75fffffffff77ffffffff5f775g11/df7fff5fffffff7f77ff7g11/7f7f5fdf7ffffff7g12/7fdfffffdg",
  "11/dff5ffff7g21/5fffff5f75ffffffff5ff7g26/5f75ff7g13/77ffdf7ffffff7fffff7g31/77ff7g13/",
  "777fffdffffdf77f7g24/dffffdfffdfffdfdfddf77g10/7df5ddf5ffd5f5fffdfdf5f5f7ffdfffffff77g",
  "17/777ffff77ff557d5ff5f75fffffff7775ffffffff7d775f77f77ffffffff777dfffffff557d5f777fff",
  "ffffff7f7d5f55ff5ff5f5ffdffdff7ff77ffffffff5g10/dfff5f77g10/55ff7fffffff57ff5f55g10/5d",
  "ff5ff7ff7fffffff77ff5fffffffddffdg17/5fffff5fffffffddffff7dff5g26/7f7f7ff77ff77fffdfdf",
  "dfdfffffff775fffffff77ff5g13/77775fffdfff5757fff7g11/7ff7ff777ffff5g16/7f75dffdffdg18/",
  "7ff7ffffdfddf57f5f55ffff7777ffffffff75f75dg20/dfff55575df7g11/5d75d555ffdff5f5fffdf5ff",
  "75f7fffffff5f5fffffffff5f7f57ffffff7fff7ffffff75f5fd7fffff77f7fdfffffff7fdf77ffff7fdff",
  "fff7f7f57dfdfffdfdf57g16/777f7ff75f5f5fffff7f5f5f5ff7f77fd7ff7dffffff5fff7dfffffffff77",
  "ff5f7fdf5ff7f55fffffdf77fffffff77f7g20/dffffff5f77df7f7fffffffff7f77f77f7ffdfffffffff7",
  "g153/77dfdfdffdffffff5f57fffff77fffffffff5ff5ff7f77dffffd7f777fffffff7fd755ff77ffdffff",
  "dffffffdfdg24/7f77ff7f7dfffdf7fff7f5fdf5dg145/5ff77g12/dfdfffffffff7fff7ffffffffddfff5",
  "5fff775dg10/ddfffff7f7fddg10/dfdg10/77g10/5dff75d5ff75f5fff5fff7f575f77g145/dfff5fd7ff",
  "dffffff5f57f57f77fffffffffd7ff57f7ff75dfff5ffdg10/dfffdff77fffffffd5d77ffffffff5df7fdg",
  "13/ddffdffffffffdfffffffffdfdffdfff7f5g17/5fff7fffff7fff75ff5ff7fffff7ff7f557fffffffff",
  "ddffdfffffffdfffff5fff7fffffff557f5g13/7fff7f557f5ff5ffffddffff77ff7fd7f55fddf7g16/7g1",
  "0/57f5ffffffff7ff7fd77fffffffffdd755ff7777fdg12/dffffdffdfff77g12/77ff77ffffdfdfffdfdf",
  "ff5f55g149/ddg11/dg28/ddg22/dg18/dg28/ddffffdffffffdfffffdffffdffffffffdf7dfffffffff77",
  "77ff7g11/7f55fff755ffff7g12/7fdf75ffffffdffffdffffffffdfff5fdf7ffff7g10/d7f55fdff7g12/",
  "5fff7f"]

/-- Packed bitset 7 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask7 : Nat := sunMask% [
  "g167/dg17/dffffffdffffdg17/dg12/dffffdg36/dg16/dg150/dg33/dg17/dg67/dfffdfdfffdg162/dg",
  "25/dfffdg25/dffddg13/dffdffffffffdg52/dg16/dg23/dfffffdg17/dg17/dffffffdg498/dg47/dg53",
  "/dg214/dffffdg29/dg35/ddg11/dg10/dg37/dffddfffffdg71/dg10/dffdffdg30/dg29/dg17/dg17/dg",
  "53/dg58/dg11/dg17/dfffffffdg58/dg29/dfdffffddg21/dg24/dg105/dg19/dfffffffffdfffffffdg5",
  "3/dffffdg31/dffffdg48/dg196/dffffdg29/dffffffdffffdg17/dffffffdffffdg46/dg12/dg187/dff",
  "ffdffffffdg11/dg10/ddg41/dg10/dg162/dfffdg25/dfffdffffffddfffdg13/dfffdg11/dddg10/ddg6",
  "9/dg17/dg29/dg79/dg33/dg25/dffddg58/dfffffdffffffdg299/dg29/dfffffdg23/dg72/"]

/-- Packed bitset 8 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask8 : Nat := sunMask% [
  "ffffff33b3bbffffff3333333333f733377b3b3333f73ffbf33b33bff73f33ff3333333333333373ff3b33",
  "f333g12/733333ffffffbbbfff3333f333bf3333ff733333373ff3331ff539ffffff11f1b111f3f5bbfbfb",
  "33f733f1f33d11f1f191f13f33ff3311ff3111ff3111ff3111f131ffffff1ff1bffdf57dg12/11f1f113ff",
  "31b9fff991f135g144/3f3b335f5d5dffffff9f59515f5f757f7f7f1f5b11ff9bb91ff91fdff91fffffff5",
  "f39159f99f9ff9f9f1ff9f1ffffffff19335f19ffffffffdf3df9ffffff1f9f111f1f513f3ff7g151/1f11",
  "9fffffff7f777f1f315f3f37bf1f711f5f77ff1f113f1ff1fffff33f1f195f9f131fffffff9f111fffffff",
  "ff9bbg13/9fdf3f9f9fff1ff11f1ff71f1f1153f7333111519ffffff11111111131573737f555755f31f39",
  "f11311d5f55f33ff3f1511f1dfd9b9111f11f1f111ffffff1ff13b715111ffffffbb37f3ffffff9f1f5511",
  "bff191913777777755555dffffffd55555dddfdd77777f555755f5577d555555ddf75g13/ddddfd577f55f",
  "57555ffffff5ff577555555fffffffd5ff555f5f5777f77f75ff55555f5bbbfbb3fb19fffffff11195111f",
  "355f333fb111313f99bb93333b391f11f33fff355d5d5111f31511f1111f111ffffff5f55f7511199fffff",
  "f991ff1555df515ff11111f51111135fb3ff3151139ffffff1111b9d11337b33f7b111331ffffff3333339",
  "1f13f3fff331115711f11353f1f313333ffffffff9f99bb511331ffffff9d15f11111f1119f31f11f7111f",
  "135f337fff331fffffffff511fff333fff7f7fff1f7fff113fff111fff1f5fff7fffff1f1fff1f1fff11ff",
  "ff535g11/3fff111fffffffffb17fff191fff11ffff11ffff111ff3f333f3f1119g12/3f1b17ffbbfbff1f",
  "11ff13397f1111fff55f3fffb3g12/3f1f11g12/3fb333ff3373ffffffff15f33f11f1ffffffbf3f733f51",
  "55777777g12/515131515315fbfbfb737bf3f15379515111f3f3ffffffff7159555f513f515f11fdfddfff",
  "ffff5f5133715191ffffffd955f1d95ff1755f5551ff51595115g19/55555f77777f777fff55755f5577df",
  "f5555f5f55ff7fff7f55555f55575f55f55g14/75f7f55555fffffffd55f5f5d5fdf55f55f55f55fdddfd3",
  "ff33313111bfffffff3f11ff31ff5bbbbfb131b11ff3f3b57f5d593f3ff33ff335311151b11ff171f33133",
  "1f1ffffff1f1133571119ffffff9b15f11355f5ffffff131f7113f315333b3f99999g13/111b1f777f7f11",
  "1b1ff11b3f11195f91f91f3fffbf13191f19193f11ff1f11391fffffff1f5b3f51191fffffffbb3fff11f9",
  "ff111f1fffffff51191f733733311519ffffff5135f15f1f153b777bf11f91f3373b55df5fb3f73f33ff33",
  "7777ff191531g18/1f1f3fd99db9ffffff9915f11115f1d55f55111f51f11535ffffff1f111fffffffff5f",
  "5f1ff31f3fb37g15/d55f9ff11f3fff3fffffff1f113f1f1f9fff311fffffff1ff13fff131fffffffbf77f",
  "f3f73ff3f3f3f1f1f5f1f111fb3f33311f119ffffff13f11111f31533f37f99fb9df1f33911f131f1f11f3",
  "3ff3311f1911ff1311fff1511f511ffffff5ff9b355f555ffffff99f5f5ffffff11ff9133ff73g150/3333",
  "33111119ffffff19111311f71533337b555775f11339111911b1f15f33ff3f111111ffffff1f1f15113311",
  "g24/bb3ff33111f1999f99ffffff111915bbbbbb999b99ffffffb9df99999f9dfffffff99b99fbbbbb9999",
  "9999f99fbfffbb9999f9ffffff99ff99f9b999ffffff9f9fbbdd9999ffffff999df9fb9bf9fbffbb999ffd",
  "9f99dd33f7331155ffffffff11551f11571533777b115713f9dfb911f59191f51f33ffb315f511ff5f75f1",
  "5ff1117d11ffffffff55f355f555ffffff9f55f131f5f1115f19115f5911559f77777775555dffffff7555",
  "55775f5577f7ff7557d5f5577d755555f5f5ff77ff777555557555f5fffffff57555ffffff7f557775f575",
  "fffffffd55f5fdddfd755f557f7ff77555553f33f3f131f9ffffff1111ff1113f53333fbf513f1ff33ff11",
  "11f3b3ffff3fffff99b9f91111f1f11ff11131f1ffffff9f9bfb5111f1ffffff9915f1ffffff11fff1ffff",
  "ff1111f7f333f3ff33fffffffff333f3f337f7f3b3fbf333f3f33ffbf333fbf3f3fffbfffbf333f3fb33fb",
  "f33ff3f3f3f3ffffffff33fbff33f3fffffffb37f3f333f3f33ff3f77ff7f777f73b7f33191d9fffffff19",
  "1d1f191f15bbbffb191ff1f9fffb3f3f339bfd3f3bff33191d11199d71191f31193d1fffffff5f1d3ff91d",
  "31ffffffb91df9f91df1999f99ff1f51195df5bbf73g13/193551b9ff9fbbbffb19ff11fd577f19551599f",
  "71f3bffb319f519193531191f113d3511g12/5f151fffffff9915f95df5f59f9f99195f51193515ffffff9",
  "99bffffffff9999ffffffffbbfffbd99bfbf99bfb9bb9fb99ffffbbfffb9999fb999ffbbbbffb99f9fbfff",
  "fff9f99fffbbbfbffffffd99dfb999dfbffffff9b9ffb99b9fffb3bf3fb1139fffffffb1131f99bbffbb37",
  "bf9f339fd577df99fb9fdf13ffbff33fd5f75f9f131fb3f33f93ff1ffffffff99bbf91135fffffff915f5f",
  "911f1f91f31g12/"]

/-- Packed bitset 9 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask9 : Nat := sunMask% [
  "ffffff33333bffffff3333333333f733337b333333f33ffbf33333bff33f33ff3333333333333333ff3333",
  "f333g12/733333ffffffbbbfff3333f3333f3333ff733333373ff3331ff139ffffff11f13111f3f5bbfbfb",
  "33f333f1f33911f1f191f13f33ff3311ff3111ff3111ff3111f131ffffff1ff13ff5f575g12/11f1f111ff",
  "3199fff911f135g144/3f3b335f5d5dffffff1f19115f5f557f7f7f1f1b11ff9bb91ff91f9ff91fffffff1",
  "f19119f99b9ff9f9f1ff9f1ffffffff19335f19ffffffff9f1df1ffffff1f1f111f1f513f3bf7g151/1f11",
  "9fffffff7f777f1f315f3f37bf1f311f5f77ff1f111f1ff1fffff33f1f111f1f131fffffff1f111fffffff",
  "ff9bbg13/9f5f1f9f9fff1ff11f1ff51f1f1153f3333111119ffffff11111111131533337f555755f11f39",
  "f11111d5f55f33ff3f1111f19f99b9111f11f1f111ffffff1ff133511111ffffffbb37f3ffffff1f1f1111",
  "1ff111111577777755555dffffff555555dddfdd77777f555755f5577d555555d5f55g13/ddddfd555f55f",
  "57555ffffff5ff577555555ffffffdd5ff555f5f5777f77f55ff55555f5bbbfbb1f111fffffff11111111f",
  "315f333fb111311f99bb933333391f11f33fff3555555111f31111f1111f111ffffff5f5577511111fffff",
  "f991ff15555f511ff11111f51111115f33f33111139ffffff111131111335333f7b111331ffffff3333339",
  "1f13f3fff331111311f11311f1f313333ffffffff9f99bb511131ffffff9915f11111f1111f31f11f7111f",
  "135f333fff111fffffffff111fff333fff777fff1f3fff113fff111fff1f1fff7fffff1f1fff1f1fff11ff",
  "ff131g11/1fff111fffffffff915fff111fff11ffff11ffff111ff3f333f3f1119g12/3f1315bfbbfbff1f",
  "11ff13393f1111fff55f3fff33g12/3f1f11g12/3f33337f3333ffffffbf15f13f11f1ffffff3f3f733f11",
  "15777777g12/515111515315fbfbfb7373f3f15339515111f3f3ffffffff5151115f513f515f11ddfddfff",
  "ffff5f5133515111ffffffd955f1515ff1555f5551ff51515115g19/55555f77777f777fff55755f5577df",
  "f5555f5f55ff7ff77f55555f55575f55f55g14/55f7f55555fffffffd55f5f555f5f55f55f55f55fdddfd3",
  "ff333131119fffffff3f11ff31ff5bbbbfb131311ff3f3b57f55593f1ff33ff331311111311ff131f11133",
  "1f1ffffff1f1133531111ffffff9b15f11311f1ffffff131f5113f115333b3f99999g13/111b1f777f7f11",
  "1b1ff11b3f11191f91f91f3fff3f11191f11193f11ff1f11391fffffff1f193f51191fffffffbb3fff11f9",
  "ff111f1fffffff11191f333733111519ffffff1115f11f171533377bf11711f3373b555f55b3f73f33ff33",
  "7777f7111531g18/1f1f3fd99d99ffffff9915f11115f1555f55111f51f11515ffffff1f111fffffffff1f",
  "1f1ff31f3f337g15/555f9ff11f3fff3fffffff1f113f1f1f1fff311fffffff1ff13fff111fffffffbf37f",
  "f3f33ff3f3f3f1f1f5f1f111f33f33311f119ffffff11f11111f31533f37f99fb99f1f33911f111f1f11f3",
  "3ff3311f1111ff1311fff1111f111ffffff1ff13355f555ffffff99f5f1ffffff11ff1133ff73g150/3333",
  "33111119ffffff11111111f31533337b555755f1133911111191f11f33ff3f111111ffffff1f1f11113111",
  "g24/bb3ff31111f1999f99ffffff111115bbbbbb999999ffffff999f99999b9dfffffff99b99fbbbbb9999",
  "9999f99fbbffbb9999f9ffffff99ff99f9b999ffffff9f9fbbd99999ffffff999df9f999f9fbffbb999fd9",
  "9f999d33f7331155ffffffff11551f11571533777b115711f9dfb911551191f51f33ff3311f511ff5f31f1",
  "5ff1117511ffffffff55f355f555ffffff9f55f111f5f1115f11115f5111551f77777775555dffffff7555",
  "55755f5577777f755755f5577d755555f5f5ff77ff77755555755575fffffff57555ffffff7f557775f555",
  "fffffffd55f5fdddfd755f557f7ff77555553f33f3f111f9ffffff1111ff1113f53333fbf113f1ff33fb11",
  "11f1b3f3ff3fffff9999f91111f1f11ff11131f1ffffff9f99fb5111f1ffffff9915f1ffffff11fff1ffff",
  "ff1111f5f333f3ff33fffffffff333f3f333f7f333fbf333f3f33ffbf333f3f3f3fff3fff3f333f3f333f3",
  "f33ff3f3f3f3ffffffff33f3ff33f3fffffffb37f3f333f3f33ff3f77ff7f777f73b3f33191d1fffffff19",
  "1d1f191f15bbbffb191ff1f9fff93b3f3399fd1f3bff33191d11191d31191f11193d1fffffff1f1d3ff91d",
  "11ffffff991df1f91df1999f99ff1f51191df53bf73g13/19151199ff9fbbbffb19f711fd577d19151199f",
  "51f3bff3319f511191531191f11193511g12/5f151fffffff9915f15df5f59f9f99191f51191515ffffff9",
  "999ffffffff9999ffffffffbbbbfb999bfbf99bfb9999fb99ffffbbfffb9999fb999ffbbbbffb99f9fbfff",
  "fff9f99fffbbbfbffffff999dfb9999fbffffff999ffb9999fffb33f3f91139fffffff91131f99bbffb337",
  "bf9f331fd577df99fb9f9f13ffbff33fd5f75f9f131fb3f33f93ff1ffffffff99bbf91131fffffff915f1f",
  "911f1f91f31g12/"]

/-- Packed bitset 10 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask10 : Nat := sunMask% [
  "ffffff77bg11/33333f33f737f77f3f7333f73ffff7fff3bff73fffffff37b373f73f37fffffbb7f337g12",
  "/7777f7ffffffffbfff3f3bf3bfbfff37ff733f7f3ffff7775g11/55fff5fff7f7ffffff77f7fff5ff7fd5",
  "f7f5dff77fffffff55ff75f5ff7755fff5d7f775g15/7g15/5f7ff5fff7ffdffffdfff75g148/73dg11/df",
  "ff7f7fff777fff7f1fff93g12/dffb1g10/b77fffffbfffffffffbf7g11/77ffbg20/1fff1f9fff733ffff",
  "7g151/7fffdfffffff7f7f7fff73ff7f37ff3f711ffff7ffbfff3g13/3f395fbf7f1fffffffbf315g11/bg",
  "13/bfff7fbfbfffbff5fffff73ffff1dff77f3931ff9ffffff55f7f5ff3ff7f3f3fffffffff31ffff3f3f3",
  "f5f7ffffffff1f97f1ffdffd515ff1f1f3f5ffffff1ffffb7373f3fffffffbb7f7ffffff9f1fff11bff3bf",
  "bff7f7f77f77g11/7f7f7fffffff7ffff7fff7fffff7f7ffff7fff7g20/77fff7f7f77fffffff7fffff77f",
  "7f7g11/777f7f77fff7fffffff7g150/b7ff7373g10/bbfbg13/73f377ffffff33f3f7g12/37bf77ff37bf",
  "7f3g19/bf7333b7ffffffffbff73f37f7fbbf3ff33f77fffffff3f7fff3g11/7f7fffff3fff7fffff3f7ff",
  "f3fbfff3fbfffbf7fffffffff3f3fff3f7fff7fffff7f7g15/7g11/bg11/bfffff3g12/3fffffdffdg14/3",
  "f37fffffbg17/5ffff5g21/1ff1g16/33g14/9ff7ff1ff1ffffffff3f73ff7f77g18/5f5f757f7f77g14/7",
  "fffdffffdf7g18/dffff75ff5ffffdfffffffdfdfff77fff7ffffffffdff5df5ff57f5f7fd7ff575f7f55g",
  "26/7777f7f7fff55755ff5f7ffff7f7f7f75fffffffffdf55f557fff55ff5g14/7ff7f77ff7fffffffff7f",
  "5f5dffdfd5f5g19/931ffbg14/3ff7bffffbd75fffffffffd7fff59g11/d3fff5g12/b33ff7ffffff9f5ff",
  "3f73g10/bdfffd7fff5ffffffdf5fff9ffff5f7ffffffdg15/7f7fff77ffff555ffff57fffddffffdg11/5",
  "7dffffddffff5ffffdd7fffffffff5f5ffff77g16/5fffffd5fffffffff5f5ffff77777fd5ffdffffff557",
  "7f5ffffff7ff7fff5ffd5ff7f7f55fffff7f7ffffffff77f7fffffffdg18/7f5f7g14/dd7f55557f5fd5f5",
  "fffffffff5f75ffffff1f1g11/7f7fffffff3ffbg20/9ffb9g15/bfff5f1fffff3b1fffffff9fff3fff7g1",
  "8/bff3f3f3f3f3f7f1f1f1ff3f73f9bg10/93fb3fbffbbff3f37ffffffff1fb3f11f3fff1f33fffffff11f",
  "39g29/bf77f7fffffffffdf7ffffffffddffdf77ff7g155/bb1ffff9ffffff1ff3333ff737fff37bffff75",
  "fffb3f1ffff5bff37g19/5fffff9ffb9dg29/7ffffffdfff9fffffffdfff9dg148/775d5fffffffffdfdff",
  "f7f7f777fff7f5d5f77fddfff5dfff5ddg10/ddfffdff5f7ffddg21/7ffff7ffffffffdff5fdfff5fd5f7f",
  "5dff7f5g151/37f3f17ffdffffff5113ff7f37fffbfbfbf51bf1ff7fff55f7f7fbg10/d9fbf9f117f9ff1f",
  "f1d133ffffffffdffffbg13/99ff7fffffff9g10/5f5ff7g151/99g29/9ff9g11/bfbg11/d9f99f9bff9f9",
  "bffff9bf9g11/bffbbfbbfffffff9bffdfffffff99f9fff9fdbffdffdg18/3bff73ffffffbbfffbfffffff",
  "f7f7f3bf7f7fbff3fffffff3bf73bfb3f337b3ff3bf3737g12/7f37bffffffffbf7ff7ff7ffbfbfbf3b7f7",
  "33fff37ffffff99g10/99g16/d9fbfbfdfbff9bfbff99g10/ddfffffffffbfbfffbg19/bfbfffffffff9ff",
  "ff99fffbffffffdg12/bbffbfbbffdfffffffbb733ffbbbffbfb7bf9f33dfdff7ffdfff9fdf77ffffffffd",
  "ff75fffffffbbff3g16/bg14/9b7f5f9f3f1fbbf3g13/"]

/-- Packed bitset 11 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask11 : Nat := sunMask% [
  "ffffff77g13/77g16/7fff77ffff7fff7fff77fffffff77f77ff7ff77g24/7777g14/7f7fffffffff7ffff",
  "7g25/dfff5g15/7g11/7f5fff77ffffffffdff7dffff77g11/dg15/7g24/7ffdfffffffff5g148/7fdg11/",
  "dfff7g17/dg85/5fff5fffffff7ffff7g151/7g13/7f7fffffff7ff7ffff7ffffff7ffffff7g13/7f7ddg1",
  "6/ddg29/7g10/5g11/dfffffffdf5ffdffffff7ff7f5fffffff7g11/75g10/5g10/7fdffdffffffd57ff5f",
  "dfffdffffff5ffffff7f7g11/7f7ffffffdf5g14/7fff7ff7g14/7f7g24/7ffff7fff7g25/7g12/7fffff7",
  "ff7g13/77ff7ff7g11/7g294/7fffff7g23/7fffff7g29/7fffff7fffff7g23/7g42/7g55/5g21/7g19/7g",
  "21/5g65/7fffdffffdg26/7ffdffffdfffffffdfdfff7g13/dffddfdfff7f5f7fffffff5f7ffdg39/7ddff",
  "5f7g21/df7dff7g23/7ff7ff7g12/7f5ffffffffdf5g187/7ffffff5fffffdffffddg17/7g11/5ffffddg1",
  "2/5ffff77g16/7ffffff5fffffffff5f5ffff7f7ffff5g21/7fffffffffddff7fff55fffff7f7g38/7f5g1",
  "6/dd7fd555fffff5fdfffffffff5fffffffff7fdg13/7fffffff7g57/dfffffffdfff7g37/5fdf5ff7f77g",
  "17/7ffffffff7g11/7ff7f77f7fffff77fffffff77f7g32/77f7g11/7g14/7g161/dffffdffffff7ff7g19",
  "/dffffffdffffdfff7g20/dg40/7ffffffdfffdfffffffdfffddg148/775f5fffffffffdg11/7ffffffdff",
  "ffffdfff5dfff5ddg11/dfffdff7f7ffdg22/7g13/dff7fdffffff5fffffffff5g151/7ff7ff7ffdffffff",
  "dg18/dfffdff7fff5ff7f7g13/dfffdff77ffff7ffdddg10/dg18/ddff7g18/dfdg155/dg32/dg25/ddfdd",
  "fffffffdfffffdffdg39/dfdfffffffffdffdg150/dg11/dg29/dfffffdg65/dg11/dg22/dfffffffff777",
  "g17/dg11/dg16/7dg11/7g33/7f5g24/"]

/-- Packed bitset 12 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask12 : Nat := sunMask% [
  "g167/dg24/dffffddg16/dg12/dffffdg36/dg11/dffffdg150/dg47/dfffdg73/dg166/dg29/dg28/ddg1",
  "6/dg53/dfffffffdg12/dfffdg31/dg15/dffffffddfffdfdfffdg36/dg651/dg108/dg24/dffffdg29/dg",
  "12/dg22/ddffffdg12/dffffdg37/dffddg16/dg60/dfdffffffffdg19/dg41/dffffddg16/dg48/dffffd",
  "ffffffdfffffdffffdg155/dg29/dffffffddg93/dffffffdg51/dg19/dfffffffffdfffffffdg41/dfffd",
  "fffffffdg36/dffffdg21/dg59/dg163/dffffdg29/dffffffdffffdg24/dg51/dfffffffdfffddg187/df",
  "fffdfffffddg23/dg41/dg10/dfffffdg156/dfffdg25/dfffdffffffddg21/dg11/dddg10/dg41/dg156/",
  "dg33/dg28/ddfffffffdg39/dg10/dg12/dg150/ddg29/dfffffdffffdfffffdg66/dg10/dg22/dg29/dg1",
  "1/dg17/dg53/dg18/"]

/-- Packed bitset 13 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask13 : Nat := sunMask% [
  "fffffff7g12/b33bbff3g15/73ffff7fff3bfff3fffffffffb773f73f3ffffffff7f337g13/777f7ffffff",
  "ffbfffbf3bf3g12/bf7f3ffff777g13/7fff7fff7g15/7fffff5f7f5fff77g12/df7g13/775g15/7g24/7f",
  "fdfffffffff5g150/dg21/7g25/dffb1g73/bfffffbg156/7fffdfffffff7f7g24/7ffffffbg15/79ffbff",
  "fbfffffffbf73g12/bg19/bfbffffff7ffffffbffff9dg145/7f77ff7g45/7fff7g21/7fff7f7f77g14/7f",
  "7f7g11/7fff7f7g163/b7ff7b73g62/7fff7g27/b33b7ffffffffbff7g10/7ffb7ff7g176/3f7g29/5g41/",
  "7g21/7g11/7fffff7f7g49/dffffdg29/dg36/dffffdffff7g39/777g22/7f7fff77g16/7g22/7ff7ff7ff",
  "7fffffffff7g10/7f7g19/df7ffbg36/dffff5dg11/dffff5g32/3g15/dffff5ffffffff7g88/7ffffff7g",
  "11/7ffff77g23/7g16/7f77fff7g10/7fff7g25/7fffff7f7g40/7f7g16/7f7f777f7ff7f7g11/77ffffff",
  "9fbg87/dfff7g29/7fbfffffdfff7ff3f77fdbg11/7fb3ffffbbg14/5fb3ffff3fff3f33g44/7f7g24/dg2",
  "02/bffdffff5bff3g20/dfffffdffbfdg29/7g18/dffffdg148/77ff7g40/dfff5fdg15/dff7f7ffdg27/7",
  "g13/dfff5ff7g161/37f7f37ffdfffffffff7ffff37g16/7fffd5f7f7g12/dffff9g12/d133ffffffffdff",
  "ffbg14/bff7g18/df7ff7g151/bbg46/bg12/bfdfffbffffdg23/bbg11/bg13/dg31/bbff73g20/7f7ffff",
  "ff7g15/77ffb3ff3fffff7ff3f77g16/bg10/7fffff7ffffffffbbfffbbfffb7g146/bffffffffdfffffff",
  "fb737ffbbbg17/7ffffffdfff77g11/75g11/7g32/bffdfff3f5g18/"]

/-- Packed bitset 14 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask14 : Nat := sunMask% [
  "ffffff77g16/7ff7f7g13/77ffff7fff7ffff7fffffff7ff77fff7f7g26/777g14/7ffff7ffffff7ffff77",
  "f7f7g44/dg27/dfdg69/dg148/7fdg17/7g29/dffb1g79/7g156/7g38/7ffffff3g15/39ffff7g13/dg11/",
  "bg13/bfffffbfbg13/bffff1dffffffdbbffdg14/bg16/bbg10/dg10/dfbff9fffffdddfff9g12/dffffbg",
  "13/bbg15/ddg11/7f77f77g40/7ffff7fff7g21/7fff7g12/7ffffff7f7g14/77f7f77g11/7g150/b7ff77",
  "73g61/7fffffffff7g19/bff777g10/bfffffbg11/7ff7g161/dg14/7ff7g50/7ff5g17/3g14/bfffffbff",
  "9ffffffff3ff3ff7ff7g44/7fffdffffdg34/dfffffffdg23/dfffff7f7fffffffff5f7f5dg26/77f7g28/",
  "dg15/77g22/7ff7ff7g14/dg211/7g35/7g18/7ffff77g23/7fffffffff7f7ffff777ffff7g35/7fff77ff",
  "fff7f7g38/7f7g21/77fff7ff7g11/7ff7ffffff5g47/dg23/7g17/dfff3g22/bg14/5fff7ff3ff7ffbg19",
  "/bg15/3fb3f77fbfff3ff3fffffff7ffbg30/bff7g28/7g161/5ffffdg17/7g15/bffdffffdfff3g20/5ff",
  "fffdffffdg48/dffffdg148/77ff7g17/7ff7g19/dfff5fdg15/dff7f7g44/dfff5fd7ffffdg156/3ff7f7",
  "7ffdg12/7f37g16/7fff57f7f7fbg10/dffbf9f337fbffffffddg10/dffffbg13/9g22/5f7ff7g151/bbg4",
  "6/bg12/bfbffdbffffdfffffdffdg14/bbfbfffffffffbg10/dffffffbg53/7f7f7ff7f7g12/7ff77ffb3f",
  "337f3ff3g20/bfbffffffffbffff7ff7ffffffff7b7ff37ffff7ffffffdg47/dg77/dg13/bfffffbffdg14",
  "/bg16/dfffffdfffdg16/7dffffffffbff7g16/bg14/dbffdfdf3f5g18/"]

/-- Packed bitset 15 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask15 : Nat := sunMask% [
  "fffffffbbbffffffffbbbbfbbffbffffffffbbffbbffbffbfbfffbbfffbfffffffffbbfbfbbfbffffffffb",
  "fbbg14/bfffbg24/bbffffbfbbbg24/dg24/ddfffdfffdg13/dg12/dffdfdfffffffffdg26/dffffdfdfff",
  "ffffffdg150/dg47/dff99g23/dffff9g11/9g32/9fffdfbg156/dfffdg23/bffffddfdfffffbfffbffffb",
  "g10/b9dfbfffbfffffff9fd9g30/bfff9fffffffdfffffbfdff9dbffbffdg11/bff9f9ffbg17/bff9fffbf",
  "9dffdg11/9f9g15/9fdfffffffff9fbfffffbffffffffbffbg11/dfffffffffbg291/bfffffdfffdg14/bb",
  "bffffffffbfbfdfffffffbfbfffbfbg11/dfdffbg24/9g16/bffdfffffffdfffdfbfffff9f9bdg21/dg15/",
  "dfffffdfffffdfdg35/dg56/bfbg21/bfbg13/dg17/dg37/bfffffffbg15/bg17/bg28/9ffffbffffffbg1",
  "1/9ddfff9fbg23/dfffdfdg15/bfbg15/9dffff9fdffffd9g160/9ffbfbfffffffff9ffffffffbffffbbff",
  "bd9ffffffdffdfd9ffbg10/b9ddffbg12/dfdg14/bg15/9ffffdg12/bfffddg294/9fbg18/bffbg20/dfff",
  "ff9dg19/dfffdfffbddfffffffdff9g20/bffbffffffffbffffffff9dfbbfbff99fbf9ffffffbffffbbffb",
  "ffbfffffb9ff9ffdfbbf9bf9f9fbfbbg10/999g27/bfbg17/dg10/ddbbfffbg150/bbfbbfbbfbfbffffffb",
  "ff9bbbfffbfbffffbfffffdfffbbddffffdg15/9f9ffffffdffffdfbfb9dg29/bbff9f9ffffddfffffffbf",
  "99dfbbfff99bbf9g26/bbf9ffbbbb9df9ff99fdg11/dfdg13/9b99fffffffbffffbfffffbffffffffbff9f",
  "ffbg27/dg13/dg15/dfffffdfffddffffdddg15/dfffffffdg45/dfdffdddfffdffdfddg148/bfff9fbf9f",
  "ffffffbbdffffbbfffffffffdbff9ffbbfff9f9fbg15/bf9fbbffffffffdf9b9g11/bfbg14/bff9g19/9b9",
  "g153/9bg10/bffbfffbfbffffffff9bffffdg11/bfdbfffffffffbf9ffbbg24/dfffbbg11/bg10/dffdfff",
  "ffdffbg294/bbfffffffdffffffffb9f9ffbg12/bf9fffffdfffffdg17/dg27/9g23/9f9fffffdg12/"]

/-- Packed bitset 16 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask16 : Nat := sunMask% [
  "g167/dg24/dffffdfffdg13/dg54/dffffdg11/dg150/dg47/dff99g23/dffffdg11/bg32/9fffdfbg160/",
  "dg29/dg27/bddg13/dffdg34/bfffffffdfffffbffffdfffffffdg14/df9ffbg17/bffdfffbf9dffdg11/9",
  "f9g17/dfffffffff9fbfffffbffffffffbg14/dfffffffffbg455/dg15/dg49/dg58/bg23/bg140/dg24/d",
  "ffffdg29/dg35/ddffffdffffffdg161/9g34/dg12/9g13/bffdg17/dg30/dffffdg12/bffffdg294/9g20",
  "/bffbg20/dfffff9dg19/dfffdfffffdfffffffdff9g20/bffbffffffffbffffffff9dffffbff9ffffbfff",
  "fffbffffbbffbffffffffbdffbffdfbbf9ff9fbfffbbg10/999g27/bfbg17/dg10/ddbffffbg154/bfbfff",
  "fbffffffbfffbbffffbg12/dffffbddffffdg17/dffffffdffffdg41/dffffddg10/9dg187/dffffdfffff",
  "ddg23/dg52/dg158/bfff9fffdfffffffbbdffffbg10/dbff9ffbbfffdfdg17/bf9g11/dfdfdg11/bfbg14",
  "/bg23/b9g153/9g29/bbg16/bfdg10/bfdg28/dg16/bg13/dfffffdg297/bbfffffffdg11/bffbg12/bf9f",
  "ffffdg23/dg27/9g23/9fffffffdg12/"]

/-- Packed bitset 17 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask17 : Nat := sunMask% [
  "fffffffbfbffffffffbbbffbbffbffffffffbfffbbffbffbffffffbfffbfffffffffbffbg13/bg46/bbfff",
  "fbfbbg59/dg68/dg167/dg47/dff9dg23/dg49/bfffdfbg184/bfffffffdg41/9fddg30/bg17/bfdffffbf",
  "ffffdg37/bfffffffffdg61/bg603/bfbg21/bfbg69/bg41/bg125/dg11/dg161/9g29/bffffbg12/9g65/",
  "9g17/bg299/9g23/bg26/ddg19/dfffdfffbddfffffffdg23/bg11/bffffffffdffbfffff9ffffbffffffb",
  "ffffbbffbffffffffbdffbffdfbbg10/bbg11/9bg29/bg28/dfbffffbg150/bbffbg13/bfffbg23/bg31/d",
  "ffffffbg34/bfffffffffdffffffffbfffffbbffff9g31/bfbffbbbbffffff99fdg11/dg15/9fd9fffffff",
  "bffffbg14/bffbfffbg74/dg75/dg10/dg149/bfff9fbfbfffffffbbdffffbbfffffffffdbffbffbbg25/b",
  "g13/bfdg13/bg14/bffbg20/b9g153/9g11/bffbfffffbffffffff9bffffdg11/bfdbfffffffffbf9g32/b",
  "g26/dffffffffbg294/bbg16/bbffffbg12/bg83/dg20/"]

/-- Packed bitset 18 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask18 : Nat := sunMask% [
  "fffffffbfbfffffffffbbffbbffbffffffffbfffbbffbfffffffffbfffbfffffffffbffbg13/bg46/bbfff",
  "fffbfbg58/dg75/dg208/dff9dg23/dg49/bg198/dg26/9g14/9ff9g53/bg434/bg24/bbbffffffffbfbg2",
  "9/dg46/bg10/dfffffbg178/bfbg69/bg70/bg55/dfffffdg15/bfbg21/bfdffffd9g175/bg32/dffbg11/",
  "ddg16/dg16/bg15/dg21/dg295/bfbg48/dg20/dfffffffbdffffffffdg23/bg26/bffbffbffffffffbfff",
  "fbbffbffffffffbfffbffdfbbg10/bbg71/dg158/bfbg14/bff9g23/bg32/dffffffbfbg57/bbfffb9fbg2",
  "8/bbfbffbbbfffffff9ffdg27/9ff9fffffffbffffbfffffbffffffffbffbg166/dg148/bfff9fbg11/dff",
  "ffbg11/bffbffbbg25/bg13/bf9g13/bg38/bg154/bbg28/bbffffdg11/bfdbfffffffffbf9g32/bg23/df",
  "fdg303/bbg16/bbffffbg12/bg83/9g20/"]

/-- Packed bitset 19 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask19 : Nat := sunMask% [
  "g20/bbfbbffbffffffffbfffbbffbffffffffbbfffbfffffffffbffbffbfbg10/bbg43/bfffffbfbfbg24/",
  "dg24/ddfffdfffdg13/dg12/dffdfdg43/dfffffffffdg198/dff99g23/dg49/9fffffbg156/dfffdg31/d",
  "fffffbg20/9ffbg11/9ffbg34/bg18/bdg433/bg35/bfbg34/bg41/bg16/bg178/bfbg31/dg37/bg23/bg1",
  "7/bg28/dg24/dffffdg29/dg36/dffffdg173/bg42/dg16/dg32/bg15/dffffdg17/dg294/bfbg42/dffff",
  "fdg20/dg17/dg23/bg26/bffbg11/bfffffbffbffffffffbfffbffdfbbfbffbfffffbbg71/dg158/bfbg14",
  "/bff9g23/bffdg29/dffffffbfbg243/dfffffffffdfdg15/dfffffffdg45/dfdg163/bfff9fffdfffffff",
  "ffdffffbg11/bffbffbbfffdfdg19/9g13/9b9g13/bg38/bg154/bbg28/bbg16/bfdbfffffffffbf9fffbg",
  "28/bg23/dffdg303/bbfffffffdffffffffbfffffbg12/bg13/dg17/dg51/9fdg18/"]

/-- Packed bitset 20 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask20 : Nat := sunMask% [
  "ffffffbff3fffffffff7b33fbff3ffffffffbfffbbf7bffff7fbfbbfffbg14/7bbbfffff7fb7f3g26/bfbf",
  "ffbfbffbffffffbfffffffbf3fffff7g14/7g23/5ff7fd5fffddffdffffffffdffffff5g10/dffdfdfffff",
  "fdg33/7dfdfffffdff7dg172/7g19/dffbffdff99g13/9fb9ffffffdg17/7g15/bg15/9fffffffbg154/bf",
  "3fdfffffffff7g15/bffbff7ff7ff3f3g17/79ffbfbfffffffffbffbg26/bfffffffbfff7ff7g11/3dg145",
  "/7f7fffff7g41/7fffff7g27/7f7g15/7g19/7g21/bffbffffbg11/bg15/bffbffbfbbffffffffbf99ffff",
  "fffdffddfffffffdg24/bffdfffffffd9g10/ddffdff9fffff9fffffbg24/bbbfffffffbbfbbg13/9g11/d",
  "ffdfd9fb9fdfffffdg32/bffdffffffddfffdf9fffffdfffdg168/bfff7g29/dg37/bfff7g19/bg21/7fff",
  "f77g14/bf3fffff37g16/bfffff3fbfffbg12/7ddff1bfddfffdg16/7bfbg16/dffff9fdff7ff9g31/7fff",
  "ff7g23/7fffff7g17/7g47/7g23/33ffffffbg39/7ffdff7ffffffffdffd1g11/7g21/bffbffffffdff7ff",
  "dg21/1ff3fbffbg17/bg11/bbfbffffffffbbfbfff7fbg15/bfbffffffffbbfbg15/7g10/bbg11/7g11/bf",
  "ffff7f7fffff7g11/7g27/7fffff7f7g59/7fffff7fff7g22/bfb7g41/7ffdff5g14/dff5ffdg17/9fff7g",
  "16/7ffbff7ffffff7g11/7ff3f37fb9f3fbffffffb7f33bbff37fffffffbbffbff9fb3fbbf3fbf3f19g13/",
  "bffffbffff5df7f55dg16/dg20/5ffddg157/bfbg14/bbbbfbg19/3fbffd7fffdb3f1ffffffff9fbff9fff",
  "fffdfffffd7f7fdg24/bbbffffffffdfffffdfffffffbbffdfffffffdg40/dffffddffdffffffffdffffdg",
  "15/ddg17/dfffffffddfffdfffffdffffffddffffffffddffff7ffff7g11/7fffff77g20/df7fdg15/57df",
  "ffffdfffffffffdddg16/dg16/5fdfdff7dfdfffffdffdg147/bbfffdfffdg14/bg11/bffbffbbfff1fbfb",
  "g15/df9g13/3f9fdg11/bg25/7g11/dbg153/bbg29/bbfffffffffbfffffbbfdffffffff9fbf9f9dbg28/b",
  "g10/b9g10/ddffdffffffff9fffffbff3g13/bbff7g20/dff7g19/9fff1ffbbfbffdffffffff7g26/bg10/",
  "dfffdf99fffffdff9g147/bbffffb7fdffffffffb37fffbbg11/bffffff7ffffffdfff1g12/7dg10/7g21/",
  "bg11/bffdfff1fdg18/"]

/-- Packed bitset 21 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask21 : Nat := sunMask% [
  "g19/7b33fbff3ffffffffbfffbbf7bffff7fbfbbfffbg14/7bbbfffff7ff7f3g32/bfbffbffffffbffffff",
  "fbf3g50/dfffdfffdg29/dfdg43/dfffffffffdg172/7g28/9g17/bffffffdg216/dfffffffff7g21/7ff7",
  "ffbg19/79ffbfbg12/bg34/bfff7g14/3dg145/7f7g47/7fffff7g27/7f7g15/7g19/7g165/bg35/bfbg76",
  "/bg10/dfffffbg178/bfff7g29/dg37/bfff7g19/bg21/7fffff7g23/7g24/bg24/dffffdg16/7bfbg16/d",
  "ffff9fffffffbg31/7fffff7g23/7fffff7g17/7g79/bg42/dg15/9g33/bg15/dg21/9ff7g53/7g47/7g41",
  "/7f7g45/7fffff7f7g65/7fff7g22/bfbg42/7fffff5g17/7g44/bff7g18/7ff3f37ff9g11/7f3fffffbg1",
  "5/dfb3ffbf3fff3f3bg23/5g44/5g203/7fbffd7fffdb7f1g13/9ffffffdffffff7f7fdg53/dg148/7g16/",
  "7g29/7fdg15/57dg51/7fdfdg163/bfffdfffdg14/bg11/bffbffbbfff3fbfbg17/9g13/3f9fdg11/bg38/",
  "bg153/bbg29/bbfffffffffbfffffbbfdg10/bf9fffbg28/bg23/dg20/7g13/bbg26/7g23/3ffbbfbg11/7",
  "g43/bbffffffffbg147/bbfffffffdffffffffb37fffbg19/7ffffffdfffdg12/7dg10/7g21/bg11/bffdf",
  "ff1fdg18/"]

/-- Packed bitset 22 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask22 : Nat := sunMask% [
  "fffffffff3g10/bf3ffff3g12/bbffbffffffbfbffffbg15/bbbg10/3g52/bf3fffff7g14/7g23/5ff7fd5",
  "fffffffdg15/7g22/dg36/dffffffff7g173/7g28/9g24/dg49/9g162/bfbg39/bg23/bg11/bffbg34/bg1",
  "8/bg146/7f7fffff7g41/7g33/7f7g15/7g19/7g21/bffbffffbg47/bbg44/bg29/bfffffbfffffbg25/bb",
  "fffffffbffbg14/9g14/dffffbbg40/bg10/dfffffbfffffdg176/7g29/dg41/7g41/7g29/7g24/bg24/dd",
  "g20/7bg23/bfdff7ff9g157/77g49/dg14/ddg33/bg12/7ffdg21/dff7fbffbg17/bg23/bbfffffffbg15/",
  "bfbfffffffffbfbg39/7g11/bfffff7f7g45/7fffffff7g59/7fffffffff7g22/bfb7g41/7fffff5g17/7f",
  "fdg17/dfff7g16/7ffbff7ffffff7g11/7ff3f37fbbfbffffffffb7fffbbffb7fffffffbbffbffdfb3fbbf",
  "3fbfbf3bg230/bfbg39/7fbffdg29/dfffffd7f7g51/bg11/dg46/dffdg30/dg43/ddg14/7g46/7g18/7g1",
  "6/ddg34/7ffffff7g11/dg148/bfffdg30/bffbffbbfff1fffbg17/bg13/3f9g13/bg25/7g11/dbg153/bb",
  "g29/bbfffffffffbffffffbfdg10/bf9fbfbg28/bg22/ddffdffffffff9ffffffff3g13/bbg50/3ffbbfbg",
  "11/7g43/bbffffffffbg147/bbfffff7g10/bb7g23/7g23/7g33/bg18/1g20/"]

/-- Packed bitset 23 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask23 : Nat := sunMask% [
  "fffffffff3g10/b33g17/bbffbffffffbfbffffbg15/bbbg10/3g28/bg23/bf3g44/dffffddfffffffdg15",
  "/dg10/dffdffffffffdg248/9g14/dff9ffffffdg17/7g194/bfbg39/bfbg21/bfbg12/bg34/bg18/bg154",
  "/7g41/7fffff7g27/7f7g15/7g19/7g21/bffbffffbg35/bbg86/bfffffbfffffbg25/bffffffffbffbbg1",
  "3/9g14/dg63/bfffffdg206/dg41/7g41/7g22/3fffff3g17/bg11/bg12/7fffffffddg20/7bg23/bfdfff",
  "ff9g31/7g29/7fffff7g17/7g72/bg49/dg14/d9g49/dg21/1ffbffffbg17/bg23/bbfbfff7fbg15/bfbff",
  "ffffffbffbg51/bg13/7g39/7fffff7f7g65/7fff7g67/7ffdff5g17/5g44/bff7g18/7ffbfffff9fbg11/",
  "3fffffbfffffffffbffbffdfbbffbf3fbf3f3bg26/7f57g38/5g203/7fbffdfffffb3f1g20/dg60/bg11/d",
  "g46/dffdg30/dg43/ddffffffffdg22/7g29/7g17/57g16/ddg34/5fffdg11/dffdg152/dg33/bfffbffff",
  "fbfbg17/bg13/7f9g13/bg37/dg154/bbg29/bbfffffffffbffffffbfdg10/bfdf9dbg52/dg11/9fffffbg",
  "16/bbg23/dg26/1ffbbfbg11/7g43/99fffffdff9g147/bffffff7g10/b37g23/7g23/7g52/1g20/"]

/-- Packed bitset 24 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask24 : Nat := sunMask% [
  "ffffffbg12/7b73fbg11/bfffbff7fffff7fffbbfffbg14/7bfbffffffff7f7g26/bfbfffbffffbffffffb",
  "fffffffbf3g44/dg13/dg15/dg13/dfdg49/dg205/9g16/b9ffffffdg17/7g15/bg23/bg154/bfffdfffff",
  "ffff7g21/7fffff7g23/bfbg12/bg34/bfff7g14/3g196/7fffff7g27/7f7g35/7g24/bg32/bfffffbffbf",
  "fffffffbf99fffffffdfffdfffffffdg27/dfffffffdg12/dfffff9fffff9g31/bg38/dg60/dfffffbffff",
  "fdg172/bg33/dg37/bfff7g19/bg21/7g71/7dffffbfdffffdg17/bg23/bg39/7g29/7fffff7g17/7g47/7",
  "g74/dg11/dfffbg43/dg27/9fffffffbg17/bg11/bbg10/bffbfff7fbg15/bfbffffffffbffbg15/7g35/b",
  "g25/7g27/7fffff7f7g65/7fff7g22/bfbg42/7ffdff5g17/5g44/bff7g18/7ffffffffbfffbfffffffff3",
  "3ffffbg15/bfbfffff3fbf3f3bg18/bg253/7fbffd7fffdb7f1ffffffffbffff9ffffffdg35/bg194/7fff",
  "ff7g21/df7fdg16/7dg51/5fdfdg11/dg159/dg29/bfffbfff7fbfbg17/bg13/7f9fdg11/bg37/dg154/bb",
  "g40/bfffffbbfdffffffff9fbfdfbdbg39/bg12/dg11/9g22/bbff7g20/dff7g19/9fff3ffbbfbg11/7g43",
  "/99fffffdffbg147/bffffffffdffffffffb37fffbg19/7ffffffdfff9g12/7dg44/bffdfff1fdg18/"]

/-- Packed bitset 25 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask25 : Nat := sunMask% [
  "ffffff77g16/bf37f7g13/77ffff7ff33bfff3fbfffff3f3f73f7373f77ff7ff7f73bg13/77777ffffffff",
  "bfff3f37f3ffffff77fff33f7f37g43/dg29/dfffdg11/dg43/dfffdfffffdg146/bb3f5fff5g13/dg29/d",
  "ffb1g15/bbffffbfdg15/bf3fffbbg10/bg21/3fbg154/3ffbg32/7f77ff7ff57g15/b9ffbf3fdffffffff",
  "f73dg10/bg14/bfffffbfbfff7fffffffff5ffff3dg145/7f7ff77g40/77fff7fff7g21/7fff7f7f7fffff",
  "fff7ffffffff7f7g12/7ff7f777g10/7ffffffbffbfffff9g13/dffbg15/bfbbffffffffbfbbffbffffdff",
  "fdfffffffddffdg20/bfb9fffffffd9g10/ddfffff9ffffdffffffb3ff7173f3dg14/77f7g30/bfffffdf7",
  "f75ffffffff3fffbbb3ffffffffbfbfbff33337fffffffdbffd9ffbff57fffff13ff55fff75g150/bf3f59",
  "g12/bf3ff7g18/7fffffffff5fbg17/7f7fd5g12/3fbf77g18/3f3ff9ffffffbf3ff33f7f75fff77g40/77",
  "g10/7g12/ddfff7bfdfffd9ffffdfffffff5fff3bfff79bg12/dffffd7g10/d5fff1dg26/77f7g21/77fff",
  "f77g15/77g22/7fffff7g18/7g26/dfffdg15/bffdg14/bfbfdfffdddffbffffffffdffbbfffffffffbffb",
  "g20/bb9fffffffdfffffdffffdffffffffbfffffff9df3fbffbg17/bg18/37bff3ffbffb3fbffbfffffff7",
  "ffffb7bfff7ffffbb7bffffffff7f7ffff77bfffffffffbg10/7f7fffffffff7f7ffff777ff777g20/7g14",
  "/7fff77fffff7f7g38/7f7g21/7f77fff77g11/7ff7ffffff1f3f7g13/dff7g23/77fdff77fbg13/37ff7f",
  "7g23/3f3g16/7ff7fffff3fffff5fff7ff3f337fbffbbg15/bg15/3f37f77f3b3f3f33fffffff7ffbf3fff",
  "bf37fff77g16/bff7f777g24/77fff7g156/57fffdg17/5g13/5f3ff15fff5b7f3ffbg17/5fffff9ffbf9g",
  "24/bg12/dg10/dffffdg148/77ff7g17/77f5g19/df7f5g16/75ff7f7g21/7ff7fff777g13/df7f5fd7fff",
  "fd7g12/777g38/777ffffffff7f7ffffffff7fff7ff7fff7fffffff7f77fffffff7f7f7ff7f777g18/77ff",
  "ff7f7ff77f7f7fff33f7f77ffdg12/df37g16/77ff57f3f3fbg13/bfbf333f3ffffffd333f9ffffffdfbff",
  "bg12/d9bg21/5f3ff7g145/bffbfbbffbg37/bfffbf9bffffbfffff9fbf9ffdbfffddffffdfffdg14/bbfb",
  "fffffffbdbfffffffffddffffffbfff9ffffffbf7g39/d7f7f9df735g12/dfff7df93731dd3f71ff3f3g17",
  "/bffffffffbbffdddf7f7ffffff997ff19fffb5g145/bbbfffbbffdg14/bg16/dfffffdfffdfff33g11/75",
  "ffffffffbf77fbfffdffffffffbfbffbbfb7fffffff9bffdf9b3f5g18/"]

/-- Packed bitset 26 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask26 : Nat := sunMask% [
  "fffffff7g18/37f7g13/77ffff7fff3ffff7fffffffff3f73ff3f7g26/777g19/3fffffff7fff3ff7f77g4",
  "3/dg29/dg216/bbg53/b1g15/bbg24/bfffbg11/bg23/bg154/7g38/7ff7g19/b9ffff3g13/dg31/bfbg18",
  "/3g152/7g45/7fff7g21/7fff7g21/7g17/7f7g163/bfffff77g57/df7f75ffffffff7g19/bff777g10/bf",
  "fddffbfffffffff57ff7g158/bff9g14/3ff7g50/7ff5g17/7g23/bffffffff3ff3ff7ff7g46/7g10/7g17",
  "/7g12/dg17/dg35/5g27/77f7g44/77g22/7fffff7g184/bg41/37bfffffbfffffbg10/7ffffbfbfff7g18",
  "/7ffff77g10/bg12/7g11/7g10/77g20/7g14/7ffff7fffffff7g40/7g24/7ffff7g21/dg99/bg31/dfff7",
  "ffbfbfffbg19/bg15/3fb7ff7fbfff3fb3g10/bg30/bff7g29/7g160/dffffdg17/7g18/dffffdfff3g20/",
  "dfffffdffffdg48/dg157/7g17/7ff7g19/dfff5g17/dff7f7g44/dfff5ff7ffffdg54/7f7g10/7g19/7g2",
  "0/7f7ffff7g34/7f7ffffffff77ffdg14/77g16/7fffd7f7f7fbg13/bfbf373f3ffffffdffffdffffffdff",
  "ffbg12/d9g22/df7ff7g145/bfffffbg47/bg12/bfbffdbffffdffffffffdg14/bbfbfffffffffbg10/dff",
  "ffffbg52/d7f7fddfffdg12/dfff7dff7f77dd3ff1g31/bbfffddf7ffffffffd97ff3dfffb7g146/bbffff",
  "bffdg14/bg16/dfffffdfffdfff73g11/75ffffffffbff7fffffdg10/bfffbg10/dbffdfdf3f5g18/"]

/-- Packed bitset 27 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask27 : Nat := sunMask% [
  "fffffff7g16/bff7g15/77ffff7fffbbfff3fffffffbf3f7bf73fbffffffff7f73g14/777g10/bfffbf3ff",
  "bg12/bf7f3g44/dg29/dg59/dfffffffffdg198/dffb1g16/bg62/bg156/7g35/7ff7g23/9ffbf3g12/bg2",
  "6/bfffffffbg18/3dg201/7g21/7fffff7f7g17/7g17/7g165/bffffb73g59/7f7fffffffff7g22/b33bff",
  "fffffffbg16/bg180/3g95/3ffbg14/7g86/dg16/7bffffbg13/dg49/77g23/7fffff7g17/7g22/7fffff7",
  "g87/dfffffdg11/dfffbg33/bbbfffffffdfffffdg21/9g80/7ffffff7g11/7ffff77g23/7g22/77g40/7f",
  "ffff7f7g40/7g23/77ffff7g21/bfbg42/7ffdff77g15/b7g47/7g14/dfff7ffbfbfffbg19/bg15/bfb7ff",
  "ff3fff3f33g44/7f7g225/5fbffd7fffdb7f3g20/dfffffdffffdg24/bg23/dffffdg152/7g40/dfffdg17",
  "/dff7g23/7g26/dfd7ffffdg156/bbfff77ffdg14/3g17/7fffd7f7g19/bg12/d333fdffffffdffffbg12/",
  "ddbg21/df3g154/bg47/bg12/bf9ffdbg28/bffbffffffffdbg10/dg60/7f7g23/7ffb3fbbff7fffff7f7g",
  "17/bffffffffbfffffff7ffffffffbbfffbbfffbg147/bbffffbffdg14/bg26/dfff77g11/7dg32/bg11/b",
  "ffdfff3fdg18/"]

/-- Packed bitset 28 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask28 : Nat := sunMask% [
  "fffffff7g16/bg18/7fffff7ffffbg30/7f7g15/7g16/bffffbfffffff7ffffbg48/dg29/dg271/bg17/bf",
  "fffffdg17/7g194/3g35/7f7fff7ff5g17/9ffbfbg12/bg34/bfff7g14/3g202/7g27/7f7g35/7g24/bg22",
  "/bg18/bffffffffbfbbg19/ddffdg20/bff9ffffffffbg11/dfffff9ffffdg32/7g42/7g52/bfff7fffff5",
  "ffffffff7g169/bg58/dg12/bg23/bg68/77g10/7g12/dffff7bg11/dg17/9g35/5g58/7g17/7g47/7g72/",
  "dfdg11/dg47/dg27/dfffffffbg17/bg23/bffbfff7fbg15/bfbffffffffbffbg15/7g11/bg35/7g41/7ff",
  "fff7f7g65/7fff7g22/bg20/7g23/77fdff7g17/7g30/7g16/7g14/dfff7ffffffffbfffbg15/bg15/bfbf",
  "ffff3bff3f3bg18/bg28/7g26/7g202/d7ffffb7f3g20/dg35/bg23/dg176/7g21/df7g18/7dg51/7fdfff",
  "ffffdg55/77g10/7g12/7ff7g11/7f77g17/7g20/7g14/7ffffffff7g37/7fff7f3fffbg15/bg13/3f3fdg",
  "11/bg13/dg178/bbg40/bfffbf9bg10/9fffdffdg29/bffbfffffffbdg11/dg10/dg48/dff7fddg16/dfff",
  "7ffdf7fffdg35/bffffdff7ffffffff99ffff9fffbg156/dg58/7dg17/dg29/dfff3fdg18/"]

/-- Packed bitset 29 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask29 : Nat := sunMask% [
  "g26/77g30/7fffffffff7f7bff777fffff7g21/7f7g16/7fbg11/bff7f7g44/dg29/dg217/bg53/bg17/bf",
  "fffffdg250/7ffffff5g16/b9ffff3g12/bg32/bfbg13/dffff3g202/7g65/7g30/9g16/bg18/bg10/bg21",
  "/dffdg23/9g20/dfffffdg80/7dg13/bfbg15/bffbg12/dfffbfffffffffdfffdg158/7ffbg14/7g53/7ff",
  "dg50/7ffbff7g48/77g10/7g12/dffff7g12/dg17/9g35/3g27/7g30/77g16/7g22/7g24/7g167/bg39/b7",
  "bfffffbfffbfbg17/bfffffffffbfbg10/7fffff7g10/bg12/7g11/7g11/7g35/7g12/7g40/7g24/7ffff7",
  "g67/7fffff7g47/3g35/7ffffbffffffbg16/bg15/bfbfffffffffbfbg259/dg27/3g238/7g17/7g22/dg2",
  "0/7dff7f7g44/dfffdff7ffffdg54/777g23/7g27/7f7fffff7g33/7f7ffffbffff7g17/7g18/7fffff3ff",
  "fbg13/bfbg13/bfffdg11/bg13/dg24/7g154/bffbg41/bffbg17/dfffffdffffffffdg14/bffbg20/dg59",
  "/dff7ffdg20/7dfd7f7ffd7ff9g31/bfffffdf7fffffffff97ff9ffffbg148/bfffffffdg45/3g12/7dg10",
  "/7ffffffdg29/dfff3fdg18/"]

/-- Packed bitset 30 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask30 : Nat := sunMask% [
  "6e27f26e6f666e27626ff76a6e27e26fb762ffffff6e6f667f37f3eeaf626e2f637f377fff27626e2773fe",
  "277affffffff276f7f377ffeafffeeaffa6e2772fe276f6fff627f2766ffffff4fff044ff2004fff00ccf2",
  "807ff222ffffff4cf2c47ff3374df2006ef2235df31ffcff025cf270g16/214cf32fdcff00ccfaf8ffffff",
  "cffa8fffffff5ff3156c02f04e0f404d02084ff2025c02816f3222ffffff6c02047d13114e9200ee26235d",
  "131ffc12005ff371fc2238ffffff5f06f14c0b0fffffffcc8af84d824f6c060f4d57c47f42044c02f0ce1f",
  "004cf200cffa006cc6886f32f2ffffff6e232e7f1b1f4c82006eff335d575ffc8ac85ff35f4ca218ffffff",
  "6f262f5c030fdd0f43dd9bf96cff404c028fee23225f0205cc9bf9cedfcdce9a89cffa8fee9a89efbaabff",
  "ffffeebeaffd9b99cc9a89ffbaabdd9b9ffc9a89cfdeddddbb99ffffffefbebfccdfcfdf9f89ce9affcc9e",
  "c9ffffffccdb89ff9a8dffffff6effe64c0381fff3a24c03807f33bfffffff4d47c4fd1f914c83806e67e7",
  "5f139fff23844c03d07ca399ffffffcf8ff94c039ffe2fa2dd9bfb4c2bcf5d139f4cf3805f1395ec42f0ce",
  "0f00ffffffeff280fc2f82ff3222ffffffcc1204ffffffcc9200fe22a3dd1ffffc8af8dc1250ce2218ffff",
  "ffcf0621cc030fffffffeebafacc8fc8cc1a0fcc0300ff2a266c02f26f0f0f6c83226ff2f26f26a27f3222",
  "ffffff6c46467d1f136ca2126e622f7d131ffc02027e2f72fcaa9affffff6f06fb6c030fff0f02ec8afa6c",
  "02426e228f6e23027f02064e0ff06e8f004c022f4ffa004c02906ff222ffffffcc02047d1391eea23f6e22",
  "2b5d131ffd0ff04c0250g12/4f06a55d139ffd1f11dd9ff94c46444c030f4c03815f82fffe02f44e4f444c",
  "02045ff30c4c42c46f3f2fffffff4c0ff47d1395ffffff6e22f7dd171ffffffffccadc4c231cffffff4f06",
  "25fd474fdd1f15cc8bfc5c0244fc020f4c8b05g150/4e46f04e0f01ffffff6ff6225e0691efbfaaffffff5",
  "f17157f577d6e86107e26335ff71ffef60f4e06504e661fffffff5f1f71ffffffdf0f00eeaefa4e16404e8",
  "f0f4e07005f4644g12/4f020f5ff75dffffff7f332affffff4f020d7f13994f82f8ffffffdf9f9fff42f8f",
  "fffff6f221fffffff4f06295ff31fdf0f98ef8bf8cf8ecf4f162ffff3085f020dffffff4f4f00cf028f4ff",
  "2004f4fc46f3222ffffff4f0205ffffffcf8a996f2223ff5f5fff0a016f2272ff22f8ffffff4f16a14ff30",
  "fff0ff0cf8af8cff2c04fc64f4f1b0f5f8304g145/e82f2fe8fc24e02424ff242ce8fda6f3262ffffff5e2",
  "24f7f1353ce82426f22e3df135ffe02424e035a4e2a5fffffff4f066fce1b4fde0f42ce8afa6e22624f024",
  "f4eab425f124ece02f86e2fe26e2fa24ff2806c0ac06f32f2ffffff4c22847df3914e83806e22a35d13fff",
  "c8b88ffffff4c3298ffffff6f06a1cc8b8fdc0ff0cf8ef84c02c0cc028f4c03a0ff1395ffffff4efff0fff",
  "fff5ffe4c4cfe80g12/ccfecc7fff114cfe447fff33fdff1ffdfff94cfe544cfe18ffffffcffea94cff0ff",
  "cff00ccfef8g12/4cff005ffe04ffffffeeefaf6ea2ef6ff22feeaabfeff6ffffffff6ee26f7fb3ff6ea62",
  "f7fb33f7fb33fffa2ag19/efaeaf6ee76ffeaf3feeabg10/bf3f6ea33f7ff22f4c02fffe0fff4f02ff6fff",
  "ff5d13ff6f32ffffffff4c22ff7f13ff4d82ff6e32ff5d13fffe02ff6c03ff4d3fffffffff4f26ffff13ff",
  "dc0fffccaaffeeaaff4c82ff4c03ff5f46ffffffff4ffff44cf280ffffffecf280fff2a2ffffff6ef2a67f",
  "fb914cf2a26efaa7fffffffcf2804cf2dfcdfa98ffffff5ff7f1ffffffdcff80eefafeffffff4cfaafffff",
  "ffdffb9dcffefecfffdecfcededffedecfcedeeffefeffffffefeefeffdfffcfcedfffffffdfdfdfffcede",
  "ffffffcfeedeffffffcfceffcfcfdfffcfdecfcffecfcefeffffffcfcfdedfcedf4c4af0ffffffccfaf85f",
  "f3314d02af6f32f2ffffffce8aac7d1fb15d93f16e22335df77ffc02624c0270g12/cf8ea94c676fdc0f20",
  "cc8afa6cf2f06e222f4c9320df03244c82f4ffffff4c2a244ff6644e4eec6ff226ffffff6f0724ffffff6d",
  "8224fe22f75d13fffcff64cc8afc4ea23cffffff6f26275df33fdcff24cc8afccccaee4c0a2fffffff5f02",
  "246f32f24e3ff44f3ff0cffbff4c12ff6fb2f2ffffff6c56f67f13f14c9ef06e32f3ddf3fffc12f2ffffff",
  "4c32f8ffffffcf9ef9cc1bffde1ff1dd9bf94c12f0fe9efffd13f15f56f4g145/c0af0fe0f00fc020ffff2",
  "0ffcff82ffb22afffffffef226fd1311fe86f0fe2223fd131ffc8200fc8250fc2318g13/c070ffc4f44ffa",
  "efafe6e66fd020ffd3311ff8224ffffff6efffffc42004ff2404c0280efb222ffffff4d42447df311cc9a8",
  "86ea2f35d5f5ffc0a004c03706e233eg12/4c030ffe2f22cc9aff4c46444c020f4c07f05ff2044cf2f24ff",
  "f42ccfe8a4ff202eefaaa6ff222ffffffccf3467ff3174cff026efa23fffffffcf2025df3534cf31bfffff",
  "f6ff62f7cf30fdffff2cffbfaccff466ff20f4cf7f6fff2064e0ff1fe0f01cc02094ff613cc8f89efbaabf",
  "fffff4c02057d1f116ea2236e6aa35d131fffffff5f13514cf6f9ffffff4f06214d0f0ffc8f89cc8af94c0",
  "2416e222fcccfcdffffff"]

/-- Packed bitset 31 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask31 : Nat := sunMask% [
  "6e27f26e6f666e27626ff7626e27e26f3762ffffff6e27667f37736ea7626e27637f377ffe27626e27726e",
  "277affffff6f276f7f377ffe2fffeeaffa6e27626e276f6ef7627f2766ffffff4eff004cf2004fff004cf2",
  "806ff222ffffff4cf2047ff3334cf2006ef2235df31ffcff004cf250g16/214cf30fdcff00ccfaf8ffffff",
  "cffa8fffffff5ff3154c02f04e0f004c02004ff2004c02806f3222ffffff4c02047d13114c82006e22235d",
  "131ffc02005df351fc2218ffffff4f06f14c030fffffffcc8af84c024f4c020f4c47445f02044c02f04e0f",
  "004cf2004ff2004c02806f32f2ffffff6e22267d131f4c82006eff235d575ffc8a885df35f4c2218ffffff",
  "6f262f4c030fdc0f00dd9bf94cff404c020f6e23225f0204cc9af9cedfcdcc9a89cffa8fcc9a89efbaabff",
  "ffffeebaaffd9b99cc9a89eebaabdd9b9ffc9a89ccdeddddbb99ffffffefbeabccdfcfdf9f89cc9affcc9a",
  "c9ffffffcc9b89df9a8dffffff6effe64c03806ff3a24c03807f33bfffffff4c47c47d1f914c83806e67e7",
  "5d139ffc03804c03d04c2398ffffffcf8ff94c038ffe2fa2dd9bf94c03cf5d139f4cf3805f1395cc02f0ce",
  "0f00ffffffcff200cc0f80ef3222ffffffcc0204ffffffcc8200ee2223dd1ffffc8af8cc0250cc2218ffff",
  "ffcf0621cc030fffffffeeaafacc8fc8cc020fcc0300ff22266c02f26e0f0f6c02026ff2f26e22a26f3222",
  "ffffff6c46467d1f136c82026e222f7d131ffc02026e2f72ecaa9affffff6f06f36c030fff0f02ec8afa6c",
  "02426c020f6c03027f02064c0ff04e0f004c020f4ff2004c02806ff222ffffff4c02047d13116ea22f6e22",
  "235d131ffc0ff04c0250g12/4f06215d131fdd1f11dd9bf94c46444c020f4c03005f02fffc02f44e4f444c",
  "02044ff2044c02846f3f2fffffff4c0ff47d1315ffffff6e22f75d131fffffffcc8adc4c221cffffff4f06",
  "25fc474fdd1f15cc8afc4c0244fc020f4c0304g150/4e06f04e0f00ffffff6ff6224e0680efbeaaffffff5",
  "f17157f57554e86006e26235ff71ffef60f4e06504e261fffffff5f1731ffffffde0f00eeaefa4e06404e0",
  "f0f4e07005f4644g12/4f020f5ff75dffffff6f322affffff4f020c7f13194f82f8ffffffdf9b9fff02f8f",
  "fffff4f221fffffff4f06295ff31fdf0f08cf8af8cf8acf4f020ffff3085f020cffffff4f0f004f020f4ff",
  "2004f4fc46f3222ffffff4f0204ffffffcf8a886f22235f575fff02006f2272ff22f8ffffff4f06214ff30",
  "fdf0ff0cf8af84ff2404f464f4f030f5f0204g145/e02f2fe0f424e02424ff242ce8fca6f3262ffffff4e0",
  "24f7f13534e82426e22635f135ffe02424e02524e225fffffff4f066f4e034fde0f42ce8afa6e22624e024",
  "f4e03425f02464c02f06e2fa26e2fa24ff2804c02806f32f2ffffff4c02847df3914c82806e22a35d13fff",
  "c8a88ffffff4c2298ffffff4f06a1cc8b8fdc0ff0cf8af84c02c04c028f4c03805f1395ffffff4efff0fff",
  "fff4ffe444cfe80g12/ccfe8c7dff114cfe447fff335dff1ffdfff14cfe504cfe18ffffffcffea94cff0fd",
  "cff00ccfef8g12/4cff005ffe04ffffffeeafaf6ea22f6ff22feeaaaf6ff6ffffffff6ea22f7fb3ff6ea22",
  "f7fb33f7fb33ffea22g19/efaeaf6ee76ffeaf2feeaaffffffff7fbf3f6ea32f7ff22f4c02fffe0fff4c02",
  "ff4fffff5d13ff6f32ffffffff4c02ff7d13ff4c82ff6e22ff5d13fffc02ff4c02ff4c2fffffffff4f06ff",
  "ff03ffdc0fffcc8affeeaaff4c02ff4c03ff5f46ffffffff4efff04cf280ffffff4cf2806ff2a2ffffff6e",
  "f2a67df3914cf2806ef2a3fffffffcf2804cf2dfccfa98ffffff5ff7b1ffffffdcff80eefafaffffff4cf2",
  "8fffffffdffb9dcffefecfffdecfcedecffedecfcedeeffefeffffffefeefeffdfdfcfcedeffffffdfdfdf",
  "ffcedeffffffcfeedeffffffcfceffcfcfdfdfcfdecfcefecfcedeffffffcfcfdedfcede4c02f0ffffffcc",
  "faf85ff3314c02af6f32f2ffffffcc8aac7d1f315d93f16e22235df77ffc02204c0270g12/cf8ea94c476f",
  "dc0f20cc8af84cf2f06e222f4c03205f02244c02f4ffffff4c02244ff2244c46e46ff226ffffff4c0224ff",
  "ffff4c82246e22f75d13fffcff24cc8afc4c223cffffff6f26275df33fdcff24cc8afccc8aec4c022fffff",
  "ff5f02246e32f24e1ff04c1ff0cffaff4c12ff6f32f2ffffff4c56f47d13f14c92f06e32f35df3fffc12f0",
  "ffffff4c32f8ffffffcf9ef94c13ffdc1ff0dd9bf94c12f0cc9aff5d13f15f56f4g145/c02f0fe0f00fc02",
  "0ffff20ffcff80ff3222fffffffef226fd1311fc82f0fe2223fd131ffc0200fc0250fc2218g13/c030ffc4",
  "f44feaafafe6666fc020ffd1311ff0204ffffff6efffffc02004ff2004c02806f3222ffffff4c02047df31",
  "1cc8a886e22f35d575ffc02004c02506e223ag12/4c030ffe2f22cc8aff4c46444c020f4c03f05ff2044cf",
  "2f24eff02ccfa8a4ff202eefaaa6ff222ffffff4cf2067df3134cff026ef223fffffffcf2025df3534cf21",
  "affffff4ff62f4cf30fdffff2cffafa4cff424ff20f4cf7f65ff2064c0ff1fe0f014c02014ff201cc8f89e",
  "fbaabffffff4c02057d1f116ea2236e22235d131fffffff5d13514cf2f9ffffff4f06214c0f0fdc8f89cc8",
  "af94c02416e222fcccfcdffffff"]

/-- Packed bitset 32 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask32 : Nat := sunMask% [
  "6e27f26e6f666e27626ff76a6e27e26fb762ffffff6e6f667f37f36eaf626e2f637f377fff27626e2773fe",
  "277affffffff276f7f377ffeafffeeaffa6e2772fe276f6fff627f2766ffffff4fff044ff2004fff004cf2",
  "807ff222ffffff4cf2c47ff3374df2006ef2235df31ffcff025cf270g16/214cf32fdcff00ccfaf8ffffff",
  "cffa8fffffff5ff3156c02f04e0f404d02084ff2025c02816f3222ffffff6c02047d13114e92006e26235d",
  "131ffc12005ff371fc2238ffffff5f06f14c0b0fffffffcc8af84d824f6c060f4d57c47f42044c02f04e1f",
  "004cf2004ffa006cc6886f32f2ffffff6e232e7f1b1f4c82006eff335d575ffc8ac85ff35f4ca218ffffff",
  "6f262f5c030fdd0f43dd9bf96cff404c028fee23225f0205cc9bf9cedfcdce9a89cffa8fee9a89efbaabff",
  "ffffeebeaffd9b99cc9a89ffbaabdd9b9ffc9a89cfdeddddbb99ffffffefbebfccdfcfdf9f89ce9affcc9e",
  "c9ffffffccdb89ff9a8dffffff6effe64c0381fff3a24c03807f33bfffffff4d47c4fd1f914c83806e67e7",
  "5f139fff23844c03d07ca399ffffffcf8ff94c039ffe2fa2dd9bfb4c2bcf5d139f4cf3805f1395ec42f0ce",
  "0f00ffffffeff280fc2f82ff3222ffffffcc1204ffffffcc9200fe22a3dd1ffffc8af8dc1250ce2218ffff",
  "ffcf0621cc030fffffffeebafacc8fc8cc1a0fcc0300ff2a266c02f26f0f0f6c83226ff2f26f26a27f3222",
  "ffffff6c46467d1f136ca2126e622f7d131ffc02027e2f72fcaa9affffff6f06fb6c030fff0f02ec8afa6c",
  "02426e228f6e23027f02064e0ff06e8f004c022f4ffa004c02906ff222ffffff4c02047d13916ea23f6e22",
  "2b5d131ffd0ff04c0250g12/4f06a55d139ffd1f11dd9ff94c46444c030f4c03815f82fffe02f44e4f444c",
  "02045ff30c4c42c46f3f2fffffff4c0ff47d1395ffffff6e22f75d171ffffffffccadc4c231cffffff4f06",
  "25fd474fdd1f15cc8bfc5c0244fc020f4c8b05g150/4e46f04e0f01ffffff6ff6225e0691efbfaaffffff5",
  "f17157f577d6e86107e26335ff71ffef60f4e06504e661fffffff5f1f71ffffffdf0f00eeaefa4e16404e8",
  "f0f4e07005f4644g12/4f020f5ff75dffffff7f332affffff4f020d7f13994f82f8ffffffdf9f9fff42f8f",
  "fffff6f221fffffff4f06295ff31fdf0f98ef8bf8cf8ecf4f162ffff3085f020dffffff4f4f004f028f4ff",
  "2004f4fc46f3222ffffff4f0205ffffffcf8a996f2223ff5f5fff0a016f2272ff22f8ffffff4f16a14ff30",
  "fff0ff0cf8af8cff2c04fc64f4f1b0f5f8304g145/e82f2fe8fc24e02424ff242ce8fda6f3262ffffff5e2",
  "24f7f13534e82426f22e3df135ffe02424e035a4e2a5fffffff4f066fce1b4fde0f42ce8afa6e22624f024",
  "f4eab425f124e4e02f86e2fe26e2fa24ff2806c0ac06f32f2ffffff4c22847df3914e83806e22a35d13fff",
  "c8b88ffffff4c3298ffffff6f06a1cc8b8fdc0ff0cf8ef84c02c0cc028f4c03a0ff1395ffffff4efff0fff",
  "fff5ffe4c4cfe80g12/ccfecc7fff114cfe447fff33fdff1ffdfff94cfe544cfe18ffffffcffea94cff0ff",
  "cff00ccfef8g12/4cff005ffe04ffffffeeefaf6ea2ef6ff22feeaabf6ff6ffffffff6ee26f7fb3ff6ea62",
  "f7fb33f7fb33fffa2ag19/efaeaf6ee76ffeaf3feeabg10/bf3f6ea33f7ff22f4c02fffe0fff4f02ff6fff",
  "ff5d13ff6f32ffffffff4c22ff7f13ff4d82ff6e32ff5d13fffe02ff6c03ff4d3fffffffff4f26ffff13ff",
  "dc0fffccaaffeeaaff4c82ff4c03ff5f46ffffffff4ffff44cf280ffffff6cf280fff2a2ffffff6ef2a67f",
  "fb914cf2a26efaa7fffffffcf2804cf2dfcdfa98ffffff5ff7f1ffffffdcff80eefafeffffff4cfaafffff",
  "ffdffb9dcffefecfffdecfcededffedecfcedeeffefeffffffefeefeffdfffcfcedfffffffdfdfdfffcede",
  "ffffffcfeedeffffffcfceffcfcfdfffcfdecfcffecfcefeffffffcfcfdedfcedf4c4af0ffffffccfaf85f",
  "f3314d02af6f32f2ffffffce8aac7d1fb15d93f16e22335df77ffc02624c0270g12/cf8ea94c676fdc0f20",
  "cc8afa6cf2f06e222f4c9320df03244c82f4ffffff4c2a244ff6644e4eec6ff226ffffff6f0724ffffff6d",
  "8224fe22f75d13fffcff64cc8afc4ea23cffffff6f26275df33fdcff24cc8afccccaee4c0a2fffffff5f02",
  "246f32f24e3ff44f3ff0cffbff4c12ff6fb2f2ffffff6c56f67f13f14c9ef06e32f3ddf3fffc12f2ffffff",
  "4c32f8ffffffcf9ef9cc1bffde1ff1dd9bf94c12f0fe9efffd13f15f56f4g145/c0af0fe0f00fc020ffff2",
  "0ffcff82ffb22afffffffef226fd1311fe86f0fe2223fd131ffc8200fc8250fc2318g13/c070ffc4f44ffa",
  "efafe6e66fd020ffd3311ff8224ffffff6efffffc42004ff2404c02806fb222ffffff4d42447df311cc9a8",
  "86ea2f35d5f5ffc0a004c03706e233eg12/4c030ffe2f22cc9aff4c46444c020f4c07f05ff2044cf2f24ff",
  "f42ccfe8a4ff202eefaaa6ff222ffffff4cf3467ff3174cff026efa23fffffffcf2025df3534cf31bfffff",
  "f6ff62f7cf30fdffff2cffbfaccff466ff20f4cf7f6fff2064e0ff1fe0f014c02094ff613cc8f89efbaabf",
  "fffff4c02057d1f116ea2236e6aa35d131fffffff5f13514cf6f9ffffff4f06214d0f0ffc8f89cc8af94c0",
  "2416e222fcccfcdffffff"]

/-- Packed bitset 33 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask33 : Nat := sunMask% [
  "7f77f7ffff7f6ee776g15/7f7ffffffeeffffff77f7ffef76ffffff7ff77fffef776fe7f7g14/677f7f777",
  "g14/ee7ffffffff7ffff7ffeffeg10/bffffffefffff9ffffdg18/dg10/98fffffffdffdg12/bg19/dffff",
  "fdg39/bfffffbffeefffffbbbffeag17/abg10/bfbg16/bbg42/efeaffefeg14/eff3fffffff3fecfededf",
  "fffdffd6dfff33f7ffffffeebfbfff3bg14/7ff77fff9bdddffbffccbeddffffff7f767f7d775fddffdfff",
  "ffffecff5fee7ag24/dfffffdffffbbfffbfffffbbg17/bfdff9f99fffffffffb9fff9bf9ffdg21/ddffff",
  "dfff9ffffffffdffdfffffffdddf9fffbg16/e4fdffffbbbff17ffffbbg10/dffdff3ff5ffb3f1ffffffff",
  "f39fff67f7fe03f7ffbbd9ffffffffdffdfeabdffeffbffffffffeabffff5bfffeff9cffffffff77f7ff7f",
  "7g15/3g29/bf73ffffffffbffffffffbff3ffbffbffbffffffff777g21/bfffff7g11/bffffff7ffffdf1f",
  "ffc7g10/e6fffff3bg15/bffffeb2fffffffffd9b9fff861ffeaffffcaa9fffffffffc6fffff35fffff1g1",
  "3/eeeag10/efff7ffff3ffff196c4f7fffffbfff2fdg13/ef9f9ffd3ff5feaf3fffffff7ddf5fff0fff7d3",
  "ff7g14/5g13/1g14/e6fff7c0ff5ffag15/efffdedffbbffffbdg13/cffffdfffbfdg12/dfff9g10/bffff",
  "fbbefffffffffeffffffffdfff9fffffffdffedffffaffdfffbg151/7f77f7dfff9g10/ebbff46dfffbfbb",
  "ffffffdfbf9fff7ffffec756ffffff5ffffffef61ffe0ff3feef9fffffff5f5f77ffffffdfff9fffffff4e",
  "f6df4effff5f4ff6g18/efdfdg15/77ffffffffcffeddfff7fdffd6fcffffffdfdfdg13/effedfffffffdf",
  "dffd5ff7dfdfffdfffffffcfdedf7f5fffffffddg12/5f5f1bff56dg15/33bg10/edfffffffff9bf9g14/0",
  "a11ffffffffaafcffffffdfdefd5ff77g13/dfffdf5fceffdfffffffbffeg155/bffffffcffbdbff8fdfff",
  "bbfbffffffdffbdfffbbffffabdaffffffdf9bdfffffffcf8bfbcffbdfffffffffcfffffbfdfdfffdfffff",
  "ffefabffffcbffdfffffffbfffff37fb7f3fffffffffcffa9bffdadffff3f3ffffffeebafffdf3fdfe9bf8",
  "ffffffddf7fffe9b9dffffffccfa9bffffff7f56ffccbbffddg16/cf5ffffc1ff4ffbg26/dffffdg24/5ff",
  "ffd4g10/1ffffffb6ffff7efff9g13/6fff5g29/5cfffffeg14/e6g10/aafffff7ffffffffeffag10/aebg",
  "11/bfffbfbg22/effefe7ffffffbg19/7fefbfffffff7f37ffff3fffef6eg16/b3ffffffffeffaffff77ff",
  "ffa2ffffffff7fbbfffeaaff6e67g16/66ffff77g14/eeaaff6eeeff7e7fffffeg30/2dg13/effabffffbf",
  "dfff2b3g15/b99cfffffcffafbffffffdffff5g24/cffag24/dfffcfdeffffdfffffdg39/dg17/efdfffff",
  "ffffdfffffffdfffffdg21/cfdeg11/bfffffffdffffdffffbff5fffff7ff3ffffffdfdffffd7ff7ffdff3",
  "g14/5f73g18/dfdfff7f7f7fddffbfffffff7dffff7fffff5ddf37ffffff7ff7fffffffffefe77fffeffff",
  "6ffffff3bfffffffefffbfffffffffef76ffffff7ff7ffffffffeeeeffeeeaffffffff7f6677ffff7fffff",
  "bfffffffeeeeff7e6ag14/7f7fffff7ffd6f7ff6ffffffffdefffffff3ffffffecdefffffffdfedef2ffff",
  "ffddg16/eefafaffffffdffffddf7ffffeg10/4cd2ffffdfffffdffdg155/bfffffbfeeefffffag11/bfbf",
  "ffffffefafffffbffffeefag13/efffbfffafbfeebg16/effffeg11/eeeffffeag10/effeg13/c4656fffe",
  "dfffeefffff7f7ffffffcddedffdf7f7fedfdeffffffdddf5fffffffcc6ff7g18/ee677ffeff7fffffffcf",
  "c6dfcf5effdd4ff6g21/edecffbdbfffaffffffbbffffffcffbdg11/12g15/a1bg11/bg16/5fdg11/cfff5",
  "ffffaffdffff6fffffe7f7ff7ff5fdfef5f5ffffeg27/d7ff5feff7fffffff5dd77fffffff5f57f7cdfeg1",
  "4/4f7ffffcffdfffffff4cd67f6efeffdcdfddffffff"]

/-- Packed bitset 34 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask34 : Nat := sunMask% [
  "7f77f7ff7f7f6e6776g15/7f7ffffffeeffffff77f7feef76ffffff7ff77fff6f776f67f7g14/677f7f777",
  "ffeg11/ee7ffffffff7ffff7ffeffeg10/9ffffffefffff9ffffdg14/dfffdg10/98fffffffdff9fffffdf",
  "fffffbg19/dfffffdg39/bfffffbefeefffffbbbffeag17/abg10/bbbg16/bbfffffbg18/eg17/efeaffef",
  "eg14/eff3fffffff3fecfededffffdffd6dfff33f7ffffffeebbbfff3bg14/7ff77fff9bdddffbffccba9d",
  "ffffff7f767f5c775fddff5fffffff6cff5f6e7ag20/dfffdfffffdffffbbfffbbffffbbg17/bfdff9b99f",
  "fffffddfb9fff9bf9dfdg21/ddffffdfff9ffffffffdffdfffffffdddf9fffbg16/e4fdffffbbbff03ffff",
  "bbg10/dfddff3ff5ff93f1fffffffff39fff67f7fe03f3ffbb99ffffffffcffdfeabdffeffbffffffffeab",
  "dfff5bfffeff94ffffffff77f7ff7f7g15/3g29/bf73ffffffffbfffffbffbff37f3ffbffbffffffff777g",
  "21/bfffff7g11/bffffff7ffff9f1fefc7g10/e6fffff3bg14/dbffffea2fffffffffd9b9ffe821ffeafff",
  "fcaa9fffffffffc6ffffb35fffff1g13/eeeag10/afff7ffff3ffff196c4f7fffffbfff0fdg13/ef9f9dfd",
  "3ff5feaf3fffffff7ddf5fff0fff7d1ff3g14/4g10/dff1g14/e6fff7c0ff5ffag15/efffdedffb9ffffbd",
  "g13/cffffdfffbfdg12/dfff9g10/bffeffbbeffffffdffeffffffffdfff9fffffffdffadffffaffdfff9g",
  "151/7f77f7dfff9fffffffeffebbff46dfffbfbbffffffdf9f9fff77fffec756ffffff5ffffffef61ffe0f",
  "f3feef9fffffff5f5f77ffffffdfff9fffffff4ef65f4effff5f0ff6g18/efdfdg15/77ffffffffcffeddf",
  "f77fdffd6fcffffffdfdfdg13/effedfffffffdfdffd5ff7dfdfffdfffffffcfdedf5f5fffffffddg12/5f",
  "5f19ff46dg15/33bfffffffdfdedfffffffff9bf9g14/0a11ffffffffaaf8ffffffdfdefd5ff35g13/dfff",
  "df5fceffdfff9fffbffeg155/bffffffcffbdbff8fdfffbbfbffffffdffbdfffbbffff8bdaffffffdf9bdf",
  "ffffffcf8bfbcffbdfffffffffcfffffbfdfdfffdfffffffefabffffcbffdfffdfffbfffff37fb7f3ffbff",
  "ffffcffa99ff1adffff3f3ffffffeebafffdf3f5fe9bf8ffffff5df7fffe9b99ffffffccba99ffffff7f56",
  "ffccbbffddg16/cf5ffffc1fb4ffbg26/dffffdg24/5ffff54g10/1ffffffb6ffff7efff9g13/6fff5g25/",
  "7fff54fffffeg14/e6g10/aafffff7ffffffffeffag10/aebfffffffffbbbfffafbg22/eff6fe7ffffffbg",
  "19/7fafbfffffff7f37ffff3fff6f66ffeg13/33ffffffffeefaffff33ffffa2ffffffff7fb3fffeaaff6e",
  "67g14/7f66ffff33g14/eeaaff6eeeff7e7fffffeg30/2dg13/effabffffbfdfff2b3g15/b99cfffffcffa",
  "f9ffffffdff7f5g24/cffag24/dfffcfdeffffdfffffdg39/dfdg15/efdfffffffffdfffffffdfffffdg21",
  "/cfdeg11/bfffffffdffffdffffbff5fffff7ff3ffffffdfdffffd7ff7ffdff3ffffffdfffffff5f73g18/",
  "dfdfff5f7f7fddffbfffffff7dffff7f7fff5ddf37ffffff7ff7f7fffffffefe77effeffff6ffffff3b7ff",
  "ffffefffbfffffffffef36ffffff7ff7ffffffffeeeeffeeeaffffffff7f6677ffff7fffff3fffffffeeea",
  "ff6e6ag14/7f7fffff7ffd6f7ff6ffffffffdafffff3f3ffffffecdefffffffdfedef0ffffffddg16/eefa",
  "faffffffdffffdcc7fffdeg10/4cd2ffffdffffddffdg155/bfffffbfeeefffffag11/bfbfffffffefafff",
  "ffbfffeeefag13/efffbfffafbfeebg15/eeffffeg11/eeeffffeag10/effeg13/c4656fffedfffeefffff",
  "7f7ffffffcddedffdf7f7fedfdeffffffdddf5fffffffcc4ff7g18/ee677ffeff7fffffffcfc65fcf5effd",
  "c4ff6g16/7bfffedecffb9bfffaffffffb3ffffffcffbdg11/12g15/a13g11/bg15/b5fdg11/cfff5ffffa",
  "ffdffff6fffffe7f7ff7ff5f5fef5f5feffeg27/d7ff5feff77ffffff5dd75fffffff5f57f7ccfefdg12/4",
  "f7ffffcffdfffffff4cd65f6e7effdcdfddffffff"]

/-- Packed bitset 35 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask35 : Nat := sunMask% [
  "7ff7f7fffffffef7g17/7f7g15/7fffffff7g17/7fff7g17/7ff7ff7g26/7g10/eg159/eg104/effeffeg1",
  "6/eg15/efeg66/effeg11/eg20/eg220/7g21/7f7feg23/eg17/eg27/7g141/7g11/7g41/6g17/6g23/6ff",
  "fff7g23/eg175/eg71/eg39/eg231/efefffffffffeg35/eg172/7ffffffff6g59/eg11/efefffffffffef",
  "f7ff7g20/7g16/eg372/effeg11/eg26/eg70/7g24/7fffffeg17/6g56/eg116/7g62/7fffff6g15/efeg2",
  "3/7fffff7g14/eefeffeffeg71/6g20/efffffeffeg38/effeg31/eg179/7g23/7g24/7g23/7g17/7ff7g1",
  "1/eg17/7g25/7g18/efffffeefeffffffff7ff6f7g18/eefeff7ffeg14/7g16/6g17/7g21/eg62/6efeg17",
  "7/eg59/eg69/eg13/efefeg15/7g17/7g26/eeg22/eef7g14/eff6fffffeg29/efeg57/eg44/effffffffe",
  "g13/eg78/7fffffeffeg14/6g17/6efeff6ffefffeg10/"]

/-- Packed bitset 36 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask36 : Nat := sunMask% [
  "g12/6ee7g17/7f7g14/7fffffef77fffffffff77fffef77fff7g20/7f77g26/7fffffffeffeg10/bffffff",
  "efffffbg34/bbg89/bfffffbffeffffffbbbg21/bbg79/eg16/eff3fffffff3feffefeg14/3g11/bfbfff3",
  "g18/77g13/effeffffffff7f76ff7f77g18/7fff7g36/bbg28/bffffbfbbfffffffffbbffffbg60/bg28/b",
  "bbffffffffbg17/3ff7g15/3ffff67f7feag22/eebg16/bfffff7ffffeffbfffffffff77f7ff7f7g45/bf7",
  "fffffffffbg29/7g29/7g11/bffffff7ffffff3ffff7g17/bbg22/3g17/73g22/7fffff7g20/effbg19/bf",
  "fff7ffe7g29/bfbfff7ffffeff7g11/7fff3fffffbg17/7g29/7ffffebfffffbg15/effffeg33/bg47/eg2",
  "9/ag168/bg10/ebbffffffffbfbfffffffffbg10/eeg16/efebfffbffffeg48/eg66/6g29/eg38/7f7g21/",
  "7f7f3fff76g16/73bg22/bg16/6a77fffffffffefefffffffffeff7ff7g20/7g16/eg162/eg37/eg23/eff",
  "feg13/eg29/eg18/7ffff3fffffffffeffag22/bbfffffffffeg13/7ffffbbffffffffeffeffffffff7f76",
  "g28/7g11/bg56/7g16/3ffffffbffffffeg17/6g33/7ffffffeg14/eeg29/bg12/bg11/bfffbfbg55/7fef",
  "bfffffffff3fffff3fffefeeg16/bbg16/7fffffaag10/bbfffeaag28/7g17/bbffefeefffe7fffffeg48/",
  "bbg10/2b3g15/bbfefffffeffeg38/effag163/bg17/bffffffff7ff7g14/7ff7g20/7f73g24/7g23/7fff",
  "ffffff3fffffff7ff7fffffffffefef7fffeg11/3bg23/77fffffffff7ffffffffeffeffeefeffffffff7f",
  "f677g24/7g17/7f7fffff7fff6f7ff6g37/efefbg44/7g15/7ff3g169/bfffffffefefffffag11/bg23/ef",
  "bg13/efffffffefffeg43/ag13/eg13/ee6f6fffeg11/7f7g15/7f7feg14/7fffffffeeeg42/7ffeffeg29",
  "/efeeffffbg10/bg10/bg30/bbg51/ag13/eg12/effffffffeg31/7g15/7g11/7ffeffeg14/6g17/7fffff",
  "6ffefffeg10/"]

/-- Packed bitset 37 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask37 : Nat := sunMask% [
  "g15/7g26/eeffffff7ff7ffff77fffffffff77fffef77fffff7g14/ef7fff77g17/7g13/7ffeffeg10/bg4",
  "7/9efffffffdffdg32/dg186/3g13/dg15/3ff7ffffffeebfbffffbg17/77fffbbddffffffdeffdfffffff",
  "ff7f7ffd77dg14/dff7fee7eg24/dg40/bfdffff9dfffffffffb9fff9bf9ffdg21/ddg17/dffdfffffffdd",
  "ff9g39/bg11/dfffff3ff5g15/3dffff7f7fe9ffffffffdffffffffdffffffbg17/bffff5fffffffbcffff",
  "ffff77f7ff7g59/bg11/7ffbg14/7g23/bfffff7g11/bg13/3ffff7g18/bg20/ef3g17/63ffefffffefeg1",
  "7/7g20/eefeg174/dg25/cffffffffbfdg16/9g49/dfffdffffaffdg157/77f7ffffbg21/bfbbg14/7ffff",
  "fff77g15/63ffe0ff3g14/7f77g25/effffff4ff6g48/cffeg11/6fcg10/dg16/edfffffffdfdfffdff7dg",
  "13/dfdfdfff5fffffffddg12/df7f1fff77dg15/7fbg10/eg13/dg14/6e95g18/dfffffdff7g14/dfffdfd",
  "feeg13/eg155/bg33/bg11/bg10/bbg13/bg14/cfffffbg23/cbg10/bfffffbfffffbg33/efbffffdfffdf",
  "ffffcg14/9f9dffffffcffedfffffffffdg29/dg68/7g16/1ffffffbefffffefffdg13/efffdg29/5dg48/",
  "effeg12/bg11/bfffbfbg57/efbfffffffff3fffff3fffff7g17/bfffffffffeffbffff7g18/bfffeaag22",
  "/6g23/bbffeeeeffff7fffffeg45/effabffffffdfff2b7g18/cfffffcffeg38/effag190/7ff7ffffffdf",
  "dffffd7ff7fffff7g14/5f7g19/dfdfffff7g16/dg10/dddf77fffffffff7g30/bg24/6fffffffff7g15/e",
  "feg12/77g25/eg18/7fffff7ffdff7ff7g17/bffffffffdffffffffdg13/dg28/dfffffdf7g15/ddfbffff",
  "dg210/bfffffefeg13/eg11/eg18/eg24/ag10/effeg14/77f7g17/7ffffffcddffffdf7f7fefffeffffff",
  "fdff7fffffffcc6ff7g36/dfd7ffcf7effdd4ff6g40/bbffffffcffbg12/9eg16/9bg42/dfffdffffbffdf",
  "fffefffffeffffffffdfdfffffdg32/dfff5feff7g11/7fffffffdffff7cffeg14/cg18/ddf7feefeffddd",
  "fddffffff"]

/-- Packed bitset 38 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask38 : Nat := sunMask% [
  "g10/7ffff77g41/76g10/7fffff77fff7g23/77g36/eg59/efffffffdg41/dg160/eg16/eg27/7g42/7fff",
  "fffdffffffcefeg11/6fffdf77fddg14/7feg70/dfffffdg17/dg24/ddg17/dg75/5fff7f5g15/7f7fef7f",
  "ffffffdg19/eg37/7f7ffff7g47/7g95/7ffff7g39/ef7fffffffffdfffffff77ffefffffefeg11/6fffff",
  "77fffff7g16/eg19/7fffffffdff7g32/dfffdffff7g20/dg32/7g73/dg10/dg35/efffffffffeffffffff",
  "dg20/eg200/dg30/efffffeg16/dg11/dg11/dfffffcg167/dfff7ffff7g43/dg16/75g18/dffefddff77g",
  "13/dfffffdg16/eg203/eg133/dfffdfffffefffffffdfffffffffdffffffcffeg11/effffffffddg87/7g",
  "16/7fffffffefffffeg17/efff7g254/eg52/effeg41/7g29/6f7g18/cfffffcffeffffffffdffff7g24/e",
  "ffeg171/dg35/dfff7fffff7g16/7g19/dfffffffff7fddg11/dg25/7g55/6g24/eefeg11/677ffff7g22/",
  "eg25/dfffff7g25/dfffffffffdfefef6fffffffdg28/dffffdfffffffeg235/efeg13/efffffffefffeg4",
  "3/eg13/eg13/dff7g25/ddfffffdf7fffeg14/7fffffffccg40/dff7ffcffeg72/7g17/7g29/7fdg11/dff",
  "f7ffffeg13/eg55/eff7g11/7g10/7ffeffeg14/effffffeg13/77feffeg14/"]

/-- Packed bitset 39 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask39 : Nat := sunMask% [
  "ffffff6eeffe6e67fffff77effffffeffffeffffff6e7fff7f7ff7feff77ffffff7ff77fff6f77ff7ff7fe",
  "effeg12/7f77ffffffffeeeffe7ff77ffeefff6fff77fffffeg10/3ffff6f6ffff14fffffffff236ffffff",
  "fefafffff3f7fff294fffffffdff5ffcff17fcfff5g16/b7fcf3g24/9g10/315g146/3fffce3f18ffffffc",
  "ffe5fffffffef3af2ffffff6ebb3g22/77ffcbad9ffffffccfefcffffff7f3fbf5c33dfffffffddbbfdfff",
  "fff5d3f9fff33337f76f7ffbffbcedfdfcefeffcffa9g19/eebebffffbf9fdff9dfffffffdfb9ffc9b99cf",
  "dffdg14/bfbg13/ce9bffddffdfffffffccfb9bffdg10/efffefffffffff7f6fffffffff3bg18/1g15/39f",
  "fff7f7fefff8feffddg11/bfefbdg10/bfffffbffffffdffef3b8fff39dff77f7ff1ffdfffffffff7f5fff",
  "fffff33fbfffffffd1bfffffffffdfff5fffffffd9ffffddffdfd5ff1g14/1g17/bbfffddffffd1ffffd77",
  "f5ffbff7fff7f36fff3f7ef7f66ff6f2ffffff7ff232g12/7ffff7fef3g17/2337efff2fefefeffffff7ff",
  "fff6ff7g13/e7ff3ff6effbfffffff7ff23g147/bfffffffffcfffdedfff9fffffffefbfbg15/bbg14/dfb",
  "f9fffffffffefffcfeg11/afbfffefdfffffffcfabfcdfbbdfffaf9fcfeffdg152/77f3feff9bfffffffff",
  "e32ffffffffbfbag14/77fffef656g10/3ffef61ffe0ff2g14/1f73g13/eaefeffd75ffeff3ffe0ff2ff46",
  "56g12/4ff7dg25/6f7e7ffffffdfff6fcffffffdfdfdffffeffffffffeffedfffffffdfdfff5ff7dffffff",
  "fefdffcdfdfdf5f5f7ffff75d5f775dffffff4f4f5edf57dg13/ef72ffffffff6f5a3g10/afdg14/4a15g1",
  "8/5f7ff74ff7g10/cffcdfffdf4fcf5feffbff5fc33cg151/edfffffffff6ff2ffffffffef32ffffffff5e",
  "faff7f33fffff2ffffffffdf9bfffe9bfffeffffcffeg10/1fffce1fffffffffeebaff7fb3ffff5fffffff",
  "ff5f16ffff37ff6e2ffe6e6ff74ff696ffffff6ff6f6ffffffcc3ebf7dfffdfef7f4g13/d9f9dffffffcff",
  "edfffffff7f0fbfcc8g11/8efcffffffff4f9fffffffff1795ffffff4ffffbffffff5ffe5dg18/cffeff7f",
  "fff5fffff7g10/1ffffffb6ffff7cfffddg10/bb7fffdg10/eg14/cfff115ffe15ffffffefefbf6fe7ffef",
  "f33g10/7ffffffffeffb7f7fb3fffff73fffffffffbbbfffabbg23/bf6fe7ffffffffefabg10/bf3f6fa33",
  "fffffffff3ffffe2fffef6eff7g11/6fbaffffffff6f3fff7f3bfffffaffffffff7fbbfffe2ag20/7f2g15",
  "/efeaffffbbff6eefff6e2bff7f6effffffff4ffffdg21/6bfffffff6ffabffffffdfff2b6g17/94fffffc",
  "ffedcg24/effffeffffff4fffbfffffffdffb9dg149/7g12/dg11/7f7ff7ffffffdfdfff7d7ff5fdfff5ff",
  "fffffdfffffd5f7f7ffff7g18/5f7fffffffffdfdffffdffff7f7f7ffddf75df5f75fff7ffffffff6efef7",
  "6ff674ffffff6ff23g20/df6f4ffffff7d93ffffffffed8ffceeeefdffffff7f2f377df3ffffffffec8afc",
  "fddfff7c0g11/02bfff3ffffe7ffc6f7ff6cffbffffffffefbafaffffff6f5ffffffffdfcfefdffffffddf",
  "bfffc12f3ffffffddg10/dffffbcc9bffffffffdddbfffd9bfffe9fffffffff5f56f4g146/bffbff9fdfff",
  "dfdg15/bffbg14/bffbfffffdfffffffd9ffffdbfd9fdfff9fdffdg14/d9fdfffffffffbg10/d9fdffdbfd",
  "9ff9ffdg13/e46f65ffe70ffffffffbfbbffffff5d5f7ffdf7f1fcffbcffffff5ddf7fffffff5c2ff0feeg",
  "15/5c07ffffffffdc9eff5dd77f5f1fff5c0ff05ff6f4ffffffcfffdbeffefecfff9fffffffeffabafffff",
  "fccfbfffffbfffcff9eg13/cff9bg22/bffffbffffffffcffbffddffdfffffffcefffefffa9effbffbfeaf",
  "9bceeedf7ff633ffffffffbfbbffffff4cfe7f7dfff1feff37ffffff5dff7fffffff7fbff3ccg10/dfafbb",
  "4defffffffffcdaafdfdbf7f6eff3fccefddffffff"]

/-- Packed bitset 40 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask40 : Nat := sunMask% [
  "ffffff6e6ffe6e67fffff77effffffeffffeffffff6e7fff7f77f7feff77ffffff7ff77fff6f77ff7ff7fe",
  "effeg12/7f77ffffffffeeeffe7ff77ffe6fff6fff77fffffeg10/3ffff6f6ffff14fffffffff236ffffff",
  "fefafffff3f7fff294fffffffdff5ffcff17fcfff5g16/b7fcf3g24/9g10/315g146/3fffce3f18ffffffc",
  "ffe5fffffff6f32f2ffffff6e3b3g19/7ff77ffcbad9ffffffccfefcffffff7f3fbf5c33dfffffffddbbfd",
  "ffffff5d3f9fff33337f76f7ffbffbcedfdfcefeffcffa9g19/eebebffffbf9fdff9dfffffffdfb9ffc9b9",
  "9cfdffdg14/bfbg13/ce9bffddffdfffffffccfb9bffdg10/efffefffffffff7f6fffffffff3bg18/1g15/",
  "39ffff7f7fefff8feffddg11/bfef3dg10/bfffffbffffffdffef3b8fff39dff77f7ff1ffdfffffffff7f5",
  "ffffffff33fbfffffffd1bfffffffffdfff5fffffffd9ffffddffdfd5ff1g14/1g17/bbfffddffffd1ffff",
  "d77f5ff3ff7fff7f36fff3f7ef7f66ff6f2ffffff7ff232g12/7ffff7fef3g17/2337efff2fefefeffffff",
  "7fffff6ff7g13/e7ff3ff6effbfffffff7ff23g147/bfffffffffcfffdedfff9fffffffefbfbg15/bbg14/",
  "dfbf9fffffffffefffcfeg11/afbfffefdfffffffcfabfcdfbbdfffaf9fcfeffdg152/77f3feff9bffffff",
  "fff632ffffffffbfbag14/77fffef656g10/3ffef61ffe0ff2g14/1f73g13/eaefeffd75ffeff3ffe0ff2f",
  "f4656g12/4ff7dg25/6f7e7ffffffdfff6fcffffffdfdfdffffeffffffffeffedfffffffdfdfff5ff7dfff",
  "ffffefdffcdfdfdf5f5f7ffff75d5f775dffffff4f4f5edf57dg13/6f72ffffffff6f5a3g10/afdg14/4a1",
  "5g18/5f7ff74ff7g10/cffcdfffdf4fcf5feffbff5fc33cg151/edfffffffff6ff2ffffffff6f32fffffff",
  "f5efaff7f33fffff2ffffffffdf93fffe9bfffeffffcffeg10/1fffce1fffffffffeebaff7fb3ffff5ffff",
  "fffff5f16ffff37ff6e2ffe6e6ff74ff696ffffff6ff6f6ffffff4c3ebf7dfffdfef7f4g13/d9f9dffffff",
  "cffedfffffff7f0fbfcc8g11/8efcffffffff4f9fffffffff1795ffffff4ffffbffffff5ffe5dg18/cffef",
  "f7ffff5fffff7g10/1ffffffb6ffff7cfffddg10/bb7fffdg10/eg14/4fff115ffe15ffffffefefbf6fe7f",
  "f6ff33g10/7ffffffff6ffb7f7fb3fffff73fffffffffbbbfffabbg23/bf6fe7ffffffffefabg10/bf3f6f",
  "a33fffffffff3ffffe2fff6f6eff7g11/6f3affffffff6f3fff7f3bfffffaffffffff7fbbfffe2ag20/7f2",
  "g15/efeaffffbbff6eefff6e2bff7f6effffffff4ffffdg21/6bfffffff6ffabffffffdfff2b6g17/94fff",
  "ffcffedcg24/effffeffffff4fffbfffffffdffb9dg149/7g12/dg11/7f7ff7ffffffdfdfff7d7ff5fdfff",
  "5fffffffdfffffd5f7f7f7ff7g18/5f7fffffffffdfdfff7dffff7f7f7ffddf75df5f75fff7ffffffff6ef",
  "ef76ff674ffffff6ff23g20/df6f4ffffff7d93ffffffffed8ffceeeefdffffff7f2f377df3ffffffffec8",
  "afcfddfff7c0g11/02bfff3ffffe7ffc6f7ff6cffbffffffffefbafaffffff6f5ffffffffdfcfefdffffff",
  "ddfbfffc12f3ffffffddg10/dffffbcc9bffffffffdddbfffd9bfffe9fffffffff5f56f4g146/bffbff9fd",
  "fffdfdg15/bffbg14/bffbfffffdfffffffd9ffffdbfd9fdfff9fdffdg14/d9fdfffffffffbg10/d9fdffd",
  "bfd9ff9ffdg13/e46f65ff670ffffffffbfbbffffff5d5f7ffdf7f1fcffbcffffff5ddf7fffffff5c2ff0f",
  "eeg15/5c07ffffffffdc9eff5dd77f5f1fff5c0ff05ff6f4ffffffcfffdbeffefecfff9fffffffeffabaff",
  "ffffccfbfffffbfffcff9eg13/cff9bg22/bffffbffffffffcffbffddffdfffffffcefffefffa9effbffbf",
  "eaf9bcee6df7ff633ffffffffbfbbffffff4cfe7f7dfff1feff37ffffff5dff7fffffff7fbff3ccg10/dfa",
  "fbb4defffffffffcdaafdfdbf7f6eff3fccefddffffff"]

/-- Packed bitset 41 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask41 : Nat := sunMask% [
  "ffffffeeffff6e67g19/effffff6e7fffff7ff7ffff77ffffff7ff77fffef77ff7ff7g18/7f77g14/7ff7f",
  "fffffff7ffff7fffffeg10/bffffffeffffbg12/eg22/bg71/bg159/3ffffeff3eg20/3g10/eg26/7fffbf",
  "ffffffffeefffeffffff7f7g29/bfbg15/bffbg15/bbg28/bfbffffbg10/bbfffbfbbg58/bg14/eg45/7g1",
  "5/3fffff7f7feg23/eg29/efffeg14/7g50/7ffffffffbg11/7ffbg14/7g29/3g11/bffffff7fbffff3fff",
  "f7feeffffbg10/beg21/3g17/77bfffffbfffffeg12/eff7g20/efffbg10/bg158/effffeffffbg28/bg32",
  "/eg38/bffffffbg159/77f7feffbg10/ebbffffffffbfbeg14/7ffffef777g15/63fff3ff3g14/7f77g21/",
  "7fffeff3fff2ff6g18/eg29/6f7g39/eg41/7f7g21/7f6f7eg20/7fffffffff7f7f7g10/bg16/6a77g24/7",
  "ff7g20/7fef7g10/bfeg162/effeg10/bg12/affffb3fffffeg11/bg14/eg19/bg15/7fb3g16/bffffff7f",
  "fef3ffeffffffeffeg13/6ffffffee3efffffffffeg18/bfffffffffeffeffffffff7f7fffeebg23/7g11/",
  "bfffffffff6g46/7g16/3g12/7eg17/7g33/7g13/efefffffeg27/effb7fffbbffffffbfffffffffbbbfff",
  "bfbg25/efeg23/bf3f7fef3fffffffff3ffffe2fffef6g27/efffffff3g17/bffffeag47/bfffeeeffffe6",
  "fffffeg45/effabg10/2b7g17/befffffeffeg38/efffbg10/bg178/7ff7g17/7g20/7f7g25/7g23/7f7f7",
  "fffff77fffffffff7fffffffffefef7fffeg12/bg24/7ffffff7ff7ffffffffefafffeefeg38/7e2g17/7f",
  "fffe7ffeg23/effffff6f7g10/efeg15/e76f7g27/bg17/bg17/eg148/bg47/bg77/bfffffbfffffbg16/e",
  "66f6fffeg22/7f7ffff7f7feg14/7ffffffffe6ff7g19/e67g17/77fff7fffff7ff7g12/effffffffefeef",
  "ffbg19/effbg30/bbg27/bg31/efffefefffffffefffffffefffffeg31/7g12/7fff7g12/7g18/6g21/7f6",
  "eff7g13/"]

/-- Packed bitset 42 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask42 : Nat := sunMask% [
  "g21/77g21/7fffff7ff7ffff7fffffff7ff77fffff77g24/7f77g14/7g11/7ffff7g28/d5g10/7g18/7fff",
  "fdffffffffdff5fffff77fdfff5g17/7g28/dg163/dffffdffffffdfff5g47/7g13/ddfffdg25/dfffdfff",
  "fff7fffdg19/dfdfffffffffdg34/dg13/dffdfffffffffdffdg32/dffffdg43/7f7g29/7g15/7dffff7f7",
  "g10/ddg40/dg11/ddffffffff5ffdfffffffff7fdg20/5g10/dg12/dg10/d5ff5g44/5g18/7f77g14/7f7g",
  "29/7fff7g17/777fffff7g12/7fffff7ff7g17/7ff7g499/7ffffff75g21/5ff7g14/7f77g20/d7g10/7ff",
  "7g50/7ffffffffdg34/dfffffffdfdfff7g13/dffddfdfff7f5f7fffffffdffffdg44/5f7g27/7f77g18/5",
  "f7ff77ff7g13/ddfffff7fdf5fffffffdffffdg242/5fffff7g15/7fffffff5fffffffffdfdffffff7ffff",
  "7g21/7g13/7ffffdg34/dfffdfffffff7f5g17/dffdffffffff5fdfffffffffdfddffffff7g15/5g65/dg4",
  "9/dfffdg23/7g23/7ffff7g50/7ff7g24/7f7g208/dfff7g20/dg59/dfffddg149/7g12/dg11/7g13/dfff",
  "fdfff5fdg11/dffffff7f7ffffff7g18/7g13/dffffdffff7f7f7ffdffffdfdg149/7fffff7ffdffffffdg",
  "25/7ffffffffdg13/dffffff77g20/dg18/ddffffddfffffdfffffffffdfdg155/dg58/dg11/dfffffdffd",
  "g39/dfdffdffffffdffdg18/7fff77g19/d5f7ffdf7f5fdg10/7dff7fffffffdd7ff5g18/7f77fffffffff",
  "dffff7dd7ff7f5fff5d5ff7dffffdg18/dfffdg20/dg11/dffdg61/ddg10/dfffffffffdg22/777g25/dff",
  "fdg13/dff7g12/7g31/dfffdfdg22/"]

/-- Packed bitset 43 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask43 : Nat := sunMask% [
  "ffffff7g37/7ffffffff7ffff7fffffff7ff77fff7f7g25/7f77g14/7g11/7ffff7g64/bffffffffdfffff",
  "dfffffffffdg16/bg41/bg190/bbg23/7ffdfbdfffffffddg16/7fffdg10/bffffffff7g11/7g202/7g15/",
  "3dffff7f7g11/dg11/bg15/bfffffbg13/bffffdfff77f7ff3g35/7g23/bg11/7ff3g32/bg11/3g11/bff7",
  "fffff77g23/7fff7g13/7ffff7fff7g25/7g12/7fffff7ff7g20/7g11/7g200/bg16/bg31/bg15/bbfffff",
  "bffffbg170/bg23/bg44/1ff3g14/7ff3g14/bfffffdg11/3ff3ff5ff7g44/7ffffffffdfff7ffffffffdf",
  "ffdg17/dfffffffdfdfff5ff7dg13/dfdfff5f5fffffffff5f7f5g75/7fd5g18/5f7fff5g16/ddfffff5g1",
  "1/5g157/dg36/bfffffbfffffbg10/bbffff9fffffffffdg13/5fffdf1g11/bbg10/5fffffffff5f1fffff",
  "37ffff3g21/7g13/3fbf7ffffdfff7g16/9f9dffffffdfffdfffffff7f5fbfdf9g11/9ffdffffffff5g21/",
  "5g41/7g29/7g53/dfffff5fff3g46/b7f7ffbffffff3g10/bg30/bf7g29/7g161/5ffffdg33/bbffffffdf",
  "ff3g20/5fffffdffffdg48/dfff9g150/7g38/dffffdfff5fdg11/dffffff5f7g39/dffffdffffff7ffffd",
  "g13/7g26/7g24/dg10/7df7g19/dffffff7f7f777ff7fffffffffdfffdfddfff7ddg17/3fffff7ffdg23/b",
  "ffffffff7g21/ddfbffff7ffbffffffddg10/dffffbg12/dddbfffddg15/5f5ff7g152/9g58/dbffffdbfd",
  "ffdfffffdffdg15/9fdfffffffffbg10/d9ffffdbfffffdg38/bfffffffd5f7ffdf7f5fdffbfffffff5dff",
  "7fffffff5d3ff1g31/d9fff5df7ff7f3fff5d5ff35ffff7ffffffdg51/dg17/dg37/dfffffdg11/dffffff",
  "fffdfffbfffffbg26/bfffffffdfffffdfff5g13/dff7fffffffffbff3fdg29/dbbfdfdg22/"]

/-- Packed bitset 44 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask44 : Nat := sunMask% [
  "fffffffeeffefff7g26/ee7fffff7ff7feff77fffffffff77fff6f77g26/77g17/7g13/7fffffeg10/bg32",
  "/eg14/9cfffffffdffdffefffffeg23/cg186/3g29/3ff6fffffffebf3g23/7fffbbddffffffdefffcffff",
  "ffff3fbfdf7fdg21/3g17/bfffffffdfdg38/bf9ffff9dfffffffffb9fff9bb9dfdffdg14/bfbg20/dg10/",
  "dffbg15/eg45/7g15/39ffff7f7fffffdfffffdg15/bg17/bg11/3fcffffffff7ff7ff7g23/3ffbfffffff",
  "f7g14/7ffffffffbg11/7ffbg14/3g29/3g11/bfffffffffefff7ffff7g18/7g20/ef7g17/67ffefffffef",
  "eg17/7g20/eg173/dfffdg34/bg14/dfffdg13/cg15/bg19/dffbffffffffdffffdg152/77f7feg24/bffa",
  "g14/7ffffff7f7g15/6fffe0ff3g14/3ff3g25/effffff0ff6g18/dg29/effe7ffffffdfff6fcffffffdff",
  "fdffffeg11/edfffffffdfdfffdff7dg13/dfdfffdf5ffffff7fdg18/df77dg15/7g11/7e7g12/dg14/6ed",
  "5g18/df7fffdff7g14/dfffffdfeg11/effeg151/edg23/bg10/efbg11/bg10/bbffffdffffeg18/9ffffe",
  "9g17/b3ffffdg11/bfffff37ffef2ffefffff7g17/6ffffffee3ebffffffdfefffcg14/9f9dffffffcffed",
  "fffffffff0fbfce8g23/4g21/cg46/5fffff7g10/5ffffffbeffff7ffffdg17/dg25/dfffffffffbffffff",
  "fefeg33/effbg12/bfffffffffbbffffbfbg23/bfefeg23/bfffffeg206/dfff2b7g18/cfffffcffeg54/b",
  "g177/7ff7ffffffdfdffffd7ff5fffff5g14/5f7g44/dffffff7ffffddff5fffffffff7g30/7g24/6fffff",
  "ffff7g15/eeeg10/6f77g25/eeg17/7fffff7ffdff7ff7g17/bffffffffdffffffffdg12/ddffffff77f7g",
  "18/dffffbdddbg15/ddfffffdg167/dfdfffffdg33/bg16/dg20/dg14/d9fdg20/dffffffbg23/77f7g25/",
  "d5f7ffdf7f7fefffeffffffddff7fffffffdc6ff7g36/dfd7ffdf7fffdd4ff6g12/eg28/affffffcefbfff",
  "ffffffeff9eg13/eff9bg42/dg11/dffffefffffefffffffeffdfffffdg32/dfff5feff7g11/7g12/7g37/",
  "dfffffefffffdfffdffffff"]

/-- Packed bitset 45 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask45 : Nat := sunMask% [
  "ffffffffeg17/27f7ffbg11/6fffff7ff3ffff77ffffffff3f7ffff77fffff7bffaffaffffffffaf7fff77",
  "7fffffffffeffffff7f3g11/2ff7f76g10/8ffffbfdfffffffffafeg13/dfefffffbbfffff8cfffffffdfb",
  "9ffdffeffffffdg16/bffdg11/dfbg24/bg147/aag12/95ffffffffeefcff3ff7ffffffffbfbg10/a04fff",
  "fffff7f7ffffbddffffdfffeffcffffffff2fafff2f0fffffffffbbfffffff5ff2fffff6ff6ff2fafffbbf",
  "fffdfcfffbf99ffffffff9g24/b99fffa8dffffaffdfb9ffffa99ffdfddffff99ffffffffbfbffddfcffff",
  "fffff9bfffdfff9fffffffffbfbg16/effff395g11/cg15/7ffffff97g10/effffb9ffff3c7ffffd5fffbb",
  "dg15/bbg16/bg11/3f4ffffbffffbffff3ffbg14/bff7ff3ff3ffffffff7bg11/bf7ffffffff3g11/7ff3g",
  "14/3ffbg14/bffffffffbff3g11/bg13/6ffff7g18/7g10/effffff7ffff7g17/eg11/eg17/76g10/effff",
  "f7g30/8ffdfbfffffffffdfag17/abg10/bbffffffffdg11/dg23/dfb9g20/dfffffdfbg10/bfffffdf5df",
  "dbb95fffffffff3f7ffbf7ffffffffdg23/dbf5fffffffffdfdfffbbg10/9fbffdff5ffffffffd9bfdfdd3",
  "f5ff9ffffddff5g152/eefeff0ffbg17/7ffbffbg14/5ffdfff7f5g15/6ffff0ff0ffeg11/3ff3g14/aefe",
  "ffdg11/1ff1ff6ff6g16/bg27/463g10/6g12/dffff6g10/eedfffffffff4fffffff9fffffffffcfffffdf",
  "ffff5ffffff7ffffff3g15/77dfffffffff6ff4ff7ff7ffffffff667g11/ddffffeg10/ec5ffeffeg14/7f",
  "fffff7g10/eefcfff7f5g14/effeg147/afeff8g17/affeff7ff7ffffffff2affff5bf3fffag10/3bfffff",
  "af3fffffafffag10/4fffff1bg10/aafeffffffff0g11/3fffffaeffff2fefff3fbfffffffff8ef4ff3ff7",
  "ffffffff26bfffff95fff794ffffag11/9dffffffffbe9cffffffff4fafff8fafffffffff9efcffffffff0",
  "g42/eg24/7fffff7fffffbg41/2g10/eg24/2g11/ag15/abg17/bg12/bfffffbfffbbffffffag23/afffef",
  "efffffffffag11/bfffffefffffffag156/dg13/df2f5fffff3g17/5fff3g21/dfffffffafbg223/d57fff",
  "f7ff7ffffffffdffffd7ff5fff7f5fffffffdfffffdff7g21/dffffdf77fffffffffdffffdf7f5ff7ffffd",
  "f7f5ff7f7fffeffeg20/effeg14/777g12/6g16/e7ffffffffeefeffffffff6f67fff77fffffffffeefeff",
  "ffffffeg11/7f7efffbffff7ffdff7ff3fffffffd57fffffffbfffffffff7ffff53f1g13/dfbfffffff3ff",
  "fffffffbf9ffffffffdffbfddbfffffffffddbfffddff9g14/7ff7g152/df9ffdffdg15/bg19/bg11/bffd",
  "bffffdfffffddfdfffbf9g14/d9f9fffffffffbg10/d9fffffbg22/d73bg15/bffbfffffffd467ffdf731f",
  "fffacfffffffd7f7ffdfe67fd0f70ffeffeg26/9afffdf7f7ff3ffffd07f0ffff26g10/dfffff9bg17/bff",
  "fffffff3g12/0effffbffffffffdff03ffff73ffff9bg10/affff72g10/bfefdfff7fffffffff7f7ffffbe",
  "ffafffffaf8dfdbfdffffffffdbffdffbg10/deefffdffd5fff22ffffffffdff5fffffffffbf75fffefdff",
  "ffffffafafffafafffffffffbafdfdf3f5g18/"]

/-- Packed bitset 46 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask46 : Nat := sunMask% [
  "ffffffffeg41/7fffffff77ffffffff7f7fffff7fffffffffeffeffffffffef7fff777g16/7g13/7fffffe",
  "g10/bg32/dffffffffbfffff9cfffffffdffdffdg216/bg24/effff3ff7ffffffffbfbg21/7f7ffffbddg2",
  "0/3fbfff7f5g10/bg10/3fffff7ff7ff7fffffbfffffdfdfffffdfffffffffbg24/b9ffffffdfffffffffb",
  "9ffffbf9ffdg17/bfbg16/bfffdg13/bg24/dg28/7ffffff9g16/b9ffff7f7fffff7fffffdg15/bg17/bg1",
  "1/3fcg14/7g17/bfffff3ff3fffffffffbg13/7ffffffff3g14/bg14/3g29/3g11/bg13/7ffff7g18/7g22",
  "/7g17/eg11/eg17/77g10/eg39/dg11/dg19/abg10/bbg20/dg53/dfbg331/bg14/7ffffff7f5g15/6ffff",
  "4ff2g14/7ff3g32/5ff5ff6ff6g44/d67g10/6g12/dffff6g11/edfffffffffdfffffffdg15/dfffff5fff",
  "fff7g22/77dfffffffff6fffff7g12/67g12/dg15/ed5g20/7ffffff7g34/effeg152/8g17/ag18/bg11/b",
  "g10/3bg13/ag14/4fffff1g14/effffffff0g11/3fffffbfffff2fffff7g11/ceffff7ff7ffffffffb6bff",
  "fff9fffffdcg16/9dfffffffffedfffffffff4fbfffcg12/efeffffffff0g42/eg78/7g10/eg24/bg27/ab",
  "g17/bg12/bfffffffffbfffffffbg23/bfffeg23/bfffffeg180/2fffffff3g21/3g255/d5fffff7ff7fff",
  "fffffdffffd7ffffffff5g13/dff7g21/dfffffff7g14/dffffff7ffffdfff5ff7g48/77g12/6g26/eeg10",
  "/6f77ffff7g10/efeffffffffeg23/7ffdff7ff7fffffffd57fffffffbfffffffff7g21/dfbfffffff7g11",
  "/dffffffffdffbffdg10/dfbfffdg18/7ff7g301/d77g16/bffbfffffffdf67ffdf73fffffbefffffffd7f",
  "7ffffffffd0ff2g33/efffff7ffff3ffffd07f6fffff7g35/bfffffffffbg12/9eg16/9bg39/bg25/effff",
  "ffffaf9fffffdg26/dfefffdffffffff3g11/7fffffffffbff7fffeg16/eg12/afdfdg22/"]

/-- Packed bitset 47 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask47 : Nat := sunMask% [
  "g26/77f7g14/6ffffffff3ffff7fffffffff3f7ffff77ffffffbffeffeg14/777fffffffffeffffff7fbg1",
  "1/3ff7f76g10/bg16/ag15/dfefffffbffffffbg11/bffdg26/bg41/bg147/bg24/eg16/bfbg10/b9fffff",
  "ffff7ffffffbg22/3fbfff3f5fffffffffbbg16/7fffff7g176/eg15/7ffffffd7g15/b9ffff3g13/dg33/",
  "bg13/cffffbg202/7g17/eg11/eg17/7g17/7g30/9g16/eg17/abg10/bbg20/dg25/bdg20/dfffffdg12/b",
  "fffffff7dg58/7g27/bfbfffff7fffffffffbbfdfffbg13/5g161/bg17/7g23/dg26/6ff4g14/bff3g14/a",
  "ffeg14/3ff1ff6ff6g45/67g10/7g12/dffff6g10/eedfffffffffefffffffdg21/7g13/7g27/6ff6g45/e",
  "f5g20/7g17/eefcfffffdg14/eg173/bg18/afffffbfffffbg10/3ffffffag11/eg10/7fffff3g11/bag10",
  "/7g11/3fffffbfffff2g17/aff7g14/2fbg10/7g18/bg21/6fbfffeg11/beg10/6g42/eg24/7g53/7g10/e",
  "g24/7g11/bg16/bg17/bg12/bg10/bg30/bg198/dg17/7g23/dfff3g29/eg226/7g22/dfff5g22/7g29/7g",
  "14/dfff5ff7ffffdg36/effeg14/777g39/eeg10/6f7ffff77g12/effffffffeg11/7g11/7ffdg14/77g17",
  "/7fffff7f7g15/bfffffff3g11/dg11/bfffbfffffffffdfbfffdfff9g14/7ff7g212/bffffdfffffdffff",
  "ffffdg15/bg11/bg10/dffffffbg52/d667ffdf73dffffbg11/7ffdff77fd3ff0ffeffeg26/befffdf7f7f",
  "ffffffd2ff0fffff6g10/dg47/dg62/dg21/effbfffffaf9g15/bg16/deefffdffd5ffff3g11/5ffffffff",
  "fbff7fffffdffffffffafbfffag11/bbfdfdf3f5g18/"]

/-- Packed bitset 48 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask48 : Nat := sunMask% [
  "g26/37f7g14/eg13/77ffffffff3f7ffff77fffff7fffaffag14/7f7fffffffffeffffff7f7g11/3ff7ff6",
  "g10/bg16/ag15/dfefffffbfffffffdg10/bffdg68/bg147/aag23/eg16/bfbg10/b7g16/bffffffdg15/2",
  "fffff2f7fffffffffbbg16/7fffff2g176/eg15/7ffffffdg16/b9ffff3g11/bbdg33/bg13/4g207/7g17/",
  "eg11/eg35/7g47/ag17/ebg10/bg48/9g20/dfffffdg306/7ffbg47/dg20/6ff6g17/3g32/7ff1ff6ff6g4",
  "5/63g10/7g12/dffff6g12/dg17/9g35/bg27/7ff6g45/ef7g20/7g17/eefffff7f7g14/eg150/afeg23/e",
  "g14/eag29/afbfffffafffbg10/6fffff7g11/eafeffffffff6g11/7fffffeeffff7g20/7g14/eg12/7f7g",
  "38/6g18/eg10/6g42/eg24/7fffff7g47/3g10/eg36/bg16/bg17/bg30/bg23/bg198/dg17/dg27/3g21/d",
  "g234/7g22/dfffffffff5g16/7g29/7g14/dfff5ff7ffffdffffff7ffffffffeg39/77g12/eg17/7ffffff",
  "ffeefeffffffff6f7fffff7g12/effffffffeg11/7ffefffbffff7g36/7fffff3g17/bfffffffbg11/9g11",
  "/bg13/dfbfffdg18/7g157/bg41/bg15/bffffdfffffdffdfffffdg15/bfbfffffffffbg10/dffffffbg52",
  "/df67ffdg20/7ffdfe77fd3f72ffeffeg26/bafffdf7f7fffffffd2ff0ffffb7g59/eg59/eg23/eg10/9dg",
  "14/bg17/eefffdffdffff3g12/5fffffffffbf77fffffdffffffffafbfffag11/bbfdfdf3f5g18/"]

/-- Packed bitset 49 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask49 : Nat := sunMask% [
  "g26/7g31/77ffffffff7f7fffff7fffff7ffffffeg14/7f7g18/7g11/6ff7ff6g10/9ffffffdg25/dg14/c",
  "cg13/dffeg38/dg26/bg147/bg13/ddg17/7ffffffffbfbg11/ccffffffff7ffffffffdffffdg15/3fefff",
  "7f4g18/5ffffffff7ff6ffffffffbfffffdfdfffbf99ffffffffbg25/bffffffdg10/bffffff9ffdfdg15/",
  "bfbfffdfdg14/dfffbg34/95g34/dg17/bfffffefffffd7ffffbdg47/cg17/bg14/bfffff3ff3g32/3g29/",
  "bg29/7g11/bg160/dg32/bg86/dg309/bg23/bg14/7ffffffff5g20/5ff2g14/7ff3g32/5ff1ff7ff6g46/",
  "7g51/5fffffffdg15/dfffff5g41/7fffff7g26/dg17/5g20/7g26/dg17/eg152/bg17/bg50/bfffffbg14",
  "/7fffff3g23/7g11/3g11/3fffffbfbg15/3ff7ffffffffbfbg12/7g16/bfffffffffbfbfffffffff7fag2",
  "7/7g121/6g35/eg27/bg41/bfffffffag23/ag41/ag156/dg23/3g278/5fffff7ff7ffffffffdg14/5g13/",
  "dff7g21/dfffffff7g14/dfff5fffffffdffffff7g49/7g12/eg38/7f6fffff7g12/eg32/7ffdff7ff3fff",
  "fffffdffffffffbg14/7g26/3g11/9g11/bffdg10/dfffffdg18/7ff7g154/bg41/bg35/bg68/d7g17/bg1",
  "0/dfffffdg18/7ffffdfff7fd1ff6g41/7ff7ffffd3ff4fffff7g16/bbg17/bg22/eeg16/abg10/bbg10/a",
  "fffffeg14/dg21/eg10/9ffdbfdg32/dffffffff6g11/7fffffffffbf77fffffdffffffffbfag18/dfdfff",
  "5g18/"]

/-- Packed bitset 50 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask50 : Nat := sunMask% [
  "ffffffff7f77fff7g11/7g15/effffff7fffffff66ffffffff777fffef67fef7fffeeffeffffffffefefff",
  "777g16/7g12/66ff6fe6g10/9fffffdg26/cffffffffbfffff8cfffffffdffdffcffeffefffeg19/cffeff",
  "effaefdg174/3g10/dff9ffffffffdf6fffffff7fffffffebffffffb9ffefa8cffffffff777fffbbddfffb",
  "fffebfdfffffffff3faffd774ffdffcffffbfffdfff5ff7fffff3336g14/dfdfffff9bffffffffbfffffff",
  "bbg15/b9ffffbfdfffffffffb9fff9bf9ffdg17/bfbffdfffffffffbfffbfffdfffbfffffffdfb9g21/7fd",
  "fffffffff9bffffbg11/dfffff7f9ffff3f5ffffffff339ffff7e7ff33f6ffbbbdffffffffdfffff33ffff",
  "fffefffffffffbffff5ffffff7ecffffffff77f7ff7ff3g14/bfffff3ff3g32/3g14/bg14/37g17/bffffb",
  "ffbff7bg10/bg13/7ffff7g27/cdfffffff5ffef75g14/cd65ffefffffefedfffffffffdefffff75fffffd",
  "ffdfefffffffffefeg16/7ff3fffff1fd3bfffffffffd0g17/9ffffd7b9ffffb3g15/1ffdfc0af2g14/5ef",
  "5g10/99g11/5ff6ffffd3f9fffag293/77f7g21/7fffffffbg14/7ffffffff5fffffffff7fffff6fffe4ff",
  "2ffeg11/7ff3g11/8g13/effffff5ff5ff6ff6g57/6g12/dfff56g11/edfffffffff57fffff75fffffdfff",
  "ffffffdfffff5ffffff7cfff7g11/7f55ff77g10/6fffff7g26/dg14/6ec5ffeefeg15/eedfff7fffffffc",
  "g11/dffeeffffff7fffeffeg152/bffbg14/ag16/eg11/efbeeffffffff33ffffefeffefbfafffbg10/27e",
  "ffe3f6ffffffbfffffefff7f7ff6bfffffbf6ff3fffffbfffffbfffffbfbg10/effffbg11/bfffffff9fff",
  "ff8cg14/9f9dffffffffbe9fffffffffceefffbffffffffdfffefeffffffffcg42/eg15/eg14/d5g10/dff",
  "ffff9feg26/4ffeffa8fefefcg16/0fffffag27/aeg30/ag11/bfffbfag23/ag11/bg21/efbg15/9fffff3",
  "g10/d5bffffbg10/cffffff7g18/bfffe2ag10/bg11/6eg15/cfaffffbbfffeeefffd0fffff6g55/9ffff2",
  "f7g39/7fdg10/effffag11/ag12/bg150/bg19/d02ffff3ff3ffffffffbffffd7fbffff3f5g13/d4f7g21/",
  "ceb9ff676ffdffa9fdfbfffdf3f5ffeafffdf335ff7ff7fff7f7g29/7g23/6fffffffff7g15/eeeg10/666",
  "7fff77fffffeefefefefffffffeeeg16/7fffff7ff5ff7ff3fffffffddbfffffffbfffffffddffffffbg15",
  "/dfbg19/9g11/9g11/9fdfbfdfdfbffffdg11/7ff7g146/7fffff7fbfff7bbg17/bffffffffeffffff7bbf",
  "fffeg10/7bbffeffffffeefffeebbg15/6feffeffeffffeg11/affff7bbg20/d73bg15/bfb3fffffffdfff",
  "ffdf73ffefaaefffffffd7f7ffffffffc4ff6g28/aafefaffffd7f7fe6afffd07f6fffff7g13/dff9bffff",
  "fffffaffffffbbfffffffcg11/eff0eg13/eff0bg10/9bg13/eff6ffffffafffbfffdfffffffbg13/effff",
  "f7ffdfdffdffdg26/cdffffdff7ffeff6g11/7g10/7f7fefeg21/cffcdfffefdfdd7f5g18/"]

/-- Packed bitset 51 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask51 : Nat := sunMask% [
  "ffffffff7f77ff77g11/7g15/effffff77ffffff66ffffffff777fff6f67fef7fffeeffeffffffffefefff",
  "777g16/7f7g10/66ff6fe6g10/9fffff9g26/cffffffffbfffff8cfffffffdff9ffcff8ffefffeg19/cffe",
  "ffeffaefdg174/3g10/dfb9ffffffffdf6fffffff7fffffffebffffffb9ffefa8cffffffff777fffbbddff",
  "fbfffebb9fffffffff3f2ffd774ffdffcffffbfffdfff5ff7fffff3336g14/dfdffffb9bffffffffbfffff",
  "bfbbg15/b9ffffbfdfffffffdfb9fff9bf9ffdg17/bfbffdffffffffbbfffbfffdfffbfffffffdfb9g21/7",
  "fdfffffffff9bffffbg11/dfffff7f9ffff3f5ffffffff339ffff7e7ff33f6ffbb9dffffffff9fffff33df",
  "fffffefffffffffbffff5ffffff7c4ffffffff77f3ff3ff3g14/3fffff3ff3ffffffffbg23/3g12/3f3g14",
  "/37g17/bffffbffbff7bg10/bffffff7ffffff7ffff7g27/cdffffdff5ffef75g14/cd65ffefffffefedff",
  "fffffffd6fffff75fffffdffdfefffffffffefeg16/3ff3fffff1fd3bfffffffffd0g17/9ffffd7b9ffffb",
  "3g15/1ff1fc0af2g14/5ef5fffffffdff99g11/5ff6ffffd1b9fffag293/77f7g21/7fffffffbg14/77fff",
  "ffff5fffffffff7fffff6fffe4ff2ffeg11/7ff3g11/8g13/effffff57f5ff6ff6g16/dg40/6g12/dfff56",
  "g11/edfffffffff57fffff75fffffdfffffffffdfffff5ffffff74fff7g11/7f55ff77g10/6fffff7g26/d",
  "g14/6e45ffeefeg15/eedfff7fffffffcg11/dffeeffffff7fffeff6g152/bff3g14/ag16/eg11/efbeeff",
  "ffffff33ffffefeffef3fafffbg10/276ffe3f6ffffffbfffffefff7f7ff6bfffffbf6ff3fffffbfffffbf",
  "ffffbfbg10/effffbg11/bfffffff9fffff8cg14/9f9dffffffffbe9fffffffffceefffbffffffffdfffef",
  "effffffffcg42/eg15/eg14/55g10/dffffff9feg26/4ffeff88fefefcg16/0fffffag27/aeg30/affffff",
  "fffbfbfffbfag23/ag11/bg21/afbg15/1fffff3g10/d1bffff3g10/cffffff7bg15/dfbfffe2ag10/bg11",
  "/6eg15/cfaffffbbfffeeefffd0fffff6g55/9ffff2f7g39/7f1g10/effffag11/ag12/bg150/bg19/d02f",
  "fff3ff3ffffffffbffffd7fbffff3f5g13/d0f7g21/8eb9ff676ffdffa9fdfbfffdf3f1ff6afffdf335ff3",
  "fb7fff7f7g29/7g23/6fffffffff7g15/eeeg10/6667fff77fffffeefefefefffffffe6eg16/7fffff7ff5",
  "ff7ff3fffffffddbfffffffbfffffffddffffffbfffffffdfffffffdfbg17/bf9g11/9g11/9fdfbfdfdfbf",
  "fffdg11/7ff7g146/7fffff7fbfff7bbg17/bffffffffeffffff7bbffffeg10/7bbffeffffffeafffeebbg",
  "15/6feffeffeffffeg11/affff7bbg20/d73bg15/bfb3fffffffdfffffdf33ffefaaefffffffd7f7ffffff",
  "ffc4ff6g28/aafcfaffffd7f7fe6afffd07f6fffff7g10/7bfdff9bfffffffffaffffffbbfffffffcg11/e",
  "ff0eg13/cff0bg10/9bg13/efb6ffffffafffbfffdfffffffbg13/efffff7ffdf5ffdffdg26/cdffffdff5",
  "ffeff67g10/7fffffffffd7f7fefeg21/cffcdfffefdfdd7f5g18/"]

/-- Packed bitset 52 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask52 : Nat := sunMask% [
  "ffffffff7f7ffff7g27/effffff7fffffff76ffffffff7f7fffef77fef7g16/efffff777g16/7g16/effeg",
  "43/dg14/deg13/dg227/dffdg10/6fffffff7fffffffeg24/7f7fffffddfffffffeffdfffffffff7ffffd7",
  "75ffdffdg12/7ff7g25/dfffffdg42/dg17/dffdg22/dg54/7fdfffffffffdg17/dfffff7ffffff7f7g15/",
  "7f7fff7fffffffdffffffffdfffff77g22/5g23/7ff7g20/7ff7g32/7g29/77g28/7g25/7ffff7g39/ef75",
  "g14/df75ffefffffffedfffffffffdefffff75fffffdg14/efeg27/d7g11/4g17/dffffd7fffffff7g39/5",
  "ef7g10/dg15/6g11/eg350/dg19/eefffffeg40/eg168/7f55ff77g16/7g26/dg14/6fd5ffeeg17/efdg38",
  "/effeg170/eg32/eg38/eg29/eg42/eg30/deg16/ddfffffffffeg10/deg28/dg58/eg14/d7g17/dfeg26/",
  "5ffeg60/eeg130/7g28/effffff7g22/eeg23/6g28/eeeg10/eg60/6f7g41/dg27/eg184/5fffff7g17/7f",
  "fffffff7g13/dff7g27/7f7ffdg15/7g77/6g25/efeg11/677ffff7g20/efeg22/7ff5ff7ff7ffffffffdg",
  "16/ddg83/dg202/eg13/eg15/efffffffefffeg43/eg27/df7g19/7fffffffdfffffdf7fffeg14/7ffffff",
  "ffccg42/7f7fffeg30/dg41/5g17/7g11/dg17/7g36/eg55/eff7g11/7g10/7fffffeg21/eg13/7g20/"]

/-- Packed bitset 53 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask53 : Nat := sunMask% [
  "g15/7g34/7fffffff67ffffffff7f7fffff6ffff7g16/efefff777g16/7g13/7ffeffeg10/bg32/dg14/8c",
  "fffffffdffdffdffeffffffeg19/dffeg183/bg10/dff9ffffffffdf6fffffff7ffffffffbg23/7f7ffffb",
  "ddfffbffffbfdfffffffff7feffd774g14/dffffff7g25/dfffff9bffffffffbg24/bfffffffdfffffffff",
  "b9ffffbf9ffdg22/dg17/dg13/bdg21/7fdfffffffff9fffffbg11/dfffff7g17/3b9ffff7e7ff73f6ffbb",
  "fdffffffffdfffff33g17/bffff5ffffff7ecg14/7g17/bfffff3ff3g32/3g14/bg14/7g29/7g11/bg13/7",
  "ffff7g41/7g15/df65g10/edg16/75g22/eg19/bfffffbfdg44/bg20/dfffbg49/dffdg330/bg14/7fffff",
  "fff5g15/6ffff4ff2ffeg11/7ff7g32/5ff5ffeffeg152/7f7fff77g10/6fffff7g26/dg15/ec5ffeefeg2",
  "1/7g22/eeg10/effeg152/bg17/ag30/bg10/bbg11/bfafffbg10/efffffbg23/ebg10/bfffffbfffffbg1",
  "8/eg16/bg13/8cg16/9dfffffffffe9fffffffffcfeg27/cg42/eg30/d5g17/9g28/5g29/4g33/aeg30/ag",
  "17/ag23/eg33/eg23/3g17/bg36/bfffffag22/6g24/bffffeeffffafffffeg60/2f7g69/ag183/d5fffff",
  "7ff7g14/7ffffffff5g13/dff7g21/dfffff7f7g14/dg11/dff75g41/7g23/6g26/eeg10/6f67ffff7g21/",
  "eg23/7ffdff7ff3fffffffddffffffffbffffffffdffffffbg15/dg21/bg31/dffffffdg210/bg35/bg41/",
  "bfffffbg21/d77bg15/bffbfffffffdfffffdf7ffffffbefffffffd7f7ffffffffd4ff6g38/d7ffff7efff",
  "d07f6g22/9bg17/bg22/0eg16/0bg10/9bg16/6g22/bg13/eg10/dfffffdg26/dfffffdffffffff6g11/7g",
  "10/7fffffeg33/df7g20/"]

/-- Packed bitset 54 in the quad geo8r03neg y certificate. -/
noncomputable def certificateQuadGeo8R03NegYMask54 : Nat := sunMask% [
  "g50/7fffffff67ffffffff7f7fffff6g23/efff7f7g30/effffe6g10/9fffffdg26/dffffffffbfffffccg",
  "13/dffeffffffeg19/dg11/dg174/bg13/dg18/7ffffffffbg13/cfffffffff7f7fffffddg10/dffffffff",
  "f3fafff7f4g21/7ffffffffeg14/dfdfffff9bffffffffbffffffffbg16/bffffffdg10/bffffff9ffdg17",
  "/bfbffdg54/7fdfffffffff9g17/dfffff7fdg15/3fbfffffe7ff7ff7ffbfbdffffffffdfffff3g32/cg14",
  "/7ffbg14/bfffff3ff3g32/3g29/3g29/7g11/bg13/7g32/dg29/dffdg11/dg17/5ffffffffdg495/bg14/",
  "7ffffffff5g20/7ff2g14/7ff3g32/dffdfffff6g98/5fffffffdg21/5g29/7g11/7fffff7g26/dg17/5ff",
  "fffeg17/dg41/eg152/bg17/bg41/3g14/bg14/7fffff3g23/7g11/bg11/bfffffffbg15/bg11/bfffffff",
  "9fffffdcg16/9dffffffffbfdfffffffffdfeg27/dg121/6g35/ag59/eg17/ag23/ag246/7g253/d5fffff",
  "7ff7g14/7ffffffff5g13/dff7g24/dff7f7g26/dfffdg41/7g23/6g38/7f67ffff7g12/eg32/7ffdff7ff",
  "3fffffffddffffffffbffffffffdg44/9g11/bg13/dfffdg23/7g301/d7g17/bg10/dfffffdg18/7g10/d5",
  "g47/7ffffdbg25/9bg17/bg22/cg17/8bg10/9bg16/eg36/eg10/dffdffdg32/dff7fffff6g11/7g48/dg2",
  "4/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g4320/"])
private noncomputable def m2 : Nat := certificateQuadGeo8R03NegYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo8R03NegYMask1
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := (sunMask% ["g4320/"])
private noncomputable def m5 : Nat := certificateQuadGeo8R03NegYMask2
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R03NegYMask3
private noncomputable def m8 : Nat := certificateQuadGeo8R03NegYMask4
private noncomputable def m9 : Nat := certificateQuadGeo8R03NegYMask5
private noncomputable def m10 : Nat := certificateQuadGeo8R03NegYMask6
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := (sunMask% ["g4320/"])
private noncomputable def m13 : Nat := certificateQuadGeo8R03NegYMask7
private noncomputable def m14 : Nat := (sunMask% ["g4320/"])
private noncomputable def m15 : Nat := certificateQuadGeo8R03NegYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo8R03NegYMask9
private noncomputable def m16 : Nat := certificateQuadGeo8R03NegYMask10
private noncomputable def m17 : Nat := certificateQuadGeo8R03NegYMask11
private noncomputable def m18 : Nat := certificateQuadGeo8R03NegYMask12
private noncomputable def m19 : Nat := certificateQuadGeo8R03NegYMask13
private noncomputable def m20 : Nat := certificateQuadGeo8R03NegYMask14
private noncomputable def m21 : Nat := certificateQuadGeo8R03NegYMask15
private noncomputable def m22 : Nat := certificateQuadGeo8R03NegYMask16
private noncomputable def m23 : Nat := certificateQuadGeo8R03NegYMask17
private noncomputable def m24 : Nat := certificateQuadGeo8R03NegYMask18
private noncomputable def m25 : Nat := certificateQuadGeo8R03NegYMask19
private noncomputable def m26 : Nat := certificateQuadGeo8R03NegYMask20
private noncomputable def m27 : Nat := certificateQuadGeo8R03NegYMask21
private noncomputable def m28 : Nat := certificateQuadGeo8R03NegYMask22
private noncomputable def m29 : Nat := certificateQuadGeo8R03NegYMask23
private noncomputable def m30 : Nat := certificateQuadGeo8R03NegYMask24
private noncomputable def m31 : Nat := certificateQuadGeo8R03NegYMask25
private noncomputable def m32 : Nat := certificateQuadGeo8R03NegYMask26
private noncomputable def m33 : Nat := certificateQuadGeo8R03NegYMask27
private noncomputable def m34 : Nat := certificateQuadGeo8R03NegYMask28
private noncomputable def m35 : Nat := certificateQuadGeo8R03NegYMask29
private noncomputable def m36 : Nat := certificateQuadGeo8R03NegYMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo8R03NegYMask31
private noncomputable def m36c450 : Nat := certificateQuadGeo8R03NegYMask32
private noncomputable def m37 : Nat := certificateQuadGeo8R03NegYMask33
private noncomputable def m37c0 : Nat := certificateQuadGeo8R03NegYMask34
private noncomputable def m38 : Nat := certificateQuadGeo8R03NegYMask35
private noncomputable def m39 : Nat := certificateQuadGeo8R03NegYMask36
private noncomputable def m40 : Nat := certificateQuadGeo8R03NegYMask37
private noncomputable def m41 : Nat := certificateQuadGeo8R03NegYMask38
private noncomputable def m42 : Nat := certificateQuadGeo8R03NegYMask39
private noncomputable def m42c0 : Nat := certificateQuadGeo8R03NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo8R03NegYMask41
private noncomputable def m44 : Nat := certificateQuadGeo8R03NegYMask42
private noncomputable def m45 : Nat := certificateQuadGeo8R03NegYMask43
private noncomputable def m46 : Nat := certificateQuadGeo8R03NegYMask44
private noncomputable def m47 : Nat := certificateQuadGeo8R03NegYMask45
private noncomputable def m48 : Nat := certificateQuadGeo8R03NegYMask46
private noncomputable def m49 : Nat := certificateQuadGeo8R03NegYMask47
private noncomputable def m50 : Nat := certificateQuadGeo8R03NegYMask48
private noncomputable def m51 : Nat := certificateQuadGeo8R03NegYMask49
private noncomputable def m52 : Nat := certificateQuadGeo8R03NegYMask50
private noncomputable def m52c0 : Nat := certificateQuadGeo8R03NegYMask51
private noncomputable def m53 : Nat := certificateQuadGeo8R03NegYMask52
private noncomputable def m54 : Nat := certificateQuadGeo8R03NegYMask53
private noncomputable def m55 : Nat := certificateQuadGeo8R03NegYMask54
private noncomputable def m56 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9950]
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -2, 1) (1, 0, 1) c1 =
  m1 := by decide +kernel
private theorem sp1 : fastSparse 24 30 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [49211, 160685, 78774, 78789, 26675, 101, 301757, 78826, 199402, 301598, 208483, 103023, 160726,
    42539, 26920, 49229, 45195, 78920, 242100, 104053, 311020, 125522, 27146, 100811, 34663,
    129705, 64521, 34550, 10402, 42845, 43711, 38864, 34563, 49321, 243488, 38956, 103024, 70208,
    364, 139852, 27311, 78990, 79086, 161227, 208646, 34426, 94063, 27209, 293632, 298993, 272224,
    94588, 109322, 286892, 129166, 222519, 150363, 49385, 53573, 327122, 11777, 27683, 235409,
    314930, 169534, 49666, 189460, 312156, 150653, 108791, 142084, 303817, 205487, 115447, 290982,
    198467, 187736, 39591, 104154, 52719, 11386, 27580, 150842, 53685, 208701, 53811, 63192,
    28205, 260703, 750, 39488, 28259, 52650, 268153, 189525, 150418, 29251, 139899, 312801,
    129983, 193493, 198154, 79982, 36034, 95387, 286836, 35028, 1305, 158037, 195356, 64882,
    101102, 80607, 70982, 53951, 28084, 70956, 150989, 72789, 3720, 68471, 150857, 196112, 28111,
    63319, 49656, 11149, 199246, 70549, 158133, 49958, 115722, 260896, 95497, 1434, 108369, 79960,
    28692, 180444, 170717, 81794, 72802, 178778, 310220, 198366, 223195, 161448, 2216, 107949,
    54472, 256056, 49800, 29847, 163368, 45247, 269905, 229416, 180464, 71579, 71612, 176023,
    365082, 14846, 112682, 14854, 282509, 2084, 350441, 211712, 130453, 227808, 143101, 222267,
    13328, 140270, 147393, 67453, 101935, 14977, 269682, 54983, 80629, 158230, 38121, 29505,
    111365, 280454, 2042, 198555, 14881, 209153, 200220, 2889, 189166, 65304, 55668, 103351,
    107924, 116380, 400352, 109713, 14081, 164148, 217962, 351053, 13275, 250412, 367314, 123362,
    338010, 167362, 317651, 80575, 112533, 158997, 180352, 400377, 299415, 104884, 2831, 236532,
    239783, 243749, 269666, 380994, 40702, 40728, 222869, 130208, 284746, 161951, 96627, 304700,
    284826, 170212, 82500, 95591, 31108, 291009, 229884, 218227, 43148, 239692, 351065, 291653,
    3124, 372252, 55142, 73796, 117053, 84878, 233910, 84889, 113281, 4561, 31455, 167509, 198374,
    85742, 149270, 31523, 369583, 273491, 15680, 18047, 113427, 149300, 40421, 29167, 153492,
    206777, 83972, 178394, 397863, 227828, 294695, 102313, 278233, 261844, 148713, 56192, 132674,
    16145, 162374, 85422, 161037, 29215, 261479, 62521, 101509, 200755, 355350, 271435, 325739,
    127801, 329630, 80869, 217727, 113126, 140679, 176104, 131704, 105413, 262344, 170301, 137147,
    130715, 107392, 95990, 212314, 169987, 170005, 56316, 315074, 16681, 131898, 125898, 109846,
    16711, 170075, 131904, 222965, 300129, 293279, 39802, 101458, 4297, 137275, 44311, 322775,
    311170, 339681, 270205, 65197, 305028, 294804, 153295, 201274, 132003, 212561, 50964, 158769,
    280485, 105658, 17025, 18023, 198252, 53138, 200518, 167219, 273480, 162288, 51043, 286855,
    250700, 51057, 41174, 3413, 193808, 190416, 137476, 335656, 55987, 220187, 304604, 315111,
    167588, 320710, 189923, 261757, 56092, 178168, 341026, 118139, 262206, 304947, 171077, 132560,
    294673, 171238, 331696, 136896, 144461, 84057, 56215, 158838, 67316, 248058, 73975, 51185,
    17604, 126391, 68772, 223485, 30530, 74046, 47152, 30546, 31906, 105246, 85547, 5132, 212704,
    112859, 178232, 226730, 123505, 109815, 256093, 110098, 299506, 360491, 236831, 302171,
    188345, 96877, 97888, 56355, 186420, 190132, 166045, 113221, 140432, 66816, 50953, 136860,
    142384, 46467, 83597, 304831, 206030, 139502, 280507, 15536, 3300, 46506, 294630, 250516,
    189372, 46548, 411339, 131101, 131126, 304539, 113441, 46582, 401990, 200623, 288345, 31821]
private theorem eq2c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [5023, 129364, 137653, 51219, 386178, 220432, 128972, 267223, 74248, 230853, 398491, 177997,
    20584, 355728, 280187, 214204, 361466, 388416, 321195, 74791, 224432, 306071, 162469, 376449,
    248365, 161065, 411346, 357197, 411374, 318154, 88043, 411379, 191702, 99028, 331165, 358332,
    255361, 258721, 275021, 129273, 124140, 327925, 106261, 344979, 323700, 275101, 88273, 20987,
    384899, 338575, 411393, 37024, 75463, 313698, 411421, 7348, 323829, 7365, 321325, 395229,
    21300, 326474, 7554, 7575, 384921, 388042, 202807, 67941, 202842, 356002, 254208, 334390,
    88858, 183454, 332646, 58580, 393154, 69531, 316945, 68936, 7930, 411432, 154662, 275426,
    358525, 326050, 411449, 411466, 326079, 173063, 346394, 37151, 318408, 368776, 33138, 33156,
    210223, 290517, 411481, 183721, 275641, 166611, 154988, 390991, 166184, 250018, 120057,
    376601, 155014, 120074, 219313, 59183, 173246, 411499, 379153, 408345, 89513, 411514, 338953,
    128123, 8049, 410273, 364327, 408567, 51562, 328305, 285596, 155060, 173321, 393515, 350591,
    108154, 183994, 331210, 173487, 369925, 363242, 352966, 411522, 389652, 120475, 283821,
    235091, 367142, 89944, 178591, 326104, 227451, 347355, 324307, 411543, 329799, 166896, 392331,
    411558, 90285, 358612, 297202, 59550, 286416, 342076, 90433, 155563, 59574, 389671, 292729,
    411583, 398382, 259478, 238395, 284002, 402901, 120900, 184267, 358673, 49032, 375016, 286448,
    356360, 267533, 238493, 405147, 168088, 372222, 289519, 343619, 62690, 307247, 411584, 337555,
    210351, 121131, 102788, 99640, 387535, 156040, 219492, 336654, 367257, 370205, 9255, 307366,
    90865, 247788, 411602, 246282, 297485, 232268, 257593, 400276, 33689, 33708, 121357, 174441,
    349737, 321831, 178731, 210450, 219563, 333210, 397250, 264958, 395454, 9549, 121526, 310853,
    42029, 248472, 411620, 400760, 91517, 411644, 314382, 225618, 9774, 297779, 186345, 38713,
    91682, 252192, 318853, 297800, 299793, 385871, 411662, 269364, 381271, 411677, 219627, 411680,
    45086, 342539, 174768, 276873, 146327, 411701, 324563, 253428, 149684, 276939, 121920, 265279,
    326234, 77947, 92176, 368105, 390156, 403074, 292939, 404699, 219790, 225921, 342764, 394074,
    238745, 52032, 411716, 318957, 92357, 400562, 329255, 386951, 78220, 242677, 405286, 342825,
    342847, 188079, 161167, 411728, 160320, 377000, 315492, 292107, 336968, 375209, 411749,
    366634, 277225, 92704, 359515, 204657, 61034, 138364, 291296, 282039, 364342, 411765, 350362,
    52272, 239042, 308356, 138444, 277423, 366861, 351428, 284474, 397397, 138502, 351479, 397490,
    135480, 279548, 303549, 279041, 354616, 343018, 25972, 122555, 389681, 175443, 319202, 374636,
    135730, 330783, 399540, 135792, 63000, 334447, 204956, 246938, 135826, 411781, 355145, 122730,
    389707, 350243, 382638, 391140, 161204, 175532, 411796, 411811, 387108, 350833, 147077, 93806,
    373500, 325620, 205300, 353822, 326362, 175675]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9950]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -4, -1) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9950]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -4, -3) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [0, 93946, 43578, 66782, 157751, 93978, 48454, 63078, 108347, 69620, 48472, 109178, 108279,
    193359, 112106, 140000, 199415, 44613, 10318, 53417, 161297, 69641, 52577, 226452, 512,
    199380, 79099, 94433, 665, 270741, 193483, 94172, 287312, 70043, 222483, 681, 161294, 79565,
    37810, 308875, 11919, 160761, 26877, 186644, 80112, 70360, 903, 94298, 301763, 70328, 37895,
    42675, 161402, 80143, 150464, 42639, 70118, 94510, 293995, 38915, 279277, 35869, 101070,
    150998, 208177, 266597, 64558, 53963, 158001, 35974, 158090, 129990, 281637, 266553, 74280,
    229299, 261018, 125643, 268479, 95403, 112023, 107350, 14115, 10999, 70758, 28079, 96108,
    34882, 270042, 163834, 1621, 95143, 284663, 37978, 12073, 147438, 1233, 243700, 36215, 179327,
    304673, 261335, 95759, 82915, 97553, 176959, 16427, 346181, 35020, 35418, 240980, 254343,
    38967, 53879, 151065, 124921, 112566, 205854, 158956, 200108, 357358, 1962, 111901, 353865,
    314985, 299386, 253912, 169612, 176865, 28849, 13793, 13923, 322224, 187433, 361561, 71360,
    235723, 198535, 239799, 72980, 321362, 127834, 273319, 304309, 220523, 17908, 42830, 54998,
    250354, 137413, 200457, 372524, 85158, 132430, 126046, 137584, 38525, 30517, 84211, 141084,
    64773, 35854, 52885, 80425, 112331, 101629, 303701, 280366, 268134, 38211, 128756, 280891,
    293491, 128778, 206405, 346252, 303985, 294294, 261170, 2149, 242400, 159129, 14999, 228228,
    287890, 261589, 278065, 284754, 73306, 82556, 84577, 217857, 159251, 111637, 116503, 294776,
    116920, 73459, 152444, 311154, 73585, 16806, 53108, 365424, 130911, 180720, 132058, 73824,
    130988, 337622, 46991, 371589, 194254, 152557, 4716, 17076, 167202, 344146, 320180, 38411,
    284901, 316570, 334337, 30265, 83767, 85118, 85795, 69079, 117099, 177471, 291617, 190534,
    144393, 171099, 132595, 36814, 39813, 282598, 223460, 181620, 47144, 262251, 17631, 152048,
    159567, 72729, 346830, 36848, 5254, 161644, 17744, 354836, 361298, 346840, 405330, 74750,
    331494, 411838, 323509, 230985, 74925, 391486, 291087, 411854, 224607, 364516, 341691, 214311,
    358233, 172433, 75203, 177648, 253284, 256792, 400448, 345025, 411856, 21182, 88517, 346635,
    296668, 347065, 119711, 224808, 404405, 257025, 296709, 361760, 257171, 165169, 165219,
    124220, 89340, 260139, 51507, 371211, 389624, 356740, 363143, 411872, 356251, 76139, 178556,
    22649, 89753, 102702, 22718, 215250, 393183, 354570, 411888, 90396, 194915, 128363, 318539,
    194976, 198064, 155806, 9004, 384044, 220300, 199329, 198087, 336602, 314239, 9246, 68038,
    186299, 342364, 165396, 289641, 60344, 197199, 392880, 363870, 276698, 373236, 257663, 100015,
    121730, 259549, 42069, 373291, 44540]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -4, -3) (1, 0, 1) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [9950]
private theorem eq6 : m5 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -8, -5) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [260645, 37541, 34377, 34321, 9989, 48210, 107773, 100771, 293768, 159, 310423, 123087, 34605,
    150385, 39846, 11768, 169405, 78971, 79052, 27439, 364361, 177932, 79150, 298984, 280965,
    26996, 54064, 205694, 114894, 79181, 199367, 70141, 107794, 101006, 1457, 1739, 150518, 54830,
    327190, 211807, 161859, 209106, 101839, 73327, 74398, 365410, 73887, 73933, 85139, 199192,
    107036, 235454, 175748, 142816, 28057, 123173, 125702, 311570, 195655, 123589, 95728, 101765,
    71306, 35579, 206481, 95803, 217997, 319458, 261713, 131319, 222692, 223507, 32649, 352573,
    214368, 126691, 207515, 155162, 225251, 400526, 399146, 59848, 68963, 174224, 404622, 307832]
private theorem eq7 : m5 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -8, -7) (1, 0, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [260645, 35175, 34377, 34321, 63068, 9989, 78850, 198418, 123085, 272007, 34605, 205407, 109194,
    556, 150385, 39846, 11768, 169405, 506, 100759, 364361, 34770, 280965, 177932, 79150, 37577,
    179928, 54059, 27455, 114894, 79181, 107036, 253587, 94693, 70141, 175748, 101006, 260869,
    125762, 101606, 49412, 327190, 211807, 163119, 117481, 15152, 226898, 365410, 270942, 85139,
    127680, 199192, 26837, 26712, 70668, 28057, 125702, 71069, 1672, 205694, 54830, 195655, 69456,
    209106, 255703, 95803, 262321, 44875, 103778, 127287, 319458, 72381, 136836, 198691, 198732,
    4491, 177942, 235563, 261713, 131319, 261864, 85393, 115176, 223507, 32649, 352573, 338407,
    346098, 126691, 120153, 173404, 329786, 198037, 225251, 398572, 400526, 399146, 337745, 59848,
    272065, 361796, 90786, 358879]
private theorem eq8 : m5 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -8, -7) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [260645, 35175, 9989, 157819, 78850, 123085, 34605, 150385, 100759, 179928, 364361, 79150, 556,
    205407, 169405, 78971, 506, 37577, 248853, 95061, 80204, 101106, 34770, 177932, 79181, 107036,
    128644, 35579, 95803, 82180, 528, 157884, 253587, 373542, 142816, 54059, 123173, 260869,
    125762, 205694, 49412, 211807, 163119, 319426, 292446, 15152, 270942, 218447, 199192, 402502,
    71069, 54043, 80146, 357331, 206319, 195655, 302512, 67390, 310196, 280436, 201602, 95728,
    69456, 73220, 44875, 83167, 170309, 319458, 72381, 194147, 136836, 226679, 198611, 198732,
    181462, 31383, 65557, 200416, 200481, 73887, 73933, 177942, 235563, 229792, 15724, 110275,
    261864, 273617, 115176, 113546, 230875, 411919, 292986, 385102, 286096, 345063, 126691,
    365265, 411925, 194845, 329786, 198045, 225251, 302396, 398572, 76325, 264449, 337745, 411937,
    192924, 59848, 361796, 411959, 90786]
private theorem eq9 : m5 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -8, -5) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [111264, 52538, 63078, 93978, 48454, 104077, 108347, 34406, 34711, 248193, 53417, 293750, 78971,
    140000, 108279, 66371, 26877, 34584, 44613, 79052, 26737, 94172, 79060, 64147, 161297, 53480,
    125504, 10610, 115589, 46036, 107783, 94433, 109264, 303826, 109434, 375993, 208676, 115604,
    205634, 161357, 123149, 27439, 70060, 247677, 193359, 293846, 114840, 258486, 205854, 70328,
    252767, 291496, 35869, 161522, 44636, 70593, 12262, 291324, 175788, 80204, 280763, 1635,
    267648, 254343, 52885, 63697, 80425, 12041, 54043, 268134, 82435, 30733, 112566, 147438,
    35521, 300591, 303985, 30870, 149166, 73106, 35389, 142816, 35020, 261018, 39524, 270040,
    70873, 101070, 28375, 268479, 112331, 281637, 284663, 64397, 1233, 222769, 357358, 128644,
    292183, 28849, 13822, 253983, 163172, 72060, 130490, 80820, 167354, 130018, 158665, 125744,
    53963, 34882, 71069, 291513, 28364, 64909, 38211, 166982, 180808, 206319, 111901, 176865,
    346252, 95728, 383517, 14130, 81447, 71434, 371264, 350451, 12560, 280377, 50608, 287890,
    109783, 170309, 365447, 112776, 143291, 50728, 126155, 181380, 198611, 17961, 367371, 167478,
    255836, 38411, 206050, 162348, 162358, 113464, 98303, 288252, 4931, 4949, 273617, 30517,
    152048, 17648, 141084, 310309, 123173, 70685, 158149, 128756, 280891, 81827, 344047, 35500,
    113005, 109506, 304673, 253912, 46378, 340973, 278065, 284754, 168615, 186708, 117543, 195318,
    212488, 15152, 194147, 170828, 304774, 180949, 105006, 116920, 97875, 222938, 50879, 198732,
    18014, 162263, 147751, 41070, 272934, 31355, 65557, 4663, 159423, 17054, 194254, 73887,
    218060, 105104, 179561, 105747, 83767, 189911, 206724, 305043, 85158, 55325, 327313, 144393,
    226712, 200651, 46674, 262251, 256019, 105824, 113546, 159567, 84211, 262404, 5187, 152107,
    303080, 189948, 161644, 118965, 74669, 405330, 362806, 411919, 331494, 292986, 355858, 364210,
    291087, 323522, 224607, 360561, 411978, 364516, 58017, 88669, 7787, 374969, 393140, 357010,
    258876, 292229, 404405, 257025, 401419, 345283, 345338, 22123, 411925, 398974, 165169, 33189,
    214868, 173260, 120132, 249317, 400302, 373665, 385450, 368130, 342734, 280668, 388083,
    385471, 225905, 174998, 406937, 298126, 345766, 392537, 403913, 226053, 60835, 37329, 291171,
    47992, 259039, 92577, 411994, 368241, 412009, 78458, 175149, 324785, 278974, 383388, 111799,
    289815, 381311, 368271, 406371, 388136, 160470, 334160, 165784, 265923, 93214, 175376, 277500,
    141793, 146909, 122685, 226166, 334451, 93482, 298631, 247000, 217301, 298761, 236126, 169381,
    220023, 217364, 412024, 235657, 136141, 176810, 387122, 128463]
private theorem eq10 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -4, -1) (1, 0, 1) c10
  = m10 := by decide +kernel
private noncomputable def c11 : List Nat := [9950]
private theorem eq11 : m10 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -8, -1) (1, 0, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9950]
private theorem eq12 : m10 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -8, -3) (1, 0, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [0, 93946, 78850, 43578, 179928, 222483, 161294, 150464, 37895, 10318, 34605, 34770, 253587,
    95061, 69641, 48506, 506, 27320, 79099, 42784, 80143, 226452, 199380, 112106, 37577, 556,
    80473, 259161, 373542, 70043, 129986, 151065, 115918, 70360, 243700, 158001, 38967, 53879,
    140333, 112023, 36215, 293491, 195655, 175867, 81245, 67390, 163119, 44875, 40919, 218447,
    105144, 132430, 177447, 132556, 132595, 39813, 282598, 38525, 361298, 412038, 74750, 396131,
    159718, 323509, 411854, 111995, 214311, 172433, 296709, 398941, 361760, 365265, 412054,
    260139, 51507, 371211, 194845, 411872, 357621, 356251]
private theorem eq13 : m10 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -8, -3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9950]
private theorem eq14 : m10 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -8, -1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [49211, 69628, 69641, 160685, 48454, 43578, 93978, 34492, 301598, 78850, 27260, 78905, 35175,
    248193, 69824, 69738, 311020, 125532, 100811, 506, 161297, 34663, 69796, 26932, 142047, 79099,
    100759, 298997, 27320, 34567, 94843, 79068, 140000, 34605, 34770, 37577, 64147, 556, 42845,
    69962, 129705, 64513, 108275, 66371, 364, 308875, 663, 43640, 205487, 253587, 94974, 373542,
    179928, 291496, 293833, 280763, 10610, 279261, 186644, 100851, 70118, 308852, 94565, 107188,
    101533, 290008, 43837, 39341, 211495, 11615, 109434, 95497, 158037, 70509, 95061, 160747,
    49412, 64748, 139322, 375422, 80066, 63202, 80473, 903, 268049, 35869, 1364, 1770, 115720,
    49457, 49134, 53963, 54059, 45228, 49647, 49958, 208177, 70758, 129983, 71069, 196112, 112196,
    222532, 150464, 70668, 39515, 96108, 11157, 125762, 95143, 1189, 1233, 70328, 267648, 35854,
    11149, 196111, 1649, 27943, 35020, 254343, 35217, 70714, 101070, 260888, 147430, 150932,
    70685, 140105, 95403, 71008, 80377, 314985, 365082, 71287, 151193, 82180, 107920, 229487,
    109559, 13275, 110074, 143101, 109762, 209229, 185750, 12262, 180464, 158983, 71538, 111367,
    195655, 223208, 12916, 280127, 169666, 169723, 361561, 175883, 267001, 343397, 321362, 178003,
    240971, 351053, 39612, 125817, 80820, 223646, 44852, 284744, 272109, 116688, 357331, 111891,
    292301, 303921, 376033, 176865, 346252, 177252, 163119, 30884, 236532, 239569, 13046, 65304,
    71360, 178832, 198535, 233650, 195867, 198578, 16427, 208936, 54520, 269600, 381004, 150069,
    147627, 48367, 149166, 13298, 63759, 140270, 381186, 67483, 12560, 82476, 266781, 105365,
    72802, 13588, 280891, 344047, 81245, 128778, 206405, 28849, 2691, 13777, 69456, 268302, 96392,
    112433, 96424, 359702, 104708, 209564, 38036, 71445, 242316, 143791, 411219, 83102, 188449,
    212212, 165861, 189765, 17909, 212303, 244046, 212328, 118042, 40271, 181380, 136836, 222938,
    180987, 198732, 17991, 73608, 363927, 46212, 290207, 105045, 125989, 65557, 200457, 72643,
    280518, 98056, 84986, 105696, 378152, 218369, 212752, 206050, 315037, 152687, 291693, 252903,
    166059, 167233, 235563, 83767, 17228, 233668, 85072, 320710, 221439, 162348, 65686, 83939,
    171058, 351022, 140946, 227974, 40438, 83962, 381661, 201431, 65729, 4931, 302657, 218147,
    105171, 139195, 262251, 17631, 152048, 105824, 115176, 181196, 141084, 16310, 117948, 5269,
    206851, 17744, 310309, 179325, 348645, 43972, 67453, 127811, 73220, 218227, 177058, 217997,
    96721, 299506, 117579, 153146, 341116, 15152, 262014, 137199, 229911, 327200, 228397, 170828,
    127305, 304325, 319387, 50776, 96861, 112488, 226679, 55833, 3165, 50805, 126206, 221200,
    102147, 84733, 164621, 236850, 16806, 187792, 346763, 270942, 15349, 125960, 72559, 212569,
    132047, 132058, 268206, 73824, 127120, 113281, 280487, 15494, 181032, 171170, 152530, 73916,
    63415, 304859, 272944, 201740, 320180, 279925, 137461, 250700, 55961, 267109, 250528, 195721,
    193808, 131126, 364401, 295067, 270605, 161469, 164706, 36735, 319419, 85158, 405277, 244127,
    180015, 102251, 166433, 186041, 98277, 123822, 180036, 144393, 181589, 84024, 294709, 267732,
    261864, 31830, 36800, 16111, 3582, 4960, 302549, 250568, 63669, 53185, 348154, 159567, 84211,
    101509, 282477, 50375, 5179, 190564, 138881, 180371, 212207, 169980, 284754, 17877, 277988,
    179092, 242445, 15124, 195318, 84577, 16605, 73375, 127600, 74409, 3100, 343420, 329661,
    188487, 390700, 166381, 55218, 140898, 206724, 46601, 85826, 152043]
private theorem eq15c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [51219, 212704, 361298, 362721, 383130, 405330, 346850, 20778, 162469, 331494, 412067, 20824,
    338395, 367613, 87953, 300964, 411838, 291087, 411978, 412082, 231007, 390583, 198410, 364516,
    358280, 172344, 176888, 191702, 128082, 406732, 164935, 124136, 412102, 258757, 114321,
    286096, 67763, 360600, 296517, 253284, 256792, 404394, 359874, 75512, 253321, 51355, 88517,
    256888, 114376, 258832, 346936, 251958, 168994, 412124, 390026, 334732, 283603, 7763, 412135,
    358498, 252175, 88917, 292229, 379981, 412150, 224808, 224858, 291899, 390647, 358525, 406086,
    374340, 398941, 348019, 318408, 22221, 89166, 165169, 119946, 412054, 166611, 404463, 194845,
    389624, 259313, 412174, 275717, 59161, 192384, 162608, 302785, 374046, 356208, 22576, 8292,
    178542, 173404, 377702, 405348, 316788, 173450, 347292, 106515, 237948, 227414, 339744,
    215250, 167933, 198045, 167948, 412183, 398572, 412195, 354570, 394824, 351293, 215412,
    342032, 339956, 186978, 120790, 347425, 347454, 379245, 114548, 264405, 264467, 340729,
    412210, 289330, 342139, 405133, 343713, 412229, 120968, 203453, 342209, 412247, 9004, 369227,
    370082, 291940, 318604, 334088, 412258, 161713, 289505, 220300, 369093, 41978, 59967, 184402,
    102788, 272065, 412285, 314239, 384691, 334115, 90786, 23694, 358787, 381451, 321093, 9429,
    203827, 177802, 271921, 215886, 348574, 91048, 186299, 384075, 23929, 412295, 165396, 216006,
    291265, 303467, 197172, 362038, 293620, 246351, 60344, 307562, 197199, 99837, 193234, 229202,
    108218, 24212, 412317, 412334, 412342, 24402, 412359, 219583, 9734, 235200, 336829, 370333,
    361169, 186345, 384241, 257714, 47808, 189091, 297804, 165591, 51827, 257737, 412381, 249317,
    24678, 307904, 326217, 302836, 232613, 238561, 100122, 385903, 293392, 146329, 24861, 412398,
    412406, 354280, 134525, 280668, 404699, 412428, 284318, 298017, 317204, 345727, 246653,
    174998, 397346, 25082, 314505, 412434, 216722, 379355, 411716, 138274, 265460, 227614, 350045,
    382451, 243102, 299937, 405286, 122153, 78294, 342825, 240281, 386397, 210517, 25329, 134866,
    252453, 135009, 285361, 378615, 345876, 412449, 258111, 135120, 135138, 405246, 314642,
    246842, 146701, 383388, 269822, 350376, 135259, 25642, 258143, 239042, 234801, 221932, 412476,
    406371, 388136, 160470, 25853, 142621, 321657, 280709, 351458, 412487, 165784, 399490, 175376,
    394138, 258283, 389455, 388149, 175443, 319202, 405632, 267600, 405314, 337079, 279123, 93505,
    298708, 150238, 122797, 61401, 161204, 236126, 169381, 235999, 412497, 233530, 353822, 387130,
    205360, 227797]
private theorem eq15c450 : m15c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [101, 52538, 34406, 78789, 34369, 63078, 49229, 242100, 108347, 78826, 26920, 42539, 161376,
    208476, 104053, 45195, 193324, 53417, 139824, 293750, 68255, 34584, 46036, 512, 243502, 94055,
    94334, 27209, 125504, 528, 108748, 112106, 38915, 103024, 94433, 205389, 43711, 10402, 303751,
    27311, 161227, 128490, 94172, 66886, 26737, 109322, 103149, 11450, 217615, 150250, 293846,
    322435, 150590, 157884, 34695, 115604, 160700, 147419, 287312, 248853, 189460, 115447, 208697,
    150653, 161357, 63192, 12176, 199246, 270042, 281633, 28257, 36032, 27580, 272224, 94508,
    286882, 28364, 291324, 208773, 112499, 124603, 1434, 52885, 49931, 188394, 115918, 42784,
    368873, 301763, 70946, 79978, 100979, 34882, 150842, 1635, 112566, 168500, 70043, 294031,
    80589, 70843, 268479, 112331, 123222, 49597, 268132, 95759, 2831, 164054, 116344, 82991,
    46378, 72060, 130490, 101935, 226861, 271423, 28084, 28375, 200108, 357358, 124638, 128756,
    212172, 82915, 237042, 187433, 103351, 72980, 175822, 236585, 185904, 116727, 301814, 322012,
    167354, 350451, 291587, 123370, 167362, 161953, 262206, 64658, 28079, 290982, 150857, 70593,
    80607, 108369, 260896, 81804, 373830, 253912, 158481, 331617, 35579, 350443, 14046, 199254,
    169733, 196077, 54472, 14115, 152191, 222267, 338010, 239657, 109783, 44875, 278065, 113128,
    171141, 72300, 186708, 84516, 131764, 56316, 131898, 140737, 279642, 322775, 200481, 159423,
    180747, 209256, 55893, 255836, 132219, 132331, 98152, 309180, 85795, 218447, 326878, 171077,
    15982, 200623, 126046, 47134, 98303, 62466, 261464, 55489, 39813, 273617, 98346, 41295,
    181620, 73975, 30517, 126391, 17648, 113546, 220432, 128972, 163651, 152064, 303080, 206221,
    266924, 177317, 180352, 303985, 161448, 220484, 82158, 200220, 284706, 371264, 130018, 269682,
    180844, 300634, 261589, 229884, 72314, 112735, 130715, 107392, 290074, 17896, 212488, 194157,
    95990, 341135, 125882, 126155, 73480, 198611, 300129, 293279, 392843, 50879, 280818, 166045,
    101458, 98035, 167478, 294804, 360519, 365508, 181689, 30139, 400141, 338269, 158769, 84899,
    181058, 194254, 284895, 189372, 142418, 273491, 179561, 335660, 412527, 334201, 46632, 109054,
    171238, 331696, 102313, 136910, 56179, 113487, 322247, 46674, 311682, 103871, 143697, 112859,
    5231, 43338, 189948, 74248, 124572, 412038, 412537, 368669, 6982, 411374, 75203, 88669,
    355976, 207355, 336187, 379128, 51410, 258876, 389509, 154733, 345338, 22123, 398974, 290517,
    412551, 33307, 22423, 102702, 297034, 120475, 120516, 89944, 120551, 228742, 324315, 108644,
    51678, 215490, 76674, 394882, 184248, 412573, 412590, 276245, 184349, 412594, 412614, 307247,
    412631, 156040, 211334, 37292, 9255, 68038, 373175, 203929, 412648, 193078, 334138, 353355,
    371917, 156342, 319866, 329035, 264958, 121558, 340370, 376925, 91682, 134090, 318853, 366511,
    385883, 121811, 134239, 121844, 324584, 356515, 321921, 406937, 124291, 126806, 161167,
    412660, 156991, 134839, 25409, 292107, 142599, 366634, 238921, 411994, 359515, 405003, 412009,
    78458, 315535, 395493, 92790, 412683, 239107, 163691, 343018, 176787, 412697, 204956, 226166,
    279114, 384490, 253530, 398254, 217301, 298741, 391140, 165960, 412713, 394199, 220023,
    359860, 412723, 100607, 308847, 175675]
private theorem eq16 : m15 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -4, -1) (1, 0, 1)
  c16 = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [111264, 34350, 157765, 26675, 78774, 69711, 199402, 26719, 198425, 48506, 277813, 10493, 34460,
    107783, 44613, 94279, 95455, 53581, 205634, 107032, 26877, 150363, 94983, 129166, 409797,
    114840, 79025, 205854, 221065, 52914, 34550, 303826, 49385, 12041, 284635, 11486, 45753,
    29251, 52719, 235427, 123149, 148646, 1305, 291513, 151065, 150866, 109984, 161342, 64397,
    104154, 211712, 253983, 12585, 35389, 142816, 160788, 240980, 286836, 63697, 71579, 169612,
    243650, 82435, 124967, 158665, 147393, 160957, 143291, 288345, 17548, 51212, 94588, 123173,
    80629, 64909, 95414, 49656, 158149, 206319, 310220, 189293, 104677, 211819, 158598, 404887,
    55707, 125744, 137072, 170309, 212314, 40919, 73526, 300498, 193757, 48567, 41070, 305028,
    14491, 250398, 73887, 108447, 3346, 105747, 304539, 261757, 56092, 14652, 261844, 266832,
    118965, 230853, 412741, 224509, 74940, 255361, 338731, 411432, 377367, 203121, 412753, 389309,
    210223, 173116, 8077, 412780, 357621, 301252, 121834, 329197, 373665, 354157, 403074, 371236,
    52032, 336947, 122181, 232923, 135114, 287416, 122685, 406806, 334451, 247000, 34282, 136091,
    93806]
private theorem eq17 : m16 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -8, -1) (1, 0, 1)
  c17 = m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [0, 111264, 93946, 66926, 161294, 199402, 123085, 52577, 34550, 199380, 27459, 26877, 107783,
    44613, 52650, 1305, 70360, 243700, 29251, 11135, 193493, 291513, 151065, 49625, 205854, 3720,
    80143, 10493, 158001, 125643, 80425, 205694, 266553, 293491, 67390, 84481, 73526, 123830,
    132595, 288345, 31821, 85393, 141022, 230853, 102569, 411854, 214311, 411432, 361760, 210223,
    264202, 51507, 296856, 8049, 356251]
private theorem eq18 : m16 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -8, -3) (1, 0, 1)
  c18 = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [93956, 45162, 315674, 93946, 195206, 9989, 66780, 269858, 123085, 103097, 44613, 205407, 66926,
    390, 10493, 260660, 161794, 199380, 109194, 282297, 26877, 26719, 196083, 52719, 52914,
    266456, 272007, 49529, 27146, 771, 279277, 300281, 169592, 277813, 330946, 299057, 125643,
    193493, 266625, 53898, 34550, 148646, 272387, 750, 312801, 64773, 151065, 111864, 11716,
    160877, 199402, 11486, 100874, 322204, 49385, 11135, 240980, 320578, 210959, 150629, 49980,
    42594, 95582, 199878, 35588, 4039, 312156, 158369, 95222, 49625, 95021, 293877, 101629, 27962,
    150447, 327122, 67123, 127544, 304274, 40682, 116770, 147393, 73106, 142987, 310883, 14999,
    190127, 85118, 150726, 49883, 377870, 112525, 80629, 35974, 291512, 150866, 42879, 303701,
    37978, 158956, 70360, 11919, 185729, 36205, 35328, 189293, 14846, 255703, 290868, 159129,
    109713, 14081, 40088, 82435, 13345, 160934, 243817, 84481, 277980, 159223, 273389, 153192,
    112786, 73623, 65576, 261644, 4720, 48931, 190416, 56084, 131273, 291617, 248030, 266832,
    85393, 355351, 214311, 404351, 411432, 320957, 412753, 59096, 51507, 8049, 412785, 194915,
    343265, 219492, 349533, 328760, 384056, 260473, 343651, 165456, 412812, 257663, 225618,
    134120, 329197, 404625, 373665, 354157, 390156, 403074, 150214, 289770, 52032, 336947, 122297,
    232939, 157115, 359088, 279811, 217036, 389530, 329412, 252660, 175493, 217281]
private theorem eq19 : m16 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -8, -3) (1, 0, 1)
  c19 = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [45162, 100625, 93946, 63942, 195206, 157765, 64539, 94371, 66780, 268000, 109170, 69711,
    280299, 123085, 266347, 66926, 195247, 103097, 10493, 69776, 94472, 771, 269858, 198425,
    282297, 109194, 277813, 26719, 114840, 34426, 390, 169592, 45350, 94983, 34726, 95222, 11781,
    52719, 236089, 148646, 11486, 312146, 100874, 95629, 284635, 2104, 11004, 49385, 291513,
    49625, 286836, 210959, 150447, 11716, 178120, 104931, 11135, 39526, 35235, 63267, 150866,
    63697, 161342, 293877, 42879, 27962, 330275, 222633, 299201, 322348, 199878, 35588, 40682,
    124967, 158665, 160934, 278080, 147699, 55356, 277844, 129955, 44600, 49883, 240980, 112525,
    1381, 163837, 261051, 123191, 95414, 36205, 189293, 104670, 211819, 95582, 127544, 2234,
    67016, 101832, 404887, 127848, 72326, 159223, 273389, 153192, 74451, 305028, 65576, 4621,
    261644, 181042, 73887, 4849, 143557, 85118, 299576, 123804, 143610, 282265, 36797, 123830,
    266832, 85393, 38525, 51212, 338192, 140560, 228070, 200704, 223090, 355351, 102569, 412741,
    404351, 365359, 256995, 377367, 58942, 412753, 296856, 76234, 179031, 395421, 411945, 361796,
    411959, 395008, 160067, 260473, 301252, 42108, 377470, 52032, 287416, 217281, 247000]
private theorem eq20 : m16 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -8, -1) (1, 0, 1)
  c20 = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [0, 93946, 101, 78774, 9989, 49229, 242100, 78826, 34377, 26920, 108347, 42539, 199402, 205407,
    269858, 104053, 78789, 63078, 157751, 66926, 161236, 103097, 123085, 103024, 69883, 53417,
    512, 26877, 79150, 42675, 282297, 272224, 109194, 44613, 199367, 199380, 66886, 112110,
    270741, 94172, 52577, 217611, 279277, 314930, 38915, 150385, 115447, 79181, 26837, 27209,
    52783, 189460, 199192, 107036, 528, 161227, 272007, 287312, 70043, 222483, 270042, 166229,
    161294, 312156, 750, 301763, 681, 53951, 193493, 150629, 70360, 11903, 94055, 64558, 125643,
    70946, 124921, 74280, 280965, 177932, 312805, 64773, 299057, 1621, 268479, 205694, 11919,
    255896, 159129, 29251, 240980, 199246, 260869, 124603, 150857, 151065, 37978, 158956, 67390,
    95803, 107350, 14081, 346181, 14115, 70893, 11135, 158001, 101212, 34882, 129990, 28375,
    80607, 112331, 49948, 266597, 29505, 357358, 261323, 253912, 176021, 344097, 14846, 319426,
    95759, 261170, 82110, 2234, 169733, 54476, 71942, 228228, 262344, 170301, 340667, 129215,
    250354, 200481, 167509, 218447, 397865, 226694, 141022, 28057, 294031, 158369, 28084, 53879,
    1434, 195356, 112533, 52885, 61779, 112566, 28257, 79962, 101629, 200108, 81794, 54830,
    252824, 128756, 35328, 101155, 340933, 255703, 2831, 187433, 200220, 127544, 14046, 55668,
    194079, 46442, 14999, 44875, 261589, 140644, 229884, 278065, 176079, 84481, 168615, 83167,
    107392, 95990, 112786, 279642, 300129, 111923, 190132, 311154, 73585, 73623, 300651, 5438,
    65197, 310476, 304831, 206030, 158769, 337622, 46991, 194250, 168625, 113329, 344146, 40360,
    304879, 288355, 284901, 190416, 334337, 15656, 98152, 229792, 85118, 85795, 177429, 138833,
    69079, 229993, 178168, 144299, 271658, 212409, 131273, 262206, 291617, 47134, 132595, 337888,
    392912, 56179, 56215, 39813, 85393, 38525, 30517, 68784, 17648, 220432, 346830, 178232, 5254,
    112876, 230875, 327833, 323509, 411854, 372804, 214311, 372833, 224707, 172433, 253219,
    177648, 411393, 381209, 411856, 21182, 296565, 346098, 251827, 346635, 347065, 411432, 115324,
    411466, 326079, 361760, 365265, 394716, 257171, 51507, 8009, 338943, 328270, 8049, 356251,
    411522, 120475, 400526, 347359, 411888, 215490, 76674, 337745, 398368, 402907, 194915, 37203,
    343265, 286448, 405147, 289488, 192924, 59848, 198087, 361796, 394908, 219492, 367257, 412823,
    68038, 276478, 384056, 203929, 342364, 393995, 207763, 412843, 165456, 264958, 358879, 264987,
    257663, 404606, 91598, 44540, 91682, 114773]
private theorem eq21 : m15 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -4, -3) (1, 0, 1)
  c21 = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [34406, 280299, 26675, 160761, 45195, 109178, 27311, 48472, 139824, 27683, 38848, 26737, 208701,
    248853, 327122, 10402, 43711, 163834, 291324, 193483, 103351, 125504, 34550, 157884, 243488,
    157993, 1305, 158133, 269905, 112023, 27459, 201602, 223195, 161448, 54149, 198555, 235723,
    82991, 273319, 70593, 140333, 80425, 79982, 3720, 128644, 303985, 35579, 400352, 196077,
    130715, 72381, 73526, 73933, 411339, 261695, 15724, 102313, 355350, 230853, 412038, 224432,
    306071, 391486, 327925, 37032, 75463, 400448, 313698, 411421, 411925, 290517, 411481, 283821,
    178591, 324315, 184349, 412614, 411584, 38713]
private theorem eq22 : m21 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -8, -5) (1, 0, 1)
  c22 = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [111287, 34321, 26675, 205389, 160761, 48472, 45195, 43727, 226452, 27311, 27455, 285988,
    364361, 27683, 66782, 94298, 46080, 272387, 208701, 185729, 11716, 193483, 43711, 233640,
    163834, 269905, 104621, 112023, 293995, 261134, 189811, 343427, 85139, 340536, 101006, 35974,
    1672, 158133, 27459, 288021, 211807, 161448, 294294, 2782, 322224, 400352, 117488, 72381,
    4491, 152573, 167202, 15680, 261713, 144461, 105799, 127680, 338407, 327925, 338821, 126691,
    290517, 411481, 89340, 332939, 99492, 346224, 337555, 195072, 336654, 405161, 333066, 360133,
    38713]
private theorem eq23 : m21 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -8, -7) (1, 0, 1)
  c23 = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [111287, 34321, 93956, 205389, 48472, 108748, 205411, 388, 27049, 139824, 272387, 285988, 34838,
    27455, 27683, 42594, 103172, 300281, 150447, 66780, 128490, 10493, 169423, 10402, 111864,
    11716, 185729, 771, 35918, 233640, 35974, 163834, 70850, 79978, 189125, 11575, 331617, 54149,
    82991, 4039, 140836, 117184, 95324, 112525, 1635, 104621, 266487, 27962, 112023, 288021,
    116164, 81989, 96343, 322224, 166336, 343427, 54653, 310501, 159368, 143400, 167172, 280507,
    369353, 304892, 261695, 132219, 110260, 144275, 31749, 123848, 144461, 206223, 404304, 162508,
    412856, 154390, 126691, 290517, 411481, 89340, 22288, 221322, 382178, 99492, 412874, 346224,
    195072, 405161, 333060]
private theorem eq24 : m21 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -8, -7) (1, 0, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [34406, 93956, 205411, 285988, 205389, 45195, 94334, 193324, 108748, 388, 27311, 103149, 139824,
    195206, 27683, 66780, 272387, 208701, 42594, 293750, 128490, 125504, 34838, 150447, 11575,
    10493, 10402, 771, 35918, 300281, 11716, 185729, 103351, 236585, 43711, 266625, 35974, 196083,
    169592, 70850, 79978, 111864, 291324, 189125, 67123, 201612, 54149, 4039, 157884, 95324,
    112525, 233640, 95222, 70843, 1635, 70593, 104621, 27962, 373830, 96343, 35545, 2079, 331617,
    82991, 273389, 159368, 143400, 167172, 304892, 261695, 132219, 144275, 123848, 206221, 412891,
    404304, 404347, 412856, 154390, 290517, 264202, 22288, 324315, 412614, 195072, 260473]
private theorem eq25 : m21 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -8, -5) (1, 0, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [37505, 26614, 315674, 93946, 93956, 195206, 66780, 9989, 78789, 34377, 10211, 63078, 260660,
    242100, 108347, 269858, 205411, 205407, 26920, 42539, 104053, 66926, 108748, 79181, 69725,
    53417, 123085, 512, 161794, 205389, 103097, 270371, 199367, 45737, 38915, 169423, 303751,
    38835, 388, 94340, 282297, 66886, 42675, 27292, 109194, 26877, 272007, 157856, 115618, 128490,
    270741, 115604, 221353, 150489, 79051, 45784, 150385, 644, 79588, 217611, 220754, 34838,
    279277, 293846, 103149, 42594, 11454, 70165, 186663, 109366, 39223, 272387, 196083, 111864,
    208712, 11716, 771, 217493, 193493, 150590, 217643, 11575, 279841, 39473, 10493, 10402,
    287312, 266625, 300281, 52671, 70398, 129763, 208476, 528, 34426, 301763, 210930, 64773,
    299057, 112525, 11994, 196138, 180229, 284635, 39168, 189460, 750, 217479, 35918, 377870,
    70843, 210959, 150629, 266487, 70360, 280965, 185729, 312156, 199246, 124603, 35974, 1621,
    151065, 70514, 1635, 61717, 79978, 1706, 158956, 150433, 189125, 166229, 177932, 11919, 54149,
    268173, 159129, 82991, 67016, 11135, 240980, 233640, 125643, 195358, 96143, 169592, 80607,
    188394, 112331, 205694, 70850, 37978, 253912, 186368, 331617, 68677, 116323, 169733, 4039,
    46467, 15380, 248853, 95324, 123182, 108756, 49883, 70920, 158369, 44736, 101212, 34882,
    95222, 261051, 61795, 70593, 267678, 104621, 49980, 266597, 200108, 261323, 158308, 373830,
    211761, 67123, 2079, 82110, 127544, 2234, 95817, 109713, 163368, 140160, 338010, 142987,
    161953, 347848, 73623, 117733, 310472, 159368, 143400, 369353, 291617, 337888, 69431, 153560,
    311682, 29238, 28057, 150726, 28537, 46125, 150866, 123209, 49625, 150998, 95021, 112566,
    101629, 103377, 303701, 27962, 54830, 128756, 43015, 180481, 185889, 35328, 169899, 103612,
    277933, 201612, 163840, 96343, 35545, 95568, 95759, 282509, 261170, 187433, 272474, 169706,
    200245, 54476, 304274, 371566, 272848, 82435, 116770, 147393, 129492, 13345, 244022, 14997,
    262321, 140644, 176079, 84481, 72300, 151627, 294543, 277980, 159223, 273389, 270159, 95990,
    244247, 351919, 112786, 279642, 198611, 340667, 111923, 167478, 4370, 161595, 105589, 229542,
    310501, 31367, 65576, 337622, 108060, 46991, 167172, 4663, 17058, 17076, 180747, 40360,
    304879, 304892, 190416, 335660, 132219, 3458, 98152, 85118, 309180, 144275, 218447, 281629,
    405072, 31749, 123848, 47126, 144410, 322247, 62499, 85393, 209401, 209726, 351960, 132759,
    85547, 383033, 5254, 206223, 195934, 391486, 172326, 372804, 404304, 162508, 404347, 154090,
    224707, 360658, 119838, 186481, 412753, 264202, 22288, 173275, 340209, 347246, 192515, 221322,
    391886, 184072, 99500, 337745, 412874, 194915, 404542, 343265, 405147, 168110, 211334, 195072,
    405161, 68038, 328894, 384056, 405178, 203929, 187664, 184594, 342364, 23967, 260473, 320530,
    412843, 165456, 216067, 405196, 404606, 365231, 349862, 404625, 404728, 371468, 52032, 219866,
    161167, 375209, 366634, 25530, 285922, 405260, 176787, 252660, 357471, 319237, 239285, 175493,
    233334, 234918]
private theorem eq26 : m15 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -4, -3) (1, 0, 1)
  c26 = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [101, 49229, 34406, 199402, 125504, 272224, 161376, 94371, 52577, 139824, 94334, 268000, 27311,
    160877, 199380, 49266, 270042, 53898, 94172, 26719, 124889, 293750, 94055, 68255, 27209, 1595,
    70946, 208697, 94866, 236585, 266347, 199192, 340025, 95621, 52885, 49931, 268479, 115918,
    1672, 67390, 71907, 73106, 123370, 118056, 73585, 200481, 312801, 112499, 112533, 205846,
    128750, 291324, 252824, 36205, 189293, 14846, 404022, 14046, 29711, 14081, 14115, 71942,
    247757, 40108, 164225, 261589, 131898, 181689, 288355, 69079, 181698, 372498, 132595, 126404,
    177648, 411856, 411432, 377367, 328270, 8049, 76674, 289490, 343651, 385818, 340370, 91682,
    150045, 226166]
private theorem eq27 : m26 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -8, -5) (1, 0, 1)
  c27 = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [111287, 10173, 272224, 199402, 161376, 94403, 52577, 199380, 11817, 157751, 124921, 94172,
    160772, 270042, 53898, 248813, 160733, 252756, 27455, 27209, 79529, 64558, 236371, 11903,
    314930, 101109, 280939, 199192, 79114, 163834, 28375, 142188, 158126, 268479, 158405, 1672,
    255896, 73106, 118056, 73585, 304831, 144299, 285988, 103172, 312805, 158001, 112533, 52885,
    280366, 108901, 252824, 116164, 29594, 67390, 186363, 14046, 29711, 14081, 71942, 66454,
    36343, 125235, 164225, 239657, 73393, 131898, 392795, 17972, 73712, 305028, 140836, 15412,
    267085, 266786, 200481, 167509, 241144, 288355, 69079, 229993, 244133, 132622, 97048, 98346,
    56232, 126404, 346830, 177648, 411856, 290517, 8049, 76674, 246125, 289488, 346224, 203975,
    66073, 385818, 121485, 232413, 257663, 232504, 150045, 265619, 301441, 392546, 405303]
private theorem eq28 : m26 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -8, -7) (1, 0, 1)
  c28 = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [111287, 314909, 10173, 94403, 52577, 199380, 11817, 94371, 233544, 268000, 69776, 37629,
    160877, 94172, 48147, 112533, 95621, 220138, 222052, 160733, 252756, 266347, 340025, 68251,
    27209, 64558, 1595, 1298, 286835, 12022, 61731, 11078, 101109, 280939, 262215, 199192, 10478,
    103172, 158126, 268479, 1672, 45406, 70430, 255888, 118056, 73585, 41104, 285988, 79529,
    28494, 158001, 163799, 28375, 205846, 128750, 252824, 36205, 116164, 189293, 67090, 67390,
    186363, 29711, 14081, 247757, 40108, 36343, 292465, 73106, 164225, 290917, 392795, 17972,
    140836, 31459, 241144, 229993, 181698, 372498, 132595, 132622, 97048, 319372, 385424, 56232,
    126404, 346830, 58751, 348371, 276034, 307097, 289490, 404976, 337291, 66073, 385818, 301441,
    392546, 146673, 405303]
private theorem eq29 : m26 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -8, -7) (1, 0, 1)
  c29 = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [34406, 314909, 198425, 125504, 272224, 268000, 199380, 233544, 136211, 94371, 69776, 37629,
    49266, 64581, 160877, 148646, 26719, 195794, 128520, 53898, 27729, 220138, 340025, 100874,
    1298, 95621, 13123, 160733, 68255, 269878, 211445, 1595, 70946, 270042, 158126, 94866, 266347,
    10478, 49931, 268479, 95265, 115918, 1672, 165982, 291324, 45406, 116164, 222633, 118056,
    200481, 11486, 198459, 27926, 28494, 112499, 163799, 61731, 1738, 260896, 252824, 36205,
    189293, 67090, 29711, 247757, 292465, 123370, 186708, 131777, 290917, 280129, 152502, 31459,
    41104, 241144, 181698, 344181, 372498, 319372, 302678, 110343, 126404, 364543, 58751, 377367,
    303099, 276034, 405113, 292901, 371746, 281260, 289490, 377749, 339322, 404976, 337291, 9702,
    278872, 150045, 387056]
private theorem eq30 : m26 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -8, -5) (1, 0, 1)
  c30 = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [100625, 45162, 93946, 52538, 93956, 195206, 34406, 34377, 66780, 9989, 136211, 45737, 269858,
    94371, 242100, 26920, 208476, 42543, 266347, 198425, 104053, 124433, 69776, 38915, 139824,
    123085, 94063, 303751, 103097, 68989, 161794, 390, 125504, 148646, 293750, 108748, 66926,
    109194, 771, 94340, 528, 282297, 10493, 268000, 10402, 205389, 68255, 34426, 128490, 66886,
    79448, 266456, 26719, 243557, 217615, 291003, 100874, 351836, 27926, 112499, 199246, 61731,
    150590, 150489, 42594, 11454, 45784, 34695, 28364, 49931, 103149, 150653, 160877, 220754,
    52719, 52671, 161357, 277813, 79588, 160700, 95222, 95629, 210959, 169592, 11716, 11575,
    45278, 284635, 79770, 94508, 266625, 147419, 268479, 27729, 94866, 70171, 186663, 248853,
    270042, 165982, 291324, 150447, 269958, 148966, 94116, 109366, 11486, 11004, 37697, 80589,
    1595, 320578, 11994, 1635, 136610, 128750, 11919, 185729, 12176, 49887, 125643, 261051,
    127407, 13033, 40088, 104931, 312146, 196012, 1381, 70946, 35974, 291512, 70514, 49625,
    293877, 112566, 70850, 42879, 27962, 95582, 164054, 199878, 2234, 169733, 67016, 44220, 40682,
    130490, 239657, 278080, 11135, 108756, 70920, 240980, 112525, 70843, 150866, 61795, 70593,
    260896, 261323, 330275, 67090, 253912, 125806, 222633, 96343, 211819, 2079, 331617, 404022,
    322348, 127544, 340641, 35588, 199254, 236585, 101832, 301814, 46378, 247757, 140136, 322012,
    169941, 404887, 13345, 123370, 142987, 300634, 72300, 186708, 159223, 273389, 290074, 140737,
    279642, 351929, 152502, 270212, 200481, 180747, 144103, 218447, 326878, 266832, 41295, 69429,
    153552, 228070, 355351, 123182, 158369, 377870, 46125, 267678, 357350, 36205, 259699, 180481,
    169899, 189293, 103604, 72938, 151440, 103642, 282509, 261170, 255703, 169706, 2204, 315714,
    199917, 55668, 175822, 130018, 160934, 180844, 262312, 164483, 44873, 261589, 116858, 72328,
    84516, 15067, 194157, 153196, 341135, 244247, 340993, 128700, 73480, 74451, 198611, 300129,
    31297, 291671, 181462, 15460, 65576, 400141, 338271, 117025, 335628, 261644, 4663, 181042,
    209256, 344146, 177942, 170969, 284895, 351654, 51057, 4849, 212370, 335660, 166393, 132219,
    55288, 412527, 190265, 181698, 344181, 372498, 143610, 83972, 304620, 177473, 322247, 149352,
    248030, 62499, 85393, 110343, 48576, 38544, 113546, 338192, 140560, 412911, 390865, 412038,
    412925, 195934, 228607, 404304, 404351, 364543, 348372, 360658, 377367, 412753, 250003, 59096,
    347939, 192515, 285832, 221322, 406624, 361535, 89944, 128283, 215490, 242271, 405113, 90551,
    110990, 343265, 289490, 184349, 412631, 349529, 9246, 377749, 328894, 347683, 23967, 260473,
    264958, 412812, 412928, 380075, 134090, 297834, 42108, 138933, 387934, 121811, 357315, 377470,
    289728, 412946, 397790, 253462, 404625, 253722, 371468, 308050, 388989, 387973, 52032, 129644,
    232826, 277169, 25409, 122297, 315658, 126847, 61101, 160423, 135362, 373358, 106849, 387056,
    176787, 377202, 279114, 298741, 391140, 129090, 373463, 359860, 169138]
private theorem eq31 : m15 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -4, -1) (1, 0, 1)
  c31 = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [315674, 63942, 101, 157765, 314899, 109170, 69703, 53417, 512, 94334, 128534, 46036, 94472,
    243502, 114840, 103024, 269878, 115604, 293846, 220138, 108347, 322435, 11781, 27580, 45195,
    45350, 157884, 287312, 301763, 49118, 2104, 303138, 277844, 198451, 34734, 100979, 39315,
    236089, 205517, 226861, 45176, 260840, 28474, 49529, 325037, 299201, 103351, 139049, 167354,
    124967, 13315, 200623, 129955, 44736, 163837, 28375, 52885, 63697, 80404, 1759, 49597, 165855,
    43011, 101777, 97558, 128858, 14115, 72060, 371264, 158665, 46868, 277980, 180970, 126155,
    412962, 294804, 73887, 55893, 55356, 405072, 109054, 282265, 36797, 171238, 102313, 274884,
    286728, 365359, 186481, 372032, 280614, 395421, 238467, 396216, 395008, 156121, 203929,
    366511, 238688, 406937, 161167, 60881, 142599, 366634, 163691, 329454]
private theorem eq32 : m31 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -8, -1) (1, 0, 1)
  c32 = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [26614, 315674, 101, 78789, 161376, 49229, 314899, 103024, 53417, 512, 26877, 205407, 38835,
    46036, 26737, 196083, 108347, 27209, 279277, 49266, 34838, 115604, 293846, 64773, 124603,
    63078, 94334, 45350, 157884, 272387, 750, 301763, 322435, 222509, 52914, 272224, 287312,
    189460, 221353, 180229, 70360, 199367, 299057, 195358, 111864, 266597, 158956, 280965, 187433,
    68677, 268173, 103351, 54476, 163368, 147393, 226861, 85118, 100979, 95324, 28057, 34882,
    193493, 28375, 123209, 52885, 95021, 101629, 39168, 200108, 252824, 125717, 43015, 185889,
    35328, 71223, 211761, 272474, 14046, 200245, 290868, 159129, 14115, 71907, 371264, 167354,
    13315, 73106, 338010, 14997, 127848, 140644, 84481, 294543, 277980, 131898, 73494, 50879,
    294804, 167172, 4720, 40360, 405072, 109054, 291617, 200623, 171238, 137572, 311682, 220432,
    172326, 165134, 314136, 194915, 211334, 195072, 264735, 203929, 382311, 161167, 142599,
    366634, 359088, 279811, 163691, 329412, 252660, 226166, 239285]
private theorem eq33 : m31 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -8, -3) (1, 0, 1)
  c33 = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [37505, 26616, 48129, 315674, 314909, 512, 79183, 27292, 26877, 69884, 128534, 222550, 63078,
    108347, 196408, 100674, 160733, 269878, 279277, 64581, 115618, 37629, 42675, 1298, 196083,
    39315, 49266, 45350, 34838, 101212, 80404, 49118, 199367, 272387, 124603, 217643, 292465,
    340025, 287312, 189460, 221353, 193493, 196138, 63697, 111864, 280965, 250634, 211761, 303138,
    290868, 95817, 163368, 13315, 118056, 95324, 28057, 129955, 44736, 63267, 300281, 266487,
    158956, 45406, 165855, 125717, 43015, 185889, 71223, 270799, 185851, 299201, 101777, 187433,
    68677, 159129, 54476, 116727, 29760, 181262, 82435, 147393, 14997, 84481, 294543, 277980,
    29971, 280129, 84679, 15380, 167172, 31459, 41104, 405072, 294925, 36797, 63781, 17475,
    137572, 302678, 132782, 85547, 126404, 270856, 403243, 172326, 165130, 173275, 276034, 194915,
    238467, 371746, 382311, 337291, 320530, 99870, 404687, 405363, 278872, 161167, 366634, 150045,
    405260, 252660, 319237]
private theorem eq34 : m31 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -8, -3) (1, 0, 1)
  c34 = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [267832, 26616, 48129, 100622, 157765, 314899, 69703, 79183, 26877, 111810, 100674, 128534,
    45350, 79575, 10478, 279277, 300186, 64581, 196083, 27580, 94472, 277844, 39315, 127277,
    94334, 157884, 189460, 103191, 34734, 27521, 80404, 129955, 1298, 63697, 1759, 236089, 303138,
    14115, 13315, 217978, 118056, 137283, 260840, 100979, 28474, 44736, 163837, 63267, 123209,
    111864, 165855, 125717, 250634, 325037, 299201, 101777, 68677, 96521, 139049, 290173, 226861,
    46868, 84481, 294543, 290905, 29971, 180970, 280129, 347848, 73494, 84679, 3148, 139466,
    379433, 190409, 15381, 4491, 167172, 31459, 55892, 268693, 304589, 55356, 405072, 274884,
    412539, 172326, 365359, 165130, 276034, 371746, 382311, 405599, 404687, 238688, 406306,
    278872, 142599, 319086, 279811, 285966, 100289]
private theorem eq35 : m31 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -8, -1) (1, 0, 1)
  c35 = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [69645, 45162, 52538, 66314, 63942, 100622, 34377, 157765, 66780, 61557, 310116, 34492, 301594,
    266347, 293750, 114840, 125499, 94279, 69824, 205455, 198425, 311020, 10209, 42845, 39264,
    94433, 68255, 94472, 79060, 267998, 125504, 94063, 69988, 506, 139852, 103024, 94334, 139824,
    142047, 38935, 49321, 277821, 148646, 53645, 254650, 68354, 79260, 115432, 217514, 79311,
    42688, 293184, 199506, 79434, 186644, 228017, 150308, 79448, 34996, 27627, 253587, 351836,
    375977, 11486, 291498, 10648, 79807, 44108, 28474, 49931, 185729, 27729, 235427, 284635,
    136416, 27580, 63726, 11293, 196424, 112047, 54011, 39315, 11775, 37993, 70946, 11994, 1762,
    28364, 95621, 42879, 80473, 319303, 107892, 286026, 70758, 100979, 63267, 127407, 3720, 49597,
    150932, 412977, 79827, 199612, 53684, 129955, 240980, 158395, 80575, 11157, 95222, 115720,
    253611, 198439, 291324, 49393, 247966, 217615, 54059, 112499, 163837, 70624, 12262, 268132,
    303132, 35068, 80589, 140105, 53898, 1381, 63697, 161342, 128750, 64397, 52719, 35028, 136610,
    44600, 39515, 95497, 270040, 147438, 150857, 39144, 123191, 28721, 1621, 147419, 268212,
    197464, 222713, 312870, 13460, 13481, 376055, 54758, 270782, 36205, 46310, 166021, 29597,
    125806, 13822, 284697, 151302, 136672, 39614, 139049, 303169, 341077, 140270, 55707, 12560,
    125828, 105293, 243318, 189615, 14714, 221097, 254895, 260092, 61824, 81671, 124548, 272554,
    266698, 198648, 248877, 30793, 188240, 252804, 194031, 81804, 266924, 128752, 195655, 169899,
    13704, 261335, 300577, 13857, 159087, 211819, 325201, 167028, 400377, 209505, 14048, 158598,
    220804, 147627, 71445, 163564, 143101, 149166, 169941, 261286, 124967, 266781, 160934, 130516,
    397522, 73220, 15021, 72300, 406670, 290074, 290905, 189765, 17909, 143258, 124726, 118005,
    244243, 278153, 149168, 270167, 302171, 73494, 96881, 198611, 50805, 374595, 98035, 379431,
    180747, 63415, 5576, 201740, 108447, 85758, 248644, 268693, 142418, 212370, 370675, 15681,
    152819, 170637, 303960, 64803, 36062, 68560, 35475, 12667, 101723, 165855, 282485, 206319,
    71579, 111367, 310220, 200946, 206333, 221134, 193552, 222633, 2691, 103625, 49754, 2740,
    163119, 151326, 30884, 237042, 169666, 299415, 96424, 236532, 2104, 247155, 169251, 199878,
    151179, 223588, 2234, 284706, 161919, 198533, 400352, 39756, 200260, 14115, 322573, 301814,
    247757, 71421, 83025, 272644, 109559, 140136, 127001, 130490, 130207, 101905, 137054, 127848,
    46868, 281013, 284754, 110106, 299506, 378843, 165861, 113149, 212508, 15172, 243859, 125882,
    56329, 50776, 84655, 140737, 223404, 222938, 131928, 261625, 229075, 300498, 48567, 131969,
    82656, 185999, 310247, 218034, 142384, 291671, 105045, 125989, 248038, 132047, 73846, 181036,
    105677, 159423, 255951, 194254, 15506, 118103, 209647, 166371, 304859, 279925, 51057, 267135,
    30226, 335656, 288120, 375462, 132274, 98136, 235563, 113420, 18064, 266832, 98346, 194321,
    85446, 126399, 338183, 346795, 316730, 123505, 84291, 124572, 228131, 138881, 189323, 220484,
    249739, 185851, 212172, 35588, 199254, 107949, 128858, 40088, 322012, 123362, 160957, 239657,
    291009, 169980, 140658, 137072, 256093, 181354, 105413, 83147, 85641, 130715, 365447, 190372,
    279915, 126155, 412962, 3096, 300129, 241278, 193757, 166045, 130809, 313080, 255772, 48640,
    270212, 239891, 14491, 132058, 206030, 338271, 200481, 4621, 4659, 31458, 131009, 295067,
    149285, 139126, 110260, 162358, 53174, 143591, 281629, 123804, 325802, 401990, 131242, 361439,
    199928]
private theorem eq36c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [327313, 282265, 177473, 341040, 317716, 327338, 261464, 4931, 158834, 55489, 38542, 129364,
    38544, 338192, 305021, 302584, 43316, 163651, 303080, 271435, 179369, 189739, 375667, 381627,
    101832, 74338, 53076, 143340, 273414, 153293, 187800, 301946, 365510, 31367, 65576, 280485,
    139504, 181698, 55356, 29138, 227974, 36793, 98279, 237188, 244153, 205797, 320735, 199975,
    105792, 261866, 233819, 30488, 104720, 5015, 249747, 178800, 223084, 181645, 200755, 5231,
    365535, 413002, 334634, 295107, 367243, 287485, 273828, 262493, 413014, 380316, 391194,
    392198, 18411, 86087, 198393, 44373, 113740, 320225, 405804, 375386, 98604, 177557, 237260,
    392274, 218688, 18620, 241036, 223773, 86407, 105858, 191037, 274113, 213227, 191054, 182114,
    244566, 313281, 268925, 320482, 105921, 355461, 258582, 288564, 413039, 240800, 19021, 220207,
    359726, 335154, 322989, 315192, 413043, 413070, 201894, 413075, 145357, 244757, 376251,
    108503, 6242, 313344, 191081, 86837, 213457, 19283, 194543, 182282, 38589, 413088, 202010,
    142494, 413118, 57077, 413134, 255116, 319675, 269028, 305501, 413139, 320850, 413153, 267383,
    332001, 188717, 390207, 64417, 318016, 254076, 295911, 359921, 57369, 357550, 405841, 333888,
    118676, 57442, 410982, 254089, 202566, 20170, 230714, 283164, 133919, 118824, 253088, 327748,
    323321, 296056, 310844, 396888, 133989, 191470, 371925, 382752, 413175, 6839, 388370, 354797,
    332271, 369794, 278276, 412741, 405330, 20675, 159676, 224391, 412539, 153811, 178018, 196335,
    224538, 412891, 219212, 413199, 306151, 254134, 411374, 384568, 88149, 7069, 75133, 75138,
    88223, 341788, 388510, 75249, 338731, 21477, 332519, 413200, 287134, 395976, 154473, 214510,
    345201, 183481, 275369, 357010, 51420, 316945, 154632, 192154, 292229, 224858, 256995, 264000,
    368733, 390924, 207445, 413227, 183618, 391335, 58821, 37131, 296731, 398941, 413241, 173101,
    348019, 377367, 165134, 318393, 412753, 22221, 380717, 203243, 183721, 33189, 360709, 154922,
    245694, 166147, 154988, 194845, 179756, 347167, 186974, 33307, 89456, 186177, 75853, 257202,
    59234, 408567, 176907, 296964, 313923, 89583, 196356, 231827, 374352, 412780, 178542, 413256,
    357049, 331210, 385752, 360780, 361535, 314034, 76234, 285157, 120516, 242603, 324315, 413271,
    324363, 394832, 186978, 120790, 99544, 398367, 405115, 165281, 53241, 337951, 340731, 349460,
    413284, 259474, 246005, 90573, 186993, 356282, 23353, 23377, 321037, 59666, 219447, 336514,
    76778, 155695, 412243, 372341, 243283, 9004, 411945, 413297, 195008, 184374, 232051, 412614,
    342296, 59876, 347630, 413322, 156055, 203701, 395008, 215837, 23718, 23733, 264714, 207603,
    377757, 215863, 360157, 68051, 307410, 367209, 187589, 349655, 186299, 378605, 121815, 134260,
    134307, 278764, 392121, 227554, 342598, 397790, 92011, 174868, 354280, 329197, 148423, 246580,
    342665, 413333, 404662, 371236, 371782, 375774, 345709, 412428, 225904, 298017, 388989, 25118,
    216722, 285311, 138274, 92357, 317221, 227614, 406306, 336947, 374494, 241040, 226045, 413350,
    360270, 156917, 33813, 156934, 52131, 25286, 386130, 324669, 326407, 188077, 247626, 60872,
    185205, 277210, 318980, 142599, 232921, 360172, 298221, 413374, 413381, 285361, 378615,
    345860, 314634, 405246, 246840, 175149, 265671, 324785, 126847, 66134, 292799, 413395, 138392,
    111787, 138404, 364340, 287416, 411765, 234765, 92915, 160423, 373312, 373333, 287185, 221932,
    384426, 350113, 141770, 160504, 93042, 404780, 146853, 363702, 412487, 239172, 25904, 139267,
    298741, 391140, 161204, 61450, 353650, 372422, 394197, 279163, 136091]
private theorem eq36c450 : m36c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0,
  1) c36c450 = m36c450 := by decide +kernel
private noncomputable def c36c900 : List Nat :=
  [373463, 398271, 233498, 371365, 235657, 138703, 302980, 391169, 176810, 226423, 236036, 387130,
    378722, 363844, 175675, 298882]
private theorem eq36c900 : m36c450 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1,
  0, 1) c36c900 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0, 1)
  ((c36c0 ++ c36c450) ++ c36c900) = m36 := (fastChain (fastChain eq36c0 eq36c450) eq36c900)
private noncomputable def c37c0 : List Nat :=
  [298896, 63078, 48126, 64510, 235252, 63971, 10110, 133, 269587, 268026, 27140, 111810, 260703,
    78894, 10188, 42612, 45178, 48506, 260705, 69711, 100725, 66943, 48823, 268014, 27235, 10469,
    252740, 53417, 297, 78850, 241171, 239539, 208476, 108738, 94371, 38916, 68989, 270372, 63144,
    45195, 78949, 161296, 69935, 556, 38818, 46036, 280299, 157876, 49305, 66342, 64053, 226452,
    140000, 142107, 125619, 27608, 199219, 10657, 210776, 10301, 107794, 266374, 109984, 243502,
    70208, 26719, 39228, 368873, 10610, 11676, 150714, 64040, 375995, 70088, 298967, 286882,
    268066, 68294, 79289, 266404, 310709, 142729, 220138, 378798, 142061, 79470, 303105, 70920,
    209415, 291513, 39404, 150590, 27172, 129441, 196084, 208727, 319315, 290008, 103337, 160788,
    70873, 299077, 36032, 114911, 124543, 108890, 327132, 429, 125148, 70809, 261050, 79536,
    221973, 39452, 11552, 163056, 335514, 150418, 139899, 148967, 79012, 109366, 34734, 28079,
    101081, 95414, 167011, 52644, 43801, 222591, 38958, 150751, 112533, 158133, 284663, 150917,
    369022, 124509, 45975, 127277, 29250, 39526, 1614, 70961, 266653, 71029, 39634, 217568,
    299964, 253912, 13777, 293612, 43114, 209607, 108756, 69440, 150770, 115873, 49625, 101613,
    27521, 95402, 208831, 95526, 299122, 12041, 49980, 11078, 266492, 116629, 127046, 236725,
    252776, 229641, 206357, 376042, 107212, 359702, 2929, 46378, 72060, 261108, 304095, 280377,
    158349, 40830, 117552, 268657, 402662, 300341, 392843, 294804, 132021, 15381, 144079, 74079,
    139034, 142830, 290982, 35076, 28237, 180320, 193873, 70732, 38126, 111859, 158149, 125213,
    218187, 46263, 239614, 29424, 189669, 196583, 206294, 379422, 104670, 116265, 261563, 243714,
    161448, 158525, 209082, 107312, 209092, 272475, 209152, 200236, 175887, 151193, 196539,
    185912, 346180, 217678, 294064, 14952, 48365, 280790, 400903, 167354, 53021, 301824, 116400,
    169967, 272108, 143150, 177058, 16487, 83103, 97771, 273069, 159256, 102092, 17945, 180968,
    170060, 189816, 335609, 293279, 40919, 162219, 212055, 229516, 36533, 30088, 105589, 197659,
    252797, 117808, 229588, 294630, 278028, 369583, 220835, 48309, 132145, 159472, 85780, 164348,
    131178, 229792, 50266, 261757, 131186, 15787, 281068, 405277, 96029, 62389, 17475, 261453,
    325296, 67322, 273617, 152955, 73999, 299301, 131401, 386178, 206199, 166474, 117331, 310309,
    104742, 101207, 11980, 123222, 149923, 2307, 29323, 3775, 223132, 242007, 322548, 217940,
    177317, 71751, 248887, 169635, 3976, 325739, 239783, 291343, 2889, 272779, 103351, 292432,
    210989, 167300, 82280, 82319, 169203, 303643, 50144, 158665, 170746, 286676, 223346, 218240,
    102004, 190070, 82570, 299268, 282651, 170790, 102054, 152334, 123736, 143924, 72399, 194157,
    212315, 337636, 311626, 46454, 188344, 137244, 97888, 56355, 50860, 223032, 166302, 165997,
    116973, 162232, 98015, 337600, 113198, 250479, 161583, 15315, 140432, 339842, 180713, 30109,
    280996, 31383, 30139, 250398, 68720, 212348, 390700, 45544, 212367, 83638, 73887, 200526,
    113385, 142415, 284910, 179561, 364441, 4848, 301975, 309160, 144221, 197515, 143557, 179591,
    159514, 98163, 261740, 4922, 393436, 261773, 186602, 187135, 63770, 178182, 17350, 190524,
    344183, 17388, 109054, 132508, 199940, 124777, 363964, 72674, 51212, 62530, 150114, 206221,
    194358, 153083, 167635, 117359, 244365, 317886, 413410, 218617, 408056, 406856, 218634,
    331753, 355426, 344399, 413433, 413455, 404145, 106050, 249047, 376213, 258595, 413464,
    397728, 191102, 311484, 262988, 317956]
private theorem eq37c0 : m36 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -4, 3) (1, 0, 1)
  c37c0 = m37c0 := by decide +kernel
private noncomputable def c37c450 : List Nat :=
  [413487, 413490, 327571, 413518, 391687, 253076, 305645, 98756, 251312, 331430, 230611, 334486,
    141333, 389423, 413533, 263246, 20248, 87524, 149644, 356968, 255164, 202732, 68877, 359792,
    311781, 383310, 290450, 362823, 176227, 405064, 389258, 168692, 341657, 153884, 188788,
    317141, 234306, 302779, 387755, 293698, 253184, 403292, 296487, 301043, 331171, 256964,
    291852, 7787, 364255, 252122, 7794, 332661, 345266, 178862, 325172, 372958, 224961, 389309,
    404452, 316768, 296867, 311847, 347943, 413545, 385377, 33333, 59283, 357637, 406184, 89827,
    352966, 314050, 302060, 248774, 402884, 162665, 173706, 160014, 59493, 343261, 128307, 385789,
    8707, 357065, 412570, 413556, 241734, 163305, 192784, 169303, 307171, 413581, 270529, 360030,
    413591, 184349, 412594, 293388, 99658, 174130, 186275, 370162, 413610, 328728, 358785, 413631,
    349594, 281874, 90998, 225734, 301252, 406905, 413645, 91888, 412398, 242884, 297920, 397343,
    42210, 42253, 43497, 291445, 406937, 232826, 326256, 391550, 160377, 319017, 249394, 389360,
    78511, 357099, 216987, 48017, 413663, 397397, 146814, 106848, 314737, 165784, 247000, 239370,
    157460, 379397, 353664, 37465, 284574]
private theorem eq37c450 : m37c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -4, 3) (1, 0,
  1) c37c450 = m37 := by decide +kernel
private theorem eq37 : m36 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -4, 3) (1, 0, 1)
  (c37c0 ++ c37c450) = m37 := (fastChain eq37c0 eq37c450)
private noncomputable def c38 : List Nat :=
  [48109, 111264, 69608, 26580, 34397, 44564, 34350, 87, 78965, 111307, 26795, 100625, 103040,
    298916, 103110, 45796, 45765, 10027, 52577, 315974, 27926, 35098, 317546, 53811, 107815,
    139311, 302316, 236089, 26737, 161420, 96125, 64125, 48486, 357144, 255327, 131797, 103863,
    248193, 10340, 161488, 48593, 44679, 42644, 193492, 45377, 271388, 29307, 289942, 70389,
    260165, 268508, 136541, 96219, 81690, 261403, 130018, 49700, 139431, 72164, 269682, 116460,
    217725, 14416, 83123, 126125, 124705, 53108, 4361, 72596, 309116, 73933, 218447, 322631,
    175978, 171044, 117263, 17548, 40462, 186729, 141028, 407676, 305331, 383617, 86755, 400194,
    65923, 63867, 24920, 141494, 285889, 149741, 157036, 246804, 252573, 412713]
private theorem eq38 : m37 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [48109, 34350, 285435, 284592, 109170, 44564, 49229, 69628, 78965, 34695, 111307, 45771, 115604,
    260730, 45796, 104234, 52577, 104294, 330949, 111523, 107132, 139311, 284611, 44736, 1635,
    293924, 69386, 161357, 34406, 248193, 45753, 44679, 27943, 35098, 1233, 169530, 79025, 64621,
    12176, 48593, 1509, 11248, 271388, 299090, 236339, 180271, 70285, 255579, 53811, 127355,
    169461, 287237, 160808, 63317, 11315, 236089, 260165, 196148, 96219, 279311, 72973, 2918,
    291539, 293514, 291555, 82271, 269682, 14416, 83123, 131797, 67034, 125960, 268206, 143500,
    147516, 56092, 26737, 161420, 129975, 42644, 286836, 45377, 70593, 68533, 170103, 136541,
    29410, 199842, 200220, 242333, 261403, 130018, 350451, 291587, 139431, 96721, 218267, 124719,
    270021, 15152, 131898, 16748, 241348, 41070, 236876, 72596, 400141, 4607, 84899, 181058,
    243183, 164407, 117263, 17548, 46674, 113546, 103871, 305331, 222435, 344498, 400194, 65923,
    375897, 328474, 413669, 23168, 23369, 285197, 413691, 241801, 413703, 370987, 380051, 9255,
    90819, 315414, 249346, 141494, 246609, 342825, 149741, 345878, 377814, 413719, 157198, 333505,
    412713, 136203]
private theorem eq39 : m37 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [101, 34350, 315675, 100625, 27034, 69628, 285435, 109170, 26928, 107032, 205389, 34695, 93978,
    34406, 94853, 69796, 293734, 103040, 115604, 26737, 107815, 260730, 373542, 303833, 12176,
    44679, 161357, 248193, 179928, 39205, 44736, 70509, 112016, 109339, 217594, 42539, 128490,
    279858, 79588, 284611, 35217, 1509, 45377, 1635, 317546, 165982, 289967, 280344, 49134,
    104234, 112106, 254332, 381641, 48593, 95143, 70593, 1237, 287988, 169530, 315037, 169461,
    70668, 129975, 70708, 11831, 68522, 61735, 68533, 112566, 280391, 271388, 1759, 195252,
    299090, 236339, 233569, 286897, 243991, 261403, 67034, 125960, 167233, 46674, 260840, 1291,
    150866, 160808, 39872, 279290, 53714, 312115, 11758, 70389, 80996, 124638, 292301, 179325,
    127522, 199842, 299201, 200220, 95902, 130018, 291587, 12585, 72164, 269682, 96721, 243825,
    300106, 186708, 83123, 131797, 3155, 107499, 41070, 212561, 72596, 3232, 400141, 117025,
    335628, 62340, 63434, 346559, 105104, 364401, 294864, 198169, 261797, 346302, 84024, 158852,
    152043, 51219, 103871, 18323, 32053, 213284, 145239, 106089, 375939, 133943, 197287, 364516,
    396956, 404322, 404351, 224762, 183126, 367657, 159819, 183431, 260139, 162624, 23168, 120948,
    382264, 413691, 380051, 9255, 189073, 122062, 342825, 345878, 141682, 370476]
private theorem eq40 : m37 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [69608, 111264, 9975, 315675, 166771, 27034, 285435, 284592, 100625, 87, 44564, 42562, 78801,
    28039, 107815, 45796, 45765, 27926, 104234, 104112, 303833, 103040, 44736, 44679, 35098,
    128490, 79588, 35217, 70708, 45377, 317546, 322451, 302316, 48593, 1509, 300565, 222180, 1237,
    48484, 286897, 13603, 256054, 72164, 181654, 46674, 10340, 161412, 11831, 71079, 1745, 115733,
    64125, 279290, 70389, 236089, 260165, 189624, 80996, 125717, 101728, 364375, 151258, 169177,
    140240, 291587, 12585, 142987, 130244, 217725, 243825, 186708, 83123, 124705, 270021, 131797,
    3155, 67247, 72596, 175978, 83894, 261797, 166451, 117263, 103863, 407676, 305331, 106089,
    126516, 361676, 413742, 197287, 162624, 364327, 231848, 249346, 24920, 246609, 238690, 149741,
    345878, 252573, 141682]
private theorem eq41 : m37 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42c0 : List Nat :=
  [34350, 93978, 298896, 101, 63078, 69628, 285435, 34406, 63971, 109170, 269591, 34695, 69711,
    45176, 34663, 27235, 248193, 270372, 26928, 208476, 128490, 78850, 297, 42539, 94843, 53417,
    69796, 53396, 45195, 48506, 112106, 26737, 298997, 556, 78949, 205389, 26719, 46036, 104053,
    280299, 49305, 140000, 293846, 12176, 10657, 94853, 39404, 243502, 179928, 248853, 115604,
    36032, 199219, 39228, 368873, 10610, 28606, 289967, 361398, 299033, 142107, 109984, 208773,
    150590, 161357, 70003, 303105, 373542, 28079, 147154, 160747, 49134, 104234, 157884, 286882,
    70668, 150917, 327132, 10402, 375993, 11676, 291513, 1635, 79536, 195252, 114920, 165982,
    49457, 903, 284611, 68533, 301791, 11552, 115850, 53714, 299090, 169534, 381641, 267648,
    254343, 39526, 95114, 1509, 150866, 63319, 12041, 266492, 39452, 43801, 34726, 53963, 115873,
    95143, 112566, 95414, 160808, 312115, 253983, 11149, 129975, 35217, 71069, 70873, 268479,
    271388, 236339, 348771, 163988, 261104, 12585, 212488, 261757, 70685, 1291, 27943, 49627,
    1189, 1237, 221445, 46771, 180464, 124638, 178821, 253912, 199842, 248887, 299201, 178120,
    200220, 361561, 103351, 343397, 16427, 46378, 150071, 72060, 53021, 350451, 67483, 291587,
    167362, 130576, 112749, 268657, 126262, 117808, 278024, 315037, 273617, 113546, 310309, 28084,
    63202, 158149, 196148, 97367, 29410, 81057, 143027, 344047, 111891, 292301, 81245, 128778,
    189293, 104670, 169612, 365082, 303985, 161448, 107212, 168500, 185912, 371264, 152191,
    167354, 158665, 180844, 218240, 143798, 96721, 72314, 83116, 117640, 97771, 195318, 299268,
    131797, 15152, 194157, 159256, 212315, 147699, 53069, 40211, 131906, 3155, 293279, 40919,
    392843, 343420, 41070, 294804, 188487, 4377, 346763, 125960, 65557, 250398, 159397, 84899,
    84968, 48309, 179561, 364441, 4848, 164348, 143557, 131178, 50270, 38463, 405277, 96029,
    164407, 84024, 17548, 46674, 158852, 96078, 45599, 270968, 51212, 103871, 206221, 28237,
    35235, 79978, 185750, 180396, 46263, 299164, 228326, 130411, 128644, 322548, 177317, 223208,
    104869, 3954, 71751, 325739, 54367, 2831, 166316, 359702, 71360, 81415, 14107, 43073, 261403,
    48367, 280798, 242338, 80820, 130018, 280377, 269682, 177058, 254957, 137094, 278065, 186708,
    212212, 212303, 72399, 170828, 198604, 180968, 46454, 340993, 74409, 181380, 102147, 65490,
    65173, 41036, 140432, 290207, 125918, 280996, 212569, 31383, 30139, 400141, 268206, 117025,
    181058, 212367, 73887, 200526, 62340, 144221, 147527, 261740, 206724, 249788, 181539, 190524,
    344183, 109054, 200623, 47134, 294703, 322671, 229625, 363943, 5109, 5619, 5187, 152064,
    317886, 413410, 368329, 218617, 250852, 36902, 32053, 355426, 368849, 351755, 413750, 86506,
    413768, 230451, 106089, 413790, 375939, 244790, 86800, 311484, 344498, 288738, 148225, 65923,
    141333, 20248, 194605, 196875, 255164, 311781, 74601, 374755, 412038, 290450, 353984, 168692,
    74925, 332382, 341657, 313552, 362856, 317141, 364516, 318154, 234306, 154039, 253184, 365359,
    258721, 224762, 367657, 331171, 88669, 251958, 412124, 256964, 336187, 374953, 224808, 119749,
    365145, 389309, 75796, 347943, 162624, 385377, 59283, 173349, 188191, 89944, 89981, 179031,
    173660, 173706, 108644, 343261, 59648, 357065, 163305, 413691, 23546, 413581, 413703, 413797,
    199329, 47675, 219492, 370987, 411959, 361008, 9255, 276446, 373175, 207690, 228808, 134090,
    301252, 412398, 408211, 397343, 336865, 363530, 238688, 317204, 406937, 413814, 232826,
    342825, 366587, 413837]
private theorem eq42c0 : m36 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -4, 1) (1, 0, 1)
  c42c0 = m42c0 := by decide +kernel
private noncomputable def c42c450 : List Nat :=
  [138313, 259039, 345878, 377814, 395493, 61034, 301465, 383388, 25642, 412683, 360277, 146814,
    165784, 247000, 412713, 359860, 147077, 285971, 413851, 410794, 93806, 100607, 284574]
private theorem eq42c450 : m42c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -4, 1) (1, 0,
  1) c42c450 = m42 := by decide +kernel
private theorem eq42 : m36 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -4, 1) (1, 0, 1)
  (c42c0 ++ c42c450) = m42 := (fastChain eq42c0 eq42c450)
private noncomputable def c43 : List Nat :=
  [48109, 48126, 235252, 10110, 107032, 48823, 241171, 94371, 64040, 38818, 239539, 10469, 161297,
    226452, 107172, 150284, 210776, 10301, 111307, 27612, 64053, 272224, 104294, 148967, 103337,
    298967, 167011, 220138, 158075, 142061, 79025, 79293, 160788, 1173, 299077, 44799, 221973,
    235137, 53811, 127355, 66342, 45753, 139032, 80629, 293924, 114911, 369022, 124509, 217594,
    236089, 429, 169461, 142830, 286836, 39634, 193483, 217568, 299964, 170103, 43114, 35389,
    129441, 29250, 150714, 34882, 150770, 101081, 70732, 150756, 284663, 299122, 222591, 149923,
    322469, 96219, 189339, 272779, 2929, 116400, 137026, 270021, 300341, 186420, 36533, 144079,
    143500, 197515, 159514, 15787, 56092, 179124, 166474, 117331, 104742, 35020, 287237, 1614,
    261050, 45377, 193873, 95402, 158133, 28692, 123222, 111859, 125213, 2307, 239614, 136541,
    29424, 189669, 196583, 136652, 360403, 169635, 3976, 198555, 200236, 2889, 2918, 117975, 2984,
    167300, 346180, 82280, 400903, 50144, 163408, 304095, 158349, 14416, 217857, 143924, 279359,
    95990, 337636, 311626, 272934, 15381, 41077, 252797, 113281, 301975, 304539, 186602, 187135,
    102257, 346302, 261453, 31821, 144484, 72674, 299301, 158887, 194358, 223522, 244365, 372623,
    106050, 86695, 413464, 327571, 311307, 413533, 202732, 352966, 219426, 283880, 248774, 413669,
    297200, 347454, 285197, 169303, 174034, 257447, 174130, 203809, 328894, 225734, 406905, 42252,
    249394, 135259, 157198, 413663, 406371, 239370, 379397, 136150, 136203, 413859]
private theorem eq43 : m42 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [49211, 111264, 235252, 78789, 160685, 199402, 78826, 125532, 79099, 48454, 26675, 10493, 512,
    37577, 100811, 107032, 100759, 27209, 287316, 210776, 94172, 161297, 79416, 280763, 45753,
    205854, 161227, 303826, 260888, 375422, 34550, 10291, 29251, 1305, 111859, 27956, 35389,
    272224, 150284, 142816, 80339, 1364, 35098, 196112, 52885, 198154, 299077, 208177, 223239,
    50144, 206050, 206851, 136324, 35020, 160788, 123173, 80629, 34882, 101070, 286836, 49958,
    49656, 357358, 72802, 179325, 28849, 13777, 107312, 351053, 73028, 140608, 116400, 63759,
    222267, 127811, 113126, 143291, 50879, 186420, 162263, 55893, 206033, 137461, 364401, 252903,
    304539, 56092, 341034, 15982, 143646, 363964, 250568, 262251, 17631, 340067, 112859, 74248,
    361298, 162469, 331494, 358332, 106327, 413875, 192099, 346394, 318408, 44483, 120132, 357621,
    297800, 238561, 121844, 400302, 308078, 253480, 405286, 161167, 249394, 92790, 413663, 406371,
    205174, 353822, 413859]
private theorem eq44 : m42 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [49211, 100625, 43578, 160685, 48454, 268000, 260705, 107032, 125532, 108748, 27209, 512, 79099,
    10493, 94371, 45350, 195247, 27260, 161227, 100759, 109194, 37577, 193324, 35175, 282297,
    161297, 269878, 528, 771, 186663, 78905, 100811, 308852, 301763, 260840, 44736, 280344, 66886,
    34567, 287312, 279858, 10301, 198451, 199246, 150447, 150464, 205644, 280763, 49883, 70714,
    260888, 27962, 112221, 236089, 110074, 139032, 29250, 150714, 112525, 209415, 101070, 70509,
    28375, 125770, 286836, 293877, 193483, 375422, 80066, 259699, 252780, 180481, 330275, 125982,
    209256, 84986, 85393, 312146, 35020, 1595, 266625, 261051, 1759, 72802, 179325, 206405, 28849,
    55668, 222267, 404887, 67453, 127811, 159221, 179092, 123736, 73375, 228397, 131898, 189816,
    74451, 50879, 68715, 206628, 272934, 83597, 144079, 113289, 55893, 272944, 196224, 137461,
    206050, 364401, 143610, 140946, 69429, 250568, 262251, 228066, 282477, 20778, 331494, 404322,
    404351, 311849, 412183, 283880, 406655, 347454, 379245, 271196, 395421, 102788, 412285,
    215816, 362022, 91048, 203929, 297800, 387934, 238561, 121844, 134525, 122062, 243088, 161167,
    25409, 141682, 61101, 149878, 136203]
private theorem eq45 : m42 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [315675, 48126, 100625, 48454, 111810, 235252, 27034, 107032, 268000, 260705, 241171, 10493,
    108738, 94371, 293734, 68989, 69935, 45350, 10469, 37577, 239539, 1759, 27260, 282297, 38818,
    100811, 64040, 125148, 260888, 78905, 35175, 44736, 10301, 107815, 64053, 160788, 220138,
    254332, 109366, 308852, 236089, 235137, 79289, 279858, 79588, 298967, 299077, 80404, 221973,
    45975, 280344, 29250, 150770, 68522, 95403, 111859, 208727, 124509, 112221, 286897, 39205,
    312146, 260840, 142830, 108756, 1595, 1614, 70714, 70509, 27521, 70732, 125213, 205644,
    222591, 127277, 80066, 29424, 252780, 217940, 107312, 272475, 189339, 104899, 116400, 144079,
    63434, 144324, 85393, 17631, 139034, 104742, 80339, 150714, 101207, 290982, 11980, 261051,
    193873, 319315, 39430, 149923, 116629, 80996, 239614, 95704, 189669, 179325, 206357, 330275,
    127522, 13777, 2889, 201080, 167300, 95902, 163408, 72164, 304095, 158349, 40830, 193729,
    107392, 84577, 217856, 143924, 279359, 239708, 189816, 242372, 74451, 68715, 15381, 252797,
    220835, 137461, 364401, 301975, 179591, 15670, 15751, 393436, 341034, 62389, 17350, 17388,
    346302, 132508, 363964, 152043, 51219, 179124, 167635, 145239, 327571, 148214, 334486, 383740,
    323231, 133943, 362749, 362823, 405064, 331494, 404322, 404351, 172423, 293698, 183126,
    159819, 404961, 372958, 296867, 33383, 357637, 376707, 352962, 283880, 406655, 347454, 413891,
    413558, 360030, 102788, 174130, 362022, 328894, 203882, 91048, 225734, 387934, 406905, 238561,
    91888, 122062, 326483, 249394, 141682, 61101, 285966, 314737]
private theorem eq46 : m42 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [267832, 34317, 93978, 69628, 100625, 48454, 268000, 27032, 285433, 124433, 34695, 10493, 45784,
    107032, 108748, 69776, 128490, 34663, 94843, 34406, 78905, 208476, 42543, 111810, 260705,
    69796, 10275, 26932, 27235, 94340, 69703, 35175, 100759, 42612, 314899, 129705, 205389,
    303751, 53396, 45350, 94371, 27260, 78850, 297, 10119, 68989, 100811, 64521, 282297, 69931,
    104053, 390, 128534, 112106, 45737, 189250, 94853, 100861, 10610, 27926, 220138, 293734,
    94116, 208773, 150590, 248853, 12176, 44736, 267678, 43837, 108293, 142107, 179928, 373542,
    79588, 312146, 308852, 1759, 49134, 161357, 279858, 109366, 169594, 269958, 268042, 198451,
    284611, 70668, 1635, 280344, 150574, 112221, 10989, 11716, 299090, 903, 66950, 70509, 150917,
    236089, 34734, 267648, 29250, 261051, 193887, 268479, 79536, 260888, 236317, 150447, 11575,
    222591, 80066, 39205, 61731, 37910, 165982, 312115, 127277, 375422, 260840, 11676, 39526,
    35217, 61795, 112566, 125213, 301791, 53714, 315037, 365473, 136324, 35021, 108756, 49887,
    35235, 49625, 80404, 70732, 71008, 185750, 1237, 365082, 72938, 68677, 2874, 303148, 361561,
    343397, 38361, 217978, 300462, 340993, 280129, 125960, 278028, 364401, 123182, 129983, 1595,
    46125, 266625, 70714, 125770, 150866, 160808, 71079, 39871, 39872, 39430, 46133, 193947,
    29424, 228326, 286897, 259699, 292301, 128778, 28849, 103642, 331617, 299201, 404022, 239569,
    200220, 233650, 13143, 379775, 229337, 170180, 150069, 125817, 110068, 404887, 13345, 67453,
    54963, 67483, 116429, 12585, 72164, 304095, 159221, 73375, 228397, 96861, 242372, 84679,
    84699, 55833, 3155, 68715, 188487, 125982, 30139, 144079, 3255, 4685, 181042, 31491, 229588,
    147800, 364441, 132145, 209678, 412527, 28079, 70920, 95143, 158097, 80377, 27521, 70593,
    95403, 70850, 2307, 105314, 312627, 95704, 29410, 294144, 314950, 189669, 197564, 247114,
    81097, 125717, 111891, 250634, 180481, 179325, 330275, 253912, 3954, 101777, 97558, 164054,
    169706, 13046, 311131, 46362, 55668, 71360, 178832, 46378, 95902, 43081, 14950, 48367, 167354,
    130018, 163408, 291587, 127811, 131577, 193706, 212207, 177058, 96721, 186708, 107392, 83270,
    84577, 16613, 72399, 194157, 153196, 212315, 212328, 74409, 181380, 74451, 392843, 55038,
    102147, 343420, 82645, 206628, 239725, 339842, 201274, 72559, 15381, 400141, 268206, 390700,
    73916, 55892, 62340, 84986, 170969, 272944, 48309, 137461, 236273, 41174, 166393, 164348,
    144221, 56057, 309207, 178377, 341034, 326690, 244127, 17350, 351022, 166417, 132448, 199942,
    17475, 322671, 250852, 18323, 32053, 171466, 171510, 405495, 244452, 311706, 404089, 300809,
    327557, 5755, 86506, 413433, 145239, 6109, 106073, 106089, 6228, 344477, 6256, 86800, 311484,
    6330, 106130, 133613, 374755, 412911, 412038, 362823, 412925, 274884, 286728, 405064, 331494,
    87953, 263647, 172326, 153929, 176890, 404322, 404351, 296479, 154093, 293698, 365359, 183126,
    406593, 358498, 413907, 404961, 348372, 360658, 58842, 58942, 89944, 102762, 406655, 276034,
    347454, 342152, 386871, 271196, 413558, 395421, 366234, 203514, 360030, 368801, 184349,
    381420, 65993, 102788, 412631, 297310, 319829, 9255, 362022, 328894, 91048, 380075, 228808,
    134090, 168847, 387934, 232613, 238561, 91888, 124283, 77724, 403713, 413928, 413942, 253722,
    404699, 228851, 238688, 345727, 141536, 246653, 122062, 324649, 232830, 326256, 342825,
    366587, 60881, 249394, 345876, 235950, 61101, 370476, 285966, 373358, 106849, 350879, 165776]
private theorem eq47 : m36 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26680, 298896, 111539, 100674, 27140, 109170, 269591, 48506, 252740, 63971, 248193, 39228,
    53621, 109984, 199219, 11552, 63078, 280299, 46036, 10301, 79470, 373919, 157884, 186663,
    368873, 208727, 268066, 235458, 303105, 39404, 375995, 298967, 209415, 95526, 117808, 261757,
    38818, 45195, 243502, 139034, 80108, 150751, 95114, 1614, 70873, 35974, 291513, 68522, 280391,
    11514, 28606, 39452, 45975, 205644, 327132, 127522, 248887, 104899, 253983, 116400, 261104,
    243817, 143798, 335609, 5404, 117711, 41070, 325051, 104742, 80339, 150714, 254343, 290982,
    11980, 1298, 71069, 70961, 115873, 300561, 95414, 44763, 111859, 49457, 149923, 221445,
    239624, 379422, 293496, 104670, 243714, 107312, 54394, 2831, 272475, 189339, 107212, 291539,
    103351, 167300, 40109, 72060, 371265, 218240, 97771, 102054, 123736, 143924, 239708, 147699,
    169987, 40919, 4178, 4377, 15315, 140432, 280996, 4491, 250398, 83638, 346559, 220835, 17193,
    304579, 143557, 62389, 132508, 413410, 368329, 218617, 290450, 111479, 231084, 224762, 331171,
    372958, 214829, 179031, 343261, 413581, 111014, 203827, 281874, 203882, 91032, 301252, 406905,
    406937, 285337, 326483]
private theorem eq48 : m47 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [43578, 160685, 93946, 298896, 195206, 93956, 125532, 109170, 63971, 108347, 248193, 195247,
    103097, 123085, 298997, 109194, 34567, 39228, 46036, 11552, 269858, 161297, 186663, 114920,
    528, 293877, 63078, 157884, 66886, 49305, 61694, 94974, 368873, 27943, 94634, 222532, 150464,
    52671, 261644, 261757, 45195, 254343, 291513, 101070, 327132, 248887, 322348, 103351, 104931,
    226861, 262312, 147699, 117808, 335628, 143557, 179589, 243502, 53963, 11135, 112525, 71069,
    115873, 28375, 95414, 49457, 80921, 45418, 46742, 81245, 96343, 95582, 127544, 291539, 267001,
    236585, 194089, 81415, 269600, 72060, 243306, 158665, 130590, 116858, 72328, 123736, 126206,
    294804, 346763, 272934, 290207, 181462, 65557, 209256, 196224, 252903, 144275, 171077, 140946,
    85875, 413410, 368329, 218617, 236048, 305314, 256313, 263027, 331954, 390865, 20778, 358280,
    111479, 119274, 412183, 242271, 280614, 373148, 111014, 301252, 51827, 246503, 377470, 413953,
    412398, 336865, 134525, 52032, 406937, 25409, 234801]
private theorem eq49 : m47 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 24 30 m49 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [43578, 26680, 298896, 160685, 93946, 195206, 93956, 100674, 26920, 195247, 109194, 248193,
    103097, 79183, 34567, 150489, 161794, 123085, 266456, 161297, 221963, 300186, 373919, 53621,
    528, 66886, 28459, 79470, 186663, 308892, 235458, 61694, 293877, 94634, 112196, 63074, 269858,
    157884, 27943, 1298, 150464, 52671, 261644, 94974, 11135, 80108, 254343, 291512, 101070,
    123201, 27962, 357211, 316023, 13033, 143150, 262312, 83062, 178270, 139466, 117711, 335628,
    53963, 96108, 11980, 71069, 35974, 149923, 221445, 80921, 45418, 239624, 130434, 117412,
    151440, 96343, 95568, 322348, 2204, 338081, 269600, 371265, 290173, 243817, 116858, 242445,
    29971, 170016, 170828, 180970, 3148, 126206, 346763, 290207, 190409, 161595, 4491, 65557,
    312207, 196224, 105125, 252905, 304589, 55288, 299576, 171077, 140946, 85875, 413410, 305314,
    372612, 133396, 256313, 263027, 358280, 376479, 119829, 380688, 44979, 155477, 371230, 242271,
    155846, 371746, 339322, 91032, 377470, 100143, 381601, 307985, 52032, 234801, 405628]
private theorem eq50 : m47 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [93903, 93916, 26680, 100674, 27140, 111539, 252740, 69943, 69329, 103097, 63078, 280299, 39228,
    248192, 109250, 300186, 53621, 269858, 79470, 66926, 94974, 186663, 308892, 373919, 268066,
    235458, 64759, 70873, 112196, 52671, 63971, 45195, 94634, 303864, 94037, 38818, 375995,
    139034, 35974, 115873, 123201, 280391, 243306, 262312, 83062, 243817, 178270, 117711, 56458,
    261757, 152840, 243502, 11135, 1364, 80108, 48593, 150751, 11980, 1614, 1298, 70961, 291512,
    68522, 44763, 11514, 49990, 1004, 1026, 149923, 72825, 28837, 243714, 95568, 2831, 272475,
    267001, 167300, 40109, 272666, 256054, 371265, 290173, 143150, 137026, 209607, 286676, 116858,
    218240, 83123, 97771, 123736, 239708, 170016, 180968, 46454, 40901, 335609, 40919, 5404, 4178,
    126206, 65464, 40996, 346559, 220835, 105125, 17193, 69058, 304579, 143557, 179589, 294900,
    65669, 368329, 218617, 87802, 231084, 405943, 37098, 210100, 119829, 340824, 380688, 286397,
    371230, 343261, 242271, 59626, 339322, 91032, 301252, 406905, 377470, 52032, 406937, 216987,
    406371, 269578]
private theorem eq51 : m47 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52c0 : List Nat :=
  [267832, 93978, 63078, 26680, 100625, 285435, 27034, 103079, 268000, 260699, 27140, 107032, 133,
    35175, 63971, 64478, 108738, 26928, 69776, 111539, 111810, 128490, 100684, 241171, 252740,
    27235, 260705, 34406, 78905, 69711, 45195, 45350, 42612, 103040, 94371, 27260, 78850, 103023,
    280299, 282297, 68989, 46037, 66926, 100811, 38818, 293734, 69935, 243502, 39404, 112106,
    199219, 115506, 53621, 10301, 254332, 142729, 378799, 94853, 266374, 373919, 261051, 142107,
    298967, 248853, 44736, 150590, 268066, 220138, 279858, 375995, 150574, 112221, 49134, 104234,
    128534, 129441, 284611, 53866, 161357, 303105, 266404, 39205, 109366, 368873, 70509, 1745,
    109421, 299090, 107078, 79470, 39228, 66946, 34734, 209415, 267678, 11552, 235458, 139322,
    79588, 70668, 12176, 1298, 266625, 1509, 196084, 300561, 317546, 280344, 222591, 11758,
    150418, 236089, 35021, 1614, 70873, 79536, 150917, 208727, 287988, 95037, 312115, 123133,
    139034, 64759, 29250, 150751, 1595, 1026, 115850, 103237, 11575, 70389, 104742, 39526, 290982,
    35217, 70708, 115873, 95143, 193873, 68522, 280391, 158149, 129789, 39452, 165982, 127277,
    228326, 371265, 28079, 123182, 108756, 11676, 150714, 80108, 1291, 11980, 35235, 70961, 49625,
    61735, 158133, 95515, 11514, 104621, 39871, 11078, 1237, 125213, 45975, 53714, 211575, 29424,
    286897, 152141, 243991, 187682, 104899, 200220, 107212, 163147, 43114, 256054, 38361, 163408,
    243306, 36424, 83062, 217978, 143924, 180968, 340993, 162219, 4178, 117711, 132021, 72559,
    315037, 294900, 365473, 260840, 136324, 48593, 11831, 71079, 111859, 169241, 149923, 130283,
    2307, 46133, 243341, 193947, 29410, 103558, 239624, 259699, 39923, 379422, 250634, 180481,
    2565, 364375, 292301, 179325, 104670, 127522, 253912, 116285, 185858, 377883, 272475, 222842,
    169723, 217678, 170180, 40109, 167354, 13328, 142987, 72164, 304095, 209607, 158349, 217725,
    212188, 243817, 218240, 243825, 300106, 186708, 300462, 123736, 159256, 239708, 212328,
    169987, 83334, 159277, 46454, 280129, 242372, 335609, 3155, 170323, 5404, 65221, 239881,
    30088, 125960, 105589, 117808, 144079, 250398, 325051, 55892, 142415, 63434, 278028, 48309,
    364441, 132145, 17193, 364401, 198169, 56458, 85113, 261757, 131190, 85225, 326700, 178182,
    344181, 17475, 80339, 45245, 150866, 112566, 70732, 160808, 38126, 39872, 185750, 221973,
    105314, 46261, 3775, 97367, 247860, 189669, 236725, 180557, 124638, 293496, 151258, 13727,
    217940, 405398, 169177, 243714, 103642, 107312, 325739, 61873, 54394, 101777, 71336, 201080,
    167300, 82280, 95902, 43081, 48367, 36329, 130016, 261104, 291587, 169967, 12585, 143150,
    130244, 286676, 193706, 212207, 177058, 167140, 83123, 97771, 102054, 131797, 279359, 72399,
    194147, 212315, 147699, 73375, 188344, 97915, 40919, 166302, 40996, 82645, 144024, 229516,
    107499, 4377, 15315, 140434, 67247, 339842, 180713, 15381, 280996, 212561, 72596, 3232,
    400141, 31491, 110196, 83638, 200526, 212584, 294631, 62340, 346559, 220835, 322215, 105104,
    179561, 294868, 166393, 164348, 304579, 197515, 143557, 179591, 162024, 261740, 178377, 65669,
    62389, 153435, 83859, 63770, 17350, 109906, 190524, 175834, 261797, 17388, 346302, 166417,
    132448, 179949, 132508, 144393, 199940, 325296, 368329, 218617, 406856, 244452, 362468,
    352131, 303326, 268860, 320767, 144970, 213284, 18918, 344399, 413433, 145239, 392972, 106089,
    267317, 413487, 274376, 327571, 182541, 331360, 126516, 230611, 148225, 383740, 389423, 87802,
    361676, 290450, 176227]
private theorem eq52c0 : m36 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -4, 3) (1, 0, 1)
  c52c0 = m52c0 := by decide +kernel
private noncomputable def c52c450 : List Nat :=
  [405064, 364516, 413983, 404322, 404351, 293698, 231084, 183126, 383143, 183431, 360658, 178862,
    340824, 345314, 372958, 224961, 22686, 406173, 324217, 248774, 173660, 173681, 243032, 59493,
    406655, 343261, 386871, 413997, 413558, 8907, 192784, 121028, 414005, 203514, 270529, 381420,
    65993, 234432, 174130, 282223, 366362, 178641, 413631, 362022, 189073, 197165, 203882, 302088,
    228808, 301252, 246503, 77622, 406905, 257787, 91888, 146385, 374093, 219790, 238690, 122062,
    406937, 232830, 326256, 366587, 370421, 134947, 160369, 249394, 345878, 141682, 61101, 216987,
    413663, 146814, 350879, 314741, 217081]
private theorem eq52c450 : m52c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -4, 3) (1, 0,
  1) c52c450 = m52 := by decide +kernel
private theorem eq52 : m36 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -4, 3) (1, 0, 1)
  (c52c0 ++ c52c450) = m52 := (fastChain eq52c0 eq52c450)
private noncomputable def c53 : List Nat :=
  [111264, 166771, 298897, 48126, 87, 268026, 314899, 148, 45765, 235252, 53417, 42562, 66943,
    297, 44564, 69329, 66342, 208476, 38916, 104336, 109984, 369022, 260730, 142061, 104112,
    27926, 11386, 255573, 78949, 150770, 95414, 111523, 127046, 142830, 70514, 71029, 222188,
    114911, 52644, 260165, 429, 70920, 101081, 299077, 71009, 266653, 95526, 29307, 115733,
    279284, 48484, 189624, 206357, 104846, 28837, 236454, 400903, 181654, 95990, 44259, 30139,
    206685, 167544, 85780, 393436, 405277, 83894, 325058, 305331, 311484, 334486, 141333, 360555,
    214179, 224411, 413742, 406452, 331171, 395268, 283558, 291852, 119829, 297920, 24920, 326483,
    25409, 391550]
private theorem eq53 : m52 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69620, 34317, 48126, 45784, 87, 53417, 10275, 314899, 42539, 48506, 235252, 205389, 48823,
    160788, 53396, 297, 109984, 78949, 208476, 27926, 327132, 303751, 179928, 10610, 11386,
    226452, 70126, 1635, 166798, 235137, 45737, 66342, 308852, 267648, 208773, 49457, 34695,
    198451, 150770, 71009, 266653, 167011, 158030, 127046, 14854, 337636, 392843, 49887, 44679,
    28237, 125770, 61795, 268479, 95414, 95526, 319315, 48484, 206357, 28837, 71751, 379775,
    223250, 346180, 46378, 67475, 159221, 82570, 16613, 74409, 74451, 67034, 68715, 229542,
    252797, 30139, 4685, 403201, 131178, 393436, 341034, 84024, 413410, 18323, 32053, 392259,
    262674, 311484, 331171, 245653, 214829, 160014, 413581, 184349, 412594, 328726, 307346,
    342825, 326483, 176682, 165776]
private theorem eq54 : m52 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [93903, 69620, 34317, 93916, 48454, 45784, 10493, 148, 10275, 94340, 38836, 314899, 69329,
    94037, 42543, 27291, 69943, 10173, 48500, 100759, 300186, 211439, 327132, 208476, 10610,
    248192, 390, 10989, 34695, 308852, 195825, 1635, 268479, 1004, 150447, 208773, 205644, 14854,
    304303, 45507, 392843, 53396, 297, 45737, 303751, 198451, 44679, 129983, 150770, 49990, 48484,
    95704, 28837, 404022, 169706, 2874, 351858, 110068, 127811, 159221, 181654, 16613, 40901,
    73480, 74451, 212016, 84986, 171209, 15751, 341034, 84024, 244412, 32053, 311706, 5755,
    360555, 166868, 405939, 37098, 395268, 283558, 119749, 380688, 286397, 168871, 242271, 59626,
    307346, 404699, 285337, 342825, 165776]
private theorem eq55 : m52 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [9941]
private theorem eq56 : m52 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-2,1) (1,0,1) R03.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done3 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-4,-1) (1,0,1) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-4,-3) (1,0,1) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-8,-5) (1,0,1) R03.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-8,-7) (1,0,1) R03.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-8,-7) (1,0,1) R03.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-8,-5) (1,0,1) R03.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-4,-3) (1,0,1) R03.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-8,-1) (1,0,1) R03.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-8,-3) (1,0,1) R03.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-8,-3) (1,0,1) R03.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-8,-1) (1,0,1) R03.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-4,-1) (1,0,1) R03.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-8,-1) (1,0,1) R03.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-8,-3) (1,0,1) R03.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-8,-3) (1,0,1) R03.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-8,-1) (1,0,1) R03.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-4,-1) (1,0,1) R03.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-8,-5) (1,0,1) R03.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-8,-7) (1,0,1) R03.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-8,-7) (1,0,1) R03.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-8,-5) (1,0,1) R03.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-4,-3) (1,0,1) R03.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-8,-5) (1,0,1) R03.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-8,-7) (1,0,1) R03.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-8,-7) (1,0,1) R03.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-8,-5) (1,0,1) R03.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-4,-3) (1,0,1) R03.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-8,-1) (1,0,1) R03.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-8,-3) (1,0,1) R03.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-8,-3) (1,0,1) R03.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-8,-1) (1,0,1) R03.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-4,-1) (1,0,1) R03.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-8,7) (1,0,1) R03.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-8,5) (1,0,1) R03.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-8,5) (1,0,1) R03.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-8,7) (1,0,1) R03.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-4,3) (1,0,1) R03.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-8,3) (1,0,1) R03.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-8,1) (1,0,1) R03.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-8,1) (1,0,1) R03.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-8,3) (1,0,1) R03.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-4,1) (1,0,1) R03.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-8,3) (1,0,1) R03.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-8,1) (1,0,1) R03.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq49
    sp49
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-8,1) (1,0,1) R03.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-8,3) (1,0,1) R03.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-4,1) (1,0,1) R03.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-8,7) (1,0,1) R03.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-8,5) (1,0,1) R03.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-8,5) (1,0,1) R03.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-8,7) (1,0,1) R03.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-4,3) (1,0,1) R03.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,2,4) (0,-1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2
    done15 done36

theorem complete : Certified 23 29 dirs23 dirs29 (1,2,4) (0,-1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo8.R03.NegY
