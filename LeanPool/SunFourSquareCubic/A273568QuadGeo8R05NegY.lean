/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R05Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R05.NegY
/-- Packed bitset 0 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask0 : Nat := sunMask% [
  "f11dffff5fd3ffffff35195331f913f3fbb3ff5dd7ffffff311f533f1f1fb1591371395b711d17b9b9db75",
  "5d5fb9df9ff99f9f311933333b3bf11913b999fb311f33315933fffffffdddddfdddddffffffddfddffdfd",
  "ddfffffffdfdddffffffddddddffdddfddfddfdffddddfdfdfddfdddddddddfddfdffddfddddddddffffff",
  "ddfdddfdddfddddffddddfddfffffff31d71f35bd1ffffff7f5d5533ff5133fb73f319f33359713319513f",
  "1f5f735955ffffff731dd33b3d5f7f7fddbbffdf331f59f75f75733b7333f9d1bb99ff731f71335951ffff",
  "ffff5d55f55df5ffffff555d557ffd55f7ff77ffffffdddffd7f7f77ffffffdddddd577d5f555d575d7d7f",
  "555d55dddfffd55f55d55d55777f77555d55ffffff555f75555ff5fffffff3fd11f35b91ffffff9fd999b7",
  "f915fffffffb9f9db31913b719559f19ffffffffd33959d31d179b3911f77ff79fdfbf931f11f31911bf3b",
  "33ffffff9f99ffffffff9f5911ffffffffdf11f9f9f1fffffffdd913fdfd5f3bfb3ff9d99199d91199dfd9",
  "1fd91fffffff3bfb7b59dd1b19ff11ddffdd99ff9f59df1119d9193bfbfff9d913fdd9f9f9dfb919dd11ff",
  "fffffb3f33ff7bb3fffffff73b3337fb3733fb33f33bb3333f3bf33b737f7f7f737b3377ff7fffbfbb3b7b",
  "33777f77bbffbf333f33333b333b3b3fb33b33bbbbfb333f33bbfbbbfffffff11d71f37fb3ffffff9d99b9",
  "f5fd7df3fbf3f139b113193f111d71ff193f115931157f7f511f731f3931555d7599dfbf113f3f333bbbbb",
  "bbbb1159319d99f9111f31517931fffffff99f99f55ff1g12/39ff1133ff33f11fd1ffffffd55f571f1f1f",
  "fddf55113fd9511f131b3f11dddfdd9bg10/191f1133ff33511f11999ff93f7f33115f11fffffff59d51f1",
  "f991fffffffd9f99f9f931fbff33f5fdd5f31991f1197fff191ff15911f1395bf51d13f9f911fffffff9ff",
  "dff11f11f99999ff3b33f1191ffffffff91f33f9dd99fffffff5dd7df15991ffffff1519f3b1f91137ff33",
  "ff1991111951337b733f3b3f115d51313979d11d1f193911f57d55b9df9f9b9f99953911733f339b999999",
  "99ff191f31515991fffffff99ff9f7fff7ffffff171f157dff55fffffff31b91111b15111b511f3b1f555f",
  "d5113b79511f13f93b11fddfdfdddfdf111f31115b11373b33ffffff99dbf9111f3f337b3bg151/35d31f1",
  "5ff1g12/31f911bbfbbbf57995115b19f15b511f591f19791131f979f35d13197911555d5599df9f1f5f33",
  "1fd913f37bfb115911f9dff9337f33515919fffffff17d11f17991fffffff53b51f1f995fffffff57991ff",
  "791fffffffff39fff17f11f93959f93df3fbfb33f77f77fffffff9fff9f9ff99f77f77f13911fdb9f9ffff",
  "fff17f11fffffff55d5g15/5ddff5fd5ff7ff7ff55ddffddfdffddddfff5f5ffddddff5fdfff55f5ffdfd7",
  "fff5f5ffddfdff55fdffffffff77f7ff5fd5ffdddfff55f7ff55d5g152/11d17f55fd7ffffff555d5733ff",
  "9333fb37f1ff931119933119533ff91fffffff11fb5b511d1f193993555d579ddfdf111f1319fb133bbbb3",
  "ffffffbbbffb115f33555d57fffffff31f39f159bbffffff951939b9f9b933fb3ff119b931193fffffff1f",
  "993f19d939113979733f3b193939ff5d7dfddfff111f39f55ffd33ff3bf159fb9999f99fff39115b39g151",
  "/15d99f37bb3ffffff355991b9f99933fbbff75df53159953179d53f599f315991f1f9dd715dd7b9f999f5",
  "5dd5b9dfdfffffff315b91337bb33359ffb9d9f9f9ffb9315d91fffffffd5ddff159d9fffffff5199931fb",
  "9973ffbbf19999ffffff1119df1f599f1159d99139d9531d9bf979b9555ddd99dfffffffff1119f9333bbb",
  "11f9999999ff111fb9337fbbg24/dddfff75fdfffffffff77fffddddff55ff7f5f5dffd5dd7ff77f7f55dd",
  "ff5d7d7ffdddffdddfffffffff555d7fffffff555d7fdfddff5d5fff7f5d7ffffffff3ff73f77ff3ffffff",
  "ff7f77f3fffbf3fff3f33ff7f33f73ffffffff3f7ffbfffff33f7bf37f73fbbffbf77f77fbfffff3bf73ff",
  "3f7ff77f77f33f73fbbffbf33f73fbfffbfffffff99df9f9d9f9ffffffdf99f9fdfdfdfffffff9bdf9f99f",
  "f9ffffffffd9ffd9d9fbdff9f9d99dfbdfb9f9ddddfdd9dffffbbffbg12/d999f9db99f9d9bffbd9d9f9ff",
  "fffff3fdf5f1f9f1ffffff15fdf131f9f3bbfbfbf3fdf51ff9f911f9f11ff9ff11f9f95dfdfd51fdf399fd",
  "f155fdf599ffff1ffff111f9f17ffff711f9f199f9f9d5fff711f9f9fffffff15d51f1d9d1g12/b9f9d9g1",
  "2/337b73555d55ffffff1f5951557d5d515dd7197f51557dd599dfdf115f51d55f5f777f7f337b739bd9ff",
  "99dff911595g27/99f931f93133fb33f119b1111df1111971ff193f115bf9113d79733f331d3931755f759",
  "9dfbf1g11/777f7f3f19319999f9131f31915939fffffff5dd11f9f99bfffffff59919b9f91fb3ff33f199",
  "93b199f1b599519f995f91d9119ffd59d1bf1399b911d5dd559fdf9f919f11919951b3bb33b1b9139999f9",
  "999fb993d911ffffffff9d99g12/3f3f337ffd1fbfffbfff1d937f5d557f5d55ffffff3f5d153f3f597f1d",
  "f73f3d11fffdddbfdf9f3f1f117f1d113fff333ffd11fffdfbff9f317f5d51ffffff"]

/-- Packed bitset 1 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask1 : Nat := sunMask% [
  "f11dffff5f93ffffff35191331f913f3fb33ff5dd7ffffff311f533f1f1f31591331395b711d13b9b99b75",
  "5d57b9df9fb99f9f311913333b33f11913b999fb311f33315913fffffffdddddfdddddffffffddfdddfdfd",
  "ddfffffffdfdddffffffdddddddfdddfddfdddddfddddddddfddfddddddddddddfdfdddfddddddddffffff",
  "ddfdddddddfddddffddddfddfffffff31d51f359d1ffffff775d5533ff5133fb73f319f13319513319513f",
  "1f5f335951ffffff731d533b395f7f5d55bbdfdf331f51775f55333b7333f951bb99ff331f71335951ffff",
  "ffff5d55f55df5ffffff555d557ffd5577ff77ffffffddddfd777f77ffffffdddddd557d5d555d575d7d5f",
  "555d55dddfff555f55555d55777f77555d55ffffff555f75555ff5fffffff3fd11f35991ffffff9f9999b3",
  "f911fffffffb9f999319119319519f19ffffffff933959d31d139b3911f77ff79fdf9f931f11f31911b33b",
  "33ffffff9f99ffffffff9f5911ffffffffdf11f9d9f1fffffffdd9117dfd5f3bfb3ff9d99119d91199dfd9",
  "1fd91fffffff3bfb7b59dd1319ff11ddfddd99ff9f19df1119d9113bfbfff9d911f9d9f9f9dfb919d911ff",
  "fffff33f33ff7bb3fffffff73b3333fb3333fb33f33bb3333f33f33b737f7f7f337b33777f7ffbbfbb3b3b",
  "33777f77bbffbf333f33333b33333b3f333b33bbbbfb333f33bbfbbbfffffff11d31f37bb3ffffff9d99b9",
  "75fd75f3fbf3f119b111193f111971ff193f115931113f7f511d331f3931555d7599dfbf111f3f333b33bb",
  "bbbb1119319999f9111f31115931fffffff99f99f15ff1g12/31ff1133ff33f11f91ffffff555f551f1f1f",
  "555f55113f59511f13193f11dddfdd99dfffffffff111f11333f33111f11999ff93f3f33115f11fffffff1",
  "1d11f1f991fffffffd9f99f1f911f3fb33f5fdd5f11911f1195fff191ff15911f13959f11d13f9f911ffff",
  "fff9df9ff11f11f99999ff3b33f1191ffffffff11f31f9d999fffffff55d55f15991ffffff1519f131f911",
  "33fb33ff1991111911333b733f3b3f115911113959511d1f193911f55d5599df9f999f99111911333b3399",
  "99999999ff111f31115911fffffff99ff9f7fff7ffffff151b1175ff55fffffff11b91111b11111b511f1b",
  "1f555f55113b59511f13f93b11dddfdfdddfdf111f11111b11333b33ffffff999bf9111f3f337b33g151/1",
  "5d11f15ff1g12/31f911bbfbbbf15991115911f159511f591f11591111f959515d13197911555d5599df9f",
  "1f5f111f5911f37bf3115911f9dff9337f33115911fffffff13d11f17991fffffff53911f1f911fffffff1",
  "3991ff391fffffffff39fff17f11f13959f13df3fbfb33f77f77fffffff9fff9f9ff99f77f77f13911f9b9",
  "f9fffffff17f11fffffff55d5g15/5d5ff5fd5ff7ff7ff55ddffddddffddddfff5d5ffddddff5fdfff55f5",
  "ffdfd5fff5f5ffddfdff55f5ffffffff77f7ff5fd5ffdddfff55f7ff55d5g152/11d13f55dd7ffffff555d",
  "5731ff1333fb33f1ff931119131119531ff91fffffff11f95b511d1f193913555d5799df9f111f1311f913",
  "333b33ffffffbbbffb111f33555d57fffffff11d39f159b9ffffff151939b9f9b933fb3ff119b911193fff",
  "ffff1f193f115939113979733f3b193939ff5d7ddddfff111f39f55d7d33fb3bf119f99999f91fff391159",
  "39g151/15d91f37bb3ffffff355991b9f99933fbbff55dd53159913159d13f599f315991f1f9d9715d93b9",
  "f999755dd5b9df9fffffff315991337bb33159ffb9d9f9b9ffb9315991fffffff55ddff15999fffffff519",
  "9931f99933fbbbf11999ffffff1119df1f199f1159991139d9511d9bf93999555ddd99dfffffffff1119f9",
  "333bbb11f9999999ff111fb9337bbbg24/dddfff75fd7ffffffff77fffddddff55ff7f5f5dff555d7f777f",
  "7f555d7f5d7d7fddddffdddfffffffff555d7fffffff555d7fdfddff555f7f555d7ffffffff3ff73f37ff3",
  "fffffff77f77f3fff3f3ff73f33ff3f33f73ffffffff3f7ffbfffff33f7bf33f73fbbffbf77f77fbfffff3",
  "3f73ff3f7ff77f77f33f73fbbffbf33f73fbfffbfffffff99df9f9d9f9ffffffdd99f9fdfdfdfffffff999",
  "f9d99ff9ffffffdf99ffd9d9f9dff9f9d99dfbdfb9f9ddddfdd9dffffbbffbg12/d999f9d999f9d99ff9d9",
  "d9f9fffffff1fdf1f1f9f1ffffff15f9f131f9f1bbfbfbf1f9f11ff9f111f9f11ff9ff11f9f155fdfd51fd",
  "f319f9f155fdf599ffff1ffff111f9f177fff711f9f199f9f955fff511f9f1fffffff15d51f159d1g12/b9",
  "f9d9g12/337b73555d55ffffff1f5951557d5d515d53197f51555d5599dfdf115f51555f5f777f7f337b73",
  "99d9ff99dff911595g26/d99b931f93133fb33f119b11119f1111971ff193f1159f1113979733f33193931",
  "555f7599dfbf1g11/777f771f19319999f9111f31115931fffffff19d11f9f999fffffff59911b1f91fb3f",
  "f33f199919199f19199519f991f91d9119ff959d19f1399b911d5dd559fdf9f919f11919911b3bb3391991",
  "19999f9999fb991d911ffffffff9d99g12/3f3f333ffd1fbfffbbff1d917f5d557f5d55ffffff3f5d113f3",
  "f597f1df33f3d11fffdddbfdf9f3f1f113f1d113fff333ffd11bf9df9ff1f313f5d11ffffff"]

/-- Packed bitset 2 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask2 : Nat := sunMask% [
  "g18/bg16/bg12/bffffbbfbfffbffffbfffffbffffffffbffbg36/bfbffbbfbffbbg12/dfddffdfdfdffff",
  "fffdg28/ddfffdffffdg13/dfffffddfffdddfdddg10/ddfdfdddg24/ddffddg13/b7bg15/bfff3fbfb7bf",
  "bfffbff7ff3ff7f7fffff7ffb7f7g15/3fffff7g13/7g16/bf3fbfbg12/77ffffffff5f5ff55dfffffffff",
  "5ff7ffffffff7g11/dffffff7f7g27/7ffff75ddg14/5dddfffffffff7f5fffffffff5f7ff55g19/d5ffff",
  "fffffdffffff77g10/ddff7f77ff7f55df7dg20/dffff7ff7ff7ffffffdf5f55ffddd7g12/dg13/5f5g11/",
  "55fbf9f1fffffffffd7fffff7ffffffffbf9d9ffffffdffffddff95ffffffffbfb7bg24/dfff557fffdg10",
  "/953fff9fffffff9g14/7ff7fffbfbfffffffffb7f37ff77g13/73f7bfb7b73ff7fff737f73g18/7f7f7ff",
  "fffff7fff7f7ffff7ffffffbf3bfffbfbffffff73g14/5d75ff7ff3fffffffffdg11/bfbffffffff1f7f1f",
  "5d73ff1b7g13/df5f7f5f3bf15f5d75ffffffdfff7g13/3ffff1bffffb3f3f73ff7f75ffffffff9fddffff",
  "f9g12/bbfffbbbfffbffbffdg14/dfdg13/dfdfffdfbff9g19/ddfdfffffffdf9fd9ffffffbffffbbbg11/",
  "d9d55f5ffddfffffffdfffffffb77fbff7ffdfdfdf7dfd5f3fb7fffdd5ff3ff77fbfbg11/bf5g14/dfddff",
  "fdddffffffffb95fffffffff9f77fbg155/99ffdfffff7g16/77ffffffffbbfdfffffffd5f75ffffffff7f",
  "f7fb3b7fff5f77g25/ddff7g13/9dffdg307/57f75fbg11/5fb7g14/dfffdff7f7g15/7ff7fb7b7fff7dff",
  "fffff7f77f77g28/7ffff9fdfffffff17f75fffffff57f5g20/7ff7ff7ff7ffdfdg16/5f5g15/7f7ffdg17",
  "/5dg19/7ffffdfffffffffd5fdg159/dfdg13/bfffff3ffb7fffffdbffffff3fd953bff95g11/7bdfdd7f5",
  "ffbf3dfddffffffff7g23/bfbffb3fdff37fff77fffffff79ffdf55dffffffffbff9fffffffb37fb7ffdb9",
  "f9f77f7fffffff9f99ff3fff7bffbbfbffffffff3bfbff5d7dffffff5f5ffdf5dffdffffffffd9fbfdfbfd",
  "9ffff99ddffdg151/d5fddf77ff7ffffff7g11/77fffffffffdf57fd5ffffffff5fdff77ff7ffffffff5ff",
  "ffdfffdf77ff7g13/5dfdfffffff7ffffffddffdfffffd7ffff5fffffffddfdff9dfd9g13/bfbfbg18/d9d",
  "9df9fdddfbffffbfbfbfbffdffffdfbf9fddddg16/dffffffff9fffdf99b9ffffbff9bg55/dfff57ffffff",
  "7g11/7f7fdfddffff7fffffddg14/77fdg20/5f5fffffdg13/7fff7g13/7g15/bfffffff7fffffffff3g11",
  "/3fffff7f7fffbg35/3f7fffffffff3f7g14/bfdfdf9d9g11/9g15/9bdffffbffbffffffffdffffffffbff",
  "fbfbffffffdfbbf9fdddg26/dff9f9ffffffffbffbdbdg12/dfdfff9f9fffffffffdfffffffbfffbfbffff",
  "fdfffff9fff9f9fffdfffffffbfffffffffdfffffffdfffffdg11/dfffdfdfffffffffbf9fff9f9g11/dff",
  "fffff55dddf5ddd5g12/bbg18/7f77555d55ffffff7fff77ff7f7fdf7ff7ffffff557ddfffffff5f5f75fd",
  "dfffffffff3f7f77ffffffbfdffdg36/33ff7ff3ff7bfdfffdf51ff3555ff5ffffff337ffbfbfffbff7f77",
  "5ffff3777f77g24/3f1f71ffffff3fbff3915f7dfffffff5fdf5g13/5f97ffffb7ff7ff7ffffffbf5fff1f",
  "ff971fff97g12/bffff77fffbfff5fd75fffffffdfffdg16/77fffffdfffff9f7ff75ffffffffbg15/3fff",
  "7f7fff7fbg10/bff7f77ff7f7fffffff3f7f77ffff7bfffff77f3ff3g12/7fff777ffff7g20/bf7bff7ff7",
  "ffffff"]

/-- Packed bitset 3 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask3 : Nat := sunMask% [
  "g18/bg16/bg12/bffffbbfbfffbffffbfffffbffffffffbffbg36/bfbffbbfbffbbg12/dfddffdfdfdffff",
  "fffdg28/ddfffdffffdg13/dfffffddfffdddfdddg10/ddfdfdddg24/ddffddg13/b7bg12/7ffbfff3fbfb",
  "7bfbfffbff7ff3ff7f7fffff7ffb7f7g15/3fffff7g13/7g16/bf3fbfbg10/7f77ffffffff5f5ff55dffff",
  "fffff5ff7ffffffff7g11/dffffff7f7g27/7ffff75ddg14/5dddfffffffff7f5fffffffff5f7ff55g19/d",
  "5fffffffffdffffff77g10/ddff7f77ff7f55df7dg20/dffff7ff7ff7ffffffdf5f55ffddd7g12/dg13/5f",
  "5g11/55fbf9f1fffffffffd7fffff7ffffffffbf9d9ffffffdffffddff95ffffffffbfb7bg24/5fff557ff",
  "fdg10/953fff9fffffff9g14/7f77fffbfbfffffff7fb7f37ff77g13/73f7bf37b73ff7fff737f73g18/77",
  "7f7fffffff77ff7f7ffff7ffffffbf3bfffbfbffffff73g14/5d75ff7ff3fffffffffdg11/bfbffffffff1",
  "f7f1f5d73ff1b7g13/df5f7f5f3bf15f5d75ffffff5fff7g13/3ffff1bffffb3f3f73ff7f75ffffffff9fd",
  "dfffff9g12/bbfffbbbfffbffbffdg14/dfdg13/dfdfffdfbff9g19/ddfdfffffffdf9fd9ffffffbffffbb",
  "bg11/59d55f5ffddfffffffdfffffffb77fbff7ffdfdfdf7dfd5f3fb7fffdd5ff3ff77fbfbg11/bf5g14/d",
  "fddfffdddffffffffb95fffffffff9f77fbg155/99ffdfffff7g16/77ffffffffbbfdfffffffd5f75fffff",
  "fff7ff7fb3b7fff5f77g25/ddff7g13/9dffdg307/57f75fbg11/5fb7g14/dfffdff7f7g15/7ff7fb7b7ff",
  "f7dfffffff7f77f77g26/7f7ffff9fdfffffff17f75fffffff57f5g20/7ff7ff7ff7ffdfdg16/5f5g15/7f",
  "7ffdg17/55g19/7ffffdfffffffff55fdg159/dfdg13/3fffff3ffb7fffffdbffffff3fd953bff95g11/7b",
  "dfdd7f5ffbf35fddffffffff7g23/bfbffb3fdff37fff77fffffff71f7df55dffffffffb7f9fffffffb37f",
  "b7ffdb9f9f77f7fffffff9f99ff3fff7bffbbfbffffffff3bfbff5d7dffffff5f5ffdf5dffdffffffff59f",
  "bfdfbfd9ffff99ddffdg151/55fddf77ff7ffffff77g10/77fffffffffdf57fd5ffffffff5fdf777ff7fff",
  "fffff5ffffdfffdf77ff7g12/75dfdfffffff7f7ffffddffdfffffd7ffff5fffffffddfdff9dfd9g13/bfb",
  "fbg18/d9d9df9fdddfbffffbfbfbfbffdffffdfbf9fddddg16/dffffffff9fffdf99b9ffffbff9bg55/dff",
  "f57ff7fff7g11/7f7fdfddff7f7fffffddg14/77fdg20/5f5fffffdg13/7fff7g13/7g15/bfffffff7ffff",
  "fffff3g11/3fffff7f7fffbfffff7g29/3f7fffffffff3f7g14/bfdfdf9d9g11/9g15/9bdffffbffbfffff",
  "fffdffffffffbfffbfbffffffdfbbf9fdddg26/dff9f9ffffffffbffbdbdg12/dfdfff9f9fffffffffdfff",
  "ffffbfffbfbfffffdfffff9fff9f9fffdfffffffbfffffffffdfffffffdfffffdg11/dfffdfdfffffffffb",
  "f9fff9f9g11/dfffffff55d5df5ddd5g12/bbg17/77f77555d55ffffff7fff77ff7f7fdf7ff7ffffff557d",
  "dfffffff5f5f75fddfffffffff3f7f77ffffffbfdffdg36/33ff7ff3ff7bfdfffdf51ff3555ff5ffffff33",
  "7ffbfbfffbff7f775ffff3777f77g24/3f1f71ffffff3f3ff3915f7dfffffff5fd75g13/5f97ffffb7ff7f",
  "f7ffffffbf5fff1fff971fff97g12/bffff77fffbfff5fd75fffffffdfffdg16/77fffffdfffff9f7ff75f",
  "fffffffbg15/3fff7f7fff7fbg10/bff7f77ff7f7fffffff3f7f77ffff7bff7ff77f3ff3g12/7f7f777fff",
  "f7g20/bf7bff7ff7ffffff"]

/-- Packed bitset 4 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask4 : Nat := sunMask% [
  "g18/bg16/bg18/bfffffbffffbg17/bg42/bfbffbg13/dfddg14/dg38/dg20/dfffdfdffddg10/dg68/bff",
  "f3fbfb7bfbfffbg16/7fffff7g15/bg42/bg12/7fffffffffdf5ff7g11/5ff7g65/dg15/dg13/5g11/7ff5",
  "g21/7g17/7g53/7fffff7ffffffdfdf55g18/dg15/5g11/55fffff7fffffffffd7g16/ddg17/5g11/7g25/",
  "dfff55g16/5ffffdfffffffdg17/7fffbfbfffffffffbff3g40/bg36/7ffff7g23/3g15/d75fffff3fffff",
  "ffffdg34/df7g13/dfdfffffbbf35fff75ffffffdfff7g13/7ffffdbfffff3fbf73ffff7fffffffffbffff",
  "ffffbg19/bfffbffbg41/bffbg47/bg13/d9d55f7g11/dfffffffff7fbff7ffdfdg16/df5ff3ff77fbfbg1",
  "1/bf5g23/dg10/5fffffffffbf77g167/7g17/7ffffffffbg26/7ffbfffffdg29/dff7g17/dg325/dfb7g1",
  "4/dg29/bfb7ffffdfffffff7ffff7g29/7ffffdfdg10/7ffffffff5ff5g20/7g11/dfdg16/df5g20/dg17/",
  "5dg34/dg178/bfffff3ffbfffffffbg12/bg26/bf3g36/bfbfff3ffff37g13/dffdf7g10/bffbfffffffbb",
  "ffbfffdfbg14/bfffffbfff7bg15/bfbffff7dffffff5fdffdf5dffdffffffffdffffffbff9ffff9ddg155",
  "/ddfddg12/7g11/77g24/dfdffffff7ffffffffdffffdfffdfffff7g13/ddfffffffff7fffffffdffdffff",
  "fdg14/dfdffbg17/bfbg28/dfdfbg13/dffffffbffffffdg25/dfffff9ffdg309/bfffdg31/9bg17/dffff",
  "ffffbfffbg11/bf9fdg28/dg16/bdg156/5ffddf7fff7g13/bg38/77ffff7g14/dffdg11/7dfdg64/33fff",
  "ff3fffbg24/b3fffbfbg20/77g24/7fff7fffffff3ffff3ddg13/df5g13/7f97ffffbfff7ff7ffffffbg16",
  "/7g26/dff75fffffffdfffdg23/dfffff9f7g12/bg21/7fffffbg29/bfff77ffff7fffffffffbff7g12/7f",
  "ff777g25/bf7g13/"]

/-- Packed bitset 5 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask5 : Nat := sunMask% [
  "g18/bg35/bg28/bg42/bfbffbg21/dfdfffffffdg38/dg20/dfffdfdffddg10/dffdfffdg65/7fffb7g12/",
  "7g10/7g21/bfffff7g32/7g16/77ffffffff7f7fff7dg12/7g65/dg27/7f5g11/7g23/d5g16/77g16/77ff",
  "ffffdf7dg20/dg10/7ffffffdf5fd7g18/dg15/5g11/77fbf9f1fffffffffd7g31/dff95g10/b7g25/dfff",
  "dg16/b5ffffdfffffff9g14/7ff7g15/bff3g22/bffffffff7g39/7fffff7ffff7ffffffbf3bg13/3g16/7",
  "7ff7ff7fffffffffdg24/7fffffffff5f7g15/7fff7fffff5fff75ffffffdg31/7f77ff7f75g17/9g19/bf",
  "ffbffbg35/dfffffbff9g20/dfffffffffdf9fdg12/bg16/77fdfffdfffffffdg11/bfffffdfffffffff5g",
  "10/7g24/dg14/dffffffffdg10/7fffffffffbf77g167/7g16/77ffffffffbg29/3fffffdg29/dff7g345/",
  "b7g23/7g21/7b7ffffdg10/7f7g29/7ffffffdffffffff7f77fffffff77g22/7fffff7fffffdg18/7g17/7",
  "ffffdg17/5g35/d7g177/bfffff3ffbg20/bffbg20/7g17/7g23/bfbfff3fffff7g29/bffbffffffffbffb",
  "fffffbg14/bffbg25/bg12/7ffffff7g22/bffffbg164/7fffffffff7g12/7g14/ddffffffff5fdg20/dff",
  "fdf77ff7g13/ddg17/dffdfffffdg19/9dfdg14/bfbg28/ddg27/dffdg25/9fffdf9ffdg90/7fffddg58/d",
  "g31/7g15/bg17/7g11/3fffff7fffffbg35/3g11/3f7g20/9dbg27/9bffffffffbffffffffdg21/dfbffff",
  "dg28/dffbf9g11/bdfdg18/dg11/dg35/dg17/dg47/dg21/77ffffdfdd5g12/bbg20/7g23/7g13/557fdff",
  "fffffff7ffffdg71/bg11/dfff3g26/7ff7fffffff77f77g24/bf3f71ffffff3fbff3d57ffdg49/dfffdff",
  "fffffffdg27/dfffdfffffffdg27/dg11/dg24/7fff7fffffffbg15/77g22/7fffffff7fbg15/7ffff7fff",
  "ff7g20/bf7fff7ff7ffffff"]

/-- Packed bitset 6 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask6 : Nat := sunMask% [
  "g151/dfdg38/dfffffffffdg13/dfffffddfffdddfdddg13/dfffdg24/dg20/bg19/7ffff7g12/7ff7f7ff",
  "fff7g21/7fffff7g32/7g26/7f7fff7g71/7fffff7g29/7f7g11/7g23/d5g17/7g10/dffffff7ffffd7ff7",
  "g21/dg10/7ffffffdf5fd7g18/dg27/77fbf9f1g25/bfbd9ffffffdfffffdff95g10/b7g25/dg20/b73g11",
  "/bg21/bfbg17/7g17/bff7bf3ff7g27/7f7fffffffff7fffff7ffff7ffffffbf3bg13/3g16/77ff7ff7g34",
  "/7f5f5f77ff5f7g19/5f7ffd5f7d75ffffffdg31/7f77g23/9g19/bfffbffbg39/dfbff9g19/ddffffffff",
  "fdf9g14/bg16/77f5fffdg15/bfffbff7ffdfffdf7fff5f3fb7fffff7g24/dg14/dffffffffdffffffffbb",
  "7fffffffff9f77g158/bffffffff7g16/77ffffffffbbfdffffffff5f77g14/bfffffdg29/dff7g14/dffd",
  "g343/dfffdffff7g22/b7fff7dg10/7f77g28/7ffffffdfffffffdg11/77f7g20/7ff7ffffffffdg18/7f5",
  "g15/7f7ffdg17/5dg19/7ffffdg12/dg159/dfdg13/bfffff3fff7fffffdfffffff7fff7ffff95g13/dfdd",
  "7f5fffffdffdg32/bfbfff3fdfff7g18/5fdg19/b37fffffdfbf9g12/bg28/bfffdffffffff5ffffff5fff",
  "dfffffffffbfbffffff9ffff9ddg161/77ff7g18/77fffffffffdffffd5ffffffff5fdg20/dfffdf77ff7g",
  "13/5dg16/ddffdfffffdg19/9dfdg14/bg23/bfbff9fdddg26/dfddg25/9fffff99bdg69/7g20/7fffddg1",
  "1/dg15/7g24/dg167/dbg27/9bffffffffbffffffffdg12/bffffffffdfbff9fdg28/dffbf9g11/bdg52/d",
  "fffffdg35/dg35/dfffffdg19/77ffff5ddd5g12/bbg20/77575d77g16/7fdf7ff7ffffff557ddfffffff5",
  "f5ff7fddfffffffffbf7f7fffffffbfdffdg36/33ff7ffbfffbfdfffdf5fff3575ff7g20/7f775ffffb777",
  "f77g24/bf1f71ffffff3fbff3d5g37/bg13/bfdfff9fffdfffffdg27/dfdfdfffffffdg27/dg20/bg27/bg",
  "15/77ffff7g17/7ffffff77fbg21/7g25/bf7g13/"]

/-- Packed bitset 7 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask7 : Nat := sunMask% [
  "ffffffffdfdg13/7fff77ffffffff5fd7ffffff7f5f577f5f5g11/7fff5d7ffffdff7f7f5g15/ddg10/5d7",
  "7ffddff7f5fff7g18/dfddg37/dffdfdfffddg17/dfddfffdddfdddfffffffdfffdg30/ddg156/7f5df77g",
  "19/7fffff7ffffffffdfffdffff7g14/7ff7ffdffdffd7ffff77ffdg13/5g11/57f7dfffffff5ff7g24/dg",
  "17/7ffffffffdfffff7fffff5ff5df5g21/df7ffdff7ff7ffffffdf5ff5ffdg15/dg27/dbf9f9f9g19/bff",
  "fff9fbd9ffffffd9dfd9dfd9dfffffffbbfbg14/ddffddffffffd9dff9dfdfdffffffffdd9fbfffbfff9dg",
  "24/bg15/7ff77g12/33bf7bf33ff37f7f7g15/bfffbb7ffb7f7f7fffffff33ff73g12/b33bffbbfbffb37f",
  "7fbbg51/ddfddffdfdfffffddg20/dffdfddffdfdffffffdg23/dfddfdg163/dfdd5f5f9fdg13/bfbfffbf",
  "ffffdfffdf75dd5fb3bffff5ddffffffff3bg28/11fd5fddddffffffff119fffffffff91ffffbg11/5fdfd",
  "f1fffdg12/b3ff77g11/5g12/3ffb7fffffffb3fb7fd5fdff5dfdfdfffdddffffff9bffdfd5fddfffffff9",
  "bf9fdf9f9ff19ff7f73ffdffffffff9bffdf7g21/7g13/11bd5f55f55ffbbdffffffff3bb7ffddffff93ff",
  "dg13/11f75g19/9dbfdf11f7ff3g155/3fff1fffff9g12/bbfff3bbfffff5fff5g12/7g11/33fbfbf7ffff",
  "1dfdf9f5fff5ffffff3ffff3g19/9fff933ffff51g11/1fd75f37g16/3fbf7fffffff57fd7ff795fffffff",
  "ff3bfffffffffbbb7ffd7dfffbfffff77f77fffffffbfffdg14/bd7ffffdfffffffff1ffdffffffff57d5g",
  "20/7ff7fffff7ff55fdg15/7f5ffffffff7fffff55f5ffdfdffff7f5ffffffff7dg16/7ff7fffddfff55ff",
  "fffffdg158/5dfdg13/bbfffb7fff7ff1ffd3339fd333bb733ff95fffffff33fb7b559d5f5fbdfb55fd57f",
  "fffffb7bf7b5dffdg13/bbbffb31df7g14/3bff9f159g14/bbfbfb3bfffff15bf9g12/1f9dffffffff77g1",
  "0/3b3ffbg12/1f1ff9f5dg10/559fbbbbbfbbfffff91g156/7fdff77g21/7ffffff75ff5ff5fd5777ff57f",
  "5fdg13/755ffffdfffdf77ff7g13/5dfdfffffffff5ffffddffdfdffff77g12/7ddff35bd9g12/33fffb7f",
  "fffbfffbd9ffffff733bff1f59dfffffffb3fbfb571dfffbfdf9f7fddg13/57fdffffffff9bfff99b99ff3",
  "3g53/77fffffffff55ffff5f5g10/7ff7fddddff7ffffffdfdg14/55ddg14/dfddff5d5g160/9bff9ffddg",
  "27/9fff9fbbffbffffffffddg14/ddddffdfbdf9fdfdfffffffffbbffbg12/d9ddf9fffffffbbfffdbg15/",
  "dg23/bfffffbfffffdfffbf9fffffffffbg15/dfffffdfffdfdfffdg11/9g15/bfbfdfbf9fffffffdg11/1",
  "7df9f1dddbg12/bbfffbg18/555d5dg12/77ff7f557fdf197ff9557fdfffffff135f79dddfdfffffffb3ff",
  "7bbfffffb9dffff1ffdg31/33ff7f3bff7bf5dff1111ff3111ff1g12/33fffb773f7f1f3dfd757f77fffff",
  "f1g17/bf1d71ddddfd1f5fff91g13/dfdfbg16/bffbfffffffffbfbfbbbfbf9bffdfd9ff9ffffffffbffff",
  "bdfffff9ffdffdffdfdffffff9bfff9g13/bfbfb9bf9f9ffffff9bg12/bffbg18/7fffffbg10/37fff777f",
  "ff7g13/3fbf7b7fbfffbfbffbg12/3fff737g11/bfff73fffffbffbf7f7g11/"]

/-- Packed bitset 8 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask8 : Nat := sunMask% [
  "g24/7g27/77ffff7g11/7fffff7fffffff7fff7g43/7g18/dfdg38/dffdfdffffdg19/ddfffdddfdddg42/",
  "ddg156/7f7fff7g61/7fffffffff7fffff7g29/7f7g11/7g24/dg17/7g23/5ff7g21/df7fffff7ff7fffff",
  "fdf5ff7ffdg15/dg30/bf9fdg25/bfbd9ffffffdffffddff9dffffffffbfbg14/dfffdfffffffdffffffff",
  "fdg10/9fbfffbfffbg25/bg15/7ff77g13/7bf7bff7ff3ff7f7g25/7f7f7fffffff3bg16/bf3bffbffbfff",
  "3ff7g61/dg34/ddffdfdffffffdg198/5fffdg19/bfffffdfffdf7dff5fb7g16/bbg28/99g17/1g10/91ff",
  "ffbg17/dg20/7g29/7g11/7fffffff5dfffffffdffffffffdfffdffdfddg14/dffff5dff7f7g13/bg26/7g",
  "20/5f75g14/bf7fffdg23/3ff7g20/dffdg191/bfbfffffdfffdg25/bg11/dfff9g17/bg23/9fbfffffbg1",
  "7/bg29/dffffffff7g20/bbf7fff7g11/7f77fffffffbg20/7g14/9g11/77f7g20/7ff7fffff7ffdg18/7f",
  "5g15/7f7ffdffffff7f5ffffffff7dg19/7ffffdfff55fffffffdg159/dfdg13/bfffff7fff7g13/3ffb7f",
  "bff95g15/dd7f5fffffdffdffffffffbg23/bfbfff3fdf7g14/3fffff5fdg15/bfffb3bg22/bg23/3ffffb",
  "g12/1ffffbf5g22/bfffff99g161/77g21/7g10/dffdfdfffffffff5fdg20/dfffff77ff7g13/5dfdg14/d",
  "dffdg43/bfffbfffffffffbd9fffffffbfbff9fdddffffffffbfbg13/9fffddg16/dffffffff9fffff9bb9",
  "fffbg65/7ffffff5g13/7fffddg27/7g24/5g164/bffdg28/9ffffffbffbffffffffdg21/dfbff9fdg11/b",
  "bffbg12/dffff9fffffffbbfffdbg39/bfffffbfffffdfffff9g35/dg17/bg15/bfbfffbf9g19/77ffff1d",
  "fdg13/bbg22/575dfdg20/7fffffffff557fdfffffff5f5ffffddfffffffffbg11/b9g40/33ff7ffbfffbf",
  "dfffdf59ff3575ff5g13/bffffff7f7f1ffffd777f77ffffff5g17/bf1d71ffffff1fdfff91g37/bffffff",
  "fffbfbfffffffdfffdfdg33/dfdg31/bfffdfffffffbg12/bffbg24/bg10/bffff77ffff7g15/bf7ffffff",
  "fbfbffbg17/b7g25/bf7g13/"]

/-- Packed bitset 9 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask9 : Nat := sunMask% [
  "ffffff31b95bffffff71395fb9bbf933ff7f393b71f57fd5f37953b1fd5131f9f1353951b939717ffff931",
  "3b51f9f9d9ffffff757d55fffffffdb9f9b939f1313f7131ff5f31f977bf7f739f1d59g12/991bf1bbfb7b",
  "bb3f73f91b599b59f399ff5399f951991951991f71995ffd9939d1999bd99bf9dfdd5d75g12/9919f1ffff",
  "ff999fddd9f9573f3f7f1f195fffffffff795f1f9bff3ffb7f1fff5fff1bff5f5d5f9ff95f1ffb5f1f195f",
  "1f19ff1f1fff1f39df9f99df1f19df5f7d5g13/1f19ffffffff1f9f5f1ff95g145/777fff15f9d9ffffff5",
  "979df1f1bd177ffff999bd9f33bf357ffd7f3fff311f9d11119d1b9f9f9111ff91139d399b9fb1119d3555",
  "dd5g12/1f7ff1111ff1f11ff5g12/11f979fffffff5fd5f99fbd933fbfb11fb51fdffdd13f953d1f951fff",
  "95591f95519f971ffffff19f951ddfddd99f9d355ff57ffffff99f97399f9ff59ff71ffffff11f9573f7f7",
  "3111959fffffff13bdf111f5133fb7f555f55f31f511f5953d5ff5531f951111951dfddfd111ff91979519",
  "999d991f9f3555d55ffffffbb3bfbfffffff15f71119f55d1f95f777f77555d7dffffffdf7d7fdddffd7ff",
  "f7fdddffdf55f75575d77ddff75ddfdfdffffff7f7f7755dffd557d75fdfdfd555df7555d75g12/5dfdf57",
  "77f77f55f7575fdf7ffffff3fb959ffffff51f95f113b55f3fbfb111b53f99bf9337bf3f1f95199f9d91ff",
  "9d1191971511ff91139519999dd555dd7777f77ffffff991971ffffff173f71111f551ff977ff7f77551ff",
  "9ffffff513fff511f73f3ff7b191f71f11f71337f7f99ff711fff71131f71ffffff1f1ff9333fffffffff1",
  "11ff3557f75fffffff91f7119fff1119f71191f7711ff77733fff11395fffffff7539dfb33b7f77ff7f55f",
  "f5ff11b5f13595f91fd5f11f95f93f97f19f97f519fffff3d5fb999df1199df557d5fffffff9b197ff999f",
  "f191f7f111f5f11f95fff3f73ff3bfbg14/1b53fffb7bff5b51ff1b51ff5953fff95ffffbf3ff1f53ff99f",
  "9ff1ff9fffffffffdd9ffbbf3ff7f77ffffffff1971ff1ff1g15/9d7g144/333f73g12/51397f3f3b73bbf",
  "bfb113b71f57f75f37973b3fb7311f9f1113971193971153ffbffffffb9b9f93f3bf3g12/d939711939f11",
  "13ff1133f7599f9ff373f7715197dffffff557d7f155ff5bffbff555f75f51b75g12/15f9771d19751d19f",
  "f373fff15397dffffff15f9f7g12/9d1d751d1df5151f75159f7555fb77777f77111959ffffff513b5f511",
  "b5177ff7f111b51f33b7313595391fb519ff9d9131951191971f1fff9113951bbbbfb91dbdfdf5d55fffff",
  "fb9397119f9f1111f7115ff5551f957g144/bfbfff13995fffffffd3f95f13bfdf33fb7g13/33d95f9ff95",
  "f33fb7fffffff1b997f139fff17b95fdffddf3ffbfff7df5fffffff9f997f3bbbff33bf7f139f5f93f9df3",
  "3fff355f9fffffffff3f9ff13fbf133fbff99fbf9f1fbf1ffffff91f9f511f9f1ffffff19f9f11ffff911f",
  "df199f9fd1ff9f355fdf5g18/11fff111fff5ffffff333f7313f9f9ffffffdbb9dfdfdfddffffff133b51f",
  "b1b571359d3d7fd555bf9519b99d91b197133fff9ffffff9bb9d91319d35f5d55ffffff9b99751b3dff179",
  "f73131ff517f977777f77777f7fffffff5dff5f555f5577ff7f555f75ff5f55fffffff5ff5555ff55f55f5",
  "5ffffff555ffd757f55dddfdd555fd7d55f5fffffffff7f777d5ffddddffdffffff55ff57ffffff999bd9f",
  "ffffff9ffdf999bd9fffffffffbd9f99fd9dbd9db9df9d99df9d999d9f9b999f9dd9ff9f9b9d99999d9999",
  "fdbg12/9999f99b99f9fbfffbf99ffdbfffdff3ff73f35dfffffffff37d7ff15f71f3ff7bf55f73fbfffbf",
  "37df3f1fd71f1fdf1f5fd71ffddf1f17ff9f17d7ff9fdf9fffffff55f75g13/b7ff3f95ff9f9dffdf5fdf7",
  "g144/3f3ffb1119f9ffffff5f39ff111bf9bbfbfb111bf9ff3ffbf35ffbf1f9fd11f9ff9999f93b3bff513",
  "ff911b9f99999fd9bbbfb555dfdffffff9919f9ffffff113ff9131fff1ffbg146/337ff3111d59ffffff5f",
  "3f5f111f7133ff7b111f5ff9ff73575d7397ff5111ff51115d51193d71119ff9117ddf999fd9511df3555d",
  "75ffffffb91d793f3ff3111f71ffffff11fff733ff7g13/513d5f99ffdfbbfffb111fd1f11fd1135df7fff",
  "fff11fdd199fdd9191d711f1ff9113d519fddd9115dd35f5d55ffffff9d1d715d5df51f1f71115f5599fdd",
  "ffbbg16/9b9ff9b9bf9bbfffbd99bf9f9dbf99ff9fb99fdf9bbfbfb9f99f9999ff9999ffd99f9f9b99bf99",
  "999fbg13/bbbfb9999f9ffffff9b9ffd99f9ff7f3f73g12/7f3b7fbfbbffbffb7b3ffb73ff3b733f7b7fbf",
  "fb733ffb733f3f733f3bf33f3ffb3f3bf3ffbbfbbfbbfb7f7f77ffffffbf3b773f3bf33f3f7b3f3f773ffb",
  "77"]

/-- Packed bitset 10 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask10 : Nat := sunMask% [
  "ffffff31395bffffff71395fb9bbf933fb7f313b51f57f55f37953b1f95131f9f13139513939713ffff931",
  "3951f9b9d9ffffff757d55fffffff9b9f93939f1313f7131ff5f31f977bf3f739f1959g12/991bf1bbfb7b",
  "bb3b73f91b519b59f399ff5399f951991951991f71991ff99939519999d999f9dfdd5d75g12/9919f1ffff",
  "ff999fdd99f9573f3f7f1f195fffffffff395f1f1bff3ffb7f1fff5fff1bff5f5d5f9ff95f1ff95f1f195f",
  "1f197f1f1fff1f395f9f99df1f19df5f5d5g13/1f19ffffffff1f1f5f1ff95g145/777fff11f9d9ffffff5",
  "139df1f1bd177ffff999bd9f33bf357fdd7f3fbf311f9d11119d199f9f9111ff91139d39999db1119d3555",
  "dd5g12/1f1ff1111ff1f11ff5g12/11f959fffffff5fd5f99fbd933fbfb11fb51fdffdd13f95391f951fff",
  "95111f95119f971ffffff11f951ddfddd11f9d355fd57ffffff99f97319f9ff11ff71ffffff11f9573f3f7",
  "3111959fffffff1395f111f5133fb7f555f55f11f511f5953d5ff5511f951111951dfddfd111ff91139519",
  "999d911f9d3555d55ffffffbb3b73fffffff11f71111f5511f95f777f77555d7dffffff5f7d7fdddffd7ff",
  "f7fdddffdf55f75575d77d5fd75ddfdfdffffff7f7f77555ffd557d75ddfdfd555df7555d75g12/5dfdf57",
  "77f77f55f7555fdf7ffffff1f1959ffffff51f95f111b51f3fbfb111b53f99bf9337b73f1f95199f9d91ff",
  "951191971111ff91139519999d9555dd7777f77ffffff991971ffffff111f71111f551ff977f77f77111ff",
  "9ffffff513f7f111f73f3ff7b111f71f11f71337f7f91ff711fff71111f71ffffff1f1ff9333fffffffff1",
  "11ff3555f75fffffff91f7119fff1111f71111f7711ff77333fff11195fffffff51395f333b7f77ff7f55f",
  "f5ff11b5f13595f91f95f11f95f11f95f19f97f111fffff395f9999df1119df555d5fffffff99197ff919f",
  "f111f7f111f5f11f95fff3f73ff3bfbg14/1b53fffb7bff1b51ff1b51ff5953fff95ffffb73ff1f53ff99f",
  "9ff1ff9fffffffff9d9ff3bf3ff7f77ffffffff1971ff1ff1g15/957g144/333f73g12/51397f3f3b73bbf",
  "bfb113b71f57f75f37973b3fb7311f971113971193971113ffbffffff99b9f93f3bf3g12/9939711939f11",
  "13ff1113f7599f9ff373f7715197dffffff557d7f151ff5bffbff555f75f51b75g12/15f9771519751d19f",
  "f373fff153975ffffff15f9f7g12/9d19751d19f5151f75151f7515f977777f77111959ffffff51395f111",
  "b5177ff7f111b51f33b7313595391f9519ff9d9111951191971f1fff9113951bbbbfb1119df5f5d55fffff",
  "f99197119f9f1111f7111ff5511f957g144/bfbfff13995fffffff53b95f139f5f33fb7g13/13d95f93f95",
  "f33fb7fffffff1b997f139fff13b95fdffddf3ffbfff7dd5fffffff9b997f3bbbff33bf7f139f5f13f95f3",
  "3fff311f9fffffffff1f9ff11fbf133fbff99fbf9f1fbf1ffffff91f9f111f9f1ffffff19f9f11ffff911f",
  "9f199f9f91ff9f355fdf5g18/11fff111fff5ffffff333f7313f9f9ffffffdbb9dfdfdfddffffff131b51f",
  "31b53135953d7fd5513f9519b99d91b197113fff9ffffff9b99d91319d35f5d55ffffff9b19711b19ff131",
  "f73131ff513f977777f77777f7fffffff557f5f555f5577ff7f555f55ff5f55ffffffd5ff5555ff55f55f5",
  "5ffffff555ffd557f55dddfdd555fd7555f5fffffffff7f775d5ff5dddffdffffff55ff57ffffff9999d9f",
  "fffffd9bfdf999bd9fffffffffbd9f99bd99bd9db99f9d999f9d99999f99999f9999ff9f9b9d99999d9999",
  "fdbg12/9999f99999f9fbfffbf99ffd9fffdff3ff73f15dfffffffff17d7ff15f71f3ff7bf15f73fbfffbf",
  "35d73f1fd71f1fd71f1fd71ff5d71f15ff9f17d7ff9fdf9fffffff55d75g13/b7ff3f15ff1f9dffdf1fd77",
  "g144/3f3ffb1119f9ffffff5f39ff111bf9bbfbfb111bf9ff3bfbf35ffbf1f9f911f9ff9999f93b3bff111",
  "ff91139f99999f99999fb555dfdffffff9919f9ffffff111ff9111fff1ff9g146/333ff3111d59ffffff5f",
  "3d5f111f5133ff7b111f5ff1ff53135d5391ff5111fd51111d51191d71111ff9113d5f999dd9111df3555d",
  "75ffffff991d713f3ff3111f71ffffff11fff733ff7g13/513d5f99ffdfbbfffb111f51f11f51135df3fff",
  "fff11fd5199fdd9191d711f1ff9113d519f9dd9111dd3555d55ffffff991d715d5df51f1f71111f5599fdd",
  "ffbbffbg13/9b9ff999bf9bbfbfb999bf9f99bf99bd9fb99f9f9bbfbfb9f99f9999ff9999ff999f9f99999",
  "f99999fbg13/bbbfb9999f9ffffff999ffd99f9ff3f3f73g12/7f3b7fbfbbff3ffb7b3ffb73ff3b733f7b7",
  "fbffb733ffb733f3f733f3b733f3ffb3f3bf3ffbbfbbfbbfb7f7f77ffffffbf3b733f3bf33f3f733f3f773",
  "ffb77"]

/-- Packed bitset 11 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask11 : Nat := sunMask% [
  "ffffff7dff5bg17/b37ffffffbf73f5ffd7f7ff53bfffdf35fffbb7bf73fdbf777ffffb77ff7g13/77fff7",
  "fffffffdbffbfdffffbfbf7f35ff5f35ff7fffff77dffd5g18/7ffff7fffff77fdff5ddffdf7dfffdfddff",
  "5fffff77ffff77ddfffdddfdd5g12/dffdf5g13/dfdffffffffddffddddfd5g291/7fffdffbd9g15/bf3ff",
  "ffffffdfddffffff7fffd7fffffbffffff7ffbf3fffdfd5f5ffd7f7ff7ffffff5f5ff35fddd5g12/5f7ff9",
  "ffdff9ff7ff7g12/9bf9f9g13/bffffbbfbfffbfbd9ffffff9bffdbdff9dbffffffbbfbfffbfdf9ffffffd",
  "ffdddg12/dg11/9bf9fbbbfbffdbfffbfffffffbf9dfff7f73135959g13/3ff7333fbfffffffff39f593f7",
  "b73ffffdf75ff5fffffffffddfd115ff95d7f55fffffff1fff3fffff7ffffffbb3bfbfffffff15f71119f5",
  "5d1f97fffff777ffd7g30/dffff755fff7fdfffffdg17/7ffffd5ffd75ffffff5fffff5ffdf5g12/5ffdfd",
  "7fff77ffff757ffdg11/9f9g13/bfbf7f3fbfbf1dbf3f9dbf9f3fbf3fffffff9fff9fffbf3fffffff3bff9",
  "f5fff5g13/7fff7fffffff99ff1g11/3f19ff5fff9ffffffff75fffdg25/9fff7f7df75337f7fffffff3ff",
  "f7d33bf77g11/dg13/11ff777fff5fffffff91f77bfffff3b9f75391f77bdff7ff3ffff11fbg15/3fb7f77",
  "ff7fffff5ff5ff5f33fb7fbfffdfb9ffdfb3fb7ffbfdff55fffffffd5fffffff11ffdfd7fddfffffff9bff",
  "fff9f9ff3bff7f11ff5ff3fbffff3ff3g22/77fffb7bffffffff9bd1ff5f57fffbdfffffffffbf73ff9ff9",
  "ff1ff9g14/bff3g14/1ff1ff1ff9g15/bdg146/3ff73g21/b73bbfbfbf5ff75fffffffffd77bffbfb91fff",
  "9f3ff73fbfdff95fffbg12/bffff3g12/dff97199fff9b3fffbf3ff7ffffffff77ffff77f7g14/7fff7fff",
  "ffff57f7ff7bf7g14/5ff7fffff77ffffffff3ffff77f7ffffffff5fff7g13/d3f7fff7ffff57f77f5ff75",
  "f7ff7ff77fff7f5g16/7ffff77fffff55ffff7g22/77fffffd5ffff5ffff7f7g10/7dfffffddg17/dfff55",
  "fff7fffff75fdg152/57df5g14/7ffff33fbg14/33d95f9ff9dfbbg11/b9dff5f9fff57fd5fffffffbffff",
  "ff7dfdfffffffbfbb7f3fbfff33ff7f33bfff93fbdff3ffff55fdg15/bffff33fbg20/9ff9ff99g16/3fff",
  "ff5ffdffffffff1fffff57g22/91ffff55g11/33fff13fbf9g29/dffdff7335bf3dffffffbfff9bbbbfffb",
  "1ff13ffff9g12/1f3ff3g12/9bbbf5fbbfff1ffff39b9ffd57g10/7f7f7g17/777fff7fff5f75ffdf5g11/",
  "dfdffffdg12/5f5fff7f7g15/dfdfdfffffffff7f77ffdffddffffdffffff5fff5g26/bfffbfffffffffbd",
  "9ffffffdbd9db9ff9dfbdffdfbffbfbfffffffdfff9fdfdddffffff999fdbg12/999ff99b99fffbfffbg10",
  "/dff7ff77g19/7ff77fffffff55f77fffffff77ff7fffdfff5fffdffffffffddfff7g23/7dff5g20/5ffdf",
  "ddffdf5fdg148/3ffb5159fdg13/7fffffbfbfbf31bf9ffbffbfffffffff9ff51g11/b3fff5f3ffb55fdff",
  "ffffffdbbffbg12/d919f9fffffff3bffb53dfff5g150/77ff7f15dd9g28/dfffffff575df7ffffff1fffd",
  "b33fff3f93ff111bfff777fffffffff5f1ff3dfdffdffffffb93df9ffffffb99ff9ffffff11g29/bffffbb",
  "fffbf11ff1f19ff313fdf7ffffff11fff9bbfffbfb1d711f3ff9757f77ffffffd15ff3g14/1d715dddfd1f",
  "1ff1115f7599fdg29/bfffffffff9fbfffdfbfdbff9ffffffffbbg11/9fffd99fffdddfdffffffff9g18/b",
  "fbff99f9fdffffff9bfffdf9ffffffbffbg21/bffbffbfbfffb77ffff773ffb7g13/3fbf7bffbff3ffbffb",
  "g12/bfffff7g11/bfbb777ffbfb3fbf7b7fbff73ffb7f"]

/-- Packed bitset 12 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask12 : Nat := sunMask% [
  "g10/dg20/7fffffffff7fdffd7f7ff57ffffdffffffff7ff7ffdff77fffffff7ff7g26/dfffffdffffffff",
  "7ff5ffffffff7fffffffdffddg23/7ffffff7ffffdfdffdf7dfffdg11/7fffff77ddfffdddfdd5g12/dffd",
  "g26/ddffffddg302/ddg26/dfdfffffff7fffd7g12/7g10/d5f7ffd7f7ff7ffffffff7ff7ffdfdg13/5fff",
  "fdg11/7g12/bbfbg20/bbfffffbfbdbffffffdbffdbdffbdfffffffbbfbfffbfffbg10/ddg12/dg11/9ff9",
  "fbg19/bffdfffffffdfd9ddg18/33g11/3ff5g11/dg19/597ff95f7f5ffffffff5g16/bbbbfffffffff15f",
  "7199g16/7g34/dffff775fff7g25/7ffffd5ffd7fffffff5fffff7g17/5ffdfd7ffff7fffff77g156/7g29",
  "/dfffff7fffff37g17/bg28/11g16/91g10/b9ffffbfffffdg10/13g22/77ff7ffffffff5ff5fffffffbg1",
  "8/bfdff5dfffffffdffffffff99ffffd7ffdfffffff9bfffff9fdffffffff5ffffff7fbg47/bf7ff5f57ff",
  "fbdfffffffffbf7fff9fffff3ffdg14/bff7g20/5g170/bg24/bg10/5g25/7ff7bfffdff9dfffbg12/bfff",
  "f3g15/971ddfff9f7fffff7g17/77g28/57fffffff7g23/7g45/3f7fff7g10/5fff7f7ff7g39/5g35/dg11",
  "/7g11/dfffffddg17/dffff5g12/dg152/5fdfdg19/3g17/7fdf5g21/9dff7fbfff5ffd5fffffffbffffff",
  "fffdg11/7f3fbg15/9ffbdffbffff57fdg20/33g22/9ffdg20/3g17/9ffffff7g28/55g11/bbfff1bfbfbg",
  "29/dfffff7fbfbf3dg11/bbbbfffb1ff17ffffdg12/1f3ff3g12/bbbbf5fbbfff7ffff39bffff5g11/7g23",
  "/7g10/5ffffdg11/dg19/dfffff7g17/dfffdg12/7fffffddffffdffffff5fffdg182/77g10/7fffffffdg",
  "16/ddg27/7dg23/5g12/dg148/bfffdfddg21/bfffffbdg18/dg20/dfbfffddfdfffffffffbbg15/d9ddff",
  "fffffffbbfffdbffffdg156/35fdbg28/dfffffff575df7g12/33fffbf93ff119bfff777fffffffffdf1ff",
  "3dfdfffffffffbb3ffbfffffff9fff9ffffff11g34/bbfffbf15ffff1fff713g16/bbfffbfb1d711ffffd7",
  "77f77g26/1d7f5dddfd5f5ff191fff7g43/bfbfffffbffbffdg21/bfffd9bfffddg11/bg18/bfbffdffdfd",
  "ffffff9bfffffbffffffbffbg24/bffffffffbf7ffffff7g17/3fbf7bffbff7fffffbg12/bfffff7g11/bf",
  "bf77fffffb7fff7f7ffff7bffbff"]

/-- Packed bitset 13 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask13 : Nat := sunMask% [
  "g10/7g36/7ffff77g16/7fffff777g23/7g27/7f7fffff7fff7fffff77fffd5g18/7g18/dffdffffffdfdf",
  "ff7fffff7fffff77ddfffdg18/dffdg26/ddg308/ddg17/7g10/dg11/d7g24/df7ffdg12/df5ff7ffdfdg1",
  "3/dfffffffdg22/bf9fdg25/bfbd9ffffffdbfffbdff9dg10/bg32/dg11/bff9fbfffffffbfffbfffffffb",
  "g12/ddg37/9fffffbg24/d9fff9g13/bg18/bbfffffffff9fff9ddg14/77fffd7g30/dffff7f5fff7g25/7",
  "ffffdg12/5g23/dffffdfffff7fffff77g16/9g19/bfffbf9fffbg23/dg13/bbff9g32/9ff9g11/bfdg17/",
  "5g29/dfffff7ff7ff37f7g11/7g32/11g17/1f7ffffffffb9f7g11/7ff7fffff5g17/7ff7g14/5ff5ff7ff",
  "7g17/7fffffffddg16/dfffffd7fddg23/7fd5g12/3ff7g23/7g17/dff5f57ffffdfffffffffbfffff9ffd",
  "g20/bff7g14/1ff5ffdffdg189/bfbbbfffbg24/bffffbg12/bffffbg12/bffffbg19/bfffbbbfffbg20/7",
  "f7g26/dffffffff7g23/7g45/7f7g14/dfff7ffff7ff77g22/7fffff7g42/7g22/7g29/77g10/7g156/df5",
  "g19/3g17/7fdd5ffff9dg15/9dff5fbg15/bfffffffffdg13/bfbfff3fff7f7fffffbg12/5fdg15/bffff3",
  "3g22/bfffff9g17/3g17/1ffffff7g22/9g19/3g47/7bf3dg10/9ffbbffff3ff17ffffdg14/3ff3g12/dfb",
  "bfdffbfff7ffff7dg19/7g21/7g10/dffffdg11/dfdffffdg12/dg23/dfdfdfffffffff7fffffdffdfffff",
  "dffffff7g198/7fffffffdfff7g12/ddg27/7dg23/dg167/ddfdg19/bfffffbbff9fffffbfffffffffdffd",
  "g17/dfbffbg13/bbffbg12/dfddf9fffffffbfffbdg156/77ff7f1dfdbg36/575df7ffffff5g13/3ff119g",
  "16/5f1ff3dfdfffffffffbf3ff9ffffffb9bffdffffff73g29/bfffffffffbf9bff9f5fff357g10/17fff9",
  "ffffffff1d711ffff9g12/dg19/1d71ffffff3ffff3d5ffffbg32/bfffffffffbfffffdfffffff9g25/dg4",
  "3/9fdfdg13/bffffffbg24/bffbffffffffbffffff777g19/bf7fffbff7fffffbg12/bfffff7g23/7fbf7b",
  "fffff7bfff7f"]

/-- Packed bitset 14 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask14 : Nat := sunMask% [
  "g10/7g18/bf7g11/7fff7f7ff73g16/77ffbf7ffffffbg32/bffbg13/7fffff7ff7g10/d5g18/7g18/dffd",
  "f7dfffdffdffdg11/77ddfffdg18/dffdf5g24/ddfffdg304/ddg17/7g10/ddg10/d7g12/7ffffffffdfd5",
  "ffffdg14/7ff75fdfd5g12/dffffdg27/dfdg28/ddffffffdffffffffddg16/dfdg24/dg14/dg180/7g30/",
  "dffffff5fff7g30/dg12/5g28/dg11/57g14/9f9g15/bf7fbfffbf9fbfbfffff9f3fbf3fffffffdg21/dg1",
  "9/7fff7ffffffff9ff5g11/7f5dff7fffbg45/7ff7g23/7g26/11fff7g13/1fffffffff7fdf7f7f7fffbff",
  "f7g26/7ff7ff7ffffffffdff5ff5ff7ff7ffffffffdffdfffff7ffffdffddg16/dfffffd7fddg26/5g38/7",
  "7g17/5ff5f57ffffdg15/9g23/bff7g14/5ff5g21/bg147/bg25/b7bbbfffbg34/7g25/bffffbg15/bfbfb",
  "fffbf7fffff7g18/7f7g35/7g23/77g44/7g20/7ffff7fffffffff7g16/7fffff7g42/7g64/7g156/df5g1",
  "9/3g17/7fddg22/9dff7g17/bfffffffdfdg13/bfbfff7fff7f7g20/dg20/73g22/dff9fffdg16/7g17/df",
  "ffffd7g22/dg65/7ffff3dg13/bbffff3ff1fffffdg14/3ff3g14/bbf5ffbfff5ffff7g40/777fff7fffff",
  "fdffff7g31/dg23/dg16/7fffffdfffffdffffff7fff7g202/dg16/ddg28/dg23/dfffffdg160/bd9fdg19",
  "/bfffffbbff9fffffbfffffffff9g15/bbfffdfbg16/bbffbg12/dfdbf9g12/dfdg160/bfffbg37/75df7g",
  "10/df7ffffff93ff119g16/5f1ff3dfdffdffffffbf3df9fffffffddffdffffff73g29/bg11/9bff9f1fff",
  "357fff7fffffffdffffbffffffb1d715ffff9g32/5dfdddddfd7ffff7d55ffdbbg31/bfffffffff9g13/9g",
  "21/9fffdf9fffdg39/dfdg11/dfbg31/bffbffffffffbffffff7f7g17/3fff7fffbff7g18/bfffff7g11/b",
  "fbfffffffff7fff7ffffff73ffb7f"]

/-- Packed bitset 15 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask15 : Nat := sunMask% [
  "g10/5g20/7fffffffff7fdfff7f7ff77ffffdffdffffffff7fffff7g38/dg17/5fffff5ff7fffffffdfff5",
  "g18/7ffff7fffff77fdff5fdffdf7dfffdffdffdg13/ddg22/dffdg26/ddfffdddfddg295/dfffddg15/bf",
  "7g10/dg11/d7fffffbffffff7ffbfffffffd5f5ffdg12/7f7ff35fdfdg13/dffff9g168/dfdfddg13/bfff",
  "bfbg11/bffdg11/dg19/dddffdg31/bbbfbfffffffdfffddddffdd9f9ffffffff7fff7g35/775fff7fdg41",
  "/dfffffdffdg31/77ffdg11/9f9g15/bfffbfffbf9fbf3f9fbfff3fbf3fffffffdfffffffbfbfffffff7ff",
  "fdg31/99ffdg11/7f5dff5fff9ffffffff77g35/7ff7g23/7g26/51ffff7g11/99fffbfffff7fff7f7f7ff",
  "ffdff7fffffffb3g17/3ff7ff7g11/5ff5ffbffffbfffdfffffdffffffffbfdfff5g16/b5fffff7ffdffff",
  "fffbbfffff9fdg48/77g15/bf7ffdf77ffffdg11/7bff9fffff9ff9g14/bff3g14/9ff9ffdffbg16/dg173",
  "/73bg10/dg12/bffbfbg10/7ffffdg20/bffff3g15/9f99ffff9f7fffff7g18/7f7g26/57f7ff7ff7g23/7",
  "fffffffff7g46/57f77f5fff7f7ff7fffffff7f7g21/7fffffff7g89/7fffffffff7g155/57g22/33g16/3",
  "7fdg21/bfdff7g17/bffffff7ffdfffffffbffbffbg12/7ffffdfffdfffffff77fdg20/73g25/dfffdg16/",
  "7g23/77g23/5g22/dffbf9g29/dffffff7ffff3g14/bbffff1ff17ffff9g14/3ff3g14/bbfdffbfff7ffff",
  "7ffffff5g11/7g22/77g10/5g36/5g23/dg22/dfffffdg184/77fffffffdff77g11/7fffdg16/ddg28/dg2",
  "6/dfddffffffdg152/7f7g16/7fffffbfffff37g18/dg16/7fff5f3g15/dfbg15/d9dg15/57dfff5g156/3",
  "7ffbg28/dfffffff575df7g10/df3ffffbf93ff111g16/5f1ff3dfdfffffffffbbbffbfffffffdfffdffff",
  "ff11g175/bfffffffff9fffffffbfffff9g21/9fffdf9fffdg31/bfbfffffdfdg13/9g34/bffffffffb77f",
  "fffff7g17/3fbf7fffbff7g18/bfffff7g11/bfbfffffffff7fff7f7ffff7ffffff"]

/-- Packed bitset 16 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask16 : Nat := sunMask% [
  "g10/7bffffff7bff7fbbfffbfbg15/7ffff73bbff7g11/77ffbf777ffffbg18/7ffff7ffffffffbffbffff",
  "ff7fff777fff7g11/77fffd5g18/7g18/dfffffffff5g12/7ffff75ddfffdg12/dfffdfdffff5g24/ddg12",
  "/7f7g21/bbfffffb7g15/7f7fffff7g15/bfffffbg41/bg13/7g161/ddfffffffffdfffffff7g10/ddffff",
  "f7ffffd7g24/dfdffdg12/df5fd7fffff7g12/dffffdffdff5ff5g16/bf979fffffff7fd7fffffff7ffbfb",
  "fbfbd9ffffffdbfffbdff95g10/b77fffd79g18/dfffdf57g10/bffb739ffdfffffff5g14/7ff7ff5dg11/",
  "bffffbff7g17/1ff59f3g20/ddfdg29/7ffffffff3bg13/7fffff7ffffff7fff77ff5d7dfffffffffd7g18",
  "/dffff7f5f5d77ffff7g15/7f77dfdffdg12/5g23/dffffdff7f77ff7f75g15/959ffffff71f9ff77fff7f",
  "3fbfbf9bfffffffff73fbf3f9f97g19/5b9ff9g18/77fff7ffffffdf1f75g12/555f75g10/77fdfffdffff",
  "fffdffffffbffffbff7ff9fffdf5ff75f3ff7ffbff7g11/77g11/dg13/5dff7fffff5ffffffff9f75fffff",
  "ff5df75g13/7fffffdfd5g10/dfff7ff7ff7ff7ffdfffff5ff5ff7ff7fddff7g11/7ffffdffddg16/dffff",
  "fd7g22/ddff7ff5g12/7ff7g22/77fffffffffbddffffffff5f57ffff5fffffffff3fffff9ffdg29/7ffff",
  "ffff5ff5g320/7b7g10/d7g18/dffff7g21/3b77fffdg40/7f7fffbffdffff7fffff77fffffff77f77g19/",
  "7ff77f7ff7g20/7ff7fffffffff7ff7g25/7fffffffff7g10/77g16/7g159/df5g10/97f3fbfff3ffbg14/",
  "7fdd5ffff95g15/9d7f1fdg15/7fffffffdg13/7fbfbfff7fff7f7g11/bffffffdfdfffffffff3f9fff3ff",
  "ff33fbfffdfbfff7g10/bbfbg38/5fffffd7g22/dfffff55g10/7f7g45/7f7ff3dg13/bbffff3ff1fffffd",
  "g14/7ff7g12/dfbbffffbfff5ffff7dffffdfffffff7ff7fff7f7fffffff7fff7fffffff77ff7ffffffdff",
  "ff55g10/5g19/dddffdg12/dddfffdfdg14/7ffdffdfdfffdg37/bbbfbg18/dbd9ff9dfdg25/9g12/dfdg1",
  "5/9f9bff9fbdg21/7ff7fffddg11/dg27/7fffff7g14/7fffddg27/7dg23/dfffffdg160/9d9f9ffffffff",
  "fdfffffffffbfbfff9bff9fffffbg26/bfffdfbg33/9fdbf9g12/dfdg154/77ff7ffddd9g12/bbbffbg19/",
  "75ff3f7ffdfffffffff7fffff3ff1g18/5f5ff7dfdffdffffffbf3ff9bfbffffddffdg12/3fff7g16/dffb",
  "bg11/dfffdf5fff3575df7g20/1d715ffff9g32/1f71ffffff7ffff7d55f7dg43/dfffdfdfffffffdfffdf",
  "dg19/dg19/dg25/dfdg11/dffffffff7ff7g12/7fff7fffbbffbffbfffffbffffff77ff7fffffff7g11/77",
  "ffbff73g23/7ffff7g18/7fff7fff7ff7ffffff"]

/-- Packed bitset 17 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask17 : Nat := sunMask% [
  "g153/ddg37/dfffffffffdg19/ddfffdg16/dfdffffdg24/ddg12/7f7g29/7g23/7g63/bg175/ddg17/7g1",
  "0/dffffff7ffffd7g24/dg17/df5ff7g18/dfffffffdfffff5g16/bf9f9g25/bfbd9ffffffdfffffdff95g",
  "10/b7g31/d7g13/b73g11/7g14/7ff7ffddg19/7g17/9ff5bf3g20/ddg31/7ffffffff3bg13/7g16/77fff",
  "d7dg34/7f5fff77g29/dg12/5g23/dffffdffff77ffff75g17/9g19/bfffbf9bg39/dbbff9g30/df9ffdg2",
  "8/77fdfffdg22/7ffdfffdf7fff5g10/7g24/dg13/ddffffffffdffffffff9f7ffffffffddf77g19/dg20/",
  "7g23/7g17/7fffffffddg16/dfffffdg23/ddff7ffdg12/7ff7g22/77g20/5f77g14/3fffffdg32/7fffff",
  "fff7ff5g322/7g30/dffff7g21/3f7g47/7ffffffdg10/77fffffff77f7g20/7ff7ff7g26/7fffffffff7g",
  "28/7g20/7g17/7g159/df5g13/bfffff3ffbg14/7fdd5ffff95g15/dd7f1g41/bfbfff7fff7f7g18/dfdg1",
  "5/bffff33fbfffdfbg14/bffbg38/5ffffff7g22/dg169/7f7g19/77ff7ffffffdffff55g10/5g19/ddfff",
  "dg18/dfdg17/dffdfffffdg37/bfffbg18/dbd9fffffdg25/9g30/9f9fff9fbdg94/ddg52/dfffffdg160/",
  "9d9fdg19/bfbfff9bffffffffbg30/dfbg33/dffbf9g12/dfdg154/77ff7ffddddg37/75ff7g20/7ff7g20",
  "/5ff7dfdffdffffffbf3g10/ddffdg36/bbg11/dfffdf5fff3575ff7g20/5f775ffff9g32/1f71ffffff7f",
  "fff7d55f7dg49/dfffffffdfffffdg39/dg27/dg11/dg36/bg113/"]

/-- Packed bitset 18 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask18 : Nat := sunMask% [
  "g24/bbfffffbg22/bg28/bg32/bffbg33/ddg47/dg19/ddg20/dg31/ddg12/7f7g28/b7g45/bg55/7g180/",
  "7g17/7g50/5ff7g32/5g16/bf9fbfffffffffd7g31/dff9dg37/dfffdf7g14/b739ffdg22/7ff7fffdg11/",
  "bg25/bg26/ddg31/7ffffffff3bg13/7g12/7fff77ff5d7g10/dg24/7g27/7ff7dg17/dg31/7f77g23/bg1",
  "9/bfffbf9bg39/5bbffbg18/7ffff7ffffffdf1f7g29/77g25/bg15/7g68/bf7ffffffff7ff77g158/7ff7",
  "g22/77fffffffffbg28/3fffffdg32/7ffffffff7ff7g322/7g11/7g23/7g22/bfffffdg42/7g11/7fffff",
  "77fffffff77g22/7fffff7g36/7g28/7g198/df5g13/bfffff3g26/ddg15/ddff1g17/7g23/bfbfff7fff7",
  "f7g18/dg13/bffffffffbbfbfffdfbg14/bffbg38/5ffffff7g22/dg85/bbfffffff7g44/bg29/7fffffff",
  "ff7g12/7g14/dg11/dg19/ddg16/dddfffffdg17/dg46/bfbg29/dg56/9f9bff9fbdg90/7fffddg219/9d9",
  "fbfffffffffdg15/9bffffffffbg30/dfbg33/9ffbfbg12/dfdg154/77ffffffddg13/bbg32/dg39/7ff7g",
  "25/dg37/dg15/dfffffdfff3g26/7ff77ffffbg32/3f73ffffff7ffff7d57f7g50/dg13/dg39/dg76/bg47",
  "/bg65/"]

/-- Packed bitset 19 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask19 : Nat := sunMask% [
  "g18/7bff7fbbfffffbg22/bbg14/77ffffff7ffffbg32/bffbg12/7g15/77fffd5g18/7g28/dg17/77ddg1",
  "6/dfffffdffff7g24/ddg14/7g22/bfffffb7g282/7g50/dg17/dff7g26/dff7ffdg18/d7ffffffff7fd7g",
  "31/dffddg43/57g15/7dg171/77ffff7g10/d7g53/77g52/77fffff7g16/7fffffff73g11/bfffbf9bg39/",
  "5b9ffbg18/7ffff7ffffffdf9ff7g28/77g28/7g11/7g23/77g25/7fff7fffff7ffffffffbff7fffffff7f",
  "f77g161/7g22/77fffffffffbg34/dg32/7ffffffffdff7g322/7g11/7g107/7ffffff7fffffff7fff7g19",
  "/7fff7f7g23/7g15/7g25/7fffffffff7g11/7g176/df5g10/d7fffffff7g26/ddg15/ddff7fdg15/7ffff",
  "fffdg21/7fff7f7g18/dfdfffffffffbf9ffffffff33fbfffffbg14/bbfbg38/5fffffd7g22/dg85/bbfff",
  "ffff7g23/7g14/bbg13/7g30/7g12/7g46/dddg15/dddfffdfdg17/dffffdg41/bfbg29/dg38/dfdg15/9f",
  "9bff9ffdg90/7fffddg52/dg166/9d9g11/dfffffffffbfbfff9bffffffffbg30/dfbg51/dfdg154/7g100",
  "/dg17/bffffffdg20/7g16/dg15/dfffffdfffbg30/7ffffbg42/7g54/dfffffdg11/dg41/dg76/bg113/"]

/-- Packed bitset 20 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask20 : Nat := sunMask% [
  "g10/7g13/bffffbg22/73bg15/77ffbfff7ffffbg32/bffbg12/7g15/77fffd5g18/7g18/dfffffffffdg1",
  "7/75ddfffdg16/dfdffff5g24/ddg14/7g21/bbffffff7g39/bg47/bg176/dg17/7g11/dg11/7g29/dg14/",
  "5ff7fffff7g17/dffffffff5g18/dfdg18/7fffffffffddffffffdfffffdffddg16/d7dg24/57g15/7g11/",
  "7g160/77ffff7dg29/dffffff5ffd7g30/dg12/5g28/dffff77fffff5g15/9f9g19/bfffbf9bg10/3fbfbg",
  "25/bbff9g19/7fff7ffffffff9ff5g13/ddg13/77g37/5ff7dg22/77g11/dg13/5dff7fffff5ffffffff9g",
  "10/ddf75g161/7g22/77g20/5f77ffffdfffffffff7fffff9ffdg29/7ffffffff5ff5g320/7f7g35/7g23/",
  "77g44/7fffffbffdffff7ffffff7fffffff7g23/7fffff7g36/7g28/7g198/df5g19/3g17/7fddg22/9dff",
  "3g25/dg15/bfbfff7fff7f7g18/dfdg20/33fffffffbfff7g10/bffbg38/5fffffd7g22/dg65/7ffff3dg1",
  "3/bbffff3ff3fffffdg17/7g12/dfbbffffbfff5ffff7g43/7g46/ddg22/dg24/dg42/bffbg18/dbd9ff9f",
  "fdg25/9g12/dfdg15/9f9bff9fbdg24/7g69/ddg52/dfffffdg160/9d9fdg19/bfffffbbff9fffffbg26/b",
  "fffdfbg51/dfdg154/7fff7fffffbg37/75ff3g14/7fffffbff9g20/5ff7dfdffdffffffbf3ff9bfbffffd",
  "dffdg49/dfffdf5fffb575df7g20/1df15ffff9g32/5ffdffffff7ffff7d55ffdg43/dg13/dg25/dg19/dg",
  "25/dfdg11/dg11/7g20/bbffbffffffffbg30/7fffbg32/7g29/7ffffff"]

/-- Packed bitset 21 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask21 : Nat := sunMask% [
  "g10/7g19/7g12/7fffff7ff77g12/7fff77ffffff7g53/77g14/77fffd5g18/7g13/dff5ddffff7dfffdff",
  "fffffdffdfffdfffdddfffdg12/dfffdfdffff5g24/ddg14/7g21/bffffffb7g22/bffffffff7fbf7fffbb",
  "ff7g17/7g25/bfffffffff7g164/dfdg14/bbf7ffffffffbbfdfffffbfffff7g14/9dfdfff9f9ffdffdg14",
  "/dff7ffdff5g17/9fffff7g21/d7dg18/7fffffffffddffffdd57ff77dffddg16/d7dg24/57g15/7dfffff",
  "7ffff7g157/7ff77ffff7dg18/7fff7ffffffdfdfffd57ff77fdg23/dfffdg12/5ffff7dffffdg17/df7ff",
  "77f7fff5g15/97g20/bfbfff9fbffffffff73fbg14/5ff9ffffffff5bg22/77g10/d9g16/ddg14/77g18/7",
  "fbf77g16/7fffffffbg11/5fdf75ffffff9fdffdg13/5dff7fffff5fffffff9dff5ffffff55df755ddff7g",
  "154/77g22/77g21/b77fffddg18/dg29/7g11/5g169/3ff7g19/3fbb7fbffbfbfffffff7fffff3fbfbg14/",
  "bf7fffbbg20/bfbffbg14/bffbffbffbf7fffff7g20/7g59/77ffffffffbg47/df75fffff7fffffff7fff7",
  "g18/77fff7f7g11/bffff7ffbfffffbffffffff7g12/bg27/7g19/7ffff7ffff7g158/dd7g14/7ffff77g1",
  "6/77dg27/7fdg15/7fffffffdg21/77ff7f77g17/dfdg20/33fbfffbfbfff5g10/bbfbg20/3g17/7ffffff",
  "7g22/75g69/7g14/bbfdffbff5fffffdg14/bff7fffff5ffffffdfbbfddfbfffdffff7g43/7g23/dg15/7f",
  "fffff5ddffdg12/55dff7dfdg14/7ffdffdfddffdg38/bbg15/bfff9dbdbdf9ff9ffffffffdfddfdg11/9g",
  "12/9b9fdbg12/bbbbff9fbdg13/dg10/77g28/7g18/7g16/75ffddg31/7g20/dffdffdg160/dddfdg14/bf",
  "fffbfbfbf9bff9fffffbfbfffbfffbg15/bbbffd9bg16/bbffbg32/dg154/7fff7fffffbg25/9bg10/7dff",
  "3g12/1fddddf9bff93bg18/9ff357dff5ffffffb9bff9bfbffbfddffdg13/bff7g25/bffffff9bfd9f1ffd",
  "957dg15/9ffddffb9df97f9ff9g12/99dfdbffffddffffffffdffddfddfd7fff7g38/bbbfffffffff9bg16",
  "/dg17/9bffdf99ffdg13/99g16/bbfffff9dfdffffffffdffdg11/7g20/bbffbffbfffffbffffffff7ffff",
  "fbffbffffffffbfff77ffbbff7g17/bfbffffffff7ffffffbfbfffbg16/7ffffff"]

/-- Packed bitset 22 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask22 : Nat := sunMask% [
  "g43/7fffff7fff7g17/7g61/7g15/7fffddg18/7g18/dffff7dfffdg18/dddg20/dfdffff5g24/ddg307/d",
  "fdg17/7g11/dg11/7g21/dfdffdffdg14/dff7fffff7g17/dg29/dg18/7g17/dffffffffddg16/dfdg24/5",
  "7g185/7fff7fffffdg18/7g10/dffffff57fffffdg23/dfffdg12/7g28/dfffffff7fff5g15/9g21/bffff",
  "f9fbffffffff73fbg26/5g23/77g10/dg17/ddg36/bg70/5dg17/dg15/7g160/7g23/7g23/7fffdg19/dg2",
  "9/7g11/dg169/3g22/bfbbffbffffbfffffff7fffff3fbfbg14/bfffffbbg20/bfbffbg14/bffbffbffbff",
  "fffff7g147/7fffffff7g23/7fffff7g264/ddg20/7g17/7fdg27/7g25/dg27/7g18/dfdg20/73g11/7g11",
  "/bfbg20/7g24/7g23/dg69/7g14/bbfffffff7fffffdg14/bff7g12/dfbbfdffbfffdg48/7g46/ddfffdg1",
  "2/55fff7dg22/dfdfffdg230/ddg52/dfffffdg160/dddfdg14/bffffbfffffbbff9fffffbfffffffffbg1",
  "6/bbffd9bg16/bbffbg32/dg154/7fff7fffffbg37/7dff3g20/bff93bg18/9ff3dfdffdffffffbfbff9bf",
  "bffbfddffdg13/bg35/dfffdf5fffb57dg23/9df97ffff9g32/dffdg51/bfffffffffdg17/dg21/df9fffd",
  "g13/9g25/dfdg23/7g20/bfffbffffffffbffffffff7g22/7ffbbg20/bfbffffffff7ffffffbfbg20/7fff",
  "fff"]

/-- Packed bitset 23 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask23 : Nat := sunMask% [
  "g30/7g21/77g16/77g60/7g20/d5g32/dffdg11/dg19/ddg16/dfffffdffff7g24/ddg14/7g21/bffffffb",
  "7g39/bbg265/7g26/dg17/dff7fffff7g23/7g21/dg44/dffdg44/57g15/7dg171/77ffff7g19/7fff7g13",
  "/7fff77g42/7g33/77fffff7g16/7g26/bg10/73g29/bg22/77g44/77g18/7fbf7g17/7fffffffbg15/77g",
  "25/7fff7fffff7g11/7ffffff7fff777ffff7g155/7g22/7g23/77ffffdg48/7g11/7g322/7g119/7fffff",
  "f7fffffff7fff7g19/7fffff7g25/bg21/bg27/7g188/ddg38/7g31/dg15/7fffffffdg21/7fff7f7g18/d",
  "fdg20/33fbfffffbg14/bbfbg38/7ffffff7g93/7g14/bbfffffff7g23/7g24/dffff7g43/7g46/dddg15/",
  "55dfffdfdg17/dfffffdg41/bbg21/bfbff9ffdg38/dfdg15/bfbbff9ffdg24/7g29/7g35/7fffddg52/dg",
  "166/dddg21/bfbfff9bffffffffbg26/bbffd9bg53/dg154/7fff7g43/7fff3g20/bffbg24/dg17/bffffb",
  "g55/dffdffffffb77g24/bffbg48/7g54/dg17/dg41/dg72/bbffbffbfffffbg34/bbg68/"]

/-- Packed bitset 24 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask24 : Nat := sunMask% [
  "g153/ddg47/dg10/dg26/dfffffdg29/ddg307/dg58/ddfffffdffffdg17/dg93/77g52/57g16/dg215/77",
  "fffffdg23/dg53/7g47/bg10/73g52/77g64/7g29/bg23/bg53/7g206/bfffffdg231/bg24/bbfffffffbg",
  "13/bfbfbg14/bfffffbbg22/bffbg14/bffbg13/7g179/7g25/bfffffbg21/bg216/ddg38/7g55/dg27/7g",
  "18/dfdg20/73fbfffffbg15/bfbg45/7g108/bbg50/dfbfffdg48/7g23/dg22/ddg16/57ffffdg67/bbg21",
  "/bfbff9ffdg10/ddg26/9f9g15/bfbbff9fbdg94/ddg219/dddg16/bffffbfbfffbbg14/bfffbg16/bbffd",
  "9bg53/dg202/7fffbg14/dddfffbffbg20/bffbdfdg15/bfbffbg19/bg35/dffdfffffff77g19/ddfffbdf",
  "bg91/bfbfffffffffdbg16/dg18/bffff99g16/99g23/9g11/dg39/bffbfffffbffffffff7fffffbffbg38",
  "/bfbg45/"]

/-- Packed bitset 25 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask25 : Nat := sunMask% [
  "g49/7g83/7g20/dg43/dfffdfffffffdg10/dg18/dfffdfdg29/ddg309/dg14/bbg10/bg29/9ffdfff9fdf",
  "fdffdg14/dfffffdg20/9g317/dg36/77fffffdg23/dfffdg12/7g28/dfffffff7fffdg43/9g10/73g16/5",
  "g11/dg23/77g10/dg17/ddg34/7g53/bg53/7g206/bfffffdg19/dg41/dg169/bg24/bbfffffffbg13/bfb",
  "fbg14/bfffffbbg22/bffbg14/bffbg13/7g90/bg50/dg36/77g31/bg74/7g163/dg39/77g54/dg27/77g4",
  "0/73g23/bfbg45/7g23/dg84/bbfdg11/dg32/bbfdffffffdg48/7g23/dg22/ddfffdg12/55ffffdg22/df",
  "dfffdg227/dffddg55/dg164/dffdg14/bffffbfffbfbbffbg15/bg15/bfbffd9bg53/dg202/7fffbg12/1",
  "fdfddf9bff9g20/bffb57dfffffffffbfbff9bffffbfdfffdg13/bg28/bffffff9bffbffffff77g16/9fff",
  "fffbbdfbg18/99fffbg17/ddffdfdg55/dbg16/dg17/9bffdf9fffdg13/99g17/bfffffdffdffffffffdg3",
  "9/bffffffffbffffffff7fffffbffbffffffffbg29/bfbg15/bfbg27/"]

/-- Packed bitset 26 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask26 : Nat := sunMask% [
  "fffffff7g41/7fff7g17/7g61/7fffff7fff7ffffffdf5fdg14/d5ff5g18/df5df7dfffdffdffdfdfffdff",
  "ffffdddg22/df5df7g24/dddffdfffff7g10/dg15/dg13/dfffffffdfddg14/df7fdffffdffdg17/dfffdf",
  "df7ddg13/dfddffffffffdg161/dfffddg14/3bf37fffffffbfd9g10/d7fffffbffffdf1fbfd5fff9fd1f1",
  "ffdg12/1f1ff35fdfd7g12/9ffff9g11/dg300/5g18/dffff7ffffffdfffdffffff57fdffdffffdg19/5ff",
  "fdg12/d7ffffdffdg15/dfffdfffffff7fff577fdf7g27/bfffbfffff9fbfffffffff3fbfffffffff9ffff",
  "fffbfffffffff5g23/7g11/9g17/5fffffff9ffffffff571ff9g13/55ff3ffffffffbffbg24/df7ff5ffff",
  "ffff3ffbg12/111ff3d77ff7fffffff99ffd9ffffbffffff5d5ff711fff7g152/bffbg17/7fffffbg14/d9",
  "f3fff9g13/3ff9fffff9ff9g14/bffbg14/dffdffdff9g15/bdg171/3bfbbbfffbg13/37bfbbffbfbfffff",
  "fff3ffbff3bg20/bf3ffbg14/bbfbbbbffbfffffff77fffbffbffffffff7f7g28/dg28/5g13/3g34/dg10/",
  "ddfffff5fff7f7fff7ffffff3f3g16/7fff7ffffffffbbg14/bffbg10/3bf7ff3bfff7g24/7ff7g24/7fff",
  "f7g156/139fdg19/33g16/37ddg26/33g23/7dfdfffffffdfddffbbbfffffffff57ffffdffddfffffff77g",
  "22/73g25/9fffdg13/bff7g23/77g23/dg54/bbf9ffffffdfffd3g10/dfdfbbd9ff3ff1fffff9g14/3fd3g",
  "14/bbfdffbfffdg11/dffff7g25/5fff577fffffdfffdg17/dfdg16/55fffdg12/55fff7d7g17/dfffdfdf",
  "ffdg185/5fffffffdg15/7g20/ddg28/dff7g23/dfddffffdfdf7g150/575g16/31ffffbfffffbbbffffff",
  "fff7fffffff9g15/b3bff533g15/dbbg15/d99g16/7dfff5ffbg152/337g21/bbfffbffffdfffffff575df",
  "3g10/df1f7fd9f93ff111g16/5f1ff3575ff7ffffffb99df9ffffffddfffdffffff11fff7g30/bffffbf9b",
  "ff9ffffff53fdfffffffffdffff9ffff9f91df15f1ff9g12/99dffbg14/ddfdddddfdffffff555ff599fdg",
  "27/b9bfdfffffff9bg12/9fffffffdfbg11/99ffdf9fffdg14/9g16/bbbffff9dfdffffffffdffff9f9g28",
  "/bfffbffffffffbffffffff7fffffbffbffffffffbfbff7ffbbf7g18/bfbfff7ffff7ffffffbfbfffffbff",
  "fffffff7ffff77ffff7"]

/-- Packed bitset 27 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask27 : Nat := sunMask% [
  "g49/7fff7g79/7fffff7g10/dfffdg18/7g23/7ffffdffdffdfdfffdfffffffddg22/dffdg26/ddfffdg30",
  "0/dfffddg14/7bf7g10/d9g11/7fffffbffffff5fffd5fff9fd7f5ffdg12/7f7ff75fdfdg13/dffff9g11/",
  "dg300/7g23/7g17/77g46/d7ffffdg18/dg11/7fff777g31/bfffffffffdfbfffffffff7fbfffffffffdff",
  "fffffbfffffffff5g23/7g11/dg17/5fffffffdffffffff777g57/df7g11/3g16/91fffd7g11/99fff9g11",
  "/5d5ffff1g159/bg17/7fffffbg17/7g17/3ff9fffffdffdg14/bffbg14/dffdffdffbg16/dg175/bbfffb",
  "g21/bfbg15/bg20/bffffbg15/bfbg13/7ffffbg13/7g28/dg42/7g46/dfffff5fff7g12/7f7g20/7fffff",
  "fffbbg17/bg10/3bf7ffbg57/7ffff7g156/13g22/33g46/7g24/7ffdfffffffdffdffbg11/d7ffffdffdd",
  "fffffff77g22/73g25/9fffdg16/7g23/77g23/dg54/bbf9g11/3g12/dfbbf9ff3ff1fffff9g14/3ff3g14",
  "/bbfdffbfffdg11/dg34/77g10/dg36/5g23/dg22/dfffffdg185/7fffffffdg15/7g20/ddg28/dg26/dfd",
  "fffffdfdg152/777g16/33ffffbfffffbbg18/9g15/bfbff533g15/dbbg15/d99g16/7dfff5g156/37g31/",
  "dfffffff777ff7g10/df3f7fd9f93ff111g16/5f1ff3dfdfffffffffb9bdf9fffffffdfffdffffff11g173",
  "/bfbfffffffff9g13/bg21/9fffdf9fffdg31/bfffffffdfdg13/9fdg28/bfffbffffffffbffffffff7fff",
  "fffffbffffffffbfbfffffbbg20/bfffff7g11/bfbfffffbfffffffff7fffff7fffff"]

/-- Packed bitset 28 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask28 : Nat := sunMask% [
  "g49/7fff7g17/7g61/7fffff7g14/dg18/7g18/dffdf7dfffdg19/ddg22/dffdf7g24/ddfffdg74/7g230/",
  "dg15/bf37g10/dg11/7fffffbffffff7ffffffff9fd7f5ffdg14/7ff77fdff7g17/9g336/7g10/dffffff5",
  "7ffffdg24/dfffdg12/dfffffdg22/dfffffff7fff577g31/bfffbfffff9fbfffffffff3fbg17/bg33/7g1",
  "1/9g17/dfffffff9g70/7g11/3g16/11g16/99g15/7f7fffbdg177/7g20/dff7g20/9g23/bffbg14/dffdf",
  "ffffbg15/bdg172/bfbbbfffbg13/3fbfbg14/7fffff7bg20/bf7ffbg15/bfbfffffbfffffff7g18/7g71/",
  "bg56/7g14/7g16/7g42/7g63/7g163/dfdg19/77g16/77ddg26/7g25/dfdg10/dg14/77ffffdffddg31/73",
  "g25/9g20/7g24/7g23/dg69/3g14/bbffff3ff1fffff9g14/3ff3g14/bbfdffbfffdg11/dg30/7fff7f7g4",
  "6/5dfffdg18/dg22/dfdfffdg209/7g20/ddg31/7g23/dffdffffffdg171/bbffffbfffffbbg18/bg15/bb",
  "bffdbbg16/bbg15/dddg17/dfffdffbg195/75df3g12/3f7ffff93ff13bg18/1ff3d7dff7ffffffb9bdf9f",
  "ffffffdfffdffffff51g34/bffffff9bff9ffffff57fdg14/bffffffb1df15f1ff9g32/ddfddfddfdg12/9",
  "9fdg29/bfffffffff9g13/9g21/9fffdf9fffdg31/bfffffffdfdg13/df9g28/bfffbffffffffbffffffff",
  "7g17/bffff7ffbbg20/bg10/7ffffffbfbg15/7ffff77fffff"]

/-- Packed bitset 29 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask29 : Nat := sunMask% [
  "g49/7g83/7g18/dg45/dg11/dg10/dg24/dfddg26/dddg308/dg15/bff7g10/9g17/bffffff3ffffdfff9f",
  "dffdffdg18/7fdg15/bffff9g347/dffffff77ffffdffffdg19/dfffdg12/dg28/dfffffff7fffd77g31/b",
  "fffffffff9fbfffffffff3fbg17/bfffffffffdg23/7g11/9g17/dg106/bbg22/bg11/7fffff3g200/bfff",
  "ffdg25/dg35/dg22/dg172/bfffbfffbg39/bg25/bg17/bg13/7g193/bg17/bg74/7g163/dg39/77g54/dg",
  "27/77ffffdg35/73g25/bg45/7g23/dg85/bddg11/9g16/dbg15/bfdffffffdg11/dg64/dg18/ddfffdg12",
  "/55ffffdg22/dfdfffdg230/ddg55/dg181/bfffffbfffffbg11/7fffffff9g15/bfbffdbg34/dddg16/7d",
  "fff5g179/bbfffbg13/7g16/1fffddf9fff9bbg21/b57dfffffffffb9fdf9fffffffdfffdffffff51g34/b",
  "ffffff9fff9ffffff77g16/9ffffffdfdfffffff9g12/99fffbg18/dffdfdg12/99g41/9g21/dg13/9fffd",
  "f9fffdg14/dg16/bffffffddfdffffffffdffffdg34/bffffffffbffffffff7fffffbffbffffffffbfffff",
  "fffbg20/bg17/bg17/7fffff7fffff"]

/-- Packed bitset 30 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask30 : Nat := sunMask% [
  "g169/dfffdg75/dg27/dfffdg805/dg41/dg49/bfffffffffdfbg11/bg17/bfffffffffdg35/dg17/dg21/",
  "bg29/bg29/dg11/bg13/bfffbg23/bg13/bg159/bg23/bg38/dfffffdffdg17/bg14/dffdg195/bfffbfff",
  "bg21/bg43/bg15/bfbg61/dg42/7g46/dfffffdg49/bg17/bg46/7g358/bg25/9g69/dg55/bf9g27/bddff",
  "7ffdfffff9g14/7ffbg15/bfdg49/dfffdg49/dfffdg13/dg27/dfdfffdg185/dfffffffdg36/ddg55/dg1",
  "81/b5ffffbfffffbg19/9g21/b7g34/ddg17/dg160/bg23/bfffbg14/7g17/7fddfd7ffdf9g21/bff5g10/",
  "9ddf9fffffffdfffdfffffffbg177/dfffffff9g35/dfffff9fffdg31/bfffffffdfdg13/bg43/bg17/bg8",
  "6/"]

/-- Packed bitset 31 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask31 : Nat := sunMask% [
  "ffacf8fe6df4fc2522fff62ffc2480fdb50ffc2710fc6f06ff77b3ffaf88fd3f11fe240ffc2501fc3440fe",
  "662afffffffc240ffdbd9ffc2ff0fcbf8afffffffcf40ffdf500fc2424ffffff8aff8c88f98afffffffcfc",
  "fcb9fb88a8fa88a8f8cebbfbbf8ffa88f9ffb988f88ff8f88b98f8e8g13/cfca88cf9afe8ff88ccfdccfff",
  "fff8ff88888ff8898f88cg288/8f99f94e5e450a1147eff22ffa1001091101089a81ffffff3f7337bf9999",
  "ff3f3108100ff890012f1041481423ffffff2e363308900fa91f018f99ff091441ffffff081101g12/aaab",
  "af888bcafffbaff8898899999fc88b8aa8cd8ebbffbb8fab88fddfdd8a898ff8b989f889c8a8998bffffff",
  "8c8df888d98ff88f9888998a88adcfccfdfcf8f98ff9999dafeffa0a0f4008014f6ff2eff8304009194008",
  "0262281046ffffffaf88c8ff1f55080f4fffffff4800400a1f42fffffffc044088504fffffffaabbeaccce",
  "cc08f840080140580864cfc8fa5e480f4c41226ff2affc40024f73004fc2086d40067f7337cfce98fd5f11",
  "4c444ffc40015f40405c4002ffffffce44084c540ffc4f00ccffec4c44c04cf080fc61005e4085ff89fcfe",
  "a8f0f801f2fffffff800fff911f0f8f2f0f911f7fb73f3ffaafff93ff1f800fffffffff820f0fc00ffffff",
  "fffc04f4f951fff80ff1f99ff9fc44f4faf3f2f805f0f800ffffffff4a0cff4c454f7ff72ffc444fffffff",
  "c88f8fa8040f3b773ffffffff93f1f88040ffd151f2a266f09042fffffff0c051f4dff4fa80f0f899d8f08",
  "244f08f40f09c50ff9151f8facf81f2c0808250ffff6aff824080d350c482f0829250ebbffbb8fae88f93f",
  "19fffffffb35f948a44818241fffffff0c2f2c08360fa82f0888bd880824c8ffffff0f2508fa266ecfdaf8",
  "0a8a010a83036ff62ffb82540b93000af2002a8206fff777af8a9ffbbf731af20ffa820f0f82500b829fff",
  "ffff0e8700ffffffaf8f008a9b880ac6422af22f0a8310dececcg13/80fff6fffffff4fff091ff2081ff02",
  "80ff7ffffffcf8ff8f91ff1880ffff84ff108fff0080g10/c0ff0ffffffa90ff48c9ff9080fff08fff1fff",
  "fff180ff48f8ff98f08218f0183fff37fff1f018f91018f8a83af0007ffffffaf8899ff1f11ff445fff000",
  "1af2263ff00f3ffffff8f1601af322fffffff8f99898f8cc9eff447cf030f9f0105cfeffe4f6f444d6f466",
  "fff6ffc6f544d7f544c6f4f6c6f467fff77ffffffff7f774f6f4fffffff4f6f66g18/4c7f4ffc6f4fdcfff",
  "c6e6f664cff464c6f447eef668f88fa4f08420f014f6ff2ffff8f520f11420f0a623f004f3f7b738f88caf",
  "f1fd3ff20dfff00430f054a0f0842ffffff8f8ccf8f184fef4f46cff9ca0f04420ff1421f8f421f115f9f9",
  "9f90a0880080f926ff2aff818821911f00802f4a8b8aefff3bbfffffff91f918800fff80181ffffff48108",
  "2ffffff2c048088b88fe8ff80889d884c44c588f0810801a019f195ffffff0efcf0a8ff8a7ff66ffff482f",
  "fffff19ff116cf447g13/9ff11f8f40ff9f5f108f44408f412ffffff0cf40008f40ff8ff0088fda82ff4c2",
  "ffffff09ff0018f404ffffff6acc0f48854f6ff23ff8889f4991ffffffff6f80ff7bf3ffcf888ff99f1f4c",
  "800ff8808f4ec44g13/cc9c8f4ed44fe88f0g13/d9ff1f48810f5af00f8f88f90f08100f03026ff22ff800",
  "000b11008a9a882800063bf3f3afaaaaf99fdb08000ffa04f1280140082ff2ffffff0c2410ff500fa80f0f",
  "a8b99cf8acc80cf1010801015c4644ffffff5ece444cc3026ff2affc82004d93008c82202ea32e3fff338f",
  "9a8cfd9f31fffffffc82014c86400d8f82ffffff2c86004cd65facff00aebbae2c86500cfa08ffffff1d93",
  "15g157/8998afffb3ff81800f999f0f82a02fa888efb7fb3ffd9f9f91f11fffffff888cbf80840g13/c0c0",
  "0fc5c4ff80f00f89b88fffffffff880f88900ff1995ff98fcff08f4ff0f26fff66fff002dff112ffffffff",
  "f8caeffffffff88fcff1f35ff00ffffff35ff88ecff8226ffffffff2626ff503fffff24fff9ecffcceefff",
  "024fff124ffffffbfbaff1a1fff1f3ffffffbfff810ff1999ff3a32ff3810ffffffff9f98fff91fff98f0f",
  "ff850ff1f10ff1c94ffffffff9c9dff9898ffb81fff9899ff59f5fff8f8fffb91ff5c54ffcffdfc1ff9950",
  "af9827ffafffbf9930bfd820afa802aff86bbfbbb8ffefaffffff0af88ffaf8810af8c00af8a6ffffff1ef",
  "c800af89feaffa0aafbaa0afcc62aff805efdc4ffffffdf99f94af8004801026ff22ffcff644911005fff1",
  "1faf22f7f7777cf8f88f91f1168040ff80001498040580103ffffff4f1400c8100ffc4f44fbbfbbfc4cf44",
  "8f000c82100580084g144/8ff8f8ffffff88fd8afff66ff8f8880df10008fa0028f1463bf337ffff88f9ff",
  "13fffffff8f00119f15108f203ffffff2cf4112af40feafff288f9884cf4440fff0f08f102f8f0148f88f8",
  "fff80f8f0f0a6ff22fff8f8a8f99880f02242f40063ff3b3afaaaaff1ff1ffffffff0009cf89c81ff1f3ff",
  "ffff0f04044f5f4fffffff8f9f882f26620ff00f4f45441f0045"]

/-- Packed bitset 32 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask32 : Nat := sunMask% [
  "ffacf8fe6cf4fc2502fff62ffc2400fd350ffc2600fc2f06ff7733ffac88fd3f11fc240ffc2401fc2440fe",
  "2622fffffffc240ffdbd9ffc2ff0fcbd88fffffffcf40ffcf500fc2404ffffff8aff8888f98afffffffcfc",
  "fc89f98888fa88a8f88ebbfbbb8ff888f9ff9988f88ff8f88988f8c8g13/cfc8888f88fa8ff88ccfdccfff",
  "fff8ff88888f98898f88cg288/8f98f94e5c450811036ff22ff81001091101081201ffffff3b73339f9999",
  "f91f1108100ff810010f1041081003ffffff2e362308100fa81f018f99ff081441ffffff081101g12/aaab",
  "af88898aeffbaff8898899999f888b88a8898ebbfbbb8f8988fddfdd88898ff88989f889c888898affffff",
  "8c8df888998fa88f88889988888dcfccfdfcf8f98f99999dafaafa0a0f4008014f6ff26ff8004009114008",
  "0240280046ffffff8f88c8f91f51080f4fffffff080040080f42fffffffc044008104fffffffaabbeacccc",
  "cc08f040080140180044cfc8f84e480f4c41026ff22ffc40004d51004c42006c40067f7333cfc888fd5f11",
  "4c444ffc40014c40404c4002ffffff4c44004c500fec4f00ccddcc4c44404cf000fc41005c4004ff88f8fa",
  "08f0f801f2fffffff800fff911f0f8f2f0f911f7fb73f3ffaafff91ff1f800fffffffff800f0f800ffffff",
  "fffc04f0f911fff80ff0f999f9fc44f4faf2f2f801f0f800ffffffff0a0cff4c454f6ff62ffc444fffffff",
  "888e8f28040f3b773ffffffff91f1f08040ff9151f2a266f08040fffffff0c040f4c5f4fa80f0f889d8f08",
  "044f08f40f08050ff9151f8facf80a2c0808250f6ff62ff8240809350808260828240ebbffbb8fac88f93f",
  "19fffffff935f908244808240fffffff0c2f0808340fa82f0888bd88082448ffffff0f25083a262e8f8af8",
  "0a8a000a83026ff22ffa82000b93000af2002a82067ff7778f8a8ffbbf330af20ffa820f0a82400a820fff",
  "ffff0e8600ffffffaa8f008a9b880a86402af22f0a8300dececcg13/80fff6fffffff0fff091ff0080ff02",
  "80ff6ffffff8f8ff8f91ff1080ffff80ff108fff0080g10/c0ff0ffffffa80ff0889ff8080fff08fff0fff",
  "fff180ff48f8ff98f08018f0103fff33fff0f018f11018f0201af0007ffffff8f8889ff1f11cf444fff000",
  "1af2263ff00f3ffffff8f0401af322fffffff8f99898f8cc9cff4458f010f9f0005cfeffc4e6f444c6f466",
  "fff6ffc6f444d7f444c6f4f6c6f467f7f77ffffffff7f774c6f4fffffff4c6f44g18/4c7f4fec6f4fccfff",
  "c6e6f664cff444c6f447e6f668f88fa0f08420f014f6ff26fff0f420f11420f02422f004f3f73738f88caf",
  "f1f53ff004fff00430f00420f0042ffffff8f8ccf0f104fef4f468f99ca0f04420ff0420f0f421f11579f9",
  "9f90a0880080f826ff2aff800800911f00802f0a8888e3b73b3fffffff91f910800fff80081ffffff08008",
  "2ffffff0c048088988fa8ff808899884c44c408f08008018019f195ffffff0afcf088fd8a6ff62ffff400f",
  "fffff19f7116cf446g13/9ff11f8f40ff9f5f108f44008f402ffffff0cf40008f40fa8ff0088fd880ff440",
  "ffffff08f50018f404ffffff4a880f48810f6ff22ff8888f4991ffffffff6f80ff7bf3ffcf888ff99f1f48",
  "800ff8800f4cc44g13/cc8c8f4cd44fe88f0g13/59ff1f48810f58f00f8f88f80a08000f01026ff22ff800",
  "00091100888a882800063b73f3afaaaaf99f9908000ff800f1080040080ff2ffffff0c0400ff100fa80f0f",
  "889988f88cc808f0000801005c4444ffffff4ece440c83026ff22ffc82000d93000c82002ea2263ff3338f",
  "8a88fd9f11fffffffc82010c82400c8f02ffffff0c86004cd64facff00aebbaa0c86400cf200ffffff1d93",
  "15g157/8898afffb3ff80800f919f0f80a00f8888efb7b33ff99f9f91f11fffffff88889f80840g13/c0c0",
  "0fc5c4ff80f00f89988fffffffff800f80900f91915ff88fcff08f4ff0f26fff22fff0024ff112ffffffff",
  "f88aeffffffff88fcff1f35ff00ffffff25ff88ecff0026ffffffff2626ff102fffff24ff99acff8cecfff",
  "024fff124ffffffbfbaff1a1fff1f1ffffffafff810ff1911ff3a32ff3810ffffffff9f98fff91fff18f0f",
  "ff810ff1f10ff1810ffffffff9c9cff9898ffb81fff9899ff19f5fff8f0fff811ff5c54ffcffcfc1bf9910",
  "af9826ffaaffbf9910bf9800afa802aff86bbfbbb8ff8f8ffffff0af88ffaf8810af8c00af882ffffff0ef",
  "c800af88faaff80aafbaa0afcc00aff804efdc4ffffffdf99f94af8004801026ff22ffcff4449110059f31",
  "16af22f7f7777cf8f88f91f1148000ff80001480040480002ffffff4c040048100fec4f44fbbbbbfc44f44",
  "8f000480100580004g144/8ff8f8ffffff88f98a6ff66ff8f88809f10008f20028f0063bf333ffff88f9ff",
  "11fffffff8f00119f15108f002ffffff0cf40008f00faafff288f9884cf4440fff0f08f100f8f0048f88f8",
  "fff80f0f0f026ff22fff8f888f99880f02002f00063f7333afaaaaff1ff1ffffffff00018f88c81ff1f3ff",
  "ffff0f04004f5f4fffffff8f99882f26620ff00f4f45441f0004"]

/-- Packed bitset 33 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask33 : Nat := sunMask% [
  "ffacf8fe6df4fc2522fff62ffc2400fd350ffc2710fc6f06ff7733ffaf88fd3f11fe240ffc2501fc3440fe",
  "662afffffffc240ffdbd9ffc2ff0fcbf8afffffffcf40ffdf500fc2424ffffff8aff8c88f98afffffffcfc",
  "fcb9fb88a8fa88a8f8cebbfbbf8ffa88f9ffb988f88ff8f88b98f8e8g13/cfca88cf9afe8ff88ccfdccfff",
  "fff8ff88888ff8898f88cg288/8f99f94e5e450a11476ff22ffa1001091101081201ffffff3f7337bf9999",
  "ff3f3108100ff810012f1041481423ffffff2e363308100fa91f018f99ff091441ffffff081101g12/aaab",
  "af888bcafffbaff8898899999fc88b8aa8cd8ebbffbb8fab88fddfdd8a898ff8b989f889c8a8998bffffff",
  "8c8df888d98ff88f9888998a88adcfccfdfcf8f98ff9999dafeffa0a0f4008014f6ff26ff8304009114008",
  "0262281046ffffffaf88c8ff1f55080f4fffffff4800400a1f42fffffffc044008504fffffffaabbeaccce",
  "cc08f040080140580064cfc8fa5e480f4c41226ff22ffc40024f73004f42086d40067f7337cfce98fd5f11",
  "4c444ffc40015f40405c4002ffffff4e44084c540ffc4f00ccffec4c44404cf080fc61005e4085ff89fcfe",
  "28f0f801f2fffffff800fff911f0f8f2f0f911f7fb73f3ffaafff93ff1f800fffffffff820f0fc00ffffff",
  "fffc04f4f951fff80ff1f99ff9fc44f4faf3f2f805f0f800ffffffff4a0cff4c454f7ff72ffc444fffffff",
  "c88f8f28040f3b773ffffffff93f1f08040ffd151f2a266f09042fffffff0c051f4dff4fa80f0f899d8f08",
  "244f08f40f09450ff9151f8facf81f2c0808250ffff62ff824080d350c482f0829250ebbffbb8fae88f93f",
  "19fffffffb35f948244818241fffffff0c2f2c08360fa82f0888bd88082448ffffff0f2508fa266ecfdaf8",
  "0a8a010a83036ff62ffb82540b93000af2002a8206fff777af8a9ffbbf731af20ffa820f0f82500b821fff",
  "ffff0e8700ffffffaf8f008a9b880ac6422af22f0a8310dececcg13/80fff6fffffff4fff091ff2081ff02",
  "80ff7ffffffcf8ff8f91ff1080ffff84ff108fff0080g10/c0ff0ffffffa90ff48c9ff9080fff08fff1fff",
  "fff180ff48f8ff98f08218f0103fff37fff1f018f11018f0203af0007ffffffaf8899ff1f11ff445fff000",
  "1af2263ff00f3ffffff8f1601af322fffffff8f99898f8cc9eff447cf030f9f0105cfeffe4f6f444d6f466",
  "fff6ffc6f544d7f544c6f4f6c6f467fff77ffffffff7f774f6f4fffffff4f6f66g18/4c7f4ffc6f4fdcfff",
  "c6e6f664cff464c6f447e6f668f88fa4f08420f014f6ff2ffff0f520f11420f02623f004f3f73738f88caf",
  "f1f53ff205fff00430f054a0f0042ffffff8f8ccf0f104fef4f46cff9ca0f04420ff1421f0f421f115f9f9",
  "9f90a0880080f926ff2aff810821911f00802f4a8b8ae7ff3bbfffffff91f910800fff80181ffffff48108",
  "2ffffff2c048088b88fe8ff80889d884c44c508f0810801a019f195ffffff0efcf0a8ff8a7ff66ffff402f",
  "fffff19ff116cf447g13/9ff11f8f40ff9f5f108f44408f412ffffff0cf40008f40ff8ff0088fda82ff4c2",
  "ffffff09ff0018f404ffffff6acc0f48854f6ff23ff8889f4991ffffffff6f80ff7bf3ffcf888ff99f1f4c",
  "800ff8800f4ec44g13/cc9c8f4ed44fe88f0g13/59ff1f48810f5af00f8f88f90f08100f03026ff22ff800",
  "000b11008a9a882800063b73f3afaaaaf99fdb08000ffa04f1280140082ff2ffffff0c2410ff500fa80f0f",
  "a8b99cf8acc80cf1010801015c4644ffffff5ece444cc3026ff22ffc82004d93000c82202ea32e3fff338f",
  "9a8cfd9f31fffffffc82014c86400d8f02ffffff2c86004cd65facff00aebbae2c86500cf208ffffff1d93",
  "15g157/8998afffb3ff81800f919f0f82a02fa888efb7f33ffd9f9f91f11fffffff888cbf80840g13/c0c0",
  "0fc5c4ff80f00f89b88fffffffff880f80900ff1995ff98fcff08f4ff0f26fff66fff002dff112ffffffff",
  "f8caeffffffff88fcff1f35ff00ffffff35ff88ecff0226ffffffff2626ff503fffff24fff9ecffcceefff",
  "024fff124ffffffbfbaff1a1fff1f3ffffffbfff810ff1911ff3a32ff3810ffffffff9f98fff91fff18f0f",
  "ff850ff1f10ff1c14ffffffff9c9dff9898ffb81fff9899ff59f5fff8f8fffb11ff5c54ffcffdfc1ff9950",
  "af9827ffafffbf9930bfd820afa802aff86bbfbbb8ffefaffffff0af88ffaf8810af8c00af8a6ffffff1ef",
  "c800af89feaffa0aafbaa0afcc62aff805efdc4ffffffdf99f94af8004801026ff22ffcff644911005fff1",
  "1faf22f7f7777cf8f88f91f1168040ff80001490040580103ffffff4f140048100ffc4f44fbbfbbfc44f44",
  "8f000482100580084g144/8ff8f8ffffff88fd8afff66ff8f8880df10008f20028f1463bf337ffff88f9ff",
  "13fffffff8f00119f15108f203ffffff2cf4112af40feafff288f9884cf4440fff0f08f102f8f0148f88f8",
  "fff80f0f0f0a6ff22fff8f8a8f99880f02242f40063ff333afaaaaff1ff1ffffffff0009cf89c81ff1f3ff",
  "ffff0f04044f5f4fffffff8f9f882f26620ff00f4f45441f0045"]

/-- Packed bitset 34 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask34 : Nat := sunMask% [
  "ffeefffeffffffe7fffffeffff76fffff7fffe67fffeeg11/eg17/effffff7g15/e6g36/7ffffeffffffff",
  "fbbffffafffeg19/bbffeaabfffebbffffbfffeefffffffbffffffffebg24/afffefeffffeg17/effffffb",
  "bg298/7f7fff7f73fffffbffff77fffb33fb7bfbfbg14/bfffffffff7ff3ffffbbfb3f3bff7f37fbffffff",
  "7f7fffbfbg15/7bb7fbffffff3bbg15/eaafffefffeefffbffffbffffbfbfffbfbfbffffffbbffffbfabg1",
  "1/bffffbbfffbabffffbbfbfffffffeffffaffbeffefffefffffffaefeffefffefefbeffbbg154/eefff6f",
  "e3faeffaffffe66ffff3ff7ff26fefebfeffff7ffffefeffffff7ff77ffeef6b7feffa7ee36ag12/6fff6f",
  "feff6fffffff6ef6effffffffee77g158/eafffffefeg10/eeffffffffeefeffeffffbg35/bfbeeg40/eg1",
  "0/bfffefaffebf2g23/bfff6f7feebbbg29/bfff7feffefaefffffffff7e6fff2f3fefeefffeffffffffaf",
  "efffffff2f2feffbaffefffffffbffffffa3ebfffefffff6ffffbbfbfbf37bfaaafeffff7fffabg12/7fff",
  "aaffffbffbfbaag34/eeeafff6fffae3feg20/6g11/7fffff7fff6e7ffeg14/effeg13/eefff6efffe6e6g",
  "10/eefffffffffeg11/6eeg16/eeffeg10/7bfffbeffffbffffff7ffff3ffbffafffffeffffffffbffag17",
  "/a6bbff3fbfff2g11/effbffb6g17/ebfff6g16/efff7f6f7fff7f7fefffffff6f7fff7fffffffffeeefff",
  "ffff7g13/7fff7fffffff6f6g31/7fffffff6eef6fffffffef6ffffeefffffabfa6faf7b6fa76feffbffff",
  "af7fffb3fb6febfaffabfffffb7fffebfeffffffffbffffff36bffa7faeffb6affffffffeg13/7fffffff6",
  "fe77efff3fbffffffffbfffbfbbfbaf2fff2fffffeffaffff7bffffb3fb3f73ffafbafefff3fbg15/3ffff",
  "abfbg20/6effafbg15/6feffffff6ff2f2ffebg11/aefffbaffffag24/eeg23/bff7ffffffbffffffaag10",
  "/7fffffffff7ffeg10/6ffffag24/6fefff6fe7efffffffffeafffff3ffffffffefeag10/eg17/ebefffeg",
  "18/eff6ff7efeg23/efe3eg13/2f2fffaf23eafffag10/b3fbaffaeffffafebff7fbbfaaeeffffffffbbff",
  "fffefb6f23fag12/7f6effff73eg16/eeafff7ff2f3fefffefffffffff7fff7ffff76feffffffff66g10/7",
  "7fefffffffff7ffffeeg16/76ffff7ff6g11/7ffeff7ff77fefffeg16/eg174/eaffffffff7ffffbfffbfb",
  "6f6bfbeffefb7ffbg25/b7ffbg14/6fffff7f6fffff6eg19/bef7efffffffffbg10/2f6ffffeffff66ffff",
  "33g10/aeg23/7g11/bffffa36eg15/37fffff6effffffffeeeefff3fefff36effffffbfbfff3f3fffbf3g1",
  "1/bffffbffff3b77fffebeg11/eg22/37fffef6fffffffffeffffbfbffffeg10/7bf7fffefefffbb7fffeg",
  "151/bff7fff7b6fe36aeffaffffff6fff77g22/efefffffff7fff7ffefaeb6feffe7f7f7bffffffff7effe",
  "f73ffffff6efffffffffefefef3fbfe636efeeffeg144/affaffffffffag14/afffffbffebffffaafbg27/",
  "efaffffffffbg17/ag17/eefeffffffffaafffffaffffefaafaffff7faf2f7afffaffffafefffffffaf6a6",
  "effeefebff3fbffeeeeg14/a27fefabfa3ff3fbg30/6fe66efff2ff6f676effefff"]

/-- Packed bitset 35 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask35 : Nat := sunMask% [
  "ffeefffe7fffff67fffffeffff76fffff7fffe67fffeeg11/eg17/efffff77g15/e6g36/7ffffeffffffff",
  "fbbffffafffeg19/bbffeaabfffebbffffbfffeefffffffbffffffffebg24/afffefeffffeg17/effffffb",
  "bg298/7f7fff7f73fffffbffff77fffb33fb7bfbfbg14/bfffffffff7ff3ffffbbfb3f3bff7f37fbffffff",
  "7f7fff3fbg15/7bb7fbffffff3b3g15/eaafffefffeefffbffffbffffbfbfffbfbfbffffffbbffffbfabg1",
  "1/bffffbbfffbabffffbbfbfffffffeffffaffbeffefffefffffffaefeffefffefefbeffbbg154/eefff6f",
  "e3faeffaffffe66ffff3ff7ff26fefebfeffff7ffffefeffffff7ff77ffeef6b7feffa7ee36ag12/6fff6f",
  "feff6fffffff6ef6effffffffee77g158/eafffffefeg10/eeffffffffeefeffeffffbg35/bfbeeg40/eg1",
  "0/bfffefaffe3f2g23/3fff6f7feebbbg29/bfff7feffefaefffffffff7e6fff2f3fefeefffeffffffffaf",
  "efffffff2f2feffbaffefffffffbffffffa3ebfffefffff6ffffbbfbfbf37bfaaafefff77fffabg12/7fff",
  "aaffffbffbfbaag34/eeeafff6fffae3feg20/6g11/7fffff7fff6e7ffeg14/effeg13/eefff6efffe6e6g",
  "10/e6fffffffffeg11/6eeg16/eeffeg10/7bfffbeffffbffffff7ffff3ffbffafffffeffffffffbffag17",
  "/26bbff3fbfff2g11/effbffb6g17/ebfff6g16/efff7f6f7f7f7f7fefffffff6f7fff7fffffffffeeefff",
  "ffff7g13/7fff7fffffff6f6g31/7fffffff6eef6fffffff6f6ffffeefffffabfa6faf7b6fa76feffbffff",
  "af7fffb3fb6febfaffabfffffb7fffebfeffffffffbffffff36bffa7fa6ffb6affffffffeg13/7fffffff6",
  "fe77efff3fbffffffffbfffbfbbfb2f2fff2fffffeffaffff7bffff33fb3f73ffafbafefff3fbg15/3ffff",
  "abfbg20/6effafbg15/6feffffff6ff2f2ffebg11/aefffbaffffag24/eeg23/bff7ffffffbffffffaag10",
  "/7fffffffff7ffeg10/6ffffag24/6fefff6fe7efffffffffeafffff3ffffffffefeag10/eg17/ebefffeg",
  "18/eff6ff7efeg23/6fe3eg13/2f2fff2f23eafffag10/33fbaffaeffffafebff7fbbfaaeeffffffffbbff",
  "fffefb6f23fag12/7f6effff73eg16/eeafff7ff2f3fefffefffffffff7fff7ffff76feffffffff66ffff7",
  "fffff77fefffffffff7ffffeeg16/76ffff7ff6g11/7ffeff7ff77fefffeg16/eg174/eaffffffff7ffffb",
  "fffbfb6f6bfbeffefb7ffbg25/b7ffbg14/6fffff7f6fffff6eg19/bef7efffffffffbg10/2f6ffffeffff",
  "66ffff33g10/aeg23/7g11/bffffa36eg15/37fffff6effffffffeeeefff3fefff36effffffbfbfff3f3ff",
  "f3f3g11/bffffbffff3b77fffebeg11/eg20/7f37ff7ef6fffffffffeffffbfbffffeg10/7bf7fffefefff",
  "bb7fffeg151/bff7fff7b6f636aeffaffffff6fff77g22/efefffffff7fff7ffefaeb6feffe7f7f7bfffff",
  "f7f7effef73ffffff6efffffffffefefef3fbfe636efeeffeg144/affaffffffffag14/afffffbffebffff",
  "aafbg27/efaffffffffbg17/ag17/eefeffffffffaafffffaffffefaafaffff7faf2f7afffaffffafeffff",
  "fff2f626effeefebff3fbffeeeeg14/a27fefabfa3ff3fbg30/6fe66efff2ff6f676effefff"]

/-- Packed bitset 36 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask36 : Nat := sunMask% [
  "fffffffefffffff7g23/7g41/7g15/eg37/7g455/bg21/bfbfbg33/bfb7g17/7g24/bfffbffffff7g18/ef",
  "ffffffffeg19/bfbffffffffbffffffffbg11/bfffffffffbg17/effffag18/ag11/eg169/3g23/2g95/7g",
  "159/eg29/eg10/bg38/eg41/eg14/eg77/7g18/effff6g29/7g26/bg23/bfbg15/bg17/eg11/eg37/afffe",
  "fffffbfeg189/eg35/efbbff7g17/eg25/bfff6g173/7g59/7fffff7g47/7g20/eg46/bg15/3fffffbfbg2",
  "1/eg32/6ffffeg12/eefffffffffag49/bfffffffffbg47/ag24/6ffffffff7g119/7g167/7g23/7g65/7g",
  "219/bfffbfffffffbfffbg25/bg57/efffffffffbg83/7feg15/3g23/3fffffbfeffffffbfffff7g30/bf7",
  "g41/7fffef6fffffffffeg23/bfffffffefffbfffffeg151/bff7ffffffff3fag57/efb6g20/effeff3g19",
  "/efff3fbfff3feg294/effeg47/7g23/6ffeg46/efff6ff6ffffeffffff"]

/-- Packed bitset 37 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask37 : Nat := sunMask% [
  "fffffffefffffff7g17/7ffff77fffeeg36/7g53/7ffffeg443/7fffff73g16/77fffbfffbg27/3fffffbf",
  "f7f7fffff77ffffffff7f7g21/7bfffbffffff7bg16/eaafffeffffeg19/bfbffffffffbbffffffabg11/b",
  "fffffffffbag16/effffaffbeg14/bfffffffffefefbeg163/6ff3g23/36g11/7g16/77fffff6f7fffffff",
  "ffeg13/6fffeg13/7g14/7g159/eag28/eeffffeffffbg38/eeg40/eg14/efaffebfag31/eeg36/7ffffff",
  "fefffffffff7eefff6fffeg15/bfffffffff2fefefffag10/bffffffbbg27/aaafeffffffffabg22/bffff",
  "ffeg37/bfffefffbebfeg20/7g23/7g17/eg16/effffeeffffff6g10/eeg41/effeg11/bfffbg23/bg17/a",
  "g17/a6bbff7g17/effbffbeg18/bfff6g170/7ff7g17/7g41/77ffff7ffffff7g31/7ffffffff7g14/bfbf",
  "ffaf2fff2g20/7ffff73ffafbafeg21/3fffffbg22/7eg20/7ffffffff6ff2f2ffebg11/aeffffeffffag2",
  "4/eeg23/bfffffffffbfffffffeg34/7ffffbg24/6fefff6ff7g17/7ffffffffeffag10/eg18/bffffeg51",
  "/eff3g14/2f2fffafb3g23/ag16/aag10/bbfffffeffffa7g14/7f6effff73g23/7ff2fbfffffeffffffff",
  "f7g33/7fefffffffff7fffffeg17/eg25/7g222/b6f6bfbeffefb7ffbg25/bg18/6g13/7g21/effeg38/7g",
  "12/eg23/7g16/e76eg15/3ffffff7g16/3fffffbeeffffffffbfff7f7fffffbg22/b77fffebg12/eg22/37",
  "fffef7fffffffffeffffffbg15/7bfffffffefffbb7fffeg154/7ffffb6ff3fag14/77g24/eg17/ef7feff",
  "fff7g11/7effef73ffffff7g16/3fbff73eeffeffeg288/efeefeffffffeffffeg20/eeg35/6ffefeg39/7",
  "ffffffff6ff6ff7feffffff"]

/-- Packed bitset 38 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask38 : Nat := sunMask% [
  "fffffffefffffff7g21/e67fffeeg11/eg17/eg22/eg37/7ffffeg443/7fffff73g15/b7ffbfbfffbg27/3",
  "fffffbffff7g17/7g24/7fbfffffffbg305/effffeff3g23/27feffbffffff7ffffeg15/eff7ffffffffeg",
  "16/eg20/7fffffffffef77g158/eafffffffeg21/effffeffffbg38/eeg40/eg16/afffbf2g31/eeg32/bf",
  "ffffeffefeeg10/e6fffef7feg15/bfffffffffbf7fffffag10/bffffffb3ebg14/bffbfffffffaaefefff",
  "f7fffbbg12/7fffafffffbffbffeeg41/6fffafbg22/7g21/ef7ffeg14/effeg13/eefffeefffeeeg11/ee",
  "g41/effeg10/7bffffeg19/bffffffffeg11/eg17/eebbffffbg41/bfff6g22/6f7fff7f7g15/7ffffffff",
  "feeefffffff7g17/7fffffffef6g43/7g14/eeg11/bf7bffb76g24/bffbbg11/bg10/bffffffbebfffffbg",
  "39/77ffff3fbg18/afafffag19/bfffffffffafbefeg26/bg23/eg33/afaffeg12/afffffeg29/eeg23/bg",
  "16/eeg64/efefffeff7g26/efeeg10/eg17/efffffeg51/efe7g14/af2fffaf3feeg14/bfffaffaeffffbf",
  "ebg19/bbfffffeffeffffeg14/6g30/7ffaf3fefffeg13/7fffffeg23/7g17/eg25/eg219/eg21/6f6fffe",
  "fffff7g47/7fffff7feg27/ef7g23/eg15/3g11/eeg23/7g16/efeeg15/3g23/3fefff36effffffffbffff",
  "f7fffffbg22/b7fffffbg12/eg22/3ffffeg11/effffffbg16/bf7fffffffffbb7fffeg159/beff3eag14/",
  "7g44/befeffeg14/7fffef73g21/ef3fbfe63efffeffeg147/eg32/ebffffaafbg27/eg28/ag29/bbfffff",
  "affffffbefbffff7fbfbffbg20/ebffffeffebffbfbffeeeeg14/a2ffefaffag45/2ffefe76effffff"]

/-- Packed bitset 39 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask39 : Nat := sunMask% [
  "fffffffefffffff7g21/ef7fffeg37/7g15/eg37/7g455/3g15/bfbfbfffffbg27/3fffffbfffffbffffff",
  "fbg12/bg22/bffffffbg314/7g23/67g11/7g20/eff7ffffffffeg20/7ffeff7g20/ef77g158/eg35/efff",
  "fbg38/eg41/eg55/ebbg41/ag11/effffafffffeefffeg18/bg10/eg15/bg17/bfbfffbfbfafefefffffff",
  "ffbg17/bfffffffffbfag41/efffffbfeg189/efffffeg29/e7fbg20/effbfff7g18/bfff6g168/7ffff77",
  "g64/7g30/7g11/7ffff7g20/eg20/bfffffbffffffffaffbfefffbg17/bfffffbg23/eg32/affffeg12/eg",
  "60/bff7g14/bg20/7g43/effffffff7g83/eg32/eff7g167/7g36/7g46/efffff7ffeg20/eg193/bffffff",
  "fbfffefbfffbg58/7eg19/bff7eg39/bg11/eg23/7g17/bfeg15/37fffff7eg15/3fffff37eg43/bfffffe",
  "feg35/7fffefefffffffffeffffbffffffeg11/bfffffffefffffffffeg163/3fbg55/efefbeg20/efffff",
  "3g23/3fbfff3fefeg297/bffff7ffffffbg29/ebffffbg21/77feg50/effefff7effffff"]

/-- Packed bitset 40 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask40 : Nat := sunMask% [
  "fffffffffdfdfffdf7g13/dff5fff7f55fdff57ff7ff7ffffddfdffffffff7ffdff55ff7ffdff7f7g14/df",
  "dfffffffffdg14/5ffdff5ffd7d75ffffff9bffdg19/b9fbd9bbffffbbf9dfbffbfffffbdfffffff99f9df",
  "fbf9dbddfffdg13/dfffbddfdg20/dfffd999ffd9d9f9ddg294/df5fdd5f5fd7g18/d9ffd3ffffff7fffff",
  "ffdfd9ffffff5fdbdff9dbd57f5ffd5f7ff7ffffff7f7ff3dddfdfffffffdfdbff5f7fd9ffffff59fff1g1",
  "2/bbfbffffffdg13/bbfbdfdbfbdbffffffbbfffbfffbd9ffffff9bf9dffbfbfbfbfffdfffddfffffffdff",
  "fffdg11/9bf9fbbbffffdffffffbfffffbf9ddffffff7f1f5d7ffd5g13/3f1bf1bf5b733f995fffffffff9",
  "fddffff7g13/7f5ffd7f7f57ffffffff3ff3fffdffffffffbfbbfbfffffd7fff517f5f557f1f77ffffff5f",
  "f97f5ffd77g12/7ffb7fdffb797dfd777fff7ffffffbfdff7g13/7ffff95dfd77ffffffdfffff5ffdg14/5",
  "dfdf95dfff5fdfb717ff9f5g150/df9dffdfffdg19/d9dfffffffdfbg13/bfdf9f9fdffddddfffffffddfd",
  "ffffffffbd9fdfddffdfffffff999dff9fbddfdfffdfdddfdff99ddfffbfff1f3ffddffddg13/7dff5ddff",
  "fdd7dfd5fffffffffbfffffff5ffffffffb3dfd5dffff5d7d5fffffff1d3fffdd7fdfffffff99bffd393dd",
  "fffffff1f3f5dfb3f7ffffffbfbfb5bg20/9bd9fffffffb9bd7ffff77ff9bdfffbf7ffbff7ffb9f7fff9ff",
  "9g14/9ff3g13/b9bf9fbdf5bffff7ffb9bf1ffdfddg14/5g21/df5ff57ffff7g11/dfddfffdddffffd5fff",
  "5dfffd5d7g10/ddff7g12/dddffd5d5fff5ffff5ffffff5f7ff5fffffbdffd7ddfffdg13/bffbdf9ffbd7g",
  "15/bfbffffdg10/951bffffbg12/bffff3g15/9f99fffd9ffff57fffb7fdff9ddffffff7f7f7f5f7f77g12",
  "/7f7f55dd7f5f7fff577fff77g10/7f5fff5fffffff7f7g39/7f7f7f5dff575dfff5ffff77ffffff5f5d5f",
  "5f5d7g15/1b53df5b737fbb7g10/9dbff9fdfffb9dfff995b5ffffbdf7d57ffffffdf9g15/dffdff5f1d5b",
  "ffff53ff9f535f195fffbfff1f1ddf5f5fd7g12/3f1ff5ff5ff5bfbdg16/9fdfffffffff9dddffffff5ffd",
  "d7ffffff3f1fdfdffddg13/5f5fddffffd51f1ff5fffdd5ffffff1ffdffffffdg25/7ffd5g17/7ff9fdfff",
  "9fdff7bffff5dff5fffffffbfffff7dfddfffffff9dfdff3g29/7bddff5fddg14/799bg10/d9ff7fffffff",
  "9dfffd9fffddddfff9d9ff5fdg15/df9fff5fdg21/ddffff599bg14/1f19f9df5g15/7fdff59fdbf97fddf",
  "73ffbf3ffbbfbffdfff1f99ffff1df13f9ff9g12/1f3ff3g12/bfb9fdffbdf97ffff71f9bf95f5ff5fffff",
  "f5fffdd7ffff7g12/7fffdfdffff57fffff7ffff7ffffddg18/5fffff7ffff7g12/5fffdg13/7fffdd5fff",
  "ddg170/dddg14/ddffdfd7f57ffdfdfff7ff7ffddfdffff7ffffffffddddg26/d5dfffffffffddg13/dffd",
  "dfddff5dd5g146/bfff5f5g21/79fffffb7fffff9dg10/ddfffdg12/5dff5f3fff5dfdffffffffdf9fffdd",
  "ddffffffffd9ddfffbfdfffffffffb9fff5f5g149/bfff5bff5b5f5df7g12/793f51dfff5fffffff7f7f77",
  "fffffffd9f5f79df5ff93f51599ff95d7fd7ffffffdf1fd3dd5fdffffffffbbffbffdfffddffd9f93f5159",
  "1fd5g156/dg17/bdfbffd9fbffb9f9ffbbfbg21/9ffff99ffffddg10/bg18/bfbffddfdffffffff9bfffff",
  "9ffffffbffbfffb7fffdf5g13/bf9bd9ffdb75ffd9773ffbf7ffbbfbff9g11/99f9ffbffb7ffdf7ffffffb",
  "fffdf7fdfffffffffbf9ffdffbf7b7fff7f7fdf55bf99f5"]

/-- Packed bitset 41 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask41 : Nat := sunMask% [
  "g38/7g41/7g69/bbg29/bfffffbffffbg18/bfffffffffbg53/bfffffffbg300/7fffff7g22/bfffbg24/7",
  "ffbfffffbff7f7fff7f7fffffffff7f7g21/7ffffbfffffffbg17/bg29/bfbffffffffbbfffffffbg11/bf",
  "ffffffffbg41/bg11/bfffffbfbg152/7fffff7g26/b7fffff7fffff7g25/7fffff7fff7g13/7g17/7ffff",
  "bg15/bg154/bg28/bg10/bg97/bfffbfbg33/7g35/7g17/7g24/bbfffffffff3fbfffffbg10/bg35/bbbff",
  "ffff7fffbbg12/7fffff7fffbg40/bfffbffff7ffbbg23/7g23/7g47/7g62/bg33/bg17/bg17/b7bbg46/b",
  "ffff7g10/bg158/7g26/bff7fbb7g28/b7g11/7g31/7fbfffffff7fffffffffbbffffbfffbf3fff7g25/7f",
  "ffffbg39/7g35/7g11/3f3g15/bg35/7fff7g20/bg10/7bg40/7g29/7fffff7g62/bff7g23/7g29/7bg16/",
  "3f3fffff7g38/bffbfffffffff7fbffffffffb3fbg15/7f7g26/bffffff3fbg15/7g35/7g41/7g17/7g223",
  "/7f7fffffffff7g239/bfff7f7g28/b7fffffbg35/3fff7g48/bg156/bfff7ffffbg38/7f7g13/7fff7fff",
  "ff7f7fbfff7f7g11/7g32/bff3fffffbg184/bfbfffbfbg86/bbfffffbffffffbffbg33/b7fffff7fbffbg",
  "23/bffffbg43/7fffff7f7g11/"]

/-- Packed bitset 42 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask42 : Nat := sunMask% [
  "fffffffffdg21/dff5fff7f5ffdff5g11/dg11/7ffdff5g26/dfdfffffffffdg14/7ffdfffffdfdfffffff",
  "f9fffdg19/bdffd9fffffffff9dfbffbffffffdfffffffbffbffffffdbddfffdg17/bddfdg26/9dfffbddf",
  "9dg300/dg29/bg17/bffffff7ffbffffdffd7f5ffd5f7ff7ffffff7f7ff3ffdg15/5f7ff9g11/3g12/bbfb",
  "g20/bbffdffbfbdbffffffbbfffbfffbdbffffffbbfbfffbfffbg10/dfffffffdfffffdg12/bf9fbfbg17/",
  "bf9dfffffffffdfddg26/5b73ff9f5g11/dg19/7f7fff7f7f5g12/3fffdffffffffbfbbfbffffff7fff717",
  "fdff7ffbfffffffff7g33/7dfffd77ffff7g25/7ffffd5ffd77ffffffdfffff5g17/5ffdfd7ffff7fffff7",
  "fffdg154/dg28/9dfffffffffbg17/bfbg28/d9g16/99fffbfbfffffffffdddffffdg10/1g23/7dff5ffff",
  "fdffdfd5g26/bfdff5dffff5ffdffffffff1dffffddffdfffffff9bfffff9fdffffffff5ffffffbg13/bdb",
  "g22/dfffffffffbbd7ffff77fffbdg11/7fff9fffff9ff9g14/bff3g20/dffbffffffffbffbg155/bg24/b",
  "ffffffffbg17/bg17/d71bffffbg12/bffff3g15/9f99ffff9g12/dg13/7g25/5dff7f5fffff5fffff77g1",
  "6/7fffffffff7g41/7fffffff77fffff7g40/5fff5fffffff7g10/ddg17/5fffffffff7d5fffffffdfdg21",
  "/7f7fffffff7fffdfffdffddg151/5ffdg57/bfffffdfdff7fffff5dff5fffffffbffffffdffdfffffff9d",
  "fdff3g29/7ffdg20/7bg25/dg20/7g17/dfffff5g24/dffff59g16/1ffff9g29/9ffdff7fffff3fffffbff",
  "ffff3fbfffff1ff13ffff9g12/1f3ff3g12/bfbffdffbff97ffff79f9ffbdg11/7g23/7fffdffffff5g16/",
  "dg25/7ffff7g12/dfffdg18/dfffffdg193/d7f5g16/dg15/ddddg26/ddg10/ddg16/ddffffffddg147/bf",
  "ff5f5g22/9fffffb7fffffbg12/dg16/5dff5f3fff5dfdg10/bg15/ddddg15/bdfffdg151/bfffffffdbg1",
  "8/7fff5dffffdfffffffff7f77g12/7fff7fff3f517fbffb5f7fdfffffffdf1ff3dfdg14/bg11/9ffffffd",
  "g186/9fbfff9fbg27/9ffff99ffffddg10/bg18/bg16/9bfffff9ffffffbffbg24/bffffbfffb77ffffffb",
  "ffbg22/bffbffbffbg30/bfbfffffffff7fff7f7ffff7bfbbff"]

/-- Packed bitset 43 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask43 : Nat := sunMask% [
  "g31/dff5fffff77fdff5ffffff7ffffdffdffffffff7fffff5g28/dfffffffffdg17/dfffffffd7fffffff",
  "9fffdg19/bffffffbffffffffdfbfffffffffdfffffffd9ffdffbfffbfdg22/dg29/99fff9d9ffdg297/df",
  "ddg28/dbffffff7g17/5ffbdffffbdd7f5ffddg11/7f7ff3dfdfdg13/5ffff9g11/9g180/3ffffffffb73f",
  "ffb7g17/7g36/3g12/bffbfbg10/73g18/7fff7g19/7fff7g11/777fff7ffffffffdg16/7fffffddfdffff",
  "ffffdfffff5ffdg14/5dfdfffffffffdfff77ffdg152/dfdg29/dfffffffffbg17/dfbg28/d9fffdg12/99",
  "fff9fffffdfffffdddffffdg10/bf7g22/dff5ffffffffdff5g17/dffffffffbfffffdffffffffdfffffff",
  "bdffffffffdfffffffbbfffff9g10/bf7ffffbff7g12/bg22/dfffffffff9bd7ffff77fffbdg11/7fff9ff",
  "fff9ff9g14/bff3g14/9ff9ffdffbg16/dg175/bffffffffbg17/bg17/9f1g18/bffffbg15/9f99ffff9g1",
  "2/dff9ffffffff7f7f7g23/ddfd7f5fffff57g16/7f5fffdfffffff7f7g45/5dff57fdfffdffff7fffffff",
  "5f5g29/5bffffbbg11/9g10/bbffff9fff5fffffdg11/dfdg195/5g66/bfdff7g27/dfffffff9ffdff3g29",
  "/7g23/79g13/9ff7ffffffffdfffdg16/7g23/7g24/dg22/1fdffdg29/dfffff73ffff3g12/5fbbffff1df",
  "13ffff9g12/1f3ff3g12/bfb9fdffbdf97ffff7ffffff5g11/5fffddg18/7fffdffffff5g16/dg19/5g23/",
  "dfffdg18/dffffddg187/dfffdfd7f77ffffffff7ff7fffdg16/ddg28/dg28/ddffffffdg152/7f7g22/9f",
  "ffffb7fffffbg12/dg16/5fff5f3fffddfdffffffffdfbg15/d9ddg15/b9fff5g155/5bffdbg19/dffdfff",
  "ffdfffffff7f7ff7fffffffdffdf79ffdff93fd17bffffdfffdfffffffdf1ff3dfdfdffffffffbbffbffff",
  "fffdffd9ffffff59g185/9fbfff9fbfffffbg21/9ffff99ffffddg10/bg18/bfbffddfdffffffff9bfffff",
  "9g34/bffffbfffb77fffbff7g25/bbfbffbffbg18/7g11/bfbfffffbffb7fff7f7ffff7ffffff"]

/-- Packed bitset 44 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask44 : Nat := sunMask% [
  "g15/dg15/dff5fff7f5ffdff5g11/dg17/5g56/dg450/dffdff5ff7g23/bg17/dffffffdffbffffdbfdff5",
  "ffdg14/7fffdfdg15/dffff9ffffffdg165/7fffff7g18/3fffb73fffb7g84/3g22/7ffffdg30/7fffff7g",
  "34/dffffffffdfffffdg17/ddfdfffffffffdg162/9fffffffdg20/ddfffffffdfbg19/bfdg25/bfdg21/d",
  "fffffdfffffdddg11/bfffbf3ffdg19/dff5dfffffdfdff5g27/3ffffdffffffffdfffffffbdbfffff7fdg",
  "14/9bfffffffffbf7ffdfbg11/bg24/9fd9fffffffbbbf7ffff77fffbdffffffffbff7fff9fffff9ff9g14",
  "/bg23/dg10/bfbg22/5g23/5ff5fffff7g11/dffffffddfffffd5fffddg18/dg21/dddg37/dg17/dfbffbg",
  "17/bg17/bd1g18/bg23/dffff9fffff7g20/7f7fff7f77g14/7f55fd7f5fffff57g18/dfff5fffffffff7g",
  "45/dg10/dg14/dg23/bff3ffdbf3ffbbg11/9g10/bbfffff9fbfffffbfffdg10/9g32/3ffdff7ffffffffb",
  "fffbf1g23/1ff5ffffffffbg29/9dfdg20/5fffdg17/dfdffdfffff59f1ff5g12/9fffffffffdg50/dffff",
  "fdfdfffbffffffffdg17/dg45/dfffffddg15/9g12/d9g21/dfffffdd9g22/dg28/dfffffbfbg14/9f9ffd",
  "ff5g21/bffbfffffdf7bffff3g12/dfbbfffffdf1bffff9g12/9f3g24/df9fffff7bfbg20/dfffff7g23/5",
  "g60/dg22/dfffffdg170/dg16/ddffdfd7f77ffdfffff7ff7fffffdg44/7g28/ddg155/bfffff7g22/9fff",
  "ffb7fffff9g12/dg16/5dffdf3ffffffdffffffffdfbfffdfdg16/bg11/b9g159/dfff5bffdff7g16/dg15",
  "/7f77g13/dff5ffdfff1g10/dfffffffdf1fffdf5g22/dfff9ffbffdg181/dfffff9fffff9fbg50/bg23/d",
  "dfdffffffff9bfffffbffffffbg11/df5g22/b77ffdg29/9bf9ffbffbg50/dff5ffffff"]

/-- Packed bitset 45 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask45 : Nat := sunMask% [
  "ffffffff7ffffffdf7ffffffff7ff7ffff5fff7f55ffff7fff7ff7ffffddfdffffff7f7ffffdddffff5dg1",
  "6/dffdfddffffffffdg17/dfff7ff7f77g434/bfffff5fddg14/7bbfff5ffdff9f99fffffffffbb7fff99d",
  "ffffbfff3b9fff999dff1fd5ff9dbbffffffff3fb3ffdfdfffffffffd9fffffdf1g11/dg160/7bfffb7g11",
  "/77fffff3fffb73fffb77g41/bg11/3g15/bfbg11/bg22/7ffffdg18/7g17/7g20/dfdffffff7ffffdg17/",
  "d7ffffffffdfffffdfdfffffffffdg25/9fffffffffdfbfffffffffdfbfffffbfffffbfffffffffdffffff",
  "fbg33/dfdfffffffffdg17/dg18/1fffffdf5ffffffffdff7fffffffff9fffffff7fff7f7g11/9ffb3f5ff",
  "fffffff3f7ffb9g10/d1f9ffdff5ffffffff99fbffdg11/ddffffbff3fffbfffff3ffdg14/7ffffdff5dff",
  "ff7dffff7ffbffbfffff9df9ff9g14/dff7dffffdffffffffdbfbffd7f5ffffffffdfffdfdfffdffffffff",
  "7ffdfb7f7ffffffffb9ffbffbbbg11/77fbbf73fffffffbbf37ffff77fffbfffbfffffbff1fff9f9fff9fd",
  "1fb9b9fffffffffbfbbg13/b9bb9ffdg59/5ff1fbfff7g19/dfffffdfffff9fff3fbdg10/d5ff3g14/dff9",
  "f9dffffdg15/7ffbg11/39d3ffffffff3f35ffbff9ffbbbbffff7g10/99dffff9fff7f5fff3b91ff7f77g1",
  "4/3f9bg14/b9b9fffdf9fffff7ff7fffffffbfffffffff7f5fff7f77g11/5fd7f55fd7f5fffff77g22/dff",
  "fffffff7f77g43/dfffffdfffdffff77ffffffff1fffff3g11/9ff7ffffffff1bf7ffbbg11/9g10/3bffff",
  "19g11/9g10/9fffff5dg11/dg13/7ffdff7ffffffffbffffb9f9fff1f9fffffffff9fb7fb9ff5fffffffbb",
  "fbfffffbffffffffbff9fffffffff9d95ffffffffbfbfffffffff5f9fffffdffffffffbfdbfffdff5fffff",
  "5g28/9g44/bffbg14/bff7g23/5g10/dbffffdg27/bffbfff9dfffffffff99bbff99g11/bbg11/9bff9ffb",
  "ffffffffdd9bg20/d9fbg26/dg14/bg15/1f13g20/9bb9fffb37fffff3fffffffdffdfff3b1fff1df1fdff",
  "51g13/d3fb3g13/db9bdfdbdf9fffff3ff7ff7ff7f77g10/5dffffd7fffffffdff7dfdff55fdff75g16/df",
  "fdg17/dff55g13/dffd7ffffdg18/dfdfffdg170/ddg12/75fddffdfdff77ffffffff7ff7fffdfdg13/ddd",
  "g28/7f7ffffffffddg14/dfdfff7ff7ff7ffbg13/bg11/bfffbg43/bfffbfffffbfbg17/7g24/7fffff7ff",
  "ffffffbfffff7fffffbg10/b1ffff9fffffb3fffffbbg11/9g22/3fffffddg10/bffffdddfffffffff99df",
  "ff9g12/dfffff7g154/bff9dff1ff3g13/99fdbg14/7ff7g10/9ff97fdffd3ff1f99fd1fb9f9fffffffff1",
  "f93fd5fdffffffffbbfbbfffff7fdfff9fffffdfb7ff7g160/bffffffff9fbbdfdfff5f9ff37fbfbf7fbfb",
  "37ffffbdfbffbffffffffdffb5f9ff75ffffbg11/b7ffff7ffffffffbfbbffdfdf5g13/bfff7ffbg11/9fd",
  "fffffffffbfffff9ffdfffb37fffbg11/bbg15/99fdffbfddfff9g10/9f9fffdf5fffffffff9ffdg22/77"]

/-- Packed bitset 46 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask46 : Nat := sunMask% [
  "g15/df7g16/5fff7f55ffff7g11/ddg16/ddg37/dg17/dffffff7f77g440/dfddg15/bg12/99fffffffffb",
  "bfffff9dfffffffffb9fffdbbdffdfffffdg29/dbfffffff9g172/7fffff7g11/7ffffff3fffb73fffb7g7",
  "0/bfbg11/bg22/7ffffdg18/7g17/7g20/dfdg11/dg18/7ffffffffdfffffdfdfffffffffdg300/bfffff3",
  "ffdg19/dff5dffff7dffff7g32/dffffffffdffffffffdffffff7f5g12/dfdg12/7ffdff7g10/bg20/7fff",
  "fffbg10/b7ffff7ffffbfffffffffbff3fffdfbfffdffbg31/bdbb9ffdg59/5ff5fffff7g19/dfffffdfff",
  "ffdffffffdg29/dffdfddg20/7g16/dg11/7g11/bbffff7g29/d5g39/dbdfffff9fffff7g10/bfffffffff",
  "7f5fff7f77g14/7f55fd7f5fffff77g22/dfffffffff7g56/dffff77ffffffff1fffff7g23/dbf7ffbbg11",
  "/9g10/3bffff99g11/dg29/dg13/7g14/bfffff9fdfff5fdg15/9ff5ffffffffbfbfffffbg21/9d9dg28/d",
  "g11/bfffdffdfffff5g91/bg26/7g10/dbg39/ddfffffffffbfbfffb9g11/bbg27/dd9g21/dg29/dg30/5f",
  "f7g20/dbbffffbb7g21/b9ffffdf5g39/9bdfffdfdffffffff7ff7ff7ff7g10/7dfffff7g10/7fffff75ff",
  "fffdg83/dfffffdg170/dg13/7ffddffdfdff77ffffffff7ffffffffdg44/7f7ffffffffddg14/dfdfff7f",
  "ffff7g146/bfffff7g16/bfffff9fffffb7fffffbg12/dg22/3fffffddg16/dg10/dddfffbg12/dfffff7g",
  "154/bffbffffff7g13/bfffbg31/b7ffffffffbg26/7g13/bbg19/b7ff7g175/dfffff9fffffbfbg69/bff",
  "fffdfdg15/bg18/dfdg22/b37fffbg28/99fdffbffffffdg28/9ffdg22/7f"]

/-- Packed bitset 47 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask47 : Nat := sunMask% [
  "g34/5ffffff5g11/7ffffdffdffffffff7ffffdfffffffdg21/ddffffffffdg17/dffffffff77g440/dfdd",
  "g14/7bg12/d9fffffffffbfffffbg11/bdffffbfdff5ffdg14/7ff3ffdfdg18/9g11/dg304/7g23/7g17/7",
  "g53/7g14/dg49/bfffffffffdfbg11/bfffffffffdfffffffbg45/dg17/dg18/1g29/dg29/7f7g26/d1fff",
  "ffff7ffffffff99g16/ddffffbff7fffffffff7g17/7ffffdff5fffff7ffffffffbffffffffdffdffdg14/",
  "dffffffffdffffffffdffffff7f5ffffffffdfffffdg12/7ffffbg15/bg16/77fffffbg16/77fffbg12/5f",
  "ff9fffff9ff9g14/bffbg14/9bf9ffdg193/77fffffffffbfbg15/bg17/bf1g23/bg15/9f9g32/7f7g20/d",
  "fffffd7f7g39/7g46/dfffffdfffdffff77ffffffff7g17/bff7fffffffffbf7g15/bg10/3bffff3g62/7g",
  "229/bg26/5g10/dg57/bg25/dfffdg65/dg55/bf9g11/3g10/dfffbbdfff1df1fffff9g14/3ff3g14/b9fd",
  "ffbdg19/7g10/7dg16/7fffff7fffff75g83/dfffffdg184/77fdfffffdff77g11/7g20/dg31/7g24/dfdf",
  "ffffffff7g152/7g16/b3ffff9fffffb7g18/9g22/3ffffffdg10/bfffffddfffffffff9dg17/dg160/bg2",
  "3/9ffdbg14/7ff7g10/dfff7fdffd3ff1fdffffffffdfffffffff1fd3ff5g10/bbffbfffffffdfffdfffff",
  "ffbfff7g169/bfbfffdfffff9g11/bfbg25/df9fffdg31/bfbfffdfdfdg13/bg30/bg12/b77g15/bg16/99",
  "fdfffffffffdg12/dfffdg11/9ffdg22/77"]

/-- Packed bitset 48 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask48 : Nat := sunMask% [
  "g34/dffffff5g16/dg16/dg29/ddffffffffdg17/dfffffffff7g440/dfdg15/7bg10/dfd9fffffffffbg1",
  "8/dfffddfdff5g20/7g21/df1g11/dg415/dg49/bfffffffffdfbg11/bg17/bg63/dg306/dffbg23/3g21/",
  "bg16/dfffffdffbg17/bg14/dffdffdg194/7fffffbfffbfbg15/bg19/7g23/bg15/bfbg55/dfffffd7g41",
  "/7g46/dfffffdg39/7ffffffffbbf7g62/7g262/bg37/dg57/bg25/9g69/dg55/bf9g26/7bdfffdff5ffff",
  "fbg33/9fdfffdg16/7ff7g11/dg13/dfffdfffff7g43/dg17/dfff7g23/dfdfffdg185/5fdfffffdfff7g8",
  "9/dfdfffffffff7g169/b9ffffbfffffb3g18/9g22/3g23/ddfffffffff99ffff9g18/7g466/dfffff9g39",
  "/df9g35/bfbfffffdfdg13/bg30/bg12/bf7g15/bg16/ddfdg22/dfffdfdfffffffff9ffdg23/7"]

/-- Packed bitset 49 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask49 : Nat := sunMask% [
  "g15/dg18/5fff7f55ffff7g11/dg16/dfdffff5g17/dg14/dg17/dfff7ff7f77g434/bfffffdfdg15/7bbf",
  "ffdfffffbf99g10/bfffff9g11/bfffdffdff9fd7ff9ffbg27/bfffffff1g173/bfffb7g11/7ffffff3fff",
  "b7ffffb77g41/bg27/bfbg97/dg85/9g21/dfbg93/dg156/bfffffbg25/7fffff7fffff7fffffbfffffbg2",
  "3/7g17/bfff7f7g27/7fffff7g10/bfffbfffbbg14/bff73g10/37ffff7ffffbg12/3fffdfffffdfdffbdg",
  "13/bg21/dg59/7ff7fffff7g95/7g26/3fbfffbfffffbfbbg15/dg16/7ff5g22/9g15/bdbdg22/bg17/77g",
  "13/d7f77fd7f7fffff77g32/7f7g44/dfffffffffdffff7fffffffffbg17/bg11/bbf7ffbbg105/bff9fff",
  "ff9g11/bfff9ff7fffffffbbfbfffffbg21/ddfdffffffffbg13/9g14/bffbfffdff5g97/bff7g23/7g10/",
  "dg41/dfffffffff99bbffb9g11/bbg12/bg38/dffbg26/dg14/bg17/b7g20/dbbffffbb7g21/bbfffddf5f",
  "ffff7g33/9bdfffdfdg14/7ff7g11/dfffff7g16/77fffffdg40/77g41/dfffffdg184/7ffddfffffff77f",
  "fffffff7g53/7f7ffffffffddg14/dfdfffffffff7ffbg29/bg53/bg19/7g30/7ffffffffbg22/b9ffffbf",
  "ffffb3g18/9g22/3fffffdg17/dg10/ddffffbg18/7g466/dfffff9fffffbfbf7g29/dg37/bfbfffffdf5g",
  "13/bfff7g26/bg12/bf7fffbg28/ddfdffbg23/dg11/9ffdg23/7"]

/-- Packed bitset 50 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask50 : Nat := sunMask% [
  "fffffffe6ff5fce5f7ffffffff76fffffffffc6755fe6g11/efddg14/effffdff5ffeeefffffffffc645g1",
  "4/dffdg14/df557ff6f77g440/5f55ff1357fffffffb733ffb5fb1fbbf99ffffffff7bbfffbf9dfffffffb",
  "f31fffbbbfff1fd3ff9ffbffffffff377fffbfffffff7fff9bffff97f1fffffffbf35g161/76fff36g10/6",
  "6ffffff7fff26ffffff6g10/eeg29/efffffffffe6ffff7g11/bg11/bg13/eg13/d55g18/dffff75fff7ff",
  "fff7f7g22/77fff5f7fffddg10/7f7fff775fffff5ffdfffffdf5fffffffffd755g297/affbff2f59g20/7",
  "ffff9ff68g32/bffffcef4efaefdffffffffc2f6fff3f4ffffff9ffffd9f9bff9ffffffff7fddfe6f6efff",
  "efffafffffeebebfffffffff7fffbffb3fff311feeff6ffff7fffdbfffffffffbf33fffebbfffcfd2fbca9",
  "ffffffffee76g15/dbf9ffdffffef2fffacb96feefeeg13/c4g11/4g11/5ff4fefff7ffffffffcffdfffff",
  "ffd7ffffeeffffcfffffedg10/e6g14/dffdffdfddffffffff5ffffffff6ff6ffeffbff3f31ffadg10/3f3",
  "fffbfffffaeafff2g11/aeg16/eee7ffaffbg14/364fff37g10/bdbdfffdf9fff4f7ffffffffefafffefff",
  "ff6f56fd6f67g14/7fd7fc6f4ffe6ff6g20/7f5fffffffff6f6g29/5g12/7fcfffefffffefeef66fffffff",
  "f2f7fff276fffffffffaf7fffffffff6bf2ff2g11/abeeffffffff3fffffabebffff6afffbfaffffffffaf",
  "eg11/77fffffbfff7f7fff3f3g19/a8fd6feaf9g11/affb9ff5fffffffabffeffffbg21/bfbfffffffffbe",
  "bffffffffea4cfffbf8fffff8ffbffbfffd5fdffffffffaffeg19/effbg10/4g15/eg25/7fffff7fffaff7",
  "g22/73fffff9ffbfdbffff7g28/dfdfffd5efffffffff9dbfff9g11/bg11/9fcfffffffffbf9fffbeafffd",
  "fdg15/bccg11/9g22/7afffffag15/4fa7fffffffff3bfffdfd5ffdaaffffff6g21/b9ffff6f7fd4ff6ffe",
  "ffefffffffd64g12/affdf99dfdfdfdfdf5fffd5f85ff6fe6g10/75fff7e7g17/5fffffdg15/eeg23/77g1",
  "5/67ffff7ffffffedg11/dfffffdg169/d9f8ffffffffdfffff99ff9fffffffbaffffb7fffffdffdg37/d3",
  "fdfff7f6fffff11f99f9g12/3f9ff17fffff7ffbffffffff6ffefeg10/bffff3g11/ag11/bbg11/7g16/aa",
  "feg14/737fffff67fffbg11/3f6fff366ffffffffbeg10/bg10/b99fffbfffffbbfffffbg11/98g11/bg10",
  "/9ffffedcfffffffffcbdffffbg10/ddffff9f7g11/1fffeg17/eg13/9fffffffbfffffffafffffbfbffff",
  "fefefffffffbfffffefafffafffefbf8g11/dfffffbfffffffffbfbfffffdg11/dfcg13/bffb7fee3a3g16",
  "/bbfffffffeg14/bffffffffb7fbffffefbffeff6ffebfbffffffff76efff73bfffffe7ffffbbfffff7fef",
  "3f3fa63a6fafff6g147/eg21/9f8fffdfffff9fffffag29/eg23/dg17/9fdfffdfdfffffffffbf9fffafff",
  "ffffffbffffffff9ffbffffffff8g11/8bf6fffffeffffffffeefeg14/b3fbffaffafff9fbg26/9ff9g20/",
  "efff"]

/-- Packed bitset 51 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask51 : Nat := sunMask% [
  "fffffffe6ff5fc6577ffffffff76fffffffffc6755fe6g11/efddg14/effffdff5ffeeefffffffffc645g1",
  "4/dffdg14/df557ff6f77g440/5f55ff1357fffffffb333ffb1f91fb9f99ffffffff7b3fff9b9dfffffffb",
  "f31fffbbbbff1f53ff9ffbffffffff377fffbfffffff3fff9bffff97f1fffffffbf31g161/76fff36g10/2",
  "6ffffff7fff26ffffff6g10/eeg10/7g18/efffffffff66ffff3g11/bg11/bg13/eg13/d55g18/dfffd75f",
  "ff7fffff7f7g22/77fff5f7fffddg10/757fff775fffff5ffdfffffdf5fffffffffd755fff7g293/affbff",
  "2f59g20/7ffff9ff48ff7g29/bffffcef4efaafdffffffffc2f6fff3f4ffffff9ffbfd9f9bff9ffffffff3",
  "f5dfa6f6efffefffafffffeebabfffffffff3fffbffb3fbf311faeff6ffff7fffdbfffffffffbf33fffebb",
  "fffcf52fbca9ffffffffee76g15/dbf9ffdffbfef2fffac316feefeeg13/c4g11/4g11/5ff4fefff7fffff",
  "fffcffdfffffffd7ffffeeffffcfffffedg10/c6g14/dffdffdfddffffffff5ffffffff6ff6ffaffbff3f3",
  "1ffadfbffffffff3f3fffbfffffae8fff2g11/aeg16/e667ffaffbg14/364fff37g10/bdb9fffdf9fff4f7",
  "fff7ffffefafffefffff6f56fd6f47g13/d7fd7fc6f4ffe6ff6g20/7f5fffffffff6f6g29/5g12/7fcfffe",
  "fffff6feef66ffffffff2f7fff236fffffffffaf7fffffffff2bf2ff2g11/abeeffffffff3fffffabebfff",
  "f6afffbfaffffffffafeg11/77fffbfbfff7f7fff3f3g19/a8f96fe8f9g11/affb9ff5fffffffabffeffff",
  "bg21/bfbfffffffffbebffffffffea4cfffbf8fffff8ffbbfbfffd5f5ffffffffaff6g19/effbg10/4g15/",
  "eg25/7fffff7fffaff7g22/73fffff1ffbfdbffff7g28/dfdfffd5cfffffffff9dbfff9g11/bg11/9f8fff",
  "ffffffbf9fffbeafffdfdg15/bccg11/9g21/b7afffffag15/4f87ffffffff73bfff5f95ffda8ffffff6ff",
  "fbg16/739ffff6f7fd4ff6ffeffefffffffd64g12/affdf99dfdfdfdfdf5fffd5f85ff6fe6g10/75fff767",
  "g17/5fffffdg15/eeg23/77g15/67ffff7ffffffedg11/dfffffdg169/d9f8bfffffff9fffff99ff9fffff",
  "ffbaffffb7fffffdffdg37/d3f5fff7f6fffff11f99f9bg11/3f9ff17ffffb7ffbffffffff6ffafeg10/bf",
  "fff3g11/ag11/bbg11/7g16/aafeg14/737fffff67fffbg11/3f6fff366ffffffffbeg10/bg10/999fffbb",
  "ffffbbfffffbg11/98g11/bg10/9ffffedcfffffffffcbdffffbbfffffffffdddfff9f5g11/1fffeg17/ef",
  "ffbfffffffff9fffbfffbfffffffafffffbfbfffffefefffffffbfbfffefafffafffafbf8g11/dfffffbff",
  "fffffffbfbfbfffdg11/dfcg11/bfbffb3fe63a3g16/bbfffffffeg14/bffffffffb7fbffffafbffeff6ff",
  "ebbbffffffff76efff73bfffffe7fbffbbfffff7fef3f3fa63a6fafff6g147/eg21/9f8fffdfffff9fffff",
  "ag29/eg11/bg11/dg17/9f9fffdfdfffffffff9f9fffaffffffbffbffffffff9ffbffffffff8g11/83f6ff",
  "fffeffffffffeefeg14/b3fbff8ffafff9fbg26/9ff9g20/eff7"]

/-- Packed bitset 52 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask52 : Nat := sunMask% [
  "fffffffe7fffffe7g11/efffffffffe677ffeeg11/eg40/e6g36/7ffffeg449/7g16/bfffbfffffbg27/7g",
  "19/bffffffff7g24/7fbfffffffbg313/7g23/77g11/7g23/7g29/7fffff7g10/7g11/77g303/6g32/eg38",
  "/effefaeg10/e6fffff7g29/7ffffeeffeg14/ebfbg16/bbfffbbbfeeffefffffffffbfffffffffbffbfff",
  "fbbfffeffafbebg10/eg30/afffafbg154/efffffff7fffeg23/eebfffeg11/eeg17/effffeffbg15/eg25",
  "/bfff6g10/efffffefffff6f7fff6f7g26/eeg23/7f7fffffffff6g31/7g14/eg11/eg12/efffffe77ffff",
  "fffffeg14/affeg11/ebfeg15/bfbfffffafffbfaffffffffeg24/7fffff3fbg19/eefffffffbg14/bg11/",
  "afffeffffbg23/bg21/eeg34/effeg22/bg26/eg62/7g107/bffffebg22/eg58/6fbg22/abg28/bbffffef",
  "fff6ffeg14/6eg29/7ffff7fbfffeg13/7ffff7g41/eg41/efffff7g198/bg18/bfffffffbeffffb7g47/7",
  "fffff7f7fffff7g45/eg29/eg24/7g16/ebfeg15/37fffff7g16/3fefff37efffffffffeg33/bg19/eg27/",
  "eg11/eg23/bf7g15/eg162/e3bg17/bg23/bg11/bffffeffffeg17/7effff73g21/ef3fffe63bffeg185/b",
  "fffffbg89/bfffffbfffffffffbg11/bffffffffeg11/effffffffeffffffffeefeg15/7fbffeffag56/ef",
  "ff"]

/-- Packed bitset 53 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask53 : Nat := sunMask% [
  "ffffffff7ffffff7g10/77g10/777g94/7g448/7g16/b77fffbfffbfbffbbg16/bg10/3bfffbbbfffbffff",
  "fbffbffffffff7fffffbg17/b7fbfffffffbg164/7ffff37g10/77g10/b7g64/7g23/bg29/7g36/7g22/77",
  "g29/7g16/7g11/77g297/bfffff7g31/7g33/bg10/bg12/7fffff3f7g14/bbg11/7g24/bfbg17/bg16/7ff",
  "ffbfffffffffbff3fffffbffffffbfbfbbg40/7fffbfbg162/7fffbg11/bf7fffbfffffffbg84/bfff7g22",
  "/7f7fff7f7g21/7f7g27/7g11/7g77/b7g10/bg12/bfbffbg12/bg10/bffffffbfbfffffbfffbfbg39/3fb",
  "g28/bg15/bg11/bfffffffbg21/bfbfffffffffbfbg71/bg10/7g41/7fffffffffbg25/73g16/7g96/bg58",
  "/7g22/7fbg22/bbg28/bbg27/7g30/7ffff7g19/7ffff7g89/7g232/7g47/7fffff7f7g29/7fffffffffbg",
  "29/bg36/7g16/bbg17/37g22/3fffff37fffffffffbg11/bg10/bbffffbfffffbffffffbg35/bg23/bg16/",
  "bg13/7g167/3fbg17/bg32/7ffffffffbg11/bffffffff7fffff73g23/3fbff73g189/bfffffbg89/bffff",
  "fbfffffffffbffffffffbffbffffffffbg47/b7fbffbffbg60/"]

/-- Packed bitset 54 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask54 : Nat := sunMask% [
  "ffffffff7ffffff7f7g20/7f77g40/7g17/7g39/7f77g440/7f7g17/bfff7fffffbfbbg10/bfffffbg10/7",
  "3fffbfbfffbff7ffbffbg26/bfffffb7g179/37g22/37ffffff7g52/7g16/bg78/7g29/7g22/77g16/7g31",
  "0/bfffff7g31/7g41/7g17/7fff3f7g12/bfbbg17/7g18/bfbg13/bg15/7ffff7ffffbfffffffffbff3fff",
  "ffbffffffffbg96/7ff7fffff7g95/7fffffbff7f7g15/bfffffbfffffbfbg36/7g22/7g15/bfbg23/bfff",
  "ffffff7f7fff7f77g14/7fffff7f7ffffff7g20/7g11/7f7g59/7fffffffff7fffff37g10/bg12/bf7ffbg",
  "23/3fffffbbg84/bg11/bfffbg10/bbfffffffbg21/bfbfffffffffbg28/bffbg104/bff7g22/73g16/7g6",
  "4/bg23/bfbfffbfbg65/bg15/7fb7g21/bbffffff7g21/bbffff7f7fffff7g33/bbg21/7ff7g10/7ffff7f",
  "7g64/77g16/7ffff7g232/7g53/7f7g36/7ffbg29/3g36/7g16/bg17/777g39/bg11/bg10/bbffffbfffff",
  "bbg18/bg22/bg23/bg16/bg181/7g52/7ffffffffbfffff7fffffbg14/7fbg11/bbg19/bfff7g181/bffff",
  "fbg71/bg23/bfffffffffbffffffffbffbffffffffbg12/bg34/b3fbffbffbg32/bg27/"]

/-- Packed bitset 55 in the quad geo8r05neg y certificate. -/
noncomputable def certificateQuadGeo8R05NegYMask55 : Nat := sunMask% [
  "fffffffe6ffffff7g11/efffffffffe6f7ffe6g55/7g39/eg449/7g13/bffbg18/7fbfffffbffffffffbf7",
  "bfffffbffffffbfffffbg33/7fffffffffbg165/effff7g10/eg11/e7g18/eg29/eg10/7g28/bg448/efff",
  "ff6f7g29/7eg38/effeg16/7fff7f7g14/bg21/eg43/eeffeffff7ffffbfffffffffbf33ffffbbfffeffaf",
  "bebg41/3fffafbg154/efffffff7g27/eeg17/eg17/effffeffbg16/7g28/6g10/efffffefffff6f7fff7f",
  "7g21/7f7ffe6g23/7g11/6g46/eg24/effffff7g10/eg14/effeg12/bfeg15/bfbfffffafffbfag39/3fbg",
  "19/eeffeffffbg11/bg14/afffeffffbg23/bg46/7g47/eg15/eg31/7g29/73g16/7g90/bffffebg81/7fb",
  "g22/eg29/bbffffeffff6ffeffeffeg39/7g10/eg13/7ffff7g41/eg42/7ffff7g226/efffff7g53/7f7g4",
  "8/eg32/eg24/7g16/ebfeg14/737g22/3fefffbfeg37/bg25/eg27/eg35/bf7g47/bg15/afffffbfffffff",
  "efefffffffbfffffffbfffafffeg21/bg31/eg21/3g52/7ffffffeffffeffffffbg17/3g21/ef3fffaefff",
  "fbg191/bg89/bfffffbfffffffffbg11/bffffffffeg11/effffffffefffffffffefeg15/7fbffeffag56/",
  "efff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g4320/"])
private noncomputable def m2 : Nat := certificateQuadGeo8R05NegYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo8R05NegYMask1
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := (sunMask% ["g4320/"])
private noncomputable def m5 : Nat := certificateQuadGeo8R05NegYMask2
private noncomputable def m5c0 : Nat := certificateQuadGeo8R05NegYMask3
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R05NegYMask4
private noncomputable def m8 : Nat := certificateQuadGeo8R05NegYMask5
private noncomputable def m9 : Nat := certificateQuadGeo8R05NegYMask6
private noncomputable def m10 : Nat := certificateQuadGeo8R05NegYMask7
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := (sunMask% ["g4320/"])
private noncomputable def m13 : Nat := certificateQuadGeo8R05NegYMask8
private noncomputable def m14 : Nat := (sunMask% ["g4320/"])
private noncomputable def m15 : Nat := certificateQuadGeo8R05NegYMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo8R05NegYMask10
private noncomputable def m16 : Nat := certificateQuadGeo8R05NegYMask11
private noncomputable def m17 : Nat := certificateQuadGeo8R05NegYMask12
private noncomputable def m18 : Nat := certificateQuadGeo8R05NegYMask13
private noncomputable def m19 : Nat := certificateQuadGeo8R05NegYMask14
private noncomputable def m20 : Nat := certificateQuadGeo8R05NegYMask15
private noncomputable def m21 : Nat := certificateQuadGeo8R05NegYMask16
private noncomputable def m22 : Nat := certificateQuadGeo8R05NegYMask17
private noncomputable def m23 : Nat := certificateQuadGeo8R05NegYMask18
private noncomputable def m24 : Nat := certificateQuadGeo8R05NegYMask19
private noncomputable def m25 : Nat := certificateQuadGeo8R05NegYMask20
private noncomputable def m26 : Nat := certificateQuadGeo8R05NegYMask21
private noncomputable def m27 : Nat := certificateQuadGeo8R05NegYMask22
private noncomputable def m28 : Nat := certificateQuadGeo8R05NegYMask23
private noncomputable def m29 : Nat := certificateQuadGeo8R05NegYMask24
private noncomputable def m30 : Nat := certificateQuadGeo8R05NegYMask25
private noncomputable def m31 : Nat := certificateQuadGeo8R05NegYMask26
private noncomputable def m32 : Nat := certificateQuadGeo8R05NegYMask27
private noncomputable def m33 : Nat := certificateQuadGeo8R05NegYMask28
private noncomputable def m34 : Nat := certificateQuadGeo8R05NegYMask29
private noncomputable def m35 : Nat := certificateQuadGeo8R05NegYMask30
private noncomputable def m36 : Nat := certificateQuadGeo8R05NegYMask31
private noncomputable def m36c0 : Nat := certificateQuadGeo8R05NegYMask32
private noncomputable def m36c450 : Nat := certificateQuadGeo8R05NegYMask33
private noncomputable def m37 : Nat := certificateQuadGeo8R05NegYMask34
private noncomputable def m37c0 : Nat := certificateQuadGeo8R05NegYMask35
private noncomputable def m38 : Nat := certificateQuadGeo8R05NegYMask36
private noncomputable def m39 : Nat := certificateQuadGeo8R05NegYMask37
private noncomputable def m40 : Nat := certificateQuadGeo8R05NegYMask38
private noncomputable def m41 : Nat := certificateQuadGeo8R05NegYMask39
private noncomputable def m42 : Nat := certificateQuadGeo8R05NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo8R05NegYMask41
private noncomputable def m44 : Nat := certificateQuadGeo8R05NegYMask42
private noncomputable def m45 : Nat := certificateQuadGeo8R05NegYMask43
private noncomputable def m46 : Nat := certificateQuadGeo8R05NegYMask44
private noncomputable def m47 : Nat := certificateQuadGeo8R05NegYMask45
private noncomputable def m48 : Nat := certificateQuadGeo8R05NegYMask46
private noncomputable def m49 : Nat := certificateQuadGeo8R05NegYMask47
private noncomputable def m50 : Nat := certificateQuadGeo8R05NegYMask48
private noncomputable def m51 : Nat := certificateQuadGeo8R05NegYMask49
private noncomputable def m52 : Nat := certificateQuadGeo8R05NegYMask50
private noncomputable def m52c0 : Nat := certificateQuadGeo8R05NegYMask51
private noncomputable def m53 : Nat := certificateQuadGeo8R05NegYMask52
private noncomputable def m54 : Nat := certificateQuadGeo8R05NegYMask53
private noncomputable def m55 : Nat := certificateQuadGeo8R05NegYMask54
private noncomputable def m56 : Nat := certificateQuadGeo8R05NegYMask55

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9950]
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -2, 1) (1, 0, 1) c1 =
  m1 := by decide +kernel
private theorem sp1 : fastSparse 24 30 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [49211, 266319, 9967, 160685, 48448, 63125, 92, 301757, 301598, 109180, 128479, 34709, 42539,
    49229, 78920, 242100, 68985, 260714, 37632, 94373, 125522, 259, 103114, 107785, 43626, 10402,
    66377, 27189, 26873, 69859, 69883, 78990, 34663, 205385, 79086, 100811, 161227, 42845, 38858,
    298993, 63144, 128560, 107820, 150363, 279861, 129166, 400342, 217487, 222019, 94944, 94991,
    260790, 115447, 368879, 750, 205498, 317037, 157999, 277861, 70137, 157897, 249495, 189216,
    361586, 165982, 291318, 252757, 109337, 327122, 150598, 45998, 187736, 39591, 142084, 235429,
    53760, 79759, 260970, 261034, 80105, 70614, 250122, 150653, 139899, 28205, 44748, 64882,
    36034, 44688, 293973, 361615, 80335, 282342, 235409, 266562, 189301, 46125, 150989, 158407,
    79982, 268155, 80220, 314930, 49666, 95387, 101102, 27523, 104106, 268069, 169534, 28538,
    35028, 129975, 180335, 112310, 49597, 95267, 63212, 45226, 199246, 124603, 286836, 95253,
    1808, 158293, 299057, 205686, 108369, 63319, 28284, 97315, 28084, 109996, 136620, 269905,
    49656, 163760, 29505, 71579, 223199, 159020, 261337, 14846, 261355, 236532, 11149, 3720,
    72810, 2577, 198366, 211797, 319424, 3968, 211834, 239783, 198566, 189166, 13124, 128806,
    292444, 210986, 109713, 107949, 13167, 380994, 292307, 29802, 40762, 256056, 29847, 400628,
    143101, 38371, 67453, 164227, 73132, 282191, 101552, 229427, 379422, 280889, 250048, 373836,
    103604, 46323, 277933, 176031, 161448, 218208, 116284, 299415, 2084, 104884, 198555, 2881,
    2216, 55659, 65304, 67183, 242323, 343395, 107924, 4053, 104927, 54472, 195305, 164148,
    163156, 223264, 351053, 40702, 96514, 40728, 49800, 371562, 376064, 48533, 140270, 109754,
    143125, 167362, 271415, 81580, 54983, 209229, 79960, 208758, 253957, 168883, 272761, 64850,
    52977, 29680, 55668, 243747, 269664, 326895, 163368, 303169, 54564, 261270, 222267, 14265,
    147393, 130229, 55705, 301612, 211898, 123362, 269682, 170212, 195683, 280469, 346742, 179465,
    254947, 140679, 117610, 241240, 137147, 242445, 278123, 273398, 112492, 180979, 5397, 55024,
    176166, 311170, 198751, 14559, 273480, 161004, 286855, 304517, 67311, 315111, 149300, 144299,
    267151, 325190, 55387, 290230, 177445, 153492, 83972, 227828, 294713, 288246, 132666, 29209,
    261479, 153007, 74064, 143697, 153024, 364126, 168679, 271439, 338103, 152208, 82500, 228236,
    95591, 31108, 15011, 179078, 158735, 109815, 294755, 299506, 176104, 95608, 131704, 262344,
    170301, 112741, 130715, 17896, 360491, 153206, 315072, 218288, 302171, 159270, 147734, 348514,
    301912, 3072, 56340, 97914, 131932, 392793, 101458, 137275, 117696, 278207, 322775, 344114,
    294804, 407637, 113263, 5466, 50964, 50978, 211020, 65580, 200489, 158769, 117053, 139502,
    4561, 188517, 17025, 181058, 18023, 4710, 67507, 38428, 29068, 144161, 312988, 132207, 151973,
    98152, 138841, 55289, 341026, 65666, 334596, 294925, 140507, 118139, 56143, 262206, 211158,
    132469, 144461, 117231, 322806, 261844, 132674, 85379, 16145, 85422, 40469, 161037, 5007,
    249753, 98367, 72695, 30530, 74046, 137670, 141082, 112859, 178232, 107571, 206199, 3674,
    16455, 256093, 110098, 44888, 277988, 117676, 40246, 137263, 300129, 186420, 50902, 181454,
    44311, 67491, 126236, 40329, 255338, 144054, 67263, 147491, 125960, 83597, 212561, 206030,
    113281, 212346, 280507, 85742, 250516, 46548, 411333, 132137, 429404, 51057, 131101, 315037,
    137476, 335656, 132182, 304539, 282591, 212399, 167588, 351676, 138821, 261757, 279398,
    171002, 96053, 350385]
private theorem eq2c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -2, -1) (1, 0, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [166433, 229865, 205801, 208959, 250742, 299593, 206825, 73975, 126391, 129364, 223485, 159546,
    158353, 386178, 30546, 287251, 346816, 398491, 177997, 312405, 74671, 224345, 280187, 405340,
    341593, 318083, 296252, 321195, 74791, 219158, 354004, 376449, 332339, 248365, 419670, 227219,
    280958, 411346, 274950, 357197, 391482, 306166, 429413, 368718, 429427, 224640, 154010, 99028,
    331165, 214380, 255361, 258721, 275021, 338475, 401244, 124136, 312019, 323700, 275101,
    429445, 20987, 414232, 41704, 360600, 411421, 7348, 372881, 358424, 321325, 119601, 415824,
    21300, 417532, 231308, 364595, 322115, 325388, 380607, 7554, 7575, 21471, 332519, 387781,
    283507, 428444, 330480, 32952, 417191, 267463, 348421, 380231, 283529, 67943, 283576, 281183,
    183454, 58580, 69531, 291104, 183527, 231526, 224810, 411432, 381399, 275426, 338863, 341821,
    358525, 326050, 187290, 119838, 387399, 421743, 306592, 173063, 424188, 347915, 368776,
    340838, 33138, 33156, 186944, 346400, 119987, 120012, 166128, 250018, 360731, 275754, 411499,
    192392, 245718, 407302, 33317, 324068, 8049, 306784, 22460, 410273, 364327, 408567, 328305,
    155060, 411522, 389652, 375893, 328470, 120475, 283821, 330085, 366138, 89944, 328517, 400512,
    99372, 326104, 76337, 299737, 227451, 347355, 99407, 397142, 401473, 328554, 168021, 314095,
    114489, 411543, 392331, 307049, 173781, 51637, 358612, 245918, 297202, 340511, 369968, 59550,
    389671, 292897, 340731, 184236, 398382, 238395, 284002, 405133, 128357, 173939, 184267,
    425270, 358673, 387324, 49032, 238432, 192844, 155738, 163529, 155787, 429461, 320526, 238493,
    405147, 168088, 372222, 342286, 62690, 347596, 121131, 44496, 90668, 156040, 219492, 207576,
    23621, 23665, 336654, 219521, 9255, 198143, 429484, 421808, 423378, 90865, 264721, 9382,
    345530, 358806, 423398, 203891, 373868, 411602, 121177, 303450, 297485, 91137, 428780, 121260,
    423419, 361872, 121357, 396437, 193142, 427221, 178731, 156368, 219563, 348061, 382397,
    397258, 208419, 395454, 264994, 9549, 77139, 121552, 42029, 248472, 174531, 400760, 388699,
    364043, 174575, 314382, 225618, 9774, 429503, 177000, 307834, 134120, 321584, 421221, 299793,
    420778, 390262, 356478, 156723, 411662, 411677, 45086, 342539, 377456, 219705, 146327, 253428,
    100156, 149684, 397790, 315485, 259926, 188016, 326226, 368097, 403074, 345679, 92248, 292939,
    330122, 219790, 408011, 429508, 345717, 128421, 403098, 424522, 397356, 411716, 329255, 52067,
    243094, 176666, 390675, 345789, 299923, 388826, 357098, 161756, 290709, 298325, 175208,
    314678, 25761, 426569, 371094, 356594, 315557, 382871, 135480, 188111, 100335, 226092, 329382,
    330730, 342982, 371849, 135633, 37410, 141781, 122555, 233280, 319202, 135730, 408361, 399540,
    63000, 26089, 226229, 404822, 122722, 292814, 419557, 205095, 389707, 141912, 382638, 391140,
    411796, 100496, 363804, 234956, 236015, 387108, 239440, 242830, 419280, 26380, 350833, 78601,
    277781, 419308, 185679, 93806, 325620, 205300, 240409, 100597]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9950]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -4, -1) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9950]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -4, -3) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5c0 : List Nat :=
  [114809, 66782, 157751, 69620, 34480, 69635, 69338, 108347, 233542, 38807, 48828, 45733, 208671,
    199380, 10180, 311014, 129136, 69725, 42565, 34556, 38790, 94287, 69754, 108279, 69826,
    140002, 48472, 26745, 79029, 10318, 46032, 161297, 79099, 64473, 109196, 376, 128507, 199415,
    94433, 142064, 247945, 52577, 298966, 37810, 94974, 312146, 94842, 70043, 189114, 10999,
    115604, 235402, 157804, 79060, 10817, 150576, 64556, 94510, 104428, 150797, 112196, 52912,
    27775, 66944, 10579, 112562, 72799, 189535, 27693, 108290, 10326, 48154, 49859, 35869, 70922,
    284663, 217609, 49457, 111558, 37735, 169447, 161294, 269891, 53879, 195358, 70575, 217561,
    311061, 79565, 280763, 101533, 158377, 115861, 30733, 158105, 147438, 27445, 217596, 288010,
    80529, 158001, 11993, 129986, 101070, 210949, 95403, 161530, 199763, 12175, 28435, 70650,
    112023, 280979, 35854, 254343, 124576, 95625, 142178, 229056, 11708, 68512, 28257, 101629,
    176003, 125691, 217643, 903, 252824, 72842, 320479, 71287, 69466, 71956, 28063, 80092, 35884,
    240980, 107954, 300560, 74280, 303697, 293995, 357358, 259701, 71538, 128756, 292301, 322544,
    169899, 81225, 200137, 330281, 408403, 223208, 28849, 206447, 54341, 290868, 235723, 201671,
    43062, 16442, 139097, 125813, 103752, 109829, 29253, 97299, 103507, 11155, 125643, 28375,
    95143, 111901, 104826, 220153, 13822, 72880, 237040, 3997, 97553, 359706, 127561, 293512,
    284706, 321362, 167301, 169756, 217681, 142250, 53020, 348659, 66543, 201708, 73106, 206618,
    286687, 73222, 217823, 40197, 270115, 83102, 281670, 187157, 29968, 31261, 123420, 185989,
    153293, 346763, 126012, 152573, 113329, 262136, 164316, 29044, 30191, 98083, 143524, 65626,
    190441, 50232, 393433, 69079, 262180, 132430, 38476, 41244, 171097, 46659, 17524, 3568, 85826,
    38525, 223460, 159580, 28672, 38983, 208177, 189557, 1233, 97475, 111367, 163984, 13738,
    104678, 2782, 261170, 62233, 82981, 72980, 16427, 116727, 71936, 103681, 272197, 181262,
    50150, 109762, 311136, 287890, 84454, 233861, 218245, 278065, 40825, 226869, 117543, 188449,
    137117, 268633, 217857, 240585, 102070, 42830, 116503, 294776, 116920, 281685, 412962, 268363,
    124736, 3161, 162192, 139456, 126206, 4277, 102170, 17972, 48567, 152477, 73585, 53108, 15282,
    29035, 54634, 105593, 84826, 3251, 130986, 149252, 151802, 159413, 194254, 118124, 200526,
    378152, 320180, 38415, 338163, 137465, 250698, 206058, 401979, 294860, 17214, 252903, 63449,
    209309, 194303, 83767, 197721, 190477, 109893, 153450, 233942, 290037, 212662, 261792, 233957,
    304934, 351022, 55419, 98306, 206798, 201431, 36814, 270830, 143646, 250568, 53185, 82779,
    131419, 383039, 340805, 45610, 208304, 354836, 234283, 362770, 263562, 381940, 74730, 401186,
    377331, 400699, 412077, 227284, 358280, 253175, 75087, 397961, 344947, 331175, 384905, 378330,
    75419, 251744, 51355, 400704, 346635, 410857, 183322, 423511, 296628, 296670, 346372, 398497,
    414265, 21510, 414281, 168994, 234330, 254419, 336185, 390034, 361502, 220256, 417214, 412156,
    363116, 345276, 334016, 89007, 257070, 231644, 165169, 186156, 410243, 214868, 371215, 412174,
    287334, 128137, 428538, 89790, 243017, 247461, 215298, 400556, 425248, 155806, 286450, 289505,
    199329, 51738, 156055, 9246, 203728, 380927, 207607, 336686, 387916, 186299, 393995, 290569,
    293620, 193225, 193234, 373236, 121676, 397668, 91598, 279481, 389336, 400008, 185043, 174778,
    324565, 219730, 77862, 174899, 141508, 42159, 280658, 326836, 370356, 52005, 404711, 289768]
private theorem eq5c0 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -4, -3) (1, 0, 1)
  c5c0 = m5c0 := by decide +kernel
private noncomputable def c5c450 : List Nat :=
  [138274, 400590, 228923, 373296, 375913, 292071, 314671, 350095, 168863, 370442, 100226, 359117,
    363632, 160423, 92944, 383484, 298518, 234892, 330764, 246928, 208456, 93505, 226281, 343118,
    61334, 298708, 61483, 302919, 217364, 422843, 141951, 163029, 298852]
private theorem eq5c450 : m5c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -4, -3) (1, 0, 1)
  c5c450 = m5 := by decide +kernel
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -4, -3) (1, 0, 1) (c5c0
  ++ c5c450) = m5 := (fastChain eq5c0 eq5c450)
private noncomputable def c6 : List Nat := [9950]
private theorem eq6 : m5 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -8, -5) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [37505, 34321, 34390, 107773, 69695, 10170, 78971, 48210, 310423, 293768, 78787, 10041, 157855,
    69785, 26996, 103026, 198490, 157819, 199367, 93999, 10691, 402492, 355272, 199192, 79181,
    52623, 222476, 221357, 139856, 10249, 112110, 291496, 260908, 27956, 348593, 150385, 27429,
    37762, 80255, 80163, 129865, 79150, 26712, 298984, 70794, 103377, 1457, 255584, 103213, 11718,
    31078, 34605, 10877, 39500, 136444, 163799, 150616, 64951, 125676, 11768, 114894, 220754,
    208749, 255896, 95803, 266743, 144324, 206159, 64175, 1372, 150802, 101006, 96104, 70970,
    300287, 1739, 45980, 311570, 368295, 317045, 12108, 54830, 180806, 193563, 67390, 290114,
    35579, 340956, 123328, 272667, 29009, 151541, 250414, 110089, 13407, 217997, 218004, 226898,
    278157, 83335, 126134, 74398, 109571, 56330, 300339, 195873, 55109, 273466, 84990, 220842,
    364401, 261770, 15838, 125004, 14653, 201420, 105799, 250579, 48582, 85520, 412037, 231444,
    89177, 354571, 367945, 192901, 59848, 187359, 385881, 42140, 148401, 24742, 298083, 257905,
    252631]
private theorem eq7 : m5 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -8, -7) (1, 0, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [34321, 78850, 63074, 198418, 248193, 26860, 35175, 27129, 157855, 34770, 10041, 157819, 34567,
    272007, 402492, 355272, 303749, 10691, 199192, 79181, 199367, 93999, 150320, 280777, 195239,
    179928, 303813, 69796, 123085, 94051, 100759, 112110, 291496, 221357, 330946, 333718, 101006,
    267678, 222532, 38954, 663, 10877, 767, 210930, 361413, 129865, 129734, 777, 26712, 150385,
    107184, 54059, 163799, 1672, 103377, 260908, 80163, 258403, 53714, 180310, 255896, 34605,
    39500, 64175, 112277, 70509, 12028, 64951, 255584, 317045, 11718, 11768, 114894, 220754,
    43015, 193563, 344101, 97547, 209106, 2798, 346179, 29009, 208264, 320037, 67483, 31078,
    266781, 226861, 17853, 103778, 152281, 62339, 209726, 85520, 79150, 70685, 128719, 96104,
    196109, 12015, 300287, 161366, 12082, 54830, 163914, 290114, 209077, 95803, 127544, 30943,
    149936, 142991, 272979, 13407, 170239, 151627, 127287, 107398, 85652, 218004, 226898, 55767,
    300339, 340667, 195873, 55109, 310472, 30011, 247211, 84990, 364401, 98101, 312922, 261770,
    15838, 233805, 293533, 137557, 65729, 48582, 85481, 163650, 405095, 312464, 231444, 184045,
    192901, 59848, 42140, 148401, 24742, 257808, 386647, 243415, 135259, 160432, 322178, 373342,
    404761, 252631, 298790, 356678]
private theorem eq8 : m5 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -8, -7) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [78850, 63072, 100629, 248193, 35175, 78787, 26860, 34567, 280299, 78971, 52623, 157819, 10041,
    100759, 34770, 93999, 179928, 79484, 199192, 79181, 280777, 69796, 123085, 777, 291496,
    402492, 303813, 150320, 240707, 112110, 34605, 38958, 272294, 663, 80255, 361413, 186364,
    79150, 150385, 286882, 107188, 288038, 260908, 222532, 129734, 260816, 115462, 53714, 11718,
    220754, 260941, 180310, 310196, 320037, 70685, 112277, 70509, 70514, 187055, 255584, 80146,
    161357, 208749, 180806, 67390, 344101, 71364, 97595, 150071, 13334, 67483, 266781, 226861,
    17853, 137557, 201420, 303080, 54059, 163822, 196109, 300287, 125762, 66997, 54043, 161366,
    368295, 45270, 128644, 378810, 95803, 236592, 314998, 142991, 14305, 161953, 170239, 130645,
    143296, 126134, 126155, 181380, 300339, 310472, 30011, 31383, 170943, 84990, 55218, 144221,
    261770, 56098, 15838, 293533, 14653, 208239, 131520, 338297, 182856, 367613, 20869, 372805,
    313600, 258736, 318219, 267431, 231444, 7787, 252080, 120516, 412247, 59773, 411937, 155830,
    404606, 412381, 385883, 42140, 257905, 135259, 322178, 298790, 175547, 220023]
private theorem eq9 : m5 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -8, -5) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [63072, 114809, 100629, 93980, 111, 69620, 69635, 78787, 69338, 108347, 104077, 233542, 35175,
    280299, 78971, 38790, 42565, 129136, 248193, 157804, 293746, 52623, 34584, 94412, 46036,
    161297, 26745, 114840, 10249, 10428, 48154, 108279, 94433, 94271, 142064, 663, 208676, 291496,
    103184, 35932, 140329, 205634, 64621, 10610, 286882, 39178, 150320, 235402, 66997, 112196,
    80255, 79029, 10326, 240707, 293881, 161530, 281633, 103213, 100929, 52594, 160757, 272294,
    115604, 247677, 70593, 147438, 70370, 129734, 79060, 35869, 158377, 115861, 63697, 368295,
    311061, 217609, 52912, 115462, 280763, 95625, 64909, 28257, 80146, 101070, 210949, 187055,
    169504, 53714, 217643, 161357, 195998, 107184, 95315, 49859, 284663, 49457, 236172, 42803,
    180808, 104670, 129174, 68492, 112277, 254343, 80579, 136444, 1450, 28375, 268108, 68512,
    54043, 64397, 903, 157978, 128644, 322544, 200137, 186364, 310196, 169178, 54341, 30886,
    70685, 80620, 270040, 30733, 28672, 1205, 128756, 103424, 320479, 163984, 223208, 28849,
    206447, 69466, 284706, 288188, 72980, 136560, 320037, 149166, 338014, 55218, 40427, 38476,
    252949, 302657, 160796, 97299, 260947, 103507, 39524, 27943, 71069, 288038, 28435, 1233,
    222769, 252824, 261327, 71538, 292183, 111901, 71257, 293600, 35579, 82158, 243608, 127563,
    168553, 201708, 130073, 73106, 44874, 40197, 109829, 15124, 29968, 181380, 185978, 65487,
    153293, 212740, 152557, 311644, 206058, 393433, 56098, 405277, 304949, 137557, 226688, 201420,
    187832, 40490, 53185, 338183, 303080, 269616, 12015, 147413, 97475, 71196, 81930, 13822,
    189331, 50500, 50515, 82981, 116382, 64182, 115989, 16442, 103683, 294095, 226861, 206618,
    287890, 340973, 83102, 278065, 226869, 268633, 97771, 84585, 319456, 112776, 341123, 126134,
    50728, 116920, 126155, 97894, 131906, 139456, 139115, 170861, 126206, 108421, 18014, 147751,
    212531, 65536, 54652, 105593, 31355, 181687, 15459, 312192, 338269, 200468, 117029, 170943,
    31462, 31477, 159413, 73897, 38415, 304883, 38057, 151918, 131134, 252903, 167247, 294889,
    85061, 36727, 153382, 322630, 102251, 105786, 273574, 171036, 233957, 304934, 212426, 211024,
    3568, 143646, 228314, 281098, 132755, 152107, 403237, 263592, 74730, 400699, 412077, 364210,
    20869, 404294, 372805, 360561, 376464, 75087, 313600, 429520, 416067, 228644, 129561, 429542,
    75419, 358410, 340579, 275180, 114376, 37086, 296672, 21510, 234330, 336187, 7787, 345276,
    115318, 89007, 257025, 347113, 231611, 58771, 231644, 165134, 22160, 377647, 410243, 154968,
    51519, 371215, 287334, 340214, 51577, 173429, 237925, 89790, 198045, 120516, 179031, 23427,
    411937, 155830, 289505, 51738, 163539, 195068, 411959, 203728, 412648, 337260, 176564, 411136,
    291152, 156330, 349751, 193234, 114726, 121676, 397670, 174648, 334786, 185043, 378259, 42159,
    363520, 370352, 350000, 138274, 336941, 298126, 135259, 100226, 363632, 412683, 298406,
    351544, 165784, 383484, 353574, 351498, 100377, 298631, 298708, 284491, 236126, 61483, 220023,
    324944, 429553, 38748, 136141, 241943]
private theorem eq10 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -4, -1) (1, 0, 1) c10
  = m10 := by decide +kernel
private noncomputable def c11 : List Nat := [9950]
private theorem eq11 : m10 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -8, -1) (1, 0, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9950]
private theorem eq12 : m10 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -8, -3) (1, 0, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [78850, 69725, 34605, 140002, 69826, 311014, 161236, 199380, 69853, 199411, 34567, 208671,
    94055, 52577, 100759, 777, 179928, 69796, 79099, 49285, 34770, 27305, 53879, 360, 10817,
    112562, 27320, 94843, 101533, 12076, 150576, 287370, 229295, 48472, 94974, 169447, 66944,
    280777, 53625, 150797, 70575, 115918, 255584, 217596, 208749, 149902, 34695, 10318, 37735,
    402492, 10999, 64556, 104428, 35854, 39515, 158001, 222532, 27445, 64473, 109196, 377866,
    195358, 129986, 95403, 260908, 217561, 123133, 72842, 290868, 125813, 260816, 39490, 54059,
    29253, 35884, 43910, 196109, 125762, 49931, 101629, 260888, 112023, 175867, 67390, 13957,
    235723, 167301, 38036, 150071, 67483, 217823, 218245, 116892, 281670, 123420, 185989, 132039,
    143524, 159497, 144221, 105144, 132430, 164758, 163822, 70946, 11708, 1649, 199763, 12175,
    38983, 176003, 112380, 150932, 111367, 179325, 169899, 330281, 49177, 237040, 261170, 359706,
    43062, 321362, 116727, 71956, 13334, 266781, 103752, 161953, 273319, 97845, 97877, 102170,
    48567, 236850, 53114, 36500, 365428, 31383, 3251, 151802, 164316, 378152, 30191, 137465,
    69079, 153450, 55364, 85370, 206798, 261864, 261884, 270830, 85826, 38525, 250568, 131520,
    340805, 282477, 159580, 45610, 74750, 162454, 377331, 358280, 253175, 318219, 397961, 331175,
    346361, 51355, 258822, 381231, 414265, 254419, 390034, 361502, 177683, 124161, 348102, 299683,
    364111, 381093, 225313, 370074, 155806, 286450, 276412, 9246, 425492, 42035, 265037, 412334,
    91598, 388736, 350095, 168863, 234892, 165960, 422843]
private theorem eq13 : m10 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -8, -3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9950]
private theorem eq14 : m10 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -8, -1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [49209, 114809, 266319, 69620, 160685, 34371, 78787, 63125, 92, 69654, 301598, 78850, 233542,
    34709, 42565, 129136, 35175, 248193, 69826, 69754, 272137, 64513, 26932, 79099, 34605, 38954,
    100759, 27320, 79158, 777, 26745, 34567, 94843, 100811, 46032, 161297, 34663, 69796, 161231,
    42845, 129734, 49285, 308875, 663, 43640, 94944, 272294, 94974, 291496, 34800, 260816, 368879,
    269882, 179928, 79484, 66944, 293813, 280777, 37701, 279261, 10810, 107188, 101533, 11779,
    45270, 186644, 298966, 150320, 280763, 10610, 320049, 150574, 80220, 311061, 260941, 211495,
    409795, 139887, 49457, 903, 268049, 316022, 52912, 290008, 35217, 260888, 112196, 291318,
    217561, 222532, 109337, 11351, 160757, 28237, 63202, 280348, 104428, 70922, 1364, 254343,
    169504, 35869, 189301, 27943, 95625, 97299, 300287, 125762, 210949, 136324, 54059, 49859,
    39515, 103507, 95143, 112310, 1657, 176003, 53963, 158377, 377866, 80620, 71069, 11708, 27523,
    1322, 1233, 70685, 112277, 266582, 28086, 101566, 321872, 101070, 70509, 70575, 28063, 35854,
    80529, 95403, 28694, 28284, 150932, 208177, 346533, 378297, 108394, 128762, 97475, 195655,
    292301, 330281, 163914, 2664, 69466, 319424, 169723, 200218, 229483, 261212, 351053, 142250,
    206555, 101903, 272109, 72136, 109762, 258506, 209229, 158983, 71538, 377558, 111367, 303921,
    322544, 103606, 111408, 71257, 71287, 206447, 13814, 43972, 218208, 30884, 36294, 50485,
    162050, 65304, 267014, 2928, 161935, 64182, 321362, 233650, 13143, 195305, 272630, 236592,
    314998, 217673, 54486, 240971, 16442, 143101, 261270, 243674, 13298, 140270, 381186, 130229,
    266781, 142991, 108991, 280891, 71196, 179325, 376033, 81278, 320636, 28849, 169178, 177252,
    198535, 82981, 104716, 54520, 38036, 150071, 147627, 320037, 286221, 80820, 82457, 223646,
    67483, 44852, 109754, 126084, 96678, 73220, 83102, 143193, 14441, 111909, 142407, 378152,
    351660, 132137, 206050, 220419, 309142, 315037, 291693, 166059, 164662, 235563, 197713,
    312209, 393433, 85151, 187814, 405277, 38476, 273574, 304934, 171058, 351022, 109040, 200598,
    123822, 180036, 226712, 206111, 250742, 201431, 143646, 38517, 40490, 74046, 113548, 201508,
    143715, 364126, 13588, 223208, 201667, 163939, 16427, 291593, 15007, 270115, 140658, 217997,
    96721, 188449, 117579, 268633, 117610, 15124, 262014, 319456, 229911, 212328, 83317, 126181,
    139456, 126206, 4277, 152477, 164621, 241300, 290086, 53114, 29035, 270942, 125960, 125995,
    31383, 3251, 130966, 152530, 304859, 320180, 266800, 364401, 335414, 252903, 295067, 144221,
    83767, 294889, 233668, 161469, 164684, 164706, 319419, 171002, 109941, 273688, 177447, 152882,
    140946, 153488, 98279, 164758, 84024, 137557, 226688, 85370, 206115, 65729, 261864, 36814,
    147558, 3582, 153562, 250568, 53185, 137670, 287251, 383039, 282477, 50375, 5215, 190564,
    262282, 3674, 271435, 247221, 147642, 311136, 168613, 277988, 179092, 107398, 242445, 273077,
    228397, 143296, 316150, 73386, 50776, 96861, 112488, 226677, 223017, 329661, 166293, 17991,
    236850, 363927, 259273, 137295, 65487, 212531, 300649, 212561, 16982, 250396, 113281, 149252,
    188517, 171170, 159413, 55218, 218369, 267103, 28655, 286224, 140898, 206724, 322630, 199928,
    166433, 132652, 62488, 16107, 85826, 228314, 5007, 131385, 144548, 131520, 107571, 112897,
    138881, 377596, 178441, 405340, 51292, 429582, 98938, 401215, 349127, 364501, 332330, 20824,
    278296, 338395, 367613, 87953, 300964, 128053, 368478, 412082, 182979, 390583, 358280, 384568,
    75087]
private theorem eq15c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [416458, 154010, 275021, 318219, 119290, 124136, 183082, 385493, 224790, 385094, 114321, 346361,
    360600, 75419, 253284, 256792, 275136, 172517, 405020, 352797, 172575, 389976, 415824, 51355,
    400704, 191987, 423511, 75626, 114376, 387781, 275284, 58377, 21510, 315893, 330480, 254419,
    7629, 210106, 7700, 21591, 67952, 336170, 336185, 412135, 358508, 336214, 418584, 332659,
    379981, 412156, 224808, 345266, 177683, 88976, 390647, 358525, 267785, 356074, 348102, 374340,
    22105, 403324, 398941, 318408, 386301, 406752, 398966, 165169, 429587, 423747, 347926, 389624,
    259313, 376603, 259673, 89422, 411499, 264250, 328268, 75853, 283705, 183830, 59187, 374046,
    22460, 22586, 328357, 178542, 316788, 120359, 380723, 375877, 399083, 324185, 347302, 198045,
    173594, 89910, 242237, 412183, 245836, 347366, 240097, 353162, 120968, 23427, 155670, 203453,
    342209, 59773, 369227, 413581, 370082, 188992, 285887, 334088, 412258, 161713, 59961, 412285,
    195068, 169058, 60080, 23694, 264631, 367269, 375075, 370205, 23699, 203727, 203728, 9338,
    9413, 269327, 271921, 215886, 358806, 269329, 91048, 186299, 276504, 289610, 349665, 276525,
    411251, 384075, 331231, 425211, 336729, 333146, 60307, 411136, 197172, 91203, 293620, 297545,
    409244, 318795, 121347, 60344, 33721, 99837, 405587, 193244, 216091, 229202, 378528, 403600,
    340608, 160115, 399976, 412334, 335214, 186304, 179873, 24402, 412359, 265085, 121676, 403653,
    397670, 361169, 359478, 257714, 363423, 400831, 361993, 114798, 279481, 165591, 106703,
    412381, 329152, 24742, 276939, 134525, 232714, 269404, 370356, 408009, 429508, 429612, 242661,
    403098, 424522, 397356, 314507, 412434, 379355, 411716, 138274, 134719, 227614, 227622,
    386951, 314537, 345791, 326580, 299937, 374486, 319052, 269822, 314671, 364340, 350376,
    239042, 234780, 363632, 234801, 175237, 384393, 287193, 291212, 308435, 314678, 378699,
    425641, 412487, 165784, 217110, 329382, 330730, 343001, 233236, 141793, 330764, 258283,
    408361, 277599, 409925, 93340, 405314, 208456, 382993, 239327, 337079, 93505, 417405, 298708,
    135955, 150238, 277699, 386060, 61483, 394207, 217356, 210687, 217364, 415635, 429553, 412024,
    37503, 325620, 157589, 353822]
private theorem eq15c450 : m15c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [69645, 100629, 93980, 69338, 108347, 109180, 49229, 242100, 27279, 94055, 107785, 94412,
    129699, 10326, 69859, 94334, 259, 139301, 205389, 298993, 34584, 42539, 303751, 103114,
    100723, 10428, 79029, 10402, 243502, 79060, 34695, 161321, 111558, 39272, 94433, 52743,
    235402, 287352, 115447, 115604, 217609, 169397, 272252, 53625, 287370, 150590, 104406, 103149,
    123133, 27305, 157999, 286882, 44688, 222509, 186663, 70524, 28672, 12076, 150653, 161357,
    281633, 28257, 165982, 70262, 250122, 272024, 196109, 150991, 268089, 49136, 94908, 64658,
    44748, 199246, 129975, 229295, 68492, 1291, 260873, 70946, 101102, 1808, 68512, 293881,
    108369, 293973, 179354, 46125, 12015, 95253, 70597, 66997, 70860, 3722, 170717, 68579, 158481,
    2948, 329630, 380994, 124603, 28375, 70843, 49600, 12028, 70726, 115918, 123228, 49597,
    112380, 357358, 261327, 229427, 344041, 198366, 223199, 237042, 255894, 13088, 14046, 62279,
    343395, 337846, 116374, 243747, 104927, 14151, 103683, 12485, 209577, 35669, 226861, 161953,
    84516, 312988, 62357, 98152, 132426, 262206, 83972, 62466, 18112, 74213, 34882, 288038,
    123199, 147413, 95387, 161530, 124638, 266954, 128644, 111901, 320479, 373836, 71234, 163984,
    54341, 249731, 331617, 315714, 284706, 178784, 288188, 72980, 292444, 54472, 116727, 72012,
    80845, 123637, 277955, 269682, 96667, 228236, 44875, 113128, 186708, 325791, 116892, 241232,
    131764, 152340, 131948, 147751, 339681, 294804, 153293, 360519, 187800, 200489, 335638,
    131134, 132274, 138841, 56098, 181141, 326878, 46632, 55364, 17366, 118139, 56143, 171046,
    304949, 288246, 322247, 261464, 236976, 137625, 69431, 311682, 141008, 338204, 285444, 131516,
    35884, 80589, 49931, 63319, 147438, 104812, 200137, 44133, 220484, 2754, 82019, 35579, 82156,
    189166, 67183, 175822, 115989, 83025, 292307, 55705, 123362, 397532, 109783, 254947, 130633,
    278065, 235008, 105423, 341110, 166847, 130715, 17896, 15172, 194157, 163467, 170015, 240585,
    149189, 273679, 140737, 73480, 185978, 108421, 280818, 101458, 15245, 218307, 322775, 40329,
    273119, 255338, 31290, 67263, 147491, 125943, 105593, 83597, 365508, 132039, 206030, 338269,
    4561, 170943, 168625, 17058, 334863, 250516, 67507, 38057, 132219, 85187, 360528, 65666,
    109893, 267151, 18104, 181599, 211024, 55489, 273617, 370702, 105175, 181620, 73975, 126391,
    153007, 112859, 374757, 346840, 353964, 338297, 403237, 390865, 102586, 263592, 291743,
    162454, 412539, 423007, 219158, 412077, 248365, 419434, 230993, 404332, 368718, 228624,
    313600, 371478, 313698, 306336, 256907, 7554, 58331, 355976, 395976, 214510, 256964, 207355,
    291846, 348372, 89007, 231611, 119838, 186481, 421743, 423019, 306592, 58956, 424188, 328165,
    412551, 410243, 192392, 299683, 99276, 389635, 225100, 22423, 306784, 8096, 410273, 76074,
    361980, 324196, 328470, 120475, 311388, 429617, 120551, 227451, 324315, 318624, 412594,
    337559, 316845, 44496, 90668, 156040, 9255, 410453, 106613, 203891, 290537, 353338, 418308,
    371917, 346172, 395454, 264994, 248472, 265037, 388705, 114726, 339598, 91682, 278710, 385883,
    185061, 342537, 134332, 149684, 42159, 420948, 336941, 176666, 52240, 282039, 401776, 406351,
    412683, 163691, 402392, 342982, 373408, 419557, 26186, 241927, 391140, 165960, 163020, 363804,
    34272, 359543, 220023, 359756, 38748, 163029, 169160]
private theorem eq16 : m15 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -4, -1) (1, 0, 1)
  c16 = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [63072, 111, 34412, 34350, 314911, 280299, 37632, 52623, 140002, 114840, 142053, 10493, 69883,
    26860, 123094, 49264, 68251, 217643, 38790, 107032, 287316, 271361, 129166, 11153, 34617,
    94991, 400342, 272044, 161342, 205634, 27986, 107820, 11486, 64909, 52594, 70181, 217487,
    272095, 45226, 80105, 61788, 45385, 150363, 303813, 157978, 235429, 38858, 42733, 125647,
    270040, 320588, 28191, 63697, 205561, 71579, 211819, 282509, 243608, 13167, 206618, 46868,
    142346, 179405, 144299, 228017, 195998, 142830, 95315, 35028, 240980, 49656, 368295, 2577,
    206333, 104670, 168883, 163376, 189739, 209153, 189331, 55668, 71370, 243650, 40762, 404887,
    218245, 84475, 226869, 97877, 250354, 63436, 143524, 144161, 403215, 229973, 178168, 17433,
    309244, 98367, 72697, 141067, 125522, 158293, 187055, 252824, 250048, 169899, 189293, 176031,
    327254, 116284, 151326, 13124, 164148, 158614, 96514, 312863, 140136, 54564, 322730, 127837,
    40197, 406670, 97771, 279349, 180933, 16740, 109589, 65197, 212550, 339852, 311644, 84968,
    48311, 286855, 15605, 151973, 171036, 294713, 201420, 261844, 85422, 158852, 161037, 270968,
    17639, 194748, 224509, 20869, 404294, 245237, 417105, 228608, 228644, 311364, 411421, 286316,
    197323, 368487, 258822, 411432, 415426, 389309, 53231, 51519, 75766, 403384, 357641, 237925,
    411522, 347355, 179031, 411937, 155830, 163539, 219492, 411959, 349655, 66005, 121177, 337260,
    292876, 9549, 427635, 179902, 174648, 43458, 413961, 354157, 371236, 324643, 319084, 100406,
    233388, 141912, 277743, 148614]
private theorem eq17 : m16 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -8, -1) (1, 0, 1)
  c17 = m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [100640, 34402, 64539, 111813, 69725, 161236, 10041, 43626, 280299, 69853, 161802, 37632,
    199380, 140002, 114840, 66926, 26860, 69883, 311014, 45733, 123085, 49264, 38790, 52623,
    79127, 10493, 52577, 63144, 199411, 287316, 27715, 217643, 208749, 128479, 208671, 115462,
    248809, 37735, 45957, 94991, 235429, 70243, 38858, 150363, 402492, 242118, 150797, 158001,
    108791, 327108, 312146, 217487, 294015, 45226, 261034, 158407, 157978, 330159, 28205, 107820,
    303813, 195358, 28191, 107954, 44064, 129907, 226496, 259701, 14846, 346179, 144299, 55387,
    64473, 64558, 294025, 240980, 35932, 125643, 30733, 1205, 163760, 179071, 27445, 180310, 2577,
    67390, 62233, 55668, 290868, 71364, 242333, 54564, 73106, 179465, 137147, 304517, 143524,
    144161, 233957, 201420, 208239, 98367, 143663, 125522, 70893, 272044, 80348, 43910, 64882,
    43933, 158105, 158285, 95267, 70990, 158293, 38117, 101629, 49656, 161366, 260908, 28435,
    368295, 252824, 250048, 12809, 49177, 176031, 72880, 325739, 261170, 209153, 189331, 55659,
    13124, 109713, 201158, 97610, 96514, 272197, 40762, 147393, 322730, 211898, 286687, 273315,
    31108, 40197, 218245, 109829, 196607, 292519, 362071, 300339, 16740, 18014, 15290, 365428,
    3235, 312192, 200468, 130986, 84990, 164316, 286855, 15605, 4849, 117115, 229973, 331408,
    147861, 97084, 304631, 261884, 270830, 85393, 85422, 161037, 72695, 153024, 346816, 141065,
    159580, 178232, 20568, 20869, 404294, 411854, 397961, 228644, 345008, 258822, 381231, 326050,
    53231, 415731, 8049, 89710, 411522, 347355, 401473, 364111, 411937, 163539, 219492, 411959,
    380927, 121177, 156368, 99870, 347714, 427639, 404606, 174648, 373291, 134120, 279675, 413961,
    279706, 280030, 371236, 289768, 324643, 350095, 135480, 233388, 141912, 298790, 277781]
private theorem eq18 : m16 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -8, -3) (1, 0, 1)
  c18 = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [93956, 100640, 34402, 269858, 69725, 293775, 111813, 161236, 314911, 108723, 10041, 43626,
    161802, 272007, 49264, 140002, 66926, 311014, 37632, 94116, 123085, 26860, 199380, 38790,
    10493, 79127, 34617, 217643, 128479, 199411, 11153, 124433, 107032, 68251, 169488, 38858,
    402492, 217487, 169592, 70247, 37735, 11486, 45385, 11716, 108791, 289945, 68229, 107820,
    330946, 210934, 294015, 160877, 11454, 96343, 64473, 150363, 161495, 45226, 44064, 129915,
    299047, 27445, 185729, 259701, 2577, 14846, 360460, 312146, 303813, 80092, 35028, 294025,
    240980, 291512, 195358, 300560, 151030, 179071, 180310, 252824, 43015, 206333, 13941, 282509,
    127544, 55668, 290868, 272197, 312863, 116770, 13345, 4186, 144299, 299576, 186047, 17478,
    97050, 143663, 62028, 70893, 80348, 42733, 108756, 299057, 43910, 125647, 229056, 158285,
    95267, 70990, 158293, 38117, 198633, 101629, 111864, 250048, 189293, 95582, 261168, 255703,
    209153, 340641, 199917, 55659, 359704, 71364, 40088, 201158, 304274, 140136, 169763, 40762,
    54564, 355374, 147393, 322730, 123693, 73106, 286687, 105386, 152281, 406670, 159223, 31194,
    123717, 196607, 137147, 292519, 362071, 300339, 262376, 16740, 15290, 365428, 267069, 130986,
    62340, 15605, 143524, 4849, 144161, 65624, 403201, 153450, 65255, 331408, 304631, 208239,
    85393, 170575, 85422, 84118, 153024, 261492, 159580, 332280, 167675, 397961, 183152, 269176,
    197323, 114395, 326050, 58942, 377646, 75766, 415731, 75933, 194868, 184045, 8832, 405147,
    219492, 411958, 9246, 174242, 156134, 246332, 99870, 427639, 24367, 99959, 134120, 257735,
    317438, 51896, 371236, 324643, 134730, 238786, 350095, 135480, 93604, 141912, 379395, 148614,
    149886, 373465]
private theorem eq19 : m16 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -8, -3) (1, 0, 1)
  c19 = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [78771, 100640, 34402, 26700, 64539, 269858, 314911, 10041, 266347, 108723, 280297, 66926,
    114840, 123085, 49264, 10493, 26860, 123094, 79127, 94116, 94472, 124433, 107032, 142053,
    199411, 94983, 128479, 68251, 45957, 70243, 34617, 70181, 11486, 169592, 208704, 104472,
    11716, 189497, 108791, 235429, 11454, 10876, 291512, 45385, 330159, 68229, 37735, 248573,
    286020, 299047, 157978, 27986, 160877, 96343, 228017, 312146, 161495, 294015, 44600, 125647,
    28191, 63697, 108772, 180310, 71579, 71760, 95582, 360460, 346179, 291356, 196408, 94159,
    303813, 70576, 70893, 240980, 61788, 161342, 368295, 27584, 252824, 206333, 255377, 208886,
    13078, 127544, 55668, 322573, 242303, 12501, 404887, 301618, 406670, 4186, 379431, 403201,
    179397, 299576, 97050, 201420, 143663, 195998, 12207, 42733, 35028, 108756, 161408, 80225,
    43933, 11833, 12809, 189293, 179331, 112656, 185851, 223588, 359704, 351859, 209525, 235738,
    272197, 312863, 140136, 116770, 130190, 12570, 123693, 151597, 131609, 105386, 159223, 97771,
    83210, 212278, 180933, 362071, 16740, 102151, 73541, 15290, 212550, 130986, 4621, 31462, 4701,
    240720, 62340, 15605, 4849, 288120, 229973, 102294, 36797, 31734, 303299, 304631, 278232,
    132701, 51178, 85393, 170575, 84118, 270968, 228074, 261492, 51276, 332280, 194748, 286288,
    20869, 341780, 228650, 183152, 311364, 114395, 415426, 58942, 53231, 75766, 194868, 423574,
    235103, 328554, 411937, 270529, 307214, 219494, 411959, 215820, 91259, 102886, 408193, 354157,
    371236, 324643, 146511, 238786, 319084, 100406, 277617, 233388, 247000, 330304, 302912,
    149886, 373465]
private theorem eq20 : m16 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -8, -1) (1, 0, 1)
  c20 = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [100640, 63074, 157751, 69635, 9967, 69338, 108347, 69725, 48828, 269858, 66926, 49229, 195239,
    242100, 43626, 26860, 94055, 10041, 125522, 128479, 311014, 161236, 10180, 38790, 79150,
    37632, 199192, 107785, 52577, 94287, 208671, 38858, 94330, 10326, 69883, 69859, 70012, 79127,
    272007, 79029, 112110, 235402, 140002, 123085, 34584, 79060, 376, 199380, 270726, 37735,
    199367, 39272, 115447, 217643, 150385, 157999, 330946, 123133, 79181, 402492, 94716, 53879,
    42539, 70043, 186663, 161294, 210930, 70247, 28205, 111558, 11155, 46125, 70514, 217609,
    248813, 64473, 107820, 767, 268230, 12076, 179071, 150576, 11718, 108290, 199415, 64558,
    158001, 70262, 250122, 94433, 79391, 303813, 217487, 44748, 196109, 108369, 27445, 108791,
    243747, 312146, 80092, 150797, 1291, 129986, 28672, 180335, 68512, 150991, 95267, 72799,
    70990, 229295, 97595, 109713, 380994, 235544, 14265, 211898, 240980, 199246, 195358, 101072,
    147413, 1808, 158407, 151030, 129907, 64951, 260908, 293973, 180310, 29505, 259701, 261323,
    2577, 67390, 223199, 14846, 255896, 282509, 43062, 329616, 103683, 147393, 143125, 226861,
    164225, 82779, 43910, 30733, 12015, 300560, 161530, 158293, 74284, 49656, 165982, 220754,
    357358, 252824, 158960, 43015, 179354, 177336, 97547, 54341, 255703, 14046, 55668, 290868,
    71364, 292444, 346179, 116727, 223264, 272197, 348659, 277955, 73116, 13407, 286687, 228236,
    217823, 343335, 44875, 152281, 127287, 241240, 137147, 126012, 200481, 168625, 164316, 250698,
    143524, 131134, 312988, 98101, 65624, 144299, 132430, 262206, 291617, 110325, 397863, 97084,
    208959, 271677, 109961, 85422, 69431, 143663, 56232, 62028, 178232, 45610, 294025, 299057,
    125643, 28375, 158285, 28257, 284663, 38117, 101629, 95549, 161366, 147438, 28435, 54830,
    250048, 344101, 261337, 220153, 104678, 261170, 209153, 95803, 127544, 284706, 44207, 30943,
    261231, 167301, 54472, 40742, 40762, 54564, 355374, 217681, 50150, 322730, 55705, 271415,
    82500, 40197, 84454, 254947, 218245, 170239, 109829, 31198, 262344, 196607, 292519, 152340,
    240585, 149189, 97845, 315074, 273679, 226645, 143334, 362071, 185978, 97914, 300339, 3109,
    300129, 340667, 16740, 196206, 17972, 280816, 101458, 304495, 250455, 241348, 16812, 322775,
    310472, 15290, 187800, 105593, 3235, 211020, 206028, 267069, 151802, 250516, 149264, 40360,
    28624, 67507, 401979, 15605, 144161, 63449, 132318, 98152, 85118, 261757, 138841, 312922,
    261770, 109924, 153450, 212624, 233957, 293533, 47134, 226531, 190550, 331408, 206784, 30371,
    322806, 132666, 208239, 270830, 236993, 85393, 370702, 18112, 105193, 72695, 153007, 153024,
    346830, 340805, 261492, 159580, 330398, 112859, 74585, 66627, 278261, 405095, 346840, 20550,
    381940, 412077, 411854, 372804, 370845, 258736, 418385, 397961, 346098, 306340, 251813,
    346635, 7554, 332519, 414265, 355976, 231444, 326050, 119838, 410243, 415731, 8049, 8096,
    194868, 120475, 243017, 184045, 401473, 286450, 405147, 234412, 59848, 281478, 219492, 411958,
    9246, 24090, 121485, 248472, 24367, 404606, 174648, 373291, 307834, 91584, 134120, 51821,
    24623, 377456, 317438, 279706, 280030, 188016, 42159, 51964, 324643, 219862, 388826, 400590,
    357098, 350095, 359647, 168863, 92944, 135480, 298519, 204944, 370600, 226229, 429647, 141912,
    391140, 298790, 379395, 149886, 243462]
private theorem eq21 : m15 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -4, -3) (1, 0, 1)
  c21 = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [100629, 48448, 45733, 38807, 115363, 280299, 48472, 103114, 94373, 34695, 259, 222023, 149902,
    63144, 298993, 10402, 150363, 294015, 217596, 280979, 42755, 27305, 94991, 129975, 169592,
    140333, 281633, 12175, 11454, 28538, 260873, 288038, 107954, 70860, 3720, 112023, 128644,
    72880, 237040, 242323, 235723, 261300, 161953, 346742, 281670, 147751, 209726, 85520, 29253,
    45226, 261034, 49600, 95253, 66997, 199763, 1205, 49597, 163760, 150653, 71579, 49177, 176023,
    35579, 378810, 13124, 14151, 96514, 201708, 123362, 338014, 206618, 31108, 223344, 262376,
    392843, 117696, 278207, 185989, 153293, 312192, 170943, 17025, 30191, 137465, 286855, 36705,
    288246, 161037, 261481, 98367, 126391, 312405, 338297, 20568, 377331, 20869, 228624, 179153,
    267431, 88523, 256907, 346984, 124161, 424188, 299683, 324315, 41966, 24119, 388705, 279675,
    42140, 149684, 404670, 289768, 52067, 257905, 100226, 404761, 342982, 146867, 175547, 220023]
private theorem eq22 : m21 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -8, -5) (1, 0, 1)
  c22 = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [34321, 111287, 66782, 115363, 38807, 48472, 103114, 115618, 193321, 94373, 259, 63144, 303749,
    150363, 169447, 104507, 235429, 223629, 78953, 221357, 294015, 101006, 1672, 104106, 80163,
    94260, 42755, 44628, 94991, 333718, 12175, 103377, 303697, 49597, 317045, 107858, 280979,
    136991, 93999, 285988, 10877, 277861, 266850, 101546, 128719, 28538, 158112, 79960, 267678,
    198633, 3720, 163760, 112023, 125676, 217596, 185729, 293995, 260970, 237040, 208264, 36343,
    31078, 117696, 152840, 209726, 85520, 27129, 29253, 261034, 107954, 40553, 189557, 261134,
    72842, 72880, 209077, 13124, 326895, 14151, 96514, 73132, 346742, 17853, 300434, 223344,
    218004, 278207, 185989, 17025, 338163, 30191, 286855, 36705, 233805, 290037, 261481, 126391,
    163650, 179153, 325388, 346984, 124161, 173275, 215298, 51738, 336851, 42140, 149684, 174909,
    289768, 52067, 243415, 100226, 404761, 210598, 226281, 61334, 302919, 298853, 353828]
private theorem eq23 : m21 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -8, -7) (1, 0, 1)
  c23 = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [34321, 111287, 37505, 66782, 93956, 293775, 115363, 48472, 115618, 193321, 150268, 10493, 388,
    63145, 169488, 259, 10402, 198457, 293827, 35918, 78953, 27305, 103172, 293936, 294015, 80163,
    303749, 94260, 42755, 44628, 100861, 333718, 108756, 100992, 103377, 302319, 11454, 280979,
    223629, 34695, 233640, 260873, 107954, 158112, 95253, 12028, 267678, 70860, 198633, 3722,
    112023, 317045, 96343, 13941, 71433, 17808, 36343, 85520, 27129, 93999, 285988, 128719, 49641,
    1672, 12175, 40553, 189557, 163760, 129461, 103215, 53820, 261134, 28873, 209077, 378810,
    326895, 208264, 116770, 13345, 123693, 161953, 125892, 140737, 185989, 132039, 132219, 233801,
    123848, 97050, 84118, 209726, 140566, 163650, 187242, 179153, 114395, 154862, 203285, 173275,
    192432, 24119, 388705, 42140, 174909, 321916, 122083, 226281, 302919, 298853]
private theorem eq24 : m21 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -8, -7) (1, 0, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [100629, 66782, 93956, 293775, 27279, 34695, 139301, 10493, 103114, 285988, 169488, 107032,
    68229, 388, 35918, 10402, 298993, 68251, 293827, 94260, 294015, 70860, 96343, 303751, 27305,
    44628, 150363, 108756, 169592, 281633, 11454, 223629, 161495, 233640, 129975, 260873, 158112,
    12028, 123228, 267678, 198633, 103377, 3722, 103149, 161357, 261141, 128644, 169606, 325037,
    13941, 175822, 151473, 208264, 110068, 17808, 261300, 346742, 4186, 132219, 97050, 209726,
    49600, 95253, 49597, 129461, 185729, 259235, 272024, 158308, 45462, 28873, 378810, 40086,
    14151, 116770, 404885, 13345, 123693, 161953, 151627, 166847, 131764, 140737, 278207, 132039,
    170943, 403201, 256104, 97088, 84118, 126391, 163650, 167675, 286714, 248365, 419434, 341780,
    114395, 58942, 328165, 192432, 299683, 324315, 174242, 388705, 257731, 134332, 249349, 321916,
    258198, 342982, 356678, 220023, 359756, 298853]
private theorem eq25 : m21 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -8, -5) (1, 0, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [37505, 63074, 100640, 93956, 66782, 69645, 9967, 100629, 108347, 66926, 269858, 69725, 242100,
    27279, 280297, 94051, 293775, 43626, 10041, 311014, 10180, 150268, 123085, 94340, 161802,
    128479, 107785, 10326, 26860, 94330, 205389, 10402, 42539, 44628, 69859, 125522, 79127,
    272007, 79051, 115604, 10493, 199411, 293827, 169488, 217643, 37632, 199367, 45784, 388,
    39272, 644, 402492, 64473, 150385, 37735, 210934, 303749, 186663, 35918, 287370, 94675,
    217611, 289945, 79181, 27305, 79060, 217487, 196109, 70850, 12076, 179071, 150576, 11716,
    68229, 293936, 12015, 259572, 199554, 123133, 94260, 34695, 303813, 157999, 158112, 103377,
    103215, 208712, 108791, 112060, 302319, 53820, 46125, 70524, 123199, 12028, 169592, 108369,
    198633, 70262, 27445, 11454, 96343, 100861, 268230, 108756, 291512, 101072, 72799, 150433,
    211761, 116374, 312146, 161495, 294015, 12207, 39123, 299057, 240980, 199246, 233640, 260873,
    12323, 49641, 95253, 44064, 70593, 70990, 281633, 123228, 104621, 266487, 129461, 150653,
    220764, 259701, 116186, 13941, 54390, 50055, 280937, 255724, 67016, 380994, 272197, 132430,
    201405, 123182, 125706, 70843, 66985, 158293, 267678, 5301, 3722, 129915, 64951, 260908,
    357358, 54830, 158308, 261141, 104826, 45462, 277933, 67382, 169606, 344101, 177336, 54341,
    209149, 169260, 95803, 180018, 127544, 55668, 290868, 322573, 223629, 243782, 110068, 242303,
    17808, 116770, 13345, 161953, 286687, 228236, 152281, 105625, 131134, 132219, 381377, 291617,
    304614, 17478, 97050, 206784, 208239, 267185, 85453, 209726, 311682, 140566, 302584, 62028,
    125643, 261051, 195358, 11833, 38117, 101629, 185756, 43015, 250048, 28873, 261168, 255703,
    378810, 2927, 359704, 72980, 292444, 167301, 54472, 116727, 304274, 97604, 40742, 208264,
    168553, 404885, 147393, 73081, 55705, 123693, 262312, 143760, 131618, 217823, 44875, 84454,
    113128, 151627, 84516, 262345, 378854, 196607, 116894, 241240, 123389, 131764, 152340, 288295,
    73480, 3109, 340667, 4186, 171156, 84713, 65464, 16740, 280816, 304495, 16812, 15290, 212551,
    365428, 4370, 187802, 16953, 15380, 304819, 365508, 73796, 132039, 15460, 267069, 130986,
    167172, 17030, 17058, 98070, 62340, 40360, 28624, 144134, 401979, 15605, 4849, 65624, 132182,
    220187, 98152, 56098, 109924, 153450, 227976, 123848, 136910, 331408, 97084, 226964, 97088,
    109961, 322247, 137572, 158834, 31859, 85393, 84116, 69431, 105193, 261481, 194321, 143663,
    153007, 131456, 153024, 206183, 163650, 147590, 350912, 224387, 361322, 355781, 355802,
    195934, 248365, 419434, 372804, 341780, 397961, 194773, 187242, 88475, 21279, 114395, 414265,
    355976, 283580, 224860, 360658, 119838, 186481, 428405, 58942, 410243, 173275, 192432, 8096,
    227451, 184045, 155770, 155837, 405141, 333045, 395013, 246262, 246332, 320530, 371917,
    343663, 234553, 427639, 412338, 388705, 24367, 307832, 249310, 377456, 317438, 168176, 51896,
    51964, 321916, 324643, 134730, 122555, 210610, 429647, 93604, 408245, 324913, 298790, 356678,
    379395, 236015, 249471, 383440, 314816, 43530, 298853, 399608]
private theorem eq26 : m15 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -4, -3) (1, 0, 1)
  c26 = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [53386, 34402, 69338, 78879, 49266, 94433, 38790, 52577, 157779, 199380, 208671, 11155, 107032,
    38858, 68251, 49229, 298993, 140002, 150797, 266347, 107820, 34617, 12220, 95267, 160877,
    303068, 252824, 14846, 43064, 103683, 14265, 44748, 1291, 161530, 115918, 1672, 2577, 14046,
    103359, 143524, 338204, 1595, 147413, 49931, 250122, 94908, 128644, 189293, 220153, 360460,
    284706, 140136, 54564, 226861, 131609, 254947, 72328, 15071, 166847, 137147, 292519, 97945,
    392793, 153254, 150103, 144161, 312988, 144177, 211024, 158852, 18112, 126391, 159580, 346840,
    381940, 286718, 412077, 88653, 231444, 173087, 347915, 328165, 203285, 75933, 289490, 232335,
    60441, 359756]
private theorem eq27 : m26 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -8, -5) (1, 0, 1)
  c27 = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [111287, 157751, 69338, 48828, 193321, 195239, 94307, 160733, 38790, 52577, 34556, 10173,
    115363, 208671, 107830, 79029, 27151, 199380, 63145, 317045, 38858, 94433, 140002, 198457,
    285988, 107820, 64558, 333718, 100992, 101544, 11155, 95267, 80163, 43064, 103681, 14265,
    93999, 376, 150797, 158001, 163799, 53879, 180335, 64390, 248813, 14046, 103359, 326895,
    36343, 27129, 199192, 103172, 28494, 1291, 30733, 68512, 39144, 95515, 12175, 189557, 250122,
    2577, 220153, 284706, 243747, 71433, 322730, 36384, 254947, 292519, 226645, 125892, 392793,
    322775, 185989, 15412, 126012, 3235, 211020, 144161, 144177, 233957, 110325, 218464, 18112,
    82779, 338204, 346830, 159580, 179153, 7554, 231444, 203285, 286450, 24090, 121485, 248472,
    51821, 24623, 279706, 42159, 392540, 391140]
private theorem eq28 : m26 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -8, -7) (1, 0, 1)
  c28 = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [111287, 26616, 53386, 34390, 52577, 193321, 78879, 94307, 160733, 10173, 38790, 157779, 208671,
    11155, 199380, 63145, 68251, 314909, 140002, 317045, 300223, 34556, 49258, 107820, 100992,
    101544, 12149, 95267, 160877, 11807, 43064, 93999, 107830, 376, 34617, 150797, 71507, 158001,
    136942, 163799, 53879, 28365, 248813, 217940, 103683, 27129, 199192, 10478, 103172, 28494,
    150802, 1595, 39144, 280393, 95515, 12175, 94908, 2577, 189293, 81294, 360460, 140136, 292519,
    226645, 125892, 97945, 185989, 309111, 143493, 144161, 144177, 370732, 212624, 262215, 158852,
    346830, 159580, 231444, 254199, 428208, 328165, 286450, 289490, 234502, 60441, 24090, 146868,
    353639, 373478]
private theorem eq29 : m26 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -8, -7) (1, 0, 1)
  c29 = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26616, 53386, 34402, 34390, 26700, 78879, 160733, 157779, 125518, 199380, 10478, 70171, 94307,
    107032, 68251, 195794, 317045, 314909, 49266, 198490, 198459, 165982, 222511, 300223, 63145,
    34617, 12149, 163799, 95265, 266671, 160877, 11807, 303068, 217940, 201134, 11486, 53879,
    28365, 68512, 115918, 39144, 103359, 131109, 28494, 71507, 1595, 123201, 49931, 280393, 95515,
    205674, 94908, 189293, 360460, 140136, 131609, 159204, 97945, 185989, 4561, 143493, 83701,
    144177, 303299, 158852, 18112, 274892, 254199, 306592, 328165, 75766, 299667, 203285, 328470,
    379215, 289490, 234502, 60441, 146868, 353639, 373465, 373478]
private theorem eq30 : m26 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -8, -5) (1, 0, 1)
  c30 = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [53386, 100640, 93956, 66782, 69645, 34390, 26700, 100629, 34402, 66926, 280297, 242100, 78879,
    314911, 69725, 269858, 108723, 311014, 128479, 94116, 100723, 94055, 10041, 161802, 103114,
    157779, 94340, 10326, 107785, 205389, 129699, 125518, 123085, 266347, 94330, 139301, 123094,
    45784, 42539, 79127, 199411, 68251, 34695, 27279, 195794, 124433, 279858, 287370, 94675,
    205674, 37735, 70860, 11716, 108791, 303068, 107032, 68229, 161321, 70171, 186663, 165982,
    179071, 42594, 34617, 299047, 70262, 250122, 208704, 150653, 11454, 53820, 27305, 11486,
    44748, 199246, 291512, 68512, 185729, 289945, 161357, 27584, 94159, 10402, 10876, 70576,
    240980, 125647, 95253, 169592, 101621, 180310, 79396, 312146, 303813, 68464, 161495, 39123,
    1291, 12323, 70524, 45385, 49931, 281633, 160877, 229295, 409994, 96343, 116374, 243780,
    10493, 1359, 294015, 12220, 70843, 123199, 12015, 11833, 115918, 123228, 198633, 129915,
    94908, 250254, 237042, 13941, 54390, 255703, 127544, 292444, 272197, 132426, 304631, 338206,
    12207, 35028, 1595, 46125, 261051, 49600, 147413, 80225, 12028, 280393, 267678, 111868,
    104812, 259701, 189293, 243724, 54341, 208886, 95582, 282509, 55668, 175822, 255724, 67016,
    322573, 312863, 242303, 116770, 242308, 113128, 186708, 406670, 15071, 374438, 187800, 105625,
    62340, 401978, 131109, 4849, 30226, 200574, 132219, 132274, 220187, 242454, 299576, 326878,
    55364, 227976, 83972, 62466, 97050, 158834, 248030, 228066, 261492, 49883, 80589, 158105,
    266652, 3722, 29546, 299382, 179331, 255619, 67106, 249739, 261168, 360460, 340641, 199917,
    186924, 103359, 72980, 209525, 82351, 140136, 169763, 40742, 110068, 217681, 17808, 261300,
    123693, 131609, 262312, 44875, 254947, 72328, 84516, 14421, 137135, 166847, 131764, 15172,
    194157, 97945, 4186, 171156, 304797, 15290, 212550, 255338, 105597, 16953, 365508, 132039,
    15460, 130986, 4561, 144103, 236899, 15605, 403201, 50250, 105765, 56098, 85187, 18104, 65251,
    331408, 252943, 303299, 322247, 278232, 137574, 241081, 85393, 158852, 18112, 84118, 69431,
    105200, 143663, 126391, 302584, 357494, 332280, 346840, 390865, 412925, 195934, 248365,
    419434, 352601, 228624, 313600, 341780, 58115, 420710, 269176, 165038, 271816, 364671, 418104,
    327977, 179719, 426136, 224860, 360658, 369887, 360692, 306592, 328165, 126729, 75766, 299683,
    120376, 324196, 328470, 235095, 379215, 155770, 270529, 289490, 184349, 219494, 9246, 174242,
    9402, 215863, 328894, 384056, 246260, 246332, 91259, 346172, 225572, 388705, 24365, 68140,
    408193, 232672, 317438, 52240, 425624, 301504, 329339, 210610, 330304, 302912, 359756, 396671,
    149886, 314816, 373465, 169160]
private theorem eq31 : m15 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -4, -1) (1, 0, 1)
  c31 = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [78771, 93980, 94307, 49264, 108347, 10428, 243502, 94433, 169397, 79060, 114840, 45176, 94472,
    242125, 286020, 268089, 79575, 69859, 63697, 49136, 39272, 157999, 235402, 71507, 129975,
    123253, 108369, 132701, 311682, 27116, 142053, 287352, 100861, 206333, 71760, 325037, 322344,
    284706, 226861, 83701, 304949, 211158, 74213, 196408, 28375, 1808, 63319, 293973, 104820,
    209149, 223588, 108942, 359704, 67183, 143157, 36476, 379431, 365428, 83599, 243926, 31462,
    55892, 38057, 98152, 40409, 136910, 194748, 162454, 412539, 338453, 355976, 410243, 413551,
    275782, 76074, 114726, 310083, 232659, 134332, 319086, 298511, 308633, 146868, 26186, 247000,
    100496]
private theorem eq32 : m31 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -8, -1) (1, 0, 1)
  c32 = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [10180, 43626, 69338, 49264, 108347, 63074, 37632, 150268, 94433, 49229, 169397, 79060, 293936,
    272007, 217487, 11153, 169534, 402492, 210934, 129975, 222509, 268089, 199367, 298993, 94260,
    235402, 195358, 70990, 198327, 49136, 27116, 287352, 94716, 44064, 108369, 27445, 138841,
    39272, 69859, 64658, 66985, 293973, 252824, 43015, 211761, 14046, 284706, 54472, 209726,
    311682, 62028, 299057, 28375, 101072, 49641, 158293, 357358, 45462, 250048, 206333, 71760,
    209149, 359704, 290868, 223629, 140190, 73106, 226861, 286687, 365428, 40360, 28624, 38057,
    65624, 83746, 98152, 109924, 153450, 381377, 136910, 211024, 109961, 105193, 163650, 412539,
    194773, 21279, 355976, 119838, 186481, 410243, 8096, 227451, 184045, 405147, 411958, 264818,
    290537, 382311, 99870, 427639, 51896, 416176, 258209, 135480, 402392, 122555, 241927, 356678,
    100496, 379395, 148614]
private theorem eq33 : m31 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -8, -3) (1, 0, 1)
  c33 = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [48129, 26616, 37505, 94307, 43626, 93980, 160733, 108347, 63074, 108738, 49266, 150268, 217643,
    27065, 272007, 293936, 222511, 317045, 198327, 11807, 199367, 94260, 79051, 10478, 402492,
    208137, 63697, 266671, 78998, 69859, 261037, 70990, 150433, 27445, 100674, 100861, 12149,
    44064, 66985, 39144, 211761, 217940, 209149, 303138, 201134, 159204, 209726, 27116, 71507,
    101072, 123201, 95265, 95515, 357358, 43015, 45462, 206333, 67382, 71760, 2799, 359704,
    290868, 223629, 286687, 46868, 365428, 4370, 15380, 243926, 55892, 273496, 178168, 109924,
    153450, 381377, 136910, 186446, 109961, 3599, 131456, 85547, 62028, 163650, 405095, 274892,
    361322, 326384, 355976, 283576, 410243, 299667, 173275, 184045, 155837, 264818, 290537,
    382311, 99870, 228787, 402392, 122555, 146868, 356678, 379395, 377256, 373478]
private theorem eq34 : m31 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -8, -3) (1, 0, 1)
  c34 = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [267832, 48129, 26616, 100622, 78771, 43582, 93980, 10478, 111810, 94307, 48467, 63074, 79060,
    10428, 69931, 94433, 242125, 27065, 100674, 402492, 266671, 79575, 78998, 94472, 287350,
    100861, 71507, 123201, 63697, 66985, 150433, 43015, 201134, 273496, 27116, 94863, 261037,
    95265, 39144, 71079, 293973, 104820, 45462, 217940, 71760, 325037, 2799, 322344, 359704,
    284706, 127449, 365428, 243926, 55892, 83701, 374453, 56127, 40409, 278212, 304949, 136910,
    317739, 102586, 412539, 75094, 173416, 155837, 382311, 319086]
private theorem eq35 : m31 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -8, -1) (1, 0, 1)
  c35 = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [69645, 100622, 78771, 34412, 69654, 93980, 94422, 310116, 94307, 260666, 196408, 266347, 27279,
    314911, 114840, 69988, 267998, 300223, 94055, 100723, 94412, 94373, 42845, 53450, 161321,
    272234, 94433, 27189, 94472, 103114, 94159, 123094, 94334, 49264, 128560, 777, 139301, 34617,
    129699, 125499, 69754, 94279, 108723, 79060, 26873, 247945, 142053, 277821, 27305, 38935,
    53645, 249561, 314912, 69354, 663, 303813, 115432, 142105, 285669, 70181, 303119, 136326,
    1762, 303785, 136261, 27627, 199506, 11486, 303052, 346672, 228017, 150308, 10541, 54059,
    68354, 186644, 79448, 66944, 248573, 293813, 34996, 70726, 198439, 250122, 42671, 11351,
    54011, 163062, 150506, 269926, 44600, 42733, 35028, 270040, 147413, 161817, 27729, 176941,
    103149, 365066, 163085, 284635, 80589, 70946, 61788, 115918, 35286, 94742, 247966, 185729,
    35884, 39519, 28191, 176003, 3720, 369104, 293973, 49393, 189497, 94874, 107255, 27584,
    158395, 150828, 39144, 253611, 11293, 107892, 189535, 160877, 46049, 111839, 94908, 30698,
    161408, 123199, 49600, 11498, 123228, 63726, 66467, 139036, 64879, 163837, 70524, 115720,
    412977, 196424, 11388, 240980, 35939, 125647, 48922, 377866, 320578, 45385, 49931, 128750,
    150932, 287241, 70843, 161342, 163760, 268132, 64397, 123253, 63697, 28721, 147438, 112380,
    11708, 199747, 1808, 136610, 61743, 193522, 71579, 195655, 206333, 322573, 1322, 130281,
    170637, 105293, 62112, 198648, 193986, 201581, 170713, 81125, 111367, 13704, 101161, 29597,
    67369, 211819, 249739, 185851, 167028, 96392, 163376, 38031, 284706, 196067, 101832, 83025,
    220804, 169763, 294095, 35669, 55707, 2309, 170644, 303960, 312876, 272697, 200054, 292461,
    197464, 101696, 206262, 379818, 3872, 104812, 259391, 292181, 28790, 261335, 158332, 220484,
    151326, 279331, 312191, 299415, 2825, 96424, 54871, 236532, 2104, 223588, 209505, 67183,
    116396, 50544, 82351, 39614, 40099, 303169, 12501, 130506, 229375, 130073, 266781, 130516,
    287381, 127833, 195406, 195683, 96667, 127852, 16474, 256093, 107398, 190083, 212278, 123734,
    15172, 270167, 279915, 170075, 84651, 140405, 140737, 50835, 300498, 193757, 379431, 137295,
    110175, 194207, 218034, 250371, 291671, 14495, 4661, 31462, 301966, 248644, 164332, 152663,
    212370, 152767, 49014, 4901, 194329, 116576, 141008, 305021, 228074, 140588, 123505, 104106,
    124548, 81061, 101723, 269644, 379418, 200946, 71234, 255629, 320636, 125806, 300577, 201007,
    325201, 189739, 237042, 169666, 158543, 299440, 359979, 381627, 236579, 235296, 43075, 109559,
    312863, 147627, 140136, 168553, 46108, 140270, 101905, 125836, 137054, 397522, 72245, 73220,
    181318, 284754, 110098, 290822, 406670, 14441, 131764, 117642, 228277, 113149, 181670, 229935,
    83375, 126155, 50776, 185978, 412962, 3096, 84691, 372248, 117692, 166045, 378436, 105011,
    278010, 313080, 270212, 239715, 381017, 313098, 132039, 16982, 73838, 280487, 4621, 105677,
    229596, 15506, 63402, 118103, 273469, 4701, 240720, 73897, 131009, 108064, 5576, 304859,
    346549, 196634, 51057, 335656, 288120, 235563, 62357, 153370, 15681, 179405, 143599, 85187,
    281629, 40409, 96035, 199928, 262206, 327313, 65699, 303299, 326383, 341050, 317716, 261464,
    132701, 158834, 3568, 181609, 55489, 105175, 18112, 126391, 338183, 158867, 131516, 30761,
    13460, 81671, 248877, 252804, 29535, 81158, 72975, 294486, 40088, 348615, 123362, 160957,
    291009, 140658, 96718, 378843, 127295, 83147, 130715, 101442, 279349, 160976, 262045, 3161,
    300137, 241250, 241278, 164613]
private theorem eq36c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [152490, 302646, 316704, 126236, 212550, 187800, 65576, 400133, 255806, 415012, 73929, 196230,
    67507, 236287, 229973, 29138, 132426, 18104, 153468, 211158, 164726, 424252, 237188, 62466,
    136910, 244160, 16072, 236976, 137625, 5015, 103848, 302584, 5635, 107571, 74132, 36062,
    40070, 107949, 247757, 346755, 281045, 206030, 200489, 139502, 315741, 98083, 143539, 98136,
    270605, 17465, 267732, 278232, 84142, 5030, 382983, 220870, 271435, 149415, 426764, 171266,
    396023, 362210, 43352, 113596, 381596, 132802, 415912, 273828, 374643, 262493, 177526, 86087,
    391450, 18494, 320225, 315758, 171504, 284979, 118330, 392240, 335738, 325826, 182028, 249622,
    428739, 118376, 344316, 392274, 144893, 343517, 213120, 244516, 295353, 196811, 253799,
    223773, 86407, 191037, 56779, 18729, 274113, 213227, 274130, 191054, 320784, 248297, 398673,
    268925, 145178, 341462, 320482, 423991, 5990, 370746, 230425, 19021, 415858, 335154, 322989,
    315192, 310621, 413070, 309439, 113979, 344430, 244759, 376251, 110495, 19191, 19239, 6242,
    394493, 396838, 413118, 413134, 218886, 397814, 344496, 313420, 107613, 87082, 413153, 195550,
    133622, 270671, 263055, 380412, 19648, 148191, 171900, 310831, 331990, 344666, 188717, 394288,
    327625, 353944, 360304, 295911, 359921, 428725, 335977, 310970, 202414, 305779, 213836,
    202535, 393888, 125440, 358111, 355231, 354771, 230789, 327748, 296056, 396888, 383825,
    191470, 245109, 413175, 388399, 332263, 369794, 98885, 422952, 352512, 355715, 346840, 381906,
    227157, 278276, 420001, 194748, 405330, 20611, 346860, 224391, 412539, 182914, 421687, 32687,
    338389, 405886, 191609, 224509, 361682, 428648, 306115, 227219, 416060, 248399, 352601,
    296392, 414165, 230993, 182979, 306151, 88043, 119161, 388453, 384568, 228608, 313600, 394671,
    154041, 344880, 128092, 75138, 88191, 338453, 58007, 321696, 129275, 124136, 88254, 316377,
    385493, 75249, 183144, 253251, 301065, 7277, 38640, 278326, 311364, 21095, 88397, 382786,
    345063, 306336, 51355, 286316, 254399, 75594, 372906, 271341, 395233, 21417, 7554, 338731,
    332519, 58377, 377930, 287134, 395976, 374927, 214510, 21600, 291846, 345201, 336201, 88814,
    108621, 245538, 364249, 357010, 328057, 183546, 316945, 154632, 412156, 289157, 426136,
    345276, 177136, 347088, 369887, 413227, 323940, 37131, 423019, 296731, 119918, 412753, 318422,
    165163, 338884, 380717, 203243, 33228, 371424, 389624, 166184, 75766, 186974, 403384, 376620,
    33307, 186177, 75853, 413551, 275782, 338982, 59234, 22421, 41846, 278492, 8223, 330527,
    358566, 368507, 331202, 120359, 120389, 361980, 249921, 385752, 76205, 314034, 367146, 231932,
    120516, 89973, 328517, 242603, 120551, 76357, 184058, 22886, 173641, 349404, 413271, 366181,
    90156, 187966, 428762, 186978, 90362, 257391, 99544, 165281, 358630, 349460, 241667, 413284,
    8745, 8761, 413993, 219447, 336514, 413552, 413689, 8899, 192774, 419002, 23481, 353257,
    215609, 155801, 347546, 413297, 384861, 366273, 342296, 347596, 59876, 197372, 337559, 314202,
    156057, 219494, 176520, 370172, 380890, 90794, 380053, 361820, 215820, 215837, 177788, 203781,
    203800, 377757, 257523, 307410, 349655, 186299, 411251, 23906, 121215, 404991, 398142, 423423,
    342423, 396437, 184823, 178735, 246359, 382393, 403600, 264994, 9563, 156524, 99904, 114678,
    357081, 91440, 281437, 267576, 388705, 316543, 179873, 179902, 347770, 307796, 350652, 340368,
    351006, 77356, 187034, 310083, 400831, 165582, 378605, 160171, 121815, 342537, 134260, 232659,
    412390, 185135, 324576, 397790, 148423, 240640, 134517, 384316, 403078, 371236, 42233]
private theorem eq36c450 : m36c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0,
  1) c36c450 = m36c450 := by decide +kernel
private noncomputable def c36c900 : List Nat :=
  [229237, 25017, 420948, 42277, 388989, 259942, 216722, 324643, 138274, 406306, 386167, 148458,
    345791, 219853, 252381, 326580, 216749, 374494, 226045, 360270, 386130, 324669, 326407, 60872,
    318980, 378284, 377040, 368255, 359066, 293714, 389366, 284410, 405246, 278974, 52240, 138392,
    111787, 138404, 425624, 384393, 160423, 287193, 291212, 279835, 34031, 108239, 100316, 34074,
    160504, 168281, 287436, 93042, 329339, 412487, 93634, 391140, 161204, 100496, 394199, 34272,
    302912, 279167, 37471, 142688, 373463, 429658, 392035, 279198, 205318, 378722]
private theorem eq36c900 : m36c450 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1,
  0, 1) c36c900 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0, 1)
  ((c36c0 ++ c36c450) ++ c36c900) = m36 := (fastChain (fastChain eq36c0 eq36c450) eq36c900)
private noncomputable def c37c0 : List Nat :=
  [48105, 114809, 26623, 93967, 48126, 111, 34371, 63072, 61567, 270372, 64510, 235252, 48823,
    38818, 34627, 10110, 42612, 129136, 10428, 26745, 45195, 46036, 340022, 27140, 45209, 268014,
    94069, 38916, 125518, 260699, 64040, 108738, 34950, 79126, 280297, 26889, 193354, 157876,
    10301, 69910, 189251, 38890, 429, 303695, 79012, 193425, 10657, 109250, 157978, 378798,
    226452, 94271, 103163, 39244, 112059, 161253, 254648, 298967, 94863, 129441, 268066, 360390,
    235137, 68249, 268038, 311055, 195998, 103191, 210776, 158038, 271395, 243502, 125213, 208727,
    369022, 124509, 334911, 79109, 94607, 286882, 28237, 266653, 52897, 290008, 348592, 150418,
    272308, 10761, 34734, 95315, 150770, 293900, 169247, 95037, 70378, 39258, 139899, 127359,
    267660, 150725, 46243, 161530, 1333, 221053, 127277, 129953, 112503, 39388, 97315, 103507,
    48906, 43938, 1649, 235130, 236317, 222553, 200077, 103500, 209415, 1450, 28115, 272175,
    104780, 311074, 82846, 163147, 217678, 142830, 108756, 44044, 1168, 70961, 196084, 95232,
    193873, 189551, 70597, 95265, 44763, 39634, 211575, 407894, 97367, 261072, 239600, 288154,
    65281, 304376, 46289, 2176, 14047, 15392, 15751, 31638, 250569, 53824, 12239, 12015, 49627,
    27521, 64911, 168464, 38126, 284675, 254476, 3771, 250130, 268502, 293209, 190320, 96217,
    256042, 189709, 96247, 211632, 208884, 325739, 280112, 2782, 243999, 54405, 199868, 82158,
    272779, 343395, 2929, 288188, 117971, 39758, 351639, 82280, 95888, 261263, 136560, 357229,
    208271, 320037, 206544, 53021, 143150, 97654, 84409, 113104, 40830, 236768, 187789, 405417,
    110138, 189782, 320170, 406965, 388291, 102164, 181454, 159297, 113196, 144025, 84766, 294797,
    144032, 305028, 66818, 65536, 30088, 142388, 181461, 31383, 72592, 338269, 130986, 17109,
    132145, 144186, 259770, 197515, 261757, 346275, 325753, 31674, 288246, 201420, 40491, 164422,
    113548, 30604, 153610, 101205, 115873, 150883, 196143, 64811, 180505, 46263, 130117, 147287,
    45446, 43002, 303673, 194021, 103580, 130163, 101772, 200192, 129174, 210989, 107363, 29843,
    400903, 242348, 130492, 286221, 12564, 137030, 71482, 95591, 170773, 96692, 236794, 378854,
    282450, 102025, 97771, 261609, 143924, 72412, 268657, 143319, 189816, 82617, 162219, 18015,
    116973, 294804, 285750, 130901, 339852, 113263, 280996, 229546, 73842, 351660, 320180, 279927,
    4869, 301975, 309160, 85780, 209664, 3492, 256104, 55289, 178166, 334203, 85213, 110291,
    17285, 55364, 15906, 211149, 109054, 346288, 36797, 85290, 196655, 181721, 302657, 229098,
    74037, 17639, 131520, 50339, 153620, 124805, 305062, 171293, 393391, 102372, 348784, 132900,
    414062, 355426, 362468, 396754, 230183, 221572, 98606, 56601, 182055, 258533, 196844, 223813,
    150163, 408489, 398693, 398729, 251114, 240457, 395689, 404145, 244661, 106050, 133398,
    256316, 287540, 6228, 191102, 19306, 288642, 413490, 6421, 413518, 414783, 305552, 271701,
    391687, 331954, 429664, 311307, 394947, 106172, 98756, 409503, 330426, 405870, 332122, 408068,
    263370, 189398, 208338, 415379, 195621, 6788, 255154, 68877, 381876, 416013, 251560, 385723,
    406184, 324196, 411522, 76236, 283880, 120603, 129604, 402884, 376739, 198049, 76754, 278546,
    413581, 270529, 76961, 412594, 293384, 405569, 186281, 257465, 156096, 386449, 421808, 379285,
    187367, 165353, 281874, 160077, 195151, 414514, 307444, 215987, 326561, 121361, 321839,
    287951, 162786, 335214, 317020, 68114, 60662, 361183, 9823, 77470, 165547, 361993, 114796,
    92248, 134772, 394090, 25413, 324732]
private theorem eq37c0 : m36 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -4, 3) (1, 0, 1)
  c37c0 = m37c0 := by decide +kernel
private noncomputable def c37c450 : List Nat :=
  [232923, 249394, 135104, 315513, 322168, 385994, 48017, 146814, 93029, 351458, 414687, 314737,
    165784, 284490, 127207, 359319, 277743, 330270, 350831, 356697, 157552, 271308, 284574,
    334227, 136207, 331324]
private theorem eq37c450 : m37c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -4, 3) (1, 0,
  1) c37c450 = m37 := by decide +kernel
private theorem eq37 : m36 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -4, 3) (1, 0, 1)
  (c37c0 ++ c37c450) = m37 := (fastChain eq37c0 eq37c450)
private noncomputable def c38 : List Nat :=
  [69608, 26580, 48448, 34397, 195205, 9996, 100625, 34508, 87, 109170, 26795, 34350, 26988,
    10027, 107783, 49229, 241179, 69973, 208149, 45769, 63109, 94186, 157773, 233569, 94032,
    79029, 44564, 69931, 94096, 10340, 64621, 179231, 48593, 49984, 70477, 299956, 52577, 45168,
    115582, 45796, 35413, 44679, 1777, 39860, 142752, 11758, 49136, 3219, 268192, 186592, 107815,
    260840, 104744, 42644, 1595, 96125, 205875, 13429, 44115, 1929, 211729, 253884, 142882,
    343370, 185858, 46824, 350443, 2905, 163158, 40753, 49800, 280798, 301838, 103462, 158713,
    103762, 73326, 143277, 41051, 272933, 132023, 305045, 84009, 4953, 144484, 84313, 421516,
    56913, 255437, 429688, 349387, 174024, 184304, 215584, 368047, 216048, 168210, 345838]
private theorem eq38 : m37 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [34350, 285435, 34508, 27040, 157773, 9996, 109170, 100629, 94032, 49229, 10027, 241179, 42591,
    107783, 10277, 45769, 311436, 94186, 160757, 44564, 69931, 115604, 69973, 34695, 64621,
    240707, 400342, 268089, 161425, 39270, 94096, 79029, 48593, 286836, 259583, 150653, 52577,
    45176, 368879, 115599, 44679, 27943, 158278, 281633, 299090, 49136, 70285, 161357, 54807,
    178784, 129734, 111307, 45796, 104744, 1233, 293924, 210732, 211729, 350443, 163566, 3219,
    105593, 105625, 50270, 141028, 100991, 53849, 129975, 42644, 68512, 293881, 160808, 49656,
    217628, 294112, 343370, 163158, 29802, 350470, 49800, 280798, 205757, 49700, 109754, 139431,
    72150, 158713, 218267, 73326, 73331, 143277, 217857, 240585, 82597, 84615, 84671, 123771,
    108421, 268192, 117053, 4561, 304549, 56055, 113441, 305045, 293540, 141067, 347866, 421516,
    397558, 355502, 56929, 139660, 64261, 416838, 69285, 295702, 269016, 133549, 177637, 327603,
    19891, 429688, 148360, 328470, 349387, 379596, 215584, 194994, 179997, 328838, 373175, 347828,
    408009, 243433, 176687, 412683, 157210, 333505, 220023, 429699, 169160]
private theorem eq39 : m37 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [315675, 26700, 34350, 285435, 34508, 69620, 100629, 109170, 107032, 69703, 42539, 69796,
    311436, 69931, 160757, 11831, 114918, 268089, 10402, 34695, 368879, 115604, 259583, 205389,
    100757, 281633, 129807, 49134, 233569, 129734, 107815, 1291, 1026, 299090, 150653, 123133,
    95294, 115599, 44679, 129789, 11758, 49136, 161357, 13429, 178784, 309142, 115582, 12207,
    35413, 35040, 48593, 80620, 70509, 95143, 95253, 68512, 1777, 280391, 95567, 1233, 105324,
    253884, 350443, 272630, 371265, 72164, 123771, 125960, 105593, 105625, 110202, 334863, 144150,
    5142, 45176, 260840, 68464, 100991, 35217, 261051, 150866, 70575, 160808, 49984, 46154, 29410,
    286897, 104716, 67016, 130244, 72150, 40149, 73326, 273398, 242372, 84671, 108421, 117053,
    243926, 132088, 4561, 362160, 315037, 233670, 50270, 36727, 113441, 171002, 84028, 293540,
    97048, 288271, 317739, 248030, 421516, 394228, 288508, 355502, 417760, 375951, 56913, 56929,
    139660, 145505, 295862, 138027, 106192, 253104, 57755, 173416, 328470, 162708, 179997, 328838,
    66014, 347828, 122062, 277162, 366587]
private theorem eq40 : m37 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [69608, 298897, 315675, 48448, 26700, 9996, 34508, 285435, 100625, 49229, 87, 157773, 10086,
    26795, 69703, 45771, 94218, 63109, 208149, 35175, 233569, 78801, 44564, 107783, 235418, 94186,
    69973, 282306, 11758, 123133, 94032, 10403, 299090, 100757, 368879, 80422, 69931, 10340,
    115582, 45796, 115599, 35413, 48593, 44679, 66997, 95392, 1777, 280798, 371265, 301838, 54944,
    186592, 45176, 260840, 35040, 34889, 35217, 70708, 261051, 68512, 260883, 286172, 1233, 13429,
    189624, 123546, 288081, 130434, 13038, 255640, 151473, 350470, 38355, 181281, 130244, 72164,
    103462, 158713, 73326, 143277, 73451, 123771, 41051, 132023, 243926, 4561, 305045, 85167,
    222684, 171002, 97048, 132638, 288271, 317739, 410822, 417760, 300887, 56913, 255437, 427537,
    20348, 253104, 173416, 328470, 379596, 174024, 162708, 368047, 216048, 318819, 228786, 277162,
    129074, 168210]
private theorem eq41 : m37 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [49209, 114809, 266319, 34350, 69620, 111, 34371, 78787, 269591, 109170, 94116, 10428, 100629,
    78850, 42539, 233542, 45195, 129136, 248193, 270372, 26745, 46036, 34695, 69796, 34950,
    100757, 34663, 39270, 94843, 79126, 79141, 45176, 280299, 129734, 69910, 376004, 205389,
    193354, 104275, 27409, 109339, 150590, 179928, 94069, 68251, 63319, 235429, 150320, 48206,
    222515, 243502, 272294, 10610, 115604, 280777, 40567, 268089, 112059, 368879, 361615, 70378,
    10402, 291496, 45957, 272252, 286882, 53625, 299090, 49134, 260941, 195998, 103500, 368295,
    157978, 150653, 49136, 161357, 271361, 95315, 288038, 281633, 3706, 28672, 68512, 293881,
    1657, 903, 312132, 70576, 53963, 97315, 103507, 28084, 150866, 95143, 95253, 160808, 254343,
    28237, 12015, 161530, 178120, 73001, 112277, 1291, 129975, 27943, 1450, 49627, 128644, 97475,
    322548, 163988, 104670, 179341, 71257, 206447, 69466, 71751, 54341, 2176, 337846, 178784,
    288188, 81415, 14107, 380994, 229118, 111909, 97771, 261609, 315037, 4933, 35217, 64911,
    70597, 169247, 124638, 280889, 71196, 12809, 320479, 81245, 189293, 252845, 81278, 255377,
    176031, 303985, 193581, 46175, 299201, 54390, 13957, 82158, 13078, 129174, 104708, 272630,
    240969, 16442, 150071, 130492, 12564, 72150, 312906, 15007, 212212, 229686, 112749, 180933,
    320170, 268657, 273398, 84671, 126181, 15245, 193628, 147751, 339685, 65490, 125960, 250396,
    62340, 3346, 38057, 218406, 271628, 132338, 261757, 326878, 171002, 102294, 17433, 181721,
    84028, 288246, 51178, 273617, 158852, 96078, 270968, 50339, 117942, 70685, 71069, 95387,
    163873, 187055, 110025, 261327, 292301, 103604, 111408, 327254, 3954, 325739, 360419, 200192,
    180383, 13088, 267014, 280798, 53021, 292470, 277955, 109754, 95591, 405702, 177058, 254957,
    166847, 303271, 124734, 178985, 194157, 341123, 143296, 55734, 180968, 48635, 116920, 131906,
    108421, 418600, 300651, 144032, 305028, 294804, 360519, 255338, 31290, 65536, 125918, 105593,
    105625, 280996, 229546, 31383, 181687, 206649, 338269, 73842, 4561, 212363, 334863, 38415,
    17170, 144221, 209678, 233668, 147527, 43295, 85151, 113441, 187148, 181141, 322630, 344185,
    55364, 38476, 211149, 109054, 31734, 123822, 152937, 310298, 212426, 293540, 144461, 201420,
    241081, 302657, 46674, 228314, 105200, 5142, 74182, 362721, 32582, 178441, 338297, 119020,
    424830, 162454, 179635, 159690, 20869, 404294, 172330, 327875, 153964, 404332, 368718, 224640,
    429520, 258721, 389743, 254790, 383882, 106290, 385102, 325360, 75419, 408940, 75641, 415878,
    258822, 256907, 88669, 21510, 67952, 336187, 7787, 179704, 202888, 192136, 224808, 348372,
    338863, 415426, 356074, 306592, 22160, 58956, 424188, 389309, 203180, 347926, 53231, 120022,
    75796, 347943, 299683, 398996, 316788, 352970, 324196, 328470, 22846, 155318, 299737, 324281,
    179031, 376739, 297062, 198049, 358687, 411937, 413581, 194994, 334080, 411959, 381427,
    203727, 386335, 421808, 379285, 207605, 373175, 425211, 321831, 193234, 287951, 340608,
    114726, 361183, 43458, 134143, 165591, 232672, 160203, 149684, 408009, 379355, 336941, 146511,
    176687, 406351, 385994, 412683, 157210, 319084, 413651, 146814, 351458, 165784, 233388,
    363804, 359319, 277743, 220023, 350831, 26476, 413851, 284574, 169160]
private theorem eq42 : m36 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [48109, 26623, 93967, 48126, 157773, 48823, 235252, 64040, 63072, 10277, 107032, 161231, 103191,
    298993, 222553, 210776, 45769, 107172, 10301, 94096, 298967, 94863, 240707, 400342, 161425,
    340022, 272308, 235137, 161297, 125518, 26846, 104290, 10761, 129441, 210732, 42591, 107785,
    692, 34734, 193873, 208884, 129953, 70961, 286836, 348592, 39258, 2782, 261263, 140276,
    112503, 39388, 34882, 150770, 43938, 168464, 158278, 66997, 95265, 49656, 127545, 343395,
    167300, 82280, 95888, 103683, 71482, 218267, 187789, 405417, 143924, 82597, 102164, 17109,
    351660, 40373, 304539, 15751, 305045, 259417, 85290, 196655, 143646, 40491, 250569, 74037,
    164422, 113548, 141067, 347866, 153610, 411522, 76236, 283880, 349387, 129604, 215584, 289443,
    174034, 270711, 316845, 301173, 290537, 165547, 157198, 249539, 356697, 429699, 136207,
    331324]
private theorem eq43 : m42 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [63125, 160685, 92, 63072, 69338, 235252, 49229, 42565, 10493, 107785, 94096, 161231, 26932,
    107172, 100811, 79099, 35175, 161253, 69859, 287316, 94944, 34567, 169397, 107032, 53530,
    400342, 300302, 48862, 34605, 10326, 79416, 210776, 161425, 49285, 115447, 49656, 298993,
    27320, 94271, 79029, 287352, 80105, 284663, 222532, 104428, 199246, 169504, 161297, 38858,
    157999, 280763, 189301, 28375, 95403, 260888, 81814, 206317, 211770, 319424, 235402, 97299,
    101207, 34882, 124603, 150770, 101070, 95629, 286836, 66997, 150756, 28692, 111901, 250048,
    200149, 28849, 169178, 116284, 2782, 404887, 206618, 83210, 97877, 270205, 113281, 206050,
    309142, 312209, 393433, 143646, 40490, 153562, 261479, 164422, 113548, 74213, 45209, 142830,
    49859, 1364, 39388, 209415, 70575, 168464, 208758, 28284, 27956, 72802, 71538, 128762, 101735,
    179325, 200137, 97517, 285516, 343395, 117975, 167300, 104927, 329630, 164160, 351053, 73028,
    72012, 320037, 286221, 130229, 291593, 83102, 228353, 268633, 102025, 212328, 73386, 388291,
    68715, 130901, 83597, 125995, 3251, 304883, 364401, 259770, 151973, 85213, 259417, 273574,
    171097, 161037, 250568, 72697, 311682, 223090, 141067, 112859, 97236, 346361, 360600, 411421,
    275180, 7794, 336214, 384644, 358525, 348102, 192270, 120132, 357641, 377993, 155830, 102788,
    270711, 316845, 290529, 422175, 410504, 9549, 278710, 24777, 280011, 345747, 259977, 253484,
    269822, 61483]
private theorem eq44 : m42 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [63125, 160685, 26700, 92, 69699, 260705, 42565, 272137, 303751, 169397, 34567, 107785, 10493,
    161231, 125518, 298993, 10301, 79099, 48229, 35175, 100811, 186663, 64513, 26932, 161495,
    222532, 107032, 34605, 104428, 104472, 300302, 123133, 27320, 10326, 49883, 169504, 208704,
    70243, 49285, 150725, 44688, 291318, 38890, 195794, 279858, 94863, 280763, 68464, 294015,
    97299, 28375, 286020, 150574, 211770, 68229, 287352, 312146, 10761, 34734, 235402, 189301,
    199246, 112310, 95403, 260888, 229295, 68613, 40149, 161297, 157999, 29250, 158377, 266625,
    95629, 70575, 28694, 111901, 376033, 28849, 233625, 71760, 208884, 408595, 55668, 2948,
    117975, 404887, 44852, 206618, 83210, 259273, 83597, 142407, 362160, 309142, 97050, 248030,
    143646, 85393, 153562, 35854, 39123, 209415, 1595, 129989, 300287, 80225, 286836, 11833,
    28284, 128756, 179325, 2664, 169178, 201080, 71407, 72980, 104927, 54542, 320037, 286221,
    12485, 209577, 291356, 101903, 130229, 242310, 291593, 217997, 113128, 268633, 163196, 179092,
    193729, 212332, 138788, 73386, 165875, 68715, 125982, 84878, 351660, 4849, 291693, 335414,
    259417, 273574, 140946, 36797, 171097, 331549, 65729, 38525, 84100, 40491, 250568, 311682,
    117316, 223090, 51276, 286288, 198976, 368692, 75087, 293698, 228650, 183082, 346361, 360600,
    399795, 275180, 210106, 275373, 336214, 114409, 358525, 348102, 408160, 203167, 410243, 76074,
    357639, 129604, 59704, 270529, 23694, 290529, 422175, 405587, 219589, 408193, 278710, 387934,
    356500, 122062, 405221, 412434, 411716, 175237, 217079, 157407, 150238, 61483]
private theorem eq45 : m42 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [315675, 48126, 34508, 111810, 26700, 63072, 235252, 260705, 69703, 303751, 268014, 69931,
    303695, 10493, 125518, 48229, 680, 70092, 27372, 100811, 26932, 161253, 107032, 26889, 79588,
    94271, 103191, 127359, 624, 279858, 34734, 44763, 208704, 334911, 38890, 10326, 298967, 94863,
    186588, 104472, 108738, 64040, 107815, 195794, 272308, 70961, 95232, 95629, 1777, 299049,
    235137, 211770, 45209, 312146, 692, 193873, 95403, 28694, 260888, 291318, 331615, 348592,
    35325, 242310, 144186, 35175, 157872, 49285, 10761, 150725, 35040, 101205, 112310, 95265,
    360390, 357333, 206317, 177337, 233625, 50032, 71760, 243999, 199868, 408595, 55668, 117971,
    54511, 404887, 40149, 286676, 262321, 187789, 242372, 259273, 362160, 309142, 301975, 259770,
    15751, 29250, 39388, 209415, 1595, 196143, 11831, 70575, 168464, 52897, 28284, 128762, 45462,
    29546, 179325, 293658, 200137, 13777, 223221, 116285, 208884, 201080, 14047, 343395, 167300,
    50110, 320037, 286221, 291356, 101903, 130229, 95615, 101968, 268633, 110138, 143924, 388291,
    113198, 144025, 294797, 68715, 72592, 117053, 130986, 17109, 351660, 364405, 197515, 83767,
    334203, 85213, 325753, 290036, 36797, 248030, 97137, 85393, 229098, 164422, 97236, 51276,
    32652, 332339, 198976, 114313, 228650, 379946, 275180, 405566, 210106, 336214, 21818, 404961,
    359817, 340824, 264088, 404448, 376650, 59322, 8294, 357639, 173416, 129604, 270529, 301173,
    179997, 297296, 370181, 91048, 216259, 219589, 122062, 253484, 175237, 414687, 217079, 157407]
private theorem eq46 : m42 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [49209, 267832, 266319, 69620, 26700, 34371, 34508, 111810, 10041, 260705, 42539, 78838, 124433,
    129136, 35175, 280297, 45784, 268014, 69703, 233542, 78850, 10493, 100629, 68989, 94340,
    107032, 100757, 64513, 303751, 34695, 69796, 94069, 48229, 94116, 125518, 26932, 34663, 69931,
    100811, 79396, 280777, 10326, 205389, 104275, 195794, 43640, 112221, 94675, 10610, 280344,
    115646, 68249, 79141, 179928, 79588, 368879, 112198, 109339, 11716, 287370, 299090, 79575,
    123133, 53625, 266652, 70378, 43837, 272294, 308852, 242125, 103191, 34734, 252757, 150574,
    260941, 95629, 281633, 28694, 129915, 279858, 312132, 261051, 1777, 163779, 161357, 94863,
    312146, 186588, 160808, 52897, 260888, 291318, 49134, 127277, 1291, 70509, 95265, 266563,
    38890, 49285, 12182, 49883, 103507, 1168, 28086, 266625, 35217, 300287, 1657, 280393, 903,
    128762, 100861, 103500, 260840, 35021, 129989, 12015, 150866, 95253, 68512, 70860, 28284,
    35325, 97475, 45462, 293658, 261165, 158555, 2928, 178784, 288188, 64182, 292444, 239813,
    240969, 17808, 72164, 262321, 212212, 273398, 84671, 259273, 147751, 309142, 315037, 70576,
    35040, 70920, 80620, 1595, 28237, 95143, 80225, 11833, 70575, 27521, 112310, 70593, 42869,
    71079, 311103, 357333, 104820, 29546, 179325, 43972, 243724, 196167, 50032, 193581, 338074,
    408595, 55668, 116359, 13143, 67016, 170180, 54511, 404887, 242310, 116429, 109754, 159161,
    312906, 40149, 239696, 242372, 97945, 108421, 193628, 125943, 125960, 125982, 62340, 48311,
    217893, 132145, 83707, 82698, 291693, 166395, 83767, 271628, 50250, 256104, 31638, 83972,
    123822, 293540, 97050, 68464, 29250, 12207, 150725, 108756, 39123, 46125, 12323, 158097,
    12028, 80404, 95403, 95515, 169247, 176854, 292301, 320479, 200137, 189293, 252845, 111408,
    179331, 81278, 346713, 346242, 116261, 71760, 270787, 54390, 54405, 201080, 311131, 81375,
    104716, 175822, 272630, 380994, 50110, 71980, 95902, 150071, 40742, 320037, 110068, 286221,
    169939, 13345, 291356, 101903, 130229, 277955, 130244, 72150, 131609, 405702, 177058, 83102,
    95615, 101968, 268633, 102004, 163196, 143277, 178985, 212332, 180947, 105006, 48635, 96861,
    261619, 126181, 55038, 343410, 15245, 17991, 3177, 113198, 68715, 255338, 31297, 285750,
    66818, 339842, 105597, 105625, 31383, 250396, 130986, 243926, 4561, 243961, 110196, 147800,
    98056, 55892, 334863, 362160, 108433, 351660, 279927, 144150, 364405, 132219, 144221, 301997,
    233670, 162016, 365473, 309207, 319507, 360528, 56127, 325753, 83847, 55364, 164407, 351022,
    54698, 109040, 36797, 294953, 200598, 84028, 144461, 250558, 252943, 381661, 209699, 51276,
    363872, 178441, 234259, 32652, 332339, 248365, 198976, 87953, 291073, 172330, 128053, 75094,
    102630, 7160, 114313, 228650, 7180, 344968, 106290, 315887, 7324, 379946, 405566, 210106,
    183431, 67952, 336185, 224808, 404961, 358543, 425919, 356074, 406078, 377539, 403324, 257164,
    126729, 173416, 324196, 328470, 379215, 276034, 347454, 155563, 173867, 155578, 342152,
    386848, 392595, 270529, 162708, 184349, 192916, 405569, 375562, 350313, 297296, 184509,
    381427, 203727, 328838, 9349, 195151, 68092, 91048, 343806, 425211, 33603, 215987, 184703,
    193244, 219589, 408193, 165591, 106703, 387934, 238561, 284256, 232672, 319872, 381605, 91996,
    413928, 388765, 308050, 246629, 246653, 122062, 405221, 238749, 265485, 277162, 78278, 175237,
    401815, 93029, 351458, 106849, 346021, 379386, 314737, 157379]
private theorem eq47 : m36 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26680, 63072, 252740, 269591, 178922, 109170, 45209, 46036, 259, 69910, 303695, 111, 27140,
    10428, 193354, 78787, 150320, 100674, 79470, 45195, 243502, 235458, 129734, 299049, 368295,
    259583, 53743, 268089, 79126, 34950, 624, 233569, 268066, 221053, 26889, 157872, 107794,
    272252, 39388, 44763, 63319, 71009, 71257, 195998, 267660, 97315, 71069, 70961, 95232, 49627,
    196143, 193873, 11927, 157978, 28812, 176031, 285516, 199868, 255640, 14047, 208271, 54944,
    12564, 97771, 72596, 144186, 189551, 168464, 280889, 293496, 39723, 167300, 130492, 371265,
    137030, 286676, 15007, 272905, 187789, 143924, 170011, 40919, 294804, 280996, 209254, 164338,
    261757, 334203, 85213, 187138, 105152, 144432, 325944, 253180, 368718, 429520, 172423, 258721,
    428784, 415878, 202888, 338863, 359817, 340824, 402426, 203180, 406752, 89710, 399035, 179031,
    246015, 377993, 413581, 91032, 66014, 347685, 99802, 321831, 379992, 149684, 336941, 185455,
    382851, 394115, 414687, 157407, 165784]
private theorem eq48 : m47 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [114809, 160685, 63125, 34390, 92, 46036, 93956, 108347, 161231, 109170, 10428, 66926, 248193,
    27320, 49347, 150320, 272137, 243502, 186663, 268089, 78787, 79127, 34605, 287352, 291496,
    299047, 169504, 368295, 229295, 27116, 34567, 195998, 217561, 222532, 78879, 68229, 123085,
    94974, 280763, 71507, 28375, 199868, 269858, 157872, 272252, 161495, 158377, 189301, 1450,
    169592, 300302, 221053, 180310, 96343, 351859, 96678, 180968, 73541, 38057, 261757, 259417,
    104428, 112277, 129975, 27943, 71069, 288038, 49627, 280889, 378297, 81245, 71257, 2664,
    127544, 108942, 199917, 186924, 180383, 81415, 16442, 13260, 44852, 12570, 301618, 226861,
    258506, 15007, 113128, 159223, 97771, 170011, 374438, 83599, 15605, 4849, 335414, 326878,
    38476, 140946, 162454, 358280, 336214, 202888, 224860, 340824, 402426, 411937, 411959, 23694,
    405587, 160203, 382851, 301504, 394115, 157407]
private theorem eq49 : m47 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 24 30 m49 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [114809, 53386, 26643, 160685, 63125, 26680, 66782, 92, 34390, 100640, 161794, 178922, 48467,
    93956, 161231, 63074, 66926, 10428, 248193, 79470, 100674, 46032, 49347, 150320, 229295,
    198633, 299047, 78787, 27065, 79127, 34605, 287350, 71009, 217561, 53743, 268089, 78879,
    27116, 94974, 186663, 189301, 28377, 123201, 66985, 235458, 180310, 68229, 157872, 161495,
    158377, 95119, 193873, 101629, 2664, 255703, 96678, 269858, 267660, 71507, 112277, 27943,
    49641, 49663, 150433, 280891, 250638, 378297, 163914, 151078, 71336, 209151, 338081, 255724,
    43089, 371265, 44852, 143150, 258506, 310891, 262312, 15007, 159223, 72393, 73541, 374438,
    16953, 30156, 15605, 164338, 190261, 299576, 38476, 140946, 304631, 332280, 426101, 336214,
    340824, 422032, 402426, 155770, 413577, 405587, 307985, 284476, 394115]
private theorem eq50 : m47 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [26643, 26680, 63072, 48467, 178922, 150254, 272, 27140, 112086, 303695, 193354, 66926, 27065,
    286005, 49347, 45195, 100674, 38899, 79470, 80098, 299049, 243502, 69329, 78879, 214, 287350,
    94974, 260858, 259583, 235458, 221053, 260736, 27116, 79127, 368295, 53743, 26889, 157872,
    624, 11216, 161397, 71507, 70961, 291512, 28377, 123201, 71009, 217561, 233569, 161495, 95119,
    95232, 49627, 196143, 44763, 103376, 70626, 150598, 285516, 199250, 167300, 54944, 84505,
    180898, 40919, 72596, 164338, 294900, 36688, 269858, 123085, 267660, 112277, 97315, 70708,
    300561, 193873, 104621, 272175, 49984, 280889, 293496, 151078, 71336, 209151, 14047, 338081,
    130492, 371265, 54965, 143150, 258506, 242423, 310891, 262312, 286676, 108998, 302325, 143818,
    187789, 97771, 72393, 170011, 102123, 153239, 65464, 18015, 374438, 209254, 30156, 294631,
    69058, 261757, 305042, 334203, 190261, 188375, 144432, 196665, 230029, 253180, 176888, 368718,
    428784, 168710, 202888, 340824, 402426, 399035, 155770, 413577, 371750, 91032, 301220, 99802,
    413645, 428670, 238824, 185455, 284476, 382851, 394115, 34089]
private theorem eq51 : m47 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52c0 : List Nat :=
  [267832, 111, 26700, 26680, 63072, 34508, 100629, 199445, 199401, 285435, 252740, 260705,
    103079, 69798, 303695, 27140, 268014, 64478, 111810, 69703, 61567, 193354, 107032, 68214,
    129136, 66926, 286005, 280297, 35175, 260699, 49237, 69910, 48229, 108738, 125518, 66377,
    26889, 100757, 68989, 45195, 78850, 38818, 79014, 79141, 42612, 157872, 69931, 68249, 78838,
    243502, 100674, 38890, 53743, 100811, 261051, 254648, 79396, 129441, 80422, 1777, 11927,
    268066, 280344, 259583, 235458, 115646, 123133, 157800, 114860, 94607, 282306, 109250, 624,
    195794, 279270, 368879, 103191, 115599, 35413, 61658, 364358, 221053, 115582, 79470, 79588,
    11011, 34734, 236309, 299049, 299090, 115506, 178035, 94863, 35021, 1595, 52897, 129907,
    211535, 287445, 112221, 150598, 233569, 127277, 266404, 267660, 44044, 1168, 11413, 272175,
    125213, 235130, 368295, 49134, 233587, 95294, 42702, 279858, 29250, 12207, 1291, 209415,
    266625, 11831, 43938, 71079, 208727, 150574, 11758, 298967, 186588, 269616, 108756, 97315,
    35217, 95232, 70509, 95143, 189216, 150418, 161357, 103500, 95315, 123182, 35040, 103507,
    70708, 129989, 196084, 49627, 196143, 1657, 44763, 280391, 160808, 104621, 101629, 95037,
    180234, 82846, 293496, 406965, 260840, 150725, 48593, 150866, 68512, 95265, 95567, 129789,
    13429, 29410, 12342, 199820, 239624, 188242, 357333, 177013, 293658, 71257, 261165, 44145,
    72927, 285516, 82158, 255640, 240969, 38355, 371265, 286221, 17808, 54944, 159161, 72164,
    137030, 312906, 36438, 97771, 16617, 143924, 320170, 143319, 340993, 188344, 84671, 159297,
    40996, 259273, 144024, 243926, 55892, 294631, 62340, 315037, 233670, 50250, 31638, 312132,
    70576, 68464, 53784, 45245, 70961, 115873, 193873, 169247, 1233, 369330, 209432, 46154, 97367,
    288089, 286897, 65281, 304376, 180557, 96247, 130434, 327254, 151078, 68638, 196167, 193581,
    116285, 243999, 199868, 272779, 14047, 178784, 67016, 272630, 217678, 170180, 72013, 95888,
    107363, 208271, 130492, 320037, 242310, 97654, 286676, 272905, 309002, 302325, 143818, 187789,
    102025, 180898, 212332, 258524, 273668, 48635, 153239, 242372, 97945, 102164, 343410, 66818,
    137334, 125960, 181461, 72596, 250398, 130986, 244101, 167192, 110196, 212584, 30156, 334863,
    132145, 164338, 197515, 179591, 294900, 261757, 55324, 334203, 187138, 105152, 209344, 164407,
    132469, 84028, 293540, 189551, 70575, 112310, 168464, 70860, 54043, 49984, 105324, 193507,
    180505, 116617, 211575, 250130, 189709, 45446, 205724, 43002, 253884, 286920, 165853, 280889,
    104820, 36225, 364375, 45462, 179325, 189293, 243724, 39723, 71760, 325739, 13924, 54405,
    201080, 55668, 82207, 104716, 175822, 242175, 167300, 82280, 50110, 71980, 167118, 242348,
    80828, 53021, 404887, 130229, 277955, 143150, 117505, 167140, 130663, 212212, 95615, 101968,
    159238, 282450, 102004, 163196, 110138, 138788, 73451, 300470, 137263, 319484, 40919, 279651,
    18015, 113198, 84766, 339842, 229546, 4561, 209254, 108433, 320180, 364405, 144186, 166395,
    56437, 98162, 162024, 365473, 113441, 178166, 222684, 325753, 171002, 83847, 267716, 211149,
    346288, 36797, 294953, 144432, 294354, 290059, 381657, 97104, 201420, 317739, 102372, 406856,
    230122, 365586, 362468, 310345, 194485, 253784, 244503, 322885, 144949, 258533, 408489,
    398693, 410822, 56913, 6228, 191098, 145505, 274380, 331958, 315308, 422142, 429714, 98772,
    87269, 106192, 405870, 416886, 51276, 47372, 363872, 412743, 332339, 74934, 57879, 253180,
    368718, 422879, 164927, 154109, 258721]
private theorem eq52c0 : m36 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -4, 3) (1, 0, 1)
  c52c0 = m52c0 := by decide +kernel
private noncomputable def c52c450 : List Nat :=
  [7160, 114313, 228650, 344968, 428784, 362954, 106290, 335278, 183153, 296552, 183431, 361503,
    183527, 202888, 367791, 224808, 359817, 203180, 126729, 173416, 228712, 371327, 399039, 89790,
    328470, 90065, 379596, 120603, 379215, 376739, 173681, 166195, 243032, 340261, 399139, 406893,
    347497, 246015, 377993, 289353, 421410, 360918, 174024, 197125, 413577, 270529, 76961, 192916,
    405569, 174130, 179997, 168123, 375562, 156096, 108662, 187367, 189073, 195151, 68092, 91032,
    301220, 66014, 347685, 215987, 99802, 216048, 297588, 91289, 379992, 77530, 219589, 102900,
    134542, 368097, 92248, 225895, 308050, 403834, 122062, 238749, 25175, 277162, 78278, 33823,
    366587, 370423, 149743, 232923, 319023, 135104, 138375, 382851, 139240, 146814, 397488,
    414687, 314737]
private theorem eq52c450 : m52c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -4, 3) (1, 0,
  1) c52c450 = m52 := by decide +kernel
private theorem eq52 : m36 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -4, 3) (1, 0, 1)
  (c52c0 ++ c52c450) = m52 := (fastChain eq52c0 eq52c450)
private noncomputable def c53 : List Nat :=
  [48105, 48129, 26623, 298897, 34371, 93967, 87, 48126, 94271, 10086, 44564, 282293, 34627,
    208149, 10501, 39244, 378798, 235252, 45945, 64458, 45209, 94069, 79109, 429, 79190, 235137,
    94218, 10277, 107794, 293900, 157978, 95087, 38916, 142831, 28494, 70378, 235418, 334911,
    39258, 64510, 226452, 268038, 103226, 28237, 150770, 46243, 53849, 44679, 34889, 28115, 70597,
    71009, 266653, 39882, 205875, 261072, 211632, 331617, 40055, 39758, 351639, 400903, 205757,
    40149, 84409, 73326, 268657, 337636, 388291, 140795, 41051, 36480, 144032, 305028, 130901,
    15392, 31383, 132088, 35737, 280519, 362160, 279927, 15751, 333766, 346275, 31674, 212646,
    15906, 288246, 132638, 288271, 305062, 310327, 251114, 344594, 311307, 409503, 332122, 324196,
    76442, 198049, 264566, 204122, 318819, 321839, 25413, 185455]
private theorem eq53 : m52 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [49209, 48105, 26623, 48126, 42539, 69620, 34371, 208149, 45209, 205389, 48823, 235252, 46032,
    34695, 26932, 87, 107794, 281633, 163779, 348592, 235137, 95087, 94218, 70126, 195998, 157978,
    260941, 303749, 308852, 28115, 70378, 235418, 334911, 226452, 34950, 53625, 44679, 80620,
    71009, 266653, 408595, 101903, 144032, 31383, 12182, 49883, 34889, 12323, 95253, 48906, 39882,
    129174, 2929, 39758, 351639, 400903, 337636, 388291, 147751, 68715, 305028, 130901, 65536,
    105625, 4685, 279927, 144150, 309142, 259770, 15751, 288246, 324196, 276034, 59611, 198057,
    278546, 293384, 328838, 204122, 321839, 405221, 216832, 185455]
private theorem eq54 : m52 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [49209, 48105, 38836, 69620, 10041, 178922, 10086, 34371, 78879, 42539, 208149, 27098, 10610,
    205389, 269858, 48500, 26932, 281633, 163779, 38899, 34695, 94675, 45945, 10326, 53625,
    266563, 303749, 308852, 80620, 103226, 80098, 44679, 71009, 266652, 903, 408595, 64182,
    351858, 110068, 101903, 84505, 143254, 31383, 49883, 95119, 34860, 34889, 12323, 12015,
    125762, 95253, 39882, 70626, 311103, 48484, 158555, 338081, 199250, 360440, 40742, 169939,
    310891, 304747, 170011, 102123, 125872, 40953, 147751, 68715, 305028, 255338, 151724, 105625,
    177286, 147800, 309142, 291693, 144221, 83767, 287464, 15751, 294670, 230029, 316788, 324196,
    276034, 59611, 184349, 328838, 264746, 425211, 405221, 403904, 366706, 185455, 394115, 351458]
private theorem eq55 : m52 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [48105, 48129, 26623, 298897, 48126, 37546, 87, 43590, 205389, 27032, 38836, 10086, 178922,
    42539, 282293, 208149, 235252, 107097, 79190, 79344, 10501, 45945, 34627, 79109, 217547,
    136241, 235137, 94218, 64458, 10277, 26932, 157978, 260941, 48500, 27098, 38916, 70126, 95087,
    226452, 69775, 303749, 250099, 103226, 142831, 12182, 34889, 163822, 150770, 46243, 281633,
    79795, 38154, 272717, 159435, 161397, 49883, 44679, 80620, 39524, 125762, 48906, 70597, 71009,
    39882, 70626, 205875, 235418, 261072, 158555, 39758, 351858, 351639, 40742, 400903, 40149,
    73326, 304747, 105514, 40953, 31446, 35737, 280519, 362160, 17205, 152723, 346275, 303202,
    294670, 230029, 305062, 290275, 310327, 408468, 310773, 426777, 171723, 344594, 409503,
    332122, 198049, 192678, 321839, 405221, 403904, 216832, 366706, 239068]
private theorem eq56 : m52 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-2,1) (1,0,1) R05.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done3 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-4,-1) (1,0,1) R05.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-4,-3) (1,0,1) R05.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-8,-5) (1,0,1) R05.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-8,-7) (1,0,1) R05.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-8,-7) (1,0,1) R05.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-8,-5) (1,0,1) R05.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-4,-3) (1,0,1) R05.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-8,-1) (1,0,1) R05.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-8,-3) (1,0,1) R05.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-8,-3) (1,0,1) R05.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-8,-1) (1,0,1) R05.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-4,-1) (1,0,1) R05.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-8,-1) (1,0,1) R05.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-8,-3) (1,0,1) R05.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-8,-3) (1,0,1) R05.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-8,-1) (1,0,1) R05.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-4,-1) (1,0,1) R05.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-8,-5) (1,0,1) R05.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-8,-7) (1,0,1) R05.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-8,-7) (1,0,1) R05.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-8,-5) (1,0,1) R05.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-4,-3) (1,0,1) R05.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-8,-5) (1,0,1) R05.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-8,-7) (1,0,1) R05.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-8,-7) (1,0,1) R05.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-8,-5) (1,0,1) R05.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-4,-3) (1,0,1) R05.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-8,-1) (1,0,1) R05.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-8,-3) (1,0,1) R05.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-8,-3) (1,0,1) R05.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-8,-1) (1,0,1) R05.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-4,-1) (1,0,1) R05.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-8,7) (1,0,1) R05.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-8,5) (1,0,1) R05.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-8,5) (1,0,1) R05.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-8,7) (1,0,1) R05.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-4,3) (1,0,1) R05.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-8,3) (1,0,1) R05.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-8,1) (1,0,1) R05.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-8,1) (1,0,1) R05.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-8,3) (1,0,1) R05.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-4,1) (1,0,1) R05.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-8,3) (1,0,1) R05.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-8,1) (1,0,1) R05.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq49
    sp49
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-8,1) (1,0,1) R05.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-8,3) (1,0,1) R05.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-4,1) (1,0,1) R05.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-8,7) (1,0,1) R05.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-8,5) (1,0,1) R05.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-8,5) (1,0,1) R05.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-8,7) (1,0,1) R05.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-4,3) (1,0,1) R05.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,5,5) (0,-1,0) (1,0,1) R05.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2
    done15 done36

theorem complete : Certified 23 29 dirs23 dirs29 (2,5,5) (0,-1,0) (1,0,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo8.R05.NegY
