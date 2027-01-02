/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R05Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R05.NegY
/-- Packed bitset 0 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask0 : Nat := sunMask% [
  "311913ffffff31f933ffffff39191bf159ff7ff913711913b9999b7f5f57g18/bf999b3f9d1375ddff3ffb",
  "37ffffff31f9333f19f3ddddddffffffdffdffddddfdfffffffddddfffffffdddddfdddddg31/ddddddddf",
  "dfdg18/dfddfdf73951ffffff3f3d71b31951bb99d9f35fdf3f1951f31951bf99dd7f5d55g12/37ff7b3f1",
  "9f1b39d5377dd7d33fb73777ff7ffffff3319f1777f77ffffff557d7f555d55555d55f57fdffffd55dfddd",
  "fdfdddd5f5d55ffffff755d5777fff77f7f7755dd5555dd777fff777f7f7775fd75ffffff9b99b9ffffffb",
  "33b33931f3f931911fbdf9f9f1911f339119b9999dffd55fffffff75d55b3ff3fffffffb79d13ffffffbbf",
  "fbbf77f7fbbf9b9ffffff19d911ffffff19f9311ff9f11bd911f9d9ffffffff59f911ffffff5fdd7dfffff",
  "f3fd9f5ffffff1fd9111bfd1f5ddf753bfb337fff7739f9311bd9f3bbfbbbffffff73bb33333b33333b33f",
  "37bbf3f3b3377bbf3bbfbbb7f7f77ffffff333b3377ff77bffbbb33bf3377fff733fb33777f7733fb3fbbb",
  "ffb3119b1ffffff1139bf311931119931f959bfff1f31d1193fddfdfd5fdd75ffffff75fd7533ff339f99b",
  "9159f3155dd753bfb33777f7f33f931f319f1111f11ffffff113f31111f13111f13f17f9fffffff511f3fd",
  "99f995f5f5dffffff311f1133ff333f1f11119f11f7ff7733ff37ffffff75ff3317fff1f11911fffffff13",
  "d31f11911f11931f15f9fff5f11f119f1fb9999g19/3ff33ff1951f1bd1ff5fd75f3ff33f77f77f1f931f3",
  "1ff1511f13ffffff11b9b1111911333b37f1f99f1fff11ffffff99f9995f5d55ffffff313b11ffffff1f19",
  "5fffffff55df7533fb3fffffff31f9311319f1111b11ffffff113f3f111bf1333b33f15b9f1f5b1f511b11",
  "ffdfdd5f5f55ffffff311bf133ff331f3f11119f1155df7f77fff7777f7731fb39171ff1g120/115911fff",
  "fff11793fffffff117911f1f99f1f5f11ddd9999bdf995f5d55ffffffb9d9bf77ff7ffff91911fd1155dd7",
  "733ff33777f7f73fb331359f1f57d55ffffffff3931f37bb3f93911f1799fff3911f53f11ffb999ff7f77f",
  "ffffff1391ff7fff7ff3b3bf1bdf1f7ff77f3fb33f77f77fffffff339f1f5fd5ffffffff57d7ff55d5ff75",
  "dfffd5ddfff5d5ffd5ddffddfdg14/dddfff7ffffff5d5ff7fffff7df7ff7ff7fff7f7ff5fd7ff75dg122/",
  "111f13ffffff99f9bb11191f311d13f5fddf3f1f7751591fb9999b5f5d77ffffff311df333ff3f1f19131f",
  "9f13ffffff33fb3b7f7fff31f933139fff111939ffffff39393d111939111939f1f9bfff1939f1193fd999",
  "bbg12/311979f3ff3f5f193d939d39ffffff73fb3fffffff71f9f91319f9g120/397991ffffff7379b1335",
  "99131d999f15d9f3f5d91717991bbd9f97f5dd5ffffff31599133ffb33f599931fdf1ffffff37fbbf7f7ff",
  "73ff9bf3759f3115999ffffff5dfdfd1ff999153999f1599f5f19df511999ddddfddf5dddffffff333bbb3",
  "3ffbfff3bbb1fbd995fddfd3bfbbg13/1319fb777f7fffffff55fd7f575d7f555d7ff55dffdffd7f55dd7f",
  "ddfdff5f5f7fffffff777f7f77ff7f5f5d7ff7ff7f55fd7f77ff7f77ff7f75fd7f575dfff33f73fffffff3",
  "3f73fffffffbfffbf37g10/33f73ffbffbff7ff7fffffff33f73f3ff73ff3f73f3bf73f7ff77f3ff73f77f",
  "77f3ff73f73ff3d999f9ffffffd9b9ffd999f9d999f9f9f9ffdfb9fdd999f9ffbbfbg13/dddfdfbfffbff9",
  "9f9ffffffddddfdfffffbfffffff9fdfbffffff19fbf1ffffff31fdf111f9f133fbf3f1f9ff1ff9f1fffff",
  "f9ffff95ffdf5g12/77fff33ffbf399fdf955fdf5ffffff77fff735f9f1ffffff115951ffffff117971555",
  "d5511d9d5f179ff1f59515159f199d9d97ffd55ffffff3f595ffbfffb1f595137ff7355dd7f33fbf37f7f7",
  "fffff7113f9f3111b31ffffff11397f11f931511931f159bf1f1f3173fb3bf999ff5f5f75ffffff351b313",
  "3ff331f1931g19/77f7739f9f11759f191b915g12/91991f919991f1d99f9ff9f1d5ddf5999d99ffdd55ff",
  "ffffb19911b3ff33fffff7959d15d5dd7df7ff77f7ff77g12/bf1d51ffffff3ffd3f3f1f113f9d19ffdf9f",
  "3f1d117f1df9ffffff7f5d5fffffff3f1d11bffffbffffff3f9d117fdd7fbfff33ffffff3ffff13f1df1"]

/-- Packed bitset 1 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask1 : Nat := sunMask% [
  "311913ffffff31f933ffffff311913f159ff3ff913711913b9999b7f5f57g18/bf999b3f9d1375dd773ffb",
  "33ffffff31f9333f19f3ddddddffffffdffdffddddfdfffffffddddfffffffdddddfdddddg31/ddddddddf",
  "dfdg18/dfddfdf33951ffffff3f3971331951bb99d9f35fdf3f1951f31951bf99d97f5d55g12/33ff733f1",
  "9f1339d5377dd7533fb73777f77ffffff3319f1777f77ffffff557d7f555d55555d55f57fdffffd55dfddd",
  "fdfdddd5f5d55ffffff755d5777ff777f7f7755dd5555dd777fff77777f7775fd75ffffff9b99b9ffffffb",
  "33b33931f3f931911fbdf9f9f1911f339119b9999dffd55fffffff75d55b3ff3fffffffb39d13ffffffbbf",
  "fbbf77f7fbbf9b9ffffff19d911ffffff19f9311ff9f11bd911f9d9ffffffff59f911ffffff5fdd75fffff",
  "f3fd9f1ffffff1fd9111bfd1f5ddf753bfb337fff7739f9311bd9f3bbfbbbffffff333b33333b33333b33f",
  "37bbf3f3b33733bf3bbbbbb7f7f77ffffff333b3377ff77bffbbb33bf3377fff733fb33777f7733fb3fbbb",
  "bfb111931ffffff11393f111931111931f159bfff1f3151193fddfdfd5f5d75ffffff75fd7533ff339f99b",
  "9119f3155dd7533fb33777f7733f931f319f1111f11ffffff113f31111f13111f13f17f9fffffff511f3f9",
  "99f995f5f55ffffff311f1133ff333f1f11119f1177ff7733ff33ffffff31ff3313fff1f11911fffffff13",
  "931f11911f11931f15f9fff1f11f119f1fb9999g19/3ff33ff1911f1bd1ff5fd75f3fb33f77f77f1f931f3",
  "1ff1111f13ffffff113931111911333b33f1f99f1fff11ffffff99f9995f5d55ffffff313b11ffffff1f19",
  "1fffffff55df7533fb3fffffff31f9311319f1111b11ffffff113b3f111bf1333b33f15b9f1f1b1f511b11",
  "ffdfdd5f5f55ffffff311bf133ff331f3b11119f1155df7f77fff7777f7731fb31131ff1g120/115911fff",
  "fff11793fffffff117911f1f99f1f5f11d9d9999bdf995f5d55ffffffb9d9bf77ff77fff91111fd1155dd7",
  "733ff33777f7733fb331359f1f57d55ffffffff3931f33b33f13911f1799fff3911f13f11ffb999ff7f77f",
  "ffffff1391ff7ff77ff3b33f1bdf1f7ff77f3fb33f77f77fffffff339f1f5fd5ffffffff57d7ff55d5ff75",
  "dfff55ddfff5d5ff55d5ffddfdg14/dddfff7ffffff5d5ff7fffff7df7ff7ff7ff77f7ff5fd7ff75dg122/",
  "111f13ffffff99f9bb111913111913f5fddf1f1f3351191f99999b5f5d77ffffff3119f333ff3f1f19131f",
  "9f13ffffff33fb33777fff31f933131fff111939ffffff113939111939111939f1f9bfff1939f1193f9999",
  "bbg12/311939f3ff3b1f1939139d39ffffff33fb3bffffff31f9f91319f9g120/317991ffffff3379b1335",
  "991315991f1599f3f5991717991bbd9f97f5dd5ffffff31599133ffb33f599131fdf1ffffff33fbbf7f7ff",
  "73ff9bf3359f3111999ffffff557dfd1ff999113999f1599f1f199f511999ddddfd5f5dddffffff333bbb3",
  "3ffbbff3bbb1fbd995fddfd33fbbg13/1319fb777f7fffffff55fd7f575d7f555d7ff55dff5ffd7f555d7f",
  "ddfdff5f5f7fffffff777f7f77ff7f5f5d7f77ff7f55fd7f77ff7f77ff7f75fd7f575dfff33f73fffffff3",
  "3f73fffffffbbffbf37g10/33f73fbbffbff7ff7fffffff33f73f3ff73ff3f73f3bf73f7ff77f3ff73f77f",
  "77f3ff73f33ff3d999f9ffffffd9b9ffd999f9d999f9f9f9ffdfb9f9d999f9fbbbfbg13/dddfdfbfffbff9",
  "9f9ffffffddddfdfffbfbfffffff9f9fbffffff11fbf1ffffff11f9f111f9f133fbf3f1f9ff1ff9f1fffff",
  "f9ffff95ffdf5g12/33fff33ffbf399fdf955fdf5ffffff77fff731f9f1ffffff115951ffffff117971555",
  "d55115951f179ff1f59515159f199d9d97ffd55ffffff3f595ffbfffb1f595133ff7355dd7f33fb737f7f7",
  "7ffff7113f9f3111b31ffffff11393f11f931111931f159bf1f1f3173fb33f999bf5f5f75ffffff311b313",
  "3ff331f1931g18/777f7731f9f11319f191b911g12/91991f919911f1d99f9ff9f1d5ddf5999999ffdd55f",
  "fffffb19911b3ff33fffff7919d11d5dd75f7ff77f7ff77g12/3f1d11ffffff3ffd3f3f1f113f1d11ffdf9",
  "f3f1d117f1df1ffffff7f5d5fffffff3f1d11bffffbffffff3f9d117fdd7f3fff33ffffff3ffff13f1df1"]

/-- Packed bitset 2 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask2 : Nat := sunMask% [
  "g12/bffffbg30/bfbffbg54/bg53/ddffdffdfddg31/ddffddddfffdg27/bfbg13/bfffbfffffffb7fffff",
  "fffbff7ff7ffbbg24/7g12/3g14/7g16/7g12/7fffffdfdffffffff57fdffffddfffdfdffffddg14/75f5f",
  "f7g11/7ff7ffddf7fffffffff7f7ff5ff7fffffffdffdfdg10/7g15/dfdfdfdfddffffffdfdddddfffddg1",
  "6/7g11/77g21/dfdffffffdffdf9g27/dffffffff5ffdf5g11/dg24/7bff7fffff77ffffff7fff77fffd75",
  "ffffffbffbfbg13/bbffbfffffff3fbfffffbfbg11/bg12/773bfb7fff77ffffff33ff7b77g17/3fb7ffff",
  "fff3ff9f1ffffffff7g17/7bfffffff9df5fffdffdg14/7ffd7d3fff73ffffff1ffff15fdf75ffffff7fff",
  "7fbff977ffffff9f9ffdfffffffbbg16/bffdg19/dfffddg24/bffffbg19/dg11/7b9f7fffffffbffffffd",
  "fddfffffff5dfdg12/dfbb9ddg19/3ff7ffffffff9ffdff5ff77fffffff7ff77f1f975g128/dff5fffffff",
  "b3f7ff99g10/b7bffffdbfffd5ff5ffdffdffdffdfffffffd1bffffff7ffffffff9ff7ffddf7fffffffff7",
  "f77ffff7dg249/dfdffffffff7b7g14/979fffff9fffdfff5g19/579fff7fff7g13/7ff77fffffff7ff77g",
  "25/77ffffdg11/dfddfffdddffdffdffddfdg14/dfdfff7g11/7fffff7df7g11/7ff5fd7g127/1f9ff3fff",
  "fffbffffbff9fdg10/dffbfffff5fdddfbffbfbdfddffffffff3f9dfb3fff7fffffff1g17/7fffffbff977",
  "fffffff7f9f9ffffffbf3b7ffd9ff9fffffff5fdfffff9f9fd5dffdd99g14/355979f7ff7fffffffdfff79",
  "g19/7f9fdg131/7ffffffff7fffffdfddffffffff5fdffffffffd7ff5ffdffdffffdffffffff55fdg13/7f",
  "fff5g12/7f7g15/9ffff9g17/bfffffffddddfdfdfdfffffffddfdfdg14/bffbg12/9fffdddffffdg37/7f",
  "f7fffdg10/77fffffffff5fddffdffdffdg12/77f7g14/7ff7f5fff7g11/7ff7fd7fffffffffbg11/3f7g1",
  "5/7g43/7g17/7g11/7fffff7fffffffff99f9g13/9fff9fffffff9fffffff9fdffffffffbbg15/dfdfdfbf",
  "ffbg12/dddffdg13/9g15/dg11/bg15/9g23/dfdg17/bg11/bfffffdg15/bffffffff97ddf5ffffffbf7f7",
  "ffddffdfffffff57dffdfdddd5d5df5bg17/3f5d5g19/55df7fffffff7f7f7g13/379ff5ffffffb37f7ffb",
  "fff9fffffff15fffbg12/ddg16/51f7973fff3g25/77f77bbfff7fffffffff9g27/df9fffffbfffdfdf5ff",
  "fffffffdfdfffffff5f979f7ff73fffffff5fff5f5ff7dfffffff7ff77g12/bfbff3ffffffbfff7g49/7ff",
  "f7bbffffbffffff3fff73g18/bg11/"]

/-- Packed bitset 3 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask3 : Nat := sunMask% [
  "g12/bg37/bffbg54/bg62/ddg38/dfffdg27/bfbg13/bfffbfffffffbg18/bbg37/7g52/dffffffffdffdg",
  "17/dg14/7dfdg17/7ffddg16/7ff7fffffffdffffdg26/dfdg15/dfddg35/7g30/dffffdg36/5ffff5g46/",
  "77g17/7ffffffbffbfbg35/bg11/bg12/7fbbfbg18/7g20/bffffffff3ffbf1g27/bfffffffbdfffffdffd",
  "g37/55fdf75g12/bfff77g19/bg17/bg101/bffffffffddfffffff5dg14/dffbg34/dffdff5ff77g13/3fb",
  "77g128/dff5g10/7fff9g23/dff5ffdffdg14/9g43/7g252/dfffffffffb7g14/bfbfffff9fffffff7g21/",
  "9g25/7g37/7fffffdg11/dfddffffffffdffdffddfdg14/dfdg21/7df7g145/bfbff3ffffffbffffbg18/b",
  "fffff7fffffbffbfbg12/bfbg42/bg11/bf9ffffffbffb7ffffffbg15/bf9ffdfffdddbg14/75dffdg12/d",
  "fff7dg19/7g135/7g14/dfddffffffffdfdffffffffdfff5ffdffdg13/7g21/dg62/dddfffffdfffffffdf",
  "fdg32/dfffdfdg271/bbfbg17/9g17/dffffffffbbg19/dg37/bg135/5g13/dfffdfffffff7ffffffffddf",
  "dfff7g22/dg20/5ff7g25/3g11/b3ff7g14/dffffbg12/dg17/5fffbg36/bbfff7fffffffffbg29/bfffff",
  "ffffdfff5g19/5fff9g13/dfffff5ff7g25/bfbff7ffffffbfff7g71/77g18/bg11/"]

/-- Packed bitset 4 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask4 : Nat := sunMask% [
  "g12/bg230/bg72/7g12/7g44/7fffffffdg11/dffffddg27/7fdg17/7g23/7fffffffdffffdg26/dfdfdff",
  "fddg16/ddg16/7g12/7g30/dffff9g27/dffffffff5ffff5g11/dg28/7fffff77g17/7ffffffbffbfbg14/",
  "bffbg15/bfbg24/7ffbfbfffff7ffffffbffffb7g20/bffffffff7ffff5ffffffff7g27/df7g39/dffff55",
  "fdf75g16/77ffffffffbffdfffffffbbg16/bffdg98/bfffffffffdfffffff5dg14/dg25/bff7ffffffff9",
  "ffffffff77g13/3fb77g128/dff5g14/bg23/dff5g20/1g23/df7g17/7g252/dffffffff7bg17/bfffff9f",
  "ffffffdg20/79g24/77g37/77g16/dfdfffffdfffdg23/dfdg15/7g154/bg11/bfffffffbg21/7g25/bg15",
  "/bg38/bffffffffbffbg23/bfbg24/3ffbfbg37/7fbg133/7ffffffff7fffffdfddffffffffdfdffffffff",
  "d7g13/dffffffff55fdg49/9g31/dddfdfffdg43/9fffdfdg42/7ffffffdg23/dg22/7g26/7g14/7g104/7",
  "g17/7fffffffffbbfbg13/9fff9fffffff9fffffffffdg29/dfbfffbg12/dddffdg13/bg43/dg23/dg62/9",
  "ffff5ffffffbf7ffffdfffdfffffff7ffffdfffdd5d7ff7g18/3f7dg20/ddff7g25/7ffff5ffffffb3ffff",
  "fbfff9fffffff9ffffbg30/57g39/bbfff7g37/dfdfffffffffdfffdfffffffffdfdfffffffdfffdg13/df",
  "ffffdg28/bfbff7ffffffbg53/7fffffbg35/bg11/"]

/-- Packed bitset 5 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask5 : Nat := sunMask% [
  "g204/ddffddg33/bg28/7g56/7g44/7fffffffdfffffffff7fdfffffdfffffdg21/7fdg17/7fffff7g17/7",
  "fffffffdffffdg26/dfdfdfffddg16/ddg29/7g30/dffdf9g27/dffffffff5ffff5g11/dg24/7bff7fffff",
  "77g17/7g26/bffbg15/bfbg24/7f3bfbg12/3ffffb7g20/bffffffff7ffff5ffffffff7g17/7fffffffffd",
  "f5g24/dg14/5ffff55fdf75g16/77ffffffffbffdfffffffbbg108/dfffffffffbffffffdffdg23/dg37/9",
  "ffffffff77g13/3fb77g128/dff5ffffffff3fffffbg11/7bfffffbffff5ff5ffffffffdg11/1bg22/df7g",
  "17/7g250/dfdffffffff7bg16/79fffffbfffdfffdg20/79g24/77g37/77ffffdg13/dfffffffffdffdg20",
  "/dfdg15/7ffffffdf7g14/7ff7g127/1fdfffffffffbfffffff9fdg19/5fdfdfffffffdfddg10/9dg14/3g",
  "23/bffbg11/9fdffffffbffbfffdfff9fffffffffdfffffbf9fdg22/3df9f9g12/dffff9g19/7fbg133/7f",
  "fffffff7fffffdfddg19/d7g22/55fdg49/9g31/dddfdfffdg27/bg15/9fffdfdg42/7ffffffdg23/dg22/",
  "7g26/7g14/7ff7g129/bbfbg13/9fff9g15/bfdg29/dg37/bg15/dg53/dg35/dg24/9fddf5ffffffbf7fff",
  "fddffdffffffff7fffdfffdd5d5ff7g18/bf5dg20/5ddg27/7fdff5fffffff77g17/5fffbg30/55g39/bbf",
  "ff7fffffffffdg29/bfffffbfffdfffdfffffffffdfdfffffffdf9f9g13/dfffdfdfffdg24/bfbff7fffff",
  "fbg95/bg11/"]

/-- Packed bitset 6 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask6 : Nat := sunMask% [
  "g12/7ffd77g14/5dffffffff7f5ff7ffdddf7f5f57g30/7ffdff7fff7g10/d7fff5dg17/dg17/dg15/dfdd",
  "g31/ddfddddffdfdg21/dg135/57f7ff5ff5dfffffffdffdg11/dfffffddffff5ffffffff77f5g14/5ff7d",
  "fdff7fffff7ffffffff5ff7dffffffdfdffdg14/5g15/dfdfffffffffdfdffddffff5g26/dff7g23/dffff",
  "ff9fd9f9g25/9ddffffffffddffddffffffdfddfdffffffbffbg14/9bfdffdfdffdbbfbfbffffffbff9f9f",
  "fdbg14/77ff7ffbbffbfffffffbfbfffffbfbffffffbffffb7fff77ffffff333b7bg13/3bf7b77ffffb3fb",
  "7bf77ff7f3fb7g12/dfffffffffdffffdffdg18/dfdfffdffdfddfddfdfffffffffdg14/dfdffddfddfdg1",
  "5/dfdffddg124/b9fffffffff13df5f55fd5fffffff37g11/5ff5ff99ddg31/1fddff7fdf5f3fffff77fff",
  "f1f9f5f31fffdg11/31f9f5f1ff55fffffffdf9df9fffdg13/5fffd5ffffff33fb7g19/7fffff33fb7ffff",
  "fffb7f975fbffffffdff5fffffff13f7ff33ff7fffffff15bdfffdbdff75f55ffdfddff5f55fffffff31bg",
  "15/19f5ff5df7ff7fffff77f77ffff7df71g123/1ff9f7ffffff11f9g15/1f9ff9ffffbffffff9ffff9fff",
  "df5ffffffbbf9g20/5ffdf733fffb77fffff3fbf3f3f9fffffdf5ffffffff797ffffff7fffffff979fffff",
  "bdff57f55ffb9ddff7f77fffffff339g21/7ff77f3ff7ff77f77fffffff339fffffdfffffffff57d7ff55g",
  "10/d5dfffffffffdffdffddfdg15/ddg15/7fffff7df7g11/7ff5ff7fff5dg122/1f9ff3ffffff99f9fb79",
  "9f5ffffffffdfddfffdfff5fdf5ffdddff7fff77ffffff339dfbg12/3fbf73ffffff3ffb7b7fffffbff9fb",
  "fb9fff3ff9f9ffffff3979ff711ff9fffffff1f9ffffdffbffffffdd99g14/337bfbg12/9f9df9ffffff73",
  "fbfffffffff1f9f9f319g127/7ffffff7f7ff5775fd7g18/757fdfffdffd7fdffdfffffff77g33/7ffff7f",
  "ffffff75fff3ffbfbffffffdffdfd7fffd9fffffff75ddfdfdfdfffffffdffdfdg12/bf3ffbg12/1fbddd5",
  "fddfd3bfbg15/31bg20/775f7ffffffff55fffdfffff55df7fddfdff7f5f7fffffff777f7g14/7ff7f5fff",
  "7f77ff7f7fff7ff5fd7ff77g125/9df9fffffff9fdfff9fff9fffffff9fdffdffffffddffdg20/dffdg29/",
  "bfffffff9fdfbfffffffffbf9fffffffdfffdfdfffdfffffffdfbfffffbfbg11/bfffffdg25/dfffbfdfff",
  "dg13/dfbf9ffffff9fddf9ffffff397d79755f7dfffffff57fffffffdb755ffd9dddd9g12/bf5d5g19/55d",
  "dg18/7bf3fdff1f9ff1ffffff557dg15/15dff9fdffbfffffffdffff5f5f75fffffff75f79g31/77f77b9f",
  "df1f75fff9ff9g15/bg11/bfbff9ffbfffffffd9ffff9fffdfdffffffbbf9f9g15/dfddffdfdg24/bfbff3",
  "ffffff3fff7f7fff73g18/7g11/7fff7g11/7bg12/7fbf73ffffffbfff7bffffffbffffbffffff"]

/-- Packed bitset 7 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask7 : Nat := sunMask% [
  "g17/7g24/7ffff7g64/7g91/ddfdddg164/7fffffffdg11/dg11/dg21/7fdg41/7fffffffdffffdg30/dfd",
  "g15/dg34/7g30/dffdf9g27/dffffffffdffffdg11/dg25/bg22/bffbfbg25/bfffbfffffffffbfffffbfb",
  "g24/733bfbg13/3ff7f77g17/3fb7g12/dg36/dg26/dg14/dffffddffffdg157/33ff7fffffdffffffff7g",
  "11/5ffdg37/9fffff7fff7fffffff77ffff3fff7ffffffdg32/ddg55/7g21/7g12/5ffffffff3g17/5bfff",
  "fdbffff5g11/dg12/bg22/dg11/7f77ffff7g130/9g29/9fffffffbg15/dfffffffffbf9g39/bfbfbg11/5",
  "ffffffff7g17/7g10/dfffdg19/b3g26/7g10/77g25/77ffffdg12/ddfffffffffdffdg22/dg15/7fffff7",
  "dg147/1g11/bffbffffffdg21/dfdg21/9dg14/3g17/7fffffbffbg11/9fdffffffbbfbfff9fff9fffffff",
  "ff9g32/3bfbfbg12/dffdf9g19/3fbfbg131/7ffffffff7ff7ffffdg20/57g11/dffdfffffff77g33/7fff",
  "f7g12/bffffbg17/bffffffffdddfdfdfdg43/9ffddddffffdg56/7g10/7dg22/77g37/7ff7ff7g132/9g1",
  "3/9fff9g12/dg34/dg37/bfffbfffffffffbf9g27/bg25/dg29/bg21/bfbffffff9ffdfdffffffbf7ffffd",
  "fffdffffffff7fffffffdf755ffdg18/bf5dg20/55dg27/3ffff1fffffff77g17/5fffbfdffbg25/75g35/",
  "7ff7bffff3fffffffff9g15/bg13/bfffffbfffffffdfffffffffdfdfffffffbf9fdg15/dfdfffffdg24/b",
  "ffff3ffffffbg10/bg18/7g28/bg36/bffffbffffff"]

/-- Packed bitset 8 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask8 : Nat := sunMask% [
  "fffffffd7d55b1b95539bf513139517fb9d1bff951757fd53f3951317d71313d5f3ff95f7fff55fffffff9",
  "b9f9757d55b33971313b513fff7bffffff9d39719dbb51ffffffb99f71993d71fffbf3991951991b51f999",
  "df995d59ffffff9f19519ff95fffffffd91951dd5d559f9d799f1951bbfb7bffffff1f197f9f195f9f99df",
  "bfdf5f3f395f5f19df9f9f7f3f3b7f1f195f1f5d5f3f1d5f9fff5f3ff95fffffff7f3bffdfdddf9f197f1f",
  "195f3fff7g127/151ff1d5dfd59199d5399fd11119d15f1bd19119d1391bdf9999f9315dd3511dd1ffffff",
  "7ffddfffffff5119d1ffffff9319f9191bd133fbf3ffffff1df97195f95f91f955ffffff91f951fffdf191",
  "f9f111fb5119f97111fd5173fff7ffffff1ffb51ffffff73fb7fd5fd579bf9f915f95137fbf3ffffff5519",
  "719d9dd991fd55f99f515119535f39f1f11951ffffff151d51b9ddddffffff5519f11ffd51ffffff511951",
  "555d5f93197311595173fb77ffffff75ff75fffffff55d75ffffff555f755f7df5d55d75d55f75555d7755",
  "5d755d5d75d5dd7d5ffdf5ffffff555d75555d77df5d75555d7577ff77ffffff151d719d9bdff119d53bbf",
  "73311951df19d1f1995f333b771119d1515d51115d51f5197f1ff951ffffff511951777f7793197f9999f9",
  "77ff77ffffff151f73f5ff75b11ff53b9f71111f715f3ff1fffffff19f71575f751f5f71999ff9ffffff3f",
  "ff7fffffffd9fff9575f75931f71111f7f33ff73ffffff1519fff5395f9999df399f5f333b7fdf99dg20/1",
  "5dff311d5f373b7f3ffb7fffffff51595f555fff93197f15195f33fb7fffffffff19f1ff1951ff3955ffbf",
  "f3ff1f51ff19d1ff1951ff5b51ff1951ff5d53ff5d55fffffffff951g14/5d55ff5d75ff5d75fffb7bg126",
  "/15397597397191b97539ff7f3b3f735f39f1913f71ff3b7519397199fdf911bd711539f1fffd79g12/557",
  "df7933d71113d7f7bfbf3ffffff551975b51975bf1b753f9f751519f55f19f59d19759d9bfdffffff9f5d7",
  "5373ff71519751ff975g12/57fdf79f1d7515f97577fb77ffffff159971d5fdf591195f3d9fd3f119515f1",
  "9d1dddddf999bdf11195ff3ff73bbbffb1f197f1ff951ffffff777ff7555d57f3197131195133fb73g126/",
  "17df7f9f995f93f95f3b9f5f93995f5f9bdff3f95f13db5f33bbff93dd7f139d5fff99ff1ff95fffffff73",
  "bbffffffff9b997f13995f3bfb7fffffff35f9f595f9ff91f9f539fff111f9fffff9f5f1f9ff51fbf111f9",
  "f1fbfff319fdf11df9f13ff9f1ffffff5ff9f1f5fdf593f9ff99fff933fbf3g12/97f951bb19553bff71ff",
  "ffff7f3bf3931951333b73131f51935f51131d511719511ff95g13/575d55df5d771319ff33fb73fffffff",
  "55f75dd5f5fd55f557fdf55fddfddff7ff7f7ff77555f55555f75555ff7ffffffd55f55dffff5g19/75f75",
  "d55f5577ff77ffffff9d9bf99dddd99999ddbb9fd9bbbffbdfdddddddfdf9fbbdbdffdddfbddf9b9ffd99d",
  "99d99ff9f9ffffffd99dd9ddddfd9b99ff9ff9d9bffbfbfffffff77f73f55d71f55df5f9df75f15d71ff5d",
  "f9fddff9f15f71f15d71f15d71f9fff3f77f73fffd71g14/5f75f35d71ff5d71f3ff73g126/1719f9d55df",
  "fffffffb99ff9333bfb5f19f9f119f9ffffff1139f9f15df9131dfd55f9f91ff9fbffffff5319f9555dfdf",
  "399f91119f933fbfbg126/951d71fd1d51991d557b9f55111d517f3ff3999dd9111f51333f7fffffff111f",
  "51951d7f3ffd79ffffff559d51555d55f31d7fffffff33ff73ffffff151d71971d5ff15d5539ff51d11f51",
  "5f1dd1f37f7311ffd1555d55135d51555d55155f7f1ffd51g12/777f77ffffff1f1d513bfff3ffffff9d99",
  "ff9f99f99999fdf99ff9999dfbdf99f999d9f9b99bf99999f999ddf9bbbffb9d99f99ff9f9fffffffdddfd",
  "ddddfd9bbdf999fbfbbbfffbffffffbf3f73bf3b73bf3b773fbf73bfbffb7f3bf3bf3b733f3b7bffffff3f",
  "7f733f3f733ffb733fff73ffffff7f3f73ff7f77bf3f73ff3bf33ffb7bffffff"]

/-- Packed bitset 9 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask9 : Nat := sunMask% [
  "fffffff57d55b1395539bf513139517f39d1bff951757f553f3951317d71313d5f3ff95f7fff55fffffff9",
  "b9f9757d55b33971313b513fff73ffffff9d39719d3b51ffffffb99f71993971fffbf3991951991b51f999",
  "df995d51ffffff9f19519ff95fffffffd91951dd5d559b19719f1951bbfb73ffffff1f197f9f195f9f99df",
  "3f9f5f1f395f5f19df9f1f7f3f3b7f1f195f1f5d5f1f1d5f1fff5f3ff95fffffff7f3bffdfdddf9f197f1f",
  "195f3fff7g127/151ff1d55fd59119d5399fd11119d15f1bd19119d1111bdf9999f9115dd3111dd1ffffff",
  "7ffddfffffff5119d1ffffff9319f1111bd133fbf3ffffff15f97195f95f91f955ffffff11f951fff9f191",
  "f9f111fb5111f97111fd5133ff73ffffff1ffb51ffffff73fb7f55fd579bf9f911f95133fbf3ffffff1519",
  "719d99d991f955f99f511119535f39f1f11951ffffff11195199ddd9ffffff1519f11ff951ffffff511951",
  "555d5f93197311195133fb73ffffff55ff75fffffff55d75ffffff555f755f7df5d55d75555f75555d7755",
  "5d75555d75555d755ffdf5ffffff555d75555d77d75d75555d7577ff77ffffff1519719d9bdbf119553bbf",
  "731119515f19d1f1195f333b73111951115d51111d51f5197f1ff951ffffff511951777f7793197f9999f9",
  "77ff77ffffff151f73f5ff75911ff53b9f71111f715f3ff1fffffff11f71575f751f5f71999ff9ffffff3f",
  "ff7fffffffd9fff9575f75931f71111f7f33ff73ffffff15197ff5395f9999df399f5f333b7fdf99dg20/1",
  "5d7f311d5f373b7f3ffb7fffffff51195f555fff93197f11195f33fb7fffffffff1971ff1951ff3955ffbf",
  "f3ff1f51ff19d1ff1951ff1b51ff1951ff5d53ff1d51fffffffff951g14/5d55ff5d75ff5d75fffb73g126",
  "/15397197397191397539ff7f333b735f39f1913f71ff3b7111397199fdf9113d71153971fff971g12/557",
  "d7793397111397f33fbf3ffffff1519759519759f1b753f9f751519f55f19f59519759d9bfdffffff1f5d7",
  "5373f771519751ff975g12/57fdf797197515f97537fb77ffffff151971d5fdf591195f399f53f119515f1",
  "9d1dddddf999bdf11195ff3ff73bbbffb1f197f1ff951ffffff777ff7555d57f3197131195133fb73g126/",
  "179f7f97995f93f95f3b9f5f13995f5f9bdff3b95f139b5f33bbff13dd7f139d5ff799ff1ff95fffffff73",
  "bbffffffff93997f13995f33fb7fffffff15f9f195f9ff91f9f539fff111f9ff5ff9f1f1f9ff11fbf111f9",
  "f1f3fff311fdf115f9f13ff9f1ffffff5ff9f1f5fdf593f9ff99fff933fbf3g12/97f9519319553bff71ff",
  "ffff7f3bf3931951333b73131f51135f51131d511719511ff95g13/575d55d75d771319ff33fb73fffffff",
  "55f75d55f5fd55f557fdf55fddfdd7f7ff7f77f77555f55555f75555ff7ffffff555f555ffff5g19/75f75",
  "555f5577ff77ffffff9d9bf99d99d99999ddbb9fd9bbbbfbdfdddddddfdf9fbbdbdffdddfbddf9b9ffd99d",
  "99d99ff9f9ffffffd999d9ddddfd9b99ff9ff9d9bffbfbfffffff77f73f55d71f15df5f9df71f15d71ff5d",
  "f1f9dff9f15f71f15d71f15d71f1ff73f77f73fffd71g14/5f75f35d71ff5d71f3ff73g126/1719f9d55df",
  "fffffff399ff9333bfb5f19f9f119f9ffffff1139f9f15df9131df915f9f91ff9fbffffff5319f9555dfdf",
  "319f91119f933fbfbg126/151d71f51d51911d553b9f51111d517f3ff3999dd9111f51333f7fffffff111f",
  "51151d7f3ffd71ffffff511d51555d55f31d7fffffff33ff73ffffff151d71971d5ff11d5539ff51111f51",
  "5f1dd1f33f7311ff51555d55135d51555d55151f7f1ffd51g12/777f77ffffff1f1d5133fff3ffffff9d99",
  "ff9f99f99999fdb99ff99999fbdf99f99999f9999bf99999f999ddf9bbbffb9d99f99ff9f9fffffffdddfd",
  "ddddfd9bb9f999fbfbbbfffbffffff3f3b73bf3b73bf3b773fbf73bfbffb7f3bf3bf3b733f3b73ffffff3f",
  "7f733f3f733ffb733ffb73ffffff7f3f73ff7f77bf3f73ff3b733ffb73ffffff"]

/-- Packed bitset 10 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask10 : Nat := sunMask% [
  "g12/b5fff77dbff335bf5bg12/75fff7ffffff75ff7ff7bf5f3g23/7dfff7f7ff7bf5fff7bfff7g12/5g18",
  "/ddfff5fffffffdff5g17/5g11/ddg12/ddfd5dffffffdffd7ddffd55g252/dffff9ffffffdfd9ff7fdfdf",
  "7f5fd15fdfdfdf5bd3g12/7ffddfffffd1g18/7ffff3ffffffdffff95f5fd7fffbf3ffffff9ffff9bffbff",
  "9bf9fdffffffdffdddfffdff9bfbfb9bfbd9ffffffdffffffbg23/bffffdfffffdbf9f9fffdfdbffbfbg12",
  "/bfbffff5fdfdfb9ff1733bf35ff9fff35b5bg13/ddddfffffff773bfbg12/519d5955ddfffbfbfb555d55",
  "f3fb77ffffff7ffff5g11/5ffffffdffffdg12/dfff7fffffff7fff7fffff75fffdg14/5ffd755ffdf7dff",
  "f7ddfff75ffff77fffffff7fdf1ffbbfff199f5fffff7f3bbf3fffbfff1dbfff3bff7fffffff7fffff7dff",
  "9f799g15/1ddf1f7fff7f3fdfffdddfdf7fff7ffffff37fff7ffff7ff11fff7fdff5319f777f7g11/9f75f",
  "fffff7f5f7fffdg22/9fffd77fff5f3ff7d755f7fb3ff77ffffff17fffffffb7f99f9ff79ff5f33fbffdff",
  "9dg26/3ff7f3ffbg20/55ffffd3f97f75fd5fb7fb7g12/5ff3b7fff3bfdffbff3ff5f51ff5bdfff5bffff5",
  "b55g10/5fff5f55g26/dff5ffff7dff5f75ffff7bg126/b7f9f5bffb7f91f9f5fffffffbff73fff9ff91ff",
  "73g12/ddfdfff7ff75b7f9g20/dffdf7d3ff79d5fd7ffbfbf3fffffff7fff5ffbfffff7fffffff75f53ff5",
  "ff7ffffdff7ffdbffdffffffff7f7ff73ff7f73g22/7fff7ffff7fffff75f7ff77fffffffffdfffffffff7",
  "7ffffddfffffddff7f5ffffddffffdg24/5dg14/77ffff77ddfff7fdff75fdg134/1fffffbfbbff93f9ff7",
  "b9fff939f5f5ffbdff3ff7ff7df5ffffffff7ff7ff3bf5fff99g14/7fbfffffffffdbf97f5fddffbbg10/3",
  "7f9fffffbffb1f9ff7bffff11f9fffff9fff1fbfffdfbg15/bffff3ff9g14/5ffdfffffdffd3f9ffddffff",
  "f3fbg14/bffbfffffffdfffff1ffffff7f7bff93fff3333bf3ffffffd75fffff1ff33f3bg20/57dffddg31",
  "/7f7fdf5ff57fdfd7ffffddg10/775f7f5fffffffff5g11/5fddg32/5f75ffff7fffffff9ffbf9ffffffdd",
  "ddfdffffd9ffffffdfdddfdddfdg20/bffd9bfbbfbg12/df9dfdddddfddbf9g39/ddf75f55d75ff5ffffdf",
  "ffff5df75ffffffff5f7ffffff7f77g26/5f7ff7ffffd75f7ff77g126/77f9f9ff7g10/99ff9733bfb5ff9",
  "fff15bfbg19/3fffd77fdfdg12/73bfff55fdfdf3f9f9555dfdf3fbfbg126/97fdf1ff3fffb91df57fdff5",
  "511dd1ff7ffff9fffb311fd1g13/31fd1b71dg20/55ddf5g24/57fdf5ff3f7ff55df57bff71f1ff715f5ff",
  "ff37ffbg12/57df7ff75f75ff5g35/5df5bbfff3ffffffdffdffffffff99f9fdf9fffdfffdfffffbffdbfb",
  "ffb9fbfdfffffffffdfffbg23/dfdfdg12/ddffffbbg10/bfffffbfbb7fbffbf77fff77bfbffbfffbfffff",
  "fff3fbb7bffffff7fff7fffffff3ffbfbg23/7ffff7bffffffbffb7fffffff"]

/-- Packed bitset 11 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask11 : Nat := sunMask% [
  "g13/5fff7g25/7fff7g10/7fffffdg26/dfffff7ff7g24/5g52/5g26/dfd5g11/7ffffff7g252/dffffdg1",
  "2/7g17/dfdfdg13/7fffdfffffd5g36/7g17/9ffff9ffffff9bf9fdg25/bfbfbffffffdg35/dffffffbfbf",
  "bg31/5fdfffffff1g14/dbfbg14/dfdfffffff777bfbg12/5ddd5d55ddfffbfbfbg18/7ffff5g40/7fffff",
  "ff7fff7fffff75fffdg20/5ffdffffff7fffff77g145/13g29/bg17/dg22/9fffff7fffff3fffff77g15/d",
  "g11/99f9ff7fff5g41/7f3ffbg20/77fffff3fb7ff7ff7g18/5ffffffff3ffffffff7g14/dbffff7b7g11/",
  "5fff5f5g27/dfffffff7g139/bff9f5ffffff95f9g20/9ffffbg22/75bff9g23/dfff7ff7ff7ff7g18/5ff",
  "ffffff7fffffff75g32/7f7fff3ff7f77g22/7ffffffff7ffffff7g15/dg10/7g53/ddg22/ddg146/1g11/",
  "9ff9ff7g39/7fffbf5fffd9g14/7fbg13/7g19/3ff9ffffffffb1f9g29/bg20/bffbg17/dfffffdfff3fbg",
  "43/9g18/7b3ff3ffffffff5fffff1ff33f7bg20/5fdg39/dffff57fffd7g18/7g27/ddg35/7g154/7g20/7",
  "ff7fffffffff5f7ffffffff77g28/7ff7fffff7g136/dg93/bg142/bffdf9ffffffb93df5fffff5g18/733",
  "ff3g14/1fd1bf5dg20/55ddg39/57dg25/bg12/5fdf7fffdffdg38/7ff7g12/dffdffffffff9bf9fdg18/d",
  "ffbg47/dfdg30/bg11/bffbf77fff77g18/7fbbfbffffff7fff7g10/bfbg28/7bg18/"]

/-- Packed bitset 12 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask12 : Nat := sunMask% [
  "g125/5g52/7g25/ddfd5dg270/dffffdg26/dfdfdfdfdg17/dffffff5g23/7g30/9ffff9ffffffdffdfdg1",
  "5/dffffffffdbfbd9g37/bg47/dfdfdfbfff9fffffffffdffffdbfbg14/ddg10/bbfbg12/d99df9dddg27/",
  "7ffff5g11/7g24/dfff7fffffff7fff7ffffff5fffdg14/5ffff55ffff7g29/9fffffff9bg28/bbg20/9g1",
  "9/9dffdg43/13g17/7g11/9f7g38/9g34/dg12/dfdfffdffdg10/ddg29/7g60/5ffffffffbg17/5bdfffdb",
  "ffff5b5g11/5fff7f55g26/dg147/bffbg29/bffbffffbg24/bffbg55/5ffffffff7ffffffffdffffffff7",
  "g10/dbffdffffffff7f7fff3ff7ff3g26/7g37/77g17/7g52/7g154/1g11/9ff9g28/df5g17/5fff9dg14/",
  "7fbg33/3ff9ffffffffb1f9fffbg13/9fffffbfffdfbg20/3ff9g14/dffdg49/dfffff9g12/dffffb7f3ff",
  "3ffffffdf7fffff3ff37f3g21/5ffffdg36/df7ff5ffffdg19/5g25/5fdg212/7df7g11/7ffffffff7g177",
  "/bg13/9fff9fffffffffdg31/dfffffdg168/9ffdf1ffffffb93df5fffffdg17/b711ff1g14/3ff1bf5dg2",
  "0/5ddg27/7ffdf5fffffff57dg16/5ffffffffbg12/5fdf7fffffffff5g54/dg15/9fffdfffffffffbffff",
  "fbfffdfffdfffffffffdg27/dfdfdg30/bg11/bffff7g24/7fbbfbffffff7fff7fffffff7ffbfbg48/"]

/-- Packed bitset 13 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask13 : Nat := sunMask% [
  "g20/bffbg34/7g41/7g24/5g18/ddfffdg10/dg17/5g11/ddg293/dg20/7fd5ffdfdfdfdfdg17/dfffffd5",
  "g59/dg18/dffdddfffdg12/ddffffffdg190/5g18/dffffdg12/dfff7fffffff7fff7fffff75fffdg14/5f",
  "fd755ffdffffff7g20/7fdf1ffbg20/7fffbg10/bg16/7dff9f7dg16/bdffdg31/7ffffffff7fffffffffd",
  "ffffddfffff7g11/9f7fffffff7f5f7g26/bffff7g39/7ffffffffdg13/ddg26/7ff7g25/dfffffffff7g2",
  "4/5ffbb7fffffffffbfffff5fddff5bdffffbffff5f5g11/5fffff5g27/dg148/7fbffbffb7g22/bffbg63",
  "/7g24/5g17/dff7ff5ff7g11/bffdffffffff7f7fff3ff7g34/7g51/7g35/7g16/7g160/bfbg11/9fffffd",
  "fdg15/dfdg17/5fffddg14/7fbg13/7g22/9fffffbfffffffffbffff5dfdfffff9fffffbfffdg17/bfffff",
  "ffdg14/7ffdg41/bg13/9g18/7f3ff3ffffffdfffffff3ff3g24/5g39/7g18/dg12/5g28/dg188/dfffffd",
  "g17/df7g11/7g184/bfbg13/9dff9fffffffff9fffffbg25/dfffdfdg13/bbffffffdfffffffbg141/df9g",
  "14/dffdddddddg12/3f1fd1g13/31fd1ff5dg20/5fddg45/bfff9fdfff5ff5g21/5fdf7fffffffff5g54/d",
  "g15/9fffdfffdfffffbfffffbfffdfffdg39/dfdg38/bbg32/3fbf7fffffff7fff7fffffff7g33/7g19/"]

/-- Packed bitset 14 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask14 : Nat := sunMask% [
  "g25/dffdg26/5ff7fffffdg32/7fffff5fff7g17/5g18/ddfffdg28/5g11/ddg24/dffffddffdd5g252/df",
  "fff9g18/7f7fd15fdfffdfdbfbg12/7fffffffffd1g23/bffffffdffff97fffdg141/bg14/9fbbbfbdff9f",
  "fffdg16/ddg27/db9df9dffdfffbfffbddfdddg17/7g18/dg21/7fffffff7fff7fffff77fffdg20/5ffdg1",
  "2/77g15/df1ffbbg15/bbbf3fffbfffffbfffbbff7fffffff7ffffffdffdf7ddg15/bdffdfffffff3fffff",
  "dddfdg12/bg23/b99fff7f7g11/bf7fffffff7f5fffffdg22/bg11/3ffff755f7g13/bg23/b3fffffffddg",
  "29/7g32/7fffff5fd5g18/5g17/bffdfd9ffdbdffffbfffffb7g11/5fffff5g27/dg147/bff9f5bffbg19/",
  "7fff9ff97fff3g12/dfffffffff75f7fdg23/dffd7ffffd7fd7g18/5g17/df57ff5ff7ffffdg18/7f7fff7",
  "ff7g41/5g42/7f7g57/7g11/7g137/9fffffbffbg15/7ffdf5ffbfff3g17/7ff7fffff5ffffdg14/7g11/d",
  "bffff7g20/dfffffbg14/71f9fffff9fff1fbfffffbg23/dg14/7ffdfffffffff3fffffdg25/bg13/9ffff",
  "ff7f7bg10/3bf3ffffffff5fffff1ff3g24/5fdfffdg52/dg11/7g29/dg35/dg155/dfdddf7ffdffffdfff",
  "ffffff7g10/7ffffff7g39/d7dg156/733fff5ffdfff15g27/77fdg14/73bg10/3ffff555g135/bffdf9g1",
  "8/511dd1fffffff9ffffff3ff3g14/1fd1f75dg20/5g152/dg19/dfffdfffffbfffbfbg47/dfdg13/dg16/",
  "bfffffbfbbg14/bfbffffffbffffffffbfbb7fffffff7fff7fffffff7g53/"]

/-- Packed bitset 15 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask15 : Nat := sunMask% [
  "g12/bbbffffbfffb7fff777g23/7fff77ffffffbfffff7fff77g47/5g18/dfff75ffffffdfffdfddg15/df",
  "ffffffffdfdg16/77g32/3bffffbb7g15/7f7fff7g23/7f7g17/7fffffffffbg153/df5ff5g16/dfff5df5",
  "ffdfdfdfdfddg16/dffffff5g10/dg12/7g30/dffdf9bffbffd7fdf5ffffffdffd7dfffdffffffff1ffbf1",
  "ffffff1ffff9f7fff7ffffff9ffff9ffffff73ff7fffff77g13/7fff7fffffffff9f1ffbffffffdf5ff9ff",
  "9ff7ff7ff7dffffd9f9g14/ddfdffffffff3bfbfffff5ffffffffbff3ff5g18/bffffffff7ffff5fffffff",
  "f7df5g12/7f7fffffffffdf5f7fffffff7f7f77fffff5ffddg14/5fddf55fdf77g16/77ffffff773df5ffb",
  "ffff119ffffffff7d5d5ffff9dfffffff7b3f7fffffff7fff7ff57fd9ffffff5ffff5ffffffd9ddddff7f7",
  "g17/77fffffff7g11/99ff5ffdffdfddf7g15/9f7dffffffffdf7ffffffdg10/7ffffffff9fffdffdf75g1",
  "3/3ff77ffffffdfffffffff7ffdfdfffdffdg10/ddg26/5ff7g20/7ff7fdg18/7ff7fffffffff5ff5ff7b7",
  "fffbbfdffbfffff5f55ff5bdfffdbdfffdb57ffffffff5f57ff7f55g26/5f7g17/7g249/7dfdfffb7fff7b",
  "f5fffffdff7ff5ff79fffff9ffffbffdffffffff7f77ff3ff7g11/5g17/7g15/bf7g11/7fffffff77g17/7",
  "g25/77ffffffff7g16/7fff7g150/1fdfffffbbff9ff9ffffbfffffdf5ffffbffffffff5fdf5fffffff9fd",
  "dffffff5fff9dff5fff5fffffff7fbg21/bg11/37f9fffffbffb1f9fffdffff7dfdfffff9fffffbfff9fbg",
  "15/bffff3df9g14/5ffdg21/3fbg17/bffffbbfdfffff9g12/dffbf97f3bfbffffffdf7ff9ff7ff37f3ffd",
  "5g17/5f7ff5g26/7ff7ff7f7fdfdffdffdfddffdfddff7fffffffff5dg10/df7ff7fffffff55fddfffff5g",
  "42/9ffbf9ffffffddddfdfffff9ffffffffdddfdfdfdg18/bf9ffdfbfbffb9g11/d99ddddffffdg37/7ddf",
  "fffdfffffdf7g15/df7g11/7ffffffff7g24/df7g14/7g130/bfbbfbg13/9fff9fffffffffbfffff9fdg14",
  "/dff9fffffdfdfdfd9ffffbg12/dddffdg12/bbfffbg126/975df1ffffff9f3ff5ffdffddddddd7f7fffdf",
  "dfd9191fd3g18/bf5dg20/5ddg16/bg10/775df5ffbffff15df5fbfff9dfff777f5ffffffffbf9fff1ffff",
  "ff1f5d75fffffffd5fff3ffff1g30/bbfff3fffffffffdfffffffffdfdfffdfffdfffdfffffdfffffffdfd",
  "fffdfffffffffdfdfffffffdfffdfffffdfffffffdfdfdg30/bf3ff7ffbb7fbf3ff7g14/7fffffffff3f3b",
  "7fffffff7f7f77ffffff3ffbffbg35/bffb7fffffff"]

/-- Packed bitset 16 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask16 : Nat := sunMask% [
  "g125/dg30/dfffdg82/bg28/7g207/dffffdg16/dfffffffffdfdfdfdfdg17/dffffff5g23/7g30/dffdf9",
  "ffffffdffdfdg15/dffffffff5ffbf1g11/df7fff7g18/73ff7ffffff7g17/7g21/df5ff9ff9fffffffffd",
  "ffffdbfbg14/ddfdffffffff3bfbfffff5g11/bffdg18/bffffffff7ffff5fffffffffdf5g24/dg22/5fff",
  "dg14/5ffff55fff77g16/77g11/dfffffff9bg28/bbg19/d9ffffffdffffdffffffd9ffddg43/9fff5ffdf",
  "fdg20/bffdg37/9ffffffff77g13/3ff77ffffffdg12/dfdg17/ddg26/dff7g25/dg21/7g12/5ffffffffb",
  "fffffbg11/5bffffdbffffdbf7g14/7f75g26/df7g17/7g252/dffffffff7ffffffffdffffffff7g11/bff",
  "dg14/3ff7g11/5g17/7g17/7g19/77g70/7g154/3g11/9ff9ffffbg23/dfdfffffffdfddffffff5fff9dff",
  "7g11/7g23/bg11/37f9ffffffffb1f9fffdg13/9fffffbfffdfbg15/bffff3df9g14/dg24/3fbg140/dfff",
  "fdffdfddg18/5g24/55fddfffffdg42/9ffff9ffffffddfdfdfffff9ffffffffdddfdfdfdg20/dffdfffbf",
  "fbg12/dfffdddffffdg39/dffffdg23/dg49/7g148/bfbg13/9fff9g15/bg25/dfdfdfddffffbg31/bfffb",
  "g126/97fdf5ffffff9f3ff5ffdffdffffffff7fffdfdfdf591ff7g18/bf5dg20/5ddg27/77fdf5fffffff5",
  "7dfffbfff9ffffffff5g10/bfff3g20/5fff3ffff1g30/bffff3fffffffffdg15/dg13/dfffffffffdfffd",
  "fffffffffdfdg17/dfffffffdfffdg30/bg11/bg31/bg27/bg35/bg11/"]

/-- Packed bitset 17 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask17 : Nat := sunMask% [
  "g12/bbfffffbfffbg132/dfffdfddg79/bg54/7g17/7g195/dg32/7g23/7g35/bffffffdffdf7g15/dffff",
  "ffff1ffbf3g11/bfffff7ffffff9ffffbfffffffbff7fffff77g17/7fffffffffbfbfffffffffdffff9ffb",
  "fffffffffdfffff9fbg15/dg11/bfbfffff7g14/dg41/7df7g14/7fffffffffdf5fffffffff7fff77fffff",
  "7g18/dffff75fdf77g16/77ffffffffbg10/17g19/dfffffff7b3fffffffff7fff7fff7fdfffffff5ffff7",
  "ffffffd9ffdfffff7g17/77fffffff7g11/bfff7g26/bg13/7g17/7ffffffffbffffffff77g13/3ff77g12",
  "8/dg17/bg11/7bfffffbffffdbf7g10/7fff7f77g26/df7g17/7g261/7bf7g14/7bfffffdg18/77ff7ff7g",
  "29/7g15/bf7g19/77g53/7g16/7g156/dfffffffff9ffdffffbg21/5fdfffffffffdffdffffff5fff9dff7",
  "fff5g31/bg12/7fbffffffffb1fbfffdg19/bfff9fbg15/bffff3dfbg14/dg24/3fbg23/bg23/bff7fbbg1",
  "9/77g23/7g41/dfffffffdfdg19/5dg10/dg12/55fdg61/ddfdg16/dddfdfffdg27/bg15/d9ffdfdg42/7f",
  "dffffdg23/dg13/7ffffffff7g24/df7g14/7g132/bbfbg13/9fffbg43/dfdff9ffffbg12/dddg16/bg131",
  "/7g10/9f7g17/7fffdfffdf1f3ff7g18/bf7dg20/ddg29/7g11/1fdfffbfffbffffffff7g10/9fff3g19/d",
  "7g39/bffff7g39/dfffffffffdg23/dg17/dg36/bfffffffffbg59/bg35/bg11/"]

/-- Packed bitset 18 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask18 : Nat := sunMask% [
  "g19/bfffb7fff7g43/7fff77g70/77ffffffdfffdg28/dg53/bffffbf7g17/7g29/7g17/7g189/ddf7ffdg",
  "32/7g23/7g33/dg20/dffdfffffdg27/7fff7ffffffdg15/7ffffff7g17/7g156/7g34/7g23/75fff77g16",
  "/77g14/bg15/7ddg27/7fff7ffffffbffffff5ffff7fffffff9ffffffff7g17/77fffffff7g56/7g26/bff",
  "ffffff77g13/3ff77g135/b7fffffffffbfffffdf77ffdbfffffbg18/7fffff7g27/df7g17/7g257/7g18/",
  "7g29/7ffbff7g29/7g17/7g65/7g25/7fff7g178/7g25/dffdffffff5fffddff7fff7g46/dfffffbffffff",
  "fffdffff7dfdfffff9fffffbg21/bffff3dfdg39/3fbg17/bg55/7g74/dfffffdg27/dg12/dg84/dfdfdff",
  "fdg23/dfbfbg16/bffdfdg55/df7g29/7g33/df7g148/bfbg13/bfffbg43/dfdffdffffbg13/ddg16/bg13",
  "1/7fdg20/ddfddfffffffdg29/bffdg21/dg29/7fdffffbg10/bffffdfff7f7g23/1ffd7ffffffffdffff3",
  "ffffbg30/bffffbfffffffffdg15/dfffffffdfffffdg51/dg42/bg57/bfffffbg47/"]

/-- Packed bitset 19 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask19 : Nat := sunMask% [
  "g23/b7fff77g95/dg18/dfff75ffffffdfffdg30/dg51/bffffbf7g15/7f7fff7g23/7f7g27/bg158/dg20",
  "/5df5ffdffffffffdg23/5g23/7g33/dfdg18/dffd7dfffdg20/5ffffff7fff7g22/7ffffff7g17/7g131/",
  "dg59/5fffdg19/75fff77g16/77fffffff7fdffffbg24/bg27/5fff9g19/9dg53/dffdg34/7g26/9ffffff",
  "ff77g13/3ff77g131/dfffb7fffffffffbfffff5f55ff5bdffffbg18/5fffff5dg26/df7g17/7g270/dff7",
  "ff5ff7g23/7fffff3ff7g29/7g17/7g38/7g35/7g16/7g162/bg11/bfffffdf5g25/dffdffffff5fff9dff",
  "dg13/bg21/bg14/9fffffbfffffffffdffff7dfdfffff9fffffbg21/bffff3dfdg39/3fbg17/bg13/9g12/",
  "dffffdg12/dfffffff7ff3g24/5ffffdg149/9g17/9ffffffffdfdfdfffdg23/dfbfbffbdg13/9fffdffff",
  "dg50/df7g29/7g35/7g148/bfbg13/bfffbfffffffffbfffff9fdg23/dfdfdfddg17/ddfffdg13/bfffbg1",
  "27/7fdf9g14/dffdddddddffffffdffffdg24/bf5dg21/ddg46/bfff9dfff77ff5g21/1fff7fffffffff5f",
  "ffbffff9g30/bffff3fffffffffdg15/dfffdfffdfffffdfffffffdg15/dg19/dfffffffdg42/bb7g43/7f",
  "ff7g10/bffbg35/bffbffffffff"]

/-- Packed bitset 20 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask20 : Nat := sunMask% [
  "g10/77g12/7fff77fffff7g36/7fff77g45/dfdffff77g12/ddff75ffffffddffddg10/dffffdg11/dddg5",
  "1/bffffbf7g17/7f7ffbg24/7fffbfffffffff7fff7fffffffffbbg157/9fffff7g11/dfffdf5ff9bf3fff",
  "dg13/9fffdffffbdf1g21/bf3g23/3fffffffffdfdg18/dffdfdfffff7dffffdg12/57ff5f77fff7ffffff",
  "dffffdg10/7fffff77g13/7fff7g127/7fffdg18/dffffd5ffdf7g24/7dfdf5fdfdffdffffdfffffff5fdf",
  "f5dff77g13/7ff77fffffff7fdg20/7fff7ffffbfff9g16/77ff7f51fdffffffff5g12/9ffff7fff7g26/7",
  "ffffffff77ffffffffdffdffffff5g21/7f9fff7fddg10/3g12/9ffff5fff77g12/b3ff77g129/9fdfffb7",
  "g17/55fff9fffff9g12/55fffd5ffffdg29/d5dg16/7g128/7fbffbffb7g13/7fff7fffbbfbbbg16/bbg10",
  "/37fbfbffff7g32/bfbfbg16/77ffffffff9ffdffdff5ff9g29/bff7g10/7g18/7g16/77fffffffffbg16/",
  "bg11/bbf7g25/bbfffffbbff7g12/7fff7g176/df7fdffffffffdg14/dffdg10/ddff7fff7ffffffff7g37",
  "/dfffffbfffffffffdffff7dfdfffff9fff9fbg15/bffffbbfffffdfdfffffbg11/9g21/bfbg17/bf7g11/",
  "dg30/dfffffffbff5fffffffffbg14/dffffdg15/bf7g26/dffdffdg26/5fdg15/dg51/bf9g12/bffff9ff",
  "ffffdfdfdfdfffdg11/ddfbffffbbffffbfbbfbdffbfffffffffb9dffdffdg14/bffbfbg29/dffdf77g11/",
  "dg10/75fffd7ffffff7g26/df75g17/7g129/bfbg13/bfffbffffffdff9fbf9f9fdg11/bfdfdffdffffdfd",
  "fdfddffbfffffffffb99ffddddfdg13/bfffbg127/7fdf9fffffbffffffffdffdg12/d9fffdg18/51bff1b",
  "59dg15/59df3fdddddg42/bbfffdddffdf5f9fdbfbg15/d13fd5fffffff3fdfff3fff5dg12/7fff7g13/bf",
  "fffbfffffffffdffffbbfffffffff9bffdffddffffb9fff9f9g15/bfdfffbbg14/dfffffffdfdg40/bb77f",
  "fffffbg13/bbf7g18/3fff7fbfbfffbffbff3ffff7g10/77fffff7g24/"]

/-- Packed bitset 21 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask21 : Nat := sunMask% [
  "g29/7g95/dg18/dffff5fffffffdffdg29/ddg293/dg17/dfffff5ffdffffffdg17/dfffffdf5g23/7g33/",
  "dfdg18/dffdfdg24/5g10/7g29/7g17/7g127/7fffdg24/7g32/df5g19/5fdff5dg17/7fff7fffffff7fdg",
  "20/7ffffffffbg20/7ffffff5fdg21/9g35/7g18/dfffffffff7g23/bg17/bg12/9g22/b7g133/dfdfffbg",
  "18/ddfff9fffff9g17/ddffffdg31/dg145/7fbffbffbg23/bffbbg16/bg11/b7fbg41/bfbg26/bffdffff",
  "f5g32/bff7g29/7g17/7g91/7g180/dg27/dffdg10/ddg53/dfffffbfffffffffdffff7dfdfffff9fff9fb",
  "g21/bfffffdfdfffffbg11/dg23/bg17/bg13/dg30/dg10/5fffffffffbg14/dffffdg47/dg47/dg194/dg",
  "65/dg150/bfbg13/bfffbfffffffffbfff9f9fdg23/dfdfdfddffbfffffffffb9dffddfdfdg17/bg127/7f",
  "df9g14/dffdg12/d9fffdg19/1bff1bf9dg21/dfffdg42/bbfffdfdffdf7fdfdffbg16/9fffdfffffffffd",
  "fffffffdg31/bffffbfffffffffdg15/9fffdfffdfffff9fff9f9g17/dg27/dfdg40/bg24/bg20/3g11/bf",
  "ffffbg22/7g24/"]

/-- Packed bitset 22 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask22 : Nat := sunMask% [
  "g10/7g13/7fff77g100/7g17/77ffffffdfffdg28/dg53/bffffbf7g17/7g29/7g17/7g190/df7ffdg32/7",
  "g23/7g33/dg20/dffdg26/5ffffff7fff7ffffffdg22/7g17/7g156/7g34/7g24/5fff77g16/77g30/7g29",
  "/7fff7ff7g10/7g12/bffffffff7g26/7g28/7g27/7g13/3g12/bffff7fff77g12/b3ff77g129/9fffffb7",
  "g17/57fffffffff9g17/d5g35/7g17/7g257/7fffffffffbffffffff7ffbg29/bff7g29/7g17/7g26/bg40",
  "/bbfffffbbg15/7fff7g189/dg14/dffdg10/ddff7fff7g46/dfffffbfffffffffdfffffdfdg11/bg21/bf",
  "ffffdfdg39/bfbg17/bg44/dg10/7g24/dg49/dfffffdg125/dfdfdfffdg25/bfbfffdffbfffffffffbdff",
  "fdg17/bffbg34/df7g29/7g33/df7g148/bfbg13/bfffbg43/dfdffdffbfffffffffbdffffddg16/bg131/",
  "7fdfbg30/dg24/1bff3bffdg15/5fff3fdg47/bffffffffdf7fbfdg19/1ffd5g13/3fffdg31/bffffbffff",
  "fffffdg23/dg29/dg27/dg42/bbg22/bg39/bg47/"]

/-- Packed bitset 23 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask23 : Nat := sunMask% [
  "g123/dg20/dg11/ddffdg16/dg11/dg347/dg86/dg29/57ffff77g10/dg168/7g28/7g30/dfffffdg17/5f",
  "fff7dg52/7g29/77ffff73g10/7g12/bffff7g30/7g28/7g23/bg17/3g35/b7g133/9fffffbg18/dg10/9g",
  "18/dg182/7fbg28/bffffbg29/7fbfbg39/bfbg26/9fffffdfffff9g90/bg16/bg41/bfffffbbg15/7g193",
  "/dg14/dffdg10/ddff7g50/dfffffbfffffffffdfffffdfdfffffffff9fbg15/bfffffbfffffdfdg41/bg1",
  "7/bg44/dg56/bg63/dg82/bg13/dfdfdfffdg14/bffffbfffffbfbfffdffbfffffffffb9g21/bffbg34/dg",
  "65/dg150/bfbg13/bfffbg13/9g15/bfdffffdffffffdfdffdffbfffffffffb9ffffdg149/7fdfbfffffbf",
  "fffffffdg15/d9g22/d9bffbb59dg15/7fffbfddfdg43/bbffffffffdf7fbfdffbg16/9bfddfffffff3fff",
  "ff7fffdg31/bffffbg15/bg17/dffffbffff9fbg15/bfdg27/dg42/bfffffffffbg35/3g17/3g47/"]

/-- Packed bitset 24 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask24 : Nat := sunMask% [
  "g123/dfdg18/ddg11/dfffdg27/dddg293/9g17/dffffffffbffbg29/9g21/bfbg23/bg251/dg18/dfffff",
  "5g29/7ffffdg19/7ffff7g53/7g12/9g16/77ffff53g23/bffff7g30/7g28/7g23/bg17/bg35/b7g133/9f",
  "dfffbg18/dg29/dffffdg29/dg147/7fbg28/bffbfbg17/bg11/7fbg41/bfbg26/bffdffffffffbg90/bg2",
  "8/bg29/bfffffbbg15/7g184/dffffffffdg14/dffdg10/ddg53/dfffffbfffffffffdffff7dfdffffffff",
  "f9fbg15/bfffffbfffffdfdfffffbg11/9g23/bg17/bg13/dg30/dfffffffbffdfffffffffbg35/bg31/dg",
  "47/dg191/dffdg14/dg15/dg34/dg150/bfbg13/bfffbffffffdffffff9fdfdg13/dfdffdffffdfdfdfddf",
  "fbfffffffffbf9fffffdg19/bg127/7fdf9fffffbffffffffdffdg12/d9fffdg18/dbbff9f59dg15/79dfb",
  "g48/bbfffdfdffff5fbffbfbg16/9bfdffffffff3g23/7g17/bffffbg14/bbg17/dffffbffff9f9g15/bfd",
  "g29/dg40/bg45/3g17/bg47/"]

/-- Packed bitset 25 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask25 : Nat := sunMask% [
  "g11/7g43/7g45/7f7fff7g15/df5fffff7g11/ddd7ffdfffffffd5df5dddffdffffffdd5fdfffffffdf7dd",
  "dg24/dfdffddf5dd5g15/dg16/dfffff7fffdf5ddfffdg17/5ddffffdffffffdg22/dffdf5fffdf5ddg138",
  "/1g14/bffdff7fd55f1fdf9f99ffff1fdfffffffbfffff5ffff1g18/dfd9f9ffffffff7ff9fffbd3g257/5",
  "g18/5dfff5dffdffffffffdffff5ffffff55ffff5ffff5dffdg14/57fdf55ffdfffffff7f7fdf5g13/5fdg",
  "21/bfbfffffbfff1f9g15/7fffff7fdfff7fdg15/bg17/9fdg15/5fffff7fff7ffffffbb9ffd999fff5f7f",
  "f1fffffffd9ff9ffffff1f5fffdg24/bfff9dfffffdf5ff1f15g138/9f1fffbf7ffffffffbffbffdfddff9",
  "9dfffbbf5ffdfdg10/ddffffdg28/dg148/7fbffb7fbfbfffffffbfffffb3fffff3bfbb33g15/bbg11/77g",
  "34/3g17/5g18/bffd5d3ff55f3ff5ddbff5ddbffdffffffff7ffff73ff7g24/5fffffff7ffffffff5g15/b",
  "g14/bfbfffff3fffff3ff7ffffffbg17/bfbfff7f7g16/77ff77f7ffffffff7f77ff7g138/bfbfffffffff",
  "bb9fffff9fdf5f9ffff3fdffffdfdfffffffdfddg10/ddg14/7g11/dfdfffd3ffdg16/dfff7fbfffffffff",
  "bffff79f9fffff9fff1fbfffdg11/bffff7bfffffffdg14/7ff9g15/9g25/bf3g11/9ffffffff7bf3ff3ff",
  "7ff3ff3ffffffdfffdfdf3ff1g24/df7fffdf7ff7g19/5g21/dfdfffdfffffff7fff7dffffdg18/dffffdg",
  "29/5f7g147/7fffffffddffdffddf7ffdffdffdffdfddff5fffffffffdfffffff7g26/dg11/ddfdg135/bg",
  "15/99fff7b3bff5ff9fff119g15/15dff57fdff57fdg14/5319fffffdfffffffff37bg135/7fdf9fffffbf",
  "ffffffb9ffd191dd5fffff799fdfdff1fd1g12/1b1ff1f75dg14/579df3ff7g45/b9fffdd93ff55f1df1f3",
  "7ff7g12/9bddffdfddff5f7g21/7f7g35/bbfffffffff9dffdff9dffffb9fdfbd9ffff9g11/ddg28/ddfdg",
  "13/9fbg20/bfbff7g12/bfbffffffff7ffffff3g11/3g11/7g34/7fffbg14/"]

/-- Packed bitset 26 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask26 : Nat := sunMask% [
  "g55/7g47/7fff7g17/5g18/ddg32/dfffffffdfffddg24/dffffddffdd5g257/9g17/dffffdf5f5fffdfdb",
  "g20/dffff1g32/7ff9fffbdbg257/7g18/5dg16/dg11/77ffffdffff7dg23/5g16/7g15/dg23/bfffffbff",
  "fffbg29/dg51/5g22/99ffffff7g11/9fffffffff5fdfffdg42/15g158/bffffdfffdbdffffbffffdfdg11",
  "/dg33/dg148/7fbffbffbg15/bfffffffbfbb3g29/7g35/3g17/5g21/dfdffffff7ff5g11/dffffffff7ff",
  "fff7ff7g32/7ffffffff5g15/bg14/bg13/7ff7g24/bfbfff7g22/77g13/7ff7g138/bg11/bfffffffffdf",
  "5ffffff3ffffffffdg22/dg14/7g11/dfffffd3g19/dfffffbg14/79f9fffff9fff1fbg29/dg14/7ff9g15",
  "/9g25/bg13/9ffffffff7bf3ffffffff3ff3ffffffdfffffff3ff1g24/dfffffdf7g62/7dg23/dffffdg29",
  "/dg161/dffffffffdffdffffffffdff5g17/7g38/dffdg135/bg20/7bfbff5ff9fff15bg15/55ffffffdff",
  "57fdg14/db99g15/37g138/df9g18/19fddffffff7f9ffffff1fd1g14/3ff3f75dg193/dfffdfffff9fdfb",
  "fbg47/dfdg13/9fbg20/bg17/bg10/7ffffffbg11/7g11/7g53/"]

/-- Packed bitset 27 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask27 : Nat := sunMask% [
  "g55/7g45/7g23/5g18/ddfffdfffffffdfffdg16/dg11/ddg29/dg50/7g23/7g41/7g146/1g17/dfffff57",
  "fdfffffd9g20/7ffff1g21/bfbg275/5g18/ddfffdg12/dg17/7ffff5g18/57fff75g10/7g19/7fdg29/bf",
  "ff9f9g15/7fffff7fdfff7fdg15/bg35/7g18/dffffddfff7f7g11/9fffffffff3f5g28/bg12/dg146/5ff",
  "fbg16/dfddffdbdffffbffffdfdg11/dg33/dg148/7fbffbffbg23/bffbbg16/bbg11/7g72/bffdfffff5f",
  "f7g11/bffdffffffff7fffff3ff7g32/7g53/7g35/7g16/7g180/dfdfdg13/dfdfffffffdfddg10/ddg14/",
  "7g13/dg24/dfffffbg14/7dfdfffff9fff9fbfffdg17/bfffffffdg14/7ff9g41/bg13/9ffffffff7bg10/",
  "3ff3ffffffdfffffdf3ff1g24/dfffffff7ff7g41/dg18/dg28/dg191/dffdff7g11/dffdff5fffffffffd",
  "fffffff7g177/bg15/9dfffffffffdff9fff9f9g15/dddg11/dg14/db99fffffdg149/df9g14/dg16/9fdf",
  "dff1fd3g12/1b1ff1f75dg68/bbfffdfdfff55f5ffffbg16/9bdfffffffff7f7g70/9fffdfffdfffff9fff",
  "bf9g17/dg29/dg40/bg33/7g11/3g11/7g34/7g18/"]

/-- Packed bitset 28 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask28 : Nat := sunMask% [
  "g55/7g67/dg20/ddg15/dffdffdg21/dfdg24/dfdffdg263/9g17/dffffff7fdfffbffbg14/bfffff7ffff",
  "9g35/dg263/dg18/5fffffdg11/dg17/7ffffdg18/77ffff7g32/dg21/bfbfffffbfffff9g15/7fffff7fd",
  "fffffdg15/bg35/7g52/bg188/bfffffbg18/dffffbg24/dffffdg177/7fbg29/bfbfbg17/bg11/7g75/dg",
  "11/dg11/dg75/bg14/bg41/bg24/7g184/dffffffffdg14/dffdg10/ddg14/7g11/dfdg24/dfffffbg14/7",
  "9fffffff9fff9fbg15/bfffffbfffffffdg14/7ff9g41/bfbg11/9fffffffffbfbg11/bffffffdfffdffff",
  "ff9g30/dg24/dg21/dfdg16/dg28/dg191/dffffffffdffffffffdg15/dg34/dg150/bg15/bffff7bfbff5",
  "ff9fff9f9g15/1fdfff7fffff7fdg14/dbf9fffffdg147/7fdf9fffffbffffffffdg15/d9fffdffdffbg12",
  "/9bdff9f7ddg14/57ddfbg48/bbfffdf9ffff5ffffbfbg16/9bfdffffffff7g23/7g38/bfffffffff9fffd",
  "fffdfffff9fdfbf9g47/dg56/bg17/7g11/3g11/7g53/"]

/-- Packed bitset 29 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask29 : Nat := sunMask% [
  "g123/dg19/dfdg29/dg13/dfdg29/dg643/dg29/dg67/dg23/bg11/bg29/dg73/dfbfffffffffbg11/9g41",
  "/bg13/bg159/bffffdfffdfdfffffffffdfdg11/dg33/dg150/bfffffffbg23/bfbg65/bg17/dg21/dfdff",
  "ffff7ffdg11/dffffffff7fffff7g60/bg28/7g244/bg31/dg33/bg19/dg21/9fbfffffdfff9fbg29/dg17",
  "/9g15/bg27/bg11/9ffffffff7ffbffffffff7ffbg10/dffffff9g26/7fffff7g22/dg23/dg45/dg29/dg1",
  "61/dffffffffdg11/dffdg195/bg16/dffffbfbfffffdfff9fbg15/d5ffffffdfffffdg15/bf9g15/b7g13",
  "8/df9g14/dg16/9ffffff5fd9g14/7ffbff5dg16/ddfbff7g170/dfffdfffffdfdfbfbg47/dg15/bfbg119",
  "/bg14/"]

/-- Packed bitset 30 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask30 : Nat := sunMask% [
  "febf22fea6b2fc2584fff511fcbc88ff6622ff2ff2ff37b3fffffffc666fff3500g19/cf400fffffffc65f",
  "4fc64f1g12/89fff9aafaabffffffaff88accfcfc8ff89889faf8g12/ccffcfcffcccaafbbg14/8f88ffff",
  "fffccfdfcaff988g252/0892212ab3a308108f2ff005081f810f5ff58b9af9ba3f2fffffffeefeef8fff01",
  "8ad9a9g13/8d889ffffff5c5ff598f109g12/898faaaaafba88a98caffbaaffffff8fc9988b8bf9fbbbbbf",
  "fffffdddfff8f9988g20/bbfbffffffcccdfcf8f988g12/4dc4f42aa2e208f4ccaff4403911d10ff0f40b0",
  "2fcbb33ffffffff4cc64f8ff0404a4179g12/688040ffffffeeeffe884040g12/4dd020g12/7ff1114cf08",
  "0efeaeaffffffee6262ffffff4c465fcf7f00cfc9a9g24/4c4ff4ec4002g13/880f0faa2f2f810f4fff2f2",
  "fa32f2ff41f0fff2f0fa22f2fffffffc47ffff54f4fa41f9g13/886f0fffffffccdfcf8c0f0g12/088cff2",
  "ab6af0814cf3ff59f091c8f6f444ffd66fffaa62fffffff4c4effcfd44g19/c88c8fffffff4c5dffa8440g",
  "13/08a4282aaeea88ac8c3ff4092a36aa0f6c088927f8aa262affffff6e666faf3e2a0a6709g13/8f40fff",
  "ffff4c6ffcb97519g12/1e82206fe6e60a82842ff2820f92880fc288aba2f2aaa22fffffff4efe4f8f924g",
  "19/cac200ffffff6ec7f4g20/aff23abff2191ff57ffff4081ff20f4ff82b2ff2aa6ff2ffffff4c4fffcf5",
  "ff41a4ff9g12/4faff0ffffff4c4ff6cc4ffcg12/8f80f1afa2a38f008faff801ef74c5af60018f06f1bf3",
  "333ffffffcf464faf11018f410g13/cfc00fffffffdfd5f58f400g13/ccef656fefee6c6fcc6fff445c7ff",
  "44f6f445dfff5ff7f77ffffff4c6f4fcf7fc44e6ffdg12/4ceff4ffffff7d7ff5ef6fc4g12/9ff9ea2ff2e",
  "20f02c72ff04f1f10f2ffffff4f42f2g12/6f4f4faf10e20ff1cg13/4fc242ffffff4f65f69f51f3g12/1b",
  "b1b1fbb3fb4c44c4aff8882a72a20f40804d46f4g12/4c66cf8f10801b5199g24/cccdfc8f4880g12/08ff",
  "202af7fa08f4852ff4008eff800ff408f9f7f0g12/dcf64f8ff7038ff50bg12/48f602ffffff4cf5f488f4",
  "0g13/48f82ffaa2af48808ffff00f49908fffc00f49aaffeebaag13/cff00ffac98g13/48890fffffff4cc",
  "5ffc9f88g13/4880203bf3b30840ccfff8002af2f22f6222ffffffaa2222ffffff4e5e4f8f1000fa4f49g1",
  "2/5ff008ffffff4c45f4884000g12/0c8220aefeba5d93f52ff2020c92a00fc2001f82f0aea222ffffffff",
  "d75fafb2220ecf09g12/4cc200fffffffcc7f4fec220g133/88f2ffbaaa2f80f8ffff901f83882ff4c00fb",
  "faf2fefa22ffffffff4e4fff1802fa4909g13/88900fffffffc4ffff8c800g14/c034ffb2a6ff11b5fff22",
  "4ff12a6ff4225fff2f4ff2a26ffffffff4fffff102cffc9adg14/8024ffffffffcffcff402g13/1890ff3e",
  "b2ff1850ff3ff0ff1810ff1f50ff1912g14/7e76fffff1ff1a51g14/5890ffffffff5cd5ff985g15/0af8a",
  "02afaa24af8846fffc41af8802ff8800bfbf0aefaa2ffffff4efecfcffdc44af989g12/caf890fffffffef",
  "df5g18/68d128faa2aa680084fff0045911d16f6266fffffffe2223g12/ef32224a412dg12/4880f0fffff",
  "f4c45f4g138/18f0206af3ba08f1946ff29008f0808ff0005bf3f1bbf3bfffffff4cf6ffcff4460af109g1",
  "2/4cf444ffffff7ff7f788f00ag12/1f91bf2faaf21f4084ffffff0fb0880f40002f12f0af3232ffffff4f",
  "464f8f5f000ff309g24/4f45f58f40f0g12/"]

/-- Packed bitset 31 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask31 : Nat := sunMask% [
  "febf22fea6b2fc2584fff511fcbc88ff6622ff2ff2ff3733fffffffc664fff3500g19/cf400fffffffc65f",
  "4fc64f1g12/89fff9aafaabffffffaff888ccfcfc8ff89889faf8g12/ccffcfcffcccaafbbbg13/8f88fff",
  "ffffccfdfc8ff988g252/0890212ab3a308108f2ff001081f810f5ff1899af9ba3f2fffffffeefeef8fff0",
  "18ad989g13/89889ffffff5c5ff598f101g12/898fa8aaabba88898caffbaaffffff8fc998898bf9fbbbbb",
  "ffffffdddfdf8f9988g20/bbfbffffffcccdfcf8f988g12/4dc4f42aa2e208f0c42ff0401911d10ff0f009",
  "02f0bb33ffffffff4c464f8ff0400a4159g12/488040ffffffeeeffe884040g12/4dd020g12/7ff1114cf0",
  "80efeaaaffffffee6222ffffff4c465fcf5f00cfc989g24/4c4ff4cc4000g13/880f0faa2f2f810f4fff2f",
  "2fa32f2ff41f0fff2f0fa22f2fffffffc47ffff54f4fa41f9g13/880f0fffffffccdfcf840f0g12/0884ff",
  "2ab6af08148f3ff51f09148f4f444ffd46fffa262fffffff4c46ffcf544g19/c88c8fffffff4c55ff88440",
  "g13/08a4282aa6aa88ac8c3ff4092a36aa0f64080927f8aa262affffff6e666faf362a0a6509g13/8f40ff",
  "fffff4c6ffc997519g12/0a82206fe6e60a82842ff2000f92800fc2002ba2f2aaa22fffffff4ef64f8f920",
  "g19/4a8200ffffff4ec7f4g20/aff23abff2191ff57ffff4081ff00f4ff02b2ff2aa2ff2ffffff4c4fffcf",
  "5ff41a4ff9g12/4f8ff0ffffff4c4ff4cc4ff4g12/8f80f1afa2a38f008faff001cf54c58f40018f02f1bf",
  "3333ffffffcf464f8f11018f410g13/cf800fffffffdf55f58f400g13/4cef656fefe64c6fc46fff445c7f",
  "f44f6f445dfff5ff7f77ffffff4c6f4fcf7f444e6ffdg12/4ceff4ffffff5d7ff5cf6f44g12/8ff9ea2ff2",
  "e20f00c72ff04f1f10f2ffffff0f02f2g12/4f4f4f8f10420ff14bg12/4f8042ffffff4f45f69f51f3g12/",
  "1991b1fbb3f34c44c4aff8882a32a20f40804d46f4g12/4c46cf8f10801b5199g24/cccdfc8f4080g12/08",
  "ff202af7f208f4852ff40008ff800ff400f9f7f0g12/5cf64f8ff5010ff509g12/48f400ffffff4cf5f488",
  "f40g13/48f02ffaa2af48808ffff00f49908fffc00f4982ffeabaag13/cff00ffac98g13/48810fffffff4",
  "cc5ffc9f88g13/0880203bf3b3080084fff0002af2f22f6222ffffffaa2222ffffff4c564f8f1000fa4f09",
  "g12/5ff000ffffff4c45f4884000g12/0c8220aefaba1d93f52ff2000c92800fc2001d82f0aea222ffffff",
  "ffd75fafb2220ecf09g12/4c8200fffffffcc7f4fcc200g133/88f2ffbaaa2f80f8ffff901f81880ff4800",
  "fbfaf2fafa22ffffffff4e4fff1800fa4909g13/88900fffffffc4ffff84800g14/8034ffb2a6ff11b5fff",
  "024ff10a4ff4025fff2f4ff2226ffffffff4fffff1024ffc9adg14/8024ffffffffcffcff402g13/1890ff",
  "3ab2ff1810ff3ff0ff1810ff1f50ff1912g14/7e76fffff1ff1a51g14/5890ffffffff5c55ff985g15/0af",
  "8a02afaa20af8846fffc41af8800ff8800bfbf0aafaa2ffffff4efecfcffdc40af989g12/4af890fffffff",
  "efdf5g18/489120faa2a2480084fff0005911916f6222fffffffa2223g12/ef32224a4109g12/4880f0fff",
  "fff4c45f4g138/18f0202af3b208f1942ff01008f0800ff00019f3f1bbf33fffffff4cf6ffcff4440af109",
  "g12/4cf444ffffff7ff7f788f000g12/1f913f2fa2f21f0084ffffff0f10800f40000f12f0af3232ffffff",
  "4f464f8f1f000ff109g24/4f45f58f40f0g12/"]

/-- Packed bitset 32 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask32 : Nat := sunMask% [
  "fefffffff6fffef7g22/6ffffff7g10/6fffff77g23/7g10/67g21/bfffbabfffbffffffefffeag12/bfff",
  "fbg24/eg29/effffefffffbg252/bbfbfb3fbffb3bb3fffff7g14/bbbbfbfbbg15/bg35/7f7ffffff3fbg1",
  "2/abffeaabefffaaabeeeffbeag19/bbbfbg12/afbbg22/bbfbg153/37bg12/7ff3fbg18/efe66fffffff7",
  "eef7fefff6fefefeg25/7ffffffff37bg135/effbffffffefeefffffffbfbg17/aefffffffffeeefffffee",
  "g21/bg10/efffffffeeg14/afffefbafefaaffefffffeg19/ebafeeffffff7e6fefaf3fef6f6feg33/7g23",
  "/e6eefaafeffff2efffbffbg13/ba36ffffffffeff6fffb26g32/ee7feg24/7ffffeffffff7ffffeff7fff",
  "ffffff7f7fffefeffefffffffe6fffef7fff7f7g27/eeeffeg18/bff2fbfffaebfff6fffffaebg17/bfff3",
  "7g13/bff36ffff76g34/7g20/efefef6eefef6fffefff7fffffffff7g17/7fff7fef7fef6f6g27/7f7ffff",
  "feg21/effbef6fb3ef6ff3efffbffbffffffffe3fbg16/6fefb3ffefffeg13/7ff77fffffffeffffffff3g",
  "14/bff3fbffffffefe6feg18/7f77g14/7f67ffbf73g32/efeffeg18/aafffa2bfffb2affff6fffffbffff",
  "bfffffffbfffbg13/eff7fefff7fefff7g13/7fff7bffffff6efffeffff7g13/effaefffe2ef6feaeffff2",
  "g14/6fffffeffaeg13/eff2ffffefeg16/bffffffff6ff7ffeffaeg13/eff2eb3ffffb7fe6eefffbeag18/",
  "efaaeaffffffff7eefaf33efff6feg13/7ff3fbffffff6fe7feeff7eg13/eff66ffffeff7ff7ff6fffeg13",
  "/7ff6g17/77feff66fffff6g28/7fffffe6g134/bfffffbffeag10/ebff7ffbg16/7eg10/6fff7fffff7f7",
  "g17/7bg38/bffeffb3g10/bg29/7ffffff2ffffefeg15/b37g15/737g13/bef7ff3fb7ff3afeff7fffffbg",
  "11/bbbg24/7g20/7bbg10/ef7ffff7g135/eeffeaffffff7ff3fffff2efff7ffbg15/67bg14/726f6e676g",
  "13/7ff3g153/afaffebfbffaefbffefffffbg12/bfbg17/effefffffeeg37/ag17/bg10/eeeeffffffbfbf",
  "fbffffffafbffbeff27affffff7fef7fff7ffffff76g25/ef6fffefe6g14/"]

/-- Packed bitset 33 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask33 : Nat := sunMask% [
  "fefffffff6fffef7g29/7g41/7g11/7g392/7bg23/bfbfbfbg52/7ffffffffbg14/effffeefffffbefbfef",
  "ffffbg36/bffbg23/bfbg171/3g23/eg197/eg20/bg20/efffffffffeg49/eg15/efffeg36/ebfffefffff",
  "f7effffbfffff6g66/afffffffafffffffbg13/bfbfffffffffeg41/efffeg141/7fffffeg50/bg44/7g14",
  "9/7g107/7g11/6g20/7ff7g14/7ff7fffffbg37/eg18/eefffeefffff3affff6g18/bfffbg42/7ffffbfff",
  "ffffefffeg18/effffffff6ff7ffefffff6g14/6fffffeffeg53/7g140/eg14/7ffeg20/7g17/7g41/7g15",
  "1/eg11/bg23/eg41/bg45/3g47/bg23/3g17/7g15/ef7ffffffff3affff7fffffbg59/7g14/7g140/effff",
  "effffff7ff3fffff2fffffffbg15/6fbg15/bff6g17/7ff3g287/eg20/efffffeffefeffffff7g50/6g14/"]

/-- Packed bitset 34 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask34 : Nat := sunMask% [
  "feg11/ef7g29/7g10/eg30/7g10/e7g381/bfffbfffffb7bf7g21/bfbfbfbg54/7ffffff3g14/abffeaabe",
  "fffbeabfeeffbeag36/afbbg22/bbfbg153/37g13/7ff3g20/eff76fffffff7fff7fefffeg178/efffffff",
  "ffefeffffffffbfbg17/aeg10/eefffffeeg32/eg23/afffefbafefaaffffffffeg19/ebafeeg12/afbfef",
  "7g61/effffaaffffffafffffffbg13/bfbg16/bg34/eeffeg29/eg11/eg14/7fffefeffeffffffffefffeg",
  "36/eeffeg18/bff3fbfffaebfffffffffaebg36/bffbfffff77g34/7g149/7ff7ff7g62/7ff77g31/bff3f",
  "fffffffefe6g20/7f7g15/7f67ffbffbg34/effeg18/affffa2ffffb2affff6g18/bfffbg16/7g11/7g13/",
  "7fff7bfffffffefffeffff7g13/effbffffe2ff6feafffff3g14/6fffffeffag14/eg26/bg11/7fffffbg1",
  "4/eff2ff3fffff7ff6fffffbg20/efaeg14/efbbffff7g18/3g10/e7g20/efffefffffff7fffff6fffeg13",
  "/7g21/7fefffefffff7g170/bfffffbffeag10/efff7g20/eg10/6fffffffff7f7g17/7bg38/bffeffb3g1",
  "0/bg29/7ffffffag22/b37g34/7ffffbfff7bfeff7g65/7g12/ef7g140/efffeaffffff7ff3ffffffeffff",
  "ffbg15/6fbg15/aefff777g13/7ff3g286/eefeg24/effefeffffff7feg12/7g28/effffff7g14/"]

/-- Packed bitset 35 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask35 : Nat := sunMask% [
  "feg13/7g29/7g10/6fffff7g24/7g11/7g385/bfffffffff3fffff7g15/bfbfbfbg61/3fbg255/37g16/3g",
  "20/eff67g11/7fefff7g40/37g136/effbffffffefeffffffffbfbg17/aeg10/eefffffeg57/effffffafe",
  "faaffffffffeg19/ebafeeg12/af3fffff7g35/7g23/eeeffaaffffff2effffffbg13/bf36g11/6fffba7g",
  "34/7g43/eff7g11/7fffefeffeffffffffefffef7fffff7g27/effffeg18/bff6fbg15/eebg17/bg22/7ff",
  "fff7g34/7g20/efefefeeefffefffefff7g31/7fef7fffff7g66/7fffff3efffbffbg11/bg20/bbg23/77g",
  "16/3g14/bff7ffffffffefe6feg38/e7g38/effffeg18/afffffbfffffaaffffefffffbg12/bg20/7fffff",
  "7fffff7g17/7fffffffefffffffff7g13/effffffffeffefeefffff6g14/efffffeffeg14/effeg35/7g26",
  "/bffffffff7fefffbeeg20/bbg10/7eefef3bg32/eff7feg22/6g13/efffeg35/7fefff7fffff7g179/eg1",
  "1/efff7g31/7fff7fffff7f7g57/bffffff3g10/bg29/7ffffffag22/b37g34/7fffffffffbg23/bbg60/7",
  "ffff7g135/eeffeafffffffff3ffffffefff7ffbg15/6fbg14/7affff7g18/3g153/efaffffffffbffbfff",
  "fffffbg12/bfbg17/eg47/bg28/eeffffffffbfbffbg12/eff27fffffffffef7g11/7g25/effffffff7g14",
  "/"]

/-- Packed bitset 36 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask36 : Nat := sunMask% [
  "fefffffffefffff7g29/7g53/7g380/bbfbfbbffffbbbfbfffff7g14/bffbfffbg16/bg44/3fbg273/7g23",
  "/eg18/7g178/effbffffffeg10/bg20/efffffffffefefffffeg57/afffffbg34/ebfffeg12/afffffeg66",
  "/afffffffafffffffbg13/bfbfffffffffeg184/bff7fbg54/bfff7fffff7g34/7g149/7g71/77g31/bff3",
  "g11/6feg21/7g17/7fffffbg32/effffeg18/aaffffbbffffbaffffefffffbg35/efff7fffff7g17/7g17/",
  "7g13/effefffffefffffefffff6g14/efffffeffeg14/effeg35/7g140/effefffffefffff7ffeg20/6g17",
  "/7ffeffe7fffff7g28/7g141/bfffffbfffag11/bg23/eg22/7g17/7bg41/efff3g47/ag23/37g16/7g14/",
  "bff7ffffffffbag10/bg74/7g140/eefffafffffffff3fffff2fffffffbg15/6fbg15/affeeg19/3g287/e",
  "ffffffffbffffbffffffafffffeffeg24/7g25/effffffff7g14/"]

/-- Packed bitset 37 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask37 : Nat := sunMask% [
  "ffff77fffffffdfdf7ffffddfdfdddg14/7ff7fffffffd7f7fff7d5dg21/dddfffffffdfdg20/bdfff9bff",
  "bg13/bg12/bbfbfbg12/ddffffdffdddbg18/bf9dfffffffddfdfdfff9d9g252/ddfff9ffffff59fbff7ff",
  "fd5f9ffd1ffffffdbdbfbfb7g15/dfffd1dbdff9g13/bdbd9ffffffddfffdddfbdbg12/9ffffbbfffff9bf",
  "9fdg25/bfbfbffffffdfffffdff9ddg21/bfbg15/9f9g18/bfbfff7ffdfdfffff17f19d1ffffffff5g15/7",
  "fdf5fffffff7f7ffbg12/7f9959g14/5951g12/5df971g12/7fff715dfff1g15/b7fffffff5dff7fdfff71",
  "dffdfbg31/df973g132/ddfdffffffff999dffffffdf9b9ddg15/bfffffffffdddfffdfdddg19/dbfddfff",
  "ffffddfdfffddfdg13/5dfdfdffbfff99fdfd7fff5d3b3g33/bf3f7f1f7f5dg24/ddfffdfd7d5g17/75fff",
  "ffffbbbf5fffff3ffdbd9fffffffbfbf3fbfb7g11/5fff9b5g20/bfbg13/dg24/7fffff5d5ff57ffff75f5",
  "ff7ffffffff7ff7ff7ff7ffffff7ddfffdf5ff55fdffdg12/5ffff5ffffffddffffdd5ffdg12/bff9f5bff",
  "bff9ff9ffffff51fffdd5ffffff9ffff3g18/bff9519ffd5g25/dfffffdff97g13/ddff75ffffff7d7fff7",
  "fff555d7ff5ffffffddfff7g12/5f7f5fff7ff75f7ffdg25/dfffdff7ff5g12/dff9fbffffffdf5ff77fff",
  "ff7f3bf3ffffffff5bf3g20/bbfbdffddg13/5fdf57ffffffdffdffdf59f3g12/1ffdf7ffbfff5f5df5fff",
  "fff3f7ff7g24/5f7fdf9f9dfdg30/dffdfddf5dd5g12/1fffff3fffff19fdff7fffff9fffdffffffff9g20",
  "/7fbfff5ffffd5g13/5fff5fffffffddfdfffdfd5g13/5dfdffffbbff59d9ffffffff5999ffffffffd9fff",
  "ffffbg17/bfffbg18/99ffffffffdffdffddfdg20/3ffbff7ffdfdfffff1bffbf3g12/bf3bf3ffffffff5f",
  "ff9f19f1ff5ffbg12/5ffdfdffffffdffdg32/5ffff57fffd7fffffdg11/7g16/dg11/ddg35/5g133/dff7",
  "g17/55fd7df7g11/7ffff77ffffffffdf5fff5fd7ff7f7g26/dfffffffd55g132/dffdffffffff595fffff",
  "ffff5bg10/d95g24/dff5f5g15/5bbg10/dffffdd5g136/dfdf9ffbfff791df5ffff7f595dd1g14/3f73g1",
  "4/3f73df5d7dg12/7bbff3g150/9df9ffffffff99f9ffffffffb9fdffffffffdffbffbbfbffffffffddfff",
  "fdg23/dffdg15/dfbg14/3ffdff3fbbff3fd9f5ffffff3fbff9g12/bfbb7bffffff7fdf7fffdf55ffff59g",
  "32/ddf5g12/"]

/-- Packed bitset 38 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask38 : Nat := sunMask% [
  "g125/bbg16/bg341/bffffff7ffbg21/bfbfbg78/bffffbbfffffbbfbg27/bfbfbg15/bg25/bg153/b7bg1",
  "2/7fff7b7g21/7fffffff7fff7g205/bfbg17/bg40/bg42/bfffbbg46/bfbfff7g66/bbffffffffbfffffb",
  "g13/bfb7g11/7fffbbg94/7g81/bffbfffffbg12/7bg36/bffbffffff7g35/7g151/7fffffffbg12/bg22/",
  "bbg20/7g35/bg11/7g41/7f7fffbfbg41/7g15/bfffff3fffff3bffff7fffffbg12/bg20/7g11/7g13/7ff",
  "f7g17/7g22/bff7bfbg21/bfffffffbg80/3g16/bbffffbg14/bffbffffffff7fffbfbfffff7g15/7g47/7",
  "fffff7g243/7fff7g31/7fffffffff7f7g182/bg10/7g12/bg46/7bg18/7g140/bffffff7fbfffffff7g24",
  "/bg14/bfffff7f7g172/bffffffffbffbffffffffbg14/bfffbg100/bfbffbg15/b7bffffff7fff7g11/7g",
  "49/"]

/-- Packed bitset 39 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask39 : Nat := sunMask% [
  "g13/dfdfffffffffdfddg15/7g11/7f7fff7f5g55/bffffbbffbg13/bg40/ddbg20/ddg271/dffff9fffff",
  "f5ffbff7g10/3fffffffffbfbg23/1dfdffdg14/dffbg30/9ffffbbfffff9bf9fdg25/bfbfbg78/bfbfff7",
  "ffdfdfffff97f3bf3ffffffff7g15/7fff7fffffff7f7ffbg12/7fdd5dg30/7ffff5g12/7fff755ffff5g1",
  "6/7fffffff7fff7fffff75dffdg36/77g132/dg12/9bfffffffff9b9g17/bg17/dg21/dbg34/dg11/99fdf",
  "f7fff5f3bg38/7f3g39/7g27/bffffffff3ffdbd9g15/b7g11/7fffdf5g175/bff9f5fffbff9ff9ffffff7",
  "1fffff7ffffffbffff3g22/719ffd7g35/7g18/5fffffffdffffffff55fd7ff5g11/7g14/7f7fff7ff7ff7",
  "g38/7g12/dffdffffffffdg53/dffdg14/5g155/1fffff3fffff19fdff7fffff9fffdg29/7fffff5ffffd5",
  "g13/7g35/7ffdfffffbff79f9ffffffffd9f9g17/bg21/bg19/dg38/3g10/dfffff9bffff3g14/3ff3ffff",
  "ffff7fffff3ff3ff7ffbg12/5ffffdg42/5ffff57fffd7fffffdg11/7g28/ddg35/7g154/5ffd7dg30/7ff",
  "f5fffff7f7g35/7g136/dfffffffff9g10/5bg12/7g45/5bg18/7g138/df9ffbfff7fbff7ffff7f5ffddg1",
  "5/3ff3g14/3f73df5d7g169/9ff9ffffffff99f9g11/dg11/bg47/dg32/bfffffbfbbff3ffbf7ffffffbfb",
  "ffbg14/bb7bffffff7fff7fffff77ffff7bg48/"]

/-- Packed bitset 40 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask40 : Nat := sunMask% [
  "ffff7g53/7fffffdg55/bdfff9bg89/dffffdg258/dffff9g22/d9ffffffdfdbfbg18/dfffd1g30/dffffd",
  "ffffdg139/bg16/b7ffbfbg36/7g21/7bg16/77g16/77g12/7fff7f5dg20/7fffffff5dff7fdfff77dffdg",
  "36/77g132/ddg22/9b9g17/bfffffffffdfdfffdfdg21/dg18/ddg16/dg20/7fbb7g33/bf7f7fff7f7g32/",
  "d7f5g36/bffdbd9fffffffffbfffffb7g11/5fffdf5g175/bff9f5bffbg12/7g13/9ffff3g22/71dg29/df",
  "ffffdffd7g13/ddff75g12/7fff7d5d7ffdffffffddfff7g12/7f7f7fff7ff7g41/5g12/dff9g14/7fffff",
  "ffbbg11/bg22/bfffdffdg14/dg14/dffff5dg134/9fffff3g17/9fffdffffffffbg20/7fbfff5ffffd5g1",
  "3/7g11/dffffffffdg17/dfffffbg14/79f9fffffffff9fffffffbg41/9g11/dfffdg22/3ffbg13/9g18/b",
  "f3bf3ffffffff5fff9f1ff1g30/dffdg38/7g10/dg11/7g28/ddg35/5g154/7dfd7g20/7ffffffffdf7fff",
  "5ff7ff7f7g34/d75g135/dg20/5g12/95g27/5g17/5bbg16/d5g136/dfdf9g18/595dd9g14/3ff3g14/3ff",
  "3df5dg171/dfdg23/dffffffffdffbg20/dg26/dg15/dg16/bfffff3ffbg14/bfbffbg12/bffb7fffffff7",
  "fff7g61/"]

/-- Packed bitset 41 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask41 : Nat := sunMask% [
  "ffff7g51/7f7fff7dg416/dffffbfffffffffbfffffffdg15/bfbg18/dfffffdfdffdg30/dffbfbg138/bg",
  "16/bfffff3g90/dfff7g17/7fddg20/7g11/7fdfff7fdffdg35/d7g133/dg23/9f9fdg15/bg15/dfdg41/d",
  "fdg14/dffffffbfffbbffffffff7dg36/bf3f7fff7f5dg32/7f5g26/bbg11/dfd9fffffffbfbf3fbfb7g11",
  "/7fffdb7g72/7ffffffff7g39/dffffdg17/7g12/dg17/bff9f5fffbffbffbffffff79ffffd5g11/3g22/7",
  "fffff5g31/dff97g35/7ddd7ff7g11/7g14/7f7fff7fffdf7ffdg51/9fbg20/bffbg11/3g20/bbfffffdg1",
  "9/7g14/d9g14/9ffdg13/7g38/7fffbf9dg56/9fffffbfffffbbg10/9fffdffffffffbg20/7fffff7ffffd",
  "5g34/d5g16/dfffffbfffffbfffffffffddg10/bfffffffbg17/bg23/bg17/dg20/bg16/9g20/bbfbfffff",
  "fff7fffdf19g73/7g11/dg11/7g29/dg35/7g133/dff7g17/7dfd7ff7g28/7fff5fffff7f7g169/dffdfff",
  "ffffffbg10/dg12/b7g65/5g136/dfdf9ffffffffbff7ffff7fdd5fd1g16/7bg14/7f7fdf5d7g15/bff7g1",
  "53/bffffffffbffbg23/bg20/dg44/bg38/bfbff9g15/b7g11/7fffdf7fffffddg32/dff5g12/"]

/-- Packed bitset 42 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask42 : Nat := sunMask% [
  "ffff7ffffff7g10/7dg20/7ff7fffffffd7f7g30/dg11/7fd7ff5g375/bb1g16/bdffffffff5fffff9bfbf",
  "f3fbg18/1ffddfdg26/7ff5fffbfbg137/7fffffbg11/bfffbfffffff7g27/bfbg22/7bg15/b73g15/d7g1",
  "7/7ffdg20/7ffffffffdff7g10/dg33/dfdg17/bg23/bg11/bg29/dg27/dfdg42/bff99f9fff7fdffd7fff",
  "ffbf3fffffffffdfffffdg23/9fbfffffffff7ffff95f1g14/dffbfffbg13/3dfb3fbfff7fddffffffff3f",
  "3g21/7f5dg13/bff3ffffffffd7ffdf97ffdg23/7g11/bfffb9fffdfdffbbbf3ffff3g11/5ffffbg79/dfd",
  "5fffffdffdfbfffbfffff3fffffffdg33/1g11/7g21/9f1ffbbb3g10/7dff7ddfff7ff7ff3ff3g20/bff1f",
  "f7f5g16/d7g10/dfffff93g14/dff7g17/7dfd7fffff7ff5fdfff7g13/d7f7fff7ff7ff7ffdg17/dg14/7f",
  "d5g15/9g22/19g10/5g23/bbfffffdg19/7fffffffffdf7ff5df7g15/dbdg16/bdff7fffff5dd5ff7ff7g1",
  "6/dfff9dg34/ddfdg46/9fffffdffbg20/5g10/d5g14/bg17/bfd9g16/dffffbbbg11/bff99bffffddfff9",
  "fbffffbfbg16/dffffddg15/b99fffffffffdfdfff9f9bg22/bb3g10/39ffffffff7ff7ffffffff3ff3fff",
  "fffff5f5fff19f1g31/d5df7g19/dff7g20/dg15/7g23/7ffff5dg29/5ffff7g134/dff7ffffff7g10/7df",
  "d7fffff5df5g11/7g10/7fff5ff7g38/df75g16/37ffbff7g10/3fff3fbffffff7ffffffff3f37ffffffff",
  "7fffff3g41/7f3g16/bg21/b3bffff7dfff91bg16/7ffffff9fffffdg27/dddfff95g136/dfdb9g16/bff9",
  "1ddffffff7ffffffff3fb3g14/3ff3ff5dg15/b9df1g153/b3fffffbg11/bdfffdfffffdf5fbfbffffffbg",
  "16/dg23/d75g11/7f9fb7g16/dbffffff7g14/bf9ffffff7g10/7fffffffffdf7fffdffdffffddg26/dff5",
  "ffd9f5g12/"]

/-- Packed bitset 43 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask43 : Nat := sunMask% [
  "ffff7g51/7g47/7ff5g375/bbbg17/dg14/dbfbffffbg18/1fffffdg26/7ffdfffbfbg143/bg11/bfffbg3",
  "5/bfbg22/7bg15/b73g16/7g17/7ffdg20/7ffffffffdff7g46/dg255/dffffffbg13/7g21/bf7g21/7f5d",
  "g26/7fffff7ffdg23/7g15/b9ffffffffbfff3ffff3g11/5ffffbg79/dff5g20/7g75/df5ffffbbg10/7df",
  "fffdg12/3g23/1ffff5g28/dfffffdg15/dff7g17/7dfd7g10/dfff7g14/7f7fff7ff7ff7ffdg35/dg15/9",
  "g22/3bg10/5g23/bbg25/7fffffffffdffff5dg17/dbg21/7g31/dfff9dg34/ddg48/dffffffffbg20/7g1",
  "1/5g34/d9g16/dffffbbg15/d9bfffffffff9g25/dg21/bbbfffffffffdfdfffffdg24/b7g10/bdg23/7ff",
  "ffffff5fdfff59f5g32/5dg24/7g36/7g28/7dg29/dffff7g134/dff7ffffff7g10/7dfd7g20/7g10/7fff",
  "5ff7g38/dff5g158/bg10/91g24/dg33/ddfffff5g139/bbg16/bfff7g20/7g14/7ff7ff7g16/bfff7g153",
  "/bg35/bg65/bg17/dbffffff7g14/bf9g17/7fffffffffdf7fffdffdffffddg26/dffdffd9f5g12/"]

/-- Packed bitset 44 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask44 : Nat := sunMask% [
  "ffff7g18/dg34/7g30/dg13/dfff5g377/9g17/dffffffff5fffffdbfbff7g20/1g32/7ffdfffbfbg256/7",
  "g17/7ffdg20/7ffffffffdff7g88/bg11/bg29/dg29/dg45/bffffff7g11/bf7fffffffffdfffffdg35/7f",
  "fff95f7g14/dg20/7ffbffffffffdg33/7f7g27/7ffff97g38/bffffdfffdfdfffbbf3ffff7g11/5g184/9",
  "f5fffbg12/7ffffdfffffff7fffff3g23/1g39/97g14/dg20/7dfdffffff7ff5fdfff7g14/7f7fff7ff7g2",
  "3/dg14/7ff5g15/bg23/bg34/bg26/7g14/7ff7g160/dfffffdffbg20/7g10/d5g32/bfdg17/dfffffbg15",
  "/9fbfffffdfff9fbg29/dg17/9g11/dfff9g25/bg13/9ffffffff7ff7ffffffff3ff3ffffffff5fdfff1df",
  "1g32/5dg24/7g36/7g28/7dg29/dffff7g134/dff7g17/7dffffffffdffdg11/7g10/7fffdff7g38/df7dg",
  "135/bg21/bfbfffffffff91bg23/dfffffdg28/ddfff95g136/dfdf9g19/9fddffffff7ffffffff3ff3g14",
  "/3ff3ff5dg15/bbff3g173/dfffdfffffdfffbfbg23/dg23/dfdg13/9fbg17/dg31/7g10/7fffffffffdf7",
  "fffdffdffffddg26/dffdffddf5g12/"]

/-- Packed bitset 45 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask45 : Nat := sunMask% [
  "g11/7g43/dg45/7fdfff5g377/9g17/dffffffff5ffffffbffff7g20/1g32/7ffffffbfbg277/dg29/dg91",
  "/bg11/bg29/dg29/dg271/7g16/dfffdfdg23/dg186/7fffff3g109/dg21/dfdffffff7ffdg19/d7fffff7",
  "ff7g38/7ffdg15/bg23/bg34/bg26/7g11/7ff7ff7g201/dg33/bfdg17/dg21/9fbfffffdfff9fbg23/dff",
  "fffdg15/bfbg11/dfff9f9g25/3g11/9ffffffff7ff7ffffffff7g13/dffffdg34/5df7g19/dg23/dg39/7",
  "fffffdg29/5g139/dfffffffff7g11/dffffffffdg29/dff7g38/dffdg157/bfbffff7dfff9fbg16/7ffff",
  "ffdfffffdg29/dfffb7g398/dfffdfffffdfdfbfbg23/dg39/9fbg17/dfffffff7g16/dffffff7g20/dfff",
  "ffdffdffffddg26/dff5ffd9f5g12/"]

/-- Packed bitset 46 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask46 : Nat := sunMask% [
  "g11/7g10/7g33/7g44/7ff7ff5g377/bg17/dg14/9bffffbfbg18/1g32/7ff7fffbfbg155/bfffbfffffff",
  "7g27/bfbg23/bg15/b73g37/dg121/bg69/dfdg144/bfffbg13/bg21/bfbg23/7g14/bff3fffffffff7fff",
  "ff7g26/7g16/9fffffdffffff7ffff3g11/5g108/7g75/df5ffbfb3g10/7fffffdffffff7ffbff7g23/9ff",
  "7f5g28/dfffffd7g14/dg20/7dfdg15/7g13/d7f7fff7ff7g57/bg23/bg34/bbg25/7g11/7ff7g18/dbdg2",
  "7/df5g22/dffffdg84/dfffffdg23/5g11/5g14/bg19/d9g16/dffffbfbg11/bffdfbfffffdg12/bg16/df",
  "fffdg16/bbbfffffffffdfdfffff9bg23/b7g10/bdg11/7g11/7ffffffff5fdfff59g34/5df7g22/7g60/7",
  "ffff7dg29/5ffff7g134/dff7ffffff7g10/7dg11/7g11/7g10/7fff5ff7g38/dffdg16/77ffbg35/bf77f",
  "fffffff7fffff3g41/7f7g40/bg10/bbg16/7ffffff9g33/dddffff7g398/dfffffffffdfffffbg23/dg25",
  "/7g11/7fffbg17/dfffffff7g23/7g20/dfffffdffdfffffdg26/dff5ffd9f5g12/"]

/-- Packed bitset 47 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask47 : Nat := sunMask% [
  "fefff7fefff7fff7f7fffdg23/7f7ffffffff67ffff7g26/7ffffffffe7f7ff75f5g374/9bfbffbfbbfff3",
  "fffff77dg14/9bfdfbbf3g21/dffdg26/7ff5fff3f9g143/7fff7fffff66efffbg11/6fffff7g11/eeffff",
  "affffff7g30/efff377g15/dg17/57ffdffdg16/77fffffffff5f5fff7fffffdg29/7fffff555g254/cef7",
  "ffeafebfafffeffff6g20/bbf7affffffff7g10/e6f4dg13/bg18/7ff9g20/efe7fafffefff2affffb9fff",
  "ffffffeff7fbe22g11/4fffdeg79/cfd5g11/6ffeffeff6g14/5g35/effeg21/4f3g15/c6dff7fdfffffff",
  "ff2ff5g20/3fffff6f4g28/dfffff5dg21/efeffefffeffff6efd7g14/7g13/d6f6fff7fffff6g20/7g33/",
  "beafffffffff7fffffb6fff3bg10/6ff6g20/bbffffffeg16/777g11/eff73g16/b5bdfffffffef6f6g20/",
  "c6f4g15/6cfffddg34/cdfeg25/efffffafffffff7ffffffdg28/75g11/5g14/bf7g11/7fffff51g16/cef",
  "ffffaffffefffff4afff9f9g16/eag16/cffffffeg15/bg12/5fffffd9g23/b7fff2fefff9acg21/bb7fff",
  "fffff5ecfff59g33/d45f4g21/66g10/7ffffff7g16/6f7g15/77ffffeffffff6dg17/7fffffffff7f5fff",
  "777g133/d8f6fffafa3fbffffffff7dfd3g20/7g10/6fff1fffffffcdg32/dff1g14/e276ffbff7fff3f7f",
  "ff2feff3bg11/2f6ffbb77ffffffff7fffff3affffefeg15/b3g16/737g15/91fffffffffafffffff4ffff",
  "bbg10/b3g17/6fffffbfffeg29/df5ffffdg16/ef8f9fffffbfafafefffffdfffbg11/bfefffbfag15/dg2",
  "1/bfbg11/dg21/efbaafffffffbf3f7fff2efff7g18/2a3g14/7afffe6feg14/bf3f7g151/efafffefffff",
  "ffbg23/bg27/eg37/9g16/9dg11/eg10/bg11/9ffffff2g10/c6ffffdffffffffdg26/cff5ffd1f5g12/"]

/-- Packed bitset 48 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask48 : Nat := sunMask% [
  "feg13/7g29/7g10/6fffff7g35/e7g391/bfff7fffff7g21/bg54/7ffffff7fbg273/7g83/77g254/eg41/",
  "bfffeffffffff7g11/6g35/7g23/effffefffefffabffffbbfffffffffeffffbfbbg196/6g34/eg29/ef7g",
  "34/7g22/effffeg48/7fffff6g66/7fffffbfffffbg10/eg24/bg23/77g16/3g17/7bffffffffef6feg21/",
  "7g17/7g40/effeg31/ag56/7g35/3g16/effffffbffffefffff6bfffffbg16/eg17/eg35/7ffffffbg23/b",
  "ffff6fffffbbeg21/bbfffffffff7effff7bg59/67g10/7g23/6g17/7fffffeffffff7g28/7fffff77g143",
  "/bbfbg48/7g44/bg15/27efffffffff3fffff2fefffbg28/7ffffffaffffeg18/3g16/777g26/ag85/7g14",
  "1/effbg10/3fffff2ffff7g18/7bg15/7afffeeg18/3g155/bg11/bg23/bg65/bg29/eg29/6g10/eg41/ef",
  "fffff7g14/"]

/-- Packed bitset 49 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask49 : Nat := sunMask% [
  "g15/7g29/7g10/77ffff7g36/7g383/bfbffbfbbfff3g22/bbffffbfbg51/7ffffff3fbg147/7g11/bg17/",
  "7g17/bg78/7g22/77g11/7g46/77g261/bffffbffffffff7g21/bf7g21/7f7g33/7g28/bg13/bbg16/73g1",
  "1/7g184/7g34/bg31/7g34/7g36/7fff7g31/7fff7fffff7g54/bfbfffffffff7g10/bbg34/bbg41/3g17/",
  "7bg10/7g41/7g75/bg43/77g11/7g16/7g11/7fffff73g23/bg11/bg23/bg52/7ffffffbg23/bffff7ffff",
  "ffbg33/7fffff7bg59/77g10/7g41/7g12/7g28/7fffff77g137/7g17/7fff7g31/7fff7g60/37fffbffff",
  "ff3g10/bbg28/7ffffffbg22/b3g16/737g16/7fffffffffbg12/bg11/bg60/7g144/bbfffffffff3g10/7",
  "g18/7g16/7bffff7g18/3g155/bg11/bg23/bg65/bg40/bg18/7g59/7g14/"]

/-- Packed bitset 50 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask50 : Nat := sunMask% [
  "g11/7g35/7ffffffff77ffff7g26/7g11/7ff77f7g374/bg19/7g15/bfffffbf3g51/7ff7fff7fbg159/bg",
  "11/7g23/bg41/b77g34/7g22/77g11/7g46/7g262/bffbg32/bffbg22/7g14/bg18/7ffbg23/7g15/bbg12",
  "/7fff73g11/7g108/7g14/7g60/7g18/7g15/bff7g20/3fffff7f7g34/7g36/7g18/7g14/7f7fff7fffff7",
  "g20/7g33/bg23/bg13/7g20/bbg25/7g14/77g16/b7bg34/7g17/7g119/77g11/7g14/bg19/7bg23/bg11/",
  "bg23/bg39/bg19/bg23/b7g10/bg24/7ffffffff7fffff7bg59/77g52/7g12/7g30/7fff77g137/7ffffff",
  "7g10/7g24/7g10/7fff7g44/7g16/77ffbff7g27/7f7ffbf77ffffffff7fffff3g41/777g40/bg10/bg18/",
  "7fffffbg35/7g144/bbg56/7fffff7g16/bfff7g153/bg35/bg65/bg16/bg42/7g59/3g14/"]

/-- Packed bitset 51 in the quad geo6r05neg y certificate. -/
noncomputable def certificateQuadGeo6R05NegYMask51 : Nat := sunMask% [
  "fefffffeg48/6fffff7g35/e7ffff77g384/bbfff7g82/7ffffff7fbg147/7fffffffeg15/6fffff7g11/e",
  "fffffaffffff7g30/efff37g374/eff7ffeeffbg35/bffffffff7g10/eg17/bg18/7ffbg20/effffefffef",
  "ffffffffbbfffffffffeffffff73g16/eg179/6g34/eg29/ef7g34/7g22/effffeg48/7fffff6g54/bfaff",
  "fffffff7g11/bg10/eg24/bg41/7g17/7bffffffffef6feg21/7g17/6g40/effeg25/efffffag43/7g12/7",
  "g14/bg13/7fffff73g16/effffffbg11/bg22/ebg16/eg35/7ffffffbg23/bffff7ffffffbeg32/7effff7",
  "bg59/67g10/7g41/7fffffeffffff7g28/7fffff77g137/7fffeg53/7g59/e27efffffffff3fffffffefff",
  "bg28/7ffffffag23/3g16/777g26/bg85/7g21/efafffffffbfafafefffffffffbg11/bg93/bf3g46/7aff",
  "feeg16/bf3g155/bg11/bg23/bg65/bg29/eg29/7g10/eg41/effffff7g14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3600/"])
private noncomputable def m2 : Nat := certificateQuadGeo6R05NegYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo6R05NegYMask1
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := certificateQuadGeo6R05NegYMask2
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R05NegYMask3
private noncomputable def m8 : Nat := certificateQuadGeo6R05NegYMask4
private noncomputable def m9 : Nat := certificateQuadGeo6R05NegYMask5
private noncomputable def m10 : Nat := certificateQuadGeo6R05NegYMask6
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := (sunMask% ["g3600/"])
private noncomputable def m13 : Nat := certificateQuadGeo6R05NegYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := certificateQuadGeo6R05NegYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo6R05NegYMask9
private noncomputable def m16 : Nat := certificateQuadGeo6R05NegYMask10
private noncomputable def m17 : Nat := certificateQuadGeo6R05NegYMask11
private noncomputable def m18 : Nat := certificateQuadGeo6R05NegYMask12
private noncomputable def m19 : Nat := certificateQuadGeo6R05NegYMask13
private noncomputable def m20 : Nat := certificateQuadGeo6R05NegYMask14
private noncomputable def m21 : Nat := certificateQuadGeo6R05NegYMask15
private noncomputable def m22 : Nat := certificateQuadGeo6R05NegYMask16
private noncomputable def m23 : Nat := certificateQuadGeo6R05NegYMask17
private noncomputable def m24 : Nat := certificateQuadGeo6R05NegYMask18
private noncomputable def m25 : Nat := certificateQuadGeo6R05NegYMask19
private noncomputable def m26 : Nat := certificateQuadGeo6R05NegYMask20
private noncomputable def m27 : Nat := certificateQuadGeo6R05NegYMask21
private noncomputable def m28 : Nat := certificateQuadGeo6R05NegYMask22
private noncomputable def m29 : Nat := certificateQuadGeo6R05NegYMask23
private noncomputable def m30 : Nat := certificateQuadGeo6R05NegYMask24
private noncomputable def m31 : Nat := certificateQuadGeo6R05NegYMask25
private noncomputable def m32 : Nat := certificateQuadGeo6R05NegYMask26
private noncomputable def m33 : Nat := certificateQuadGeo6R05NegYMask27
private noncomputable def m34 : Nat := certificateQuadGeo6R05NegYMask28
private noncomputable def m35 : Nat := certificateQuadGeo6R05NegYMask29
private noncomputable def m36 : Nat := certificateQuadGeo6R05NegYMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo6R05NegYMask31
private noncomputable def m37 : Nat := certificateQuadGeo6R05NegYMask32
private noncomputable def m38 : Nat := certificateQuadGeo6R05NegYMask33
private noncomputable def m39 : Nat := certificateQuadGeo6R05NegYMask34
private noncomputable def m40 : Nat := certificateQuadGeo6R05NegYMask35
private noncomputable def m41 : Nat := certificateQuadGeo6R05NegYMask36
private noncomputable def m42 : Nat := certificateQuadGeo6R05NegYMask37
private noncomputable def m43 : Nat := certificateQuadGeo6R05NegYMask38
private noncomputable def m44 : Nat := certificateQuadGeo6R05NegYMask39
private noncomputable def m45 : Nat := certificateQuadGeo6R05NegYMask40
private noncomputable def m46 : Nat := certificateQuadGeo6R05NegYMask41
private noncomputable def m47 : Nat := certificateQuadGeo6R05NegYMask42
private noncomputable def m48 : Nat := certificateQuadGeo6R05NegYMask43
private noncomputable def m49 : Nat := certificateQuadGeo6R05NegYMask44
private noncomputable def m50 : Nat := certificateQuadGeo6R05NegYMask45
private noncomputable def m51 : Nat := certificateQuadGeo6R05NegYMask46
private noncomputable def m52 : Nat := certificateQuadGeo6R05NegYMask47
private noncomputable def m53 : Nat := certificateQuadGeo6R05NegYMask48
private noncomputable def m54 : Nat := certificateQuadGeo6R05NegYMask49
private noncomputable def m55 : Nat := certificateQuadGeo6R05NegYMask50
private noncomputable def m56 : Nat := certificateQuadGeo6R05NegYMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9070]
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 30 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [38267, 219407, 63095, 230805, 37552, 49461, 76, 248681, 90929, 9196, 142, 40302, 91387, 100617,
    54345, 214874, 33627, 38285, 63272, 202228, 30000, 75813, 230856, 249174, 235661, 100691,
    40920, 224844, 40871, 222145, 48252, 109561, 55011, 55035, 22661, 22697, 31130, 246945, 49592,
    103392, 86284, 33837, 127253, 153117, 272456, 63688, 184823, 226065, 120108, 346192, 222117,
    214954, 85844, 164415, 313803, 63660, 55877, 236610, 155291, 49662, 52985, 153736, 31383,
    111979, 23197, 50940, 63912, 243093, 113828, 196725, 98515, 76212, 114166, 63839, 222267,
    272802, 120502, 215130, 27867, 207018, 35710, 219554, 120317, 1106, 76772, 248910, 55690,
    34816, 64575, 232566, 197425, 51653, 51289, 241046, 209125, 86905, 155168, 303599, 64428,
    222245, 260738, 64719, 160584, 234866, 243072, 10264, 1063, 131374, 137326, 41152, 131665,
    240884, 303602, 38434, 164754, 136205, 10549, 159332, 234832, 120565, 226165, 1223, 64286,
    41112, 1675, 114337, 249245, 120408, 23902, 236085, 137461, 66548, 145917, 3489, 302562,
    181437, 57824, 83687, 131116, 1392, 75887, 104420, 117870, 86841, 41431, 143173, 262134,
    14194, 3374, 2425, 78100, 166090, 207216, 41464, 146455, 65871, 221808, 137504, 54433, 136693,
    185588, 185936, 220137, 171304, 166781, 57191, 100955, 144870, 12178, 247326, 1866, 251141,
    42114, 186134, 2072, 77383, 65450, 43186, 240822, 57068, 101588, 165491, 35964, 100026, 41770,
    12042, 65281, 134219, 2354, 146932, 173380, 195282, 82603, 2512, 11703, 151984, 11803, 25333,
    121505, 24506, 191601, 242120, 181698, 81388, 267466, 251066, 36233, 14321, 66085, 163467,
    98910, 25625, 37395, 36259, 85468, 163335, 222427, 42455, 39480, 43387, 4495, 40528, 66873,
    110084, 203799, 98974, 121729, 293905, 171507, 128585, 177045, 200416, 93240, 123116, 28649,
    39082, 339796, 41976, 251824, 133803, 209825, 59113, 77101, 36220, 84160, 90119, 128194,
    80965, 15183, 283081, 25466, 57208, 192256, 191889, 130074, 147527, 101638, 231487, 247527,
    35404, 112612, 33963, 110043, 3588, 250332, 232726, 134263, 122257, 43433, 232878, 189157,
    203260, 247580, 232747, 175743, 138210, 67963, 206451, 39533, 42544, 84264, 326539, 87283,
    148060, 66952, 94210, 148073, 271213, 258845, 101820, 14764, 159262, 122436, 122456, 249419,
    238228, 3018, 201712, 138301, 78550, 136316, 105585, 105614, 3056, 25764, 279842, 121870,
    67169, 171566, 316356, 175667, 153011, 77707, 201594, 77054, 112928, 236798, 39680, 33817,
    153979, 14104, 105840, 166676, 38693, 231461, 37385, 238077, 297707, 13248, 210174, 267485,
    4407, 308852, 66843, 115225, 223674, 267401, 138526, 39492, 92390, 83720, 68560, 58869, 58420,
    165613, 343972, 115292, 67974, 119228, 290657, 165722, 263394, 110247, 243669, 191994, 53201,
    112902, 273018, 256358, 122547, 338081, 177086, 161834, 171575, 192024, 270143, 48626, 68862,
    294740, 85992, 216129, 198130, 25018, 70830, 134338, 264013, 162125, 360742, 204377, 244657,
    293649, 236361, 186822, 344365, 304211, 232216, 291667, 344395, 320005, 270521, 287797,
    345117, 273544, 140214, 297206, 189493, 84738, 344414, 130637, 297431, 254337, 327763, 328056,
    59829, 208504, 6817, 206843, 271758, 265841, 344504, 196417, 26428, 322376, 289609, 84779,
    145641, 39816, 231531, 7169, 128857, 140443, 172041, 167971, 208684, 182429, 135596, 254403,
    346029, 193775, 7305, 344571, 239123, 217564, 45803, 344578, 100197, 232282, 277032, 79339,
    145168, 285938, 341312, 232293, 309161, 254490, 189564, 187228, 326757, 46079, 214176]
private theorem eq2c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -2, -1) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [217774, 152808, 228689, 305972, 343024, 60205, 194028, 336441, 306729, 179243, 268829, 158211,
    277129, 187438, 60393, 268867, 273910, 348789, 141027, 334539, 179403, 254715, 124880, 46345,
    200548, 72857, 245596, 302960, 315778, 252105, 236666, 8124, 150597, 217978, 224630, 8253,
    312808, 314220, 308223, 241879, 19278, 279525, 330059, 96821, 344647, 320128, 316613, 326165,
    46915, 280915, 294486, 274119, 73333, 179881, 194314, 286267, 321117, 269244, 353189, 336732,
    125658, 252408, 172356, 322621, 264617, 305695, 269303, 194361, 125744, 141556, 97041, 335918,
    258368, 194369, 26920, 354041, 61598, 73541, 20113, 296054, 160890, 20199, 360764, 234348,
    141832, 180115, 81972, 274208, 143818, 299040, 97481, 187945, 180195, 359001, 199251, 141894,
    229348, 264783, 248464, 200638, 203045, 141936, 189801, 129064, 20360, 141978, 340613, 294619,
    188073, 126239, 218794, 194532, 276077, 274344, 292775, 205452, 314351, 97735, 142214, 329844,
    108407, 274720, 223508, 180855, 108900, 316052, 302464, 117534, 250738, 236513, 229784,
    288909, 266698, 347927, 181030, 312593, 183762, 327292, 281368, 219257, 327108, 278432,
    332324, 339676, 265210, 49373, 172686, 337454, 33454, 248622, 75191, 269877, 281628, 191265,
    126864, 75296, 344791, 37165, 221422]
private theorem eq2c450 : m2c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9070]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -4, -1) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9070]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -4, -3) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [22284, 40260, 9081, 90921, 27462, 126983, 52750, 98407, 246897, 131334, 75523, 100636, 35493,
    91471, 30966, 40906, 232486, 33541, 9380, 103760, 257558, 31015, 27522, 63365, 22617, 111938,
    127100, 206057, 54946, 103387, 144842, 312645, 86780, 113808, 236172, 185095, 164295, 86263,
    271102, 119863, 76081, 185118, 119930, 164340, 242882, 37877, 9486, 83277, 237930, 376, 9641,
    55751, 76364, 155503, 23549, 89545, 88726, 55907, 28385, 219701, 134149, 41186, 51016, 63809,
    89127, 181337, 38529, 935, 22991, 166068, 63300, 170166, 51679, 230880, 10856, 76252, 89348,
    23733, 181356, 181323, 144937, 75994, 9494, 37322, 56009, 23681, 23935, 181385, 120352, 86354,
    261277, 120916, 31553, 100859, 243064, 51322, 63789, 35831, 76446, 35578, 23603, 236605,
    100891, 257541, 64653, 40416, 98567, 57720, 247096, 243417, 287105, 134659, 131513, 165977,
    170983, 22884, 24290, 175464, 76121, 164749, 103458, 56088, 243115, 248943, 132223, 241540,
    98673, 28922, 12307, 165329, 56841, 3519, 65936, 232790, 93640, 258899, 2127, 11228, 38814,
    81290, 220171, 92839, 317106, 119147, 66641, 197996, 77507, 51493, 66931, 265315, 224219,
    41902, 153281, 156380, 78592, 84311, 122743, 112494, 94099, 155470, 219617, 63993, 172854,
    76914, 120802, 28228, 24032, 48570, 112399, 112302, 200325, 105926, 112512, 163137, 252352,
    57231, 109992, 232812, 32303, 40496, 176530, 57269, 98886, 101686, 163584, 57310, 78308,
    37643, 291015, 184214, 251620, 313045, 122317, 110151, 36048, 67888, 203346, 260911, 14676,
    175783, 42568, 267647, 177595, 166369, 41859, 176992, 42665, 287268, 135309, 289163, 42740,
    66990, 67012, 4116, 118380, 165786, 195385, 105629, 155983, 209211, 123061, 226685, 94008,
    220316, 24796, 67318, 106683, 114887, 192374, 173670, 100006, 24992, 136774, 127961, 77917,
    128664, 106856, 43082, 356034, 336775, 360783, 338688, 217089, 285759, 271500, 178776, 140139,
    45066, 283293, 284269, 349969, 328622, 306591, 17717, 143637, 339421, 212562, 193538, 174407,
    212618, 301077, 316226, 324261, 299907, 304346, 355539, 287977, 299920, 359619, 18013, 7323,
    302829, 228462, 153045, 280660, 140729, 79357, 134025, 158147, 301195, 256705, 273894, 349623,
    234068, 182567, 279359, 160361, 161525, 174705, 125272, 168762, 360793, 275557, 294533,
    358251, 85019, 97003, 360810, 187680, 179968, 275732, 19947, 322631, 8822, 169217, 305156,
    158781, 180080, 235586, 90887, 256834, 246018, 299039, 230789, 62108, 110805, 321598, 282455,
    313177, 292740, 311858, 21614, 234759, 292980, 117596, 29742, 75127, 213639, 308588, 336094,
    210583, 318192, 48023, 316175, 188550, 205632, 322923]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -4, -3) (1, 0, 1) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [9070]
private theorem eq6 : m5 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -8, -5) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [29809, 50674, 35275, 37266, 9093, 22476, 221451, 127119, 82050, 55120, 27773, 63406, 75647,
    104197, 54389, 64115, 63123, 40882, 100908, 232525, 9370, 120636, 1143, 257842, 279013,
    127163, 612, 252296, 28406, 55833, 55860, 10600, 3385, 81212, 170665, 232986, 39246, 89230,
    152874, 80390, 112242, 76431, 241176, 32185, 117875, 145522, 35676, 297608, 211760, 134093,
    10326, 10492, 290769, 173165, 183058, 128074, 153327, 41629, 144340, 130335, 57034, 166228,
    159224, 224096, 132550, 242808, 22552, 63867, 103915, 1458, 41387, 170360, 170381, 76265,
    64543, 308615, 134110, 234906, 12303, 226344, 40447, 28539, 196759, 39307, 316371, 241205,
    175727, 147513, 31948, 12642, 31968, 54663, 271312, 252951, 171378, 67130, 198320, 270322,
    122663, 24867, 113910, 66406, 285044, 82716, 251271, 95361, 204635, 183419, 193808, 239255,
    248108, 293355, 141013, 335811, 248434, 218446, 325792, 281186, 234455, 319897, 337494]
private theorem eq7 : m5 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -8, -7) (1, 0, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [29836, 35275, 163378, 22476, 127119, 28103, 206193, 9658, 33580, 27773, 63406, 27954, 55120,
    225687, 104197, 160455, 75647, 54389, 64115, 127163, 80263, 252533, 27607, 713, 55729, 232525,
    40882, 152874, 56219, 41330, 303381, 183253, 89230, 30031, 203207, 136623, 1584, 28406,
    297608, 185172, 279013, 10326, 10600, 78084, 170665, 104134, 31098, 136215, 55923, 1458,
    10284, 211760, 183506, 104297, 12303, 144340, 24029, 130335, 11880, 13157, 147361, 128533,
    13743, 24942, 50755, 80390, 85858, 103915, 251609, 98579, 2155, 213699, 134110, 146774,
    128074, 234906, 41629, 35947, 38972, 28539, 243487, 28243, 252723, 147513, 159224, 177279,
    31948, 114504, 252911, 31968, 78327, 57427, 224096, 265403, 252951, 67130, 85698, 132550,
    114872, 313030, 345069, 251271, 183419, 157815, 270723, 193808, 327325, 132972, 316540,
    202935, 262056, 239498, 298913, 179858, 218446, 269611, 234455, 142490, 352247, 169645,
    319897, 49381, 337494]
private theorem eq8 : m5 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -8, -7) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [29836, 50674, 35275, 91483, 22476, 33580, 28103, 27607, 27773, 104197, 63406, 63123, 206193,
    75647, 152874, 131643, 232525, 40883, 80263, 713, 56219, 127163, 27954, 30031, 41330, 303381,
    256248, 231403, 1584, 55923, 112073, 55860, 164654, 185172, 78084, 170665, 144340, 89230,
    136215, 1458, 64543, 10326, 183506, 146774, 276378, 24029, 130335, 13157, 147361, 270322,
    24942, 104134, 31102, 103915, 76431, 211760, 308615, 215117, 28892, 234906, 153327, 12303,
    120944, 166734, 35947, 220093, 166228, 252723, 175727, 252911, 250465, 203786, 66406, 313030,
    140094, 345069, 251271, 259411, 259467, 265572, 157815, 270723, 193808, 132972, 316540,
    202935, 262056, 8337, 239498, 179858, 62403, 169645, 224831, 299505]
private theorem eq9 : m5 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -8, -5) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22284, 40260, 90921, 95, 75484, 50682, 63123, 100636, 246897, 40883, 83149, 232084, 98419,
    33541, 91471, 30966, 40906, 28103, 103760, 231403, 75772, 22617, 206193, 86263, 113808,
    152874, 27640, 75759, 321810, 312641, 127100, 76081, 131643, 10104, 9452, 91574, 28047, 37322,
    83277, 129413, 63867, 48296, 120068, 242882, 164336, 28385, 80429, 51016, 55860, 76252, 935,
    63300, 63365, 64546, 41330, 181337, 38529, 197404, 33875, 40482, 104134, 9494, 22884, 76811,
    109735, 89348, 64543, 308615, 170338, 55298, 31514, 164698, 55907, 55923, 63789, 112073,
    137264, 257541, 181323, 127594, 129965, 40416, 256248, 127658, 223593, 236605, 82497, 267419,
    11712, 31553, 1632, 89545, 1246, 1448, 1080, 10856, 30170, 164654, 134093, 225752, 28892,
    3385, 192094, 103978, 87027, 120944, 35947, 276378, 166228, 221499, 38706, 170983, 76350,
    76431, 76446, 164749, 279792, 65339, 243417, 165329, 121307, 65936, 232790, 93640, 2127,
    102433, 104678, 241205, 281778, 66641, 147361, 34927, 213804, 339093, 313045, 57416, 195508,
    153281, 156380, 303641, 68226, 177109, 226685, 25821, 94008, 309407, 28673, 67318, 106683,
    303867, 226969, 66406, 94099, 67483, 81618, 241176, 63993, 56088, 80887, 153327, 3519, 56428,
    12378, 318238, 285148, 77442, 175727, 39357, 105950, 89665, 163137, 232812, 266082, 40496,
    77507, 106052, 163584, 243783, 260780, 200776, 250465, 14532, 203786, 333742, 154191, 114571,
    122990, 224092, 181783, 67888, 128467, 225038, 66931, 128491, 260926, 41859, 177613, 301673,
    4686, 42665, 165756, 274889, 118323, 224219, 278734, 118380, 196855, 198320, 147438, 78592,
    42843, 156595, 123061, 198075, 287204, 192374, 52996, 100006, 59098, 313030, 127961, 3190,
    77900, 128664, 105887, 106856, 360783, 140094, 341200, 291654, 178776, 275184, 140131, 230155,
    71249, 322931, 283293, 193403, 211649, 280317, 157564, 305401, 265572, 149948, 301077, 299920,
    7323, 172077, 270723, 327799, 140701, 259799, 193980, 46187, 316802, 7837, 301195, 46300,
    124538, 256705, 212881, 182567, 161525, 239498, 360793, 275557, 359576, 325069, 360822,
    339946, 88066, 275732, 272094, 8822, 356126, 230789, 62104, 260276, 330128, 333195, 194550,
    274364, 348498, 184832, 196924, 302450, 109011, 199911, 301547, 292980, 29726, 29742, 205985,
    360839, 52697, 360856, 341481, 224831, 322883, 322923]
private theorem eq10 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [9070]
private theorem eq11 : m10 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -8, -1) (1, 0, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9070]
private theorem eq12 : m10 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -8, -3) (1, 0, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [29836, 9081, 27462, 75523, 98407, 91483, 131334, 22476, 9297, 219442, 27773, 129876, 360,
    27522, 33580, 63545, 37877, 80263, 22793, 27954, 713, 104197, 54973, 164291, 257558, 54946,
    111938, 63597, 89127, 23208, 38373, 185118, 56219, 181356, 173165, 120916, 27607, 75995, 9486,
    51679, 51322, 230880, 119534, 144186, 145575, 86780, 27671, 1584, 136215, 219701, 111577,
    56009, 56165, 181385, 185172, 211760, 191599, 241540, 98673, 166123, 3565, 147323, 252723,
    13157, 143312, 24942, 129699, 165977, 103915, 87375, 86865, 35578, 76121, 23681, 23603, 23733,
    120352, 275098, 98493, 120802, 326526, 81290, 92816, 220171, 207417, 291004, 305290, 247564,
    267381, 51493, 184214, 251620, 287268, 289163, 42740, 309725, 112494, 173670, 319969, 336775,
    345069, 264114, 285759, 259411, 45066, 284269, 306591, 272264, 259467, 174407, 212618, 287977,
    359619, 79357, 302138, 158147, 262056, 298793, 168762, 134476, 169217, 305156, 90887, 299039,
    110805, 356417, 169645, 188550]
private theorem eq13 : m10 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -8, -3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9070]
private theorem eq14 : m10 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -8, -1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [38265, 90921, 219407, 9081, 40260, 27491, 63123, 49461, 76, 54806, 22476, 40302, 33541, 206193,
    54946, 103760, 28103, 48252, 48221, 91483, 80263, 23208, 63382, 713, 22617, 27607, 75995,
    91471, 27773, 31098, 235661, 33837, 104134, 38373, 152874, 80295, 131070, 170059, 91574,
    134596, 236149, 241969, 170166, 214970, 185095, 9939, 584, 272456, 279720, 75944, 91638,
    55242, 37877, 129900, 250773, 261702, 215117, 1632, 41186, 257061, 231388, 10919, 64428,
    129413, 50940, 28137, 28385, 171011, 100830, 1080, 89348, 241046, 137264, 185172, 86905,
    40416, 176327, 89543, 63789, 252576, 54588, 120350, 257541, 222193, 240216, 131665, 28047,
    80429, 181385, 935, 342883, 112031, 76212, 219701, 230880, 52985, 56165, 76446, 236605, 38529,
    10771, 23603, 265745, 41112, 1675, 136215, 55923, 103915, 1414, 100927, 35318, 164749, 23268,
    1231, 159332, 23681, 152888, 144870, 247326, 252805, 243303, 166068, 247096, 2436, 98673,
    65339, 155729, 154257, 56333, 120777, 243421, 12303, 54095, 25177, 173749, 137461, 229999,
    181437, 29032, 42198, 267437, 136693, 81288, 56591, 184916, 118050, 43226, 175702, 112399,
    252723, 104733, 28892, 53305, 195282, 137355, 57720, 337685, 127632, 143287, 154280, 42114,
    236579, 78130, 266709, 2650, 3519, 284856, 161574, 191860, 170721, 80918, 243159, 42367,
    65581, 127535, 11967, 258646, 197459, 219775, 196609, 35947, 286889, 65871, 282987, 320087,
    232790, 272980, 57068, 224336, 24032, 53378, 86418, 32277, 57990, 105948, 156105, 92882,
    112535, 94157, 57231, 92928, 13157, 251066, 112568, 132381, 57256, 13242, 256291, 138071,
    305290, 211324, 177290, 190259, 263287, 155934, 200942, 287268, 289163, 14824, 201716, 211377,
    24119, 309725, 123061, 94008, 256371, 67297, 35010, 122727, 132167, 24942, 104040, 114968,
    42010, 202654, 202750, 105857, 285148, 111613, 238077, 163137, 81388, 192256, 250944, 297707,
    241295, 85647, 186189, 163584, 103596, 155116, 58237, 39482, 291015, 250464, 105388, 138566,
    32416, 24614, 243637, 326539, 177595, 43561, 101820, 220218, 283114, 165722, 176631, 118323,
    224219, 4072, 243687, 340225, 171507, 48832, 128585, 153210, 256356, 53220, 87613, 78592,
    29249, 177078, 66297, 226685, 263449, 13884, 89071, 115426, 251824, 59062, 58565, 115561,
    4224, 68422, 156004, 132178, 118439, 100006, 136782, 59115, 313030, 82464, 127961, 160962,
    30306, 323270, 77917, 58687, 77142, 106856, 247527, 306193, 29133, 110043, 185674, 252911,
    128288, 15359, 51493, 66843, 210759, 13383, 143218, 51969, 14532, 32381, 189157, 226444,
    203797, 67775, 110151, 102254, 42527, 201686, 234951, 202687, 128442, 53158, 51522, 42568,
    66931, 93978, 154350, 118095, 37459, 118122, 294870, 342095, 156434, 166525, 156663, 106683,
    290182, 4250, 303867, 283045, 192228, 128664, 220396, 157330, 59256, 345025, 353069, 241116,
    244657, 345053, 336927, 316905, 186857, 338689, 345069, 264114, 217089, 268102, 217114,
    345080, 79285, 345090, 140131, 285838, 146127, 358006, 186954, 350179, 259411, 270521, 123545,
    345117, 79297, 45009, 264192, 196883, 160867, 178923, 357403, 331554, 45155, 228198, 353891,
    6498, 280317, 257778, 335700, 59831, 235275, 59857, 259467, 343162, 233731, 71680, 276908,
    6984, 265572, 273608, 7153, 301077, 300326, 287977, 149982, 135570, 7219, 45693, 17938,
    223938, 298358, 124133, 54728, 288019, 270723, 174503, 162200, 153400, 72143, 79339, 18139,
    266249, 79357, 124315, 193949, 344600, 315650, 190806, 329795, 140790, 332893, 131272, 259771,
    95872, 7611]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [245249, 289803, 132974, 193980, 7737, 292052, 60189, 245301, 268747, 350782, 270809, 95997,
    46300, 194028, 200487, 340641, 18634, 145253, 182557, 295848, 140996, 124850, 96200, 72760,
    351626, 262056, 212881, 286977, 224136, 168569, 96603, 345266, 158428, 202988, 61372, 264379,
    182567, 161525, 254906, 345287, 359366, 289976, 335842, 317800, 54288, 290010, 280891, 73085,
    26810, 239498, 8619, 168916, 326165, 130796, 294452, 266365, 260120, 150836, 294533, 144209,
    179858, 284510, 90832, 269253, 174892, 172356, 179968, 332772, 150982, 240945, 8802, 61598,
    8822, 61750, 90887, 284128, 317904, 79877, 314283, 180115, 281150, 126040, 281161, 126082,
    20275, 230789, 299040, 213279, 329639, 218675, 357894, 343532, 203051, 333177, 73971, 20360,
    299118, 209774, 231135, 310366, 310383, 200647, 352183, 274364, 206575, 97682, 230991, 304810,
    21028, 191543, 314372, 129140, 349028, 74712, 264948, 151667, 180919, 196940, 292916, 299235,
    108966, 133435, 234759, 74759, 29669, 341447, 194946, 347927, 40674, 319862, 337430, 355266,
    27276, 255789, 281368, 169645, 219218, 360149, 142664, 142697, 345441, 255923, 240073, 360877,
    333299, 47914, 52699, 200058, 142832, 240124, 188467, 21875, 312637, 98200, 318192, 359686,
    224831, 316175, 299505, 299392, 360887, 281698, 85256, 75296, 53905, 133961, 359702, 22114,
    339786, 169918, 109460, 37165, 221422, 322923]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [29836, 50682, 75484, 33534, 142, 230856, 222145, 91387, 219442, 153140, 202228, 75772, 38285,
    83131, 9494, 33580, 55011, 75710, 27640, 63365, 75562, 27671, 111541, 130025, 22793, 76081,
    88726, 9452, 63300, 203550, 83277, 31320, 252535, 33627, 321810, 131643, 144842, 85844,
    313803, 40906, 246945, 131048, 48296, 63688, 55907, 219409, 120068, 34214, 10104, 120047,
    63597, 104197, 1238, 164336, 63912, 129965, 242882, 164654, 34816, 207018, 185149, 275098,
    181337, 225704, 164415, 10856, 109735, 243093, 120366, 98493, 76540, 120108, 38574, 260719,
    51016, 30170, 131374, 83462, 82189, 191599, 48360, 1584, 56219, 100955, 55810, 63993, 222185,
    38144, 172854, 165355, 184821, 160480, 265793, 89335, 1448, 219927, 103458, 55574, 78059,
    287302, 3360, 209183, 316214, 131116, 243488, 234866, 164690, 240884, 22884, 111577, 242215,
    55877, 120317, 258431, 87027, 78084, 1924, 147142, 152122, 11970, 25625, 249398, 42790, 67318,
    76811, 56088, 257577, 12247, 120916, 153327, 166734, 165329, 77381, 147134, 30400, 39270,
    260813, 65450, 93640, 31553, 132270, 220093, 24029, 2127, 121469, 109797, 101228, 11376,
    260866, 57950, 28582, 112058, 12042, 191897, 147361, 66093, 163467, 34927, 250924, 241323,
    112463, 226883, 267485, 303132, 105367, 37715, 58325, 57345, 58869, 263383, 51560, 14764,
    3992, 290657, 42665, 118345, 130104, 238228, 303414, 53201, 177045, 14874, 106590, 25821,
    123116, 28651, 24843, 166492, 92450, 306232, 94099, 67460, 129699, 81618, 77863, 1360, 104420,
    112073, 104506, 28759, 188882, 84129, 170632, 226353, 276378, 166228, 147323, 104678, 293962,
    176505, 186159, 242120, 39357, 181453, 231744, 36233, 57271, 247564, 84209, 339093, 185734,
    113876, 14658, 57427, 122990, 13481, 68560, 165613, 343972, 115292, 177581, 84264, 216059,
    148073, 202541, 132492, 41859, 263394, 110247, 195508, 278734, 78550, 118380, 221859, 279842,
    81458, 121870, 138749, 152268, 41976, 303661, 25905, 253386, 171721, 85992, 14104, 29415,
    201501, 165115, 43058, 115003, 181891, 123323, 12945, 186791, 140094, 313649, 345677, 155419,
    291654, 345488, 250865, 273544, 244868, 297206, 283293, 123710, 220626, 283339, 306591,
    272264, 305401, 301038, 287944, 128857, 259601, 217564, 305773, 290242, 342871, 356204,
    341312, 140729, 36761, 36779, 328949, 196454, 60158, 46187, 124426, 307266, 316802, 60205,
    190849, 301195, 236433, 124538, 292156, 256705, 60378, 96136, 306784, 218044, 287083, 19434,
    164169, 274119, 360822, 88076, 179931, 141586, 333467, 246003, 237007, 317923, 189755, 62104,
    292683, 205329, 117162, 151200, 330110, 188073, 97575, 330128, 202406, 255366, 196541, 360911,
    108357, 199529, 129188, 108900, 360923, 231662, 345429, 181030, 191564, 265909, 113670,
    188528, 357374]
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22284, 90905, 95, 54790, 248681, 27484, 230805, 91357, 40920, 90937, 100636, 214838, 91424,
    9297, 91452, 30000, 98454, 53931, 40871, 40883, 30966, 27625, 55035, 56224, 31130, 38320,
    113781, 63736, 63660, 55860, 219649, 188715, 111938, 131663, 127253, 114166, 40482, 231403,
    86284, 105075, 120631, 84064, 127594, 11673, 121981, 75887, 234832, 120439, 120408, 134614,
    76265, 170338, 23058, 196725, 170217, 225752, 2425, 137504, 81308, 226855, 36259, 85468,
    293289, 66406, 131131, 34298, 86841, 236610, 181323, 192094, 171179, 203337, 191601, 185588,
    129630, 275354, 307487, 281778, 37385, 191696, 102456, 143312, 98902, 317384, 163335, 251086,
    40528, 105393, 131425, 181783, 295176, 128491, 165756, 85701, 339796, 251159, 115546, 310531,
    77835, 67483, 289297, 329255, 128814, 167971, 160260, 179212, 179353, 330059, 143818, 296199,
    345569, 324206]
private theorem eq17 : m16 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [22284, 35275, 27462, 90905, 27474, 230805, 40920, 98407, 91424, 100636, 130266, 9297, 224844,
    35493, 52942, 50811, 40883, 129876, 49592, 30000, 54973, 38320, 63839, 40871, 30966, 31130,
    22967, 127253, 30031, 257558, 63545, 63660, 231403, 111938, 55035, 22911, 114166, 120408,
    202555, 55860, 188640, 127594, 146774, 55379, 256248, 3565, 166186, 63415, 164291, 86284,
    234832, 55751, 91855, 76265, 145519, 23733, 86711, 23197, 225752, 2425, 144340, 137504,
    326526, 121179, 25466, 143312, 36259, 184214, 170983, 55690, 86841, 308615, 181323, 173165,
    206329, 241540, 78100, 151984, 191601, 129630, 171295, 57921, 109992, 163335, 101686, 31948,
    78308, 235100, 40528, 43433, 105393, 181783, 119228, 200291, 24096, 42740, 42770, 339796,
    173670, 186815, 327736, 208381, 360934, 45066, 328056, 358800, 167971, 359619, 7837, 158147,
    202935, 273912, 348867, 312808, 201962, 8337, 330059, 344905, 180080, 319112, 184832, 315018,
    281628, 48041]
private theorem eq18 : m16 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [257022, 35275, 75460, 90905, 27474, 40841, 98407, 40920, 90937, 258485, 91374, 214825, 214838,
    242815, 30000, 100636, 52942, 242799, 224844, 130266, 111867, 53931, 109628, 40871, 30966,
    31130, 38320, 271102, 1136, 22911, 100735, 257558, 129876, 225687, 27625, 242939, 170112,
    219649, 247015, 146774, 22540, 111938, 27802, 109592, 40451, 145519, 23733, 86711, 55383,
    235697, 164291, 86284, 528, 131663, 23345, 55690, 91855, 10040, 10324, 151953, 240201, 144340,
    172884, 81308, 129630, 307487, 226855, 143326, 166410, 320514, 80767, 10549, 120580, 202555,
    84064, 114166, 181323, 10654, 241540, 85933, 121004, 146987, 162742, 173484, 203337, 185588,
    171295, 77433, 25364, 104742, 281778, 191696, 14321, 93788, 83925, 119228, 109957, 24096,
    238134, 42740, 78516, 42770, 12780, 33787, 339796, 13916, 93386, 29350, 176728, 115609,
    128684, 45066, 358540, 167971, 344533, 359619, 217471, 124090, 289775, 268679, 202935, 265595,
    310267, 197154, 255278, 20576, 360947]
private theorem eq19 : m16 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [257022, 90905, 63107, 27474, 22380, 91357, 98407, 91374, 50811, 214838, 52942, 91424, 9297,
    242799, 119950, 22540, 91452, 98454, 63176, 40883, 53931, 76200, 23616, 231401, 38320, 109628,
    9552, 271102, 302012, 56224, 1136, 84064, 27625, 235940, 161544, 164291, 131663, 27802, 52770,
    105075, 173088, 83480, 127594, 146774, 55379, 113781, 528, 120631, 86660, 10324, 155513,
    23058, 10654, 252817, 123217, 63415, 109592, 23345, 120580, 247015, 86711, 129501, 196725,
    137504, 173452, 172884, 81308, 112183, 104742, 191696, 226855, 165756, 176728, 76307, 80767,
    10549, 131131, 202555, 86841, 275119, 2336, 236628, 163123, 144340, 11661, 48421, 196629,
    121074, 215542, 203337, 191601, 129630, 252775, 307487, 143312, 102725, 251086, 155340, 68522,
    13441, 253184, 295105, 29193, 253275, 166410, 106477, 42770, 12780, 13912, 68353, 310531,
    77835, 58625, 162938, 196642, 45066, 6554, 358540, 283386, 316484, 217471, 248036, 302864,
    179212, 202935, 179353, 297442, 269480, 126137, 136457, 197154, 255278, 296199, 319931,
    126813]
private theorem eq20 : m16 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35275, 29836, 27462, 126983, 33534, 40845, 230856, 100636, 98407, 52942, 160455, 40871, 153140,
    202228, 257558, 30966, 9380, 38285, 31130, 222117, 75706, 33580, 129876, 30000, 55011, 40920,
    55100, 55035, 63406, 376, 75562, 27640, 63365, 40906, 31320, 63300, 9494, 83277, 313803,
    104197, 119930, 89230, 111938, 144842, 55907, 76081, 63415, 111867, 49576, 219409, 85844,
    30031, 10326, 232486, 22967, 175644, 164336, 271102, 120580, 146774, 34214, 164415, 207018,
    86711, 164295, 184823, 234832, 55751, 22911, 181323, 181337, 23197, 86284, 1584, 51016,
    114166, 131374, 98493, 86354, 191599, 55383, 225687, 242882, 76265, 243093, 145519, 23733,
    172854, 183253, 3360, 78084, 33627, 88726, 240884, 56219, 155470, 98579, 1458, 55690, 120352,
    183506, 41598, 120916, 234906, 144340, 131116, 172884, 11970, 120108, 234866, 80551, 38574,
    85858, 170983, 22884, 55622, 10856, 91855, 63809, 55574, 207197, 258431, 144937, 92758,
    287105, 166190, 24029, 147323, 129613, 326526, 24506, 240342, 109797, 235697, 11376, 122547,
    24992, 202555, 63993, 103458, 23935, 206333, 78059, 155575, 82603, 165355, 65375, 77381,
    146987, 39270, 162742, 51778, 147142, 65936, 65450, 93640, 54433, 2127, 11880, 28302, 260866,
    57921, 114387, 317106, 200325, 25466, 189046, 92951, 138455, 147361, 66093, 210174, 81397,
    66717, 101686, 273006, 176904, 184214, 251620, 210082, 84264, 238228, 42790, 153281, 177045,
    12780, 33787, 339796, 67318, 112494, 192374, 33817, 94099, 14104, 51281, 10549, 100859,
    104506, 56088, 241540, 31864, 165329, 38972, 134659, 2072, 200902, 2659, 165023, 243487,
    130335, 166230, 11803, 30457, 92816, 129630, 171295, 104880, 36220, 57950, 14208, 35793,
    281778, 90119, 66637, 226990, 186172, 222304, 14321, 57271, 163467, 98879, 25625, 31948,
    114504, 14392, 78308, 267401, 135210, 235100, 113876, 66895, 14658, 57427, 122976, 67888,
    177542, 115292, 128467, 260911, 177581, 39533, 265403, 241354, 119228, 166369, 271213, 109957,
    263382, 202541, 200291, 43570, 14764, 41859, 24096, 118345, 148168, 42740, 67012, 78550,
    53201, 105614, 195385, 106568, 175667, 177408, 287345, 92458, 51633, 231231, 190168, 41976,
    236798, 25904, 53254, 176728, 115609, 128684, 123323, 12945, 43082, 186815, 313649, 251267,
    336551, 331525, 178763, 178776, 59621, 303326, 360934, 273544, 297206, 45066, 310561, 238974,
    283293, 284269, 217207, 306591, 212562, 319036, 307907, 272264, 193538, 336684, 174407,
    358800, 128857, 167971, 359619, 182429, 17962, 17977, 18013, 7305, 7323, 157815, 307996,
    140729, 268646, 60158, 344156, 60205, 7837, 158147, 316540, 256705, 202935, 60378, 335745,
    273910, 234068, 150597, 348867, 312808, 218044, 8337, 265595, 168762, 19434, 344905, 334708,
    205037, 275557, 274119, 360822, 46946, 283971, 73333, 179931, 246018, 61922, 299039, 319112,
    205329, 199325, 189801, 129064, 20370, 110805, 180350, 180360, 321598, 269611, 33351, 274344,
    20712, 235610, 301443, 196541, 49338, 331143, 339643, 315018, 142490, 74740, 318575, 360975,
    199942, 47794, 225645, 75127, 337454, 308588, 75191, 48041, 185002, 357674, 29767]
private theorem eq21 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [22286, 37552, 131334, 230805, 219442, 35493, 91491, 27522, 22793, 91387, 231403, 49592, 27671,
    127253, 321810, 185118, 164654, 89127, 119863, 224844, 100755, 114337, 51322, 256248, 75813,
    33731, 63660, 181356, 120317, 10654, 119534, 31015, 246945, 285118, 131643, 63688, 24290,
    89335, 76796, 100955, 63839, 207216, 170665, 166123, 109886, 36259, 34927, 123116, 129699,
    63912, 120408, 112073, 78100, 166734, 130442, 151984, 276378, 131513, 191601, 175727, 12042,
    181698, 163335, 226883, 58198, 43433, 263394, 110247, 130104, 41902, 118380, 279842, 42862,
    200416, 68226, 138749, 173965, 270173, 67460, 173670, 336775, 345677, 310924, 304346, 179137,
    72551, 273894, 279359, 330059, 298793, 358251, 141586, 180080, 235586, 62108, 281628]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [88375, 22286, 230805, 258485, 52750, 50755, 91491, 206989, 55120, 312645, 27522, 31015, 612,
    158873, 185118, 51322, 64115, 119863, 75748, 127253, 89127, 214372, 232525, 63225, 75647,
    49592, 63688, 54389, 55729, 215130, 224844, 33731, 41369, 100908, 279013, 181356, 86050,
    173670, 75813, 235956, 236172, 1128, 24290, 28406, 175464, 63839, 151953, 243115, 84091,
    252951, 128533, 173965, 13912, 252533, 34788, 170997, 251609, 76796, 49662, 100955, 112073,
    41629, 12307, 76914, 185929, 188791, 295145, 220171, 36267, 43433, 51517, 48735, 265315,
    41902, 118380, 220296, 155983, 209211, 42862, 200416, 105804, 81556, 323311, 179137, 295839,
    273894, 279359, 160363, 330059, 180080, 235586, 189753, 73957, 342245, 352247, 49381]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [257022, 88375, 75401, 29809, 75460, 258485, 52750, 206989, 219442, 80282, 119836, 242815,
    22793, 158873, 91491, 119863, 27522, 75748, 89127, 64115, 63225, 75647, 388, 49593, 209107,
    103957, 214372, 250943, 232525, 33731, 241196, 41148, 137813, 235956, 27671, 242939, 1136,
    24290, 279013, 134095, 120317, 10654, 131806, 3414, 252951, 173965, 173296, 173670, 252533,
    34788, 75952, 48360, 251609, 89335, 23345, 28406, 56047, 181356, 66548, 240324, 91952, 121074,
    263352, 57280, 58198, 176940, 265315, 42862, 170911, 93386, 105804, 29357, 30553, 43042, 4805,
    244868, 323311, 329112, 71791, 287993, 60317, 179382, 311773, 287083, 279359, 125320, 189753,
    260241, 73957, 20722, 264787, 316325, 281391, 188364]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [257022, 75401, 75460, 83131, 219442, 258485, 164257, 52750, 206989, 80282, 242815, 22793,
    53931, 119859, 75748, 27671, 120158, 209107, 224844, 235956, 388, 86302, 23345, 103957,
    214083, 111541, 242939, 63688, 56047, 219651, 209183, 1136, 114337, 89335, 241196, 134095,
    151953, 120317, 129965, 225704, 10654, 240324, 137813, 156651, 173296, 246945, 252535, 34788,
    285118, 48360, 170997, 10040, 82189, 41611, 102852, 166734, 188791, 121429, 202582, 28582,
    175727, 253178, 300137, 207431, 33963, 58198, 84209, 105367, 343972, 263394, 110247, 166410,
    78516, 130104, 42770, 297675, 42862, 68226, 123116, 138749, 170911, 93386, 30553, 67460,
    336775, 345677, 244868, 283339, 329112, 301038, 287993, 311773, 287083, 125320, 298793,
    277564, 180080, 189753, 260241, 264787, 129188, 281391]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [35275, 257022, 27462, 75401, 29809, 75460, 33534, 52750, 40841, 83131, 258485, 98407, 114061,
    9222, 52942, 100636, 202228, 257558, 9380, 130266, 119836, 219442, 231401, 75706, 75732, 202,
    119896, 242815, 55011, 80282, 9494, 30984, 83277, 40906, 30000, 22793, 209107, 164291, 256895,
    206989, 33627, 31320, 34788, 35512, 144842, 104197, 30031, 111867, 181307, 86302, 23345,
    10324, 34214, 22967, 164336, 164723, 275098, 63415, 120158, 85844, 1584, 181323, 164514,
    240201, 75748, 225687, 80390, 22911, 56047, 103957, 214372, 86711, 388, 63291, 137189, 48360,
    1136, 89335, 40451, 181339, 250943, 252533, 242939, 242882, 98579, 120449, 23733, 134095,
    98493, 27671, 55751, 111558, 242215, 1252, 91855, 219651, 120352, 76291, 120317, 89148,
    183516, 10654, 78059, 3360, 528, 155470, 100859, 55622, 120580, 241196, 248910, 103458, 10040,
    55574, 41148, 241540, 31864, 78084, 120916, 240324, 39270, 93640, 326526, 240342, 137813,
    11970, 76311, 80551, 10549, 104420, 55810, 55877, 104506, 172854, 267344, 166734, 209175,
    144340, 91952, 77383, 146987, 65450, 243487, 121429, 129613, 172884, 11882, 109797, 129630,
    171295, 88472, 57152, 263352, 57950, 58017, 92951, 226855, 286872, 67655, 176904, 250839,
    13536, 106292, 53201, 177045, 195385, 138749, 156651, 173296, 33817, 297552, 67460, 63300,
    85858, 35578, 63809, 10059, 145519, 173096, 131806, 41611, 144937, 166094, 65375, 173774,
    134659, 28228, 165023, 265372, 170706, 220093, 121074, 166208, 166230, 30457, 202582, 76987,
    28302, 173253, 276328, 112058, 189046, 226990, 186172, 138479, 77508, 57271, 163467, 128255,
    115113, 147860, 32310, 226883, 300137, 33957, 78308, 223668, 273006, 3654, 105367, 93771,
    113878, 66895, 122976, 258796, 57444, 265403, 241354, 109957, 110247, 290687, 210120, 105614,
    220296, 12780, 33787, 132132, 42862, 92458, 231231, 105714, 41976, 93386, 25905, 53254, 29407,
    30553, 302619, 29415, 201501, 4805, 176728, 210251, 128684, 12945, 304179, 336775, 345677,
    331525, 162942, 212425, 59621, 244868, 310561, 279416, 345681, 306591, 319036, 71631, 272264,
    305401, 329112, 317131, 281872, 6896, 174407, 334879, 71791, 276973, 359619, 140509, 217471,
    341568, 287993, 305773, 290242, 140729, 268646, 95889, 182490, 60158, 292152, 256705, 179384,
    346089, 317745, 150597, 311773, 287083, 265595, 125320, 46805, 261151, 275557, 310267, 224720,
    332217, 277564, 317898, 246018, 319112, 189753, 182741, 81989, 218721, 142040, 33296, 296619,
    62298, 269611, 231101, 40016, 20722, 264787, 213405, 281391, 293815, 337454, 338590, 311436,
    188528, 272789, 82011, 22105]
private theorem eq26 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [40778, 27474, 29836, 164257, 230856, 153136, 40871, 75562, 38285, 30966, 31130, 55907, 127139,
    76081, 175644, 91586, 313803, 237858, 38322, 207018, 53931, 120108, 164415, 38574, 55690,
    114166, 185149, 76540, 92758, 339796, 94099, 246945, 111938, 27625, 240884, 56219, 114337,
    237115, 251596, 102852, 155575, 165329, 120988, 147134, 120994, 132270, 2127, 11803, 215542,
    215346, 191897, 98879, 235811, 343972, 177542, 177581, 84264, 51558, 41859, 53444, 68226,
    132158, 106595, 327540, 177139, 190168, 165114, 273544, 6554, 341753, 90797, 283339, 268406,
    193538, 283386, 124426, 358586, 205037, 179931, 319084, 197154, 75191]
private theorem eq27 : m26 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [88375, 126983, 9200, 40920, 29836, 153136, 119863, 91491, 40871, 230856, 160455, 75562, 63365,
    158873, 30966, 9373, 175644, 119930, 31130, 75647, 85830, 85329, 64115, 232486, 31146, 226162,
    207018, 376, 120108, 38574, 240884, 23237, 102540, 279013, 66548, 252951, 339796, 94099,
    76081, 111938, 86284, 170997, 127681, 251609, 114166, 247049, 155575, 92758, 2659, 11803,
    14208, 135210, 176940, 67888, 177542, 260911, 177581, 265315, 68060, 41859, 148168, 41902,
    68226, 170911, 51633, 105804, 29357, 4271, 165114, 90797, 268406, 212562, 307907, 60317,
    344905, 334708, 205037, 179931, 350919, 33351, 75191, 117758]
private theorem eq28 : m26 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [88375, 22296, 40778, 9200, 119859, 30966, 158873, 9373, 175644, 119930, 127139, 75647, 163216,
    237858, 10511, 40819, 230856, 31146, 247049, 38298, 53931, 376, 27625, 23237, 279013, 76540,
    236094, 147134, 120994, 215337, 215346, 252951, 85830, 22748, 111938, 86284, 240890, 170997,
    127681, 55690, 114166, 102540, 129501, 303265, 92758, 143193, 120988, 261643, 29041, 215542,
    42447, 135210, 67888, 177542, 41808, 51558, 53444, 293979, 41902, 87592, 68226, 170911, 51633,
    190168, 105804, 94116, 165114, 268406, 212562, 307907, 178989, 150264, 60317, 358586, 310248,
    298792, 46749, 205037, 308314, 277455, 190982, 117758]
private theorem eq29 : m26 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22296, 40778, 27474, 22380, 9200, 29836, 164257, 214838, 91414, 127139, 27802, 120047, 163216,
    237858, 247049, 131374, 10511, 242799, 22748, 91586, 207018, 185151, 49593, 53931, 120108,
    23237, 279013, 76540, 147134, 120994, 215337, 215346, 138881, 24669, 63176, 38322, 9518,
    27625, 102540, 237115, 170138, 129501, 251596, 102852, 236628, 303265, 143193, 120988, 261643,
    29041, 215542, 191897, 41808, 177581, 51558, 53444, 293979, 118345, 165789, 28651, 243402,
    132158, 105804, 211421, 174027, 165114, 6554, 162974, 307907, 283386, 178989, 132890, 150264,
    124426, 164157, 279326, 358586, 310248]
private theorem eq30 : m26 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [40778, 29836, 257022, 75460, 50682, 90905, 52750, 22380, 27474, 33534, 202228, 52942, 83131,
    219442, 91374, 258485, 257558, 231401, 130266, 98407, 35512, 127139, 9494, 214838, 22540,
    214825, 27671, 75706, 75732, 111541, 242799, 98454, 164291, 22793, 33627, 53931, 63415,
    111867, 232535, 10324, 100735, 136168, 63638, 109592, 271102, 10104, 134822, 111558, 1238,
    275098, 240201, 129965, 23616, 28723, 1136, 23345, 207018, 33698, 146774, 30984, 63176, 27625,
    120047, 258399, 170112, 173088, 191599, 528, 242939, 131048, 120580, 40451, 242215, 219649,
    145519, 76291, 151953, 86711, 251596, 120108, 27802, 130025, 242882, 260719, 105075, 1584,
    55810, 247015, 170138, 129501, 10654, 41148, 76540, 101023, 39270, 121981, 320514, 80767,
    56219, 89335, 10040, 131374, 55574, 120317, 236628, 81308, 215346, 104742, 143326, 115113,
    105236, 249398, 118345, 53201, 58625, 129699, 115609, 76311, 164690, 1448, 237115, 10059,
    2336, 78059, 78084, 267344, 209183, 155543, 143193, 147134, 121004, 188791, 261643, 215542,
    109797, 77433, 53136, 314803, 112183, 293962, 28582, 112058, 105926, 231744, 226855, 226883,
    300137, 114504, 51558, 165756, 53444, 148170, 278734, 42770, 14874, 28651, 114819, 92458,
    93386, 211421, 173296, 29350, 67460, 198134, 176728, 10549, 104420, 1458, 202555, 63993,
    35578, 64524, 271109, 31864, 166734, 144340, 146987, 165023, 152122, 220093, 121074, 172884,
    203337, 76987, 129630, 171295, 101228, 176505, 252771, 32266, 121590, 191696, 77508, 128255,
    240385, 181554, 210082, 295105, 130085, 3885, 177581, 216059, 148073, 263383, 129657, 12694,
    110247, 29211, 106401, 166410, 238134, 78516, 130104, 243707, 12780, 33787, 138749, 156643,
    166492, 13916, 270173, 253151, 278751, 303661, 226715, 13969, 68353, 115568, 174027, 89894,
    314895, 302619, 29423, 43042, 185827, 48961, 186791, 320893, 140094, 152345, 345677, 298160,
    298202, 162938, 155419, 45066, 6554, 341753, 358540, 162974, 319036, 295591, 305401, 6896,
    217404, 236932, 283386, 299874, 299894, 316484, 344533, 276973, 140509, 217471, 124090,
    340957, 187106, 239148, 132890, 204721, 348033, 342871, 273772, 305474, 36761, 212741, 328949,
    259735, 302864, 7439, 302883, 259746, 292020, 124426, 335769, 179384, 352786, 346088, 214278,
    310671, 19126, 332510, 287083, 305619, 358586, 265595, 84968, 46805, 73202, 292356, 261151,
    164169, 164180, 355572, 224720, 46947, 179931, 297442, 317923, 180159, 20297, 269480, 110805,
    274276, 197154, 255278, 62298, 113372, 305175, 267236, 229697, 360923, 50605, 293815, 126813,
    360695]
private theorem eq31 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63107, 75484, 113752, 9297, 91414, 38320, 91452, 75562, 63300, 55011, 55907, 91387, 76081,
    76200, 131643, 164336, 120068, 56224, 160936, 91424, 152991, 203550, 321810, 131663, 313803,
    297372, 114154, 22748, 10856, 235940, 64663, 34214, 9452, 63688, 56745, 77421, 161544, 113781,
    30170, 84064, 243093, 299530, 211054, 120916, 123217, 105804, 81618, 4787, 119933, 31320,
    184821, 52770, 1360, 103458, 38144, 87027, 258715, 176479, 165329, 153265, 93640, 132270,
    173452, 118075, 307487, 12042, 147361, 66093, 57271, 163467, 102725, 267485, 13441, 253184,
    109956, 41859, 263394, 13672, 67140, 13797, 243402, 175484, 122803, 24952, 105831, 291654,
    26321, 283339, 217253, 290242, 256691, 60158, 317898, 136457, 330110, 334576, 108886]
private theorem eq32 : m31 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [35275, 40841, 100636, 230856, 9380, 30000, 75562, 76081, 164721, 38320, 55011, 55907, 119836,
    38285, 63300, 225687, 164336, 146690, 185149, 85844, 313803, 22748, 63688, 10856, 243093,
    163303, 34214, 127037, 120158, 144842, 76606, 22911, 30170, 93640, 246945, 75748, 23733,
    38144, 172854, 120916, 65450, 56941, 2127, 137813, 11970, 66093, 81618, 31320, 63655, 184821,
    240884, 249245, 55877, 103458, 222185, 188882, 176479, 165329, 65375, 243487, 132270, 104678,
    129613, 307487, 147361, 163467, 102725, 343972, 84264, 241354, 109957, 41859, 263394, 210120,
    78550, 105614, 3056, 67318, 231231, 24952, 165115, 128684, 251267, 212425, 283339, 345681,
    272264, 167971, 359619, 287993, 290242, 140729, 182482, 60158, 310267, 332217, 334576, 231662,
    337454, 188528, 272789, 29767]
private theorem eq33 : m31 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22296, 29809, 37185, 35275, 75484, 38322, 164721, 55011, 100636, 91414, 225687, 209107, 160936,
    185151, 232525, 113752, 85844, 152991, 119836, 22748, 185077, 63291, 9518, 50884, 22911,
    163303, 10511, 75748, 63334, 120158, 163216, 63655, 219551, 181323, 120916, 120943, 240324,
    137484, 183041, 93640, 77421, 137813, 123217, 105804, 24952, 158, 104527, 75893, 10856,
    102540, 103458, 279013, 23733, 188882, 236110, 176479, 163123, 65375, 196629, 65450, 243487,
    102914, 215337, 276328, 147361, 66093, 102725, 93771, 41808, 138881, 241354, 109957, 24669,
    105581, 13701, 105614, 243402, 175484, 105714, 154426, 105831, 271233, 4787, 165114, 128676,
    251267, 299683, 340340, 230156, 345681, 233704, 307907, 272264, 271737, 45424, 334879, 341568,
    287993, 290242, 256691, 140729, 182482, 60158, 317745, 199195, 310248, 246018, 337454, 188528,
    272789, 82011]
private theorem eq34 : m31 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [221768, 22296, 37185, 80222, 34190, 63107, 75484, 248680, 113752, 91452, 232525, 9518, 162345,
    91414, 76200, 63300, 131643, 27578, 152991, 321810, 131663, 55003, 22748, 76081, 164721,
    114154, 64663, 91387, 91424, 63334, 9452, 120158, 184821, 120529, 120449, 243093, 219551,
    56745, 119933, 1540, 10424, 104527, 30170, 1191, 176479, 196629, 147361, 102725, 253184,
    138881, 109956, 263394, 24669, 13672, 253436, 243402, 123217, 105804, 340340, 346303, 291654,
    230156, 217253, 45424, 287993, 256691]
private theorem eq35 : m31 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [9081, 90905, 80204, 40260, 50682, 29836, 80222, 63107, 27484, 54806, 75484, 91357, 33534, 158,
    91387, 63176, 9297, 83131, 119950, 91424, 91483, 91452, 161544, 75772, 75813, 225994, 103392,
    713, 111541, 27625, 98454, 75710, 38320, 76081, 22661, 76200, 33837, 40954, 130025, 22793,
    63300, 22697, 206057, 113781, 229981, 9666, 170010, 131663, 131643, 9795, 131070, 1632,
    105075, 104952, 56224, 134614, 197251, 225889, 276154, 10104, 91574, 250775, 63736, 313803,
    242882, 109628, 9552, 109592, 312641, 196771, 297372, 52770, 56219, 134822, 160914, 170312,
    9949, 184821, 1414, 232537, 82344, 84064, 242215, 55677, 76212, 219589, 237115, 23268, 219701,
    49662, 127451, 252576, 28454, 10828, 63789, 249245, 131131, 85399, 309376, 345729, 155513,
    35681, 209819, 10685, 161560, 207018, 33695, 206078, 131142, 151953, 130393, 23521, 129501,
    76540, 30170, 85908, 155503, 10919, 223583, 163415, 41227, 76186, 305898, 49918, 230880,
    243093, 82189, 131085, 223542, 23616, 76502, 38513, 234859, 89454, 238023, 53082, 160565,
    3329, 155720, 98673, 1878, 92117, 173452, 144141, 271272, 170416, 137989, 325875, 101464,
    207065, 226284, 200218, 176387, 309693, 257577, 56745, 12303, 54087, 165329, 137461, 65959,
    196629, 165410, 137734, 25300, 293962, 120394, 207048, 89474, 104597, 41535, 65209, 53065,
    147056, 271109, 2425, 184179, 170632, 236628, 137455, 209183, 24001, 78140, 121004, 146468,
    25293, 56428, 12397, 121469, 81308, 76987, 263260, 77433, 112181, 112058, 231461, 226855,
    181554, 290600, 303132, 14436, 13441, 253184, 166832, 130093, 306209, 148073, 51560, 265412,
    78558, 106477, 211377, 159282, 313030, 113028, 101124, 112265, 88984, 117977, 114234, 307384,
    215447, 163123, 226353, 78113, 56812, 220057, 215490, 39270, 48421, 135102, 230878, 81288,
    224458, 203337, 252775, 170766, 86418, 102682, 215742, 57986, 181453, 283033, 122048, 102456,
    143326, 274505, 13336, 112463, 42455, 213804, 222433, 155340, 32381, 122321, 77585, 110187,
    51539, 263383, 153357, 309527, 101820, 41859, 53459, 224219, 13672, 249398, 111321, 118345,
    127898, 118380, 156380, 67169, 173226, 66297, 276426, 113901, 110335, 253386, 15025, 290182,
    224478, 12928, 43058, 105892, 99719, 258715, 144911, 154280, 92788, 155556, 146997, 57068,
    101228, 191897, 92995, 176530, 138071, 85469, 241323, 267381, 138526, 58307, 247580, 226436,
    185734, 78367, 93788, 113876, 58845, 226610, 165592, 91092, 58869, 57458, 138242, 177559,
    210859, 48583, 3992, 2972, 165737, 198298, 165756, 257634, 198314, 119765, 130104, 42806,
    147690, 147714, 53220, 14874, 39102, 166492, 123217, 43694, 105784, 15109, 15130, 297552,
    24952, 67460, 202742, 289297, 118157, 58687, 12959, 67576, 200776, 232878, 251795, 128391,
    171336, 177581, 138314, 24119, 85701, 132144, 176672, 12877, 58625, 198125, 326563, 99119,
    279122, 352504, 296839, 340452, 183371, 334725, 333393, 332982, 358132, 275904, 305066,
    207727, 329360, 236919, 339837, 99135, 313842, 5089, 263593, 192628, 263600, 204077, 44001,
    139509, 103065, 233211, 16029, 345819, 16039, 306331, 329962, 225213, 276609, 238581, 329974,
    148718, 69862, 113163, 346832, 148762, 357733, 198528, 227362, 343109, 335567, 111404, 224526,
    345867, 148873, 222821, 110607, 299607, 280133, 154643, 211564, 192960, 16535, 116664, 259310,
    233409, 279389, 339272, 282814, 167598, 238761, 360986, 186625, 16930, 338233, 345966, 247764,
    268052, 330288, 309854, 162080, 259345, 317586, 309860, 178654, 224573, 244636, 311852,
    202848, 228013, 178670]
private theorem eq36c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [54226, 82849, 157330, 95032, 264032, 79231, 359801, 265543, 186857, 162608, 17322, 162938,
    17353, 291654, 271500, 59432, 348031, 345490, 259419, 193356, 131248, 123563, 267123, 273542,
    45009, 294240, 327763, 311044, 358540, 71574, 208504, 320025, 358683, 222967, 59953, 360994,
    311203, 225356, 183696, 276941, 208670, 71823, 355539, 209911, 352588, 149986, 225422, 346029,
    217479, 146422, 187106, 332483, 342871, 124235, 356204, 254475, 268542, 86153, 356090, 158072,
    196454, 259735, 176040, 168337, 7439, 315678, 313486, 290319, 262844, 314097, 347843, 228668,
    158117, 150335, 314136, 289820, 316802, 350768, 179212, 18549, 305808, 264345, 179362, 335769,
    152845, 294349, 96200, 346088, 344625, 304509, 361020, 345697, 331680, 72952, 331375, 96498,
    81907, 332510, 311320, 289949, 295991, 335842, 96836, 160390, 221057, 46795, 8510, 158602,
    46805, 334708, 283951, 317867, 346135, 354555, 359578, 79707, 283971, 298927, 49201, 335453,
    292456, 141586, 297442, 255117, 361032, 361044, 90889, 246003, 285031, 126038, 54759, 81972,
    246073, 224744, 210538, 345316, 136457, 330088, 62194, 151200, 335984, 361060, 300079, 340613,
    197154, 62264, 182793, 330128, 188106, 62298, 85081, 307051, 251029, 113372, 33328, 223287,
    346171, 200645, 208774, 230991, 205461, 246342, 20900, 199529, 310400, 117361, 223301, 281280,
    201440, 169527, 359402, 74501, 340009, 307133, 241507, 269744, 74609, 21292, 296318, 316034,
    302352, 172581, 136541, 135946, 129140, 267236, 117501, 196924, 180919, 302464, 361075,
    176246, 22032, 281698, 85272, 314471, 293253, 339786, 173060, 281487]
private theorem eq36c450 : m36c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [37177, 54790, 22303, 90921, 75471, 95, 27908, 119, 27491, 91374, 103760, 31058, 100659, 143030,
    219442, 224036, 22617, 50209, 35307, 9452, 31114, 231401, 429, 63608, 242945, 127316, 63348,
    63482, 302059, 63640, 86806, 302012, 120514, 54982, 63414, 173111, 197576, 48296, 265242,
    158922, 9469, 188699, 1191, 143014, 111844, 114158, 99613, 111979, 54540, 164698, 10433,
    100969, 134938, 56165, 114166, 196362, 127594, 183837, 31530, 63660, 127558, 104477, 224947,
    55306, 290768, 196369, 65701, 28022, 103915, 100955, 23894, 109735, 91737, 82230, 173239,
    222242, 302534, 129925, 75759, 53929, 104779, 75887, 136684, 91772, 55795, 55774, 80809, 1313,
    100253, 197661, 240216, 89147, 185193, 317422, 28789, 297409, 12082, 63317, 102527, 203550,
    55704, 320514, 55923, 28047, 120324, 117870, 64189, 143104, 309310, 279055, 102413, 183210,
    209219, 85598, 65657, 28987, 127519, 133679, 225136, 25714, 77142, 91661, 100830, 76446,
    257061, 219726, 156020, 65121, 154237, 118046, 261712, 285157, 266709, 137506, 326461, 286851,
    243488, 3562, 56973, 282935, 235767, 191601, 307487, 77034, 293893, 66099, 200942, 232848,
    200256, 106095, 338067, 52031, 3887, 253041, 210223, 128491, 326537, 148091, 122364, 121715,
    41847, 37467, 78402, 39565, 42751, 78563, 66284, 66406, 52996, 136786, 4330, 215962, 43073,
    28385, 63912, 1136, 50949, 34298, 41399, 76285, 137974, 272475, 235029, 32236, 147134, 56926,
    215713, 30254, 98698, 41770, 24075, 241218, 121590, 12042, 306175, 66085, 102725, 163333,
    251086, 4516, 270947, 176945, 15419, 216190, 234947, 112750, 41808, 48603, 112835, 12694,
    118122, 243707, 226507, 110266, 121866, 192033, 28649, 270323, 152268, 114819, 85971, 288983,
    166594, 68331, 251159, 13974, 115565, 293289, 77835, 118439, 66424, 3190, 165120, 283158,
    101853, 102273, 139216, 285362, 249594, 262373, 5027, 148556, 210257, 351587, 273074, 37773,
    52196, 116110, 244221, 306356, 346230, 237425, 253733, 209494, 225950, 361097, 350371, 16516,
    26097, 175948, 157179, 116945, 157225, 70689, 167787, 346283, 117026, 158178, 295848, 61451,
    349242, 320372, 315847, 282287, 324626, 180035, 162334, 287152, 8883, 351561, 311493, 306935,
    338991, 110892, 313729, 47443, 172488, 202210, 286619, 199690, 184121, 246546, 143931, 180821,
    361106, 213549, 248622, 293093, 49432, 256187, 297280, 324229]
private theorem eq37 : m36 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54776, 22260, 37552, 169955, 22455, 9132, 163214, 71, 127021, 27596, 164285, 86279, 38285,
    201531, 10366, 9428, 158948, 34756, 270197, 114080, 191, 129901, 127359, 109641, 55886, 76130,
    38144, 55565, 248692, 75712, 41321, 55891, 38929, 195265, 155786, 2293, 188809, 55003, 63365,
    188607, 10112, 37624, 81118, 51742, 102633, 162653, 202499, 185940, 173507, 137397, 309708,
    57955, 37396, 138238, 110192, 86108, 249504, 14889, 68397, 81599, 195546, 177779, 241723,
    184366, 107282, 148788, 87902, 351014, 190941, 150698, 61509, 73424, 125868, 223483, 21310]
private theorem eq38 : m37 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [50688, 164285, 127021, 9132, 27596, 49493, 38285, 75616, 201531, 129413, 33580, 34756, 80356,
    270197, 31318, 91638, 869, 214383, 120317, 38144, 1386, 127359, 111577, 109641, 181372,
    222185, 175420, 104134, 1448, 55405, 257906, 55003, 27671, 184134, 111089, 41321, 63993,
    55891, 28759, 188809, 223708, 138234, 303661, 75712, 188607, 260719, 104420, 55810, 163074,
    112082, 243028, 247026, 129965, 129969, 155618, 261794, 163483, 162653, 272850, 336799,
    102655, 202499, 32266, 309708, 13408, 43433, 51522, 220218, 24662, 230120, 211934, 81458,
    99012, 278751, 24248, 220391, 177779, 241723, 331952, 184366, 107282, 148788, 358404, 322285,
    190941, 201962, 61509, 130796, 164169, 73424, 125868, 237831, 339016, 223483, 21310, 232071,
    313189, 142477, 195174, 224831, 256162]
private theorem eq39 : m37 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [261387, 22380, 50688, 27596, 49493, 55171, 222145, 75562, 129413, 163056, 33580, 10366, 80261,
    80356, 54588, 33627, 86279, 82197, 195265, 120317, 38144, 171044, 185095, 55193, 1386, 55810,
    222185, 191, 55003, 104134, 214970, 28137, 111577, 98493, 76686, 257906, 27671, 184134,
    234843, 104420, 1448, 63993, 55891, 10059, 248715, 214383, 38206, 105018, 81129, 249102,
    203769, 260719, 136215, 101400, 23345, 64524, 28759, 104333, 882, 91078, 247026, 129965,
    156041, 155618, 159171, 276286, 132270, 37396, 68522, 86108, 220218, 81458, 68199, 77775,
    303661, 68397, 195546, 332860, 106856, 350935, 328759, 317545, 107282, 107416, 346679, 103927,
    227977, 290010, 130796, 164169, 300031, 317221, 237831, 188121, 313189]
private theorem eq40 : m37 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [54776, 246881, 261387, 37552, 22380, 9132, 27596, 55171, 71, 38285, 137224, 10366, 80261,
    127021, 49493, 75616, 28103, 34756, 195265, 82197, 158948, 144819, 191, 40927, 9428, 55193,
    76130, 98493, 127359, 1448, 55886, 55891, 248715, 197434, 202499, 173507, 309708, 57955,
    203769, 138238, 234843, 41321, 64524, 247026, 156041, 51742, 51391, 276286, 162653, 336799,
    137397, 37396, 176884, 68522, 306015, 86108, 249505, 114640, 175444, 77775, 68397, 81595,
    24938, 195546, 241723, 350935, 184366, 148788, 227977, 161198, 223483, 201229]
private theorem eq41 : m37 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [38265, 54790, 219407, 90921, 27491, 95, 63123, 103760, 33627, 91471, 222145, 75562, 219442,
    35307, 206193, 80261, 9452, 22617, 33580, 224036, 231403, 31318, 63397, 54982, 27802, 63640,
    203300, 185095, 120068, 91638, 34214, 48296, 104134, 321810, 260719, 120324, 75995, 55242,
    171011, 9997, 54588, 303599, 55306, 38144, 196725, 53931, 27671, 164336, 935, 127594, 158922,
    63414, 136215, 55810, 31463, 120317, 89147, 28022, 75887, 55923, 28047, 104420, 1448, 52987,
    56165, 114166, 86907, 120366, 247026, 38206, 215117, 129965, 203550, 164698, 28385, 63912,
    89335, 1080, 243010, 164654, 308615, 222185, 236085, 195282, 66548, 136684, 55795, 111577,
    34298, 109735, 2336, 258431, 154265, 87027, 155748, 66641, 78563, 100955, 63993, 104477,
    64524, 10059, 12130, 192094, 31864, 252805, 299548, 261712, 51231, 266709, 147134, 243488,
    249102, 2127, 315185, 184916, 104733, 24075, 307487, 12042, 66085, 102725, 226881, 37715,
    313045, 58325, 93978, 118095, 118323, 12746, 81458, 147438, 293289, 66406, 52996, 24938,
    77835, 115608, 77142, 106856, 76446, 164749, 243417, 203646, 35947, 121307, 77381, 31553,
    132270, 121074, 11272, 191601, 28582, 197459, 32266, 226758, 128194, 191696, 147361, 34927,
    251086, 291015, 92367, 176911, 315201, 4543, 203152, 68560, 54147, 181783, 53158, 128491,
    249505, 261302, 37459, 220218, 290657, 67085, 66284, 121870, 87613, 123061, 94008, 28649,
    152268, 156434, 67318, 278751, 303661, 68331, 251159, 115561, 127961, 192228, 186791, 59256,
    70920, 300410, 140094, 40603, 217127, 95243, 250865, 312286, 99293, 283293, 228198, 315536,
    123762, 59935, 353093, 280443, 223938, 281958, 343280, 339451, 72268, 356218, 323361, 322535,
    324879, 305950, 268747, 236433, 124538, 145253, 212881, 337322, 264459, 254906, 290010,
    130796, 302317, 164169, 325069, 340081, 97071, 284128, 281150, 187890, 143818, 306935, 62104,
    189776, 107896, 97529, 20360, 108111, 346148, 310383, 308444, 314372, 307197, 335468, 313189,
    224831, 339768, 109460, 256162, 27409]
private theorem eq42 : m36 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [37181, 22303, 75471, 164285, 127021, 142, 91374, 143014, 175420, 100659, 302012, 164415,
    265242, 86806, 143030, 55907, 86841, 143104, 188699, 246945, 85524, 63660, 134938, 64189,
    290768, 31530, 196369, 56973, 91772, 185193, 129969, 28987, 3562, 4330, 9469, 75712, 104779,
    127359, 103915, 1136, 10856, 163074, 55774, 112082, 1191, 80811, 56088, 82230, 114158, 326461,
    215713, 133679, 11967, 101059, 11376, 260866, 215772, 66843, 43433, 68522, 223708, 58496,
    225136, 39565, 24662, 243707, 226507, 211934, 238314, 3190, 77900, 283158, 101853, 43073,
    190941, 349242, 180035, 8883, 351561, 311493, 142477, 109442]
private theorem eq43 : m42 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [248681, 76, 90929, 49461, 144224, 82068, 142, 219409, 153140, 40883, 33541, 38285, 9494, 55011,
    28103, 31130, 129925, 27607, 164415, 40906, 40920, 246945, 85524, 75712, 23208, 75759, 38373,
    127253, 86806, 55907, 91772, 137264, 185172, 129969, 165355, 27773, 63660, 51672, 134938,
    86841, 249278, 215772, 22884, 114154, 28892, 65339, 144263, 56333, 143287, 166128, 11673,
    137504, 11376, 25625, 163333, 66843, 211934, 92450, 77900, 181891, 63365, 1360, 10856, 236610,
    37982, 12247, 308628, 302562, 127535, 11967, 101059, 127658, 260866, 12496, 121590, 281778,
    81388, 251066, 36233, 267485, 51493, 161685, 106095, 43433, 68522, 14764, 42665, 287268,
    24662, 106398, 303867, 77863, 115003, 236361, 230155, 270521, 265572, 60205, 301195, 46300,
    194020, 330059, 8619, 311493, 126222]
private theorem eq44 : m42 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [257022, 76, 49461, 22380, 214865, 142, 219409, 33541, 91374, 170059, 146677, 55283, 528,
    246945, 37253, 9494, 28103, 9469, 76307, 27607, 302012, 55907, 173088, 23208, 38373, 28137,
    160936, 120580, 202449, 235940, 98493, 27773, 89543, 100830, 86841, 257061, 114154, 34816,
    241046, 137264, 185172, 83480, 249278, 191599, 55379, 137504, 252535, 31114, 23345, 50949,
    56088, 120350, 15152, 82603, 143287, 220093, 109797, 175702, 11376, 163467, 190259, 267485,
    289163, 133778, 92458, 1360, 80767, 103915, 1136, 22884, 10856, 202555, 103458, 1191, 171110,
    28892, 65339, 129630, 65581, 11967, 236776, 231744, 251066, 203769, 25625, 115147, 51493,
    250464, 68522, 32416, 13481, 131425, 166807, 109956, 287268, 243707, 67140, 13797, 243402,
    114819, 256371, 85971, 105682, 93386, 211421, 4224, 166646, 303867, 226974, 332860, 85992,
    136782, 77863, 165120, 101853, 217221, 265572, 124006, 306681, 190806, 302864, 301195, 194028,
    8619, 308408, 310366, 126813]
private theorem eq45 : m42 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [261387, 75528, 90929, 54837, 27596, 100659, 144224, 22380, 82068, 143030, 55003, 50209, 37253,
    55283, 91374, 261762, 528, 9494, 54540, 51672, 153135, 86806, 129925, 265242, 104779, 1313,
    240150, 55774, 214865, 28103, 86279, 63660, 1135, 91772, 113803, 257061, 64189, 143104,
    188699, 114154, 173088, 290768, 196369, 143193, 56973, 252535, 31114, 38373, 234843, 103915,
    160936, 23345, 202449, 276319, 83480, 279055, 144166, 137506, 98698, 213790, 306175, 154325,
    39565, 75759, 1191, 80809, 247017, 302534, 130312, 89995, 175702, 65581, 115037, 251066,
    203769, 181721, 293893, 37396, 85647, 163333, 316772, 51493, 68522, 86108, 225136, 41847,
    243707, 226507, 92458, 156496, 93386, 166594, 211421, 34040, 332860, 77863, 4330, 101853,
    212442, 189452, 217221, 345686, 265572, 157758, 306681, 273849, 158178, 349242, 313678, 8619,
    180035, 237831, 8883, 351561, 311493, 27081, 274276, 317245, 308408, 356544]
private theorem eq46 : m42 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [38265, 221768, 219407, 257022, 27491, 22380, 91374, 27596, 30984, 91414, 29887, 214865, 33627,
    91471, 103760, 219442, 75732, 54349, 231401, 80261, 35512, 528, 55003, 272456, 76307, 27802,
    55283, 214970, 260719, 549, 185095, 37253, 152991, 27671, 54540, 53929, 9494, 321810, 103915,
    54588, 28103, 38373, 231384, 55306, 219555, 129965, 164698, 28137, 160936, 10167, 1448,
    114154, 76291, 252535, 234843, 136215, 23345, 120324, 55810, 55774, 120350, 275098, 935,
    31114, 63397, 63872, 10424, 252663, 89335, 113803, 56165, 241046, 209125, 10324, 247026,
    38206, 34317, 98493, 215117, 196275, 170721, 320514, 80767, 55923, 23669, 55795, 202449, 1191,
    89350, 86907, 89373, 64663, 102413, 171110, 290831, 173757, 143193, 252723, 32346, 249220,
    104420, 111577, 100969, 63993, 257061, 64524, 10059, 41399, 299530, 313366, 211054, 252805,
    127632, 144340, 39228, 235693, 102914, 272980, 121074, 56583, 315185, 184916, 129630, 213790,
    176505, 105926, 191696, 105236, 226881, 300137, 36298, 51493, 250464, 198257, 37715, 216190,
    154325, 93978, 289163, 166410, 42751, 253340, 92458, 80809, 2336, 154265, 78084, 297616,
    166734, 266709, 252817, 181495, 247159, 114242, 175702, 65581, 12443, 104742, 197459, 32266,
    251066, 92283, 13242, 203769, 77508, 247508, 306193, 240385, 115113, 102725, 316772, 115147,
    222564, 291015, 68522, 333742, 99784, 203799, 58325, 234951, 131425, 166807, 86104, 109956,
    118095, 58533, 261302, 161783, 12694, 253319, 243707, 42770, 67140, 243402, 114819, 256371,
    93386, 166594, 105804, 211421, 186791, 59256, 268085, 95243, 99293, 350476, 228198, 26321,
    353891, 6498, 276771, 217221, 352289, 217253, 340360, 259467, 45424, 208592, 184038, 236932,
    124006, 172051, 149982, 259634, 296813, 273700, 205779, 305535, 359829, 271995, 141170,
    310671, 19126, 150635, 254906, 358586, 265595, 290010, 130796, 320484, 164169, 62104, 235379,
    314324, 236506, 317245, 74196, 103878, 308408, 108357, 314372, 40137, 232071, 151667, 108886,
    151732, 313610]
private theorem eq47 : m36 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [54790, 22392, 63123, 209092, 50209, 54837, 120068, 191, 158922, 9452, 95, 265242, 10759, 35307,
    104134, 153135, 214383, 127594, 222242, 9827, 195265, 54982, 203550, 63912, 243010, 143104,
    104477, 41311, 222185, 183837, 231193, 219797, 98698, 63414, 28047, 100955, 164678, 202555,
    28759, 164654, 247017, 196738, 192094, 87027, 155748, 32236, 30254, 24075, 12042, 306175,
    293893, 93069, 279817, 251086, 138145, 128491, 138881, 41847, 129681, 67085, 28651, 85971,
    190636, 204423, 217127, 189452, 315536, 123762, 265572, 343280, 72268, 158178, 317739, 212881,
    294388, 337322, 97069, 306968, 107896, 74136, 338991, 108977]
private theorem eq48 : m47 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [90921, 113752, 49461, 63123, 76, 75460, 75562, 52942, 120068, 27607, 9452, 206193, 23208,
    170059, 134596, 22748, 89543, 52985, 185172, 191599, 236085, 203550, 28047, 63912, 120580,
    76446, 32185, 137264, 222185, 183837, 146774, 32416, 118323, 127312, 27773, 100955, 202555,
    247015, 181385, 249278, 65339, 31864, 87027, 261712, 220093, 127535, 285148, 24075, 12042,
    105175, 190259, 267485, 315201, 68560, 220218, 94008, 28651, 85971, 239148, 343280, 305474,
    356218, 212881, 153219, 280891, 269482, 107896, 299118, 310366, 282352]
private theorem eq49 : m47 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [40778, 90921, 22339, 52750, 22392, 49461, 76, 63123, 75460, 113752, 232525, 130258, 54845,
    52942, 27607, 120449, 100636, 113774, 214823, 9452, 134596, 27578, 206193, 22748, 242939,
    89543, 191599, 279296, 253436, 120580, 40451, 146774, 101023, 224428, 78516, 127312, 27773,
    64737, 247015, 181385, 41311, 222185, 176479, 32236, 220093, 293893, 138881, 220218, 28651,
    323394, 228042, 340340, 204423, 217404, 239148, 305474, 153219, 280891, 269482, 62072, 218675,
    299118, 33296, 239752, 315954]
private theorem eq50 : m47 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [22339, 22392, 113752, 145406, 50209, 40927, 119822, 54845, 191, 158922, 52942, 235925, 265242,
    120502, 89206, 214896, 242933, 88388, 214383, 27578, 153135, 104445, 35307, 22748, 203550,
    9827, 120580, 89543, 104477, 195265, 41311, 183837, 89995, 98698, 279296, 105175, 154374,
    127312, 63415, 28047, 202555, 55691, 143104, 23281, 64737, 164654, 247017, 196738, 101023,
    133632, 92720, 32236, 30254, 220093, 224428, 235767, 33949, 12042, 306175, 12591, 190259,
    293893, 237778, 279817, 138145, 148279, 4569, 58388, 138204, 128491, 138881, 220218, 23797,
    67085, 175444, 85971, 228042, 340340, 355094, 204423, 189452, 305474, 294388, 299978, 153219,
    280891, 283890, 269482, 306968, 103322, 197497, 33296, 286541, 20782, 142239, 282352]
private theorem eq51 : m47 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [221768, 54790, 95, 22392, 75528, 22380, 27908, 30984, 54837, 119, 49493, 100659, 91374, 27596,
    91414, 27578, 22493, 33580, 103760, 214865, 191, 50209, 80261, 231401, 54982, 31058, 40927,
    209092, 31114, 54588, 164325, 158922, 37253, 54349, 109561, 127312, 52942, 35307, 63350,
    55283, 55171, 226056, 114154, 28103, 35523, 82197, 528, 53929, 80362, 235925, 265242, 260719,
    153135, 214970, 185095, 54540, 10366, 120514, 55003, 111844, 9827, 242933, 23345, 55795,
    104477, 127096, 103915, 1448, 1313, 120502, 203550, 63397, 80767, 136215, 100969, 55774, 1191,
    248715, 231384, 10759, 195265, 164698, 127558, 28137, 23669, 56165, 146826, 129965, 195251,
    76686, 320514, 234843, 160936, 104420, 164678, 63993, 188699, 164654, 100253, 196362, 173239,
    237269, 305254, 222242, 196738, 98493, 104824, 171044, 10424, 28047, 120324, 10059, 41399,
    176319, 76285, 120350, 214383, 38206, 183837, 102413, 65701, 171110, 282935, 12042, 203769,
    93028, 316772, 279817, 36298, 68522, 138881, 249505, 225136, 42751, 91661, 10266, 249220,
    75893, 34298, 143104, 202449, 55891, 64524, 80809, 104333, 197653, 247017, 308615, 89373,
    155168, 41311, 91886, 51391, 215414, 276286, 313366, 2336, 192094, 143193, 266705, 137506,
    272850, 102914, 30254, 98698, 235767, 320536, 175702, 24075, 57955, 306175, 191696, 293893,
    93069, 37396, 226881, 32346, 51493, 4543, 4569, 37715, 216190, 234951, 166807, 112750, 86108,
    326539, 148091, 121715, 57505, 39565, 257061, 48346, 247026, 154237, 51185, 137974, 51742,
    65645, 272475, 117939, 105018, 258598, 109925, 130312, 89995, 81194, 28202, 133632, 243417,
    65364, 32236, 56926, 252817, 235693, 249102, 121074, 184916, 127519, 232690, 32266, 121590,
    307487, 115037, 93661, 58737, 115088, 102725, 85643, 39428, 250332, 222564, 13383, 138145,
    58388, 138204, 191937, 306015, 154325, 41808, 3885, 128491, 84264, 93978, 91115, 161783,
    14792, 112835, 12694, 253319, 243707, 226507, 67085, 110266, 68199, 270323, 175444, 85971,
    92458, 105682, 77775, 35039, 278751, 303661, 211421, 265810, 342272, 235166, 272378, 233172,
    325952, 116110, 306356, 331943, 227333, 253733, 350073, 162843, 297958, 26097, 263857, 190636,
    359811, 204423, 275184, 189452, 241398, 350476, 345686, 340360, 236932, 45605, 322423, 259634,
    346951, 103697, 158178, 124691, 294388, 308153, 358038, 299978, 310825, 172226, 254906,
    298758, 349242, 290010, 315847, 8747, 302335, 180035, 317221, 306968, 62104, 292710, 326205,
    180361, 62281, 97577, 314324, 317245, 338991, 189848, 286541, 274364, 313733, 172488, 151430,
    202210, 232071]
private theorem eq52 : m36 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [37177, 22303, 246881, 37185, 27491, 75471, 71, 63608, 137224, 429, 50746, 129450, 117870,
    127594, 35641, 76527, 317422, 219442, 34756, 232501, 75759, 173111, 76130, 82230, 55306,
    31530, 196369, 65657, 63317, 75887, 100955, 10433, 197434, 279055, 261794, 173507, 52031,
    122364, 144819, 63912, 91772, 100866, 55886, 64737, 85598, 65183, 170565, 243492, 137752,
    81319, 41770, 317384, 238293, 294984, 3666, 338067, 138238, 253041, 48603, 4160, 28649,
    152268, 102273, 346230, 16516, 161198, 61451, 133310, 180821, 213549]
private theorem eq53 : m52 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [38265, 37177, 22303, 91471, 27491, 33627, 549, 184134, 219442, 27671, 127594, 76527, 71,
    152991, 51672, 55306, 196369, 252533, 75887, 129450, 10433, 290768, 279055, 215117, 219797,
    63912, 100955, 111577, 55810, 117870, 197434, 243488, 41770, 25389, 238293, 291015, 250464,
    198257, 203799, 58325, 258804, 52031, 48603, 28649, 271995, 320372, 283890, 108357, 314372,
    180821, 213549]
private theorem eq54 : m52 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [38265, 37177, 257022, 91471, 113752, 27491, 219555, 33627, 54054, 27671, 215058, 152991, 549,
    88388, 129450, 64737, 935, 35641, 170721, 252533, 111076, 238293, 252663, 111577, 1080, 55810,
    55656, 23281, 76291, 105926, 294984, 115147, 291015, 250464, 198257, 203799, 58325, 260887,
    131425, 68028, 23797, 310671, 279326, 304641, 103322, 197497, 74196, 103878, 20782, 108357,
    142239, 314372, 361126, 97827, 314853, 208886, 301898, 133310, 260556]
private theorem eq55 : m52 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37177, 22303, 246881, 37185, 91471, 71, 29850, 63608, 113752, 549, 137224, 144819, 50746,
    33627, 129450, 54054, 127594, 35641, 152991, 117870, 76130, 76527, 232501, 63317, 136968,
    100955, 81044, 196369, 261794, 65657, 25568, 112471, 52031, 23797, 85433, 252533, 91772,
    10433, 55656, 188678, 64737, 197434, 85598, 215392, 81129, 65713, 243492, 137752, 81319,
    56641, 317384, 238293, 294984, 198257, 258804, 253041, 224980, 48603, 4739, 24143, 102273,
    44133, 317545, 216518, 227431, 315717, 161198, 310671, 194614, 20782, 175098, 301898, 133310,
    180821, 213549]
private theorem eq56 : m52 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-2,1) (1,0,1) R05.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done3 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-4,-1) (1,0,1) R05.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-4,-3) (1,0,1) R05.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-8,-5) (1,0,1) R05.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-8,-7) (1,0,1) R05.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-8,-7) (1,0,1) R05.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-8,-5) (1,0,1) R05.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-4,-3) (1,0,1) R05.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-8,-1) (1,0,1) R05.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-8,-3) (1,0,1) R05.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-8,-3) (1,0,1) R05.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-8,-1) (1,0,1) R05.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-4,-1) (1,0,1) R05.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-8,-1) (1,0,1) R05.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-8,-3) (1,0,1) R05.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-8,-3) (1,0,1) R05.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-8,-1) (1,0,1) R05.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-4,-1) (1,0,1) R05.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-8,-5) (1,0,1) R05.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-8,-7) (1,0,1) R05.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-8,-7) (1,0,1) R05.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-8,-5) (1,0,1) R05.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-4,-3) (1,0,1) R05.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-8,-5) (1,0,1) R05.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-8,-7) (1,0,1) R05.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-8,-7) (1,0,1) R05.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-8,-5) (1,0,1) R05.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-4,-3) (1,0,1) R05.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-8,-1) (1,0,1) R05.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-8,-3) (1,0,1) R05.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-8,-3) (1,0,1) R05.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-8,-1) (1,0,1) R05.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-4,-1) (1,0,1) R05.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-8,7) (1,0,1) R05.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-8,5) (1,0,1) R05.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-8,5) (1,0,1) R05.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-8,7) (1,0,1) R05.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-4,3) (1,0,1) R05.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-8,3) (1,0,1) R05.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-8,1) (1,0,1) R05.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-8,1) (1,0,1) R05.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-8,3) (1,0,1) R05.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-4,1) (1,0,1) R05.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-8,3) (1,0,1) R05.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-8,1) (1,0,1) R05.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-8,1) (1,0,1) R05.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-8,3) (1,0,1) R05.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-4,1) (1,0,1) R05.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-8,7) (1,0,1) R05.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-8,5) (1,0,1) R05.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-8,5) (1,0,1) R05.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-8,7) (1,0,1) R05.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-4,3) (1,0,1) R05.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,5,5) (0,-1,0) (1,0,1) R05.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 19 29 dirs19 dirs29 (2,5,5) (0,-1,0) (1,0,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo6.R05.NegY
