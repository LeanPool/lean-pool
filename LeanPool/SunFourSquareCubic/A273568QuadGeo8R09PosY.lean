/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R09Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R09.PosY
/-- Packed bitset 0 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask0 : Nat := sunMask% [
  "33ff7f33bf7f3fbb7f73bb7fbbbbff33fb7fbbbbff77ff7f77ff7fbbbbff33bbff3fbfffbbbbff3fbbff37",
  "bb7fbbfbff33fbff7fff7f33bb7ff7ff7fbbbb7f33bbff33bbff73fb7f99ffff991f5g13/9919ffbbfb7fb",
  "b3b7fbb3b7fdfdd5f999fdf99195f991dff99995f9fd9ff9d59ffffffff9bf9dfdd5d5ffffffff9197f99b",
  "95fffffff991d5ff9f95f1fff5f3f1f5f1f197fff395f1f195f1ff95f1f395f3ffbff5fdd5f9f99df1f195",
  "f1f195f1f19df3fbbff1f195fdf99ff5f5fdf5f7d5f3f195fffffff1f395f1f1d7f1f995f1ff95g145/55f",
  "dff11ff5f5fdf5f59f95f1f995f11ff5f99b9df73fb7f77ff7ffb99ff11995f1199df39f95fff9bff1f995",
  "f9999ff1999df55dd5ff1995fffffff1fbb5fffffff55ddff1ff95f11fd5f111f7f1f195f73bb7f99d9df1",
  "3f9ff11395ffbbbff57dd5fd999df13195f11195f19f95f1f99ff1f1d5fddddff1119df555d5ff1195ff9f",
  "9ff99795fd9d9ffffffff51f95f11fd5f119f5ffffffff33bff111f5f11fd5f113fffbbbbffffffffbbbff",
  "f31195f11195f5d5d5f1f99ffff195f9f9dff9339ff555d5f3f195ff119ff5d7dfff1597f11195fd9f9df1",
  "9fd7f511fff9f197f5f797f55197f3ffb7fb9bbff333b7f77df7f99d9ff931bff1f997f3b3b7f5fddfff51",
  "97fb9f9ff1119ff5f5d7ff11fffffffff19397f11997f51197f31f97f77ff7f113f5f9f1f5f51f95f11397",
  "f11fb5fffffff333bff57fd5ffdfddfffffff1ff9df19195f1fd9ff15595f9999ff1159df777f7f31195ff",
  "1197fffffff13197f111d5ffff9df55ff5f551fff1f9f5f713f5f511f5ff1ff5f193fdfb33f7f57df5f999",
  "fdf111f5g13/1f9fff151f5fffffff151fdf557f5f311fdfffffff19ff5f511f7f191f5f11ffdff1fdfff1",
  "1f5fff195ff57ddff3195ff5fffff7ff7ff33b7fffdd5ffdf9dff1f95ff319dff9195fff99ffff1d5ff9b9",
  "fff1b9dff77f7ff999fff1997ff939dffb3b7ff15ffff9f9dff3ff7ff33fffffbb7ff77g10/bfb7ff3fb7f",
  "f33f7ff7ff7ffbbbfff33b7ff3bbfffbbbffffbbfff73b7ffbfffffb3bfff77f7ff3fbfff33b7ffb3f7ff3",
  "7b7ffffffff3fbg146/11ff7f7f3f7f1f39ff55f97f5f7d7fbbfbff11397f77ff7f57fd7fbbbbff11397f1",
  "3397f19397f1fbdff15fb7f99b9ff333bg15/1397f19397f1139ff13397f11f97f15fdff9d9fff1f197ff5",
  "7d7f1559ff15f97f757d7f373b7g13/15197fff3b7f1d197f3fbbff1f1d7f9d99ff75fdg15/51d7f1d397f",
  "1d197f15df7ff5fb7f55fd5f111f5fffff7f513d5f511d5f11fd7f113d5f333f7f57fd5f999fdf999ddf91",
  "1d5f191d7fff9dff151d5fbbbfff919ddfff5f5ffffffff13d7f9d3d5f311d7f111d5f11fd5g145/13fd5f",
  "119f5f1f9d5fd1bd5f11bfdf11fd7ffffffff3bf7ff7dd5f999ddf119d5f159dff199d5f1f9dff37bf7fdd",
  "fdff33ffffd5dd5fbd9fdffbbf7f39bd7f55dd7f119ddff1fddf91fdff551fff1f99fff139ff1f1dff11f9",
  "ff99b9ff333bffffffffbbbbff1119g14/1f99ff1519ffffffff1f19ff555dff311dffffffff99b9ff1119",
  "ff1519ff11f9ff99fddf193fffffffffd9b9df555d5fffffff11b95f777f7f57dddf9999df19f95f13595f",
  "ffffff1ffdff9f195f9999ff1119df555d5f3519dff5f97f193d5f15197f1119ff99ffdf75ff5f7f7f7f5f",
  "5f5f55ff5f555f7ffffffff57f5f7f7f7fffffffdddfdf575f5ff55f5f5dff5f7fdfff75df5fdddfff555f",
  "df555f5ff55f5ff55f7f5d7f5f555f7f555fff55ff7f55ff5f119f5f1f995f71b9ff5199fff1fd5f9ff9df",
  "fbbf7f57dd5f9db9df9999df11d9ff79995fff99ff37bb7f9999ff1199df77ff7ff1995ff9997f19b95f11",
  "997ff1995f31ff5ff3ff7ff31f7fff197ff3397ff3397ff3f97ff73b7ff33b7ff7fd7ffb99fff3197ff35f",
  "7ffb99fffff9fff7197ffff9fffffffff75f7g14/b3b7ffb19fffb99fff7f97g151/3f1fdfffffff7f39df",
  "333bffb9f9dfb139ff333g10/999df31f9dfb119df3b3bffbfb9ff3599dfb9b9ff33b9ff755ddff119dff1",
  "19ff3f39df3139ff313fdf3ffbg146/11fdff1f1f5f1f195f7f3b7f9119ff55fd5f9139df333b7f57dd5f9",
  "d9fdf111bff11595f19395f1f99ff1559dfd99bff1f19ff555f5f3d195ff11b7fffffff11197fffffff33f",
  "f7f77ff7f3b3fff3f3b7f7f3f7f333b7f33fb7f333bff3bbbff77g10/33bb7fffffff3b3b7f3fbbff373b7",
  "fbbbbff33fbff777f7f333f7ff73f7f3f3f7f333b7f333b7fbbfbg16/397ff1397f555d7f19f97f11397f3",
  "f7b7f77dd7f9999ff777f7f1f19ffffffff1f99ff15197fb9bbffffffff555d7f31197ff33b7f19397f5f1",
  "97f575d7fffffff77g10/3f3b7f7f3b7f373b7fb7fb7f373b7f7fff7f77ff7fbfbbff373b7f373f7f3f3bf",
  "f3fbbff773b7fffbbfff77fff777f7f373b7ff73b7f3f3b7f373f7f3f3b7f37fb7f"]

/-- Packed bitset 1 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask1 : Nat := sunMask% [
  "33ff7f33bf7f3fbb7f73bb7fbbbbff33fb7fbbbbff77ff7f77ff7fbbbbff33bbff33bfff3bbbff3fbbff37",
  "bb7fbbbbff33fbff7fff7f33bb7ff3fb7f3bbb7f33bbff33bb7f33fb7f99ffff991f5g13/9919ffbbfb7fb",
  "b3b7fbb3b7fdfdd5f999fdf99195f9919ff99195f9f99ff9d197fffffff99f9dfdd5d5ffffffff9197f993",
  "95fffffff99195ff9f95f1fff5f1f1f5f1f197fff395f1f195f1ff95f1f395f3ffbff5fdd5f9f99df1f195",
  "f1f195f1f195f3fbbff1f195f9f99ff5f5fdf5f7d5f3f195fffffff1f395f1f197f1f195f1ff95g145/55f",
  "dff11ff5f5fdf5f51b95f1f995f11ff5f99b9df33fb7f77ff7ff999ff11995f11995f19f95fff9bff1f995",
  "f9999ff1199df55dd5ff1995fffffff1fbb5fffffff55ddff1ff95f11fd5f111f7f1f195f733b7f9999df1",
  "1f9ff11395ffbbbff57dd5f9999df11195f11195f19f95f1f99ff1f195fddddff1119df555d5ff1195ff9f",
  "9ff19395f9999ffffffff11f95f11fd5f111f5ffffffff33b7f111f5f11f95f113fffbbbbffffffffbbbff",
  "f11195f11195f5d5d5f1f99ffff195f9f99ff1139ff555d5f3f195ff1197f5d7dfff1197f11195f99f9df1",
  "1fd7f111fff1f197f5f397f11197f3ffb7f99bbff333b7f57df7f9999ff111bff1f197f3b3b7f5fddfff51",
  "97f99f9ff1119ff5f5d7ff11fffffffff19397f11197f11197f11f97f77ff7f111f5f1f1f5f51f95f11197",
  "f11fb5fffffff333bff57fd5ffddddfffffff1ff95f19195f1f99ff15195f9999ff1119df777f7f31195ff",
  "1197fffffff11197f11195ffff95f55ff5f111fff1f1f5f513f5f111f5ff1ff5f113f5f333f7f57df5f999",
  "fdf111f5g13/1f9fff151f5fffffff111fdf557f5f311f5fffffff19ff5f111f7f111f5f11ff5ff1fdfff1",
  "1f5fff195ff57d5ff1195ff5fffff7ff7ff33b7fffdd5ff9f9dff1f95ff1195ff9195fff99ffff195ff9b9",
  "fff139dff77f7ff999fff1197ff9395ff33b7ff11ffff9f9dff3ff7ff33fffff3b7ff77g10/3fb7ff33b7f",
  "f33f7ff7ff7ffbbbfff33b7ff33bfffbbbffffbbfff73b7ffbfbfff33bfff77f7ff3fb7ff33b7ffb3f7ff3",
  "3b7ffffffff3fb7g145/11ff7f1f3f7f1f397f51f97f5f7d7fbbfbff11397f77ff7f57fd7fbbbbff11397f",
  "11397f19397f1fb9ff15fb7f99b9ff333bg15/1397f19397f1139ff11397f11f97f15fd7f9d9fff1f197ff",
  "57d7f15197f15f97f557d7f373b7g13/15197ff73b7f1d197f3fbbff1f197f9d99ff55fdg15/5197f1d397",
  "f15197f151f7ff5fb7f55fd5f111f5fffff7f513d5f111d5f11fd7f113d5f333f7f57dd5f999fdf999ddf1",
  "11d5f191d7fff9dff151d5fbbbfff111ddf5f5f5ffffffff13d7f193d5f111d7f111d5f11fd5g145/11fd5",
  "f119f5f1f9d5f51bd5f119f5f11fd7ffffffff3bf7ff7dd5f999ddf119d5f119dff199d5f1f9dff37bf7fd",
  "dfdff33bfff55dd5fb99fdff3bf7f19bd7f55dd7f119d5ff1fd5f11fdff111fff1f19fff139ff1f19ff11f",
  "9ff99b9ff333bffffffffbbbbff1119g14/1f99ff1519ffffffff1f19ff555dff3119ffffffff1939ff111",
  "9ff1119ff11f9ff99fddf111fffffffffd9b9df555d5fffffff11395f777f7f57dd5f9999df11f95f11195",
  "fffffff1ff9ff1f195f9999ff1119df555d5f31195ff1f97f19395f11197f1119ff99ffdf55ff5f777f7f5",
  "f5f5f557f5f555f7ffffffff57f5f7f7f7fffffffdddfdf555f5ff55f5f5dff5f5fdfff555f5fdddfff555",
  "fdf555f5f755f5ff55f7f5d7f5f555f7f555fff55ff7f55ff5f119f5f1f995f51b9ff1199fff1f95f9ff9d",
  "ff3bb7f57dd5f99b9df9999df1199ff19995fff99ff37bb7f9999ff1199df77ff7ff1995ff1997f19b95f1",
  "1997ff1995f11ff5ff3ff7ff31f7fff197ff3397ff3197ff3f97ff33b7ff33b7ff7dd7ffb99fff3197ff31",
  "f7ffb197fffb9fff7197ffbf9fffffffff75f7g14/b3b7ff319fffb99fff3f97g151/3f1fdfffffff7f39d",
  "f333bffb9f9df3139ff333bfffffffff999df31f9df3119df3b3bff3fb9ff3519dfb9b9ff3139ff755ddff",
  "119dff119ff3f39df3139ff313fdf3ffbg146/11fdff1f1f5f1f195f7f3b7f11197f55fd5f11395f333b7f",
  "57dd5f999fdf111bff11195f19395f1f99ff15195f999bff1f19ff555f5f31195ff11b7fffffff11197fff",
  "ffff33ff7f77ff7f333fff3f3b7f7f3b7f333b7f33fb7f333b7f333b7f77g10/333b7fffffff3b3b7f3fbb",
  "ff373b7fbbbbff33fbff777f7f333f7ff33f7f3b3b7f333b7f333b7fbbfbg16/197ff1397f555d7f11f97f",
  "11397f3f3b7f57dd7f9999ff777f7f1f19ffffffff1f99ff15197f99bbffffffff555d7f31197ff33b7f19",
  "397f1f197f555d7fffffff37g10/3f3b7f773b7f373b7f37fb7f373b7f7f7f7f77ff7fbfbbff373b7f373b",
  "7f3f3b7f3fbbff373b7fffbbff777fff777f7f373b7ff73b7f3f3b7f373f7f373b7f37fb7f"]

/-- Packed bitset 2 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask2 : Nat := sunMask% [
  "g144/bfffffffffdg53/df9fbffffffdff9g17/9fffdffffdg10/bdfffffddfffffffdffdffffffffbg11/",
  "bffbffffffffbffffffffbg14/dffdff9ff9ffffffff9ffbfffffbg14/dg29/dffdff9fffffdffdg176/9f",
  "fbdfffffdfffffdg16/9ffffffdf9fffdffffddg13/9ffbff9ff9fffffdfffff9dfffffff9fffdfffffffd",
  "ffdg32/dg29/dg23/dg11/dg35/dg27/dg17/dffffdg28/bfdfffffdffffddfffbg17/bbg11/9dffff9g32",
  "6/bg11/dfffdg11/dfffffffdfffffbg23/bg17/9fffdfffffdfffffdg11/dg45/bg41/bfffffbg390/bg3",
  "2/bfbfffffbbg14/bffbffbfbg17/bbffbfbfffbg85/bg11/bg102/dg77/dg17/dg162/dg17/dg22/dg12/",
  "dg40/ddfffffdg22/dffffffffbg32/9ffffffffbg14/bg68/9g57/dg23/dfffffdfffffffdg11/dg15/df",
  "ffffdfffffffdfffdfdfffffdg170/bg10/bbfffffddg13/dffdffdff9dfffbfdfdg13/bfffffffffdffff",
  "fdfb9dg11/dfffbbffdfbfffdg50/dg17/dfffffdg77/dg185/9dffffdffbg15/dfffffdfffffffffbbffb",
  "fbg15/bffbg11/9dfffffffbfbfdg163/bg11/bg11/bg41/bffbg26/bffbg11/bfffffbffffffffbg41/bg",
  "17/bg32/bg14/bffbffbffbg20/bfffffbg50/dg23/dg22/bg12/bg11/dfffff9ffffbbffffbdg164/"]

/-- Packed bitset 3 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask3 : Nat := sunMask% [
  "g154/dg55/bfbffffffdffbg17/bffffffffdg10/bdg17/dg62/dffdffffffffdg23/dg35/dffffffffdg1",
  "76/dfffdfffffdg31/dfffdffffddg13/dffffffffdfffffdg26/dffdg32/dg29/dg23/dg11/dg35/dg27/",
  "dg17/dffffdg28/bfffffffdffffddfffbg17/bg12/9dffff9g326/bg65/bg17/bg73/bg41/bg396/bg40/",
  "bg18/bffffbg17/bbg94/bg11/bg102/dg77/dg17/dg180/dg76/ddfffffdg22/dg41/bg23/bg156/dffff",
  "fffdg11/dg15/dfffffdg13/dfffffdg182/bfffffddg22/9dg40/9g17/bg59/dg101/dg186/dffffdg18/",
  "dg15/bbffbfbg30/9dfffffffbg179/bg11/bg44/bg26/bg71/bg50/bg14/bffbg26/bg103/bg35/bfffff",
  "bg165/"]

/-- Packed bitset 4 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask4 : Nat := sunMask% [
  "g154/dg53/df9fbffffffdff9g17/bg19/bdg14/dg65/dffdffffffffdg23/dg35/dfffffdg179/dffbdff",
  "fffdfffffdg23/dfdfffdffffddg13/dg20/bg20/dg165/dg17/dffffdg28/bfffffffdffffddfffbg17/b",
  "g12/9dffff9g326/bg15/dg11/dg13/bg23/bg17/bfffdg11/dg496/bg34/bfffffbg18/bffffbg17/bbg9",
  "4/bg11/bg180/dg198/dg35/dg47/dg64/bg23/bg150/dfffffdfffffffdg11/dg21/dg13/dfffffdg189/",
  "dg23/dfffffdg47/dg64/dg23/dg264/dg23/dfffffdg10/bffbfbg30/9dfffffffbg179/bg53/bffbg26/",
  "bg20/bg50/bg50/bg14/bfffffbg163/bfffffbg165/"]

/-- Packed bitset 5 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask5 : Nat := sunMask% [
  "g154/dg53/dfbfbffffffdff9g17/9fffdg15/bdg74/dffdffdg71/dg185/dfffdfffffdfffffdg34/ddg1",
  "9/dg14/ddg55/dg29/dg23/dg47/dg27/dg17/dg35/dg11/dg367/bg11/dfffdg11/dfffffffdfffffbg41",
  "/9fffdg11/dg496/bg40/bbg22/bg17/bbffffbg89/bg11/bg102/dg77/dg198/dg22/dg12/dg47/dg64/9",
  "ffffffffbg14/bg68/dg81/dg13/dg33/dg13/dg195/dg23/dfffffdg47/dg64/dg23/dg263/9dffffdffb",
  "g21/dfffffffffbbffbfbg15/bffbg11/9dfffffffbg179/bg83/bffbg17/bg50/bg17/bg32/bg44/bg56/",
  "dg23/dg22/bg30/bffffbbffffbg165/"]

/-- Packed bitset 6 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask6 : Nat := sunMask% [
  "g154/dg55/bfbffffffdffbg21/dffffdg10/bffffffddg43/bffffffffbg20/dg20/bg44/dffdffdfffff",
  "fffdg176/dfffdfffffdg22/dg17/ddg19/dffffffffdg18/dfffffffdffdg32/dg29/dg23/dg47/dg50/d",
  "g28/bg12/dffffbg36/9g326/bg157/bg41/bg396/bg40/bbg136/bg11/bg102/dg77/dg17/dg257/ddfff",
  "ffdg22/dffffffffbg32/bffffffffbg14/bg68/dg57/dg37/dg27/dfffffdg11/dfdfffffdg182/bfffff",
  "ddg22/9dg58/bg59/dg101/dg186/dffffdffbg15/dg15/bbffbfbg30/9dfffffffbg278/bg56/bg17/bg3",
  "2/bg44/bg56/dg23/dg22/bg24/dfffff9ffffbbg170/"]

/-- Packed bitset 7 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask7 : Nat := sunMask% [
  "g31/7g17/7g47/7g17/7g35/bbfdg14/9fffffbfbfffbbbffffffffdffdg12/df9dbfffffb9ff9g17/dbg1",
  "7/db9ffbbg10/ddg20/dg23/dffffddfffffffdffffffffdffffffdfdffdg20/dfffffdfffdg11/dg13/df",
  "ffffdg161/dfffdg16/bffffffdffff9dfffffff7ffffffffbffffffdf5ffddffffddg22/bg11/9dg19/dg",
  "161/d7ffdg14/77fdff3fddg27/3fdfdbbddfffffffffbfffffffffdfffffff3fffffffff7f39dffbf9g20",
  "/dffddg13/bffbg10/7bfffffbfffbfbffffffff77ffffbg19/7bff7g12/bffffb37bg21/bfffffbg23/3g",
  "17/33bfff3fbg15/7g19/bg21/bfbfffbfbg15/33g10/bg22/57ffff3g15/dg11/dffffffff7ffff9fffdf",
  "ffffdg13/3g17/15ffdg11/dfffffffbbg11/dffff57g11/7g23/7fffff7g29/3ffffff3fffffbg10/bfff",
  "ff3g12/bffff3g11/bg312/3g17/7ffffffbg20/bffbffffffffbf3fffff3bg20/bf3bg16/3bffbfbfffbg",
  "23/bfbfff3g24/5g24/3fffff3fffff7fffffbfffffffff9dg23/d7fffffffff9fffffdffffff7g30/7g11",
  "/7dg27/d7dg27/dg17/d7dfffffffffdfffffdg160/bfbfffbg13/bfdg22/dg12/dfbfbdffffffffbfbg31",
  "/dfffffffbfbg28/73g24/9fffffbg17/bg22/bg17/7dg10/3g16/dg11/5g52/dg15/dfd77fdfffffffdg1",
  "8/57g11/7fdff5g10/dfffffddffffddg16/7g12/57g10/57g15/dfffdfff7g10/dffdf7g11/ddffff5f7g",
  "13/dff57g10/dffffddg36/bfffffffdg13/5fffffdfffdfffbfdf5g13/bg15/5fbfdfffffffffbfdfffbf",
  "ffffbfffdg15/dg34/dfff7g11/7fffffffdg17/dg218/3f3fdg20/bf9dfffb9g17/9ffffffdfffffffff7",
  "fffbfbg15/33f9g10/39dffb3fffbg17/7g155/bfffff3g24/bfbffffffff7g17/33fbffffffff3g12/bff",
  "ff3ffbffffffff7ffffff3fbffffffffbbg10/77g10/3f3g16/37ffffffbg14/77g12/bg11/3bff7g11/bb",
  "ffffb3fbffffffff7f3fffffffffbfbfffbbg41/57ffffbfffff9bg10/7g41/9g23/bbffffbbg33/7g12/7",
  "g11/7g10/77g47/7g17/7g22/77ffff"]

/-- Packed bitset 8 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask8 : Nat := sunMask% [
  "g210/9fbffffffdff9g17/dg19/bdg14/dg326/bffffffdg29/dfdfffdffffddg34/9dg19/dg165/dg17/d",
  "ffffdg28/bfffffffdfffffffffbg17/bg12/9dffff9g23/ddg317/dg35/dg35/dg11/dg105/bg390/bg34",
  "/bfffffbbg22/bg17/bbg88/bfffffbg11/bg180/dg198/dg35/dg47/dg64/bg23/bg150/dfffffdffffff",
  "fdg33/dg13/dg11/dg63/dg17/dg13/dfffffdg15/dg19/dg45/dg23/dfffffdg47/dg29/dg34/dg23/dg2",
  "63/9dg22/9ffffffdg15/bg31/dfffffffbg179/bg53/bffbffffffffbg17/bg20/bffffffffbg92/bg14/",
  "bfffffbg29/bg133/bfffffbg165/"]

/-- Packed bitset 9 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask9 : Nat := sunMask% [
  "g151/bbg22/bfbg32/ddbffffffdff9g17/dbg18/b9fffbg10/ddg308/dg23/dg41/dg35/dg185/dg17/df",
  "fbfddg27/bfdffbbg29/bg16/bf9g23/ddg170/bfbfffbfbg35/bg27/bg17/bbg55/dg35/dg35/dg11/dff",
  "ffffffbg487/bg23/bg59/bg38/bg24/dg52/9dg34/9g86/dg47/dg176/bfbg19/dg35/dffffdffffffffb",
  "g33/dg111/bg127/dg13/dg18/dg14/dg13/dg11/ddg58/dfffdg14/dffdg13/ddffffdg15/dg14/dffffd",
  "dg36/bfffffffdg19/dfffdfffffdfdg13/bg15/dg19/bfffffffffdg15/dg34/dg23/dg17/dg218/bg24/",
  "bf9dg22/9ffffffdg15/bg15/bbg14/dfffbfffbg234/bg251/bfffffdg53/bg196/"]

/-- Packed bitset 10 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask10 : Nat := sunMask% [
  "g154/dg22/bffffbg25/df9fbfffffb9ff9g17/dg19/b9ffbg11/dg305/dg20/bffffffdffffbg17/bffff",
  "ffffdffffffffddg34/9dg181/dfffdg17/dfffffdg29/dg73/dfffdg172/bfffffbg35/bg46/bg33/dg21",
  "/dg35/dg31/dfffdg11/dg25/dg470/bg20/bffbffffffffbffffffffbg20/bg20/bffffffffbg79/bg17/",
  "bg180/dg176/bg21/dg35/dfbg13/bg31/dfffffffbfbg101/bg29/bg97/dfdg11/dg33/dg13/dfffffdff",
  "fffdg81/dg19/dg15/dg19/dg37/bg27/dfffdfffffdfdg13/bg15/dfbg11/bfdfffbfffffbfffdg50/dg2",
  "3/dg17/dg218/bg26/9dfffbg18/9ffffffdg15/bg15/bg13/bfdfffbfffbg233/bg11/bg17/bg29/bg199",
  "/bg83/bg165/"]

/-- Packed bitset 11 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask11 : Nat := sunMask% [
  "g154/dg37/dffdg12/dfbfbffffffdff9g17/dg19/bdffbg11/dg59/dg77/dfffffdg182/bffffffdfffff",
  "dg16/bffffffdg10/ddg22/bg11/9dg19/dg165/dg17/dg35/dg47/dg29/dg301/bg15/dg25/bfffffffff",
  "dg31/9fffdg11/dg25/dg470/bg32/bfbfffffbbg20/bfbbg16/bbffbfbfffbg85/bg11/bg102/dg77/dg1",
  "98/dg22/dg12/dg47/dg64/9g23/bg150/dg13/dg33/dg13/dfffffdfffffdg81/dg19/dg15/dg19/dg37/",
  "bfffffffdg13/dfffffdfffdfffffdg15/bg15/dfbfdg11/dfffbfffffbfffdg50/dg23/dg263/9dffffdg",
  "24/dg13/bfbg15/bffbg12/dfffffffbg245/bg17/bg29/bg50/bg28/bg11/bbg20/bffbg20/bfbfffbg13",
  "9/bg165/"]

/-- Packed bitset 12 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask12 : Nat := sunMask% [
  "3fff7fbbffff3fbg10/bffff33fffffbbfff77ff7f77ffffbfbfff33bfffbfbffffbbfffbfbfff77ff7g20",
  "/3ff7ff7ff7fffffff3fffff3fbfffffff7f9ffffffb5f5g14/9fbffbbfb7ffb3fffbbbb7fdfdddfff9fdf",
  "d9ff5fbfbfff9b995fdfddffdd5fffffffffdbf9g15/9797f99b95fffffff991f5ff9f95g289/5ffdff5ff",
  "fff5fffdg10/b5f5fff5ffff9dg16/bff5fff5f7ffbff7ff95fffffff7g11/5g14/95g11/5fffffff5ffff",
  "f5ffd5f99ffff9bdg16/9fbff9bfbfff9bbg14/dfbbff9b9fffffffff99fbffffbg28/99bffffffff99fbf",
  "fd9g11/bfbff19ff7f13ff5g14/1ff5f11ff5ff1g16/bfffff75ff5fffffff7fff5f9g33/dfffffff5ffff",
  "ff1ff7f11ff5fd9ffdg146/7fffff3ffffffbg10/bfbfff3fbfffffffff3fbfff7g19/bg11/bfff7g11/b7",
  "bg15/77g10/bfffff33ffffffbffffffff57ffff5fdg10/7ff7ffffffff93ffff7ff7ff7dfff9fbfdf111f",
  "5g19/555f5fffffff151fdfffffff711fdfffffff99ff5ff9ff7f191f5f15g436/9fff7fffff7f9ffbg12/",
  "7fbffbfffffdg14/bffbff9fff7fbfff7ffff97ffffdffdg11/bffbg18/7f9ff97fbg11/9ff97ff5g12/3g",
  "10/5fffff7fffff5fffff7bg16/53g10/d3fffffbfffff7g29/7fffff3g10/5g11/dfdg24/7f39fd7ffb3d",
  "7f7fbf7fffffffff9fffb99ffffb3fff399dffff9dff7f5f7ffffffff99g16/dfd7fbf3f7f39ff7f791f7f",
  "39fd7g145/dffddfdfdfdf9f9ddg11/df9ffdg10/bfffffdddf9f9fdfbf9fdfbfffffdf9fdfdf9dg14/bg1",
  "3/9fdfffffffbfbfffffffffbf9fffffffff93ffff777fff5fddg14/13f9fffbg16/bfbbff9b9g15/bfbbf",
  "fdg11/1f19ffffffff731dffffffff9bbbff13ffff171bff13fbffddffdg20/dg14/df77ff7f77dfdfdfdf",
  "dfddffdf777f7fffffffdfffffdf5f5fffffff5f5fdfffffff755fdff5ff7fff7f5f5fff7f55dfffddffdf",
  "f5ff5f7f7f7f5fdfdffffffff5ff7ffffffff57f5f7fff7g13/d75fffffffff5dff5fffdg15/5f5fdfffff",
  "fff5ff5ff55f7fddffff55ff7f555fff55ff7f77ff7fffffff1f99dffffffff3fffff3ff7ffff9dfffffff",
  "57fdffdfffdfbb9fdfb3fbg10/99ff77ff7fffffff139ddffffffffb995ffbd97f1bb95f1bff7g14/7ff7f",
  "ffffffffddfffffffff7ff7ffffdfff77f7ff7ff7ff7ffffffddfff7ff7fffffffffddg10/7f7g45/dffff",
  "7ff7g151/3f5fdg14/7ffffb9fddfffbdffbfbg11/9fffbbffdfffffff7f7fffbfbdff75dfffffffffb3fd",
  "fffffffffb1ddff15dff3ffddf33ffff33bfdf3g149/33ffffff7f7f7f3g15/77ff7ff7g10/77g10/333ff",
  "f777f7f3b3f7fbfffff777fffffffff3f3fffffffff7f3f7ff37f7fffffff33ff7fffffff33ff7f77ff7f3",
  "f7fff3f7bfffffffff3fb7f3bfb7fffffff3bbbff77g10/33bf7fffffff3b3bffffffff777f7fffffff33f",
  "bffffffff733f7fffff7f3fbf7f33ffff373b7fbbfbg16/7g13/7f1bf97ff939ff7ffbff7ffdffff99ff77",
  "7f7g13/9f9fff555f7g19/71ff7ff37b7f99bbffffffff575f7fffffff7g11/3f7g13/7fbfffffff7f7f7f",
  "ff7f7fffffbfffff3f7fffbfffff3f7fffbfffff7f7f7g27/7f7f3f7f7f3fff7f3f7fff3fff7f"]

/-- Packed bitset 13 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask13 : Nat := sunMask% [
  "g62/bg11/bg67/7fffffffff7f5g27/3fffffffffdffdg12/dfbfbffffffd7fdg17/dg19/7dffbg13/7f7g",
  "307/7g15/5fffff5fffffdg25/7ffffffffd5g19/dg14/d5g85/dg71/dg27/5g17/5fffff7g29/5g71/7g1",
  "78/bfffffbg64/7bg34/7ffffffbg30/7g17/7fffffffbfffffffff5g31/9fffdg11/dg25/bg447/7g22/b",
  "g30/7fbfff7ffffb7g19/bffbg20/bfffffbg11/bffbg76/7fffffbg35/7g61/7fff7d7fffff7g21/7g48/",
  "dg16/7f7fffff7g157/bg15/dg22/dg12/dfbfffffffbfffffbg31/dfffffffbfbg33/7g20/9g23/bg68/1",
  "g11/3ffbg42/dfffff7f7fffffffffdfffffdfff7f7fffffffdg19/7fffffffff7f7fdg13/5g25/7fff7g1",
  "5/7fffffffff7f7f7fff7g15/7g13/5g19/5f7g13/5g13/7fffffff7fffffff7g13/7g21/7g13/5ffdffdf",
  "ffdfffffdg31/5g15/5ffffdffffffff5g50/dffffff7fffff7g10/dg263/ddfffbdffbg21/dg13/bfbg15",
  "/bg14/ddfffffffbg17/bg159/7f7g21/7g31/7fff7fffffffbg17/3g11/7fff7g13/3g11/3g17/7ffbg17",
  "/b7fffffff3fffff7g13/bg11/3bg20/bg11/7f7f7fffffffbfbfff3fffffff7f7fbffbg40/bg18/dg22/b",
  "g41/bg49/7g13/7fff7f7fffffbg11/bg11/bg41/bfffff3g11/3fff7f"]

/-- Packed bitset 14 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask14 : Nat := sunMask% [
  "g49/7g59/7fffff7ff7g23/7ffffffffbffdg14/dfffffbfbfffbbfffffffffdffdg12/dfbfbffffff9ffd",
  "g17/dbg17/df9ffbbg19/ddg295/dfffff7g14/b7fffff5ffff9dg16/bffffffff7ffbfffffd5g34/95g18",
  "1/57ff5g14/5ff5ff3ff7g29/5g73/dfffdg152/7g19/bfff3fbfffffffff3fbfff7g19/bg27/b7g16/77g",
  "10/bg22/57ffff7g15/7g14/7ff7ff7ffffdfffdfffff5g31/55ffdffffffffbffdffffffffbg16/5g447/",
  "7fbffbg12/7ffffbg20/bffbffffff7fbfff7ffff97g19/bg23/bfffffbg11/dffdg27/5g11/5fffff7g18",
  "/3g17/bg35/7g60/d7fff7d7fffff7g21/7g48/d7fffffff7g14/d7g196/dg12/dfbfffffffbfdfffbg31/",
  "dfffffffbfbg28/77g22/bf9fffbg19/bffffbg17/bg17/7g10/33g16/bg166/7fffff7g24/5g38/dg19/7",
  "g15/dffdg10/75g50/7g13/7fffffffffdfffffdg31/5fffdg11/5fffff7fffffff5g50/dfff7ff7ff7ff7",
  "ff7fffffffdffffff7g10/dg218/3f7g22/bfdffffbfffbg21/dfffffffff7fffffbg15/b3g11/b3fdfff7",
  "fffbg17/7g159/7f7g24/7g10/7g17/77ff7fffff7fbg17/3g11/7fff7ff7g10/33g10/7g163/7g13/7ffb",
  "fd7ff9bffffffbg11/dffff7f7g44/7ff7ffffffffbbg33/7g15/7g11/7fffff7f7fffffbg23/bg39/7fbf",
  "ffff3g17/"]

/-- Packed bitset 15 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask15 : Nat := sunMask% [
  "g38/bg10/7g18/bg11/bffff7ff7g20/7ff7ff7ff7g23/7fdffffffbffdg14/dfffffbfffffbbffffbffff",
  "dfdddg15/bfffdbddffdfdfffdddfffffffffdbg17/9fdfffbbg16/9fddg289/dffdg24/5fdfff5g31/7ff",
  "ffffffddfffffff7g11/dg14/d5g11/7g19/d9ffffdbg17/dfffffbfffff9g34/d9ffffffbg28/99g15/dd",
  "g22/dbffdg17/5fd3ff5ff1g82/7ffffff1ff7g307/57g17/7g11/9fffff7fffff7g34/555fffffffff555",
  "g10/bdg10/bfffff9g10/7g437/dg14/bg54/7ffff9ffffffffdg56/9g149/dg29/d7g11/7g21/3fffff9d",
  "ffff9fffff5f7fffffffff9g18/d7fff3fffffff7g10/d7g145/dffdffdfdfffffbg15/dffdg16/dddg19/",
  "df9fdfff9g29/9fdfffffffffbg22/bffff777g21/d3fdfffbg42/bbffdg11/5f1g10/3fdg14/7bg10/73f",
  "bg147/dffdf7g18/5g11/7ffdg31/dfffdg21/dfdffffffff5ffdfffdfffffffff55g10/77g185/7ff7fff",
  "ff7ff7g24/ddg66/7g153/dfdg20/bfdffffbg46/ddg10/bg11/b9fdfffddfffffffffbg161/bg29/7ff7f",
  "f7g10/7g17/77ff7ffbg10/77g22/7fff7ff3g11/bg10/73g19/bfffffffff7fb7ffbff7ffffffffbffff7",
  "7g23/bbbffffffff777f7fffffff73g10/737f7fffffff7fffff7g47/dbfffffdbbfffffbfffffdg26/df9",
  "fffd5dg22/3g11/bbg49/7g11/7f7fff7f7g35/7fff7g29/7f7fff7g19/"]

/-- Packed bitset 16 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask16 : Nat := sunMask% [
  "7fff7fffffff7fbg31/7f7g13/bg11/bfffffbg31/7fffff7fffffff7g15/7ffffffffbdfdg14/dg11/bbf",
  "fffbffffdfddg12/dg10/ddfdg17/dbg17/9ffffd9bddg319/7g15/5fffff5fffffdg19/7g14/d5g19/dg1",
  "4/d5g11/dg17/7ffffffffbg17/bfbfffffffffbfbg35/bffffbg28/bg10/dffffffbg44/7fffff7ff1g22",
  "/7fff7g13/dg48/1ff7ffdg179/bfffffbg11/bg83/bg23/7g29/9fffff7fffff7g12/1g33/d55g10/b7g1",
  "0/9fffff9fffffdg446/7fffff7ffffbg48/7fffff7ffffb7g65/7g15/bg10/dg36/bg17/bg41/bg49/7ff",
  "9fd7g11/7g20/bffffffddffff9g16/99g19/7fffbffff9ff7ffdffffffff7g153/dfdfffbg35/ddg10/9f",
  "dfffffffff9fffff9g31/dg38/77fff7g18/3fdfffbg24/9g17/bg15/5f5fffffffff73fdfffffffffbbff",
  "f57g10/7g293/77ff7fffffff7g12/7fffff7ff7ffffddfffffff77fdg10/dffff7g12/dg31/5fffdd7fff",
  "ffff5fff7g38/7g11/7ff7ff7ff7ff7g14/7g77/7g153/dfdg20/9fdffffbdg24/dg32/bg11/bfddfffdff",
  "ffffddffbg161/7ffffff7f7fffbg16/7ff7g13/7g11/7f7fff77ff7fffbg21/7f3fffffffff7f7f7ff37f",
  "ffffffff73g10/7g180/bffffffbg12/dg28/9g28/3g11/9bg35/7g13/7fffffffff7fff7fff7f7g13/7g5",
  "5/7fffffff7fff7g11/7f"]

/-- Packed bitset 17 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask17 : Nat := sunMask% [
  "ffff7fffffffbfbffff7ff7fbbfffff3g11/7ff7fffffffbbfffff7g12/bfffbfbg25/7fffff7ff7ff7fbb",
  "bfffb7fffff7g10/bffffffb7f5g14/bbg10/b3fffbbffffdffddfdfffdffbffffbf3ffffffd5fdg17/dff",
  "fdfdffd5ffffffffb3f7f9bfddg31/bffbffffffff9ffbfffffbfffffbffbfffffdffdff9g20/9g20/dfff",
  "ffdg23/9ffffffffdg170/dfffffdfff5fffff5fffffdg16/dg17/d5g19/dfffdffffdfffffd5g11/dg10/",
  "dg15/bg13/bff9bfbfffffbfffbb9g11/dffdbf9fffbbfffbbbbfffff9ff9fbg15/dfffffdffdfffff9fff",
  "ff9ffdffdfffbg17/7ff7ff7ff7g17/7fffff7g20/bfffff3ff7g11/7g29/7g20/1ff7fffff7g155/7ff9f",
  "f5fbfffffddfbff99bf7ffbfb5fffffffbfffffdffddg21/795f9g17/df7fdfffff7ffff95ffdb97g14/d7",
  "d7g19/bfbffff5ffffdffffffbfffff9bffff7fffff7ffffbbfffff33g33/d57fffdfffffff7g10/9fffff",
  "97ffffdg155/3ff7ffbffffffbbfff7g17/bfb7ffffffff7fffffbg11/3bbffffbbffffbg22/7ff7g14/bb",
  "ffff37g159/bfff7fff7f7fbfbbfffffbfffffffffbfbfffffffff7ff7g15/3f7ff77f7fff3b7g21/7g21/",
  "bbbfffbbg31/bfff5ff7ff5fffff7fd7fffff7ff7ff7g21/3b7ffff9ffffbg16/5g18/3fffffbdfffdff7g",
  "35/dfffff7ffffd7ffd7d5g14/dffdfffffffff7g28/dffdfffffdffffffffdfd7ffffddffffffffd7d7g1",
  "52/3fffff5ff5fbfbffff5ff5fb1bfdff3g14/7ff7fddfb9fddfffbfffb7bfffffbd7fbfbg16/7fffff5fd",
  "5fffffdffbff7fbbfffff5ff7ffdg10/bffffff7g23/3f9fffffbffb3g10/bbfbfffbg40/d7fffffffdfff",
  "fffffbbffff97fffff7fdg26/ddfbffd5g11/dbb5ff7ff7ff7ffffbffbfffbff7ff37b7fffffff9g19/7ff",
  "fd5ff5fff7bdffffbfffbbfdf95ff7ffdg155/7ff7fffffffbfbbffffffffd3bbfffbfddg13/d7fdffdffd",
  "dffbbfffb3fbg10/bg15/dffffff7ffffffff5ffbb97fffffffdfff7ff7ff7ffffffff7ff7ff7g25/dffff",
  "ff7ff7ff7ff7fffffffdfff7ff7ff7ff7g32/7ff7g28/dg162/dg10/bdffffffffbf9dff9b9ffbg12/9ffd",
  "g15/bbffbfbg30/9dffbfbffbfbddff9g161/3ffffffff5g13/99fbfff7fd5ffffffff7ff7fffffdf9dffd",
  "ff7fffff7ff7fffffffdg17/dfffffddffdffff95ff1fb7fffffffb1g20/7ffbfffffffbffffffffb3bb7f",
  "fffb7fffffffbbfffff7g11/3g12/3bffffbg31/7fffff7fbfbfffb3ffffff7f7g21/7ffff5fbfffffffff",
  "bfffffd3g16/9fdg22/bg22/5fdffff7dffff3bfff9bg33/bf7fffffff7g15/7fffffff7fffffffbffffff",
  "f7fffbg11/bg19/7fffffff7g11/7fbfffffbfff7fff7fffffffff"]

/-- Packed bitset 18 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask18 : Nat := sunMask% [
  "g12/bg11/bg49/bfffbfbg63/bfffffffffdg55/bffffffffddg23/dffffddg13/bffddg43/9ffbfffffbg",
  "14/dffdffdg20/9g26/dg23/dffffffffdg176/dfffdfffffdg22/dg17/ddg19/dffffffffdfffffdg12/d",
  "g10/dg32/dg26/dffdffdg17/dffdg23/dffdg14/dg467/bg596/bg28/bg11/bbg148/bg102/dg95/dg162",
  "/dg11/dg28/ddffffddg46/ddg37/bg32/9ffffffffbg14/bg44/dg23/dg317/bg11/dffbfffffddg13/df",
  "fdfffffddfffbg17/bg15/dg19/b9g161/dg174/dg10/9dffffdffbg15/dg15/bbffbfbg30/9ffffffffbg",
  "177/dg22/ddg43/dg17/dfffffdfffdffffdg56/bffbg14/bg31/bbffffbg39/bg80/dg47/dfffffdffffb",
  "bg170/"]

/-- Packed bitset 19 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask19 : Nat := sunMask% [
  "g12/bg11/bg29/bg19/bfffbfbg45/bg17/bfffffffffdg15/bg39/bfbffffffddfdg17/dfffdg15/bfff9",
  "ffddg31/bg11/bffbfffffbg14/dg26/9g20/dg29/9g189/dfffffdfffffdg34/ddg19/dg14/ddg11/dg70",
  "/dffdffdg17/dffdg32/dg518/bg41/dg512/bg28/bg11/bbg46/bfffbg97/bg102/ddg17/dg41/dg16/df",
  "ffffddg173/dfbg11/bfbfdg22/dffbg11/bfffffffbfffbfbg31/dg31/bg32/9ffffffffbg14/bg68/9g5",
  "7/dg37/dg33/dg11/dfdg176/bg10/bffffffddg13/dffdffdffddfffbg17/bg15/dg15/dfffb9ffffffff",
  "dg50/dg23/dg263/9dffffdffbg31/bbffbfbg30/9dfffffffbfffdg274/bfffffbffffffffbg41/bg17/b",
  "g31/bbg44/bfbfffbg74/dg22/bg35/bbffffbg165/"]

/-- Packed bitset 20 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask20 : Nat := sunMask% [
  "ffff7fffffffffbg10/bfffffbg42/bfffffbg37/7ffbbg28/bg17/bg11/bbffffbg17/bg53/bbffffbg37",
  "/bg11/bfffffbfffffbg35/bg240/5fffff5fffffdg34/d5g19/dg14/dg12/dg26/bg17/bfbfffffffffbb",
  "9g21/bbg12/9ffffbg30/9ffffffffdffffffbg17/7ff7g23/7fffff7g26/3ff7g11/7g50/1ff7g182/dff",
  "ffffffdg13/dffddg22/ddfdg17/dg14/dfffdfdg57/bfffff9fffff7fffff7g11/33g33/dd7g11/7g10/9",
  "fffff9fffffdg450/7f7fffbbg17/bg28/3f7fffff7fff3b7g21/7g22/bbg101/bg16/dg18/bfffffbg49/",
  "7ffffd7fff7d5g56/dffdg17/7g14/d7f7g161/dfffbg10/bfffffbg19/ddfffffffffbg11/bdffffbg40/",
  "bg29/7g23/3f9g27/bg49/dg14/d7g305/7ff7g10/bfffffffff3fffffbfddg27/bffff3fbg10/bg35/b97",
  "fffffffdfff7ff7ff7g50/7ff7ff7g269/bfdfff9bdg34/bg36/dg12/dffbg161/7ffffffff5g20/7fd5ff",
  "ffffff7ff7fffffdffffffff7fffff7ff7g25/dg14/dfff1ff7ffffffff3g191/bffffffbg41/bg35/bbff",
  "f9bg165/"]

/-- Packed bitset 21 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask21 : Nat := sunMask% [
  "g12/bg11/bg49/bfffbfbg37/7fbfbg21/bg41/bg23/bg53/bg339/5fffffdg40/d5g19/dfffdg10/dg12/",
  "dg10/dg32/bffbg26/dff9g17/9ff9fbg15/dg23/dffdg24/7fffff7g17/7fffff7g29/7g11/7g53/7g161",
  "/7g23/7fffff5g13/dffdg22/7d5fdg32/dfffffd7g15/7g71/bg229/7g10/bg24/7g28/bg10/bg41/bfff",
  "ff7g167/7fffffbbg17/bg28/3f7fffff7fff3b7g21/7g23/bg96/9g40/bfffffbdg318/5fbfbfffffff5f",
  "bg21/7ffffddffffddfffbfffbfffffffbd7fbfbg49/7g55/bg14/bg68/dg57/7g29/7fffffffbg19/7g23",
  "/bfffffff7g169/bffbg11/bfffffddg22/ddfffbffffffbg10/bg35/b97g11/7fffff7g53/7g88/dg174/",
  "dg10/dfffffdg18/dg52/dg186/5g13/bffffffffd5g11/7fffffffdfffdg11/7g25/dg14/dffffff7g226",
  "/dg53/dffffbbffffbg165/"]

/-- Packed bitset 22 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask22 : Nat := sunMask% [
  "ffbfbbf73ff3ff3733f73ffff73733ffbfbff73f33ff37fff77777ffbffbff3fb3ff373fffffffff7773f7",
  "773bff7f3ff73f33ffbfbbf73733f73f3ffffffff7f733fffffff737339f9999fb9f99dddddffffffffdfd",
  "fdb9fb99b9b9bbb9b99fffffffff9f99ff9f9f9d99ff9999b99fd9dd99db9bf9df9fd9ffbb9d99bdf99f99",
  "ddfdddbbffbb99fd99ffffffd99999g288/dfb999533f11513157fb3fffff311151311151f1f1ffffff777",
  "777ffb999ff3f315131f1d13d117f31717137337bff3f513f135f311171311f5f31f1f3373351f511g12/9",
  "f9b999b9f9f999bdbffbbfff9bb99999b99999bf9b9bb9fffffff9fbb99ff9f9999bbf9999b99ffbbfb9f9",
  "bdb99ff9f9d9f9b99db99f99f99999b99bbbfbbddfffdffffffff9b99bfbfff131f5111115f7333fff1315",
  "1111951111173bfb9ff77f7f7bf99d9ff1f55111g11/1951ffffff3b7fffff1f53955151f9d9f99999d977",
  "7f771ff551ffffffd311519fd99b135f1111f11f7373fff17113117f1133f33b31711f777f779fdd99ff5f",
  "11ddddfd9159111f5151115313195f1f935f13995511ffffff55ff753377b311f511ffffff115191ffbbff",
  "f73ff3f333f3fffffffb33fff333f3f3f3f3f333fff777f7ffbbfbfffffff3f3fbffffffffbbfff333fffb",
  "7ffff33ff3ff73f3fffffff333f3f777f7fbfff3fffffff333f3ffffff5f5fff5d555f7bf7fffd755fffff",
  "ffd99dbff9351f7f777fffffffff1f1ff9fdbfdd1d9f7f377f59173f595f5f5d5f5f59ff1f79151f5915ff",
  "7b777f59f51fffffff59351g145/9f9bf91f9f111f9f537fb7ffffb3551fd3111ff331g12/9f9b9fffbf73",
  "1f93b19f9b191fb3511ff7935fdfff5fdf571f9f3f7ff3191f93313ff7333ff73fffffff9f9b99bfbffb13",
  "1ff1f99fff7b3fffff7fff111ff1111ff1313fffffffffdf9ff9ff3ff3991ff9995ff11f1ff9119ff3ffff",
  "fff19ff3ffffff711ff531fff1373fff11fff1ffffff111ff19f9fd99f9ff99f1153fff3ffff3f519f9151",
  "9fd971bf315fff7f77bf99d9ff3f519f1173ff19519f11d39f9bdbdf5fff9f1f53bf3373ffffff9f135fbf",
  "bffbbff571ffffff9fd9f99fbffd533ff5113ff7733ffff13ff5ffffff15bff5313fff7f7ff7ffffffff3f",
  "f5ffffff9f7ff5ff3ff7193ff7197fffffffff113ff5f13fff11bff5373ff755fff5ffffff333fffdfddfd",
  "5fdf75ffffff7f77ffff7ff55f55755f5f75ff757f7f7f77dfddfdff5f7fff75f5dfddf55f55755f57777f",
  "7f7fdfdfff5f55757f55755ffd757f77777ff575ffffffdfddg14/3333337333fff33333b333333333f7bb",
  "bbbfff777fffffffff3ff3b33333b33bb73f33fb3333333b7f3f333ff7333f3b73f33333b33377777733f7",
  "33ffffffb3f3339f99f99f9f99fff99bffbbffffb99b9f9d999f99b9bfbfbg15/9f9b9f99b99f9f999f99d",
  "99f9b9b9fdfdf9f9f9b9f9999ff9b999f9999bfbfbbbffdd9g12/bffbbf333f331117577333fff137f1111",
  "3f5f37333ffffff777777bfbbbbffff15111331911bb11f1351111313ffffff111f13931317f11315g12/1",
  "9f711ffffff1353159f99991f3f1fffffff73fffff9b9f99911119b9bb931711f77f777bfbbbbff9fdd111",
  "931911df11f1151113313195f9f111f13f1511171191fbd9999f3373715f511ffffff555f55dfdfdd57df5",
  "d55d75777f7fff5f75555df55f5d77d75f75f77ff77dfdfddffdf77ffffffdfdf555fd755dddfdfdddf5f7",
  "fdf5755d75575f7555ddfd577fff755f755ffffff55d775g157/b9b9ff33bfff9b999f19911f33933f1391",
  "ff77f77ffd9f9ff3f19fffffff99999ff5d55f91b17fd5f5ff11f53f15911f11911f11b11fffffffffd91f",
  "fffffff19f1ffdf9dff5f15g14/7f17ffff1g11/9fff7f7fffdffdff5f15ff5f35ff5f15ff5f5dff5f17ff",
  "5f1fff5ff7ff7f3fffdf15ffff55ff7f77ffff35g12/9f999f135f1f1f111f7333fff1311f99999fbfbbff",
  "31311fffffffdf999fff1f1f91113fd55f5f1f115f15971f195f1f919f1f99999f711f1f1f111f33f77f11",
  "f53fffffff11119g145/dffd995fff1951f51f73f7fffdfdfd55f55d51f533f1f51f77f777ffff99ffff11",
  "71f533d1fd115ff5f1f1f71359ff1f5fff13d9f51171ff1555f51173f7f351f511ffffff51f591g156/911",
  "15ff777fff1311f91111f9999bfb1311ffff77fff999fff1f1fffffffb1191fffffffd5575ff95f9f911ff",
  "f9b9d9ff7777fffffffbbbfbfffff1g13/9f99991fff1f1fff137fb3ffffb1131f91113f91317ff11f7fff",
  "f79f9999ff9ff3ffffffffbb3b9f99d91f9313ffdf9f1f9f175fd555ffffff1f9f313fb7735ff51fffffff",
  "1ff151"]

/-- Packed bitset 23 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask23 : Nat := sunMask% [
  "ffbfbbf73ff3f73733f737fff73733ffbfbff73733f737fff77777ffbffbff3f33f7373fffffffff3773f7",
  "3733ff7f3ff73f33ffbfbbf73733f73f3ffffffff7f733fffffff737339f9999fb9f99dddddffffffffdfd",
  "fd99f9999999bbb9b99fffffffff9f99ff9f9f9999ff9999999f99d9999b9bf9df9f99ff9b999999f99f99",
  "ddddddbbffbb99fd99ffffff999999g288/dfb999533f11513113733fffff31115131115131f1ffffff777",
  "777dfb999ff3f115131f1d139115f31515133137b7f3f513f135f311171311f5f31f1f3373351f511g12/9",
  "f9b999b9f9f999b9bfbbbfff9bb99999b99999bb9b9bb9fffffff9f9b99ff9f99999bf9999b99ffbbfb9f9",
  "b9b99ff9f999f9b999b99f99f99999b99bbbfbbddfffdffffffff9b99bfbffb131f5111115f7333fff1315",
  "1111151111173bfb9ff77f7f79f99d9ff1f51111f7fffffffff1151ffffff3b7f7fff1f53111151f999d99",
  "999d9777f771ff551ffffff1111519fd99b135f1111f11f7373fff17113115f1133733331711f777f779fd",
  "999ff5f11ddddfd9159111f5151115313195f1f115f13115111ffffff55ff7533773311f511ffffff11511",
  "1ffbbfbf33ff3f333f3fffffff333fff333f3f3f3f3f333fff777f7ffbbfbfffffff3f3f3ffffffffbbfbf",
  "333fffb7ffff33ff3ff33f3fffffff333f3f777f7f3f7f3fffffff333f3ffffff5f5fff5d555f7bf7fffd7",
  "55fffffffd99dbf79351f7f777fffffffff1f1ff9fdbfd91d1f7f377f59171f595f1f5d5f5f59ff1f79151",
  "f5915ff7b373f59f51fffffff59151g145/9f9bf91f9f111f9f137fb3ffffb3111f93111ff331g12/9f9b9",
  "fffbf331f93319f9b111f93511ff3135fdfff5fdf571f9f1f7ff3111f93313fb7333ff73fffffff9f9b99b",
  "fbffb131ff1f99fff733fffff7fff111ff1111ff1313fffffffff9f9ff9ff3ff3111ff1911ff11f1ff1111",
  "ff3fffffff11ff3ffffff711ff111fff1333fff11fff1ffffff111ff19f9fd99f9fd99f1153fff3ffff3f5",
  "19f11519f1171bf315fff77779f99d9ff1f519f1173ff19519f11539f9bdbdf5fff9f1f53bf3373ffffff9",
  "f115fbfbffb9ff571ffffff9f99f99fbffd133ff5113ff7733ffff13ff5ffffff113ff5313fff7f7ff7fff",
  "fffff3ff5ffffff9f3ff5ff3ff7113ff7197fffffffff113ff5f13fff113ff5333ff755fff5ffffff333ff",
  "7dfddfd5f5f75ffffff7f77ffff7f755f55755f5f757f757f7f7777dfddfdff5f7fff5575df5df55f55755",
  "f57775f5f7fdfdfff5f55757f55755ff5757f77775ff575ffffffdfddg14/3333337333fff333333333333",
  "333f3bbbbbf7f7777ffffffff3ff3333333b33b333f33f33333333b7f3f333ff3333f3373f333333333777",
  "77733f733ffffff33f3339f99f99f9f999ff99bffbbffffb99b9f99999f99b9bfbbbg15/9f9b9f99b99f9f",
  "999f99d99f9b9b9fdf9f9f9f9b9f9999ff99999f9999bfbfbb9ffd99g12/bffbbb333f331113137333fff1",
  "33f11113f1f33333ffffff777777bfbbbbffff11111331911b111f1351111313ffffff111f131113137113",
  "11g12/11f711ffffff1113119f99991f1f1fffffff733ffff9b9f91111119999b931311f777777bfbbbbff",
  "9f991111319119f11f1151111313195f1f111f13f1111171111f999999f3373311f511ffffff555f55dfdf",
  "dd57df5555d75777f7fff5f75555df55f5d77575f75f77ff77dfdfddffdf57ffffffdfdf555fd755dddfdf",
  "5ddf5f5fdf5755d75575f75555df5577fff755f755ffffff55d775g157/9999ff33bfff9b999f11911f119",
  "33f1391ff77f77ff99f9ff1f11fffffff99999ff5d55f11b13f95f1ff11f13f11911f11911f11911ffffff",
  "fffd11ffffffff19f1ffdf9dff5f15g14/7f17ffff1g11/9fff7f7fffdffdff5f15ff5f35ff5f15ff5f55f",
  "f5f17ff5f1fff5ff7ff7f3fff5f15ffff15ff7f77ffff35g12/9f999f131f1f1f111f7333fff1311f99999",
  "fbbbbff31311fffffff9f999fff1f1f11113fd55d5f1f115f11131f195f1f111f1f99999f711f1f1f111f3",
  "3f73f11f53fffffff11111g145/dffd995fff1151f51f73f7fffdfddd55f55551f533f1f51f77f777dfff9",
  "9ffff1151f533d1fd115ff5f1f1f71359ff1f5fff1351f51171ff1151f51173f7f351f511ffffff51f511g",
  "156/91111ff777fff1311f91111f9999bfb1311ff7f77fff999fff1f1fffffff91191fffffffd5575ff95f",
  "1f911fff99999ff7777fffffffbbbfbfffff1g13/9f99991fff1f1fff137fb3ffffb1131f91111f91313fb",
  "11f7fff779f9999ff9ff3ffffffbfbb339f99d91f9313ffdf9f1f9f135fd555ffffff1f9f313fb7331ff51",
  "fffffff1ff111"]

/-- Packed bitset 24 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask24 : Nat := sunMask% [
  "g14/7ff7fffffff77ff7g19/7ff77ffffffff7ff7ff7f7g11/77ffffffff7f7ff7fff7ffffffff7f77f77f",
  "7g12/7g10/77g442/7g17/7b7fff7ffffffbffffff7fff7g13/7ffffbffff7f7fff7ffffffbg11/bg10/7f",
  "7ffffbffff7bg168/9fff57g15/9531ff957fffb7bfffbffffffffbfffdfffff5fdg23/3g10/3g12/9ff9f",
  "bffffffbffddbffffffdffddfdfffdb575f57bffb7fffffffff7b53bf7f77bbfbfb3ffb7f77ff7f9fdfdff",
  "f5f57fffffffd59537fdf77fddffffbfffff77g22/b7ff3g20/bffff7fff7ff7ff3fffffffffbfff33bf7f",
  "bfbfbf3fbfff7fff7g15/bfbg20/7ffffbbffbg13/3bff3fffff7fffff3fffffff7fff7ffffff5fffff7ff",
  "f7g11/dg17/7f7fff7g11/5g13/7fff7fdg11/5fffdg13/5fffff7fff7f7g11/5g295/bffb3f3ff7g18/5f",
  "7ff7ffffff3g11/dfdfffffffffdf9fffffffff5fdfffdf9g14/3ffffff7f5ff73ffff33fbfff9ffff3fff",
  "fff5fdff7dfdfdfffbg17/7f57ff9bdf9fdbfbffff7fffffffbffbffff7f53df1d73ff1b53dfffd7dffffb",
  "dfffff9f1fd3g12/bf3b7fffffffbffdf3ffffffdfddffdfffff777ff73f7g14/7fffffffdffffbg19/7ff",
  "7ffffffff7ff7fffff7ddffff1d7g26/7ffffffdffff7fffffff7ffffdfddg22/7ff7ffffffdf5f7fffff7",
  "fffffffffddffff5fffff7df7ffddff5fdf77ffdfff7f7f7fdfdg18/d77ff7f777ffdf7g24/7f7ffbfffff",
  "ff77f73f3ff7ffb7g26/bf37f73fffff77g10/bff7f7f7bfff7ffffff7fffff73ff737f7f77f7fffbfffff",
  "ff7ff77dffdg24/dfbg11/bg21/dfdffdffffffffbg11/9fffdfffffdg11/df9ffdffbffffffffddg20/3b",
  "ff7ff7ff7ffffffff3ff3ff1ff7fbfffbfffffff7ff7g27/bf7ff99ffbfffffff51ff3ffffffff1f77g17/",
  "3ffffffffdf77ffffff5g36/7ff7f77fff7g10/df5f5d77ffffff5fff57dfffff7ffffff55fffffffff7f5",
  "d5ffffdffffff775ffddfffffff55df57ffffdf5fff5f7ffff7g19/dffff77ff7fffffffdfffdg17/577ff",
  "f57ffffffddff7f7fffdg11/df5ffff77fffff75ffd7g171/bg16/99fffffb7bf3ff7ff7ff77ffd9ffffff",
  "7bfffffffd99fbffff7ffffffffdff7g20/31f7g10/dg16/dg65/5ff7ff5fffffdfffffdfffff5g20/7fff",
  "fffff7ff7fffff7g14/dddfff7f7g22/9dfffbffffffb7fffffffffd9ffffffdfffffffff5f5fffbf5fffd",
  "fffff7f5fffffdfffffffff1fdfff1d7fffff7g16/dg151/bffff7f7g24/bff7ff3fffff7ff7g12/b73ff7",
  "3ffff737ffff7fbg10/7ffff3ffffff7fff7f77ff73fffff377fff3ffffff77fff7g156/bfff7ffffffffd",
  "7f7fdb1f7f999fffbfff7fffff7fffdg27/dddffff97g54/dfbffffff7fff7g11/7b9ffd7fffff7bffff7f",
  "ffffff9fffdffffffbg11/b9fffdfdffffbffffdf5fffdg13/5g11/5fffdfffffff5ffd5f"]

/-- Packed bitset 25 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask25 : Nat := sunMask% [
  "g49/7g47/7g17/7g508/7g29/7g215/dfffdg17/df1fffdg19/bfffffffffdfdg23/3g23/9g15/dg25/bg1",
  "3/7fffbffffffbg10/77ffffbg19/7fff7g18/7g23/b7g48/bfffffbfffbfbfffffffff7g19/bg22/7ffff",
  "bg17/3bg33/dfffff7g15/dg49/7g17/5fffdg19/7g17/5g470/bfffffbg14/bffbffffffffdffdfffffff",
  "fdg11/dfffff9g17/bffbffffffffbg29/3g24/dg36/7g15/9d7g33/dg43/7g30/dg10/7dffffffffdg11/",
  "7f7fffdg20/dffff7ffffffdg186/dfbg33/dffffdffffffffbg21/dg13/bg78/7g158/dfdg11/dg18/5g1",
  "2/7ffffffdffffffffdffddfffffffddffdfffffffdfffdf7g41/dfffdg17/df7g11/ddg22/dg12/dffdg2",
  "06/7g276/bg18/9ffffffdg11/dfffbg29/3fffff3g24/dg471/9bg52/97g195/"]

/-- Packed bitset 26 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask26 : Nat := sunMask% [
  "g17/7g31/7fff7g29/7g13/7g12/7ff7ff7f7g485/7fffff7ffffffbffffff7fff7g23/7g12/bg22/7f7ff",
  "ffbffff7bg168/9fffdg16/ddb1ffd5ffffffbg12/bfffdfffffffdg23/3g23/dffdg12/dbg18/dg19/7ff",
  "7bffffffbfffbbfffff77g33/7g13/7g23/b7ffbg35/3g15/bfffbfbfbfffffff7fff7g15/bg27/bg18/bf",
  "f3g11/bfffffff7fff7ffffffdfffff7fff7g11/dg19/7g47/5fffdg13/5fffff7fff7g13/7g298/bffbg2",
  "1/7g55/bg27/7ffff37g17/7ffff7ffffffffbg17/7f57ffbbfffffbfbg12/bg15/7fff7f57ffffdfdffff",
  "bdfffffdfffdg13/bf3b7g37/7g16/7g12/bg31/7ff7g12/9g28/7ffffffdg20/dg22/7ff7g27/dg10/7g2",
  "1/7fffffdg20/dffff7ff7fffdg26/7g13/7f73ffff7g32/7g21/bg29/b7f7f77g13/7ff77fffdg24/dfbg",
  "11/bg23/dffdg20/9fffdfffffdg13/9ffdg33/bbg17/3ff7ffbffffbg14/7g32/bbg10/5g44/77g66/dff",
  "f7g11/7g14/5g12/7ffffffdffffff7ffffdfffffffff5ff7fffffffdfffff7ffff7g19/dg16/dg22/7fff",
  "ff7ffffffdg23/5ffff7fffffffdg192/bffffffffbfbfffffffff7g28/7g11/7g21/3f7g93/7fffff7g47",
  "/7ff7g21/ddg33/bffffffbg11/9g18/5fffff5g11/5fffffdfffffffff3fffffff7fffff7g16/dg471/9f",
  "fffbg245/"]

/-- Packed bitset 27 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask27 : Nat := sunMask% [
  "g97/7g12/7f7fffff7g467/7g17/7f7fff7g13/7fff7g25/7g33/7g11/7g169/9fff5g17/5f1fff5g19/bf",
  "ffdfffffffdg47/dg15/dg19/dfdfdfbffbg11/bdfbfffffbffbffbffbffffffffbg30/ddg213/7fff7g11",
  "/dg17/7f7fff7g43/5g17/dfffff7fff7g337/5g11/7g11/dfdfffffffffdfdfffffffff5fffffff9g33/7",
  "g17/7g33/5ffffbdf9ffbffffff7fffffffbg11/dffd7ffffb5fdg17/dg17/bffb7g10/dg158/dfddg34/d",
  "g17/ddg10/7fffffddffdfffffffdfffffffffdg20/dffff7ffffffdg26/7f7g23/7g29/7fffffffff7g41",
  "/7f7g21/dffdg26/bg11/bg23/dffdffffffffbg35/9ffdg11/ddg20/bbfffff7g17/9ffffbg11/7g35/b9",
  "g10/5g12/3g29/dg153/5fffff7g24/dffff77g10/dg23/7g35/dfffff7ffffff5g192/9g10/bff7ffffff",
  "fffdg59/5g174/ddfff7g29/bg17/ddg16/5fdfffffffffdg23/3fffff5dg23/dg156/7f7g30/7g22/7fff",
  "7fffffff7g29/7fff7g14/7g10/77g160/bg17/dfdfffd9dg17/dg28/ddg201/"]

/-- Packed bitset 28 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask28 : Nat := sunMask% [
  "g49/7g47/7g17/7ff7g467/7g17/7f7fff7g13/7fff7g13/7fffffffff7g35/7g11/7g169/dfff5g17/5f1",
  "fff5fffff7g13/bfffffffff5fdg47/dg11/bfffdfffffffdfffdg13/bg17/bffffffbg16/bg66/bg29/7f",
  "fffff7g12/bfffffbg15/7g19/bg27/bbg16/bbg33/5fffff7fff7g11/dg23/7g11/5g19/dg11/5fffdg19",
  "/7fff7g13/5g465/7ffffbfffffbg14/bfffffffff7fdffd7ffffb7fffffffdg11/bg17/bffb7fffffffbg",
  "29/7g24/dg24/7g63/dg43/7g13/7g16/dffff7fffff7fffffffff5g17/dg20/dffff7f7ffffdg186/dfbg",
  "33/dfdffdg42/dfbg15/dg20/7bfffff7g11/7g10/bg11/7g30/bffffdbg11/3g11/3g39/5g41/7g15/df5",
  "fff7fffffff5fffffdg12/57fffffffff7f7ddffffdffffff7ffffddfffffff55ff5fffffff5fff5f7g24/",
  "dg16/dfffdg17/5f7g17/7g15/dfdg12/dffdg197/7ffffffff7ff7g11/7g231/7g24/9dfffbg18/9fffff",
  "fdg11/dfffbg29/3fdfff3g24/dg156/7f7g36/7ff7g13/7fff7fffff7f7g17/7g11/7fff7ff7g22/77g16",
  "4/7fffffffff7f7fdffffff9bg13/7g31/ddg70/7fff7g11/7f9fff7fffff7g13/9fffdg19/9fffffdg11/",
  "dfffdg13/dg11/dg11/5fff5f"]

/-- Packed bitset 29 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask29 : Nat := sunMask% [
  "g14/77g28/7g40/777fffffffff77f7fffffffff777fffff7ffffffff7g13/7g441/33f7f77g12/7f7f7ff",
  "f7ffbg10/777f7fffbg10/33fffffff7f7fffff73bfff7bff7g15/3f7fff3fffff3f7ff7g166/dfff5f5ff",
  "55g11/df5ffd5ffff7ffffffff7ffffffffddfffffff5g23/7g23/dffdg12/dg10/5ffffffff9bdfdg15/7",
  "35f9fff5f3bf3ff3f7b7f777f7g25/1fff5ffddbfffffffff77g15/dfffff7377g17/5g154/5fff5f555g1",
  "0/5dg17/7f7f7g23/bfffffffff7f177f7f7fff7f7f5g13/df15fffff77ffff7ffffffff7ff5g152/7ffff",
  "fbfffdg10/3ffffff5f1ffbg14/9ffbg17/bff1fff5fffffdfffffff5g17/dff37g23/dfffffff7f3g21/5",
  "fdg21/dfdg21/5fffff7f9g33/7f7g15/7g13/bfff9ff9g10/3f5fff99df9fdbffbfbb7fff7f7fbfbfffff",
  "ffffdffd7fffbb7f9fffdfff9bdfffffffdf3f5g13/bff37g10/5g164/7fff7g15/7fff7fff7f7f7g17/dd",
  "g10/7fffffffffdfffffffdfff7fff7fdg11/7ff77ffffd7f7f777ffff5g26/77777fffffffff7f7fffff7",
  "fff77g10/7g16/7g10/7fffff7f777f7fff7g22/77f7f77g15/7ff7g17/dg13/bfffdfffffffbg23/dg11/",
  "bfffffffffdfffffdf9fffdg13/9fffdg11/dg21/3f7fff7g11/3fffffbg19/7g21/bfffffff5fff3f5fff",
  "ffffff3fdfffffffff3f7g17/dg11/5g31/dfdffffbg28/5fdd7ffbffff5fff7ff3777f7f7ffff1g10/7f7",
  "f7ffffdfff7f77ff7f5ffffffff75df7fffffffdg30/dfffff7g10/dg23/dffffffdfffffdg22/dg12/5f7",
  "g190/bg10/b3f7fff7fffffdg25/7ff9ff7fff7f7ffd7f7fffffffff7f7fff1g37/5g17/dfffff5g15/7f7",
  "g15/7fffffff7fffff5fff7f7fff5f5g17/7fffffdfff7g35/d9g11/dffffbfffffbfffffbbg10/99g10/d",
  "9g16/dfffffdg17/bffffffdg23/dg156/7ff7f77g20/bf7fff7g26/7ffbg13/77g23/7ffffffff3f7fff7",
  "f7fffffffff7g173/d7fffffffffd9dfffff7g11/dg16/bg11/d5ffff97g63/5g14/9ff9f99ff3fbbg16/d",
  "g17/bbff9fffffff93ffffdfff1fbg15/dfdg12/dg14/"]

/-- Packed bitset 30 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask30 : Nat := sunMask% [
  "g14/77g81/7g12/777g28/7g444/7g37/7g27/7g35/7g11/7g175/7ff77g13/7ffffffff7g131/bffbffff",
  "fbbfbff3ffb7f777f7g29/7g14/7g23/b77g176/7fff7g29/7f7g47/7fff7g23/7g313/7f7g21/7g55/bg3",
  "3/7f7g15/7g31/bfffffbbffbffbffbfffffff7f7fbg15/7fffbb7g23/7g13/bff3g238/7g21/7g29/7f77",
  "g32/7ff7g51/7g52/7ff7g15/7ff7g31/bg11/bg71/bg55/bfffffbg19/7g33/bg55/7g71/7g26/7g12/7g",
  "13/7g14/7ff7g44/7g276/bg10/bff7fff7g31/7g11/7fffff7g15/3g37/7g39/7f7g15/7fffffff7fffff",
  "7g11/7g17/7fffffffff7g36/bg22/bffffffbg11/bg52/bg187/7ffff77g20/bf7fff7g26/7g41/7g10/7",
  "g15/7g185/bg250/"]

/-- Packed bitset 31 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask31 : Nat := sunMask% [
  "g14/77g69/777fffffffff7ff7g523/77g17/3g16/7g27/7g11/7g178/77g124/7g305/77g29/7f7g35/7f",
  "f77f7fffff7fff7g23/7g169/7g29/7g17/bffbg17/bg74/7g79/bg51/7g57/7fbg15/7ffffbg11/bg41/7",
  "g164/7g61/7g21/7g29/7f7ffffff7g29/7g51/7g52/7g21/7g153/7g17/bg25/7g33/3f7g53/7g86/3777",
  "ffffffff3g23/7ff7ffff7ffffffff7fff7g44/7g290/7fff7g34/bff7fffff7fffff7fffffffff7f7g41/",
  "7g39/7f7g15/7g17/7f7fffff7g27/7g324/7g23/7g47/7g33/3fffffff7g244/7g201/"]

/-- Packed bitset 32 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask32 : Nat := sunMask% [
  "g14/77g69/777fffffffff77g11/7f7g475/7g24/bg18/bg10/73g16/3bfff7g19/7g11/3g336/bfffffff",
  "f3bffff3fff7f77ff7g34/bfffffffff77g21/737g173/7fff7f777g29/7f7f7g35/377f7fffff7g27/7ff",
  "ff7g185/bg11/bg17/bg17/bg74/7f7g77/bg33/7f7g15/7g17/bffbg20/bffbffbfbf7fffffffffbg13/7",
  "ffffbg10/bbg10/bg30/7g194/7g31/7g21/7fff7g25/7f7f7ffff7g26/7fff7g22/7g27/7g22/7fff7g25",
  "/7g21/7g43/bg53/bg55/7g43/7g33/7f7g53/7g87/77g20/7f7g18/7ffffffff7g337/bf7fff7g34/bff7",
  "fffff7fff7g11/7f7g41/7g39/7f7g15/7g17/7fffffff7g27/7g59/bfffffbg11/bg241/7ffff77g53/7g",
  "17/7g23/7g16/7g195/bg35/bg12/7g69/7g23/3fbg57/3g47/"]

/-- Packed bitset 33 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask33 : Nat := sunMask% [
  "g14/77g69/777fffffffff7g12/7f7fffff7g464/7ff7g17/7ffffffffbg29/7g16/73g26/7g11/7ff7g17",
  "0/7f7ff77g124/7g29/bffbfffffbbfbffbg44/bg33/bg178/7fff7g29/7f7g35/7fff7fffffff7g27/7g3",
  "91/7fbg33/7f7g15/7g33/7fffbbffbffbffbfbf7fffffffbg15/7fffbbg11/bg10/bg15/bff37g10/7g18",
  "4/7g41/7g53/77fffff7g26/7f77g10/7g11/77g10/7g33/7f77g29/7ff7f77g50/bg11/bg71/bg37/7g17",
  "/7g25/7g33/7f7fffffffff7g11/7f7g29/7g272/7f7g190/bg10/bbf7fff7g37/7fffffffff7g17/7g37/",
  "7g39/7f7g15/7g17/7f7g33/7g59/bfffffbg253/7ffff77g22/7g30/7g17/7g23/7g10/7fffff7g195/bg",
  "48/7g201/"]

/-- Packed bitset 34 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask34 : Nat := sunMask% [
  "g14/77fff7g18/7g42/7fff777fffffffff77g10/77g16/7f7g10/7ffffffbfffbg28/bbbbg28/bffffbbb",
  "fffffffffbfbfffffffffbg22/bffffffbg11/bbg293/bfff733fff7f7g11/7fffffffff7bg18/bg11/3ff",
  "ffbbfff7fffff733g22/77fffff7ffff33ffff3g16/bfbffffbbffffffbfffffbg50/bbbbfffffbfffffbg",
  "26/bffbffbbg173/bg11/7fbfffff3ffffffff3bf3ff33ffff77ffffbg23/3ff3ff73f3ffffffffb7g22/3",
  "3f7g14/bffbg154/7fff7f777fffffffff777g17/7f7f777g31/7f377fffffff7f7g17/77fffff77ffff7g",
  "10/3g150/bg12/7ffff7g17/bg17/bg11/bfffffbfffff3g47/7g11/bffffffff7b3fffffffff7g23/7bg2",
  "3/b3ffffbffff7fffff7bg11/bbfffffffff7f7fffffffff7f7g15/7f3g15/bffbfffff3ffffff7fffffff",
  "bffbffbg11/bg14/b7ffffbfffff7fffffbffffffffbg17/bff37fbffffffff7g11/bg164/7ff7ffff7fff",
  "ffffff7f7fffffff7f7f7f7g15/7g12/7g26/7f777fffff7f7f777ffff7g26/3f7bfffffbffff77fffffff",
  "f3f73g10/77g16/7bffbffbff3ff3g35/7ff7f77g17/bfffffbg32/bffbffbg26/bffbg14/bffffffffbg2",
  "0/bffbg29/7f7fffff7f7f7fffffff7g11/7fffffffff7fff7g13/7f7f7fffffff7fffff7f7f7fffffff7f",
  "7g39/7fff7fffffffff3fffffffff7fffffffbbg10/bbffffffff7ff7ffffbbg10/bbg14/7f33ffffffff7",
  "g11/7f7g12/7fffff7ffffffff7f7fffffffff7g11/77g19/7ffffffff77g31/7g14/7g23/77fffff7f7g1",
  "77/7ffffffbg11/7ffffbbf7fff7g34/bff7ffffffff77g17/7g23/3g13/7g15/7f7g39/7f7g15/7f7g29/",
  "7fff7f7g45/bg11/bfffffbg558/bfffffffffbfffffbg13/bg14/bbfbg10/7fffffffffbb7g47/bbff7ff",
  "f7f3fff7f7ffbffffb37fffffffbfbbffffff7g27/bbffbffbffffb37fffffff3g21/7f3fb77g19/"]

/-- Packed bitset 35 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask35 : Nat := sunMask% [
  "g15/7g22/7g46/77g10/7g12/7g29/7g442/3ffff7g24/bg40/7fffff73g41/7g331/bffffffffbffbffbg",
  "257/7f77g10/77g18/7f7f7f7g31/7f377fffffff7f7g17/77fffff77ffff7g370/7fffffffff7fffff7g3",
  "5/7f7g15/7f7g15/bffbg12/7fffffffbffbffbg11/bg15/7ffffbg11/bg26/bff37g10/7g184/7fffffff",
  "ff7f7fffffff7g21/7g49/7ffff77ffff7g26/3f7g11/77ffffffff3f77g10/7g17/7fffbfffff3g38/7ff",
  "7f77g62/bg53/bg55/7fffff7g11/7g59/7g11/7g316/7g186/bg16/bbf7fff7g37/7ffffffff77g17/7g3",
  "7/7g57/7g17/7f7g33/7f7g57/bfffffbg568/bg48/7fffffffffbb7g51/7fff7f7fff7g10/37fffffffff",
  "bbffffff7g27/bbffbfffffffb3ffffffff3g21/7g25/"]

/-- Packed bitset 36 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask36 : Nat := sunMask% [
  "g14/77fff7g18/7g42/7fff777g10/7g10/77g29/7g449/7g22/bg18/bg11/3fffffffff7ffffffbbg23/7",
  "g340/7fbfffffbffffffff3bf3ff3fffff77g28/3ff3fffffbg212/7f777g29/7f7f7g35/377fffffff7g3",
  "2/7g174/7ffff7g17/bg17/bg17/bfffff7g68/7g11/7g59/7g59/7f7g15/bffbg20/bffbffbg27/7ffffb",
  "g53/7g176/7ff7g24/7g21/7g12/7g26/7f777g16/7g26/3f7bfffffbg14/3ff3g10/7g17/7fffbffbff3f",
  "f3g131/bg17/bffffffffbg117/7g17/7g53/7g164/7g29/7g31/7g232/bg17/bf7fff7g34/bff7fffffff",
  "ff7g55/7g57/7g17/7g783/7fff7f7fff7f7g17/bfbfffffff7g49/3g47/"]

/-- Packed bitset 37 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask37 : Nat := sunMask% [
  "g15/7fff7g18/7g42/7fff777g10/7g10/77g16/7f7g460/7g11/7fffffffff7g31/7fffffffff7fffffff",
  "7g23/7g342/bfffff3ffffffff3ff3ff7fffff7g29/3ff3g14/bg41/bffbg158/7g33/7fffff7g35/7ffff",
  "fff7g212/7g17/bg29/bg11/7g130/7ffffbg11/bg11/bbg11/7g29/3g15/bffbfffff3ffffff7fffffffb",
  "ffbg29/b7ffffbg41/77g10/7g179/7g24/7f7fff7g28/7g36/7g10/7g26/3f7bfffffbffff77ffffffff3",
  "ff3g10/7g17/7fffbfffff3ff3g35/7g95/bffbg23/bg20/bg32/7f7fffff7g11/7g21/7g19/7f7fffffff",
  "7fffffff7fffffffff7f7g43/7g164/7g19/7fffffffff7g31/7g232/bg11/7ffffbbf7fff7g34/bff7fff",
  "ffffff7g41/bg71/7g17/7g31/7g751/7fffff7fffff7ffbffffb37fffffffbfbfffffff7g39/bbfffffff",
  "f3g21/7g25/"]

/-- Packed bitset 38 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask38 : Nat := sunMask% [
  "g38/7g42/7fff77g22/77g18/7g453/bg28/7bg35/bg11/3g23/7g17/3g16/bfffffffbg63/bg242/3ffff",
  "ffff3ff3ffffffff7fffffbg23/bff3g14/bg41/bffbg173/77g17/7f7f7f7g33/377fffffff7f7g30/7g3",
  "10/bg59/3g41/7g29/3g15/bffbg12/7fffffffbffbg14/bg15/7ffffbg20/bg17/bff77g10/7g11/bg172",
  "/7g19/7g21/7g12/7g36/7g10/7g29/bg11/7g11/3g29/bfffffbfffff3g59/bg44/bg26/bg26/bg20/bg3",
  "2/7f7g17/7g21/7g19/7g17/7fffffffff7f7g39/7g198/7g264/bg16/bbf7fff7g37/7fffffffff7g41/3",
  "g29/7f7g39/7f7g15/7f7g777/bfff7g19/b37fffffffffbbffffff7g39/bb7fffffff3g21/7g25/"]

/-- Packed bitset 39 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask39 : Nat := sunMask% [
  "ffbfffffbg16/7ffffffbffff73f7fffbffff77g11/3fffff3f7g14/77g10/7g11/73f7fffff7g11/7ffff",
  "fffff7f7f9f9ddffbffdg14/dfdffbffbdfbbbfffbbbbg10/9fdfff9fdf9d9ffffbd9ffdfdfffd9dbfffff",
  "fffd9g22/bbffff99fddfffffffd9b9dg289/dffdffd3ff5fdffddg10/95f5ff95fd1fbffffffff77fffff",
  "ffbffffffff5ffbffd9ffdf7fffff71g10/51g10/71f95fdff9ffffff7g19/9f9fff9b9fffffdbffffffff",
  "fdffff9f9bffbbfbg14/dfbbg14/99bbffffbbffbffbg21/99fffffffffbbbg17/9bffffffff1fff5g17/5",
  "f1fff5f9fff7fbg15/dfffff5g49/dfffff7fffff1fff5fffffffdfffdf9fdfdf9fdfdf9ff9dffffffffdf",
  "9df9fffdfbffbffbffbffffffffbfffffffdfdfdddg11/dfffdddfdfffffff9fdfdg19/bfffffddg10/bff",
  "bg152/5f5fffdffdfffffffffdfd7fffffffdfbfffffff7fff7f7fffffffff1f5fffffffdddddfffffff59",
  "1f7fffffff5d5fdffffffff99ddfdfdfff7bff7f59fd5fffffff793ddg289/bg13/dg15/1fbfffffffff3f",
  "bfffffffffdfdfffff7fff9f1fffff5fff1f9fff1f9g21/7f1fffbfffff7f7fff9g11/1f1fff9fffdf9fff",
  "ff9ffbg12/5ffff9df9ffb7g13/bfffffffff5f9fff7ffff95fdffbff9ffbdfffffffbg17/9ffb7fbfffff",
  "bffd7fffffffdff9g146/dfddg26/5fdd7fdf5f7fffff7fffffffffddffff5fffff7fffdfddff5fdfffdfd",
  "fffffffffdfdg15/dffd7fff7f7f7ffd7fffffffdfddg14/bffbg14/bfbbffff7bg10/7g11/bfffbf3bffb",
  "fbbff3fbbff3f3bg20/7ffbg10/7fffbg14/bffdffdff9ffffffff9dg13/9ffdffffffffbg21/df9ffbffd",
  "fffdfdffbffbffbffffffffbg14/bdf9ff9ffbffffffffddg13/bfffff333fff9fdg15/1f9bfffbg10/7f7",
  "fffbfbbffffffff555fff9ffbff1f9bff133bffffffff1f1g10/11bg14/19g10/1f5bg146/dfdfdf5fdfdf",
  "dg12/5ffdf7ffffff5dfffffffff77g12/dfffffffffdfffdf5fdg15/7fdfdfffffff75ffdfdfdfff7ffff",
  "f55ffdg172/bfffffffffdf9dfff99dff7fb7ff3bb7ff77f7fffd9ffff3f5ffffffff999dffffffffd5f5f",
  "fffffff37g17/5f7g10/ddfffffffff19g148/9ddfff5fdg22/dffffbfffffbg11/ddffffffdfffffffff5",
  "fdfffbffffd9g13/dffffffff91fdfff5dfffbfffffbg12/1ddg151/7fff7g19/7fff7ff7ff7ffffffff7f",
  "f7g13/77ff7ffbff7f7ffffff3g22/7fff7fffffff7fffff73ff7fffffff73g160/dfdg12/dff9fd9ffd9d",
  "bfff3fbg10/d9ffff7g21/d55fffffffff915g21/bbg24/9dff7fff7fffffdg11/7fbf995fff9b7ffffb7f",
  "7fffffbf9bdfff9g11/bbffbf9bffbf9b5fffffff7fffdg15/df7f3fbf7f7fff7fffffffbfffff"]

/-- Packed bitset 40 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask40 : Nat := sunMask% [
  "g49/7g47/7g20/7g23/7ffffffffbffdg19/bffffffbbg23/dfdfdd9ffffff9ffdfdfffdddfffffffffdbg",
  "22/bbg17/dfddg295/dg21/7f5fff5g13/7g17/5fffffffffdg35/5g11/7g169/9fffdg17/5f1fff5fffff",
  "7g23/5g61/3fffdfffffffdfffdg295/5g18/dff7g17/7fffff7g11/5g19/ddg10/5dffdg19/7bff7f5g11",
  "/7dffdg445/bffbg12/7g10/bg14/bfffffffff7fdfff7ffff97fffffffdg11/bg20/b7fbfffffbg11/dff",
  "dg176/7fff7fff7f7fffff7fffffffffddffff5fffff7fffffddffdfdfffdfdfffffffffdfdg18/d7fff7f",
  "7f7ffdg164/dg23/9g11/bg21/dfdfffffffffdg35/dfffffffbffffffffddg20/77g28/bg60/5g11/5g16",
  "/9g166/5fffdg26/5g38/dg19/7fffdg11/dfffffff7fffff75ffdg190/dfff7ff7ff7ff7ff7ff7fffddff",
  "ffff7fffffffffddg53/dg166/7g24/dffffbfffffbg11/ddffffffdfffffffff5fdfffbfffffdg23/1fdf",
  "ff5dg23/dg156/7g26/7g11/7ff7g13/7fff7fffff7g31/7fff7g13/73g10/77g178/dffdfff9fbfffffbg",
  "10/d9ffff7g21/dddfffffffff9d5g21/bbg50/7fbfff7fffff7fffff7fffffffbg23/bg39/7f3fff7f7g1",
  "7/"]

/-- Packed bitset 41 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask41 : Nat := sunMask% [
  "g85/77g10/7g12/7fffffff7g21/7f7g463/7g17/7g29/7fffff7g209/dfff5g17/5f7fff7fdg21/dg55/d",
  "g15/dg11/dfffffffdfdfdfbffbg11/bdfbfffffbffbffbg11/bg30/ddg33/bg213/7fffff7g31/7fff7ff",
  "fffff7g27/7g337/5g11/7g11/dfdfffffffffdf9fffffdfff5fffff7g35/7f7g15/7f5fffdfffdfffffff",
  "bffbg12/5ffffddf9ffbg14/bg11/dfff7ffffbdfdffffffffbdfffffffbg17/bffb7fbffffffffdg158/d",
  "fddg26/7fff7fff5fffffff7fffffffffddg10/7ffffffdff5fffffffdfffffffffdfdg15/dffd7fffff7f",
  "fffdg26/bg17/bfffffff7g29/7fffffffff3fffff7f7g35/7g21/dffdff9g23/bg11/bg23/dfffffffffd",
  "g37/dffdffbffffffffddg20/b7g28/bg47/37g11/5g28/9g12/5g153/7g30/dg58/7g17/dfffff7ffffff",
  "5g192/bg10/bbf7fff7fffffdg31/7g27/5g23/5g149/dddfff7g24/dffffbfffffbg11/ddg16/dfdg33/3",
  "fffff5dg22/7fdg463/9fdfffd9dffffbg12/dg28/d5fffffffff995g73/7fbfff7g11/7g11/dg19/bffff",
  "fffff5fffffff7g21/7g25/"]

/-- Packed bitset 42 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask42 : Nat := sunMask% [
  "g38/7g29/7g16/77g10/7g11/77g29/7fffbffffffbg22/bffffffbbg17/bg11/bffffbfbfffffffffbfbf",
  "ffffffffbg22/bffffffbg11/bfbg297/bg22/7ffffffbg10/77g23/bg10/73g10/73g11/7g34/bfbfffbb",
  "bg21/bg25/bg15/bbg46/bbg482/7g17/7fffff7g31/7fbf7fffffff7g27/7g15/bg359/3g41/7g11/7g17",
  "/3fffffffffbfffffbffbg12/7g10/bg14/bg15/7ffffbg11/bffffffffbg17/bfffffbg20/bg176/7fff7",
  "g11/7g21/7g49/7g40/bg23/bg29/bfffffbfffffbg59/bffffffffbg23/bg11/bg26/bg11/bfffffbffff",
  "ffffbg20/bffbg29/737g28/bg10/7g17/777g16/bg10/7f7g28/bg10/7g155/7g23/7g17/77g46/7g23/7",
  "ffffff7g203/bbf7fff7g37/7ffffffff37g17/7g23/3g149/bfffff7g29/bfffffbg71/7g23/3g465/bff",
  "ffffbfffffbg13/bg38/bbg22/bbg24/bfff7g21/7fbfff7fffbbffffff7g31/bfffffffbb7fffffff7g21",
  "/7f3fbf7g19/"]

/-- Packed bitset 43 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask43 : Nat := sunMask% [
  "ffbg22/7g11/73f7fffbg23/3g16/77g10/7g11/73fffffff7g21/7f7f9f9ffffbffdg14/dfdffbfffdffb",
  "bg17/9fdfffffffbfbffffbf9ffdfdfffdddfffffffffdbg22/bbg17/9f9dg289/dffdg23/9ff5ffdfffff",
  "bffffffff7ffffffffbffffffff7ffbg14/7g11/7g14/9g32/9f9fff9bffffffdg10/dffff9g23/dg17/99",
  "ffffffbg28/99fffffffffbbg479/dff7fffffffffbfffffff7g37/5ddf7fffffff5ddg10/b9g10/bff7g1",
  "4/9bg435/9fffffbfffffbffbg12/7ffffdfffffbg14/bg11/bfff7ffff9ffffffffdg11/bg23/bg17/dff",
  "9g146/dfddg26/5ffd7g11/7fffffffffddg10/7fffdffdffffdfffdfdfffffffffdfdg18/d7fff7ffffff",
  "dffffffffdffdg146/dffdffdffffffffdg14/9g11/bg23/bfffffdfffdfdg17/bg20/dffbffffffffdg20",
  "/737fffffdg15/5ffffffbg10/7ffffffffbg14/dffbfffffbffdg11/5f5g10/bg17/bg10/5ffbg150/df7",
  "g23/7ffffff5g34/dfffdfffdg15/7fdg10/5ffffffdg10/5g175/bfffffffffdf9dffffffff7ff7ffbff7",
  "ff7ffffffd9g16/b9dfffffffff7f7g27/5g12/dg10/39g148/9ddfff5fdg22/dffffbfffffbg11/dg19/d",
  "ffffffffdg23/b1fffff5dg22/3g465/9ffdfff9fffff3g12/d9g26/d5dfffffffff95dg21/bbg24/bg25/",
  "7fbfffffffbb7fffff7f7fffffbfbbg20/bfbbffffff7g29/7f3fbf7g13/bfffff"]

/-- Packed bitset 44 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask44 : Nat := sunMask% [
  "3f33fff333ffbbfbfffffffff7f3fff373ff3333ff3b33ff337bffbbbfffffffff3337ffffffff3333ff73",
  "3ffffbbfff3333fff33fff3333ff7ff7ff333bff3373ff3333ffbbbbff9f99ddf999ddb9f9fdfffffffd99",
  "df99f9dd999bddffffff9999dd9999ddffffff999ddff9f9ddfdddddd999dfdddffd9999fdf999fdffffff",
  "dffddd99d9dd9999dd9bbbff9d99dd1131f1ff55d5b9dff9fffffff591df1153d11f51d93333f3113bd915",
  "1fd1ffffff1151dfffffff1111d15511dfd99ff911f1f9fdd5d51113f9ffffff1111d11191df113bdf1111",
  "d11119f1f333f3b9d9f9fffffff511f511d1f55555fd3f33f33919f1f111f1ffffff9111ff99fff91115f1",
  "5111ffdb9ff91115f1f11ff11151f15ff5f59111f11315f1ffffff1119f1591159f931d1fffdfdfffffff5",
  "5151115f595111db33f3fb55dd55311151ffffff5f555f99ffd91f1d517111ffd9fff9111151f111551115",
  "f1ffffff11b1511111d13131df111151111f71f19fffb9dff9fffffff71f71115f7175dffdfffffff11f79",
  "333f73ffffff5f7ffd99fff9333f7771ff7fd99ff9151f79f11f71111ff15f5f75911f71111ff3513g162/",
  "3f3bff9f9fffffffff1f13ff3ff1ff1f93ff3f31ff9ff3ff1f3ffffff1ff1f9ffffff1ff1f15ff5ffdffff",
  "91ff1f9fff1f39ff9f9ffffff1ff1f15ffff11ff3ff1ff1f1g144/3ff3f3ffffffbff9fdfffffffff1551f",
  "51519f99f97f77773f3b735f1ff1ffffff1f115fdffdddfff1515f155fffffff1f1153ff55d51f11f1ffff",
  "ff9f13513f33f71f39dfff9151513155f11fdfb9d9fdg12/1151555f55ddg12/311155g12/9df9dd119157",
  "d9b9ffd99ffd153155f113559113fddfdddd7555551111d51f31df1f1375g144/913f51f1ffdfb9dff9g12",
  "/915f51911fdfb33ff3999fd9d55f55ffffff911ffdd9ffd9911f5fd1ffdfd99ffb91ff51f11f5f9f1ffff",
  "f7ff7951f519f1fd1f9bfdf911f5911f151f1f1d1b9fbf9fffffff5f55519f15199f9ddffffff11f95131f",
  "f51ffffff11f15f99f9f9ffffff51f35ffdfffd33f373f1f151ffffff5ff55591f1d111f1d111f1df51f1f",
  "1g144/1f9171ff99f9g14/11f11ff173ffffffbf33731f3b713f1171ffffff1f11799ff9f9ff11715f117f",
  "df9ff99f99f9ffffff1f11f15f55751f91f11f11f11f31ff1f11711f91f9ffffffbff9f9ffffffff91f99f",
  "d1f11f91f93fb3f33f9ff11f91f1ffffff1ff1f99ff9f91f93f15f91ffdfbff9bfb3f3ff91f11f91f1ffd5",
  "f55fd1f55fd1ff1fbfff1f91f11f1151ff11d1bfd9g14/1f53511f1fd93f33f31ff951g14/11599ffbd95f",
  "115fffffffffdffd9f99d9fff1511f11f15f55553f33731f11d15f75dfffff515557f5f557f5ffdffdffff",
  "ffff57ff5577f5fddffdffffff5f5ffd5557f5ffffff5557fdddfffd55d7f55577fffddffd5f57fff557f5",
  "55f7f55f57f5d557f55d57f55577ff5ff7f5g144/1515dff511d5g13/511d515f1dff5f1ddffffff1519d5",
  "3f3ff7ffffff1513dd9ff9dd1511f75591dfdd9ffd1551d5f511d515f1f55f55df1519d51511f53d31df17",
  "1fd511937ff191d3b9d9fbfffffff5915333f373f3b3fbfbbbffffffff119153ffffff91915bd9f9dbf999",
  "dbd3915ffbbffb55d557f191f319d1f7dfdddf91915b119fd31fb1df11f3d3g12/b9d9fdfffffff5115119",
  "51511115db3b3f73f11951111151ffffff11115999f9d911115151155fffffff115151f511511111f17f77",
  "7799b9d91511df1535df151151733373f333f3bbfbfffffffff73f73bffbfb3333fb333373333b7g13/333",
  "37bbbfbfb33337773337ffbfffb333373f3b373bbbbfbfff7773333733733f3bbbbff333373111559f115d",
  "g14/71573195df11115d9bbfffb111d51f11551ffffff111559dffddd11555151f5ffdf9ff9111551fb9dd",
  "9f99df95f555511155f1115d11135df111751g144/1f1151fff3f3bff9f9ffffffff11d17f555dg14/1951",
  "1f115fffffff5f5f5d9ff9d93f7f735f1f5fdf9ff99f1151ff11f11f11f1ffffff1f11535f51d11f31df1f",
  "31d1f1f1d1ffffffb9f9f9fffffff7337733737f3111d9333373315b55351159ffffff395159b9f9d93115",
  "f171315ffd9ff9311155f311513191f9ffffff3111513951f131f1dff1155f55d755f1f1f1fddffdffffff",
  "ffd15111d15111d5d933f3f399ddf911d157ffffff11d159f9fff9d5d55551d35fd9dff911d155ffffff33",
  "f3f35fd5d5bbfbfbffffff11fddf19f5517f1351f1f3d1b9fbf9fffffff733733f5351311bd9f77777311b",
  "d13f13d3ffffff311359ffffffb99bfd71135ff99ffb35f371f1135531f3f17f577533b373ffffff3133ff",
  "bd9ff9"]

/-- Packed bitset 45 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask45 : Nat := sunMask% [
  "3f33fff333ffbbfbfffffffff7f3fff373ff3333ff3333ff333bffbbbfffffffff3333ffffffff3333ff73",
  "3ffffbbfff3333fff33fff3333ff7ff7ff3333ff3333ff3333ffbbbbff9f99ddf999ddb9f9fdfffffffd99",
  "df99f9dd999bddffffff9999dd9999ddffffff9999dff9f9ddfdddddd999dfdddffd9999fdf999fdffffff",
  "dffddd9999dd9999dd99bbff9999dd1111f1ff55d5b9dff9fffffff511df1153d11f11d93333f3111bd111",
  "1fd1ffffff1111dfffffff1111d15111dfd99ff911f1f1f555d51113f1ffffff1111d11111df1133df1111",
  "d11111f1f333f3b9d9f9fffffff511f11151f15555fd3f33f31119f1f111f1ffffff1111ff99fff91111f1",
  "5111ffd99ff91111f1f11ff11111f15ff5f51111f11111f1ffffff1111f1111151f111d1ffddfdfffffff5",
  "1151115f511111db33f3f3555d55111151ffffff5f555f99ffd91f11515111ffd9fff9111151f111511111",
  "f1ffffff1131511111d11131df111151111f71f11fffb9dff9fffffff51f71115f71555ffdfffffff11f71",
  "333f73ffffff5f5ffd99fff9333f7351ff7fd99ff9111f71f11f71111ff15f5f75111f71111ff3113g162/",
  "3f3bff9f9fffffffff1f13ff3ff1ff1f93ff3f31ff9ff1ff1f3ffffff1ff1f9ffffff1ff1f15ff1ffdffff",
  "91ff1f1fff1f39ff9f9ffffff1ff1f11ffff11ff3ff1ff1f1g144/3ff3f3ffffffbfd9f9fffffffff1511f",
  "51519f99f97f77773f3b731f1ff1ffffff1f115fdffdddfff1515f115fffffff1f1153ff55551f11f1ffff",
  "ff1f13513f33f31f31dfff1151111155f11fdfb9d9fdg12/1151555f55ddg12/111155g12/99f9dd111157",
  "d9b9ffd99ffd113155f113551113f5dfdddd5555551111d51f31df1f1375g144/911f51f1ffdfb9dff9g12",
  "/915f51911fdfb33f73999fd9d55f55ffffff911ff999ffd9911f5fd1ff5fd99ffb91ff51f11f5f9f1ffff",
  "f7ff7911f519f1fd1f9bfdf911f5111f151f1f1d1b9fbf9fffffff5f55511f15199f9d9ffffff11f95111f",
  "f51ffffff11f15f99f9f9ffffff51f35ffdfffd33f373f1f151ffffff5ff55511f15111f1d111f1df11f1f",
  "1g144/1f1171ff99f9g14/11f11f5173ffffff3f33731f1b711f1171ffffff1f11799ff9f9ff11715f117f",
  "df9ff99f99f9ffffff1f11f15f55751f11f11f11f11f31ff1f11711f91f1ffffffbfd9f9ffffffff91f11f",
  "d1f11f91f93fb3f31f9ff11f91f1ffffff1ff1f99ff9f91f93f15f91ffdfbff93fb3f3ff91f11f91f1ffd5",
  "f51f91f11f91ff1fbfff1f91f11f1151ff11d1bfd9g14/1f53511f1fd93f33f31ff951g14/11599ffbd91f",
  "115fffffffffdffd9f99d9fff1511f11f15f55553f33731f11d15f75dfffff515557f5f557f5fddffdffff",
  "ffff57ff5557f5dddffdffffff5f5ff55557f5ffffff5557fdddfffd5557f55577fffddffd5f57fff557f5",
  "55f7f55f57f55557f55557f55577ff5ff7f5g144/1511dff511d5g13/511d515f1dff5f1ddffffff1519d5",
  "3f3ff7ffffff1513dd9ff9dd1511f75511dfdd9ffd1511d5f511d515f1f55f55df1511d51511f51531df15",
  "1fd511937ff191d3b9d9fbfffffff5915333f373f3b3fbfbbbffffffff119153ffffff11915b99f9dbf999",
  "db51915ffbbffb55d557f191f31191f3dfdddf119153119fd31fb1df11f353g12/b9d9f9fffffff5115111",
  "51511111db333f73f11951111151ffffff11115999f9d911115151115fffffff111151f111511111f17f77",
  "7799b9d91111df1131df111151333373f333f3bbfbfffffffff73f73bffbfb3333fb333373333b7g13/333",
  "37bbbfbfb33337373337ffbbffb333373f33373bbbbfb7ff7773333733333f3bbbbff333373111551f115d",
  "g14/515731155f11115d9bbfffb111d51f11551ffffff111559dffddd11155151f5ffdf9ff9111551f99dd",
  "9f99df95f555511155f1115d11135df111751g144/1f1151fff3f3bfd9f9ffffffff11515f5555g14/1951",
  "1f115fffffff5f5f5d9ff9d93f3f735f1f5fdf9ff91f1151ff11f11f11f1ffffff1f11531f11d11f31df1f",
  "3151f1f151ffffffb9d9f9fffffff7337333737f3111d9333373311b51311151ffffff311159b9f9d93111",
  "f171315ff99ff9311151f111513111f1ffffff3111513111f131f1dff1115f55d755f1f1f1fddffdffffff",
  "ffd15111d15111d1d933f3f399d9f911d153ffffff11d159f9fff955d55551d35fd9dff911d151ffffff33",
  "f3f35fd555bbfbfbffffff11f1df11f1513f1351f1f3d1b9fbf9fffffff733733f53513113d9f77777311b",
  "513f1353ffffff311359ffffffb99bf971135ff99ffb31f371f1135131f3f17f5775333373ffffff3133ff",
  "b99ff9"]

/-- Packed bitset 46 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask46 : Nat := sunMask% [
  "bfbfffffbg16/7fffff7fffff73fff3fbfff777g15/b73fffffffffb73fff777fffffffff373fffffffff7",
  "73fffffffff3f3fffff7g11/bfff9fdbdffbf9dfbffdfffffffffdfdffb9ffdff9bfffffffff9f9ddg13/9",
  "b9dfff9f9dfffddffd9dbffffffff99g22/99fddg13/9df9dg145/bbbbfffbbbffbfdbg11/9ff9dddg10/b",
  "bffbffdg14/9b9dff99ffff999dffd9bfffffffff99g11/bfbffdg12/b9dffffffffddddffdbf9fffbf9ff",
  "fffdg11/9ff51fffff9ffff77ffff55fdg14/5ffdffd9fffffffdff71g10/d3g10/d1fdffffffffdg23/99",
  "9ffffbbfffffdg15/99dffffdg12/bg21/99ffffffbffff9g10/dddfffffffffd99fffffffff9d9ffffddg",
  "447/bg14/dg11/d7fffffffff9fffffffffbfbf7g16/d7fdffddfffffff5f9f5fffffff5fdfffffffff5f9",
  "dffffffff9f9f5fffbg11/9d7g289/d9fffffbffffffdg15/91fffff33ffff3g22/9b9ffff9ffff911g15/",
  "91g12/1fffff7fffd55fffff1fffffffff951fff9ffddffffdffbg15/5f3ffddg31/3ffd7ffffdffffffff",
  "5fff5fffffff3g17/dffdff9ffddfffffdfffffff5ffdg146/9f99g23/9ff1ffd7fffffffbfbb7f3f3f7g1",
  "5/19ff9ffdffff1dffff1b7fffffff9f9g15/dffd7f3fbfffff19ffffffff1f197fffddg11/9g11/dg10/d",
  "fffffbbffffbg18/9fffff9ffff9bffffbbg22/99g10/dfffffd9g10/99ffdfdfffffdfdfffdg15/9fdfff",
  "ffdfffbfffffbfffdg19/9fffdfdfdg15/9fdfffffffffdfdfffdfdfffbfffffffdfdg11/dffffffff77ff",
  "fffdg15/55fffffddfffffffff5f5g15/775fffddffffd5dfffdg11/5f5g10/dffffdf7ffff77ffffdg10/",
  "5g150/dbfdff71fdg17/df37ffdff5g10/35ffdg13/775fffbfffdfb51fff77bfffffffff355fffffffff7",
  "5ffffff5fffbd9fdff51fffffffff371fdg160/bfffffffffdf9dfffffffffbffffbbffffdfddg15/bffff",
  "ff9dffdddfff99fdffffffff9dg10/9f9g10/bfdffd99dfffffffff99dg146/99ddfff1fdg14/7ff7ff9dd",
  "fff33ffffbg31/ddff17dfff5g11/7g11/b9g11/1d5ff33g10/11f5g145/9f9g12/dg11/ddfffdddg15/dd",
  "dg15/dfffffffffbfffffdf9fdfffffff9f9fffffffffdf9dffffffff9f9fffffdddfffffff9fbddg16/dg",
  "33/dffdg15/ddfffdfddfffddfffdffdffffffffdg11/ddg10/dfdffffddg14/dddg11/dg12/9ff93ddfff",
  "9dffff3fbff9dddg21/bg10/dfdfffffffff91dg21/bbg24/bbfffffbffbg15/7f3fff7fffbfffffff7f3g",
  "29/bfbbff7fbf7fffffff7g21/7f3fbf7g13/bfffff"]

/-- Packed bitset 47 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask47 : Nat := sunMask% [
  "ffbg35/3fff7fbg23/3g11/3fff7f7g21/7g13/bg17/bfffdfdfdffbffdg14/dfdfff9ffdffbbfffffffff",
  "dfdddg15/bffffbfdffffddffdddfffffffffdbg23/bg17/dfddg289/dffdfffffdfffffdg11/dff55ffff",
  "fdg10/5ffdg14/7fffffddg10/7g11/d7g11/dfdg32/d99ffffbffffffdg15/d9fffffdg34/d9ffffffbg1",
  "5/dfdg10/99g16/dg532/5fdfffffffff5fdfffffffff7f9g11/bg17/bg435/dfffdg23/5ffffdg32/7fff",
  "7ffffdffffffffdfffdfffffff7g44/dg148/bdg23/9fffffd7fffffffffbf7g21/3ffffffdffff1fffffd",
  "g11/9g18/d7fffbffffffdg10/bdffffdg41/bg24/bfffffbffff9bg29/bg28/bfffdg29/dg21/dg19/dff",
  "fdfdg72/77fffffdg15/57g16/5g17/777fffdfffffd7dfffdg11/5f5g39/7g150/dffdg23/dffffffff5g",
  "10/7fffdg23/dg21/5g10/5ffffff5g10/dg10/777g162/bfffffffffdf9g15/bg31/9fffffffffddg10/b",
  "g24/bffffffdg10/bdg147/99fdfffdfdg20/9ffffffbffffbg32/dffbfffffdg23/b9g16/bg12/bfdg147",
  "/bg95/bg11/bg11/bg17/bg161/dg12/dffd3fdfff9fffff3fffffffdg32/dfdfffffffffd7dg22/bg24/b",
  "g25/7fffffffffbfffffff7f7g31/bbffffff7fffffff7g21/7fffbg21/"]

/-- Packed bitset 48 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask48 : Nat := sunMask% [
  "g25/7g11/77g28/7g11/77ffff77g22/77g36/bg33/bbg29/bg16/bfbfffffffffbg43/bg293/bfffbg19/",
  "bfffffffffbg11/7g23/bg11/3g11/bg11/7g34/bfbfffffbg63/bfffffffbg547/7g17/7g17/7fffffff7",
  "g45/7g326/33ffff3g23/bbffffbfffff77g16/bg12/7g29/3fffbg11/bg15/7g37/7fff7g25/3g237/7g7",
  "1/7g40/bg28/bg24/bg10/bbg59/bg44/bg53/bg372/7g10/77g46/7g11/77g17/7g175/bg11/bg15/bbg4",
  "0/bbg53/bbg749/bfffffffffbfffffbg29/bg22/bbg48/bbffffffffbg15/7fffffffffbfffffff7f7g29",
  "/bfbbffffbfffffffff7g21/7g25/"]

/-- Packed bitset 49 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask49 : Nat := sunMask% [
  "g146/dbdg22/dfffffffffbbg11/dddg14/b9dfffffdffffdfffffdg10/bg197/bffffffdbg11/9g23/dg1",
  "5/bddfffffffffbdg46/bfdg17/dg11/dg11/dg23/dg59/dg40/bfffffdg35/bg29/bg510/dg36/7g22/dd",
  "g11/7g350/bg29/3fffff3g24/9ffffbffffff5g16/bg18/7g31/dg23/5g41/7g17/5g226/9g16/bf7fffb",
  "f7g15/9ffffffdffff9g17/bg18/d7g10/dg168/dg65/dg105/dg29/dg11/dg211/dfffffdg17/dg23/dg1",
  "5/5g234/bg11/bg47/9g10/dg10/bg493/dg11/dg22/dddg15/dg17/dfdg21/ddg17/dg66/dg15/dg11/dg",
  "29/dg180/bg42/7g71/7g25/"]

/-- Packed bitset 50 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask50 : Nat := sunMask% [
  "g38/7g29/7g17/7g41/7g17/dfdg20/dfdfffdffdff9bg11/dddg15/bffffffddfffdffffddg10/bg205/b",
  "g35/dg15/bfffffdg53/bfdg29/dg11/dfff5fffffdg35/dg23/7g11/dfdg39/bffffffdg16/ddffffdg12",
  "/bg22/9ffffffbffffdg41/ddg462/dg59/dg35/dg467/ddg28/ddg40/dg12/dg28/dg197/9fffffd7ffff",
  "fffffbf7g21/bbfffffdffff9g17/bg18/d7fffffffffddg160/dfffffdfffffdg113/dg95/dg211/dg47/",
  "dg63/5g11/5g174/bfffffffffdf9g40/bffffff9fffffffffddg10/bg29/ddg449/dg12/dg11/dffffddd",
  "g15/dddg33/dfdg21/ddg16/ddg172/dg12/9fff7dffffdg12/ddg34/dg10/7g92/7g71/7g25/"]

/-- Packed bitset 51 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask51 : Nat := sunMask% [
  "g38/77ff7g24/7g10/77f7fff77fffffffff7f7ffff7fffff77g16/7f7g17/bffffffffbffbg21/bbbg28/",
  "bg16/bfbffffffffbbfffffbg23/bg10/bfbg154/33fffbg13/bfffffffff7f7fffffbfffffbffffbbg10/",
  "33ffffbffff73fffffb3fffffffff3f3g28/3g12/7fffffbffffb3g17/73ffffffff7bbbg15/bbg11/7fff",
  "bbffff3ffffff333ffffffff3b3ffffff3fff77g16/3f7g14/bfffffffbg45/bfbg15/bg251/3ff3ffffff",
  "ff7fffffbg23/3ff3g14/3g41/bffbg188/7fff7fffff7g17/7g16/77fffffff7g32/7g12/7g16/bg39/bb",
  "bg17/bfffbfbfffbfbg10/bg28/bg13/bg146/bffffff3g28/bb3fffb3g24/3ffffbffffb7fffff3g10/bb",
  "fffff3ffffff7fffff7g21/bf3fffbg11/bffbg12/7fffffffbffbffffffff3fff7fbg11/7ffb7ffffbg12",
  "/7fffffff3ffffffffb7g11/7g10/7g11/bg146/bfbbg23/bg14/bfbf7f3fbf7fbffbg10/bfffbffbg10/b",
  "bffffffffbfbg19/7g10/7ffffffffbfbbg14/bffbg11/7ffffffff3ff3ffbfbfffbfbfffbfbbg11/bffbf",
  "ffff3ff3g59/bg38/bg35/bg23/bg342/77g17/77g11/7ffffffff77g16/777g12/7fff7g10/7f7g10/7g1",
  "7/7f7ffffffff7g161/bffbg10/bbffffffffbb77ffbbbf7ff73f7fbbfbfffffffff77f7g14/3f77ffffff",
  "fff7ffff7fbfff7g17/7f7ffffffffbf3b7fffffffff3g16/73f7g13/bbbg21/7fff7fbfffff37fffff33f",
  "7fffffff3bbffff3g14/7ffffffff7g11/b3g291/bffbg22/bbg26/bfbg21/bfffffffbg18/bg32/bfbbg2",
  "93/bffffffffbg14/37fffffffbfffffffff7fffffffbg26/bfffffbffffffff3g21/7g25/"]

/-- Packed bitset 52 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask52 : Nat := sunMask% [
  "g147/bg33/bbbg28/bg16/bfbfffffffffbfffffbg36/bg318/3g11/bg47/7g17/3g23/7g14/bfffffffbg",
  "63/bg254/3ffffffff7fffffbg23/bffbg14/bg41/bffbg192/7fffff7g17/7g16/77fffffff7g32/7g12/",
  "7g296/3g35/3g24/3ffffbfffff7fffff3g11/bfffff3ffffff7g29/3g15/bffbg12/7g10/bg14/bg11/7f",
  "fb7ffffbg12/7fffffff3ffffffffb7g11/7g10/7g11/bg192/7f7fff7g65/7g10/7g29/bg11/7g11/3fff",
  "fbg11/bbg11/bg11/bg59/bg74/bg23/bg342/7g40/77g46/7g12/7g17/7g186/bg11/7ffffbbf7ff77f7g",
  "32/bff7fffffffff7g41/3g870/bffffffffbg14/37g17/7g34/bfffffbffffffff3g21/7g25/"]

/-- Packed bitset 53 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask53 : Nat := sunMask% [
  "g147/bg33/bbbg28/bg16/bfbfffffffffbfffffbg23/bg12/bg317/7g59/7g23/7g33/bg71/bg251/3ff3",
  "ffffffff7fffffbg23/3ff3g14/bg41/bffbg192/7fffff7g35/7fffffff7g342/7g30/7ffffbg24/3ffff",
  "bg11/3g17/3ffffff7g29/3g15/bffbg12/7fffffffbffbg14/bg14/b7ffffbg20/bffffffffbg12/7g10/",
  "7g204/7f7fff7g65/7g10/7g26/bffbg11/7ffffffff3ff3ffbfbg27/bfffff3ff3g134/bg23/bg342/7g3",
  "1/7fffffffff7g17/7g13/7g232/bg11/7ffffbbf7fff7g16/77g16/3ff7fffffffff7g41/bg28/7g17/bb",
  "g25/7ffffffff7fffffbbg31/7ffffffff7g360/bg29/bg53/bg294/bffffffffbg14/37fffffffbffffff",
  "fff7g34/bfffffbffffffff3g21/7g25/"]

/-- Packed bitset 54 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask54 : Nat := sunMask% [
  "g147/bffffffffbffbg22/bg29/bg16/bfbffffffffbbfffffbg23/bg10/bfbg154/77g29/7g28/77g10/7",
  "g16/7g49/bg23/73g10/bg39/bfffffffbfffffffffbf3ffffffbg23/7g14/bg71/bg263/7g29/7ffbg59/",
  "bg188/7fff7fffff7g35/7fffffff7g102/bg23/bfffffbg202/bffffff7g34/bbg29/bffffbffffff3g10",
  "/bffffff3g34/bg17/bg15/7g19/3fff7fbg11/7ffb7ffffbg20/3ffffffffbg12/7g10/7g160/bg24/bg1",
  "6/bf7f3fbf7fbffbg10/bfffbffbg10/bbg10/bg19/7g10/7ffffffffbfbbg218/bg23/bg343/7g17/77g4",
  "0/7g12/7g16/7g215/bg23/bffffbg29/bg54/bg28/7g17/bbg25/7ffffffff7ffffffbg10/bbffff3g14/",
  "7ffffffff7g307/bg22/bg59/bg53/bbg293/bffffffffbg14/bg18/7g34/bg14/3g21/7g25/"]

/-- Packed bitset 55 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask55 : Nat := sunMask% [
  "g147/bg33/bbg29/bg16/bfbfffffffffbfffffbg23/bg167/bg47/bg11/bg11/bfffffbg41/bg24/7g18/",
  "3g70/7ffffffbg23/7g22/bg619/7g34/77g40/7g69/bg23/bfffffbg209/3g29/b3ffffbg24/bffffbg29",
  "/3g12/7g23/bg31/7g41/7g17/7g17/7g22/7g160/bg24/bg16/bf7fffbf7ffffbg10/bffffffbg22/bg19",
  "/7g10/7g10/bbg586/7g59/7g234/bg11/bg27/bg29/bg19/bg34/bbg520/bg53/bg294/bg23/bg18/7g71",
  "/7g25/"]

/-- Packed bitset 56 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask56 : Nat := sunMask% [
  "g147/bddfffffffbf9g11/dg10/bg12/dddfbfbfffffffffbbddfffffdg20/bfbfffbbg22/bbg11/bfdfff",
  "f7fffffffffbfffbfffffff7b3g10/7fffffbffbffbffbg31/773fffffffffbfbfbfff7fff777g15/3b7ff",
  "fffffffbbffbfffffff37ffbfffffbg29/bff7ffffbg11/37g10/37ffff37g14/bf3fffbg19/b7g18/5fdf",
  "f7ffffffdg10/75fdffffffff7g12/dfdfff7g22/7g17/7ffdfffdfdfff5g17/7g11/dg10/bg41/bg29/bg",
  "218/bg95/bg23/9fffffffffdg198/7bg22/dg11/7g53/dbfffffffbfffffbf9fdg37/bfbg17/dffffffff",
  "fbfbg11/bfdfffffdfffffffffdg11/dfdg158/bff9f3ffdffffff9g20/bffffbfffbffbfddf7g12/bffff",
  "bg27/9f3bfdg21/bff9fffffffbbfdbffffd9g11/9g10/5dg22/7bffff7g10/75g35/7bg10/5dfffffffff",
  "7fdg158/bf79g20/b1g16/bf7bffbf79fff37fffffffffbf79fff9g22/bff9fffffffff5fffffd7dffffff",
  "fff5fdffffffffb9fbg148/dfffffd9g40/d9g22/dg24/9g14/7fddffffffff7ff9g10/dbg71/dg35/dg11",
  "/dg171/5dfff7fdg15/75dg23/dg15/77g17/7dg16/ddg21/7g13/dg158/bfbg10/bbfbg25/bg11/bbffff",
  "ffdfffffffffbg13/bfbg26/bg11/b9g15/bg11/77f7bffffffff7ffff3bg22/3ff7bfffffff33g16/bfff",
  "bf3bffbg10/7ffffffff73g10/bbffbg291/bfffffffbfffdg10/bdf9g21/dd9g16/ddfffddg22/bf9ffff",
  "fffffdg19/dffffffffb9dbg13/bg29/3g53/bfffff7fffff7g181/37bfbfffbfbfbg11/bfbg16/7ffffff",
  "bg25/bfffff3g13/bfbg16/7g25/"]

/-- Packed bitset 57 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask57 : Nat := sunMask% [
  "g147/bdg10/9g11/dg27/bfbfffffffffbbddg26/bfffffbg23/bbg13/dg152/37g41/7g16/37g10/37fff",
  "f37g40/b7g18/5ffff7ffffffdg11/5g52/7g17/7ffffffdfffffdg29/dg10/bg41/bg29/bg547/7g23/dg",
  "11/7g70/bg39/bfbg27/bg209/bg42/bg17/bffffbg29/3g24/bg11/bfffffffdg64/7dg244/1g18/7fffb",
  "f7ffffbg17/9g22/bg12/dfffffd7g10/5g10/bdg156/dg41/dg23/dg65/dg292/5dfff7fdg16/5g24/dg1",
  "5/77g17/7dg16/ddg21/7g13/dg160/bg11/bg27/bg12/bg16/bg42/bg11/bdg437/bg11/dg11/dg23/ddg",
  "17/dfffffdg34/dg28/bddg292/37g10/bg11/bg18/7g32/bfffff3g32/7g25/"]

/-- Packed bitset 58 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask58 : Nat := sunMask% [
  "g147/bdg10/9g11/dg10/bg29/bddg57/bg11/bg30/7g57/777g17/7fff777g15/7f7g21/77g58/77g10/7",
  "fffff7g42/7g18/7g94/7g12/7g17/7g64/bg577/7g23/dg11/7g70/9g39/bfbg17/dfffffffffbfbg29/d",
  "g11/dg165/7ffdg62/bg29/3ffdg32/bffffffffdg23/5g23/7g17/5g47/7g10/7g160/bf7g22/9g16/bf7",
  "fffbf7ffffbg12/7ffff9g22/bg12/5fffffd7g10/5g10/bg157/dg65/dg41/dg316/7ffff7fdg15/75dg2",
  "3/dg15/7g19/dg16/ddg21/7g185/bg28/bg12/bg16/bg42/bg11/bg28/7g17/3bg25/7ffffffffbg17/bf",
  "ffff3g14/7ffffffff73g10/bbg294/bg11/dg10/bdg23/ddg17/dffffddg34/dg28/bbg45/bg53/bg193/",
  "37g10/bg11/bg18/7g32/bfffff3g32/7g25/"]

/-- Packed bitset 59 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask59 : Nat := sunMask% [
  "g147/bdg10/9g11/dg10/bg30/ddg28/bg28/bg18/7g22/b3g22/bg36/bfffffffffbfbfffff7fff777g15",
  "/3b7g10/bg10/77g58/77g10/77ffff7g17/7g24/7g95/7g17/7g12/7g17/7g64/bg29/bg547/7g23/dg11",
  "/7g70/dg39/bfbg27/bfbg11/bg17/dg11/dg168/dg62/bg29/bg44/dg47/7fffff7g10/75g47/7g10/7g1",
  "62/7g21/b9g18/7fffbf7ffff37g11/7ffff9g22/bg12/dffffff7g21/bg151/dfffffdg41/dg23/dg358/",
  "7g23/7g41/7g17/7g226/bbg27/bg12/bffffffdfffffffffbg13/bg28/bg11/bg46/7g23/bff7ffffffff",
  "b3g16/bfffff3g14/7fffffffffbg11/bg294/bg11/dg10/bdg23/ddg17/dg28/bg11/dg28/bg46/7g53/b",
  "fffff7fffff7g181/37g10/bg11/bg18/7g32/bfffff3g13/bg18/7g25/"]

/-- Packed bitset 60 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask60 : Nat := sunMask% [
  "g148/ddfffffffbf9g11/dg27/bfbfffffffffbfddfffffdg20/bg29/bg14/dg14/bfffbffffffffb3g22/",
  "bffbg43/bfffbfff7fff777g15/7b7g10/bg11/7ffffffffbg32/7g16/37g10/37ffff7g15/bf3fffbg19/",
  "bg24/7g71/7g17/7g12/7g82/bg29/bg547/7bg22/dg11/7g54/bg55/bfbg235/bg11/bg55/bg57/bg11/b",
  "ffffddg11/dg11/dg39/7dg48/dfffffffff7fdg183/1g18/7fffbf79fff37g11/79fff9g22/bg12/dffff",
  "fd7g12/dffffffffbffbg148/dfffffdg41/dbg22/dg39/7g11/7g13/dbg315/7g41/7g17/7g213/bg12/b",
  "bg27/bg12/bg59/bg11/bdg449/dg11/df9g21/dd9g16/ddfffddg24/bfffffffffdg29/ddg293/7ffffff",
  "ffbfbg13/bg16/7ffffffbg25/bfffff7g15/bg16/7g25/"]

/-- Packed bitset 61 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask61 : Nat := sunMask% [
  "g146/9fddfbfbfff9g11/df9fffffffff9dfdfffffffffddddg14/bddffdfddfffdfdffddfdffdfffffbbg",
  "29/bdfdg14/7ffbff7ffffbfffbfffffff7fbg10/7ffffffffbffbffbg31/77ffffbfffffbfffbfffffff3",
  "7bfbg13/7bbg17/df9fbfbfbfff9f9fffffff5f9fdg17/bfffdf9g13/3fdfffdfffff1fffff5fffffbffff",
  "f3fff9g15/dfdfffffffbfdf9g14/ddfdff7ffffffdfffffffff5fdfdfffffffddffff7fffffffdfdg19/d",
  "ffffff7ffffddffffdfffff7fffdfffffffdfdfdg13/7g23/9bffffbfffbg11/bfffffffdg12/bg22/9fff",
  "ffbbffffdfffffddg23/dg10/b9ffbg459/9g37/bg21/dg35/9g39/bg71/bg29/bg183/bfbfffffffffbg1",
  "9/bfffffbffffffbg16/bbffffbg17/bfffffbg30/bffbg16/ddffffddfffffdg11/dg10/dg29/dg17/dg3",
  "0/dg195/9g16/bf7bffbf7bg14/bbf9fffdffffdf7fffffffffdfffffbffbffffffff99f9ffdd7dfffffff",
  "fddfdg158/1f5fff1fd9ffdg23/5fdfff7fffffff59g17/bffffdg15/dfffffbfd9g26/5ffdg20/dffdg26",
  "/dg32/dffffffffdg11/dg20/dffdffdg170/bddfffffddg15/9fdg10/dfffffffff9fddg15/bddfffdg10",
  "/dfdg11/ddfffffffffdfdg14/dffdg14/df7ff1fbdfffdbfffffffff5fbfffffffff3fffffbbg22/3bbff",
  "fbfbfff99fdff7ff7ffbg17/9dbffffdg10/39g28/bfbfffffffffdf9g40/bffffbfbffff9ffffddg10/bg",
  "30/9g161/ddddffdfdg26/ddfdfffffffffddddg21/ddffddffffdffffffdg18/dfdg176/ddfdfffffbfff",
  "dfdfffffffffdf9g20/ddddg16/ddffffdfffffffffdfdfffdffffffff9ffffffffd9f9g14/ddg306/7fff",
  "fffffbfbfbfffffffffbfbfffffff7ffffffff7ffffffbg13/3ff7bfffffffbfffff7fffffbfffff7ff7g1",
  "7/7g25/"]

/-- Packed bitset 62 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask62 : Nat := sunMask% [
  "g146/dfdffffffffbg26/dfffffffffdddg16/ddffffddfffdfffffdg10/bg31/dg173/9g11/bg23/dg15/",
  "3fdg15/7g11/7g29/bfdg57/7g53/7g53/bfffffbg36/bg29/bg47/dg462/dg59/dg35/dg468/dg35/dg29",
  "/dg17/dg226/bg16/bf7fffbf7g15/bbfffffdffffdg17/bg18/d7fffffffffddg160/1fffffdfffffdg11",
  "3/dg95/dg35/dg175/dg35/dfffffffffdfdg17/dg57/dg17/df7ff7fbdfffdbfffffffff7g11/7g29/7bb",
  "g10/9ffff7ff7g27/dg10/79g28/bfbg11/bg40/bg11/bfffffdg10/bg30/9g161/dfffffdfdg65/dg213/",
  "ddg46/dddg17/dg15/dfdg39/ddg306/7g41/7g71/7g25/"]

/-- Packed bitset 63 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask63 : Nat := sunMask% [
  "g148/dffffffffbg13/dg40/bddffffddg20/bg30/bg166/bfffffffbg11/9g23/dg15/3fdfffffffff3ff",
  "fff7g31/dfffffffffbfdg17/dg11/dg11/dg15/7fffffffdg59/dg15/7g23/bbffffbg36/bg22/bfffffb",
  "bg646/bg287/bg42/bg17/bffffbg54/bg19/dg65/dg244/9g18/7fffbf7g15/bffffffdg22/bg12/dffff",
  "fd7g10/dg160/7g125/7g313/dg41/dg17/dg230/bfbg11/bg40/bffffbfbg21/bg30/bg462/dg11/dg23/",
  "ddg17/dfffffdg34/dg17/dg306/7g10/bg11/bg18/7g71/7g25/"]

/-- Packed bitset 64 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask64 : Nat := sunMask% [
  "g149/dfffffffbg13/dg41/dfffffdg21/bg33/dg14/7ffbff7ffffffffbfffffffffbg22/bffbg43/bfff",
  "bfffffff77g16/7bbg25/bfff9fbfffffffff9g41/dg31/bg15/dg11/dfbg17/dff7g20/dg13/7g36/7g46",
  "/7g23/bfffffbg36/bg22/bffffffbg548/bg97/bg285/bg11/bg50/bffffbg54/bffbg16/ddffffddffff",
  "fdg11/dg10/dg29/dg48/dg195/9g18/7fffbf7bg14/bbfffffdg22/bg12/dfffffd7g12/dg158/7ffffff",
  "ffbg41/bg101/dg59/dg47/dg170/bfffffffdg16/9g12/dfffffffffbfdg17/dffffdg72/7ff7ffdffffb",
  "g21/7g29/7fffffffbffffbffff7ff7g38/7bg28/bfbg11/bg40/bffffbfbg21/bg30/bg452/dfffffbfff",
  "ffdfffffffffdf9g21/dddg16/ddffffdg24/bg27/dg306/7ffffffffbfbg13/bfffffff7ffffffff7ffff",
  "ffbg31/7g32/7g25/"]

/-- Packed bitset 65 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask65 : Nat := sunMask% [
  "g146/bfddfbfffffbg13/9g12/dg10/dddg15/dfffffddfffffdfffffdfffffffffbg30/dfdg14/7ffbff7",
  "ffffffffbfffffffffbg22/bffbg37/bfffffbfffbfffffff37bg15/7bbg19/bfffffbfff9fbfffffffff9",
  "g41/dg31/bg15/dg11/dg19/dg19/7fffdg13/7g69/dg13/7g23/bfffffbg36/bg22/bffffffbg46/bg501",
  "/bg57/bg468/ddffffdg18/dg10/dg29/dg48/dg195/9g18/7fffbf7bg14/bbg28/bffbg15/d7g12/dg158",
  "/3g212/dg47/dg208/dg11/dg17/dg77/7ff7fbdffffbfffffffff7g11/7g29/7bbg10/bffff7ff7g22/bg",
  "15/7bg42/9g40/bg11/bg16/bg30/bg164/dffffdg29/dg35/dg36/dg179/dfffffbg17/9g21/dddg16/dd",
  "g29/bg27/dg306/7g10/bfbg11/bfffffff7ffffffff7ffffffbg17/bg13/7g32/7g25/"]

/-- Packed bitset 66 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask66 : Nat := sunMask% [
  "f31d1fff5f86f308f6f71f17f3fa06f31886f76c46fffffff318f7fffffff32c0ef3385fffffffff898ef7",
  "4c46fbc8affffffff70816f3f906f7cc46fb888ef34826ff48affffffff98e98f9dc98f98ffffdfe9af9ff",
  "98f98cdaf9ac98f98e9ff9dcd9fffffff9fe9affbcd9fb8c9affcddcfdccdcf9febff98f98f99c98fbafba",
  "fdecdcf98c98ffccfcf98f9ffffffff10ea1ff5e80f10af2ff4ec4f9fa88f10a80f12af2f14aaff11fc8ff",
  "fffff54eccfffffff30a82ff0f80f55fc4f9eaacf90fa0f54fe4f12af0f5fec4fffffff14aa1f10a8g10/d",
  "11f1f991f1f9f3fdff55ffff11f5f91ffffffff1fb1ffffbf3fffffffbfd9ff1fd5bf1f913fff931f5fd55",
  "f9f9f9f1fff1f1f911f1f911fdfdddf9ff99f1f931f3g11/31d11f359f1f339f7ffdbb9f3fb15f33f11fbb",
  "999f3199g14/33fbff77d5df31917ff1d11ff5df5ffd9b9f3ff91f31931fb3911ffffffff9b99f3df31f31",
  "f1g14/9f9f0f9f8f2fd8af0f9faf8f988f0f9b9f3fffffff99ff8fffffff98cf8fbbafbf988faff8ff0fdc",
  "cf6f9f9f9f99ff9f988f0f9a8fffdccf6fdccfcf9c9f8ff99fffffffff3ff33f3faa2f3faf2fffa22f7fa2",
  "2fffa22f3faf2fffffff3fbf3fffffff3fe2ff7fe6ffbfa26fffb22fffffffffeaaf3ffe3f3fa22f3fe2ff",
  "ffffffbffaaf3fb22fbfbbffffffff98cfffbfafbfdccfffd8af9fdfefdffaaf9f9a8f9f988fff99ff9fff",
  "ffffb8cf9fdf8fbf988fbff8df9fdcffdf9c8f9f9fffff988f9fffffffdccfff988f9f9c8fdf999fffffff",
  "ff12e00f558f0f308f2fffffff9fa00f10800f12800f33b3ff55df4fffffff9fc0ff138d9f10802ff0900f",
  "7fc44fbcfa8f98fa8f94804f1a800f5fc44f9c89cf9c8a8f1180ffffffff58cf0f1f8f0f54cf6f5cef4f3f",
  "af0fb2af2f168f0f308fff118fffffffff10ef8f138fbf108f2fff9f0f55df5f9cffff10ffff148f0f339f",
  "1fffffff989f8f959f2f98g10/1acf0f15880f108f2f54ef0f1fe00f10810ff3800fff91ff37ae2fffffff",
  "14f48f13849f10c02ff0940f56c44f9e8a8fdff98f32a22f12820fdccccfdc888f94830f50a0g10/e01fff",
  "aabfffaf7fffe45fffe4g10/a01fffffffffae1fffffffffe09fffa59fffffffffb01fffe45fffeedffffe",
  "5fffb11ffff01fffffffffa89fffafffffb3g152/30c10f15882f108f2f50a01f1fa10ff8888fda88cf10a",
  "0ff118c0fffffff12c08f1f84dff0806fffffff54c44f9c8a8ff0fa2ff8823f12808f54c54f9f888ffffff",
  "f1080ffffffff9ec88f9f888f9acfafdaac8f9ff8cfbaabafde888ffa88g14/bac88fffffff9a8faffa9a8",
  "ffeeeefffffff9ff88f9ff88fdffccfdecccfda888fffffff9aa8ffffffff98c8fffd8a0f908f2fffa80ff",
  "fa00f9080ff93913f90a0ffb3ae2fffffff98c88f938fdf94802ff0903ff4f44f9c8a8f90f81g13/dfc54f",
  "98888f95d31f9080g152/10df4f55fd4f989fff51b10f1ff02f32b26f9a988f1091ff119c4fffffff98d88",
  "f1f9c9f10903ff2980f74d46fdc9e8f10f80f10900f1a980fffffffbefaaf14924f54d4ffffffff32e26f1",
  "58a2f54cf6fffffff1fb20f10824f1a820f1082g14/98c68f53869f10922ff19f0fdccecf9c8a8f13fa8f1",
  "0820f1fc20fd4ef4f98aa8f1f82ff1193g152/10c98f3fea2f188f2f50a84f9fa88fffffff32888f108fff",
  "118c0fffffff10c88f1f8c9f14886ff2ba2fdccccf9c8f8ff0f80f10a91f12880f54cfff988a9f1faa0f19",
  "88ffffffff54e4ff15880f108f6f50a80f1faf0f11810f12800g19/10c48f13849ffffffff0908f76e66f9",
  "c8f8fffffff54cf4f12800f54c4cf9888ff15b31f11c1g14/5fcfff198fff50a2ff1faeffffffff72a2ff1",
  "482ff1f8effffffff3af2ff73f6fffffffff092ffdccefffdaaff10ffff1082ffffffff54c6fff88aff948",
  "2ff9082ffffffffbfeebg14/2a62f3ff62f72ae2f32e72f33b7g14/baeebf33a6bf36a6fff2bf2f76e66fb",
  "eaeaf32fe2f32b6ffbeaeaf76e66fbaaeaf36af2fbaaefffffffff9cfdf9dc8fff9dffff9fddfdfeccf98c",
  "fcf9ac8cf98ccg14/98c8cffbccdf98d8effcd8cfdccccf9fcacfbafaeff8c8cf9ac8cfddcecfb9d9df9ec",
  "acf98f8g152/15e00f15c80f14cf2ff6e22f9fe88f54c48fffffff76e2ff55cc4fffffff14cf8f57d4df36",
  "fa2ff4f00f55c44f9dff9f14fa0f14f00f16d48f54c44f9dd99f14caff15e0g152/dccf0f9f8f8f5ccf6f5",
  "8af8f9fbf0f38ff8f1a8f0f1f9fff198fffffffff5ccf8f9bcf9ffffffff89f0f5ccf4f9e8f8f18ff0f188",
  "f0f1a8f0f5fdf7f98ff8fbc8f8f388g10/0d0fffffffff0af2ff1a00fffe00ff8888ff28c2ff4c4fff18c0",
  "ffffffff0c1cffb8c9ff09f2ff19f0ff4f44ffffffff0f80ff0800fff80ffffc44ffa8caffdd31ff080fff",
  "ffff"]

/-- Packed bitset 67 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask67 : Nat := sunMask% [
  "f31d1fff5f86f308f6f71b17f3fa06f30806f76c46fffffff318f7fffffff30c0ef3384fffffffff898ef7",
  "4c46fbc8affffffff30806f3f806f74c46fb888ef34826ff080ffffffff98c98f9dc98f98ffffdfe98f9fe",
  "98f98c98f9ac98f98c9ff99cd9fffffff9fc98ffbcd9f98c9affcddcfdccdcf9fcbff98f98f98c98fbafba",
  "fdccdcf98c98ffccfcf98f9ffffffff10e80ff5a80f10af2ff4ec4f9fa88f10a80f12af0f10a8ff11fc0ff",
  "fffff54eccfffffff10a82ff0b80f54ec4f9caa8f10f80f54fc4f12af0f5fec4fffffff14aa1f10a8g10/d",
  "11f1f991f1f9f3f5ff55ffff11f1f91ffffffff1f91ffffbf3fffffff9fd9ff1f959f1f913fff911f5fd55",
  "f9f9f9f1fff1f1f911f1f911fdfdddf9ff99f1f931f1g11/31d11f359f1f319f3ff9b99f3fb11f31f11fbb",
  "999f3191g14/33f3bf77d5df31913ff1911f75df5ffd9b9f3ff91f31911f33911ffffffff9999f35f31f31",
  "f1g14/9d8f0f9f8f2fd8af0f9faf0f988f0f9b9f1fffffff99ff8fffffff98cf8fbbafbf988f2ff8ff0fdc",
  "cf4f9f9f9f99ff1f988f0f9a8fffdccf4fdccfcf9c8f8ff99fffffffff3ff33f3faa2f3faf2f7fa22f3fa2",
  "2fffa22f3faf2fffffff3fbf3fffffff3fe2ff7fe6ff3fa22fffb22fffffffffaaaf3ffa3f3fa22f3fa2ff",
  "ffffffbffaaf3fa22fbfbbffffffff98cfffbfafbfdccfffd8af9fdfefdff88f9f9a8f9f988fff99ff9fff",
  "ffff98cf9f9b8f9f988fbff89f9fdcffdf9c8f9f9fffff988f9fffffffdccfdf988f9f9c8f9f999fffffff",
  "ff10c00f158f0f108f2fffffff1fa00f10800f12800f33b3ff55cf4fffffff1fc0ff13849f10802ff0900f",
  "5fc44f9cfa8f98f88f10800f12800f5fc44f98888f9c8a8f1080ffffffff10cf0f1f8f0f54cf6f54ef4f1f",
  "af0f32af2f128f0f108fff118fffffffff10cf8f138f9f108f2fff9f0f55df5f9cffff10ffff108f0f139f",
  "1fffffff988f8f148f0f98g10/10cf0f15880f108f2f50af0f1fa00f10800ff2800fff91ff33ae2fffffff",
  "10f08f13849f10802ff0900f54c44f9c8a8f9ff88f32a22f12800fdccccf98888f14820f1080g10/e01fff",
  "aabfffaf3fffa01fffe4g10/a01fffffffffac1fffffffffe09fffa49fffffffffb01fffe45fffeedffffc",
  "5fffb11ffff01fffffffffa89fffafffffb3g152/10c00f15880f108f2f50a01f1fa00ff8888f9a888f108",
  "0ff118c0fffffff10c08f1f849ff0802fffffff54c44f9c8a8ff0f80ff0801f12800f54c44f9f888ffffff",
  "f1080ffffffff9ac88f9f888f9a8fafdaa88f9ff88fbaaaaf9a888ffa88g14/9ac88fffffff9a8faffa988",
  "ffeeeefffffff9ff88f9ff88fdefccfdecccf9a888fffffff9a88ffffffff98c8fff5880f908f2fffa00ff",
  "fa00f9080ff93911f9080ffb3ae2fffffff98c88f938f9f90802ff0901ff4f44f9c8a8f90f81g13/dfc44f",
  "98888f95931f9080g152/10df0f55dc4f989fff50b00f1ff00f32b22f9a988f1090ff119c0fffffff98d88",
  "f1f949f10903ff0900f54d44f9c9a8f10f80f10900f12900fffffffbafaaf14920f54d4ffffffff32e22f1",
  "58a0f54cf6fffffff1fa20f10820f12820f1082g14/10c28f13869f10822ff09f0fdccecf9c8a8f10fa0f1",
  "0820f1f820f54cf4f988a8f1f82ff1193g152/10c80f3faa2f108f2f50a80f9fa88fffffff12880f108fff",
  "118c0fffffff10c88f1f8c9f10882ff2ba2fdccccf9c8f8ff0f80f10881f12880f54cfff98889f1f8a0f10",
  "88ffffffff54c4ff15880f108f2f50a00f1faf0f10800f12800g19/10c08f13849ffffffff0900f76e66f9",
  "c8f8fffffff54cf4f12800f54c44f9888ff15931f1080g14/5fcfff108fff50a2ff1fa2ffffffff32a2ff1",
  "082ff1f8effffffff32f2ff33f6fffffffff092ffdccefffc8aff10ffff1082ffffffff54c6fff88aff148",
  "2ff1082ffffffffbfeebg14/2a62f3ff62f32a62f32a62f33b7g14/baeebf33a6bf32a6fff2bf2f76e66fb",
  "eaeaf32fe2f32a6ffbaaeaf76e66fbaaeaf36af2fbaaefffffffff8cfdf9dc8fff9dffff9f9dfdfeccf98c",
  "fcf9ac8cf98c8g14/98c8cffbccdf98c8eff8d8cfdccccf9fcacfbafaeff8c8cf9ac8cfdccccf99d9df9cc",
  "acf98f8g152/14c00f15c80f14cf2ff6e22f9fe88f14c00fffffff36e2ff55cc4fffffff14cf8f57c4df36",
  "f22ff4f00f54c44f9ddb9f14f80f14f00f16c00f54c44f9dd99f14c2ff14c0g152/18cf0f9f8f8f5ccf6f5",
  "8af0f1faf0f18ff0f1a8f0f1f9fff198fffffffff18cf8f9b8f9ffffffff89f0f5ccf4f9c8f8f18ff0f188",
  "f0f1a8f0f5ddf5f98ff8f9c8f8f188g10/0c0fffffffff08f2ff0a00fffa00ff8888ff2800ff4c4fff18c0",
  "ffffffff0c08ffb8c9ff08f2ff09f0ff4f44ffffffff0f80ff0800fff80ffffc44ff8888ff5931ff080fff",
  "ffff"]

/-- Packed bitset 68 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask68 : Nat := sunMask% [
  "g28/efffffeg27/bg17/bfffffef6g29/7fffafefffefffffefeg14/bg17/bg12/ag10/bg11/bg47/bag10",
  "/bbg10/beg17/7fffffebffffffeffbfbeffbfbfffffbg10/7fefffffffff6g11/2befff3fffff7g11/6fe",
  "ffffffffb3bg16/6feffbfbg12/7ff5g11/dff7fffff7ff5f97ffffffff5g17/bfffffbffffffff7g11/7g",
  "20/9f9fffdg13/d7ff3g38/7fffff7g40/d7ffffdfffffdg23/dg24/7g14/bg13/bfffbfbg11/9ffffffff",
  "fbg11/bfffffbfbfffff9g41/dfffffdfffff9g15/7ff7fffffeff7ffffffff6fffff7fffff6g26/7ff7g1",
  "1/6g23/eg23/efffff6g164/dg17/9ffeff9f9g15/dddfffffffffbg12/c9efffdg17/cfeffffffffdedff",
  "fdfdg15/bfbeffffffffdfdfff1fffffd5dfff5fffff3fbfffbfffffff9fffffffff37bg10/bg18/dfff57",
  "dg10/dg10/379fffffffff999ffff59fff9dg157/7fffffeffffbg23/b6g11/eg11/7ffffb7g10/bffffff",
  "6g35/effffbg166/7feff73bfffffbefffff7ffffbffffffeff7bfeffbffeffffffff32f7ff7ff6fff2b6f",
  "fffffff7ff7g11/efffffffff2bg11/beffffffff3eb6ffffffffdfdffffffeffffffffdfbeffbffeffbfb",
  "ffffefefffbfeg27/b9fffffdffffefeffffffffdg24/a9efffffffffefeffffffffdfdffffffeffd1ffff",
  "fffefffff6ff9fd7fff3dffff3f7g14/bfffffbffffff4d6fff1dg15/dcg19/7fff8deffffffffd4d7g152",
  "/7fdfff5ffffff8ffff5ff7ff3ffeff3ff6fffafeff59f7fffddeffffffffbaffff3ffffff9d7fffbdfff7",
  "cdfffffffff7g12/ag10/befffffdd7ffdcdeffffffff7fffff75fefffddg12/6ff3f97fffbdfff73f6g15",
  "/bffffffbefff99efff3bfffffdg12/effffffff3fdffffdffffbbbeffff9eff7597g152/dg11/5dffff7f",
  "ffffdg12/7ffff5dg17/7g11/5fffff7g17/5g10/77ffff7fffffddg10/5dg10/7ff7fffdfeff7f9fffffb",
  "fff7fbfffff9g28/bffff7fbg10/99fff7ff6g20/7b9ffffdd7fffffffffdf7ff7df7g14/7fffff7fdffff",
  "fffff7g12/6f7ff75f7ff7g11/7ff7ff7g12/7fffffcdg40/4dffffcdg41/bffff2fffff3g17/ag11/6bff",
  "ff3bffff7g11/7g11/ebg10/bbffff7bg21/ddfeg17/effdfdffffedffffffeg27/efeffffdfffdcdeffff",
  "fffffeg10/dedg10/ddffffedefffeg154/5ffffff5g16/9fffff5fd7ffffffff7ff7ffffdfffffffff77f",
  "fff7ff7fff7fffff5fffff5g10/d5g11/7dfff55f7fffffffffddg159/dg11/5cg12/bfff3ffffffag11/d",
  "9g28/9bfff5cdg21/1adfffffffffb8fffffc9g28/6bfffffb7fffff7fffffffff2bffffff7fff7bg10/2f",
  "fffffbffffabfffffbffff7g11/6g12/bffffff7fffbbffffff7fff6bffffffff"]

/-- Packed bitset 69 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask69 : Nat := sunMask% [
  "g88/7g29/7g32/bg17/bg23/bg11/bg59/bg170/7ff5g11/dff7ffffffff7g11/dg17/bfffffbffffffff7",
  "g11/7g26/dg17/7g85/d7ffffdg29/dg24/7g14/bg13/bfffbfbg39/bfbfffff9g41/dfffffdg21/7g11/7",
  "g47/7ff7g11/7g53/7g182/dg25/dg22/ddffffdg17/dg12/dfffdfdg27/dfdfffffffffdddfffdg11/bff",
  "fffff9fffffffffbfbg33/dg12/dg12/9fffffffff9fdffffdffffddg157/7g10/bg23/b7g23/7ffffbg11",
  "/bffffff7g207/7ffffffbfffffbg11/bg15/bg12/7f7fffff7fff7b7g11/7g22/bg24/7g26/dfbg53/9ff",
  "fffdg15/dg25/dg309/7fffff7g11/7fffffbfffff3g35/7g17/7g65/7g73/bg39/bg11/7g306/dffff7f9",
  "g11/bfffffdg33/7fbg10/d9fff7ff7g27/dd7fffffffffdf7ff7df7g14/7fffff7fdg30/7ff7g11/7ff7f",
  "f7g18/dg41/dfffffddg46/7g35/7g11/7g41/7g23/dg76/ddg202/5g23/9fffff7fdg12/7g14/7fffff7f",
  "f7g40/dfff5ff7g182/5g17/3g19/bg33/5dg34/bffffffdg159/"]

/-- Packed bitset 70 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask70 : Nat := sunMask% [
  "g28/eg51/bfffffef7g29/7fffbfefffefffffffeg14/bg17/bg12/bg82/bbg172/7g20/7ff7fdffffffff",
  "f7g23/bffffffff7g11/7g26/dg56/7fffff7g40/d7ffffdg29/dg39/bg17/bfbg11/9fffffffffbg25/dg",
  "41/dfffffdg333/dfffffbg19/dg22/d9g33/dfdfffdg20/eg14/5fffffd5dg11/bfffbfffffff9fffffff",
  "ff37bg29/dfff57dg10/dg10/b79fffffffff9ffffff5ffffdg450/7fffffbbg54/6fff2b6g33/ebg24/eg",
  "17/eg17/eg17/eg28/9g10/efeg33/bdeg11/effffffffdfdg24/6ffbfd7fff3dffffff7g20/bffffff5df",
  "fff1dg15/ddg19/7fffbg10/dg157/dg10/8g16/bg18/ddg22/9dffffbdffffeg23/eg17/dg22/7fffffff",
  "dg23/dg41/bfffffdg21/3fdfffffffffbg11/7g299/7ff7fffdffff7f9fffffffff7g41/7fbg10/d9fff7",
  "ff6g20/7ffffffdd7fffffffffdf7g20/7fffff7fdfffffffff7g14/7ff7ff7ff7g17/7g18/cdg40/cg167",
  "/dfeg17/eg17/eg27/efeffffffffdcfeg21/eg17/efeg158/5g23/9fffff7fd7ffffffff7ff7ffffdg15/",
  "7ff7g26/dg13/dfffdg185/5eg16/3ffffffbg11/ddg28/9bfff5cdg21/1eg10/bbg35/6g13/7fffffffff",
  "3bffffff7fff7bg22/bbfffffbffff7g24/bffffff7fffbfffffff7g13/"]

/-- Packed bitset 71 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask71 : Nat := sunMask% [
  "g80/bfffffff7g29/7fffbg28/bg102/bg10/bg11/bg161/7g23/5fd7ffffffff5g23/bffffffff7g11/7g",
  "20/9f9fffdg13/dg89/dfffffdg29/dg39/bg17/bfbg11/9g35/dg41/dfffffdfffff9g453/1fffffd5dff",
  "fffffff3fffffbfffffff9g11/bg29/dfffd7dg21/379fffffffff9bbffff59fff9g450/7fffffbg59/7g3",
  "5/bg180/dg29/d7ffffdffff3f7g27/7d7fff3dg36/7fffbg12/dg153/7fdg27/3g11/7fffffffdg15/3g1",
  "3/dg28/bg10/bffffffddg15/7fffff75fffffdg59/dfffff7g28/7ffffffdg16/7g167/7g11/dg17/5g30",
  "/5fffff7g28/77ffff7fffffdg11/5g11/7ff7fffdffff7f9fffffffff7g41/7fbg10/d9ffffff7g20/7f9",
  "ffffdd7fffffffffdg30/dg70/dg41/ddfffffdg160/dg22/dg53/ddg202/5ffffff7g16/9fffff5fd7fff",
  "fffff7ff7g20/7ff7fffffffff5fffff5g28/dg185/5g13/bfff3g19/dg33/dfdg21/1bg10/bbffffff9g2",
  "9/bg23/bffffff7ffffbg17/bg11/bg29/bffffff7fffbbg11/bffffffff"]

/-- Packed bitset 72 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask72 : Nat := sunMask% [
  "g88/7g29/7g50/bg23/bg11/bg59/bg173/7g53/bfffffbffffffff7g38/dg14/7ff7g161/bg17/bg23/bg",
  "17/bg395/bg29/bg89/9fffffddffffdfffffbfffffbg17/bg35/dg35/9ffffffdffffdg194/7g47/7g207",
  "/7ffff77g34/bg14/7fffff7fff7f7g11/7g21/7g22/7ff7g225/7f7fff7g55/7g152/7g17/7fffffbffff",
  "f3g29/bfffff3g53/bg29/7g125/7ff7g164/dg11/dg95/dg11/dg18/dffff7g53/7g12/dfffffff7g27/d",
  "f7fffffffffdf7fffff7g93/dg41/dg167/dg76/ddg35/dg166/5g23/9g35/7fffff7ff7g44/dg185/5g17",
  "/3g53/dg35/bg152/7g13/"]

/-- Packed bitset 73 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask73 : Nat := sunMask% [
  "ff3d5fff5fdffff9g11/bdffffddffffddfffffffff1dg16/3g11/99ffff5f5g22/9fffffd7fff99dfff59",
  "g16/9fdff9dddg14/dfffff9fddffbbffffbbfffffdddg15/bfffffdddfffdffffdddfffffffffb9g16/df",
  "dfffbbg172/7fffff9fbg15/5fdfffffffff3fbg21/3fffffdfffffffdfff7g23/1f9fffdfffffbfffff1f",
  "dg23/dfffffdg23/dg35/dfffffdfffffdg23/dg39/9fffff9f9fffffffff9fbfff9fdfff9f9g10/bg22/d",
  "fdffff9ffffdfdg10/9g10/9b9ffffddfffdddfff9d9g453/1f9fffdddfffffffff3fbfffbfffff9f9fff7",
  "7fffff3g16/33bg15/d5dfffffffff75g10/339fffffffff99bfff959g455/dg23/dfffffdg35/dg35/dg1",
  "1/dg165/dbddg23/5ff9fd7ffffffffb3f7g20/b3ffffdddffff1dffff5f5ffffffffb9fdg17/7fffbffff",
  "95d7g158/79dffffdfdffb99g15/3ff7ffbbbdfffbf7ffffddg14/3fbffff99dfffb9fff7ff7ffffffff3b",
  "g11/bbfffffffffbfffff7dd7g14/7bffff37bffffddg15/3fdfffbbdg27/77fffffd9ffff3bfffffdg10/",
  "3g10/3fdffffdffffbbbfff3fbg159/57fdg20/dffdffffffff77fdfffffffff5fdg21/dfdfff7g17/5fdf",
  "fffffff5ffffff5ffffddffffdg17/77f7ff159dffb99fffffffff1fffff7ff7ffff95g26/37b7ffffffff",
  "f99fff77f7g20/939fffd5d7ff999dff1df7g22/dfff999fffffffff9fbg10/bffffbfbg22/bg12/bfffdd",
  "g10/bdg23/bbfffdd9g160/9dffffdfdg20/9fdfff9bdfffbg29/ddddfffddfffdddfffffffffbbg10/bbd",
  "fffdddffff9ddffbg161/55fffff5ddff9ddfffffffff9ffdff5fd5ffffffff77f7fff5ddg14/77f7fffff",
  "ffff5ffff55fdffffffff35g10/d7dfff5ffffffdfdffbddg167/9fffddg12/bfff3fffff1b9fffbfbffff",
  "9dg15/bbg11/9ffff5ddg21/1g11/99g23/3g11/bg13/7fffffffff3bffffff7fff3g17/bbg10/bbffff7g",
  "31/7fffbbg20/"]

/-- Packed bitset 74 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask74 : Nat := sunMask% [
  "g80/bfffffff7g29/7fffbg28/bg29/bbfffffbg52/bg23/bbg172/7g23/5fdfffffffff7g23/3g13/dg27",
  "/9f9fffdg11/1g55/dg35/dg11/dg23/dg39/bg17/bfbfffffffffbf9g35/dffffbffffffdg10/dg10/bfb",
  "g15/bg455/3ffffffdg10/3fffffbfffff9fffff7g41/d7g11/dg10/b7g10/9fffff9g487/dg71/dg11/dg",
  "165/dfdg24/7ff9fd7fffffffffbf7g20/bffffffddffff1dffff5f7fffffffff9g19/7fffbffff9ff7g16",
  "0/dffffdfdfff9dg15/bffffffffdfffbffffffddg21/9ddfffbdg15/bg47/7fffff77fffffddg15/3fdff",
  "ffbdg35/9ffff3bfffffdg21/3fdfffffffffbbbfff7g161/5g23/dffdffffffff7ffdg35/dfff7g17/5g1",
  "0/7ffffffdffffdfffffdg17/7ff7g10/9fffffffff7fffff7ff7ffff9dg26/7fbg10/99fff7ff7g22/9ff",
  "ffdd7g11/7g28/dg280/dfdg20/9fffff9bg46/ddg10/bbg10/bg12/bfdffbg161/5ffffff5fdfffddffff",
  "fffff9ffdff5fd5g16/ddg14/7ff7fffffffff5fffff5fdfffffffff5g11/7dfff5g11/bg191/3ffffffbb",
  "g10/ddg28/9ffff5ddg21/1g11/bbg35/bg13/7fffffffffbbffffff7g34/bffff7g31/7fffbbg20/"]

/-- Packed bitset 75 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask75 : Nat := sunMask% [
  "g80/bfffffff7g29/7fffbg28/bdddg14/dfffff9fffffbbffffbbfffffdddg22/ddfffdffffddg10/bg19",
  "/dfffbg319/dg65/dg35/dg39/bg17/9fffffbfffffdg35/dffffffbffffdg12/dg10/9bg10/dfffffdg45",
  "5/bg29/9g47/d5g11/5g10/b3g10/9bffffbg481/dg41/dg47/dg165/dfdg27/9fd7ffffffffbbf7g20/bf",
  "ffffdfdffff1dffff5f7fffffffff9g19/7fffbffff9ff7g160/dffffdfdfffd9g28/bffffffddg16/bfff",
  "ff9dfffb9g28/bbg39/37bffffddg15/3fdfffbbg36/9ffff3bg16/3g10/3fdg15/bg161/dg23/dffdffff",
  "ffff7ffdfffffffffdfdg23/dg21/5g10/5ffffff5ffffdfffffdg174/d9fffffffff9fbg10/bffffbg37/",
  "bfffddg35/bg168/dffffdfdg20/9fdfff9bffffbg37/dfffdg23/bbg12/ddffbg194/7g35/7fffffffff7",
  "fffff7g11/7g11/7g208/3fffff9fffffffbfffffdg28/dffff5dg22/3g11/bg50/7fffffffffbfffffff7",
  "g33/bbg36/7fffbg21/"]

/-- Packed bitset 76 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask76 : Nat := sunMask% [
  "ff3fffff7g71/bfffff7g35/bfffff7g17/9ffff9ddg15/dfffffdfffffbg12/ddg16/bffffffdffffdfff",
  "fdddfffffffffb9g18/dfffbg179/bfbg15/dfdg11/bg21/bg41/9f9fffdg13/dg23/dg65/dg11/dg23/dg",
  "39/9fffff9g23/dg12/bg22/dffffffbffffdg12/dg22/ddfffffdg462/dg11/bg41/bg17/dg23/9g11/bf",
  "ffffbg521/dg47/dg195/dfd7fffffffffbf7g20/bbffffdfdffff9g17/9g19/7fffbfffffddg160/9ffff",
  "fdfffffdg29/bg83/dg16/7fffff77fffffddg15/7fdg33/77ffffffdg11/dg10/7g10/7fdffffdg173/7g",
  "47/5g47/dg17/5fffffdg22/7ff7ff5dbfffffbfffffffff5fffff7ffffffff7g26/7fb7fffffffff9ffff",
  "7ff7g20/dfbffffdffffd9fffffdg28/9d9fffffffffdfbg40/bg16/ddg10/bdg23/bbffffd9g160/dffff",
  "fdg22/dfffffdg47/dg36/dg167/5g30/d7g15/5dg16/7f7fffffffff5fffff5g11/5g11/7dg10/dfffffd",
  "dg167/bfffddg12/bfff7g13/bffffddg34/dg103/7g22/bg48/7ffffbg20/"]

/-- Packed bitset 77 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask77 : Nat := sunMask% [
  "g80/bfffffff7g29/7fffbg28/bg36/bg53/bg22/bg197/5fdfffffffff7fbg21/3g41/9f9fffdg13/dg16",
  "5/bg19/bg11/dg35/dg33/bfbfffffdfffffdfffff9g460/ddg11/bg11/9g10/7g35/7dg22/39g10/bbfff",
  "ff9g557/dg11/dg165/dfdg27/9fd7fffffffff3f7g20/bffffffddffff1fffff5f7fffffffffbg19/7fff",
  "bfffff5dg161/dffffdfffff9g29/bffffffdg23/dg34/bg17/ddg15/7fffff77fffffddg15/7fdfffffdg",
  "34/ddffff7ffffffdg21/7fdffffdg196/dg24/7g23/dg23/7g10/7g11/dg23/7ff7fffdffffff9fffffff",
  "ff7fffff7ff7g32/7fbg10/dffff7ff7g22/9ffffdd7fffffffffdg29/99g11/bg17/bg40/dg41/d9g166/",
  "dg22/9g42/dg10/ddg11/bg23/bg173/7g24/d7g11/7ffffdg18/7fffffffff5fffff5g11/7g11/7dg16/d",
  "dg171/ddg12/bfff3fffffffbfffffbffffddg34/ddg21/1g11/bbg67/7g22/bg48/7ffffbg20/"]

/-- Packed bitset 78 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask78 : Nat := sunMask% [
  "ff3f7fff7ff7fffbg11/bf7fffff7ffff77fffffffffbf7g16/7fffffffffbfbfff7f7g24/7ffff7fffbfb",
  "ffffbg15/d9ff9f9ddbff9g11/dfffbfdddfffbffbdfdbfbfffddf9g15/dffffddbfffdffdfddg13/bbg19",
  "/bffbbffddfdg13/73ff3ff7ff7ffbffbfffffffffbfff77ff7f3fff3f7fbbfff3ffbg22/bffffffff77ff",
  "ffbffffffffbbfffffff33bf3g14/7bg19/3fbfbb7fff9fbg11/7f5fd7g10/b3ffffbf3g13/3fd7bfdffbf",
  "fffffffdff7ff9fffff7fff3fffffff1f9f3fdfdfff9ffbbfffdg22/7ff5g13/7fff5f7fffffffffdg32/d",
  "fffff5g11/dffffffff7g11/5ffffffffdffdg25/9fbfffbfbfbfffffffffbfbfdfdfffbfffbffffffffbf",
  "fbg20/9dffff9ffbfddffffdfffffffffbg13/dddfffdddffffd9fbg458/ddg13/dff7ff7fffff9fffffff",
  "f3bg16/39fbff99g10/5g23/b9f9ffffffff9bf9fffbf7g19/55ff5ffddfffffffffdfff5g10/75g11/7g1",
  "9/dddffffdf75fdg23/77ff5fdddfdfdddfdg307/7fdf5f5dff7ffddfffffffff7g15/dg25/7fdfdg13/5d",
  "g14/7g21/dg173/9fdg15/bfffddd7fffffffffbb7fffbbf3g13/bb9fdfdfdffff9ff3fffffff9dfffffff",
  "bbg13/dfd7ff99df9ffddf5g158/1dffffdffdff9g20/7fffff9fffdfffffdf5g15/df9fffdffff7g11/dg",
  "32/bff5df5g13/77ff7f75ff7ffddfffffffff7fffff77df5fffffdg25/77dfdffddffff5ff5ffffffffdf",
  "fff7g11/7fdf5ff5ffdg171/dfffffff7g13/dfffdfffffff7fffdfdfdffffddf5g13/7fffdffddg33/dff",
  "f7fffffffdddfdfffff5g13/5df7ff5dbbffdfbfffffffff5fffff7ff7ff7ff3g26/7bb7fffffffffdffff",
  "7ff7ffddg16/dfbffffdf7ffd9fbfffdg28/999fffffffffdfbg17/bfffffbg16/bg11/9ffffddg36/9fff",
  "fd9g160/dffdfddg22/ddffdfffffdfdg27/dfddfffffdffdfdg27/dffffffffdg167/5ff9ffffbg18/9ff",
  "5d7dg10/3fff5dfdg14/7d7dffffbfffdf39ff5f7g11/bbffffffff7g11/dffdffddg159/dddf1fff9fffd",
  "dg10/dfbf1f7dffdf3fff3fdf9ffff9dg15/bbdf9g14/dffffdfffff7fff7g13/5fdfffbbffbg22/7g10/b",
  "fbg11/3g11/7ffff7ffffff3g15/bfbg11/bg17/7g16/7ffffbfbg18/"]

/-- Packed bitset 79 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask79 : Nat := sunMask% [
  "g15/bg11/bf7fffff7g17/7g26/bfffff7f7g24/7ffff7fffbffffffbg16/bffbfffffffbg15/bg14/bfff",
  "fffffbg47/bg19/bfffbg26/7fffffbg12/bfffffff7fffff3ffffffff7g35/7g22/b3bf3g14/7bg19/bff",
  "fffffffdg15/dfdg19/bg13/3ff7g14/dff7g20/9f9fbfdfffffbfffffffdg25/7g17/7g71/7g11/7g37/9",
  "fffffbfbg11/bg25/bg21/dfffffffffdg15/bg15/dfffdfdfffff9g460/ddg19/7g14/bg35/7g23/b9g10",
  "/9bfffffbf7g449/7g61/7g17/ddg14/7g21/dg173/dg21/dfd7fffffffffbf7g20/bg12/9ff3g17/bg16/",
  "7ffb9dfbffddf7g158/1dffffdg32/bfffdfffffdf7g17/bfffdg49/bff5df7g14/7ff7f75ff7ffddfffff",
  "ffff7g41/7g15/7g25/7fdf7ff5g182/7g13/dg27/7g20/dg34/dg11/ddffffffff7g16/7ffddbfffffbff",
  "fffffff5fffff7g35/7fbg10/dfffffff7g20/dfbffffdf7fffffffffdg28/b99g11/bg17/bg40/dg36/df",
  "fffd9g160/dfffffdg65/dfffffdffffdg36/dg167/5g26/bfffd7g11/7fff5dg18/7fffffffffdffbff5g",
  "14/bg20/dg168/dfbfffffffdg13/bf3f7fffffffffbfdffffffbdg15/bfffbg45/dfffbbffbg22/7g10/b",
  "g25/7ffff7ffffffbg15/bfbg11/bg17/7g16/7ffffbg20/"]

/-- Packed bitset 80 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask80 : Nat := sunMask% [
  "ff3fffff7ffffffbg11/bg52/bfffff7g42/bg16/9ffffbfffff9g11/dfffffdddfffbg12/ddg23/dffffd",
  "ffffddg41/ddg16/7ffbff7ffffffffbfffffffffbfff7g11/7ffffff3ffbg31/77g14/bfffffff37bfbg1",
  "5/bg19/bfffffffff9fbg13/7g21/bg13/3g17/dg23/1f9fbg15/dg39/7fffff7g48/dg70/9fffffbfffbg",
  "11/bfdg18/bffbg26/bffffdg30/dg11/dg462/dg95/9g17/bg449/dg293/bg17/bfffdfd7fffffffffbf7",
  "g20/bbbfffdfdffff9g36/d7fffffffffddg160/1fffffdfffffdg56/bffffffff7g47/dg17/7ffff75g16",
  "/7fffff7fdg33/77g11/dg28/7fdffff5g221/dg95/df7ff5fbfffffbfffffffff5fffff7g35/7fb7fffff",
  "ffffdffff7ff7g20/dfbffffdg11/dg28/9d9fffffffffdfbg40/bg11/bffffddg41/dg161/dfffffdg64/",
  "dffffffdffffdg204/5g26/bffdd7g15/5dg16/7f7g11/7fff5f7g12/bffffffff7g17/ddg167/bfffdg13",
  "/bfbf7fffff7g13/dg19/bg45/dg30/7g12/bg11/bg16/7ffffffbg17/bg46/7g25/"]

/-- Packed bitset 81 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask81 : Nat := sunMask% [
  "ff3g12/bg11/bg23/bg28/bfffff7g42/bg16/9ff9fbfffff9g15/bfdddfffbffffffbfffffddf9g15/dff",
  "fffdffffdffffddg42/dfdg14/7ffbff7ffffffffbfffffffffbffff7g17/bffbg37/bg17/37bfbg15/bg1",
  "9/bfffffffff9fbg28/7g22/d7bg39/9fbfffdg11/dg39/7fffdg50/dg32/dg37/9fffffbfffbg13/dg18/",
  "bffbg20/bfffffbffffdg30/dg11/dffbg459/dg59/9g35/9f9g467/df5dffffffdfffffffff7g41/7fdfd",
  "g14/dg210/bfdg15/bfffdddg10/bf7fffbbfbg13/bbbfffdffffffdg10/bdffffffffbg15/d7fffffffff",
  "ddfdg158/1fffffdffdg41/dg17/dg20/dg122/dg47/dg239/dg59/dg14/df7ff5fffffdg23/7g29/7g12/",
  "dfffffff7g20/dg18/dg28/9f9fffffffffdfbg23/bg16/bg11/9ffffdg42/dg161/dffdffdg64/dffffff",
  "dffffdg204/5ff9g23/9ff5d7dg14/5dfdg14/7f7dg10/7fff5g14/bg26/ddg167/bg17/bfbg20/bg17/bg",
  "79/7g10/bfbg28/7ffffffbg17/bg46/7g25/"]

/-- Packed bitset 82 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask82 : Nat := sunMask% [
  "g80/bfffff7f7g33/bfbg21/bg10/bg26/bfffbfbg53/bg20/bg30/7ff7g20/7ff7fffff7ffffbfff7g58/",
  "37g38/7ffffb7g17/7g16/3g23/7g53/bg44/7fff7g50/dg20/7g20/dg28/9fffffbg71/dg35/dg468/dg1",
  "7/7ff7g50/7g35/9ffffffff7g19/ddfffffdg10/dg90/dffffddg314/7g19/7g41/7g17/ddg14/7g220/7",
  "g11/7g36/7g34/7g12/7g158/1g50/7g95/7f7fff7g13/7g41/7g15/7g13/7g11/7g189/7g41/7g59/7fff",
  "fffffdffffffff7g16/7ffdfffffdg11/dg41/7g20/7g20/dffffffff7g38/bg66/9fffffdg41/dg161/df",
  "fffddg71/dffffdg36/dg167/5fffffffbg21/5f7g11/3fff5g19/7g15/5g13/bg21/dg194/7g20/bg16/b",
  "g29/7fff7g19/bbg25/7g41/7g54/7g16/7g25/"]

/-- Packed bitset 83 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask83 : Nat := sunMask% [
  "g15/bg11/bf7fffff7g15/bf7g10/3g23/7g24/7ffff7fffffbffffbfffffbbg12/bfffffffbg15/bg16/b",
  "ffbfffbfffffffbffbbfffffbg37/bfffbfffffffbg11/bg18/7ffffbfbffff7ffffffbfbfffffffffbf3f",
  "fffbffbfffbg29/3ff7g22/b7bfbg14/7ffffbfbg13/3fdfff7fffdg13/7fdfdfffffffff5ff3ffffbf3ff",
  "fffffbffbff3ff7fffff7fffff77fdg17/dfdfff9f9fbfdfffff9ffbffffdfbf3g21/5ff7g14/5fffff5ff",
  "fffffffdg35/df7ff7dg13/7ffddfdfffff5ffffffffdg28/9fff7fffffffffbfffffbg11/9g13/bg13/bf",
  "bfbfffdfffffff3fdg19/dg11/dfffffdfffff9fbfff9g155/dg11/dfffffbfbg21/9fffffff9g15/bfbg1",
  "1/9g21/dfdg27/9g159/5fffffd5dfff7fffff7fff5ff7ff7fff9fdg25/7fbg13/7fd7dg16/ddfdf779fdf",
  "ffffffddfffff59f7fdg17/77ff7f77ffff77g19/77g19/7ff7ff7ff7fff7f7fffff77ff7f7g20/77ff7g1",
  "9/7ff7g11/b9ffffbg28/b31g22/bbfffb7bfffffffffb79ffff7g24/1g15/bfffffb3g152/7fdf5ff7fff",
  "ff5ffff77ffffffffdg11/df5fffffddff5g13/7ffffff7g10/d5dg13/7fffffffd7dg11/dfffffffff5fd",
  "g155/dbfffffb7g15/bf3fffd7ffff9f3fffb7ffffbfbg10/bbfffbfffffd7ffff9f3g17/7g16/7ffffdbf",
  "fffdf5fffd7g153/5dffff7ff5ffffffff7ffbg17/9fffdfffffdf5g11/bfffffbff7ffffffdffff5dg16/",
  "ddfdfffdg16/5df5g19/7fffff7g11/7fff5g10/75g25/7ff7fffff7ffffff7g13/7g11/7fff7fffffdg13",
  "/7ff7g154/df9fbfff7f5fdfff7fbfffdfbf9fffffffff9f9f5f9fffffbf7g21/dfffffbf3g17/7fdfffff",
  "1fff3fffffff9fdfffffff1f9f9fffffffff55f7ffddffff5fdfffffffff5fff5f55d7g26/7fffff7g13/d",
  "fdff7f7g14/ddffdf5fdf5ff5d7dffffffffdff5fffd7g20/bd9fffffbfffffbg11/bbffffbbffbg11/bff",
  "bg16/9ffffddg17/dg22/d9fffbfdbg158/ddfffffdg26/dg32/dffffffffdfddg20/dg14/dg166/55fbdf",
  "f7fb7g13/dfffdf55d7dfffffff7ff3ffffff7fffffff3fffff7ff7g12/5ff5g14/7fddffdfffffffdfffd",
  "fddg10/1ffbg154/df9fffffff5g13/bfff7fffffffbfbfdfdfff9fdg15/bfffbg15/dg21/1fff1fffffff",
  "bfffffff9f9g16/7g10/bfffffbfbg15/bf7ffff7ffffbf3g10/7ffffbfbfffffffffbf1g17/7g16/7g12/",
  "1fffbffffffff"]

/-- Packed bitset 84 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask84 : Nat := sunMask% [
  "g35/7g17/7g10/3g48/7ffff7fffffbg11/bg12/bg23/bg19/bg11/bffbbfffffbg41/bfffffffbg11/bg1",
  "61/dg53/bffbffbffffffff7g38/dg17/3g21/7g17/7fffff7g47/7g17/7g11/7g37/bg45/bg13/bfffbg5",
  "11/dfffffddg70/dg35/dffffffdffffdg17/77ff7f77ffff7g20/77g25/7ffffff7f7ffffff7ff7g23/7f",
  "f7g19/7g15/bffffbg29/37g22/bbffff7bg16/7g24/3g22/3g156/7ff7fffff7g38/7g56/7g22/7g165/7",
  "g17/7g11/3g11/bg11/bg10/7g24/7g34/7g192/bg29/bg14/7g41/7ff7g19/7g21/7g11/7g41/7g13/7g1",
  "5/7g19/7ff7g164/7fffff7g33/7g47/7g19/dfffffffff7fdg18/dffff7g53/7g20/7g27/df7fffffffff",
  "dfffffff7g20/bg26/bffffffffbg11/bffbg21/dg41/dg166/ddg65/dg10/ddg35/dg166/5ffffffffb7g",
  "49/7fffff7ff7g12/7g17/7g13/dg177/bfffffff5g17/7fffffffffbg29/bg41/3fffffffbfffffffffbg",
  "76/7g18/7g17/7g16/7g25/"]

/-- Packed bitset 85 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask85 : Nat := sunMask% [
  "g15/bg11/bfffffff7g15/bf7g34/7g24/7ffff7fffffbffffbg19/bg23/bg16/bffffffbg59/bfffffffb",
  "g30/7ffffbg13/bfbfffffffffbf3ffffbg39/7g22/b7bfbg14/7g30/dg15/dfdg12/3ffffbg15/bg41/9f",
  "9fffdffffffffbffffdg25/7g17/7fffff7g47/7g17/7g11/7g37/bg13/bfffffbg11/9g13/bg21/dg41/d",
  "fffffdfffff9g460/5dg19/7fff9g46/7g24/9g10/dffffff9f7g161/bffffbg28/b33g27/b7bg41/3g15/",
  "bg163/7ff7fffff5ffff7g47/7g17/d5g14/7ffffffff7dg11/dg193/3fffd7g11/7ffffffbg64/7ffffdf",
  "ffffdf7g159/dg37/bfffdfffffdf7g17/bg14/5g41/5df7g19/7g21/7g53/7g13/7g11/7fff7g187/7fff",
  "ff7g23/dfffffffff7g55/dg11/dfffffffff7g13/7ff7fffdffffffdg51/7g18/7f7g20/7fdffff7f7fff",
  "ffffffdg28/bf9fffffbfffffbg12/bffffbbg39/dg41/d9g166/dfffffdg59/dg10/ddg35/dg173/7fbg2",
  "2/d7g11/3g23/7g15/5g35/dg168/dfbfffffff5g13/bfff7fffffffbfbfdfffffffdg19/bg37/1fff3fff",
  "ffffbfffffff9fbg16/7g10/bfffffbg17/bf7ffff7ffffbfbg15/bfbg29/7g16/7g25/"]

/-- Packed bitset 86 in the quad geo8r09pos y certificate. -/
noncomputable def certificateQuadGeo8R09PosYMask86 : Nat := sunMask% [
  "g29/7fffff7g17/7g59/7ffff7fffffbg32/bg32/bg74/bg30/7g32/7ffffbg36/7g25/b7g17/7g20/7fff",
  "ff7g17/7g16/3g77/bg33/7g14/7g71/7g11/7ffffffffdg28/9g77/dg497/5fffffd5ffff7g15/7g31/7g",
  "18/7g22/7g11/ddffffffff7g19/77ff7ff7ffff7g21/7g25/7ff7g11/77ff7f7g20/77ff7g40/bg29/bg2",
  "52/7ff7fffff7ffff7g23/dg23/7g17/d5g14/7ffffffff7g211/7g11/7g36/7g34/7g12/7g158/5g17/7g",
  "130/7g59/7g15/7g13/7g11/7g189/7fffffff7g23/dfffffffff7g55/dg11/dfffffffff7g13/ddf7ffdd",
  "ffffdg17/5g35/7g20/7g20/5ffffffff7g38/bg72/dg41/dg166/ddg76/ddg35/dg167/5fffff7fbg23/7",
  "g11/3g23/7g15/5g35/dg178/7g17/7g89/bg26/7g41/7g54/7g16/7g25/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R09PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R09PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R09PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R09PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R09PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R09PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R09PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R09PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R09PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R09PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R09PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R09PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R09PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R09PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R09PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R09PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R09PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R09PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R09PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R09PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R09PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R09PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R09PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R09PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R09PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R09PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R09PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R09PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R09PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R09PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R09PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R09PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R09PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R09PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R09PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R09PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R09PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R09PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R09PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R09PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R09PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R09PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R09PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R09PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R09PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R09PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R09PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R09PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R09PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R09PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R09PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R09PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R09PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R09PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R09PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R09PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo8R09PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R09PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R09PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo8R09PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo8R09PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo8R09PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo8R09PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo8R09PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo8R09PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo8R09PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo8R09PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo8R09PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo8R09PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo8R09PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo8R09PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo8R09PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo8R09PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo8R09PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo8R09PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo8R09PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo8R09PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo8R09PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo8R09PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo8R09PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo8R09PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo8R09PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo8R09PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo8R09PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo8R09PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo8R09PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo8R09PosYMask86
private noncomputable def m84 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49204, 16, 114804, 266306, 34382, 78798, 63128, 81, 69659, 78847, 42568, 161391, 69360, 311023,
    233547, 188, 34712, 27276, 129149, 272132, 161218, 68234, 125120, 94072, 94175, 772, 64144,
    38951, 46045, 125509, 129739, 49288, 26740, 330953, 94531, 280772, 37704, 10807, 368866,
    199503, 160760, 112203, 291323, 217556, 169517, 109332, 45257, 258431, 37740, 34813, 293816,
    27450, 139874, 185738, 938, 123111, 260829, 11790, 45275, 303041, 409806, 280337, 139949,
    52925, 142789, 229286, 235276, 94957, 272299, 104417, 49870, 46694, 310441, 70998, 35027,
    196015, 70919, 53844, 290991, 108810, 300274, 150892, 97310, 12301, 35950, 30709, 28368,
    95620, 1652, 28699, 11532, 44105, 176014, 79683, 112280, 1319, 29299, 158372, 377863, 189304,
    282188, 103518, 1398, 28336, 158252, 44796, 185753, 254480, 80609, 28091, 11697, 161337,
    161375, 28050, 266587, 321885, 70562, 112315, 158140, 199782, 28273, 27534, 346536, 378292,
    322557, 52956, 13658, 228341, 210952, 211660, 72858, 108391, 330276, 163911, 123593, 111421,
    67381, 3935, 69463, 68616, 344048, 340938, 46339, 163116, 319437, 178099, 212175, 71795,
    312178, 50488, 200215, 108937, 293513, 337849, 2941, 161922, 201135, 261201, 14051, 326892,
    261275, 270108, 82452, 101890, 142978, 108978, 103759, 266949, 97486, 344032, 71185, 103611,
    158473, 71252, 161551, 39957, 170160, 198200, 71299, 201029, 211846, 344272, 36299, 163132,
    343402, 82984, 64187, 117980, 71902, 200277, 163403, 54491, 201167, 170179, 16439, 272826,
    370670, 147387, 158645, 31069, 223641, 130232, 80880, 109751, 258503, 116454, 15593, 220430,
    294872, 164671, 218411, 273231, 44324, 344095, 85138, 187819, 369544, 143584, 229847, 132425,
    38465, 153501, 200603, 206761, 208547, 226707, 250747, 206126, 109952, 201423, 252952, 137600,
    241082, 294975, 147563, 38520, 348153, 152053, 153004, 113537, 340064, 278249, 5202, 194362,
    3690, 104705, 163950, 71914, 195300, 272635, 236605, 315003, 217668, 136476, 320040, 291588,
    102075, 83320, 97850, 143309, 55739, 226680, 84666, 3116, 55814, 292947, 164588, 166296,
    311157, 164616, 170361, 241309, 137282, 65474, 212542, 164269, 72506, 290091, 310239, 41045,
    344117, 107228, 159344, 304828, 16987, 3262, 309089, 51012, 159416, 111609, 351649, 317462,
    45561, 304518, 132132, 267090, 286237, 270578, 309147, 159492, 335419, 132259, 190252, 3532,
    164673, 393428, 259412, 170999, 109944, 344188, 312755, 294938, 117180, 273579, 171033,
    372501, 211148, 123434, 226701, 132641, 85375, 208954, 206098, 65759, 304358, 104731, 382988,
    103855, 181170, 137675, 367116, 131533, 101514, 51245, 334914, 128975, 107582, 262279, 17753,
    247224, 377563, 168890, 107424, 316155, 73383, 56309, 50766, 96911, 281688, 300346, 181401,
    165886, 126184, 139469, 223012, 4280, 74491, 255934, 131970, 259268, 73685, 16809, 300644,
    72513, 53109, 180659, 15296, 255343, 140435, 73808, 250385, 338266, 84886, 188520, 51037,
    35738, 17079, 118113, 73892, 288362, 144155, 28642, 266813, 132309, 152729, 338277, 294884,
    233675, 83914, 262214, 144447, 139143, 137560, 131380, 287262, 383026, 143726, 138867, 3671,
    312451, 354454, 344860, 75074, 344879, 416455, 288966, 344918, 318204, 224744, 99040, 385496,
    344976, 219232, 383879, 344012, 224795, 385099, 114334, 338570, 345017, 419474, 346356,
    420502, 275149, 172520, 358407, 164994, 172562, 259824, 415837, 254181, 256848, 119647,
    251939, 196947, 177125, 387784, 315896, 254430, 7630, 210103, 432410, 393122, 58458, 267455,
    234352, 67965, 336167, 336180, 180076]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [252093, 358497, 154527, 280569, 418583, 332670, 172815, 68956, 412145, 224807, 177694, 88989,
    356071, 345290, 348107, 345321, 345337, 22100, 186134, 271877, 343542, 345344, 398958, 203196,
    326965, 423758, 347931, 347145, 166183, 363135, 317481, 259668, 264247, 328257, 225008,
    283700, 183835, 59198, 306799, 283738, 366038, 89557, 22583, 385664, 384006, 348246, 8377,
    413988, 368786, 23378, 248134, 353159, 23438, 334527, 387313, 155675, 276223, 318569, 342222,
    343270, 342229, 231992, 289435, 293365, 189005, 285884, 168089, 240165, 318639, 155951,
    345507, 179996, 367159, 195057, 417310, 257461, 276401, 394923, 367272, 375086, 184474,
    316512, 9216, 174192, 23710, 203714, 197148, 203741, 90844, 361830, 9335, 9416, 269314,
    345551, 297426, 358811, 289607, 318709, 411262, 23885, 345568, 331218, 345609, 336724, 111080,
    246275, 47708, 345635, 384117, 99782, 91214, 297540, 409233, 307519, 33716, 307593, 345653,
    405598, 193233, 403613, 363865, 392768, 77150, 121548, 424469, 160126, 174588, 348335, 156538,
    403619, 121665, 384208, 91589, 359483, 257717, 363381, 363410, 363437, 400818, 384291, 361988,
    232711, 269393, 234677, 216550, 281311, 342729, 229240, 370365, 345689, 280048, 221885,
    408004, 429601, 242664, 403095, 424519, 292042, 397345, 25096, 134706, 227627, 314532, 345756,
    252355, 345763, 345788, 299934, 326589, 374491, 226038, 25273, 319041, 314658, 366805, 334152,
    345941, 176700, 277420, 363645, 175240, 384388, 345962, 314683, 384415, 315536, 141754,
    384421, 346009, 176725, 34058, 321941, 425636, 271259, 416206, 366957, 379383, 52361, 239206,
    217115, 329381, 321973, 330727, 353579, 327047, 175392, 279073, 279103, 408356, 204895,
    277586, 208432, 100396, 239314, 148953, 135866, 337967, 417394, 384499, 422508, 308688, 52511,
    281363, 175535, 277710, 386049, 93704, 384522, 394194, 26281, 217345, 210678, 157496, 356693,
    415646, 279154, 136092, 375693, 392046, 26505, 122985, 37490, 240394, 157592, 26561, 425671,
    227802]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 93951, 100653, 105, 37536, 9954, 100632, 43589, 280292, 252741, 93932, 293762, 10036,
    78861, 129708, 108735, 34518, 69803, 34656, 150257, 10230, 49228, 70001, 38887, 48163, 161799,
    69870, 10003, 199422, 42540, 43623, 27300, 38869, 64038, 106965, 189120, 94062, 112121, 70267,
    12102, 303752, 107829, 10473, 150245, 486, 195795, 64468, 34419, 107780, 43645, 303816,
    157986, 300220, 26939, 26849, 180223, 205493, 124537, 104411, 303891, 285, 79378, 229272,
    303877, 10736, 42640, 189512, 39504, 196106, 12010, 150899, 28569, 198628, 294002, 199239,
    12334, 123186, 11828, 44077, 205839, 72786, 266641, 260851, 179351, 169611, 344104, 384884,
    408606, 198571, 304246, 242166, 374443, 286262, 247135, 126015, 97153, 73982, 82778, 189941,
    108358, 12194, 35056, 49886, 39134, 294020, 1361, 43915, 293904, 125703, 260868, 101085,
    158125, 43922, 95256, 68517, 28544, 123217, 12065, 158973, 116183, 29543, 250061, 12804, 2600,
    101162, 327164, 286959, 222617, 28868, 113026, 294223, 201658, 261181, 82145, 378807, 17760,
    46365, 2914, 71394, 188444, 112719, 53077, 188348, 300464, 304469, 229076, 243910, 15258,
    16879, 68716, 166345, 273437, 239896, 304812, 343860, 105590, 310508, 55145, 130983, 4560,
    130994, 4632, 105678, 17035, 64228, 167226, 55974, 98104, 344170, 181095, 218144, 98339,
    143650, 131469, 200752, 5647, 241453, 350925, 170613, 384567, 228637, 296505, 365921, 425841,
    108112, 8109, 8886, 192747, 370071, 412265, 411963, 317401, 307334, 297321, 99713, 307398,
    24354, 232485, 307772, 386610]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [149, 157790, 38795, 193316, 412, 327115, 94318, 458, 70214, 355, 222246, 34395, 269869, 338032,
    150950, 11166, 12152, 41100, 310732, 115747, 71518, 101005, 1264, 226563, 408414, 2659,
    127429, 97505, 223594, 226648, 195874, 117776, 31349, 346554, 291688, 3586, 320940, 154948,
    235187, 418981, 343753, 99966]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [149, 157790, 27179, 157737, 94318, 205386, 412, 458, 104286, 26689, 70214, 355, 49151, 44554,
    34395, 269869, 664, 338032, 222498, 364380, 226563, 197501, 41100, 71518, 12152, 70857,
    127429, 97505, 30891, 166313, 117776, 31349, 346554, 83704, 291688, 166048, 85097, 3590,
    306176, 316356, 320940, 355087, 184276]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [69646, 149, 157790, 27179, 38795, 157737, 69335, 43712, 458, 104286, 269869, 100668, 70214,
    66783, 48236, 355, 338032, 11166, 2886, 70849, 163968, 189145, 2659, 127429, 223594, 226648,
    117776, 209627, 211009, 206021, 346554, 338193, 384613, 320940, 381361]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [48817, 69646, 193316, 69335, 327115, 94318, 38795, 269869, 458, 70214, 226509, 198452, 222246,
    355, 270731, 310732, 35921, 150950, 180322, 61771, 2886, 211009, 41100, 101005, 1264, 272419,
    70849, 64940, 70645, 64395, 163968, 408414, 97505, 223594, 226629, 226648, 126225, 185992,
    291688, 17563, 18125, 363955, 338193, 66638, 275087, 320940, 278345, 231951, 343753]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [53383, 93951, 26689, 100653, 100632, 34395, 157737, 280292, 48163, 10036, 149, 78866, 38844,
    252741, 10172, 37676, 108734, 100734, 78861, 66902, 157790, 10230, 241183, 49228, 49240,
    314898, 94048, 64038, 150245, 107780, 27179, 128466, 42540, 49314, 161799, 104048, 140003,
    285, 129710, 412, 106965, 44554, 10331, 34656, 69803, 34518, 277818, 10473, 199422, 103111,
    27308, 139304, 300220, 38887, 486, 289952, 70267, 37889, 205493, 12010, 150503, 199679, 26939,
    312790, 112121, 34612, 104286, 303891, 330146, 303057, 79378, 103196, 124537, 104411, 94897,
    94146, 303877, 180223, 79603, 11481, 303816, 338032, 351558, 53809, 37603, 188393, 28569,
    53673, 49151, 180315, 10736, 70589, 136331, 147420, 28258, 266641, 12065, 286170, 27695,
    68477, 1346, 12209, 70937, 79718, 125632, 12334, 70513, 28178, 95150, 45380, 150899, 123217,
    70849, 198628, 101624, 151050, 409991, 384884, 149008, 206799, 95468, 103491, 100899, 12194,
    39134, 294020, 196106, 123186, 11039, 11828, 68525, 5306, 158924, 260851, 111857, 129918,
    49651, 12804, 163099, 272727, 286959, 127429, 28868, 201625, 243713, 169686, 229444, 187683,
    408606, 189328, 116379, 188444, 50088, 346190, 101855, 158619, 129342, 103740, 80851, 374443,
    239896, 221216, 131054, 166048, 181095, 85097, 131191, 252924, 346079, 97047, 331421, 101500,
    3590, 346803, 85503, 62067, 294002, 64866, 52858, 49613, 229068, 158100, 95256, 72786, 280388,
    269913, 163790, 3719, 104801, 29560, 101162, 2659, 54344, 197392, 261181, 17760, 186913,
    46365, 242166, 109543, 107374, 136494, 304067, 35672, 291345, 55700, 242315, 277966, 239638,
    229491, 304426, 143339, 300464, 320665, 131937, 4160, 187799, 117776, 273437, 247135, 130917,
    304812, 105588, 206021, 137432, 4632, 64228, 346554, 29041, 167226, 4809, 179558, 212757,
    131112, 178169, 360541, 85206, 31718, 293687, 322371, 320732, 140543, 218144, 170566, 84127,
    143650, 250585, 170580, 84168, 85561, 368477, 228637, 313613, 293701, 384613, 124131, 320940,
    414194, 396148, 417927, 338650, 88577, 306531, 384650, 306605, 328195, 367134, 260142, 264301,
    418981, 355087, 173987, 184276, 370071, 412577, 155767, 347543, 334120, 375559, 317401,
    347656, 207643, 271913, 307406, 396568, 225443, 197184, 307702, 319077, 135429, 135510,
    356645, 373389, 204979, 239334, 359544, 302925, 359745, 314829, 227753, 308819, 308844,
    169163]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 35, 93969, 150257, 37536, 43589, 205386, 43623, 458, 105, 69870, 157986, 94318, 229272,
    11794, 312822, 70214, 195795, 70001, 664, 222498, 189514, 12102, 64490, 79003, 43185, 71518,
    12152, 44077, 28544, 327164, 344104, 97505, 71773, 30891, 82145, 198571, 15258, 197501, 55974,
    132708, 73982, 105829, 131469, 107565, 306176, 316356, 296505, 411963, 384816]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 78782, 93969, 37536, 43589, 66783, 293783, 205386, 10417, 365071, 94318, 142056, 11794,
    312822, 70001, 11241, 229272, 222498, 293999, 48478, 126931, 193443, 308885, 198324, 64490,
    79003, 79008, 664, 312131, 10756, 150800, 266658, 908, 189728, 101345, 43185, 153314, 1264,
    95330, 129992, 49932, 66980, 71773, 371549, 116385, 14482, 369581, 67544, 30213, 132194,
    320719, 221438, 309208, 36745, 362005, 132708, 41294, 73982, 105829, 131469, 88113, 306176,
    338456, 154678, 352864, 314231, 373168, 347686, 382388, 347827, 91675]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 93969, 78782, 37536, 205386, 43712, 69870, 10417, 94318, 48236, 157986, 312822, 126931,
    69646, 66783, 193443, 195795, 664, 908, 298944, 49932, 180357, 43185, 53948, 71518, 150800,
    52867, 28685, 74298, 71773, 371549, 15258, 243931, 132194, 320719, 221438, 105829, 74216,
    88113, 306176, 338456, 338908, 334093, 114731, 9868, 347827]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 69335, 150257, 37536, 43589, 69646, 43623, 105, 38869, 43712, 229272, 157986, 48236,
    69870, 908, 189514, 66783, 44077, 180357, 344104, 43185, 126015, 70001, 53948, 150800, 42640,
    43922, 250061, 2600, 327164, 71773, 2886, 108424, 15258, 4560, 55974, 344170, 82712, 97153,
    338193, 296505, 313730, 365921, 8109, 411963, 9868]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [37536, 93969, 100632, 66783, 157737, 69646, 48163, 252741, 10172, 69335, 109169, 94401, 270,
    100732, 300220, 10230, 37603, 42540, 107780, 277818, 69870, 48236, 10331, 129708, 34656,
    140003, 139304, 10417, 27308, 43712, 103111, 486, 189120, 94897, 199679, 43708, 107829, 26868,
    157986, 103212, 161316, 42762, 111563, 53620, 289952, 70267, 104411, 157977, 45360, 247078,
    284612, 34905, 45754, 908, 944, 104286, 10736, 43635, 196106, 12065, 49149, 10700, 11481,
    68481, 260868, 250119, 53948, 70600, 67000, 49651, 112369, 79718, 123186, 12010, 28685,
    188393, 123217, 271379, 38085, 161411, 27936, 70513, 158124, 3719, 70676, 70780, 64866, 49613,
    147416, 150978, 161525, 70731, 129916, 320466, 200132, 180357, 187683, 189328, 151205, 288177,
    242166, 351894, 72001, 322009, 116016, 14239, 123640, 229491, 131054, 212386, 273542, 103491,
    103285, 35873, 125632, 35242, 52867, 95256, 68525, 63706, 163898, 70849, 206314, 158496,
    74296, 252853, 13900, 2179, 2886, 13101, 109533, 112719, 50557, 39781, 46097, 80851, 35672,
    277966, 72131, 317658, 137250, 131937, 15258, 115115, 209627, 377568, 346554, 196631, 312977,
    138836, 178169, 15849, 360541, 181144, 252924, 17371, 346079, 84017, 211037, 117877, 16108,
    50305, 98339, 18125, 363955, 141021, 128944, 338193, 158878, 248071, 131505, 74216, 62067,
    28121, 293876, 340035, 261314, 229438, 104821, 101299, 49165, 163997, 179338, 2659, 28868,
    362080, 199841, 54399, 248217, 116379, 243758, 104914, 151500, 279900, 291349, 55700, 125825,
    240580, 149192, 300118, 190118, 143365, 97911, 84688, 273413, 55037, 108424, 255417, 105507,
    107477, 40324, 187799, 130917, 5459, 140452, 304511, 126015, 300531, 200425, 206021, 170930,
    206042, 67518, 38052, 179558, 267110, 131098, 132194, 304565, 221109, 62360, 131191, 85206,
    109896, 267138, 56130, 166438, 229860, 171092, 125424, 140543, 137620, 69248, 30499, 132766,
    228067, 85546, 278268, 416411, 228637, 313613, 341742, 384613, 338468, 312016, 414187, 414194,
    383893, 384900, 75636, 415883, 21468, 387164, 21626, 367770, 363042, 364240, 321717, 345265,
    398919, 326756, 390919, 306605, 207482, 328168, 318431, 328195, 203154, 22230, 224982, 371202,
    186182, 159929, 347964, 99265, 356772, 384970, 8109, 264301, 59671, 210313, 370071, 215676,
    334093, 102819, 319824, 410456, 207643, 68050, 290532, 187386, 346156, 197184, 346165, 307675,
    225583, 307702, 114731, 405199, 384197, 9799, 340367, 60678, 9868, 315640, 42146, 342749,
    371535, 176663, 52253, 176674, 401789, 319077, 149775, 426564, 135429, 308549, 235982, 25944,
    342987, 373389, 402356, 291464, 388895, 207893, 141846, 277643, 419560, 389698, 163009,
    337108, 314801, 26369, 38737, 163032, 227753, 26465]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 93951, 100653, 100668, 108734, 64038, 149, 128466, 10210, 94062, 43623, 111816, 34518,
    293762, 78861, 314898, 49228, 106965, 34560, 10473, 169501, 34612, 10036, 69803, 239558,
    189512, 38795, 37645, 312790, 199422, 26939, 26849, 193350, 338032, 42640, 53773, 79378,
    112131, 49562, 64468, 107809, 70001, 303877, 270731, 303816, 229272, 45380, 161799, 136331,
    28178, 43922, 44077, 72786, 260851, 344104, 130983, 212343, 143650, 95468, 80337, 12194,
    39504, 39134, 150800, 300573, 196131, 36002, 150899, 226554, 151035, 38120, 5306, 124537,
    180315, 163968, 327164, 272727, 189145, 222617, 186913, 71394, 240964, 164213, 322727, 14960,
    212321, 226648, 143339, 300464, 131929, 102144, 243910, 286262, 273437, 4560, 137432, 130994,
    4632, 167226, 364408, 344170, 300708, 139167, 97153, 250585, 62017, 330197, 293701, 124131,
    296505, 320940, 183165, 260142, 317184, 264551, 59768, 347656, 24378, 307772, 204378, 259552,
    319890, 47908, 128424, 363578, 249376, 368204, 238831, 129078, 168858, 234794, 298474, 61463,
    359544, 148619, 308770, 129652, 378730]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [166778, 78782, 93951, 48451, 26689, 100653, 10210, 44554, 49228, 280292, 149, 314898, 37676,
    108734, 64038, 34518, 78861, 128466, 139833, 94048, 106965, 94368, 66902, 10473, 235432,
    205386, 69803, 199422, 239558, 26939, 312790, 49314, 142056, 136331, 150800, 111826, 26849,
    27179, 34612, 303816, 338032, 12194, 94146, 281595, 112131, 49445, 45380, 28258, 312822,
    330146, 71394, 65689, 362005, 303877, 79603, 103196, 70589, 39506, 28178, 125788, 5306,
    104618, 124537, 136494, 242315, 130983, 110302, 3590, 95468, 39134, 70966, 150831, 150899,
    80412, 72786, 61813, 269913, 28569, 80432, 180315, 272727, 222617, 200994, 243713, 71773,
    247098, 169686, 17760, 186913, 116385, 346190, 240964, 107374, 81480, 164213, 103740, 12586,
    239638, 180936, 212321, 105424, 279628, 279914, 143339, 102144, 46948, 43185, 273437, 137432,
    167226, 4809, 253994, 31718, 322371, 206799, 54707, 250585, 105829, 85503, 85525, 153065,
    88113, 293701, 338456, 124131, 296505, 320940, 183165, 260142, 376609, 340230, 59768, 412265,
    347656, 384817, 347686, 396568, 382388, 204378, 347827, 368204, 298466, 387061, 351495,
    100411, 239334, 233377, 298846, 169163]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [63951, 166778, 63085, 34401, 48451, 37520, 98, 149, 157770, 49519, 34518, 314898, 142056,
    37645, 52570, 94368, 106965, 123061, 168405, 189512, 235432, 49248, 205380, 222480, 103150,
    38795, 26849, 193350, 37809, 664, 312790, 107809, 34612, 115467, 49445, 136331, 150800,
    111826, 139900, 303816, 400347, 272033, 53756, 187042, 385135, 380997, 136494, 29057, 79603,
    272082, 123180, 39506, 63201, 53773, 66492, 371559, 73107, 206615, 230054, 405266, 362005,
    199952, 70937, 28178, 70540, 80412, 208763, 80432, 81163, 163968, 81859, 223207, 280461,
    163389, 30891, 159091, 240964, 322582, 130068, 12586, 362048, 82600, 105424, 279628, 102144,
    46948, 65165, 43185, 117032, 212343, 301994, 85068, 43282, 30289, 229976, 343872, 253994,
    322371, 85503, 293701, 58067, 320940, 231531, 172885, 341814, 264034, 340843, 51506, 376609,
    192445, 192489, 357636, 260384, 187350, 384817, 60444, 240653, 375773, 368204, 238831, 387061,
    351495, 351513, 100411, 61463, 277738, 122857, 148619, 169163]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63951, 10003, 78783, 48451, 100653, 37520, 10210, 52610, 37676, 34518, 111816, 78861, 37645,
    100668, 128466, 64038, 94368, 136208, 139833, 123061, 45736, 43623, 205380, 69803, 208658,
    94062, 10036, 226509, 189512, 193350, 199422, 34873, 279877, 229272, 38795, 34447, 26849,
    115467, 28535, 53756, 150589, 103150, 248804, 49562, 161799, 242123, 303816, 64579, 150800,
    107809, 53773, 30844, 147864, 199952, 64468, 79378, 303877, 281595, 240718, 95242, 95390,
    163773, 187042, 111894, 72893, 140275, 206615, 344170, 153347, 98157, 362011, 108358, 294002,
    1361, 35921, 28178, 300573, 62107, 95278, 151035, 208763, 38120, 80432, 28446, 124537, 180315,
    254911, 180809, 189145, 223207, 72896, 159091, 169686, 50057, 104897, 62228, 346190, 13154,
    105424, 83470, 123769, 46948, 286262, 111594, 130983, 4560, 212343, 325047, 14546, 29057,
    200567, 85064, 301853, 162359, 62400, 322371, 240435, 97073, 206797, 208226, 233812, 85415,
    97153, 117932, 16293, 158888, 74580, 66638, 330197, 183167, 278345, 384650, 340230, 314236,
    187350, 347656, 326189, 60444, 156410, 382388, 240649, 25002, 128424, 42305, 390686, 238831,
    92957, 221935, 409780, 233377, 148619, 277784]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [315669, 93951, 100653, 37536, 66783, 9954, 69646, 10003, 48817, 10036, 69335, 78861, 38795,
    42540, 49228, 49240, 94400, 161799, 38869, 34656, 69803, 129708, 108735, 128466, 94274, 34518,
    107780, 43623, 26849, 64038, 123061, 106965, 112121, 208658, 94062, 37645, 48236, 34560,
    10331, 42578, 43712, 199422, 70001, 43645, 157986, 247078, 199679, 26939, 43658, 340876,
    193350, 26868, 69870, 270731, 27726, 79603, 303816, 266380, 229272, 94705, 107829, 277866,
    10736, 235399, 64468, 100668, 42762, 109306, 103212, 150589, 944, 111563, 327115, 70267,
    79378, 34905, 27466, 107809, 158207, 35921, 80102, 226509, 124537, 180315, 268235, 196106,
    79941, 95278, 61813, 189512, 12010, 43922, 188393, 12065, 49651, 223594, 243758, 108358,
    38085, 80081, 242857, 199239, 101085, 28685, 44077, 12025, 112569, 72786, 158296, 271379,
    129916, 67375, 2886, 273542, 206797, 199952, 44737, 300573, 180322, 196131, 229069, 68525,
    150978, 28258, 151035, 38120, 79973, 74273, 39632, 64940, 169235, 180809, 280884, 286201,
    104821, 250650, 344104, 201625, 169194, 159091, 408606, 2256, 151205, 288177, 112719, 242166,
    81425, 329629, 300083, 54515, 236405, 272641, 103694, 14239, 12488, 277966, 294100, 73105,
    56296, 280378, 188348, 105507, 15258, 286262, 247135, 126001, 211009, 130983, 212343, 206042,
    98104, 212386, 300708, 31606, 301853, 123806, 249785, 153447, 233947, 17371, 65260, 179104,
    331421, 147864, 211037, 103836, 132663, 208226, 261873, 50304, 18125, 97153, 338193, 45607,
    189941, 1361, 11166, 42640, 27936, 95242, 63706, 272342, 163898, 161525, 260897, 70645,
    158973, 200132, 222617, 223207, 255524, 113026, 54344, 2179, 62228, 44198, 50529, 104914,
    346190, 35637, 223277, 151522, 40747, 54933, 31045, 322727, 130064, 55700, 143128, 164238,
    164243, 81569, 137029, 14960, 317658, 304101, 240580, 65368, 211962, 128897, 147743, 226648,
    300464, 190118, 112481, 97911, 84688, 131929, 273413, 241258, 123769, 255417, 280829, 304482,
    159280, 363928, 65161, 16879, 316717, 126225, 31287, 144059, 105588, 3246, 206017, 4560,
    325047, 335643, 149277, 167226, 14546, 28637, 67518, 168650, 312977, 344170, 164357, 256099,
    138836, 132352, 109896, 267138, 171011, 212637, 177448, 62400, 229860, 186034, 144368, 178395,
    171092, 322371, 226540, 84031, 17483, 240435, 97073, 30382, 322811, 16108, 98339, 85415,
    363955, 143650, 131469, 62017, 200752, 5647, 66638, 84334, 330197, 159791, 214432, 166124,
    383893, 278345, 251816, 88537, 183319, 365921, 425841, 345265, 384650, 398919, 88994, 412546,
    410254, 7957, 8109, 376779, 359849, 155735, 59768, 281483, 314236, 411963, 291981, 307386,
    166637, 326189, 328958, 346156, 393356, 174431, 60444, 337330, 24087, 429776, 99891, 24354,
    232485, 24378, 47800, 9799, 307831, 259552, 315640, 42146, 403782, 134582, 128424, 42305,
    363578, 238831, 219867, 388823, 342828, 357095, 265726, 350082, 234794, 290712, 92957, 135429,
    412482, 428892, 25944, 342979, 373389, 234881, 399543, 226232, 343109, 429634]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 105, 293762, 150257, 10230, 48163, 78948, 269869, 43589, 303752, 27300, 198452, 310732,
    222246, 100793, 93932, 285, 193316, 227, 270, 355, 70849, 34447, 95256, 205839, 61771, 908,
    10473, 294002, 39504, 49886, 161411, 70780, 12248, 260868, 150899, 189545, 272419, 28544,
    208763, 260851, 111894, 2600, 408414, 343933, 209080, 261181, 71394, 304246, 226629, 243910,
    68716, 374443, 273437, 310508, 130994, 131113, 85835, 363971, 85533, 228637, 275087, 187239,
    177113, 343753, 207599, 386610]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 35, 105, 157737, 293762, 252741, 10230, 48163, 100632, 43589, 93932, 27300, 260795, 104286,
    112131, 205839, 161411, 150899, 70849, 260851, 303891, 169611, 85561, 10473, 303877, 39504,
    35056, 39126, 70780, 260868, 52867, 95256, 28544, 2659, 261181, 187683, 186913, 71394, 304246,
    50557, 243910, 68716, 374443, 273437, 304511, 310508, 68729, 130994, 4632, 170930, 346554,
    132194, 150117, 170613, 228637, 384613, 187239, 381361, 109075, 108112, 69578, 271913, 427646,
    307772]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63951, 48461, 37520, 157737, 100632, 78783, 48163, 37603, 243484, 136208, 45736, 100793,
    205427, 115374, 94376, 260799, 34447, 27300, 104286, 248804, 157977, 150565, 53773, 270, 1834,
    70849, 282347, 64579, 70780, 49613, 158124, 67000, 293876, 163773, 169580, 908, 206314,
    111894, 142284, 206615, 300220, 11481, 294002, 29256, 45223, 35834, 39504, 261031, 28535,
    260868, 70619, 208763, 12162, 3719, 129760, 280990, 261314, 72893, 222828, 201642, 50557,
    253550, 46948, 243910, 117709, 66570, 68716, 115115, 200484, 170930, 346554, 98157, 15731,
    362011, 310274, 158878, 341727, 228637, 187239, 338828, 328195, 192415, 215676, 187350,
    293621, 234554, 146878]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 157737, 78783, 26636, 93971, 93932, 243484, 10207, 100793, 205427, 43589, 34447, 136208,
    260795, 94376, 310732, 269869, 78948, 912, 270368, 53773, 227, 270, 355, 125665, 908, 70780,
    12248, 158125, 1834, 50557, 117709, 193316, 29256, 39504, 35056, 261031, 28535, 52867, 36002,
    198147, 189545, 293876, 70619, 272419, 208763, 48618, 12162, 104103, 44805, 163773, 1238,
    280990, 408414, 343933, 362094, 222828, 209080, 209510, 151505, 129337, 46097, 253550, 277884,
    102087, 226629, 198698, 46948, 105533, 243910, 66570, 68716, 200484, 131113, 144170, 15731,
    31617, 43282, 85835, 363971, 85533, 341727, 338490, 315395, 192415, 184313, 207599, 419328,
    336862, 385475, 45090, 238854]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [49200, 166778, 78782, 34368, 34401, 66783, 69659, 93969, 149, 94318, 260663, 188, 27266,
    314898, 129139, 49228, 37603, 94401, 94376, 103100, 10172, 311023, 78989, 128483, 205386,
    79085, 129710, 125509, 300220, 125120, 37676, 108734, 100734, 43708, 53447, 106965, 69907,
    123099, 49277, 26868, 247940, 277818, 34604, 128573, 772, 69903, 27308, 272231, 161316,
    139304, 34612, 140003, 69751, 53430, 142056, 103111, 94146, 205493, 282355, 163067, 281612,
    346688, 289952, 335509, 150503, 365063, 312822, 49151, 161350, 111826, 27597, 303041, 346685,
    266428, 303816, 247957, 311064, 11459, 139900, 94897, 179935, 285672, 303106, 193443, 298944,
    10700, 28304, 377863, 103150, 79451, 136331, 11532, 250119, 52858, 28178, 27667, 908, 161812,
    27730, 11377, 11481, 293816, 281552, 35242, 189522, 293976, 189120, 10736, 10588, 79683,
    150800, 125664, 150817, 123186, 49613, 64866, 287236, 67002, 70731, 123217, 39506, 35950,
    3719, 103491, 1398, 70966, 52867, 45380, 269913, 176014, 280357, 125634, 147416, 35873,
    161421, 79718, 112569, 150912, 185753, 163773, 139025, 35203, 70513, 70540, 49932, 48919,
    104103, 158419, 112369, 249742, 38018, 128821, 97607, 158619, 151529, 301833, 35672, 11495,
    1821, 28795, 226764, 67364, 331651, 158321, 279342, 158530, 2820, 82076, 189328, 72962,
    116385, 187107, 209539, 43086, 312850, 322009, 229362, 270108, 80851, 291590, 12586, 72131,
    11697, 61734, 81163, 42900, 101156, 13712, 67381, 200994, 28868, 252853, 280461, 163389,
    312186, 247098, 206489, 240970, 82338, 351894, 40110, 169747, 169774, 279900, 294082, 168548,
    170735, 95932, 103740, 130068, 143120, 73107, 125825, 304090, 1319, 104801, 29532, 193673,
    29560, 320633, 28940, 169673, 50057, 115011, 117980, 196078, 40075, 236590, 294491, 50557,
    128851, 236451, 46097, 304288, 127828, 243814, 16471, 36441, 14351, 282558, 123739, 17930,
    302627, 250442, 83362, 211996, 249765, 317684, 140408, 84702, 193758, 40940, 212555, 43185,
    14482, 50995, 31467, 229585, 211130, 236274, 67564, 229976, 143586, 85198, 65689, 362005,
    96046, 152867, 132423, 346079, 31718, 226707, 341047, 194324, 116589, 141021, 131380, 346803,
    85503, 346714, 151292, 82030, 130503, 195694, 127841, 212204, 181323, 290827, 233732, 36465,
    131724, 190032, 221388, 14436, 117639, 190094, 212283, 143263, 31225, 181675, 279352, 229922,
    143349, 16721, 319477, 338249, 72457, 3164, 300132, 102144, 117681, 195877, 105507, 137282,
    110162, 65165, 322774, 310239, 194194, 346766, 117776, 4415, 285753, 248968, 239726, 304511,
    3260, 132083, 4664, 255948, 73859, 163247, 73892, 218057, 108077, 346552, 196235, 67518,
    98094, 164321, 45561, 220430, 294858, 98118, 164671, 109033, 153367, 152754, 149290, 151984,
    3532, 209343, 14565, 255004, 14604, 49019, 343872, 233807, 252924, 372501, 253994, 140976,
    326370, 109952, 244173, 137620, 124780, 18125, 96093, 223476, 5043, 248071, 228071, 131505,
    346828, 128975, 337381, 140577, 62067, 39619, 48287, 229444, 29693, 136739, 97670, 294752,
    143886, 107403, 15146, 113140, 73366, 160989, 300118, 194182, 143365, 222954, 3116, 181411,
    170854, 17964, 74491, 164616, 117738, 48643, 188480, 281048, 111594, 16987, 132053, 400136,
    338266, 117830, 73924, 167220, 196631, 429393, 304565, 304902, 198760, 17460, 181156, 363955,
    5035, 158878, 200719, 5646, 20696, 346857, 401202, 306048, 396143, 330047, 87865, 346873,
    338373, 338392, 191604, 127990, 306126, 312426, 416049, 352596, 414172, 312451, 341676,
    318140, 153891, 291094, 315852, 119156]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [88113, 274972, 384567, 313613, 154036, 344893, 346899, 288997, 293701, 88178, 338456, 385496,
    253262, 278331, 75376, 419474, 306329, 317183, 372903, 251920, 346969, 387164, 306417, 21613,
    283561, 336196, 356009, 280556, 281180, 364244, 328052, 382049, 183543, 68956, 289160, 245593,
    177149, 347101, 369874, 192252, 318427, 192364, 371202, 347145, 371437, 75771, 347162, 376609,
    306740, 159929, 413538, 125063, 275787, 347241, 338987, 22424, 41851, 129577, 278481, 8210,
    330514, 399010, 120330, 199073, 173478, 120392, 385728, 423307, 361969, 215210, 428263, 89824,
    347305, 302053, 89903, 379578, 367143, 76360, 306955, 22891, 311897, 173636, 381088, 366184,
    173657, 90145, 110944, 342016, 307008, 22940, 428759, 347404, 416948, 173784, 51640, 160009,
    90359, 257378, 292751, 358635, 177168, 413293, 347494, 8740, 8756, 413565, 413684, 8910,
    347529, 192779, 353252, 375731, 347551, 307223, 347580, 318639, 347585, 197369, 347610,
    345482, 219499, 314252, 347647, 177215, 370161, 380887, 90789, 380056, 316512, 361809, 23696,
    291967, 347656, 215838, 177777, 203784, 9354, 207643, 320383, 189056, 156172, 165366, 373168,
    411262, 373871, 312575, 347686, 345609, 23978, 121202, 257594, 384113, 404978, 423410, 225443,
    197184, 193147, 307622, 382388, 403613, 340613, 347721, 307702, 307735, 68117, 347767, 77248,
    347827, 91675, 385852, 91818, 391970, 342532, 302414, 301286, 424956, 232670, 128402, 342569,
    134337, 385914, 412395, 342585, 324589, 342607, 174892, 225865, 240653, 277041, 384305,
    403083, 25012, 129427, 280266, 277094, 342761, 42280, 290666, 388990, 284331, 321920, 259947,
    299913, 238746, 363593, 324654, 368204, 258031, 60832, 45106, 160378, 319014, 378273, 317251,
    359071, 366707, 284407, 61050, 333425, 100238, 420221, 277420, 385999, 277424, 384388, 345994,
    319077, 34018, 135429, 108226, 100309, 34071, 168276, 287425, 366941, 363711, 387061, 289894,
    351491, 308628, 397439, 207893, 52445, 430261, 430253, 204895, 370621, 100411, 303612, 419560,
    343103, 417394, 326338, 208010, 150233, 61463, 100509, 379402, 357685, 34285, 314801, 302925,
    234975, 279154, 37458, 142701, 429655, 136153, 392046, 142025, 78668, 205323]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [114800, 157737, 111295, 266306, 26689, 48163, 34497, 100632, 10230, 69710, 34518, 252741,
    66902, 101045, 42677, 48232, 148655, 10473, 10432, 94465, 486, 44554, 78847, 280292, 49240,
    163747, 312790, 79144, 10331, 69803, 26853, 49308, 94072, 100760, 239558, 94048, 46016, 68244,
    280772, 412, 95446, 330953, 291327, 107919, 293999, 827, 94850, 94531, 150728, 300278, 49127,
    217, 293781, 320560, 104298, 211434, 109307, 222526, 28368, 48485, 49288, 103173, 100899,
    282188, 290991, 28091, 108810, 28699, 235417, 185738, 112131, 49445, 338032, 37704, 158140,
    280388, 126931, 272299, 39489, 312803, 70589, 112272, 53844, 310441, 12002, 112330, 28569,
    260851, 112203, 252760, 664, 317025, 5306, 104618, 28273, 49651, 45275, 38896, 11241, 79603,
    312131, 103196, 10756, 35053, 39134, 321885, 95150, 70562, 44105, 169234, 163099, 50424,
    368866, 10807, 95468, 68477, 71516, 1361, 12230, 1181, 95330, 129992, 229068, 68525, 44796,
    125181, 222597, 71254, 189728, 29665, 107374, 129342, 242315, 277966, 229491, 105213, 35027,
    53837, 11039, 112315, 63706, 161337, 1652, 266641, 163790, 176859, 101299, 49165, 320466,
    189294, 127429, 198200, 116264, 71773, 311540, 68666, 116313, 82112, 408606, 13059, 2941,
    12453, 14051, 81404, 3017, 351644, 170179, 71969, 140159, 280089, 73082, 223641, 80880,
    109751, 159156, 84406, 405707, 309007, 212215, 304426, 241309, 153314, 250385, 179558, 31541,
    267090, 270578, 82695, 218411, 36629, 301994, 271617, 221438, 31643, 131191, 360541, 85206,
    294948, 200603, 331711, 132641, 208547, 209710, 320732, 84123, 110344, 143650, 250585, 84168,
    63507, 16362, 67628, 12194, 12301, 12334, 48903, 12017, 2294, 125788, 42872, 12804, 200132,
    54139, 71299, 62214, 201029, 101345, 54408, 360449, 163132, 17760, 81362, 71870, 300426,
    201135, 54166, 35657, 169950, 149008, 164213, 291345, 101890, 16456, 300442, 254958, 14400,
    44891, 153139, 341119, 72350, 166834, 170810, 190096, 273080, 107424, 180958, 243866, 273403,
    112789, 55814, 131937, 241259, 221205, 131957, 193617, 278170, 16809, 72513, 115102, 187799,
    127114, 84861, 243931, 137432, 188520, 111609, 250510, 322216, 15593, 40368, 144155, 286237,
    309147, 344250, 312997, 273231, 113399, 261425, 312214, 319518, 178169, 144293, 181144,
    322635, 294938, 123434, 105801, 241076, 105168, 181170, 3590, 235504, 348153, 85546, 340803,
    31922, 5147, 74581, 75099, 309792, 154108, 384613, 7169, 224744, 320940, 379943, 296569,
    296589, 154380, 220649, 44435, 58458, 267455, 358448, 67965, 336167, 306437, 384951, 338806,
    33084, 260142, 22274, 173257, 225008, 299694, 8175, 259331, 384006, 8377, 348454, 173516,
    348479, 318483, 76334, 392606, 370071, 234535, 177229, 276604, 318771, 33716, 318828, 24096,
    216271, 114741, 363437, 156675, 236268, 106688, 77621, 134254, 77664, 284269, 232685, 111102,
    134357, 403040, 91926, 329180, 413927, 134544, 216695, 47946, 216729, 232812, 219850, 277159,
    246711, 78283, 279728, 308342, 234745, 234797, 52319, 366836, 93032, 346024, 135499, 373389,
    149826, 239334, 161201, 422523, 66271, 175535, 136020, 324976, 298846, 129652, 37490, 373483,
    425671, 308819, 308844, 169163]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 53383, 93951, 81, 93932, 63128, 34395, 26654, 78861, 27060, 10417, 100653, 104048, 42540,
    43712, 161218, 229282, 53809, 107780, 169517, 301759, 178919, 78798, 78866, 157885, 27105,
    46045, 285, 26847, 48203, 107197, 124537, 235276, 199422, 272042, 44593, 158372, 268251,
    198628, 27450, 27695, 229408, 151083, 38465, 48478, 68232, 308885, 272305, 208132, 112496,
    254480, 97335, 150853, 66980, 129918, 229438, 344032, 228341, 197392, 36299, 346190, 201167,
    299487, 143339, 229076, 374443, 83586, 41102, 152617, 83704, 198172, 370721, 309208, 187819,
    5116, 5241, 344879, 346926, 394126, 298498, 204979, 122862, 423907, 227753]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [93951, 26654, 93932, 27060, 63085, 64501, 78866, 26994, 303682, 260749, 157885, 34473, 299044,
    48478, 178919, 199386, 112091, 208652, 107780, 27091, 285, 26847, 303752, 27105, 70107, 94978,
    272156, 319322, 39340, 53809, 301759, 193351, 222487, 402481, 268251, 79736, 39462, 11689,
    288041, 95529, 198476, 112163, 235424, 72042, 64490, 94201, 272042, 44593, 196130, 150755,
    373829, 13761, 151083, 151325, 315606, 30179, 282578, 308885, 272305, 208132, 112496, 70919,
    40537, 129926, 124592, 150853, 1447, 95245, 52883, 1786, 293893, 103389, 95554, 124623,
    129918, 95434, 317530, 109401, 11455, 229408, 229438, 2619, 327259, 170160, 112436, 48969,
    180829, 327300, 235542, 29819, 378079, 299487, 38366, 130481, 168912, 109003, 40195, 236756,
    302328, 356845, 110135, 341134, 279914, 116522, 3099, 279662, 4217, 66573, 374443, 83586,
    181466, 41102, 83704, 198172, 309167, 139123, 370721, 15793, 17472, 38520, 5116, 5241, 251719,
    346926, 58786, 58815, 53218, 89426, 173621, 328551, 76880, 371755, 44517, 121587, 204332,
    318863, 100077, 238650, 345689, 403831, 317220, 394126, 298498, 252668, 423907]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 48451, 69646, 93932, 104074, 98, 10417, 63085, 157770, 46045, 34955, 43712, 157885, 78798,
    340031, 299044, 270, 107197, 284632, 301759, 94201, 193351, 288041, 123111, 45204, 64490,
    178919, 199386, 222487, 27361, 115727, 129739, 303752, 272156, 95245, 157975, 39340, 235424,
    327259, 45360, 11689, 196130, 189538, 168477, 109401, 176930, 11455, 49774, 294665, 97239,
    26847, 308885, 272305, 272042, 40537, 129926, 1447, 80432, 95529, 229410, 48969, 82194,
    299487, 208258, 105424, 152387, 279662, 66573, 181466, 41102, 288362, 43282, 15793, 209357,
    132694, 212141, 5116, 170613, 231092, 88660, 256978, 58815, 225122, 76880, 369236, 60448,
    44517, 121587, 340367, 361170, 238650, 216707, 394126, 378098, 277730]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16, 93951, 69646, 34395, 63128, 81, 104074, 46045, 78861, 10417, 104048, 42540, 43712, 78866,
    161218, 107780, 229282, 107197, 169517, 157885, 27105, 123111, 78798, 26847, 129739, 158372,
    103759, 42762, 199503, 320577, 70998, 229408, 344032, 38465, 294665, 68232, 308885, 208132,
    112496, 254480, 1447, 27450, 229438, 322557, 71185, 228341, 351870, 180829, 346190, 327300,
    81480, 54968, 105424, 279914, 143339, 181401, 4217, 374443, 83586, 181466, 83704, 198172,
    187819, 41294, 128944, 340064, 194362, 327886, 344879, 251711, 346926, 53218, 76880, 60448,
    405598, 44517, 114731, 238650, 345689, 345756, 394126, 298474, 298498, 246896, 204979, 26281,
    227753]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 114800, 157737, 26689, 34497, 157770, 100632, 98, 38773, 63085, 199396, 37644, 252749,
    69808, 94201, 301759, 148655, 69803, 340031, 79019, 101045, 78843, 66902, 44554, 286008,
    42677, 26847, 94465, 412, 293781, 48232, 49308, 126931, 193351, 157885, 79045, 10432, 239558,
    49240, 79144, 178046, 235424, 101237, 53730, 108796, 280292, 199386, 27361, 124623, 70342,
    299044, 827, 299957, 222487, 94594, 49127, 107919, 112163, 39340, 64490, 68244, 293850, 97335,
    291327, 198476, 912, 109401, 272156, 107197, 28032, 211434, 109307, 95554, 43967, 185738,
    259226, 112131, 272305, 27929, 115586, 10807, 150728, 290991, 34857, 312803, 12230, 35248,
    158277, 112330, 80284, 163559, 94048, 664, 49445, 44033, 52883, 49644, 95150, 95529, 129918,
    54547, 97659, 11022, 70767, 70589, 35053, 40537, 11689, 129926, 288041, 300278, 68525, 168477,
    193461, 80427, 125788, 150755, 104618, 28273, 125181, 11455, 101299, 71252, 223224, 14034,
    95901, 168912, 137029, 151903, 282578, 294948, 212706, 312131, 10756, 68477, 35416, 1361,
    39852, 95330, 1447, 129992, 95245, 196130, 189538, 272342, 1652, 5306, 229410, 176859, 222597,
    348501, 163099, 310181, 197591, 189294, 127429, 95732, 151083, 72914, 151109, 311540, 218214,
    68666, 285505, 45503, 29665, 17760, 243759, 254512, 378079, 29854, 299487, 159156, 315606,
    312903, 229491, 304426, 138795, 18002, 278170, 189370, 209677, 31643, 259723, 170999, 209357,
    294665, 331711, 320732, 143650, 16326, 16362, 67628, 124808, 97239, 68270, 95468, 12194,
    112496, 71516, 53837, 1181, 150892, 48899, 205705, 70562, 151036, 158140, 80432, 311100, 2619,
    194046, 180595, 186896, 292399, 71773, 189728, 316121, 48969, 54408, 48301, 343406, 82194,
    12453, 13142, 81404, 71969, 35657, 107372, 208258, 320044, 54957, 130232, 242315, 277966,
    49699, 109751, 228398, 153230, 152387, 55785, 300475, 125877, 162181, 142352, 137250, 116522,
    3099, 97940, 279662, 97957, 221205, 40997, 41020, 259268, 181464, 243931, 41102, 139507,
    244104, 268425, 149077, 17112, 351649, 30179, 15593, 179558, 143503, 31541, 218388, 309167,
    313023, 189913, 164688, 261737, 4921, 178169, 123434, 381652, 105801, 72656, 110344, 41299,
    5116, 85546, 340803, 50350, 315343, 224653, 320940, 251719, 296569, 281519, 154380, 296601,
    220649, 88660, 58458, 358448, 338806, 319749, 347936, 372472, 8175, 186524, 373002, 370071,
    76880, 9121, 412818, 234505, 195146, 414536, 318771, 24222, 121587, 340367, 361170, 384284,
    238650, 358912, 326847, 284315, 134607, 404723, 403831, 298038, 317220, 232812, 78283, 92516,
    69317, 60803, 169116, 400033, 135117, 106736, 298233, 185381, 107730, 321638, 366836, 322185,
    382862, 381322, 62918, 146823, 373369, 319187, 334882, 163009, 372156, 106897, 141930, 157581,
    37490, 373477, 308844, 169163]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [48100, 69710, 48163, 93932, 486, 10091, 78866, 10473, 10331, 26994, 178919, 26853, 303752,
    208152, 129448, 10230, 34473, 49288, 95293, 53809, 499, 37704, 268251, 38896, 26939, 94072,
    103196, 222526, 282188, 53844, 260851, 29819, 140159, 208652, 100978, 100899, 272042, 321885,
    150849, 28368, 12002, 161337, 1786, 280388, 39879, 163790, 116313, 72042, 244216, 149008,
    101890, 105360, 65465, 16890, 233916, 270578, 271617, 322635, 84123, 250585, 5241, 345689,
    134633, 349989, 25182, 246711, 279728, 403917, 394126, 135499]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [48100, 37543, 48119, 195200, 93932, 486, 10091, 43595, 26994, 10473, 48806, 178919, 26792,
    26853, 107092, 10504, 37859, 322436, 95293, 208152, 34473, 303752, 49519, 94072, 103196,
    217501, 80554, 268251, 158043, 335530, 10280, 208652, 79093, 100978, 28505, 53844, 71091,
    205886, 29819, 140159, 211148, 39489, 64544, 12209, 161337, 70600, 1786, 28261, 39879, 260851,
    95074, 139985, 292433, 351051, 40747, 229351, 244216, 13265, 149008, 74412, 65465, 73677,
    233916, 270578, 255958, 250585, 43498, 25182, 246711, 403917, 246798, 394126, 337142]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [48100, 195200, 48119, 10091, 26994, 93954, 79131, 94099, 208152, 39273, 94258, 26740, 37859,
    34473, 10504, 348605, 95293, 45204, 94183, 53620, 235415, 157975, 10280, 70061, 322436, 53844,
    28126, 34638, 49519, 64479, 208652, 94072, 268251, 34884, 158043, 49651, 205886, 95074, 83628,
    45181, 64544, 217501, 100978, 95278, 39879, 351051, 229351, 206557, 96597, 149946, 73677,
    65506, 65539, 255958, 289554, 204119, 43498, 52009, 92811, 319983, 319999, 135402, 394126]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [48100, 48451, 104074, 93932, 48163, 69646, 486, 94215, 10473, 94099, 49288, 348605, 26994,
    208152, 284632, 45204, 303752, 157975, 49519, 46045, 34955, 53620, 28126, 95074, 64479, 39489,
    282188, 53844, 260851, 163790, 115727, 34638, 45360, 103196, 222526, 100978, 161337, 39879,
    49651, 116313, 149008, 96597, 149946, 40143, 101914, 73677, 65506, 65549, 144155, 270578,
    271617, 255958, 181144, 250585, 204119, 43498, 246798, 394126, 175535]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [48100, 16, 114804, 195200, 157737, 93954, 157770, 98, 37644, 208467, 69646, 63085, 34638,
    34955, 26740, 94201, 49519, 79019, 94274, 126931, 64479, 340031, 293781, 10417, 79131, 239558,
    42677, 280292, 45204, 46045, 94072, 94465, 108796, 39340, 157975, 160872, 39472, 64490,
    127346, 157885, 79045, 94099, 10432, 49308, 107919, 39273, 34694, 107197, 109401, 348605,
    222548, 94258, 45360, 312803, 53620, 235424, 52656, 199386, 193351, 70061, 125181, 112131,
    10756, 70156, 27929, 109307, 34857, 49445, 277864, 70767, 12230, 158043, 112330, 124623,
    107349, 54547, 217501, 150728, 80100, 282188, 129926, 288041, 158124, 28126, 168477, 161525,
    64921, 95529, 14034, 240421, 107374, 104739, 53837, 40537, 44033, 46254, 1447, 95245, 136609,
    104618, 150633, 79539, 49651, 169234, 1336, 189742, 45503, 13960, 408604, 2189, 109712,
    112719, 95901, 158627, 355370, 206557, 149946, 101914, 161565, 137035, 97659, 229491, 4684,
    17112, 143503, 151903, 181716, 70589, 1181, 35093, 12002, 196130, 150899, 80432, 266554,
    303711, 48969, 68666, 200205, 48301, 300426, 288177, 71872, 35625, 351644, 29854, 101874,
    96597, 229650, 304426, 152387, 279662, 18002, 73677, 65191, 72515, 229519, 65506, 339841,
    63379, 130983, 170956, 243956, 85735, 268437, 131018, 351649, 288362, 179558, 140927, 131098,
    144183, 313023, 179586, 98150, 189913, 261425, 31643, 30289, 15793, 259723, 187137, 196656,
    320732, 105801, 4928, 132694, 164427, 113537, 201485, 5116, 340803, 50350, 30593, 354837,
    97239, 74581, 163965, 417583, 336525, 342229, 293365, 257460, 289554, 421821, 349619, 195146,
    310037, 276509, 215909, 386367, 339414, 287938, 60572, 350977, 340367, 361170, 216308, 315640,
    43498, 394087, 135117, 106736, 422468, 254279, 92811, 359279, 351515, 350265, 163009, 372156,
    141930, 157565, 411212, 279221]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [48451, 100632, 34497, 104074, 26689, 486, 48163, 69803, 66902, 44554, 148655, 129739, 35053,
    185738, 176930, 53844, 49127, 299957, 412, 272305, 68525, 115727, 38773, 49240, 160760,
    103196, 115586, 37704, 11689, 159156, 312131, 100978, 108810, 300278, 35248, 70562, 193461,
    1652, 266483, 29665, 116313, 14882, 163132, 243759, 81404, 35657, 223641, 130232, 50777,
    107477, 54641, 31541, 144155, 301994, 43282, 181144, 170999, 123434, 5147, 370071, 369236,
    234505, 121587, 405199, 298038, 232812, 400033, 317493, 420984, 175535, 169163]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [63056, 48461, 34497, 48119, 10091, 26689, 9985, 66902, 44554, 235415, 148655, 63721, 205886,
    38773, 94183, 299957, 48806, 322436, 10784, 34884, 68525, 208152, 10280, 45181, 64544, 115586,
    11689, 52883, 1652, 53756, 303718, 163559, 85696, 312131, 100978, 49644, 95405, 193461, 80427,
    266483, 11455, 29665, 322346, 17760, 81404, 351051, 38366, 54957, 130232, 278170, 3230,
    357834, 31541, 132320, 331711, 370071, 234505, 318771, 121587, 388710, 405199, 52009, 298038,
    129640, 317220, 169116, 400033, 317493, 319999, 322185, 366986, 429710]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [63056, 48461, 34497, 9985, 10466, 79032, 10332, 38773, 210721, 49283, 49248, 208152, 235146,
    42578, 94183, 268084, 299957, 48806, 107958, 94164, 45181, 400347, 10784, 28361, 205884,
    351051, 100793, 150057, 34999, 158373, 189304, 266627, 291510, 95405, 193461, 53756, 14882,
    322346, 161907, 81404, 253972, 163559, 223641, 167361, 50777, 123754, 205991, 270207, 130874,
    3230, 30074, 288223, 357834, 3244, 268205, 139497, 162029, 43282, 273236, 33448, 184317,
    207545, 369236, 121587, 388710, 349852, 259541, 52009, 298038, 129640, 317244, 232812, 169116,
    353561, 317493, 291237, 366986, 359913, 429947, 227753, 100598, 300067, 429710]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [63056, 48451, 100632, 34497, 52570, 486, 9985, 48163, 79032, 148655, 94015, 210721, 49248,
    94183, 129739, 53844, 95286, 48806, 160760, 45754, 68525, 299957, 10280, 10451, 368866,
    400347, 115586, 10784, 100978, 1652, 53756, 128662, 347863, 158373, 70780, 266627, 291510,
    28361, 293876, 266483, 116313, 14882, 253972, 351051, 35657, 163559, 223641, 3230, 54641,
    30074, 31541, 144155, 301994, 256099, 181144, 5147, 33448, 370071, 207702, 388710, 405199,
    204378, 280697, 353561, 366986, 138645, 429947, 169163]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 114804, 266306, 48451, 157737, 48163, 69646, 157770, 100632, 98, 104074, 252741, 78798,
    10417, 48236, 42677, 148655, 52570, 78847, 26847, 486, 94465, 34955, 79144, 43712, 46045,
    193351, 129739, 270, 94072, 107829, 199386, 123111, 235432, 361602, 157975, 123146, 282188,
    176930, 284632, 37809, 108810, 195795, 664, 112131, 280772, 330953, 107197, 35027, 272299,
    368866, 45360, 53620, 222526, 288041, 109401, 158124, 115727, 49445, 272156, 70589, 53844,
    30709, 12002, 112330, 211072, 70780, 129926, 161525, 29299, 49651, 320466, 327259, 129179,
    37704, 10807, 28685, 68525, 70600, 293876, 1652, 80432, 44796, 44105, 71588, 229311, 180357,
    82870, 344048, 116313, 300426, 136494, 54547, 190223, 218411, 38465, 181716, 3703, 254350,
    53829, 1447, 95390, 80412, 266915, 261314, 158316, 322557, 71185, 13658, 71252, 2659, 116264,
    292399, 48969, 201029, 13960, 14882, 163132, 2189, 288177, 112719, 223641, 229491, 180936,
    117712, 179558, 31541, 144155, 131098, 301994, 85068, 271617, 30289, 85138, 319510, 17288,
    227971, 17428, 97043, 211037, 208547, 43296, 201485, 16362, 74187, 112280, 43744, 63706,
    161337, 187042, 12804, 163997, 111421, 69463, 46162, 71299, 360430, 68666, 200205, 2886,
    81362, 48293, 201135, 71872, 109712, 163403, 128662, 130481, 280089, 164213, 277966, 109751,
    348079, 55739, 105424, 137250, 273403, 222970, 113178, 4217, 46948, 236851, 40997, 107477,
    16809, 164269, 115102, 140452, 41082, 4618, 243962, 250510, 351657, 288362, 38052, 159492,
    56064, 15793, 178169, 181144, 322635, 170999, 102299, 152932, 84017, 201409, 105801, 4936,
    113513, 85546, 223492, 62022, 50350, 5147, 117947, 228637, 341742, 288966, 384613, 224744,
    312016, 254795, 320940, 254806, 88361, 296569, 415883, 7590, 21620, 67965, 345206, 422640,
    384949, 192161, 356071, 58815, 306605, 257183, 348220, 186182, 299694, 107644, 370071, 293365,
    76880, 215666, 334093, 412626, 282222, 384817, 421821, 184558, 225333, 60448, 33716, 287938,
    44517, 336785, 114731, 431279, 405199, 121665, 340367, 361170, 204378, 307857, 361988, 315640,
    234677, 77968, 408004, 404723, 216707, 386281, 217024, 233377, 161201, 66271, 175535, 277730,
    141930, 227753, 37490, 169163]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [81, 37536, 26689, 63128, 44554, 78861, 10473, 10331, 42540, 312790, 109169, 34518, 69710,
    293781, 272132, 49240, 94175, 107780, 280292, 66902, 239558, 68244, 97310, 291327, 235417,
    348605, 42568, 94048, 126931, 49288, 169517, 185738, 229282, 161218, 45754, 300278, 71394,
    10432, 115467, 10756, 158372, 104618, 27450, 68232, 37740, 103196, 338032, 94531, 68477,
    28091, 95620, 70562, 28273, 125181, 46805, 223224, 71773, 80880, 242315, 206615, 15258,
    110302, 3590, 69803, 317025, 39489, 95468, 1361, 12230, 158140, 5306, 95529, 344032, 49165,
    200132, 228341, 170160, 68616, 243713, 104914, 13200, 107374, 291345, 107424, 181401, 65211,
    137432, 312997, 294665, 123434, 217907, 65759, 181170, 250585, 128944, 340803, 31922, 349140,
    344879, 347891, 7535, 327972, 348107, 260142, 22274, 225008, 192445, 384006, 361871, 405598,
    114741, 363437, 47908, 345756, 26281, 308819]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [34497, 26689, 44554, 63085, 101045, 208467, 312790, 10473, 34518, 340031, 157885, 301759,
    66902, 10331, 49308, 94201, 49127, 280292, 412, 293781, 235417, 39340, 64490, 126931, 27361,
    239558, 299044, 185738, 348605, 49240, 94048, 94258, 68244, 95245, 69808, 45204, 49288,
    222487, 312803, 300278, 1336, 291327, 107919, 49519, 94099, 10432, 10756, 109307, 35053,
    11689, 28091, 95150, 125181, 223224, 68477, 35093, 196130, 70562, 168477, 104618, 28273,
    331602, 222597, 49165, 198200, 159039, 71773, 189742, 140927, 164427, 124808, 97239, 100793,
    69803, 235445, 115467, 338040, 150728, 1361, 40537, 95620, 2294, 125788, 158140, 5306, 95529,
    229410, 101299, 189294, 186896, 29665, 14034, 3017, 54166, 107374, 158627, 169950, 80880,
    304426, 258471, 152387, 142352, 279662, 137432, 151903, 259767, 313023, 320732, 132694,
    181170, 250585, 3590, 5116, 340803, 7169, 385099, 379943, 154380, 220649, 21815, 371308,
    347936, 225122, 8175, 59319, 8377, 346520, 90943, 60572, 232812, 420984, 359279, 351515,
    378098, 163009, 308844]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [48100, 208467, 63085, 37536, 34638, 93962, 160872, 94015, 115467, 39340, 161218, 340031,
    157885, 49248, 210721, 94201, 10280, 222548, 280292, 94258, 126931, 293781, 95286, 108292,
    64490, 94109, 49308, 312802, 239558, 109307, 45754, 64921, 348605, 107780, 10756, 125181,
    14034, 116016, 64479, 10432, 168477, 107919, 53773, 107374, 158627, 49519, 400347, 70767,
    104739, 35093, 147228, 28361, 95245, 53756, 104618, 95529, 266483, 14013, 408604, 107349,
    35625, 351644, 28995, 82600, 152387, 279628, 279662, 30074, 131018, 233791, 151903, 313023,
    179586, 98150, 132694, 5116, 340803, 152069, 33448, 289487, 257460, 276509, 386367, 60572,
    420984, 359279, 351513, 138645, 163009, 372156]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [81, 37536, 63128, 93962, 63085, 208467, 109169, 10331, 42568, 340031, 94258, 161218, 69335,
    160872, 94175, 107780, 115467, 49288, 49248, 70081, 100793, 94957, 53527, 104342, 239558,
    169517, 185738, 348605, 108292, 235445, 45754, 45204, 94109, 37740, 94531, 97310, 28091,
    95620, 300274, 64921, 104618, 266483, 49165, 319437, 116016, 49519, 157986, 247078, 189304,
    28361, 70562, 53756, 208763, 28273, 34905, 53773, 200132, 158627, 110302, 140949, 42578,
    104739, 12194, 254480, 168477, 248217, 107349, 104914, 72001, 291349, 55700, 107424, 82600,
    152387, 279628, 181401, 72506, 65211, 288323, 137434, 35738, 131018, 233791, 29057, 152646,
    294872, 344260, 261425, 259412, 132694, 65759, 181170, 164427, 113537, 128944, 278268, 416411,
    385099, 21276, 347891, 196947, 231531, 183568, 390919, 264034, 348107, 376633, 183835, 384006,
    357636, 387313, 231992, 289487, 257461, 187350, 276460, 361871, 351513, 163009, 93704, 26281]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [49200, 114804, 63085, 100632, 34382, 48451, 157770, 48163, 98, 93962, 78847, 34712, 49519,
    52570, 68980, 311023, 69686, 94376, 206, 78960, 27008, 34419, 100732, 43623, 272227, 49248,
    10417, 34694, 94109, 140003, 34955, 142056, 49308, 79032, 100793, 79085, 10280, 129739,
    127346, 260746, 124454, 161256, 199386, 68270, 312802, 70081, 94978, 95446, 271467, 112131,
    115586, 94871, 37853, 289952, 289989, 331602, 125664, 157975, 240718, 239558, 129167, 400347,
    319308, 248841, 70375, 312118, 53773, 139939, 95286, 109401, 163773, 361602, 150663, 235276,
    42578, 49445, 210721, 61777, 64898, 123180, 70676, 291510, 45380, 1826, 235424, 46073, 222548,
    104739, 63201, 3719, 35950, 260958, 95278, 272170, 160785, 48903, 53756, 80432, 100998,
    254480, 189304, 97326, 266631, 140332, 42872, 266483, 70937, 266585, 30709, 293034, 70600,
    293876, 161525, 1336, 80412, 280357, 168457, 28361, 44796, 112280, 288041, 79539, 150912,
    81819, 180357, 66492, 158581, 294082, 31035, 116431, 321885, 67000, 176860, 280884, 198182,
    81163, 71185, 211767, 223207, 321359, 50016, 74296, 261556, 2031, 340062, 2900, 267019,
    343406, 242150, 351894, 292318, 28995, 158181, 43072, 126998, 169774, 136573, 96576, 136580,
    81128, 255885, 179385, 13712, 81290, 116264, 96337, 293613, 338073, 239788, 166313, 2179,
    2886, 166259, 48301, 288181, 71395, 64187, 107349, 112719, 163403, 113089, 115992, 253972,
    163163, 201194, 242940, 101874, 350454, 223641, 70540, 114969, 198200, 3981, 2099, 189342,
    200205, 117982, 29799, 291349, 130068, 105360, 130552, 84404, 109002, 72263, 83066, 170776,
    140647, 300102, 143811, 236791, 166834, 228260, 29977, 293673, 279352, 259392, 365422, 84767,
    147768, 84796, 36552, 65549, 63379, 143395, 211009, 139497, 51012, 311633, 344153, 38417,
    196631, 286852, 38052, 31541, 401975, 152646, 140927, 131098, 312977, 236921, 152747, 256099,
    49019, 259081, 164709, 305048, 153398, 179400, 187145, 171220, 327320, 16010, 38492, 337403,
    149329, 137600, 132694, 113537, 338201, 305009, 287262, 126402, 62022, 362203, 200752, 128975,
    116273, 36299, 229444, 291528, 14051, 286177, 280476, 220531, 302345, 194141, 143846, 130697,
    143886, 73342, 294324, 112744, 261604, 85650, 340921, 284851, 117665, 112769, 73366, 388302,
    147743, 338143, 137250, 347846, 299559, 111935, 46948, 326682, 54641, 113250, 125959, 41082,
    118090, 229543, 294615, 268205, 84860, 390703, 243172, 113382, 131018, 48933, 260313, 29057,
    29080, 309156, 338277, 143583, 85110, 4906, 153387, 319518, 38465, 226949, 196642, 181716,
    152932, 85339, 288251, 211037, 208547, 30432, 16108, 50305, 3551, 266833, 45596, 304358,
    153004, 248620, 201485, 50374, 178239, 273287, 96756, 233732, 226880, 130720, 180936, 240580,
    126139, 82600, 116904, 65410, 97880, 126166, 54997, 338149, 222954, 270190, 55037, 83504,
    236833, 108424, 116956, 262090, 117712, 65569, 243962, 196235, 46545, 288362, 162330, 151984,
    14565, 167255, 138824, 102299, 253994, 110328, 242916, 144474, 387149, 109614, 110353, 117315,
    50350, 51245, 338292, 119009, 425810, 338326, 159633, 20718, 162459, 179646, 283384, 153788,
    338365, 338384, 20872, 292663, 164847, 236194, 224619, 372831, 254133, 291094, 7037, 338430,
    313613, 275001, 119416, 224778, 338531, 429448, 385099, 338549, 278311, 255215, 313661,
    110716, 317422, 47417, 432210, 311365, 88398, 358415, 338617, 177113, 385505, 197312, 338627,
    338650, 338666, 425843, 88577, 415883, 420967, 338719, 258839, 365262, 418838, 21515, 432410,
    58464, 330055, 21620, 283524]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [356009, 154527, 338761, 21815, 21835, 330973, 338790, 367778, 192161, 51452, 380657, 172862,
    7933, 69540, 172885, 58745, 321730, 267780, 325169, 338873, 292675, 126730, 281782, 264138,
    165228, 338908, 120027, 186182, 159929, 8074, 338985, 225089, 225108, 41851, 203337, 306811,
    377674, 107644, 211309, 237893, 339077, 332817, 347295, 328451, 339088, 249108, 424375,
    339151, 352963, 167922, 129281, 412187, 299732, 168004, 247464, 339210, 377401, 379593,
    184094, 120882, 173931, 198052, 155625, 382257, 291920, 395828, 33458, 8927, 339242, 48373,
    155701, 174008, 293365, 241751, 155835, 289487, 348003, 189039, 163550, 99665, 47678, 366324,
    387204, 9095, 99680, 360086, 282222, 257472, 198120, 319824, 187350, 386464, 9292, 381450,
    430452, 23806, 195146, 339359, 289603, 339800, 246213, 328929, 215951, 312575, 91112, 339395,
    276549, 257594, 339436, 62766, 99765, 33673, 47751, 287938, 121521, 62769, 339500, 339523,
    339544, 114731, 403627, 276771, 257698, 9810, 361988, 165559, 114785, 60729, 410565, 53285,
    420775, 396273, 363471, 121816, 138236, 411678, 257800, 91926, 307954, 324560, 378270, 342607,
    319875, 290624, 342646, 342662, 354298, 240653, 342700, 375773, 371938, 299896, 325461,
    241850, 324654, 142562, 345763, 386966, 292089, 265536, 156943, 386979, 156947, 161164,
    324721, 135119, 389369, 252593, 175173, 135279, 386998, 420984, 100214, 25679, 277398, 330128,
    345962, 356546, 291205, 386415, 351455, 160527, 148543, 378698, 359237, 25909, 387030, 387050,
    372132, 387061, 291464, 343032, 122644, 277604, 351513, 100411, 205013, 126902, 226217,
    138645, 277661, 277689, 281363, 353649, 163009, 277710, 157459, 334574, 383011, 277738,
    249550, 239413, 286651, 26383, 359859, 136153, 78668]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 266306, 37520, 93969, 166778, 34401, 66783, 157737, 78798, 37536, 69646, 239548, 314898,
    39084, 125476, 340031, 94401, 298920, 277818, 486, 42677, 94015, 26868, 270, 160760, 37603,
    208467, 205380, 107780, 94266, 430, 193351, 53447, 42568, 26904, 103150, 10736, 94072, 303816,
    80322, 45204, 27730, 233571, 161812, 199662, 193443, 10700, 34824, 1821, 272410, 908, 315598,
    108292, 46045, 11481, 136331, 123186, 64490, 115467, 107197, 11150, 53844, 12002, 123217,
    161350, 100879, 79683, 63706, 49149, 272299, 161398, 35027, 70966, 150831, 61734, 208763,
    139900, 272156, 45754, 272082, 35908, 147228, 176014, 49651, 261314, 82860, 123319, 35564,
    248882, 53620, 150800, 53829, 49590, 180811, 206314, 320466, 250650, 280461, 166831, 115011,
    72001, 116016, 179558, 140929, 259412, 170999, 273558, 228071, 200719, 3703, 70780, 254350,
    64866, 205691, 11255, 253960, 158496, 290122, 200994, 168894, 12927, 292399, 163389, 48969,
    50057, 13960, 277950, 112449, 187107, 158627, 169950, 229491, 233791, 198738, 67518, 55919,
    131078, 220430, 98118, 151976, 167238, 30289, 279403, 140949, 267153, 226707, 201409, 248071,
    129926, 1447, 158124, 250061, 104844, 220783, 280437, 344048, 252853, 201029, 235696, 14908,
    67170, 241319, 71872, 116385, 50557, 130232, 72176, 362048, 279628, 164616, 65474, 65165,
    65211, 290204, 339841, 66845, 304828, 31467, 229585, 218057, 167220, 132194, 143550, 132281,
    179586, 85068, 15793, 229976, 405266, 181144, 304931, 143603, 212423, 117218, 69248, 158878,
    340064, 43296, 208973, 241453, 179132, 74187, 166070, 278268, 416411, 75066, 288966, 224744,
    312016, 253262, 325373, 177651, 315878, 338570, 365912, 191913, 358382, 372903, 58303, 325712,
    192005, 196947, 431600, 395251, 254826, 395289, 21651, 67965, 382049, 384949, 231531, 183568,
    390919, 406055, 58815, 340160, 203154, 422045, 275638, 347189, 214914, 120141, 275781, 38666,
    407307, 22457, 387174, 8210, 192779, 23478, 387199, 342271, 289491, 278602, 316512, 184558,
    276509, 215909, 121172, 225333, 404978, 377763, 197171, 33716, 342490, 340367, 9868, 347827,
    405453, 315640, 91711, 259947, 52078, 241992, 343013, 141846, 387269, 372156, 148619, 350818,
    38737, 227753]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [63951, 81, 69659, 252741, 149, 78783, 37645, 109169, 300220, 69335, 38795, 107809, 94465,
    48151, 123061, 35149, 128466, 61599, 53527, 291323, 34905, 188, 129149, 49288, 175731, 37740,
    303041, 242123, 282188, 68506, 255599, 161218, 94175, 222480, 266428, 235445, 368866, 157986,
    94531, 27936, 147416, 158140, 185753, 163997, 94957, 70731, 44760, 189512, 319437, 209539,
    322009, 54547, 279900, 164321, 30201, 85138, 211148, 205526, 247078, 103491, 377863, 108810,
    95620, 49613, 168477, 167023, 29299, 28273, 71588, 322557, 69463, 159091, 201135, 240970,
    109751, 343413, 105583, 140452, 181466, 206021, 73892, 346554, 304565, 229834, 85198, 252924,
    372501, 229860, 312451, 293701, 320940, 75376, 380617, 340147, 361698, 363105, 306605, 306797,
    276460, 349619, 291138, 361871, 197184, 258244, 141784, 422508, 93704, 122857, 141930]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [48100, 63056, 195200, 69659, 48806, 49228, 280292, 180179, 129149, 34638, 188, 300220, 94183,
    111826, 10784, 235146, 106965, 103308, 365063, 39340, 236363, 125509, 10466, 28202, 64479,
    94146, 266428, 10756, 217501, 147416, 68525, 168477, 14013, 200227, 209539, 70767, 70589,
    12226, 124589, 95245, 49613, 70731, 95671, 115727, 68395, 112369, 125171, 45503, 128821,
    240970, 322009, 279900, 50777, 108077, 211130, 144155, 63445, 83945, 105801, 163961, 286441,
    184480, 349619, 216016, 225443, 340613, 307702, 405199]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [267836, 126914, 48806, 9954, 63056, 195200, 63128, 260646, 300210, 9985, 109169, 34638, 243499,
    38795, 180179, 94465, 69804, 178046, 94366, 10466, 80260, 195814, 68395, 158150, 235146,
    129139, 268006, 94146, 312797, 64479, 266439, 10784, 1559, 11682, 124589, 68506, 39399,
    150894, 115819, 95671, 103308, 13064, 200227, 187176, 181464, 85051, 229834, 62376, 17270,
    61599, 282178, 12226, 12248, 1615, 261043, 62107, 27534, 123256, 70731, 186389, 28914, 54358,
    151182, 313071, 226805, 196439, 235549, 14218, 266783, 50777, 131907, 301923, 301939, 194265,
    273498, 38461, 273236, 154036, 293701, 385496, 271809, 251858, 32892, 174328, 178705, 141784,
    141817]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [267836, 48806, 81, 9954, 63070, 63128, 78783, 243499, 109169, 69335, 34638, 27206, 38795,
    180179, 48151, 178046, 280292, 69780, 69804, 10466, 34905, 123061, 175731, 79564, 235146,
    129149, 268004, 61599, 94146, 368866, 68395, 64479, 94366, 104094, 312797, 37740, 158150,
    27053, 205526, 266380, 282178, 12248, 124589, 68506, 68525, 115819, 268072, 39175, 82891,
    319437, 200227, 178000, 187176, 242176, 17270, 211148, 157986, 261031, 107071, 115856, 27936,
    261043, 147416, 27534, 28121, 44760, 158140, 95671, 28273, 185753, 28446, 72896, 186389,
    28914, 2165, 226805, 235549, 376077, 72117, 31045, 50777, 131907, 212343, 194265, 30201,
    30212, 69070, 229834, 116548, 229860, 271809, 380617, 306605, 23328, 168798, 178705, 141784]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [48100, 16, 63056, 195200, 166778, 78782, 93969, 48806, 34401, 9985, 314898, 280292, 27266,
    34638, 180179, 94401, 129139, 37603, 63165, 208467, 69903, 340031, 205386, 277818, 300210,
    150281, 10271, 94201, 26868, 312797, 125509, 69646, 10466, 64479, 94183, 10756, 10451, 266428,
    27929, 161398, 34999, 136331, 150057, 235146, 45204, 10784, 109307, 107197, 261043, 136609,
    161812, 94072, 430, 94465, 64144, 70061, 46045, 94146, 53620, 217501, 48919, 312822, 11617,
    94258, 100879, 150899, 70731, 73107, 158373, 39377, 158043, 95245, 150817, 168477, 248882,
    151182, 187107, 130503, 300353, 80630, 129926, 61730, 28126, 95671, 124623, 28137, 68395,
    158952, 217573, 350432, 45503, 13960, 14908, 200227, 313071, 71872, 116385, 379773, 209539,
    108025, 288281, 54557, 13339, 236447, 229491, 285753, 130904, 3230, 105583, 197701, 151903,
    166391, 152867, 132487, 273236, 153536, 229630, 4928, 347863, 179132, 70767, 101208, 1447,
    123256, 95405, 49950, 158419, 49651, 72962, 67170, 35625, 268559, 240970, 301833, 229370,
    3047, 40842, 50777, 65191, 229519, 212555, 4380, 281048, 65531, 313095, 142368, 288223,
    181464, 16987, 31467, 229585, 73892, 15567, 108077, 55919, 273498, 220430, 63445, 179586,
    62376, 15793, 333771, 177467, 83945, 281706, 267153, 226707, 209722, 74060, 164427, 158878,
    228071, 200719, 312941, 131533, 131550, 123492, 194349, 163961, 238470, 347543, 413572,
    207543, 195035, 270326, 156101, 316512, 177777, 379288, 321087, 349619, 184558, 215840,
    207702, 276509, 215909, 340477, 216016, 225443, 196385, 419348, 234598, 307776, 100011,
    405453, 216308, 315640, 404677, 259947, 280697, 60832, 134848, 25416, 353565, 293717, 277277,
    308288, 138365, 175200, 165741, 34071, 277543, 122736, 350267, 363720, 37458, 353749, 266202,
    429655, 227753, 157565]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [78798, 69659, 49228, 260646, 66783, 486, 107780, 10332, 157885, 94015, 39340, 160760, 106965,
    68244, 772, 908, 365063, 188, 49613, 112330, 49149, 48874, 45754, 147416, 1647, 63706, 128821,
    103111, 70589, 282188, 28202, 14034, 351644, 350475, 322009, 211130, 85198, 281626, 196656,
    241453, 192779, 340613, 307702, 134520, 207893, 302925]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [69659, 49228, 260646, 66783, 10332, 157885, 293781, 128575, 268084, 39340, 315599, 188, 68244,
    908, 365063, 299959, 208152, 139033, 34857, 11495, 94897, 39775, 49283, 1647, 49149, 28202,
    279614, 228204, 128821, 351051, 162029, 294923, 103111, 100978, 282188, 150869, 150894, 62107,
    104618, 205884, 14044, 226805, 196078, 351644, 107374, 350475, 299216, 322009, 279900, 66520,
    96597, 272990, 302627, 198699, 279662, 205991, 270207, 211130, 85198, 290240, 241453, 340613,
    307702, 259541, 317244, 317493, 359279, 384488, 302925]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [63128, 39084, 78921, 260646, 10332, 107780, 266450, 128575, 26904, 38887, 243499, 157875,
    208154, 235259, 26938, 365063, 315599, 163073, 107879, 299959, 39775, 49283, 139033, 115819,
    28202, 14218, 266783, 162029, 1477, 35229, 150894, 62107, 1647, 205884, 300290, 70449, 12971,
    14034, 351644, 130463, 66496, 66520, 272990, 270207, 67209, 290206, 113372, 41166, 131078,
    290244, 15940, 51213, 159565, 153058, 192779, 269270, 23572, 297735, 9928, 302872, 317244,
    61193, 384488, 302925]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [267836, 78798, 39084, 260646, 63128, 298920, 10332, 195814, 26904, 38887, 243499, 268084,
    233571, 69804, 270, 908, 26938, 235259, 160760, 124589, 147228, 115819, 14218, 266783, 37536,
    11682, 150894, 62107, 63706, 300290, 12975, 226805, 128821, 130463, 235549, 66520, 169950,
    279628, 290204, 15470, 233791, 41166, 151976, 290244, 192779, 396211, 178705, 52078, 384488]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [267836, 93950, 126914, 26610, 63056, 195200, 48806, 34401, 166778, 9985, 63128, 260646, 39084,
    38795, 34638, 69646, 157860, 235259, 150281, 10189, 94401, 180179, 430, 49283, 63165, 208467,
    10244, 69903, 277818, 129139, 125523, 94266, 42568, 26938, 27135, 69941, 312797, 440, 45764,
    69804, 26904, 61599, 10466, 27289, 269872, 107879, 94146, 45204, 298940, 195814, 46045,
    233571, 291327, 80260, 243499, 235146, 139985, 205595, 64479, 10451, 10332, 270735, 221987,
    175791, 199662, 300290, 10700, 161398, 322456, 11569, 70449, 266428, 10908, 64625, 10784,
    150817, 68395, 52651, 268006, 64490, 39237, 39377, 1477, 180322, 127405, 49651, 129861,
    176829, 53620, 1559, 128714, 63291, 124623, 260892, 266439, 254350, 44658, 124589, 35229,
    147228, 163826, 62107, 136609, 115819, 95671, 12092, 217573, 339661, 261237, 39775, 266783,
    181464, 113372, 64866, 300353, 101208, 1615, 163793, 261043, 70503, 150894, 64945, 261151,
    82860, 28789, 261542, 28914, 226781, 248886, 54358, 350432, 52834, 200227, 72962, 116385,
    379773, 288281, 130463, 14218, 236447, 158694, 151601, 254958, 327364, 151677, 339673, 35719,
    65199, 67209, 105033, 130904, 65531, 290206, 304828, 117809, 16987, 15470, 197701, 67054,
    218071, 166391, 273236, 273595, 70767, 272092, 107071, 96096, 68506, 46254, 39399, 27534,
    95405, 49950, 112373, 158952, 128546, 161854, 223173, 123580, 38228, 12885, 327257, 126077,
    292399, 186389, 280461, 104690, 151325, 12971, 163389, 13960, 14908, 313071, 161907, 226805,
    235549, 66520, 243311, 228096, 12552, 272111, 71479, 127809, 143755, 158708, 168444, 223353,
    217995, 212245, 282458, 83272, 143263, 319469, 304737, 40842, 50777, 96841, 84666, 105503,
    164616, 73722, 262115, 144008, 187176, 212555, 4380, 159344, 130917, 288307, 31467, 50202,
    41166, 273498, 131078, 220430, 151976, 179586, 62376, 17272, 405266, 290100, 290244, 177467,
    30351, 281706, 166452, 206064, 82758, 117258, 283298, 427601, 20756, 288927, 291774, 154036,
    67748, 358418, 172556, 306349, 432168, 254386, 271809, 251825, 267426, 119676, 196947, 245772,
    283797, 120532, 324247, 387869, 376750, 238459, 347551, 269270, 184414, 379659, 184480,
    381251, 193030, 433528, 276509, 203952, 62751, 216016, 178705, 386641, 52078, 60832, 25416,
    359634, 265767, 367224, 165741, 25805, 157299, 61193, 242092, 384488]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 78798, 93969, 39175, 205380, 270, 94072, 27266, 150245, 70365, 10050, 125476, 242121,
    69780, 10271, 94465, 272299, 195999, 150057, 80630, 158150, 222627, 37536, 239548, 139833,
    109985, 28126, 28137, 327164, 130232, 72176, 65161, 65211, 113207, 105590, 233791, 304536,
    15793, 416411, 293701, 342208, 197171, 422749, 259947]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16, 157790, 111811, 78921, 266458, 101045, 94072, 27266, 205386, 94201, 293647, 208154, 157875,
    125476, 300238, 10271, 94465, 27929, 222627, 161869, 268176, 132487, 80630, 150899, 123256,
    61730, 205884, 13339, 340999, 65161, 262107, 313095, 195725, 304536, 162029, 337902, 57884,
    293701, 215840, 197171, 317244, 277277, 334555, 354168, 326637]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [16, 111811, 94394, 78921, 94072, 266458, 10050, 101045, 293647, 208154, 111829, 26771, 69780,
    139833, 242121, 300238, 243792, 10271, 38925, 94465, 272299, 129947, 222627, 236185, 268176,
    383531, 28102, 198147, 205884, 304008, 4070, 272636, 109743, 13339, 130542, 340999, 170833,
    255788, 113301, 233791, 195725, 304536, 66611, 162029, 132510, 374834, 293701, 277277, 354168,
    298589]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [78798, 101045, 208154, 94394, 112091, 10050, 150245, 37623, 266458, 109169, 205380, 39175,
    78783, 268144, 37536, 78901, 158150, 111829, 26771, 242121, 70803, 150526, 222627, 127365,
    139833, 38855, 272299, 300238, 136433, 268072, 4070, 268176, 383531, 69780, 38925, 195999,
    287236, 1599, 38962, 198147, 109985, 327164, 268284, 205942, 71299, 248002, 109743, 14332,
    140662, 220559, 262107, 113207, 113301, 195725, 304536, 66611, 315053, 132510, 274828, 416411,
    237864, 289491, 314210, 297453, 207979]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [267836, 266306, 26610, 63070, 9954, 157737, 37520, 195200, 78783, 166778, 9985, 78798, 63128,
    260646, 10189, 150245, 37536, 38795, 112091, 27206, 42568, 10207, 277818, 39084, 109169,
    37645, 94401, 270, 243499, 10244, 205380, 26771, 78989, 69804, 10466, 94146, 430, 61599,
    94266, 45764, 27135, 78901, 208467, 63165, 180179, 26904, 123061, 312797, 38855, 178046,
    279864, 69780, 10700, 161398, 368866, 34905, 94366, 205495, 221987, 80260, 111829, 235146,
    175731, 300353, 104134, 268004, 272299, 187409, 282178, 49651, 158150, 300290, 39175, 93987,
    34824, 195999, 107071, 12248, 96382, 64479, 261031, 64866, 63291, 180322, 28273, 268072,
    35908, 28535, 12002, 95671, 261314, 261151, 292399, 28914, 54358, 30212, 1559, 254350, 124589,
    68506, 150894, 62107, 27534, 115819, 205695, 128546, 250061, 52956, 327164, 261542, 168894,
    186389, 270894, 280461, 104690, 71299, 12975, 13960, 13064, 200227, 381617, 379773, 4070,
    14218, 130232, 151677, 35719, 250669, 226678, 84666, 187176, 67209, 105590, 304828, 194265,
    67054, 41166, 151976, 190248, 110258, 229834, 17270, 273595, 117252, 11682, 112373, 229438,
    368887, 280437, 158496, 344048, 201029, 50057, 50488, 116706, 67170, 29697, 226805, 195300,
    248002, 266783, 130542, 14332, 168444, 97704, 217995, 189781, 220559, 196179, 50777, 233770,
    97899, 131907, 97909, 107155, 62326, 198738, 304337, 170470, 309034, 132187, 144214, 179586,
    85064, 15793, 281626, 143603, 229860, 139143, 82758, 201409, 341609, 20739, 288927, 75074,
    7250, 417437, 271809, 251825, 325712, 196947, 289094, 289110, 231531, 183568, 390919, 192234,
    387400, 289269, 318473, 324247, 283872, 366152, 376746, 284059, 339989, 289369, 387199,
    238459, 289429, 342271, 269270, 90638, 281870, 379659, 174239, 168798, 68097, 276490, 297453,
    204028, 321564, 178705, 197171, 289649, 359634, 367224, 25805, 141784, 242736, 207979]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [16, 126914, 93969, 69646, 81, 104094, 94559, 26868, 43635, 34638, 34448, 160760, 125120,
    255597, 368302, 46045, 34873, 129149, 45204, 157986, 103197, 1821, 68395, 142789, 320466,
    163389, 178000, 66783, 79924, 53620, 35027, 70780, 53846, 1599, 95242, 196106, 150978, 28446,
    12793, 163997, 250650, 200994, 319437, 252853, 35564, 166831, 116385, 50557, 243661, 14239,
    71487, 16828, 170930, 229585, 64234, 67518, 220430, 66611, 226707, 288966, 253262, 365912,
    419316, 67965, 289491, 276509, 174328, 111244]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16, 93950, 34401, 126914, 93969, 48806, 104094, 26868, 160760, 34638, 64490, 109376, 199662,
    69646, 10050, 129139, 45204, 46045, 266439, 79924, 10784, 142789, 222627, 163389, 53620,
    35229, 261043, 150817, 68395, 161812, 82860, 320466, 126077, 339661, 35564, 116385, 12552,
    236447, 71487, 96841, 181464, 220430, 290244, 30351, 273236, 226707, 288966, 253262, 417895,
    58303, 276509, 174328]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [93950, 126914, 48806, 34638, 34776, 104094, 94559, 322460, 42799, 150478, 10050, 368302,
    127365, 298936, 150817, 69646, 37623, 38925, 266439, 10994, 268144, 109376, 11569, 199662,
    79924, 300238, 10784, 70803, 222627, 163389, 95797, 14393, 45204, 109487, 53620, 44598, 1599,
    38962, 1308, 35229, 261043, 115727, 68395, 158952, 161812, 12793, 3935, 159009, 126077,
    277948, 201084, 54426, 261363, 116385, 71479, 140662, 83272, 96841, 195429, 383531, 85684,
    105033, 64234, 220430, 66611, 273236, 274828, 417895, 289491, 314210, 388059, 156233, 276509,
    297661]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [93950, 126914, 81, 34776, 94559, 104094, 322460, 42799, 160760, 10050, 53846, 368302, 127365,
    61706, 255597, 11790, 161247, 268144, 109376, 11569, 129149, 37623, 34448, 303106, 157986,
    10798, 1599, 70803, 95242, 1821, 39857, 142789, 14239, 14393, 125120, 79510, 79924, 280774,
    44598, 1308, 35229, 196106, 28121, 159009, 319437, 201084, 54426, 261363, 50557, 104914,
    130206, 161948, 71487, 130596, 96841, 55804, 195429, 242376, 16828, 383531, 64234, 85726,
    240726, 46515, 66611, 212665, 274828, 274860, 391479, 341660, 119220, 417895, 154323, 390288,
    89957, 289491, 417301, 297661]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [267836, 34318, 266306, 9954, 37520, 78783, 34368, 48461, 63128, 81, 69686, 109169, 68980,
    260711, 128466, 34712, 78960, 128483, 42578, 270, 38819, 34787, 193350, 123061, 260746,
    107829, 79045, 37645, 136208, 94376, 38855, 205380, 125120, 48236, 27206, 26868, 34604,
    104074, 189107, 368866, 311045, 43635, 43658, 277864, 27382, 222030, 303106, 266380, 205495,
    157986, 66970, 27871, 28453, 34873, 279864, 37740, 70132, 157892, 310699, 291323, 252760,
    189229, 37717, 94978, 52742, 104311, 28301, 129820, 293976, 169580, 235432, 46073, 53773,
    79746, 199679, 260967, 44701, 250119, 187497, 79849, 94957, 53475, 97326, 196106, 95278,
    158140, 150603, 157977, 189512, 280774, 247078, 400347, 35834, 53846, 104103, 908, 70540,
    1834, 39632, 268072, 28535, 291510, 27534, 150978, 242857, 95242, 70619, 208763, 261031,
    282178, 108810, 28273, 163773, 45223, 27936, 101565, 180322, 112315, 28121, 205695, 150933,
    254480, 142163, 52867, 1821, 136609, 158419, 52858, 158296, 127395, 189304, 196121, 161525,
    163898, 80100, 80501, 35242, 280884, 72858, 52956, 280437, 223186, 72896, 319437, 211831,
    294262, 239788, 127493, 195272, 180500, 272682, 30756, 147270, 2485, 2540, 248896, 142883,
    152134, 250061, 373825, 81859, 250650, 189145, 159009, 261332, 163852, 362094, 223583, 340938,
    116273, 280451, 3981, 159091, 2908, 340959, 242334, 128811, 4056, 112719, 242166, 50557,
    200301, 104914, 195300, 151500, 292318, 158181, 116016, 12553, 291349, 130232, 109751, 81569,
    54601, 14332, 168444, 124682, 158722, 223353, 239689, 117607, 50711, 220559, 164545, 126166,
    273403, 55814, 16751, 311157, 176171, 65161, 212538, 212757, 312977, 109033, 101482, 152809,
    147614, 272528, 254890, 130351, 148722, 169851, 197561, 101709, 200074, 112342, 13579, 211800,
    179338, 166831, 29693, 2179, 198571, 343406, 292433, 210983, 261228, 185911, 292372, 163163,
    14185, 129337, 371559, 322009, 376077, 48536, 12488, 55700, 143128, 287384, 195694, 228225,
    280476, 179083, 294766, 162126, 340979, 218275, 190032, 270026, 117665, 153211, 211962,
    241334, 147743, 212726, 112481, 97909, 341014, 292947, 50907, 46948, 117709, 16828, 190156,
    185990, 407640, 316558, 317711, 304828, 338266, 200484, 212343, 4715, 250525, 198738, 108435,
    14546, 67518, 201344, 160993, 38417, 29057, 30201, 250693, 170470, 267110, 212386, 151976,
    212613, 351665, 187516, 325195, 252924, 177448, 236949, 123862, 288251, 117218, 30432, 85390,
    46137, 142993, 82800, 270055, 188283, 180794, 65290, 168894, 218221, 206489, 2886, 67170,
    243758, 223277, 13154, 269677, 40759, 14239, 261275, 38382, 211895, 161948, 152221, 317658,
    254958, 341119, 292480, 45340, 340921, 189781, 29977, 341132, 40214, 315085, 218301, 319380,
    131903, 3085, 262367, 137250, 282702, 212028, 4217, 15258, 41045, 144041, 67502, 126225,
    113207, 48643, 310248, 4384, 273123, 255335, 290204, 147502, 142368, 5463, 31423, 68729,
    84886, 51012, 390699, 171171, 194265, 411336, 132132, 152617, 309034, 132187, 132194, 282578,
    53158, 138836, 55284, 218432, 15849, 279403, 102260, 85238, 132472, 229860, 205796, 294708,
    14668, 132655, 147856, 117877, 206820, 341043, 322240, 132663, 261865, 101688, 72807, 253960,
    326882, 54933, 14260, 280378, 40803, 360494, 40251, 363928, 40324, 4415, 144059, 113250,
    105590, 339903, 188520, 242176, 429393, 138824, 229834, 281626, 170999, 312755, 96056, 56130,
    206098, 250747, 299588, 322811, 137724, 387578, 316193, 288378, 389197, 141089, 341193,
    319571, 41398, 137792, 404061, 341235, 36920, 327485]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [137850, 144825, 113789, 213014, 341286, 196794, 249625, 113819, 226985, 341315, 341338, 341350,
    223753, 171653, 393754, 341398, 18724, 108483, 288552, 18784, 362596, 118567, 341434, 381707,
    221622, 344366, 341477, 430830, 365648, 18958, 341532, 415675, 305389, 244664, 335895, 113962,
    288617, 375474, 410088, 426149, 381730, 416847, 86816, 401076, 379532, 365756, 57044, 309516,
    6393, 396843, 270625, 376316, 350405, 244851, 387642, 414771, 427395, 333798, 295830, 32252,
    148178, 387672, 389853, 312408, 74658, 224340, 167708, 405329, 341588, 318094, 172219, 74745,
    153745, 296241, 20756, 321196, 219163, 332350, 245207, 224501, 419675, 196885, 416049, 274955,
    391479, 341660, 306171, 256644, 358212, 344862, 387747, 7008, 429416, 75084, 429438, 224653,
    341727, 338422, 128081, 214369, 341781, 401233, 166124, 397972, 429448, 271180, 402159, 7283,
    309826, 58150, 384902, 338570, 119491, 414231, 172520, 323806, 405009, 387359, 58256, 417529,
    231301, 364606, 367285, 75591, 345128, 380594, 192005, 338719, 417713, 196947, 387784, 283518,
    428433, 387164, 172723, 58458, 234352, 348424, 283524, 315373, 281170, 378307, 183543, 162596,
    51452, 231531, 7925, 306501, 224807, 154661, 340490, 338850, 264034, 187287, 172997, 224917,
    224945, 306605, 110805, 271877, 58885, 424177, 340843, 203154, 22230, 343185, 120001, 178553,
    341925, 155190, 249904, 378511, 375896, 225193, 341980, 328475, 215237, 306896, 330088,
    155305, 89957, 299732, 306955, 99394, 397147, 328551, 108188, 168024, 318512, 341989, 173636,
    381088, 114484, 342016, 257374, 59468, 23061, 173784, 379622, 340498, 342063, 369981, 427624,
    248124, 342111, 243266, 281807, 326824, 184225, 289321, 173950, 168775, 23328, 387313, 231951,
    276223, 342246, 155701, 192833, 238459, 155735, 342271, 246154, 289491, 155930, 347585,
    307242, 346229, 375038, 386886, 342341, 177184, 314236, 192943, 169055, 23663, 192972, 380889,
    187350, 198130, 386897, 90814, 429473, 426218, 203773, 90874, 168798, 276460, 9387, 345527,
    291138, 421274, 358811, 423403, 203902, 178666, 373857, 247791, 232261, 276549, 428769,
    197171, 342416, 361885, 339446, 174431, 33716, 193147, 427224, 232351, 342464, 342488, 156381,
    382388, 397255, 208430, 278722, 100107, 390267, 402609, 138236, 91834, 377469, 324560, 342585,
    242885, 342607, 403716, 259931, 188029, 342729, 25002, 92253, 345720, 128424, 308073, 397345,
    42305, 342783, 411287, 243099, 176663, 390686, 342803, 388823, 111178, 357095, 359634, 185381,
    161745, 290712, 298328, 426564, 371099, 62918, 108251, 135466, 308545, 363711, 188098, 100322,
    226081, 329387, 330727, 342987, 122522, 141784, 233293, 242736, 148585, 334832, 399543, 26084,
    226232, 404827, 419560, 343109, 93520, 122768]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 26602, 114804, 9980, 157737, 66783, 69646, 37536, 161218, 68234, 94274, 34545, 34493,
    107872, 208658, 243484, 161799, 129149, 45736, 48817, 38795, 53403, 125509, 94839, 69335,
    42540, 100793, 111563, 42568, 10179, 46045, 64468, 34447, 163747, 48151, 69808, 68219, 486,
    10207, 247940, 79206, 357729, 389, 199227, 747, 129880, 11022, 34905, 150589, 938, 10331,
    64545, 39024, 189522, 27448, 103212, 185738, 139949, 27762, 311019, 64579, 52925, 66957,
    112186, 94559, 229286, 260760, 148695, 108358, 104417, 158207, 70919, 72786, 287455, 268233,
    158372, 124589, 95620, 70998, 64940, 80081, 290991, 28091, 70562, 44805, 140034, 35873, 35921,
    12248, 150892, 28685, 68525, 151035, 12162, 266554, 280990, 128759, 286201, 223207, 241230,
    209670, 197716, 301853, 17289, 303280, 171092, 244151, 109952, 28467, 28050, 49870, 11150,
    115864, 11988, 300573, 229069, 199782, 40548, 271379, 29299, 176012, 28446, 29312, 140196,
    130121, 40620, 248878, 97486, 111894, 104821, 322557, 320466, 163997, 200132, 330276, 206434,
    3965, 95744, 223594, 116379, 16447, 35637, 125816, 242339, 53009, 66530, 96597, 294100, 56298,
    56309, 123409, 226680, 255934, 170884, 118094, 130983, 111609, 54661, 280153, 15610, 344170,
    153347, 209653, 229766, 15731, 43282, 17327, 209354, 123823, 322371, 123434, 211037, 208547,
    85375, 117252, 278230, 252952, 35027, 97310, 12301, 269888, 12010, 147416, 196131, 272419,
    79973, 189560, 161375, 1238, 242835, 272526, 211590, 269976, 62125, 123266, 344221, 333738,
    147448, 40643, 272591, 209040, 55596, 3868, 314970, 46770, 180809, 81220, 13735, 220148,
    222828, 201642, 104683, 209090, 178099, 35564, 280406, 169194, 237053, 2165, 272771, 62228,
    201678, 82984, 44186, 14077, 167308, 178000, 381005, 151522, 270090, 348670, 96611, 130068,
    105358, 12594, 209208, 206615, 304101, 240580, 316153, 364426, 279376, 301919, 198698, 84666,
    84688, 83470, 83477, 126184, 4280, 74485, 102167, 343413, 105533, 285742, 16809, 66570, 16879,
    161579, 53111, 54629, 65539, 66835, 206017, 64220, 139497, 181035, 151799, 325047, 171193,
    51037, 35738, 196233, 364442, 220430, 270578, 144170, 312993, 162330, 137494, 3483, 113411,
    109896, 123806, 310274, 38465, 290040, 62400, 153501, 190306, 41233, 331543, 199952, 16063,
    261873, 409965, 118264, 244490, 171666, 335838, 235784, 310659, 63548, 234155, 368445, 383668,
    345021, 419474, 384581, 183319, 75636, 58295, 420969, 177125, 21626, 283551, 67965, 283632,
    412145, 345265, 384650, 334029, 88994, 341814, 326036, 231633, 376582, 126724, 173151, 326965,
    382257, 376777, 400545, 23498, 343608, 207527, 215676, 343616, 342295, 376796, 174192, 291981,
    410456, 160088, 174288, 318709, 345568, 382303, 280661, 277111, 408004, 432808, 92417, 419094,
    345778, 219850, 373309, 375908, 416189, 314666, 370437, 363645, 92957, 329307, 346009, 377500,
    333472, 381322, 138522, 416206, 395674, 234881, 277542, 354374, 394169, 246941, 324860,
    422508, 61339]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [49204, 48143, 26636, 10003, 93932, 93971, 157842, 34656, 106965, 49240, 270368, 34560, 10036,
    10080, 125665, 129455, 333723, 255597, 205427, 303816, 129760, 10702, 79603, 266574, 129860,
    180315, 258431, 48618, 529, 26849, 129739, 1264, 300358, 70967, 260897, 45275, 277884, 316936,
    14541, 103836, 147215, 11126, 35056, 28368, 300274, 189545, 74273, 101162, 222617, 164026,
    209510, 235714, 44194, 201135, 261377, 253550, 137029, 13394, 300350, 223046, 115115, 268393,
    4870, 132425, 273680, 144368, 65260, 206797, 201423, 201428, 119647, 172815, 227375, 168089,
    99782, 374491]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [93971, 63085, 10003, 78798, 100632, 52610, 48163, 93962, 34656, 106965, 37603, 129739, 34560,
    10036, 26849, 79314, 115467, 255597, 199486, 79603, 303816, 229272, 129760, 37958, 104286,
    258431, 240718, 300358, 79230, 48618, 150565, 180315, 344095, 70676, 30709, 46122, 28368,
    158124, 63706, 80432, 260897, 112373, 45275, 247867, 13658, 254512, 143365, 286262, 206797,
    78847, 260829, 68481, 11126, 300274, 67000, 293876, 49651, 114923, 112399, 101129, 260089,
    288083, 229376, 206314, 103611, 74296, 293613, 164026, 35602, 201135, 261377, 279900, 137029,
    149192, 74412, 304482, 212069, 187799, 115115, 407832, 170930, 229585, 351657, 38052, 98102,
    132309, 218128, 212423, 201409, 201428, 208226, 388173, 383598, 393543, 171705, 145080,
    317422, 398879, 291851, 172815, 390919, 58782, 259902, 215597, 289435, 155835, 219524, 353335,
    99782, 343850, 193233, 255516, 238831, 409780]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [49200, 63085, 93969, 98, 78798, 100632, 204, 157770, 39084, 52610, 48163, 34448, 125665, 93962,
    142063, 255597, 48479, 69780, 272382, 127365, 61599, 240718, 139869, 233571, 268004, 258431,
    161345, 129760, 281612, 67000, 258412, 150565, 129860, 39175, 254512, 94266, 115467, 147215,
    64162, 61706, 70967, 158124, 48618, 80432, 70632, 112373, 13658, 151109, 344093, 218128,
    94530, 68481, 95326, 299314, 1599, 293876, 27987, 206314, 365075, 74296, 96337, 293613,
    164026, 64995, 261377, 137035, 71487, 212069, 115115, 304500, 170930, 268393, 167220, 17122,
    236921, 273507, 312167, 201409, 317422, 420447, 398879, 355981, 283593, 387446, 155835,
    219524, 156410, 221935]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [93891, 49204, 48143, 34395, 49240, 106965, 93971, 10080, 68245, 39084, 93962, 157842, 10167,
    270368, 52610, 142063, 78798, 34560, 129455, 272382, 161345, 10036, 258412, 139869, 359955,
    127365, 53430, 79603, 10159, 204, 94266, 129860, 254512, 277884, 65260, 34448, 48204, 1599,
    108368, 48618, 112373, 293613, 209510, 50529, 3034, 66497, 110084, 71487, 13394, 54976,
    180958, 109582, 300350, 212069, 351657, 344093, 153398, 55439, 273251, 201409, 206146, 387446,
    343850, 411719, 412698]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [49200, 16, 114804, 166778, 157737, 63085, 66783, 98, 100632, 93969, 69646, 37536, 78798,
    157770, 78847, 93962, 69335, 129149, 161218, 42568, 277818, 38795, 10417, 61599, 48163, 49519,
    39084, 124454, 48151, 52570, 94266, 486, 100793, 34905, 938, 233571, 46045, 169517, 160760,
    175731, 103197, 10331, 115467, 150565, 52925, 129739, 161398, 53756, 39175, 272299, 64579,
    95620, 67000, 150912, 112373, 70676, 290991, 80432, 29299, 206314, 103437, 158372, 158124,
    44796, 320466, 13658, 69463, 74296, 164026, 13900, 288177, 226701, 109952, 97310, 30709,
    115864, 1447, 28361, 68525, 80412, 49651, 261314, 97486, 111894, 322557, 163997, 200132,
    223207, 344048, 151109, 252853, 293613, 71299, 50057, 129179, 178000, 380997, 130068, 80880,
    65474, 115115, 377568, 118090, 280426, 304894, 38052, 294872, 236921, 294884, 43282, 322635,
    303280, 38465, 179104, 211037, 208547, 199983, 201409, 123180, 35921, 64866, 12002, 147416,
    63706, 28446, 180811, 81140, 158496, 35564, 2165, 189342, 294082, 96576, 72117, 223641, 71487,
    105424, 181401, 74485, 16809, 147760, 170401, 113228, 54631, 65549, 66845, 54641, 73808,
    206017, 288323, 170930, 229585, 73892, 288362, 131054, 196631, 131098, 162330, 85068, 259412,
    171011, 253994, 16108, 313613, 341742, 288966, 344918, 99040, 422882, 186085, 177651, 317422,
    419474, 420447, 358415, 340590, 253343, 75636, 415883, 58295, 325712, 418838, 21620, 183568,
    363105, 361341, 338828, 341814, 390919, 231633, 289265, 429598, 382257, 215597, 307221,
    215676, 318639, 282222, 9216, 381438, 384817, 203741, 215951, 345568, 111080, 257594, 156327,
    156410, 363533, 277111, 408004, 219850, 216997, 370437, 363645, 346009, 383473, 258244, 93217,
    353579, 351495, 175392, 291464, 377200, 422508]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [243484, 311019, 68234, 42540, 49288, 34447, 94072, 37603, 300220, 34656, 125509, 255597,
    150589, 258431, 158207, 12065, 185738, 111563, 229272, 66957, 64545, 94531, 289952, 103212,
    94559, 208658, 53620, 27448, 139949, 64468, 300238, 70780, 150892, 70562, 70600, 12162,
    271379, 229286, 330276, 72893, 35602, 125816, 364442, 15731, 209354, 220378, 11481, 11150,
    377863, 28091, 300274, 1238, 128759, 166027, 49165, 14804, 170160, 12428, 13960, 201135,
    14077, 167304, 270090, 31069, 226680, 140452, 35738, 351649, 30178, 220430, 15610, 159492,
    190223, 229766, 113411, 362011, 17289, 116548, 153501, 306205, 187239, 283551, 67965, 367770,
    172815, 334029, 326036, 289435, 276401, 326189, 353335, 396406, 99782, 60444, 24087, 387251,
    168858, 25944, 409780, 395674, 141846]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [34401, 252741, 69659, 311023, 68234, 49248, 49288, 34447, 140003, 94109, 26904, 300220, 10280,
    34656, 94072, 11459, 188, 111563, 10700, 258431, 94531, 37603, 289952, 314898, 11481, 303816,
    112131, 53620, 35908, 109401, 330276, 220378, 39506, 28091, 1652, 176014, 161350, 229286,
    220430, 45204, 377863, 70780, 35950, 68506, 150831, 123186, 300274, 150892, 70600, 123217,
    3719, 176860, 81819, 81163, 13712, 163389, 13960, 107349, 201135, 236590, 164594, 116956,
    140452, 84860, 35738, 346554, 179558, 152646, 304565, 152747, 4906, 85198, 282133, 51113,
    123434, 358382, 372903, 380617, 67965, 172815, 192161, 398958, 9095, 276401, 225333, 387061,
    141846]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [9980, 49308, 94109, 311019, 206, 10466, 34545, 26904, 49248, 69804, 312797, 140003, 10207, 430,
    10280, 243499, 255597, 298920, 79564, 94559, 139939, 34448, 104134, 27730, 235146, 104094,
    64545, 109401, 27053, 112131, 12248, 158150, 222548, 268004, 69780, 49445, 35908, 53837,
    124589, 70600, 266483, 81819, 96337, 63444, 69062, 273558, 11150, 70780, 107071, 35950, 1599,
    68506, 12162, 3719, 176860, 128769, 13712, 72893, 170160, 13960, 64995, 71395, 107349, 201194,
    235549, 50927, 339841, 84860, 64234, 35738, 167220, 152646, 83823, 15731, 4906, 310274,
    282133, 51113, 102299, 179951, 372903, 256887, 380617, 67965, 281782, 402183, 367940, 99680,
    356546, 141846]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [9980, 49308, 243484, 94109, 311019, 204, 34545, 68234, 34447, 69804, 140003, 125509, 107872,
    94839, 34448, 255597, 150589, 312797, 258431, 64545, 94559, 127365, 111563, 368302, 103212,
    185738, 104094, 139949, 229286, 208658, 66957, 11022, 158207, 72786, 27448, 268004, 69780,
    49445, 35873, 35908, 70967, 12162, 271379, 104893, 170981, 54661, 229766, 15731, 273566,
    28091, 1599, 70791, 68506, 150892, 1196, 1238, 81819, 166027, 81220, 14804, 304208, 72893,
    170160, 96337, 64995, 107349, 14077, 270090, 53009, 209208, 67287, 64234, 171193, 167220,
    364442, 83823, 51113, 212665, 153501, 331543, 283551, 67965, 283593, 326036, 402183, 387446,
    207543, 99680, 219524, 433585, 156267, 225333, 25067, 377500, 277542, 207979, 61339]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [49200, 9980, 157737, 98, 63085, 166778, 100632, 37536, 78798, 93962, 27053, 157770, 129149,
    161247, 204, 78901, 48163, 38795, 49519, 52570, 127365, 140003, 94109, 10189, 49308, 42568,
    10207, 27008, 311019, 34545, 93987, 26904, 39084, 79085, 69804, 61599, 78989, 268004, 69780,
    34448, 100793, 48151, 312797, 10700, 34905, 255597, 281612, 10244, 104094, 222465, 53837,
    139939, 103173, 301762, 147215, 1208, 42785, 94559, 34824, 125568, 277855, 248571, 35921,
    150912, 28446, 221991, 104134, 185738, 235146, 64545, 112373, 368302, 111829, 95074, 235276,
    129739, 103197, 49445, 70676, 42725, 100998, 107071, 12248, 70967, 63291, 61791, 53756,
    158150, 28421, 236161, 94401, 94366, 1559, 35950, 80354, 158124, 62107, 63706, 1196, 39175,
    103437, 35027, 35908, 158372, 254350, 30709, 1447, 67000, 48951, 79539, 81819, 96337, 136573,
    300102, 151677, 236921, 94266, 64579, 123180, 1599, 1423, 28336, 266631, 124589, 293876,
    140332, 80432, 3719, 176860, 180809, 12793, 368887, 320466, 14804, 223207, 169175, 74296,
    344048, 177253, 270894, 293613, 237053, 201029, 104897, 54538, 223641, 71487, 130596, 72259,
    16523, 233734, 82575, 85650, 162169, 35719, 55804, 195429, 118090, 113341, 201733, 63444,
    69062, 273507, 15731, 167255, 310274, 273566, 85339, 117252, 199983, 266585, 64866, 168457,
    321885, 68506, 28361, 44796, 261314, 12843, 158496, 206438, 72893, 177357, 109700, 50488,
    64995, 113089, 40091, 380997, 235549, 169774, 14218, 294082, 72117, 149946, 130068, 226856,
    105360, 83058, 16448, 228260, 84580, 112769, 82600, 140797, 212069, 147768, 170401, 69243,
    107155, 65516, 132053, 170930, 268393, 64234, 171193, 243178, 311633, 170981, 167220, 17122,
    41166, 259769, 167573, 66611, 331722, 338277, 190248, 35746, 171212, 98185, 144227, 83823,
    43282, 4906, 4921, 241418, 226949, 187532, 253994, 117237, 117895, 102566, 274828, 127971,
    236194, 372808, 186085, 317422, 127172, 385505, 271809, 75636, 21438, 380617, 88641, 318350,
    345184, 21620, 419316, 283593, 21815, 380657, 183568, 188845, 390919, 33103, 275481, 281782,
    387446, 22624, 237893, 120553, 324276, 339210, 377401, 238066, 343327, 382257, 367940, 343209,
    215597, 37229, 241751, 155835, 219524, 433585, 384817, 297661, 222228, 411678, 276981, 277109,
    373309, 149750, 287187, 291205, 377500, 291464, 417366, 279103, 277542, 141831, 242788,
    422508, 138645, 207979, 61339]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [111295, 66783, 114804, 243484, 69646, 94839, 69335, 34447, 161218, 107872, 42814, 160760, 486,
    161398, 70647, 157947, 95620, 272368, 217604, 938, 27762, 208658, 64064, 158207, 68525, 48618,
    1238, 27448, 10331, 330958, 139869, 64162, 290991, 115864, 151035, 12162, 70632, 176012,
    189560, 111894, 277924, 13900, 201678, 178000, 110084, 242434, 123806, 252952, 61706, 147416,
    150892, 196131, 80412, 72786, 79967, 81140, 163997, 200132, 304208, 107349, 14077, 3034,
    270090, 123616, 209208, 273326, 83075, 31166, 143846, 303259, 17901, 83286, 31254, 226678,
    50927, 54631, 280426, 73892, 171011, 38465, 211037, 85367, 201409, 206146, 154323, 275169,
    415883, 283551, 387836, 338813, 88994, 376582, 289265, 329785, 320967, 352963, 376746, 336487,
    373108, 360026, 343286, 9216, 279983, 428660, 238629, 408004, 92417, 269545]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [111295, 26610, 63070, 114804, 66783, 69646, 10466, 69335, 64479, 49248, 10280, 94146, 277818,
    27135, 243499, 161398, 272368, 222548, 45764, 124454, 430, 11241, 312118, 78847, 160760,
    10417, 112131, 272156, 96382, 115856, 95622, 150894, 68525, 79967, 109401, 79564, 142789,
    82891, 186389, 178000, 187176, 38492, 129167, 290991, 70600, 94678, 217604, 163997, 13712,
    277924, 163389, 13960, 71395, 107349, 115992, 243661, 201194, 143846, 50927, 54631, 229585,
    131098, 4853, 110258, 123806, 38465, 179951, 226701, 211037, 201409, 415883, 256887, 88623,
    420967, 21835, 289265, 376746, 289429, 281870, 203741, 276490, 135279, 356546]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [26610, 63070, 252724, 114804, 150245, 34776, 180179, 27135, 10466, 45764, 49248, 64479, 63165,
    34560, 66339, 10213, 94146, 126931, 430, 243499, 104342, 222548, 160760, 112131, 139869,
    247672, 44598, 150894, 79967, 96382, 78847, 11241, 330958, 114968, 304208, 187176, 38492,
    37623, 129167, 61706, 299314, 70803, 12002, 70600, 95671, 70632, 189560, 142789, 116182,
    222786, 13712, 82891, 103644, 28914, 13960, 201084, 116355, 107349, 115992, 201194, 66497,
    110084, 137074, 31166, 217995, 143839, 14393, 277991, 242434, 17901, 96841, 226678, 50927,
    229543, 17023, 85726, 46515, 151903, 131098, 4853, 113410, 110258, 29166, 273593, 201409,
    274860, 224521, 154323, 417437, 88623, 21599, 387836, 407224, 208389, 387865, 284063, 289429,
    281870, 379659, 276490, 257915, 135279, 25805, 308676]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [93895, 111295, 26664, 34776, 243484, 63165, 34560, 252724, 68278, 94839, 69646, 107872, 34447,
    161260, 142063, 158175, 48479, 94146, 243499, 104342, 247672, 10213, 68296, 139869, 44598,
    1238, 27448, 208658, 11241, 79451, 330958, 79967, 70632, 70647, 3034, 113410, 252952, 64162,
    158207, 61706, 115864, 70803, 196131, 72786, 48618, 12162, 189560, 54008, 376032, 304208,
    116355, 270090, 66497, 123616, 80880, 110084, 209208, 165871, 303259, 242434, 83286, 273059,
    129347, 56327, 96841, 226678, 50927, 4853, 393428, 123806, 273573, 273593, 32962, 387836,
    283632, 338813, 376582, 309998, 376796, 281956, 279691, 363471, 279983, 265232, 412414,
    428660, 92097, 135279, 269545, 308676]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [49200, 48143, 9980, 98, 69646, 93962, 157770, 78798, 34493, 233547, 243484, 150244, 124416,
    48479, 27045, 78901, 161247, 10179, 140003, 38795, 204, 69335, 10213, 260663, 34545, 127365,
    48817, 39084, 27008, 52610, 107872, 311019, 48502, 157947, 94200, 268004, 69780, 125509,
    312797, 68245, 68278, 48151, 100793, 34560, 79032, 142063, 53430, 208658, 236137, 331602,
    255597, 10207, 10244, 103173, 125665, 34905, 229286, 104094, 34694, 10331, 27762, 222465,
    27448, 185738, 360396, 94839, 79451, 303814, 42785, 272368, 217604, 39175, 49445, 48204,
    139869, 61706, 221991, 389, 94266, 281612, 64545, 94530, 53564, 35921, 64940, 112373, 34447,
    147215, 70967, 72786, 28446, 70647, 217585, 12248, 147416, 1196, 199774, 48618, 1208, 365075,
    34448, 64579, 64162, 35027, 35873, 158207, 35908, 1559, 260958, 95622, 79967, 12162, 266554,
    176012, 280969, 304208, 223207, 170160, 96337, 254512, 209208, 13394, 164501, 300102, 278086,
    242434, 278124, 117252, 42725, 158372, 299314, 80609, 115864, 1308, 196131, 67000, 272419,
    151035, 208816, 70632, 189560, 161375, 28421, 1238, 97486, 111894, 101156, 14804, 72893,
    344048, 270894, 280406, 237053, 2165, 96464, 209510, 272790, 163141, 178000, 3034, 270090,
    139092, 110084, 105358, 54976, 72259, 190054, 50700, 187160, 162169, 35719, 102167, 212069,
    236709, 84796, 115115, 206017, 51037, 335419, 15731, 393428, 241418, 178373, 153398, 310274,
    84012, 85367, 117237, 252952, 95326, 1599, 269888, 70791, 124589, 140324, 44760, 71075, 79973,
    261314, 81819, 72839, 303926, 200132, 13735, 272751, 209090, 247993, 351841, 71870, 116355,
    14077, 123341, 54538, 66497, 96576, 211559, 272872, 72117, 31045, 130068, 12594, 137064,
    273347, 270124, 46892, 31166, 143846, 186407, 303259, 261604, 178272, 17901, 312744, 270153,
    319469, 83286, 31254, 240580, 126139, 195429, 226680, 83470, 83477, 255417, 67209, 161579,
    170401, 4363, 346766, 54631, 65539, 126255, 66845, 304500, 15395, 41082, 118094, 72614,
    139497, 67287, 268393, 151816, 163247, 17122, 41166, 229613, 137460, 167573, 236921, 273507,
    190248, 35746, 98185, 123806, 171011, 153447, 105783, 132425, 273566, 123823, 211037, 206146,
    182846, 128995, 127971, 274860, 377328, 224447, 230954, 345021, 127172, 41695, 186473, 231250,
    21307, 408929, 75636, 415883, 364637, 318350, 355981, 283551, 419316, 283593, 283632, 338813,
    345265, 188845, 356050, 408166, 376582, 281782, 387446, 22624, 89943, 120553, 324272, 377401,
    326120, 287305, 264379, 343573, 309998, 343327, 90575, 363912, 155625, 382257, 289369, 23498,
    346214, 155835, 373108, 360026, 343286, 60355, 193220, 286552, 222228, 363471, 406676, 265232,
    77762, 428660, 276981, 238629, 174910, 385455, 277111, 408004, 431288, 411719, 373309, 217003,
    221935, 377500, 381322, 291254, 394169, 242788, 324860, 138608, 422508, 207979, 61339]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [93891, 111295, 34395, 93971, 49240, 270368, 78827, 129149, 109185, 106965, 161799, 38924,
    320560, 68234, 104417, 103212, 11723, 54008, 37536, 46045, 94274, 93987, 486, 129455, 11150,
    139949, 157842, 79603, 150589, 49526, 343375, 53009, 66530, 209572, 71487, 277884, 171092,
    69751, 123180, 80081, 150768, 12325, 189545, 108368, 29299, 74296, 3965, 151109, 62228,
    255713, 54561, 242339, 294100, 56298, 269693, 83075, 280802, 147676, 140694, 268628, 127088,
    73312, 226905, 97848, 50795, 351657, 270578, 113411, 322635, 16063, 261873, 231633, 329785,
    430903, 90582, 128347, 330639, 276926, 388749, 257856, 382425, 419094, 279809, 412698, 354374]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [111295, 166778, 66783, 63085, 157737, 129149, 37536, 69804, 109185, 94109, 49308, 68234, 61599,
    10702, 189522, 103212, 49519, 161218, 320560, 938, 236161, 94274, 38924, 93987, 486, 277855,
    158124, 53756, 69751, 46045, 123180, 63706, 293876, 150589, 49526, 116182, 53009, 66530,
    223641, 294100, 71487, 170981, 85339, 107071, 71058, 68506, 1447, 63291, 150892, 29299,
    158150, 368302, 81140, 74296, 151109, 293613, 201678, 235549, 169774, 294082, 149946, 226856,
    239639, 83075, 147676, 233734, 226905, 82600, 140797, 288323, 243178, 73892, 113411, 17327,
    312167, 16063, 201409, 261873, 154323, 275169, 231633, 329785, 156267, 330639, 279983, 388749,
    146392, 149750, 417366]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [93895, 26664, 111295, 166778, 63085, 34776, 94109, 78827, 49519, 61599, 161218, 38924, 53837,
    236161, 70295, 129149, 93987, 277855, 44598, 139939, 252724, 44612, 94366, 129739, 64064,
    266631, 80354, 63706, 79539, 54008, 49526, 71487, 170981, 104342, 129167, 123180, 30709,
    70803, 150768, 68506, 1447, 158124, 53756, 44796, 116182, 376032, 235549, 169774, 14218,
    294082, 66530, 149946, 229650, 223641, 226856, 239639, 83075, 16523, 165871, 82575, 85650,
    151677, 50927, 55224, 3534, 113410, 17327, 16063, 117895, 387836, 330639, 297661, 281956,
    279983, 276926, 412414, 146392, 92097, 149750, 165769, 402337, 417366]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9937]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo8.R09.PosY
