/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R09Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R09.PosY
/-- Packed bitset 0 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask0 : Nat := sunMask% [
  "ffffff11ffff11ff5f1ffdff91fd5f1ffd5f7fff7g13/55ffffddffdf33ff7fffffff19ff5f7fff7f33ff7",
  "ff5fdff15ff7f91ff5f5fdfff111f5f5fdf7f911f5f111f5g13/191fff5f5fff733f7fbbbfffffffff555f",
  "ff7f7f7f11df5f351fff999fdfbffbff1f9fff1f1b5f1f9d5fbf3f7f1f1d5f7ffb7fffffff5f5d5fffffff",
  "df9fdf3fbf7fffffff5fff5f5f5d7f1fdbff3f19ffffffffd1f95fd1bfff513b5f5fb95fddfddf717d7fff",
  "bb7fffffff51395f557dff533f7f73ff7fffffff517f5f5d7d7f51f95f7539ff513f5f9ff9dff19fff191b",
  "5f1f995fb33b7f111d5fffbb7fffffff1119df7f7fff111f5f3bbg15/dd5d7f11d95ffff9ff111f5f95f9f",
  "f11ffff11fb5f5ffb5f91f95ff1fd5f7ffb7fffffff71f95f77ffff33ff7ffbg10/11ffdf5dfdff31fddf3",
  "5f9ff11ff7f91f97f11ffff55ff5f1fbf5f9139df117d5g13/577d5f7f7dff153f5f33bf7fffffff517fdf",
  "5dfd7f11f95f373bff557f5ff3fb7f77ffff3f3b7fffffffb33b7f777f7f7fbbffffffff33ff7f777fff3b",
  "3f7f33bf7fffffff337f7fff7f7f73fb7f37fbfffbbffff7ff7fffffff57df5f5fdd5fd7dd5f57df5f7fff",
  "7fffffff57dd5f57fdff57df7f77ff7g13/5fdd7f57dd5f77ddff57df5f99f9df999fff999bdf9f9fdf999",
  "9df999ddg19/ddddff99bfdg13/bbffffddfdffffffffbd9fff999fdfffffff119fff115b5f5f9d5f9f9d5",
  "f139d5f7fbb7fffffff511fff5f5fff333f7f37ff7fffffff115f5f5d5d7f11d9ff373fffffffff91f9dff",
  "19fffffffff1f995ff1595f191d5g13/555d5f77ffff111f5f33bf7fffffff99dfdfffffff51d95f3519ff",
  "5f1f5g13/191b5f3f997f9d1ddf193d5fffbb7fffffff1919dfdd5dff7bff7f3bbfffffffff3d5f5ffffff",
  "f1bd95f3d19ff191f5f9ff9g10/9bff1f9fff9f99ffffffff7fbfffffffff3f99ff5fddff1f9fff3fbg11/",
  "dfffffddfffff9ffbf99ff1f9fffb7fbff159fff555f5fffffff951b5fffffff7fbb7fffffff1f195f555d",
  "ff373f7f3fbf7g13/ddddff35d95f3519ff159f5f9ff9ffffffffb99bffbfbfff9bbbg21/dddffddddff99",
  "g16/d9dfffdfddff99d9ffbd99ff999fff9ff9df919fff111bdfff99dfd55ddf999ddf7fbbffffffff1119",
  "df755dfff15fdf33bfffffffffbf5fdf5f5dff11d9df3d19ff911fdfd5fd5f5fffff555fffdfdddff77f7f",
  "755d5f7fff7g13/555dff555f5f77ff7fffffff555f5fddddff77dd5f775dff55ffdfb1f95f35bfff7f5f5",
  "f7fdd7fb1195f315d7f7fbb7fffffff39195f755dff311f5g14/55f5fffffff31dddf35ffff71ff5ffffff",
  "ff19ffff13b7ffff97ff119fff11d7fffbf7ffffffff33b7ff55dfff11f7ff7ff7ffffffff15f7ffd7d7ff",
  "9d9fffd19fff91f7f99f95f19bfff193b5f9fb9ff99395f19bd5g25/193f5f3bbf7g13/ddfdff5dfddf3d7",
  "fffffffffd9f9ff119fff1f1b7f1f997f91197f111d7f7fbb7fffffff33ffffd5ffff1f5f7f33bf7ffffff",
  "f915f7ffd5d7f5fdd7ffd99fff11f7f9ff9df55dfff5f5f7f1f99df9119ff131d5fffbbffffffff999fdf5",
  "55fff333f7f33bf7fffffff117fff5d5d7g13/131f5f93f95f31ffff91ff5f1ff95f91f95f11fd5f7ffb7f",
  "ffffff1ff95fddfdff91ff5f33ff7fffffff33ff7f7g17/99ffdf"]

/-- Packed bitset 1 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask1 : Nat := sunMask% [
  "g102/bg33/dg118/bg180/dg15/bbffffbbffdg19/bbg10/bfdfffbg33/dfffdg22/bdfffffdffffdg48/d",
  "g10/dg36/dffffdfffffdg23/dffffffdg17/dg10/dg12/dg49/bg11/bg17/bg59/dg26/dffdg23/dg26/b",
  "g18/dfdffbdfdg33/dg37/9fffdg23/dfffffdg33/bg67/dg45/bg13/dg45/bbffffbffffffdg16/bfffff",
  "fdg35/dg38/dfbg21/bfbfffffffff9g41/bg116/bg23/bg32/9g17/dg32/9g16/b9dfdfffdg28/dffffff",
  "dfffbg33/9fffdffffddg16/ddg10/dg30/dg28/dg12/dg28/9fffffdg17/bg54/dg34/dg23/dg35/dg17/",
  "dg16/bffffffddfdffdg26/bfffdfffbg24/dg38/dfffffdg17/bg29/9g32/dg17/dffdffffffffdg50/dg",
  "17/dg113/"]

/-- Packed bitset 2 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask2 : Nat := sunMask% [
  "g255/bg180/dg15/bbffffffffdg31/bfffffbg33/dfffdg22/bffffffdg53/dg52/dfffffdg23/dg48/dg",
  "241/dfffdg73/dfffdg237/bbg11/dg23/dg74/dg35/dg158/bg23/bg32/dg50/9g17/bffdfffdg28/dg10",
  "/bg33/dfffdffffddg28/dg72/dg28/9g78/dg129/bg47/bg69/dg47/dg53/dg77/dg113/"]

/-- Packed bitset 3 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask3 : Nat := sunMask% [
  "g255/bg180/dg15/bfffffbbffdg31/bfffffbg33/dfffdg29/dffffdg48/dg107/dg244/bg20/dfffdg73",
  "/9fffdg29/dg33/bg173/bfffffbffffffdg23/dg74/dfbg33/dg41/bg116/bg23/bg32/9g71/dfffdg39/",
  "bg33/9fffdg215/dg129/bg39/bfffffffbg69/dg101/dg59/dg17/dg113/"]

/-- Packed bitset 4 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask4 : Nat := sunMask% [
  "g136/dg299/dg15/bbffffffffdg33/dfffbg37/dg22/bdfffffdg53/dg47/dffffdfffffdg23/dffffffd",
  "g103/bg17/bg59/dg26/dg72/dfdfffdfdg71/9fffdg29/dg147/bg59/bbffffbg30/dg74/dfbg33/9g41/",
  "bg242/bdfdfffdg28/dffffffdg37/9fffdg142/dg72/dg34/dg23/dg70/bg39/bfffffffbg69/dg47/dg2",
  "45/"]

/-- Packed bitset 5 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask5 : Nat := sunMask% [
  "g136/dg325/dg33/dfffbg37/dg29/dg53/dg52/dfffffdg23/dffffffdg41/dg61/bg17/bg161/dfffdg7",
  "3/dfffdg177/bg96/dg74/dg35/dg287/dfffdg73/dfffdg34/dg30/dg41/dg107/dg34/dg23/dg53/dg26",
  "/dffdg30/dg73/dg47/dg53/dg77/dg113/"]

/-- Packed bitset 6 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask6 : Nat := sunMask% [
  "g120/7fffff5fffffd33fdf57ffdg13/1b7fff5f7fff773fffbbg10/57g22/bbbg15/7fffff3g17/7ffbff",
  "ffffff7g17/bg11/7fffff7g135/dg15/bffffbbbfff5g17/1g11/d3fdffbbg16/dfdg15/7ffdg23/dff7f",
  "ddff7fddg14/7fdfff7fffff7g17/3ffdg20/3fffff5g20/dff339dffffddg14/77dfffffdfff53fdffbg1",
  "1/1ffdffffdg140/7g17/57g19/dff57fdg29/dg38/9fffdfdffbdfdfffdg25/9fffdg37/9fffdg21/bfff",
  "ffffdfffffdg15/7fffff7fffffbg19/dg26/1fddg17/dff37dfffdfdg20/77ffff953fdg17/dg45/bffff",
  "ffdfffdfddg14/d3ffffffdg21/dg24/7fdg19/1fffffdfbfffffffff7g11/bfbfff5fffff9fbg39/5g138",
  "/bfbg21/dffffdfffff9dg16/d9ffffdg35/7fffffffbfdfdf7fdffdffdf7ffbffffffff1fb9ff75fdfff5",
  "7fdfbbg10/bfffff5ffdg14/933fdg121/7fffff7g11/7ffdg14/7ff9ff7f7g45/7fffdg26/33bg21/33bf",
  "ff57dg21/9g23/bg22/bfbg39/bfffffbbbg40/dg16/9g11/ddg16/bfffffddg22/9ffffffdg17/bg22/df",
  "ffffdg24/dffffddg23/dffffddg16/dffffffffddg13/5fffdfd7fdffffffff7g14/dffddfdffd5ffdg43",
  "/"]

/-- Packed bitset 7 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask7 : Nat := sunMask% [
  "g255/bg180/dg15/bfffffbbg40/bg37/dg23/dfffffdffffdg48/dg367/dfffdfdfffdg73/dfffdg29/dg",
  "33/bg67/dg105/bg12/dg23/dg74/dfbg33/dg41/dg140/bg32/9g17/dg51/dfdfffdg73/dfbfdg215/dg1",
  "29/bg39/bfffffffbg69/dg95/dfffffdg59/dg17/dfffffffffdg17/dfdg32/dffdg47/"]

/-- Packed bitset 8 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask8 : Nat := sunMask% [
  "g126/dfffffdfbfffdg17/dg17/bbg10/dg47/bg20/bg180/dg15/bffffbbbg21/bg14/dffbbg18/dg18/d",
  "g23/dfffffdffffdg17/dg30/dg20/bfffffdg77/dg262/9fffdfdffbdfdg33/dg37/dfffdg29/dg33/bg4",
  "6/9g29/dfdg26/dfbg76/dg17/dfffffffdg21/dg26/dg19/9fffffdfbg21/bfbfffffffff9fbg39/dg162",
  "/dg10/9g17/d9ffffdg47/dfffdg19/9fbffffdffffffffdfbbg34/dbbfdg215/dg50/bbbg27/bg46/bfbg",
  "46/bbg40/dg28/ddg23/dg29/dg46/dg30/dg23/dffffddg40/dfffdfdg26/dfffffdffdfffdg43/"]

/-- Packed bitset 9 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask9 : Nat := sunMask% [
  "g126/dfffffffffdfdfffdg13/dfffffdg11/bg11/dg47/bg20/bg180/dg15/bg47/bg18/dg18/dg23/dff",
  "fffdffffddg16/dg30/dg51/bg315/9fffdfdfffdfffffdg25/9g41/9fffdg29/dg33/bg19/dg85/9fbg65",
  "/bg13/dg15/bffffffdg48/dg19/9fffffdfbg23/bfffffffff9g41/dg245/dfffdfffffdg31/bg35/9fbf",
  "dg215/dg51/bbfffffdg68/bfbg45/bfbg57/9g11/dg23/dg71/dfffffdg29/dg29/dg27/dg13/dfffdfdg",
  "29/dffdffdg47/"]

/-- Packed bitset 10 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask10 : Nat := sunMask% [
  "g136/dg118/bg180/dg15/bg43/dfffbg37/dg23/dfffffdffffdg48/dg47/dffffdfffffdg23/dffffffd",
  "g17/dg163/dg26/dg72/dfdfffdg35/dg37/9fffdg21/bfffffffdg33/bg173/bg29/bffffffdg48/dg25/",
  "dfbg23/bfffffffff9g41/dg241/bfdfdfffdg10/bg17/dffffffdg19/dg17/9fffdg142/dg17/bg54/dg5",
  "8/dg70/bg47/bg69/dg17/bg29/9g53/dg59/dg27/dg17/dfdg32/dffdfffdg43/"]

/-- Packed bitset 11 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask11 : Nat := sunMask% [
  "ffffff11ffff57ff5fffffffb3ffff3fff5f7g17/55ffffddfffffbg10/9bffff7fff7f33ff7fffffff17f",
  "ffff3ff5f5fffff57ff5ffffffff3ff5f375f5g13/1f7fff5f5fff777f7fbbg10/575fff7f7f7f17df7f3f",
  "5fff9bdfdfffffff1fffff5g11/bf3fffbf3fff7g13/7fffffffffdfdfffbfbfffffffff7fffff5f5fff1f",
  "dbffff9g121/dff1ffffffff5ffffffff3fb7fffff5g14/1fbdffffffffdff7g26/3fffffffbfff7ff5ff5",
  "ffffdfffff5fff7fffffff91f95fffffff7fff7fffffff71fb5f77ffff77ff7ffbg10/13ffdfffffffb1fd",
  "dfffffff13ff7ff1fffff5fffff7ff5ffffffff13dfff77f5g14/77fffff7ffff57ffffbbg10/37fdffffd",
  "7fffffffff7bg14/77ffff7fff7fffffffb3bb7ff7ff7fffbfffffffff37ff7f77ffff3ffffffbbfffffff",
  "ff73ffffffff7f7bfb7f3ffbfffbbffff7g10/dfffdg13/77dfdf7g11/d7ffdf57ffffdfdg23/ddffdfddf",
  "f7g17/9fffffdfffdfffffff9f9fdfbf9g21/dfffff9fbg15/bg17/bfffff9f9fdfffffff99ffff77ff7ff",
  "fffffdfdf5f37g16/557fff5f5fff3fff7fbg11/93df5f5d5f7f11dfffbfbg10/3fffff3g17/bfbff3f3g1",
  "6/77fffffffff373f7fbfbg10/bg11/bfbffffffff7fbf7g13/5fff5g13/3d3f5fffff7fffffff193fdfdd",
  "5fffffffffbbbg11/5f5fffffff1bd95fffffff1bdf5g25/9f99g22/bbffffffff9fdfffbfbg11/dfffffd",
  "dffffffffbf9dffdffffff7ffff55ffff57g11/5ff5g19/5fff5f55dfff777f7g19/dddffff5ff5f7f5fff",
  "57df5g115/95ffffdfffdfffffffd55ddfbddfdf7g17/75fffff55fffbbg16/5f5dff33fbff7f5dff939fd",
  "g110/1ff7f75g22/75ff7f7fff7ffffffff93b5f7f7fff75df7g14/75fffffffff75ddff7fffff73ff5fff",
  "fffff1fffff7ff7ffffffff15bfffd5f7fffff7ffffffff37b7ff55ffff5g17/35g10/9d9ffff59fffbff7",
  "ff9ff5fffffff5fff5fffffff9ff95f3dbf5g31/bbbg16/dfdff5ffddf3f7g10/dffff11ffffffff7g13/3",
  "5ff7f7fff7fffffff33ffffddg22/93ff7ffdffff5fff7ffffffffbff7fffffdff7ffff5fff7fffffffd77",
  "fff373f7fffbfffffffffddbfdf555fff373f7g13/337fff5fdf7g13/33ff7ffbffdf31ffffd7ff5ffffff",
  "f9ff9ffb5ffff7fff7fffffff1ffb5fddffff95ff7fbbg34/bbffdf"]

/-- Packed bitset 12 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask12 : Nat := sunMask% [
  "g124/5g11/5fff7f7g15/7fffff7fffff7f7g23/7g25/3g19/7fffff7fff7g13/7g15/bg11/7fffff7g135",
  "/dg11/5g11/7fffff7g29/7g41/5g17/7g10/d5g11/7g41/dg51/bdffff7fdg15/7g11/7g19/dffffd7g31",
  "/7g15/7fffff7g13/3g11/3g17/7g41/dg17/7g23/dg32/dg26/bfffffdfffdfffffffdfffdg31/bg41/9f",
  "ffdg17/7g11/5g21/7g13/7g17/5g87/7f7fffbg55/5g23/7fffffffff3g55/5g25/dfbg23/bfffffffff9",
  "g275/dfffdfffffffdfffdfffffdf7g25/7fffbg17/5g17/9fffdg113/7f7g23/7fff7g16/bffff7g45/7f",
  "ff5g27/7g147/bfbg45/3g23/7fffff7g11/bfffffdg23/9g45/7fffffffff7fffff7f7g21/7g49/7fffff",
  "ff3fffffffff7g10/bffffffff7fff7g10/bffffffffbfff7g43/"]

/-- Packed bitset 13 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask13 : Nat := sunMask% [
  "g120/5fff7ffffffff3ff5f3fff5g13/1f7fff5fffff77ffffbbg10/57ffffffff7fffffff7g23/7g13/7f",
  "ffbg19/7g27/7fffff7g135/dg44/5g11/dg41/7ff5g26/7ff5g26/7fffff7g17/7ffdg20/3ff7ff5g23/b",
  "bfffffff5g14/77fffff7ffff57ffffbg11/7ffdffffd7fffffffff7g21/7fff7fffffffbbfb7fffff7g14",
  "/7g10/3ffffffbg10/77g16/7ffffffbg16/dg17/7g23/57g68/dfffffff9fffdfbg23/dfffff9g41/9fff",
  "dg17/7g33/7fffff7g25/7g26/3g23/bffffbg29/b73fffffbg33/7g21/5g14/dff5fffff7ffffffffd3ff",
  "fff7g49/5g25/9fbg23/bfffffffff9g41/dg245/dfffdfbdffdf7g24/57fffbbg16/7g11/7f7fff93bfdg",
  "110/7ff7g25/7fff7g89/7ffffffff37bffffff7g14/37bfff57g41/7dffffff7ffbg22/bfffffbg35/bbb",
  "g69/3dg17/3g28/dffffffdg17/bg116/dfffffffdfffdfffffffdg11/7fff7g13/dfffffdg47/"]

/-- Packed bitset 14 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask14 : Nat := sunMask% [
  "fffffffdffffdfffdg17/dg19/dfffffdffffffbg10/dg23/dg17/5g17/7fffdg13/7f7fffdfffff777fff",
  "fbg10/57ffff7g11/7fdg35/bg193/dg44/dg70/dg12/bg14/7ffffffffbfffff7fffff7fffffbg10/d7ff",
  "dg20/3fffff9g23/bbfffffffdg14/77g10/77ffffbg11/7ffffffff7fffffffff7bg15/7ffff7fff7ffff",
  "ffffbffffffff7g14/7fffff7ffff7ffffffbg10/77ffffffff7fffffff7ffbfffbg16/dfffdg13/7fffdf",
  "7g12/7fffff7g269/bfffffbg17/bg42/bg33/7fff7g13/dfffdg32/9bfffddg46/dbdg29/bg23/bg11/df",
  "ffffbg17/dg11/9g16/dg40/7fffffdffffff77g21/dddfffffffff7fdg142/7ffffffffdf7g24/75ffffb",
  "g16/5f5fffffffff7f5fffdf9g112/dff7ff5g22/7fff7f7fff7g19/77dg52/1ffffffff7ffffffff37fff",
  "ffff7fffff7g14/5fffff7g17/7g18/59fffffffffbff7fffffff7fff7g13/7g65/7f7g16/5g22/7fff7g1",
  "4/7g29/7ff7ffdg17/bg119/1ffffffffdg19/7fff7fffffff7ffffffdfffff7fffffbg35/bffff"]

/-- Packed bitset 15 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask15 : Nat := sunMask% [
  "ffffff77ffffffff7g19/7g18/7g32/7g13/7g21/5g15/7f7g15/7g10/77g16/7g18/7ffffbdfdg33/7g17",
  "/7g27/7fffffff7g11/bg121/dff5ffffffff7ffffffff7ff7fffff5g14/bfbg47/bfff7ff5g26/bffdg11",
  "/7g20/7g17/3ffdg20/3fffff9fffff5g17/bbfffff7fdg14/77g10/77fffffbg10/3fffffffd7ffffffff",
  "f7bg14/77ffff7fff7ffffffff3ffffffff7g14/7fffff7g22/73g16/7ffffffbg16/dg17/7g18/7fffff7",
  "ffffffdg33/7g145/dfff7g19/7g31/5g15/bg10/bg28/7g30/7g44/7g17/5g33/3g17/bg35/df5g25/df9",
  "g23/bg11/dfffffbg17/dg11/bg231/dfffffdfffdfffffffd75fffffdfdf7g25/5g23/7fffffffff7f7ff",
  "fdfffdg115/77g22/7fff7f7fff7g20/7g17/7g16/7g18/1fffff7ff7ffffffff75fffffff7fffff7g14/5",
  "fffff7g17/bg18/79fffbff7ffbg10/dfffdg17/dg50/dfdg26/51ffffffff7g13/7fff7f7fff7fffffff7",
  "7ffffdg24/3ff7ffdg17/bg11/7g17/7g29/5g23/7g23/7g20/7g19/7fff7g67/"]

/-- Packed bitset 16 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask16 : Nat := sunMask% [
  "ffffffb3g26/7g20/7g10/b3g11/bffffffff7fffff7fffffffbffffffdff5g20/37f5fffff7g15/7fffff",
  "7ffff37f7ffbg11/7g14/7ffffffff9ffdfffffffbfbg17/7g23/7g11/bfffbfbg21/bg20/b5fdg17/dfff",
  "dfffff7g16/b7fd5ffffffff7ff7g10/d7ff7ffdff7g13/d5ff7g26/7ff7fdfff5g13/bfbbffffffffdfff",
  "5fffbg25/7fffffffb1ff5ffffffffbg17/7ff5g11/7g20/3fffffbg11/3ffdg20/3fffff9ff7ff9g17/bb",
  "9ffff7ddg15/7ffffffdffffff5ffbbg10/bfffffdfd7g15/7f5ffbff7ff7g17/3g22/b3ff7ff7ffffbfff",
  "fffbg10/b3ff7g11/7ffffffffbg28/d7ffdfdg23/d7fdffd7g25/dg21/9fddf99g16/dfffdfdffdg26/bb",
  "g17/bfffffffdg14/99ffdg29/7g11/7ffffffff33g11/7f7ff7g11/3ff7g57/7g28/77ffff3bfffffffff",
  "bbg24/7f7g41/7fffffffff3bffff7dg10/bg13/5g11/7g11/5g25/dfbg23/bfffffffffdfffffbfbg33/b",
  "g227/d5g16/d77fdfdfffdg29/dg37/dd7fdfffffffdg18/7ff7ffffddg25/dfffdff7g11/7ff7ffdfdfff",
  "fff7fffffffd5ffdfffffdg27/7d7g15/7b7fff7fffff7f7g17/5g23/5ffffffff1g25/d7fffff7g14/dfd",
  "fff33f7g14/bfffffffd7g14/bff7ffffdfff9g22/dffddg25/bbffdfbbbg16/dfdg21/9ffff99g22/df7f",
  "7fffff7fffffffb3ffffddffffff7f7g13/93ff7ffdffffffff7ffffffffd7f7ffffffff7g17/77fffff7f",
  "7g20/57g22/7g23/77f7g109/"]

/-- Packed bitset 17 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask17 : Nat := sunMask% [
  "ffffffbg95/bg33/dg191/dfdg17/dfffdg73/dg35/dg20/bg54/dg29/dg53/dg52/dfffffdg23/dffffff",
  "dg41/dg49/bg11/bg17/bg59/dg26/dg56/dg17/dfffdfdg71/dfffdg267/bffffffdg10/bg63/dg25/bg5",
  "1/bg227/dg17/dfffdfdg71/dfffdg34/dg68/dfffdg34/dg17/bg113/dg80/dffdg152/dg245/"]

/-- Packed bitset 18 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask18 : Nat := sunMask% [
  "ffffffbg95/bg33/dg85/bg257/bfbbg16/bg37/dg29/dg53/dg52/dfffffdg23/dg48/dg49/bg11/bg17/",
  "bg59/dg23/dffdg56/dg17/dfffdfdg71/9fffdg177/bg89/bffffffdg10/bg37/dg25/dfbg23/bfffffff",
  "ffdg41/bg227/dg17/dfffdfdg71/dfffdg113/dg28/dg17/bg54/dg34/dg23/dg80/dffdg26/bfffffffb",
  "g45/bg23/dg17/bfffffdg23/9g245/"]

/-- Packed bitset 19 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask19 : Nat := sunMask% [
  "fffffff7g47/7g32/7g69/7g10/77f7g14/7g23/bffdg51/7g17/bg172/7ff7fffff5g16/bg12/7g38/3ff",
  "5g29/dg11/7g20/7g17/3ffdg20/3fffff9ff7ffdg17/bb9ffff7fdg15/7g13/7fffbg10/bfffffffd7g15",
  "/7f5ffbfffff7g17/3g23/7fffff7g23/3g23/bg59/7fffff7g203/77g13/7g14/3ff7g86/7g17/bg26/7g",
  "51/3bg16/bg37/5g25/dfbg23/bg17/bg261/d7g16/d77fdfffffdg67/df7fdg141/7g17/7bg10/7g52/1g",
  "26/7fffff7g14/dfffff73f7g14/bg23/bff7g35/dg50/dfdg21/9ffffd9g26/7fffff7ffffffff7ffffdd",
  "ffffffff7g13/d3ff7g23/7ffffffff7g17/77fffff7f7g20/5g23/7g23/77f7g109/"]

/-- Packed bitset 20 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask20 : Nat := sunMask% [
  "ffffffbg81/7g13/bg61/7fffff7f7g93/7g11/bfffffbg43/dfdg17/dfffdg23/7g11/7g23/7g13/dfff7",
  "g29/7g22/bg12/7g41/5g41/7g41/dg52/dffff7dg16/7g13/7g23/7g15/7f5g61/bg21/7g49/dfffffdg8",
  "0/ddg19/dfffffdg71/dfffdg29/7g11/7fffffffff7g11/7f7g149/7g51/3ffffffdg10/bg37/5g25/dg2",
  "5/bg17/bg33/bg245/dfffdfdg71/df7fdg142/dg16/7bg10/7g102/dg30/7g17/7g31/dffdg34/bg45/dg",
  "47/dfffffff7f7g13/dfff7g21/7g35/7g23/7g47/7f7g109/"]

/-- Packed bitset 21 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask21 : Nat := sunMask% [
  "9fbf99bf9999dfffddbfbfbf9f9bddffffffdfdfff9ff9b9bfbbff9f9f999f99f9bfbffb9fd99fdfdffd9f",
  "dd99ffffffbf99b99fbf9f939f19333f335f5ffd1f9fb1131f113bff3f5f1f131fff31131f1553ff11333f",
  "33bbbfff1f5f1f575f57ff1f11ffffff339f31g12/3119f35d5f571f1f3313133319f113df999b99f9bb11",
  "1517911f1f555757ffffffff5f1f5555f71f1517g20/bfffffffff7f7fffffbffff33fff7bf7ffffffff73",
  "fbff7333ff7333fffb33ffffbbff7f73ffff77ff7f3fffffffff7333ff733ffff1bf11f33d91fd7ff5ffbf",
  "39fffffffbf33bfffffff1ff31f17f15fffffff9f99bfbbbbbff755ff575f5ff7515fffffff33131f53f1f",
  "959ff17f19115f5f551f1f1111331f19f11f5f3133b9f9b91311553337f3331111bbbbbb3f733f555555g1",
  "3/d5575333f3fd5fff1311931ffffff1fff333113b1fff131ffffff95f9311151359f99b91111b5bbfbbb3",
  "f5f3f555d771f1d31ffffff3f1139931f3fffffff75fd5f7dff5f3f3f3f31331ff9f11f7f315f31f93ff53",
  "53f31311f31311fbbbbbf3f711f75755f7f351fffffff7135bff93f1ff7fff77f7f777f7f77ffff77fffff",
  "f7ff7777ff777fffffff777f7777777g12/7f777f7f77f7g13/77777777f7f9f9ff9bf9b99ffdfddbfbfbb",
  "9f9b9f9ffd99dfdddf9ff9f99f9ffd9f9f999f9d99bfbfbb9fdd9fdfddddbfbfbbffffffbf9bb99f9f9fff",
  "9f19ffff11ff5f55ff3f11ff1f19fffff3g10/31ff1f15ff1f11ff3f33ffffbbff5f3fff7f55ff1f11ffff",
  "ffff1f31ff1f1ff19fb13119315d5f751f1f31311331b9f9b95fd133f9f9b9ffffff1111311111f1bfbbbb",
  "bf51bff555751f15f1ffffffff1131d55fffb3bf3fffffffdf5f559f1f3fd5ff5d99fb13df5d57ffffff91",
  "1f95931911911911ffffff9f5d1fd55d57g12/b33b33911f1f9f9f51ff3b73ff5f551f1f511f1351ffffff",
  "5f11533ff9711f1555ffffff9f99d9bfbffb5f515f5f5575dfddffffffff3f11715f5f5f91df33311f135d",
  "5fd71f1f331113131ff313df9b9b11fb33111317315333b333f3bbbfbb1f731f5df7571f9713ffffff3113",
  "33111f1fbfff3ff9df1f5d7f5f3f7f7f3b7f3f19ff1f7f5f1f19ff3f195f9f995f1f19ff1fbfffff1f5f5f",
  "5dff5f1f5f1fffffff3bdfbfffff9g19/1f1f1355ff5719ff135f9f1311ff3fff1f9711ff13555f5fbbffb",
  "fffffffd55f573f7f33ffffffff7ff7131f1fd5df55ffffff7d5f559f9f991113b199f9997f333311f9311",
  "1111d111111ffffffbfbbfb1f51ff5f75551f9d11ffffff3111f151ff1ff19f1175f91f7d5f557f7f77711",
  "31179ff117f1113g18/719919ffbbbbff559fffffff7f1511g12/711f1f99ff3f3139117fff773f1f11111",
  "31319ff115f1113b9fbb9111915555555911311bbbbbb1f511f5555551f9531ffffff315133ffffffb3bf7",
  "3ffffff7f7f773f3f333b3f3f3bf7337f373f33ff33333f37333733ffffffbbbfbb3f773ff777f73f3733f",
  "fffff33373f333f3fdfff557ffd55dfff551fff1119f7ff19f511dffd9f11fdb1f3f53511f51511ff1ffff",
  "fff1ff51f55f5551ff5f1ffffff31f53551ff1g109/999f99333f33dddfdd1f1f1111331119f1115f11131",
  "1f939ffffff111111111f1fbbbbbf9f519f5f5f551f15f1ffffff31113733bf3f"]

/-- Packed bitset 22 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask22 : Nat := sunMask% [
  "9fbf99bf9999dfffddbfbfbf9f9bddffffffdfdfff9ff9b9bfbbff9f9f999f99f9bfbffb9fd99fdfdffd9f",
  "dd99ffffffbf99b99fbf9f939f11333f335f5f751f1f31131f113bff3f5f1f131fff31131f1553ff11333f",
  "33bbbfff1f5f1f575f57ff1f11ffffff331f31g12/3119f35d5f571f1f3313133319f113df999b99f9bb11",
  "1517111f1f555757ffffffff5f1f5555f71f1517g20/bfffffffff7f7fffffbffff33fff7bf7ffffffff73",
  "fbff7333ff7333fff333ffffbbff7f73ff7777ff7f3fffffffff7333ff733ffff1bf11f33d11fd7ff5ff3f",
  "31fffffffbf33bfffffff1ff31f17f15fffffff9f99bfbbbbbff755ff575f5ff7515fffffff33131f53f1f",
  "959ff17f19115f5f551f1f1111331f19f11f5f3133b9f9b91311553337f3331111bbbbbb3f733f555555g1",
  "2/755575333f3fd5fff1311931ffffff1fff33311331fff131ffffff15f9311151359f99b9111135bbfbbb",
  "3f5f3f5555771f1531ffffff3f1139131f3fffffff757d5f7dff5f3f3f3f31331ff9f11f7f315f31f93ff5",
  "353f31311f31311fbbbbbf3f711f75755f7f351fffffff71353ff13f1ff7ff77777f777f7f77ffff77ffff",
  "ff7ff7777ff777ffffff7777f7777777g12/7f777f7f7777g12/777777777f7f9f9ff9bf9b99ffdfddbfbf",
  "bb9f9b9f9ffd99dfdddf9ff9f99f9ffd9f9f999f9d99bfbfbb9fdd9fdfddddbfbfbbffffffbf9bb99f9f9f",
  "ff9f11ffff11ff5f55ff3f11ff1f11fffff3g10/31ff1f15ff1f11ff3f33ffffbbff5f3fff7f55ff1f11ff",
  "ffffff1f31ff1f1ff19f313119315d5f751f1f31311331b9f9b95f5133f9f9b9ffffff1111311111f1bfbb",
  "bb3f513ff555751f15f1ffffffff1131555f7fb3bf3fffffffdf5f559f1f3fd5ff5599fb13df5d57ffffff",
  "911f15931911911911ffffff9f5d1fd55d57g12/b33b33911f1f9f9f51ff3b73ff5f551f1f511f1351ffff",
  "ff5f11533ff9711f1555ffffff9f99d9bfbffb5f515f5f5575dfddffffffff3f11715f5f5f91df33311f13",
  "5d5f571f1f331113131ff313df9b9b11fb331113173153333333f3bbbfbb1f731f5577571f1713ffffff31",
  "1333111f1fbfff3ff95f1f5d7f5f3f7f7f3b7f3f19ff1f7f5f1f19ff3f195f1f195f1f19ff1fbfffff1f5f",
  "5f5dff5f1f5f1fffffff3b5f3fffff9g19/1f1f1355ff5719ff135f1f1311ff3fff1f1711ff13555f5fbbf",
  "fbfffffff555f573f7f33fffffff77ff7131f1fd5df55ffffff7d5f559f9f9911133199f9997f333311f93",
  "111111d111111ffffffbfbbfb1f51ff5f75551f1511ffffff3111f151ff1ff19f1175f91f7d5f557f7f777",
  "1131179ff117f1113g18/711119ffbbbb7f551fffffff7f1511g12/711f1f91ff3f3139117f7f773f1f111",
  "1131319ff115f1113b9fbb9111115555555111311bbbbbb1f511f5555551f1531ffffff315133ffffffb3b",
  "f73ffffff7f7f773f3f33333f3f3bf7337f373f33ff33333f37333733ffffffbbbfbb3f773ff777773f373",
  "3ffffff33373f333f3fdfff557ffd555fff551fff1111f7ff19f511dffd9f11fd31f3f53511f51511ff1ff",
  "fffff1ff51f55f5551ff5f1ffffff31f53551ff1g109/999f99333f33dddfdd1f1f1111331119f1115f111",
  "311f939ffffff111111111f1fbbbbbf1f511f5f5f551f15f1ffffff311137333f3f"]

/-- Packed bitset 23 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask23 : Nat := sunMask% [
  "g24/dfdg18/dffffffffdfffffdf9g17/dfffdfdg14/bffbffff3bf5fffffff7f7fffdfdfff933f577fff7",
  "g13/575ff757fff7ffffffbbbfffffffff5fdff7ffff77ffffff33bf77g18/7f7f773ffffbbf7f77ffff77",
  "fffbfbfffbfb3f7ff7ff7g21/7ffff77ffff7g128/bfdfffffffff7ff7ffbf7bg10/7ffffffff5fffff57f",
  "f7fffffffdffffffbg18/d77g13/7ff5fffbff7ffffff7fff573fdf57933b5ffffd5f7f7ff7bbfbff1339f",
  "7777ff77f9ffffbbfffffffff57ddd7g14/5d7f733f7ffdg16/dfff7bb91bffffff7fffffffbdfffbbd5bf",
  "fdfdfffbd9fffbbg11/ddf7fdfdf7fffffffbf7bfbg18/7fff7f3fff7fbbfb7fffff7ffffb7f3ffffff7g1",
  "0/37fffffbg10/77ffffffff7fffffff73fffffbfffffffff7ffffff7fff7g13/7fff7fffff77g12/77fff",
  "7g37/7ff77g22/dfbfffffdfdbdfdfffdfffffffbffbffffffffdfffff9fdg33/bffbffdfdfdfffff5ffff",
  "fffff7f77ffff77ffdf5ffffff7g10/77ff5ff7ff5ff7g22/d7fffff7g14/5ffff1bff7g12/df9ffbf35f7",
  "7fdfdfffffffffbf9fbffffff57ddf7d59fffffbg30/9f3dfdg17/7f77ff9f7ffdffdffdff57ff7ff7ffff",
  "fffd1fffff5df7ffbg16/ddd57g14/3b73ff5f5fffbf77g10/d71fffdf9f9fdfffffff7fbff7ffffff3fbf",
  "f7ffffff9f9g17/dff7ffdfffffffff3f9f7f5fff7ffbg21/bf9bg11/bffbfffffbdf9ffffddfffffbffff",
  "bbg17/dg10/d9ffbdbbfffffff7fffffff7f7f7f7fff7fbb7f7fffffff7f7f7fb9ff7f1f5fffdf5fff1dg1",
  "6/5dff5fdfdfffffffffbbdfffffffdg21/dffbddffd7fdffdf7ffff3ffffffff9fff55fff7d5dfffbbg14",
  "/df7ffff7ffffffff7fffdf1fdg111/bf77ffffff7f7f577fff77ffffff7fff77ffbffbg42/7fdd77g12/7",
  "fff5ffbff7g11/77bf9ffbf75fff5fff777f3ff3bbfbfb333bff575df7g19/7dd77g12/3b597g11/77g10/",
  "7fbfbf77bb7f7f7fff77ff3fffffffff7f7ff7g14/bg15/7fff77ffffff3b7f7ffb3g19/d71ffff39dffff",
  "5dfdf7ffffff35fff7fffdf7ddg28/5ffff7g13/7g128/df5fdf57d5ff5f5dfdf77fff77g14/ddf755dg15",
  "/7fff7g25/"]

/-- Packed bitset 24 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask24 : Nat := sunMask% [
  "g126/dfffffdg23/dg17/bbg10/dg47/3g20/bfffffbg38/7g135/dg15/bg47/bg18/dg18/dg19/7fffdfd",
  "fffdffffdg14/dffdff7g47/7ffffffdg23/b3g16/dg18/bffffbg11/dg166/7g23/77g70/bfffffdfffdf",
  "dg11/bffbffffffffdg47/dfffdg29/dg53/dg26/1g23/37ffffdfdfffffffffbfdffffffff77ffffdfbg7",
  "6/dg17/dfffffffdg21/dg24/7fdg19/1fffffdfbg21/bfbg51/5g131/7fffffff7g15/b9ffff9fffffdf7",
  "fff9g17/ddffffdg47/dfffdffdg22/75ffffdfffffbbg16/7g17/dfffdg127/7g11/7g71/7ffffffbg40/",
  "bbfbffbbbbg76/bffffb7g41/bg15/7g19/3g27/dfffffddg11/dfffffffdffdg29/dg149/5fffdff7ffdg",
  "28/dffdg47/"]

/-- Packed bitset 25 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask25 : Nat := sunMask% [
  "g45/dg16/bg41/bg27/9fffdg37/bbbfffffffffdg47/7ffffbg15/bfbfffbfbbg35/7g135/dg15/bffbg2",
  "6/7ff7g14/bg19/77g36/7fff7f9fbf5g13/bffbff3fb9ff7fffffffbg39/7fff7ffdg23/b3g16/dfffffd",
  "7bg10/bg16/dg52/bbg13/bg20/bffffffbg35/bg44/77g12/7g77/dfffdg13/bffbffffffffdfffffbg41",
  "/dfffdg134/37g16/bfdffffffff57ffffffbg39/dg27/7g15/7ff7fffffffd7g28/dfdg22/7fffffff7g2",
  "3/dg77/7ffbg23/bbg11/bffbfffffbffbffffdffffffbffffbbg28/dffffdbbg21/7fff7fbfff7g13/bff",
  "f7f3fffffdfffffbg17/dfffdfdg21/dg25/dfffdg25/55g10/bbg14/df7g17/dfffdg127/7fff7g15/bg4",
  "5/7fff77g12/7fff7fffff7g33/3ff3bffbfb3f3bg29/dg17/dg12/7g15/bf7g15/3fffffffff7f7ff7g14",
  "/bg34/b3g26/b9g17/bdfffffffdffddg28/dg149/7fff7ff7ff5g11/7g67/"]

/-- Packed bitset 26 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask26 : Nat := sunMask% [
  "g24/dfdg35/bg17/dfffdfdg17/bffff3bf5g19/9fff5g19/775fff57g10/bbbfffffffffdfdg16/7g28/7",
  "fffffbf7f7g16/bg10/7g27/7g135/dg82/d7g17/dfffbg13/dfffff7f9fbf5g13/bffbff3fbfff7ffffff",
  "f9fffffbfffffffff7g23/7fbf7ffdg22/b91g23/5fffdfdfffbf9fffbbg11/ddfffdfdg11/7g31/7fbbff",
  "7g10/b7f3ffffff7g10/bffffffbg10/77ffffffff7ffffffff7fffffbg44/7g13/77g41/7g26/dfffffff",
  "ffdfdg13/bffbffffffffdfffffbg41/dfdfdg129/bffff35f7g16/dffffffff57dg11/bg33/dfdg23/bf7",
  "fffffdfffffffff7g10/d1fffff5g22/ddd5g15/7g33/9g23/7g53/5ffffffbg23/9g12/bg11/9ffffddff",
  "fffbffffbbg34/bbg135/ddg28/75g10/bbg16/7g135/7g13/7fff7g15/bg45/7fff7g23/7g21/5g11/7ff",
  "fbffbffbf7fffdg25/ddg16/5dg12/7g15/bf7g15/3fffffffff7f7g17/bg29/7fffffbg19/dg215/df7ff",
  "f7fffff5g11/7g21/dg15/7fff7g25/"]

/-- Packed bitset 27 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask27 : Nat := sunMask% [
  "g132/97ff5f7fff7g13/5f7fff5g11/bbbfffffffffdg17/77ff7g19/7fff7f3g15/7ffffbfffffbffff7f",
  "ffff7g21/7fffff7g135/dg15/bg13/7g15/7g17/bg18/d7g17/5g13/7fff5f3fff7f9ffb5ffffd5f7ffff",
  "fbffbff1ff9ff7fffff7g17/5fffdg16/d7f7fff7ffdg20/7ffb3fffffff7ffffffffdffffff7g11/bffff",
  "bg11/dffffffff7g139/7fff7g13/7fff7fffff7g13/77g41/7ff7g23/dfffffffdfffdfffffdg10/bffff",
  "ffffdfffffbg41/dfffdg17/7fffff7fffff5g17/7fff7fffff7g52/1g18/bffff37ffffdfdfffffffffbf",
  "9ffffffff77fffff7bg61/7fffbf7ffffffffdff5g14/d3g28/dg18/7f7fffff5g19/3fffff9fbg23/bfff",
  "ffffffbfbg39/5g43/bfffffffffdfbffffdffffffbfffffbg33/dfbg135/dfffdffdffff7g13/bfff75ff",
  "fff7ffffbbg14/df7g13/7fffdfbfdg113/7g11/df7fff7fffffff7fff7g67/7fff5g26/77g11/bfffbbfb",
  "ffb33bffd77g22/7ff7g15/7d7g11/7g11/7fbfbfffbb7f7f7fff7g33/bg15/7fff7fffffff7f7f7fffbg1",
  "9/dfbg12/dg11/dg10/dg29/dg147/df7fff7fdfff5fffffff7fff7g19/77g16/7fff7g25/"]

/-- Packed bitset 28 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask28 : Nat := sunMask% [
  "g108/939f5g19/9fff5fffffffffbfffffffff775fff77ff7fbbffffbbbfffffffffdfdfdg13/b3g34/b77",
  "f7f3fff7ffffbffdff9ffbfdffff55f5ffddfdg11/5ffd55ffdfdg133/dg28/7g15/d7g10/dffdfffbffff",
  "ff55g10/57g14/dffffff9g21/9fbf5ffff95fffffffbffbffbfbfff7fffffff9fdfbfbfff3ffb7f7g23/7",
  "fff7fddg22/b91ffffff7ffffffffdfffff3d5fffdfdfffb99fffbbffff7fffff7d5fff5f1fffffffffbf1",
  "3g36/7ffffbffff7b7f3ffbg10/7f7fbbbffffbbfffbffbff777fffff3f7ffffffff73ffffb3f7g31/7fff",
  "7fffff7g13/7fff7g19/7g24/77f7fbg23/df9fdfffffdfffffffbffbffbf9fffdfdfdfbf9g12/dffffffd",
  "fffbfffffffffbffbffdf9fdg134/31ffffff9g11/dffffffff575ffff99fffffbffffffbfff77f7f7f3g1",
  "5/d75g37/7g14/bbfffffff7fffbg13/7g20/bbbffffffffbfff7g19/9fff5g19/7g23/5fffff5fffffdg1",
  "7/5fff5ff3ff7g20/91ffffff75fffbbg14/75577ffbbffffbbffffff35ffdf75fff9g10/d9bff793g28/b",
  "7f7f7fff5fff7f7fffff7f7f5fffff5f7ff9ffdfffffff7fff5ffdffdf7f5g10/bdfffffffdg25/d5ff5ff",
  "fff7fffbf7fffffffffbfff55ff5ffdffffbbg10/d5ff5f7f7f7fffffffff7fffff3f7g139/7fffffffbg2",
  "9/bg15/7ff77g13/7f7f7f9fff7g19/9f9fdfdfff7fff33ffbffbffbf3fffdff75fbfffffbfbfff9ff15fd",
  "f55dfdffdffffffffbf51g10/bf7g28/77fff3f7fffffff777g17/bffffff77g20/33ffff33g28/dffffff",
  "fdg15/7fffffdg19/7g141/ddg22/5ff5f7ffd5ffff77g17/7ffddfdg10/ddf7fdf5g19/77ff7f"]

/-- Packed bitset 29 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask29 : Nat := sunMask% [
  "g109/7ff7g23/7g19/777g81/bf7f7g10/bfffffbffbg235/bg41/bg21/bfbg15/bffbffbfbg11/bfffffb",
  "g33/7g29/bb3g21/bf7fffffffffbfbfffbg29/bffbg36/7g10/b7f7g17/bffffffbg35/bg44/7g109/bff",
  "bg14/bg35/bffbg141/33g35/bg95/bg11/bg36/bg12/7g101/7ffbg23/bbg11/bg23/bg40/bbg31/7g11/",
  "7fffff7f7g87/7g11/7g25/bbg20/7g165/bg29/bg19/7g13/7f7f7g43/bffbffbg47/bffbg12/7g33/3ff",
  "fffffff7f7g17/bg28/bfffffb3g244/7ff7g10/77g67/"]

/-- Packed bitset 30 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask30 : Nat := sunMask% [
  "g242/7g12/bfffffbg30/7g381/7g45/7g13/7g61/7g34/bg72/7g109/bffbffbg11/bg35/bffbg141/33g",
  "41/bffffffbg10/7g120/bg117/bg23/bg12/bbg22/bg13/7g21/bbffff3g43/7fffffff7g23/7fff7g56/",
  "7g14/7g25/bg21/7g215/7g165/7fffffffff777g17/bfffffff7g20/bbffff33g78/7g179/77g67/"]

/-- Packed bitset 31 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask31 : Nat := sunMask% [
  "g136/7g103/bf7f7fffff7g10/bg30/7fff7g375/bb3ffffff7g14/7f7fffffffffbbbfffbbffff7fffff7",
  "f7fffff7g11/77g36/7g11/7f3g17/bg17/77ffffffff7g17/7g35/7fffff7g37/7g24/7ff7g27/bg18/bg",
  "16/bg36/bg141/33ffffffbg34/bg10/77f7fff7g120/bg117/bg23/bfffffff77g26/bbg12/77fffff7g2",
  "1/bg31/7fffff7fffff7fffffff7g23/7fff7g56/7g12/bg11/bg15/bg12/7ffffff7g11/7fffffbg199/7",
  "g129/bg31/7fff3f7fffffff777g17/bfffffff7g20/33ffff3bg78/7g168/7fffff7fffff7g41/7g23/7f"]

/-- Packed bitset 32 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask32 : Nat := sunMask% [
  "g136/7g19/777g46/7g34/bf7f7g16/bg34/77g184/7g17/bg19/7g21/bg21/bfbg15/bffbffbfbg11/bff",
  "fffbg63/bb3g23/7fffffffffbfbfffbbg12/7fffff7g11/77g36/7g11/7f3g17/bffffffbg10/77ffffff",
  "ff7ffffffff7fffffbg44/7g37/7g71/bffbffbg11/bg35/bffbg141/37g41/bg10/77f7fff7g16/7g54/b",
  "g11/bg35/bbg117/bg23/bg12/bbg22/bg19/7g19/7bbg161/bg15/bbg18/7g11/7fffffbg199/7g43/bg1",
  "3/7fffbffbffbg11/bg19/77g14/bf73g46/3f7fffffff7f7g17/bg28/b3ffffbbg52/7g194/7g11/7g41/",
  "7g19/7fffff"]

/-- Packed bitset 33 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask33 : Nat := sunMask% [
  "g42/bffbffbg11/bfbbffbfbfffbg23/bfbbfffffffffbbfffffffff7f7g13/7fffffff7f3f7ffffffff3b",
  "fff73fffffbfffffbbg28/bg26/7fffffffbf7f7fbfff7g10/bg10/7g17/7f7f7f77ff7g53/7g18/7fffff",
  "7fffffff3ffffffff7ff7ffffffff7g11/77f3ff7g19/7g18/3g16/7g12/bffffbfffff7f7fffffffff777",
  "g15/bg135/bb3ffffff3g16/7fffbfbfff3bb7ffbbffff7f7fffff7fff7f7fffffffff7ff7fffbbg15/7ff",
  "f7g11/7ffbff7fffbf7f3ffffff7bfff33ffff3fffffbbbfffffffff77ff7f7fff7fffffff73g22/7g17/7",
  "ff77f7ff77ffffffff77fff7f77g14/7ff7ff7ff7g20/77ff7fbfbg23/bg15/bffbffbfbfffffffffbfbff",
  "fbfffffbg23/bfbg133/7ffffffff37f7ffbfbg21/bfbg10/bfffff7ffff77f7f7f7g16/7g35/bg16/bfbf",
  "fffbbbfffbfbffffffffbg23/bbfbffbfffffbg23/bg11/7ff3fffffbg14/bffbffbfffff7ff7ff7ff7g20",
  "/7ffffffbg10/7g12/bff7ffff37fffbbfffffffff33ffffbfbfff3b7fffbbffffff77g25/73g137/7ffff",
  "3fffff7fbfff3fffffffbfff33ffff77ffffbbg11/7ffff7f7g11/7fffbfbg141/7fffff7f777g43/7ff77",
  "g19/bg15/7fffffffbf7fffbfff7fff73ffbffbffbfffffff77ffbff3ffbg13/77fffff7ffffffffbf73ff",
  "ffffffbbbfffffffff7f7f7g13/bbf77f7f377fffffffb77fff3337g10/bfff3f777fffffff7f77fffffff",
  "f333fff33bg52/7fffffff7g17/7fff7g17/3fffffbg138/3f7f7fff7f7fbb7f7fff7fffffffff3bff7fbf",
  "fffbbfffff7g27/3bbf7f"]

/-- Packed bitset 34 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask34 : Nat := sunMask% [
  "g109/bbg11/7g13/7fffffffff3g10/7ffff77g11/bbg28/bg26/7fffffffbf7f7fbfff7g10/bg10/7g19/",
  "7f7f77g148/7g18/3g16/7g12/bg12/7fffffffff777g151/bb3ffffff7g16/7fffffffff3fb7ffbbffff7",
  "fffffff7fffff7g12/7g20/7fff7g11/7fffff7fffbf7fbffffff7ffff7fffff3fffffbbbfffffffff77ff",
  "ffffff7ffffffff3g22/7g17/7fff7fffff7g13/7g47/77ff7fbfbg23/bg15/bffbffbfbfffffffffbfbff",
  "fffffffbg23/bg144/37ffffffbg34/bg10/77f7fff7g16/7g52/bfbg12/bffffffffbg23/bffbg32/bg47",
  "/7g29/7ffffffbg10/7g12/bff7fffffffffbbg10/3g10/7b7fffbbffffff77g25/7bg137/7ffffbg19/bf",
  "ff77fffff7ffffbbg11/7ffffff7g11/7fffffbg141/7g77/bg15/7fffffffbf7fffbfff7fff7bffbffbff",
  "bffffffff7ffbff3g16/77g14/bf73fffffffffbbg11/7g18/77fff3f7fffffffff7g17/bffffff77g20/b",
  "3fff7fbg52/7fffffff7g17/7g21/7g146/7f7fff7fffff7g19/7g41/7fff7f"]

/-- Packed bitset 35 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask35 : Nat := sunMask% [
  "g136/7g11/7g83/7fffffffbf7f7fffff7g10/bg30/7f7f7g90/bffffffff7ff7g21/7f7g41/bg29/bg176",
  "/bb3ffffff7g16/7fffffffffbbbfffffffff7fffffff7fffff7g12/7g20/7fff7g11/7fffffffffbf7fbg",
  "17/bfffffbg11/77ff7fffff7g31/7g21/7fffff7g37/7g24/7g30/bg18/bg186/7ffffffff37ffffffbg3",
  "4/bg10/77f7fff7g69/bg14/bffffffffbg24/bfbffffffffbg23/bg47/7ff7ff7g30/bg23/bfffffff7g2",
  "7/bbffffbbffffff77g177/bg11/bg15/bg19/7g11/7fffffbg199/7g310/7g168/7fffff7fffff7g65/7f"]

/-- Packed bitset 36 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask36 : Nat := sunMask% [
  "g120/7g41/77g76/bf7g29/7g21/7f7g76/7g13/3g35/bg58/7g35/777g15/bg135/bb3g23/7fffffffff3",
  "bb7g22/7g12/7g20/7fff7g11/7fffff7fffffffbffffff7bfff73ffff3fffffbg11/7fffffffff7g31/7g",
  "20/7g20/7g48/7ffffffbg42/bg52/bg142/37ffffffbg34/bg11/7fffff7g84/bg32/bffbffffffffbg23",
  "/bg53/7ff7g27/bg23/bg23/33ffffbfffff3b7fffbbg197/bfff7bg10/bg37/bg235/7fffffffff7fffff",
  "ff7g10/bg17/3g16/77fffff7g10/73g165/7g53/bg138/3f7fffff7g11/7g15/bfffffbg34/bbf7f"]

/-- Packed bitset 37 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask37 : Nat := sunMask% [
  "g60/bfbfffbfbg40/bbfffffffff7f7g23/3g10/3bfff73g11/bbg63/bfffffbg199/7g35/7g17/bg17/77",
  "7g151/bb3g23/7fffbfbfff3fb7g16/7fff7f7fffffffff7ff7fffbbg15/7fff7g11/7fffff7fffbf7fbff",
  "ffff7bfff77ffff3fffffbg11/7fffffffff7fffffff7g51/7g13/7f7g46/7ff7fffbg39/bffbffbfbg45/",
  "bfbg142/37f7g39/bg11/7fffff7g16/7g61/bfffffbg32/bffbg32/bg38/bg45/bg23/bff7fffffffffbg",
  "11/3ffffbfbfff7b7fffbbg177/bg23/7bg10/bg17/7f7g17/bg149/7g69/bg15/7fffffffbf7fffbfff7f",
  "ff7fffbffbffbfffffff77ffbff3ffbg14/7fffff7ffffffffbf73g165/7fffffff7g45/bg140/7fffff7f",
  "ffbf7fffff7g13/7fbfffffbg34/bbf7f"]

/-- Packed bitset 38 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask38 : Nat := sunMask% [
  "g10/dfdfffdfbfbfff9fdfdfffffffdfdfffbg11/9fffffdfdfffbfbfffffffffdfdfffdfdfdg13/9fbfff",
  "939f5fffffff5f5fff3fffff17ff5f3fff7f5f3fffbfffff137fff53ffff773fffbbbfffffffff575f5g13",
  "/339g15/bfffffdfdfdfbfffff9fdfffbfffffffdfdfbff9g10/dfffdg17/dfddffdfffdg131/dfffffdff",
  "dffffffff7g11/7ffffffff5fffff5ff5ffffffffdg19/dfffffd5g10/dffffffdfdf9fff7fffdf5fff5ff",
  "fff7f1fbf5f3fff7f5fbfffbffbff3fbf7f3fffff3f9fffffbfffffffff5fdddg15/ddff3fbf7fd5g20/7f",
  "b11fffffff7ffffffff5ff7fd55f7f9fdbff951fffbbg10/d55f7fdf5f7g25/77ffff7fff7fbfff7f3bbf7",
  "ffbff7fffbb7f3ffbfff7ffff77fbff3ffffffbbfffffffff77ffffffff7fffffff73fffffbbffff7g10/7",
  "f7g15/7fff7f7fff7ffffffff7ffff77g41/77ffff7ff7fff9fffbfffdfffdfdfffffff9f9fdfffffdffff",
  "fffbff9ff9f9fffdfdfff9fbg15/dg17/bf9fff9f9fdfff9fdfffffffff7f7fff3f7fff9g23/5f5fff5fff",
  "ffbg17/7f7fffff5fffffffffbfffff9ffff19fff33g10/3f3f7ff15f7fb9ffffdffbfffbg10/9bdbfffff",
  "fffbfbg10/55f7g16/bffd7dfffbbbf7fffffffff5f5fbf3f7fddffdfb9ff5fdf5f5fffffff991fdf9b5bf",
  "fff7g16/d5d5g13/bb3bff9fdfffff9g11/dfff3fbfff9f9fffffffff7f9bffbfffff7g11/9f9fffbfbg11",
  "/dfffdfdfffffffff3f9fff5fdfff91dfff31ffdf5d5fff3f7f7f11ff5fffffffdfbbdf3fff7f1f1f5f315",
  "bffb73fffbbbg10/dffdg19/139g131/3fff55ffdfb9ffdf5fffdff1ffffff9fdf31fffff55fffbbg16/7f",
  "7g11/7fff939fdg110/1ff5f75ffdffddfdf7f7f7fffffff79ffff7f5b5g20/79g21/7f5d5g35/7fffffff",
  "9f5fffbfff7fdf5f7fbffbff9f5f7fdf5fff9fffffbg13/5dffdfdd7fffffffbf59ffffffffbbbf7ffffff",
  "fff7f7f3fbfff3b7fff3fff7fff3f7fffffff7f7f7g13/bfbg15/7f7f7fffffff3b3fff3fbfffdfffdf7ff",
  "fdfdfff5f3g11/39ff5fdfffdf31fffff3ff7g25/55ff5f5ffdfffffffff1fffffbg112/9b9fdf33ffffdd",
  "dfdfff7f7f1fff5f39ff5f5f9b5g13/915bff551fffbbbg27/3fffffbbbfff"]

/-- Packed bitset 39 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask39 : Nat := sunMask% [
  "g109/3ff5fffffff5g12/7ff7f3fff7g13/1b7fff57g10/bbg10/dfdg15/7fdg33/bfffffbg189/dg44/5g",
  "11/dg25/d7g17/dg13/5fff5fffffffbfff7fffff7f7g11/3fffff7fffff7g17/5fffdg16/dff7fff7ff5g",
  "23/33fffffff7g14/77g10/5bffffbg11/5ffffffff7g31/7fff7fffffffbbbf7fffff7fffbbfffffffff7",
  "g10/3ffffffbbfffffffff77ffffffff7fffffff7ffffffbbg15/7g17/7fff7fffff7ffffffff7ffff77g6",
  "8/dfffffffbfffffffffdg19/dfffff9g63/7g33/7fffff5g31/7g20/1g23/37f7ff9g36/bg11/dg21/dfd",
  "g19/7g14/dff5fffff7ffffffffd3fffff5g22/ddg17/7fffffdg27/bfbg33/9f9g17/dfffffdg11/dfffd",
  "g17/dg35/dffffffddg45/dfdg141/b9ffdf7g17/75fffff5dfffbbg16/7f7g11/7fff9f9fdg113/5g25/7",
  "ffffffffbg84/7fffffffff7fffffff7g15/7fffff5g23/dg17/5dfffffffffbff7g11/7fffffffbfffff3",
  "fff7g31/bfbg15/7f7f7fffffff7f7fffbfbg15/dfffdg13/7dffdg14/3g37/dg15/bg124/dfffdg13/7df",
  "fff7fff7g19/55g46/"]

/-- Packed bitset 40 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask40 : Nat := sunMask% [
  "g20/bg41/dfffffbg11/dfffdfdg15/dffffffbbfdfffffffdf7fffffffff37ff7g19/77ffff57g10/bbbg",
  "27/33g34/bfffffbg14/bg174/dg44/5g11/dg25/d7g17/dfffbfffffffff7fff5fffff7f3fbf7f3fff7f7",
  "fffffbfffff3fbfff7fffff7f9fffffbfffffffff5fdddg16/dff7fbf7ffdg22/bb3g23/5fffdfdfffbd9f",
  "ffbbg11/ddfffdf5g33/7fff7fffff7f7fff7ffbff7fffbf7f3ffffff7ffff7fffff3ffffffbbfffffffff",
  "77ffffffff7fffffff73fffffbg16/7g17/7fff7fffff7g13/77g41/77g25/dg17/dfffffffbffbfffffff",
  "fdfffffbg35/bg120/9bg17/bffff37f7ff9g22/dfdg11/bg10/5df7g19/d7dg23/bg28/d9fffffdg22/dd",
  "fdg15/bbffffdg27/bg11/7g11/7g11/bg23/dg11/3fffff5ffffffbg10/7fffff7fff7f7bff7fffffffff",
  "bbff7fff7fff1ffffddffff7bffffbbg33/739g131/bfff7fffffbdffff7g13/9fff75fffff5ffffbbg16/",
  "7f7g15/bfbg129/7g11/7g53/7f7g37/7fffffffbf7fffffff7fffffffbffbffbfffffdfffffbg19/ddg14",
  "/bf59fffffffffbbg11/7f7fffbfffffffffbfff7fffbf7fffffff7f7g17/bg27/3b7fffbfbfffffffdg11",
  "/dg14/dg17/7g53/bg128/dfffff7fffff7f7dff5f7fff7g15/5fff7ddg45/"]

/-- Packed bitset 41 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask41 : Nat := sunMask% [
  "g68/bg33/bfffffbbbfffffffff7f7g15/3fffff7f3fffbffffff3ffff73ffff77ffffbbbg63/bfffffbg2",
  "34/7ff7g35/7g43/bg17/bfffffbfff7fbfffffbg17/7g23/7fff7g26/b3g23/7g11/bg17/7g39/7fff7ff",
  "fffffbbff7fffff7fffbf7fbffffff7ffff7fffff3ffffffbbfffffffff77ffffffff7fffffff7g41/7fff",
  "ff7fff7ffffffff7ffff77g42/7ffff7ff7fffbg39/bffbffbfbg45/bfbg118/bbffffbg17/37f7ffbg23/",
  "bfbg10/bg10/77f7g56/bg16/bbfffffbfbg38/bffbffbg29/bg41/bg42/bfffffbg17/bff7fffffffffbf",
  "ff7fff7fffbf7ffbfbfff7bffffbbg172/7ffffbfffff7g17/33fffff7ffffbbg16/7f7g15/bfbg141/7ff",
  "fff7f7g45/7g39/7fffffffbf7fffbfff7fff7fffbffbffbfff7fffffffbfffffbg29/bf7bffffffffbbbg",
  "11/7f7g13/3fffffff7f7fffffffff7f7g33/7f7fffffff3f3fff3fbg52/7g53/bg140/7f7fff7f7fbf7g1",
  "4/bfbff7fbffffbbg27/3fffffbbbfff"]

/-- Packed bitset 42 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask42 : Nat := sunMask% [
  "g10/dfdfffdg19/dfdg21/dfdfffffbfffffffffdfdfffdfdg15/9ffffffbdfdfffffff5fdg15/3g17/17f",
  "fff57ffff77ffffbbg10/575g15/3fdg15/bfffffffdfffffffffbfffffbfffffffdg181/dfffffdffdg35",
  "/5g11/dg26/7g10/dg32/bg23/3g11/3g17/5fffdg19/3fff7ffdg23/33fffffff7g14/77g10/5fffffbg1",
  "1/77fffffff7g26/7ffff7fff7fffffffbbff7fffff7g14/7ffff77ffff3ffffffbbfffffffff77fffffff",
  "f7fffffff7ffffffbg34/7fffff7g12/7ffff77g47/7ffffff9fffbfffdfffdfdfffffffffbg27/dfffff9",
  "fbg33/bf9g118/bbfffb3g17/37f7fbbg34/bfbg41/bg13/dg13/bbg16/9bbfffdg27/dg19/9fffffffbg2",
  "1/bg13/dg23/9fffbg13/dfffdfdg15/dfdffffddffffdg28/dfffdfffffff5g12/7g179/7ffffb9ffff5g",
  "17/75fffff5dfffbbg16/7f7g15/9f9g112/9fffff5g22/79ffff7fdg22/7bg21/7f7g37/7fffffffff7ff",
  "fffff7fffdf7fffffffff7g47/59fffffffffbbg13/7fffffffbfffff3g53/7f7f7fffffff3f7fff3fbg34",
  "/9g17/7g37/dg15/bg118/b3ffffddffdg14/9ffff5fbf5g14/7ffff55bffffbg28/3fffffbbbfff"]

/-- Packed bitset 43 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask43 : Nat := sunMask% [
  "999dd931595fddddfdfffffff77f77ffffff5513f73f7373b33fffffffff1111ff9f99dfffffff5775d555",
  "5f7ddddddfffffff11f175f99dd9f111d9fd55f5g13/337f3f113d9ffd9d9f1bfd5f1f1f1f111fff515dff",
  "ffffff755d7fdfdfdffffffff91d1fffffff9ddffb9dff9fdddfdffffffbfffffbbfffbf9dff9bff9f9bbd",
  "ffdffffffb9d9ffbdd9g10/dffdfdddfdfdddfdffffffb9dffdg109/dffd9ff5555fd55f5fffffff73ff3g",
  "14/5555f51f55f7bf5ff555fffd99fffffffff7f5fdfd555dffddddff115fff91f599ddd93151d1fdfdfdf",
  "fffffb37ffbfffffff153593f7373b15f5599d9f91151ff15515fffffff5755d55555ffdddddd9fd9df555",
  "575999df97f53d9g12/b33ffb3333fb5113db7f55fdd55fdd1193d91111ff1511dffffffff75dff55f5dfd",
  "ddddd5ff5dd1119fdbbbffb33f37377f777ffffffb3ff73b373777333733f7f77f33ff777f7773f3bff373",
  "37fffffff777ff77f777fffffff7f33f3ffffffb99dd9b99dd9ddddfdffffffb33f7333fbf373fb773ffbf",
  "3931f5531995f1519ff15f95g13/555d5dddddfd9f1d591139759b9ddd31115f5555f5fffffff37f77f373",
  "735513513fd1f3931ff5f19f59ffffff55575fffffffdfddfd77ff7fdddfdd1f1551999bfdg109/99dd933",
  "115dg13/37f7bbbfbfbffffffbffdd9951f5f9999d9ffffff9d99dfffffff575fddf555fdddddfdffffff1",
  "1117d9ffdd9b9f9dfdffdfdffffffbffffbbbfbfbddffddbffdd999ffdff9f9d999f9ff9ffddfffffffdff",
  "fddddfdddfdfddd9ff9f999f9fd999dd9331351555575ffffffb37f77bbbbfb519351ff5151911f551f915",
  "ff119ff1d315fffffff5755dddddddfdddddd1f1151111175d99ddff99g16/33f7fffbbff51135f7f555fd",
  "11f5fd9d9ffd311ff773bffffffffdfdfdg25/d99ff9fffffbddfffdfffffffbbffbfbbffbd99ff9ffdff9",
  "fbbfffdf9ff9d99fffdd9fffffffffdfdffddddffddddffddf9ff9f9bffdbf9ddf3f1f59555575ffffffb3",
  "3f73bfbbfb531351ffffff99ffdd119151f111ff15115fffffffdfdddd55555ddddddd1ff9511f1375f99d",
  "d9f11151f55575fffffffbbffbf33373f11351ff5555f7df55f19151f111fff5115ffffffff755dff55d5d",
  "fddfddff1151f3337799fdf93111ff55d5f5ffffffbf3ff333f3f35153f3bffff9999ffd1f91f15755ff1d",
  "11ffffffff5755f55555fdddddfd1f11f155f5ffffdddf7f75557f7575ffffffff7ff77f77775f5755ffdd",
  "dddf5f555fd5f57f77ff5ff75fffffff5ff5d55f555fdfdddf5f5555df5575bbbffb311151555d75ffffff",
  "b33f73b333f35f1371bfd9f9b15f551191511111ff1f155fffffffdfdddd55555ddfdddd9f195f1f11f599",
  "9dd93911d1g18/3333f3d193d13fd1d3f77ff7ff91d1ffffff1511dfffffff5755d57777ffdddddd1f11d1",
  "f9b9fd9fbdff3171df5575ffffffffb33fff3b37ff59fbdf3f7bff913fdf35f1df1133g14/d775df5f75df",
  "ddfdff1ff1df1331ffffffff755555g14/3f737337735113513f5951ffffff1191515591fff5117fffffff",
  "5775dd55d55ddddddd1f5971119175"]

/-- Packed bitset 44 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask44 : Nat := sunMask% [
  "999dd931595fddddfdfffffff77f77ffffff5513f73f7373b33fffffffff1111ff9f99dfffffff5775d555",
  "5f7ddddddfffffff11f175f99dd9f111d9f555f5g13/337f3f113d9ffd9d9f13fd5f1f1f1f111fff515dff",
  "ffffff755d7fdfdfdffffffff91d1fffffff9ddffb9dff9fdddfdffffffbfffffbbfffbf9dff9bff9f9bbd",
  "ffdffffffb9d9ffbdd9g10/dffdfdddfdfdddfdffffffb9dffdg109/dffd9ff5555f555f5fffffff73ff3g",
  "14/5555f51f55f7bf5ff555fffd99fffffffff7f5fdf5555dffddddff115fff91f599ddd93151d1fdfdfdf",
  "fffffb37ffbfffffff153593f7373b15f5599d9f91151ff15515fffffff5755d55555ffdddddd9fd9df555",
  "575999df97f53d9g12/b33ffb3333fb5113db7f55fdd55fdd1193d91111ff1511dffffffff75dff55f5dfd",
  "ddddd5ff5dd1119fdbbbffb33f37377f777ffffffb3ff733373777333733f7f77f33ff777f7773f3bff373",
  "37fffffff777ff777777fffffff7f33f3ffffffb99dd9b99dd9ddddfdffffffb33f7333fbf373fb773f7bf",
  "3931f5531995f1519ff15f95g13/555d5dddddfd1f1d591139759b9ddd31115f5555f5fffffff37f77f373",
  "735513513f51f3931ff5f19f59ffffff55575fffffffdfddfd77ff7fdddfdd1f1551999bfdg109/99dd933",
  "115dg13/37f7bbbfbfbffffffbffdd9951f5f9999d9ffffff9d99dfffffff575fddf555fdddddfdffffff1",
  "1117d9ffdd9b9f9dfdffdfdffffffbffffbbbfbfbddffddbffdd999ffdff9f9d999f9ff9ffddfffffffdff",
  "fddddfdddfdfddd9ff9f999f9fd999dd9331351555575ffffffb37f77bbbbfb511351ff5151911f551f915",
  "ff119ff15315fffffff5755dddddddfdddddd1f1151111175d99ddff99g16/33f7fffbbff51135f7f555fd",
  "11f5fd9d9ff5311ff773bffffffffdfdfdg25/d99ff9fffffbddfffdfffffffbbffbfbbffbd99ff9ffdff9",
  "fbbfffdf9ff9d99fffdd9fffffffffdfdffddddffddddffddf9ff9f9bffdbf9ddf3f1f59555575ffffffb3",
  "3f73bfbbfb531351ffffff99ffdd119151f111ff15115fffffffdfdddd55555ddddddd1ff9511f1375f99d",
  "d9f11151f55575fffffffbbffbf33373f11351ff5555f7df55f19151f111fff5115ffffffff755dff55d5d",
  "fddfddff1151f3337799fdf93111ff5555f5ffffffbf3ff333f3f35153f3bffff9999ffd1f91f15755ff15",
  "11ffffffff5755f55555fdddddfd1f11f155f5ffffdddf7f75557f7575ffffffff7ff77f77775f5755ffdd",
  "dddf5f555fd5f57f77ff5ff75fffffff5ff5d55f555fdfdddf5f55555f5575bbbffb311151555d75ffffff",
  "b33f733333f35f1371bfd9f9b15f551191511111ff1f155fffffffdfdddd55555ddfdddd1f195f1f11f599",
  "9dd93111d1g18/3333f35113d13f51d3f77ff7ff91d1ffffff1511dfffffff5755d57777ffdddddd1f11d1",
  "f9b9fd9fbdff3171df5575ffffffffb33fff3337ff51fbdf3f7bff913fdf35f1df1133g14/5775df5f75df",
  "ddfdff1ff1df1331ffffffff755555g14/3f737337735113513f5951ffffff1191515591fff5117fffffff",
  "5775dd55d55ddddddd1f5971119175"]

/-- Packed bitset 45 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask45 : Nat := sunMask% [
  "fffffffddddfddg22/df9g21/9d9dffffdddfffffffdfffdfdfdg15/9bf9fffb9ddfff1ddfff5g23/3ffff",
  "ff9dff3bffff3fbfff73fffff9ddffffffff75fdffffdg22/dg11/dfffffffffbfffffbfffffffdfffbff9",
  "g14/bg31/dg127/dffffddffdg32/5ffffffff7fffffdfdfffffdg17/d5ffffdfffff9fffff9g26/bbg11/",
  "3df5f3fffffb3ff7fb9ffff17ddfffddddfffffff57dfdfffffffdddddfffddff57dd7ffbg23/33g10/31g",
  "10/57g10/55g40/39g10/7ffff7fff7fffffffb3ff7fffff7f73bf7fbffffff3bfff77ffff3fffffbfbfff",
  "ffffff77ffffffff7fffffff7g11/bdbddffd9fdffddfffffffffbfbfff3fffff77ff7fffffff973fff35f",
  "fff3f1dffbdfddg25/bf1dff97bd7g218/b9dfff31dg15/37f7fbbfbffffffffbffdff973fff9bfbffffff",
  "ffbf9dffffffff575fffffffffdfddffffffff57dd7f9fffdffdfddfdg17/bbg16/99ffdff9fbffddfdffb",
  "ffddg11/dffffffffdfddfbffbff9bf9fff99dfff33fffdg11/b37g10/39ffffff9ffb33g10/d9dffbdbdf",
  "fffffffd75fffdfddg14/9399ffd99fdff99g16/3g10/5b1fff7fff5fd13f5fdbfbfff71fffffbffffffff",
  "fdfffdg158/7ffffbfffff53g16/11fffff55fffbddg15/5f5fffdddfff7fffff9f9g111/d9fdfff1fdffd",
  "ddg11/3fff7bfbff535g15/dffbfff75g15/575fff5f5dffddddff7ffbg16/7fffffff7fffffffff7fffff",
  "ff7fdf5f7fffffffdf7f7fffffffff7g21/df5dffdfddffff5dffffffffbbbfffffffff5fff7fffffffb33",
  "fffbbffff5f5f7fffffffb57f5f55g12/dddfffffffdfdfdf5f5d5fffdddfbf1dff1f9fffff9ddff99ddg2",
  "2/bfffb9fdffffbdff77g28/75fdfff7ffffddddfff1fffffbg118/55g17/3f7ffbff7f579f5f3fff5ffff",
  "fff91fbff559ffffd9dg20/dddddf3f5fffb39b7f"]

/-- Packed bitset 46 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask46 : Nat := sunMask% [
  "g13/dg22/df9g21/dfddffffffdfffffffdg23/dffffffbdfdfffffdfffdg30/ddff7fffff3fbfff77ffff",
  "fffdg16/dg34/dg23/dg181/dfffffdffdg32/7g16/dg23/d5g10/9g33/bg14/7f7ffffff3ff7ffbfffff7",
  "fffffdffdfffffff57ffdg26/bg23/33g11/bg10/57g10/77g40/7bg10/7ffff7fff7ffffffffbffffffff",
  "7g14/3ffff77g12/bfffffffff77ffffffff7fffffff7g21/dfffdg15/7fffff7g11/dfffff7fffffffddg",
  "38/dg222/bbg22/37f7g26/bfbg10/bg33/7fff7fdfffdffdffdfdg35/dbffdff9fbg24/dg19/dbfffffbb",
  "g22/77g11/dffffffdfff33g11/9dg16/7fffdfddg14/d7dfffdddffffdg28/5fffff7fff5fdfff5ffffff",
  "ff77g178/7g10/5g18/3fffff75fffffdg33/df9g112/9fffff5g22/7fffff7fdg22/75g21/7f5dfffffff",
  "f7g27/7fffffffff7fffffff7fffdf7fffffffff7f7fffffffff7g23/ddg10/5dfffffffffbbg95/bg16/d",
  "g41/7g29/7g143/7g20/7fffffff7fbf5f7fff5ffffffff1fffff7bffffdbg27/7ffffffbbfff"]

/-- Packed bitset 47 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask47 : Nat := sunMask% [
  "g60/bfbg39/bffffffbbg35/3g10/3bffff3fffff73g69/bfffffbg273/7g10/bg141/33g11/bg10/77g10",
  "/77g40/3bg10/7ffff7fff7fffffffbbff7fffff7fffbf7fbffffff3bfff77ffff3fffffbg11/77fffffff",
  "f7fffffff7g47/7fff7g13/77g42/7ffff7ff7g218/bbffff3g17/37f7g26/bfbg20/777g22/7ffffbg30/",
  "bg23/bfbg38/bffbffbfffffffbg21/b37g18/bfff77g11/bfffbg12/77g22/7fffffbbffffbg17/3g12/3",
  "fffffff7fffbf7ffffbfff73g183/bfffff7g18/bffffff7fffbg35/bfbg147/7f7g45/7g11/7g27/7ffff",
  "fffff7fffffff7fff7f7g11/7fffffffff7g35/7g166/7g29/7g162/3f7fffff7f7fbf7fbfff7g13/7fbg3",
  "3/3fffffbbbf7f"]

/-- Packed bitset 48 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask48 : Nat := sunMask% [
  "g62/bdfffffddg11/dg26/bbfdfff1ddg27/3ffffffddffbbg10/73ffffffddg75/dg53/dg132/ddg35/7f",
  "fffffff7fffffffdfffffdg23/dfffffbg117/bg23/33g10/b9g10/77g10/7g41/bbg10/7ffffffff7ffff",
  "ffffbff7fffff7ff3bg10/3bffff7g23/7g32/dfff9fdg39/bg11/bdfffffdg28/bfffffbf7g218/bdffff",
  "3fdg16/7f7ffffbg11/dffff7ffffbfbg21/75g12/dg10/df7fffffdffffddg58/ddg11/dg20/bffffff9f",
  "fff33g16/77g22/33g11/bg16/77g22/b9fffffdfdfffdg29/5fffffff5ff77f5ffffffff77g19/dg188/b",
  "ffffff7g41/bg118/7fdg16/7g10/7g41/75g11/ddg22/7fffffff7fffffffff7fffffff7fff5g13/7ffff",
  "fffff7g29/ddffff5dg125/dg27/bg41/7g13/dg230/"]

/-- Packed bitset 49 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask49 : Nat := sunMask% [
  "g62/ddffffdddg11/dg22/dfffbffdfff5ddg34/ddg10/bfff77ffffffddffffffff75fdg27/dg35/dg186",
  "/dg45/7fffffffdfffffdg29/dfffff9g40/dg10/7ff7ffdfffff7fffffdffdffffffff7g29/bg23/33g10",
  "/bbg10/57g10/7g42/bg10/7ffffffff7ffffffff3ffffffff7g14/3bffff7g12/bg10/7g32/dfff9fdg39",
  "/bg11/9dfffffdg28/3dffffbdg219/bbg23/7f7g21/7ffffbfbg21/77g25/7ffffffffdfddg41/dff9fbg",
  "11/ddg11/dg20/bfffffb9g22/77g11/dg10/33g11/9fffffbg11/7g22/b9ffffddfdffddg37/5ff5ff5ff",
  "ffffff75g19/dg188/3fffff77g41/bg112/dfffffdfdg27/7g23/75g16/75g43/7fffffffff7fffffff7f",
  "ffdg11/7g11/7g35/5dg118/dffff9ddg27/bg41/77g17/5g225/"]

/-- Packed bitset 50 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask50 : Nat := sunMask% [
  "g42/bffbffbg11/bfbbffbg42/bbffff33g29/3g10/3bffff3ffffffbfffffbg63/bfffffbg17/bg17/bg1",
  "57/77g34/777g21/bg17/777fffffffff33ffffbg112/bffffff73g14/bb3fffffffff7b7fffff77ffff7f",
  "ffffffff3b37g20/7ff7g15/bbg10/7ff7fffff7ffffffffbff7fffff7ff3bf7fbffffff3bfff77ffff3ff",
  "fff3g11/7fffff7fff7fffffff7g11/bfffffffbg15/bfbfffbfffff7g11/bfbfff37ffff3fbfff37ff7g2",
  "5/bfbfffffbfffbfbfffffbbg15/bg12/bfffbffbffbbbg45/bfbg118/bfffff77g16/37f7ffffbg18/7g1",
  "5/bfffffffff7f7fffff7g19/7fbg29/bbg25/bfffbfbg32/bffbfffbffffbffffff3f3g14/b3g10/73g11",
  "/7ffff3ff3fffbfbfffff7ffffffff7ff7g21/bfffffbbfffffbg16/bfffffffbfff73f7fff7f7ff33f7ff",
  "ffffff337fff7bg147/bfbg23/7fffbfffff7g17/7bfffffb7fff3fbg27/7fffffffbffffbg14/7fffffff",
  "fbg11/bfffffff77ff7ff7ffff3g23/7ffffff7g14/bff7ffffffff77g17/7g10/77g41/7g17/7g17/7f7f",
  "ffff7fffffffff7ffffff77fff7f7g11/7ffff7ffff77fffff77g10/7ffff77g10/77g125/7g27/bg19/7g",
  "29/7g11/7fffbg120/7f7g15/3f7fffff7fffffffbf7f7g13/7fbfffffbf7g25/3ffbfffbbf7f"]

/-- Packed bitset 51 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask51 : Nat := sunMask% [
  "g42/bffbg14/bfbfffbg42/bbffffbbg40/3bffff3g12/bg63/bfffffbg253/bg17/777g15/bg136/b3g23",
  "/7g10/bb7g39/bbg19/7ffffffffbff7fffff7fffffffbffffff3bfff77ffff3fffffbg11/7fffff7fff7f",
  "ffffff7g65/7g55/bfffffbbg32/bffbffbfbg45/bfbg118/bg23/37f7ffffbg34/bfffffffff7f7fffff7",
  "g52/bg25/bfffbg34/bffbg15/bfbg14/b3g23/7g59/bbfffffbg16/bfffffffbg12/7ff33f7ffffffff3b",
  "7ffffbg147/bfbg27/bg24/bg10/bfbg35/bg28/bg20/7ff7ff7ffff3g23/7ffffff7g14/bff7g27/7g71/",
  "7g25/7fffffffff7fffffff7g17/7ffff7fffff7g17/7fffff7g10/77g219/bg138/3f7fffff7fffffffbf",
  "ff7g13/7fbfffffbg27/3ffffffbbf7f"]

/-- Packed bitset 52 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask52 : Nat := sunMask% [
  "g42/bffbffbg11/bfbbffbg90/7g82/bg23/bg271/bg135/bb3g23/7fffffffff3bb7g60/7g11/7fffff7g",
  "14/3bfff77ffff3fffff3g11/7g17/7g78/7ff7g37/bfbg39/bffbffbg47/bfbg142/37ffffffbg34/bfff",
  "ffffff7f7g84/bfffbfbg32/bffbfffbffffbg23/b3g23/7g13/bg14/7ff7g27/bbg22/bfffffffbg15/33",
  "f7ffffffff3bffff7bg147/bfbg52/bg10/bfbg35/bffffbg14/7ffffffffbg20/7ff7ff7ffffbg48/7g27",
  "/7g71/7g25/7fffffffff7ffffff77g17/7ffff7fffff7ffffff7g10/7g16/77g215/7fffbg138/3f7ffff",
  "f7fffffffbfff7g15/bfffffbf7g32/bbf7f"]

/-- Packed bitset 53 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask53 : Nat := sunMask% [
  "g42/bffbffbg11/bfbbffbg48/7g124/bfffffbg17/bg176/7g34/77g52/b3ffffbg137/3g17/7fffff7g1",
  "1/3g52/7ffffffff7g11/7fffff7g14/3bfff77ffff3fffff3g11/7g17/7g11/bg23/bfbfffbg17/bfbfff",
  "bg11/3fff7g25/bfbfffffbfffbg24/bg16/bffbffbbg46/bg147/7ffffbg44/7f7g88/bfbg32/bffbfffb",
  "ffffbg24/7g23/7ffff3ff7fffbfbfffff7ffffffff7ff7g27/bbg22/bg18/7ffff33f7ffffffff77ffff7",
  "g148/bfbg23/7fffbg24/bfffffb7fffbg29/7fffffffbg19/7ffffffffbg19/77fffff7ffff7g23/7g24/",
  "7ffffffff7g18/7g71/7g19/7fffff7fffffffff7ffffff77g17/7ffff7ffff77ffffff7g10/7g16/77g12",
  "5/7g89/7fffbg138/bg15/bg19/bg36/bfffbbfff"]

/-- Packed bitset 54 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask54 : Nat := sunMask% [
  "g45/bg16/bg46/bbffffbbg41/bffff3ffffffbg270/7g36/7g52/3g117/bg23/b3g23/7g10/b3g40/bbg1",
  "0/7ffffffff7ffffffffbff7fffff7g14/3bffff7g60/bg17/bg23/bg11/bfffffff7g27/bfffffbg12/bg",
  "15/bg19/bfffbg167/bg24/7f7ffffbg46/7g25/7g62/bg37/bfffbg29/7g23/7g11/bg41/bfffffbbffff",
  "fbg16/bg23/33f7ffffffff337g207/bffffff7g41/bg19/7ffffffffbg20/7ff7ff7ffff3g23/7g24/7ff",
  "ffffff7g18/7g53/7g17/7g19/7fffff7fffffffff7ffffff77g17/7ffff7ffff77fffff77g10/7g16/77g",
  "125/7g232/bg35/bg40/bbfff"]

/-- Packed bitset 55 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask55 : Nat := sunMask% [
  "g15/dfdg10/7g16/37g15/b5fffff9dg10/5dg10/ddg15/bdd9fff5dffff7g21/b3ff9ffffffffbfddfff7",
  "fbfffffff7f5dfffffffff7g42/dfdg17/bfffffdfffffffbfffdg15/dg25/dg129/55dfff7fdffffffff3",
  "ffbg14/7f5ffffffff7fffffffdg29/dffff33ffffbg137/3g11/bfffff7fffff7g11/3g41/bg13/7bffff",
  "7ffffffff7ff7fffff7ffbbffbfffffff3bffff7g23/7g31/ddfffbfd9fffdg10/3f7ffffffbg14/bg11/b",
  "dffffff7g24/dfffdffffbffffffdfffff17ffff5fffffffff3ff7ffff77g10/1fff3fffff7g11/7f77g10",
  "/dg17/dg119/dd9g22/7bfffbfbfffffffffdd9ff7f5g26/77fddfffffffffdfdfffffffbb57ffffddffff",
  "9dffffdg17/bg11/dg17/dfffffddg11/dg16/bfffbffffffbfffffbg16/77g17/7ffff33g10/73g16/77g",
  "22/bbfffffffdg20/bg12/7g10/37f5ffffffff77ffffffbg12/dg135/bg14/dfffffffb3ffbfffffbffbf",
  "f9g13/bfffbff7ffffffbg13/dg11/dffffffffbg12/159fff57dfffffffbbffbffffffff3ff9g10/5dfff",
  "5fbffbdg15/775dg15/7fffffbffffffdfffff5fffff5g10/7ffff7f7g23/dfffffdg15/777g11/dffff75",
  "g18/5dffff7dffffffff7ffffff77fff7g13/5ffff5ffff77ffffff5g10/5dg15/75g118/bdf9ffb5g27/b",
  "bffbfffffbff7ffffffdfffffffff7f7fffffffff77g17/35fffbbg137/bffbfffffbfffffffff9dbfffff",
  "ffffdffffbdg17/ddg10/ddffff9fffbbdff"]

/-- Packed bitset 56 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask56 : Nat := sunMask% [
  "g28/7g16/bg16/b7fffff9dg22/ddg15/bddffff5dg27/bg11/bfdffff7g11/5dg262/5g83/dfffff3g142",
  "/7g17/7fffff7g11/7g55/7fffff7g11/7fffff7g14/7fffff7g55/ddfffbfdg15/bg23/bg11/bfffffff7",
  "g33/bffffffdfffff9g35/9fffbg31/dg17/dg119/ddg23/7ffffbg11/ddfffffdg27/7g12/dg11/77ffff",
  "fdffff9dg58/ddg28/bfffbffffffbfffffbg16/77g17/7ffff33g11/bg17/7g22/bbfffffffdg20/bg12/",
  "7g10/37f5ffffffff77ffffffbg172/7g28/bffffff7g41/bg12/15g14/bg26/5ffff5g23/5g29/dfffffd",
  "g16/7g30/dg22/7g12/dffff7dg18/7fffff7fffffffff7ffffff77fff7g13/7ffff5ffff77ffffff7g10/",
  "5g16/75g119/dfffff5g27/bbg11/7g29/7g17/35ffffbg137/bg19/dg15/bg31/dfffffffffbfff"]

/-- Packed bitset 57 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask57 : Nat := sunMask% [
  "g45/37g15/b5fffff9dg22/ddg16/ddffff7fffff7g36/dg16/7g107/dg155/55ffff7g28/7f7ffffffff7",
  "fffffffdg29/dffff33ffffbg137/bg35/bg41/bg19/7g17/7g14/3bffff7g55/ddfffbg17/3g23/bg11/b",
  "dffffff7g33/bg12/bg15/bg19/9fffbg31/dg137/ddg28/bg11/dffffff5g27/7g12/dg12/7fffffdg58/",
  "dfffffddg28/bfffbg29/7g23/7g11/7g50/dg20/bg23/37f5ffffffff77ffffffbg148/bg23/7g28/bg48",
  "/bg12/15fffff7ffffffffbg26/5ffff7g23/5g29/dfffff5g16/7ffff7f7g46/77g11/dffff77g18/5fff",
  "ff7fffffffff7ffffff77g17/5ffff7ffff77ffffff5g10/5g17/7g119/dfffff5g40/7g16/7f7g10/7g17",
  "/37fffbbg137/bg35/bg36/bffffffff"]

/-- Packed bitset 58 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask58 : Nat := sunMask% [
  "g45/37g15/b7fffff9dg22/ddg16/ddffff7fffff7g53/ddg106/dg155/5fffff7g10/7g66/dffff33ffff",
  "bg137/bg35/bg41/bg19/7g17/7g14/7fffff7g56/dfffbg17/3g23/bg11/bfffffff7g33/bg12/9fffff7",
  "fffffffffbffffffff7g10/1fffbfffff7g11/7f77g10/dg137/ddg28/bg11/ddg33/7g12/dg11/77ffffd",
  "dffff9dg22/bg35/ddg28/bfffbffffffbfffffbg16/77g22/77g10/73g17/7g23/bfffffffdg20/bg23/3",
  "7f7g16/bg172/3g77/bg12/15fffff7ffffffffbg31/5g23/5g29/dfffffdfffff7g10/7ffffff7g23/dg2",
  "2/77g11/dffff77g24/7fffffffff7ffffff77g17/7ffff5ffff77ffffff7g10/5g17/7g119/dfffff5g28",
  "/bg11/7ffffffdfffffffff7f7g10/7g17/37ffffbg137/bg35/bg45/"]

/-- Packed bitset 59 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask59 : Nat := sunMask% [
  "g17/dg44/bfffffffdg23/dg17/ddfff5dffff7g22/7g13/ddg15/ddfffffffff7g44/dg17/bfffffdg53/",
  "dg129/5fdfff7fdg11/bg63/dffffb3ffffbg229/7fffff7ffffffff7ffffffff7g14/7fffff7g56/dfffb",
  "fd9fffdg19/bg14/bg11/bfffffff7g33/bg12/9fffff5g18/7g10/1fffbfffff7g25/dg138/d9g27/bfbf",
  "ffffffffdd9ffffdg27/7ffdfffffffffdfdfffffffffdffffffdffff9dffffdg17/bg11/dg23/ddg32/bf",
  "fffffbfffffbg16/77g22/77g11/bg17/7g22/bbfffffffdg33/7g10/77f5g189/3ffbg74/bg12/37bg13/",
  "bbffbffffffff3ffbg15/7fbffbg17/77g16/7fffffbg12/dfffff5g17/7g23/dg22/77g11/dffff77g24/",
  "7fffffffff7ffffff77fff7g18/5ffff77ffffff7g10/5g16/77g121/dffb5g28/bffbffffffff7ffffffd",
  "fffffffff7f7g10/7g17/37ffffbg137/bffbfffffbfffffffffdfbfffffffffdffffbg45/"]

/-- Packed bitset 60 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask60 : Nat := sunMask% [
  "ff9ff9ff7f7ffffdfdffffffff7f7g18/bg14/3dfffffddfffffffff7fddffffffffdddg10/dfff9bfd9ff",
  "1dddfffdg22/1ff9fffffff9bfddfffffbf73ffff5fddffffffff75fdg26/9dg10/dfdfdg17/bfddffdg20",
  "/ddfffdg23/ddffdfffffffbg113/dfffffffdfdg17/bg25/7fffffffdfffff9fffffffff7fffdffffffff",
  "fdfdfffdfffff9g111/bg23/37g10/bdfffff5ffff57fdffffffff7dg37/dffbfffffbbffbffff7bffff7f",
  "fffffff3ff7bff7f7ff33ffbff7f7ff33ffff7ffffff7ffff7ff7ffffffff77g17/3g13/ddff9fd9fffdg1",
  "9/bg14/bg11/9dfffffd7g27/bddfff3d7g218/bbfd9fffdfdg14/7f7bfffffbfffffffffdd9ffbfdfffff",
  "fbg19/77fddfffffffffdfdfffffffb3d7fffffdffffddffffdg17/bg11/ddffffffff9g13/ddg11/dg20/",
  "bffffff9fdfff1g16/77f7fffbfffffdfffff5f5ff33g11/9ffffdff5ffffffff77fdffffffffddfdfffff",
  "fff91ffffddfdfffdg16/77g10/55fffffff5ff57f5g27/dfdg26/9dg10/dg23/9dg10/bg12/dg17/dg10/",
  "ddg10/9g12/3f59ffff7dfffffffb3ffbffbffff7fffdg13/3fffff77ffff7ffdg11/ddg10/ddffffffff3",
  "f7g110/9fff9ff9dfffffdfdffffffff3ffbfffbfff9g11/9bffdfffffbf75ffffff9fffffffff75g10/dd",
  "dfdff3g25/7fffffffff7fffffff7fff5g11/7g11/7fffffff7g12/dffffffffddffff5dffff7f7g111/9f",
  "f9ff1dg27/3bfffffdffbff7g16/7fbfffffffff77g12/dfdff1dffffbg219/"]

/-- Packed bitset 61 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask61 : Nat := sunMask% [
  "g10/7g15/7f7g33/3dfffffddfffffffff7fdg22/dfffbffdfff5ddg50/77ffff7fddffffffff75fdg26/b",
  "dg35/dg24/dg207/7g13/bg35/bg135/7g23/7ffdffffffff7g38/dffffffffbbfffffff7fffff7fffffff",
  "f3ffffffff7g14/3bffff7g11/7g11/7g32/dfff9fdg51/9dfffffd7g27/bddffffd7g218/bbfdg21/7f7g",
  "16/ddfffbfdg26/77fdg22/d7g10/ddg58/ddg11/dg27/9g23/7g11/dg11/3g11/9g17/7g29/dfdfffdg37",
  "/5g33/dfdg159/7g34/77ffff7g209/77ffffffdfffffffff77g43/7fffffffff7fffffff7fff5g11/7g11",
  "/7fffffff7g27/5dffffff7g111/9fffff1dg27/3bg28/7fbfffffffff77g17/1dg224/"]

/-- Packed bitset 62 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask62 : Nat := sunMask% [
  "g10/7g15/7f7g33/3dfffffddfffffffff7fdg22/dffffbfdffffddg27/3g28/7fddffffffff77fdg128/b",
  "g121/dg45/7fffffffdg177/77g22/77g10/7g56/7fffff7ffffffff7ff7fffff7g14/7fffff7g23/7g32/",
  "dfffbfdg39/bg11/bdffffff7g27/bdffffbf7g221/dffffdg18/7g16/ddfffffdg26/77fdg22/d7fffffd",
  "ffffddg58/ddg11/dg20/bffffffbg22/77g22/33g11/bg16/77g22/bbfffffffdg41/5ff77f5g29/dg159",
  "/7g28/bffffff7g41/bg120/dg16/7g52/77g43/7fffffffff7fffffff7fff7g23/7fffffff7g27/7dg118",
  "/bfffffbdg27/bbg11/7g28/77g17/3dffffbg219/"]

/-- Packed bitset 63 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask63 : Nat := sunMask% [
  "g10/7ffffffdffffffff7g35/3fffffffdfffffffff7fdg27/bfd9fffdddg26/3ffbg17/bfffffff7fddff",
  "fffffff7fdg42/dg17/bfffffdg183/dfdg17/bg211/7g35/7g56/7fffff7ffffffff7ffffffff7g14/7ff",
  "fff7g56/dfffbfd9fffdg19/bg26/bfffffff7g257/d9g29/bfffffffffdd9ffffdffffffbg19/77fddg19",
  "/bfdg11/ddffffdg17/bg11/ddg22/ddg11/dg20/bffffffbg22/77g17/7f7ff73g11/bfffffff7fffffff",
  "f77g31/dg41/5g35/dg158/b3ffbg32/7g162/dg51/77ffffffdfffffffff77g17/7g25/7fffffffff7fff",
  "ffff7fff7g23/7fffffff7g27/7g125/bdg28/bffffffffbff7g16/7fbfffffffff77g17/3g225/"]

/-- Packed bitset 64 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask64 : Nat := sunMask% [
  "g10/7ffffffdg44/7fffffffdfffffffff7fddg33/dddg47/bf77ffff7fddffffffff77fdg60/bg189/dfd",
  "g17/bg25/7g13/bg35/9g135/7g23/7ffdffffffff7g38/dg17/7fffff7g15/7f7g11/7ff77ffff7ffffff",
  "7fffffff7ffffffff77g17/7g17/bfddfffdg19/bg26/bg35/bfdfffff7g245/7ffffffbfffffffffdddff",
  "bfdffffffbg19/77fddg21/d7g10/ddffffdg29/ddffffffffbg13/ddg11/dg51/7g19/5fff3g11/bfffff",
  "ff5fffffffff7g64/7ffffffff5g35/dg74/bg83/b3ffbffbg29/7g161/bdg23/bg15/bbg10/77ffffff9f",
  "ffffffff77g17/bg25/7fffffffff7fffffff7fff7g11/7g11/7fffffff7g12/dg14/7fffffff7g117/bdg",
  "27/7bffffffffbg19/7fbfffffffff77g17/bg225/"]

/-- Packed bitset 65 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask65 : Nat := sunMask% [
  "f98fc8f11c00fd8c00ffffffff2f22fffffff18df1g13/1ff40f7cc64fd8c88ff0c0ff30c80f32e22fffff",
  "fff0cd0f31c80f95f91ff5ca0fddce4g14/5c90fffffff9fc88fb7afff1fbe0f778f8f578f0ff588ff3598",
  "0f15890ffffffff5891fbd8d4f90ff2f55cf6f5ccf6fffffff7eef6ff09f2f5ccf7f9f8faf32af2fffffff",
  "708f2f519f3ff08fff76efff10af2ffffffff08f2f3f8fffd8f88f51e00f58f42fffffffd8a8cff0a10fff",
  "ffffdfa08ff3b33f5fe4ff76a2af72a22ff4f4ff70a84f51f11g13/71a20f9ff08f5fe44f5fa00fffffff7",
  "fe66fffa1ff1fff1f9fb79fbfaaef1ff40fffa20fffa08fffa8ffffffff1fa00fffffffffb9ff3fa00ffff",
  "ffff1e02g13/98a88ff0f10ff8f11fbf808f32a22f9fa40f72a22f50800ff2afff31991g19/318f0f92f08",
  "f33e22f5f800fffffff12824ff2892fffffff9f9f9f36a26f1fe40f77d75f52820ff280ff32880f5fc44ff",
  "ffffff2890f73802f98f8ff11c0ff5880ffffffff108ffff483g10/80ff32faff1fa4fff182ff5280ffff9",
  "1ff32aaff10f0fffffffff089ff3180ff91fc4f11cc0f598f0fffffff118c8ff18d2f19ac1f9f9c8f33ae2",
  "f3feeff718e0f518d0ff18fff318c0g14/38fff319d1g109/d6f4ffffffff7ae2afffffff18cf8fffc98f1",
  "9c09f9fcf8f32eaaf9fec8ff6e3af50c08ff8cfff30c88f10c0effffffff2ebefffffff9bf59ff3ccffdff",
  "cdfffffff13859ff7f59fffffff9f849f33eebf7fa6bf73869f53c4fff384fffffcdf17849g13/33849f90",
  "f43f13c02f5882ag14/afbaf188f3f9f88af32aa2f1fbf3ffaaaaf5080aff4e0ff74cc6f90802g13/39c0a",
  "ff1f11fffffffff981ffffffff0901ff0910ffcd45fff908ff2b22ffff44ff89aaff0900ff090fff3991ff",
  "0920ffffffff8998ff3b26fd4f44f55c44f5cc44g19/5cc45fdfc4cf7ee66fffe44f74c66fdecccff6feff",
  "fccc4f54c44ffffffff4cf4f75d55f9cfa8fffffffde8e9fffffff9c8acffc8b8f9c8adfbfae9fffffffdf",
  "aedffcfa9ffeafaffc8affbf9b9fbccf8ffffffffe8b8fbd8a8f98f8cf31f91fd8f88fffffff10ff0ff8f9",
  "8f1ffe1fffffff3ffb3f1ffc4f74ff4f51f9fff0f9ff30f80f10f80ffffffff8f90ff1f84ffffffff1d13f",
  "58ff0fffffff98a88ff0810f5ccc5fffffff76e66f1fa40f70820f50820ff0c0fff0c80f98888ffffffff2",
  "ab2f31800fd3f31f13e00g13/1f800ff6914f1a801f9f808fbbaaaf5fb40f77b35fd2c00fffffff3688ff1",
  "6900ffffffffabb2fffffffdff5ff55c46f7ee6ffffffff54c45ffcf54f5cc45fffeeef76e66f5fe44f76e",
  "66f54f4cff4c4ff74cc4f54c44ffffffff4cdff7fe66f98f88fb9cf9fdf888ffffffff99b9ff88d8ffffff",
  "f9fa88fbfaaafdfeccff8fecfddcdcff999ffb8898fd8888ffffffff8898ffdfccf94f20f15c2ff5cc22ff",
  "fffff9f8a9fff83ff1c82ff9f828f7fef6f9fb60f74820f548f4ff482ff348a0f16e20ffffffff59b9fb59",
  "28fffffff55c4ff58c0ffffffff74cffff3a3ff9888ff9f80fffaaaff5fe4ff7082fffffffff080ff33bff",
  "f1088g11/9ff37a2g109/"]

/-- Packed bitset 66 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask66 : Nat := sunMask% [
  "f98f88f11c00f58c00ffffffff2f22fffffff18df1g13/1ff40f74c64fd8c88ff0c0ff30c80f32e22fffff",
  "fff0cd0f31c00f95f91ff5ca0f5dce4g14/5890fffffff9f888f37afff1fbe0f778f0f578f0ff588ff3598",
  "0f15890ffffffff5891f358d4f90ff2f55cf6f5ccf6fffffff76ef6ff09f2f5ccf7f9f8faf32af2fffffff",
  "708f2f519f3ff08fff76efff10af2ffffffff08f2f3f8fffd8f88f51e00f58f42fffffffd8a8cff0a10fff",
  "ffffdfa08ff3b33f5fe4ff72a22f72a22ff4f4ff70a84f51f11g13/71a20f9ff00f5fe44f5fa00fffffff7",
  "fe66fffa1ff1fff1f9fb79fbfaaef1ff40f7fa20fffa00fffa8ffffffff1fa00fffffffffb9ff3fa00ffff",
  "ffff1e02g13/98a88ff0f10ff8f11fbf808f32a22f1fa40f72a22f50800ff2afff31991g19/318f0f92f00",
  "f33e22f5f800fffffff12824ff2812fffffff9f9f9f32a26f1fa40f77d75f52820ff280ff32880f5fc44ff",
  "ffffff2890f33802f98f8ff11c0ff5880ffffffff108ffff083g10/80ff32f2ff1fa4fff182ff5280ffff9",
  "1ff32aaff10f0fffffffff089ff3180ff91fc4f11cc0f598f0fffffff118c0ff18d2f19ac1f9f9c8f33ae2",
  "f3faeff718e0f518d0ff18fff318c0g14/38fff319d1g109/d6f4ffffffff7ae2afffffff10cf8fffc18f1",
  "9c09f9fcf8f32e2af9fec8ff2e3af50c08ff0cfff30c88f10c0effffffff2ebefffffff93f59ff3c4ffdff",
  "cdfffffff13859ff3f59fffffff9f849f33a6bf3fa6bf73869f5384fff384fffffcdf13849g13/33849f90",
  "f43f13c02f58822g14/afbaf188f3f9f88af32a22f1fbf3ffaaaaf50802ff0a0ff74cc6f10802g13/31802",
  "ff1f11fffffffff901ffffffff0901ff0910ffcd45fff908ff2b22ffff44ff89aaff0900ff090fff3991ff",
  "0920ffffffff8998ff3b26fd4f44f55c44f5cc44g19/5cc45fdfc4cf76e66fffe44f74c66fdecccff6f6ff",
  "74cc4f54c44ffffffff4cf4f75d55f9cfa8fffffffde8e9fffffff9c8acffc8b8f9c8adfbfae9fffffff9f",
  "aedffcfa9ffeafaffc8affbf9b9fbc8f8ffffffffe8b8fbd8a8f98f8cf31f91fd8f88fffffff10ff0ff8f9",
  "8f1ffe1fffffff3ffb3f1ffc4f74ff4f51f9fff0f9ff30f80f10f80ffffffff0f90ff1f84ffffffff1d13f",
  "58ff0fffffff98a88ff0810f5cc45fffffff76e66f1fa40f70820f50820ff080fff0880f98888ffffffff2",
  "ab2f31800f93f31f13e00g13/1f800ff2914f1a801f9f808fbbaaaf1fb40f73b35f52800fffffff3288ff1",
  "2900ffffffff2bb2fffffffdff5ff55c46f7ee6ffffffff54c45ff4f54f5cc45fffeeef76e66f5fe44f76e",
  "66f54f44ff4c4ff74cc4f54c44ffffffff4cdff7fe66f98f88fb9cf9fdf888ffffffff99b9ff88d8ffffff",
  "f9fa88fbfaaafdfeccff8fecfddcdcff999ffb8898f98888ffffffff8898ffdfccf94f20f15c2ff5c822ff",
  "fffff9f8a9fff83ff1c82ff9f828f7fef6f1fb60f74820f548f4ff482ff348a0f16a20ffffffff59b1f359",
  "20fffffff55c4ff5880ffffffff74cffff3a3ff9888ff9f80ffbaaaff5fe4ff7082fffffffff080ff33bff",
  "f1080g11/9ff33a2g109/"]

/-- Packed bitset 67 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask67 : Nat := sunMask% [
  "fffffff7fffffdff7g11/7ffffffff7g17/5ff7ff7fffffdffffffff7g11/7g16/dg15/ddfeg29/efff7ff",
  "fffffeff77ffff5ffffffdffff35ffffddg11/7g10/dfffff75ffff5cg11/efffff5dg11/9g16/9ffff5ff",
  "ffffebfff7g18/2g22/5ff6ffffffffdfbefffff7g10/beffffb7ff5ff7ffffffff7fbffffff7ff7ffeffd",
  "ff7g16/b6fffff7ff5ffeff7ff6ffffffff7ff6ffffffff7fffffffbfffffbefffff6g10/bg36/6g11/eg1",
  "4/9fbeg11/7ffff9efffffeffdfb7ffffffffdfbfffffbfff3g25/9ffffff7fffbfefffff7fffffffffb97",
  "fff6dg11/9ffff6fffffffeg10/bffffef7g10/d6fffffffff2fffff797ffdfffff5ffefffbf6ffffffff5",
  "1fffff5f7g11/eff7ffeff5ff6fff1g13/7ff77feg15/3fffff5f6g15/dg11/59efff5dfff7g11/37feff7",
  "ffeff77ffff5fbffffdffff35g17/7fffff59g136/eg10/3ff7ffffffff32g11/7ffff7ffffffeffff3bff",
  "ffbg12/3g10/bff7g22/bffffff7g10/bffffffefffffeff7fffff7g14/eg23/7g15/9g23/effffff9ffff",
  "3bfffffbg16/cf7fff4fefff3f6g15/df6g27/19g17/9ffffbbg10/dffffffbfffffbffff3fffff1dg10/b",
  "ffffffbfffdff7ff55deff5cf6g29/eff7ef6fffff6ff77g17/efeffdddefffffffff6fffffdd7g123/dg1",
  "0/55fffffcffff7g20/efff5ffff7ffffffdg10/ddg11/efffff7feg110/dfffffdbg23/6dfff3g11/bbbf",
  "ff7fbfff77ffffdg11/36g17/ag16/dddfff7ff7ffffffff77f7fffdf7ff7ff7g14/5fffff77ffff5fffff",
  "fdf7ff75ffffffd7fffffffff7fffffff7ffffffffb9dg22/ddg11/beffbfbefffffeffffffffdfffffffb",
  "ffff8ffffd9dg29/defffef6g10/defffff7fffeffffff9g12/7fff5g11/cbg10/7f6g15/59fffffffff55",
  "dfff5cf6ffffffff74dffff7f7ffbeffffff9efffefeff5ff7g15/cb7ff37fffff5feg15/7b6g109/"]

/-- Packed bitset 68 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask68 : Nat := sunMask% [
  "g55/5g11/dffffffff7g11/7g16/dg16/dg46/77ffff5g11/37g35/5g53/dffff5fffffffbg45/7g37/bff",
  "f5g11/7ffffffff7ff7fffffdff7g17/7g52/bg131/bfff3g25/dffffff7g22/9ffff7g55/7g15/7d7ffdg",
  "53/dg20/7g58/bg21/7fffff7fffff7fffff5g11/7g176/7ffffffff7g17/7g11/3g29/bff7g22/bg39/7g",
  "91/bg24/7fff7g23/df7g28/9g23/bg10/dg23/5g25/7fff5ffff7dg34/7g11/77g22/dg144/dg17/dg34/",
  "7g199/bg10/7g17/7g35/dg31/7g14/dfffff77ffff5ffffffff7fff7fffffff7g17/7g68/dg17/dg84/5g",
  "23/7f7g15/5g35/7g22/5g20/7fffffffffdg17/7f7g109/"]

/-- Packed bitset 69 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask69 : Nat := sunMask% [
  "fffffff7ffffffff7g38/5g11/dg20/7g16/dg16/dfeg33/7g10/77ffffdg11/3g18/7g10/dfffff75g17/",
  "efffff7g29/9ffff5g11/7g18/2g121/7ffdffeff7ff6ffffffff7ff6g22/beg53/6g11/eg29/7g11/eg26",
  "/3g44/7fffffffffbfffff7g17/7g36/d7fffffffff3fffff7d7ffffffff7ffffffff7ffffffff7fffffff",
  "f7g14/7ffeff7g23/7ffeg23/eg15/dg34/3ffeff7fffff77ffff7g30/7g226/bff7g47/eg53/7g15/9g35",
  "/3bfffffbg24/eg21/df6g27/9g23/bbg10/dg23/5dg10/bffffffbffffff7ffdddeff7dg34/7ef6ffffff",
  "ff77g19/effdfdefffffffff6fffffdd7g123/dg10/75fffffdg34/7g18/dg17/7feg110/dfffffdg24/6g",
  "16/bfbfffffbfff77ffffdg11/7g35/dddfff7ff7ffffffff77fffffff7fffff7g14/5fffff77ffffdg19/",
  "d7fffffffff7fffffff7fffffffffbdg57/dg17/dbdg34/ef6g17/7fffeg23/7g23/7f6g26/5ffffffffef",
  "fffffff7g26/eff5g23/7g26/eg109/"]

/-- Packed bitset 70 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask70 : Nat := sunMask% [
  "g16/7g11/7ffffffff7g17/dfffff7fffffdg20/7g16/dg16/dg46/77ffff5g11/35ffffddg11/7g10/dg1",
  "1/7dg17/7g12/9g16/9ffff5g11/7g149/7g11/7g11/7g13/bg96/7ffffdfffffffffdff7ffffffffdg11/",
  "3g44/7g11/7g16/9g41/d7g16/97ffdg12/bf7ffffffff7ffffff7f7g14/7fffff5ffffff3g16/77g17/3g",
  "23/dg17/dg72/9g219/bff7g40/bg76/dg30/dffff7g55/7g46/9ffffbbg10/dg17/3fffff7g11/bffffff",
  "bfffdg56/7g26/dfdg17/d7g146/7g29/7g149/dg35/7g11/bbbfffffbfff77g16/77g35/ddfff7ff7ffff",
  "ffff7ffffffdf7ff7ff7g14/5fffff77ffff5g11/75ffffffd7fffffffff7fffffff7fffffffffbdg35/bf",
  "ffbfbg28/bffffdbdg29/dg35/9g16/7g23/7g34/7g31/9fffffffff5g23/3g25/bg110/"]

/-- Packed bitset 71 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask71 : Nat := sunMask% [
  "g16/7g11/7ffffffff7g17/dfffff7g26/7g33/dg46/77ffff5ffffffdffff35ffffddg11/7g10/dffffff",
  "7g23/5g29/dffff5g53/7g41/5g11/7g17/dg209/3g44/7g11/7g59/7g17/7g158/7fffff7fffff7fffff5",
  "g185/7ff7ffffffff7g17/7g17/bg23/bff7g29/7g147/dg11/7f7g17/7g63/dg17/7fffff7g22/dff7fff",
  "7fffffff7g41/7g26/dg167/7g29/7g210/7g17/7g35/dg31/7g14/dfffff77ffff5ffffffdfffff5fffff",
  "ff7fffffffff7fffffff7fffffffffdg23/dg34/dg17/ddg37/7g41/7fff7g11/dg11/7f7g32/7ff7g17/7",
  "g20/5ff7g20/7g26/7g109/"]

/-- Packed bitset 72 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask72 : Nat := sunMask% [
  "fffffff73ffffdffdfffffffff3f7ffffffff59g16/5fffff7ddfffdffdfffffffffdfffff7f7g14/79dff",
  "f9ffdffffdfffddg17/dfdffffffff9fddfff7bfff1fbfff77ffffdg11/75fdffdddg10/5ddffbd9fff9g1",
  "1/ddg22/ddffff9f9g16/9dfffdg17/dg134/5ffdffdff7g11/7ff7ffffffff3fffffdff7ffbfbg18/dg28",
  "/bdffbfbg27/9ffdg11/5ffbff7ffbfffff9fffff7fffffdffdffffffff7ffdg20/3fffff9g11/5ff5ffff",
  "ffff13f7fff7fdffffffff9f9fff77f7ffffffff77dg21/dfd5fffffffffb9dff7b97ffffffff3ffffffbf",
  "7ffffffff33fffff7f7g10/b7ff33ffff7ffffff3g16/77fffff7f7g10/bfffbbbg10/9fdfff9g19/dg15/",
  "bg11/1dffffffdg27/3dffff9dg219/bff7fff3g16/bbfffff7g10/bfffff77ffffffbfff73g40/bbf7fff",
  "fffffdbddffd9g30/bffffbbfffdfbg12/dfffffffffdfdg21/9dg28/3g11/dffffff9ffff3bg10/9dg16/",
  "7fffff5dg10/99ffffbbfffdffdffdddg27/dfffffdfd5ff7ff7ffffffff77fffffffdg14/ddddffffffff",
  "f5dfff7dd7g117/1fdfff9fdffffffff31fffffdfdff3g23/75fffffffdg15/5fdfffffffffdfdfff9g112",
  "/dfffffdg29/1fffff9fffffbbbfffffbfff77g16/77fffff7g28/dddfff7ff7ffffffff55fffffdf7ffdd",
  "f7ffffffff77f7ff5fffff77ffffdg11/7fffffd5d7fffffffff5dfff7ff7ff9ffdfff9dffffffdg15/dg1",
  "2/bfffbfbfffdg14/dfffffffffdfdffddddfffffffff9fdg14/15dg24/7ff1df7ff9f97ff7g17/dg11/75",
  "ffffd7f7fffffffffdffffbg220/"]

/-- Packed bitset 73 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask73 : Nat := sunMask% [
  "fffffff7fffffdg14/7g26/5g11/dg20/7g33/dg17/dfdg15/7g10/77g16/7g18/7fffffdg17/dg47/9g15",
  "7/dffdfffff7g11/7ff7g20/bfbg47/bg33/9ffdg11/7g14/dfffff7fffffdg11/7ffdg26/9g11/5ff5fff",
  "fffff9bfffffffdg14/7g11/7g23/dfd7g10/9ffffbf7ffffffff7ffffffbf7ffffffff7bfffffff7g14/7",
  "fffff7g23/7g24/bg17/dg84/dffffdg220/bff7g52/bfff7g44/7g15/9g35/bbfffffbg24/dg21/9g29/b",
  "g23/bbg10/dg23/5dg10/b9g15/dg44/7ffffffff77g22/dddg10/7dffffdf7g123/9fdffffffff75fffff",
  "dfdg27/5g23/5g17/9g112/dfffffdg49/bfff7g17/7g35/dfffff7ff7ffffffff55fffffff7fffff7g14/",
  "5fffff7fffffdg11/7fffffffd7fffffffff7dffffff7g17/dg65/dffdfdg27/9g26/7fffff7ffffffff7g",
  "17/dg11/7ffffffff7g235/"]

/-- Packed bitset 74 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask74 : Nat := sunMask% [
  "g13/dg53/dg41/bffdfffffffffdg17/dfdg20/3fbfff77g16/75g17/dg23/dg23/dg23/dg157/dfffffdf",
  "f7g35/bg49/bg33/bg14/7ffffffffbfffffbfffff7fffffdffdffffffff7ffdg20/3fffff9g23/33fffff",
  "7g16/77g10/77g22/dff5g14/7bf7ffffffff7ffffffff7ffffffff3ffffffff7g14/7fffff7g23/7fffff",
  "fff7g10/bg22/dg19/dg27/dfffffffdg28/dg225/bg23/bg31/bg48/7g56/dfbg12/dg11/dg63/dg11/3g",
  "11/9g17/7fffffddg10/99g15/dg44/7ffffffff77g35/5g142/7ffffffdg28/75g23/5g11/dfffff9g112",
  "/dfffffdg49/bfff7g24/7g28/dfffff7ff7ffffffff77fffffdf7fffdf7g14/5fffff7fffffdg11/7g18/",
  "5dfff7ff7ff9ffdg65/dg11/dffdfddfffffffffbg16/1g26/7fffff7ffffffff7g29/7fffffdg238/"]

/-- Packed bitset 75 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask75 : Nat := sunMask% [
  "g13/dg12/7f7ffffffff5g23/7ddg41/dg11/dffffdg28/bfdg11/bfff77ffffdg11/75ffffdfdg10/ddff",
  "fffffff9g11/ddg22/dfffff9f9g16/ddfffdg191/dg61/bg42/7g14/dfffff7fffffdg41/9g11/5ff7fff",
  "fffff3ff7g14/dfffff7ff7ffffffff7g44/7g17/7ffffffff7ffffffff7g11/7ff7fffff7g23/7g42/dg3",
  "5/bg11/9dg34/3dffffbdg219/bffffff3g34/bg13/bg46/bf7g10/dg45/dfbg76/7g11/dg11/3g11/9g17",
  "/7g17/9fffffbffffdffffffdg28/dfffffdfd7ff7ff7ffffffff77g161/1fffffdg10/b3g10/3g23/75g2",
  "3/5g17/9g112/dg35/1g19/bfff77g16/77fffff7g30/dfff7ff7ffffffff77fffffff7ffddf7fffffffff",
  "7ffff5fffff77ffffdg11/7fffffffd7fffffffff5dffffff7ff9g43/bfffbfffffdg24/dffffdddg10/9g",
  "17/5dg28/dg41/7fffff7g237/"]

/-- Packed bitset 76 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask76 : Nat := sunMask% [
  "g13/dg14/7ffffffff5g17/dfffff7fffffdg20/7g16/dg15/ddg46/77ffffdg11/75ffffdg12/7g10/dg1",
  "1/ddg30/9g16/9ffffdg161/7g11/7g11/7g13/bg81/bg14/7fffff7ffbfffffdg11/dg11/7g44/7g11/7g",
  "16/dffffff7g34/d7g16/97g15/bf7ffffffff7ffffff7f7g11/7ff7fffff7ffffff3g16/77g41/dg47/7g",
  "35/7ffffffdg219/bg55/bg48/7g15/9g35/bbfffffbg88/dg11/3g11/dg17/7g17/bg10/dffffffddg27/",
  "dffffffff7fffff7g32/dddg10/7ffffffd7g117/3fffffbg22/3g24/7g23/7g130/dg35/1g11/bbbfffff",
  "bfff77g16/77fffff7g29/ddfff7ff7ffffffff7ffffffff7ffddf7g14/5fffff77ffffdg11/7fffffffd7",
  "fffffffff7fffffff7fffffffffbdg35/bfffbfbg33/dfdg10/bg17/5dg35/9g40/7g237/"]

/-- Packed bitset 77 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask77 : Nat := sunMask% [
  "fdbff9ffff77fdfdfdg19/5fff7g19/7ddf5fdfdffff9ffffffffdg21/dg10/5db5fffdfdg16/bg11/bg10",
  "/bf7f77ffff5fdf5ffdfbff75ff7fdfdf5g11/7fff9fff9bg10/dg23/ddffffff9fbg14/9dfbfdfdffff9g",
  "142/dfffffffff5f7fbf7fffffff7fff7fffffff7fffffffffdfffbfff7fffbfffff5fffbf9g44/7ff7g26",
  "/df77fffdfdf7ff77fdg11/dfdfdffffffff5ff5g25/bffffffff77f7ff35fffffff3ff37fffff3g13/3ff",
  "37fffffff7fffff7fff1g17/7g16/3ffdbfbfff3d3ffff97ffffffff7ffffff7f7g11/3ff77ffff5ffffff",
  "3dfffdf93ffffffff77ffffd7g11/3fbfffffffffbffdff1ff5fff9g16/3ff3ffbff3ffffffff3bf3fffff",
  "fffbdf9fffdf9ffbffffffff5g14/3ffffff9g219/bbff9ff3ffffffffdffffffff3f7ffffffbfffffffff",
  "979ffbffbf7fbfbfffdf9g17/dg21/d7fffbfffffbdbffdf9g16/bfbg10/dbfffbbbffffbg11/9bg14/ddd",
  "g22/bfb9g11/dffffffff7f77ff7f77ffdf77ffff3bff3f33ffffffff9ffbfffff1ff9fbfff7ffdg22/bff",
  "dg35/5ffffffff7g33/dffffd7g22/9g11/dg23/ddg23/dg55/bfffffbg12/3ffffbbf7g23/7fff7f7ffbf",
  "ffffbg24/7ffffbg110/dfff9ffbg16/bfffbfffbfff5fff3fff9f9fbbbfbf5fbf3f77ff5fffdf1fffffff",
  "77ffffd7df5ffffffffbg17/ddfff7ff7ffffffff77fffffff7ffddf7fffffffff7ffff5fffff77ffff5ff",
  "7dffdffff7fffdfffdg10/7fffffff7ff9bfbdff9dfdfdf9bdg15/bfbfffffffffbb9fbfbbbfdg13/dfdff",
  "9ffffffffdfddffdffffffffbfbg12/9ff5dg19/bffffffffdffffffff9fffff7fffff7ff7ff3fff9f5fff",
  "fffff7ff7ff7g237/"]

/-- Packed bitset 78 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask78 : Nat := sunMask% [
  "g13/dg23/dfff7g20/ddf7g39/dg11/df7g45/bfff77ffffdg11/75ff7g17/7fff9g15/dg31/9g16/9dfff",
  "dg159/7f7fff7fffffff7fff7fffffff7g13/bfff7fffffffff7fffffbg47/7g28/77g13/dg11/dg15/7g3",
  "5/7ffff77g10/77g22/77g52/7g10/dffffff7ffffffff7ffffff7f7g11/7ff77ffff5ffffff3dfffdg11/",
  "77g17/3g41/7ff7fffff3ffffffff3ff3g11/bg32/3ffffffdg275/bfbfffffbg40/7fffffffffbg41/bbf",
  "ffffbg78/77ffffffffdf77ffff7fffbf77ffffffff9ffbfffffbg82/7g198/3fffffff7g27/7g35/7g151",
  "/5fff3fffffffbbbfbfffbfbf77ff7fffffbfffffff77g17/bg17/ddfff7ff7ffffffff7ffffffff7ffddf",
  "7fffffffff7ffff5fffff77ffffdg11/7g18/7fffffff7fffffffff9dg35/bfffbfbfbg44/bg17/7dg43/7",
  "g29/7g240/"]

/-- Packed bitset 79 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask79 : Nat := sunMask% [
  "g63/dg41/dg10/5dg47/bfff77ffffdg11/75g28/9g11/dg23/ddg23/ddfffdg149/dg53/7g90/dg16/dg1",
  "1/dg12/dg28/bg23/3g23/7g11/7g48/bg13/7ffffffff7ffffff7f7g11/7ff77ffff7ffffff3g16/77g17",
  "/3g11/bfffff9g53/bdg34/3ffffffdg219/bbffbg20/7f7g18/bfffffffffbfbg46/7g10/dg47/bg52/bg",
  "23/7f7fffffffffdfffffff7fff3f7fffffffff9g17/7g28/dg35/5ffffffff7g33/dg164/bfffffff7g23",
  "/7g155/dfffbg31/dfffbfffffbfbbffffffbfbf77g16/77g17/bg18/dfff7ff7ffffffff77fffffff7fff",
  "dg11/7ffff7fffff77g16/7g18/7fffffff7g114/bff5dg37/bg32/7g243/"]

/-- Packed bitset 80 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask80 : Nat := sunMask% [
  "g10/7ffffffdg47/dg17/dg32/5dfdg49/77ffff5fdfffffffff75g40/dg23/ddg23/dffbfdg159/dg43/7",
  "fffbfffffdg50/7g29/dg13/7ffdg11/dg12/7g52/3g23/7g11/7g56/7fffff7g15/7f7g11/7ff77ffff7f",
  "fffff3fffffff7ffffffff77g17/3g17/1ffdfffdg16/3ffbg14/7g14/9g32/bffffffdg246/7ffffffbff",
  "fffffffdfdffbffff7fffbg23/dg21/d7g10/dfffffdg16/bg36/9g66/7fffff7fffdfffffff7fffff7fff",
  "ffffff9g91/7g33/dg40/dg23/ddg23/dg74/bfffffff7g23/7fffff7g156/bg24/bfffdfffbfffffdfbbf",
  "fffffffbf77ffdfffdfffffffff77g17/bg22/7ff7fffffffff7fffffff7fffdg11/7g10/77g16/7fffdg1",
  "4/7fffffff7g117/7dg37/bg21/9g254/"]

/-- Packed bitset 81 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask81 : Nat := sunMask% [
  "g10/77g29/7g23/7ffffffff9g41/5ff7g34/bg14/77ffff5ffffffdfbff75g40/dg23/dg24/9ffffdg159",
  "/7f7fff7fffffff7g29/7g60/7ff7g26/dg16/dg11/dg12/5ff7g34/77ffffbg11/3g23/77g17/7g34/7g1",
  "1/7fffff7g15/7f7g11/3fff7ffff7ffffff3ffffdffbffffffff77g17/3g17/1g23/7ff7fffff7fffffff",
  "f7ff7g20/bffffffff7g14/3g469/7fffff77fffff7ffff7fffff77ffffffff9ffffffff7ffbg79/7g185/",
  "bg20/7g27/7f7ffbfffffbg147/bg16/bg11/dfff7fffffffbbffff7fff7f77ff7g13/77g17/bg17/dffff",
  "7ff7ffffffff77fffffff7fffdg11/7ffff7fffff77g11/dffff7g18/7fffffff7fffffffff9ffffdffbg2",
  "9/bffbfffffdg18/9g41/7g50/7g23/7g240/"]

/-- Packed bitset 82 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask82 : Nat := sunMask% [
  "g10/37fddfbdg19/5fdf1g13/dfffbf7ddf5ffffffffdfbfffffbg22/dg10/5ff5ffdffdg28/bg14/77fff",
  "f5fffdffdfbff35ff7fddffdffffffff7ff7fffff5ffffffff7ffff5dg17/7g12/9g16/ddfff5g11/7ffff",
  "ff7g29/7ffff7g13/bffff7g12/bfffffbfbf7ffffff7ffbf7fbfbg14/7g32/5f7fff7g11/7fffffff5g13",
  "/bfff7fff3fffbf5fffbf9g44/7ff7g17/dffffffffdf77fffd7ffffffffdg11/dfdfffffffff75ff7g23/",
  "5g10/77ffff35fffffffff935g15/9fffffb77fffffffffdf5fff9f1fffdg11/df5g11/7fff973ffffffff",
  "fd3fffff7g10/9ffff7f7g10/93fff7ffff5ffffff7dfffdf9fffffdbff77fbffdg12/7g17/ddfdfddg20/",
  "7fffbf1g11/3fffffffffbf3fdf9fffffdfffffff3g21/df5g145/7ff7bfffffffbfffffffffbfffffbf7f",
  "ffbg13/bg49/bffffff7g22/bfbfffbfbg50/7f7fffdg30/dffff7g23/dg11/7g48/b71ffff77ffff77fff",
  "97ffffb73fffffffffdfffff9f1g11/3fffff3g15/bg39/dfdfffffdg12/7ffffffffdfdg15/dfdg17/dg1",
  "47/7g15/7g11/7f7g11/7fff7fffff7g11/7fffff7ffffffffddffffdffdg11/dg33/dfffffdfdffdfffff",
  "dg24/dfdg27/9fbfffff7f5fff1fff9fffbfbfbf7fbf3f77ffffdfdf1fffffff77ffffb7g29/ddfff7ff7g",
  "17/7ffddd7dg13/5fffff77ffff5fffdffddfff77ffffffdfdffffffff7fffffff7fffffffffddffffffbg",
  "29/bffbg24/ddbffbdfbffdddg28/7dfffffff7fffffffff9f9fffffffff9fffff9fffffff7fffbf3ff7ff",
  "5fff9ffffddfffffff3ff7g18/bfbg10/7ff5ff3g10/dffffff7ffdf9bffff9bffffbfff5ff7ffffbg11/d",
  "bff3fffffffdg12/bfffff7g109/"]

/-- Packed bitset 83 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask83 : Nat := sunMask% [
  "g10/3fffffbg20/7fff3g13/dfffbf7fff7g56/dg46/77ffff5ffffffdffff35ff7fddg11/7ff7fffff7ff",
  "ffffff7g23/7g29/dffff5g11/7g41/7g41/7g11/7g51/7fffff7g11/7g35/7g83/7g37/7dg37/7fffff37",
  "g10/37g22/7g12/7fffff7g17/7g11/7ffff77g143/7fffff3g23/3fdg15/bg23/7g145/7ff7bfffffffbf",
  "ffffffffbfffffbf7g17/bg56/7g24/bg122/dg11/7g50/7g41/7g11/7fffff7g76/7g26/dg167/7g27/7f",
  "7g33/7fffff7g137/bfffff7fffff3g17/bff7g17/7g35/dffff7ff7g17/7fffff7g14/5fffff77ffff5ff",
  "ffffdffff77g17/7fffffff7fffffffffdfffffffbg65/bg33/7ffffffff7g41/bff7ff7g17/3ff7g20/bg",
  "10/7ff7ff3g17/7fffffbg14/dg23/3g26/7g109/"]

/-- Packed bitset 84 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask84 : Nat := sunMask% [
  "g10/7ffdg23/5fff3g13/dfffff7fff7g39/dg13/7ffdg31/bg14/77ffff5ffffffdffff35ff7fdg12/7ff",
  "7g19/5dg17/7g12/9g16/dffff5g11/7g41/7g31/bfffffbg15/7fbg49/7fffff7g11/7g21/bfffffffbff",
  "fff7fffbfbg47/7g28/77fffdfffffffffdg11/dfdfffffffff7fff7g34/77ffff37g10/37g21/b7g12/7f",
  "ffff3g15/df7g15/97g10/d3fffff7g15/7f7g10/9bfff7ffff5ffffff7ffffff9fffffffff77fbg15/7g1",
  "7/dfffffdg20/7fffff3g23/3fff9g13/7g21/dg275/bfbfffffbg56/dg30/dg91/7g11/7g29/7g11/7fff",
  "ff7g103/dg167/7g27/7f7g33/7g149/7f5fff3fffffffbfbfff7fbfbf77g16/77ffffb7g29/ddfff7ff7g",
  "17/7ffddf7g14/5fffff77ffff5ffffffdffff7fffffffdg10/7fffffff7fffffffffddffffffbg32/bg24",
  "/dfffffdfbg33/7dg19/bg15/9g16/7ff7fff9g13/3ff7g237/"]

/-- Packed bitset 85 in the quad geo2r09pos y certificate. -/
noncomputable def certificateQuadGeo2R09PosYMask85 : Nat := sunMask% [
  "g10/77fdg23/dfff7g13/dffffffdff7ffffffffdg41/5ff7g34/bg14/77ffff5ffffffdffff75g17/7ff7",
  "g19/5g18/7g29/dffff5g11/7ffffff7g34/7g18/7g29/7g23/7g32/7fffff7g11/7g35/7g53/7g28/7g14",
  "/dg11/dg15/7g35/7ffffb7g10/b7g23/7g11/7fffff7g17/7g28/7fffff7g15/7f7g11/3ffffffff7ffff",
  "ff7ffffdg11/77g17/7g17/dg26/7fffff7g11/7g29/7g484/77ffff77ffff77ffff7fffff77g17/7g11/7",
  "fffff7g271/7g27/7f7g11/7fff7g17/7g151/5fff7fffffffbfffff7fff7f77g16/77fffff7g29/dffff7",
  "ff7g17/7ffddf7g14/5fffff77g11/dffff7g18/7g17/dfffffffbg32/bg24/dg41/7g50/7ff7ff7g17/7f",
  "f7g237/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R09PosYMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R09PosYMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R09PosYMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R09PosYMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R09PosYMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R09PosYMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R09PosYMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R09PosYMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R09PosYMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R09PosYMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R09PosYMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R09PosYMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R09PosYMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R09PosYMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R09PosYMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R09PosYMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R09PosYMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R09PosYMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R09PosYMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R09PosYMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R09PosYMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R09PosYMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R09PosYMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R09PosYMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R09PosYMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R09PosYMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R09PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R09PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R09PosYMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R09PosYMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R09PosYMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R09PosYMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R09PosYMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R09PosYMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R09PosYMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R09PosYMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R09PosYMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R09PosYMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R09PosYMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R09PosYMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R09PosYMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R09PosYMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R09PosYMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R09PosYMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R09PosYMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R09PosYMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R09PosYMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R09PosYMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R09PosYMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R09PosYMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R09PosYMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R09PosYMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R09PosYMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R09PosYMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R09PosYMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R09PosYMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R09PosYMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R09PosYMask57
private noncomputable def m57 : Nat := certificateQuadGeo2R09PosYMask58
private noncomputable def m58 : Nat := certificateQuadGeo2R09PosYMask59
private noncomputable def m59 : Nat := certificateQuadGeo2R09PosYMask60
private noncomputable def m60 : Nat := certificateQuadGeo2R09PosYMask61
private noncomputable def m61 : Nat := certificateQuadGeo2R09PosYMask62
private noncomputable def m62 : Nat := certificateQuadGeo2R09PosYMask63
private noncomputable def m63 : Nat := certificateQuadGeo2R09PosYMask64
private noncomputable def m64 : Nat := certificateQuadGeo2R09PosYMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo2R09PosYMask66
private noncomputable def m65 : Nat := certificateQuadGeo2R09PosYMask67
private noncomputable def m66 : Nat := certificateQuadGeo2R09PosYMask68
private noncomputable def m67 : Nat := certificateQuadGeo2R09PosYMask69
private noncomputable def m68 : Nat := certificateQuadGeo2R09PosYMask70
private noncomputable def m69 : Nat := certificateQuadGeo2R09PosYMask71
private noncomputable def m70 : Nat := certificateQuadGeo2R09PosYMask72
private noncomputable def m71 : Nat := certificateQuadGeo2R09PosYMask73
private noncomputable def m72 : Nat := certificateQuadGeo2R09PosYMask74
private noncomputable def m73 : Nat := certificateQuadGeo2R09PosYMask75
private noncomputable def m74 : Nat := certificateQuadGeo2R09PosYMask76
private noncomputable def m75 : Nat := certificateQuadGeo2R09PosYMask77
private noncomputable def m76 : Nat := certificateQuadGeo2R09PosYMask78
private noncomputable def m77 : Nat := certificateQuadGeo2R09PosYMask79
private noncomputable def m78 : Nat := certificateQuadGeo2R09PosYMask80
private noncomputable def m79 : Nat := certificateQuadGeo2R09PosYMask81
private noncomputable def m80 : Nat := certificateQuadGeo2R09PosYMask82
private noncomputable def m81 : Nat := certificateQuadGeo2R09PosYMask83
private noncomputable def m82 : Nat := certificateQuadGeo2R09PosYMask84
private noncomputable def m83 : Nat := certificateQuadGeo2R09PosYMask85
private noncomputable def m84 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [31748, 16, 72356, 167106, 27928, 25012, 50324, 102049, 126875, 116, 25172, 40274, 50415, 22472,
    17308, 145451, 220, 25090, 59228, 65835, 16914, 282, 76873, 59375, 169956, 97826, 43434,
    78320, 59240, 29581, 70949, 72873, 31221, 108793, 97852, 44488, 124882, 141768, 72697, 84365,
    25592, 31869, 137725, 237578, 34134, 182995, 68343, 50707, 200625, 42185, 214732, 78725,
    72441, 24140, 23229, 164125, 189137, 184680, 175028, 8087, 115172, 137820, 162271, 24200,
    28570, 76996, 146652, 64074, 96003, 45191, 60237, 170107, 120655, 207017, 59731, 7735, 18184,
    60270, 22944, 60286, 17749, 60077, 180759, 19573, 50971, 86174, 26371, 118268, 189734, 96229,
    41219, 107673, 95998, 38588, 96054, 7851, 229266, 193590, 38893, 1276, 1386, 164418, 92002,
    112368, 979, 43497, 84813, 1586, 99353, 190036, 172854, 92141, 194062, 71429, 73159, 42457,
    115185, 24581, 51558, 43654, 19156, 1740, 26540, 138081, 73350, 147739, 121321, 45978, 102501,
    173755, 129607, 23409, 24536, 198074, 1948, 28762, 213205, 173715, 179796, 155365, 60439,
    198857, 120414, 121882, 122300, 68471, 38957, 79788, 24618, 120962, 24634, 45893, 121308,
    65446, 29998, 102233, 120423, 160350, 248385, 19783, 98256, 32217, 51836, 69458, 80891,
    164596, 87717, 134337, 26816, 42276, 54107, 73655, 214761, 159166, 182346, 228148, 183590,
    134817, 82531, 138249, 28270, 47629, 192643, 46335, 102641, 102996, 190243, 96393, 125417,
    91950, 41254, 192506, 31703, 45829, 8591, 193686, 52181, 52514, 40568, 98279, 246334, 214415,
    212412, 89910, 10055, 26718, 64511, 11175, 136648, 77406, 26203, 3254, 43665, 215972, 233224,
    92809, 74009, 52892, 9511, 183339, 92900, 54496, 9527, 125733, 106087, 40138, 11445, 71599,
    10429, 149468, 35602, 86779, 53251, 54530, 203921, 10588, 11657, 102609, 26940, 99530, 67074,
    96935, 35723, 19272, 184816, 180283, 113917, 100423, 120073, 10033, 96308, 92694, 10170,
    141961, 66115, 145692, 61896, 122028, 35125, 122049, 127694, 53240, 88019, 47198, 11689,
    10701, 108190, 10782, 54566, 18874, 96955, 79254, 75111, 5156, 145966, 5210, 215211, 183183,
    213693, 215239, 216116, 93669, 215831, 237801, 193919, 186171, 67346, 191009, 192902, 196050,
    251457, 215283, 215311, 162498, 116761, 122891, 215312, 122997, 21354, 239693, 250587, 14244,
    241915, 161103, 64777, 199407, 100615, 56470, 215334, 192912, 163031, 256411, 131736, 162834,
    131764, 5574, 237887, 104173, 30487, 240628, 56591, 212611, 119524, 162598, 265681, 56610,
    219731, 56629, 132320, 101454, 215392, 104627, 227796, 248881, 15180, 229669, 201079, 94621,
    209766, 21560, 259262, 217970, 196337, 67662, 256692, 104752, 104826, 235485, 237952, 57241,
    132654, 193994, 128349, 194983, 172037, 174373, 189393, 212009, 212922, 200528, 247640,
    238003, 238035, 175718, 238060, 246828, 6545, 106296, 136044, 106310, 70166, 186763, 218538,
    117519, 205151, 72348, 215487, 173507, 220138, 172280, 238101, 188223, 91204, 176152, 144911,
    176168, 161817, 230974, 182029, 215593, 215615, 238175, 215651, 215690, 209273, 83975, 252961,
    206210, 205399, 27853, 58537, 259465, 89372, 154448, 205459, 63670, 240219, 105673, 16606,
    182195, 202918, 221061, 84082, 50039, 149163, 231054, 126713, 198500, 90843, 196768, 80657,
    85603, 50148, 90854, 154529, 159410, 222116, 265069, 149207, 238319]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [3, 35, 59135, 50283, 63768, 22488, 16829, 6834, 63832, 63805, 59157, 95826, 24032, 59136, 7012,
    44540, 197514, 59482, 7593, 50429, 7148, 72829, 129348, 234473, 22406, 22800, 120590, 28501,
    44363, 42038, 59294, 68831, 68372, 28551, 81340, 118435, 365, 22419, 28701, 95922, 41044,
    187740, 17323, 17137, 45135, 45056, 51410, 189845, 108847, 189768, 141832, 45601, 164029,
    17786, 73136, 34324, 125013, 8400, 145491, 92047, 78921, 51822, 3868, 138275, 19557, 107403,
    11773, 77437, 79077, 118303, 95957, 40538, 31333, 1014, 80749, 44902, 7807, 141816, 40313,
    102182, 1056, 175855, 1225, 129315, 168816, 72899, 25716, 46411, 203696, 198790, 19035,
    190054, 2888, 60909, 112863, 45840, 156753, 102386, 142272, 51807, 138361, 2304, 213169,
    185024, 96602, 146946, 33829, 28242, 160430, 11258, 174058, 3771, 67021, 69613, 3391, 163420,
    99064, 130204, 214441, 169524, 174089, 11432, 238980, 70424, 40164, 71682, 108204, 103835,
    193353, 119279, 190994, 146892, 186230, 108378, 93829, 97067, 48419, 161301, 56543, 222370,
    255163, 49148, 123820, 192992]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [22309, 39805, 149, 22266, 96141, 6871, 59502, 59525, 22395, 168397, 225225, 994, 120862, 61288,
    98157, 60322, 203963, 66722, 226476, 221351, 176438, 99012, 140432, 69575, 52875, 46282,
    183327, 192449, 115664, 146134, 262711, 104772, 27640]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22309, 39805, 149, 95801, 22266, 59502, 124842, 96141, 44582, 776, 22395, 7652, 65998, 168397,
    28075, 994, 120860, 98157, 30960, 211152, 51989, 66722, 99012, 69575, 52875, 183327, 115664,
    262711, 216192]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [39805, 95801, 149, 44142, 22266, 63852, 65998, 43927, 7652, 22752, 140432, 168397, 44342,
    225225, 28075, 7980, 90707, 30960, 68312, 211152, 226476, 107210, 176785, 25656, 46282,
    183327, 192449, 202496, 146134, 195136, 104772]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [77901, 39805, 65805, 44142, 6871, 59502, 59525, 31409, 69058, 7652, 18391, 168923, 43927,
    168397, 44342, 225225, 90707, 30960, 60322, 203963, 119844, 226476, 28124, 107210, 98232,
    25656, 140432, 52875, 46282, 183327, 115664, 93724, 202496, 146134, 104772, 27640, 37826]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [33943, 59135, 22266, 63768, 16829, 63832, 63805, 137398, 95801, 22395, 44148, 95826, 24032,
    33557, 7012, 25148, 68372, 31912, 68830, 149, 50429, 50354, 63950, 42326, 59280, 42038, 22406,
    196866, 65015, 589, 24108, 68312, 78272, 7270, 63899, 170029, 99324, 59482, 167743, 44582,
    120586, 298, 163649, 44363, 365, 22800, 188653, 44982, 80674, 45601, 7652, 227389, 51379,
    81342, 187740, 17323, 95957, 7803, 25716, 51410, 65998, 108847, 211152, 59458, 28075, 7980,
    189845, 8041, 125013, 65148, 243726, 127194, 50958, 60217, 7170, 80749, 7471, 40313, 102182,
    30960, 22752, 34324, 8400, 60406, 46411, 10876, 145491, 92047, 78921, 1686, 112863, 92085,
    156753, 138361, 86259, 125641, 67011, 3838, 3433, 190124, 52326, 244594, 195042, 53294,
    138275, 44052, 109513, 35704, 39306, 41130, 174484, 1014, 44902, 25893, 45100, 175855, 61290,
    189768, 190054, 2888, 176785, 45840, 102394, 142272, 51807, 51822, 108623, 19772, 2321,
    189977, 183550, 190067, 187932, 35032, 213169, 185024, 187960, 82323, 33829, 109392, 69613,
    214441, 66534, 200133, 174089, 109030, 193631, 115634, 54021, 238980, 70424, 43754, 31060,
    216281, 195077, 35894, 209571, 60689, 19519, 125846, 19557, 18843, 208840, 74178, 39275,
    233393, 193353, 250545, 119279, 146892, 107999, 197085, 215749, 186230, 108378, 32871, 139296,
    111007, 161301, 120252, 255163, 217271, 195136, 262711, 191427, 195263, 24914, 195269, 238608,
    228752, 200771, 263116, 141057, 192156, 85812, 258479, 162227]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 35, 39805, 227, 28551, 96141, 234473, 7727, 197514, 28501, 41114, 7593, 118435, 776, 95922,
    59502, 124842, 22922, 45056, 102115, 99012, 11773, 77437, 118303, 164029, 994, 120860, 50905,
    203696, 141887, 25656, 2304, 69575, 11258, 52875, 35058, 163420, 183327, 11432, 115664, 68686,
    69378, 103835, 93829, 67511, 216192]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 227, 234473, 28501, 140284, 124842, 72850, 59502, 41114, 117571, 776, 101975, 45056, 192245,
    31214, 25127, 22922, 120860, 17738, 102115, 25668, 192383, 77437, 68686, 164029, 1105, 73136,
    18378, 8169, 194707, 8324, 9085, 203696, 210734, 46474, 68617, 2304, 69575, 52875, 208829,
    28148, 150588, 89951, 99510, 38701, 65597, 103835, 253438, 231796, 103927, 208993, 216192]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 44142, 28393, 59502, 124842, 72850, 187328, 776, 45135, 117571, 95922, 25127, 22922,
    17738, 7671, 26019, 101975, 164029, 1105, 60059, 118435, 9085, 203696, 68617, 46503, 25656,
    25668, 2304, 182284, 52875, 193272, 183327, 65597, 102979, 253438, 212572, 48593, 215823,
    123820, 216192, 94983]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 59157, 22488, 43927, 28551, 44540, 44142, 234473, 197514, 28501, 45135, 7593, 95922,
    17786, 45056, 140432, 77437, 25127, 164029, 1105, 129348, 9085, 25656, 193272, 35058, 163422,
    183327, 11432, 11773, 103835, 190994, 93829, 48593, 123820, 94983]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [77901, 63832, 95801, 44142, 137398, 33557, 43927, 68372, 25127, 170029, 24032, 187740, 350,
    68977, 31438, 63948, 310, 65015, 34028, 106620, 99324, 45135, 7270, 156718, 34096, 44342,
    7652, 79468, 17355, 100375, 154614, 96138, 17374, 30960, 59656, 134427, 80717, 1105, 32016,
    95922, 178388, 63956, 8400, 34452, 95957, 119191, 60217, 7253, 8041, 29434, 227340, 22800,
    81340, 51097, 50958, 174484, 164029, 7471, 91659, 145491, 19097, 138070, 28075, 167316,
    108768, 25704, 18072, 8028, 28691, 9085, 142097, 138379, 225638, 64561, 100816, 200699, 7170,
    60059, 65998, 99376, 118707, 10876, 127551, 190050, 98200, 98230, 130173, 2927, 1686, 45840,
    9246, 127580, 179162, 146710, 51578, 152163, 141380, 208813, 172845, 183244, 46721, 187932,
    213169, 25858, 87890, 182284, 82323, 105904, 242798, 183327, 217107, 118740, 193617, 175903,
    34908, 238980, 11982, 122043, 60673, 60689, 44052, 142264, 102979, 88038, 130248, 18026,
    41130, 175855, 22752, 198790, 66719, 112863, 46503, 189856, 179491, 102394, 180947, 108623,
    60487, 121393, 26059, 102770, 224436, 109276, 88083, 107960, 93206, 170526, 187960, 154736,
    52769, 213049, 71277, 3277, 53820, 67011, 3433, 152156, 42714, 159142, 85728, 31060, 216281,
    18746, 175973, 138236, 74103, 19557, 86096, 217048, 145527, 93088, 88290, 152990, 47956,
    75150, 190994, 188106, 183602, 5243, 215749, 237181, 211552, 94040, 224728, 213752, 248311,
    212604, 48419, 15045, 215823, 205006, 217267, 57062, 195136, 263252, 123820, 104772, 181754,
    104801, 126356, 230581, 184374, 250318, 201089, 172066, 239678, 49171, 105021, 218017, 197465,
    98647, 94983, 258027, 246861, 214073, 210982, 262929, 162663, 31646, 105537, 233147, 228752,
    215727, 199985, 252333, 38227, 128575, 141057, 231672, 38279, 179699, 187243, 180525, 255852,
    126727, 258479, 172706, 162225]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 22266, 59135, 63768, 63805, 95826, 28551, 68830, 63852, 42038, 78272, 59294, 196866, 70696,
    149, 50429, 59482, 80674, 298, 149238, 101934, 44363, 17137, 227385, 40263, 102157, 22406,
    7012, 17323, 45601, 90707, 211152, 80749, 42372, 17786, 102182, 129258, 25716, 189845, 168923,
    70979, 86259, 79952, 185024, 190120, 11773, 109513, 22488, 41044, 101975, 200867, 1014, 44902,
    7980, 40313, 188653, 120804, 60322, 129348, 189768, 71393, 107210, 35278, 156753, 26029,
    138361, 140432, 3032, 174476, 174665, 155794, 97951, 254817, 11087, 54414, 3838, 200133,
    115634, 142215, 200211, 18843, 74178, 250545, 255163, 258418, 235154, 124120, 238588, 258583,
    188638, 141019, 248967]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22266, 16821, 59135, 100714, 63805, 68830, 42038, 196866, 120482, 59280, 29349, 149, 42326,
    78272, 167743, 50429, 80674, 151112, 28393, 298, 163649, 44363, 29174, 17730, 149238, 17137,
    86153, 24108, 101975, 7671, 25716, 72850, 63899, 227385, 22406, 17323, 175819, 65148, 211152,
    124842, 59458, 80749, 7803, 40994, 188653, 102182, 91854, 73108, 129258, 34324, 189845, 70979,
    156753, 138361, 86259, 84482, 254817, 185024, 172958, 26755, 109513, 65597, 216348, 184695,
    1782, 200867, 18314, 44902, 25893, 7980, 51379, 189768, 32005, 60406, 203696, 184495, 210734,
    53497, 68617, 23336, 2321, 137477, 151525, 39028, 79952, 89834, 35032, 54414, 107787, 11152,
    32566, 3838, 200133, 28148, 3956, 200211, 244594, 53223, 109154, 194800, 209571, 195042,
    19519, 42106, 125846, 18843, 232872, 74178, 215250, 111007, 237925, 120248, 211677, 255163,
    256897, 254594, 58251, 16529, 38306, 50019, 85812]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22267, 40415, 100714, 39821, 141097, 167743, 196866, 38522, 78272, 31903, 24000, 298, 33626,
    17005, 86139, 29349, 149, 22406, 28393, 137665, 140283, 127394, 40263, 44446, 127429, 234068,
    101621, 95873, 50912, 124973, 247467, 17137, 29174, 100153, 17730, 101975, 7671, 137744,
    32718, 124836, 60749, 1782, 44902, 7980, 188649, 91854, 81482, 18925, 73108, 18050, 129258,
    41017, 25716, 24161, 51379, 173027, 198745, 32140, 151525, 254817, 30005, 26755, 137925,
    109154, 203741, 91320, 67059, 184695, 23155, 18314, 78631, 776, 32005, 71393, 176690, 134239,
    51526, 53497, 68617, 8529, 26547, 185096, 96279, 137477, 109078, 79952, 89834, 89858, 32053,
    86529, 11087, 185024, 30061, 35471, 86729, 200133, 200211, 53223, 54190, 106788, 82496, 42106,
    108071, 65597, 216348, 215250, 161316, 237925, 101434, 256897, 188638, 15923, 238597, 58251,
    174961, 38306, 50019, 27919]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [22267, 40415, 63805, 22488, 24000, 38522, 17005, 28551, 298, 86139, 42038, 50429, 63852, 70696,
    59514, 80674, 28393, 33634, 22406, 22463, 24108, 59294, 225225, 86153, 127394, 40263, 29174,
    17786, 17730, 140283, 17137, 18917, 100762, 63899, 238656, 174277, 149982, 95826, 44363,
    127330, 129258, 25716, 41027, 7012, 124836, 1782, 69058, 25914, 84450, 189845, 175819, 35278,
    156753, 61509, 128937, 137477, 147592, 45530, 254817, 30005, 185024, 172958, 53976, 142215,
    137925, 109154, 91320, 41044, 200867, 42372, 170067, 113180, 120806, 84468, 60322, 34324,
    129348, 23209, 151019, 71393, 226476, 134239, 51526, 92085, 173027, 68617, 8529, 26029,
    140432, 23336, 108107, 96279, 213144, 109078, 215955, 32237, 11087, 28220, 86729, 32566,
    28242, 91012, 32664, 53223, 89951, 42106, 81279, 108071, 29031, 74178, 84776, 195129, 227759,
    104020, 236881, 161316, 123413, 256897, 162652, 233012, 188638, 255272, 16529, 146409, 201719,
    240237, 214271, 260383, 230648]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [197477, 50283, 59135, 77901, 63768, 6834, 63805, 127373, 22488, 38522, 44142, 95826, 16929,
    24032, 7012, 31409, 50429, 31912, 43927, 59482, 27945, 298, 225225, 59394, 63899, 65805,
    17137, 68831, 68372, 28551, 100375, 22406, 44342, 59294, 42038, 154614, 30960, 69058, 129348,
    227385, 127394, 44363, 140283, 120586, 172794, 69146, 28034, 127330, 63852, 17786, 45070,
    7652, 59953, 141816, 168923, 28714, 80674, 22800, 7170, 90707, 59656, 81454, 91706, 18391,
    51379, 95922, 8400, 81340, 17323, 95957, 8260, 42372, 40313, 91659, 84450, 51410, 203963,
    141832, 146791, 194068, 25656, 140432, 213144, 225638, 41044, 45135, 34324, 28701, 19035,
    107210, 156753, 138365, 189264, 174476, 84482, 137477, 215955, 183327, 130204, 214441, 60636,
    157380, 71664, 151767, 107403, 141108, 108811, 200867, 174480, 164029, 167316, 60059, 102182,
    19591, 98991, 60322, 72899, 17918, 189768, 167308, 71393, 226476, 180812, 190050, 35278,
    52058, 46503, 25669, 51807, 23336, 227428, 232893, 61509, 146710, 51578, 77093, 141380,
    174665, 155794, 98945, 254817, 32237, 11087, 117770, 109276, 25858, 114560, 170526, 154736,
    86729, 28242, 160430, 53792, 169524, 3433, 174089, 183349, 142215, 82046, 32664, 156627,
    18744, 35585, 109154, 209571, 121078, 89951, 190211, 82496, 100547, 121644, 53390, 71682,
    18843, 86096, 192848, 186054, 193353, 110641, 190994, 93724, 103911, 69936, 56156, 93829,
    246599, 123065, 94040, 232019, 248311, 202496, 56543, 255163, 49148, 146134, 123820, 104772,
    144524, 263780, 238831, 37745, 191607, 238863, 37826, 94983, 214073, 238588, 162652, 49701,
    258583, 199890, 189490, 172348, 140103, 188638, 112034, 226236, 252333, 247720, 16529, 16587,
    238265, 220978, 187133, 146409, 141057, 124484, 231672, 201719, 238297, 58801]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 197514, 227, 7593, 168397, 28501, 64057, 365, 234473, 193452, 371, 350, 70320, 2030,
    145491, 78921, 59136, 22463, 118303, 80749, 7807, 91807, 91694, 25716, 59525, 119844, 46411,
    66085, 46427, 28124, 91976, 176811, 112863, 45840, 164452, 185024, 67021, 109392, 69613,
    19557, 108071, 99106, 27640, 192992]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 35, 63832, 95801, 197514, 96138, 44540, 7593, 28501, 70979, 25127, 164155, 145491, 59136,
    80749, 7803, 7980, 25716, 46411, 78921, 112863, 45840, 107756, 213169, 185024, 67021, 69613,
    19557, 77437, 99106]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63832, 40415, 24000, 95801, 64057, 59514, 22267, 18917, 34096, 86139, 22463, 96138, 79468,
    34028, 7272, 99324, 33557, 187740, 25716, 350, 50958, 41027, 145491, 45840, 30005, 185024,
    25127, 310, 1782, 170067, 108768, 98160, 164159, 33740, 91976, 134239, 173027, 189856, 8529,
    180947, 170360, 32172, 88083, 172958, 31060, 10562, 100820, 108071, 131681, 215853, 172066,
    214645, 233012, 228752, 255272]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 227, 95801, 22267, 64057, 439, 197514, 22463, 96138, 7593, 77932, 168397, 7803, 193452,
    28501, 16902, 371, 350, 91807, 98142, 18917, 164155, 134239, 164452, 185024, 125107, 120876,
    50996, 66085, 91976, 176709, 45719, 45840, 96161, 114507, 198910, 10092, 81868, 3808, 67021,
    109392, 142188, 3544, 73718, 108071, 190936, 48064, 55953, 158035, 67481, 139768, 27638,
    178020, 233012, 218168, 261019]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [31744, 22266, 100714, 50324, 29349, 137398, 33557, 149, 59502, 163991, 17298, 196866, 220,
    158450, 59179, 65827, 40423, 25127, 22444, 167743, 149855, 65783, 76873, 40274, 68830, 63950,
    17011, 50461, 80691, 187740, 124842, 50493, 81342, 78725, 78320, 24108, 34006, 44375, 65015,
    59458, 597, 34229, 140288, 72697, 31804, 187756, 151112, 124973, 31861, 70327, 40994, 91694,
    96229, 146658, 44488, 120568, 42401, 17730, 188649, 175263, 184695, 23155, 72850, 127429,
    60059, 45100, 169333, 26371, 174484, 7671, 120875, 187328, 175836, 216253, 51195, 184680,
    31359, 87414, 22752, 72907, 179128, 117571, 60749, 180759, 101975, 18314, 1105, 43497, 216256,
    125013, 7900, 1332, 7253, 108591, 189186, 8028, 8041, 167292, 175855, 189137, 8400, 175856,
    189768, 17696, 7765, 108768, 98160, 73108, 129258, 18072, 44902, 7980, 100410, 155365, 100773,
    68617, 189856, 155339, 176479, 155795, 121393, 1782, 91717, 10876, 157290, 174292, 46435,
    10897, 142097, 183674, 138095, 120423, 35001, 137866, 183536, 101724, 208813, 39028, 7170,
    96409, 60406, 176690, 77196, 28922, 92141, 73155, 141906, 159790, 2888, 2169, 42586, 212477,
    23314, 53497, 102386, 107724, 219164, 26547, 108623, 32156, 200179, 207201, 46692, 151525,
    98945, 79952, 98277, 89834, 203696, 71425, 35273, 2142, 120414, 198868, 112875, 65446, 53567,
    187932, 81784, 176855, 109235, 20099, 89896, 102753, 81834, 207416, 113917, 224436, 3155,
    182284, 26735, 147680, 26203, 52820, 109308, 47123, 71535, 3838, 109392, 52875, 183339,
    193617, 3956, 43754, 197595, 71305, 32673, 125785, 243726, 100816, 125846, 53393, 65597,
    125385, 162371, 19004, 1686, 183066, 46085, 25821, 61630, 82175, 129959, 82224, 52640, 20119,
    134529, 61683, 184283, 101184, 174554, 46918, 96593, 92676, 150380, 35425, 26755, 213049,
    71277, 121441, 214748, 127492, 54454, 67011, 73958, 68163, 26778, 96873, 125733, 200211,
    52326, 42388, 90121, 102919, 112559, 113242, 86779, 61221, 93383, 53294, 9569, 42106, 121644,
    138275, 88019, 90168, 19557, 216348, 74148, 93088, 190243, 9600, 93121, 88307, 66418, 201152,
    77978, 9399, 194736, 79649, 183167, 47458, 10033, 41449, 80061, 211277, 179751, 170526, 66946,
    99631, 10184, 79070, 23117, 197616, 130330, 211205, 225447, 200133, 208829, 183361, 41507,
    91461, 240254, 194797, 182479, 32331, 216281, 121569, 183590, 176302, 74103, 190156, 108164,
    43861, 141127, 39306, 47726, 152838, 116496, 119595, 211369, 243503, 195113, 110497, 118049,
    65679, 47978, 36722, 75150, 201814, 116671, 99290, 193360, 242274, 216409, 216429, 213701,
    215235, 187515, 146892, 162482, 216122, 215250, 56010, 211393, 193882, 259301, 255981, 171518,
    216128, 103927, 48351, 204530, 239236, 234511, 21206, 211495, 165809, 158133, 196178, 21297,
    136160, 239965, 216469, 99936, 157046, 123067, 143968, 241915, 263771, 111007, 183418, 216543,
    246628, 167582, 177576, 212854, 108715, 69982, 117026, 5698, 186351, 166065, 216797, 246024,
    94167, 162618, 216547, 211677, 216591, 216607, 211690, 101883, 81308, 139465, 177684, 139537,
    193408, 150755, 56905, 166134, 223203, 244500, 14960, 252190, 199541, 149667, 208193, 200473,
    221175, 184353, 111481, 201229, 211816, 104627, 43239, 215798, 132488, 114968, 118984, 216147,
    249714, 114898, 195136, 210056, 201274, 195263, 120298, 225499, 108524, 126441, 172066,
    208385, 212922, 108013, 124071, 200528, 166465, 216691, 76013, 111621, 6566, 156157, 246861,
    257234, 205176, 250677, 111747, 88959, 57740]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [189583, 236593, 214016, 257638, 87143, 57795, 254594, 57820, 77821, 215514, 140091, 135670,
    218145, 239116, 262929, 186909, 245711, 176168, 49723, 251581, 215593, 249822, 133450, 231600,
    196646, 215651, 220530, 111839, 114100, 173881, 231164, 234317, 166795, 208551, 58251, 16350,
    112086, 209271, 258040, 233147, 224291, 16455, 239145, 145191, 147307, 161985, 182172, 192053,
    259465, 149076, 184049, 129222, 124484, 233904, 189524, 156323, 76675, 95671, 22067, 50019,
    259108, 196768, 263368, 89523, 91485, 239152, 70243, 27919, 172685, 89640, 258479, 31168,
    239178]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [72352, 16821, 95801, 27928, 70303, 167106, 116, 95826, 102049, 44238, 63832, 126875, 22406,
    42326, 50415, 28393, 59228, 78272, 44263, 24032, 17141, 31912, 59280, 17563, 25592, 30925,
    50656, 42185, 44363, 99324, 227385, 690, 124882, 59552, 189715, 7351, 17391, 179939, 8169,
    59240, 28075, 41218, 79608, 22922, 70949, 528, 26385, 195331, 211152, 60246, 175028, 8087,
    31221, 1120, 7652, 108793, 776, 198273, 50958, 994, 24538, 51379, 207017, 24200, 69147,
    137806, 163649, 329, 25184, 41130, 118268, 7471, 7803, 69018, 923, 86473, 983, 189734, 7270,
    149238, 59731, 1014, 96003, 102115, 170107, 229266, 70979, 194707, 65148, 32005, 8324, 26019,
    173044, 86438, 95959, 193590, 22944, 200848, 59874, 66074, 65029, 129418, 173715, 60447,
    31703, 105932, 25668, 248385, 9246, 76960, 45543, 51613, 184816, 26816, 141987, 102996, 95998,
    86174, 217100, 99353, 194060, 2055, 9715, 19700, 142272, 193686, 19772, 19204, 32038, 85704,
    219189, 96443, 32472, 179877, 192531, 136864, 89910, 87890, 66534, 109030, 70424, 137925,
    73655, 150588, 122083, 54530, 180916, 88217, 28270, 19540, 192643, 122208, 39275, 102641,
    50971, 38588, 45189, 115172, 18301, 198074, 91950, 28760, 8789, 1669, 176785, 35291, 26475,
    2927, 140361, 92047, 92048, 129533, 24618, 120962, 2304, 45978, 169475, 86259, 80891, 246334,
    225620, 118478, 174506, 46114, 86644, 101107, 20067, 65254, 52669, 114506, 47443, 190178,
    54414, 86703, 88083, 35442, 107787, 11152, 52769, 134576, 142307, 32582, 41295, 10201, 69613,
    35550, 152148, 217107, 34868, 53977, 85013, 28148, 159142, 164998, 35882, 54067, 97688, 41546,
    115765, 53202, 195077, 194800, 35894, 79519, 138249, 53371, 67082, 10701, 71682, 38701, 86096,
    10782, 232872, 102963, 74178, 195448, 79851, 26362, 194182, 75111, 36831, 215211, 69919,
    253438, 231796, 93770, 186171, 178764, 21177, 159541, 234218, 255089, 14167, 139327, 208032,
    262564, 131736, 216832, 241264, 104173, 30502, 27469, 80287, 221247, 120258, 233940, 229098,
    117100, 14802, 208232, 227796, 255163, 217970, 57062, 63175, 234577, 193994, 57254, 216192,
    99175, 29086, 225549, 15428, 197465, 70166, 120316, 117480, 198473, 238608, 212124, 254195,
    133112, 160177, 83672, 95212, 76163, 214015, 175092, 148832, 205668, 156202, 133285, 57856,
    105237, 176152, 30689, 231149, 144933, 215564, 241501, 230974, 182029, 49784, 250348, 214105,
    83975, 200771, 205399, 192032, 205412, 58537, 231673, 264784, 38306, 105733, 58840, 221061,
    87312, 85812, 50148, 264437, 223525, 162227, 222118]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 33943, 59135, 63768, 44190, 50283, 22395, 63805, 97826, 17039, 68372, 17060, 59482, 33971,
    50354, 167189, 140284, 22564, 50429, 25172, 120860, 63899, 227, 44982, 120586, 200625, 31214,
    16914, 17005, 107655, 81429, 188287, 146652, 29581, 365, 43432, 24324, 98157, 45056, 33694,
    60290, 25716, 192245, 30955, 126836, 170212, 42457, 156753, 77437, 68686, 45601, 107673, 1324,
    17749, 170113, 138009, 71168, 26540, 24634, 192383, 185024, 69575, 202034, 115634, 122043,
    53223, 99510, 73732, 65612, 233393, 215334, 240628, 15122, 262711, 191427, 117406, 205151]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [59135, 6823, 50283, 120482, 77917, 22564, 39821, 17060, 17074, 50354, 40853, 17039, 22318,
    68372, 7716, 198732, 33971, 22578, 25172, 120522, 140284, 63899, 112845, 167189, 189634,
    169980, 17005, 22745, 59353, 127420, 120860, 69059, 65174, 50919, 59536, 31214, 107655, 18904,
    41346, 79468, 44683, 126836, 170212, 127607, 188287, 17251, 41114, 60290, 25716, 192245,
    183281, 26662, 241, 365, 25893, 91835, 45056, 18006, 137751, 248481, 60146, 23288, 138009,
    71168, 115221, 228187, 45927, 190067, 87767, 149891, 145660, 190164, 81805, 185024, 33829,
    115634, 122043, 10431, 24766, 134803, 99510, 195972, 139567, 75517, 15122, 262711, 100697,
    67702]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 44142, 6823, 22789, 120482, 22318, 39821, 59353, 17039, 212463, 33971, 25091, 29370,
    107655, 7716, 120522, 112845, 169980, 44446, 167189, 140284, 203945, 188287, 17005, 29581,
    350, 69059, 41346, 79468, 170212, 29140, 41114, 50919, 32016, 29174, 183030, 18904, 100153,
    63956, 68061, 198747, 127607, 183281, 66591, 122043, 64561, 99510, 17722, 68088, 81429, 72912,
    30960, 192245, 137751, 17921, 134456, 23288, 113205, 8870, 26540, 228187, 52480, 96279, 45509,
    187442, 164631, 149444, 11982, 53223, 99712, 62042, 217048, 108085, 69385, 212807, 195968,
    21091, 217248, 122891, 215334, 240628, 15122, 104659, 94760, 117406, 144868, 200057, 50228]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16, 59135, 44142, 22395, 120482, 97826, 17039, 22318, 68372, 50354, 170029, 63899, 112845,
    25172, 29581, 140284, 68061, 50429, 44982, 25716, 79468, 63956, 120655, 16914, 107673, 65174,
    34096, 200625, 126836, 43432, 72441, 91835, 30960, 33694, 7851, 17749, 192245, 129540, 185024,
    122043, 217048, 45601, 183030, 68088, 112368, 98157, 65334, 25204, 23288, 184495, 42457,
    24581, 26540, 45509, 190067, 149891, 189987, 33829, 11175, 202034, 183327, 115425, 106087,
    115634, 11982, 53223, 53251, 64561, 73732, 185277, 219668, 119279, 215334, 240628, 215823,
    262711, 113577, 117406, 224996, 94983, 91204, 16606, 84082]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 72352, 16821, 95801, 77901, 50283, 33971, 25045, 63832, 102049, 39821, 116, 42326, 120532,
    29370, 42006, 212463, 50411, 38525, 17005, 59353, 78272, 188287, 44446, 120522, 44363, 17039,
    25596, 25091, 167189, 195331, 170113, 43534, 112845, 50919, 124882, 203945, 28075, 137751,
    17921, 31221, 31912, 59280, 189715, 776, 184730, 169980, 8087, 41218, 119193, 22922, 22964,
    162938, 73090, 17936, 60162, 68061, 41114, 79608, 18904, 68088, 96001, 17983, 193586, 41346,
    8324, 149238, 17769, 129418, 923, 17624, 69059, 108793, 70949, 79468, 107198, 70979, 194707,
    32005, 69147, 170212, 45486, 45509, 50971, 7646, 69018, 91862, 86473, 38726, 7652, 86174,
    102115, 162318, 146833, 68352, 130173, 25668, 142135, 198747, 109555, 127607, 173044, 137644,
    122043, 54530, 39275, 102643, 95979, 38623, 18236, 7471, 81429, 1120, 983, 18006, 8318, 77178,
    134456, 1948, 34637, 138009, 8789, 51554, 92048, 129533, 105932, 228187, 142272, 34774, 24648,
    8603, 219189, 179519, 217356, 184816, 73426, 52716, 69566, 41295, 53925, 217115, 217388,
    26264, 53012, 66591, 185214, 137925, 122083, 99510, 62042, 78376, 115671, 4143, 91835, 18301,
    140338, 197976, 1669, 9739, 72489, 115221, 113312, 19700, 8870, 46591, 127850, 96279, 78784,
    129463, 155138, 145660, 35032, 183281, 26662, 241793, 61147, 86689, 88083, 193710, 187944,
    159599, 35442, 107787, 11152, 130034, 130277, 175884, 33829, 47584, 53820, 53881, 109366,
    193272, 69613, 66534, 164631, 98219, 85013, 10305, 118740, 109030, 28148, 61896, 61968,
    150588, 195077, 134803, 194800, 228192, 54230, 54240, 10701, 108190, 213069, 128646, 2599,
    122208, 232872, 62082, 81295, 157841, 143393, 36778, 202412, 36831, 110636, 219668, 231796,
    195972, 48139, 177453, 21177, 242494, 56316, 234218, 94020, 199369, 139327, 262564, 216832,
    79418, 30502, 216867, 15122, 224947, 144476, 108641, 29086, 75839, 225549, 248941, 15428,
    189438, 37814, 197465, 120316, 132911, 198473, 133285, 144868, 221257, 133325, 176152, 231149,
    241501, 182029, 21736, 159069, 215665, 230297, 140128, 207189, 231673, 200057, 135793, 38306,
    133872, 58840, 221061, 65763, 68606, 253696, 124731, 264437, 112305]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [30836, 6801, 27928, 6823, 22564, 126792, 77917, 17141, 44238, 107655, 17323, 99324, 68439,
    6979, 22745, 17074, 45242, 126875, 6939, 95959, 248385, 24032, 25184, 127420, 45056, 227389,
    65148, 81160, 24200, 31703, 19686, 19204, 122320, 50354, 241, 467, 59240, 7803, 22944, 137806,
    19772, 125136, 96443, 11062, 10201, 24766, 10782, 262711, 100697, 191807, 144933, 264784]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [30836, 30855, 6801, 6823, 24993, 118208, 28507, 126792, 17141, 77917, 25490, 91503, 6939,
    107655, 17074, 68439, 26385, 22745, 50469, 99324, 225585, 7096, 95959, 158550, 22654, 127420,
    17048, 29174, 97913, 65148, 41152, 134077, 19686, 19204, 154653, 11982, 31903, 241, 24032,
    59240, 45008, 100153, 7928, 24179, 201956, 19772, 125136, 201306, 11062, 10201, 109388, 94581,
    15313, 202632, 31127, 159337, 191807, 144933, 24957]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [30836, 30855, 6801, 118208, 126792, 63956, 91503, 6939, 167160, 29140, 17074, 126875, 29213,
    68439, 41055, 22745, 34452, 225585, 7096, 127420, 41152, 183053, 158550, 22654, 31903, 183030,
    100153, 150465, 7928, 24179, 134077, 19686, 180934, 11982, 241, 59240, 29174, 18888, 1031,
    45008, 44749, 201956, 19204, 77232, 201306, 2438, 53851, 92900, 35085, 122004, 201786, 185397,
    217048, 104659, 183472, 181754, 202632, 31127, 63352, 33181, 50074]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [30836, 6801, 27928, 6823, 44142, 126792, 91503, 63956, 126875, 29140, 17074, 59319, 99324,
    68439, 32016, 26385, 34452, 24200, 183053, 22654, 241, 24032, 29581, 41055, 29174, 95959,
    183030, 127349, 65148, 134077, 137806, 19686, 11982, 59240, 100153, 31703, 26540, 19772,
    11062, 2438, 92900, 35085, 122320, 35882, 73655, 10782, 217048, 227796, 104659, 183472,
    181754, 193994, 159337, 264784, 50074]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [30836, 16, 72356, 118208, 16821, 77901, 95801, 44142, 39821, 31903, 126875, 17005, 29370,
    59394, 212463, 91503, 41055, 59353, 22654, 120522, 44446, 25596, 25091, 44609, 195331, 33583,
    34452, 59240, 44732, 68061, 28393, 41218, 100153, 63956, 29140, 29581, 183030, 150465, 59552,
    168943, 172792, 31221, 41114, 189715, 17769, 69059, 32016, 32005, 8324, 149238, 44749, 69147,
    18193, 22929, 70979, 134077, 151989, 29174, 51486, 119193, 17722, 60217, 96003, 1031, 17983,
    1120, 91862, 983, 38726, 7652, 41017, 86174, 183053, 164563, 142135, 195358, 122304, 173755,
    23061, 141380, 129540, 18888, 183219, 68088, 33751, 45033, 72912, 50876, 41346, 60077, 46532,
    26540, 142357, 228187, 134306, 198747, 77232, 34774, 129463, 85704, 76964, 53925, 11982,
    122043, 137925, 214761, 35585, 53223, 122208, 82599, 68809, 30960, 160021, 113312, 8529, 8870,
    65425, 96279, 96427, 155138, 127607, 73426, 97641, 35442, 107787, 130034, 175884, 79012,
    92407, 53820, 66967, 3819, 193272, 92900, 115425, 217388, 53012, 85013, 10305, 43995, 10345,
    185183, 28148, 54011, 122320, 106001, 90106, 129709, 96907, 18724, 150588, 134803, 157381,
    64561, 125833, 41574, 42063, 76984, 2599, 38701, 81106, 62082, 217048, 39282, 80072, 115671,
    65612, 108085, 77985, 20493, 141324, 236157, 75701, 173833, 176354, 15122, 104659, 259869,
    217271, 100932, 94760, 181754, 224358, 153768, 231532, 193994, 107646, 211999, 104902, 63352,
    182813, 224996, 124120, 111656, 136044, 120316, 133285, 135654, 57856, 144868, 182847, 231149,
    230975, 21736, 186977, 259872, 230297, 105458, 38063, 248213, 176177, 90564, 128531, 135793,
    38306, 223498, 221063, 50172, 223525, 95754, 162225]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [116, 63832, 25045, 42326, 167189, 68439, 42006, 44363, 170113, 73090, 38525, 193586, 99324,
    127349, 203945, 218945, 24200, 64057, 28075, 18904, 102115, 194707, 25668, 219189, 54530,
    22922, 95998, 18236, 45008, 81429, 69018, 65148, 91417, 31703, 19700, 46591, 24648, 41268,
    173044, 86438, 88083, 190091, 129690, 33829, 136663, 66534, 217115, 149444, 66591, 61896,
    71599, 35883, 85096, 155860, 194800, 192643, 128646, 46335, 79851, 82154, 224947, 31150,
    97407, 140128, 242707, 167080]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [39776, 6801, 30855, 25045, 33971, 42326, 126792, 6939, 225585, 167160, 29213, 68439, 167189,
    42006, 73090, 38525, 203945, 218945, 201956, 173044, 28075, 81429, 7646, 91835, 194707, 41152,
    8336, 182375, 180934, 219189, 137644, 54530, 241, 7096, 59271, 38623, 45008, 882, 18365,
    69018, 917, 86473, 7603, 19700, 46591, 19204, 158550, 160411, 79007, 129690, 33829, 3284,
    53851, 66534, 217115, 35085, 122004, 125751, 85096, 185200, 185397, 39314, 151438, 224947,
    202632, 31127, 248941, 196378, 140103, 140128]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [39776, 22212, 27928, 25045, 126792, 225585, 167160, 192217, 59364, 68439, 31430, 29213, 40254,
    38525, 28034, 34150, 203947, 218945, 8336, 41986, 170026, 95873, 28075, 95998, 59992, 81429,
    91854, 98007, 219189, 170534, 64057, 59271, 1159, 173970, 45008, 882, 34543, 51105, 917,
    112342, 18925, 91417, 19700, 25656, 19204, 97583, 46656, 184753, 158550, 160411, 79007,
    129690, 33829, 53851, 30097, 43722, 35085, 66591, 122004, 74056, 10480, 152095, 46335, 224947,
    146145, 31127, 248941, 227000, 217005, 43319, 239569, 189128, 97407, 239705]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [39776, 27928, 63832, 33626, 44342, 225585, 31430, 167189, 40254, 141768, 99324, 220833, 38525,
    18026, 34543, 218945, 73090, 8336, 64057, 7096, 95873, 59992, 882, 51105, 118425, 72731,
    247467, 125286, 219189, 172830, 85096, 54530, 59271, 95998, 45189, 917, 86473, 112342, 91854,
    137820, 229266, 91417, 23239, 29434, 19700, 120962, 25656, 98007, 183244, 170534, 66534,
    43722, 30137, 35081, 26850, 35883, 74056, 10480, 152095, 211302, 10701, 46335, 108071, 82154,
    90737, 146145, 31127, 227000, 239569, 252215]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 72356, 27928, 95801, 167106, 44142, 63832, 33626, 50415, 310, 22318, 120522, 126875, 59228,
    28393, 17039, 282, 29581, 59240, 25091, 63956, 17005, 84365, 44446, 100153, 34151, 68061, 350,
    24555, 124882, 183030, 69018, 7652, 34096, 141768, 99324, 34452, 169980, 31221, 29174, 70949,
    17391, 175028, 8087, 137806, 28075, 34028, 32005, 207017, 24200, 60217, 164029, 137820, 79468,
    170107, 32016, 18026, 41130, 17722, 118268, 7471, 30960, 7270, 68088, 193590, 1120, 115172,
    65965, 60077, 24161, 776, 70979, 33694, 7851, 118435, 194060, 2076, 98200, 2098, 183053,
    105932, 248385, 96279, 141380, 129540, 43709, 141987, 11982, 122043, 107361, 53223, 54530,
    180916, 64561, 67059, 95998, 45189, 65334, 77178, 2055, 2927, 120962, 45829, 8870, 26540,
    228187, 129443, 173755, 76960, 184816, 73426, 183281, 136864, 26718, 190091, 130034, 172958,
    216901, 115425, 53977, 118740, 35883, 85096, 248999, 142245, 88217, 47198, 192643, 46335,
    62082, 24808, 35723, 102996, 212807, 82154, 90737, 38588, 168816, 229266, 198074, 184495,
    1669, 61457, 130173, 38795, 46532, 45840, 180947, 185096, 45978, 9246, 98256, 122304, 96443,
    92365, 246334, 45592, 3044, 96544, 102788, 88083, 175210, 119560, 11152, 211189, 11175,
    105904, 204072, 92407, 96695, 53820, 92450, 162365, 92900, 26840, 61896, 164998, 71599,
    159097, 216305, 62014, 3531, 20375, 155860, 126924, 18724, 35585, 217189, 32718, 138249,
    10701, 19540, 108190, 142264, 86096, 10782, 53450, 217048, 102963, 93444, 115671, 140390,
    126935, 93770, 48139, 178764, 21091, 211476, 242494, 122891, 37048, 217152, 14147, 79363,
    139327, 208032, 116963, 131736, 237925, 240628, 194419, 177597, 236157, 101434, 174876,
    230565, 15122, 227796, 104659, 217271, 94760, 181754, 24914, 113577, 234577, 193994, 57254,
    264565, 107646, 215449, 199707, 224996, 111656, 136044, 70166, 217004, 212116, 95057, 239261,
    144868, 176152, 233012, 91220, 231149, 15923, 230974, 182021, 196638, 238175, 228752, 200771,
    179000, 176177, 205399, 200610, 38306, 221063, 65761, 50140, 50148, 39754, 22167, 223527,
    242707, 50228, 220340]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [77901, 25012, 141097, 16821, 102049, 120482, 116, 25172, 68977, 44238, 42326, 170029, 78272,
    50429, 22406, 24032, 97826, 59375, 68372, 31912, 17374, 59280, 107673, 22922, 17563, 25592,
    18888, 59552, 200625, 16914, 7385, 24140, 29434, 163649, 169956, 50958, 22944, 198273, 95922,
    65148, 211152, 45509, 43432, 95957, 72441, 112368, 108793, 26385, 8324, 149238, 99353, 42457,
    19700, 65425, 129607, 85704, 173044, 185024, 87890, 109030, 137925, 150588, 102641, 44363,
    28570, 79608, 189715, 1014, 45135, 983, 24538, 91854, 25704, 41017, 86174, 17749, 59731,
    45893, 42621, 89910, 107787, 92694, 82323, 142307, 152148, 217107, 145692, 159142, 238980,
    54107, 194800, 60689, 67082, 122208, 232872, 74178, 186090, 139296, 215334, 216832, 237887,
    233650, 260315, 197465, 100117, 105237, 91204, 16606, 264784, 105733, 58840, 149163]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [141097, 16821, 102049, 39821, 116, 42326, 31903, 59353, 212463, 22406, 78272, 29370, 188287,
    91503, 24032, 7716, 59280, 22929, 7351, 112845, 26385, 195331, 41114, 690, 50919, 59552,
    42185, 18888, 50958, 22922, 69059, 200625, 65148, 211160, 69147, 163649, 64057, 31912, 79608,
    18904, 38726, 17563, 134456, 142135, 151989, 95959, 22944, 24538, 108793, 137751, 17921,
    146805, 8324, 149238, 134077, 99353, 51526, 140361, 25668, 85704, 51613, 217388, 66591,
    122320, 137925, 29140, 44363, 41218, 119191, 189715, 96003, 72912, 86473, 17624, 983, 41017,
    86174, 18301, 73003, 8789, 31703, 19700, 8529, 142272, 65425, 219189, 173044, 32472, 107787,
    175884, 187442, 41295, 19376, 43722, 217115, 164631, 109030, 28148, 159142, 129709, 150588,
    194800, 213069, 41572, 71682, 38701, 74178, 65612, 108085, 69385, 36831, 186090, 108352,
    29323, 215334, 216832, 123576, 183472, 217970, 182813, 260315, 197465, 120316, 132911, 248213,
    259091, 264784, 135793, 58840, 253696, 95754, 222118, 167080]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [30836, 77901, 39821, 65814, 31903, 91503, 31430, 195330, 29370, 97826, 25596, 44342, 59353,
    212463, 41114, 59552, 168943, 68372, 95873, 22929, 141262, 149238, 69147, 22654, 7096, 43450,
    91659, 69059, 18925, 41017, 50760, 8324, 29434, 64057, 41055, 18888, 51486, 882, 112342,
    18050, 77128, 86174, 134077, 173027, 164563, 151989, 183244, 137925, 18193, 119191, 22922,
    59992, 72912, 118425, 91854, 120818, 73003, 247467, 115221, 8529, 2294, 65425, 45893, 134306,
    86259, 40648, 35023, 97641, 35471, 3819, 19380, 43722, 53012, 145682, 30137, 28148, 122320,
    26850, 61968, 194800, 108062, 74117, 108071, 122208, 81106, 82599, 112454, 80072, 65612,
    108085, 146145, 218017, 193023, 218168, 239569, 15953, 199985, 248213, 238879, 135793, 205544,
    90621]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [77901, 25012, 141097, 68977, 39821, 116, 31903, 78272, 86139, 97826, 59375, 31438, 24032,
    91503, 43927, 212463, 68372, 64057, 25592, 17374, 234068, 60237, 16914, 44342, 18888, 18050,
    59552, 95922, 95873, 18193, 41017, 100383, 200625, 65894, 44657, 29140, 28034, 134427, 50958,
    22944, 91659, 18925, 7604, 34311, 24140, 149238, 154614, 29434, 129607, 72441, 112368, 170067,
    114285, 24538, 81482, 25704, 108793, 247467, 23039, 51526, 173027, 151989, 89858, 87890,
    30137, 137925, 108071, 112454, 119191, 51097, 72912, 45135, 91854, 137665, 59731, 198790,
    99353, 190036, 127551, 169553, 46503, 8529, 179491, 45893, 134306, 40648, 30005, 183244,
    32053, 30061, 35471, 154736, 82323, 32566, 19380, 43722, 145692, 190312, 238980, 61968,
    179561, 54107, 244594, 60689, 93029, 74117, 122208, 108085, 182601, 55998, 116780, 56408,
    191151, 223063, 212835, 215334, 123576, 183472, 217970, 57164, 98620, 33898, 218017, 212101,
    124165, 199985, 248213, 172706]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [31744, 27928, 77901, 72356, 39821, 63832, 64950, 141097, 70618, 91503, 6894, 126875, 29349,
    137398, 50415, 22472, 31903, 33626, 30925, 44263, 44446, 31430, 29370, 44214, 28393, 17005,
    22419, 63948, 28551, 50432, 17152, 64057, 7096, 120522, 50493, 59514, 137665, 163666, 24555,
    100383, 589, 59611, 50640, 187746, 50760, 17391, 127429, 72699, 72731, 101967, 72912, 168943,
    25596, 983, 119191, 18026, 24269, 95873, 175855, 101975, 167316, 7471, 100153, 882, 42401,
    917, 44657, 149238, 81055, 73090, 146652, 28034, 183030, 91659, 98160, 137827, 137820, 70979,
    43534, 60246, 149982, 247467, 51486, 17722, 78631, 41017, 169467, 95998, 91854, 18050, 129258,
    195330, 38893, 60146, 30960, 32005, 23155, 18925, 33740, 10876, 176800, 121330, 87717, 80904,
    89858, 170409, 60196, 38565, 160362, 24581, 157288, 2858, 125286, 3015, 96279, 26562, 137866,
    122304, 138109, 66387, 121384, 84694, 40648, 99258, 32156, 172830, 79952, 183244, 32053,
    92365, 112471, 32203, 52461, 1669, 129872, 72489, 183053, 9186, 134306, 173755, 60516, 151989,
    141380, 155138, 18629, 200179, 92339, 34639, 32101, 115221, 120962, 8529, 26540, 228187,
    102386, 108107, 61518, 105855, 76964, 25811, 101102, 114404, 86671, 198886, 81834, 32286,
    197613, 127492, 128801, 109009, 19380, 43722, 85031, 155860, 137925, 53223, 175973, 127713,
    176257, 91320, 67059, 74117, 46335, 108071, 54314, 211318, 24378, 25656, 170236, 1744, 174643,
    26073, 118478, 92604, 115530, 82266, 107061, 184287, 100423, 47503, 35425, 179751, 170526,
    93268, 184309, 32592, 10194, 211205, 96834, 26816, 82400, 115425, 145682, 30137, 32638,
    195173, 3956, 26850, 173164, 183375, 175903, 91012, 61968, 179268, 248999, 96907, 126924,
    54526, 18724, 35585, 195073, 64561, 164667, 32718, 134817, 82531, 93029, 28270, 211302, 41574,
    81106, 82599, 112454, 115671, 88307, 115519, 134704, 66418, 30025, 96510, 101107, 211258,
    46834, 207408, 53697, 89963, 78111, 115707, 102788, 30061, 101184, 150380, 211267, 101215,
    114533, 35471, 69222, 70909, 26755, 20233, 11930, 146987, 2434, 99601, 53925, 3470, 61916,
    85057, 121546, 91461, 20375, 92953, 108062, 93383, 176302, 53313, 138275, 176679, 216348,
    35723, 108085, 47700, 221627, 119595, 211369, 20952, 171381, 229182, 131146, 47858, 216369,
    5125, 47940, 240494, 139219, 157881, 116671, 257265, 255053, 247876, 55998, 265707, 215831,
    5278, 56028, 93774, 108352, 171493, 175384, 211423, 239397, 42919, 56187, 93844, 32870,
    183401, 204530, 227249, 245905, 14122, 197140, 224635, 37048, 223004, 21354, 216469, 250587,
    211552, 211568, 252642, 176574, 79363, 241707, 139337, 116905, 216512, 37203, 116930, 75308,
    260123, 116973, 123263, 203271, 117003, 81002, 119524, 211663, 123576, 212647, 131820, 48672,
    211702, 202551, 161446, 94298, 232796, 243344, 180189, 153471, 236157, 219849, 104613, 123665,
    214330, 174876, 183462, 15122, 104659, 104681, 210478, 191415, 148755, 57012, 186512, 210056,
    153768, 113577, 94798, 6398, 211930, 98620, 193994, 146145, 209053, 211941, 169255, 211999,
    123975, 72249, 124014, 154948, 107571, 212009, 132828, 76005, 111656, 212101, 124165, 139961,
    207284, 135613, 146744, 188180, 85393, 77791, 245000, 172248, 166562, 133263, 133285, 239261,
    77821, 182861, 233012, 239569, 15953, 105325, 246124, 214121, 37856, 21736, 198164, 111835,
    233792, 173881, 124264, 95400, 124314, 67820, 16189, 37954, 253641, 90552, 166795, 248372,
    58251, 112069, 67866, 58388, 235711]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [248213, 38107, 89306, 249362, 183530, 40193, 238427, 38251, 176393, 214236, 30768, 231691,
    262216, 202918, 240237, 238297, 140192, 147318, 50019, 237563, 27911, 76787, 95754, 76818]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 167106, 95801, 24000, 100714, 44142, 33557, 196866, 68372, 350, 149855, 25063, 86139,
    29581, 29140, 124836, 17176, 212463, 167743, 59240, 22444, 25091, 59228, 79468, 115114, 44342,
    17011, 1105, 16914, 7253, 17374, 7270, 113299, 119813, 124882, 44488, 118675, 170107, 60077,
    99324, 63956, 151112, 64159, 8400, 68061, 18193, 1782, 34324, 8041, 169980, 41114, 41130,
    73108, 117571, 34452, 60217, 7170, 84365, 23000, 189768, 29434, 1586, 60749, 29174, 43450,
    100172, 174484, 38588, 17730, 45135, 27971, 124973, 97974, 45659, 169553, 53497, 26381,
    118268, 173980, 59992, 60059, 65843, 45189, 87414, 1332, 120875, 22752, 18072, 8028, 73003,
    45893, 138095, 121393, 42276, 35883, 197595, 80717, 164029, 1120, 96411, 118425, 170067, 7851,
    73155, 2055, 2076, 173027, 193479, 183536, 35023, 80061, 203490, 212515, 216901, 92407, 68151,
    11982, 122350, 179561, 127694, 90121, 61190, 10553, 100816, 26940, 42106, 53450, 82154,
    115172, 59656, 7671, 84468, 77196, 127551, 61448, 212469, 187832, 142097, 100773, 68617,
    183674, 46503, 38795, 2294, 71206, 185096, 101724, 38680, 151525, 30005, 129540, 197821,
    97641, 26718, 73867, 190089, 69557, 102444, 97660, 99580, 53820, 9483, 47123, 115557, 68163,
    193272, 130330, 213287, 52944, 176744, 66496, 96849, 92900, 26840, 200211, 240254, 142245,
    53294, 217189, 26918, 203202, 74103, 138249, 19540, 142264, 10782, 173222, 42536, 217048,
    129787, 178725, 179575, 255981, 178764, 211476, 21206, 204603, 14147, 228464, 254361, 263771,
    223063, 75342, 212604, 153357, 123413, 5654, 194419, 128284, 199541, 195136, 63168, 181754,
    238831, 104902, 114187, 75951, 144664, 218017, 136044, 162663, 15923, 176177, 147307, 239612,
    202903, 158874, 221063, 65761, 84136, 50140]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [40415, 22267, 149, 310, 80674, 76873, 43927, 187740, 68977, 65827, 31221, 38559, 140283, 220,
    282, 97826, 189137, 25127, 38522, 200625, 60237, 34311, 95922, 66265, 18314, 22929, 238656,
    59375, 188649, 114285, 141768, 24140, 137744, 59731, 129607, 112342, 7652, 25704, 1386,
    105875, 124934, 154614, 99376, 203696, 213213, 99353, 194062, 179796, 97986, 1686, 248385,
    167936, 85096, 54530, 32696, 138294, 134427, 51097, 40994, 45100, 81482, 72907, 7604, 151019,
    167292, 206436, 92141, 155365, 46435, 121882, 217364, 45829, 179491, 108038, 26547, 87890,
    86729, 43665, 43709, 71599, 238980, 24738, 60689, 190156, 192643, 190243, 246347, 75150,
    48038, 256852, 242274, 211393, 14103, 143812, 43077, 217152, 56408, 212835, 69982, 230565,
    171933, 57164, 153777, 194991, 33898, 212922, 16350, 199985, 238879, 38306]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [30836, 39776, 118208, 220, 76873, 310, 187740, 22654, 16964, 65827, 8324, 34543, 18314, 188649,
    134077, 8336, 1686, 8870, 78725, 59271, 22929, 7980, 112342, 1386, 141768, 220833, 98007,
    167936, 86259, 219189, 54530, 138294, 170026, 59458, 44902, 45100, 7652, 218945, 167292,
    189856, 219164, 164563, 26547, 43709, 53012, 122320, 4013, 203741, 52378, 113067, 190156,
    80072, 107646, 144609, 124071, 254594, 231149, 16350, 199985, 201504, 38306, 95671, 223525]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [167724, 79442, 6834, 39776, 118208, 63735, 187730, 68977, 65827, 22654, 16964, 184163, 25127,
    167830, 170026, 44364, 38559, 22929, 8336, 44319, 203422, 97996, 157461, 38522, 65942, 112342,
    107198, 167239, 99376, 73782, 179491, 86259, 8612, 85729, 113457, 53251, 89951, 59458, 134427,
    22836, 91807, 44836, 72899, 60854, 98007, 127833, 108038, 26547, 195358, 219189, 158550,
    160411, 136917, 52989, 122320, 4013, 115744, 113067, 48036, 116674, 256852, 93725, 207833,
    99864, 14103, 235652, 183650, 223263, 263403, 226236, 22017, 126652, 39724, 38306]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [167724, 6834, 39790, 22267, 63735, 68977, 43927, 38559, 22654, 44364, 44319, 140283, 95922,
    170026, 200625, 167308, 17293, 25127, 167828, 44404, 66265, 1386, 97996, 114285, 203422,
    107198, 24140, 38522, 59458, 51097, 125107, 112342, 179846, 141768, 105875, 124934, 170213,
    179796, 179491, 253380, 113457, 157461, 53251, 12025, 35634, 89951, 32696, 22836, 7652, 81482,
    44836, 25704, 229266, 154614, 51986, 194062, 9154, 28136, 45829, 1740, 108038, 8612, 8975,
    136762, 86729, 183797, 136917, 11445, 85729, 30144, 115744, 24738, 48036, 175779, 158792,
    14103, 158107, 143812, 235652, 171933, 153777, 230267, 263403, 226236, 199985, 179000, 22017,
    126652, 39724, 150444, 264791]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30836, 16, 39776, 100714, 118208, 17298, 196866, 22654, 44342, 7087, 65827, 59353, 25063,
    44142, 225585, 187730, 78725, 115114, 41055, 212463, 167743, 40254, 29581, 29140, 124842,
    91417, 69147, 68061, 23239, 34543, 64159, 34452, 149855, 59240, 151112, 65843, 34563, 50705,
    203422, 44749, 8336, 25091, 59458, 91694, 34150, 63956, 218945, 167292, 8324, 17011, 170026,
    18193, 59992, 70327, 27971, 87672, 44609, 124973, 97974, 1782, 28612, 1332, 7671, 18072,
    220833, 134077, 138095, 46592, 101724, 219189, 160411, 121393, 59271, 18888, 1159, 60217,
    7170, 33751, 45033, 51105, 112342, 120875, 96229, 60077, 17769, 53497, 8870, 98007, 218377,
    34774, 85704, 8956, 30097, 170534, 39139, 35883, 210805, 46314, 60749, 43450, 173970, 22929,
    45100, 87414, 96409, 38726, 73108, 32430, 142097, 147635, 46532, 219164, 164563, 65425,
    176479, 26547, 185096, 108623, 150045, 195358, 125630, 183536, 35023, 151525, 102710, 79007,
    97641, 202020, 10144, 47123, 147419, 68153, 136917, 115733, 193272, 213287, 43709, 92900,
    53012, 35081, 122320, 11982, 115744, 90121, 10480, 61190, 203741, 152095, 243726, 35634,
    35654, 93417, 65269, 53294, 26309, 113067, 125385, 93088, 162371, 101859, 29772, 75701,
    173833, 215798, 63168, 104752, 181754, 231532, 245686, 223263, 139665, 219936, 226919, 144609,
    186734, 144664, 126535, 136044, 227000, 262283, 196646, 186977, 263403, 63670, 22017, 126652,
    76633, 38306, 223525, 208724, 238514]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [22212, 65814, 220, 33557, 22444, 68372, 189715, 60059, 59552, 124882, 175263, 65015, 68809,
    18314, 7980, 188649, 45191, 18389, 86174, 31530, 29434, 1686, 68617, 183674, 180947, 77406,
    216901, 92407, 109392, 26264, 28148, 200211, 234487, 134803, 190156, 138294, 217048, 80072,
    82154, 90737, 107646, 124071, 254594, 231149, 114100, 232658]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [22212, 65814, 220, 63735, 126792, 97496, 22444, 189715, 60059, 59552, 167160, 41218, 175263,
    31221, 65015, 28075, 198353, 38525, 18314, 79714, 45008, 7980, 188649, 86174, 68617, 183674,
    61003, 142135, 19204, 79595, 46656, 170464, 149861, 142368, 33829, 122004, 200211, 222675,
    234487, 190156, 53411, 138294, 117416, 117447, 124071, 231149, 234299, 232658]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [22212, 63735, 146635, 97496, 126794, 214727, 16964, 70711, 17176, 17322, 68372, 7980, 155314,
    34396, 100184, 108038, 96475, 89951, 28075, 18314, 188649, 115172, 84451, 86174, 106620,
    68621, 61003, 142135, 19204, 79595, 198353, 149861, 158550, 142368, 96666, 159827, 222675,
    145706, 122153, 138294, 80072, 117416, 117447, 231149, 124243, 234299, 232658, 249357, 189514]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [167724, 22212, 63735, 146635, 44364, 16964, 214727, 17176, 17322, 350, 22444, 38559, 124882,
    138231, 89951, 66594, 115172, 84451, 18389, 22752, 106620, 183674, 73782, 108038, 19230,
    142368, 96666, 216901, 92407, 23512, 68163, 200211, 238831, 117416, 162663, 232658, 242211]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [167724, 59134, 79442, 16834, 39776, 63735, 118208, 100714, 44142, 146635, 44364, 22654, 17176,
    76862, 16964, 44342, 180707, 29581, 44319, 59228, 70711, 25091, 167743, 38559, 29460, 7060,
    17247, 17322, 78547, 29140, 41055, 214727, 7003, 102108, 106620, 120596, 158450, 86139,
    124882, 155314, 59458, 59598, 168927, 84451, 99324, 63956, 170026, 167830, 28612, 27971,
    168803, 124973, 187372, 8188, 34452, 40961, 164262, 87672, 18391, 60077, 168416, 167292,
    25637, 41114, 43450, 96001, 112342, 203422, 106397, 8028, 8336, 60749, 183219, 22836, 51105,
    29528, 34563, 91807, 38726, 120875, 97974, 169894, 160351, 86259, 189275, 101724, 160411,
    86750, 29174, 18193, 164184, 101945, 65942, 41150, 38588, 50556, 45135, 84468, 7851, 18073,
    51986, 2807, 212128, 121270, 46435, 97996, 121002, 19724, 142135, 19192, 219189, 179208,
    10002, 77350, 142368, 101225, 182326, 136917, 68163, 146848, 213285, 210805, 53251, 138231,
    89951, 18888, 180761, 173980, 45191, 96411, 115172, 72907, 167239, 158523, 77196, 127551,
    164512, 2847, 9154, 32430, 142099, 68621, 38795, 46532, 98007, 219164, 108038, 185096, 217316,
    195358, 19230, 38680, 35023, 8612, 81197, 174515, 19937, 29839, 230402, 77342, 79007, 35748,
    86715, 2417, 105966, 212515, 253380, 3770, 99580, 92450, 30084, 46264, 115733, 121992, 52944,
    92900, 122320, 248989, 85729, 4013, 159827, 122058, 115744, 90121, 115765, 10480, 203741,
    35634, 112426, 65269, 134630, 13630, 101772, 93528, 259754, 216386, 159275, 116674, 204504,
    207833, 99822, 56095, 153178, 148525, 219793, 215798, 260756, 104752, 181754, 183650, 223263,
    117416, 173451, 219936, 262283, 83860, 234299, 232658, 263403, 224291, 22017, 189514, 126652,
    124540]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 17298, 17011, 41986, 7087, 70946, 40254, 350, 7026, 44404, 118767, 91417, 170107, 7170,
    44574, 53497, 138095, 183550, 213144, 51595, 121393, 216901, 99631, 68151, 38522, 124836,
    86153, 25261, 59240, 60217, 22929, 34543, 87414, 22752, 99376, 127833, 26547, 108623, 9483,
    193272, 176744, 10553, 190210, 222946, 186171, 238831, 183504, 87272, 63670, 38306]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16, 22212, 17298, 70691, 59353, 72873, 41986, 40254, 7087, 28473, 217309, 79468, 187774, 96229,
    126794, 65827, 45080, 7671, 140288, 107047, 198868, 53497, 138095, 99631, 124842, 59240,
    22929, 33751, 70327, 87414, 8870, 26547, 108623, 78712, 149861, 129540, 11225, 96666, 68153,
    193272, 176744, 164820, 39139, 222675, 48351, 203813, 238654, 63670, 38306]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [16, 70691, 7087, 72873, 41986, 40254, 70946, 22483, 217309, 28473, 7026, 126794, 44404, 187774,
    31195, 45080, 1045, 170107, 151017, 198868, 53497, 8870, 164507, 213144, 125666, 99631, 76866,
    38522, 25261, 59240, 22929, 120789, 87414, 22752, 44574, 127833, 140433, 26547, 108623, 78712,
    149861, 158993, 81561, 184773, 73371, 136760, 11225, 96666, 3321, 69606, 26800, 164820,
    222675, 19518, 169712, 245686, 238831, 189009, 197684, 238654, 38306]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [50395, 24071, 126794, 25127, 7026, 41986, 40254, 28473, 70946, 25490, 79685, 44404, 118767,
    187774, 68977, 45080, 18235, 170107, 59953, 28886, 1045, 120789, 25555, 44836, 151017, 129828,
    53497, 8870, 127833, 164507, 183550, 213144, 125666, 190210, 76866, 38522, 124836, 25261,
    134427, 100172, 60217, 22752, 174288, 8555, 149861, 81561, 51595, 8975, 136760, 46149, 228026,
    66461, 9483, 69606, 26804, 82444, 185352, 19518, 14046, 144268, 186445, 132094, 144506,
    238831, 230267, 189009, 183504, 168332, 124518]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [167724, 167106, 95801, 39790, 6834, 118208, 24000, 63735, 16834, 100714, 16964, 180707, 38559,
    350, 76862, 44364, 68977, 86139, 59458, 38522, 50461, 124836, 17176, 44319, 29460, 59228,
    7060, 17247, 170026, 25127, 44404, 158450, 79468, 17374, 140283, 170107, 125015, 167828,
    118675, 99324, 107198, 97974, 16914, 59598, 179846, 23000, 118767, 44342, 18193, 124882,
    155314, 174248, 113585, 105875, 1045, 112342, 91807, 44836, 203422, 169894, 65942, 100172,
    80717, 173980, 22836, 59992, 65843, 45135, 27971, 29528, 38726, 84468, 31790, 229266, 1927,
    28136, 97996, 127833, 213144, 113457, 53251, 112426, 10553, 41055, 29174, 25555, 45189, 31359,
    22752, 195457, 60854, 212351, 26422, 51986, 127551, 73159, 2055, 8775, 9154, 174288, 151847,
    19724, 183550, 219189, 51595, 8612, 8975, 179208, 77350, 211280, 10144, 212515, 253380, 9483,
    136917, 248989, 85729, 157461, 115744, 12025, 89951, 10578, 203202, 113067, 134427, 96411,
    170067, 7851, 8028, 19006, 1569, 164512, 170298, 2237, 38795, 179491, 108038, 19230, 152161,
    101724, 158550, 136760, 86610, 29839, 194736, 230402, 81805, 70388, 47374, 77342, 11013,
    228026, 96619, 28220, 69557, 137436, 32582, 99580, 115557, 68163, 208862, 213285, 52944,
    52965, 35883, 142220, 127694, 182479, 23120, 203741, 134630, 11657, 42106, 101772, 259754,
    48036, 116674, 99864, 158792, 14103, 98835, 181580, 235652, 181593, 254363, 140814, 165984,
    75342, 155184, 178857, 247531, 118971, 171929, 104754, 181754, 238831, 126450, 225409, 264807,
    214073, 166614, 230267, 21829, 146294, 226236, 182140, 22017, 176213, 264791, 84050]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [16, 79442, 22267, 168895, 22654, 44142, 29581, 34452, 17011, 29140, 22352, 158479, 28691,
    95922, 78320, 17988, 22444, 114285, 1386, 23209, 51204, 167743, 120789, 125107, 24536, 81482,
    120875, 60077, 172876, 138095, 30144, 96003, 7652, 65149, 45865, 35023, 86729, 183797, 193272,
    92900, 26840, 11445, 11486, 35634, 113079, 177482, 262283, 58237, 202903]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16, 59134, 79442, 22267, 22654, 7026, 29581, 34452, 17011, 29140, 7003, 63956, 214727, 120596,
    44142, 164262, 125107, 51204, 8336, 25091, 22444, 167743, 7170, 87414, 53497, 138095, 86259,
    160411, 182326, 41114, 60749, 96001, 38588, 120875, 60077, 102108, 158523, 212128, 2847,
    73782, 160351, 35023, 193272, 122320, 159827, 10480, 199318, 207833, 183650, 252193, 223263,
    262283, 58237, 260346]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [59134, 79442, 22267, 22654, 7026, 168895, 79685, 76866, 34452, 7003, 214727, 28886, 50501,
    24071, 17988, 125107, 25490, 69087, 164262, 24153, 120875, 60027, 60077, 70946, 187368, 8336,
    44142, 25091, 167743, 25261, 8290, 51204, 187774, 46044, 160411, 182326, 29140, 180761, 96001,
    120789, 50556, 25706, 102108, 158523, 212128, 2872, 121270, 45865, 160351, 35023, 174515,
    19937, 101153, 10002, 122320, 82444, 159827, 115765, 184515, 199318, 14046, 177482, 148525,
    186445, 260756, 183650, 252193, 223263, 260346, 172554]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [169386, 59134, 79442, 22267, 168895, 7026, 79685, 158479, 214727, 50501, 24071, 78320, 17988,
    125107, 24536, 113163, 8350, 22444, 7652, 70946, 175030, 22352, 96001, 2677, 114285, 96222,
    1367, 25706, 25218, 189186, 95922, 160411, 120789, 118425, 51462, 51204, 158523, 121270,
    45865, 134282, 61011, 3032, 81058, 101153, 86703, 193272, 11445, 30144, 159827, 32799, 207844,
    14046, 177482, 252791, 252193, 49744, 218204, 58237, 187133]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [167724, 22267, 77901, 22254, 167106, 6834, 24000, 22488, 59179, 86139, 22444, 44214, 68977,
    25127, 31430, 65785, 38522, 28034, 50432, 80691, 80674, 22472, 350, 124836, 78320, 50614,
    141246, 118230, 167807, 96138, 79468, 7270, 100375, 140283, 17509, 34282, 118675, 59514,
    99324, 175797, 31790, 72731, 200625, 7604, 22893, 127394, 1782, 174484, 59656, 18925, 176592,
    29174, 28570, 979, 43497, 91717, 24536, 25706, 77128, 81454, 193573, 98160, 18389, 34324,
    17638, 189186, 60237, 34435, 44708, 95844, 167308, 125015, 175030, 134427, 51097, 24300,
    167316, 45189, 112368, 114285, 81482, 28691, 114915, 60146, 154614, 168803, 118425, 1386,
    140334, 174248, 24140, 95922, 33654, 247467, 96003, 50539, 42426, 18111, 28714, 229266,
    115172, 96054, 60322, 18261, 23209, 172792, 119191, 38893, 173998, 917, 213213, 19097, 174288,
    2919, 217364, 2988, 52088, 170226, 114477, 180774, 8465, 43592, 61349, 1450, 160006, 71121,
    195457, 71393, 29957, 198074, 26007, 200729, 61448, 151847, 92085, 173735, 173027, 46503,
    8529, 179491, 19724, 138070, 140432, 23336, 41406, 51828, 19230, 84694, 51578, 105855, 92573,
    92339, 30005, 134337, 9885, 101102, 86610, 201152, 86671, 129948, 81813, 147896, 179208,
    11087, 217450, 52232, 175210, 114533, 81868, 114560, 170526, 172958, 86729, 77392, 82402,
    113449, 34908, 120881, 168960, 187907, 169547, 86274, 213257, 41207, 250062, 1872, 127742,
    164339, 198545, 237595, 61384, 9085, 26422, 66719, 1982, 61403, 34639, 71429, 179796, 42457,
    98230, 51526, 51558, 45808, 183674, 45829, 193479, 163734, 106685, 102233, 108107, 164452,
    183536, 23409, 109078, 147592, 159793, 121431, 19919, 179873, 10965, 194736, 120033, 10033,
    64511, 28220, 214826, 74270, 100509, 96763, 164613, 162365, 208862, 46282, 26804, 158931,
    96849, 35883, 87952, 82444, 122350, 179561, 122102, 102611, 32696, 100820, 26940, 41195,
    29936, 89808, 8739, 127551, 28922, 194062, 180812, 134239, 174639, 38820, 220593, 129607,
    174665, 40568, 87717, 172845, 86438, 45583, 32172, 74194, 52569, 47408, 101153, 207416,
    164762, 241793, 194228, 120050, 86082, 192423, 96308, 26718, 79012, 97660, 184309, 30090,
    128801, 121489, 149433, 109392, 193272, 184067, 145692, 11445, 43738, 26850, 85108, 35125,
    42388, 137925, 113242, 18746, 203741, 88219, 60689, 82496, 225675, 73479, 68117, 70782, 32156,
    198216, 54368, 87867, 138206, 66950, 23503, 54450, 3433, 96873, 90106, 60636, 35585, 121078,
    213305, 115905, 165114, 251089, 90200, 103254, 234909, 251400, 213350, 251116, 251128, 106839,
    214874, 4183, 130544, 256787, 262123, 91084, 116126, 170960, 140573, 200300, 213405, 209902,
    259762, 36092, 130650, 213472, 208867, 160529, 193289, 122482, 193850, 213552, 85289, 199138,
    4701, 215013, 165379, 157723, 116472, 226552, 13744, 118907, 96979, 201232, 147425, 251243,
    131174, 131189, 205618, 55787, 192848, 213654, 239910, 213669, 120215, 257265, 256852, 110612,
    241464, 171454, 190994, 145974, 186081, 215250, 216444, 5241, 157111, 107869, 13930, 177466,
    118088, 168169, 263243, 228401, 93829, 113079, 262062, 169733, 158792, 143770, 14105, 239945,
    225336, 143812, 5452, 239957, 211544, 161036, 100615, 213728, 144065, 213754, 144084, 131681,
    215853, 107703, 104264, 131840, 233942, 177622, 148466, 260558, 177679, 111281, 155184,
    229444, 14719, 171777, 213781, 132020, 243682, 80440, 94343, 80473, 226785, 247531, 177769,
    100913, 28276, 97134, 171868, 213823, 153599, 5967, 48955, 188512]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [240005, 226823, 168783, 212247, 150819, 148674, 208193, 174149, 144321, 39489, 213839, 135510,
    171933, 191415, 166309, 41714, 205006, 119152, 63147, 108488, 94733, 263252, 104772, 186510,
    201274, 237952, 94798, 211922, 153777, 250834, 70070, 57380, 126450, 201097, 256897, 251693,
    213893, 226089, 29116, 240079, 147243, 155644, 213964, 95221, 87128, 83697, 214058, 214073,
    238588, 178045, 176172, 162663, 238141, 233012, 149758, 172348, 188638, 214105, 159696,
    112034, 95491, 58237, 251593, 258040, 133666, 252242, 199985, 197431, 205399, 255272, 91265,
    252333, 63594, 246935, 184049, 214236, 141057, 231672, 201719, 16606, 240237, 214271]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 16858, 6860, 72356, 95801, 44142, 16966, 25172, 102049, 43434, 59394, 28393, 29371, 97826,
    27937, 16914, 158475, 22529, 43403, 50501, 70704, 95826, 17011, 29581, 127330, 31409, 64057,
    22685, 41044, 78725, 22463, 43927, 237576, 134081, 39991, 119831, 124882, 84365, 86015,
    150480, 42365, 155726, 78586, 100760, 95819, 70949, 120568, 200867, 84813, 151801, 164232,
    859, 25555, 34211, 222609, 120347, 44342, 25886, 164029, 7652, 25914, 605, 41153, 41027,
    107673, 8260, 173980, 69058, 96229, 129348, 51238, 17786, 96409, 45251, 1334, 120876, 120586,
    222651, 180139, 179264, 10562, 7735, 180761, 96199, 46391, 113180, 50996, 7851, 78890, 25722,
    9634, 38671, 9685, 125231, 113363, 125540, 97986, 125318, 80891, 141380, 137477, 225638, 8975,
    136762, 114507, 184287, 25858, 32592, 26271, 53976, 9527, 115618, 174089, 71599, 87981, 52343,
    54526, 109154, 53240, 53251, 228148, 93009, 71664, 138249, 79608, 45112, 25402, 45135, 90707,
    91659, 137820, 84450, 60077, 8318, 120386, 19606, 23259, 9012, 89750, 120899, 194657, 73293,
    155444, 129491, 164379, 9663, 207092, 51498, 79573, 180547, 151597, 99353, 70862, 61422,
    92141, 91976, 190050, 112399, 168841, 35278, 156795, 28136, 150518, 60952, 38795, 1740, 26540,
    25669, 19179, 194501, 66373, 61509, 146712, 69458, 155794, 190077, 213144, 170360, 246334,
    147757, 89910, 193706, 47503, 32557, 10092, 175884, 92750, 52798, 183797, 185154, 253380,
    117883, 101224, 52826, 9483, 233224, 96841, 69631, 43995, 106087, 196979, 85728, 108567,
    40796, 157380, 89951, 11657, 82531, 121644, 152322, 165192, 90219, 109789, 36869, 227751,
    255079, 263216, 94051, 259620, 126253, 214512, 28867, 214559, 208209, 123664, 148731, 129151,
    155202, 230168, 123820, 230581, 139632, 15381, 57399, 182788, 212922, 162652, 215690, 166833,
    105537, 258267, 58468, 187133, 146409, 124484, 234007]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [31748, 30879, 25012, 180707, 481, 76873, 22498, 17137, 172735, 59228, 447, 31912, 102108,
    63768, 227, 31221, 42006, 156716, 286, 197514, 34028, 6928, 91529, 50844, 116, 22800, 95878,
    227114, 162271, 208779, 7012, 26371, 98991, 120806, 51379, 189768, 89727, 28762, 169032,
    126875, 45601, 95957, 100158, 98157, 45070, 98142, 174433, 33770, 72899, 81167, 28124, 43654,
    151945, 121308, 170342, 23403, 26589, 164596, 174476, 96161, 254817, 35422, 52783, 3391,
    121507, 99498, 10448, 56156, 97709, 153234, 199405, 225391, 140916, 215550, 16356, 182107,
    16529, 22055]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [27928, 25012, 63832, 298, 39821, 59228, 33634, 17137, 17005, 76873, 31221, 34028, 156716,
    50415, 95957, 26371, 22800, 72441, 44836, 120806, 50978, 162271, 51379, 141832, 149982, 7012,
    95998, 51262, 24566, 73003, 28762, 32049, 105904, 183349, 91012, 170067, 30960, 63899, 7869,
    65998, 164125, 40631, 9065, 136815, 77178, 78841, 130173, 43654, 68471, 41254, 180947, 96279,
    45978, 164596, 254817, 120026, 187960, 52783, 71277, 42276, 142215, 216281, 175958, 175973,
    260199, 86847, 130837, 243513, 97709, 199405, 68936, 214645, 230974, 179000, 95620, 16529,
    16587, 63670, 22055, 203837]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [31744, 63832, 39821, 447, 180707, 168895, 17005, 38559, 33634, 79685, 44169, 31215, 150465,
    31221, 42006, 44404, 22352, 34028, 156716, 59730, 167828, 162271, 149982, 18050, 73003, 23155,
    26371, 1045, 98142, 84468, 113163, 175836, 1961, 25786, 40059, 212515, 98813, 45601, 51486,
    183030, 125107, 63898, 89727, 86221, 78841, 130173, 41250, 174643, 170370, 32049, 19879,
    35787, 35422, 187960, 69222, 71277, 42276, 10305, 175901, 197595, 18724, 182479, 216281,
    175958, 175973, 243513, 248183, 97709, 68936, 264791]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [31748, 59091, 22395, 30879, 481, 180707, 33634, 31912, 79685, 6928, 34006, 168895, 22498,
    156716, 44169, 447, 50844, 227114, 86221, 7012, 22352, 44824, 98157, 120806, 51379, 81167,
    30956, 40059, 189987, 98813, 194797, 95878, 45601, 183030, 23155, 7625, 44957, 1045, 100158,
    91807, 33770, 113163, 89727, 1961, 206416, 78841, 25786, 174476, 96161, 35422, 69222, 71277,
    10448, 216281, 35661, 97709, 239969, 183935, 16543, 182182]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [31744, 16, 72356, 27928, 95801, 100714, 63832, 39821, 44142, 50415, 16966, 25172, 29349,
    126875, 38559, 43927, 31221, 59228, 33557, 97826, 17011, 29581, 95826, 31903, 33626, 17005,
    64057, 16914, 44342, 124882, 237578, 28393, 137665, 63956, 170107, 34028, 84365, 105875,
    65149, 18026, 18050, 41027, 23155, 26371, 164029, 7471, 44836, 78631, 97974, 73003, 97986,
    8260, 95998, 173980, 65843, 25555, 170067, 7652, 84468, 172876, 225638, 53240, 118268, 1105,
    45135, 96409, 1334, 91659, 91854, 30960, 7851, 22752, 60077, 77178, 23039, 99353, 92141,
    66334, 1669, 2858, 28136, 187832, 38795, 125286, 1740, 26540, 174643, 180947, 45978, 198745,
    125318, 146710, 137477, 8975, 136762, 32053, 203490, 71277, 92407, 3254, 32592, 92900, 30137,
    91012, 238980, 240254, 179264, 52343, 175973, 109154, 91320, 42106, 138249, 7735, 18072, 2820,
    127820, 130173, 77230, 169553, 121882, 142097, 2237, 96279, 19783, 141380, 200179, 170360,
    170409, 92365, 19879, 115707, 35471, 187960, 69222, 26755, 183797, 212515, 117883, 93268,
    43665, 69598, 52944, 42276, 106087, 30144, 183361, 175903, 197595, 127694, 18724, 182479,
    53223, 138236, 35178, 26918, 11657, 67059, 93029, 75150, 55998, 243513, 211476, 126253,
    252642, 15122, 113577, 214645, 212914, 263288, 250735, 174961, 179000, 238879, 182182, 202903,
    203837]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [25012, 310, 76873, 65827, 158475, 298, 27937, 43434, 100760, 282, 22463, 102049, 25090, 59240,
    70949, 8041, 42365, 34452, 78725, 108793, 97852, 187774, 127330, 17786, 17730, 50996, 41153,
    72441, 25722, 151801, 162271, 59731, 43654, 138081, 26271, 41044, 187740, 107673, 200867,
    193590, 136074, 33740, 28762, 91976, 164596, 190077, 213144, 96443, 184816, 89910, 25858,
    152156, 118740, 71599, 142215, 156627, 53251, 89951, 110641, 217970, 57062, 123820, 181754,
    57399, 215593, 233147, 146409, 210673, 90578, 238297]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [25012, 310, 76873, 65827, 43434, 141097, 196866, 44446, 282, 29140, 7096, 22463, 34452, 220,
    187740, 59240, 50958, 70949, 8041, 25090, 17722, 129258, 162271, 17176, 95873, 32140, 137398,
    91503, 51486, 101975, 18314, 17730, 7671, 96229, 163666, 59731, 28762, 43654, 138081, 7170,
    100153, 193590, 72912, 72441, 188649, 73108, 84813, 136074, 8028, 70979, 160362, 155365, 1686,
    53497, 112863, 108038, 120423, 137866, 96443, 224436, 25858, 52747, 115425, 118740, 71599,
    200211, 61968, 176302, 32718, 182601, 157881, 242274, 93733, 227249, 181754, 238831, 172066,
    215593, 58251, 233147, 248213, 210673]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [6860, 22529, 158475, 180707, 44364, 17176, 7096, 22352, 34452, 141097, 44446, 64950, 17293,
    167828, 137398, 44404, 95873, 101975, 183030, 17722, 100153, 7253, 53251, 51486, 8432, 72912,
    17730, 175855, 84813, 25722, 179846, 41153, 213144, 136917, 19380, 26271, 113457, 11486,
    60653, 91503, 79608, 27971, 125107, 87414, 7671, 70979, 1961, 91966, 51986, 228187, 108038,
    134306, 137866, 125136, 152161, 79952, 61739, 73867, 253380, 10194, 211205, 43722, 3470,
    102888, 61968, 100876, 10503, 106788, 89951, 176300, 227249, 14122, 216469, 94061, 212441,
    135404, 165984, 181754, 243855, 193994, 230267, 58251, 264791, 202918]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [6860, 168895, 447, 29371, 158479, 180707, 50501, 70704, 78725, 43434, 22529, 100760, 44364,
    22463, 79685, 42365, 167828, 22352, 70949, 162271, 44404, 17786, 53251, 64950, 141097, 127330,
    1045, 113180, 96229, 50996, 25722, 41153, 32005, 125136, 26271, 180139, 71599, 91503, 51486,
    25402, 125107, 84813, 151801, 8318, 1961, 91966, 91976, 112399, 228187, 138081, 137866, 40059,
    213144, 253380, 10194, 3470, 98813, 175958, 40796, 89951, 143843, 94061, 230135, 183464,
    123820, 146409, 210673, 264791]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [31744, 6860, 95801, 63832, 39821, 100714, 29349, 126875, 17293, 141097, 16966, 180707, 64950,
    33626, 158450, 168895, 31903, 79685, 50501, 29371, 167828, 91503, 158479, 17152, 64057, 44404,
    44169, 44364, 22529, 38559, 50461, 17176, 50493, 170026, 22352, 28393, 44342, 7351, 16914,
    7060, 59598, 237576, 78586, 100760, 124882, 137777, 59228, 234025, 150465, 65029, 25152,
    146652, 146658, 151801, 8028, 17005, 1367, 72773, 25218, 113163, 188306, 45135, 78752, 168415,
    89727, 51486, 18026, 118268, 22836, 72912, 25555, 96411, 25722, 18192, 8260, 173980, 1105,
    1045, 25396, 65843, 125107, 170075, 91659, 69058, 44836, 18050, 175836, 41153, 78841, 97996,
    61011, 51780, 108038, 146712, 69458, 79608, 23155, 8432, 120789, 17988, 60759, 78631, 84468,
    22752, 23000, 65149, 32005, 1961, 91966, 51986, 73159, 169894, 28136, 142099, 183053, 68617,
    38795, 174643, 45893, 137866, 138109, 152161, 213144, 79952, 170360, 92321, 170409, 8975,
    136760, 32053, 9869, 107307, 78058, 46135, 77342, 78989, 77350, 64486, 31322, 212515, 93268,
    136919, 10194, 26271, 3470, 30137, 10305, 11439, 113457, 61968, 11486, 53251, 89951, 11657,
    66265, 65166, 183030, 965, 46391, 1031, 91807, 91854, 81651, 7851, 154603, 41027, 33740,
    65401, 160362, 170284, 115185, 2858, 127820, 25786, 169553, 2237, 66366, 125286, 127833,
    180947, 218377, 91350, 40648, 25811, 134704, 114404, 70388, 81058, 81834, 107061, 183289,
    81239, 176284, 73867, 203490, 52747, 69222, 137436, 92750, 71277, 253380, 52944, 167394,
    234536, 98813, 11365, 106087, 85729, 30144, 175901, 248999, 100876, 18724, 182479, 87452,
    175958, 195077, 93029, 176426, 211369, 212376, 249547, 14046, 177482, 97711, 14122, 137120,
    146000, 94061, 165984, 234999, 161446, 253491, 194443, 171884, 118971, 229364, 214330, 183464,
    173407, 243855, 123838, 124014, 133010, 49471, 146744, 156191, 88986, 234045, 257638, 166562,
    265487, 264807, 230267, 246124, 58251, 21902, 187133, 105650, 182178, 264791]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [70303, 72356, 169386, 63735, 31221, 27928, 33557, 17011, 95826, 44448, 70704, 22463, 44142,
    97826, 84813, 207022, 43927, 7471, 198732, 84365, 137477, 113180, 1334, 7652, 97974, 40544,
    32592, 179264, 52343, 175973, 447, 95947, 127330, 95998, 59992, 44957, 30960, 86221, 99353,
    91976, 172876, 1669, 1740, 134282, 141380, 225638, 20006, 198886, 140495, 197613, 32557,
    234856, 180139, 101855, 183361, 197595, 40796, 26918, 143843, 165869, 30410, 75500, 146409]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [70303, 16834, 72356, 39790, 63735, 31221, 27928, 17011, 95826, 44142, 33557, 59458, 50415,
    30925, 44263, 81055, 44446, 187746, 43927, 44319, 7096, 112342, 8169, 29460, 1334, 7652,
    60077, 84365, 70979, 169980, 164549, 137477, 32592, 157461, 179268, 175973, 7471, 175855,
    30960, 97974, 172876, 1669, 9154, 180895, 1740, 45865, 26540, 141380, 200179, 9332, 92365,
    198886, 91012, 197595, 134630, 176300, 28857, 98835, 216469, 15122, 193994, 179000, 176213,
    202918]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [16834, 169386, 72356, 39790, 63735, 30925, 27928, 50415, 29460, 59458, 81055, 137398, 44446,
    24071, 155314, 207022, 44319, 17570, 100153, 112342, 187746, 17247, 7471, 7652, 70946, 8169,
    1669, 121270, 217341, 134282, 164549, 159827, 157461, 179268, 175973, 41055, 95998, 2677,
    59992, 175855, 96222, 137820, 70979, 86221, 31480, 172876, 9154, 180895, 98007, 45865, 26540,
    71201, 200179, 9332, 66839, 47374, 20099, 9483, 32592, 213285, 180139, 101855, 11456, 134630,
    176300, 171381, 259754, 28857, 175779, 30379, 98835, 165869, 216469, 30410, 169205, 153672,
    146294, 156262, 176213, 38301, 202918]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [59095, 70303, 16872, 169386, 63735, 31215, 70704, 22463, 59458, 44142, 50823, 51195, 207022,
    95826, 44319, 17570, 137477, 76862, 66278, 179113, 28485, 8169, 120428, 164591, 9332, 127330,
    45601, 38583, 175855, 120876, 44594, 207069, 86221, 99353, 61422, 190050, 113870, 45865,
    164549, 160351, 101724, 141380, 179448, 129933, 77978, 140495, 3068, 216077, 32557, 180139,
    101855, 11456, 102888, 179264, 98835, 143843, 165869, 111012, 30410, 217977, 57710, 240319,
    248574, 77789, 140037, 174236, 146409, 176213]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [31744, 6860, 30879, 169386, 44142, 95826, 77936, 180707, 64950, 31215, 17285, 22498, 145451,
    16966, 44169, 44448, 25152, 29371, 79685, 16914, 168895, 158479, 31409, 28393, 50501, 22685,
    27937, 17152, 17011, 447, 43927, 31270, 167828, 22529, 95947, 78725, 70704, 163991, 64057,
    34006, 237576, 44404, 33634, 127330, 59598, 150465, 137777, 59352, 79706, 207069, 100760,
    234025, 51195, 207241, 120568, 65029, 7060, 22352, 151801, 113163, 59730, 34396, 22463, 8260,
    44824, 72773, 25218, 28485, 51486, 65166, 40320, 8432, 44957, 1045, 19591, 113180, 44836,
    1367, 18050, 175836, 89727, 30956, 45601, 18026, 173980, 25396, 65843, 25555, 91659, 69058,
    25914, 179113, 41153, 23025, 91976, 97996, 146712, 40059, 137477, 140377, 66829, 20006, 46135,
    180761, 79608, 118268, 7625, 66278, 120789, 60059, 17786, 125107, 96409, 170075, 189766,
    77178, 1961, 113363, 91966, 113870, 222651, 28136, 25786, 180875, 183053, 99012, 1740, 66373,
    61509, 69458, 80891, 141380, 40648, 208812, 170360, 170409, 8975, 136760, 32049, 9869, 113638,
    129933, 198236, 189613, 9475, 214750, 141945, 26271, 180139, 98813, 54526, 53251, 11657,
    96199, 183030, 18192, 23155, 44897, 17988, 120876, 32005, 41027, 163709, 99353, 61422, 172854,
    73159, 190050, 115185, 156795, 169553, 2237, 3716, 41250, 9186, 125286, 134282, 174643,
    180947, 125318, 125136, 23427, 92321, 225638, 183244, 61574, 114388, 167994, 140472, 140495,
    174700, 81058, 138166, 81834, 216077, 89910, 81239, 47503, 35787, 32557, 69222, 92750, 118516,
    52798, 253380, 151053, 108981, 24685, 234856, 96841, 10305, 174089, 69343, 173131, 30144,
    183361, 175901, 179264, 11486, 11587, 194797, 18724, 216279, 108567, 175958, 40796, 35661,
    156819, 171392, 220765, 243513, 193949, 248183, 97709, 14122, 137120, 98465, 143843, 116856,
    263216, 165869, 183935, 94061, 165929, 171605, 32934, 165986, 80327, 207268, 245750, 234999,
    197937, 148616, 171884, 199504, 169205, 37489, 49091, 97172, 129151, 139632, 156103, 133044,
    240319, 257638, 140037, 265487, 205256, 175475, 208564, 187133, 146409, 124484, 182178]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [59091, 70303, 22395, 28901, 102049, 31912, 163285, 29581, 50395, 70597, 59394, 156716, 43434,
    25260, 65965, 34296, 198732, 200848, 481, 164029, 120806, 96229, 51379, 81167, 169980, 203869,
    91453, 120482, 44375, 66265, 107675, 25886, 59644, 38583, 100158, 72441, 1334, 50844, 206416,
    26464, 68471, 194501, 66844, 77274, 197615, 136633, 11365, 126253, 148510, 15381, 49471,
    206969, 197336, 133235]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [70303, 100714, 17005, 39821, 28901, 95801, 158450, 44364, 44342, 78586, 29581, 31903, 97826,
    59394, 25260, 38583, 70949, 96074, 8030, 200848, 43434, 124882, 198732, 168415, 203869, 95819,
    44375, 38559, 164029, 60759, 38795, 90966, 32592, 52343, 59228, 200867, 25886, 1131, 1334,
    7652, 78631, 84468, 65401, 160362, 125311, 218377, 184753, 79952, 197615, 212515, 52944, 3470,
    11365, 214512, 30410, 220437, 15381, 49471, 58319]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [59095, 70303, 16872, 100714, 22233, 170026, 149853, 29349, 39821, 31903, 97826, 25260, 96074,
    81055, 50395, 38559, 17570, 38583, 168415, 40544, 59228, 45135, 1131, 78631, 100401, 84468,
    50844, 65894, 203869, 160362, 120428, 218377, 203996, 152161, 184753, 79952, 70388, 73867,
    3470, 234536, 30129, 11365, 100876, 111012, 30410, 49471, 57710, 156191, 248574, 77789]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [6785]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo2.R09.PosY
