/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R09Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R09.PosY
/-- Packed bitset 0 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask0 : Nat := sunMask% [
  "33ff7fb5fd5fd5fdffffffdf11fd5f55fddfb7ffff11g11/7ff7f9ffd5ffffffff1fd5fffffff73ff7f11f",
  "d5ff1ff5f5ffd5f33ff7fffffff733f7fb51f5fd55ffff5df5f111f5f111fdff55f5f511fffffffff5b1f7",
  "fff1f5f35ff5ff1ff5fdddfdf511f5fffffff919f7f5fff5f333f7g13/bf9f5fdf5fff7fdfdfffffff1f19",
  "dfff7b7f1f1bffffffffdf1dff9f195f1ffd5ffffd5f5fff5fffffff1f195fffffff5f3b5f3f3b7fffffff",
  "733b7ffd3d5ff57ffff5ff5f51395f51b9dfd1795f533fffffffff533f5fff3b7f55395ff1f95f557d5f51",
  "395f51395fd13f5f5f395f733b7g14/55d5fffffff75df5f1f1ddf5f19df9159ff111bffffffff7f1d5f9f",
  "1b5f3fbf7ffff9dff57d7f51595f11195f911f5f5f1b5fb33b7fffffff3fff7fb5f95ff5fdff75ff5f11f9",
  "5f11f9ff91f95f11fbffffffff73fdff9ff95f15f95ff1f95f55fd5f51f95f11f95f91ff5f5ff95f33fb7f",
  "ffffff333b7fb7395fd5fdff75ffdf11395f513fff91795f113fffffffff53fd5fdf395f1539dff1f9ff75",
  "7dffffffff11395fbf7f7f5f3d5f333b7ffffffff33bfffffffff77fffffffff777f7f333fffb37b7f373b",
  "ffffffff733f7fbfbbff37fb7ff3fb7f777f7ff33f7fffffffb3ff7f7ffb7f77g10/77ff7ff7fddfdfddff",
  "77df7f5ffd5fffffffd7ddff57dg10/7dd5fdfdd5f5fdd5ff7fd7f57dd5fffffff57dd5fd7df5f5fdd5g13",
  "/bbbbfffd9fdfddddfffddfff999ddfbbbbffffffffbbbbfffffffffb9ddf9f9ddf9d99dffbfbffdddddfd",
  "999dfb999df999fdfdf99dfbbbbffffffff333b7fffffffff5dff75ff5ffffffff999ff91595f11bbfffff",
  "fff5b1d5f9f1f5f1f195ff3ff7f555ddfd999fffffffff11f5f5f5d5f333g29/df5f11f95f1119dff1595f",
  "99dbffffffff531d5fff195fd5195ffbfb7f555dff51195f555dff91ffff7f7bfff33g17/3b7fdd5dff7dd",
  "fdf5d5d5f9f79ff99f9ff191bffffffff5b1d5fff995f1df95ff9f95f7f5ddfdf195ff9395f991f5f5f395",
  "g13/3fbbffbf99g14/1f9fff1fd9ffdfddffff9fffffffff5fddff9f99ff1f99fffffdff7fffff5f99ff5f",
  "ddffbfffff5f99ff3fbbffffffff3f3bffb51b5fd55dffffdf5f9d99ff1719dff5595f1f1fffffffff575f",
  "5fbf195ff53b5ff5f95f555d5f55195f9f9fdf951f5fffffff3f3b7fffffffbbbbffbd99ffddddffffdfff",
  "ffffff99b9ffbfd9ff999bffffffffdfddff9f99ffbdbbfff9f9ffddddffd99dffb99fff9d9fffdf99ffbb",
  "fbffffffff333bffb519dfd5fdff75ffdf139ddf9119dfffffff111bffffffff531ddf9f19g11/ddffffff",
  "f5119ff1139dff11fdf5f59df777fffffffff777f7ff55d5fd55dff75df7fffffff555ddfd55d5f777ffff",
  "fffff575d5fdf5f5f5d5d5ff7fd5fd55d5fd7fd5f555d5fdf5f5f5f5d5f777f7fffffff333bffb5195ff57",
  "fffffffffb1195g26/31d5fffffffbd99ffffffff755d5ff5195f391b5fffffff7f1bff333b7ffffffff33",
  "b7ff5197ffdddfffffffff1197ff119fff159fff11bfffffffff31d7fff197ff5197ff1f97ff77d7ff77f7",
  "ffffffff31fffff197ff33b7fffffff3f7b7fffffffdd7dff7dffff19395f193fdf997d5f193bg10/bddf9",
  "f79ff9d395ff9f95f5d7d5f593f5f1d395ffd3f5f7fbb7f3f3b7ffffffff7bb7fb7f97fdf5dff75df7f511",
  "97f1f19ff91597f311bffffffffd3fd7f9f197f1f197ff9f9ffffffff5f5d7ff9197f993f7f7f3b7f3f3bf",
  "fffffff333f7fb5f9ffd55dff77ff7ff1195f1319df91595f111bffffffff531d5f9f195f15195fffffffd",
  "ddfdf51195f11f9ff911f5fff19ff373b7ffffffff3fb7fb5f97ff7ffff75ff5f11f95f3ff9df91f95f11f",
  "bffffffff57ff5f9ff95f9ff9dff1f95fddfddf51f95f11f95fd5ff5f5fff5f3ffb7fffffff"]

/-- Packed bitset 1 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask1 : Nat := sunMask% [
  "33ff7fb5fd5fd5fdffffffdf11fd5f55fddfb7ffff11g10/77ff7f9ffd5ffffffff1fd5fffffff73ff7f11",
  "fd5ff1ff5f5ffd5f33ff7fffffff733f7fb51f5fd55fff75df5f111f5f111fdff55f5f511fffffffff5b1f",
  "7fff1f5f35ff5ff1ff5fdddfdf511f5fffffff919f7f5fff5f333f7g13/bf9f5fdf5fff7fdfdfffffff1f1",
  "9dfff7b7f1f1bffffffff5f1dff9f195f1ffd5ffffd5f5fff5fffffff1f195fffffff5f3b5f3f3b7ffffff",
  "f733b7ffd3d5ff57fff75ff5f51395f51b9dfd1795f533fffffffff533f5fff3b7f55395ff1f95f557d5f5",
  "1395f51395fd13f5f5f395f733b7g14/55d5fffffff75df5f1f1ddf5f19df9159ff111bffffffff7f1d5f9",
  "f1b5f3fbf7ffff9dff57d7f51595f11195f911f5f5f1b5f333b7fffffff3fff7fb5f95ff5fdff75ff5f11f",
  "95f11f9ff91f95f11fbffffffff73fdff9ff95f15f95ff1f95f55fd5f51f95f11f95f91ff5f5ff95f33fb7",
  "fffffff333b7fb7395fd5fdff75ffdf11395f513fff91795f113fffffffff53fd5fdf395f1539dff1f9ff7",
  "57dffffffff11395fbf7f7f5f3d5f333b7ffffffff33bfffffffff77fffffffff777f7f333fffb37b7f373",
  "bffffffff733f7fbfbbff37fb7ff3fb7f777f7ff33f7fffffffb3ff7f7ffb7f77g10/77ff7ff7fddfdfddf",
  "f77df7f5ffd5fffffffd7ddff57dg10/7dd5fdfdd5f5fdd5ff7fd7f57dd5fffffff57dd5fd7df5f5fdd5g1",
  "3/bbbbfffd9fdfddddfffddfff999ddfbbbbffffffffbbbbfffffffffb9ddf9f9ddf9d99dffbfbffdddddf",
  "d999dfb999df999fdfdf99dfbbbbffffffff333b7fffffffff5dff75ff5ffffffff999ff91595f11bbffff",
  "ffff5b1d5f9f1f5f1f195ff3ff7f555ddfd999fffffffff11f5f5f5d5f333g29/df5f11f95f1119dff1595",
  "f99dbffffffff531d5fff195f55195ffbfb7f555dff51195f555dff91ffff7f7bfff33g17/3b7fdd5dff7d",
  "dfdf5d5d5f1f79ff99f9ff191bffffffff5b1d5fff995f1df95ff9f95f7f5ddf5f195ff9395f991f5f5f39",
  "5g13/3fbbffbf99ffffffff7fffff1f9fff1fd9ffdfddffff9fffffffff5fddff9f99ff1f99fffffdff7ff",
  "fff5f99ff5fddffbfffff5f99ff3fbbffffffff373bffb51b5fd55dffffdf5f9d99ff1719dff5595f1f1ff",
  "fffffff575f5fbf195ff53b5ff5f95f555d5f55195f9f9fdf951f5fffffff3f3b7fffffffbbbbffbd99ffd",
  "dddffffdfffffffff99b9ffbfd9ff999bffffffffdfddff9f99ffbdbbfff9f9ffddddffd99dffb99fff9d9",
  "fffdf99ffbbfbffffffff333bffb519dfd5fdff75ffdf139ddf1119dfffffff111bffffffff531ddf9f19g",
  "11/ddfffffff5119ff1139dff11fdf5f59df777fffffffff777f7ff55d5fd55dff75df7fffffff555ddfd5",
  "5d5f777fffffffff575d5fdf5f5f5d5d5ff7fd5f555d5f57fd5f555d5fdf5f5f5f5d5f777f7fffffff333b",
  "ffb5195ff57fffffffff31195g25/731d5fffffffbd99ffffffff755d5f75195f391b5fffffff7f1bff333",
  "b7ffffffff33b7ff5197ffdddfffffffff1197ff119fff159fff11bfffffffff31d7fff197ff5197ff1f97",
  "ff77d7ff77f7ffffffff31fffff197ff33b7fffffff3f7b7fffffffdd7dff7dffff19395f193fdf997d5f1",
  "93bg10/bddf9f79ff1d395ff9f95f5d7d5f593f5f1d395ffd3f5f7fbb7f3f3b7ffffffff7bb7fb7f97fdf5",
  "dff75df7f51197f1f19ff91597f311bffffffff53fd7f9f197f1f197ff9f9ffffffff5f5d7ff9197f993f7",
  "f7f3b7f3f3bffffffff333f7fb5f9ffd55dff77ff7ff1195f1319df91595f111bffffffff531d5f9f195f1",
  "5195fffffffdddfdf51195f11f9ff911f5fff19ff373b7ffffffff3fb7fb5f97ff7ffff75ff5f11f95f3ff",
  "9df91f95f11fbffffffff57ff5f9ff95f9ff9dff1f95fddfddf51f95f11f95fd5ff5f5fff5f3ffb7ffffff",
  "f"]

/-- Packed bitset 2 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask2 : Nat := sunMask% [
  "ffffffbg53/bg29/bg39/dg17/dfffffdg41/dg11/dg37/bg32/bg20/bfffffbg23/bg20/bg138/dg13/df",
  "ffdfffffdg21/bfdfbffbffbfbg19/dfffffdfffffffdfbbdfbfbg18/9dg28/bg17/dfffffbdffffdfffff",
  "bdg11/dffffddg10/9dffffbg17/ddg46/ddg35/dg61/bg23/bg68/dffdffdg41/dffdg29/dffdffffffff",
  "dffdg17/bffffffffdffdffffffffdfffdg28/ddf9fffdf9ffdg18/dfbg11/dfffdffffbg76/bg37/dfffb",
  "g33/dfffdg10/bg23/bdfdfbg17/bg18/bffffbg42/dfffffbg16/bddffffbg24/dg15/bbg16/bg51/dfff",
  "ffbfffffbfbg17/bfffdg203/dfffffdfffffbg23/bg11/dffbg16/bbffbffbffdffdffffffffdffddffff",
  "fdg19/dfbffffffbg12/dg13/9ffddfffffffdfffdg22/dfffffdg48/dffffdffffffdg11/dffffddg10/d",
  "dg41/dg28/dg11/dg18/dg22/bg17/bfffffdg23/bg17/dfffffbg11/bg28/b9g29/dffffffffdfffdffff",
  "fdg21/bddf9fffff9ffdg16/bfdfdfffdg31/bfffffdg41/dfffffdfffff9g41/bg38/dg26/dffdg32/dff",
  "dg146/"]

/-- Packed bitset 3 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask3 : Nat := sunMask% [
  "g130/dg65/dg49/bg32/bg20/bfffffbg44/bg138/dg13/dfffdg29/dffffbg38/dffbdfbfbg18/bdg28/b",
  "g17/dg11/dfffffbdg17/dg10/9dffffbg18/dg47/dg35/dg268/bffffffffdffdffffffffdfffdg28/ddf",
  "ffffffdffdg32/dfffdg81/bg41/bg72/bffdfbg17/bg18/bffffbg48/bg16/bddg46/bg16/bg51/dg11/b",
  "g19/bg213/dfffffbg35/dffbg16/bbffbffbffdffdffffffffdffddg25/dg21/dg17/dfffffffdfffdg28",
  "/dg53/dffffffdg28/ddg41/dg28/dg11/dg41/bg17/bfffffdg23/bg17/dfffffbg11/bg29/9g74/bg25/",
  "bg45/dg41/dfffffdfffffdg80/dg26/dffdg182/"]

/-- Packed bitset 4 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask4 : Nat := sunMask% [
  "g130/dg65/dg49/bg32/bg20/bfffffbg23/bg20/bg138/dg13/dfffdg29/dffffbg38/dffbdfbfbg18/9d",
  "g28/bg17/dfffffbfffffdffffffdg16/dg11/9dffffbg18/dg47/dg304/bffffffffdffdffffffffdfffd",
  "g28/ddfbfffff9ffdg32/dfffdffffbg76/bg37/dfffbg72/bffdfbg17/bg18/bg53/bg16/bddg46/bg16/",
  "bg57/bfffffbfbg17/bg207/dfffffdfffffbg23/bg11/dffbg16/bfffbfffffdg11/dfffdg25/dg21/dg1",
  "3/bg11/dfffdg161/dg28/dg11/dg41/bg17/bfffffdg23/bg23/bg11/bg29/9g100/bg45/dg41/dfffffd",
  "fffffdg107/dg185/"]

/-- Packed bitset 5 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask5 : Nat := sunMask% [
  "g130/dg17/dg47/dg49/bg32/bg26/bg23/bg20/bg138/dg13/dfffdg27/bffffffbffbfbg36/bdfffbg18",
  "/9dg28/bg17/dfffffbdffffdfffffbdg28/9dffffbg17/ddg46/dg98/bg92/dffdg44/dg44/dg20/bffff",
  "ffffdffdffffffffdfffdg35/df9g35/dfffdg81/bg37/dfffbg48/bg23/bffffbg17/bg18/bffffbg42/d",
  "fffffbg16/bdfffffbg41/bg16/bg63/bfbg17/bg275/bbffbffbffdffdffffffffdffddfffffdg19/dfff",
  "fffffbg12/dg13/bg11/dfffdg161/dg28/dg11/dg41/bg17/bfffffdg23/bg17/dg17/bg29/9g70/bffff",
  "fffffbg19/bg45/dg41/dg11/dg293/"]

/-- Packed bitset 6 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask6 : Nat := sunMask% [
  "ffffffbg83/bg57/dg47/dg49/bg32/bg26/bg23/bg20/bg152/dfffdg27/bfdffffbg40/bbdg22/bg29/b",
  "g17/dg11/dfffffbdg28/9dffffbg65/ddg97/bg206/bffffffffdffdffffffffdfffdg29/dfffffdfdg35",
  "/dfffdg81/bg41/bg48/bg23/bg22/bg18/bffffbg48/bg16/bddffffbg40/bbg16/bg51/dg11/bg19/bg2",
  "85/dg11/dfffdfffffdg19/dg21/dg25/dfffdg28/dg48/dffffdffffffdg28/ddg41/dg28/dg11/dg41/b",
  "g17/bfffffdg23/bg17/dg17/bg28/b9g29/dg12/dfffffdg31/9ffdg62/dg41/dg11/dg80/dg26/dffdg1",
  "82/"]

/-- Packed bitset 7 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask7 : Nat := sunMask% [
  "g122/bfffb77fdfd77fffffffff5f3fffbbbfdfff7ffff73fffffffffdfbfffffffff37g28/9fbfffdg23/",
  "bg23/bffbfffffbg20/bfffff3g11/7g23/7g144/57dg16/7ddfffbfdfff7ffff7g12/bddfffbbg21/3g14",
  "/dfff7bg21/7fbfff7g13/9dg26/bfdfffff9dffffdfffffffff7g20/dffffbdg14/3bffff779dff7fdg11",
  "/ddffdfffffbfbfff77g10/bfddffffffff7fdfffffffff7g18/7g148/7fdffdfffff77g23/7g13/dg11/d",
  "ffffffff77g16/dfffff5g20/bffffffffdffdffffffffdffddg28/ddf9ffddf9ff9g32/dff9dg15/bg11/",
  "7g17/bfffff7fffffbg23/3g17/bg11/3fffffffdg37/9ff9fffffddfff7bg22/b9dfdfbdfffffffff7g16",
  "/9ffffffffbg29/dg11/ddffff9fffffbffff3g11/bddffff9dffdg18/3g11/3fdfff7ddg15/bfffbg17/3",
  "fbfffbg13/bg15/bfbfff1fbfffffffff7fffffffbfffffffffbg173/bbffffbffbg14/dfffffdfffffbdf",
  "bg15/bg10/9ffffffffbg15/3bbffb779fff7fdff7dffff9ffddffdffdg19/dbbdffbfb9g21/37g11/3fff",
  "5f7fdg141/79dfff7g12/9dg28/dg11/9ffffffff7g42/bfffff5fbfffffdg10/b9fffdfdfffb7bfff73g1",
  "0/bbfffffb9fffffbg15/77g11/3ffffff9g38/bfffffbbbfffbbffffffbg21/bg19/bg39/bfffffdfffff",
  "fdg34/dbffffdfffffbg29/9g30/dg52/dfffffddg28/dg36/7g10/7g18/7g52/dfffdf5fffdg13/"]

/-- Packed bitset 8 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask8 : Nat := sunMask% [
  "g130/dg115/bg32/bg20/bfffffbg201/dg33/bbg36/dffffbg23/bg47/dfffffbfffffdg30/dfffffdg37",
  "6/bffffffffdffdffffffffdffddg28/dffbfffff9ffdg32/dffddg81/bg29/bfffffffdg76/bffdfbg36/",
  "bg53/bg16/bdg28/bg11/bfdg79/bfbfff9fbg17/bg189/bg17/dfffffdfffffbg29/dffffffffbg20/bg1",
  "7/dfffdg25/dfbfffffbg39/dfffdg143/dg17/dg28/dg11/dg59/bfffffdg23/bg16/bfffffbbg34/bfff",
  "fff9g80/bg19/bg39/bfffffdg41/dfffffdfffffbg269/dfffdfdfffdg13/"]

/-- Packed bitset 9 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask9 : Nat := sunMask% [
  "g126/bfffffdg13/bfffbbbg11/bg53/bg27/bg32/bg20/bfffffbg200/ddfffffdg23/dfffbbg21/bg14/",
  "dffffbg41/9dg40/dg30/dfffffdg376/bg20/dffddg29/df9fffdfbg35/dff9dg57/bg41/bg11/bffffff",
  "fdg40/9fffffdg29/9ffdffdg35/bg29/dg17/dg24/dffffdg36/dfffffdg19/bg17/bfffffbg13/bg17/b",
  "fff9g19/bg183/bbffffbg17/dfffffdfffffbg29/dg47/9fffdffdffdg19/dbbfffffbg22/bg16/dfffdg",
  "161/dg40/dg51/bg13/dg10/b9fffffffffbfbg15/bbfffffb9g34/bffffffdg38/bfffffbbg34/bg19/bg",
  "39/bfffffdg41/dfffffdg35/dg30/dg52/dg35/dg119/dfffdfdg17/"]

/-- Packed bitset 10 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask10 : Nat := sunMask% [
  "g126/bfffffdg17/bg119/bffbfffffbg20/bg188/dg17/ddg33/bbg36/dffffbg23/bg17/bg41/dg36/dg",
  "376/bg20/dffddg31/9ffddfdg35/dff9dg45/bg35/bg17/bg11/bfffffffdg37/9ffbg35/bffdfbg27/9f",
  "fffffffbg29/dg17/bfffffbg16/bffffff9dg21/bg11/bfdfffffdg37/bfffffbg29/bfbfffdfbg17/bff",
  "fffffffbg269/bg17/9fffdfffffdg19/dfbfffffbg39/dfffdg142/9g17/9dg40/9g59/bfffffdg10/b9g",
  "11/bg16/bffffff9fffffbg28/bffffff9g38/bfffffbg55/bg39/bfffffdg41/dfffffdg35/9g89/dg29/",
  "dg119/dfffdfdfffdg13/"]

/-- Packed bitset 11 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask11 : Nat := sunMask% [
  "g130/dg23/dg91/bg23/bffbfffffbg20/bfffffbg201/dfffbg29/bbg41/bg23/bg59/dg35/bdg22/ddg1",
  "6/ddg28/dg191/dffdg44/dg11/dg26/dfffffdg20/bg20/dfffdg28/dff9fffdf9g35/dfffdg81/bg29/b",
  "fffffffdg76/bffffbg36/bg47/9fffffbg16/bdfffffbdg21/bg11/bfdg21/bg27/bg29/bfbfffbfbg17/",
  "bg275/bbffbff9fffffdffffffffdffddfffffdg19/dfffffffbbg34/bfffdfffdg161/dg28/dg11/dg59/",
  "bfffffdg23/bg58/bffffff9g44/bg35/bg19/bg39/bfffffdg41/dfffffdfffffbg149/dg119/dfffdfdf",
  "ffdg13/"]

/-- Packed bitset 12 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask12 : Nat := sunMask% [
  "33ffffbffd5fd7fdffffffdffbffff75ffffbg26/dg26/33ff7ff9g10/33ff7fffffff737fffbf5f5fd75f",
  "ffffdfdf135f5f335fdff7ff5g25/77g10/dfdg15/dfdf7fdfffff337f7g19/dfdg15/3f1bdffffbg14/df",
  "9dffff9fdf5g11/7g11/3f3bffffffffdfbfdf3fbbg147/5ff5fffffdffffffff3fbg23/bdg17/7ff1ffdf",
  "f3fb7ff9ff7ffffbfff3fb7fffffff3fffffbff95ff5ffff77ff7f33fb7f35fbffddfddg14/bg10/55fdff",
  "ffffffdffd5g22/bdf33fbfffffffff33bffff395ff5fffff5fffff1f95ffffffff1fd5g14/bfdffffffff",
  "f7f9g10/7dfffffffff33bffff7f7ffffddff33g33/77ff7fbbbfffb3ff7g14/bbfffffbbfff7fbg26/bbf",
  "f7fffffff77g10/77fffffffddfdfdfff77ffff5g31/ddfffffddf7fddffffffff5fdddfffffff77ffffdf",
  "dfdfdfdfdg13/bfbbffffdfdfffffffffdfff9f9ddfbfbbg22/bdffff9ddfdf9g11/dddfffffffbfffff9f",
  "dfdfdf99dfbfbbffffffff333g11/7fff7fffdffffffffd9fff91ff5g13/df9fffff9fffff1fffffffff5f",
  "dfffd9g12/3f7fdfdfdf333g31/7f33ff7f777ffff3fb7g14/bffffffbbffffbg15/73ff7f77ffffbbffff",
  "fffbg22/3b7fdd5fffffffff7f7f7fbf7bff99f9g14/dbbdffff99df5df9ffffffff7f5ddfdfff5ffbfb7f",
  "b91f5fdfb9dg22/dg14/bf9fffbfdbffdg19/ddffffb9ffdf99g26/bfffffdfd9ffbfbbg18/7fd55fffffd",
  "f5fdddfff7f5fdff5ffdg13/dfdfffffdfdff7g10/7f7f7f75ff5fffffffdddfffffffff7f7f7g127/333b",
  "ffbf59dfddfdff7dffdf1ffddfb55bdg19/dbfdffff99g20/51ffff33fbfff91fdfdfdddff7g139/97ff57",
  "g10/5995g26/b9dfffffffffdd9g10/dddffdffdf7f3b7fffffffff9bff773b7ffffffff37bfffff97fffd",
  "dfffffffff9597ff95ffff1f9g15/bg13/bg10/7dfff7ff7ffffffffb5ffffff9fffbfbffffffff3f7bfff",
  "fffffddfffffdffff19fb7f397fdfddfd5g22/dffdd7g15/59ff5f3f3b7fffffffffbbff7f7f7ffffffff7",
  "ffffbfff7fdfffff75ff7ff3ff7fffffff9fff7g13/dbg10/5g17/5fff7ffbff7f99g10/3g11/bbbffffff",
  "bffd55fff77ff7ffd5b5fbb9bdfb3fbg15/b9fffff9fdf559bffffffffdfdfff51ff7ff7fbff991ffffffb",
  "ff3f3b7ffffffffbffffbffd7ff7g10/11f95fffffff95f9g29/9g14/53ffdffbfbffddff5fdfffdf3ffb7",
  "fffffff"]

/-- Packed bitset 13 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask13 : Nat := sunMask% [
  "g130/5fff7g11/7fdfffffdg118/bfffffbg26/7g11/7g189/dg34/bg18/7g22/bg23/95g11/7g46/dg12/",
  "7g22/bdg15/bbfffff95g16/ddg127/bg92/dffdfffff7g44/dg14/7g23/dg20/bg20/dfffdg34/ddfdg35",
  "/dfffdg27/7g53/3g29/bfffffffdg52/bg22/bbg32/bffffffffbg40/7fffff7bfffffbg16/bffffff9g2",
  "4/7fffffffffbffffffbg76/bfffffbg27/bfffffdg259/bbffbffbffdfffff7fffffdfffdfff7fdg19/df",
  "ffffffbbg20/5g13/bfffdfffdg142/97fff7g12/ddg40/dg59/9fffffdg10/7g12/bg65/9g140/bfffffd",
  "fffff7g35/dg11/7g17/7g49/7fffffff7fff7g99/bfff7g13/7g11/bffbg80/"]

/-- Packed bitset 14 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask14 : Nat := sunMask% [
  "g122/7fffbf7ffff77g11/7fff33ffffffff5g25/77g28/dg53/bffbfffffbg26/7g11/7g183/7fffffdg3",
  "4/bg18/7ff7g14/7ffffbg23/bfff7ffffffff7g17/dg14/bg13/dg35/bdg15/3fffff7dfff7g13/9dffff",
  "ffff9ffdg14/bg11/7fdg28/7f7g55/bbg17/bfffffffbg32/bbff7g31/dfffff7fffffdg44/dffffffff7",
  "g23/dg20/bg20/9ffddg34/ddfdg29/9fffdfdff9dg15/3g11/7g17/bfffffffdg21/bfffffbg29/3f7fff",
  "ffdg45/7g22/bffffffbbffffbg27/bbfffffffbg40/7fffff7bfffdf9g16/bffffff9dffdg30/3f5ffffd",
  "dg37/bfbfffbfffffdg25/bfffdfbg27/bfffffdg257/bf3fffbf7fffffffff7fffff9fffdffd7fdg19/db",
  "ffffffbg21/53g11/b3fffdfffdg142/9fff77g11/b9dg26/bg13/9g53/bfffff9fffffdg11/9fffdfffff",
  "df9g15/bg13/bg27/b7ffffff9g38/bfffffbbg53/bg40/bfffffdfffff7g17/dg17/dbg28/5g11/9bg166",
  "/dffdffffffffdffdg44/dg11/dfff5fdfffdg13/"]

/-- Packed bitset 15 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask15 : Nat := sunMask% [
  "g12/dg84/bg22/7f7g10/77fffffdfdg17/dg25/77g91/bg16/bg47/bg157/dg16/bg23/bg18/7fffffdg1",
  "6/bg27/7ffffffff7g13/dffddg14/bg10/d7fdffffffffdffddg39/3bfffffffff5g23/dffdg14/bg11/7",
  "fbg87/bg17/bfffffffbg56/7g11/dfffff7g37/dg21/5ffdg317/bg15/bffffffbbg20/77ff7g16/bg27/",
  "dg41/bfffffffdffddg12/dddfffffdffffffffbbfffffbbg50/dg25/bfffdfbbg35/bg27/77g22/dffdg1",
  "3/dfdfffffdg15/7f7ffffdffdg151/7f3g10/dffff7fffdg31/dbffffff9g21/51g11/bbg154/57g40/b9",
  "g10/dd9g10/dddffdffdg15/bbg17/bg11/dg21/df9g29/bg10/7dg40/7g65/7g15/7bff7g15/bg33/7g17",
  "/dg17/dbg28/dg12/bg155/7g25/9g45/bffdg31/"]

/-- Packed bitset 16 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask16 : Nat := sunMask% [
  "g13/7g17/7g58/7fff7g27/7g10/77fffffdfdg44/7g91/bg16/bfffffffff7g11/7g11/7f3g11/bg154/d",
  "ffdg40/bg18/7ffbffdffbff7g10/bg27/5ffffffff7ffffffff5g23/bg11/5fdg12/7g39/bbfffffffff7",
  "fffffdg37/dfffffffff7g12/7g10/b3g58/bg23/bg64/7g11/dfffff77g36/ddfffffdg14/7g161/7fbg1",
  "1/7fff7fffdg33/9g11/9fffffffff7g63/7ffffffff7fffffffbg15/bfffffffbg20/73ff7g16/bg46/7g",
  "24/dffff9dg16/7fffffff5g15/bbg46/dg23/dfffffbfffffbg293/bfffffffffddffff7dffdffffffffd",
  "ffdg19/dbffffff9g21/51ffff7bg161/77g40/bfdg11/dg18/dfff7b7g28/bg27/9dffffffbg15/bg24/7",
  "g24/bg26/ddg17/9ffdg28/dffddg16/d9ffdfffbg11/bg33/75g34/dbg10/5g24/bff7g38/dfffff7g47/",
  "5g17/5g154/"]

/-- Packed bitset 17 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask17 : Nat := sunMask% [
  "b3ffffbffffff7g17/7ffffbg27/7g11/7ffffffff3ff7fbbff7g13/bbg12/7fffffff5ff57ffff5ff5fff",
  "ff5g38/5fffff9ffdg32/7ff7g46/bg16/bfffffffffbg23/bf3g15/bf3bfffffffff7fbffffff5ff5ffff",
  "fdffdfffff5ff5ffdffffbg15/7fffffffb7ffffffff5ff5fffff7ff7ffffffff7g10/bdfffff7g17/5fff",
  "fffff5ffffdfffdg27/bfffffbb5g17/7fd3ff5fbbbf7fffffffffbbdff3bb7g16/95ff7ffffffff5fffff",
  "7ff7fdfffffbg15/bfffffff95ffffdfffbffdfffff7g22/9dff3fbfffffffffbbbfffff95ffffffffdffd",
  "fffff5ffffffffbg19/dffffb9fffd3ffff9ffffff7g10/b3g17/3bg39/7ffffbg18/3g11/7fffff7ff7g1",
  "1/7g43/dg42/7fdfffffddffffffff7g28/dfffdg13/bbfbffffffffddfdfffdffffdfffdg26/bfffffffd",
  "df9ffffffbg11/9ffdffbg10/dfffdfbbg24/7g22/bg30/3ffff3ff7fff7g28/33g31/7ffffffff77fffff",
  "fbg15/bbfffffbb7g20/3bf7g16/bfff37g37/7fff7dfffffbg16/bdffffbdg16/7fffff7d5fff3f7fffff",
  "ffffbbg16/bg51/dfffffffbfffbfbg15/dfbg15/dfbg267/ddfffff5ffdfdfffdff57fdg19/d7g20/dfff",
  "fffff57g15/dfffdff7g19/d7ffdfdfff5ff7ffffffffdfddg19/d7ffffffff5fddfdfff7ff5fffff7fdff",
  "ddfffff7g10/ddff7ff7g16/b7fff7g12/ddg28/dg11/dg10/7f7fffffdfff7f7g15/7b7ffffffff33bfff",
  "ff9fffdfdg12/7ffdfffffbfbg15/3fdg10/3dfff1ff7fff7f7g21/b9ffff7fffffffffbg11/ddfdffffff",
  "ffdfffdffdffdg21/bdfffffdff9dfdfffdffdfffffffd9bfdfbfbg11/bg21/bfff7fdffffff5ffffdfff7",
  "fffffffbbg16/dbg10/9ffffffdg12/7f7ffb7g15/bf7g22/dfffff7ff7ffffd7ffffdg21/7fdfffffdfff",
  "5fdg15/d7g22/7ff7g127/"]

/-- Packed bitset 18 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask18 : Nat := sunMask% [
  "g90/bg57/dg47/dg82/bg71/bg36/dfffffdg41/dg67/dfffdg34/bdg40/bdg52/bg23/bdg40/9dffffbg6",
  "5/dg98/bg95/dg44/dffffffdg37/dfffdg16/bffffffffdffdffffffffdfffdg35/dg37/dfffdg123/bg4",
  "8/bg23/bg41/bg47/dfffffbg16/bdg46/bbg16/bg51/dg31/bg15/dg269/dg11/dfffdg25/dg21/dg25/d",
  "fffdg46/dg30/dg11/dg28/ddg70/dg53/bg10/bg12/dg23/bg17/dg46/b9g29/dffffffffdfffdfffffdg",
  "41/dg55/dg41/dg92/dg29/dg182/"]

/-- Packed bitset 19 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask19 : Nat := sunMask% [
  "ffffffbg83/bg39/dg17/dg47/dg82/bg26/bg23/bg17/bffbg138/dg17/dg27/bfffffbbdg23/dg15/bbf",
  "fffbg18/9dg28/bg23/bfffffdffffffdg28/9dffffbg17/ddg17/dg28/dg98/bg95/dg44/dg44/dg20/bg",
  "11/dffffffffdfffdg35/df9g21/dg13/dfffdg81/bg41/bg48/bg23/bg41/bg47/dfffffbg16/bdffffbg",
  "25/dg15/bbg16/bg51/dfffffffbfffbfbg33/dg269/dg11/dfffdfffffdg19/dg21/dg25/dfffdg161/dg",
  "28/dg11/dg18/dg22/bg10/bffffffbfffffdg23/bg17/dg47/9g29/dffffffffdfffffffffdg21/bdffff",
  "ffff9fffffffffdg11/dfbfbg33/bfffffdg41/dg11/9g41/bg251/"]

/-- Packed bitset 20 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask20 : Nat := sunMask% [
  "f7g11/7g17/7g62/7g38/77ffff7ff5fffff5g47/dg32/7ff7g46/bg16/bg35/3g17/bbg147/5ffffffffd",
  "g34/bg18/7ff3ff5ffbff7g10/bfff7ff7g20/7ffffffff5fffff7ff7fdfffffbg23/bg12/dg28/bdff3fb",
  "fffffffffbfbg15/dffdfffff5ffffffffbg19/dffffb9g16/7g10/b3g17/3g82/7g58/dg44/dfffffdfff",
  "ffffff7g28/dfffdg147/7g22/bg104/7ffffffff7fffffffbg23/bg21/3ff7g16/bg42/7fff7dg23/dfff",
  "fbdg16/7fffffff5fffff7fffffffffbbg16/bg51/dfffffffbg21/dg17/dg269/ddfffffdffffdfffdff7",
  "7g21/dg21/dffffffff5g20/dff7g144/7g42/dg22/7g11/7g17/7bfffffffff3bbg24/7ffdfffffbfbg17",
  "/dg15/5ffffff7g24/9g26/ddg10/dfffdffdffdg21/bffffffdfffffffffdg10/d9ffdfffbg11/bg34/df",
  "fffffff7ffffffffbg16/dg18/dg14/7ffbg47/7ff7fffff7g56/dg23/7ff7g127/"]

/-- Packed bitset 21 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask21 : Nat := sunMask% [
  "g36/bg39/7g13/bfff7g39/7fffffff5fffff7g47/dg35/7g46/bg52/7g15/bf3bg30/dfffff5g47/5g17/",
  "7g11/dg41/dg34/bg18/7fffff5fffff7g10/bdg35/5g10/dfffffbg23/bg41/bdffffbg30/dg34/dg22/7",
  "g11/7g17/7g45/bg39/7g55/dg44/dg44/dfffdg28/dffffffffdfffdg59/dg13/dfffdg27/7g61/7fff7g",
  "61/7g16/bg23/bg24/7g16/bg42/7fff7dg23/dffffbg23/7f5fff3f7fffffffffbbg16/bg51/dfffffffb",
  "g21/dfbg15/dg269/dg11/dfffdfff7g21/dg21/dg25/dfffdg147/7g42/dg22/7g11/7g18/bg10/bbg24/",
  "7g10/bg17/dg22/7f7g21/b9ffff7g21/dg11/dfffdfffffdg22/dg26/dfbfdg15/bg39/dfff7g25/dg31/",
  "7f7fff7g17/7g31/7ffffd7ffffdg23/dg28/7g153/"]

/-- Packed bitset 22 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask22 : Nat := sunMask% [
  "bfbbbb9f9f999f9999ff999d9f99d99fd99dg18/bffbbb9fd9f9dfddddffffff9fd9b9fffbg14/9fd9d9g1",
  "2/333f33531f93331ff1bf9f9d333fbf131f151b1f11g18/9f9f9f5fff11ffffff13df11fb9f91ffffff9b",
  "1f13f35f3g14/33333111593131193ffffff1111fb111517191113g12/111f1f9f999b51111fffffff33f3",
  "33519fb3g12/91791g13/77f7ff73b3ff7f33ff7fb3fff333ff7b33ff7b73g14/7333ffffbbff77f7fffff",
  "fff73f7fff3b3g15/37bg15/777f7f131f5f331b1ffb117ff399bf57f55ff31f1g13/1f713ffbbbbf13f31",
  "fffffff1f111ffb393ffffffff3111f1f939g12/3333333f33b31311997fbb37111599191115dd7755g12/",
  "111b1bffffff59151fffffff99d999g12/9b111199db9dg12/3f3b3357f5f5131fbf3f91b5b151b91111b5",
  "19f3b1g12/111333ffffff539931ffffff11d131519fbfffffff9f1133d5dd7dg18/39399f333f9f3ff15f",
  "31319f3135ff3933g15/1331fbfb99f75311fffffff7df5g14/b9311fb5791g13/777777ffffff7777f77f",
  "f7f7ffffff7777777f7777g12/7f7777ffffff7ff777ffffff77f77777f7f7ffffffff7777f77f7g15/bbb",
  "b9f9b99ffffffbf9bfd9f99d99f999dg18/dfdfdf9fd99fff9999ffffff9fd9d9df9bdfffffff9fd999dfd",
  "999g14/3f37fffff1ff1f91ff9f1fff5fdfff1f55ff1f1g15/5ff7ff9f99ff1f1fffffffffdff5ff9f91ff",
  "ffffff3f73ff7f19g12/b3333399dfbg13/1151b9111135191131g12/1113339f99b95f1531ffffff11d53",
  "15193b1ffffff991171915939g13/3fb33ffffff931d91ff99159119999f59fd991911g12/911b139ff999",
  "d11911ffffff91d911d19b91ffffff991f1f9f5919g12/7f77771f11d51f11f13ff3553f11dd1f91551f51",
  "dg13/1f7b579f9fd9df1151ffffff3ff773ff9bd9ffffff9ff1519f59d9g12/bbbbbf1113d33333b73f973",
  "71f179b311f17f91353g12/5557579f9b9b51131bffffff11d7f3f99b9bffffff999bbbg18/3b7f7f195f9",
  "f1f5f9f3fdf1f195f9f197f1f99df9g13/195f1fdfdf9f7b7f7fffffff19df5f59dfdfffffff9d7f1fbb5f",
  "5g13/333f73911f93f33f933f9f1f911f9b151f175d5f57g12/119f139f9fbf531f13g12/519f93ffffff9",
  "91ff3df5f5g13/733f3ff511bf1311913f9135f111991111151b1111g12/9193139f9f99519111ffffff55",
  "d57753939fffffffbb333fb1591dg12/737f33f3f191731fb1fff99f75119971311fff1151g12/71f333ff",
  "9ff9f19111fffffffdd99f71f3d1fffffff9fff1f159f9g12/3bf33311f1919b9999bf999d99999999d99f",
  "391111g12/333333ff999973f3b3ffffff11d111559791ffffff99111g19/7f77773f37b33b37f3ffffff3",
  "337bb3377373b3733g22/bffbbfbbg12/73b7b3ffffffbb3733b37f3bg12/33f73311f5f91ff5913ff5353",
  "3f7bb9ffd9f1ff511g12/91f71f9ffd99f1f511ffffff57f5f551f791ffffff99f5599ffd19g132/bbbfbb",
  "1f1f91531191ffffff9d9999ffffff1d1111g12/9bdb9b9f9df9df1111ffffff1bf111d99b9dffffff9991",
  "11955f19g12/"]

/-- Packed bitset 23 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask23 : Nat := sunMask% [
  "bfbbbb9f9f999f9999ff999d9f99d99fd99dg18/bffbbb9fd9f9dfddddffffff9fd9b9fffbg14/9fd9d9g1",
  "2/333f33531f93331ff1bf9f9d333fbf131f151b1f11g18/9f9f9f5fff11ffffff13df11f39f91ffffff9b",
  "1f13f35f3g14/33333111593131193ffffff1111fb111517191113g12/111f1f9f999b51111fffffff33f3",
  "33519fb3g12/91791g13/7777ff7333ff7f33ff7fb3fff333ff7333ff7b73g14/7333ffffbbff7777fffff",
  "fff73f7ff73b3g15/37bg15/777f7f131f5f331b1ffb117ff319bf57f55ff31f1g13/1f713ffbbbbf13f31",
  "fffffff1f111ffb393ffffffff3111f1f939g12/3333333f33b31311997fb3371115991111155d7755g12/",
  "11131bffffff51151fffffff99d999g12/9b111199db9dg12/3f333357f5f5131fbf3f91353151b9111135",
  "19f331g12/111333ffffff531131ffffff11d131519fbfffffff9f1133d55d7dg18/31319f333f9f3ff15f",
  "31319f3135ff3933g15/1331fbfb99f75311fffffff75f5g14/b9311fb5791g13/777777ffffff7777f77f",
  "f777ffffff7777777f7777g12/7f7777ffffff77f777ffffff77f77777f7f7ffffffff7777f77f7g15/bbb",
  "b9f9b99ffffffbf9bfd9f99d99f999dg18/dfdfdf9fd99fff9999ffffff9fd9d9df9bdfffffff9fd999dfd",
  "999g14/3f37fffff1ff1f91ff9f1fff5fdfff1f55ff1f1g15/5ff7ff9f99ff1f1fffffffffdff5ff9f91ff",
  "ffffff3f73ff7f19g12/33333399dfbg13/1151b9111135191131g12/1113339f99b95f1531ffffff11d53",
  "15193b1ffffff991171915939g13/3fb33ffffff931d91ff99159119999f59fd991911g12/911b139ff999",
  "d11911ffffff91d911d19b91ffffff991f1f9f5919g12/7f77771f11d51f11f13ff3553f11dd1f11551f51",
  "dg13/1f73579f9fd95f1151ffffff3ff773ff9bd9ffffff9ff1519f59d9g12/bbbbbf1113d33333b73f973",
  "71f179b311f17f91353g12/5557579f9b9b51131bffffff11d7f3f99b9bffffff999bbbg18/3b7f7f195f9",
  "f1f5f9f3fdf1f195f9f197f1f99df9g13/195f1fdfdf9f7b7f7fffffff19df5f59dfdfffffff9d7f1fbb5f",
  "5g13/333f73111f93f33f933f9f1f111f9b151f175d5f57g12/111f139f9fbf531f13g12/519f93ffffff9",
  "91ff3df5f5g13/733f3ff511bf1311913f9135f111991111151b1111g12/1113139f9f99511111ffffff55",
  "d57753939fffffffbb333fb1591dg12/737f33f3f191731fb1fff99f75119971311f7f1151g12/71f333ff",
  "9ff9711111fffffffdd99f71f3d1fffffff9fff1f159f9g12/33f33311f1919b9999bf999d99999999d99f",
  "391111g12/333333ff999973f3b3ffffff11d111559791ffffff99111g19/7777773f37b33337f3ffffff3",
  "337bb3377373b3733g22/bffbbfbbg12/73b7b3ffffffbb3733b37f3bg12/33f73311f5f91ff5913ff5353",
  "3f7bb9ffd9f1ff511g12/11f71f9ffd99f1f511ffffff57f5f551f791ffffff99f5599ffd19g132/bbbfbb",
  "1f1f91531191ffffff9d9999ffffff1d1111g12/9bdb9b9f9df95f1111ffffff13f111d99b9dffffff9911",
  "11955f19g12/"]

/-- Packed bitset 24 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask24 : Nat := sunMask% [
  "fffffbffdfffdfffffffdfffdf9ddfffdddg25/dfdffbg36/dfddg14/bf3f77771ff7ffffffffdfff7f3ff",
  "f7fff7fff5f57g24/7g29/bbbff7f3ff7g19/3ffff3g24/bg23/bffbfb7ffb7fffffff3ffb737ffff7g12/",
  "bf7b7g134/7fff7f57df7g10/7fff7ddfff7f5fff79f7g13/7ffdfffbbg18/5ffffff3ffffffff3d77f7fb",
  "7g13/bf3f7fbf7bf7ffffff7fff7f1f1ddf7fff5fdf7f57g12/7f3fffffffff7ffd7fffffffbbfbg14/9b9",
  "d7f9bdfdg13/bf3f7bffffffdfffffffdfffff5bffff5fff99fbg14/dbfbffffffffdfff7ffffffff9fbfb",
  "g14/7f7fffff7g40/bff7ffffffbfbg15/3fb7fbffbg14/7g17/bbfffff7ff7g14/7ff77g12/7g11/7fff7",
  "fffff77g12/7fff7fffffff7g11/77fff7g19/7g19/bffffdg11/dfffdfdddg27/dfdf9fddg14/9fdbdfdf",
  "dg15/dfd9dg15/7f7ffffffbg10/7fffffffff5fffff5fdg21/dffbffff7g12/7ffdffbg10/7bffffdg45/",
  "5d7ff91f77g18/df99fbg12/d1df73g12/d9fdf3dbd9g29/dffffdg11/5dfffdf977g14/1b5ffff9fbfff9",
  "7bffffffffd953ffbff3fffffffd1f7fff7f5g17/773g11/7fff7fbfffdf7fff5fdfdfdg13/7fff5f9f9fd",
  "fdfff7fffffff3fff7fff9fffffffffbfff77bfdg16/bbffffd9ffbffffffffdfffdfffffffdffffbbg15/",
  "dfdfffdf9ffbfffffbffffffd9dffbfb9fffffffffd99g23/7f7f3dffffdfffff7fdf7f5fffdf7fff7fb9d",
  "g15/5b5f5fdfdfdf7fff7fffffff19dfdf7bg10/9d7f7fbb5f5g13/b33ff3f75ff7ffffff7fffff9f1fdff",
  "f5fdfddffd7g12/539fffbf9g21/53dffbg11/7df5fdg135/7f73fffdf3g12/7ffddf7ffdg20/7fff7g10/",
  "dfbffffffffdddg18/3g18/bbfbf337fbf3dffdffffffffbff9ffffffffbb1977g13/33b7fff99fffffbff",
  "ffffff13f9f357dfffffffff9b1g27/3ffff3g12/7fffff7f7fffff7f7g30/bg12/7fbff3fffffffbff73b",
  "bff7g13/b7fff337fffbdffdff7g17/9ffdd7g12/dfffdf9ffddbf5fdfbg12/57fff7ffffff9dfdfbdffdd",
  "g139/7fdff7g24/dddd5g37/dffddfdfdfffffffffdddd77d5df5g13/"]

/-- Packed bitset 25 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask25 : Nat := sunMask% [
  "g146/bg13/dg56/bbg27/3g53/bffbg14/3g169/7g17/7fdfff7fdffff9g18/dfffbbg62/bg11/7fffff1f",
  "ffdf7fffdfdfffdg13/7g11/7ffdffffffffbg17/dfffffdfffdg50/9fbg15/bfbg40/7g159/7g35/7g11/",
  "7g56/bg20/dfffdg29/df9ffdg14/bg23/dfffdg53/dg65/dg45/7dg29/9g15/3g17/bffffdg32/dg16/7d",
  "fffdfdg16/7fdffffdg34/7fffff7fdg19/3g17/bfffff7fffffdg17/7fffffffbfffdg11/3fffffffbg15",
  "9/3dg22/7fffffb9g16/5b7fffdfffff7g11/bbfffffbg10/dg30/7g10/7fffff9fffdfffffdfddffdg13/",
  "53ffffbg24/3g16/dfffdg254/bffffb7ffffdffdffffffffbg11/bbf9g15/33bffffb9fffffbffffffffb",
  "ffffff7g10/db3g45/7fffff7f7g53/bg10/bg28/bfffffdffdg20/dffddg17/dffffddffffdg26/dfffff",
  "dfffdg139/7g29/ddfdg56/dfffffdg17/"]

/-- Packed bitset 26 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask26 : Nat := sunMask% [
  "g26/bfdffffddg30/bg56/bg23/bg13/dg56/bg28/3ffff3g24/bg23/bffbfbg12/3fff737ffff7g16/7g1",
  "55/7fffffdfffffdfff79f7g20/bbg18/7ffffff3g11/7g22/7fbg11/7fff7f1fbfdf7fff5fdfff5g13/7g",
  "11/7g29/dffdff9fffdg15/3g36/bg15/bfbg101/bg20/bffbg60/7g13/7g35/7fff7fffffff7g16/7g19/",
  "7g19/bg20/dfffdg29/df9ffdg38/dfffdg165/7d7fffff7g19/dff9g18/7g14/bg54/7dfffffdf7g14/7f",
  "dffffdffffff7g11/7ffffff7ffffffff7fffff7f7g17/7g23/dfffff5fffffdg17/5fffffdfffff7g11/7",
  "g18/7g19/bbffffdfffbg12/dg13/bg23/bffbg13/bfffbfbbg61/df7fff7fbg17/dfff5fdg17/bfffff7g",
  "11/dfffffbfff5g14/bfffff7g10/7fffff9fffdfffffdfdfffdg13/53g28/7bg16/dfffdg135/7fffffff",
  "f3g12/7g29/7fff7g42/3g24/3ffff3dffdffffffffbg14/dg16/3b7fffb9g14/3ffff3g12/df3g27/7fff",
  "f3g18/7f7fffff7f7g30/bg12/7fbff3fffffffbfff3fbff7g19/bffffbfffdg20/dffddg22/ddffffffbg",
  "24/dffdfbffffdg139/7ffff7g27/dg59/df7f5g16/"]

/-- Packed bitset 27 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask27 : Nat := sunMask% [
  "ffffffffdfffdg11/df9fdg31/dfdg41/dg17/3f7f77g12/dfffff3g11/5f5g25/7g29/bbfffff7ff7g73/",
  "bffbg14/3ffb7f7g17/bf7f7g134/7g26/dg10/9g18/dffffbg18/5g20/7g18/bf7fbffbffffffff7fff7f",
  "1f9fdfffffffdfff5g15/bfffffffff7g29/9fddffbfdfdg15/3fffffffffdfffffffdg15/b9fbg15/bfbf",
  "fffffffdg12/9fbg16/7g99/7g24/7ff7g14/7ff7g13/7g47/7g11/7g24/7g19/bg16/dfffdfdfdg27/dfd",
  "fbfddg42/dg170/99f7g19/df9bg15/1ff7g13/d9fdg35/dffffdg18/bg16/dfdffff9ffffff7fffffffff",
  "d95g14/d1fffff7f5g19/3g11/7fffffbg11/dg29/dg29/bfffffbg18/bbffffd9g28/bbg17/dfffff9g16",
  "/9dffffbbg10/99g142/3g16/7fffff9g11/ddg16/dbffffbg23/73g156/7f7g19/7g98/bffffffffdffdf",
  "fffffffbg13/ddg22/ddg14/9ffbg14/9f5g27/7g31/7f7g43/7fbg10/bfffffbff7g14/7g13/dg23/ddg2",
  "2/ddff7g17/7g11/dfdffffffdg170/dfdg41/ddg14/dddfff5df5g13/"]

/-- Packed bitset 28 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask28 : Nat := sunMask% [
  "g120/bf3f7f7f7g15/7f3fff7fffffff7f5g25/7g29/bbbfffffff7g73/bffbff7fff7fffffff3fff7g21/",
  "7f7g141/7dg12/7ffffddfff7fffff79g18/dfffbbg18/7g15/7f7ffffb7g13/bfff7fbffbffffffff7fff",
  "7f3fffff7fffdfdfff5g25/7ffd7fffffffbg17/9fff7fdfffdg15/3f7g22/bffff7ffff9g17/bg14/7fff",
  "fffffbg18/7f7fffff7g134/7ff7g13/7g47/7g11/77g43/bg20/dffddg29/df9ffdg14/bg23/dff9dg15/",
  "7f7g27/7fffff7fdg29/7g29/7fffffdg45/7dfff97f7g21/b9g15/3g16/d9fffffffbg29/dg16/7dfffdf",
  "9g16/bfdffff9ffffff7g26/d3f7fff7f5g19/3g17/bfffff7fffffdg23/9fbfffdg19/bfffffffffbg25/",
  "bg21/dg29/dfffffffbg23/bfffffffffddbg141/b33fffff7fffffffff7fffff9fbfdfff7fdfddffdg13/",
  "dbbfffbfbg21/53g16/df7fdg135/7ffffffdg17/ddg40/dg50/bbfbffbffbffdffdffffffffbff9ffffff",
  "ffbff9g15/bbffffff9fffffbffffffffbfffffd7g10/9b3g45/7fffff7f7fffff7f7g43/7fbg13/7fffff",
  "7g19/bg29/dffddg13/dfffdfdffddffffdg14/dg11/9dg148/7g29/ddfdg44/dg11/ddff7fdfff5g13/"]

/-- Packed bitset 29 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask29 : Nat := sunMask% [
  "g121/33f7f77ffffbbffffffdfff7f3fffffffff5f5f5g25/7fff5g14/bbfffffffffbb7ffff75f7g14/77",
  "37f155g15/3g11/bffddg13/dfdfdf9fd9dfdfffdfffffff37f37f7g17/b57f5g134/7f7g11/bg10/bfdff",
  "fffffff71g15/7f7g12/7ffffffff5ff5g15/37fff5g18/bbffbfffff9fffff7fff7f1f9fdfffffffdfff5",
  "g13/5f9b5fffffff7fff5g25/9fddffbfdfdg15/3bffdfffff9bffff7ff7ffbf7fffffffff3ff3g15/b9bf",
  "fffffff7g36/ddg27/bbffff7fff7fffbg28/77f7fffffff7fff7fffffff7g24/77f7g14/7ff7g13/7g35/",
  "7f7f7fffffff7g11/7g24/77g18/bff9g13/dg39/bfd9ffffffdg15/bfffffffff9fddg142/3bg32/5f9f7",
  "g14/3ffffdf99g15/3ff7g13/dfddg21/bfb7g33/bbg18/7ffffbfffbff7g10/b7g14/bbfffffff7g19/1f",
  "ffffdfffff7fff7f3g11/5fffdg13/7fff5f9fffdfdfff7fffffff7fff7g13/bfffffbg18/bbbfffd9ffff",
  "ffbffffffff7g13/337g13/77575fff9bdff3ff5ffffffff1dffffbbg35/7f7ffd5g11/dfffff5fdffffff",
  "fffdg16/b5f5fffdg15/79dfdf7bg12/7ffffbff5g14/33f7ff77ffffbffff7fff7f9f3fdfffffff5fffdg",
  "13/53bf5fbfbfff53ff5g13/7bbfffffffff9fffffff7f5g135/7f7g19/7g13/37g14/7ff77g64/3ff9fff",
  "ff9ffffffffdg16/dddg15/337fff99dg13/9ff15g13/9f1g27/7f3g29/3f7g43/7fbg10/b77fff7ff7g16",
  "/7fff7fffffffdg23/5dg22/ddff7ffdffffffff7f5g17/5ffffffdg148/dg20/7fff5g15/dfdg22/ddg15",
  "/d5ffffdf5g13/"]

/-- Packed bitset 30 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask30 : Nat := sunMask% [
  "g122/7f7f77g16/7f7g11/7f7g25/7g36/7ff7g19/3g17/bg11/bg41/3ff37f7g17/bf7f7g172/bg82/bff",
  "fbg11/7fffff3fbg27/7g11/7g35/bg19/3g33/bffbg15/bfbg80/7fff7g32/7g22/7g24/7ff7g17/7g13/",
  "7g35/7f7f7fffffff7g36/77g18/bffbg53/bg181/7g59/bbg18/7g76/bg30/7g10/b7g15/bfffffff7g35",
  "/7g35/7g11/7g11/7g38/bbg35/bg23/bg16/bfffffbbg91/7g25/7g21/7g14/bg16/7fff7fbg29/73ff7f",
  "ffffff73ff7g13/7bg156/7f7g19/7g13/37g14/7fff7g64/3ffbg49/33ffffbbg14/bff3g16/3g27/7f7g",
  "29/3f7g43/7fbg10/bf7ffffff7g293/7g58/7g20/"]

/-- Packed bitset 31 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask31 : Nat := sunMask% [
  "g122/7f7f77g18/7g11/7g27/7g36/77f7g119/7g148/bg10/bg12/bg202/7g63/7g108/7ff7g11/7g32/7",
  "ff7g17/7g49/7f7f7fffffff7g36/77g18/bg56/bg181/7g59/bbg18/7g118/bg159/bbbffffbg29/33g14",
  "/7777ffffbbfff7ff7ffffffff3fffffbbg91/7g25/7g21/7g14/bg11/bg40/77ff7fffffff77ff7g13/7g",
  "159/7g19/7g13/77g14/7fff7g187/7f3g29/3g45/7g13/7ffff7ff7g16/7g35/7g41/7g17/7g260/"]

/-- Packed bitset 32 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask32 : Nat := sunMask% [
  "g121/77f7f77g18/7g11/7g27/7g31/7ffff77g17/737g19/3g11/bg23/bffbg20/7g170/bg10/bg12/bg2",
  "02/3bffffffffbbffff7ff7g14/bff3g17/bffffffff7g65/bfffff7fff7fffbg28/7ff7g19/7g24/7g17/",
  "7ff7g13/7g35/7f7f7fffffff7g36/77g78/bg178/7g52/7ffffffbbg15/3ff7g38/bfbg63/bg13/bg159/",
  "bbbffffbg29/33g15/777ffffbbfff3g11/3fffffbbg91/7g19/7fffff7g36/33g10/bffff7fffffff3g27",
  "/77ffffffbfff77g16/7g11/bg147/7g19/7g13/77g14/7ff77g187/7f3g29/3g45/7fbg10/b7ffff7g19/",
  "7g35/7g41/7g17/7g260/"]

/-- Packed bitset 33 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask33 : Nat := sunMask% [
  "g121/77f7f77g18/7g11/7f7g25/7g36/77g39/3g35/bffbg14/3ff37f7g17/bf7g136/7f7g22/bg11/7bg",
  "15/7f7g40/77fff7g18/bfffffffffbg11/bfbg29/bbg38/bfffffbg19/3bffffffffbbg22/bffbg17/bg7",
  "4/bfffff7fff7g32/7ff7g19/7g24/7g17/7ff7g13/7g35/7f7f7fffffff7g11/7g24/77g18/bg56/bg35/",
  "bg145/3bg34/bf7g14/7ffffffbbg15/3ff7g40/bg35/bg23/bg17/bg16/bg142/bbbffffbg29/3b7g13/7",
  "777ffffbbfff3g11/3fffffbbg154/bbg10/bffff7fffffff3g27/77bfffbfbfff73g16/7bg10/bg147/7g",
  "19/7g13/7g15/7ff77g64/3ffffffffbg65/bffbg14/bf7g27/7f3g29/3g45/7fbg10/bf7g23/7g63/7g31",
  "/7g180/7g58/7g20/"]

/-- Packed bitset 34 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask34 : Nat := sunMask% [
  "ffffffffbg11/bfffbfbg60/bg14/bffbg15/33fff73fffffbffffffbfffff3fffffffff7fff7g25/7g11/",
  "73ff7ffbg11/b3ffff37g17/737g19/7g14/7g20/bffbff7ff37fffffff3ff37f7g17/bffbg15/7f7fff7f",
  "3fffffbfffff3g17/bg17/bffffffff7ff7ffffffff77f7fffff3g17/bg15/777fff7b3g16/bg12/3g39/7",
  "f37fffbbg10/77fff7fbg136/3bff7ff7ffbbffff3fb3ffbf7fffffffff3ff3g17/bffffffff7bfbg26/bf",
  "77g27/bbfffbbffff7g37/bg39/bfbffff7g17/7ff7g13/7ff7g44/7ff77g13/77f7g15/77g18/bffffbbg",
  "50/bffbg22/bbffffffffbffffffffbg135/33bg32/7fff7g15/bfffffbbg15/3ff7f77g12/bffff37bg15",
  "/bfbffffffffbffffffffbffbfbg29/bfffbffbfffbfbffffffffbbfbg15/bbfffbg23/7ff7ffbffbff3ff",
  "3ff3g11/3ff3g20/bg20/7g17/7g21/bbbfffbbbfffffbffffffff7f3g12/37g21/bbff7373ffffffff73f",
  "7fffbbbfffffffffbg143/33g10/bffff3fbfffff3fffffffff7g19/bfffbfbfff737g15/73bfffffffffb",
  "bg146/7g19/7g42/7g17/7f7g35/37fffffffbffbffbffbg56/bffbg14/bf7g27/7f37g26/bg47/77bffff",
  "fffffbb77fff77g16/3f7fffff7g29/7g27/3f7fffffffff7f7fffbg11/bf7g141/bbg10/bfbg20/3fff7g",
  "16/bffffbg15/3bfbfffbbbfffffffffbbfffbg17/"]

/-- Packed bitset 35 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask35 : Nat := sunMask% [
  "g121/33fff77fffffbffffffbfffff3g13/7g25/7g30/bbffff77g18/bg20/7g35/bffbg14/3ff37f7g17/",
  "bg138/7f7g22/bg12/bg39/7ff7g15/77fff7g138/3bffffffffbbffffbfb3ffbf7fffffffffbffbg17/bf",
  "fffffff7g31/7g33/bfffff7g84/7g17/7ff7g13/7g47/7g36/77g18/bg56/bffbg22/bfffffffffbg145/",
  "3bg36/7g21/bbg15/3ff7g20/37g18/bffffffffbffffffffbg38/bffbg14/bffbg16/bfffbg23/7fffffb",
  "fffff3fffffbg11/bg23/bg60/bbbffffbffffffbg23/b7g21/bbfff3g11/3fffffbbg10/bg143/33g10/b",
  "ffff3fbg39/bfbfff7bg16/73g10/bg167/7g98/3ffffffffbfffffbffbg56/bffbg14/bf7g27/7f3g75/7",
  "fbg10/bf7g23/7g63/7g31/7g180/7g79/"]

/-- Packed bitset 36 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask36 : Nat := sunMask% [
  "g126/7g19/7g71/7g24/bg20/7g35/bffbg20/7g17/bg24/7fbfffffbfffff3g17/bg17/bg20/77f7fffff",
  "bg58/bg12/bg46/bbg164/bbffff3ff3ffbf7fffffffff3ff3g58/7g29/bfffbfffff7g119/7g109/bbg53",
  "/bg178/bbg58/bbg34/bg22/bfbffffffffbffffffffbg45/bg10/bffbg50/bffbff3ff3ff3g11/3ff3g20",
  "/bg20/7g17/7g21/bbbfffbbg30/37g21/bbfff3g11/7fffffbbbg153/bbg10/bffff3fbfffff3ffffffff",
  "f7g23/bfbg21/7bbfffffffffbg167/7g374/7g41/7g17/7g176/7fff7g79/"]

/-- Packed bitset 37 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask37 : Nat := sunMask% [
  "g126/7g137/7g14/7g20/bffbg20/7g42/7f7g11/3g35/bg20/7ff7fffffbg39/7f7g16/bg12/3g41/3fff",
  "fbbg158/7ff7ffbbffff3ff3ffbg11/3ff3g27/bg64/bbg124/7g65/77f7g95/bg232/bfffffbbg34/bfff",
  "fbg28/bffffffffbffbg42/bg10/bffbg50/bfffff3ff3ffbg11/3ff3g20/bg20/7g77/bg22/bbfff3g13/",
  "7fffbbbg165/bffff7g41/bfbg21/7bbfffffffffbg284/bg227/7g29/7g27/3g13/7g194/3fff7g37/3ff",
  "bfffbbbfffffffffbbfffbg17/"]

/-- Packed bitset 38 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask38 : Nat := sunMask% [
  "g20/bfffbfbg75/bg19/bfff7bfffffbffffffbfffff3fffffffff7g41/7g18/bbffffbg19/bg56/bffbff",
  "fffbffffffffbg23/bg144/7f3g16/bg12/bg41/37ffffbg17/bg140/7ff7ffbbffffbfb3ffbf7ffffffff",
  "f3ffbg17/bfffffffffbfbg57/bbg47/bg39/bfbg39/7g51/7g52/bffffbbg50/bffbg32/bffffffffbg13",
  "6/bbg58/bbg18/7g15/bffffbfbg17/bffffffffbffffffffbffbg35/bffbfffbfbffffffffbffbg15/bg3",
  "1/7ffbfffffbff3ffbg11/bffbg20/bg20/7g40/bbfffbbg17/3g12/b7g21/bbfff3g17/bfbfffffffffbg",
  "144/bg10/bffff3fbg39/bfbfffff7g15/7bg10/bbg227/7g37/bffffffffbfffffbffbg56/bffbg167/7g",
  "57/3g185/bg22/3fff7g37/3ffbfffbfbfffffffffbbfffbg17/"]

/-- Packed bitset 39 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask39 : Nat := sunMask% [
  "ffffffffdfdfdfdfffffbfff9f9ddg31/dfddffffddffffffffdffdg20/9ffdg14/733fff7f1fdf335fffb",
  "f9fdffb3fffffffffdfff5g25/7fffdfffffff13dg15/9b9g24/bffffffff9fd9g23/9dg13/dfdfff9fd9d",
  "fdfd9dfffffffbffbg20/9g138/7fffffff9fff7ffffffff5ffffddg10/9g15/dfffffffbg15/5f95fffff",
  "dg10/bfffffbg14/7fff7f3fbbffffdbff7fbf7f3fbfffffffffdfff5g15/bbffffffff5f9d5fffffff9fd",
  "9dg13/9fd9ff9fdbg16/3b7fffffff935fffbf9fffb95bffffffff99fbg14/d9fbffffffffd3fb7fffffff",
  "f1fbffd3g12/7fffdfdg27/3g23/bbg17/bbbffbfbbg32/bfbbffbffbg14/777f7fffffff777fff7g47/7f",
  "ff7fffffff77ff7g21/7g17/bbffbfbfdfffffffffdfffbf9ddg27/dfff9fd9dfff9fdfffffffbfd9dfdg1",
  "1/9fd9ffdff9g16/3f7fffffffff7fffff9fdg17/dg15/dfffff9fffff9fdfffffffffdg17/3fffff7g51/",
  "d9ff7g14/bfbff9f9bffdf9fffffffff11df7f57g10/99dbffbf7bg15/bfbffffffff9f5dffff9fff995bd",
  "g26/99bff9ff9dfd9195fffffff9fd95fdfffdfffffffb91fff9f59g20/7fffff1fdbff3fffffbf9bfffff",
  "fff9g23/9fbfffdf9bg26/9ffbff9fdbg15/bbbffbf9fdf337bffffffff9f9g10/9fb5g13/dddfff9f9bdf",
  "733b7fffffff11dffffbffdfffffff999bg140/733fffbf1fdff37fff3f9fdfdfffdfffffffddffdg13/d9",
  "9fff9f9fff5f5fdg13/53g10/991g141/73ff7fffffdf737fffffffdf7df9dg26/9fbfffffffff1d9fffff",
  "ffffdd9dff3ffdffffffff9ffffff5g18/bfffffdff9fd9ffbfdfffbfd9ffffffffbff9g22/ddfffffbfff",
  "fffff9fd9ffdg11/9f5g23/7f7f3f3fffbbg10/7b3g40/bbg15/7bg10/bbffffbf7g15/73ff7f3ffdfffff",
  "fff3fffff3bg10/9ffd5g13/d9ffff9ffddff3fd5g13/5fffdfffffff99fdff9ffdg135/bbfffffffff737",
  "bffffffff9d99dfffffff9df95g28/d5fffffff1bf95fdbffdfffffffd999ff9fdg15/"]

/-- Packed bitset 40 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask40 : Nat := sunMask% [
  "g122/7fff7f5g11/dfffff7g13/5g25/7g11/dfdg15/bbg82/bffbg185/dg12/7ffffdg11/9g23/bg15/df",
  "f7g22/bg18/7fbg11/7fff7f3g11/dfffdg25/5ffd7fffffffdffddg39/3bg22/7bfffffffff9g17/bg11/",
  "7ff7ffffffffdg18/7g57/bbg17/bffffbffbg32/bg24/7ff7g13/7g47/7fff7fffffff7g44/bg16/dffff",
  "ffdg28/dfff9fdddfffdg11/dfdg13/9fdffffff9g16/7f7g35/dg27/dg29/7g58/9ff7g14/bffffff9bg1",
  "4/dddf7g13/d9ffffff7bg29/dffffdg35/9ffffff9fffdf97fffffffffdddg14/d1fffff7g39/bg11/dg2",
  "3/9fbfffdf9g27/bg47/dg29/dfdfffffdg15/dddg15/dddg142/33fffbf1fffffffff7fdfffdg29/db9ff",
  "f9f9g21/53g11/9g146/7g22/9g40/dg11/dddg21/7g18/bfffffdfffffdg11/9g11/9g22/ddg17/dg16/5",
  "g23/7f7g19/7fbg41/bg15/7bg35/7ffff3ffdffffffff7g17/9ffddg13/dbffff9ffddffffdg14/5g11/9",
  "9g178/ddfdg38/dffddfdg11/ddffffdg17/"]

/-- Packed bitset 41 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask41 : Nat := sunMask% [
  "ffffffffdfffdg11/df9g33/dfdg42/dg15/33fff7g13/dfffff3g13/5g25/7g11/bbg16/bbbg81/bffbff",
  "fffbffffffffbffbg20/bg138/7fffffffdg29/9g39/5ff5g22/bg18/7g13/7fff7f3fbfffffffffdfff5g",
  "15/bfffffffff5ffd7fffffffbg17/9fddffbfdg17/3bffffffffdfffffffdfffff5fffffffffb9fbg15/b",
  "fbffffffffdg12/9fbg16/7fffffdg70/bbg39/bfbfffbg18/77f7g13/7g47/7g11/7g25/7g18/bg16/dg3",
  "9/bfddg16/dfdg13/9fddfffffbg171/9ff7g14/bffffdf9bg15/1ff7g13/dddfffff7bg17/bg11/dffffd",
  "g35/bbfffff9fffff9g10/d9dg14/d9g27/7fffffdfffff7fffffbg11/9g23/9fffffdg54/bbbffff9g28/",
  "bfb7g21/9bdf77fbffffffff71dffffbg11/9g143/33fffffdfffffffff7fdg15/ddg17/bbfff9f9fff5g1",
  "7/73g10/99g166/7g79/7g18/bffffffffdffdg23/dg22/ddg14/9ff9g14/9f5g27/7g77/7g12/bg23/7ff",
  "fffffdg29/ddg22/ddff7fdg27/dfdfffffdg171/dff5g40/ddg15/ddffffdg15/"]

/-- Packed bitset 42 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask42 : Nat := sunMask% [
  "g20/bfffbfbg95/3fff7fffffb3ffffbfbfffff3g39/7g11/3g17/bbbg24/bg56/bffbfffffbffffffffbg",
  "23/bg146/bfff7g25/bg41/b7g22/bg18/7g13/7fff7f3g15/7g25/7fff7fffffffbg43/7g10/bffffffbf",
  "ffff7g28/bfbfffffffffbfbg11/bg93/bbg39/bfbfffbg19/7f7g13/7g47/7fff7g52/bg56/bffbg32/bf",
  "fbfffffbg189/bffffffbbg18/7g16/bfffffbg17/bffffffffbg11/bg30/bfbffbffbfffbfbg27/bffffb",
  "ffbg26/bfffffbfffffbg11/bg23/bg38/bg22/bbffffbg17/bg12/b7g21/bbff7bfbffffffff7ffffffbg",
  "11/bg144/3g10/3ffff3fbg34/bbfffbfbfff7f7g15/73g10/bbg155/7g10/7g60/7g37/bffffffffbffff",
  "fbg59/bffbg40/7f7f7f3fffbbg70/7g11/bg265/bg10/bg22/bfff7g37/3ffbfffbg11/bbfffbg17/"]

/-- Packed bitset 43 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask43 : Nat := sunMask% [
  "g12/dfffffffbfffdffdg32/dfddg14/dffdg38/7f7fff7ffffff7ffffbfdfdffb7g13/dg25/7g11/dfdg1",
  "5/dbdg36/dg23/bg20/bfd9g185/9g17/dg11/9g23/bg17/d7fffffdg16/bg14/7fffff3g11/7fff7f3g11",
  "/dfffdg25/5ffdffffffffdfffdg39/7g10/7ffffffbffff97bg27/bfbfffffffff7fbg86/bg18/bbfffbf",
  "bg33/bfbg21/7g17/7g47/7g11/7g44/bg16/dfffbfbdg32/9fddg16/dddg13/9fdg181/7g14/bfbffbfbb",
  "ffffbfffffffff7fff7g13/bbfffffffbg29/dffffbg34/bfbfffffdffd9f9g11/ddfdfffdfffffffb9bff",
  "ffffbg26/dfffffbfffffbffbffffffffdg23/9fbfffdfdg75/dg15/5g21/dg15/7fffffffffdfffffffdd",
  "dg141/7f3fffbf9fffffffff3f9g34/bffff9f9g21/53g11/99g154/7g11/df9g27/bfbfffffffff9d9g10",
  "/ddfffbg37/bg11/dg11/9g11/9g29/bg10/ddg40/7g21/7b3g40/bbg15/7bg10/bg32/dg15/bg13/dg23/",
  "dfffffdg27/dg144/bg10/7g10/9db9ffffffff9ff95g43/dbffdfffffffdbbg21/"]

/-- Packed bitset 44 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask44 : Nat := sunMask% [
  "1b1151ffffff911751359151g12/11515199f9dd733373bffbfbddddfd511151ffffff9f195bfffffff135",
  "55b999f99bb9fd575ff53bf37ffb11f1fffffff315fffd99d9g13/151d5g14/bfffff99f9ff19d5fffffff",
  "f11d1fffffff119d5f999f9fb9dfff33ff3f9f1dfbbdbffffffffb9ddf9bdd9f9g12/b9d9f9b9f9f9bbfbf",
  "bbbfbfbb9d9f9b9d9f9ffffffbfddf9bbfbfff9d9fdb9d9f9bbd9fdfddffdbbg126/11d1fffffff51553fd",
  "99d9g13/75171f59151f73373ffbbfbfd99f9fd9fd9fffffffff151fff151f51155fd99ffff99fff5dff5f",
  "5f15f1bf151ffffffb1575135d151g12/155151315b51337bf3bbfbfbffffff115151ffffff9fd9d9f3ff5",
  "fffffff99d9f9fbd9fd135ff131ff5f5f75ddffffff9115f93591g14/39f1d9f511d9ffffffbbbbfbfffff",
  "f11f1d9ffffffff19d955f9db1f11dd99dbf99f99fd115ff9f5f1df3b3373g30/3373733333733f3f73fbb",
  "bfbffffff333373ffffffff3f73f3f7f3333377bfbbfbbbbbff333ff33ff37f1b1951ffffff9f1f5135995",
  "1g18/111971ffffffbbbbfbf99bf911f951g12/19f9515f1955ffffff9b9dfd111ff151f9ff9f1159fffff",
  "fd11551f5d5f7g18/11155133337fbbbbfbb9d9g14/7f5555ffffff11115f9999fbfbdbffb37ff351f35g1",
  "21/1b1159fffffff11559359159g12/99d9d9ffffff3f737bbbbbfb999bf9131159ffffff1f115b55f5dd1",
  "5115d9f99f99bd9fdg12/9bf9d9ffffff99fdf9bdf9f9g19/9f9dfbbfbfbfbfbfb99f9f999f9f9ffffff9f",
  "f9dbdffdddffffffb9f9f99ff9fd9dfff9ddfdffff5d5fffffff9115f13df3f7g12/1151f9111151333373",
  "bbbbffbbbffb999fd9ffffffff5557f5fd55111955f999f9dfddfd111ff511f1ff5b115g31/51515f51315",
  "f73337ffbbbffd999ff51115fffffff5f11ff51f15fd999dfd999fffbb9ff511fff51f15ffb9ff9ffffffd",
  "dfff9fd9ff9g12/d9dff9d99ff9fbbffbfbbffbd9fff9dddfffffffffdf9ffdd9fff9d99ffdd99ffbdb9ff",
  "dd99ff9fbffff1b1f51ffffff911551359151g12/1153d11119513b337bbbbbff9999f9191151ffffff5f5",
  "55d11f3d11511579b9ff9ffffff111ff311f97ffb1f53fffffff11551f7b151g13/55151fffffffbbbfbfb",
  "bffbf999f9f19151g15/151f3f155fd99f9fb99fdf55ff5fdf9df1ff1f1ffffffd11ff13591f5g18/5113f",
  "1f333f3bbfbfb9999f99999f9ffffff1f51f111f1f1g12/9f9bfd151ff955f7ff5ff555ffffffdf55557fd",
  "555g12/dfddfd5f5775g12/dfddfd5ff555ffffffdfddfd5fff555f5575g14/dffd5ff55f1b1151ffffff9",
  "13f51g18/1151d111f159bbbbfbffffff9db9f9151159ffffff5f555531f155111f55bb99ff9b9dfd515ff",
  "911f55ffb11d1fffffff155d13595d1g12/1351d93111d133f3f3ffffffd999f911f3dfffffff5f11f199f",
  "bdff131d59d99ffffb9fd111ff1d1f1df1b31dfffffff9135df37b3g14/1179df5575df733fffbbbbff99b",
  "9ff3333ffffffff1f31df11f1df1131df99b9ffffffff113fff13f1dffb1551ffffff9115f135b151g12/1",
  "151531911513f3373bbbbfb9f9g15/3fb37311f9511111559b99ff9b9ffd111ff151f15f"]

/-- Packed bitset 45 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask45 : Nat := sunMask% [
  "1b1151ffffff911751359151g12/11515199f9dd733373bffbfbddddfd511151ffffff1f195bfffffff135",
  "55b999f99bb9fd575ff53bf37ffb11f1fffffff315fffd99d9g13/151d5g14/bfffff99f9ff19d5fffffff",
  "f11d1fffffff119d5f999f9fb9dfff33ff3f9f1dfbbdbffffffffb9ddf9bdd9f9g12/b9d9f9b9f9f9bbfbf",
  "bbbfbfbb9d9f9b9d9f9ffffffbfddf9bbfbfff9d9fdb9d9f9bbd9fdfddffdbbg126/11d1fffffff51553fd",
  "99d9g13/75171f59151f73373ffbbfbfd99f9fd9fd9fffffffff151fff151f51155fd99ffff99fff5dff5f",
  "5f15f1bf151ffffffb1575135d151g12/155151315b51337bf3bbfbfbffffff115151ffffff9fd9d9f3ff5",
  "fffffff99d9f9fbd9fd135ff131ff5f5f75ddffffff9115f93591g14/31f1d9f511d9ffffffbbbbfbfffff",
  "f11f1d9ffffffff19d955f9db1f11dd99dbf99f99fd115ff9f5f1df3b3373g30/3373733333733f3f73fbb",
  "bfbffffff333373ffffffff3f73f3f7f3333377bfbbfbbbbbff333ff33ff37f1b1951ffffff9f1f5135995",
  "1g18/111971ffffffbbbbfbf99bf911f951g12/11f9515f1955ffffff9b9dfd111ff151f9ff1f1159fffff",
  "fd1155175d5f7g18/11155133337fbbbbfbb9d9g14/7f5555ffffff11115f9999fbfbdbff337ff351f35g1",
  "21/1b1159fffffff11559359159g12/99d9d9ffffff3f737bbbbbfb999bf9131159ffffff1f115b55f5dd1",
  "5115d9f99f99bd9fdg12/9bf9d9ffffff99fdf9bdf9f9g19/9f9dfbbfbfbfbfbfb99f9f999f9f9ffffff9f",
  "f9dbdffdddffffffb9f9f99ff9fd9dfff9ddfdffff5d5fffffff9115f135f3f7g12/1151f9111151333373",
  "bbbbffbbbffb999fd9ffffffff5557f5fd55111955f999f9dfddfd111ff511f1ff5b115g31/51515f51315",
  "f73337ffbbbffd999ff51115fffffff5f11ff51f15fd999dfd999fffbb9ff511fff51f15ffb9ff9ffffffd",
  "dfff9fd9ff9g12/d9dff9d99ff9fbbffbfbbffbd9fff9dddfffffffffdf9ffdd9fff9d99ffdd99ffbdb9ff",
  "dd99ff9fbffff1b1f51ffffff911551359151g12/1153d111195133337bbbbbff9999f9111151ffffff5f5",
  "55d11f3d11511579b9ff9ffffff111ff311f97ffb1f53fffffff11551f7b151g13/55151fffffffbbbfbfb",
  "bffbf999f9f19151g15/151f3f155fd99f9fb99fdf55ff5fdf9df1ff1f1ffffffd11ff13591f5g18/5113f",
  "1f333f3bbfbfb9999f99999f9ffffff1f51f111f1f1g12/9f9bfd151ff955f7ff5ff555ffffffdf55557fd",
  "555g12/dfddfd5f5775g12/dfddfd5ff555ffffffdfddfd5fff555f5575g14/dffd5ff55f1b1151ffffff9",
  "13f51g18/1151d111f159bbbbfbffffff9db9f9151159ffffff5f555531f155111f55bb99ff9b9dfd515ff",
  "911f55ffb11d1fffffff155d13595d1g12/1351d93111d133f3f3ffffffd999f911f3dfffffff5f11f199f",
  "bdff131d59d99ffffb9fd111ff151f1df1b31dfffffff9135df37b3g14/1179df5575df733fffbbbbff99b",
  "9ff3333ffffffff1f31df11f1df1131df99b9ffffffff113fff13f1dffb1551ffffff9115f135b151g12/1",
  "151531111513f3373bbbbfb9f9g15/3fb37311f9511111559b99ff9b9ffd111ff151f15f"]

/-- Packed bitset 46 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask46 : Nat := sunMask% [
  "fffbffffffffd9ffffff9ddg13/9ffbfffffffffbbbffbffbffdfddfff999ffffffff9ff9fffffffffbbg1",
  "5/dfffffbbfbffff3bfffffffff37dffff9ddg16/ddg27/19dfffffffff5ddffffffff77ffffb99fffbbff",
  "ff33ffffff9fffffbffffffffbffdg23/9ffffffffbffbffbffbffbfd9ffffd9ffffffffbg14/bffbfd9ff",
  "bfffffffdg132/bfffffffff7fffffffddg16/9g11/b7ffffbfffffbg17/95ffffddff7ff7ffdf9fffffbf",
  "ff5fffffffbff7fff7fffffffb1ffff7fff7g13/5ffddfffffff33fffffbg10/51dd5fffffff9fdddfffff",
  "5g14/bffff13dfff7dffffff7g10/17fffff9g34/bg11/3g12/dffff5ffffffbg16/35ffff5g40/3fff7ff",
  "fffff3fbffffbbbg32/b3fb7fbfbbffbbfbff33ffff3ffbff7f3f7fffffff9f7fff3fbf7g33/bfffff9fff",
  "55fd5g13/7fff7f7fbf7fffffffbfbfffffffff55fdg255/bfdff3fbf7g13/bff9ffffffff3f7fffbbbbff",
  "9f9bff5f1dffffffff1f597f57fdff377bffffffffbbfbg17/bfffffffffdfdffbg36/bfbffdffdffd9f9g",
  "11/ddfdffddfffffffb9ffffbffbfffdffffddfdg14/917dffbg20/bg11/bffffffffbfbfffd9g12/5ffff",
  "ffdfff73bfffb9bffffffff911ffff1f9ffffbbg35/b5fffffff733bfffbbbffdf9bff7bbb7fffffff7f7b",
  "ff51ff5ffbbbffd99bfffbbfff513fff51fbg122/7f3g10/17fff3f9g27/3b7fffbbbfff9f9fff5b1g15/1",
  "1ffff37ffff9b9fffffffffd7ffff11g136/d17fff7f9dg27/3bbfffbfbffffffffd9d9ffffffffdfd9fff",
  "9fdg16/bbff551ffff5ffffffff7fffffffdf7dffffddg14/dffdg26/dffdffffffffdfddffffff7g21/df",
  "ffdffdffff7f7fffffff91g22/5fffdfffffffbbbg12/dffd51f5g13/31ff5f337f7fbfddffbbbfff515g1",
  "1/3bfffffffff57fffff9g18/9dffffffff7fbg10/99fff9fbdfffffffff7ffff9ffdffb3bfffdb9ffffbb",
  "fff11ffff5fdg134/d17dff3fff5g13/1ff95fffffffbf3b7fbffbg20/bffbff99fddfbbbbff9bb9ffbfbf",
  "ffffffffd1f9ff"]

/-- Packed bitset 47 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask47 : Nat := sunMask% [
  "g13/bg48/ddfffdddg11/dg40/7g10/3fdffffdfdg16/ddg28/9dg26/bdg18/dfffffbg11/dg23/9g22/d9",
  "ffffdg193/dg16/9g23/bg17/97fffffdffffffffdfffffffbg14/7g12/5ffff7fff7g13/dffddg14/bg10",
  "/51fd5fffffffdffddg31/7dffffff7g10/1ffffffbg34/bg29/5g29/5g40/7g18/bbg57/7fffff7g17/7g",
  "47/7ffddg13/7g29/5g263/7fff7g16/bg15/bbbffffbbffff3g13/7f77g19/bg17/bfffffffffdfdg39/b",
  "fbfffffdffd9f9g11/ddfdfffdffffffff9fffffffbg27/bg48/bfffdbg12/5g16/bg17/7fdg42/5g21/df",
  "ff7fff7fffffff7f7fff75ffdfffffffdddg15/5dg124/7f3g10/bffff7f9g34/bffffff9fffdfdg15/d3g",
  "11/b9g15/57g137/5g41/bfbfffffffff9d9g10/d9fff9g18/bbfffffffff5g43/dg40/ddg35/dg15/bg54",
  "/bg16/bg18/bg54/dg23/dg33/dg17/5fdg135/3ffffffffdg13/7ffd5g44/9ffdffffffffbbfffffbg10/",
  "5fdff"]

/-- Packed bitset 48 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask48 : Nat := sunMask% [
  "fffbg16/bg33/bffbg20/bg43/3g10/3ffffffbg59/7g16/bbffffbg19/bffffffffbg41/bfffffbffbfff",
  "ffbffffffffbg23/bg150/7g25/bg41/b7g22/bg136/7g10/3ffffffbg34/bg11/3g17/7g89/bbg39/bfbf",
  "ffbg21/7g13/7g47/7fff7g13/7g314/bg15/bbfffffbbff7f3fffffffff7fff7f77g17/bfbg17/bg14/bg",
  "36/bfbfffffffffbfbg26/bbffffbffbg26/b3ffffbg20/bg20/bfbffffbg12/7g16/bfbg22/bbg35/b7g1",
  "4/bbfffffbbfffbbg11/7ffff3g11/bg142/7f3g10/bffff7g35/bbffffbfbfff7b3g15/7bg10/bbbg154/",
  "7ffff7g408/bg185/bg22/7fff7g13/bg23/bffbfffbg11/bbbffbg17/"]

/-- Packed bitset 49 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask49 : Nat := sunMask% [
  "fffbg17/dg28/bbfffffbffffddg53/bffff3g10/3g26/dg56/b9dfffbbfffff3ffffffdfffffbg47/bg10",
  "/d9g34/d9g10/dg150/ddg16/bg11/bfffffbg23/9fffffdg11/dfffffbg136/7g10/3g41/bg29/7g24/5g",
  "59/bffffbbg41/bffffbg72/bfffff9g41/bg12/dg264/7g16/bg15/bbbffff9bg16/5dfff7g17/bfbg17/",
  "bg51/bfbg23/dfffffdfffffffffbfffffffbg11/dg15/3g48/bg17/5g16/b9g11/1ffff3g44/5g21/dg17",
  "/7ffff7g156/3g10/bg41/bffffffbg22/bg11/bbg16/bg137/7fffffffdg59/dfffffdg22/5ffff7g25/d",
  "g95/dg125/bg35/bg45/bg13/9fffffbfffffffff7fdg242/"]

/-- Packed bitset 50 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask50 : Nat := sunMask% [
  "g62/ddg17/dg10/bg29/7bfffffffff77g82/bdg10/37ffffff9fffffbg35/bg17/bfffffbg34/dg144/bg",
  "35/bg17/bfffffbg17/9fffffdfffffffffdfffffffbfff5fffffffbg24/7g58/ddg26/7dffffdffffff7g",
  "10/7g41/bg29/5ffffffbg16/3fffffdg59/bbg52/bg12/bg11/7g41/bg35/bg11/bg12/dg264/7g16/bg1",
  "5/bbbffffbbg16/7b7ff7fffffffbg11/bg17/bg51/bfbfffffdg17/dfffffdfffffffff9fffffffbfffdg",
  "24/7g47/bg17/5g11/bffffb9g11/1ffff3g66/dg17/7ffff5ff7ffffffffddg16/dg126/3g52/bffffffb",
  "g22/3g12/bg10/7g143/77fffffdg60/dfffdfdg21/55ffff5g84/ddg35/dg125/bg10/7fffffdg18/bg23",
  "/dg27/bfbg15/9fffff5fdg242/"]

/-- Packed bitset 51 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask51 : Nat := sunMask% [
  "g18/bffbg17/bg10/bbffbg14/bffffffffbg23/bffbg27/3g66/7g16/bbffffbbfffff7g45/bg11/bffbf",
  "fbfffffbffbfffffbffffffffbfffffbffbffffffffbfffffbffbg147/7fffffffbg17/3g11/37fffbbg23",
  "/3fffffbg17/bg146/bbffff3ff3g14/3ff3g14/bbg11/bfbg14/7ffbffffffffbfffffbfbbffff7g57/bf",
  "bffffbbg39/bfbg39/3g35/bfbfffffffff7fff7g13/7g17/bfbfffff7g22/bg40/bbbfffbffbg32/bbbff",
  "ffbfbg147/3ffff7fff7g16/bg10/7bfffbbfffffbbff7f3g11/7fff77g12/bffffbfbg26/bfffffbffbg2",
  "9/bffffffffbffffffbfbg27/bg34/b3ffff3ff3g14/3ff3g11/bffffffffbffffffbg13/7g15/bg61/bff",
  "fffffff3b3fffbbfffffbbfff3bg11/73fffffbfffffffffbg12/7g142/bffff7g31/7fffbbbfffbfbfff7",
  "b3g15/3bg10/bg44/37g26/bfbfffbg11/7f77g16/3g15/bfbg99/7g24/7g262/bg25/7fffffffff3f7g15",
  "/3g13/7fffbg172/bg17/7fff7fffffff3f3b7fbfffffbfbg15/3ffbffbbfbfffffffffbbfffbbbg15/"]

/-- Packed bitset 52 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask52 : Nat := sunMask% [
  "g50/bbffbg23/bg23/bffbg27/3g66/7g16/bbffffbg67/bffbfffffbffbfffffbffffffffbg23/bg150/7",
  "g25/3g11/37g28/3g23/bg147/bg25/7g15/bg11/bfbg98/bfbffffbbg41/bg39/7g47/7fff7g13/7g95/b",
  "ffbg32/bffffffffbg184/7ffffbbfffffbbff7f3g15/77g12/bffffbfbg65/bffffffffbffffffbfbg27/",
  "bg34/b3ffffbg17/bffbg11/bffffffffbffffffbg29/bg61/bfffffffff3b3fffbbfffffbbfff3bg11/77",
  "g15/bg155/bffff7g31/7fffbbbfffbfbfff7b3g15/7bg10/bg44/77g26/bfbfffbg11/7f77g16/7g15/bf",
  "bg99/7g313/7g11/7g15/3g13/7g194/7fff7fffffff3f3b7fbg23/3ffbfffbg11/bbfffbg17/"]

/-- Packed bitset 53 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask53 : Nat := sunMask% [
  "g78/bg23/bffbg94/7g99/bffbg14/bg200/3g12/7g28/3fffffbg17/bg146/bbffff3ff3g14/3ff3g27/b",
  "g16/7g11/bg79/bg39/bfbg39/7g51/7g13/7g95/bffbg32/bffffffffbg184/7fffffbfffffbbg20/7g13",
  "/bffffbfbg26/bffffffffbg38/bffffffbg29/bg34/bbffff3ff3g14/3ff3g20/bffffffbg13/7g15/bg6",
  "1/bg10/bg11/bbfff3g12/77fffffbfffffffffbg155/bffff7g31/7fffffffffbfbg21/7g11/bg44/37g4",
  "4/7f77g16/7g15/bfbg413/7g27/3g13/7g194/7fff7fffffffbf3f7fffffffffbg15/3ffbfffffbffffff",
  "fffbbfffbg17/"]

/-- Packed bitset 54 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask54 : Nat := sunMask% [
  "g39/bg11/bffbg23/bg23/bffbg94/7g75/bg11/bffbffbfffffbffbg14/bfffffbg11/bffffffffbg173/",
  "3g11/37g28/bg23/bg309/bbg41/bg75/bg29/7g17/bg30/bg40/bbg40/bbfffffffbg147/bg37/bg10/bb",
  "ffffbg29/bffffbfbg35/bg38/bg36/bg34/bbg46/bffffffbg29/bg61/bg22/bbfffbbg11/73g15/bg155",
  "/bg36/7fffffffffbfbffffbg16/bg11/bg44/37g26/bfffffbg31/7g15/bfbg387/bg25/7fffffffff3f7",
  "g15/bg13/7g206/bffbffffffffbg17/bfffffbg13/bfffbbg16/"]

/-- Packed bitset 55 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask55 : Nat := sunMask% [
  "g39/bg11/bg17/bg35/bg27/bg66/7g16/bbffffbbfffff7g60/bg11/bg215/3g11/37ffffbg23/3g23/bg",
  "147/bg41/bg11/bg42/7g59/bffffbbg41/bg77/bg47/bfffff7g64/bfffffffbg33/bfffffffbg147/bff",
  "ffffff7g32/bbfffffbbffffbg16/7g12/bffffbfbg81/bfbg27/bg35/bg53/bg29/bg61/bfffffffff3b3",
  "g10/bbfffbbg11/73g15/bg155/bg41/bbfffffbffffbg17/bg55/77g32/bg31/7g15/bfbg99/7g24/7g26",
  "2/bg25/7fffffffff7f7g15/bg13/7fffbg205/bg33/bg12/bfffffbg15/"]

/-- Packed bitset 56 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask56 : Nat := sunMask% [
  "fffdddg11/bffff59g15/379fffffdfff37bfffbfbfffdfffff9fdg20/bfddg11/dfffffffff37ffffdfff",
  "ffffffbbg41/bfffffbffffffddfffffffff3g10/bbfddfffffdfbbfffff3ffbfff5dg22/bf9g17/9fbf9f",
  "9fffbfffffffffbfbg19/9fbfffffbfbfdfbf9fdfffbg139/dffffffffbffffff9d9g15/3f9ffb9ddfff37",
  "bffbbfbffffffffbfddfffffffff9f9fffdfbfffffffffdffffbbfffffffdf7f15g135/bg29/bg59/bffff",
  "f7g53/bffbfffffffbbffbffffffffbg16/3fffffbbfffffbg25/dfffffffffbffbffffd9g21/df9ffffff",
  "ffbg13/ddg16/7bffbg14/dff3ffdg19/bfffffff5g21/bg11/bfbfffffdg17/5g11/bfffbf9fffffbffff",
  "fffff3ff7g124/dddfffffffbbfffffff5g16/bfbfffffffff37ffbbbfbffffffffb9fdg13/7f7ffffbbdd",
  "ffbdfdfbfbfdg67/bfbfffbfffffffdg27/bf9g17/dg15/bbg35/3g10/bbffffbbg11/7g11/bffffbbg11/",
  "3ffff3g43/bfffbfbfff3f3fffffffffbfbfffbg12/73fffff77ffbfbfffbg17/bg137/bbffbfffffdg15/",
  "bfdfbfbfbfffffffbbbffffbbfffbfbg15/bfffbffbfffffbffdffffffffbffbfffbffffffdg16/37bg31/",
  "bbffbg10/ddg19/bfbddfffdfffbbbfdff7ffdfffffffffdg17/5g29/7g11/dg17/dfff7f5g22/7ffff7f7",
  "fffffdddg15/5ddg23/dg21/dfdg23/dg17/dfffddg124/dfdfffffffbfffffffffbg15/7f9ffbdf9f3f7f",
  "bg13/bg12/35fdfbfffffbbffdffbfffffbffdff7ff9f7f5g143/9dbg27/bfffbfffbg20/bffffbffffffb",
  "bdfffb9fffbbfffffbffbfff9df"]

/-- Packed bitset 57 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask57 : Nat := sunMask% [
  "fffddg34/37g10/3g11/dg53/37ffffdfffffffffbg42/bg46/bbfffff3fffffffdg52/bg11/bg35/dg161",
  "/9g17/3g11/3fffffbg23/9fffffdg11/dfffffbg244/7g133/dg51/bg31/7g21/bg22/bfffffffdg33/bf",
  "bfffffdg17/dg15/bfdfffffbg137/ddffffffffbffffffff5g16/bg11/7fffbbbg27/7f7g10/bdfffbfbg",
  "69/bfbg39/bg19/dg15/bg66/7g16/bbg11/3ffff3g43/bfffffffff3g13/bg16/73ffffff7ffffffffbg1",
  "7/bg137/bg41/bbg28/bg12/bg25/dg16/37g32/bg43/dfffbfbg35/dg41/dg17/dg28/7ffff7fffffffdg",
  "17/dg95/dg125/dfffffffffbg25/7fffffffff7f7g28/37fffbg12/bfffffbg10/7f5g144/dg75/bdffff",
  "bfffffbffffffddf"]

/-- Packed bitset 58 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask58 : Nat := sunMask% [
  "ffffdg17/5g16/37g10/3g11/dfffff9g53/dg76/7g84/9fffffbg11/bg35/dfffffbg156/dg16/3ffffb9",
  "dffff3g18/dg10/9fffffdg11/dfffffbg178/bg59/bg59/bg10/bbg41/bg25/dg40/dg10/bg13/dg17/7g",
  "74/bg11/bfffffffdg17/dg15/bfdfffffbg137/ddg17/5g16/bg11/bg16/bg29/bdfffbfbg83/dg27/bg8",
  "3/bfffffbg29/bg61/bfffbfbg21/bg20/7ffffffffbg209/bg56/dg17/7g32/bg14/dg28/dfffbfbg17/d",
  "g47/7g11/dg23/5g35/ddg17/dg220/dg35/7fffffdfff3f7g15/bg12/75g16/bfffffbg186/bg46/bffff",
  "bbg15/"]

/-- Packed bitset 59 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask59 : Nat := sunMask% [
  "ffffdg34/77g10/3g11/dg54/7ffffdg106/7fffffffdg46/9fffffbg11/bg35/dfffffbg173/7ffffb9ff",
  "fff3ffffbbg23/9g17/dffffbbg178/bg59/bg139/dg40/dg10/bg31/7g21/bg52/bg19/dg17/5g15/bfdf",
  "ffffbfffffffff3ff7g124/ddg17/5g28/3g35/7g10/bdfffbfbg75/bg35/bfdg70/3g10/bg35/bbg11/3f",
  "fff3g47/bfbg42/7ffffffffbg17/bg169/bg11/bfffffbg34/bg11/bg13/dg17/7g76/dfffbfbg65/7g11",
  "/dg17/dg28/7ffff7g247/dg35/7fffffdfffbg30/35g16/bfffffbg10/7g204/bg17/bfffffbfffffbfff",
  "ffffff"]

/-- Packed bitset 60 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask60 : Nat := sunMask% [
  "fffffdg34/7g18/bg34/ddg27/dg106/7ffffffddg24/9g17/bfbf9fbg13/bfbg19/9fffffffbfbfdfbfff",
  "dfffbg139/dg17/9g15/3fbffb9fffff3ffffbbfbg21/9f9fffffbfffffffffdffffbbg11/1g366/dg18/9",
  "g21/dfbffffffffbg31/7bffbg70/bg13/bfffffdg17/5g11/bfffbfdfffffbfffffffff3g127/dddg16/5",
  "g16/bfbfffffffffbg33/7f7ffffbbddffbdfffbfbg71/bfffbg35/bfdg112/bffffbbg11/3ffff3g84/77",
  "ffffff7g194/bg12/bg28/bfffbffbfffffbg11/bg31/7bg32/bffbg31/bfbfffffffffbbbffff7g60/7g1",
  "1/dg17/dg28/7ffff7f7g97/dg17/dfffdg125/dfdg17/bg15/7fbffbdfbg32/37fdfbfffffbbffdffbfff",
  "ffbffffffffbf7f7g144/dg36/bg32/bfdfffbdffffbfffffbffbfffddf"]

/-- Packed bitset 61 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask61 : Nat := sunMask% [
  "fffdf9ffffffff7g25/7fffffffffbffbfffffbffddg17/ddfffffffffbfddffbg11/5g11/7df9fffffff7",
  "7g22/3fbg22/bffbg26/9bddf99ffffbbffff33ffbf9f9dg40/bfbf9fbfbfbg11/bfbg16/dff9fbfffff9d",
  "ffdf9ddfdg143/9g31/7fbfbf7fffffffbfbfffbfbfdf9fdg15/9f9fffdfbfffffffdfdfffffbfff5fffdf",
  "5f9g124/7fdffffffff77g28/55fdffffffffbg24/5fdff5g11/bg11/1fffffdffdfff7ffbg37/b3ffbffb",
  "ffbfbbg23/7f7ffffffffbbg10/bg20/dfffffffff7f7g27/1f7bffffffffbffbfffff9g22/7bff9fddfff",
  "fffffbg257/7dddfffffff77f7g20/bfbfbg11/bfbbbfbfffffdg14/795bf7fdffffbbddfffffffbfbg17/",
  "ddg38/9fbdffffffffbfbfff9g19/9fffffdfffffffff9fdfffffbfffdg12/7fdfffffffff7g22/3fffff1",
  "g11/bffffffbg17/5f7ff7ff7ff99fdff99g11/1ffff1ffffffffdg32/7ff7g20/ddg17/7ffff7ff7ffdff",
  "dffdg17/dffdg62/9g18/dffff9fffff9fffff9dg10/bfffffbffffff7fd9fffffff7ff7g20/3fffbf3ff7",
  "bfbfffbfbbfffffbg22/bfffbffbfdfffbffdfffffff33g142/77g28/51bfbfbbbfbfbfbfff999f9g15/9f",
  "9f9fdg16/bbfff51ff9f5fffffffdfdg38/dg35/ddg10/dg20/dfffdg124/7df9ffffffff7g22/3fbfbfb1",
  "ffbg15/df9g14/1ff9fbfffffbbbfdffbfffffbffffbfff9f7fdg242/"]

/-- Packed bitset 62 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask62 : Nat := sunMask% [
  "g14/7g25/7fffffffffbg12/dg28/bfdg28/dfffffffff77g24/bg53/bfffbdg10/37ffffff9g41/bfffff",
  "ffffbg13/bg16/dg10/bdffffbdg180/bg11/bg11/bg17/bg23/bfff7fffffffbg135/7g68/dff7g23/7g6",
  "0/bg41/bg41/7f7g71/7fffbg11/bg294/bg40/795ff7fdfffffbg11/bg17/dg77/dfffffdg46/7g47/bg1",
  "7/5g11/9fffff9g11/1g49/7g21/dg17/7ffff7ff7fffffdg194/bg12/bg22/bffffffbg16/33g142/77g4",
  "8/dg17/dg27/77g89/ddg10/dg150/dg10/7g24/bg23/dg16/1ffffbfffffbbbffffbfffffbffffbffffff",
  "fdg242/"]

/-- Packed bitset 63 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask63 : Nat := sunMask% [
  "g14/7g25/7fffffffffbg12/dg28/bfdg15/7g11/7dfffffffff77g77/bfdffbbffffbbfffff3ffffffddg",
  "50/bg13/bg21/bfffffbfffffbfdg179/bg11/bfffffbfffffbg17/9fffffdg11/dfffffbfffffffff7fbg",
  "124/7g10/77g70/7g158/dfffffffff7g41/bg31/7fffbg11/bg268/77g24/bg15/bbbg22/7dfff7ffffff",
  "fbfffffffffbfbg69/bfbg23/9fffffdfffffffffbfdg34/7g47/bg17/7g11/bffffbbg11/3ffff3ffffff",
  "ffdg35/7g39/7fffffff7g153/7g52/bbfffffbg22/bffffffbfffffbg154/77g48/dg17/dg28/7ffff7ff",
  "fffffdg113/dg125/dg10/7g24/bg40/3ffffbfffffbbbffffbfffffbg10/7fdg242/"]

/-- Packed bitset 64 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask64 : Nat := sunMask% [
  "fffffdg34/7g12/bg38/bfddg14/7g12/dfdg92/bffffbbfffff3ffbfbfddg42/bfbfbfbg13/bfbg19/9fb",
  "fffffbfffdfbg147/dg33/bfbfffffffffbfbfffffffff9g17/9f9fffffbfffffffffdfffffbg11/9g126/",
  "dg41/dg38/7g158/dg42/bg40/7bffbg270/dddg33/bfbg38/7dfff7ffffffbbddfffffffbfbg60/dg14/b",
  "g35/bfdg100/7g11/bfffffbg11/3ffff7g84/7g202/bfffffbfffbg31/bfffbffbg17/bg192/dg17/dg28",
  "/7ffff7g117/dg129/dfdg33/bfffbbffbg32/3ff9fbfffffbbbfdffbfffffbffffffff9f7fdg242/"]

/-- Packed bitset 65 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask65 : Nat := sunMask% [
  "g14/7g25/7fffffffffbg41/bfddffbg11/7g12/dfffffffff77g50/bg37/bfffff77ffffff9g41/bfbfbf",
  "bfbg13/bfbg21/bg11/bg181/bfbf7fffffffbg11/9g17/9fdfffffbg15/bfff7fffffff9g135/7g32/dg3",
  "5/dff7g23/7g144/7f7g27/3f7bg17/bg22/7bffbfddg301/bfbfbg38/795ff7fffffffbfdfffffffbfbg1",
  "7/dg39/bfbdg14/bg19/9g15/bg36/7g47/bg17/7f7fffffffffbfdfffbg11/3g46/7ff7g39/7ffff7g95/",
  "bg23/bfffffbg65/bfffbfbfffffbg12/bg22/bfffbffbg17/bg142/77g30/bfffbbbfffffffffbb9g17/9",
  "g23/bfff73g252/dg10/7g22/3fbfffb3ffbg15/dfbg14/3ffdfbfffffbbbfdffbfffffbg12/dg242/"]

/-- Packed bitset 66 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask66 : Nat := sunMask% [
  "f3fef2fffffff33ffff5fcf4fffc08f10c4ffffc00fffcfbf9ac88f19c28f18cf2fffffff7ff2aff2e23f5",
  "fc21f18f20f98ff8fffeaef54e45f92cfff77ef6fffffff178a1f5dcccf1f880f55fcff1f890f158f3fbfa",
  "aafffffff1fcf2fffffff7ffa2fffffff95ca1f77aa2f9df8afffaaef17a80f9d8f8f32afffffffff9a8fa",
  "f54cf6g13/1f8f2f1f8f3f9f8faf589fff1c8f2g11/eff0ffaf10cf3f108f2f98ffaffaffef12af2f50ff2",
  "f72af2fffffff5fa20f55f55f5fb11f58a0ff5fb51f50ef3ffca88f58f28ff8af2fffffff7ff23ff0a00f5",
  "0e81f51b31fd9f88ffbaaef50a00f50af0f3faf2fffffff1fa20f5feccfffa00f5fefff3fa40f7fef7fdfe",
  "ccf9fa28f1fbf2fffffff7ff22ffff00f3fe01f1ff20f9ffaffffaaef1fa40f1fbfff37bfbfffffff12a28",
  "f54c44f3fc0ff1180ffdf880ff08f3fbafaaf3ea2af188f2fffffff7ff22ff2800fffffffff8b8fbff88ff",
  "aaaef33aaff108f0ff2af2fffffff1a822f56c64f1fa00fffffff1ff82f12ff3f9fc88f9a868f1a8ffffff",
  "fff7ff22ff28f1f56e45f12fa0ffeffefffffff3faf8f1a8f0g14/2a2ffffc4ff1f80ff10a1ff1fc0ff54c",
  "fff9888ff1a82ff18cfffffffff7ffffff088ffffffff1082ff98f9fffaaaff98b8fff3efff33af2ffffff",
  "ff38e0f55cc4f1f8c4g13/119f3ff98c8f598e9f1f8f2fffffff7ffe2ff5cc4f3bee3f518e0f99fd9ffbae",
  "ffffffff119f1g121/32efafffffff12c28fd4cccf1fc09f10c0ff1ff19f98cfbfbaeaef18c38f3aefbfff",
  "ffff7ff2aff0f08f10c49f3fc28fdaff8ffaeaef10e08f10cf8g19/57c4df1ff4df1784ff1f85bfffffff9",
  "bac9f9b869f1b8fbfffffff7ff6bff7849f13c49f9b8ebffffffffbafff17a49f138f9f33af2g13/54c46f",
  "3fb23f108fffffffff108f3fffffff1f8aaf18cfafffffff7fff3ff4cc6ff4c13f32a22f98f8affaaaef98",
  "f8affffffff2bf2ffffffff2b24ffff66fff908ff090fffffffff29fbfff988ff9939ff89f2g10/26ff0b0",
  "0ff1d41ff0960ff8f88ffebaeff0b04ff99f1g13/56c64fffffff5fdfff54f4ff5fc44fffffffdccccf5cc",
  "6cf7ccf6fffffff7ff6fff6ef6f54d45f54cedfdcfccffefeeff6e44f54cf4fbeefafffffffbe8a8ffffee",
  "f9f9b9f9e8aff9f8a9fdedfff9c8a8fdddfdf9c8fbg10/bbfffaaef9cca9f9c8a8ffcfa8g13/9c8fcf72ff",
  "2fffffff1ffa0f54fcff9ff80f50f8ff1ff80f10ff3f98f88f1ffa8f19g13/b3ffffd4f10ff1f10fa0f98f",
  "88ffafeef14fd4f14ff0f32afffffffff13820f55d7dfff888ff284ff5f910g19/188f2g10/22ff6c44f9a",
  "c89f1f8f0ff8f89ffaaaef55e44f108f9g13/52820f56c44f1f800ff391ff1f84ffff8f3f9a888f9a82ff1",
  "b9f3fffffff7ff22ff288ff9ac89f12a2ff9af99ffaaaef52a08f528f0f76ef6g19/7fc44f54ecffdfcf4f",
  "54cf7fdfcccf5ccecg13/7ff66ff4c54f76e67fd4c66ffffffffeefef54efcf55df5fbaafafffffffdafa8",
  "fffffff9fa88f9888ffffcccf988fff99999f988a8fdccfeg10/eefffffff98c8ffd88abfbafafffbbbff9",
  "da88fffffff3ebf2fffffff56fe4f54cf4f1fa20f1d93ff1f820f148f3fffffff9cff8f1f8f2g10/22ff4f",
  "f0f14d65f14830f9cfaaffeaaef94e20f148f0f32afffffffff1282ff54e4ff5fc4ff5988ff3fa2ff1f8ff",
  "f9888ff3882g14/7ff2fff18fff50f0ff54c6ff9ag10/18a0ff798g122/"]

/-- Packed bitset 67 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask67 : Nat := sunMask% [
  "f3fef2fffffff33ffff5fcf4fffc00f10c0ffffc00fffcf3f9ac88f19c28f18cf2fffffff7ff22ff2e23f1",
  "fc21f10f20f98ff8fffeaef54e45f12cfff77ef6fffffff178a1f55cc4f1f880f55fcff1f890f158f3fbfa",
  "aafffffff1f8f2fffffff7ffa2fffffff15ca1f37aa2f9df8afffaaef17a80f9d8f8f32afffffffff9a8fa",
  "f54cf6g13/1f8f2f1f8f3f9f8faf189fff188f2g11/eff0ff2f10cf3f108f2f98ffaffaffef12af2f10ff2",
  "f72af2fffffff5fa20f55f55f5fb11f50a0ff5fb11f50af3ff8a88f58f28ff8af2fffffff7ff23ff0a00f5",
  "0e01f51b31fd9f88ffbaaef50a00f50af0f3faf2fffffff1fa20f5fe44fffa00f5fefff3fa00f7fef7fdfe",
  "ccf1fa28f1fbf2fffffff7ff22ffff00f3fe01f1ff20f9ffaffffaaef1fa40f1fbfff33bf3fffffff12a20",
  "f54c44f3f80ff1180ff1f800ff08f3fbafaaf3aa2af188f2fffffff7ff22ff2800fffffffff8b8fbff88ff",
  "aaaef33a2ff108f0ff2af2fffffff12822f56c64f1fa00fffffff1ff02f12ff3f9f888f1a868f1a8ffffff",
  "fff7ff22ff28f1f56e45f12f20ffeffefffffff3faf0f128f0g13/32a2ffffc4ff1f80ff10a1ff1f80ff54",
  "cfff9888ff1a82ff188fffffffff7ffffff080ffffffff1082ff98f9fffaaaff98b8fff3afff33af2fffff",
  "fff38e0f55cc4f1f8c4g13/119f3ff98c8f198e9f1f8f2fffffff7ffe2ff5cc4f33ee3f118e0f99fd9ffba",
  "effffffff119f1g121/32efafffffff12c28f54c4cf1fc09f10c0ff1ff19f98cfbfbaeaef18c38f3aefbff",
  "fffff7ff2aff0f08f10c49f3fc28f9aff8ffaeaef10e08f10cf8g19/57c4df1ff4df1384ff1f85bfffffff",
  "9bac9f1b869f1b8fbfffffff7ff6bff3849f13c49f9b8ebffffffffbafff13a49f138f9f33af2g13/54c46",
  "f3fb23f108fffffffff108f3fffffff1f82af188f2fffffff7fff3ff4c46ff0c13f32a22f98f8affaaaef9",
  "8f8affffffff2bf2ffffffff2b24ffff66fff900ff090fffffffff29f3fff988ff9939ff89f2g10/26ff0b",
  "00ff1d41ff0960ff8f88ffabaeff0b04ff19f1g13/56c64fffffff5fdfff54f4ff5fc44fffffffdccccf5c",
  "c6cf7ccf6fffffff7ff6fff6ef6f54d45f54c65fdcfccffefeeff6e44f54cf4fbeafafffffffbe8a8ffffe",
  "ef9f9b9f9e8aff9f8a9fdedfff9c8a8fdddfdf9c8fbg10/bbfffaaef9cca9f9c8a8ffcfa8g13/9c8fcf32f",
  "f2fffffff1ffa0f54fcff1ff80f10f8ff1ff80f10ff3f98f88f1ffa8f19g13/b3ffffd4f10ff1f10fa0f98",
  "f88ffafeef10fd4f10ff0f32afffffffff13820f55d75fff888ff280ff1f910g19/188f2g10/22ff6c44f9",
  "ac89f1f8f0ff8f89ffaaaef55e44f108f1g13/12820f56c44f1f800ff391ff1f84ffff8f3f9a888f1a82ff",
  "1b9f3fffffff7ff22ff280ff9ac89f12a2ff9af99ffaaaef12a00f128f0f76ef6g19/7fc44f54e4ff5fcf4",
  "f54cf7fdfcccf5cc6cg13/7ff66ff4c54f76e67f54c66ffffffffeefef54ef4f55df5fbaafafffffff9afa",
  "8fffffff9fa88f9888ffffcccf988fff99999f988a8fdccfeg10/eefffffff98c8ff988abfbafafffbbbff",
  "99a88fffffff36bf2fffffff56f64f54c74f1fa20f1593ff1f820f148f3fffffff1cff8f1f8f2fffffff7f",
  "f22ff4ff0f14d65f14830f9cfaaffeaaef14a20f148f0f32afffffffff1282ff54e4ff5fc4ff1180ff3fa2",
  "ff1f8fff9888ff3882g14/7ff2fff18fff10f0ff54c6ff9ag10/10a0ff318g122/"]

/-- Packed bitset 68 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask68 : Nat := sunMask% [
  "f7g11/7g17/5fdfffffdg15/dfffff7g14/7ffffffff5fd7ff7ff7g26/7g11/77ffff5dfeg50/7g12/7fef",
  "f77feg11/eff17feg21/effff54g18/bg15/d8ffff5cg41/afffff2bfffffffff7fbfffffffff7fffffdg1",
  "7/dfbg23/bfffffffff7ff7fffffeff7ffefffff7g10/beffdfbfffffffffbg17/5ffeffffffffdg31/bg1",
  "8/6ff3ff7ffbffeg10/beff5ff7g20/7fffff5ff6g10/dfffff9eg14/bfffff1f9fffffffff7ff7ffffdg2",
  "3/beff3fbg11/bg10/eg25/eg21/a9g16/7dffffef6fff2feg16/bg39/d5fffffffeg14/dbffff5bg10/7f",
  "fffffdfeg26/dbfeffffffff3fbg10/7g40/ddffffffdfffffffff7ffffff7feff3fffff77feg147/eg10/",
  "76g22/bg17/baffff3bg10/7ff7fff6ffff73fffffff7fffffffffeg37/6ffffffff7ffeffbfbg15/bffff",
  "f3fbg12/7g11/6g16/bg36/6fffffffff6dg28/ag17/5defff4d7fff2f6fffffffffabefffefefffffffff",
  "bg11/7g17/5dg22/9fffff99g16/7fffff1dg17/bffff3bg22/eg17/4fefffffeg21/cg17/effff55d7fff",
  "efefffffffffefefffefeg128/7eg16/57g10/76feg20/dg29/5cffff7g17/5g143/76g17/7dfff9f9g15/",
  "9affff1b9g16/6dfffdadffff2g11/effff52bfffffffff7g29/ddffffdfdg16/dg16/7ff7fff5d7g26/d7",
  "g11/ag11/eg16/dcdeffffdeg14/baffffdcg22/9bdffffbg11/bbfffbffeg10/bg16/4g12/dfffff9eg22",
  "/9g22/cdefff7g17/6g10/beg11/effff77f6ffffffff5ddeffbfbeg14/bdg16/7ff7fff5dfffd5feff7ff",
  "eg15/eb6g127/"]

/-- Packed bitset 69 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask69 : Nat := sunMask% [
  "f7g29/5fdg42/7ffffffff7ffffffff7g38/77ffff5dg52/7g35/7g29/7dg18/bg70/7bfffffffff7fbfff",
  "ffffff7fffffdg19/bg36/7ffffffff7ffffffff7g10/bfffffbfffffffffbg17/dg65/bg19/bg27/7g19/",
  "dfffffbg65/bfff3fbg11/bg76/7fffffff7fff7g18/bg39/dg89/3fbg69/7g180/7g22/bg35/7ff7fff7g",
  "13/7g47/7ffffffff7g56/7g16/bg47/dg46/7fffff5f7fff7f7g10/bg46/ddg52/7g18/bffff7g41/dg52",
  "/55f7g170/dg11/7g53/5dg22/7g144/7g24/bg40/7g11/7g18/bfffffffff7g29/ddg40/7ff7fff7f7g27",
  "/7g40/dg53/9g126/7g17/7g28/7ff7fffffffffddg51/ddg153/"]

/-- Packed bitset 70 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask70 : Nat := sunMask% [
  "g13/7g17/5g53/7ffffffff7g38/77ffff5dfeg50/7g35/7g30/dg18/bg16/8fffffdg41/afffffbbg150/",
  "eg59/7ff3ff7ffbffeg10/beff7ff7g20/7ffffffff6g17/eg14/bg17/7g32/eff3g13/bg58/bdg16/7fff",
  "ffff7fff3g18/bg48/eg82/bg10/7g41/dffffffdfffffffff7g18/7feg287/6ffffffff7ffeffffbg15/b",
  "g32/6g16/bg46/6g29/bg17/7ffffffd7fff2f6fffffffffbbg16/bg11/7g17/5g23/dfffffbdg23/dg17/",
  "bffff7g23/eg17/4fefffffeg21/dg17/effff5fd7fffefeg164/dg11/7ffeg50/5g23/7g143/76g40/beg",
  "23/6ffffdffffff6g11/effff7fbg39/ddg23/dg16/7g77/dffeg20/bbg28/9ffffffbg11/bg35/cg19/eg",
  "51/7g17/7g28/7ffeg11/eg38/7g11/dffeg151/"]

/-- Packed bitset 71 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask71 : Nat := sunMask% [
  "g13/7g17/7fffffffdg45/5fdfff7g41/77ffff5dg52/7g35/37g28/55g18/bg22/dg41/bfffffbg160/dg",
  "53/3fffffbg13/bfff5g23/7fffffdff7g16/dg23/dfffffffff7fffffffdg27/3g13/bg59/dg17/dfffff",
  "f7g22/bg70/bg46/dg13/bg59/dg318/7ffffffff7g73/bg36/7g57/5dfffffd7g45/7g47/bg24/dg17/bf",
  "fff3g71/dg22/dfd7g182/7g53/7fffff7g17/7g143/77g47/bdg17/dfffdfdg21/53bg45/dfdg33/7ffff",
  "ffddg27/dg41/dfffffffdg45/bg18/bffffbg13/bg16/5g18/9g23/dg23/dffff7g17/7g28/7g17/bfbg3",
  "3/7fffffffdfffdfffff7g19/bg128/"]

/-- Packed bitset 72 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask72 : Nat := sunMask% [
  "f7g29/7g44/7ffffffff5fffff7ff7g26/7g11/77ffff5dg52/7g12/7g22/77g28/55g40/ddg47/7g10/7g",
  "11/7g71/7g35/bg83/bfffffbg41/7g47/bg47/3g98/7g152/3g71/7g11/3fffff7g221/7ff7ffffffff7f",
  "fffffff7g47/7ffffffff7g56/7g111/7fffff5f7fff7f7g87/dg23/7g23/7g71/dg22/d5f7g182/7g53/7",
  "fffff7g17/7g144/7g106/7g71/7ff7g33/7g70/ddg22/9g126/7g17/7g28/7g53/7ff7ffffffffdfffff7",
  "g148/"]

/-- Packed bitset 73 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask73 : Nat := sunMask% [
  "g13/77ffff5g11/55ffffffdg15/d9dffffddg18/7ffffffff7bf7ffd9g10/5ff5ffdffffff7g10/37dfff",
  "ddfdffffffff5dfdffdfddg50/77bfff9dffffffbfff37bfffffdffffbbfffffffff9fffffddg16/df9g15",
  "/d9dffffd9g27/bbffff99fffffbffff9bbg131/bg18/dg14/bfbg23/bg18/7ff3ff5ff3ff7ff9fffffffb",
  "fff1fb5ff1fbg15/5fffff5ff5g11/dffdfddg14/bfffffffdg17/dg27/3fffffdffffff3bfffffffff1ff",
  "fff57f7g14/dffdg14/dfdg22/7dfff5ff5ff33g16/3fbfff1f9g33/bbffffbg17/bbfffffbg17/7g24/bf",
  "ffbfbg10/3g11/7fffff7g35/9dfffffdg17/dg10/3g11/bg12/dg261/77f7ffffffff77ffffbfbg15/bbf",
  "ffffbbg16/7ffff7ff7ffffbg10/bbfff37b7ff3fbg21/ddfdffffffffd9g22/dfdffff9dg16/dddffffdd",
  "ffffffffd9fdfffbbfffddfdg21/7g17/9g24/dffffb9g16/5ffffffdffff3bffff9ffffffbffff1ffffff",
  "9g15/dfdg15/55fdffdfddg14/dddffffdg17/7ffff5fd5ff77ffffddfdfffffffff7f7ff5fdg124/3g10/",
  "bffffff7fdffffffff7ffdg20/bffffff9g22/3fffff3fffffb9fdffffffff7fffff3g137/57g17/3g22/9",
  "fdg23/dfff9fdffff3bg10/bbfff53bfff5g35/d5ffffdfdg16/ddg22/ddg27/ddffff5fdg15/dg17/9dfd",
  "ffffddg21/ddg21/9fddffffbg10/bbfff9dbdg10/bfffffffff57ffff55g18/9g15/9dffffff9g23/dfff",
  "b7b7ff9fffffffbfff95f7ff5fdg242/"]

/-- Packed bitset 74 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask74 : Nat := sunMask% [
  "g13/7fffffdg11/5fffffffdg51/7ff7g14/7ff7g20/77fffffdfdg86/3g30/dg18/bg16/9dffffdg29/bg",
  "11/bfffffbbg150/dg40/bg18/7ff3ff5ff3ff7g10/bfff7ff7g20/7fffff7ff7g16/dg15/bg25/dg27/3g",
  "13/bfffffffff7fffffdg17/dg17/dfdg23/dfffdff5ff3bg16/7g42/bg23/bfffffbg113/ddfffffdg17/",
  "dg300/7ffffffff7fffffbfbg15/bfffffffbg21/7ff7g16/bg71/dffff9dg16/dddfffffdg15/bbg28/7g",
  "17/9g24/dffffb9g16/7g24/bffff3g41/5fdffffdg22/dg17/7ffff5ff7g153/bg17/7fdffffffff7g23/",
  "bg29/3fffff3g17/7g143/77g40/9fdg23/dfffdffffff7bg15/77bg39/ddffffdfdg16/ddg22/ddg69/9f",
  "fdffffdg23/dg21/bfffffffbg10/bbg33/dg35/9g35/bff7g265/"]

/-- Packed bitset 75 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask75 : Nat := sunMask% [
  "g63/dg33/dg24/7g10/77dffffdfdg16/dg57/bdffffffbg11/dg41/9g22/d9g198/dg16/bg23/bg18/7ff",
  "fffdff3ff7ff9fffffffbg27/5ffffffff7g16/dg15/bg25/dg33/dffffff3g10/5ffffff7g59/7ffff5ff",
  "5fff3g22/dg59/bbfffffbg120/dg17/dg35/dg264/7g16/bg15/bfffffffbg21/7g19/bg77/dg17/ddfff",
  "ffdffffffffdfffffffbg28/7g47/bg17/5g36/dg15/dg48/dg17/7ffff5ff5ffffffffddg16/dg126/3g1",
  "7/7g34/bffffff9g22/3fffff3fffffb9g154/57g40/bg25/dfff9g18/bbfffffffffdg43/dg40/ddg33/d",
  "fdg15/dg49/dg21/9ffdg15/bg106/bff7ffdg17/dg244/"]

/-- Packed bitset 76 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask76 : Nat := sunMask% [
  "g13/77g47/ddg27/7bf7fff9g10/7ff7g20/77fffffdg16/dfdg53/bfff9dffffffbfff37ffffffdfffffb",
  "g35/9g22/d9g27/bfffff9dg144/bg35/bg23/bg27/7fffffdfffffffbfff5fffffffbg24/7g14/dfdg41/",
  "dg27/7g23/7g23/dg47/5ff7g20/3g115/bg16/bg11/7g66/dg10/3g11/bg12/dg262/7f7g14/bfbg22/bb",
  "g16/7ffff7fffffffbg10/bbg77/dg17/dfffffdfffffffffdfffffffbfffdg24/7g47/bg17/5g11/3ffff",
  "f9g11/3g48/dg22/dg17/7ffff5ff7ffffffffddg18/dg124/bg17/7g41/9g22/3fffff3ffffffbg10/7g1",
  "43/77g66/dfff9fdg21/53g46/dfdg40/ddg27/dg72/ddg21/bg18/bffff9g13/bg10/7fffff5g18/9g23/",
  "9g28/7bg16/7ffffffdg242/"]

/-- Packed bitset 77 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask77 : Nat := sunMask% [
  "g13/7fffff7g19/dg23/dg27/7g17/5ff7g20/77ffffddg16/dg71/37g28/ddg18/9g22/dg41/bfffffbg1",
  "92/bg41/bfff5fffffffbg15/7fffff5ff7g14/dfdg23/dg17/dg27/3g13/bg77/dffffff7g22/bg119/bg",
  "22/7g66/dg10/7g24/dg264/7g14/bfbg65/bfffffbg70/bg17/ddfffffdg46/7g47/bg17/7g29/3g48/dg",
  "22/dg22/5ff7g28/dg124/bg17/7g64/3fffff3g17/7g143/77g66/dfff9fdg21/53bg45/dfdg40/ddg27/",
  "dg49/dg45/bg18/bffff9fbg11/bg10/7fffff5g18/9g23/9g23/dffff7g17/7ffffffdg242/"]

/-- Packed bitset 78 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask78 : Nat := sunMask% [
  "fffff3fffffff77g24/d75fffffffdbdfdfffffffdddg21/7fff3fd9ff1ff9ffbfffffff5ff7g12/7fffff",
  "ff77g22/1f9f7g19/9g31/bb7ffdffffffbbff37bbffff9fdffbbg35/9fbf9fbfbfdg11/bfbg16/9g10/99",
  "ffbf9dffbffbg138/bf7g33/bf9f7fff7fdfffdfffffffdfbg19/5fffff3fffffffdfffffffbfff5ffffff",
  "fbg16/7f7g20/dfdf5ff5ff7g15/dg16/7df5g25/77ffffffff5fffff7fffffff7ff77g23/7f3fff3g35/5",
  "f7ff77fbg17/3fffffffff7g37/dfdfffdffffffb9bffffffffdfdg16/b9bfffffffff3bbffdfffffffbff",
  "fdfbbg10/bg10/7ff7g32/99fdg11/bg15/df5fffff3ff1bf1ffffffffbbg11/9f5g277/bf9fbfffffffbf",
  "ffdg26/79fff7fffffffbfbffffffffbbg16/bbg39/d9bg15/d9dg16/ddffffffbffffffffddfbffffffff",
  "dffbfffffffffbff7ffffffff7g32/bfffffdffffffffbffbg14/1f35fffff3ff1ff5ff9fbbffffffff3f3",
  "ffffff5g13/77f7g20/7ff7ffffffffddg11/dg17/7ffff7fffffddffffdg59/dfffffdg17/9g23/bfffff",
  "9ffffffdg26/3fffffff7fff7g19/7fff3f7fff7ffffbg36/bf7fff3ffffbbfffffff7g143/77ff7g27/bf",
  "3f9b9fdfffffff9b9fbg15/9fffbg18/bbfff53bfffffbf5g37/dfdfff5fffffdfdfdg26/ddfdf7g75/dfb",
  "bbfff9b9bdfffffffddg22/bffbffddfbbffbfbfffbfbff9fbbg10/bfbffffffff7ff7g21/9f9ff5ff3g15",
  "/9fbg14/5ff5ffffffff7bf1fffffbffffffff7ffffffdf7g240/"]

/-- Packed bitset 79 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask79 : Nat := sunMask% [
  "fffff3ffffffff7g24/dg10/bdfffffffffdfdg25/7ffbff3ff9ffbfffffffdff7g12/7fffffff77g22/9f",
  "9g55/7ffdffffffbfff37bfffffdg41/bfffffffffdg11/bg18/dg16/ddfffffbg174/bfbfffffffdg33/7",
  "fffff3fffffffdfffffffbfff5fffffffbg18/7g20/dfdg23/dg17/df7g25/7fffffffff7fffff7g10/7g6",
  "6/7ffff77g29/7g37/dfdg10/b9fffffffffdg19/dg15/dfffffffbfffdfbg22/7g35/9dg13/bg15/df7ff",
  "fff3ff3ff3ffffffffbg12/df7g277/bfbfbg53/bfffffffffbg76/bg17/ddg16/dg23/bff7g56/bffbg14",
  "/df77fffff3fffff7ffbffbffffffffbf7ffffff7g50/dg11/dg34/dg147/3g35/bg47/bf7fff3fffffbff",
  "fffff7g143/77g34/9b9fffffffff9bdfbg15/dfffbg23/53bfffffbf7g37/dfdfffffffffdfdg28/ddg87",
  "/9b9fffffffffddg22/bfffffffffbffffffffbffff9fbg11/bfbffffffff7g24/9g23/dfbg26/7ff3ffff",
  "fbffffffff7ffffffdf7g240/"]

/-- Packed bitset 80 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask80 : Nat := sunMask% [
  "g14/7g35/bg12/dg28/bfffff9g13/7g20/77g22/bfbg53/bffffdg10/37ffffffdfffffbg35/bfbg21/bg",
  "16/dg10/bfffff9dg180/bfbg21/bg25/bfffffffdfffffffbfff5fffffffbg18/7g64/dg27/7g23/7g71/",
  "7g23/3g60/bg29/bg11/bg41/7g50/bg15/dfffffffbffbg11/bg12/dg279/bfbfbg38/7bfff7fffffffbg",
  "10/bbg77/dg17/dg15/dg11/dg24/7g47/bg17/5f7fffffffffbfffff9g11/3f7g69/dg17/7ffff7g11/dg",
  "183/bg47/bg19/7g143/77g34/bbbg10/b9fbg15/9fffbg18/bbfff53g89/ddfff7g157/bg10/7g24/bfbg",
  "21/9fbg27/bg23/dg242/"]

/-- Packed bitset 81 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask81 : Nat := sunMask% [
  "fffffbffffffff7g25/7fffffffffbffdg35/bff9ffdff9g34/77g22/bfbg21/bg36/dg10/37ffffff9fdg",
  "39/bfbf9fbfbg13/bg18/dg10/ddffff9dg180/bfbf7fffffdfffdfffffffdg21/dfffffbfffffffdfffff",
  "ffbfff5fffffffbg16/7f7g27/5g36/dfdg26/7ffffffffdg13/7g71/7g23/3g90/bg53/7g50/bg15/dfdf",
  "ffffbff9bfdffffffffbbg291/bfbfbg11/dg26/79fff7fffffffbg10/bbg57/dfbg15/dbdg17/dg15/dg1",
  "1/dg72/bg17/df7fffffffff9fffff9g11/bg49/7ffffffffddg11/dg34/dg83/9g23/bfffff9ffffffdg2",
  "6/bfffffff7g23/7fffbf7g45/bg19/7g143/77g30/bfbf9b9fdfffffff9bdfbg15/9g22/bbfff53ffffff",
  "ffdg51/dfdg26/ddfff7g159/bffffffff7g24/bffff5ffbg15/dfbg14/5ffdfffffffffbfdg21/dg242/"]

/-- Packed bitset 82 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask82 : Nat := sunMask% [
  "fffff7ffffffff7g35/bg38/7ffbfffff9g26/7fffffff77g22/bg23/9g36/dg10/37fbfffffffffbg40/9",
  "g17/bg18/dg16/9dfffffbg140/7g37/7fff7g35/7fffff7fffffffdg11/5g24/7f7g30/7g32/7ff7g26/7",
  "ffffffff7fffff7g10/7g30/7g35/7g35/7g61/dg32/bffdg36/7g35/9g32/7fffff7ffbg11/bg292/bg11",
  "/bg192/bff7g56/bg17/df77fffff7ffffffffbg11/bffffffff7g62/dg34/dg147/7fffffff7g29/7fff7",
  "g61/7g143/77g32/7g13/9bg46/53ffffffff7g80/dg82/bfffffdg11/ddg22/bffbfffffbfffbfffffbff",
  "ffbffbg21/7g29/5ff7g71/7g240/"]

/-- Packed bitset 83 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask83 : Nat := sunMask% [
  "fffff3fffffff77g16/7fffffffffdg10/bdfffffffdfdg21/5fdf5f7fff7g21/dfffffff7fffffff77fff",
  "f5dg10/5fffff9ffbffffffffbg11/9g23/9dfffffffb7g10/bff37fbffffffdg19/55g16/bfffff1fbg15",
  "/9ddg16/dffff5dg23/7g22/7g66/7ffff7ffffff7g17/7bg11/bf3g25/5fffffffffdf7fff7fdfffdg11/",
  "bg17/7f7fff1g15/bfff5fffffffbg15/77f7ffd5f75g13/dfffdff7ff7g13/dfdg16/7ff7g25/77ffffff",
  "ff5fffbf3g10/7g30/3ffffbdfffffffffdg19/7ffff75ffffbg16/bfffffff7g22/7g14/dffbg11/bffff",
  "ffffdg32/bg14/dfbbffffffffbfbfbg44/dffdfffffffdfdfbg17/7fbfffbfffff7fffffffffbg11/9f5g",
  "163/bfffbfbg11/bg23/7fffbfbffbg44/7g11/7ff7ffbfffbfffffffbg55/bg36/7g57/5fffffdd7g36/3",
  "g16/77g23/bg17/bg16/77fffdf1fffff7fffffffffbffffff7ffff9f5g62/dg22/dddg157/7fffffff7g1",
  "7/7g11/7g39/7fffffff7fff7g13/7g30/dffdg13/dfffdg45/dfdg27/dfdg13/77ffff77ff7g21/bf3fff",
  "ffdfffffff9fdfbg19/9fdg21/57bfffff9f5g37/dfffffddffffdfffdg26/dg70/dg11/bfffff9dfbffff",
  "ffffddg22/bffbfffffbg11/bff9ffbg10/bfbffffffff7fffff5ff5g20/5ff3g15/dfbg21/dfdff7ff7g1",
  "4/7ffffff9f7fffbg15/5g11/dfffffbffbff9fbfffbg35/dfffff7g25/bg122/"]

/-- Packed bitset 84 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask84 : Nat := sunMask% [
  "fffff3g25/7g20/bg32/5fff7f7fff7g29/7fffffff77ffff5dg28/bg35/9dfffffffb7g13/37fbg26/55g",
  "16/bg23/bg18/dffff5g24/7g22/7g71/7g99/bg23/3g50/dff7g59/7g25/7g15/3g46/bg30/7ffff77fff",
  "fbg150/bg77/7fbfffbfffff7g193/bg11/bg23/7fffbffffbg44/7g11/7ff7g14/bg150/5fffffdg38/7g",
  "17/7g65/7fffff7g110/dg158/7g25/7g59/7fff7g13/7g144/7g50/bg44/7g46/dg11/dg30/dg124/bfff",
  "fffffbg11/bfffffbg12/bg14/dg44/bg26/7g17/7g28/5g17/bffbffffffffbg35/dfffff7g148/"]

/-- Packed bitset 85 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask85 : Nat := sunMask% [
  "fffff3fffffff7g49/dg21/7fff7f7fff7g29/7fffffff77g22/9ffbffffffffbg35/bffffffffb7g13/37",
  "fbg68/9ddg16/dffff7g145/bg91/7fffff3g15/bg11/bg65/dg19/7g25/7fffffffff7fffbf3g46/bg10/",
  "dg19/7ffff77g21/bfffffff7g40/bg11/bffffffffdg32/bg14/dfbbg10/bfbg44/dg32/7fffffbfffff7",
  "fffffffffbg11/9f7g289/bg55/bg94/dg44/7g83/7fffff7g23/7g62/dg182/7g85/7fff7g13/7g143/77",
  "g46/9fdfbg19/bg23/57bfffffff7g37/dg11/dg30/dg100/ddg22/bffffffffbg11/bff9ffbg10/bfbg57",
  "/dfbg26/7g17/7ffffffdf7g240/"]

/-- Packed bitset 86 in the quad geo5r09pos y certificate. -/
noncomputable def certificateQuadGeo5R09PosYMask86 : Nat := sunMask% [
  "fffff7ffffffff7g74/7fffff7g29/7fffffff77g22/9ffbg20/bg23/bg20/bff37fbg50/1g17/bg18/dff",
  "ff7g114/7g11/7g32/7g41/7g41/7g67/dfffffffff7g35/7g25/7fffffffff7fffff7g41/7g35/7g35/7g",
  "40/bg53/bg14/dffbg57/dg32/7g11/7g301/bg11/bg195/7g76/77fffff7fffff7g16/7ffffff7g245/7f",
  "ffffff7g29/7g47/7fff7g157/77g32/7g13/bg23/bg23/57ffffffff7g37/dfffffddg35/dg82/bfffffd",
  "dg34/bffbfffffbg11/bff9ffbg21/7g29/5ff7g44/7g17/7ffffffff7g240/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R09PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R09PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R09PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R09PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R09PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R09PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R09PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R09PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R09PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R09PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R09PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R09PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R09PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R09PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R09PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R09PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R09PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R09PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R09PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R09PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R09PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R09PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R09PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R09PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R09PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R09PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R09PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R09PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R09PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R09PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R09PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R09PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R09PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R09PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R09PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R09PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R09PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R09PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R09PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R09PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R09PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R09PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R09PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R09PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R09PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R09PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R09PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R09PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R09PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R09PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R09PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R09PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R09PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R09PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R09PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R09PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R09PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R09PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R09PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R09PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R09PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R09PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R09PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R09PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R09PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R09PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R09PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R09PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R09PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R09PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R09PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R09PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R09PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R09PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R09PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R09PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R09PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R09PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R09PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R09PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R09PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R09PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R09PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R09PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R09PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R09PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R09PosYMask86
private noncomputable def m84 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [33844, 16, 78324, 180194, 7284, 26133, 18401, 105881, 63870, 105834, 73532, 53855, 24376,
    18796, 41313, 43081, 78739, 176246, 159835, 236, 183668, 108066, 46490, 64015, 125760, 29701,
    18485, 85120, 64104, 45453, 85573, 78770, 180407, 78955, 189481, 140016, 193608, 54105, 8110,
    78426, 223095, 78891, 242809, 47543, 33656, 108129, 140011, 176471, 135045, 229661, 226633,
    64707, 26312, 8567, 174879, 26412, 24477, 189364, 160572, 64813, 183899, 8430, 36358, 176509,
    205985, 252514, 77089, 204414, 24229, 27827, 135039, 200328, 74695, 119920, 54582, 89019,
    33576, 100865, 1139, 106210, 54006, 33943, 69074, 77061, 27526, 24208, 24617, 8198, 1255,
    64624, 83790, 211899, 64908, 24548, 886, 76584, 131643, 43943, 142155, 71724, 132807, 1418,
    20428, 48949, 36672, 113726, 36626, 9996, 113740, 127098, 108292, 10768, 200010, 195681,
    118441, 135510, 235638, 48651, 184084, 88974, 55309, 41433, 135910, 92641, 9801, 169983,
    142135, 194385, 194227, 111979, 20407, 66329, 125799, 114028, 142177, 1708, 211952, 206681,
    187683, 48482, 113805, 71971, 20460, 246621, 72026, 112018, 254449, 72390, 169563, 188984,
    44089, 65264, 266673, 169639, 80631, 57070, 170022, 42647, 57130, 20950, 11435, 126909, 95289,
    66856, 25419, 232709, 183435, 98829, 21035, 140381, 85306, 13085, 28893, 187678, 220461,
    90402, 193641, 135776, 55678, 223441, 161583, 193428, 255665, 258219, 206649, 98951, 205975,
    79990, 50715, 205439, 154655, 2533, 87491, 114089, 238210, 100128, 96357, 193563, 106864,
    50782, 80433, 212009, 119380, 96471, 10317, 21762, 132681, 164893, 72576, 177156, 172009,
    102357, 136588, 72632, 11419, 114637, 93082, 77673, 34353, 58280, 235290, 11508, 58347, 10506,
    83888, 209962, 102915, 212025, 86528, 75260, 31777, 216668, 37909, 41559, 56469, 235621,
    57510, 22144, 70157, 95353, 89747, 80210, 120114, 28294, 233245, 50526, 232934, 101899, 58499,
    121074, 231600, 76629, 12872, 200519, 235267, 28129, 195512, 184381, 1843, 106677, 10852,
    184618, 189954, 187706, 37736, 118574, 80409, 125989, 31908, 156966, 80058, 92783, 12340,
    49616, 101724, 2664, 58640, 169721, 164213, 121014, 136817, 127801, 184400, 145200, 11389,
    150454, 142896, 69954, 42898, 66005, 235561, 140352, 72753, 11610, 66982, 12674, 97069,
    225377, 78529, 72813, 140896, 129316, 57629, 95419, 203897, 57647, 51185, 232864, 107173,
    38926, 86744, 153023, 232547, 153054, 198358, 103293, 51363, 130380, 205526, 178337, 285399,
    262997, 169285, 120760, 236117, 121624, 236141, 158253, 236172, 236185, 236230, 237433,
    185699, 250024, 270839, 130509, 180846, 137829, 290760, 232768, 231884, 236329, 116267,
    236336, 212089, 263047, 130648, 124156, 236357, 15301, 271617, 23043, 15362, 219770, 233269,
    255148, 5981, 61420, 185979, 191729, 224610, 215333, 224626, 208407, 27063, 175729, 124314,
    121278, 23156, 6495, 257764, 232577, 30152, 104418, 219190, 208770, 236415, 134732, 257795,
    193905, 208815, 133595, 218963, 117037, 256804, 291259, 68089, 197972, 275336, 236447, 124808,
    119661, 23251, 236469, 117187, 186543, 224885, 190082, 68214, 155252, 127438, 209026, 148122,
    68301, 148138, 202888, 255956, 42150, 246022, 82930, 242976, 131331, 68379, 236591, 230683,
    257273, 154052, 236601, 234821, 263228, 148445, 17253, 154164, 209306, 163138, 83199, 165073,
    93567, 193355, 91944, 105392, 236796, 236819, 148778, 251985, 274584, 17664, 236880, 205642,
    125653, 263317, 262305, 275493, 17925, 148900, 230920, 159635, 141622, 290963, 285969]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [18055, 165203, 274615, 73503, 143982, 87992, 159684, 105692, 203543, 98561, 92332, 193199,
    171421, 92357, 118237, 139683, 203595, 159794]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 63839, 63812, 68829, 68776, 7314, 23947, 26185, 63916, 70634, 35924, 100447, 53869,
    24070, 7396, 30261, 24512, 68889, 47467, 27216, 43126, 144277, 27264, 27465, 210546, 166090,
    105859, 74687, 541, 24255, 212312, 88748, 18699, 63982, 74036, 30295, 156600, 24035, 206469,
    43652, 204540, 54658, 121935, 132851, 55021, 206440, 139861, 317, 106178, 8800, 18801, 44108,
    140414, 131791, 48074, 8443, 92612, 190256, 43999, 33647, 144988, 145034, 190681, 28362,
    151892, 172672, 119940, 9520, 10120, 57727, 128090, 9123, 211601, 136475, 210015, 176952,
    86141, 69611, 1267, 26348, 8176, 27540, 181092, 176404, 113495, 8960, 112151, 24406, 69655,
    28307, 19744, 94715, 964, 76256, 36886, 188745, 172098, 66360, 65545, 206857, 227092, 120583,
    127505, 161537, 250953, 48623, 120507, 9113, 101240, 206713, 177011, 11170, 66611, 100262,
    65902, 50256, 127784, 163934, 207082, 122151, 135997, 145707, 232965, 44267, 87241, 102317,
    136064, 93037, 161742, 12394, 4143, 72572, 72596, 176938, 4158, 228593, 72652, 46668, 102554,
    95338, 11720, 11738, 12814, 107084, 142433, 225681, 87372, 241345, 275115, 14758, 263347,
    283079, 263016, 120177, 210279, 187777, 5997, 87920, 88647, 158781, 247180, 236427, 62015,
    6860, 238469, 121493, 211701]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [165, 64206, 249, 8083, 47232, 27245, 100503, 182413, 74089, 134365, 111931, 24027, 210988,
    231440, 166130, 27695, 31400, 924, 109886, 223371, 19908, 24792, 189950, 149642, 193443,
    86146, 72289, 95398, 153059, 175579, 32233, 16101, 251056, 289703, 186448, 257945]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [165, 105817, 64206, 139770, 64350, 47232, 100593, 182413, 27245, 134365, 111931, 71854, 231440,
    24027, 696, 166130, 133209, 24628, 31400, 109886, 128794, 49897, 189950, 96649, 193443, 95398,
    153059, 249261, 32233, 78650, 289703, 186448, 257945]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [47286, 127069, 165, 105817, 64350, 47278, 47015, 193263, 182413, 111931, 71854, 231440, 68844,
    26545, 150751, 177055, 21648, 165178, 166144, 96648, 246810, 233078, 248470, 78650, 16101,
    186448]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [47286, 127069, 29623, 249, 33505, 47278, 64206, 47015, 182413, 70965, 65405, 180342, 924,
    182971, 210988, 7485, 26545, 150751, 223371, 134484, 177055, 165178, 246810, 248470, 215375,
    16101, 251056, 186435]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [35863, 63839, 68799, 68776, 78308, 68829, 43511, 105817, 24027, 63916, 70634, 85536, 176260,
    118282, 109091, 7396, 78719, 68889, 100447, 165, 53869, 27260, 212312, 45766, 53906, 43126,
    74036, 24070, 24512, 63968, 26268, 88034, 68878, 139821, 47467, 100762, 85778, 18699, 317,
    33864, 74686, 160601, 88750, 70711, 64350, 541, 111931, 64358, 24183, 200253, 200234, 71854,
    134934, 214242, 204540, 144277, 110845, 139861, 255512, 206469, 121935, 44108, 54658, 206440,
    135241, 34113, 128053, 54883, 8985, 231440, 30326, 10793, 1267, 21188, 45693, 1029, 190256,
    64404, 33647, 8800, 206566, 45970, 64130, 25012, 54358, 85922, 71579, 92612, 113707, 8016,
    127192, 28307, 964, 70876, 145034, 66360, 171456, 231003, 9123, 101240, 101049, 211601,
    198233, 135833, 65649, 240723, 101580, 25231, 136475, 135997, 161742, 161814, 229847, 90153,
    58248, 3725, 12668, 90320, 71306, 95338, 4243, 24628, 31172, 47971, 19300, 86037, 135711,
    206857, 1723, 28362, 10023, 128794, 120583, 250953, 166130, 9113, 113751, 49124, 101549,
    69420, 206777, 144333, 9809, 20667, 98792, 74477, 176593, 28676, 72464, 21648, 232965, 93037,
    176938, 197664, 4158, 99104, 31681, 149661, 212494, 30489, 90162, 218351, 99847, 190309,
    72679, 90206, 212357, 29913, 46668, 11550, 70053, 12605, 203783, 66028, 219869, 136205,
    240786, 12814, 107084, 136753, 172248, 236908, 87372, 244945, 153059, 249261, 202029, 237407,
    233076, 187777, 137962, 263408, 217486, 156050, 187853, 23096, 78650, 88647, 233434, 160807,
    282866, 217636, 236427, 6860, 32416, 290305, 289703, 124786, 273499, 289764, 218846, 68605,
    40847, 154308, 98506, 95847, 228535, 244507, 105671, 209770]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 35, 47232, 35926, 139770, 30295, 63818, 64206, 180285, 27465, 696, 27245, 193263, 166090,
    109151, 55021, 30261, 43642, 132851, 106178, 144988, 151892, 172672, 176952, 1180, 31400,
    109886, 24406, 267259, 114045, 189950, 206713, 90019, 102317, 4143, 72572, 72652, 85051,
    11738, 86141, 95398, 87920, 32233, 287489, 208863, 7246]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 24087, 109490, 33182, 30261, 139770, 109151, 64206, 180285, 166090, 29635, 204505, 919, 696,
    78753, 43642, 53965, 106541, 134819, 76801, 131523, 206713, 10806, 72572, 95398, 24992,
    180459, 109886, 29752, 19084, 8937, 209797, 211859, 200667, 55491, 57698, 216782, 198970,
    140596, 114045, 9587, 189950, 127242, 65854, 89954, 190840, 90019, 165178, 3464, 37377,
    160008, 31772, 133718, 166057, 77732, 77771, 86141, 86146, 93857, 189565, 202230, 87920,
    39554, 208863, 210435, 237833]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 47278, 139770, 109490, 63818, 42422, 64206, 180285, 193263, 132851, 696, 106178, 919,
    64556, 134819, 76801, 121877, 131523, 172672, 165178, 48852, 106342, 7699, 203664, 55491,
    216782, 198970, 114045, 206715, 127242, 177011, 1904, 177055, 190840, 90019, 109559, 160008,
    77732, 11738, 292673, 143515, 290281, 208863, 237833, 248576, 40391]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 35924, 47278, 47015, 30295, 63818, 27465, 193263, 106178, 30261, 166090, 109151, 55021,
    26545, 919, 76801, 144988, 151892, 172672, 210007, 176952, 48852, 29752, 24406, 76256, 267259,
    65545, 101136, 189950, 206713, 177011, 177055, 165178, 145707, 87241, 136064, 4143, 72572,
    72596, 42587, 72652, 11738, 86141, 234181, 275115, 87920, 292673, 208863, 238469, 186448,
    237833]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [63818, 68776, 105817, 43511, 47278, 47286, 109091, 18428, 47015, 23987, 127069, 134934, 27264,
    302, 74833, 30411, 204540, 100447, 74036, 85566, 24512, 68876, 190406, 70711, 42422, 85674,
    193263, 121877, 35991, 144277, 88748, 31200, 71854, 8985, 106178, 31482, 25012, 94715, 48852,
    189868, 34113, 26708, 100923, 131430, 64404, 7699, 65424, 8780, 55011, 167926, 151892, 133209,
    1187, 128053, 113707, 47971, 8800, 192612, 36308, 172672, 49841, 10793, 106197, 107786, 45693,
    26545, 919, 106342, 100792, 106361, 76801, 113666, 135711, 189379, 55951, 66360, 194890,
    200690, 101049, 177011, 199071, 142610, 188963, 248017, 151957, 37098, 114705, 70081, 176404,
    70974, 31172, 9471, 128794, 36556, 231032, 55610, 206715, 34213, 9249, 101580, 25231, 80306,
    237040, 98792, 37673, 50702, 152037, 89318, 72464, 112282, 165178, 232965, 34683, 206830,
    228593, 90162, 89587, 72679, 90198, 212357, 29913, 220347, 149734, 71579, 8884, 10735, 101136,
    190887, 145053, 25182, 30910, 142586, 50006, 206519, 44414, 80365, 34589, 84840, 120912,
    96742, 216655, 92978, 50254, 2564, 261070, 177055, 34634, 86273, 21648, 112256, 86363, 120062,
    20819, 72210, 136064, 161812, 184540, 49688, 150772, 42587, 176938, 2711, 31681, 90122, 58194,
    133267, 94463, 11465, 24883, 177316, 120680, 70041, 187647, 211936, 187731, 101875, 96038,
    67112, 78514, 122569, 11720, 240786, 12814, 172248, 236908, 284971, 234181, 225454, 130322,
    283314, 275115, 237407, 128570, 202171, 233078, 258705, 208117, 208141, 247801, 137962,
    231975, 251491, 130734, 103714, 238082, 132399, 144633, 233419, 233523, 78650, 88647, 16113,
    43340, 160807, 282866, 82563, 52508, 143515, 6751, 232592, 32400, 246504, 215911, 6862, 32416,
    237833, 216057, 228738, 46907, 62175, 217761, 124909, 219236, 82727, 186603, 273480, 273499,
    257888, 199441, 248576, 216506, 68345, 241921, 17177, 84509, 291411, 171251, 256951, 263532,
    262630, 264382, 33153, 40743, 23702, 187307, 118083, 98506, 198219, 83532, 235061, 187385,
    105671, 283403, 263580, 31113]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 63839, 78308, 68799, 68829, 70634, 35924, 63916, 183185, 7396, 47317, 212312, 92449, 78340,
    63982, 76760, 47467, 24070, 85505, 165, 53869, 88034, 105859, 18699, 68844, 74686, 30295,
    109490, 166090, 43126, 255512, 182971, 541, 111931, 18801, 64350, 110845, 54658, 206469,
    77075, 163734, 8443, 190256, 28307, 206440, 231440, 113661, 144988, 145034, 26783, 210007,
    214242, 43652, 21188, 181092, 92612, 112151, 29752, 1054, 24406, 19744, 76256, 156600, 106603,
    65545, 28362, 56059, 101240, 211601, 30326, 233612, 49206, 25244, 89127, 9809, 28672, 44556,
    135997, 145707, 161742, 4143, 72596, 4158, 218351, 80683, 246131, 121178, 187853, 255204,
    186435, 197129, 274387, 209770]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [78308, 63839, 111626, 68799, 68829, 118282, 63916, 165, 35982, 63968, 43126, 92449, 139770,
    88034, 78753, 47467, 74686, 8477, 24070, 53869, 64358, 45766, 18699, 64556, 26268, 109490,
    139970, 200243, 214242, 135241, 64350, 541, 111931, 18801, 94601, 28307, 24183, 85712, 110845,
    246001, 206469, 54883, 206440, 77075, 70876, 33909, 231440, 93231, 77163, 8016, 64913, 163734,
    145034, 101378, 1904, 89127, 135997, 77771, 64130, 70791, 24962, 54358, 85922, 92612, 1054,
    140104, 189819, 28362, 216782, 198970, 171460, 231003, 101240, 211601, 45970, 30326, 1932,
    233612, 44193, 168632, 69420, 25244, 136457, 206777, 183373, 74469, 89933, 114078, 89338,
    44556, 161742, 197664, 99104, 218351, 190309, 46668, 219869, 136205, 77732, 4243, 246131,
    136753, 66187, 81675, 233542, 204988, 15550, 233434, 292673, 117004, 117262, 277547, 53177,
    274387, 40847, 92181, 289162, 93751, 209770]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [18337, 78308, 47243, 68799, 188520, 111626, 42365, 204260, 78340, 26160, 43039, 85505, 165,
    35982, 47317, 78753, 24070, 109490, 33983, 85206, 106072, 27238, 139764, 8443, 100811, 696,
    54883, 33909, 112901, 36727, 35418, 214242, 18801, 24962, 47987, 54358, 77163, 26385, 151648,
    206440, 200682, 233612, 194978, 135997, 218351, 170068, 77771, 64738, 34029, 1180, 85922,
    69271, 1054, 79035, 56059, 106656, 195797, 44193, 57914, 156784, 101751, 35671, 102393, 58222,
    46668, 219869, 99235, 173339, 136767, 31589, 155068, 263589, 173887, 60845, 141217, 208300,
    191801, 15550, 31069, 186435, 247840, 117262, 197129, 264485, 289193, 149105]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [18337, 78308, 23947, 188520, 204260, 43039, 68829, 70634, 63916, 26160, 85505, 35982, 7396,
    24070, 88034, 139764, 47467, 26370, 35474, 68844, 63982, 150751, 166090, 53869, 142306, 43126,
    27238, 94601, 26268, 214308, 106072, 76760, 24207, 18801, 30295, 8443, 189819, 206440, 156600,
    7478, 183185, 48146, 24962, 181092, 29752, 24457, 188693, 165227, 164366, 65543, 211601,
    194978, 174939, 195660, 43652, 26348, 77163, 85206, 1353, 19397, 24406, 54658, 79035, 43779,
    106603, 112173, 133854, 56126, 195797, 233612, 113216, 168632, 25244, 26657, 11935, 156785,
    122151, 12312, 135997, 145707, 58222, 46660, 219869, 38052, 129306, 264399, 191799, 16167,
    31069, 247840, 117262, 62293, 197129, 214135, 174803, 92181, 95847, 225332, 253779]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [63839, 214869, 63818, 23947, 68829, 7314, 47286, 47278, 26185, 63916, 70634, 35924, 85505,
    18428, 27264, 193263, 7396, 181464, 118282, 127069, 30415, 53869, 64178, 47015, 33505, 88034,
    105859, 24512, 24070, 47467, 33864, 74036, 54277, 35989, 43126, 166090, 220165, 85566, 18801,
    144273, 26370, 100503, 88748, 95974, 18699, 142306, 63982, 74687, 30295, 182971, 74954, 25012,
    34113, 156600, 187498, 160615, 29730, 134994, 30570, 180396, 167926, 55021, 54883, 8800,
    64961, 43652, 68844, 26545, 150751, 76256, 54658, 206440, 106178, 24962, 181092, 190256,
    19246, 235152, 9520, 211601, 140414, 189868, 8176, 8441, 180342, 176404, 92612, 131430, 24406,
    28307, 140104, 94715, 65424, 223371, 144988, 145034, 169609, 151892, 172672, 112173, 10120,
    250951, 206713, 21478, 9249, 76332, 84001, 107824, 25231, 248021, 25244, 55821, 11935, 37096,
    174939, 212238, 89961, 100270, 210015, 25511, 71306, 54388, 26348, 48072, 214308, 1342, 1353,
    47971, 8884, 69655, 19744, 7699, 221995, 19296, 106603, 65545, 101136, 118526, 133854, 128840,
    131564, 56126, 189016, 177011, 140206, 94896, 165428, 9751, 37032, 48802, 206519, 48823,
    65827, 28554, 44414, 11170, 86082, 177055, 12234, 156785, 28672, 122671, 102250, 21648,
    175549, 135997, 165178, 145707, 232965, 44267, 37825, 136064, 12394, 4143, 72596, 176938,
    2711, 46116, 206830, 72652, 26855, 212507, 107001, 80551, 43279, 219869, 70106, 66975, 166144,
    135595, 266274, 96648, 67112, 11720, 94981, 102659, 285383, 275109, 132304, 230087, 252374,
    246810, 123937, 120177, 233078, 126526, 264399, 263487, 248470, 153393, 88647, 254741, 16101,
    31069, 121345, 251626, 62015, 6860, 186435, 247840, 238469, 274456, 138605, 230484, 138648,
    30207, 17177, 62827, 261803, 268800, 276798, 256951, 197129, 154246, 94263, 23560, 262630,
    33153, 174803, 117970, 139242, 276254, 279482, 23687, 40847, 68609, 83458, 269750, 269770,
    198219, 118120, 95847, 83532]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 70598, 188512, 30261, 27465, 249, 302, 541, 68889, 339, 134484, 27216, 212312, 317,
    182413, 100447, 24207, 69177, 65405, 135200, 46912, 108120, 70965, 113495, 8960, 43999, 25086,
    210988, 109163, 10045, 161537, 128090, 131904, 168582, 161742, 72572, 4158, 228593, 102554,
    12814, 142433, 241345]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 35, 105817, 68776, 30261, 27465, 541, 71854, 23987, 68889, 212312, 77075, 206469, 128090,
    100447, 69611, 44108, 113495, 176539, 66360, 49816, 127505, 161537, 120507, 101240, 163934,
    112282, 161742, 72572, 176952, 4158, 31681, 228593, 12814, 142433, 78554, 172248, 130322,
    187777, 208863, 121493]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [70598, 68776, 105817, 26160, 188520, 43039, 35966, 27238, 23987, 69177, 302, 121455, 24207,
    47079, 85630, 71854, 43779, 8985, 204540, 1187, 19397, 255512, 176543, 10045, 223437, 228593,
    136631, 100447, 107786, 85206, 49816, 48909, 199071, 237040, 33249, 120912, 86258, 88484,
    72572, 80541, 31681, 58222, 215673, 34716, 12814, 172248, 51224, 237407, 251483, 257663,
    143316, 191799, 16113, 32400, 263532, 264382, 198420]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 188520, 70598, 105817, 27238, 30261, 27465, 43598, 69177, 339, 24207, 302, 212312, 182413,
    47079, 65405, 46912, 43999, 255512, 176539, 131904, 100446, 135200, 108120, 85206, 19397,
    210988, 10045, 189526, 161537, 128090, 48757, 79815, 131956, 86258, 88484, 72572, 80541,
    111439, 72669, 78554, 51224, 249260, 237407, 191799, 39977, 193546, 285607, 53127, 275913,
    248835]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [33840, 7284, 78308, 68785, 43511, 26129, 63818, 111626, 105881, 134934, 236, 165, 64206,
    176199, 18786, 214242, 78753, 78749, 53949, 88019, 139770, 53965, 88750, 85573, 204540, 74686,
    68878, 85120, 26268, 47447, 36038, 70711, 64130, 111931, 125759, 8110, 42422, 85712, 92449,
    160636, 8477, 151496, 110845, 229661, 30787, 88316, 85674, 64358, 190420, 78895, 74935, 78953,
    27455, 121836, 113707, 142155, 28307, 188575, 211893, 71621, 109490, 200243, 64738, 100865,
    25012, 106342, 54923, 180380, 206440, 24222, 203664, 189852, 237232, 64404, 1054, 106361,
    205985, 237229, 139861, 8800, 200328, 70974, 121551, 193400, 131523, 19136, 33992, 919, 73599,
    113495, 76801, 65424, 206018, 8780, 189824, 8316, 107786, 128053, 8985, 1357, 156679, 66360,
    171460, 184381, 101049, 1904, 231419, 114226, 25244, 176593, 37665, 71813, 140104, 125799,
    9471, 36556, 30910, 44393, 48633, 136793, 1932, 184084, 71073, 188963, 44193, 33022, 206651,
    184125, 9996, 57698, 128786, 198970, 231032, 25182, 44152, 32892, 108543, 56666, 127242,
    20573, 34213, 233612, 36727, 136457, 206777, 183373, 10302, 190753, 135711, 28362, 206685,
    200682, 3198, 111147, 1877, 41677, 164247, 46938, 69818, 98784, 237258, 89262, 77522, 10970,
    10982, 263839, 75181, 122490, 129180, 192710, 205975, 86229, 89933, 57914, 96742, 89338,
    106866, 102816, 133013, 108645, 101720, 184400, 114818, 42587, 197664, 246625, 11389, 11435,
    190309, 129259, 29913, 114705, 181531, 58308, 12527, 170068, 235561, 203783, 31777, 86100,
    85306, 90320, 101899, 193732, 136753, 131761, 25264, 84770, 204585, 65768, 69486, 11005,
    95013, 79928, 233619, 31885, 11084, 132664, 96710, 37688, 216641, 45563, 120933, 2566, 50286,
    122256, 31910, 56418, 206883, 177067, 72464, 212009, 72518, 56961, 20780, 37264, 89453,
    101751, 86402, 2686, 161814, 44633, 20855, 145413, 169736, 90153, 30489, 218351, 109559,
    120073, 3733, 102444, 46668, 57282, 79550, 58347, 201086, 90245, 70081, 66056, 161929, 21035,
    41559, 41830, 25601, 238660, 99205, 77732, 222542, 77771, 223566, 184600, 108498, 44065,
    92837, 251022, 232678, 189872, 129017, 192697, 49494, 96285, 95054, 131957, 13034, 96417,
    102216, 58147, 41744, 108358, 212249, 58237, 57207, 90290, 72790, 156887, 204446, 12823,
    232977, 57655, 66187, 74260, 269202, 237300, 287675, 267963, 157981, 29035, 172248, 236908,
    284971, 289070, 237379, 133459, 110260, 86744, 87372, 51338, 198358, 199678, 217326, 110284,
    132305, 237407, 216472, 233542, 204988, 60712, 252099, 202199, 60807, 237433, 171010, 127340,
    141217, 236295, 32221, 231884, 158387, 29136, 110353, 130650, 78156, 15204, 81856, 137962,
    237536, 208319, 279511, 233269, 237587, 156050, 132385, 39554, 233295, 246270, 88647, 84429,
    15550, 263910, 226319, 242232, 250127, 52096, 202449, 52197, 234448, 169024, 217549, 237663,
    61648, 215022, 279918, 237695, 270077, 165007, 289533, 52270, 126590, 162774, 291718, 290087,
    281835, 237706, 124577, 263946, 167286, 52357, 237721, 252450, 180929, 238136, 33145, 291741,
    164126, 160807, 282866, 241764, 107359, 134732, 168763, 186396, 117004, 52553, 250703, 45217,
    232592, 246504, 126449, 198678, 117135, 143637, 40117, 104701, 237833, 237845, 119661, 219227,
    138458, 259406, 236455, 220144, 233116, 142072, 224885, 245272, 208954, 237183, 82727, 186603,
    82754, 199441, 289892, 275880, 216436, 167593, 214726, 215448, 230637, 73419, 263971, 188683,
    29396, 264070, 117572, 198947, 35108, 279701, 255315, 240532]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [266036, 98044, 53200, 83199, 246249, 45310, 214849, 174669, 32651, 264131, 175301, 218846,
    189797, 23570, 291427, 261896, 263542, 125550, 163384, 108965, 262669, 240583, 209588, 183556,
    279735, 159635, 40847, 289162, 261979, 289401, 87107, 187336, 228535, 142083, 214166, 32722,
    263329, 203543, 85474, 68732, 108447, 209770, 264165, 203601, 23849]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [78320, 105817, 180194, 76175, 73532, 24934, 26178, 24070, 68776, 45766, 204505, 118282, 105834,
    47390, 53855, 33864, 71518, 63968, 78794, 47467, 64104, 78731, 18805, 64350, 160601, 189481,
    200153, 47543, 18522, 44108, 144277, 200268, 222396, 246001, 30282, 29635, 135241, 47988,
    68966, 541, 140011, 29701, 83790, 176471, 78426, 74695, 24183, 140016, 100532, 696, 64913,
    47726, 19629, 252514, 77075, 163734, 189364, 151726, 78770, 27408, 134819, 76584, 212323,
    8660, 231440, 226633, 64707, 74955, 329, 21188, 34113, 27526, 54831, 1418, 183899, 219008,
    216065, 70876, 64518, 1686, 204400, 24229, 77163, 180342, 48047, 54582, 8937, 64482, 71786,
    70837, 28081, 211859, 8567, 114045, 100447, 1267, 36131, 64908, 54354, 45693, 8206, 71579,
    8016, 214319, 36358, 132807, 54883, 33909, 144906, 145032, 86037, 113740, 10023, 101136,
    142826, 206715, 193428, 27971, 240723, 169563, 155463, 151946, 244091, 170022, 93082, 77673,
    3725, 70791, 24617, 92612, 31172, 106541, 77032, 194385, 89019, 26312, 20407, 55491, 192679,
    10735, 55957, 216782, 71971, 261038, 56023, 112018, 231003, 9162, 113751, 49124, 254449,
    101975, 66419, 101549, 101580, 163894, 95104, 118574, 190840, 34646, 165178, 57070, 149661,
    136609, 219407, 119412, 10436, 44671, 160008, 257405, 216720, 177316, 12605, 133718, 235621,
    71306, 246131, 193640, 87612, 20460, 79729, 72026, 189429, 161583, 188754, 55309, 92641,
    76344, 149447, 65742, 10956, 49370, 127116, 112009, 199599, 74115, 57845, 249846, 127262,
    98963, 184335, 57857, 184618, 79990, 114078, 120912, 92756, 2533, 89954, 50254, 76561, 90019,
    220430, 161742, 176938, 86434, 177156, 99104, 10400, 212494, 20914, 99847, 219837, 106980,
    149548, 41782, 11550, 66005, 70157, 50526, 78529, 140896, 94509, 140920, 57593, 95419, 86757,
    244945, 153032, 196467, 242168, 205526, 189580, 30100, 25866, 218693, 187777, 236230, 245880,
    130509, 171752, 61059, 116267, 291473, 178658, 202230, 217486, 133530, 185979, 51813, 224610,
    23096, 78650, 175729, 264188, 227707, 215878, 116572, 219177, 210396, 124459, 219190, 144654,
    292673, 138320, 117037, 236427, 104682, 127701, 33448, 138892, 210480, 68332, 289764, 126485,
    117466, 203002, 53081, 209232, 253515, 276235, 83149, 86937, 53177, 190118, 163138, 105392,
    194178, 188132, 236796, 274387, 218133, 205642, 246597, 282034, 105671, 53686, 187459]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 63839, 35863, 63916, 68829, 24027, 180285, 68889, 43081, 53869, 33182, 18628, 47427,
    118291, 120567, 108066, 53906, 74036, 109151, 85505, 18485, 45453, 139971, 199263, 54105,
    36160, 205343, 160572, 24087, 109886, 141844, 18735, 1255, 64624, 19084, 73629, 229847, 70053,
    86146, 317, 46488, 27827, 43999, 19300, 135045, 200234, 209797, 32875, 200667, 120583, 9117,
    101240, 56705, 200606, 102674, 94836, 32898, 65854, 89316, 135997, 4158, 160688, 10430, 2897,
    140033, 71279, 11680, 233245, 121586, 72813, 285880, 147202, 104426, 208863, 98561, 118237]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [63839, 63916, 18628, 42365, 18674, 18649, 33182, 36002, 53906, 118291, 120567, 100493, 47427,
    134906, 43573, 258, 142348, 74036, 109151, 47304, 87188, 139971, 199263, 36160, 183724,
    206306, 24009, 47819, 205343, 43642, 18735, 48329, 151655, 274465, 65026, 141844, 242440,
    195814, 24087, 18819, 64217, 19674, 100793, 200234, 183857, 200667, 48432, 218359, 9117,
    161971, 29859, 200606, 102674, 113244, 94836, 65854, 89318, 229847, 96594, 89792, 75057, 317,
    88560, 27827, 203765, 43999, 7787, 206250, 144989, 120583, 250953, 56048, 181309, 74728,
    101240, 49927, 9200, 87220, 56705, 32898, 174938, 246536, 31657, 131628, 96356, 156966, 4158,
    66827, 2897, 140033, 80567, 133026, 11680, 231590, 283602, 217347, 51564, 147202, 215333,
    110455, 168316, 284814, 208863, 272279, 16927, 40390, 91437, 167667, 192312, 68547, 182822,
    180084, 231434]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 47278, 47243, 109091, 232911, 120567, 42365, 47304, 118291, 45453, 47427, 134906, 258,
    100493, 302, 7845, 205343, 64217, 88560, 36160, 19121, 31200, 183724, 31188, 43642, 18735,
    87188, 151655, 73629, 102455, 19674, 34063, 198869, 43999, 69222, 7699, 183857, 48937, 56048,
    108551, 161971, 242440, 194215, 200606, 195814, 89318, 231583, 86146, 69271, 100792, 203765,
    100811, 54499, 7787, 48432, 223492, 152386, 2322, 31657, 96357, 4184, 21914, 140033, 198342,
    160091, 99882, 3885, 72813, 93231, 217347, 51430, 185616, 245081, 282622, 32238, 232072, 6564,
    228015, 284814, 272279, 16927, 167667, 68546]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16, 63839, 47278, 109091, 63916, 24027, 45453, 53869, 43081, 108066, 53906, 30411, 74036,
    199263, 18485, 223095, 135039, 54105, 193608, 135045, 73629, 194227, 172672, 18735, 27827,
    64624, 7699, 200234, 36626, 195814, 89318, 135997, 70053, 231583, 46488, 54006, 131641,
    141844, 250953, 34298, 9113, 101240, 32898, 101601, 154655, 96357, 193563, 156966, 44617,
    212357, 209962, 67112, 233245, 72813, 231590, 76629, 238240, 215333, 104426, 143515, 62015,
    290281, 186543, 117262, 234821, 17664, 182822, 118237]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 47243, 78320, 105817, 68776, 27189, 24934, 47304, 134948, 204505, 42365, 118282, 118291,
    258, 45766, 105834, 24087, 100493, 232911, 18522, 205343, 53851, 36002, 47427, 64217, 134906,
    100447, 33864, 18735, 47467, 27704, 246001, 151655, 29635, 176471, 78426, 19674, 47988,
    140016, 100532, 36160, 206250, 119918, 175498, 29697, 63968, 19121, 77075, 8798, 46542, 88560,
    198869, 541, 139971, 7845, 183857, 212323, 8660, 163734, 79122, 183724, 73629, 176404, 76782,
    47952, 211859, 33909, 19481, 64690, 43642, 64913, 100811, 21222, 87188, 7787, 200346, 8567,
    74955, 1686, 155463, 151946, 48329, 135241, 204400, 54831, 34063, 100793, 203765, 54499,
    69222, 89019, 19629, 19488, 20407, 2254, 56048, 108551, 161971, 242444, 169563, 200592,
    195814, 180585, 244091, 34646, 94463, 44671, 102463, 54354, 45693, 85823, 48047, 144906,
    140501, 55491, 55957, 118535, 119940, 142826, 152386, 193428, 27971, 87220, 29859, 37032,
    85907, 94836, 131628, 220430, 171522, 166390, 176938, 160688, 10400, 3725, 211472, 71259,
    198509, 99886, 3859, 3885, 34801, 70791, 36131, 64908, 30807, 8206, 134819, 113666, 696,
    193640, 216544, 48432, 172662, 20434, 79729, 261038, 198307, 21359, 56023, 112018, 127750,
    230997, 161583, 9646, 9656, 66419, 27823, 83997, 188754, 200612, 98967, 184335, 92756, 34607,
    161620, 3332, 96356, 173173, 89355, 76561, 11256, 135975, 80499, 26836, 212494, 21914, 136609,
    93849, 57216, 57305, 156861, 11548, 66005, 140033, 109808, 206832, 155392, 71089, 204287,
    89792, 246131, 75057, 201990, 283602, 86757, 153032, 75771, 217347, 189580, 218693, 130509,
    245081, 270747, 61059, 282622, 155160, 88631, 51813, 224610, 32238, 78650, 232072, 264408,
    6564, 141404, 292673, 138320, 224820, 270682, 228015, 284814, 104682, 257325, 127701, 272279,
    270955, 124960, 16927, 289764, 167667, 209232, 264213, 163106, 275443, 174645, 243145, 113301,
    68546, 182822, 270619, 246597, 219790, 183155, 231434, 175348, 187459]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [32756, 47390, 7451, 73532, 18674, 120567, 141816, 53906, 24009, 1418, 47543, 142348, 109151,
    88520, 27408, 18805, 64104, 76584, 403, 77163, 125834, 44108, 43999, 200234, 70876, 151726,
    74728, 212709, 174938, 96594, 78770, 18699, 26312, 34298, 181309, 219527, 49927, 49124, 89087,
    56705, 69420, 246536, 65854, 98998, 99104, 57070, 149661, 93082, 160091, 80567, 71306, 11680,
    219190, 117037, 113102, 40390, 276235, 192312, 62893, 209368, 236796, 205642, 174841]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [32756, 32775, 132544, 7451, 18674, 30267, 18584, 141816, 120567, 83679, 33983, 53881, 24009,
    1418, 47543, 142348, 34426, 18805, 53973, 70876, 8280, 220244, 7576, 64104, 44108, 212709,
    174938, 96594, 24366, 70898, 21188, 43955, 109858, 31400, 125834, 43999, 111223, 27558, 43808,
    26579, 206053, 114045, 34299, 101472, 197606, 49060, 181309, 49927, 128770, 89087, 56705,
    69420, 9801, 246536, 65854, 111404, 96523, 112329, 160091, 80567, 71306, 3905, 93231, 219190,
    246398, 40390, 276235, 209368, 236796, 205642, 92033]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32756, 32775, 132544, 7451, 18674, 141816, 107664, 34426, 53881, 24009, 47543, 33983, 31188,
    142348, 7699, 8280, 31165, 111223, 220244, 7576, 64104, 64071, 77163, 43999, 36308, 197606,
    212709, 161367, 24366, 43955, 109858, 31400, 74970, 43808, 47885, 26579, 34299, 49060, 119983,
    49927, 89087, 246536, 106859, 111404, 96523, 112329, 93082, 3905, 93231, 246398, 23270,
    156134, 40390, 276235, 92033]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [32756, 47278, 18674, 141816, 64119, 107664, 69271, 1418, 151035, 47543, 33983, 31188, 45453,
    7699, 111223, 27558, 70876, 64104, 27526, 77163, 43999, 31200, 36308, 151726, 161367, 174938,
    24366, 78770, 180342, 28081, 26312, 34299, 2322, 48651, 89087, 9801, 120912, 129204, 111404,
    96523, 28728, 149661, 93082, 12605, 198342, 72813, 3905, 93231, 219190, 117037, 236427,
    113102, 124976, 230705, 276235, 225190, 159382, 236796, 92033]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [32756, 16, 78324, 47243, 105817, 132544, 109091, 24934, 47278, 190406, 118299, 118283, 24366,
    42365, 232911, 33983, 64104, 18522, 43663, 134906, 54079, 107664, 100493, 27558, 64217,
    111223, 78426, 246001, 36003, 64178, 100532, 36160, 27704, 47676, 31200, 77075, 212323, 8660,
    19481, 33909, 36308, 73629, 31188, 45453, 204400, 109858, 54354, 203765, 100811, 54499,
    187496, 163734, 180585, 54831, 77163, 100792, 69222, 7699, 47885, 74955, 152386, 106656, 2445,
    165464, 244091, 43642, 70791, 34063, 85823, 74703, 85206, 198869, 48047, 64913, 47952, 21222,
    8231, 21359, 161542, 9077, 128849, 242440, 48651, 9646, 27971, 27823, 194988, 195814, 161367,
    10329, 72545, 58713, 10400, 102463, 198342, 231583, 72813, 48060, 30807, 7689, 26545, 176404,
    69271, 76782, 113666, 149213, 56023, 34299, 211586, 1843, 204695, 168968, 83997, 113216,
    85907, 66477, 120912, 34607, 50394, 220430, 34658, 187587, 247416, 171522, 80499, 37293,
    28728, 86438, 252199, 112329, 89575, 42659, 93082, 3725, 93849, 172849, 57305, 41782, 83872,
    110147, 195778, 155392, 85197, 88220, 58470, 99882, 184481, 3905, 93231, 233434, 45166,
    260897, 141404, 292673, 138320, 220201, 279163, 224820, 68089, 147965, 247863, 291639, 124960,
    270489, 264345, 126651, 153780, 125085, 62497, 95676, 230705, 276235, 225190, 53189, 293272,
    264464, 235401, 174630, 159382, 163277, 243145, 258041, 287105, 182822, 76981, 270611, 274615,
    175348, 163693, 203589, 223349]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [68776, 45766, 258, 47467, 27189, 47543, 100447, 151035, 47427, 47988, 87188, 211859, 70876,
    176471, 47652, 88149, 204505, 33864, 135241, 64908, 27526, 134819, 183857, 26312, 56048,
    200592, 9801, 34646, 90198, 198509, 69177, 34113, 132807, 79122, 142826, 231003, 119983,
    108551, 161971, 169563, 149447, 200612, 161620, 76561, 188365, 135975, 166390, 89532, 177156,
    149661, 212494, 94463, 44671, 71089, 204287, 270674, 236427, 257325, 272279, 270955, 124976,
    105392, 236796, 246597, 287970, 183155, 293783]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [53798, 45766, 42336, 141816, 32775, 7451, 258, 27189, 18428, 106085, 47427, 34426, 47652,
    206250, 211859, 7576, 135221, 47988, 204505, 64071, 31165, 43955, 64908, 31400, 109881, 87188,
    54057, 43808, 220244, 56048, 49150, 206764, 44671, 69618, 19674, 48329, 36131, 135241, 1228,
    134819, 64529, 74970, 79122, 8688, 142826, 49060, 230997, 119983, 161971, 200424, 169563,
    200592, 151946, 200612, 161620, 188365, 135975, 34646, 89532, 94463, 57216, 114747, 199747,
    270955, 23270, 16836, 291671]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [53798, 139758, 42336, 18448, 85566, 258, 18428, 47317, 141816, 106085, 27189, 47427, 45622,
    34426, 64004, 121894, 100571, 7576, 204505, 64071, 31165, 36131, 135241, 43955, 31400, 109881,
    8688, 56048, 136421, 199573, 206764, 29730, 69618, 48329, 135326, 1228, 45693, 194385, 24487,
    49060, 119983, 161971, 173382, 200424, 135905, 149447, 161620, 2665, 90198, 11520, 10500,
    129284, 142759, 114747, 199747, 62064, 198021, 271921, 23270, 196987, 238120, 279316, 139210,
    291671]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [53798, 68776, 42336, 85566, 35418, 18428, 47317, 35974, 23987, 151035, 106085, 19327, 31482,
    7576, 64908, 64071, 135241, 8884, 252514, 273419, 79122, 8688, 49150, 84736, 140284, 90198,
    69618, 34029, 43955, 34113, 27526, 1228, 45693, 194385, 88093, 100249, 24487, 142826, 72026,
    49060, 119983, 101975, 86363, 135975, 11281, 112981, 2665, 89528, 94463, 76411, 142759,
    271921, 286336, 291671, 293783]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 47243, 78324, 180194, 105817, 47278, 109091, 68776, 190406, 30411, 23987, 35418, 53855,
    100485, 43081, 107664, 78770, 134906, 483, 18735, 64104, 45453, 302, 189481, 78426, 47543,
    64913, 36160, 29701, 100447, 100620, 85206, 24183, 94624, 183899, 26385, 252514, 151726,
    77163, 54582, 69222, 83790, 132851, 696, 226633, 183724, 45693, 176404, 100811, 132807, 7699,
    31200, 8567, 73629, 27526, 180342, 71579, 74695, 77075, 189364, 36308, 10735, 172672, 48651,
    48060, 36358, 194385, 33909, 174894, 71971, 142826, 177011, 25231, 183048, 3725, 90198,
    231590, 95419, 64908, 34113, 8198, 89019, 36626, 20407, 101136, 223492, 49066, 206715, 193428,
    2445, 194215, 101975, 168632, 9801, 180585, 92978, 34607, 89355, 44558, 86363, 220430, 165178,
    176959, 149661, 90162, 93082, 10506, 66005, 220347, 231583, 34396, 72813, 93231, 70791, 54006,
    69271, 100792, 113666, 26312, 145053, 79729, 152386, 106656, 2322, 128849, 1843, 181727,
    195814, 149447, 85907, 101601, 187706, 34589, 120912, 12991, 50254, 156784, 76561, 50373,
    50394, 44617, 89528, 177156, 4184, 20914, 25394, 94463, 11465, 177316, 172849, 189317, 41782,
    83872, 155406, 108377, 184481, 122569, 77779, 173339, 78529, 291469, 75770, 205526, 217347,
    250533, 213214, 173887, 149969, 39240, 258705, 236336, 282622, 285880, 238082, 124200, 224610,
    78650, 227707, 279464, 165038, 247133, 292673, 52508, 193905, 208815, 117037, 270674, 228015,
    32416, 251644, 124976, 285256, 126651, 156196, 150322, 117419, 62497, 91647, 276235, 225190,
    53177, 258041, 236768, 105417, 236796, 287970, 40973, 264534, 149105]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [74833, 24934, 63870, 73532, 53869, 24070, 105834, 33864, 45766, 63968, 18485, 108066, 118282,
    74036, 160601, 54105, 47390, 64015, 119337, 64350, 47573, 140016, 193608, 246001, 18522, 541,
    64556, 630, 31364, 24229, 64624, 140011, 216065, 28081, 106178, 47467, 135241, 54831, 119920,
    70876, 163734, 10400, 57124, 329, 48852, 204414, 54354, 48047, 134819, 79035, 8660, 64707,
    31482, 194227, 55491, 169563, 89318, 190840, 187587, 71306, 95353, 12814, 183668, 46488,
    92612, 113726, 76584, 1418, 26412, 231440, 55957, 87612, 20460, 55610, 231003, 161583, 113751,
    254449, 101549, 135910, 80306, 169983, 89954, 112256, 34646, 120062, 170022, 136588, 133292,
    2824, 160008, 209962, 238013, 101875, 70157, 67112, 233245, 58499, 140896, 232864, 30100,
    130509, 171752, 130588, 133530, 153375, 215333, 287606, 219190, 143515, 138320, 186543, 68301,
    126485, 234829, 209258, 248819, 105392, 218133, 105671, 118237, 187459]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [24934, 73532, 204505, 119117, 232911, 45766, 42365, 205343, 24070, 47304, 105834, 63968,
    118299, 118282, 33864, 18522, 160601, 100532, 47573, 7845, 33983, 29635, 140011, 27558,
    246001, 64217, 151655, 19121, 79035, 212323, 8660, 1686, 34063, 203765, 47952, 541, 19629,
    70876, 163734, 74955, 10400, 102463, 43642, 47467, 135241, 54354, 198869, 76782, 160645,
    28081, 231448, 55491, 169415, 113740, 55957, 9077, 242440, 169563, 135910, 244091, 190840,
    34646, 89575, 44671, 257405, 58470, 99882, 69177, 31188, 204400, 54831, 24617, 85823, 54405,
    48047, 134819, 113726, 54499, 1418, 7787, 140501, 21359, 161542, 231003, 27971, 254449,
    161367, 92756, 161620, 89954, 10329, 171522, 58713, 21914, 140033, 70157, 140896, 3905, 57593,
    86757, 30100, 25866, 236230, 130509, 78124, 32238, 264188, 232072, 219190, 141404, 138320,
    127701, 271921, 247863, 291639, 68301, 230705, 105392, 187459]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32756, 35982, 232911, 85566, 42365, 24366, 7576, 18522, 33657, 19327, 54079, 212322, 118299,
    118283, 246001, 79035, 18428, 36003, 43663, 108066, 74036, 27558, 8660, 47317, 203765, 163734,
    74955, 33983, 43642, 64217, 135241, 109858, 34063, 48047, 47952, 64529, 79199, 31482, 161542,
    28126, 9077, 242440, 49150, 102463, 209962, 69177, 106197, 34029, 48852, 54354, 30807, 85823,
    54405, 198869, 76782, 54499, 8884, 21222, 19744, 273419, 149213, 21359, 34299, 195797, 92641,
    84736, 11281, 10329, 72545, 171522, 10400, 89575, 57305, 156861, 67009, 101875, 58470, 99882,
    143497, 271707, 141404, 138320, 271921, 186543, 291639, 206205, 264345, 95676, 230705, 286336,
    289193, 187459]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [74833, 63870, 204260, 73532, 42365, 119117, 232911, 27264, 47015, 35982, 18485, 85558, 108066,
    54105, 64015, 119337, 74875, 36003, 74036, 47573, 106072, 33657, 35991, 64556, 18428, 27238,
    106178, 47317, 24229, 64624, 71702, 33983, 69177, 47793, 160645, 79035, 189379, 235638, 31188,
    1139, 48852, 135241, 204414, 7689, 24617, 26545, 54499, 19744, 64813, 31482, 55951, 127098,
    151892, 49150, 169563, 120062, 102463, 209962, 95353, 58470, 28294, 34029, 54358, 54405,
    119920, 113726, 64529, 71724, 94715, 76584, 1418, 36423, 26412, 163734, 167926, 273419, 64707,
    55610, 79752, 161542, 161583, 195797, 9249, 135910, 92641, 80306, 161367, 210015, 72545,
    58713, 58194, 57130, 20950, 89587, 58222, 160008, 184337, 57305, 67009, 67112, 187678, 140896,
    3905, 31589, 232864, 123861, 78124, 61420, 215333, 31069, 219190, 251056, 271921, 186543,
    43364, 248576, 216506, 289193, 83532, 118237]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [33840, 78324, 43511, 47243, 18337, 188520, 42365, 68776, 119117, 35916, 18428, 47317, 134934,
    109091, 53855, 47366, 24376, 33983, 35418, 83726, 111250, 64371, 23987, 85566, 24035, 68876,
    30295, 109454, 53920, 18864, 53965, 7576, 69177, 134906, 127168, 107664, 100485, 27238, 29806,
    119903, 19327, 135053, 154546, 128517, 229661, 78953, 169480, 54358, 7689, 183757, 189868,
    73597, 100792, 33657, 46542, 212322, 8407, 43955, 1187, 109858, 190245, 1434, 74703, 1357,
    33909, 47793, 77075, 133209, 26573, 183339, 183843, 34113, 54702, 8746, 30530, 64529, 164366,
    163734, 160572, 29730, 1139, 70789, 128053, 100811, 64518, 88367, 919, 73555, 85206, 194385,
    8884, 65026, 48060, 48146, 273419, 79122, 54388, 20048, 101595, 140078, 54405, 70974, 189379,
    206850, 184282, 128849, 20573, 49150, 88970, 188592, 44193, 92641, 165464, 69785, 46052,
    195814, 84736, 64738, 34029, 112857, 85866, 181578, 127504, 161542, 211586, 152386, 106656,
    32892, 120851, 127750, 9077, 164858, 2445, 194988, 135939, 197594, 101955, 113797, 200558,
    161526, 48578, 48593, 57732, 199050, 199071, 98792, 102030, 88604, 114313, 177425, 207073,
    175010, 169736, 50838, 121051, 58190, 26855, 108358, 90162, 24870, 172853, 145458, 25452,
    175667, 90245, 67011, 37925, 13075, 126080, 102576, 34396, 90388, 231600, 76631, 1656, 223437,
    184317, 79848, 69434, 119285, 152250, 112060, 96270, 10995, 65777, 56317, 95059, 173165,
    233633, 231508, 197641, 57914, 49549, 49558, 31908, 3354, 96419, 49580, 212013, 95165, 4108,
    86374, 72545, 101720, 3445, 189280, 58664, 80541, 184400, 30481, 126044, 66832, 34695, 129259,
    3733, 10469, 46668, 189317, 69996, 156861, 170068, 99184, 136188, 71286, 114539, 97004,
    133026, 238013, 101875, 58470, 72790, 97069, 231583, 184481, 4262, 34770, 95367, 231590,
    21176, 102657, 25272, 173198, 86207, 151985, 112107, 37688, 120912, 113274, 89355, 166475,
    56418, 50394, 101751, 93829, 190309, 58237, 161875, 58308, 56441, 86475, 83872, 83888, 66028,
    85197, 28869, 50493, 173339, 184600, 243435, 60147, 203949, 227367, 292246, 248237, 231619,
    115652, 60178, 238997, 173793, 103104, 194812, 278696, 231689, 222663, 182672, 146721, 231702,
    231726, 231734, 291153, 112456, 283314, 185536, 282418, 176076, 130370, 29050, 221009, 192965,
    213143, 173856, 185616, 123918, 283095, 293704, 264602, 213155, 60712, 233076, 213214, 173887,
    60743, 208021, 60784, 39240, 103565, 111747, 194550, 178600, 147015, 247768, 61078, 173056,
    228701, 263029, 190346, 197858, 78124, 74781, 238170, 180866, 173958, 258732, 61210, 231973,
    287464, 110441, 134691, 147140, 81994, 238082, 185957, 232025, 124200, 32238, 27063, 107986,
    232072, 213422, 178829, 51974, 232814, 252782, 232153, 52096, 116609, 225575, 256348, 241695,
    82493, 232817, 165199, 112668, 190064, 158738, 116934, 6623, 34929, 16311, 232596, 6769,
    232288, 286242, 291259, 237144, 68089, 196872, 126449, 131106, 226392, 236999, 144743, 62175,
    34983, 169069, 271921, 118954, 35007, 228075, 206205, 188058, 232415, 155248, 293385, 255256,
    131199, 289892, 264790, 143704, 174358, 210457, 211169, 230557, 284178, 174385, 232467, 52729,
    186710, 229308, 192119, 254540, 148189, 52853, 73996, 265979, 293358, 239516, 250838, 88686,
    243928, 243948, 68433, 154018, 253487, 62833, 53127, 179501, 225190, 163106, 254190, 199785,
    93598, 264861, 83235, 254507, 288148, 17457, 163211, 93605, 203252, 91805, 179598, 219990,
    23499, 190141, 292989, 291437, 264885, 209527, 255415]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [63433, 287970, 187276, 264924, 218247, 40953, 172644, 269791, 253993, 63761, 154482]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 63818, 180194, 111626, 26160, 105817, 47286, 105881, 47278, 36003, 204260, 214242, 190406,
    78753, 232911, 74036, 78749, 302, 204523, 18760, 139764, 64104, 31188, 106072, 35982, 134420,
    483, 42422, 36160, 68939, 142135, 45453, 281357, 134994, 125759, 79035, 68987, 33992, 26708,
    77163, 8780, 8800, 1180, 48852, 160636, 206440, 108262, 73629, 31482, 8198, 83790, 65424,
    131523, 69327, 43642, 106197, 24208, 45693, 176404, 36308, 183724, 101435, 10735, 1843,
    142620, 26545, 106361, 88093, 183899, 190887, 231032, 200010, 65598, 11909, 233612, 37673,
    142759, 107778, 180342, 94715, 24680, 8985, 20407, 232956, 55937, 87585, 79729, 101197,
    176790, 28126, 101369, 9249, 169563, 188963, 122065, 72518, 2711, 206830, 99763, 236924,
    44715, 102908, 203783, 177347, 58758, 69531, 136253, 101899, 127936, 136767, 31589, 54006,
    106342, 113666, 195217, 30910, 142826, 19804, 206715, 101049, 193428, 111291, 1932, 113216,
    10302, 114769, 205439, 216641, 159981, 12991, 28604, 110968, 106864, 156784, 197579, 86363,
    12313, 11281, 112282, 80499, 142668, 145717, 44617, 181757, 102356, 24819, 11419, 93082,
    246366, 11465, 41778, 44692, 57407, 102951, 140872, 77779, 156887, 232934, 209982, 72813,
    133459, 107231, 255522, 267979, 132328, 229688, 236141, 233039, 265007, 282279, 236193,
    264292, 185699, 123971, 60845, 153156, 75833, 249935, 81856, 137962, 76693, 61420, 264189,
    265879, 160807, 31069, 131033, 52508, 167370, 224820, 240469, 6800, 186413, 32416, 251056,
    117135, 259365, 233116, 186543, 233130, 274923, 232632, 228158, 156188, 233173, 214726,
    215448, 230637, 62497, 255315, 35209, 194648, 261859, 249089, 264485, 286336, 285186, 235040,
    262305, 17936, 289193, 76445, 240618, 187385, 163614, 159684, 144854, 149105]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [43039, 78308, 68799, 26133, 74833, 165, 47015, 18485, 43566, 88034, 204540, 74875, 70645, 236,
    100447, 78770, 43081, 180380, 252514, 106178, 127069, 41343, 64015, 47987, 85712, 151648,
    35991, 189151, 64813, 118403, 139846, 165227, 108066, 26412, 205985, 160645, 167926, 71971,
    49066, 56666, 182464, 114050, 120062, 11389, 11435, 120073, 140739, 10506, 209962, 41559,
    211893, 25012, 85922, 70806, 113495, 113726, 19397, 142155, 71724, 64707, 66360, 56059,
    184084, 190753, 89338, 114602, 207022, 86402, 89587, 95353, 50505, 232864, 5602, 103714,
    132385, 233523, 291741, 107359, 292581, 251663, 43364, 199465, 265574, 262630, 263304, 228481,
    83532, 148953, 287147, 105671, 105692, 108447]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [32756, 68785, 26129, 78308, 7284, 42336, 132544, 24366, 74875, 236, 204540, 180380, 8660,
    43663, 85573, 64071, 198869, 64406, 1054, 111931, 85712, 56666, 211893, 113495, 8110, 8688,
    56131, 136421, 11435, 64130, 100865, 85823, 142155, 149213, 34299, 72026, 184084, 106859,
    76561, 135975, 34658, 140284, 2665, 58651, 86402, 89575, 11389, 21914, 89587, 41559, 88220,
    271707, 291741, 141404, 107359, 138320, 142072, 53200, 270611, 159635, 180186]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [181196, 70598, 87170, 68785, 7314, 74833, 42336, 132544, 7588, 43621, 24366, 204530, 85492,
    47468, 74875, 109486, 63902, 100571, 43663, 64341, 64130, 47987, 85712, 180327, 8688, 135326,
    26477, 78864, 119918, 34658, 122296, 181430, 41343, 48099, 85823, 198869, 113495, 212382,
    34299, 155610, 19953, 114207, 184084, 176869, 246121, 181317, 114602, 235112, 140714, 86402,
    11350, 89575, 170035, 20914, 89587, 138320, 186515, 68287, 53200, 270619, 172524]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [181196, 70598, 7314, 42350, 74833, 26129, 63902, 63937, 70637, 18485, 24366, 105834, 73532,
    180396, 78770, 47468, 64341, 252514, 47015, 43081, 43663, 47987, 106178, 35991, 47492, 48099,
    119918, 26412, 172158, 140782, 85505, 18573, 41343, 64130, 189151, 26477, 167926, 31243,
    20871, 133267, 10506, 77061, 25012, 27526, 113712, 19397, 71724, 118403, 139846, 267259,
    56059, 176869, 246121, 140206, 174968, 189980, 114602, 180602, 11350, 42626, 170035, 42682,
    89587, 140739, 34353, 89662, 11520, 103506, 22885, 16167, 45739, 236880, 270619, 179795,
    172524, 83532, 148953, 94106]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32756, 16, 68785, 63818, 7284, 111626, 42336, 132544, 139758, 53798, 18466, 214242, 24366,
    36003, 18786, 139770, 100532, 47278, 43621, 232911, 74875, 483, 7588, 78749, 45622, 64217,
    77163, 8660, 78753, 7567, 125759, 71556, 85573, 64104, 85712, 76191, 180380, 100571, 42422,
    160636, 43663, 204530, 64130, 64071, 108262, 19481, 25065, 69327, 47885, 100249, 31188,
    100865, 48126, 55003, 198869, 36402, 36308, 74955, 73629, 24487, 1843, 114193, 33992, 107778,
    24222, 27704, 85823, 25087, 8688, 214334, 28124, 205372, 56131, 233612, 199573, 114060, 10302,
    140284, 11435, 189297, 200968, 203785, 177347, 209982, 142759, 45453, 68939, 26731, 176404,
    106342, 34299, 155610, 166134, 136421, 49938, 163823, 113216, 188963, 42557, 106859, 159980,
    28604, 154678, 110968, 106866, 34658, 112981, 10329, 250178, 140714, 2665, 58651, 86402,
    247416, 142658, 126031, 58147, 136552, 10400, 89575, 133265, 93082, 11520, 58339, 44715,
    57407, 120869, 155392, 88220, 99882, 102599, 93189, 125891, 136753, 260897, 141404, 162868,
    199747, 138324, 247191, 117135, 270888, 264345, 228158, 213706, 156235, 62497, 255315, 53200,
    245473, 246249, 205136, 243145, 197225, 286336, 285186, 179692, 159633, 40896, 76445, 172524,
    264974, 284871, 118194]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [74036, 134994, 134420, 78308, 236, 70711, 111931, 8110, 33610, 45693, 48090, 1054, 142155,
    31482, 48633, 211893, 24617, 113495, 64406, 30910, 72026, 49927, 195797, 86363, 21914, 41559,
    118613, 72813, 12823, 238136, 131033, 246504, 233116, 274923, 7159, 215448, 52839, 243038,
    274189]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [279, 111223, 78426, 78308, 141816, 41235, 7499, 24934, 236, 166081, 70711, 54079, 8110, 106085,
    30910, 48090, 69294, 1054, 33584, 211893, 54006, 135221, 1247, 109881, 113495, 64406, 54499,
    111931, 203797, 44371, 9573, 49060, 119983, 48633, 49957, 86363, 37293, 114653, 41559, 129284,
    72813, 12823, 238136, 246504, 233116, 153780, 7159, 215448]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [71491, 190389, 18760, 74036, 160555, 78308, 141818, 41235, 200285, 134994, 24934, 74071,
    111931, 119983, 18698, 1247, 44107, 48090, 69294, 211367, 112914, 1824, 72213, 127936, 135221,
    93813, 100954, 1054, 54499, 56666, 49927, 48724, 176898, 140222, 133700, 37293, 94438, 177178,
    20155, 114653, 129284, 118613, 264327, 233497, 128467, 70408, 255627, 270152, 68315, 52839,
    272389]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [181196, 71491, 18760, 47468, 134994, 24934, 134420, 160555, 18698, 1247, 8731, 302, 48099,
    135221, 93813, 100954, 76801, 30910, 19953, 49927, 86363, 94438, 177178, 96898, 20155, 114653,
    264327, 131033, 128467, 233116, 255627, 270152]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [181196, 63838, 87170, 18370, 42336, 132544, 111626, 139758, 63937, 24934, 47278, 47341, 53798,
    63902, 24366, 71495, 43621, 18760, 85534, 47468, 36003, 18895, 160555, 100571, 7540, 31380,
    54524, 64341, 43663, 180380, 7588, 64130, 76994, 109486, 8396, 31188, 18698, 41343, 76191,
    85603, 100576, 111239, 74756, 8780, 108262, 180327, 78753, 47685, 203708, 181430, 45453,
    74071, 135221, 134994, 182496, 182975, 43642, 25065, 55001, 27861, 33992, 27694, 8169, 93813,
    26731, 8731, 69294, 48213, 26477, 119277, 114207, 239822, 69187, 8329, 94859, 85823, 36402,
    25087, 43873, 101159, 205372, 176869, 237994, 37293, 100865, 48126, 135326, 24208, 112143,
    27704, 1247, 100954, 198869, 106150, 88093, 8688, 106581, 20434, 128746, 136412, 34299,
    112195, 108543, 112914, 1824, 1843, 56131, 136421, 163823, 75111, 113216, 188963, 199573,
    84796, 242345, 89969, 72533, 34658, 140714, 58060, 96504, 189297, 200968, 177347, 48099, 1228,
    26545, 74970, 36308, 112878, 212382, 159912, 31243, 121983, 48492, 240750, 101197, 214334,
    140222, 80348, 222520, 84770, 49352, 127117, 233623, 98916, 102767, 79939, 25309, 30450,
    95087, 75211, 56371, 106859, 159980, 12991, 28604, 151513, 106866, 145387, 102216, 160075,
    177100, 46635, 73699, 140256, 4118, 11281, 90061, 140284, 122296, 13055, 2665, 187536, 229527,
    145717, 252199, 66812, 136552, 142685, 25395, 94438, 11435, 42682, 133265, 93086, 177178,
    96898, 20155, 114653, 93091, 149535, 3754, 172158, 260816, 44692, 129446, 11520, 154828,
    34242, 44715, 229863, 212266, 229249, 86517, 44287, 181909, 218622, 266658, 120742, 218632,
    118690, 266926, 264590, 191551, 134675, 266232, 116037, 51984, 242232, 82159, 241610, 256759,
    104130, 168089, 147455, 52182, 227842, 271705, 241751, 264327, 261643, 61899, 247191, 128467,
    117135, 196892, 271978, 255627, 270152, 233196, 251703, 237183, 232425, 127438, 232634,
    225091, 179444, 273512, 53200, 197225, 285186, 179692, 40896, 76445]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 68785, 70600, 63818, 483, 7410, 18786, 78749, 47492, 139764, 100532, 100249, 27227, 7567,
    94601, 183899, 165225, 235112, 302, 64104, 36132, 47987, 154562, 114602, 45864, 21806, 99763,
    27325, 220041, 107778, 65422, 94715, 132943, 200010, 19953, 206727, 10302, 86363, 72518,
    247416, 142658, 126031, 20871, 103293, 215299, 131033, 245473]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16, 7284, 68785, 210818, 78773, 78308, 41235, 64217, 141818, 139770, 200285, 100532, 64104,
    48189, 44107, 154562, 76755, 7567, 168483, 48090, 125759, 19481, 48893, 119983, 250178, 18786,
    27227, 77163, 166134, 26525, 72518, 10329, 247416, 50862, 58147, 10400, 57407, 103293, 14834,
    260897, 162868, 110601, 270888, 217823, 245473]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [16, 68785, 70600, 41251, 210818, 78773, 41235, 111223, 141818, 47492, 111939, 200285, 100532,
    76755, 7410, 7567, 64104, 48189, 183899, 47299, 27227, 168483, 44107, 20277, 154562, 183015,
    94601, 27325, 36132, 47987, 94715, 165225, 204558, 10104, 26525, 206727, 176908, 247416,
    50862, 20871, 103293, 260897, 162868, 186459, 217823, 245473]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [70600, 73532, 78773, 74833, 7410, 141818, 26231, 53835, 188950, 111223, 70637, 47492, 139764,
    204260, 20277, 100532, 181394, 142135, 36132, 44107, 183899, 165225, 87381, 27227, 94601,
    77094, 200285, 84661, 154562, 132943, 10104, 183015, 99763, 47299, 27325, 189151, 107778,
    65422, 47987, 48246, 94715, 204558, 180556, 36521, 55916, 77495, 19953, 101408, 176908, 10929,
    162059, 21601, 12303, 95200, 20871, 141982, 269202, 103295, 118760, 215299, 120297, 124479,
    226324, 40196, 187065]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [181196, 70600, 23898, 7314, 42350, 180194, 26160, 105817, 132544, 111626, 18370, 63902, 70637,
    74833, 73532, 204260, 63937, 85492, 302, 53949, 41343, 18760, 64130, 47468, 18895, 139764,
    7540, 47492, 31380, 46771, 47620, 64341, 54524, 139863, 35982, 47987, 188950, 100538, 78864,
    190406, 180407, 100545, 127521, 252514, 43663, 100576, 47685, 8780, 119918, 118403, 108262,
    142135, 8331, 94666, 84661, 132943, 181428, 48099, 1180, 24208, 198869, 134994, 31243, 34468,
    27694, 107778, 26545, 24562, 107740, 94715, 188712, 24680, 181670, 200925, 10023, 20871,
    25395, 145826, 140782, 189151, 100954, 19397, 183899, 72170, 267259, 20407, 101197, 108543,
    19983, 141959, 232678, 95087, 145803, 21689, 140714, 42626, 170035, 42682, 133267, 93091,
    172158, 12544, 92803, 106197, 74895, 106342, 48280, 112878, 55924, 101435, 55937, 195217,
    120606, 195797, 212718, 176869, 246121, 9249, 48724, 188984, 181317, 37665, 222520, 160040,
    56825, 127117, 49441, 84829, 233623, 197564, 174968, 189980, 12258, 180602, 86363, 11281,
    13055, 75228, 252199, 11350, 102356, 89574, 96549, 96898, 99763, 34353, 41778, 129446, 11520,
    229863, 141982, 70074, 177347, 269202, 50986, 196403, 123787, 118760, 264588, 116037, 22868,
    196499, 141275, 275188, 120297, 124459, 116585, 191845, 104134, 226324, 16167, 45739, 261643,
    131033, 186378, 268765, 111543, 143637, 232425, 221592, 158961, 82741, 98022, 270619, 179795,
    166185, 274980, 172524, 148953]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [16, 63818, 87170, 7304, 24366, 36003, 47278, 35989, 255512, 41219, 55011, 106178, 204523,
    43081, 45453, 24048, 85120, 122065, 18485, 78749, 31188, 24457, 55028, 106581, 135713, 113740,
    181757, 64599, 33992, 36132, 54006, 83790, 70877, 36308, 181694, 214334, 28126, 205439, 10407,
    90122, 120110, 39180, 213249, 234835, 83532]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16, 63818, 87170, 63838, 24366, 36003, 43621, 7410, 100571, 47278, 31188, 45453, 83790, 180327,
    78749, 43642, 160636, 55028, 36308, 128746, 33992, 36132, 135326, 176404, 113666, 8688,
    106581, 212382, 113742, 181694, 200010, 214334, 155610, 1843, 114207, 75211, 205439, 122296,
    89662, 44692, 154828, 200968, 44715, 118690, 255522, 236141, 138320, 6800, 197225, 264485]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [87170, 63838, 24366, 7304, 24934, 47341, 36003, 43621, 7410, 85534, 180282, 100571, 47278,
    139758, 47299, 87381, 77094, 8642, 27227, 26231, 112143, 76579, 203704, 75039, 180327, 106581,
    10104, 155610, 20543, 27325, 64595, 69621, 33992, 131571, 135326, 48246, 55028, 36308, 204558,
    77226, 55916, 199573, 102767, 199554, 75211, 177300, 145387, 12303, 122296, 66812, 10407,
    70041, 200968, 44715, 50968, 124479, 147455, 138320, 202690, 196905, 265460, 197225]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [87170, 63838, 7304, 18649, 85120, 7410, 92403, 35989, 180282, 41219, 181503, 183821, 215721,
    195452, 106178, 47299, 8702, 18485, 26231, 24048, 77094, 106150, 142155, 206018, 87381, 54966,
    189366, 94896, 188291, 64599, 69621, 131571, 36132, 135326, 48246, 83790, 55028, 77226,
    113740, 10104, 131912, 79312, 66460, 199554, 84068, 205439, 177300, 66812, 10407, 10484,
    70041, 14574, 38802, 124479, 190236, 6800, 186473, 265460, 197225, 280695]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [181196, 70598, 188520, 23886, 180194, 7314, 26160, 204260, 7377, 105881, 105834, 18428, 47317,
    85492, 188557, 204523, 27238, 125760, 190406, 95974, 47366, 74833, 35989, 18485, 41313, 85566,
    53920, 88019, 302, 88034, 24376, 29730, 139764, 85120, 181464, 100593, 100620, 281357, 71738,
    106072, 100226, 113554, 181503, 188950, 43081, 134994, 121455, 220165, 54277, 154546, 69013,
    142135, 25018, 24406, 142155, 211381, 47987, 48024, 106342, 189151, 24562, 8725, 100954,
    85206, 100792, 131643, 131430, 19430, 45802, 128531, 252514, 139863, 187496, 107778, 113712,
    100811, 19855, 19205, 55011, 30570, 180396, 35590, 131791, 26708, 190247, 206018, 24457,
    188712, 47748, 106178, 65026, 68979, 19397, 26412, 189366, 70806, 214308, 94715, 106164, 1021,
    183753, 54582, 1353, 273419, 26545, 94666, 151454, 64813, 36227, 167926, 34029, 1180, 83790,
    65426, 54388, 92803, 189161, 66329, 101435, 126719, 75309, 222040, 48576, 55347, 141878,
    41466, 96186, 128937, 79647, 161958, 211548, 140526, 135713, 55937, 113740, 101136, 101179,
    200519, 127504, 142826, 145068, 9579, 44393, 28126, 101369, 223441, 161558, 206713, 111291,
    72390, 35535, 9249, 76332, 49310, 239853, 240760, 65768, 190632, 169820, 189263, 28554, 84840,
    2535, 102816, 177055, 121051, 4201, 41744, 162093, 99134, 161875, 34695, 1992, 79611, 65473,
    200391, 114185, 24697, 131603, 98766, 233692, 65528, 111682, 20407, 190685, 216676, 1722,
    194890, 151892, 30910, 42878, 135819, 3252, 19983, 195590, 209990, 173402, 101408, 140206,
    189777, 9789, 206519, 56782, 119287, 232678, 79912, 84829, 157053, 95054, 96710, 233641,
    65827, 50702, 233738, 152037, 120899, 189952, 37692, 212238, 195535, 80047, 113274, 125989,
    114602, 12258, 49580, 122151, 21689, 11281, 126006, 136831, 37825, 184540, 80541, 42626,
    66827, 33079, 89587, 58222, 99763, 257128, 151092, 57207, 140739, 34353, 28798, 41778, 83902,
    25553, 149334, 41803, 211936, 25582, 102519, 85304, 216596, 67009, 79338, 131837, 211836,
    169088, 227065, 113822, 120861, 131564, 127242, 27990, 189202, 69434, 75156, 50073, 233619,
    57914, 99041, 86363, 12313, 50408, 175549, 177134, 34646, 169721, 37812, 2686, 114802, 44619,
    136547, 42674, 133267, 187630, 169857, 3733, 69996, 42898, 11510, 10484, 37491, 189984,
    180484, 121573, 66066, 99205, 122203, 55438, 20681, 127771, 50672, 57883, 197579, 233351,
    3526, 99847, 134455, 157022, 232709, 157080, 58852, 256429, 233779, 132071, 240885, 77846,
    93255, 233871, 240663, 233881, 250231, 115043, 233916, 195930, 190984, 191011, 122903, 233962,
    191066, 80879, 273448, 268848, 233968, 115215, 233993, 289019, 225839, 152557, 234031, 90746,
    272712, 122985, 4586, 252248, 276448, 229366, 234105, 142993, 235876, 288354, 269166, 13691,
    146240, 43317, 115380, 256096, 183449, 235903, 129744, 218953, 141021, 123123, 238788, 204850,
    146314, 177908, 185006, 268246, 212998, 212280, 269202, 14515, 227387, 277421, 225855, 127314,
    207878, 234181, 252625, 110250, 198358, 283314, 285399, 14831, 229688, 14920, 81781, 158221,
    171719, 128570, 123937, 103439, 5602, 213210, 173887, 39220, 236193, 103506, 293801, 178485,
    227456, 172321, 116123, 22885, 143228, 185733, 141244, 116221, 286883, 231880, 228701, 75833,
    110353, 180880, 264399, 185857, 265411, 110403, 275188, 70293, 231975, 190032, 234298, 217456,
    103714, 232784, 120297, 51974, 234309, 252782, 87945, 104043, 165314, 251521, 234428, 162683,
    234473, 291182, 257293, 288119, 104263, 234486, 73317, 238335, 290087]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [234543, 222769, 280040, 195349, 39814, 289735, 31069, 254012, 150724, 188015, 208770, 52508,
    117004, 264427, 249691, 6769, 141437, 121345, 32400, 62015, 111543, 247840, 68114, 190371,
    291329, 251078, 234630, 219601, 148030, 62175, 217761, 190082, 40190, 236485, 251685, 189070,
    62214, 221592, 255256, 131199, 186576, 186603, 269313, 199465, 124976, 179238, 234656, 105164,
    265979, 186794, 150097, 234716, 125177, 234725, 234736, 234757, 159226, 174495, 68461, 148357,
    87962, 198947, 186870, 168816, 97961, 17177, 261803, 234812, 234829, 234835, 148459, 192313,
    266036, 194648, 234895, 234906, 33497, 256951, 197129, 168191, 40658, 42763, 43479, 94263,
    110824, 259576, 148791, 187172, 274584, 95798, 236880, 125653, 255415, 179795, 30226, 209588,
    17925, 282034, 241957, 68609, 255446, 197376, 63525, 154337, 160369, 198219, 40973]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 18394, 78324, 7284, 7340, 63818, 18337, 26133, 23947, 105817, 47278, 47286, 73532, 26185,
    64178, 193263, 71526, 29701, 85505, 24129, 63902, 108066, 46490, 142306, 74064, 131354, 63870,
    24173, 45453, 47015, 100503, 69177, 109099, 46507, 33505, 78770, 24207, 255512, 54006, 194002,
    223095, 244705, 134795, 47079, 176552, 85573, 77061, 54838, 43652, 1971, 150751, 41399, 1418,
    45789, 43943, 731, 43809, 43779, 135200, 24962, 27526, 27426, 176404, 1240, 29752, 100909,
    8798, 11419, 57197, 120681, 210028, 164261, 106210, 26348, 26280, 48072, 119920, 106157,
    194385, 20277, 76584, 235525, 155489, 140427, 140442, 159898, 200382, 211583, 10711, 77359,
    227092, 48909, 127098, 10045, 113805, 223437, 133854, 211601, 187580, 9724, 88974, 96194,
    194978, 25244, 26657, 55821, 11933, 26794, 87727, 34551, 154655, 86258, 232965, 2711, 42647,
    136604, 126909, 93086, 142896, 107001, 215673, 136631, 75390, 187647, 77397, 156879, 212025,
    187731, 10514, 886, 8884, 71724, 154590, 36850, 131843, 181558, 175516, 128908, 144413, 98724,
    235152, 125799, 189526, 195681, 135784, 156703, 168535, 94896, 188984, 37098, 169983, 169988,
    79535, 187698, 92970, 96742, 49510, 106864, 225399, 110061, 92783, 21648, 21746, 86384, 35671,
    107914, 250136, 3577, 136525, 102357, 206830, 212507, 25519, 70106, 66975, 37909, 11647,
    152427, 235301, 262411, 288130, 97461, 223887, 166874, 157643, 111762, 208108, 236329, 116267,
    287435, 15250, 237552, 249453, 292422, 130988, 218963, 68216, 138601, 285607, 213869, 30207,
    62827, 275913, 248767, 248835, 63295, 244289, 117970, 139242, 245729, 276254, 148900, 197349,
    245746, 181390, 261980, 83532, 139515]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [33844, 32799, 78739, 35966, 63916, 70634, 111644, 18401, 100446, 7440, 27463, 8151, 43598,
    26370, 7396, 33864, 18910, 229661, 24512, 369, 48357, 64908, 24548, 108120, 109886, 55309,
    18801, 77089, 34112, 1207, 8176, 27827, 88862, 45468, 174879, 206440, 228587, 106603, 9996,
    10120, 128090, 49213, 41433, 248021, 33249, 174939, 131956, 89344, 132681, 111439, 46116,
    25425, 235498, 140381, 56469, 71306, 231100, 271617, 255613, 274456, 193544, 148975]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [23987, 42365, 68776, 78749, 63878, 63916, 70634, 7478, 35982, 111644, 18401, 35474, 140016,
    18801, 24318, 85630, 26370, 7396, 24512, 64306, 135166, 156600, 229661, 54862, 79035, 100865,
    77089, 64908, 74695, 47971, 26294, 54866, 174879, 164366, 55063, 9996, 10120, 188592, 12663,
    53855, 34113, 1207, 8198, 27827, 54883, 206440, 88471, 49816, 1843, 199071, 198463, 248017,
    20667, 11170, 50715, 131957, 261070, 10317, 111439, 46116, 102393, 195660, 219869, 140381,
    216947, 278935, 166911, 230087, 258705, 271617, 255613, 23251, 117187, 274456, 263532, 98506,
    95847]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [33840, 7304, 23987, 78749, 68776, 42365, 7478, 35982, 111644, 176451, 8151, 85630, 33183,
    24048, 41343, 74695, 87381, 47492, 35474, 79035, 64706, 8407, 48146, 109886, 164366, 154707,
    206850, 188592, 12663, 1207, 113666, 54242, 174879, 189852, 98719, 94749, 197594, 184246,
    106385, 198463, 248017, 131957, 12281, 11350, 110069, 170035, 12544, 189917, 271617, 263454,
    232817, 167370, 240469, 23251, 62833, 263532, 98506, 95847]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [33844, 63795, 32799, 7304, 33864, 24027, 7440, 35474, 18401, 134934, 225935, 8151, 176451,
    87381, 369, 32876, 63916, 70634, 7396, 36038, 24048, 108120, 88862, 54883, 188592, 8407, 1207,
    8176, 181092, 109886, 45468, 27853, 88527, 98719, 94749, 106603, 206577, 34464, 248021,
    131957, 161666, 89344, 111439, 110069, 170035, 25425, 12544, 235498, 226060, 12663, 231100,
    274456, 193544, 98507, 95847, 148975, 83557]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [33840, 16, 78324, 18337, 63818, 26133, 42365, 68776, 111626, 105817, 78749, 47286, 47278,
    64371, 23987, 43511, 47015, 53855, 109091, 35982, 85505, 7478, 108066, 63870, 69177, 45453,
    33983, 41343, 193600, 35418, 78770, 19327, 118403, 483, 79035, 77061, 223095, 43779, 29701,
    70974, 108262, 70877, 1187, 74695, 1139, 70789, 54006, 34113, 8198, 128053, 43943, 71724,
    113666, 195660, 10506, 21035, 10514, 100923, 48852, 48146, 24962, 27526, 119920, 183899,
    197594, 190887, 101197, 56059, 56126, 193428, 128770, 199071, 188592, 237040, 26794, 86258,
    2711, 181757, 206830, 102393, 44692, 187647, 212025, 70081, 140381, 12663, 24208, 176404,
    194385, 8884, 176790, 200010, 195681, 25182, 128849, 195797, 10793, 255665, 194978, 188963,
    98784, 3293, 114078, 114769, 154655, 106864, 34634, 177425, 12281, 86384, 184414, 42587,
    250136, 24819, 90122, 11419, 190309, 212507, 46660, 38834, 155068, 232864, 107227, 282418,
    255550, 233078, 236164, 185699, 258705, 141217, 116267, 263029, 237552, 110441, 82508, 6469,
    16167, 167370, 258336, 240469, 143637, 237833, 23251, 228075, 68227, 82741, 265574, 195426,
    108965, 274391, 235040, 262305, 23702, 98506, 83532]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [7284, 23947, 18401, 63902, 24512, 24207, 46490, 204540, 64104, 100447, 111232, 85573, 150751,
    255512, 156600, 45789, 43809, 73532, 142306, 1240, 64707, 204558, 43652, 140414, 77089, 27426,
    47971, 1418, 174879, 8985, 154707, 206685, 231032, 223437, 246621, 211601, 9724, 88974, 26657,
    232965, 136631, 187731, 27827, 36308, 125799, 49816, 127098, 10045, 133854, 135510, 188984,
    25244, 80631, 87727, 34551, 225399, 92783, 35671, 136525, 46116, 136604, 215673, 235290,
    66975, 37909, 41559, 75725, 236329, 292422, 16113, 119661, 16609, 68214, 156339, 198420]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [78308, 47243, 119117, 78753, 36003, 24512, 43566, 139784, 7576, 46490, 100447, 24207, 64104,
    111232, 77075, 236, 214242, 204540, 64707, 73532, 100485, 18760, 8407, 77089, 8780, 206440,
    246621, 88970, 113216, 101751, 11389, 25452, 41559, 31188, 211893, 919, 54405, 106361, 1418,
    174879, 8985, 36308, 112857, 231032, 161542, 135510, 184084, 89355, 112256, 80499, 136604,
    236924, 170068, 265007, 271921, 62833, 83199]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [47243, 7304, 7340, 41219, 78753, 63902, 111250, 7576, 47468, 24048, 24129, 77075, 33909, 73532,
    47492, 18760, 133209, 194002, 8407, 255512, 181428, 48099, 43809, 154707, 133854, 88970,
    25452, 18573, 64599, 183843, 919, 41399, 106361, 36308, 181670, 48593, 184282, 113216, 188984,
    26657, 180602, 207073, 95200, 80499, 110069, 11520, 12544, 192965, 123918, 265007, 261460,
    197858, 246862, 292422, 255592, 232817, 62833, 94106]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [47243, 7304, 23947, 7340, 41219, 74064, 63902, 47468, 24048, 24129, 100503, 24207, 194002,
    47492, 85573, 33909, 73532, 46490, 255512, 45789, 181428, 142306, 48099, 69621, 8407, 1971,
    27426, 1418, 43809, 154707, 227092, 133854, 122058, 88974, 74143, 232965, 136604, 64599,
    183843, 41399, 54242, 174879, 8798, 181670, 125799, 223503, 223437, 34464, 184282, 211601,
    96194, 94896, 188984, 26657, 180602, 95200, 21746, 136525, 110069, 57197, 136631, 12544,
    156879, 37909, 123918, 292422, 255592, 263454, 232817, 104357, 62833, 244289, 141602]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [33840, 18337, 7304, 47243, 68776, 23898, 42365, 105817, 111626, 7340, 43511, 73532, 47299,
    18573, 41219, 92403, 64371, 63902, 134934, 24129, 87381, 23987, 35982, 35418, 47468, 33983,
    53949, 53965, 69177, 47492, 41343, 180407, 18864, 215721, 181428, 18760, 24048, 54524, 78845,
    1434, 167947, 194002, 183821, 205378, 151697, 7540, 160572, 133208, 8407, 27694, 19701,
    255512, 189852, 187535, 43809, 1139, 74695, 85760, 70837, 70877, 33909, 70789, 106210, 113568,
    8780, 24680, 43779, 34464, 183843, 69621, 48144, 34113, 30530, 73555, 100987, 150389, 54242,
    98719, 31243, 48593, 188984, 160050, 64599, 48099, 27787, 106656, 189429, 181708, 195797,
    199071, 88974, 48724, 188592, 79312, 84736, 69399, 66460, 181317, 95087, 170035, 102393,
    195737, 145826, 70041, 120110, 70074, 41589, 24208, 128053, 48280, 77226, 112857, 181670,
    197594, 267259, 194859, 206850, 101197, 223437, 161542, 184282, 194978, 94896, 48823, 56825,
    12018, 49441, 79939, 69512, 114313, 79533, 114078, 262763, 197564, 174968, 177302, 131957,
    154655, 86258, 154658, 177425, 180602, 207073, 21746, 13055, 75228, 80497, 181757, 102356,
    89574, 96549, 90122, 110069, 25395, 126044, 231496, 20155, 127264, 149309, 12544, 190323,
    97004, 67623, 87908, 282418, 185616, 123918, 103565, 187817, 5844, 81798, 246862, 292422,
    255592, 272218, 124459, 116585, 124479, 226324, 280014, 124524, 120350, 52248, 232817, 16167,
    281444, 131033, 186378, 263607, 167370, 134409, 268765, 110486, 240469, 198678, 186523,
    186543, 238397, 82741, 243948, 265460, 62833, 53228, 62961, 17824, 17852, 141602, 218247,
    94106]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [63818, 76175, 78324, 47286, 85505, 47278, 63870, 100503, 74064, 8004, 111644, 108262, 226638,
    106059, 108066, 142306, 27526, 43104, 26794, 47015, 24207, 1971, 176404, 76584, 1418, 227092,
    133854, 149690, 100923, 24962, 94749, 193641, 127098, 189420, 184083, 169983, 199552, 20833,
    136604, 99871, 156879, 164261, 114539, 184357, 255111, 250127, 6469, 244289, 83532]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [18370, 76175, 63818, 42350, 78324, 35916, 70637, 78749, 47286, 43663, 128517, 63937, 85505,
    7576, 47685, 108262, 64130, 77075, 47278, 18649, 64529, 183724, 53855, 111250, 31380, 27526,
    88367, 47015, 1187, 919, 8746, 113666, 200558, 127750, 128770, 184083, 20871, 25452, 114539,
    213249, 6469, 112668, 83532]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [18370, 42350, 70637, 78324, 31380, 43663, 64130, 128517, 63937, 8746, 47620, 53855, 47685,
    111644, 71702, 77075, 41613, 64529, 226638, 111251, 180282, 18895, 26231, 131571, 92439, 8937,
    88367, 94749, 77094, 36132, 919, 69294, 48246, 33544, 10023, 200558, 131912, 127750, 44193,
    141959, 206764, 199554, 20871, 149690, 99871, 166447, 25452, 114539, 119718, 50978, 112668,
    293385, 244289, 280695]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [63799, 18360, 76175, 47286, 63937, 85505, 47278, 74064, 33183, 64130, 63870, 8004, 70637,
    142306, 71702, 100485, 27526, 64529, 64256, 226638, 107664, 24207, 8331, 1971, 200285, 92439,
    8937, 21397, 21420, 145125, 89614, 41613, 77094, 24962, 36132, 48246, 48269, 54923, 94749,
    33544, 9920, 193641, 133854, 20871, 136604, 149690, 99871, 12485, 24871, 156879, 164261,
    187655, 177225, 244289, 172493]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [33840, 32799, 18337, 7304, 7340, 23947, 43511, 47278, 47286, 73532, 41219, 85505, 63902, 92403,
    18565, 134934, 64371, 26185, 63870, 24173, 287, 113322, 24129, 87381, 176199, 84624, 47015,
    33183, 74064, 159835, 33505, 64216, 180407, 106059, 35474, 169480, 36038, 7719, 128517,
    151488, 8151, 100503, 69177, 8004, 255512, 100526, 7478, 142306, 176451, 78845, 215721,
    111644, 54242, 19701, 1434, 200179, 18864, 181428, 47492, 194002, 161241, 7540, 85573, 8598,
    41399, 33909, 151697, 133208, 47079, 43809, 24048, 135200, 48269, 20277, 206438, 43779, 98719,
    94749, 33190, 8407, 1971, 27526, 110852, 27853, 189852, 70837, 54923, 64706, 154707, 10009,
    188984, 75390, 24207, 64599, 48099, 24962, 200285, 48246, 29752, 19722, 8884, 1418, 32876,
    36332, 77226, 227092, 27787, 55271, 34464, 195797, 187580, 96194, 49213, 48724, 188592,
    171969, 26657, 11933, 26794, 56825, 131939, 199552, 131957, 166447, 57197, 156879, 187655,
    66056, 189917, 12663, 41589, 183843, 1063, 8869, 106210, 48144, 48280, 71724, 66291, 10674,
    197594, 77359, 206850, 182463, 127098, 184246, 106385, 223437, 133854, 135784, 49875, 189429,
    188636, 211601, 1933, 88974, 194978, 94896, 248021, 25244, 48823, 160050, 11998, 101664,
    49443, 12091, 145322, 79939, 95059, 129160, 194282, 129026, 79533, 57859, 177302, 66612,
    187698, 222459, 154655, 96742, 86258, 96799, 145691, 131987, 133013, 34634, 161666, 269841,
    160075, 74143, 177425, 12281, 180602, 21746, 86384, 20833, 121014, 3577, 218387, 11350,
    149690, 110069, 90128, 170035, 231496, 99871, 58294, 149309, 120110, 12544, 175665, 164261,
    184357, 226060, 187731, 31806, 216798, 67623, 87908, 250513, 248432, 81798, 121464, 292422,
    287468, 112575, 250127, 186102, 147470, 193477, 226324, 213508, 235231, 165347, 147700,
    263454, 104357, 186378, 138601, 138703, 110716, 192281, 265460, 17287, 53224, 244289, 98269,
    187161, 117970, 273533, 245729, 284222, 172493, 261980, 95847]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [63795, 76175, 63818, 35892, 24027, 33864, 7284, 27324, 24654, 183724, 45453, 64178, 106157,
    225935, 219008, 53835, 29701, 109886, 43943, 54883, 49275, 100467, 35982, 46490, 24222, 1207,
    176404, 150751, 24588, 88527, 168535, 184083, 10882, 169983, 163895, 89344, 112344, 77397,
    200968, 287435, 61688, 283854, 117187, 239496, 84525, 159567, 148975]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [23898, 63818, 47299, 76175, 47243, 111626, 42365, 27324, 24654, 47468, 108066, 64178, 41343,
    219008, 105817, 33983, 29701, 45453, 176404, 109886, 184083, 46490, 24208, 1207, 187535,
    101197, 168535, 169983, 197564, 110147, 190323, 70106, 66975, 41826, 282418, 255550, 123918,
    15250, 124459, 61688, 283854, 82508, 82741, 239496, 263532, 159567, 83532, 94106]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [63799, 23898, 76175, 18360, 35892, 47243, 47299, 111626, 42365, 27324, 108066, 64256, 43104,
    33983, 41343, 77094, 42509, 88367, 53835, 41613, 41381, 24208, 71702, 21397, 145125, 163895,
    197564, 273633, 110147, 177202, 136661, 70106, 41826, 82741, 239496, 263532]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [7265]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (4,1,2) (-5,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (4,1,2) (-5,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (4,1,2) (-7,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (4,1,2) (-7,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (4,1,2) (-5,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (4,1,2) (-5,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (4,1,2) (-7,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (4,1,2) (-7,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (4,1,2) (-5,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (4,1,2) (-5,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (4,1,2) (-7,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (4,1,2) (-7,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (4,1,2) (-5,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (4,1,2) (-5,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (4,1,2) (-7,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (4,1,2) (-7,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo5.R09.PosY
