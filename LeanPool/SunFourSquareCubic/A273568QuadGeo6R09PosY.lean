/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R09Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R09.PosY
/-- Packed bitset 0 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask0 : Nat := sunMask% [
  "33bb7fffff7g13/33fb7f33bbffb3fb7f37bbffffffff73bf7fbfbb7f3fbb7ff3ff7fffffffffbbff33bb7",
  "fb3bf7f7fbb7f33bf7fffffffbb3b7fbd3b5g13/99195fbffbff995fffd91bffffffffdb1d5fbf3b7f9f19",
  "5fffffffdddddfd9195f9f595f9d1f5fff3b7fbb3b7g13/bf19dfdf5dff7fdf5f3f195f1f19df9fd95f1f1",
  "bffffffff5f1d5fbf3b7fff1f5ffff95fdg11/9f99dfffff5f5f195fff3g129/33bf7fb59f7fd5dfff75df",
  "5f19995fffffff91d95f319bffffffff539ddfdf995f15995ff1fddf55dd5f51995f33bb7f919fdfdf9bdf",
  "33bf7fffffff333fffb5395fdf5dffffffff11395f111dff91f9ff3f3bffffffff531d5fdf1f5ffffffff1",
  "ff5fff7d5f51195f91195f999fdfff195f333bffffffff733b7fbd9ddff77fff75df5ff11f5f9139dff159",
  "5f159bffffffffdfdddfffffff55fd7ff9f9dfffffff51195f11195fb33fff5f1d5f733bffffffff3ffb7f",
  "b73b7fddfdff75df7fffffff1119ff9f597fd15bffffffff57fd7f9f197f555d7ff1ff7f557d7f51197f55",
  "5d7f911fff5f1d7f333b7fffffff333b7fbd9bdfffddff7fdf5f15195f9119dff1595f733bffffffff531d",
  "5f9f1f5f15197ff1f95ff55d5f51195f333b7f911f7fdf99ff777f7ffffffff33f7ff51f5ff55fff77ff7f",
  "151f5f111fdff77f7f111fffffffff5f1f5f9f1f5f3f7f7ff3ff7f555f5fd9ffdf131f5f9f1f5f5f1f5f77",
  "ff7fffffffff3b7ff5395ff5ddfff5df5ff33bfff999dg20/75ddfff195ff5195ff3fb7ff5dd5ff1595ff1",
  "19fff99fdfff5d5ff33b7ffffffff33b7ff73b7ff77g10/33ffff33bfffffffff37bg10/3f7fff7b7fffff",
  "fff3fb7ff77f7ff77ffffbbbfff77f7fff7f7ff33b7g128/33b7fb5397ff57fff75ff7f193dff1139ff917",
  "97f513bfffffffffbbfff9fb97f15397ff5fd7f55ff7ffffffff139ff913f7f5f397f3b3bffffffff373b7",
  "ff7197fdf5fff75df7f1519ff1519ff9d597f9d9bffffffff7f3f7f9f9fff15197ff5f97fddddff75197fd",
  "f99ff951fff7f3b7f373b7fffffffbbbfffb51fffd55dff75dfdf111d5f155ddf9bdddfbbbg10/3fd5fbf3",
  "f7f1f5d7ff3fd5fddfddf555d5f111ddff11f5f7f1d5f333f7g127/33ff7ffdfd5fd5fdff75ff5f919d5f1",
  "19ddff1fd5f11g10/539d5f9f9d5f159dfff9ff5f55df5f73bfff199d5f999fff5f9d5f33bf7g13/b519ff",
  "d57dfff5dfff1119ff93f9ff99f9ff111bffffffff531fff9ff9ff355bfff1f9ff557fff5119fff55dff91",
  "3fffdfdfff777g16/7195fdd5dff7dff5fffffff333bff935b5f3b3bffffffff531d5f9f197f15195ff5f9",
  "5f55ff5fffffff1919ffd55f5fff19ff777f7fffffff777f7fff5fdfd55ffff7df5f555f5f777ffff7ff7f",
  "555fffffffff575fffffffffd55f5ff5ff5f777fffffffff555f5ff55f7fffffff77ff7fffffff33bb7fb5",
  "995fd5ddff7fdf5f11995f55dddfdddfdf11fbffffffffd39d7fbf995f15995ff3f97ff7ff7f71dd7f1199",
  "7f999f5f5ff95f3fbb7ffffffff33b7ff7197ff75dffffff7fffffffff19fff3597g14/31d7fff1ffff75d",
  "7ff3f97ff77d7ff319fff75d7ff75f7fff197ff33b7g127/373bfff55dffffffff75dfdf333bff3119dg19",
  "/735ddfbf19df7519dff1f9dfffffff733bff3119dfffffff7f19df777g129/bf3b7ffd1d5fffffff75df5",
  "f115b5f337bff99d9df511bffffffff731d5f9f195ffffffff1fbff555d5f59195f11195ff11f5fffffff3",
  "33b7fffffff333b7fb73b7ff77fffffffff733b7f3b3bfffbfb7f73fbffffffff733f7fff7f7ff77b7ff3f",
  "b7g13/373b7fb33f7fff3b7fb33b7fffffff33fb7ff5197fd55dff75df7fffffff1f19ff9159ff311bffff",
  "ffff531d7f9f397f55fd7ff1f97f555fff55197f11197f913f7f5ffb7f333b7fffffff373f7fb73b7ff77f",
  "ffffffffbfbfff3f3bffb77b7f3f3bffffffff773f7fffffff377b7ff7ff7ff77fff777f7ff73fffb73f7f",
  "fffb7f373b7fffffff"]

/-- Packed bitset 1 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask1 : Nat := sunMask% [
  "33bb7ff7ff7ff7g10/33fb7f33bbffb3fb7f37bbffffffff73bf7fbfbb7f3fbb7ff3ff7fffffffffbbff33",
  "bb7fb3bf7f7fbb7f33bf7fffffffbb3b7fbd3b5g13/99195fbffbff995fff991bffffffffdb1d5fbf3b7f9",
  "f195fffffffdddddfd9195f9f595f9d1f5fff3b7fbb3b7g13/bf195fdf5dff7fdf5f3f195f1f19df9f595f",
  "1f1bffffffff5f1d5fbf3b7fff1f5ffff95fdg11/9f99dfffff5f5f195fff3g129/33bf7fb59f7fd5dfff7",
  "5df5f11995fffffff91d95f319bffffffff539d5f9f995f15995ff1fd5f55dd5f51995f33bb7f919f5fdf9",
  "bdf33bf7fffffff333f7fb5395fdf5dffffffff11395f111dff91f9ff3f3bffffffff531d5f9f1f5ffffff",
  "ff1ff5fff7d5f51195f11195f999fdfff195f333bffffffff333b7fbd9ddff77fff75df5ff11f5f1139dff",
  "1595f151bffffffffdfdddfffffff55fd7ff9f9dfffffff51195f11195fb33f7f5f1d5f333b7fffffff3ff",
  "b7fb73b7fddfdff75df7fffffff1119ff9f597f115bffffffff57fd7f9f197f555d7ff1ff7f557d7f51197",
  "f555d7f911f7f5f1d7f333b7fffffff333b7fbd9bdfffddff7fdf5f11195f1119dff1595f333bffffffff5",
  "31d5f9f1f5f15197ff1f95ff55d5f51195f333b7f911f7fdf99ff777f7ffffffff33f7ff51f5ff55fff77f",
  "f7f111f5f111fdff77f7f111fffffffff5f1f5f9f1f5f3f7f7ff3ff7f555f5fd9ffdf131f5f9f1f5f5f1f5",
  "f77ff7fffffffff3b7ff5395ff55dfff5df5ff33bfff999dg20/75d5fff195ff5195ff3fb7ff55d5ff1595",
  "ff119fff99fdfff5d5ff33b7ffffffff33b7ff73b7ff77g10/33f7ff33bfffffffff37bg10/3f7fff7b7ff",
  "ffffff3fb7ff77f7ff77f7ffbbbfff77f7fff7f7ff33b7g128/33b7fb5397ff57fff75ff7f113d7f1139ff",
  "91797f113bfffffffffbbfff9f397f15397ff5fd7f55ff7ffffffff1397f913f7f5f397f333bffffffff37",
  "3b7ff7197fdf5fff75df7f1519ff1519ff95597f9d9bffffffff7f3f7f9f9fff15197ff5f97fddddff7519",
  "7f9f99ff951fff7f3b7f373b7fffffffbbbfffb51fffd55dff75df5f111d5f155ddf9bdddfbbbg10/3fd5f",
  "bf3f7f1f5d7ff3fd5fddfddf555d5f111d5ff11f5f7f1d5f333f7g127/33ff7ff5fd5fd5fdff75ff5f119d",
  "5f119ddff1fd5f11g10/539d5f9f9d5f159dfff1ff5f55df5f73bfff119d5f919fff5f9d5f33bf7g13/b51",
  "9ffd57dfff5dfff1119ff13f9ff99f9ff111bffffffff531fff9ff9ff355bfff1f9ff557fff5119fff55df",
  "f913fffdfdfff777g16/7195fd55dff75ff5fffffff333bff935b5f333bffffffff531d5f9f197f15195ff",
  "5f95f55ff5fffffff1119ffd55f5fff19ff777f7fffffff777f7ff75f5fd55fff77df5f555f5f777ffff77",
  "f7f555fffffffff575fffffffff555f5ff5ff5f777fffffffff555f5ff55f7fffffff777f7fffffff33bb7",
  "fb5995fd5ddff7fdf5f11995f55dddfdddfdf11fbffffffff539d7fbf995f15995ff3f97ff7ff7f71dd7f1",
  "1997f919f5f5ff95f3fbb7ffffffff33b7ff7197ff75dffffff7fffffffff19fff3597g14/31d7fff1f7ff",
  "75d7ff3f97ff77d7ff319fff75d7ff75f7fff197ff33b7g127/333bfff55dffffffff75dfdf333bff3119d",
  "g19/735ddfbf19df3519dff1f9dfffffff733bff3119dfffffff7f19df777g129/3f3b7ff51d5fffffff75",
  "df5f115b5f337bff99d9df111bffffffff731d5f9f195ffffffff1fb7f555d5f51195f11195ff11f5fffff",
  "ff333b7fffffff333b7fb73b7ff77fffffffff333b7f333bfff3fb7f33fbffffffff733f7fff7f7ff77b7f",
  "f3fb7g13/373b7fb33f7fff3b7f333b7fffffff33fb7fb5197fd55dff75df7fffffff1f19ff9159ff311bf",
  "fffffff531d7f9f397f55fd7ff1f97f555fff55197f11197f913f7f5ffb7f333b7fffffff373f7fb73b7ff",
  "77fffffffffbfbfff373bffb77b7f373bffffffff773f7fffffff377b7ff7ff7ff77fff777f7ff73f7fb73",
  "f7ffffb7f373b7fffffff"]

/-- Packed bitset 2 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask2 : Nat := sunMask% [
  "g122/bfffbg29/bg17/dffddfbfffff9fbdg34/bfffbfbg15/bffbg17/dfffffdg20/dg35/bg176/ddg10/",
  "bg17/ddg17/dg13/bg14/bdg37/dg29/dfffffdg62/bfffffddg17/dg28/ddg10/dfffffbdg11/dffffddg",
  "15/bbg258/dg23/dg25/dfffdfbg21/df9fffdg11/dg81/bg41/bg251/bfffbffbg46/bfffffffffbfbg23",
  "/bg11/bbffffbg11/bg53/bg11/bg41/bg36/dg29/dg11/dg23/dg11/dg149/dg41/ddg46/dg20/bffbg14",
  "/dffdfffffdfffffbg14/dfbfff9ffbg22/bg45/dg41/dfffdfdg15/dg13/dg151/bbg23/ddffffddg21/b",
  "fffffffdg25/dffdg41/dg53/dg23/dg11/dg167/dg23/dffbffbffffbdfffffbg14/bffddfffffffffbbg",
  "170/bffbg23/bg47/bg14/bffbg29/bg50/bg14/bffbffbg11/bg11/dg17/dfffffbg16/bdfffffbfffffd",
  "fffffbg16/bdg11/bffffbg129/"]

/-- Packed bitset 3 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask3 : Nat := sunMask% [
  "g126/bg29/bg20/ddfbfffffbfbdg104/dg213/dg28/ddg17/dg29/dg73/dg62/bffffffdg46/ddg10/dff",
  "fffbdg17/dg15/bg315/bg163/bg251/bffffffbg46/bg35/bg17/bg11/bg53/bg11/bg41/bg36/dg29/dg",
  "11/dg35/dg149/dg41/ddg46/dg20/bffbg29/bg20/bffbg68/dg45/dfdg182/bg23/dg197/dg202/bdfff",
  "ffbg18/dg10/bg170/bffbg23/bg95/bg65/bfffffbg64/bg35/bg17/bg129/"]

/-- Packed bitset 4 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask4 : Nat := sunMask% [
  "g126/bg29/bg17/dffddfbfffff9fbdg318/dg28/ddg17/dg28/bdg136/bfffffddg17/dg28/ddg16/bdg1",
  "6/dg17/bg258/dg95/dg123/bg251/bffffffbg46/bg35/bg12/bffffbg11/bg53/bg11/bg41/bg36/dg29",
  "/dg11/dg23/dg11/dg149/dg89/dg23/bg29/bg16/bffffffbg68/dg45/dfdg15/dg191/dg184/dg203/dg",
  "10/bdfffffbg14/bg14/bg170/bffbg23/bg95/bg50/bg20/bg64/bg35/bg17/bg129/"]

/-- Packed bitset 5 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask5 : Nat := sunMask% [
  "g126/bg29/bg17/dffdffffffff9fbdg77/dfffffdg234/dg28/dg18/dg29/dg37/dg105/dg65/dg293/dg",
  "23/dg29/dg25/bg15/dg382/bg46/bg11/bg23/bg17/bg11/bg53/bg11/bg41/bg36/dg29/dg11/dg275/d",
  "g23/bg14/dffdfffffdfffffbg14/dffffffffbg68/dg63/dg191/dfffffdg29/dg70/dg53/dg35/dg167/",
  "dg29/bfffffdfffffbg14/bg185/bffbg23/bg47/bg14/bffbg29/bg50/bg14/bfffffbg11/bg11/dg17/d",
  "fffffbg16/bdfffffbfffffdfffffbg16/bg17/bg129/"]

/-- Packed bitset 6 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask6 : Nat := sunMask% [
  "g122/bg33/bg20/ddfffffffbfbdg56/bffbg44/dg35/bg176/ddg29/dg17/dg29/dg136/bg53/dg17/bg3",
  "4/bg315/bg23/bg398/bg58/bg23/bg11/bfffffbg11/bg53/bg11/bg41/bg36/dg29/dg47/dg149/dg41/",
  "ddg46/dg23/bg29/bg14/dg77/dg41/dfffdg208/dffffffdg29/dg70/dg89/dg209/bg14/bg13/bg171/b",
  "ffbg23/bg65/bg29/bg65/bfffffbg11/bg11/dg23/bg16/bdfffffbfffffdfffffbg16/bg17/bg129/"]

/-- Packed bitset 7 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask7 : Nat := sunMask% [
  "f7g41/7g82/bffbg14/bffbffffffffbbffffffbfffffffffdffddfbfbbff9fb9g26/9fbg48/dfffffddg6",
  "7/dffddg151/7fffffffffdg28/ddg10/bg30/dffffbdg134/3fbffffffdff77ffff7ffffff3fdfffbffff",
  "f7ffff7g13/ddfffffff77g17/77g11/7ffffffddg19/b7fbffffffff77g10/bbfbffff7bfff7g16/bffff",
  "f777g16/37fffffffffbf7fffff7g16/3fbfffffbg21/bbbfffffffff73g22/7bbfffffffff7fffff33g11",
  "/3g22/3fffff5ffdff7ffff77ffffdffffff9ffdg25/dfffdg14/7fffffbg10/9fffffffffdg20/77g10/7",
  "g11/bbg29/bfffffbg10/7fffff77g11/bfffff7g257/bfffbf7bg16/3fffbfbbffff7g17/bfffffffffbf",
  "7bg26/bf3fffff7bg15/7bg11/7fff75ffffdfbfffbfbfffbfffffffbg11/bfff9fbfff953g16/7g10/bf3",
  "fff7f7g23/7fffff7fffffffff7f7dfffdfdg23/dffffffff7f7dg16/7g15/7f7dg143/dg14/bfbddfffbg",
  "35/bg17/bg18/dg21/579fffffffff7ffffff79fffff9fffffbg16/bffffff9fffdfbg15/73g11/3g28/77",
  "fdfdf7g23/7g19/dfdfffffd57g10/7g48/7fffd77fffffffff5f7g27/dg11/dg11/77g42/bfffffffdfff",
  "ffff7fffff5fbfdfffffdg21/bfffffffdfffbg27/dfbfdf5fffdg14/7fffff7g59/7fdg15/7g19/dg158/",
  "7f7fffbbb9dg22/dffbffbff7739g15/33g15/7f7bg152/7fffff3ffbffbbfbffbbfbg15/bfffffffbg21/",
  "bg40/bffbfff77fffffffff7f3bffbbbbfffbfbg27/77bg28/3g22/3fffff57ffff7g18/bffffb7ffff73g",
  "11/bg22/7fffff77g11/3g28/7g58/7g18/7g34/"]

/-- Packed bitset 8 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask8 : Nat := sunMask% [
  "g126/bg29/bg17/dffdffbfbfffbfbdg26/dfbg289/dg28/dg42/dffffbdg136/bffffffdg17/dg28/dg47",
  "/ddg263/dg95/dg111/bg270/bg46/bg41/bffffffbg70/bfffffbfffffbg29/bg48/dg29/dg47/dg239/d",
  "g23/bg29/bg16/bffffffbg34/bg31/dfdg47/dg71/dg11/dg29/dg11/dg63/dg17/dg71/dg316/dffbffb",
  "ffffbdg35/bg170/bffbg23/bg95/bg178/bg141/"]

/-- Packed bitset 9 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask9 : Nat := sunMask% [
  "g126/bg17/bffbffffffffbg17/dfffffbfffffbffdg26/dfbg319/dg41/dg140/bfbg22/bfdg29/dg46/d",
  "dg136/bg27/bbg52/bbg11/bg22/bg29/bffdg29/dg41/dg478/bg38/dg11/bg29/9dg79/dfffffdg71/dg",
  "158/bfbdg58/bg18/dg70/bg41/bg33/dg45/dfdg71/dg11/dg29/dg11/dg79/bfdfffffdg21/bfffffffd",
  "g31/dfffdg88/dg200/bbbdg26/bffbfffffdg201/bfffffbg234/bffffbffffffbg53/bg141/"]

/-- Packed bitset 10 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask10 : Nat := sunMask% [
  "g126/bffbg14/bffbffffffffbg23/bfffffffb9g26/9fbg289/dg71/dffffbdg161/dg77/dg136/bfffff",
  "bg22/bbg34/bbg28/bg45/dfffffffffdg25/dfffdg41/dg379/bffbg20/bffbg35/bg26/bffffffffbg40",
  "/bg29/bfffffbfffffbg29/bg48/dg41/dg179/dg14/bfbddg39/bg36/dg70/bg29/bg11/bg33/dg47/dg7",
  "1/dg11/dg29/dg11/dg77/dfbfdfffffdg21/bfffffffdfffbg27/dfffdg88/dg200/bfbbdg25/bffbffff",
  "fdg16/bg183/bfffffbg259/bg41/bg141/"]

/-- Packed bitset 11 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask11 : Nat := sunMask% [
  "g126/bg29/bg23/bfffff9fbdg26/dfbg48/dfffffdg234/dg28/dg42/dffffbdg143/dg17/dg77/dg263/",
  "dg13/dfffffffffdg25/dfffdg41/dg375/bfffbffbg20/bffbg22/bfffffffffbg31/bffffffbg16/bg29",
  "/bg23/bfffffbfffffbg29/bg48/dg29/dg11/dg275/dg23/bg17/dfffff9fffffbg16/bffffffbg22/bg1",
  "1/bg33/dg47/dfffffdg77/dg29/dg11/dg55/bg25/dfffffdg21/bfffffffdg31/dfffdg88/dg35/dg164",
  "/bfb9g23/dffbffbfffffdg35/bg164/bfffffbg89/bffbg20/bfbbfffffbg58/bg77/bg41/bg141/"]

/-- Packed bitset 12 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask12 : Nat := sunMask% [
  "33bfffffff7g13/33ff7ffbbg22/bbfffffffff7fbg21/3bbf7fffbf7fffbfff33ff7fffffffbb3fffbf3b",
  "7g13/bb3bffbffbfff9g24/bbffdf79ffffffffdfdddfd9ff7fffffff9d1f5fffbbffbb3bg260/dfffff7f",
  "ffff5fff5g10/d5g16/dfffff9dg19/7fff7f7fff7fdfffdfdffbdf7fff7ffffffffbbfffbfbbffdfdffff",
  "fffffdfffffbb9fff99fbg16/9fffff9g21/d9g10/999ffffffbffbbbbffffffff73ffffbfffdff7fffff7",
  "fffff1ffdfb1ffdff7ffdg13/dg11/77g16/55ff5fbbffffbbffffffffdf73g131/33bffffbbg15/73bfff",
  "3bbfff7fbg27/73bg10/7ffff3ffffff3bffff3fffffbbfff7g11/33fffff9f5ff55fff77ffff159fff3f5",
  "fdg21/bfffffdfdfff7fffffffff5f5f5fd9ffdf333fffff5f5fff9fdf77ff7g373/bff9g14/dffdffbffb",
  "ff9g26/dffdff9ffffffffdfff7g10/bff9fff7fdff9ffbffbfffffffff73fffffbfffff7ffff5fffff53f",
  "fff77ffffdg18/bfffffbffff53g16/5g11/d3fffffbffff73fffffffffbbbfffbf1ffffd5dffffffffbb9",
  "dff3d5fffbbfdg17/dg10/5g15/7dff7fbbbg16/bff7g127/bffffffffdg14/9f9ddfbf9fdffffdg16/bff",
  "fff9ddfff9dffffffffdfdg21/df9ddfbg19/19ffd77ffff7dfff1359fff3fbfffbf9g14/db9ffffff9ff7",
  "7dbg14/73fffff77fff9b3fffdfdfff777g17/5fffdd7fff7g11/777fffdfff5g15/dfffffdfff5d5fffff",
  "ffffdfff5g13/dd5f5fffffff777f7fffffff777fffff5fdfdf5ffff7dfdf5dff5ffffffff7ff7g13/dfdf",
  "ffffffffdfdg25/7ffddfffffffff77ff7fffffff33fbffffffffdfddff7fff5f13995f77dfdfdfffdg13/",
  "db9dffff9bdfffbbg14/7ffffff7bb7f9bff5fffffff3fbb7ffffffff77fffff5d7ff7fdg16/5ffff7fdg1",
  "6/dfffffdffff75dg10/7dfff7fffff77f7fff5f7fffddfff77f7g127/373fffff7g15/777fff311fdg21/",
  "ddfffffddf755dg14/73ffff7b3g11/9ddf777g129/bfbfffff3f7fffffff7fff7f777f7f337fffbbg18/b",
  "fffffbg17/7f7g15/7f7fffffff733f7fffffff333bffbf3b7fff7fffffffff73fb7fbb3bfffbfbg15/bg1",
  "1/77g21/773b7fffffffffbbffb33b7ffffffff3fbffff1f7fd5ddff75g10/3f7bffd1f9g14/df9dffffb9",
  "ff55fdffffffff5f5fffddffffb33b7fbf3f7ffffbff37ff7fffffffbfffffbfff7fff7g15/bf7fffffff7",
  "g25/7f7g15/7fffffff7g15/3f7f7fffffff"]

/-- Packed bitset 13 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask13 : Nat := sunMask% [
  "g32/bg23/bg69/bfff7g15/7g35/bfffdf7dg26/bfbg279/7fffffffffdg77/dg25/dg11/dg105/dg17/dg",
  "77/dg136/bfffffbg22/bbg34/3g29/bffffffbg24/5g13/dfffffffffdg29/dg17/7fdg21/dg379/bffbg",
  "23/bffbg45/7g13/bffffffffbg16/bg11/7g17/7g23/bfffffbfffffbg65/7dg11/dffff7g35/7g19/7g1",
  "79/dfffbg30/ddfffbg36/dg23/9ffdg11/5ffdfffffbfffffbg14/dg29/7g11/bg35/df7g51/5f7g13/7g",
  "61/5g29/dg11/dg71/7fff7f5ffddfffffdg29/dg19/7g104/dg35/dg166/bfdg71/dg143/7fffffff7fff",
  "ff7g11/bg89/bffbffff7fffffffff7fffffff3bfffffbg28/7g36/bg17/bg11/dg17/bfffffbg16/bffff",
  "ffdfffffdg28/bg87/7g17/7g35/"]

/-- Packed bitset 14 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask14 : Nat := sunMask% [
  "g126/bfbbg14/bffbg35/bg32/9fbffffffbg272/7fffff7fffdg10/ddg55/dfffdffffbdg146/7g14/dff",
  "5g34/7g17/57g11/bffffffffdg135/7bffffbbg21/3bbfffffbg27/73bg28/3g34/7ffff7fffffdffffff",
  "fffdg29/dg17/7fdbg20/dg379/bffbg14/dffdffbffbff9g29/dff9g12/7g13/9fff7fdff9g16/3fffffb",
  "fffff7g11/bg10/dg18/bfffffbffff53g16/7g12/3g29/7fffff7g12/dff7f7ffffffdg28/7g171/bffff",
  "ffffdg14/bfbddg10/dg24/dfffbg36/dg22/79g16/79fff3fbfffffbg15/bfffffff9fffffbg15/7g11/b",
  "3g153/dg11/5g29/dg11/dg75/7f5fffdf7fffdfdfffdg23/dg19/7g11/dfff5g58/dg27/7fdg15/7g14/7",
  "ffffdg136/7g21/7f7fff333fdg31/777dg14/73g20/dg133/bg17/7fff7f7fffff33ffffbbg205/bffff3",
  "ffff7fdg16/7bfffff9g16/bffffffdfff5fdg28/3g21/bfffffbg23/bfffffffff7g43/7g35/"]

/-- Packed bitset 15 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask15 : Nat := sunMask% [
  "ffbg53/bg11/bg29/bg83/bg15/dfdddfd9g12/bfffffbg273/7g20/ddg22/dg58/bfffffffffdg43/dfff",
  "ff9g21/dg12/bbg21/7g12/7g52/77g16/55ffdffffffffbg275/57fff7g43/dfffff7fffffffff5f5fffd",
  "9g430/dg32/bffffffffdfff7g22/bg136/bg11/7dg23/dg28/5g19/7g190/dg22/9fffff9dg62/d77ffff",
  "fdg16/bf9g14/dbg12/dbg15/7g11/bbg141/7g11/dfffffffdfdg31/dg11/dfdg210/dg16/dg10/77dg10",
  "/7dfff7g156/bg53/dffffffdg40/bg153/7g18/bg96/7g22/bfbg27/77g36/bg17/bffffffffd5fdg20/d",
  "df9g14/df9ffffffdffd5fdffffffffdfffffddg12/bg105/7g35/"]

/-- Packed bitset 16 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask16 : Nat := sunMask% [
  "7fbg29/bg23/bg33/7fff7g27/bg59/bg41/bg343/7g33/bfffffffffdg18/bbg23/9g27/dbg19/bg14/7g",
  "18/7g11/1g22/dg11/77g16/dffffffbg150/bbg27/bbg59/bbg10/bbg16/bg10/57ffff7g12/5g23/bg11",
  "/7g11/7fffd9fffffb3g11/bg457/7g39/bg16/dg36/bfffffbffffdbg16/dg18/bg17/bg10/d7dg15/d5g",
  "24/dg10/7g19/7ffbbg203/bffffffdffffbg35/bg28/77fffffdg18/bg14/db9g10/7dg16/3g292/7fff5",
  "fffffffffdfdg49/7fffffffff7g40/dg40/dg10/7ddg15/7ffffffff7g147/bg28/99fdg21/ddfffffdg2",
  "7/bbg11/bg153/7g18/bg18/bfffffbg180/bg15/5g19/bg16/9dffffb9fff5fdg15/dfffffbbbg40/7g53",
  "/7g15/7fffffff7g27/"]

/-- Packed bitset 17 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask17 : Nat := sunMask% [
  "g10/7g17/7ff7g23/3bfffffff7ffffffffbff7g17/7fffffffffbfffb3ff7ffffffffb3fffbfff5g17/7f",
  "fffffffbg17/bbfffffbf7f9f7dg34/bfffffbg15/bff9g23/dg29/bg26/bg159/7g11/5ffffd5g35/7g11",
  "/dg11/7g13/dfffdfffff7fffffffffbffffffdffdffdffffffffdffffffffdg21/bbg16/bg10/dbbdg17/",
  "dffbbbbfffffffffbg11/7fffff7ff7ffffffff5fffffbg29/7g23/bff7g14/3g130/bb3bffbffbg12/dfd",
  "ffddffdfddg19/dg11/9d3g11/7f7fd97d5fbb3f7fffffffdfb9ffffff7ffffffff77g10/57ffff7ffffdf",
  "ffffff7g23/bfffffffffbf7ffff3ffffff7fffd9ffffbb3fffffffffdfbffff7g131/77ffffffb7g21/7g",
  "23/bfffffff7g15/7f7ff7fffffbbg16/b3g135/bffbg22/7fffbbfbg26/b73fffffff7fffff7ffffffffb",
  "3g11/bfffbb3g10/73bfffff97fff7ffff5ff7ffffffff57dg22/bfffffbffffdbdfff5ff7ffffffff5fd7",
  "g16/bffff3b7g20/d7dg11/ddffd7ddg22/dg10/7g17/7d5g17/dfffff7g127/bffffffffd5ffffffff7ff",
  "7fffff5ff5fdg22/bdfffffd5fb7bffffdff5g13/bbbf7fffffffffbddfbg20/bfff7g13/dfffffdfffffb",
  "g14/d3g11/7fffff3g10/d3fdg21/7g19/bffdd7ffffdg16/bbfbg14/dfbfffffbf7f9dbffff5ff5fffff7",
  "fffffffbf7g16/77f7g127/b3fbg18/5fdffdfffffddg20/3fffffffd5fbfbg16/bfd7fbfff7g17/7fffff",
  "fff7g13/dffffff7g32/7g11/7fdffffff7fffff7ff7fdffffff7g14/7ff7g136/dfffffffffdffdffffff",
  "ffdfddg27/b9dffffffff9g16/bbbg11/bfdg133/bffbffffff5g13/dfff5ff7ffffbbfbg17/dfffff97g2",
  "6/bg17/bfb7g13/bffbg18/7fff7ffffbfbg15/7g11/77g21/bfff7fffffffffbbffb33b7ffffffff3fbff",
  "fffffff5fdfff5g13/dfffbfbg15/3bdffffb9fff5fdfff5ffffff7ffff57dfffb3g27/bf7fffffff7fff7",
  "g17/7g35/7g19/7fff7g15/bf7f7fffffff"]

/-- Packed bitset 18 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask18 : Nat := sunMask% [
  "g122/bg53/bg47/bfffffbg42/dg56/bg176/dg48/dg55/dg20/dg536/bg481/bg11/bfffffbg11/bg53/b",
  "g53/bg24/dg11/dg29/dg239/dg18/dg28/dg47/dfffffbg14/dg332/dfffffddg29/dg70/dg257/dg56/b",
  "g13/bfdg157/dfffdfffffffbg20/dg101/bg50/bg13/bbffffbbg11/bg11/dg17/dfffffbg16/bffffffb",
  "g176/"]

/-- Packed bitset 19 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask19 : Nat := sunMask% [
  "g104/bg77/bfff9ffdg34/bfffffbg15/bff9g23/dg56/bg176/ddg47/dg29/dg22/dffdffdffffffffdff",
  "ffffffdg536/bg395/bffbg56/bfbg23/bg11/bfffffbg11/bg53/bfffffbfffffbg41/bg24/dg11/ddg28",
  "/dg30/dg17/dg197/dfffbfffffffdg27/bdffbg20/bg17/dfffffdfffffbg14/dg77/dg251/dffdfffffd",
  "dg29/dfffbg66/dg53/dg203/dg28/bbg26/bfbg11/bfdg136/bg32/bffbg23/bg47/bg17/bg29/bg50/bg",
  "13/bbffffbbg11/bg11/dg17/dfffffbg16/bdffffbbfffffdg22/bg147/"]

/-- Packed bitset 20 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask20 : Nat := sunMask% [
  "g28/7g65/7g14/bff7ffffffffbbg59/bg41/bfffffbg325/dg11/7g23/7fffffffffbfffffffffdffdfff",
  "fffffdffffffffdg22/bg27/dbg35/bg11/7fffff7g11/5g59/bg17/3g152/dfdffddffdfddg19/dg29/dd",
  "ffdg13/dffdg27/57ffff7ffffdfffffff7g40/7ffffff7fffd9fffffb3fffffffffdfbffff7g407/bg44/",
  "7ffffffffb3g11/bffffb3g11/bg16/dg11/dg24/bfffffbg10/dg11/dg24/bg22/d7dg11/dfffd7dg23/d",
  "g54/7g155/dffffdg29/dg12/dg27/bddg26/7g13/dfffffdfffffbg14/dg18/7g10/d3g23/7g251/3g20/",
  "5fdffdfffffddg28/dg30/7g17/7g22/dffffff7g59/7ff7ffffffff7g14/7ff7g158/dfddg28/dfffffff",
  "ffdg17/bbg11/bfdg157/dfff5ffffffffbg19/dfffffdg27/bg20/7g128/3fbg15/5g13/dfffbfbg16/bd",
  "ffffb9fffffffff5g11/5fffffbg148/"]

/-- Packed bitset 21 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask21 : Nat := sunMask% [
  "g76/7g17/7g17/7fffffffffbg59/bg41/bfffffbg271/5ffffdg48/dg11/7g23/7fffffffffbfffffffff",
  "dffdffffffffdffffffffdg50/dfbg55/7g239/dfdffddffffddg19/dg25/7f7fdfffdfff7fffffffffdff",
  "dffffff7g99/bg11/bg167/7g47/7f7fffffffffbg17/7g161/7ffffffbg36/7fffff7fffffffff3g11/bf",
  "ffff3g11/bbg29/dg28/bg42/bffffbbg270/7fffff7ffffdg23/dg18/5g13/bfbf7g10/ddfbg50/bg14/d",
  "g29/dg49/7g21/bg45/7fffffffbg171/5fdffdfffffddg55/bfff7g17/7g22/dffffff7g53/7fffff7g19",
  "0/dg72/dg157/dfffdfffffffbg20/dg54/7g130/bg29/dfffffbg22/bbg176/"]

/-- Packed bitset 22 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask22 : Nat := sunMask% [
  "f73f33ff37b3ff37bfffbf37ffbfbff73737ff3733g13/73f3fffffffff3733fffffff7ff33f7f7b3fffff",
  "fff37f3f77ffbg18/bbbbbbffffffbfdb9d9999fd9b99fdg18/999b9b9fd999fbbbbfffffff99d999f9fb9",
  "9ffffff9f99999fd999g252/7333735f3191dbb99d7fb1f5513f99f13f15ddfdddg12/ddfb9bdff999d9b9",
  "99fffffff1f119f9ff99ffffffd93f91d1f919g13/bbbbf999f999b9b99ffffff999b9f999b9d999f99g12",
  "/ddffff9f9b99g12/99dbbfdf9b99ffffff999b99f9fbb9g12/7333731191d13331d93fd1553119d995f15",
  "55f557dg12/3193539ff9d9513179ffffff11d15155dfd5ffffffbb7373915959g12/7f733333f3b3fffff",
  "f3fd115ffffff99d9df195119g12/1f57139ffb995f5139ffffff53d115g12/995511915d19g13/33bf3f3",
  "b3f3ff33ffffb3f7f333fbffffffff33f3g13/333f3fffffff333f3fffffff3f3f3f3b3f3ffffffff33f3f",
  "bfffbg12/7bbf3f59159f5b159f7f95bf593fff79151f59151g13/7b3fffdfdddfd9151fffffff59d71f59",
  "979fffffffd91dffd95d1g133/3fb3f35fd7d51f93913f93171f93991f939d7ff777g12/5f9b139f9b99g1",
  "2/1fd311dfd391ffffff9f9b15g18/333ff3111ff1131ff17fdff5151ffb111ff53b3ff7g12/11fff3bf9f",
  "f9513ff5ffffff53dff1f19ff1ffffff991ff3d55ffdg12/bf33f39f11d1bf33f3bf9955df55ddbf31559f",
  "15f1g12/9f1353bfbbfbdf515g13/df93dfffffff9f11539f5959g12/b33ff7913ffd333ffd7fbff5113ff",
  "d333ff79dfff5g12/113ff79fbffd513fffffffff91fffd51bff5ffffffb93ff59f7ffdg18/5f55f55f57f",
  "57ff7ff5f75fd5f55755f5575g12/5f5777ffddfd5f5575ffffffdfddf55fd7f5ffffffdf7575df5dfdg13",
  "/3f333f733f37777f73fb33f3333bb333ff73b3333g12/333333bfbbbb733f73fffffff3f33377f7f7ffff",
  "fffb3333bffb3bg12/bfbfbb9ff9fdbfbbbbbf999d9f9f99fff99dff99f9g12/bffbbbbf9b9bdf999fffff",
  "ff9fd999df9b9bffffffdf99999fddbg13/33fb33f1139f13139fff931511139bf1f31719331g13/113b1f",
  "9ffb9ff99b99ffffff9bdb99759f91fffffff9131199fb9bg12/333b331131991371d13f911733f3fb1111",
  "15g18/3313139f9999531111ffffff11f3915ff391g12/915919g12/77f777ffffff57d7f57fd7f75dd7fd",
  "55d7555fd7g14/5fd757ffffff55d755g12/55dfd5fffffffdd755fddf5dg133/33b33f19991ff1f91ffdf",
  "95f1199bf11d15f93991g14/1f13ff999bf11911fffffff1d995f19bf1fffffff91b11f1d919g14/7f37ff",
  "5f95ff5f95ffdf35ff5f9fffff15ff5fb5g14/5f1fffdf9fffffbg11/15ffdf9dffffffff5f15ff5f1dg12",
  "/77777f11319f1b519fbfb33f1111df11111f5d555g13/11571fbff99f51111ffffffff1d11f73b3bfffff",
  "ff9f111f955f1g136/73bf1f5995bf5957ff51555f5dd73f73759f551g12/5ff713ffffbb51f535ffffff5",
  "1f5f151f795ffffffd9f511g138/b3333fd1119f93119fff919f91119f91111fdd19g14/91131ffffddfd1",
  "111fffffff93d11fd5d7dfffffffbf33bf915d1g13/3fb7bf1f91f11fb1953f91155f91993ff3373f9111g",
  "18/9f9f995f9311g12/5f93f1ffffffbff33b9fd9d9g12/"]

/-- Packed bitset 23 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask23 : Nat := sunMask% [
  "f73f33f737b3ff37bfffb737ffbfbff73737ff3733g13/7373fffffffff3733fffffff7f733f7f7b3fffff",
  "fff37f3f77ffbg18/bbbbbbffffffbfdb9d9999fd9b99fdg18/999b9b9fd999fbbbbfffffff99d999f9fb9",
  "9ffffff9f99999fd999g252/7333735f3191dbb99d7fb1f5513f99f13f15ddfdddg12/ddfb9bdff999d9b9",
  "99fffffff1f119f9ff99ffffffd93f11d1f919g13/bbbbf999f999b9b99ffffff999b9f999b9d999f99g12",
  "/ddffff9f9b99g12/99dbbfdf9b99ffffff999b99f9fbb9g12/7333731111d13331d13fd1553111d915f15",
  "55f5575g12/3113539ff9d9513171ffffff11d15155dfd5ffffffbb7373915959g12/7f733333f3b3fffff",
  "f3fd115ffffff99d9df195111g12/1f57139ffb995f5131ffffff53d115g12/995511915d19g13/333f3f3",
  "33f3ff33f7ffb3f7f333fbffffffff33f3g13/333f3fffffff333f3fffffff3f3f3f3b3f3ffffffff33f3f",
  "37ffbg12/7b373f59159f5b159f7f953f5937ff79151f59151g13/7b37ffdfdddf59151fffffff59d71f59",
  "979fffffffd915ffd95d1g133/3fb3f35fd7d51f93913f93171f93991f93157ff777g12/5f93139f9b99g1",
  "2/1fd3115fd391ffffff9f9315g18/333ff3111ff1131ff17fdff5151ffb111ff53b3ff7g12/11fff3bf9f",
  "f9513ff5ffffff53dff1f19ff1ffffff991ff3d55ffdg12/bf33739f11d1bf33f3bf9155df55ddbf31559f",
  "15f1g12/9f1353bfbbfbdf515g13/df93dfffffff9f11539f5959g12/333ff7113ff5333ff57fbff5113ff",
  "d333ff71dfff5g12/113ff79fbffd513ff7ffffff11fffd51bff5ffffffb93ff59f7ffdg18/5f55f55f57f",
  "57ff7ff5f75fd5f55755f5575g12/5f5777ffddfd5f5575ffffff5fd5755fd7f5ffffffdf7575df5dfdg13",
  "/3f333f733f37777f73fb33f3333bb333f773b3333g12/333333bfbbbb733f73fffffff3f33377f7f7ffff",
  "fffb3333bffb3bg12/bfbfbb9ff9fdbfbbbbbf999d9f9f99fff99dff99f9g12/bffbbbbf9b9bdf999fffff",
  "ff9fd999df9b9bffffffdf99999fddbg13/33f333f1139f13139fff931511139bf1f31719331g13/11331f",
  "9ffb9ff99b99ffffff9bdb99759791fffffff9131199fb9bg12/3333331131911371d13f911733f3fb1111",
  "15g18/3313139f9999531111ffffff11f3115ff391g12/915919g12/77f777ffffff57d7f57fd7f755d7fd",
  "55d7555fd7g14/5fd757ffffff55d755g12/55d7d5fffffffdd755f5df5dg133/33b33f11991ff1f91ffdf",
  "15f1199bf11d15f93911g14/1f13ff999bf11911fffffff1d915f19bf1fffffff91b11f15919g14/7f37ff",
  "5f95ff5f95ffdf35ff5f9fffff15ff5f35g14/5f1fffdf9fffffbg11/15ffdf9dffffffff5f15ff5f1dg12",
  "/77777f11319f13519f3fb33f1111df11111f5d555g13/11571fbff99f51111ffffffff1d11f73b3bfffff",
  "ff9f111f955f1g133/7ff733f1f59153f5957ff51555f5dd73f73759f551g12/5ff713ffffbb51f535ffff",
  "ff51f5f151f795ffffffd9f511g138/b3333fd1119f93119fff911f91119f91111fdd11g14/91131ffffdd",
  "fd1111fffffff93d11fd5d7dfffffffbf333f915d1g13/3fb73f1f91f11fb1953f91155f91993ff3373f91",
  "11g18/9f9f995f9311g12/5f93f1ffffffbff33b9fd959g12/"]

/-- Packed bitset 24 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask24 : Nat := sunMask% [
  "f77f77ff7ff7g10/7g33/7f7g11/7ffffffff7ff77f7fff7g11/7f77g379/7bfffffbg12/7g40/bfffffbg",
  "10/7bfffffbg153/bf3bffffbg12/3ff9dfffff7fdffd7g17/dfdffdff7ffb7bffffff1ff95b7ffff7g10/",
  "73fffd5g17/7337fbf3ffffff7fff7fffffffffdddf99595g19/9fffdf5ff97fffffffdbd9dg13/bbfffb9",
  "15ddg15/7bffffbbfbg26/7ff7g13/77g12/bfbfffffff3fff3f3bff3ffffffff3ff3fbg20/7fffffffdff",
  "fff7fffffdfffffffff5fffff5g13/7fffffdfffdfffff7fffffff5fff5fdg11/dg269/3f1ff7ffffff7fd",
  "fff1f5fff7f5fffff3ff7g12/5fffffff9ffbg12/5fdffbff9ff3ffffffbffff3g18/bf3bf3ff19f3g12/d",
  "f5dffff7f7fdf3ff7g20/bffbdffb7g13/dg13/3d7fdf595g13/b77fffbdg10/7fffffdfffff7f7fff9dff",
  "f7g12/777fffbfffffd5g10/9fffff77fff7ffffffbd7ff7bf7g23/5df7dg11/5f7dffff5dffdffd77g24/",
  "5ffd7fffffffdfffffdg14/d7fff5dg32/7fffff7f7fffff7fffffff77g12/737f7ffffffb7fff7bffffff",
  "f7ff7377fff7ffffffff7f77g18/bffffffffdg14/9fffdffffddffffdg29/dffffffff9fffdfdg17/9ffd",
  "g19/3f55g11/df7fff5fffffff7ff9bg16/bbg10/dfffbg13/79ffbfffffff93f73fdg22/757dffdffdff7",
  "fff7g32/75fffdffdff77fd7fffffff55ffd7g48/dg11/5fffffffff7g19/5g11/dg33/77fdff7g134/33b",
  "73f7bbf3ffffffffdfffff39ffffdd7ffffdg18/7fff9ffbf5fd7ffffffff9f9fff39ff3fffffff91f73f9",
  "f97g15/7ff7ff7ff7ffffffffdfffff7g11/dff7g14/5fffffdg23/dg14/7ff5g17/7f7g21/5ddfff7d5g2",
  "1/5fdffffbfffff9g11/d7fffbg11/3d7fff5f5g138/bf7fffbffffff7fff7f7fffff7ffffffbg16/7fff7",
  "ffffffbg13/bfffb73g154/bb3f7fff3fffdg19/5fffdg17/df1fffffffffddff7fffffff9fdg17/3fff99",
  "ff7g19/3ffdfbfffdff7fffffffffdfffff7fbffd5g19/9fffdb5fff7bg12/7ffffbg12/9ffddg13/"]

/-- Packed bitset 25 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask25 : Nat := sunMask% [
  "f7g502/7g221/bg17/3fffdfffffffdg21/dfdfffff7g11/3g47/37g10/7g41/bg18/bg43/bg51/77g12/b",
  "fffffffff3fffff3bg11/3g33/dfffff7fffffdfffffffffdg19/7fffffffffdg31/dg407/dg11/dg29/df",
  "fbg32/dg18/7ffffbg11/7fffffdfffff7f7fffbg17/777fffffffffd5g17/7g12/7fffff7g23/7fffdg11",
  "/5f7fffff7dffdg67/7g159/bfffdg10/dg87/57g28/dg18/bg10/dg17/7g12/3g28/77ffffffdg39/77ff",
  "fdffdfff7fdfffffffff7g52/dg11/5g29/5g11/dg180/7g59/7g17/7g180/7fffff7ddg21/7fdffffbfff",
  "ff9g34/7g376/bffffff7g23/7g65/bg141/"]

/-- Packed bitset 26 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask26 : Nat := sunMask% [
  "f77fffff7ff7g10/7g33/7f7g20/7ff7ffffff7g11/7f77g386/bg12/7g40/bfffffbg10/7bg162/bffffb",
  "g12/3fffffffff7fdffd7g17/dfdffdff7fff7fffffff7fff7f7ffff7g11/7g24/37fffbffffff7g41/9g1",
  "8/bg17/bfffbg20/7bg34/7g40/3fff3fbbff3ffffffff3ff3fbg20/7g13/7fffffdg29/7fffffffffdfff",
  "ff7g11/7g13/dg269/7f7fffffffff7fffff7f7fff7fffffff3ff7g20/bffbg12/7ffffbffbff3g11/3g20",
  "/7fffff7ff3g12/df7fffff7f7fdf7ff7g20/bffbdfff7g28/dffdfffdg14/77fffbg11/7fffffdfffff7f",
  "7fff9g17/777fffffffffd7g16/7ffff7ffffffff7fffbg29/dg11/5f7fffff7dfffffff7g24/5g32/dfff",
  "f7g33/7fffff7f7g13/7g13/77fffffffffbffff7bg26/7ff7g42/9fffdfffffdffffdg62/9g24/57g13/7",
  "g11/7g20/bbg44/7fdg23/57ffffffdffffff7g32/77ffffffdfff7g64/dg11/5g29/dg11/dg34/7fdg140",
  "/7ffffff3g14/3fffffff7g23/7g11/7ffffffffbfffffbbff3fffffffbbffbf9g24/7ff7g14/7g14/7g14",
  "/7g44/7ff7g17/7g23/7fdfff7f7g21/7fdffffbg22/bg17/7f7g374/b7fffff7fffdg19/7fffdg41/bg23",
  "/99g136/"]

/-- Packed bitset 27 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask27 : Nat := sunMask% [
  "f77f7fff7g13/7g47/7ffffffff7ff7ff7g17/77g399/7g57/7g163/bg17/3g11/dfff7g17/dfdfffff7ff",
  "f7fffffff5fff5f7g41/bffbg26/9dd9dg19/9fffdg13/dfd9dg13/bfffffbddfdg137/7g13/7fffffdg35",
  "/dfffdfffff7fffffff5fff5g13/dg269/7f1fffffffff7fdfff5f5g11/3g23/dg15/5fdfffffbg36/bfff",
  "ff9g14/dg11/dg29/dfff7g28/dffffffdg141/ddffdg11/5f7g39/5g11/dg20/dffff5g33/7fffff7f7g7",
  "1/7g30/dg14/9fffdg10/dg62/bg24/55g11/dg16/9g17/bbg29/bg10/dfffffdg148/dg11/5g29/dg11/d",
  "g174/b3f7fffbg11/dfffff3g43/7ffffffff9fffffbbg10/91g143/7g23/5fdg27/dfdg22/dffffbg11/3",
  "fffff5fdg151/7fff7f7g12/bg46/73g155/b7fffff7fffdg23/dg41/9g23/b9g136/"]

/-- Packed bitset 28 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask28 : Nat := sunMask% [
  "f7ff7g65/7g433/7g221/bg17/3fffdg29/dfffffff7fff7g13/7g41/bg53/bg18/bg16/bbg24/7bfffffb",
  "g28/7g30/bfffffffff3fffff3bg11/3g25/7fffffffdfffff7fffffdfffffffffdg25/dfffdfffff7ffff",
  "fff7fff7fdg11/dg383/bffbfffff9g14/dffdffffffffdg29/dffb7g29/7fdff9g14/b77fffbg11/7ffff",
  "fdfffff7f7fff9dg22/bfffffd5g10/bfffff77g10/bd7fffff7g23/7dffdg11/5f7dffff7dg32/5ffd7g1",
  "3/dg15/7fff7g135/bffffffffdg14/9fffdffffddffffdg38/bg23/dffdg22/7g17/7g10/dg17/bbg10/d",
  "g17/7bg10/93g27/7f7dffdffdff7fff7g37/dffdff77fd7g61/dg11/5g29/dg11/dg33/7fffff7g137/7g",
  "62/7ff7g14/7g20/7g135/7g23/7g31/dffffbfffffdg16/bg17/7fdg151/7fff7f7fffff7ffffffbg41/b",
  "ffff7bg154/bb3f7fff7fffdg19/7fffdg17/dfbfffffffffddff7fffffffbg19/3fffdfff7g19/3g33/5g",
  "25/dfff7g13/7g21/dg13/"]

/-- Packed bitset 29 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask29 : Nat := sunMask% [
  "f77fffff7g13/7g33/7f7g20/7ff7g16/7fff77g376/bbg21/7g42/bg30/3ffff3g154/7ff77f7g11/5ff5",
  "7g17/dfdffdff7fff7fffffff5ff75f7g14/7g23/bff37g10/7ff57g13/5f55dg19/9fffdfffff7fffffff",
  "d3d9dg13/bbffffb9dfdg135/bf7fdfdffffffdff7fdfffdfbg27/7fbfffdfdddfffff5fffffff5fdf5g13",
  "/df1g147/7g17/1fffdfffffff7ff77g13/5fff5f9fffdg13/1ff3dg43/5f1fffdfffff7fdfff5f5ffffff",
  "fff7f3g23/dg15/5fdfffffbg17/5g17/33ffdf1g15/df5fdfffffffdf35g22/bfffdfffdg28/dffffdfdg",
  "139/dfdfffdg11/5f7fffffffff7fff7g21/ddff5fff7fffffffdfdg15/dff5ffff5g16/7f77g13/7fff7f",
  "7f7fffffffff7f777g13/77777fffffff77ff7g27/77g26/dfffffbg11/9fffdg41/dg31/bg21/7fff7g13",
  "/7fffffdg11/7g15/bg13/dg35/dg19/557ffffffdfffff77g32/3577fffffff73ff7g52/7ffffffffdg11",
  "/dg29/dff7ffffffffdg36/dg137/b3f7ffdbg11/dfffff3g31/7g11/7ffffffff9dffffbbg10/b1ffff9g",
  "24/7g11/dfffff7g11/dg17/7f5g23/5g23/5g28/9g10/9g29/dffffffbg17/9ffffbg11/9dffffdg148/b",
  "fffffff77g16/7g18/7g20/bfffffbg155/b7fffff7fff9g11/bf5fffffffffdg30/bg10/9g23/b9g22/1f",
  "dffffffdff7ff7ff5f9g33/9f9g21/7fbg33/"]

/-- Packed bitset 30 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask30 : Nat := sunMask% [
  "f77fffff7g13/7g33/7f7g20/7ff7g20/77g399/7g239/7g14/77g25/7fff7fffffff7ff77f7g14/7g26/3",
  "7g10/7fff7g37/bfffffffff7ffffffffbfbg15/bffffbbg140/7g13/7g35/7g15/7fffffff7g287/7f7g1",
  "5/7f7g11/3g39/7fffffffbg17/7g17/33ffff7g17/7g11/7g23/bg201/7f7g39/7g37/7g18/77g13/7fff",
  "ff7g14/77g29/7g28/7g44/bg77/bg25/7g13/7g17/7g15/bg70/77g13/7g33/77fffffffff7g55/7g53/7",
  "g186/7g21/3g31/7g11/7ffffffffbfffffbbg10/bbffffbg24/7g17/7g29/7f7g47/7g76/bg22/bg11/bg",
  "163/7g16/7g18/7g20/bfffffbg155/b7fffff7g15/bf7g51/bg23/bbg136/"]

/-- Packed bitset 31 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask31 : Nat := sunMask% [
  "f77fffff7g47/7f7g20/7g19/7fff77g376/bg65/bg35/bg160/7g14/7g26/7g11/7ff77f7g14/7g314/7g",
  "15/7fffffff7g167/7g17/3g14/7g14/7fff7fbg17/7ff7g44/7fbg15/7g13/bg39/7fffffffbg35/b3fff",
  "fbg29/b7g22/bg201/7f7g39/7g32/7ffff7g18/77g19/7g14/7g26/7g32/7g32/bg11/bg77/bg21/7fff7",
  "g47/bg69/777g47/77fffffffff3g55/7g53/7g186/7fffbg17/3g43/7ffffffffbfffffbbg10/b3ffffbg",
  "24/7g47/7f7g47/7g266/bg25/7g39/bfffffbg155/b7fffff7fffbg11/bf7g75/bbg136/"]

/-- Packed bitset 32 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask32 : Nat := sunMask% [
  "f77fffff7g13/7g33/7f7g20/7g19/7g381/bbg64/bg30/3ffff3g259/bff77g10/7ff77g15/77g20/bfff",
  "ffffff7ffffffffbfbg14/bbffffbg139/bg15/7fffffffbg27/7fbg13/7fffffff7g19/7g180/7g18/7g2",
  "2/7g44/7f3g15/7f7g11/3g39/7fffffffbg17/7g17/b3ffffbg29/b7g224/7f7g39/7g32/7ffff7g16/7f",
  "77g13/7fff7f7g14/7g26/7g32/7g32/bg11/bg77/bg21/7fff7g13/7g103/7f7g12/7g34/77g65/7g53/7",
  "g183/b3fffffbg17/3g43/7ffffffffbfffffbbg10/b3ffffbg24/7g47/7f7g23/7g123/bg11/bg162/77g",
  "16/7g18/7g182/b7fffff7fffbg11/bf7g40/bg34/bbg34/7ff7ff7fbg33/bfbg57/"]

/-- Packed bitset 33 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask33 : Nat := sunMask% [
  "f77fffff7g13/7g33/7f7g20/7g19/7g381/bg22/7g42/bg35/bg160/7g15/7g25/7g11/7ff77f7g14/7g2",
  "3/bg56/bg18/bfbg14/bbffffbbg154/7g35/7g15/7fffffff7fff7g283/7f3g15/7f7g11/3g39/7ffffff",
  "fbg17/7g17/b3ffffbg29/bg23/bg201/7f7g39/7g37/7g18/7g14/7fffff7f7g39/7g31/77g32/bg11/bg",
  "77/bg25/7g13/7g17/7g202/7g53/7g183/b3f7fffbg17/3g43/7ffffffffbfffffbbg10/b3ffffbg24/7g",
  "47/7f7g147/bg11/bg163/7g35/7g182/b7fffff7fffbg11/bf7g51/bg23/bbg136/"]

/-- Packed bitset 34 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask34 : Nat := sunMask% [
  "f77fffff77g29/7g28/77g15/7f7g11/7g27/bbbffffffffbfffffbfbg36/bfffbfbffffffffbbfbg14/bf",
  "bfffbffbg255/bbfff7fbffffbffffffbfff7g42/bg30/3ffff3g17/bfbfffbbfffbffbffffffffbfbg33/",
  "bfbbg15/bfbfffffbg155/3ff77f3ffffffff3ff3g14/3ff3g20/bfffff7ff3fffffffffbfbg14/bbf7ffb",
  "3g138/bg15/7fb7ffffbg29/bg11/777fffffff7ff77f7fb7g10/7g150/7g53/bg17/3g39/b3fff7f3ffff",
  "fffff7fffff7f7fffffffff7g29/7f7fffffffff7bfffffbbg10/b3fffff7g18/3fffff3g59/bg26/bff7g",
  "148/7g17/7fffffffff7ff77g25/7f7f7g28/7g23/3g14/3ff3ff3f7fffffffff3ff3g17/bffbffbff7f7g",
  "29/77g32/bffbffffffffbg14/bg17/bfffffbfffffbg17/bg14/bg21/7fff7g13/7g13/7fff7g85/7f33g",
  "10/b3g34/bbffffffff7f73g14/7ff3g16/7g16/7f7g20/7g11/7g29/7g174/33ffff3bg17/3g40/77f7ff",
  "ffffff3fffff3bg10/b3g29/7g73/7g15/7g29/bg77/bg11/bg382/b7bfffb73ffbffbfffff3ffbf7g12/b",
  "g27/b73ffffffffbbfbg14/bff7ffbbg22/7ff3ffffffff3ff3ff7fbg33/bfbffffff3g16/b7ffffffffbg",
  "23/"]

/-- Packed bitset 35 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask35 : Nat := sunMask% [
  "f77fffff7g76/7g13/7g381/bg65/bg35/bg259/bfffffbffffffffbffbg14/bffbg41/bg14/bfffffbg13",
  "9/bg17/b7ffffbg29/bg13/7fffffff7fff7g15/7g267/7f3g15/7f7g39/7g11/7fffffffbg11/bfffff7g",
  "18/3fffffbg256/7g13/7g25/7fff7g28/7g23/7g14/3ff7ff3f7fffffffffbg29/7g31/77g44/bg77/bg4",
  "98/33ffff7bg17/3g40/7ff7ffffffffbfffff3bg10/b3g29/7g73/7g135/bg382/b7fffff7fffbg11/bf7",
  "g40/bg10/bbg22/bbg22/7ffbffffffff3ff7ff7fbg33/bfbg57/"]

/-- Packed bitset 36 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask36 : Nat := sunMask% [
  "ffffffff7g90/7g381/bbfffffbffffbffffffbg46/bg35/bg259/bff77fbffffffff3ff3g14/3ff3g20/b",
  "g20/bg160/bg17/b7ffffbg29/bg27/7ff7g10/7g222/3g44/7f3g15/7f7fffffffff7g41/7fffffffbg11",
  "/3g24/bfffffbg256/7fffffffff7fff7g29/7g28/7g38/3ff3ff3f7fffffffff3ff3g17/bfffffbg34/77",
  "g32/bffbffffffffbg14/bg23/bg23/bg14/bg39/7g17/7g440/bbffffbbg17/3g43/7g14/bbg10/b3g29/",
  "7g73/7g655/3ff7ff7fbg33/bfbg33/bg23/"]

/-- Packed bitset 37 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask37 : Nat := sunMask% [
  "ffffffff77g476/7g137/bfbg33/bfbg183/7ff7ffffffff3ff3g14/3ff3g41/bg242/7g164/7g71/3g46/",
  "7g77/bg10/bbg30/7g86/bg179/7fff7g29/7g67/3ff3ff3g11/3ff3g23/bg95/bg23/bg38/bg39/7g13/7",
  "fff7g446/7g18/bg40/7ff7g14/3bg11/bg29/7g729/3ff7ff7fbg33/bfbg33/bg23/"]

/-- Packed bitset 38 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask38 : Nat := sunMask% [
  "ffffffff77g58/77g15/7f7g405/bg10/7g42/bg35/bg28/bg11/bfbg33/bfbg180/bff7ff3ffffffff3ff",
  "3g14/3ffbg29/3g11/bg160/bg17/b7ffffbg29/bg11/777g13/7ff7g280/3g17/7g41/7g29/bg30/3g59/",
  "bg26/bg183/7g29/7g52/bg17/3g17/bg17/bfffffbg95/bg23/bfffffbg32/bg53/7g445/bffff3bg58/7",
  "7f7g14/3g12/bg29/7g73/7g646/bffffffff3ff3ff7fbg42/3g17/7g32/"]

/-- Packed bitset 39 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask39 : Nat := sunMask% [
  "f73f7fff3fffff7fffffbf7fffbg29/bg11/3f7g11/7ff7g12/3g27/bfbbffffffffbfdfdf9999g32/9fd9",
  "fffbbbffffffff99d9dffbg10/9f99ff9fd9g255/bffffffffdfdbf9ff7fffff5fffdffffffffdfddg14/d",
  "fbffdff9dff9f9dffffffff9f9dffbffdfffffffd9ffffdffbg15/bbbffbfbfffdfdfffffffff9b9bg27/d",
  "ffffdf9bg15/9fbffdg20/bg14/7fff7fbfffdf3fffffbfffff3fffdg11/7g25/7fff7g11/5f5fffdfffff",
  "ffbfffff9g20/bffbffbg10/dfdg13/9df9dg13/dfdfff9ffbdfdfd9ffffffffdfd9dg13/bfffff9fddg13",
  "5/bbf7fff9ddf5b5dff7fbfff5fbg29/bfffdfdddffb3f7fffffff59df5fdbffdfffffffd95dffff5g261/",
  "3f1fff1f7fff7fdfff1f1g27/dfffffbfdfffff3fffffffff5fdg17/9fffdf5g21/bff9dfbffbffbfff7fd",
  "ffdffffffff9g23/bffbffdff95g25/9fffffdff9g142/5dff5f5fff7fffff5f7dg11/d7g25/5f5d7fffff",
  "ffdffdff5g11/dffdffdf5dg17/bffff3fff7f7fff3fbfff3f3bffffffffbffbg16/bbffbffbffff3g12/b",
  "ff7g13/7g27/bff9ffffffffbfffff9fffdg10/9g17/bffbffbdffff9dfffffff9ff9ffffffdg13/9ffdg1",
  "4/73ffffff1bff137bffff9fff195bffffffff99fbg14/d9bbff9ffbfff9dbg15/7g11/b3fffdg137/77g1",
  "0/57dfffffdfff5ddg27/dfdfffffffffdfdfdg26/ddg142/33b7fff99dfff5fffffdfdg14/dfddg15/9g1",
  "0/57d5ffffffff1f9dff3g12/1bffffd9g136/7g10/b5dfffffffffdffdg27/dffffffddffd5ddffffffff",
  "9fddffbg12/1fffff5g147/7bffff7fff7f7g12/bg29/7ff7ffffffff7ffff73g155/37bffff59ff9359g2",
  "0/dff9g14/dfdffffffdffd57dffffffff93f9ffdg11/bf7bff9f5g17/bfff3f99ff3ff9ff3f9fdg16/d5g",
  "27/9b5g13/7g35/"]

/-- Packed bitset 40 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask40 : Nat := sunMask% [
  "f7ff7g65/7g55/bfbbg14/bfbbg34/d9ffffbbffffffffdfdddg13/9f9g285/5g15/dg55/dg147/7fbg17/",
  "3g15/7g25/7fff7g13/7g276/bff7g13/7fffffdg35/dfffdfffff7fffffff5dff5fdg401/bff9g14/dffd",
  "ffffffff9g29/dffb7g25/9fffffdff9g142/5dffdg11/dffdg11/dg26/5f5f7fffffffdfffffdg164/dg1",
  "4/9g14/dg24/dffffdffffffffdg23/dffdg22/5g11/dfffff7g10/9g17/bg11/ddg16/7g11/b7g153/dg1",
  "1/5g29/dg11/dg174/77f7g34/dg16/dg10/77d7g10/dfff7g12/5ffffffdg136/7g53/dg11/5dg34/7g15",
  "3/7fff7f7g12/bg203/b7bffff7fffdffdg20/dff9g14/dfdffffffdffddfdffffffffdg19/7fffdg23/3g",
  "33/7g29/7g13/7g35/"]

/-- Packed bitset 41 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask41 : Nat := sunMask% [
  "f77f7fff7g13/7g47/7g11/7ff7g418/7g239/7g15/7g25/7fff7g11/5g40/bfffffbg26/9df9dg19/dfff",
  "dfdff9ffffffffdfd9dg13/bfffffbfddg138/7fffffffdfffff7fffffdg35/dfffdfffff7fffffff5fff5",
  "g13/dg269/7f1fffdfffff7fdfff7f7g35/dg15/5fdg17/bfffff5g24/9g14/dg11/dg29/dffb7g34/9g14",
  "2/5dffdg11/5f7g13/7g25/5ffd7fffffffdg17/dffdffff5dg32/7fffff3f7fffffffffbg23/bg37/7g30",
  "/dg14/9g14/dg24/dffffdg32/bffdg22/5g11/dfffffdg10/9g17/bg29/7g166/dg11/5g41/dg174/33f7",
  "fffbg11/dg16/dg29/7ff7ffffffff9fffff3g12/1g143/7g12/dg65/ddg15/3fffff5g376/b7fffff7fff",
  "dg23/dg29/dg11/9bg22/bg23/7g11/7g51/7g13/7g35/"]

/-- Packed bitset 42 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask42 : Nat := sunMask% [
  "ff7fffff7g59/7g16/7g42/bbffffffffbfffffbfbg36/bfffbfbffffffffbffbg16/bbffbg281/7g42/bg",
  "54/bfffffbg15/bfbg35/bg419/bfffffbg11/bfffffbg29/bg13/7fffffff7fff7g285/3g17/7g41/7g29",
  "/bg30/bg59/b7g25/bffffffffbg174/7g25/7f7f7g13/7g38/bg35/bg17/bfffffbg65/bg14/bg14/bg23",
  "/bfffffbffffffffbffbg20/bg30/3g41/bg11/bg29/bg166/7g217/3fffffbg58/77f7g14/3g12/bg143/",
  "7g480/bfffffbffbg26/bg38/bffbg14/bfffffbg26/bffffffff3g50/b7g13/7g35/"]

/-- Packed bitset 43 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask43 : Nat := sunMask% [
  "ff3fffff7g11/bfffffbg29/bg11/3g29/bg27/bfbbffffffffbfdfff99b9g32/bfd9g14/dfdddg13/df9f",
  "fffffbg266/dffdff7fffff5g14/dg17/bffdff9fffffbg11/dg23/bg16/bfffbfbfffdg11/9bbg35/9g21",
  "/dg397/bfffff9fffffffff7fbfff5fbg29/bfffdfdg15/5fdf5fdbffdfffffffffdg390/9ffffffffbfff",
  "7fdg11/9g23/bffbffdff9g26/9ffffffffbg142/5dffdg11/dffdg11/dg26/5f5fffffffffdfffff5g161",
  "/bffdffffffffbfffff9g14/dg29/dg50/7fffffffdbffd7ffffffdfffdbfbffffffffdffbg15/bffffdff",
  "ffffbfbg15/7g11/bg142/7g11/dg11/5dg40/dfdg28/ddg163/dg16/ddg15/bg10/57dg11/ddff3g12/9f",
  "fffffbg136/7g12/dfffffffffdg37/dg21/bg397/bffffd9ffd7fdg20/dff9g23/dffd5fdffffffffdffd",
  "ffdg11/bg25/bfffbffbffffffffbg50/bg14/7g35/"]

/-- Packed bitset 44 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask44 : Nat := sunMask% [
  "3b3fffffffffb337ffbfbbg14/3373ff3333ff3333ffbbbbffbfbbffbf33ffffffff3f33ff33f3ffffffff",
  "bfbbffbbbbff33ffff33f7ffbfd9ddffffff999dddbd99ddg24/bfbbffbfbbff9d99fdbbbbffffffff9f99",
  "dd99f9dd9999ddd999fd9bbffdd99fff99f9dffb11d1ffffffb915d33591d5g12/1151d1f151d1333bf3ff",
  "ffff99f9f97333f3ffffff5f1fd1ffffff1311d5f9f9fdff99fd333ff311f1ff1f11f3ffffff9115f335d1",
  "f1g18/5159f1777ff7fbfbfbffffff1113f1ffffff3f33ff11f1f11111fddddfffffffff333ff3f1f1ff9b",
  "1f51ffffff9115df37915g13/555555151151333373ffffff99d9fb133153ffffff9f99d919f95f111155f",
  "ffffffb99fd111ff111f17f1b1ff1ffffff915f71g24/333f7b777f77bbfffbb99ff9111f71ffffff1f1f7",
  "111ff7115ff7d9f9ff99b9ffd333ff311ff7g121/1ff1f1g12/3ff1f1g12/1ff1f11ff1ff7ff7f7bffffbd",
  "ff9f91ff1f9ffffff1ff1f19ff9f91ff9fd9ff9ffffffff5ffff13ff3g122/9fb9d9ffffffbf15593fd1f1",
  "g12/3f73731f1151fff373bfbbff9fdbf9df5555ffffff1f115f5ff1513f1155df9ff99fbbfd1f1ff11ff1",
  "7f5bf157ffffff911555fd9955g13/1ff553333f7333377ffffff99d9fd111155ffffff1f115511f355151",
  "15599f9fdffffff511ff519f15g122/b1f51ffffff9f1f51b59f59g12/915f51955f53b3ff73bfbffb999f",
  "f99f1f51ffffff9f1f5191ff51933f55f99ff99f9ffd911ff1f3ff5f1ff153ffffff91f55535f151g12/15",
  "fff111f15133ff73bbfbfb99f9f919f951ffffff1ff55111f15f55f55599f9f99ff9fd11fff9g126/3f117",
  "1ffffff9f157f3f9171g12/3f51711f157f3f3f73ffffff9f99ff1f1371ffffff1f33715ff5751f51759f9",
  "9f9ffffff1f1ff31fff7f3fb3f7ffffff9fd5f13f91f1g12/1fd1f5ff91ff3fb3f3bfbbfb9f99fd3f91f1g",
  "12/1ff1f11f91fdff99f9ff99fd9f9ff91ff5ff1f1351ffffff9f15513fd553g12/1f51f9ff11517f7f77b",
  "ffbfbdf9bf95f1155g15/1511f1f559f9bf99f99ff1f3ff51ff15f5f57f7ffffffddfffd75d7f5g12/5557",
  "f55557f57777f7ffffffdddffd7557f5g13/5f7f5555ff5dfdffddfdffd55fff577g124/1f19d5ffffff95",
  "15d5g18/3751ddff75d53733f7bffbff9d99fd3733f7fffffffff1ddffffff1511d59d99fd9ff9ff155ffd",
  "f7f3ff1bd1fffffffff19553f79d53g12/11f15311b1f333bb73bbbbfb9999fb5fd557ffffff3ff37311f1",
  "531395d79999fbffffff11bff3g18/91355135d551g12/d9f9d91f3551f3337fbbbbfbfddffd113551ffff",
  "ff1f31d991ff715d5555bf9bf99f99ff111ff91fff5ffbf373ffffffb3377g19/33737333f373333373bbb",
  "bffbbbbfb33337bffffffff3f7333f3f333f377bbbbfbbbfbff333ff7bbfbff5f5555ffffffb91559359dg",
  "14/11f571f1155f333f73bfbffbf9bdf9555555ffffffffd55113ff51f99ddfffffff9bbffd111ff913f55",
  "g121/1f5151ffffff9f15513f9151g14/5f511f11f13fb373bfbbfb9ff9fbff1151ffffff1f11511ff1531",
  "f3155ffffff9f99fd3ffff31ff1ff7f5555ffffffb1155f3f9151g13/9dfd9ffffff333373bbbbfffd99f9",
  "f555f5ffffffbf31513ff95171195dffffffbbf9fd31ffff31f15f3bd151ffffff91d55175d15g13/11d1f",
  "1d5d55533f3f3bbfffbf9d9f991f151ffffff1fd9519df9dd11d95599d9f9dbd9fd11fff111f15ffb1351f",
  "fffffb1175d359351g12/39575131135133337bg13/11351ffffff3f135131f35131135g13/333fff31f35",
  "f"]

/-- Packed bitset 45 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask45 : Nat := sunMask% [
  "3b3fffffffffb337ffbfbbg14/3373ff3333ff3333ffbbbbffbfbbff3f33ffffffff3f33ff33f3ffffffff",
  "bfbbffbbbbff33ffff33f7ffbfd9ddffffff999dddbd99ddg24/bfbbffbfbbff9d99fdbbbbffffffff9f99",
  "dd99f9dd9999ddd999fd9bbffdd99fff99f9dffb11d1ffffffb115d33591d5g12/1151d1f151d13333f3ff",
  "ffff99f9f93333f3ffffff5f1fd1ffffff1311d5f9f9fdff99fd333ff311f1ff1f11f3ffffff9115f335d1",
  "f1g18/1151f1777ff7bbfbfbffffff1113f1ffffff3f33ff11f1f11111f5dddfffffffff333ff3f1f1ff1b",
  "1f51ffffff91155f37915g13/555555151151333373ffffff99d9fb133153ffffff9f99d911f15f111155f",
  "ffffffb99fd111ff111f17f1b1f71ffffff915f71g24/333f73777f77bbfffbb99ff9111f71ffffff1f1f7",
  "111ff7115ff759f9ff99b9ffd333ff311ff7g121/1ff1f1g12/3ff1f1g12/1ff1f11ff1ff7ff7f7bffffb9",
  "ff9f91ff1f1ffffff1ff1f19ff9f91ff1f59ff9ffffffff5ffff13ff3g122/9fb9d9ffffffbf15513fd171",
  "g12/3f73731f1151fff373bfbbff9fdbf95f5555ffffff1f115f5ff1513f1155df9ff99fbbfd1f1ff11ff1",
  "7f1bf157ffffff911555f59155g13/1ff553333f7333377ffffff99d9fd111155ffffff1f115511f355151",
  "15599f9fdffffff511ff511f15g122/b1f51ffffff9f1f51b59f51g12/915f51955f53b37f73bfbffb999f",
  "f99f1f51ffffff9f1f5191ff51933f55f99ff99f9ffd911ff1f3ff5f1ff153ffffff91f55535f151g12/15",
  "fff111f15133ff73bbfbfb99f9f911f151ffffff1ff55111f15f55f55599f9f99ff9fd11fff1g126/3f117",
  "1ffffff9f157f3f9171g12/3f51711f157f3f3f73ffffff9f99ff1f1371ffffff1f33715ff5751f51759f9",
  "9f9ffffff1f1ff31fff7f3fb3f7ffffff9fd5f13f91f1g12/1fd1f5ff91ff3fb3f3bfbbfb9f99fd3f91f1g",
  "12/1ff1f11f91f5ff99f9ff99fd9f9ff91ff5ff1f1351ffffff9f15513fd553g12/1f51f1ff11517f7f77b",
  "ffbfb9f9bf91f1155g15/1511f1f559f9bf99f99ff1f3ff51ff15f5f57f7ffffffddfffd75d7f5g12/5557",
  "f55557f57777f7ffffffdddffd7557f5g13/5f7f55557f5dfdffddfdffd55fff577f7g122/1f11d5ffffff",
  "9515d5g18/3751d5ff75d53733f7bffbff9d99fd3733f7fffffffff1d5ffffff1511d59d99fd9ff9ff155f",
  "f5f7f3ff1bd1ffffffffb19553f79553g12/11f15311b1f333b373bbbbfb9999fb5fd557ffffff3ff37311",
  "f1531395579999fbffffff11bff3g18/91355135d551g12/99f9d91f3551f3337fbbbbfbfddffd113551ff",
  "ffff1f315111ff71555555bf9bf99f99ff111ff11fff5ffbf373ffffffb3377g19/33737333f373333373b",
  "bbbffbbbbfb333373ffffffff3f7333f3f333f377bbbbfbbbfbff333ff7bbfbff5f5555ffffffb11551359",
  "5g14/11f571f1155f333773bfbffbf9bdf9555555ffffffff555113ff51f99ddfffffff9bbffd111ff113f",
  "55g121/1f5151ffffff9f15513f9151g14/5f511f11f13f3373bfbbfb9ff9fbff1151ffffff1f11511ff15",
  "31f3155ffffff9f99fd3ffff31ff1ff7f5555ffffffb1155f3f9151g13/9dfd9ffffff333373bbbbffbd99",
  "f9f555f5ffffff3f31513ff151711155ffffffbbf9fd31ffff31f15f3bd151ffffff91d55135d15g13/11d",
  "1f155d55533f3f3bbfffbf9d9f911f151ffffff1fd1519df9dd11d15599d9f9dbd9fd11fff111f15ffb135",
  "1ffffffb11755359351g12/315751311351333373g13/11351ffffff3f135131f35131135g13/333fff31f",
  "35f"]

/-- Packed bitset 46 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask46 : Nat := sunMask% [
  "7f3fffffffffb77fffffbg15/3g11/373fffbfbg11/3fffffffff3f7fff3g11/bfbfffffffff37ffff37g2",
  "2/bf9ddg27/bbffffffff9f99g14/9fd9df9g11/d999ffbfbfffd9bfff99f9g124/bbffffffffdffdfffff",
  "dg33/bfbffffffffd99fffffffffbffbffddfdffbbbbffdg18/df9g14/d1fdg32/73fbffffffffdff9fff7",
  "f9g11/9ff79fdff73fbfffffffffbfbfff1g12/bfffffffffdg41/bfffffbfdfffdf9g15/9fffffbfffff9",
  "f9ffffbbfffbbbfff99g366/bg12/dffbg35/bfbfffdfdfffffff7fffffff1fdd5f5ffd5fffffffdfdfffb",
  "fbfff5f9g251/bfffffffff9f7fffffdg27/bfffffffbfff9fffffff3g11/5ffff1ffffbf3ffff99ffffff",
  "fff959ffff3g16/9ffdff7ffd5g13/1g11/3fff7fbfffff9ffdff5ffd7fffffff5ffd5fffffff7fffff9ff",
  "fffbfffff3g143/9f7dff3ffdg14/3ff97fffffff3f3f7g13/5f5f7fffffff9f7bff5ffd7fbffbg14/5f1f",
  "ff3fffffffbbg11/dffff9dg17/9g10/bfffffbbfffff9ffff99g17/dg10/ddg17/dg20/bfdfdg31/bffff",
  "fdfdfffdfdfdg31/bfffff9fffffdfffff7g11/ddffff7fdg15/5g11/7f7fffffffffdfdffff77g16/5fff",
  "f777g15/55ffff77g124/7f3fffffffffbf7g21/3g11/37bfffbfffffbfbfffffbg13/dfffffffff3ffffd",
  "9fffffffff755ffff7g137/9fdffffdfdg16/ddffffffffbbffffbbg10/9bddg10/9dff9g12/9bffffbbff",
  "ffdg131/7f7ffffffff97dg23/d7ffffffff73g12/dfff55d5g14/3ff5ffbbg10/bbffff51ffff3g136/bf",
  "ffffbf9ddg31/bfbfffdffdffff9fdfffffffdfddffffffffbfbg15/bfffff9ffdg15/dfdffffdddg17/dg",
  "21/ddfffdddg11/ddfffffdg20/dfffffdfdfffffbffffffff91fdfffffdg14/9ff9ffffffffb3ffffbfff",
  "fffff9ffd1f9ffffffff9ff9ffddfdffb7fbffbffbfffbfffff1ffffb7fbffffbbffffffffbfffff3fbf7g",
  "13/3fff7fffffffffbb7g15/bb7g13/3fffff3ffb7g13/3fbfffbffbff"]

/-- Packed bitset 47 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask47 : Nat := sunMask% [
  "7f3g53/bg11/3g29/bg41/dg41/ddg16/ddg14/dd9fffffbfffffffffdffdg255/5fdg47/dfff7g13/dg40",
  "/bg59/dfffffbg15/dg11/df9g15/ddg366/bg53/bfffffdg15/5fdfff5g13/dfffffbg411/5g29/dffd7g",
  "25/dg182/9g28/5f7g52/bg16/9g18/bg16/bbfffffbffff9g29/dg87/dfffdg49/7g17/7fdg41/dg22/7g",
  "28/7g125/7g35/7g60/ddg154/9g25/dg16/bg10/dfdg11/9fff9g12/9fffffbbg147/9g90/bg155/bg35/",
  "bg11/bg174/bg32/dff9g23/dffd5fdffffffffdffdffddg29/7g40/7fff7g28/b7g13/7g35/"]

/-- Packed bitset 48 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask48 : Nat := sunMask% [
  "ff7g65/7g69/bg44/bg14/bffbg17/bffbg270/bg49/bfffffbg11/bg21/bfbg16/bg51/bfffffbfffffff",
  "bg481/7g13/7g343/3g11/7ffff3g11/bbg57/7g29/7g11/7fff7g13/bfffffbg173/7fff7g25/7fff7g52",
  "/bg16/bg18/bg16/bbfffffbffffbg105/bg47/bg293/7g259/bg10/bbg12/bfffbg12/bbg623/bg35/bg1",
  "4/bg12/bfbffffffffbffbg21/bg34/3fbg47/bbg50/"]

/-- Packed bitset 49 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask49 : Nat := sunMask% [
  "g142/dg27/bbg11/9g16/d9g22/bfffffbffffff9g143/dg33/bg25/bg35/bg65/dg17/dfffffdg34/bg59",
  "/dg35/dg11/bg450/dfffffdg328/bg23/5ffff3g295/dg17/b7g221/dg159/dg275/dg190/bbffffbbg24",
  "/9fffbg12/9bg461/dg78/dg40/dg161/bg18/7g97/"]

/-- Packed bitset 50 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask50 : Nat := sunMask% [
  "ff7g137/dfdg39/9dg16/ddg22/bfffffbffff9fdg125/bg51/bfbg33/bfbg21/df9g15/7g49/dg17/dfff",
  "dg36/bg59/dg35/9fffffbg10/9g445/dfffffdg455/dg17/dg245/dfffffbg208/dg77/dg41/dg179/7g7",
  "9/dg15/dg11/5g185/bg24/9fff9g12/9fffffbbffffdg432/dg17/dg35/dg125/bg35/bg23/9g17/dfffd",
  "fdfffffbg21/7fbfffffbg89/bg23/bff"]

/-- Packed bitset 51 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask51 : Nat := sunMask% [
  "g36/7ff7ffffffff77g18/77g11/7ff77f7g45/bffffbg29/bfbbffbfbbfffffbfffbbbffffffffbffbfff",
  "ffbg14/bfbg147/bfffff7g29/77fffffbg11/b3fffffffff3f7g51/bbffff3ff7g26/77f7ffffffffbffb",
  "ff7b33g11/bg21/bfbffff7g21/bg41/bfffffbfbfffffbg15/bg173/3ff3g14/3ff3g11/7ffbg11/7ff7g",
  "11/bg179/7g29/7g17/7g14/7ff7g45/bfffffffbg27/bg13/bffffbbg15/bfbfffffffffbg154/bg35/b3",
  "ffffffbg11/3g11/7ffff7g12/bg57/7g11/3fff7g13/7ffbffffffff7ff7g14/bg155/bg23/3ff37fffff",
  "ff3g13/bbffffbf7fffffffbg17/bfbg39/3ff3g14/3ff3ffffffff3fb3ffbfbbfffffbff7fbg63/bg41/b",
  "g47/bg270/7g22/7g11/77f7g14/7f77g188/bg30/33f7fbbbg10/7777fffffffbff3ffbbg12/bg34/bg34",
  "/733f7fbfbfffffbffff33f7fffffffff7fff3bg11/bg310/bfbbffbfffffbffbg17/bffbffbg290/3ff37",
  "g13/bg14/37g16/3ffffffffbffbg38/"]

/-- Packed bitset 52 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask52 : Nat := sunMask% [
  "g138/bg44/bfffbbbffffffffbffbg20/bg278/7g29/7g11/bg17/bg23/bg26/bg47/bfbfffffbg192/7g2",
  "9/7ffbg11/7ff7g11/bg179/7g29/7g17/7g14/7ff7g340/3g11/7ffff7g12/bg57/7g11/3g17/7ffbffff",
  "ffff7ff7g14/bg179/7ff77fffffff7g21/7g70/7g17/bg11/7ffffbbfffffbg110/bg47/bg293/7g11/77",
  "g239/33f7g14/77f7g14/bg12/bg759/3ff7g30/7g16/3g50/"]

/-- Packed bitset 53 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask53 : Nat := sunMask% [
  "g133/bffffbg44/bfffbg10/bffbfffffbg14/bg389/bg47/bfbg195/3ff3g14/3ff3g29/7g11/bg242/7g",
  "355/7g17/bg69/bg32/7g14/bg179/7ff7g30/7g67/3ff3g14/3ff3g16/bffffffbg68/bg89/bg326/7g23",
  "7/7ff7g27/bg71/3f7g14/bg29/bg312/bg327/3ff77g29/7g16/7ffffffffbffbg38/"]

/-- Packed bitset 54 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask54 : Nat := sunMask% [
  "g133/bg49/bfffbbbffffffffbffbg20/bg185/77g28/7f7g51/bffffffff7g38/bffbffffbg12/bg23/bg",
  "26/bg41/bfffffbfbfffffbg15/bg176/bg14/7ffbg41/bg291/bg35/bg202/bg35/b3g106/7g11/3fff7g",
  "16/bffffffff7ff7g14/bg155/bg23/3ff3ffffffff7g13/bbffffbfffffffffbg17/bfbg153/bg41/bg47",
  "/bg552/bg42/bg34/bg35/33f7fffbg10/bbg11/7g16/bg312/bg30/bg299/37g13/bg14/37g16/bffffff",
  "ffbffbg38/"]

/-- Packed bitset 55 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask55 : Nat := sunMask% [
  "g133/bg36/bbg11/bfffbbbg11/bg22/bg202/bg73/7g41/bg17/bg23/bg76/bfffffbg432/7g29/7g35/7",
  "g45/bg35/bg35/bg11/bg191/3ffffffbg23/7ffff7g86/7g28/7g197/3g28/bg820/bbffffbbg24/bfffb",
  "g12/bg431/bg330/77g28/37g16/bg11/bg38/"]

/-- Packed bitset 56 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask56 : Nat := sunMask% [
  "g123/dfdfffffffbbffffff9dg27/bbg11/9fffbfbg10/b9fdg11/dfffffffbbffdffbffffffddg14/bbff",
  "bfff3g17/bfbfbfbg21/bbbg10/3ffbg20/bbffff3ffbfff7g19/bfffffbg19/bfffff7fffffffffbg20/7",
  "ffff3fffbg25/7g25/7g23/dfdg15/dg17/dfdfffdfffffffdg17/dfff5g64/bfffffbg11/bg23/bfffffb",
  "g132/dfdg15/9f9g15/bfbfff9g13/bfffdfffff9fdfffffffff9fbfffffffffbfdfffdg13/bg130/dg18/",
  "bg16/7bfffffbffff7g17/dg18/bg23/bfffffffffdfffffffffbfffffff9g21/bfffffbfbfffffffffbfb",
  "fffffffdg13/bg11/bfffdg11/dfbf9g127/dffffffffbffbfffffbg22/dbf3fffbffbffbfbbffffffffdf",
  "fffffffbff9f7fffffbbg14/dffbff9g28/ddg17/bffffd9ffff7bfffffbg27/77fffffddg11/dg146/bg2",
  "4/3f9fffdffffff7bg14/bg11/b7fbg11/dg148/ddg16/dg24/9ff7g19/dg18/bfffffdg14/7ffdffffdg2",
  "4/dg255/7g23/dg35/dg154/bffbfffdfbg21/dfffffffffbbffbfffffffbbdg11/9fffbfffbffffffffbb",
  "g10/bffbg19/bbg28/bfffff33f7fffbffffbbffffbbg11/3ffbf3g11/bfffffbffffff3ffffbg258/bffb",
  "g23/bffb9ffffbffbffbbfbfffbg17/9f9ffffffffbfddffffffffbbfffffffbg55/bg41/bg11/bg11/7g1",
  "37/bfffffff37bg25/3f77bg13/bfbg11/3fbg36/"]

/-- Packed bitset 57 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask57 : Nat := sunMask% [
  "g133/bffffffffdg27/bbg11/9g16/b9g21/bbfffffbffffffddg170/7g65/7g25/7g41/dg17/dfffffdg2",
  "9/5g82/bg23/bfffffbg373/dg128/bfffffffbg27/bfbg11/bg21/bg11/bg17/bfbg171/3ffffffbg23/b",
  "ffff7g121/7g232/bg163/dg17/dg95/dg340/dg195/bbg24/9fffbg12/bg431/bg12/bg17/9g22/bbg267",
  "/bfffffff37g26/3f7g29/3g38/"]

/-- Packed bitset 58 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask58 : Nat := sunMask% [
  "g142/dg27/bbg11/9fffffbg11/9g22/bg184/7g30/7g227/bg415/dg65/dg52/dg39/bfffffbg11/bfbg2",
  "25/3g11/bg104/dg40/77g190/3fffffdg22/bg175/dg17/dg47/dg388/dg195/bbg41/bg64/bfffff33ff",
  "fffbffffbfffffbbg11/7g16/bg306/b9ffffbg30/9g22/bbg63/bg212/7g26/3f7g15/bfbg11/3g38/"]

/-- Packed bitset 59 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask59 : Nat := sunMask% [
  "g142/dg27/bbg11/9g17/9g22/bfffffbg52/bfbg34/3g23/bbffffbg58/7g65/7g204/bg23/bfffffbg37",
  "3/dg118/dg39/bfffffbg11/bfbg51/bg170/dffbg11/bg145/77g196/dg34/b7g162/dg17/dg622/dg10/",
  "bg24/dg16/bg11/bg52/bfffff33fffffbffffbg18/3g16/bfffffbffffffbffffbg288/b9ffffbffffffb",
  "g23/9g22/bbg63/bg65/7g173/3f7g29/3g38/"]

/-- Packed bitset 60 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask60 : Nat := sunMask% [
  "g142/dg27/bbg11/9g17/9fdg11/dfffffffbbfffffbffffffddg40/bfbfbfbg34/3ffbg20/bbffff3ffbf",
  "ff7g25/bg19/bfffff7fffffffffbg55/7g121/7g82/bg23/bfffffbg373/dg18/bg17/bfffffbg41/bg23",
  "/bg49/bfffffbg11/bfbg21/bg11/bg17/bfbg169/bfbg41/bg50/ddg63/7ffffffdg190/dg35/7g13/dg1",
  "48/dg17/dg24/bff7g59/7fffffffdg526/dg10/bg24/9g16/bg11/bg410/bfff9g11/bfffffbg17/9fbg1",
  "1/dfffffffffbg303/3g31/bg38/"]

/-- Packed bitset 61 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask61 : Nat := sunMask% [
  "g170/bbg10/b9fdg14/99fdffffffffdfddfffffffbbfffffbffff9f9dfff7ffbffffffff7g22/7fffffbf",
  "bfbg13/bfffbg14/3ffbg20/bbg19/bg37/9fbfffffffffbfbfbg31/bfbfdg13/7fffff1f9g15/77g46/df",
  "dg16/ddfdfdfffffddffdg19/7g59/bfffbfddg17/bffffdfffbfdffffff9ffffbbffffbbffbf9g369/bg3",
  "5/bfffbfbg15/bfbg15/dfffffdfbg23/bg43/bfffffbfffffbfbfffffffffbfbg21/bg11/bg17/bfbg169",
  "/bfbfffbffbffbg20/bffffbfffffbbg92/dg28/ddfffffdg154/7g27/9fffffbffbg28/7ffffdffffdffd",
  "g17/bg128/7fdbg38/5f7g15/9ffbg26/9fffff9ffdffbfffffbffdffffdg63/dffdg32/dg144/dddg40/d",
  "g15/99fdg15/bdg10/bdfff9dg10/dffdg19/7ff7g20/3fb7fffbbfffbbffffbfbfff99bg17/bg10/9fdg6",
  "2/bg11/bbbfffbbbg23/9fff9fffffdffffff9fffffbffff99g172/ddfdg14/dfdg16/dddffffffffdffdg",
  "14/dg133/dd9g35/bfffbfffffffbfffbfbfff9fbg15/9d9fffffffffbg11/bg11/9g247/bfffffff7ff7g",
  "32/bfffbg27/b7bfbfffbg19/3g10/"]

/-- Packed bitset 62 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask62 : Nat := sunMask% [
  "g182/b9g16/99g10/dfdfffffffffbfffffbffffff9g213/bfbg23/9g15/7g66/dg11/dg89/dg17/bg17/9",
  "fffffbg438/bg17/dfffffdg648/7g33/bg31/7ffffdffffdg209/9g29/9fffffbfffffbg113/dg203/dg1",
  "9/dg27/dg48/bg10/bg11/9bg17/bg10/9g76/bbbg29/9fffbg12/dfffffbfffffdg209/dfdg11/dg148/d",
  "g59/dg17/dg35/dg362/"]

/-- Packed bitset 63 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask63 : Nat := sunMask% [
  "g170/bbg10/b9g16/b9g21/bbfffffbffffff9dg178/bg33/bfbg21/7fbg65/dg17/dg118/bg22/bbfffff",
  "bffffbg533/bfbg33/bg11/bg17/bfbg178/bg23/bffffbfffffbbg121/dg387/7g361/dg284/bbffffbbg",
  "24/9fffbg12/bg11/bg372/ddg58/dg17/dg359/bg38/"]

/-- Packed bitset 64 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask64 : Nat := sunMask% [
  "g170/bbg11/9g16/b9fdg11/dfffffffbbfffffbffffbfdg45/bfbg15/bg18/3ffbg20/bbg107/bg23/bg8",
  "5/dg11/dg104/bg22/bbfffffbffffbg405/bfffffbg41/bg23/bg49/bfffffbg11/bfbg33/bg17/bfbg16",
  "9/bfbfffbg26/bg10/bbg121/ddfffffdg188/bffbg41/dg550/dg16/9g17/bg11/bffffbg60/bg10/bg12",
  "/bg17/bg10/bfdg74/bbbg29/dfffbg12/bg11/bg372/dddg35/bfffbfffffffbfffffffff9g17/9fbffff",
  "fffffbg11/bg303/bfffbg27/bg38/"]

/-- Packed bitset 65 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask65 : Nat := sunMask% [
  "g182/b9g16/b9g13/dfffffffbbfffffbffffff9g16/7g28/bfbfbg13/bfffbg14/3g23/bbg107/bg23/bg",
  "85/dg11/dg104/bg22/bbg416/bfffffbg15/bg25/bg485/dfffffdg154/7g33/bg31/7g12/dg188/7g20/",
  "bg32/bfffffbg301/dg35/dg50/7ff7g20/7g12/bg11/bbg17/bg10/bfdg62/bg11/bbbg29/dg28/bg175/",
  "dg35/dg11/dg148/dg37/bg21/dg17/dfdg33/dg323/bg27/7g10/"]

/-- Packed bitset 66 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask66 : Nat := sunMask% [
  "f32af7fffffff32a2ef74c46ffff0ef308fffffb06f74cf7fb888ef3993ff7ccg16/888fff1c17f30c66fb",
  "8f8efffffff3fb17f74cf6fbaefafffffff9acb8fddcfcf9fc9cf9ccbffffffff99cfbfdccdcff8cb8f98c",
  "fag11/aff8c98ffffffffccb8f98fb8ffaebeffae98f98cf8fbaafaffffffff2aa0f54ec4f1fb91f10a8ff",
  "1fb80f10af3ff8e8cf7eeeef1fff2fffffff7ffbbff0af0f10ef3f18aa8ffffffffaaaffffffff10ff0f3f",
  "bf3fffffff9f973fffd55f1fb11f9f99ff1f911fdfdfffffdddf1f93bf1f9f3fffffff7ff7ffffffff1fd1",
  "1f3f931fbff99fffbbff3fb11f5f9f1fbbbfbfffffff33b3ff75d5ff3f91ffb9f9ff7f915ff39f3fb999ff",
  "39979f3f9f3fffffff7ff3fff191ff71d1ff31f31fb9f99ffbbbff33b33f319f1fbaaf2fffffffdecf5fdf",
  "cf4fbf8f0fb98fffffffff98afffdccfdf988f8fdcff2g11/2ff9ff1f98dfffddcf4f98ff8ffaafef98af0",
  "f989f0f3faf2g15/eeef3fa22f3fa2ff3fa22f7faf3fbfaaaf3fe3af7fef7fffffff7ffa3fffaaaf3feb3f",
  "3fba2fbffaafffaaff3fe26f3fef2fbaafbfffffff9a8f9fdcdfdf9f8f9f988fffff9f9f988fff98cfff99",
  "8f9f9a8fbg11/bffb9f9f9ccfff999f9f98ff9ffaffffb8af9fbbbfbf32af2g13/74cc6f1f800f1080ffff",
  "ffff108f3f98ff8f5ca68g16/66ff0c08f10c01f32a22f98f8cffbbbff71a02f508f0f32ff2fffffff12cf",
  "0f54ef4f1f8f1ff08fff1fff0ff08f3f9c8f8f188f8f188fffffffff7fff3ff0cf0f12cf1f988fff98ff8f",
  "faafef54af1f10ff1ff2ff2fffffff13931f54c45f3fa32f9888ff5ff00fffffffdfcccf1882cf1effag14",
  "/085ff98ea9f50f20f99f8ffffffff55f55f108f1fffaf3fffffffffb61fffec5fffa01fffa0ffffa01fff",
  "af3fffecdfffa29fffef7g10/23fffb09fffe01fffa2fffffcdfffaaffffa89fffff1g121/baafafffffff",
  "1282ffffffff1f8f0f1f92ff1fa00f988fbfb8f88fffffff588f2fffffff7ff6eff2800f10c0ff54fe4f99",
  "f99ffbeaef10a20f119f1fbaafaffffffffa8a8ffeeeef9f888f9a88ffff8f8f9a8fbffbc88fbaaaaf9a8f",
  "ag10/aaffb999f9ac89f9bca9ffffffffabaefffffff9a8f8ff2af2fffffff9282ffd4cc4fbf9f1f9080ff",
  "ffffff92afffdbf99g23/6ff4c44f90c81fb88a8f9ff99ffefaef90a08f908f0g121/36ff2g13/54f4cf1f",
  "90ff56d4ffffd2cf149fff98b88f18928f189f2fffffff7ff2fff0902ff4f03f11933f98fc8ffabaff10b0",
  "8f909g15/12920f54d64f9f8f0f1282ff1f821ff08ffff88aaf18828f99ffbfffffff7ff22ff8824f10c21",
  "fffffffb8fbcffafaef52e30f138f0g121/36af6g14/ddddf3faa2f1088ff1fc80f168f3fb8888fff9a8f5",
  "ccf6g14/0888f1fcf1f32aaffd8f88fffaaef54fe4fb2af2f36af2g13/7fc46f9f800f1081ff1f840f508f",
  "3fb8888f1c828f188fag14/aa2aff2cf1ff0828fffffffffaaff10a00f108f0g13/1f86ff76f6ffff9fff9",
  "88eff1f82ffffffff988aff18f2ff5fcfffffffff7ff2fff086ff12c2ff1086ffd8fafffaaaff10a2ff108",
  "fff3aaf2fffffff33b7ff77f77fbfafaf33b7ff7fe6ff3faf3fbabeaf3ea6af3aaf2fffffff7ff62ff2f7a",
  "f32ef3f32a62fbafeaffeeeefb2a62f72bf2fbbg10/9adfffdccccfdfc8cf98c8ff9fc8cf98cffffaeaef9",
  "9dbdf98cfeg10/afff8d8cfffffff98ceff98f8cffafeefd8e8efd8efcg121/36ef2fffffffffc20f54c54",
  "f1fc04fffc2ff9fcf0f1cdf3f9cc89ffcca8f9ccf2g10/aaffcc00f3ee23f14c2ff9cf88ffeefeff4e00f1",
  "fcf0g121/3aaf6g13/5ccf6f1f8f0f1f8fff1f8f0f5ccf7f99df9f188f8f188fafffffff7ffffffccf4f59",
  "cf9f188f8f99fffffaefefffffff1a8f6ff3bf3ffffffff282fffccccfffc18ff8f8ffff801ff38f3ffcdc",
  "cffffffff9g14/affffffff0d01ff082fffff88ffffffff2e00ff08f0"]

/-- Packed bitset 67 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask67 : Nat := sunMask% [
  "f32af7fffffff32826f74c46ffff06f308fffff906f74cf7fb888ef3993ff7ccg16/888fff1c17f30826fb",
  "8f8efffffff3fb17f74cf6fbaefafffffff9acb8fddcfcf9fc98f98c9ffffffff99cfbfdccdcff8cb8f98c",
  "fag10/baff8c98ffffffff8cb8f98fb8ffaebeff8e98f98cf8fbaafaffffffff2aa0f54ec4f1fb91f10a8f",
  "f1fb80f10af3ff8a88f7eeeef1fff2fffffff7ffb3ff0af0f10ef3f10aa0ffffffffaaaffffffff10ff0f3",
  "fbf3fffffff1f933fffd55f1f911f9f99ff1f911fdfdfffdfdddf1f93bf1f9f3fffffff7ff7ffffffff1fd",
  "11f1f931f9ff99fffbbff1fb11f1f9f1fbbbfbfffffff33b3ff75d5ff3f91ffb9f9ff3f911ff19f3fb999f",
  "f39939f3f9f3fffffff7ff3fff191ff31d1ff31f31fb9f99ffbbbff33b33f319f1fbaaf2fffffffdecf5fd",
  "fcf4f9f8f0f998fffffffff988fffdccfdf988f8f98ff2g11/2ff9ff1f98dfffddcf4f98ff8ffaafef98af",
  "0f989f0f3faf2g15/eeef3fa22f3fa2ff3fa22f3faf3fbfaaaf3fa3af7fef7fffffff7ff23fffaaaf3fe33",
  "f3fb22fbffaafffaaff3fa22f3faf2fbaafbfffffff9a8f9fdcdfdf9f8f9f988fffff9f9f988fff988fff9",
  "98f9f988fbg11/bff99f9f98cfff999f9f98ff9ffaffff98af9fbbbfbf32af2g13/54c46f1f800f1080fff",
  "fffff108f3f98ff8f18828g13/7ff66ff0800f10c01f32a22f98f88ffbbbff11a02f108f0f32ff2fffffff",
  "128f0f54cf4f1f8f1ff08fff1fff0ff08f3f988f8f188f8f188fffffffff7fff3ff08f0f10cf1f988fff98",
  "ff8ffaafef10af1f10ff1ff2ff2fffffff13931f54c45f3fa32f9888ff1ff00fffffffdfcccf18828f18ff",
  "2g14/081ff98ca9f10f20f99f8ffffffff55f55f108f1fffaf3fffffffffb21fffe45fffa01fffa0ffffa0",
  "1fffaf3fffecdfffa29fffef7g10/23fffb01fffe01fffa2fffffcdfffaaffffa89fffff1g121/baafafff",
  "ffff1282ffffffff1f8f0f1f92ff1f800f988fbf98f88fffffff188f2fffffff7ff66ff0800f10c0ff54f6",
  "4f99f99ffbaaef10a20f119f1fbaafaffffffffa8a8ffeeeef9f888f9a88ffff8f8f9a8fbffb888f9a8aaf",
  "9a8fag10/aaffb999f9ac89f9b8a9ffffffffabaefffffff9a8f8fb2af2fffffff9282ffd4c44f9f9f1f90",
  "80ffffffff908fff99f99g23/2ff4c44f90c01f988a8f9ff99ffafaef90a00f908f0g121/32ff2g13/54f4",
  "4f1f90ff54d4ffff920f109fff98988f18928f189f2fffffff7ff2fff0902ff0d03f11933f98f88ffabaff",
  "10b00f109g15/12920f54d64f1f8f0f1082ff1f821ff08ffff88aaf18828f99ffbfffffff7ff22ff0820f1",
  "0c21fffffff98fb8ffafaef10a30f118f0g121/32af2g13/dddddf3faa2f1088ff1f880f108f3f98888fff",
  "9a8f5ccf6g14/0880f1fcf1f32aaff98f88fffaaef54fe4f32af2f32af2g13/5fc46f1f800f1081ff1f800",
  "f108f3f98888f18828f188f2g14/2a22ff0cf1ff0820fffffffffaaff10a00f108f0g13/1f82ff54f6ffff",
  "9fff988aff1f82ffffffff988aff18f2ff5fcfffffffff7ff2fff082ff10c2ff1082ff98fafffaaaff10a2",
  "ff108fff32af2fffffff33b7ff77f77fbfafaf33b7ff7fe6ff3faf3fbabeaf3aa6af3aaf2fffffff7ff62f",
  "f2f72f32ef3f32a62fbafeaffeeeef32a62f32bf2fbbg10/9adbffdccccf9fc8cf98c8ff9fc8cf98cfffba",
  "eaef99dbdf98cfeg10/afff8d8cfffffff98caff98f8cffafaef98e8ef98cfcg121/36ef2fffffffffc20f",
  "54c54f1fc00fffc2ff1fcf0f14df3f9cc89ffcca8f1ccf2g10/aaff4c00f36e23f14c2ff9cf88ffeebeff4",
  "e00f1fcf0g121/3aaf2g13/5ccf6f1f8f0f1f8fff1f8f0f5ccf7f999f9f188f8f188f2fffffff7ffffffcc",
  "f4f19cf1f188f0f99fffffaafefffffff188f2ff3bf3ffffffff282fffccccfff810ff8f8ffff801ff18f3",
  "ffcdccffffffff9g14/affffffff0d01ff082fffff88ffffffff0a00ff08f0"]

/-- Packed bitset 68 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask68 : Nat := sunMask% [
  "ffag11/efffffefeg33/bfffffeg17/efeg11/6g17/7ffffffffbag53/bffffbag29/eg11/afffffag29/e",
  "fefffffffff7fffffffeg20/bg29/bafefffffffffabeg16/bg18/7g14/9f9g15/9fffffdf9fffffffff7f",
  "f7ffffffffbfffff3ff7g10/bfff3fbg30/7g58/d7fffff7g23/7ffffffffbg31/dg21/bg31/dg33/7g20/",
  "effffffff7ffeg26/7g29/7g17/7ffeg129/bbg16/cfefffffffffcdeg20/ddg23/cdeffdcdeffbafeffff",
  "fffffbbffffffeffffffff3bg10/77ffff77g11/5dg27/1f9fffffffff7ffffff5dfff9bffffbbg11/bbff",
  "f5fbg162/eg47/6fffff6fffff6g11/efffffeg161/effbfbeg20/7bbfffffffff7ff7fff6f7ffffffff7e",
  "fefffffffffbffffb3g10/babg27/dfdfffffdg16/effff9bg18/dfffbbdfffbffeg10/beg15/ag11/7fff",
  "fdg11/dfdeg45/cdefff3dfffbag13/eff9ff7g128/3g17/5cf6ffffffff5fdeffffdeg14/9cfffffcdfff",
  "ffffff7ff7fffffffffcffffbbf7fffffffffbg28/77fffffdfeg10/deffffbg15/b9ffffbdg10/7ff7fff",
  "ff7ff31d7g15/bfeff77g130/7g18/dg10/55g47/5ffffdfffff7g17/5g11/7g17/7ff6ffffffff7ddffff",
  "ffeg41/effffdffffbf6g17/6g27/eg11/effffffdg16/cffff7fdg12/7fff4f7ff7edfff76f7fffffffff",
  "effff77f7fffffffffabg16/7g11/7g29/abg22/2fffff3g17/abg27/dcg10/dcdefffffeg14/ddffffddd",
  "g30/efffffffffefeffdefeg147/5g12/dfff9fdg16/dffff9ddg27/bg149/3fbg15/5eg10/dfdfff9f9g1",
  "5/d8ffff5b9fffffffff7g11/5ddfff3eg29/bbg10/efffffeg67/7fff2g17/2f7fffffff"]

/-- Packed bitset 69 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask69 : Nat := sunMask% [
  "g94/7g17/7ffffffffbg241/bg33/bfbg36/7ffffffffbg19/bfff3fbg30/7g65/7g64/dg117/7g77/7g15",
  "0/dg11/ddg51/ddg65/ddg51/9g19/bg216/7fffff7g190/bg36/7fff7f7g26/b7g12/bg27/dfdg71/bg27",
  "3/7g11/7g41/7g17/bg41/7g25/bg33/7g11/3g23/7g251/7g20/7fffffffffddg78/7g83/7fffff7ff7g1",
  "20/7fffff7g46/ddg10/ddg244/bg53/bg149/7fbg15/5g13/dfffbfbg33/7g11/5dffffbg148/"]

/-- Packed bitset 70 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask70 : Nat := sunMask% [
  "g14/efffffefeg33/bg23/eg13/6g17/7fffffffffag59/bg41/afffffbg132/bg33/bfbg23/dfffffffff",
  "7g11/bfffffbff7g10/bfff3fbg30/7g65/7g23/7g62/bg31/dg274/bbg16/cfefffffffffcfeg21/dg23/",
  "effffdfdeffbafefffffffffbbg27/77g17/7g30/dfffffffff7ffffff7ffff9fffffbbg11/bg409/effbf",
  "beg21/bg17/6f7fffffffffefefffffffffbffffb3g11/abg27/dg24/efffffbg24/dffffffeg10/beg15/",
  "bg11/7ffffdg11/dg55/dfffbbg16/bff7g147/eg13/efffffeg15/cffffffdg27/bbg40/7g25/bg15/bg1",
  "7/7g11/3fdg21/7g272/6fffffffffdfffffffeg46/dffffff6g17/7g39/eg23/cg23/ef7ff7fdffffef7f",
  "ffffffffeffff7ff7g158/dcfeg21/dg47/efeg170/bg25/dg27/bg151/bg15/5g19/bg16/8fffffbdffff",
  "fffff7g11/5fdfffbeg29/bbg10/efffffeg67/7fff7g17/3f7fffffff"]

/-- Packed bitset 71 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask71 : Nat := sunMask% [
  "ffbg109/7fffffffffbg101/bfffffbg132/bg18/7g14/9g25/dg41/bfff7g217/dg394/bg10/77g48/dff",
  "fffffff7ffffff7ffff9g18/bffffffbg430/bg17/7g23/bfffff3g131/bg11/7g72/dg171/7dg10/7g30/",
  "ddfffffffff7g17/bbg11/bg35/dg41/dg22/7g23/7g150/dg10/7g48/dffffdfffff7g17/7g29/7g11/7g",
  "55/dffffbg19/7g46/dg47/dg261/dg150/5g16/9fdg23/dg27/bg151/bg15/5g17/df9g22/bdfffffffff",
  "7g11/dfdfff3g30/bbg84/7g21/bf7fffffff"]

/-- Packed bitset 72 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask72 : Nat := sunMask% [
  "g112/7ffffffffbg59/bg200/7g14/bg23/dg14/7g32/3g581/bg89/dg23/9g236/7fffff7fffff7g218/7",
  "ff7fff7f7ffffffff7g17/b7g10/bg59/bg23/bfffffbg42/7g71/7g154/7g17/7g11/7g41/7g17/bg113/",
  "7g23/7g215/dg35/7g110/7g266/ddg256/bg23/9g29/bg149/3g17/5g17/bg23/dg11/7g11/dfffff3g11",
  "6/7g23/7fffffff"]

/-- Packed bitset 73 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask73 : Nat := sunMask% [
  "ff3bg10/7fffffdfdfffffffff9g23/9dg22/dddffffddfffff7fffffdg10/b5ffffdg22/dg10/9g30/9dg",
  "33/99fffffbfffffbfdff9fdg125/bg11/dg15/9fffff9f9g15/9fdg27/dfdfff3fbg11/bfff3fbfff5f9g",
  "41/dg17/dfffffdg17/dfffffdg34/bbg27/b9g22/99dffffdg22/9fdfffffffff99fffffbbffffdffffdf",
  "9g364/bg10/17dfff77g11/7g23/bfffff99g16/5dfff1fdfffbbffff99fffffbffff5fbfff1g427/dg17/",
  "dg160/bg10/97dfffd7g10/d5g52/dfddffbg17/91f5ff9fdg141/7df5ffffffff7ffdffffdg15/bffffff",
  "99g24/7ffbbf7fff9fdfffbbffff9b5ffbf9g15/37dffffdg10/3bffffbfbg15/bffffff9g22/3fdffffff",
  "fffbbfffffbffff7fffff3f9g124/7g17/dfdg57/5fdg14/ddfdffffffff55g12/bg15/7ff5ffffffff55f",
  "dff9ffdg14/bfdffff99g23/dffff3b7g16/b7ff5f9g15/9fdg15/99ffff9f9g16/9g24/dfff9fdfffbbbf",
  "ffd9fffffbbfff99bg130/bg10/9fdg15/99fdfffffdg22/dg27/bbg11/bffffd9fdg129/7g17/5f5g14/9",
  "fdg16/ddfffffdg16/dd7ffffffff3g18/5f5ff1fdg125/bg15/5g17/df9g15/d9dffff99g17/dfffdfdff",
  "f3bbffff9g16/3fbffff3bg10/7g17/bg55/7fff7bg16/3f7ffffbff"]

/-- Packed bitset 74 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask74 : Nat := sunMask% [
  "ffbg53/bg37/7g17/7g69/bg41/bfffffbg132/bg33/9g17/9fdg33/3g13/bfff3fbg47/dg23/dg58/bg28",
  "/b9g23/9g425/bg10/77ffff77g11/7g47/5ffff9fffffbbg11/bg438/dg178/bg11/7ffffd7g10/d5g58/",
  "bg17/bff7g149/dg16/dg15/bffffffddg40/bg28/77fffffdg18/bg15/bg29/3g23/7g150/dfdg57/5fdg",
  "26/7g32/5ffffffff7dfdg28/dg28/bb7g16/b7g46/dg16/dg185/bg28/99fdg56/bbg11/bg155/5g16/9f",
  "dg16/ddfffffdg27/bg18/7f7g130/bg15/5g17/df9g15/d9dffffb9g21/dfffff3bbg28/bbg28/bg55/7f",
  "ff7bg16/3f7fffffff"]

/-- Packed bitset 75 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask75 : Nat := sunMask% [
  "ffbg53/bg83/dg41/9dg33/d9fffffbg10/dfdg305/dg17/dg40/bg53/bfffffdg22/9g12/9g16/dg366/b",
  "g10/d7fffff7g35/bfffffdg17/5ffff9fffffbbffffddfffffbg10/dg427/dg178/bg10/d7dg69/dfffff",
  "bg23/dg163/dg22/9bg28/bg11/bbg27/77fffffdg18/bg15/bffffff9g22/3g11/bbfffffbg137/7g17/d",
  "fdg74/ddg156/dg23/9g16/bg24/dfff9g12/9fffffbbg136/bg10/dfdg47/dg27/bbg11/bg155/7g222/b",
  "g35/9g22/ddg21/dfffff3fbg28/bg85/7ffffbg26/"]

/-- Packed bitset 76 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask76 : Nat := sunMask% [
  "ffbg11/7g125/dg41/9dg40/bfffffbffffffdg125/bg87/bfbg23/9g65/dg17/dg100/dg22/dg12/9ffff",
  "fbg438/bg17/dfffffdg455/dg17/dg243/dfdfffbg210/9g29/bfffff9fffffbg35/dg41/dg22/7g23/7g",
  "150/dg77/dg11/7g12/bg33/dg24/9bg28/bg19/7ffffbg39/9f9g41/dfff9g12/dfffffbbg243/dg150/5",
  "f7g40/dg17/dg35/dg125/bg33/df9g23/9g21/dfdfff7fbffffdg18/bfffffbg84/7ffffbg18/7ffffbff"]

/-- Packed bitset 77 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask77 : Nat := sunMask% [
  "ffbg109/7g111/bfffffbg132/bg87/3g17/7fffffff9g125/bg83/dg29/9g364/bg11/7fffff7g41/9bg1",
  "6/5dfffffdffffbg11/bffffffbg431/dg17/dg172/7ffffdg67/dfffbg168/dg18/dg22/9dg28/bg11/bg",
  "12/dg22/dg41/dg22/7fdg21/7g150/dg59/dg28/57g12/bg15/7g67/dffffbg18/b7ffff9g39/bf9g45/b",
  "fdg16/bbfffbbbg130/bg88/bg12/bffffdbg149/5g18/dg23/dg53/dg125/bg15/5g17/df9g22/b9g21/d",
  "fdfff3g25/bfffffbg84/7g23/7fffffff"]

/-- Packed bitset 78 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask78 : Nat := sunMask% [
  "ffbff7ffffffff7f7g22/b77ff7ff7fffbg36/bg22/b7ffffff7fffffbg37/bbffbg14/9dfbg14/bg11/df",
  "bdf99ffbffbfbfffbfbffffdfdffbbfbffffffff7ff7g19/7fff7fbbbfbffbfbffffffffbfffbg14/3ff7f",
  "ffff7fbbbbbffffffffbbbg16/bf3g10/77g25/dg17/9f9g27/3fbb3g13/7ff7ffff9f7g13/77g29/7ffff",
  "fdg29/5g10/75ff5g23/5fffbfbg44/ddfffffffffddg17/bg11/dfffff9ffbffbg12/9g364/bffbffffff",
  "ff7g26/9ff1bf3ffdffdffffffff9bg16/3ffffffff3ffffffff9fffffbffffffbg13/7fffffff77f77g19",
  "/5ff75fffffffdfdfdg37/ddffdfdg11/57f7ffffff5g277/5fff5ffffffffdffdfffffffdddg17/df5f7f",
  "ffff5dff5fddg10/5g133/bf3g10/7g26/9bffffdfffdg28/77fbffbbfbdbb9g149/3g35/dff5fffffdffd",
  "ffffffff9dfbg26/1ff3ff9ffbffbg12/dg43/7ffffffffddg10/dg17/ddf5g14/dg10/7g167/5fffff5ff",
  "f7ffdffdfffffffdddg16/ddfff7fffff7g17/5g13/bg33/5fb7fffbbffff9fbffffffffd9bg17/bbfffff",
  "ffff9fbg11/bffdfbbffffbg39/9f9fffffffff999g28/9ffffbffffff9ffffddfffffbbfff9bbg165/dff",
  "fffddg16/dg18/dffdfffffffddg16/dg135/bg10/7g22/dfbffdfffffdfbdfffffffffdfbg15/dfdfffff",
  "fff7g24/dg125/bg33/5f9fff5dff7f99dfdfffffff9b9fbg25/19bfff99g18/bf7fffbf3g35/7g46/73g2",
  "2/7ffffbf7"]

/-- Packed bitset 79 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask79 : Nat := sunMask% [
  "ffbff7ffffffff7g24/bg11/bg59/b7ffffff7fffffbg59/bg31/bbffbffbfffffbg23/7g35/bg10/bfffb",
  "g25/bbffbffffffffbbg17/bfbg10/7g44/dfdg27/3fffbg13/7ff7ffff9g125/bfbg45/dfffffffffdg39",
  "/bg15/9g364/bg47/dg11/9g17/7ffffffff7ffffffffbfffffbffffffbg405/dg12/dg10/dfdg17/df7f7",
  "fffff7fff7fddg146/3g10/7g32/dg39/bfbfffbg149/3g44/dg11/9dg28/3ff7ff9fffffbg12/dg52/ddg",
  "10/dg35/dg10/7g167/dg12/dg29/dffff7fffff7g17/5g13/bg33/dg12/bg41/bg18/bfffffbg39/bf9ff",
  "fffffffb9dg33/bffffffbfffffdfffffbbfffbbbg189/dg18/dg28/dg135/bg33/dfbffffffffdg12/dfb",
  "g51/dg125/bg33/df9fffffffff9bdfffffffffdbdfbg25/3ffffffbg18/bf7fffbfbg82/73g22/7ffffbf",
  "7"]

/-- Packed bitset 80 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask80 : Nat := sunMask% [
  "ffbg11/7g24/bg11/bg130/ddg16/bg23/bfffffbffffffdffffbbg10/7g50/bg38/bbg17/bg87/bfbg15/",
  "7fffffff9g15/7g66/dg101/dg17/bg17/9fffffbg438/bg479/dg179/bg12/7g65/7ffffffffbfbg208/9",
  "ffbg26/bfffff9fffffbg77/dg46/7g192/dg60/bg35/bg10/bg11/9bg17/bg10/bg24/bg39/bfbfffffff",
  "ffbbg29/bffffbg12/dfffffbbfffdg210/dg28/dg146/7g24/bg21/dfbg15/dg35/dg125/bg35/bg23/9f",
  "bg27/bg23/bfffffbg108/7ffffbff"]

/-- Packed bitset 81 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask81 : Nat := sunMask% [
  "g14/7g24/bffff7ffffffbg73/bg56/ddfbg14/bg11/dg11/bfffffbffffffdfdfffffbffffffff7g28/bf",
  "bfbg13/bfffbg14/3g23/bbg19/bg10/7g76/bg23/9g15/7g66/dg11/dffdg23/dg50/dg10/ddg17/bg17/",
  "9fffffbg380/bg35/bfffbfbfffffdg35/bg427/7g12/dg11/ddg21/7fffffddffdffdg10/5g135/bg10/7",
  "g26/dfffffdfffdg28/7ffbfffbfbdbfdg149/bg38/5fffffdffdg11/bg26/9fffff9fffffbg305/dffdff",
  "ffffffdg118/ddg29/dg64/bg11/999g28/bg11/bfffffdfffffbffff9bg172/ddg16/dg18/dg10/dg17/d",
  "g135/bg10/7g24/bg21/dfbg15/dfdg33/dg161/bg10/bg11/bffbg27/bffffbg18/bfffffffbg114/"]

/-- Packed bitset 82 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask82 : Nat := sunMask% [
  "g14/7g29/7g43/bg74/bbg49/bffbbfffffbfffffbfbg21/7g46/bg18/7ff7fffff7g35/7g10/7g102/7g1",
  "3/77g29/7g35/5g38/7g61/dg420/bg41/3ff7ffdg11/bg17/7ffffffff7ffffffff9fffffbg64/dg47/dg",
  "312/dg10/dg23/7g12/dg10/dg135/7g10/7g65/77g161/7g38/5fffffdg41/bfffff9fffffbg124/7g180",
  "/dg11/dg226/b9g47/dfffffbg178/ddg16/dg18/dg28/dg413/7fff7fbbg11/bg28/bffffffbg20/7g119",
  "/7"]

/-- Packed bitset 83 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask83 : Nat := sunMask% [
  "fffbf7g16/77g16/bffffff7g40/bg23/7ffffff7fffffbg37/bfffbg13/bfffbg28/bg11/bfffffbg21/7",
  "ffffffff7g21/bfbg13/bfffbg23/3fbffbg10/bg17/bf3g10/7fffff77g13/9ffbffdg17/dfdg31/7ffff",
  "fffffbbff7fffffff9f7g14/7fffff5g23/7fffffdg12/dg16/5g36/dfdfbfbf3g13/dg23/9fbg15/dg23/",
  "dfdfffffff7g21/9f7g143/dg17/9fffbg41/dg23/bfffffbg135/77g29/7bfffddffdg26/7ffff5fff5g2",
  "1/bg13/7g13/77f77g95/7fffff7g10/7ffffff7g10/7g10/bf3fffffdg28/7fffff3bffffbg24/7g151/5",
  "fffffffffdffffffffdg10/dddg16/7ff7f5ddfff7g18/7ffffffff7g125/3g10/7ffffff5g29/dg28/77f",
  "ffdf9ffffbg22/9g127/3g14/5ffdg20/5fffffdg11/ddfbg23/bff7ff7g21/dg36/7g48/7g25/7fffffff",
  "ff5g143/dfffffff5fffff9g15/dg31/1fdf9f3g13/bfff5g15/7g13/7fff7fffffff5ff7ffdfffdff5fff",
  "ffdffdg28/7ffffdfdff7g26/7g49/bdg34/bfdbg17/bg10/bg141/ddffdg17/dfddg16/dg18/dg28/dfff",
  "ffffffdg125/7g14/5f75g13/9fffdf5dfffffdffdfffffff9fdg24/3ff3g25/df5g121/bfbf7g13/5g17/",
  "9fffff5fff7g13/dfdfbg17/7fdfdfdf3g25/bf7fffbfbg35/dg11/dg34/71g22/7ffffff5"]

/-- Packed bitset 84 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask84 : Nat := sunMask% [
  "g88/bg23/7g12/bg55/bfffbg28/bg17/bg149/7g14/9ffbg65/bff7g695/dg53/77f77g101/7g17/7g58/",
  "7fffff3bffffbg176/7g48/7ff7f7fffff7g18/7g134/3g17/7g58/77fffffbg155/3g14/7g71/7ff7g58/",
  "7g48/7g187/7fffffdg47/5fffff7g17/7g41/7ff7g134/bg35/bg20/bg152/ddg59/dg28/dg135/7g17/7",
  "g37/bg29/bg167/5g17/9g27/bg17/7fdfffff3g116/77g22/7fffffff"]

/-- Packed bitset 85 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask85 : Nat := sunMask% [
  "fffff7g82/bg23/7ffffff7fffffbg59/bg28/bg11/bfffffbg68/bfffbg23/7fbffbg10/bg17/bg33/9ff",
  "bg20/dfdg41/bbff7fffffff9g125/bfbg111/9g376/7g35/dg29/7g30/bg210/7fffff3bffffbg195/dg1",
  "0/dfdg16/7ff7f7fffff7g18/7g134/3g83/bffffbg150/3g44/dg11/ddg28/7ff7g21/dg85/7g25/7ffff",
  "fffff7g157/dg47/7fffff7g17/5g60/dg41/7g76/bdg34/bffbg17/bg194/dg18/dg28/dg180/dg12/dg1",
  "79/bg33/dg23/dfdfbg17/7fffffff3g25/bf7fffbfbg82/73g22/7ffffff7"]

/-- Packed bitset 86 in the quad geo6r09pos y certificate. -/
noncomputable def certificateQuadGeo6R09PosYMask86 : Nat := sunMask% [
  "g40/bffffff7g40/bg23/7ffffff7g43/bg50/bg11/bfffffbg21/7g46/bg27/7fbffbg30/7g10/7g78/7g",
  "38/7g29/7fffffdg29/5g82/dg449/7g30/7ffffddg29/7ffff7fff7g35/7g113/7g88/bfffffbg195/dg2",
  "9/7ff7f7fffff7g18/7g134/7g10/7g65/77g161/7g38/5fffffdg41/7g110/7g193/dg47/7fffff7g17/5",
  "g47/dg12/dg118/bdg34/bg197/ddg35/dg28/dg413/7fff7g43/3g27/7g88/77g22/7ffffff7"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R09PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R09PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R09PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R09PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R09PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R09PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R09PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R09PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R09PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R09PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R09PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R09PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R09PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R09PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R09PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R09PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R09PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R09PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R09PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R09PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R09PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R09PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R09PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R09PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R09PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R09PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R09PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R09PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R09PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R09PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R09PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R09PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R09PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R09PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R09PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R09PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R09PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R09PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R09PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R09PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R09PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R09PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R09PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R09PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R09PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R09PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R09PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R09PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R09PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R09PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R09PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R09PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R09PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R09PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R09PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R09PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R09PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R09PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R09PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R09PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R09PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R09PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R09PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R09PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R09PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R09PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R09PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R09PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R09PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R09PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R09PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R09PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R09PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R09PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R09PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R09PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R09PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R09PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R09PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R09PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R09PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R09PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R09PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R09PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R09PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R09PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R09PosYMask86
private noncomputable def m84 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [38260, 16, 90916, 219394, 9076, 29829, 27502, 63134, 49464, 65, 54811, 22465, 127049, 75550,
    127002, 85308, 33544, 129871, 54560, 257567, 48241, 50217, 91427, 214854, 103773, 151904,
    33573, 708, 50224, 22533, 31095, 22612, 104139, 38376, 279725, 164341, 272455, 236152, 170171,
    214967, 91643, 297369, 55239, 37880, 129889, 63641, 9950, 90954, 91458, 152871, 170080, 91579,
    231705, 112045, 40429, 114133, 191590, 342894, 231377, 98615, 89355, 241051, 181380, 137277,
    86900, 129416, 257064, 23738, 35385, 151962, 970, 28132, 55791, 219704, 55840, 64508, 112018,
    266921, 10782, 35323, 28034, 1645, 28053, 104964, 171022, 230893, 41317, 56168, 25075, 55934,
    100864, 54577, 50929, 89398, 52980, 23139, 226147, 55625, 231685, 164746, 170374, 1530, 1419,
    10031, 100912, 134934, 23614, 252589, 144875, 30366, 28881, 143176, 12290, 54082, 25172,
    103465, 15164, 257578, 287311, 56287, 211799, 252808, 128031, 226333, 243412, 288941, 127645,
    173752, 137464, 25210, 236739, 65807, 120842, 236590, 297319, 257584, 232795, 49683, 81287,
    170751, 114322, 86411, 43223, 175707, 11962, 112053, 55861, 89994, 219762, 82592, 337688,
    195322, 120772, 144314, 282995, 209259, 170448, 229994, 90052, 222045, 3445, 3488, 224412,
    2647, 42203, 161579, 80923, 136696, 101178, 224349, 127779, 24045, 56578, 35778, 35953,
    112386, 252734, 42354, 127522, 12469, 24064, 258651, 197470, 283111, 121744, 119768, 118119,
    156581, 105584, 14883, 177450, 41962, 310528, 89897, 207360, 130426, 256271, 261849, 286884,
    81254, 38949, 65858, 266712, 186137, 266076, 133996, 2083, 252332, 57057, 38815, 105040,
    121530, 250809, 176425, 130042, 285137, 132303, 243190, 103593, 3612, 138112, 155105, 39479,
    250477, 105377, 43478, 138571, 177519, 156211, 24619, 53163, 119209, 201385, 3867, 241347,
    224976, 37470, 128511, 165719, 118334, 219849, 138261, 128528, 201725, 144400, 13696, 106497,
    48845, 87625, 78605, 342082, 198064, 87661, 263444, 82458, 256382, 287350, 13931, 41983,
    240268, 251837, 284559, 171702, 100073, 211418, 200992, 32588, 253379, 58568, 4237, 138329,
    4247, 68427, 82689, 67450, 94096, 118432, 313035, 82477, 127956, 77923, 188847, 185671,
    252898, 43804, 128301, 231769, 250505, 51496, 147588, 115220, 153800, 232731, 110085, 189160,
    226433, 14617, 203800, 191927, 258793, 42514, 201691, 32429, 202674, 119189, 48762, 67866,
    203431, 33763, 128439, 52034, 66942, 93975, 43556, 105503, 220215, 68701, 66171, 122433,
    114713, 153207, 256363, 122506, 270343, 13873, 89058, 287203, 78719, 138787, 77759, 59071,
    306239, 290187, 262278, 39693, 283048, 113037, 118150, 77906, 58674, 25046, 32159, 220385,
    254255, 287786, 146114, 71237, 358011, 186951, 270516, 123540, 131261, 228102, 44999, 157468,
    228203, 353902, 287839, 280323, 287868, 17593, 287881, 317071, 233742, 29546, 45461, 71693,
    276897, 273611, 184041, 287925, 174427, 167907, 211251, 53669, 322405, 355550, 287972, 7230,
    261105, 287984, 145759, 240927, 288010, 298363, 299946, 124136, 288016, 270734, 288069,
    140662, 272727, 320978, 124252, 322476, 254487, 264277, 288201, 270054, 190811, 182474,
    213947, 322502, 95885, 214189, 193969, 7732, 245304, 204790, 270804, 220973, 315071, 234172,
    158417, 202977, 286218, 161528, 359371, 223127, 54301, 290007, 168761, 232473, 135753, 179798,
    26807, 135780, 239495, 360788, 322566, 172302, 8622, 322587, 130785, 331804, 174835, 288291,
    302316, 86229, 179865, 174889, 150908, 252407, 258346, 288396, 288403, 258381, 336357, 187734,
    141615]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [288432, 288448, 287157, 8827, 229252, 61755, 284141, 317917, 303708, 322643, 143798, 61871,
    304998, 297468, 180126, 246070, 20286, 37817, 262895, 288499, 288526, 40019, 117295, 231122,
    214219, 262906, 201142, 310370, 274353, 234526, 288582, 250908, 304807, 108425, 288629,
    108476, 363218, 142414, 151678, 316059, 196929, 299246, 288902, 319867, 327281, 27265, 37130,
    322783, 322790, 348978, 34141, 29685, 322825, 333310, 113602, 319892, 47911, 181203, 321400,
    200055, 321408, 142845, 240113, 188478, 21886, 62787, 318205, 316162, 126869, 75309, 133956,
    359707, 321779, 339783, 62960, 322924]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 75439, 75396, 27467, 29881, 89, 40836, 29840, 82074, 75516, 119871, 231396, 127075,
    242802, 119813, 9286, 209093, 75452, 30992, 22788, 130263, 164302, 27727, 9139, 33628, 119825,
    38284, 55022, 256882, 37299, 31077, 252536, 85829, 55089, 203306, 99673, 342, 31145, 155056,
    80281, 258488, 541, 175637, 55579, 31024, 31111, 85365, 89241, 155528, 10486, 252611, 9513,
    160493, 1597, 83467, 51666, 51691, 89540, 104503, 66549, 1149, 40462, 129564, 56034, 23922,
    101010, 65326, 3373, 303242, 144932, 266339, 207116, 220033, 65392, 92201, 155766, 56998,
    58534, 10552, 38483, 55734, 24293, 236688, 111563, 76260, 127699, 219662, 170522, 172859,
    164223, 163107, 144272, 65786, 103534, 90077, 28937, 11676, 130435, 39275, 231737, 252822,
    114532, 190291, 222583, 113883, 191964, 159516, 306218, 115280, 114634, 3926, 122396, 48595,
    68659, 287275, 53445, 176632, 4034, 128518, 122554, 93396, 156540, 118948, 173309, 297565,
    59108, 136659, 115604, 293230, 163670, 228080, 256622, 6366, 71427, 249868, 284911, 305396,
    193556, 281885, 317665, 308758, 45479, 289718, 302894, 263055, 132961, 81863, 353513, 19050,
    199093, 19377, 46725, 46778, 141738, 281028, 317893]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [412, 158868, 54784, 119927, 9923, 134827, 173101, 30971, 127150, 314, 27600, 355, 163229,
    82333, 104374, 10043, 184886, 169, 30989, 86009, 171000, 10174, 104550, 109728, 155550, 4546,
    138211, 48722, 177547, 260931, 51563, 210113, 23800, 52134, 173669, 67520, 323747, 286978,
    8753]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [412, 54784, 34746, 22369, 127150, 22923, 120097, 163229, 134827, 30989, 314, 355, 76318, 82333,
    104374, 10043, 87034, 28734, 10174, 109728, 185138, 38159, 258418, 90016, 155550, 249340,
    170707, 155909, 138211, 260931, 51563, 210005, 23800, 52134, 122814, 155987, 77824, 26334,
    17551, 322948]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54822, 153149, 34224, 235487, 30971, 127150, 22923, 134827, 52751, 314, 27600, 355, 76318,
    82333, 37260, 104550, 88940, 82368, 87034, 90016, 77384, 155909, 253187, 238124, 177547,
    51563, 52134, 155987, 77824, 173669, 12946, 282124, 286978]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [54822, 153149, 9213, 158868, 188653, 30971, 314, 27600, 355, 82333, 184886, 33527, 80310,
    55717, 240887, 171000, 10174, 104374, 55807, 82368, 28198, 258418, 155550, 77384, 188976,
    4546, 138211, 48722, 253187, 223705, 177547, 260898, 260931, 265326, 52134, 173669, 67520,
    12946, 206969, 344145, 282124, 286978, 218162, 205254]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [40775, 75439, 80207, 90900, 50679, 22369, 131331, 91407, 214820, 75516, 82074, 143018, 100672,
    37299, 231396, 258488, 9372, 119871, 80281, 119813, 9286, 127150, 9513, 111939, 9499, 83088,
    201535, 229978, 38284, 38306, 34746, 209093, 33628, 22923, 85365, 164302, 412, 130263, 22796,
    242858, 164278, 312648, 134827, 100722, 111544, 541, 76022, 258502, 342, 170125, 99673,
    146779, 197270, 196713, 27799, 120058, 31111, 89241, 242845, 175637, 240224, 55579, 133629,
    252611, 38159, 76529, 29891, 76318, 111563, 64513, 219662, 30081, 120391, 23551, 164543,
    27620, 129455, 40462, 103942, 83467, 275106, 41137, 251585, 303242, 90016, 66549, 323055,
    155909, 28734, 101087, 1149, 35575, 247046, 91925, 41353, 101010, 258418, 31701, 163107,
    87034, 266339, 207116, 270282, 2532, 103534, 11676, 121011, 165010, 231737, 92201, 137727,
    252822, 56998, 41728, 101595, 197455, 203332, 92829, 53149, 101217, 92262, 114398, 28585,
    114634, 51563, 4034, 121823, 257657, 67098, 42899, 156540, 15012, 155987, 115604, 260706,
    55717, 38586, 98524, 34860, 27868, 35615, 1243, 164223, 144932, 41631, 220033, 101545, 163320,
    207238, 78129, 57786, 120993, 130435, 39275, 155081, 170707, 243513, 65545, 263249, 30259,
    81340, 104747, 121595, 309696, 196234, 114532, 87497, 113883, 130088, 306218, 115280, 138675,
    153354, 3926, 122396, 261307, 48595, 68659, 29188, 12699, 249403, 129542, 249435, 147699,
    241007, 122554, 200958, 156654, 114830, 13905, 67321, 156664, 211103, 156509, 249151, 278738,
    14012, 115581, 211454, 24935, 77824, 77098, 289216, 4784, 30309, 147755, 228080, 348583, 6366,
    294253, 289174, 305396, 285968, 36756, 302877, 7426, 18275, 289792, 132961, 350781, 19131,
    325732, 334123, 322948, 152635, 150820, 260133, 196908, 302322, 361489, 229181, 317893,
    281131, 317934, 176134, 151597, 339079, 292923, 255674, 133428, 142788, 316148, 75107, 113675,
    75234]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 54784, 35, 40838, 89, 55022, 203306, 29840, 75473, 235487, 314, 75402, 55334, 131055,
    185138, 30989, 219453, 119825, 102529, 10047, 155530, 10498, 31145, 10174, 155276, 75896,
    10486, 65786, 249340, 119155, 23800, 147403, 26334, 45437, 308758, 263055, 18291, 46778]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 63118, 109571, 29840, 243119, 75473, 249193, 9441, 131650, 203306, 52751, 33555, 27575,
    162340, 131055, 185138, 940, 305903, 10498, 63344, 219538, 14095, 219453, 91441, 63339,
    242823, 113784, 155276, 75896, 30167, 272904, 249340, 153772, 230033, 119155, 36295, 190291,
    248986, 253197, 289215, 105613, 118369, 67235, 90320, 243399, 317297, 68822, 105793, 68858,
    71427, 26334, 132874, 263055, 18291, 81865, 46524, 46778, 174784, 289024]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 63118, 109571, 55022, 29840, 75473, 9441, 131650, 75402, 52751, 235487, 76108, 940,
    219453, 34224, 37260, 146725, 49542, 160493, 77384, 166651, 89540, 50956, 78156, 230033,
    80698, 253197, 238124, 289215, 105613, 26334, 263055, 18291, 46524, 19431, 174784, 141391]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 40836, 89, 55022, 29840, 203306, 52751, 235487, 75402, 119825, 34224, 131055, 51691,
    940, 160493, 50956, 155530, 31077, 37260, 31145, 88703, 104503, 65786, 77384, 190291, 222583,
    238124, 289215, 128518, 3069, 166651, 71427, 193556, 281885, 308758, 81863, 46778, 174784,
    141391]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [75402, 29840, 50679, 52751, 75473, 54822, 131331, 9372, 37299, 27523, 22428, 209093, 75761,
    111939, 9499, 229978, 164278, 153149, 31024, 119871, 9286, 37260, 9441, 342, 55022, 34219,
    33628, 100702, 40903, 232518, 29891, 22796, 111544, 100938, 34224, 49542, 235487, 146725,
    175637, 207015, 130020, 88731, 240224, 752, 85829, 22692, 104503, 155056, 134092, 30329, 940,
    127593, 38157, 164543, 33738, 38709, 55579, 83467, 76529, 34284, 131674, 27868, 50956, 103942,
    66549, 160493, 101087, 1597, 89540, 63988, 231447, 316219, 53135, 103443, 55918, 34860,
    112068, 91925, 3373, 87038, 65900, 323055, 130348, 83839, 11389, 123253, 63763, 76443, 88940,
    172859, 258418, 266339, 290404, 257375, 165010, 80698, 104683, 263321, 129612, 65545, 197455,
    176500, 121595, 87497, 122290, 58328, 105392, 222583, 326532, 51563, 58534, 68091, 78392,
    42660, 289215, 249403, 42795, 221870, 273015, 92428, 123105, 192379, 39645, 166651, 39658,
    59108, 101852, 260710, 98524, 83731, 170288, 35615, 230677, 103513, 55880, 82368, 160629,
    153314, 41631, 103534, 11676, 77384, 30413, 39275, 155081, 65949, 252822, 170707, 230032,
    82636, 28587, 32263, 307478, 12039, 84214, 36311, 138534, 185739, 37726, 113883, 34591,
    238124, 112720, 115281, 3926, 41870, 68107, 226633, 176632, 177048, 316367, 156654, 114826,
    317301, 67269, 173971, 173984, 156540, 261940, 248807, 24935, 155987, 77824, 173669, 43750,
    136659, 12941, 4808, 12946, 284668, 297211, 206969, 59864, 317665, 217389, 299903, 341581,
    323680, 332121, 356193, 157974, 341325, 232298, 285968, 36780, 305116, 290284, 289766, 124423,
    353513, 141203, 84947, 316956, 334309, 239516, 240697, 141391, 261142, 260133, 73336, 96924,
    152659, 73411, 19771, 264662, 97077, 141738, 285003, 236733, 246000, 255200, 317934, 299027,
    202411, 108191, 40035, 297149, 255371, 194630, 196697, 360898, 246347, 314361, 108360, 199524,
    341786, 324153, 219134, 345432, 255674, 318562, 342190, 196111, 74851, 276122, 191553, 265912,
    246745, 229847, 265207, 151780, 246806, 323222, 188541, 357671, 297270, 173057]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 75439, 90900, 80207, 127075, 40836, 224833, 54853, 82074, 258488, 90932, 75516, 242802,
    130263, 9513, 164302, 9266, 30013, 134827, 85365, 55089, 109617, 312648, 131650, 155528,
    100625, 27600, 38284, 258502, 203306, 133629, 38426, 30971, 27620, 76318, 541, 1149, 127462,
    88703, 127699, 219662, 99673, 146779, 163107, 303242, 120993, 81297, 223705, 115604, 158918,
    86273, 10422, 48398, 49657, 55687, 91842, 76260, 41165, 28198, 164223, 144932, 207116, 207238,
    85928, 56998, 155909, 87438, 165462, 203332, 147763, 92262, 275351, 114398, 14634, 93777,
    253187, 153354, 24109, 67098, 68438, 128673, 228080, 6366, 294253, 281885, 308758, 289718,
    302877, 282124, 152635, 361489, 255413]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [90900, 75439, 80207, 63118, 22369, 37555, 143018, 40894, 9266, 164302, 9513, 231396, 34746,
    38284, 85365, 75516, 91441, 75808, 27799, 9565, 146779, 131650, 134827, 109617, 76022, 302001,
    258502, 76108, 170050, 242835, 100832, 76793, 275106, 223570, 22923, 27620, 76318, 541,
    133629, 222025, 1149, 86836, 48383, 35575, 41353, 99673, 258534, 163107, 303242, 120993,
    56998, 155909, 196234, 67098, 38306, 113784, 164695, 64513, 196728, 164223, 308640, 144932,
    220033, 163320, 121335, 81297, 41742, 203332, 92262, 104747, 66830, 253197, 306218, 138675,
    153354, 24109, 78540, 105613, 147699, 24826, 211103, 156509, 289216, 4784, 147755, 228080,
    348583, 128815, 45063, 6366, 294253, 320020, 319025, 311214, 342868, 302877, 289792, 307267,
    282124, 19123, 174784, 152635, 196908, 141445, 361489, 290074, 97062, 287034, 229181, 142074,
    234594, 126804, 299370, 205609, 118851]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22273, 90900, 54795, 230808, 80207, 27473, 37555, 127018, 50207, 82, 248676, 90932, 40894,
    54853, 100625, 30013, 91441, 127256, 30982, 85365, 131650, 76793, 114171, 219662, 98437,
    113784, 323359, 111980, 28198, 30971, 75808, 258502, 27620, 27741, 86836, 155528, 223570,
    13017, 120993, 81297, 203332, 223705, 144720, 78540, 85704, 38288, 86273, 75882, 234845,
    23845, 76260, 56093, 82190, 308640, 121011, 258880, 175714, 112665, 14634, 153354, 127887,
    129652, 66991, 211103, 293284, 66411, 128815, 320020, 45608, 289792, 282124, 152639, 8758,
    290074, 97062, 286537]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [22273, 90900, 27467, 230808, 50207, 63119, 37555, 40894, 248676, 82074, 9139, 75516, 30013,
    9266, 109520, 35496, 164302, 100625, 30982, 9206, 127256, 30018, 146779, 224833, 203306, 1148,
    130263, 98437, 76793, 63826, 82190, 41165, 38426, 28198, 144932, 165462, 30971, 1678, 48398,
    114171, 127462, 188653, 155528, 164223, 223705, 24109, 138762, 132553, 75808, 158918, 86273,
    75882, 10552, 234845, 222025, 23845, 76416, 55687, 86844, 111139, 76260, 120365, 303242,
    171236, 151997, 38696, 12015, 112219, 175714, 14634, 240416, 260898, 83955, 238139, 42778,
    165823, 230723, 15112, 66403, 297561, 45063, 212615, 167941, 195747, 359630, 259602, 193729,
    60206, 282124, 286978, 303072, 172316, 283982, 97062, 287034, 169724, 75059, 281617, 48036,
    62979]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [75439, 261381, 27467, 75402, 29840, 52751, 29881, 40836, 54822, 82074, 9139, 75516, 100625,
    127075, 22428, 235487, 34223, 143018, 30971, 222120, 153149, 75760, 31024, 33628, 30013,
    38284, 40901, 119927, 130263, 85365, 9499, 98437, 89241, 30018, 100702, 37260, 175633, 203306,
    63701, 31077, 34224, 113750, 164302, 164402, 267253, 27600, 1148, 146779, 158918, 22692,
    55022, 188653, 164543, 285132, 85829, 55089, 55918, 55579, 51656, 104503, 82368, 236598,
    30329, 99673, 155528, 33738, 86273, 160493, 127462, 752, 24020, 88731, 51691, 38483, 1597,
    55734, 24293, 98590, 40462, 35615, 114171, 88940, 134092, 120365, 172859, 66549, 65392,
    171236, 56998, 2114, 230733, 203448, 260710, 234845, 89540, 49657, 55807, 55687, 63988, 91842,
    91925, 55880, 91791, 23922, 127699, 28198, 3373, 164223, 144932, 90016, 78111, 65362, 197951,
    78156, 130435, 121011, 165010, 155766, 78186, 130322, 166229, 30452, 317100, 147763, 57926,
    165545, 267396, 273003, 4546, 14634, 122290, 222583, 253187, 223705, 58534, 24644, 4034,
    24785, 317301, 171637, 81526, 123253, 173971, 1678, 98526, 48398, 27868, 22898, 170288, 83337,
    104550, 104572, 76260, 258418, 155550, 65786, 78129, 38961, 134670, 173210, 77384, 134228,
    39275, 200907, 162747, 65949, 53135, 129612, 165462, 82636, 24503, 65545, 104893, 11389,
    43279, 12015, 51890, 114398, 104902, 57190, 36311, 34591, 122989, 32403, 238124, 83928,
    105479, 306218, 177547, 115281, 260898, 263387, 235824, 3926, 319955, 279784, 78392, 68107,
    226633, 287275, 176632, 290674, 198311, 24109, 42761, 122515, 303637, 173916, 111353, 175678,
    173923, 165823, 171597, 323400, 132553, 42949, 297561, 4258, 173669, 59108, 115604, 128673,
    12946, 43079, 256622, 208374, 360939, 45063, 284341, 206969, 45411, 306588, 305396, 336673,
    286959, 36780, 289718, 132961, 344145, 60206, 19050, 282124, 286978, 73106, 163055, 19431,
    239516, 168935, 282876, 332212, 287034, 153673, 88105, 141738, 284041, 218487, 255200, 299026,
    231084, 126595, 255674, 133428, 199947, 21740, 47838, 189915, 196159, 181085, 169724, 319913,
    75059, 319946]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 89, 230800, 82038, 119871, 119825, 242802, 30992, 31145, 9286, 252536, 22788, 940,
    37299, 80281, 258488, 63220, 9513, 541, 158868, 355, 104374, 56704, 75452, 129564, 241185,
    207116, 3419, 30381, 90077, 92201, 248989, 90227, 260931, 258853, 265326, 52134, 78761, 67520,
    228080, 6293, 289123, 323298, 193556, 81863, 275540, 8464]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 35, 89, 9286, 22788, 119871, 242802, 209093, 37299, 258488, 31145, 80281, 9513, 541, 252611,
    257375, 92201, 75452, 171000, 129564, 50956, 241185, 56034, 65303, 163107, 87034, 207116,
    103534, 188976, 155909, 203783, 113883, 52134, 93396, 78761, 156540, 118948, 24935, 155987,
    77824, 228080, 289123, 71427, 193556, 317665, 308758, 263055, 298788, 152635, 205254]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [82038, 230808, 50207, 37565, 63119, 37299, 109520, 40878, 30982, 119871, 169971, 35496, 91502,
    29891, 146383, 22788, 940, 27523, 100766, 63826, 287110, 75816, 103942, 120341, 41165, 206324,
    56704, 257375, 175714, 66846, 248989, 105392, 75882, 129564, 50956, 241185, 86844, 56095,
    137308, 127593, 87034, 252822, 267384, 84214, 203783, 247569, 90227, 326532, 249403, 3069,
    200429, 123105, 138762, 307934, 298788, 275540, 152639, 323930, 230515, 180580]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 230808, 82038, 22364, 63119, 30982, 75452, 50766, 109520, 119870, 169971, 9263, 224032,
    31145, 940, 75475, 258488, 63220, 158868, 312648, 41165, 287110, 355, 100897, 56704, 190220,
    172893, 248989, 75816, 155248, 75882, 3221, 171000, 202453, 63826, 944, 3419, 56836, 304928,
    263321, 235704, 84214, 186264, 90227, 265326, 78761, 289123, 323298, 307301, 275540, 169199,
    20634, 230515]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [38256, 9076, 90900, 80193, 50679, 29825, 75402, 63118, 27488, 27473, 52751, 54811, 75473,
    127049, 164278, 103763, 38284, 82156, 9372, 257567, 29891, 75761, 75816, 91441, 91437, 54979,
    98459, 38333, 34284, 40951, 55055, 22796, 225991, 85365, 103405, 708, 22692, 206052, 229978,
    27772, 130020, 111544, 27620, 111939, 113784, 134827, 151935, 184824, 133629, 279725, 91577,
    34803, 103788, 86823, 83285, 131650, 9950, 49542, 31167, 146684, 100832, 109617, 196780, 9565,
    230831, 129455, 84077, 232532, 134619, 91647, 64508, 100938, 76022, 242835, 56237, 1419,
    232547, 131147, 940, 130388, 23522, 98524, 99616, 240224, 207015, 23155, 215170, 86844,
    206069, 257544, 279733, 82190, 305895, 258534, 38159, 10817, 105086, 63763, 219704, 252589,
    100896, 111980, 1645, 155490, 155056, 223570, 10531, 76529, 243096, 120391, 129958, 23629,
    266028, 164746, 257572, 2420, 1883, 209259, 103534, 258880, 137739, 155909, 203332, 263249,
    77428, 293959, 12133, 271112, 308640, 196282, 12290, 101545, 252700, 207238, 4380, 103567,
    251731, 252822, 170707, 173441, 56998, 302079, 112184, 215385, 112055, 287311, 56740, 184190,
    266339, 137442, 163134, 78129, 11676, 120993, 196632, 81297, 102679, 35615, 230677, 134170,
    87034, 41631, 240332, 2486, 220052, 80698, 57057, 224455, 252782, 283028, 191892, 305287,
    106061, 155925, 196234, 112665, 110085, 105392, 58872, 148068, 51563, 253331, 105584, 118369,
    14871, 276423, 132157, 317297, 166481, 175445, 106739, 81612, 12941, 12946, 39275, 147000,
    231464, 200366, 57232, 135177, 101260, 99753, 241301, 222406, 31936, 112450, 303121, 66830,
    94173, 250505, 155329, 128344, 185721, 138534, 266106, 87497, 185739, 289264, 93777, 113883,
    87276, 253197, 175756, 166845, 114617, 263376, 152204, 153354, 53470, 323003, 249403, 119768,
    111316, 138311, 232188, 105613, 42811, 34877, 156369, 290972, 173223, 66292, 171568, 207311,
    85704, 176685, 211103, 77759, 171702, 211418, 253383, 68394, 112981, 115590, 130564, 313035,
    289216, 24207, 118152, 58674, 67575, 118480, 92976, 57290, 77523, 274500, 105286, 267384,
    58318, 313046, 78354, 251806, 166812, 58908, 101813, 2961, 165732, 13603, 198295, 165745,
    289289, 198311, 266844, 219849, 249321, 118340, 171500, 238225, 241007, 92428, 13873, 77760,
    110322, 290187, 15112, 15127, 297565, 190181, 95007, 333926, 264045, 79218, 212383, 206294,
    186852, 162621, 157391, 298199, 17319, 162933, 231261, 17348, 291659, 351872, 271489, 228080,
    250874, 59609, 259422, 193345, 131261, 273547, 266483, 128815, 294253, 289450, 289465, 123707,
    287839, 6610, 71579, 320020, 325719, 289546, 289561, 311214, 183709, 157753, 17881, 322401,
    7113, 140449, 355550, 352577, 289625, 289632, 254431, 323680, 17996, 332121, 289658, 140616,
    343275, 72111, 212710, 132874, 332494, 124238, 356193, 286847, 7426, 289766, 179164, 323370,
    290306, 18314, 323747, 289792, 347854, 158120, 150322, 289817, 350781, 190848, 187401, 158181,
    252015, 289849, 18552, 18581, 264340, 124831, 312427, 150480, 228791, 60567, 317327, 204854,
    124958, 249941, 60996, 296869, 331693, 61026, 331362, 284954, 282124, 289907, 19123, 220969,
    330795, 323878, 254867, 125180, 347009, 311319, 61466, 289942, 160395, 290009, 334123, 158599,
    46808, 322948, 174784, 322579, 152635, 35441, 8718, 344913, 256773, 359575, 79710, 319685,
    152659, 290074, 245884, 97062, 264710, 97077, 229181, 288422, 20047, 277543, 324583, 49261,
    97259, 277569, 246014, 97379, 126043, 262117, 246068, 324019, 20286, 299027, 223187, 296143,
    248477, 62129]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [344164, 333172, 202374, 326949, 151213, 300066, 182788, 324089, 330141, 62295, 108070, 251032,
    113361, 209765, 142074, 288522, 297149, 97642, 324856, 62494, 194630, 218888, 205464, 246347,
    314361, 199524, 310413, 108462, 131299, 223304, 214227, 281293, 316022, 361470, 47550, 359399,
    74504, 266617, 108634, 269757, 250201, 21281, 359215, 62748, 302365, 172584, 302435, 136534,
    135943, 196913, 80039, 240789, 255681, 353268, 312922, 221239, 229847, 52692, 117615, 21872,
    176251, 281672, 337469, 314460, 48070, 321779, 109471, 324234, 322924, 281474]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [90912, 219394, 88383, 37299, 22369, 27585, 85308, 27782, 9286, 249193, 29874, 80533, 143018,
    127002, 209093, 9513, 91482, 33845, 83134, 118895, 63400, 34746, 412, 9536, 131699, 37256,
    38348, 271084, 55294, 231396, 76193, 258502, 209128, 241055, 89355, 109571, 231705, 242889,
    34202, 91419, 38376, 53924, 342, 9499, 55239, 38199, 242940, 90954, 302001, 260706, 151962,
    22490, 242821, 196713, 175637, 170171, 214967, 55806, 197433, 243119, 100269, 91458, 76318,
    541, 63955, 91843, 86031, 33573, 33555, 80264, 80294, 27799, 120084, 41317, 55840, 170387,
    41392, 35323, 119871, 164695, 55934, 64513, 80804, 54577, 779, 2349, 101595, 170080, 63885,
    80490, 103443, 28132, 34860, 55791, 63988, 111077, 35648, 163320, 30108, 165010, 286862,
    232617, 41728, 197455, 236008, 166390, 42738, 138303, 101087, 23672, 211983, 258422, 163107,
    252808, 290818, 260863, 272904, 48521, 303293, 266076, 137727, 323055, 243513, 175707, 65580,
    130042, 176500, 92262, 28585, 258651, 197470, 191709, 207430, 250477, 181596, 53155, 261307,
    283109, 209368, 118119, 133786, 67098, 93383, 105793, 248742, 118432, 4303, 54533, 257064,
    103942, 91925, 23614, 89994, 266407, 313371, 207191, 147239, 154260, 82592, 127645, 162712,
    76918, 25210, 102871, 261849, 262149, 2083, 252332, 272339, 81287, 57105, 114322, 86411,
    104747, 32263, 307478, 66618, 163562, 90143, 58111, 226894, 300132, 36295, 115220, 192319,
    2788, 222446, 110106, 93130, 202662, 203783, 13448, 90185, 36363, 256326, 58328, 271193,
    58838, 101782, 166322, 154328, 130088, 326532, 93975, 138675, 290656, 12699, 78451, 106399,
    130558, 66171, 253427, 106457, 153207, 294875, 78605, 253119, 93265, 156654, 143270, 175473,
    114830, 263461, 105818, 4237, 24935, 155987, 92501, 332849, 112997, 77824, 165961, 113037,
    29410, 261523, 300266, 185838, 4798, 165133, 4327, 25990, 220399, 345501, 44886, 217224,
    217407, 184043, 84760, 287925, 259588, 172062, 225421, 124068, 356280, 342868, 273761, 190811,
    305117, 300374, 213947, 263055, 348078, 140853, 266266, 351413, 205790, 200596, 325732,
    260133, 19629, 141445, 361489, 255047, 264698, 206539, 354610, 351556, 281131, 311496, 73856,
    62114, 191116, 103883, 194584, 304795, 240723, 97791, 304818, 21409, 151750, 265034, 347534,
    80081, 126804, 75234, 62960, 173057, 297285]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 40775, 75439, 65, 75452, 75516, 33628, 83088, 49464, 9441, 22350, 50217, 219453, 34224,
    164302, 27575, 80281, 54899, 63134, 143027, 41137, 22533, 127325, 22737, 170051, 63641, 41008,
    155276, 23551, 191586, 100625, 242858, 131055, 25075, 75896, 99673, 146779, 176466, 207116,
    164341, 127349, 51673, 27740, 32174, 89330, 137277, 23738, 101010, 164223, 288941, 173752,
    249340, 224417, 56578, 35953, 86097, 78581, 177450, 92469, 211454, 290431, 14095, 305270,
    77098, 77110, 288201, 270052, 46778, 169003, 302377]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [75439, 75452, 75516, 22350, 22681, 178, 127325, 242219, 119949, 127349, 27575, 252298, 54899,
    143027, 214909, 242858, 54840, 10107, 41008, 81036, 41137, 40914, 158919, 170051, 131055,
    25075, 75896, 64440, 10655, 89211, 252536, 22737, 51673, 104951, 51114, 23845, 51163, 76443,
    265290, 86953, 31500, 196720, 92733, 224417, 64975, 128141, 192352, 112846, 130379, 4750,
    290431, 89398, 27740, 32174, 89330, 55755, 164683, 91740, 89379, 101010, 266319, 249340,
    28988, 224412, 92201, 98695, 81340, 296880, 12039, 231757, 240368, 211315, 66110, 159445,
    66741, 279812, 4478, 198244, 143344, 138193, 86097, 253326, 110261, 78581, 92469, 211454,
    14095, 305270, 77110, 261569, 259466, 270052, 95897, 324866, 270810, 354564, 130823, 358451,
    197492, 262987, 229568, 302377, 312907, 153898, 75222, 185004]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 54795, 127018, 37555, 75452, 131331, 82, 9441, 83146, 63134, 127325, 34224, 119949, 54840,
    178, 54899, 9861, 86953, 144130, 10655, 143027, 158919, 28027, 10107, 41008, 27740, 31500,
    98615, 234856, 252536, 51673, 23845, 75896, 76443, 112846, 78581, 123064, 104139, 104951,
    89330, 164683, 127591, 196720, 130313, 64975, 183882, 12039, 279812, 86097, 144720, 110263,
    290431, 261569, 315549, 324866, 270810, 26843, 354564, 218254, 130823, 302377, 153898, 194983,
    75222]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16, 75439, 131331, 75516, 65, 33628, 49464, 83088, 9441, 83146, 50217, 34224, 272455, 34219,
    127325, 63641, 63134, 33738, 22737, 25075, 104964, 10031, 32180, 98615, 146779, 191586, 22533,
    104139, 242858, 51673, 51114, 76443, 23738, 173752, 35953, 164341, 28034, 27868, 171022,
    103513, 137277, 28881, 164223, 77384, 65949, 64975, 128141, 56578, 127522, 12469, 24064,
    12039, 238124, 86097, 177450, 92469, 59071, 77098, 127956, 324866, 287034, 288499, 196697,
    322790, 205609]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 54795, 90912, 127018, 22369, 27585, 82, 27782, 54840, 30012, 27575, 249193, 178, 127002,
    80533, 54912, 143027, 143018, 209101, 119949, 22490, 118895, 34746, 63355, 412, 54899, 119871,
    38348, 33845, 158919, 76193, 63285, 37256, 9536, 63400, 235928, 109571, 9861, 241055, 302001,
    51114, 55806, 76443, 55446, 127325, 242821, 260706, 75896, 63955, 31500, 33555, 40914, 541,
    51145, 55811, 54577, 80437, 33569, 231396, 53924, 120084, 252298, 104431, 86031, 248693,
    214967, 41008, 27740, 81036, 64140, 86953, 779, 100269, 10655, 80490, 151962, 38199, 89379,
    86716, 196720, 2349, 10107, 55791, 63988, 55881, 188681, 247012, 34527, 272904, 98707, 175707,
    57966, 12039, 130379, 166390, 42738, 170051, 1365, 51673, 103443, 164695, 80754, 23672, 23845,
    164683, 41317, 91925, 55902, 80804, 91740, 41392, 114159, 163436, 944, 41298, 162712, 2479,
    302584, 232617, 41728, 236008, 104747, 14220, 32263, 307474, 57185, 86097, 200373, 283109,
    177004, 112846, 138303, 110261, 133786, 78581, 12743, 203810, 248742, 66411, 290431, 4327,
    14135, 90954, 54529, 101087, 28132, 104951, 28034, 34860, 257064, 1184, 64513, 266407, 313371,
    258422, 163107, 147239, 243412, 76918, 25210, 102871, 32233, 249340, 28988, 266076, 133721,
    286862, 252332, 272339, 81287, 197455, 65580, 197466, 121595, 279812, 36295, 198244, 200269,
    2788, 43398, 110106, 4564, 138193, 115262, 166322, 94193, 154328, 130088, 121726, 36081,
    225149, 290656, 12699, 78451, 144720, 130558, 293856, 4186, 216083, 67204, 93265, 85982,
    105766, 263461, 105818, 143425, 24935, 155987, 92501, 332849, 77824, 165133, 77110, 182362,
    178896, 261569, 30602, 271751, 71672, 146217, 259588, 225421, 124068, 290713, 263055, 324866,
    305938, 270810, 355748, 301826, 299975, 349239, 125402, 26843, 19629, 33123, 141445, 282274,
    180046, 317224, 351556, 311496, 338978, 237842, 99471, 62434, 310364, 108245, 324303, 313736,
    108580, 142312, 242627, 305179, 302377, 21409, 108891, 151750, 153898, 126804, 328255, 270936,
    297293]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [37172, 37299, 75452, 9513, 55239, 76042, 85308, 91458, 9499, 342, 242858, 76685, 9286, 252536,
    242219, 41137, 4750, 131055, 89330, 262149, 92201, 323055, 128141, 57105, 101595, 181596,
    58328, 326532, 143270, 171646, 92469, 138814, 30309, 325732, 20676, 202001, 97791, 304818,
    196057, 314856, 75222, 103746]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [37172, 29847, 98415, 75452, 37830, 63177, 9513, 55239, 76042, 76514, 112001, 342, 76685, 25261,
    4750, 171646, 85428, 252536, 89330, 56178, 57105, 41767, 37705, 130540, 181596, 143270, 92469,
    138814, 101824, 159287, 115603, 20676, 142095, 202001, 324469, 337435]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [37172, 75458, 22612, 63419, 76042, 63177, 55239, 76514, 31321, 75715, 127591, 76685, 31254,
    75874, 56208, 129392, 40453, 188688, 290781, 25261, 323055, 101589, 41767, 175714, 37705,
    186045, 130540, 338078, 13807, 101824, 159287, 115603, 334309, 20676, 142095, 252259, 103746]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [37172, 37555, 37299, 75452, 83146, 9513, 76042, 184139, 55239, 234856, 76514, 342, 75715,
    127591, 91458, 252536, 28027, 75874, 129392, 31254, 89330, 290781, 323055, 57105, 41767,
    175714, 130540, 58328, 106457, 142095, 324469, 304818, 196057, 337435, 103746, 173057]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [37172, 16, 90916, 54795, 75458, 131331, 82, 127018, 27782, 30012, 172803, 232518, 143035,
    143019, 109571, 9441, 242821, 22612, 63743, 63419, 63355, 22490, 28027, 129392, 119949, 38348,
    120084, 90954, 31254, 127325, 302001, 75715, 41008, 127591, 231396, 76193, 63285, 9536, 33845,
    86953, 290781, 86031, 86716, 129496, 100269, 31392, 102514, 55811, 31500, 137280, 185188,
    40915, 27670, 158919, 31321, 134071, 136673, 51114, 76443, 55881, 188681, 80804, 101589,
    14220, 12039, 1365, 54529, 55709, 75874, 55934, 104951, 10121, 28034, 1149, 27740, 81028,
    51145, 40453, 50952, 134935, 41203, 91925, 55900, 91732, 114151, 196720, 32233, 166163,
    101070, 104747, 88750, 12743, 4206, 123064, 203810, 75746, 1546, 80490, 51709, 23845, 55806,
    114171, 257064, 103942, 23899, 285160, 28988, 266076, 323055, 243501, 252332, 272339, 41767,
    121595, 175714, 251779, 338078, 234958, 130088, 41821, 326532, 225149, 166880, 283109, 177004,
    112846, 12699, 78451, 132112, 42738, 4186, 145040, 67204, 81513, 156654, 283150, 222064,
    284559, 35026, 293284, 67450, 66411, 92501, 50034, 165133, 4327, 354537, 172217, 168717,
    349239, 334309, 26843, 19629, 33123, 282274, 180046, 194390, 351556, 237842, 310364, 251478,
    324303, 279611, 325217, 354686, 202067, 242627, 184116, 358066, 302377, 29670, 293084, 48107,
    270936, 297293]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [37555, 27585, 22369, 83146, 412, 178, 249193, 342, 55239, 151962, 38199, 37299, 118895, 119871,
    104139, 184139, 55188, 144130, 214967, 41392, 248693, 129416, 103443, 56208, 88940, 64513,
    38815, 81287, 243513, 32263, 68573, 94193, 24667, 118334, 263461, 105818, 248742, 195543,
    115603, 37499, 317224, 126012, 21409, 40132, 194896, 153898, 103746, 109478]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [9121, 37565, 27585, 22369, 63158, 178, 249193, 55188, 127221, 118895, 10655, 37830, 22428,
    185568, 63897, 127346, 76598, 56208, 197431, 248693, 82613, 56585, 34746, 63988, 41392, 49913,
    232617, 12509, 137570, 32263, 68573, 138231, 101798, 86097, 248750, 195541, 115603, 313126,
    125402, 188252, 21409, 103746, 109478]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [9121, 37565, 27585, 169966, 54853, 63158, 22448, 178, 249193, 175409, 100702, 38288, 9506,
    63368, 9500, 146694, 127221, 38371, 37830, 119995, 56208, 88940, 222180, 248693, 56585, 12509,
    22428, 127346, 196378, 82613, 188804, 185568, 121217, 138231, 101798, 86097, 175619, 195541,
    115603, 219914, 308186, 125207, 37499, 169034, 126012, 188252, 194896, 109478]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [9121, 37555, 27585, 54853, 63158, 75663, 175409, 27523, 100702, 38288, 37299, 40886, 342,
    63368, 184139, 127221, 185568, 37830, 22428, 104139, 118895, 10031, 100864, 88940, 76678,
    248693, 12509, 9523, 127346, 103443, 82368, 41392, 82613, 188804, 11389, 137570, 32263,
    175619, 308186, 306128, 324633, 126012, 339059, 194896, 109416, 109478]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 54795, 90916, 219394, 37555, 127018, 37299, 82, 131331, 232518, 209093, 63134, 34219,
    50217, 9441, 33845, 129392, 119941, 34224, 27523, 118895, 37260, 63400, 91458, 83146, 76193,
    104139, 28027, 158919, 342, 231705, 55840, 90954, 55239, 100864, 120124, 611, 127591, 33573,
    27799, 136673, 103513, 119871, 41008, 50956, 76443, 86953, 85829, 1365, 34860, 10031, 23845,
    98615, 234856, 98506, 211799, 55934, 114171, 64513, 2349, 111856, 101087, 171022, 41317,
    41392, 303586, 144130, 266076, 166191, 197455, 12039, 78574, 68462, 54533, 103443, 28034,
    104431, 55806, 88940, 252808, 261849, 303293, 3445, 77384, 65949, 286862, 65532, 58328, 68573,
    37470, 175619, 114826, 77677, 171653, 15514, 67450, 14048, 75874, 164695, 63988, 103942,
    82368, 196728, 258418, 243412, 103839, 282995, 323055, 56949, 83839, 81287, 197470, 32263,
    307478, 36311, 192345, 110106, 90185, 37726, 203165, 128410, 326532, 4656, 220223, 4681,
    12699, 144720, 130558, 66171, 154383, 81513, 156654, 156540, 293284, 106816, 66411, 174028,
    24935, 3145, 173669, 43750, 165961, 127956, 136659, 220399, 283155, 188847, 284668, 228203,
    353902, 315549, 59922, 184041, 287925, 211251, 153379, 45608, 341580, 240927, 315621, 299946,
    281963, 342868, 356215, 232298, 324866, 172217, 351189, 334309, 360788, 26843, 260133, 218254,
    340082, 324764, 288432, 206539, 284141, 251478, 40132, 345432, 342190, 246806, 75222, 62960,
    173057, 297293]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [29840, 65, 49464, 22369, 27782, 85308, 9513, 75550, 34746, 33628, 33544, 242821, 9499, 127002,
    143018, 231396, 109571, 53924, 196713, 22533, 76108, 646, 151962, 22490, 76318, 55141, 63641,
    191586, 38376, 258502, 9536, 170171, 35540, 25075, 55918, 241055, 23738, 290781, 66549,
    302001, 89398, 104964, 55791, 103465, 197433, 100269, 15165, 163107, 303242, 272904, 163320,
    11389, 14883, 93383, 50034, 144441, 170080, 1149, 27868, 91925, 23614, 211983, 207191, 196794,
    252332, 56578, 35953, 127522, 104747, 12469, 24064, 256326, 238124, 119189, 101782, 166322,
    154328, 58536, 283109, 42656, 138261, 253119, 243399, 263461, 105818, 4237, 166651, 92501,
    332849, 165133, 181902, 147755, 206969, 217224, 287984, 228532, 190811, 305117, 302877,
    354610, 126804]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27585, 22369, 80533, 27782, 249193, 85308, 9513, 144237, 412, 127325, 34746, 127002, 172803,
    54840, 38348, 9861, 109571, 196713, 31254, 151962, 38199, 22490, 231396, 242821, 9536, 9499,
    33555, 38376, 258502, 143018, 54912, 53924, 55141, 541, 10107, 27740, 55811, 290781, 86031,
    100269, 143035, 75715, 302001, 241055, 276306, 197433, 31500, 163107, 144171, 283109, 93383,
    248742, 170171, 104951, 1122, 91761, 91925, 55881, 80804, 272904, 163320, 243513, 101070,
    104747, 58838, 166322, 154328, 130088, 86097, 290656, 112846, 78451, 42738, 253119, 93255,
    263461, 105818, 92501, 332849, 165133, 217224, 217407, 193648, 124068, 19629, 126012, 351556,
    302377, 126804]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [37172, 75466, 29840, 40894, 100702, 22490, 172803, 75663, 54853, 231396, 109571, 242821, 31254,
    37881, 22428, 127325, 38288, 63743, 38348, 290781, 86031, 129496, 185188, 175409, 143019,
    75725, 23119, 31500, 41165, 76678, 143035, 9536, 302001, 40453, 55881, 100269, 101070, 11389,
    40915, 25075, 76598, 130288, 1149, 81036, 91761, 91925, 86356, 28988, 166163, 3559, 272339,
    127506, 104747, 12509, 137570, 175714, 338078, 3802, 42738, 4186, 192379, 238311, 92501,
    50034, 165133, 4327, 224134, 306128, 19629, 33123, 180046, 133184, 351556, 194896, 109478]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [29840, 65, 49464, 75466, 248676, 75550, 85308, 31024, 40894, 144237, 100694, 33544, 172803,
    127256, 86811, 54853, 22533, 75746, 9499, 37881, 151962, 22428, 40915, 38288, 144441, 91761,
    56093, 290781, 30982, 38376, 76108, 63641, 76793, 129496, 41165, 40903, 55141, 25075, 89398,
    27741, 30329, 163320, 39258, 247416, 101070, 11389, 14883, 75725, 38709, 41203, 86356, 231417,
    28881, 192087, 31701, 80923, 56578, 35953, 127506, 127522, 12469, 24064, 83845, 12509, 92395,
    223697, 52034, 210864, 12815, 166651, 181902, 220667, 206969, 287984, 283552, 168409, 135780,
    275560, 33123, 133184, 8894, 311496, 194896, 299420]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [38256, 90916, 50679, 54795, 22273, 230808, 27502, 37555, 127018, 37299, 82, 75466, 144237,
    40828, 22428, 54853, 164278, 131331, 54340, 257567, 286, 75816, 98430, 134114, 75843, 27523,
    100702, 131582, 225987, 38288, 75725, 111939, 28027, 113784, 38348, 63368, 9441, 27670,
    129928, 104139, 102514, 214906, 99638, 37881, 91577, 188594, 155093, 23119, 164349, 279725,
    129392, 119941, 30982, 153248, 207000, 1243, 33662, 144847, 56093, 55934, 28061, 27741,
    241175, 41203, 127591, 114171, 265276, 276306, 100896, 303586, 55303, 258182, 86953, 76183,
    81036, 120167, 50992, 224960, 164746, 206313, 185188, 175409, 76598, 50284, 30167, 240224,
    35593, 131674, 25075, 86844, 23899, 196720, 41165, 112035, 1405, 225846, 103443, 164695,
    63942, 10031, 240245, 76678, 160493, 1546, 34860, 134619, 1365, 3380, 282966, 2420, 170649,
    41712, 348189, 65580, 127346, 99616, 1429, 288941, 121358, 164969, 144183, 144959, 2699,
    24419, 24021, 83839, 65532, 175714, 104431, 2330, 64936, 100300, 263301, 143176, 262139,
    144314, 2557, 90052, 77384, 39258, 133996, 11725, 232429, 137507, 170707, 56998, 226730,
    232696, 12108, 80880, 185908, 266712, 83680, 130467, 38834, 24064, 153007, 283028, 136256,
    189012, 93010, 66066, 241290, 66088, 98907, 58141, 25620, 36270, 85634, 241312, 68554, 83879,
    250539, 110164, 203431, 265393, 326532, 87294, 220215, 132088, 4731, 211904, 24130, 266739,
    183655, 283142, 14973, 222064, 290484, 106816, 81614, 263013, 174028, 59095, 129710, 4286,
    25015, 81625, 283065, 166673, 173726, 283023, 30428, 186146, 15170, 14262, 226842, 161307,
    138080, 112638, 189114, 251692, 43428, 119132, 110085, 185721, 138534, 186265, 143239, 3802,
    115262, 54158, 215834, 67979, 206462, 42557, 2961, 111280, 173521, 226633, 127887, 4681,
    191983, 121744, 136272, 159600, 148175, 138975, 238153, 114734, 293906, 283126, 175619,
    309394, 13873, 270162, 15494, 89166, 92482, 272891, 118947, 206412, 15514, 138329, 29353,
    293284, 281490, 66411, 190181, 24953, 247658, 39124, 68466, 153634, 3195, 283155, 324683,
    105903, 177242, 105925, 231464, 191878, 92976, 39434, 115234, 238105, 253197, 253394, 53155,
    132051, 166358, 68091, 66157, 138261, 171500, 222594, 78555, 66226, 123064, 215588, 316367,
    77677, 66334, 115517, 226717, 94110, 121882, 283050, 339361, 178677, 298156, 29470, 320887,
    283194, 342430, 264081, 351385, 296545, 285773, 271505, 346866, 275197, 320008, 186894,
    208304, 186897, 323079, 285842, 283257, 289465, 316892, 123707, 95472, 193425, 220667, 206969,
    208521, 320026, 233652, 306623, 225376, 132778, 161457, 280424, 45566, 283385, 324960, 225399,
    287925, 273627, 45608, 228394, 172017, 301768, 300331, 128852, 223039, 240927, 7312, 283423,
    359299, 281963, 343261, 26520, 140604, 168094, 174496, 268500, 124238, 266244, 305499, 168353,
    295715, 310034, 322504, 26628, 283552, 348078, 324866, 283576, 144063, 270804, 168500, 324995,
    187365, 124535, 124584, 327437, 135646, 315703, 268830, 293359, 182534, 335746, 319580,
    233979, 60559, 150480, 18737, 141050, 194117, 61177, 217998, 280792, 283830, 172217, 347009,
    143752, 125227, 172235, 8406, 289999, 295973, 283884, 314231, 239448, 125419, 364087, 283919,
    283923, 214777, 152639, 46902, 283936, 258326, 144077, 8718, 314245, 325602, 340097, 19640,
    283952, 283978, 73336, 8758, 187606, 175525, 73397, 46961, 194349, 252407, 303565, 284962,
    325109, 301354, 281556, 357106, 325141, 190998, 288477, 284021, 169149, 284041, 206603,
    324583, 305723, 133184, 285003, 130810, 37800]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [279097, 292567, 350861, 8894, 126012, 234327, 8943, 136440, 126043, 73742, 143815, 231308,
    343490, 296114, 239635, 117072, 73818, 319072, 73839, 345331, 187970, 264770, 129024, 333172,
    229381, 188037, 103318, 74037, 74079, 119451, 182776, 250647, 231110, 297149, 199524, 325199,
    108466, 324799, 240768, 260473, 313785, 142272, 62597, 307058, 279611, 202067, 229641, 270903,
    272194, 175127, 263060, 118791, 129127, 325235, 229737, 317049, 361885, 199904, 47819, 248587,
    255853, 169668, 47920, 117615, 265220, 269880, 325333, 47985, 314460, 48036, 325372, 221437]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 75402, 219394, 52751, 27473, 75473, 63134, 54822, 127049, 29840, 200156, 248676, 75761,
    100644, 75663, 31580, 40915, 172803, 29891, 246936, 342, 33845, 22692, 229978, 232518, 40951,
    129416, 91437, 430, 75754, 127256, 158919, 91441, 611, 41008, 163284, 49542, 249179, 346205,
    164402, 151935, 940, 130388, 261262, 38157, 33544, 23522, 82190, 111980, 76771, 226106,
    164590, 129958, 38709, 28034, 170288, 195267, 196780, 38927, 252579, 82235, 40894, 1000,
    55918, 98526, 89398, 64562, 86356, 271112, 211799, 35748, 76793, 50956, 76443, 55828, 103942,
    152744, 201563, 129612, 197455, 1349, 1645, 54533, 75882, 230677, 88940, 82368, 81190, 192087,
    282995, 166141, 153153, 220052, 303293, 90094, 293824, 284575, 147000, 166191, 137775, 154383,
    165782, 240437, 85704, 12815, 153022, 192379, 137913, 57529, 248803, 112983, 90409, 67450,
    3145, 313035, 165961, 226147, 23845, 100956, 28881, 184190, 243412, 221565, 78129, 51239,
    39275, 286862, 102920, 37931, 65456, 211823, 94175, 112665, 118225, 110106, 313046, 68573,
    236335, 216032, 67918, 203349, 209151, 152204, 41870, 122431, 144720, 249403, 66265, 156377,
    170810, 66292, 92428, 39079, 166543, 284559, 172913, 253379, 290185, 81586, 15065, 297565,
    14048, 100011, 181902, 284668, 287800, 321752, 302733, 149854, 307251, 184041, 324504, 211251,
    157753, 322401, 17894, 259695, 72094, 328929, 18208, 230236, 187217, 187250, 282124, 125180,
    314209, 231882, 334309, 322566, 26843, 172316, 150865, 287000, 187568, 288365, 330845, 133114,
    133150, 264662, 125757, 285060, 79849, 274164, 125917, 315919, 317895, 284773, 151041, 126070,
    231126, 324856, 251569, 310413, 339038, 47698, 74851, 286736, 281672, 151881, 109478, 62979]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [50207, 90900, 29829, 80207, 54811, 65, 63119, 209093, 30013, 86273, 27997, 30971, 50734,
    153149, 82101, 98437, 215170, 22533, 119871, 91458, 103773, 91761, 63826, 241051, 50217,
    76193, 86811, 55880, 211775, 38376, 37319, 234845, 30329, 155528, 103975, 3445, 266076, 35953,
    203332, 12469, 59108, 100832, 131723, 252683, 63763, 40453, 63988, 31701, 221821, 2618,
    120993, 56578, 127522, 13394, 37726, 92395, 175756, 153354, 198295, 66171, 53245, 290972,
    122608, 67255, 166481, 166651, 15112, 15127, 311214, 29546, 287984, 72047, 284724, 290009,
    135776, 174784, 275560, 256773, 294524, 174889, 329719, 286640, 27402]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [37172, 29825, 90900, 80193, 9076, 37830, 231396, 54811, 103773, 38284, 146643, 134827, 86811,
    258534, 197691, 85365, 9950, 63824, 305895, 9506, 100832, 265805, 136673, 55881, 31500,
    196378, 272339, 185568, 127506, 309697, 10121, 40453, 109728, 81071, 82252, 100259, 23194,
    25216, 28988, 120993, 130449, 65949, 166163, 3559, 57021, 215385, 251779, 122211, 175756,
    12709, 253331, 290972, 207311, 165049, 166481, 15085, 4327, 174784, 256773, 8909, 246014,
    351556, 251478, 21478, 299420]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [221772, 82038, 102194, 37830, 9121, 49464, 80193, 214790, 9300, 30971, 119995, 9506, 75534,
    100612, 50789, 56136, 103763, 258509, 86811, 112235, 55881, 78399, 146643, 75918, 76309,
    131646, 100832, 64013, 80555, 31804, 55861, 64388, 82252, 56732, 267368, 25216, 76193, 203547,
    120245, 184585, 155259, 10125, 161046, 196378, 133696, 56740, 77350, 57021, 215385, 309697,
    154178, 163616, 243624, 266960, 198295, 166905, 249418, 89810, 297724, 211092, 289560, 315598,
    284796, 234217, 174784, 296788]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [221772, 82038, 37830, 29825, 65, 49464, 63119, 75534, 30971, 9506, 75569, 91458, 56136, 82077,
    127002, 103773, 98437, 203547, 231396, 146643, 37319, 51656, 80395, 155528, 85308, 100625,
    22533, 50217, 75918, 258509, 22726, 89911, 87363, 55880, 30329, 222248, 196378, 267368,
    287110, 111353, 83166, 30128, 76418, 63826, 81071, 31511, 221821, 2618, 65500, 35953, 12469,
    83845, 13394, 58903, 166905, 166481, 90752, 287984, 145759]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [37172, 16, 80193, 75402, 9076, 27473, 63158, 75473, 9121, 63118, 37830, 169966, 22434, 231396,
    49485, 172803, 103763, 29891, 75761, 146643, 55055, 229978, 151935, 611, 49542, 22692, 83268,
    52726, 86811, 40915, 119961, 9300, 120084, 88399, 130388, 50789, 100832, 196780, 258534,
    119995, 430, 258509, 9506, 9523, 50224, 91925, 55881, 91437, 91441, 75746, 76193, 104953,
    28034, 181397, 196378, 3531, 1645, 76443, 109728, 10385, 25216, 28988, 127506, 54533, 136673,
    10125, 56237, 55791, 40453, 102628, 32233, 220052, 266076, 130449, 65446, 57895, 185568,
    101589, 112184, 202675, 175756, 67918, 209151, 170488, 172913, 15085, 181877, 155259, 80555,
    63763, 219637, 81071, 303293, 82613, 51239, 262170, 286862, 159412, 166163, 147000, 37931,
    3559, 57051, 236232, 81297, 266393, 215385, 251779, 122211, 77579, 357035, 198007, 152204,
    198295, 165745, 12709, 78501, 154383, 249418, 232917, 89810, 3015, 166919, 3026, 66292,
    105654, 207311, 152257, 290172, 253383, 221636, 90391, 81586, 112981, 15127, 251101, 90413,
    67450, 130564, 14074, 195541, 112997, 313035, 4327, 284796, 241440, 137066, 284352, 125180,
    19225, 155125, 168717, 298829, 26843, 174784, 169034, 169048, 47226, 97259, 350321, 8909,
    284773, 97325, 141804, 351556, 214762, 206907, 294777, 188252, 142145, 314361, 316022, 242627,
    339038, 21478, 21590, 27294, 255815, 188361, 200759, 301936, 133516, 281672, 356135, 131021,
    188538, 263141, 221367, 98302, 109478]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [63134, 54811, 214790, 38284, 52751, 75663, 9500, 708, 242208, 940, 305895, 127325, 342, 163284,
    50956, 38157, 23194, 56887, 197455, 98524, 31500, 336461, 25672, 67543, 129416, 85365, 164402,
    134827, 9950, 55811, 88940, 252589, 152052, 258880, 3659, 42738, 253331, 166481, 192379,
    221014, 285060, 251478, 21206, 85113, 286736]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [54811, 214790, 199, 38284, 52751, 9227, 90954, 242821, 63743, 246965, 37856, 127221, 9950,
    48227, 127325, 38371, 9500, 203297, 23861, 940, 38157, 50952, 305895, 261263, 31500, 76529,
    336461, 56887, 224455, 90900, 27782, 103407, 134827, 134071, 55811, 248695, 23194, 3659,
    243588, 266844, 293856, 42738, 253331, 300144, 125207, 37499, 322601]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [83075, 49464, 232485, 214790, 63273, 23861, 48227, 31111, 219474, 9500, 103407, 305895, 38371,
    50952, 215155, 261263, 55537, 56887, 127315, 164402, 80797, 131073, 90900, 203547, 134827,
    127563, 249266, 248695, 247397, 81280, 243588, 225132, 293856, 42738, 221014, 49171]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [221772, 83075, 63134, 49464, 29840, 214790, 31580, 31111, 9500, 940, 246936, 203547, 170288,
    50956, 129416, 164402, 163284, 38709, 112235, 80797, 195267, 249266, 222180, 161046, 243588,
    230119, 221014, 338376, 229685]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [221772, 22290, 75438, 102194, 9121, 37830, 27473, 49464, 83079, 27782, 75569, 54877, 214790,
    169966, 75534, 63158, 30971, 38371, 50789, 9389, 100670, 127284, 119995, 430, 119961, 103763,
    40915, 33544, 49485, 55055, 31580, 23097, 75754, 258509, 172803, 9506, 229978, 9523, 120144,
    86644, 146643, 55061, 64388, 296, 63548, 55253, 120267, 103410, 195267, 164590, 249266, 76309,
    88399, 91925, 267336, 75761, 23254, 184595, 241055, 143103, 10289, 91441, 131646, 164402,
    120245, 56136, 55791, 161046, 181397, 55537, 9300, 170267, 89250, 38709, 104293, 134135,
    64013, 112235, 154147, 10125, 215173, 170288, 23861, 215155, 80797, 175463, 196378, 267368,
    234985, 35748, 184585, 55593, 170976, 51296, 55918, 56237, 63763, 129564, 50956, 100964,
    55828, 82235, 112001, 31546, 23768, 203633, 100310, 25216, 137501, 28963, 56924, 286862,
    65446, 25388, 12540, 258757, 78285, 92301, 165585, 67948, 252475, 9500, 1000, 80555, 38927,
    23367, 223588, 109636, 82368, 242268, 41560, 81190, 215969, 251528, 192087, 31701, 56740,
    170627, 256286, 234896, 77341, 56818, 220052, 82613, 77350, 316194, 198155, 262170, 121011,
    153268, 166163, 102920, 276375, 81280, 143155, 78240, 12574, 37380, 92890, 58736, 92896,
    90156, 57240, 112567, 134000, 67653, 248949, 13261, 293874, 93026, 247505, 242351, 24575,
    250913, 231494, 159485, 185708, 242364, 94175, 122211, 14511, 51507, 66864, 357035, 243588,
    93172, 243873, 52012, 202675, 236335, 67918, 225132, 106274, 210210, 78399, 166905, 78501,
    230119, 89810, 297724, 12815, 290172, 211092, 172913, 94917, 94996, 333926, 222867, 249754,
    86730, 70978, 276001, 193264, 189441, 187076, 18649, 228869, 242495, 284796, 241440, 125180,
    234217, 298829, 239516, 174784, 287000, 275572, 169034, 230404, 338376, 296788, 267302,
    229685, 52414, 21590, 248572]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 63134, 75473, 82040, 75402, 29840, 80193, 611, 188610, 119813, 31003, 91437, 200156, 76193,
    87363, 76418, 100644, 120084, 155259, 31804, 30128, 76443, 55881, 54012, 31511, 184190, 68017,
    152204, 249418, 289560, 284352, 168717, 316022]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16, 127150, 9076, 91461, 257010, 90900, 80193, 48227, 83099, 127315, 151935, 188610, 80533,
    10376, 31003, 242687, 10169, 63273, 76193, 219482, 28734, 127563, 55881, 184190, 143144,
    102628, 35778, 241246, 41870, 198295, 249418, 49171, 284352, 19225, 316022, 242627]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [16, 82040, 257010, 91461, 29840, 48227, 80193, 48163, 188610, 80533, 219482, 31003, 75674,
    76193, 134835, 63273, 22579, 242687, 120084, 134071, 127563, 30128, 76418, 237109, 55881,
    54012, 56254, 203856, 57051, 241246, 184930, 15389, 90279, 249418, 204959, 49171, 229031,
    242627, 299139]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [63134, 29840, 82040, 85308, 91461, 80533, 222130, 89211, 219482, 222248, 63119, 119813, 31127,
    188610, 76418, 222256, 63253, 87363, 248676, 75674, 22579, 237109, 54012, 10815, 2618, 31003,
    231174, 120084, 134071, 48363, 31804, 136211, 30128, 120286, 31511, 78156, 215491, 241247,
    25525, 92975, 102976, 13301, 260769, 15389, 90279, 68017, 244656, 140032, 245394, 229031]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [221772, 82040, 27450, 22290, 219394, 9121, 63119, 75534, 63134, 82077, 49464, 214790, 100612,
    85308, 75569, 29840, 30971, 119813, 9389, 89211, 9263, 63253, 248676, 9506, 33544, 22579,
    30013, 49485, 75761, 31127, 22726, 430, 258509, 31580, 98437, 229978, 63548, 172803, 75754,
    152871, 54355, 55156, 75635, 146643, 203547, 120144, 231174, 120090, 164402, 40894, 76309,
    120017, 56136, 222248, 196378, 55253, 89911, 51290, 57637, 87363, 175463, 103410, 184595,
    64388, 30329, 249266, 31511, 223573, 75918, 120247, 38709, 170296, 23254, 82235, 232518,
    31804, 154147, 1148, 109636, 76418, 64749, 54012, 83590, 35748, 2618, 215491, 200906, 155766,
    342082, 123105, 115433, 99589, 91616, 1000, 10552, 55918, 23845, 50956, 41550, 312665, 12211,
    201563, 11633, 262303, 120861, 159412, 112282, 166778, 4705, 138273, 252475, 111353, 111616,
    55593, 64013, 48363, 226147, 38586, 51296, 38927, 55981, 30128, 55637, 231685, 223588, 1451,
    55828, 82368, 41392, 166046, 251528, 207126, 2566, 145912, 38630, 220054, 316194, 78156,
    166229, 65500, 82636, 220132, 12530, 128201, 92890, 283076, 92896, 188996, 122084, 25525,
    134000, 258757, 231484, 13261, 78285, 260769, 185708, 94175, 51497, 13394, 216161, 235129,
    32403, 203165, 58903, 121690, 110205, 225132, 215840, 58952, 106274, 42574, 68017, 39539,
    166905, 78501, 118336, 136303, 155970, 175678, 198064, 122685, 172913, 360747, 94917, 291517,
    276741, 40588, 162620, 350145, 268250, 45336, 146543, 307251, 301033, 145077, 211251, 315598,
    298308, 72094, 145148, 242453, 187409, 248210, 198894, 153711, 228869, 283811, 234217, 125247,
    265615, 326168, 79811, 364078, 248572]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [16, 75402, 102194, 9096, 52751, 75473, 129416, 65, 48179, 22692, 940, 40901, 40915, 249179,
    50217, 103773, 98526, 211773, 308622, 76671, 153153, 287110, 56887, 77449, 312648, 114133,
    188893, 81190, 185497, 236232, 176425, 119593, 112665, 119775, 146114, 186929, 84946, 306859]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16, 75438, 27473, 102194, 75402, 75473, 129416, 940, 119995, 50789, 164590, 37830, 22692,
    40915, 103763, 83166, 196780, 86960, 91437, 184585, 10125, 130388, 114133, 133696, 25216,
    77350, 159485, 242364, 115272, 209151, 89810, 177632, 297724, 238316, 125180, 287000, 264662,
    338376, 285060]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [75438, 102194, 9096, 27782, 100670, 169966, 37830, 50789, 40915, 164590, 119995, 27960, 31003,
    83166, 52973, 54835, 219450, 184585, 56208, 51012, 222256, 120494, 308622, 10289, 130388,
    76671, 54877, 267340, 34511, 86960, 133696, 188893, 25216, 77350, 188781, 153268, 78240,
    293874, 159485, 90279, 175785, 177632, 13840, 140032, 245394, 242495, 204959, 264808]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [75438, 102194, 9096, 129887, 22681, 65, 129416, 940, 109539, 48179, 222175, 40901, 27960,
    226093, 262249, 237868, 76671, 54835, 219450, 103773, 83166, 56208, 51012, 211773, 308622,
    56887, 119593, 136900, 222256, 34511, 86960, 10289, 10782, 114133, 133696, 185497, 287110,
    25216, 77350, 121365, 153268, 200825, 42204, 226810, 106009, 184933, 147588, 112664, 215565,
    24102, 238316, 186929, 340834, 317736, 204959, 84946, 306859, 26769, 264808]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [221772, 82038, 230808, 27518, 219394, 63119, 27488, 37565, 49464, 65, 248676, 9185, 127049,
    127002, 22428, 54853, 100612, 230861, 249179, 30982, 151904, 232518, 113750, 40901, 22533,
    48241, 100702, 54340, 214871, 31059, 27699, 31127, 63285, 30013, 109520, 83146, 75816, 158918,
    98437, 85829, 222120, 22692, 27772, 37260, 214906, 22726, 164402, 188594, 50217, 83418,
    146383, 119714, 137154, 222175, 231174, 127256, 184805, 120097, 120124, 346205, 267253, 63701,
    51284, 10552, 127462, 88703, 88940, 104572, 98526, 104431, 55807, 23725, 104364, 83431,
    153561, 64585, 76416, 55687, 257211, 155181, 29973, 940, 127593, 155528, 222248, 215127,
    51656, 243085, 55880, 63826, 243096, 137308, 120507, 170288, 35615, 99616, 52980, 34829,
    57637, 10422, 38586, 234845, 1148, 164543, 231685, 111139, 23139, 207015, 196728, 35593,
    64706, 114171, 86844, 241051, 209128, 30128, 41165, 1365, 1405, 75882, 24293, 120568, 56095,
    91674, 226168, 236088, 166087, 152723, 38630, 185908, 2699, 129590, 159346, 87134, 190073,
    82518, 234970, 147016, 114352, 309675, 185476, 53060, 2306, 2330, 283023, 185497, 144875,
    143176, 2463, 137464, 251144, 231443, 2618, 226532, 202482, 232429, 24419, 56887, 137517,
    151997, 166191, 11295, 84173, 15170, 283076, 147817, 267463, 12613, 37406, 85634, 85457,
    84214, 110106, 203249, 247569, 90185, 243672, 3069, 64798, 165199, 99712, 51365, 196985, 1773,
    102416, 146885, 215269, 309684, 276276, 215621, 90016, 230911, 221821, 144959, 30104, 162747,
    57837, 200825, 29027, 159114, 129612, 35953, 100023, 185949, 42373, 285151, 36209, 41767,
    12469, 262687, 127663, 54522, 12039, 112297, 77497, 80968, 105979, 25463, 283024, 81377,
    136256, 190244, 121631, 57213, 106009, 164053, 241312, 250321, 210758, 232731, 223671, 267396,
    210630, 43471, 4538, 78342, 175730, 58419, 231513, 115272, 3867, 115281, 206462, 210711,
    87294, 148049, 119217, 320563, 159259, 226635, 289289, 148175, 66991, 238153, 42761, 42778,
    177048, 273015, 200429, 175678, 123105, 28644, 317301, 176687, 24864, 67321, 323400, 138762,
    123253, 106662, 112489, 112941, 83634, 77979, 65093, 215234, 238038, 102628, 65858, 186139,
    134666, 197836, 134228, 87210, 215536, 165502, 101049, 220132, 38696, 241200, 58005, 185638,
    192269, 222357, 13239, 147843, 131404, 101643, 231484, 241290, 39402, 247505, 25620, 35393,
    138080, 39434, 83719, 90197, 32429, 238124, 13476, 240416, 112720, 215834, 166841, 223705,
    121690, 67979, 148068, 152204, 14761, 284447, 165719, 4681, 12699, 243688, 118340, 3015,
    112907, 156341, 111353, 198064, 39079, 66326, 166543, 201591, 270130, 111616, 285215, 177450,
    122722, 171667, 114892, 251837, 100073, 87386, 77987, 2525, 24503, 184192, 111654, 231464,
    136725, 66088, 14606, 92395, 253187, 25705, 101809, 156674, 285251, 249524, 285270, 285283,
    242666, 285296, 325900, 94313, 243953, 148395, 113087, 285327, 317456, 285340, 238464, 78881,
    333394, 227164, 259009, 267000, 285401, 285413, 267755, 241766, 285427, 285452, 139316,
    157011, 100449, 285488, 285519, 82764, 223850, 84458, 44056, 285544, 90580, 322091, 5184,
    349901, 349912, 214123, 16163, 285610, 269977, 116240, 154596, 285632, 331955, 285654, 119644,
    216524, 285664, 313864, 198584, 323459, 107341, 5348, 250590, 312114, 309799, 116470, 361794,
    110588, 249687, 110594, 227450, 139738, 299617, 123339, 360747, 204372, 276741, 79218, 186827,
    152312, 285718, 182282, 304222, 310913, 285756, 291678, 285773, 285801, 294216, 348583,
    283206, 297211, 189496, 228140]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [322938, 321752, 327774, 193425, 350483, 45411, 341564, 301020, 149804, 323100, 256645, 344473,
    149836, 208588, 337746, 45529, 224243, 326048, 307251, 289583, 26417, 289604, 275448, 167907,
    193701, 208663, 71878, 149955, 128852, 299916, 172036, 274958, 259602, 287984, 134419, 239134,
    285862, 281963, 72094, 217553, 145148, 343293, 182460, 100200, 232279, 145181, 157974, 341325,
    232296, 309156, 266244, 254487, 283510, 315695, 200486, 336436, 306724, 158222, 286031,
    286058, 268878, 348792, 135712, 141038, 312427, 124893, 60576, 179441, 262065, 231548, 254733,
    158350, 254750, 284479, 46340, 257317, 154879, 324724, 302973, 158386, 179611, 245671, 274963,
    18964, 8113, 19014, 179669, 8170, 282124, 286978, 228926, 289006, 283811, 200596, 295959,
    314209, 286229, 158477, 236489, 308210, 168686, 316744, 96824, 174727, 182602, 232473, 84966,
    168847, 364087, 172316, 322593, 168935, 133066, 8682, 73168, 326168, 229097, 73336, 294549,
    179865, 187560, 194311, 269233, 287000, 187568, 286277, 286291, 336721, 79775, 125655, 46961,
    252407, 264612, 347126, 134508, 277464, 125757, 218289, 303094, 258381, 286361, 286373,
    286412, 276206, 205283, 143836, 199248, 133207, 141899, 286457, 97500, 286470, 264770, 73875,
    286495, 203048, 141949, 196519, 286499, 117149, 74037, 340616, 188068, 126226, 79993, 231126,
    230515, 286515, 286537, 33369, 304803, 20907, 20927, 184556, 74711, 80015, 213530, 332272,
    316313, 314982, 286640, 74815, 142581, 299312, 50603, 286794, 316345, 47900, 213632]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 22330, 90916, 9076, 29829, 75402, 22273, 27467, 52751, 9116, 29840, 29881, 54822, 85308,
    75550, 83110, 131339, 100625, 75534, 33573, 35496, 75991, 342, 40939, 119927, 91458, 206052,
    33628, 130263, 131699, 9499, 203532, 9263, 37319, 118903, 257563, 31616, 9379, 54912, 236546,
    158858, 235487, 272455, 312648, 41364, 237279, 103773, 28034, 112114, 30329, 33544, 389,
    27741, 104248, 89434, 23736, 22978, 30971, 155490, 120365, 40429, 191590, 28053, 89398, 82368,
    1530, 134092, 76671, 112045, 88731, 55918, 48398, 100914, 151962, 53135, 42402, 12015, 78392,
    290674, 41899, 165783, 303637, 38113, 160493, 64689, 134934, 76443, 1088, 23922, 970, 11416,
    64826, 11162, 93597, 266056, 103891, 28919, 282995, 65392, 236590, 287110, 128095, 155766,
    11217, 81287, 173498, 114322, 185671, 51496, 119209, 66942, 283109, 287275, 274884, 266844,
    238139, 87625, 165823, 256382, 173971, 171702, 265305, 51666, 1678, 104964, 30148, 10031,
    109696, 63988, 30179, 35575, 10223, 23614, 252579, 114159, 30347, 88961, 114190, 251042,
    171029, 221524, 93540, 236827, 172859, 144932, 243412, 232771, 120842, 56836, 286890, 78129,
    65949, 165462, 56578, 82636, 220114, 24064, 119593, 3585, 32325, 192170, 250505, 66846, 14634,
    186264, 313048, 203800, 90235, 119189, 67846, 48762, 306218, 252950, 267634, 265326, 279784,
    68701, 177005, 42660, 176632, 198311, 66961, 198029, 105588, 105613, 166933, 342082, 171597,
    24785, 89058, 253363, 132553, 36106, 350955, 163163, 271355, 4994, 209406, 322046, 296961,
    220420, 278077, 359038, 207999, 182066, 5501, 350382, 16496, 224234, 116685, 87882, 258033,
    305396, 124003, 301047, 322405, 7129, 359630, 341581, 168100, 19050, 254889, 168759, 275540,
    179798, 258402, 153234, 152639, 46884, 323930, 79811, 144678, 19908, 133150, 287034, 284762,
    37817, 229475, 180421, 201142, 307146, 363218, 341786, 229703, 310444, 260643, 133428, 319865,
    322783, 196115, 117585, 319913, 75059, 319946]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [38260, 37199, 91427, 9139, 22364, 127106, 224032, 82074, 40878, 75516, 119870, 27600, 31143,
    75452, 50766, 134604, 30018, 75475, 169971, 104139, 85365, 155248, 35323, 104292, 22465, 3221,
    219566, 22974, 9655, 279725, 38927, 27868, 211773, 100897, 146779, 104304, 12290, 170448,
    130322, 11800, 127779, 104902, 57190, 31981, 14908, 32069, 275373, 41981, 115530, 324528,
    141691, 153673, 231110, 288601, 169724]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [91437, 63134, 27523, 9139, 75475, 9206, 40894, 37299, 75516, 82074, 75494, 27600, 29891,
    104139, 75466, 170080, 85365, 75858, 134604, 30018, 22465, 197262, 100766, 91083, 146779,
    56051, 236598, 120341, 35323, 240332, 1597, 27868, 23845, 50956, 41317, 211773, 104304, 64850,
    102806, 117950, 153314, 120957, 170448, 130322, 267384, 203783, 203165, 249403, 24109, 66265,
    100058, 81526, 173603, 41983, 43985, 52235, 145759, 307301, 33109, 73106, 97058, 288601,
    169724]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [38256, 9096, 91437, 82, 127018, 63134, 40894, 31580, 9206, 27523, 75473, 113791, 63586, 75754,
    214995, 134604, 100766, 75466, 284, 37299, 9655, 170976, 38927, 56051, 120341, 23059, 104304,
    251528, 144152, 240332, 201563, 232694, 138901, 100058, 14908, 80395, 87363, 27868, 23845,
    32180, 211773, 100897, 195267, 104292, 31511, 129953, 11591, 153314, 127635, 83839, 92008,
    222570, 57336, 203165, 173535, 159602, 249403, 32069, 320047, 189513, 239448, 174795, 97058,
    200680, 234683]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [38260, 75379, 37199, 9096, 31580, 224032, 27600, 275279, 75466, 75516, 214995, 63134, 22465,
    127106, 75754, 302227, 75475, 82074, 9367, 85365, 53925, 113791, 104292, 164278, 284, 129953,
    92008, 11993, 14908, 9359, 80395, 38927, 63942, 87363, 226126, 39275, 130322, 83839, 232694,
    31981, 222570, 57336, 32069, 171600, 275373, 115530, 172017, 153673, 231110, 169724]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [38256, 16, 90916, 75402, 22273, 29829, 52751, 82, 63134, 29840, 75473, 127018, 75843, 54822,
    91437, 27523, 75466, 9206, 30971, 37299, 229978, 31580, 40894, 75550, 100625, 131331, 33544,
    103773, 75754, 9441, 91458, 99638, 37319, 342, 50679, 236144, 30329, 23119, 611, 33573, 9499,
    272455, 120341, 40429, 129416, 25075, 100956, 112068, 195267, 104139, 77164, 164695, 27741,
    137277, 970, 38709, 55918, 89398, 30148, 50956, 252579, 31511, 251528, 240332, 287110, 39539,
    342082, 41962, 55934, 50284, 230677, 76443, 63988, 76241, 152744, 87038, 243412, 282995,
    232795, 147157, 114322, 12015, 24064, 66942, 173535, 68701, 78456, 274884, 249403, 78540,
    303636, 92428, 166481, 256382, 253363, 173971, 172927, 224960, 76771, 160493, 28034, 10031,
    23845, 100912, 170374, 28881, 232771, 120957, 121358, 266712, 293824, 65949, 83839, 173498,
    56578, 82636, 176502, 112053, 175714, 192170, 260769, 203783, 313048, 203165, 48762, 52034,
    110201, 252950, 283111, 144720, 66963, 159600, 48845, 66265, 87629, 122515, 177112, 212474,
    71275, 29546, 184041, 287925, 211251, 254394, 7129, 326112, 283423, 298370, 72130, 287135,
    72300, 279464, 221007, 33109, 239448, 152639, 261142, 8758, 288341, 339943, 133150, 97062,
    49335, 341786, 118810, 74851, 322783]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [9076, 27467, 22465, 33628, 75534, 119871, 257563, 29891, 85308, 203532, 38376, 312648, 48398,
    23736, 151962, 88731, 134128, 1088, 134092, 120365, 76671, 112045, 257375, 130439, 14634,
    138901, 78392, 119768, 238139, 132553, 87363, 27868, 35575, 10223, 240224, 211773, 191590,
    144932, 236739, 261849, 53135, 81287, 119593, 119189, 67866, 260898, 279784, 105588, 100058,
    165823, 41983, 45063, 324341, 306578, 322405, 167941, 195747, 359630, 145759, 282132, 286177,
    298788, 168761, 316956, 153234, 323930, 79811, 264662, 287034, 363218]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [90900, 54795, 27473, 54811, 144237, 50734, 209093, 257567, 119871, 85308, 40915, 91441, 38376,
    170184, 86953, 29891, 38288, 101087, 63763, 129958, 90052, 75725, 111939, 191590, 10531,
    119941, 88731, 134128, 131723, 55828, 240224, 173726, 120993, 39275, 307478, 236316, 112665,
    14634, 37726, 83879, 119189, 67866, 3926, 198295, 165782, 175619, 320026, 273611, 145759,
    343261, 273778, 290007, 334309, 174873, 73397, 174889, 264662]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [54795, 9096, 9116, 48179, 38348, 9506, 75534, 286, 430, 236546, 9263, 258509, 134114, 91441,
    257563, 38288, 80395, 83166, 75725, 56136, 241175, 203547, 312648, 83590, 86953, 90052, 85308,
    246936, 48363, 87363, 185188, 196378, 153153, 232696, 211904, 111939, 54635, 225844, 55828,
    211773, 23522, 64652, 76671, 112035, 201563, 112664, 83879, 110164, 13521, 58903, 265393,
    279784, 166897, 145047, 175619, 149747, 233652, 322405, 145759, 134405, 343261, 217998,
    306859, 260154, 73397, 79811, 231110, 200680]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [54795, 27467, 9096, 48179, 9116, 75534, 38348, 284, 236546, 258509, 119927, 257563, 80395,
    203532, 83166, 75725, 41364, 241175, 308622, 151962, 85308, 75991, 312648, 48398, 23736,
    88731, 111939, 63586, 87363, 201563, 90052, 11217, 232694, 54635, 225844, 211773, 134092,
    120365, 76671, 112045, 191590, 14634, 93795, 83879, 90235, 119189, 67846, 279784, 53454,
    165783, 165823, 233652, 322405, 275540, 174795, 260154, 79811, 200680, 234683]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [38256, 22273, 54795, 9096, 27450, 82, 9116, 63134, 29840, 127018, 75466, 85308, 54835, 37299,
    75843, 48179, 30971, 63253, 109539, 50679, 103773, 75534, 284, 27523, 164278, 9263, 129887,
    40894, 75635, 75725, 38348, 111939, 31580, 152871, 9389, 258509, 183141, 63548, 83166, 236546,
    257563, 241175, 37319, 91549, 312648, 151962, 63586, 80395, 197393, 33544, 75918, 226093,
    87363, 75761, 104139, 75754, 262249, 27741, 308622, 231725, 31511, 38709, 55981, 184599,
    83590, 76671, 223573, 76514, 66541, 155766, 54635, 224960, 48363, 164695, 38927, 63942, 55918,
    34264, 175463, 55828, 34497, 211773, 30329, 112035, 196378, 251528, 144152, 14199, 287110,
    201563, 121358, 185531, 11843, 112282, 232696, 77504, 1000, 89911, 225844, 25075, 23845,
    223588, 1451, 188893, 127757, 144314, 170656, 232771, 85928, 162723, 247406, 65949, 224433,
    78211, 56578, 105911, 147508, 122071, 241301, 112664, 68554, 83879, 67846, 58952, 279784,
    226682, 137200, 164763, 55593, 1546, 103443, 76598, 52973, 152744, 64936, 170627, 262303,
    78156, 200906, 11725, 171272, 24035, 83839, 65500, 82636, 241247, 119593, 175714, 247487,
    81375, 122084, 189012, 13222, 258757, 159134, 250927, 115198, 13394, 279837, 235133, 203165,
    90235, 43507, 203431, 225132, 215840, 87560, 166358, 68017, 2961, 39539, 173535, 68701,
    191983, 144720, 166905, 66157, 159600, 249403, 87629, 145047, 66308, 67253, 30510, 115433,
    336173, 86730, 330599, 149747, 233652, 320047, 283385, 211251, 322405, 343261, 242453, 84827,
    354122, 268830, 60662, 308097, 288221, 217998, 125227, 319042, 306859, 239448, 230368, 260154,
    8758, 73397, 79811, 284962, 97058, 304643, 326476, 180313, 236502, 319946]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [75402, 88383, 52751, 90916, 54822, 100625, 75550, 203532, 75991, 342, 119927, 134604, 23736,
    33886, 41364, 100914, 1530, 181332, 9499, 64689, 226112, 114322, 92428, 129416, 9636, 1678,
    28061, 48398, 170374, 970, 65290, 11591, 48678, 53135, 105108, 263271, 163580, 36065, 48762,
    66942, 66963, 177067, 342082, 253363, 305413, 287962, 301080, 35108, 179702, 275540, 174795,
    353214, 144678, 19908, 231936, 319865]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [22290, 75402, 40828, 54822, 90916, 82077, 52751, 91437, 22681, 9506, 75569, 100625, 88383,
    56136, 134114, 229978, 155093, 86953, 38288, 203547, 154147, 64652, 99638, 129416, 430, 9441,
    55253, 56208, 64689, 50284, 181332, 185188, 114133, 153153, 266712, 226112, 258182, 12211,
    90052, 203674, 48762, 211904, 66963, 342082, 92428, 175619, 184041, 287925, 179702, 174795]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [22290, 90916, 82077, 9506, 209076, 9269, 119813, 75569, 49485, 203547, 52547, 55156, 27960,
    56136, 27600, 155093, 134115, 38288, 134604, 109607, 154147, 30167, 114133, 219450, 129416,
    109571, 430, 55253, 56208, 215173, 76235, 185188, 153268, 176425, 24102, 146643, 120247,
    50284, 80797, 136900, 121365, 203674, 66059, 188996, 263271, 105286, 32403, 42574, 53454,
    4731, 211904, 342082, 175619, 38143, 358633, 145077, 287925, 301080, 298308, 82931, 275540,
    174795, 144077]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [75383, 22312, 88383, 54822, 100625, 75569, 9269, 49485, 209076, 203547, 75991, 53960, 82077,
    113791, 27960, 27600, 75550, 203532, 129932, 109607, 155248, 129392, 76000, 9636, 154147,
    56208, 41364, 23736, 41224, 24102, 53974, 80311, 3221, 215173, 76235, 80797, 100963, 170374,
    127391, 11591, 56761, 121365, 286853, 302079, 31981, 36065, 211904, 177067, 92428, 25826,
    287962, 298308, 304343, 212688, 82931, 275540, 174795, 213129, 144678, 231936, 319865]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [38256, 37199, 22273, 9096, 27467, 9116, 82, 63134, 127018, 75466, 54822, 29881, 85308, 48179,
    109539, 50679, 100625, 75550, 75534, 75843, 9269, 30971, 63253, 119812, 203532, 164278,
    136890, 207, 111939, 9379, 31580, 9206, 284, 152871, 119918, 53974, 63368, 9847, 129887,
    83166, 53925, 27600, 119927, 258509, 37319, 242899, 91549, 257563, 113791, 236546, 87363,
    9263, 9636, 63586, 214995, 155093, 184816, 262249, 312648, 207000, 130288, 100963, 56051,
    226112, 23736, 302540, 75754, 75991, 9499, 134604, 9655, 30329, 181345, 31511, 22978, 389,
    27670, 34497, 181332, 231721, 151962, 191590, 48363, 155248, 80395, 80310, 51296, 48398,
    27741, 41364, 134152, 175463, 136900, 52973, 1530, 184599, 56761, 201563, 224433, 12015,
    86421, 55593, 1000, 1678, 55981, 64689, 100914, 28423, 1451, 76443, 276306, 80864, 65279,
    172859, 56836, 287110, 286890, 286853, 2122, 24453, 56578, 112282, 232694, 105911, 77504,
    241301, 163468, 100058, 14908, 67236, 211393, 115433, 173971, 89911, 1546, 3221, 63942, 23845,
    55828, 1248, 32180, 170304, 1088, 237105, 170374, 211773, 100897, 152744, 279805, 238208,
    65290, 64936, 28881, 83768, 11591, 144152, 232771, 153314, 232981, 78129, 200906, 120861,
    247406, 203674, 65949, 48678, 171272, 166229, 83839, 11260, 65500, 119593, 175714, 226794,
    163556, 200357, 13222, 77009, 258757, 78284, 98907, 3585, 31981, 66846, 57336, 261489, 14514,
    279837, 105364, 36065, 93795, 32403, 203165, 90235, 14683, 68049, 68701, 159602, 30506, 25826,
    253363, 275363, 132553, 171702, 226717, 244745, 271489, 258033, 172017, 304343, 212688, 84827,
    184051, 60662, 231850, 308097, 325054, 79811, 144678, 19908, 49205, 288473, 304643, 326476,
    187954, 99438, 126180, 110808, 180313, 199410, 231936, 229475, 200680, 49335, 229703, 260643,
    133428, 319865, 117585, 319946]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [75379, 88383, 75402, 9076, 75475, 40804, 119891, 224032, 342, 103773, 86769, 33573, 130263,
    112100, 75635, 85365, 275279, 55918, 82350, 120365, 10331, 24064, 29840, 40894, 127106,
    111563, 63988, 170522, 134092, 41224, 38470, 112045, 81201, 78156, 53135, 82636, 11993,
    163597, 115136, 250505, 14634, 38085, 189513, 273961, 205464]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [27450, 75402, 88383, 54835, 54795, 75725, 103773, 86769, 342, 29840, 33573, 38348, 38470,
    52751, 40894, 75635, 55918, 308622, 197393, 114322, 83879, 77164, 224960, 63988, 23930,
    114159, 134092, 120365, 78156, 162723, 247123, 81287, 82636, 163580, 163597, 2961, 228170,
    287962, 284962, 97058]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [75383, 27450, 88383, 22312, 54795, 40804, 75725, 54835, 27960, 103773, 34884, 38470, 55415,
    40894, 209076, 75635, 75918, 55918, 51012, 197393, 54635, 224960, 225844, 76235, 241175,
    41224, 112035, 185531, 166221, 82636, 176845, 122071, 115137, 177067, 298308, 284962, 97058,
    213251, 236502]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9057]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo6.R09.PosY
