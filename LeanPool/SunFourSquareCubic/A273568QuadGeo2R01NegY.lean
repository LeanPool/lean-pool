/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R01Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R01.NegY
/-- Packed bitset 0 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask0 : Nat := sunMask% [
  "d9f99df9f99dddfdddf9ffbdfbffbffffffffdf99ffffbffd9f9fffffffffbfbffddf99fddfb9ddffdddf9",
  "f9fdd9fdbg10/99d999d9ff99d99dddddd99bf9fbbbfbffffffff99d9fbf9d9999ddbfffffffbbbffbdd9d",
  "9ff99fdfdffddf999df9g12/9f9ffd9bd99fffdd99dddfdd9fff9fffffbfbfffbf99fddfbfd99999d9b9bb",
  "fbfbbbfbfbdddddf99db9ddfdfddf9f9f9bbffbbffffff9fd99f999b9df99b9fffffff99bf9fbbbg15/bf9",
  "b9d999fbdbbbfffbbbfffbfbbbfd9db9fdfdfdd9b9ffd999f9dffffff9fbb9dff9f99fffffffddffdfdff9",
  "dffbfbg15/dffdfd9fb9ffbfffffbffbfd9fbbfddfddffdffdfd9ffdff9f9dffffffffbf9dfffffff99f99",
  "ddddfd99bf9dbbbfbfbfbbbbf9999fbfbffb9999b9bbbbfbbbbffb9d99fbbbbfbfffffff9999fdg12/dfdd",
  "fd9d99f9ffddf9ffffffdfbffdbfbfffbfbbfbddfdffbf99f9ddddfdbfbbfbbffbff9df9fb9dfbfdffddfd",
  "dddfff9d9df9ffffffff99fdbbbbbffbbbbbg12/bbffbfbffbffffffffbfbbbg13/bbbbfbbfbbbfbfbfbff",
  "fffffbbbbfbbfbfbbffffffbffbbff99d99f99d99ddddddffffffbbbfbfbfbfbbbbffbfbf9df99b9db9bbb",
  "ffffbbffb9d9d9b9fdf9ddfddddbbbffb999d9dffffff9f9d9d9f999dff99dfffddddbfbfbfffbfbffffff",
  "f9f9f9fbf99999f99bdffbbfbbfbbfb9fff9bbf9b9ddfddddbfbffb9f9ff9ffffff9f9b9d999f99f999d9d",
  "ddddd9dbffdbbbfbfbfbbbb9f99bfbf9999dffdfdbbbbfbbbbbfbdd99bb9b9b9ddffdfdbb99f9999dd9fff",
  "fffdfddddfffffffbbbbbg18/bfbfbfbbbbbfbfbbbbfbbbbfbbbbfbffffffbfbbbbfbbbbffffffffbbbfbg",
  "18/9f999bf9b99fdddddfffffffbfbfbfbfbbbb99999fbffd9b999bbfbbbbfbbbbbff9d9b9bbbbbffdfdfd",
  "ff999fb9d9d9bffffff9f99ff9999d9f999f9dddddd99bfddbbffffbfbbfb9999dfbf99d999ddfdbbbbffb",
  "bbbff9dd9db999bdfdfdfdd9999f9999dd9ffffff9f99fd9f9dbfff9f9fdfdddfbfbfbfbfbfbfbfbbffdf9",
  "99fbf9d9f9f99ffffbbffbfbbffbfbbbf9f9bdfdfdddfffffffff9d9fffffffbf9f9f9999f9ffffffddfdf",
  "d99fffdffffffbfbbfb99d9ffbfbbff999df9bbbbfbbbfffb9d99fbffffffdfddfd9999f9ddddfdg12/bf9",
  "99ffdddfddddddd99bffdbbbfbfbfbbbb9b999fffffff9999b9bbbbfbffbbfb9d999b99bb9ddfddfdddddf",
  "d99bd99ffffff9f999dg108/bfbbfffbbbffddddffddffffbbbfffbffbff99d9ffbfffff9999ffbfbbffbb",
  "bbff9d99ffb99bffdfddff99d9ff99bdffffffffdffdffdfdddg10/ddddffffdg12/dfdddffffdfddfddfd",
  "g12/dffddfffdfdddffddddfddffdfddddffffffdfddddbbbfbbf9999ddddddd99bf9dbbbfbfbfbbfb9999",
  "ffbf99d9f999b9ffffffbbbbfb9f9d9b9d9b9ddfdddd9999f99bdd99ffffff9f9d9db99999fbf999fddddd",
  "b9bffdffffffbfbbbbb9999fbf999bfbbbbbfbbbfbffffffbd99bbbf9b9dffddddbbbbfbb99d99ffffffbf",
  "b99dbbbbbff9b99fdddddfddffdfbbbfbfbfbbbf99f99fbfbfbf9999bffffbffbfbbff9dbfff99dfffdfdd",
  "dfb9b9ff999f9fffffff9f999ffffffffdf9f9fffffff9fffdfbfffffffffb99d9ffbffbff99d9f9bffbfb",
  "bffbfbfffffffbfbffffffff9dd9f9fdddfdffffffdfddff"]

/-- Packed bitset 1 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask1 : Nat := sunMask% [
  "f9fbfdg11/dfbffffffffbffffffffdfffffffbg23/b9ffdfffdffffddf9fffffbffbg14/9ffdg14/9ffdf",
  "ffffbffffffffbffffffffbg23/bff9ffffffffdffdfff9g17/dg17/dg35/9fffbfbg10/dffffbg13/bfff",
  "ffbg15/bddg16/dg22/b9dffffbg16/bbffffbffffffddg28/dffffffffdfffdfffffdg41/bfdfffffdfff",
  "dfffffdfdfffdffffdg11/dg112/bg41/bg174/d9g11/dg10/bg18/9ffffb9g16/bffffffdffffddfffffb",
  "g17/dfffbg24/bg16/bbfffffbg17/bffffbg33/bffddfffffffdfffdfdfffdg21/bddfffffffffbfffffb",
  "fffdfbg13/dfbfbfffbffddg10/ddg49/bffbffffbfbg13/bfbfffffffffbfbfbg21/bdbg22/bffffbfbg1",
  "0/bfffffbg10/bfffdffdffbfbffffffdffffbfbg19/dfff9fffffffdfffdf9g27/9g19/dfffff9fffffff",
  "ffdf9fffdf9fff9g11/dg33/bg23/bg12/bffffbg18/bg11/9ffffffdfffffffdg19/bfbfffffffffbffff",
  "fff9g11/bfffbg13/df9fffffdfffdg15/bg29/bfbfbg21/bfffbfbfffbbg20/bffbg124/bg29/bfffbg11",
  "/bfffffffbg15/bg17/bg20/dg12/dg52/dffffffdffffdg24/dg185/dg13/dg143/dg15/bfffffffffbff",
  "f9g13/bfffffffffbg13/bfbfdg16/"]

/-- Packed bitset 2 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask2 : Nat := sunMask% [
  "fbfbg15/bg25/bg23/bdg11/dg26/dffdg17/dg50/dg145/bdg40/b9fffffbg274/bg41/bg174/dg23/bg2",
  "3/bg17/bg40/bg24/bg16/bbg23/bffffbg36/dg40/bdg10/bfffffbfffffbg24/dg11/dg50/bffbffffbg",
  "15/bg13/bg23/bdg28/bg18/bg17/dffffbffffffdffffbg21/dg11/dfffff9g47/dfffffbg17/9g49/bg2",
  "3/bg12/bg23/bg11/9g34/bg11/bg23/bg71/bg29/bffffffbg20/bffbg154/bfffbg11/bfffffffbg15/b",
  "g104/dg236/dg232/"]

/-- Packed bitset 3 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask3 : Nat := sunMask% [
  "f9fbg15/bg25/bg23/bdg11/dffffffffbg17/dffdg17/dg59/dffffffdg75/bg12/dffffbg35/bfdg39/b",
  "fdg279/bg41/bg174/ddg11/dg10/bg18/dffffbdg16/bffffffdg33/bg24/bg16/bbfffffbg22/bg36/df",
  "fffffffdg31/bdg10/bfffffbfffdfbg13/dfffbfffbffdg11/dg50/bffbg20/bg37/bdg28/bg12/bfffff",
  "bg10/bffffffdffffbffffffdffffbg21/dfffdfffffffdfffdf9g27/dg19/dfffffbfffffffffdfdfffdf",
  "9g49/bg23/bg36/bg11/9g34/bg35/bg108/bg20/bffbg154/bfffbg11/bfffffffbg120/dffffffdffffd",
  "g210/dg13/dg232/"]

/-- Packed bitset 4 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask4 : Nat := sunMask% [
  "f9fbg15/bg17/dg31/bfffdg17/bg17/bffdg77/dg82/bg12/dffffbg35/bdg17/dg22/bbfffffbg16/bbf",
  "fffbffffffdg29/dffffffffdg53/dfffffdg20/dg124/bg41/bg174/dg23/bg23/bg17/bg40/bg24/bg16",
  "/bbfffffbg17/bffffbg36/dg40/bdg10/bfffffbfffffbg24/dg62/bffbffffbg15/bg37/bdg28/bg18/b",
  "g10/bffffffdffffbffffffdffffbg21/dg11/dfffff9g47/dfffffbg67/bg23/bg17/bg18/bg11/9g34/b",
  "g11/bg132/bg20/bffbg124/bg29/bfffbg11/bfffffffbg15/bg104/dg11/dg224/dg232/"]

/-- Packed bitset 5 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask5 : Nat := sunMask% [
  "fbfbg15/bg49/bg42/dg17/dg196/bdg17/dg22/bbfffffbg274/bg41/bg174/dg23/bg23/bg58/bg24/bg",
  "16/bbfffffbg22/bg36/dg40/bg11/bfffffbfffffbg24/dg62/bffbffffbg15/bg37/bdg28/bg18/bg10/",
  "bffffffdffffbffffffdg26/dg11/dfffff9g53/bg67/bg23/bg36/bg11/9g14/dg19/bg11/bg99/bg53/b",
  "ffbg124/bg29/bfffbg11/bfffffffbg15/bg17/bg86/dg11/dg224/dg173/bg23/bg34/"]

/-- Packed bitset 6 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask6 : Nat := sunMask% [
  "fdg14/dg20/dg32/dg11/dffdfffffdg17/9ffdg11/dff9ff9g23/bff9dg14/bfddffffbdfffffffdffddf",
  "f9g17/dfffbdffffffffdg23/dg19/bfbfffbfbfdffdffffbfdfffffffdfff9ffffbbg10/bffffbfdg39/b",
  "fdffdffdg15/bffffdfffffdffdg28/dffffffffdfffdffff9dffffbg36/bfddfbfffdffdffdffdfddffdf",
  "fdf9dg10/ddg109/dfbg33/dfffffffbg29/bfffffffffdg23/bg23/bffbg17/bg18/bffffbg18/bg22/d9",
  "g10/ddg10/bfffffbg12/bffdfb9g11/bffdf9ffffffdg139/9ffd9fffffffdffdg16/bbbffdffffffbd9f",
  "ffffdfbfbfbfffffffffbbffbfbfdfffffdfffbfffbdfdg11/ddg34/bg14/bffbffbg14/bffbg37/bdbg10",
  "/dg16/bbbg10/9bffffbffbfbfbfffbfffdfb9ffbfbffffffdffdg23/dfff9fffffffdfffdf9g18/dfffff",
  "fff9fddffffbg11/ddffffbdfffffdffdfddffdf9dff9g11/dg22/bg10/bg12/dg10/bg24/dg11/bg11/9g",
  "34/bfbfbdffffffbfffbfffbg11/bffdbg16/dbfbffdg49/bg20/bg14/bffbg17/bffbg146/bfffffffbff",
  "fbdg10/bdffffffbg10/dg17/dg59/dffffffffdffdg19/dfffdffdffffddffdfffffdffdg10/ddfffffbg",
  "13/dffddfffffffffbfbfffffffffbfbfdffb9fffffffffbfbffdfdfffdbffffdfddfddfffffff99g10/9d",
  "fffffdfffffffdg23/9dffffffffbfbfffbfffbfbfffffffffbg10/dffffffbfff9fff9g143/dg26/dg35/",
  "dff9ffdffdg12/"]

/-- Packed bitset 7 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask7 : Nat := sunMask% [
  "fdg14/dg53/dg11/dffffffffdg17/9ffdg17/dg23/bg20/dfffffbdfffffffdffddffdg17/dfffbdg52/b",
  "g12/dg40/bfdg39/bfdffdg23/dfffffdffdg28/dffffffffdfffdffffddg43/dffbfffdffdffdffdfddff",
  "dffdf9g11/dg112/bg41/bg29/bg33/bg23/bg20/bg65/ddg10/ddg10/bg24/dg16/bffffffdg142/ddfff",
  "ffffdffdg29/dg23/bg12/dfffffffbffdg11/ddg49/bffbg20/bg37/bg12/dg16/bg29/bffffffdffffbf",
  "fffffdg26/dfffdfffffffdfffdf9g18/dffffffffdfddg16/dfffffbdfffffdffdfffffff9dg14/dg33/b",
  "g23/bg36/bg11/9g34/bfffbdg30/bg16/dbffffdg85/bffbg17/bffbg146/bfffffffbfffbg11/bffffff",
  "fbg127/dffffffffdg20/dg146/dg41/dg10/dg174/dg41/dg15/"]

/-- Packed bitset 8 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask8 : Nat := sunMask% [
  "g16/dg20/dg32/dg11/dffffffffdg62/bg20/dg14/dffdfffdg88/dg18/dg63/bfdfffffdg29/dg37/dff",
  "fdffffddg46/bg12/dfdfffdffff9g11/ddg153/bg29/bg57/bg20/bg77/ddg10/bg24/dg23/dg172/bg18",
  "/dfbg14/bg12/dg10/dg47/bg17/bffbg14/bg53/dg53/dg11/dffdg39/dg65/dg23/dg33/bg12/dg10/bg",
  "36/bg11/9g34/bfffbg31/bg17/bg54/bg35/bg170/bfffffffbfffbg11/bfffffffbg97/dg35/dg23/dg1",
  "9/dffddg25/dffbg17/dg11/ddfdffffffff9g11/9dg91/dg147/dg84/"]

/-- Packed bitset 9 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask9 : Nat := sunMask% [
  "fdg14/dg53/dg11/dffffffffdg17/9ffdg11/dfffffbg23/bg20/dg14/dffdg25/bdg52/bfffffbffffff",
  "dg40/bg41/bg23/bg42/dffffffffdffffffff9fffffbg41/bg14/dffffffff9g122/dfbg41/bg29/bg33/",
  "bg23/bg20/bg23/bg41/dg11/dg11/bfffffbg35/9g146/dffdg29/bg20/bg14/bg20/bffdg47/bg20/bg1",
  "4/bg53/dg53/dg11/dffdg152/bg10/bg12/dg10/bg24/dg11/bg11/9g34/bg53/bg54/bg35/bg170/bfff",
  "ffffbfffbg11/bfffffffbg177/dffdg10/bg11/bfffdffbg17/dffffbffffffdffdffffffff9g11/9g38/",
  "9g11/bfffffffbg11/bg17/bfff9g232/"]

/-- Packed bitset 10 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask10 : Nat := sunMask% [
  "fdg14/dg20/dg32/dg11/dffdfffffdg17/bffdg41/bg26/bffffffffdg82/bfffffbffffffdffffbg30/b",
  "ffffbg41/bg23/bg42/dffffffffdffffffffdg44/dg17/dffffffffdg122/dfbg41/bg39/dg23/bg44/bg",
  "23/bg41/dg11/dg11/bg23/bg17/bg149/dg11/dg28/bg11/bg11/bbg16/bffffffdg11/dg50/bffbg17/b",
  "ffbg38/dg11/dg35/bg14/dffdffbffffffffdg26/dg11/dfffff9g47/dfffffbg11/dg55/bg12/dg10/bg",
  "36/bg11/9g34/bg11/bg41/bg90/bg20/bffbg154/bfffbg11/bfffffffbg120/dg11/dg23/dg200/dg232",
  "/"]

/-- Packed bitset 11 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask11 : Nat := sunMask% [
  "ddfffffdffffffffdffdg20/dg29/dffdffffdfffdfffffffddg16/9bfd9fffffffdfffdffbffbg19/bffd",
  "bf9bfdbfffffffbffffffffddfffffffdfffdf9ffdg14/9fffff9fffdffffdffdfffdfdfffdfffffffbfff",
  "bfdfffdfbff99fbffbbfbffbffbffbfffffddf9ffbg14/bfffbg10/99ffffbg41/bg59/bffffffdg68/dg2",
  "0/dg25/ddffff99ff9ffbffbfbffbbffbffdfbfffffbffbffbbfbffbfffffbdfdffbbg10/9ff9g14/dffdf",
  "f9df9g14/dg14/bffdfffffbff9ffddfdffffffffbffbffffffff9dfbffffffffdfffff9dg13/9ffbbffbf",
  "fbg17/bg16/bffbbg13/bffbffbfffffbg29/bffbfffdfddffdfffffdffdg13/bg11/bfffff9ffdg14/bdf",
  "ddf9g143/9fff9ffffdffdfffdf9fffffffffbfbffbffdffffffff9ffffffffbffbffbffbfffffdff9ffbf",
  "fffffffbff9ff9fffdfffffffdffdfffffffffbg46/bbfbffffffffbffffffbfbg32/9fffdfffffffdfffd",
  "g13/bfffbg13/99ffbfbbg10/bdffdffbffffdfffdffffffffdff9fffffff9ffffff9fddffbffffddffdf9",
  "9fffffbffffbffbfffbffdfbffbdffffdffffffffbffbffbdfdffddffffdfffdf9ff9g24/bg17/bg10/bff",
  "ffffffbfff9f9ffffffffbfffffbffbfffff9ffbffdfffdg11/9fffffffbfff9f99fbffffffffddffff9g1",
  "1/bffbffdfffffbffbff9bfdffbffbffbg23/9ffbffddg23/dffffdfffdf99g10/bfffbfdbffdg13/bbg11",
  "/dffdf99ffffdfffffdfffff99g127/bfffbffffddfffffdfffffbfffffffbffdbg10/d9fffffffbg15/9g",
  "10/dffdffd9g19/ddg31/dfffdffffdffdffdg18/dfffffffdfffffdffdffdfffdfffffffdffddfffffbff",
  "fffffdfffdfdfffdfffffbfbffbffdg14/9bfffffffbffbfffffddf9ffbffdfffdf9ff9ff9fff9fffffff9",
  "fff9ffff99ffbfdffffffdff9g13/bbffbffdffffb9ffbfbbffbfbfffffffffdfdg12/dffffffff9ff9g12",
  "8/dg11/bfffffbg10/dbffffbffbff99fbffbffbffbg12/bfbg15/dg16/"]

/-- Packed bitset 12 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask12 : Nat := sunMask% [
  "fdg71/dg17/dg17/bffdg11/dfffffbg59/dg59/bg22/bfffffbfffffddffffbg18/bg11/9ffffbg108/dg",
  "68/dg20/dg122/df9g41/dg27/dg35/bg109/ddg11/dg34/dg17/dg150/dg11/dg28/dg11/bfffffbfffff",
  "dfffffbg11/9ffffffdg68/bfbg15/bg38/dg11/dg17/bg32/dffdffbffffffffdg26/dffdffffffffdfff",
  "ff9g26/dg20/dfffffdg56/bg10/bg12/dg10/bg17/bffffffdg11/bg11/9g34/bg17/dg90/bg20/bg35/b",
  "g127/bfffffffffdfffffdg13/bfffbg11/9fffffffbg33/dg20/dg46/dg18/dg16/dg18/dg176/dg23/dg",
  "173/9g23/bg34/"]

/-- Packed bitset 13 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask13 : Nat := sunMask% [
  "fdg14/dg53/dffdffffffffdg26/bffdg11/dfffffbg59/dg29/dg11/dg40/bfffffbffffffdffffbg30/9",
  "ffffbg108/dg68/dg47/dg53/dg41/dfbg69/dfbg33/bg110/dg11/dg53/dg149/dg89/dg68/bg17/bg50/",
  "dg17/bg17/bffbg11/dffdffbffffffffdg11/bg32/bg110/bg10/bg12/dg10/bg24/dg11/bg11/9g50/bg",
  "37/bg54/bg20/bg17/bg17/bg143/dfffffbfffffffbfffbg11/9fffffffbg54/dg65/dg35/dg17/dfffff",
  "dg10/bg18/bg10/bffffffdffffbffffffdg11/9g11/9ffffbg15/9g17/bg11/bfffffffbfffffffffdg23",
  "/dg149/bg11/bg11/9g23/bg17/dg16/"]

/-- Packed bitset 14 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask14 : Nat := sunMask% [
  "fdfffffdg11/dg53/dffffdg30/bffdg17/bg47/dfffffffdfffdfdg35/dfffdfdfffdg13/dfffdg10/bg1",
  "1/bg42/9ffffbg108/dg115/ddfffff9ff9fffffbffffbg21/bfbfffffffffdfffffbg10/dffbg21/dfbg1",
  "4/dg17/dg36/dfbffffffffdfffffdg18/bfffffbg116/dg31/dg195/bg43/dg17/dfffdg20/bg47/bfbg1",
  "5/bfbg36/dfffffffdfffdg31/dbfffffbg11/dfffffbffffdfffdg11/9g14/bffdg11/dfdbg20/dg31/df",
  "ffffffffdfdffbg42/bg10/bg14/dffffffffbfffffbffffffffdg21/bg11/9ffffbffffffffddffffdg17",
  "/dg11/dbfffffffbg26/dfffffdg33/dfdbg35/bg14/dffbffffdg11/dg128/bfffffffffdfffffdg13/bg",
  "15/9fffffffbg15/9g38/dg35/dg29/dg35/dg29/bffffbg17/bg23/bg11/bffffffbg11/bfffffdg11/df",
  "f9g20/dffffffffbg17/dg14/dg11/9g170/9fbfffffbg15/bfbg32/"]

/-- Packed bitset 15 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask15 : Nat := sunMask% [
  "ddfffffdg65/dffffdg29/9bffdfffffffdfffdffbffbg25/bg29/dfffdg19/bg14/dffdfffdfdfffdg13/",
  "dfffdfffffffbffbffbg14/dg20/bg15/9ffffbg108/dg68/dg143/df9g29/bffdffffffffdffddfdfffff",
  "fffbffbfffffffffdg10/dg23/bbfffffbg52/bfffffbg48/dfffffdffdg50/dfdffdg143/9fffdg13/9g1",
  "1/bffbg11/dg11/bfffffbfffffdffdffbffffffffbff9ff9fffdfffffffdg12/bg46/bbfbffffffffbfff",
  "fffbg34/dfffdfffffffdfffdg38/bg17/bffffdg15/9g14/bfddg11/dffbg20/dg10/dffffffffbffbffb",
  "ffdffdfffffdfffffdff9g42/bg10/bg23/bffffffffbfffffdffbffdfffdg11/9fffffffbfff9g14/dg40",
  "/bfffffbg23/bg39/dffbg10/bg39/dfffffffdg11/9g128/bfffffffffdfffffdg13/bg15/9fffffffbg1",
  "5/9g70/dfffdfffffffdffdg18/dfffffffdfffffdffdffdfffdfffffffdfffdg125/dff9g20/dffffffff",
  "bfffffbg11/dg14/dg11/9g157/dg11/99g10/bg12/bfbg32/"]

/-- Packed bitset 16 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask16 : Nat := sunMask% [
  "d9f9ffffffffddfffffbg17/dg10/dbf9fffffffffbfbfffffdffddffffdffffffffdffd9g16/dbffdffff",
  "fffdfffdffbffbfffffbffffffffbffdg20/bg16/dg23/dg116/bdg17/9g26/bfffffbg17/bfbffffffdg2",
  "3/dfffffdffffffffdfffffdg47/dfffffdg20/dg122/df9g41/dfffdfdffffffffbg12/dg17/dg16/bbg5",
  "8/bbffffbfffffbg17/bfffbg11/bffdfddfffffffddffdg11/bfbfffbfffffbfffffff9fffffbg11/bfff",
  "ff9g29/bfffff9ff9dg11/dg11/bfffffff9fff9fffffff9ff9fffffbg12/dffffbffdfffffbfffff9g17/",
  "9fffdfffffffdfffdf9g17/9ffffffffdffffffffbffbfffffbfffffdff9ffbffffffffbffdff9fffdffff",
  "fffdg41/bfffbg13/bbfbffffffffbffffffbg34/dff9dfffffffdfffdg16/bbfd9ff9g16/bfffbfbfffdf",
  "fdffbfbffdfffdffff9fffdff9fffffffdfffffb9fddffffffffdffdfb9ffdfffffffbffbffbbffdg10/df",
  "fbbffffbbfbfffdfddffdg13/9g20/dg11/dfffffffffbg10/bffffffdg10/bfffffbffbfffffbfffff9ff",
  "bffdfffdg11/9fffffffbfff9g14/dg16/bffbg20/bbffffbbfffffffdg14/bffffffdg32/dff9g10/bfff",
  "bfbbffbffffffffbffffbbg11/dffdfddg10/dfffff99ff9fffffff9fff9g112/bfffffffffdfffffdg13/",
  "bfff9g11/9f9fffffbfffbg11/9g17/9g34/dg17/dfffdfffffffdffdg17/ddfffffffdfffdfdffdffdfff",
  "dfffffffdfffdg125/dffdg20/dg26/dfdg12/dffffffffdffdg140/dg28/99fbffffffffbg12/bfbfffff",
  "fff9ff9fffdg16/"]

/-- Packed bitset 17 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask17 : Nat := sunMask% [
  "dg47/dg23/dfffffdg11/dg17/dfffdg73/dg23/dg116/bdg17/9g89/dffffffffdg59/dg20/dg124/bg21",
  "3/dffdffffffffdg14/bg19/bg17/bfffffdg29/bfffffbffbg24/bg19/bffffffffbg17/bffffffffbfff",
  "ffbg17/dfffdg13/9g38/bg26/bfffff9fffdfffffffdg60/bfbg15/bg104/dfffffffdfffdg19/dfffffb",
  "dg11/dfffff9g13/bg21/bffffbbfbfffffffffdg13/bg20/dg21/bg10/bg23/bffffffffbffffffffbg18",
  "/9fffffffbfff9g34/bg21/bfffffbg29/dg235/bg29/bg15/bfffffffbg15/bg17/bg323/dg173/bg10/b",
  "g12/bg10/bffbg20/"]

/-- Packed bitset 18 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask18 : Nat := sunMask% [
  "fdg35/dg35/dg17/dg17/bffdg14/bffbg38/bg157/bg108/dffffffffdg53/dfffffdg20/dg124/9g41/d",
  "g173/ddg23/bg82/9g24/bg22/bg18/dffffbg36/dg40/dg11/bfffffbfffffdg17/dffffffdg68/bfbg15",
  "/bg37/9dg28/bg27/bfbfffdffdffbfbffffffdg26/dg11/dfffff9g17/bg17/bfffffbfffffdfffffdg56",
  "/bg10/bg17/bfffffbg17/bg18/9g11/9g34/bg27/bg101/bg35/bffbg124/bg29/bfffbg11/bf9fffffbg",
  "15/bg17/bg67/dg18/dg11/dffffdg18/dg200/dg143/dg29/9fbg21/bg13/9fffdg16/"]

/-- Packed bitset 19 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask19 : Nat := sunMask% [
  "ddg46/dg23/dfffffdg30/bffdfffffffdffffffbffbfffffbg32/bg16/dg140/bg45/bfffffbg17/bg38/",
  "dffffffffdfffffdg47/dfffffdg20/dg122/df9g41/dfffdfdffffffffbg12/dg34/bbg58/bbffffbg39/",
  "bffdfddfffffffddg58/dg35/9ffbg24/bg19/bffbfffffbg12/dg13/bfffff9g17/9fffdg13/9g26/dg11",
  "/bg11/dffdffbffffffffbfffff9fffdfffffffdg59/bbfbffffffffbffffffbg46/dg48/bg16/dg15/9ff",
  "fffffdffffff9fddffffffffdfffff9ffdg10/bg17/dffffffffbbfbfffffddffdg13/9g32/dfffffffffb",
  "g10/bg17/bfffffbffffffffbfffffdffbffdfffdg11/9fffffffbfff9g55/bfffffbbg22/bg42/9g47/df",
  "fdg19/9fff9g124/bfffffffffdfffffdg13/bg15/9fffffffbfffbg11/9g269/dg47/dg196/bbg10/bg12",
  "/bfbffffffffbffbg20/"]

/-- Packed bitset 20 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask20 : Nat := sunMask% [
  "ddfdffffffffddg23/dg10/dffdg20/dfffffdffffffffdg20/dbffdfffffffdffffffbffbfffffbg32/bg",
  "16/dg140/bg45/bfffffbg56/dffffffffdfffffdg53/dg145/9g41/dfffffdffffffffbg156/dfddfffff",
  "ffddg58/dg35/bffbg24/bg19/bffbfffffbg26/bg23/9fffdg13/9g26/dg11/bg26/bfffffdfffdffffff",
  "fdg59/bbfbffffffffbg53/dg23/ddffdg20/bg16/dg15/9fffffffdfffffb9fdfffffffffdfffff9g13/b",
  "g20/bbffffbbfbfffffffffdg13/9g20/dg11/dg20/bffffffdg10/bfffffbffbg14/bg18/9fffffffbfff",
  "9g34/bg20/bfffffbbg22/bg42/dg47/dffffddg10/dfffffffffdfffffffdg146/bg15/bfffffffbfffbg",
  "11/bg269/dg47/dg197/bg10/bg12/bg10/bg23/"]

/-- Packed bitset 21 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask21 : Nat := sunMask% [
  "f5f644f5fef5ffff44f5f66ffff766fffffff7fe67g15/644f5f666fffecffff6fdf5f644f7f7f7f5f644f",
  "ffedefff6c4f9f315fff6f5f5ff04f7f226g15/af7f9ff8cf1f20ff3f26ff5f22ef5fb0ffff2f5f1f244f1",
  "f2f4f1f204fffa9ffbf64ff3f200f1f6f1f5ff4ff1f200f3f222fffb00fdfe45f1f208f1f241f1f242f5f2",
  "22f5fa1ffffafdf3f2f2f1f6f0f1f220fffa9af3f60ffff311f1f6f1f7ff62f1f300f9f202fffa00ffffff",
  "f1f208fff311f5f64ffffffff7fa2ffff7f5f1fa40f1fff1f1f31ffffffff3f620f1f208f1f6f1f5ff20f3",
  "f388f5f666fffa00f9fff1f3f26af9fa89f1f240fdf232fffa0ffff2f5fffffff1f2f0f9fa88fffa9ef3f6",
  "00f7f644fff6f1f5fff1f3ff22f9fa8affff00fffa11f5f64cf1f201f1f240f5f222f5fa0ffff2f7f1f2c0",
  "f1f2fff1ff00fffffff3f6f0f1f2f0fff6f1fffff0f1f2f0f1f3f3g13/1f3f9f3f2f7f1f6f0f7fff3fffff",
  "ffff2f5f5f6f4f5f7f5f1f2f2fffafaf7fef4f9ff8ff1f6fff5ff4ffdfecff3f2fffffa0ffffa0ff1f28ff",
  "1f20ff1f24ff5f2fff5fa0ffff3fff3f26ff1f3fff1f20ffffa9ff7f64ff9f380f1f6f1f5ffc4f3f3b3f5f",
  "28afffffff1fa81f1f38af9f281fffffff5f2a2f5fb9ffff2f5f1f2c0fffffff1ff84fffabag115/1f71ff",
  "1f7f9f5ff39fffffff1f71bffff9bf1ff19f1f7f9f1fff9f9ffd9fff73bf5ff1ffff7fdf1f759f9fffdf1f",
  "f19g13/7f667f3f6f3ffffbg16/a2ffffffff3f22bfbfeabf3f263f7f223f7fa2ffff2f7f7ff67f3f2f3fb",
  "fafbfffabbfff623ffff48fffffffdff88f9ff88f5fff6ffff22fffffff9ff0cf1ff81f1ff40fdffaaf5ff",
  "0ffffff7fdffcff1fff1ffff00ffffbaf3ff19fff75dg10/81fff3f8fff302fffb00ffff45fffb88fff70f",
  "ffff40ffffeefffb0ffff3f5fff340fff3f1fff300fffb9afff701fffa01g10/33fffa23fffffffffbf1ff",
  "fe4ffffe09fffaf1fffa41fffa23fffa2ffffff5fffb51fffaf1fffa09fffafffffe01f9f228fffffffdff",
  "68f9f228f9faaafffa28f9fa2dfbf228f9f629f9fae9ffff2bfdfa2ffffffdfdf268f9faf8f9f228fffaba",
  "fffffff9fa88f1f7fff5ff88fffffff5f6fefffa88f1fad9fffffff1f399f1f2cdf5f6eef5fa8ffff2fdf1",
  "f2f8f1f6f8g15/6fcfffffffff7f3f5fff0f9fb88f9fe8afffa88f5fa81fffffff1f781f3fee2f7f3a6f5f",
  "abffff2f5fff6c4f1f2f0f1fa80fffabaf3f680f1ff22f1fef1fffffff5fe6ff1fa02fffb04f1fa01f1fa0",
  "8f9fa8bfffb40fdfbbbfdff0ffffaf5fffaf4f1faf0f5fe00fffbbafffffff5f646fdg17/5f647fffffff5",
  "fe45fdfeccfdf645f5f644f7f766f5ff4ffff6fff5f644f5f6f4fdfefcfffffef7f755f1f200f9f6f1f5ff",
  "00f1fa00f5f292fffa40fffffff1f208f1f201f1f244f5fa26f5fe4ffffbfff9fac8f1f2f8f3f200fffb9b",
  "f3ff04f1f200f3f6f1f5ff80f1f3f9f1f202fffa0ff1fe0ff1f208f3f223fff3f0f7f222f5fa0ffffffff1",
  "f248f1f6fff1f200fffbbbfffffff1f20ff5f6fff5ff0ff1f20ff7f6fffffa2ff3fa2ff1f20ff5f30ff5f6",
  "4ff5f22ffdfa0ffffefff3f27ff3f3fff9f28ffffa9ff3f73ffff300f1fff1f5ff00f9fb8ff1f34ffffb00",
  "f1fb11f1f30af1f301f1f342f5f3a2f5fb0ffff3f5f1f342f1f3f0f3f310fffffff7ff00"]

/-- Packed bitset 22 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask22 : Nat := sunMask% [
  "f5f644f5f6f5f7ff44f5f66ffff766fffffff7fe67g15/644f5f666fffecffff6f5f5f644f7f7f7f5f644f",
  "ffedefff644f1f315fff6f5f5ff04f7f226g15/af7f9ff8cf1f20ff3f26ff5f226f5fb0ffff2f5f1f244f1",
  "f2f4f1f204fffa9ff3f64ff3f200f1f6f1f5ff4ff1f200f3f222fffb00f5fe45f1f208f1f241f1f242f5f2",
  "22f5fa1ffffafdf3f2f2f1f6f0f1f220fffa9af3f60ffff311f1f6f1f7ff62f1f300f1f202fffa00ffffff",
  "f1f208fff311f5f64ffffffff7fa2ffff7f5f1f240f1fff1f1f31ffffffff3f620f1f200f1f6f1f5ff20f3",
  "f300f5f666fffa00f1fff1f3f26af9fa89f1f240f5f232fffa0ffff2f5fffffff1f2f0f9fa88fffa9ef3f6",
  "00f7f644fff6f1f5fff1f3ff22f9fa8affff00fffa11f5f64cf1f201f1f240f5f222f5fa0ffff2f7f1f240",
  "f1f2fff1ff00fffffff3f6f0f1f2f0fff6f1fffff0f1f2f0f1f3f3g13/1f3f9f3f2f7f1f6f0f7fff3fffff",
  "ffff2f5f5f6f4f5f7f5f1f2f2fffafaf7f6f4f9ff8ff1f6fff5ff4ffdfecff3f2fffffa0ffffa0ff1f20ff",
  "1f20ff1f24ff5f2fff5fa0ffff3fff3f26ff1f3fff1f20ffffa9ff7f64ff1f380f1f6f1f5ffc4f3f3b3f5f",
  "282fffffff1fa81f1f38af1f281fffffff5f2a2f5fb9ffff2f5f1f2c0fffffff1ff84fffabag115/1f71ff",
  "1f7f9f5ff39fffffff1f71bffff1bf1ff19f1f7f9f1f7f9f9ffd9fff73bf5ff1ffff7fdf1f759f9fffdf1f",
  "719g13/7f667f3f6f3ffffbg16/a2ffffffff3f22bfbfeabf3f263f7f223f7fa2ffff2f7f7ff67f3f2f3fb",
  "fafbfffabbfff623ffff40fffffffdff88f9ff88f5fff6ffff22fffffff1ff0cf1ff01f1ff40fdffaaf5ff",
  "0ffffff7fdffcff1fff1ffff00ffffbaf3ff19fff755g10/01fff3f0fff302fffb00ffff45fffb88fff70f",
  "ffff40ffffeefffb0ffff3f5fff340fff3f1fff300fffb9afff701fffa01g10/33fffa23fffffffffbf1ff",
  "fe4ffffe09fffaf1fffa41fffa23fffa2ffffff5fffb51fffaf1fffa09fffafffffe01f9f228fffffffdff",
  "68f9f228f9faaafffa28f9fa2dfbf228f9f629f9fae9ffff2bfdfa2ffffffdfdf268f9f2f8f9f228fffaba",
  "fffffff9fa88f1f7fff5ff88fffffff5f6fefffa88f1fad9fffffff1f399f1f2cdf5f6eef5fa8ffff2fdf1",
  "f2f8f1f6f8g15/6fcfffffffff7f3f5fff0f9fb88f9fe8afffa80f5fa81fffffff1f781f3f6e2f7f3a6f5f",
  "abffff2f5fff6c4f1f2f0f1f280fffabaf3f680f1ff22f1fef1fffffff5fe6ff1fa02fffb04f1fa01f1fa0",
  "8f9fa8bfffb40fdfbbbf5ff0ffffaf5fffaf4f1faf0f5fe00fffbbafffffff5f646fdg17/5f647fffffff5",
  "fe45fdfeccf5f645f5f644f7f766f5ff4ffff6fff5f644f5f6f4fdfefcfffffef7f755f1f200f1f6f1f5ff",
  "00f1f200f5f212fffa40fffffff1f208f1f201f1f244f5f226f5fe4ffff3fff9fac8f1f2f0f3f200fffb9b",
  "f3ff04f1f200f3f6f1f5ff00f1f3f1f1f202fffa0ff1fe0ff1f208f3f223fff3f0f7f222f5fa0ffffffff1",
  "f240f1f6fff1f200fffbbbfffffff1f20ff5f6fff5ff0ff1f20ff7f6fffffa2ff3fa2ff1f20ff5f30ff5f6",
  "4ff5f22ff5fa0ffff6fff3f27ff3f3fff1f20ffffa9ff3f73ffff300f1f7f1f5ff00f9fb8ff1f34ffffb00",
  "f1fb11f1f30af1f301f1f342f5f322f5fb0ffff3f5f1f342f1f3f0f3f310fffffff7ff00"]

/-- Packed bitset 23 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask23 : Nat := sunMask% [
  "fdfffdg11/dg43/dg15/dfffffdg40/bg26/bffbg14/dfbfffdg17/dfbfdg22/bffffffffdg19/bfffdfff",
  "ffffbbg14/dfbfffdg17/dfffdfdffbg16/bfdg13/dg25/bfdfffffdg15/bg13/dg23/dfdfbbffffffffdf",
  "ffdffffbdfffffffffbg15/dfbbdfffffffdfffffffbbg14/dfffdfdfbbg11/bdg13/dg35/dg17/dg23/dg",
  "19/bg13/dfffffdg21/bfdg59/df9ffbg20/bg14/bffbfbbffdg11/dfbfffdg19/bfff9fbg17/bbdg11/dg",
  "10/bg11/bfffffbffffbfdfffffffffbg13/dfffffdg133/dg23/bffbfffffbffdffbffffffdfbfffdg16/",
  "bffffffdfffffdfffffdfbg32/bg17/bg17/bg17/bg35/bg20/9g23/bg69/dg11/dg59/dfffffdg23/dg16",
  "/bfffffbg10/bg23/bg11/bbg23/bg11/bffbfbg33/bfffffbg25/bg17/bg36/bg16/bbg34/bbg146/bg23",
  "/bfffffffbfff9g11/9fffffffbfffdg23/dfbg67/dfdg17/dg23/dg15/df9fbbdfffffffdffbdfdfffdff",
  "ffbffffbfffffffffbfbfdf9fbfdfffbfffdg21/dfdfffffbfbbg11/bdfffffdg13/9g17/9ffbffbfbbdfb",
  "fbbffffbfffffbfffdfbbg20/9fbg138/bfffffbg11/bg17/bg36/dffffbg11/bf"]

/-- Packed bitset 24 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask24 : Nat := sunMask% [
  "g61/dg92/bg74/dg23/dg51/dg37/dg25/bfdfffffdg15/bg13/dg37/dfffdfffffdg37/dffffffffbg14/",
  "dfffdffffbg11/bdg13/dg35/dg17/dg85/bg87/bg20/bg78/dg10/bg24/dg23/dg172/bg12/dfbg20/bff",
  "ffffdfffffdg58/bg35/bg35/bg20/9g105/dg65/dg23/dg33/bg23/bg36/bg11/bg38/bg31/bg17/bg53/",
  "bbg34/bbg170/bfffffffbfffbg11/bfffffffbg157/dg19/dfffdffffbg20/dfffdfffffffdg23/dfffff",
  "fffbg11/bdg37/9g11/bfffffffbfffffffffdfbg21/dg213/dg18/"]

/-- Packed bitset 25 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask25 : Nat := sunMask% [
  "g124/bg29/bg94/bg11/bg107/bg23/bg60/bg10/bg35/bg191/bg108/bg124/bg186/bg107/bg311/bg10",
  "/bg23/bg11/bg24/bg137/bg16/bbg34/bg179/bg23/bg29/bg156/bg65/bg58/bbg10/bfffffbfffffbg2",
  "54/"]

/-- Packed bitset 26 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask26 : Nat := sunMask% [
  "g124/bg29/bg16/bg23/bg53/bg11/bg17/bg89/bg84/bg10/bg227/bg102/bfffffbg16/bg23/bfffffbg",
  "258/bfffffbfffffbg413/bg10/bg23/bg36/bg100/bg36/bg17/bg214/bg23/bg29/bg144/bg11/bg65/b",
  "g53/bffffbbffffbfffffbg174/bg17/bg59/bg13/"]

/-- Packed bitset 27 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask27 : Nat := sunMask% [
  "g154/bg124/bg47/bg41/bg84/bg71/bg11/bg112/bg41/bg108/bg311/bg107/bg71/bg239/bg10/bg23/",
  "bg36/bg11/bg88/bg54/bg214/bg23/bg186/bffffbg11/bg48/bg11/bg47/bfffffbffffbg266/"]

/-- Packed bitset 28 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask28 : Nat := sunMask% [
  "g17/dg41/dg17/dg46/bg29/bg47/bfffffbg34/bfffffbg11/bg35/bfffffffdfffbbg36/dfffbg17/bff",
  "fffffdg15/bfffffffdg29/dg16/bffffffdfffffffffbg23/bfdfffffffffbg37/dg125/dfffffffffbg1",
  "7/bg43/dg17/dg40/bfffffbg78/dfffbg31/dfffffffffbg13/dg166/bfffffbfffffbdg35/dg11/dg34/",
  "bg17/bg65/bg244/bbg10/bg23/bg11/bg11/bg12/bg40/bbfffffbfffffbg16/bg83/bg35/bg59/bbdfff",
  "fbffffbbfffffbdg11/dfffffffffbg13/dg15/bffffffbffffffdg27/bfffffbg11/bfffffbfffffbg23/",
  "bfffffbg79/dg29/dg17/dg16/bg11/bg65/bfffffbg24/dfffbfdfffbbg11/bffffbbg10/bfdfffbfffff",
  "bg54/bffffbg11/bffffffbffffbbffffbg11/bfffffbg11/bfffffbfffffbbfffffbg23/bg60/dg11/dff",
  "ffbg13/"]

/-- Packed bitset 29 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask29 : Nat := sunMask% [
  "g124/bg29/bg94/bg11/bg48/bg58/bg23/bg71/bg35/bg191/bg102/bfffffbg124/bg180/bfffffbffff",
  "fbg83/bg329/bg10/bg23/bg11/bg24/bg47/bfffffbg16/bg83/bg35/bg60/bg10/bbfffffbg22/bg29/b",
  "g47/bg23/bg29/bg156/bg65/bg53/bffffbbg10/bfffffbfffffbg254/"]

/-- Packed bitset 30 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask30 : Nat := sunMask% [
  "g17/dg41/dg17/dg46/bg29/bg47/bg102/dffffbg36/dg29/dg23/dg53/dg35/dg173/dg71/dg58/bffff",
  "fbg78/dg35/dg23/dg166/bfffffbffffffdg35/dg11/dg364/bg71/bg41/bfffffbfffffbg197/bg11/bf",
  "ffffbg234/dg29/dg34/bg11/bg65/bg41/bg17/bg101/bfffffbg47/bg29/bg60/dg11/dffffbg13/"]

/-- Packed bitset 31 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask31 : Nat := sunMask% [
  "g124/bg29/bg47/bfffffbg101/bg485/bfffffbg731/bg71/bg41/bg209/bg17/bg59/bg239/bg11/bg65",
  "/bfffffbg53/bg77/bg23/bfffffbg53/bg23/bg77/bg13/"]

/-- Packed bitset 32 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask32 : Nat := sunMask% [
  "g124/bg29/bg94/bg11/bg35/bg95/bg71/bg23/bg11/bg191/bg102/bg130/bg180/bg11/bg413/bg10/b",
  "g23/bg11/bg11/bg12/bg70/bg299/bg23/bg29/bg144/bg11/bg65/bg53/bffffbbg10/bfffffbfffffbg",
  "162/bg77/bg13/"]

/-- Packed bitset 33 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask33 : Nat := sunMask% [
  "fdfffffdffffffffeffdf7fffff7eg32/df7g15/dfffffff7fffff7g30/bg26/9ffbfffffeffffffffdfff",
  "ffdg11/9fffffdffffffffafffffbffbffefffffag11/effdf3bffff3effffbg11/beffffffffdfffffdf3",
  "fffdg13/3fffdg25/7g12/effdf3fffdf3eg16/7effffbg17/bfffffffffdfbeffdg19/7effff3effff7ff",
  "ffffeffff7fffff7effffbfffffffffbf3effbfbeffffbfffff7fffffbg15/bf7ffffffeffffffffbg29/d",
  "g17/dffeffdffeg14/dg11/dffeg11/eg22/7g11/3fffff3g17/bg41/7fffffbg15/9ffbff9f7ffffffeg2",
  "3/bfffffbff9ffeffdfffffdf7g15/bf7eg17/bffff7effffffff9ffffffffeffffffffdf3eg32/df3fffd",
  "fbfffffffff9f3g12/eg122/bffbff9g17/9ffbg11/bffffffff9fffffdg23/dfffff9g25/7effbf7g23/b",
  "fffffffffbf3eg10/bfffffbfffffbg12/eg23/eg17/bffffffffdg17/9ffbffffffffdg11/dg11/dffeff",
  "bg17/bg20/bffff3fffff7g17/bbg22/bg17/3g12/bg28/bbg10/bg12/ag10/bg11/bg11/bfffffbffffff",
  "ag11/effff3ag11/effff3bff9fbag14/bffeffffffffdfbg11/bg11/3fffffbg12/bg10/bag11/bg10/7f",
  "ffffbg23/bg11/bg11/3fffff7g129/9fffffdg11/dfffff9fbfffffbg15/9fffffffbfffdfbfffdg13/bg",
  "27/df7effdg19/7eg34/7fffdg11/df7fffff7g17/7fff9f7aff9f7ffffffbg10/7bg16/7affbg11/dffff",
  "fdg11/dffeff9ffffffffbfffffbfffffeff9f3fffbf7ffffffaffff7fffdf7eg14/9f3ag16/3fffffbfff",
  "ffffff9fffffbf7fffff7eg14/dffeg11/bff9fbg11/bffffffbff9fbaffdfbg11/bfffdg11/bfffffbfbf",
  "fffffefffffbffbfffffff3ag11/ag16/bffffffbffff3effffbg17/bg23/3bg11/ef"]

/-- Packed bitset 34 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask34 : Nat := sunMask% [
  "g124/bg29/bg47/bfffffbg11/bg22/bfffffbg11/bg17/bg71/bg113/bg23/bg179/bfffffbg17/bg102/",
  "bg130/bg180/bg11/bg412/bbg10/bg23/bg36/bg16/bbg16/bbg34/bg29/bg12/bg23/bg226/bfffffbg2",
  "3/bg162/bg11/bg11/bg65/bfffffbg10/bg41/bbg16/bg168/bg23/bg53/bg13/"]

/-- Packed bitset 35 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask35 : Nat := sunMask% [
  "g124/bg29/bg47/bfffffbg11/bg1313/bg209/bg419/bg11/bg83/bg53/bg77/bg23/bfffffbg53/bg11/",
  "bg35/bg53/bg13/"]

/-- Packed bitset 36 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask36 : Nat := sunMask% [
  "g21/7fffff7g35/7g23/7g126/eg22/3fffff7eg16/bg17/3g65/bffffffeg17/effffbg30/eg23/effffb",
  "g41/bg114/eg29/eg34/7g17/3g59/7fffffbg23/7g42/eg28/7eg22/7eg28/3eg304/7g35/3eg16/bg173",
  "/3fffff7g101/bg24/eg40/bg23/3g17/3fffffbg53/7fffffbg23/bg23/7g53/7fffff7g155/bg35/bg47",
  "/7eg22/7eg34/7g17/7fffff7g17/7fffff7effff7g35/7eg35/eg23/eg47/eg172/3eg40/beg46/3g12/e",
  "f"]

/-- Packed bitset 37 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask37 : Nat := sunMask% [
  "fdfffffdffffffffeffdg41/dg89/dffffffffeg14/dg11/bg14/effffffffbffefffffeg14/dfbfffffbe",
  "ffffbg11/bfffffffffdfffffdfbfffdg17/dg41/dfbfffdfbg23/bg33/dg26/eg11/eg11/eg20/bffeg50",
  "/bg50/efffffeg29/eg11/eg34/bfffffbg81/bfffffbg41/bffeg26/bffeg23/effffffff9ffffffffeff",
  "ffffffdfbeg32/dfbg15/bg251/bg25/bg12/eg10/bg75/dg17/9g11/dg11/dg14/eg46/bg65/bg41/bg11",
  "/bg12/eg10/bg36/eg11/effffbg17/bg35/bg29/bg53/bg23/bg159/9fffffdg17/9fbfffffbg23/bfffd",
  "fffffdg41/dffeg23/eg38/dg41/9ffeffdg38/eg14/dfffffdg14/effdg20/effffffffbg35/9g35/bg15",
  "2/eg28/beg59/ef"]

/-- Packed bitset 38 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask38 : Nat := sunMask% [
  "fdfffffdg11/dg41/dffffffffdg11/dg11/dg11/dff9fb9ffffffffdffdffffbbg20/9ffbffffb9ffbfbf",
  "ffdfbfffdffdffffbffffffdffdfbfffbfbbffffbfffbfffffbff9ffffffffdffdffdffdffbfffffffbfff",
  "fffdff9fb9ffffffffbfffffdfbfffdffdffffbfffffffffdg17/bff9ffffbfffdg11/dfbfffdg17/dfbg4",
  "5/dg20/dffbg14/9g26/bff9ffbg44/9ffbg17/dfffffbffbff9ff9g11/dffffffffdfb9ffbfbfffffffff",
  "dg17/dfbfff9ff9ffffffffbfffffdfbg17/bg21/dfbg29/bfffffffffdfffffdg17/bffbffbg41/bfbbg1",
  "0/bg23/bg11/bbg23/dg11/dg23/dg17/dg146/9ff9ff9g17/9ff9g20/9fffffbg11/dffdg14/dfffff9ff",
  "dg20/bg25/bg21/bfbg17/bg23/bbfffffbg17/dff9ff9ffdg17/bffbfffff9ffbfffffdfffffdffdg11/d",
  "g11/9fffffbffbff9fffffdg11/dg23/dffffbdfffffdg29/dffffbfffffbdffffbdg28/bbg10/bg12/9g1",
  "0/bfffffbg29/bbg11/9ffbfbfffffffffdfffffffbg21/bfffff9fffffffbfffffffffdg17/dfbg11/bg1",
  "5/bffffffffdg20/bffdg14/bg14/dg146/bfffff9g11/dfffff9fffffffbfffbg11/9fffffffbfffdg13/",
  "bg11/bg11/bfffffffffdffdg35/dffdffdffdffdg14/dffdg14/dfffffdg14/dff9fb9ffdffffffffdffd",
  "ffdffdff9ffffbg11/bdff9fb9ffffffffdffffffffdffffbffffffdffdfbfffbfb9fffff9ffbff9ffffbf",
  "ffbffffffffdff9fbg11/bfffbffdff9fb9ffbfbbffffbfffffffffdffdg11/dffdfffffdfb9ffffbbg122",
  "/9fffffdffdffffffff9ffdffffbfffbffdff9fb9g10/bfffdfffffdffdffffbfffffffffdfffffbfb9g11",
  "/df"]

/-- Packed bitset 39 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask39 : Nat := sunMask% [
  "fdg149/bg19/bfffdg17/dfbg33/dg31/bg17/bfffdg17/dg25/bg41/bg183/dg35/dg17/dg17/dfffffdg",
  "17/dfbg39/dfbg63/bg61/bg23/bg471/9g47/dg35/bg145/bg23/bfffffbg87/bg43/bg255/dfffffbfff",
  "ffffbfffbg11/9fffffffbg51/dg41/dfffffdg17/dg23/dg17/9fbg15/dg13/bg11/bfff9fbg33/dfffff",
  "bg11/bfffffffbg15/9g17/bfffff9fffffbfbfffffbfffffffffdg23/dg137/dg11/bg59/dg22/"]

/-- Packed bitset 40 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask40 : Nat := sunMask% [
  "g154/bg65/bg28/bg11/bbg16/bg47/bg365/bg414/bg233/bg191/bg10/bg23/bg36/bg16/bg53/bg29/b",
  "g269/bg23/bg29/bg131/bbg23/bffffbg11/bfffffbg41/bbg16/bg41/bbffffbfffffbg35/bbg229/"]

/-- Packed bitset 41 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask41 : Nat := sunMask% [
  "fdfffffdg11/dg41/dg98/dg17/dg32/bg20/dfffffdffbfffffffbfffffffff9fbdg14/dfbfffdg17/dg2",
  "5/bfffdg11/dfbg90/dffbg14/dg26/bffdg50/bg29/dffdg11/dffffffffdffdg14/dg26/dg14/dg19/bg",
  "63/dg23/bfffffbg41/bg74/dg11/dg41/dg260/bg116/dff9ffdffdg26/dg14/dg14/dg11/dffffffffbf",
  "fdg88/bg11/bg29/bg11/bg23/bfffffbg42/dffffbg17/bg21/bg13/bg29/bg11/bg24/dg23/dg29/dg15",
  "2/dg11/dfffff9fffffffbg15/9fffffffbfffdg37/bfffffffffdffdg62/dffdg35/dff9fbdffdfffffff",
  "fdg28/bdg14/dg20/dffdfbffffffdfffffdffbffdffffffffbffffffffdff9g20/dff9ffdffbg17/dffdg",
  "11/dg11/dg154/bg23/bg50/"]

/-- Packed bitset 42 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask42 : Nat := sunMask% [
  "fdfffffdg11/dg89/bffdg46/bdg10/bffffffdg16/bg15/bg17/dffdfffffdg10/bfffffffffdg19/bfff",
  "dfffffffbfffffffffdg20/dffffbg108/dffbg41/bffdg68/dg26/dg26/dg17/dg23/dfbg71/bffffffff",
  "fdg23/bfffffbg55/bg23/bg36/dg53/dg260/bg47/bfbg17/bg48/dff9ffdg29/dffbg11/dg14/dg11/df",
  "fffffffbffffffffdg11/dg23/dg11/dg29/dffffbffffffdg46/bg23/bfffffbg42/dffffbfffffffffdg",
  "35/9fffffffbg27/dfbg27/bffffffffdg23/dg14/bg14/dg164/dfffffbfffffffbg15/9fffffffbg17/b",
  "g33/dffdg35/dffdfffffdffdg14/dffdg14/dg20/dff9fbdg11/dffdffdg10/bg36/dffffbffffffdffdf",
  "bffffffdffffffffbffdffffffffbffffffffdff9g20/dffdfffffbg17/dffdg23/dg128/dfffffdg11/bg",
  "31/bfffffffffdfffffffbg32/"]

/-- Packed bitset 43 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask43 : Nat := sunMask% [
  "f9f1fff8ff6ff8f24ff8f04ff8f14ffff05ffff05ffcff4ffbf37ffaf2fffcf64fffffcffaf05ffaff4ffe",
  "f26ffff95ff8f04ff8ffcff80f4fff8f6ff80f6ffcef4ff89fcg14/8cfcff80f4fff0ffffa2f6fffaf4fff",
  "fffffecffffe2f7fff5f5ff84f4ffaafeffe226fff8f6ff8024ff8804ffa326fff885fff00fff9515ffc44",
  "fffa8ffff8034fffef4ffaf05ffa444ffc0f6ffffffff800fff8ff4ff8104ff88f6ff8024ff9915ffc564f",
  "f98fffff005ffa666ffc11cffa04g10/af4ffff05ffb4c4ffc006fff795ff9115ff80f4fff88cff88f6ffa",
  "f26fff88cff8104fffffffff005ff9404ff800cffe46fff8025fffafeffef45ffffffffc046ffffffff8f8",
  "cff88ffffc004ff88f6ff8424ff8824ff8104ffba27fff00dffc444ff8004ffaf2fffc4f4fffbf5ffaf85f",
  "fa444ffcf06fff595ff8044ff80f6ff9a8cfffaf6ffcf64ff8f04ff931ffffef5g14/e644ffa20fff8224f",
  "ffaf4ffaf0dffa744ffdf26ffff95ff8204ff82f4ffa226ffaaf7fff226g14/ee67fffffffff66effaf66f",
  "ff22fffa226fffbf6ffff37ffa666fff236fff7b7ffa226ffeefeffee66ffccf6ffcc64ffdd57ffcd44g10",
  "/45g16/dfffee6ffffef4ffef45ffec44fffc46fffdd5ffddf5ffccf4ff8f8eff89feff99bfff89ffff89f",
  "eff898ffffd9fff8d8effffffffa9cfff89aefffbfeffaf8ffffdceg14/898fff9bg112/901cff88f6ffff",
  "ffff9814ff851cff8815ffffffffa514ffccdcffa23fff8034fffaf4ffaf9dffa454fffffffff5d5ff821f",
  "ffffffff9144ffffffff9975ff9946ffd144ff9b45fff145ff9555ff9144ffb16fffb164fffbffffbf45ff",
  "fd4g10/5d5ff9144ff91f5fff805fffffffff825fff8f5fff907ffff27fff8fdfffffffffc45fffccffff8",
  "adfffaffffff45fffc45fff807fffff5fff905fff8f5fffbaefffffffff02fffff0efff11dfffa2ffff00d",
  "fff40cfff1fcfff81ffff02cfffafcffff0dfff77ffff80efff59dfff00cfff8fcfff12fffffffff802fff",
  "881fff930g10/44fffa6ffff911fffb11fffbf3ffffeffffaf0fffb55fffc98ffff5dffff00fff88fffff0",
  "0cff88ffff842cff880cff850cff888dfff00dff8f2cff9f1dffa00fff842cfffafcffaf0dffa45cffe00f",
  "ffffffffc08cff80fcff8f04ffaff6ffaf26ffaf0cff8f04ffcf45ffff45ffeff6ff8f04ffaf0fffcfe4ff",
  "fff7ffbf05ffaf44ffcfceffff95ff9f14ffcffcff8004ffc8f6fff0fcffcc44ff8104ff8f07ffff05ff84",
  "04ff89fcffa01fff8124ffffffffaf05ffe444fffffffffdddff8004ff8ff6ff8004ff98f6ff8224ff8804",
  "ff8104fffffffff025ffa494ff8005ffa00fff9135fffffdffaf27ffa645ffc20ffffd9dffc004ff81f4ff",
  "a626ffbfffffa226ffba26ffb337ffaa27ffffffffae26g14/a226fffff6ffaf2fffe66effeaaefff7ffff",
  "b3f7ffa2f6ff844fff88f7fff02dff9d15ff8105ff8805fff20dff8405ffaf67fffffffff2f5fffaf5ffbf",
  "0fffbdddfffffffff5ddffa007ff80f5fffffffffcfeffc477ff881effffffffa815fff115ff9517ff911d",
  "ffa0fffff236fffaf4ffafd5ffe65cffc016fff5d5ff8015ff80f4ff9115ff8ffeff8b34ff899cffffffff",
  "89b5fff115ffa7f6ffffffffa11fff81f4fffbf4ffaf15ffa776fff3f6g14/81f6f"]

/-- Packed bitset 44 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask44 : Nat := sunMask% [
  "f9f1fff8ff6ff8f24ff8f04ff8f14ffff05ffff05ffcff4ffbf37ffaf2fffcf64fffff4ffaf05ffaff4ffe",
  "f26ffff95ff8f04ff8ff4ff80f4fff8f6ff80f6ffcef4ff89fcg14/8cfcff80f4fff0ffffa2f6fffaf4fff",
  "fffffecffffe2f7fff5f5ff84f4ffaafeffa226fff8f6ff8024ff8804ffa326fff805fff00fff9515ffc44",
  "fffa8ffff8034fffef4ffaf05ffa444ffc0f6ffffffff800fff8ff4ff8104ff88f6ff8024ff9915ffc564f",
  "f98fffff005ffa666ff8114ffa04g10/af4ffff05ffb444ffc006fff795ff9115ff80f4fff88cff88f6ffa",
  "f26fff88cff8104fffffffff005ff9404ff8004ffe46fff8025fffaf6ffef45ffffffffc046ffffffff8f8",
  "cff88ffff8004ff88f6ff8424ff8824ff8104ffba27fff005ffc444ff8004ffaf2fffc4f4fffbf5ffaf05f",
  "fa444ffcf06fff595ff8044ff80f6ff9a8cfffaf6ffcf64ff8f04ff9317fffef5g14/e644ffa20fff8224f",
  "ffaf4ffaf05ffa744ffdf26fff795ff8204ff82f4ffa226ffaaf7fff226g14/ee67fffffffff666ffaf66f",
  "fb22fffa226fffbf6ffbf37ffa666fff236fff7b7ffa226ffeefeffee66ffccf6ffcc64ffdd57ffcd44g10",
  "/45g16/5fffee6ffffef4ffef45ffec44fffc46fffdd5ffddf5ffccf4ff8f8eff89feff99bfff89ffff89f",
  "eff898ffffd9fff8d8effffffffa9cfff89aefffbfeffaf8ffffdceg14/898fff9bg112/9014ff88f6ffff",
  "ffff9814ff8514ff8815ffffffffa514ffccdcffa23fff8034fffaf4ffaf9dffa454fffffffff5d5ff821f",
  "ffffffff9144ffffffff9175ff9946ff9144ff9b45fff145ff9555ff9144ffb16fffb164fffbffffbf45ff",
  "f54g10/5d5ff9144ff91f5fff805fffffffff825fff8f5fff907ffff27fff8f5fffffffffc45fffc4ffff8",
  "25fffaffffff45fffc45fff807fffff5fff905fff8f5fffbaefffffffff02fffff0efff11dfffa2ffff00d",
  "fff40cfff1fcfff01ffff02cfffafcffff0dfff77ffff00efff59dfff00cfff0fcfff12fffffffff802fff",
  "881fff930g10/44fffa6ffff911fffb11fffbf3ffffeffffaf0fffb55fffc98ffff5dffff00fff88fffff0",
  "0cff88ffff842cff880cff850cff888dfff00dff8f2cff9f1dffa00fff842cfffafcffaf0dffa45cffe00f",
  "ffffffffc00cff80fcff8f04ffaff6ffaf26ffaf04ff8f04ffcf45ffff45ffaff6ff8f04ffaf0fffcf64ff",
  "fff7ffbf05ffaf44ffcfceffff95ff9f14ffcff4ff8004ff88f6fff0f4ffcc44ff8104ff8f07ffff05ff84",
  "04ff89fcffa01fff8124ffffffffaf05ffe444fffffffffdddff8004ff8ff6ff8004ff98f6ff8224ff8804",
  "ff8104fffffffff025ffa414ff8005ffa00fff9135fffffdffaf27ffa645ffc20ffffd9dffc004ff81f4ff",
  "a626ffbfffffa226ffba26ffb337ffaa27ffffffffa626g14/a226fffff6ffaf2fffe666ffeaaefff7f7ff",
  "b3f7ffa2f6ff844fff88f7fff025ff9d15ff8105ff8805fff205ff8405ffaf67fffffffff2f5fffaf5ffbf",
  "0fffbdddfffffffff5d5ffa007ff80f5fffffffffcfeffc477ff8816ffffffffa815fff115ff9517ff9115",
  "ffa0fffff236fffaf4ffaf55ffe654ffc016fff5d5ff8015ff80f4ff9115ff8ffeff8334ff899cffffffff",
  "8935fff115ffa7f6ffffffffa11fff81f4fffbf4ffaf15ffa776fff3f6g14/81f6f"]

/-- Packed bitset 45 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask45 : Nat := sunMask% [
  "fdfdfffdg11/dfddg59/dg10/ddg11/dffbffdg20/bffdg23/dg17/dg26/bfffffbg17/dffdffbf9dg10/b",
  "fffffffff9f9fffdfdfffbg17/bg11/dg11/9f9fffbffdffffbfffdfffffdfffffdf9g29/9g33/dfffffff",
  "9g18/dffbg17/bffdg14/bfffffbffdg44/bg11/df9fffffffffdg11/9f9dffffbffffffdffdfffffbfbff",
  "fbfbg12/dffbfbfffbffdffdf9g15/bfffff9f9dffffffffdffdffff9dff9fdg23/ddffbfbfffffbffffff",
  "dffbfbfffbffdffdffffffffdffdfddffbffdffbfffffbg41/bg13/bg11/bfffbfffffffbg11/bg15/dfff",
  "ffdffdg23/dg29/dg16/dfffffddg14/9f9fff9fffffdfffff9g23/9f9g27/bfbg21/9fbfffbg133/bg23/",
  "bg11/bg17/bg33/dffdg11/dff9fffffdg26/dffbg17/bg20/dffffffffbffdg17/dg10/9g12/dg10/ddg2",
  "9/dffff9g11/ddg10/bg17/bfffffbdffffbg23/bfffffbg29/bdffffbdfffffdg14/dfffffff9fffdfdg1",
  "5/bfffff9f9fffffbfffffbfffffffffbfbfffbfffffdf9fffffdfffff9g15/9ffffffffdffffffff9f9df",
  "fdfbffffffdff9fbfffffffffbfbg12/dffbfbfffbfffffffbfffffffffdf9dffbg116/dffdffffffffdff",
  "dfddff9f9dffdfbffffffdffffffff9ffdffffbfffffbfffffffffbfbg17/ddffbf9dffbfffff9f9dffbg1",
  "1/9f9dffffbdg11/dffbf9fffbfbfffffbfffffbffffffdffffbfffbfffffdf9fffff9fffdf9dffbffdffb",
  "fbg15/bfbfffbfbfffffbg39/bfbg11/bfffffffffbfffffbfffffdfffff9ffffffffdff9g11/dffffffff",
  "dff9fffffbg20/dffffffffbg14/dg11/dg116/dfffffdg17/dfbg23/bg17/bg32/"]

/-- Packed bitset 46 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask46 : Nat := sunMask% [
  "fdfffffdg74/dg23/dffbffdg65/dg32/bg37/bg21/bg17/bg29/bfffffffbfffdg11/dfbg90/dg128/bg1",
  "4/dg10/bfffbfbg12/dffbffffffffdffffbg15/bfffffdfbg17/bdg52/bffffffdffdg20/dffbfffffbg4",
  "1/bg65/dfffffdffdg53/dg310/bg17/bg36/dg11/dff9g35/bg47/bffdg17/dg23/dg41/dffffbg23/bg1",
  "7/bg11/bg23/bfffffbg35/bffffffdg14/dfffffffbg27/9fbfffffbfffffbfffffffffbg11/dg13/bg15",
  "/bffffffffdg26/dg11/bg14/dffbg149/dg11/dfffffbfffffffbg15/9fffffffbg15/bfbg23/bfffffff",
  "ff9fbdg35/dffffffffbfbfffffbfffffbffffffdffffbfffffffffdfbg11/bfffbffdffbfbg15/bfbfffb",
  "fffffffbg39/bfbg11/bg15/bg20/dff9g20/dffdfffffbg20/dg152/dfffffdg19/bg23/bg17/bg32/"]

/-- Packed bitset 47 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask47 : Nat := sunMask% [
  "fdfffffdg11/dg89/bg50/dg50/bg23/bfbg11/bfffffffffbfbg27/bg25/bg11/bfffdg11/dfbg29/bg33",
  "/dg26/dffbg41/bffdg80/9fbdg11/dffdfffffffbfffffbg15/bfffffbffdg20/bg25/bg53/bfffffffff",
  "dg23/bfffffbg41/bg29/bg35/dg361/bg11/bg17/bg36/dg11/dffffffffdg26/dg41/dg11/dg17/dg23/",
  "dg11/dg29/dffffbg114/dg11/dg22/bg21/bfffff9fbfffffbfffffbfffffffffbg11/dfbg11/bg24/dg2",
  "3/dg182/dg11/dfffff9fbfffffbg15/9fffffffbfffffbfffffffffbfbg23/bfffffffff9fbdffbg19/bd",
  "g28/bfffffbg15/bfffffdfbfffffbfffffbfffbffdffbfbg69/bfbg11/bg27/bffffffffdff9g20/dff9f",
  "ffffbg29/bg14/dg154/bg23/bg17/bg32/"]

/-- Packed bitset 48 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask48 : Nat := sunMask% [
  "g136/dg299/dg106/dg23/ddg11/dg41/dg52/dg341/dg282/dg11/dg89/dg17/dg23/dg10/dg47/dg143/",
  "dg300/dg11/dfffffdffffddg70/ddg10/ddg17/dfffffdg11/dffffdg53/ddg131/dg23/dg65/dg217/"]

/-- Packed bitset 49 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask49 : Nat := sunMask% [
  "fdg80/dg23/dffbffdg20/bffdg98/bg35/bg17/bg23/bfffffbg116/dg23/dg107/dg26/bg17/bfffffff",
  "fdg20/bg29/dg47/bffffffffdg20/bffdffbg563/dg80/dg17/dg23/dg41/dg182/9g23/bg11/dg65/dg1",
  "1/bg47/bg116/dg11/dffdffdff9fffffdg17/9g23/bg23/bg11/9ffdg14/9ffdfffffdg11/dffffffffbg",
  "35/dg11/dfffffbfffffbg17/bfffffbg47/bg23/bg26/dff9g11/dffffffffdffdfffffbg274/"]

/-- Packed bitset 50 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask50 : Nat := sunMask% [
  "f9fdfff9ffeffbfffff9f7fffffdfffffdg23/7fffdf7eg14/bffeffff7effffdg24/eg17/dg17/cfffffc",
  "g47/dfffffeg20/bf7fffbf7g15/bg17/bf7fffffffffbg25/7g11/7cfffffefffffdffdf7dffdf7cg11/d",
  "ffff7efffffeffff7g18/dfffffeffdg13/7fffdffefffffeg17/dffff7eg14/bf7cffbffcffff7fffbf7d",
  "g11/dg10/7eg14/bfffffff5fffffffffbg13/7dg11/dffff7cffbfdcffff7ffffffcffffffffbfffffbff",
  "cg20/bg25/7fff9fdg29/dfff9g11/bfffffbfffffdf7fffffdfffff5fffbfffffbfffffbg37/7effbffef",
  "fff7fffbg17/bffeg17/efffffeffff7effdffefffffdffffffffdf7cg11/dg22/7g12/dfffffdffff7g21",
  "/dfdfff9fffffbfffff9g13/dfffffffff9fdg15/bg41/9g119/9g35/bf7cg10/7fff9ffcffffffffbffdf",
  "fbffcg16/7g11/5cffffffffbffdffffffffdf7g15/9f5dffffdcffff7ffffffcg11/dg16/dg12/dg17/dg",
  "10/5g12/dg10/ddg11/dg11/dg10/7g11/5ffffffdg28/ddg17/efffffcffffdg18/dg16/dg12/cg14/bg1",
  "1/9fdg15/bg13/dfffbf7fffffffffbg11/dg17/dfffffff5cg17/dffff7cffffdffffffdg16/5g18/dg10",
  "/7g11/dcffffffffbf7g15/bffdff9f5dffffdffffffdffffffff9ffdffffdfffdg11/bffffffffdffdfff",
  "ffffdfffff7fffdffdff9ffcffdffeg14/9f5cg14/bf7efffffeffff5fff9g14/dfffffcg16/7effdffeff",
  "9f5eff9ffeffffffffdfffffff5eg16/deg10/dfffbf7fffffffffbfffffbfffffff7fffffdfffffdfff9f",
  "ffffbf7effbg37/7eg14/bffeffffffffbffffffffefffffeg17/eff9fffffbffffffffdff9g20/dff9ffd",
  "ffbg14/dffffffffbfffffbffdg136/5dg11/dg23/dfffffeg10/dffffffcg11/dg29/ef"]

/-- Packed bitset 51 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask51 : Nat := sunMask% [
  "fdfffffdg11/df7g39/df7g23/7g66/dfffffdg76/7fffff7g35/7g35/7g11/7g15/df7g23/7g11/7g27/d",
  "g44/dg20/bffdffbffdg50/bfffffff7fffffffffbg14/dg11/dffff7dffbffdg20/bfffffbffdg20/bg25",
  "/7fffbg35/dg11/bg11/df7g11/7fffffffffbfffffbg41/bfffffff7g21/bg35/dffffffffdg10/7g12/d",
  "g290/9g35/bf7dg10/7fffdg17/bffdg29/dg11/dg35/dg53/dg17/dg10/7g12/dg11/dg34/7g11/7g60/d",
  "g53/dg14/bg11/9g17/bg19/7fffffffffbg61/7dg28/7g29/7g135/dg17/9g35/dg47/9f7fffbg19/7g35",
  "/7fffffffffbfffffbfffffff7g15/bfffffbf7g41/7g27/bg35/9fffffbffffffffdg23/dff9ffdg26/bf",
  "ffffbg152/dg23/dg67/"]

/-- Packed bitset 52 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask52 : Nat := sunMask% [
  "g10/eg10/7g41/7eg22/7eg29/eg35/cg53/dfffffeg22/7g41/7g48/dg23/dg101/dffff7g17/7ffffffd",
  "g10/7g23/7g48/dg16/7efffffcg29/cg112/7g66/efffffeg29/eg23/eg11/eg16/7cg53/dg286/7cg65/",
  "cg41/dfffffcg11/eg41/dg28/7g24/dg53/dg47/efffffcg166/7cg22/7dg58/7g12/cg142/7g83/7efff",
  "ffeg16/7eg34/7g23/7g23/7eg40/7eg17/eg17/efffffeg17/eg47/dg35/dg137/dg41/eg17/eg41/ef"]

/-- Packed bitset 53 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask53 : Nat := sunMask% [
  "g543/dg131/dg29/dg35/dfffffdg707/dg275/dg29/dg65/dg35/dfffffdg23/dg35/dg41/dg83/dg53/d",
  "g35/dg395/dg50/"]

/-- Packed bitset 54 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask54 : Nat := sunMask% [
  "g33/dg102/dg17/dfffffdg179/dg23/dg113/dg64/dg24/dg11/dfffffdg35/dg52/dg29/dg35/dfffffd",
  "g257/dg11/dg252/dg28/ddg11/dg34/ddg40/dg12/dg17/dg23/dg10/ddg46/dg257/dg23/dg41/dg120/",
  "dg22/ddg53/dg28/dg41/dg11/dg35/dfffffdg132/dg23/dfffffdg226/dg50/"]

/-- Packed bitset 55 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask55 : Nat := sunMask% [
  "g27/dfffffdg102/dg17/dfffffffffbg29/bg17/bg125/bfdg23/dfffffffffbffffffdg18/dfffffffff",
  "bg41/bfffffffdg17/dfffbg17/bfffffffdfffffffffbg49/dg11/dfffffdg17/dg34/ddfffbg30/dg29/",
  "dg35/dfffffdg22/bg41/bg11/bg78/dg17/dg35/dg46/bdfffffdfffffdg22/bg35/bg131/bg31/dfffbg",
  "11/bg13/dg41/dg16/dfffffdfffffddg77/dg23/dg10/ddg11/dg11/dg22/dg281/dg10/bg30/dffffbg2",
  "5/dffffddffffdffffffdg11/dffffdffffffdg11/dfffffdg10/dfffffddfffffdg15/bfdg10/ddffffdg",
  "11/ddfffbfdfffbg19/dfffffdg70/dg11/dg35/dfffffdg22/bg71/bg17/bg19/dfffffdfffffdg11/dff",
  "fffdg17/dg41/dg21/bg11/bdfffffddffffdffffbddg15/bg13/dfffbffffffdffffffdg47/dg35/dg31/"]

/-- Packed bitset 56 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask56 : Nat := sunMask% [
  "g33/dg102/dg203/dg23/dg35/dg107/dg59/dg11/dg23/dg70/dg29/dg299/dg11/dg252/dg41/dg107/d",
  "g23/dg10/dg12/dg11/dg22/dg281/dg41/dg132/dg10/ddffffdg42/dfffffdg70/dg11/dg41/dg132/dg",
  "23/dg65/dg217/"]

/-- Packed bitset 57 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask57 : Nat := sunMask% [
  "g27/dfffffdg605/dg35/dg29/dg35/dfffffdg593/dg113/dg47/dg281/dg41/dg35/dfffffdg23/dg35/",
  "dg41/dg125/dg11/dg35/dfffffdg257/dg17/dg41/dg122/"]

/-- Packed bitset 58 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask58 : Nat := sunMask% [
  "g27/dfffffdg130/bg47/bg125/bg35/bg77/bg29/bg17/bg138/dffffbg30/dg29/dg41/dg22/bg41/bg1",
  "1/bg179/bffffffdfffffdg22/bg35/bg131/bg35/bg11/bg72/dfffffdfffffdg113/dg47/dg281/dg10/",
  "bg30/dffffbg30/dfffffdg65/dg35/dg17/dg107/dg11/dg41/dg22/bg89/bg144/dfffffdg11/dg164/"]

/-- Packed bitset 59 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask59 : Nat := sunMask% [
  "g27/dfffffdg102/dg227/dg35/dg59/dg47/dg59/dg11/dg58/dg35/dg29/dg215/dg83/dfffffdfffffd",
  "g252/dg41/dg16/dfffffdg84/dg23/dg10/dg24/dg22/dg456/dg10/ddffffdg42/dfffffdg70/dg53/dg",
  "132/dg23/dg65/dg34/dfffffddg10/dg30/dg17/dg47/dg35/dg31/"]

/-- Packed bitset 60 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask60 : Nat := sunMask% [
  "f9fdg15/bfffffdfddffffdfffffffffdg29/bfffffbffdg14/9ffdfffffdfffffdg21/bfdg21/bfffffbg",
  "29/bg40/bg35/bg17/bg23/bg11/bfddg14/bbddg17/dfffffffffbdfffbbg18/ddffbffffffbdffffffff",
  "fbfddffbbfffffbfdg15/bfffffbfdg20/bg12/bg13/dfffffffffbg24/dg23/ddffbffffffffdg14/bg17",
  "/bfffffbffdg14/bfdfffbbg28/dfdg29/dg15/bfffffbffdg20/bbfdffbbg53/bfffffbfffffbg10/bg49",
  "/dg17/dg17/dg17/dg11/dg21/bg17/dbfffffbffffbfdfffffdfffdfdg16/bfffffbffffffdg21/dfffff",
  "fbg113/bddg15/bfdffffdfffffdg11/dg10/bfffffbfffffbg13/dg26/dffdg20/dfffffdg44/dg29/dg1",
  "7/dg23/dg10/dfffffdg17/ddg10/dg11/dg10/bg53/bfffffbfffffbg17/bg46/dg23/9g79/dg17/dg11/",
  "dfffffdg29/dg11/dffffbg113/bg13/dffdfddffdbddff9fdg15/9g23/bfddfffffdg14/9ffdffffffff9",
  "bddg11/dff9bfdffdbfdg11/dffffdfffbbffffbbdffffbg16/bffffffbdfffffffffdfddffbg23/bfffff",
  "fbg46/bg12/bg10/bg11/dg14/dff9g11/9ffffffffdffdg35/bg23/bffdg148/ddg16/dg17/ddg31/"]

/-- Packed bitset 61 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask61 : Nat := sunMask% [
  "g27/dg84/dg23/dg238/dg35/dg11/dg12/dg23/dg161/dg52/dg227/dg47/dg59/dg390/dg17/dg23/dg1",
  "0/dg35/dg11/dg456/dffffdfffffdg108/dg11/dffffdg41/dg11/dg132/dg23/dg214/dg68/"]

/-- Packed bitset 62 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask62 : Nat := sunMask% [
  "g27/dfffffdg48/dg17/dfffffdg29/dg227/dg10/dg84/dg107/dg11/dg41/dg52/dg29/dg24/dg23/dg2",
  "50/dfffffdfffffdg384/dg17/dg23/dg10/dg47/dg263/dg17/dg41/dg132/dfffffdffffddffffdg119/",
  "dg11/dg41/dg132/dg23/dg65/dg148/dg17/dg50/"]

/-- Packed bitset 63 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask63 : Nat := sunMask% [
  "g27/dg108/dg227/dg10/dg24/dg59/dg47/dg59/dg11/dg94/dg29/dg197/dg107/dg258/dg149/dg23/d",
  "g10/dg24/dg22/dg456/dg10/ddg47/dfffffdg70/dg53/dg132/dg23/dg65/dg148/ddg16/dg18/dg31/"]

/-- Packed bitset 64 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask64 : Nat := sunMask% [
  "g27/dg15/dg92/dg98/bg35/bg17/bg84/bffffbbg18/dfffbffffffbdg11/dfffbbg23/bfffffbfdg20/b",
  "g12/bg13/dg62/bg23/bg48/bg30/dg159/bg67/dg35/dg11/dg39/dffffffbg12/dg22/bfffffbffffffd",
  "g160/bg24/dg10/bg11/bg70/dg44/dg29/dg17/dg23/dg46/dg11/dg64/bfffffbg23/bg70/9g162/bg12",
  "7/dffdg11/9g41/bffdg20/bg29/bbg24/dfffbbg28/bffffffbdg11/dfffbg90/bg37/dffdg11/dffffff",
  "ffdffdg211/ddg34/ddg31/"]

/-- Packed bitset 65 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask65 : Nat := sunMask% [
  "ddfdddfdddddg12/dffdddffffffdfffdfddfdg20/dffdfddffddddddfdddffddfffffffdfddfddddfdd9b",
  "9f99ff9fbbdfdfddbbbfbbdf9f99bbffbfdfdfdddffffdbfbffdffffffffbfbb9bbfdf9bdf9fdfffdfffbf",
  "99ffffff9b9fb9bbfffbfffffff999f9dddfdd999d99dfdffdf9f999dfddddddfdfd99b9fdbbbfbbffffff",
  "ddfdfd9bdf99dddffdbfbfbbg12/99bf99ff99f9g11/dfb9df9ffbffbg15/dfdfbb9fffbbffbffbffbfbbb",
  "fbfbddf9ffdffdffb9fdffffffffb9f9fbbff999b9d9f9f9d9ddfffd99bdf9dfb9d9g12/ddfffd99f9fdff",
  "ffffbfbbfbb9f9dbdffdddddfffd9fb9ddffffff99b9f99dbff99df99bff99bbdddfdf999d9bdf999b99fb",
  "bfdffdfffffdff9ff9ffbbbbfbbfbbfb99b9dbbbfbbbdddfdf9ff99bffffffddddfff99f9f99f9b9f999b9",
  "ffffff99fdbbdf99b9f9f9b9ffffffddfdfd99f9fdbbbbbbbffbbff9fbf9bbf9b9dddffd9fbff9g12/999f",
  "b9b9b99ff9b99fffffffb9ff9fffffdffbf99ffffffffdfdfff9bdffbbbbbfbfbbbfbbb9dfbbf99ffdffdf",
  "ffb99fffffffb9fdbff9bf9ffffffffddddddddfddfdfddddfddddddfddddffdfdg25/dfddddfddddg25/d",
  "dfdd9999f9f99b99dddfddbfbfbfdf99999ffd99dfddddddfdfd9bbffdbbbbbbbfbfbf9db9d9bbdd99dddf",
  "ddbfbbbbffffff999bb9dd9f999fb999fffb99ffdfdd9fbd99df99999ff9f9fffffffffdfddffdfdffbbbb",
  "bfbbbbdfb9d99fd9ffdfdfdd9fb9d9ffffff9f9ff9dfdffdf999b9f999b9ddfffd9d9db9df9fb9ddfdffdf",
  "ddfdddfdfdffffffbbbbbbbfbbbb9fb9fb9bd9b9fddffd9fb9b9ffffff99b9b9dddffd999f99ffffffdddf",
  "dd999fb9dfffdd99ff9bdfdfddffffff99bfffbbbfbfbfbfbbffffff9bdf99dddg15/bbbfbb999f999ffdb",
  "9fff9f9ffffdd9fff99dff9b9bff999dfffdddffdfddffdfdbffbbbbffbbb9ffbd9dffddddfffdddff9f9f",
  "ffffffff9b9ffffff999b99f99f99ddffdd99bfbbdf9b9999fb99dfdfddddffff99bbfdbbbbbbbfbbfb99f",
  "bd99bdb9bddffdd9fbf99ffffff999bb9999f999fd999f9f99ddddfdd99fdd9dfd9bf99f999dfdddddffdf",
  "dffffffbbfbbbbffbfbddffdd9bd9d9ddffdd9fff99ffffff9bd9b9f9df99fffffffb9f9fdfdfdf999f9bd",
  "fffdf99ff9bffdffffdfffff9bg16/dffdfffffffdfdfdfbfffbbfffffffbbfbb9b9f9bddfdddf9f99dfff",
  "fdf99fd99dffdfd99f99fdffdddddfdfdbbfbffbbfbbbbffbbb99fffb9bfffddfffdd9ff999ffffff99f9f",
  "9d9ff9dd99999fd999ffddfddfddddddfd999d9f999dfddddffffffd9bffdfbbbbbffbbbbdfb9d9dbdd99f",
  "fffffdfb99dffffffd999b9dddfddddddfdf9b999fffffff99d99df9b9999ff99dfdfddddfdfd99b9fdbbb",
  "bbbbfbbbb9bb9d99fd9b9dddfdd9fb9b9ffffff9d99bb999f99bffbbbg12/bfbfbbffbfbfbffbbbg12/bfb",
  "fffffbbbfbfbbbfffbbfbbffbbfffffffbfbbbbffffffbfbbbbbfffbbdfffddfdffdddfffdd99ff99dffff",
  "f99ff9bdfffdfddfffdbbffffbbffbbbfffbbd9ffd99bff99ddffddbfffbfffffff99ffbd99ff9bg108/df",
  "f999fbbfbbdddfdd999d99ffffff9df999dfddddddfdfd99bffdbbbbbbbfbfbb99b9dd9bd999ffdfdd9fb9",
  "99ffffff9999bdbbbfbb"]

/-- Packed bitset 66 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask66 : Nat := sunMask% [
  "ddg64/dfffffdfffffddfffffffdffffffffdffdfffffffffbff9g14/bffbfffffbg38/bg10/dg18/bg121",
  "/bg45/bfffffbg11/bfffffbg25/bg11/bdffffffffdfffffdg31/9g11/bfffdffdg16/bg128/bdfbg27/d",
  "fbg11/dfffdfdffbffbffbg18/dffffbg23/b9ff9g13/bdff9ffffffffbg17/dffffbbffffbfffffbbffff",
  "ffffbffdffdg13/b9ffffffffbg13/ddffdg13/dffdg33/dffffdg35/9ffbffffffffdfffdg11/bf9g17/9",
  "fffffbffbffffffff9fffdfffffbfffffdfbg11/9ffbffdfffbf9ffb9g11/df9fff9fffffff9ff9g11/dg1",
  "1/bffbfffffffffdffffbg20/9fffffdffffffbfbbfffffffdfffff9g14/dffdffdfffffdffffffffbbfbf",
  "fffffff9fffffdg11/dg35/ddg22/dfffdg14/bg20/bfddg17/bffffdfffffbg15/dfffffdg10/bffffffd",
  "g10/dffbfffffbffbff9fffdfdfffffdfffffdff9g11/9ffffffffd9fbbfffffffddffffffffbfffffffdd",
  "fbffdfffdfffffffd9fbfffbfbfffffffffbfffffbfbbfddffdg23/9fbffb9g11/dg13/b9f9fffffddg13/",
  "bffbffbffbfffdffdffbfbfffdffdfbg12/bf9ffffff9g19/99ffdg26/bg17/dffdfffffffdg18/bffff9f",
  "ff9g142/bg15/bfffffffbfffffbfffffffffbffbg20/bfbg134/bfffbfffffffbffbg14/bg11/bffbg11/",
  "bbfffffffbffbffffffffbffbffbfffbfffffdg11/dff9ff9ffffffff9ffffffffdffffffffbfffffbg11/",
  "9g11/dg17/9g130/ddfffffdg10/ddfdffdffdfffffffff9fffffffbffffffffbbfffffbfbffffffff9ff9",
  "ffffffff99f9ffbfffff"]

/-- Packed bitset 67 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask67 : Nat := sunMask% [
  "g112/9g17/bfffffbg49/dg140/bg45/bfffffbg11/bg44/dffffffffdfffffdg196/bdfbg41/dfffdfdff",
  "bfffffbg18/dg28/bbffbg13/bfffbffffffffbg22/bbffffbfffffbg39/bg13/ddffdg55/dg35/9ffbg12",
  "/dg11/bg19/9g35/bg11/bffbffdfffffdfffdg11/dfdfffdg22/dg56/dffffffbfbbg49/bbg10/bg53/dg",
  "27/dg37/ddg22/dfffffbg15/dfffffdg10/bffffffdg13/bg15/dfffffffdfffffdff9g11/9ffffffffd9",
  "ffbfffffffddg26/dffffffff9fffffbg11/bg10/ddffdg23/9g31/bbfbg20/bfffffbg18/dffffbg14/9g",
  "27/dg47/dg10/dg23/dg162/bg23/bg266/dffdg20/dg26/dg11/dg185/bg16/bbfffffbg10/bg14/bffbf",
  "ffff"]

/-- Packed bitset 68 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask68 : Nat := sunMask% [
  "ddg70/dfffffddfffffffdg21/bff9g14/bffbfffffbg38/bg10/dg140/bg45/bfffffbg11/bfffffbg25/",
  "bg12/dffffffffdfffffdg47/dg149/dfbg41/dfffdfdffbfffffbg18/dg28/bbg16/bg41/bfffffbg53/d",
  "dffdg50/dffffdg35/9ffbg12/dg11/bg19/9g17/bfffdfffffbfffffffbg11/9ffbffdfffff9fffdg11/d",
  "fdfffdg22/dg29/bg20/9fffffdffffffbfbbg49/bbg10/bg53/dg65/ddg22/dg21/dfffffdg17/dg10/df",
  "fbfffffbffbffbfffdfdg11/dff9g11/9fffffffff9fbbg17/bg17/dffffffff9fbfffbg11/bfffffffbbf",
  "ddffdg23/9g55/bfffffbg18/dffffbg14/9g26/ddg47/dffdfffffffdg23/dfffdg158/bg23/bg254/dg1",
  "1/dff9g20/dffffffffbfffffbg11/9g11/dg185/9g23/bfbg20/9ff9ffffffff"]

/-- Packed bitset 69 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask69 : Nat := sunMask% [
  "g112/9g23/bg190/bg51/bg11/bfffffbg25/bg12/dg212/dfbg45/dfdg27/dg29/bg29/bg35/bg29/bg23",
  "/dffdg50/dg43/bg12/dg11/bg47/bfffffdg16/bffffffbfffff9g17/dg22/dg24/dffffbg35/bbg40/dg",
  "102/dg38/dg44/dfffffdg17/dg10/dg18/dg16/9g11/9fffffffffbg11/dg17/dg17/9fffffbg11/bffff",
  "fbfffffdg31/b9g35/dg22/bfffdffdffbfbfffdffdg44/9ffdg26/bg17/dg29/bffffffff9g206/bg140/",
  "bg40/bg11/bg11/bg18/bfffffdg11/dffdff9ffffffffdffffffffdg26/dg29/dg131/dg83/dfdfffffff",
  "f"]

/-- Packed bitset 70 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask70 : Nat := sunMask% [
  "g112/dg214/bg51/bg11/bg31/bg11/bdg46/9g164/bffbg56/bg23/bg23/bg17/bg41/bfffffbg29/bg24",
  "/dffdg50/dg40/bffbg12/dg31/9g35/bg11/9ffbffdfffffdfffdg11/dfdg26/dg24/dg25/dfffffdffff",
  "ffbfbg14/dg26/dfffffffffbg10/bfffffdg11/dg36/dg26/dg38/dg17/bg10/bg15/dg23/dg10/dg18/d",
  "fdg11/dff9g11/9ffffffffdbg11/dg26/dffffffff9fffffbg11/bg10/ddffdg23/dg61/bffbg11/bffff",
  "ffffbg42/dg47/dg10/dg23/dfffdg206/bg230/dg11/dffdg20/dg26/dg29/dg226/"]

/-- Packed bitset 71 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask71 : Nat := sunMask% [
  "ddfdfffdg16/dffddg14/dg22/dfffffdfffffdfffdfdfffdg19/9bff9g13/bbffbfdfff9fbfffffffffdf",
  "ffffffbg17/9bffdfffffffdfffdfffff9fffffff9bffffbg17/ddffdfdfffdfdffffffdfbffdffddffdfd",
  "ff99f9ffbbg10/ddffffdbffbfdfffffbfffbg13/9fff9ffffbg63/bg31/bg12/dg23/dg59/dg19/9ffbff",
  "ffffbfdfffdfdffddfdff99fbffbffdffdffffffffbffbffbffbffffffff9fffdffffbbfdfffdffff99fff",
  "ffffdffdffffffff9df9bg13/9dfdbfdffdbg20/dfdffbffbffbffbg11/bbfdfffff9g17/9fffbfbbfffff",
  "bg25/bg15/bfffffffbffbffbfffbfffffffbg20/bbg17/dffffddffdg50/dffdfdg35/9ff9ffffffbfdff",
  "fdg11/9fbfffffdfffdffffdff9fffffbffbffffffff9fffdfffffbfdfffdfbfffbfffffff9ffbffdfff9g",
  "110/bfbbffbg10/9fffbfdg11/dg18/bfbffffffff9fffffdbfbbg31/99ffdfffffffdfffdf9dffbfdfffd",
  "fbfffffdfffdfffffff9fffffbbg22/dg17/bbffff9fffdffffdg12/df9fffffdff9g12/dg10/dffffffff",
  "bffbff9fffdfdfffffffffdfdff9g11/9fffffffff9fbbffdg14/bfdffbdffdfbffdfffdffdffff99ffffb",
  "bfbffbffbffbbffffdbffbfdfffdg19/9fff9f9ffbffffffffddffff99fdg14/dffdg14/bffbffbffbfffd",
  "ffffdbfbffffffff9g12/bf9g15/bffffdfffdf99ffdfdfffdfbdg11/dfffffdg17/dffdfffffffdg18/bg",
  "121/99ffdffbffdffdffdfddffff9dffdfbfffffddffffffff9fffffffbfffffbfffffffffbffbg20/9f9g",
  "11/dg17/d9fffffffbfffffdfffdffffdffbffbffbffbffbffbff9fffdffffbbfdfffdf9ff9ffffffff9ff",
  "9ff9fff9ffffbbg13/bfffbfffffbfbffbg26/bg14/bffffffffbffbbfffffffbffbffbfffbfffffdffdff",
  "ffffffdfb9g10/bdffffffffdffdfffffbffffbbg11/9g28/b9ffffbfffbg116/bffffddg16/bdfbffdffd",
  "ffffffff99ffffbffbffbfffff99fffffbfbg20/99ffffbfffff"]

/-- Packed bitset 72 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask72 : Nat := sunMask% [
  "ddfffffdg64/dfffffdg30/bff9g13/bbffbfffffbfbfffffffffdg26/bg10/dfffdg19/bg116/bg63/bg4",
  "4/dg113/bfdfffffdfffdfffffffbffbg14/bffbffbffbg18/bg10/9ffffffffdg11/9dfbg14/dg30/dfdf",
  "fbffbffbffbg20/dg23/bbfffffbg52/bffffffbg47/dffffddffdg50/dffffdg35/9ffbg12/dg11/bffff",
  "fffdfffdfffffff9g17/bfffdfffffbfffffdfbg11/9ffbffdfff9g116/bg47/bfbffffffffbffffffbffb",
  "g43/dg42/bg22/dg23/dg21/dg23/dg10/dffffffffbffbffbfffdfdg11/dff9g11/9fffffffffdfbbg17/",
  "bg10/bg15/dfffffffbffbfffffbfffffdfffbfdfffdg19/bfff9fbffbfffffffffdg40/bffbffbffffffd",
  "g31/9g26/99g10/bg36/dffdfffffffdg150/dfffffdg13/bg15/9fffffffbfffffbfffffffffbg25/9g13",
  "4/bfffbfffffffbffbg26/bg14/bffffffffbffbffffffffbffbffbfffbfffffdg11/dff9g20/dffffffff",
  "bfffffbg11/9g184/dg12/dfffffffbffbg14/bg20/9g11/"]

/-- Packed bitset 73 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask73 : Nat := sunMask% [
  "fdfffffdg101/bffdg25/bg17/bg18/bffdg25/bfffffbg18/dffdg23/dffffdfff9f9ffbbg11/dfffffbg",
  "28/bfffdffffbg108/dg125/dfffffffbffbg14/bffbffbffbg24/dffff9g21/dfbg47/dffffffffbffbg1",
  "1/bg26/bffffffbfffffbg41/bg10/bffffffbg47/dfffffdffdg50/dffdg82/dg20/bg29/bffbg134/bg3",
  "8/bg54/dg11/dfbdg10/bg17/bfffffbbg40/bfffffbg21/dfbg21/dg10/dg14/bg15/dffff9g11/dfffff",
  "ffffdfbg29/bg14/bdfffffffbfffffbffbg35/bfffdffffbfffffffffdffffbdg34/bffbffbffbfffdfff",
  "ffbg25/9g24/dff9ffdg44/dffdg148/bg15/dg13/bg15/9fffffffbfffffbfffffffffbg25/9g30/dg17/",
  "dffffdg24/dg16/dg11/dffffffdffffbg29/bg41/bg11/bg24/dg11/dff9g20/dffffffffbfffffbg11/9",
  "g161/dg34/bdfffffffbffbffffffdfffffffbg20/bg11/"]

/-- Packed bitset 74 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask74 : Nat := sunMask% [
  "fdg107/bffdg62/bffdg92/bg17/bg37/bg63/bg44/dg106/bg12/dg40/bg12/dffffbffffffdffff9g21/",
  "dfbg47/dfffffbfffffbg45/bg55/bfffffbfffbfffffffbg45/dg53/dg43/bg95/bg119/bg53/bg17/bg5",
  "1/dg86/dg17/dg10/bg12/dg10/dg11/bg23/9g11/dg57/dg71/dfffffffdg17/dg17/bfffffbfffdfffff",
  "bfbg23/dg27/9g11/dg11/dg23/dg29/bg122/dg11/dffdg11/dg17/9g23/bg23/bg31/dg18/dg10/bffff",
  "fbfffffbffffffdffffbffffffdffff9g11/9g11/bg71/bg11/bg36/dff9g11/dffffffffdffdfffffbg17",
  "9/dg25/dg27/dg29/dg10/"]

/-- Packed bitset 75 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask75 : Nat := sunMask% [
  "fdg107/bff9g23/bg38/bg151/bg63/bg31/bg12/dg119/dg22/dg30/dffffbbfffffdffff9g11/dffffff",
  "fffdfbg47/dfffffbfffffbg45/bg65/bg29/bg23/dffdg50/dg43/bg12/dg11/bg28/bg12/dfffffbffff",
  "fdg16/bffffff9g112/bbg17/bg34/bg18/bg53/bg17/dg83/dg10/bg12/dg10/dg11/bffffffdg16/9g11",
  "/dfffffffffbfbg23/bg21/9fffffbg11/bfffffbg37/bg35/dg17/bfffffbfffdfffffbfbg51/9g47/dg2",
  "21/bg23/bg121/bg18/bg52/bg11/bg18/bfffffdg11/dff9g11/dffffffffdffffffffbfffffbg41/bg13",
  "1/dg25/dg57/dg10/"]

/-- Packed bitset 76 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask76 : Nat := sunMask% [
  "fdg25/dg15/dfdg29/dffffdg23/dffffbffdg23/dffbg38/dg32/bg115/bg41/dffffb9fffbbfffffbffb",
  "ffbffbfbfdfbffdfffffbbg10/b9fbfbbffbffbfdg15/bffbffbfdg33/bffbfffffbffffdg34/bdfffffff",
  "ffdfdg14/bg23/bg12/bfdffbfbffffdfdffffdg10/ddfffb9ffff9fbg15/9fffbfffdg21/9f9fffffbfff",
  "ffbfffdfffbfbfffbffdfffffbg16/b9ffbfbg29/bg25/bfffffbg11/bg21/bfffffbg17/dfffffdfdg17/",
  "dg27/dfffffffdg33/99bfffffffffddfdfffbfffff9bdffffffbffdddg14/bfbffffbffffdbfdffffddff",
  "fffffffbbfffffffffdfbfbffffdg111/9bg16/9dfbffdg12/dfffffdg10/bbg10/bffffff9fbffdg46/dd",
  "fffffffdffdfffbffdfdg35/dbffdg20/bffdfdbg16/dg10/bg12/dg10/dg11/bg23/9g11/dfffffffffb9",
  "g10/dfffffbfffbff9ffffffffbg13/9fffffbbfffffbffbfdfffbfbfffbffffffffbg10/99ffbfbbffbff",
  "dbdffffffffddfdffffdffffd9g10/dddg16/bfffffbfffdffdffbf9dfffffdg20/bg27/bg26/bg47/bffb",
  "ff9ffbg110/bg11/dfdffddfffffdffff9fffbg19/bfffffffffbg10/dg20/99fffffffdfffdg16/b9dfff",
  "fdfdfffffffffdfdffffffffbbbg10/bbfbffffdbfffbfbffdfdfffb9g10/99fffbfffbg23/bffbfffffff",
  "fbg26/bbffffbffbfffbg10/bbg10/bffbfffffbg16/dffdfffbfffffffdfffbffffdffdg33/bg29/bg121",
  "/dg25/dg27/dfffffffdg21/dfdffffffff"]

/-- Packed bitset 77 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask77 : Nat := sunMask% [
  "fdg25/dg47/dg33/bffdg23/dg74/bg115/bg47/bfffbg17/bg25/bfffbffffffffdg23/dg47/dg47/dg53",
  "/dffffbffffffdffffdg21/dfbg23/dg35/bfffdg41/bg29/bg25/bfffffbg11/bg21/bfffffbg23/dfdg4",
  "5/dfffffffdg35/bg12/dg11/dg28/bg17/ddg10/bg11/bffffffdg112/bg17/dg23/dg11/bg17/dg60/dg",
  "11/dg65/dg17/dg10/bg12/dg46/9g11/dfffffffffbg47/9fffffbg11/dfffffbg29/bfffffffbg17/dg3",
  "5/bfffffbfffdfffffbfbg345/bg181/bg11/bg11/bg36/dffdg11/dffffffffdg250/dg21/dfdffffffff"]

/-- Packed bitset 78 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask78 : Nat := sunMask% [
  "fdg25/dg15/dg31/dg33/bffdg23/dg41/dg148/bg41/dfffff9fffbg19/dg23/9fffbffffffffdg23/dg4",
  "7/dg34/bdg11/dg58/bffffffdg26/9fbg23/dg23/dfffffbfffffbfffffffffbg29/bfffffbg55/bfffff",
  "bg11/bg21/bg23/dg25/dg35/dg33/bfbfffffffffdg25/dg35/dg21/dfbg119/bg35/dfffffdg11/bg17/",
  "9g72/dg65/dg17/dg10/bg12/dg10/dg11/bg23/9g11/dg173/bfffffbg11/bg27/bg236/dffdg11/9g44/",
  "dg20/9ffffffffdg20/bfdffffffdg11/dffffffffbfbg11/bffffffdffffbg11/9g11/9fffbg128/dffdg",
  "11/dffffffffdffdg211/dg35/dg32/"]

/-- Packed bitset 79 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask79 : Nat := sunMask% [
  "g27/dg15/dg92/dg41/dg195/bbfffbbfffffbg12/dg10/bbg11/9fffbbg23/bfffffbfdg33/bg120/bg28",
  "/bg30/dg35/bfffffffffbg29/bbg34/bg25/bfffffbg11/bg21/bg23/dfffffffdg17/dg35/dg45/dffff",
  "ffbg18/dg22/bg12/dg23/bg136/bg24/dg10/bbg10/bg70/dffffffffdg35/dg29/dg17/dg10/bg12/dg4",
  "6/9g11/dg64/bfffffbg23/bg78/bfffffbg11/bg27/bg54/bg262/bg29/bfdg27/bbbg10/bbg11/bg10/b",
  "9g11/9fffbg30/bg35/bg23/bg37/dffdg11/dffffffffdffdg211/dg35/dg32/"]

/-- Packed bitset 80 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask80 : Nat := sunMask% [
  "fdg25/dg15/dg68/dg23/dg41/dg148/bg46/bbfffbbfffffbffbffbffbfbfdg11/bg11/9fbfbbffbffbfd",
  "g18/bffbfdg33/bffbfffffbg39/bdg11/dg58/bg33/9fbg23/dg23/bg11/bfffdfffbfbg12/bg16/bbffb",
  "fbg55/bfffffbg11/bg21/bg29/dfdg45/dg42/bbg23/bg27/bfbffffbg12/dg10/bbfffffffffdfbg118/",
  "bbg16/bg24/dg10/bbg10/bffffffdg63/dfffbffffdg35/dg24/bffffdbg16/dg23/dg46/9g11/dffffff",
  "fffbbg16/bfffbffbffffffffbg13/9fffffbbfffffbffbfdfffbfbg12/bg10/9fffbg10/dg35/dg16/bff",
  "fffbffffffdffffbffffffdg48/bg77/bg149/bg29/bg31/bg186/bg17/bg20/bg16/dffdg11/dffffffff",
  "dffdg239/dfffffffdg21/dfdffffffff"]

/-- Packed bitset 81 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask81 : Nat := sunMask% [
  "g112/dg23/dg190/bg46/bffffbbfffffbffffbbffffbffffffdffffffbg11/bfffbbfffffbbdg16/dffff",
  "b9dg22/bg10/bbffffffdffffddg45/dfdfff9g35/bg13/dffffbg22/dfffffdffff9fbg23/dfffdg13/df",
  "ff9fbg11/bfff9fffffffdg10/bg16/b9ffff9bfdg23/dffbg13/dfffdffffffbfffffbbfffbbffffff9dg",
  "20/dfdfff9g18/dfdffdfdg45/dffdg32/ddfdffdbbg12/dfffffffffbbdg20/bbffffbbfffffbg10/bffd",
  "fffffdfffbbfffffffffdbbfffdffdfffffdg16/dfffffddg16/dg24/dffffdg34/9bg16/9dffff9g18/dg",
  "10/bfffffbbffffbffffffdg10/bg17/dfffffbg17/9fffffffdfffffffffdfdg14/bffffffbg13/dfffdg",
  "16/bbffff9g20/dg23/dg29/dffffdg11/9g11/dfffffffffb9g23/9g22/9fffffbbfffffbffff9fffffbg",
  "12/bg10/99ffff9bfffffdbdg16/dfffffdg10/dfdffffdg17/bfffdffdffbfbffffffdg21/dfdg20/9fff",
  "fffffdfffffffffdg10/bg17/dg14/dg14/bffffffdfdg177/bg28/bg121/bg52/bffffffbffffbffffffb",
  "g10/bg25/dg11/dffdg11/dffffffffdg26/dg29/dg122/dfffffffffdg16/dffffffdfdg34/ddfffdfdg1",
  "4/dfdffffffff"]

/-- Packed bitset 82 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask82 : Nat := sunMask% [
  "g112/dg23/dg298/bdg16/dfffffddg22/bg167/bg47/bg57/dffdg44/dg26/dg47/dffdfdg45/dg43/bg1",
  "2/dg11/dg47/dfffffdg16/bg12/dg16/dfffffddg16/dg24/dg40/bg17/dg23/dg90/dg11/dg14/bg68/d",
  "g23/dg46/9g11/dfffffffffbg47/9fffffbg11/dg43/bdg16/dg18/dg22/bffffffdffffbffffffdg44/d",
  "g47/dg245/bg181/bg11/bg36/dg11/dffdg11/dffffffffdg26/dg29/dg149/dg65/dfdffffffff"]

/-- Packed bitset 83 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask83 : Nat := sunMask% [
  "g112/dg23/dg190/bg51/bg11/bfffffbg25/bg11/bdg16/dfffffddg22/bg11/bffffffdffffddg47/dg5",
  "3/dffffbg33/dfbg59/bg45/9ffdg26/bg17/dg17/bffffffffdg20/dg26/dffdfdg45/dg43/bg12/dg10/",
  "bdg47/dfffffdg16/bg12/dg16/dfffffddg16/dg24/dffffdg35/bg17/dg23/dg29/dg60/dg11/dg83/dg",
  "23/dg29/dg16/9g11/dfffffffffbg47/9fffffbg11/dfffffbg37/bdg16/dg18/dg22/bffffffdffffbff",
  "ffffdg23/dg314/bg181/bg11/bg36/dg11/dffdg11/dffffffffdg26/dg223/dg21/dfdffffffff"]

/-- Packed bitset 84 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask84 : Nat := sunMask% [
  "g112/dg23/dg297/bfdg21/bfdg95/dg53/dffffbg33/bfbg47/bg11/bg40/bffff9ffdg23/dg20/dg13/b",
  "g11/bdg20/dg29/dfdg45/dg43/bg12/dg10/bdg26/bffffffbg10/bffdfffffdffffbfffffffffdfbffff",
  "ffdfffffdg16/dfffffddg16/dg24/dg39/bbg16/bdffffbg18/dg10/bg11/bffffffdg72/dg35/dg47/dg",
  "23/dg46/9g11/dfffffffffbbg23/bg22/9fffffbbfffffbffffdfffffbg23/9fffffbbffffffbdg16/dff",
  "fffdg12/dg22/bffffffdffffbffffffdg23/dg285/bg28/bg181/bffffbffffffbg48/dffdg11/dffffff",
  "ffdg250/dg21/dfdffffffff"]

/-- Packed bitset 85 in the quad geo2r01neg y certificate. -/
noncomputable def certificateQuadGeo2R01NegYMask85 : Nat := sunMask% [
  "g112/dg23/dg298/bdg16/dfffff9dg188/bfbg47/bg15/bg41/dffdg23/dg20/dg13/bg11/bdg47/dffdf",
  "dg45/dg38/dffffbg12/dg10/bdg47/dfffffdffffbg11/bg12/dg22/ddg16/dg24/dffffdg35/bg17/dg2",
  "3/dg29/dg60/dg11/dg35/dg47/dg23/dg34/dg11/9g11/dfffffffffbg47/9fffffbg11/dfffffbg23/9g",
  "13/bdg16/dg18/dg22/bffffffdffffbg30/dg314/bg193/bg48/dffdg11/dffffffffdg26/dg188/dg34/",
  "dffffffdg14/dfdffffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R01NegYMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R01NegYMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R01NegYMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R01NegYMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R01NegYMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R01NegYMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R01NegYMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R01NegYMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R01NegYMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R01NegYMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R01NegYMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R01NegYMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R01NegYMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R01NegYMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R01NegYMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R01NegYMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R01NegYMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R01NegYMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R01NegYMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R01NegYMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R01NegYMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R01NegYMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R01NegYMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R01NegYMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R01NegYMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R01NegYMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R01NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R01NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R01NegYMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R01NegYMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R01NegYMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R01NegYMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R01NegYMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R01NegYMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R01NegYMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R01NegYMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R01NegYMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R01NegYMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R01NegYMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R01NegYMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R01NegYMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R01NegYMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R01NegYMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R01NegYMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R01NegYMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R01NegYMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R01NegYMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R01NegYMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R01NegYMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R01NegYMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R01NegYMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R01NegYMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R01NegYMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R01NegYMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R01NegYMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R01NegYMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R01NegYMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R01NegYMask57
private noncomputable def m57 : Nat := certificateQuadGeo2R01NegYMask58
private noncomputable def m58 : Nat := certificateQuadGeo2R01NegYMask59
private noncomputable def m59 : Nat := certificateQuadGeo2R01NegYMask60
private noncomputable def m60 : Nat := certificateQuadGeo2R01NegYMask61
private noncomputable def m61 : Nat := certificateQuadGeo2R01NegYMask62
private noncomputable def m62 : Nat := certificateQuadGeo2R01NegYMask63
private noncomputable def m63 : Nat := certificateQuadGeo2R01NegYMask64
private noncomputable def m64 : Nat := certificateQuadGeo2R01NegYMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R01NegYMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R01NegYMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R01NegYMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R01NegYMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R01NegYMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R01NegYMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R01NegYMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R01NegYMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R01NegYMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R01NegYMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R01NegYMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R01NegYMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R01NegYMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R01NegYMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R01NegYMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R01NegYMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R01NegYMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R01NegYMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R01NegYMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R01NegYMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [31757, 12, 63766, 95798, 68969, 135850, 64955, 141092, 29352, 137403, 44217, 43920, 50402,
    176243, 25167, 40418, 158467, 29367, 43439, 63937, 50445, 167808, 17165, 140246, 64052,
    146641, 41113, 72666, 40524, 65008, 72825, 124956, 141257, 38517, 78583, 167840, 17378,
    127432, 59511, 22688, 100370, 50653, 68996, 25486, 28388, 59231, 44521, 650, 112931, 70990,
    211161, 34335, 51184, 97983, 167244, 64271, 38568, 140329, 28711, 51452, 51205, 32008, 120519,
    211180, 194720, 920, 91720, 41020, 970, 168829, 96057, 7759, 41145, 175271, 91702, 17719,
    99337, 176813, 45845, 79942, 125606, 7462, 100148, 114284, 175842, 98972, 137838, 129255,
    1168, 10885, 170220, 28917, 2855, 73509, 101996, 18570, 193484, 125291, 3039, 45610, 141750,
    164211, 38725, 30973, 96117, 25929, 33729, 10865, 173718, 65396, 160359, 200726, 24584, 1672,
    92035, 53504, 115224, 38960, 2977, 68614, 26529, 73810, 51816, 147718, 91849, 81658, 121203,
    24375, 170291, 129885, 2164, 2943, 72484, 60928, 174654, 73797, 65451, 72925, 98173, 9726,
    210908, 183061, 10966, 32277, 82263, 107064, 84933, 183284, 134545, 52694, 65492, 147661,
    102800, 101202, 102828, 211192, 151223, 35482, 184301, 19359, 32605, 182432, 211208, 151196,
    211221, 39942, 185178, 200140, 61905, 98817, 173153, 87974, 200243, 211237, 93365, 119036,
    82542, 93032, 125834, 11698, 121679, 93438, 42050, 122196, 112459, 155919, 140389, 82639,
    115506, 134717, 30020, 179458, 182317, 77975, 117813, 78055, 114407, 86658, 198891, 101118,
    78959, 211255, 182415, 9434, 174019, 73837, 115527, 207421, 3151, 101197, 72502, 35413,
    211278, 179260, 66918, 35458, 129687, 28239, 32571, 26766, 142390, 211289, 20207, 11927,
    145568, 3290, 79045, 164616, 179542, 109356, 67007, 53928, 150560, 26829, 30132, 183580,
    195176, 10380, 183362, 85084, 102895, 175900, 61981, 101741, 101254, 121543, 82475, 108566,
    108131, 175976, 121601, 67070, 79494, 138240, 170560, 211307, 82111, 41579, 10735, 46322,
    4073, 54311, 170671, 211323, 65592, 32358, 92524, 108088, 211328, 211359, 118890, 211364,
    176316, 176513, 171384, 176531, 183718, 188418, 194187, 79263, 181449, 103829, 159295, 182613,
    157876, 211386, 181523, 110687, 211398, 56017, 28852, 108365, 171496, 158751, 211410, 56108,
    183396, 131465, 211430, 211443, 211459, 165802, 211475, 211496, 122869, 44080, 211508, 5483,
    21351, 211535, 155548, 211539, 211565, 211581, 169773, 108416, 70519, 123144, 163198, 176042,
    37214, 75297, 14375, 211590, 182684, 123265, 104153, 211615, 177553, 211623, 211638, 5628,
    80999, 211650, 211674, 131809, 150657, 48725, 56690, 211687, 80411, 62890, 75489, 146508,
    211707, 94295, 148537, 211721, 153458, 94396, 174790, 132132, 183963, 211737, 101401, 48931,
    104498, 211756, 6027, 33070, 6070, 179629, 101464, 211769, 211787, 104616, 184362, 211807,
    211817, 136208, 211829, 174865, 183467, 211849, 104670, 104676, 106249, 211856, 27597, 15238,
    166349, 183485, 161610, 119161, 211880, 136229, 137511, 57155, 94748, 211893, 186525, 211904,
    24915, 113572, 176373, 211927, 98613, 211944, 132684, 163354, 211954, 195300, 211980, 211986,
    68543, 72244, 107582, 212004, 132817, 212028, 212035, 212052, 63390, 49229, 212074, 212095,
    154966, 21699, 212104, 124168, 166499, 212113]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [44108, 167713, 33532, 16825, 39789, 118221, 100709, 168387, 79690, 22393, 70601, 44306, 59388,
    17234, 59235, 38546, 7701, 44347, 163675, 30922, 44353, 33697, 172791, 175823, 22502, 40948,
    102101, 99313, 78765, 113195, 155305, 65355, 69074, 78558, 167835, 112347, 71065, 68454,
    65947, 168429, 51339, 183230, 100165, 170063, 7776, 45122, 27982, 125063, 182978, 134287,
    53541, 180756, 101940, 22835, 50545, 34574, 170078, 7206, 60026, 72910, 127538, 107052,
    169899, 121275, 38982, 128925, 147646, 120999, 77355, 78994, 142381, 109441, 122094, 100883,
    12020, 138224, 112423, 18895, 86041, 38577, 59987, 33750, 164267, 65854, 24522, 29535, 149929,
    990, 1237, 29478, 81477, 7217, 66030, 10859, 91961, 25774, 164525, 212141, 8830, 2867, 114352,
    45728, 113325, 201875, 46531, 8586, 23337, 129454, 46096, 79636, 26122, 102519, 98778, 174526,
    81785, 198827, 65458, 115687, 172939, 10959, 117831, 29826, 151173, 129984, 32499, 130007,
    101179, 71492, 187453, 32587, 96705, 108984, 10176, 90003, 121467, 82383, 3335, 170539,
    121033, 23133, 10502, 137949, 183595, 176297, 175996, 99529, 100328, 212152, 212175, 101761,
    137073, 55821, 212176, 169991, 37107, 32896, 176345, 171632, 126273, 212193, 212220, 62821,
    131986, 212236, 177788, 181705, 212249, 41706, 161539, 212261, 173828, 166294, 139637, 181880,
    212284]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [29, 70656, 126791, 24097, 86148, 7293, 22874, 97484, 78780, 168402, 151012, 127328, 1187,
    24272, 95989, 7620, 43476, 1100, 87419, 68004, 22765, 61418, 61472, 127828, 109270, 146962,
    3316, 174078, 130207, 165065, 31101, 182597, 161499, 37468, 6154, 184379]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16867, 70656, 126791, 34011, 86148, 95861, 22874, 59337, 124839, 137761, 17431, 24272, 168402,
    151012, 170153, 50383, 127328, 25452, 175042, 8445, 7620, 1187, 25566, 1066, 164132, 174442,
    61472, 134255, 45821, 32124, 176466, 41397, 52628, 149416, 164764, 183278, 130207, 54173,
    192635, 31101, 178710, 48889, 184379]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [29, 24097, 78659, 86148, 7293, 124839, 22874, 8036, 151012, 127328, 200698, 24272, 95989,
    17970, 87419, 18920, 61418, 66736, 61472, 24613, 99238, 127828, 176466, 136877, 26666, 10038,
    10548, 31101, 131330, 48889, 212293, 37468, 6154, 148741, 184379]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [29, 126871, 70656, 126791, 40902, 24097, 78659, 124839, 7293, 97484, 70702, 8036, 78780,
    127328, 200698, 140301, 95989, 7620, 43476, 1100, 1187, 87419, 61418, 24613, 176466, 136877,
    47134, 68148, 184326, 165065, 136346, 182597, 56007, 6154, 148741]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [167713, 30867, 33532, 16825, 24013, 118221, 100709, 79690, 7043, 70601, 44306, 17234, 167835,
    34011, 7356, 22874, 44347, 170023, 38546, 183705, 172767, 30922, 86148, 7701, 99313, 44439,
    44357, 17431, 24272, 59337, 29580, 124839, 41042, 137761, 175823, 172791, 25566, 65899, 28725,
    27982, 112347, 102101, 183212, 151012, 170153, 8319, 65947, 100161, 24137, 71065, 95952,
    23168, 45122, 7206, 25606, 175042, 156787, 108611, 53541, 170063, 59987, 44970, 170078, 91794,
    29478, 18920, 25452, 66030, 174442, 10859, 91891, 127538, 164525, 175293, 66335, 169899,
    175908, 2867, 212304, 176828, 136820, 134287, 51801, 212335, 172939, 77355, 10038, 12020,
    112423, 78742, 51339, 118257, 1787, 18307, 33750, 1048, 65854, 45192, 149929, 34574, 990,
    38902, 81477, 125063, 77175, 212338, 45678, 19054, 174586, 114352, 61472, 112848, 45821,
    173038, 183679, 120999, 8879, 127828, 19736, 108043, 176466, 23337, 18589, 43963, 66828,
    46757, 98778, 81785, 115687, 134399, 10959, 29826, 74214, 151173, 129998, 130007, 149418,
    11016, 46874, 105917, 32587, 106062, 96705, 174710, 10176, 86570, 136920, 130207, 52968,
    179769, 96864, 109433, 192635, 195080, 10548, 176297, 175996, 42103, 176506, 101761, 174742,
    178710, 75115, 55821, 183605, 153213, 137133, 122903, 169991, 176565, 176072, 171632, 165997,
    212193, 62821, 177627, 155197, 144257, 212236, 113142, 48889, 181705, 174824, 112712, 132250,
    41706, 94584, 166294, 184379, 212364, 212284]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [16867, 39789, 168387, 29444, 114926, 50383, 155305, 65355, 59235, 127328, 125118, 40948,
    170098, 23204, 78765, 102163, 1956, 40872, 7776, 66281, 168429, 31101, 180764, 8445, 86041,
    22835, 1187, 50545, 24522, 29535, 164132, 7664, 60026, 1946, 91961, 212141, 121275, 147646,
    172908, 45860, 32124, 41397, 46096, 174526, 117831, 52628, 142377, 86724, 66239, 182296,
    122333, 103043, 122094, 183595, 212176, 184526, 171566, 176345, 126273, 177788, 97179]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [44108, 16867, 169383, 78333, 168387, 50383, 114926, 65780, 135888, 44471, 59235, 102163, 40948,
    170098, 28567, 66281, 2680, 125118, 25911, 78765, 66736, 35314, 180764, 8445, 86041, 7776,
    1187, 120792, 44927, 7664, 1946, 1956, 172867, 121275, 113352, 80856, 172908, 154629, 45860,
    32124, 134688, 170728, 80019, 33795, 52628, 175207, 86724, 87441, 18743, 31101, 183593,
    212379, 176345, 97179, 172063, 212399, 124007]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [29, 44108, 78333, 135888, 114926, 65780, 59235, 102163, 170098, 188652, 125118, 25911, 66736,
    35314, 28567, 180764, 8445, 66281, 120792, 172865, 2121, 24615, 155396, 45860, 8578, 41397,
    26666, 212401, 175207, 86724, 183800, 87441, 18743, 212425, 31101, 183593, 212436, 97747,
    172063, 212399]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [29, 44108, 39789, 168387, 135888, 24097, 65355, 8036, 155305, 59235, 68454, 22502, 200698,
    87419, 72910, 40948, 86041, 7776, 125118, 43498, 1237, 212141, 66736, 121275, 128925, 113325,
    24613, 147646, 8586, 26666, 175207, 109441, 122094, 100883, 31101, 183593, 176345, 177788,
    63103]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [44108, 29, 100709, 24013, 44347, 149842, 7043, 70601, 44326, 22608, 124839, 135888, 120502,
    119816, 34011, 24097, 65807, 17008, 59235, 72700, 59475, 16917, 40902, 115111, 113310, 8413,
    212450, 72672, 118686, 99313, 172791, 8036, 64146, 78911, 71065, 95855, 68454, 200698, 45122,
    78742, 59782, 95952, 100161, 41127, 1133, 59987, 188652, 87419, 170078, 22765, 8017, 2065,
    151940, 38817, 134287, 29179, 60038, 95989, 38577, 65854, 24522, 45192, 45258, 29478, 18920,
    96234, 77175, 127538, 98205, 66736, 77056, 212472, 8879, 46566, 45896, 18589, 40032, 212489,
    175207, 53809, 212505, 66509, 54548, 100829, 42103, 54215, 176676, 87494, 82151, 68810,
    118257, 1787, 18307, 23168, 17970, 120752, 27982, 990, 174442, 7256, 184482, 1996, 52462,
    114352, 28137, 198879, 38982, 45821, 173038, 24615, 8578, 176466, 23337, 136877, 26666, 96557,
    109265, 64483, 190084, 182273, 69560, 32587, 212526, 97649, 100508, 33847, 47134, 115560,
    130327, 52957, 71578, 23133, 10502, 195080, 100883, 10548, 183593, 176297, 26929, 85772,
    79475, 173231, 112443, 162382, 212531, 131384, 146881, 178728, 212550, 175377, 212561, 178753,
    72601, 93847, 168546, 67448, 64813, 176072, 28878, 212581, 212593, 146720, 212622, 194430,
    111174, 128273, 212624, 212648, 111304, 113142, 166139, 63103, 188515, 212670, 149678, 123721,
    212679, 57398, 111624, 212694, 136033, 175439, 212719, 43345, 212729]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [167713, 118221, 39789, 168387, 126885, 16825, 65838, 79690, 44353, 167835, 78726, 44306, 22502,
    7701, 38546, 65947, 120774, 136073, 24272, 151012, 22805, 112347, 174586, 53541, 192635,
    41042, 29535, 34574, 1237, 38902, 7206, 66030, 72910, 129839, 45678, 107052, 128925, 113325,
    73787, 127828, 179502, 51801, 129454, 43963, 46874, 71492, 137425, 106062, 200965, 90003,
    86570, 9496, 68187, 122094, 138224, 55821, 36721, 48043, 183605, 171632, 181705, 6154, 166294,
    184379, 212746, 212284]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [167713, 33532, 126885, 17290, 167835, 16825, 79690, 44306, 7701, 124939, 114926, 44439, 29580,
    102101, 44357, 38546, 24272, 125118, 1288, 151012, 170153, 53541, 192635, 12020, 41042, 25566,
    112347, 91794, 189739, 38902, 96213, 1251, 7217, 66030, 25703, 25911, 77212, 45678, 118718,
    174586, 176828, 127828, 179502, 19736, 108043, 51801, 46874, 212401, 10038, 154761, 183800,
    23498, 90003, 86570, 130193, 11537, 53216, 55821, 212766, 37112, 171632, 166294, 212782,
    184379, 212746, 212284]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [40402, 33532, 126885, 152, 16938, 24044, 76868, 59362, 7701, 78275, 234, 22502, 81329, 212787,
    124939, 65838, 22805, 38546, 140291, 136073, 105886, 25215, 137757, 99348, 174586, 2914,
    99529, 28567, 66260, 18208, 7957, 108781, 189743, 1339, 38902, 1251, 25452, 1383, 17752,
    192246, 146808, 46400, 203709, 46446, 121879, 122289, 99013, 26558, 46874, 120070, 11161,
    200965, 23498, 109297, 96752, 71530, 53216, 138224, 192654, 35673, 4049, 212814, 125868,
    190254, 55821, 48043, 212826, 110613, 212846, 32963, 37305, 212859, 212872, 212880, 212905,
    173829, 155210, 212746, 212919]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [39789, 118221, 126885, 16938, 65838, 22805, 96025, 162935, 156438, 24026, 78728, 212787, 7701,
    124939, 78275, 234, 22502, 78659, 140301, 105886, 209, 173990, 120774, 72910, 121879, 53541,
    80710, 44907, 34530, 120799, 189743, 1339, 8777, 184959, 2914, 189869, 125845, 29893, 102997,
    69380, 29761, 41042, 29535, 112347, 108781, 125063, 1383, 46400, 118718, 203709, 107052,
    46446, 9740, 128925, 113325, 129454, 26558, 212401, 185033, 172951, 106054, 200965, 109297,
    90003, 71530, 159126, 68187, 138224, 52375, 99529, 88030, 35673, 212939, 26330, 93114, 125868,
    190254, 36721, 48043, 212826, 56007, 72047, 171632, 32963, 37305, 212859, 212872, 212880,
    173299, 6154, 166290, 139744, 212955]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [44108, 29, 16825, 39789, 97484, 100709, 118221, 168387, 126885, 44347, 149842, 70601, 212787,
    65838, 22608, 124839, 78659, 65807, 17022, 16917, 24097, 119816, 40902, 115111, 156438, 7701,
    176623, 22502, 78275, 140301, 59475, 162935, 8036, 784, 100165, 44721, 78728, 71065, 64146,
    41042, 18895, 200698, 173990, 120774, 34574, 68454, 170063, 59987, 1237, 125063, 8017, 212141,
    9740, 151942, 53541, 95989, 38577, 34530, 65854, 188652, 24522, 65339, 22757, 182978, 128911,
    184959, 66736, 128925, 113325, 201875, 8879, 8586, 46566, 78994, 106054, 200965, 29893,
    102997, 59782, 1787, 200879, 17970, 91647, 27982, 29535, 87419, 96404, 43498, 60411, 77175,
    184482, 107052, 8830, 174301, 180868, 24613, 138082, 176466, 129454, 92204, 136877, 26666,
    105917, 96705, 108984, 47134, 115564, 90003, 114332, 136920, 192438, 170539, 68187, 23133,
    10502, 152082, 100883, 138224, 73668, 147833, 183595, 158592, 176289, 99529, 121633, 88030,
    125845, 78383, 79475, 46311, 10761, 212939, 125380, 119577, 93101, 162382, 125868, 29761,
    36729, 36743, 182597, 146881, 56007, 212561, 207866, 72601, 168546, 32896, 176345, 75315,
    171632, 212965, 75364, 104162, 212880, 212648, 117217, 212977, 33864, 63103, 212293, 37468,
    161539, 6154, 173828, 166290, 212679, 186742, 139744, 213007, 175439, 212719]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [33532, 24026, 30860, 79690, 31423, 22393, 59388, 7043, 172725, 538, 175823, 73039, 70702,
    126791, 44306, 127328, 44508, 78780, 33697, 78765, 167161, 7776, 69074, 172791, 167835, 65947,
    86041, 65355, 96025, 43521, 51339, 7620, 1100, 22835, 45021, 33750, 170078, 7206, 164525,
    8777, 136346, 137949, 152099, 2598, 173227, 122388, 213012, 184517, 48565, 212261, 75718,
    212284, 139830, 49359, 213039]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [167713, 44306, 79690, 7043, 44353, 163675, 175823, 34011, 22393, 78911, 78765, 65947, 65355,
    69074, 172791, 167835, 38546, 26382, 170078, 24272, 164525, 78742, 101940, 86041, 7776, 1100,
    33750, 45122, 18920, 7206, 19068, 174586, 73787, 46531, 127828, 43963, 213044, 33847, 195080,
    10548, 137949, 175996, 175377, 212261, 212284]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30860, 24026, 16938, 209, 135888, 163675, 7043, 44306, 70702, 34011, 78742, 78911, 76868,
    167161, 96025, 234, 60038, 7768, 44907, 120799, 60229, 200675, 140362, 10900, 38817, 212505,
    22805, 170078, 108781, 45140, 189743, 46400, 203709, 10859, 19068, 8777, 185033, 213044,
    33847, 159128, 12012, 53196, 136346, 195080, 152099, 213066, 173231, 69380, 213082, 87494,
    82151, 69248, 37305, 200468, 148693, 75718, 23836, 212955]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [30860, 24026, 59388, 31423, 16938, 22393, 209, 7043, 172725, 188274, 73039, 70702, 31224,
    34011, 69074, 7776, 60229, 78765, 10900, 167161, 86041, 1100, 44907, 504, 2598, 26382, 45021,
    18011, 65355, 46400, 118718, 10859, 8777, 125506, 213100, 26644, 185033, 190090, 178376,
    66933, 159128, 212505, 196889, 12012, 53196, 136346, 195072, 152099, 127941, 147990, 69380,
    213082, 213108, 37305, 212261, 200468, 75718, 212955, 139830]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [44108, 167713, 22251, 33532, 24013, 77913, 30922, 25167, 70601, 44326, 17008, 65780, 38517,
    50445, 80702, 44219, 7043, 41113, 135888, 59424, 43920, 40524, 78333, 31435, 147516, 127352,
    72847, 50619, 96135, 176605, 7407, 25269, 17512, 213120, 72778, 164095, 17523, 7275, 31817,
    34277, 102101, 118672, 68996, 59511, 99313, 175800, 194026, 193576, 65024, 114926, 25616,
    174409, 33659, 175869, 18392, 34446, 175035, 154619, 96014, 168814, 206405, 17647, 91412,
    170207, 113621, 40543, 120752, 920, 112381, 91720, 18920, 7217, 73062, 29179, 95952, 91647,
    1787, 170074, 96117, 33685, 60296, 25703, 7759, 45192, 118420, 990, 44927, 38725, 25452,
    28567, 43492, 81479, 174442, 98156, 98173, 22822, 51092, 24289, 38902, 96057, 96234, 41230,
    23168, 59987, 45270, 1383, 8570, 19713, 138086, 140445, 65449, 125606, 138560, 52186, 138375,
    46633, 122317, 213151, 109083, 30008, 46076, 19910, 11820, 66828, 96507, 140457, 129937,
    81816, 11004, 11074, 35413, 114573, 190084, 129685, 64498, 146962, 86724, 211192, 70402,
    32563, 61273, 25749, 61352, 213166, 164364, 8750, 127538, 34714, 138005, 24586, 125472, 2121,
    45360, 65414, 66736, 183251, 45728, 2977, 192346, 92088, 34671, 183679, 99013, 180933, 179502,
    147718, 80874, 86266, 183549, 51575, 174660, 105842, 32145, 76973, 92350, 98280, 73538, 61064,
    89849, 86443, 8970, 32161, 134688, 10959, 194749, 65251, 66868, 26617, 32499, 213168, 93203,
    174572, 10048, 175207, 77405, 3767, 85004, 66955, 96725, 164616, 86570, 32610, 11537, 213189,
    53216, 175978, 121083, 176486, 122107, 10548, 102622, 67056, 100829, 26929, 88255, 93030,
    121637, 8640, 71082, 187918, 9001, 119356, 109049, 1830, 19626, 1885, 160011, 29949, 38668,
    114269, 61383, 213208, 66706, 1977, 200724, 174586, 8805, 51531, 51563, 19092, 77056, 213225,
    68470, 173038, 174626, 68120, 138075, 176466, 79797, 97594, 174460, 213237, 84699, 121923,
    81562, 19859, 45570, 176409, 170728, 73577, 10968, 138416, 174019, 113402, 164759, 26645,
    54381, 46874, 78098, 3151, 174551, 28209, 97649, 184312, 23498, 174710, 114328, 149428, 46279,
    130193, 71578, 54096, 113239, 18743, 60625, 54181, 10607, 10835, 180779, 213252, 1447, 81513,
    1914, 164350, 89821, 9080, 42432, 26427, 29960, 213276, 65398, 28919, 160357, 78842, 34626,
    173014, 98235, 125258, 108885, 52087, 45821, 163737, 102228, 25695, 157325, 30087, 213286,
    137928, 32665, 82509, 205573, 213300, 213318, 115906, 213328, 165111, 103259, 213355, 180036,
    114669, 116054, 54892, 150396, 213366, 213379, 170973, 54947, 78518, 12496, 192719, 213400,
    213411, 213431, 213455, 36081, 130647, 12730, 213462, 168083, 213485, 208878, 213494, 213507,
    193284, 213525, 193847, 213536, 213565, 85284, 179296, 213582, 152453, 213599, 113512, 110380,
    171339, 113992, 32786, 139140, 174742, 13797, 110502, 213601, 131192, 213624, 32805, 192861,
    143372, 213639, 213659, 158673, 213672, 145979, 213692, 213704, 110687, 213717, 195130, 5236,
    181604, 211565, 176565, 176589, 191129, 213741, 213751, 176072, 212581, 211590, 161247,
    182684, 213763, 56661, 150657, 177627, 111265, 177666, 94261, 62902, 155197, 14706, 131993,
    213788, 132027, 80468, 177764, 213807, 171857, 213810, 153586, 132264, 5954, 171887, 48958,
    188525, 132333, 168770, 49015, 41706, 211769, 117273, 213826, 213842, 211807, 211817, 135515,
    174879, 171924, 213871, 213884, 181811, 184379, 57315, 201092, 173452, 174390, 205116, 212746,
    213896, 213919]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [213930, 205999, 213936, 213953, 213977, 95224, 213993, 214002, 214021, 214032, 105183, 214055,
    214068, 173491, 176155, 172293, 176161, 91221, 172337, 15934, 214080, 205967, 214100, 214118,
    105380, 214138, 214152, 214167, 16093, 16115, 214191, 214203, 105432, 16238, 168686, 90551,
    63591, 214222, 166973, 214225, 141070, 105651, 129244, 63695, 150896, 214245, 105703, 214258,
    214275, 105734, 85574]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 31757, 16867, 6849, 95796, 100709, 16825, 135850, 63766, 29352, 17288, 79688, 86148, 50383,
    38546, 28388, 22874, 151012, 51022, 141092, 67973, 40428, 100368, 151796, 64955, 176243,
    124946, 146641, 34011, 64060, 29580, 137761, 24272, 102163, 17165, 140329, 170153, 32008,
    8319, 44347, 31887, 51205, 44357, 25719, 172791, 167808, 38568, 125118, 78765, 158466, 45122,
    25566, 66030, 25909, 22765, 79942, 108611, 170063, 2682, 31356, 91802, 30963, 41020, 91891,
    38960, 172908, 68612, 134287, 45896, 18589, 92194, 41397, 12020, 180764, 183231, 100161,
    174493, 173969, 66281, 41145, 1048, 25399, 120792, 141750, 149929, 1066, 164211, 81662,
    125063, 168821, 1273, 77212, 33729, 1956, 175293, 121845, 169899, 113849, 127809, 61472,
    92035, 101996, 176828, 155396, 25657, 125291, 154629, 19163, 92098, 193691, 170458, 46757,
    134717, 98778, 174517, 80019, 182317, 61096, 170496, 129998, 174531, 130007, 11017, 77355,
    107064, 80965, 82281, 10038, 47504, 175873, 154761, 26766, 73933, 42494, 99569, 115560,
    128810, 72537, 87912, 182470, 87441, 170546, 170625, 74346, 183593, 176297, 11652, 42103,
    211359, 176423, 211364, 176316, 171327, 176513, 214292, 212379, 176531, 214311, 169991, 37112,
    94062, 176553, 169773, 176019, 163198, 176042, 171632, 165997, 174790, 63063, 166158, 211737,
    174824, 104483, 177830, 175242, 173388, 214327, 166294, 30579, 214342, 136208, 97747, 39517,
    124007, 214362]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [169383, 137403, 29367, 140246, 44471, 50402, 68329, 44306, 17234, 41042, 72666, 34189, 175823,
    59337, 167835, 27982, 8164, 44439, 78726, 112347, 7206, 128624, 40948, 51801, 51339, 64271,
    7462, 1132, 29524, 28488, 72825, 97983, 28725, 99337, 10859, 175042, 2838, 80856, 101664,
    101202, 106054, 10176, 136920, 53932, 11598, 170700, 93365, 178660, 176004, 171384, 211581,
    48889, 97179]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 70290, 169383, 140246, 40902, 44479, 44306, 179108, 146806, 44439, 78726, 95855, 80846,
    164191, 95891, 136735, 188652, 27982, 128624, 137809, 80856, 51801, 105913, 117209, 171907,
    97179]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 70290, 169383, 31224, 40902, 44479, 179108, 28488, 95855, 44711, 97983, 80846, 124839,
    164191, 7957, 7458, 1251, 214377, 105913, 10195, 117209]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [47, 70290, 137403, 31224, 40902, 140246, 7701, 44306, 44439, 41042, 72666, 112347, 72825,
    95855, 97983, 167244, 124839, 7957, 7462, 188652, 27982, 193484, 51801, 53541, 136920, 53932,
    166241, 15238]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 31757, 47, 16867, 6849, 169383, 22351, 40902, 17288, 50381, 28388, 79703, 28488, 50504,
    16825, 44461, 151012, 146806, 64955, 44479, 78728, 179108, 67973, 79688, 137761, 170153,
    31202, 31275, 64060, 560, 140329, 95855, 17165, 34011, 31887, 167808, 68329, 66030, 164191,
    120841, 40333, 25566, 34572, 91802, 125063, 125167, 25909, 173681, 80846, 99367, 183231,
    79613, 25426, 34121, 23166, 170063, 95891, 7620, 66281, 2682, 1048, 120792, 65854, 136735,
    17783, 1132, 96404, 149929, 45157, 113169, 44988, 164211, 1251, 59830, 198795, 91891, 113849,
    175923, 214394, 138030, 175056, 25657, 154629, 92098, 214377, 134287, 193691, 170458, 80019,
    172939, 167991, 174531, 175120, 35752, 214402, 82281, 154720, 175873, 154761, 52753, 105913,
    73933, 42494, 120086, 24693, 9486, 115560, 164804, 87912, 71557, 117900, 211359, 171327,
    174730, 139126, 143290, 166158, 174824, 117209, 174840, 211756, 214420, 175242, 173388,
    174133, 171907, 97179, 129138, 214342, 136208, 97747]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [63766, 100709, 70290, 29352, 40761, 16997, 40428, 140246, 44401, 38568, 31356, 30963, 7474,
    81662, 128624, 46561, 99569, 128810]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [59102, 22228, 63766, 72409, 44401, 66134, 7474, 129388, 44711, 73355, 10081, 148623]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [59102, 70290, 234, 44401, 84623, 7474, 44711, 69449, 194504, 51794, 10081, 148623]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63766, 100709, 95796, 70290, 234, 40428, 44415, 124839, 7957, 38568, 18307, 31356, 84623,
    30963, 81658, 124946, 44711, 60997, 212505, 135530]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [29, 16855, 63754, 6849, 33942, 95796, 28388, 234, 16938, 67973, 17290, 78728, 86148, 59231,
    87397, 179137, 40902, 76870, 28488, 184598, 159750, 164055, 50504, 70717, 64060, 156709,
    189763, 146806, 25151, 34222, 179108, 8319, 151796, 188, 192246, 95855, 172791, 17948, 44347,
    81329, 96404, 78887, 68454, 8287, 120841, 7957, 18345, 200692, 60038, 107668, 118265, 200878,
    60212, 136735, 173997, 25566, 31356, 44857, 59830, 175276, 168829, 25719, 44711, 194504,
    66810, 180764, 183231, 65947, 170063, 17783, 188652, 29524, 96213, 1251, 100406, 69449, 38954,
    108035, 34683, 99367, 92194, 142304, 66932, 3282, 47134, 136931, 214436, 66509, 121564, 12020,
    138225, 35175, 170639, 88220, 54548, 99527, 78742, 79613, 134424, 174493, 173969, 18245,
    25399, 66134, 136266, 45122, 84623, 91802, 189739, 1339, 1265, 25909, 120865, 34335, 206491,
    89755, 8470, 38761, 129513, 119369, 9650, 214463, 2778, 180544, 9688, 125218, 137987, 33729,
    113374, 175293, 172859, 125500, 121845, 52027, 101996, 80846, 73187, 98182, 100186, 120999,
    154629, 92098, 26529, 193691, 9783, 66376, 19205, 198746, 9254, 32212, 19833, 146715, 175765,
    46699, 121426, 26666, 84957, 214402, 109265, 84724, 89915, 47504, 61153, 10081, 105913,
    183800, 32579, 20219, 73933, 53811, 19359, 9486, 212505, 10195, 96828, 52957, 96836, 155871,
    190131, 173210, 23135, 170546, 40785, 67050, 202054, 60698, 73686, 114226, 106815, 32716,
    138244, 214474, 170956, 214490, 106853, 214499, 94062, 214525, 214538, 72093, 214546, 166158,
    97133, 117209, 177830, 214420, 173388, 100046, 174133, 166282, 135530, 139645, 212919, 191893,
    214562]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [47, 12, 31757, 100709, 31224, 118310, 151012, 170153, 29580, 124839, 44357, 31202, 81658,
    66030, 34121, 149929, 41020, 22765, 214377, 60997, 41397, 164774, 134773, 42494, 115560,
    71557, 117900, 211737, 174824, 175242, 136208, 115086]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [31757, 59102, 47, 22351, 31202, 146641, 66030, 22765, 41374, 79777, 51794, 41397, 164774,
    214577, 211737, 174824, 148623, 191360, 5938]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [47, 72365, 22813, 100709, 172722, 31224, 6941, 118310, 141773, 7145, 192211, 6959, 44415,
    146641, 96042, 125167, 41350, 96774, 95883, 45610, 65926, 42400, 125118, 86468, 60761, 30973,
    69061, 72910, 134161, 69417, 214377, 121297, 77096, 42217, 120023, 52770, 214599, 120086,
    67150, 181119, 201086]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [12, 72365, 100709, 39820, 31224, 100368, 118310, 50402, 34011, 72666, 146641, 22874, 85669,
    51390, 22813, 81658, 149929, 41020, 22765, 134287, 107107, 42103, 45610, 64071, 100161, 18208,
    2682, 42400, 72436, 17586, 86470, 60761, 44988, 30973, 129326, 120811, 41350, 69417, 9060,
    28759, 73166, 120023, 52770, 42494, 115560, 90949, 126973, 195080, 214617, 175242, 214635,
    214648]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 31757, 29, 100709, 95796, 135850, 234, 29352, 50402, 38546, 40902, 22874, 28388, 31224,
    34011, 64060, 100368, 124946, 72666, 42016, 113296, 44347, 146641, 105886, 192246, 95855,
    97979, 51205, 51184, 172791, 124839, 42400, 1251, 72672, 7957, 25566, 30973, 23166, 60038,
    18208, 45122, 31356, 41020, 22765, 134287, 60997, 18589, 40036, 188652, 81658, 200715, 172865,
    1672, 38960, 101996, 193476, 125291, 92194, 26666, 79823, 142304, 12020, 138225, 35175,
    170639, 54548, 119036, 42103, 18023, 42236, 100161, 26382, 118265, 60212, 7458, 96404, 149929,
    45258, 189739, 1339, 164211, 96213, 25911, 25929, 23026, 91891, 99348, 184482, 170220, 1996,
    179805, 2855, 140362, 92035, 121879, 2221, 151940, 120979, 92098, 26529, 8578, 45896, 109265,
    84724, 64491, 102800, 69227, 183800, 26204, 32587, 3259, 42494, 46232, 66932, 79045, 47134,
    96752, 115560, 90949, 212505, 136931, 66509, 184333, 182466, 195080, 20406, 73686, 19529,
    121600, 137946, 183593, 26923, 176297, 138244, 194187, 190943, 55821, 212531, 211386, 193856,
    211398, 37112, 163198, 161224, 113124, 174790, 211737, 177830, 6049, 6140, 175242, 211787,
    168214, 136208, 104715, 212782, 68543, 57398, 214362, 214648]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [6849, 72365, 16825, 24097, 17290, 63766, 68969, 150470, 141092, 40428, 72825, 151796, 24272,
    8319, 25719, 71065, 151012, 44357, 170153, 32008, 79942, 53541, 61203, 87397, 38568, 68810,
    41145, 141750, 125118, 87419, 91802, 66030, 45678, 121845, 60928, 176828, 38982, 19163,
    136920, 53932, 70434, 79494, 94062, 212436, 135393, 171632, 165997, 166290, 114180]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47, 6849, 63766, 78728, 17290, 67973, 28488, 40428, 179108, 151012, 44357, 146806, 170153,
    64071, 38568, 1048, 91802, 25719, 68454, 45396, 176828, 193691, 41397, 134773, 73933, 214436,
    166158, 174824, 214665, 135530]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [72365, 39820, 86148, 78728, 17290, 29580, 22813, 16938, 140246, 150470, 151796, 8036, 72436,
    136071, 146806, 76868, 156709, 170153, 180756, 17783, 173997, 29524, 60761, 69061, 59830,
    25719, 87397, 64071, 68810, 107668, 174485, 18345, 86470, 87419, 113169, 194049, 112386,
    125500, 113849, 121276, 79777, 100839, 105896, 2345, 89915, 120068, 73933, 68144, 214436,
    156638, 121564, 23135, 99739, 79494, 99529, 42115, 214672, 212826, 214700, 14375, 135530,
    214635, 212919]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [72365, 39820, 126885, 63766, 141092, 16938, 68969, 17290, 140291, 40428, 140246, 22813, 8036,
    76868, 72436, 136071, 8319, 71065, 141750, 2065, 79942, 64071, 64271, 38568, 41127, 68810,
    17970, 45089, 18345, 7256, 121207, 23302, 121276, 2943, 122289, 112850, 79777, 38982, 46566,
    183284, 92665, 120070, 2374, 73933, 11916, 23135, 79494, 99529, 182596, 212826, 146881, 14375,
    104676, 214717, 212052, 212919]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [29, 167712, 72365, 63754, 39820, 39832, 65838, 31224, 279, 42011, 59217, 25077, 76868, 7084,
    43439, 154, 50402, 78728, 146641, 17297, 209, 40524, 78333, 16938, 150493, 34222, 141241,
    195324, 118310, 7370, 108788, 97841, 70952, 72868, 34139, 183006, 59602, 22874, 50718, 59625,
    42180, 214721, 29445, 100368, 17430, 194697, 175035, 174425, 24129, 66049, 193560, 25946,
    180748, 106399, 60329, 194026, 162778, 73039, 91647, 188671, 85669, 184238, 207012, 59742,
    41230, 107668, 42400, 60761, 98156, 91849, 44857, 137809, 34487, 68810, 118257, 96014, 45610,
    66134, 72436, 18345, 96404, 189739, 26382, 22957, 990, 43492, 44927, 96213, 1273, 31334,
    193595, 86470, 38725, 112381, 114284, 64071, 18208, 7957, 24535, 96059, 96232, 40543, 38577,
    17970, 45270, 1383, 9003, 121718, 2696, 121772, 1885, 69417, 213166, 102490, 24584, 121207,
    125500, 61456, 51563, 121879, 122289, 53811, 71522, 212505, 31011, 23507, 136931, 82389,
    141956, 170533, 96828, 74004, 26829, 96858, 54509, 61799, 125736, 54045, 85737, 142224, 19576,
    89755, 8470, 201132, 86392, 89802, 119369, 34947, 18985, 115327, 71120, 38668, 114259, 193637,
    51691, 71152, 46400, 1937, 173726, 99348, 172859, 91977, 73166, 157287, 179743, 198852, 43659,
    120979, 200898, 1729, 26529, 24631, 45896, 121297, 65451, 73355, 121316, 32212, 19833, 213151,
    51903, 184829, 26666, 47446, 84957, 185033, 89915, 120068, 71491, 99618, 214737, 39052,
    183318, 52881, 175325, 145681, 11448, 26853, 71586, 24434, 175900, 54078, 54128, 214756,
    53285, 122122, 182343, 137946, 183595, 10577, 106815, 67056, 119036, 26929, 82542, 99527,
    138244, 120363, 81690, 214772, 193613, 9650, 87707, 125218, 1507, 28759, 213208, 192495,
    42452, 121226, 170291, 175923, 28137, 213225, 183061, 26499, 45832, 38817, 60997, 8570, 8586,
    51748, 193691, 45975, 102504, 98269, 52184, 168047, 51825, 32043, 34795, 105852, 76973, 69484,
    46076, 149898, 19878, 97632, 193703, 64491, 201769, 2374, 152037, 105913, 142304, 32587, 3259,
    40083, 11916, 66932, 47134, 179542, 68144, 190329, 195176, 183362, 122017, 43753, 35128,
    107355, 185206, 11569, 18704, 60598, 108566, 53262, 11652, 1996, 9126, 155368, 108885, 214797,
    69449, 38954, 79777, 52073, 73187, 41259, 192503, 151940, 24615, 68614, 125131, 114474,
    102228, 53554, 198746, 45510, 214805, 46059, 87720, 86460, 184799, 147756, 69542, 214823,
    66126, 121033, 71640, 88220, 214841, 109669, 214859, 214871, 214894, 54850, 54892, 213366,
    54943, 109769, 214490, 188383, 86838, 192722, 213429, 190516, 194842, 208878, 214901, 214913,
    55135, 190560, 85284, 194848, 214939, 214958, 214969, 214976, 214993, 209998, 215016, 215027,
    215044, 116297, 215064, 110094, 215073, 215094, 215119, 20710, 126127, 215120, 185788, 215139,
    110182, 215156, 158945, 20782, 110210, 129069, 215170, 110231, 83351, 5078, 188579, 79259,
    143372, 213672, 215197, 215214, 193870, 190997, 215219, 213704, 215246, 145994, 93672, 215251,
    196005, 48259, 5327, 191022, 143625, 160947, 215267, 191024, 215294, 168556, 196074, 158768,
    14084, 215298, 116756, 196099, 98464, 43109, 143850, 215325, 123000, 56371, 162828, 21351,
    184346, 199394, 14290, 215339, 193543, 208045, 192925, 183429, 149648, 132333, 215350, 215370,
    173388, 211769, 215380, 176363, 215405, 211817, 104638, 135530, 49125, 100057, 104765, 211904,
    104823, 57236, 123861, 193991, 72211, 191514, 107017, 144521, 33876, 215417, 215436, 199653,
    195292, 172040]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [195300, 215444, 195001, 215462, 212012, 212919, 200541, 154014, 215474, 214070, 215497, 173518,
    188210, 215511, 57931, 144902, 76208, 215534, 197665, 161812, 215551, 91221, 174886, 215553,
    215580, 174229, 215588, 215602, 215623, 205967, 215644, 215662, 198165, 214167, 16093, 160317,
    98716, 95399, 40839, 58113, 16194, 215666, 191916, 215687, 215701, 209268, 95539, 215722,
    112186, 215729, 187046]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [31757, 12, 44108, 95796, 100709, 137403, 44347, 68969, 7043, 76899, 78583, 7275, 70601, 16917,
    72666, 22813, 99313, 140291, 34011, 79457, 106609, 234, 135888, 118446, 114303, 172791,
    117578, 8036, 8017, 192246, 140246, 45122, 7217, 34017, 51092, 31356, 1295, 24289, 18023,
    64271, 30973, 1251, 41020, 22765, 60444, 2069, 145502, 19092, 87419, 168829, 77185, 99389,
    174293, 140362, 92051, 183050, 192368, 23337, 42494, 66955, 130193, 12021, 73686, 190222,
    54549, 121600, 100829, 79494, 7759, 95960, 79613, 119184, 60038, 18307, 18245, 40310, 118420,
    45258, 170074, 175842, 1339, 96117, 160024, 7256, 45660, 127538, 160357, 2121, 51523, 113891,
    66736, 64227, 112850, 173740, 45821, 99013, 201875, 189869, 125291, 46566, 108610, 125606,
    26645, 2345, 79823, 46874, 92665, 109265, 3151, 84724, 41444, 146962, 211192, 26204, 23498,
    109297, 96752, 90949, 29722, 201353, 71578, 66509, 201788, 200243, 67050, 175976, 195080,
    121083, 138225, 35175, 61224, 62023, 176297, 121637, 194187, 47965, 212826, 110570, 146881,
    188103, 193879, 106149, 196023, 215752, 48368, 215775, 215787, 14375, 28878, 214617, 15052,
    175242, 171902, 174865, 215803, 215810, 212679, 75833, 157023, 153993]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [33532, 24013, 141092, 22263, 126885, 31435, 29352, 22411, 124946, 78285, 64060, 124839, 51205,
    38517, 33685, 51390, 146806, 32008, 129255, 42583, 40032, 29179, 78742, 22822, 28937, 23166,
    59987, 60296, 1168, 25929, 77175, 42432, 91891, 2855, 125581, 138086, 8887, 26558, 138560,
    54381, 35356, 200965, 96727, 115560, 46279, 12014, 42103, 93032, 110613, 215836, 211590,
    215845, 211787, 173829, 136208, 57398]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [33532, 24013, 87397, 41113, 22411, 64060, 25197, 31435, 124839, 158487, 156709, 51205, 33685,
    136071, 146806, 38517, 151796, 189848, 174485, 17783, 29524, 69061, 18920, 59830, 175276,
    22854, 86148, 113621, 29179, 180756, 22822, 91648, 81658, 81479, 60296, 42432, 96246, 113849,
    175056, 125581, 105896, 108035, 140445, 35356, 28209, 215861, 46232, 96725, 86570, 155871,
    126973, 12014, 99706, 42103, 93032, 79506, 145979, 215882, 211590, 215889, 211787, 215917,
    57398]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [46, 28368, 22263, 41113, 22411, 27940, 68313, 78285, 197509, 158917, 324, 136071, 189848,
    22822, 28937, 44937, 102187, 22854, 28711, 195469, 1573, 174586, 78916, 35356, 215861, 130212,
    145979, 215928, 186239, 193945]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [28368, 33532, 16824, 65008, 22411, 22263, 29352, 158487, 126885, 78285, 34232, 156709, 51390,
    65137, 22854, 158917, 32008, 324, 189848, 71065, 42583, 10900, 19506, 86148, 29179, 28937,
    7768, 25551, 102187, 81658, 125167, 129255, 77175, 195469, 18993, 60906, 2239, 138356, 11165,
    146953, 31059, 42103, 186083, 107157, 117407, 215941, 186668, 172065, 146160]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [44108, 33942, 22251, 28368, 16855, 100709, 16917, 44347, 31435, 27940, 22411, 41113, 87397,
    17022, 86148, 197536, 78583, 38519, 68313, 184598, 149223, 164055, 7145, 31468, 22813, 151796,
    170098, 136071, 28462, 197509, 72847, 51390, 156709, 44237, 59869, 118446, 192246, 172791,
    234, 84400, 96117, 41350, 28702, 28711, 134424, 51092, 60296, 113621, 95960, 183231, 183029,
    18023, 18245, 17783, 173997, 188652, 920, 30973, 129326, 175276, 1295, 22854, 758, 175577,
    26491, 25434, 189726, 200878, 174493, 45122, 118420, 69061, 59830, 168829, 91703, 26427,
    29960, 73178, 91990, 112386, 92051, 26645, 3151, 46915, 146962, 26204, 215861, 130193, 126973,
    12021, 73686, 190222, 82509, 54549, 121600, 93030, 180764, 42236, 120841, 41127, 60212, 65926,
    164256, 40308, 45184, 102187, 45258, 170074, 90718, 1251, 25703, 120811, 120816, 72910, 25749,
    51911, 25961, 60772, 180779, 194660, 61352, 135978, 2778, 137987, 99389, 43647, 99403, 34626,
    107207, 174586, 113891, 66736, 125526, 162948, 52470, 72480, 107279, 192346, 194220, 138356,
    140445, 9226, 206506, 86266, 51575, 77096, 52521, 174465, 121923, 46699, 19859, 215966, 98280,
    141896, 121426, 11074, 61674, 35356, 3166, 52239, 114573, 52770, 211192, 10156, 118517,
    215971, 85004, 66955, 96752, 90949, 86570, 114328, 52864, 3857, 19360, 201353, 71570, 156638,
    190131, 192635, 12014, 170546, 107107, 35175, 18763, 26923, 78496, 203175, 102622, 71677,
    121637, 170980, 214499, 192861, 186059, 193348, 118639, 145979, 215989, 196023, 186239,
    101356, 93832, 123068, 211590, 117407, 211980, 33148, 216011, 216019, 216043, 214203, 114116,
    191933, 214562]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [31757, 33532, 95796, 24013, 70601, 99313, 96135, 7043, 34011, 72666, 135888, 7275, 8319, 91412,
    64060, 87419, 160024, 41020, 22765, 145502, 114226, 79494, 22822, 119184, 24289, 1787, 46395,
    136266, 136735, 31356, 1069, 81479, 59651, 18920, 33685, 7217, 78887, 68470, 34671, 40053,
    30008, 79823, 92665, 84724, 96774, 10195, 121564, 176297, 194187, 215882, 214617, 214648]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [46, 33532, 64060, 95796, 70601, 192211, 28444, 96135, 129276, 172722, 50504, 50350, 382,
    135888, 95883, 125118, 78887, 120023, 96042, 1787, 25399, 29524, 31356, 81477, 18920, 7217,
    125167, 34335, 145456, 38761, 79576, 125472, 216056, 30008, 216070, 96599, 96774, 10195,
    183391, 27823, 199950]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [12, 16815, 46, 63806, 70579, 135888, 25551, 41020, 78911, 42432, 8787, 78916, 173079, 216080,
    48243, 171505, 158046, 215752, 193945]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46, 31757, 12, 95796, 70601, 96135, 158917, 189848, 140246, 324, 25197, 70579, 25551, 87419,
    72760, 160024, 41020, 22765, 19092, 216056, 78916, 79823, 92665, 96333, 32548, 173079, 130212,
    194187, 146881, 98463, 215752, 193945]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [31757, 12, 46, 59122, 28368, 169382, 63806, 78583, 22409, 6988, 16917, 68313, 42342, 7145,
    16824, 444, 158917, 136071, 24026, 478, 41113, 197509, 27940, 42329, 189848, 120688, 70579,
    22813, 70634, 44529, 118446, 125016, 72666, 59356, 70990, 187729, 28504, 25551, 78220, 184702,
    134424, 40308, 120774, 125118, 102187, 73149, 1295, 193040, 43647, 91990, 118290, 189726,
    42236, 65939, 64271, 72760, 200878, 44937, 46395, 25896, 18037, 17783, 45122, 1069, 175842,
    1220, 91648, 45069, 96117, 160024, 59830, 129326, 137833, 25215, 216107, 66088, 121199,
    194049, 190059, 174586, 145502, 113891, 216056, 162948, 112850, 180874, 174626, 105896, 35356,
    79823, 92665, 65492, 52239, 96599, 96333, 32548, 81865, 185141, 74265, 215971, 81896, 114328,
    10208, 162360, 164976, 163409, 42738, 193618, 194113, 192458, 187878, 194187, 192861, 119482,
    190946, 193348, 119266, 131395, 146881, 216119, 215989, 193929, 216141, 186239, 193945, 93832,
    216158, 191438, 132651, 123895, 194011]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [22263, 100709, 95796, 30867, 78285, 44347, 140246, 382, 28937, 51092, 7458, 31346, 87419,
    90718, 30973, 140291, 758, 19092, 211192, 145979]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16815, 30867, 44347, 368, 50723, 90718, 758, 29960, 175577, 8787, 52864, 158046]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [16815, 22263, 63733, 368, 33640, 50723, 25703, 758, 141837, 34714, 52864, 158046]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [22263, 95796, 30867, 68969, 22312, 78285, 59204, 124839, 368, 28937, 120849, 50723, 31346,
    87423, 30973, 2848, 118480, 134763]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [31757, 12, 59122, 28368, 100709, 95796, 16824, 137403, 22263, 68969, 22409, 42329, 87397, 6990,
    76899, 16917, 7275, 158917, 7871, 126885, 27940, 78285, 156709, 99313, 24026, 167730, 140291,
    135888, 72666, 22813, 25197, 108834, 120688, 65137, 59356, 189848, 51390, 71065, 125016, 234,
    8036, 70990, 324, 22854, 192246, 187729, 28937, 125167, 41180, 149843, 40308, 25551, 1251,
    1295, 41020, 42583, 92034, 189726, 46395, 31346, 102187, 30973, 22765, 77185, 28917, 192317,
    60444, 2121, 145502, 92051, 78916, 112850, 54549, 180764, 119184, 200878, 174493, 44937,
    65926, 7768, 25896, 164256, 120774, 188644, 45192, 87423, 175842, 44987, 160024, 137833,
    129255, 195469, 99389, 163701, 66088, 190059, 174586, 113891, 60906, 162948, 140362, 72480,
    45749, 38941, 194220, 105896, 121280, 189594, 138356, 108610, 19761, 35356, 118480, 79823,
    92665, 81865, 33832, 134763, 43668, 81896, 52823, 67007, 162360, 164976, 3857, 127900, 3428,
    200140, 42738, 174084, 109035, 142182, 193618, 54024, 190113, 137647, 19433, 114201, 39194,
    190131, 200247, 90768, 175976, 195080, 54181, 35899, 190208, 79494, 194187, 192861, 216166,
    119266, 69906, 146881, 216119, 186087, 77724, 193879, 196023, 107986, 215752, 186239, 193945,
    21142, 215787, 123222, 195190, 216158, 195149, 183488, 191438, 211893, 195250, 216186, 216197,
    216214, 117407, 195272, 189372, 194978, 189670, 75833, 157023, 186668, 172065, 195035]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [46, 30867, 135850, 70601, 78583, 124839, 50900, 422, 259, 78659, 34011, 98138, 34232, 117582,
    187341, 118446, 140246, 51092, 18311, 168829, 68015, 8792, 174301, 10900, 11165, 146953,
    186000, 56007]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [46, 30867, 169382, 70601, 78583, 478, 197509, 68313, 118446, 117582, 758, 43647, 140246,
    184702, 51092, 18307, 45122, 216056, 52770, 114328, 93832]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [46, 30867, 169382, 124839, 78583, 478, 259, 197509, 136071, 422, 41111, 118446, 43647, 118290,
    184702, 120849, 120752, 129326, 168829, 68015, 43625, 8792, 114328, 119482, 190946, 93832]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [169382, 135850, 22502, 470, 124839, 28504, 7043, 259, 34011, 78659, 59411, 22524, 194718,
    167786, 17144, 68015, 28725, 422, 41111, 120849, 17735, 98138, 17349, 8792, 23166, 8266,
    18311, 69061, 45069, 34232, 68313, 117582, 8164, 43625, 53530, 100776, 46471, 194067, 114503,
    52705, 11165, 146953, 92835, 118737, 54127, 190285, 93412, 119482, 5304, 197205, 191465,
    194965, 216236]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [31757, 12, 22263, 100711, 68969, 135850, 29352, 126885, 24026, 137403, 152, 209, 7043, 78275,
    65838, 167730, 149842, 22502, 80702, 22608, 34011, 22805, 124839, 135888, 78728, 187729, 7084,
    59356, 78333, 24097, 34232, 140301, 127432, 76868, 17430, 187745, 40902, 59475, 141257, 22433,
    7340, 29445, 17375, 99315, 16917, 17022, 600, 44587, 108578, 31887, 216248, 72910, 117582,
    187341, 8017, 28937, 23166, 71065, 8036, 68454, 125016, 8413, 120502, 175825, 216269, 91849,
    44857, 22765, 44907, 188652, 96232, 26382, 7768, 173990, 100407, 59782, 2164, 42583, 121879,
    100776, 195500, 18311, 95989, 120799, 45089, 141750, 108781, 164211, 98173, 60411, 99389,
    174301, 140362, 46446, 53492, 68612, 189869, 46566, 34996, 1787, 31356, 96404, 43492, 175842,
    129255, 7256, 46400, 77185, 10865, 91961, 28919, 35251, 8777, 157287, 66736, 72480, 53504,
    151942, 183063, 24613, 183671, 23337, 65449, 108610, 87419, 91720, 18993, 33733, 24586, 35268,
    193663, 45845, 65238, 138082, 176466, 142140, 26558, 114284, 34348, 203709, 200724, 8879,
    164715, 182317, 77975, 192560, 20096, 119728, 81831, 183164, 3166, 182273, 26732, 211289,
    147693, 213044, 10167, 200965, 145568, 151052, 109297, 24693, 159126, 212505, 73963, 109405,
    92835, 43751, 71300, 88166, 90116, 114201, 182466, 216276, 93412, 100829, 88255, 99529,
    138286, 96383, 54227, 125851, 79475, 122373, 125380, 162382, 93114, 88318, 66828, 176409,
    201165, 69493, 138150, 101116, 117831, 20076, 194749, 174019, 109246, 82237, 52653, 134545,
    61694, 54390, 185033, 101197, 174551, 41444, 46923, 150369, 11161, 26766, 33847, 47134,
    109356, 67007, 71530, 68174, 73971, 141958, 197629, 26775, 74004, 216303, 130327, 211208,
    127900, 69621, 92899, 96868, 40118, 39942, 197779, 200140, 35564, 183362, 200222, 52331,
    101743, 41518, 216310, 106006, 90099, 180986, 92950, 204060, 88202, 112546, 113239, 138224,
    183593, 26943, 42103, 121633, 216330, 88030, 190145, 2563, 19560, 53422, 26330, 216337,
    112441, 93101, 24825, 39303, 11798, 190254, 213082, 100328, 152843, 201020, 116509, 211364,
    13698, 216361, 146868, 147350, 119460, 216374, 107413, 195108, 213601, 65666, 165692, 216393,
    197868, 102025, 47975, 110537, 201819, 213672, 212826, 110613, 114792, 110671, 216404, 201050,
    193856, 216424, 213704, 215246, 146881, 67340, 216433, 56007, 186108, 193879, 143541, 201402,
    216141, 110755, 215752, 5330, 118104, 72047, 48346, 211430, 14051, 158768, 5396, 21211, 43050,
    158136, 116854, 216458, 37056, 136173, 216472, 161027, 99949, 157051, 143981, 216483, 216499,
    214525, 176565, 216525, 216530, 213733, 144064, 104127, 32933, 28878, 215845, 5628, 212859,
    21487, 212880, 139417, 186338, 212905, 62754, 162615, 216558, 186363, 216562, 216578, 216594,
    201061, 211687, 144232, 216613, 81297, 216633, 139460, 62902, 48810, 163341, 216654, 216658,
    14880, 68501, 150766, 216675, 112700, 191353, 14973, 199544, 175242, 41710, 149678, 200468,
    148693, 111476, 199570, 104638, 215803, 212679, 216158, 100075, 195149, 183488, 211893,
    201271, 195250, 191465, 168659, 189372, 108513, 215436, 216236, 157023, 31126, 139657, 57398,
    37712, 33167, 195035, 212919, 200541, 216702, 196352, 139744, 111624, 216711, 216726, 49229,
    216739, 212955, 43798, 144768]
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -2, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [29, 44108, 16824, 30860, 118221, 95796, 97484, 188274, 141092, 234, 158467, 31224, 212450,
    25167, 63937, 140246, 41042, 25102, 59231, 28388, 65008, 91542, 78583, 96025, 162935, 50900,
    195342, 29367, 40418, 17378, 124956, 156438, 51205, 44721, 119188, 784, 41113, 22995, 32008,
    78659, 183035, 40462, 73151, 125063, 175271, 28711, 189726, 17970, 120774, 45140, 51184,
    160359, 10900, 213100, 52493, 23168, 100148, 24522, 65339, 168829, 73107, 25215, 41012,
    200675, 184482, 136604, 107052, 2855, 51531, 9726, 26529, 164574, 129454, 114503, 183284,
    41475, 109508, 69380, 45610, 183230, 17719, 96014, 59987, 38731, 69070, 81658, 96117, 68015,
    198789, 65396, 128911, 121203, 170291, 92061, 38982, 18570, 113325, 201875, 193484, 51775,
    92669, 3151, 86690, 120032, 102425, 190090, 146953, 172951, 105917, 28250, 146988, 66955,
    114332, 12012, 53175, 150577, 175978, 195072, 157384, 35189, 119058, 121601, 152099, 93032,
    138240, 125828, 82111, 213066, 42050, 2598, 2616, 40606, 122221, 155919, 92524, 96936, 140389,
    69248, 75101, 216756, 152962, 182597, 48043, 186083, 211398, 72601, 21102, 93808, 216768,
    123265, 166039, 212622, 194430, 216798, 33864, 216800, 204971, 188515, 75704, 75718, 173828,
    136208, 15238, 172065, 181896, 37730, 72273, 37765, 216820, 111651, 212113, 212729]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [39789, 64955, 70702, 17229, 31435, 25048, 43920, 50402, 192212, 168387, 34446, 31423, 70601,
    72666, 29539, 18225, 18292, 41180, 53541, 167192, 970, 45021, 81432, 44489, 46311, 7759, 1100,
    60026, 24554, 212141, 53530, 101647, 2977, 121011, 51816, 26644, 211192, 151225, 178376,
    66933, 164616, 196889, 170539, 130107, 23133, 10493, 152082, 176289, 122148, 157495, 211323,
    29893, 36743, 213108, 182613, 123527, 211674, 212261, 76008]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [39789, 64955, 31435, 43920, 146641, 155322, 50402, 259, 31423, 72666, 41127, 41374, 38517,
    167192, 119816, 44347, 18023, 970, 41145, 137838, 182978, 18292, 77056, 125291, 53541, 211192,
    64052, 170078, 189743, 1237, 98972, 210908, 53530, 2977, 51816, 2317, 72502, 151225, 164616,
    211221, 130107, 23133, 10493, 152082, 176297, 192654, 212939, 211323, 29893, 87494, 82151,
    29761, 36743, 182613, 157876, 64813, 211674, 76008]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [167712, 259, 50402, 42331, 320, 155322, 194718, 72666, 25048, 41374, 41180, 25434, 24554,
    192246, 29539, 167786, 76899, 7759, 189743, 65137, 185004, 96197, 41127, 22919, 18225, 45021,
    81432, 17735, 60761, 1251, 81178, 121861, 35290, 2914, 2317, 193691, 72502, 211221, 194813,
    121084, 53285, 176297, 213108, 216845, 194432]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [72365, 64955, 39789, 42331, 70702, 25048, 17229, 50402, 192212, 44507, 34446, 194718, 124870,
    31423, 259, 127409, 541, 41165, 72448, 41180, 167192, 18225, 192246, 29539, 167786, 25434,
    81432, 24554, 119816, 80752, 8266, 22919, 38610, 1100, 45021, 18037, 17735, 189743, 185004,
    51816, 130107, 152082, 121084, 192650, 138597, 46311, 216853, 36743, 213108, 216845, 5694,
    123527, 216878, 166324, 6708]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [29, 44108, 95796, 39820, 234, 158467, 50402, 31224, 279, 63937, 140246, 146641, 120519, 96025,
    72666, 65008, 25102, 59217, 17026, 17378, 34109, 28388, 91542, 78583, 106623, 51452, 212787,
    97855, 34017, 100368, 192246, 22995, 51205, 118446, 28711, 41374, 32008, 183035, 1251, 78742,
    119184, 41127, 17719, 118257, 45068, 17970, 189743, 81658, 168829, 41020, 51184, 160357,
    145502, 77056, 40032, 18023, 68810, 23168, 100148, 69015, 60761, 1339, 65339, 1273, 25215,
    96059, 60444, 2065, 2855, 2121, 9726, 38982, 120979, 38817, 26529, 96156, 216889, 11072,
    211192, 26204, 216904, 183318, 12021, 119036, 79494, 195365, 11718, 87494, 82151, 29179,
    45610, 95952, 38577, 59987, 7458, 193595, 44927, 68015, 137809, 25929, 77175, 192495, 65398,
    1996, 170291, 1672, 51523, 45821, 201875, 68120, 105921, 9775, 180958, 96557, 97632, 216927,
    92665, 3151, 72502, 142390, 10156, 32587, 146988, 100508, 66955, 23490, 96752, 30105, 182432,
    170533, 71578, 12012, 53175, 175976, 195080, 53285, 119058, 176297, 67056, 192654, 42050,
    86109, 155919, 108090, 159295, 131384, 211398, 103881, 93767, 21102, 186250, 168546, 216943,
    14375, 104153, 146720, 216951, 212622, 80272, 194430, 212648, 216967, 182697, 194432, 173360,
    33864, 216800, 106982, 188515, 123721, 136208, 215810, 68543, 215444, 23836, 195001, 27625,
    216976, 136033, 129168, 216993, 97239, 175439, 212719, 212729]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [30860, 97484, 141092, 31435, 25167, 64052, 119816, 156438, 162935, 64955, 41113, 212450, 50900,
    120650, 44347, 40418, 29367, 41042, 124956, 114303, 43920, 125063, 175271, 34335, 10900,
    125606, 43447, 970, 45258, 170078, 137838, 73107, 170220, 46531, 164574, 51816, 125828,
    109508, 29893, 69380, 69248, 78659, 120774, 98972, 69070, 98138, 45270, 136604, 107052,
    128911, 2943, 210908, 101647, 2977, 113325, 3039, 52493, 114503, 183284, 86690, 102800,
    151223, 32571, 28250, 217008, 164616, 192438, 121601, 9574, 93032, 82111, 213066, 41579,
    74120, 122221, 170671, 112459, 48043, 186083, 123265, 211674, 33070, 6154, 211787, 75696,
    15238, 172065, 76008, 39538, 217033, 212074, 193010, 212113]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [42307, 72365, 141092, 44217, 31435, 24045, 38517, 17203, 50900, 44347, 40418, 29367, 84400,
    212450, 120650, 25167, 64052, 76899, 124946, 146808, 114303, 65854, 120684, 99013, 46531,
    193691, 93032, 51092, 24289, 31334, 25877, 45122, 22957, 45258, 170078, 24535, 98972, 45270,
    59801, 136073, 172791, 99348, 2943, 210908, 2977, 3039, 125606, 138560, 183284, 109265, 64491,
    102800, 32571, 3259, 96727, 53928, 121601, 10577, 74120, 18832, 173231, 122221, 170671,
    217055, 182596, 162491, 215339, 211590, 15052, 6154, 211787, 104676, 217071, 76008, 39538,
    217033, 212074, 212104, 212113]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [167712, 72365, 141092, 22411, 167786, 16824, 42331, 259, 50900, 106399, 120650, 422, 25197,
    108788, 324, 76899, 65137, 25561, 125167, 158917, 189848, 10900, 173210, 54549, 78659, 66134,
    40310, 42400, 45122, 25551, 118420, 102179, 170074, 24535, 98138, 1295, 195469, 61449, 112394,
    8792, 121861, 179743, 38941, 101647, 2239, 193691, 86690, 89915, 64491, 142304, 3259, 217008,
    52823, 162360, 201353, 54128, 10577, 186087, 184346, 215775, 215339, 216845, 217087, 15052,
    75833, 172065]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [167712, 97484, 30860, 188274, 141092, 16824, 25167, 42331, 320, 167786, 41111, 259, 29367,
    50900, 76899, 25434, 125063, 158917, 146808, 65137, 64052, 98138, 10900, 193691, 173210,
    78659, 17735, 25551, 45140, 24535, 73151, 69070, 34335, 136604, 107052, 81178, 128911, 8792,
    121861, 179743, 35290, 142110, 2239, 113325, 114511, 183284, 86690, 89915, 52265, 28250, 3259,
    147408, 32613, 121599, 121601, 48043, 186087, 199352, 184346, 215339, 216845, 15052, 6154,
    75696, 201220, 172065]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [167712, 70290, 72365, 16824, 39820, 97484, 95796, 42331, 50402, 31224, 259, 59411, 167786,
    72666, 7275, 50669, 189686, 234, 76899, 201256, 179950, 42011, 87397, 50900, 100368, 422, 324,
    59510, 65137, 140246, 78659, 25197, 17144, 192246, 120688, 194718, 1295, 8164, 25338, 98138,
    68015, 108788, 158917, 189848, 51390, 200861, 25434, 119184, 65032, 32008, 118257, 38577,
    17735, 1251, 66071, 92034, 10900, 194067, 155330, 189726, 1019, 17970, 193595, 22957, 25551,
    69015, 60761, 102179, 189743, 195469, 127525, 217089, 8792, 145502, 53530, 112850, 185004,
    194220, 120979, 194757, 46578, 26030, 189594, 52823, 217118, 192458, 39194, 93382, 54549,
    45610, 95952, 41127, 8266, 22919, 44937, 7458, 120774, 86468, 24535, 73151, 44927, 160024,
    1273, 25215, 91889, 173726, 192495, 1996, 81178, 60444, 61449, 170291, 112394, 1672, 121861,
    9726, 125526, 2239, 38982, 217123, 60959, 105921, 193691, 19761, 179880, 9865, 117809, 102760,
    114511, 89915, 193703, 52705, 120032, 146953, 142318, 3259, 114332, 71578, 3428, 26829, 85016,
    109035, 142182, 159147, 54025, 137647, 35879, 159092, 69363, 54078, 93318, 129710, 173210,
    195080, 194813, 53285, 176297, 79494, 79259, 116649, 186087, 93767, 5304, 143643, 193945,
    108377, 199352, 21172, 196074, 217136, 131536, 217165, 162828, 184346, 217181, 216845, 147164,
    161436, 139558, 15052, 37482, 201220, 195243, 197223, 193991, 101808, 189670, 195300, 186668,
    172065, 195001]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [44108, 29, 30860, 188274, 146641, 65008, 24554, 51205, 163656, 17026, 28711, 29367, 183035,
    81658, 34335, 17349, 18225, 81432, 45140, 38731, 125167, 157263, 65396, 136604, 107052, 51531,
    213100, 125578, 26529, 66955, 183318, 102912, 175976, 70460, 119058, 121599, 195981, 21102,
    181896]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [44108, 29, 40524, 146641, 106399, 25077, 17026, 108834, 189763, 40310, 168829, 125167, 73747,
    26529, 51484, 31334, 174493, 25896, 137833, 163701, 65398, 51523, 2149, 78916, 45896, 192368,
    217008, 66955, 82389, 183318, 201353, 90768, 60598, 175976, 70460, 217192, 119266, 217214,
    191198, 215941]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [29, 59122, 169382, 40524, 188274, 6990, 106399, 25077, 146641, 470, 17026, 108834, 17349,
    189763, 31334, 46393, 25896, 40310, 125167, 41180, 73747, 26529, 51484, 174493, 45106, 18225,
    81432, 50865, 990, 137833, 107097, 43625, 192317, 71181, 2149, 162948, 45739, 45749, 125578,
    192370, 82389, 183318, 145681, 190329, 42738, 10405, 10418, 90768, 60598, 175976, 70460,
    119482, 217214, 123222, 191198, 216186, 181896]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [59122, 30860, 188274, 68997, 106399, 6990, 163656, 24554, 17026, 127409, 125167, 17349, 108834,
    64309, 189763, 41180, 45749, 78553, 18225, 25896, 188316, 70460, 51484, 174493, 38610, 45106,
    81432, 50865, 184645, 69070, 65339, 7232, 18011, 157263, 192317, 71181, 2149, 78916, 45739,
    115224, 213100, 125578, 25822, 200105, 109586, 137628, 82389, 130312, 2465, 174095, 10405,
    101254, 175978, 121599, 119482, 195981, 191311, 217217, 166335, 181896, 126528]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [29, 167712, 72365, 16824, 30860, 97484, 95796, 188274, 42331, 25048, 31224, 259, 17229, 59411,
    17026, 76899, 50900, 234, 155322, 42011, 320, 72448, 192246, 194718, 29367, 108788, 17349,
    100368, 105866, 41180, 163656, 24554, 29539, 167786, 40879, 98138, 28711, 32008, 25434,
    188316, 119188, 189726, 200879, 8266, 18225, 120774, 1251, 68015, 200675, 145502, 10900,
    96197, 174485, 38610, 17735, 73151, 189743, 7232, 18011, 34335, 77175, 157263, 136604, 125526,
    113325, 120979, 125578, 189594, 41475, 130316, 39194, 102912, 93382, 54549, 119058, 121599,
    121601, 40462, 22919, 173978, 23168, 17970, 81432, 42400, 25551, 69015, 86468, 45140, 44927,
    69070, 160024, 65339, 25215, 1937, 184482, 107052, 128911, 1672, 51531, 2914, 53530, 115224,
    185004, 213100, 8863, 105921, 51775, 46578, 86690, 88094, 138186, 52705, 120032, 102425,
    190090, 46982, 99594, 167388, 32613, 71578, 107318, 66539, 42277, 2465, 85016, 180906, 24707,
    174095, 109035, 142182, 137633, 71586, 159092, 69363, 192458, 54078, 101254, 93318, 137928,
    12012, 53175, 175978, 195080, 194813, 121084, 93032, 217240, 152962, 79259, 182597, 213108,
    186087, 195981, 199352, 21172, 217261, 217136, 217165, 122995, 123060, 199449, 216845, 15052,
    217217, 217278, 217289, 119161, 137248, 101808, 189670, 75826, 172065, 181896, 72273, 126528]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [44108, 136246, 124870, 31297, 78583, 65008, 140246, 41042, 50588, 118221, 31423, 41165, 51205,
    127409, 183035, 124956, 45106, 80741, 45021, 100148, 18037, 81658, 65396, 170291, 19691, 3151,
    28213, 146988, 201783, 185400, 130107, 48043, 157892, 173828, 15238]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [44108, 65008, 41042, 87397, 50588, 140246, 7275, 158917, 51205, 127409, 183035, 65137, 59987,
    100148, 60761, 81658, 65396, 170291, 121861, 101047, 19691, 26529, 19761, 146988, 66955,
    52823, 70460, 53285, 75101, 216756, 48043, 157892, 5304, 184346, 136483]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [59122, 31297, 124870, 72666, 87397, 7275, 97908, 140246, 17144, 120688, 59510, 158917, 189848,
    188291, 65137, 6990, 127409, 22957, 194067, 51484, 45106, 18037, 193595, 44987, 184645, 1295,
    134478, 1996, 170291, 71181, 78916, 19761, 142318, 200927, 159145, 10405, 185213, 11516,
    173210, 70460, 5304, 184346, 197223]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [44108, 124870, 31297, 65008, 87397, 7275, 50588, 118221, 158917, 188291, 41165, 127409, 45106,
    65137, 80741, 45021, 100148, 18037, 27973, 81658, 41020, 121861, 19691, 19761, 193263, 46901,
    142318, 96759, 136931, 185400, 70460, 75101, 48043, 153162, 184346, 173828]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,4,4) (0,-1,0) (1,0,1) R01.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (0,4,4) (0,-1,0) (1,0,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo2.R01.NegY
