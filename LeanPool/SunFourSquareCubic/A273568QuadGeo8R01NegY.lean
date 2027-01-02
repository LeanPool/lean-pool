/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R01Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R01.NegY
/-- Packed bitset 0 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask0 : Nat := sunMask% [
  "g144/dff99d99dd9d99d99f999bbdfd9f9dbbfbbffd9bfdffffff9b9f9d9ff99df999fdbbbfbf99999ffdd",
  "ddf9fb99f999dfdb9999dg12/dfdddf99999df999fd9b9b9fb9d9fdf9f99dbf9d99b9df99b99b9dfd9f9fb",
  "999b9bfbbfbbbbbbbf9bf9fbf9999ffffffbbfbbfffffffb999f9bf999fb99bf9b999bdffffffb999fffff",
  "fffb9ff99b9999fb999dfbbfbfbddfdfdddddfffdddfddffffdfddffddddffdddddfdffffffddddfffffdf",
  "fddddfdffffffddffffddddfddffdffdfddffddddfdffffffddddffffffffddddfdffffffdfddffdddffdd",
  "9f99ddddddd9ff9f9999f9dfddf9999f99f9d99f9bbfbbb999f999f99999999b9fbbbfb999fbb999dd9bf9",
  "99f99f9f9999999ffffff999dffdfdddf999bf9ffffffb9999f99d9f9dfffbd999fbf99dfb9ffffffffdff",
  "d999fb9fddffdfffffff99fb9bfbfbb999fb9ffffff999fbbg10/bf9f9ff99d9fb9ffffff9f9fffffffff9",
  "99fb9b99fbb9b9fbg152/9fdfdb9ffffb9f9fdbffbfdfdfffdbbf9fdbdf9fdbbfbffb9fffdbff9ffbdf9fd",
  "bbfbfffffffff9f9fdbffdffb9f9fdbdf9fdffffffb9f9ffffffffb9f9fdf9fffdbffbffb9f9fdd9fd9d9b",
  "9dfb99ddd9999f9dfd9f999f9d999d9df9fbbfbb99ddb99ffd9bfffffffbffbb99ddbb999dd9bfbfbfb9bd",
  "f9ddddddg15/ddf99dd99b99dd9ffffffbbfffbfffbffffffff9fd9d9g10/dd9f9ff99f99f9ffffff9ffff",
  "9dfdffdffddddbfbbfb9f99fbff99d99f9ddf9f99f99f99dbffffff9f99ffffffff9f9fdfbfbbff9f99dff",
  "fd9f9dffddd9f9d9f9fd9b99f9b9dffffffbf999f9f99f9ffffff9fdd999fd9999f99f9ffffff9f999b9f9",
  "9d99f999f9f99f9g12/9f9bffdfddddffddddbf99999f999f9fd9f9g145/bffbfbfffffbbffbbbbbfbfffb",
  "fbbffffffbfbffbbfbfbbbbbfbbbfffbbfbbfbbbbbfbbfbbfbbbfbfffbfffbfbbbffbbbffbbfffffffbbff",
  "fffffffbfbfbbbfbfbbbbbfbfbbfffbd9fffd99bff9ffffff99fffdfddffd999ff99d9ff9bbbffbffffffb",
  "f9ff9999ff9fbbfff999ffbffffffffdfffdfdfff999ff9ffffff99ffffdfdffd999ff9f99ff9999fff99d",
  "ff9g144/dbf9bd999db9ffffff99dbbdfd9ff99999b9g12/99bfb9ffddfdbd99f9g12/9999f99f99bf9999",
  "f99999b9ffffff9999ffdfddfdd999bfb999b9ddddff99d9f9g12/9fd9db9f9bfdff9fb99f9bf99f99f9bf",
  "bfbbbf9d99dfdddd9f999fbfbbfb9f999b9f9bff9f999f9fb9f9bfbbbbffffffdfddffffdddddf9d9dff99",
  "9f9fff9fbffbfbg432/d9fdfff9bdffffffffb9fbg15/db9ffffffff99bdffbfbbff9fbfffbbbbff9fb9ff",
  "99b9ff9fb9ff99b9ff99g10/9dbdffffffff99b9ffbbb9fffdfdff9bffffd9fbbf9ddd9b99d99b999bfffd",
  "9f9bbdf9dbffffffbbbbbf999d9bdf99df9d999bbbbbbb99999bf999dbbfbbbfbbbbfb9f9f9fffffff99d9",
  "ffdfdddf99999bb99f9b9f999f99fbfbf9f99dfdffddddfddd99fbddffff9999f9999dfffbffffff99fd99",
  "9ff999bbfbffbbfbbbddfddf99fbd99ff99fffffff99f999ffffffb9f9ffffffff99f999bdf9999dfd9f9d",
  "f9f9fbfbbffbbfbbbbfbg10/bfbfbbbbbbbfbbfbbbbbbbbbbfbfbffbbbbbbbbbbbbbbbbbbbbbbbbbffbfbb",
  "bfbfbbfbbbbfbbffffffbbbbffffffffbbbbfbbbbbbbbbbbbfbffbfbd9f99fb99ddfffffff999f9dff9ffb",
  "ffffff9df9fdbbfbbb999dd99fb999999999bbbbbf99d99b99d9d99ff9ff9f99f99999f9fffffff999ffdf",
  "fddd9b999fb9999999999f99d9f9fffffff9fdf999f9fb99fffdfffff999f9f9dffdfffffbfb99fdf99fff",
  "ffddfdfdbbfbfbffffffddfdfd9ff9ff99fdf999f9fbffffff99f9ffdffdfd99f9fff9f9f99df9ff99fff9",
  "f9f99dddff9999f999999b9dfd9f9999999fbd99fbbbbbbbffffff9fd999999999ffffff9f999b99d9d99f",
  "9f9fddddfd99999fffffffb999ffffffff999d99bbf99999b9bf99d9f9d9f99d99fd9999f99999fb9dfdff",
  "99bbfbbf9df9f9ffffff99ff99bff99999f999bbfbbf99f99bbbfffbffffff9df9f9g13/9f9g15/bfbbb99",
  "f99ff9fff9ddfdddffffffdddfddbffbfffddf9999f99f9fddfdbbfbbb99dd999fd99bbdd999bbfbbbf9d9",
  "fbddddddbffbbfdddffd99d99dffffffb9d9ffdfddfdffffffb9d9d999d99f99f9f9d9f9ff99ddffbbfbff",
  "999bfffddfff99f9ffbf99ffbbbbff99ddff9f99ffdf99ffbbbbfffffffff99bff9f9fff9999ff9dd9ffff",
  "ffff9999ffdfddff9b99ffffffff9999ff9ddfff"]

/-- Packed bitset 1 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask1 : Nat := sunMask% [
  "g144/dff99d999d9d99d99f999bbdfd9f9dbbfbbffd9bfdffffff9b9f9d9ff99df999fdbbbbbf99999ffdd",
  "ddf9fb99f9999fd99999dg12/dfdddf99999df999fd9b9b9fb9d9fdf9f99dbf9d99b9df99b99b9dfd9f9fb",
  "999b9bfbbfbbbbbbbf9bf9fbf9999ffffffbbbbbfffffffb999f9bf999fb99bf9b999b9ffffffb999fffff",
  "fffb9ff99b9999fb9999fbbfbfbddfdfdddddffddddfddffffdfddffddddffdddddfdffffffddddffdffdf",
  "fddddfdffffffddffffddddfddffdffdfddffddddfdffffffddddffffffffddddfdffffffdfddffdddffdd",
  "9f99ddddddd9ff9f9999f9dfd9f9999f99f9d99f9bbfbbb999f999f99999999b9bbbbfb999fbb9999d99f9",
  "99f99f9f9999999ffffff9999ffdfdddf999bf9ffffffb9999f99d9f9dfffbd999fbf99dfb9ffffffffdff",
  "d999fb9dddffdfffffff99fb9bfbfbb999fb9ffffff999fbbg10/bf9f9ff9999fb9ffffff9f9fffffffff9",
  "99fb9b99fbb9b9fbg152/9f9fdb9ffffb9f9fdbffbfdfdfffdbbf9fdbdf9fdbbfbffb9fffdbff9ffb9f9fd",
  "bbfbffffffffb9f9fdbff9ffb9f9fdb9f9fdffffffb9f9ffffffffb9f9fdb9fffdbffbffb9f9fdd9fd9d9b",
  "9dfb99dd99999f9dfd9f999f9d999d9df9bbbfbb999db99ffd9bffffffbbbfbb999dbb999dd9bfbfbf99bd",
  "f9ddddddg15/ddf999d99b99d99ffffffbbfffbfffbffffffff9fd9d9g10/d99f9ff99f99f9ffffff9ffff",
  "9dfdffdffddddbfbbfb9f99fbff99d99f99df9f99f99f99dbffffff9f99ffffffff9f9fdfbfbbfb9f99dff",
  "fd9f9dffddd9f9d9f9fd9b99f9b9dffffff9f999f9f99f9ffffff9f9d999f99999f99f9ffffff9f999b9f9",
  "9d99f999f9f99f9g12/9f9bffdfddddffddddbf99999f999f9fd9f9g145/bffbfbfffffbbffbbbbbfbfffb",
  "fbbffffffbfbffbbbbfbbbbbfbbbfffbbfbbfbbbbbfbbbbbfbbbbbfffbfffbfbbbffbbbffbbffffffbbbff",
  "fffffffbbbfbbbfbfbbbbbfbfbbfffbd9fffd99bff9ffffff99fffdfddffd999ff99d9ff9bbbffbffffff9",
  "f9ff9999ff9bbbfff999ffbffffffff9fffdfdfff999ff9ffffff99bfffdfdffd999ff9b99ff9999fff99d",
  "ff9g144/dbf9bd999db9ffffff999bbdfd9ff99999b9g12/99bfb9ffddfd9999f9g12/9999f99f99bf9999",
  "f99999b9ffffff9999ffdfddfd9999bfb999b9ddddff99d9f9g12/9fd99b9f9bfdff9fb99f9bf99f99f9bf",
  "bfbb9f9d99dfdddd9f999fbfbbbb9f999b9f9bff9f999f9fb9f9bfbbbbffffffdfddffffdddd9f9999bf99",
  "9f9fff9fbffbfbg432/d9f9fff9bdffffffff99bbg15/db9ffffffff99bdffbfbbff9fbfffbbbbff9fb9ff",
  "99b9ff9fb9ff99b9ff99bfffffffff99b9ffffffff99b9ffbbb9fffdfdff9bffffd9fbbf999d9b99d99b99",
  "9bfffd9f9b99f99bffffffbbbbbf999d9b9f999b99999bbbbbbb99999bf999dbbfbbbfbbbbfb9f9f9bffff",
  "ff9999ffdfdddf99999bb99f9b9f999f99fbfbf9f99dfdffddddfddd99fb9dffff9999f9999dfffbffffff",
  "99fd999ff999bbfbffbbfbbbddfddf99fbd99ff99fffffff99f999ffffffb9f9ffffffff99f999b9f99999",
  "f99f99f9f9fbfbbffbbfbbbbfbg10/bfbbbbbbbbbfbbfbbbbbbbbbbfbbbfbbbbbbbbbbbbbbbbbbbbbbbbbb",
  "fbbfbbbfbfbbfbbbbbbbffffffbbbbffffffffbbbbfbbbbbbbbbbbbfbffbfbd9f99f999d9fffffff999f9d",
  "ff9ffbffffff9df9f9bbfbbb999d999fb999999999bbbbbb99999b9999d99ff9ff9f99f99999f9fffffff9",
  "99ffdffddd9b999fb9999999999f99d9f9fffffff9fdf999f9fb99fffdfffff999f9f9dffdffbbfbfb99fd",
  "f99fffffddfdfdbbfbfbffffffddfdfd9ff9ff99f9f999f9fbffffff99f9ffdffdfd99f9ffb9f9f999f9ff",
  "99fff9d9f99d99ff9999f999999b9dfd9f9999999f9d99fbbbbbbbffffff9f9999999999ffffff9f999b99",
  "99d99f9f9fddddfd99999fffffffb999ffffffff999999bbf99999b9bf99d9f9d9f99d99fd9999f99999fb",
  "9dfdff99bbfbbb9df9f9ffffff99ff999ff99999f999bbfbbf99f99bbbfbfbffffff99f9f9g13/9f9g14/b",
  "bfbbb99f99ff9fff9ddfdddffffffdddfddbffbfffddf9999f99f9fd9f9bbfbbb99dd999fd99b99d999bbf",
  "bbbf9d9fbddddddbffbbfdddffd99d999ffffffb9d9ffdfddfdffffffb9d99999d99f99f9f9d9f9ff999df",
  "fbbfbff999bfffddfff99f9ff9f99ffbbbbff999dff9f99ff9f99ffbbbbfffffffff99bff9f9fff9999ff9",
  "999ffffffff9999ffdfddff9b99ffffffff9999ff99dfff"]

/-- Packed bitset 2 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask2 : Nat := sunMask% [
  "g147/bddf9ffddfffbfffffbfffdffddfffffffffbg12/ddfffbfffffffffbfffffdffdffdfffffffbdff9",
  "fffdfbfbg18/dg20/dg21/bfffbbg16/bg17/bbg10/bbg12/bfffffffffbfbffffbg10/bg29/bfbg23/dfd",
  "fffdg43/dg73/bfdfffffdfffbfffffffdfffffdfffffffffbg13/dfffbg25/dfffbg11/bg54/bfffffbbg",
  "34/bfffffbg18/bg10/bffffffbffffbbg187/dfffdg19/dg27/dg25/dfffdg43/dfffdg13/bffbffbfffb",
  "ffffddffffddfffffbg23/9g13/bfffbfbffbbfffff9ffffbffbfff9g35/dg29/bg10/dg24/9g10/ddffff",
  "fbg11/dffffdg54/bg15/bg41/bg17/bg17/bg17/bg193/bffffbg30/bffffbffbfffffbffbbg28/bfffff",
  "fffbg29/bfffbg317/9g53/9g11/9fffffbg57/bfffffbg41/bdg11/9g10/bbg10/bg18/dg22/bg579/bff",
  "bg11/dffffffffdffdg32/dffdffffffffdffdff9g11/bfffbg22/dffffffffdg17/bfbbdg15/bfdfffff9",
  "g22/bffffffffbfbffffffbffdg13/bbffffffffbfbbbfffffffbfbg15/dfffdfffffffdfbg12/bbg46/bf",
  "fffffffbffbbffffbffbffffffffbffffffffbg11/bg33/bg151/9fffdg17/dg57/bg11/bfffffffffbfbg",
  "15/dfffdfffffff9fffffffbbfffffddfffb9ffffb9ffffff9fffffffffbg18/bffffbfdg10/dffffff9g1",
  "1/dg15/bg19/dfffffffffbfbfffffff9g17/dg31/bfff9fffffffbfff9fbg33/bfbg36/dg11/dg58/bg11",
  "/bg23/bg33/dfffffdg71/dg11/dg52/"]

/-- Packed bitset 3 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask3 : Nat := sunMask% [
  "g154/dg10/bg17/bg47/bdg10/bg18/dg46/bg17/bg29/bg23/bg17/bg408/bg11/bg332/bg20/dg44/bff",
  "ffffffbg11/bg119/dg23/dg148/bg216/bg77/bffffffffbg530/dg11/9g10/bbg10/bg621/bg125/dg68",
  "/bg17/bg17/bffffffffbffbffffffffbg17/dg83/bffbfffffbffbffffffffbffffffffbg11/bg185/dg7",
  "9/bg23/bg183/dg61/bg39/bfbg36/dg82/bg23/bg39/dg71/dg64/"]

/-- Packed bitset 4 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask4 : Nat := sunMask% [
  "g147/bdffdffddfffbfffffbg17/bg27/bffffffffdg10/bdffffffffbg20/dg46/bg17/bg30/bg22/bfff",
  "fffbg10/bg55/dg135/bg144/bg35/bfffffbg389/dffffffdg29/dg13/bffffffffbffffffdffffbg42/d",
  "g65/dg10/ddg17/dffffdg112/bg35/bg17/bg234/bffbg38/bffffffffbg405/dg781/bg59/dg17/bg87/",
  "dg28/bffffffffbffffffffbg17/bffffffffbffbffffffffbg92/bffffffffbffbffffffffbffffffffbf",
  "fffffffbg11/bg614/dg146/dg71/dg64/"]

/-- Packed bitset 5 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask5 : Nat := sunMask% [
  "g151/bffdffffbfffffbfffdffdg10/bg17/bfffffffffbg19/bdffffffffbg20/dg46/bbg16/bg17/bbg1",
  "1/bg22/bffffffbg10/bg57/dg121/bg11/bg71/bg66/bg41/bfffffbg41/bg332/bfffffbffffffffdfff",
  "ffdg44/bffffffffbg11/bffbg116/dg23/dg70/bg59/bg17/bg216/bg77/bffffffffbg1187/bg14/dfff",
  "fffffdffdg35/dg14/bg11/bg26/dg26/bfbg17/bg30/bg17/bg16/bbg20/bfbg15/dg26/bg56/bffbffff",
  "fbffbffffffffbffffffffbg11/bg626/dg58/bg11/bg200/"]

/-- Packed bitset 6 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask6 : Nat := sunMask% [
  "g154/dg10/bg17/bg47/bdg29/dg46/bbg16/bg17/bbg11/bg22/bffffffbg10/bg29/bg149/bg35/bg47/",
  "bg108/bg35/bg11/bg266/dg47/dg17/bg20/dg44/bffffffffbg11/bg292/bg216/bg44/bffbg29/bffff",
  "ffffbg29/bg500/dg11/dg644/bg74/dg14/bg26/dffffffffdg17/bg50/bg17/bg17/bg20/bg17/dg83/b",
  "ffbfffffbffbffffffffbffffffffbg11/bg343/b9g16/bg18/bffffbg12/dg34/bg29/bg59/bg51/bfbg3",
  "20/"]

/-- Packed bitset 7 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask7 : Nat := sunMask% [
  "g148/dff9ffddfdffdffffbfffdffddfffffffdfbg13/dg13/bg19/bdffffffffbg20/dffdffddfffffdg1",
  "1/dg16/bffffbg17/bffffffbg23/bg29/bg10/bg33/dfffffdfffffffffdfffffdfdfffdg43/dg51/dg17",
  "/dfffffffddffdfffbfbffdffdfddff9g13/bfffffffff9fffffff9dbf9fffffffdfffbfbfff9fffffffbf",
  "bfbg13/bdfffffdg23/dffdfffffff9dfbffdffbfffffffffdg10/dg14/bg20/9g18/dfffffffbffffffff",
  "fdg16/9g308/dffbdffbffffddfffffdffdff9g20/dffdg13/bffbffbffbbffdff9ffffbffbfffbg22/dff",
  "ffffdfbfff9g27/bf9g11/dfffffffffbg13/9ffffffffdffdfffffbfffbffffdff9ffffffffdg17/dbg17",
  "/bg13/bg10/bg10/bg30/bbg11/bfffffffffbbbfffffbffffbffffbfbg47/bg160/bbg28/bbffffbbffff",
  "fffbffbbg29/bfbffbffffffffbg14/bbg17/bg62/dg29/dg23/dg11/dg180/bfdfffffbg23/bffffffffd",
  "bf9g17/9fffbffffdbfbfffffbffffffffdfffffdffdffdbg603/bg59/bg23/bg35/bg17/dfffffddfdfff",
  "ffdffffffffddfdg14/bffbg14/ddf9ffbfffff9ff9ffbg11/bg26/dffddf9g26/dg13/bfdfffff9g22/bf",
  "fffffffbffffffffbg16/bbffffffffbffbbfffffffbfbfffffffffdfbb9fdfbf9g51/bg27/bffbbffffbf",
  "fbfffffffbbffffffffbg11/bfbg11/bfbfbfbfbg11/bg295/dfffffdfbbfffdbfffddfbffffffffdfffff",
  "fffbg14/ddbg28/dfffffffbfffffffffdbg12/bffffbg162/dg11/ddffffffffdffdg50/dffdg26/dffff",
  "fdffdffffffffdg14/dfffffffddg41/dg11/dg16/dg30/dfffffdfffffdg21/"]

/-- Packed bitset 8 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask8 : Nat := sunMask% [
  "g148/dff9ffddffffdffffbfffdffddfffffffffbg27/bg19/bdffffffffbg33/dg28/bffffbg17/bfffff",
  "fbg23/bg29/bg10/bg39/dg17/dg125/ddffdfffbfffffffdffdffdg31/dg21/dg32/dg23/dg10/9dfbfff",
  "ffbfffffffffdg25/bg74/dg311/bffffffffddfffffdffdffdg20/dffdg13/bffbg12/dffffbffbg39/dg",
  "27/bfdg11/dg23/dg11/dfffffffffbffffdffdg27/bg53/bg30/bg22/bg12/bffffbg210/bg29/bg14/bf",
  "fbg32/bffbffffffffbg150/dg11/dg242/dfffbffffdbg633/bg83/bg53/dfffffddg16/ddg34/dg89/dg",
  "15/dfffffdg22/bffffffffbffffffffbg17/bffffffffbffbffffffffbg73/bg39/bfffffffbbffffffff",
  "bg11/bfbg612/dg21/dffdg86/dffdg168/"]

/-- Packed bitset 9 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask9 : Nat := sunMask% [
  "g148/dff9fffdffffdffffbfffdffddg23/dg13/bg19/bdg32/dffddg17/dg16/bffffbg17/bffffffbg23",
  "/bg29/bg10/bg33/dfffffdg17/dg47/dg77/dfffdg11/dfdfffdg43/dfffffffffdg67/9g119/dg311/bf",
  "fffffffddfffffdfffffdg23/dg13/bffbffbfffffffffdffffbffbg67/bg95/bg336/bg29/bfffffbffff",
  "ffffbg35/bffbffffffffbg14/bg328/bfdg41/dg17/dfffbg639/bg83/bg203/dg15/dfffffdg22/bffff",
  "ffffbffffffffbg17/bffffffffbffbffffffffbg11/dffbdg105/bbffffffffbg11/bfbg612/dg12/dg11",
  "/dg53/dg35/dg168/"]

/-- Packed bitset 10 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask10 : Nat := sunMask% [
  "g148/dff9ffdfffffdffffbfffdffdffffffffdfbg27/bg19/bfffffffffbg23/dffdg35/bffffbg17/bff",
  "ffffbg23/bg29/bg10/bg57/dg47/dg77/dg65/dg77/9g29/dg89/9g311/bffffffffdg50/bffbffbg14/b",
  "ffbg67/bg95/bg17/bg318/bg29/bg14/bffbg32/bffbffffffffbg14/bg394/bfffffbg29/bg786/bg77/",
  "bg26/dg44/bffffffffbffffffffbg16/bbg20/bfbfffffffffdfbbffffbg101/bbffffffffbg11/bfbg11",
  "/bfffbfbg309/dg17/dg11/dg254/dg11/dg271/"]

/-- Packed bitset 11 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask11 : Nat := sunMask% [
  "g148/dffbffdfffffdffffbfffdffdffffffffdfbg27/bg19/bfffffffffbg20/dg46/bg17/bffffffbg23",
  "/bg29/bg10/bg57/dg47/dg85/bg47/bfffffffffdfffffbg29/bg41/bg29/dg35/bg53/dg311/bfffffff",
  "fdg50/bffbffbffbg11/bffbg26/dg40/bg95/bg84/bg23/bg11/bffffbg210/bg29/bg17/bg32/bffbfff",
  "fffffbg385/bg23/bfffffbg780/dfffffdffffffffdg17/bffbg17/9g14/bg11/bg26/dg46/bg30/bg17/",
  "bg16/bbg20/bfbg99/bffbfffffbffbffffffffbffffffffbg11/bg614/dg11/dg271/"]

/-- Packed bitset 12 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask12 : Nat := sunMask% [
  "g144/dfffdffbff9f9ffd9ffffbfffdffdffffffffdfbffffffff9g14/bffbbffffb9ff9ffffddf9ffbbf9",
  "9fdffb9ff9g13/dffddf9ff99g13/b9f9fffdffdfbffd9g14/dffdfb9ffbfbffbfffbfbbffdffdg13/bbg1",
  "0/b9f9ffffffffb9fbfff9ffbffffffff9f9g15/9fb9fffffffbbfbg27/dffffddffffddg10/dffdg20/dd",
  "g10/dfffffdffdffdg11/ddfdg11/dg14/ddffffdfffffdffdff9ff9g14/99f9ff9df9ffbbfbff9dg10/df",
  "f9fffbfbff99fffff9fdffbffbffffffffddg11/9ffffdffdg20/99f9ffdfffff9bffff9g24/dg22/9g11/",
  "9dg16/9fffff9dg10/dg11/bffffff9g308/dfbbffffbfffdg13/dfffdfbg11/9g18/bffbf9fffbf9bffdf",
  "bfffbfbbffffdfffdg17/dfdfffdffbffdg25/9ff9g20/dff9ffffffff9g14/ddffffbffbffffffffbdf9f",
  "ffdfffffffdfffdfffffffdff9ffffffff9fffdg16/9g296/bfffffbfffbg25/bfffbg17/bffffffffbffb",
  "fbg17/bbffbffffffffbg20/bfffffffbg293/dg29/9ff9g14/bg14/bg14/9fffff9ffbfffff9ff9g11/df",
  "f9g11/bfffff9ffffffffdffdg579/dfffffffdg27/df9ffffffffddfdffffffff9fffffbffbff9fffff9d",
  "f9ff9ffbffddfdff9dg11/dg10/9ff9g26/dffd9f9ff99ffffbfffdfffffdfddffffffffbfbbffffddffff",
  "fff9ff99fbbfbfffffffffbfbffbffbbfbbfbffdfffdfffffffdff9fffffddf9ff99g20/dffdfffffdg10/",
  "bffffffdfb9f99g13/bdfddfffffffbfffffffffbfffffdffdffdfbffb9g20/9f9g11/b9ffdf99fffffffb",
  "ffbfffffffffbffbg19/bffbffbffbffbbfbbfbg17/bbfbbfbfffbfbbfbffbffbbfbffbffbbg13/bffffff",
  "ffbffbfffbfbffffffffbg294/dffdfdfff9fdffd9ffffffffdffdffffddffdfdffffffbg13/9ffdg14/99",
  "fddf9fffdfddfdff99g11/dfdffffffffbfffbffbfd9fffffffbbg10/dfffdfdfffdg11/dg19/ddffdffff",
  "fffdg11/ddffdg62/dffffddffdfffffffdfffdffffbffffffdf9df99f9ffdfffffbbg16/dffbffbg14/bf",
  "fbffddffff9dff9g26/dg16/ddfffffffdg21/dfdfffffdg20/dffdg15/dffffdfffffddfdffddg10/ddfd",
  "ffdffdffdg17/ddffff"]

/-- Packed bitset 13 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask13 : Nat := sunMask% [
  "g151/bffdfffffdffffbfffdffdffffffffdfbg27/bfffffdffffffffdffffbfffbfdfffbg19/ddg20/dfd",
  "g41/bffffffbg53/bg10/bg57/dg11/dg13/dg21/dg19/dg17/dg47/9g23/bg23/9fffffffffdfffff9fff",
  "ffffbg21/9fffffffdg465/bffffffffdg50/bffbfffffbffbffdfffffbffbg91/9g24/dffffbg18/dg22/",
  "9g336/bg29/bg17/bg32/bffbffffffffbg385/bg23/bfffffbg47/dg738/dffffffffdg17/bffbg17/9g1",
  "4/bg11/bg26/dg46/bg48/bg16/bbg20/9f9g15/dg26/bg56/bffbfffffbg11/bffffffffbg349/dbg22/d",
  "ffffffbg16/dg29/dg17/dg171/dg20/dg11/dg34/dg143/dg47/dfffffdg26/"]

/-- Packed bitset 14 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask14 : Nat := sunMask% [
  "g148/dffbff9fffff9ffffbfffdffdffffffffdfbg27/bg19/bbffbfffffbffbg17/dffffb9g14/dfffffd",
  "ffdg20/dfffffdfffffffbfffbffbg20/bg11/bg11/bfffffbffbffffffff9fbg27/bg29/dfffffdg41/dg",
  "65/dg155/bg29/dg89/9g308/dffbffffffffdg17/dg32/bffbfffffbffbffffffffbffbg26/dffffffffb",
  "g31/bg23/bg71/bg336/bg29/bg17/bg32/bffbffffffffbg409/bfffffbg29/bg786/bg77/bg29/dg17/d",
  "ffdffdg17/dg17/bfffffdg10/b9g20/9fbg11/b9ffffbg81/bffbfffffbffbfffffffbbffffffffbg13/b",
  "g11/bfffbfbg303/dg14/bffffffffdg11/dffffffffbg77/bg179/dg14/dg113/dg29/dg77/dg34/"]

/-- Packed bitset 15 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask15 : Nat := sunMask% [
  "g151/bffdg10/bffffffdffffffffdfbffffffffdg18/bfffff9ffbfffffdffffbbfd9fffffbff9g17/dff",
  "ffbbg14/9fbfffdffffffff9g20/9ffbg17/dg14/bg11/bfbfffffffff9fffffbffbffffffffdfbg15/9ff",
  "9g10/bg32/ddg16/dg24/dg10/dfffffdg18/dg617/bg59/bffbfffffbffbffffffffbffbg35/bg28/dg23",
  "/dffbffffffffdg20/bg14/dg11/dg14/bg29/bg306/bg47/bg11/bg20/bffbffffffffbg20/bg301/dg32",
  "/bg50/dffbfffffbffdg624/dg35/dg22/dg11/dg11/dfffffdfffffdg12/dg46/dffbdffffbfffffffffd",
  "ffdffffffffbg16/dfffdffbfbfffffffffbfbfffffbfffffbffdfffdg10/bffffffdfffffbg20/dffffff",
  "ffdg17/dff9fb9g35/bfffffdfffffdffffb9g34/bbfffffbg10/bfffffffffbffbg22/bfffffffffbg23/",
  "bfbbfffffbffffbfffffbbffffbg17/bg15/bg314/bfffffbg62/bg17/bg26/bffbffbffffffffbg164/dg",
  "11/dfddffffdg53/ddffffdg107/dg23/dg11/dg12/dg34/"]

/-- Packed bitset 16 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask16 : Nat := sunMask% [
  "g151/bffdfdffddffffbfffdffdffffffffdfbffffffffdg17/bffffffdffffffffdffffbffb9fdfffbffd",
  "g13/dffddg20/9fbffffffffbfff9g41/dg25/bffbffffffffbfffffffffbg10/bg29/bg27/dg10/ddg10/",
  "dffdg21/dg10/dffffffffdg15/dg616/bbffffbg54/bffbfffffbfbbffffbfffbfbbg35/bg31/dg23/9g2",
  "3/ddffffbg18/dg11/dg10/9g29/9g306/bg47/bffffffffbffbg20/bffbffffffffbg20/bg394/dg17/dg",
  "29/dg579/dg35/dfdffffffffddfdffffffffdg11/dfffffdffdffdffffffffdg15/dg46/dfffdffffffff",
  "dg17/bffffffffdg11/bg14/bg11/bffffdfffdg17/dg85/bfffffffffbg16/bbg41/bfffffffbffbg12/b",
  "g32/bg22/bbffbfffffbfbfffffbfffbfbfffffbg30/bg10/bg309/bg43/bg17/bg51/bfffffffbg11/dff",
  "fffdfffdg11/dg31/dg78/dg16/dfffdg11/dfffffff9ffdg23/dg27/dg35/dg76/dffdg20/dg11/dg14/d",
  "ffdffdg26/"]

/-- Packed bitset 17 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask17 : Nat := sunMask% [
  "g151/bffdg10/bfffdffdffffffffdfbffffffffdg17/bfffffddfdfffdffdffffbffb9fdffb9ffdg13/df",
  "fddg19/b9fbfffffbffffff9g11/9g13/bffbffffffbg10/99g11/bfffffffbffdffffffffbfffffffffbg",
  "10/9g29/bg27/dg11/dg11/dg23/dfffffdg65/df9g32/bdf9ffffffff9dffff9ff9ffdffdfffbfbffddff",
  "bfb9ffffbffbbfffffffd9ffbffffffff9fdffdffdg20/9bf9g12/bg41/bfbfffbfbg15/bg11/bfffffffb",
  "fffbg212/dg10/bg12/dffffbg11/bbg11/9fdffbfffffb9fdfffdg11/9g17/dg17/bfffffbg11/bffbg29",
  "/bg14/bffbffbffbffbffffffffbffbg55/bg24/dg10/9g23/ddffffbfffff9g12/dg11/dg10/9g29/9g41",
  "/9g11/dg23/9fffff9fffffbfffff9g23/dg11/dg11/9g147/bg20/bg19/bfffbg19/bbffbffbffbfbffff",
  "fffffbfffffffbbffbffffffffbg28/bg294/bf9g15/bg28/bdfffffffdfffffbg15/9ffffbffbffb9f9ff",
  "bbg11/bf9g15/dfdffffffffb9fdg41/dg11/ddfdffdffdffddfffffffdfffdg16/dg17/dfffffdg458/dd",
  "fdg33/dfdffffffffddfdg20/dffdfffffdffdffffffffdg15/dfdg17/dffffffffdffffffbffffdfffbff",
  "ffffffbfffffdffdg17/bffdff9fdfffffffffdg14/9ffdffffffffbffffdfffdg17/dg20/bfffffbf9g15",
  "/bfbg26/bfffbfffffffbffbfffffbbffdfdffffffffbffbbffffffffdg11/9f9g15/dfdffffffffbffbg1",
  "2/bg31/bbffbfbfffbfbg11/bbffbfffffbfbbffffbfffbfbfffffbbg11/bg28/bg296/bffdg14/b9fffff",
  "dfffffffbff9g14/bffbbf9ff9ffffffffdffddfbffbdf9fffdffffdg35/ddfffffffbff9fff9f9ffdfffb",
  "ffffffffbfbdg13/bdg19/d9fdfffffbbffbffbfbbg14/dg17/9fbg27/9fffffdfdg21/dg13/dfffbffbfd",
  "dfdfffffbbffffdfffffffff9f9g15/dg25/dfffffffffdg16/dfffffdg14/bg14/bfffffbfffffdfffff9",
  "ffdffdffdg17/bff9fffffbffbff9g14/9fffffdg26/"]

/-- Packed bitset 18 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask18 : Nat := sunMask% [
  "g154/dg10/bfffdffdg10/bffffffffdg17/bg12/dfffffffbg50/bg174/dg23/dg29/dg100/bg11/bg29/",
  "bfffffbg372/dg23/dg29/dg47/dg38/bg44/bffffffffbg11/bffbg289/bg47/bg168/bg43/bbffbfffff",
  "ffbfffffffffbg20/bg28/bg377/bg119/dfffdfffffffdfffdg668/dffdg20/dffdg38/bg161/bg17/dg8",
  "3/bffbfffffbffbffffffffbg20/bg328/dg14/b9g16/bg14/bfffbfbffbffffffffdfffdfbg59/bffbfff",
  "fffffdg29/bg23/dfffffbg42/bfbg80/dg95/dfffffdg29/bg17/bfffffdg23/9g59/"]

/-- Packed bitset 19 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask19 : Nat := sunMask% [
  "g151/bffdg10/bfffdffdg10/bg33/dfdfffdfffffffbfffbfdfffbg19/ddg20/dg61/bbg41/bg10/bg29/",
  "bg27/dg47/dg109/9g47/bg29/dg465/bg59/bfffffbffbg11/bffbg91/9g23/ddffffbfffff9g12/dg22/",
  "9g29/9g77/bg17/bg47/bg243/bffbffffffffbg463/dg747/dffdg23/dg11/dg14/bg11/bg26/dg46/bg3",
  "0/bg17/bffdfdg11/bbg20/bf9g15/dg13/bg12/bg41/bg14/bffbfffffbffbffffffffbffffffffbg11/b",
  "g361/dg18/bffffdg12/dg16/dg47/dg141/dg67/dg11/bg125/dfffffdg47/dfffffdg26/"]

/-- Packed bitset 20 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask20 : Nat := sunMask% [
  "g151/bffdg10/bfffdffdffffffffdfbffffffffdg17/bfffffddfffffdffdffffbffb9fdfff9ffdg38/bf",
  "bg171/dg11/dg35/dfffffdg112/dg11/dg11/dg384/dg10/bg12/dffffbg11/bbg11/9fdffbfffffb9fdf",
  "ffdg29/dg23/bg11/bg47/bffffffffbffbffffffffbffbg91/9g23/ddffffbg18/dg11/dg40/bg336/bg2",
  "6/bffbg11/bffffffffbffbffffffffbg415/dg17/dg609/dg37/dffffffffddfdg20/dffffffffdffdfff",
  "fffffdg15/dfdg57/dg20/bfffffdg38/bffffffffdg62/bg40/bffffffffbfffdg13/bg39/dg10/bffbg1",
  "2/bg31/bbffbfffffffbg11/bbffbfffffbfbbffffbfffbfbfffffbg371/bg17/bfffbfbg17/bg59/bg11/",
  "dfffbffffffffbfbg36/9fdfffffbbffbffbg17/dg17/9g59/dg13/dffffffffddfdfffffbfffffdg27/dg",
  "35/dg22/dg47/dfffffdffdg20/dg11/dg14/dg32/"]

/-- Packed bitset 21 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask21 : Nat := sunMask% [
  "g151/bffdg10/bfffdffdg10/bffffffffdg17/bffffffffdfffdfffffffbffbffdfffdg41/bg173/dg23/",
  "dg23/dfffffdg100/bg11/dg27/bfbfffffbfffbg49/bg374/dg11/dg69/bg47/bg11/bg11/bg551/bffbf",
  "fbffbg11/bg20/bg371/dg29/dg11/dg35/dg55/dg11/ddfffffffdffdffffffffdg20/dg482/ddfdg35/d",
  "ffffffffddfdg20/dffdfffffdffdffffffffdg60/bg14/dffdg23/dg38/bffffffffdg38/bfffffffdg15",
  "/bfbg47/bfffdfdg11/bfffffffffdg29/dg13/bg12/bg56/bffbfffffbffbffffffffbg349/dg47/bfffb",
  "fbg11/dfffdfbg59/bffffffdfdffdg12/bg16/bg23/dfffffbffffffbg17/dg17/bg37/dg35/dffffffff",
  "dffdg11/dg11/dg68/dfffffdg29/bg23/dffdg17/bff9fffffbffbffdg14/bg32/"]

/-- Packed bitset 22 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask22 : Nat := sunMask% [
  "f7f755f7ffd5f7f64df7f7d5f7f645fff645f7f6f7f7f64ff7fff5fffffff7f75df7f677fffffffff745ff",
  "fe4dffffeffffffff7f7c5f7ffc5f7f645fff66ff7f645fff6cff7f745f5fe4cf1fa04f1ff0ff1fa00f1fa",
  "00fffffff1faf0f1ff4ff1ffa1fffffff1ff19f3fa23g10/46fffa09f9faaff1fa8cf1fa80f3ff22f5fe45",
  "f1fa00fffffff1fa2ff1fb00f5f6c5fff784f1f284f1f280f9fa88f1f280f1f2f0f1f29g14/5f7ddf3f2bf",
  "f3ffa2fff780ffff81f9ffaff9f3a8fdf6ccf9faf8f5f6ccfffffff1f281f1f28ff3fb80f5ff55fffffff1",
  "f351f9ffd9f1ff11f5f3fffffffff5f75ff1f39ffffffff3f73ff3f73ff1ff11fff313fffb13f9f339f1f3",
  "fdf1f391f1fb11fffffff1f311f1f311f3f31ff1f3f1f7f755f1f3f5f1f319f3f331f1f391f1f311f1fff1",
  "f1f39g14/3f73ff7f7f7f1ff11fff711fffb33fdf339f1f399f1f3b1f1fb11f5f755f1f311f9fbf9ffff1f",
  "f3ff33fffffff1fff4f1f2f0f9f2f0f5f6f4fffffff1fbf3fffffff1f2f0fffffff5f7fdg11/0fff3f0fff",
  "af3f9f3f9f1f3f9f1faf0f1faf0f5f6f4f5f6f4f9f2f0fff2fff5f3f0f5ff54f9fa0cf9fa00f9fa02f7fe4",
  "4fffa00f1faf0fffffff3faa2fffffff1ff1ff3fa23f9ff04fffb20fffffffffeacf1fac8fffa80f1ff91f",
  "ffffff9ff1ff1fb00f1fb1ffbfb88fdfefff9fafdfdfef9fffaf9f9faf9fffaf9f9faf9f9fafff9fff9g11",
  "/9fffefff9fff9fffff9fffff9f9faf9f9faf9fbfafbfffffffdfefff9faf9f9fafdfbfafff9fbf9fdfecc",
  "f9f384f9f280f9f280f9f2a0f9f280f9f2f0fff6eff9f3f0fffffff9f79ffbf2b7f9ff80fff380fffaa3f9",
  "ffa8fdfaa8fbf284f9fa80fdf6cff9f2f4f9fa88f9f28ffffffff5f6fff1f2f4f1f2f0f5f6f4fbfafcf3f6",
  "f2f1faf0f1fafff1f2f0fffffff1f7f9f3f2f3f1fff0fffbf8fffef5f9f2fff1f2fff1f2f0f1fbf1ffffff",
  "f1f3f1f9f2f0f3fffffff3f2f5f6f4f9f224f1f2f0f1f720f9fea8f1f230f1f2f0fffbbff3ffa0fffffff1",
  "ff39f3f223f1ff20fff764ffff21f9f228f5f2bff3f3a3f3fa22fdfeecf5f674f3f220f5f22ff9fb20fff6",
  "45fffa8dfffa05fff265fff20ffff201fff2g11/2a1fffffffff719fff233fffffffff301ffff01fff22ff",
  "ff6cdfffac1ffff01fffffffff201fff2f1fff75ffffffff5f6f4f1f26cf9feaaf9f230f5f674f9f26ff1f",
  "2f0f1f22ff9f2a0fffffff1f739f3f62ff1ff24fff321fffa21f9f628f1f2aff1f2a0f1fa20f7f664f1f22",
  "0fdfaaff1f2fff1f320f5f654f1f206f1f200f9f201f1f200fff200f9fbf9f1f30ff5f6c4fffffff1f71ff",
  "3f227ffff04fffffffffa01f9f228f1f39ff1f2f3f1fa00f5f654f1f200g13/3ff22fdfecff9fa8cfdffcc",
  "fffaeafbff8ff9fb88f9faf8f9fa8ffdfa88fffffffbff99fffffff9ff88fffb88fffa8df9fbb9f9fa8af9",
  "fa88f9ff88fdfeccf9fa88fffa98f9fa8ff9ff88fdfeccfff604fdf200fdfa20fffac8fdf201fdf3f1fdf2",
  "0ffff2a2fffffffdf799fff2f7fdff00fff323fffa01fff228fdfa8afdff80fffffffff677fdfa81fdf720",
  "fdf64ffdf38ff5f6fcg19/5f644f5f644f5f6f4f5f66ff7ffe7fffffff5f75ff7f767f5ff44fff744fffef",
  "5fdf66cf5f6fcf5f6c6f5fec4f7fef4f5f654f5f74ff5f65ffdf744f5f6f4f5f644f1ff4ff5fa18f3f222f",
  "3fa22f9faf8f1f21ff1f3c4fffffff3f71ffff2a3f1ff05fff300ffff01f9f2a8f1f399f1fff2f5fe44f5f",
  "e44f1f211f1f604f5f64ffffffff7ff6ff1ff1ff5ff4ffffffff1ff0ff1ff0ff1fffff1ff0ff1ffcffffff",
  "ff1ff5ff7ff2ff3ff2g11/affdff6ff1ff8ff1ff8ff1ff0fffff4ff1ff2ff1ff0ff1ff0ff3ff0g14/9fb99",
  "fdfeccfdfa89g11/8fffffff9fa88fffffff9ff99fffeeff9ff8cffff9dfffaa9fffaa8f9ffacfdfafcf9f",
  "a88fdfeccf9fa88f9fa88fffaafffff89fdffccf1fff4f3ff80f1ff84f1ff80fffffff5fffcf1fffff1ff9",
  "0fffffff1ff99f3ffa3f5ff82ffffa3ffff89f9fff8g11/0f1ff81f7ffcff1ff9ff1ff80f1ff8ff3ff84fd",
  "feccf5f644f5f204f5f284f5f2f0f5f210f5f2f0fdf60g14/5f719f7f223fffffffff308fffa23fdf228f5",
  "f6ccf5f6f4f5fa00f5f644f5f202fffffffdf21ff7ffa2f7f6f4f1f214f9faa8f9ff00f1ff48f9f200f3fa",
  "f2f1f20ff1f288fffffff3ff3ff7ff2bfffffffff746fffa01fff228f1f288f1f280f1fa00f5f644f1fa00",
  "f1f220f1f20ff1f300fffeeeg13/3f62af3f222f7f222f3f6f2f3f33ff3f2a2fffffff3f77bf3f223fbffa",
  "ffff323fffa23fbf22af3f6faf3f2a2fbfaaaf7f666f3f222f3f2f2f3f22ff3f722fff6fef1f60ffffff5f",
  "1f715f1f604fffffff1f6f4f1f71ff5f686fffffff1f71df3f627f1ff04fff704fffea5fffffff1f7fdf1f",
  "684f1fe04f5f644f3f60ff3f724f1ff8ff9f784g145/7fe67f5f604fdfe88f3f622f9fe88f5f648f1f6fff",
  "dff0ff1f680fffffff1f7f9f7fe6ff3ff22fff700fffe01f9f779f1f6a8f5f6c4f1fe00f5f644f3f711f1f",
  "68ff3f62ff3f7a2g145/df6f5fdf6f4f5f6f4f5f6f4fff7f4f5f6fcf5f6f4f7f6g15/7f7fffffeg11/7f4f",
  "ffef5fdfefcf5f6fcf5f6f4f5fef4f5f7f5f5fff4f7f6f4f5f6fff5f7fff5fe4ff1fb0cf3fa6af1fb08f5f",
  "e4cf1fa08fffaf8f1fa0ff9fa88fffffff1ff19fbfaabf1ff08fffbf8ffff09fffffff5feccf9fa88f1fa0",
  "ffffffff1fa48f1fb19f1faffffffff"]

/-- Packed bitset 23 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask23 : Nat := sunMask% [
  "f7f755f7f755f7f645f7f755f7f645f7f645f7f6f5f7f64ff7fff5fffffff7f75df7f667fffffffff745ff",
  "fe45ffff6ffffffff7f6c5f7ff45f7f645f7f64ff7f645fff64ff7f745f5fe44f1fa04f1ff0ff1fa00f1fa",
  "00fffffff1faf0f1ff0ff1ff81fffffff1ff19f3fa23g10/44fffa01f9faaff1fa88f1fa80f3ff22f5fe45",
  "f1fa00fffffff1fa0ff1fb00f5f6c5fff284f1f280f1f280f9fa88f1f280f1f2f0f1f28g14/5f7ddf3f2af",
  "f3ffa2fff380fffa81f9ffaff1f288f5f6c4f9faf8f5f6c4fffffff1f281f1f28ff1f380f5f755fffffff1",
  "f311f9fb99f1ff11f1f3fffffffff5f75ff1f39ffffffff3f73ff3f33ff1ff11fff311fffb11f9f339f1f3",
  "f9f1f391f1fb11fffffff1f311f1f311f1f31ff1f3f1f5f755f1f3f5f1f311f1f311f1f311f1f311f1fff1",
  "f1f31g14/3f73bf7f7f7f1ff11fff311fffb33f9f339f1f399f1f391f1fb11f5f755f1f311f9fbf9ffff1f",
  "f3ff33fffffff1fff4f1f2f0f1f2f0f5f6f4fffffff1f3f1fffffff1f2f0fffffff5f7fdg11/0fff3f0fff",
  "af1f9f3f9f1f3f9f1f2f0f1faf0f5f6f4f5f6f4f1f2f0fff2fff1f3f0f5ff44f1fa04f1fa00f1fa00f5fe4",
  "4fffa00f1faf0fffffff3faa2fffffff1ff1ff3fa23f1ff00fffb00fffffffffa28f1fa88fffa80f1fb11f",
  "ffffff1ff1ff1fa00f1fb1ff9fb88fdfefff9fafdf9faf9fffaf9f9faf9fffaf9f9faf9f9fafff9fff9fff",
  "ffff9fff9fffefff9fff9fffbf9fffff9f9faf9f9faf9fbfafbfffffffdfefdf9faf9f9faf9f9fafff9fbf",
  "9fdfeccf9f284f9f280f9f280f9f280f9f280f9f2f0fff6eff9f2f0fffffff9f79ffbf2a3f9ff80fff380f",
  "ffaa3f9ffa8f9fa88f9f280f9fa80fdf6cff9f2f0f9fa88f9f28ffffffff5f6fff1f2f4f1f2f0f5f6f4f9f",
  "af8f3f2f2f1f2f0f1f2fff1f2f0fffffff1f7f9f3f2f3f1fff0fffbf8fffef5f9f2fff1f2fff1f2f0f1fbf",
  "1fffffff1f2f1f1f2f0f1fffffff3f2f5f6f4f1f224f1f2f0f1f220f9faa8f1f220f1f2f0fff33ff1ffa0f",
  "ffffff1ff39f3f223f1ff20fff764fffa21f9f228f1f2aff3f2a3f3fa22fdfeecf5f674f1f220f1f22ff1f",
  "320fff645fffa8dfff201fff201fff20ffff201fff2g11/281fffffffff719fff223fffffffff301ffff01",
  "fff22ffff6cdfff281ffff01fffffffff201fff2f1fff75ffffffff5f6f4f1f224f9faa8f1f220f5f664f1",
  "f22ff1f2f0f1f22ff1f2a0fffffff1f739f3f223f1ff20fff321fffa21f9f228f1f2aff1f2a0f1fa20f5f6",
  "64f1f220f9faaff1f2fff1f320f5f644f1f204f1f200f1f201f1f200fff200f9fbf9f1f20ff5f6c4ffffff",
  "f1f71ff3f223ffff00fffffffffa01f9f228f1f28ff1f2f1f1fa00f5f644f1f200g13/3ff22fdfecff9fa8",
  "cfdffccfffaaaf9ff8ff9fa88f9faf8f9fa8ff9fa88fffffff9ff99fffffff9ff88fffb88fffa89f9fbb9f",
  "9fa88f9fa88f9ff88fdfeccf9fa88fffa98f9fa8ff9ff88fdfeccfff204fdf200fdf200fffa88fdf201fdf",
  "3f1fdf20ffff2a2fffffffdf719fff2f3fdff00fff323fffa01fff228fdf288fdff80fffffffff667fdf20",
  "1fdf200fdf64ffdf30ff5f6f4g19/5f644f5f644f5f6f4f5f64ff7ffe7fffffff5f75ff7f667f5ff44fff7",
  "44fffef5fdf66cf5f6fcf5f6c4f5fe44f5f6f4f5f654f5f64ff5f65ff5f744f5f6f4f5f644f1ff0ff1f200",
  "f3f222f3f222f9faf8f1f20ff1f280fffffff1f71ffff223f1ff01fff300ffff01f9f228f1f399f1fff0f5",
  "fe44f5f644f1f211f1f200f5f64ffffffff7ff6ff1ff0ff5ff4ffffffff1ff0ff1ff0ff1fffff1ff0ff1ff",
  "8ffffffff1ff1ff3ff2ff3ff2g11/8ff9ff2ff1ff8ff1ff8ff1ff0ff5ff4ff1ff0ff1ff0ff1ff0ff1ff0g1",
  "4/9fb99fdfeccf9fa89g11/8fffffff9fa88fffffff9ff99fffeeff9ff88fffb99fffa89fffaa8f9ff88f9",
  "faf8f9fa88fdfeccf9fa88f9fa88fffaaffffb89fdffccf1fff4f1ff80f1ff80f1ff80fffffff5fff4f1ff",
  "fff1ff80fffffff1ff99f3ffa3f1ff80ffffa3ffff89f9fff8g11/0f1ff81f5ffcff1ff9ff1ff80f1ff8ff",
  "1ff80fdfeccf5f644f5f200f5f200f5f2f0f5f200f5f2f0f5f20g14/5f719f7f223fffffffff300fffa23f",
  "df228f5f6ccf5f6f4f5fa00f5f644f5f200fffffff5f21ff7ff22f5f6f4f1f204f9fa88f1ff00f1ff00f1f",
  "200f3f2f2f1f20ff1f280fffffff3ff3bf3ff23fffffffff744fffa01fff228f1f288f1f280f1fa00f5f64",
  "4f1f200f1f200f1f20ff1f300fffeeeg13/3f222f3f222f3f222f3f2f2f3f33ff3f2a2fffffff3f73bf3f2",
  "23fbffaffff323fffa23fbf22af3f2faf3f2a2fbfaaaf7f666f3f222f3f2f2f3f22ff3f322fff6f6f1f60f",
  "fff7f5f1f715f1f604fffffff1f6f4f1f71ff1f684fffffff1f71df3f627f1ff04fff704fffe05fffffff1",
  "f7fdf1f684f1fe04f5f644f1f60ff1f604f1ff0ff1f704g145/7f667f1f604f9fe88f3f622f9fe88f1f600",
  "f1f6fff1ff0ff1f680fffffff1f7f9f7f667f3ff22fff700fffe01f9f739f1f688f5f6c4f1fe00f5f644f1",
  "f711f1f60ff3f62ff3f722g145/5f6f5f5f6f4f5f6f4f5f6f4fff6f4f5f6f4f5f6f4f7f6g15/7f7fffffeg",
  "11/7f4fffef5fdfefcf5f6fcf5f6f4f5fef4f5f7f5f5fff4f5f6f4f5f6fff5f7fff5fe4ff1fa0cf3fa2af1",
  "fa08f5fe4cf1fa08fffaf8f1fa0ff1fa88fffffff1ff19fbfaabf1ff08fffbf8ffff09fffffff5feccf9fa",
  "88f1fa0ffffffff1fa08f1fb19f1faffffffff"]

/-- Packed bitset 24 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask24 : Nat := sunMask% [
  "g11/dg11/dfffffdg101/dg11/dfdfffdf9fbbdfdffbffdfbfdfdfbbdg11/df9ffffffffbdg13/bffbg16/",
  "bbg11/bg20/9fbbdg16/bdfdg14/bffffbfffdfbbg10/bfffbfbbg14/dfffffbffbg29/bffffffff9fbg15",
  "/bfbbg14/dg11/dg11/dfffffdg11/dg29/dg35/dg11/dg29/dfffdfdfffdfffffdfdfffdfdg11/dg29/df",
  "ffffffffdg25/dfffffdfffdg31/9fffffdfbg23/bg11/bfffffffffdg25/bfffffbfffffbfffffffffbfb",
  "fffffffffdfffff9fbg303/dfffdfbffbffffffdfdfffdfdfffdg11/dg11/dfffffff9ffbffbffbffbffff",
  "fffffdffffbffbg23/dfffff9fffdg33/bg23/bg71/bg17/bg25/dg11/dfffffdg11/dg11/dg29/dg35/df",
  "ffffdg178/bg29/bfffffbffffffffbg35/bffbffffffffbg11/bffbg20/dfffdfdg11/dfffdg17/dfdg17",
  "/dg53/dfffdfdg187/bfdfffbfdg15/bfffffbg13/dg21/bfffffbfffffbg31/dg167/dg29/dg77/dfffff",
  "dfffffdg307/bg35/bffffffffbg17/bg17/bffbg17/bg11/bffbffbffbg11/bg47/bg41/bg35/bg24/df9",
  "fbbffdfbfdfdfffdfdfffdfdg11/dfffffffbbffffffffbffffffffbg16/bbffffffffbfbbffffffff9fbf",
  "ffdfffdfdfbbdfffbfdg10/bg28/bbg58/bbffbfbfffbg11/bfbfffffffffbfbfffbfbg12/bg350/bg11/b",
  "g23/bg23/bfffffbg161/dfffdfffffffdfffdg11/dg53/dg25/dfffffdfffdg11/dg156/"]

/-- Packed bitset 25 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask25 : Nat := sunMask% [
  "g151/bfffffdffbffffbg21/bffffffffbdg13/bffbg16/bg12/bg20/dfffdg17/dg16/bffffbg17/bffff",
  "ffbg20/bffbg29/bffffffffbfbg15/bfbg15/dg23/dfffffdg89/dg173/bfffffdg113/9g311/bfffffff",
  "ffdfdfffdfdfffdg23/dg13/bffbffbfffffffffdffffbffbg29/dg37/bg95/bg336/bg29/bfffffbfffff",
  "fffbg35/bffbffffffffbg14/bg20/dg17/dg101/dg187/bfdg41/dg21/bg11/bg690/bg20/bg32/bffbg1",
  "67/bffbffdfbfdfdfffffffffdfdg29/bg25/bfffffffffbfbbffffffffbfbfffffffffdffbdg115/bg11/",
  "bfbg15/bfbg607/dg11/dg53/dg35/dg168/"]

/-- Packed bitset 26 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask26 : Nat := sunMask% [
  "g160/bg11/bg71/bg23/bg35/bffffbfffffbbg10/bffffffbg23/bg29/bg10/bg17/bbg340/bg11/bg35/",
  "bfffffbfffffbg11/bg330/bg59/bg17/bg503/bg83/bg23/bg328/bfffffbg59/bg702/bg53/bfffffbg1",
  "67/bffffbg35/bg35/bg11/bbg23/bffffbg41/bg83/bg17/bg878/"]

/-- Packed bitset 27 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask27 : Nat := sunMask% [
  "g160/bg11/bg59/bg11/bg23/bg35/bffffbfffffbbg10/bffffffbg53/bg10/bg17/bbg394/bg17/bg17/",
  "bg312/bg77/bg503/bg83/bg1175/bfffffbg11/bg47/bg41/bg64/bbffffbg71/bg36/bffffbg12/bg28/",
  "bg65/bg17/bg17/bg878/"]

/-- Packed bitset 28 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask28 : Nat := sunMask% [
  "g154/bfffffbffffbffffffbg41/bg16/bbg11/bg22/bbg35/bffffbg17/bffffffbg23/bg29/bg10/bg17",
  "/bbg803/bg17/bg503/bg29/bg53/bg352/bg65/bfffffbg696/bg53/bfffffbg59/bg77/bg89/bg16/bg2",
  "3/bg11/bbffffbg101/bg23/bg11/bfffffbg878/"]

/-- Packed bitset 29 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask29 : Nat := sunMask% [
  "g23/dfffffdg35/dg94/bg11/bg59/bg17/bg17/bg11/bg28/bfffffbbg10/bffffffbg23/bg40/bg17/bb",
  "ffffbbg312/dfffbfffffffdfffffffffbg11/bg13/dg27/bfffffbg11/bfffffffdfffffffffbfdfffbff",
  "fffffdg165/bg71/bg11/bg43/dffffbfffffbdfffffdfffffdg11/dg11/dg16/bg17/bfffffbg12/dg203",
  "/dg17/dg11/dg95/dg17/dg136/bg47/bg29/bg11/bg17/bg24/dg17/dfffffdg11/dg11/dg244/bg10/bf",
  "dfffbg11/bfdfffffffffbg12/bdg21/bbfffffbg11/bdg16/bfffffbdg10/bg168/dg17/dg11/dg65/dg1",
  "1/dg173/dg11/dg11/dg23/dg21/bfffffbg11/bfdfffbfffffffdfffffffffbg307/dffffbffffbfdg11/",
  "dg16/bffffbg12/bg22/bbg10/bfffffbfdg11/dffffbffffbffffffbfffffbg1009/"]

/-- Packed bitset 30 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask30 : Nat := sunMask% [
  "g160/bg89/bg17/bg40/bfffffbg11/bffffffbg23/bg40/bg17/bbg322/bg17/bg11/bg41/bfffffbg11/",
  "bg17/bg312/bg59/bg17/bfffffbg497/bg77/bg29/bg317/bg10/bg29/bg12/bg22/bbfffffbg11/bg17/",
  "bg893/bffffbg35/bg35/bg11/bg24/bffffbg1022/"]

/-- Packed bitset 31 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask31 : Nat := sunMask% [
  "g334/bg89/bg732/dffffbffffffdfffffdfffffdg23/dg34/bg222/dg17/dg11/dg113/dg214/bg11/bg1",
  "7/bg24/dg17/dg17/dg11/dg244/bg30/dg22/bdg22/bfffffbg11/bg17/bg186/dg17/dg11/dg65/dg185",
  "/dg11/dg11/dg400/bg35/bg17/bg59/bg11/bfffffbg1009/"]

/-- Packed bitset 32 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask32 : Nat := sunMask% [
  "g232/bg17/bg29/bg881/bfffffbg71/bfffffbg545/bg29/bg11/bg335/bg83/bg11/bg17/bg893/bg53/",
  "bg23/bg35/bg17/bg1009/"]

/-- Packed bitset 33 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask33 : Nat := sunMask% [
  "g268/bg40/bfffffbg11/bffffffbg64/bg17/bbg322/bg17/bg11/bg41/bg17/bg330/bfffffbg71/bfff",
  "ffbg545/bg29/bg347/bg83/bg29/bfffffbg11/bg875/bffffbg35/bg12/bg22/bbg35/bffffbg12/bg10",
  "09/"]

/-- Packed bitset 34 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask34 : Nat := sunMask% [
  "g15/7effff7ffffffefffffeg10/7eg34/7ffffffeg28/7ffffffeffff7ffffffeg17/bg53/bg23/bg11/b",
  "g35/bfffffbg17/efffffeffbffeg14/bffbg20/bfffffbffafffffbfffffefffffefffffaffffffffbg20",
  "/affbffbfffffag14/dfbfffdfffffbfffffdg11/df7fff9g17/bf7ffffffbffff7fffffffff9f3bg14/9f",
  "bfffffffffbf7bff9fbbffbfbbffff3g153/9g13/3fffff7g11/bfffffffff9f3g29/7fffffffff9f3ffff",
  "f3fffffffffbfbfffff7fffffffffdf7fffffbfffff3fffffffffdg11/dg41/dg11/dg53/dfffffdg158/e",
  "ff9ffaffdffaffffffffbfbeffdg17/9fbfffffffff9ffbffbfbfff9ffafffffbfffffafffffafffffag14",
  "/dffeffdg11/9fbaffffffffdfffffbfffffdfffffdfffffbg23/dg41/9g29/9fffff9fffffbg158/effff",
  "feg10/beg11/effff3g11/7g29/3bfffffbffff7eg28/7effff3g30/effff7fffff7g15/bf7bffbf3fffff",
  "ffffbffbffbf7ffffffeffff3bfffffeffbffbffff3affffffffbg13/7effffffffbfbfffff3bffdffffff",
  "ffaffffbaffffbefffffeg10/bfff9ffeffdffeffffffffbffffffffefffffag10/bfff9fbag16/bfffdff",
  "ffffffeg17/effdg19/bfffffffffdfffffffbfff9ffbffffbfffffffffbffbffffffffdffbffffbbffffb",
  "bffffbbffffbfffffffff9g11/9fffffffbbg14/dffefffffaffdffbfffffefffffeffdg11/df7afffffef",
  "fffffffdfffffff7fffdfffffff7g11/7ag22/7fffdffaffdf7fffdffeffff7ag28/7g11/7fffdf7ffffff",
  "effffffffdfffffff7efffffeg16/7eg32/df7eg10/7g195/bg11/bg26/bg20/bg11/bffbffbffbfffffbf",
  "ffffbg14/dfbbffdffeffffbeg32/dg11/dffefffffbffffbaffffbafffffaffffffff9fbfffdffeffdffe",
  "ff9ffafffffafffffaffdg17/dg23/dg29/dg17/dg17/dg11/dfffffdfffffdg14/eg10/baffffbfffffbg",
  "11/bffffffag22/bg11/bfffffbag11/eg41/affff7g41/7fffff7g77/7g11/7g153/dffeg16/7eg32/dg1",
  "4/effff7ffffffeg10/7fffffffffdfffffff7fffff7efffffeffdffeg182/dfffffff7fffdfffffff7g29",
  "/7fffffffffdf7fffff7g15/dfffffff7fffff7g11/7g147/df7fffffffffdf7g11/7fffdfffffff7g41/7",
  "fffffffffdg17/dfffffdf7fffdfffffff7g11/7fffffffffbffbffffbfffffbeg16/bffffffeffbfbefff",
  "fffffbfffffffbeffbffaffffbffffffeg11/effffffffbfbfffffffffbfffffbfbbffbfbffffffff"]

/-- Packed bitset 35 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask35 : Nat := sunMask% [
  "g154/bg77/bg11/bg41/bg454/bg17/bg11/bg41/bg17/bg330/bfffffbg71/bfffffbg545/bg29/bfffff",
  "bg425/bg29/bg17/bg736/bfffffbfffffbg11/bffffffbg40/bbg1207/"]

/-- Packed bitset 36 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask36 : Nat := sunMask% [
  "g232/bg11/bg35/bfffffbg875/bfffffbg71/bg551/bg35/bg41/bg11/bg197/bg65/bg23/bg113/bg17/",
  "bg449/bg83/bg29/bfffffbg1313/bg119/bg13/"]

/-- Packed bitset 37 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask37 : Nat := sunMask% [
  "g15/7eg17/eg46/7ffffffeg28/7ffffffeg322/bg29/7g23/7g11/7g11/3g29/7g17/7g167/bg17/bg11/",
  "bg47/bg336/efffffefffffeg71/eg11/eg17/eg317/efffffeg10/beg16/3g11/7g41/7g209/bg71/bfff",
  "ffbg17/bg359/7fffff7g24/eg70/7g305/bffffffeg65/effffbg30/efffffeg161/eg11/effffbg17/bf",
  "fffffeg22/bg11/bfffffbeg11/eg41/eg46/7g95/7g227/7ffffffeg28/7fffff7efffffeg733/"]

/-- Packed bitset 38 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask38 : Nat := sunMask% [
  "g16/eg11/efffffeg11/eg41/eg35/eg322/bfffffffffbg23/bg17/bg23/bfbg27/bg173/9g13/bg17/bg",
  "11/bg39/9fffffffbfffffffffbfbg15/dg13/bg294/eg11/eg32/9g17/bfffff9ffeg38/dffeffdg35/df",
  "ffffdfffffbg23/dg41/dg29/dfffff9g320/eg26/bfffffbg26/eg11/effbffffffffeffffffffbg14/eg",
  "20/dg13/bg27/bg43/bfff9fbg17/bfffdg29/dg19/bg17/bfffbfffffffbg21/dfffffffbg11/bg27/bg2",
  "3/dffeg23/eg17/efffffeg20/dg53/dg14/eg725/eg11/effffbg17/bffffffeg22/bg11/bfffffbeg11/",
  "eg710/dg23/dg323/bfffffffbfffffbg17/bg11/bg17/beffbfffffffbffffffeg11/eg10/bfffffffffb",
  "g22/"]

/-- Packed bitset 39 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask39 : Nat := sunMask% [
  "ffffdfffffdfffffdg11/dfffffdg29/dg23/dg41/dg17/dff9ff9ffffffffdfbffffff9ffffffffdfbg21",
  "/9fffffbg14/dffffbbff9fbfffbff9g14/dffdff9fb9g14/9fb9ffdffdfffff9ffdffdffffffffbff9ff9",
  "ffbffffbfffbffbg14/dffdffbfbg18/9ff9fffffbffbffffffff9fbg15/9fb9ffffffffbfbg15/dfffffd",
  "g11/dg41/dg17/dg17/dg29/dg155/9fffff9fbfffffbg15/dfbg21/dg25/bfffffbg15/9fbg15/9fbg11/",
  "bg294/dffbfffffbff9g14/bffdg32/bffbffbff9fffffdfffffbffbg26/dffbfffffbff9g22/bfff9fbff",
  "fffffffbfffffbfffffdfbfffbg17/9fffffbfbfff9fffffffbfffffffff9fbg15/9fbfffffffff9fffff9",
  "g13/bg303/9ffbg14/9g11/bffbg14/9ffbffffffff9ffbg14/9fffffbffbffffffff9g17/dffbffffffff",
  "dg293/dg17/dg11/dg29/dg11/dg53/dg11/dg302/bfffffdg11/9fffff9g17/dffffffffbffdfffffbg17",
  "/bffffffffbff9ffffffffbffffffffdffbffbffbff9ffffffffbffbg146/dffdffdffffffffbffdg17/dg",
  "14/dg11/9fffffbfffff9g11/dffdg17/dffffffffdffdff9ffdff9g11/9g16/bfffffbg11/bbffffbffff",
  "ffbg22/bg11/bfffffbbg22/bg11/bbg26/dfb9ffdfbbffdffffffffdffdfb9g17/dg17/bg11/dffffb9g2",
  "0/dfbfffdffdffdfb9ffdfbbffffffffdfbbg26/bfffffffbfffffffffbfbg21/bfbfffbfffffffbfffffb",
  "fffbfbfffbg11/bfbg11/bfffbfbg39/bffbg14/bffbg14/bffbffbffbfffffbg11/bffffffffbg11/bg11",
  "/bffbffbffbffffffffbffbg158/dg11/bfffffdfffffdg53/9fffffbg11/9fffffdfffffbfffffbg11/bg",
  "161/dg17/dg59/dg17/dfffffdfffffdg166/"]

/-- Packed bitset 40 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask40 : Nat := sunMask% [
  "g151/9g13/bg15/dg29/bg19/bg33/9fbg15/9fffffdg11/dg17/dfffffffbfffbg23/bg23/bg17/9fbg15",
  "/9fbfffffffffbg17/dg17/dg77/dg29/dg155/9fffffdg113/9g371/bfffffbg17/bg593/bg1337/dffff",
  "fdg17/dg55/bg21/dfbfffffffffdfbfffffbfffffffffdg91/bg23/bg11/bfffbfbg315/dg23/dg83/bff",
  "fffbg173/dg17/dg77/dfffffdg172/"]

/-- Packed bitset 41 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask41 : Nat := sunMask% [
  "g154/bg77/bg11/bg23/bg17/bg40/bffffffbg53/bg10/bg17/bbg394/bg17/bg336/bg59/bg11/bg503/",
  "bg47/bg35/bg1067/bg107/bfffffbg11/bg16/bg30/bg40/bbg65/bffffbbg70/bbg34/bbffffbg12/bg8",
  "8/bfffffbg17/bg11/bfffffbg90/bg11/bg35/bfffffbg733/"]

/-- Packed bitset 42 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask42 : Nat := sunMask% [
  "g16/dg17/dg116/bg59/bg53/bg23/dffffffffdffdg11/bffdffdg11/bg23/bg23/dg17/9g20/dg26/dff",
  "fffdg11/dg59/dg17/dg185/bg13/bg17/bg53/bg15/9fbg15/dg13/bg303/bffdg17/dg32/bfffffbffdg",
  "80/9g11/bg17/bg77/9fffff9g317/bg29/bg47/bg17/bg323/dg17/dg11/dg41/dg53/dg593/dg17/dg17",
  "/dg14/dg23/dg11/dffdg17/dg11/dffdffdffdg28/bfffffbg17/bg41/bfffffbg66/dg17/dg23/dg35/d",
  "g29/dfffffdg464/dg17/dfffffdg53/dg23/dg460/"]

/-- Packed bitset 43 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask43 : Nat := sunMask% [
  "g151/bffdg10/bffffffdffffffffdfbg27/bg14/dffffbfff9fffffbffdg17/dff9fbdg14/9fbfffdffff",
  "ffffdffdg11/bffdffdg35/bg20/dff9g17/9g17/9ffdffffffffbg17/dg17/dg41/dg35/dg185/bg29/dg",
  "71/9g17/dg320/dg17/dg32/bg14/dffffffffbg26/dffffffffbffdg22/bfffdfbfffffffffbg13/bfffb",
  "g29/9fffffffbg27/9fbfffffffff9fffffbg13/bg333/bg53/bg11/bg323/dg29/dg95/dg11/dg581/dg3",
  "5/dg14/dg23/dg11/dffdg17/dffffffffdffdffffffffdg28/bfffffbg47/bg11/bfffffbg35/bg30/dff",
  "dfbg12/dffdffdg17/dg29/dffffbdg26/dffdffdfbdg16/bg27/bg17/bfbg21/bfbg11/bg11/bg17/bg11",
  "/bfffbg329/bg71/bg23/bfffffbg173/dg17/dg59/dg17/dg178/"]

/-- Packed bitset 44 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask44 : Nat := sunMask% [
  "fef26ffeef6fffa26ffea26ffeabeffeb26ffeabfffeaaeffeee6ffebaeffffffffeaffffff7ffffb27fff",
  "a2effffffffea2effff36ffea26ffff66ffea26ffea3fffea3effffffff8f2fff80f5ffffffff8005ff800",
  "5ff8f0fff8205ffa327ffcc45ff898fffffffff885fff9f55fff905fff62fffffffff800dff8f45fffffff",
  "f8005ffaa27ffc44fff8015ff8315ff8ff5ff80f5ffc4f6ffd3f5ffa2f6ff80f4ff82f4ffaff6ffccf4ff8",
  "9feffffffff80f4ff9ff4fffaf7fff1fdff80fffff4fcffcfffff90f4ff88fcffffffff88fdff80f4ff8ff",
  "4ffff76ff90f4ff9014ff9054ff9014ff9014ff921cffb337ffded4ff9f9effffffff90fcff915ffffc55f",
  "ff01cff901fffffffff9f14ff9115ff92f4ffbf36ff9015ffd214ffb155ff9ff5ff99f5fff9f5ff99f5fff",
  "9f5ffb9f7ff9bf5ffbff7fffff7fff9g10/99ffff99f5fff9fffff9ffff99ffff99fdffdff5ff9bf5ff99f",
  "5ffbff7ffffffffddf5ff99f5ffffffff80f5fff005ffe227ff9405ff9005ff9305ffa2afffcc45ff8f8ff",
  "fffffffc455fff357fffffffff04dff920fffd11dff8f8dff800dff9f8fffffffff889ffff015ff8135fff",
  "fffff8cfdffffffffa2f6ff90f4ff80f4ff82g16/abfeffffffff80f4ff99fcfffcf5fff0fcfff0ffffa0f",
  "cfffff4ff90f4ffa2f6ffa2f6ff80f5ff80f5ff89fcff8f9cff88ffff888cff889cffc8ccff898cff8afcf",
  "feaaeffeefeffcfceg14/b9ccfffccdfff88eff888fffcccfffff8fff99fdff888cffaaaeff888dff88dcf",
  "f899cffafaeffffffffaffcff888fff99bfff88acffffffffaaafffcfceffcfceffffffff8f9cff99ccfff",
  "c8dfffc8cff888fff88fcffcf8cff888cff888cffffffff888dff889cff8bfcff8f94ff80f4ff8014ff911",
  "5ff8014ff8214fff21effaa36ffcfd4ffabbeg14/9f5ffff81ffff01effc45fffc01dff8f14ff8814fffff",
  "fffa336ff91f5ffb336ff915cff8f84ff91f5ffc445ffc444ffa185ff8f2fffa226ffa2f6fffc54ffcf8ef",
  "fffffff823cff9154fff80ffff00cff8a0fffffffffaf26ff8206ff8884ffa227ffa227ff84ffff899cffa",
  "f66ffa2f6ffa226ffa226g20/a3f6ffee6effafaeffffffffee7fffb366fffaf7fff22effa22fffb22effa",
  "fa6ffaf2effa2a6ffe2f7ffa237ffa636ffa3f6ffbf04ffb8fcffb804fff135ffb045ffb004fff206ffb33",
  "7fffef4ffb99efffffffff454fff144fff805fffc4cffb00fffbf1cffbf26ffb04effb815fffee6fffffff",
  "fb01fffb515ff9f15ff91f5ff911dffdf1ffff575ffb33fff9315ffbf37ffffffffd99fffffffffb115ff9",
  "9ddfffb15fff11dff911fff911fff9f15fff195ff9115ffb337ff911fff9115ff9515ff8f0cff99fdfff00",
  "4ff8004ff9804ff8004ff8604ffa2a6ffce44ff8f8effffffffa236ff9144fff805fffffffff20fffc44g1",
  "5/8004ffa2a6ff8005ff8cf4ff8f9cff8f44ff80f4ff9f64ffa2e6ff90c4ff9557ff8364ffa2f6ffcf46ff",
  "89ceffffffff9054ff9146fff845fff84cff824fff804cff8ff4ffbf55ff8044ffe266ff8045ff8054ff8f",
  "54g11/4fff804ffff04fffa64fffa05fffb15fffa26fffcc4fff98efffffffff854ffff44fff80ffff80cg",
  "16/aefff8f4fff804fffffffff80ffff835fffb36ffffddff80f4ff80c4ff9157ff804eff80f4ff9244ffa",
  "2f6ffcc44ff89cfffffffffc05fff9144fff84ffff26eff804fff904dffaf44ffc044ffa2e6ffb377ffc44",
  "5ffcc5cffafd4g146/8f8eff82f6ffffffff8206ff8a8efffaffff8f06fff7f6ffce46ff8b8effffffffa6",
  "16fffffffffa57fff20eff820fff921eff8f1fffc24effcf06ffa226ff8207ff8216ff8bfeffcfccffc4f6",
  "ffe444ffc444ffc546g15/777ffcc44ffcdeeffffffffc454ffd544fffc45fffc4cffdf5fffc44effcf44f",
  "fc4f4ffc444ffe666ffd555ffc454ffc5f6ff8f04ffc4f5ff9004ff812fff900fff9155ff8284ffe2f6ffe",
  "d4fffcfcfffffffff8114fff144fff805fff62effffffff800cff8f04ff8044ff8005ffa226ff8005ff801",
  "4ff8114ffbf06ffa0f4ffa084ffa0f4ffa214ffa204ffa226ffb337ffec44ffa98eg14/b144fffc45fff10",
  "cffffffffe45fffbf84ffffffffa404ffa226ffa005ffa2f6ffa336ff8fffffa3g10/801fff821fffc01ff",
  "f82ffffb33fffcc5fff899fffffffff809fff91fffff91ffffc5fffa41fffc21fff8f1fff801fff8f9fffe",
  "f3fff881ffff0g17/1g10/b915ffb337ff999dg16/77ff999fffffffff9115fff155fff955fffb9fff931f",
  "fff91fffff55ff9115ff9115ffb337ff9115ffb3f5ff935fff8f0fff8fffff8f0fff8f0fffffffffaf2fff",
  "8f8fffef6fffef4fff8fafffffffff8f3fffbf6fffff5fffffffffcf4fffcf0fff8f0fff8f0fff8f4fffff",
  "2fff8f0fff8f1fff8f1fff8f05fff1f5ff8105ffa327ff810dffc565ff830dffaf27ffdd55ff898fffffff",
  "ff9115fffffffff90ffff1fdff810fffffffff8ff5ff898dff8125ffffffff8f05ff9115ffa337ffeff6ff",
  "a2f6ffa3f6fff2feffa2f6ffa2f6ffb2f6ffbaf6fffff7ffeffeg14/b3f7fffaf7fff2feffffffffaffeff",
  "aff6ffe2f6ffa2ffffaafeffa2f7ffa2f6ffa3f6g146/bf0fff8ff6ffa126ff9117ffc446ffb117ffa206f",
  "fee67ffef67ff89feffffffff8016ff99eefff807fff00effc44fffc45effcf46ff8f16ffc88effa226ff8",
  "007ffa236ff8156f"]

/-- Packed bitset 45 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask45 : Nat := sunMask% [
  "fef26ffeaf6ffea26ffea26ffeaaeffea26ffeaafffeaaeffee66ffebaeffffffffeaffffff6ffffa27fff",
  "a2effffffffea2effff36ffea26ffef26ffea26ffea3fffea36ffffffff8f0fff80f5ffffffff8005ff800",
  "5ff8f0fff8205ffa227ffcc45ff898fffffffff801fff9f55fff805fff22fffffffff800dff8f05fffffff",
  "f8005ffa227ffc44fff8015ff8115ff8ff5ff80f5ffc4f4ff91f5ffa2f6ff80f4ff82f4ffaff6ffccf4ff8",
  "9feffffffff80f4ff9ff4fffaf7fff1fdff80fffff4fcff8fffff80f4ff80f4ffffffff88fdff80f4ff8ff",
  "4ffff76ff90f4ff9014ff9014ff9014ff9014ff9214ffb337ffdc54ff9f9effffffff90f4ff915ffffc55f",
  "ff01cff901fffffffff9f14ff9115ff90f4ffbf36ff9015ff9014ff9115ff9ff5ff99f5fff9f5ff99f5fff",
  "9f5ff99f5ff9bf5ffbff7fffff7ff99g10/99ffff99f5fff9fffff9fdff99ffff99fdff9ff5ff99f5ff99f",
  "5ffbbf7ffffffffddf5ff99f5ffffffff80f5fff005ffa227ff8005ff8005ff8205ffa22fffcc45ff8f8ff",
  "fffffffc455fff145fffffffff00dff800fff911dff8f8dff8005ff8f8fffffffff889dfff015ff8115fff",
  "fffff88fdffffffffa2f6ff80f4ff80f4ff82g16/abfeffffffff80f4ff99fcfff8f5fff0fcfff0ffff80f",
  "cfffff4ff80f4ffa2f6ffa2f6ff80f5ff80f5ff89fcff8f8cff88ffff888cff888cff888cff888cff8afcf",
  "faaaeffeefeffcdceg14/99ccfffccdfff88cff888fffcccfffff8fff99fdff888cffaaaeff888dff889cf",
  "f899cffafaeffffffff8ffcff888fff999dff888cffffffffaaafffcfccffcfceffffffff8f9cff99ccfff",
  "88dfff88cff888fff88fcff8f8cff888cff888cffffffff888dff889cff89fcff8f14ff80f4ff8014ff911",
  "5ff8014ff8014fff214ffa236ffcf54ffabbeg14/9f5ffff815fff01cffc45fff801dff8f14ff8014fffff",
  "fffa236ff91f5ffa236ff8114ff8f04ff91f5ffc445ffc444ff8005ff8f0fffa226ffa2f6fffc44ff8f8ef",
  "fffffff8014ff9144fff80ffff00cff800fffffffffaf26ff8004ff8004ffa227ffa227ff80ffff899cffa",
  "f26ffa2f6ffa226ffa226g20/a2f6ffee66ffafaeffffffffe67fffb366fffaf7fff22effa22fffa22effa",
  "f26ffaf26ffa226ffa2f7ffa237ffa236ffa3f6ffbf04ffb8fcffb004fff115ffb005ffb004fff204ffb33",
  "7fffcf4ffb98efffffffff454fff144fff805fff44cffb00fffbf0cffbf26ffb004ffb015fff666fffffff",
  "fb01fffb115ff9f15ff91f5ff9115ff9f1ffff555ffb33fff9315ffbf37ffffffff999fffffffff9115ff9",
  "9ddfff915fff11dff911fff911fff9f15fff115ff9115ffb337ff911fff9115ff9115ff8f04ff99fdfff00",
  "4ff8004ff8004ff8004ff8204ffa226ffcc44ff8f8effffffffa236ff9144fff805fffffffff00fffc44g1",
  "5/8004ffa226ff8005ff80f4ff8f14ff8f44ff80f4ff8f44ffa266ff8044ff9155ff8244ffa2f6ffcc44ff",
  "89ceffffffff8054ff9144fff845fff04cff804fff804cff8ff4ff9f55ff8044ffa266ff8045ff8054ff8f",
  "54g11/4fff804ffff04fff804fff805fffb15fffa26fffc44fff98efffffffff814ffff44fff80ffff80cg",
  "16/aefff8f4fff804fffffffff80ffff815fffb36ffffcdff80f4ff8044ff9155ff8044ff80f4ff8244ffa",
  "2f6ffcc44ff89cfffffffff805fff9144fff845fff26eff804fff804dff8f44ff8044ffa266ffb377ffc44",
  "5ffc454ff8f54g146/8f8eff82f6ffffffff8206ff8a8efffaffff8f06fff6f6ffce46ff8b8effffffff82",
  "16fffffffffa07fff20eff820fff820eff8f1fff8206ff8f06ffa226ff8207ff8216ff8bfeffcfccffc4f4",
  "ffc444ffc444ffc444g15/777ffcc44ffcdceffffffffc454ffd544fffc45fff44cffdf5fffc44cffcf44f",
  "fc4f4ffc444ffe666ffd555ffc454ffc5f4ff8f04ffc4f5ff8004ff800fff800fff9115ff8204ffa2f6ffc",
  "c4fffcdcfffffffff8014fff144fff805fff22effffffff800cff8f04ff8004ff8005ffa226ff8005ff801",
  "4ff8114ffaf04ffa0f4ffa004ffa0f4ffa004ffa004ffa226ffb337ffec44ffa98eg14/b144fffc45fff00",
  "cffffffffe44fffaf04ffffffffa004ffa226ffa005ffa2f6ffa336ff8fffffa2g10/801fff801fff801ff",
  "f82ffffb33fffcc5fff899fffffffff801fff91fffff91ffff45fff801fff801fff8f1fff801fff8f1fffa",
  "f3fff801ffff0g17/1g10/9115ffb337ff999dg16/77ff999fffffffff9115fff155fff915fff99dff911f",
  "fff11dffff55ff9115ff9115ffb337ff9115ff91f5ff911fff8f0fff8fffff8f0fff8f0fffffffffaf2fff",
  "8f0fffef6fffcf4fff8f8fffffffff8f1fff9f4fffff1fffffffffcf4fff8f0fff8f0fff8f0fff8f0fffaf",
  "2fff8f0fff8f1fff8f1fff8f05fff1f5ff8105ffa327ff8105ffc545ff8305ffaf27ffdd55ff898fffffff",
  "ff8115fffffffff90ffff1fdff810fffffffff8ff5ff898dff8105ffffffff8f05ff9115ffa337ffeff6ff",
  "a2f6ffa2f6fff2f6ffa2f6ffa2f6ffa2f6ffa2f6fffff7ffeffeg14/b3f7fffaf7fff2feffffffffaffeff",
  "aff6ffa2f6ffa2ffffaafeffa2f7ffa2f6ffa3f6g146/8f0fff8ff6ff8006ff9117ffc446ff9117ff8206f",
  "fe667ffee67ff89feffffffff8016ff99cefff807fff00effc44fffc44effcf46ff8f16ff888effa226ff8",
  "007ffa236ff8116f"]

/-- Packed bitset 46 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask46 : Nat := sunMask% [
  "g15/bfffffbg11/bfffffbfffffbg11/bg23/bg29/bg39/bffdg10/9fffbffdffffffff9f9fffffbfffdff",
  "fff9g17/9ffdffffddffffbfffffffff9f9dg14/9f9dffbfbg15/df9fffdfffffbffdffdfffffdg11/9ffd",
  "fffffdffffffffdffdff9g17/9ffdg11/dff9ffffffffdffffffff9fffff9g11/9ffdg26/dfbg15/df9fff",
  "dfffffffbfffdfdg21/dfffffffdfffffbfffdf9g15/df9fffdfffffffbg315/bffdg17/dff9ffdff9g17/",
  "bg20/dfffffdg17/dffffffff9ffdg14/9ffdg170/bg11/bfffffbg41/bg17/bfffffbg29/bg17/dfdffff",
  "ffdff9fdfffdf9fffffffffbfbfffff9fffbfbfffdffdffbfbg15/9fffffff9g15/dffdffffffff9f9dg14",
  "/9ffdffffffffdfdg303/bg11/bg17/bg11/bg35/bfffffbg11/bg323/dfdfffffffff9g17/9fdg21/9fdg",
  "15/9g17/9fdfffbg11/bfdg15/9g11/dfdg435/dfdg15/dfdg27/dfdfffdfdg23/dg11/dfffdfdffffffff",
  "fdfdfffdfdfffffffffdg11/dfffffdffdg11/dffdg29/dffdg20/dffdfffffdfffffdffdg17/dffdfffff",
  "dffffffffdffdffffffffdg17/bf9dffffbfffbfffffbfddffbf9dg10/dg17/bg11/9dffffbfffffffffbf",
  "ddffffffffbfddffbf9dffbfbfffbffdg16/dffffffdffffddg11/dfffffdg17/dg28/ddfffffdg28/ddg1",
  "1/dg20/bg17/bfffffffdfffbfffffbfbfffffdfffff9g11/bfffbfffffffbg11/9fffff9fffffffffbf9f",
  "ffbf9fffffbfffbg175/9fffff9g11/bfffffdg11/dfffdfbg11/bg11/dg15/dfdfffffffffdf9fffdfdff",
  "fffbfffdg11/df9g159/bg17/bg41/bg41/bfffffbfffffbg167/bfffffbfffffdg11/bg41/9g23/dg11/d",
  "fffffdfffffbfffff9g11/dffff"]

/-- Packed bitset 47 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask47 : Nat := sunMask% [
  "g151/bffdg10/bffffffdffffffffdfbfffffffffdg23/9ffffffffdffffbfffffffff9ffdg14/9fbdffff",
  "bg15/dfbfffdffffffffdffffffffdg11/bffdfffffdg47/dff9ffffffffdffffffffdfffff9g11/9ffdg2",
  "8/bg17/bg15/dg23/dg13/bg21/dfbg11/bg315/bg29/dg71/bg17/9g173/bg17/bg59/bg35/bg29/bffff",
  "fdfbfffffffffbfffffffbfffbfffffdg23/9fffffffbg15/dg11/9fbg15/9g317/bg29/bg53/bg11/bg32",
  "3/dg125/dg11/dg581/dffdg14/dg29/dffdg23/dg11/dg20/dffffffffdg11/dg26/bfbfffffbffffffff",
  "fbffdffffbg29/bg11/bdffffbg12/dg14/bfbdffbfbg48/dfffffdg17/dg29/dfffffdg29/dg32/bg35/b",
  "g25/bfffbfffffffbg11/bg17/bfffbfffffffbfffbg461/bg17/bg41/bg53/bg179/dg89/dfffffdg23/d",
  "ffff"]

/-- Packed bitset 48 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask48 : Nat := sunMask% [
  "g15/bg17/bg147/dg11/dg65/dg29/dg17/dg11/9g77/9fffff9g43/bg15/dfbg15/dg41/dfbg348/dg17/",
  "dffffffffdg38/dg23/dffffffffbg17/9ffdg170/bg11/bfffffbg41/bg53/bg17/dg11/bfffffdfbffff",
  "fffffbfffffffbfffbfffffdg23/bg37/bg15/9g317/bg11/bg17/bg47/bg17/bg323/dg29/dg41/dg53/d",
  "g757/bg17/bg29/bg11/bg35/bfffffbg30/dg17/dfffffdg47/dfffffdg62/bg17/bg17/bg25/bfffbfff",
  "ffffbg11/bg15/bfbfffbfbfffffffffbg743/bfffffbg17/bg41/bg47/bg22/"]

/-- Packed bitset 49 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask49 : Nat := sunMask% [
  "g183/dg41/dg17/dg17/dg23/dg179/dg47/dg11/dg414/dg53/dg304/dffffffdg100/ddg17/dg10/dg75",
  "5/dg23/dg83/dg515/dg11/dg17/dfffffdg102/dfffffdg29/dfffffdg11/dg46/ddffffdg41/ddg16/dg",
  "12/dffffddg28/dg30/dg46/ddg94/dg65/dg11/dfffffdg890/"]

/-- Packed bitset 50 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask50 : Nat := sunMask% [
  "g151/bg20/dffffffff9g11/dg32/dg14/9g17/9ffdg218/dg23/dg17/dg371/bfffff9g71/9g191/bg17/",
  "bg65/bg29/bg17/dffffffffdffbg17/bg11/bfffffdg23/dg23/dg11/9ffdg14/9ffdg860/dg674/dg26/",
  "dffdfffffdg11/dg26/bg17/bfffffbg44/dg14/bg14/dffbffdffffffffbffdg746/bg17/bg89/bfffffb",
  "g167/bg23/bg77/dfffffdg28/"]

/-- Packed bitset 51 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask51 : Nat := sunMask% [
  "fff7eg10/7fffff7ffffffeffff7eg46/7ffffffeg16/7ffffffeffff7ffffffeg58/dg17/dg23/dg17/df",
  "ffffdg35/dg21/dfffffbfffffbfffffdfffffbg23/bfffff9g29/dfffff9fffff9g41/bfffffdf7dfffff",
  "fffbf5fff9f5fffff7fffdffdff9fdfffffffff9ffdffff5fffff5fffffdfff9f5fffffffff9f5dfffffff",
  "fbfffffbf7g17/5g171/bg11/bg17/bg35/bg11/bfffffbg44/dg11/efffffcffffffff9g29/9ffcff9ffc",
  "g11/eg11/cfffffdffbffeg11/effdffdg11/cg146/bffeffffffffbfffffdfffffbfffffbffdg14/dffeg",
  "14/9fffff9fdcg11/effffdffffffcffdfddff9fddffdfdeffffffff9ffdg14/dfdg15/df7fffff7fffff7",
  "g15/dg25/7fffff7fffffdfffdf5fffff5fffdfdfffff5g15/dg13/5g147/bffefffffeg11/eg28/7effbg",
  "13/7fffff7eg16/7ffffffeffffffffbf7eg32/bf5effffffffbfffffff7fffff7fffbfdfffff5fffbf7ff",
  "ffffeffbg13/7fffff5eg11/effbfffffff5effbf7fffbffeffbf5ffffffeg20/9fdffffffdffbg14/dg14",
  "/bg11/dfdg12/dffffddffffddffffddffbfdg17/ddff9g11/9g14/dff9f7ffffffdg10/7fffff7dffff5d",
  "ffff5fffbfffffff7fffdg11/bf7fff9f5dfffffdg10/5fffff7g17/7fffbffffffffdg14/dfdeg17/efff",
  "ffeffff7g15/dffeffdfdfffffffffdffcffdfdfffff7fffffdcffff7fffffdcffdffdg10/7effffffffdg",
  "13/5cg11/cffff7g11/7dg10/7fffff7g24/effff7effffdfffffdcg23/cffff7eg334/7eg14/bf7g15/bg",
  "25/7ffffffeffff7fffffffffbf7fffff7fffff7efffffeffbg14/eg149/eg41/eg23/eg29/eg11/eg34/5",
  "ffffffdg11/dfffffdffff5dg10/7ffffffdg28/5dfffffdg10/5g41/7fffbg23/bg17/bg29/bg17/bg11/",
  "bfffffbfffffbg11/bg37/7dffbf7fffbfddg20/bg19/5dffff5dffffdfffbf7fffff5fffff5fff9f5fffb",
  "f7fffbf7fff9ffdg10/5g57/dg11/dg13/dg17/dfffffdfffdfdfffdfdfffffffffdg19/7ffffffdg16/7d",
  "fffffdffdfdg11/7dffdg11/df7dg10/7ffffffdffdf5fffffffffdffdffdfddffdg11/dffdg10/7g12/ef",
  "fbffffffffeffffffffbffeffffffffbffeg26/bg14/eg11/eg11/effbfffffbffeffbg161/bffffffffef",
  "fbg56/effbffeg11/eg11/eg11/efffffeffbg20/ef"]

/-- Packed bitset 52 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask52 : Nat := sunMask% [
  "fff7g11/7fffff7g11/7g47/7g35/7g189/dfffffbfffffbg35/bfffffbg35/9fffffbg61/7g11/7fffdg1",
  "7/9g23/9f7g21/bfffffbf7g318/dg17/dffffffff9g32/dff9g26/dffffffffbg17/dffdg11/dg164/dg1",
  "4/dg14/dg17/dfffffdffdg38/dg463/7g17/7g21/bf7g23/7g21/bfffffff7fffffffffbg35/dffffffff",
  "dg17/dg14/bg26/dfffffdg11/dffbg23/dg29/dg32/dffffffffbg29/9ffdfffffdg38/bffffffffdg14/",
  "dg31/7g33/dfffffdfffffff7g11/7g23/7fffffffffdg13/7g869/7ffffffdg17/dffff7g11/7ffffffdg",
  "28/7dfffffdg52/7g444/dg17/dfffffdffdg13/7dg17/dg10/7ffffffdffdg23/dg14/dg10/7g363/bg47",
  "/bg22/"]

/-- Packed bitset 53 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask53 : Nat := sunMask% [
  "g15/7g17/7eg46/7ffffffeg28/7ffffffeg340/7fffff7fffff7g35/7g41/7g17/7g300/dg17/dg41/dg7",
  "1/dg149/eg29/dg17/eg23/cg11/eg11/eg17/eg317/efffffeg40/7g48/eg365/dg41/dfffffdg47/dg16",
  "7/cg16/7dg10/7fffff7g24/efffffeg436/7ffffffeg22/7fffff7efffffeg167/eg95/eg46/7ffffffdg",
  "17/dffff7g11/7ffffffdg28/7dfffffdg10/7g41/7g173/7ffffffdg41/dffff7g29/7fffff7g746/"]

/-- Packed bitset 54 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask54 : Nat := sunMask% [
  "g225/dg17/dfffffdg35/dg179/dfffffdg41/dg1253/dg59/dg17/dg83/dg53/dg71/dg161/dg41/dg41/",
  "dg1187/dg71/dfffffdg29/dg185/dg71/dg464/"]

/-- Packed bitset 55 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask55 : Nat := sunMask% [
  "g183/dg41/dg17/dg41/dg179/dfffffdg35/dfffffdg360/dg17/dg41/dfffffdg53/dg808/dg23/dg17/",
  "dg371/dg17/dg65/dg869/dffffffdg11/dfffffdfffffdg46/ddg1069/"]

/-- Packed bitset 56 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask56 : Nat := sunMask% [
  "g20/bfffffbg29/bg108/dg11/dg47/dg23/dg11/dg17/dg160/bg11/bfffffbfffffbdfffffdffffbffff",
  "ffdg16/bffffffdfffffdg52/bg37/dg47/dg59/dg161/dfffffffffbfffffffdfffbg23/bg13/dfffffdg",
  "21/bfffffffdfffbfdfffffffffbfffffffdg11/dg292/dffffffdg10/ddfffffdg22/dg53/ddffffddg17",
  "/dg21/bg17/bg41/bg41/bg11/bg173/bfdg11/dfffbfdg10/dg16/bdg12/dffffdfffffddg16/dg10/bdf",
  "ffffdg16/bdg160/bg11/bfffffbg17/bg23/bg108/dg23/dg17/dg41/dg17/dg34/bg17/bg107/bg17/bg",
  "41/bg510/dg16/bg11/bfdffffdffffbg12/dg12/dg10/ddg16/dfffffdffffffdffffdffffbg11/bfdfff",
  "ffdg297/bg11/bg11/bg23/bg19/dfffffdg29/dfffffffffbfffffffdfffbfdg727/"]

/-- Packed bitset 57 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask57 : Nat := sunMask% [
  "g261/dg203/dfffffdg35/dfffffdg360/dg17/dg41/dfffffdg53/dg304/dffffffdg11/dfffffdg82/dd",
  "g17/dg340/dg35/dg23/dg11/dfffffdg371/dg17/dg822/dffffdg17/dg12/dg10/ddg16/dg12/dffffdg",
  "1178/"]

/-- Packed bitset 58 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask58 : Nat := sunMask% [
  "g225/dg23/dg29/dg185/dfffffdg35/dfffffdg1253/dg35/dg41/dg17/dg353/dg17/dg59/dg767/dg17",
  "/dg23/dg17/dg17/dg1178/"]

/-- Packed bitset 59 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask59 : Nat := sunMask% [
  "g452/bfffffbfffffbffffffdffffbg23/bg12/dg785/dg101/dg46/bg17/bg41/bg53/bg173/bg30/dg16",
  "/bdg17/dfffffdg35/dg17/dg160/bg17/bg17/bg23/bg150/dg41/dg17/dg34/bg125/bg17/bg41/bg510",
  "/dg35/dg17/dg41/dfffffdg11/dg322/bg11/bg11/bg831/"]

/-- Packed bitset 60 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask60 : Nat := sunMask% [
  "g177/dg83/dg17/dg191/dg11/dg23/dfffffdg360/dg17/dg41/dfffffdg35/dg17/dg11/dg292/dfffff",
  "fdg11/dfffffdg22/dg59/ddg17/dg329/dg10/dg17/dg12/dffffdfffffddg34/dg17/dg329/dg41/dg41",
  "/dg780/dffffdg30/dg11/dg29/dffffdg24/dg1153/"]

/-- Packed bitset 61 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask61 : Nat := sunMask% [
  "g20/bfffffbg11/bg59/bg11/bg34/9ffffffbg10/bbddffbbfdffbfdfff9bddffbbffffdfdg16/bdg11/d",
  "dg15/bdg15/9bddg22/dg12/dg23/dg77/dg17/dg21/bg10/bbffffbbfffffbffffdfdfffbbffffdfdfff9",
  "fdg10/bffffdfffffffdffffbffffdg23/9bffffbg320/dg20/bffdff9g17/bg14/dfffffdfffffdg26/9f",
  "fdffbg11/dffdg11/dffbg11/bfffffbbfffffbffffbbffffbbg47/bffffbg29/bbffffbg17/bg11/bffff",
  "fbg11/bg11/bg47/bg23/bg11/bg17/dfddfffffdffffffffbfddfffffdffffdfffffffffbfffffdfdfffb",
  "g53/dfddg14/9ffdg10/dg10/bg29/bg71/bfffffbfffffbg169/dg15/bfdfffbfdg27/bg13/dfffffdfff",
  "ffdg27/bg31/dg146/bffffffbg16/bbg10/bfffffbbg10/bg59/bfffffbbg24/dg29/dg21/dg13/dg45/d",
  "fdfffffffffdg11/dfdg154/bg11/bfffffbg11/bg29/bg17/bg29/bfffffbg330/ddg50/dffdffffddg16",
  "/dfffffffffdffdffdffdffffffffdffdffffffffdfffffbg11/bfffffbbffffbbffffbbfdff9fddfffbff",
  "ffffdfffdg13/ddg10/ddg16/dg10/bfdffbbddffbbffff9ffdffffffffdfddffffdg77/dg35/dg27/dg35",
  "/dg13/dg17/dfffdfffffffdg17/dfffffffffdfdfffdfdfffffffffdg468/bg10/bbg10/bbg41/bg23/bg",
  "10/bbffffbg215/dg35/dg17/dfffffdg23/dffff"]

/-- Packed bitset 62 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask62 : Nat := sunMask% [
  "g165/dffffffdffffdfffffdg11/dg29/ddg34/ddg22/dg197/dg29/dg785/dffffffdg17/dffffdg17/dg",
  "59/ddg17/dg10/dg318/dg47/dfffffdg352/dg29/dg107/dg660/dg29/dfffffdg11/dg64/dg30/dg29/d",
  "ffffddg11/dg16/dg113/dg77/dg59/dfffffdg890/"]

/-- Packed bitset 63 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask63 : Nat := sunMask% [
  "g165/dg11/dg47/dg35/dg23/dg185/dg41/dg426/dg35/dg17/dg304/dffffffdg10/ddfffffdffffdg77",
  "/ddg17/dg10/dg755/dg107/dg600/dg53/dg35/dg17/dg47/dffffddg41/dg16/dg12/dffffdg29/dg77/",
  "dg161/dg11/dfffffdg890/"]

/-- Packed bitset 64 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask64 : Nat := sunMask% [
  "g165/dg11/dg83/dg23/dg185/dg11/dg29/dg360/dg59/dfffffdfffffdg47/dg11/dg292/dffffffdg10",
  "/ddfffffdffffdg17/dg59/ddg17/dg10/dg312/dfffffdg53/dg382/dg83/dg23/dg600/dg89/dg17/dg4",
  "7/dffffdg30/dg11/dg29/dffffdg23/ddg196/dg59/dfffffdg890/"]

/-- Packed bitset 65 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask65 : Nat := sunMask% [
  "g145/dg26/dffbfdfffdg11/dfdg16/bdg12/dg15/bg16/bbg24/dg36/dg95/dg32/bbffffbbfffffbffff",
  "dg11/dfdg16/bffffdfffffffdffffbffffdg23/bg347/bfffffdg71/9g191/bfffffbg23/bg71/bg31/df",
  "fffffdg17/dffffdg15/dfdg57/dffdg14/dffdg10/dg316/bfdg27/bg25/dg59/dg170/bg17/bg71/bg31",
  "/dg29/dg21/dg13/dg47/dfffffffffdg11/dfdg687/dffdg14/dffdffffffffdg17/bffffffbffffbffff",
  "fbbfdffdfdg15/dg26/dg32/bbdfffffffffdffdffffffffdfddg196/dg21/dg35/dfffffffdg478/bg11/",
  "bg53/bg35/bg309/"]

/-- Packed bitset 66 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask66 : Nat := sunMask% [
  "g151/bbfd9ddfddffbb9f999bdd999f99b99b9bbbfb99fddfdfdf9bf999fb99f9db9f999bfb99ff99dfbfb",
  "bb99f999d9bf9b9df9d9f9bf9999b999bffbbbg12/d9b999ffffff9f9f999f9ff9ffbbffffffff9f9b9bg1",
  "0/dfdfdfddffbbbbbfbffb9f9fff9f9f999ffbb9ff9b999fdf99ff9f9b9ffb99dfffdd9ffbf9ffffff9fff",
  "99ffffff9fdb99fdddfd9b9fb99f99b9fb99f999b9f9999bbb9ddfb9b9b9bffdddffffffff9fd9bf999dbb",
  "d99fbddffdfd999bb999ddbbdddfffffffffd99bb99999bbfffbbg13/bbbbbbddffdfdbbf9fddbf9ffbbff",
  "fdfbfdfd9bf9fd9fffff9bfbfddffdfdbbf9fdfff9fd9bfffd9bf9fdfffbff9bf9fffffffd9bf9fdfffdff",
  "9bfffd9bf9fffffffd9ff9fffffffdbbf9g152/bbffb999df9ffbffbffffff999dfb99fdf9bfbdffffffff",
  "999df9dfddfdf99df99f9ff9fffdffffffff99ddf9ffffff9dfdf9d9ddf9999df9ffffff9ffff9ffffff9b",
  "9df9dddddf9b9f9999f99ffb99fb99b9f99f9f9fbbbbbbb9b99ffddfdd999d999f99999999f9999f9fdff9",
  "99999bb999ddf9999f9bd9f999ffffff999fd9bffbbb99ffb9ffffff999999ffffffbbbfbbbbbffbfbbffb",
  "bfbffffbbfbbbbffbbbbbfbfffffffbbbfbbffffbfbbffbbbfffbbbfffbfbbbfbbbbffffbbbffbbfffbbff",
  "ffffbbbfbbffffffbbffbbffffffbbbfbbdddddddfdfddd99d99fbf9f9d9b9d9d999fbdf99b9f9b99fddfd",
  "dfffffffdf9999f9f9fdd99fd9dff999d99f99ffffffdddfdfd9fb99d9f999d999ffffffffd9ff99ffffff",
  "d9bd99g144/dfddfd9f9f999f9fd9ff9df99fbfd99fdb9bg12/dfdfdd9ff999bfbbbbdf99b99f9f9d9ff99",
  "99fffd99fd999dfdfdf9ff9fffff999bfb9b9ffbbbbbfffbbffffffdfddddg12/999d99fb9ff999bddbfff",
  "fff999db9bdbd9fffffffdb9f99ffbfbb999dfd999f999ffd99999f99ffffff999f9bbbffbbd99d99b9fd9",
  "9bfbfbb99ff99ffffff999d99g144/dddffd9b9ff9999ff9fbbffb99bfffffffff999ffdb9bffffdfffd99",
  "9ff9df9ff9ffffffbffffbfffffbffffff99dff9999ffb99fff9f99ff9999ff9bfbffb99g10/999ff9dfdd",
  "fddfdffdffffffffddfdddfdfdddddffdffffffdfdffddddfdfdddfddfddffddddfddddffddffdffdffffd",
  "fdddfddddfffddfdfddfddfddfddfdfffffffdfffdffffffddddg152/9f9f99dff999ffffff9fb9d99f9d9",
  "b9ff9b9bfbbbfffffff9f9f999f999b9f99bb9f9f999ff9999f9b999fd9999f9f9b9ff999df9999ffbbbbb",
  "fbbbb9fffd9g14/dfdfbfffbf999f9fff9fff99bfff99df9ff99fbfffffffdddfdfbbbfbf9fffff999fbf9",
  "99fbf9fff9fbbbfbfffffff999fff9bff9ff99f9f99ff9fbfbfbf99ff9fffffff99df9fdddddf9bbf9ffff",
  "fffffdff999b9f9ffffffd9fbb9b9f99fddfddd9999999f999d999bb99f9f999fff9f999b9b99d99b999f9",
  "b99f999d999999df999bfbbbff9ff99ffffff999f99dddddddfdfddddddddfffdfdffffffddffdffdddfdf",
  "dfddfdddddddddddddfdddfddfdfddfdfdddffdddddffdddddddddfdfdfddfddddddddddddfddffffffddf",
  "fddffffffddddfdffffff9bdfff99999fff99ff99bbdfbbbbbffbbbfff9b99fdddddfddffdf9f999f9999b",
  "fffffff9ff99f999bdfbbfbbf9b9f9f9bf9bfdb999f99999fffffffd9ff9fffffff99999fddfdddffffffd",
  "bdb9ffbd9f999ffd999d99b9bd9bbb9fddfdddddd9bd999bffb9999d9b9dddfdddffdddf9db9999d99999d",
  "fdf9ff999d9d9f999d999bffbbb99ff9bffffff9ff9f9fffffffbff9dg12/d9ffdffffffff9ffbdb9ffbfd",
  "dffdd9ffffddfffdd99ffbd99ff9d9fff9d99ff9d9fff9d9dfffffbffbfddff9d99ff9dffffff9bffbdfff",
  "fff99g292/ddffdddfff9999ff9ffbfffb99ffd9ddffdf99ffbbb9ff9fddffddbfff999fff9999ffbb99ff",
  "999ffff9f9ffd9ffffff9bfffb99ff99ffffff9dff99bfffbb99ff99ffffff9bff9bdddddf9fbfbb99f99f",
  "fb99fbdfffdfbbbbfbffffffbbbbbfdddddfdb999b9fd99b9999bbbbbffbdffddfbbbbbbf9df9b999f9f99",
  "f99bd99b9bffffffbfbfbbd9ff9bffffff99b99bffffff9b9f9fddfddffb99ff99b9df99999f9999bfb9b9",
  "9fddfddf99999fdf999f9999ff9b9f9fffffffdddfff99d99ff99fff99f99ffddddg14/9ff9g13/ddddddd",
  "bdf9999f999fb99f999b9d999999fbb99fff9b99fffffff9999999f999bffffffbbbfbb9ff9f9999b9b9fd",
  "999999f9b99fd9ddd999f9999b9ffffffd9ff99ffffff99f999"]

/-- Packed bitset 67 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask67 : Nat := sunMask% [
  "g151/bbf99ddfddffbb9f999b9d999f99b99b9bbbfb99fddfdfdf9bf999fb99f99b9f999bfb99ff999fbbb",
  "bb99f99999bf9b99f999f9bf9999b999bffbbbg12/99b999ffffff9f9f999f9bf9ffbbffffffff9f9b9bg1",
  "0/dfdfdfddffbbbbbfbffb9f9bbf9f9f999ffbb9ff9b999fdf99ff9f9b9ffb99dfffdd9ffbf9ffffff9fff",
  "99ffffff9f9b99ddddfd9b9fb99f99b9fb99f999b9f9999bbb999fb9b9b9bfddddffffffff9f99bf9999bb",
  "999fb9dffdfd999bb999d9bbdddfffffffffd99bb99999bbffbbbbg12/bbbbbbddffdfdbbf9fd9bf9ffbbf",
  "ffdfbfdfd9bf9fd9bffff9bfbfddffdfdbbf9fdfbf9fd9bfffd9bf9fdfffbfd9bf9fffffffd9bf9fdfff9f",
  "d9bfffd9bf9fffffffd9ff9fffffffdbbf9g151/bbbffb999df9fbbffbffffff999dfb99fdf9bfbdffffff",
  "ff999df9dfddfdf99df99f9ff9fffdffffffff99ddf9ffffff99fdf9d99df9999df9ffffff9ffff9ffffff",
  "9b9df9dddddf9b9f9999f99ffb99fb99b9f99f9f9bbbbbbbb9b99fdddfdd9999999f99999999f9999f9f9f",
  "f999999bb999d9f9999f9b99f999ffffff999f99bffbbb99ffb9ffffff999999ffffffbbbfbbbbbfbbfbbf",
  "fbbfbffbbbbfbbbbbfbbbbbfbfffffffbbbfbbbfffbfbbffbbbbbfbbbfffbbbbbfbbbbffffbbbfbbbfffbb",
  "ffffffbbbfbbffffffbbffbbffffffbbbfbbdddddddfdfddd99999fbf9f9d9b9d9d999fbdf99b9f9b99fdd",
  "fddfffffffdf9999f9f9b9d99f99dff999d99b99ffffffdddfdfd9fb99d9f999d999ffffffffd9ff99ffff",
  "ffd9b999g144/dfddfd9f9f999f9f99ff99f99fbfd99f9b9bg12/dfdfdd9ff999bfbbbb9f99b99f9f999ff",
  "9999ffb999fd999dfdfdf9ff9ffdff999bfb9b9ffbbbbbfffbbffffffdfddddg12/999d99fb9ff999bddbf",
  "fffff999db9b9bd9fffffff9b9f99ffbfbb999db9999f999ffd99999f99ffffff999f9bbbffbbd99d99b9f",
  "d99bfbfbb99ff99ffffff999d99g144/dddffd9b9ff9999ff9fbbffb99bfffffffff999ff9b9bfffddfffd",
  "999ff99f9ff9ffffffbfbffbfffffbffffff99dff9999ffb99fff9f99ff9999ff9bfbffb99fffbffffff99",
  "9ff9dfddfddfdffdffffffffddfdddfdfdddddffdffffffdfdffddddfdfdddfddfddffddddfddddffddffd",
  "ffdffffdddddfddddfffddfdfddfddfddfddfdfffffffdfffdffffffddddg152/9f9f999ff999ffffff9fb",
  "9d99f999b9ff9b9bfbbbfffffff9f9f999f999b9f99bb9f9f999ff9999f9b999fd9999f9f9b9ff999df999",
  "9bfbbbbbfbbbb9fff99g12/dfdfdfbfbfbf999f9fff9fff99bfff999f9ff99fbfffffffdddfdfbbbfbf9ff",
  "fff999fbf999fbf9fff9fbbbfbfffffff999fff9bff9ff99f9f99ff9fbfbfbf99ff9fffffff999f9fddddd",
  "f9bbf9ffffffffb9ff999b9f9ffffff99fbb9b9b99fddfddd9999999f9999999bb99f9f999fff9f999b9b9",
  "9d99b999f9b99f999d9999999f999bfbbbbf9ff99ffffff999f99dddddddfdfddddddddfffdfdffffffddf",
  "fdffdddfdfdfddfdddddddddddddfdddfddfdfddfdfdddffdddddffdddddddddfdfdfddfddddddddddddfd",
  "dffffffddffddffffffddddfdffffff9b9fff99999ffb99ff99bbdfbbbbbffbbbbff9b99fdddddfddffdf9",
  "f999f9999bfffffff9ff99f999b9fbbfbbf9b9f9f9bf9bfdb999f99999fffffff99ff9fffffff99999fddf",
  "dddffffff9bdb9ffbd9f999ffd999d99b9bd9bbb9f99fdddddd9bd9999ffb9999d9b9dddfdddffdddf9db9",
  "999d99999df9f9ff999d9d9f999d999bffbbb99ff9bffffff9ff9f9fffffffbff9dg12/99ffdffffffff9f",
  "fbdb9ffbfddffdd9ffffddfffdd99ffbd99ff9d9fff9d99ff9d9fff9d99ffffbbffbfd9ff9d99ff9dfffff",
  "f9bffbdffffff99g292/ddffdd9fff9999ff9ffbfffb99ffd9ddffdf99ffbbb9ff9fddffdd9fff999fff99",
  "99ffbb99ff999ffff9f9ff99ffffff9bfffb99ff99ffffff99ff99bfffbb99ff99ffffff9bff9bdddddf9f",
  "bfbb99f99ffb99fbdfffdfbbbbfbffffffbbbbbfdddddf9b999b9f999b9999bbbbbffbdffddfbbbbbbf9df",
  "9b999f9f99f99bd99b9bffffffbfbfbb99ff9bffffff99b99bffffff9b9f9fddfddffb99ff99b9df99999f",
  "9999bfb9b99fddfddf99999f9f999f9999bf9b9f9fffffffdddfff99d99ff99fff99f99ffddddg14/9ff9g",
  "13/dddddd9b9f9999f999fb99f999b9d999999b9b99bfb9b99fffffff9999999f999bffffffbbbfbb9ff9f",
  "9999b9b9fd999999f9b99f999d9999f9999b9ffffff99ff99ffffff99f999"]

/-- Packed bitset 68 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask68 : Nat := sunMask% [
  "g151/bffdffffffffbfbffffffdffffffffdfbffffffffdg17/bfffffd9ffbfffffdffbfbffbbffbfd9ffd",
  "g19/bffbbg13/d9fbg12/9g10/bg24/dfffffdffffbbg22/bg12/9fffff9g29/9g10/bg27/dfdfffffffff",
  "dfffffdfffffdfdg17/dfffdfffffffdfffdfffffdfdg56/dg12/bg28/ddg10/dffffffbffffd9ffbfdfff",
  "fff9ffbg20/bg17/9g11/bg187/dg14/dfffffdffdfffffdg11/dg11/dg44/dffdffffffffdbff9g32/bff",
  "9ffdffdfbfffbf9fff9f9bg10/dffddfd9ffffbbfdff9dff9g19/bfffbff9ffbfffffffb9fdfffffffffbg",
  "11/bg47/bg17/bfffffbg55/dffdfffdg16/9g11/9ffffffdffffdg11/99fffffffdg11/dfffbg11/dg29/",
  "9g10/dg156/bg43/bffbbfbfffbffffbbfffffbg13/bffbg30/bfffffbg38/dg17/dff9g11/dfffffbfdbf",
  "fffd9ff9fdfffdff9g10/d9ffbffffffffbffbg14/dff9fffffffddg292/dffdg23/dg15/dffffddfdg29/",
  "dffdffffffdfdffdg30/dg10/ddfdg156/9g59/bfffff9fffffdfffff9fffff9fffff9g11/bg11/bg307/d",
  "dfdg35/dffffffffddfdffffffffdfffffdffdffdfffffdffdffddfffffffdffdg30/dg10/ddg29/dffdg1",
  "4/dff9ffffddfdfffdfffffffdffdffffffffdffddffffffffbffbfdfffdffffffffbffbg14/9ff9ffffff",
  "ffbfffffffdg15/bfbfffdg10/bffdfffdg13/bffbffffffbf9fffdg11/9fbfffffffffdg25/bg14/bffbf",
  "ffffffffbffbg31/bbffbg19/bbffbfffffbfbfffffffffbfbfffbfbg15/bg14/bffbg301/dfffffdg21/d",
  "fffffffbfffffbg11/bfffbf9fffbfbfffffdfffdf9fffffffffdg35/bfffff9fffffff9ffffffdfdfffff",
  "fbffffffffbg23/bffbg11/bffffddfbbffbffbg17/9ff9g14/bg14/bg25/dbg17/dfbdfffffffbffdfff9",
  "ff9fddfdffbffffffff9bffffffffbg17/dfddff9g29/9ffdg19/dfff9g10/bfffff9dfffffffbffffffff",
  "fdfffffff9fff9fdffddg11/bf9ffbffdffbdfbffbbfdfff9g10/bbg31/"]

/-- Packed bitset 69 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask69 : Nat := sunMask% [
  "g154/dffffffffbfbffffffdffffffffdfbffffffffdg17/bfffffdfffbfffffdffbffffffffbffdg41/bg",
  "173/dg23/dg23/dg11/dg134/bg11/bg349/dg59/bg11/dffdffdffffffffdffdg66/bg47/bg17/bfffffb",
  "g350/bg43/bfffbg10/bbfffffbg13/bg120/bfffffbg11/bg23/bg371/dfdg29/dfffffffffdfdg33/dg6",
  "31/dfffffffffdfdg29/dfffdfffffffdg75/dffdg17/bfffffdg29/dffffffffbffbfffffdffffffffbg2",
  "9/bg23/bfbg17/dg29/bfffdg23/dg43/bg12/bg31/bbffbg19/bbffbfffffbfbfffffffffbfbfffbg343/",
  "dg29/bfffffbg11/bfffbg13/dfffdf9fffffffffdg41/dfffffffbg15/bg35/bg11/bfffffffbfffbg23/",
  "bg55/dg18/dg10/bffffffbffbfdfffffbg18/bg17/dg35/dg52/bg17/dfffffdffdg20/dfffffbffbffdg",
  "47/"]

/-- Packed bitset 70 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask70 : Nat := sunMask% [
  "g151/bffdffffffffbfbffffffdffffffffdfbffffffffdg17/bfffffd9ffbfffffdffbfbffbbfffffdffd",
  "g38/9fbg12/9g41/dffffbbg22/bg18/dg40/bg27/dg11/dg11/dg23/dfffffffdfffdfffffffdg56/dg12",
  "/bg28/ddg10/dffffffbffffd9ffbfdffffff9ffbg20/bg29/bg346/bg11/bg23/bg60/bg11/bg65/bffff",
  "fbg560/bg53/bg304/dg77/dfffffffffdfdg33/dg11/dfdg578/ddfdg35/dffffffffddfdffffffffdg11",
  "/dfffffdffdffddfffffffdg44/dg30/dg26/dfdg27/dffffffffbffffdfffdffffffffbg37/dg15/bg49/",
  "bfffdg67/bg12/bg32/bg22/bbffbfffffbfbfffffffffbfbg36/bffbg337/bg17/bfffbfbg17/bg51/bff",
  "fffffbg15/bffffffffbg38/bfffffdfbbffbffbg35/bg59/dffdfffffffbffdffffffffddfdffbfffffff",
  "f9fffffffffbg17/dg35/9g22/dg47/dfffffdffdg20/dg11/dg47/"]

/-- Packed bitset 71 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask71 : Nat := sunMask% [
  "g154/dffffffffbfbffffffdffffffffdfbg33/dffbfffffdffbfffffbffbffbg25/bbg14/dg14/9g41/df",
  "fffbbg22/bg12/9fffff9g29/9g50/dg11/dg23/dfffffffdfffffffffdfdg492/9g71/dg41/bg38/bg71/",
  "bg115/ddg35/dg29/dg10/dg390/bg458/dg11/dfdg222/dg17/dfffffdg370/dfffffffffdfdg17/dg11/",
  "dfffdfffffffdg33/dg11/dg32/dg22/dg17/dg11/ddffffffffbffbfffffdffffffffbg17/dff9g32/bfb",
  "g35/bg11/bfffdg11/dg37/bg510/bfffffbg59/bfffffbg71/bg35/dg146/bg56/bg47/bffffdg12/bg16",
  "/bffffffbg43/"]

/-- Packed bitset 72 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask72 : Nat := sunMask% [
  "g154/dffffffffbfbffffffdg10/bffffffffdg17/bg15/dffbg10/dg218/dg21/dg23/dfffffffdg11/dg",
  "69/bg47/bg17/bg23/bg328/dg59/dg11/dfffffdg78/bg47/bg17/bg400/bffbg32/bffbg128/dg380/dg",
  "20/ddfdg29/dffdg11/dg30/dg236/dg23/dg380/dfdg29/dfffdfffffffdg33/dg125/bg17/dg35/bfbg4",
  "5/bfbfffdg508/dg29/bfffffbg11/bfffffdg17/9g131/bg83/dg29/bg11/dfffffbg72/dffdg23/dg16/",
  "9dfffffffbg17/dfffdfdffdg20/dfffffbffbffdfffdg43/"]

/-- Packed bitset 73 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask73 : Nat := sunMask% [
  "g151/bffdffffffffbfbffffffdf9ff9bffdf9ffbffbffddffffffffdfffffff9fffff99ffbf9ffddffffb",
  "bfd9f9ffd9ff9g13/9ff99fbffbbg13/d9f9ffffffffbfff9g19/9fff9g17/dffffbbfffffff9g11/9ffbf",
  "ffffbdfdfffffffff9g13/9ffbffffffffbfff9fffffffbffbffffffffdfffffbffbg14/dffbffddffffff",
  "fbfffdfdg14/9fffffddffffdffdff9dfbff9ffdg15/dfbffbffbfffffbg14/bffbg297/bg22/9fffff9df",
  "fffbg11/9g17/9g17/9bg17/9ffffdg11/bg11/9bffffddffdf9bff9f99ff9g13/9fff9fbfffbfbffffffd",
  "ffdfbfff9fffffff9bg10/dfffdff9ffbf99ffff99ff9g19/bfffbff9g10/bbg10/bbffffbbfffffbg46/b",
  "fffbfbfffbfbg11/bbffffbbg20/bfffffffbbffbfffffffbffffffdfddfdfffdfd9fdfffbfbg14/dff9bf",
  "fbfbffddg17/bfbffd9ffdfffffffd9ff9fffffffddffdffffffff9f9dg14/9ff9ffffffff9fdg302/9fff",
  "9g25/bg15/dfffffffdfffffffff9f9fffdf9g11/bfffbg11/9fffffdfffffffbfff9fffffff9g293/dffd",
  "g26/dffdffdg20/dg26/dffffffdfdffdg14/dg15/dg10/ddfdg578/ddfddfdfffdfdfffdg20/dfdffffff",
  "ffddfddg13/dfffffdfffdfdffddfddffdfdffdffdg12/dffdfdfffdg11/dfffffffddg16/d9f99ffffbff",
  "ffffdg10/bfffbfbfffffdffdg11/dbfbbfffffffdff9dffbfbfffffbffdfffdffffffffbf99ffff9dffff",
  "ffff9ff9g14/dfddffffffffbfbbffbffffffffdf9ff99fbff9bfffffffddffdf9ff99g10/bbfddffdfdff",
  "ddffdffdg25/9ff99ffffbbfbfff9fffffffbffbfffffffffbff9g29/bffbffffdfffdf9g11/bbffbfbbff",
  "bf9fffdf9bff9f9g23/9fff9ffffffffbg10/9bg302/bffbffbg23/bfbbg10/bfffbg13/bbffbfbffffffb",
  "g10/bbg16/bfffffbfffbfbbffbfffffffbbfffffffddf9fffbf9bf99ffffbffffffdfbffbffffffffbbfb",
  "ffdfffdfffffbg13/bbffffdfffdg26/bg28/9bf9g23/bffffffffbffbffbffbg14/bg11/bbfbg20/bbfbf",
  "ffbg49/dfffbffbffffbbffbfbffffffffbff9bfbff9fffbfbffffffff9fffbg13/bbffbf9ffbff99fbbff",
  "fffffddg11/df9bfdffdfffffffffbffbfffffff99ffff"]

/-- Packed bitset 74 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask74 : Nat := sunMask% [
  "g151/bffdffffffffbfbffffffdfbffbbffdfbffffffffdg17/bfffffd9ffbfffffdffffbfffbfffff9ffd",
  "g19/bffbbg14/dfbg12/9g23/bg17/dffffbbg22/bg18/9g29/9g10/bg32/dfffffddg11/dfdg20/ddffff",
  "dffdffddfffffffdg15/dg616/bbg11/bg46/bfffbfffffbfbg12/bg35/bg52/dff9g29/bffdg11/dfffdg",
  "11/dg29/dg10/dg366/bg23/bg29/bg334/dg23/dg33/dfdg17/dg15/dg11/dfdg579/dg37/dffffffffdd",
  "fdg20/dfffffdffdffdffffffffdffdg12/dg28/dg56/dffdg26/ddg13/dfffdg10/dg33/dg17/bg10/bff",
  "bg23/dg11/bfffdg11/dg37/bg14/bffbfffffffffbffbg32/bg10/bg11/bbffbfffffbfbfffffbfffbfbg",
  "36/bg358/bfffbg19/bg41/bfffbfffffbfffffffbg11/9fffbg10/bffffffffbffbg24/bg14/bg35/bg55",
  "/bffffffffbffbffbg17/bg42/bg79/dg20/dg29/dg11/dg14/dg32/"]

/-- Packed bitset 75 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask75 : Nat := sunMask% [
  "g151/bffdg10/bffffffdffffffffdfbfffffffffdg16/bfffffb9fffffffddffffbfff9fdfff9ffdg16/d",
  "dffffbg15/df9ffffffffbfffdg19/bg21/dg13/bg11/bg21/dg29/dfffffffbg42/dg11/dfdg21/dfffff",
  "ffdfffdfffffffdg15/dg622/bbg52/bfffffbfffffbg12/bg35/bg29/9fdg23/9fffbfffffdg19/bfff9g",
  "11/dffdg11/dffffffff9f9g15/bffdffffffffdfdg306/dg25/bg33/dfbfffdg55/bg326/dg23/dg35/dg",
  "17/dg15/dg11/dfdg579/dg14/dg20/dfdfffffffffdfddg23/dffffddfffffdffffdg15/dg20/dg26/9f9",
  "dffffbg17/bfffbfffffffdg29/9dffffbfffffbffffffdg10/dfffffddg26/dg11/bfbg12/dfbffbdg14/",
  "dffdfbffbg18/dfffffdffdffdg28/dfffffbffffffdfffffffbffbfffffffffbg35/bg10/bg17/bfffffb",
  "g11/bg36/bg10/bg347/bg23/bg48/bg10/bg11/bfffffbbfffffffbg11/bg38/bbg64/bg182/dfffffdg4",
  "5/dg11/dg11/dfdfffffdg21/dffff"]

/-- Packed bitset 76 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask76 : Nat := sunMask% [
  "g151/bffdffffffffbfbffffffdffff9fffdf9fffffbfffdg23/dfffffffddg14/bg19/9dffffbg15/dfdg",
  "12/dg23/dg95/dg28/bg17/bfffdfffffffbfffdfdg21/dfffffffdfffdfffffffdg15/dg13/bg315/bg29",
  "/dg71/9g191/bfffffbg71/bfffffbg47/dfdffffffdffbfffffbg23/bfbfffdg23/dg11/dg11/dg29/9ff",
  "dffffffffdfdg366/dfffffdg35/dg316/dg29/dg23/dg69/dg11/dfdg627/dfdg29/ddffdfffffffdg15/",
  "dffdfffffdg11/dffffffffdg17/bfbfffffbg17/bg11/dg17/bg11/9dg10/bg18/dffff9dffffffff9ffd",
  "g16/dg113/dg471/bg29/bg83/bg29/bg19/bg257/dfffbg11/bg13/dfffffffffbg73/dg26/"]

/-- Packed bitset 77 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask77 : Nat := sunMask% [
  "g151/bffdffffffffbfbffffffdffffbfffdfbfffffffffdg23/dffbfffffdffffbfffbfffffbffbg22/bb",
  "g14/dg14/9g41/dffffbg23/bg48/9g46/bfffdg11/dfdg21/dfffffffdfffdfbfffffdg492/dg23/9g23/",
  "9g23/dff9fffffbg32/bff9g23/bg11/bg50/bfffffbg14/bg38/bg16/dffffffdg119/dg10/dg348/dg17",
  "/dfffffdg17/bg334/dg29/dg23/dg69/dg11/dfdg617/dfffffffffdfdg29/dg11/dg45/dg32/dg22/dg2",
  "9/ddg26/bg17/9ff9g14/dfdg15/bg13/bg23/9g15/dg11/dg37/bg510/bg65/bfffffbg34/bg11/bg24/b",
  "g182/bg49/dffffffbg22/dbg23/bg17/bg53/bg13/"]

/-- Packed bitset 78 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask78 : Nat := sunMask% [
  "g151/bffdffffffffbbbffffffdffbfbfff9bbfffffbfffdg18/bg12/bdg15/bg11/bffffbbbfffffbg15/",
  "dg14/dfffffffffbg11/9fdg15/dfffffbffbffffffff9ffffffffbffffffff9ffbffffdfffdg13/dg17/d",
  "bg32/9ffbffbfffffbbfffddffbfffbfffdfdg16/bffbfddffffffdffff9ffbfdddg15/d9fffffbffffffb",
  "g315/bg15/bfffffffbfdfff9fdfbg27/dfffffffbg13/9g17/9g21/bfffffffffdfffdg17/b9ffbffbffb",
  "ffdfdffbbffbg13/99fdbffffffff9ffffddfdffffffffd9ffffbdfffffbffbg23/bfdfffbg31/bbfffffb",
  "fffffbffffbfffffbg47/bffffffbg17/bg30/dffffffdg17/dffffdg17/dg78/dg10/dg310/dfffffbfdg",
  "27/9fdbffffffffdfffffdfdbffffdfff9g31/dbffbffbfffffbffffffffdg206/bg17/bg35/bg11/bg20/",
  "ddg28/ddg21/dddg10/ddffffdg23/dg17/ddfffffffffdg11/dfdg174/dg10/dg16/dg11/ddffffdfdfff",
  "fdffffdfffffdddfffdg343/dg38/dddg29/ddffdfffffffdffffdg10/ddfdfffdfdffffffffdffdffffff",
  "ffdg24/9fffffbfdffffffffbg13/dfffdg13/dg11/ddg26/b9fdffb9ddffffffffdffdffffffffdddfffd",
  "fdg15/bfbfbfffffffffbfffbfbfbfbfffffdfffffbf9fbg13/dg11/dfffff9f9g21/bf9fbfffbg57/dg11",
  "/dg23/dg35/dg359/bfffbg17/bg11/bg13/bg33/bfffffbfffffbg32/bffbffffffffbbg11/bg40/bffbf",
  "fffffffbg14/bffffffffbffbfffffbg159/dfffbg11/bfdfbffffdbfbfddffbg17/bffdbg17/bg34/dfff",
  "fdg12/dbfffffffffdff"]

/-- Packed bitset 79 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask79 : Nat := sunMask% [
  "g151/bffdffffffffbfbffffffdffffbfffdfbfffffbfffdg32/dg40/bg15/dg38/dg95/dg46/bfffdg11/",
  "dfdg21/dfffffffdfffffffffdfdg29/bg315/bg29/dg53/dg17/bg68/dg23/dg26/dfffffbg35/dg35/bg",
  "71/bg55/dffffffdg17/dg22/dg78/dg10/dg348/dg17/dfffffdg352/dg29/dg23/dg69/dg11/dfdg215/",
  "dffffffdffffdg11/dg387/dfdg29/dfffdfffffffdg33/dg11/dg32/dg22/dg17/dg11/ddg44/dffdg14/",
  "dfdg15/bg13/bfffffbg17/9g15/dg11/dg37/bg629/bg11/bg386/"]

/-- Packed bitset 80 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask80 : Nat := sunMask% [
  "g151/bffdffffffffbfbffffffdffffbfff9fbfffffbfffdg32/dg32/bfbg21/dg38/dg77/dg17/dg46/bf",
  "ffdg11/dfdg21/dfffffffdfffffffffdg347/bg29/9g71/9g71/bg53/bg71/bg71/bg55/dffffffdg17/d",
  "ffffdg17/dg78/dg10/dg366/dfffffdg35/dg316/dg29/dg21/dfdg59/dfffffffffdg11/dfdg659/ddg2",
  "6/dffdfffffdffffffffdffdffffffffdg41/bg13/dfffdg13/dg11/ddg29/dffbfddffffffffdffdg16/d",
  "g113/dg635/bg11/bg249/bg11/bg17/bg106/"]

/-- Packed bitset 81 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask81 : Nat := sunMask% [
  "g163/bbbffffffdffffbfff9bffffffbfffdg18/bg12/bdg15/bg16/bbbg60/dg95/dg33/bfffffbfffffb",
  "bfffdg11/dfdg16/bffffdfffffffdffffbffffdg377/9g71/bg53/bbfffffbg10/bbg47/bffffbg71/bg1",
  "7/bfffffbg47/bg55/dffffffdg17/dffffdg17/dg78/dg10/dg316/bfdg27/bg25/dfffbg348/dg29/dg2",
  "1/dg13/dg47/dfffffffffdg11/dfdg659/ddg44/dffdffffffffdg24/bfffffbg10/bg13/dfffdg13/dg1",
  "1/dg33/bbdfffffffffdg11/dfdg183/dg35/dg522/bg11/bg12/bg40/bg35/bg309/"]

/-- Packed bitset 82 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask82 : Nat := sunMask% [
  "g154/dffffffffbbbffffffdffffbfff9bbfffffbfffdg31/bdg27/bg28/dg24/bg11/bfdg21/bg11/bg17",
  "/bffbffffdg35/dg33/bffbffbfffffbbfffdg11/dfdg16/bffbfdfffffffdffffbg23/bg344/bffffffff",
  "fdfff9fdfbg27/dg39/bg54/bffbffbfffffffdffbbffbg13/bg30/bg14/bg23/bg37/bg17/bg109/dffff",
  "ffdg17/dffffdg17/dg78/dg10/dg366/dbffffdfffbg314/bg11/bg21/dg29/dg21/dfdg69/dg11/dfdg1",
  "74/dg40/dffffffdffffdg12/dg347/dg70/ddffdg41/dffdffffffffdg24/bfffffbg10/bg13/dfffdg13",
  "/dg11/dg45/dg11/dfdg21/bfffbg13/bfffbfbg11/bg125/dg35/dg522/bffbg21/bg76/bffbg306/"]

/-- Packed bitset 83 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask83 : Nat := sunMask% [
  "g154/dffffffffbbbffffffdfffffdff9bbffffbbdffdg14/dfffbbfff9bffffffbdffbfffffbfbfffbg25",
  "/bg15/dffdg22/bg10/dg17/dfffffbbg10/9g12/bffffbg11/dg65/dfffffbbffffbbfffddffffdfdfffd",
  "dg17/9ffffd9ffffffdffff9ffffdddg16/bg52/bg23/bbg23/bg16/bbg22/bbg209/ddfffffdg23/dffff",
  "fdffffdffffffdg10/dg47/ddg12/dfffffffffbfffffbfffffffdfffbfffffbfdg17/dfffbg13/dfffbg5",
  "5/dg20/bbfffffbg64/bg62/dg16/ddfffdg18/ddg10/ddfffffffffdfdfffffffffdg11/dfdg29/dg10/d",
  "g174/dfffffdg22/bdg22/ddg10/9ffffffdg22/bg18/dg21/9g53/9g11/9g53/dg318/dffffdg16/dddff",
  "fdfffffffdffffdg28/ddg28/dg13/dg180/dg29/dg11/dg17/dg35/dg33/bg16/9bg43/dg14/9g11/bbg1",
  "6/dffdg11/dg183/ddfffffffffdddg11/dg17/dfffdfffffffdffffdg28/dg11/dg24/9fffffbfdg14/db",
  "ddffffdfffdffdg10/dg11/ddffffffffbfffffbffdffffffffbbg16/dffdffffffffddddg20/bfbg11/bf",
  "ffffffffdfdfffffffffbfbg15/ddg10/9fffffbfbg15/bg13/bg489/bfffffbg29/bg11/bg91/bg11/bg3",
  "6/dg11/dg35/dg32/bg17/9g14/dff9ffffffffdg26/9ffdg32/dffdg23/dfffffffff9ffffff9dffff9df",
  "ffbbfffffddfffffffffbfdffffdg10/bg11/9ffffffbffffdfdfffffffffbg19/dg13/"]

/-- Packed bitset 84 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask84 : Nat := sunMask% [
  "g154/dg17/dg10/bg41/bdg40/bg191/bg15/dfffffdg31/dg11/dg135/bg23/bg247/dg11/dg59/dg12/d",
  "g35/dg35/dg215/dg16/ddg22/dg11/ddg11/dg23/dg29/dg10/dg203/bg35/bg509/dg21/dfdg45/dg29/",
  "dg13/dg222/dg404/dfdg29/dfffdfffffffdg33/dg11/dg47/dfffffffdg17/dg11/dg27/bg17/dg59/dg",
  "29/dg19/bg15/bg13/bg804/dg62/dffdg23/dg16/9dg29/dffffdg29/bffffffdg29/dg13/"]

/-- Packed bitset 85 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask85 : Nat := sunMask% [
  "g154/dffffffffbfbffffffdfffffdffdfbfffffffffdg14/dg16/bdg40/bg15/dg61/bg23/bg89/bfffff",
  "bfffdfffffdfffffdg23/dfffffffdg11/dg377/dg23/dfffffdg71/dg36/dg11/dg35/dg80/bg134/dg16",
  "/ddg22/dg11/ddg11/dg53/dg10/dg749/dg99/dg13/dg180/dg41/dg17/dg376/dfffffffffdfdg29/dff",
  "fdfffffffdg33/dg11/dg32/dg14/dffdffffdg17/dg11/ddg26/bg17/dffdg32/bfbg11/bfffffffffdg1",
  "3/bg15/dg11/dg37/bg629/bg48/dg11/dg337/"]

/-- Packed bitset 86 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask86 : Nat := sunMask% [
  "g154/dg17/dfffffdffbbbfffffbdffdg31/bdg10/bg29/bg15/dg60/bbg10/bg12/bffffbg83/bffffffb",
  "g15/dg18/bg12/dffffbffffffdg16/bg354/dg29/dfffffdg108/dg135/bg127/dg17/dg22/dg24/dg53/",
  "dg10/dg376/bg400/dfffffffdg63/dg13/dg210/dg11/dg53/dg350/dfdg11/dg17/dfffdg41/dg11/dg3",
  "0/bg24/dfffdg13/dg11/dg45/dg11/dfdg45/dg11/bg29/dg527/bg47/bg103/bg386/"]

/-- Packed bitset 87 in the quad geo8r01neg y certificate. -/
noncomputable def certificateQuadGeo8R01NegYMask87 : Nat := sunMask% [
  "g154/dg17/dg10/bg41/bdg40/bg18/dg58/bg23/bg89/bg15/dfffffdg31/dg11/dg419/dg59/dg300/dg",
  "17/dg23/dg23/dg53/dg214/bg23/ddg10/9g48/dg460/dg99/dg13/dg222/dg104/bg44/dg47/dg206/df",
  "dg29/dfffdfffffffdg33/dg11/dg55/dg17/dg11/dg27/bg17/dg11/dfdg45/dg65/bg503/bg47/bg103/",
  "bg36/dg47/dg50/bg14/dg74/dffdg157/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R01NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R01NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R01NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R01NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R01NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R01NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R01NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R01NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R01NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R01NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R01NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R01NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R01NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R01NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R01NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R01NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R01NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R01NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R01NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R01NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R01NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R01NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R01NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R01NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R01NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R01NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R01NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R01NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R01NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R01NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R01NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R01NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R01NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R01NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R01NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R01NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R01NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R01NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R01NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R01NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R01NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R01NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R01NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R01NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R01NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R01NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R01NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R01NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R01NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R01NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R01NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R01NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R01NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R01NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R01NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R01NegYMask55
private noncomputable def m54 : Nat := certificateQuadGeo8R01NegYMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R01NegYMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R01NegYMask58
private noncomputable def m57 : Nat := certificateQuadGeo8R01NegYMask59
private noncomputable def m58 : Nat := certificateQuadGeo8R01NegYMask60
private noncomputable def m59 : Nat := certificateQuadGeo8R01NegYMask61
private noncomputable def m60 : Nat := certificateQuadGeo8R01NegYMask62
private noncomputable def m61 : Nat := certificateQuadGeo8R01NegYMask63
private noncomputable def m62 : Nat := certificateQuadGeo8R01NegYMask64
private noncomputable def m63 : Nat := certificateQuadGeo8R01NegYMask65
private noncomputable def m64 : Nat := certificateQuadGeo8R01NegYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo8R01NegYMask67
private noncomputable def m65 : Nat := certificateQuadGeo8R01NegYMask68
private noncomputable def m66 : Nat := certificateQuadGeo8R01NegYMask69
private noncomputable def m67 : Nat := certificateQuadGeo8R01NegYMask70
private noncomputable def m68 : Nat := certificateQuadGeo8R01NegYMask71
private noncomputable def m69 : Nat := certificateQuadGeo8R01NegYMask72
private noncomputable def m70 : Nat := certificateQuadGeo8R01NegYMask73
private noncomputable def m71 : Nat := certificateQuadGeo8R01NegYMask74
private noncomputable def m72 : Nat := certificateQuadGeo8R01NegYMask75
private noncomputable def m73 : Nat := certificateQuadGeo8R01NegYMask76
private noncomputable def m74 : Nat := certificateQuadGeo8R01NegYMask77
private noncomputable def m75 : Nat := certificateQuadGeo8R01NegYMask78
private noncomputable def m76 : Nat := certificateQuadGeo8R01NegYMask79
private noncomputable def m77 : Nat := certificateQuadGeo8R01NegYMask80
private noncomputable def m78 : Nat := certificateQuadGeo8R01NegYMask81
private noncomputable def m79 : Nat := certificateQuadGeo8R01NegYMask82
private noncomputable def m80 : Nat := certificateQuadGeo8R01NegYMask83
private noncomputable def m81 : Nat := certificateQuadGeo8R01NegYMask84
private noncomputable def m82 : Nat := certificateQuadGeo8R01NegYMask85
private noncomputable def m83 : Nat := certificateQuadGeo8R01NegYMask86
private noncomputable def m84 : Nat := certificateQuadGeo8R01NegYMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49213, 12, 157734, 48462, 43564, 127251, 157767, 48174, 93959, 69328, 78834, 69689, 78912,
    280291, 68991, 112080, 311010, 78973, 268016, 27021, 226454, 100788, 235265, 64489, 115402,
    68239, 63964, 103104, 100721, 107840, 49261, 447, 27191, 26735, 34699, 34944, 139343, 49297,
    42521, 66379, 387, 94448, 260743, 338041, 272238, 79420, 338060, 312144, 166784, 109396,
    222025, 259369, 43655, 79925, 49448, 112035, 282346, 199383, 79440, 161407, 266444, 124459,
    186579, 112142, 319297, 322457, 70320, 289965, 289992, 248836, 94767, 312123, 280964, 180257,
    79952, 35030, 1541, 46699, 112544, 189539, 44785, 150796, 11167, 38111, 101087, 293031,
    150925, 176005, 12312, 53745, 280360, 30712, 168452, 291515, 101062, 28356, 63711, 227844,
    266494, 104750, 123169, 70826, 158143, 150628, 260853, 1610, 123210, 272167, 79550, 127414,
    49989, 68617, 2891, 95808, 101003, 254493, 288036, 61778, 151013, 140321, 161528, 160812,
    80810, 179380, 13664, 179335, 50029, 97544, 280403, 338068, 169719, 206496, 52837, 166270,
    291541, 338086, 82208, 71406, 338109, 112706, 5350, 322575, 11130, 70932, 266580, 80401,
    200085, 112645, 259702, 176849, 198187, 180485, 250222, 114964, 178831, 52959, 71211, 321346,
    68607, 56272, 2018, 167061, 109699, 229451, 166308, 226786, 2190, 127785, 236545, 127557,
    288184, 101414, 292371, 281654, 81287, 96400, 241231, 239801, 107352, 109727, 115997, 112285,
    104623, 111363, 180360, 14062, 164144, 108997, 72270, 294517, 83063, 229126, 162099, 218229,
    261942, 143864, 127856, 31210, 268649, 82537, 239856, 82560, 228259, 29972, 284862, 279351,
    73395, 338118, 279379, 338130, 338152, 222981, 72464, 166035, 244048, 170356, 73604, 41023,
    117710, 117725, 205952, 54621, 259405, 84754, 147773, 84785, 4355, 236870, 270943, 72543,
    290201, 65550, 41079, 72576, 15448, 288332, 181034, 243175, 82675, 63430, 338175, 29085,
    152651, 131095, 321420, 235680, 132293, 68758, 131155, 83798, 98181, 256110, 3521, 4903,
    153403, 190271, 126309, 212634, 226952, 185882, 149316, 253991, 15986, 124997, 55446, 206127,
    144471, 30445, 132684, 16097, 3538, 132699, 63472, 304363, 338191, 17635, 74063, 152993,
    338196, 248609, 338212, 200765, 128962, 123503, 327081, 127689, 338230, 291021, 193702,
    143822, 273017, 302340, 130692, 268338, 45509, 165859, 226893, 130733, 189788, 293668, 153228,
    176133, 112793, 338246, 268367, 222967, 111922, 116945, 73564, 55850, 130847, 152522, 118087,
    143406, 338261, 151781, 65584, 335626, 17040, 41151, 73870, 243959, 158793, 186025, 113387,
    31544, 140914, 85018, 144192, 152716, 162327, 338280, 268453, 151997, 259076, 240496, 218131,
    187140, 240774, 98250, 46652, 142435, 103812, 290049, 55457, 273262, 48675, 167619, 45585,
    117290, 117326, 17726, 17733, 85551, 206179, 68819, 112874, 113559, 338291, 306024, 338310,
    338331, 338342, 291061, 286300, 153777, 288900, 338366, 338378, 274939, 338397, 164842,
    263661, 191632, 291776, 163292, 41648, 74966, 338406, 338427, 338437, 75123, 88164, 172431,
    338451, 338467, 338483, 129542, 251657, 338503, 293342, 338512, 338542, 338552, 322256,
    255202, 110705, 338565, 47420, 263837, 338578, 338598, 338612, 197325, 338638, 283415, 338647,
    338663, 338682, 256873, 258830, 338703, 338706, 338723, 58406, 291825, 88746, 58477, 267469,
    21660, 338741, 21763, 154514, 338756, 338783, 338795, 51441, 338805, 172888, 88966, 58740,
    338831, 124175, 338842, 338853, 338868, 203135, 338894, 126727, 219295, 281787, 59024, 310993,
    275690, 165217, 338897, 120030, 120111, 338917, 120112]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [338937, 219354, 159924, 338951, 338975, 41826, 338980, 8082, 203332, 129572, 275847, 107633,
    338993, 339023, 339030, 339055, 339058, 8348, 237896, 339080, 339101, 339108, 339125, 339138,
    215216, 311376, 339155, 339171, 129040, 184043, 339196, 339207, 264378, 155461, 247772,
    278539, 286430, 339230, 238316, 293351, 23276, 245992, 287627, 155620, 320362, 285856, 289360,
    291933, 281839, 318553, 322409, 8914, 339247, 48376, 155704, 293368, 289474, 189026, 156024,
    169042, 99693, 339261, 289559, 257485, 339269, 319837, 187355, 215810, 291980, 90861, 9281,
    335059, 23765, 339285, 276444, 90871, 292270, 195143, 281894, 339297, 339321, 339340, 68106,
    339346, 289614, 339371, 246216, 215938, 312562, 339384, 339406, 339419, 257589, 339425,
    216031, 339451, 293624, 91223, 339468, 60412, 280208, 156320, 193221, 156448, 60480, 339481,
    339497, 339504, 339534, 339549, 339558, 339573, 195189, 276782, 339594, 276806, 314374,
    339605, 174629, 339629, 121706, 69589]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [267825, 69612, 52540, 48811, 195213, 63069, 166773, 269859, 157750, 34393, 127370, 61586,
    10190, 94067, 27122, 10321, 125534, 69944, 241177, 35177, 27284, 94263, 27315, 94110, 142051,
    129150, 69918, 66348, 10361, 69890, 291475, 348, 291314, 272354, 49294, 175782, 229053,
    269885, 107798, 928, 38944, 281599, 52777, 11856, 125581, 290994, 277863, 11923, 94252,
    109474, 186891, 199707, 54003, 268011, 69793, 94387, 261054, 163887, 10462, 53937, 1831,
    49595, 14897, 339641, 44841, 95800, 272081, 53980, 290976, 1379, 35214, 321878, 279573, 70815,
    290023, 123197, 199749, 158110, 101100, 96140, 2288, 68527, 49662, 64944, 12081, 268138,
    82849, 50428, 13740, 291637, 13849, 206457, 339654, 178101, 35553, 200238, 2222, 2920, 158572,
    169935, 164134, 261240, 153180, 143250, 96836, 270189, 208529, 70754, 100901, 80085, 28528,
    1096, 147217, 63691, 268106, 169216, 11513, 42875, 266551, 1684, 12060, 151055, 54029, 124610,
    158153, 150934, 180470, 292187, 111893, 250626, 12873, 292386, 293608, 13889, 199853, 96433,
    187694, 222849, 175873, 2897, 108932, 293508, 62256, 208906, 261360, 14928, 127810, 97673,
    116853, 223348, 152269, 160963, 212248, 256066, 339676, 83261, 151701, 312739, 130751, 262012,
    249768, 143350, 279638, 96912, 55819, 170838, 212017, 105500, 140767, 292332, 339693, 262126,
    65186, 273142, 339705, 237139, 288210, 304817, 164298, 16988, 17302, 290234, 290253, 152894,
    281703, 166459, 132505, 153549, 206142, 137581, 339712, 219173, 167734, 288914, 339732,
    191811, 219245, 22260, 318474, 155260, 339759, 283885, 339771, 339783, 215487, 289342, 280864,
    90530, 155785, 203542, 291936, 339793, 216040]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -4, 3) (1, 0, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [29, 26640, 293634, 160684, 108336, 268048, 208656, 208151, 37665, 139828, 150303, 45996, 37549,
    277842, 242116, 52889, 64389, 293534, 37744, 125548, 34863, 28221, 108807, 39392, 28107,
    210944, 48910, 1634, 198158, 150902, 250199, 293490, 222638, 2115, 293246, 48296, 291563,
    54442, 71920, 107166, 260278, 49192, 132409, 178210, 293704, 242268, 192768, 195032]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -8, 7) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [26659, 26640, 108336, 78770, 34381, 63135, 37549, 268048, 101048, 208656, 150303, 208151,
    195235, 53435, 139828, 222449, 94089, 205383, 37744, 277842, 70700, 52889, 222638, 291563,
    242116, 272393, 268208, 260870, 28221, 28107, 198158, 150902, 95430, 54277, 54442, 4075,
    71920, 149200, 178210, 288128, 149342, 292221, 224764, 58836, 160004, 192768, 195032]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -8, 5) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [29, 26640, 63135, 34381, 239537, 208656, 125491, 37549, 37665, 26879, 205383, 139828, 11476,
    242116, 52889, 45494, 288128, 268208, 53832, 196101, 48910, 198158, 267670, 64389, 54277,
    222638, 48296, 54434, 163139, 107166, 260278, 293704, 312029, 58836, 160004, 339810, 339837]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -8, 5) (1, 0, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [29, 160684, 293634, 34381, 108336, 26924, 157886, 125491, 208656, 37665, 208151, 26879, 193318,
    205383, 45494, 293534, 111822, 11476, 125548, 53832, 39392, 48910, 1634, 150910, 266602,
    64389, 293490, 222638, 311506, 48296, 83456, 107166, 339850, 301948, 260278, 197493, 178210,
    293704, 227317, 339860, 339810]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -8, 7) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [267825, 52540, 48131, 195213, 78770, 166773, 37533, 63135, 34381, 37549, 127370, 10194, 78938,
    150248, 10190, 10067, 195235, 61586, 282298, 277815, 241177, 142051, 27122, 139828, 94263,
    268011, 281578, 93998, 291475, 27211, 53435, 38944, 199707, 94089, 160767, 66350, 242116,
    44005, 220341, 291314, 272354, 94387, 78904, 104347, 37737, 277863, 260979, 11568, 205383,
    69797, 79157, 222449, 11023, 123064, 291500, 281599, 52777, 334897, 303759, 39206, 272393,
    49580, 95383, 46044, 64466, 37744, 12142, 95372, 63691, 163887, 268208, 52889, 193872, 1831,
    68541, 127406, 49662, 221998, 111418, 44841, 4075, 34863, 1096, 11513, 42875, 339884, 123562,
    128758, 54277, 13740, 291637, 201619, 292386, 54363, 12962, 270899, 35350, 2897, 127810,
    97673, 171149, 153180, 116489, 250454, 281623, 70754, 64668, 53980, 80538, 299061, 28528,
    129973, 147217, 68503, 136608, 169216, 80419, 205682, 74278, 158416, 64944, 211657, 327153,
    280440, 158509, 71701, 339654, 199849, 29652, 50052, 54434, 261360, 14928, 169935, 164134,
    195393, 262325, 116853, 212248, 193722, 262012, 249772, 96838, 279638, 226681, 55819, 212017,
    223009, 181440, 152479, 273452, 107166, 50185, 237139, 105595, 339890, 31410, 255797, 194260,
    108446, 322219, 273482, 17130, 221412, 4856, 144219, 255963, 15720, 152804, 164680, 175982,
    17302, 131258, 288128, 17389, 143614, 281703, 132505, 117255, 149342, 327347, 274954, 288914,
    275065, 191811, 289083, 275282, 339914, 58455, 183424, 339923, 289119, 192231, 289231, 289272,
    22260, 155195, 318468, 155260, 339759, 76272, 339946, 99376, 22949, 339783, 160004, 339959,
    281794, 339976, 339992, 192768, 278588, 291936, 321553, 216040, 91177, 121377]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -4, 1) (1, 0, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26659, 26640, 63069, 150303, 269859, 42561, 208656, 64520, 34868, 287974, 269885, 94546,
    169475, 42786, 268048, 94067, 272290, 125581, 189118, 70700, 70971, 1144, 111893, 260870,
    1410, 321878, 95186, 279573, 95430, 3922, 222638, 253626, 35553, 277937, 131713, 72346,
    151701, 222906, 170838, 151808, 226718, 224764, 340014, 291842, 183561, 241688, 207566]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -8, 3) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [69612, 26659, 26640, 106976, 38796, 269859, 161234, 49269, 42786, 94550, 150303, 107836,
    268048, 42561, 69975, 94067, 272290, 125581, 169475, 70700, 1144, 189140, 282271, 220096,
    125133, 189118, 268234, 97305, 28116, 95430, 96257, 277937, 273002, 248258, 255915, 116978,
    4438, 14525, 55154, 212660, 274817, 224764, 207566]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -8, 1) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [29, 69612, 106976, 38796, 66770, 107094, 897, 94550, 107836, 94872, 94067, 169475, 42561,
    272290, 28080, 1144, 282271, 220096, 125133, 189118, 268234, 1754, 95430, 189140, 35553,
    83463, 170838, 280505, 151808, 85190, 83974, 226718, 288971, 246151, 207566]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [29, 69612, 26640, 63069, 269859, 11476, 37665, 107836, 196101, 129150, 69890, 220096, 94067,
    28080, 279573, 42561, 12060, 61775, 13889, 178101, 35553, 95800, 170838, 311160, 151808,
    85190, 136890, 226718, 288971, 275476, 241688, 207566]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [69612, 29, 48815, 166773, 37533, 66770, 34381, 37549, 63135, 157750, 239537, 241177, 10067,
    142051, 34528, 199366, 205383, 94263, 94067, 220096, 37665, 340018, 125599, 53435, 100866,
    10749, 107836, 63146, 52777, 11476, 272415, 897, 157903, 107798, 277863, 199707, 10689, 79557,
    94872, 303759, 279573, 196101, 125695, 79694, 53937, 28080, 193872, 268208, 97305, 321878,
    70815, 70971, 12165, 38127, 49580, 242852, 53832, 61775, 49662, 49595, 211657, 128758, 54277,
    13740, 71674, 115022, 311129, 108932, 164073, 117969, 53980, 150813, 45286, 35214, 147217,
    123230, 158430, 1754, 340042, 206311, 111893, 250647, 291637, 290119, 292386, 13889, 35553,
    48964, 169668, 340059, 209148, 14897, 101392, 321363, 55788, 55819, 194197, 67204, 43257,
    17302, 139164, 68780, 340077, 62078, 61739, 112335, 11513, 104833, 12873, 280440, 158509,
    187084, 253626, 299423, 50052, 242408, 83356, 40219, 226681, 3105, 300485, 311160, 250454,
    107480, 130859, 252874, 41068, 105034, 340083, 304817, 339890, 55871, 170945, 151808, 131228,
    143614, 281703, 140952, 242923, 211030, 117200, 226718, 55515, 200706, 51238, 150120, 62056,
    340108, 123511, 278257, 178417, 288971, 75164, 119234, 275065, 312029, 231140, 177662, 340115,
    340133, 58269, 58290, 340144, 257100, 165119, 340173, 192241, 264086, 275643, 108121, 283680,
    222143, 340191, 340195, 340212, 340235, 76000, 211302, 89620, 340251, 339771, 340259, 166924,
    314118, 120867, 59658, 340281, 23483, 339810, 281484, 278599, 215912, 62734, 340293, 340313,
    197182, 174418, 229212, 314289, 340320, 259532, 340346, 9748, 204298, 329094, 340354, 174665,
    340378, 340398, 9857, 340408]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [267825, 195213, 63069, 10190, 269859, 127370, 94387, 94110, 291475, 291314, 69793, 38944,
    220341, 195235, 69890, 104139, 69936, 26879, 242116, 272354, 348, 129150, 34661, 61586, 66350,
    220377, 64466, 125510, 53851, 68541, 71701, 44841, 2897, 268011, 37744, 142174, 261054,
    163879, 1831, 64944, 103297, 339884, 180470, 250626, 46322, 28841, 180606, 13849, 199853,
    200238, 95800, 158572, 169935, 164134, 128693, 50185, 16972, 194260, 126326, 136890, 153549,
    293704, 340431, 269139, 58206, 340442, 340458, 22260, 339783, 238520, 339793, 340478, 91177]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -8, 3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [267825, 52540, 43580, 127370, 291475, 27050, 106976, 78770, 268011, 220341, 94387, 195235,
    160767, 37744, 46044, 205531, 242116, 95372, 334897, 94550, 69797, 123064, 80538, 68541,
    61586, 272393, 189118, 127406, 64944, 185748, 44841, 64466, 70754, 53851, 1096, 169216,
    205682, 169935, 164134, 116489, 152479, 73700, 50185, 280505, 85190, 126326, 282271, 7185,
    191811, 340487, 326782, 22260, 339783, 340509, 339976, 23341, 246151, 339793]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -8, 1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [63938, 52540, 43580, 252744, 26694, 10161, 78770, 152, 195235, 340515, 160767, 175742, 64606,
    34661, 123064, 220377, 205531, 308886, 129697, 61586, 222493, 235448, 282177, 29310, 94162,
    142174, 205682, 185748, 317789, 64758, 53851, 115869, 68503, 140016, 1454, 299023, 158917,
    64389, 71231, 28841, 48274, 211985, 273416, 166351, 55116, 50185, 280505, 131205, 319351,
    143597, 85191, 147833, 312230, 40440, 273587, 270847, 147587, 194359, 340541, 162509, 293704,
    7185, 183661, 183715, 249987, 183944, 339783, 340509, 339976, 340550, 246151, 238520, 340561,
    184665, 340478]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -8, 1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43580, 195213, 63069, 252744, 26694, 38944, 10161, 129150, 49217, 291475, 69890, 291314, 26879,
    64606, 104139, 104400, 222508, 39329, 177, 259223, 272354, 303902, 34661, 94110, 249494,
    282177, 125491, 125512, 340515, 175742, 61724, 46322, 64466, 205531, 80538, 1454, 123197,
    299023, 185748, 169568, 312827, 180470, 267966, 28841, 82065, 211985, 317789, 72707, 55551,
    70754, 1379, 129973, 115869, 158917, 266551, 64389, 12816, 180606, 200238, 95800, 46361,
    322313, 158572, 128824, 169935, 50184, 85191, 312230, 153549, 5054, 159536, 84185, 36839,
    282608, 67336, 340541, 74584, 293704, 318275, 75293, 260077, 340585, 22260, 339783, 336579,
    238520, 184665, 340478, 225454, 340604, 340616, 307707]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -8, 3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [69612, 29, 48811, 166773, 195213, 63069, 160684, 34381, 269859, 157750, 10161, 129150, 26924,
    64157, 34528, 205383, 340515, 125491, 26879, 94110, 38944, 37665, 69960, 348, 69890, 100866,
    291475, 10689, 259223, 107798, 125512, 70145, 291314, 220120, 11599, 11476, 249494, 80046,
    166005, 150276, 290994, 272415, 104400, 272354, 303902, 52777, 104139, 220761, 222508, 312827,
    64466, 303759, 282335, 79694, 290976, 279573, 196101, 150910, 61724, 672, 100901, 53832, 1379,
    70815, 261054, 96140, 46322, 70971, 1454, 123197, 64389, 340639, 285687, 45494, 112458, 10462,
    70754, 268208, 80538, 129973, 35214, 321878, 150818, 158110, 163887, 169216, 80419, 267670,
    340042, 108899, 82849, 293650, 28841, 331662, 13889, 49771, 187694, 14897, 200238, 95800,
    340654, 329637, 48296, 101392, 161918, 270189, 117789, 339705, 105570, 260278, 187195, 209641,
    17302, 55551, 53981, 63691, 112335, 158917, 266551, 12060, 49662, 180470, 111893, 12816,
    104848, 12873, 101319, 327252, 180606, 28923, 35553, 317633, 340059, 315718, 108928, 293508,
    313058, 169935, 268546, 304447, 115081, 249768, 96912, 131924, 340658, 293271, 170838, 221208,
    194197, 229506, 107166, 159357, 50184, 339850, 140460, 288210, 301948, 164290, 132056, 151808,
    15554, 126326, 312230, 83940, 281703, 117880, 226718, 56185, 291712, 212095, 140530, 153549,
    137581, 139547, 228318, 144506, 51231, 113550, 36839, 17698, 85556, 208815, 74080, 5641,
    150120, 67336, 62078, 273288, 340679, 254770, 288971, 293704, 251642, 275065, 191811, 318275,
    227313, 340431, 75293, 191908, 340698, 340585, 192008, 340458, 340710, 231609, 257100, 22260,
    106395, 167909, 283680, 340235, 8332, 339771, 340259, 339783, 128311, 247486, 173838, 340735,
    192640, 59658, 192846, 339810, 155785, 238475, 8989, 207536, 281484, 215912, 91177, 197182,
    225454, 91269, 340745, 340604, 265046, 340755, 63935, 340768, 340346, 9748, 340790, 307789]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [52540, 48831, 101048, 10067, 157783, 142051, 34393, 94387, 35177, 127370, 208656, 26694,
    128562, 69936, 157886, 49294, 66348, 45951, 94252, 208151, 10321, 277863, 235423, 928, 315586,
    48124, 193318, 109474, 281599, 125581, 115455, 68257, 39066, 111822, 10190, 94263, 2920,
    288128, 293534, 5054, 268011, 125548, 272081, 53937, 29293, 198159, 2288, 68527, 1684, 285475,
    176844, 50428, 81904, 199853, 44841, 62256, 96838, 212017, 105490, 65186, 237139, 113253,
    16988, 152894, 166459, 54713, 201486, 340814, 62056, 215487, 184299, 291936, 339793, 216040]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -8, 7) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [267825, 239537, 37549, 94387, 142051, 10321, 63135, 10067, 150248, 66348, 53435, 34393, 107836,
    897, 127370, 10190, 125599, 241177, 928, 34661, 94263, 109474, 125581, 277863, 61586, 281599,
    37744, 198158, 44841, 311129, 2920, 268011, 69793, 69936, 53937, 150813, 147217, 101100,
    193872, 299023, 49595, 125695, 54277, 13740, 104833, 12888, 199853, 2897, 242408, 164134,
    113098, 96838, 212017, 105490, 65186, 273452, 340083, 237139, 105595, 304817, 312029, 269139,
    58206, 340442, 215487, 314118, 339837, 291936, 339793, 216040]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -8, 5) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [49217, 252744, 66770, 157783, 63135, 293782, 10321, 241177, 26694, 10067, 220096, 48124,
    111822, 177, 10190, 897, 125599, 39329, 49138, 53435, 142051, 282177, 34661, 94263, 320147,
    285475, 12235, 52855, 112298, 188388, 39066, 54277, 311129, 272081, 139028, 53937, 28080,
    29293, 198159, 185748, 49595, 79557, 206331, 71674, 190123, 179507, 317789, 339891, 15893,
    293534, 239921, 5054, 159536, 74584, 278257, 323682, 312029, 340816, 165119, 340173, 340832,
    215487, 241107, 336579, 62734, 340293, 340616, 307707]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -8, 5) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [49217, 66770, 157783, 301746, 94252, 48831, 293784, 49294, 79024, 10321, 34393, 48124, 177,
    10067, 111822, 66348, 26694, 53435, 128562, 897, 35177, 311573, 193318, 69936, 125581, 34661,
    161317, 109474, 315586, 39329, 115455, 282177, 285475, 39066, 288128, 293534, 5054, 38879,
    94949, 272081, 34852, 29293, 198159, 158153, 169568, 81904, 71674, 14033, 125891, 96838,
    72452, 179515, 105490, 65186, 339891, 132037, 41123, 261650, 317617, 239921, 201438, 16208,
    201486, 62056, 191725, 58198, 165119, 225086, 241107, 62734, 340293, 340856, 340616]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -8, 7) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69612, 267825, 34315, 52540, 37533, 78770, 34381, 69691, 10067, 78973, 128494, 64489, 260673,
    136221, 104079, 193355, 123064, 107832, 94326, 26924, 280291, 94416, 69328, 220096, 63964,
    125133, 160767, 126938, 38830, 34798, 260743, 68991, 34593, 195235, 330325, 27391, 311418,
    311048, 103168, 39104, 280313, 52747, 281565, 53486, 189118, 150052, 272287, 115606, 280779,
    247083, 70358, 175782, 37720, 11362, 39434, 279845, 199666, 340869, 897, 157972, 94550,
    205670, 235437, 259241, 46068, 28302, 129817, 211530, 187492, 48483, 35831, 103502, 268208,
    97305, 242860, 169216, 38127, 1831, 79952, 70754, 53980, 53851, 95239, 95372, 158416, 38090,
    142174, 291515, 196103, 28116, 158129, 28688, 12165, 205850, 167010, 127406, 280360, 1754,
    142826, 80504, 129973, 279589, 35239, 163895, 129905, 158003, 205682, 80107, 254493, 196116,
    158117, 193872, 158275, 39645, 150936, 52863, 27949, 70529, 52878, 161528, 169246, 108807,
    338076, 299433, 239777, 201024, 160899, 2897, 62277, 338230, 40066, 188432, 340892, 180828,
    221397, 14149, 292315, 14180, 143133, 221199, 211916, 140282, 125824, 304083, 54596, 277875,
    97675, 14321, 168581, 287898, 111919, 340899, 340916, 189788, 240579, 211959, 126171, 212731,
    16738, 311160, 74507, 127496, 272679, 337168, 223123, 130112, 147275, 288078, 2529, 320602,
    211657, 108903, 229418, 96257, 111893, 180485, 152139, 250647, 286947, 179335, 189140, 291637,
    220770, 280440, 158493, 72909, 222825, 340935, 81999, 56272, 339654, 325205, 3974, 159102,
    198559, 294267, 340059, 206484, 115008, 82150, 2190, 2891, 72963, 340946, 101392, 169743,
    109727, 261217, 104921, 170190, 158184, 17807, 54936, 12548, 291352, 160938, 226851, 161937,
    280375, 317655, 273002, 108997, 262325, 83061, 280465, 17849, 124679, 280803, 14363, 340965,
    223348, 162119, 320693, 340990, 165859, 102035, 270023, 72352, 45329, 29972, 152352, 170818,
    131823, 40219, 116489, 115081, 241339, 73452, 105465, 42912, 341001, 44264, 97912, 55819,
    212017, 341019, 48565, 149218, 82668, 15255, 73700, 65156, 16858, 190145, 31302, 140446,
    317698, 50185, 304817, 16998, 84895, 170917, 280505, 171184, 280431, 230059, 218445, 341024,
    109920, 233948, 236952, 282271, 123867, 46652, 14657, 147869, 341054, 30445, 46132, 82813,
    304118, 272541, 254887, 180799, 130338, 109671, 54202, 197556, 65287, 2492, 38179, 200071,
    248909, 112347, 12412, 142894, 71520, 35320, 1983, 72855, 2591, 52945, 71209, 198352, 81870,
    81253, 277935, 111418, 163841, 168887, 223570, 280462, 280403, 341061, 193605, 209513, 107926,
    242171, 164134, 151493, 38346, 341087, 14226, 161957, 209219, 317830, 341094, 218286, 143849,
    130692, 140703, 131738, 190045, 341106, 220546, 163461, 152380, 147730, 279379, 249772,
    143352, 131890, 262354, 4220, 16817, 73719, 212535, 290082, 270195, 65177, 41048, 144036,
    185995, 4397, 273134, 4402, 43228, 30051, 290201, 125916, 161610, 142381, 268198, 338263,
    65584, 158773, 67269, 3270, 241378, 4569, 171182, 242189, 194260, 309227, 85211, 85243, 36769,
    312766, 132531, 223443, 132642, 211030, 206127, 339884, 2678, 243765, 129332, 110049, 136759,
    322004, 116029, 40814, 143864, 292493, 341129, 338246, 5424, 48654, 65513, 339890, 31410,
    341145, 73935, 36740, 15844, 14633, 117880, 17491, 322253, 261860, 305056, 137713, 177872,
    181804, 98448, 218565, 341161, 118198, 288375, 305114, 341174, 198780, 341188, 341202, 319582,
    284972, 137805, 341224, 171451, 341246, 188617, 341253, 137847, 144820, 102420, 149531,
    118326, 198816, 233995, 341279]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [341291, 196791, 341301, 226980, 341326, 341343, 253820, 341355, 341365, 171656, 341391, 341403,
    108494, 341418, 18797, 305252, 293312, 18863, 341431, 315166, 341445, 293084, 341456, 221627,
    341480, 311731, 341493, 271019, 218777, 341510, 341521, 145310, 320820, 113959, 86693, 201930,
    288612, 341551, 341552, 341568, 62556, 237551, 20588, 167697, 179968, 162406, 341599, 341600,
    341622, 74740, 182908, 327825, 159654, 286300, 159686, 20768, 224504, 309755, 341635, 20946,
    341649, 312470, 341665, 162509, 341693, 341707, 323587, 7021, 75073, 75089, 341714, 338427,
    341737, 341746, 251625, 341770, 341784, 275065, 321706, 219237, 245308, 312495, 166113,
    194789, 172888, 289155, 245588, 341807, 224842, 224854, 154664, 340487, 257007, 110768,
    275436, 338853, 341813, 341839, 341848, 341868, 178879, 275491, 110808, 271880, 33130, 341881,
    22235, 275576, 275621, 341900, 22260, 275643, 341915, 178548, 341928, 155195, 187305, 249917,
    215189, 297030, 76186, 341946, 275961, 341965, 299699, 219436, 225188, 275971, 341969, 215240,
    306909, 167923, 306921, 173536, 155300, 89960, 339205, 311397, 108177, 168029, 318525, 341992,
    342000, 342029, 342044, 59457, 23064, 184124, 184166, 342050, 342068, 342091, 165295, 342098,
    90498, 281794, 342121, 184238, 289316, 342129, 342155, 245980, 59619, 246030, 276139, 342163,
    342176, 23341, 231938, 281839, 342202, 276210, 342221, 276236, 342232, 342251, 155704, 192846,
    219469, 342258, 285881, 246151, 342272, 155927, 342300, 307239, 234428, 33500, 342317, 342320,
    342344, 342358, 178663, 342375, 342395, 276552, 324406, 232309, 342412, 281929, 197182,
    342429, 339468, 342437, 342453, 174418, 232338, 342477, 342487, 210460, 225504, 174460,
    342497, 193221, 234639, 45071, 342513, 342533, 91831, 317426, 342548, 342564, 276909, 342580,
    242888, 342594, 100161, 320393, 174869, 342617, 329898, 342631, 265340, 342651, 342667,
    342686, 240646, 277053, 342689, 342714, 121997, 342724, 24999, 249365, 280038, 342746, 47909,
    51999, 342756, 279712, 330251, 308068, 216724, 92412, 342770, 342793, 342814, 257994, 342817,
    342839, 342849, 342873, 260533, 342894, 280692, 37339, 138319, 258047, 342911, 68166, 342925,
    185313, 342939, 188206, 25599, 284423, 342953, 298265, 278941, 122424, 324799, 252598, 135540,
    342962, 175351, 226096, 342990, 343003, 321694, 343016, 122519, 343027, 242749, 334845,
    343042, 343061, 208458, 100385, 126907, 135854, 210614, 252684, 343077, 343098, 343112,
    234922, 343132, 227717, 253760, 343145, 122781]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 49213, 9969, 26659, 157732, 157767, 93959, 48462, 166773, 37549, 78904, 161234, 38796,
    48174, 150265, 241177, 78912, 127368, 112080, 49297, 10194, 94387, 106976, 193, 63135, 252739,
    78938, 27048, 61586, 139828, 79157, 107094, 303759, 221998, 49269, 63146, 42521, 272238,
    140014, 139343, 330907, 34900, 142051, 42786, 291475, 277863, 27021, 53435, 222449, 49359,
    37744, 79925, 268016, 100796, 235265, 125581, 49448, 11023, 46044, 222025, 242116, 169475,
    272393, 69797, 268234, 163887, 68541, 82208, 35038, 1541, 49580, 79722, 28349, 1144, 52889,
    136608, 53745, 266551, 227844, 150925, 260853, 176005, 177256, 96477, 85190, 53937, 115786,
    42728, 11130, 266580, 158223, 30712, 46119, 168452, 147217, 11052, 63703, 168479, 1185, 80419,
    272422, 150758, 104623, 79550, 49654, 115714, 147424, 158155, 28424, 281654, 166028, 221484,
    101319, 28909, 197600, 50052, 206496, 270899, 113056, 35350, 44841, 14928, 127810, 229126,
    193702, 300107, 153180, 170284, 16565, 262002, 143289, 137225, 316154, 153228, 226681, 83463,
    255915, 250454, 4355, 273142, 239900, 291605, 55154, 268388, 243175, 113332, 282136, 17284,
    17322, 212660, 131258, 185882, 281703, 30360, 47080, 55446, 273262, 206829, 280863, 102571,
    248359, 263667, 291776, 343157, 231538, 281759, 208374, 343169, 281787, 343190, 89224, 59024,
    90341, 276100, 339976, 90562, 343204, 281909, 257591, 276575, 276610, 280208]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [43580, 107769, 49261, 150248, 44005, 94089, 127251, 78834, 10190, 226454, 115402, 161249,
    66350, 94110, 10216, 27122, 69975, 11236, 46699, 268011, 64466, 125510, 281599, 161407, 70700,
    1096, 260979, 103633, 13999, 12142, 158376, 1297, 95383, 80401, 95430, 123562, 201619, 29652,
    195393, 248258, 212299, 139440, 116943, 198695, 279648, 181440, 152479, 117710, 116978, 4438,
    54673, 126309, 179938, 273588, 252928, 212095, 117255, 105807, 274954, 282156, 275648, 343227,
    343237, 284050, 207566]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 111282, 189511, 226454, 49289, 157903, 10216, 69983, 163758, 235446, 125510, 282177, 1096,
    1297, 169711, 13999, 103648, 112365, 3031, 139440, 116943, 198695, 107490, 4438, 343256,
    76554, 264581]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 111282, 935, 70135, 189511, 49289, 157903, 163758, 69983, 205383, 161407, 158194, 282177,
    28080, 1297, 46699, 205947, 48964, 13999, 112365, 107352, 3031, 139440, 343275, 343291,
    264581]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [47, 111282, 49261, 226454, 115402, 49289, 157903, 205383, 64466, 163758, 161407, 266444, 28080,
    1096, 1297, 46699, 48964, 5350, 292371, 139440, 152479, 117710, 339783]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 49213, 47, 9969, 26659, 34367, 157767, 43580, 93959, 69653, 161234, 78904, 26640, 78799,
    241177, 10216, 37648, 150265, 27021, 107769, 48507, 268016, 10194, 63146, 127368, 193, 272238,
    49289, 222449, 392, 39268, 222025, 49359, 189511, 94387, 10190, 78938, 112080, 243473, 27048,
    106976, 49269, 69930, 80474, 42521, 53435, 279265, 63135, 242116, 48466, 100796, 69983,
    157903, 235446, 150924, 125512, 272393, 268228, 168452, 80388, 201683, 12312, 115786, 42728,
    35930, 43916, 158223, 282177, 28666, 28349, 52889, 206227, 163887, 168479, 80419, 71086,
    95541, 260853, 79802, 147424, 28424, 1243, 71142, 165846, 303931, 151411, 101319, 158509,
    163104, 28909, 205947, 101794, 169711, 13045, 35350, 112365, 261208, 163144, 3031, 127810,
    272902, 273374, 143228, 153180, 278091, 178285, 212299, 137225, 316148, 84611, 198695, 250454,
    175936, 84785, 272938, 288310, 273142, 4438, 126242, 83622, 110203, 274794, 280863, 282171,
    36975, 230951, 263667, 343299, 245869, 76554, 343314, 276100, 90562, 155620, 280598]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [166773, 111282, 48462, 37549, 226454, 69777, 163838, 53745, 54363, 96417, 82208, 14928, 139440,
    255915, 4660, 280916, 90341]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [93902, 221998, 272354, 38854, 114841, 44700, 211452, 70135, 69777, 80082, 187084, 177256,
    104867, 268262, 101359, 14928, 343334, 29922, 4118, 139440, 255915, 343355, 280865]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [93902, 111282, 93982, 69777, 70135, 80082, 29310, 343362, 48964, 343385, 82208, 4118, 110157,
    309989, 280865]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [166773, 157732, 111282, 48462, 37549, 69791, 205383, 70135, 163838, 53745, 29310, 935, 163388,
    48964, 343385, 82208, 90292, 280865]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [29, 26599, 100618, 9969, 53382, 157732, 66770, 127251, 78799, 43580, 42529, 69821, 37549,
    107094, 142037, 10194, 100796, 107885, 49289, 27050, 392, 61577, 139828, 193331, 125512,
    308886, 39037, 45296, 310692, 112080, 104172, 27244, 45743, 935, 94872, 108817, 106976,
    330907, 48854, 10190, 243473, 27447, 34900, 38847, 129697, 70135, 303811, 334906, 124, 107798,
    11023, 28044, 189511, 157903, 10687, 277863, 268228, 235446, 80390, 115786, 79722, 28214,
    1812, 199787, 79802, 271390, 1737, 95757, 95004, 158194, 11674, 37881, 269901, 115869, 28371,
    95627, 12007, 49642, 80373, 158271, 1193, 112335, 11259, 266551, 115714, 49989, 163388,
    316117, 39993, 48964, 29684, 113056, 13044, 2168, 101371, 44841, 223591, 343399, 167297,
    50724, 84650, 143360, 17018, 17314, 334598, 241017, 178211, 179938, 123810, 252959, 103288,
    108363, 158371, 290978, 28080, 42643, 129931, 168452, 28349, 261052, 71093, 150881, 196142,
    142800, 53747, 71003, 44752, 11513, 79976, 64929, 44808, 29310, 176005, 161362, 268138,
    187049, 1243, 29325, 242846, 220411, 180403, 148753, 170700, 288150, 272578, 209053, 55585,
    3857, 314967, 272607, 142876, 54822, 286196, 104824, 163981, 166030, 96309, 304221, 201606,
    104867, 113041, 163105, 28890, 178110, 35553, 169668, 169711, 220168, 35350, 167081, 343385,
    50528, 200261, 96481, 201683, 54474, 247745, 248005, 163170, 254527, 80893, 258508, 140291,
    209612, 107437, 56312, 84598, 73426, 301906, 311599, 181376, 55793, 195432, 226683, 299560,
    84701, 83463, 65139, 50844, 343416, 40279, 241356, 40312, 317791, 16804, 4335, 268380, 16866,
    66814, 343439, 14449, 286261, 113237, 179539, 130937, 125938, 66846, 267081, 41151, 111604,
    55323, 330377, 181535, 304922, 171022, 17284, 343451, 343470, 102288, 293695, 83974, 322382,
    208558, 85362, 109965, 105807, 305189, 244454, 343480, 244487, 343490, 288501, 343519, 133220,
    237399, 118537, 338817, 188844, 343520, 186139, 282155, 343547, 210221, 154858, 290509,
    125379, 179200, 343564, 8535, 343576, 309989, 90292, 241642, 257385, 343597, 280865, 90562,
    280606, 343269, 47639, 343607, 343629, 318712, 24019, 343645, 264854, 343661, 343678, 92663,
    61032, 135173]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [47, 49213, 12, 157767, 48462, 241177, 69653, 166773, 48174, 93982, 107840, 193, 282357, 269956,
    63146, 46044, 48466, 205383, 69797, 242116, 272393, 53937, 46119, 46699, 163887, 150924,
    49662, 112365, 143289, 343314, 339976]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [47, 93902, 49213, 93982, 235265, 34367, 48466, 193, 10216, 69653, 64606, 37648, 12312, 46119,
    163887, 150924, 82085, 3031, 343685, 40270, 40995, 76554]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [47, 114813, 80, 26625, 93921, 129676, 34669, 93982, 94413, 166773, 9987, 26640, 196415, 235265,
    69791, 217521, 205438, 10093, 70618, 30089, 10111, 300357, 161517, 61816, 158291, 140607,
    97571, 82085, 223606, 181293, 343685, 304447, 128896, 300477, 243915, 250356, 53112, 343700,
    201256, 206026, 31453, 311253, 343715, 343728, 220298, 343750, 126838]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [12, 114813, 48462, 166773, 93982, 63084, 129676, 48174, 10014, 205599, 9987, 63135, 293728,
    43564, 93959, 78834, 79614, 269956, 34669, 63146, 222179, 78938, 235265, 53435, 12294, 300357,
    115402, 53937, 11131, 46119, 63711, 61816, 49662, 112376, 112386, 288094, 229389, 206311,
    259381, 158509, 211851, 270898, 311129, 223606, 201256, 85173, 261825, 126355, 103824, 343767,
    343790, 335790, 343190, 343715, 318564, 343750, 343802, 343808, 343839, 343847]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [29, 12, 49213, 157732, 166773, 157767, 127251, 43580, 93959, 66770, 48462, 37549, 48174,
    241177, 78912, 94448, 303759, 277815, 106976, 107094, 78938, 63135, 61586, 78834, 53435,
    100796, 199707, 63146, 935, 107840, 269964, 37776, 175742, 94872, 163758, 70320, 308886,
    79925, 124459, 330907, 34900, 277863, 235265, 79440, 205383, 115402, 157903, 161403, 29310,
    46699, 201683, 266580, 28080, 28371, 104623, 115714, 48964, 279297, 311129, 82208, 137225,
    72464, 117710, 185882, 83974, 103824, 79694, 53937, 95004, 11130, 158223, 30712, 46119,
    168452, 147217, 101062, 129951, 53745, 112335, 150628, 150925, 176005, 112376, 206311, 116163,
    71231, 221484, 163105, 151112, 252856, 164023, 35553, 241231, 50052, 164073, 143289, 226681,
    3105, 268367, 50845, 250454, 243907, 252874, 4355, 343867, 73854, 288332, 43257, 240725,
    240496, 343875, 304922, 171022, 102288, 253991, 65709, 84032, 142435, 38481, 250735, 208558,
    56185, 109965, 38501, 64412, 16097, 228581, 288934, 75123, 251657, 338817, 343520, 186139,
    89175, 343897, 99478, 314118, 340509, 120867, 339976, 293368, 343291, 281484, 215912, 343908,
    257591, 343847, 156407, 289667]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [114813, 9969, 49297, 48815, 291475, 94387, 112080, 49289, 49261, 37665, 142037, 142051, 27050,
    37744, 43564, 52777, 242116, 49448, 11023, 272393, 1096, 28349, 68541, 17284, 126309, 69797,
    268234, 1541, 101003, 1144, 222179, 198187, 343926, 268273, 169668, 206496, 44841, 5350,
    292371, 55154, 85190, 282136, 131258, 281703, 179938, 264086, 62734, 280208]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47, 9969, 193, 49289, 27050, 189511, 70135, 107798, 242116, 272393, 69797, 158194, 125512,
    235446, 115786, 268234, 282177, 158271, 74278, 227844, 271390, 163388, 35350, 44841, 127805,
    96477, 112365, 101414, 107352, 107437, 316148, 131918, 286261, 90562, 343275]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [114813, 78799, 243473, 63084, 43564, 27447, 48815, 42529, 49289, 208695, 334906, 9987, 189511,
    27050, 61577, 139828, 220375, 142037, 271390, 46044, 11476, 268234, 95627, 163388, 330375,
    334598, 226454, 272393, 158194, 28349, 150881, 222179, 111363, 310176, 343926, 169668, 270898,
    113056, 44841, 56312, 110164, 286261, 17284, 178211, 179938, 97052, 343937, 88150, 343960,
    343975, 343993, 344001, 343275]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [114813, 63084, 43564, 48815, 49261, 27050, 311010, 208695, 252744, 61577, 52777, 220375, 11476,
    11023, 321878, 226454, 34669, 282177, 150881, 64758, 1541, 150813, 61696, 95333, 35214,
    101087, 49721, 271390, 222179, 340042, 176849, 268273, 163388, 169668, 13999, 101414, 292371,
    300123, 170379, 286261, 85191, 282136, 212778, 240774, 281703, 40440, 97052, 88164, 124175,
    338868, 322409, 62734, 184665, 340293]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [29, 267824, 114813, 100618, 63084, 9987, 43564, 154, 78834, 125512, 10268, 68239, 293728,
    129676, 38830, 157866, 43721, 61577, 27191, 69373, 311010, 177, 27265, 235265, 63964, 125133,
    66379, 163758, 45743, 104079, 293782, 129150, 34944, 161378, 330948, 94542, 104193, 311032,
    39370, 287964, 37729, 280779, 280329, 138725, 293198, 176831, 115455, 311418, 53639, 259178,
    79811, 104459, 310692, 210755, 344020, 185735, 935, 103145, 220364, 109445, 247816, 70320,
    198469, 27447, 208695, 111522, 179061, 95295, 142792, 229291, 12294, 254493, 282177, 30712,
    38111, 150881, 29310, 49606, 11521, 115786, 1379, 115869, 28214, 28349, 158129, 103515,
    168454, 320586, 129951, 95141, 66991, 281641, 71003, 158291, 199787, 44785, 158416, 44100,
    139028, 12137, 129931, 101062, 310436, 142800, 150934, 196002, 222179, 11674, 242860, 161509,
    158241, 161332, 163897, 104604, 161362, 95004, 35038, 1120, 63711, 158271, 187049, 45286,
    321274, 81637, 211572, 81652, 308898, 116133, 147355, 64977, 272578, 229389, 130396, 220478,
    211649, 252816, 266952, 344045, 123588, 161538, 71680, 170173, 344061, 340935, 104867, 163105,
    229526, 255330, 65546, 230042, 5514, 280505, 84931, 196228, 317467, 38416, 31546, 344069,
    151997, 344082, 49022, 193513, 180799, 85598, 116665, 288150, 311078, 194027, 197568, 206290,
    320457, 80773, 340042, 200085, 158446, 261130, 195663, 72855, 52945, 13655, 71231, 344099,
    71674, 3922, 39960, 294208, 46350, 178110, 35553, 166826, 48964, 169668, 201032, 45494,
    211851, 29664, 237078, 270898, 311129, 217795, 166268, 151206, 293508, 176949, 343399, 337844,
    117969, 338230, 14062, 200280, 4076, 201154, 136465, 326881, 304278, 67193, 140186, 317615,
    291595, 72128, 131823, 97847, 152400, 112792, 288195, 84663, 273408, 292958, 164577, 311160,
    170356, 16862, 41048, 4349, 344120, 107217, 252874, 53112, 54632, 105034, 140446, 179539,
    30089, 229552, 117818, 31433, 4517, 84891, 126021, 14525, 83622, 137427, 111604, 344138,
    344148, 4730, 280514, 201333, 63430, 311184, 85752, 15588, 295044, 45556, 304523, 291700,
    167574, 344175, 164658, 190241, 96981, 108848, 3521, 301846, 36690, 46593, 218445, 344177,
    233948, 212778, 241017, 312766, 97052, 344207, 31792, 141004, 109965, 62490, 103531, 189636,
    344222, 81731, 197556, 228162, 344228, 311106, 158468, 228344, 168887, 253642, 43991, 3974,
    71806, 71310, 2817, 101193, 308990, 13999, 13044, 115008, 163121, 2168, 48347, 292895, 201683,
    164134, 196432, 170190, 239590, 304044, 272823, 109557, 14956, 46390, 143091, 130047, 80893,
    49706, 258508, 103746, 72189, 206614, 161957, 116459, 126086, 107437, 304447, 73388, 73395,
    164570, 105465, 131861, 319379, 301906, 125880, 319480, 194187, 65117, 140732, 96898, 300343,
    338246, 3105, 181396, 164597, 164639, 241356, 243907, 73688, 16804, 72503, 259405, 310226,
    130873, 143987, 140803, 159357, 291667, 73821, 84864, 212742, 4534, 288359, 233935, 344247,
    132235, 132270, 344259, 152716, 132293, 132312, 235555, 152724, 17322, 278218, 102288, 17418,
    282271, 144434, 226718, 208951, 144467, 201410, 69221, 243316, 54092, 293205, 46736, 149062,
    344285, 71911, 56312, 111647, 74401, 340659, 97923, 4270, 343416, 338263, 105759, 132249,
    321420, 338280, 102261, 83909, 40440, 294693, 293548, 85362, 56185, 244462, 102426, 149518,
    311253, 341279, 343480, 248676, 344294, 344304, 343790, 335790, 237399, 56777, 262696, 309356,
    341416, 313238, 86478, 171696, 177903, 344330, 127927, 344348, 310775, 344363, 110452, 258580,
    86518, 56860, 341493]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [253015, 344368, 305340, 344395, 335162, 113934, 344405, 310609, 230469, 274245, 344416, 344447,
    244747, 344456, 19213, 344467, 108526, 218814, 19366, 344480, 344500, 305468, 287827, 344517,
    344533, 344554, 344570, 344591, 344598, 295789, 344616, 333803, 291048, 182436, 32224, 344627,
    254553, 344645, 254060, 344658, 57270, 292655, 344681, 344698, 344719, 202241, 145845, 182550,
    344723, 330412, 344739, 344756, 57452, 207076, 240001, 344776, 344797, 237805, 344811, 344820,
    219003, 344841, 65946, 141359, 228471, 227899, 32368, 312462, 214307, 88092, 344849, 344866,
    306202, 341737, 154047, 164921, 344890, 344908, 306237, 344923, 306243, 222332, 338483,
    344929, 344953, 99053, 344972, 344989, 275078, 219245, 191862, 344001, 256758, 315864, 119440,
    345005, 345020, 88457, 165021, 345029, 345050, 345059, 172583, 249839, 345082, 256861, 119634,
    318309, 172639, 345088, 312499, 345112, 345123, 21395, 196958, 220644, 263879, 7595, 177128,
    259452, 169002, 172693, 345145, 345162, 267442, 306418, 202805, 234365, 345168, 345196,
    306440, 345211, 21689, 180065, 183477, 154514, 275340, 231481, 275352, 289132, 345225, 345233,
    44464, 280564, 154588, 345252, 306521, 336263, 345274, 340710, 177702, 345287, 312536, 214692,
    345309, 345316, 345332, 345357, 345372, 165119, 154788, 183661, 345376, 203185, 210221,
    214819, 341900, 343190, 183715, 8800, 8816, 345402, 343715, 76764, 345418, 334514, 187020,
    343728, 345436, 281815, 343275, 238440, 345443, 342232, 345465, 293368, 168084, 281854,
    257437, 184368, 234420, 292843, 345479, 345489, 345518, 186279, 179985, 169056, 90733, 198119,
    333056, 184471, 316525, 174205, 9253, 90833, 345520, 90915, 345538, 203881, 278650, 187726,
    345566, 343908, 345581, 345593, 307469, 345604, 345622, 246286, 47697, 178697, 203991, 204011,
    318738, 184665, 345646, 257589, 99787, 47737, 307506, 303481, 91269, 307530, 342477, 307588,
    345656, 307625, 91322, 302858, 234680, 281298, 342724, 345673, 345684, 345697, 280061, 216602,
    345719, 345728, 292037, 52038, 134751, 345745, 252366, 124301, 345774, 345777, 318965, 226043,
    25268, 207813, 345796, 165606, 345818, 60823, 342894, 219962, 160305, 138298, 134853, 37333,
    345828, 345855, 240685, 345870, 345882, 345894, 285407, 92718, 322145, 277269, 92780, 342955,
    345914, 45135, 185369, 345934, 277339, 319046, 61095, 234740, 345944, 175197, 176689, 33953,
    149744, 277409, 290735, 160429, 345959, 345971, 345989, 315549, 149772, 346004, 176728,
    149782, 346031, 157370, 346041]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [69612, 49213, 12, 166773, 157732, 157750, 66770, 37549, 26694, 127251, 48815, 43580, 63135,
    252744, 10161, 27297, 272238, 272006, 42529, 42759, 10235, 48174, 123075, 10067, 115402,
    34669, 208522, 124459, 70358, 43697, 289965, 103201, 188223, 27849, 160767, 897, 11476,
    277863, 63146, 334906, 100933, 308886, 220096, 10689, 226454, 53435, 195806, 193450, 38127,
    109994, 223570, 53937, 299061, 95346, 53747, 39630, 111893, 310176, 280440, 13889, 137352,
    3249, 55871, 166443, 16007, 38481, 64758, 97305, 161422, 79723, 11167, 28080, 27949, 142174,
    35239, 140016, 196101, 49721, 188388, 160812, 158917, 49662, 115712, 112645, 252782, 180360,
    54386, 209126, 235709, 2190, 178838, 101392, 239801, 164089, 188432, 73426, 241339, 346058,
    255412, 107480, 317789, 4335, 130920, 300542, 206024, 65584, 241378, 236887, 113356, 181535,
    273547, 252913, 346066, 240774, 36769, 125437, 84032, 46652, 103812, 117880, 200655, 237230,
    140530, 103824, 56204, 16097, 275065, 312029, 346090, 32759, 346108, 283415, 346121, 58290,
    245590, 341813, 231609, 318418, 346134, 192342, 318535, 210308, 8914, 238520, 346145, 343808,
    179818, 24166, 346168]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -4, -1) (1, 0, 1)
  c44 = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [52540, 37533, 34381, 48462, 112108, 34523, 280291, 205670, 241177, 123064, 49448, 79614,
    235446, 79925, 293031, 100796, 205383, 268208, 169216, 123169, 150796, 70932, 46119, 35214,
    28356, 101087, 205682, 284671, 112376, 180485, 163981, 300368, 81870, 321346, 35543, 189232,
    340059, 316148, 267866, 181034, 230059, 312649, 17303, 312230, 14633, 253991, 30445, 293704,
    172888, 124175, 338868, 23461, 62734, 340293]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -8, -1) (1, 0, 1)
  c45 = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [52540, 10014, 242096, 37533, 34381, 94550, 48462, 106976, 38872, 330907, 205670, 78770, 150470,
    34523, 123064, 142037, 235446, 139828, 284671, 38909, 79925, 300363, 28666, 163981, 330375,
    334598, 205383, 303880, 158371, 95372, 169216, 205682, 180485, 108392, 50433, 286947, 48274,
    279297, 346183, 316148, 65513, 46981, 85173, 178211, 179938, 30445, 341770, 346192, 23495,
    346217, 342272, 346232, 343750]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -8, -3) (1, 0, 1)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [46, 43536, 69728, 38872, 34523, 150470, 646, 253589, 303880, 43655, 212, 158371, 64489, 220375,
    268208, 53851, 300363, 284671, 5303, 208245, 169246, 163981, 108392, 101159, 29612, 67372,
    35543, 43049, 49692, 316148, 286261, 43228, 137375, 341770, 21363]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -8, -3) (1, 0, 1)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [52540, 43536, 38944, 48462, 291314, 27250, 49217, 112108, 38872, 103104, 139828, 148642, 34523,
    103185, 34381, 253589, 79614, 52777, 49448, 303880, 70505, 95372, 128748, 85173, 65684, 212,
    35050, 70932, 300363, 70569, 205682, 180485, 300368, 108392, 226753, 321346, 74295, 163594,
    346183, 116979, 312649, 17303, 312230, 178211, 143627, 124175, 310993, 297639]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -8, -1) (1, 0, 1)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [69612, 53382, 34315, 43536, 26599, 166773, 127251, 66770, 10014, 37549, 106976, 348, 43580,
    42759, 139828, 78947, 34669, 43788, 38872, 34523, 123064, 69897, 142037, 157794, 64489,
    277863, 104172, 108817, 279845, 49217, 39037, 34798, 94413, 45296, 70358, 27849, 42529, 27463,
    334906, 52703, 242096, 100933, 94550, 43614, 136224, 272290, 646, 330907, 69709, 95101, 43655,
    79614, 150470, 195806, 43646, 308886, 300357, 220375, 12007, 11131, 53851, 95239, 71093,
    61816, 11259, 284671, 205850, 28796, 260844, 103288, 53980, 158371, 80107, 27949, 95346,
    28666, 12020, 80390, 2299, 112564, 53747, 267670, 79802, 49662, 169246, 70648, 286196, 111893,
    104824, 163981, 35498, 108392, 71209, 81253, 96309, 50433, 201606, 194048, 339654, 84683,
    113237, 130929, 16923, 85203, 330375, 178211, 236952, 179938, 62451, 240446, 272083, 66466,
    53937, 142826, 158194, 44746, 37881, 294045, 196101, 95372, 1812, 169216, 168479, 158275,
    272347, 161528, 70618, 188388, 44752, 48953, 38127, 11513, 79976, 64929, 129905, 115714, 1754,
    242846, 180403, 260208, 260084, 140066, 209053, 248909, 12412, 180462, 180485, 167272, 211769,
    101159, 346248, 116251, 223570, 201620, 29616, 113041, 197407, 163388, 316117, 39993, 46823,
    29684, 272780, 223591, 101392, 169743, 44203, 50528, 40066, 188432, 235482, 163170, 254527,
    96524, 181293, 142256, 304078, 130077, 284742, 73104, 304083, 117456, 209612, 317655, 170818,
    316148, 50724, 82592, 346270, 127327, 84611, 300477, 127343, 65123, 143368, 299560, 48565,
    105518, 270195, 16887, 4355, 65513, 43228, 117792, 161593, 170881, 281006, 16988, 126002,
    15462, 206026, 267081, 67269, 73854, 288334, 66585, 242189, 51030, 341145, 113357, 85173,
    346282, 181535, 273547, 171022, 334600, 117162, 36769, 346303, 293695, 16007, 322382, 46652,
    41262, 200655, 17491, 343519, 133220, 118537, 18870, 311343, 110662, 341764, 346310, 346332,
    346345, 75382, 278340, 346365, 187553, 21141, 245432, 253323, 21363, 275232, 346380, 289193,
    89074, 296743, 346396, 346412, 176557, 346145, 343808, 179818, 312666, 346426, 64290, 319868,
    210460, 193195, 246774, 342873, 258039, 277204, 343678, 318996, 346435, 61032, 135173, 252598]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -4, -3) (1, 0, 1)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [49213, 52540, 48815, 157732, 26687, 37533, 136221, 63135, 78799, 205438, 78770, 48174, 260673,
    34381, 26694, 10067, 11023, 289957, 100796, 124459, 205682, 10235, 220096, 115402, 35831,
    268228, 53435, 64758, 79722, 28080, 52878, 49721, 112335, 1737, 229418, 286947, 280440,
    201639, 248212, 209126, 198572, 49779, 267039, 211916, 223401, 17284, 294656, 38481, 65714,
    341714, 288981, 343975, 338817, 346459, 346478, 346134, 342487, 346486, 342911, 324799]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -8, -5) (1, 0, 1)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [46, 52540, 26625, 80, 26640, 136221, 100796, 26687, 27244, 157732, 93921, 78770, 161806,
    220096, 238, 233552, 205599, 43852, 1243, 44264, 78814, 268228, 196124, 167010, 1737, 170700,
    30818, 13684, 201639, 140622, 343685, 115081, 236661, 223401, 226683, 97996, 268380, 68705,
    273134, 343700, 241386, 65799, 341665, 341714, 343975, 235323, 280692]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -8, -7) (1, 0, 1)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [46, 26591, 12, 26687, 220096, 100654, 111507, 69728, 329, 100, 125599, 103089, 64758, 80633,
    150910, 160813, 13684, 69462, 343700, 16943, 105634, 7499]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -8, -7) (1, 0, 1)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46, 12, 49213, 157750, 48815, 252744, 100, 157732, 63135, 26687, 43697, 69728, 289957, 312836,
    124459, 38909, 111507, 226454, 212, 253589, 303880, 64758, 28080, 109994, 150910, 112335,
    160813, 49692, 130920, 346121, 346499]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -8, -5) (1, 0, 1)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [49213, 12, 46, 43536, 93938, 100654, 157750, 37549, 26694, 100, 157843, 10153, 93921, 10014,
    252744, 329, 103089, 150248, 94204, 43592, 300209, 111546, 78947, 124459, 66905, 69728,
    303759, 38872, 199456, 104325, 69897, 205496, 112142, 150470, 27250, 52703, 10235, 49217,
    242096, 34521, 42529, 491, 112116, 12107, 106968, 115402, 310144, 48174, 253589, 111507, 510,
    34669, 220375, 195806, 160813, 64489, 303880, 300357, 196101, 12005, 223570, 268208, 35069,
    39131, 161422, 107065, 53851, 80633, 95627, 95372, 196142, 150910, 68520, 205826, 95401,
    140321, 70618, 11259, 269908, 28564, 1807, 12066, 180462, 36195, 226570, 81252, 101159, 69462,
    159033, 294233, 49692, 272458, 178114, 197479, 2151, 198572, 35590, 95852, 188433, 304423,
    317767, 304331, 16656, 188337, 65443, 73495, 46954, 15255, 16866, 286261, 137352, 159382,
    236887, 304863, 304343, 67539, 170093, 309162, 131149, 229802, 159532, 311335, 191685, 256796,
    7499, 21363, 306373, 346499, 312682, 102830, 307339, 276414, 346514, 297394, 215894]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -4, -3) (1, 0, 1)
  c54 = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [166773, 157732, 48131, 48815, 43580, 226454, 238, 646, 151071, 38127, 115712, 70358, 111893,
    163981, 346248, 13889, 21141, 275232]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -8, -5) (1, 0, 1)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [26591, 48131, 26687, 224, 646, 11683, 38127, 111893, 346531, 346248, 13889, 73735, 46972,
    278340, 275232]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -8, -7) (1, 0, 1)
  c56 = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26591, 303843, 236159, 455, 52616, 108317, 646, 229277, 224, 11683, 35518, 82881, 300423,
    40066, 163945, 178013, 73735, 132001, 244090, 346551, 96963, 346570, 275232]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -8, -7) (1, 0, 1)
  c57 = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [157732, 48131, 48815, 43580, 205383, 224, 151071, 115712, 29504, 116202, 82881, 13889, 73621,
    132001, 244090, 311525, 21284]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -8, -5) (1, 0, 1)
  c58 = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [49213, 12, 43536, 93938, 166773, 157750, 26694, 48815, 157732, 43580, 10153, 157843, 104061,
    63135, 150248, 252744, 10161, 66905, 49217, 38944, 78947, 27250, 69728, 42529, 48174, 241170,
    10235, 34521, 123075, 142037, 42759, 272238, 10468, 236159, 124459, 112116, 303759, 106968,
    140014, 139343, 334906, 100933, 148642, 291314, 107139, 308886, 115402, 94204, 11476, 199456,
    112142, 103185, 34669, 220096, 300209, 79614, 52777, 64572, 38909, 253589, 205496, 303880,
    180210, 212, 300363, 150910, 128748, 13889, 11131, 70932, 112285, 52863, 95372, 147409, 70569,
    68520, 188388, 269908, 160812, 267670, 208245, 115712, 29612, 163945, 17303, 64758, 97305,
    299061, 161422, 107065, 53851, 79723, 28080, 140016, 196101, 52870, 196142, 43757, 95401,
    193466, 140321, 53747, 112327, 10959, 39630, 151047, 12066, 286167, 70640, 112645, 108392,
    101159, 226753, 50433, 286946, 82881, 197405, 312183, 235709, 35590, 161921, 95852, 304423,
    243357, 73426, 320660, 50901, 241286, 300517, 116979, 188493, 286267, 130920, 137352, 15462,
    244090, 206024, 236887, 167223, 211127, 67539, 267898, 170093, 166061, 294883, 85092, 229989,
    85173, 85211, 312649, 312230, 97033, 143627, 166443, 110329, 206796, 304639, 117255, 346581,
    21284, 21363, 346121, 306373, 306542, 245590, 312516, 306627, 310993, 37290, 276414, 346596,
    321089, 297394, 260454, 215971, 312590, 121393, 24121, 342487, 312602, 346608, 208423]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -4, -1) (1, 0, 1)
  c59 = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [46, 48131, 112108, 53435, 205383, 38872, 195806, 226454, 125491, 160767, 193454, 298957, 53937,
    70704, 70505, 109994, 111893, 321346, 74295, 132001, 55871, 181070, 338598]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -8, -1) (1, 0, 1)
  c60 = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [46, 48131, 70358, 646, 150470, 38872, 195806, 160767, 226454, 510, 193454, 53937, 268208,
    158371, 70704, 109994, 111893, 226570, 81870, 69462, 43049, 49692, 132001, 341770, 296500,
    346090]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -8, -3) (1, 0, 1)
  c61 = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [46, 48131, 150470, 205383, 38872, 195806, 329, 510, 160767, 220375, 64487, 268208, 70704,
    70505, 180462, 81870, 38225, 69462, 49692, 43171, 73495, 132001, 55134, 159382, 296500, 7499,
    346633]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -8, -3) (1, 0, 1)
  c62 = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [37549, 43592, 112108, 150265, 11236, 26856, 66770, 10067, 52703, 53435, 205383, 157824, 26879,
    34927, 329, 502, 94291, 44005, 109994, 64487, 125491, 267994, 193454, 312142, 1277, 70505,
    293986, 81870, 38304, 158201, 80511, 70704, 28390, 28407, 12080, 96293, 62219, 200258, 73495,
    132001, 55134, 310497, 159382, 55871, 55155, 170945, 181070, 260307, 168640, 229802, 116528,
    65684, 178211, 41262, 55446, 217918, 239921, 304981, 313587, 227343, 346650, 346660, 307403,
    312669, 307537]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -8, -1) (1, 0, 1)
  c63 = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [49213, 12, 166775, 34381, 48815, 63135, 157750, 66770, 26694, 152, 177, 10067, 10161, 311010,
    129150, 49217, 280291, 128494, 53435, 34661, 205383, 220096, 125512, 300209, 10268, 94204,
    125133, 37665, 34528, 69918, 93998, 94326, 44586, 43697, 112108, 140014, 34593, 38944, 106968,
    69890, 126938, 27297, 293782, 346680, 303759, 281601, 346701, 10749, 45973, 150449, 205496,
    247960, 52777, 11476, 107798, 312827, 49138, 199366, 193454, 298957, 10689, 63146, 179922,
    49359, 311573, 169568, 258389, 27678, 281578, 897, 269964, 319321, 335512, 290000, 11521,
    70932, 52855, 150818, 49921, 109994, 28688, 79694, 103502, 150813, 35214, 321878, 188388,
    160812, 80633, 281641, 115712, 97305, 95333, 320586, 35239, 196101, 52878, 299023, 208245,
    61696, 39855, 1403, 269908, 158917, 158430, 70971, 61739, 66999, 112564, 10959, 303702, 71674,
    28929, 128824, 35050, 242860, 279573, 123251, 150925, 185748, 147424, 187049, 180470, 344037,
    311106, 114964, 226753, 346711, 320628, 158495, 331662, 50019, 74295, 346732, 13889, 2047,
    185845, 12443, 82065, 151206, 30921, 112716, 1541, 299061, 79723, 12080, 193668, 169893,
    206371, 71231, 46322, 211786, 67108, 67384, 250240, 321346, 35543, 317641, 236511, 163594,
    169668, 247095, 189232, 206484, 50052, 187694, 115022, 2170, 52837, 71379, 117969, 292371,
    128862, 29521, 252782, 54124, 46350, 252856, 43049, 312183, 13094, 49580, 39630, 151281,
    81999, 48274, 164073, 346750, 124679, 14338, 162154, 143206, 95980, 130692, 292493, 221377,
    73318, 72352, 244319, 143250, 15143, 31220, 17927, 3054, 302638, 250439, 73426, 140716, 16656,
    16675, 211985, 55788, 249772, 116508, 105478, 126175, 319480, 83481, 3153, 241286, 170379,
    317789, 310226, 346759, 4402, 339705, 346771, 200420, 3249, 55871, 51006, 170917, 4677,
    255937, 163234, 218052, 15590, 261668, 211127, 160994, 45556, 3327, 294855, 98123, 67553,
    132249, 96981, 315119, 310262, 209330, 14568, 300712, 254993, 14593, 229979, 65684, 190522,
    152878, 137525, 240774, 206745, 166443, 83987, 63780, 140989, 84032, 97052, 132646, 226718,
    117255, 124769, 272970, 72707, 144506, 260624, 5054, 159536, 346789, 346814, 85490, 206172,
    346821, 67336, 337384, 68819, 62078, 340935, 97673, 179464, 50650, 16507, 147667, 131713,
    190045, 249589, 300452, 189788, 152342, 341129, 56342, 190123, 189844, 338244, 3105, 130799,
    195880, 255750, 105518, 40929, 4303, 322779, 186004, 188493, 50184, 48995, 300542, 200438,
    338263, 132094, 117835, 4637, 55168, 320188, 167223, 132159, 164658, 109028, 300547, 304568,
    270597, 132293, 322357, 143580, 151997, 206732, 178197, 233794, 252913, 253991, 31723, 111682,
    117200, 304639, 319360, 140530, 109965, 38501, 109056, 55515, 194306, 55551, 200706, 17726,
    85551, 85556, 51238, 50379, 128962, 318054, 245148, 32588, 346844, 153699, 230883, 291069,
    290460, 176218, 346852, 306061, 20742, 321199, 330034, 87860, 346868, 74832, 20796, 338376,
    338397, 127995, 312423, 346880, 167734, 312462, 318129, 320924, 291099, 315841, 191685,
    111481, 164921, 346910, 75123, 289000, 293704, 275065, 154179, 183049, 318275, 191908, 260077,
    296523, 346927, 316415, 309850, 317178, 88573, 256873, 322118, 251933, 346940, 346949, 346964,
    346985, 251977, 346995, 347010, 280545, 221297, 347037, 345254, 172810, 347042, 68945, 347071,
    245588, 340458, 347081, 281715, 231571, 257065, 347098, 347107, 318383, 231630, 340816,
    347130, 322329, 22134, 345357, 154788, 192241, 192353, 119997, 310993, 347140, 347159, 347180,
    120097, 347192, 347201]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [347224, 340191, 306751, 159924, 178516, 347236, 347259, 283735, 306807, 129572, 347276, 59339,
    22651, 120327, 320960, 347282, 89837, 347300, 120460, 299724, 167923, 347317, 89890, 347332,
    347354, 114464, 347374, 110957, 347380, 240115, 47552, 347401, 293585, 340259, 339783, 347413,
    297196, 166924, 347439, 347446, 314118, 347459, 248127, 347486, 347499, 245992, 340550,
    345402, 347511, 173998, 23461, 347524, 8914, 342258, 339810, 347538, 347567, 347569, 322143,
    347590, 238520, 69575, 347607, 347626, 276345, 347634, 316525, 347655, 291972, 192992, 347679,
    318677, 9351, 106609, 189069, 321089, 297388, 156161, 165371, 339323, 339340, 307418, 347691,
    345604, 343822, 62734, 23975, 121205, 184665, 340293, 225454, 280208, 121393, 204174, 66086,
    312602, 347711, 340616, 347716, 60494, 60497, 60575, 180112, 347728, 307707, 195189, 234603,
    210469, 106659, 347749, 77235, 340790, 347774, 77261, 347779, 340398, 347799, 347808, 347838,
    307862, 69589, 43456]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [29, 69612, 48458, 157732, 160684, 48124, 195213, 43564, 301746, 157767, 78912, 68991, 69373,
    61676, 100721, 226454, 340018, 64466, 26879, 94110, 49297, 103104, 425, 69821, 387, 34819,
    291314, 43655, 79440, 249494, 64489, 672, 80046, 291475, 220761, 259223, 79925, 150660, 11599,
    161317, 320147, 303843, 272415, 303902, 39329, 49448, 220120, 39066, 282346, 199565, 125491,
    272238, 312814, 272081, 11167, 168452, 288036, 123197, 163887, 70145, 70754, 44025, 34852,
    294047, 1454, 29293, 109699, 1610, 70815, 61724, 64916, 108903, 49771, 315718, 340654, 79151,
    139028, 282177, 12235, 1379, 101087, 293031, 150881, 198159, 150910, 189539, 266551, 12066,
    12816, 209471, 178831, 12873, 340639, 327252, 28841, 169631, 35553, 14864, 45490, 340059,
    322339, 95800, 82208, 112458, 322575, 55724, 40899, 338152, 248231, 221208, 177418, 301948,
    85191, 117326, 115868, 124922, 112335, 267670, 80445, 150628, 49662, 340042, 282627, 291637,
    45473, 285687, 300579, 180606, 48964, 169719, 14897, 329637, 40049, 35590, 48296, 288176,
    101392, 95834, 169935, 42831, 152380, 167460, 211971, 317683, 142365, 347851, 112793, 143961,
    179507, 270189, 83507, 189857, 259401, 53112, 273134, 181463, 339891, 322022, 132037, 30129,
    209641, 65671, 312230, 15941, 281703, 136890, 142435, 190556, 132636, 117880, 320721, 217918,
    56185, 206127, 132699, 209407, 51231, 113550, 228078, 5105, 17733, 85507, 102342, 304665,
    347862, 123503, 127689, 74584, 138889, 119179, 154047, 75164, 251642, 191800, 338467, 312029,
    227313, 338578, 347882, 338598, 172559, 67814, 259839, 347902, 154369, 231609, 22056, 165119,
    203135, 347912, 22260, 347922, 296839, 347949, 125070, 347953, 275788, 338951, 75909, 340235,
    155461, 8588, 347979, 347992, 155561, 241107, 322409, 318586, 293368, 238475, 207536, 289474,
    348014, 155938, 215912, 246205, 342375, 339419, 91269, 195156, 314289, 42042, 340346, 77277]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [112080, 127251, 193318, 269859, 111822, 27085, 260745, 38879, 79024, 10321, 38776, 63069,
    69328, 78834, 48831, 34925, 93959, 115402, 68307, 70320, 101048, 280964, 157783, 401, 64572,
    100788, 150276, 46083, 285475, 104400, 53486, 268208, 104139, 315586, 290847, 317617, 74063,
    49294, 27876, 100901, 290976, 158110, 96140, 193464, 180257, 81904, 2891, 14033, 125891,
    131924, 340658, 294579, 105490, 65186, 30071, 164298, 3237, 41123, 288128, 211183, 252928,
    84161, 223487, 123513, 254770, 124175, 338868, 348025, 338937, 120775, 155676, 197182, 204335]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [112080, 241177, 127251, 193318, 48174, 260743, 79024, 252744, 93959, 78834, 235265, 63069,
    69328, 48831, 52703, 70320, 64606, 104400, 112035, 115402, 148642, 268208, 100788, 27110,
    290994, 315586, 35030, 80538, 176005, 49595, 104139, 280440, 116308, 53937, 290976, 28080,
    129973, 158110, 96140, 112298, 151013, 10964, 226778, 2891, 340658, 152522, 164290, 288332,
    83828, 290847, 252928, 74063, 152993, 5641, 282608, 254770, 323682, 231278, 124175, 338868,
    275690, 338937, 336579, 281484, 339425, 197182, 348044, 348049]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [267824, 252720, 43580, 27250, 148642, 79024, 48174, 78834, 150265, 34925, 115402, 38776, 43725,
    70320, 66907, 52703, 64606, 252744, 70353, 100788, 27110, 308886, 46083, 64572, 123075,
    312142, 103185, 158111, 108392, 71657, 280440, 208, 267994, 401, 150796, 28080, 140016,
    158241, 35261, 112298, 266494, 64750, 222604, 253961, 71680, 168887, 50459, 40032, 116308,
    82125, 81369, 304781, 348066, 125891, 40858, 250658, 273408, 30071, 229552, 41123, 348092,
    320929, 283415, 231278, 348096, 231641, 301154, 120783, 348123, 281484]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [114813, 111822, 35177, 78834, 193318, 148642, 38776, 101048, 27250, 66907, 208641, 93959,
    68307, 150303, 401, 38879, 34925, 109342, 205414, 27085, 79024, 308886, 220350, 70353, 285475,
    63069, 157783, 53486, 128512, 46083, 312142, 64572, 104139, 48831, 52703, 27110, 71657,
    290847, 317617, 74063, 267994, 64557, 290976, 28080, 52894, 49633, 158110, 96140, 71013,
    189277, 315586, 222604, 108392, 123569, 17773, 14033, 125891, 50772, 250658, 84701, 30071,
    229552, 41123, 171087, 171098, 116584, 223487, 348143, 123513, 172394, 320929, 231278, 348096,
    231641]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [29, 69612, 48462, 157732, 63084, 127251, 43564, 43580, 48174, 157767, 252720, 252744, 78834,
    148642, 100721, 199383, 226454, 27110, 26834, 235265, 103104, 340515, 64606, 115402, 34819,
    79420, 124459, 43725, 79925, 49448, 70320, 303902, 195806, 43655, 308886, 208522, 79440,
    10964, 27849, 272238, 168452, 288036, 64750, 53937, 11167, 28080, 158241, 282177, 30712, 1610,
    1454, 293031, 44100, 29310, 44025, 254485, 112285, 112298, 112335, 123230, 52959, 45477,
    180360, 280440, 56272, 68663, 201032, 116308, 82125, 2891, 150796, 115869, 140016, 108807,
    101087, 71003, 158143, 61775, 340042, 211085, 111893, 180485, 12816, 292386, 35553, 48964,
    209126, 340059, 237078, 293508, 82208, 101392, 321363, 319446, 167460, 127621, 107480, 117725,
    117818, 85191, 139181, 348156, 43309, 123503, 123210, 79976, 49662, 112645, 266926, 253961,
    40032, 311129, 198572, 48296, 242155, 178013, 40219, 348066, 105437, 241339, 143338, 340659,
    273408, 181440, 189857, 117710, 15309, 105034, 206024, 65584, 43257, 280505, 236887, 268420,
    143597, 147833, 312230, 131279, 55457, 208951, 206127, 254666, 117290, 206179, 282608, 179120,
    62054, 123513, 340541, 113559, 138889, 119179, 88138, 348168, 338467, 309814, 312029, 348186,
    338578, 347882, 197325, 283415, 58290, 124175, 231609, 348200, 338868, 165119, 183715, 348209,
    283680, 211293, 249869, 328279, 75909, 225115, 340235, 348233, 76000, 339055, 348251, 183944,
    348259, 186271, 215429, 348274, 348292, 120828, 348305, 120867, 318586, 293368, 59763, 8989,
    281484, 246205, 197182, 348044, 307530, 297639, 156448, 236238, 339534, 314289, 44520, 348322,
    348341, 340346, 24485, 204375, 9857]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [37549, 160684, 48124, 241177, 93959, 49297, 68991, 78912, 112080, 291314, 387, 291475, 94110,
    125599, 104400, 39066, 39329, 199565, 69328, 249494, 303843, 272415, 100788, 26879, 259223,
    268208, 64489, 64466, 340018, 188223, 123197, 109699, 125491, 199498, 12235, 70815, 61724,
    151013, 266494, 282346, 180257, 13664, 169719, 95800, 290143, 205952, 288332, 3538, 117326,
    70754, 139028, 53980, 1379, 64916, 267670, 150628, 209471, 46808, 28841, 180606, 186909,
    68617, 293608, 14897, 169935, 112793, 17302, 281703, 190556, 16200, 74063, 152993, 102342,
    5641, 340108, 127689, 278257, 251657, 323682, 338598, 172888, 348367, 203135, 275690, 347949,
    338937, 247772, 8588, 347992, 322409, 289474, 91269]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [66867, 114813, 37549, 241177, 93959, 78912, 9987, 69689, 161378, 340018, 163758, 125599,
    188223, 100788, 61577, 235448, 199498, 277863, 136224, 123075, 220377, 199532, 268208, 38127,
    26979, 129951, 151013, 222179, 288332, 53980, 115786, 46119, 128726, 147217, 70815, 64916,
    150628, 266494, 111363, 2190, 95800, 152398, 116909, 112793, 311160, 205952, 304825, 131228,
    17302, 132420, 290038, 14633, 281703, 140952, 304978, 302574, 340108, 159574, 140578, 251657,
    256758, 338598, 346108, 338663, 346121, 172888, 348368, 348367, 187020, 322409, 76992, 174418,
    174460, 246386, 174665]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [267824, 114813, 37549, 66907, 291314, 34523, 42529, 9987, 267994, 235412, 161378, 27250,
    163758, 103185, 38909, 253589, 199498, 28349, 330896, 27447, 212, 61577, 12235, 128748,
    123075, 176831, 303880, 151013, 66991, 125777, 108392, 125491, 115786, 1379, 70505, 150881,
    222179, 180606, 168887, 112792, 311160, 54632, 4517, 181070, 65671, 17303, 312766, 88092,
    256758, 338598, 346108, 346121, 348096, 155938, 76992, 328927, 345622, 91269]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [267824, 160684, 48124, 52703, 301746, 66907, 27250, 26879, 291314, 291475, 208, 49297, 235412,
    161378, 387, 39066, 401, 94110, 253589, 303843, 68991, 69821, 100788, 123075, 34927, 235448,
    64487, 125491, 115786, 128748, 108392, 71680, 3012, 267994, 103185, 294047, 129951, 49606,
    150902, 125777, 37888, 222604, 209471, 28841, 180606, 168887, 186909, 237059, 169719, 344285,
    109699, 95800, 82248, 169935, 112792, 4173, 164597, 68452, 65671, 190556, 139547, 251657,
    338598, 348096, 22056, 348367, 301154, 120783, 348123, 322409, 348014, 339419, 91269]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [267824, 114813, 111282, 160684, 9987, 157732, 63084, 48174, 43564, 43580, 66907, 78947, 10235,
    150265, 52703, 78834, 161378, 123075, 312795, 272006, 252744, 148642, 94291, 142037, 27110,
    267994, 312123, 26735, 291314, 94346, 115402, 49297, 208522, 26856, 163758, 34927, 253589,
    11236, 303843, 235412, 291475, 10153, 27250, 308886, 39306, 103176, 34977, 293986, 226454,
    212, 10468, 79614, 199456, 61577, 320573, 312142, 49448, 330896, 272238, 303880, 104295,
    112285, 28390, 125491, 38909, 103185, 80511, 28349, 124922, 150910, 282177, 158241, 49606,
    68520, 66991, 112335, 128748, 236159, 108392, 72906, 48347, 100910, 70505, 79976, 49962,
    81171, 116202, 101159, 286946, 71680, 68663, 62219, 344285, 116308, 82125, 293508, 321363,
    200258, 54632, 236887, 67539, 31544, 151916, 170093, 312166, 139028, 95457, 266580, 12235,
    1379, 125645, 115869, 128726, 140016, 147409, 150881, 125777, 158129, 5303, 12066, 222179,
    112645, 96293, 222600, 180606, 168887, 82881, 294289, 116275, 201032, 331632, 311129, 198572,
    343399, 3012, 84411, 304715, 44879, 293482, 73273, 218261, 131706, 83225, 190085, 196617,
    244042, 42831, 304781, 40858, 250658, 112792, 340659, 97923, 164597, 243892, 259405, 310487,
    30071, 229552, 117818, 206024, 170945, 181070, 200512, 55204, 168640, 295044, 221113, 167243,
    294893, 85191, 188383, 312230, 85260, 131279, 143627, 317617, 144408, 137551, 331698, 55446,
    348393, 309805, 154097, 320929, 88356, 348406, 338598, 195957, 346121, 312499, 289077, 169002,
    192077, 348430, 7761, 33073, 348443, 22056, 292672, 231641, 59056, 348459, 306867, 318474,
    173505, 348466, 318494, 120438, 293368, 155938, 318691, 307403, 156294, 318782, 91269, 318825]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [69612, 29, 93921, 48124, 301746, 79925, 103104, 43725, 168452, 68991, 387, 235265, 26834,
    53937, 288036, 107008, 123230, 80445, 28841, 82208, 101392, 169732, 189857, 181463, 280505,
    17303, 206127, 139547, 227343, 253337, 318586, 307477]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [69612, 29, 42529, 104061, 127251, 42759, 70320, 27447, 43725, 27849, 26834, 180210, 107008,
    303811, 53937, 70569, 312766, 235265, 63964, 176831, 300363, 28407, 71003, 176949, 101392,
    311160, 189857, 181463, 15462, 17303, 16007, 206127, 256758, 227343, 318586]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [29, 93938, 93921, 42529, 104061, 301746, 157843, 112116, 27447, 107139, 157886, 43725, 300257,
    107008, 502, 26834, 180210, 303811, 64572, 1277, 70569, 176949, 312766, 235265, 63964, 176831,
    300363, 30712, 95141, 28407, 308944, 29664, 73495, 82668, 116979, 244090, 55155, 260307,
    304523, 229989, 227343, 203581, 307264]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [93938, 93921, 48124, 157886, 301746, 107008, 208641, 125529, 100917, 317527, 301772, 27443,
    180210, 300257, 107139, 26834, 176831, 303811, 64572, 1277, 1610, 70569, 48964, 272039, 70835,
    288036, 28179, 293031, 28407, 308944, 72963, 199903, 101392, 242155, 189857, 181463, 144192,
    3451, 200587, 189908, 206127, 227343, 253337, 348495, 320979, 173624, 203581]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [267824, 29, 114813, 48458, 160684, 48124, 157732, 301746, 157767, 38776, 66907, 123075, 52703,
    26834, 94291, 79024, 64527, 409, 252744, 101048, 27110, 94437, 94466, 26879, 148642, 68991,
    447, 34925, 79048, 387, 291314, 69821, 303843, 291475, 38879, 210924, 185735, 43655, 301772,
    70353, 49297, 312142, 49448, 80273, 320147, 308886, 64572, 43954, 27085, 175770, 46083,
    115890, 208522, 208, 267994, 27250, 294047, 150910, 79151, 28080, 49606, 112298, 12816,
    348504, 108392, 28841, 70754, 272081, 290976, 115869, 270038, 1454, 101087, 288036, 293031,
    52894, 49633, 29293, 205700, 35261, 198159, 61724, 80400, 272347, 112335, 125777, 209471,
    71657, 67135, 294201, 180606, 168887, 186909, 14864, 82125, 17773, 293508, 343399, 101392,
    169732, 226808, 82248, 30069, 301948, 170093, 131155, 227968, 95457, 11684, 1379, 34852,
    140016, 70505, 300283, 150881, 124922, 193464, 163895, 150766, 48620, 63315, 71013, 267670,
    80445, 79976, 49962, 222604, 178831, 200112, 29568, 123569, 291637, 45477, 188320, 71680,
    82881, 294289, 218219, 321162, 48964, 237059, 169719, 48296, 82208, 322313, 321363, 304423,
    348524, 294783, 125891, 317683, 250658, 338152, 84701, 179515, 273408, 259401, 130871, 310487,
    181463, 229552, 117818, 30129, 139518, 321309, 41133, 55204, 201333, 67539, 31544, 151890,
    190220, 221113, 294893, 139134, 15708, 189908, 282242, 348541, 244275, 319515, 319532, 85191,
    312230, 171087, 171098, 144408, 226703, 190556, 132636, 191800, 224775, 320929, 347882,
    338598, 231278, 275233, 21379, 318335, 289083, 192077, 348430, 313804, 348096, 231641, 348549,
    155938, 234428, 318691, 234500, 195143, 348561, 91269]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [69612, 195213, 293635, 43564, 44721, 69373, 150303, 64466, 208641, 103104, 205414, 94110,
    157783, 226454, 108903, 290847, 48831, 64557, 79925, 44025, 104433, 111855, 39539, 163887,
    299083, 64916, 280899, 12873, 322227, 199903, 42831, 347851, 248231, 165876, 270189, 15457,
    179939, 348581, 338467, 322409, 207540]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69612, 93921, 48174, 43564, 252720, 208641, 64466, 43580, 103104, 94110, 226454, 142037,
    253589, 79925, 68520, 108903, 317617, 44025, 282177, 168452, 111855, 158111, 64916, 266551,
    12873, 159026, 116275, 116308, 199903, 42831, 248231, 348092, 338467, 195957, 322409, 281484,
    121237]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [93938, 93921, 44721, 9987, 43564, 48174, 43580, 300257, 35177, 208641, 157886, 205414, 161378,
    115402, 142037, 199456, 226454, 26856, 308867, 103185, 1277, 68520, 320650, 199903, 253589,
    303880, 272039, 282177, 95130, 95244, 158111, 163879, 28407, 2689, 72906, 116283, 116308,
    137377, 179939, 317617, 137551, 154097, 161113, 195957, 203581, 321260, 121237]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [69612, 93921, 293635, 195213, 44721, 300257, 208641, 205414, 103104, 142037, 157886, 109389,
    43580, 253589, 308867, 68520, 64916, 290847, 103185, 64557, 100910, 104433, 45286, 95130,
    95244, 229057, 111855, 158111, 39539, 163879, 71106, 12873, 320650, 321999, 2689, 116283,
    322227, 236518, 199903, 42831, 248231, 18009, 144296, 179939, 154097, 161113, 253661, 322409]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,4,4) (0,-1,0) (1,0,1) R01.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (0,4,4) (0,-1,0) (1,0,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo8.R01.NegY
