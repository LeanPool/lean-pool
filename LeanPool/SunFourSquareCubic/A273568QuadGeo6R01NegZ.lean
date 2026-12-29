/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R01Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R01.NegZ
/-- Packed bitset 0 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask0 : Nat := sunMask% [
  "g12/9999bdffffffbfbbbbdb9ffbffffff99b9b9ddddfd9999bffdddfd99d9b9999fb9ffffffddddfd9bb9",
  "ffb99fb99d9fb9f999b999f9bg121/9ff9bg13/bbbfbbffffffdb9d99ffbbbb99b9f9ddddddf99b9ffffff",
  "f9d9dd9999ffdg12/b99ddfb999999d9fd99999b99ff99g121/9dfff9ffffff9df9bb9d9d99bfbbbbdfbd9",
  "9bfbbbb9db999ddddddbfbfbffd999dddddddg12/ddddffdddddffdddddbd9f999df9b99f99bf9ff9b9fff",
  "fffbbbbbbf9bdb9bbbbbbdbbd99ffbbbbb9bd99ddfddd99b99ff9b999d9f999g12/ddfdfd99b9fbffffff9",
  "fbf9b99b9bb99b9bffbfbbfffffffbbbbbffffffffbbbbfffbfbfbffbbfbbbbbg19/bbfbbfbbbfbg19/bbb",
  "bffbfbfbffbbbbffffffffdf9bbffffffff999bf99d9bfbbbbbfb9d9bfffffffdb99bfddfdff99b9ffbbbf",
  "ffbbbbbff9f9bfffffffdddfff999dbfbb99bfd9f9ffffffff9f99fddfdfdffffffdffddd99fd9dbbfbbfd",
  "bfd9dffffff99fb9dddfdfd9ff99ff9ff9d99f99d99ff9fffffffddfdfd9df9dfb9f99d9dffddb9f9bfddf",
  "ddfddg10/9d9fbf9f9fbfbfbfbfdfffbfbfffbffdbfbfffffffdf9fbffd9fbf9d9fbf9d9fbg13/9f9fffbd",
  "9fffdddfff9d9fbf9d9fffddfdfdffffffddfffdddfdddg19/dfdddddffddddfddffdfdddfdfddfddffddf",
  "fffffddfffdddfddffdfdddddffdfddfdfdfdfddg122/9f9b9fffffffddddfff9d99fbbbbbfb9d99ffbbbf",
  "f9bdb9fddfddfbbbbffbbbbbf9f999f9bf9dffffffffddfdfb99dbf99f99fffffff999b9f999fffdfdfdff",
  "fffffd9999f99d99fbbbbbfb9db9fffbbbf9b999fdddddf999bff99999f9999ff99f99fffffffddffdf999",
  "dbfffffffdbf99f99db9f9999g241/dff9bfffffff99f99fbbffbfbbfbbfdffd9fbffbbf99f99fddffdf99",
  "fb9ff9f99f9df99fd9g10/dffdff99f9dfb9f99fffffff99f9bfb9f9bfbbffbfffffffd999fd999d9dbbbb",
  "ffdf9d9dbfbbbf99b99fddddfdb999ffffffff99d99dd9bf9dg12/b999dfb9999dfd9f9d9999bdffffff99",
  "fdffffffffbfbfff999dffbbbfffdfbdffffffff99bdffffffff999ffff99fff999dff9f9fffffffffdddd",
  "ff999fffbf9fffdddfff9b9dff9b9fff99ffb9ffffff999f99999f99bbbfbbfb9f9dbfbfbbb9bf99dfdfdd",
  "bfffbff99f9999bf9b999f99ffffffdfdfff999fdbb99f99fdff99999fb999ffdg121/99f9b9ffffff9999",
  "99999d9dbbbbbbfbbfbbbfbbff9db9b9fddddd9f999ff99999999999d99f99ffffffddfdfd9999fbb99999",
  "dd9f99ffffff99b99g121/99ffbfffffff999f9f999fffbbbfbfdb9f9fbfbfbf99bf9fdddfdf999fbff99f",
  "dff99f9f9b9f9ffffffffddfff999fdff99f9f9d9fff9f9fbfdb9f9f99f9f9ffffff999bdf999dddfbbbff",
  "db9ddfbfbbfb9db9d9dddddd9999dfff9dd99999f9999fd9g12/999ddbf999d9ffffff9999f999f9ffddff",
  "fdffffffdddfddddddddffffffdfffddg12/dddddddddddffddffddddddddddfdfffffffddddfdfffffffd",
  "fddddddfdddddffddddddfd9ffb9fffffff99f9d9f9f99bbbfbbffbfbbffbfbb99bf99dddfdd999f9fff9f",
  "99bbbfbf999f9dffffffdddffd999ffbbbbfbb9ddf99f99fb9999f9g13/9d9999bfbfbbfbbfbbdb9f99bfb",
  "fbf99b99bddddddfffffff999999f9999999f99ffffffdddffdffffffbbbbbf9d9fffbbbffb99999fd9f9f",
  "fffffffddddff999dffbbbbffdf9dffffbbff99b9ffddddg14/9f99ff9f9g15/ddfdffb999ff9d9fff9999",
  "fffffffff9fbb9ffffffbbbbbbb99f9fbbbbbbffffffbfbbbb99bb99ddffdddfdfdff9bb99999f99999ff9",
  "ffffffdddffd999bdbb9db999d9f99999ffb999f9f"]

/-- Packed bitset 1 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask1 : Nat := sunMask% [
  "g14/dg27/dffffbffffffffdfbfffffffdg31/dffbfffffbffffbfdfffbg125/bg17/bg17/bg51/dffffff",
  "fbfffdfffffffbfffffbg143/dg11/dg11/ddg14/dfdffffffdg20/dfdfffffddg14/dfffdfffbg11/bfff",
  "ffbbfffffbg10/bfffffffdffffdg16/9dg12/dg21/9bffffffdfffbg17/bg19/bfffbg31/bg39/bg12/bg",
  "10/9fffff9bg23/bg10/bg17/dg29/9g11/dffffffdg10/dg18/dg10/ddg16/dfffffddg34/dg11/dg17/b",
  "fffffffbg11/bfffbg29/bfbg35/bfffbg12/dg16/dg23/ddfffffdg10/dfffffdg23/dfffffddg11/dg14",
  "0/dfffffdg29/dg74/dffffffffdffffffffbfffffbg26/dfffffdg29/dg14/bfffffbg370/bg17/9g11/d",
  "g35/9g29/9fffffdg133/dffffdg10/bfffdf9fbfffffffdfddbfffbfffffddffffffbfffbfffff9f9fff9",
  "g21/dfdfffdffdffff9fbfffbdbg365/9g13/dfffffdg11/dfffbfffbfdfffffdfdfffbg43/dfffffdfffb",
  "fffbfdfdg19/dfffffdg13/bfffff9ffff9dffffdbfffdg13/dg21/dfffffd9ffffffbffff9bg27/dg25/d",
  "ffffdffffdg11/dddg11/dg21/dffffffddfffdg15/dg27/dfffffdfffffffdfffffffffbfffff9fdg17/d",
  "g41/dffffffffbfffffbffdffdg10/dbfffffdffffffffdf9g35/bg43/bg41/bg58/9g14/dffffffffbg11",
  "/bg11/dg20/dg17/dfffffdff9ffdg11/dfff"]

/-- Packed bitset 2 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask2 : Nat := sunMask% [
  "g47/bffffffffdg41/dffbfffffbg224/dg209/dg29/dg23/dfffdg22/bfffffbg54/dg22/bffffffdg41/",
  "bg88/bg17/bg101/dg287/dg47/dg11/dg140/dg110/dffffffffdffffffffbfffffbg26/dfffffdg29/dg",
  "14/bfffffbg606/dffffdg18/bg11/bg64/dffffffbffffdbg365/9g13/dg17/dg65/dfffffffffbfffffd",
  "fdg45/bfffffdfffffbg53/bfffffbg53/dffffdg30/dg29/dg19/dg33/dfffffffdg35/dg171/bg124/bg",
  "11/bg11/dg20/dg17/dfffffdff9g14/dfff"]

/-- Packed bitset 3 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask3 : Nat := sunMask% [
  "g14/dg32/bg50/dffbfffffbffffbfdfffbg213/dg11/dg227/dffffffffdg14/dfffdfffbg17/bbg16/bf",
  "ffffffdg35/dg21/bbffffffdfffbg41/bg71/bg12/bg16/bbg23/bg10/bg47/bg18/dg29/dg209/dg47/d",
  "g47/dg11/dg140/dfffffdg583/bg17/bg77/bg139/dffffdg16/bg12/dffffbg23/bg36/dffffbfbffffd",
  "bg527/bfffffdfffffbg17/dg35/bfffffbg53/dffffdg18/dg11/dg29/dg370/bg35/bg59/bg18/"]

/-- Packed bitset 4 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask4 : Nat := sunMask% [
  "g47/bg53/bfffffbg224/dg209/dffffffffdg20/dffffffffdg14/dg26/bg47/dg12/dg22/bffffffdg41",
  "/bg208/dg41/dg96/bg11/bg88/dg41/dg53/dg11/dg269/bfffffbg77/bfffffbg606/dffffdg18/bg11/",
  "bg10/dg53/dg11/dbg521/bfffff9ffffbdfffffbg46/bg11/bbg53/dffffdg17/dg12/dg77/dfffffdg17",
  "/bg25/dg50/bfffffbg23/dg191/9g23/bg23/dg38/dfffffdff9g18/"]

/-- Packed bitset 5 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask5 : Nat := sunMask% [
  "g42/dffffbg50/dffbfffffbffffffdg217/dg11/dg182/dg14/dg38/dg14/dfffdg22/bg24/dg35/dg22/",
  "bffffffdg41/bg88/bg17/bg101/dg29/dg11/dg197/dg41/dfffffdg47/dg11/dg146/dg819/dffffdg14",
  "/dfffbfffffffdffdbg10/dg44/dffffffffdffffffbffffdbg521/bfffff9ffff9dffffdbg17/dg28/9ff",
  "ffffbffff9bg53/dffffdg18/dg11/dg28/dg78/bg292/9g14/dffffffffbg11/bg11/dg38/dfffffdff9f",
  "fdg15/"]

/-- Packed bitset 6 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask6 : Nat := sunMask% [
  "g42/bffffbdfffffffdg41/dffbg10/bb9fffbg121/9fffbg17/bfffffffdfffdg10/bffdg23/9fdg17/df",
  "dffffbbfffdfdf9ffbbf9ffb9g183/dg38/dg14/dfffdfffb9fffffffffbfbffffbbffffffdfffddg12/df",
  "ffffffff9g25/dffffddffbfbg10/9bffffffdfffbg113/bg21/dbffffff9g11/dg10/bg12/bg15/dfdg15",
  "/dbg10/df9g13/dffffdg11/dg12/dffffdffffffbffbg38/dffffdbffbg14/bffbffdg130/dg11/dffffd",
  "g25/dffffdg18/dffffdg11/dg11/dffffffdffffdg131/dffffffffdfdfffdfdfffffffffdffdg17/dg22",
  "/ddg11/dg10/ddg393/bg29/bg11/bg35/bg17/bfffffbffffffbfffffffffdbffffdf9fffffffffdfdg10",
  "/bg30/dg15/dbdffffbbfffff9ffffbg80/dg35/dg11/9fffbdg14/df9fffffffffdfddffffffbfffffdff",
  "ffdffffffffdf9fffffff9fffddffffffdfffff9fdfdfffffdfffff9f9ffffd9fffdg496/bg26/bffbfbdf",
  "fffdbffbg14/dffffdg12/9ffffbfffbfdffffff9ffbf9bffbffdffffdffffffffdfdfffffdg25/dffffdf",
  "fffdg13/dfdfdfffffffdffffdg10/ddffdfdffffffddfffdg135/dbfdg14/dffdg26/dbg13/dg11/dg14/",
  "dfffffffffbfdbg44/bffbg78/bbfffffffffbfbg45/bg36/bbffffbffffffbffffbf"]

/-- Packed bitset 7 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask7 : Nat := sunMask% [
  "g42/bffffbdfffffffdg41/dffbg10/bfdfffbg121/bfffbg17/bg22/bg53/bbfffdfffbffbbfbffbbg222",
  "/dg14/dfffdfffbg10/bffffffbbg24/dfffffffffbg25/dffffdfffbg12/bbg10/bg135/dfffffffbg22/",
  "bg12/bg34/bg10/dfbg13/dffffdg29/dffffffbffbg38/dffffdg24/dg130/dg47/dg47/dg11/dg131/df",
  "fffffffdfffffdg32/dg35/dg11/dg393/bg29/bg11/bg35/bg23/bg16/dbffffdfbg76/bbfffffbffffbg",
  "80/dg47/dffffdg16/bg25/dg15/bg19/dg21/bffffffdbg500/bg26/bg14/bg41/bffffffffbffbffbffb",
  "fffffffdffffffffdg33/dffffdg18/dfdfffffffffdffffdg14/dfffffffffdg369/bbfffffffffbg47/b",
  "g36/bbffffbg13/"]

/-- Packed bitset 8 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask8 : Nat := sunMask% [
  "g42/bffffbdfffffffdg41/dffbg10/bf9g147/bg77/bfffffffbfffbfbfffbg237/dffffffff9g16/bg25",
  "/dg57/bbg10/bg225/dg15/dg41/bg47/bg17/bfffffdg130/dg848/dg85/bfffffbg133/9ffffdg16/bg2",
  "5/dffffdg10/bg25/bg23/bg605/dffffdffffffffdg33/dffffdg50/dg380/bg94/bbffffbg11/bf"]

/-- Packed bitset 9 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask9 : Nat := sunMask% [
  "g42/bffffbg50/dffbg12/dg125/9g47/dg23/bg19/dg11/dfff9fffff9g187/dg38/dg14/dfffdg22/bg1",
  "1/dg12/dg35/dg29/dg199/dg17/dg11/dg15/dg83/dg29/dg130/dg47/dg18/dg35/dffffdg131/dg14/d",
  "g32/dg47/dg518/dg71/dg147/dffffdg14/dg11/dffdg12/dg23/bg11/dfffffffdg15/9ffffdbg527/bf",
  "fffbdffffdbg17/dg28/dffffff9ffff9bg10/dg42/dffffdg30/dg28/dg371/bg95/bg18/"]

/-- Packed bitset 10 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask10 : Nat := sunMask% [
  "g42/bffffbdg49/dffbg246/bg247/dfffdffff9g42/dg265/dg45/dg89/bg17/bg136/dg47/dg818/dg20",
  "7/dffffdg14/dg21/bfffffdffffdg599/dg66/dffffdg42/dffffdg50/dg380/bg95/bg18/"]

/-- Packed bitset 11 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask11 : Nat := sunMask% [
  "g42/9ffffbfffffffdfffffddfffffffffbbfffbg13/bfffffdbffbfffffbf9fffbddg144/bg11/dfffffb",
  "fffdffffddddffdg18/bbg17/99fffffbfffffffff99fffd9g163/bffbfffffdfddg10/ddg23/dg11/dffd",
  "fffffbffffffff9g50/dg36/dg23/dfffffdg41/bg35/bg52/bg14/bfffffbffbffdg23/bg20/bffffffff",
  "dfffff9ffbg25/dfffdg13/dg15/dg11/dg13/dg23/dg29/dg28/bfbfffffffffbg19/bffffdbfffbfbfff",
  "9g24/dbfffffffffddffffddfffffdfffdg13/dg27/dddg41/dfffffffffdffffffdffffdg146/9fffffbg",
  "11/bg17/bfffffbg23/dg29/9g22/bfffffbbffbg11/bg14/bffffbbg28/bbffbg11/bfbfffbg386/9ffff",
  "fbg15/dffffffddffffdg10/bg25/9ffffdbg40/bbg21/bg13/bfffffbfffbbbg22/bbg15/bfffffbfbfff",
  "fdfffdg13/d9fffbfbfffffdffdbg11/dg12/dbfffbfbfffdffffdg14/9ffffdbffdg12/bg504/bg16/bff",
  "fff9ffff9dffffd9g17/dbfff9g13/bfffffffff9ffffff9bfff9bffffffdfffdg42/ddfffddffffffdg10",
  "/dg11/ddg11/dfffdg11/dfffffffbfffbg14/9fffbbbffbg12/9ffff9ddfffffdffffffbfffbbbfff9bff",
  "fdffffffddfffff99ffbffbffbfffffbfbfffddd9g23/bffffbbffbfffffdg11/bfffffdfffffffdbg23/d",
  "g11/bg10/bfffbg25/ddffffbg12/bg29/bg22/dffffffbg10/9g15/9g13/bdfffbffffbg18/dffffddfff",
  "fffbbfffbbffffbbfff9ffffffdfdffffb9ffbffdff9g12/9fbfff"]

/-- Packed bitset 12 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask12 : Nat := sunMask% [
  "g55/dfffffddg28/bfffffdfffbfffffffdffffddg233/dg334/dg29/dg41/bg347/bg11/bg29/bg54/dff",
  "fdg13/dg27/dfdg51/dg11/dg146/dg118/bfffffbfffbg31/bg29/bg15/bfbfffbg421/dg41/dg166/bg4",
  "1/bg47/bg521/bfffff9ffffbdfffffbg46/bg11/bbg53/dffffdg47/dg11/dg26/dg21/9fffffddfffffd",
  "g10/bbfffffbg18/dg52/bfffbg17/bfffffdfffffffdg47/bfffbg25/dfffffbg99/9g13/bdffffffffbg",
  "23/dg19/bg18/dfffffdff9g18/"]

/-- Packed bitset 13 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask13 : Nat := sunMask% [
  "g42/9ffffbg50/bffbfffffbffffffdg145/bg17/bg53/9fffffbg203/dg38/dg14/dg87/dg23/dfffffdg",
  "41/bg35/bg52/bg14/bfffffbffbg26/bg35/9g272/dg41/ddg52/dffffffdffffdg146/dg599/bfffffbg",
  "65/bfffffbg146/dg14/9fffbfbffffffffdbg11/dg13/bfffbfbg23/9fffffbffdg534/bfffff9ffff9df",
  "fffdbg17/dg28/9ffffff9ffff9g54/dffffdg18/dg11/dg28/dg30/bg17/bg23/bfffffbg67/bfffffbff",
  "bfffffdg11/bfffffdffffffffbg35/bg59/bg29/bg56/9g14/dffffffffbg23/dg38/9fffffdff9g14/bf",
  "ff"]

/-- Packed bitset 14 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask14 : Nat := sunMask% [
  "g55/dg17/bg17/bfffffdfffbfffffffdffffddg171/dfffffdg19/bg17/bg17/dfffdg360/dg391/bg41/",
  "bg56/dg41/ddg52/dg11/dg265/bfffffbbg14/bg19/bg29/bbg14/bg392/bfffffbg39/bg25/bg46/bbg4",
  "5/bbbg22/bbg21/bfbg27/bg41/bfbg23/9g21/bg527/dfffffdffffdg47/9g11/9bg53/dffffdg47/dg11",
  "/dfffffffbg18/9g21/dfffffddfffffdg10/bbbffffbg18/9g16/bffffdd9g28/bg27/dg55/bfffbg74/b",
  "g40/dg15/9g13/bdg32/dfffffffbg11/bg12/dfffff9fffffdff9g14/bfff"]

/-- Packed bitset 15 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask15 : Nat := sunMask% [
  "g73/bg17/bfffffdfffbg12/ddg197/bg400/dg77/bg67/bfffffbfffffdg44/bffffffffdfffffbffbg16",
  "8/bfbg34/dffffbfbfff9g24/dg16/ddfffffffffdg41/ddg52/dg758/bfffffbg65/bg46/bbg45/bbbg22",
  "/bbg28/dg17/d9fffbfbg21/dg12/dffffbfbfffdg19/9ffffdg544/dffff9dffffdg18/dg28/9g19/dfff",
  "dg42/ddfffdg18/dg24/dfffdg19/bfffbg14/dg21/dffffbfffffffdg10/bbffff9bfffdfffffffdfffff",
  "bdffbfffffbfffffbffffffdddg38/dg17/dg91/bg12/bg29/bg56/9g13/bdfffbg28/dfffffffbffffbbf",
  "fffbbfff9ffffffffdfffff9ffbffdff9g14/bfff"]

/-- Packed bitset 16 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask16 : Nat := sunMask% [
  "g24/bffffbffdg40/9fffdg12/9bfffffddff9fd9ff9fdfffdddg144/bfffffffffdfffffffbfffdbbfffd",
  "ddffffdbg16/bg16/bf9ffffbg10/ddffffdg125/9dfffdg14/bffbbffffbffffffbfbffb9fbff9dg12/d9",
  "g22/ddg14/dffbfffddfffddf9ffffffffbg13/bfffbfbfffffffffdg12/ddg39/dd9fffbg12/ddffffddf",
  "ffffbg41/bbg28/bg23/bffffffbg16/dg17/bbffbfbfffbffdg11/bffbffffffffbg20/bfffffffddffff",
  "99ffbfffffffddg15/ddg17/bffffbbffffdg12/bffffdg12/9g11/9g11/dffffbdg11/dg10/dg126/dfff",
  "dg41/dddfffdg19/dfffdg12/ddg11/dfffffdfffdfdg743/b9ffffbffffffdg10/bbfffffdg22/9g17/99",
  "ffff9dffffdg17/9g17/b9ffffbg16/bbbg10/dffffff9g27/bb9fffffdffffdg16/9dfff9g14/9ffbbfff",
  "fbffdffdbffffbbfbff9dffffdfffffffdbg10/dfff9g14/9ffffdfff9ffffffddfffdddg484/99fff9g14",
  "/9ffffbffffffdfffbfbffb9fbff9ddfffd9dg17/9g16/999ffffddff9g11/dddffffddfffdg14/dffffff",
  "fffdffffdg12/dddffdg19/dg11/dg11/dfffdfddffddffffdg11/bg17/bbbfffbg11/bbffffbg25/bg16/",
  "bbfffbfbfffbfffffbg32/bffffbfffbdffffdffbfffdbbffbg37/dfffdfffffffbfffffdbfffffffffdfb",
  "g22/bbfffbbg12/bfffbbbg59/bg20/9g13/b9fffbffffbffffffbfbffbbbbffbfdfffdfffffff9bg10/9f",
  "ff9fffffffddffdbf9ffbf9dff9ffbg10/dbfff"]

/-- Packed bitset 17 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask17 : Nat := sunMask% [
  "g98/dffbff9ffbffffffdg145/bg17/bfffdfffffdg43/dg21/dg130/dg41/dg14/dg38/dg14/dg38/dg12",
  "/dg46/bg18/dg145/bg26/bg44/dffbffffffffdg260/dg41/ddg28/dg782/9g71/dg147/dffffdg14/9g1",
  "1/dffdbg10/ddffffdffffffffbg29/dg543/bffffb9ffff9dffffdbg46/9g18/dffffdg42/dffffdg108/",
  "bg97/bg14/dg80/bg23/bg17/bg86/bg56/bg32/bfffffbffbg15/"]

/-- Packed bitset 18 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask18 : Nat := sunMask% [
  "g98/dffbg378/dffffdg17/bg12/bffffbbg19/dg23/dg29/dffffffffbg42/dg41/dffffbg12/dg217/df",
  "ffffdg27/dg89/bg154/dg42/dg811/dg11/dg207/9ffff9g14/dffbg12/bffffbbfffffdffffdg23/dg14",
  "/dffffffffbffffffdg544/dg66/dffffdg24/dg17/dffffdg50/dffdg221/dg72/bg82/bg30/bffffbg48",
  "/bffffbfffffbg18/"]

/-- Packed bitset 19 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask19 : Nat := sunMask% [
  "g73/bg17/bfffffdfffbffbffbffffffddg365/dfffdg35/bg19/dg39/dg14/dg51/ddg41/dg22/ddfffff",
  "bg71/bg30/bg35/bg11/dg44/bg14/bg272/dg42/dg811/bg100/bg17/bbg70/bbg32/dg14/9fffbffffff",
  "fdffdg12/dffffdfffffffdg30/9ffffdfffdg539/bdfffffdffffdg37/bfffffffff9g19/dfffdg42/ddf",
  "ffdg31/dg11/dfffdg23/bg18/bg48/bg17/bfffbfffffbfffffbg47/dg103/bbg17/bg65/bg20/9g13/bd",
  "fffbg24/dfffdfffffff9g11/bfff9fffffffdffffff9ffbfddff9ffbg10/dbfff"]

/-- Packed bitset 20 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask20 : Nat := sunMask% [
  "g32/dg44/dg13/bffffffdffbffdff9g377/dg30/bffffbdg73/dg220/bg41/bg66/dffffbg273/dg853/b",
  "dg11/dg58/bfffffbg41/bg22/bg48/bg33/9g14/dg11/dfffbffffbbg49/dffffffffbg518/dg11/dffff",
  "ffffb9g48/bdffffffffbg23/dg98/dffdg221/dg49/bg22/bg82/bg13/bg22/bg18/bg15/bg17/bfbfffb",
  "g18/"]

/-- Packed bitset 21 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask21 : Nat := sunMask% [
  "1fff4f1fff001fcf4g11/eeffffff3fef221fcf801fcf003fcf4fffef8cg16/c83fcf06ffdf111fcf82fff",
  "fffffcf0fffcfc87f6f72ffff327f6f7fff6f32fffffe7f7f7fffefba7f6fb27f6f327f6f7fff6fb6fffff",
  "fff6f33ffffba7f6f367f6f327f6f327f6f727f6f3fffffffff5f511ffff1ffffff3f5f31dffffd5f5f5ff",
  "f7f331f5ff15f5ff57f5fffff5f95ffffffff7ff1dfffdd3f7f155fdf75bf7f331fdf1f1fff1fffdf991fc",
  "f40ffff221fcf4f1fcf00ffffccffffffbfffaeffffff1fcf0f3fcf5fffcf84ffffffffcf089fff883fcf0",
  "c1fef201fcf821fcf0f1fcf8fffcf985f4fc89fff195f4f4f1f5f08dfffccffefef3f6f2a1f4f083f6f083",
  "fff4fff4fccffffffff4f0fffffff3f5f4e1f4f885f4f4e3fff2aff4f0fffcf989fcf589fff089f4f5f9f5",
  "f3fdfffccff5f4fff6f2affffff9f4f0fffffffff4f8effffffff6f2a9fff88bf6f2fdf4f489fcf8a9f4f0",
  "8df4f4fffdf999fdfd93fff117f7fff9fdf99ffffddff5f5fff7f339f5f513f7f33bf5f5fffdfdffffffff",
  "f5f119fff99bfffffdf5f11ffffff1f5f115f7f1fffdf99ff4f4f1fff0fff4f4f1f6f0fdfffcf5fff4ffff",
  "fff1f5f0f1f4f0f3f4fffff6fafffffffff4f0f9fff9f3f4f0f3f4f2f1fff0f1f4f1f9fcfffffffff5f4f4",
  "f5fff0f1f4fff1f4f0fffffef5f4f4f3f6f2f3f6f3f5f4fff7f4f4fff4fcfffffffff5fff9fff8f3f4f0f1",
  "f4f8f1fff3f1f5f1f3f7f2fffcf8f9fcfdf9fff9f9fcfdfffffffdfffdfdfcfdfbfffbf9fef9f9fcfffbfc",
  "fdfffcf9fffffffffdfff9fff9fbfcf9f9fcf9fbfffbfdfdfdf9fdf9fffcfbf3f5f443fff261f4f4f5f4f4",
  "4dfffccffffff3f7f371f4f0fdf4f44bf4f4fff6fa6ffffffff4f0e9fff9dbf4f0c1f4f041f4f0f7f4ff4f",
  "fcf8fffcf8c9fcfc89fff889fdfcfffcf8fdfffcfdfcfcfbfefaa9fcf889fef88bfefefffefecffffffffc",
  "f88ffffffbfcf8cffcf8fbfffbbdfcfcc9fcf9fffdfcc9fcfec1ffff59fcfff3f4f04dfffccffff6f3f6f6",
  "65f4f653f6f263f4f4fff4fa4ffffffffcf8c9ffffc3fff04bf6f269f4f871f4fff1fff0g13/bfffaa3f7f",
  "6f3f6f22ffffeeff6f6f3f6f323f6f223f6f62ff6fffff6fa6ffffffff6f66bfffbb3f6f26ffffff3f6f23",
  "3f6f2f3f6f2fffefaeff4ff0ffff10ff4f5fff4f10fffffcff5f5fffffffff5f12ff4f30ff4f5fff4f94ff",
  "ffffff4f10ffffb8ff5f15ffcf98ff4fffff4f10ff5f1fffcffc3f4f403ffff21fffff3f4f80dfffdc5f4f",
  "4fffff22ffffff1f4f017f4f4fff4f84ffffffff4f449fff8a3f4f049fcf881f4f029f5f041f5f5fffcff8",
  "1f5f451fff0f1f4fcf1f4f00dfffcfdfcfcf7f6f223fcf001f4f00bf6f6g15/6ff2bfff993fff041fcf001",
  "f4f821f4f001fff0fffcf88bf4f40bfff11ff4g13/ccff4f4fffffffbf4f08bf5f13g20/4f08ffff99bf4f",
  "24bf4f82ff6f22bfff11bfcf8fffff881fffc8ffff6e9fff4f1fff08dfffcc5fff6fbfffabffffff1fff0a",
  "3fff6fffff8cg10/0c9fff88ffffff3fff2e1fff0affff4c5fff4fffff889fdfd9g12/1fcf00dfffccffff",
  "ffbfffa21fcf001f4f003f6f6fff4f84ffffffff4f04bfff887fff441f4f041f4f023f4ff81f4f0fffefc8",
  "5ffff49g11/1ffff0fffffeffffff3ffff21g10/0bg10/4g11/09ffff93ffffc3ffff01ffff21ffff01g10",
  "/81f6f623fff209fffef9fefa8dfffec5f6f6f3f6f223fff211f6f203f6f6fff7fb5g10/209fffa8bfefbc",
  "3f6ff2dfefee5f6f20dfefffffffa8ffffff9fff889fcfcf9fcf88dfffccdfcfcfffefaa9fcf889fcf89bf",
  "cfcfffcf8cffffffffdf8f9fff8abfff8cffffffdfcfce9fcf88ffffffffefeeg120/3f4f61g12/3f4f00f",
  "fffccff4f6f3f6f62ffffff7f4fc43f4fcfff4f8fffffffff4f0g13/3f4f203f4f8a3f4f417f4f4ffffff8",
  "dfdfdd5fff44df4f4f7f6ff6dfffcf5f4f5f7f6f667f5ff45f5f447f4fcg19/dfffcc7f4f44ff6f665fffc",
  "75f5fc45f6f4fffcfccg122/ef401fff081f7f5fbf6f0fdfffcc5f7f5f3f6f23ffef881f6f103f6f4g15/6",
  "ff09fff8c3f7f051f6f003f6f221f6f003f6f2fffefc91fcfc11fff803fcfcf1fcfd0ffffff5fcfdfffefa",
  "a1fcf80ffffffbg19/cf80ffff89ffcf841fef801fcf821fdf821fcf8fffffff3f6fff3fff2f3f6f6f3f6f",
  "afffffefffffff3f6f2f3f6f2f3f7f3f3f6f6fff6fafffffffff6fafffffff3f7fffbf7f3f3f6f2f3f6f2f",
  "3f6fafffefaf"]

/-- Packed bitset 22 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask22 : Nat := sunMask% [
  "1fff4f1fff001fcf4g11/eeffffff3fef221fcf001fcf003fcf4fffcf84g16/883fcf06ffdf111fcf02fff",
  "fffffcf0fffcf887f6f72ffff327f6f7f7f6f32fffffe7f7f7fffefba7f6f327f6f327f6f7fff6fb6fffff",
  "fff6f33ffffba7f6f367f6f327f6f327f6f327f6f3fffffffff5f511ffff1ffffff1f5f11dffffd5f5f5ff",
  "f7f331f5ff15f5ff53f5fffff5f95ffffffff5ff1dfffdd3f5f155f5f753f7f331f5f1f1fff1fffdf991fc",
  "f40ffff221fcf4f1fcf00ffffccffffffbfffaaffffff1fcf0f3fcf5fffcf84ffffffffcf009fff883fcf0",
  "41fcf201fcf021fcf0f1fcf0fffcf981f4f481fff191f4f4f1f5f08dfffccffefef3f6f2a1f4f081f4f083",
  "fff4fff4fccffffffff4f0fffffff3f5f0e1f4f085f4f4e3fff2aff4f0fffcf989f4f589fff089f4f5f9f5",
  "f1fdfffccff5f4fbf6f2affffff9f4f0fffffffff4f8effffffff6f2a9fff88bf6f2f9f4f089f4f0a9f4f0",
  "89f4f0fffdf999fdfd91fff113f7fff9fdf99ffffddff5f5fff7f331f5f113f7f333f5f5fffdf9ffffffff",
  "f5f119fff99bfffff1f5f11ffffff1f5f111f5f1fffdf99ff4f4f1fff0fff4f4f1f4f0fdfffcf5fff4ffff",
  "fff1f5f0f1f4f0f3f4fffff6fafffffffff4f0f9fff9f3f4f0f1f4f2f1fff0f1f4f1f9fcfffffffff1f4f4",
  "f1fff0f1f4fff1f4f0fffffef5f4f4f3f6f2f3f6f3f5f4fff7f4f4fff4f8fffffffff5fff9fff8f3f4f0f1",
  "f4f0f1fff3f1f5f1f3f7f2fffcf8f9fcfdf9fff9f9fcfdfffffffdfffdfdfcfdfbfffbf9fcf9f9fcfffbfc",
  "fdfffcf9fffffffffdfff9fff9fbfcf9f9fcf9fbfffbfdfdfdf9fdf9fffcfbf1f5f443fff261f4f4f1f4f0",
  "4dfffccffffff3f7f371f4f0f5f4f443f4f4fff6fa6ffffffff4f069fff9d3f4f041f4f041f4f0f5f4ff4f",
  "fcf8fffcf8c9fcfc89fff889fdfcfffcf8fdfffcfdfcfcfbfefaa9fcf889fcf88bfefefffcfacffffffffc",
  "f88ffffffbfcf8cffcf8fbfffbbdfcfcc9fcf9fffdfcc9fcfcc1ffff59fcfff1f4f04dfffccffff4f3f6f2",
  "65f4f653f6f263f4f4fff4fa4ffffffffcf8c9ffffc3fff043f6f261f4f071f4fff1fff0g13/bfffaa3f7f",
  "6f3f6f22ffffeeff6f6f3f6f323f6f223f6f22ff6fffff6fa6ffffffff6f66bfffbb3f6f26ffffff3f6f23",
  "3f6f2f3f6f2fffefaaff4ff0ffff10ff4f5fff4f10fffffcff5f5fffffffff5f12ff4f30ff4f5fff4f94ff",
  "ffffff4f10ffffb8ff5f15ffcf98ff4fffff4f10ff5f1fffcfb81f4f403ffff21fffff1f4f00dfffdc5f4f",
  "4fffff22ffffff1f4f017f4f4fff4f84ffffffff4f449fff8a3f4f049fcf881f4f021f5f001f5f1fffcff8",
  "1f5f411fff0f1f4f4f1f4f00dfffcfdfcfcf3f6f221f4f001f4f003f6f6g15/6ff29fff993fff041f4f001",
  "f4f021f4f001fff0fffcf88bf4f40bfff11bf4g13/ccff4f4fffffffbf4f00bf5f13g20/4f00bfff99bf4f",
  "24bf4f02bf6f22bfff11bfcf8fffff881fff48ffff6e1fff4f1fff08dfffcc5fff6fbfffabffffff1fff0a",
  "3fff6fffff8cg10/089fff88ffffff3fff2a1fff0a5fff4c5fff4fffff889fdfd9g12/1f4f00dfffccffff",
  "ff3fff221f4f001f4f003f6f6fff4f84ffffffff4f009fff883fff041f4f001f4f021f4ff01f4f0fffcf88",
  "5ffff41g11/1ffff0fffffeffffff3ffff21g10/0bg10/4g11/09ffff93ffff41ffff01ffff21ffff01g10",
  "/81f6f621fff209fffef9fefa8dfffec5f6f6f3f6f221f7f211f6f203f6f6fff7fb5g10/209fffa8bfefbc",
  "1f6ff2dfefee1f6f20dfefffffffa8ffffff9fff889fcfcf9fcf88dfffccdfcfcfbfefaa9fcf889fcf89bf",
  "cfcfffcf8cffffffffdf8f9fff8abfff8cffffffdfcfce9fcf88ffffffffefeeg120/3f4f41g12/3f4f00f",
  "fffccff4f6f3f6f22ffffff7f4f443f4f4fff4f8fffffffff4f0g13/3f4f203f4f023f4f017f4f4ffffff8",
  "dfdfdd5fff445f4f4f7f6ff6dfffcf5f4f5f7f6f665f5ff45f5f447f4f4g19/dfffcc7f4f447f6f665fff4",
  "75f5f445f4f4fffcfccg122/6f401fff001f7f5f1f6f0fdfffcc5f7f5f3f6f23ffef881f6f103f6f4g15/6",
  "ff09fff883f7f051f6f003f6f221f6f003f6f2fffef891fcfc11fff801fcfcf1fcf90ffffff5fcfdfffefa",
  "a1fcf80ffffff3g19/cf80ffff89ffcf841fcf801fcf821fdf821fcf8fffffff3f6fff3fff2f3f6f6f3f6f",
  "2fffffefffffff3f6f2f3f6f2f3f7f3f3f6f6fff6fafffffffff6f2fbfffff3f7fff3f7f3f3f6f2f3f6f2f",
  "3f6f2fffefaf"]

/-- Packed bitset 23 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask23 : Nat := sunMask% [
  "bfffffbfffbdg30/bfffff9fffbdffdg29/dg11/dg13/bg59/bg47/bg25/bg11/bfffbg77/bfffffffbfff",
  "bfffffbg139/bg23/bfffffbffffdbg31/dg29/dfffffffffbg11/dfffbg25/9fffbg47/bfffffbg11/bg1",
  "9/bg29/bfffffbg139/dg11/dg17/dg29/dfffbfdg11/dfffffffffbfffffdg25/dg11/dfffbg13/dfffbf",
  "ffffffdg141/dg29/dffffdg35/dg172/bg29/bg11/bg317/bg29/bg11/bg35/bfffffbg19/bfffbffffff",
  "fbfffbg19/bfffffffffbg37/bfffffffffbfffffffbfffbg17/bfffdg17/dg19/bg47/bfffffbfffdg86/",
  "dg30/dg11/bg17/9fdfbg19/bfffff9fffbdg20/dffdg11/dbg21/bg540/dg77/dffdg15/dfdg15/dffffd",
  "g32/dffdg14/dg183/dg197/bfffbfffffffbg23/bfffffbfffbg47/bfffffbfbfffbfffffbf"]

/-- Packed bitset 24 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask24 : Nat := sunMask% [
  "ffffffbfffbdg30/bfffff9g49/dg13/bg483/dfffffffffbg15/bg25/9g57/bg11/bg49/bg145/dg87/bg",
  "47/bg17/bg893/bg47/bg17/bg21/bg89/bfffffbfffdg117/dg11/bg17/dfdfbg25/9g41/bg643/dg33/d",
  "g55/dg385/bg89/bfffffbg13/"]

/-- Packed bitset 25 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask25 : Nat := sunMask% [
  "g98/dg467/dg29/dg656/dg35/dg860/dg149/dg32/dg23/dg575/dg170/dg495/"]

/-- Packed bitset 26 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask26 : Nat := sunMask% [
  "g566/dg29/dg383/dg53/dg11/dg17/dg188/dg35/dg1010/dg53/dffdg11/dg563/dg170/dg495/"]

/-- Packed bitset 27 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask27 : Nat := sunMask% [
  "g83/dg112/bg297/dffffffffdg50/dg11/dg23/dfffffdg55/bg35/bg17/bdg10/bg255/dg59/dg11/dg1",
  "7/dg29/dg59/dg29/dg11/dg26/dg29/dg35/dg202/bg23/bg215/bg23/bg131/bg71/bg11/bg35/bg83/b",
  "g21/dfbdfffffdg22/bfffdg169/bg33/dfbdg11/dg344/dfbg11/bg15/dfbg853/"]

/-- Packed bitset 28 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask28 : Nat := sunMask% [
  "g83/dg410/dg59/dg35/dfffffdg377/dg59/dg29/dg1052/dg32/dg203/dffdg1242/"]

/-- Packed bitset 29 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask29 : Nat := sunMask% [
  "g652/bg54/dg10/bg534/dg238/bg239/bg155/bg83/bg35/bg83/bg24/dfffffdg233/dg370/bg871/"]

/-- Packed bitset 30 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask30 : Nat := sunMask% [
  "g566/dg29/dg110/dg326/dg11/dg17/dg158/dg29/dg35/dg827/dg236/dffdg11/dg1230/"]

/-- Packed bitset 31 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask31 : Nat := sunMask% [
  "9g40/bg41/bbfdfffffdffbffdffbffffffffdg14/bg17/bg17/bg35/bfffffbg11/bfffffbfffffbg275/",
  "bdg11/bffffb9g64/bffdfffffdfffdffff9g12/dfffffdffffdg11/bg41/bg11/bfffffbdffffddg29/bg",
  "59/bfffffbg53/9g11/dg11/9g31/dfffbfffffffdfffbfdg27/dg17/9fdg11/dg41/dfffbfffffbfffffb",
  "g11/dfdg11/dg123/bffffdg12/dg10/dffffffbg41/bfffffbg22/dg732/bg89/bg34/9g17/bfffffdfff",
  "fffbffffbg35/dbffffbffffffbg10/bg18/bffff9g12/bfdffbg12/bffffbbg31/dffdfffffbfffffdbfd",
  "ffffffffbffffffffdfffffffffdffffdg12/dg22/bdg40/bfffffdfffffbfffffbdfffffdg11/dg23/dff",
  "ffdg59/dg12/dfffffdg256/dg14/dffffffffdffdg41/dg17/dfffffdfffffdfffffdg33/dfffffdfdg69",
  "/dfdfffdg149/bfffffdfffffdg47/bg23/dg155/bg17/bfffffbg41/bfffffbg29/"]

/-- Packed bitset 32 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask32 : Nat := sunMask% [
  "dg97/dg11/dg405/bfffffbg73/dfffdg107/dg29/bg221/dg17/bg239/dg1061/bg17/bfdg15/bfffffbg",
  "31/dg675/dfdg71/dg153/bg239/bg17/bfffffbg77/"]

/-- Packed bitset 33 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask33 : Nat := sunMask% [
  "g590/dfffffdg110/dg272/dg11/dg41/dg29/dg242/dg992/dg53/dg14/dg239/dg290/dg11/dg41/dg29",
  "/dg47/dg71/dg495/"]

/-- Packed bitset 34 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask34 : Nat := sunMask% [
  "g41/bg53/bffdffbffffffffdg393/dg11/bffffbbg64/bg12/dffffbg18/dg16/bg53/bffffffdfffffdg",
  "161/dg11/bg43/dg33/dg101/dg977/bg124/bg30/bffffbg78/bffffbg14/dg20/bbg49/dffffffffbg51",
  "8/dg11/dg59/dg11/dfffffdg33/dfffffdfdg75/dg155/dg77/dg173/bfffffbg77/"]

/-- Packed bitset 35 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask35 : Nat := sunMask% [
  "g161/bg59/bg294/bffffbg65/bg17/bg12/dg22/bg60/dg35/bg59/bfffffbg65/dg107/bfdg57/bfffff",
  "bg17/dfdg11/dg141/dg821/bg155/bffffbg36/bg22/bg23/bg35/bg41/bg536/dg11/dg71/dfffffdg26",
  "7/bg59/bg281/"]

/-- Packed bitset 36 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask36 : Nat := sunMask% [
  "g140/7ffeffffffff7g11/7g47/7ffefffffeff7ffeff7g183/bg29/bfffffbg11/bg22/eg17/eg77/efff",
  "ffeg11/efffffeg12/dfdg11/dffffffffeg36/bg16/effdffedfdffdffffffffdffdg18/dfdffdfffffff",
  "f5g11/7fffffffffbg19/dffdbfffffbfffffff7g11/5ffddf7fffffdffdg30/dg23/bg23/bg11/bfffffd",
  "fffffbfffffdg13/7g17/5g11/5fffbfffffff7g29/5fffbfffffff5fffbf7fffdfffff9f5fffff7g147/d",
  "f5ffdg20/7g29/dg21/dfdfffff5ffcffffffffdfffbg29/dfdg51/bfdffdg12/dfdfffdfdfffffdffdg14",
  "3/eg12/bffffeff7g29/7fffbfffffff7g15/bg19/7g83/5ffdg17/eff7ffffffffeg138/dfdffcg30/bg2",
  "3/bfffffbg10/efffffedfdffcg11/ebf7ffeg38/7g29/7ffdffffffbf7fffbf7ffefffffebg16/dg36/bg",
  "17/bg23/bg11/bg103/7g68/dg65/dffffffdg11/dg11/bffffeg17/effffffff7fffbffffeg42/bfffffb",
  "f7ffeffffffff7g14/eg18/dfdfffffffffdfdffffffffeg12/bg19/dfffbffffebffffdffffffdfdffedf",
  "dffcg152/dffcffffffffdffffffffeg32/dg20/effffffffdfffffdffffffffcg272/7g21/bg23/bfffff",
  "ff7fffbf7fffffffffbg37/dffdg17/eg32/dffdffffffffdffdffffffdfdffefffffedfdfffffffffbg35",
  "/bfffffff7g29/7fffffffffbf7fffbf7g27/"]

/-- Packed bitset 37 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask37 : Nat := sunMask% [
  "g707/dg272/dg11/dg41/dg11/dg17/dg158/dg83/dg809/dg782/dffdffffffffdg71/dg615/"]

/-- Packed bitset 38 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask38 : Nat := sunMask% [
  "g221/eg383/eg12/dg22/eg36/bg22/edg35/dfdg11/dg41/dg33/dfffffffdg33/dg109/dg15/bg37/dff",
  "fbg11/bg11/dfdg153/dg88/eg12/bg31/dg51/bg17/dfdfffdfdfffffdg501/dfdg57/bfffffbg17/dfdg",
  "15/bffffeg84/bg769/dffeffffffffdg71/dfffffdg327/bg11/bg49/dg20/eg32/dg33/dfdg129/"]

/-- Packed bitset 39 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask39 : Nat := sunMask% [
  "g212/7ffffffffeffffffff7g374/eg35/eg59/eg38/dg11/5g41/dg17/7g23/dg143/dg53/dg11/dg17/d",
  "g518/eg50/7g11/7g35/7g104/eg11/eg140/dg83/dg329/7g170/eg86/7g26/eg32/dffffffffeg32/dg2",
  "3/dffeffdffeg152/dg11/dg71/dfffffdffffffffeg600/"]

/-- Packed bitset 40 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask40 : Nat := sunMask% [
  "ffffff99bd99g12/999d9dffffffbddff9dfdddd999d9bfbbfbb99fd99bbbfbb99fd9ff99d999b9df9d99d",
  "f99dff9dbbbfbbffffff999df9g120/9ffdf99bfdf9ffffffbbfffffbfdfddffdffbffdffdffdfd9bfdf9f",
  "bfdf9bffdf9ffffff9bfff99bfdf9bbfffbdbfff99ffff9g12/9bfdf999b9bfbfbbbfffffffbbbfbf99b9d",
  "fffffffbdb9bfddfddf99b99ff9b9ff9ff99fbbbfbfbbfbbfd9fd9f9bbbffd9b99f9bfb9fbbbfbfffffff9",
  "9f9fff9d9b9ffd999fffffffbdd9ffbd99dfffffffdd9b9fdddddfdddddfdffddf9f9d9fbfbfbf9f99ffff",
  "ffffbf9f9fdd99df9db99fbffbbffffffffd9f9ffffffddfdddfffffffdfddfddfddddffddffffdfdfdfdd",
  "dddfddg26/dfddddffdfdddffddg18/ddfdfdf99dbdddddddffffff9f9d9fd999bdffddddbd99bdddddddb",
  "9999ff9999d99f99dbbbbbf99fd9d99dd9d9fd9fdffffff99df9dbbbfbg13/9b99b99bdd9fffffff9b9fff",
  "9b999ddfddddbf99bddfddddbbbbbbfbb999dffdfdbbbbbb9ffd999b9d9fdb99f9fbbbbbbbfbbbbbffbbg1",
  "32/ddddfdg12/9ffd9f999f9dffddddbd99b9ffffff9b9bb9fffffff9f9d9bbbbbb9ff99f999d999b9bf9d",
  "99999d9fbb9g12/99bff999b9b9b9bf99ffffffddfdff99f99ddffdddbfb9b9ddffdd99b99bffffffd9ff9",
  "9bbbfbbffffff99bd99fbb9f9d9b999d9fb99g12/b9b9fdddfdff99f99fffffffbffd9f99f99fdffddfbff",
  "9bfddfddf9bf99ff9f99f99f9dfbbfbffd9fd9f99fd9fffffffd9f99f99fb9fbfffbfffffffb9g245/999b",
  "9fb9999fffffffbbfbff9999dffdddffd9db9fdddddf9f999f99999f9fd99fbbbbbf9f999f99db9fb99fdf",
  "ffffff9db99fbbffbfffffff999f9ff99b9fbfbbbfffffff99d9ff99dbdfffdddfd99b9fdddddf9999ffdd",
  "dddfdfdddfbbbfbf9ff99f99d99fffffff999f9fddb99ffbfbbfffffff9b9fdg120/bbbbbfbbbfffffffff",
  "bbbfbffbbbbg20/bfbbffbbbbfbbfbbfbbbbfffbfbbfbbbfbfbbfbfffbbbbfbbfbbfbbbfffffffffbbbbff",
  "bbbbbbbbbbfbffffffbbbg15/bfbbffffffffbbbbbbfbbffbbbfbbbbbbbbbbbfbbbbbbffbbbbbfbfbbbbff",
  "fffffbbbfbbffffffbbfbfb99bbb999fbd9ffffff999f9f9b9b9ddfdfddbdfbb9fdffdd999f99ff9bb999f",
  "b99bbbbbb99ff9f999f99fffffff99b9999dbb9g12/999bf999fff999f9f9ffffff99fdff99f9fddffdfdb",
  "df9f9ddfdfdf9f9f9f9fbf999fdf9bbfbfbbdf9f99ffdf99bfff9f9f9f999fbf9fbfffbffffff9df9f9g12",
  "0/99b9b9999999ffffff999d9f9b9d9ddfffddfdddfddddddd999999f999999ff999fbbbbb99f99dffffff",
  "bb99f9d9999999df99bbbfbfffffffb999f9g120/9999f99999f9ffffff999dffd999fddfddfdfdb9f9ddd",
  "dfd99d9fdf999f9dffdffbfbbfb99fbff999df9fb99ffd999f999dbf9bffffbffffff9999f999ffb9dffff",
  "dffffff99ffbf99ffbdffffffbfffbdddfffd99ffb9f9fff999fff9ffffff9dfff99dffb9bbfffbdffff99",
  "9fff9bbffbbffffff9ffff9d9f9f9ddddddfffffff99ddf9999dddfddddffffffdddddd9999f9f999ddbff",
  "bfbbbbbff99f9f999dff99b99f9d999db99dbd9bbbffbffffff999ff999ffb9bbffbbffffffb9ff9f99ff9",
  "dffffddbfffb9ddffdd9fff99g12/bbffbbffffff99ff999bfff9d9ff99bbffbg13/9ffff9dfddfd9b9999",
  "g12/99d99ddffdfdbd99f9fdddfd9f9999f99999ffffffbbbbbb99f999dddffd9bfff9ddfdddffffffbbbf",
  "fbffffff9999f99f99f9f9b9f9ffffffb99dff9999fdffddfdffddfdddddfdddfdfdff99f999f9f9bbbbfb",
  "99f9f9f99df99b99fbddddfd99dff9bbbffbffffff99b9f9"]

/-- Packed bitset 41 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask41 : Nat := sunMask% [
  "g24/9fdg28/bfffbfbg10/bbfffff9dfffffdffffbdffdfdg16/dddg153/dg11/dffffddffffdfbfffdfff",
  "ffdffffffbbffffbbg11/bfffdg18/9ffffffbg17/bbfffffbg11/bg16/bg17/bg29/bg21/dg14/dg20/bf",
  "fdffdg17/dg32/dff9fffffbffffffffdg33/dg83/dg31/bg45/bfffffbg23/bg43/bfffffdffdg19/bfff",
  "bfffffffbfffbfffff9ffffffffdfffffbffbg11/bg137/dg18/bfbffffffffdfffffbg24/bbbffb9fffff",
  "99bg14/df9fff9g12/ddfffffffff9g18/bg22/ddg12/bfffffbfffbg19/bfffdfffff9g379/dg30/dg10/",
  "ddffdfffffffdfffdfffffdg13/ddfffffdg10/ddffdg23/9g29/dg11/dg11/dfffffdg11/9g29/bg133/b",
  "g17/bbfffffbg39/bbg10/bfbg11/bffffbg41/bbg34/bffffbfffffbbbg11/bg10/bbfffffffffbbg10/b",
  "ffffffdg22/9f9fffdg29/9fffffbfbfffdfffff9d9g11/9ffffdg16/bd9g484/bfff9g13/bbfffffffffd",
  "fffffffbffbdffffddffffdfbfffdffffffbfffffdg18/bbffdfffff9g12/bfbffffdfffdg18/dg23/ddff",
  "fdfffffdfffffdffffffdffffddg18/dfffdg19/dfffbg14/9g21/dfdfffddfffffdfffdbfffffbfbfff9f",
  "fffdg14/9ffbfddff9bffffbffffffdd9ffffbfffbg29/dfffffffdfffffffffdg25/9g15/dfbg27/dg20/",
  "dg11/bffffddffdfffffffbfffdffffffffbg10/ddg14/dg11/bg17/9g13/ddfff9f9g15/dddffdddfffdf",
  "ffffdfbffffbbffffbbfff9fdbfffffdfffffdffdf9dff9bbg10/9dbfff"]

/-- Packed bitset 42 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask42 : Nat := sunMask% [
  "g61/bg10/bbfffffbg11/bdffffdg17/dg171/dfffffdg498/bg313/bg41/bg10/bbg16/dg17/dffffffff",
  "fdg41/ddg52/dg379/dg30/dg10/dfffdfffffffdg30/dg10/dfffdg278/bfffffbg39/bg13/bg11/bg93/",
  "bfbg11/bg11/bg51/bg41/bfbfffdfffffff9g11/9g549/dfffffdffffdg18/dg28/9g19/dfffdg42/ddff",
  "fdg18/dffffdg19/dfffdg19/dfffbg14/9g34/dg12/bffffffffdg14/9ffbfffff9fffffbfffffffdg57/",
  "dg25/bg83/dg24/bg10/ddg44/9g13/dffffbg23/ddfffdfffffffbffffbbffffbbfff9fdg21/9g13/dfff",
  "f"]

/-- Packed bitset 43 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask43 : Nat := sunMask% [
  "g72/bbg17/bdffffdg17/dg166/dffffddffffdfbg16/bbg17/bg22/9g130/dg35/bfffffdg50/dffdffff",
  "fbffffffffdg117/dg77/bg402/dfffffffffdg41/dg53/dg758/bfffffbg39/bg25/bg46/bbg45/bbbg22",
  "/bbg21/bg29/bf9g39/bfbg23/9g21/bg486/bfff9g13/bg22/dffffddffffdfbg10/bg24/bfffffffff9g",
  "12/bffffffdfffdg42/ddfffdg43/dfffdg19/dfffbg14/9g21/dfffffddfffffdg12/bffffffffdg14/9f",
  "fbffdff9fffffbffffffdd9g38/dfffffffdfffffffffdg104/bg29/bg56/bg13/ddfffbfdg21/ddg11/bg",
  "10/bbfffbffffffffdfffffdffffddffbfbg10/9dbfff"]

/-- Packed bitset 44 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask44 : Nat := sunMask% [
  "g55/bfffbfbg10/bbfffffbg11/bdffffdg172/dg11/dfffffdg341/dg161/bg29/bg336/bg101/bg29/bg",
  "389/dg41/ddg10/dg23/ddfffffdg10/dg27/bg235/bg17/bbfffffbg40/bg12/bg11/bg93/bfbg11/bg11",
  "/bg51/9fdfffdg29/dfffffbfffffdfffffffdg11/dg549/dfffffdg23/dg168/dfffbg14/9g23/dg23/bg",
  "23/9ffbfffffbg13/dfffffbg41/dg102/dg16/ddg10/bg12/bg10/ddg44/bg18/9g23/ddg11/bffffbbg3",
  "3/bg13/dffff"]

/-- Packed bitset 45 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask45 : Nat := sunMask% [
  "g24/9fdg45/bg13/dfffffdffdg389/dg14/dg23/dffdg17/dg35/9g48/dg83/dg77/bfffffbg23/bg76/b",
  "g17/bg14/bg152/dg29/dg59/dfffff9g23/dg41/dg47/dfffffdg503/bg254/bfffffbg39/bg11/bfbg11",
  "/bg93/bfbg11/bg21/bg11/bg29/9f9fffdg29/dfffffbfbfffffffff9f9g11/9g21/bg490/9g14/bfffff",
  "ffffdfffffffbfffdffffddffffdfffffdffffffbg25/bffdfffff9g143/bg14/9g23/dg23/bffffffffdg",
  "14/9ffbfffff9g53/dg17/dg71/dg20/dg11/bfffffdffdg11/dffffffffbg26/dg48/dg17/dfffffdg65/",
  "dfffff"]

/-- Packed bitset 46 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask46 : Nat := sunMask% [
  "g41/bdfdg27/bbfffffbbffffb9ff9fb9ffb9dg17/9bg244/dg16/bbfffffdg10/bfffffddg11/9g10/bff",
  "fffbg12/bg10/dbfffffbg11/9fffffddffdg13/bffffffdffdg11/bfddg20/dg19/bfffbfffffff9dff9f",
  "bfffbffffffffdg22/dfffffdfffdg59/dfdg23/dfffffddg17/dg17/bffffdg22/bbffffbbffffbbg16/b",
  "9dfffffbg17/dffdg12/9bbfff9f9ffddfdffdffffffdfdg10/bfff9ffffffbfffffbffff9bbbffffffffd",
  "ffbg10/bfffbg137/dg18/bdfffdfffffdbg24/bfffdbbfffbbfffffbbg11/dffffdffff9g13/dfffffdff",
  "f9g19/dfffdg11/bfdg27/bg13/bfffff9fffbf9fff9g13/9g743/bbfffffbg39/bbbffffbfffffbbffffb",
  "g10/bbg17/bbffffffffbg12/bbbg15/bfbg27/bbbffbffffffbfbffffbbffbfbbg10/bg11/bfffffffff9",
  "g12/999fff9f9ffddfdffdfffffbfdg16/9bffffbbbfffbbffffffbg10/b9ffb99fff9g13/9g486/dff9g1",
  "2/9b9fffdf9ffddfdfffffbffbdfdg10/bfffdffffffbfbfffbbffffbbbg10/b9ffffffff9g13/b9ffffdf",
  "ff9g13/9ffffddfffdg13/dg15/9fbg23/bfffffffffbddfff9g19/dfff9g14/9fffdddffddfdffdffffff",
  "dfdg10/9fffdfffffffbbffffbfffdg11/df99ffbdfdff9fbbffbfffffff99ffffdfffdg18/ddfffdfffff",
  "dffffffddg45/dg35/dg18/bddffdfffffdbfbffffddg27/bffffdfffffffbfffdfdg11/bbg17/dg17/dff",
  "fdfdfffffdfffffffffdddg41/dffffddfffdddg16/dffff"]

/-- Packed bitset 47 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask47 : Nat := sunMask% [
  "g72/bbg12/dffdfbdffffdg17/dg369/dg35/bg59/dg14/dg22/dg69/dg25/dg70/bbffffbbg23/bg41/bb",
  "g11/dg22/bg21/bg14/bg272/dg854/bg45/bg72/bbg45/bbbg22/bbg10/bg40/bfffffffdg33/bfbg23/9",
  "ffffdg507/9g14/bg17/bffbdg12/bg10/bfbg22/bbffffffff9g19/dfffdg13/dg77/dfffdg19/dfffbg1",
  "4/9g21/dg12/9g11/bbffffbfffdg11/dfb9ffbffdff9fbg11/d9ffffdfffdg29/dg53/dg68/bg101/dg21",
  "/dg43/dfffffdffffddg16/dffff"]

/-- Packed bitset 48 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask48 : Nat := sunMask% [
  "g41/bg44/9ffbffdffbfdg18/bg364/dg95/dfffffffffbg103/dg168/bfffbfffffdfdg44/bg283/dfffb",
  "g35/bg49/dfffffdg762/bg119/bg65/bffbg35/bg18/9fffffffdffffffffbg50/dffffdfffbg503/bg14",
  "/9fffdfffffdfdffffffffbg50/dffffffffbg19/dg22/dg72/dg23/dg18/dfffdg30/dg35/ddfffffdg17",
  "/dffffdg22/dg199/bg135/"]

/-- Packed bitset 49 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask49 : Nat := sunMask% [
  "g72/bg13/dff9ffdffbg389/dg20/dg62/bffffffffdffbg176/bg27/bfffffbg25/dg41/bfffffbg32/bg",
  "17/bg14/bg152/dg18/bg10/dg30/bfffffbg28/bg23/9g95/bg758/bfffffbg39/bg49/bg21/bfbg45/bf",
  "bg75/9f9fffdfdg27/dfffffbfbg23/9g512/9g12/bfbfffffbfffdfffffffbffbg17/dffffffbfbg32/bg",
  "158/dg38/dg29/dffdfffffdg26/dg29/dg89/dg32/bg38/dg66/dg95/"]

/-- Packed bitset 50 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask50 : Nat := sunMask% [
  "g92/dffbg282/bg77/dg124/bfffffbg152/dg45/bg11/bg17/bfdg23/dg15/bfbfffdfffffdfdg26/bg17",
  "/bg29/bg257/bg35/bg818/bg45/bg71/bfbg15/bg29/bfbg17/bffbg98/bg533/dffbg12/9f9fffdfffff",
  "dfdg33/bfbfffffffffbg13/dffffffffbg14/bg143/dfffffffffdfdg59/dfffdfdg45/dg199/bg135/"]

/-- Packed bitset 51 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask51 : Nat := sunMask% [
  "g11/bg12/bfdg21/bg14/dfbffffffbffdfffffdffffdfffffdffbg153/dg20/dffdffffffffdffffffffd",
  "g26/dffdg32/dg14/bg10/bfffffbbg10/bg11/bbfffffbg17/bg11/bg34/d9fffff9g10/dfffffdg36/dg",
  "11/bg11/9g29/bg11/dg20/dffdg47/dg32/dfffffffddfffffdffffffffbffdg11/dg10/dfffffb9g14/b",
  "fbfffbffdg10/d9g14/bg20/bg22/bbg11/bg10/bffffffbfbg17/bg14/bbfffffbfbg141/dg17/dg11/dg",
  "41/dfffffdfffffffbfffdfffffffbg21/9g17/dg17/bg11/9g35/bfffff9g388/dffffffffbffffffffbg",
  "23/dg14/bfffffbg14/dfffffdg14/bg23/bfffffbg59/bg171/bg16/bfffffbbg23/bfffffbg10/bg11/b",
  "g11/bbfffffbg23/bg46/bbg11/bffbfbfffbffbffffbffffffbg14/bg11/bffffffffbfffffbg14/9f9ff",
  "fdg29/dffbffbfbfffdfffffdf9g11/9bfffffbg14/bg10/bfffffbffffff9fffffbfffffdffdfffffffbg",
  "18/dfffffbffffbbffffbdffdfffffffbfffffbg387/9fbfffdffffffffbfbfffffbbffdffdffffbbfbdff",
  "fff9ff9fffff9ffdffdffffffffdfffffdfbdfffff9ffffbffbfffbfbg143/bg14/9g11/dg11/dg23/bfff",
  "fffffbg11/bff9ffbfffffbg17/bg42/dfffffdg73/dffffffffbg14/dbg10/bffbffdg12/9fbffffffffb",
  "g24/dg37/bg12/bg23/dg16/bbg34/bg12/9ffffb"]

/-- Packed bitset 52 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask52 : Nat := sunMask% [
  "g26/dg59/dfffffdg177/dg11/dg97/bfffffbg243/dg91/dg47/bg21/bg13/dg15/bg67/bffffffffbg17",
  "/bg14/bffffffffbg239/bg500/dg41/dg35/dfffffdg293/bfffffbg53/bg11/bg77/bg15/bfbg33/bg41",
  "/9fdfffdg29/dfffffbfffffdfffffffdg11/dg525/bfbfffffbfffdg11/dg29/dfffffffbg11/bg167/9g",
  "23/dg23/bg23/9ffbfffffbg140/dg41/dg23/bg75/bg23/dg17/bg34/bg18/"]

/-- Packed bitset 53 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask53 : Nat := sunMask% [
  "g24/bfdg45/bg13/dfffffdffbg284/bfffffbg11/bg83/dg17/dg129/dg91/dg15/bg47/bfffffbg13/dg",
  "15/bg43/bg32/bg17/bg14/bg236/bg11/bg623/bg254/bfffffbg41/bg11/bg11/bg93/bfbg11/bg21/bg",
  "11/bg29/9f9fffdg29/dfffffbfbfffdfffffdf9g11/9g21/bg490/bg12/bfbfffffbfffdfffffffbffbdg",
  "29/dfffffdfbg11/bffffffffbg143/bg14/9g11/dg11/dg23/bg20/bff9ffbfffffbg372/dfffff"]

/-- Packed bitset 54 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask54 : Nat := sunMask% [
  "g26/dg38/bg20/dfffffdffbg284/bg101/dg17/dg129/dg91/dg15/bg25/dg27/bg13/dg15/bg76/bg17/",
  "bg23/bg239/bg500/dffffffffbffffffffbg23/dg14/bfffffbg14/dfffffdg14/bg29/bg296/bg11/bg1",
  "1/bg93/bfbfffbg29/bg41/dg35/dfffffbfffffdfffffdg52/bffffff9g22/bg30/bffffbdg16/bg402/b",
  "fbfffffffffdg11/dg29/dfffffdfbg11/bg179/dg11/dg23/bffffffffbg14/9ffbfffffbg17/bg42/dg2",
  "08/bg53/bbg34/bg18/"]

/-- Packed bitset 55 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask55 : Nat := sunMask% [
  "g11/bg14/dg45/bffdfffffdffffdfffffdffbg284/bg17/bg83/ddg16/dfffffdg36/dg23/dg65/dg47/d",
  "g40/ddg14/bffdg11/dg32/bfffffbffdg10/ddg14/bg94/bg14/bffffffffbg227/bg11/bg21/dg17/dg7",
  "1/dg511/bfffffbg248/bg47/bg11/bg11/bg93/bfbfffbg29/bg11/bg29/dg35/dfffffbfffffdfffffdg",
  "35/bg488/dg14/bfbg12/dffffbg18/dg14/dfffffdfbffffffdffffbg167/dg11/dg59/dg387/"]

/-- Packed bitset 56 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask56 : Nat := sunMask% [
  "g24/dfdg38/bbfffff9ffdffffddg10/dffbg272/bfffffffffbfbfffdfffdfffffffbfbg33/bfffffdfff",
  "dg13/dfffdfbfbg18/9ffffffdbg16/dg10/bg23/dg23/9fbg10/dbg15/bfbg81/dg40/ddffffdfdffffff",
  "fbf9dg14/bfbbg23/9ffbfffffbffdg10/d9ffffffffbfdfdfbfbg74/bg17/bg14/bg150/dg14/9ffdffff",
  "ffdfffffffbffbg26/bfffff9ff9df9ffddffffbfbfffddffffbfbg12/9ffffbfff9fbffffdbfffffffffd",
  "ffffffdg10/bfbg40/dffff9fffffddffffbdbg15/bg12/dg17/dg35/dg11/dfffffdg17/dg382/bfbfffb",
  "fbffffffffbg17/bffbg26/bg23/bbg10/bg11/bbg125/bffffbg11/bg45/bfbfffffffffbfbg11/bg11/b",
  "fffffffffbfbffffffbfffffbfbffffffbfbg42/bffbfbfffbffbffffbffffffbfbffbbffffffffbfbffff",
  "fffffbffbfbg10/dg13/dfdfdg31/dfffdfbfbfffdfffdf9f9fdfffffffffbfdf9fdg15/bfbg486/9fbg12",
  "/9fbdffdg13/bbfbg15/9fbffffffbfbfff9ffbff9fbffffff9fffffbff9ffbfbbg11/9fbbg80/bg35/bg1",
  "3/dfdfffffffffddg36/dg16/dffffdffffffdffffddg50/dfffdg99/bfdbg26/bffbg16/dbg12/dfffdbg",
  "11/bg14/bg11/bg123/"]

/-- Packed bitset 57 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask57 : Nat := sunMask% [
  "g24/dfdg45/bg19/dffbg282/bg53/bg29/bg106/bg11/bg17/bg122/dg15/bg19/bg27/bfffffbg29/bg7",
  "6/bg17/bg14/bg165/9g47/bfffff9fffff9g10/bg11/bg12/dg10/bg95/bg503/bg14/bg47/bg23/bg167",
  "/bg47/bfffffffffbfbg33/bg25/bg45/bfbg11/bg21/bg41/dfdg33/dfffffbfbfffdfffff9f9g11/bg21",
  "/bg490/bg12/bfbg17/bffbg24/bfffffdfffff9fbg20/bbg11/dg145/dg71/dg387/"]

/-- Packed bitset 58 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask58 : Nat := sunMask% [
  "g24/dfdg39/bg25/dffbg282/bg59/dg17/dg142/bg138/bf9g45/bg130/bg240/dg82/bg818/bg47/bg69",
  "/bfbg45/bfbg20/bg98/bg536/bg12/bfbfffdg41/bfbg191/dg71/dg387/"]

/-- Packed bitset 59 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask59 : Nat := sunMask% [
  "g24/dfdg38/bbfffffbffdfffffdg10/dffbg282/bfbfffdfffdfffffffffbg33/bg29/bfbg18/dfffffff",
  "bg16/dg34/dg23/dfbg10/dg141/ddffffffdfffffffbffdg41/dffbffffffffdg10/ddg12/dfbfbg92/bg",
  "14/bg150/dg14/dffdffffffdg43/dffddfdffddffffffbfffddg28/dfbffffdbg70/dffffdfffffddg35/",
  "dg17/dg35/dg11/dg23/dg384/bfffffbffffffffbg47/bg23/bg11/bg155/bg47/bg11/bg11/bg38/bfff",
  "fffffbg45/bfbfffbg16/bg12/bfbfffffffffbffffbg10/dg13/dg39/dfffffffdfffdfdfffdg11/dg508",
  "/dg14/bfbg36/dffffffffbfffffdfffffffbffffffdg14/bg131/bg15/dfffffffffddg36/dg28/dffffd",
  "dg386/"]

/-- Packed bitset 60 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask60 : Nat := sunMask% [
  "g24/dfdg38/bbfffff9ffffffffdg10/dffbg282/bfffffdg47/bfffffdg17/dg112/bg153/dg16/9g45/b",
  "ffffffffdg10/ddg109/bg165/dg68/dffdffdffdg11/dg37/bg75/dfffffdg766/bg110/bffffffbfbg45",
  "/bfbg20/bg633/dg14/9fbg36/dffffffffbfbfffdg23/dg163/dg54/dg11/dffffddg386/"]

/-- Packed bitset 61 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask61 : Nat := sunMask% [
  "ffffff8ff2f38f00ff8ff2ff8f01f3cf44f7ffffffff77g10/31f7cff2f38f00f3ff13f3fff0f3ffffff8f",
  "41f3ff88fbcf60f3ff13g10/4cf6effef6ff4cffef4ef6ef4df6ff5df7effefeff7g11/6df6effef6ef4cf",
  "6ffffffeffcf6ef4ef6ef4cf6ef4cf6ef6cf6ff5dffffccf6ffffff9ffbf39ff9ff9ffbf39ff9f7dffdffb",
  "ffbf3bffbg11/9f3dffbf39ffff3fffdf39ff9fbbffbfbdffdff9ff9f3dff9f39ff9fffffffb8ff0f28fff",
  "f2aff0ffaff2f2cffcf6cff4f6aff2f2fff7g11/3f2eff2f2affff2fff1f3cff4fe8ff8fa8ffcff8ff1f2c",
  "ff0f29ff1fffffffa8ff0f6fff2f28ff0fffff2f28ff0faffffffaff2ffbff3g11/5f6cffff28ff0f2ffff",
  "ff9ffff38ff8f28ff0ffcff4f2cff0f29ff9fffff0f29f99fbeffffecf88ff9f9bfb9f8afaffccfefffafa",
  "ffbbg11/bfbdffafacfccfeff99fbaff8fe8f88faffffffbf88fadfffff9f99ffff88fa9ffcfa9ffaf29f1",
  "0ff9f1af3ffffffff54f6fff2fabf33g10/71f2ffffff9ff0f2ff99fbbff2f29f10f29f51f3bf12f2dff4f",
  "69f11ffff54f68f10faaff2f29f98ffaf13f28f10f2cf54f6fff7f7bf33g10/33f2cff2ffcf10f6ff19f3f",
  "ff0f2cf54ffaf72f28f11f2cf72fafffffffff0f28f00f38ff2f3ff44ff8f02f3ffffffdf75g10/33g10/2",
  "1f3cffaf38ff0f3ff19f38ff1f38ff0f38f41f38f04f7cf30f39f11ffff10f3cf8cfaffffff8f8fffff8af",
  "a8f8ffaffccfeaffafabfbg11/a9faeffffaafaffaff99fb8ff8ff8ff8fbdfccfeafaefbcfa8febfbbffff",
  "8ffeg11/2df88ffdf02f2df10f2fffffffff2f2ff33g20/dfc8faff11ffdff1f3df88ffff44f6df41f2df2",
  "4f2ff99ffff10f28f00f28ff3f28ff0ff8fa2facf00f3ef44f6bff3f3bff3g14/dff6f68f00f2ff11f38ff",
  "0ff8f00f28f41f28f00f3cf20ffdf99ffff4ff6cf01f28fffffcf4fffcf02f2ffffffff44ffaff2f2bf3bg",
  "10/21f2eff2f28f80f2ff1ff38ffafa9f20fa8f40f29f11f3cf20f29f51ffff22f2ff08f2fffaf2ff08fff",
  "f0ff2ff48fafffffffffafaff3g11/29f2fffaf2ff0cf2ff3ff3fff8faff08f2fffff2ff19f3ffa8faff1d",
  "ffff08f2cf44f6cff6fedf55ffffffffcf44f6cf4cf6fff6f6ff77g10/65f6fffff6cf46f6ff75f7cff4f6",
  "cff4f6cfc4f6ffffffcf64f6dfddffff66f6cf20f29ffff38fafff9f37f3afa6f2cf66f6fff6ffbf33g10/",
  "25f2cff2f2cf64f6ffffff8ff0ff8ffff29fe1f2df64f6cf20ff9f3fffff31f3fff1f39ff3fb9f11ff9f13",
  "f39f11f3df55f7bff3f3bff3g10/37f7dff7f79f11f7ff33fb9ff9f3bf33f3dfddfffff1f3df31f3ffffff",
  "ff11f3af22f28ff2f2cf64ffcf22fa8ff0f2cfecfeffffffbf33g10/65f6dff2f2bf22f2ff31f3fff1f3ef",
  "2ff28ff0f28f20f2df30f29fb9ffff70f2ef6ff6bff2f2af22ffbfbbfbef2ffaef66f6affaf2bff3g14/ef",
  "f3f2af22faff33f3aff2f6af23faafe3ffff66f6ef22f2bf33ffffffffcf00f2g12/cf86f2ffffffcf46f6",
  "fff6f2ff33g11/1f2cff3f2ef23f2ff1fffeff2f2cf82f2cf51f2cf04f2g15/0f2g120/9f11f39ff3f39f1",
  "1ffffffff9f11f3ff55f7bff3f3bf33g10/31f3dff3f39f91f3ff77f7ffffff9f11f3bf73f3ffffffdf31f",
  "f9f51fffff1fb9f15f79ff7ffcf04ff8f46f6cf84ffcf44f6aff6f6bf37g10/adfecff6f68f04f6ff15ffb",
  "ffff7af04f6bf77f7cf4ff6df3df79f15ffff04ff8f0fffffffff9fffffaf2fff8fffffcf4g11/7g11/2ff",
  "fdfffffff0fffff1fff8fffff8f0fff8f4fffcf0fffcf3fff9f9fffff0fff8f00f3g12/9f9bfb8f00f3df4",
  "5ffffffffbf33g10/21f2cff6f68f00f2ff13f78ff0f2cf1ff28f40f28f20f2ef22ffdf11ffff20f28f10f",
  "f9ff2ffff76ff8f13ffffffffdfd5ffaff6ffbf33g10/31ffcff6ff8f50ffff11ffaff2ffff32ff8f50ffc",
  "f74ffffffff9f11ffff30ffcff5f6cff6f6cff4ffcffff6cff4f6cff4f6fffffffff7g11/5f6cff6f6cffc",
  "fefff5f7cff5f6cff4f6cff4f6dffcfecffffefffffffff5f68f0bf3cff3f38f01ff8f83f38f01f3ff55f7",
  "affbf3g18/dg17/8ff1f38f41fb8f41f38f01f7ff21f3ff91ffff01f3dff0f68ffafe8f10ffff02f7ff11f",
  "7cfc4f6affafebf33g14/cff2f68f08f6ff93f7cff4f68f00f6cf44f68f00f6cfa0fe9f31ffff0ff6g120/"]

/-- Packed bitset 62 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask62 : Nat := sunMask% [
  "ffffff8ff2f38f00ff8ff2ff8f01f3cf44f7ffffffff77g10/31f3cff2f38f00f3ff13f3fff0f3ffffff8f",
  "41f3ff88fbcf20f3ff13g10/4cf6effef6ff4cffef4ef6ef4df6ff5df7effefeff7g11/6df6effef6ef4cf",
  "6ffffffeffcf6ef4ef6ef4cf6ef4cf6ef6cf6ff5dffff4cf6ffffff9ffbf39ff9ff9ffbf39ff9f3dffdf7b",
  "ffbf3bffbg11/9f3dffbf39ffff3fff9f39ff9f3bffbf3dffdff9ff9f3dff9f39ff9fffffffb8ff0f28fff",
  "f28ff0ff8ff2f2cff4f6cff4f6aff2f2fff7g11/3f2eff2f2affff2fff1f3cff4f68ff8fa8ff0ff8ff1f2c",
  "ff0f29ff1fffffff28ff0f2fff2f28ff0fffff2f28ff0f2ffffffaff2ffbff3g11/5f6cffff28ff0f2ffff",
  "ff9ffff38ff0f28ff0ff8ff0f2cff0f29ff1fffff0f29f99fbcffffe8f88ff9f9bfb9f8afaffccfefffafa",
  "ffbbg11/bfbdffafacfccfeff99fb8ff8fa8f88faffffff9f88fadfffff9f99ffff88fa9ff8fa9ff2f29f1",
  "0ff9f12f3ffffffdf54f6fff2f2bf33g10/31f2ffffff9ff0f2ff99fb9ff2f29f10f29f51f39f12f2dff4f",
  "69f11ffff54f68f10f28ff2f29f98ff8f13f28f10f2cf54f6fff7f7bf33g10/33f2cff2ff8f10f2ff11f3f",
  "ff0f2cf54ffaf72f28f11f2cf32f2fffffffff0f28f00f38ff2f3ff44ff8f02f3ffffffdf55f7ffffffff3",
  "3g10/21f3cff2f38ff0f3ff11f38ff1f38ff0f38f41f38f00f3cf30f39f11ffff10f38f88faffffff8f8ff",
  "fff8afa8f8ffaffccfeaffafabfbg11/a9facffffaafaffaff99fb8ff8ff8ff8fbdfccfeafaafbcfa8fabf",
  "bbffff8ffaffffffdffff2df88ffdf02f2df10f2fffffffff2f2ff33g20/df88faff11ffdff1f3df88ffdf",
  "44f6df01f2df20f2df99ffff10f28f00f28ff3f28ff0ff8f02f28f00f3cf44f6bff3f3bff3g14/dff6f68f",
  "00f2ff11f38ff0ff8f00f28f41f28f00f3cf20ff9f99ffff4ff68f01f28fffffcf4fff8f02f2ffffffff44",
  "ffaff2f2bf33g10/21f2eff2f28f00f2ff1ff38ffafa9f00f28f40f29f11f3cf20f29f11ffff22f2ff08f2",
  "fffaf2ff08ffff0ff2ff08f2fffffffffaf2ff3g11/29f2fffaf2ff08f2ff1bf3fff8f2ff08f2fffff2ff1",
  "9f3ffa8faff19ffff08f2cf44f6cff6f6df55ffffffffcf44f6cf44f6fff6f6ff77g10/65f6fffff6cf46f",
  "6ff55f7cff4f6cff4f6cf44f6ffffffcf64f6dfddffff66f68f20f29ffff38f2fff9f33f3af22f2cf66f6f",
  "ff2ffbf33g10/21f2cff2f2cf64f6ffffff8ff0ff8ffff29f61f2df64f6cf20ff9f3fffff31f3fff1f39ff",
  "3f39f11ff9f13f39f11f3df55f7bff3f3bf33g10/33f3dff7f79f11f3ff33f39ff1f3bf33f3dfddfffff1f",
  "3df31f3ffffffff11f38f22f28ff2f2cf64ff8f22f28ff0f2cfecfeffffffbf33g10/65f6dff2f2bf22f2f",
  "f31f3fff1f3af2ff28ff0f28f20f2df30f29fb9ffff30f2ef6ff6bff2f2af22ffbfbbfbaf2ff2ef66f6aff",
  "2f2bff3g14/eff3f2af22f2ff33f3aff2f2af23f2af63ffff66f6ef22f2bf33ffffffffcf00f2g12/cf02f",
  "2ffffffcf46f6fff2f2ff33g11/1f2cff3f2ef23f2ff1fffeff2f2cf02f2cf51f2cf00f2g15/0f2g120/9f",
  "11f39ff3f39f11ffffffff9f11f3df55f7bff3f3bf33g10/31f3dff3f39f11f3ff77f7ffffff9f11f3bf73",
  "f3ffffffdf31ff9f11fffff1f39f15f79ff7ff8f04ff8f06f68f04f7cf44f6aff6f6bf37g10/adfecff6f6",
  "8f04f6ff15ffbffff78f04f6bf77f78f0ff6df35f79f15ffff04ff8f0fffffffff9fffffaf2fff8fffffcf",
  "4g11/7g11/2fffdfffffff0fffff1fff8fffff8f0fff8f4fff8f0fffcf3fff9f1fffff0fff8f00f3g12/9f",
  "9bfb8f00f3df45ffffffffbf33g10/21f2cff6f68f00f2ff13f38ff0f28f1ff28f40f28f00f2cf22ff9f11",
  "ffff20f28f10ff9ff2ffff76ff8f13ffffffffdf55ffaff2ffbf33g10/31ffcff6ff8f10ffff11ffaff2ff",
  "bf32ff8f50ffcf54ffffffff9f11ffff30ffcff5f6cff6f6cff4ffcffff6cff4f6cff4f6fffffffff7g11/",
  "5f6cff6f6cffcfefff5f7cff5f6cff4f6cff4f6dffcfecffffedffffffff5f68f03f38ff3f38f01ff8f03f",
  "38f01f3ff55f7aff3f3g18/dg17/8ff1f38f01f38f41f38f01f3ff21f3ff11ffff01f39ff0f68ffafe8f10",
  "ffff02f7ff11f7cf44f6affafebf33g14/cff2f68f00f6ff13f7cff4f68f00f6cf44f68f00f6cf20f69f31",
  "ffff0ff6g120/"]

/-- Packed bitset 63 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask63 : Nat := sunMask% [
  "g18/9g13/dg50/bffffffffdffbffdffbdffffbffdg11/dg17/dg11/dg53/dfffffdfffffdg11/dfffffdg",
  "123/9ffffbg12/bg22/bg35/bffffffbffffbffffffdfffffdfffffdg10/b9g23/9g11/bg59/dffffbffff",
  "fbdg10/bdg101/dfffffdg11/bg17/bf9g11/dfffffffffbfbg33/bfffffbfbfffffdfffffdg11/dg11/dg",
  "21/9fffffdfdfffffffffbg34/bfffffbffdg291/dg77/dg743/bg17/dfbfffffffffdg13/bg41/bg15/df",
  "ffffdg47/bffffbbg35/bfffffbffffbg35/bg14/bg20/bffbg38/bfffffbfffffbfffffbg17/bg258/bg2",
  "3/bfbg33/bfffffbg19/bg15/bg17/bfbfffbfffffffdg45/bfffffbfffffffdfffffdfffffbfffffdffff",
  "fffffdfdffbg12/df9fffdfffffdfdg50/bffffffffdfffdffffbffbfffffdfffffbffbffdg17/9fffffff",
  "ffdfdg11/bg47/dfffdg11/dfdfffffbfffdg23/dfffffdg65/dfffffdg137/dg35/bfffffbg41/bg23/dg",
  "131/"]

/-- Packed bitset 64 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask64 : Nat := sunMask% [
  "g32/dg50/bffffffffdffbffdg279/bg65/bg59/dg11/bg70/bg150/bfdg11/dfffffffffbg35/bfffffbg",
  "13/dg45/dfffffdfdfffffffffbg43/dg291/dg977/bffffbbg35/bg46/bg35/bg41/bfffffbg11/bg503/",
  "bg12/dfdfffdfffffffdg59/dffffffffbg38/dfffffffffdfdg111/dfffffdg251/bg41/bg155/"]

/-- Packed bitset 65 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask65 : Nat := sunMask% [
  "g152/dg59/dg147/dffffbg71/bffffffbffffbg12/dfffffdg47/bg83/dg101/dfffffdg11/bg19/dg11/",
  "dg51/bg65/dfdg53/dg291/dg821/bg244/bg35/bg41/bfffffbg530/dg11/dg77/dg39/dfdg59/dg15/dg",
  "251/dg107/dg131/"]

/-- Packed bitset 66 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask66 : Nat := sunMask% [
  "g18/bg64/bg11/bg264/dg17/bg221/dg137/bg59/bg65/dfffffdg46/bg1122/bg155/bffffbg47/bg630",
  "/dffffbg12/dfffffdfffffdg88/bg120/dg23/dfffffdg209/dg239/"]

/-- Packed bitset 67 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask67 : Nat := sunMask% [
  "g365/bg35/bg47/bg29/bg326/bg110/bfffffbg1202/bg74/bg47/bg35/bg35/bg47/bg29/bg344/bg140",
  "/bg98/bg14/bg600/"]

/-- Packed bitset 68 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask68 : Nat := sunMask% [
  "g122/7ffeg23/eg11/eg41/eff7ffeff7fffff7ffeg143/ag17/efffffedg10/ag41/e9ffffabfffffdfff",
  "fefffffadg10/ag36/bg23/dg17/bfffffdfffffbfffffdg11/dg11/bfbffbg23/eg11/ag18/dg13/bffbb",
  "ffffeffbffag11/edfffffdfffffffbffbbffffbg14/7g11/7ffffffffbg32/bffbffffffbfbffbff7ffbf",
  "f7fffffffffdg13/7g17/7g53/7g11/7fffff7g87/dg23/dg11/dfffffdg155/df7ffefffffeg44/bfffff",
  "ffffdfffffff7fffdf7ffedffffeffffffffbffebf3ffbg54/dg13/7fffffffffbf3ffbff7fffff7fffdff",
  "fffdg154/eg50/7ffffffffeff7g17/bffag14/7g26/edf7g51/dg22/edg10/eg138/dg17/bffffbg32/bf",
  "fbbffffbbffffbg12/dfbffbg12/bfbffag23/eg47/bffffffff3ffabffffbg23/bg122/3ffbg26/7fffff",
  "fffbg32/3ffffffffbfffffbffffffff7g20/bg120/bffffbg26/7fffbffffbg18/dg23/bf3ffbbf7ffbff",
  "ffffdfbfffdf7ffffffffbff7g15/df7fffffffffdf7ffffffffeg32/7g14/effffffdf7ffedg19/bg75/b",
  "g11/bg13/bg134/eg30/dg29/dg35/dg11/dg29/dg10/edg65/dffffedffffeg11/effbffbg26/7g45/bff",
  "ffbff7fffbf7ffbffffffffbffbffffffffbffbg41/eg18/dg23/dg11/dffffefffffedg131/"]

/-- Packed bitset 69 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask69 : Nat := sunMask% [
  "g212/7g152/bg24/dg53/bffffbffffffdg11/dg10/bg36/bg83/bffffbg35/bg35/bbg40/bbg19/7g11/7",
  "g51/bfffffff7g15/dg389/df7g75/dg23/bffffbg78/bffffbg12/dfffffdg509/dg22/bg35/bbffffbbf",
  "fffbg12/dg17/bg85/7g155/7ffbg35/bg41/bfffffbg875/bg26/7g45/bffffbg35/bg96/dg11/dg131/"]

/-- Packed bitset 70 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask70 : Nat := sunMask% [
  "g203/effffffff7ffffffffeg143/bg83/bg17/bg11/bg125/bg35/ag35/bg23/eg17/bg20/7g11/7g59/7",
  "g512/bg83/bg173/eg50/7g11/7g35/7g104/eg11/eg485/bg35/bg32/7ffffffffbfffffbg182/7ffffff",
  "ffbg44/7ffbff7ffbg23/bg20/7g53/7g26/eg257/eg600/"]

/-- Packed bitset 71 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask71 : Nat := sunMask% [
  "g365/bg35/bg47/bg17/bg11/bg326/bg509/bg725/bg83/bg155/bffbg35/bg47/bg1230/"]

/-- Packed bitset 72 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask72 : Nat := sunMask% [
  "g12/dfbdffdfffffdg40/b9fbdg11/dg13/bg11/bg81/dg23/dg146/dffffbfffffbg12/dg16/bg24/bg10",
  "/bdg10/bffffffdg10/bg11/bg89/bg17/bg11/bdg59/dfffffdg53/bffdffffffffdg53/9ffdfffffdg11",
  "/dfffffdg26/dg23/dg35/dfffffdfbffffffffbg29/bg132/dffdffffffffdg62/dffdffdg11/dg37/bff",
  "fdg25/bg27/dg13/bfffdfffffdg26/dffdffffffffdffdffffffffdg44/dffffffffdffdg11/dffdg26/d",
  "g53/dg11/dg17/dfffffdg269/dg53/dg11/dg170/bg65/bfbg35/bg26/bffbg21/bffffbg24/bfbg20/bg",
  "14/bffbg80/bg531/9ffdfbg12/dfffffdg41/9fbdg11/dg14/dfffffffbg11/bffbg78/bg37/bfffdg11/",
  "dffdffffffffdg41/dffdfffffdffdffdfffffdfffffdg212/bg173/"]

/-- Packed bitset 73 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask73 : Nat := sunMask% [
  "g365/bg83/bg17/bg11/bg437/bg29/bg1160/bg35/bg104/bg98/bg536/bg98/bg11/bffbg600/"]

/-- Packed bitset 74 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask74 : Nat := sunMask% [
  "g12/dfbdffffffffdg41/9g14/dg13/bg288/dg53/dg17/dg142/bg66/dg56/dffffffffdg53/9ffffffff",
  "dg11/dg109/bg297/dg67/bfffdfffffdg50/dg53/dg17/dg754/bg54/bg22/bg630/bffdfbg12/dg47/9g",
  "29/dg101/bg56/dg71/dfffffdg386/"]

/-- Packed bitset 75 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask75 : Nat := sunMask% [
  "g110/bg126/dg13/bg65/bg11/bg29/bg11/bg77/bg17/bg11/bg309/dfffffdg10/bdg17/dg16/bffffff",
  "ffbg65/bfffffbg23/bg11/bg309/dg13/bfffdg22/bfffffbdfbg33/dg35/dg35/dg119/dg83/dg47/dg1",
  "91/dg47/dg124/bg65/bg35/bg462/dfbg15/dg11/dfbg273/dg70/bg11/bdfbg600/"]

/-- Packed bitset 76 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask76 : Nat := sunMask% [
  "g449/bg17/bg11/bg326/bg110/bg29/bg368/bg725/bg65/bg35/bg839/bg11/bffbg600/"]

/-- Packed bitset 77 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask77 : Nat := sunMask% [
  "g110/bg260/bg77/bg29/bg371/bg65/bfffffbg35/bg323/bg32/bg1679/bffbg600/"]

/-- Packed bitset 78 in the quad geo6r01neg z certificate. -/
noncomputable def certificateQuadGeo6R01NegZMask78 : Nat := sunMask% [
  "g789/dfffffdg10/bg462/dg40/bfffffbg72/dg35/dg119/dg83/dg239/dg238/bg516/dg370/bg603/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R01NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo6R01NegZMask1
private noncomputable def m3 : Nat := certificateQuadGeo6R01NegZMask2
private noncomputable def m4 : Nat := certificateQuadGeo6R01NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R01NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R01NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R01NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R01NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R01NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo6R01NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo6R01NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo6R01NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo6R01NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo6R01NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo6R01NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo6R01NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo6R01NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo6R01NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo6R01NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo6R01NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo6R01NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo6R01NegZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo6R01NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo6R01NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo6R01NegZMask24
private noncomputable def m25 : Nat := (sunMask% ["g596/dg377/dg59/dg29/dg1085/dg863/dg89/dg495/"])
private noncomputable def m26 : Nat := certificateQuadGeo6R01NegZMask25
private noncomputable def m27 : Nat := certificateQuadGeo6R01NegZMask26
private noncomputable def m28 : Nat := certificateQuadGeo6R01NegZMask27
private noncomputable def m29 : Nat := certificateQuadGeo6R01NegZMask28
private noncomputable def m30 : Nat := certificateQuadGeo6R01NegZMask29
private noncomputable def m31 : Nat := certificateQuadGeo6R01NegZMask30
private noncomputable def m32 : Nat := (sunMask% ["g707/dg515/dg65/dg827/dg251/dg1230/"])
private noncomputable def m33 : Nat := certificateQuadGeo6R01NegZMask31
private noncomputable def m34 : Nat := certificateQuadGeo6R01NegZMask32
private noncomputable def m35 : Nat := certificateQuadGeo6R01NegZMask33
private noncomputable def m36 : Nat := certificateQuadGeo6R01NegZMask34
private noncomputable def m37 : Nat := certificateQuadGeo6R01NegZMask35
private noncomputable def m38 : Nat := certificateQuadGeo6R01NegZMask36
private noncomputable def m39 : Nat := certificateQuadGeo6R01NegZMask37
private noncomputable def m40 : Nat :=
  (sunMask% ["g707/dg515/dg185/dg533/dg83/dg89/dg611/dg653/dg65/dg150/"])
private noncomputable def m41 : Nat := certificateQuadGeo6R01NegZMask38
private noncomputable def m42 : Nat := certificateQuadGeo6R01NegZMask39
private noncomputable def m43 : Nat := certificateQuadGeo6R01NegZMask40
private noncomputable def m44 : Nat := certificateQuadGeo6R01NegZMask41
private noncomputable def m45 : Nat := certificateQuadGeo6R01NegZMask42
private noncomputable def m46 : Nat := certificateQuadGeo6R01NegZMask43
private noncomputable def m47 : Nat := certificateQuadGeo6R01NegZMask44
private noncomputable def m48 : Nat := certificateQuadGeo6R01NegZMask45
private noncomputable def m49 : Nat := certificateQuadGeo6R01NegZMask46
private noncomputable def m50 : Nat := certificateQuadGeo6R01NegZMask47
private noncomputable def m51 : Nat := certificateQuadGeo6R01NegZMask48
private noncomputable def m52 : Nat := certificateQuadGeo6R01NegZMask49
private noncomputable def m53 : Nat := certificateQuadGeo6R01NegZMask50
private noncomputable def m54 : Nat := certificateQuadGeo6R01NegZMask51
private noncomputable def m55 : Nat := certificateQuadGeo6R01NegZMask52
private noncomputable def m56 : Nat := certificateQuadGeo6R01NegZMask53
private noncomputable def m57 : Nat := certificateQuadGeo6R01NegZMask54
private noncomputable def m58 : Nat := certificateQuadGeo6R01NegZMask55
private noncomputable def m59 : Nat := certificateQuadGeo6R01NegZMask56
private noncomputable def m60 : Nat := certificateQuadGeo6R01NegZMask57
private noncomputable def m61 : Nat := certificateQuadGeo6R01NegZMask58
private noncomputable def m62 : Nat := certificateQuadGeo6R01NegZMask59
private noncomputable def m63 : Nat := certificateQuadGeo6R01NegZMask60
private noncomputable def m64 : Nat := certificateQuadGeo6R01NegZMask61
private noncomputable def m64c0 : Nat := certificateQuadGeo6R01NegZMask62
private noncomputable def m65 : Nat := certificateQuadGeo6R01NegZMask63
private noncomputable def m66 : Nat := certificateQuadGeo6R01NegZMask64
private noncomputable def m67 : Nat := certificateQuadGeo6R01NegZMask65
private noncomputable def m68 : Nat := certificateQuadGeo6R01NegZMask66
private noncomputable def m69 : Nat := certificateQuadGeo6R01NegZMask67
private noncomputable def m70 : Nat := certificateQuadGeo6R01NegZMask68
private noncomputable def m71 : Nat := certificateQuadGeo6R01NegZMask69
private noncomputable def m72 : Nat := certificateQuadGeo6R01NegZMask70
private noncomputable def m73 : Nat := certificateQuadGeo6R01NegZMask71
private noncomputable def m74 : Nat :=
  (sunMask% ["g806/bg509/bfffffbg83/bg617/bg17/bg581/bg617/bg101/bg255/"])
private noncomputable def m75 : Nat := certificateQuadGeo6R01NegZMask72
private noncomputable def m76 : Nat :=
  (sunMask% ["g95/bg821/bg29/bg335/bg824/bg35/bg104/bg98/bg536/bg62/bg47/bg603/"])
private noncomputable def m77 : Nat := certificateQuadGeo6R01NegZMask73
private noncomputable def m78 : Nat := certificateQuadGeo6R01NegZMask74
private noncomputable def m79 : Nat := (sunMask% ["g371/bg77/bg29/bg437/bg365/bg887/bg77/bg1350/"])
private noncomputable def m80 : Nat := certificateQuadGeo6R01NegZMask75
private noncomputable def m81 : Nat := certificateQuadGeo6R01NegZMask76
private noncomputable def m82 : Nat := (sunMask% ["g806/bg509/bg725/bg101/bg839/bg615/"])
private noncomputable def m83 : Nat := certificateQuadGeo6R01NegZMask77
private noncomputable def m84 : Nat := certificateQuadGeo6R01NegZMask78

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [38271, 14, 40257, 230813, 37276, 9150, 22353, 127020, 37301, 54805, 82071, 219439, 221441,
    129946, 214866, 203521, 127165, 129874, 202224, 98426, 83132, 54901, 222121, 219449, 153144,
    158923, 322, 35519, 366, 34769, 9439, 103385, 75709, 9394, 38325, 261613, 55049, 85533, 38377,
    275266, 164, 226067, 131065, 9992, 275219, 232368, 456, 9873, 127306, 576, 162338, 163288,
    991, 10935, 23001, 27644, 276314, 302514, 275090, 85391, 91866, 302529, 237912, 64250, 235951,
    209126, 185181, 76489, 23927, 10363, 234877, 131717, 185215, 136679, 240882, 129562, 51326,
    236618, 114342, 127434, 111552, 219658, 236603, 1114, 80404, 31295, 75888, 30190, 63874,
    101119, 247352, 162656, 155589, 104921, 54543, 1565, 234834, 64483, 248939, 101490, 28894,
    53311, 210079, 236211, 236637, 196209, 289145, 1900, 144285, 302551, 302560, 162736, 2669,
    236875, 235523, 51703, 171009, 117883, 236836, 57664, 92097, 131376, 137364, 147457, 12298,
    195416, 56337, 12332, 87402, 232043, 51763, 164959, 28954, 302580, 51821, 121068, 224429,
    57032, 101405, 55692, 81210, 102880, 136917, 261845, 130321, 198188, 191894, 302594, 98890,
    35395, 13369, 58191, 247557, 176891, 223665, 31779, 191375, 106125, 144017, 4574, 66133,
    90248, 261921, 201391, 220211, 43870, 226941, 177629, 2993, 54176, 68705, 78405, 230116,
    106526, 147431, 252473, 132504, 93263, 156413, 29307, 183675, 42905, 138746, 173950, 171613,
    242051, 173977, 175850, 115470, 138815, 115527, 166620, 236795, 78756, 32581, 251164, 102552,
    302610, 202737, 118467, 163663, 283161, 100032, 251059, 234916, 247526, 92299, 67700, 102750,
    110039, 185680, 260773, 176590, 58201, 101738, 235096, 110143, 58399, 93806, 262582, 118290,
    2870, 128406, 224364, 235823, 93892, 52043, 260905, 166350, 159520, 138633, 68630, 177371,
    148133, 192194, 78524, 224370, 86434, 302638, 177642, 256943, 276425, 123125, 113900, 190335,
    171644, 247632, 41952, 132548, 201393, 171678, 15498, 186093, 156507, 115560, 106811, 84016,
    165949, 159636, 81621, 59128, 160701, 138845, 207373, 233456, 204371, 153502, 32849, 160129,
    95055, 236353, 231679, 300405, 302649, 149589, 29473, 95163, 39784, 270469, 302656, 238836,
    186911, 257770, 44990, 264188, 302679, 270551, 302692, 302710, 228133, 123624, 209890, 187051,
    45263, 302730, 193433, 222925, 302749, 95509, 284901, 204621, 302761, 302771, 272268, 276876,
    143650, 86534, 302799, 224266, 17805, 193673, 26430, 232110, 236718, 144041, 236950, 274945,
    204654, 275457, 302808, 302827, 302833, 140602, 270730, 179046, 288054, 302851, 72158, 273794,
    45948, 235283, 228634, 302871, 251553, 302888, 84906, 145784, 18337, 268680, 251634, 286010,
    152440, 302905, 18483, 60354, 191485, 248183, 302925, 273902, 187512, 153416, 302934, 228799,
    302953, 235572, 282436, 60628, 60697, 231849, 223070, 204889, 232051, 302969, 230306, 302986,
    19047, 61208, 54274, 206517, 184080, 224669, 235892, 302999, 303022, 303032, 218081, 168820,
    303050, 34682, 303058, 303085, 280920, 293457, 19763, 272078, 26893, 277462, 241888, 303103,
    183733, 275738, 286387, 146386, 151005, 282890, 303106, 61524, 8829, 277525, 61611, 277562,
    261170, 182690, 169239, 218551, 83056, 180117, 8984, 237238, 225005, 234365, 20274]
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [47, 75390, 37186, 27481, 49460, 30972, 136150, 232488, 85430, 27649, 75787, 82104, 232506,
    235932, 163388, 40945, 100656, 158871, 29876, 22856, 209083, 169982, 29856, 383, 119853,
    63381, 172720, 48317, 235650, 27526, 54882, 127334, 236756, 214368, 27555, 273, 111536, 9754,
    163410, 206929, 50852, 22668, 27676, 34798, 33610, 120008, 690, 206084, 574, 145709, 162703,
    127029, 214957, 86648, 38457, 214835, 224837, 222269, 34828, 170994, 64742, 56196, 120432,
    91771, 41242, 109642, 104387, 64273, 77176, 55739, 10838, 109709, 131771, 80793, 175460, 1443,
    160534, 31330, 53266, 215437, 219999, 56717, 92693, 236855, 131843, 215684, 224400, 262310,
    105280, 186234, 80726, 3706, 133836, 224970, 64012, 34452, 51663, 24269, 89916, 28726, 1570,
    89522, 28142, 63911, 22893, 236698, 31302, 127415, 104379, 230675, 111569, 164715, 88927,
    98536, 32186, 23469, 1271, 10210, 56062, 76652, 41542, 89753, 65762, 170618, 56748, 120926,
    83777, 154273, 234981, 162523, 170683, 176412, 92156, 48527, 195299, 219804, 183578, 120877,
    222538, 215721, 226202, 25297, 39354, 25452, 112590, 14347, 105243, 2736, 32328, 32351,
    303135, 147896, 66824, 185702, 227017, 4443, 237199, 272926, 233007, 128305, 92379, 155341,
    138130, 51509, 101280, 215812, 88522, 106155, 131419, 148008, 232905, 156305, 131865, 4106,
    198024, 28333, 222335, 220288, 118132, 195390, 4756, 77058, 77853, 14124, 99068, 149555,
    103149, 270575, 95376, 238945, 157680, 193658, 236939, 167924, 303139, 228408, 233823, 303157,
    72477, 236647, 273919, 268954, 236960, 303173, 60953, 201424, 158757, 152692, 303197, 303215,
    303217, 130837, 145343, 194449, 236988, 236998, 224749]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [22271, 82041, 91354, 63106, 214848, 98461, 153548, 22399, 31052, 145518, 181298, 35287, 232401,
    112452, 27616, 1172, 81059, 170518, 120302, 132208, 221961, 129579, 136775, 235855, 237226,
    8919]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [9105, 63135, 82041, 63106, 126989, 33537, 22336, 22399, 91354, 127142, 98461, 40843, 34437,
    145518, 164473, 104458, 241186, 103804, 35287, 132208, 303244, 153612, 3569]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [22271, 63135, 214848, 130270, 48284, 127250, 91794, 100778, 28104, 27616, 181298, 31052, 48251,
    164289, 209111, 153538, 23348, 232401, 35287, 104458, 1239, 112106, 132208, 77300, 215321,
    65947, 89689, 7011, 71746, 193695, 128894, 303262, 190946]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22271, 63135, 82041, 126989, 63106, 209091, 22399, 257020, 48251, 164289, 209111, 35287, 1669,
    54044, 104458, 1172, 153612, 7011, 178957, 303262, 190946]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 37186, 40285, 82041, 22336, 126989, 63135, 40843, 60, 85344, 9272, 22399, 33537, 91354,
    30972, 35306, 82104, 232488, 27649, 82154, 29876, 100656, 209083, 55064, 127029, 63381, 27613,
    35287, 103954, 54882, 48317, 127334, 9754, 206929, 214368, 33836, 55157, 215213, 27526, 273,
    80269, 55002, 34798, 574, 34828, 75751, 236557, 120006, 34437, 23528, 38457, 29856, 75657,
    120175, 252631, 10944, 34233, 33602, 226163, 109709, 64742, 134587, 75879, 56196, 10838,
    160534, 10879, 287115, 137194, 77176, 51299, 104458, 222239, 175460, 10214, 81189, 65762,
    31548, 120926, 83777, 262290, 165021, 51783, 236346, 54636, 64012, 24269, 31793, 89916, 1669,
    130293, 22893, 54044, 222222, 111952, 28418, 230675, 80793, 109642, 76652, 41542, 89753,
    64937, 56717, 215452, 165317, 303277, 77337, 28491, 146451, 303289, 200314, 120991, 134663,
    25297, 25452, 153612, 3569, 32328, 32351, 223663, 66824, 233007, 232857, 36367, 232905, 3790,
    102249, 234948, 165571, 3882, 49722, 135290, 129662, 130012, 134314, 121766, 122477, 148176,
    220288, 137908, 90356, 68423, 224473, 25002, 14124, 25965, 165973, 59260, 212407, 149643,
    303307, 303320, 270593, 249825, 178957, 193658, 236411, 124064, 140781, 230764, 236647,
    275206, 18816, 72819, 8318, 303197, 303215, 33249]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [9105, 63106, 54827, 98461, 232564, 119853, 214957, 22856, 136150, 214992, 31004, 224837,
    160451, 236164, 170994, 55611, 35376, 236584, 105280, 214835, 64273, 63911, 91849, 23469,
    10070, 145518, 131148, 219999, 132208, 183578, 147141, 14347, 176864, 148008, 12671, 250537,
    216011, 3894, 132487, 29328, 114974, 77853, 112509, 95135, 223017, 84844, 303157, 152692,
    224749]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [9105, 75390, 63106, 54846, 9390, 89200, 9250, 214859, 54827, 109550, 63623, 119853, 183144,
    214957, 22856, 230858, 214903, 145518, 80418, 170358, 214835, 31004, 160451, 98461, 75742,
    214992, 50821, 35380, 131148, 219999, 225086, 183578, 121654, 103588, 85518, 29328, 160974,
    82491, 166680, 223017, 17981, 84844, 124455, 232117]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22271, 75390, 257020, 63106, 136150, 27555, 22856, 224837, 214835, 163388, 75742, 22668, 23469,
    170618, 105280, 160451, 34452, 64273, 241186, 219999, 225086, 131165, 236855, 236584, 197938,
    183578, 39354, 80967, 105607, 85518, 77853, 303340, 112509, 95135, 303139, 152692, 224749]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22271, 75390, 232090, 257020, 64, 214859, 54827, 109550, 9390, 9250, 230858, 183144, 9893,
    279011, 23092, 75742, 35380, 29328, 160451, 155096, 63911, 10207, 241186, 91849, 170358,
    173098, 81169, 225086, 131165, 197938, 185601, 81378, 253180, 156123, 121654, 87667, 77853,
    303340, 160974, 166680, 303139, 124455, 303347, 224749]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22271, 75390, 257020, 27481, 63135, 127067, 242803, 49460, 130270, 29878, 163388, 48251,
    235650, 232480, 31042, 136150, 27649, 100656, 246920, 118883, 258481, 40861, 169982, 103434,
    120055, 33654, 172720, 34798, 131595, 164289, 275232, 170120, 214368, 127031, 33610, 209111,
    151946, 275755, 27555, 224837, 134065, 41356, 120363, 182997, 91885, 263241, 80578, 111536,
    86648, 206929, 80269, 22668, 34828, 303373, 303388, 144142, 131626, 34452, 38571, 175460,
    1331, 89916, 22893, 55739, 55657, 202454, 64742, 76652, 65762, 236855, 65947, 37254, 77176,
    56196, 89522, 1669, 28142, 63911, 31302, 120564, 91771, 111569, 109709, 134145, 64630, 82351,
    88927, 55765, 219999, 271118, 170618, 83785, 232401, 77337, 234981, 170683, 29019, 262310,
    195299, 51799, 134276, 68827, 224970, 224315, 56124, 236698, 120432, 28418, 104458, 1427,
    1443, 1172, 160532, 23468, 10983, 56062, 112106, 41542, 81164, 56748, 266341, 303393, 153324,
    303277, 226362, 11632, 12339, 92183, 224400, 42181, 120877, 25452, 250949, 131402, 78477,
    224212, 210122, 122459, 66994, 28333, 219872, 303411, 105607, 195390, 122604, 87643, 38088,
    249123, 67200, 177125, 201582, 43677, 94028, 93304, 165872, 190360, 166593, 90356, 57553,
    132187, 135344, 32113, 14124, 176722, 95135, 303433, 300288, 268113, 7011, 178957, 303446,
    193658, 71746, 193695, 303147, 228408, 303462, 128894, 124064, 154820, 275475, 172070, 303484,
    152377, 214726, 303494, 303507, 150218, 145649, 303262, 124358, 124405, 85789, 303527, 201848,
    194044, 273919, 19394, 283925, 303549, 224696, 141396, 275554, 194279, 303555, 248408, 141707,
    158757, 152692, 125907, 303215, 303583, 145343, 27010, 33249]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [37186, 214848, 80537, 232498, 84, 100778, 22856, 29856, 273, 158871, 9484, 27526, 127142,
    275249, 91794, 265744, 240801, 214835, 63381, 48284, 383, 202551, 196596, 690, 173085, 215437,
    28104, 30972, 27676, 48317, 574, 51663, 164727, 181298, 27801, 64012, 75884, 136971, 41242,
    109642, 84075, 98536, 226125, 57727, 215684, 147131, 39354, 200424, 275298, 156395, 170856,
    200950, 270140, 4756, 275726, 125630, 218343]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47, 22399, 209091, 273, 126989, 29856, 22856, 383, 222241, 35306, 232498, 27526, 30972, 75742,
    63381, 690, 214835, 48317, 574, 40997, 209083, 64012, 24269, 64273, 170994, 230675, 80793,
    109642, 215321, 215684, 146451, 147131, 39354, 130012, 222335, 148176, 220288, 133836, 276988]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [214848, 31005, 232498, 64, 84, 100778, 80537, 28104, 136171, 246910, 127107, 29858, 22856,
    89236, 158871, 9484, 251508, 383, 275249, 265744, 240801, 91416, 50753, 80272, 127129, 27676,
    164727, 196596, 28163, 214835, 34845, 55038, 120032, 164339, 84051, 247045, 11111, 10491,
    88423, 181298, 27801, 75884, 41242, 202551, 279011, 222190, 215684, 272835, 155198, 39354,
    275298, 156395, 200950, 270140, 293323, 276988, 300538, 125628, 218324]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [90896, 126989, 64, 80537, 84, 136171, 31005, 127107, 89236, 200154, 383, 222241, 80272, 127129,
    251508, 30972, 275249, 40997, 63653, 196596, 50753, 258385, 28163, 240801, 209083, 63381,
    202551, 164727, 303591, 166070, 253180, 48317, 75884, 136971, 22897, 230675, 241186, 109642,
    279011, 303600, 303622, 121924, 24456, 103569, 49985, 275299, 29279, 133836, 251273, 276988]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22271, 75390, 82043, 257020, 27485, 63135, 126989, 64, 22432, 22399, 209091, 49460, 29878,
    209083, 214859, 48251, 27649, 232480, 100656, 113755, 120055, 63381, 127029, 164386, 136171,
    48317, 9893, 40997, 151946, 235650, 75742, 75992, 209111, 134065, 91885, 80269, 173098,
    222241, 127334, 202553, 279011, 303591, 38457, 55739, 241186, 236855, 260707, 51692, 1669,
    22897, 109642, 53281, 56717, 82578, 57705, 54636, 56196, 130293, 63911, 222222, 104379, 28418,
    10834, 230675, 222239, 111569, 183520, 1427, 38724, 1535, 65762, 303277, 101036, 132245,
    253180, 129662, 68256, 275299, 29279, 43677, 190360, 106777, 99798, 303340, 134587, 104458,
    88923, 81156, 120926, 28216, 77337, 197938, 146451, 220089, 24456, 25452, 37391, 80967,
    185601, 153612, 131402, 36245, 135294, 165728, 130012, 53471, 275122, 68799, 219872, 303411,
    220288, 122604, 81482, 83977, 105646, 87643, 152249, 303640, 249123, 67200, 173934, 85710,
    94028, 143399, 134680, 285226, 105736, 165872, 303659, 85518, 81560, 87667, 57553, 14124,
    283040, 127967, 25965, 4804, 165973, 7011, 178957, 135522, 303139, 241414, 124064, 45766,
    277017, 303507, 271819, 140781, 163197, 303668, 236647, 194044, 245363, 124755, 60465, 190946,
    124897, 262080, 19394, 303693, 194327, 49208, 248408, 218343, 303705, 33249, 260218]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47, 40843, 30972, 90896, 136150, 40861, 33537, 232498, 170153, 214368, 224837, 163388, 34798,
    64742, 206929, 273, 22668, 34828, 86675, 65947, 27555, 246920, 27526, 172720, 35287, 137194,
    175460, 182997, 164289, 33610, 574, 100810, 28726, 64273, 109709, 160532, 10210, 252631,
    41542, 219999, 131165, 48527, 183578, 120877, 105280, 105607, 148176, 59260, 303433, 303446,
    228962, 239564, 275554, 224749]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 37186, 40843, 113770, 33537, 22336, 75486, 9250, 232090, 109550, 183144, 35380, 27613,
    181305, 206929, 55002, 75879, 91354, 273, 35287, 137194, 236346, 89916, 51299, 226163, 175460,
    91849, 10210, 64742, 120175, 81169, 81189, 83777, 81378, 156123, 121654, 28598, 148176, 90356,
    303435, 236411, 303715, 124455, 303741]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [75486, 84, 90896, 248672, 113770, 40861, 136148, 127107, 200154, 34798, 153126, 41356, 31005,
    258385, 63653, 246920, 258481, 163388, 131595, 170120, 242803, 275232, 206929, 28163, 214368,
    222190, 27555, 27526, 251508, 172720, 64742, 263241, 182997, 80578, 127129, 22668, 160532,
    34828, 144142, 219999, 65947, 50753, 164289, 120564, 82351, 202456, 41542, 303622, 226362,
    247390, 164045, 94159, 28598, 114937, 303433, 300288, 71746, 214726, 303494, 275554]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [102192, 37186, 40843, 29834, 22336, 90896, 113770, 136148, 152982, 232090, 258481, 33537,
    146370, 242803, 183144, 75486, 27613, 181305, 84, 246920, 185091, 127129, 55002, 64742, 65947,
    94159, 31005, 200154, 120564, 1244, 160532, 81169, 81189, 303622, 42181, 81378, 28598, 148176,
    136780, 128645, 217394, 287915, 236411]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [75390, 47, 235625, 37186, 82041, 22336, 63135, 82069, 134806, 22410, 63141, 109550, 83132,
    230858, 119855, 40843, 127086, 214859, 153144, 392, 33537, 130270, 203521, 31571, 34767,
    224045, 29876, 75738, 55002, 104127, 113755, 232090, 22780, 235644, 53928, 27613, 127165,
    38325, 55023, 33641, 50821, 34437, 63623, 9893, 574, 181290, 55274, 200166, 183144, 35360,
    261455, 257204, 249210, 279011, 127382, 91825, 41164, 64728, 191595, 230892, 127450, 109642,
    170358, 184858, 75879, 63977, 236618, 170320, 10311, 234842, 134145, 35380, 99668, 206084,
    55300, 31391, 35654, 38475, 89327, 3224, 64154, 226163, 223589, 64526, 103997, 111552, 111952,
    88923, 10879, 56082, 82381, 1114, 130293, 55961, 27861, 101119, 22897, 222222, 91849, 37946,
    23607, 64012, 155261, 89402, 222239, 183520, 83332, 242221, 1101, 10210, 23927, 56062, 134587,
    30190, 55853, 1013, 56717, 90004, 31548, 236272, 66517, 120789, 104668, 129601, 11249, 165467,
    12402, 121992, 11988, 127650, 42427, 53434, 211808, 57199, 105956, 253180, 31931, 147373,
    36245, 186185, 226405, 66726, 115149, 237326, 103588, 232817, 32351, 37633, 31779, 272992,
    210635, 222578, 138570, 147998, 137590, 64823, 156032, 154078, 232576, 42031, 272827, 2298,
    65219, 65742, 279793, 81164, 39188, 211051, 65762, 215977, 207187, 98677, 127729, 170638,
    120773, 303277, 81227, 25206, 65783, 83677, 152765, 261845, 286887, 38952, 65412, 302551,
    200314, 120974, 65927, 203671, 56496, 224438, 87220, 49692, 33924, 235785, 296885, 36214,
    77444, 36011, 241226, 57984, 115028, 112520, 231748, 25460, 226822, 192268, 25565, 153612,
    203681, 293888, 58172, 231488, 231764, 176590, 94169, 105312, 191375, 303750, 235119, 144031,
    66133, 122307, 185781, 105450, 159582, 303769, 148133, 68758, 78434, 53471, 303778, 303799,
    238229, 303814, 148176, 135323, 57524, 78758, 236346, 53017, 121919, 128666, 25045, 48985,
    181638, 166680, 112069, 88964, 190068, 196241, 11159, 35877, 35896, 77256, 185865, 156051,
    28831, 303838, 215284, 34953, 215306, 248939, 101490, 81189, 56289, 92097, 131376, 162414,
    185249, 2450, 209172, 261282, 43139, 2016, 236750, 65405, 120835, 102880, 173768, 186132,
    129587, 121026, 87415, 166232, 29046, 114247, 303855, 130041, 80967, 13278, 153776, 121654,
    147599, 39465, 110069, 222459, 77573, 122246, 58828, 105411, 231783, 87511, 43870, 122410,
    171446, 129662, 165754, 106378, 287282, 303411, 133782, 122584, 87667, 183695, 303859, 101834,
    25943, 67473, 25002, 136795, 127967, 59128, 133850, 203726, 113052, 25060, 76879, 105089,
    188856, 156091, 137359, 81263, 154303, 261858, 165021, 177227, 99663, 81378, 189067, 14378,
    39455, 222442, 226440, 243380, 114554, 253225, 215910, 161812, 159636, 25965, 201489, 160974,
    207373, 303885, 12951, 115008, 148335, 160744, 279120, 241696, 90463, 303892, 192450, 303910,
    237349, 303930, 303938, 115754, 106971, 110412, 238477, 115818, 303955, 156894, 106996,
    303976, 303984, 304005, 177872, 304021, 196291, 15770, 287394, 216380, 304037, 177926, 279942,
    216402, 304062, 99140, 192639, 100141, 190465, 304072, 211153, 148836, 198589, 171821, 16316,
    304080, 225937, 202808, 192848, 304111, 204255, 91196, 304119, 70147, 70175, 304139, 70204,
    304155, 204273, 139735, 291302, 224231, 304161, 107519, 149024, 157342, 304177, 276744,
    236353, 257491, 204399, 193247, 304204, 128693, 304219, 244740, 296768, 17373, 59470, 6051,
    208313, 287783, 304235, 303307, 304253, 251373, 304264, 71286, 178853, 157412, 209609, 302708,
    289134, 238927]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [270593, 123624, 304282, 123680, 304301, 123835, 123876, 167873, 144633, 304313, 45570, 304328,
    149912, 160235, 34666, 241414, 304338, 124064, 304363, 289723, 196456, 7455, 7466, 72460,
    7504, 304382, 303715, 233835, 179175, 168424, 262615, 273859, 18383, 304387, 212810, 304403,
    301835, 187372, 236647, 304424, 60295, 273872, 245363, 304435, 140875, 304457, 187430, 184062,
    141043, 304475, 235572, 96260, 232117, 286134, 83016, 262072, 273956, 283740, 198902, 304486,
    153851, 304508, 282013, 304512, 304529, 125098, 304550, 179586, 240932, 304568, 8819, 169167,
    277531, 277549, 304588, 174985, 304603, 20158, 153885, 304612, 136446, 304628, 83056, 20216,
    8984, 274222, 36910, 175029, 73788, 303741, 182718, 274980, 304654, 304657, 304675, 304697,
    97518, 304719, 97523, 223243, 182808, 304735, 229486, 304738, 304755, 196025, 239794, 188192,
    40000, 304771, 197177, 274307, 20631, 194564, 40079, 210548, 304796, 234532, 231619, 230983,
    142164, 251483, 304806, 180606, 304825, 288650, 231032, 304835, 47635, 184545, 304856, 180901,
    108923, 117537, 304878, 219158, 304895, 185040, 304898, 182949, 304918, 50170, 113693, 117630,
    129276, 151864, 136107, 301640, 133554, 169882, 205638, 129348, 195237, 75328, 52498, 49412,
    63016, 230612]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [14, 38271, 9105, 22307, 40257, 127044, 54805, 37301, 37276, 54827, 22399, 91354, 221441,
    127029, 60, 127020, 27653, 22278, 82104, 52939, 9390, 75593, 82154, 209083, 9272, 89200,
    214866, 126989, 103804, 200145, 98424, 9439, 85344, 129874, 273, 27644, 9752, 75667, 75992,
    206929, 33602, 9250, 34769, 133973, 214903, 75751, 48317, 86272, 35287, 231700, 10944, 131148,
    161254, 127334, 100656, 23092, 158923, 31004, 80269, 77337, 29328, 131717, 31793, 80404,
    82329, 54543, 170989, 1669, 10834, 129562, 230675, 104458, 28894, 191625, 78085, 120926,
    147457, 165317, 28491, 162530, 229991, 304941, 2669, 51783, 236297, 137804, 188989, 25297,
    200933, 32328, 66828, 232857, 192339, 36367, 135290, 54176, 171433, 68705, 226624, 78405,
    4025, 130012, 122477, 147431, 90356, 15006, 14124, 163675, 283161, 82489, 232110, 17981,
    217800, 124455, 7803, 168485, 248244, 231847, 228833, 231869, 231924, 33218, 33249, 20236,
    234365]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [54882, 54846, 75486, 35519, 9971, 48303, 22353, 29856, 215213, 30972, 35306, 214992, 131155,
    63331, 172720, 209110, 136679, 64483, 80418, 88929, 81169, 83777, 183578, 138111, 176864,
    33961, 3569, 3187, 118467, 228055, 228664, 97428, 146359]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [221761, 27447, 230813, 90924, 54846, 80252, 27675, 9971, 214992, 88929, 10917, 131155, 121737,
    228055]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [221761, 257020, 230813, 90924, 50753, 80252, 35519, 27675, 215006, 99701, 82578, 57740, 159439,
    253281, 121764, 95055]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [221761, 257020, 230813, 90924, 80252, 27675, 215006, 99701, 693, 10917, 236197, 286866, 121737,
    228055, 304946]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [14, 38269, 221761, 9105, 22307, 127044, 230813, 54805, 54827, 91354, 37301, 75486, 75463, 9346,
    52939, 75593, 9728, 126999, 151917, 31430, 30987, 22432, 63210, 82154, 89200, 27501, 209083,
    63106, 27644, 98424, 75992, 22278, 119888, 85344, 75667, 9272, 27675, 10917, 31004, 30972,
    31126, 75702, 231716, 126989, 9301, 273, 129874, 158923, 214903, 215006, 231395, 98440,
    222162, 209110, 260715, 28890, 9250, 131717, 38570, 1543, 101405, 1137, 23879, 99701, 76429,
    86833, 88929, 155247, 39161, 231420, 231439, 57740, 2474, 101528, 232043, 31872, 197935,
    128086, 286856, 231463, 226756, 200360, 286866, 51492, 230920, 189120, 14521, 195441, 235796,
    105382, 121737, 4025, 32879, 248244, 60697, 217917, 245610]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat := [27447,90924,37276,22399,54846,33602,9971,27738,232110]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [54780,60,27447,54846,103804,31273,34828,202193]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [257020, 90924, 37276, 22399, 75505, 693, 191625, 77337, 283365]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [54780,90924,34188,75505,94159,303435]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22271, 14, 38271, 29834, 230813, 257020, 22353, 54805, 75486, 37301, 64, 37276, 127020, 127029,
    22399, 98424, 214866, 209083, 75505, 113770, 75657, 9272, 63636, 23092, 9394, 90950, 80269,
    33694, 126989, 9250, 219449, 22432, 75992, 275090, 23001, 322, 127306, 127330, 100656, 232368,
    163217, 161254, 50753, 693, 120194, 173098, 22975, 133973, 38457, 80252, 260715, 1669, 80404,
    202553, 81169, 77337, 2571, 105928, 58020, 165949, 240882, 51309, 24296, 114342, 257065,
    144864, 191625, 92756, 197938, 2588, 28976, 56444, 102958, 111659, 226736, 122063, 164058,
    135290, 130012, 253281, 111301, 129700, 303340, 14124, 283040, 164085, 153632, 118155, 165127,
    283161, 112506, 165973, 157650, 178957, 287915, 153519, 124455, 124897, 221167, 184105, 61693,
    47337, 141830, 20274]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22307, 88371, 9439, 206929, 27653, 40257, 22278, 221441, 136148, 35519, 9150, 54827, 27485,
    129874, 27675, 91354, 273, 48317, 171433, 68705, 90356, 118467, 304970, 217800, 168485,
    146359]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [221761, 40257, 22278, 22307, 54827, 127044, 75667, 27675, 10917, 94159, 121737, 171433, 228055,
    146530, 217394]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [88371, 40257, 232480, 9150, 202224, 136148, 221441, 35519, 27485, 246920, 48249, 91354, 347,
    160916, 49621, 49008, 38571, 56124, 136679, 303622, 78796, 128645, 217394, 193673, 304970]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [88371, 9150, 27501, 136148, 231395, 22278, 75441, 54827, 127044, 246920, 48249, 86709, 49621,
    10917, 27485, 91354, 63219, 347, 155096, 120164, 67551, 27675, 55712, 136679, 55620, 54005,
    229991, 42181, 121076, 200360, 15006, 3125, 217394, 182431, 168485, 158213, 304991, 305003]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [22271, 75413, 261384, 22307, 22292, 29834, 230813, 257020, 22353, 127044, 22278, 64, 54827,
    91354, 75486, 27501, 75505, 100656, 50753, 31004, 22399, 126999, 100685, 131040, 170271, 347,
    27904, 158855, 63219, 22432, 113770, 75702, 27675, 54856, 232523, 85344, 23092, 99553, 27710,
    75773, 181363, 195250, 129874, 161254, 86709, 9250, 30972, 231395, 30204, 23726, 176314, 693,
    10917, 173098, 133973, 76687, 251611, 1368, 51309, 130284, 129466, 48377, 170519, 54005,
    120164, 166693, 130308, 89991, 77337, 198166, 153199, 257638, 77161, 55588, 252674, 34452,
    1352, 80315, 260715, 57641, 10427, 1669, 1137, 30141, 55739, 104481, 134939, 86833, 31333,
    23150, 170398, 164646, 64420, 64793, 185450, 173349, 114314, 81169, 231420, 28890, 285174,
    31872, 48516, 197938, 90085, 136985, 39222, 128086, 2588, 2669, 165449, 57874, 98697, 121525,
    252733, 276334, 102958, 111659, 231463, 305011, 128189, 147515, 200360, 58020, 121737, 171433,
    201696, 283116, 78421, 129676, 42756, 122526, 15006, 177470, 156002, 283040, 284577, 67551,
    82489, 236113, 305025, 242663, 154497, 100445, 253540, 305054, 305067, 305084, 232201, 305097,
    217059, 123851, 178934, 153661, 217394, 298282, 145110, 248030, 305105, 305133, 124455, 7784,
    305136, 168485, 195910, 305152, 158818, 305173, 305184, 255584, 199831, 126687, 305210,
    194935]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [38269, 14, 221761, 37276, 127020, 37301, 75463, 98424, 209083, 75667, 322, 75992, 183195,
    33686, 123032, 146530]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [38269, 54780, 221761, 75463, 98424, 63210, 75667, 9346, 1406, 121618, 178682]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [14, 88371, 37276, 105, 127129, 63636, 34188, 127029, 75992, 33686, 75441, 126989, 98424, 9272,
    34172, 83522, 37854, 127020, 54805, 54925, 265795, 9150, 80404, 55712, 101084, 41320, 103460,
    83761, 257597, 29187, 207501, 111301, 123032, 106829, 3125, 160723, 182431, 305221]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [221761, 88371, 52738, 35503, 9123, 102355, 34188, 105, 54573, 236, 75399, 37854, 75441, 63106,
    22417, 103460, 4033, 55712, 41320, 98536, 35568, 1507, 251111, 92633, 102811, 24473, 29187,
    123032, 182431, 287997, 288796, 305247]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [38271, 14, 90896, 257020, 63135, 27485, 49460, 126989, 64, 84, 248672, 127067, 246910, 29878,
    163388, 127107, 203521, 242803, 202224, 246920, 249176, 164, 48251, 31005, 127129, 127290,
    34883, 86782, 86272, 55023, 34798, 235932, 33836, 392, 31080, 22668, 53928, 63283, 89236,
    275219, 54901, 27801, 275266, 241986, 163288, 55113, 258385, 9920, 55201, 136171, 134131,
    131065, 64534, 55582, 80269, 75992, 279011, 33694, 41339, 263241, 303600, 305251, 272811,
    201543, 164572, 23528, 10491, 222190, 76822, 64090, 260732, 265795, 164670, 127398, 120564,
    101119, 120411, 236603, 134587, 104919, 111569, 247051, 236618, 28142, 27861, 55739, 22897,
    82351, 10115, 51326, 120756, 220089, 130321, 260707, 56124, 103918, 114344, 10834, 303622,
    56748, 128049, 303393, 226362, 261282, 81263, 102894, 51763, 221818, 262172, 261858, 202494,
    286856, 183216, 56493, 137804, 28726, 183520, 112106, 101490, 2347, 185230, 258106, 303269,
    251148, 2505, 101564, 152765, 262293, 138016, 146977, 137701, 41664, 3521, 65947, 181657,
    36203, 65997, 2112, 51692, 1101, 53297, 29019, 160532, 236196, 162656, 25508, 15248, 253180,
    94159, 57216, 192268, 103569, 256293, 111679, 137862, 39417, 236304, 209310, 247586, 224880,
    83714, 175742, 220180, 191946, 3854, 115276, 155344, 12676, 59023, 207501, 177031, 303411,
    67128, 24114, 48875, 122604, 81482, 177642, 42878, 123161, 225928, 266754, 190335, 171644,
    122651, 93304, 138798, 186093, 106694, 106751, 190360, 166587, 3108, 224477, 262282, 25941,
    305267, 53017, 210240, 289304, 128686, 113058, 177251, 138420, 251059, 25565, 305295, 34995,
    251085, 147911, 112659, 57335, 43375, 237191, 186047, 128305, 101738, 235096, 43397, 261502,
    128360, 176954, 15431, 234948, 171343, 3816, 165601, 119190, 52043, 260905, 106286, 3918,
    49985, 238229, 224370, 14837, 220263, 41898, 53231, 270216, 118941, 123076, 230734, 183675,
    220321, 173950, 171613, 165071, 92433, 122693, 211616, 122794, 68827, 166620, 110330, 106777,
    32113, 148252, 198124, 136780, 29412, 128645, 4793, 176732, 186805, 244704, 303435, 305299,
    86123, 305324, 300288, 268121, 6201, 103651, 305339, 71286, 196385, 213908, 305359, 305366,
    251388, 261573, 305385, 249871, 258040, 6584, 6597, 261333, 272421, 258130, 212552, 256643,
    305400, 7011, 176012, 220742, 305416, 71746, 144633, 287915, 305436, 167977, 276975, 254446,
    305448, 305463, 145129, 72082, 273735, 277039, 79340, 279003, 152787, 288114, 305486, 266497,
    196324, 305491, 124316, 270059, 273819, 195827, 235283, 7466, 273828, 60092, 7557, 245254,
    187286, 193972, 30689, 251644, 262615, 259836, 72499, 60265, 228719, 258175, 79519, 179240,
    72636, 251003, 305518, 262503, 155160, 279184, 212863, 305531, 179464, 96350, 305544, 212972,
    304508, 290356, 46356, 249964, 269133, 274045, 305554, 154899, 35175, 277252, 305569, 168606,
    264373, 305590, 282182, 8303, 239357, 231579, 254884, 305605, 305623, 202355, 168746, 158569,
    257822, 46718, 262080, 84960, 134752, 260097, 145695, 213074, 293236, 305640, 46938, 141396,
    81936, 90825, 286263, 141499, 282683, 194327, 305648, 305674, 305689, 278928, 19919, 305698,
    277507, 224912, 305721, 305734, 255163, 261170, 97293, 145801, 33211, 73696, 281145, 224995]
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [75390, 22271, 230813, 37272, 9150, 129946, 214866, 37301, 161551, 82071, 127165, 98426, 232003,
    258481, 27555, 127031, 80272, 50753, 219449, 113778, 232480, 91420, 170271, 53979, 153126,
    38391, 164289, 9439, 151946, 172720, 275249, 170105, 206929, 136150, 131595, 200166, 85339,
    279050, 31042, 251508, 120032, 196596, 41356, 91885, 131626, 28163, 237912, 113809, 35289,
    214368, 75709, 27644, 303373, 120363, 155183, 303388, 86317, 48389, 89402, 164725, 1114,
    75884, 55970, 39149, 1064, 202551, 11111, 23693, 12298, 12339, 262310, 88423, 131717, 83303,
    31295, 10150, 38707, 56196, 1669, 24281, 120432, 111552, 109724, 41242, 1172, 30190, 37950,
    10983, 170618, 181410, 81210, 236855, 101574, 170683, 271311, 247390, 224400, 31896, 260804,
    24456, 121621, 15498, 224315, 1565, 236698, 251611, 104379, 28418, 1427, 134145, 64630,
    136917, 76429, 56018, 55765, 117883, 1535, 41542, 65762, 38785, 232401, 153324, 92756, 29005,
    92183, 302560, 241572, 2669, 120877, 302588, 236875, 25452, 80716, 247185, 13203, 250949,
    202603, 131402, 114470, 302594, 181583, 78477, 224212, 122459, 192020, 222050, 13825, 89033,
    36458, 156413, 42905, 43677, 94028, 201599, 173977, 165872, 166593, 39701, 84016, 3152,
    132618, 128609, 165939, 67533, 70915, 305756, 289332, 149589, 251273, 268131, 178790, 178957,
    209721, 276990, 305762, 220889, 150218, 303262, 305790, 158098, 124356, 124405, 145214, 79459,
    7744, 194044, 179259, 305799, 18483, 60354, 254665, 305815, 179310, 305834, 163903, 124897,
    46862, 303048, 280912, 293457, 206279, 305847, 303693, 146344, 275586, 189703, 143781, 305858,
    141707, 145312, 158759, 152692, 303583, 34092, 305878]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [232081, 83132, 258499, 22353, 54805, 50907, 80537, 28104, 127306, 219439, 129874, 82051, 75849,
    38325, 127142, 63357, 224837, 55038, 275232, 265744, 240801, 100656, 40857, 27649, 153144,
    34845, 175462, 182997, 80578, 222146, 27676, 383, 181298, 134065, 32162, 219652, 64742, 64250,
    37254, 164339, 9992, 22893, 91771, 202454, 235951, 275090, 275794, 144159, 243477, 29227,
    122634, 278003, 270349, 211399, 293323, 152397, 245013, 273917, 300538]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [40257, 127020, 22353, 28104, 54805, 127306, 83132, 129874, 38325, 209083, 55038, 249248, 27649,
    153144, 224837, 83101, 91556, 9908, 275232, 182997, 100656, 232368, 265744, 80578, 200154,
    9508, 175462, 202454, 305894, 173207, 226941, 50236, 127546, 22893, 230675, 75888, 241186,
    104555, 275090, 302529, 77337, 302551, 132245, 100032, 54176, 278003, 14894, 133821, 273917,
    224696]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [88371, 232081, 28104, 258499, 54805, 50907, 75849, 82049, 54928, 127142, 63357, 34199, 158871,
    275232, 265744, 41299, 240801, 222146, 98461, 9508, 55038, 202454, 55299, 181340, 182997,
    243324, 83101, 80537, 34845, 50236, 23231, 101438, 175462, 164339, 9992, 127546, 22893, 10253,
    91771, 32186, 48377, 104555, 252636, 137434, 3486, 243477, 29227, 171561, 122634, 278003,
    203369, 270349, 211399, 59061, 152399, 245046, 279103]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [46, 75486, 201522, 54928, 127020, 82049, 75849, 55038, 249248, 52939, 258499, 34199, 83101,
    9508, 22735, 55299, 222146, 50236, 91556, 23231, 200154, 164755, 10544, 77196, 10253, 28408,
    241186, 104555, 152882, 137434, 215720, 243477, 164045, 249310, 247537, 128241, 29227, 133821,
    273917]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [75390, 22271, 29834, 230813, 37276, 9150, 127020, 22353, 75505, 75486, 201522, 37301, 82071,
    200154, 232090, 98426, 80272, 258481, 50753, 113770, 153126, 9508, 136148, 127306, 185091,
    50236, 91556, 63636, 131595, 232003, 23001, 22735, 120032, 200166, 41356, 27644, 249248,
    190027, 120023, 202456, 275090, 305894, 31464, 1114, 230675, 262310, 56196, 234834, 101405,
    75888, 104555, 30371, 3424, 2588, 3448, 160916, 10150, 1669, 103997, 89541, 111552, 249230,
    28418, 171009, 104458, 249247, 64483, 1427, 241186, 56062, 121924, 12339, 302588, 51261,
    122063, 226941, 278002, 14894, 14897, 94028, 173977, 115560, 49751, 303885, 127434, 104379,
    37946, 152882, 207187, 247352, 77337, 28997, 154303, 80697, 24456, 102958, 164045, 185601,
    159439, 247185, 15294, 279299, 247537, 302594, 165728, 28598, 78477, 88558, 122459, 128541,
    87620, 34031, 171583, 222050, 13825, 114815, 123176, 36458, 305913, 156413, 29307, 32072,
    152262, 132153, 43677, 287355, 305930, 114937, 166593, 29385, 36482, 33823, 3152, 78796,
    59141, 284577, 160974, 67533, 170948, 70915, 236353, 157650, 217394, 178957, 174467, 7216,
    124064, 303484, 179046, 220889, 99321, 245046, 233835, 305944, 7744, 124643, 194044, 60354,
    266263, 305826, 124897, 274136, 96983, 281722, 305858, 151036, 131564, 305957, 262198]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [22399, 54805, 40257, 221441, 113755, 91420, 127029, 209083, 129874, 9439, 120055, 91885, 83132,
    232368, 9908, 219449, 232480, 127165, 170105, 151946, 214866, 275249, 235951, 206929, 214368,
    80578, 34199, 31042, 224837, 164289, 11111, 196596, 28163, 237912, 153144, 75709, 136917,
    155183, 86317, 12298, 247390, 100656, 172720, 131717, 202553, 30190, 219999, 302551, 92183,
    236875, 80967, 43870, 130012, 105736, 268131, 18483, 303048, 293457, 206279, 305847]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [52513, 88371, 91354, 82043, 75441, 40257, 113755, 127029, 143015, 214859, 232480, 85312,
    153107, 214866, 170153, 22399, 80252, 164344, 54805, 219449, 164386, 153144, 347, 11111,
    12298, 43870, 83132, 209083, 131717, 136917, 55853, 92756, 302551, 28932, 28976, 80967,
    128241, 29187, 159636, 160701, 286010, 245363, 262058]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [46, 91354, 83101, 40257, 127031, 91420, 85312, 258499, 183144, 206929, 251508, 127165, 9439,
    11111, 214368, 54928, 75709, 86317, 35330, 12298, 34199, 31042, 219449, 164289, 146667, 86646,
    164725, 196596, 172720, 85339, 23231, 10544, 51703, 50939, 109724, 136917, 63987, 226118,
    98686, 153324, 173755, 154124, 247390, 92183, 114470, 128241, 114753, 254131, 264093, 268131,
    251404, 305799, 8477, 303048]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46, 88371, 91354, 113755, 85312, 75441, 22399, 63219, 214859, 104127, 170153, 86709, 80252,
    164344, 214368, 347, 22886, 40843, 54928, 146667, 86646, 261947, 252674, 101074, 39149, 41320,
    63987, 164725, 11111, 133982, 28932, 28976, 31888, 80967, 128241, 122410, 29187, 122551,
    39701, 305980, 262058, 303050, 305986, 158822]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 22271, 88371, 37272, 37301, 83101, 127031, 258489, 33735, 80272, 22794, 29913, 261613,
    258507, 127165, 91504, 50753, 127142, 82069, 75849, 170271, 200154, 82049, 55038, 127084,
    9508, 164289, 50236, 34199, 232003, 179, 262245, 120023, 206929, 31042, 54928, 113809, 9835,
    214368, 127475, 100725, 75709, 34845, 9439, 134857, 85339, 213701, 55299, 23231, 130398,
    120380, 136148, 35289, 242876, 31464, 222146, 251508, 249276, 86317, 164755, 11111, 1669,
    91771, 134145, 41242, 104555, 1114, 10544, 24281, 104962, 120586, 28408, 109724, 64487,
    136919, 83331, 164725, 56018, 232401, 236855, 42132, 2588, 243324, 2627, 247390, 262310,
    243477, 161570, 166795, 28311, 58539, 114753, 133821, 83303, 224315, 136198, 31295, 10150,
    75884, 56099, 38707, 51703, 77196, 101438, 48389, 39149, 10253, 251611, 111552, 104458,
    241186, 84075, 76428, 55830, 63987, 48377, 37950, 170506, 23693, 1535, 41597, 98686, 127626,
    191629, 170618, 181410, 249467, 215320, 153324, 247117, 173755, 78112, 252715, 170683, 12339,
    92183, 38968, 31888, 154303, 2669, 260804, 130480, 121608, 122032, 80716, 249310, 58059,
    207257, 247537, 112453, 181583, 276399, 262590, 232750, 165591, 58874, 253400, 138601, 13513,
    84238, 306014, 84249, 57441, 146003, 121692, 41834, 159520, 243653, 101332, 51553, 122361,
    121722, 258840, 110218, 37451, 78477, 29227, 106490, 68154, 118383, 59061, 24940, 24179,
    48941, 67533, 6680, 262433, 306020, 210433, 280507, 276990, 306044, 306048, 305790, 124356,
    124405, 145214, 163028, 262455, 179184, 262477, 251404, 179259, 262490, 124721, 254665,
    305826, 187477, 259902, 264448, 46609, 278270, 125426, 53772, 306068, 20204, 262198]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [75390, 9150, 232081, 161551, 98461, 155203, 41299, 50907, 80537, 27617, 164339, 98426, 27565,
    172720, 200166, 145491, 76341, 224400, 86646, 104379, 55846, 117883, 12298, 121393, 24421,
    215720, 38904, 174467, 18483, 60354, 179310, 163903, 303583]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [75390, 9150, 29832, 127020, 9123, 201522, 75486, 230813, 98426, 172720, 86646, 200166, 103501,
    56196, 104379, 55765, 128541, 174467, 194044, 60354, 303583]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [75390, 29832, 40843, 9123, 232081, 48284, 145501, 75486, 27565, 153567, 86646, 164339, 224400,
    118133, 27617, 55765, 170359, 28754, 120399, 163114, 249080, 121393, 261534, 160694, 60118,
    262635]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [34144, 9150, 29832, 9123, 127020, 85312, 75441, 75486, 40843, 158871, 48284, 91354, 86004,
    153567, 175640, 104379, 230675, 54381, 86646, 121393, 306093, 58448, 128541]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 88371, 90924, 29832, 75441, 127020, 9150, 91354, 54797, 33617, 217, 75486, 85312, 40843,
    83101, 52939, 29913, 258489, 80272, 29963, 82069, 50753, 200154, 409, 136148, 9508, 80252,
    86646, 54595, 179, 50236, 9835, 120023, 206929, 214368, 85533, 532, 243100, 34199, 54928,
    27644, 347, 9439, 23231, 86317, 22742, 134855, 86004, 226092, 76489, 31464, 82049, 22616,
    64545, 226118, 133982, 85832, 85331, 252674, 109724, 11111, 1669, 22886, 127434, 64487,
    136919, 64526, 288954, 146667, 101074, 24281, 104379, 249230, 63991, 164725, 236835, 173740,
    101510, 83517, 28932, 12339, 31888, 154303, 261947, 103501, 160916, 75884, 56196, 77196,
    83728, 39149, 103997, 10253, 28408, 249247, 104481, 1427, 241186, 104555, 23693, 152750,
    133702, 211051, 152882, 306104, 78112, 2588, 11208, 92183, 38968, 243341, 185540, 302588,
    80922, 24456, 138395, 131991, 164045, 122063, 159435, 135180, 247537, 128241, 176562, 260773,
    52584, 58271, 58283, 99787, 232750, 250542, 13513, 84238, 58448, 84249, 258824, 258840, 48606,
    78477, 128541, 251160, 15030, 145733, 39701, 78796, 77867, 67533, 170948, 59647, 17538, 71553,
    279271, 306044, 305790, 7744, 194044, 179259, 262058, 124897, 306122, 306137, 282640, 223136,
    8477, 205014, 141450, 257005, 151036, 262198]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [75390, 22271, 230813, 9123, 127031, 31042, 75849, 251508, 222146, 127165, 75709, 22735, 76428,
    170683, 114753, 129858, 10544, 48389, 230675, 207187, 262137, 173755, 154124, 251727, 247390,
    262310, 114470, 28598, 29227, 33823, 24940, 303885, 118156, 124405, 251404, 305826, 46862]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [75390, 22271, 214859, 230813, 22353, 232090, 154, 104127, 63219, 40335, 232523, 170153, 63636,
    275090, 76085, 22735, 86709, 81601, 129858, 144393, 10150, 230675, 63966, 41320, 170519,
    190027, 207187, 154124, 251727, 28976, 226941, 122410, 165728, 29187, 122551, 36482, 24940,
    127967, 303885, 186121, 306146, 251404, 305826, 158822]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [34144, 9123, 154, 48284, 258533, 127084, 242876, 75849, 127031, 242929, 83133, 251508, 129858,
    261781, 164755, 1002, 86705, 262137, 114753, 222146, 10150, 10544, 41320, 76428, 63799,
    155069, 153567, 173755, 137460, 121393, 247390, 223656, 235066, 66126, 58311, 161750, 191953,
    122361, 68154, 81601, 24940, 105839, 118156, 124405, 251404, 249896, 46862, 306068, 33181]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [34144, 22271, 9123, 143, 40335, 63219, 38273, 232090, 154, 104127, 9846, 127084, 170153,
    242876, 75849, 232523, 242822, 153567, 27875, 170519, 83133, 222146, 129858, 48284, 22735,
    31140, 242929, 155069, 86709, 173755, 251727, 247390, 54149, 122551, 81601, 33823, 127967,
    186121, 30314, 258148, 249896, 72812, 33181, 158822]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [22271, 46, 88371, 261384, 29832, 75441, 9150, 75499, 158855, 9156, 29876, 104127, 31005,
    232523, 127086, 91354, 119855, 232090, 127129, 55049, 85312, 161551, 202224, 83522, 37854,
    235644, 82069, 347, 22731, 109550, 113770, 214859, 224045, 75773, 80252, 103385, 163388,
    89236, 366, 85368, 31140, 9846, 86004, 176299, 63636, 23231, 651, 209111, 170153, 86689,
    235742, 231045, 222203, 91709, 11097, 176314, 41264, 275090, 120215, 257069, 163083, 104555,
    170519, 184891, 22886, 10232, 236603, 164545, 10582, 260715, 120432, 83374, 86887, 693,
    213701, 86709, 49621, 89306, 252674, 57641, 10427, 38494, 232148, 10879, 54636, 104481,
    111569, 37946, 1507, 30204, 64526, 1352, 80404, 160916, 55739, 75888, 51326, 249247, 41320,
    88923, 31446, 38571, 130284, 10253, 249230, 171009, 55692, 63987, 31333, 266924, 76822, 1535,
    127434, 1244, 82351, 55620, 64800, 185450, 159056, 114205, 156089, 65683, 102811, 92666,
    203649, 2302, 65237, 163443, 39205, 83517, 2588, 261889, 13028, 121076, 88704, 83714, 276497,
    54149, 84238, 258800, 262703, 203354, 249507, 122399, 148107, 226941, 111301, 83962, 137884,
    106572, 223748, 166936, 13735, 87620, 85573, 99725, 251111, 35877, 302180, 87383, 226520,
    266043, 24341, 87146, 155247, 211051, 11573, 89769, 303622, 236196, 285174, 12246, 211798,
    1905, 146592, 48516, 197938, 243768, 90085, 12339, 200314, 29005, 267520, 188799, 29034,
    302588, 145844, 12374, 31756, 121068, 78183, 121487, 121937, 11286, 121527, 92830, 258545,
    276330, 12495, 12002, 57195, 102958, 306166, 305011, 138420, 25475, 15223, 306184, 135151,
    234916, 306199, 128241, 159450, 175742, 114561, 43848, 171343, 240421, 3837, 257617, 306215,
    260942, 155358, 114651, 156258, 12676, 165700, 253223, 177629, 78421, 257925, 106389, 4033,
    118329, 128541, 78524, 200400, 290961, 261947, 3125, 25943, 102552, 52632, 186121, 165127,
    77892, 129726, 163675, 117860, 185865, 81095, 104598, 303838, 161288, 166693, 166009, 53297,
    146930, 11596, 231439, 93618, 56289, 164210, 155747, 36166, 2016, 51763, 28932, 221818,
    146977, 164976, 134239, 41664, 56899, 200821, 235523, 166232, 24473, 87209, 87220, 64966,
    183600, 173493, 37989, 81326, 121970, 303855, 86424, 243195, 243205, 284515, 111659, 122063,
    185643, 189015, 94159, 156123, 302594, 147383, 122153, 90200, 138222, 156231, 24612, 119204,
    249370, 257910, 36406, 105490, 4669, 28598, 67087, 131201, 122551, 52139, 78758, 306226,
    177470, 36482, 14080, 136795, 211855, 133850, 4793, 160974, 77867, 77909, 118493, 49614,
    28894, 192106, 236211, 173740, 120926, 146478, 171273, 114400, 24046, 121994, 226824, 243527,
    132389, 90238, 67851, 249355, 252937, 215557, 105531, 29187, 171498, 303340, 198124, 78796,
    210896, 127967, 128645, 66454, 105873, 94290, 197024, 306242, 257097, 192564, 306265, 115818,
    306287, 244039, 106992, 90526, 276594, 178053, 69686, 181976, 306290, 167041, 263651, 306306,
    90577, 184312, 306323, 306350, 253695, 259093, 306365, 201349, 148741, 257714, 257142, 306376,
    285659, 184367, 224522, 306391, 44255, 306408, 306430, 306447, 306448, 306466, 279061, 182031,
    44322, 249722, 195625, 161165, 306487, 100171, 113276, 107679, 306499, 175972, 306526, 178593,
    171947, 139913, 295449, 160042, 149443, 163797, 212359, 5961, 256533, 99237, 101987, 178660,
    17169, 143610, 208487, 306535, 289485, 236393, 276757, 287847, 30601, 306554, 261333, 45381,
    258148, 306560, 302749, 306577, 271676, 306599, 193555, 157627, 265845, 306617, 167847,
    306632, 146522]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [306642, 217394, 276929, 7094, 306665, 182431, 145106, 72415, 143708, 306682, 168376, 305133,
    270780, 273834, 187246, 60082, 306693, 153519, 305221, 30689, 305980, 18413, 190868, 60265,
    88031, 268767, 72553, 306713, 96019, 152440, 306728, 158213, 187408, 158234, 86203, 266263,
    140937, 135690, 306739, 124897, 19047, 306761, 306778, 224636, 306796, 306122, 286182, 61362,
    199096, 201928, 125205, 194180, 264430, 287087, 282640, 305621, 158529, 306812, 306827,
    158569, 306845, 213070, 179774, 262080, 231282, 306848, 274105, 125391, 306874, 218165,
    130180, 73196, 302417, 8719, 61553, 306895, 61611, 26974, 20141, 284106, 306906, 184105,
    305986, 169318, 260218, 175017, 262198, 169373, 306914, 297130, 205259, 237238, 73774, 277602,
    306930, 306958, 213262, 210537, 180193, 189772, 73869, 306961, 252496, 200624, 208700, 141909,
    306985, 40637, 213280, 151206, 307002, 20397, 20402, 307014, 20430, 307034, 126225, 117246,
    307040, 251030, 299127, 286579, 74411, 183746, 307060, 194689, 307076, 307089, 307108, 246461,
    49301, 246483, 307135, 269719, 172519, 175152, 50124, 180702, 262948, 180739, 307143, 307157,
    275009, 40158, 266625, 137113, 142430, 307179, 307187, 108923, 119501, 265020, 109003, 113530,
    126687, 117541, 307209, 307218]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [75390, 38271, 14, 82043, 257020, 230813, 64, 84, 22399, 49460, 22353, 27485, 126989, 136148,
    75486, 48249, 242803, 200154, 22432, 113755, 22616, 217, 9893, 76085, 63283, 40311, 27644,
    85391, 127020, 63219, 246920, 75505, 23001, 279011, 34883, 75992, 136171, 120019, 50753,
    258385, 131040, 129479, 100656, 55300, 190027, 120307, 75966, 120164, 31464, 27613, 56196,
    234842, 27861, 202456, 28976, 56954, 24456, 4005, 106361, 176732, 77161, 104919, 265795,
    101084, 230888, 81169, 56717, 207187, 1981, 176408, 121345, 42181, 226736, 105956, 164045,
    159435, 129662, 253281, 106378, 53471, 129547, 129700, 284577, 164085, 67533, 303885, 289304,
    170948, 118155, 112506, 145601, 181638, 124064, 7372, 248030, 196456, 95976, 150343, 72499,
    286010, 194044, 124755, 136446, 158822]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37186, 90896, 258481, 63135, 203521, 127029, 248672, 86782, 37276, 98424, 219449, 40843, 55002,
    130293, 99668, 4305, 1565, 127398, 89402, 302551, 159636, 25965, 307243, 179240, 245363]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [37186, 63135, 34172, 127029, 257554, 75399, 22336, 154, 126997, 98424, 219449, 35380, 99668,
    64580, 37276, 40843, 9250, 55002, 144393, 133973, 14190, 34842, 1013, 127398, 1137, 103460,
    256246, 92756, 120789, 210009, 57524, 68463, 123876, 307262, 307274, 245363, 184062, 187908]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [75426, 37186, 34798, 214368, 80276, 90896, 75399, 248672, 127029, 86782, 63135, 154, 37276,
    127107, 34842, 40843, 54928, 50236, 189000, 15248, 39701, 113058, 152422, 307243, 246009,
    187908]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [221760, 90896, 75399, 75426, 154, 126997, 22642, 34842, 64580, 189000, 136728, 43870, 245363,
    140883, 254934]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [75390, 22292, 235625, 75426, 75413, 82043, 257020, 230813, 64, 126997, 75399, 22353, 154,
    40843, 22399, 34172, 22432, 100656, 50753, 83133, 75486, 127046, 50780, 163217, 169982, 55002,
    134806, 22417, 9250, 75505, 113755, 34842, 22663, 105, 230858, 33617, 76085, 22780, 49504,
    35503, 181363, 195250, 127107, 35380, 129479, 63219, 83101, 257554, 82381, 23726, 120164,
    55300, 64580, 190027, 76687, 191595, 224970, 155261, 101084, 55913, 98536, 134939, 170358,
    103460, 133973, 162677, 39222, 186132, 24456, 231463, 206471, 122526, 1114, 82316, 55712,
    56196, 3224, 64154, 234842, 48389, 27738, 55961, 1029, 24296, 226163, 111952, 83332, 129466,
    35568, 76127, 188687, 164743, 10789, 137588, 3251, 48488, 171032, 272831, 226188, 160632,
    89991, 56717, 161095, 39188, 83761, 207187, 98677, 56748, 286887, 81259, 257597, 28976,
    165467, 11320, 165540, 104907, 128189, 25460, 289245, 189000, 209265, 136728, 93045, 153199,
    4005, 210009, 129530, 129676, 106378, 53471, 303778, 257638, 183695, 68463, 121875, 283040,
    284577, 261744, 30312, 14190, 305025, 227025, 307284, 177702, 156894, 207654, 305067, 305105,
    182471, 124451, 292107, 245363, 194071, 145452, 136842, 141047, 228978, 307304, 307325,
    258312, 304588, 221167, 305152, 158822, 61961, 307329, 187908, 126464, 50556, 267238, 305184,
    229765, 307359, 305210]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [38271, 37186, 27485, 54856, 153144, 9893, 29853, 136148, 23001, 85383, 22336, 127020, 48249,
    217, 27501, 31571, 34767, 126989, 84, 236, 240882, 63135, 51309, 1137, 27861, 91849, 54005,
    231420, 31872, 132313, 198188, 105956, 81378, 57524, 115548, 184062, 304628, 137090]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [221760, 37186, 102355, 27710, 63106, 52738, 29853, 54856, 22508, 54925, 22278, 34767, 9123,
    22336, 27904, 54005, 57984, 1137, 86833, 91849, 48377, 56082, 77256, 224438, 42376, 53434,
    132313, 81378, 285309, 307374, 184062, 286092]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [38271, 12, 221760, 27485, 49460, 126989, 22374, 48249, 200154, 22642, 34883, 23001, 85383,
    196746, 132313, 140883]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 29, 221760, 22374, 48249, 22642, 9291, 63251, 55951, 134275, 179803]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [38271, 14, 34144, 75426, 90896, 126997, 84, 49460, 27485, 154, 75486, 40843, 248672, 136148,
    54797, 126989, 80276, 75399, 29913, 35306, 40335, 22536, 29963, 200154, 217, 38273, 242803,
    127020, 54381, 209072, 48249, 34798, 127107, 33617, 54928, 80269, 9833, 22642, 23001, 214368,
    85331, 63219, 86272, 120164, 22742, 242822, 34769, 50236, 86646, 257829, 155069, 64545,
    129479, 120023, 50753, 127290, 76085, 83133, 27644, 24456, 81601, 164700, 56196, 103918,
    83728, 27861, 30152, 120564, 104379, 120411, 64483, 241186, 256246, 56748, 101510, 307388,
    78112, 144285, 171196, 261880, 176408, 81263, 138016, 154303, 25268, 185540, 133731, 80922,
    58008, 164045, 25508, 189000, 15248, 252993, 159435, 103569, 135180, 137862, 13517, 84249,
    258824, 177570, 48606, 211380, 39701, 68463, 67533, 289304, 30312, 128666, 254336, 258038,
    220693, 258060, 84867, 258085, 7744, 259836, 72573, 258175, 72812, 246009, 158822, 61978,
    187908]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [221760, 257020, 230813, 40285, 100656, 34842, 86782, 27613, 242943, 49652, 30371, 3501, 131989,
    226736, 135294, 46718]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [221760, 257020, 230813, 40285, 34842, 27613, 242943, 49652, 55300, 64580, 261844, 136728,
    289155, 254934, 307395]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [179, 143, 22399, 86782, 98478, 63730, 64, 82049, 243100, 83101, 52939, 242929, 154114, 9458,
    164289, 200167, 127398, 27875, 10834, 37952, 173755, 28976, 31888, 85672, 58448, 191953,
    147710, 57618, 113058, 152422, 46261, 254934, 255193]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [221760, 257020, 27430, 40285, 143, 34842, 27613, 242929, 63730, 37952, 64580, 154114, 136728,
    254934]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [38271, 12, 221760, 34144, 75426, 126997, 257020, 84, 154, 40843, 49460, 22399, 22374, 63251,
    35306, 22536, 63537, 127046, 143036, 83415, 83114, 75505, 9291, 38273, 29963, 34172, 200154,
    9123, 80269, 48249, 23001, 75399, 129377, 22642, 33617, 217, 34842, 64580, 83133, 83101,
    22663, 311, 257845, 127020, 22676, 54928, 127107, 127290, 242822, 242943, 257554, 48265,
    200167, 241971, 234842, 81259, 63219, 51692, 55712, 56150, 89403, 120564, 76790, 49652, 23468,
    35568, 37952, 161095, 207182, 83761, 258106, 289145, 236750, 90072, 257597, 120974, 3501,
    51833, 57003, 58008, 136728, 171313, 238121, 101317, 181776, 67896, 114631, 261509, 210009,
    253301, 257638, 289155, 228220, 6584, 220693, 217243, 84958]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [230813, 40285, 27485, 75486, 22432, 55300, 176408, 24456, 289844]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat := [29,40285,29853,22432,43870,303050]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [27430,40285,27485,75486,143,85331,63730,80315,258175]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [29,54797,27430,54381,143,83288,86317,210016]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo6.R01.NegZ
