/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R01Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R01.NegZ
/-- Packed bitset 0 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask0 : Nat := sunMask% [
  "df9f999d9999ffffff9d99f9bfbbbbdfdddd9dfdbfdfdddffdddddfd99d9fffffffdd9b9bd99ddffbbbb9d",
  "b999dddddffd9db9g13/bbbfbfffffffbbbfbffbfbbfbbbbffbffbg15/bfbg10/bbbfbbffbfbbfbbfbbbbb",
  "fbbbfffbbbbbffffffbf9f9fffffffdfffff999bffffffff999b9f9fffbffddfdfffffdffddffffddfdfdf",
  "dg15/bfbbbfb99b9ffbbbg116/9f9df9ddddfdddfdfd999ff9bbbbfb9999fdbbfffbffdffffdddfdfdfdfd",
  "fdddff99fbffb9fdfffbbbfb99f9f99d9dfff999f9ffffffbfbbbffd99f9ddfdfdd999f9bbbbbb99999d99",
  "fdbfdddddffdddddffffffffdddf99ddb9b999d9fbbbbf99bd99bbbbbff999b9ffffff9f99b9ddfdddddfd",
  "fd9999ffbbbbbb9f999d99fdb9fffffffddddffd999bdddddfb9d9b9f9b9d9fbbbbbd9bb9999999ff9b9b9",
  "ffffffdfddfffdddffddfdff999bffbbbbff9999ffbbfffffdddfffddffffdffffddddff9dd9ffb999fffb",
  "bbff99bdff999bfffbbg15/99999fffffff999bffbbbfbf99b99f99ffbfdddddffddddffdddffddffdffff",
  "fffb999dffbbbbfbbbbbf99999g13/9f999f99999bddffff9999fbbbbbbb99bbbf99fdbbddddfffddddffd",
  "999bddddff99d9fbb99bdbfbfbbb99b99b99999ff999bg10/9f9f9b9fdfdfdfdfb99f9fbbbfbf999fffdfd",
  "fdffddfffdddfffdb9f9fdddfff9d9fbfdddfdfbbbfbffb9f9fffffffdf9f9ffffff9f9df9f999d9fdfdfd",
  "9999f9bbbbfb99d9fdffffffdddddffdddddfdbfd9ddddffddddffb9d9d9fbfbfbb9b9d99f99dff999ffff",
  "ffffdfddddg12/ddddfdffffffdfddfdffffffdddddffdfdfdfdddddffffffdfddfdfdddddg12/dfdddg15",
  "/99fbf999b9fffdfdf9f9f9ffbbbbf999bdfdfdfdffdddffffffffd9999fddddffdd9b9f9ffd9fbbbbbf9f",
  "99ffdfddff9d9b9ffffff9f999b99f999ddfdfdf999fdbbbbbbfbbfbfb9fdbfdddddffdddddfd9999ddddd",
  "fd9d9b9bb99ddfbbfbf99b99bdd999ffbbbbbffffff9fb9999fb999ddfdfdddfffdbbbbbbd9b99dffffffd",
  "dfdfffdfdddfdb99fdffddff9fbb9b9b9d9fbbbbb99b9b9ddfddff9b9b9ffffff9ff999ffffffddfdfd9f9",
  "9f9bbbbbf99999d99fdb9dddddffdddddfdfddfddfddfddfdfdb999dg13/9999bffbbbbfffffff9fd9f999",
  "d9b9ddfdg14/99f9bd99fdf9ddfdfffffffffdd9b9ddfdff9bdbf9fdddfdfbfbbb99f9b9d9f9bff9ddb9ff",
  "ffffdfddddddddfdddfffdg31/ddffffdddfddddddffdfdfdfdddfdfffffffdfddddddddffddffdffffff9",
  "fb99999b9f9ddfdfd9fb9f9bbbbbb99bbfd99fdf9g13/db999ddfddf9ff9fbbbb9f9fbbffbffffff99b99f",
  "f9f9bfffffffffbb9fb9999ffdfdffbbbfffffffffbbbbbffbfdbffddddffddddffd999ffddfffb9dfbfb9",
  "9fdfffbbbfb9b99fbbfbffff99bfffffff9f9fb99b9fb9dffffdbf9ff9bbbfbb9b9fff9fffbdg14/dfffdf",
  "dfffbbdfb9bb9ff9fbbfbb9bbffd9f9fbfff9fb9g15/999fffdfdffffffbffbbfbff99dbfffb9fffdg11/b",
  "bffffddfbffbbbbff9ddfffbbffff9b9bff9bffffdb9ffffffffbb99d99bf9fffffd99bffbbbfbbb999b9d",
  "f9fff9dddfdffdfffdfd9b99dddfdf99dbb9bbbbfbfbfbbbddffdd9f9f9ff99bf9ffffff"]

/-- Packed bitset 1 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask1 : Nat := sunMask% [
  "g70/bg13/bg34/bg16/bg41/bffffffbfffffbg16/bg37/9fffffbg15/dfffdfffffdfffdg17/bfffffffd",
  "fdg237/dfffffffffdg27/dfffdfdfffffffffdfdfffffffffdffdffffffdffffdg134/dfffffffffdg11/",
  "dg13/dfffffdg15/dg17/dg33/bg13/bfffffffff9g15/dfdfffdfffffffdfffffffffdfffffffbfbfffbf",
  "9g23/bfff9g13/bfffbfffffff9g21/9fffffff9fffffbfffffffffbf9fff9f9fffbfffffbg51/dfffffdg",
  "17/dffffffffdg11/dg11/9g14/dfdbfffffdg17/dg14/dfdffffffdffdfffdfdfffbffffbfffffbffffff",
  "ffdfdg43/dffffdffffffffdfdg19/dfdg21/dfdfdg21/dffffffffdg17/dg20/dffdffffffffdffffffff",
  "dg36/dfffbbg12/bfffbfffffffbfffbfffdg11/dfbbffdfffffffffbfdfffffffbfdfffbbdfdfffffffbb",
  "g16/9bfffffdg10/bfffff9dg22/9g11/bffffffdffffbbg10/dfffffbg123/dfbbg23/dfffffbg14/dfb9",
  "ffffffffdfffffdffdffffbbg138/9ffffbfffffddg17/9ffffbg17/dffffff9g10/dfffffbffffffbfff9",
  "fffffbg15/dg47/dg57/9fdfbffffffdbfffffffffbfffffffdg19/dfffffffffbfffbfffdff9ffffbbdff",
  "ffd9g28/bg12/bfffbg11/bg23/dfbfffbfbfffffffffbffffffbbfffbffffffbg34/bfffff9fffffffffd",
  "fdg21/dffffffffbg10/dfffffdg13/"]

/-- Packed bitset 2 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask2 : Nat := sunMask% [
  "g84/bg100/bg404/dg11/dg14/dffffffdffffdg144/dg11/dg13/dfffffdg15/dg91/dfffffdg17/dg39/",
  "bg17/bg11/9g29/dfffffbg11/9g67/dfffffdg26/dg11/dg11/9g14/dffbg23/dg14/dg17/dffffffffbf",
  "ffffbffffffffdg45/dffffdffffffffdg21/dg25/dg23/dffffffffdg38/dffdffffffffdffffffffdg41",
  "/bg32/dg11/dffbffdg11/dg14/bg11/bg17/bfffffdg17/dg41/dg146/dffbg23/dg20/dff9g162/bffff",
  "bg29/bg24/bg49/dg47/dg57/dfdg27/dg19/dg17/dffbfffffbg240/"]

/-- Packed bitset 3 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask3 : Nat := sunMask% [
  "g70/bg13/bg93/bffffffbfffffbg425/dffffffdffffdg144/dg11/dg13/dfffffdg107/dg23/dg39/bff",
  "fbg13/bfffbfffffff9g21/bfffffffdfffffbfffffffffbf9fffffbfffbg57/dfffffdg38/dg11/9g14/d",
  "ffbg23/dg14/dffffffffdffdfffffdffffffffbfffffbffffffffdg45/dffffdg30/dg49/dffffffffdg1",
  "7/dg20/dffdffffffffdg50/bg12/bg19/dg11/dffbffdfffffffffbfdfffffffbfdffffbffdffffffffbg",
  "16/bbfffffdg10/bfffffbdg22/bg11/bffffffdg146/dfbg45/dfbg163/bffffbg29/bg41/bg10/bg21/d",
  "g47/dg57/9fdg27/dg19/dg17/dffbfffffbdg175/dg23/dffffffffbg30/"]

/-- Packed bitset 4 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask4 : Nat := sunMask% [
  "g84/bg100/bfffffbg54/dg35/dg275/dg65/dffffdg134/dfffffffffdg11/dg13/dfffffdg15/dg17/dg",
  "47/bg25/dfffffdg57/bg17/bg11/9g29/dg85/dfffffdg38/dg11/9g14/dffbg23/dg14/dg11/dfffffdf",
  "fffffffbfffffbg54/dffffdffffffffdg21/dg49/dffffffffdg17/dg20/dffdffffffffdg50/bg32/dg1",
  "1/dfffffdg11/dg14/bg29/bfffffdg17/dg188/dffbg23/dfffffbg14/dffdg167/bg29/bg74/dg47/dg5",
  "7/dfdg27/dg37/dg249/"]

/-- Packed bitset 5 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask5 : Nat := sunMask% [
  "g84/bg100/bfffffbg425/dffffffdffffdg134/dfffffffffdg11/dg13/dfffffdg15/dg91/dfffffdg57",
  "/bg17/bg11/9g29/dfffffbg79/dfffffdg17/dg20/dg11/9g14/dffbg23/dg14/dg11/dfffffdffffffff",
  "bfffffbffffffffdg45/dffffdffffffffdg21/dg49/dffffffffdg17/dg20/dffdffffffffdffffffffdg",
  "41/bg32/dg11/dffbffdg11/dg14/bg29/bfffffdg17/dg41/dg146/dffbg23/dfffffbg14/dffdfffffff",
  "fdfffffdffdfffffbg138/dffffbg71/bg32/dg47/dg57/9fdfffffffffbg17/dg29/bfffffffdffffffff",
  "fdg34/bg12/bg41/bfffffbg16/bg62/dg23/dffffffffbg30/"]

/-- Packed bitset 6 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask6 : Nat := sunMask% [
  "g10/bfffffff9ffbffbfffffdfffdfffffffffdfdg11/dg15/dffffffbff9fff9fffdg36/bg11/bg24/bg1",
  "0/bbffffffbffffbbfffbbffffbffffffbbg39/bffffffbg46/bbffffb9g271/dg10/dg12/dg10/dffffff",
  "dffffdg28/dg19/bfff9dbfffbbffffffffdfdfffdfdfffdfdfffdbfffffbfbfffbbbffff99bffbffffffb",
  "9g18/dfffffdffbffffffffdffbg10/dfffffdg24/bg17/bg32/dffbffffffffdfffdg15/dfdfffdffffff",
  "fdfffffffffdbg11/bffffdbdg19/bfff9g10/bffbfffbfbffbff9fffffdg15/9fffffffdffbffbffbffff",
  "fbbf9ffb9fbffbbfffffbg48/dffdfffffdffffffffbg23/bfffffdg11/9g14/dfdbg17/bfffffdffffffd",
  "fdfdfffdfddffffd9ffdfffdfdfffbfdff9fffffbffffffbg47/dffffdffffffdg10/dg12/dg10/dg144/9",
  "fff9bfffffffffbffbffffbffffbfffffffdfdfdfffdfddffdf9bffffffdfdfbfffdffdffffbfdffbfbffd",
  "fffffffbbg16/9bfffffdg10/bbfffb9dg17/dffffdfffffdfffffbffffbf9g146/dfbg22/bbg21/dfbg10",
  "/bffffdffffffbbg31/dfffffdffffdg41/dffffdg12/dg16/dg19/9ffffbg17/b9ffbff9ffff9g17/dfff",
  "fdfdffbffbffbfffffffbffffffbffb9fffffbg13/bfdfffffffffbg37/dg11/dg21/bg23/bg11/bg10/bg",
  "47/bfffffbbfffffbg28/bfffffdffffffbfffbg11/b9g22/dffffbbfbffbfdfffbbffffbb9bffbbfffffb",
  "bg14/dffbffffffbfffffbg19/dfdg15/dfdfffdfbfbffffbg10/ddbfff9ffffffdffffff"]

/-- Packed bitset 7 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask7 : Nat := sunMask% [
  "g21/bg59/bffbg93/bg22/bffffffbg40/bg53/bg302/dg10/dffffffdffffdg138/dfffffdg11/dg13/df",
  "ffffdg75/dffbg28/dg23/dg12/bffffdbg20/bfffbg10/bffbfffbfbffbff9g21/bfffffffdffbffbffff",
  "ffffbbf9ffbg12/bg51/dfffffdg38/dg11/9g14/dg20/bg20/dg11/dfffffdffffffffbfffffbg54/dfff",
  "fdg30/dg159/bbg12/bffffbg29/bg17/dffffbfdffffbg10/bbg16/bbfffffdg10/bbffffbg35/bffffff",
  "dg146/dfbg22/bg22/dfbg10/bg11/bbg31/dfffffdg46/dg54/9ffffbg29/bg17/dffffffdffbffbg10/b",
  "ffffffbffbbfffffbg15/dg47/dg11/dg45/bg22/bg47/bfffffbbg34/bg12/bfffbg11/bbg27/bbfbffff",
  "dfffbbffffbf9bffbbffffffbg14/dffbg32/dg32/bg30/"]

/-- Packed bitset 8 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask8 : Nat := sunMask% [
  "g84/bg81/bg23/bg17/bg47/bg336/dg23/dg60/bffffdbfffbbg35/bffffbbfffff9bfffffffffb9g18/d",
  "fffffdg11/dg13/dfffffdg75/dg31/dg23/dg17/dg43/bg53/bg17/bg51/dfffffdffffffffbg29/dg11/",
  "9g35/bg47/bfffffbffffffbg52/dffffffdg10/dg23/dg172/bfffffffdg10/dg23/dffffbffffffbg35/",
  "dg10/bbffffbg35/bg179/bg21/dfbg23/bg37/dg46/dg107/dg12/bg10/bffffffbfffbg69/dg11/dg57/",
  "bg10/bg47/bfffffbbg47/bfffbg11/bbg35/dffffbffffff9bfffbfffffbbg83/bg16/bg13/"]

/-- Packed bitset 9 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask9 : Nat := sunMask% [
  "g84/bg100/bfffffbg17/bg407/dffffffdffffdg144/dg11/dg13/dfffffdg107/dfffffdg35/dg21/bg1",
  "7/bg11/9g29/dfffffbg17/bg61/dfffffdffffffffbg29/dg11/9g17/bg17/bfffffdg30/dfffffbffffb",
  "fffffbg54/dffffdg30/dg10/dg149/bg17/bg14/dg11/dg17/dffdg11/bffdffffffffbg17/bfffffdg11",
  "/bfffffdg41/dg146/dg47/dg17/dg39/dg52/dg17/dg36/dffffbg47/dffffffdg16/bg30/bfdg47/dg33",
  "/bg23/bg11/bg10/bg47/bfffffbbfffffbg28/bg12/bg16/bg30/bg16/bbg61/dg17/dfffffdffffffffb",
  "g23/dffffff"]

/-- Packed bitset 10 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask10 : Nat := sunMask% [
  "g18/9g11/dg13/dg29/dfffffffff9fffffffdg500/dg23/dg60/bffffdbffffbffffffffdfffffdg11/df",
  "fffffffbfffffbfffff9bg10/9g18/dfffffdg11/dg13/dfffffdg107/dg41/dg164/dffdfffffdfffffff",
  "fbg23/bfffffdg11/9g35/bg47/bfffffbffffffbg59/dg10/dg23/dg144/bffffbg30/dg10/dg23/dffff",
  "ffdffffbg29/bfffffdg11/bg23/dg23/9g146/dg47/dg17/dg39/dfffffdg46/dg17/dg36/9ffffbg17/b",
  "g11/dg17/dg12/bg10/bffffffbg23/bfdg47/dg11/dg45/bg22/bg47/bfffffbbg34/bfffffdffffffbg1",
  "6/9g35/dg11/9bg25/dffbg32/dg17/dg14/bg30/"]

/-- Packed bitset 11 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask11 : Nat := sunMask% [
  "g23/bfffffbffffffbg35/bfbffffffffbbffffbg37/bfffbfffffffbbffffbg36/bffbfbfffbfbfffbfbb",
  "ffffbfffbg36/99dfffbg24/dffffdfdg15/bffffff99g249/ddfffdfffffbdfffff9fffffddfffffdfffd",
  "g12/bbffffbffffbffffff99fff9fbfffff9fff9g122/dfffffffff9fffffbfffff9f9fffbfffffffdffff",
  "fdfffffffffdfffff9g17/9g47/bg17/ddfffffddfffffffffddg12/bfffffffffbffffffdg22/9dbffbff",
  "ffffddfffbbffffbffbfff9dfffbddfffffddfffffffffdddfffbfffffbfbffbg14/9g22/bg15/bfbfffff",
  "fdffffffffdffdfffffdg10/dfffff9dffffdfffffbfffbfffff9fffffffdfff9g13/b9ffbffffff9bfff9",
  "fbfffbg14/dfffffdffdffffffdfdfffdfdfffbffffbfbfffbbffff9ff9ffffbg29/dfffdg18/dddg21/df",
  "fffffdg41/99ffbfffffdf9fff9fffffbf99g11/dg23/dffffffffbfbfffff9fffffdg23/9fffbfffffff9",
  "fffffbfffbfffffff9fffffddg11/bfffffdffff9dfffffbg10/9fffbfdbffffbg16/bfbffbfffffdfffff",
  "dbbfffbf9g11/dfffffdfffdg13/9fffffdg23/dg126/dffbg18/dg10/9dg23/dfdg14/bg17/bg12/ddg52",
  "/ddfffffdfffffdg11/dfffdg11/dg12/dbfffbfffffddffffbfbfffbffffffdffffdg18/dg18/bg17/bg1",
  "6/bf9g21/bfbg23/bffffdffffbg17/bg29/9b9fffffffffbfffffbbffffdb9fffdg23/dfdfffbbffffffb",
  "ffffbffff9bffffffbg26/bg12/bg11/bg29/bfffffbg16/bg126/"]

/-- Packed bitset 12 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask12 : Nat := sunMask% [
  "g84/bg161/dg30/dffffdg24/ddg455/dg21/dg13/dfffffdg15/dg17/dg65/dfffffffdfffffffffdg23/",
  "bg29/bdg16/bg11/9fffffdfffffffdfffffffffdddfffbg25/dg22/bg33/dffdfffffdg17/dffffdg15/9",
  "fffffffdfff9g83/bfbfffbg13/bg52/dfdg21/dg48/ddffffffffdg13/dg12/dg23/dg16/dfffffdg23/b",
  "fffbg25/9ffffffdg40/9fffbfdfffffbg16/bffffbfffffdffffffbffffffdg35/bfffffdg23/dg126/df",
  "fbg29/9g181/bfffbg67/bg17/bg18/dg106/bg23/bg35/bg11/bfffffbg33/bg12/bg41/bg22/bg126/"]

/-- Packed bitset 13 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask13 : Nat := sunMask% [
  "g84/bg55/bg44/bfffffbffffffffbffffffffbg36/9fdfffbg29/dg17/bfffffff9g273/dg41/dffffdg1",
  "34/dfffffffffdg11/df9g11/dfffffdg15/dg17/dg73/dfffffffffdg53/bg11/dfffffbg11/9fffffdg1",
  "7/dfffffbfffffbg67/dffffffffdffdfffffdg17/dg20/9g11/9g14/9ffbg38/dfffffffffdfdfffdfdff",
  "fbffffbfffffbg66/dfdg21/dg49/9ffffffffdg14/dg35/dffffffffbg41/bg32/dg11/bfffffdg11/bg1",
  "4/bffbg23/bffbfffffdg206/dg213/dffffbg24/dffffdg18/dg55/9g47/bg57/bg11/bg47/bg17/bg34/",
  "bg12/bg41/bfffffbg16/bg126/"]

/-- Packed bitset 14 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask14 : Nat := sunMask% [
  "g36/bg35/bg173/dg30/dffffdg24/dg268/bg29/bbffffbg16/bfbfffffbg148/dg13/dfffffdffffffff",
  "fdfffffdg84/dffffffdfffffffffddg29/dg22/9dbg15/bg11/9fffffddffffffdfffffffffdddfffbg25",
  "/9g22/bg15/bfbffffffdg11/dfffffdg10/dffffffdg20/9fffffffdfff9g24/bbfffbfbg34/dg18/bfff",
  "ffffff9fffffffbg52/dddg28/dg41/ddffffffffdg13/ddg11/dg46/dg23/9fffbg25/9ffffffdg11/bg2",
  "8/bfffbfdfffffbg16/bfbffbg12/bbg41/bg156/dg21/dg11/dg179/dbfffbfffffdfffffffbg10/dffff",
  "dg18/dg18/bg36/9g23/bg23/bffffdg52/bbbfffffffffbfffffbbfffffbbg34/bg11/bg12/bg26/bg12/",
  "bg11/bg29/bg149/"]

/-- Packed bitset 15 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask15 : Nat := sunMask% [
  "g36/bg35/bg173/ddg29/dffffdfdg22/ddg267/9g35/bffffbfffffff9fff9g134/dg15/bfffff9fffffb",
  "fffffffdfffffdfffffffffdfffff9g84/dg16/ddg29/dg22/9fbffbg12/bfffffffbfff9ffffbffffffff",
  "dfffffffffdddfffbfffffffbffbg14/9g40/bffffffdffffffffdffdfffffdg16/bdffffdfffffbfffbff",
  "fff9fffffffdfff9g31/bg34/dg18/bfffffffff9fffffffbg52/dddg21/dffffffdg41/9dffffffffdg13",
  "/ddg11/dg32/bfffffff9fffffdg23/9fffbg25/9ffffffdg11/bg10/bdfffffbg10/9fffbfdfffffbg16/",
  "bfbffbg12/bbg41/bg156/dg21/dg11/dg23/dg47/ddg52/ddg11/dg27/dg12/dffffbfffffdfffffffbg1",
  "0/dffffdg18/dg18/bg34/bf9g21/bfbg23/bffffdffffbg47/bbg23/bg35/bg11/bg39/bg12/bg11/bg29",
  "/bfffffbg16/bg126/"]

/-- Packed bitset 16 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask16 : Nat := sunMask% [
  "dfbfffff9ff9ffffffdffffbfffffbdfdffd9fffffdfdfffffdffdffdff9g12/bfbffffffffb9ffff9g26/",
  "bffbfffffffbfffbfffffffbbg23/bg20/bfbfffffbfffbfbbffffbbffbffffffbg11/dfffffdbg10/99df",
  "ffdffffffddg10/ddffffdffffdfdg15/bg239/bg17/dbfffbfbfffbffffff99ffffddfffffdfffdg12/99",
  "ffffbffffbfbffff99fffffbg27/dfffffdfbfffffbfffbff9ffdfbfffbfffffffddg10/ddffff9dfffffb",
  "ffbfbfffbf9fff9f99ffff9fff9ffffffdfffffffdfffdfffffdbffffbbffff9bffffbfffffffdfffffdg1",
  "5/9g17/9bfffffbbg21/99dg10/bffffbbffffd9bffff9fffffddffffddffffddffffdg22/bbfffff9dg15",
  "/dfffff9fbffbdfffffdffffbbbfffbffbfff99g11/ddffffddffbfddfffbbffffbdbffffbfffbfffffff9",
  "9g26/dg19/9fffffffffdffdfffffdffffdfff9ffdffff9dffffdfffffbfffbfffff9fffffffdfff9g13/9",
  "fffbg13/bfffb99fffdffffffddfffffdfffdg12/dfffffbdfffbfbfffbbffff9fffffff9g10/dg41/dddg",
  "21/dfdffffdg144/bffff9fff9fffffdfbfffffbfffbfffffff9fffffddffffddfffff9ffffddffff9dfff",
  "ffbg10/9fffbfd9ffffbbfffffffffbfffffbfbffbg12/bffffbf9bg16/dfffffdg11/9ffffbdbffbg42/d",
  "ffffddffffbbbfffffddfff99fff9dddffffddffdfdfffffdffffddffffbdbg16/99ffffbbg17/dg47/dg4",
  "1/dfffffffffdfffffddfffddg42/ddffdfddffffdfffffdg23/ddg15/d9bff9g13/bfffbd9bffddffffdg",
  "13/dbffdfdg12/bffbfbfffbfffffff9bffff9g16/b99g10/bg10/bbbffffbg12/dffffd9ffffddfffb9dg",
  "15/b9fffffbffffff9fffffffffbfffffbbg15/bfffffbffffffbg29/bg10/bfbfffbbbg33/bg54/bg22/b",
  "g20/bffff9fffbfffffffbfffbfbfffbfddffdfbfffbfddffffdfffdfd9ff9fddffff9dfffffbffbffffff",
  "fdfffdffffffff9ff9ffffff"]

/-- Packed bitset 17 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask17 : Nat := sunMask% [
  "g72/bg11/bg34/bg20/bg44/bg14/bffffffffbg36/9g35/dg299/dg10/dg30/dg139/dfffffffffdfffff",
  "bfffff9fffffbfffffffdfffffdg33/bg55/bg17/dg63/bffffbg12/bg11/9g22/bffffffbfffffbg76/df",
  "fdfffffdffffffffbffffffffdg14/bfffffdg11/9g17/bg17/bg23/dg12/dfffffbffffbfffffbg66/dfd",
  "g21/dg160/bg17/bg14/dg11/bfffffdfffffdfffffbg14/bff9g23/bffbg17/bffbg41/bg149/dg105/dg",
  "107/dffffbg17/bg11/dg41/bg30/bf9g47/bfffffffffbg47/bg59/bg17/bg34/bg54/bg22/bg62/dffff",
  "ffffdffffffffdfffffdfffffbffbg11/dg11/9ffffff"]

/-- Packed bitset 18 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask18 : Nat := sunMask% [
  "ffffffffdfffffffffdg11/dfffff9fffffffdg27/bg11/bg34/bg65/bg23/bg18/dfffffdg11/9g35/dg1",
  "7/bg281/dg10/dg12/dg17/dg52/bfffffdfffffbffffffffdg11/dfffffdffffffffbfffffbfffff9g11/",
  "9g18/dfffffdg11/9fffffbfffffffdfffffdg87/dg61/dg51/dg112/dffdfffffdffffffffbg23/bfffff",
  "dg11/9g35/bfffffdffffffdg10/dg12/dfffffbffffbfffffbfffffdg60/dg23/dg160/bg77/bg29/bg17",
  "/bg47/bg54/bg47/bg43/dg105/dg107/dffffbg17/bg11/dg41/bg30/bfdg57/bfdg45/bg22/bg36/bg10",
  "/bfffffbg35/bg54/bg52/bg17/bg14/dg17/dfffffdffffffffbg23/9ffffff"]

/-- Packed bitset 19 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask19 : Nat := sunMask% [
  "g23/bfffffbdfffff9fffffdg29/bg10/bfffff9g37/bfffbfffffffbbg44/bfbfffffbfffbfbbffffbfff",
  "bg25/bg10/99g29/dffffdfdg284/bffffffdg12/dg27/bfbfffff9g138/dg15/bfffff9fffffbfffffffd",
  "fffffdg15/9g65/bg18/dg17/dg29/dg22/dfbffbg11/bfffffbffbfffdg24/ddffffbfffffdbffffbg11/",
  "b9g56/dffdfffffdg16/bdffffdfffffbfffbfffff9fffffffdfff9g13/bfffbg13/bfffbg12/dg23/dg12",
  "/bfffffffff9g18/dg41/dddg21/dffffffdg149/9fffbg25/9ffffffdffffddfffffbfffffdffffbdffff",
  "fbg10/9fffbfd9ffffbg10/bg23/bffffbg37/bffffbfbg149/dg99/dfffffddg53/dg11/dg40/d9fffbg1",
  "3/bfffbfdffffdffffdg37/bfffbg13/dg16/bf9g10/bg10/bbbg17/dfffffbffffddfffbg24/bg16/bfff",
  "ffbbg58/bg12/bg39/bg54/bg43/bg16/bfffbfbfffbfddffffbfffbfdg30/bg10/dg15/9ffffff"]

/-- Packed bitset 20 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask20 : Nat := sunMask% [
  "g11/bg11/bfffffbdfffff9g35/bg10/bfffff9g29/bg11/bg53/bg23/bg36/9fdg11/dg21/dfdg284/bff",
  "ffffdbffffdg23/dg10/bfbfffffbg39/dg14/dg17/dg17/dg20/dffdffffffffdg14/dg15/bfffff9ffff",
  "fbfffffffdfffffdg15/9g49/dg10/bffffbbffffdbfffffbffffffdg40/bfffffbg22/dffffbg11/bffff",
  "fbffffffdbg29/bg15/bfffffffbdg46/bfffffffffdffdfffffdg11/dffffbg21/dg11/9g17/bg13/bfff",
  "bdbg10/dg23/dfffffbffffffbfffbfffff9g18/dg41/dfdg21/dfdg164/dg49/bg17/bfffbg47/bfbg93/",
  "dffffffbbg10/9ffff9dfdfffffdg15/dfffffbg18/bdg23/dg99/dfffffdg107/dffffbg29/dg35/bfbff",
  "fbfffffffbg22/bfdg10/bg17/bg28/bfdg16/bfffffbg16/bfffffbg29/bg29/bg12/bg39/bg115/bfffb",
  "fbfffbffdffffbfffbg20/dg38/9ffffff"]

/-- Packed bitset 21 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask21 : Nat := sunMask% [
  "5f6f1f1f4f001f4f401feff03fff085f4f541f5f9fff5f0fffcff01f4f807f4f44ffffff3fcff01f4f821f",
  "4f001f6g11/dfddbfffff3f6f623f6f723fef32ffffffbf6f32ffffff3f6f22ffffffbfefaa7f7f66ff6ff",
  "f3ffff23f6f22bfefaf3f6f2f7f7f33ffffef1fff1fff5f001f5ff21fdf113fff001f5f109fdff81f5f42f",
  "fdf001f5fc03f5f4cff5f3f3fdff01f5f425f5f011f5f0f7fff00ffffffff7f5fffffff9fefc83fcf183ff",
  "f0f1f7f189fdf885fef4effcf88ffffff7f5f6cff4f3f3fcffdff6f2a1fcf081f4f0f5f6f08ffcfcd3f6ff",
  "f1f4ff07f6fff5fcff43ffff03f5ff01f4ff03f6ff2ffcff41f4ff03f4ff4ffefffbfcff05f4ff79f4ff85",
  "f5fff5f7ff5ffcff91f7fff9fcf883f6fef1fcf9b3fff881f5f99ffffff1f4fbaffcf88ffffff3f6feeff4",
  "fbf3fcff81f4f8fffffff1f6f8fff6fafffffff9f6f1f1f4f003f4f49ffffff3fff001f4f101fcf001f4f2",
  "2ffcf021f4f803fcf64ffdfff3feff29fcf8a5f4f001f4f8f5fff20ffdfd91fef1f1fff441fcf401fcf10f",
  "fffff9fcfd83feff6ffdf02ffdf201fcf80bfdfddffcf3fbffff0ffcf2f3fef001fcf0fffffffffdfcdfff",
  "fff9f4f849fcfcc9fcfb4bfff869f6f949f4f849fcf9effcf84df4f84ffffd4ffffbfbfcff4bf4f869f4f8",
  "49fcf8fffffffffcfcdffffffff7fb3ff5f40ffff32ffff18ff7ff0ff5f8fffff02ffdf00ffdf88ffffeef",
  "f5f3fffdff0ff5f02ff5f00ff5f1fff7f10ffdfc9ffffffffcf10ffffffffeff2ffff55ffcf1fffcf54ffc",
  "f12ffdf1fffef90ffcf54ffff3fffcff4ffdf13ffcf90ffcf1fffef10ffcg13/823fff6fffffffbfff881f",
  "ff189fff881fff02ffff449fffa0bfffccffff7f3ffff0bffffaffff001fff1f5fff91ffffcd5f6f5f7f6f",
  "76g17/ddfefdcffffff5f4f56ffcff45f4fd47f4f54ff4f7f7fcff47fff76dfcfdf5f4f5fff6f54ffcfddg",
  "108/1f7f9f1f7ff11f7fd11fff913fff951fff9fffffff9fff9bffffd91f7f9fff7fd5ff7fbf3ffff11f7f",
  "931fff919fffbg13/1f6f1f9f5f083f4fc81fcf183fff2a9f4f185f5f5dg12/1f5fc83f4f4cff4f3f3fdff",
  "91f4f0a1fff28g14/cfcdff6f1f7f6f229fcfc8ffcf113fff1f1f4f105fff441f4f02ffff003f6fa23f4f4",
  "4ff4f7f3fcff01f4f0a1fff001f4fff5f6f0fffffff1f6f1fff5f119f4f40ffffff7fff46ff5f111f5f003",
  "f6ff2ffcf001f4f80ffffffff7f3f7fcff41fcf021f5ff11fff1f5f6f04ffffff1f6fff9ffff85f4fffffc",
  "ff03ffff21f4ff0bfeffa1f4ff2ffcff01f4ff83f4fffff5fff3fcff05f4ff61f4ff01f5fff7f6ff2ffcff",
  "9ff6f3f9f5f31ffffffffcf7f3fff201f4ff07f4f645f4ff6ffffff9fffa83f4fe4ff4f3f3fdff01f4f221",
  "f4f201f4f2fdf6ff2ffcff9ff6f1f1f4f0f1f5f5g11/0f5f4f7f1f4f0f1f6f0fffffff1f5f9f7fff5fff4f",
  "3fffffff3f6f2f1f4f4f3f7f3f7fef2fffcfcf3fef3f3f6f22ff7f667fef76ffff22ffffff3f6ff6ff6f22",
  "g12/3f6f66ff6fbfffeffa3f6f223f6f227f7f7fff6f2affefeb1f6f1f1f4f803f6f669fff1f3fff049fcf",
  "985f5f881f4f02ffcf005f4fc6bf4f45ff4f3fffcff0ffffff9fcf881f4f0f5f6f00ffcfe91f6f1f5f4f00",
  "5f4f44bfef323ffff21f4f121f4f001f4f42ffdf001f4f803f4f44ffcfbf3fcff15f4f4f1f4f041f6f0f5f",
  "6ff0ffcfc9"]

/-- Packed bitset 22 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask22 : Nat := sunMask% [
  "5f6f1f1f4f001f4f401feff03fff005f4f541f5f1fff5f0fffcff01f4f807f4f44ffffff3fcff01f4f021f",
  "4f001f6g11/dfddbfffff3f6f623f6f723fef32ffffff3f6f32ffffff3f6f22ffffffbfefaa7f7f66ff6ff",
  "f3ffff23f6f22bfefaf3f6f2f7f7f33ffffef1f7f1fff5f001f5ff21fdf113fff001f5f109fdff81f5f42f",
  "fdf001f5fc03f5f44ff5f3f3fdff01f5f425f5f011f5f0f7fff00ffffffff7f5fffffff9fefc83fcf183ff",
  "f0f1f7f189fdf885f6f4effcf08ffffff7f5f6cff4f3f3fcffdff6f2a1f4f081f4f0f5f6f08ffcfcd3f6ff",
  "f1f4ff07f6fff5fcff43ffff03f5ff01f4ff03f6ff2ffcff41f4ff03f4ff4ff6fff3fcff05f4ff71f4ff85",
  "f5fff5f7ff5ffcff91f7fff9fcf883f6fef1fcf9b3fff881f5f99ffffff1f4fbaffcf88ffffff3f6feeff4",
  "fbf3fcff81f4f8fffffff1f6f8fff6fafffffff1f6f1f1f4f003f4f41ffffff3fff001f4f101f4f001f4f2",
  "2ffcf021f4f803f4f64ff5fff3feff29fcf8a5f4f001f4f0f5fff20ffdfd91fef1f1fff441fcf401fcf10f",
  "fffff9fcfd83feff6ffdf02ffdf201fcf80bfdfddffcf3f3ffff0ffcf2f3fef001fcf0fffffffffdfcdfff",
  "fff9f4f849fcfcc9fcfb4bfff869f6f949f4f849fcf9effcf84df4f84ffffd4ffffbfbfcff4bf4f869f4f8",
  "49f4f8fffffffffcfcdffffffff7f33ff5f40ffff32ffff10ff7ff0ff5f0fffff02ffdf00ffdf88ffffeef",
  "f5f3fffdff0ff5f02ff5f00ff5f1fff7f10ffdfc9ffffffffcf10ffffffffeff2ffff55ffcf1fffcf54ffc",
  "f12ffdf1fffef90ffcf54ffff3fffcff4ffdf13ffcf10ffcf1fffef10ffcg13/023fff6fffffffbfff881f",
  "ff109fff881fff02ffff441fffa0bfffccffff7f3ffff0bffffaffff001fff1f5fff11ffffcd5f6f5f7f6f",
  "76g17/ddfefdcffffff5f4f56ffcff45f4fd47f4f54ff4f7f7fcff47fff76dfcfdf5f4f5fff6f54ffcfddg",
  "108/1f7f9f1f7ff11f7fd11fff913fff951f7f9fffffff9fff9bffffd11f7f9fff7fd5ff7fbf3ffff11f7f",
  "931f7f919fffbg13/1f6f1f1f5f083f4f481fcf183fff2a1f4f185f5f5dg12/1f5fc83f4f4cff4f3f3fdff",
  "91f4f0a1fff28g14/cfcdff6f1f7f6f229fcfc8ffcf113fff1f1f4f105fff441f4f02ffff003f6fa23f4f4",
  "4ff4f7f3fcff01f4f021fff001f4fff5f6f0fffffff1f6f1fff5f111f4f40ffffff7fff46ff5f111f5f003",
  "f6ff2ffcf001f4f80ffffffff7f3f7fcff41f4f021f5ff11fff1f5f6f04ffffff1f6fff9ffff85f4fffffc",
  "ff03ffff21f4ff0bfeffa1f4ff2ffcff01f4ff03f4fffff5fff3fcff05f4ff61f4ff01f5fff7f6ff2ffcff",
  "9ff6f3f1f5f31ffffffffcf7f3fff201f4ff07f4f645f4ff6ffffff9fffa83f4f64ff4f3f3fdff01f4f221",
  "f4f201f4f2f5f6ff2ffcff9ff6f1f1f4f0f1f5f5g11/0f5f4f7f1f4f0f1f6f0fffffff1f5f9f7fff5fff4f",
  "3fffffff3f6f2f1f4f4f3f7f3f7f6f2fffcfcf3f6f3f3f6f22ff7f667fef767fff22ffffff3f6ff6ff6f22",
  "g12/3f6f66ff6f3fffeffa3f6f223f6f227f7f7fff6f2affefeb1f6f1f1f4f003f6f661fff1f3fff049fcf",
  "985f5f001f4f02ffcf005f4fc63f4f45ff4f3fffcff0ffffff9fcf881f4f0f5f6f00ffcfe91f6f1f5f4f00",
  "5f4f443fef323ffff21f4f121f4f001f4f42ffdf001f4f803f4f44ffcfbf3fcff15f4f4f1f4f041f6f0f5f",
  "6ff0ffcfc9"]

/-- Packed bitset 23 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask23 : Nat := sunMask% [
  "g10/bfffffff9ffffdffffffdfdffd9fffffffdfffffffffdfdfbdffdfffffffffbfdffdffffff9fdg51/b",
  "g27/bg13/bg11/bg15/bg36/dfffffdfffffdg11/dg35/dffffbffffffdg251/dg20/dffdg20/dffdg36/9",
  "fdfbdfffffdffffffbfffbd9fdfbfbfffbfffdfffffdfffdfdfbfbg21/bfdfdffdbfffffffffbdg12/dfff",
  "ffdfffff9g11/9g13/dfffffdfffffffffbg29/bfdg21/dfdfffffffffdg35/dg19/dg17/dg25/bg17/bg4",
  "1/bg11/bg17/bg36/dg11/dffdfffffdg23/dffdg11/dg11/dg42/9g17/dg82/dfffffdg17/dg23/dg23/d",
  "g120/bfffffdffffdbffffdffffffdfffbg18/dffffbg11/bffffffdffffbfdfffffffffbg21/dfbdfffff",
  "dfffffdffffbfffdfbg24/dffdfffffffbg11/bg49/bfffffbg41/bg11/bg31/dfbg23/bfbg19/dfbg15/d",
  "fffffffbg17/bg13/9ffffddg10/dffffffbg23/dfdffdbfdfffffffffbg11/9fdfffffdg44/dg24/dffff",
  "dbfdfffffffffbg17/bfdfbg21/dg19/bg11/bg15/dfbg41/bg13/bfffbg17/bg31/bfffffffffbg11/bg3",
  "1/bfdffdg12/bfffbfbfdfbdffffbdffffffffdfffffffffbg13/dffdffffffbfdffdbfffbfffffbdg17/d",
  "ffffffbfffffbg25/dfffffdffdbfdfffffffffbg11/bffffdbfffbg13/"]

/-- Packed bitset 24 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask24 : Nat := sunMask% [
  "g18/9g11/dg13/dg27/bfdfffffffffbg123/bg101/bg279/dffdg20/dffdg47/dg12/bfffbfbfffbg19/b",
  "g28/dbfffffffffbdg18/dfffffdg11/dg13/dfffffdg75/dg55/dg17/dg43/bg53/bg17/bg51/dfffffdg",
  "38/dg11/dg42/9g124/dg23/dg23/dg144/dg22/dffffbg11/bffffffdffffbg42/dg10/bfffffbg35/bg6",
  "1/bfffffbg41/bg69/bfbg19/dfbg15/dfffffffbg37/dg46/dg107/dg104/dg111/bg71/bfffbg11/bg19",
  "/bg16/dg11/dbfffbfffffbdg24/bfffffbg69/bg13/"]

/-- Packed bitset 25 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask25 : Nat := sunMask% [
  "g44/dg11/dffdffdg11/dg494/dg20/dffdg20/dg50/dg71/dg62/dfffffdg41/dg272/dffdfffffdg23/d",
  "g14/dg179/dg215/dg116/dg209/dg17/dg92/dg77/dg29/dg104/dg200/dffffffffdg23/dg83/dfffffd",
  "g51/"]

/-- Packed bitset 26 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask26 : Nat := sunMask% [
  "g35/dffffffffdg14/dg533/dg71/dg32/dfffffdg32/dg11/dg50/dfffffdg149/dg164/dffdfffffdg38",
  "/dg11/dg167/dg47/dg167/dg278/dg47/dg110/dg107/dg56/dg47/dg200/dg47/dg11/dg68/dg45/"]

/-- Packed bitset 27 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask27 : Nat := sunMask% [
  "g23/dffffffffdg11/dg11/dffdg185/dg23/dg35/dg263/dg23/dg71/dg11/dg59/dg62/dfffffdg41/dg",
  "107/dg164/dffdfffffdg38/dg359/dfffffdg29/dg326/dg74/dg35/dffdg23/dfffffdg44/dg29/dffdg",
  "29/dg71/dg200/dffffffffdg107/dfffffdfffffdg45/"]

/-- Packed bitset 28 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask28 : Nat := sunMask% [
  "g14/dffdfffffdffffbfffffffffdfbfffdfbfffffffffdffdffdg11/dg79/bg47/bfffffbg36/dg40/bg1",
  "8/dffffbg30/dffffbdg10/bfffdfbdffffffffdffdffffffffdfffffffbg15/dg13/bffffffdg23/dffff",
  "fdffdfffffdg11/dfffffdffdffdg11/dfffffdfffffdffdffdg14/dg50/dg23/dg50/dg11/dg59/dg17/d",
  "g14/dg17/dg11/dfffffdfffffdg23/dg11/dg29/dffdfffffdg20/dffffffffdg200/dffdffdfffffdg23",
  "/dfffffdffffffffdg155/dg23/dg53/dg125/dffffbdg29/dg16/bg23/bg41/bfffffbfffdg23/dffffff",
  "fbg159/dg19/bfffffbg15/dg13/bfffdg25/bg30/dg35/dg77/dg29/dg29/dg17/dg14/dg13/bg27/dg37",
  "/bfffffbg35/bg17/bg23/bg66/dg10/bfffdfbfffdg23/dg25/bg21/dg35/dfffffdg23/dfffffdffdfff",
  "fbg13/"]

/-- Packed bitset 29 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask29 : Nat := sunMask% [
  "g23/dg20/dg11/dffdffdg11/dg272/dg17/dffffffffdffdffffffffdg23/dg179/dg23/dg50/dg71/dg6",
  "2/dfffffdg41/dg38/dg20/dffffffffdg203/dffdfffffdg23/dg14/dg155/dg203/dfffffdg29/dg116/",
  "dg209/dg17/dg56/dg35/dg77/dg29/dg104/dg209/dg23/dg83/dfffffdg32/dg18/"]

/-- Packed bitset 30 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask30 : Nat := sunMask% [
  "g17/dg41/dg94/bg47/bg42/dg40/bg18/dffffbg36/dg17/dg11/dg77/dg35/dg29/dg143/dg11/dg59/d",
  "g143/dfffffdg29/dg203/dg47/dg359/dffffbg30/dg16/bg23/bg41/bfffffbg35/bg179/bfffffbg29/",
  "bg60/dg35/dg77/dg29/dg29/dg46/bg65/bg41/bg17/bg23/bg77/bfffffbg150/dffffbg13/"]

/-- Packed bitset 31 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask31 : Nat := sunMask% [
  "g23/dg20/dg11/dffdffdg11/dg170/dg59/dg359/dg11/dg59/dg62/dfffffdg41/dg59/dg212/dffdfff",
  "ffdg23/dfffffdffffffffdg359/dfffffdg146/dg227/dg56/dg113/dg29/dg104/dg203/dfffffdg23/d",
  "g83/dfffffdg23/dg27/"]

/-- Packed bitset 32 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask32 : Nat := sunMask% [
  "g59/dg185/dg59/dg41/dg17/dg65/dg23/dfffffdg29/dg47/dg125/dg11/dg59/dg17/dg125/dg239/dg",
  "47/dg797/dg35/dg77/dg29/dg29/dg17/dg413/dg18/"]

/-- Packed bitset 33 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask33 : Nat := sunMask% [
  "dfffffffdfffffffffdffffbfffffbdfdffd9fdfffffdfffffdfff9fdff9g12/bffffbfffffbbfdff9bg13",
  "/dffdffffffbffffbg11/bffffffbffffbg18/bffffbg12/bffffbffffffbfffffbg10/bffffff9g11/9ff",
  "ffbdffffbbffffbg14/dfffffdfff9fdff9bfffffffdfffbffffbffffffdfdff9bg10/bg222/dg17/dffff",
  "bfffffbg12/dg34/bg30/bfffff9fdff9bffff9g11/b9fdff9bffffbffffffffdfffffdffbbfffffffdfff",
  "fffffbfffffbdfdff9bfdfffdffff9fffff99fffffdfffff9fffffdg11/9fffffbfffffffdfffffdffffff",
  "fffbfffffffdg23/dg11/dfffffffffdfdg15/bfffff9fffffffdfffffdfffffffffdg17/bg17/bfdg11/d",
  "g14/bg11/bfffffbfffffbg20/dffbg23/bffdffbffdg11/dffbg38/dffdffdfffffdffffffff9ffdg23/d",
  "ffdg11/9g18/bg16/bfffff99ffff9dg11/dffffdbg11/bffffbfffffbfffff9ffffffdffff9fffffddg41",
  "/dfdfffffdg17/dg32/dffdffdg108/9fffff9ffff99ffff9g12/9g11/dg29/bffffbffffff9ffffbbg34/",
  "bg11/bfffffbg41/bg42/9ffff9fffffbbfffffbfdff9dffffddfdg27/bg11/9ffff9bfdfffdg11/bfffff",
  "ffdfffbg23/bfdg15/bfdg27/bg23/dfffffdffffdg18/dfdffdg26/dg29/dg11/dffdffffff9fdff9g12/",
  "bffffbffdff9ffdffddfdfffffffff9ffffdbfdfffffdfffbffffbfffffbdfdffdbfdfffdfffffffdfffff",
  "ffffbfdg29/dg15/bfdg11/dg15/bfffffbg17/bfffffbg29/bg23/bg16/bfffffbfffffbg11/bffffffdg",
  "10/bg18/dffff9fffff9dg53/dg10/9ffffffdffff9dg10/bbffffbffffffbffffbdfffffffdfff9fdff9b",
  "fdfffffdfffbffffbg12/bfffffdffff9ffffff"]

/-- Packed bitset 34 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask34 : Nat := sunMask% [
  "ffffffffdfffffffffdg11/dfdfff9fffffffdfffffffff9g17/bg11/bg29/bg23/bg23/bg17/bg11/bg35",
  "/dg11/bg65/bg347/9fdg21/9fdfffbg13/dfffffdg27/dfffffbfffffdg23/dfffffdg11/9fffffbfffff",
  "ffdfffffdg111/dg37/dg167/dfffffdg11/dg81/9g35/bg23/dg467/bfffffbg41/bg11/bfffffbg25/dg",
  "47/dg57/dg55/dg29/dg69/dfffffffdfffffffffbg17/bfdg21/bfdg45/bfdg57/bg233/bg31/dfffffdf",
  "ffffffffbg17/bg17/"]

/-- Packed bitset 35 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask35 : Nat := sunMask% [
  "ffffffffdg23/dg11/dg11/dffdg26/dffdg566/dffdfffffdg14/dg17/dfffffdg29/dffdg62/dfffffdg",
  "41/dg23/dg35/dg47/dg164/dffdfffffdg38/dg77/dg281/dg314/dg266/dg104/dg278/dg38/dfffffdf",
  "fdffdg45/"]

/-- Packed bitset 36 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask36 : Nat := sunMask% [
  "dg22/bfffffbdfffff9g17/bg17/bffffbg11/bg24/bffffbg11/bffffffbffffbg18/bg17/bffffbg12/b",
  "g10/bffffffbg11/dg11/bg19/dg23/dfffbg251/dg22/bfffffbg12/dg34/bg36/9fdffbg17/bffffffbf",
  "fffbffffffffdg17/dffffffffbfffffbfffffbbfdfffdffffbg18/dg17/9fffffbfffffffdfffffdg17/d",
  "g47/dg15/bfffff9g13/dg45/bfdg26/bg11/bfffffbfffffbg47/bfffffbffdg59/dfffffdg11/dg38/bg",
  "35/bfffffb9ffffbdg29/bg10/bfffffbffffffdg11/dg41/dfdg23/dg284/bg47/bg53/bbg47/bg17/bg2",
  "5/dg99/dfffffdg55/dg29/dg21/dffffbg20/dffbg26/dg14/bg14/dfffdg17/bfdg59/dg21/bg17/bfff",
  "ffbg29/bg71/dg10/bg18/dffffbg96/bffffbg11/bffffffffdfffbfffffffdfffffdfffbg17/bg10/bff",
  "ffff"]

/-- Packed bitset 37 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask37 : Nat := sunMask% [
  "dg22/bfffffbdfffff9g17/9ffffbg12/bffffbfffffbfffffbg24/bffffbg60/bffffbg23/bg50/dfffff",
  "dg296/bfffffbg47/bg30/bfffff9fdffbg17/bg26/dffbbg22/bfffffbbfdfffdffffbfffffbbg11/9g17",
  "/9fffffbfffffffdfffffdfffffffffbg43/dg11/dg29/dfffffdfffffffffdg37/dg11/dg95/dg11/dg41",
  "/dfffffdfffffdg11/dg38/bg18/bg16/bfffffb9ffffbg30/bg10/bfffffbffffffdffffbffffffdg340/",
  "bg11/bg47/bg42/bffffbfffffbffffffbffffbg36/bg16/bg18/bfffffffdg27/bfdg69/dfffffdg23/dg",
  "112/bg41/bg18/dg17/bg31/dg51/bg17/bfffffbg29/bg23/bg47/dg10/bg18/dffffbfffffbg54/dg23/",
  "dg16/bg11/bffffffffdfff9fdffbbfdfffffffffbg17/bg17/"]

/-- Packed bitset 38 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask38 : Nat := sunMask% [
  "df7fff9f5fffbf7ffeg11/cffffffff7g15/9f5ffcff5g11/dfff9fffffff7ffedf7g15/bfffffbf7ffeff",
  "7ffeg44/7fffffffffbfffffbf7g11/7fffff7g17/5ffcg11/dfffffcffdg17/dfffff5ffeg14/dg11/5ff",
  "dg11/eg120/bffffeg11/dfffffdbfdfff9fdg11/dfff9fdffcffdfffffffffbfffffdg10/edfdfffdg10/",
  "dffffffffdffcff7g14/dg14/dfffffdg23/dfffff5g11/7g15/9f7fff9f7ffcff7ffdg11/ddg25/7ffcbg",
  "11/bfffffbffffefffffd9g10/efffffdbfffff9fffff9fdg15/9fffffbfffffffdfffffdfffffffffbfdf",
  "ffffffffbfffffffdg35/5ffc9fdffcg11/effffffff5ffdbfdfffffffffdffffeg14/dfffff5g11/dg14/",
  "dg14/7g14/dffffffff5g17/dffdg14/dg17/5g14/dg38/dffdffdfffffdffffffffcg14/dfffffdffffff",
  "ffcffdffffffffeg18/bg16/dg12/bg11/9ffffdg12/bfffffbffffeffffffdfffffdg11/df7fffff7ffeg",
  "32/dfffffdfffdf5ffeffdg11/dffffffffeg17/eg114/9fffffdffffd9ffffdfffffdffffff9g11/bg35/",
  "bg11/9g17/9g11/bf5ffeg11/eg30/bf5fffffffffbfdfff9f5ffffffffeg30/bg17/bffffeg18/bffffeg",
  "12/bfffffbffffefffffeg26/7fffbf5ffeg11/effdfffbf5g17/7ffeg14/dfffbfdffeffffffbfffffff7",
  "ffeffffff9f7fff9ffffdg11/dfffffe9ffffeffffffbg16/dbf7g15/df7ffeg14/7ffefffffdg29/dffff",
  "feg18/9ffffdbg11/bfffff9g10/cbfffffdffffefffffdff7g11/5g23/5g17/dg29/dfffff7g15/bfffff",
  "bfffffff7ffeg11/effffffbf7g21/bf7g15/bfffffff7fffff7g17/7fffff5ffeff7ffeg11/edfdffeff7",
  "fffffdfffffdfffdf5ffeff7g11/dg14/edf7fffdg22/cff5ffeg11/effffffbf5ffdbfffffffdfffffdff",
  "ebf5fffffffffbfffffff5fffffffffbg17/"]

/-- Packed bitset 39 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask39 : Nat := sunMask% [
  "ffffffffdg47/dffdffdg176/dfffffdg59/dg263/dg89/dfffffdg11/dg59/dg17/dg14/dg29/dfffffdg",
  "65/dffdg26/dffdffdg47/dg14/dg146/dffdffdfffffdg38/dg359/dfffffdg146/dg167/dg116/dg113/",
  "dg29/dg29/dg17/dg14/dg23/dg17/dg203/dfffffdg68/dffdg35/dfffffdfffffdg45/"]

/-- Packed bitset 40 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask40 : Nat := sunMask% [
  "g59/dg167/dg11/dg65/dg149/dfffffdg29/dg47/dg29/dg89/dg17/dg77/dg365/dg959/dg29/dg29/dg",
  "17/dg335/dg96/"]

/-- Packed bitset 41 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask41 : Nat := sunMask% [
  "dg53/9g23/dg35/bffffefffffeg54/bg64/eg26/dffeg41/eg266/dfffffdg57/bfffff9ffffeg47/ebg1",
  "1/bg10/effffffbg10/effffffbfffff9fffff9fdg29/dfffffdfffffffffbg11/bg43/dg29/dfffffdg47",
  "/dg53/dg53/dg53/dfffffdfffffdffffffffeg29/eg11/eg18/bg29/bg11/9g17/bg10/eg24/dg43/dfff",
  "ffdffffffffeg264/9g11/bfdffeg11/eg30/bfdg15/dg64/eg23/eg23/efffffeg30/bfdg17/dfffbfdg5",
  "1/bg17/dfffffdg23/dffffeg42/dffffeg17/eg41/eg18/bg17/bfffffdg10/effffffdffffeg20/dg23/",
  "dg69/bfffffbg22/effffffbg23/bg58/efffffeg11/edffffeg60/dg22/effdffeg18/bfdfffbfffffffd",
  "fffffdfffbfdfffffffffbg17/bg17/"]

/-- Packed bitset 42 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask42 : Nat := sunMask% [
  "g59/eg56/7ffeff7ffeg44/7g17/7g11/7fffff7g17/5ffeg44/dffeg26/5g14/eg230/dfffff7g65/7g11",
  "/7g17/7fffff7ffeg44/7ffeg23/eg17/eg20/dg47/dg53/5fffffdg23/5g41/7g11/dg29/7g23/5g107/d",
  "g20/eg32/dg125/7g53/5ffeffdg275/5ffeg125/eg47/eg41/eg14/dfffffdg20/eg23/eg17/effffffff",
  "7g32/eg44/7ffeg14/7ffeg107/effffffff7g11/5g71/dfffff7g29/7g23/7g23/7g29/7g23/dg47/dg65",
  "/7ffeg20/5g17/dfffff5g45/"]

/-- Packed bitset 43 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask43 : Nat := sunMask% [
  "bfffbbfbffbbfbfffffbfffbfbffbbddffff99ff99ddffdd99ffd9bbffbffdffddd9ff999bff9bbbffbbff",
  "fffffdfffd99ffd999ffbd9f9d99bbbbbffbd999fbfbbbffffff999dbf9fb999dddddd99ff99bbbfbffddd",
  "ddf99b9dd99d9bbbfbbbfffffff99d9d99f999b999dddffdddfb9f99fffffffbbbbbbbfbbb99fdbf99b999",
  "ddddddb99f99bbbfbffdfdddd99b99999dbbfffbbbfffffff99d99ddfddd9999bd9f9fb9bbbfbbfbbfbffb",
  "bfbbfffffbdddfff99bf99dddfdd999ff9bbbfbffddfddd9ffbf99ffdffbffbbfffffff99f999bffb9999f",
  "9g109/dff9f9fffffffbfffbfffbfffbfbfb9ffdff99f9d9ffffff99ffd9bg17/bffffbfbfbfbfffffffdf",
  "fddd9f9d9dffdddfffffffddfddfffdfdg13/dfdfffdfdddffddfdfddfddfffffffdddfdfddffdffdddg14",
  "/dddddfdffddfdddddbf99f99b9999fb9b99fbbbbbbffbbb9bfdbfbfbbbbdfdddd9b9f99ffffffffdddddb",
  "bb99fb9d9bg13/b9db9bbfbbb9b999d9f9fb9f99b99fb9bfdfbbbbbbbfbbbffffff99bf9bdddfdd999f99f",
  "bbfbffddfdfd99b9bbbffbbbbffbbfffffff9ff999ffb99d99b9dff9f9ff9bf9dfb9f9dfbffbbffffbbfbb",
  "fbff9ff99fddfddfd9f99fbbfbffddfddfbbfbbf9df9bfbffbbfffffffb9f9fffffffff9f9d9ff99999d99",
  "9fbd999fbfbbbbbffbb99ddbf99fddddddddd99df99bbfffffddddfd9dbd999df9bbbffbbfffffff9fd999",
  "9f99999d99dffffff99f999fbffbbfbfbbbbbfbbb99fdff99f99dddfdfd99ffd9fffffffdfdddd9fb99fff",
  "fffbbfbg14/99f999ddfddd9f999d9f999dfbf99dfbbbbfbbffbfffffffb9b99dddddddbbbfffbbbfbffdd",
  "dddd99b9df99ddfbffbbffffffff99d9dbbfbbf999d9d9fd99999999ffb9999fbbbbbbbfbbbd9fdbffdfdf",
  "dddddddf9bf99bbbfbffdfdfdddbb99b99d9bbbfbbbfffffffdddddbbf99999d99dffdf99f99d99fb9999f",
  "ffffffffbbbfbbfbff9bd99ffddddf99f9fffbfbffdddddf99bfffb9d9bfbfbbbfffffff99d9bfbfbbff9f",
  "99fbfbbbbfffffffbbbbbfbbfbfbbfbbbffffffbfbfbbffffffbbbfbbg13/bbbbbbfbfbbg18/bffbbbffff",
  "ffff99ddb99fd9fb99d9fbbfffbbfbfbf99fff99b9d9dddddf99dffdffbffffddddfdddfdd999ddbbbfbfb",
  "fffffff99fd99ff9f9bbbbg10/999ffffddg11/bfdf9dffdfb99fdffddfffffffffbfbffffddfdfbb9fdfd",
  "ddffffbbfffffffff9dbfdffd9fff9d9f9f9df99d9df9fffffbg12/9fbdff9dfff9ddddfddf9ff9bfbffff",
  "dddfddd9ff9dd9dfbbffffbffffffff9df99ffdf99dbffdfff9ddd9f999fbf999fbfbbbfbfbbbfdfdbfddf",
  "dddffffffddfffdfbffbffffdddd9fbf9d9fdfbfbfffbfffffffffd99ddffdfd9f99d9f999d999f9dfb999",
  "dg12/999fbf99bfdddddddd9f9f9dbbbfbffddffddd9f9d9fdf9fbbfbbffffffff9fd9f99f99dffffffbfb",
  "bbbbbbfbbfbbfbbfbfffbg30/bbbg10/bbfbbfbbfbfbbfbbbfffffffbbffbbbfbbbfbbbbf9f9f9b999d9bf",
  "b9d9bffffffbbffbf999fbf99bd9g13/bbffbffddddffbbfbb9d9fdbbbffbffffffff99dbbb9fd9f999d9f",
  "9f999ffffffffbfbbffbbbbbbbfbbb999dbf99b999ddfddd9f9f99bbbfbfffffffd9fb99bbbfbfbbfbbfff",
  "fffffdfddd99fd99ffffff"]

/-- Packed bitset 44 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask44 : Nat := sunMask% [
  "g11/bg11/bfffffbdfffff9ffff9dfffff9g23/9fffffbg23/9g132/bbfffbbffff9fffffbfffffffdfffb",
  "bbg15/dfdfffddg17/99ffffdffff999g249/dfffff99fffbg30/bffffbfbg17/9fff9dg36/dfffffdfffd",
  "fffffffddg10/ddfffffdffdg19/ddffffdfffdfddg33/dg13/dfffffdg11/dfffdffffdg30/dfdg10/ddf",
  "f9ffffffffbffbfffffbg13/ddfff9d9g10/ddfffdfdfffbffffbbffffbfffffffdfffffffff9df9g10/dg",
  "15/bfffffbffbffffffffbfdffffffdg10/ddffffbfffff9fffbfbg11/b9g11/9fffffffff9bdffdffffff",
  "fbfffbbbffff9bdffffffffddfdfffbbdg15/dfdffddfffffbbfffbg17/9g25/bfffbbbg16/dg28/dfffff",
  "fbbg17/bffffdg11/dfdffdfffffffbbffffbg11/9ffffdddfffffbfffffbg10/bfffff9g17/bg23/9dfff",
  "fffffdfffffffbfffbf9g11/ddffff9g21/df9fffbfffffbfffffffdfffffbfffdf9dg10/9dff9g17/bfff",
  "ffff9fff9ffdffff99fffffbffffdffffffdffffffffbg19/bfffff9g28/bbfffbg19/bbg16/bffffbg151",
  "/dg21/dg11/dg23/dfffffdg31/dfffffffff9dfff9g18/bfffffbdfff9ddffffdg12/dfffffffffdddfff",
  "fbffffbg17/d9dg10/dffff9fffffdg18/dffffdg30/dffffffbg22/dg11/bddg21/bfbg10/ddfffbfdfff",
  "ffbffffdg16/bg12/dg22/bbg59/bfffffbffffbbg12/bg10/bbg11/dffbg12/bfffffff9fffbg25/dffff",
  "fffffbffffbg14/dg123/"]

/-- Packed bitset 45 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask45 : Nat := sunMask% [
  "g23/bfffffbffffffbg35/bfffffbg167/dg35/dfffffddg17/dfffffdffffffdg255/bg35/bffffffbg17",
  "/bg148/dg35/dg84/dffffdddg10/dg16/bg12/dg12/9g10/dg15/bfffffbg11/bfdffffffdg26/bfbg11/",
  "b9g11/9fffffffff9bfffdg11/bbbffff9g11/dg29/dfffffbbfffbg17/9g29/bfbg52/bbg17/bg16/dfdf",
  "fdg30/ddg29/dg41/9dffffffffdg11/bf9g59/dfffffbfffffddg10/bfffbg17/bfffffffbfffbg14/bg4",
  "0/bg34/bbfffbg37/bg156/dg21/dg11/dg29/dg41/ddfffdg25/dfffdddffffdg12/dg11/dg27/dg17/9f",
  "ffffdg23/dg37/bg34/bddg21/bfbg10/dg12/bffffdg16/bg148/bg12/bg11/bg179/"]

/-- Packed bitset 46 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask46 : Nat := sunMask% [
  "g11/bg11/bfffffbdfffff9fffffdg29/9fffffbg167/9g35/dfdg34/99g255/bbg34/bffffbfbg17/bfff",
  "bg144/dg35/dg84/dg17/dg16/bg12/dg12/9g26/bfffffbffbffffffffbfdg17/ddffffbfffffdfffbg13",
  "/b9g11/9fffffffff9fdffdg11/bffffff9fdffffffffddg25/dffddfffffbbfffbg17/9g31/bg52/bbg17",
  "/bg16/dfdffdg30/ddg29/dg41/9dffffffffdg11/bf9g39/dfdfffbg13/dfffffbfffff9dg10/9fffbg17",
  "/bfffffffbfffbg14/bg11/dg28/bfffff9g28/bbfffbg37/bffffbg151/dg21/dg11/dg23/dfffffdg31/",
  "dfffffffffddg29/dg23/dg11/dg40/dffff9fffffdg18/dffffdg30/dffffffbg34/bfdg21/bfbg10/dg1",
  "2/bffffdg16/bg35/bbg59/bg10/bbg12/bg26/bg12/bg11/bg35/bg143/"]

/-- Packed bitset 47 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask47 : Nat := sunMask% [
  "g11/bg11/bfffffbffffffbg35/bg29/bg473/bg35/bffffffbg17/bfffbg216/dg66/ddfffffdg22/dg23",
  "/dg15/bfffffbffbg34/bfffffffffbg13/b9g11/9fffffffffdbg15/bbfffff9g11/dg29/dfffffbbfffb",
  "g17/bg29/bbg53/bg23/dg11/dfdg28/bffffdg13/bg10/bfffffdg17/bg23/ddg20/bf9g59/dfffffbfff",
  "ff9dg10/bfffbg17/bfffffffbg18/bg20/bg19/bfffffbg28/bffffbg42/bg151/dg33/dg29/dg31/dg10",
  "/dg29/dg23/dg11/dg29/dg15/bg103/ddg52/dg29/dg132/dffbg20/9g183/"]

/-- Packed bitset 48 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask48 : Nat := sunMask% [
  "g11/bg11/bfffffbffffffbffff9ffffffbg23/bg29/bg137/bg77/bfbg249/dfffff9ffffbg30/bg28/9d",
  "g46/dg20/dfffffdg23/dffffffffdg108/dg13/dff9g11/bg38/dfffdfdfffbffffbbffffbg47/bfffffb",
  "ffbffffffffbg35/bg14/9g11/9fffffffffdg17/bfffff9g11/dfffffbg17/dfffffdfffffbg52/bg54/b",
  "g37/dffdg44/bg59/dffffffffdg11/bg41/dg11/bg17/dffdg14/9g29/bg14/bg11/dffffffffbg54/bff",
  "ffbg42/bg151/dg33/dg23/dfffffdg31/dfffffffffdg41/dg23/dg29/dg16/9fffffdg96/bfdg21/bfbg",
  "45/bg148/bg204/"]

/-- Packed bitset 49 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask49 : Nat := sunMask% [
  "bg10/bg11/bfffffbdfffff9dffffddffffbdffffbg17/9g24/dfffd9dg12/bg10/bfffbfffffffddfffff",
  "bff9fddffffdffffffbffffddfffffdffdf9fffbfbfffbfffffff99ffff9fff9f99fffdg18/bbfffbbffff",
  "99g11/ddfffbddg10/dffffdfdfff99g23/dffff99g220/dg12/bfffbfffffffbfffbbfffff99fffbfffff",
  "fbdffffbg17/bffffbfbg22/dg13/dffdfffffdg19/dfffdfffffffddg10/dffffffdg22/ddffdfdfffdfd",
  "dfffbffffdff9ff9ff9ffbffbffbbffffb9fffffbfbffbffdfffbfdg11/dfffdffffdg30/9f9g10/9dg10/",
  "bbfffbbg10/99bffffddg16/ddfffdbdfffbg18/9g10/df9g11/bffffb9ffffffffbfffffbffbffff9g23/",
  "ddffffbfffff9fffbfffffbfffffffb9g11/9fffbfffff9fdffdfbdffbfbfffbffffff99fffffffffddddf",
  "ffbfdfffbffffffddfffdbfffdddfffffbfffbg13/9fff9g12/99fffbfbfffbfbfffbfbfffbf9ffffb9fff",
  "dddfffffdg29/bg17/9fffbddffffdfffffdfdffdfbfffffbg17/9fffddfdg21/dbdffdf9g39/df99fffff",
  "fff9fbfffbfbfffbf9g11/ddffffdffffffbg14/df9fffbfbfffbfffffffdfffdfbfff9f9dg111/bg23/bb",
  "fffbg37/bffffbffffbg35/df9dffffb9ff9fbbffffbfffbfddffffbbffbfddffffddg17/dffdf9fffbfbf",
  "ffbffffffff9ff9fffffffbbg11/dg63/dg31/dfffdfffffddg22/dg13/dfffffdg10/ddfffffdfffdg29/",
  "ddg10/d9fff9fbfff9fffffbfffffffdffffddfffdfffffffdg22/d9fffbfbfffbg11/9fdffffd9g10/b99",
  "ffdfbbffdg12/bfbfffb9bffdfddg16/ddfffffdffdfffffffbg11/9fffff9fffdffffffbfffffbbbffffb",
  "bffbg36/bg12/bfffffbfffffbfffbfffffffbfffbg23/bfffffbg77/bg25/bfffffbbffbbbfffb999ffff",
  "bfffbddffffbfdfffbfbfffffffffdbfffdbbfffffbg11/dfffdf9fff9ffffff"]

/-- Packed bitset 50 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask50 : Nat := sunMask% [
  "g11/bg11/bfffffbdfffff9fffffdg29/9g162/bg10/bg13/dg16/dffffffdg34/9g256/99g11/dg22/bff",
  "ffbfbg65/dfffdfffffffddg10/dffffffdg22/ddffffdfffdfddg27/bfffff9fffffbfffffffdfffffdg1",
  "1/dfffdg37/9g10/ddg15/bg18/ddg16/dg10/bg31/9g26/bfffffbffbg28/ddffffbfffffdfffbg13/b9g",
  "11/9fffffffffbfdffdg18/bg10/dffdfffffdg10/dfffffbfffdfdfffffbfffbg13/dfff9g31/bg16/dg3",
  "6/bg17/bg10/dg41/dfdg21/dffffdfdg41/9dffffffffdfbfffbfffffbf9g39/dfdfffbfffffbfffffffd",
  "fffffbfff9f9dg111/bg23/bbfffbg37/bffffbg40/dg19/bfffffddffffbfffbfddffffddg20/dg20/9g1",
  "0/bg12/dg63/dg35/dfffffddg53/dg10/dg41/dffff9fffffdfffffbg12/ddfffdfffffffdg22/dffffff",
  "bfffbg13/dg16/b9dg21/bfbffffbfffffddg16/ddg28/bg16/bfffffbbg59/bg11/bg39/bg204/"]

/-- Packed bitset 51 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask51 : Nat := sunMask% [
  "g11/bg11/bfffffbdfffff9fffffdg29/9g58/bg17/bg14/bg20/bg14/bffffffffbffbg27/bfffffbdg12",
  "/dg16/dffffffdfffbg30/dg249/bffffff9ffffbg30/bffffbg38/dg41/dg17/dg23/dg23/dg21/9fffff",
  "bfffffffdfffffdg11/dfffdg37/9g11/dg15/bg11/bdfffffddg16/ddfffdfffffbg31/9g26/bfffffbff",
  "bffffdg35/dfffffffffbffffffff9g11/bfffffffffbfdg21/bdg12/dfffffdg11/dg10/dg23/dfffbg17",
  "/bg17/bfdffffbdffffddfffffdg47/dfffffdg41/dffffffdg119/bg16/dg29/ddg111/bg23/bffffbg42",
  "/bffffbg61/ddffffffffbfddffffddg32/bffffffff9g23/dg99/dfffffdg23/dg30/dg10/dg41/dffffb",
  "g19/dg17/dg22/dffffbg19/dfffffdg10/bfdg23/bg28/ddfffffdg28/dg10/bfffffbg112/bg119/bbff",
  "ffb9f9fffffffffddg12/bfffffffffdfffffbg24/dfffbffffff"]

/-- Packed bitset 52 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask52 : Nat := sunMask% [
  "g11/bg11/bfffffbdfffff9fffffdfffffbg53/dg133/bfffbg77/bg257/9g35/bg43/dg32/dg26/dg23/d",
  "ffffffffdg72/dg35/dg13/dg11/bg23/dg17/dfffdfdfffbg49/dffffffffbfffffbffbg29/dg14/bg14/",
  "9g11/bfffffffffdfdfffffdg15/9g11/dg23/dfffffdg58/bg17/dg74/dffdg29/dffdg26/dg44/dfffff",
  "fffdg11/bg14/dg26/dfffffbfffffbg17/9ffdg135/bffffbg42/bg55/bffffffffbg38/dffdfffffbfff",
  "ffbffffffff9g11/bg11/dg63/dg31/dfffffffffdg65/dg29/dg11/dffff9fffffdg54/dg41/bfdg23/bg",
  "11/dg17/dg51/bg112/bg204/"]

/-- Packed bitset 53 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask53 : Nat := sunMask% [
  "g23/bfffffbdfffff9g11/bfffffbg76/bffffffffdfffffbfffffdg17/dfffffdffffffffbfffffbfffff",
  "fff9g11/9g23/bfffbg47/bg29/bg257/9g11/bfffffbg17/bg29/dg13/dg59/dg23/dg26/bg17/b9fffff",
  "bg11/bg17/dg35/dg25/bfffbg13/bfffffdg17/dfffdfdfffbg31/bg17/dffffffffbfffffbffbg29/dg2",
  "9/9g11/bg33/bg113/bg64/bg14/dg35/dg23/dg47/dg95/dg135/bg47/bg43/dg20/bg14/dg23/dffffff",
  "ffbfffffbffffffff9g23/dg63/dg41/dg37/dg17/dfffffdfffdg41/dffffbg60/dffffbg36/bfdg23/bg",
  "11/dg17/dg51/bg112/bg138/dg23/dg41/"]

/-- Packed bitset 54 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask54 : Nat := sunMask% [
  "g11/bg11/bfffffbffffffbg11/bg23/bg29/bg124/bfffffffffbfbfffbg20/bg19/bffbfffffffffbfbg",
  "18/bfbg236/bfffbffffffffdfffff9g35/bg10/bg15/bfbdg13/dg36/dg16/dfffffdffffffdg17/dg89/",
  "dg26/dg13/dbfbffbffffffbfbg14/bg17/bfffffdfffdfdfffbffffbfffffbg15/bfbg29/bfffffbg38/b",
  "ffffffffbg14/9g11/bfffffffffdff9fffff9g14/9g11/dffdg17/dffdfffff9g20/dff9ffdff9ff9g11/",
  "dfffffffbfffbfbg15/9ffdg20/dfffffffbfffffffffbg14/9fffffdffdg10/d9fffff9g22/b9fffffdg1",
  "0/bfffffddffffbffffffdg17/dfffffbg14/bfddffffddfbg11/bdffdffffffffdffdg17/dffdffffbg11",
  "/bffffffffddffbffffbbfddg13/bffbffbg20/bg17/bg11/bffffffffbg57/bfbffffffbfbg33/bffffbg",
  "18/bffbfbg33/bfbfffffffff9fffffdg22/dffffffffbg21/bfffffbg10/dg24/dffffffffdffdg17/dff",
  "dfffffdffdfffffbg10/dfffdffdffffdfffffffff9ffdfbfffffbg12/bg14/dffdfffffffbfffffddffff",
  "9ffbdffdg20/9fffffbfbg14/bfffffbg96/9fdfffffbg15/9fdg15/bfffffffbfffffdfffffbfff9g20/d",
  "ffdff9g124/ddfbff9dfbg14/dfffffbg23/ddffffbffbfffffbg138/"]

/-- Packed bitset 55 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask55 : Nat := sunMask% [
  "g11/bg11/bfffffbffffffbg11/bg23/bg29/bg161/bg53/bfbg255/bg35/bg97/dfffffdg141/dg13/dff",
  "bg11/bg14/bg23/dfffffdffffffffbfffffbg47/bfffffbg62/9g11/bfffffffffdg23/9g11/dg29/bg52",
  "/bfffffbg18/dg73/dg29/bg17/bg59/dffffffffbg11/bg41/bg11/bg20/dg14/bffbffbg20/bg17/bg20",
  "/bg59/bffffffbfbg33/bg257/bffffbg18/bg40/bg47/bfffffbg98/dg23/dg191/dffbffbffbg14/dfff",
  "ffbg177/"]

/-- Packed bitset 56 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask56 : Nat := sunMask% [
  "g11/bg11/bfffffbffffffbg11/bg23/bg211/bg33/bfbg389/dfffffdg141/dg13/dffbg11/bg14/bg23/",
  "dfffffdffffffffbfffffbg17/bg29/bfffffbg47/bg14/9g11/bfffffffffdg23/9g11/dg23/dfffffbg5",
  "2/bfffffbg92/dg29/bg17/bg11/bg47/dfffffdffbg11/bg41/bg11/bg20/dg14/bffbffbg20/bg17/bg1",
  "1/bffffffffbg59/bffffffbfbg33/bg64/bg38/dffffffffbg38/dg33/dg23/dfffffdg31/dfffffffff9",
  "ffffbg18/bg17/dg22/bdg29/bg16/bfffffbg96/bfdg53/dg161/dffbffbffbg14/dfffffbg23/dfffffb",
  "ffbfffffbg138/"]

/-- Packed bitset 57 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask57 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bg23/bg166/bg44/bg14/bg18/bfbg395/dg141/dg13/dffbg11/bg14/bg23/d",
  "fffffdffffffffbg23/bg29/bfffffbg38/bg23/9g11/bfffffffffdg23/9g11/dg23/dfffffbg29/9g22/",
  "bfffffbg47/bg44/dg29/bg17/bg11/bg47/dfffffdffbg11/bg41/bg11/bffffffffdg11/dg14/bffbffb",
  "g38/bg11/bffffffffbg59/bffffffbfbg33/bg28/bg228/bffffbfffffbg12/bg31/dfffffdffbg47/bff",
  "fffbg96/dfdg23/dg39/dg151/dffbff9ffbg20/bg177/"]

/-- Packed bitset 58 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask58 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bg235/bg33/bfbg389/dfffffdffffffdg107/dg26/dg13/dffbffbffffffffb",
  "g14/bg23/dfffffdffffffffbfffffbg17/bg29/bfffffbg62/9g11/bfffffffffdffdfffffdg14/9g11/d",
  "ffdg17/dffdfffffbg23/dffdff9g28/bg47/bg44/ddfffffdg22/bdfffffdg10/bg11/bffffffdg40/dff",
  "fffdffbg11/bg12/dg20/dffdffffbg11/bffffffffdffffffffbbfdg14/bffbffbg20/bg17/bg20/bg66/",
  "bfbg33/bg64/bg38/dffffffffbg144/9ffffbfffffbg12/bg31/dfffffdffbg30/bg16/bfffffbg96/dfd",
  "g23/dg29/dg36/dg125/dfbfffdfbg198/"]

/-- Packed bitset 59 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask59 : Nat := sunMask% [
  "g23/bfffffbffffffbfffdfffffffbfffdfbg15/dg29/dg16/bfffffbfbfffbfbffffffdfddffdfb9g22/d",
  "ddfffdfdfffffdbfffbfbffffffff9dffdfffdfff99g22/bfffbg43/bfffbg29/bfbg252/dffffffdg58/9",
  "dffffddg16/dg24/dg11/dfffffffffddffffdffffffddg15/ddffffffdffffddg10/dfffffbg11/bfbfff",
  "fffbffbffdfffff9fffdg11/dffffffbg29/b9ff9g10/dbfbff9bffffbbfbbffbfbffffffffbfffffdg17/",
  "dfffdf9ffbbffffbfffffbg12/dg25/dffffffffbfffffbffbg29/dg29/9g11/bfffffffffdff9fffff9ff",
  "ffffffbfffff9fffffdfffdfdffdffffffdg10/ddfdfffdfbfffdg16/dffdffddf9ff9dg18/bfffbfbg12/",
  "bffbffffffffbfffdg17/dbfffffffffbg17/bdbffffdfffffffffd9fffffbffffbg17/b9dfffddg10/bg1",
  "1/9fdffffdfffffbg32/9fd9ffffd9fbffbbfbbffbfbfffffffffdffdfdfffffffdg10/dffffbffbbffdfb",
  "g14/ddfffffffbbfdfdg129/bfffbg11/bfbg29/bfffbg43/dffbg15/bfbg12/dfffffdg17/dfdffffffdf",
  "bfffbfbffffffffbfffdff9ffffbbg10/dg23/9dffffffffdffdg10/bffffffddfdfbfdffffddffffbg10/",
  "ddffdffddfff9ddfffffffdg37/dfffdg13/dfffffdg27/dfffffdg11/dffffbfffffbg30/dg28/bg18/dg",
  "17/9fdfffffbg15/9f9fff9fffdfffdg17/dfffdfffdfbfffdffffbg11/dffdff9dg13/bfffffffbg39/bf",
  "bg11/bg12/bg17/bg17/dfbfffdfbg21/ddg22/ddffffffbffffdg139/"]

/-- Packed bitset 60 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask60 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bg235/bg33/bfbg389/dfffffdg23/dg117/dg13/dg29/bfffffdg17/dfffdfd",
  "fffbg49/dffffffffbfffffbg62/9g11/bfffffffffdg23/9g11/dg23/dfffffbg23/dg28/bfffffbg77/b",
  "g14/dg29/bfffffdg11/bg11/bg47/dffffffffbg11/bg14/dg23/bffbg20/dffffffffbffdg147/bfbg29",
  "/bfffbg64/bg38/dffffffffbfffffbffffffffbg23/dg23/dfffffffffdg23/dg29/dfffffffdffffffff",
  "fdg37/dfffdg13/dfffffdg27/dfffffdg11/dffffbfffffbg78/dg17/bfdfffffbg47/dfffffffffbg41/",
  "bfffffffbg53/bg50/bfffffbg53/bg144/"]

/-- Packed bitset 61 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask61 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffffbg70/bfffffbffffffdfdfffdfbg23/dfffffdffffffffbg14/9fffdff",
  "fffff9g23/bg47/bg500/bffffffbg11/9g22/bg29/b9g49/dg17/dfffffdg27/dg25/dffffffffbfffffb",
  "ffbg29/dg29/9g11/bg134/bg77/bg14/dg11/bg23/dg11/bg11/9g45/dfdg11/bfffbg43/bg33/bfdg131",
  "/bfffbg43/bg47/dffbg17/bg38/dg14/bg32/dg23/9fffffffffdg13/bg11/bg27/dfffffff9fffffffff",
  "dg37/dg17/dfffffdg33/dg11/dffffbfffffbg59/bg36/9fdfffffbg17/bg11/dg17/dfffdg29/dg17/bf",
  "ffffffbg39/bg13/bg50/bfffffbg53/bg144/"]

/-- Packed bitset 62 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask62 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffffbg229/bfffbg29/bfbg259/dg65/dg76/dg17/dffffffdg59/dg11/dg3",
  "7/dg16/bg11/bg20/dg17/dfffffdffffffffbfffffbg47/bfffffbg62/9g11/bfffffffffdffdfffffdg1",
  "4/9fffffdfffdfdffdffffffdg10/ddfdfffffbfffdg16/dffffffff9fffdg24/bg24/bfffdg18/bg28/db",
  "ffffdfffffffffddg29/dffffddg10/bg11/bffffffdg40/ddffffdg27/dfdg18/dffffbg23/ddffffffff",
  "bfdg147/bfbg33/bg43/dffbg17/bg38/dg47/dg23/ddffffffffdffdg17/ddfdfbffffffddg15/dfffdff",
  "ddfff9fdfffffffdg37/dg17/dfffffdg33/dg16/bfffffbg59/bg36/9fdfffffbg17/dg29/dfffdfffffb",
  "fffdg16/dffdffddg13/bfffffffbg39/bg62/dfbfffdfbg22/dg22/ddg11/dg139/"]

/-- Packed bitset 63 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask63 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffffbg83/dfddffdfbg23/ddffffdg23/9dffdfffffff9g23/bg47/bg288/d",
  "g89/dg47/dg29/dg116/dg49/dg17/dfffffdg27/dg25/dffffffffbfffffbg62/9g11/bg48/dg17/dg29/",
  "dg37/bg24/bg22/bg29/bg45/dffffddg10/bg18/dg52/bfffbg14/dg23/dffffbg35/dg131/bfffbg13/b",
  "g29/bg107/dg30/dg40/ddffffffffdffdg17/dffffbg23/ddffdffdffff9g47/dfffdg13/dfffffdg33/d",
  "g22/bg59/bg44/bg47/dfffdg29/dffdg22/bg39/bg68/dfbg21/dg23/dg152/"]

/-- Packed bitset 64 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask64 : Nat := sunMask% [
  "8ff8f78f22ff8f01f3ff04fbff40fbcf6ff79f1bf3ffffff8f08f38f02f3fff4f3df0ffffffcf3dfbbfbff",
  "b3fbffffff8ff0f3cf00f79ff8f68f00f28f01f2ff40f38f44f28f00f38f08f2cf00ffffffffcf92f29f51",
  "f3cf4ff7fffffbcf26f3ff9bfbaf04ff8ff1f2af00f28ffffe9f11f3ffffffff11f38f5df2ffffff8f99fa",
  "cf11ff8fd9f3cff7f68ff1f2cf1ff3fffdf2cf77f6fffffffff5f68ff1f6ffffffcffff68f0ff28f0ff2ff",
  "2ff3cf4ff68f0ff2cf0ffacf0fffaf2ff3effff6afeff2df0ff3fffff7cf2ff2ff9ff3afaffeaffffa9f1f",
  "f2fffafeg14/11f3af72f79f11fb8f18fecff0ffcf18f39f13f7ff54f6cfbff3fffcf2ef36faffb3f3af10",
  "f68ff0f28f10f38ff8ffff00fa8f03faff00fb8f42fa9f1ffb8f08facf00ff8f88fb8f4ffa8f42facf0ffb",
  "fffcfacf32faffffffef00ff8ff0faaf80fadfffffcf46f6df55f7ffffffcf44f6ffffffdf4cf6ffffffcf",
  "4cf7cf4ef6cf44f6cf4ffffffff6ef66fefff7ffefccfecff4f6dff5f7aff8f68f00f28f01f2ff0ff3fff0",
  "fa8ff9faaf2af2cf10ff8f0ff78f02f28f41f2cf0ff3ffffffef22f2ffbbfbffffff8ffff68f00f2ffffff",
  "ff41ff9f05ffff22ff8f40ff9f11ff8f18ffdf11ffffffffcff6ffdf5fffcf0ffffffeffdf33ffffb3ffaf",
  "89ff8ff8ffff00g10/08f3ff09f7fff8fbff48f3ff2af3fff8f3ffaaffff4ff7ffffffffc8fbff2ff3fffc",
  "ffff2af3fffff3ff08f7fff8f3ff09f3ffffffffcdfeff11fbff00fbff40fffff1faff0ffeff18ffff4cff",
  "ff02faff40faff0ffbfffcfaff77ffff93fbff08fefff8faff00faffffff9f21f2bf21f2ff21f39f79f39f",
  "21f29f29f6df61ff9f2df39f33f3df61f2df2ff3fffdffff2bffffb3f3ffffff9ff1f39f21f28ff8f69f10",
  "fa8f13fag12/afbafa9f18f2cf54ff8f18f3cf13f28f50f2cf9ffbfffcf2cf32f2ffb3f3g12/8f14ff8ff9",
  "fe8f8ffe8ff9feff9bff9fd9ffffffff8ff9ffcfa9ff8f89ff8f8bfe8fc9fecf8ffffffdfeffabfeg12/9f",
  "fdff8f89g110/affaf6ef6ef6af2bf2ff2ff3af6af2ffffffbf3bf7ffbg15/ef6effef2ff3fffef2ef2af2",
  "ffbbf3ff2af6affaf2bffbf38ff8f6af00f28f01f2ff00fb8f42f28f00f28f48f2cf4fffdf4cf7af22f2af",
  "f2f2cf8ff3fffdf3cf22f2ff93f3af0ff68ff0f68f20f28ff8f68f01f2af63f2ff00f38f40f2af11fa9f19",
  "f3cf20ff9ff8ffcf66f6ffffffff0ff3fffcf2dfa2f2ff97f3af00f68ff0f29f11f3cffcf7cf44f6g14/44",
  "f6cf6ff6ffffffff44ffef6ef7ff66fecf44f6ff5ff7fffdf6cf66f6ffd7f7ff54f6effefecf44f6fff8f6",
  "8ff0f28ff9faffffff8ff0f68ff0f2affef2fff0ffffffff8ffafacff4f6fffffffffcf2effafffff3f3ef",
  "f4f7cffcfe8ff2f2fffcf69f8cfa9f15ffffffffaf6ff2ef26f28f0ff2cf04fffffef3ffffff8f44f2cf0f",
  "fbfffcf2cf27f2ff9ff3bf4ff68ff4f28f04f28ffff69f1fff8f1ff2ff0ff38f4ff2df5ff78f0ff2cf4fff",
  "ff0ff3affff2af6ff2cf0ff3fffffacffff2ff9ff3ef4ff68ffffa8f0ff28ff8f6ff88fa8f01f2ff00f3cf",
  "4ff68f00faff88faef62ffffffff9f02f28f40f3ef2ff3fffcfeg12/af20f68ff8ff8f8ffafff8f6ef44f6",
  "cf45f6ff00ff8f40f2af22ff8f08f2cff8ffff88f39f13f38f50f2cf0ff3fffef2cf22f2ffffffaff0f68f",
  "fff28f00ff"]

/-- Packed bitset 65 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask65 : Nat := sunMask% [
  "8ff8f78f22ff8f01f3ff04f3ff40f3cf6ff79f1bf3ffffff8f08f38f02f3fff4f3df0ffffffcf3dfbbfbff",
  "b3f3ffffff8ff0f38f00f79ff8f68f00f28f01f2ff40f38f44f28f00f38f08f2cf00ffffffff8f12f29f51",
  "f3cf4ff7fffffbcf26f3ff9bfbaf04ff8ff1f2af00f28ffffe9f11f3ffffffff11f38f55f2ffffff8f99fa",
  "cf11ff8f59f3cff7f68ff1f2cf1ff3fffdf2cf77f6fffffffff5f68ff1f6ffffffcffff68f0ff28f0ff2ff",
  "2ff3cf4ff68f0ff28f0ff2cf0fffaf2ff3effff6af6ff2df0ff3fffff7cf2ff2ff9ff3afaffeaffff29f1f",
  "f2fffafeg14/11f3af72f79f11f38f18f6cff0ff8f18f39f13f7ff54f6cf3ff3fffcf2ef36f2ffb3f3af10",
  "f68ff0f28f10f38ff8ffff00fa8f03faff00fb8f42fa9f1ffb8f08facf00ff8f88fb8f4ffa8f42facf0ffb",
  "fffcfacf32faffffffaf00ff8ff0faaf00fadfffffcf46f6df55f7ffffffcf44f6ffffffdf4cf6ffffffcf",
  "4cf7cf46f6cf44f6cf4ffffffff6ef66f6fff7f7efccfecff4f6dff5f7aff8f68f00f28f01f2ff0ff3fff0",
  "f28ff9faaf2af2cf10ff8f0ff78f02f28f41f2cf0ff3ffffffef22f2ffbbfbffffff8ffff68f00f2ffffff",
  "ff41ff9f05ffff22ff8f40ff9f11ff8f18ffdf11ffffffffcff6ffdf5fffcf0ffffffeffdf33ffffb3ffaf",
  "89ff8ff8ffff00g10/08f3ff09f7fff8f3ff48f3ff2af3fff8f3ff2affff4ff7ffffffff48f3ff2ff3fffc",
  "ffff2af3fffff3ff08f7fff8f3ff09f3ffffffffcdfeff11fbff00fbff40fffff1faff0ffeff10ffff4cff",
  "ff02faff40faff0ffbfffcfaff77ffff93fbff00fefff0faff00faffffff9f21f2bf21f2ff21f39f71f39f",
  "21f29f29f6df61ff9f2df39f33f39f61f2df2ff3fffdffff23ffffb3f3ffffff9ff1f39f21f28ff8f69f10",
  "f28f13f2g12/afbafa9f18f2cf54ff8f18f38f13f28f50f2cf9ffbfffcf2cf32f2ffb3f3g12/8f14ff8ff9",
  "fe8f8ffe8ff9feff9bff9fd9ffffffff8ff9ffcfa9ff8f89ff8f8bfe8fc9fecf8ffffffdfeffabfeg12/9f",
  "fdff8f89g110/affaf6ef6ef6af2bf2ff2ff3af6af2ffffffbf3bf7ff3g15/ef6effef2ff3fffef2ef2af2",
  "ffbbf3ff2af6affaf2bffbf38ff8f6af00f28f01f2ff00f38f42f28f00f28f48f2cf4fffdf4cf7af22f2af",
  "f2f2cf0ff3fffdf3cf22f2ff93f3af0ff68ff0f68f20f28ff8f68f01f2af63f2ff00f38f40f2af11f29f19",
  "f3cf20ff9ff8ffcf66f6ffffffff0ff3fffcf2df22f2ff97f3af00f68ff0f29f11f3cffcf7cf44f6g14/44",
  "f6cf6ff6ffffffff44ffef6ef7ff66f6cf44f6ff5ff7fffdf6cf66f6ffd7f7ff54f6effefecf44f6fff8f6",
  "8ff0f28ff9faffffff8ff0f68ff0f2affef2fff0ffffffff8ffafacff4f6fffffffffcf2effafffff3f3ef",
  "f4f7cffcfe8ff2f2fffcf69f8cfa9f15f7ffffffaf6ff2af26f28f0ff2cf04fffffef3ffffff8f44f2cf0f",
  "f3fffcf2cf27f2ff97f3bf4ff68ff4f28f04f28ffff69f1fff8f1ff2ff0ff38f4ff2df5ff78f0ff2cf4fff",
  "ff0ff3affff2af6ff2cf0ff3fffff2cffff2ff9ff3ef4ff68ffff28f0ff28ff8f6ff88fa8f01f2ff00f3cf",
  "4ff68f00f2ff88faef62ffffffff9f02f28f40f3ef2ff3fffcf6g12/af20f68ff8ff8f8ffafff8f6ef44f6",
  "cf45f6ff00ff8f40f2af22ff8f08f2cff8ffff08f39f13f38f50f2cf0ff3fffef2cf22f2ffffffaff0f68f",
  "fff28f00ff"]

/-- Packed bitset 66 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask66 : Nat := sunMask% [
  "9fffffbg16/bfffffbdfffff9g11/bfffff9g22/bdg10/bg11/bffffffdfffff9f9ffbffdffbfffffbffff",
  "ffdfdfff9f9ffbffdfffffffffdf9fffffdfffffdffffffffbdfffffff9fffbf9fffdffffbbf9ffbbg23/b",
  "g19/dfffbfdg17/dg255/9g11/9f9ffbfffffbfffffbg12/dfdfffbfdfff9fdfffffffffdfdffffffffbdg",
  "13/dfffdfffffbf9ffbffffffdfdfffdfdg21/dfdg11/dg15/dfdg23/dfffdfffffdfffffbg10/b9f9ffbf",
  "ffffbfffffb9ffffbbfbffbffdfffbfdg11/dfffdfdg17/bffbffffffdfffffdf9ffbg12/bfbfffffffffb",
  "fffff9f9fffff9fffffdfffffffffdfffffffdfffdfdfffffffffdfffffffbfffbf9g11/9g17/9ffffffff",
  "bfffffbffbffbg47/bffffffff9g11/bffbffffffffdfffffdffbg20/dfffffdfffffdg11/dg23/dffbg11",
  "/bffdffbffffffbffffbbg16/bfffffb9fffffdg23/dg22/bffffffdffffbg44/dfffffdg11/dg11/dg39/",
  "9fffff9f9g15/bg11/9g17/9f9fffffffffdfdg27/dfffff9fdg111/bg22/bbffffbg47/bffffffffbffbf",
  "fbg21/bf9fff9f9ffbfffffbbfffffdfdfffffffffdfdfffffdfffbg11/dfdffffffffbdffffbffffffbf9",
  "fffdg11/bfffffffdg15/bfffffff9fffbf9g47/9fffbg17/dfffffdg23/dg31/dfffffdfffffffffdg13/",
  "dg11/dfffffffffdffffbdffffbg17/bg41/bg18/dfffffdg11/9f9ffb9fbfffffffffbffffbffbffbff9f",
  "fbdfdg17/dfffdfdffffffffbdffffbfffffbbfffffdffffbbfbffbbfffffbfbg27/bfbffbg41/bffbffbg",
  "11/bffffffdg10/bdffffbg12/dffffbg18/dg47/dg29/bffffbbfbfffdf9ffbdfffffffdfff9f9fffffff",
  "ffdg23/bfffffdffffb9f9fff"]

/-- Packed bitset 67 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask67 : Nat := sunMask% [
  "g23/bfffffbdfffff9g17/bg22/bg36/9fdffbg11/bffffffdfdg11/dg17/dfffffdffffffffbg12/bfdff",
  "fdffffbffdfffbg23/bg19/dfffffdg17/dg255/dg28/bg12/dg11/bg11/dg10/bg36/dfdfffdg23/dfdg1",
  "1/dg15/dfdg23/dfffdg11/bg11/dg17/9fffffbfffffffdfffffdg15/dfdg35/dg27/bfffff9fdfffffdf",
  "ffffdg17/dfffdg23/bg13/dg26/bfffffbg53/bffffffffdg23/dg29/dfffffdfffffdg11/dg38/bffdg1",
  "4/bg17/bffffff9fffffdg53/dffffbg50/dg23/dg255/bg23/bffffbg47/bg42/dg10/bffffffffdfffff",
  "ffffdfdg21/dg10/bfffffbffffffffdfffdg11/bfffffffdg27/bfdg69/dfffffdg23/dg83/dffffbg65/",
  "bg18/dg17/bfdg29/dffbg26/dg14/bffffffbg10/bffffffbfffffbg76/bg17/bg17/bg138/dfffffffdg",
  "15/dg29/dg11/"]

/-- Packed bitset 68 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask68 : Nat := sunMask% [
  "dg22/bfffffbdfffff9g17/9g23/dg10/bg18/dfffff9fdffbffdffbg26/dg17/dg15/dfffffffdfffbfdf",
  "ffdffffbffdg47/dfffffdg17/dg278/bfffffbg84/dfdg57/dfdg23/dg15/bg11/9fdg15/9fffffbfffff",
  "ffdfffffdg11/dfffdfdg35/dg33/9fdfffffdfffffdfffffffffdfffffffdfffdg23/bfdg11/dg26/bfff",
  "ffbfffffbg47/bffffffffdg104/bg11/bg17/bbg16/bfffffbg53/bg11/bg50/dg11/dg11/dg255/bg119",
  "/9fdffbfffffbffffffffdg11/dfffffffffbg11/dg11/dffffbg12/dg11/bfffffffdg23/dfffbfdg51/b",
  "g17/dfffffdg23/dg47/dg35/dg28/bg60/dg49/dg29/dg21/bg17/bfffffbg29/bg71/dg10/bg18/dffff",
  "bg108/dfdg11/dfffdfdfffffffffdg37/dfff"]

/-- Packed bitset 69 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask69 : Nat := sunMask% [
  "g23/bfffffbdfffff9g11/bfffffbg59/9ffffbfffffbfffffbffffffdfffff9ffffbg48/bfffffdfffffb",
  "g371/dg11/bg41/dg17/dfffffdg23/dg29/dg35/dg16/b9g16/b9fffffbffffbffffffbg17/dg35/dg35/",
  "9g35/dg23/bg40/bfffffbg53/bg144/bg88/bg455/bg24/dg23/dg16/bg12/dg125/dg107/dffffbdffff",
  "bg102/bg53/dg16/bg12/dffffbg12/bg76/bg17/bg17/bfffffbg126/dfffffdg23/dg29/dfffffdfffff"]

/-- Packed bitset 70 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask70 : Nat := sunMask% [
  "g23/bfffffbg71/bg14/bffbfffffbfffffbg17/bg14/bg47/bffbg551/bffbffbg11/bg11/bg62/bffbg1",
  "4/bg116/bfffffbffbg71/bg122/bg17/bg71/bg170/bg275/bfffffbffbfffffbg59/bg257/bg104/bg21",
  "2/bg204/"]

/-- Packed bitset 71 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask71 : Nat := sunMask% [
  "dfffff9g16/bfffffbdfffff9g17/9ffffbfffffbdg11/dffffbg24/9ffffe9f3ffeff3ffeg18/bfffffff",
  "bg11/bffedf7fffdg11/dfffffffbfffff7fff9fffffffbg11/3ffbg11/bfffffbg14/bg14/efffffaffff",
  "fbg29/eg12/df7fff9f3ffbfffffbffffff9ffffbdffffbffbfffffbfffffffffbfffffdg16/bffbfffbff",
  "fffbffffbff7g119/3ffaff7ffafffffbg17/bff3fffffbg20/bg20/7g11/bffadfffffdf7ffeg44/7ffed",
  "ffffedg16/eg11/efffffeffffffbffffe9ffffa9f3ffag17/effffffff3fffffffffdf7ffe9g10/bg11/a",
  "g12/bffffeff7ffeg12/9fbfffffffffdg19/bfffffffffdfffffdf7fffdg23/bfffffbg25/3ffffffffbf",
  "ffffbffbffbg29/bfffffbg20/7ffffffffbff3g17/bffbg17/affffffffbg14/eg11/bg14/bg14/ag14/3",
  "ffabf7fffffffffdffffbffbffaffffffff7fffffffff9f3ffbfffffafffffbg14/bg14/bffffff9g43/7f",
  "ffffffffdf7ffa9ffffadffffbffffffdffffag20/7fff9fffffbfbg15/dg11/9g13/bfff9fbfffdg35/9g",
  "119/bffffeff7ffebf7ffafffffbfffffbg32/7ffffffffbg11/bffffffff7g23/3fffff7ffbfffffbdfff",
  "ffdfbffaffffffff7g11/7ffafffffadg11/dffffag12/dg16/eff7ffabf7ffafffffbfffffbfffffebf7f",
  "fbff7g11/7ffeg11/bg11/effffffbfffffbffffeff7fffdfffffdg23/dffffeffffffff7g11/7ffedg17/",
  "dffffeg17/efffffefffffeg11/bg17/ag23/ag41/efffffbg12/9fbg23/7fffffbg15/9fffffdg11/dfff",
  "ffffbfffbf7fffdfffffff3fff9ffffe9fbfffffbfffffffffdg11/9f7fffff7fffffbfffffffffbf7ffeg",
  "12/dffffeffbfffff7ffeg23/eff7ffeg12/dffffafffffbff7fffffffffdf7ffadf7ffbfffffbg20/7ffe",
  "dg23/df7g21/df7g15/dfffffdf7fffdg37/7fff"]

/-- Packed bitset 72 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask72 : Nat := sunMask% [
  "dfffff9g16/bfffffbg24/9ffffbffffffdg11/dg29/dfffff9f7fffff7g47/7fffdg11/dg13/7fffdg34/",
  "bfffffbg308/7ffbg26/7g47/7g21/df7g47/7fffffffffdg41/bg11/9g47/bg59/9g11/dg29/dfffffff7",
  "fffdg55/7ffffffffbfffffbfffffbg56/7g11/7g38/bg65/bg17/bg17/bfffffbg65/bffffff9g43/7fff",
  "ffffffdf7ffbbg17/dffffbg240/bg13/7ffffffffbfffffbg86/7ffffffffbfffffbdfffffdffffbg20/7",
  "ffbffffffdg11/dffffbg12/dg19/7g27/bf7fffff7g11/7g33/bg17/dfffffdg23/dg13/7g33/dg64/bg2",
  "3/bg60/dg25/7g21/bfffffdg23/bf7g11/7fffbfffffbg29/bf7g21/bf7g29/7g45/dffffbfffffbg12/d",
  "ffffbg36/dg25/7g23/7g23/7g41/7fff"]

/-- Packed bitset 73 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask73 : Nat := sunMask% [
  "g59/bg23/bg29/eff7ffeff7ffeg44/7g29/7g26/bg47/efffffeg35/eg230/7ffaff7ffbg74/7g14/afff",
  "fffff7ffeg44/7ffefffffeg17/eg11/efffffeg20/7g215/7g20/bg65/bg41/ag23/eg59/ag23/ag23/bf",
  "ffffeg35/bg62/7ffag269/effffffff7ffag65/bg41/bg17/ag20/7ffeg23/ag35/bfffffbg125/eg23/e",
  "g23/eg17/eg11/eg53/ag41/efffffbg92/7g20/eg32/7g23/7ffeg26/7ffeg26/7g20/bfffffbg14/7fff",
  "ff7g29/7g53/7g23/7g45/"]

/-- Packed bitset 74 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask74 : Nat := sunMask% [
  "g23/bfffffbg29/bg56/bg35/bg11/bg29/bg17/bg47/bg323/bfffffbg53/bg122/bffbffbg65/bg155/b",
  "fffffbffbffbg68/bg119/bffbg17/bffbffbg50/bg14/bg89/bg74/bfffffbg275/bffffffffbfffffbg3",
  "5/bg23/bg47/bfffffbg203/bg17/bg23/bg62/bg29/bg41/bg17/bg53/bg116/bg156/"]

/-- Packed bitset 75 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask75 : Nat := sunMask% [
  "g116/bg35/bg41/bg65/bg77/bg29/bfffffbg35/bg137/bg41/bg53/bg125/bg233/bg731/bg437/bg29/",
  "bg41/bg17/bg327/"]

/-- Packed bitset 76 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask76 : Nat := sunMask% [
  "ffffffbg16/bfffffbffffff9g11/9fffffbg23/dg17/dffffbg12/9fbdfbbffdfbfffffbfffffbdffdff9",
  "ffdfbdfbdg10/bffffffdg14/dg13/bdffdfffffbfbffbg20/bffbg20/bg23/bffbg272/bg11/bfffffbff",
  "fffbg47/bffffffdffffbg18/dg20/dg29/dg26/dffffffffdg14/dffbfbdfbg11/b9fffffbfbffbffffff",
  "9fbg15/dfbffbg11/bg18/9ffffbg12/bg17/9g100/bfffffbffbg11/bg23/bffbg20/bg11/bg12/dg35/d",
  "g17/dg11/dg17/dg20/bffffbbg35/bg22/bg29/bg14/bdfbffbg24/dfbfffdffffbfffffbffffffdg11/d",
  "fffffffbg30/dffffffffdffffbg15/bffdffffffffdfbfffbfbffffffdffffbffffffdg23/dffbg133/bg",
  "17/bfffffbg23/bg23/bg23/bfffffbffbfffffbg18/dfffffdg17/dg11/dffffbg12/dffdffdfbfffffff",
  "ffdfbffbg11/bffffffffbdffdfbdfbdffdg22/bffbffffffdg13/bdffdffdffdfbffbffffffdffdg35/dg",
  "17/dg11/dffdg40/bfffdfbg15/dg11/dg47/dg26/bfbg29/bg21/dg11/dffffbg12/dffdfbg12/9fbfffb",
  "fbffbg18/dg13/bfffbg11/dg11/dffffbg17/b9ffffbfffffffffdfbfffdfbg12/dffffffffdg23/dffff",
  "fffbg21/dg50/dfffffdg23/dg35/dfffff"]

/-- Packed bitset 77 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask77 : Nat := sunMask% [
  "g23/bfffffbg95/bfffffbg32/bg35/bg11/bg23/bg533/bg14/bffffffffbg200/bfffffbffbg59/bg11/",
  "bg212/bg134/bg215/bg71/bg98/bg56/bg59/bg11/bg122/bfffffbg104/bg107/bg104/bfffffbg198/"]

/-- Packed bitset 78 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask78 : Nat := sunMask% [
  "g23/bfffffbg71/bg50/bg11/bg47/bg23/bg23/bg299/bg23/bg59/bg125/bffbg11/bg11/bffffffffbg",
  "188/bfffffbffbg71/bg212/bg134/bg29/bfffffbg284/bfffffbg59/bg47/bffffffffbg200/bg104/bg",
  "29/bg38/bg17/bg20/bg35/bg32/bg17/bfffffbg17/bg198/"]

/-- Packed bitset 79 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask79 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffffbg83/dffdffdffdg16/bg21/dg13/bdffdfffffffbg23/bffbg44/bffb",
  "g351/dg101/dg43/bffffffbg11/9g17/dffffbg30/dg35/9g100/bfffffbg62/bg11/bg48/dg17/dg29/d",
  "g62/bg22/bg29/bg45/dfffffdg10/bg18/dg47/dffffbg15/bg26/dffffbffffffdg160/bg47/bg23/bg5",
  "7/dfffffdg50/dg41/dffffffffdffdg22/bfffffffffdg13/bdffdffdffffbg81/dg46/bg104/bg107/bg",
  "39/bg68/dfbg12/dffffffffdg23/dfffffffbg72/dfffffdg23/dg41/"]

/-- Packed bitset 80 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask80 : Nat := sunMask% [
  "g23/bfffffbg71/bg62/bg47/bg23/bffbg20/bg26/bg482/bffbg11/bg41/bg11/bg155/bfffffbffbg38",
  "/bg32/bg302/bg44/bg215/bg104/bfffffbg107/bffffffffbg38/bg161/bg104/bg29/bg77/bg110/bg5",
  "3/bg144/"]

/-- Packed bitset 81 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask81 : Nat := sunMask% [
  "g17/bfffffbfffffbg11/bg17/bfffffbg35/bg50/bg11/bg29/bg17/bg26/bg47/bg50/bffbfffffbg11/",
  "bfffffbffbfffffbg14/bfffffbg11/bffbg14/bffbffbg20/bffbffffffffbdfbfffdg10/bdffffbg18/d",
  "fffffffbffbffffffdg13/bg44/bg30/dg23/dffffbg30/dg65/dfffffdg22/bffbfffffffffdfbfffdfbf",
  "ffffffffdffffbfffffbffbg11/bg11/bg155/bfffffbffbffbg29/bfffffbg32/bg131/bffffffffbg20/",
  "bfffffbffbg83/bfffdfffffdg29/dfffffffbg44/bg29/bdffffbg18/dg23/dg136/bg23/bg41/bg38/bf",
  "ffffbg35/bfffffbg33/dffffbffbg23/bfffdfbfffdg10/bg26/bg21/dg41/dg17/dg29/dg49/bg27/dg1",
  "3/bg33/dfffffdg22/bg29/bg41/bg17/bg17/bg35/bg74/bg15/dfffffdg19/bg11/bfffdg17/dg122/"]

/-- Packed bitset 82 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask82 : Nat := sunMask% [
  "g23/bfffffbg71/bg50/bg11/bg47/bg371/bg59/bg125/bffbg11/bg20/bg20/bg11/bg155/bfffffbffb",
  "g32/bfffffbg32/bg140/bg161/bg74/bfffffbg284/bfffffbg41/bg65/bfffffbg41/bg161/bg104/bg2",
  "9/bg113/bg128/bg144/"]

/-- Packed bitset 83 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask83 : Nat := sunMask% [
  "g152/bg11/bg29/bg17/bg125/bg29/bfffffbg35/bg53/bg17/bg35/bg65/bg59/bg125/bg233/bg71/bg",
  "167/bg587/bg341/bg29/bg41/bg17/bg17/bg35/bg273/"]

/-- Packed bitset 84 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask84 : Nat := sunMask% [
  "g23/bfffffbg71/bg62/bg47/bg26/bg47/bg164/bffbffffffffbg17/bg32/bg23/bg230/bffbg11/bg20",
  "/bg20/bg11/bg155/bfffffbffbg38/bg32/bg131/bffffffffbg20/bg140/bg44/bg29/bfffffbg203/bg",
  "80/bfffffbg80/bg26/bg47/bg161/bg104/bg29/bg77/bg35/bg74/bg53/bg144/"]

/-- Packed bitset 85 in the quad geo2r01neg z certificate. -/
noncomputable def certificateQuadGeo2R01NegZMask85 : Nat := sunMask% [
  "g152/bg11/bg47/bg125/bg35/bg53/bg23/bg11/bg17/bg101/bg30/dg23/dffffbg30/dg71/dg22/bg41",
  "/bg191/bg71/bg131/bg29/bfffffbg90/dfffffdg29/dg52/bg30/dffffbg18/dg23/dg323/dffffbg30/",
  "dfffffdg101/dg17/dg29/dg77/dg53/dg22/bg29/bg59/bg17/bg35/bg90/dfffffdg35/dg140/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R01NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R01NegZMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R01NegZMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R01NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R01NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R01NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R01NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R01NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R01NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R01NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R01NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R01NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R01NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R01NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R01NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R01NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R01NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R01NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R01NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R01NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R01NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R01NegZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R01NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R01NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R01NegZMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R01NegZMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R01NegZMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R01NegZMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R01NegZMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R01NegZMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R01NegZMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R01NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R01NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R01NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R01NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R01NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R01NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R01NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R01NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R01NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R01NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R01NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R01NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R01NegZMask43
private noncomputable def m44 : Nat := certificateQuadGeo2R01NegZMask44
private noncomputable def m45 : Nat := certificateQuadGeo2R01NegZMask45
private noncomputable def m46 : Nat := certificateQuadGeo2R01NegZMask46
private noncomputable def m47 : Nat := certificateQuadGeo2R01NegZMask47
private noncomputable def m48 : Nat := certificateQuadGeo2R01NegZMask48
private noncomputable def m49 : Nat := certificateQuadGeo2R01NegZMask49
private noncomputable def m50 : Nat := certificateQuadGeo2R01NegZMask50
private noncomputable def m51 : Nat := certificateQuadGeo2R01NegZMask51
private noncomputable def m52 : Nat := certificateQuadGeo2R01NegZMask52
private noncomputable def m53 : Nat := certificateQuadGeo2R01NegZMask53
private noncomputable def m54 : Nat := certificateQuadGeo2R01NegZMask54
private noncomputable def m55 : Nat := certificateQuadGeo2R01NegZMask55
private noncomputable def m56 : Nat := certificateQuadGeo2R01NegZMask56
private noncomputable def m57 : Nat := certificateQuadGeo2R01NegZMask57
private noncomputable def m58 : Nat := certificateQuadGeo2R01NegZMask58
private noncomputable def m59 : Nat := certificateQuadGeo2R01NegZMask59
private noncomputable def m60 : Nat := certificateQuadGeo2R01NegZMask60
private noncomputable def m61 : Nat := certificateQuadGeo2R01NegZMask61
private noncomputable def m62 : Nat := certificateQuadGeo2R01NegZMask62
private noncomputable def m63 : Nat := certificateQuadGeo2R01NegZMask63
private noncomputable def m64 : Nat := certificateQuadGeo2R01NegZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo2R01NegZMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R01NegZMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R01NegZMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R01NegZMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R01NegZMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R01NegZMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R01NegZMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R01NegZMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R01NegZMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R01NegZMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R01NegZMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R01NegZMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R01NegZMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R01NegZMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R01NegZMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R01NegZMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R01NegZMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R01NegZMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R01NegZMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R01NegZMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R01NegZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [31759, 14, 22228, 63828, 22298, 141093, 63787, 40761, 126884, 137402, 68329, 22640, 31202,
    50381, 417, 91504, 16893, 135881, 22813, 40991, 31275, 63859, 80694, 95940, 173951, 64978,
    44415, 33640, 17086, 68818, 7339, 688, 113739, 16907, 50789, 562, 125049, 151792, 100730,
    172722, 34239, 158486, 129276, 91584, 44262, 44461, 96071, 44648, 193040, 172781, 113595,
    120865, 180206, 167230, 99005, 50954, 1165, 18138, 28183, 44711, 198265, 41038, 28553, 60226,
    44878, 136266, 23194, 84474, 2680, 84623, 78887, 95981, 66283, 981, 60328, 38597, 107940,
    179735, 32404, 145547, 180959, 65318, 84596, 18334, 69061, 7474, 65180, 18368, 129326, 168456,
    113374, 175577, 23310, 64413, 38967, 138030, 134263, 23349, 108103, 134424, 17783, 60257,
    29524, 33767, 1137, 25719, 19002, 96242, 45635, 10882, 128836, 24596, 113338, 127808, 34963,
    100835, 52051, 173732, 155812, 66773, 127206, 146554, 138056, 120417, 64283, 7992, 9094,
    91954, 45320, 121241, 187703, 38799, 136081, 200901, 154625, 179494, 207405, 136735, 50863,
    45630, 162341, 150556, 179875, 19926, 66420, 170750, 80019, 146534, 115680, 138424, 84901,
    9962, 47406, 102836, 102442, 100487, 118517, 115721, 113426, 121956, 24676, 41491, 136141,
    173091, 130212, 179985, 26285, 54001, 70418, 135943, 224382, 224394, 147972, 224400, 127169,
    167356, 221418, 170700, 30235, 23569, 151269, 53325, 64603, 86125, 100203, 96394, 71372,
    129806, 29795, 66833, 52564, 167972, 73582, 167989, 46816, 81820, 154695, 175612, 174697,
    77325, 224427, 92628, 140502, 157455, 224432, 65509, 106695, 183276, 33813, 96599, 151032,
    89933, 61153, 195529, 154720, 179749, 138511, 129669, 53773, 187964, 52799, 11253, 92783,
    3782, 3302, 9486, 127662, 121488, 11300, 168079, 71557, 170605, 99070, 19360, 175327, 179762,
    130069, 98221, 52312, 218651, 69330, 183352, 101846, 175706, 180013, 85090, 149457, 11541,
    11598, 109461, 87441, 60615, 53212, 34917, 170625, 18777, 24798, 107608, 182342, 114226,
    203204, 68197, 20445, 79080, 121684, 102975, 130242, 91364, 27004, 131112, 180357, 173242,
    152897, 140683, 224459, 32786, 55772, 143341, 224464, 224485, 47920, 206071, 224499, 36757,
    55864, 79305, 224523, 224533, 224558, 55939, 188606, 72000, 215835, 179571, 93751, 196004,
    194205, 48233, 21067, 207846, 93803, 175634, 101321, 186195, 56141, 158046, 72027, 197114,
    143727, 224566, 147108, 179830, 5411, 37012, 196118, 224585, 224603, 224619, 143833, 67411,
    224631, 180075, 207958, 116866, 163563, 97037, 135372, 56399, 197156, 224655, 224658, 224680,
    224703, 165920, 116938, 224717, 153331, 224724, 224737, 165953, 37290, 224760, 204798, 161330,
    14474, 224780, 224784, 191206, 224813, 224817, 94158, 196236, 224835, 224854, 99126, 194129,
    194149, 154859, 179607, 224870, 178839, 224893, 117133, 177729, 205880, 206372, 132116,
    224897, 117178, 5855, 175666, 171830, 179896, 111389, 188508, 112731, 224916, 100022, 41665,
    151448, 37485, 94541, 43175, 208186, 224934, 123694, 224953, 224965, 49137, 115086, 39517,
    118986, 57055, 37574, 173411, 163964, 123777, 94786, 219927, 205071, 181827, 123933, 224990,
    153908, 33125, 208405, 132792, 224992, 216019, 124082, 37791, 225011, 21667, 175728, 37802,
    225029, 172133, 163276, 175432, 205139, 178958, 119124]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [59102, 47, 30866, 169383, 29135, 33551, 22373, 50417, 17288, 44123, 30923, 64000, 124862,
    64016, 102093, 17100, 71019, 22665, 179945, 70600, 17315, 106531, 102197, 813, 137416, 146666,
    100759, 112835, 78681, 170127, 44423, 179093, 59872, 59337, 29580, 34537, 180168, 60139,
    118265, 59891, 79612, 38713, 40333, 95895, 70738, 45157, 61292, 91648, 179132, 170273, 2951,
    41222, 68086, 172801, 899, 164132, 60300, 66028, 120816, 127156, 101700, 140348, 119887,
    121845, 68096, 66766, 155337, 26025, 134512, 66863, 82345, 47647, 109550, 35706, 115677,
    170704, 26985, 18205, 44827, 59633, 1027, 7801, 86068, 129339, 141757, 17991, 1132, 34572,
    119683, 115176, 175276, 25911, 77124, 43618, 26447, 1617, 179473, 114460, 45368, 136619,
    60939, 42601, 206031, 150543, 140428, 175586, 168945, 168988, 176841, 87823, 74214, 179209,
    61650, 80965, 35752, 98038, 89904, 136628, 52240, 26185, 80043, 47488, 225047, 101205, 10081,
    147778, 53749, 154749, 154761, 52773, 66242, 68662, 35087, 2485, 90033, 69357, 43737, 3509,
    118343, 11752, 4051, 194275, 175362, 35727, 130149, 119947, 113522, 55751, 160279, 47950,
    160819, 204480, 205774, 175156, 225069, 225079, 204599, 173798, 165828, 101799, 48586, 206158,
    177631, 150690, 100918, 225089, 225110, 156511, 104543, 179917, 118201, 49250, 179650, 37851,
    106403]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16815, 165, 7010, 59279, 17050, 7320, 511, 6846, 129388, 25606, 169406, 33614, 167249, 170130,
    79718, 24503, 28622, 25382, 51113, 19590, 81491, 65414, 120968, 160338, 178440, 20128, 173110,
    11424, 179277, 29735, 44067, 178677, 99922, 206296, 99993, 178823]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [6849, 7010, 165, 72409, 17050, 7320, 40923, 167835, 97829, 95855, 7589, 129388, 65899, 25606,
    170130, 25165, 33614, 45262, 175056, 164191, 79718, 167249, 44988, 18920, 7206, 1288, 121183,
    175293, 134226, 146816, 25783, 160338, 179456, 136886, 69560, 163406, 179277, 169075, 86101,
    44067, 179815, 99993, 132264]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16815, 127365, 165, 7010, 129288, 59279, 184561, 97829, 511, 6846, 168364, 169406, 68134,
    33614, 31336, 44639, 79718, 24503, 167249, 28622, 25382, 51113, 127559, 146816, 120968, 25695,
    26832, 85046, 29735, 44056, 78372, 206296, 131511, 178823, 178853]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [16815, 59279, 184561, 17050, 511, 97829, 7320, 25606, 68134, 33614, 31336, 170130, 24503,
    17568, 51113, 174442, 127559, 138312, 65414, 146816, 120968, 73522, 160338, 107224, 25695,
    170728, 44067, 141290, 179815, 99922, 225131, 206296, 131511, 99993, 150672]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 33533, 30866, 169383, 22351, 33551, 22373, 17288, 63969, 30923, 64000, 64016, 72409, 59337,
    7320, 118686, 16997, 22665, 17100, 179851, 155325, 70600, 17050, 71019, 112835, 167733, 17319,
    7589, 170130, 78558, 167835, 164000, 97829, 102197, 95855, 813, 44988, 791, 170153, 34537,
    61292, 100759, 65899, 25606, 137757, 114926, 95891, 118265, 189771, 60139, 25426, 44946,
    164132, 91648, 151012, 2951, 97985, 175056, 189585, 40333, 59633, 1048, 45184, 34572, 45262,
    18920, 60300, 174442, 77124, 102358, 45678, 23026, 170273, 77067, 174001, 42601, 68096,
    134255, 150543, 155337, 125581, 168945, 45942, 170728, 61149, 154761, 82345, 35706, 26985,
    38713, 51092, 120841, 65939, 84497, 44970, 86068, 129339, 72436, 1132, 45157, 91802, 175276,
    66028, 25911, 179426, 65228, 121183, 179805, 121845, 73489, 8841, 151917, 65414, 136619,
    146816, 121257, 92026, 225136, 118325, 176828, 172908, 175586, 105896, 160338, 141400, 138175,
    179209, 117767, 114430, 136628, 80043, 47488, 225047, 71492, 86717, 101205, 147788, 154749,
    69226, 69560, 52773, 145579, 53834, 120082, 96811, 172988, 66242, 113444, 35087, 174084,
    165002, 179277, 86101, 74166, 175362, 35727, 141290, 85877, 160792, 179815, 47796, 174730,
    214292, 55751, 55817, 160279, 160819, 205774, 62611, 183391, 175156, 161018, 165828, 99993,
    128222, 206158, 216597, 177631, 179783, 5876, 132168, 156511, 132264, 171907, 6163, 37509,
    118201, 57515, 154986, 49250, 166495]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [6849, 29135, 50417, 150470, 183212, 25165, 44423, 179093, 102093, 33614, 98156, 146666, 31949,
    65024, 146806, 170127, 179862, 25194, 41145, 70738, 59891, 44067, 41230, 164191, 44827,
    167249, 172801, 141757, 899, 115176, 7206, 129362, 127156, 19054, 140348, 134226, 92230,
    25783, 60939, 80856, 206031, 26025, 66859, 78086, 61650, 89904, 136886, 53749, 92445, 44026,
    92479, 66193, 170704, 130149, 113522, 168569, 150690, 180188, 171948, 37851, 106403]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [59102, 6849, 16825, 29203, 50417, 25165, 183212, 167690, 22450, 22357, 102093, 31949, 146666,
    65024, 183029, 968, 41145, 98156, 81477, 170127, 167904, 73522, 41230, 164191, 44827, 167249,
    70738, 173997, 24330, 129362, 1946, 45306, 19054, 134226, 121207, 92230, 179862, 80856,
    172913, 26025, 175141, 78086, 61666, 147661, 10038, 136886, 52737, 92505, 10735, 44067,
    130151, 168569, 171741, 111157, 5773, 225157, 37851]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [16815, 59102, 29135, 50417, 22450, 59279, 179093, 68134, 44423, 102093, 180168, 137416, 31336,
    51113, 120816, 146666, 44827, 70738, 17991, 98156, 59832, 140348, 127557, 26447, 119887,
    45368, 206031, 73522, 26025, 107224, 175141, 47647, 44067, 115677, 170704, 130149, 113522,
    20993, 37851]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [16815, 59102, 29203, 22450, 183212, 167690, 102093, 31949, 65024, 98156, 90718, 81477, 167904,
    73522, 41230, 183029, 164191, 41147, 24330, 127557, 173014, 92232, 45360, 25783, 172915,
    34683, 107224, 129907, 175141, 78086, 101162, 92505, 10735, 44067, 130151, 141143, 43105,
    171741, 5773, 225174]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [59102, 16815, 169383, 6846, 29135, 22373, 33551, 50417, 135851, 22665, 59148, 30923, 17341,
    6988, 17198, 97829, 184561, 150461, 444, 295, 59279, 129288, 157033, 201862, 22996, 71019,
    59917, 137416, 98113, 156705, 44625, 64149, 28722, 68134, 95895, 8163, 70628, 162928, 60139,
    164000, 18205, 31336, 1220, 44916, 66028, 180168, 40333, 59633, 17991, 45157, 198287, 26452,
    2951, 206031, 185102, 24503, 1027, 1132, 112336, 91833, 115176, 90718, 81499, 179132, 26447,
    119887, 1617, 9700, 151917, 45368, 73522, 106045, 96157, 134512, 61767, 172980, 122107, 93403,
    41332, 42237, 120841, 17568, 70333, 34582, 51113, 141757, 61292, 59832, 29958, 127559, 114460,
    146816, 162944, 113614, 188329, 118325, 24384, 66766, 8895, 168988, 107224, 25695, 138175,
    68662, 35087, 69357, 61858, 26832, 90996, 165002, 43737, 121534, 52345, 155216, 157477, 64551,
    26905, 190285, 136337, 65557, 23136, 107107, 69684, 61234, 77415, 112563, 11752, 4051, 74156,
    10807, 109550, 115677, 35727, 71710, 130149, 12090, 142339, 119947, 152943, 202383, 20993,
    206582, 225069, 99922, 225131, 206296, 173798, 165824, 204661, 208030, 131588, 176045, 37245,
    21453, 178823, 177637, 48747, 94275, 178853, 206663, 206676, 163263, 168652, 23803, 206724,
    206736, 161698, 153978, 49250, 179650, 197281, 37851]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [30866, 22312, 68782, 17288, 188253, 44123, 124862, 63969, 22695, 7864, 174253, 813, 165,
    168364, 64000, 33614, 51022, 169406, 106531, 170127, 78199, 70738, 102197, 59872, 59337,
    118265, 44827, 179093, 184439, 164115, 38713, 79718, 68431, 172801, 28622, 86068, 164132,
    60300, 150543, 106667, 30216, 35162, 60629, 32694, 78372, 194275, 35741, 204599, 196132,
    30429, 169812, 225197, 206158, 180183, 29095]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47, 64000, 63969, 17288, 17315, 179945, 813, 72409, 44123, 167297, 170127, 118265, 179093,
    102197, 59872, 59337, 17100, 108812, 60300, 170130, 150543, 51092, 68086, 44827, 28622, 70738,
    86068, 164132, 91648, 174442, 179473, 225209, 8841, 65414, 105896, 61022, 146678, 10341,
    74166, 194275, 175362, 141290, 204599, 206158, 57151]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [68782, 22312, 188253, 124862, 225220, 44123, 70579, 63969, 22695, 7024, 174253, 168364, 42010,
    72409, 59872, 70738, 194727, 170127, 46598, 78199, 44827, 46393, 28622, 7290, 30216, 108812,
    68431, 141205, 179093, 206446, 2194, 42601, 92076, 106667, 45920, 118470, 93175, 20090, 80952,
    99655, 61947, 53099, 82420, 54155, 52360, 115786, 73444, 78372, 41606, 18834, 74174, 35741,
    197142, 204599, 196132, 144057, 169812, 206998, 225243]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [68782, 22312, 225220, 70579, 22450, 179945, 63969, 64000, 168364, 72409, 51092, 167297, 78199,
    59162, 184439, 28904, 107668, 46393, 25898, 24333, 194727, 197533, 8787, 194504, 46598, 53099,
    43431, 18349, 60287, 60006, 60300, 2194, 42601, 2255, 106667, 61022, 93175, 146678, 10341,
    82420, 24740, 60629, 115786, 73444, 108146, 88228, 82517, 78372, 41606, 18834, 74174, 35741,
    225255, 197142, 196132, 144057, 171758, 225243]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [59102, 16815, 22373, 22351, 22665, 59148, 63969, 30923, 22580, 17198, 22450, 97829, 68376,
    201862, 72409, 59279, 150461, 444, 102093, 225278, 156705, 295, 129288, 157033, 7724, 78655,
    59468, 173966, 7356, 112835, 102197, 162928, 68134, 180168, 137761, 167297, 60139, 31336,
    91648, 25426, 41332, 51092, 7957, 95891, 65855, 59633, 51113, 90718, 60300, 81491, 198287,
    26454, 170273, 8787, 192355, 34121, 107668, 24503, 1027, 1132, 91802, 115176, 25448, 174442,
    77124, 41348, 73178, 9700, 172882, 73503, 151917, 118325, 68096, 73522, 164575, 51794, 9226,
    96507, 175141, 225283, 53099, 107359, 107369, 180842, 88228, 82517, 74186, 85877, 142079,
    120841, 65939, 72760, 84497, 17568, 44946, 17586, 61292, 18920, 175276, 22854, 101700, 127557,
    65228, 121183, 45360, 136619, 146816, 24384, 138046, 66796, 175586, 138075, 195501, 107224,
    92383, 25695, 178447, 225309, 30995, 80950, 149418, 179209, 115427, 34876, 114590, 10341,
    61862, 26832, 197592, 145615, 100309, 190285, 173202, 60629, 203733, 23136, 11752, 4051,
    74166, 115677, 35719, 130151, 141290, 67117, 160792, 207782, 165653, 20993, 225312, 188413,
    225340, 135355, 204661, 223046, 135384, 225347, 176045, 181635, 37245, 161195, 191236, 62913,
    94275, 146090, 182726, 209800, 57151, 206663, 182767, 163263, 168652, 215417, 225375, 225378,
    166436, 75964, 225394, 225411, 195036, 153978, 154986, 191679, 193194, 27671, 225436]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47, 33551, 29135, 50417, 135851, 169383, 6988, 17288, 17315, 59337, 70628, 64000, 137416,
    71019, 17100, 118265, 1220, 25606, 64315, 170130, 43431, 34537, 2951, 105896, 86101, 164000,
    141757, 72436, 17991, 34572, 164132, 66028, 120816, 26447, 119887, 225209, 8841, 114460, 2172,
    65414, 77067, 176828, 195389, 66766, 141400, 74214, 20115, 61767, 172988, 174084, 69357,
    125770, 52345, 109550, 170704, 55751, 206296, 165828, 99993, 162584, 206158, 177631, 48739,
    209865, 179783, 49250]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 30866, 135851, 79688, 59337, 169383, 17288, 64000, 71019, 183212, 193449, 167733, 78558,
    100759, 17319, 17100, 170130, 1066, 98156, 65899, 25606, 2951, 86101, 35706, 164000, 34537,
    72436, 18345, 45184, 34572, 119683, 113169, 44988, 81477, 96213, 25703, 45678, 2172, 65414,
    77067, 121257, 92026, 92076, 176828, 147886, 105896, 129907, 141400, 170728, 172939, 101162,
    225452, 174084, 69357, 179277, 211311, 118366, 165828, 99993, 98060, 162584, 206158, 225468,
    177631, 179910, 49250]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33551, 29135, 135851, 225220, 6988, 43431, 184439, 64149, 22996, 22312, 70628, 17341, 71019,
    193449, 28904, 98113, 137416, 184561, 44625, 828, 70579, 1220, 44916, 120816, 2951, 71445,
    18900, 46393, 22953, 18349, 24333, 112336, 121199, 106667, 197792, 96157, 157477, 115786,
    122107, 93403, 112563, 164000, 34537, 141757, 45157, 60287, 59801, 26447, 119887, 114460,
    204012, 2194, 2255, 92076, 66766, 185102, 23372, 129907, 93175, 84917, 61767, 172980, 190319,
    69357, 193720, 82420, 52345, 155216, 136359, 102932, 65557, 159156, 190208, 61234, 109550,
    119947, 96949, 206296, 165824, 208030, 144057, 48739, 225480, 209865, 178853, 225489, 225517,
    225243, 225530, 225545, 173425, 161698, 49250]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [79440, 30866, 135851, 28506, 225220, 180718, 59162, 31468, 71019, 28904, 98113, 137416, 28051,
    17341, 193449, 6988, 43431, 17100, 44625, 64315, 828, 45069, 8319, 98182, 105896, 197792,
    119941, 22822, 183029, 41127, 66002, 72436, 22953, 18349, 45262, 113169, 60287, 45270, 59801,
    23210, 108852, 107207, 204012, 2194, 2255, 3011, 71445, 23372, 141400, 84712, 194603, 61767,
    190319, 225452, 196990, 193720, 18704, 23135, 136359, 35632, 190208, 61234, 118366, 109550,
    173799, 225560, 162584, 100229, 177631, 225480, 209865, 204903, 225517, 225243, 225530,
    225545, 161698, 94939, 225580]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [59102, 47, 179081, 30866, 22351, 28891, 50381, 30923, 22580, 70600, 434, 167690, 16905, 64060,
    44415, 63969, 68329, 31275, 22450, 108754, 31202, 68818, 29203, 225589, 86002, 50833, 42186,
    225605, 112325, 44623, 179137, 141239, 184598, 134094, 79703, 17481, 100759, 7356, 179108,
    164097, 42017, 29417, 158486, 50789, 112835, 118698, 25946, 194040, 170098, 183212, 174425,
    154619, 81154, 128607, 100406, 193436, 174409, 175017, 30940, 38636, 134165, 51243, 30945,
    34458, 18023, 174493, 136266, 17586, 119683, 23194, 125167, 174442, 207236, 25426, 34121,
    70333, 120841, 170074, 24535, 96213, 60296, 33767, 95981, 66134, 17783, 173997, 45262, 91802,
    175276, 183029, 18920, 59830, 25909, 136735, 125118, 25523, 78742, 66260, 72436, 41348, 78885,
    180764, 44946, 59633, 17752, 59801, 158532, 121243, 141859, 170319, 162948, 46450, 32404,
    170347, 146693, 61512, 101071, 39026, 138121, 147597, 172842, 225616, 167991, 73408, 9962,
    154695, 174689, 129983, 80950, 78086, 20128, 175120, 35332, 212489, 114430, 46894, 120023,
    211274, 46931, 82334, 95883, 51911, 135978, 157228, 179980, 164350, 43618, 45635, 206429,
    195210, 66088, 107207, 179805, 24596, 176791, 2172, 176712, 68096, 174626, 42475, 115252,
    73522, 127828, 8578, 138056, 65233, 34683, 175765, 137887, 77096, 174465, 149859, 23430,
    173046, 174684, 223590, 89776, 101017, 225643, 156620, 136755, 225656, 60558, 198225, 175141,
    20078, 47378, 10991, 61666, 10081, 92699, 2374, 154749, 136655, 138209, 107817, 121518,
    167397, 85035, 174084, 101846, 35872, 211311, 73723, 121684, 118366, 175349, 141290, 24824,
    102997, 142343, 96388, 32397, 26994, 67107, 142079, 31596, 19611, 126908, 197560, 225666,
    183764, 206491, 31550, 18968, 170271, 86319, 78357, 77155, 180558, 2789, 73764, 26427, 65228,
    121226, 125472, 2891, 146816, 28137, 38954, 41259, 174608, 155814, 1737, 105896, 51794, 99367,
    149349, 170458, 160376, 129614, 38841, 34807, 203448, 19249, 183233, 26048, 53583, 118471,
    96480, 141400, 174505, 66833, 86547, 31319, 10038, 61153, 179259, 102842, 35474, 163397,
    26200, 115427, 98810, 113444, 225452, 26853, 121530, 194774, 197592, 179277, 129758, 41593,
    92505, 173231, 73739, 108193, 38745, 176641, 19638, 170245, 79576, 147451, 198351, 164364,
    146837, 121183, 174597, 52470, 213225, 180874, 180882, 214394, 80846, 66775, 134261, 127204,
    155396, 225680, 45832, 214377, 147732, 9783, 136877, 92927, 3909, 41524, 47191, 102006, 88043,
    103130, 115880, 225699, 91378, 225714, 134952, 225742, 82728, 170883, 225757, 152237, 116010,
    214859, 225768, 4236, 4297, 67150, 138773, 106853, 106874, 192765, 225781, 152465, 91089,
    225800, 188067, 177205, 168113, 225812, 209943, 90342, 36287, 12882, 36293, 223676, 225839,
    215068, 225847, 12898, 225860, 142817, 142870, 103581, 152842, 171347, 141516, 110481, 171405,
    225884, 174752, 75084, 178710, 188403, 98427, 225889, 55817, 224499, 193171, 131264, 5207,
    204491, 193369, 225908, 183391, 225920, 119270, 145998, 175156, 14073, 168876, 93887, 224603,
    116790, 67421, 206096, 175195, 215321, 163563, 97037, 159040, 126221, 157166, 177521, 99993,
    171665, 162584, 197926, 173326, 219742, 153396, 204857, 225941, 112910, 27475, 225955, 225978,
    117133, 154890, 104382, 135464, 56775, 151657, 112662, 225990, 41638, 132168, 226010, 226024,
    166154, 117209, 148623, 211756, 226043, 98507, 106982, 226054, 21667, 49194, 57515, 191643,
    175759, 226079, 154986, 27671, 27701, 178958, 15597, 119124, 226086, 98689]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [175465, 85947, 133079, 30675, 49506, 135619, 226102, 220573, 154332, 148858, 161800, 162641,
    203325, 226114, 226143, 215547, 226151, 226160, 226187, 174906, 58021, 159709, 105346, 145096,
    21846, 209268, 199962, 146329, 226205, 226211, 226225, 205381, 201516, 226246, 226269, 168712,
    159477, 126716, 149169, 167071, 133996, 39741, 226286, 178257, 206256, 226295, 226306, 87333,
    226324, 196836, 151505]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [14, 31759, 6849, 16867, 63830, 22373, 169383, 126884, 22228, 22298, 79688, 17288, 17050, 25165,
    17100, 44262, 7320, 25606, 44508, 137402, 16971, 91518, 17382, 91584, 40761, 417, 688, 72409,
    63859, 78558, 80702, 31949, 95855, 170130, 173951, 65899, 137757, 18138, 44711, 22665, 28183,
    173681, 17319, 25929, 102197, 64978, 50954, 98156, 170127, 16892, 34572, 44988, 91648, 81477,
    81491, 107940, 97985, 40333, 968, 45054, 45192, 1137, 84474, 10882, 128838, 19054, 170273,
    73178, 73489, 25783, 113600, 174001, 35706, 41230, 79613, 40543, 95891, 50963, 66281, 41147,
    18245, 44970, 129339, 60257, 29524, 24330, 102187, 84615, 45157, 1288, 7996, 45678, 113374,
    172859, 173014, 121207, 175577, 113849, 102368, 122265, 19092, 179862, 52051, 147886, 134255,
    120999, 155337, 73811, 193691, 120417, 160338, 113643, 102519, 170728, 172939, 9907, 140482,
    175612, 117767, 157455, 89915, 136628, 147661, 106695, 147788, 170514, 141338, 69227, 52753,
    52773, 102442, 82345, 52995, 160476, 53983, 61862, 130235, 209594, 165048, 10735, 82588,
    11772, 170657, 145524, 35242, 35719, 130151, 85877, 131112, 174730, 224459, 113996, 226345,
    202397, 181416, 67394, 175172, 93929, 43105, 165828, 122980, 116866, 153217, 211535, 111157,
    117064, 224897, 153529, 117178, 161461, 5855, 175666, 225157, 111389, 132250, 6009, 175409,
    37791, 175723, 124108, 179910, 118201, 175728, 49250, 175432, 166495]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16825, 141093, 135881, 95940, 22357, 44219, 22640, 64000, 64016, 33640, 164000, 100399, 813,
    59337, 167835, 61292, 44726, 167733, 70628, 34537, 164132, 59682, 146666, 77067, 38713, 1165,
    84596, 65854, 141750, 137686, 7339, 99005, 791, 1946, 42601, 145547, 175056, 167924, 115680,
    30062, 172980, 66242, 165002, 175710, 170560, 42050, 100203, 179815, 168569, 156954, 171830,
    37434, 225011]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [167713, 72364, 16825, 95940, 129288, 22365, 64000, 72776, 23204, 167733, 70628, 137761, 213276,
    100161, 8445, 61292, 90718, 98173, 59651, 59682, 1946, 77067, 138171, 171333, 137133, 168569]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [167713, 72364, 141093, 42010, 129288, 95940, 71019, 64000, 167733, 164000, 33640, 34537, 7339,
    137761, 167230, 99005, 97829, 41127, 84596, 61292, 90718, 23310, 77067, 2951, 165002, 175710,
    165791, 197156]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [167713, 72364, 16825, 42010, 129288, 22365, 72776, 137686, 137761, 140329, 99005, 213276,
    97829, 41127, 8445, 84592, 113169, 98235, 138171, 142177, 171333]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [14, 31757, 167713, 6849, 16867, 16825, 24013, 129288, 79688, 25165, 44262, 137686, 31817,
    168890, 169383, 59231, 25606, 23204, 40761, 22365, 70634, 72776, 16971, 17288, 65899, 95855,
    43920, 80702, 41113, 167842, 137761, 44711, 72409, 173951, 173681, 64978, 44219, 34572,
    170063, 1787, 8445, 45192, 112381, 45157, 44988, 81477, 66030, 31887, 213276, 8805, 45084,
    29179, 95952, 183231, 79613, 100161, 40333, 79718, 968, 41145, 44970, 129339, 34582, 65854,
    60257, 25566, 1132, 24330, 43492, 113169, 38725, 98173, 1251, 125063, 9080, 175042, 170220,
    172859, 170281, 121207, 113849, 98235, 102368, 19092, 69449, 174001, 121297, 193691, 113643,
    155344, 26122, 86658, 172939, 9907, 138171, 174531, 147661, 129685, 154761, 64498, 52753,
    160476, 53983, 96868, 183580, 135927, 61862, 209594, 173182, 164838, 121543, 171333, 174730,
    113996, 32786, 139126, 143290, 67394, 175172, 14119, 137133, 168569, 43105, 122980, 116866,
    159312, 224897, 161461, 174824, 174840, 214420]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22228, 22373, 72364, 22298, 64955, 91518, 170023, 50435, 95940, 50954, 45054, 59682, 7996,
    1168, 1137, 9699, 52995, 165048]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [44108, 22228, 63766, 50445, 34011, 118420, 1168, 140329, 168402, 92005, 32499, 213601]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22228, 22373, 63830, 72364, 28904, 91518, 50445, 97829, 41127, 50954, 84497, 45054, 168829,
    7992, 1137, 688, 140329, 190059, 53099, 159688]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [44108, 72364, 28904, 50445, 168829, 1168, 140329, 198795, 77056, 140362, 32499, 213601]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [14, 31759, 16815, 22373, 63830, 126884, 28904, 22298, 22640, 17100, 129288, 7320, 44262, 42010,
    72409, 80702, 91584, 688, 33640, 17522, 7714, 22665, 63859, 137761, 108852, 828, 99001, 28183,
    180206, 102197, 97829, 113169, 98978, 173966, 41127, 44988, 1151, 45084, 66002, 107668, 45054,
    91648, 81491, 84474, 190059, 170273, 172886, 73503, 90718, 7992, 113374, 10882, 175577, 23302,
    113600, 98249, 146554, 172915, 152141, 107224, 197602, 170657, 38873, 74186, 109551, 35706,
    85877, 129806, 113621, 65947, 108812, 95891, 200878, 65926, 84592, 129339, 34582, 60257,
    22953, 18345, 81477, 25448, 25703, 25719, 108031, 26454, 28113, 73178, 34963, 102368, 45360,
    174001, 212304, 138030, 24384, 98182, 138046, 183679, 194504, 23349, 71445, 120417, 93162,
    178447, 170750, 225309, 11017, 179209, 113406, 101162, 127913, 99654, 160476, 168730, 218651,
    106091, 61862, 196990, 26832, 61889, 53099, 107359, 44051, 82588, 74166, 194276, 102974,
    35719, 82613, 130151, 134856, 79847, 39320, 130246, 226362, 131112, 224459, 181416, 114751,
    226382, 175172, 224585, 168180, 30393, 116866, 98060, 224813, 191236, 117064, 226394, 191265,
    194149, 177631, 62913, 205880, 27516, 206372, 179910, 175728, 226410]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [16867, 70291, 169383, 59279, 79688, 22228, 63787, 29444, 137402, 91518, 7339, 17382, 137757,
    170130, 25929, 25606, 60139, 17319, 65899, 18138, 107940, 2951, 62093, 42043, 72760, 50954,
    66281, 51113, 45192, 29524, 34572, 98156, 101700, 45678, 91954, 122265, 176828, 120999,
    165002, 175710, 118844, 91364, 165824, 222230, 225174, 124108, 117459, 49250, 166495]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [167713, 16867, 22228, 70634, 79688, 16971, 137686, 91518, 72778, 25606, 17319, 23204, 65899,
    50954, 25877, 44970, 45192, 25929, 180168, 45678, 162310, 113849, 25783, 81831, 53983, 226422,
    174730, 113996, 226439, 159688]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [70291, 63806, 135851, 22228, 137402, 225220, 63787, 79688, 44625, 91518, 95940, 43439, 68134,
    59160, 38902, 137757, 64309, 60139, 29524, 107940, 192355, 7957, 72760, 50954, 1165, 25877,
    17568, 50723, 189739, 22854, 179424, 101700, 198771, 9700, 193476, 154629, 26030, 3011,
    207405, 19926, 19943, 84712, 66868, 53983, 11358, 4049, 119941, 91364, 207958, 216479, 100229,
    99126, 178822, 225480, 94275, 172133]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [70291, 63806, 17050, 70634, 79688, 78558, 43439, 225220, 95940, 29444, 17382, 68134, 38902,
    23204, 64309, 59160, 59479, 65899, 41222, 193595, 141750, 43492, 44927, 38725, 129255, 25929,
    42043, 40535, 60038, 72760, 25877, 51113, 40308, 189739, 1251, 10869, 198771, 174586, 194067,
    189950, 125552, 26030, 193691, 188571, 174517, 84714, 53983, 85042, 226422, 86786, 226448,
    4049, 165093, 84769, 119941, 91364, 159688, 144137, 100229, 225480, 131906, 56798, 172133]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16815, 59109, 197480, 16867, 16836, 63830, 44262, 28904, 225220, 16971, 79688, 70634, 17050,
    44461, 42043, 7407, 129288, 59160, 137686, 17512, 40488, 59625, 168890, 17203, 80702, 59479,
    23204, 24129, 6941, 7520, 72778, 137757, 17382, 40510, 137761, 102197, 108852, 89714, 22665,
    28051, 34582, 96057, 180168, 44785, 41127, 1787, 189739, 42236, 65947, 60038, 107668, 31334,
    65926, 45054, 84623, 990, 43492, 44988, 44927, 98173, 120811, 25929, 140329, 140362, 122280,
    41230, 79613, 40333, 118265, 141750, 113169, 90718, 38725, 25703, 18392, 198795, 213208, 8805,
    2121, 121249, 113600, 197602, 99654, 52304, 26832, 61889, 107359, 226422, 86786, 82122,
    170657, 38873, 74186, 109551, 35706, 119941, 45610, 183231, 51092, 40543, 50963, 18245, 25399,
    22953, 18345, 45192, 920, 118420, 102179, 91648, 81477, 168829, 120865, 34335, 109049, 89755,
    194660, 38761, 52413, 200880, 220855, 51495, 60816, 38668, 2778, 9688, 119857, 213276, 113374,
    99348, 226465, 71432, 121207, 121845, 113849, 34963, 102368, 108885, 101996, 52051, 134255,
    25657, 120999, 189950, 216889, 77080, 121351, 217322, 9254, 32212, 19833, 146715, 51575,
    52521, 96176, 138143, 107224, 155344, 174517, 93162, 178447, 174019, 140482, 138171, 32499,
    179201, 101162, 225281, 53983, 145689, 183580, 26285, 142177, 142206, 53099, 88166, 145615,
    226481, 54269, 4049, 85764, 11772, 67096, 109535, 86804, 92524, 77476, 39320, 130246, 99086,
    10829, 226500, 170818, 103259, 207476, 134973, 171339, 226527, 113996, 143290, 181416, 67394,
    226540, 14119, 56296, 159688, 101807, 100229, 124108, 154067, 21688, 124159, 144768, 191979,
    146348]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [167713, 14, 31757, 22375, 42010, 91524, 25606, 65899, 78558, 17319, 97829, 43920, 34572, 7992,
    29179, 129339, 81491, 84466, 190059, 98235, 25783, 164740, 81831, 160476, 61862, 173182,
    121543, 174730, 224459, 175172, 116866, 155548]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [31757, 44108, 167713, 24013, 43920, 63859, 34572, 81491, 187360, 198771, 77056, 25783, 164740,
    226559, 174730, 224459, 226560, 213601, 190926]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [14, 70291, 22375, 63806, 42010, 91586, 91524, 22640, 72409, 33640, 63859, 7320, 73019, 120684,
    43439, 7992, 129339, 81491, 84466, 170273, 93101, 85877, 134424, 66002, 95891, 25877, 968,
    193595, 40308, 120752, 25566, 114284, 38902, 98978, 44857, 1151, 96232, 192283, 60806, 35301,
    209324, 140457, 130000, 160476, 106091, 61862, 90163, 74166, 175172, 144137, 226394, 226587]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [167713, 70291, 43439, 22375, 22688, 42010, 25151, 91524, 17375, 188731, 22433, 77949, 50445,
    63859, 19576, 112381, 96232, 125736, 134424, 61273, 60212, 193595, 40308, 98156, 98978,
    129255, 1151, 120816, 17647, 192283, 98235, 175923, 86266, 46059, 140457, 130000, 66565,
    96868, 213328, 152257, 162828]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [31759, 14, 63733, 22373, 22298, 135851, 141093, 22312, 63787, 126884, 28504, 63969, 70579,
    98113, 44432, 6988, 59148, 137416, 64060, 17198, 72409, 193214, 382, 24067, 70634, 22450,
    97829, 43431, 59279, 29203, 50650, 44625, 100730, 59162, 129288, 44531, 156705, 113739, 7588,
    192211, 112833, 72830, 150471, 141773, 295, 444, 119830, 681, 173681, 192236, 107594, 120816,
    187359, 100972, 198287, 45084, 7739, 180168, 758, 78655, 68134, 60139, 68376, 943, 18291,
    64283, 120811, 81499, 46393, 90718, 41350, 108812, 25898, 44916, 18393, 41332, 134458, 198878,
    92181, 179494, 71445, 24503, 84501, 136735, 60257, 50723, 29524, 24333, 60287, 77190, 128838,
    121199, 9700, 108550, 107279, 188329, 194504, 8895, 23372, 120841, 34582, 45040, 69061, 18368,
    59830, 22854, 96242, 9090, 127559, 162341, 26452, 179797, 121241, 136619, 97984, 53491, 2194,
    60939, 100835, 134261, 73522, 65429, 106667, 121281, 51113, 23194, 179735, 77054, 146816,
    162944, 183252, 204012, 115219, 52055, 167766, 138056, 1769, 7662, 129326, 151917, 2255,
    155812, 179360, 26140, 30995, 11024, 146678, 226607, 224427, 65509, 106691, 138485, 192594,
    79010, 136908, 134773, 109365, 92486, 109019, 96836, 93288, 26245, 179762, 61767, 135927,
    190319, 42738, 3983, 122025, 53099, 82420, 93313, 187405, 226609, 128992, 157477, 217467,
    190285, 159156, 23136, 69690, 10636, 23610, 82588, 96922, 119947, 32397, 142079, 142148,
    119228, 179875, 174505, 29795, 93175, 222170, 9417, 82163, 175612, 194603, 114430, 52239,
    31319, 47479, 174574, 98335, 190204, 61153, 32548, 53749, 187966, 136641, 141359, 226625,
    125687, 147950, 72516, 120086, 113430, 200925, 24676, 141940, 11324, 168077, 121998, 176888,
    163409, 197988, 19360, 158937, 86588, 10270, 53956, 10341, 69330, 26832, 39116, 193720,
    180013, 85741, 163382, 187876, 3521, 187893, 35135, 224394, 100309, 54127, 155216, 54132,
    18694, 10461, 90768, 102932, 203733, 107107, 113673, 176487, 65583, 73444, 190208, 11624,
    28260, 41593, 62044, 109550, 130149, 142339, 85877, 67117, 99787, 13662, 155741, 139088,
    75015, 192834, 116563, 116636, 75116, 79264, 159257, 224485, 108330, 118919, 135247, 226647,
    80182, 204475, 225908, 226664, 5248, 77724, 98463, 143509, 226672, 48158, 194531, 93803,
    103916, 198089, 191063, 168541, 163546, 175152, 175172, 225255, 197142, 225340, 197878,
    209241, 93948, 196144, 204661, 199378, 139276, 223046, 208030, 224703, 72052, 161125, 144057,
    226689, 203428, 214546, 226706, 62722, 139379, 75358, 75403, 226724, 194641, 208082, 194425,
    156925, 191236, 197183, 100229, 198023, 48690, 137173, 225480, 225978, 75461, 177655, 146077,
    94275, 119644, 154890, 198154, 204903, 226746, 27506, 132072, 226758, 14830, 178853, 226771,
    226798, 177765, 100918, 197954, 117178, 194547, 5816, 63034, 204935, 175228, 132190, 33050,
    178875, 14940, 148623, 166178, 98072, 226807, 209750, 226818, 6097, 224916, 15097, 75684,
    226847, 15154, 226852, 226874, 41720, 168799, 33073, 214714, 144457, 198452, 192955, 15309,
    72211, 126378, 161632, 226890, 225489, 132668, 186609, 225545, 224990, 186640, 75899, 226896,
    226917, 161698, 226940, 94939, 206399, 226953, 226961, 57515, 154067, 226989, 226994, 226071,
    177917, 227008, 117503, 225436, 172183, 95063]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [16815, 59102, 169382, 33551, 68782, 63828, 6846, 7024, 137402, 28904, 16893, 42010, 59468,
    50381, 40991, 95940, 164000, 158460, 44461, 44262, 17086, 184439, 163288, 125049, 64149,
    31930, 17916, 135881, 91504, 688, 151792, 22996, 8163, 28183, 118294, 28722, 31269, 18138,
    156433, 184561, 28569, 60204, 25549, 981, 45157, 198265, 78220, 17568, 1220, 60006, 180206,
    206446, 164703, 66773, 46598, 44946, 65318, 84623, 91833, 115176, 45069, 98129, 84474, 197533,
    98204, 114460, 34963, 24384, 66766, 96270, 1737, 150556, 23349, 19926, 192389, 134785, 115786,
    122122, 79612, 134424, 38597, 30940, 59633, 17785, 19597, 33767, 7992, 129260, 101700, 168456,
    26447, 1617, 188813, 23310, 69447, 127206, 136081, 154625, 106045, 107759, 29820, 66833,
    19939, 28967, 73566, 138175, 80952, 84917, 185307, 9448, 107817, 66126, 121534, 147972,
    149457, 24740, 130096, 23542, 30216, 170700, 39222, 19491, 30229, 114226, 23569, 108146,
    54281, 18834, 54571, 74174, 121684, 32751, 102975, 93068, 53462, 35741, 130242, 96394, 209413,
    156830, 206582, 188413, 173798, 196132, 5434, 116866, 197156, 206613, 64778, 208977, 153331,
    161195, 178784, 75434, 197891, 5747, 227036, 227050, 111219, 178823, 209865, 186433, 206372,
    63200, 206663, 153774, 208302, 144549, 205071, 63356, 75964, 195036]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [29135, 40761, 127135, 168364, 225589, 58, 31202, 22640, 22438, 50417, 193436, 188253, 30923,
    33640, 17889, 31491, 175830, 189790, 2951, 40278, 68431, 2680, 890, 50587, 26905, 95981,
    28622, 127156, 197492, 112477, 79912, 45635, 2049, 113338, 206031, 118470, 20090, 84901, 9962,
    99655, 101846, 43737, 61947, 11530, 9561, 34917, 93403, 2583, 4051, 40597, 74156, 35727,
    204599, 227066, 177637, 178839, 206998, 189413, 132792]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [29135, 40761, 225589, 31202, 63859, 172760, 22640, 22705, 188253, 33640, 7957, 187360, 40278,
    16907, 201862, 22665, 113621, 66283, 2680, 65180, 179132, 175830, 175577, 2951, 51794, 9962,
    80694, 17991, 18334, 18349, 60300, 79912, 45630, 45635, 19087, 113338, 52564, 84901, 101846,
    135943, 18708, 65557, 34917, 93403, 112563, 88228, 82517, 2583, 4051, 40597, 74156, 35727,
    227066, 177637, 224870, 178839, 132792, 191679]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [70291, 40761, 29135, 22409, 168364, 58, 127135, 22640, 22438, 51017, 44684, 193436, 188253,
    44196, 22705, 40239, 7871, 189151, 107170, 189790, 40278, 31491, 17889, 108852, 17144, 95960,
    890, 197492, 201862, 184626, 77000, 86053, 68431, 28622, 192256, 42375, 18349, 184645, 156750,
    113338, 73643, 18708, 26905, 71655, 40597, 74156, 175346, 165878, 68742, 177637, 206998,
    189413, 70124, 227084, 205167]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [46, 22705, 22409, 22640, 59442, 172760, 44684, 33640, 58, 187360, 189790, 95960, 197492, 17889,
    108852, 17144, 59293, 95981, 18349, 189795, 156750, 28071, 7957, 86053, 68431, 31491, 890,
    193595, 113169, 184645, 113849, 19087, 24631, 51784, 197792, 227096, 52564, 135943, 127467,
    194259, 175346, 35719, 13742, 206998, 205167]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [16815, 59102, 63828, 63806, 28904, 16893, 22640, 42010, 25173, 40991, 63859, 95940, 28553,
    184439, 33640, 17086, 158460, 44461, 105820, 151792, 227119, 44262, 163288, 125049, 50925,
    41038, 17341, 50669, 193231, 91586, 108852, 28183, 156433, 187360, 18138, 198265, 120688,
    28569, 113169, 118290, 51092, 65939, 38597, 7957, 25214, 17568, 18349, 84623, 7992, 84466,
    180206, 172882, 66775, 51794, 189952, 113621, 72760, 44946, 65318, 193595, 38885, 22953,
    102187, 91833, 45069, 78885, 101700, 28113, 8787, 184958, 34963, 52027, 150556, 192355, 34990,
    34683, 23349, 225618, 9962, 113406, 96858, 179556, 198763, 113480, 88228, 82517, 35707, 91364,
    129806, 25426, 134424, 34121, 59633, 1027, 84592, 173997, 60761, 19597, 59651, 25719, 121183,
    1617, 121226, 194483, 26477, 176812, 118325, 138046, 127204, 24413, 146554, 136081, 1729,
    92383, 73405, 92386, 66833, 19943, 52564, 179209, 134542, 92628, 114590, 107817, 66126,
    225452, 196990, 159147, 43735, 70418, 197592, 18708, 192627, 170700, 23569, 203204, 54281,
    18834, 127467, 74166, 121686, 93068, 35719, 27004, 206057, 178647, 13742, 156830, 206582,
    173294, 188413, 213624, 116866, 135355, 21328, 227134, 225347, 176045, 227139, 227154, 37245,
    186277, 161195, 30534, 224813, 173819, 162603, 171758, 224893, 146090, 206372, 153721, 205015,
    63200, 186564, 227169, 168652, 219927, 225378, 128361, 199698, 75964, 195036, 153978, 172133]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [6846, 68782, 137402, 225589, 50381, 80694, 201862, 22996, 64149, 40761, 31269, 59468, 31930,
    174280, 91504, 22665, 135881, 164000, 688, 44669, 31202, 981, 45157, 120865, 32404, 46598,
    60741, 2680, 98129, 65180, 60300, 25448, 98204, 179473, 113338, 138030, 147972, 115786, 93403,
    122122, 108146, 184561, 18334, 1220, 73112, 129260, 17752, 112477, 45630, 45635, 26447,
    164703, 64413, 66766, 96270, 106045, 207405, 19926, 192389, 29820, 170750, 84901, 174697,
    9448, 128978, 101846, 90996, 149457, 109461, 24740, 127702, 170625, 19491, 151269, 102975,
    96394, 93140, 224464, 224585, 206296, 5426, 197156, 227066, 227196, 224680, 227211, 153331,
    192928, 5747, 209865, 186433, 205071, 132792]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [41969, 70291, 137402, 68331, 225589, 180719, 16907, 70717, 31930, 91504, 22665, 135881, 29458,
    59468, 174280, 50381, 80694, 59293, 688, 23210, 44669, 1132, 51390, 107207, 179473, 113849,
    96388, 25523, 78742, 64071, 200692, 18334, 1343, 91648, 33685, 60300, 25448, 1383, 17752,
    102197, 64315, 45630, 45635, 46450, 32404, 64413, 98182, 207405, 19926, 178447, 170750,
    225309, 174697, 127913, 85033, 175706, 12014, 127702, 60625, 170625, 19491, 74065, 102975,
    101871, 196078, 224585, 206296, 207958, 227066, 227196, 224680, 227211, 116938, 153331,
    227229, 178822, 227241, 155001, 119124]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [46, 6846, 68782, 7024, 137402, 169382, 50381, 22409, 59442, 17144, 31269, 22705, 135881, 31930,
    59293, 95960, 45157, 23210, 189795, 66071, 80694, 73112, 113849, 46598, 85764, 184561, 25549,
    73149, 184645, 33685, 60006, 129260, 120865, 195469, 176700, 26447, 66766, 96270, 38826,
    45853, 24631, 106045, 51784, 227096, 19926, 192397, 174517, 29820, 140475, 9448, 127913,
    61922, 35879, 102975, 176897, 196078, 206296, 5426, 198006, 5747, 209865, 186437, 15318,
    113784, 155001, 205167]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46, 70291, 137402, 42329, 17144, 169382, 22409, 22705, 31930, 174280, 200861, 176244, 40879,
    119014, 59446, 59293, 189795, 112381, 44987, 25338, 66071, 46598, 85764, 74187, 184561, 66134,
    86468, 118420, 1069, 73149, 91648, 98978, 33685, 60296, 1265, 73112, 195469, 112477, 157423,
    113849, 2239, 38826, 125560, 115243, 45853, 24631, 174517, 29820, 225309, 197612, 128978,
    127913, 190329, 192458, 92987, 216334, 101871, 196078, 227261, 198103, 5747, 186437, 111613,
    113784, 155001, 205167]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16815, 46, 70291, 169382, 68782, 6846, 63828, 7024, 22409, 58, 42010, 22705, 127135, 22721,
    105820, 59293, 31930, 28904, 172760, 31225, 59442, 107170, 108852, 44684, 135881, 119014,
    135915, 91586, 189790, 41064, 406, 197492, 17889, 25197, 17144, 73112, 18138, 198265, 95960,
    17874, 78220, 118294, 77000, 42237, 31491, 19597, 113169, 1220, 197533, 189952, 46598, 28071,
    40535, 192256, 18349, 25549, 184645, 44834, 120865, 141205, 26447, 28113, 66328, 156792,
    118325, 96270, 125277, 138356, 88120, 134785, 26878, 4046, 29032, 102975, 176897, 93068,
    74187, 60204, 50968, 86053, 17568, 44946, 890, 40310, 38885, 173997, 91833, 73149, 98978,
    45069, 60006, 120714, 129260, 19002, 79912, 125469, 206446, 156750, 188784, 188813, 194483,
    80851, 24384, 66766, 146554, 1737, 106045, 197792, 86608, 46116, 29820, 28967, 73566, 25843,
    46836, 80952, 120439, 74265, 43668, 20227, 9457, 66488, 42682, 127621, 86561, 10196, 11300,
    162988, 162360, 52864, 157331, 92836, 227270, 3873, 195560, 35879, 82030, 197592, 102006,
    54281, 18834, 194259, 74174, 121684, 175346, 96394, 227287, 227296, 93751, 110734, 153150,
    196078, 158835, 198108, 97064, 75434, 197891, 5747, 113266, 227036, 194133, 227318, 178823,
    206998, 186437, 153634, 6127, 150326, 209775, 208257, 107539, 15318, 118646, 6667, 205167]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [59102, 120484, 50387, 44196, 125049, 17086, 95940, 164000, 44494, 33551, 188253, 28183, 189151,
    40239, 28569, 702, 68431, 31511, 167312, 42375, 65318, 7992, 134297, 127206, 136081, 66833,
    86551, 66126, 69238, 81273, 40597, 173798, 197156, 209865, 144294]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [59102, 17086, 164000, 42043, 44494, 95940, 29417, 28183, 66071, 40239, 28569, 189795, 59633,
    65318, 193595, 7992, 134297, 34963, 151843, 127206, 136081, 24631, 121897, 107817, 66126,
    190329, 127467, 81282, 153233, 227050, 111219, 209865, 144294, 198038, 113784]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [59102, 50387, 44196, 17086, 42043, 44494, 29417, 33551, 189151, 66071, 141837, 40239, 167312,
    189795, 68431, 31511, 42375, 65318, 61287, 7992, 84466, 134297, 151843, 24631, 53585, 192519,
    197612, 196985, 61889, 69238, 81282, 173798, 111219, 209865, 197236, 113784]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [28368, 50387, 44196, 33640, 42043, 78602, 29417, 95940, 167786, 118446, 50788, 189795, 25338,
    66071, 141837, 65836, 40239, 1343, 194049, 184702, 167312, 42375, 17735, 25561, 60761, 1069,
    151843, 138046, 194220, 136081, 134323, 66182, 197612, 30105, 146999, 154783, 197777, 188866,
    85764, 81282, 143625, 198038, 113784]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 72364, 70291, 169382, 63806, 6846, 63828, 22409, 22640, 42010, 22705, 22721, 33640, 17144,
    97855, 29417, 28904, 59204, 59293, 198058, 163676, 31225, 42043, 31930, 91586, 176244, 59446,
    50788, 189795, 184561, 95940, 167786, 40879, 118446, 44684, 108852, 1069, 189848, 44726,
    19597, 73112, 119014, 106399, 25338, 66071, 120684, 118290, 95960, 170106, 18138, 65939, 1027,
    113169, 184645, 158917, 194049, 169888, 46598, 120416, 78220, 44937, 17568, 193595, 38885,
    18349, 60761, 73149, 1343, 1265, 179424, 79912, 134478, 156750, 28113, 188784, 2087, 156792,
    121276, 64227, 108951, 2239, 38826, 189952, 19340, 162360, 88120, 190329, 29032, 74187, 25426,
    134424, 77000, 7957, 1019, 86053, 84592, 40310, 173997, 25549, 102187, 1220, 45069, 33685,
    120714, 195469, 227329, 101700, 192317, 113849, 194483, 151843, 174003, 173740, 138046, 24413,
    146554, 125560, 136081, 115243, 24631, 150556, 51784, 34976, 138356, 192397, 174517, 73566,
    25843, 107301, 185307, 197612, 11067, 134554, 96595, 119562, 92783, 96342, 42682, 127621,
    29723, 30105, 10196, 162988, 157341, 90028, 92836, 227270, 32613, 3873, 127913, 121534,
    197592, 85764, 127467, 194259, 74174, 35719, 91364, 48018, 190946, 75156, 48213, 143625,
    153150, 143705, 196078, 211444, 198006, 97064, 14474, 186334, 5747, 162603, 194133, 153451,
    186437, 153634, 15048, 150326, 201086, 209775, 21554, 153721, 198038, 15318, 216197, 6421,
    194011, 113784, 141615, 205167]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [59102, 16815, 68782, 7024, 63859, 17086, 197492, 28183, 406, 105820, 198265, 135881, 28569,
    7992, 120865, 135915, 31491, 890, 17785, 112381, 60006, 206446, 66328, 34963, 66766, 96270,
    127204, 125277, 1737, 107817, 179556, 4046, 121684, 176897, 93068, 81282, 75434, 107539,
    63200]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [59102, 16815, 68818, 63859, 200861, 167147, 105820, 42364, 24129, 86468, 112381, 84623, 34963,
    187825, 184702, 40543, 200692, 7770, 65179, 73178, 192322, 192503, 127204, 1729, 102393,
    66182, 128978, 107817, 40135, 179556, 92987, 115448, 53422, 126982, 121686, 81282, 227351,
    80464, 49276, 191692]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [28368, 68782, 7024, 158487, 200861, 65836, 406, 197492, 105820, 40239, 112381, 135915, 136071,
    24129, 189790, 42364, 198071, 29579, 7768, 31491, 17874, 81282, 184702, 40543, 167312, 192256,
    890, 141811, 17735, 91833, 44834, 129260, 141205, 19002, 43625, 206446, 66328, 60959, 125277,
    102391, 134323, 66182, 109116, 81243, 25856, 114558, 20227, 86561, 11300, 146999, 40135,
    26874, 121684, 176897, 190989, 158835, 165885, 75434, 113266, 188472, 107539]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [16815, 28368, 16824, 68818, 7024, 65836, 200861, 167147, 63859, 63812, 105820, 42364, 135915,
    24129, 200692, 7768, 44905, 86468, 112381, 189790, 34963, 187825, 184702, 40543, 31491,
    167312, 890, 141811, 65179, 175276, 198071, 43625, 66328, 192320, 45739, 1691, 60959, 102391,
    138086, 134323, 20211, 151052, 52823, 10224, 146999, 40135, 179556, 115448, 53422, 121686,
    81282, 227364, 75434, 188472, 105060, 49276, 191692]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [16815, 46, 70291, 197480, 63806, 28410, 31225, 6988, 42010, 25173, 44451, 167147, 59160, 22813,
    382, 22640, 28504, 70634, 63859, 97619, 70579, 68818, 29203, 225220, 81347, 25275, 7520, 638,
    91524, 227380, 197509, 179168, 79456, 7320, 119014, 50669, 42342, 59528, 197536, 164055,
    127350, 127391, 150471, 91586, 7588, 95915, 33659, 175017, 189763, 193576, 162778, 43939,
    128622, 200861, 91703, 193560, 194040, 174253, 70333, 76925, 70336, 73019, 145460, 8218,
    180764, 60038, 193595, 64283, 125118, 98978, 59651, 120811, 209173, 65939, 72760, 30940,
    134424, 34582, 18345, 118420, 189739, 38902, 108812, 173997, 102187, 1343, 59830, 175276,
    25703, 200692, 40308, 17783, 60761, 129326, 125167, 41127, 66002, 25877, 33685, 41348, 78885,
    174493, 1027, 17568, 17752, 59801, 189882, 135956, 19609, 117790, 192283, 121160, 157228,
    77155, 189950, 154629, 129426, 138058, 149349, 3011, 71445, 3247, 216904, 92783, 73909, 96774,
    85871, 3378, 216299, 225281, 40135, 61889, 194113, 43735, 142206, 193712, 163382, 34897,
    53099, 187878, 96042, 120910, 194660, 38761, 151149, 117752, 227402, 86305, 192471, 164413,
    220855, 64359, 180544, 150914, 136802, 227417, 28113, 73178, 24368, 121241, 121861, 34963,
    51523, 79770, 92005, 175923, 2194, 80851, 98182, 173740, 209324, 176443, 25657, 45853, 195478,
    65429, 195401, 9254, 146715, 147597, 184799, 179245, 138143, 187428, 107224, 174517, 93175,
    84714, 74209, 20211, 121472, 121502, 162988, 52864, 46279, 115594, 180128, 18687, 54062, 4003,
    61983, 179556, 216334, 35226, 109508, 65593, 127467, 194276, 101871, 130149, 130246, 119941,
    71372, 129806, 26994, 67107, 10829, 151897, 73286, 77016, 136575, 200880, 60816, 204041,
    66289, 26427, 162343, 78842, 180801, 190059, 158532, 91990, 8787, 113849, 45368, 38954, 35301,
    24413, 136081, 68120, 46554, 138075, 121297, 70767, 206506, 201333, 179161, 227427, 125149,
    61514, 61049, 174479, 40564, 39026, 89790, 189998, 46724, 92386, 225309, 107301, 114491,
    175943, 138171, 66868, 179209, 197612, 52823, 3302, 73955, 109371, 197626, 19360, 154772,
    66505, 102865, 127913, 99654, 11358, 183352, 26832, 85042, 142047, 192654, 115448, 79080,
    112576, 35242, 43647, 216107, 198771, 198795, 213208, 163701, 1977, 226465, 128836, 127557,
    26454, 157269, 216056, 52470, 138046, 136100, 193668, 9783, 77080, 195344, 189972, 61527,
    137482, 42217, 184829, 180286, 101038, 47348, 78981, 146988, 3574, 118343, 82122, 205573,
    181019, 62119, 130345, 227440, 225714, 227468, 134952, 227479, 183837, 207476, 227500, 188361,
    155952, 152393, 148123, 227518, 227523, 207564, 193835, 227542, 227553, 227578, 213578, 12772,
    109955, 151612, 119440, 225783, 85306, 194344, 160653, 227591, 223676, 145842, 4771, 69810,
    142870, 126157, 151556, 143133, 185902, 157792, 90436, 227603, 227622, 209681, 227647, 195888,
    77692, 227653, 177365, 159232, 227671, 79319, 227690, 216141, 158046, 186235, 93832, 227705,
    143705, 227723, 93847, 100586, 227735, 227746, 67394, 207944, 227764, 93887, 224603, 159688,
    146025, 14134, 93948, 163563, 110943, 93991, 5547, 62722, 171658, 194638, 14474, 67476, 30534,
    162603, 224862, 56636, 197183, 100229, 112910, 194133, 188701, 56680, 225978, 148511, 140860,
    213784, 119644, 154890, 149585, 209713, 194170, 94359, 27516, 226818, 15048, 227776, 111450,
    49046, 123633, 173842, 135519, 97751, 227793, 201086, 224965, 174184, 208266, 161611, 197223,
    37613, 227821, 191452, 193969, 104800, 128333, 191490, 168642]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [113784, 196384, 191616, 223295, 156149, 193007, 179639, 155001, 226084, 161728, 173468, 95147,
    227829, 188176, 196452, 168242, 227849, 85376, 133079, 133184, 227861, 227878, 213981, 57731,
    227902, 220573, 76174, 57747, 76180, 205670, 87127, 111788, 227913, 214138, 95307, 49869,
    114116, 124340, 49944, 27823, 112059, 146329, 85987, 226211, 95593, 227922, 161948, 191986,
    227948, 227967, 89305]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [31759, 14, 59102, 63828, 22375, 141093, 22665, 63787, 63969, 59293, 125049, 29417, 30923, 295,
    33640, 43439, 112833, 44625, 72409, 59603, 50915, 28904, 22450, 102197, 44669, 120688, 100968,
    68134, 198287, 108852, 95940, 119683, 91648, 193231, 78742, 45054, 1069, 113621, 25523, 1165,
    113169, 1151, 81499, 84466, 192359, 34990, 170458, 189952, 51113, 84623, 117624, 136619,
    192322, 107279, 53491, 194504, 8887, 107745, 107817, 160476, 179267, 102974, 74187, 35707,
    190240, 39320, 91364, 142079, 118290, 183231, 25434, 95981, 107668, 84497, 25399, 66134,
    22953, 86468, 18368, 60296, 25448, 120714, 33767, 22854, 179424, 217089, 173726, 121183,
    121199, 1617, 107207, 9700, 175577, 32404, 97984, 112366, 68096, 66775, 1729, 73522, 107713,
    34683, 188571, 152141, 118471, 141400, 93162, 66833, 178447, 19943, 222170, 9962, 20128,
    113406, 190319, 225452, 106091, 196990, 54024, 107359, 197592, 92987, 81266, 86125, 42534,
    38873, 145737, 74166, 121686, 86804, 109551, 175349, 35719, 142343, 196078, 171520, 175172,
    67421, 209241, 21328, 204661, 198103, 194641, 227979, 194149, 227999, 225480, 94275, 70008,
    188133, 144457, 228011, 199625, 226890, 106270, 111613, 94985, 172133, 225436, 226587]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [30866, 22351, 137402, 63733, 135851, 225589, 22298, 42329, 688, 98127, 80702, 97829, 28183,
    16905, 24535, 23204, 120684, 18138, 69061, 172882, 92181, 45084, 7739, 66260, 34121, 51092,
    59633, 170074, 7474, 25719, 66335, 174293, 162948, 46450, 204012, 180882, 118325, 174001,
    23349, 53583, 10926, 61767, 85033, 61862, 26853, 18832, 96388, 85877, 224585, 173799, 116866,
    191236, 204903, 211726, 95063, 119124]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [30866, 22351, 42043, 31275, 42329, 80702, 40879, 225589, 97829, 68997, 59479, 28183, 24535,
    23204, 64309, 16905, 17382, 25338, 40535, 141750, 990, 43492, 38725, 174442, 129255, 7256,
    17050, 66260, 41222, 34121, 18023, 45122, 170074, 25909, 7992, 175042, 174586, 66335, 170319,
    121249, 53508, 180882, 193691, 10926, 86547, 228023, 168730, 85035, 174084, 90163, 226481,
    18832, 169092, 82128, 96388, 85877, 224585, 143811, 14207, 191236, 151657, 132952, 119124]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [59122, 30866, 169382, 17086, 42329, 63733, 22298, 68997, 135851, 98127, 50650, 59479, 189795,
    120684, 7256, 18138, 66071, 59446, 25338, 60139, 92181, 46598, 20476, 17050, 7739, 34121,
    25896, 112381, 73149, 69061, 1273, 7992, 195469, 125526, 115219, 2239, 118325, 138536, 194607,
    185307, 99757, 85877, 227351, 139405, 186334, 5747, 94194, 186433, 218535]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [167712, 59122, 63733, 31275, 42329, 59178, 120583, 98127, 34139, 66071, 59446, 64309, 25338,
    7739, 66260, 1019, 1273, 7256, 198265, 154663, 2239, 105896, 66182, 10926, 228023, 87974,
    151657, 228038, 194011, 107021]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [59102, 16836, 179081, 59122, 59109, 22375, 295, 22665, 225589, 59178, 42329, 31275, 42043, 444,
    17050, 50718, 125049, 16905, 120583, 17512, 78297, 59625, 188731, 59362, 43439, 17382, 64309,
    65024, 28444, 34139, 50833, 120684, 59479, 78319, 86227, 102197, 120688, 108852, 28904, 29458,
    33767, 96232, 848, 198265, 78742, 45610, 170074, 113621, 28567, 79613, 25434, 18023, 25399,
    136266, 1069, 990, 114284, 90718, 44927, 38725, 1151, 7256, 125016, 125291, 138553, 78220,
    95960, 42236, 40543, 66134, 84623, 43492, 91648, 129255, 60329, 213225, 180874, 125552, 51748,
    45896, 107745, 118471, 66833, 9409, 20128, 228023, 113406, 179267, 90163, 102974, 74187,
    35707, 88043, 190240, 39320, 96388, 41230, 7957, 1787, 200878, 60212, 65926, 7794, 188652,
    86468, 113169, 91794, 44857, 96213, 60296, 25448, 1273, 120816, 72910, 25749, 51911, 38745,
    137958, 221339, 8470, 61352, 135978, 9688, 119857, 99389, 9090, 66088, 134478, 170319, 125526,
    212472, 214797, 107279, 32457, 99013, 225680, 73522, 107713, 105896, 138086, 138356, 102228,
    102504, 86266, 175765, 77096, 52521, 19249, 46699, 76973, 8630, 223590, 9804, 183233, 96176,
    10926, 134696, 225616, 201165, 26140, 9962, 129983, 130000, 82263, 134542, 152145, 107817,
    121518, 174084, 106091, 196990, 71586, 121530, 183362, 125747, 197584, 92987, 226448, 54269,
    18832, 86101, 11772, 38873, 39253, 93101, 26969, 82613, 102990, 142343, 108223, 31596, 170906,
    134973, 139405, 161330, 139438, 62777, 131809, 27475, 14665, 56726, 228061, 151657, 199625,
    132651, 191514, 228078, 107021, 118654, 119124, 228085, 112186, 205381, 192035, 146348]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [31759, 30866, 63830, 22351, 30923, 112835, 112325, 63969, 72409, 33640, 22450, 29417, 137757,
    34458, 80702, 51113, 120714, 81491, 84466, 189952, 92524, 91364, 25523, 118290, 66260, 120841,
    44905, 45054, 920, 119683, 24535, 98173, 1295, 174442, 137809, 25909, 96057, 73764, 206429,
    19239, 172842, 152141, 93162, 19943, 125736, 142177, 86786, 35719, 226394, 194149, 132952,
    226587]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [167712, 30866, 80702, 63830, 30923, 22433, 28462, 112325, 25486, 22688, 168890, 39900, 7084,
    22450, 61273, 98156, 96057, 140457, 120841, 19576, 18245, 45054, 141750, 112381, 119683,
    174442, 25909, 120865, 59742, 89755, 1914, 174626, 114474, 172842, 26068, 117813, 125736,
    142177, 155197, 215729, 162000]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [167712, 31759, 12, 63830, 30923, 112325, 66071, 25338, 59446, 95940, 40879, 209, 51113, 73149,
    68810, 120714, 81491, 84466, 114474, 170458, 66182, 152141, 19943, 138150, 192559, 173141,
    87974, 194149, 94275, 163341, 194011, 226890]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 29, 167712, 39820, 209, 22450, 73149, 84466, 167297, 180882, 38817, 66182, 173141, 228110,
    172031, 211904, 228113, 194011, 226890]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [31759, 14, 28368, 59122, 22375, 63828, 169382, 141093, 63733, 63787, 42329, 22409, 42043,
    65836, 59293, 295, 29417, 66071, 541, 135851, 59178, 98127, 112833, 59479, 22312, 44432,
    44625, 33640, 22450, 40879, 43439, 118446, 189795, 42364, 193214, 758, 25338, 60139, 120684,
    28904, 193040, 68134, 59446, 7256, 108852, 24067, 7739, 112381, 189790, 59149, 86468, 1069,
    113169, 73149, 84466, 92181, 120416, 78220, 44905, 45040, 1273, 1151, 81499, 179424, 53491,
    60959, 134263, 34976, 34683, 189952, 66182, 107745, 74187, 118290, 41230, 42236, 40543, 60212,
    1019, 7770, 25896, 7794, 51117, 25561, 91802, 90710, 1220, 69061, 65179, 18368, 120714,
    157423, 198071, 9090, 134478, 35250, 174586, 156792, 125526, 151843, 97984, 107279, 2239,
    192346, 192503, 60997, 138536, 107713, 105896, 194504, 138086, 152141, 9842, 10926, 19943,
    185369, 206875, 142298, 147950, 96342, 113430, 151052, 127621, 86570, 29722, 10196, 10208,
    127675, 157341, 190099, 88120, 109019, 107802, 107318, 190329, 180013, 125747, 53106, 192458,
    54269, 53422, 86125, 73739, 74166, 121686, 134405, 190240, 91364, 153096, 226672, 48158,
    153108, 194531, 93803, 143643, 103916, 227364, 48328, 198103, 97064, 194384, 75358, 194618,
    139405, 194641, 186334, 194425, 5747, 27475, 194149, 104328, 94275, 139493, 161440, 186437,
    80464, 216654, 144457, 199625, 210508, 228136, 194011, 107021, 226890, 94985, 105060]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [167712, 33533, 126884, 30923, 125049, 97829, 31930, 176244, 22705, 184561, 72409, 73112, 50650,
    187359, 100972, 120688, 95940, 78742, 84501, 19597, 84623, 38826, 8895, 46598, 194607, 185307,
    186382, 178853]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [167712, 33533, 16824, 30923, 125049, 63820, 34137, 120583, 120688, 100972, 125016, 214797,
    95940, 78742, 51484, 84497, 91648, 114474, 130000, 121530, 191508]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [16824, 126884, 137416, 63812, 97829, 63969, 154, 22705, 184561, 72409, 22721, 102126, 44684,
    167786, 17144, 19597, 791, 176244, 31269, 17619, 184645, 73112, 135915, 38826, 45084, 77000,
    84501, 129255, 25215, 50650, 120583, 100972, 44726, 134458, 79912, 187813, 194049, 45739,
    192389, 25843, 194607, 185307, 69599, 93313, 190145, 79475, 96922, 163147, 75211, 191063,
    226706, 188472, 198038]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [167712, 33533, 16824, 97829, 125049, 63820, 22705, 34137, 64309, 176244, 31269, 120688, 214797,
    51484, 119184, 17586, 17619, 19597, 84623, 114284, 45739, 38826, 121530, 188472, 147164,
    191508]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [31759, 12, 167712, 28368, 59122, 16824, 39820, 125049, 42329, 65836, 295, 70952, 120583,
    188731, 169382, 17022, 66071, 64309, 22312, 63820, 31275, 34137, 59178, 22409, 118446, 25338,
    209, 78728, 43439, 187747, 758, 120688, 193214, 33640, 193040, 24067, 154, 73149, 45610,
    51484, 189726, 25551, 86468, 1069, 98156, 1220, 1273, 70990, 214797, 51748, 78220, 119184,
    42236, 68810, 1165, 118257, 200878, 1019, 7768, 44905, 42375, 45122, 120774, 114284, 43492,
    91648, 38725, 45069, 65179, 18368, 1295, 120714, 33767, 25215, 179424, 29960, 174586, 125472,
    52073, 192346, 194067, 189869, 60997, 114474, 107713, 105896, 138086, 189960, 152141, 10926,
    19943, 201165, 146534, 117813, 138150, 185111, 192559, 206875, 151052, 23507, 10208, 141956,
    162360, 107802, 152145, 66539, 193618, 121530, 53106, 192458, 90099, 226672, 153108, 215989,
    193929, 193945, 27475, 194149, 188472, 147164, 56726, 94275, 139493, 151393, 80464, 132651,
    72211, 123895, 191508, 194011, 107021]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [63733, 22375, 63828, 33533, 98127, 22665, 95940, 7084, 7739, 78742, 84592, 51113, 45040,
    188652, 1151, 44625, 125016, 170458, 9962, 151657]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [29, 33533, 22665, 7084, 45089, 188652, 125016, 180874, 38817, 125291, 71586, 211904]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [63733, 63828, 33533, 63787, 24026, 189686, 98127, 7074, 97829, 7739, 51117, 45040, 45089,
    17619, 1151, 23346, 9842, 185369]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [29, 22263, 63733, 72666, 7084, 45089, 96213, 188291, 125016, 115252, 71586, 211904]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo2.R01.NegZ
