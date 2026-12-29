/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R01Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R01.NegZ
/-- Packed bitset 0 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask0 : Nat := sunMask% [
  "9df9b9ffffff9d9999dd9d99bfbbbfdf9dfbbfbbff9fbb99dddfdd9fb9ffffffff9fd9f99ddff9ffffffdf",
  "ddffdd9bdbbf9999dfdfdd9ff9bf9dddfffbfbfbfffffffbbbbffbbffffbfbbbfbbfbffffffffbbbbbffff",
  "fffbbbbffffffffbbbbbfbffbbg19/bbbbfffbfbbfbbbbffbbbbfddg10/999b9f999fdfffffffdf9f9fbff",
  "bbf99bb9ffddfdff9fb9ff99f9fffffff999f9ffffffffddfff999bfffddfdf9d9f9f999bbf999b9g121/b",
  "9f9f9ffffffbbbbfb999df9bbbbfbdbbdf9ffffff99bff9dffdfd9999fffd99f9ddddfd9b9ff9ffffffddd",
  "dfdddfdffb9b9f99d9ff99999f9f999ff99f9b9ffffff999999bbffbbg12/bfbbbff9b99ffdddddb999dff",
  "999f99999b9d99f9fffffffddddfdb999fbbbbbfbdddfddb999b9ffffff9bf9b9ffffff999f99999fd9bbb",
  "bbbdb9d99ffffff99bdf9ddddfdb99d9ffbf9b9b9f9999d9f99ffffffddddfd9999dbbbbbbb9dbff9999fb",
  "999999fb9f9ffffffffbbbbffffffffbbbbffdbbfffbfbbff99f9ffddddff9999fff99fff9999ff999ffff",
  "fffffddddffb999ffb99fff9d9fff9999fff999ff99fdbfffffff99999f99fd9fbbbbbfdb9d9fbfbbbffff",
  "fffdddddf999f9ff999ff9f99dff99f9fffffffddddff9999dfb9999f9d9f9f9999bf99999f99f9bbfffff",
  "f999b9f999d9fbbbfbbdb9d9fbfbfbf99f99fdddddf99db9ff999bb99999b9f9fbbffffffddddff99f9fbb",
  "fbbbf9d9f9f9999bbbbbbbff9fdf9fffffff999f9f99df9fbbbfbfb9df9ffbbfff9bdf9fdddfdf99dfff99",
  "9fdf999f9fb9ff9fffffffdfdfdf9f9fff999fffd9ff9f999f9ff9dff99f9f9ffffff9999d9ffffffbbbbf",
  "bfb9dd9bfbbfb99b9ddddddfd9999dffd99d99999ddf9ffd9ffffffdfddfd9999dbb999f9bfbffbd999fb9",
  "999dfddfffdffffffddddddddddddffffffffddddffffffddfddddfddfddddddffdddddg18/ddddfdfffff",
  "fffdddfffffffddddfddddddffdffbbfffffffddfddf9dd99fbbbbffb9f99ffbffbfbb999fddfddf99dfff",
  "f9999g19/dddfdfdffdffbbbbfffdf99ffbbfbfbd9dg13/99999999dd99bffbbbdbfd9fbfbbbb99b999ddd",
  "ddddddddff99999999999999f9g13/99d9dbbd9999bf9fb9dd99bfb99g15/99b9d999bd99bbbbbbdbbd99b",
  "fbbbbf9b99fffffff9fb99ff9b999b9ff9999bf99ffffffddfffd99b9dbb9b9999dbf9f99f9b999b99f9df",
  "db9ffffff99f999b99f99bbbbbbffffffbfbbbb99b999ddddddfd9f9ff9d999d99999df9fb9ffffffddddf",
  "dfbfbfbf999999d9fb9ffffff9f999ff9f9b9fffffff9d9b9ddddffbbfbbbdbddb9bffbbb99fdb9dddffd9",
  "fd9bffbfbbb99d9fb9ddff9g18/b9d9b9ffffff99d9b99ddbbg13/ddddddddddddffffffdfddddffffffdd",
  "ffddfdddddfffffffffddddddddddddfddffffffddddfdddfddffffdddfddfddddfdfdffffffbbfbbbg12/",
  "99bd99bbffbbdbbd9fffbbbbfdfdfdfffffff9b99fffffffffb9b999ff99ffffffddfdfdddfddfbdb9999d",
  "bf9999b9b999bf9fb9f9ffffffffbfbfbfbd9d9fbbbfbffb9d9fbfbbffb9b99ffddddffffffff99fdfb999",
  "9fb9bfdffffffffdddffb999dfbf999fbf9f9ff999bfb9999f9bffb9ffffff9b9fb99bffbdbbbfbbdbdfb9",
  "ffffff9bffb9dfdffd9b9fbffb9fb99b9fbbg12/dfdffdffffffffdffddfdffd9fbfb9ffffffbff9b9ffff",
  "ffbff999fffd99fffbbffffd99bffbbbbfff99fffdddbff99ffff999bff999bfff99fffffffffdffbff9db",
  "bff999g12/bff99fddg10/999f9f999f99bbbbbbdf9fb9bfbbbb99bb99dddfdd999b9ffb9b999d9b99dddf",
  "dfffffffdddffd999bdbbbbbbbddffdd999bb9999b9f"]

/-- Packed bitset 1 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask1 : Nat := sunMask% [
  "bg15/bg25/bg23/bfffffbg27/bfffffffbfffbg77/bg35/bbffffbg23/dg17/dfbfffffdfffffffdfffff",
  "ffdg13/9fffdg21/dfdfffdfdfbfffffdfdfdg241/dffffdg50/dfffffdffffffffddfdfdfffffffdfffff",
  "ffdg11/dfdffffffdg174/dfdg11/dg11/dg23/dfffffdg11/dfffbfffbg17/dfffffffffdfdfbfffbffff",
  "fffffdfffffdfdfffdfffdg17/dfffffffdfdfffdf9fffff9fffffbg11/bg17/9g13/bfffbf9fffdffffff",
  "fbfff9fffffbf9fffdf9g11/dg15/bg13/bg10/dg14/dffbfffffbffdg23/dg14/dg26/dg14/9ffdfffdff",
  "ffdg18/bffffbffdfddffffffbfffddffffffbfffdfffdfdf9ffffdg20/dfdg18/b9fffdg15/dfffffdfdf",
  "ffffffffdfddffffffdfffdddfdffdffdfffffdfdg19/dg55/dg26/dg14/dg53/dg32/bffffffbffffbdff",
  "fffdfdfffffdfffffffbf9fffbfbg34/bffffbg29/bbg11/dffffbbffffdg17/9ffffffdg34/9ffffffdg1",
  "31/9ffffffffdfbg12/bg10/bbfffff9ffdffdffffbg15/dg23/dfb9g10/bbffffbg121/bfffbbg18/bfff",
  "fbg10/bbfffffdg10/9g11/bd9fffdfffffffdfffffffffdffffffdffffbbfffffdg38/dg59/dg23/dg19/",
  "bfffffbfbg17/9ffff9ffdffdffdfffffffff9fffbg27/dffdffdffffffffdffffffbfffbg11/bfffff9g1",
  "3/bfffbbbfffdbg16/bfbfff9fbfffdg17/dfffff9bg12/bfff9g15/df9fffff9bg16/bbfffffbffdffdff",
  "dfbfffdf9fffffffffdfdg23/bbffffdffffff9ffdfdf"]

/-- Packed bitset 2 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask2 : Nat := sunMask% [
  "bg41/bg65/bg491/dffffdg50/dfffffdg11/dfffffffffdg28/dg174/dg25/dg23/dg17/dg35/dg23/dff",
  "fffdg21/dfffffffdfffffdg57/bfffffbg11/bg29/dg29/bg10/dg17/bfffffbffdg65/dg17/dffffffff",
  "dg23/bg32/dg50/bg38/dg15/dffffdffdfffffdg21/dg97/dg53/dg32/bg11/bg14/dg86/bg89/dg131/b",
  "ffffffffdg14/bg17/bfffffdg20/dg23/dffbg11/bg126/bffffbg18/bffffbg77/bg44/dg59/dg23/dg5",
  "9/dg41/dg261/"]

/-- Packed bitset 3 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask3 : Nat := sunMask% [
  "g42/bg57/bfffffffbfffbg113/bbffffbg367/dffffdg66/dg40/dg174/dg25/dg23/dfffffdg11/dg35/",
  "dg23/dfffffdg21/dfffffffdfffffdg25/bg35/bfbg11/bfffbfffffbfffffffdg11/dg15/bg13/bg10/d",
  "g17/bffffffffdg65/dg17/dffffffffdg56/dg92/dg12/dffffdg30/dg55/dg41/dg53/dg44/bffffffdf",
  "ffffffdfffffffbg42/bffffbg29/bbg11/dg28/bg41/bffffffdg140/dg25/bg17/bg15/dg23/dfbg17/b",
  "g121/bfffbbg34/bg65/bbg44/dg59/dg23/dg50/bffffffffdg41/dfffffdg149/dfffffffbbg16/bbfff",
  "ffbffffffffdfbfffdfbfffffffffdg25/bg12/dffdfff"]

/-- Packed bitset 4 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask4 : Nat := sunMask% [
  "bg41/bg23/bg215/dg55/dg15/dfdg243/dffffdg65/dg12/dg28/dg174/dg49/dg17/dfffbg61/dg29/df",
  "ffffdg57/bfffff9g11/bg11/9g17/dg29/bg10/dg17/bfffffbffdg38/dg26/dg14/9ffdffffffffdg23/",
  "bffdg14/dg14/dffffffffdg20/dg20/bg38/dfffffffffdffffddg35/dg97/dg53/dg32/bg77/bg35/bg4",
  "7/dg41/dg131/9g23/bg11/bfffffbfffffdg44/dffdg11/bg131/bg23/bg11/bg110/dg59/dg23/dg45/d",
  "g23/dg31/dg261/"]

/-- Packed bitset 5 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask5 : Nat := sunMask% [
  "bg41/bg29/bg154/bg372/dffffdg66/dg11/dg28/dg174/dg49/dg17/dg35/dg29/dg21/dfffffffdffff",
  "fdg57/bfffff9g11/bg17/9g11/dg29/bg10/dg14/dffbfffffbffdg65/dg14/9ffdffffffffdg23/bffdf",
  "fdg26/dg29/dg20/bg26/dg11/dffdffffffdffffddffffdffffffffdg21/dg55/dg26/dg14/dg53/dg32/",
  "bg11/bg65/bg35/bg17/bg71/dg131/bg23/bg11/bfffff9g50/dffdg11/bg131/bg23/bg11/bfffffdg24",
  "/dg34/bfffffdg38/dg59/dg23/dg45/9g55/dfffffdg15/bg35/bffffbbg29/bg28/bg41/bg17/bfffffb",
  "fffffdffffffffdg38/bg11/9ffdfff"]

/-- Packed bitset 6 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask6 : Nat := sunMask% [
  "9g14/bdg13/dfdfffffffffbffbffdfffffbg29/dfffffdfdbdffffb9fffffff9ffbbg64/bg41/bffffffb",
  "bfffbbffffbbg16/bdg17/dg29/9g11/dg23/dfffff9ffffbfffffb9g241/dffffdg47/dg18/dfffdg12/d",
  "g16/dffffffdffffffbfffb9ffffffffdfd9fffffbffffffffdffdffffffbffffbfffffdbfffffffffbfff",
  "ffffffdffdg11/dbffbdbfffbbbfffffbbffff9bfff9g16/bg14/dg14/bffdfffffffdbffffdfffffffffd",
  "fdfffffffffdg13/dfffffdfffdffbffffdfffdg21/dfffffffffdfdg21/dfdg15/dfffffffffdfffffffd",
  "fdfffdfdfffdfffdg11/bfffbg10/bffffff9g11/dfffffffbffbffffffffbffb9ffffbbfffffff9g11/df",
  "ffff9ffbfffffbbfffff9f9fffbfbg10/dg14/dffbffffffffdg14/bffffffffdfffffdg14/dg11/dfffff",
  "fffdg14/9ffdffffffffdffffffffdfd9g14/dfddffffffbg11/bfffdfffdfdg11/ddg11/d9fdfdfffdg15",
  "/9fdfdfdg21/dg11/ddg12/dffffdg30/dg23/dg145/dfd9g12/dfffdfffffffbffffbdfffffffdfdfffff",
  "9fffffff9fdfdg13/9fdfdfffdb99fffffbdfffbfffdg18/bf9ffff9bg11/dfffffffffbg17/b9g11/ddg1",
  "1/dfffbfbg10/9ffffbf9g140/dbffffdg35/dbbffffbg10/dg23/dfbg11/bffffbbg17/ddg12/dfffddg4",
  "0/ddffffffdg23/dffffdffffffbfffbbg17/bffffffdfffdg37/9fffddffffffdffffddfffdg11/bbffff",
  "fdffffffbg31/dfffffffffbg19/dfffffffffbg17/bfdg11/dfffffffffbfdfffbffffbg11/bg24/bffff",
  "bffffffbg58/bffffffbfffbg10/bfbffff9g11/ddffffffbg10/dbffb9fffffbfffffffbfffddg12/bffb",
  "dbfffb99g12/bffb9g15/dfdfffdffbffffffffdfffffffffbffffbfffffdffffbfffdf9fffffffffdfdg1",
  "2/dg10/bfffffdfbfffb9ffdf9f"]

/-- Packed bitset 7 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask7 : Nat := sunMask% [
  "g15/bg26/bffbg53/bbfffffffbffbbg64/bg53/bbffffbg17/bg95/bfffffbg242/dffffdg47/dg18/dg1",
  "6/dg23/dg174/dg25/dfffffffffdg13/dfffffdg11/dfffdg55/dg17/dfffffffffdg13/dg36/bg26/bff",
  "bg11/bbffffbg20/dffffffffbfffffbbg13/bg10/dg17/bg32/dg32/dffffffffdg17/dg158/dg12/dfff",
  "fdg30/dg219/bfffffffdg28/dfffffbffffbg22/bffffffbbg11/dfffffffffbg17/bg29/bg12/bffffff",
  "dg140/dg42/bbffffbg10/dg23/dfbg54/dg48/dg28/dffffffbfffbbg66/dg11/dffffdg16/bbg128/dg5",
  "0/bg72/bfffbg10/bffffffbg12/dffffffbg11/bffbbfffffbg34/bb9g12/bffbbg15/dffffffffbg23/b",
  "g10/bfffffbfffffffffdg14/dg10/bg12/dffdfff"]

/-- Packed bitset 8 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask8 : Nat := sunMask% [
  "g42/bg11/bg45/bfffffffbfffbg119/bfffffbg65/bg41/bg11/bg241/dffffdg47/dg66/bffff9g17/bg",
  "18/bffffbffffffbfffffffffbg35/bfffffffbfffffbfffbg31/dg17/dfffffffdg17/dg23/dfffffdg11",
  "/dfffdg55/dg17/dg23/dg121/bg11/bg30/bg23/bffffffffdg41/dg17/dg45/bg11/bg35/bg77/dffffd",
  "g216/dg11/bffffbg16/bg25/bfffffffffbbfffffbg34/bbg230/dg41/dg17/dg23/dfbg49/dg89/bffff",
  "bg100/bbg128/dfffbffffbg41/bg72/bg21/bg19/bg11/bfffffffffbg35/bg13/bfffbg15/dfffffdffb",
  "g50/dg25/bg11/bfffdfff"]

/-- Packed bitset 9 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask9 : Nat := sunMask% [
  "bg41/bg65/bg118/bg372/dffffdg66/dg40/dg174/dg13/dg11/dg23/dfffffffffdfffffffdg35/dg23/",
  "dg17/dfffffffffdfffffffdfffffdfffffdfffdg53/bg11/bg17/9g11/dg29/bg10/dg14/dffbffffffff",
  "dg23/dg41/dg14/9ffdg38/dffffffbg11/bg59/9fffffdg34/dg12/dffffdg30/dg23/dg187/dg17/dg26",
  "/dfffffbffffffffdg26/bg11/dg77/dg182/dg17/dg23/dg56/dg48/dg23/dffffdg11/bg66/dg11/dg22",
  "/bfffffdffffffbg31/dfffffffffbg29/bg19/dg21/bfdg45/bffffbg72/bg41/bg11/bg17/bg28/bg12/",
  "bg28/bffffffffdg14/bfffffdffffffffdg11/dg38/9ffdfff"]

/-- Packed bitset 10 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask10 : Nat := sunMask% [
  "dg29/dfdfffffffffbfffffdfffffbg53/9g491/dffffdg83/dg30/bffff9g26/dfffffffffbffffbfffff",
  "dbg19/dffdg11/dg18/bg41/dg25/dfffffdg35/dfffffdfffdfffffffdfffdg55/dg17/dg23/dfffffdff",
  "fdg154/bg32/dfffffdg14/dg11/dffffffffdg17/dg45/bg11/bg35/bg77/dffffdg54/dg161/dg11/bff",
  "ffbg53/bfffffbdg307/dg17/dg23/dg98/dg30/dg11/bffffbg17/bffffffdg58/dg17/bg44/dffffffff",
  "fbg19/dg53/dfffbg41/bffffbffffffbg65/bg41/bg11/bg22/dg12/bg49/dffbffffffffdg20/dffffff",
  "ffdg26/dg26/dfff"]

/-- Packed bitset 11 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask11 : Nat := sunMask% [
  "g26/bg11/bfffbg13/bfffffffffbfffffbffffbg17/bffbffbg38/bffffbg21/bffffffffbg10/bg39/bf",
  "bg29/bbg11/dfffbfffffdffffffddffffdfffff9g23/dfffff99ffffddfffffffff99ffff9d9g244/9fff",
  "9g30/bg18/dfffff9fffffbffffdbg10/ddfffffbfffbfffffbffffffbffffdg150/bg11/bfbfffffffffd",
  "fdg11/9g29/9fffff9fffffffff9fffffff9g22/dffffffbg11/bfffffffffdddfff9fbffffd9fffffbg15",
  "/dddfffff9ffffd9fffffffffddffffbddffffffffbg13/d9fffffbffbffffffbfbfff9fffffffdfff9dff",
  "ffffbfffbfbfff9ffffbffffffdddffffffffbffbg10/dfffbbfbffff9fff9g13/9dffffbfffbffdffdg11",
  "/dfddffffdfffff9dg14/dfffffffdg12/dffffffffbfffff9ffdffffbfff9g26/dffdg11/dffdffd9ffff",
  "fff9fffbbbffffbfff9ffffffdfdffffbdffbffbffbffffffdbfffb9fbffffdfffdg13/ddg11/dffdfffff",
  "fdffffddfdfffddfffffdg22/ddg22/dfffffdddffffdg17/9dffffbbg14/bfffff9fffffffdbfffff9g22",
  "/ddg11/bg14/bffdg22/9fffffffffbg11/bg13/dfffff9bg28/ddg14/bfdffffffbg22/bbg15/bffffbg1",
  "2/bfbffff9ffffbbffffbffffbg17/bg13/dfffdfdg129/9g23/bg11/bdffffbdfdffddg22/9g20/dffdff",
  "ffffdffffbg48/dffffdg24/dffffdg30/dffffdfffffffbfffbg13/bfffffbfffbg11/bfffffdg24/dbff",
  "f9g23/bfffffbfbfff9fffffffdg17/dbfffbfbfffffdfffbfffffbg18/dbfffffffffbg13/dfffff9g21/",
  "bddg27/bfbfffffdfffffffff9fffffffdfff9fbfffffffffbfbg17/dg11/dg26/bg30/bffffbbg29/bfff",
  "fbg17/bg144/"]

/-- Packed bitset 12 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask12 : Nat := sunMask% [
  "g42/bg23/bg215/dffffffddffffdg53/dffffdddg531/dfdg47/dg17/dg53/dg11/dg29/dfffffdg57/bf",
  "ffff9g11/bdg10/bg17/dg29/bg10/9g13/9dffffbfffbffdg16/dg48/dg14/9ffdffffffffdg41/dg19/b",
  "fffffbg17/bg17/bfffbg25/ddg11/dfffffffffdffffddfdffffdfffffdg22/dg36/dg60/dg53/dg22/9f",
  "ffffffffbg25/dfffff9g45/bfdg29/bg16/bffffbg12/bffffffdffffbbg41/dfffdg131/9g23/bg17/bf",
  "fdffdg44/dffdg11/bg127/bfffbg19/bfffbg11/bg31/bg65/dg12/dg28/dg30/dg22/ddg128/bg36/bg1",
  "97/"]

/-- Packed bitset 13 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask13 : Nat := sunMask% [
  "g42/bg23/bfffffbg67/bg26/bffffffffbg50/bg32/bg15/bfffffdfffffffdg47/dfffffffffbfffffff",
  "9g248/dg66/dg11/dg28/dg174/dfdg11/bg35/9fffffffffdfffffffdg29/bg11/bg11/dfffffbfffff9f",
  "ffffbg15/dfffffff9fffff9fffffffffdg47/bfffff9g11/bg11/bfffff9g11/dg40/9g14/dffffffffbf",
  "fdg14/dg50/dg14/9ffdg35/dffdg11/dffffffbfffffffdfffbfbg23/dfffffbg14/bdg10/dg26/dffdff",
  "ffffdffffddg35/dg23/dg37/bg14/bfffff9ffffffffbfffff9g35/bg14/bg35/bg11/bg20/bg29/dg14/",
  "bg32/bg20/bg14/bg56/dg224/dg146/bg23/bg11/bfffffdg24/dg34/bfffffdg26/bfffffbfffffdg29/",
  "bg29/9g23/dg45/bg119/bg29/bg167/"]

/-- Packed bitset 14 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask14 : Nat := sunMask% [
  "g66/bg205/dg16/ddffffdg36/dg16/dfffffdg245/bfffbg55/bfffffbfffffbg27/bg186/dfdg41/dfff",
  "ffdg17/dg22/dffffffbg22/ddg17/bg23/9ffffddg16/ddg22/d9g21/dg12/dg10/bfbg17/dg27/bfbfff",
  "f9fff9g13/9dffffbg23/dfffffdg42/dffffffffbfffff9ffdffffbfff9g41/dfffffdg13/bbffffbg17/",
  "bfffffffffbfffffffbffffffbffffdfffdg26/dg15/dfdffffdg58/dfdffffdg53/dg30/dg52/9g35/dff",
  "fffbg45/bfdg29/bbg20/bg19/bffffbg223/dg47/dg142/bg23/bg15/bfffffdg25/bg27/bg37/dffffff",
  "bfffffdg59/9g22/ddg27/bfbg333/"]

/-- Packed bitset 15 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask15 : Nat := sunMask% [
  "g66/bg222/ddffffdfffffdg35/ddg16/dg245/9fff9g49/dfffff9g10/dbg11/dg178/bg23/dfdg47/dg1",
  "7/dg22/dffffffbg11/bfffffffffddg11/dffffffbg23/9ffffddg26/bg13/d9fffffbg11/bfffdg12/dg",
  "10/bfbfff9ffffbfffffffddg29/bffff9fff9g13/9dffffbfffffffffdg11/dfddg10/9g15/dg20/dg17/",
  "dffffbg33/dg11/dfffffdg12/bbfffffbfff9g13/bfffbfffffbg19/dfffdg26/dfffffffffdffffddfff",
  "fffdg29/dg35/dg23/bg15/bg13/dg30/dg52/9g21/bg19/9g45/bg31/bbg20/bg19/bffffbfffffbffffb",
  "g17/bg242/dg63/dffffdg73/bg17/bfffffbg15/bfffffdg24/dbfffbg23/bfffffbg13/dg18/bfffffbf",
  "ffffdg28/dg10/bg13/dfffff9g22/ddg27/bg100/bg89/bg144/"]

/-- Packed bitset 16 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask16 : Nat := sunMask% [
  "9ffff9g14/9ffbffffffdfdfffbfffff9fffffdffffd9fbg20/9ffffffffdfffdf9ffbffdffdffffffdfff",
  "ffffdffffbg17/bbffffbg17/bbffbffffffffbg16/bg23/bffffffbffbffffffffbg22/b9fffffffffdff",
  "fffbfffff9bbffffddg10/9dg34/ddffffd9fffddfffffd9g243/99fff9g30/bg18/dg17/9g11/dfffdbbf",
  "ffbfffffffdfffdfdfffdfffffffbfff9g13/bfffbfbfffbg13/bbffffddffdffbffffbg11/dfff9ffffff",
  "fdfffdf9fffbfbfffbfffffbfdfffdfdbfffbbg22/bfffffdfffffbffffffbffffdfdg10/b9g23/dg10/bd",
  "fffffffffdfffffffdg22/bffffbbffffffdg15/dddfff9fbffff99g10/9g11/ddffffb9ffff9dfffffdff",
  "fddg10/99fffbg14/dfffbbfffbffdfffbfbfff9bg10/9dfffffbbg14/bfffffffddfff99fffbffffffff9",
  "ffffdffffffbffff9fff9g13/bdffbfbfffbffdffdg11/dfddg10/9dg10/bfff9fffffffdfffdfffffffdd",
  "g10/dfffdffdfff99g27/bfffffdbffffb9g11/9ffffffdg11/9fff9g12/99fffbfdfff9fffffbddffffdd",
  "ffffddfffdg26/dffdffffffdffffddffffdddfffffddg22/dfffdffffffffdfffffffffddg149/bfffbff",
  "fffbffffffffbffbfbbff9fddffffdfffff99g10/9g17/ddffbfffffbff9ff9fdfffffd9g22/bbffbbbfff",
  "bffffffbfbffbfbg10/bfbfffffbg10/9fffbfffffffdffffb9fffbfffffffdbffffdfffffdffffddfff9g",
  "13/bfffbbbfffbffffffbfbffbffffffdddffdfdbfffffdg14/9fffffffddffdfbfffbf9dff9ffbffbg44/",
  "dg65/dg17/dg45/dffffdfffffdg19/dfffdffffffffdfffddfffffffffdfddffddffffdfffffffbfffbg1",
  "3/bfffbfbfffbdfffffffbffbfffffdfffffffdg17/9fff9fffffffdfffddg10/bfdbff9fdfffdddbffff9",
  "g18/bfffbbffffffdfffbfffffbbbfffffdg10/99g10/9g11/ddffff99g11/9ffffdfffffd9fffbbg17/bf",
  "ffffbfffbg12/bbfffbffffffbffffffbg58/bg35/bffffbbg11/bg22/bg12/bffffbfffffbg19/dg17/bd",
  "ffbffffffffdg10/bbff9fddffdfffffffb9g23/dffdfbbffbfbfffbfdfffdfffffdfd9fff"]

/-- Packed bitset 17 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask17 : Nat := sunMask% [
  "g42/bg11/bg85/bg26/bffffffffbg47/bffbg32/bg15/bfffffdg61/bg11/bg243/dffffdg234/bg35/bg",
  "11/dg13/9g35/dg17/dg35/dg23/bfffff9g29/dfffffdfffffdg15/bffffbg30/bfffff9g11/bg40/bg29",
  "/9g14/dg11/dffdg11/dg14/dg14/dg20/dg17/dfffdg34/dffffff9g11/bg22/dg17/bg18/dfffffdffff",
  "dg26/dffdg11/ddffffdffffffffdg218/bfffffdg14/bg29/dg11/bffbffffffffbg23/bg20/bg14/bg38",
  "/bffffffffbg233/dg63/dffffdg29/dg47/bg35/bfffffdg29/dg29/bg32/bg11/dfffbfffffbg19/9g29",
  "/dg23/9g45/bg11/bg65/bg35/bffffbbg52/bfffffbg50/dg14/bfffffdffffffff9g32/bg20/9fff"]

/-- Packed bitset 18 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask18 : Nat := sunMask% [
  "9g29/dfdfffbfffffbfffffdfffffbg35/dfdg134/bg42/dfffffbfffffbg317/dffffdg83/dg35/9g47/d",
  "g23/dg11/dfffffbfffffbg18/bg29/dfffffbg25/dg35/dg17/dg35/dg53/dfffffdfffffdfffffdfffdg",
  "101/dg49/dffbg38/dg14/dg11/dffffffffdg17/dg45/bg11/bg22/dg12/9ffffbg24/dg47/dffffdg35/",
  "dg18/dg172/bg53/bfffffbg59/bg53/bg47/bg71/bfffffbfffffbg110/dg17/dg128/bg17/bffffffdg1",
  "0/bg47/ddg16/9g44/dfffffffffbg19/dg23/dfffffdg11/dg11/dfffbg41/bg11/bg65/bg35/bffffbg1",
  "2/bg35/bffffbg44/dffbffffffffdg20/dffffffffdg23/dffdfffffbg11/dg12/"]

/-- Packed bitset 19 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask19 : Nat := sunMask% [
  "g42/dfffffdg28/bg17/bg44/bg83/bg34/bbg29/dg10/9g35/ddfffffbg10/dg245/9fff9g49/dg17/bg1",
  "1/dfffffbfffbg168/bg25/dg47/dg17/dg27/bfffffffdg15/ddg11/dg23/dffffff9fffffdg22/9fffbg",
  "14/dg17/bfffdg12/dfffffbg15/bfffffffdfffffffffbg20/bffff9fff9g13/bdg11/dffdg13/ddg10/9",
  "g15/dg20/dg17/dffffbg33/dffffffdg30/bfff9g13/bfffbfffff9g19/dfffdg26/dffdffffffdfffffd",
  "g36/dg12/dg179/bffbg19/9g11/bg17/dg12/bffbffffffffbg27/bg16/bg53/bffffffffbg233/dg160/",
  "bg21/bg13/dg17/bfff9g23/bfffffbffffffddfffff9g18/bg11/dg17/dg10/9g11/bg17/b9g11/bg10/d",
  "9g200/bg17/bg25/dg17/bg12/dg16/ddffdfffffffbg29/bbffbg24/"]

/-- Packed bitset 20 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask20 : Nat := sunMask% [
  "g30/dfffffbfffff9g34/bg17/bg164/dfffffffffdfffffbfffffdg55/dfffffdg260/bg83/dfbfffbg11",
  "/dg17/dg71/dg72/dfffffbg61/dg17/dg22/bg12/dg53/dffffbdffffbdg26/bg55/bg15/bg13/bfffbff",
  "ffffffdg34/bdg11/dg28/bg15/dg11/dffffffffdg17/dg39/bffffb9g34/9g13/bfffbfffffbg50/dfff",
  "ffffffdg46/dffffffffdg160/bg21/bg19/bg33/bfffffbg59/bg53/bg29/bg13/bg66/dg10/bdffbffff",
  "fbg110/dg17/dg142/bg10/dg10/bg35/9g11/dg17/9g44/dfffbfffffbg18/bg24/dfffffdg11/dg11/dg",
  "22/bg22/bg118/bg35/bg17/bg43/bdg11/dg28/bg24/dffdfbfffbfbfffffffffdg12/"]

/-- Packed bitset 21 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask21 : Nat := sunMask% [
  "1f5f511fff001f4f4fffffffdfffef5fdf4f3fff2a9fdf881f4f003f4f4g15/4f229fff88bf6f049f4f009",
  "fff8g15/cfcc3f6f6e7fff223f6f6fbf6f2fffffee7f6f7g13/bfefaa3f7f7fffffa6ffffffff6f76bfffa",
  "affffff3f6faf7f6f233f7f337f6fafffefabffffff1fff011f5f5f1f5ff0dfffccdf5fcf3f7f221f5f0g1",
  "5/5f84ffffffffdf989fff883f7f04ffffff5f5f46ff5f001f5f0fffdfc81f4f68ffff08ffff4f1f4f89df",
  "ffcc7f6fff3f7f3f1fff28ffffff3fcf4fff4f8cffffffffcf88ffff983f6f2e3f7f3b7f6f2a1f4f8f1f4f",
  "0fffcf883f4ff83ffff23f4fff5f4ff4dffffc5f6fffbfeffa1f4ff49f4ffc3f6fffff4ff4ffffffff4ff0",
  "9ffff83f4ff45f4ff01f4ff23f4ff03f6fffffcff81f4fc81fff881f4fcfffff88ffffeeff4fcf3f6faa1f",
  "6f88ff5fb93f4fffffcf8cffffffff4f8f9fff88ff5f9d1f4faa3fffab1fcfc81f4f8fffcf991fcfc01fff",
  "001f4f4f7f6f22dfffdf5f4fffffffff1f4f001fdf113f6f6fff4f84ffffffff4f809ffff83fef2e3f4f00",
  "9f4f02ffffff3fff4fffffbb1fdf591fff001fcf4f1fcf00dfffcc5fef4f3fef323fcf00ffcf003fdf5fff",
  "cf85ffffffffef229fff897fcf54ffffffffdf0a1fcff01fcf2fffcfcc9ffff49fff8cdf4fcf9f6fb4dfff",
  "cedf4fcfffffa6ff6fa69f4ff4bfcfdfff5f95ffffffff4fa49fff8cbf5f9dffffff9f5f979f4fa59f4f8f",
  "ffffffff5f40ffff8fffffdg11/ecff5f4fff7f22ff5f02ff5f02ffdf4fff5f84ffffffff5f02ffff99fff",
  "facff5f20ff5f22ffdf1fff5f0fffdf88ffcf56ffff9fffffffffcf30fffffeffffffffef32ffcf10ffcf1",
  "8ffcf5fffcf94g10/10ffff98ffcff4ffcf10ffcf5fffcf54ffef3fffdf98ffff4f1fff901fff4fffffffd",
  "fffccffff4f3fff22g12/3fffcfffff8cg10/019fff883fff149fffc81ffffaffffff5fff4fffffcc7f4ff",
  "65fff55ffffff7fcff4dfffdc7f4f5f7f6f765f5fd45f4f547f4f5fffcfd4ffffffff4f54ffffff7f4f545",
  "f4f545f4f565f6f565fcf5g127/3f7fff3fff911f7fdf3f7fb3dfffdd5f7fdf3f7fb31f7f915fffd57f7fd",
  "fff7f95ffffffff7f939fff9f3f7f951f7f911f7f933f7fb35f7f9fffffb9ff4f4c1fff681f4fff5f4f08d",
  "fffcfffcf4f3f6faa3f4f4f1f4f083f4f4fff4f9dffffffff5f0adfffdd3f4f8c1fff191f4f0f3f6f2f1ff",
  "fffffcff87f6f625ffff0ffffff3f4f80dfffdf5f4fcfffffff1f4f9f1f4ff0bfff4fff4fc4g12/9fff883",
  "fcf045f4f4e1f4f029f4f00ffcfcfffffff1fff401fff11ffdf4f5f5f11ffffff5f4f4f3f7f331f4f00ff6",
  "f3fff4f4fffff86ffffffff4f029fff883f4f441f6f001f4f031f5f111f5f1fffcf885f4ff11ffff01f6ff",
  "f1f6ff0dffffc5f4fff3f6ff23f4ff0ffffff3f6fffff4ff4ffffffff5ff19ffff93f5fff3f7ff21fcffaf",
  "f6ff01f4fffffeffa3f6f621fffaf1f4f6f1fff23dffffc7f7f6f3f6fa23fcf301f5f203f4g17/4f209fff",
  "a83f4f249fffa8ffffff9fffa8ff4f6fffcfafffffff1fff0f1fff4f1f4f0fdfffcfff4f4f3f6f2f1f4f4f",
  "1f6f0f3f6f4fff4f8fffffffff4f1fffffaf3f4f0f5f5f9f1f4f1f1f4f1f1f4f1fffdf9f3fef62bfffa2bf",
  "6fefff6fa6ffffef7f6fef3fff2f3f7ff33f6f323f6f6fff6faeffffffff6ff6ffffff7f6fe67f6fe67f6f",
  "6e3f6f223f6fffffefaa3f6f6f3fff00bf6f6f1f5f02dfffccdfcfcf3f6faa1f4f043f6f223f5f4fffefa6",
  "ffffffff4f009fff8c3f4f041f4f001fff021f5f201fff8fffcf881f4f68ffffff1f4f4f1f4ff0dfffcd5f",
  "4fffff6f221f4f011f4f003f4f4fff5ff4ffffffff4f009fff88bfcf8c1f4f003f6faf1fff019fcf8fffcf",
  "88"]

/-- Packed bitset 22 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask22 : Nat := sunMask% [
  "1f5f511fff001f4f4fffffffdfffef5f5f4f3fff229fdf881f4f003f4f4g15/4f229fff883f6f041f4f009",
  "fff8g15/cfcc3f6f667fff223f6f6f3f6f2fffffee7f6f7g13/bfefaa3f7f7fffffa6ffffffff6f76bfffa",
  "affffff3f6f2f7f6f233f7f337f6f2fffefabffffff1fff011f5f5f1f5ff0dfffcc5f5f4f3f7f221f5f0g1",
  "5/5f84ffffffffdf989fff883f7f04ffffff5f5f46ff5f001f5f0fffdfc81f4f68ffff08ffff4f1f4f09df",
  "ffcc7f6fff3f7f3f1fff28ffffff3f4f4fff4f8cffffffffcf88ffff983f6f2e3f7f3b7f6f2a1f4f0f1f4f",
  "0fffcf883f4ff03ffff23f4fff5f4ff4dffffc5f6fffbfeffa1f4ff41f4ff43f6fffff4ff4ffffffff4ff0",
  "9ffff83f4ff45f4ff01f4ff23f4ff03f6fffffcff81f4fc81fff881f4fcfffff88ffffee7f4fcf3f6faa1f",
  "6f88ff5fb93f4fffffcf8cffffffff4f8f9fff88ff5f9d1f4faa3fffab1f4fc81f4f8fffcf991f4f401fff",
  "001f4f4f7f6f22dfffdf5f4fffffffff1f4f001f5f113f6f6fff4f84ffffffff4f009ffff83f6f263f4f00",
  "1f4f02ffffff3fff4fffffbb1fdf511fff001fcf4f1fcf00dfffcc5fef4f3fef323fcf00ffcf003fdf5fff",
  "cf85ffffffffef229fff897fcf54ffffffffdf021fcff01fcf2fffcfcc9ffff49fff8cdf4fcf9f6fb4dfff",
  "cedf4fcfffffa6ff6fa69f4ff4bf4fdfff5f95ffffffff4fa49fff8cbf5f95ffffff9f5f979f4fa59f4f8f",
  "ffffffff5f40ffff0fffff5g11/ecff5f4fff7f22ff5f02ff5f02ff5f4fff5f84ffffffff5f02ffff99fff",
  "facff5f20ff5f22ff5f1fff5f0fffdf88ffcf56ffff1fffffffffcf30fffffeffffffffef32ffcf10ffcf1",
  "0ffcf5fffcf94g10/10ffff98ffcff4ffcf10ffcf5fffcf54ffef3fffdf98ffff4f1fff101fff4fffffffd",
  "fffccffff4f3fff22g12/3fff4fffff84g10/019fff883fff149fffc81ffff2ffffff5fff4fffffcc7f4ff",
  "65fff55ffffff7f4ff4dfffdc7f4f5f7f6f765f5f545f4f547f4f5fff4fd4ffffffff4f54ffffff7f4f545",
  "f4f545f4f565f6f565f4f5g127/3f7fff3fff911f7fdf3f7fb3dfffdd5f7fdf3f7fb31f7f915f7fd57f7fd",
  "fff7f95ffffffff7f939fff9f3f7f951f7f911f7f933f7fb35f7f9fffffb9ff4f4c1fff681f4fff5f4f08d",
  "fffcfff4f4f3f6f2a3f4f4f1f4f083f4f4fff4f9dffffffff5f0adfffdd3f4f0c1fff191f4f0f3f6f2f1ff",
  "fffffcff83f6f625ffff0ffffff3f4f00dfffdf5f4f4fffffff1f4f1f1f4ff03fff4fff4fc4g12/9fff883",
  "f4f045f4f461f4f021f4f00ffcfcfffffff1fff401fff11ff5f4f5f5f11ffffff5f4f4f3f7f331f4f00ff6",
  "f3fff4f4fffff86ffffffff4f029fff883f4f441f6f001f4f031f5f111f5f1fffcf881f4ff11ffff01f6ff",
  "f1f6ff0dffffc5f4fff3f6ff23f4ff0ffffff3f6fffff4ff4ffffffff5ff19ffff93f5fff3f7ff21f4ff2f",
  "f6ff01f4fffffeffa3f6f621fff2f1f4f6f1fff23dffffc7f7f6f3f6f223f4f301f5f203f4g17/4f209fff",
  "a83f4f249fffa8ffffff9fffa8ff4f6fffcfafffffff1fff0f1fff4f1f4f0fdfffcfff4f4f3f6f2f1f4f4f",
  "1f6f0f3f6f4fff4f8fffffffff4f1fffffaf3f4f0f5f5f1f1f4f1f1f4f1f1f4f1fffdf9f3f6f623fff223f",
  "6f6fff6f26ffffef7f6f6f3fff2f3f7ff33f6f323f6f6fff6fa6ffffffff6ff6ffffff7f6f667f6f667f6f",
  "663f6f223f6fffffefaa3f6f6f3fff003f6f6f1f5f02dfffccdfcfcf3f6f221f4f043f6f223f5f4fff6fa6",
  "ffffffff4f009fff8c3f4f041f4f001fff021f5f201fff0fffcf881f4f60ffffff1f4f4f1f4ff0dfffcd5f",
  "4fffff6f221f4f011f4f003f4f4fff5ff4ffffffff4f009fff88bfcf8c1f4f003f6f2f1fff019fcf8fffcf",
  "88"]

/-- Packed bitset 23 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask23 : Nat := sunMask% [
  "g11/dg18/dfdfffffffffbfffffdffffdbg45/bg29/bfffffffbg29/bfffffbfffffffffbg35/bg11/bfff",
  "ffbg65/bg12/dg28/bfffffbg303/dg17/dg11/dffdg18/dfffffffdfffbg10/dffdfffffffbfffffffdfd",
  "fffffffffbfffff9ffffdbfffffffffbfffffffffdffdg20/dfbfffffffbfffffffffbfbfffffbg11/bg11",
  "/dg11/bg11/bfdg29/dg11/dfffffdfff9fffffffdg17/dfffdg37/dg17/dg11/dg17/dfffdfdg19/bg41/",
  "bg47/bfffffbfffffbg84/dffffffffdg11/dfffffdg11/dfffffffffbg47/bg35/bg82/dg35/dg18/dg16",
  "1/dg11/bg10/dg10/bg24/dg10/bfffffffdfffbg27/dg11/dg19/bdg10/bfffffffffdg11/dg51/bg101/",
  "bfffffbfffbfffdfffffdfbg19/bfffffffffbfffdfffffffbfffffffffdg11/dg11/dfbfffffffffdg15/",
  "bg11/9g11/dfdfffffffffbg34/dffffffffdfffbfffffffdfffffffff9fdfffffffffbfffffbfffbfffff",
  "ffdg35/bg51/bfffdfffffdfbg11/bg21/dg19/bg11/bg21/dg11/dfbg11/bfffdfbfbfffffbfffbg11/bg",
  "19/bfffffffffbfbfffffffffbg43/bg11/bfffffffffbdffffffffdfbfffffffffdfffffffffbfffffbff",
  "fffbfdfffffffbg12/dffffffffdffdg10/bfffdg11/dfbg15/dfffbfdg11/dfffffffffbfffffbfffffbf",
  "dg29/dffdg10/bfffffffbfdfbfffdfbf"]

/-- Packed bitset 24 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask24 : Nat := sunMask% [
  "g30/dg11/bfffffdfffffbg45/bg83/bg35/bg11/bfffffbg65/bg41/bg327/dg33/dg11/bg10/dg10/bg1",
  "9/bfffffbfffffbfffffffffbg12/dg22/bfffffffbfffffffffbg31/dg67/dfffffdfffdfffffffdg21/d",
  "g55/dg29/dfffdfdg19/bg89/bfffffbfffffbg84/dg20/dg17/dg57/bg35/bg137/dg161/dg11/bg21/bg",
  "35/bg259/bfffffbfffbfffdfffffdg21/bg31/dg23/dfbfffffffffdg27/dg58/dg30/dg229/dg17/dfff",
  "bfffffbg35/bg11/bg65/bfffffffffbdg10/bg19/bfffffbfffffbfffffffffbg12/dg22/bg17/bg15/df",
  "ffffdg21/bg57/bfffffffbfdfbfffdfff"]

/-- Packed bitset 25 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask25 : Nat := sunMask% [
  "g674/dg41/dg80/dg140/dfffffdg11/dg17/dg89/dfffffdg206/dg20/dg17/dg797/dg23/dg11/dg86/d",
  "g260/dg17/dg200/dg26/dg11/dg119/dfff"]

/-- Packed bitset 26 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask26 : Nat := sunMask% [
  "g53/dg635/dg83/dg20/dffdg128/dg11/dg17/dg77/dg11/dg17/dfffffdg206/dg20/dg17/dg176/dg62",
  "0/dg23/dg11/dg335/dg11/dg17/dg200/dg11/dg50/dg65/dffdg20/dfffffdfff"]

/-- Packed bitset 27 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask27 : Nat := sunMask% [
  "g53/dg263/dg455/dg23/dg140/dg17/dg89/dg17/dfffffdg206/dffffffffdg11/dg17/dg452/dg344/d",
  "g23/dg107/dg11/dg11/dg119/dfffffdg101/dg17/dg143/dg56/dffffffffdffdg26/dg23/dg65/dffdg",
  "26/dfff"]

/-- Packed bitset 28 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask28 : Nat := sunMask% [
  "g52/bdg34/bdg148/bg41/bg35/bdg10/bdg16/bdg52/bg33/dfbffffffdffffbg21/dfffffdfbg15/dfff",
  "fffffdg59/dffdffdffffffffdfffffdffdffffffffdg77/dg41/dg56/dg23/dfffffdg134/dfffffdg11/",
  "dg17/dffffffffdg29/dg32/dffdg14/dfffffdg152/dg53/dfffffdffdg11/dfffffdffdffffffffdg146",
  "/dg53/dg11/dg190/bg47/bdg28/bg41/bg11/bg21/dfbfffffffffdg11/dg193/bg21/dg11/dg11/dg11/",
  "dg32/dg59/dg119/dg23/dg64/bg21/dg13/bfffffffffdg17/dfbg53/bg53/bg11/bg41/bg35/bdffffff",
  "ffdffdg14/dfbdffffffffdfbg24/dg16/bg35/bfffffffffdfbdg26/dfbf"]

/-- Packed bitset 29 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask29 : Nat := sunMask% [
  "g443/dg26/dfffffdg197/dg41/dg80/dfffffdg134/dfffffdg11/dg17/dg89/dfffffdg206/dfffffdg1",
  "4/dfffffdg11/dg557/dg239/dg23/dg104/dg119/dg110/dg23/dg17/dg227/dg11/dg119/dfff"]

/-- Packed bitset 30 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask30 : Nat := sunMask% [
  "g53/dg184/bg78/dg29/dg95/dg119/dg23/dg185/dg23/dfffffdg209/dg263/dfffffdg23/dg460/bg29",
  "/bg53/bg239/bg150/dg119/dg124/bg83/bg65/bg119/bg89/bg29/bf"]

/-- Packed bitset 31 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask31 : Nat := sunMask% [
  "g53/dg263/dg29/dg425/dg23/dg140/dg17/dg26/dg29/dg32/dffdg14/dfffffdg152/dg53/dffffffff",
  "dg11/dffffffffdffffffffdg452/dg104/dg11/dg11/dg215/dg23/dg44/dg290/dg23/dg17/dg209/dg1",
  "7/dg11/dg26/dg62/dffdg26/dfff"]

/-- Packed bitset 32 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask32 : Nat := sunMask% [
  "g53/dg263/dg11/dg17/dg155/dg65/dg17/dg185/dg23/dg185/dg65/dg173/dg53/dg29/dg461/dg413/",
  "dg599/dg65/dg30/"]

/-- Packed bitset 33 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask33 : Nat := sunMask% [
  "9ffff9g18/dfffffdfdfffbfffff9g31/dffbfffffbbfffffbfdffbg20/dfffbg17/bg59/bg11/bg10/bg3",
  "6/9fdffbffffffdfffffbffffbdg31/dff9bffffbbg13/dfffffdff9dfdg249/dffffbg36/dg40/bfffffd",
  "fffffbffffffdfffffdg11/9ffff9g18/dfffffffdfffffffff9g31/dff9bffffbbfffffbffffbfffffbg1",
  "8/bg17/9fdfffdfffffdfffffbfffffbg55/dfffdfffffffdfffffdfff9g17/9fffffdg49/dfffbfffffbf",
  "dg11/dfffdfdfffdfdg14/bg26/dffffffffbg32/dffbfffffbg11/bffdfffffdfffffdfffffdg23/dffbg",
  "17/bg35/9fffffbffdffdffffffffdfffffdffdffffffffdg32/dffffffbffffbg35/9bffffbbffffdbfff",
  "fbfffffbffffffdg31/dfffdfffffffdg41/dg14/dffdfffffdfffdfffffdfdg147/bffffbdffffddfffff",
  "bffffbdg52/bfffffbffffffdg52/bg53/bg29/bg12/bffffbdg53/bffffbbfdffdffffffffdffbfffffbg",
  "12/bg31/dfffbfffffbg31/dfffbfffffbg13/dg17/dffffffffdg12/dfffffdffffdg56/dg11/dg21/bff",
  "ffbg18/dffffdffffffbffffbg32/dff9bffffbbfdffdg12/dffff9ffdfffffdg21/bg13/dfffbfffffbg4",
  "1/bfdfffffdfffffdfffffdfffffdfffffdfffbg41/bg64/bg30/dg11/dg10/bg35/9g11/dfffffbffffff",
  "dg17/dffffdg12/bfdffbffffffdfdffffffffb9g43/dffdbfdffbffffffdffff9dfdfffffffff"]

/-- Packed bitset 34 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask34 : Nat := sunMask% [
  "9g29/dfdfffbfffffbg31/dg45/bg17/bg131/dfffffbg71/dg371/9g31/dfffffffffbg31/dg45/bg29/d",
  "fffffbfffffbg55/dg17/dfffdg17/dg55/dg11/dg11/dfffffdfffdfdg227/dg17/dg39/bg191/dg389/b",
  "g175/dg23/dg17/dg21/dg67/dg33/bg85/dg23/dfffffdg21/bg13/dfffffffffbg55/dg17/dfffbg41/b",
  "g215/bfdg11/dfffffffffbg43/dg23/dfffffffff"]

/-- Packed bitset 35 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask35 : Nat := sunMask% [
  "g32/dg41/dg242/dg29/dg341/dg62/dg41/dffdg140/dg17/dg107/dfffffdg206/dffffffffdg11/dfff",
  "fffffdffffffffdg80/dg11/dg704/dg23/dg17/dg275/dg65/dg17/dg263/dg65/dffdg17/dg12/"]

/-- Packed bitset 36 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask36 : Nat := sunMask% [
  "9ffffbg18/dfffffdfffffbfffffbg34/bg17/bg24/bg139/dfffffffffdfffffbg61/dfffffdfffdfdg25",
  "4/bg89/bffffffdfffffdg11/9ffffbg36/bg34/bg17/bfffffbg38/dfffdfffffdfffffbfffffbg55/dff",
  "fdfffffffdfffffdg27/dg73/dfffdfdfffdfdg14/bg26/dg44/bg17/bffffffffdfffffdg29/dg20/bg35",
  "/bg20/dg17/dg39/bffffbg53/bg12/dg43/dg65/dg302/bg53/bg29/bg95/bfffffbg110/dg17/dg27/dg",
  "61/dg11/dg45/dg16/bg35/bffffffffdg15/dffffbffdfffffdg35/dfffbfffffbg61/dfffffdfffffdff",
  "fbg41/bg107/dg10/bg35/bg17/bg44/dg21/bg43/dfffffdffbg11/bffdfffffffff"]

/-- Packed bitset 37 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask37 : Nat := sunMask% [
  "bg29/dfffffbfffffbg34/bfffffbbg53/bg205/dfffffdg254/bg77/bg36/bffffbg26/dfffffffffbg35",
  "/bffffbbg53/9g11/dfffffbfffffbg55/dfffdfffffffdfffffdg81/bfffffbg17/dfdfffdfdg41/dg71/",
  "dfffffdfffffdg44/bg35/bfffffbg14/dg17/dg81/bffffbbg23/dg496/bg72/bffffbbg16/bfffffbg12",
  "/bg31/dfffbg41/bg19/dg17/dg164/bg35/bfffffbg18/dg49/dg51/bg13/dg17/dg45/bg95/dg11/dg10",
  "/bg35/bg24/dg37/dg20/bbg43/dg15/dffffbdfdfffffffff"]

/-- Packed bitset 38 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask38 : Nat := sunMask% [
  "bf7g27/dfdfffbffffeg12/bg19/7fffffffffbf7fffff7g26/cfffffeg14/7g33/bg28/effffffbf7g11/",
  "7g35/5ffcffffffff5ffffffffeg32/dffdfffffefffffdg14/dffcff5g129/bffffeg12/dfdffcffffffd",
  "g10/eg12/bg23/bffffeffdffdfffffedfdffeffdffcffffffffdffdff7ffeg26/5ffffffffeff7g38/eff",
  "7g23/5fffffdffdbffffeg14/7g11/7g21/bg22/dbfffffbfffffbffffedffffeg18/bg17/dg11/dfffffb",
  "g17/bg43/dfff9fffffffdfffffdfffbffffeg12/df7ffcg17/eg12/bg19/7fffbffffeff5ffdg12/9f5ff",
  "fdf5g11/7g41/7g29/5g17/7g11/dfffff5fffffdffdfffffeg17/cg17/eg35/dfffffeffdffffffffeffd",
  "ffffffffdffffffffdffeg36/bffffeg12/bg22/dbffffebffffdbffffeg12/dg10/cff7ffeg14/dffefff",
  "fffff7g41/5g11/5ffffffffedfdfffff7ffeg168/bg41/bfffffbffffdffffffdfffffbg19/7g15/df5ff",
  "effffffffdg11/7g41/5fffbfffffdfdg20/efffffeg48/bg23/bfffffbg10/efffffebg22/eg26/5fffbf",
  "ffffff7g29/5fffbffffebfdfffff7fffffdfffbfffffff7fffffdffeff7g20/cg12/bffffeg12/bg23/bf",
  "ffffbf7fffbf7ffeffffffff7ffeg48/bffffeg12/bg28/ebfffffbffffeffffff9g49/5g11/7g29/5g23/",
  "dg11/5fffffdg23/7ffeffffffff7g11/7fffffffffbg19/7g11/7g14/ebf7ffeg30/dfdfffffffffdfdff",
  "ffffffeg32/5ffffffffeffdfffff7fffffffffdf5fffdg10/eg20/5ffcg17/eff7fffffffffbg29/bfdff",
  "dbf7ffeffffffbg17/"]

/-- Packed bitset 39 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask39 : Nat := sunMask% [
  "g32/dg230/dg53/dg29/dg449/dg140/dg17/dg26/dg62/dffdg14/dfffffdg152/dg53/dffffffffdg11/",
  "dffffffffdffffffffdg452/dg50/dg11/dg65/dg215/dg23/dg17/dg26/dg248/dg41/dg23/dg161/dg11",
  "/dg53/dg53/dffdg62/dffdg30/"]

/-- Packed bitset 40 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask40 : Nat := sunMask% [
  "g263/dg53/dg11/dg17/dg155/dg65/dg17/dg209/dg425/dg53/dg29/dg461/dg1013/dg65/dg30/"]

/-- Packed bitset 41 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask41 : Nat := sunMask% [
  "bg29/dfffffbg47/bg40/eg84/bg61/dffffffffeg32/dffffffffeg20/dffeffdg254/eg26/dffffffffe",
  "g41/eg32/dfffbffffeg72/bfffffbfffffbg47/dg11/dfffffbg61/dfffdfffffffdg87/bg23/dfdfffdf",
  "dg83/dg29/dfffffdfffffdg26/eg17/eg41/eg32/dg81/bffffebg23/dg16/eg17/eg50/dg23/dg281/df",
  "feffffffffdg57/bfffffffdg26/eg95/eg50/dfffbg37/dfffbfffffbg31/dg26/eg17/eg65/eg48/bfff",
  "feg41/ebfffffbg11/dg49/dg41/dg23/dg17/dg104/efffffeg30/dg11/dg10/eg41/eg18/dfffffdg31/",
  "dffeg17/eg42/bfdg33/"]

/-- Packed bitset 42 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask42 : Nat := sunMask% [
  "g41/eg77/efffffeg86/7g47/5ffeffffffff5g41/dffffffffeg26/5g251/7ffeg26/dffffffffeg41/eg",
  "26/7fffffdffffffffeg14/7g80/eg116/dg95/7g29/dfffff5g11/7g71/7g29/dfffff5fffffdg26/eg17",
  "/eg41/effdg32/eg122/7ffeg17/eg50/5g23/dffffffffeg272/5ffeffffffffdg53/5g11/dg20/efffff",
  "eg95/eg50/dg41/dffffffffeffdg29/dffeff7g38/eg44/7fffff7g14/eg53/eg41/eg68/5g41/5g23/dg",
  "11/5g29/7ffeg50/7g11/7g14/efffffeg44/dg41/dg11/dg17/dg35/5ffeg17/eg44/dfffff7g27/"]

/-- Packed bitset 43 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask43 : Nat := sunMask% [
  "ffffffddffddffffffd9ff9f99ff9fdfffddbdfffdddffdd99ff99f9fff999ff99bbffbbf9ff9999ff999b",
  "fff9d9fff9d9ff99bbffbbffffff99fff9999bf99999f9ffffff9d9d9f999fbdffffffbd99b9ddddddd999",
  "9ffd9d9fd9f9b9bbbfbb99f999999df99b9ffddddddd99db99bbbfbbffffff9b99f9ddddff999999ffffff",
  "999d9ff9f99ddffdddg12/999d99f99f99d9fb99fbbbbbffffffd99d99bbbbfbdddfddd9df99bbbfbbffff",
  "ffb9f9f9999fb9dddfddffffffd99f9f999ffdffffffbd9fbddddfddbbbfbbfb9f9999ff99bfbfbff9ff99",
  "999f999b9ff9d99f9dbbffbfbbbfbbffffff9d9ff9g120/99fbf999f9d9ffffffbbffff99f9dddffddfbff",
  "9f9g13/9f9f9f9f9dffbfbfb99f9d999fdd99bf9f9fbfbfb99ffd9fbfffbffffff99f9f9fdfffdfdfdddff",
  "fffffddfdffdddddfffffffdfdfdfddddffdddddfffffffdfdddfffffffdfdddfdfdddffddfdfdfdddg19/",
  "dddffbb99b99b9999ffffff9b9d9f9f99dddfffddbfdfb9dffddd9f9f9bffffff9fff9dbbbbfb9bffbb9ff",
  "d9fbfbbfbdf9999bbdbd9bfffbbffffff9b9ffbffffff999b99ffffff999f9f99bb9ddfdfddfd9bb9dddfd",
  "d99bb99fb9b9999fb99bbbfbb99fb99b9df99dfdffdd99f9999db99bfbfbbfffffff99bfff99fb9f99f99f",
  "ffffff99fbff99fbdffffddfd9fb9fddfddf99f99f9bf99f9ffb9fbbfbbffffb9f99f99fb9ff9f9ff99f9f",
  "f9ffbbfbffffffffd9ff999f9b999f9d9ffffff99dd9f99f99fdffdfdbdf9b9ddddfd99d999f9dd9999f9d",
  "bbbfbbbddfddd99dd999bf9f9dffddd99df9fbbffbbffffff9fddf999f9bf99f999ffffff99fdbfffffffd",
  "ffdddbdf9b9ddfddd9ffb99f9ff9999f9f9bbfbbb99f99999fd999bf9f9d9f99999fb99bbffbbfffffff9f",
  "9f99999bd999b9dg13/9f99ddfddddbd99bdddddddd999fff9999d9ff99dffffff99f99d999d9f9bf9fdd9",
  "999d99db9dbbbfffffffff9999fd9999bb999999g12/99999ddfddddbdf9bfdfdddf999999f99999bbfbbb",
  "bbbbbbd9fff9bbfd99df9df9db999999db9bg12/99f9f9f999bbfbbbfbfffffffbddfffd999dffdffdfd99",
  "f9fdfdddffffffff9999f9ffb9fbbbfbfdfb9bffdfddff99fbfdfdddfbfbfffbbfbbg12/bbbbbbbbbbbbff",
  "ffffbbbfffbbbbbfffffffffbbbbg13/bbbbbbbfbbbbfbfbbbbfbbbbbbfbbfffffffffbbbffffffbbbfbbg",
  "12/9999f999f9f9ffffffbbffff9999dddfddddbf9df9dddddd9b99d9fd99d999f9d9bbbbfb99f9d9999dd",
  "9bbbbffdddddd99dbd9bbbffbffffffbbfbfbff99bfdf999fffffffdf9d9fdf99ffdfdddfff99bffffddfd",
  "f999fff999fdff99fffbbbfdff99g13/df999fdfdb9fffffbfffffffdf99ff9dbdff9d9df9ffffff9d9dff",
  "9d9dffffffffbd9dfbddddfd9dddf9fd9df99dfdf9bfbffbffffff9f9dfdbfbffbffbffbffffffbfbffbg1",
  "2/dbf9b9dffdfdffffffd9ff9fd9f99ddfffddfdf9b9ddfdfdd9f999f9fbf9fffffffbfbbbd9f999f9fd99",
  "dff9f9dff999d9fb99fbffbbffffffd9fbfd9999bdg12/dddddffbbfbfffddddbdf9bdddddffff9d9dffff",
  "fff9f99dffffff99f9fd999d9d9b99fddb999dbbfbbfbbbfbfffffff9999ffbbbbbbbbbbbbg12/bbbbffff",
  "ffffbfbbbbffffffbbbbbbffbbbffffffffbbbbbffffffbbbfbffbbbfbffbbbfbbfbbfbbbfbbffffffbbbb",
  "fbbbffbbf99d9bfffffff99d9f999dbfdfdddfbd9dbbdddddf99df9bfddddf9ffd9bbbbffb9bfddb999d9b",
  "ffffffd99d9bg18/9b9ffbd999f999999fffffff9b9dbf99999ddfddddffffffddddddb99999f9999bfbf9",
  "f9bbbbbb9ff999ffffff9b9df9f99999fddfdfbbbfbbffffffbf9df9"]

/-- Packed bitset 44 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask44 : Nat := sunMask% [
  "g30/dffffdffffffdg16/9ffffffbffffbfffff99g16/9fffff9g157/99fffffffffdg18/dfffff9fffffb",
  "g16/dfbg11/dffffddfffbbg10/bdg245/dfffdg18/bfffffdg10/bg13/9fffffbfffffbfffb9bfff999g1",
  "1/bfffbf9fff9fbg21/dg20/dg16/dfffffdg15/dg13/dffffffdg57/dg10/dg11/ddg16/dg26/dffdffdg",
  "15/dfdg22/d9fffffbg11/bffbffffffddfffdfffff99fffffffbffb9ffffdbddg11/dffdfddffbbffffbf",
  "ffffffd9ffff9fffbg13/99fffffbg11/bffbfddg10/9fffbfbfffffbfffbfffffbff9fffffdffffffffbf",
  "ffffffbg12/bffffbfff9g14/dfff9fffffdffffdffffffffdffddffffdfffffd9bfffffffffbdffffdfbd",
  "g14/dffdfffbbfffbffffff9fdffffbg33/dg11/dfffffdfbfff99ffffdbbfffbdbfffbbbg11/bfff9ffff",
  "f9bbfffbg13/dfffdg24/dfdg15/ddfffff9ffffdffffdfffffffbfffffbbg17/dg15/dfdffff9g30/dg11",
  "/dg10/9fffdfbg15/dfbffffffdg10/bfffbg19/9fffbg13/bffffff9fffffdg10/dfffdg11/9fbfffdg11",
  "/bffdg14/dfffffffbfffbg13/bfffbg13/bbfffbfbg11/bffbg13/bffffbbffffbffffbbbfffbbg23/bbg",
  "156/dfffdfffffdfdg65/dg15/dfdg27/9g16/bdffffddffffdffffff9ffffdfffffbg23/bg11/bg13/bff",
  "fdg13/bffffdfffffdg10/bdffffdfffffffbfffdg12/dbfffbg23/9fffffbffffffdffffffdg17/ddffff",
  "fbfffffdg10/ddg34/d9fffffdfffffdg21/bd9g27/bfbg51/bfbg33/bfbg23/9fffbfdfffffdg11/dg15/",
  "bfffffbfbffbffffffbfdg11/bffbg20/9g123/"]

/-- Packed bitset 45 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask45 : Nat := sunMask% [
  "g66/bffffbfffffbg17/bfffffbg157/ddg28/dfffffdg36/dg22/dg285/bg19/bfffffbfffbfbfffffbg2",
  "1/bg186/dg90/d9fffffbg22/dfffdg14/bffffffffdfdg12/dffffdg17/dfffff9fffbg13/99g22/dg17/",
  "bfffffbfffffffffbff9fffffdffffffffbg25/bfff9g18/bg23/dffffdfffffffbg10/dffffdg29/bg13/",
  "bg45/dfffffdg13/bfffbfbfffbg13/bfffbfffff9g19/dfffdg26/dg15/dffffffdg65/9g53/dfffffbg1",
  "7/bffffffdg52/bg41/bg45/bg31/bbg20/bg19/bffffbffffbbffffbg324/dffffdg73/bg39/bfffffdg2",
  "5/bfffbg23/9g37/dffffffbfffffdg10/dg48/dg22/dg195/bg23/bg144/"]

/-- Packed bitset 46 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask46 : Nat := sunMask% [
  "g42/dg23/bffffbfffffbg17/bg163/99g34/9fffffbg41/bg10/bdg299/bfffffbfffffbfffbfbg17/bff",
  "fbg192/dg90/dffffffbg11/bfffffffffddg18/bg23/dffffddg16/d9ffff9fffbg13/99fffffbg11/bff",
  "ffdg11/9g11/bfffbfffffbg17/bg20/bffffbfff9g14/dfffbg10/dg11/ddffffdfffffffbg15/dg25/bf",
  "ffbffffff9fdffffbg33/dg11/dfffffdfbg10/bbg23/bfffbfffff9g19/dfffdg26/dg15/dffffffdg42/",
  "dg15/dfdffff9g30/dg22/9g30/dg52/bg12/dg10/dg17/bg45/bg31/bbfffbfbg14/bg19/bffffbg36/bg",
  "156/dg77/dg63/dg82/dg13/bg21/bfffffdfffffffbg17/bfffbg23/9fffffbffffffdffffffdg17/dfff",
  "fffbfffffdg10/dg42/dfffffdg21/bddg27/bfbg188/bg144/"]

/-- Packed bitset 47 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask47 : Nat := sunMask% [
  "g66/bffffbfffffbg17/bg528/bg36/bfffffbfffbbbfffbfbg184/dg23/dg91/bfffffbg22/dg29/ddg16",
  "/dg17/dfffff9fffbg14/9g20/bfddg22/bfffffffffbff9g14/bg48/9fffffdg17/dg11/dbg10/dg29/bg",
  "76/bg11/bg23/bfffffbg19/dg28/dfdg15/ddfffffbffffdg18/bbg40/9g42/dg10/9fffffbg17/bfffff",
  "fdg52/bg39/bg17/bg43/bfffbg18/bfbg14/bg13/bfffffbffffbffffbg30/bg157/dfffdg216/bg39/bg",
  "13/bg17/bfffbg23/bg37/ddg11/dg10/ddg70/dg144/9fffffdg17/dg23/bffbffffffffdg11/bffbg144",
  "/"]

/-- Packed bitset 48 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask48 : Nat := sunMask% [
  "g59/dffffffbffffbfffffbbg16/9g164/bg59/bg21/bg11/bg250/dg18/bfffffdg40/bfffff9dg16/bg2",
  "9/dg20/dg38/dg20/dg57/dg23/dg65/dg31/bg11/bffbffffffdffffdfffffbdg11/bfffffffdg14/dfff",
  "ffbg23/bg14/9fffffbg14/bffdg32/bff9g14/bg48/9fffffdg17/dg11/dg41/bg11/9g40/dg11/dfffff",
  "dfffff9fffffdfffffbffffffbg16/9fffff9bg22/dg26/dg32/dg14/bg71/dg11/dg14/dg26/dg14/bg44",
  "/9fffffdg14/dg11/9fffffdg14/dg14/dg44/bfffbfbg11/bffbg24/bg11/bg23/bg161/dg89/dg29/dg1",
  "00/dg35/bfffffdg11/dg17/bg23/9g38/dfffffbfffffdg11/dg35/bfffffdg27/bg220/bg144/"]

/-- Packed bitset 49 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask49 : Nat := sunMask% [
  "g18/ddfffffdffffdfffffbfffffdg12/dfff9ffffffbffffbfffffbbg12/dfffbg11/bg13/ddg16/d9fff",
  "fdfffdg13/ddg10/dfffffffffdfbbffbfbfffdfbbfffffdffffddffff9dffffbbg10/b9g21/999fffffff",
  "ffdg30/bg17/bbffffbbfffffffffdddffffbbg10/9g245/dfff9g18/9dfffddfffffbg18/9fffbfffffff",
  "bfffbfbfff9bbfffffbfff9fbfffbg25/dfffdg13/dfffffddffdg13/dg21/dg11/dffffffffdffdfdg23/",
  "dffffffdff9g12/9f9fff9fffffdfffffbffffbg18/9ffffdbfbffffffffbbg13/bffbbfdff9fffffbffff",
  "ffff9g21/99ffff9fffffdfdfffffbfffffdg10/bffff9g11/bbffffbbffffffdffffb9fff99dg16/99fff",
  "fddffbg13/99fffffbg11/bffbfddg10/9fffbfffffffbfffbfffffbfbbg10/bfffbfffffffbbg10/d9fff",
  "fffffbg12/99dfff9dffffdffffdfffffbdddg10/dfffd9bg15/dfbfffffffff9ffffff99dffffbfffbfff",
  "fffffdffffdg39/bddg11/9fff99ffffdbbfffbffffffbbfffffffffbf9fffbfdfff9fbfffbfffffff9fff",
  "ffddffdg19/dffffdfdffdffffffdddg14/ddffffdfffffffbfffffbfffffbfffdffffffd9dffffbg11/9d",
  "ffffddg22/d9ffdffdffdffffffffdg10/9fff9fbfffffbfffbfbfff9fbffffff9ff9ffdffffbdffbg13/9",
  "g142/bbbfffbfbg11/bffbg13/bfffbbbffffbfbfffffffffbbg15/bfffffffbbg16/ddffbg13/bfffffd9",
  "ffdg11/bg13/dfff9fffffffbbffbfbfff9ffbffffbbffffddffffddffdffbffbg30/dfffffdfffffdfdg2",
  "7/dg31/dfffdfdg17/dffffdg16/ddffffdddg16/ddg10/dffffdg64/dg13/9ffffddfffddg10/bddg11/9",
  "fff9g11/bfbfff9fbfffffffff9fffffff9fff9fbfffbfffffff9fffffddg16/ddfffffbfffffdffdbffff",
  "ffddg16/bg10/bbfffdfbbffffb9ffdffdfffbffffffbbg10/99g27/bfbg41/bfffffffffbfbffffbbffbf",
  "fbfffbbfffffffffbfffffffbbg44/bg35/bg17/bg25/ddg15/bb9fffffffffdfdffdffffffdddg14/bfbf",
  "ffdbbbffbg14/dffdf99ffbfddffffbbffbffffffff9fff"]

/-- Packed bitset 50 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask50 : Nat := sunMask% [
  "g42/dg28/bfffffbg17/bg163/99g40/bg35/ddffffbg11/dg245/dfffdg49/9g15/bfbg15/dfbfffbg29/",
  "dg83/dg54/bg41/bg31/dg17/dg22/dffffbg13/bg53/9ffffddg16/d9ffffdfffbg13/99g17/bffbg13/9",
  "g11/bfffbfffffbg17/bg20/bffffffffbg13/9dfffbg10/dg19/dfffffbg15/dg20/dffffbg12/dg44/bd",
  "g12/bg10/bbg27/bfffff9fbg48/dfffffffffdg46/dffffffffdg53/dffdg19/9g21/dffffffffdffdfff",
  "ffffbg17/dg143/bbfffbg13/bffbg24/bg28/bfffffffbg17/dg17/bg21/bg13/dg11/bbffbg25/ddffdg",
  "116/dg17/dg128/dg13/9g21/bg13/9g15/bfbfff9g11/dfffffffdfff9g13/dfffffdg30/dg28/bg10/bb",
  "g12/dfffffdg22/d9g218/bg144/"]

/-- Packed bitset 51 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask51 : Nat := sunMask% [
  "g30/dfffffbg40/bg17/bg44/bg95/bg23/dg65/bg10/ddfffffbg260/bg18/bfffffdfffffbg52/bfffff",
  "bg168/9fffffdfffffbg61/dg17/dg27/9fffffdfdg59/dffffddg17/9ffffdfffbg35/bg13/dg21/bg17/",
  "bffffffffbg11/bg23/dg34/dg33/bfffffffddg17/dffffdg39/bg49/dfffbfdfffbfffffbg44/dg65/dg",
  "22/dg30/dg22/dg36/dfffffdg165/bg16/bg53/bffffffffbg16/dfffbg35/bg13/dg30/bffffdfffffdd",
  "fffffbffbg44/dg65/dg17/dffffdg22/dg119/dfffffdg10/bg13/dg21/bg11/bg11/bfffffbg13/dg30/",
  "dfffbg49/9g17/bg11/9g200/bg17/bg25/dg18/dg65/dffffddffbg11/bg12/"]

/-- Packed bitset 52 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask52 : Nat := sunMask% [
  "g18/dg11/dg28/9ffffffbg10/bg17/bg162/bfbg344/dg18/bfffffdg46/dg11/dg35/dg20/dg38/dg20/",
  "dffdg54/dg35/dg77/bfffff9g13/bg21/dg11/bg25/dg17/bffffffffbg14/9fffffbg11/bffbg17/bg17",
  "/bg17/bg20/bg21/dfdfff9fffffdg29/dg37/dg62/bg17/9fffffdg23/bfffffbfffffbg23/dg26/dg32/",
  "dg23/dffffffffdg47/bfffffdg26/dg17/dffffffffdffdg11/bg156/bfbfffffbg11/bffbg17/bffffff",
  "bfbg77/dg14/bg17/9ffffffffbffffffff9g20/dg39/dfffffdfffffdfdg59/dfffffdg45/dg35/dg64/d",
  "g18/dfffffdg10/bg17/9g17/9g23/bg38/dfffffbfffffdg53/dg29/bg27/bfbg89/bg98/bg144/"]

/-- Packed bitset 53 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask53 : Nat := sunMask% [
  "g18/dg11/dfffffbg22/bg17/bg17/bg44/9g47/bg23/dfffffdfffffbg11/bg21/bfbg83/bg279/dfffff",
  "dfffffbg169/dg51/9fffffdfffffdfffffbffffbg18/dfffffbg29/bffffbg42/dg35/dg35/9fdg17/bff",
  "fffdffbg53/bg17/bg17/bffffffffbg11/bg99/bg64/bg36/bg10/bfffffbfffffbfffffbg44/dg65/dg5",
  "3/dg59/dfffffdg159/bg47/bfbfffffffffbg25/bg17/dffbg35/bg17/bffffffffbg17/bg11/dfffffbf",
  "fbg30/dg11/dfdg27/dg35/dfdg39/dfffffdg35/dg83/dg16/bg17/bg17/bg11/bg11/bfffffbg14/dg17",
  "/dg11/dfffbg49/9fffffffffbfffffffbg212/bg17/bg26/dg83/dfffffdfffffdg21/"]

/-- Packed bitset 54 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask54 : Nat := sunMask% [
  "g59/bffffffbffffbfffffbg11/bfffffbg23/bg138/bfbg29/bffffffffbfffffbg14/bffffffbfbg11/b",
  "bg11/bffbfbg249/bg14/bfffffdffffffffbg23/bfffffffbbffbfbdffffffffbfbfffbfbg18/9ffbg53/",
  "dg29/dffffddg41/dffffffffdfffffdg23/dg29/dffdg11/dg20/dg23/bfbfffdfbbg10/bbfbdfdfff9fb",
  "ffffffbfbdffbffffffff9ffbffffdg18/bfbg20/dffbg14/bg20/bffdfffffbg14/bg11/bff9g14/bg27/",
  "9g17/dff9ffbffdffdg14/9ffbfffffdffdff9ffffffffdg20/dffffffffbg11/9ffffffffbg14/dffdfff",
  "fffffdffdfffffbfbffffffbg10/bfffbfbfffffbfffffffffdfffff9fffff9fbfffbfbbg19/ddg23/bfff",
  "fddffffbg11/bffffff9g22/bffffff9g56/bfffffdfdg11/dfff9ffdfffffdfffffffbbffffbfffffffff",
  "dffffdg27/dg10/bg20/bg32/bg17/bg45/bfbfffffbg12/bfbbg10/bbfbg15/bfbfffffbbfbffbg30/bg1",
  "9/d9fffff9fbg14/dfffffddg23/9fbfffdfbffbffbfffbfbff9ffffffbffffddg23/bfbfff9fffffdffff",
  "ffffdffdffdfdbffdfddg14/dff9fffffdg14/dff9g16/d9fffffbg14/dffbfffffdfffffdg14/9f9g15/d",
  "fffff9ffdg13/bffbffbffffffffbffffffffbffbffbg65/bg35/bg23/bg36/dfddffffbfffffddfffffff",
  "fdfdfffffbdg11/9g16/bfffffddffffbffffffbffbg11/9ffbg131/dfbffffffff9fffff9fffffddg10/d",
  "g18/dffffbffbfffdffffddg10/9dfbg23/bg120/"]

/-- Packed bitset 55 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask55 : Nat := sunMask% [
  "g66/bg10/bg17/bg162/bfbg29/bg29/bg21/bg281/bg47/bffffbg17/bg162/dfffffdg23/dg91/bfffff",
  "bg14/bffdfffffbffffffffbg20/dg20/bg20/dg17/bg20/bffdfffffbg26/bff9g14/bg48/9fffffdg17/",
  "9g11/dg11/dg29/bg35/dg40/bg35/bfffffbg20/dg47/bg29/bg83/dg41/dg92/bg17/bg66/bfbg14/bg2",
  "4/bg35/bg281/bg23/bg46/bg65/bg35/bg23/bg38/dg11/dg11/dg215/9fffffdfffffdg11/dg23/bg11/",
  "dg11/bffbg144/"]

/-- Packed bitset 56 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask56 : Nat := sunMask% [
  "g66/bg10/bg17/bg162/bfbg59/bg21/bg11/bg451/dg51/dfffffdg89/dg25/bg17/bffbffdg14/bg20/d",
  "g20/bg20/dffbg14/bg20/bffdg32/bff9g14/bg48/9fffffdg29/dg11/dg29/bg11/9g46/bg17/bg35/bf",
  "ffffbbg19/dg29/dg47/bg71/dg11/dg41/dg38/bg20/bg32/bg17/bg47/bg18/bfbg11/bffbg17/bfffff",
  "fbfbg33/bg19/dg23/dfffffdg26/bffffffffbffffffffbff9g11/dg45/dfffffdfffffdfdg59/dg21/dg",
  "29/9g64/bfffffbg65/bg35/bg23/bg38/dfffffbfffffdg11/dg35/bfffffdg27/bg145/dfffff9fffffd",
  "g11/dg35/dg11/bffbg144/"]

/-- Packed bitset 57 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask57 : Nat := sunMask% [
  "g66/bg10/bg17/bg23/bg138/bfbg38/bfffffbg14/bg21/bg16/bg498/dfffffdg53/dg61/bg23/dg14/b",
  "g20/dg41/dg17/bg20/bffdg32/bg17/bg48/dfffffdg29/dg11/dg29/bg58/bg17/bfffffbg29/bfffffb",
  "bg19/dg77/bg71/dg11/dg20/bg113/bg17/bg83/bg17/bfffffbbfbg33/bg322/bg29/bg65/bg35/bg23/",
  "bg36/dfdg21/dfdg41/dg164/bffffffffdfffffdg17/dg23/bg11/dg11/dffbg23/bg120/"]

/-- Packed bitset 58 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask58 : Nat := sunMask% [
  "g66/bg10/bg11/bfffffbg23/bg138/bfbg59/bg33/bg446/dffffddg56/dg53/dffdg11/dg46/bg38/bg6",
  "2/dg17/bg20/bg35/bg17/bg45/dffdffffffffdg23/dffdffdffffffffdg20/dffffffffbg11/bg46/bg1",
  "7/bfffffbg29/bfffffbbg19/ddg34/bg18/dg22/bffffffdg64/dg24/dfffffffbbg14/dffffdg38/bg53",
  "/bg17/bg80/bg27/bfbg33/bg19/ddfffffffbg14/dfffffddg23/dfbfffdfbg11/bffbg12/dg25/bg146/",
  "dg38/bg23/bfffffbg65/bg35/bg23/bg36/dfddg11/dg52/ddg163/bg21/dg29/dg11/dg17/dfbg23/bg1",
  "20/"]

/-- Packed bitset 59 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask59 : Nat := sunMask% [
  "g10/dg17/dfffffffbg22/bffffdbbg10/bbfffdffffffbfffffbffffffbg11/bffffbffdfffff9bfbffff",
  "ffdf9dffdfdg11/bffbg15/dffdfffffffbfffdff9ffdf9fffffdfffffdddfdfdbdfffbg11/bffbg18/bfb",
  "g47/bg11/bffffffbg16/bfffffffffbffbg251/bdg28/bg17/9g17/9dfffffdffff9fffffbg23/bg66/dg",
  "10/ddffffddfffddffffffdg34/bdfffffff9fffffdfffdfffffffbffffbg18/dfffffbg11/9ffddg10/9d",
  "fbffbdbbg25/9bfbffffffffbfffdg13/bbfbg15/bfbdffbffffffff9ffbfbg17/b9ffbfbffbg11/bbffff",
  "dffbg14/bfffffdg14/bg17/bfffffbg11/bff9g14/bffffffffbg11/bffffff9ffffffdfffffffdffdffd",
  "fffdg10/bg17/ddfdff9dfffffffdfffff9ffdfffff9fffffddf9fffdfbg11/9ffffffffbg14/bg20/bfbg",
  "21/bfbg12/bg10/bfffbfbfffbfbbg16/bffd9ffff9fdg17/dfffffffffbg18/9dg21/9fdffff9g10/dfdf",
  "ffbg11/bbg10/9bfbg12/dfdfffffffffbffbg17/9fffffbfbbg10/bbffdffffdfffff99db9ffbfbg12/9f",
  "fbfbg123/bg14/bg19/bbg26/bfbfffffffffbg23/bg19/dffbfffbfbg12/dfdg14/bg15/9fbfffdffffbf",
  "fffff9fbdf9dfffffbfffffdg10/bg12/bfbfff9ffffdfdfffffffdffdffdg13/bbg17/dffdff9dfffbfff",
  "dff9dg15/99dfdfdbdg13/dfbbg10/dfffffffffdfdfffdfdg33/dg19/dg57/dfffffdg16/bg17/bg12/df",
  "fffbg11/bffffffdffffbg12/dfffffffdg15/dfddg14/bffbg40/bfffffddffffffffbffbffbfbfffffff",
  "ff9fbbg10/bbg26/bfbbg38/bfbg21/bg13/bbfffffffbffffdbg46/dffffddbfffffffffddffffdg11/df",
  "bg23/bg120/"]

/-- Packed bitset 60 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask60 : Nat := sunMask% [
  "g59/bffffffbg10/bbg16/bg23/bg138/bfbg59/bg33/bg451/dg51/dfffffdg53/dg65/dg13/bg21/dg11",
  "/9g49/dffbg14/bg20/bg23/bg11/bff9g14/bg48/dg35/dg11/dg29/bg11/9g46/bg23/bg12/bg10/bfff",
  "ffbfffffbbg16/bffdg35/bg41/bg104/bg11/bffffffffdfffffbg26/bg138/bg19/bg27/bfbfffffffff",
  "bg23/bg19/dg23/dg14/bg17/bffffffffbffffffffbff9g38/bg18/dfffffdg35/dg11/dg19/dg21/dg29",
  "/dfdg111/dfffffdg16/bg30/dffffbg23/bg12/dg25/dg59/bfffffdg15/bg11/bg43/bg39/bfbg21/bg8",
  "2/bg29/bg23/bg120/"]

/-- Packed bitset 61 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask61 : Nat := sunMask% [
  "g36/bg22/bfffffbg11/bbg10/bfffffbg42/df9fffdfdg14/bg18/dfffffffbfffffffffdg25/bg11/bff",
  "bg18/bfbg83/bg513/bfffffdg11/bffffbg18/dfffffbg11/9g65/dg35/dg35/dg25/dg56/bfffffbg11/",
  "bg17/bffffffffbg11/bg141/bg46/bg12/bg10/bfffffbg23/bg144/dfdfffffffffbg41/bfffffffdfff",
  "ffdg213/bfbfffffffffbg43/dffbg35/bg17/bffffffffbffffffffbg26/bg33/dfffffdg35/dg35/dg19",
  "/bg21/dfffffdfdg33/dg83/dg16/bg17/bg17/bg44/dg15/dfdg15/bg49/dg17/bg93/bg37/bg68/bg29/",
  "bg23/bg120/"]

/-- Packed bitset 62 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask62 : Nat := sunMask% [
  "g66/bg10/bg11/bfffffbffffffbg16/bg138/bfbg47/bg11/bg23/bfffffffffbg255/dg65/dfffffdg10",
  "1/dg11/dffffddg47/dg13/dfffdg49/dffddg10/ddg147/dg17/bg44/bg11/bg17/bffffffffbg25/dg13",
  "/dfffdg29/dffffddfffffffdg20/ddfffffdfbg35/bg46/bg29/bffffffbg16/bffddffffffdg17/dffff",
  "fffffbg19/dg21/bffffffdg12/dg76/dg23/dffffdfffffbg21/bg163/bg27/bfbg33/bg19/dffffffffb",
  "g14/dg30/dfffffdg13/bffbg12/dg10/bg14/bfffdffffffdfffffffdffdffdg13/bg18/dffdffddfffff",
  "ffdffddg15/9ddg51/dg170/bg60/dfddg64/ddg14/bfbfffffffffbg43/bg41/bg21/bg28/bg46/dffffd",
  "dg28/dfbg23/bg120/"]

/-- Packed bitset 63 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask63 : Nat := sunMask% [
  "g36/bg28/bbg10/bg11/bfffffbg23/bffdg15/df9fffdfdg30/dffdg11/dffdffdg14/dg44/bfbg47/bg3",
  "48/dg17/dg11/dg107/dfffffdg62/dg35/dg17/dffdg11/dg50/dg35/dg35/dg25/dg23/dg38/bg11/bg1",
  "7/bg105/dg11/dg44/bg46/bg29/bg23/bffddg140/dfdfffffffffbg20/dg28/dfffffddffdg209/bfbg5",
  "3/dffbfffffbg65/bfffdg11/dg25/bfffdg14/dfffffdg32/dffdg11/dffdg17/dg44/dfdfffffdg170/b",
  "g60/dfdg65/ddg68/bg94/bg53/bg27/dfbg23/bg120/"]

/-- Packed bitset 64 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask64 : Nat := sunMask% [
  "8f00f38ff2f38f00ff8f9afbcf00f3cf4cf7aff2f7bf33g10/a1f3cffafbff00f3ff33f38ff4f38f0ff3ff",
  "50fbffffffef2af39f91ffff44f7ef44f68ff2f28f00ff8f03f38f00f2ffffffaffff2bffbg10/21f2cff6",
  "f68f88fbffddffcff2ffffffff9f40f2cf00f2cf74f79f1fffff01f2ff11ff8ff3f28f11ff8f13f28f11f6",
  "cf55f6fff3f2ff77g10/31f3cffff2ff9dfaff99f38ff1f28f13f3cfd5ff8f55f2ffb9fa9f11fffff1f2af",
  "2ff2cffff2cf4fffcf1ff28f2ff2df5ff7affff6bf3g11/2ff2cffff69f3ff2ff1ff3cffff6cf0ff28f4ff",
  "2af0ff2cf2ff29f1fffff0ff28f91f2fff2ffff10ff8f16f28f14ffcffcfeeffff6bf33g10/31f2cff2f3f",
  "fffffff11f38ff0f28ff1f2ef54f6cfdcfecf74f6ff19ffff11f38f0ffa8ffafa8f80ffffffff8ff0facf4",
  "4febff3fabf33g10/21fag14/13fb8ff0faff00faaf62faffffffcf20fe9f11ffff19fbdff4f6cff6f6ef4",
  "4ffcf76f6g12/effef6ff77g10/65ffcffefedf55f7ffd5f7eff5f6cfccfeefc4f6cff5f6ffffffdf55fff",
  "f6ef6ffffff8ff2f28f00ff8f8afa9f11fbcf54ffaff2fbbff7g14/cff2f28f00f2ff33f3g12/9ff1ff9f0",
  "0f2df20f69f11ffff44f2ffffff8ff2ff8f09fffff2ffffffffcf44fffff2ffbf33g10/31ffcff3g10/33f",
  "faff2ffffffff8f5fff9f13ffcf28ff9f11ffff80ffff0cf3fffffffff9ffff6af3ff08f3ff4cf7fffffff",
  "f7g11/29f3fffaf3ff18f3ff19fbfffcf7ff2af3fffaf3ff08f3ff2ff3ff19ffff08g11/bfffff1ffff02f",
  "aff40faff44fefff2faff37g10/21fafff2fbff40faff11fbfff0fafff8fbff44faff04faff35ffff99fff",
  "f40fa9f2df6bff3f29f31ff9f2fffff65f6ff65ffbff3f2bf73g10/a9fadffbf39f2ff2ffffff9ff1f29fa",
  "5f29fe9faffffffdfb9fa9f31ffff25f2af10f28ffff28f16ffff32f2cff2f2cf55f6fff2f3bff3g10/b9f",
  "2cff2f28f10f2ff1ff38fffffcff4f68ff0f28f98ffcf31f2bfbbffff50facfcdfe8ffbfecf89ffcffffe8",
  "f89fecfcdfeaffbfebfbbg10/a9feeffbfeafabffff9dffaff9fecfcdfe8fc9fe8f89fecfa9fe9ff9ffffc",
  "9feg120/ef2ff3ffffffafaaffef6ff2af2bfaef6ef6effaf2bf3bg10/2bf3effaf2af2af2ffffffaffaf3",
  "af6af6af6af2af2af2ef2af2ffffffff2af28f0ff28ff2f2ffffff8f16f28f80f2ff44f6affff2bfb3g10/",
  "2ffacff2f28f00f2ff11f39ff1f38f80ffcff5f68f00f2df31f39f11ffff00f28f40fadff6f6cf00ffcff6",
  "f68f20f2cf55f6bff3f3bf33g10/65f7cff2facf44f6ff11f38ff1ff8f04fa8f40ff8f00f2cf20f29f31ff",
  "ff00f2ff65f6dff7f6df45ffcf46f7cfcffecff4ffeff7f6fff7g10/75f6cff6f6cf4cf6ff55f7cffff6cf",
  "44f6ef76f6ef67f6ef67f6ffffffff6ff68ff0f28ff2ff8ff0ffffffff8ff2f2cff4f6fff2f2bff3g11/1f",
  "2cff2f68ff0f6fff9fb8ff8f28ff8f28ff8f2aff9facff0f2fff5fffff8f28fc4ff8ff6f28ff5ffcf46f6c",
  "f0cf3cf45f6eff6febf3g15/cffff28f04fafff5f3fff6f29f15ffffffff9f15ffcf24f29f15ffff04f28f",
  "0ff68ffff68f0fffaf8ff2cf0ff2cf4ff6affff2bf3g11/2ff2cffff6ffffffff5ff78ffff2ff0ff68f5ff",
  "3cf4ffecffffa9f9fffff8ffaaf88fafff2fb8f88ff8f02ff8f00f2cfccfeaff2f2g14/61fffff2f2fffcf",
  "6ff11f38ff8fa8f88fa8fc0f28f00f6cf22f29f11ffff40f2cf01f2ffffffaf0fffef46f68ff9f2ffffffa",
  "ff3f2bffbg10/23f2dff2ff8f0ff2fffffffff3f39f00f28f40f2af72f2cf20f39f11ffffffff"]

/-- Packed bitset 65 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask65 : Nat := sunMask% [
  "8f00f38ff2f38f00ff8f9afb8f00f3cf44f7aff2f7bf33g10/21f3cffafbff00f3ff33f38ff4f38f0ff3ff",
  "50f3ffffffef22f39f11ffff44f7ef44f68ff2f28f00ff8f03f38f00f2ffffffaffff2bfbbg10/21f2cff6",
  "f68f88fbffddff8ff2ffffffff9f40f28f00f2cf74f79f1fffff01f2ff11ff8ff3f28f11ff8f13f28f11f6",
  "cf55f6bff3f2ff77g10/31f3cffff2ff9dfaff11f38ff1f28f13f3cf55ff8f55f2ffb9fa9f11fffff1f2af",
  "2ff28ffff2cf4fff8f1ff28f2ff2df5ff7affff6bf3g11/2ff2cffff69f3ff2ff1ff3cffff68f0ff28f4ff",
  "2af0ff2cf2ff29f1fffff0ff28f11f2fff2ffff10ff8f16f28f14ffcffcfeeffff6bf33g10/31f2cff2f3f",
  "fffffff11f38ff0f28ff1f2ef54f6cfdcfecf74f6ff11ffff11f38f0ffa8ff2fa8f00ffffffff8ff0facf4",
  "4febff3fabf33g10/21fag14/13fb8ff0faff00faaf62faffffffcf20fe9f11ffff11fbdff4f6cff6f6ef4",
  "4ffcf76f6g12/eff6f6ff77g10/65ffcffefedf55f7ff55f7eff5f6cfccfeef44f6cff5f6ffffffdf55fff",
  "f66f6ffffff8ff2f28f00ff8f8afa9f11f3cf54ffaff2f3bff7g14/cff2f28f00f2ff33f3g12/9ff1ff9f0",
  "0f2df20f69f11ffff44f2ffffff8ff2ff8f01fffff2ffffffffcf44fffff2ffbf33g10/31ffcff3g10/33f",
  "faff2ffffffff8f5fff9f13ffcf20ff9f11ffff00ffff0cf3fffffffff9ffff2af3ff08f3ff4cf7fffffff",
  "f7g11/29f3fffaf3ff18f3ff19f3fffcf7ff2af3fffaf3ff08f3ff2ff3ff19ffff08g11/bfffff1ffff02f",
  "aff00faff44fefff2faff37g10/21fafff2fbff40faff11fbfff0fafff8fbff44faff04faff35ffff99fff",
  "f40fa9f25f6bff3f29f31ff9f2fffff65f6ff65ffbff3f2bf33g10/a9fadff3f39f2ff2ffffff9ff1f29f2",
  "5f29fe9faffffffdfb9fa9f31ffff25f2af10f28ffff28f16ffff32f28ff2f2cf55f6fff2f3bff3g10/31f",
  "2cff2f28f10f2ff1ff38fffffcff4f68ff0f28f98ffcf31f2bfbbffff50f2cfcdfe8ffbfe8f89ffcffffe8",
  "f89fecfcdfeaffbfebfbbg10/a9feeffbfeafabffff9dffaff9fecfcdfe8fc9fe8f89fecfa9fe9ff9ffffc",
  "9feg120/af2ff3ffffffaf2affaf2ff2af2bf2ef6ef6affaf2bf3bg10/2bf3effaf2af2af2ffffffaffaf3",
  "af6af6af6af2af2af2ef2af2ffffffff2af28f0ff28ff2f2ffffff8f16f28f00f2ff44f6affff2bf33g10/",
  "2ff2cff2f28f00f2ff11f39ff1f38f00ffcff5f68f00f2df31f39f11ffff00f28f00f2dff6f68f00ffcff6",
  "f68f20f2cf55f6bff3f3bf33g10/65f7cff2f2cf44f6ff11f38ff1ff8f04f28f40ff8f00f2cf20f29f31ff",
  "ff00f2ff65f6dff7f6df45ffcf46f7cfcffecff4ffeff7f6fff7g10/75f6cff6f6cf44f6ff55f7cffff6cf",
  "44f6ef76f6ef67f6ef67f6ffffffff6ff68ff0f28ff2ff8ff0ffffffff8ff2f2cff4f6fff2f2bff3g11/1f",
  "2cff2f68ff0f6fff9fb8ff0f28ff0f28ff0f2aff9facff0f2fff5fffff0f28f04ff8ff6f28ff5ffcf46f68",
  "f04f3cf45f6eff6f6bf37g14/cffff28f04f2fff5f3fff6f29f15ffffffff9f15ffcf24f29f15ffff04f28",
  "f0ff68ffff68f0fffaf0ff28f0ff2cf4ff6affff2bf3g11/2ff2cffff6ffffffff5ff78ffff2ff0ff68f5f",
  "f3cf4ff6cffff29f1fffff8ffaaf88fafff2f38f88ff8f02ff8f00f2cfccfeaff2f2g14/21fffff2f2fff4",
  "f6ff11f38ff8fa8f88fa8f40f28f00f6cf22f29f11ffff40f28f01f2ffffffaf0fffef46f68ff1f2ffffff",
  "aff3f2bfbbg10/23f2dff2ff8f0ff2fffffffff3f39f00f28f40f2af72f2cf20f39f11ffffffff"]

/-- Packed bitset 66 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask66 : Nat := sunMask% [
  "9ffffbg12/dfffffdfffffdfffffbfffffbg34/bfffffbbg10/bg42/9f9fff9g16/bbg49/dfffdfdfffdff",
  "fffdfdfffff9ffbg18/bfdfffbg53/bfffffbg13/dfffffbfffffdg249/9fdffbg18/bfffffdfdfffbg41/",
  "bffffbff9ffbfffffbffffffdfffffdfdfffff9ffbdg17/dg73/dfffdg11/dg29/9f9fff9fffffdfffffbf",
  "fffbbg34/bg18/dfdffbdfffffffdfffffdffbg30/dfdg11/bg33/bg13/dfffdfdfffdfbfffdfdfffff9ff",
  "fffdffbg26/dg44/bffffffffbffbfffffbffffffffbffbffdfffff9g23/dg11/dffffffffbg35/bfffffb",
  "fffffbfffffbffdg11/dfffffdffb9g17/9g23/bg35/bffffbbffffbfffffbffffffdffffbdg10/bg32/dg",
  "65/dg21/dfdg21/bfffffdfdfffbfffffbfbg33/bg13/dfffffdg146/bg35/bbg35/bffffbbg10/bfffffb",
  "ffbg14/bdfdffbg12/bfbfff9fffffffdfffbffffbg36/bffffbbf9fffffffffdfdffbffbffbg12/bg31/d",
  "fffbg47/bg13/dfffffbg11/9g21/dfffffdg61/dg33/dg23/dfffffdg10/bg35/bfffffbfffffbfffffbf",
  "ffffbdffffbg30/dfdfffffffffdfdfffffffffbfbg32/bfffffbbf9g15/dfbffbdfdfffff9ffbbg19/bg2",
  "1/bfbg50/bg11/bg30/dfffffdfffffdg10/bg35/bg17/bffffffdfffffdg10/bdfdg17/dg21/bg43/dfff",
  "ffdffbffffffdfbffbdfdfffffffff"]

/-- Packed bitset 67 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask67 : Nat := sunMask% [
  "fffffbg18/dfffffdfffffbfffffbg34/bfffffbbg10/bg42/9fdfffdg67/dfffffdg17/dg23/dg57/bfff",
  "ffbg13/dg266/bg24/dfffffbg41/bffffbfffffbfffffbg42/dg119/9fdfffdfffffdfffffbfffffbg55/",
  "dg17/dg33/dfdg45/bg19/dg26/bg26/dg44/bg17/bg20/dg23/dg20/bg41/bfffffbffffffffdg17/dg45",
  "/bg35/bffffbbffffbfffffbg56/dg65/dg302/bg53/bg29/bg18/dg58/bffdg11/dffbfffffbg44/dfffb",
  "g61/dg17/dg21/dfffffdg119/dfffffdg10/bg35/bfffffbfffffbg62/dfffffffffbg34/bfffffbbfdg2",
  "0/bffffffffdg45/bg52/bg11/bg89/bg17/bg44/dg65/dfffffdg27/"]

/-- Packed bitset 68 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask68 : Nat := sunMask% [
  "9g23/dfffffdfffffbg40/bfffffbbg10/bg42/dfdfffdg16/bg60/dfffffdfdg29/dg89/dg332/bfffffb",
  "g30/dg137/dfffffdfffffdfffffbg65/dfffffffdfffffdg81/bg23/dfffffdfdg41/dg44/bg17/bg14/d",
  "fffffdg44/bg35/bfffffbfffffbg108/bffffbbffffbg12/dfffffdg496/bg18/dfffffffdg45/bffffbb",
  "fdg20/bg12/bg31/dfffbg47/bg31/dg27/dg136/bg35/bg17/bffffffdg49/dg51/bg25/dfffffdg141/d",
  "g11/dg10/bg35/bg17/bg12/dg31/dg65/dfffffdfffffffffdfffffdfdfffffffff"]

/-- Packed bitset 69 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask69 : Nat := sunMask% [
  "g18/dfffffdfffffdfffffbg40/bg17/bg42/9fffffdg16/bg77/bg390/dfffffbg41/bg41/dg17/dg119/",
  "9fffffdfffffdfffffbffffbg77/bg30/dg166/bg17/bg144/bg17/bg59/bffffbfffffbfffffbg11/bg11",
  "/bg438/bg41/dffffbg18/dg16/bg41/bg23/bg150/dfffffdg95/dg23/dg16/bg35/bg17/bg42/dg58/bf",
  "ffffbg23/bg12/bg106/bg89/bg17/bg23/bdg119/"]

/-- Packed bitset 70 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask70 : Nat := sunMask% [
  "g77/bg17/bg65/bg74/bffbg104/bg341/bg29/bg164/bg77/bg104/bg11/bg80/bffffffffbffffffffbg",
  "11/bffffffffbg206/bfffffbg515/bg80/bg17/bffbg293/bg35/bg17/bg341/bg17/bg23/bg120/"]

/-- Packed bitset 71 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask71 : Nat := sunMask% [
  "bg17/dg11/dfffffbg23/dg16/bfffffb9g10/bg29/eg12/df7g20/eg18/dg29/bf7fffdf7fffdfffffdff",
  "fffffbg23/7ffefffffeff7ffffffffag32/bffbfffffag23/eff7fffffffffbf3ffbg12/df7g11/7fffbg",
  "23/dg13/bffbffffffff3ffbbf7ffbff7fffffbffbdf7g131/3ffag26/7ffffffffag41/aff3ffbg14/bff",
  "fff7fffffbffbfffffeg14/7g39/dg28/effffffdffffeffffffff7g27/dffffeffffffdf7fffbffffbg18",
  "/dg13/3g26/edffffeg11/eg30/df7g27/dg13/3fffbg17/df7fffdfbfffdf7fffffbfffff3g17/7g11/7g",
  "41/7ffbffffffffbffffffffbff7ffffffffbff7fffffbg26/efffffeg44/bffbfffffafffffbg11/eg17/",
  "abf3ffeg12/df7g11/7g27/dg17/bffffa9ffffag14/bffadf7ffffffffebf7ffag17/efffffeg11/bg32/",
  "7g15/bffffbdg10/ag42/dg53/dfffffbg11/dfbfffdg133/7ffbg14/7ffeg17/eg44/7ffebffffbff7fff",
  "fffffag11/aff3ffag23/eff7g27/dg23/dg11/df7ffedfbffbg12/bffffbg26/7fffbffffbg32/7fffbff",
  "fffbffffag11/efffffbff7ffffffffaff7ffeg23/eg11/eg18/dg23/df7ffeff7g14/eg11/eg29/eg11/a",
  "g35/bfffffag11/bg23/ag30/df7g27/dg23/9g11/df7fffdfffffff7g11/3g20/effffffdf7g27/dg25/7",
  "ffeffffffdf7ffedffffedg31/7ffffffffedg10/ag32/7ffbfffffedg10/bfffffedffffbdf7ffffffffa",
  "g20/7g39/dg23/dfffffff7fffff7fffdfffffdg11/"]

/-- Packed bitset 72 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask72 : Nat := sunMask% [
  "bg29/dfffffbg46/bbg10/bg42/df7g75/dfffffdfffffdg31/7g11/7ffffffffbg35/bg32/7g281/7ffff",
  "ffffbg41/bff7ffbg20/7ffffffffbg20/7g75/dg41/dg11/dfffffbg65/dg95/bg23/dfffffdf7g11/7g2",
  "9/7g44/bg32/7g86/bfffffbfffffbg29/bg78/bffffbbffffbg18/dg13/7ffbg35/bg53/bdg265/7g17/7",
  "g74/bg23/bff7ffbg26/7g69/dffffbg12/bg31/7fffbg41/bfffffbg25/7g95/7fffff7g68/bg35/bg17/",
  "bg23/bg30/df7g51/bg11/dfffffdfffffff7g11/7g29/7g53/7g63/dg10/bg35/bg24/dfffffdg10/bg20",
  "/7g71/7g27/"]

/-- Packed bitset 73 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask73 : Nat := sunMask% [
  "g95/bg29/eg14/7g71/7g47/7ffeffffffff7ffffffffbg35/bfffffeg26/7g251/7ffag35/ag41/ag26/7",
  "ffffffffbg20/7g80/eg50/7g41/7g167/7g29/7g41/7g32/bff7g32/eg53/bfffffafffffbg29/eg83/af",
  "ffffbg29/eff7ffag35/bg32/7g20/bg11/ag254/7g17/7ffeg62/7ffffffffbg23/aff7ffag26/7g68/ef",
  "ffffbg53/bg47/bg17/bg11/bff7ffeg80/7fffff7g14/eg11/eg41/ag41/ag11/bg23/ag32/7g77/7g32/",
  "effffffff7g53/7g14/efffffeg53/bg32/7ffbg29/bff7ffffffffbg20/7g71/7g27/"]

/-- Packed bitset 74 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask74 : Nat := sunMask% [
  "g77/bg17/bg140/bg365/bg83/bg29/bg164/bg200/bg74/bffffffffbffffffffbg11/bffffffffbg125/",
  "bg80/bfffffbg14/bffbg17/bg35/bg53/bg128/bg257/bffbg98/bffbg17/bg35/bg65/bg173/bg53/bg2",
  "3/bg122/bg194/bg17/bg23/bg120/"]

/-- Packed bitset 75 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask75 : Nat := sunMask% [
  "g236/bg125/bg83/bg17/bg137/bg83/bg17/bg11/bg365/bg83/bg29/bg467/bg257/bg101/bg855/"]

/-- Packed bitset 76 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask76 : Nat := sunMask% [
  "dg11/dfffffdfffffdg11/bg23/dffffbg11/b9g10/bfffffbg11/bg15/dfffffffbffbfffdfffffdg11/b",
  "ffffbg15/dffdfffff9fbffffffdffdg14/dfbg20/bffbg65/bg11/bbg25/bffbg11/bg297/dg23/dfffff",
  "dg28/bfffdg14/dg41/dffdfffffdffffffffdfffffdg11/dg40/bfffffffffdg11/bffffbg18/dfffffbf",
  "bg24/dg38/dg47/dg35/dg100/bg11/bfffffbg11/bffffffffbg18/dg53/dg11/dfffffdfffffdg26/bg1",
  "0/bg53/bg12/bffffbfffffbg17/bg11/bfffffbg35/bg15/dg10/bdg37/bg11/bg24/dg11/bg20/dg10/b",
  "fffffffffbffdg11/dg10/bg203/bfffffffffbg25/bg15/dffffbfffffbg12/dg16/bg18/dffffbdfffff",
  "fffdfbdffdfbfffffffffdg10/bffbg15/dfbffffffffbdffdfffffdg16/bg15/dffdffffbdffffffffdfb",
  "g11/bfffdg10/bffbffffffffbffffffdffffffffdffdffdfffffdg32/dffdffffffffdffffffffdg56/dg",
  "25/bg15/dg11/dfffffdfbfffdg11/dfbg11/bg12/bg11/dffdffdg41/dg14/dfbfffffbfffdg32/9g11/d",
  "g11/dg11/bffffbg36/9ffffbg11/bdg10/bffffffffbffffffdfbfffffbdffdffdfffffdg32/dfffffffb",
  "fffdg13/bfffffffffdfbg11/bg11/bdg119/"]

/-- Packed bitset 77 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask77 : Nat := sunMask% [
  "g77/bg17/bg11/bg80/bg47/bffbg104/bg563/bg248/bg17/bg20/bg206/bfffffbg17/bg11/bg428/bg5",
  "6/bg71/bfffffbg20/bffbg116/bg11/bg200/bg17/bg11/bg335/bg11/bg23/bg120/"]

/-- Packed bitset 78 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask78 : Nat := sunMask% [
  "g77/bg17/bg92/bg47/bg479/bg191/bg248/bg17/bg11/bffffffffbg206/bfffffbg17/bg236/bg260/b",
  "g71/bg26/bffbg17/bg71/bg26/bffbffffffffbg200/bg17/bg101/bfffffbg119/bg11/bg11/bg107/bg",
  "23/bg120/"]

/-- Packed bitset 79 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask79 : Nat := sunMask% [
  "g36/bg40/bbg10/bfffffbg27/dg10/bfffdfffffdg32/dffdfffffdffffffffdffdg14/dg22/bg81/bg40",
  "/bg297/dg29/dg89/dg17/dfffffdg11/dg50/dg11/bg23/dfffffbg26/dg86/dg35/dg100/bg17/bg20/b",
  "g18/dg65/dfffffdfffffdg26/bg77/bffffbfffffbg29/bg144/dg11/bg20/dg35/dg224/bg46/bfffffb",
  "g12/dg52/bdffdfbfffffffffdg29/dg10/bdffdfffffdg32/dffdfffffdffffffffdg17/dg22/bg15/dff",
  "fffdfffffdg35/dg136/bg17/bg144/bg77/bg37/bffffffffbfffffbdffdffdfffffdg58/bfffffffffdf",
  "bg23/bg120/"]

/-- Packed bitset 80 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask80 : Nat := sunMask% [
  "g77/bg11/bfffffbg140/bg80/bg41/bg797/bg17/bg20/bg134/bg71/bfffffbg587/bg119/bg11/bg26/",
  "bg200/bg17/bg260/bg86/bg11/bg23/bg120/"]

/-- Packed bitset 81 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask81 : Nat := sunMask% [
  "g77/bg11/bfffffbg92/bg41/bfffffbg80/bg41/bffbffffffffbg65/bffffffffbffbfffffbffffffffb",
  "ffbffbg42/dg41/dfbfffffbg21/dffffbffffffdfbg33/dg52/bdg16/bdg10/bdg77/dg112/bdg34/bdg1",
  "36/bg74/bffffffffbffbfffffbg11/bffbfffffbg125/bffffffffbg56/bg14/bfffffbg14/bffbg45/dg",
  "35/dg25/bg11/bfffffffffdfbg33/dg41/dg28/bdg136/bg101/bg11/bfffffbg30/dg41/dfbg26/bdfbf",
  "ffffffffdg35/dg41/dfbffffffffbdfbg14/bffbffffffffbdg71/dfffffdg11/dg101/dfffffdfbg17/b",
  "fffffffffdg13/bg86/bg23/bg11/bg107/bg78/dg13/bg11/bg11/bg11/bg120/"]

/-- Packed bitset 82 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask82 : Nat := sunMask% [
  "g77/bg17/bg92/bg47/bg449/bg29/bg191/bg173/bg74/bffffffffbffffffffbg11/bffffffffbg125/b",
  "g65/bg14/bfffffbg14/bffbg107/bg11/bg11/bg104/bg257/bg74/bg26/bffbg89/bg11/bg17/bg209/b",
  "g17/bg23/bg122/bg212/bg23/bg120/"]

/-- Packed bitset 83 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask83 : Nat := sunMask% [
  "g188/bg47/bg125/bg83/bg17/bg221/bg17/bg11/bg191/bg173/bg83/bg29/bg125/bg101/bg239/bg25",
  "7/bg101/bg497/bg357/"]

/-- Packed bitset 84 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask84 : Nat := sunMask% [
  "g77/bg11/bfffffbg134/bfffffbg80/bg41/bg197/bfffffbg26/bg566/bg11/bfffffbg14/bfffffbg13",
  "4/bg71/bfffffbg149/bg437/bg119/bg11/bg227/bg17/bg23/bg110/bg119/bg104/bg23/bg120/"]

/-- Packed bitset 85 in the quad geo5r01neg z certificate. -/
noncomputable def certificateQuadGeo5R01NegZMask85 : Nat := sunMask% [
  "g188/bg41/bfffffbg209/bg23/bg119/bg95/bg29/bg78/dg112/bg257/bg23/bfffffbg191/bg120/dg1",
  "25/dg29/dg329/dg29/dg89/dg113/dfffffdg149/dg124/bg119/bg78/dg170/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R01NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo5R01NegZMask1
private noncomputable def m3 : Nat := certificateQuadGeo5R01NegZMask2
private noncomputable def m4 : Nat := certificateQuadGeo5R01NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R01NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo5R01NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo5R01NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo5R01NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo5R01NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo5R01NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo5R01NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo5R01NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo5R01NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo5R01NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo5R01NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo5R01NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo5R01NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo5R01NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo5R01NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo5R01NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo5R01NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo5R01NegZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo5R01NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo5R01NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo5R01NegZMask24
private noncomputable def m25 : Nat := certificateQuadGeo5R01NegZMask25
private noncomputable def m26 : Nat := certificateQuadGeo5R01NegZMask26
private noncomputable def m27 : Nat := certificateQuadGeo5R01NegZMask27
private noncomputable def m28 : Nat := certificateQuadGeo5R01NegZMask28
private noncomputable def m29 : Nat := certificateQuadGeo5R01NegZMask29
private noncomputable def m30 : Nat := certificateQuadGeo5R01NegZMask30
private noncomputable def m31 : Nat := certificateQuadGeo5R01NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo5R01NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo5R01NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo5R01NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo5R01NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo5R01NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo5R01NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo5R01NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo5R01NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo5R01NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo5R01NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo5R01NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo5R01NegZMask43
private noncomputable def m44 : Nat := certificateQuadGeo5R01NegZMask44
private noncomputable def m45 : Nat := certificateQuadGeo5R01NegZMask45
private noncomputable def m46 : Nat := certificateQuadGeo5R01NegZMask46
private noncomputable def m47 : Nat := certificateQuadGeo5R01NegZMask47
private noncomputable def m48 : Nat := certificateQuadGeo5R01NegZMask48
private noncomputable def m49 : Nat := certificateQuadGeo5R01NegZMask49
private noncomputable def m50 : Nat := certificateQuadGeo5R01NegZMask50
private noncomputable def m51 : Nat := certificateQuadGeo5R01NegZMask51
private noncomputable def m52 : Nat := certificateQuadGeo5R01NegZMask52
private noncomputable def m53 : Nat := certificateQuadGeo5R01NegZMask53
private noncomputable def m54 : Nat := certificateQuadGeo5R01NegZMask54
private noncomputable def m55 : Nat := certificateQuadGeo5R01NegZMask55
private noncomputable def m56 : Nat := certificateQuadGeo5R01NegZMask56
private noncomputable def m57 : Nat := certificateQuadGeo5R01NegZMask57
private noncomputable def m58 : Nat := certificateQuadGeo5R01NegZMask58
private noncomputable def m59 : Nat := certificateQuadGeo5R01NegZMask59
private noncomputable def m60 : Nat := certificateQuadGeo5R01NegZMask60
private noncomputable def m61 : Nat := certificateQuadGeo5R01NegZMask61
private noncomputable def m62 : Nat := certificateQuadGeo5R01NegZMask62
private noncomputable def m63 : Nat := certificateQuadGeo5R01NegZMask63
private noncomputable def m64 : Nat := certificateQuadGeo5R01NegZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo5R01NegZMask65
private noncomputable def m65 : Nat := certificateQuadGeo5R01NegZMask66
private noncomputable def m66 : Nat := certificateQuadGeo5R01NegZMask67
private noncomputable def m67 : Nat := certificateQuadGeo5R01NegZMask68
private noncomputable def m68 : Nat := certificateQuadGeo5R01NegZMask69
private noncomputable def m69 : Nat := certificateQuadGeo5R01NegZMask70
private noncomputable def m70 : Nat := certificateQuadGeo5R01NegZMask71
private noncomputable def m71 : Nat := certificateQuadGeo5R01NegZMask72
private noncomputable def m72 : Nat := certificateQuadGeo5R01NegZMask73
private noncomputable def m73 : Nat := certificateQuadGeo5R01NegZMask74
private noncomputable def m74 : Nat := certificateQuadGeo5R01NegZMask75
private noncomputable def m75 : Nat := certificateQuadGeo5R01NegZMask76
private noncomputable def m76 : Nat := certificateQuadGeo5R01NegZMask77
private noncomputable def m77 : Nat := certificateQuadGeo5R01NegZMask78
private noncomputable def m78 : Nat := certificateQuadGeo5R01NegZMask79
private noncomputable def m79 : Nat := certificateQuadGeo5R01NegZMask80
private noncomputable def m80 : Nat := certificateQuadGeo5R01NegZMask81
private noncomputable def m81 : Nat := certificateQuadGeo5R01NegZMask82
private noncomputable def m82 : Nat := certificateQuadGeo5R01NegZMask83
private noncomputable def m83 : Nat := certificateQuadGeo5R01NegZMask84
private noncomputable def m84 : Nat := certificateQuadGeo5R01NegZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [33855, 14, 35361, 188525, 68772, 70631, 180271, 181041, 108090, 74025, 24352, 33170, 83722,
    71516, 47429, 181465, 180281, 127064, 188543, 70674, 47503, 43839, 35480, 18686, 74674, 33195,
    68915, 88022, 106052, 24525, 190160, 225922, 7857, 133666, 134424, 8136, 225955, 244, 183795,
    109001, 416, 105978, 552, 127531, 47751, 216041, 30297, 210560, 187517, 180318, 34109, 19354,
    29975, 43790, 194830, 64802, 47854, 20251, 19404, 42851, 176486, 1052, 93817, 26555, 108250,
    70968, 19704, 34066, 110849, 975, 189156, 101066, 78924, 106124, 64388, 194389, 47908, 8603,
    171444, 92501, 231026, 3246, 54386, 69628, 48150, 8163, 74396, 164805, 144387, 54588, 55154,
    121961, 36624, 193642, 20403, 106572, 9444, 169569, 172102, 55189, 79733, 79774, 189417,
    142405, 128087, 164380, 166140, 9141, 184375, 9662, 37639, 71915, 83825, 142466, 160393,
    10004, 188804, 113810, 10105, 188338, 71159, 111990, 129108, 56045, 30609, 246613, 65586,
    211610, 193426, 121988, 222423, 192774, 75148, 222526, 129123, 188780, 50064, 87710, 106823,
    92734, 129013, 114272, 75209, 37150, 145679, 37187, 12979, 12184, 44473, 44492, 65915, 98983,
    34631, 177076, 160071, 89409, 50795, 212640, 21755, 20842, 87236, 193702, 3492, 12376, 42585,
    3572, 181746, 4202, 211053, 90174, 136124, 156826, 31752, 114683, 193726, 34366, 172153,
    69981, 78502, 232710, 25500, 226023, 122411, 141975, 85267, 90272, 109850, 80691, 46189,
    184591, 145546, 156905, 67142, 94480, 3890, 94984, 49771, 28464, 155530, 194269, 129145,
    25292, 122505, 107883, 102100, 125871, 11031, 77374, 11048, 194277, 152021, 190900, 129192,
    30877, 194845, 190785, 11202, 57942, 145820, 232968, 132872, 144479, 45519, 127802, 215746,
    80522, 12387, 4130, 3543, 72620, 80536, 142839, 95269, 111426, 184419, 246633, 136593, 72641,
    140726, 110109, 37357, 189311, 34349, 119420, 44665, 92788, 235283, 140769, 21936, 21958,
    34377, 156866, 188388, 184554, 41797, 22035, 86104, 145219, 142746, 131734, 95354, 111720,
    34774, 24914, 66144, 107063, 140916, 90404, 81389, 87883, 246653, 25807, 178234, 22742, 88421,
    158011, 108704, 246659, 84346, 160722, 225689, 215234, 246679, 246702, 246710, 158040, 86767,
    185413, 246731, 246743, 246765, 246771, 5506, 246788, 246807, 189744, 242915, 246817, 191604,
    189590, 132352, 15085, 246845, 160237, 130514, 193766, 111799, 229057, 214989, 73938, 156024,
    210310, 211321, 227562, 78135, 246860, 224486, 246877, 81886, 147053, 158539, 185897, 224525,
    153267, 27050, 103761, 75853, 185937, 144608, 246884, 246896, 103858, 191735, 88629, 82048,
    224638, 150971, 189601, 246917, 193821, 186040, 221385, 67905, 191826, 227762, 246937, 186107,
    160591, 147462, 147479, 246946, 127378, 246967, 70354, 61602, 246985, 202480, 247001, 61747,
    82336, 202548, 247011, 147707, 247038, 39798, 168338, 247048, 186309, 247066, 247087, 208682,
    124685, 45198, 199753, 162891, 247099, 247104, 247121, 193915, 247141, 247159, 147846, 104553,
    117053, 16365, 32406, 247177, 228020, 23225, 198658, 40022, 247187, 40057, 247207, 247225,
    16542, 247243, 112701, 134197, 104721, 104745, 237003, 124880, 247248, 16635, 226516, 247267,
    242945, 188071, 247280, 158940, 198045, 224981, 179237, 150060, 247302, 180991, 245339,
    159008, 186673, 247324, 29355, 179293, 247343, 215452]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [47, 63806, 32786, 31151, 35455, 23925, 53857, 47259, 18568, 113485, 26180, 18540, 69552, 85520,
    100429, 70648, 45452, 19048, 24145, 190392, 112806, 193378, 43892, 23990, 194356, 74760,
    85801, 105893, 176333, 8266, 24499, 105958, 183189, 18691, 462, 100648, 64571, 765, 176227,
    29770, 30579, 183871, 139726, 47410, 194776, 41612, 41626, 113621, 64169, 64606, 1159, 193404,
    189138, 855, 1168, 54362, 71136, 54565, 113724, 100807, 96148, 69371, 9533, 45815, 33288,
    24529, 193994, 96017, 19558, 111316, 135276, 64539, 142159, 42504, 76590, 64480, 122045,
    106610, 31246, 75305, 55237, 176738, 55292, 65231, 106646, 36701, 71069, 142547, 49933,
    184614, 152318, 154785, 119857, 66179, 909, 69607, 100913, 131582, 48239, 182420, 77155,
    26721, 181088, 8461, 48041, 88374, 45457, 1454, 101087, 233710, 113172, 189511, 9970, 134382,
    190719, 101326, 36682, 101183, 3159, 195225, 101010, 163805, 223456, 187569, 173401, 49325,
    50090, 190489, 145328, 102123, 96304, 84079, 34572, 114074, 28561, 184526, 80025, 161628,
    80390, 30933, 194423, 225815, 37758, 11236, 114599, 119175, 166476, 156383, 190661, 144492,
    66801, 89579, 20901, 12469, 182594, 94453, 188844, 177199, 106995, 180635, 114703, 144514,
    194308, 21137, 108395, 177365, 70956, 67154, 135605, 108506, 191448, 115701, 191503, 185334,
    5273, 153007, 247358, 132291, 5347, 191637, 185712, 224369, 194556, 5787, 171768, 158342,
    147023, 229266, 226251, 39573, 195414, 213431, 194878, 194738, 247372, 182022, 126335, 147629,
    194600, 82432, 130936, 194618, 225896, 193125, 192145, 192182, 210510, 225049]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [18335, 70601, 7326, 78666, 176240, 7394, 31255, 35438, 27292, 181, 18586, 149234, 127500,
    144924, 64079, 47084, 27654, 183278, 183874, 100875, 92620, 112149, 24403, 190688, 194856,
    109602, 120603, 50104, 79950, 14484, 182677, 194725, 194579]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [7329, 70601, 7394, 78666, 78361, 31255, 35931, 88332, 108069, 35438, 71707, 106175, 181, 18586,
    30373, 193620, 134969, 144924, 27654, 112149, 120603, 181435, 47084, 92620, 68953, 183874,
    190688, 109602, 48589, 152208, 184310, 79950, 66660, 142901, 33732, 143370, 61867]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [18335, 7326, 176240, 7394, 35438, 31255, 171431, 181, 200049, 64079, 27292, 41323, 149234,
    127490, 183278, 182300, 108069, 106066, 73750, 85642, 135309, 101427, 109602, 55576, 3132,
    140606, 120603, 125916, 4254, 225433, 225863, 194725, 70304, 156218]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [18335, 70601, 31255, 171431, 35438, 18586, 200049, 41323, 64079, 210828, 108069, 27654, 73750,
    183874, 135213, 34028, 8728, 109602, 150910, 34516, 42913, 140864, 182677, 247387, 70304,
    151290, 131342]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 32786, 35389, 70601, 35455, 23925, 35931, 23983, 60, 78666, 18568, 69057, 70648, 26180,
    190392, 24145, 85520, 69552, 31255, 64169, 105893, 78361, 194013, 23990, 18540, 18586, 30373,
    8266, 47621, 47410, 105958, 462, 100646, 27654, 113546, 151661, 599, 183945, 18695, 29762,
    71707, 106175, 165220, 108069, 765, 181435, 176208, 41612, 34028, 1159, 113621, 206443,
    128542, 64571, 64606, 100807, 183874, 9533, 85614, 45815, 909, 106109, 74882, 47920, 27852,
    96148, 189138, 133215, 33288, 106200, 77064, 85920, 54565, 1427, 42504, 74176, 122045, 36891,
    69342, 55220, 166342, 48528, 44137, 10934, 96312, 66660, 4001, 247395, 114599, 19664, 100913,
    1982, 76823, 43939, 101087, 113172, 189511, 188733, 134382, 133128, 127578, 55292, 9503,
    111697, 176997, 168284, 163805, 9693, 187569, 173401, 49325, 184310, 56787, 56816, 150494,
    145169, 50090, 145642, 102123, 195724, 2492, 189544, 190654, 34572, 80025, 96771, 89956,
    238217, 80390, 11232, 119175, 166476, 119857, 156383, 74130, 42563, 80479, 140253, 96477,
    86397, 37799, 247420, 164216, 20886, 142683, 142868, 94453, 93116, 140750, 73717, 144514,
    77717, 57496, 129303, 102591, 44317, 70956, 160106, 12799, 185334, 247433, 81581, 108415,
    5247, 51241, 196442, 247358, 220957, 247448, 5787, 185744, 226251, 167227, 247466, 67928,
    151288, 247372, 124544, 193865, 238330, 130936, 158711, 16104, 189767, 150683, 234594, 174240,
    108831, 225049]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [7329, 31151, 47291, 100429, 176333, 19048, 176448, 88332, 27228, 112806, 183189, 198444, 35438,
    193620, 160646, 53857, 34093, 30579, 183871, 106646, 176227, 113485, 69194, 855, 181292,
    142547, 9196, 45984, 183850, 71129, 47084, 69607, 24529, 1168, 68953, 113724, 88374, 76590,
    101326, 182450, 194240, 48589, 65231, 145059, 36701, 2442, 190619, 84079, 193654, 194289,
    50413, 37871, 66801, 182594, 142901, 194308, 78528, 33732, 147023, 191722, 174113, 194878,
    182022, 147629, 126948, 193125, 186756]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [7329, 63806, 47310, 92414, 100429, 47291, 176251, 19048, 31155, 176448, 188554, 176333, 27228,
    198444, 43749, 54039, 183871, 53857, 176227, 24194, 24053, 113485, 183850, 181292, 150392,
    69194, 48110, 69607, 77148, 92566, 68953, 113724, 88374, 32924, 34093, 182450, 55567, 184245,
    48589, 145057, 36701, 108589, 94362, 154637, 3296, 193654, 66801, 142901, 122712, 33732,
    57661, 121114, 186057, 182022, 128387, 126948, 186756]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [18335, 63806, 31151, 210828, 112806, 53857, 24499, 19048, 64079, 24194, 183189, 194776, 176227,
    113485, 41618, 73750, 152154, 69607, 131582, 181088, 113724, 88374, 9970, 101326, 75305, 3159,
    69371, 65231, 106646, 36701, 142547, 215135, 89579, 194308, 66179, 247387, 194556, 147023,
    194878, 193125]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [18335, 63806, 210828, 92414, 31155, 47291, 176251, 188554, 7797, 189706, 24194, 198444, 128520,
    34093, 113485, 150392, 69607, 77148, 181292, 83945, 27834, 29747, 131636, 88374, 100988,
    184225, 36664, 182450, 101255, 190619, 65802, 94362, 142901, 184471, 122712, 34797, 57661,
    181932, 121114, 247487, 186057, 194878, 164033, 247490, 131279, 138851, 186756]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [63806, 18335, 210828, 31151, 7326, 23925, 35455, 105851, 53857, 26182, 193378, 18781, 27282,
    85520, 190384, 41323, 112806, 203656, 24145, 212305, 18718, 200049, 64079, 108069, 105895,
    100759, 139816, 171431, 74760, 125786, 111217, 35949, 183189, 109467, 24499, 29798, 24676,
    216079, 69317, 64571, 8931, 30434, 64509, 76484, 29770, 225936, 194776, 175488, 176208, 1159,
    64921, 73750, 223456, 84978, 96017, 109131, 200279, 19558, 247508, 65231, 49933, 100913,
    30813, 77155, 76823, 111316, 135276, 101087, 233710, 200659, 109895, 9980, 133756, 75305,
    55292, 165495, 106646, 215115, 109640, 34177, 173401, 45887, 225988, 136158, 20173, 77400,
    77717, 152154, 194308, 22243, 151844, 64606, 135213, 1958, 106523, 88871, 71136, 43939, 88374,
    48360, 41626, 19309, 1417, 215732, 193404, 9933, 11859, 74176, 188725, 36895, 133831, 194856,
    36682, 3132, 101183, 9503, 101010, 142547, 163805, 49325, 125916, 50090, 12097, 31877, 34516,
    173163, 247530, 13062, 102370, 58192, 11439, 94453, 188844, 101828, 149706, 114465, 58256,
    164228, 77277, 34252, 136855, 169872, 209961, 226038, 70124, 43182, 42913, 215685, 57496,
    106471, 140864, 41440, 11709, 4254, 21137, 37556, 108395, 50895, 177365, 136293, 67154,
    135605, 191448, 181928, 225433, 224301, 224344, 194556, 5787, 225859, 229266, 208238, 61163,
    247537, 247564, 81844, 175622, 210322, 226210, 138061, 126551, 70304, 151290, 194878, 194738,
    226358, 104568, 46314, 6806, 208838, 247568, 138475, 230506, 226595, 104960, 194618, 193125,
    192145, 210510]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [32786, 19048, 18568, 85642, 176240, 205229, 176499, 69057, 182300, 35438, 74670, 139726,
    176227, 23990, 24185, 462, 188717, 183278, 183871, 47259, 189138, 181088, 149234, 64480, 181,
    41612, 131582, 100885, 76590, 113621, 765, 9937, 200513, 9533, 199349, 64169, 45815, 855,
    33288, 54565, 135309, 113724, 225905, 101427, 109602, 31246, 190719, 55576, 140606, 71069,
    10934, 152006, 20901, 247594, 199619, 11635, 198499, 70956, 191637, 171768, 247606, 158342,
    185876, 213431, 194579, 247372, 104867]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47, 19048, 18691, 78361, 69057, 176227, 47259, 462, 36181, 18568, 23990, 46487, 18540, 183871,
    113621, 64480, 180385, 765, 189138, 77064, 1982, 54565, 100885, 215135, 64169, 41612, 33288,
    181088, 8728, 211365, 47982, 183874, 109602, 111697, 9533, 34477, 36701, 10934, 96304, 3601,
    190661, 77767, 70956, 185334, 247622, 171768, 158342, 73226, 247635, 61363, 226251, 213431,
    247652, 68151, 131342]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [19048, 27229, 105913, 182300, 85642, 176240, 203646, 100704, 139726, 78361, 24185, 74670, 7408,
    176227, 69057, 205229, 205924, 78728, 43585, 68880, 112827, 188717, 47259, 76467, 149234,
    135043, 855, 33622, 211365, 47983, 225905, 183871, 9937, 226001, 50035, 2940, 46487, 100781,
    181088, 88916, 100885, 135309, 64480, 211879, 154719, 101427, 55576, 140606, 56064, 128760,
    109998, 152006, 3601, 46111, 109800, 136135, 140758, 57458, 11635, 38042, 26541, 57548, 70956,
    93173, 22864, 171768, 247606, 224425, 73226, 226579, 247676, 221530, 226668]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [78304, 27229, 105913, 78361, 182300, 24194, 74670, 205924, 69057, 43585, 68880, 112827, 54149,
    212161, 36181, 189138, 211365, 211879, 76467, 46487, 41612, 77064, 1982, 885, 33622, 8728,
    47982, 101427, 56064, 111342, 86216, 215135, 100781, 33288, 48863, 88916, 100885, 225905,
    180385, 214893, 135738, 101957, 133128, 127578, 111697, 3601, 46111, 109800, 226542, 96945,
    140822, 2940, 110203, 93173, 229015, 247681, 22864, 247622, 247704, 158342, 173938, 185876,
    73226, 224727, 226579, 68151, 226668, 150330]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [63806, 18335, 210828, 70603, 23925, 18464, 23983, 26182, 69057, 41323, 176251, 190384, 85520,
    24145, 24194, 113485, 100759, 74040, 135138, 112827, 78361, 193378, 105893, 125786, 111217,
    36181, 95979, 108069, 18718, 105958, 7797, 85711, 64079, 171431, 216079, 1982, 1032, 194776,
    113621, 64140, 151681, 175488, 41612, 33288, 77064, 19309, 64571, 41592, 189138, 1159, 109129,
    27834, 144416, 247508, 21327, 133128, 106200, 48863, 84978, 913, 36467, 48041, 48360, 1417,
    180385, 73750, 145027, 11859, 122035, 101957, 133756, 214899, 33677, 99797, 12097, 215135,
    102360, 142683, 142887, 57228, 77400, 247712, 129303, 151844, 83945, 47920, 8728, 8461, 47982,
    140516, 194848, 212368, 69342, 55220, 127578, 65582, 165495, 111697, 190561, 79413, 49034,
    24799, 49325, 56816, 145169, 50090, 65802, 150906, 145642, 102127, 96304, 11149, 112319,
    96554, 102370, 231538, 47105, 114641, 34694, 101828, 235611, 65978, 140327, 145443, 35687,
    226038, 187656, 247742, 57446, 84084, 199619, 215685, 57496, 37556, 160110, 12799, 95395,
    135605, 58826, 247448, 215989, 247622, 158342, 247747, 247774, 247788, 208238, 143255, 247564,
    247796, 223236, 247811, 153251, 185876, 210322, 73226, 138085, 247833, 151288, 194738, 247490,
    247853, 238472, 6896, 68151, 127693, 126469, 247869, 247875, 138655, 247897, 131279, 156218,
    131342, 247906]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47, 35455, 53857, 31151, 35931, 78304, 112806, 18691, 31255, 113546, 203656, 24499, 23990,
    35949, 29770, 27654, 18568, 462, 139961, 183189, 76484, 64169, 46487, 18540, 69607, 49933,
    10934, 176208, 64606, 34028, 71136, 76823, 111316, 41618, 215732, 69131, 183874, 101087,
    233710, 189511, 74176, 188733, 55237, 9503, 101010, 106646, 215115, 142547, 163805, 184310,
    247530, 149706, 70956, 5787, 147023, 23104, 208838, 247572, 192145, 225049]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 32786, 35931, 78666, 87384, 113546, 31255, 64169, 92414, 18568, 462, 27654, 210985, 95962,
    18695, 198444, 18540, 149241, 71707, 189706, 85614, 176208, 119933, 150392, 49933, 33040,
    43844, 71658, 133215, 135213, 19664, 77148, 34028, 33993, 891, 85920, 76823, 24394, 29747,
    100807, 20280, 183874, 176697, 36891, 9970, 184225, 9499, 101255, 1946, 187569, 184310, 10934,
    180608, 93116, 3797, 70956, 34797, 120136, 133433, 247433, 121114, 247930, 61363, 247466,
    247487, 164033, 225049]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35455, 31151, 78304, 204256, 27229, 105913, 212305, 95962, 112804, 205924, 46487, 139816,
    109467, 127030, 212161, 54149, 203656, 23990, 24499, 35949, 24676, 69317, 183189, 76467,
    43585, 76484, 18781, 43844, 203696, 200279, 215732, 225936, 233710, 27936, 109640, 101255,
    120619, 46111, 34252, 106523, 33993, 96017, 88916, 100885, 111316, 100807, 41618, 210985,
    101087, 36895, 133680, 55292, 101010, 106646, 215115, 34177, 49933, 210643, 173401, 125916,
    122456, 247530, 4178, 77277, 144354, 20173, 66919, 72733, 96945, 140822, 247937, 229263, 2940,
    34797, 22864, 247704, 158327, 147023, 247537, 81844, 103919, 194724, 247962, 247568, 104960,
    150330]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [87168, 32786, 35931, 26138, 78304, 212305, 30266, 105913, 95962, 112804, 27229, 126838, 121442,
    151667, 203656, 46487, 150392, 29683, 149241, 189706, 18781, 30364, 19829, 119933, 215732,
    203696, 24458, 8799, 120804, 210985, 142515, 33040, 18540, 43844, 19664, 34028, 107785,
    111316, 32924, 780, 133179, 160915, 133680, 48481, 151764, 128742, 151074, 57714, 27936,
    109640, 9110, 163804, 101255, 120619, 187569, 184310, 206866, 46111, 210017, 121114, 247974,
    137798, 158327, 103919, 247487, 35014]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [63806, 47, 193369, 32786, 70601, 23983, 70629, 111878, 18442, 53781, 92414, 71516, 188554,
    100431, 69180, 47503, 105870, 176251, 127064, 35931, 69057, 74025, 33195, 121794, 24194,
    33170, 74674, 31155, 88719, 95979, 26180, 189706, 47706, 163702, 149162, 150392, 43749, 30373,
    54039, 7797, 462, 149253, 54843, 183890, 27722, 211528, 198444, 189177, 167931, 88514, 32865,
    36314, 77148, 106200, 180426, 20280, 144127, 77064, 1982, 48251, 34028, 48160, 1415, 189113,
    189353, 19664, 19829, 54565, 183756, 1052, 69216, 211004, 161236, 135213, 76823, 1431, 119933,
    144387, 106154, 32924, 34125, 108248, 24577, 100988, 41592, 26553, 41612, 47920, 24403,
    189138, 27531, 69083, 112131, 29747, 27852, 136775, 77334, 182448, 127463, 101335, 166342,
    113829, 151764, 154726, 142423, 48695, 233609, 49238, 140071, 28464, 145319, 56325, 56881,
    25320, 203835, 215135, 189544, 79522, 79995, 96801, 4001, 89360, 28675, 131596, 2011, 156665,
    211825, 176975, 41463, 244735, 151862, 247984, 132630, 176663, 216139, 248009, 114176, 79638,
    37977, 55457, 77223, 189511, 142466, 106572, 101110, 36891, 160915, 235165, 36664, 134382,
    189531, 172685, 65582, 48528, 10105, 56011, 79774, 189417, 30609, 142515, 34168, 20517, 49156,
    161397, 189784, 135883, 27995, 66449, 248024, 75128, 190606, 184310, 188780, 28188, 56820,
    87710, 248043, 106823, 199557, 194277, 96304, 189279, 87714, 187699, 2536, 49515, 45557,
    248061, 93926, 80404, 119175, 37311, 145213, 42625, 184419, 3625, 216111, 89598, 189901,
    140327, 235541, 11456, 28789, 102478, 246587, 57496, 131734, 129294, 118616, 34797, 24914,
    128667, 94984, 45717, 49750, 58565, 2990, 1465, 83797, 155496, 28330, 1553, 79580, 181653,
    55147, 89059, 184023, 57667, 55154, 55175, 55907, 55532, 55222, 184245, 48978, 49860, 111130,
    111697, 79401, 200007, 34259, 135789, 72023, 34182, 140629, 223331, 129123, 225592, 145286,
    57808, 173475, 77374, 50183, 66660, 238217, 28608, 169689, 89357, 50378, 232647, 31693, 66828,
    20886, 24830, 96552, 142868, 99854, 75364, 235609, 65976, 69947, 102591, 165580, 57534, 57547,
    89767, 113334, 154871, 140916, 31971, 9045, 76311, 55191, 79413, 24799, 184373, 69761, 66421,
    187569, 9320, 20112, 145328, 33353, 99250, 248072, 129472, 248095, 67214, 233790, 223578,
    248108, 77836, 195897, 248125, 233876, 215981, 58940, 122875, 248137, 242361, 166605, 205445,
    184761, 173521, 146011, 166612, 235317, 59148, 248145, 166640, 166658, 80889, 191106, 195376,
    234010, 13406, 129688, 115253, 86717, 97282, 90754, 115314, 235343, 80955, 115356, 164426,
    4755, 13777, 210956, 248160, 129767, 137222, 72953, 248190, 205473, 170556, 123249, 248207,
    166871, 185005, 248217, 248231, 103082, 182660, 181932, 130118, 248245, 248270, 248274,
    134279, 248299, 119495, 234147, 243535, 51077, 67677, 247433, 121114, 38800, 81560, 185374,
    108415, 248312, 225689, 215238, 248326, 107176, 81594, 115892, 185485, 248346, 115915, 81685,
    103282, 248355, 248378, 248390, 236217, 236235, 248414, 137798, 224344, 247930, 248424,
    107977, 187808, 248445, 229059, 214989, 247747, 248461, 236341, 51703, 248473, 248482, 150971,
    103919, 191749, 195412, 189609, 178784, 246917, 153515, 51874, 126267, 119636, 51933, 186042,
    248499, 248517, 29204, 151288, 168084, 193484, 127378, 248529, 235203, 104251, 124544, 248551,
    208563, 61706, 188901, 208645, 248567, 6404, 180991, 209057, 52683, 248589, 131279, 6989,
    105057, 159051, 156222, 62482, 7180, 228255, 168789, 73423]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [248593, 247906, 188685, 221669, 248623, 248630, 97919, 110705, 248655, 105229, 82998, 194624,
    62668, 97942, 234774, 148394, 248667, 248677, 248688, 193543, 188913, 248719, 248723, 30194,
    17157, 248739, 225475, 175634, 248754, 248778, 194341, 189685, 192330, 154165, 91661, 179515,
    32576, 154193, 33492, 203224, 209316, 168186, 248799, 164528, 154251, 84952, 148578, 248805,
    248826, 117837, 214043, 194666, 35253, 248846, 63282, 192454, 148775, 248853, 100095, 125557,
    179690, 248873, 187156, 248886, 107607, 192505, 125600, 125656, 174800, 143937, 246349, 41020,
    105642, 83636, 248908, 26113, 248915, 159802, 105768, 214218, 165925]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [14, 33855, 7329, 18355, 35361, 68774, 23925, 78666, 47291, 60, 105876, 181041, 70648, 105893,
    18342, 24149, 87384, 88332, 18568, 85520, 189476, 8264, 83720, 63929, 27228, 31255, 29762,
    105958, 18540, 27654, 18695, 18586, 71707, 188543, 70674, 106175, 183871, 183874, 68915,
    74396, 151661, 88030, 8603, 32848, 34093, 29975, 113621, 188257, 78361, 69194, 64388, 1159,
    131636, 100807, 7710, 19354, 47751, 66324, 189395, 184225, 136374, 48589, 66410, 10183, 1910,
    101971, 85614, 47908, 45815, 133215, 92814, 7658, 181292, 101066, 77099, 106109, 74882, 8122,
    100104, 110849, 19404, 45711, 33642, 189156, 151754, 101957, 172102, 2262, 127578, 184056,
    10774, 71159, 111990, 21349, 44137, 145057, 142405, 215109, 184074, 101255, 37639, 173401,
    190619, 129145, 50090, 114325, 122526, 75209, 2492, 34572, 193654, 195631, 96786, 11202,
    95132, 180608, 118464, 26832, 182577, 211460, 248928, 57151, 93116, 142901, 127277, 184471,
    156905, 136721, 70956, 98877, 235198, 110318, 5689, 130514, 111799, 185744, 174113, 164986,
    165358, 82416, 186673, 159099, 248945, 193939, 247343, 186756]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [47310, 176448, 47371, 69552, 171430, 765, 24352, 7747, 47410, 181435, 35480, 24053, 41359,
    76484, 176208, 48110, 34109, 599, 47670, 106052, 64169, 42851, 33288, 68953, 27834, 96148,
    121988, 190654, 96771, 77717, 44317, 13147, 182022, 126948, 187976, 189619]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [181185, 23895, 188525, 78332, 47310, 43585, 106052, 76484, 24061, 68940, 33288, 7747, 176448,
    24452, 127083, 71982, 36899, 106928]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [181185, 78332, 176462, 43585, 210828, 35480, 188525, 176208, 108069, 34109, 180318, 106052,
    33288, 8163, 891, 164805, 169569, 150494, 145169, 102360, 72641, 89633, 248971]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [181185, 78332, 176462, 43585, 210828, 188525, 108069, 34109, 24061, 151449, 68940, 33288,
    107785, 25015, 891, 151681, 127083, 145169, 34673, 102360, 220133, 72633, 89633, 248978]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [14, 33853, 181185, 7329, 18355, 188525, 26173, 78666, 47291, 105876, 27622, 105831, 27243,
    181490, 125773, 27228, 8352, 83720, 63929, 176462, 18464, 100464, 7589, 171430, 18342, 87384,
    47371, 27654, 18568, 88030, 76490, 34015, 78361, 188543, 43641, 151681, 24452, 71707, 106175,
    47008, 70674, 24061, 47751, 69194, 64388, 8872, 106109, 68953, 188257, 189395, 127083, 108233,
    68940, 92814, 7658, 181292, 70784, 107785, 25015, 151729, 891, 71919, 55004, 19719, 45711,
    27894, 66324, 189382, 77346, 113733, 184225, 126706, 71982, 36899, 184056, 21349, 49886,
    156640, 131553, 21391, 206708, 20676, 125916, 108613, 65849, 96786, 183032, 180608, 118464,
    26832, 220133, 182577, 127277, 234141, 235198, 121606, 103092, 51040, 249004, 249021, 110318,
    5689, 185744, 235364, 235097, 165358, 147707]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [23895, 23925, 78332, 47310, 53923, 106052, 1159, 25030, 29762, 7747, 205783, 248978]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [47228, 60, 23895, 47310, 88332, 53933, 36043, 68990, 27481, 151449, 187522, 189432, 21400,
    199940]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [210828, 23925, 68774, 78332, 63905, 53933, 108069, 151449, 101957, 199940, 129145, 102360,
    72633, 248978, 60800]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [47228,78332,63905,53933,151449,199940,129145,207823]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [18335, 14, 33855, 26138, 188525, 23925, 68774, 210828, 63905, 105893, 83720, 95962, 24352,
    190160, 85520, 78422, 78361, 18911, 54100, 43585, 88030, 134353, 18464, 105978, 180281,
    105954, 35480, 108069, 18540, 120804, 34105, 113621, 29975, 780, 68915, 83945, 113725, 194830,
    144416, 71658, 65410, 891, 1032, 27834, 34066, 131636, 48041, 151681, 118543, 142405, 37639,
    28456, 107852, 43844, 8603, 20251, 64388, 48863, 107785, 135260, 24394, 71915, 48360, 189156,
    27894, 9444, 36644, 169569, 101957, 127578, 19942, 151074, 135793, 41472, 142548, 163804,
    101255, 129145, 84784, 169776, 50064, 205783, 107883, 125871, 102127, 95070, 109221, 46103,
    102360, 72237, 4202, 142683, 72633, 102370, 89633, 3797, 42933, 99222, 50500, 136748, 90404,
    95395, 75394, 51057, 247974, 248978, 130514, 158342, 23104, 249027, 193821, 222736, 247487,
    191826, 227762, 147479, 138851, 193939]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [18355, 76163, 18342, 181041, 35361, 24149, 78666, 18695, 71707, 112804, 27654, 64079, 47291,
    194389, 151661, 64571, 87384, 43131, 19354, 183874, 133215, 33288, 184225, 10824, 180608,
    118464, 26832, 246637, 220133, 72641, 93116, 142909, 120136, 107063, 110318, 249055]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [181185, 18355, 18695, 71707, 27654, 18342, 105876, 76490, 47291, 87384, 194776, 24452, 68940,
    70784, 113708, 151449, 66324, 101426, 184225, 127083, 199940, 180608, 118464, 26832, 220133,
    93116, 142909, 57214, 235198, 110318, 60800]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [76163, 35361, 190384, 68830, 181041, 41321, 78666, 112804, 203656, 151661, 87384, 106052,
    46495, 64571, 19309, 73750, 77241, 54386, 69628, 33288, 1169, 46925, 48150, 8189, 36467,
    73586, 113708, 43990, 47982, 65433, 69125, 121961, 140516, 160393, 101426, 214899, 120619,
    155530, 220133, 72641, 93116, 89809, 186023]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [76163, 68830, 18342, 41321, 18586, 128520, 105876, 112804, 106052, 71707, 78666, 85614, 73750,
    47291, 203656, 76490, 87384, 46495, 43131, 109877, 113708, 24452, 49743, 1169, 70784, 211888,
    8189, 1348, 48309, 19309, 65433, 69125, 77241, 144977, 101426, 142823, 168284, 206708, 135541,
    173399, 199940, 155530, 11167, 26832, 220133, 142909, 57214, 67095, 28910, 93173, 237276,
    110318, 60800, 224305, 60827, 191679, 126243, 234357, 7046, 121426]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [18335, 63845, 214872, 18355, 18372, 26138, 188525, 210828, 68774, 78666, 18342, 47291, 63905,
    105876, 85520, 43585, 27228, 24096, 131351, 85549, 47320, 109136, 18464, 95962, 87384, 190411,
    105831, 7453, 88030, 76490, 29683, 18595, 43131, 18586, 120804, 98706, 42382, 24452, 113621,
    194776, 47761, 151661, 43844, 7658, 83945, 131636, 151681, 151449, 26401, 71658, 73731, 92814,
    1169, 70784, 211888, 48143, 189857, 65410, 891, 113708, 27834, 1348, 48358, 48309, 249069,
    127083, 108233, 219054, 199940, 26832, 220133, 106939, 198495, 114662, 89633, 47914, 68940,
    131778, 33993, 107785, 135260, 24394, 19704, 71919, 85211, 150738, 113725, 189156, 223122,
    32960, 235520, 140122, 84721, 140448, 211570, 66302, 233711, 27894, 3071, 144977, 66324,
    140540, 184229, 133680, 169619, 235260, 151074, 215109, 156640, 211610, 101513, 173399,
    101520, 197505, 135863, 49210, 76321, 20106, 37095, 189491, 161785, 20676, 108589, 89257,
    50056, 149568, 129145, 21567, 102127, 95047, 109221, 183030, 46111, 20870, 102360, 228601,
    112349, 140726, 151089, 166434, 2890, 161872, 120068, 142909, 57214, 99174, 232915, 3797,
    58799, 126089, 41851, 155583, 50500, 72298, 136748, 33369, 231613, 76632, 249087, 77851,
    233905, 195940, 212774, 235178, 234141, 235198, 39219, 248978, 60800, 224305, 236324, 153349,
    138836, 237944, 7046, 211704, 161263, 249101, 105425]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [33853, 14, 181185, 23927, 47008, 83720, 18695, 108069, 68990, 71707, 27654, 101957, 118464,
    34673, 72633, 129047, 182577, 93116, 110318]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat := [33853,47228,181185,26173,47008,83720,68915,203696]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [14, 76163, 23927, 105913, 105, 54100, 83720, 35480, 68830, 24352, 68915, 105893, 78361, 109877,
    135100, 46495, 26337, 89151, 64897, 76269, 19309, 65433, 79083, 1544, 128958, 211537, 156672,
    21332, 101654, 84784, 136566, 72633, 129047, 96037, 49743, 215550, 103480, 110318, 60827,
    191679, 249111]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [181185, 76163, 23927, 105, 63815, 18417, 46495, 84637, 68915, 53933, 19439, 27263, 27350,
    89151, 64897, 68990, 25015, 47998, 131435, 975, 76269, 65179, 211537, 156672, 1697, 113800,
    21332, 198883, 118464, 136566, 211053, 193726, 115097, 225711, 103480, 187173, 236848, 249133,
    95803]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [33855, 14, 78304, 210828, 23925, 204256, 105851, 203646, 26182, 69057, 76467, 30264, 203656,
    204520, 244, 41323, 27229, 105913, 210846, 350, 26227, 18718, 78361, 64079, 31155, 69180,
    76490, 24194, 108069, 46487, 212161, 225955, 111235, 109001, 24185, 225922, 8080, 47429,
    47521, 199250, 134424, 47593, 112827, 194776, 678, 120442, 74040, 85711, 203695, 77132,
    188257, 209836, 73750, 64571, 831, 19619, 216079, 65418, 64637, 84978, 200279, 19309, 26553,
    70970, 109131, 100104, 36467, 100960, 64921, 211365, 47982, 36125, 100781, 106523, 19061,
    215732, 54698, 885, 164805, 88916, 49839, 222419, 54386, 1159, 8163, 25005, 30813, 171444,
    8461, 150738, 172093, 140516, 101110, 36895, 194856, 206854, 55220, 172541, 19942, 55615,
    165495, 161536, 55669, 215115, 131917, 65586, 79425, 9091, 109640, 9108, 36980, 27834, 74176,
    247508, 20403, 109895, 26742, 9980, 101957, 214899, 189531, 231030, 113829, 142515, 150760,
    41472, 56101, 210643, 20552, 194213, 101971, 214407, 188780, 50603, 188819, 145307, 151997,
    96703, 75177, 77391, 108634, 215135, 3962, 92976, 200789, 149622, 45557, 215143, 66666, 65915,
    190785, 50309, 57961, 50325, 84856, 80082, 156990, 31672, 80143, 86397, 20842, 58025, 86408,
    58658, 77638, 93974, 3601, 46111, 211053, 102370, 31709, 227119, 101828, 114465, 134262,
    93855, 233655, 69981, 35687, 165544, 25500, 43282, 96945, 140822, 226038, 114538, 2940, 38034,
    110203, 145528, 156891, 22231, 194798, 89809, 50547, 2954, 98873, 154759, 28464, 152224,
    249144, 206866, 119155, 194446, 79932, 125916, 127773, 86216, 99797, 77372, 106857, 156446,
    238217, 50755, 57938, 194419, 37739, 118571, 87214, 99028, 37769, 28685, 155654, 50390, 74460,
    102281, 177109, 135972, 212640, 57011, 189292, 136077, 12391, 194076, 102360, 142683, 72641,
    101822, 57174, 34351, 129253, 109800, 132026, 69933, 57273, 215668, 145443, 210693, 77400,
    66919, 233666, 136160, 66945, 207035, 44281, 66962, 84084, 156738, 101881, 96043, 106471,
    155579, 77767, 21137, 10563, 93173, 136293, 113334, 67640, 219123, 81367, 249160, 224101,
    75655, 60188, 130120, 123660, 249174, 81464, 249186, 113004, 249210, 249224, 60319, 130208,
    108708, 130248, 246702, 185403, 115852, 86767, 219912, 215258, 249232, 170778, 248346, 249249,
    249268, 158071, 249286, 249304, 178353, 178405, 39073, 14914, 249314, 158218, 208004, 249339,
    249353, 175587, 15015, 249375, 224307, 22864, 213219, 227496, 208138, 247704, 249379, 158327,
    158342, 150318, 25923, 15171, 249400, 120227, 249414, 228693, 249426, 247537, 61178, 116305,
    235354, 147053, 210326, 249441, 246144, 218732, 202244, 160253, 227668, 249469, 73226, 147169,
    208352, 204030, 241530, 249479, 202300, 249502, 193821, 103939, 215383, 249516, 150028, 61532,
    112577, 211671, 104054, 193484, 226320, 249525, 249538, 52243, 249564, 211809, 249574, 246210,
    213589, 249584, 249606, 247087, 229432, 193891, 150707, 249618, 42059, 249642, 45198, 208756,
    249655, 147785, 249670, 249692, 46314, 40012, 202683, 70430, 68151, 147946, 134193, 46900,
    228039, 249708, 224907, 35014, 249725, 188039, 143689, 189048, 30163, 226668, 138674, 209000,
    158940, 148058, 40271, 71435, 104960, 105027, 249729, 249749, 143745, 32492, 209088, 228175,
    40417, 213702, 47188, 211696, 150330, 209129, 215452, 249764]
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [18335, 63806, 188525, 74670, 35455, 68772, 7326, 108090, 7408, 70631, 189635, 64140, 24499,
    43585, 212305, 83722, 105895, 180281, 68880, 190384, 43839, 176208, 18686, 106052, 112806,
    139993, 127030, 31257, 109467, 100704, 163702, 78732, 205924, 125786, 27282, 33879, 194830,
    24676, 19354, 69317, 8931, 19244, 30434, 33189, 225905, 73611, 216041, 168945, 200049, 48150,
    19704, 29975, 226001, 42851, 64775, 176486, 108250, 99728, 19934, 3132, 246613, 106208, 33622,
    74396, 34130, 100885, 135309, 121961, 77216, 193642, 133831, 172102, 166344, 111990, 56045,
    176994, 111342, 235279, 31832, 111149, 9213, 87486, 65324, 34377, 223525, 135567, 215685,
    34756, 136283, 67154, 135605, 101066, 92566, 1095, 135260, 19375, 26721, 43947, 1052, 194389,
    48360, 46839, 41618, 1417, 214893, 101427, 149378, 172684, 79774, 106646, 189417, 30609,
    57714, 211028, 56092, 49933, 79451, 55710, 128782, 129123, 58599, 249787, 211085, 92884,
    12081, 56862, 12097, 129013, 114272, 149595, 173157, 2780, 110109, 3691, 75364, 77669, 58256,
    164234, 161889, 140758, 77277, 34252, 226023, 187656, 25565, 85199, 42913, 144145, 131734,
    11673, 41440, 194308, 132714, 200996, 4254, 80245, 57548, 50895, 66144, 22243, 151844, 140916,
    87883, 50951, 229015, 130137, 185303, 247681, 152922, 25873, 118870, 216003, 161051, 216095,
    221211, 226210, 103761, 215867, 214628, 187871, 213392, 226313, 224748, 215901, 229074, 52106,
    226579, 205049, 213625, 228744, 40165, 169063, 247248, 247869, 186575, 16650, 226595, 188067,
    153756]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [71516, 64377, 127064, 205229, 189697, 43707, 180271, 111217, 142111, 35480, 8136, 31151, 53857,
    181410, 24352, 182300, 183189, 85520, 35945, 24145, 105978, 211004, 74, 33170, 149234, 135043,
    870, 76823, 975, 189156, 225936, 206414, 56064, 223456, 3650, 46189, 88022, 106124, 181057,
    111316, 135276, 92501, 19217, 189846, 9937, 154719, 101161, 140606, 101010, 9625, 50064,
    87710, 152006, 122505, 102399, 136135, 136855, 57458, 11635, 80699, 11709, 26541, 70956,
    90404, 249805, 229266, 224459, 224525, 67905, 249815, 164009, 226408, 29355]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [35361, 71516, 127064, 35480, 205229, 68915, 31151, 183189, 24352, 85520, 24145, 105978, 7876,
    190160, 78964, 182419, 189156, 189846, 33170, 88022, 47908, 48863, 33993, 8189, 54809, 76823,
    975, 101087, 9937, 101010, 44665, 193726, 1982, 43961, 106124, 111316, 92501, 225936, 203696,
    193404, 133680, 140619, 129108, 109529, 120619, 50064, 87710, 122505, 141975, 90272, 229263,
    109850, 46189, 90404, 22742, 227462, 229266, 224525, 150971, 67905, 249831, 246937, 147479,
    226358, 247568, 167411, 208981, 29355]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [76163, 64377, 24073, 189697, 43707, 182300, 200306, 205229, 24352, 42815, 31151, 142111, 30279,
    181410, 8136, 19183, 206414, 205999, 211004, 74, 182419, 181057, 135043, 19217, 47348, 106303,
    8189, 111316, 33311, 47820, 120804, 55532, 56064, 176832, 199620, 18808, 43961, 870, 87414,
    8436, 135276, 100989, 225936, 154719, 26620, 101010, 212574, 74735, 101491, 9625, 65732,
    249851, 57079, 136135, 57458, 219074, 199346, 26541, 191622, 215842, 248461, 111506, 213444,
    249815, 164009, 147479, 208981]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [46, 64377, 64082, 35480, 24352, 181410, 74, 78964, 19183, 24073, 30279, 88022, 63981, 206414,
    203696, 19217, 47820, 120804, 48863, 33993, 182419, 8436, 111316, 193726, 18808, 43961, 8189,
    54809, 181057, 975, 189156, 206419, 55532, 133680, 79372, 77484, 101491, 50064, 212436, 57079,
    89633, 26541, 34774, 249861, 22742, 191622, 103919, 249831, 164009, 147479, 208871, 229114,
    249874, 16914, 29355]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [18335, 63806, 188525, 26138, 68772, 63905, 68830, 70631, 24352, 83722, 189706, 212305, 43585,
    68880, 68915, 118316, 127030, 30297, 151667, 105978, 35480, 189635, 112804, 109467, 100704,
    78964, 95962, 106052, 43839, 100551, 54100, 43790, 18686, 163702, 194830, 48863, 48041,
    216041, 120804, 18781, 135184, 168945, 33993, 43961, 8189, 1052, 19354, 48150, 83945, 182419,
    108248, 71915, 246613, 135793, 109529, 66398, 42851, 1982, 107785, 47920, 1032, 34066, 48360,
    1417, 203696, 29975, 76876, 129108, 114034, 57714, 156690, 111149, 193426, 155530, 129145,
    149606, 11149, 58256, 92788, 193726, 34377, 247937, 102566, 135605, 41592, 54809, 913, 54588,
    975, 36644, 2187, 212368, 172102, 133680, 69342, 190561, 189409, 142405, 24799, 9141, 120619,
    20575, 129123, 89259, 131950, 88592, 119984, 232675, 129013, 233722, 20715, 77543, 145190,
    11361, 2780, 136096, 3691, 20955, 136619, 150459, 89633, 57228, 102478, 78502, 156866, 209961,
    226023, 249903, 41797, 11607, 199346, 11673, 194308, 80245, 99250, 151844, 58510, 149759,
    13147, 232729, 249916, 22742, 51057, 120748, 121108, 247448, 216003, 161049, 247747, 153150,
    249922, 247564, 249944, 103838, 103919, 143419, 249027, 194724, 247833, 249831, 147479,
    249967, 247490, 230885, 249973, 247869, 138598, 186575, 249997, 188067, 208981, 138690,
    250002, 153732, 29355]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [7326, 74670, 35361, 181041, 71516, 127064, 190384, 95979, 105893, 183189, 88022, 139993,
    100759, 125786, 190160, 7876, 30279, 180281, 78732, 27282, 24676, 69317, 205924, 33170, 85520,
    33189, 64140, 19829, 180385, 176486, 194389, 225905, 71953, 121961, 127578, 128742, 235279,
    87710, 77277, 101066, 77064, 99728, 100885, 111316, 92501, 43939, 113670, 188696, 77216,
    193642, 133831, 101427, 3132, 166344, 188338, 111697, 79774, 111342, 9213, 50627, 249787,
    110109, 114633, 21958, 28828, 65324, 149299, 34252, 226542, 247712, 141975, 90272, 46189,
    77788, 247681, 250027, 215989, 103761, 150971, 67905, 246937, 147462, 158702, 40165, 247248,
    131342]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [45425, 76163, 78666, 70603, 35361, 190384, 74027, 127064, 95979, 105893, 71516, 118279, 127011,
    135138, 180281, 88022, 139961, 31378, 135048, 176251, 74077, 64140, 43844, 113708, 194389,
    54894, 113621, 188696, 69131, 180385, 142466, 76385, 63981, 106200, 46925, 64897, 19829,
    100885, 76269, 47805, 71953, 121961, 11859, 160915, 55191, 172685, 127578, 209856, 128742,
    111697, 151074, 106666, 1872, 135541, 101255, 87710, 184419, 206823, 187712, 248414, 78135,
    153575, 147462, 126475, 250039, 131342]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [46, 7326, 7408, 74670, 78666, 35361, 105895, 64082, 121819, 74758, 180281, 30279, 78732, 27282,
    73611, 71783, 24073, 150392, 19183, 205924, 33189, 88022, 18808, 63981, 24966, 3132, 57079,
    200049, 46925, 19375, 33622, 26721, 100885, 43939, 194389, 24458, 206419, 193642, 133831,
    101427, 149378, 172684, 30609, 211036, 211590, 111342, 235279, 9172, 55710, 249787, 149595,
    206823, 26541, 185303, 247685, 213392, 227720, 52106, 158702, 68321]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46, 76163, 78666, 35931, 45769, 121819, 74758, 18808, 88719, 24073, 19183, 188696, 71783,
    95979, 64086, 219021, 63981, 135048, 27594, 176251, 200049, 43679, 113708, 139961, 3132,
    76385, 47914, 46925, 77064, 64897, 34125, 27531, 109870, 135260, 19829, 33622, 44097, 73586,
    69083, 113670, 65433, 206419, 48507, 209856, 128742, 206688, 56035, 79770, 189432, 55706,
    203809, 99821, 206823, 57079, 50500, 26541, 77788, 119769, 248414, 173072, 227720, 250059,
    110504, 250072, 126475, 16914, 250091]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 18335, 76163, 74670, 7326, 68772, 7408, 74, 24073, 118316, 70629, 63981, 24945, 43585,
    105868, 26201, 27421, 64377, 68880, 212313, 105895, 189635, 30279, 85781, 31257, 215717,
    43928, 112804, 7771, 200140, 27282, 100551, 205924, 64082, 111897, 19183, 19354, 47820,
    181410, 73611, 19458, 206414, 142111, 259, 216041, 8189, 43947, 120804, 18808, 48150, 19375,
    214893, 48161, 870, 182419, 8436, 26721, 8123, 89013, 100989, 113670, 55532, 24746, 215467,
    69200, 43961, 87414, 64775, 99728, 100885, 135309, 33311, 19290, 140110, 7705, 19217, 133831,
    19934, 79372, 26620, 3132, 149378, 109907, 114044, 31832, 74735, 200563, 9172, 9213, 207079,
    140704, 136495, 127920, 21154, 189141, 1278, 106303, 106208, 24966, 8956, 71136, 181057,
    34130, 1032, 54588, 32848, 48399, 46839, 101427, 192792, 226001, 172684, 209856, 166344,
    56035, 101477, 211590, 111342, 235279, 212574, 128863, 109183, 79451, 49942, 128782, 57764,
    65732, 96250, 156429, 21536, 212436, 211085, 181731, 92884, 200750, 114322, 203834, 122526,
    37240, 207023, 72512, 122155, 77597, 41710, 37799, 161693, 80511, 222486, 57029, 215750,
    74532, 144350, 173517, 102854, 122550, 2780, 3691, 151089, 212360, 89633, 102474, 215685,
    144371, 132714, 26541, 200996, 66144, 22243, 151844, 128667, 158124, 204951, 121230, 215833,
    103433, 39185, 191622, 216003, 216095, 248461, 215867, 214628, 229465, 213367, 187871, 213392,
    227720, 224688, 208449, 213444, 164009, 215901, 52106, 147479, 226579, 158702, 138270, 250111,
    107330, 52472, 52562, 213625, 213662, 208871, 124820, 229114, 82948, 216503]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [63806, 35455, 189697, 53827, 42815, 74758, 163702, 47348, 176208, 18686, 24509, 83722, 120547,
    135043, 205999, 205229, 106052, 128675, 29975, 43707, 135276, 154719, 127562, 101010, 101491,
    49933, 9625, 110109, 50895, 25873, 215988, 143419, 229078, 228744]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [63806, 26136, 74758, 163702, 42815, 43131, 176208, 83722, 18686, 188525, 106052, 29975, 71783,
    206419, 46925, 135260, 54809, 101491, 77669, 150463, 144145, 41440, 25873, 161051, 103919,
    250122, 205588]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [63806, 26136, 35455, 35931, 189697, 53827, 74758, 42815, 24509, 47348, 43131, 120557, 135043,
    156605, 18686, 88573, 205999, 206419, 71783, 106314, 88893, 100788, 33634, 127562, 212545,
    189417, 101491, 37439, 3721, 215988, 215842, 61957, 205588]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [30240, 26136, 53827, 35931, 35480, 74758, 78666, 46797, 106052, 42815, 132862, 27594, 47348,
    43131, 74084, 215093, 144280, 71783, 156605, 100788, 127562, 181450, 88573, 24232, 88893,
    206419, 1676, 136369, 212545, 101491, 155636, 21749, 206823, 37439, 37589, 15002, 156139]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 76163, 78332, 26136, 7326, 68772, 78666, 68830, 47245, 35931, 24073, 24352, 26201, 70629,
    212313, 68880, 43585, 24945, 74758, 18808, 112804, 35480, 183820, 30279, 63981, 43131, 74084,
    532, 7771, 259, 111895, 100551, 19183, 71783, 121819, 206472, 135100, 47670, 64086, 73603,
    171861, 132862, 27594, 106052, 47820, 200049, 181450, 46925, 48150, 8189, 183898, 119279,
    19354, 120804, 19375, 113670, 206419, 55532, 43679, 131452, 87414, 8956, 31395, 913, 89013,
    19757, 33993, 43961, 107785, 109870, 182419, 8436, 44097, 43986, 7705, 86040, 79770, 114044,
    30609, 24799, 9141, 1889, 173399, 21749, 250130, 50832, 122550, 57079, 89641, 48863, 106208,
    64897, 33622, 41618, 175005, 200660, 133680, 172684, 209856, 166344, 55628, 211036, 101477,
    211590, 111342, 109529, 109183, 55710, 120619, 9213, 155621, 155530, 65751, 92884, 99821,
    154783, 89308, 84834, 37710, 154652, 30467, 250157, 44492, 80390, 173177, 37240, 77597,
    211625, 212463, 49629, 37799, 232968, 90066, 96837, 57025, 144350, 173517, 102854, 127920,
    11361, 160703, 11378, 206823, 2780, 136096, 3691, 136619, 216733, 102474, 129294, 102566,
    11673, 34756, 29924, 144371, 26541, 86140, 58510, 149755, 211766, 146794, 60457, 146822,
    167057, 236067, 134126, 215272, 115937, 233019, 103433, 22857, 161049, 248461, 227720, 247833,
    52106, 208545, 6472, 52430, 39836, 132494, 250111, 217595, 227932, 208871, 250072, 174362,
    229114, 250091]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [63806, 18335, 74670, 188525, 105895, 7408, 64377, 27282, 18686, 68915, 205924, 216041, 181410,
    118316, 43939, 29975, 136283, 106303, 24966, 181057, 46839, 100989, 133831, 24746, 19934,
    79372, 149378, 56035, 31832, 128863, 49942, 96250, 193726, 215685, 21154, 216095, 214628,
    250122, 215901, 158702]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [63806, 18335, 188525, 88719, 74674, 154, 189706, 190411, 54100, 176251, 68915, 219021, 119257,
    45788, 118316, 139961, 41592, 24966, 204413, 34125, 71915, 109877, 73586, 113725, 46839,
    128742, 206688, 79401, 205363, 155636, 212474, 20955, 90203, 206966, 107033, 77788, 11804,
    248414, 208040, 216095, 247747, 173072, 103838, 153362, 208437, 205053, 126475]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [30240, 74670, 154, 105868, 200140, 64377, 200257, 46797, 71517, 105895, 205924, 219021, 42815,
    215093, 150407, 7408, 19458, 206414, 45788, 133831, 181410, 118316, 204413, 870, 24555,
    149378, 55277, 87601, 48161, 24966, 69200, 26712, 88573, 206395, 24232, 33311, 46839, 100989,
    156674, 1676, 19934, 79372, 49003, 205363, 128863, 215649, 21536, 181731, 155636, 3324,
    197552, 80446, 41710, 215159, 212474, 215685, 35713, 37589, 158124, 204951, 118821, 216095,
    214628, 208437, 158702, 213675, 167552]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [30240, 18335, 143, 88719, 105868, 154, 189706, 64377, 74674, 200257, 190411, 200140, 71517,
    219021, 27460, 7718, 206414, 7408, 181410, 68915, 68852, 118316, 204413, 206395, 139961,
    88871, 24966, 34125, 1215, 24555, 24232, 46839, 100989, 76269, 45788, 156672, 1676, 79372,
    205363, 9598, 206708, 21536, 155636, 140268, 20753, 215159, 121052, 90203, 107033, 37589,
    11804, 204951, 118802, 118821, 208040, 208437, 126475]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [18335, 46, 76163, 214872, 26136, 68830, 63883, 131351, 7348, 26180, 88719, 27229, 190411,
    105870, 24525, 350, 100431, 189706, 105913, 78666, 24352, 30264, 76490, 107763, 68915, 76467,
    74674, 31155, 92414, 95962, 70629, 176251, 144891, 635, 171431, 27460, 7718, 74084, 139961,
    54100, 19183, 159844, 8842, 206435, 35595, 189353, 76208, 79083, 211384, 175450, 47027,
    219021, 107785, 34125, 180347, 65433, 144110, 48863, 33993, 1290, 1169, 46925, 48358, 211336,
    211528, 43844, 64897, 8436, 190269, 24577, 19309, 151461, 188717, 135260, 33622, 113708,
    131435, 150738, 43990, 76269, 77148, 109129, 113725, 69216, 83945, 70968, 8189, 913, 33634,
    71658, 182419, 24394, 131778, 73586, 19757, 235528, 1526, 144134, 140439, 2071, 136326, 34295,
    152390, 119734, 205361, 128870, 135541, 121988, 173399, 37258, 36755, 211625, 90032, 72610,
    50832, 90081, 72641, 145430, 10452, 193726, 11456, 180634, 69945, 71946, 140122, 211833,
    169524, 2053, 248009, 21248, 77241, 142466, 74176, 36895, 194856, 65540, 79401, 235260,
    151074, 79770, 142515, 128087, 131917, 211590, 34182, 109183, 163804, 211610, 20552, 10202,
    1889, 20575, 240734, 135863, 200718, 83846, 189776, 49210, 145128, 107837, 200598, 106695,
    250161, 248024, 113233, 194938, 9824, 80632, 37095, 50056, 206866, 79870, 156716, 84784,
    96271, 194910, 211916, 102127, 242346, 56881, 28020, 145190, 233636, 2650, 49593, 210002,
    46083, 211454, 250188, 87236, 100311, 37845, 102854, 46111, 11365, 72237, 206823, 211053,
    212495, 31721, 250202, 219828, 134262, 89633, 215668, 126089, 106471, 102591, 11673, 10563,
    77788, 12820, 49743, 2967, 98873, 11828, 108506, 223122, 77223, 27894, 140540, 189382, 77346,
    127083, 36664, 133680, 140580, 9533, 9078, 10146, 9091, 9143, 2371, 206708, 3269, 37005,
    72395, 32992, 142601, 41428, 48760, 9306, 204708, 92578, 206630, 11922, 155621, 69439, 89257,
    65751, 21533, 75164, 92927, 31877, 233720, 20713, 25322, 21749, 232968, 161704, 72561, 3531,
    237990, 96540, 12417, 228601, 149687, 102370, 166434, 34351, 3734, 166157, 129294, 11706,
    11743, 107063, 140886, 136293, 94502, 75394, 55129, 65153, 36644, 206852, 69342, 21332,
    209856, 25152, 9110, 55300, 33030, 151089, 76616, 95395, 248095, 13155, 77812, 190922, 215771,
    122796, 201131, 250216, 93278, 250228, 115012, 212727, 157110, 250247, 134630, 207189, 115097,
    166577, 115121, 212776, 250259, 229538, 169011, 59300, 73843, 250274, 250290, 250318, 214934,
    211104, 250331, 75537, 201418, 137008, 137044, 212907, 97420, 215700, 211716, 250347, 137082,
    173233, 250356, 157427, 42729, 166763, 250382, 177785, 76645, 184917, 133376, 250398, 91022,
    229940, 210956, 250414, 250423, 215809, 13837, 129820, 38503, 91047, 235991, 157611, 250433,
    250452, 250474, 129899, 5021, 243084, 146480, 250493, 38725, 250498, 70256, 172212, 191419,
    130073, 146635, 14763, 211124, 185570, 250518, 130394, 115937, 236978, 185652, 250534, 51557,
    250548, 248978, 73125, 214989, 161049, 175973, 250560, 120227, 147146, 130768, 103838, 51772,
    248492, 5994, 204030, 185968, 143423, 249027, 250576, 175268, 29198, 15571, 51933, 224686,
    153575, 250059, 226313, 247487, 234312, 234330, 210385, 250601, 134840, 193484, 226322,
    250620, 234436, 247490, 247372, 132473, 39819, 250631, 229432, 193895, 250649, 208703, 132494,
    39849, 82529, 104421, 247099, 124698, 208812, 250667, 250679, 250690, 131059, 39972, 205573,
    104551, 205053, 250708, 250735, 250742, 110491, 250760, 109430]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [250771, 127414, 236434, 239390, 250794, 250072, 126475, 23260, 6916, 248579, 250808, 7046,
    211704, 202897, 131342, 150330, 213748, 216501, 7180, 209131, 121418, 127445, 7251, 249764,
    139018, 105110, 250817, 188685, 62576, 52946, 172395, 250847, 29416, 153927, 117552, 250862,
    182736, 163005, 209212, 174518, 174579, 213955, 40520, 174609, 17373, 250864, 237012, 174629,
    159386, 167776, 105321, 63135, 236683, 216513, 107475, 95731, 91843, 45356, 125364, 125389,
    40634, 235438, 250892, 35229, 218056, 236815, 249101, 226459, 248846, 23567, 105425, 250905,
    236837, 194764, 117930, 17677, 209480, 174780, 182836, 250920, 246600]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [63806, 33855, 14, 70603, 210828, 68772, 23927, 188525, 18464, 112804, 41321, 95979, 69057,
    212161, 43585, 35543, 35480, 7797, 64254, 85520, 46495, 109136, 63905, 112827, 203656, 100547,
    78361, 106052, 63981, 113621, 77128, 120804, 47805, 73750, 24194, 41592, 100988, 216079,
    135793, 47914, 20243, 27531, 1032, 36467, 71915, 109877, 48041, 135184, 140516, 19942, 128142,
    72633, 112349, 135213, 106200, 1982, 19061, 65418, 54698, 19829, 27834, 69083, 211365, 1417,
    83825, 144416, 160915, 149381, 172685, 128742, 161536, 129108, 55669, 79413, 72023, 37639,
    120619, 28456, 129123, 50603, 155530, 28188, 129145, 87702, 96304, 183030, 3601, 161841,
    42625, 102360, 101822, 132026, 120068, 102478, 94943, 3797, 95335, 85044, 50500, 93173, 99250,
    140909, 31971, 224307, 248414, 213219, 231089, 158342, 153362, 215362, 103939, 248499, 147479,
    6896, 250039, 68321, 215452, 247906]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [32786, 78304, 212305, 23983, 204256, 83720, 35931, 105893, 180281, 135100, 45769, 88030,
    108069, 19354, 1052, 29975, 34168, 41612, 34028, 1159, 48160, 8163, 25005, 43961, 1431,
    119933, 34066, 29747, 20280, 975, 24452, 127578, 101011, 142405, 150760, 109640, 193426,
    199940, 28464, 99821, 142683, 94480, 209142]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32786, 23983, 63815, 83720, 43131, 119257, 105829, 105893, 108069, 27594, 35931, 43679, 29975,
    154, 180281, 33195, 45769, 88030, 18586, 119933, 131636, 69125, 2990, 41612, 26337, 48160,
    189857, 1348, 1052, 20280, 48309, 24452, 175005, 135718, 184245, 166342, 151764, 101011,
    156640, 34168, 199940, 10945, 155644, 11167, 142683, 220133, 57214, 22150, 90404, 72831,
    231613, 236324, 51703, 126243, 15594, 227760, 15617, 133551, 213502, 121426]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [63826, 32786, 63815, 204256, 78304, 68884, 35931, 64086, 27594, 105893, 71783, 18686, 154,
    215732, 19354, 135100, 45769, 18586, 206419, 64571, 43961, 109870, 56633, 206688, 199940,
    28464, 249148, 10945, 127105, 203809, 99821, 155644, 113334, 119769, 133551, 250942]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [181184, 63826, 64086, 27594, 71783, 63815, 105829, 33195, 154, 45769, 69125, 216041, 26337,
    24221, 119933, 139864, 206688, 111130, 21349, 101011, 199940, 10945, 127105, 203809, 99821,
    155644, 11167, 220133, 15617, 133551, 237151]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [63806, 18372, 193369, 63826, 63845, 70603, 210828, 188525, 23927, 35931, 63815, 154, 18464,
    105829, 43585, 85520, 71517, 111878, 18417, 43612, 105, 134353, 63905, 95979, 45769, 188554,
    105878, 30348, 33195, 31378, 46495, 64002, 18586, 43131, 113621, 94723, 84623, 69125, 120804,
    720, 216041, 135100, 41592, 54011, 19829, 109877, 70832, 139864, 135184, 47914, 20243, 1150,
    211888, 26337, 48160, 189857, 89151, 27531, 29938, 71915, 119933, 1348, 48309, 1415, 111130,
    134808, 250956, 109962, 219054, 199940, 10945, 122487, 96304, 220133, 198495, 135213, 106200,
    77064, 24221, 112131, 891, 144387, 27838, 43210, 69083, 64921, 211365, 100988, 32960, 2011,
    218320, 151862, 128897, 79638, 211570, 65179, 144977, 193636, 160915, 235165, 189531, 113800,
    166342, 206692, 111697, 21349, 135789, 49886, 72023, 156640, 21391, 235278, 161570, 140193,
    42528, 233601, 76321, 135883, 223331, 189491, 154759, 107852, 225592, 129145, 65767, 205783,
    87710, 145328, 173475, 169809, 49499, 95047, 109221, 155644, 11167, 66798, 102360, 3625,
    136577, 121052, 96552, 65941, 169848, 120068, 99174, 102478, 142750, 3797, 84138, 118616,
    13086, 231570, 50500, 28299, 140909, 33369, 237276, 76632, 129472, 151486, 248108, 51703,
    231993, 153349, 189609, 227760, 15617, 248499, 82178, 234357, 237151, 236428, 237163, 138836,
    35242, 250974, 236848, 218149, 192503]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [33855, 32786, 68774, 127064, 47320, 7797, 41321, 78361, 23983, 69057, 24194, 112804, 35480,
    131636, 151661, 88030, 92814, 19664, 70784, 1052, 32924, 20280, 36314, 145057, 189440, 66421,
    48713, 101647, 28456, 101654, 152247, 42625, 129047, 95348, 2990, 15594, 133551, 130857,
    213502, 250982, 194207]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [181184, 32786, 68774, 47320, 18342, 24096, 88030, 42412, 24194, 7564, 64718, 30318, 92814,
    19664, 25015, 1007, 27350, 24287, 106154, 47982, 32924, 48560, 145057, 189440, 101513, 66421,
    20106, 188780, 152247, 127105, 215135, 219394, 207172, 233905, 251004, 99322, 229422, 130857,
    125656]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [33855, 12, 181184, 68774, 225, 41321, 64086, 106052, 24287, 27594, 71783, 129108, 205392,
    28456, 101654, 77520, 127105, 99821, 133551]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat := [12,29,181184,42364,225,41321,24194,180385]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [33855, 14, 30240, 63826, 78304, 23927, 68772, 35931, 154, 47245, 204256, 105829, 26201, 112804,
    63815, 68884, 45769, 46797, 24073, 43585, 7769, 211557, 71517, 18488, 41321, 74758, 73603,
    100551, 63981, 71783, 64086, 43131, 27594, 210846, 26227, 132862, 206414, 206419, 24194,
    30813, 135100, 46495, 54698, 45457, 210560, 45788, 120804, 73750, 35480, 48150, 19061, 24555,
    109877, 42511, 113670, 678, 64571, 1676, 21291, 113810, 48551, 55990, 206688, 176770, 21349,
    152215, 43679, 131452, 106523, 34042, 89151, 204413, 54011, 109870, 885, 87414, 54363, 93817,
    31395, 100960, 211365, 24411, 64637, 28318, 140516, 156672, 86040, 193636, 66324, 109895,
    26742, 206571, 19942, 166344, 128742, 165495, 129108, 135515, 49063, 31847, 206601, 120619,
    189237, 205392, 10945, 127105, 203809, 251009, 11006, 99821, 120028, 155636, 77597, 31672,
    49629, 90051, 181630, 57011, 215159, 99117, 212474, 102360, 3691, 106996, 114703, 206966,
    144176, 26541, 145528, 94988, 171707, 171919, 39169, 208352, 251024, 147210, 215362, 208437,
    249502, 103939, 133551, 52024, 104054, 208545, 237151, 167552]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [181184, 35389, 200271, 85520, 188525, 78361, 210828, 200049, 106052, 77132, 203695, 108069,
    47914, 54386, 43961, 171444, 161536, 28464, 129145, 96304, 160703, 136096, 251050]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [181184, 35389, 200271, 85520, 188525, 210828, 106052, 77132, 68860, 139864, 47914, 27350,
    106200, 43961, 24221, 135184, 111130, 28456, 199940, 77520, 129145, 96304, 136096, 248499]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [143, 200257, 170, 24945, 163703, 47820, 69057, 54066, 259, 78361, 68852, 181450, 83758, 200049,
    33189, 1215, 599, 77132, 47670, 18808, 108069, 43961, 84978, 24232, 71915, 89013, 113829,
    212463, 90066, 34756, 86140, 58826, 204951, 118821, 210281, 211650]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [181184, 210828, 23862, 35389, 143, 85520, 33189, 68860, 108069, 43961, 24221, 200257, 54066,
    69125, 111130, 79778, 27983, 109953]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [33855, 12, 181184, 30240, 63826, 210828, 42364, 35931, 154, 105829, 71735, 105878, 71530,
    199267, 71517, 118300, 54513, 18488, 41321, 200271, 63905, 107681, 18644, 163703, 63815,
    45769, 170, 71783, 24073, 33195, 46495, 77086, 210846, 85576, 35480, 132862, 69125, 27594,
    135184, 225, 68860, 26227, 678, 131452, 19061, 54953, 24555, 24232, 210560, 176770, 111130,
    134808, 47914, 135280, 27350, 106200, 26337, 89151, 204413, 54011, 24221, 8973, 27838, 28318,
    64950, 66302, 111952, 3071, 144977, 66324, 184245, 206688, 200007, 34259, 118436, 21349,
    72023, 119955, 79778, 27983, 206601, 205392, 199940, 10945, 127105, 205785, 203809, 120028,
    20744, 90051, 65941, 110109, 122692, 236936, 236965, 171919, 158218, 133551, 52024, 208545,
    121477, 117063, 237151, 236428, 6849, 251069, 251084]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [188525, 23927, 68772, 35389, 18464, 106052, 7564, 139864, 129108, 28456, 129145, 102360,
    220133, 15617, 248499]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat := [29,35389,18464,7564,139864,102360,220133,186446]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [23862, 68772, 35389, 143, 7554, 108069, 69575, 48150, 73603, 54066, 183030, 248499]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [29, 47245, 23862, 46797, 143, 78826, 7564, 24287, 71624, 209811, 139864, 176697, 66361, 220133]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (0,4,4) (7,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (0,4,4) (7,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (0,4,4) (5,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (0,4,4) (5,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (0,4,4) (7,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (0,4,4) (7,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (0,4,4) (5,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (0,4,4) (5,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (0,4,4) (7,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (0,4,4) (7,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (0,4,4) (5,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (0,4,4) (5,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (0,4,4) (7,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (0,4,4) (7,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (0,4,4) (5,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (0,4,4) (5,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (0,4,4) (3,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (0,4,4) (-5,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (0,4,4) (-5,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (0,4,4) (-7,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (0,4,4) (-7,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (0,4,4) (-5,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (0,4,4) (-5,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (0,4,4) (-7,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (0,4,4) (-7,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (0,4,4) (-5,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (0,4,4) (-5,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (0,4,4) (-7,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (0,4,4) (-7,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (0,4,4) (-5,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (0,4,4) (-5,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (0,4,4) (-7,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (0,4,4) (-7,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (0,4,4) (-3,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo5.R01.NegZ
