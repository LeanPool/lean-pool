/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R01Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R01.NegZ
/-- Packed bitset 0 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask0 : Nat := sunMask% [
  "9f99b99999f9dffdfdf9f9f9fbbbbbdb99bd9fffb9ddddfffddffdfd9fb9g13/dfffdfbfbbbfffdfdddddf",
  "ff9d9b9g114/9f9999d9999fddfffdd999fdbbbbbb99999df9fdb9dddfdffdfdddfdb99fdddddf99d9bfbb",
  "99d9fbbbbb99b9bf9999dff999b9g114/9f99999d9f9dffffff9d99f9bfbbbb9d9bg15/dddddfd999fdddd",
  "dfddddfdbdbfd9ffbbbb9dff999d99dffd9fb9ffffff9fb999bfbbfbdffdffdfbbf9ffffff99b99d99fdb9",
  "fdfddfffffddfdf9bfddfddf99f9b9f9b9d9ffffff99f9999fbd9g13/bffbbfbfbbg15/bbbbffbbfbffbff",
  "bg25/bbfbbffffffffbbbbfbbbbbfbbffbffbbbbfffffffff999bfd9f9bfffdfff999fbfffffffddfdff9f",
  "dbbfddddffddddffdf99bfdfddffbfbbbfbbbfbfffffffbb99bf9999ff99bbbffffff9ff99f9ff99dddfdf",
  "d99f9fdbbfbbf99f99d99fdbg14/df99dffffff99f9bdfffffffbfbbfd9ff9dbbfbbff9f9bdffffff9f9fb",
  "ffddfffdfffff9d9fffbfbfbf9d9fbfddffffdddffffddfffffbfbffddfff9ddfbfbd9fffffbfbf9dbfbf9",
  "d9ffffd9fbfffffffdffdddffffffddfdfffdfdfdffffffddfdddddfdfdddfddffdfdfdfdfdddddffdfddf",
  "dfffdfdddg12/ddfddffffdfdg116/9999f9f999fdfdfdf999f9fbbbbbf9999df9fdbbfddddffddfddfd9f",
  "99fdfddff9f9b9f9dbd9fbbbbbf9b999f99ddff99bb9ffffffff999bf99f99fdfffdff99f9fffffff999dd",
  "f9fdfdfddddffffffffdb999fddfdff9d9b9f9d9d9fbbbbbffb999f9999ff9d9f9g222/9ff99f99f99ffff",
  "fff99fdffbbffbf99fbffbfffbg14/df99fddfddfbbfbbffdfddffbfbbf99f9bfddfddff9f9bg13/b99f9d",
  "ddffff999ffdfbbbbfbbbbbf99fdbdddddfffddddffdf99ddddddf99d9bdb9fbdfffffff99b99d9f999ff9",
  "9dbdffffffbf9dff999dffddfdffb9ddffbbbfff999dff99fdffddddfffdfdffff9dffffffff99ddfff99d",
  "ffffffff9bbdff99bdfff99dffffffffdf9f99ffffffddfffd999ff9bbbfbbdddfddf9ffb9fffffffdfffd",
  "fd9fb9dfdfdfbbfffbfbbffbffbffbbdbf99d99ffff99fb9g114/9f9999d999b9ddfdfd9999ffbbbbfbfbb",
  "bbf99fdbfdddddffdddfdfd9b99dddddfddddfdb999f9fbbbbbb9b99999999g121/9f9fdf99ff9fddffff9",
  "9ffffbbbfff9b9f9fddg11/dffdffffffffdffdf9ddfbffddfdffbffbfbfffbf999f9ff99g15/9999d9ddf",
  "dfd9f99f9ffffff9f99ddd9fdf9g13/db9d9ffffffd9dbf9b999d9ffbffb99b9d99999dff999f9ffffffff",
  "ddddddddfdddfdfdddddfdffffffdddfddddfdffddfdfffdddddfddddddddddg19/ddfddddddfdg13/9f9f",
  "9999ff99ddfffd999ff9fbbfbfffffff99ffb9fffffffddfddfd9ff9dddfdf99dfb9bb9fd9fbbfbb99ff99",
  "ff9f9ffd9ff9ffffff9fd999999f9dfdfdfd9999f9ffffff9999bd99ffbbddfddffdddddff9999dddddf99",
  "d9f9bb99d9ffffff99bf99bbbbfff99ff9ffffff9ff9ff9999g14/bbbbffff99fff9fdffdddffffdddfffd",
  "d9ffffffffb9d9ffbb99fffbbbff99bfff999bfffbfbffffffff9f9b99d99b99ddfffd999bffffffff999f",
  "9d99ffb9dddfdfffffffffbbbbfddfdffddbf9b99bd9fbbbbfdfffdd9bdbdff99bbbffffff"]

/-- Packed bitset 1 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask1 : Nat := sunMask% [
  "ffffffffdffbg18/dfffbfffffffffdg11/dfbbg22/bg17/bg143/bg11/bfffdg13/bfffdfffffdfbg17/b",
  "g11/bg123/dg41/dfffffdg20/dg10/ddg29/bg40/dg24/bg10/99dfff9g19/bg21/bg11/bg49/bfffbfff",
  "ffbg17/9bg28/bfffffdg17/dfffffbffffffbg22/bbg23/dg70/dg12/dg34/bfffffbg23/bg13/bffffff",
  "fffbfffffbfbfffffffffbg41/dg11/dg11/dfffffdfdg199/dfffffdg17/dg17/dg32/dg17/dffffffffd",
  "g14/9g17/bfffffbffffffffdffffffff9g340/bg17/bfffffbg17/dfffff9fffffdg23/9fffff9g183/df",
  "dg19/bfff9dffdfffffffbdg336/9fffbg13/bfffff9fffbfdg29/dfdfbg11/bfffffff9fffbg30/d9g11/",
  "9fffdddffffbg35/9g23/dg24/dg11/dfffdfdg53/dfffdg19/9g11/dg17/dg13/dg11/dg21/9g31/df9ff",
  "ffffdg16/bdffffbbffffdfffdfdfffdf99ffffffffdg20/9g11/9g12/bg17/bg41/bg23/bg34/dg41/bff",
  "ffffffdg23/dffffffffbffffff"]

/-- Packed bitset 2 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask2 : Nat := sunMask% [
  "ffffffffdffbg32/dg11/dffbg200/dg17/dfffffdg155/dg41/dfffffdg62/bg65/bg11/bg24/bg112/bg",
  "65/bg23/bg23/dg464/dg23/dg17/dg50/dg23/9g32/dffffffffdg635/dg11/dg354/bg11/dg101/dg95/",
  "dg11/dg83/9g11/dg17/dg25/dg21/9g137/bg118/dg41/bg32/dg15/"]

/-- Packed bitset 3 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask3 : Nat := sunMask% [
  "ffffffffdffbg18/dfffbfffffffffdg11/dffbg22/bg177/dg17/dfffffdg155/dg41/dfffffdg32/dg29",
  "/bg65/bg11/bg24/bg83/bfffbg23/bbg89/bg107/dg380/dg23/dg17/dg457/bg23/bg23/bg35/bg210/d",
  "g11/dg456/9g17/dg89/dg11/dg299/bg17/bg65/bg125/"]

/-- Packed bitset 4 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask4 : Nat := sunMask% [
  "ffffffffdffbg44/dg221/dfffffdg155/dg41/dfffffdg32/dg29/bg65/bg11/9g24/bg226/dg162/bg10",
  "1/dg199/dg23/dg765/bffffdg11/dg456/9g11/bg107/dg83/9g29/dg13/dg11/dg21/9g31/dffffffffd",
  "g17/dfffffbg14/dg11/dg20/9g11/9g131/dg90/"]

/-- Packed bitset 5 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask5 : Nat := sunMask% [
  "ffffffffdffbg18/dg13/dg11/dffbg200/dg17/dfffffdg155/dg41/dfffffdg32/dg29/bg65/bg11/bg2",
  "4/bg112/bg65/bg23/bg23/dg83/dg380/dfffffdg17/dg17/dg747/bffffdg11/dg455/d9g16/dg41/dg2",
  "3/dg24/dg11/dg83/bg77/bg256/dg41/bg48/"]

/-- Packed bitset 6 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask6 : Nat := sunMask% [
  "ffffffffdffbg18/dg13/dg11/dffbg22/bg17/bbg120/dfdfdfffffffdffbffbg15/bfdfdfffffffdffff",
  "f9fffdfdg19/dfffffffffdfffffbg123/dg41/dfffffdg32/dg30/dfffffdffbg12/bfffffb9g10/ddg12",
  "/dfffbffffbf9fffffffffb9bg46/bg55/bfffffbfffbfffffbg17/9g23/dfffffbfffdfdfffdfffffff9f",
  "ffffdffffbg22/db9fffffbg13/dfffffdffffd9ffbffbfffff9ffbfd9g44/bffdg16/dg126/dg21/dffff",
  "ffddfffdg47/dffffffdg124/dg24/dg10/dfffdffdffdfddffffdfffffffffdffdg10/dfffdffffffffdg",
  "363/bg84/9g33/dfffffdfdfffff9fffdg24/b9ffffb9fffffbg13/dg23/dg11/dg23/dg17/dg40/dg23/d",
  "g11/dffdffdffffdg23/9dg10/bdg444/9ffffbfffffd9ffbg11/bfddffff9g17/9g12/bffbfbffffff9ff",
  "bf9g11/dg12/dfdfffdfffffdg11/dfffdfdfffffdg51/dg127/bfdg12/bg13/dbg13/dffdffdffdffffff",
  "ffdbffffdffdffffffbffffdbffbg20/bg17/bffffffffbg35/bfffffbffffffffbfffffbg75/bbg15/bfb",
  "g15/bfffffffbffffff"]

/-- Packed bitset 7 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask7 : Nat := sunMask% [
  "ffffffffdffbg18/dg13/dg11/dffbg22/bg141/dg12/bffbg19/dg13/bfffdg37/bg123/dg41/dg38/dg3",
  "0/dffffffffbg55/bfffffffffbfbg108/bg27/bg29/bfffffffffdfffffffbg10/bg22/dfbfffffbg25/9",
  "fffffbg11/9g44/bffdg16/dg126/dg238/dg14/dfffffdffdg14/dg17/dffffffffdg363/bg84/bg33/df",
  "ffffdfffffffbfffdg24/bfffffbbg43/dg35/dg17/dg40/dg71/dg10/bdg456/bffbg11/bg38/bg41/dfd",
  "fffdfffffdg11/dg459/bg34/bfffffffbffffff"]

/-- Packed bitset 8 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask8 : Nat := sunMask% [
  "g30/dg13/dg11/dffbg180/bg241/dg38/dg36/dg21/bbg11/dg23/9g11/bg102/bfffffbg61/dg47/dg33",
  "/9fffffbg11/9g47/dg143/dg793/dfffffffbfffdg31/bg43/dg53/dg40/dg35/dg35/dg10/bdg564/dg1",
  "1/dfffffdfffffdg447/bg42/bffffff"]

/-- Packed bitset 9 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask9 : Nat := sunMask% [
  "g11/bg18/dg13/dg11/dffbg162/dfdfffffffffdfffffbg19/dg17/dg21/dg139/dg41/dg38/dg95/bg11",
  "/bg108/bg61/dfffffdg41/dg33/9fffffbg11/9g430/dg14/dfffffdffdg32/dffffffffdg482/dfffffd",
  "g11/dg170/dg38/dffdg29/dg11/dg455/d9g16/ddffffbg35/bg23/dg24/dg11/dfffffdg454/bg41/bff",
  "ffff"]

/-- Packed bitset 10 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask10 : Nat := sunMask% [
  "g11/bg18/dg13/dg11/dffbg180/bg199/dg41/dg38/dg36/dg22/dg11/dg23/bg11/bg102/bfffffbg61/",
  "dg47/dg27/dg11/bfffff9fffff9g47/dg143/dg29/dg58/dg704/dg11/dg170/dg35/dffdffdg29/dg11/",
  "dg455/dg23/dg47/dg24/dfdfffffffffdg11/dfffffdfffffdg209/bg47/bg190/bg17/bg23/bffffff"]

/-- Packed bitset 11 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask11 : Nat := sunMask% [
  "ffffff999ffbg13/bffffdf9ffffffffbfdg12/bg22/bfffbg13/9g124/dbbffffffffddffffdbbffffb99",
  "ffff9fffdddg12/bfffffdfff99dfffbfbffffbffffddfffff99ffff9fffdg122/9g14/bffffffffbg16/d",
  "dfffffbg10/dfffffdfffffffffbfffff9fd9ffffffff9g47/dg42/dffffdg24/bg109/bffbg11/bg20/df",
  "ffffdg23/bffbg14/9ffffffffbg23/dfdfffdfffffffdfffffdg29/dg17/dg11/dfffdg13/dg10/dfffff",
  "bffffffdbfffdfffffddfffffdffffffbffffdffffbfffffbdg10/9dfffffdbg38/dffffffddfffffdfffd",
  "ddfffffdfffdfffffffdffffddg23/dfffffffffdg164/dfffffbg35/9g38/bfffffffbbffffbg18/bg10/",
  "bg11/bfffbfffffffbfffffbg341/ddfffffffffdg11/bfbfffffffffdddffffdg11/ddfff9dg16/9dffff",
  "ffdffffdg16/bbbfffffffffbbffffbbfffffbffffbbg18/bg17/bfffffffffbg12/bg28/9dfffdg13/dff",
  "fdfffffffdfffdffbfffdfdg11/bfffffffffbffffdfdbffffdfffdg455/d9ffffdffffffbg46/bfffffbg",
  "13/bfffdg24/ddfffdffffffddfffffdffffddfffffdfffdfffffffdg23/dfffffdg22/9g10/dg18/9ffff",
  "9fffffffdfffdffbffffdffff99g11/bfffb99fff9ffdffffffffbg13/b9ffffffffdfdfffdfffffff9fff",
  "ffffffbfdg17/dfffffbdfffffbg14/9fffffff9fff9g14/bg16/bffffffdffff9fffffddg22/dffffffbf",
  "fffbg12/9g21/dffffbfffffd9bg10/9b9g23/bfffffdfffffffffbfbffffbffffdffffdffdffffbfffbff",
  "ffff"]

/-- Packed bitset 12 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask12 : Nat := sunMask% [
  "fffffff9dffbg18/dg10/bg37/bg221/dg11/dg310/dffffdg24/bg389/bg66/dfffffdfffdg19/dffffdg",
  "24/dg174/dg41/dg46/bfffffbg59/bg341/dg53/dg23/dg190/dg23/bg473/bg11/bg107/dg11/dg71/9g",
  "29/dg24/dffff9g12/bffff99g30/dg22/9fffffffffbg25/bdg20/9g11/9g43/dg87/dg61/bg12/dg15/"]

/-- Packed bitset 13 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask13 : Nat := sunMask% [
  "ffffff9fdffbg18/dg10/bg14/bg167/bg23/9g23/bfffffdfffffdg155/dg41/dg38/dg59/dg182/bffbg",
  "32/dfffffdg23/bffbg14/9ffffffffbg263/ddg23/dg199/dg41/dg479/bg201/dg22/dg14/bfffdg13/b",
  "fffffffffbffffdffbffffffffdg455/d9g11/bg46/bg23/dg24/dg11/dg11/dg71/bg59/bg17/bg31/bff",
  "ffffffdg23/bg47/9g11/9g14/bg65/bg17/bg32/dg38/bg17/bg17/dffffffffbffffff"]

/-- Packed bitset 14 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask14 : Nat := sunMask% [
  "ffffff999ffbg13/bffffdf9ffffffffbfdg12/bg166/bfffffffffdfffffffbg15/dfdg23/bg11/bg17/9",
  "g340/bg349/bg23/bg92/dg24/dg280/bg43/bg11/bfffbfffffffbfffffbg364/bfbg33/bg59/bfffffbb",
  "fffffbffffbbg18/bg40/bg28/bg41/dfdg29/bg464/dbg11/bg46/bfffffbg17/dg36/dg11/dg71/bg29/",
  "dg19/bffffdffff9g12/bfffffbg53/9fffffffffbg47/9g11/9g14/bg23/dffff9g54/9g26/bfffffdfbg",
  "12/9g23/bg22/bfffffffffdffdg15/"]

/-- Packed bitset 15 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask15 : Nat := sunMask% [
  "ffffff999ffbg18/dfbffffffffbfdg12/bg166/bg17/bg41/bg11/bg11/bfffffbg315/dg134/bffbg38/",
  "dg23/bg17/9ffffffffbg121/dg24/bfffffffffddg12/bffffdg10/bdg11/dfffffdbg56/dg24/dg34/dg",
  "768/bbbg10/bffffbffffffbffffbbg18/bg17/bg89/bfffdg13/bg16/dbffffdg459/dg12/bg70/dg36/d",
  "dfffffdffffddg41/dg28/bg10/dg18/dffff9g19/dffff9g12/bfffbf9fff9ffdffffffffbg37/dg11/dg",
  "17/dg27/dg11/dg14/bg16/bg48/bffffbg12/bg32/dfbg10/bf9g23/bfffffdfffffffffbfbffffbg12/d",
  "ffffffffbffffff"]

/-- Packed bitset 16 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask16 : Nat := sunMask% [
  "9fbfff999ff9dffffdfbfffbffffffdf9ffdbffffbfddffffddffdfd9ff9g31/ddffff9dff9g120/dfdfff",
  "dfffffdbffffbbfffff99ffff9ffffdddg11/bfffffdfff99dfffbfbffffbffff99fffffdfffff9bg123/9",
  "f9g20/bffbg16/ddffdfdfffffddfffdddffffdfffffffffb9ffff9fdbffffd9ff9ffffffdg10/bffffffd",
  "ffffbfffffffdfffdfdfffdfdg17/dg11/dg11/9g22/bg24/bfffffbbffffbg29/bg16/bbg12/bg16/d9ff",
  "bg25/9fffbfddffffddg10/dfffffbffffffbffbfffffffbfffbf99ffff9fffbg18/dg11/bfffff99ffff9",
  "9g17/dg29/9fffffbfffff9g149/dffffddfffdddfffffdg16/ddfffffdg17/dfffffffffdg661/99g10/b",
  "fffffbg11/9fffffddffffddffffdfffffddg10/dg23/99g11/bfffb99g10/bffffbfffffbbffffb9fffff",
  "ddffffdffffff9fffffffffb9ffffffbfffffffffbbfffff9bg15/dfbfffffffffdffffddffffbbffffbff",
  "fffffdfff9g11/dff9ff9ffffffbfffffffbffffffffbfffff9fdbffffd9ff9g450/dffffddffffbffffff",
  "bf9ffdfbfffbg13/dbff9fffffffddffffdfffffffffb9dfff9fffffff99ffdg12/dddffdffffffdg11/dd",
  "dffdddffffddg17/ddg22/dg22/bfffffbbg17/bg10/bbfffbg17/bffffffbbg11/bfffbbbg15/bffffff9",
  "fffff99bffffffffdfbfffbffffffb9fffdfffffbddg12/bffffdffff9bffffffbffbffffffb9fff9fffff",
  "ff9bff9ffffffbfffffbbg16/bbg40/bbffffbfbffffbfffffbfffffbbg15/bfbffff9fffffffffdfbg24/",
  "dg11/bffbfddfffffffffbdbffbg13/bdffff99ffbffffff"]

/-- Packed bitset 17 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask17 : Nat := sunMask% [
  "ffffff9ffffbg18/dg13/dg11/bffbg162/dfdfffffffffdfffffbfffffff9fffffffffdfdg11/bfffffdf",
  "ff9fdg15/dg139/dg41/dg38/dg29/bg29/dg98/bg83/bffbg32/dg29/bffbg14/9ffffffffbg263/ddg23",
  "/dg34/dg662/bg35/dg17/dg170/dg23/dg11/dffbg17/bg14/dffbffffffffdg455/ddg16/dg23/bg29/b",
  "g11/dg24/dg11/dfffffdfffffdg71/bg29/bg47/bg31/bg26/dg53/dg11/dg80/bg17/bg71/bffbg14/bg",
  "26/bffffff"]

/-- Packed bitset 18 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask18 : Nat := sunMask% [
  "ffffffbffffbdffffdg12/dffffdffffffffdg14/bg41/9g336/9fdg20/bg20/dg33/dffff9g11/bg24/dg",
  "22/dg150/bg67/dg47/dg27/dg17/9fffff9g221/dg23/dg34/dg704/dg11/dg170/dg23/bg11/dfffffbf",
  "fffffbg16/bfffffdg11/9g455/dg17/dg53/dg11/dg12/dfdfffffffffdg11/dfffffdfffffdg179/bg28",
  "/dg30/bg17/bffffdg24/bg17/bg41/bfffffbg94/bg12/bffffbg23/bffffff"]

/-- Packed bitset 19 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask19 : Nat := sunMask% [
  "9fbfff9f9ffbg18/dfbfffbffffbfdg12/bg40/bg342/dg40/ddg32/bfffff9fdfffffffff9g43/dfffdfd",
  "g29/dg11/dg22/bg24/bfffffbbffffbg29/bg17/bg33/bg38/dg23/bffbg11/bff9g273/dg23/dg34/dg7",
  "64/bfffbbbg15/bfffffbbffffbbg18/bg17/bg50/dg23/dg14/bg17/bg14/dfdbffffdfffdg455/dg12/b",
  "g58/bfffffffbfffdg12/ddg22/ddffffddffffddg41/dg22/bfffffbg29/bbfffbg24/bbg11/bfffbfbg1",
  "5/bg37/dg11/dg17/dg23/dg11/dfffdg31/bg48/bffffbg11/bbg17/bg14/dfbg36/bffffddfffffffffb",
  "dbg17/dffffffffbffffff"]

/-- Packed bitset 20 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask20 : Nat := sunMask% [
  "9fffff9ffffbfffffdfbfffbffffffdfdfffbffffbffdfffffdg41/dffffbfffbg336/9fdg20/bg36/dfdg",
  "20/9g11/9g47/dg91/bfffffbfffffbg29/bg17/bg66/dg22/bg17/bfffffbdg273/dg23/dg34/dg662/dg",
  "16/bg11/bg12/dg11/dg34/bg16/bg17/bfffffbbfffffbg47/bg39/dfffffbbffffbg11/9g24/bg22/9g1",
  "1/9g455/dfffffbffffffffdg35/dg20/9fffffffbfffdg12/dfdg23/dfffdfffffdg173/dfffffdg35/dg",
  "23/dg34/dg12/bg17/bbg40/bfffffbffffffbfffffbfffffbg35/bg81/bffffff"]

/-- Packed bitset 21 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask21 : Nat := sunMask% [
  "1fef1f1fff489fcfc81fcf10ffffff1fdf509fcff8ffcff6ffcf001fcf90ffffccffcfbf7fcfffffffff3f",
  "cf005fdf0f7fef00ffcfc97fffff7fef72ffff72ffefb2ffffff7f6f327f6f7a7f6f32ffff337f6fb27f7f",
  "77ffffff7fefff7f6f327f7f337f6f3fffefbafffffb1f7f1fffffff1fff511fff11bfff995f5f553f7f33",
  "ff5fb3ffff3b1f5f9fffdf55ffffff3fdff19f5f135f5f5f9f5f1f7fff73ffdfd91fef1f3fef3affcf429f",
  "cf307fff441fcf101fcf801fcf03ffcf001fcf80ffcf4cffcf7f7fcff49fcf0f1fcf005fcf4fdfef8cffcf",
  "c9ffffff1f4f8c1f4f68dfcf5f3fff08df4f1f1f4f081f4f0effcf2a1fff883f5f4dff4f3fffcff81f4f0e",
  "1f4f08ff6f4f5f6f08ffefefbf6f7fdf4ffcbf6f6a9fcfbfffff0f9f4f389f4f089f4f0affcf089f4fa8bf",
  "4f4cff6f7fbfcff8ff5f0a9f4f08bfcf0fffffffffcfc91f7f1f5f5f5f9f5f591fdf113fff191fdf111f5f",
  "f11fff93ffdf11ffffff3f5f55ff5f3fffffffff5f331f5f111f5f1f7f7f3bffdff91f6f1f1f6f0f5f4fff",
  "5fcf5f3fff0f5f4f5f1fcf0f1fcf4fffef2f1f4f8f3f6fcfff4fff3fcfff1f4f2f3f6f2f5f5f0f5f6f0fff",
  "cfcfff6f1f5f4f4f1f4fcf1fcf1f3fff0f1f5f5f1f4f0f1f4f1fffcfff1f4f8f3f5f5fff5f3f3fefff1f5f",
  "0f1f4f0f3f4f4f5f6f0fffefefffefbf9fdfdf9fffdf9fcf9fffff9fffcfdf9fef9fdfff9fffdf9f9fcf9f",
  "ffcfdfffdfbfbfefff9fef9f9fcf9fdfcf9fdfef9fffffff3f6f1f1f4ff41f4f443fef36ffffff5f4f941f",
  "4f1fff4f06ffff441f5fb53f5f55ff4f3f3ffff41f4f061f4f049fcf9f7f6ff5ffcfcf9fef9f9fef899fcf",
  "ca9fcf9fffff989fdf999fcf88bfcf8affff889fcf88bfcfccffcfbfffcffc9fcf8adfcfccffffffdfff88",
  "ffcfc91fef1f3f4f451fff44ffffffbfff8c3f4f141f6f04ffffffffcff43f6fa63f5f55ff4f3f3feff61f",
  "4f0f9f4f045f4f0f5fff04ffdfcd3f6f3f3f6f22bfefea3fff333fff22bf6f7a7f6f663f6f2ffffff23f6f",
  "a33f6ff6ff6f7f3fefffffffffbf6f223fff2f7f6f3bffffebffef9fff6fb2ffcff8ffcf10ffff50ff7f10",
  "ff4f30ffffffffefb2ffffffff4f54ffdfbfffcff2ff4f16ffff10ff4f5fff6f90ffcfd91f6f1f1fcf00df",
  "4f441fcf143fff201f5f10ff4f401f4f0fffcf00ffffff7f5f44ff4f7f3fcff01f4f021f4f001f4f0f5f6f",
  "f0ffdfd9ffffff9fcf881f4f401fcf103fff229f4f101f4f803f4f02ffcf0f1f4f98ffcfcdff4f3f7fcff0",
  "9f4f029fcfc81f4f0f5f6f04ffcfcbbf6f9fbf4f10bf4f48bfcfd8ffff11bf4f50ff4f30ffffffffcf80bf",
  "ff80ffcfccff4f3fbfcff0bf4f02bf4f00bfff0fff6f00ffcff93fff3f1fff08ffff481fff18bffff81fff",
  "1fffff089fff8afffff81fff883fffcdffff3f3ffff81fff2a1fff0f1fff1g12/91f6f1f9fcf88ff4f409f",
  "cf103fff001f4f501f5f11ffff8affcf009f5fa03fff66ff4f3fffcff11f4f8aff4f401f5f1fdf6f00ffcf",
  "f91fffff5ffff0ffffff3ffff0bffff81ffff41ffff03ffff2ffffff1fffff3ffff4ffffff3ffff01fffff",
  "5ffff41fffff7ffff4fffffb9fefff5f6f645f6fe41fff3f3fff201fef30ffffff1f7f33ffff311f6fb03f",
  "6f64ff6f7fffffffff6f2a9f6f201f6f3f5fff6fffefeb9fefdfbfefaa9fdff9ffffffbfff889fcf989fcf",
  "899fdf9fffff88bfcf88ffcfccffefbfbfdff89fcfae9fcf999fcfcfdfefc8ffcfcg109/3f6fffbf4f00ff",
  "4f403fdf19ffff4fff4f30bfdf997f4f66ffffff3f4fd83f4f44ffffff7fcff6ffffff3f4f403fcf0fffef",
  "88ffcff95f6f5f5f4ff45f4f465fcf5c7fff5ddf4f565f4f4f5f4f46ffef4f5f4fc47f5f55ff4f7f7fdfff",
  "5f4ff65f4f44ffffff5f6f45ffcfcdg108/9fefbf1f6f041f6fcf3fff32bfffffff6f10ff6f431f7ff2ffe",
  "f8c1f6f803f6f44ff6fbf7feff45fff4f3f6f011f6f0f5f6f10ffefc95fffdf9fcf801fcfc01fcf903fff8",
  "01fcf90ffcf801fff82ffcfc01fcf88ffffffffcfbf3fcff81fcf821fcf801fcf8f7fff80ffcfcd3f6f3f3",
  "f7f3f3f6fef3fef3f3fffaf3f6f3f3f6f2fbf6f2fffff3fbf6fafff7f6fff6fbf3fefff3f6f2f3f6f6f3f6",
  "f2f7f6fffffefef"]

/-- Packed bitset 22 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask22 : Nat := sunMask% [
  "1fef1f1fff009fcfc81fcf10ffffff1fdf109fcff8ffcff6ffcf001fcf90ffffccffcf3f7fcfffffffff3f",
  "cf001fdf0f7fef00ffcfc97fffff7f6f327fff727fef32ffffff7f6f327f6f327f6f32ffff337f6fb27f7f",
  "77ffffff7fefff7f6f327f7f337f6f3fffefbafffffb1f7f1fffffff1fff511fff11bfff995f5f553f7f33",
  "ff5f33ffff331f5f9fff5f55ffffff3fdff11f5f135f5f5f1f5f1f7f7f33ffdfd91fef1f3fef32ffcf421f",
  "cf307fff441fcf101fcf001fcf03ffcf001fcf80ffcf44ffcf7f7fcff41fcf0f1fcf005fcf4fdfef88ffcf",
  "c9ffffff1f4f081f4f685fcf5f3fff081f4f1f1f4f081f4f0affcf2a1fff883f5f4dff4f3fffcff81f4f0a",
  "1f4f08ff6f0f5f6f08ffefebbf6f3fdf4ffcbf6f6a9fcf3fffff0f9f4f389f4f089f4f0affcf089f4fa8bf",
  "4f4cff6f3fbfcff8ff5f0a9f4f08bf4f0fffffffffcfc91f7f1f5f5f5f1f5f511fdf113fff111f5f111f5f",
  "f11fff13ffdf11ffffff3f5f55ff5f3fffffffff5f331f5f111f5f1f7f7f33ffdff91f6f1f1f6f0f1f4fff",
  "5fcf5f3fff0f5f4f5f1f4f0f1f4f0fffef2f1f4f8f3f6f4fff4fff3fcfff1f4f2f3f6f2f1f5f0f5f6f0fff",
  "cfcfff6f1f1f4f0f1f4f4f1fcf1f3fff0f1f5f1f1f4f0f1f4f1fffcfff1f4f8f3f5f5fff5f3f3fefff1f5f",
  "0f1f4f0f3f4f0f5f6f0fffefefbfefbf9fdf9f9fffdf9fcf9fffff9fffcfdf9fef9f9fff9fffdf9f9fcf9f",
  "ffcfdfffdfbfbfefff9fef9f9fcf9f9fcf9fdfef9fffffff1f6f1f1f4ff41f4f443fef36ffffff1f4f141f",
  "4f1fff4f06ffff441f5fb53f5f55ff4f3f3ffff41f4f061f4f049fcf9f7f6ff5ffcfcf9fef9f9fef899fcf",
  "ca9fcf9fffff989fdf999fcf88bfcf8affff889fcf88bfcfccffcfbfffcffc9fcf8adfcfccffffffdfff88",
  "ffcfc91f6f1f3f4f051fff44ffffffbfff8c3f4f141f6f04ffffffffcff43f6fa63f5f55ff4f3f3feff61f",
  "4f0f1f4f041f4f0f5fff04ffdfcd3f6f3f3f6f22bfefea3fff333fff223f6f327f6f663f6f2ffffff23f6f",
  "a33f6f76ff6f7f3fefffffffff3f6f223fff2f7f6f33ffffebffef9fff6f32ffcff8ffcf10ffff10ff7f10",
  "ff4f30ffffffffef32ffffffff4f54ffdfbfffcff2ff4f12ffff10ff4f1fff6f10ffcfd91f6f1f1f4f005f",
  "4f441fcf103fff201f5f10ff4f001f4f0fffcf00ffffff3f5f44ff4f3f3fcff01f4f021f4f001f4f0f5f6f",
  "f0ffdfd9ffffff9fcf881f4f401fcf103fff221f4f101f4f003f4f02ffcf0f1f4f90bfcfcdff4f3f3fcff0",
  "1f4f029fcf881f4f0f5f6f00ffcfcbbf6f1fbf4f10bf4f40bfcf98ffff11bf4f10ff4f30ffffffffcf00bf",
  "ff80ffcfccff4f3fbfcff0bf4f02bf4f00bfff0fff6f00ffcff93fff3f1fff08ffff481fff18bffff81fff",
  "1fffff089fff8afffff81fff883fff4dffff3f3ffff81fff2a1fff0f1fff1g12/91f6f1f9fcf88ff4f401f",
  "cf103fff001f4f101f5f11ffff8affcf001f5fa03fff66ff4f3fffcff11f4f02ff4f001f5f1f5f6f00ffcf",
  "f91fffff1ffff0ffffff3ffff0bffff81ffff01ffff03ffff2ffffff1fffff3ffff4ffffff3ffff01fffff",
  "1ffff01fffff7ffff4fffffb9fefbf5f6f645f6f641fff3f3fff201f6f30ffffff1f7f33ffff311f6fb03f",
  "6f64ff6f3fffffffff6f221f6f201f6f3f5fff2fffefeb9fef9fbfefaa9fdff9ffffffbfff889fcf989fcf",
  "899fdf9bffff88bfcf88bfcfccffefbfbfdff89fcfaa9fcf999fcf8fdfef88ffcfcg109/3f6fff3f4f00ff",
  "4f403fdf11ffff4fff4f30bfdf997f4f66ffffff3f4f903f4f44ffffff7fcff6ffffff3f4f003f4f0fffef",
  "88ffcff95f6f5f5f4ff45f4f465fcf547fff555f4f565f4f4f5f4f46ffef4f5f4fc47f5f55ff4f7f7fdfff",
  "5f4ff65f4f44ffffff5f6f45ffcfcdg108/9fefbf1f6f001f6f4f3fff32bfffffff6f10ff6f031f7ff2ffe",
  "f881f6f803f6f44ff6f3f7feff45fff4f3f6f011f6f0f5f6f10ffefc95fffdf1fcf801fcfc01fcf903fff8",
  "01fcf90ffcf801fff82ffcf801fcf80ffffffffcfbf3fcff01fcf821fcf801fcf8f7fff80ffcfcd3f6f3f3",
  "f7f3f3f6f6f3fef3f3fff2f3f6f3f3f6f2f3f6f2fffff3f3f6fafff7f6fff6f3f3fefff3f6f2f3f6f2f3f6",
  "f2f7f6fffffefef"]

/-- Packed bitset 23 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask23 : Nat := sunMask% [
  "g11/ddffffd9ffffdffffffdfdffdffffffffdg11/dffdg14/dg17/dfbffffffdg40/bg47/bg11/bfffffb",
  "g43/bg21/bg163/9fdfffffffffdg10/dffffff9ffffdffdfffffdfffdffffdffdg21/dfdffdg36/dg11/b",
  "fffbf9fffbg12/ddfffffbg16/dffffbfbfffffbg35/bg11/bfffffbg23/bg23/bfffffbg49/dg11/dg11/",
  "dg35/dg33/9g11/9fdfff9g13/dfffffffffbg23/9fdfffbfdg135/dg71/dffffdg11/dg142/bg11/bg17/",
  "bg23/bg11/bfffffbg233/bg83/bg19/bfffbfffffffbg11/bfffbfbfffbg17/bg11/bg19/bfffbg23/bg1",
  "7/bg11/bfffffffffdfffffffbfffdg19/bfffdfffffffbfffffbg13/dffffdffffffdffffdfffffdg23/d",
  "fffffdg17/dffffffdg40/dffffffbfffbg11/bfffffffffdffddfdffdg22/bfffdffdbfffbfffffbdg449",
  "/dfffffdg17/dfffffdg47/dg24/dfdffddfffffdffffdfffffddfdfffdfffffffdg39/dg16/dg120/dg47",
  "/dg167/bfffbfffffffbfffffbfffbfffffffbfffbg17/bg13/bg17/bg17/"]

/-- Packed bitset 24 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask24 : Nat := sunMask% [
  "g30/dg25/dffdg14/dg393/dg13/dg38/dg36/dg11/bfffbfffffbg12/dffffffbg16/dg12/bg77/bg23/b",
  "fffffbg61/dg47/dg33/9g11/9fffff9g23/bg167/dg653/bg117/bg21/dfffffffbfffdg31/bfffffbg60",
  "/dfffffdg17/dg47/dffffffbfffbg11/bg12/dffdffdg30/bfffffffffbdg558/dfffffdg11/dfffffdg6",
  "4/dg388/bg49/"]

/-- Packed bitset 25 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask25 : Nat := sunMask% [
  "g59/dg401/dg11/dffdg14/dffdg23/dffdg428/dg935/dg11/dg98/dfffffdg65/dg32/dffdffdffdg632",
  "/dg495/"]

/-- Packed bitset 26 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask26 : Nat := sunMask% [
  "g35/dffffffffdg11/dffdg380/dg32/dffffffffdg38/dg71/dg587/dg704/dg11/dg98/dfffffdg65/dg",
  "35/dffdffdg41/dg455/dg23/dg47/dg26/dg531/"]

/-- Packed bitset 27 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask27 : Nat := sunMask% [
  "g17/dg41/dg401/dg11/dffdg14/dffdg23/dffdg374/dg17/dg35/dfffffdg212/dg797/dg29/dfffffdg",
  "65/dg32/dffdffdffdg26/dg470/dg23/dg47/dg50/dg11/dg495/"]

/-- Packed bitset 28 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask28 : Nat := sunMask% [
  "g53/dfffffdg29/dg17/dg22/bg11/bg11/bg47/bfffffbg237/dffdg11/dffdfffffdffdffdg14/dffdg1",
  "7/dfffffdffdg46/bfffffbfffffbfffffbg291/dfffffffbfffffffffdfffffdfffffdfffffdfffffdfff",
  "ffdg17/dfffffdfffffdg77/dg134/dg220/bg161/bg59/bg29/bg23/bg47/bg35/bg11/bfffffbg53/bg4",
  "1/bfffffffffdfbdffffffffdffffffffdffdg23/dffdffffbfffffbffffffdg125/dffffbdffffbdffdff",
  "fffdfbfffffffffdffdffdffdg14/dg11/dfffffdfbg12/dg230/dg13/bfffffbfffdfbfffffbg23/bfffd",
  "fffffdg783/"]

/-- Packed bitset 29 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask29 : Nat := sunMask% [
  "g59/dg401/dg11/dffdg14/dffdg23/dffdg392/dg35/dfffffdg920/dffffffffdffffffffdffdg23/dff",
  "dg143/dg32/dffdffdffdg14/dg1113/"]

/-- Packed bitset 30 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask30 : Nat := sunMask% [
  "g461/dg11/dg17/dg82/bfffffbg588/dg220/bg251/bg23/bg47/bg149/bg11/bdg17/dg29/dffffbg150",
  "/dg23/dfffffdg298/bfffffbfffffbg23/bg793/"]

/-- Packed bitset 31 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask31 : Nat := sunMask% [
  "g59/dg29/dg359/dg11/dffdffffffffdffdg14/dffdg23/dffdg374/dg17/dg29/dfffffdfffffdg212/d",
  "g707/dg17/dg29/dg155/dg20/dfffffdffdg14/dg11/dg1101/"]

/-- Packed bitset 32 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask32 : Nat := sunMask% [
  "g59/dg29/dg17/dg1061/dg707/dg17/dg29/dg17/dg131/dfffffdg29/dg47/dg1080/"]

/-- Packed bitset 33 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask33 : Nat := sunMask% [
  "9fffff9ffff99ffff9dffffbffffffdfdff99fdff9ffdfffffdfff9fdff9g24/bfdff9ffdffffffff9ffdf",
  "f9g17/bg41/bg41/bg228/9fdfffffffffdg10/bdfdfff9fdff9dfdfffffdfff9ffff9bfdfffffdg15/9fd",
  "ff9ffffffdffff9g23/bdg11/dffff9dffffdg12/dffff9g17/bg11/bg30/bg17/bfffffbg47/bg23/9fff",
  "ff9fffffdfffffdfffffbfffffdfdfffbfdfffffdfffffffffdfdfffbg31/dfffdg17/dfdfffdg17/9fdff",
  "f9fdg11/dfff9fdfffbg23/9fdfffbg125/bfffffbffffdfffffdg36/9ffffdg24/9ffffdbg10/dg666/bg",
  "59/bg11/bfffffbg17/bfffffbffff9fffffbffffffbffffbbg10/9g17/9bg11/bffffbffffffbfffffbg1",
  "6/9bfffffbfdff9fffff9fffffbbffffbbffff9ffdff9ffffffffdfffffdff9g17/bfffffbffdffbbg10/9",
  "ffdff9dfffffdg22/bdffffddffff9g12/dg22/bg23/dfffffbdg10/ddffffddg11/dffffdg18/dffffdg2",
  "4/dffffdg242/dffffffffdg14/dffdffdffdffdg11/dffdffdg23/dffdffdffffffffdffdffddfffffdfd",
  "fffffffffdg13/dfffdfdfffdfdfffffffffdfdg11/dg15/dg11/dfffffffdg111/9fffff9fffff9g29/dg",
  "11/9fffffbg23/bfffffbfffffdg119/bg11/bg11/bg11/bg17/bg35/bg17/"]

/-- Packed bitset 34 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask34 : Nat := sunMask% [
  "ffffffbfffffdg17/dfdg11/dfffffffffbfdg35/dg345/9fdg21/dfdfff9g13/dfff9fffffffdg21/dg11",
  "/dg29/dg17/dg155/bg143/dg17/9fffff9g17/9g29/9fffffbg1121/bg25/dfffffdg33/bg563/dfdffff",
  "fffffdg13/dfffdfffffffdg177/dg47/9g29/bfffffbfffffdg173/bg35/bg17/"]

/-- Packed bitset 35 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask35 : Nat := sunMask% [
  "g17/dg41/dg29/dg350/dg32/dffdg14/dffdg23/dffdg350/dg23/dg17/dfffffdg29/dg140/dg77/dg78",
  "5/dg29/dg17/dg98/dfffffdffdg26/dg140/dg47/dg29/dg242/dffffffffdg14/dffffffffdffdg11/df",
  "fdg26/dffdg26/dg23/dg11/dg495/"]

/-- Packed bitset 36 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask36 : Nat := sunMask% [
  "9fffff9fffffdg10/bffffffdfdffbg14/dfffbg37/dffffffffbg336/9g22/bffffffbffffbg12/bg34/b",
  "g11/bg36/dffffbg41/bg11/bg54/bg77/9fffffdg11/bfffffdfdfffbfffffffdg47/dfffdg23/dg17/9f",
  "ffff9g17/bg35/bg953/bg41/bffffbg12/bffffbbg41/bffffbg53/bbffffbg11/bffffffffdg32/bffdf",
  "fbbg10/bg470/dg11/dg17/dg23/dg27/dfdg23/dfffdfffffdfdg23/dg153/dg35/dg53/dg173/bg53/"]

/-- Packed bitset 37 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask37 : Nat := sunMask% [
  "dfffffdfffffdg17/dfffffdg172/bg228/9g22/bdfffffbffffbg12/bffffbbg28/bg11/bg36/dffffbg1",
  "8/dffffbg17/bg11/bg30/bg17/bfffffbg77/9fffffdg17/dfffffbg17/dfffffbg35/dg17/dfdfffdg17",
  "/9fdfff9fdg11/dfffffdfffbg25/dfffbg179/dg713/bg59/bg35/bfffffbffffbfffffbg11/bg11/bg17",
  "/bbg11/bffffbg12/bg16/bg11/bfffffbfffffbfffffbg11/bg17/bg23/bfffffbg17/bg440/dg23/dfff",
  "ffdfffffdg11/dfffffdg23/dg17/dg231/bg41/bfffffbg263/"]

/-- Packed bitset 38 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask38 : Nat := sunMask% [
  "g17/dg23/dg17/dg29/dg17/dg11/eg23/eff7g47/7fffff7ffffffffeg120/bg23/bfffffbfffffbg11/b",
  "g23/bg35/dfffffdffffcg11/cdg10/dg17/cg18/dffffefffffcg11/effffffbfffffdffffcbg17/9fdff",
  "ebfdffdbfffffffdfff9fdffeffdfffffffffbfdfffffdffeffdffcbfdg15/df7fffff7fff9ffffdg11/d9",
  "fdfff9fdffdbg19/5g17/dfffff7g11/7ffffffffddfffff9fffffdg17/dfffff9g17/9fffffbg17/9g31/",
  "7fffdf5fff9f5g15/9fdfff9f5fffbfdfffffdfffffdfffbg11/bfffff9f5fffff5fffbf5fffff7g119/7f",
  "ffff5ffcdfdg15/dfdffeffffffffdfffffffffdf7ffdff5g15/df5ffeff5ffcdfdfffff7g15/9ffffd9fd",
  "g15/9fdfff9fdffdbfdfffffffff9fdffdbfdg15/bfdfffffdfffffffffdg10/dg108/bfffffbf7ffeg17/",
  "efffffeff7fffbg11/bf7fffbg29/bfffffff7g17/7ffeffdffefffffdfffffcfffffeffdffdg20/5g17/5",
  "ffeffffffffdffffffffefffffdg114/9fdffc9fdffdfffffdffffff9fdfff9fdffdg12/9fdffcffdg17/d",
  "ffeffdffc9fdffffffffeg14/7ffcbf7ffdg20/7ffdg12/bffffcg12/bg10/efffffcg17/dbfffffbg35/b",
  "g35/bg11/bg31/7g23/7g17/7g29/7fffff7fffff7fffffffffdfffffdffffdg17/ddg23/dg23/dg10/ddg",
  "17/bfffffff7g20/ebg11/bg11/bf7ffebf7g23/7ffeg18/9g10/e9fdffdg11/cffdffe9ffffdbg35/9fdf",
  "feffdffd9fdg131/dfffffdffcg14/dffeffdffdffdg11/dffcg26/dffcg11/efffffdg224/7fffbf7g23/",
  "7g15/bf7fffbf7g23/7fffbf7fffff7fffffffffdfffffdfdffcdfdffcfffffdfffffeffdfffffdffdg12/",
  "dffffcg14/dfffdfdffeffdffcffdffffffffeffffffbf7fffbf7fffff7g21/bg49/7fffbfffffff7fffff",
  "ffff"]

/-- Packed bitset 39 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask39 : Nat := sunMask% [
  "g59/dg29/dg17/dg443/dg29/dg290/dfffffdg17/dfffffdg11/dfffffdg29/dfffffdg134/dg77/dg677",
  "/dg29/dg17/dg29/dg17/dg656/dfffffdffdg14/dfffffdffdffdg11/dffdg26/dffdg558/"]

/-- Packed bitset 40 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask40 : Nat := sunMask% [
  "g41/dg17/dg29/dg17/dg443/dg29/dg509/dg77/dg29/dg95/dg443/dfffffdg23/dg47/dg29/dg29/dg1",
  "7/dg47/dg449/dg11/dg11/dg47/dg569/dg29/dg17/dg29/dg126/"]

/-- Packed bitset 41 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask41 : Nat := sunMask% [
  "g143/eg65/eg330/bfffffdfffffbg17/9fffffbg17/9g35/bg17/dg11/dg17/dfdfffdfdg23/dg51/9fff",
  "ffdg23/bg17/9fffffbg17/dg35/dfdfffdfdg15/9fdfff9fdfffbfffffffdfffffdfffbg11/bg13/dfffb",
  "g136/edg22/eg18/dg28/efffffeg24/dfffff9fdg15/9fdfffbg17/9fdfffffdg483/bfdfff9fdg15/9fd",
  "fff9fdg15/9fdfffffdg23/dfffffdg26/ebg41/bffffeg12/bg16/eg674/dfffffdg17/dffeffdfffffdg",
  "11/dffeg26/dffeg11/eg234/bg41/bfffffbg53/dfdffeg17/effdfffffdg15/dffffeg18/dffffeffdff",
  "effdffffffffeg114/"]

/-- Packed bitset 42 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask42 : Nat := sunMask% [
  "g119/eg23/eff7g53/7ffffffffeg341/eg98/7fffff7g23/dfffffdg23/7g35/7g125/dg23/dfffffdg17",
  "/dg518/eff7g17/7g41/7g23/dffeg17/effdg23/5g17/7g11/dffffffffeg122/dfffffdg17/dfffffdg1",
  "7/dfffffdg23/dfffffdg287/7g29/7fffff7fffff7g125/7g50/eff7g23/7g32/effdg68/effdg137/dff",
  "fffdffeg20/dg17/dffeg26/dg14/eg546/"]

/-- Packed bitset 43 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask43 : Nat := sunMask% [
  "9f9d99999f99fb9df9fbbffbbbffbb9f9dffbdbd99fdddddf99f9fbfbfbffddddffbbg22/99d9bbbffbbff",
  "bfbg109/9ffdf9fbfffbfffdfdfbfffbbbfffbbbffff9bfdf9dffdfd9bfff9bffffffffdfddbfff99bfdfb",
  "fbfffbfffffffbfdf99bfff99bfdfd9ff99f9fb99ffbb99g13/99fdbf99b99fddfddf99bf9fbbbfbffdfdd",
  "fffffff99bd9g14/9bd9fddfddfb9b9ffffd999fbd9f9fbd99ffbfbbbfbfbbbf9ddbffbfbfbfffffff9df9",
  "9ffffbffffffffddfddfddddffbfbbffffffff9ddd9f9f999fdd99ddffddfdfffddg19/dfdfffdfdfdfdfd",
  "ddg13/dfdddffffffddfddg14/dfdddddfdffddfddd9f999ddfdfddfbfd9fffbbfffbfbbf999dbf99b99df",
  "fffffbf9fddbfffbffffffff99b9d999d9fbbfbbg13/9ff9bd99999f9f99999bb9f9fbf999fbbbbbg12/9b",
  "ffd9dfdddd9b9f99ffffffffdddddb9bfdbbbfbbbbfbbbfffffffb9df99bfb999b99g110/9f9999b9f999f",
  "bf99dfbbbbfbbfbfbf99dbf99b999ddddddb9bf99bbbffffddddddd9b9999fd9bbbfbbbfffffff99d9999f",
  "b9999fd9dffffffd9b9f9fbb99ffbfbbbbbffbb99bdbfddfdddfdfddd99bff9bbg10/d9fbdf99bd9bbbfbb",
  "bfffffff9bdb99ff99999b99d9ff99f99f99ffbf99g13/dffdff99ffdfddfdff99ffbffffffffdfddffbfb",
  "bfddfddfbbfbbffffffff9fd9fbbfbbf99fd9g219/d999f999f9fb999dfffffffbfbbbf9bfbff9bb99ffff",
  "ffff9f99fbbffffdddddf99b9bf99d9bfbfbfbfffffff99f9bf9f999ff999dff9999f9999ffb99f9fbbbfb",
  "fbfbbbf9ddbff9b999fdddddf99f99fbbfbffdddddf99bdbf99d9ffbfbbffffffff99dd9f9fbb9f9999dg1",
  "08/bfbbbffffffffbbbbffbbfbfbbfbbfbbbfbfbbbbbffffffffbbfbfbbffbffffffffbbbbfbbffbfbbfbg",
  "10/bfbfbbfbbfffffffffbbbbbbbfbbfbbbbbfbbbbbbbffbfbbffbfbbbbfbffffffbbbfbbbbbfbg19/bbfb",
  "bbg12/bbfbfbbbbbbfffffff999b99fb9b9dg12/b99fbf9fbb99ffffff9f9f99bbbfbfffdffdd99b99b99f",
  "dbg13/99f9999fb99999b9d9ffbf999f9fffffffffbfbffffffffbbffff9df9f9ddfffd99ffffbbfffffdf",
  "dfffbfbfb9bfdfbfbfbfffffffff9fff999f9f9dffdg110/9f9999b99d99fb99d9fbbfbbbbfbbb99fdbffd",
  "fddddddfdd99ff99bbbfbffdddddd99f99bbbfbbbbfbbbg12/99f999d9999dg108/bf99f9fffffffb9df9f",
  "bbg10/99dffbbbbfbddddfd999ff9bbbfffffdffdfddffddddfffbffbfbfffffff99df9b9fff9db99fddff",
  "fb999ffb9ffffb9fbffbfbbffbb99ffbf99ffb9ddfffdd9ffbbbbffbffffffff9ffb999ffbbg13/9ffb999",
  "ffbd9dffbd9f99d9b999d9ffddddffffffbbfbfb999dff99b9f9ffffff99ffd9bbbffffdfdddd99bd9fb9f",
  "dbfbfbfbfffffff9ddd99dfbdbbfbbff9fff9f99ff99fbff9bfbffbbbbfffbf9ffbfffff99ddffddg13/df",
  "fddddff99d9ff9bg13/dffdf99ffd999fffd9f999b99b9f9ff9999fbbbbbbbfbbf99ddff99bd99ffffff99",
  "9f99fbbfbfffffffdd9b99999f9bbbfbbbfffffff99ff9ddffdd9999fd9f99f99999fffb9ff9fbbbfbffff",
  "ff999dfffffffffdfdfd999ff9bbbffffdddfddd9bf9999dfbbbfbfbfffffffb9ff9fff9f99999ff"]

/-- Packed bitset 44 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask44 : Nat := sunMask% [
  "ffffff99dff9fffffdfffffffbffffffdfffbffff9fdg17/ddg28/9g131/bfffffffffdfbffffbbffffbff",
  "ffffbfffddfffffbg17/dbffffdffffffbg17/bfffd9bg35/bfffffbg11/bbfffffbg16/bg17/bbg10/bg1",
  "2/dffdg11/bfffffbg20/dg17/dffdg20/dffffffff9g12/dg133/bg69/bfbg14/9fffffdfbfffbg17/dff",
  "ffffffdg11/dffffbfffffbg18/9ffffbfff9ff9g117/bdfffdfffffdffffffbbfffff9bfffd9fff9ddfff",
  "fbfbfffffbffffdffffdffffd99fffbfffffbfffffff9bffff9fff9bbg11/bfffbfffffffbffffbbfffbff",
  "ffffdffffdffffffbg23/9bfffffbfffbfffffffbfffffffffb9bg345/dg13/dfffffdfffdffffffffdg10",
  "/ddg10/dg17/dfffffdg27/dfffffbg77/9g133/bbfffbbfffffbbfffbbg12/bg21/bbfffffbg12/bffffb",
  "g29/bbfffbbfffffbffffbbg10/bbbg28/bg17/bfffffbg40/dg11/9fbfffffbfffffdfffffdg22/dbg464",
  "/dfbbg10/bbg15/9bbg20/dffffffbffffbfffffffbbffffbfffddfbfffffffffddfffdfffffdg12/ddfff",
  "ffdffffddffffddg21/dg19/dg10/dg11/bfdffffffffdg18/9dfff9ffffff9dffffffbffffdffffdffffd",
  "g11/bfffffffddffffffffbbfbg14/dg13/bfffbf9fffffffffbfdg17/dfffffffffdfbg27/9g13/dfff9g",
  "13/bffffffdffff9g11/bbfffffbg14/dfdfffbfbg11/99g11/9fffffffff9g10/dfbbfffffffff9f9g23/",
  "bffffddfffffffff99fffffbg12/dffffffffb999fff"]

/-- Packed bitset 45 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask45 : Nat := sunMask% [
  "ffffff99dff9fffffdfffffffbffffffdfffbffff9fdg189/dg23/dg288/dg432/dg17/bffffffbg10/dg1",
  "2/bffffdg11/dg17/9g52/dffffdg30/dg409/dg10/ddg10/dg17/dfffffdg258/bg39/bg59/bg11/bg107",
  "/dg11/dfffffffbfffffdfffffdg23/bg495/dg29/bffffbg17/dg23/dg12/ddfffffdffffddffffdg42/d",
  "g24/dffffffffdg23/9fffffffdffffffbffffdg39/bffbg14/dg19/9fffffffffbg59/9g38/dffff9g54/",
  "9g11/9fffffffffdg10/dg12/bg30/dg10/9ffffffbg23/dffff"]

/-- Packed bitset 46 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask46 : Nat := sunMask% [
  "ffffff99dff9fffffdfffffffbffffffdfffbffffdg181/bfffffffffdffffffbbg15/dg24/dbg11/bg17/",
  "bfffdfbg120/dffdg11/bg47/dg20/dffffffff9g218/bg226/dg35/dg17/dg11/dg17/dfffffdg798/bg3",
  "9/bg19/bg39/bbfffffbffffbbg65/bg40/dg19/bg35/bg464/dg53/dffffffbg12/bfffffbfffdg12/ddf",
  "ffdfffffdg12/ddfffffdffffdffffffdg21/dg53/dg18/dffff9fffffffdffffffbffffdffffdffffdg11",
  "/bffffffffdffffffffbg17/dg31/dg17/dfffffffffdg29/dg31/bg11/bg41/bg12/bg11/bfffffffffdg",
  "23/bf9g23/bffffddfffffffff9ffffffbg12/dffffffffbf99fff"]

/-- Packed bitset 47 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask47 : Nat := sunMask% [
  "fffffff9dffbg20/dfffbg24/dg220/dg263/dg203/bfbg310/bg11/bg11/bg71/bg23/bg359/dfffffdg5",
  "3/dg39/bg77/bg145/bbffffbg34/bffffffbg17/bg34/bg11/bg107/dg11/dg569/bg23/dg169/bffffdg",
  "39/bg37/bg87/bg20/dffff9g35/dfffbg14/9g11/9fffffffff9g23/bg30/dg10/9ffffffbg22/99ffff"]

/-- Packed bitset 48 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask48 : Nat := sunMask% [
  "ffffff9fdffbfffffdg14/dfffbg403/dffdg11/bfffffbg38/dffdg20/dffffffff9g146/bg86/bg11/bg",
  "80/bg122/dfffffdg23/9g35/bfffffbg65/dg521/bg77/bg138/bfffffffbg39/bg59/bg11/bg11/bg95/",
  "dg11/9fffffffbg11/dg23/bg464/dg14/bg15/bg22/dffffffbg13/bffffffffddfbg128/dg38/bg14/dg",
  "20/dffffffffbg17/dg59/dg29/dg17/dg20/dg23/bg35/9g11/9fffffffffdg65/dg29/dfffff"]

/-- Packed bitset 49 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask49 : Nat := sunMask% [
  "9ffffd999ff9fb9ff9fbbffbfbfffbdfdfffbfbff9fffffffddfffbfbg34/99ffbfbfffbg235/bg16/99ff",
  "ff99ffffdg11/bg36/9fffffdfffff9g11/bdff9fffffffbfffbfbfffbf9dg35/dffdfdfffffbg11/9dfff",
  "f9fff9fddfffdg30/dfffffdfffdfdg29/dg21/dffffffddffffbfffffffdg16/bfffffbbffffbbfffffff",
  "ffbfdg16/bg11/bg23/9g10/9ffff9fbfffffbbffbg17/dffdg17/dffffbffffbbfffbfbfffbfffffffb9f",
  "f9fbfffd9f9g117/bffffbfffffdffffffbbfffbf9fffff9fff9ddffffbdffffbffffffdffffdffffd99ff",
  "fbfffffbfffffff9fffdfbffff99g11/9fff9fbfffffbfffbfbfffbf9g11/dfffffdg17/bg11/bfffbffff",
  "fff9fff9g679/bffffbbffffbbbffffbg29/bffffbbg18/bffffbg16/bbbffbg12/bbffffbbffffbbbffbf",
  "fffffbg30/bfffbg19/bg17/b9ffdg13/ddfffdfbff9ffffffbfdfffbfbfffffdffffbfffffbfffbg13/9b",
  "ff9ffffff9b9g435/bffffdffffffff9ff9ffbg10/b9fffffffffdfdfffbfdfffbfbfffffdffffffffddg1",
  "8/b9ff9fbfffdff9ffffffffdd9fff9fffff9fbfffffbfffbd9ffffddffffdffffffdg21/dd9g23/9fffdd",
  "dffffdffffdf9ffffffdffdg11/bg19/dffffffbfffffffffdbdffdfffffffbfffbfffffff9dff9fdfffbf",
  "fffffdfffffddg34/ddg17/dffffdffffdddg23/dfffdfdffff9fffff99fffdfffffdffffffbbffffffdff",
  "fd9bg10/ddfffffbg11/dffd9dfffffbg11/99ffdffffffd99fffdfffffddffffffdg15/dddg10/dg17/dd",
  "fffffffffddg18/dfffffffffddffff"]

/-- Packed bitset 50 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask50 : Nat := sunMask% [
  "9ffffd9fdff9fffffdfffffffbffffdfdfffbffffdg49/dg348/dg14/bg44/dffdg29/9ffdfffdg30/dfff",
  "ffdfffdfdg29/dg29/dg29/bfffffbbg34/bg35/bg15/bfffffffbfffbg38/dg29/9ffffbffffff9g999/b",
  "g47/bg19/bg21/bbg16/bbffffbbffffbbg65/bg40/dg19/bg34/dbg11/dg452/dg14/bg23/bg14/dg19/b",
  "bffffbfffdffbffffffffdddfffdfffffdg12/ddffffddffffdg28/dg41/dg11/dg31/dffffffbffffffff",
  "fdbfffdfffffffbfffbffffffffdffffffffbg49/dg17/dfffffffffdg25/dfffdg31/bg11/bg41/bg11/b",
  "bg10/bffffdfffffdg23/dddg28/ddfffffffffddg18/dg10/dffff"]

/-- Packed bitset 51 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask51 : Nat := sunMask% [
  "9fffff9fdg14/bfffffbdfdfffbffffbfffffffddfffffbg34/ddffffffffbg359/bg43/dg23/dfffbfdg3",
  "5/dfffffdfffffdg29/dg29/dg36/bg81/9ffffbg32/dg27/bffffbg14/9g11/9g230/bg11/bfffffffdg1",
  "1/dg39/bfffffffdg688/bg47/bg19/bg21/bffffbg12/bfffffbg10/bg107/bffffffffdfffffbg20/bg1",
  "3/dbg11/9g467/9fffffffffdfdfffffdfffffbg15/dg19/9g11/9fffffffffdg24/dffffddffffdg60/dg",
  "53/dg42/dg21/dg35/ddg17/dffffdfffffdg24/dfffffdffffbfffffbg17/bg47/bg19/bg123/"]

/-- Packed bitset 52 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask52 : Nat := sunMask% [
  "ffffff9fdfffffdffdg11/bffffffbg403/dffdg17/bg38/dffdg20/dffffffff9g47/dg74/dg23/bg86/b",
  "g11/bg80/bg117/bffffbfffffdffffffbffffbg11/9dfffffbg23/9ffffbfffffbg18/bg16/dg17/bg53/",
  "bg696/bfffffffbg39/bg19/bg39/bfffffbfffffbg11/bg73/dg23/bfffffffffbfffffffbg35/bg11/dg",
  "452/dffbg11/bg23/bg14/dg20/bffffffffdffbg125/dffdg53/dg20/dg86/dg29/dg17/dg26/bg53/bg1",
  "1/bfffffffffdg23/dg71/dfffff"]

/-- Packed bitset 53 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask53 : Nat := sunMask% [
  "ffffffdfdfffffdg14/bffffffbfbg15/bfbg35/9g261/9fffff9g17/bg82/bg71/bg108/dg37/bg15/bg6",
  "5/9ffffbg11/bg20/dg47/dfffffffffbf9g242/bg59/bg696/bg47/bg19/bg21/bffffbg12/bfffffbfff",
  "ffbg11/bg97/bg17/bg35/bg11/bg449/dfffffbg11/dg23/bfffffdfffffffffdg19/9g11/bg125/dg51/",
  "dfdg23/dg21/dg35/dg23/dfffffdg41/dg31/bg33/dg29/dfbg111/"]

/-- Packed bitset 54 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask54 : Nat := sunMask% [
  "ffffffffdffbffddfbg11/bffffffbffdg23/dg29/dg137/dg23/dfffffdg17/dffdg26/dffdffffffffdg",
  "58/bg35/bg12/bg10/d9g17/bfffffdg34/dffffffdfffffbg10/ddg20/dg26/dg11/dg47/dffdffdg16/d",
  "g12/bg46/dg27/bff9ffff99g13/bfffffbfffffbg44/bg35/bbg125/dg13/bfffdg11/dg29/dfbfffffbf",
  "ffffffffdg11/dg11/dfffff9fffffbg17/dfffffdg35/bg17/9fffff9g340/9g14/bffffffffbg17/bfff",
  "ffdfffffdg23/9ffffffffbg23/bfffffbg47/bg29/bg129/bg11/bg11/bg32/bffffffffbg56/bfffffbf",
  "fbffffffffbg47/bffbg38/bfdfff9fbbffffffff9fffffffbg11/9g23/bg21/9ffdg20/bfffff9ffdffdg",
  "20/dffffffffbffdfbg18/9ffdg413/bfbffffffffbdfffffffbdfb9g124/dg41/bg20/bg14/dffffffffb",
  "g12/dg35/dg29/dg23/dg20/9fbff99fbfffbfbfffbffffddffffbdg16/bg20/bg14/9g11/9fffffffff9g",
  "16/bffffffbg17/bg34/bg18/9fffff"]

/-- Packed bitset 55 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask55 : Nat := sunMask% [
  "ffffffffdffbfffffbg264/dg97/bg165/dg109/dg59/dg35/9g14/bfffffbfffffbg80/bg188/bfffffbg",
  "587/bg47/bg216/bg71/bg107/dg11/9g583/bfffffffffdfbg167/bg170/bfffffbg14/dfffffbg17/bg2",
  "0/bg14/9g11/9fffffffff9g16/bffffffbg52/bg18/9fffff"]

/-- Packed bitset 56 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask56 : Nat := sunMask% [
  "ffffffffdffbffdffbg11/bffffffbg343/bg35/bg23/dg59/dg23/dg21/dg109/dg59/dg35/dg14/bffff",
  "fbfffffbg80/bg140/bg47/bfffffbg581/bfffffbg47/bg29/bg258/bg11/bg97/bfffffffff9fffffffb",
  "g11/bg23/bg539/bfffffffffdfbg125/dg41/bg273/dg95/dfffff"]

/-- Packed bitset 57 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask57 : Nat := sunMask% [
  "ffffffffdffbffdffbg11/bg350/bg59/dg59/dg23/dg21/dg109/dg59/dg35/dg14/bfffffbfffffbg221",
  "/bg47/bfffffbg470/9g23/bg53/bffffffffbg29/bg47/bg29/bg258/bg11/bg95/bg101/bg11/dg481/b",
  "g11/bg125/dg41/bg44/bg12/dg215/9g23/bg17/bg34/bg18/9fffff"]

/-- Packed bitset 58 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask58 : Nat := sunMask% [
  "ffffffffdffbffdffbg11/bffffffbffdg23/dg352/bg23/ddg82/dg21/dg89/dffdg16/dg59/dg35/dg14",
  "/bfffffbfffffbg80/bg140/bg47/bfffffbg33/dfffffdg23/dg59/dg463/bg47/bg29/bg258/bg11/bg8",
  "9/bg17/9g583/bg11/bg225/dg35/dg53/dg227/"]

/-- Packed bitset 59 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask59 : Nat := sunMask% [
  "ffffffffdffbffdffbg11/bffffffbg26/dg28/ddg236/bg23/9fffff9fbfdfdfffff9fffdfbfbfffffffd",
  "g27/bfffffffffbg14/9fffff9fffffffbfffbfbfffdfffffbg36/dffffbg11/dfffff9dbg51/dg47/dffd",
  "ffdffdg25/bbg10/9dfffffdffffffffbfffdfbg13/9fdfbffdg28/d9dg12/bfffffbfffffbg80/bg117/b",
  "ffbfbfff9fffffbffbffffbfffdffffffffdfffffbfffdg28/bfbfffffffffdfffffbffbg14/9fffff9fff",
  "ffbfbfffffbg53/bfffffffffdfffff9dffff9dg41/dg400/bffffbbfbffbffbfffbg10/bg29/bffbfffff",
  "ffffbg10/bffffffffbfffbg134/bffbffffbffffffbg14/bg37/bffffffbg14/bffffbg12/bfffffbffff",
  "fbffbffffffffbfffffbg44/bg14/9fdfffff9g15/bf9fffffbfdfffffff9fffdfffbfffffffffdfdfdg21",
  "/bfffffffff9f9fdg447/bffbffbg11/bg23/bg24/bg10/bdg10/b9ffffffffbg17/bg11/bg35/bg29/bg1",
  "9/ddg52/dfdg21/dfffffffdg13/dg33/dfdg27/dfffffdg19/dfffffdg11/dffffbffbffbffbffbffffff",
  "dfffffffbg13/dg15/bffbffffdbg18/dfffdfdfbg111/"]

/-- Packed bitset 60 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask60 : Nat := sunMask% [
  "ffffffffdfffffdffbg11/bffffffbg317/9g11/dfffff9g82/bfffffbg71/bg102/dg79/dg35/dg14/bg1",
  "1/bg80/bg117/bffffbg17/bg12/dfffffbg34/bg18/bg28/bfffffbg53/bg470/bffbfffffbg14/bg53/b",
  "ffffffffbg252/bfffffbg11/bg89/bfdfffffbfffffffff9fffffffbg11/dg23/bg461/bffbg38/bg35/b",
  "g11/bg125/dg77/dg339/"]

/-- Packed bitset 61 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask61 : Nat := sunMask% [
  "ffffffffdfffffdffbg11/bffffffbg317/9fffff9fffffdg11/bg47/bg34/bg71/bg102/dfffffdg25/bg",
  "11/bg15/bg19/dg35/dg14/bg11/bg80/bg153/dg88/bg59/bg696/bg29/bg37/bg21/bffffbg12/bfffff",
  "bfffffbg11/bg91/bg23/bg47/bg449/bffbffbg35/bg35/bg11/bg125/dg53/dg23/dg153/dg71/dg113/"]

/-- Packed bitset 62 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask62 : Nat := sunMask% [
  "ffffffffdffbffdffbg11/bffffffbg26/dg290/9g11/dfffff9g15/dg27/bfffffffffbg14/dfffffdfff",
  "ffffbfffffffffdg42/dg16/dfffffdfbg102/dg63/dfbg13/dg35/dfdg12/bg11/bg80/bg122/bfffdg13",
  "/bg12/dfffffffffdg30/bfffffffffdg23/dfffffdfffffffbfffffbg53/bg15/ddfffffdg41/dg405/bf",
  "fbfffffbg14/bg32/bg20/bffffffffbg168/bg59/bffffbg24/bg11/bfffffbg93/dfffffffdfffdg13/d",
  "g529/bg35/bdg10/bg39/bg35/bg29/bg20/dg76/dfffffffdg331/"]

/-- Packed bitset 63 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask63 : Nat := sunMask% [
  "g14/dffbg11/bffffffbg317/9g11/dfffff9g53/bg34/bg71/bg102/dfffffdg25/bg11/ddg14/bg19/9g",
  "35/dg26/bg80/bg153/dg80/dfffffffbg59/bg15/dg710/bg77/bfffffbfffffbg11/bg619/bg35/bg35/",
  "bdg10/bg39/bg65/bg20/dg76/dg339/"]

/-- Packed bitset 64 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask64 : Nat := sunMask% [
  "8ff8f78f12ff8f09f3ff00f3ff6ff39f1ff38f0afbffffff8f08f39f13f3ffffffeffff3fffdf3ff33ffff",
  "93f3ef00f7aff0fbcf00f3efffffef4ef7ef4df6ffccffef4cf6ef5ef6ef4cf6ffffffff4df7ff4effef4c",
  "f6effff7ffffffefeefeffdfffff5df7effcf6efccfefffdf79ffbfb9ff9f3fff9fbbff9ff9ff9f7fffbf3",
  "fff9ff9ff9f39ffbff9ff9f7dffff7fffdfbfffbf3ffffffbff9f7bff9f39ff9f3fff8f6aff2f28ff1f2ff",
  "fff38ff8f28ff0f28ffafacff0ff8ff8f38ff3f28ff0facffff7fffcfacffafafff7f7aff0f6cff2f28ff0",
  "f28ff8f68ff0f68ff1f2fff4f78ff2f38ff0f3affaf2cff0ffaffaf3affff28ff4f2cffff3fffff2cff3f6",
  "fff3f3aff0f6aff0facff4f68ff8feaffafaffffffff88fb8fc9ff8f8ffa8f88fbcf98ff8f88fb9f9afaff",
  "ccfafffffffffcfacfaafaff9ffbefdcfe8ff8fa8f88fadffef6bf3ff29f15f2ff10f39f50f29f10f29f1c",
  "f2fff0ff9ffdf3df56f6ff50fadf1ff3fffef6df32f2ff93f3ffffffdff0f39f10f2ffffff8f31f28f11ff",
  "ff54f38f70f28f10f2bff8f2cf10ffbffaf38f16f28f70f2ff1ff3fffcf2cfb2fafff7f7af10f6fff2f68f",
  "10f28ff8f7cf5cf78f01f3ff00f38fc0f38f01f38f08f3ef22ff9f0cf3ff42f39ff0f3ef2ff3fffef3ff32",
  "f3ff93f3bf31f7aff2f38f00f38ff8feffffff8ff9faffdcffffcdfacfccfeafaafadf99ff8f88ff8f8aff",
  "9fc8facf8ffbffffffffaafbff9bfbefceff9ff8faaffafadff9f6df08f2df01ffff01f3ffffffff0cf2df",
  "0af2ff88ffdf1bf3df12f2df40f2df0ff3fffcf2ff33f3ff9ff3ff00f6dff0ffdf00f2ffffff9f11f38f19",
  "f2fff0f3cf40f28f01f29f08f2cf44ff8f08f38f02f29f40f2ef0ff3fffcf2ffb3f3ffd3f3af20f68ff0f2",
  "9f13f38ff8f68f00f3ffffffff00f38ff0f2ff02f28f08facf04ff8f28f3bf22f28f40f2cf0ff3fffef2ef",
  "22faff9bfbaf0ff68ff0f28f00f2fff9f7ff4df6ffffffff4df7ffffffff0cf2ff08feff0affff08f3ff1f",
  "f3ff68f2ff4ff3fffdfbff2af2ff9bf3ff09f6fffaf2ff08ffcffcf6cf44f6cfc5f6ff4fffcff4f6ef66f6",
  "df5ef6cf44ffcfccffdf57f7ffffffcffff7fffef6cf6ff6ffd7ffefdcf6cff4ffdf44f68ff8f7cfa2f2cf",
  "65f6ff2ff3ffffff8f20f6cf28f2df31ffffffff8f22ff8ff0f2cf6ff7fffcf2cfaafaffb3fbaf20ffaff0",
  "f29f20f29ff9f79f91f79f11f3ff11ffdf51f39f11f39f99fbff19ff9ff9f39f53f39f51f3ff3ff3fffdf3",
  "df33f3ff93f3bf11ffffffffbf33f3cff8f68f2ff28fadfaff22ffff60f28ff8f2af29f2ffffffcf6cf78f",
  "22f28f60f2cf2ffffffcf2cfaafafff3f3efaff69ff9f38f20f2affaf6af2ff2af23f2fff2f7af62f2aff2",
  "f2bf6af2efbaffaf3af3af62f2af6ff2effffbfffef2efaafaffb3f3afa2f6ffffffaf22f2cffff6df00f2",
  "cf1bf2ffffffef66f2df99fbff0cf2fff2ffcf98fbff02f2ffffffef6ff3ffffffcf22f2ff9ff3ff11f7cf",
  "f0f3cf02f2g108/9ffbf7df55f7df11f3ff11ff9ff9fb9f91f39f19f3df11ffffffff9f9ffb9f75f3df1ff",
  "bfffdf7ff33f3fff3f3bf13f79ff3f39f99f39ffff7af26f68f0df6ff8cff8fccfeffffff8f0cf7cf04ff8",
  "ffcffaf27f6ff54f6fffffffffef6cf26f6ffd7f7aff6ff8ffcf69f04f68fffffaf0fff8g11/cf4fff8f0f",
  "ff8f2fffdf1fffcf0fffffffff8fffffcf0fffffffffcf2fffffdfffef2fff8fffffaf2fff8ff8f69f11f3",
  "9f05faff00f3ff51ff8f88fa8f0af2cf00ff9f08f3ff02f28f51f2ff8ff3fffcf2cf66ffff9ff3bf00f68f",
  "f8faff02f2cffcff8f10ff8f11ffff1fff9f51ffff10ff8ff8ffdf1fff8f18ffff12ff8f54ffcf1ffffffc",
  "ffcfb3ffff9fffffffff8ff8ff8ff0ffcffcf6cffcfedff5f6fffcffdff4f6cff4f6cffcf6cff5ffcffcf7",
  "cff7f6cff4f6cffff7fffdf6fff6fefff7f7effff6cff4f6cff6f6affbff9f01f38f11f3ff03f38f41ffff",
  "01f38f09f3cf01ff8f09f38f03f38f41f3cf1ff3fffdf3ffffffffb3f3ef01ff8ff1f38f01f39ffdf78f20",
  "f68f01f6ff31f78f4ffeffc2f6ff08f6dfffffcf4cff8ff3f6aff2ffef2ff7fffdf6cf22f6ff93f7af08f6",
  "8ff0f6cf80f6g108/"]

/-- Packed bitset 65 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask65 : Nat := sunMask% [
  "8ff8f78f12ff8f01f3ff00f3ff6ff39f1ff38f0af3ffffff8f08f39f13f3ffffffeffff3fffdf3ff33ffff",
  "93f3af00f78ff0f38f00f3efffffef4ef7ef4df6ffccffef4cf6ef5ef6ef4cf6ffffffff4df7ff4effef4c",
  "f6effff7ffffffefeefeffdfffff5df7effcf6efccfedffdf79ffbf39ff9f3fff9f39ff9ff9ff9f3fffbf3",
  "fff9ff9ff9f39ffbff9ff9f3dffff7fffdf3fffbf3ffffffbff9f79ff9f39ff9f3fff8f68ff2f28ff1f2ff",
  "fff38ff0f28ff0f28ffaf2cff0ff8ff8f38ff3f28ff0f2cffff3fffcfacffafafff7f7aff0f68ff2f28ff0",
  "f28ff8f68ff0f28ff1f2fff4f78ff2f38ff0f3affaf2cff0ffaffaf38ffff28ff0f2cffff3fffff2cff3f2",
  "fff3f3aff0f68ff0f2cff4f68ff8feaffafaffffffff88fb8fc9ff8f8ffa8f88fbcf98ff8f88fb9f9afaff",
  "c8fafffffffffcfacfaafaff9ffbefdcfe8ff8fa8f88fadffcf6bf3ff29f11f2ff10f39f50f29f10f29f18",
  "f2fff0ff9ff9f3df56f6ff50f2df1ff3fffef2df32f2ff93f3ffffff9ff0f39f10f2ffffff8f11f28f11ff",
  "ff10f38f50f28f10f29ff8f2cf10ffbffaf38f12f28f50f2ff1ff3fffcf2cf32f2ffd7f7af10f6fff2f28f",
  "10f28ff8f7cf54f78f01f3ff00f38f40f38f01f38f08f3ef22ff9f08f3ff02f39ff0f3ef2ff3fffef3ff32",
  "f3ff93f3bf11f7aff2f38f00f38ff8feffffff8ff9faffdcffffc9facfccfeafaafadf99ff8f88fb8f8aff",
  "9fc8facf8ffbffffffffaafbff9bfbefceff9ff8faaffafadff9f6df00f2df01ffff01f3ffffffff00f2df",
  "0af2ff88ffdf1bf3df12f2df40f2df0ff3fffcf2ff33f3ff9ff3ff00f6dff0ffdf00f2ffffff9f11f38f11",
  "f2fff0f38f40f28f01f29f08f2cf44ff8f08f38f02f29f40f2cf0ff3fffcf2df33f3ff93f3af00f68ff0f2",
  "9f13f38ff8f68f00f3ffffffff00f38ff0f2ff02f28f08f2cf00ff8f08f3bf22f28f40f2cf0ff3fffef2cf",
  "22f2ff9bfbaf0ff68ff0f28f00f2fff9f7ff4df6ffffffff4df7ffffffff08f2ff08f2ff0affff08f3ff1f",
  "f3ff48f2ff0ff3fffdf3ff2af2ff9bf3ff09f6fffaf2ff08ffcffcf6cf44f6cf45f6ff4fffcff4f6ef66f6",
  "df5ef6cf44ffcfccffdf57f7ffffffcffff7fffef6cf67f6ffd7f7ef54f6cff4ffdf44f68ff8f78f22f2cf",
  "65f6ff2ff3ffffff8f20f28f28f2df31ffffffff8f22ff8ff0f2cf6ff7fffcf2cfaafaffb3f3af20ff8ff0",
  "f29f20f29ff9f79f11f39f11f3ff11ff9f51f39f11f39f99fbff11ff9ff9f39f13f39f51f3ff3ff3fffdf3",
  "df33f3ff93f3bf11ffffffffbf33f38ff8f68f2ff28fa9faff22ffff60f28ff0f28f29f2ffffffcf6cf78f",
  "22f28f60f2cf2ffffffcf2cfaafaffb3f3af2ff69ff1f38f20f2affaf6af2ff2af23f2fff2f3af62f2aff2",
  "f2bf2af2efbaffaf3af3af22f2af6ff2effffbfffef2efaafaffb3f3af22f6ffffffaf22f2cffff6df00f2",
  "cf13f2ffffffef62f2df99fbff08f2fff2ffcf98fbff02f2ffffffef2ff3ffffffcf22f2ff93f3ff11f7cf",
  "f0f3cf02f2g108/9ff9f7df55f79f11f3ff11ff9fd9fb9f11f39f19f3df11ffffffff9f9bfb9f51f3df1ff",
  "3fffdf7df33f3fff3f3bf13f79ff3f39f11f39ffdf7af26f68f05f6ff8cff8fccfeffffff8f0cf7cf04ff8",
  "ffcffaf27f6ff54f6fffffffffef6cf26f6ff97f7aff6ff8ff4f69f04f68fffff8f0fff8g11/cf4fff8f0f",
  "ff8f0fffdf1fff8f0fffffffff8fffffcf0fffffffffcf2fffff9fffaf2fff8fffff8f0fff8ff8f69f11f3",
  "9f01f2ff00f3ff51ff8f88fa8f0af2cf00ff9f08f3ff02f28f51f2ff0ff3fffcf2cf66ffff9ff3bf00f68f",
  "f8faff02f2cffcff8f10ff8f11ffff1fff9f51ffff10ff8ff8ffdf1fff8f18ffff12ff8f50ffcf1ffffffc",
  "ffcf33ffff9fffffffff8ff0ff8ff0ffcffcf6cffcfedff5f6fffcffdff4f6cff4f6cffcf6cff5ffcffcf7",
  "cff7f6cff4f6cffff7fffdf6fff6f6fff7f7effff6cff4f6cff6f6affbff9f01f38f11f3ff03f38f41ffff",
  "01f38f09f3cf01ff8f09f38f03f38f41f3cf1ff3fffdf3ffffffffb3f3af01ff8ff1f38f01f39ff9f78f00",
  "f68f01f6ff11f78f4ff6ff02f6ff08f6dfffffcf4cff8ff3f6aff2ffef2ff7fffdf6cf22f6ff93f7af00f6",
  "8ff0f68f00f6g108/"]

/-- Packed bitset 66 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask66 : Nat := sunMask% [
  "9fffff9f9fff9f9ffbfffffbfffffb9f9ffbbf9ffbffffffbfdfff9f9g29/9ffbff9ffffffffbdf9ffbg14",
  "/dg41/dg35/dg129/bffffb9ffffbfffffbffffff9ffffb9ffffbg12/bg23/dg17/dfffff9ffffb9fffff9",
  "fffffbffffbg11/bdffffbbffffbdfffffbfffffbg23/dg11/bg10/bg36/dfffffdg17/dg47/dg17/bf9g1",
  "5/bfbfffbf9fffffffffbfffffffdg11/dg35/dfffffffff9ffffb9f9ffffffffbbffffb9f9ffbbffffbff",
  "dfffbg28/bdffffbffffffbf9fffffffff9f9ffbg270/dg11/dg29/dfffffdg653/dfffffdfbfff9fbg41/",
  "bg35/bfffdfffff9fbfffbfffffbffffbbffffbffffffbffffbbffffbfffffbffffffbg28/bg11/bbg11/b",
  "g16/bffbffbg11/bffbffbffbffbg14/bg26/bffbffbffbffffffffbffbffbg216/bfffffffbfffbfbg21/",
  "bfbfffffffffbfffffbfbg45/bfbfffbfffffbfffffbg17/bf9fffbfbfffffdg23/dg17/dfffffbg15/dff",
  "fffdf9ffbff9ffbfffffbffffffff9ffbdf9fffdfdfffffdfffff9fffffdfffffdg17/9ffbff9fffdfffff",
  "ffdffbdfffffdf9fffff9g17/9fffdfffffdfdg11/dfffffffffdfdfffffffffdfffffff9fffffffffdfff",
  "ffdfffffdg11/dg17/dg11/dg11/dg41/dg119/9fffff9fffff9g11/bg29/9g23/dg11/bfffffdfffffdg1",
  "13/"]

/-- Packed bitset 67 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask67 : Nat := sunMask% [
  "9fffff9fffffdg10/bg12/bfdffbffffffffdfffbg37/dffffffffbg234/dg17/9fffff9g17/bg41/dg17/",
  "9g22/bdfffffbffffbdg11/bg35/bg10/bg36/dg113/bfdg29/dg35/dfffffffff9fffffdg17/dfdg11/dg",
  "47/dg11/dg285/dg803/bffffbg12/bffffbbg10/bg35/bg59/bg11/bg41/bg23/bg455/bffffffffdffff",
  "fffffdfdfffffdg11/dg29/dfffdfffffffdffbffffffdfdg27/dfffffdfdg21/dfdg51/dg209/bg17/bg6",
  "5/bg125/"]

/-- Packed bitset 68 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask68 : Nat := sunMask% [
  "bfffffbg23/bfffffbg17/bg145/dg129/bffffbfffffbfffffbffffff9ffffb9ffffbg12/bg23/dg17/dg",
  "10/bffffff9fffffbg17/dfffffbg17/bg23/dg11/bg47/dfffffdg17/dg65/bfdg21/bfdg29/dg35/dfff",
  "ffffff9fffffdfdg15/dfdfffbfffffffdg33/dg13/dg11/dg273/dg11/dg701/bg214/bfffffbg11/bfff",
  "ffbfffffbg41/bfffffbg17/bg440/dfffffdg17/dg11/dfffffdfffffdfffffdg23/dg17/dfffdfffffdf",
  "dfffffdg17/dg11/dg11/dfffffffffdfdfffffffffdfffffffdfffffffffdg239/dg41/dg23/dg137/"]

/-- Packed bitset 69 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask69 : Nat := sunMask% [
  "ffffffdfffffdffffbg11/bffffffbffffbg12/bg46/bg234/9g17/9fffff9g17/bg41/dfffff9g215/dg3",
  "5/bg17/bg65/9ffffb9g10/bffffff9fffffbffffbg41/bffffffbg11/bg1091/bffffbg17/bbg10/bffff",
  "ffbg616/bfffffbg18/dg53/dg131/dg83/dg125/bfffff9g77/bfffffdfffffdg113/"]

/-- Packed bitset 70 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask70 : Nat := sunMask% [
  "g14/bg41/bg47/bg230/bfffffbfffffbg17/bg65/bg335/bffbg14/bffbg50/bg20/bffbg980/bg95/bg1",
  "4/bg17/bg11/bg77/bffbffbg11/bffbffffffffbg14/bg47/bffbg224/bfffffbg89/bg125/bffbfffffb",
  "g83/bffffffffbfffffbg17/bg507/"]

/-- Packed bitset 71 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask71 : Nat := sunMask% [
  "g14/bg17/bg23/bg29/bg17/bg11/7g26/eff7g53/7ffffffffefffffeg113/ebffffafffffbfffffbdfff",
  "fb9ffffa9ffffbg12/9ffffa9ffffadg11/dg16/edffffafffffabfffff9fffff9g17/9fffffbg17/bffff",
  "f9g17/dg29/bffffefffffeg12/dfffff9fbffb9ffffbffbfffffffff9fbffffffffbg17/affbffffffffe",
  "g11/edfffffbf3fff9f7ffbfffffbdfffffdfbffb9f7ffbg12/dfffffff7ffbdffffbg11/bg12/dffffbff",
  "3ffbffffffbfffffff3g17/bfffbfffffff3fffffffffbf3fffbf7g29/7g11/3fffffffffdfffffdg11/df",
  "ffffdfffffdg23/dg163/3ffedf3g17/bffeg18/dfbffeff7fffdg19/bg17/3fffffffff9f3ffb9f3ffbg1",
  "2/9fbffb9ffffbffffffffbfff9fbffbff7ffbg17/bffffffff7fff9ffffbff3ffbg116/7ffeg20/bffbff",
  "7fffff3fffffbfffff7ffbff7ffag17/affbfffff7ffffffffbffffffdfffffdf7ffedffffeffffffdg10/",
  "eff7fffff7g33/dg16/edg125/9fbfff9fbffbffffffdffffb9fbffb9ffffbg12/9ffffbdffffbg12/dfff",
  "fbffbfffbg16/bfffffeff3ffabfbffeg11/bffffffbf7ffbg12/bffffbbf7ffag17/ag11/ebffffbff3ff",
  "ag119/bff3ffbg11/bffbffbff7ffbg14/3ffbg26/bfffff7g11/3ffbg108/9fffffff7g15/dfffff9fbff",
  "fff7ffbff3fffffffff9fbffb9f7ffbg30/9ffffbffbffbdg10/edf7ffeffffffdg11/dfffffff7g33/dff",
  "ffeg20/7ffebfffffbfbfffbg23/bfffffffbg15/bg35/bfffffffbg20/eg17/eg23/eg35/efffffefffff",
  "edfffffdg17/dg35/dg35/dg11/dffffedffffeg18/dg28/eg35/edg10/ebfffffbf3ffbbf3g17/bffbfff",
  "ffbff7fffffbfffbf3ffbbf7ffbfffffbg20/7ffffffffbff3ffbg11/edffffeg17/eg18/dffffeg18/dff",
  "ffeg11/edffffefffffeg108/"]

/-- Packed bitset 72 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask72 : Nat := sunMask% [
  "g146/7g53/7g129/bffffbfffffbfffffbdfffff9ffffb9ffffbg12/bffffbffffffdg11/dg17/dg10/bff",
  "ffff9fffff9g17/dg23/bfffffbg17/dg29/bg29/bffffbbffffbg12/bg28/bg24/dfffffbfffff9g17/df",
  "ffff9g17/dg41/dg343/7fffdf7g39/dg11/dg37/7fffffffffdffffb9ffffbg12/9ffffb9ffffbg12/9ff",
  "ffbg23/bg17/bfffffbg438/bfffff9ffffbg12/dfffff9ffffbg12/9ffffbg23/bg32/7fffbg25/7g15/b",
  "fffffff7g41/7g122/bff7ffbg11/bfffffbff7ffbg17/bg32/7g11/7ffbg762/bf7ffbbf7g20/bfffffbf",
  "f7g15/bf7g29/7ffffffffbff7ffbg12/dg41/dg23/dg137/"]

/-- Packed bitset 73 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask73 : Nat := sunMask% [
  "g116/7g26/eff7g53/7ffffffffeg125/bfffffbg17/bfffffbg179/efffffeg23/bfffffbg41/eg11/eg2",
  "0/7g542/bfffffbg17/bfffffbg17/bg23/bg17/bfffffbg143/bff7g17/7ffbfffffeg17/affffffff7ff",
  "ffffffbg23/eg17/eff7g56/eg455/bff7ffbg17/bg20/7ffbg32/7g14/bg116/7g50/bff7g44/bg11/eff",
  "7g68/eg23/eg125/eg77/efffffefffffeg540/"]

/-- Packed bitset 74 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask74 : Nat := sunMask% [
  "g14/bg71/bg17/bg230/bfffffbfffffbg11/bfffffbg17/bg41/bfffffbg224/bg23/bg407/bfffffbg17",
  "/bg53/bg17/bg659/bg95/bg122/bffbffbg11/bffbffbfffffbg14/bffbg44/bffbg1080/"]

/-- Packed bitset 75 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask75 : Nat := sunMask% [
  "g14/bg17/bg53/bg17/bg551/bg23/bg407/bfffffbg17/bg53/bg29/bg23/bg23/bg47/bg443/bg77/bg2",
  "9/bg95/bg359/bg11/bg11/bg47/bg551/bfffffbg17/bg71/bg219/"]

/-- Packed bitset 76 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask76 : Nat := sunMask% [
  "ffffffffbfffffbffbg11/bffffffbfbffbffffff9fbfffbfbg14/bg20/bffffffdfbg45/dg23/dg29/dff",
  "fffdg139/bffffff9fffff9ffffbffffff9g29/dg17/dffffb9ffffbg17/bg11/bg11/bg59/bg36/dfffff",
  "dg11/dg29/dg17/dfffffdg17/bfffffffbfffffffff9ffdffdffdffffffffbg14/dffffbfffffffffdg17",
  "/dfffffdg11/9ffffbbfbffffffffbfffffb9fbg11/bfffbg34/bg18/bfbffbg123/dg14/dg86/dfffffdf",
  "ffffffbfffffffffdg11/dg17/dg19/bfffffffffdfffffdfffffffbffffffdffdfffffdg14/dffdffdffd",
  "ffffffffdg26/dg20/dffdg17/dg89/dg239/dg17/dg11/dg17/dg29/dfffffdg170/bg37/bfffffffffbf",
  "bfffffffffbfbffbg17/bbfffffbffffbffbfffbfbfffbg37/bfffffffffbg13/bg23/bfffffbg17/bg47/",
  "bg447/bfbffbffbffbfffffffffdffffffffdffdg10/bffffffdg28/bdffdffdffffbffbffffffbfbfffff",
  "bfffffbg23/bfffbfbg17/bg33/bg11/dffdfffffdg14/dffdffffffffdffdffdg17/dg29/dg125/bfffff",
  "bg203/"]

/-- Packed bitset 77 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask77 : Nat := sunMask% [
  "g14/bffbg11/bffffffffbg629/bg98/bg11/bffffffffbg71/bg242/bg59/bg764/bg26/bg128/bg23/bg",
  "47/bg449/bffbffbg35/bg35/bg29/bfffffbg519/"]

/-- Packed bitset 78 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask78 : Nat := sunMask% [
  "g14/bg41/bg290/bg17/bg59/bfffffbg338/bg14/bffbg11/bg38/bg20/bffbg1076/bg32/bg11/bg98/b",
  "g23/bg47/bg449/bffbffbffbg32/bg50/bg14/bfffffbg29/bg489/"]

/-- Packed bitset 79 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask79 : Nat := sunMask% [
  "g14/bffbg18/bg34/bg282/9fffff9g11/9g29/dg58/bg71/bg84/dg17/dfffffdg25/bg12/dffdffdffff",
  "ffffbg19/bfffffffffdg17/dg34/bffffffbg73/bg234/dfffffffbg21/dg37/bfffffffffdfffffdg56/",
  "dg653/bg83/bfffffbg11/bfffffbg37/bg569/bffbffbg12/dffffffffdffdg10/bg35/bdffdg25/bffff",
  "fbg47/bg54/dg416/"]

/-- Packed bitset 80 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask80 : Nat := sunMask% [
  "g14/bg416/bg338/bg14/bffbg11/bg38/bg20/bffbg239/bg59/bg809/bg632/bffbffbffbg32/bg65/bf",
  "ffffbg519/"]

/-- Packed bitset 81 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask81 : Nat := sunMask% [
  "g14/bfffffbg65/bg17/bg30/dg11/dg11/dg41/dfffffdg91/bg41/bfffffbfffffbfffffbfffffbfffff",
  "ffffdfffffffbfffffbg17/bg17/bfffffbg243/dfffffdfffffdfffffdg76/bg14/bffbffbfffffbffbg1",
  "1/bffbfffffbg17/bg20/bffbg230/bffffffffbffffffffbdfbfffffffffdg37/bffbffffffdfffffdfff",
  "fbffbg33/dfffffdg11/dg47/dg35/dg23/dg47/dg41/dg59/dg221/dg220/bg354/dfffffdfbfffdfffff",
  "dg13/bfffffbfffffbfffdg262/bffbffbffbfffffffffdfbfffffbffbdffffbdffffbg14/bg14/bg12/df",
  "bfffffbg540/"]

/-- Packed bitset 82 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask82 : Nat := sunMask% [
  "g14/bg89/bg242/bg17/bg23/bg35/bfffffbg338/bg14/bffbffffffffbffbg11/bg26/bg20/bffbg230/",
  "bg17/bg71/bg755/bg665/bffbfffffbg20/bg26/bg35/bg540/"]

/-- Packed bitset 83 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask83 : Nat := sunMask% [
  "g14/bg71/bg17/bg989/bg17/bg53/bg17/bg755/bg665/bg29/bfffffbg35/bg561/"]

/-- Packed bitset 84 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask84 : Nat := sunMask% [
  "g14/bg332/bg77/bfffffbg338/bg14/bffbg11/bg38/bg20/bffbg230/bffffffffbffffffffbg50/bg20",
  "/bffbg1418/bffbffbffbg32/bg14/bg576/"]

/-- Packed bitset 85 in the quad geo3r01neg z certificate. -/
noncomputable def certificateQuadGeo3R01NegZMask85 : Nat := sunMask% [
  "g681/dfffffdg82/bg17/bg11/bg293/bg17/bdg11/dg53/dffffbg138/dg23/dg47/dg323/dg220/bg354",
  "/dfffffdfffffdg35/dg262/bfffffbg23/bg603/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R01NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo3R01NegZMask1
private noncomputable def m3 : Nat := certificateQuadGeo3R01NegZMask2
private noncomputable def m4 : Nat := certificateQuadGeo3R01NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R01NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo3R01NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo3R01NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo3R01NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo3R01NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo3R01NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo3R01NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo3R01NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo3R01NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo3R01NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo3R01NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo3R01NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo3R01NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo3R01NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo3R01NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo3R01NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo3R01NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo3R01NegZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo3R01NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo3R01NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo3R01NegZMask24
private noncomputable def m25 : Nat := certificateQuadGeo3R01NegZMask25
private noncomputable def m26 : Nat := certificateQuadGeo3R01NegZMask26
private noncomputable def m27 : Nat := certificateQuadGeo3R01NegZMask27
private noncomputable def m28 : Nat := certificateQuadGeo3R01NegZMask28
private noncomputable def m29 : Nat := certificateQuadGeo3R01NegZMask29
private noncomputable def m30 : Nat := certificateQuadGeo3R01NegZMask30
private noncomputable def m31 : Nat := certificateQuadGeo3R01NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo3R01NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo3R01NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo3R01NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo3R01NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo3R01NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo3R01NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo3R01NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo3R01NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo3R01NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo3R01NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo3R01NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo3R01NegZMask43
private noncomputable def m44 : Nat := certificateQuadGeo3R01NegZMask44
private noncomputable def m45 : Nat := certificateQuadGeo3R01NegZMask45
private noncomputable def m46 : Nat := certificateQuadGeo3R01NegZMask46
private noncomputable def m47 : Nat := certificateQuadGeo3R01NegZMask47
private noncomputable def m48 : Nat := certificateQuadGeo3R01NegZMask48
private noncomputable def m49 : Nat := certificateQuadGeo3R01NegZMask49
private noncomputable def m50 : Nat := certificateQuadGeo3R01NegZMask50
private noncomputable def m51 : Nat := certificateQuadGeo3R01NegZMask51
private noncomputable def m52 : Nat := certificateQuadGeo3R01NegZMask52
private noncomputable def m53 : Nat := certificateQuadGeo3R01NegZMask53
private noncomputable def m54 : Nat := certificateQuadGeo3R01NegZMask54
private noncomputable def m55 : Nat := certificateQuadGeo3R01NegZMask55
private noncomputable def m56 : Nat := certificateQuadGeo3R01NegZMask56
private noncomputable def m57 : Nat := certificateQuadGeo3R01NegZMask57
private noncomputable def m58 : Nat := certificateQuadGeo3R01NegZMask58
private noncomputable def m59 : Nat := certificateQuadGeo3R01NegZMask59
private noncomputable def m60 : Nat := certificateQuadGeo3R01NegZMask60
private noncomputable def m61 : Nat := certificateQuadGeo3R01NegZMask61
private noncomputable def m62 : Nat := certificateQuadGeo3R01NegZMask62
private noncomputable def m63 : Nat := certificateQuadGeo3R01NegZMask63
private noncomputable def m64 : Nat := certificateQuadGeo3R01NegZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo3R01NegZMask65
private noncomputable def m65 : Nat := certificateQuadGeo3R01NegZMask66
private noncomputable def m66 : Nat := certificateQuadGeo3R01NegZMask67
private noncomputable def m67 : Nat := certificateQuadGeo3R01NegZMask68
private noncomputable def m68 : Nat := certificateQuadGeo3R01NegZMask69
private noncomputable def m69 : Nat := certificateQuadGeo3R01NegZMask70
private noncomputable def m70 : Nat := certificateQuadGeo3R01NegZMask71
private noncomputable def m71 : Nat := certificateQuadGeo3R01NegZMask72
private noncomputable def m72 : Nat := certificateQuadGeo3R01NegZMask73
private noncomputable def m73 : Nat := certificateQuadGeo3R01NegZMask74
private noncomputable def m74 : Nat := certificateQuadGeo3R01NegZMask75
private noncomputable def m75 : Nat := certificateQuadGeo3R01NegZMask76
private noncomputable def m76 : Nat := certificateQuadGeo3R01NegZMask77
private noncomputable def m77 : Nat := certificateQuadGeo3R01NegZMask78
private noncomputable def m78 : Nat := certificateQuadGeo3R01NegZMask79
private noncomputable def m79 : Nat := certificateQuadGeo3R01NegZMask80
private noncomputable def m80 : Nat := certificateQuadGeo3R01NegZMask81
private noncomputable def m81 : Nat := certificateQuadGeo3R01NegZMask82
private noncomputable def m82 : Nat := certificateQuadGeo3R01NegZMask83
private noncomputable def m83 : Nat := certificateQuadGeo3R01NegZMask84
private noncomputable def m84 : Nat := certificateQuadGeo3R01NegZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [36319, 14, 25252, 35164, 8174, 20177, 115852, 35173, 51557, 25322, 173477, 74571, 48297,
    154036, 168010, 198482, 185585, 115837, 118514, 184928, 59037, 321, 109792, 20237, 165417,
    240413, 51865, 79325, 36633, 95129, 70125, 8402, 36373, 141211, 450, 33551, 382, 32737, 8447,
    136651, 211138, 39247, 192694, 157532, 185648, 122026, 8907, 720, 116023, 20251, 59445,
    150873, 51622, 51805, 109856, 52120, 562, 253930, 25420, 60394, 217487, 276674, 9979, 20953,
    218530, 79279, 85434, 959, 9815, 276689, 219256, 28875, 192774, 168797, 71033, 100411, 39790,
    52664, 60023, 59610, 110305, 52650, 82243, 116841, 203544, 122311, 48760, 276713, 25947,
    151100, 206347, 116313, 145601, 70897, 94605, 70793, 25958, 39692, 52419, 70821, 85453,
    204990, 144638, 151966, 50055, 205027, 36780, 71835, 122089, 116911, 48774, 61446, 27402,
    47726, 163264, 116346, 1160, 82953, 141239, 1062, 1600, 120657, 92841, 25903, 75293, 156726,
    10367, 110601, 213481, 85657, 213110, 223912, 77095, 110681, 174871, 208078, 219365, 50855,
    166652, 217202, 145398, 48563, 1584, 110473, 151913, 158161, 144476, 248254, 175438, 53013,
    83061, 54490, 138245, 45929, 193686, 151498, 122546, 248800, 137942, 218112, 138600, 235051,
    13143, 276727, 96435, 72722, 54930, 107654, 96466, 22576, 276748, 53965, 147042, 183738,
    206154, 276756, 214487, 46340, 26842, 276776, 143632, 78183, 55439, 13409, 21997, 194347,
    234999, 117380, 4381, 77713, 144581, 83275, 40940, 175803, 80007, 211939, 26962, 130031,
    40359, 104907, 76350, 13569, 77741, 83312, 208231, 87127, 49131, 213378, 257190, 3033, 54225,
    218231, 172445, 86428, 212615, 158014, 184574, 265392, 86062, 2547, 48907, 48920, 208516,
    13853, 123197, 75531, 13883, 72102, 2670, 248725, 122467, 122628, 208553, 105204, 102433,
    12304, 175507, 4121, 63373, 121549, 122158, 77680, 4235, 211301, 208310, 155295, 138766,
    123256, 32982, 174938, 12562, 124803, 151705, 12609, 154424, 22048, 93790, 276787, 62922,
    55567, 51083, 101047, 63689, 11629, 54209, 124854, 218324, 31077, 170283, 253412, 135895,
    276807, 125679, 34646, 180698, 135551, 259771, 6072, 267151, 262132, 209441, 160419, 252173,
    276816, 267233, 128535, 15684, 276835, 276859, 24291, 50388, 27074, 212329, 137979, 176806,
    176837, 276865, 249354, 215178, 140178, 276890, 66718, 249023, 209556, 257493, 276903, 24382,
    117581, 218349, 148581, 217758, 120928, 177189, 212351, 206469, 256752, 218353, 187196,
    242941, 262219, 253307, 88709, 155703, 177284, 262257, 276913, 276934, 276949, 253324, 73676,
    88853, 130174, 126396, 174352, 276960, 170701, 265870, 209826, 238626, 67458, 67483, 250958,
    67490, 218414, 276990, 277001, 277009, 277024, 277042, 218066, 277066, 217637, 67781, 67798,
    118841, 277086, 277099, 277115, 117773, 277132, 89532, 277145, 218026, 277152, 201724, 213493,
    277180, 277198, 67991, 7654, 210116, 277212, 277216, 179816, 277239, 161645, 206915, 24723,
    221029, 195805, 251274, 154278, 277255, 277270, 277291, 187867, 130765, 218156, 36080, 57929,
    76572, 136723, 135756, 119572, 68504, 90281, 68574, 190299, 256825, 130311, 17930, 177988]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [47, 69886, 35106, 207111, 25433, 47092, 74608, 35147, 141191, 28428, 39217, 150798, 144396,
    153968, 45773, 214122, 399, 70331, 217468, 79302, 27360, 121991, 129123, 25545, 192651, 59253,
    82891, 168024, 82200, 305, 217093, 180602, 189012, 32766, 143743, 197456, 102336, 130493,
    32908, 930, 36729, 20428, 135779, 1388, 76952, 144418, 25452, 198695, 85380, 51815, 184094,
    109958, 93353, 26055, 48504, 49970, 165499, 52849, 76131, 204653, 130501, 213347, 198707,
    144451, 166497, 92815, 71085, 70948, 103078, 21295, 36488, 28885, 11700, 72570, 151981, 52970,
    206055, 218545, 26610, 277309, 184848, 182246, 214253, 33287, 60011, 108894, 47325, 1402,
    22151, 205874, 71101, 213636, 218202, 1343, 52727, 131120, 131115, 190993, 53190, 21862,
    218211, 146039, 53001, 131237, 138332, 206760, 145788, 213133, 53547, 47456, 63101, 96968,
    185846, 86007, 104748, 71151, 54919, 97211, 199610, 119069, 4881, 12115, 55028, 111088,
    103448, 4211, 206585, 32532, 22716, 4298, 142306, 218575, 4448, 252512, 55524, 13640, 63629,
    4566, 12920, 13704, 146641, 72377, 206241, 81463, 180656, 218522, 42723, 88492, 122729,
    209469, 277326, 144840, 130710, 215285, 218383, 277329, 187311, 252316, 7361, 215509, 252361,
    68413, 149881, 141090, 119610, 216765]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [20095, 58946, 91165, 671, 8808, 115820, 28587, 110158, 130398, 10347, 146696, 20223, 26032,
    21110, 59768, 49558, 27698, 45960, 168771, 50955, 61380, 218129, 50289, 4549, 146632, 208639,
    218598, 37907, 209663, 16491, 215368]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [8129, 58946, 58975, 115805, 20160, 20223, 115878, 91165, 48347, 28493, 31681, 8808, 130398,
    217683, 8837, 1427, 102352, 144189, 8962, 198060, 50955, 61380, 199193, 163848, 93141, 277349,
    54982, 97245, 218129, 4549, 146632, 37907]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [20095, 58975, 154533, 118958, 145137, 52111, 85538, 26312, 671, 27698, 45756, 26032, 157512,
    21110, 35619, 52521, 1568, 146009, 240213, 50955, 103160, 218129, 213729, 146632, 218598,
    277365, 226521, 16491, 164774]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [20095, 58946, 58975, 115805, 192627, 145137, 20223, 8808, 27698, 217683, 671, 102352, 59768,
    50955, 131707, 143648, 4549, 146632, 37907, 195038, 164774]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 38701, 35106, 207111, 20160, 115805, 20223, 58975, 31681, 79216, 8376, 33226, 28428, 74608,
    45773, 35147, 70089, 192651, 51912, 59253, 204293, 25545, 121991, 189197, 9616, 8808, 218107,
    142830, 32908, 82200, 305, 110175, 198765, 82891, 8837, 197456, 20293, 51898, 70279, 32766,
    31884, 25821, 27360, 135779, 116079, 231975, 36729, 75866, 74605, 25682, 85380, 95714, 190993,
    32441, 184094, 109958, 168283, 198776, 71085, 213642, 76131, 21448, 130501, 198695, 52368,
    157560, 22151, 144451, 47426, 52481, 103078, 123118, 21295, 36488, 206409, 53487, 173852,
    93141, 217683, 214253, 213347, 1402, 27666, 205874, 1427, 102352, 59768, 71101, 218202, 52727,
    11700, 151981, 52970, 214287, 71317, 206760, 11167, 213133, 199193, 29037, 61515, 29586,
    230736, 214307, 123175, 96968, 55891, 104748, 71151, 116580, 206097, 277349, 97211, 199610,
    119069, 204851, 54982, 55949, 12115, 37445, 97245, 188481, 12213, 101808, 40284, 41404, 80922,
    129795, 105228, 137268, 62480, 111088, 22716, 205920, 143648, 142306, 12805, 55524, 4549,
    232529, 4617, 22112, 12920, 13704, 93838, 146641, 4693, 30662, 211413, 200819, 37907, 31059,
    229131, 176658, 180656, 27044, 192995, 277387, 209461, 195038, 215285, 16073, 277397, 277329,
    88994, 187311, 252316, 277417, 7375, 219127, 238779, 44124, 180875, 188742, 142056, 218088,
    187941, 138119]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [8129, 58946, 91165, 142195, 51815, 70948, 33248, 28493, 217093, 180602, 184438, 214148, 119788,
    217673, 1388, 92815, 165499, 198060, 218545, 33287, 60011, 9124, 76952, 53001, 138332, 53547,
    29674, 163848, 22025, 146632, 81463, 187074, 38150, 170775, 126790, 126875, 68413]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [8129, 69886, 20105, 58946, 91165, 82736, 8350, 198535, 28493, 142195, 8354, 70158, 180602,
    33252, 119788, 204106, 217673, 165499, 70948, 33287, 60011, 21358, 116331, 9002, 21136, 59576,
    9124, 261570, 198060, 110654, 53547, 163848, 72917, 158847, 170775, 78727, 57260]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [20095, 69886, 58946, 144396, 168024, 142195, 180602, 1388, 51815, 70158, 217093, 76952, 49970,
    70948, 277436, 131237, 60011, 92815, 52870, 53001, 218545, 63101, 72917, 130524, 81463,
    277441, 170775, 68413, 277457]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [20095, 69886, 48, 8354, 8350, 20532, 241235, 154634, 142195, 33252, 70158, 13733, 204106,
    217673, 45812, 21136, 52870, 254036, 261570, 110654, 218545, 137097, 229578, 208495, 72917,
    130524, 158847, 174247, 81463, 267085]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [69886, 20095, 207111, 25433, 58975, 165451, 47092, 118958, 8252, 25545, 69980, 108563, 144396,
    224035, 95178, 35147, 150798, 153968, 184429, 168024, 32766, 215, 348, 245798, 118929, 190753,
    157512, 82891, 253259, 241849, 145137, 190985, 52097, 75122, 120346, 76952, 277485, 110267,
    197456, 102336, 1388, 52521, 32908, 85405, 129102, 20428, 1343, 27698, 277500, 74605, 198695,
    8939, 76131, 218187, 28885, 39628, 165477, 145784, 35206, 45812, 213347, 27666, 151136,
    218202, 190993, 50176, 11042, 151981, 79877, 146795, 53001, 152023, 131237, 122496, 212119,
    116429, 32836, 229538, 46386, 236610, 107719, 249438, 120580, 86086, 183767, 156549, 103038,
    103046, 208411, 252535, 48725, 35619, 92815, 131120, 103078, 11031, 146009, 199465, 95222,
    130501, 94625, 246085, 74782, 213133, 151514, 229266, 63101, 199480, 169557, 102918, 206175,
    249809, 50103, 22716, 197114, 50294, 142306, 213729, 253385, 246136, 26958, 120621, 151750,
    112638, 46475, 147303, 96759, 13644, 12859, 63629, 4566, 146616, 130895, 22921, 95396, 163782,
    12920, 13704, 206241, 229130, 170292, 180656, 218522, 195038, 148550, 277511, 215285, 51505,
    193783, 277535, 277365, 277536, 277397, 218383, 170512, 250661, 277565, 250742, 277576, 43697,
    250815, 258228, 73693, 201439, 113493, 277594, 140521, 149072, 256786, 43960, 252931, 213210,
    226521, 67357, 187311, 16491, 170775, 170791, 277604, 252961, 241141, 135721, 253429, 17431,
    44532, 68413, 251346, 50642, 216765]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35106, 25336, 115878, 141191, 305, 75033, 214114, 68, 8476, 27360, 45773, 59678, 223815, 92695,
    26312, 28428, 399, 129123, 180612, 930, 59253, 25452, 154669, 244416, 217093, 9080, 217666,
    21110, 85538, 207997, 50955, 248335, 214253, 74608, 45756, 39405, 33287, 60011, 47325, 1402,
    123882, 52727, 36488, 222177, 53190, 54283, 224538, 3434, 145807, 23090, 40160, 32532, 199673,
    219702, 199369, 96783, 252512, 146641, 72377, 176668, 182751, 164774, 46692, 17477, 277627,
    141100]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47, 20223, 74608, 192627, 399, 305, 28428, 27360, 45773, 214114, 930, 115805, 192651, 59253,
    217093, 33226, 70158, 52727, 241235, 111088, 81114, 116331, 168283, 36488, 204577, 228370,
    11700, 53190, 40160, 29037, 32532, 143648, 146641, 200819, 37907, 277329, 277643, 198320,
    130233, 141090]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25336, 115907, 141191, 277652, 75033, 82772, 214114, 68, 26312, 8476, 399, 26403, 49466, 27362,
    48, 32733, 180612, 244416, 204606, 25452, 51854, 223815, 116468, 81943, 217093, 9050, 217666,
    116331, 1307, 82431, 241235, 50955, 248335, 199673, 219702, 199367, 92695, 9995, 222177,
    228370, 95306, 54283, 224538, 236572, 3434, 75361, 189313, 188312, 32532, 193750, 37729,
    96783, 231066, 176668, 133701, 252680, 206891, 256858, 46692, 127124, 141100]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [25336, 115907, 115805, 277652, 75033, 183658, 82772, 28428, 68, 399, 26403, 277664, 192651, 48,
    32696, 92695, 69994, 59253, 180612, 45773, 217666, 116331, 241235, 277687, 74608, 223815,
    91304, 123882, 52481, 123118, 204577, 222177, 206029, 53190, 224538, 204659, 230460, 61054,
    145807, 29037, 29760, 158794, 248335, 96730, 219702, 193750, 242231, 158480, 146641, 72377,
    176668, 277706, 277712, 252680, 277643, 238660, 46692, 277627, 247413, 277737, 141090]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [69886, 20095, 25437, 48, 115805, 20223, 58975, 192627, 47092, 69980, 25545, 192651, 25796,
    35147, 45773, 59253, 277758, 245798, 212078, 190753, 184429, 348, 8924, 215, 8860, 76952,
    241235, 277687, 157512, 135779, 154634, 70158, 52727, 85405, 36729, 74605, 70536, 1343,
    204577, 190985, 142842, 198695, 92458, 76131, 198776, 92815, 107567, 156889, 146076, 232015,
    146795, 61054, 116429, 45812, 116331, 9241, 59768, 47426, 52849, 52481, 131120, 123118, 52870,
    206029, 240212, 211342, 218545, 47470, 122352, 29037, 29586, 36791, 103160, 29760, 96562,
    62480, 111088, 72917, 253385, 107719, 169116, 86086, 54136, 175601, 135380, 48725, 9534,
    145383, 157560, 31803, 102750, 53190, 95222, 155182, 53396, 152023, 180413, 206760, 74782,
    261517, 199484, 55891, 71151, 184966, 63395, 143648, 235578, 111840, 213609, 46435, 246144,
    249943, 91706, 112638, 83862, 121834, 12805, 136280, 12859, 4566, 4617, 13704, 146641, 46522,
    13733, 158847, 56103, 83376, 37907, 180656, 15580, 140248, 195038, 120923, 277766, 235631,
    277576, 43697, 277782, 277801, 277820, 277594, 140521, 277832, 277441, 277329, 277844, 226521,
    117709, 201492, 187311, 182715, 277861, 187333, 164793, 67674, 253429, 273113, 68205, 149569,
    277881, 277627, 277901, 277737, 36070, 252361, 277912, 255743]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47, 207111, 8252, 305, 28428, 153968, 197456, 165451, 168024, 32908, 231975, 31681, 214114,
    145137, 74608, 150798, 20428, 32766, 144396, 168283, 85380, 190993, 80291, 165477, 197562,
    131237, 81114, 130524, 27360, 213347, 109958, 1394, 218202, 27698, 103078, 21295, 151981,
    261570, 130501, 53001, 212119, 53487, 71372, 151514, 63101, 104748, 197114, 277924, 63629,
    12920, 217683, 200819, 229130, 176658, 215285, 193783, 16073, 277397, 170775, 68413]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 35106, 69966, 207111, 20160, 8354, 165451, 305, 121991, 51898, 231975, 31681, 74608,
    204293, 110175, 33252, 25821, 82891, 218202, 1184, 85380, 103078, 213347, 144451, 21136,
    21295, 151981, 261570, 130501, 61515, 230736, 104748, 277940, 205920, 193271, 130524, 93838,
    4693, 200819, 229131, 267085, 215285, 16073, 140540, 126510, 126551, 143411, 28211, 117880]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [69966, 183658, 68, 115907, 8252, 165451, 144396, 277652, 26403, 241849, 197456, 118929, 145137,
    75122, 129102, 25336, 153968, 52097, 32908, 39628, 168024, 224035, 20428, 32766, 204606,
    32696, 213347, 151136, 230682, 218202, 27698, 1184, 218187, 1369, 190993, 165477, 122496,
    193271, 158794, 96759, 82891, 223815, 91304, 103078, 116824, 197562, 199465, 204659, 130501,
    11773, 94625, 184502, 151514, 229266, 146873, 229538, 63101, 13062, 277942, 246136, 26958,
    96730, 46475, 103046, 63629, 194764, 215285, 277535, 277365, 277712, 67095, 113493, 160714,
    133898, 277643, 252961, 44532, 129252, 177835, 8076]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [94128, 35106, 69966, 183658, 20160, 68, 165451, 8252, 277652, 118929, 219214, 51898, 69994,
    31681, 52097, 32696, 168024, 224035, 25821, 82891, 151136, 27698, 1184, 1394, 91304, 230682,
    21136, 1369, 116824, 261570, 123441, 11773, 94625, 122496, 172271, 151514, 146873, 21917,
    155217, 48812, 277940, 193271, 130524, 158794, 37671, 26980, 22112, 71633, 217683, 194764,
    143411, 170775, 44532, 277954]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69886, 47, 217017, 35106, 20160, 58975, 32667, 59037, 35147, 25796, 82200, 338, 204106, 20249,
    408, 31681, 118958, 185585, 28835, 32879, 206333, 70154, 51898, 277973, 50744, 25821, 20636,
    217036, 115837, 36373, 51839, 31753, 217044, 198593, 49505, 33481, 217057, 173655, 224102,
    163182, 192694, 59445, 135779, 142810, 52079, 121991, 8924, 135301, 102322, 59521, 49802,
    277989, 94455, 20617, 229242, 241235, 116118, 85553, 150976, 9287, 189012, 52324, 168442,
    28815, 36539, 33622, 1402, 116331, 85520, 33200, 240127, 235876, 39724, 59976, 21136, 145408,
    1480, 175195, 26082, 156833, 33252, 92436, 60031, 21112, 217202, 70793, 123118, 142842,
    145533, 145538, 21252, 70719, 240814, 123147, 151786, 107567, 59829, 102593, 50140, 47726,
    211210, 25682, 60125, 75071, 236115, 260765, 21889, 110654, 136620, 261058, 116257, 46072,
    46305, 189329, 61577, 208162, 278000, 185730, 217163, 278016, 63118, 214418, 111408, 100844,
    232209, 276727, 277940, 240158, 117097, 30354, 55949, 13863, 278042, 211385, 236601, 101792,
    30374, 119903, 248709, 151131, 1700, 218665, 1723, 131265, 216277, 72524, 39968, 155125,
    137189, 171952, 257669, 278048, 53180, 2047, 94485, 265546, 155182, 53396, 3388, 53461,
    212118, 120054, 77238, 188312, 123923, 29014, 261517, 129357, 29037, 265376, 249630, 212578,
    278069, 171917, 30226, 212136, 166568, 123998, 38842, 118730, 208438, 122561, 13074, 212593,
    278083, 138600, 91596, 37360, 62112, 251912, 229578, 212150, 169576, 214329, 32033, 167223,
    116580, 111498, 83180, 97245, 3861, 2666, 62295, 62480, 204897, 108976, 194351, 72917, 236985,
    4469, 12805, 49107, 34390, 2976, 22936, 4617, 49135, 54136, 22112, 103064, 93838, 4693, 30662,
    188420, 135380, 173789, 124136, 61172, 265271, 51333, 93034, 189879, 61237, 85706, 4804,
    217223, 29473, 171885, 77916, 277436, 261570, 245112, 95732, 83044, 11773, 2229, 53487, 61054,
    156736, 136241, 260658, 219367, 122421, 122352, 198101, 212562, 61515, 155217, 22457, 40569,
    40219, 47384, 116505, 82013, 199013, 11870, 122546, 136327, 61608, 169588, 214337, 169611,
    217323, 163620, 35712, 277349, 13311, 207341, 48174, 206175, 47795, 147144, 143648, 105289,
    278102, 136833, 214526, 96653, 208320, 141637, 237686, 111753, 4415, 186122, 130524, 12525,
    78251, 62922, 22879, 29396, 190775, 163782, 208248, 217683, 208657, 60494, 138484, 151415,
    86179, 29504, 61297, 129826, 50964, 116911, 235021, 26604, 35926, 278124, 172329, 45915,
    188448, 278129, 278145, 63373, 40817, 249797, 185958, 40932, 22921, 101047, 97701, 152704,
    252535, 218265, 54209, 146678, 72377, 278165, 252553, 278181, 278202, 97784, 14105, 87416,
    208700, 158897, 139180, 87471, 205160, 208755, 139239, 278220, 14192, 278228, 191556, 87654,
    278255, 184218, 142928, 223920, 30847, 208805, 105802, 5228, 159162, 214757, 278268, 14361,
    81282, 263877, 216544, 278279, 266828, 278295, 209016, 147967, 198126, 14763, 220063, 108196,
    106089, 238138, 23833, 179512, 256099, 209062, 106188, 236690, 109506, 264158, 197717, 56122,
    233281, 278315, 190789, 31059, 205363, 229131, 253412, 125659, 180656, 198221, 278330, 246691,
    278350, 222498, 120878, 278365, 262132, 85067, 209441, 122727, 160441, 278371, 242843, 278399,
    133368, 278410, 240329, 278423, 186848, 278443, 278455, 6296, 120923, 274895, 195086, 195110,
    120930, 167582, 274961, 193732, 241103, 278464, 278485, 277393, 43839, 6953, 6969, 278506,
    92135, 278519, 277832, 24534, 278543, 67326, 143385, 217356, 160958, 56902]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [129655, 278548, 278565, 267399, 67525, 278585, 113823, 143411, 252014, 16550, 123313, 73846,
    238697, 277009, 277024, 67721, 263418, 278600, 212221, 212725, 195485, 67781, 278616, 220728,
    278630, 220746, 260605, 73890, 78727, 82715, 189527, 278642, 278657, 213224, 278672, 44008,
    161485, 277099, 263148, 238779, 212755, 89448, 278696, 184989, 278713, 16948, 238853, 278731,
    263321, 278744, 217432, 260327, 278759, 278779, 44724, 278786, 44781, 90233, 177940, 134770,
    236779, 277912, 278802, 253083, 138117, 278818, 253336, 278837, 171237, 165079, 253344,
    171342, 78853, 278858, 278872, 18092, 278893, 74153, 115164, 278896, 18246, 278921, 58349,
    171409, 171434, 278935, 278956, 241534, 262844, 278971, 278984, 127458, 222878, 68898, 252609,
    215922, 106820, 243611, 212873, 101955, 175123, 213287, 183248, 264933, 212901, 162432, 38542,
    279001, 127611, 279023, 38554, 202790, 162656, 107013, 213467, 115431, 279030, 115478, 279046,
    279069, 107158, 265134, 279076, 123094, 99994, 185505, 58698, 69646, 69669, 271703, 211031,
    58789, 100089, 45574, 100137, 279093, 183589, 178880, 279105, 216229, 249161, 19997, 20031,
    211127, 100156, 206974]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [14, 36319, 8129, 20147, 35173, 51557, 35164, 207111, 20223, 75866, 49931, 192651, 154036,
    198482, 115852, 82736, 8350, 305, 118514, 8447, 115805, 79216, 183649, 25252, 25322, 70195,
    8376, 8354, 48297, 74605, 52044, 168010, 28493, 321, 70536, 109856, 190993, 25420, 141211,
    51622, 70279, 20315, 109806, 25545, 20532, 198535, 79840, 32737, 720, 121637, 142854, 45773,
    20742, 9616, 119788, 20236, 8808, 28875, 145381, 71075, 85380, 21295, 102352, 47426, 52727,
    1600, 52872, 25903, 52970, 208034, 130501, 146793, 36780, 206409, 29002, 213378, 214253,
    157560, 198634, 145601, 27666, 205874, 1427, 168283, 59768, 198776, 166080, 52707, 48477,
    52481, 82243, 213481, 254036, 77095, 36847, 122311, 71317, 10120, 83061, 61446, 157794,
    208078, 199484, 137942, 55891, 208471, 112172, 72030, 71151, 12032, 72713, 184966, 93649,
    93141, 213006, 208516, 204851, 54982, 3830, 212629, 12213, 205920, 111122, 55567, 139069,
    175838, 12920, 169198, 146641, 63696, 124854, 46522, 138870, 174247, 200819, 37907, 88309,
    209402, 34646, 250368, 195038, 279132, 277329, 212360, 128610, 238626, 279149, 126488, 279161,
    218066, 212743, 279179, 28211, 68504, 68574, 190299]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20105, 33226, 27360, 121679, 198765, 204293, 165417, 59098, 59219, 8907, 173477, 74608, 69966,
    33551, 213347, 214287, 13704, 54225, 20177, 28428, 180602, 168662, 60011, 217673, 39665,
    52368, 25947, 27402, 116313, 39692, 116799, 70436, 151981, 199047, 173852, 213133, 276713,
    50855, 218112, 72722, 234999, 138766, 83348, 54175, 63689, 14048, 212205, 256752, 265870,
    118841, 135756]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [204273, 84748, 20105, 9765, 59098, 25451, 85256, 74608, 204293, 157512, 74716, 168662, 52368,
    82953, 92718, 9112, 135358, 123441, 11951, 212205, 37922, 212675]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [204273, 84748, 204293, 74716, 8907, 25451, 82891, 173477, 74608, 33551, 157512, 49466, 217673,
    213347, 25947, 39692, 151981, 214287, 218112, 208495, 138766, 212205, 256752]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [204273, 20105, 84748, 74716, 25451, 85256, 157512, 168662, 92718, 933, 9765, 123441, 37400,
    212205, 37922]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [14, 36317, 204273, 8129, 20147, 20105, 51557, 35173, 69943, 69966, 49931, 192651, 75866, 59098,
    25357, 70143, 28493, 8306, 36505, 82736, 58946, 48297, 207111, 70536, 9765, 25420, 25451,
    28454, 70118, 70195, 141211, 79216, 91176, 213076, 305, 118514, 28428, 115805, 51622, 20315,
    8354, 8376, 85256, 157512, 168662, 204546, 212483, 198535, 206554, 38782, 27666, 102352,
    198776, 35250, 166080, 110049, 212084, 47426, 1062, 85380, 85345, 32791, 9112, 204998, 77446,
    60997, 123441, 168956, 232022, 61333, 11167, 213667, 40135, 61500, 172348, 137942, 55891,
    208471, 37400, 212615, 116604, 91470, 93141, 208516, 29375, 86516, 208644, 103253, 212629,
    212646, 211396, 205115, 212205, 37907, 170281, 37922, 88309, 24262, 34646, 260644, 148533,
    213019, 133576, 212696, 279196, 279209, 279223, 212743, 279179, 209988]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [25252, 84748, 35164, 20223, 25322, 75803, 109806, 207895, 120364, 145381, 21295, 213481, 52968,
    208042, 77095, 11951, 12032, 211255, 212675]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [51548, 25252, 74550, 29076, 39665, 207308, 70436, 82243, 21295, 32908, 9616, 207970, 26475,
    86210, 136102, 152080, 76260, 211255, 34259]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [25252, 84748, 35164, 20223, 32696, 109806, 720, 120364, 21295, 933, 52968, 77095, 86210, 61695,
    122160, 111122]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [51548,84748,32252,32696,86210]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [20095, 14, 36319, 20177, 35173, 51557, 35164, 69966, 48, 192651, 198482, 115852, 20223, 74605,
    154036, 115805, 8402, 70089, 25322, 8354, 32696, 20532, 8376, 450, 70536, 8850, 933, 31838,
    218530, 109856, 51622, 20953, 36729, 8808, 121637, 142854, 25545, 74716, 720, 110082, 49466,
    157512, 154634, 20658, 212078, 1600, 1184, 197077, 77095, 36780, 172338, 116564, 56103,
    100411, 9534, 45929, 116313, 1257, 92458, 52715, 31803, 142680, 52481, 52650, 92841, 10367,
    144476, 172209, 122311, 246084, 116876, 83061, 116429, 79899, 218545, 231276, 146873, 48812,
    95235, 191339, 71151, 234964, 184966, 180951, 61637, 13487, 205920, 122160, 111122, 175838,
    5078, 91755, 132039, 213378, 71647, 146641, 124854, 46522, 13733, 212205, 37907, 209402,
    15591, 195038, 279132, 238503, 277329, 279241, 155833, 67452, 126488, 215351, 76486, 95002,
    277954, 114909, 44811, 68504, 117880, 234270, 256825, 134793, 137110]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [81891, 20147, 207111, 8447, 190993, 305, 109806, 25437, 168010, 33551, 8174, 118514, 25451,
    25252, 74571, 45773, 8907, 20742, 33524, 71075, 85380, 28875, 184094, 25947, 145383, 47426,
    39692, 52870, 120657, 208034, 130501, 152023, 173852, 208078, 276713, 137097, 152686, 63689,
    54225, 212360, 238626, 126510, 28211, 135756]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [204273, 20147, 25252, 109806, 85258, 168662, 9765, 25451, 20315, 28875, 70195, 198695, 31911,
    71075, 47426, 85380, 212517, 123441, 146793, 86210, 137942, 208471, 185886, 129997, 88309]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [81891, 165451, 277652, 168010, 25252, 475, 8174, 109806, 69992, 52097, 74571, 183658, 33551,
    47237, 25437, 85380, 28875, 145383, 102750, 208078, 184928, 198695, 39692, 116799, 1343,
    116134, 76952, 52870, 120657, 241894, 146795, 173904, 94625, 122496, 21917, 100769, 112172,
    129997, 13704, 63689, 279254, 238626, 250958, 57864, 177988, 255743]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [81891, 25357, 212483, 277652, 8174, 475, 9765, 69921, 59107, 110164, 25437, 25451, 80245,
    69992, 47237, 70343, 102750, 197621, 20742, 48477, 110397, 46220, 241894, 137097, 26737,
    100769, 13175, 228303, 160498, 279254, 279267, 212360, 136016, 164826, 90206, 57864]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [20095, 69893, 240040, 20147, 20116, 20177, 48, 25357, 69966, 150911, 59107, 277652, 69992,
    51622, 32696, 20315, 20223, 475, 25451, 70118, 79216, 20532, 70343, 8751, 20760, 168662,
    70361, 51805, 206554, 85258, 25545, 8752, 48008, 118514, 157512, 20742, 933, 9765, 142854,
    70269, 163299, 121637, 80245, 25598, 28428, 110164, 60452, 8354, 212483, 20894, 157610,
    178962, 70511, 92321, 154634, 9534, 212084, 1184, 9323, 157560, 116776, 1257, 46185, 48477,
    52481, 212517, 168771, 145691, 222727, 135947, 11130, 185886, 184966, 122160, 111190, 97669,
    197621, 87393, 77822, 208111, 1264, 85515, 110049, 52600, 110397, 85345, 46220, 120648,
    258735, 279286, 76180, 4784, 11662, 189734, 194227, 211324, 79886, 173753, 168956, 168973,
    116880, 231276, 151543, 137097, 166657, 48812, 118994, 53082, 10612, 91281, 166717, 23295,
    36937, 219590, 172348, 163833, 111454, 72713, 234964, 37400, 129997, 50992, 131711, 156984,
    168184, 72887, 23576, 279301, 79456, 180982, 237696, 26942, 12770, 116732, 86756, 62851,
    141693, 51060, 199760, 55572, 30618, 81175, 175838, 2972, 232549, 147415, 91753, 3019, 3033,
    56073, 102202, 83954, 37859, 228303, 279316, 139314, 212667, 84285, 229744, 24262, 170368,
    229770, 15591, 160498, 222526, 212696, 24430, 279328, 212712, 279358, 238503, 279361, 43896,
    279267, 136016, 57864, 277954, 202146, 137110, 279380, 212912, 79032, 279394, 49374, 241317,
    279409]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [204273, 14, 36317, 192651, 35173, 35164, 115852, 450, 70536, 69943, 31830, 165803, 32252,
    70195, 109940, 47426, 85380, 9112, 77095, 212615, 261956, 37907]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [36317, 51548, 204273, 69943, 32252, 59098, 70195, 8306, 52838, 47426, 48563, 9112, 207005,
    207382, 138571, 182123, 212615, 244936, 37907]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [81891, 14, 35164, 115852, 32252, 115805, 70536, 31830, 8174, 51557, 32236, 35918, 8376, 109940,
    69921, 51725, 76930, 109858, 48563, 8808, 39552, 207005, 49466, 27402, 102750, 77171, 61215,
    151894, 77095, 137943, 123651, 147123, 72328, 197238, 55567, 96884, 132039, 146641, 54202,
    203326, 218628, 216489, 97975, 16249, 279241, 279429, 90206, 68392, 234270, 279444]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [204273, 81891, 49810, 8147, 268, 58946, 51453, 33455, 94355, 32252, 69921, 35918, 109940,
    25776, 230859, 25377, 59757, 52745, 76965, 28884, 20735, 9180, 45824, 61215, 151569, 137943,
    204789, 279457, 123651, 152349, 50866, 111765, 222952, 209647, 216180]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [36319, 14, 74517, 58975, 25437, 47092, 115805, 48, 68, 25322, 165451, 173477, 25336, 74571,
    154036, 224035, 184928, 144396, 115907, 185585, 118929, 51776, 8252, 69980, 168024, 217468,
    31884, 408, 28504, 32707, 80414, 115930, 20428, 50744, 59123, 82772, 79840, 51839, 32766,
    122026, 234883, 190753, 136651, 85150, 184439, 175165, 144406, 59546, 52097, 69994, 157512,
    8836, 215, 348, 135777, 51971, 713, 249771, 74605, 60410, 279475, 9995, 204606, 70536, 60214,
    52318, 241235, 31838, 39643, 241849, 277664, 76954, 184487, 145596, 21448, 96186, 1343, 1369,
    9526, 8939, 131120, 1307, 35634, 141270, 11673, 279496, 110760, 207401, 74810, 21360, 151136,
    145533, 142680, 230682, 1058, 21252, 39692, 85453, 21288, 32791, 50140, 116824, 22295, 11031,
    144638, 229503, 172271, 116911, 94550, 229538, 29037, 22394, 155073, 116331, 92815, 31803,
    52849, 116134, 52423, 52521, 36648, 138280, 156726, 95222, 232015, 241892, 180413, 47752,
    122496, 120056, 216392, 61054, 74782, 174871, 26604, 236583, 223385, 29014, 39944, 93394,
    52833, 151079, 240179, 158159, 1780, 36756, 3323, 110420, 172248, 120408, 156736, 116429,
    259151, 91304, 171979, 185351, 71516, 143621, 54764, 185882, 211254, 29760, 116564, 36970,
    86461, 169347, 2476, 230491, 192843, 72049, 277309, 277349, 75531, 237798, 91669, 279513,
    30438, 119889, 12224, 3886, 23475, 102999, 103395, 4083, 141603, 249809, 50294, 278102,
    211402, 111753, 240945, 111191, 104850, 30563, 158794, 32982, 235570, 27935, 63520, 29916,
    86086, 96730, 112638, 37089, 232182, 41542, 2944, 54136, 93834, 217683, 252535, 119151,
    141516, 13052, 22538, 29729, 173998, 111471, 234964, 232231, 119881, 117074, 141557, 97173,
    232392, 54968, 158306, 101792, 62241, 40255, 167343, 192895, 263457, 93705, 93722, 232421,
    54018, 22615, 63866, 111644, 63884, 26842, 54079, 249508, 152380, 208214, 236182, 40909,
    157003, 62659, 112434, 80007, 62752, 145864, 49087, 71569, 156521, 279522, 95386, 108070,
    12859, 4574, 2972, 2976, 132039, 13704, 24151, 233285, 279549, 15366, 279565, 279583, 279590,
    164521, 279601, 73538, 176668, 231090, 242756, 279624, 240859, 42733, 236884, 226221, 279633,
    240883, 279659, 15671, 15684, 240516, 276835, 145064, 279674, 279695, 142764, 279706, 279725,
    279736, 277535, 241103, 277536, 277393, 254939, 187196, 155703, 279750, 279767, 126316,
    195258, 277594, 82593, 240973, 28157, 7048, 196746, 16383, 43960, 113557, 16441, 128610,
    117709, 252680, 130182, 67483, 160981, 73743, 170756, 240783, 143409, 241116, 144940, 241120,
    252961, 161252, 235918, 230804, 277042, 137702, 67781, 235928, 75715, 73890, 279786, 95045,
    249076, 279798, 233925, 114131, 279819, 258974, 16879, 259179, 238779, 161511, 161524, 279824,
    114170, 57497, 272974, 279841, 149314, 257164, 264581, 234000, 273040, 241141, 78740, 81623,
    165675, 134510, 253429, 130854, 279862, 149498, 130750, 266010, 221084, 264778, 195805,
    264784, 154278, 44532, 256858, 161749, 44580, 253021, 24781, 279876, 279888, 279911, 134685,
    136575, 279921, 156001, 215763, 260367, 234243, 149948, 17907, 17930, 17939, 255743]
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [20095, 69886, 207110, 35160, 8174, 168010, 35173, 143023, 59037, 32696, 20237, 104130, 115837,
    198482, 50811, 49466, 150911, 145137, 192668, 165417, 8447, 51622, 51805, 223815, 109792,
    185648, 150873, 36522, 256874, 219256, 153968, 720, 197448, 26403, 110267, 28873, 190993,
    277500, 120346, 104145, 52685, 1160, 39628, 137935, 79949, 70125, 39790, 76131, 277485, 25420,
    224150, 218202, 27698, 59610, 76964, 180612, 85405, 146009, 81943, 48725, 217666, 145601,
    76099, 218187, 197456, 235718, 120657, 144476, 79877, 205027, 94625, 172284, 61427, 145846,
    1848, 151514, 32836, 116468, 91603, 213139, 102918, 112405, 248335, 147268, 193750, 40359,
    96759, 96783, 257190, 232362, 45812, 47726, 35250, 96039, 110305, 257668, 50176, 25903,
    204659, 236572, 146795, 206760, 145784, 61446, 110772, 50855, 219614, 72013, 13062, 248800,
    251912, 118755, 237088, 13143, 189243, 224841, 147588, 13452, 107719, 75567, 143100, 252745,
    151750, 91706, 130031, 147303, 103046, 147705, 111998, 51061, 72328, 179207, 13644, 62922,
    55559, 63629, 62969, 63689, 218324, 130328, 253412, 195038, 66826, 148550, 148566, 256752,
    277365, 66998, 88709, 16236, 94947, 239676, 252931, 187311, 95760, 170791, 279942, 238660,
    276990, 277604, 185366, 277009, 215454, 277028, 230592, 241227, 165633, 149509, 204523,
    247284, 279964, 149569, 89968, 279977, 255447, 227102, 24764, 253038, 247413, 129252, 114872,
    277291, 171089, 202216, 17820, 251346, 236779, 253059, 90281]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [48297, 118514, 115878, 277973, 26312, 36373, 237443, 51557, 75033, 59181, 51854, 75122, 35147,
    75843, 20177, 25452, 217487, 165477, 222177, 32733, 399, 245798, 131237, 35206, 240100, 59659,
    213347, 116346, 35902, 52650, 218530, 95306, 224920, 249438, 203654, 242231, 47606, 60394,
    244416, 54283, 197001, 26528, 197056, 50955, 203555, 3434, 213133, 199195, 11349, 83840,
    183767, 103038, 231066, 92053, 253307, 133701, 113597, 206891, 161645, 127124, 256825]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [48297, 118514, 115852, 277973, 192651, 26312, 36373, 76717, 51557, 51854, 75122, 276689,
    183658, 20177, 25545, 47606, 20251, 8548, 165477, 48044, 213347, 116346, 218530, 279990,
    25521, 245798, 45929, 116799, 1184, 131115, 229200, 244416, 206029, 154894, 10367, 36780,
    2167, 230460, 199195, 229266, 77713, 249438, 175803, 183767, 219702, 104907, 242231, 22936,
    152704, 175601, 215285, 277706, 92053, 280008, 258228, 280026, 113587, 277643, 280033, 161645,
    256825]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [81891, 48297, 141191, 51728, 115878, 26312, 237443, 51557, 59181, 75841, 48044, 9087, 245798,
    47606, 76717, 75033, 51854, 129810, 52323, 165477, 32733, 8548, 163292, 222177, 59673, 240100,
    213347, 70679, 231980, 39827, 95306, 249438, 214252, 25521, 91165, 25708, 45804, 9514, 80262,
    52715, 1462, 131115, 82857, 244416, 154894, 54283, 72579, 85713, 2167, 3434, 199195, 11349,
    224920, 203656, 242231, 103038, 257281, 22936, 152704, 179671, 192286, 92053, 67076, 280026,
    113597, 161645]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [46, 69966, 25521, 184386, 51854, 51728, 76717, 75841, 48044, 237443, 52323, 115852, 183658,
    8548, 240100, 49931, 20495, 1462, 218530, 124865, 34155, 166506, 116346, 82857, 229200, 85713,
    36780, 2167, 61941, 203555, 11349, 119169, 152704, 189361, 136376, 277706, 113587, 84562,
    226946, 280048]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [20095, 69886, 35164, 20177, 115852, 69966, 8174, 184386, 35173, 20237, 32696, 183658, 28437,
    49466, 48044, 8548, 280079, 223815, 235695, 185648, 192668, 51805, 59565, 51622, 59469, 28873,
    218530, 279990, 150873, 109858, 173707, 20495, 1462, 39628, 28792, 20953, 25420, 39790,
    229200, 197448, 224150, 123147, 47291, 27698, 205881, 47726, 102750, 10367, 144476, 151514,
    208078, 146877, 146152, 48725, 9241, 59768, 116346, 116799, 1184, 110305, 25747, 1600, 1623,
    92575, 123441, 241248, 77475, 36780, 83046, 230460, 235039, 217253, 11889, 124865, 104707,
    251912, 23444, 102918, 107993, 77713, 146445, 40359, 158480, 3033, 129189, 151046, 60031,
    45812, 27402, 151177, 107567, 25903, 199465, 261580, 2167, 2325, 145846, 173951, 50855,
    166652, 119169, 13074, 224845, 21614, 5042, 193271, 128449, 211947, 49042, 237000, 37719,
    130031, 46475, 249601, 254102, 22852, 111979, 62922, 55559, 129465, 175838, 5078, 63652,
    91755, 152704, 63689, 55656, 37169, 267048, 253412, 15580, 189418, 280084, 195038, 195092,
    179688, 16059, 280104, 170512, 82583, 280008, 280124, 280026, 257128, 279241, 250958, 187311,
    133898, 113801, 84562, 165633, 68205, 280135, 89968, 279977, 212030, 280157, 280168, 280183,
    114872, 277291, 280201, 280048, 280208, 227237, 280229, 202216, 135756]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [20223, 192651, 51557, 118514, 59037, 168010, 115837, 277973, 190993, 75122, 219256, 109792,
    153968, 26403, 137935, 48297, 145137, 720, 79949, 85405, 165417, 198482, 70125, 8447, 217487,
    25545, 217666, 206347, 145601, 218202, 76131, 52481, 218187, 52664, 180612, 197456, 120657,
    184966, 175803, 103046, 36522, 245798, 45929, 96039, 192791, 50176, 146072, 204659, 146795,
    205027, 191067, 122089, 206760, 110772, 229266, 48812, 13452, 50103, 279303, 75567, 252745,
    91706, 104907, 96759, 13644, 120923, 277706, 256752, 88709, 113493, 160714, 56941, 238660,
    280033, 276990, 277604, 187629, 17510, 129252, 177835]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [49425, 81891, 20223, 192651, 69921, 51557, 168010, 59037, 277973, 109792, 219215, 475, 20251,
    79184, 720, 25545, 165417, 198482, 74716, 36522, 145601, 76131, 52481, 45929, 206347, 52707,
    70705, 52664, 50176, 120657, 151966, 146072, 146795, 173904, 71276, 11773, 122089, 122352,
    261507, 48812, 184966, 129997, 279301, 175803, 83814, 37701, 213378, 22112, 71633, 148566,
    120930, 88709, 280243, 187629]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [46, 207110, 59037, 51728, 76717, 145137, 190993, 168010, 165417, 207990, 79949, 79184, 237443,
    153968, 25521, 150911, 70125, 8447, 115837, 166506, 39605, 180612, 197456, 33330, 191067,
    116468, 34155, 129997, 75841, 110359, 217666, 52707, 70798, 96039, 76131, 218187, 235718,
    21837, 2094, 146795, 172284, 1848, 110772, 261507, 189243, 13452, 96669, 280261, 13644,
    213378, 62969, 148566, 16236, 238660, 185366, 67688, 277028, 226946, 161635, 204523]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46, 81891, 20223, 207110, 69921, 59107, 168010, 51728, 143462, 475, 207990, 79184, 213924,
    25521, 121646, 80245, 74716, 36522, 96039, 52481, 39605, 218187, 217666, 116226, 70798, 70705,
    11130, 172284, 110772, 261507, 211345, 184966, 129997, 206433, 279301, 96669, 55588, 49135,
    130086, 120930, 76402, 144889, 238660, 67688, 226946, 273148, 204522, 114909, 127263]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 20095, 81891, 207110, 35160, 35173, 25521, 49466, 76717, 115878, 85120, 150911, 115837,
    145137, 48044, 237451, 51854, 20714, 31895, 240413, 75841, 143462, 129810, 32696, 183658,
    8548, 36522, 165417, 35545, 51728, 165435, 240100, 196325, 8447, 190993, 118974, 104145,
    28792, 52323, 110044, 79949, 70125, 109858, 52685, 28873, 116099, 32733, 224150, 39605, 358,
    192735, 110359, 93353, 49558, 48504, 27698, 168346, 94467, 1600, 229260, 110772, 224130,
    217666, 116226, 47726, 168272, 70798, 96039, 21381, 21548, 82857, 76964, 230422, 75299,
    241248, 61941, 172284, 23051, 1883, 193329, 276748, 190631, 214252, 45804, 9514, 80262,
    100735, 198771, 52715, 71670, 1462, 123882, 110305, 39790, 237029, 218187, 21564, 197456,
    146013, 199465, 92561, 2138, 236572, 2167, 240978, 71383, 1848, 151542, 116468, 110829,
    124865, 72013, 11349, 230888, 107769, 54690, 54811, 118755, 224763, 111564, 3958, 105194,
    4021, 62418, 56000, 13452, 105289, 96669, 21614, 40326, 194359, 257281, 241278, 55457, 13644,
    55559, 4533, 63625, 22936, 152704, 62969, 63689, 257101, 56688, 238372, 195038, 257128, 16236,
    170664, 239676, 144011, 113587, 135623, 238660, 215454, 89522, 44125, 233996, 142056, 280287,
    117801, 230592, 34790, 241227, 165633, 280048]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [69886, 8174, 145124, 143023, 153968, 734, 39827, 75033, 52030, 76131, 91165, 26033, 150873,
    35250, 70679, 1160, 1537, 95306, 145784, 217252, 237088, 240928, 107993, 169193, 66826,
    179671, 277604, 241287, 202216]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [69886, 8147, 8174, 115852, 184386, 153968, 69966, 33481, 76131, 213378, 52030, 9241, 102401,
    95306, 124266, 119169, 55540, 169193, 179671, 187311, 84562]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [69886, 8147, 45756, 52030, 33481, 123725, 76762, 136591, 110111, 61066, 169161, 69966, 26033,
    26055, 9241, 70679, 145538, 91337, 76131, 10901, 95306, 13136, 240928, 55540, 232558, 169193,
    66826, 238425, 215438, 84562, 241287]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [32208, 8147, 8174, 115852, 69921, 69966, 141191, 45756, 93290, 76748, 79184, 33481, 136591,
    213378, 59444, 102401, 25634, 59587, 120076, 10901, 95306, 224536, 189229, 240928, 48132,
    276756, 105228, 4135, 152489, 55540, 169193, 84562]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 84748, 81891, 207110, 69921, 115852, 69966, 8174, 79184, 31729, 249, 49931, 76717, 25521,
    48044, 49466, 20392, 183658, 489, 8548, 32696, 213924, 198028, 143462, 60065, 240922, 118559,
    33481, 79949, 35545, 51728, 224188, 121646, 59444, 36522, 190993, 70004, 20646, 475, 8447,
    74716, 79325, 75841, 109858, 143758, 207990, 28792, 27387, 25420, 1139, 39605, 197456, 51459,
    79672, 192735, 110359, 205881, 166506, 27698, 237035, 21548, 71033, 110772, 224150, 1041,
    116226, 151177, 71670, 70798, 96039, 116799, 1184, 25747, 82857, 230728, 2094, 154909, 48132,
    213378, 214252, 217666, 9241, 198771, 76099, 102401, 25634, 52715, 1462, 218187, 21564, 21748,
    61262, 199465, 224536, 236572, 77475, 11130, 36780, 61941, 172284, 237598, 1883, 119157,
    11889, 124865, 72013, 119169, 211345, 118755, 86029, 109585, 34219, 86941, 136962, 97245,
    230496, 144533, 224763, 111564, 105194, 276756, 62372, 185808, 105228, 83748, 4956, 62418,
    229426, 4135, 237666, 142918, 206433, 105289, 96669, 21614, 5042, 22852, 55540, 208608, 4533,
    78279, 55588, 235092, 49135, 152704, 71633, 62969, 63689, 55656, 165962, 88493, 197783,
    122729, 280296, 257101, 241750, 215178, 56702, 195038, 240905, 195300, 129062, 187311, 238660,
    67688, 277028, 280314, 184770, 233988, 84562, 226946, 78754, 161635, 165633, 75733, 204522,
    280048, 44803]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69886, 20095, 8147, 115837, 165417, 118658, 165435, 52685, 358, 20495, 240100, 28873, 21381,
    94467, 280333, 116468, 9514, 47726, 1623, 241248, 1848, 23444, 129997, 13452, 148566, 16236,
    280336, 34790, 280208]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [69886, 20095, 20177, 59107, 38863, 70181, 218530, 173707, 118658, 80245, 20495, 63652, 203163,
    48725, 213352, 70705, 1623, 241248, 129720, 138367, 261507, 248597, 23444, 129997, 232510,
    205115, 175838, 155878, 34790, 273148]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [32208, 8147, 45756, 118658, 358, 21381, 80241, 76748, 192695, 165435, 240100, 137789, 237493,
    52685, 213352, 47726, 168346, 241248, 189229, 9514, 80262, 59733, 28873, 2138, 1848, 110829,
    71544, 4251, 152489, 169193, 118807, 133306, 148566, 16236, 195427, 34790, 84727]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32208, 20095, 20104, 8147, 45756, 36337, 38863, 224070, 76748, 118658, 59107, 20495, 165435,
    137789, 80245, 203163, 213352, 21381, 168346, 9514, 80262, 70879, 116346, 59733, 59627, 8953,
    70705, 2138, 138367, 189229, 261507, 23444, 152489, 175838, 31110, 6701, 148566]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [20095, 46, 81891, 240040, 69921, 8174, 32266, 35545, 8252, 49466, 28437, 51795, 203163, 69992,
    51865, 79184, 143023, 184928, 76930, 35918, 217036, 475, 20491, 277652, 74716, 95129, 206333,
    70269, 144396, 82772, 382, 79240, 240053, 217104, 94144, 8808, 240080, 198615, 154502, 154575,
    622, 184439, 109858, 8836, 115963, 95843, 28667, 8752, 109940, 143462, 59565, 49958, 70232,
    280356, 204635, 39808, 145489, 9350, 218530, 110407, 76878, 80471, 82906, 933, 196325, 168395,
    52715, 116346, 39793, 85469, 9385, 80209, 217150, 212309, 52745, 151201, 70705, 157610, 74851,
    154816, 80245, 47237, 9534, 70681, 116799, 21288, 240179, 123147, 151100, 217983, 21150,
    70821, 168771, 142842, 145691, 102750, 9300, 102720, 94605, 92815, 234907, 1139, 9692, 26366,
    91520, 124128, 91385, 198064, 280369, 232083, 10856, 194227, 240138, 138367, 71424, 260668,
    212562, 129357, 261091, 121752, 217183, 102433, 78119, 213160, 280395, 235080, 78131, 4956,
    63894, 143646, 246260, 279457, 13487, 279301, 278102, 96653, 208320, 111713, 237763, 145370,
    258735, 263441, 236099, 280404, 235705, 167289, 151244, 77859, 131295, 34011, 2020, 235719,
    110599, 261580, 77095, 131202, 197001, 29207, 136620, 36780, 53454, 2205, 280417, 246084,
    50004, 2325, 259579, 173951, 54509, 53061, 53082, 241352, 151569, 116276, 146948, 85937,
    23229, 239380, 123968, 229328, 11889, 100769, 213576, 185886, 23444, 144533, 117227, 55300,
    105228, 37069, 54075, 12358, 145019, 63395, 236160, 280434, 232487, 122160, 79456, 180982,
    237688, 235751, 147625, 253385, 205115, 12449, 83793, 46413, 111753, 22852, 55492, 32418,
    81175, 78279, 55588, 197621, 49135, 3033, 93838, 71633, 107753, 54209, 72377, 55656, 129189,
    71752, 35308, 141480, 92505, 85706, 86136, 224276, 53140, 2094, 10367, 158161, 129872, 189284,
    236115, 123441, 141380, 241894, 260755, 11130, 173904, 30077, 280333, 223065, 261507, 51477,
    48812, 36789, 11221, 116265, 154972, 263190, 41236, 240230, 29056, 40219, 55781, 11284, 48027,
    196358, 151292, 219614, 231452, 93119, 119169, 96968, 163577, 92850, 54734, 138600, 185163,
    100844, 232209, 214327, 116996, 276727, 237791, 129424, 129997, 62172, 240266, 147562, 155029,
    82305, 276756, 63358, 141603, 62511, 129398, 11481, 147605, 237696, 77349, 179207, 197238,
    12859, 72366, 30618, 232576, 213378, 218265, 151864, 91226, 10981, 136227, 211324, 75293,
    144638, 280461, 82439, 77489, 40482, 11168, 111269, 10207, 146214, 13052, 86368, 280464,
    194279, 254020, 86453, 197633, 280480, 72328, 108070, 105444, 208248, 147415, 2976, 280500,
    22936, 257190, 146641, 175841, 97764, 225111, 236810, 139239, 280519, 280535, 139302, 278220,
    97975, 261791, 280557, 132403, 244863, 14595, 280570, 263917, 280585, 218831, 159409, 208948,
    84095, 280600, 191649, 261924, 236662, 157026, 236232, 109650, 219978, 98309, 238099, 257344,
    132618, 280622, 84139, 256889, 280628, 147967, 256897, 152902, 147988, 5644, 148048, 280648,
    65175, 139517, 280657, 23848, 280684, 65373, 30964, 280699, 280713, 148139, 280726, 106395,
    5771, 193888, 141879, 280741, 15199, 269590, 15204, 65948, 65966, 233190, 160017, 238164,
    280752, 246616, 88087, 280772, 106488, 191924, 106520, 233270, 5956, 98909, 231055, 280793,
    280807, 242857, 242891, 235820, 236340, 15684, 186940, 265435, 15720, 280825, 264300, 24291,
    31110, 43337, 236354, 88617, 279674, 176892, 265453, 215178, 280832, 236729, 280849, 280867,
    198246, 36282, 280889, 280904, 193324, 66789, 215252]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [265144, 280922, 280937, 15908, 280948, 272742, 280965, 280984, 113374, 120930, 215320, 24439,
    66887, 142992, 257519, 277536, 277393, 88869, 240377, 279254, 265798, 278506, 88908, 160837,
    43896, 280995, 279267, 213210, 279241, 113651, 252698, 129060, 281011, 133898, 143411, 187351,
    187375, 270046, 281025, 218414, 270064, 185557, 181327, 281044, 277024, 255138, 244691,
    281071, 281084, 114383, 281098, 281110, 195617, 281126, 217400, 126857, 281147, 281166,
    220826, 177512, 281170, 142054, 264581, 39066, 234000, 57737, 210112, 7675, 187668, 281194,
    78754, 230018, 165633, 189612, 281211, 134490, 253429, 204522, 280201, 74087, 281222, 46758,
    90206, 57832, 57864, 278779, 149935, 240397, 121240, 17839, 281246, 8023, 137110, 281254,
    234313, 273245, 281270, 99000, 215867, 74136, 243470, 103765, 68634, 189663, 171342, 213251,
    99085, 101907, 262751, 212839, 253490, 165113, 188852, 245873, 194139, 281294, 123361, 183285,
    44919, 281301, 78878, 34931, 69192, 281325, 239124, 99579, 234516, 58653, 178331, 263028,
    239825, 107001, 69288, 253448, 281339, 279380, 234557, 178400, 115405, 45225, 234594, 115478,
    230217, 45342, 69409, 279069]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [69886, 36319, 14, 48, 47092, 68, 25437, 20223, 20177, 183658, 224035, 115805, 69966, 25420,
    173477, 115852, 59123, 20392, 74571, 59107, 25545, 70181, 249, 32707, 20953, 59459, 241235,
    79279, 52324, 135777, 215, 70536, 28792, 33481, 110164, 118263, 32696, 25821, 52097, 110115,
    35147, 150873, 173707, 235695, 70307, 52849, 52481, 188292, 29014, 29037, 152339, 144581,
    5078, 60031, 96186, 1402, 27402, 116313, 47291, 91304, 142680, 52600, 1307, 1184, 141270,
    257669, 144621, 144476, 36756, 146072, 207101, 241248, 32826, 11773, 47752, 61054, 116429,
    152080, 11332, 211345, 122561, 63118, 111427, 50866, 211301, 21614, 182218, 193271, 167254,
    63652, 91755, 132039, 22126, 152704, 217683, 124854, 46522, 158847, 56103, 238390, 50491,
    28071, 280243, 140540, 209823, 144889, 16441, 89002, 252680, 126488, 129655, 281357, 187311,
    235868, 84562, 234059, 68214, 280048, 215686, 157352, 277912, 17901, 134793]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [35106, 168010, 277973, 165451, 74517, 51898, 58975, 118943, 20249, 720, 25322, 192651, 80414,
    92436, 35164, 39605, 76954, 151046, 107567, 232015, 185585, 224150, 141239, 39790, 85453,
    123118, 28873, 1623, 50176, 120657, 71276, 122496, 151514, 219367, 155217, 108976, 139005,
    130524, 13704, 63689, 6969, 250958, 160981, 278759, 215763, 255743]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [35106, 32236, 236034, 277973, 58975, 51898, 60260, 20160, 8354, 121637, 35164, 32730, 33252,
    20249, 92436, 20742, 107567, 188420, 70343, 48477, 137820, 46220, 129720, 219367, 22688,
    108976, 63446, 203326, 157147, 43839, 6969, 177427, 278759, 129281, 278802, 235945]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [35106, 69906, 207110, 32766, 197456, 51728, 118943, 35164, 165451, 80414, 58975, 115907, 32730,
    74517, 25322, 48044, 59546, 70343, 80389, 39605, 21538, 76954, 192735, 74810, 151046, 85453,
    25747, 1623, 279496, 232015, 154909, 129720, 122496, 145846, 110772, 232035, 2944, 13704,
    152751, 76402, 117709, 215763, 235945, 127263]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [204272, 69906, 74517, 118943, 39435, 145191, 60260, 32730, 70026, 76954, 20546, 224150, 79334,
    212084, 39605, 21538, 25747, 40515, 151512, 122352, 194351, 232518, 111191, 130524, 44436]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [69886, 20116, 217017, 69906, 69893, 48, 20177, 32236, 20223, 150798, 8354, 277973, 20249, 215,
    70026, 25545, 69966, 51898, 32730, 20423, 31729, 70181, 20742, 20760, 145191, 59502, 70361,
    230859, 348, 39435, 32696, 93017, 59521, 115907, 150873, 70343, 118263, 52324, 60260, 20636,
    110164, 33252, 178962, 76717, 33455, 121637, 10037, 59107, 236034, 163299, 20894, 70511,
    175195, 47120, 173707, 60031, 212517, 52481, 59818, 151177, 110057, 52600, 212084, 145538,
    1184, 91480, 46220, 151786, 244806, 129146, 61515, 122561, 137943, 194351, 193271, 96884,
    41792, 188420, 39754, 116768, 1257, 30015, 52577, 232078, 48477, 39552, 137820, 110185,
    124147, 45824, 1723, 60805, 72510, 165740, 32008, 146028, 124065, 146038, 207101, 129720,
    11773, 163488, 235021, 154696, 146125, 32847, 281367, 249630, 186023, 62031, 27861, 55793,
    185730, 124270, 163833, 95329, 72697, 23350, 163417, 32033, 167223, 277940, 214337, 75487,
    156984, 242183, 152349, 211301, 23592, 83769, 138783, 130524, 41093, 12770, 116732, 62851,
    141693, 4517, 34390, 78251, 224977, 95397, 54136, 5112, 54202, 208628, 11629, 146678, 46520,
    158847, 96923, 83954, 37859, 203326, 30697, 236193, 278181, 281379, 93903, 218628, 281392,
    6969, 280243, 226435, 129655, 177427, 236409, 236425, 73871, 281409, 244687, 236442, 205707,
    74039, 149425, 205713, 38300, 68214, 281439, 281440, 215686, 90233, 129281, 278802, 281461,
    115555]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [35106, 36319, 25437, 115805, 27277, 115852, 20953, 79271, 58975, 68, 25357, 249, 32879, 135301,
    20160, 268, 28835, 135779, 93394, 33481, 85345, 219356, 35147, 31803, 107567, 29014, 29282,
    11278, 172311, 163538, 116962, 111190, 97669, 4574, 22921, 190775, 152704, 3019, 124854,
    228303, 43839, 16249, 209823, 279429, 68392, 277912, 279444, 241317, 239880, 107158]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [204272, 35106, 94355, 58946, 51725, 8147, 25598, 20524, 49810, 27277, 20160, 32879, 135301,
    25377, 206554, 25776, 1480, 9180, 76965, 28884, 28862, 59757, 171952, 91281, 11278, 172348,
    95235, 278016, 116962, 138580, 229444, 111190, 237877, 245033, 233806]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [204272, 36319, 12, 183658, 47092, 25437, 115805, 32707, 20953, 20198, 79271, 180794, 27277,
    20546, 135301, 59705, 39605, 25747, 29014, 236182, 84562, 264645]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 29, 204272, 27277, 20198, 20546, 8395, 59059, 93394, 59705, 25747, 1591, 231463, 219356,
    236182, 191402, 111738, 222825, 84562]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [36319, 14, 32208, 69906, 47092, 68, 25437, 207110, 69966, 33226, 27387, 183658, 173477, 224035,
    115805, 36337, 38863, 51728, 115907, 32766, 115852, 192640, 31729, 74517, 74571, 249, 20546,
    59107, 25336, 25420, 637, 165451, 76748, 51776, 20953, 135777, 197456, 74605, 115930, 215,
    20646, 70026, 32696, 118943, 224070, 70181, 79840, 32737, 52097, 110164, 118263, 48044, 70343,
    137789, 60065, 69981, 33481, 76954, 151044, 70798, 39605, 21538, 102401, 52849, 1462, 25747,
    1625, 230728, 77083, 74782, 151512, 110772, 232035, 1883, 29037, 217683, 214252, 1394, 9241,
    145633, 205881, 151136, 198771, 76099, 166506, 25634, 151177, 224123, 35634, 1184, 46220,
    141270, 21748, 11031, 36756, 60601, 232015, 154675, 216392, 29014, 248597, 3550, 211345,
    111427, 48132, 48928, 232421, 217967, 236148, 62372, 55335, 229426, 4135, 224845, 23592,
    62593, 22735, 21614, 139005, 232518, 5042, 111191, 193271, 112668, 4574, 112023, 91755,
    132039, 13681, 146639, 152704, 62969, 158847, 240883, 281480, 281498, 236374, 76402, 196746,
    16383, 16441, 281357, 187311, 84562, 155878, 226946, 234059, 81623, 44436, 255377, 280048,
    215763, 281516, 136723, 235945, 134793]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [204272, 38701, 213924, 25821, 59546, 32730, 36522, 154036, 25521, 80414, 150873, 35147, 74810,
    217666, 213352, 85453, 172284, 237598, 111471, 232510, 240945, 252961, 235868]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [204272, 20104, 38701, 32730, 25821, 39433, 150873, 145191, 47631, 52324, 60260, 122352, 83769,
    235868, 84611]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [20104, 49931, 75841, 123758, 224188, 213924, 168024, 8395, 8514, 59546, 154036, 25521, 20223,
    80414, 217666, 237598, 2944, 63689, 48, 76717, 145191, 165435, 74810, 1104, 1041, 9514,
    213352, 31803, 142680, 20837, 85453, 123118, 224422, 95222, 279496, 154909, 236572, 172284,
    111471, 211254, 23475, 240945, 37109, 64001, 13704, 3070, 145064, 117709, 252961, 235868,
    260367]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [204272, 38701, 20104, 60260, 8395, 32730, 39433, 25521, 213924, 150873, 25821, 145191, 1041,
    59705, 47631, 36648, 130559, 122352, 4206, 236386, 235868, 84611]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [36319, 12, 204272, 32208, 69906, 20104, 68, 47092, 20198, 20223, 33226, 183658, 27387, 8395,
    32236, 20462, 76748, 59059, 82872, 36337, 8147, 25336, 207110, 20953, 60260, 74605, 32730,
    439, 20423, 20546, 115930, 31729, 45737, 236549, 51728, 115907, 76717, 115852, 70026, 215,
    249, 59107, 229187, 39433, 150873, 145191, 236034, 224070, 230859, 9215, 116768, 145633,
    35619, 205881, 76099, 102401, 59705, 25958, 39552, 39605, 52423, 212517, 25747, 10996, 208023,
    61262, 11069, 85798, 237042, 229511, 29559, 146125, 122352, 10500, 235045, 229578, 48132,
    123213, 46143, 232421, 29886, 236135, 236148, 107876, 40757, 232565, 152349, 236182, 83769,
    232518, 5042, 111191, 233509, 281498, 236374, 266517, 161140, 236506, 281528, 281542, 281565,
    236425, 126697, 235868, 84562, 81623, 74039, 44436, 149496, 84611]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [74517, 38701, 25437, 69966, 118943, 25545, 52097, 120285, 70798, 52324, 40515, 29014, 1881,
    122561, 11406, 111427]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat := [29,38701,27277,25545,40515]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [74517, 38701, 25437, 69966, 74571, 27306, 231878, 118943, 151044, 120285, 70798, 216392, 29014,
    232043, 1881, 4206, 234998, 62593, 236386]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [29, 25303, 74517, 77109, 1104, 70798, 35634, 20837, 204621, 60065, 231955, 79949, 27781,
    172209, 128407, 75322, 40515, 80994, 234998]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo3.R01.NegZ
