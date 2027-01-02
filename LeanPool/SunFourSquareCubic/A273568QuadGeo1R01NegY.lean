/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R01Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R01.NegY
/-- Packed bitset 0 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask0 : Nat := sunMask% [
  "dbb999fbf999fffdddfbbf9fffbfbfffbbbfdbbd9fffb99ddbb9f9fffffffbbbfbdfb99fdbbf9ddffffddb",
  "b9f9ffbd9bffffffdfb99ddddddffdddfdddfdddddffdg13/dddfdfffdfdg19/dddfdfdfdffddfdddddddd",
  "fdfdddddffffffdfdddddbfd99f99d99ddddfd99bf9dbbbfffbfbffff99d9fff9d9b999db9bfbffbbbbffb",
  "fffffff99f9ddfdddd999df999ff99ffffff9fdd9dfdfddfffdddffdddddfdffdg14/dfdffffddddfdddfd",
  "g13/ddddffddfddfffffffdddfffdddg10/dddg117/9f9ddddffdb9bf9dbbbfbfbfbfbf9b9fbfbf9f9dd99",
  "fbdbbbfffbfbfff9d9f9fdfdfdddfdfffd99ffdg12/9f9f9d9db999ffffffddfddd99ff9dbbbfbfbfbbfb9",
  "9b99fbfbf999bb9b9bbfbfbbbbbfb9fb99b99bb9ddffddd99b9f999fd99ffffff9fb99dddddddf9db99ddd",
  "ddd99bf9dbbbfbfbfbfbb9b99dfbf9f999999b9bfbbfbbbbbfbddfddf999b9ddfdddd9999f9999d99fffff",
  "f9f999dfbfbbbffbbbbffffffbbbfbfbbbfbg16/bbbbbfffffbbbfbfbbbfbbfbbfbbbbbg14/bbbfbffffff",
  "fbfbbbf9ff999ffbbbbffdddddfbfffbfbfbfbfbbfb9f999fff999f9f99b9bffbfbbfbbfb9fd99b9f9b9dd",
  "fdfdddffdfdffbfbbffffff9fdd9f99d9f9f999fdddddfff9bfffffbfffbfbbfbfd99ffffffffbbfbfbbbb",
  "bfbffffff9f99fb999bffdfddfd999bf9ffbffbffffff9f99ff99999df99999dfddddffffffbbbfbfbfbbb",
  "b999f9fbf999d999bb9bbbbfbffffffffbbfb99fb9ddfdddd99d9f9999f99ffffff9fbf9dbbbbbffbbbbg1",
  "3/bbbfbfbffbbfbbbbbfbffbfffbfbbfbbbbffbfbbffbfbbbfbbbbffffffffbfbbffbbbfbfffffffbffbbf",
  "fffffffd9999ddddfd9dbffdffbfbfbfbbff9d99dfffffff9d99bbfffbfbbfbffb9d9f9bffffffdfddddfd",
  "99fbddfd99ffffff9f999d99f9f9f9f999ddfddf99ffffbbfffffffbbb99f99fbff999d9ffb9bbfbffbbfb",
  "fbddf99b9dfb9ddffddf99fbf99ffd99ffffff9fff9d9d999ffb999ffddddd9fbf9dbbffbfffbbbf99999f",
  "ff999dd999bdbbbbffbbbbff9d999f999f9fdfdfdf9999fffddd9dffffff9f9d9dg108/9d99fffd99fbddd",
  "dfd99bffdbfbffffffbfb9999ffffffff999ff9bbfbffbbbbfb9ff9fbbbbfffdffdfd9df9f9f99dfdfffff",
  "f9f99fff9f9dbf999dbfddddfd9bfdfbbbfffbfbbfbb9b9dfbf99db9999fbbbbffbbbbbfbffffffd99bdff",
  "fffff9999fbbbfffbffffff9f99dfb9fb99f9f999fdfddfbfff9dbbffbfbffbbbbbfbbfbff999ffffffbff",
  "bfbfbfbfbbdfb9bg10/ddb9f9f9f9fd99ffffffbff99d"]

/-- Packed bitset 1 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask1 : Nat := sunMask% [
  "fffbfbg22/bffffbg11/bbffffffbfffffffffbfffffbg17/bfbffffbbg10/bg38/dg29/dg14/dffffffff",
  "dffdg11/dg20/9ffdg23/9bg11/bfffffbfffffff9ffffffffdff9fffbf9ff9bg10/9ffdffdffffffffdff",
  "fdfdffdg14/dffffffffddfdfffdg19/dfffdg13/dg14/dg122/dfffffdffddffffbffffffffbg11/dg20/",
  "9ffffffdfffffffdfffdg16/ddfffbd9g11/dfffffdfffffffffbfbg10/d9g21/bfffffbg11/bf9ffffddg",
  "29/dg29/9fffff9fffffbg27/bf9fffffbg31/bg25/bg17/bfffffffffbfbg30/bffffffdg27/bfbffffff",
  "fffbfffffff9fffbfffffbfbfffbfffffffdg11/dfffffbg13/dfbfdfffffffdfffffdg13/bfffdg15/bff",
  "fbfbg13/dfbfffffffdfdfbf9fffffbg13/9fffdg11/dg10/bffffffbfbffffffffbdf9ffb9g19/9fffdff",
  "fffdfffff9fbffbbg11/dfbg35/bg11/bg41/bg44/bffffbg23/bfffffffbffff9g11/ddfffbffffff99g1",
  "0/9df9fbfbfffffffdfffff9g17/9fffffffbfbf9fffbfffbfffffbfbfdfffffdfbfffffffffdfbfffffff",
  "bg16/dg12/dffffddg13/dffffffff9fffffbdg13/dff9ffdg11/dffffffffbg11/9dg111/bg15/9fffdff",
  "fffffffbfff9g11/9fffbfffbfffffbfffffffffbfffffffffdfdfff9g23/bg27/bfbg17/bfffffffffbfb",
  "g29/bg17/9g16/ddg21/bdbfffffffffbfbfffbfbg16/dg24/d"]

/-- Packed bitset 2 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask2 : Nat := sunMask% [
  "fffbg29/bg11/bg17/bfffffbg17/bg57/dg29/dg14/dg11/dg11/dg20/dffdg23/dg26/dffffffffdffff",
  "ffffdffdg11/dffdffdffffffffdfffffdffdg14/dffffffffdg26/dg32/dg122/dfffffdffffffffbffff",
  "ffffbg32/dg35/dfffffdg89/dg140/bg86/bg34/bg11/bg11/bfffffbfffffbg41/bfffffffffdfffffdg",
  "13/bfffdg19/bg15/dfbg11/bg129/bg35/bg11/bg86/bffffbg23/bg12/9g11/dffffbffffff9g11/9fff",
  "fbg41/bg11/bfffffbg11/bg11/bg42/dg14/dffffffff9g23/dffdg20/bg11/9g112/bg15/9g13/bfffbg",
  "11/bfffffffbfffffbfffffffffbg164/dg23/dg61/"]

/-- Packed bitset 3 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask3 : Nat := sunMask% [
  "g28/bffffbg11/bbg16/bfffffbg17/bffffffbg11/bg131/dg23/dg35/dffffffffdffdg11/dfffffdg12",
  "/dffffdg23/dffffffdg23/dg28/dg122/dfffffdffddffffbffffffffbg11/dg20/9ffffffdfffffffdff",
  "fdg16/dffffbddg11/dg15/bg13/dg39/bfdffffdg140/bg53/bg32/bg34/bg11/bfffffffdfffbfffffbf",
  "ffffbfffffffdg11/dg21/bfdfffffffdfffffdg13/bfffdg19/bg17/bfffffffffdfbfdg127/bg35/bg11",
  "/bg41/bg44/bffffbg23/bg12/9g11/ddfffbffffff9g11/9ffbfbg15/bg17/bg11/bfffffffbfffffbg11",
  "/bg11/bg37/dg19/dffffffffbg47/bg11/bg128/9fffdfffffffffbfff9g11/9fffffffbfffffbfffffff",
  "ffbfffffffffdfdfffdg131/dg16/ddg21/bg11/bfffffbg18/dg25/"]

/-- Packed bitset 4 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask4 : Nat := sunMask% [
  "g28/bffffbg11/bbg22/bg17/bg18/bg38/dg29/dg14/dffffffffdffdg11/dg20/9g26/9g26/9ffffffff",
  "dffffffff9ff9g11/9fffffdg14/dffdg14/dffffffffdffdg56/dg122/dfffffdffffffffbffffffffbg1",
  "1/dg20/9g35/dffffbdg28/bg41/bg11/bffffffdg140/bg53/bg32/bg34/bg11/bg11/bfffffbfffffbg5",
  "1/dfffffdg17/dg35/dg143/bg35/bg11/bg86/bffffbg23/bg12/9g11/dffffbffffff9g11/9ff9g11/df",
  "ffff9g17/9g11/9g17/dfffffdg38/dg17/dg14/dffffffff9fffffbg14/dfffffdg20/bg11/9g112/bg15",
  "/9g13/bfff9g11/9fffffffbfffffbfffffffffbg164/dg22/bg11/bfffffbg18/dg25/"]

/-- Packed bitset 5 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask5 : Nat := sunMask% [
  "fffbg29/bg11/bg23/bg75/dg29/dg14/dffffffffdffdg11/dg20/9g26/bg26/9ffffffffdffffffff9ff",
  "9g11/9ffdffdffffffffdfffffdffdg14/dg11/dg23/dg17/dg14/dg122/dfffffdffffffffbffffffffbg",
  "11/dg20/dg35/dfffffdg89/dg140/bg121/bg11/bg11/bfffffbfffffbg51/dfffffdg17/dg35/dg71/bg",
  "11/dffbg20/9g35/bg35/bg11/bg86/bffffbg23/bg24/dg11/9g11/9g113/dg17/dg23/bfffffbg41/bg1",
  "1/9g112/bg15/bg13/bfffbg11/9fffffffbfffffbfffffffffbg67/bg29/bg66/dg59/dg25/"]

/-- Packed bitset 6 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask6 : Nat := sunMask% [
  "g22/bfffffbfffffbffbfffffffbbffbfffbfffffffffbfffffbfffbg13/bfbg16/bg128/dffdg23/dffdg",
  "24/dfffffdfdffddffffdffdg11/dg230/dfffdf9ff9dfbffbffffffffbffffffff9dfdg20/9ffffffdfff",
  "ffffdfffdg16/ddfffbd9g10/ddffffdg10/bfbg10/d9g15/bfbfffffffffbfffffffdfffbffffffddg28/",
  "dfffffdfffffbfffffbfffdfffffff9bffffbbfffbfbfffffbffffdfffdfffffdfdfffdfffffdf9bg31/bf",
  "fbg50/bg32/bg34/bfbfffffffffbfffffff9fffbfffffbfbffdbfffffbfdg11/dfffffbg13/dfbfffffff",
  "ffdfffffdg13/bfffddg14/bfffbfbffffffffdffffffbfffffffffdfbf9fffffbg121/bg32/bffbg32/bg",
  "20/bffbg11/bg29/bffffbffffdg11/dfbffffbfbfffffbffdf9fffffffffdfddffdbfbffff99g10/9df9f",
  "bfffffffffdfffff9fffffbg11/9g17/bfffffffbfbfdfffffffbfffffffffdfbfbffffbbg10/bfffffdff",
  "ffffffdffddffffddg13/9ffffffff9dfbdfbdfbg11/ddfffffdg11/dg19/9dg125/df9fffdfffffffffbf",
  "bf9dg10/9fffbfffbfffffbfbfffffffbfffffffffdfdfff9fbg17/9ffdbfffffffdfffff9ffdffbffffff",
  "fffbfdg11/9dffbfbg29/ddffffbfffbg10/dfffffd9g10/dfffffddg21/bf9fffffffffbfbfffbfbg16/d",
  "ffffbf9ffffdg12/d"]

/-- Packed bitset 7 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask7 : Nat := sunMask% [
  "g28/bg17/bg59/bg131/dg23/dg27/dfffffdfdffffffffdffdg11/dg230/dfffffdffddg13/bffffffffd",
  "dfdg20/9ffffffdfffffffdfffdg16/ddfffbddg27/bg13/dg39/bffffffdg51/dg47/dfffffdg34/bg53/",
  "bg32/bg54/dg23/dg11/dg21/bfffffffffdfffffdg13/bfffddg18/bg17/bfffffffffdfbfdg127/bg35/",
  "bg32/bg20/bffbg11/bg29/bffffbffffdg11/dffffffbg12/9fffffffffdfddffdbffffff9g11/9dfbfbg",
  "15/bfffffbg11/bg25/bg11/bg49/dg19/dffffffffbdffffbdg20/dg11/dg19/bdg127/9fffdfffffffff",
  "bfff9dg10/9fffffffbfffffbfffffffffbg11/dfffdg68/dg35/dg26/dg10/dfffffddg21/bg11/bfffff",
  "bg18/dg11/dg12/d"]

/-- Packed bitset 8 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask8 : Nat := sunMask% [
  "g37/bg11/bg188/dg23/dg35/dffffffffdg14/dg230/dfffff9g17/bffffffff9ffdg35/dg20/dg17/dff",
  "fffdg10/bg29/bg23/bffffffdg70/bg69/bg86/bg54/dg23/dg11/dg31/dfffffdg13/bfffdg19/bg17/b",
  "fffffffffdfbg269/bg23/bg12/dg11/ddfffbffffffdg11/ddg63/bg57/dfffdg29/dfffffdg53/dg125/",
  "df9fffdfffffffffbfff9g11/9fffffffbfffffbg21/dfffffbg53/dg47/dg38/dg30/dg15/bg30/dg13/"]

/-- Packed bitset 9 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask9 : Nat := sunMask% [
  "g37/bfffffffbfffbg13/bg171/dffdg23/dffdg32/dffffffffdg14/dg230/dfffffdffdg14/bffffffff",
  "dffdg20/9g35/dffffbdg17/dg10/bg29/bg23/bffffffdg140/bffbg83/bg34/bg11/bg11/bfffffbffff",
  "fbg41/bfffffffffdfffffdg13/bfffdg19/bg17/bfffffffffdg164/bg35/bg23/bg11/bg34/bg23/bg24",
  "/dffffbffffffdg11/dffffbg83/bffffffbg11/bg14/dg23/9g11/bg17/dg181/bg23/bfffffbg57/dfff",
  "ffdg17/dg11/dg35/dg38/dg28/bg11/bfffffbg18/dffffbffffffdg13/"]

/-- Packed bitset 10 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask10 : Nat := sunMask% [
  "g28/bg16/bbg22/bg17/bg18/bg128/dg26/dg35/dffffffffdffdg11/dg230/dfffffdffffffffbffffff",
  "ffbg11/dg20/9g35/dffffbdg17/dg10/bg53/bffffffdg194/bg32/bg34/bg11/bg11/bfffffbfffffbg4",
  "1/bfffffffffdfffffdg13/bfffdg19/bg17/bfffffffffdfbg129/bg35/bg53/bg44/bffffbg23/bg12/9",
  "g11/dffffbffffff9g11/9ff9fbfffffffffdfffff9g17/9g25/bfffdfffffffbfffffffffdfbg24/dg11/",
  "dfffffdg14/9ffffffff9ffbffbg53/9g128/9g13/bfff9g11/9fffffffbfffffbfffffffffbg11/dg146/",
  "dg28/bg11/bfffffbg18/dg11/dg13/"]

/-- Packed bitset 11 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask11 : Nat := sunMask% [
  "fffbbg14/bffbfffffbfffffbffbfffffffbbffbfbg21/bg13/bg18/bffdffdffdffffdg23/dg30/dffdfd",
  "fffffdfffdfdffffffdffdfffffffdfffdfdbfdbffdfdffffffffd9fffffbg11/bfffffffd9fddfdg21/9f",
  "fffdfffdfdffdffd9ff9fffffffdffd9g10/dfffffffffdffdg22/ddffdfdg21/dg13/dfffdg13/ddg121/",
  "ddg11/bffbfffffffdbg10/d9ffbfbbffffbfffffbfffdfdfffffdg23/9fff9g13/dfffffdfffdg13/dfff",
  "ffffffdfdffffffffbfffffbg14/dfffdfdff9ffdfffdg10/9dg110/bfbbg20/bffbg26/bfbfffffbffbg2",
  "3/bbffbfffffffbffbbfdffdg14/dg14/bg11/9ff9ff9ffbffbffbffbfffffdffbg11/dffdg14/bfffffbb",
  "fdfffdfdfffdfffff9g28/bbfffffbg10/bffdffbdg10/bg17/bg113/bffbg24/bfbffbffffffffbffbg14",
  "/bffbffffffffbffbffffffffbffbffbfffbg10/bbg13/dfffff9fffffffffbffffbffdfffdfffffffbffb",
  "bffffbffffffffbfffdg11/dffffbffdfff9fffffff9fff9fdg11/dfffdf9g15/bfffffdfbfff9fdfffffb",
  "fffffbg11/9fffffdfffdf9fffff9fff9fffffff9fff9fbfffbg32/bffffffffbffbffbfbbffffbg12/bg1",
  "0/bg17/bfffbg109/bg17/bg14/bfffbg10/bbffffbbfbffbffbfffffdffbbg10/bff9fffbg10/bg12/dfd",
  "fffdffdfd9ffdfffffffbffbfffbffdffffddf99ffffbbg16/d9fbffffffff9ff9ffbbg13/9dfbfffbffff",
  "dg18/bfbffbbfffffffbff9ffffffffbffbfffffbg18/dfbff9ffffff9fffffffbff9ff"]

/-- Packed bitset 12 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask12 : Nat := sunMask% [
  "g22/bfffffbfffffbg52/bg18/bg128/9g26/dffdg23/9ffffffffdffffffff9ff9g11/9g20/dffdg23/df",
  "fdfdg54/dg122/dg14/bffffffffbg11/dg20/dg35/dg88/9g129/bg26/bg77/bffffdg29/bg11/dfffff9",
  "fffffbfffffbg23/dg33/dfffffdg53/dg278/bffffbg17/bfffffbg12/dg11/dffffbffffff9g11/9g95/",
  "bg11/bg250/bfffbg11/bfffffffbfffffbfffffdfffbg50/dfffffdg10/bg72/dg46/dg11/bfffffbg18/",
  "dffff9ffffffdg13/"]

/-- Packed bitset 13 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask13 : Nat := sunMask% [
  "g19/bg17/bg11/bg23/bg13/bg147/dg29/dg23/dg17/dg35/dffdg23/dffdg56/dg122/dg11/bffbfffff",
  "fffbg11/dg20/dg35/dg23/dg23/dg16/bg23/bffffffdg122/bg26/bg26/bg35/bffbg11/bg34/bg23/bf",
  "ffffbg57/dfffffdg53/dg145/bg29/bg29/bg11/bg11/bffffffbg11/bg34/bg23/bg24/dffffbffffffd",
  "g11/dg95/bg11/bg38/bg11/bfffffbg17/bg175/bg23/bfffffbg57/dfffff9ffdg10/bg15/9fffffbg35",
  "/bg14/dg29/bg28/bfffffbg18/dffffbffffff9g13/"]

/-- Packed bitset 14 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask14 : Nat := sunMask% [
  "g19/bg29/bg37/bg129/bfffffdg11/9g53/9g53/dffdg26/dg56/dg215/dg13/dg23/dg41/dfffffdffbg",
  "254/dg29/dg35/dg272/bg29/bg30/bg11/bg13/dfffffdg14/bffdfffdg10/bfffffbg29/bffdfffdffff",
  "fffdg21/dg23/dg41/dg11/9g11/9g250/bg23/bfffffbg23/bg36/dfdfffdg10/bffffffdfffffffdg23/",
  "dg11/dg21/dg29/bg34/bg18/dffffbffffff9g13/"]

/-- Packed bitset 15 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask15 : Nat := sunMask% [
  "g22/bfffffbg22/bg35/bg18/bffffffffdg59/dg59/bg53/bg43/dg12/dg28/dg54/dg121/dg35/dfffff",
  "bfffffbfffffbfffdfdfffffdg23/dfff9g13/dg65/dffffffff9g129/bfbg24/bg28/bfffffbg26/bfffb",
  "fffffffbfffbfdg17/dg29/9fffffbfffffbg23/dg17/bfffffbg47/bg17/bg17/bg17/bg113/bg59/bg23",
  "/bfffffbg35/bfffffffffbffffbffffffdfffffffbffbfffffbffffffffbg20/bffffffbfffffffbfff9g",
  "13/dfffdfdg21/dfffffffdg29/dfffdfdfffffdfff9fffffffdfff9g235/bg14/bg14/bbffffbbfbffbff",
  "bfffffdfffbg10/bff9g14/bg14/dffffffdfdfffdfffffffbffbffffffdfffffff9fffffbg20/bfffffff",
  "fdff9ffbg15/dg10/dg35/dg36/dffffdffffffdg13/"]

/-- Packed bitset 16 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask16 : Nat := sunMask% [
  "fffbg18/bfffffbffffbbg16/bg35/bg18/bg17/dg19/ddffdg26/dg10/dfffdfdffdg14/dfffdg14/dfff",
  "ff9g29/dg11/bg11/9ffffffffdffffffff9ff9g11/9ffdfddg14/dffdg14/dg11/dfdg21/dg17/dg14/dg",
  "121/dg15/bg11/bfffffffdfffffbfffffbfffffbfffdfffffffdg23/dfff9g13/dfffffbg14/bg20/bffb",
  "ffffffffbfffffbffbffdfffff9ff9ffdg126/bfbg14/bbffffffffbg28/bfffbfbffbg23/bbffbfffffff",
  "bfffbfdffdg14/dg14/bg11/dff9ff9ffbffbffbffbfffffdff9g11/dffdg14/9fffffbbg11/dfffff9g17",
  "/dg10/bbfffffbg10/bffdffbdg10/bg17/bffffffdfdffffffffdg32/dffddg22/ddg10/dffdg20/bbg35",
  "/bg11/bfbffffffffbffbffffffffbbfbffffffffbffbffbbg10/bg23/bfffffffffbffffbffbfffdfffff",
  "ffbffbfffffbffffffffbfffdg11/dffff9ffffff9fffffffbfff9ffbg10/ddffdfd9g14/bfd9ffdffffff",
  "fd9fffffbfffffbfffffdffffddffffdfffdfdfffffdfff9fffffffdfff9fddffdffffffffdffdfffffdg1",
  "1/bf99ffbffffffffbffffbbffffbbfffffdfffff9g20/9fffffff9fff9g112/bg15/9g13/bfff9g10/b9f",
  "fffbbfbffbffbffbffdffbbg10/bff9g14/bffffffff9dg11/dfdfffdfffffffbffbffffffdfffffff9ff9",
  "ffbfffffbffbffffffffdffbffffffffdff9g18/dg23/dg47/dg11/dg23/df"]

/-- Packed bitset 17 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask17 : Nat := sunMask% [
  "fffbg29/bg53/bg56/ddg29/dg10/dfffdg19/dfffdg20/9g29/dg23/9ffffffffdffffffff9ff9g11/9ff",
  "dffdg14/dffdg14/dg11/dg23/dg17/dg14/dg137/bg19/dg17/bfffdg31/dfffdg19/bg14/bg32/bfffff",
  "fffbffffffffbffbffdg143/bbffffffffbg32/bfbg44/dg17/dg14/bg14/9g11/bffbg38/bfffffbg12/d",
  "fffffdg17/dg10/bg17/bffffffdg10/bg17/bg53/ddg23/dg35/bg47/bg23/bg67/bg14/bffffffffbfff",
  "fffffbg15/dffffbffffff9fffffffbfff9g19/dg17/dg35/dfffffdg11/dg11/dfffffffffdg17/dg71/b",
  "fffffff9fff9g112/bg15/bg13/bg15/9fffffbfbffbffbffbffffffbg28/bg23/dg14/bg14/dg14/bg23/",
  "bg42/dg59/dg23/df"]

/-- Packed bitset 18 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask18 : Nat := sunMask% [
  "fffbg18/bfffffbg22/bg35/bg18/bg38/dg29/dg14/dg23/dg20/9g29/dg11/bg11/9ffffffffdfffffff",
  "f9ff9g11/9ffffddg14/dffdg14/dg11/dfdg21/dg17/dg14/dg137/bg41/dg35/dg34/bg53/9g129/bfbg",
  "24/bg32/bfbg42/bffffdg29/bg11/dfffff9fffffbfffffbg23/dg33/dfffffdg17/dg35/dg35/dg71/dg",
  "13/dg21/bg35/bg53/bg44/bffffbg17/bfffffbg12/dg11/dffff9ffffff9g11/9ffbg11/dfffff9g17/9",
  "g11/9g17/dfffffdg38/dg17/dg14/9g11/bfffffbg11/dfffff9g20/bg11/9g112/bg15/bg13/bfffbg11",
  "/bfffffbfbfffffbfffffdfffbg67/bg17/9g35/9g102/dg25/"]

/-- Packed bitset 19 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask19 : Nat := sunMask% [
  "fffbg18/bfffffbg22/bg35/bg56/dg30/dg10/dfffffdffdg14/dg24/bg53/bffffffffdg23/9ffffddg1",
  "7/dg28/dg54/dg121/dg15/bg19/dfffffbfffffbfffffbfffdg31/dfff9g13/dfffffbg14/bg20/bffbff",
  "ffffffbffffffffbffdfffffbff9ffdg126/bfbg24/bg28/bfffbfbffbg35/bfffbfdg17/dg29/9fffffbf",
  "ffffbg11/dg11/dg17/bfffffbg47/bg17/bg17/bg17/bffffffdg43/dg26/ddg10/dffdg20/bg50/bffff",
  "ffffbffbg11/bffffffffbffbffbg35/bg14/bg14/bffbfffffbffffffffbfffdg11/dffffbffffffbffff",
  "fffbfff9ffbg10/ddffffd9g29/bfffffbfffffbfffffdffffddffffdfffdfdfffffdfff9fffffffdfff9g",
  "250/bg14/bbffffbbfbffbffbfffffdfffbg10/bff9g14/bg23/dfffdg10/bg14/dg26/bffffffffdff9g1",
  "8/dg71/dg11/dg23/df"]

/-- Packed bitset 20 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask20 : Nat := sunMask% [
  "fffbg47/bg35/bg87/dg10/dfffffdffdg14/dg78/bg32/bfffffdg17/dg83/dg121/dg15/bg19/dfffffb",
  "fffffbfffffffffdg31/dfffdg13/dfffffbg14/bg20/bffbffffffffbffffffffbffdfffffbff9ffdg143",
  "/bbffffffffbg32/bfbg44/dg17/dg53/dg11/dg17/dfffffbg47/bg17/bg17/bg17/bg50/dffddg23/dg8",
  "5/bg11/bg11/bg11/bg53/bffffffdfffffffbffbfffffbffffffffbg15/dffffbffffffbfffffffbfff9g",
  "13/dfffffdg17/dg35/dfffffdfffffdfffffdg11/dg27/dg31/bg47/9fff9g112/bg15/bg13/bg14/b9ff",
  "ffbbfbffbffbffbffffffbg10/bff9g14/bg23/dg14/bg29/bffffffffdg11/dff9g102/dg23/df"]

/-- Packed bitset 21 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask21 : Nat := sunMask% [
  "fffffffbfefbfffffff3f2f2f3f2f2fffffbf3faf3fff2faf3fff3f3f2f2f7f2f6f7fffffff6f7fff2f2f7",
  "f2f2f7f2f3fffafafbfefafbffaafbfffffffffaffffaafbffafffffaafbfffbfbffaffffffffbffeaffff",
  "aaffffag11/eefffffbfbffaafffffefbffbaf1f204f5fef1ffff00f1f210f1ff06fffa08f3fa23f1f208f",
  "1f211f1f240f5f333f7fa2ffffafdf1fa4ffff2f1f1f22ffffa9bf7f700f5f654f5f6f7fdffcef5f64cf5f",
  "6feffff5ff5fe45f5f64ff5f745fffffff5f666f7fe6ffff6f5f5f75ff5fef4f7f666fffedff7f644f1ff0",
  "0f1fff1f5fff0f1ff0ff1ff02ffff91f1fff3f1ff0ff1ff01f1ffc0f5ff62f5ff0ffffff5f3ff62f1fff1f",
  "1ff00fffffbf3ff02f1f222f1f6fbfdff22fbfa8af1ff02fffa02f3ff2bf1fb1bf1f283g15/b1ffff2f7f1",
  "f252fff2f2fffffffffa9af3f713f1f200f1f6f9f5ff80f1f300f5fe5efffa40f5fa21f1f60ff1f311f1f6",
  "44fff2a2f5fb4ffffffff1f245f1f3f0f9fa88fffa9af7f600f9fafbf1f6f3fdfffaf1f7f2f9f2f3fffaf3",
  "f1fbf3f5f6fef1f3f3f1f2faf5f6faf5fffffff6f7f1f2f2f5fef6f5fffafffefefbf6f2f9f200f9fef9f5",
  "ff00f3f700f9f242fffef4f3fb33f1f209fff655f1f250f5f262fffb1ffff6f5f1f240f5fff4f1f200fffe",
  "9af3ff11fff22afff6fdffff2ffff628fff32afffa28fffa2ffff27cfff329fff26afff22afffafffff6fd",
  "fff278fff2f8fff238fffabafff628fff2fff5f6f3f5fffff5f2f2fdf2f2fffaf2f5fafbf7f2faf7f3f3f5",
  "f2f2fdfaf2f7fffffff2f7f5f2f2f5f3f2f5f2f2fffafaf7f6f2g109/7f32af5f6f1f5ff20f5f224f5f222",
  "fffa20f7fa21f5f22afffffffff262f5f2a2f5fa2ffff2fffff3f1f7f2f0f7f331fffabefffea8f5f664f1",
  "f6f1f5ff51f9f240f1f242fffbf0f1fa41fffffff1f24ff1f360fff26ef5fa6g10/240f1f2f0f3f2c2fffe",
  "def3f6f0fff240fff6ffffff00fff200fff302fffa00fffa01fffffffff221fff240fff3f3ffff0ffff6f5",
  "fff248fff2fffff600fffadafff608f1f2f0f9fef9f5fff8f1f2f0f1f2fffffaf0f9faf9f5f2f8f1f2f1f3",
  "f3f1fff2f2f5fefffff2f5f1f2f0f3f2f0f5f6f4fffafaf3f6f0f9ff8ffdfff9fdff8ffbff8cfbffdbffff",
  "98fbffebf9ff88f9ff89f9ffc8fdffeafdff8ffffffdfffffff9fff8ffff88g10/88ffffeefffefbffff99",
  "fffa88fffa8afffa88fffa89fffffffffb89fffae8fffbbbfffefffffag11/afffffa8cfffadafffeaaf3f",
  "333f9fef9f5ff00f1f200f1ff13fffa08f1fa09f1f319f1f2f1f1f240g15/afffffac8f1f2f0f1f2f0fffb",
  "9bfbff88f1ff04f1f6f1f5ff00fffffff1f202fffe20f1faf1f1fa09f1f201fff351f5f322fffffffff2f7",
  "f1f340f1f2f0f1f2f2fffa9ff3f6f2"]

/-- Packed bitset 22 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask22 : Nat := sunMask% [
  "g19/bg17/bfffffffbfffbg13/bg153/dg47/dg11/dg29/dg125/dffbffffffffdfffdffffbfffffbfffff",
  "bffdffffffffbffdffbdfffffffdffffffffbffffffdfffffffdg20/bg14/dg35/dg59/dfbfdfffffffdff",
  "fff9g13/bfffdg11/9fbfdfffffffffbfffdg15/dfdfbfff9fbg17/bg47/bfffffbg51/9ffbdfffffffdff",
  "bdfbffbdfbg21/dfffffdg23/dfffffdfffffdf9ffbg11/bg24/dg23/dfffffdg35/dg21/bfffffffffdff",
  "fffdg13/bfffdg13/bfffffbg27/dfbfffffbg125/bbg28/bbfffffbffffbg17/bfffffbbg16/bfffffbbg",
  "11/bg18/dg15/bg17/bfffffbfffffbg19/dfffbg19/dfffbg24/bg11/bg10/bg11/bffffffbg23/bg11/b",
  "ffffbfffffffffdfffdfffffdg13/bfffffffbfdf9fbfdfffbfffffbfffdg19/bg19/dg125/dfffffdffff",
  "fffffbg19/dfffbfffffbg29/bg27/dfffffdg17/dg75/dg41/dfffffdfffffffffbg23/bfdfffbg14/"]

/-- Packed bitset 23 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask23 : Nat := sunMask% [
  "g37/bg11/bg227/dg29/dg137/dfffdg10/bffffffffdffffffffbffdfffdfffffffdffffffffbffffffdg",
  "43/dg35/dg77/bg29/bg13/bg19/dfffbg77/bg69/bg71/dg69/dg35/dg31/dfffffdg337/bg23/bg25/df",
  "ffbg19/dg28/bg34/bg30/bg11/bg14/dfffdg19/bfffffffffdf9fffdfffbfffffbfffdg19/bg19/dg125",
  "/dfffffdfffffffffbg19/dfffbfffffbg63/dg17/dg117/dg15/bg23/bfdg18/"]

/-- Packed bitset 24 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask24 : Nat := sunMask% [
  "g813/bg623/bg23/bfffffbg23/bg48/bg65/bg70/bg29/bg161/bg23/bfffffbg29/bg185/bg44/"]

/-- Packed bitset 25 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask25 : Nat := sunMask% [
  "g681/bg17/bg11/bg23/bfffffbg138/bfffffbg71/bg370/bbg10/bg17/bg29/bg47/bg17/bfffffbg29/",
  "bg48/bg11/bg10/bg42/bg58/bfffffbfffffbg29/bg161/bg23/bfffffbg29/bg185/bg23/bfffffbg14/"]

/-- Packed bitset 26 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask26 : Nat := sunMask% [
  "g651/bg29/bg29/bg23/bg150/bg71/bg11/bg328/bg29/bbg10/bg17/bg30/bg11/bg34/bg23/bg29/bg2",
  "3/bg24/bg65/bg11/bffffbg41/bg11/bfffffbg23/bg161/bg23/bfffffbg215/bg23/bg20/"]

/-- Packed bitset 27 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask27 : Nat := sunMask% [
  "g365/dg11/dg23/dg11/dg17/dg232/bfffffbg71/bfffffbg58/bfffffbg23/bg42/bfffffbdg16/bg12/",
  "dfffffdg17/dg11/dffffbg354/dfffffdfffbfffffbbffffffdfffbbg16/bfffffbg19/dfffbffffffbg4",
  "0/bg17/bfffffbfffffbg17/bfffffbg41/bbffffbbg11/bg10/bfdfffffdg34/bg12/dg27/bg17/bfffff",
  "bg35/bg36/bfffffbg23/bg47/bg30/dfffbg11/bfffffffdg15/bfffffbg29/bg138/bdfffffffffbbfff",
  "ffbffffffdfffffffffbfdg35/dfffbg14/"]

/-- Packed bitset 28 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask28 : Nat := sunMask% [
  "g813/bg623/bg23/bfffffbg23/bg48/bg11/bg53/bg100/bg36/bfffffbg118/bg23/bfffffbg29/bg230",
  "/"]

/-- Packed bitset 29 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask29 : Nat := sunMask% [
  "g880/bfffffbdg65/dffffbg354/dfffffdg17/dg47/dg154/bg11/bg53/bg137/bfffffbg23/bg47/bg30",
  "/dg214/bg11/bg79/"]

/-- Packed bitset 30 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask30 : Nat := sunMask% [
  "g670/bg71/bfffffbg131/bg23/bg53/bg383/bg191/bfffffbg11/bg53/bg461/bg11/bg79/"]

/-- Packed bitset 31 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask31 : Nat := sunMask% [
  "g664/bfffffbg71/bg137/bfffffbg71/bg370/bg11/bg17/bfffffbg23/bg47/bg17/bfffffbg23/bg54/",
  "bg11/bg10/bg42/bg58/bfffffbg35/bg161/bg23/bfffffbg29/bg138/bg11/bg64/bg14/"]

/-- Packed bitset 32 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask32 : Nat := sunMask% [
  "fffffffbg11/bf3fffbf3g21/bg13/bg17/bg11/3g125/7g41/7g17/7g23/7fffff7g11/7fffffffffdfff",
  "fffffeffdg23/dffeffdffeg26/dfffffdg20/eg110/dffeg20/dg17/dfffffdffeg26/dfffffff7g17/7f",
  "ffbf7ag14/bf3bg28/bg11/3fffffbg11/3g11/bag10/7g351/dg35/dg17/dg139/3fffff7ffffffbffdf3",
  "bffff3fffffbfffffffffdf3bg10/bfffdfbfffdg19/7fffff3bg20/bg17/bfffffffbg15/bfbeffffbg35",
  "/beg16/7fffff7ffffffbffff3bffff3bg22/bg35/3fffff7bg10/7fffbf3fffbg13/3fffbf3fffffbg11/",
  "bfffbfbg33/bf3g17/7fffdffeg11/eg26/dffefffffeg32/dffffffffeg11/efffffeg11/bfffffbfffff",
  "affffbg17/beffffbg35/bag20/dg37/7fffdfffffdg37/7g12/effdffeffff7ffffffaffffffff9f3bg14",
  "/9ffaff9fbeg32/9f3fffffbffffffbfffffff"]

/-- Packed bitset 33 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask33 : Nat := sunMask% [
  "g27/bg65/bg558/bg16/bbg28/bg11/bg29/bbg556/bg23/bfffffbg11/bbg16/bg29/bg47/bg17/bfffff",
  "bg71/bfffffbbg22/bg35/bffffffbg16/bg41/bfffffbg35/bg161/bg23/bg35/bg138/bg10/bbg22/bg3",
  "5/bfffffbffffffbfffffff"]

/-- Packed bitset 34 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask34 : Nat := sunMask% [
  "g21/7fffff3g35/bg29/3g276/efffffeg167/eg47/eg52/7fffff7g17/3g29/bg11/3g17/7g11/bg557/3",
  "g17/3fffff3g17/3g47/3g65/beg40/bg17/7fffff7g11/3g71/7g11/7fffffbg17/3fffff3g17/bfffffb",
  "g35/7g24/eg41/efffffeg53/efffffeg46/bg41/bg107/7g18/eg22/bg18/effffbeg34/bfffffbg14/"]

/-- Packed bitset 35 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask35 : Nat := sunMask% [
  "g19/bfbfffbfbg21/bg13/bg29/bg237/dffffffffeffdg23/dffeffdffeg32/dg131/dffeg44/dffeg56/",
  "bg17/bfbg29/bg11/bg29/beg556/bg15/dfbfffffbg15/dfbg17/bfffdg25/bg47/bg17/beffffbg36/eg",
  "34/bg29/bg35/bg21/bfbg17/bfffbfbg17/bfffbfbg35/bg21/dffeg11/eg26/dffefffffeg41/eg11/eg",
  "34/bg23/bg35/bg21/dg41/dfffffdg56/eg11/effffffffbfbg15/bffeffbfbeg34/bfffffbg14/"]

/-- Packed bitset 36 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask36 : Nat := sunMask% [
  "g19/bfbg15/bfffffffbfffbg13/bg29/bfffffbfffbfffffbffbffbg17/bffbffffffffbfffffbg11/bg3",
  "5/bffbg11/bff9fffffdg11/9fffff9g11/bfffff9g11/bfffffdg29/9g35/dffdffdg17/dffdffdffdg32",
  "/dg14/dfffffdg116/9fffffdffffffff9ff9ff9ffffffffbfffff9ff9ff9ff9g47/9fffffdffdfbdff9ff",
  "fffdffdff9fbdffdffdg14/9ffdffffbdffbfffffffbfffdffdg11/dffdfbfff9fbdffffbdfffffdg544/b",
  "fffdfffffdfffffdfbbg10/bfffffffffdfbbg14/dfbfffdg25/bbffffbbfffffbg29/dffffbffffffdg10",
  "/bdffffbg24/dffffbffffffdfffffdg10/bg12/dffffbffffff9ffffbffffffdg10/bg30/dffffbffffff",
  "9ffffbdfffff9ffffbg17/bg15/bfffffffbfffbfbfffbfbg17/bg11/bg15/bfffffdffdffffffffdffdff",
  "fffdfffffdg23/dffffffffdffffffffdg35/dg34/bg23/bfffffbg23/bfffffbfffffbg15/dfffffdffdf",
  "fdffdffdfffffffbffffffdffdfbdffdfffffffbg35/bfffffbdfffffdfffffdffbffffffffdffffffffbf",
  "f9ffffffffbfffffbfbfffbfb9ffffbfffffbg11/bffffffdffffbfffffbfffffb9ffbffff"]

/-- Packed bitset 37 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask37 : Nat := sunMask% [
  "g19/bg17/bfffffffbfffbg13/bg39/bg131/dg23/dg47/dg35/dg29/dg35/dg143/dg11/bg11/bg11/9g7",
  "1/dfffff9g23/9fffffffbg11/bg21/dfbfff9g559/bg29/bg11/bg17/bg77/bg17/bfffffbg29/bg23/bg",
  "83/bg23/bg33/bfffffffbfffbfbfffffbg29/bg161/bg23/bfffffbg197/bg11/bfffffbg23/bg20/"]

/-- Packed bitset 38 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask38 : Nat := sunMask% [
  "g63/bg29/bg605/bg11/bg23/bfffffbg557/bg29/bg11/bg17/bg29/bbg46/bg17/bfffffbg78/bg22/bg",
  "35/bffffffbg16/bg41/bfffffbfffffbg29/bg161/bg23/bfffffbg29/bg150/bg22/bg35/bfffffbg14/"]

/-- Packed bitset 39 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask39 : Nat := sunMask% [
  "g19/bfbg27/bg13/bg29/bfffffffffbg113/dfffffdg11/dfffffdg17/dg83/dg23/dffdffdffdg32/dg1",
  "4/dfffffdg116/dg14/dffdg23/dffdg47/dg14/9g11/9fbfffdg17/9fffffffbg11/bfffdg17/dfffffff",
  "bg557/bg15/dfbg11/bfffffffffdfbg17/bg29/bg47/bffffffdg10/bdffffbg36/dfffffdg107/dg10/b",
  "g17/bg23/bfffffbfffffbg29/bg21/dffdg11/dfffffdfffffdg23/dg17/dg35/dg34/bg23/bg35/bffff",
  "fbg120/dg20/bffdg14/bfffffbfbdg29/dffffbfffffbfffffbdfffffff"]

/-- Packed bitset 40 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask40 : Nat := sunMask% [
  "g19/bg29/bg43/bfffffffffbg11/bg17/bg89/dg11/dg23/dg83/dg29/dffdg32/dg20/dg116/9fffffdg",
  "11/bg23/9ffdg53/dg52/bg35/bg563/bg29/bg29/bg29/bg47/bffffffdg10/bfffffbg29/bffffffdg29",
  "/dg23/dg41/dg11/dg11/dffffbg47/bfffbfbg17/bg11/bg161/bg23/bfffffbg23/bfffffbg30/dfffff",
  "dg10/bffffffdg52/bg12/dffffffffbg17/bg37/bg18/dffffbfffffbg14/"]

/-- Packed bitset 41 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask41 : Nat := sunMask% [
  "fa2a6ffaef6ffffffffaa2effaf26ffaa27ffffafffa7f6ffa326ffb73fffafaefffaf6ffef67ffa666ffe",
  "226ffffb7ffe666ffa2f7ff8204ffa8f7ff8024ff8884ff8104ffcc45fff105ff860fff8084fff00fff8f2",
  "5fffbf5ffef45ffacccffe00efffd95ff8f44fff8f4ffd55fffdfffffd57fffffffffdf5fffddfffff55ff",
  "fdf5ffff55ffff5fffff77g11/5ffff55fffd5dffff7ffffd55ffffdg10/ddf7ffc4f4ffccfffff5f4ffcc",
  "f5fffdffffc4f4ffc4f4fffffffff4f4fffef6ffefffffe6f4ffd5f7fff5f5ffecf4ffe4f4ff9df5ff8cf6",
  "ff85f4ff8cfcffa7f6ff8cfdfffcf5ff9cf4ff84feffb5ffff84f4fffef6ffafffffa5f6ffd4f6fff7f7ff",
  "a5ffffa6f7ff8004ff89f6ff8226ff888cff8f06ffa845fff025ffa7a7ff800cffa01fff8a24ffffffffaf",
  "2dfff454ffe006fff595ff9115ff80fcff8444ff8df6ffffffff8c14ff8d8dffcd4ffff405ff840fffd515",
  "ffb44fff84a4fffef4ffff8dffffffffcc8efff595fffffffff4f4ff800fff88ffff803fff880fff8f0fff",
  "8cfffff89fff840fff8f0fffa0ffffc46ffffaffffaf0fffa46fffc40ffffdffff800fff88g115/4ffacf6",
  "ffa4f4ffecfcffe5f4ffadf5fff4f5ffb4f4ffa4f4ffafffffa4f4fffef4ffefffffb4f5ffe4f6fff5f5ff",
  "a4f4ffa4fcfff544fffbf6fff564fff94cfff3e4ffff45fff145fff54cfff146ffff4ffff1e4fffbf6ffff",
  "f5fff544fff146fff5d5fff1c4fff1f4ff9004ff99f7ff80a4fffaa6ff8904ffcccdfff2f7ff9424ffc00e",
  "ffa00fff8024fffaf6ffff8dffa464ffc88ffff597ff8004ffa2ffff820fff88f6fff8acff8804ff8905ff",
  "88f5fff047ff8404ffffffffa00fff802cfffef4ffffffffa44cffc4f6ffff95ff84f4ff80f4ffccccff99",
  "f7ff8024ff88f4ff898cff8905fff105ff8c8fff8004ffa00ffff135fffff5g14/d11ffffd9dff80f4ff80",
  "f4fff77ffffdf7fff175fff91dfffffffff915fff115fff515fff115fff99g12/5fffff7fffdddfff557ff",
  "f5b5fff315fffff5ff9f1fffb9ffff913fff991fff911fffdd7ffff19fffddbfffd31fffbf1g10/bffffbf",
  "1fffb57ffff11g10/11fff91ffff80f4ff99f7ffc8fcff88f4ffa1f4ff99f5fff0f5ff8ff4ff80f4ffa1ff",
  "ff80f4fffaf4ffaff7fff4f4ffc0f6fff5f5ffa2f6ffc0f4fff024fffff6fff024fff844fffffffff805ff",
  "f005fff40cfff004fff00ffff124fffaf6ffff0ffffcfcfff106fff5b5fff006fffff4ffa266ff88f6ff80",
  "6cff8f24ffffffff8825fff0fdff8424ff9024ffa8affff024ffffffffaf65fff764ffc0f6fff7b7ffc434",
  "ff80f4ffe54cffa8f6fff464ffffffffa544ffe845fff045ffa444ffa244ffa04ffff8fcfffff4ffaf45ff",
  "a454fff157fff7d5ffe8ccffe0f4f"]

/-- Packed bitset 42 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask42 : Nat := sunMask% [
  "g19/bfbfffbfbg15/bfffffbfbg35/bfffffbfffffffffbfffff9fffffbfffffdg11/9fffffdg11/9fffff",
  "9g29/bg17/9g11/dfdfffdfffffdg11/dfffffdg11/dfdg41/dfffffffffdfdg27/dffffffffdffdg17/df",
  "fdg29/dffdffffffffdfffffdg116/bfbdff9fffffdfffffffbdff9fbg15/bfbfff9fbdffbfbfffffbffff",
  "fffffbfbffffffdffffbfffffbdff9fbdffbffdffffffff9g11/9f9fff9f9fffdg11/9f9fffff9fffbg31/",
  "bfffff9g557/bfffdffffffffdffdf9dffdffdffdg11/df9g11/bfffffbffffffdg11/dffdfffffff9dfff",
  "ffdfffffdffffffffbffffffffdffbfffffbfbdffffbffffffdffbfffffbfbfffbfbg29/bfffffbdfffffd",
  "g23/dg23/dg41/dg11/dfffffdfffffdffbfbg17/bg23/bfffffbfffbfbg17/bfffbfffffffbg24/dfffff",
  "fffdffdffdffdfffffdffdg20/dg17/dg14/dg20/dfffffdg17/dg10/bffffffdffff9ffffffdffffbffff",
  "fbg23/9fffffbdffff9ffffffdg17/dffffbdg10/bffffffdffffbg17/bg29/bfffffbffffffdfffffdffb",
  "g17/bfddg11/dffffffffbfddffbg17/bfffffbffdffffdfffffddffffddfffffff"]

/-- Packed bitset 43 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask43 : Nat := sunMask% [
  "g19/bfbg27/bg37/bg15/bg11/bg17/bg23/bg65/dg35/dg83/dg29/dg35/dg14/dg137/dg83/dffffffff",
  "9g11/9fbg21/dg11/bg31/bg567/dg35/dg19/bg18/dg17/dfffffdg34/bffffffdg10/bfffffbg29/bg12",
  "/dg23/dg23/dg41/dg17/dfffffdg113/dffffffffdffdfffffdg47/dg35/dg34/bg23/bfffffbg23/bg11",
  "/bg24/dfffffdg10/bffffffdg58/bffffffdfffffdg35/dg41/dg17/dfffffff"]

/-- Packed bitset 44 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask44 : Nat := sunMask% [
  "g19/bfbfffbfbg21/bg37/bfffffbfffffffffbfffffbfffffbg17/bg17/bfffffbg185/dg29/dffdg29/d",
  "ffdg14/dg122/9g14/dff9g17/bfffff9ffdg20/bffffffffdg17/dffbg11/bg11/bfbg21/bfffffffbg41",
  "/bg557/bg15/dfbdffdg17/dfbg17/bg29/bdfffffdfffffdg125/dg23/dg53/dfffffdffffffffbfbg17/",
  "bg23/bfffffbfffffbg17/bg11/bg24/dg11/dfffffdfffffdg23/dg53/dg94/bg30/dffffbdg10/bfffff",
  "fdg52/bfffffbg12/dg20/bffdg11/dffffffffbffdg29/dg17/dfffffff"]

/-- Packed bitset 45 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask45 : Nat := sunMask% [
  "g406/dg17/dg137/dg59/dg17/dfffffdg671/dg22/dg54/dfffffdg125/dg23/dg41/dg17/dg119/dg11/",
  "dfffffdfffffdg77/dg23/dg22/dg53/dffffffdg17/dfffffdg17/dg71/dg23/dg11/dg41/dg16/ddffff",
  "fff"]

/-- Packed bitset 46 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask46 : Nat := sunMask% [
  "g19/bg29/bg53/bg29/bg23/bg47/bg137/dffffffffdffdg17/dg32/dffdg152/dff9g23/9fffffbg26/d",
  "g14/9fffffbffdg20/9g11/dg11/dg11/bg608/dg11/dg53/dg23/dg125/dg23/dg41/dg137/dg11/dffdf",
  "fdfffffdffdg74/dfffffdg101/dg17/dfffffdg17/dg65/dfffffdg23/dg11/dg41/dg25/"]

/-- Packed bitset 47 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask47 : Nat := sunMask% [
  "fffffffbg11/bf7fffbf7g21/bfffffff7fffbg25/7g15/bffffffffeg23/eg53/efffffeg11/efffffeg1",
  "16/dg11/dg23/dffcffdffcg11/dg17/dg17/cg116/df5eg17/dg26/dfdcg11/cg11/dfffffcfffffeg10/",
  "5dffffffffbf7g15/bf7fffbg17/bg17/bg26/eg17/eg260/bg17/bg17/bg245/bf7ffffffeffffffff9f7",
  "dff9f5g15/9fdcg10/5g35/dffffffdff9ffcffffffffbfffffbfffffbffffffffeg58/7g12/eg10/7g12/",
  "dffff7dg17/dffff5fffffdfffffdg41/5dffffffffbf7g17/7fffbf7g29/7g29/7g11/7fffbfffffdffcf",
  "fdg11/dffdfffffdg11/dffdffcfffffcg35/eg14/dffcfffffefffffeg11/dg22/dcffffdcffffdg30/eg",
  "10/defffffcffffffffdffffffffdffdf7dg17/dffdg55/7dg11/cfffffefffffdffffffffbfdcg11/dfff",
  "ffcffbfdcffffdg15/bfffffbffdg16/dcfffffef"]

/-- Packed bitset 48 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask48 : Nat := sunMask% [
  "fffffffbg11/bf7fffbf7g21/bfffffff7g45/bg239/dg23/dffdffdffdg29/dg17/dg116/dg20/dg26/df",
  "fdg29/dg16/7dffffffffbf7g15/bf7g629/7g15/df7dffdf7g15/dffdg10/7g42/dfffffdffffffffbfff",
  "ffbfffffbg104/dg23/dg59/dffffffffbf7g17/7fffbf7g29/7g29/7g11/7fffffffffdffdg14/dffdfff",
  "ffdg14/dffdfffffdg53/dg23/dg29/dg53/dg17/dffff7dg17/dg58/7g12/dg20/bffdg17/dffbffdg20/",
  "bffffffffdg17/dfffffff"]

/-- Packed bitset 49 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask49 : Nat := sunMask% [
  "g21/7fffff7g342/cfffffeg29/dg17/cg119/eg17/dg29/cg11/eg17/cg17/dg10/7g17/7g66/eg562/7g",
  "17/7dffff7g18/dg53/dfffffdg101/eg10/7g18/dg77/dg10/7g17/7fffff7g59/7g24/dg17/dfffffdg1",
  "7/cfffffcg53/efffffefffffeg41/cg35/eg11/eg28/7dg77/dg11/cg23/cg17/cfffffcg47/cfffffff"]

/-- Packed bitset 50 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask50 : Nat := sunMask% [
  "g370/dg53/dg118/dg18/dg28/ddg29/dg16/ddg677/dg22/ddg10/dg35/dffffffdfffffdg125/dg23/dg",
  "59/dg119/dg17/dfffffdg77/dg23/dg22/ddfffffdg46/dffffffdg17/dfffffdg17/dg71/dg22/ddg11/",
  "dfffffdg35/dg17/dfffffff"]

/-- Packed bitset 51 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask51 : Nat := sunMask% [
  "g20/bg11/bg35/bg17/bg17/bg343/dfffffdg41/dg94/dfffffdg35/dfffffdg562/bfffffbg12/dg16/b",
  "dfffffdg10/bg30/dffffbg23/bfdfffffffffbffffffdfffffddfffffffffbdg42/dfffbg127/dg15/bff",
  "fffffdg11/dfffbg25/dg17/dg34/dg23/dfffffdg41/dg30/dfffffdg17/dg59/dg15/bfffffbfdg10/dg",
  "11/ddffffddg33/bg12/dg24/dfffffdg17/dg23/dg17/dg23/dg28/ddfffbffffffddfffffdfffbfffffb",
  "g19/dfffffdg10/dffffffdfffbfff"]

/-- Packed bitset 52 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask52 : Nat := sunMask% [
  "g591/dfffffdg41/dg599/dfffffdg41/dg53/dg11/dg42/dg131/dg23/dg41/dg17/dg137/dfffffdg77/",
  "dg23/dg10/dg11/dg53/dg24/dfffffdg17/dg23/dg71/dg11/dg35/dfffffdg17/dfffffff"]

/-- Packed bitset 53 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask53 : Nat := sunMask% [
  "g591/dg41/dfffffdg581/dg23/dg41/dg53/dg11/dg515/dg11/dfffffdg47/dg143/dg80/"]

/-- Packed bitset 54 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask54 : Nat := sunMask% [
  "g1238/bdfffffdg41/dffffbg48/dg11/dg214/bg78/dg23/dfffffdg41/dg149/dg11/dg53/dg148/bg17",
  "/bfffffbg47/bfff"]

/-- Packed bitset 55 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask55 : Nat := sunMask% [
  "g448/dg1079/dg23/dg41/dg17/dg58/dfffffdg156/dg34/dg11/dg53/dg24/dg23/dg41/dg23/dg109/"]

/-- Packed bitset 56 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask56 : Nat := sunMask% [
  "g109/bg17/bg59/bg17/bg137/dffffffffdffdg17/dg32/dg29/dg11/dfffffdg86/bbfdg14/9bfdfffff",
  "fffbffffffffdffffffff9fffffbffffffbg10/bffffffffdg14/9ffdffbffdg20/bg35/bg53/bfdg15/bb",
  "dfffffdfffbfffffffdfffffdfffffdfffbbg11/bffffffdfffbfffffffdg15/bg116/dg11/dfffffdffff",
  "ffffbffffffffdffffffffbfffffbg44/dffbffdg21/bfffffbg23/bg53/bffff9bdg16/bfffffbg16/dff",
  "fffdbdfffbbdffffbfffffbg18/dfffffffff9fdffffbfffffbg17/bfffffbg55/dg17/dfffbfdg32/bg17",
  "/bfffffbg68/dfffbg19/dfffffffffbfffffbg25/dg17/dg119/dg11/dff9bfdfffbfdffdg18/bffffbbg",
  "16/bffffffffdfffbg19/dfffffdg17/dg10/dg11/dg29/dffffffdffffdg11/dg24/dfffffdg17/dg15/b",
  "fffffbg19/dfffbg19/dffffddg23/dffffdfffffddg34/ddfffffdffffdg11/ddfffffdf"]

/-- Packed bitset 57 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask57 : Nat := sunMask% [
  "g544/dg35/dg41/dg23/dg592/dg35/dg11/dg90/dg23/dg125/dg23/dg41/dg137/dg11/dg11/dg53/dg2",
  "3/dfffffdg40/dg41/dg11/dg24/dg23/dg65/dfffffdg23/dg10/ddg41/dffffdg11/dffffffff"]

/-- Packed bitset 58 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask58 : Nat := sunMask% [
  "g562/dg17/dg41/dg17/dfffffdg592/dfffffdg41/dg90/dg17/dfffffdg125/dg23/dg41/dg17/dg131/",
  "dfffffdfffffdg77/dg23/dg10/dg11/dg53/dg24/dfffffdg17/dg65/dg29/dg10/ddg41/dg17/dffffff",
  "f"]

/-- Packed bitset 59 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask59 : Nat := sunMask% [
  "g448/dg929/dg149/dg23/dg41/dg17/dg131/dg89/dg46/dg53/dg24/dg23/dg41/dg23/dg109/"]

/-- Packed bitset 60 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask60 : Nat := sunMask% [
  "g187/bg17/bg137/dg11/dg92/dg110/dg29/dg12/bg19/dg23/dg20/bg35/bg71/bbffffffdfffbg13/df",
  "ffffffffbbg11/bffffffdfffbg185/bfffffbg72/bg83/bg52/dg47/bg36/bg55/dg21/bfdg32/bg17/bg",
  "74/dfffbg19/dfffffffffbfffffbg25/dg149/dff9bfffffbffffdg23/bbg16/bffffffffdfffbg19/dg4",
  "6/dg36/dffffdg11/dg24/dg23/dg21/bg23/bg19/dg109/"]

/-- Packed bitset 61 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask61 : Nat := sunMask% [
  "fbfbbffffbbbfffffffbbfbbffbbbbfbffbg14/bfbfffbbbbbfffffffbbbfbfbfbbbfffffffffbbbffffff",
  "fbffbbfbffbbbd99bff999b9dfdffd999db9ffd9b9f9f9b9dffffdddfffd99b9fdbbbfbbbfbbbbf9b9f9ff",
  "ffffdddffd9fb9bbffffff9999ff999fb9bbfbbbfbbfbbg15/bfbbbfbfbg12/bbfbffbbbbbfbfbbbbbfbff",
  "bbbfbfbffffffbfbbbbfffffffbbbbbbbbfbbbd999dfd999fffffffbd9f9dffb99dbdf9bdfffdddfffdfdf",
  "df9fdffbbbfbfbfffbdb9fdbff99dfddfddbfb99dffffffffd9bdbd9f9dbbbbbbf999dbdfdfdd999d99df9",
  "9f99dfb99dfddfdddfdfd99b9fdbbbbbbbfbbbb99b9d9bbfbbfdddfdd9fb999ffffff9999b9999f999b999",
  "dffffffdddfdf9d9d9ddf99fd99f99ddfdfddddfdfd99b9ffbbbbbfbfbbbf99b9dd9fd99ddddfdd9fb99df",
  "fffff9999bf999f9dffffffffb9f9ddfffdb9bdf9dfb9f99dfdf9dffdfdddfdfdd9b9fdbbbffbbffffbbfb",
  "bfb9bf9f9dffffd9fb9f9g12/b9bff9g108/99b999f99999dddfdd999dd9dfb99999f9f9dfddddddfdfdff",
  "ffffbfbbbbbfbbbb99b9dfffdfddffffff9fb9fdffffff9999f9999f9b999f9bf9bf99dddfdddddfdfffff",
  "fffbff99dfdfddfffffdf9fffdbbffbbbfbfbb99ffd99fdf99ffffff9fff99ffffffffdffd999fd99f999f",
  "ffdddddfdfdf9f9d99fff9999ff999dfdfdddffdfdbffffdffbbbbbfbbfb9fb9d99fd99bdfdfdd9ff9bbff",
  "ffffffddfdbfbfbffddddfffddddfddfddddffffffdddg13/ddfdfdddfdfdg12/ddffdddfdfddfddfdddff",
  "dddffffffddfdfdffffffd999dff9999fdfdfdfffffffdf999fddfddfdfdddfddfdffdfb9fffbfbbfffbbf",
  "fffffffdbd9dffddfdfdfb99ffffffff999bfd99f9ff9db9ff9db99dddffd99df99dfdb99d9fb9ddfdfddd",
  "dfffdb9fbfdfbfbbbffffffb9fbd9ffffffdddfdd9ffb99ffffffdddfff99df999bff99fbdf99ddffdf999",
  "ff9ffffff99ff99ffdfdfdffffd99bffdbbbfbbbfbfbfddfffd9fdf9fdddfdd9fff99fffffff9bfb99b9f9",
  "g109/9bf999fdf999ddffddb9bd99ffb99999f999fffdddddfdff9fb9fdfbbbbbbffbfb99f9f99bf999ddf",
  "fdd9fb9b9fffffffbb9bb99ff99999f9ff9999fddffdfb99dffdf999f99f99fffdddfddffff99ffffbbfbb",
  "fbffbbf9bb9dfbbd99fdddfdf9fb9ffffffff9f99bf999fdffffffffb9999ffdfdf9bdd99ffffff9bfb99d",
  "fffddfffdfd9bbffdbbbfbbbfbbbbffffff9bd9f9dfdffd9fb999ffffffbb99bffbdf99ddfdddfdfdddddf",
  "fddfdfddfdfffdfddfddddffddfddfdfdg18/ddffdddffddddfffdddffddfffffffddfdfddfffdd"]

/-- Packed bitset 62 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask62 : Nat := sunMask% [
  "fbfbbg14/bffbffffffffbg17/bfbg15/bg19/bfffffffffbg29/bg29/9fffffbfffffffbfff9g11/dffff",
  "fff9fffffffff9f9g38/bbfbg23/bffbffbfffffffffbg10/bffbg14/bfffbfffffdg17/dg16/ddffffdff",
  "fffdg35/dg18/dg121/dfffdg23/dfffffffdfffffbfffffbfffffdfffdfdg23/bfffff9fff9g13/dfffff",
  "bg14/dg11/dffffffffbfffffbg11/dffbffdfffffbff9g129/bffbg13/bbffffffffbg25/bg11/bbg34/b",
  "fffbfddg11/dffffddg11/bg17/9fffffbg10/dbffffdfffbfffffffdg17/dfffffbfffbfffffffdfffdf9",
  "fff9fffffbg11/dfffffffbg17/9fffffffffbfdfffdf9g17/bfffbffdffdg11/dg28/dffddg22/dffffff",
  "dffdfdffdffffffffddfdg59/bg11/bg11/bg11/bg23/b9fffffffdfffff9fff9g10/bffdfffdfffffffbf",
  "fbfffffbffffffffbfffdfffffffdfffdffffbg14/bfff9fffffdfffffffddffdfd9g11/9ffffffffdffff",
  "ffff9g16/ddffffdfffbfdfffdfdg17/dfff9g109/bbfbffffffffddfffffdg10/99fdfffffdg11/bfffbf",
  "bfffffffff9fffffbffffddffff9ff9g11/9fffffffffdg11/dffffb9g10/b9fbfffffdffffffffb9ffffb",
  "bfbffbffbffbbfffffbfffffdffffbff9ffffffffbff9ffbg21/dfdfffdfffffffdffbffffffdffffdffdg",
  "14/bffffffffdffbffffffffdff9g11/9ffffff9fddg17/dffdffffffffdg34/ddffdfffffffdfffdfdg11",
  "/ddffffdfffdf"]

/-- Packed bitset 63 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask63 : Nat := sunMask% [
  "fffbg47/bg35/bg87/dg19/dg80/bg12/bg10/bg17/bfffbfffffdg17/dg83/dg121/dfffdg23/dfffffff",
  "dfffffbfffffbfffffffffdfdg23/bfffffdfff9g13/dfffffbg26/dffffffffbg20/bffdfffffbffbg146",
  "/bbffffffffbg38/bg40/dg17/dg53/dg11/dg17/dfffffbg47/bg17/bg17/bg17/bg50/dffddg29/dffdg",
  "88/bg23/bg60/dfffffffbg17/bg15/dg19/bfff9fffffdfffffffddffdfd9g20/dffffffffdg17/dffffd",
  "fffffdfffdfdg17/dfff9g121/dg38/bg32/9ff9g50/bg17/bfffffbfffffbfffffbg17/bg11/bfffffbg2",
  "1/dfdfffdg10/bffffffdg22/bffffffffdg11/dff9g11/dffffffdg23/dg47/dg11/dg23/df"]

/-- Packed bitset 64 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask64 : Nat := sunMask% [
  "fffbbg17/bg28/bg35/bg69/dg13/bfffdg19/9g50/bg29/bg12/bg10/bg17/bfffbfffffdg17/dg22/dff",
  "fffdg54/dg121/dfffdg23/dfffffffdfffffbfffffbfffffffffdfdg23/bfffffdfff9g13/dfffffbg26/",
  "dffffffffbg17/dffbffdfffffbff9g129/bg26/bg37/bbg34/bfffbfdg17/dg53/dg11/dg17/dfffffbg1",
  "1/dfffff9g29/bg17/bg11/dfffffdg17/bffffffdffdg11/dg28/dg26/dffffffdffdfdffdg83/bg11/bg",
  "11/bg38/bg21/dfffffffbffbg18/dg16/bg14/bfff9g13/ddffdfddg20/dg26/dffffffffbfdfffdfdg17",
  "/dfff9g218/dg11/dfffffdg28/b9ffffbbffffbffbffbbfffffbfffffdffffbff9ffffffffbff9ffbg21/",
  "dfdfffdg17/dfffffffdg14/bffffffffdffbffffffffdff9g11/dffffffdfdg21/dg47/dfffffffdfffdg",
  "13/dfffffdfffdf"]

/-- Packed bitset 65 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask65 : Nat := sunMask% [
  "fffbbg14/bffbffffffffbg17/bfbg15/bg19/bfffffffffbg29/bg29/9g13/bfff9g11/dfffffff9fffff",
  "ffff9f9g39/bg31/bfffffffffbg13/bg24/dg17/dg22/dfffffdg35/dg18/dg149/dg65/9g46/dg29/bg1",
  "1/bg129/bg65/bg38/bg32/bg17/bfffffbg11/bg44/bg11/dfffff9fffffbg11/dg41/dg23/bffdffdg40",
  "/dg33/dffdffffdg83/bg66/9g17/dg65/9fffffdffffffffdffdffdg11/dffffffffdffffffffdg17/dff",
  "ffffffbfffffdg136/bfffffffffdfffffdg11/9g19/bg15/9fffffbg13/9g11/dfffffffffdg17/9g11/9",
  "g17/9fffffbg11/bfffffbg50/dfffffdg17/dffffdg17/bg11/bg11/9g11/9ffffff9ffdg29/dg65/dg10",
  "/"]

/-- Packed bitset 66 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask66 : Nat := sunMask% [
  "fbfbg15/bg11/bg17/bfbg15/bg19/bfffffffffbg29/bg29/9g13/bfff9g19/9fffffffff9f9g38/bbg28",
  "/bffbfffffffffbg10/bffbg24/dg35/dg65/dg149/dfffffffdg21/dfdg23/bfffffdfffdg19/bg26/dg2",
  "6/dffbffffffffbffbg146/bbg47/bg40/dg17/dg12/bg17/bfffffbg11/bffffdg11/dg17/dfffffbg17/",
  "9g21/dfffffffbg29/dfffdfdg68/dffddg29/dffdg76/bg11/bg23/bg38/bg21/dfffffffbg33/dg23/df",
  "ffffdffffffffdffdff9g20/dffffffffdg17/dffffdfffffdfffdfdg134/bg47/bg32/9ff9g11/dg38/bg",
  "17/bg11/bfffffbg17/bg11/bg27/dfdg21/dg22/bffffffffdg11/dff9g11/9ffffffdffdg17/dg47/dg4",
  "0/"]

/-- Packed bitset 67 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask67 : Nat := sunMask% [
  "g10/bffffffffbffbffffbbg20/bfbg15/bg19/bbffffffffbffffffffbfbdfdbffbffbfffffffbbffbfff",
  "f9bffdg11/dffffb9g10/bffbfff9g16/bff9bfffffffb9f9ffbfffbffbfbfffbg22/bg23/bfffffbffbff",
  "bffffffbfbffffffffbffbfffffffffbfbffbffffffffddg14/dffdffffddffdfffffffdfffffdfffdfdg1",
  "5/dg19/dg18/dg125/dfbffffffffbffbg17/bffbffbfffffbffbg18/dffffb9fffffffbffbffbfff9g13/",
  "ddffffb9fdffffffffbdg11/dfdffffffffbbffffbfffffbfffffdffbffdfffff9ff9g236/ddffbffbffbf",
  "fdffffddg29/9fffffbg10/dbffffdfffbfffffffdg17/dfffffbfffbfffffffdfffdf9fff9fffff9g11/d",
  "fffffffbg17/dfffffffffbfdfffdfdg17/bfffbffdfddffffffffdffdg26/dfdg26/dfffffffffdfdffdd",
  "fffffffddfdffffffffdffdffffffbfdfffdfffffffdfff9fffffffdffddffffdg17/bg18/dfdfff9g10/9",
  "ffdfff9ffffffffbffbfddffff99fffffffbbffdfbffdfffdfffffffb9fbfffbfbffffffffb9ffdg16/b9f",
  "ffffffddffff9fff9fdg11/ddffdfddg11/dffffffffdfffffffdg17/ddffffffffbfdfffdfdg12/dffffd",
  "fff9g109/dffdffffffffddfffffdfdfffffdfffdg35/dg10/dfffffdffdg14/dfffffbg11/dfffffbffff",
  "fdff9fffffbfffffdffffffff9fffffbffbffbffbff9g11/dfffff9ff9ffffffff9ff9ff9g21/dfdffddff",
  "fffffbffbffffffdffffdff9fffffbffffffffbffffffffdffbffffffff9ff9ffffffffbff9ffffffdfdff",
  "fdg19/dfffdfffffffdfffdffffdg20/dfffdfffffffdfffdffffddfffffffdffdffdfffdf"]

/-- Packed bitset 68 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask68 : Nat := sunMask% [
  "g10/bg11/bg28/bg35/bg69/dg17/dg47/bg65/bg56/dg22/dfffffdg35/dg18/dg163/bfffffbg45/9g13",
  "/dfffffbg35/bfffffbfffffbfffffdffbffdfffffbff9g236/dg17/dg53/dg11/dg17/dfffffbg11/dfff",
  "ff9g29/bg29/dfffffdg17/bffffffdffdg11/dg28/dg36/dfdffdffffffffdffdg18/bg17/bg34/bg35/b",
  "ffffffbg11/bfdfffff9g14/bffdfffdfffffffbffbfffffbg12/dg16/bffffffffdfffffbfff9g13/ddff",
  "dfddg20/dfffffffdg18/dffffffffbfdfffdfdg17/dfff9g235/bg14/bg14/bfffffbffbffbffbg20/bff",
  "9ffffffffbff9ffbg21/dfdfffdg10/bffffffdffffdffdg23/dg11/dff9g11/dffffffdfdg77/dg17/dff",
  "fffdfffff"]

/-- Packed bitset 69 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask69 : Nat := sunMask% [
  "g19/bg29/bfbg35/bg21/dfffffbg41/9g17/9g167/dg29/dg56/dg139/bg23/bfffffbg41/bfffdg88/bg",
  "362/bg29/bg53/bg158/dg17/bg18/dg16/9ffffffdg19/bg14/bffffffdfffffffbffbfffffbffffffffb",
  "g20/bg14/bg21/dg23/dg41/dg23/dg250/bg23/bfffffbg23/9g11/9g24/dfffffdfffffffbffbffffffd",
  "fffffffbfffffbg29/bg11/bffbffffffdg41/dg41/dffffdg11/dffffffff"]

/-- Packed bitset 70 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask70 : Nat := sunMask% [
  "g19/bfffffffbg21/bfbg35/bg39/bg29/bg17/bg29/bg137/dg11/dg17/dg17/dg38/dg136/bg23/bg30/",
  "dg16/bffffffdg20/bg11/dg11/dfdfffffffffbg19/bg11/bg285/bfffffbg11/bg56/dg23/dg41/dg26/",
  "dg11/dg31/dg41/dfffffffffdfdg24/dg28/dg17/bg18/dg16/9ffffffdg14/dfffff9g20/dffffffff9f",
  "bfffbg31/bfffffffffdg26/dg23/dg41/dg146/dfffffdg11/dg35/dg127/dg11/dg24/dg23/dg22/bg23",
  "/bg11/bffffffdfffffdg35/dg29/dg11/dffffdg11/dffffffdf"]

/-- Packed bitset 71 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask71 : Nat := sunMask% [
  "g19/bffbffffbg21/bfbg35/bg39/bfffffffbg21/9g13/bfff9g19/9fffffffff9f9g155/dfffffdfffff",
  "dg35/dg18/dg215/9g20/bg11/dg13/dfffffffffbg19/bg11/bg285/bfffffbg11/bg44/bg11/dfffff9f",
  "ffffbg11/dg41/dg23/bffdg43/dg41/dg36/dg11/bg34/bg18/dg16/bffffff9g41/dg10/bfffffbg29/b",
  "g36/dffdg11/dffffffffdg26/dffffffffbfffffdg328/dg11/dg24/dfffffdg17/dffffdg17/bg11/bg1",
  "1/9g11/9ffffffdg109/"]

/-- Packed bitset 72 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask72 : Nat := sunMask% [
  "g127/bfffffffbg21/bfbg11/bfbfffffbg15/bfffffffffbfbfffbfffbg127/ddffffffddffdfffffffdf",
  "ffffdfffffdg15/dffffffffdfffffdffffdg16/dfdg15/dfdfffddffffd9fffffffbfffdfffffdfffffbf",
  "ffffbfffffbfbfffffbfffbffffdg17/d9fbfffffbff9bdg21/9bg10/dfdg10/bffffbbffffbfffffffdff",
  "fffffffdfdg15/bbffffffdg20/bffffffb9fffdg11/dfdfff9b9fffbbg11/bffffff9g10/bbg15/bbg220",
  "/bffdfffffffffdfdfffdg10/bfffbffffdffffffffbfffffbg14/dffffffbg20/dffffb9fdg17/dfff9ff",
  "fffffdfffffffffdfdg27/bfdfffffdbffdfdg15/dfffffbg52/dfdg15/dg19/dg22/9bg10/dfdffffffff",
  "f9fdg21/bbfffffbfffffbg16/dfdfffbg12/bffff9fdff9dbfffffffffdfffff9dffbfffffffbffffffdf",
  "fffdfffff9fbfffbg31/bfffffffffddffffbfffbg16/dff9dg10/9fffbffdfdffffffff9bfffffbfffffb",
  "ffffdg12/dfdg14/dfffffb9g114/bfffffffffdfffffdbdfbffb9fff9g18/bbfffbbbg13/bfbfffbfffff",
  "fffb9g19/bf9ffdffffffffdg17/9g11/dfffff9fffffbg14/dffbffffffdfdffffdg10/ddfffbdfdg15/d",
  "fdffffdfbg11/bffffdffffdg16/bbfbfffffffff9fbffdfffffb9g10/99ffffdfdbfdg29/dfffffffdg35",
  "/dg11/dfffffffffdfdffffffff"]

/-- Packed bitset 73 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask73 : Nat := sunMask% [
  "g135/bg21/bg13/bg23/bfffffffffbfbg143/ddg16/dg30/dg10/dg18/dg112/bdg35/dg10/bg47/bffff",
  "ffdg20/bg11/dg13/dfffbfffffbg19/9g11/bg240/dg11/dg14/bffffffffdffffffffbfffffbg14/dg32",
  "/bffdg17/dg11/dg11/dg35/dfffffdg92/dg19/dg36/dg11/dg28/bfffffbg18/dg16/bg132/dff9g11/9",
  "ffffffffdffffffff9g17/dg14/dg20/bg115/bg15/dfdfffff9fff9g19/bfffffbg29/9g21/9ffdg26/9g",
  "17/9fffffbg14/dffbffffffffdg20/bffdg17/dg23/dffffdg17/bg11/9g11/9g11/9ffffffdffdg29/dg",
  "65/dg10/"]

/-- Packed bitset 74 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask74 : Nat := sunMask% [
  "g127/bfffffffbg21/bfbg11/bg23/bfffffffffbg137/dffffffffdffdg50/dg136/bdg35/dg10/bg30/d",
  "g16/bffffffdg20/bfffffffbfffdg17/bfbfffbg19/9g11/bg240/dg11/dg14/bffffffffdffffffffbff",
  "fffbg14/dg32/bg20/dg11/dg11/dg35/dfffffdg74/dfdg35/dg36/dg11/dg28/bfffffbg18/dg16/bfff",
  "fffdg20/bg11/bg17/bfffffbg47/bg20/dg23/dg41/dg152/dg11/9g23/bg17/bg38/dg82/dg11/dfffff",
  "fdg17/dg23/dg22/bg23/bg11/bffffffdg40/dg35/dg11/dg11/dffffffff"]

/-- Packed bitset 75 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask75 : Nat := sunMask% [
  "g135/bg23/bg11/bg23/bfffffffffbg137/dg11/dg92/dg131/dg10/bfffffbg24/dg16/bffffffdg20/b",
  "fffffff9fffdg17/9fffffbg31/bg15/bg236/dg14/bffffffffdffffffffbfffffbg14/dg32/bffdg21/b",
  "g47/bg35/bg52/dg37/dg46/bg30/bg24/dg16/bg39/bg71/bg20/dff9g11/9ffffffffdffffffff9bffff",
  "fbg25/dg14/dfffffbg132/bfffffbg28/bbg29/bg103/dg41/dg23/dg21/bbg11/bg10/bbg11/bffffffd",
  "g109/"]

/-- Packed bitset 76 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask76 : Nat := sunMask% [
  "g135/bg23/bg11/bfbfffffbg15/bfffffffffbfbg143/dg17/dg41/dg55/bg65/bfffffbffbbdg21/bg13",
  "/dg58/bffffffdg20/bffffffbbfffdg17/bbbfffbg12/bffffff9g10/bbg15/bbg223/dg11/dg14/bfffb",
  "ffffdffffffffbfffffbg14/dg32/bbfdg21/bg47/bg35/bg52/dg17/dg19/dg22/bg13/dg11/dg21/bbff",
  "fffbfffffbg18/dfffbg12/bg31/bg83/bg16/dff9g11/9fffbffffdffffffff9bg16/dg14/dg20/bbg131",
  "/bdffffbdfffbg24/bg14/bg14/bdg19/bfdffdg26/dg11/dfffffdg20/dg11/dg41/dffffffbg11/bffff",
  "dffffdg16/bbfbfffffffff9g10/b9g11/9ffffffdbfdg29/dg43/dg11/dfffffffffdfdffffffff"]

/-- Packed bitset 77 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask77 : Nat := sunMask% [
  "fbfbg15/bbfffffbbfffbg17/bfbfffbbg10/bbg18/bfffffffffbg24/dg11/d9g21/9fbg11/bfff9g12/d",
  "ffffff9fffffffff9d9fff9dg34/bg31/bfffffffffbg13/bfffffffffbfbg10/dfdg15/dffffffddg11/d",
  "ffffdg30/dfffffdffffdg10/ddffffdfdg15/dfffff9fffff9g29/bg41/dfffff9fdfff9bdg21/9bg10/d",
  "fdfffffffffbfffffbg13/dfffffdg21/bbffff9fdg20/bg11/dg13/dfffbbbfffbg12/bffffff9g10/bbg",
  "15/bbg112/9bg16/99dffffbdfffdffffffdffffffdg10/bfffffbffff9bg17/bg10/dddffff9ffffbbfdf",
  "ffffffffdfdfffdg10/bffffffffdffffffffbfffffbffffffbffffbffdg27/dffffb9fdfffbg13/dfff9f",
  "ffffffdfffffffffdfdg27/bfffffffdfffdfdg15/dfffffbg31/dg20/dg17/dffdg11/dffffdg22/9g11/",
  "dfdfffffffffdbdg21/bbg11/bg16/dfdfffbg23/dg17/dg17/dfdg39/dfdg15/dg13/dg11/dff9dg10/9f",
  "fffffffdffffffff9bg11/bffffdg14/dg20/b9g114/bg16/bdfffff9fffbg18/bbffffbg10/bfffffbf9g",
  "10/b9g11/dfffbfffff9dfdg11/dff9dfffffdfdff9g17/9fffffbg11/bffdffbffffffdfdg15/dffffbff",
  "dg17/dg23/dffffdg16/bbg11/9ffffdfffffb9g10/99ffffffdffdg17/dg11/dg65/dg10/"]

/-- Packed bitset 78 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask78 : Nat := sunMask% [
  "fbfbg15/bg11/bg17/bfbfffbg11/bg19/bfffffffffbg37/dg21/9g13/bfff9g19/9fffffffff9f9g39/b",
  "g31/bfffffffffbg13/bfffffffffbfbg12/dg23/dg11/dg35/dg142/bg95/bg27/bg11/dg13/dfffbffff",
  "fbg19/bg11/bg147/bfdfffffffffdg35/9g71/bg17/bfffffbg11/bg56/dg11/dg11/dg35/dfffffdg74/",
  "dg109/bg11/bg84/dg41/dg29/dg11/dff9g11/dffffffffdffffffffdg17/dg14/dg136/bg17/dfffffdg",
  "23/bg35/9g11/dg132/dg23/dffffdg17/bg23/9g11/9fffffffffdg17/dg11/dg76/"]

/-- Packed bitset 79 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask79 : Nat := sunMask% [
  "fffbg15/bfffffffbfffbg17/bfbg35/bg47/9g21/9g13/bfff9g19/9fffffffff9f9g39/bg31/bfffffff",
  "ffbg13/bfffffffffbfbg35/ddg11/dffffdg30/dg10/dg18/dg112/bdg35/dg29/dg28/bffffffdg20/bg",
  "11/dg13/dfffbfffffbg19/9g11/bg267/bg17/bfffffbg11/bg56/dg11/dg11/dg35/dfffffdg74/dg17/",
  "dg19/dg36/dg11/dg22/bg11/bg18/dg137/dg11/dff9g11/9ffffffffdffffffff9g17/dg14/dg136/bg1",
  "7/dfffff9fffbg19/bg15/bfffffbg13/9g11/dfffffffff9g17/9g11/9g17/9fffffbg11/bfffffbg50/d",
  "g23/dffffdg17/bg11/9g11/9g11/9ffffffdffdg17/dg11/dg76/"]

/-- Packed bitset 80 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask80 : Nat := sunMask% [
  "fffbg16/bffffffbg23/bffffbg11/bg18/bg47/bg23/bg11/bg23/bfffffffffbfbg143/ddg11/dffffdg",
  "30/dfffffdffffdg11/dffffffdg111/bbdg21/bg13/dg15/bg42/bffffbfdg20/bg11/dg13/dfffbbbfff",
  "bg12/bffffff9g11/bg15/bbg221/bfdg11/dg14/bffffffffdffffffffbfffffbg14/dg32/bbfdg17/dff",
  "fbfffffffdg11/dg27/bfffffffdfffffdg21/bg52/dg17/dg19/dg22/bg13/dg11/dg21/bbg11/bg18/dg",
  "149/dff9g11/9ffffffffdffffffff9bg11/bffffdg14/dg20/bbg138/dfffbg24/bg30/dg11/dffffffff",
  "fdffdg11/dffdg11/dg17/dg20/dg11/dg23/dg17/dg23/dffffdg16/bbg11/9g11/9g11/9ffffffdffdg1",
  "7/dg11/dg65/dg10/"]

/-- Packed bitset 81 in the quad geo1r01neg y certificate. -/
noncomputable def certificateQuadGeo1R01NegYMask81 : Nat := sunMask% [
  "fbfbg23/bfffbg17/bfbfffbg11/bg19/bg47/bg21/bfbg11/bfffbg19/bfffffffffbfbg39/bg31/bffff",
  "fffffbg13/bg11/bg12/dg23/dg11/dg35/dfffffdg23/dg112/bg95/bg39/dg13/dfffbfffffbg19/bg11",
  "/bg240/dg11/dg14/bffffffffdffffffffbfffffbg11/bffdg35/dg17/dg11/dg11/dg35/dfffffdg74/d",
  "g37/dg47/bg23/bg168/dg11/dffdg11/dffffffffdffffffff9g17/dg14/dg160/9fffbg19/bg15/bffff",
  "fffbg11/9g11/dg12/dg11/dg11/dg41/dg11/dg23/dg17/dg23/dffffdg17/bg11/9g11/9g11/9ffffffd",
  "ffdg17/dg11/dg76/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R01NegYMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R01NegYMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R01NegYMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R01NegYMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R01NegYMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R01NegYMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R01NegYMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R01NegYMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R01NegYMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R01NegYMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R01NegYMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R01NegYMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R01NegYMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R01NegYMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R01NegYMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R01NegYMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R01NegYMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R01NegYMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R01NegYMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R01NegYMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R01NegYMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R01NegYMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R01NegYMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R01NegYMask23
private noncomputable def m25 : Nat := certificateQuadGeo1R01NegYMask24
private noncomputable def m26 : Nat := certificateQuadGeo1R01NegYMask25
private noncomputable def m27 : Nat := certificateQuadGeo1R01NegYMask26
private noncomputable def m28 : Nat := certificateQuadGeo1R01NegYMask27
private noncomputable def m29 : Nat := certificateQuadGeo1R01NegYMask28
private noncomputable def m30 : Nat := certificateQuadGeo1R01NegYMask29
private noncomputable def m31 : Nat := certificateQuadGeo1R01NegYMask30
private noncomputable def m32 : Nat := certificateQuadGeo1R01NegYMask31
private noncomputable def m33 : Nat := certificateQuadGeo1R01NegYMask32
private noncomputable def m34 : Nat := certificateQuadGeo1R01NegYMask33
private noncomputable def m35 : Nat := (sunMask% ["g670/bg71/bg599/bg191/bfffffbg65/bg473/bg79/"])
private noncomputable def m36 : Nat := certificateQuadGeo1R01NegYMask34
private noncomputable def m37 : Nat := certificateQuadGeo1R01NegYMask35
private noncomputable def m38 : Nat := certificateQuadGeo1R01NegYMask36
private noncomputable def m39 : Nat := certificateQuadGeo1R01NegYMask37
private noncomputable def m40 : Nat := certificateQuadGeo1R01NegYMask38
private noncomputable def m41 : Nat := certificateQuadGeo1R01NegYMask39
private noncomputable def m42 : Nat := certificateQuadGeo1R01NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo1R01NegYMask41
private noncomputable def m44 : Nat := certificateQuadGeo1R01NegYMask42
private noncomputable def m45 : Nat := certificateQuadGeo1R01NegYMask43
private noncomputable def m46 : Nat := certificateQuadGeo1R01NegYMask44
private noncomputable def m47 : Nat := certificateQuadGeo1R01NegYMask45
private noncomputable def m48 : Nat := certificateQuadGeo1R01NegYMask46
private noncomputable def m49 : Nat := certificateQuadGeo1R01NegYMask47
private noncomputable def m50 : Nat := certificateQuadGeo1R01NegYMask48
private noncomputable def m51 : Nat := certificateQuadGeo1R01NegYMask49
private noncomputable def m52 : Nat := (sunMask% ["g591/dg47/dg701/dg539/dfffffdg47/dg143/dg80/"])
private noncomputable def m53 : Nat := certificateQuadGeo1R01NegYMask50
private noncomputable def m54 : Nat := certificateQuadGeo1R01NegYMask51
private noncomputable def m55 : Nat := certificateQuadGeo1R01NegYMask52
private noncomputable def m56 : Nat := certificateQuadGeo1R01NegYMask53
private noncomputable def m57 : Nat := certificateQuadGeo1R01NegYMask54
private noncomputable def m58 : Nat := certificateQuadGeo1R01NegYMask55
private noncomputable def m59 : Nat := certificateQuadGeo1R01NegYMask56
private noncomputable def m60 : Nat := certificateQuadGeo1R01NegYMask57
private noncomputable def m61 : Nat := certificateQuadGeo1R01NegYMask58
private noncomputable def m62 : Nat := certificateQuadGeo1R01NegYMask59
private noncomputable def m63 : Nat := certificateQuadGeo1R01NegYMask60
private noncomputable def m64 : Nat := certificateQuadGeo1R01NegYMask61
private noncomputable def m65 : Nat := certificateQuadGeo1R01NegYMask62
private noncomputable def m66 : Nat := certificateQuadGeo1R01NegYMask63
private noncomputable def m67 : Nat := certificateQuadGeo1R01NegYMask64
private noncomputable def m68 : Nat := certificateQuadGeo1R01NegYMask65
private noncomputable def m69 : Nat := certificateQuadGeo1R01NegYMask66
private noncomputable def m70 : Nat := certificateQuadGeo1R01NegYMask67
private noncomputable def m71 : Nat := certificateQuadGeo1R01NegYMask68
private noncomputable def m72 : Nat := certificateQuadGeo1R01NegYMask69
private noncomputable def m73 : Nat := certificateQuadGeo1R01NegYMask70
private noncomputable def m74 : Nat := certificateQuadGeo1R01NegYMask71
private noncomputable def m75 : Nat := certificateQuadGeo1R01NegYMask72
private noncomputable def m76 : Nat := certificateQuadGeo1R01NegYMask73
private noncomputable def m77 : Nat := certificateQuadGeo1R01NegYMask74
private noncomputable def m78 : Nat := certificateQuadGeo1R01NegYMask75
private noncomputable def m79 : Nat := certificateQuadGeo1R01NegYMask76
private noncomputable def m80 : Nat := certificateQuadGeo1R01NegYMask77
private noncomputable def m81 : Nat := certificateQuadGeo1R01NegYMask78
private noncomputable def m82 : Nat := certificateQuadGeo1R01NegYMask79
private noncomputable def m83 : Nat := certificateQuadGeo1R01NegYMask80
private noncomputable def m84 : Nat := certificateQuadGeo1R01NegYMask81

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [24157, 12, 49190, 17139, 13542, 53193, 110154, 50363, 114676, 22552, 111227, 76469, 13789,
    5674, 25441, 141523, 19583, 31250, 126899, 22567, 46398, 17246, 77933, 19499, 5771, 25535,
    17504, 34041, 14338, 103656, 39309, 53204, 19966, 114793, 29797, 61095, 80178, 55849, 101404,
    46423, 21940, 46271, 458, 135056, 26053, 18008, 53023, 33424, 6932, 14354, 85091, 54227,
    56148, 14063, 32801, 950, 72307, 86146, 92072, 34437, 31680, 832, 77876, 39860, 47680, 147779,
    22334, 938, 70768, 67781, 164758, 24337, 831, 47709, 1117, 56197, 95506, 51200, 19079, 56408,
    149008, 97758, 166393, 5823, 97597, 34662, 61420, 3039, 76929, 176051, 1866, 135269, 109032,
    47043, 51398, 123007, 60060, 176070, 15276, 41798, 17874, 20341, 53029, 148722, 148747, 87578,
    92726, 40762, 24696, 41889, 9324, 63727, 79494, 40855, 41952, 98899, 18307, 63746, 64333,
    134516, 137422, 36286, 176088, 19174, 24061, 24838, 111963, 77308, 176108, 137469, 148038,
    35919, 63882, 163006, 111794, 176124, 71599, 105864, 47057, 7990, 8490, 22836, 8500, 148717,
    23029, 40750, 149544, 50598, 66409, 1983, 41811, 30198, 20856, 93089, 19143, 78449, 176131,
    98760, 23101, 140421, 92253, 41923, 143792, 26852, 137209, 93113, 99137, 18245, 92963, 166141,
    15379, 64223, 101902, 14880, 68110, 69338, 137363, 27276, 98387, 149613, 73052, 36249, 3276,
    48068, 110524, 24801, 155860, 27519, 53637, 21020, 71064, 71432, 3013, 50702, 176150, 73985,
    141630, 114390, 145543, 16237, 36693, 176173, 163583, 112624, 149128, 148138, 139481, 111342,
    142468, 157766, 74039, 171891, 176176, 90282, 176202, 146653, 151560, 165771, 127852, 4081,
    149177, 143891, 74197, 176213, 83381, 176235, 176240, 127572, 4243, 176265, 163717, 90329,
    4338, 52114, 93844, 10985, 176274, 83494, 93947, 99884, 74554, 148230, 138555, 176292, 74628,
    80622, 105005, 123617, 100177, 176312, 176320, 115135, 142901, 176346, 143955, 44324, 176355,
    113066, 11766, 89113, 176376, 28776, 176390, 176413, 75212, 176418, 147028, 176440, 149996,
    120476, 176463, 149065, 122733, 165282, 148861, 176474, 174242, 44658, 176481, 164120, 48820,
    136853, 107744, 176499, 5243, 44756, 44831, 176513, 96526, 100428, 103035, 113101, 147370,
    125729, 140472, 170242, 138829, 94509, 167484, 148292, 89416, 103503, 176530, 95183, 176547,
    79787, 176562, 176588, 176592, 140919, 30599, 94532, 110283, 78236, 110006, 125211, 113274,
    16718, 75831, 79806, 80138, 144830, 133686, 80493]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [134817, 33660, 25164, 13561, 33842, 54201, 31592, 90630, 25566, 76438, 90063, 144082, 303,
    33883, 29738, 135009, 23530, 81909, 25233, 131092, 124665, 6101, 17366, 71993, 61065, 25547,
    130555, 31652, 72237, 128358, 46102, 59553, 139916, 81901, 79153, 119082, 101388, 134997,
    79089, 50395, 103295, 81637, 14954, 134947, 79311, 76985, 81186, 14247, 68696, 5848, 31804,
    148994, 136006, 148434, 145974, 40465, 35087, 149862, 96344, 40537, 40619, 147916, 57046,
    145825, 149979, 81288, 128121, 31147, 14494, 1161, 34421, 34335, 997, 6062, 46461, 54814,
    22644, 95478, 14166, 22033, 14503, 14657, 145984, 98563, 51308, 149880, 113864, 78351, 56458,
    81207, 56267, 20168, 135839, 125503, 149896, 49593, 137587, 148022, 47418, 51667, 137305,
    73220, 112208, 91670, 131711, 72881, 148691, 118772, 9058, 129813, 78439, 41733, 137480,
    27462, 145924, 121356, 51409, 36120, 149916, 137338, 24047, 15397, 131588, 63738, 111858,
    32209, 176622, 163510, 95013, 165545, 127133, 163601, 146679, 112689, 148170, 16397, 176632,
    11661, 48660, 58502, 37597, 149791, 176640, 149797, 149813, 147334, 147351]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [29, 50299, 29854, 52497, 6429, 80704, 39580, 17262, 29776, 110341, 72089, 134792, 8997, 134352,
    176657, 166442, 1798, 50583, 79360, 145908, 20017, 114231, 114244, 176673, 44477, 83903,
    100263]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [13571, 50299, 33758, 52497, 97490, 21552, 72246, 76565, 140331, 14087, 110341, 38831, 134792,
    72089, 130933, 989, 19945, 60554, 148685, 145656, 20590, 146061, 94850, 146068, 145908, 63538,
    40867, 148774, 78525, 88863, 176673, 146948, 44477, 100263]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [29, 50297, 71916, 6429, 80512, 110341, 46007, 19945, 103772, 60554, 17578, 8997, 176695,
    166442, 1798, 148685, 146068, 20017, 54415, 15891, 4007, 176711, 83605, 133144, 44477, 100263]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [29, 29854, 103303, 71916, 113789, 6429, 39580, 80512, 80704, 29776, 150017, 31638, 110341,
    25902, 154535, 103772, 147820, 18019, 134352, 1782, 1798, 78297, 20017, 54415, 114244, 4007,
    123382, 169830, 16627]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [134817, 23507, 25164, 13561, 50299, 21552, 17159, 52497, 76438, 144082, 90630, 25558, 33842,
    54201, 33883, 29738, 135009, 140331, 136951, 149161, 81909, 131092, 23530, 33959, 139916,
    81901, 61065, 72237, 130864, 17770, 17578, 79153, 46664, 110341, 139263, 14087, 101388,
    134997, 60554, 6236, 79311, 6062, 5848, 6101, 145974, 145656, 145825, 14494, 81186, 989,
    34335, 25610, 19945, 68696, 59866, 22644, 95478, 14671, 40537, 140370, 147916, 57046, 149979,
    81288, 141983, 128121, 87543, 68014, 103347, 34528, 1186, 76750, 62929, 22033, 56181, 136006,
    14503, 145984, 176722, 56440, 113864, 78351, 56458, 81207, 40588, 56267, 20168, 148685,
    135839, 125503, 55560, 86165, 137183, 20590, 49593, 168531, 47418, 137305, 73220, 112222,
    72881, 148691, 110861, 129813, 32116, 137480, 24628, 146068, 60512, 121356, 51409, 36120,
    53556, 106005, 30306, 8732, 119185, 106017, 97026, 24047, 15397, 120138, 56930, 15437, 63736,
    32209, 95013, 148774, 78525, 127133, 88520, 176738, 142657, 176756, 141300, 132937, 88849,
    16393, 102915, 11657, 48660, 115149, 95125, 133144, 147016, 28806, 75337, 32378, 100263,
    149813, 141410]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [13571, 31592, 90063, 33758, 50843, 72246, 22628, 34167, 79089, 25547, 31652, 103295, 38831,
    303, 81637, 130933, 70724, 50395, 124665, 997, 148994, 97932, 35087, 51308, 135810, 40605,
    40619, 7396, 149896, 94850, 67457, 9058, 145908, 145924, 149916, 145951, 137338, 40867,
    131588, 165545, 127145, 148170, 145232, 176673, 146948, 37597]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [13571, 33660, 136487, 90063, 29845, 46201, 62540, 50843, 108969, 13840, 25576, 19894, 34167,
    50852, 103295, 38831, 79089, 303, 81637, 31921, 70724, 30123, 31652, 149104, 130933, 51016,
    62634, 61312, 31074, 135042, 125892, 35087, 51308, 102088, 125485, 135810, 32889, 135141,
    94850, 67457, 57201, 40875, 3923, 112725, 176673, 107144, 176769]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [29, 33660, 46007, 29845, 31268, 46201, 13840, 25576, 19894, 137043, 86994, 50852, 70724,
    149896, 61312, 30123, 49689, 7396, 130002, 54271, 171177, 32536, 176784, 63765, 3923, 123377,
    176711, 127145, 148170, 32333, 176769, 149791, 58700]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [29, 33660, 46007, 31592, 59553, 79089, 25547, 31652, 124665, 17366, 303, 14954, 81637, 61312,
    103772, 30123, 50395, 51308, 40619, 32755, 149896, 20017, 54415, 137338, 171177, 32536,
    131588, 176711, 127149, 148170, 176673, 146949, 37597, 149791]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [33660, 29, 46007, 50297, 33739, 76436, 121234, 33883, 144082, 33862, 71916, 29845, 25566,
    97529, 54201, 29738, 13904, 95662, 46563, 92343, 55916, 6664, 81901, 86994, 158693, 71993,
    61067, 86584, 31638, 55888, 54551, 80512, 50831, 13749, 79153, 25270, 49689, 90894, 17449,
    79170, 39845, 14954, 30123, 149862, 96344, 96989, 50566, 32755, 149896, 61312, 25610, 19945,
    34528, 59866, 164674, 62929, 22644, 78946, 176722, 176695, 76985, 98084, 55560, 149979,
    129813, 146068, 54415, 122958, 51216, 176807, 155711, 34459, 38894, 103772, 34337, 145864,
    87376, 59905, 176825, 2468, 20168, 141228, 150503, 72476, 36350, 24628, 67103, 176836, 66384,
    20017, 176850, 146090, 128151, 53556, 106005, 15403, 101982, 63736, 145065, 162296, 82101,
    137581, 155728, 137441, 176873, 82520, 21688, 126515, 176889, 127145, 148170, 28264, 58257,
    146949, 90348, 176901, 162159, 96172, 133144, 176914, 28806, 37659, 133211, 149791, 156807,
    176941, 52263, 171914, 176958, 86437, 86468, 176972, 37970, 86485, 176982, 115468, 129293]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [134817, 31592, 50910, 21552, 49170, 13561, 103365, 46664, 38858, 135009, 33263, 25547, 6101,
    101388, 17366, 59553, 139908, 110341, 33842, 81186, 5848, 147916, 85150, 121356, 1161, 6062,
    68696, 31804, 134947, 60554, 8997, 166442, 56458, 40619, 135839, 57046, 145825, 140808,
    137338, 15891, 4231, 167083, 176998, 37597, 103049, 89392]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [134817, 25164, 52497, 21552, 103365, 46664, 31268, 81909, 39575, 21608, 19894, 101388, 13561,
    33959, 46201, 6062, 110341, 33842, 6101, 147916, 57046, 1186, 5848, 38952, 60554, 8997, 56458,
    86165, 85150, 121346, 26790, 15891, 127133, 88520, 123377, 176738, 147016, 139757]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [31234, 25164, 21552, 18696, 31594, 6341, 49170, 21608, 55742, 50312, 103365, 55775, 104632,
    38858, 31268, 39575, 50910, 50842, 19894, 13802, 113779, 202, 59572, 60851, 17366, 18732,
    51176, 17531, 31921, 60554, 6101, 56458, 166375, 90175, 20321, 165402, 85150, 125412, 41227,
    135733, 26790, 140808, 35534, 15891, 113927, 98948, 123377, 74737, 129754, 129072, 165035]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [31515, 49170, 31592, 50842, 50910, 21608, 55742, 6809, 51162, 13802, 135009, 55775, 140708,
    38858, 33263, 46611, 18946, 103365, 25547, 76617, 150206, 59553, 134227, 55754, 113789, 18810,
    60851, 202, 17366, 6101, 1161, 51176, 5848, 62896, 134947, 148434, 51291, 143657, 40619,
    153860, 77260, 165402, 26790, 166156, 98948, 49961, 86240, 24073, 54456, 123372, 123377,
    176998, 177013, 129754, 177028, 133622, 177043]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [33660, 29, 46007, 13561, 55632, 76436, 103365, 121234, 50910, 33883, 38858, 144082, 31592,
    71993, 25566, 71916, 54201, 13918, 46563, 29776, 29738, 55775, 113789, 86584, 6809, 59553,
    6664, 51162, 139916, 26036, 158693, 13749, 92343, 18946, 61065, 25547, 119082, 25270, 80512,
    60851, 50831, 17366, 31638, 33263, 31804, 79170, 148434, 6101, 149862, 96346, 50566, 30176,
    25902, 164674, 62896, 62929, 1207, 134947, 14653, 14657, 143657, 149880, 78351, 166442, 40619,
    153860, 149896, 149979, 54415, 137338, 155711, 145065, 174896, 118211, 155728, 86240, 82520,
    1161, 34334, 29857, 34459, 38894, 103772, 5848, 148994, 79226, 176722, 143709, 59905, 81207,
    141228, 76985, 41733, 73325, 20017, 51216, 90195, 97800, 166156, 111858, 40904, 162296, 14921,
    66601, 55054, 104041, 86258, 137441, 176873, 86273, 9448, 137232, 24073, 54456, 4007, 126525,
    146679, 177056, 148170, 10834, 176998, 16397, 164987, 28662, 125697, 133091, 133144, 11849,
    177073, 28806, 177096, 149791, 165035, 156807, 177028, 133622, 86485, 129264, 92170, 177117,
    100777]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [25164, 29854, 150017, 303, 18810, 80175, 34012, 23778, 79089, 25233, 426, 76617, 39580, 101388,
    135009, 81186, 50435, 33842, 139285, 6062, 136006, 1782, 46461, 19721, 68696, 96554, 26071,
    154535, 50395, 78946, 79311, 35087, 7610, 134352, 56458, 1798, 1839, 135839, 131402, 121356,
    59835, 63738, 42057, 17932, 171792, 123382, 169830, 177125, 176901, 165597, 149813, 177144,
    75736]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [134817, 303, 33842, 79089, 135009, 101388, 54551, 81186, 49689, 130555, 50395, 121356, 34421,
    6062, 61312, 25610, 19945, 68696, 79311, 61986, 96324, 56458, 135839, 32755, 129813, 24047,
    87809, 80563, 41509, 98850, 131588, 63738, 32209, 4231, 167083, 136701, 91393, 83605, 177166]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [49170, 50842, 59572, 55742, 33842, 55754, 76617, 150206, 29771, 50435, 81186, 70912, 49689,
    130555, 202, 46611, 54551, 61986, 32755, 122958, 18810, 134227, 34632, 19945, 26071, 39845,
    78946, 7610, 96324, 20170, 176807, 59835, 49961, 42057, 137581, 123372, 91393, 177180, 177013,
    74869, 177166, 176941, 176972]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [29854, 150017, 50842, 46172, 303, 55742, 18810, 55754, 23778, 79089, 55511, 21578, 29771,
    39580, 50435, 81186, 76617, 23752, 81819, 70912, 49689, 154535, 136006, 6653, 35063, 150459,
    87411, 1782, 139285, 19721, 96554, 26071, 15532, 50395, 39845, 7610, 134352, 96324, 56458,
    135839, 101577, 131402, 36056, 59835, 42057, 17932, 123372, 171792, 123382, 169830, 177013,
    177125, 100079, 74869, 129079, 177166, 177044, 58935]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [33660, 134817, 17195, 25164, 50297, 60441, 23530, 19583, 54201, 33862, 76469, 13681, 33768,
    32599, 46201, 19499, 90061, 25576, 13904, 50852, 29797, 84972, 21552, 29845, 25535, 13832,
    17449, 76436, 31268, 23963, 6879, 20069, 14296, 177184, 53204, 56058, 130959, 14179, 141693,
    39179, 81909, 95648, 46423, 79153, 141192, 119500, 103736, 55871, 177208, 72321, 19894, 49448,
    32801, 1186, 30123, 6571, 135042, 140331, 24361, 19945, 22437, 59866, 832, 25669, 108969,
    101388, 86994, 29902, 1035, 76887, 25610, 34437, 70768, 60554, 62634, 51039, 948, 61312,
    80282, 47709, 59647, 125503, 53445, 136146, 77985, 72602, 52624, 15687, 35361, 137591, 96653,
    140348, 129813, 41730, 60749, 59799, 82533, 91360, 82283, 141261, 14968, 125800, 87426, 22766,
    105811, 92615, 33310, 62052, 115595, 1363, 114691, 62095, 2370, 7262, 8997, 56390, 131318,
    15608, 98637, 79279, 2468, 90507, 140370, 135854, 20590, 72558, 68764, 162928, 177229, 70811,
    98225, 7146, 27086, 135141, 73220, 141994, 141605, 92834, 60721, 72924, 118772, 73270, 47444,
    87543, 90175, 69183, 135696, 40750, 144803, 120901, 140808, 163038, 71742, 106005, 171177,
    32536, 15870, 27276, 53327, 108978, 68705, 47716, 114037, 61779, 92815, 177236, 177259,
    127795, 145864, 149862, 137257, 103830, 92445, 78351, 177267, 26196, 177288, 131236, 40980,
    166393, 124672, 30940, 7498, 70792, 122260, 114151, 22932, 146061, 176124, 120063, 46708,
    78210, 127732, 73296, 66384, 176850, 96358, 51409, 36120, 3150, 54271, 166121, 158427, 51915,
    140444, 79531, 64190, 41999, 15403, 87818, 139421, 98352, 87839, 69355, 63736, 63765, 177304,
    101985, 68720, 125892, 26154, 61420, 176825, 50566, 56267, 20168, 141228, 63381, 98713, 53556,
    176815, 19014, 118787, 101654, 155919, 42244, 177324, 21797, 127952, 23695, 82658, 177335,
    177350, 145700, 177369, 69562, 21066, 42414, 163248, 177382, 69665, 156019, 57629, 135397,
    69697, 158527, 82872, 177399, 102543, 177410, 69743, 119271, 177438, 177441, 127288, 116193,
    174003, 42600, 177471, 88123, 110528, 177482, 177498, 102617, 177510, 177524, 132228, 158559,
    10050, 177543, 163489, 177556, 115000, 177575, 10612, 177599, 176176, 78527, 3923, 123377,
    177613, 138346, 79639, 177627, 107039, 4081, 166196, 28230, 177632, 83530, 88849, 177662,
    167210, 177664, 177689, 177708, 149376, 177723, 141370, 48546, 88904, 177741, 176314, 144282,
    117214, 11657, 94212, 138636, 177746, 162377, 120421, 118498, 11727, 163940, 123659, 107436,
    48700, 177775, 89124, 24875, 44490, 177787, 141115, 177803, 140532, 155196, 177817, 75265,
    30979, 176769, 149791, 176463, 75337, 37808, 177835, 138733, 177847, 140544, 133317, 84158,
    117451, 177870, 155209, 175923, 177879, 177898, 177918, 177925, 176958, 177948, 59044, 156898,
    148906, 135551, 140597, 173271, 173285, 177960, 75998, 138933, 140616, 177972, 76028, 177985,
    141424, 143265, 120609, 178000, 65228, 108128, 178020, 126716, 178039, 140638, 178055, 178071,
    141441, 77733, 52336, 147585, 100847, 140670, 38469, 117743, 178093, 149263, 13338, 59381,
    100998, 115223, 178099, 178112]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [12, 24157, 13571, 5569, 13561, 52497, 17139, 13840, 18758, 90630, 29742, 17159, 110154, 140029,
    61065, 22552, 49190, 5674, 33883, 50363, 101394, 144082, 90806, 33758, 65902, 77923, 50843,
    81901, 114676, 31260, 131092, 39278, 139916, 38831, 80176, 110341, 141523, 52485, 122788,
    126898, 34370, 831, 1117, 38952, 17578, 55560, 18307, 32209, 21940, 81819, 18857, 51016,
    34335, 46461, 31074, 34528, 67781, 67589, 76750, 22644, 72307, 78946, 56197, 95506, 14671,
    26184, 35129, 135810, 148685, 32889, 1866, 49593, 137469, 141983, 120951, 67457, 63454,
    178141, 24628, 24495, 51396, 126043, 137492, 130002, 17884, 30229, 64046, 26811, 20343, 78449,
    90219, 57201, 136598, 40875, 146541, 141630, 132574, 16237, 141589, 148774, 111340, 90282,
    79684, 107144, 147016, 138668, 30558, 138829, 103503]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [136487, 62540, 134997, 97480, 33959, 55849, 46381, 80513, 25949, 34165, 33842, 92328, 92352,
    47680, 95478, 22033, 22008, 31652, 51308, 125485, 128121, 109032, 94850, 63950, 135173, 73813,
    149128, 141647, 132981, 141380, 149065, 149147, 141410]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 136487, 60, 13542, 54018, 62540, 33842, 33959, 134227, 92352, 19726, 144132, 46381, 34165,
    135173, 33118, 138697, 58700]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 136487, 46007, 13542, 54018, 23752, 134227, 19726, 38894, 144132, 31638, 34165, 119733,
    112229, 1935, 58700]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [47, 46007, 13542, 54018, 111227, 33842, 23752, 33959, 134227, 38894, 136006, 31638, 6101,
    55849, 34165, 119733, 58700]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 24157, 47, 13571, 5569, 136487, 52497, 13840, 18756, 13542, 33739, 80513, 65902, 50843,
    50325, 50892, 71951, 81671, 110312, 31845, 34165, 77923, 150110, 140029, 332, 560, 50363,
    38872, 144132, 38829, 52485, 61927, 31638, 22008, 13561, 21940, 33933, 31074, 38952, 32889,
    1866, 51016, 97540, 39050, 134280, 153209, 19726, 34528, 67589, 1726, 2408, 141834, 35129,
    135810, 119733, 55560, 150503, 131405, 41695, 8455, 178147, 131415, 112229, 176836, 140100,
    20321, 126043, 137492, 17884, 30229, 20343, 30267, 148765, 172322, 146541, 95019, 163583,
    142479, 83843, 11864, 138668, 138697, 58700, 110426, 147084, 12030, 16526]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [60, 54018, 22552, 31465, 62540, 13733, 31260, 139916, 46381, 72698, 51368, 51396, 135173,
    33118]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45998, 60, 17159, 33758, 62540, 76863, 5881, 1117, 139271, 103935, 51582, 41171, 51396]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat := [45998,54018,186,202,34675,78355,32755]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [49190, 46007, 54018, 186, 202, 31260, 38894, 1117, 101394, 40549, 24495, 51396, 26811]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [29, 13607, 49210, 25398, 5569, 18696, 13542, 46007, 52497, 13840, 18756, 140029, 134227, 50843,
    144082, 186, 50325, 17312, 94631, 33739, 13722, 52485, 21608, 55785, 5747, 162866, 21940, 202,
    33883, 59574, 127894, 38872, 25630, 150150, 125461, 130903, 13802, 46271, 51016, 67589,
    144145, 144132, 22008, 122788, 97540, 153209, 18857, 13939, 39050, 51176, 134280, 19726, 885,
    34675, 77877, 72212, 31638, 40549, 166615, 131405, 178162, 62032, 81819, 5823, 96838, 5995,
    111509, 38894, 31074, 1090, 34337, 34388, 35027, 49689, 18008, 30891, 51553, 178176, 135788,
    72393, 78355, 35129, 119733, 56283, 72476, 92408, 77246, 137095, 137109, 47369, 122978,
    101794, 178197, 67212, 80017, 119878, 1935, 176836, 140115, 20321, 56855, 115972, 142015,
    30229, 51424, 126071, 30267, 148765, 8037, 79470, 55586, 59819, 73815, 155673, 64255, 101922,
    98415, 15437, 15934, 178213, 69586, 57684, 60796, 50711, 146917, 99919, 178228, 11849, 21401,
    58700, 110426, 89228, 58775, 178255, 178257, 19302, 178279, 52319, 31011]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [24157, 12, 47, 23752, 77923, 103767, 34528, 22644, 95286, 32889, 150503, 1866, 139359, 112229,
    51396, 126043, 137492, 20343, 138668, 16526]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [24157, 45998, 47, 77923, 141834, 32889, 1866, 114823, 101765, 112229, 126043, 178295]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [47, 55405, 158140, 5801, 115517, 80630, 139282, 157459, 67665, 95286, 52679, 46123, 23752,
    46290, 19737, 34554, 63181, 30151, 139359, 127778, 178314, 143720, 68969, 125412, 94864,
    53026, 158210, 70326]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [12, 55405, 90787, 77923, 61067, 55742, 80176, 95286, 17578, 46123, 23752, 46290, 34528, 67665,
    70724, 1586, 63181, 97951, 22916, 150503, 20343, 85780, 105554, 102503, 138668]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [29, 12, 24157, 18696, 13542, 46007, 21608, 61067, 22552, 186, 77923, 202, 134227, 14354,
    144413, 33739, 90787, 145747, 110154, 144082, 81897, 33883, 5771, 72257, 6932, 101394, 80176,
    31638, 119504, 21940, 23752, 72307, 90880, 55888, 17578, 53221, 176695, 96989, 56458, 178326,
    178162, 146068, 51396, 98415, 113927, 5823, 97597, 17531, 31921, 19726, 38894, 34528, 22644,
    49689, 56197, 165207, 90550, 148486, 119733, 150503, 72476, 8490, 32122, 24628, 67103, 23029,
    20321, 123007, 8531, 176078, 115972, 85150, 130002, 30229, 20343, 36208, 8037, 30038, 61801,
    105554, 64255, 49938, 15437, 18307, 101982, 83320, 141314, 173867, 74628, 178346, 138668,
    129072, 120466, 58700, 178363, 115432, 138819, 171914, 86437, 89416, 103503]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [5569, 55405, 13561, 49190, 52497, 140029, 55849, 114676, 5674, 31260, 29742, 31594, 17139,
    13840, 79170, 121718, 122788, 53193, 47680, 38952, 176722, 22916, 35129, 7396, 53029, 115715,
    146030, 80622]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47, 5569, 49190, 31260, 140029, 13840, 18758, 52485, 144132, 153209, 31074, 885, 38952, 22008,
    35129, 40549, 32889, 1866, 77246, 24495, 58775]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [55405, 38858, 140029, 52497, 71906, 31594, 137043, 13840, 18758, 125461, 13802, 59572, 79170,
    121718, 122788, 22916, 62032, 39050, 51176, 153209, 5995, 111509, 31074, 885, 67665, 34388,
    1041, 1704, 168502, 143682, 97951, 8261, 72393, 78355, 41636, 35129, 40549, 166615, 92408,
    140115, 158745, 126043, 51424, 115715, 61292, 178382, 178394, 178255, 159243]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [55405, 49190, 25566, 17139, 38858, 103365, 114676, 5674, 52497, 31260, 59572, 31594, 71906,
    47680, 113779, 13802, 53193, 51176, 938, 103772, 1041, 79170, 22916, 2593, 20017, 158745,
    41227, 135733, 41234, 115715, 69065, 146030, 148170, 80622, 166245, 178255, 159243, 96127]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [29, 134816, 55405, 49210, 18696, 30728, 50910, 23752, 247, 32523, 76436, 137, 17312, 61862,
    13832, 50842, 84972, 55785, 46257, 19509, 59572, 90061, 52497, 31268, 55742, 46201, 21608,
    76469, 29845, 13802, 39790, 46601, 32644, 178401, 22629, 25931, 148478, 46498, 159372, 121773,
    25630, 114809, 87268, 78161, 80176, 14086, 159049, 6170, 17641, 51143, 178425, 80512, 62032,
    59866, 34675, 17578, 149267, 158362, 54664, 51176, 53092, 34337, 30123, 55828, 101421, 97576,
    90787, 34554, 59647, 95286, 948, 17531, 67665, 30891, 19726, 33531, 34437, 31921, 81819,
    29902, 15532, 92491, 95296, 154643, 21697, 47718, 22916, 129998, 31100, 9219, 125412, 149916,
    87578, 85780, 78449, 30038, 155878, 2144, 78988, 158397, 63021, 145793, 67738, 178444, 102000,
    39979, 32015, 79226, 131187, 35717, 154335, 79279, 51615, 41636, 26343, 150503, 47817, 111948,
    72558, 82035, 14777, 119593, 62447, 72774, 32901, 53343, 101794, 35859, 32958, 34978, 103410,
    105498, 7887, 127732, 145919, 67103, 158745, 115972, 85150, 63998, 154289, 162130, 8031,
    153844, 31120, 110485, 92253, 73443, 141204, 159643, 92933, 73031, 15365, 79494, 171160,
    61801, 48031, 57229, 130529, 15021, 67721, 40059, 56197, 178457, 140261, 8261, 149880, 135817,
    155592, 166375, 72476, 114823, 178162, 77246, 22782, 103795, 122674, 178474, 178197, 32498,
    73166, 102212, 15685, 63072, 78439, 20304, 2569, 36479, 23838, 140410, 149544, 120901, 72929,
    178483, 63633, 127413, 53573, 102310, 97235, 14469, 126190, 178509, 163164, 20970, 140444,
    82571, 101873, 9390, 47578, 95850, 139421, 64255, 69065, 64314, 79550, 68596, 159069, 51289,
    19079, 26186, 119733, 32029, 56283, 178520, 178537, 102176, 63057, 112040, 23029, 176078,
    69012, 50503, 113927, 110498, 159088, 97108, 163248, 21073, 3428, 112398, 158527, 106222,
    69741, 177445, 120221, 116193, 178550, 178566, 158559, 178582, 27797, 178605, 165499, 154014,
    137971, 159105, 178608, 178629, 93389, 93407, 158585, 156100, 169302, 169316, 178649, 158612,
    126400, 159936, 178657, 178684, 165870, 178690, 104118, 27908, 43083, 99623, 178705, 60642,
    93616, 93656, 178720, 166190, 178750, 158625, 178758, 151588, 156348, 178394, 4081, 16301,
    116749, 83381, 55322, 10747, 178782, 158645, 136701, 178794, 159002, 178810, 178824, 178843,
    178860, 107071, 43752, 161611, 126628, 145240, 178867, 156429, 74421, 109651, 43902, 146837,
    128874, 178886, 136744, 168082, 88863, 107114, 178911, 178927, 177723, 176292, 178943, 37730,
    129072, 37808, 117246, 178954, 96038, 156763, 178972, 149813, 58775, 178981, 147120, 178998,
    179022, 44741, 179030, 104313, 176513, 96526, 178255, 84144, 89339, 179041, 175275, 159243,
    16627, 84169, 177898, 165985, 179069, 179080, 179089, 111078, 179119, 65230, 114574, 179123,
    108128, 121145, 178016, 179141, 140638, 152565, 114616, 179159, 179179, 12761, 84602, 179198,
    108241, 179211, 170802, 45363, 12799, 52331, 147585, 179223, 89689, 140670, 65456, 154164,
    139042, 29372, 65520, 179238, 54174, 121153, 139070, 12933, 52772, 179261, 89811, 179272,
    162837, 179286, 179303, 65723]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -2, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [33660, 24157, 12, 50297, 46007, 13542, 17449, 31594, 53193, 33739, 71906, 33883, 144082, 46611,
    161772, 186, 162866, 86994, 111227, 134227, 87256, 202, 38858, 80224, 39845, 113779, 61095,
    125745, 79153, 54201, 13749, 79170, 25729, 6571, 85825, 22644, 26283, 176695, 177267, 178326,
    77260, 20341, 163141, 101982, 101654, 5823, 51039, 61312, 25610, 38894, 103772, 53221, 1041,
    18008, 125892, 165207, 131318, 92445, 87095, 148486, 26196, 90175, 124739, 59799, 24628, 2593,
    51398, 60068, 18203, 41227, 41234, 122958, 51424, 53556, 71742, 8037, 106005, 176815, 115715,
    32536, 64190, 49938, 98415, 47596, 18307, 156301, 28109, 126515, 123377, 179322, 179339,
    104921, 156450, 173867, 74628, 74665, 114734, 89241, 159203, 171914, 86437]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [25164, 17175, 55775, 49170, 5771, 114676, 103365, 21552, 31515, 60861, 29797, 61067, 77923,
    15505, 101394, 23963, 22552, 97597, 34459, 19945, 34528, 72307, 53445, 8490, 8531, 137492,
    51216, 140808, 36208, 105554, 163119, 63736, 149748, 177662, 141370, 80622, 165035, 96127]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [25164, 5771, 158140, 21552, 77923, 61067, 149282, 46209, 50327, 122788, 23963, 29797, 72307,
    126855, 125461, 53445, 32801, 97540, 39050, 134280, 19945, 5995, 34528, 70768, 885, 34388,
    14371, 7556, 1704, 168502, 96306, 8997, 72393, 161123, 35129, 166615, 97726, 40980, 92408,
    20321, 119930, 140808, 158210, 105554, 31901, 177662, 141370, 177835, 179359]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [46, 21952, 17175, 60861, 158140, 46209, 50327, 21540, 161541, 134280, 5881, 34388, 14371,
    52809, 7556, 1704, 35115, 62120, 78351, 54798, 28230]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [21952, 25164, 13560, 17175, 21552, 158140, 25640, 103365, 31515, 60861, 29775, 61067, 49170,
    46209, 72307, 126855, 125461, 22552, 5881, 15505, 1704, 40165, 176051, 53445, 22340, 105554,
    163119, 96127]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [33660, 25398, 17195, 13607, 21952, 50297, 46007, 13542, 21552, 46209, 50325, 158140, 19498,
    144082, 134227, 33739, 18756, 13681, 46123, 186, 80630, 21540, 17449, 25576, 22098, 145747,
    13749, 33883, 202, 29799, 120839, 5801, 150150, 122788, 130903, 55871, 23963, 13918, 19737,
    70724, 161541, 52809, 125461, 161552, 134280, 111509, 20056, 46290, 51039, 153209, 19945,
    5995, 1186, 34388, 77877, 72212, 61095, 7556, 168502, 150460, 177267, 80282, 32801, 5823,
    97540, 39050, 76839, 38894, 832, 885, 23571, 14371, 1586, 49689, 18008, 60554, 128499, 15000,
    105811, 145846, 141796, 177236, 63181, 125892, 1704, 96306, 26154, 92445, 72393, 78351, 92408,
    154365, 20592, 179361, 159614, 24628, 95791, 165388, 60042, 119878, 20321, 60068, 94864,
    26790, 51424, 158210, 35534, 126071, 179381, 106005, 87702, 25347, 30074, 64190, 137368,
    48047, 47596, 101982, 104691, 21054, 179398, 60626, 28109, 52104, 119099, 74173, 28230, 43688,
    179408, 177662, 50711, 113118, 138804, 19302, 179429, 65363, 179444, 31213, 29301]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [24157, 25164, 86994, 71906, 31594, 25535, 76887, 6571, 79153, 13722, 54201, 13939, 70768,
    67589, 1041, 35027, 131318, 97726, 53445, 67212, 82533, 51398, 115715, 98918, 156301]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [46, 25164, 140029, 38872, 105228, 94631, 139282, 157459, 70768, 76887, 21782, 13722, 54201,
    13939, 51016, 1035, 122643, 179467, 59878, 157502, 67212, 129813, 80017, 63480, 140115, 22339,
    161161, 64471]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [12, 13535, 46, 71906, 135771, 98580, 103830, 35115, 62120, 99044, 119930, 179478]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [24157, 12, 46, 54201, 71906, 97590, 53221, 1041, 76887, 35115, 157502, 131318, 62120, 51398,
    99044, 135733, 119930, 20341, 156301, 48463]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [24157, 12, 46, 46018, 21952, 136486, 21552, 46209, 50325, 46007, 186, 72320, 19498, 62783,
    18756, 76550, 19549, 76510, 628, 19860, 101481, 71906, 130863, 158140, 19485, 34081, 18810,
    5801, 161541, 21540, 5708, 61095, 52809, 32694, 13560, 13749, 348, 5881, 14371, 35115, 62120,
    51039, 134280, 153209, 5995, 111509, 19737, 70724, 1041, 125892, 145859, 1704, 135771, 150460,
    131318, 25289, 35817, 19103, 49613, 165388, 60042, 51398, 60068, 99044, 135733, 119930, 51424,
    158197, 179381, 9326, 135094, 41334, 179490, 156280, 156301, 28109, 48463, 43535, 163645,
    119099, 88610, 43673, 170019, 164124, 136862, 147166, 81082]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [17175, 13542, 23507, 33739, 60861, 33883, 5823, 34588, 113779, 7556, 56826, 20341, 54798]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [13535,23507,33739,33883,1186,96306,61986]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [13535, 33677, 17126, 33405, 175, 96862, 38952, 34588, 157446, 20575, 103854, 20341, 8610]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [33677, 23507, 53193, 17208, 33405, 60861, 46132, 158029, 14044, 77195, 153812, 20341, 20361,
    62287]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [24157, 12, 46018, 21952, 13560, 21552, 49170, 46209, 50327, 84983, 29775, 17126, 111227,
    158140, 31592, 53193, 17175, 31515, 202, 18810, 113779, 134227, 72375, 175, 19498, 71906,
    62783, 87260, 103365, 60861, 150293, 6255, 158029, 5710, 79153, 119076, 21540, 134834, 125461,
    121235, 851, 34334, 5881, 34588, 6571, 25289, 49938, 61536, 13749, 20056, 80282, 14156, 19737,
    830, 53221, 91327, 66020, 70724, 1041, 14371, 79170, 145859, 1704, 165372, 35115, 62120,
    26196, 76915, 96627, 56265, 46910, 124739, 49613, 91360, 51398, 56826, 60068, 69231, 135733,
    119930, 20341, 54798, 8037, 155820, 159630, 17896, 127942, 63680, 63727, 179516, 73802,
    155063, 8154, 27280, 156301, 60287, 136457, 156460, 114734, 159327, 152255, 164124, 48812,
    107693, 159300, 165607, 79771, 75525, 109945]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [46, 46007, 13542, 23507, 110154, 54201, 374, 227, 144082, 5823, 154535, 25640, 61095, 39156,
    628, 125892, 28109]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [46, 136486, 46007, 13542, 23507, 54201, 144082, 5823, 51039, 161541, 61095, 628, 125892, 99044,
    35534, 28109]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [46, 136486, 46007, 33677, 23507, 33405, 374, 227, 144082, 51039, 72289, 161541, 628, 14044,
    153812, 156280, 62287, 28109]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [136486, 33405, 153716, 97513, 374, 25640, 14044, 72320, 17564, 628, 227, 72089, 72289, 52832,
    76871, 15505, 14325, 52809, 121628, 20205, 153812, 66479, 77123, 101625, 121384, 87700,
    165720, 165770, 159155, 165785, 159342, 159221, 152372]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [24157, 12, 17175, 49170, 46007, 53193, 110154, 22552, 103365, 18810, 111227, 46172, 76436,
    31515, 55632, 60851, 50910, 134834, 121234, 17366, 21935, 14063, 38858, 71916, 50842, 55742,
    17297, 6220, 22629, 14079, 103656, 488, 46563, 114793, 59572, 25640, 113789, 14086, 31638,
    79155, 13749, 13918, 153745, 34027, 56148, 49689, 46611, 39845, 22334, 62561, 90114, 23778,
    26053, 46398, 62032, 34439, 79170, 85769, 90899, 948, 29857, 34337, 72213, 6917, 164674,
    15505, 53023, 34459, 67665, 66020, 147895, 54640, 34334, 34588, 15532, 98559, 165665, 149880,
    26196, 20001, 76915, 50566, 26409, 38894, 103772, 1207, 87376, 176722, 35115, 32029, 36350,
    153860, 54889, 72855, 7915, 41693, 9024, 63454, 87543, 7990, 2541, 9143, 49603, 82283, 165402,
    165411, 22340, 51396, 122958, 20343, 30253, 176807, 101625, 14834, 9345, 49938, 98850, 67347,
    155711, 153365, 69388, 2959, 54444, 176873, 50631, 55095, 111961, 179522, 53468, 112208,
    73672, 155528, 161169, 56757, 158404, 72924, 9058, 20708, 9122, 27095, 51737, 91360, 50598,
    73728, 53397, 41227, 64056, 8031, 166121, 19143, 53556, 41285, 165436, 35598, 155820, 164903,
    95581, 98762, 179549, 145967, 64139, 2862, 115897, 66510, 178509, 98307, 40855, 14848, 47554,
    73506, 149596, 64171, 155666, 47089, 64223, 68110, 101919, 166156, 57229, 111858, 77981,
    36589, 2904, 15941, 68153, 51965, 66601, 23108, 57438, 137573, 98541, 55072, 36324, 146537,
    10499, 171283, 179552, 165516, 179579, 16245, 10597, 179586, 36746, 116609, 142468, 10702,
    176176, 78527, 179609, 166477, 165720, 126525, 178750, 148531, 127852, 58073, 179625, 83400,
    163717, 179635, 179660, 83421, 179671, 178841, 179681, 176274, 11013, 179707, 161330, 160324,
    104190, 99835, 43943, 99866, 112749, 99884, 158473, 172563, 156460, 130176, 163851, 74604,
    175133, 74665, 164981, 114734, 74714, 179715, 179730, 80926, 158854, 179757, 179761, 179779,
    162159, 151879, 88975, 90363, 94086, 100139, 48607, 110407, 97261, 118922, 129754, 60326,
    74869, 96172, 21283, 75013, 89095, 44296, 176355, 75114, 161378, 90388, 122469, 37538, 89124,
    179796, 179818, 179825, 147028, 177096, 86968, 37651, 179851, 133257, 164076, 122733, 37808,
    165816, 149146, 159327, 94416, 179863, 19295, 48812, 102983, 162630, 136853, 107695, 139687,
    147166, 165785, 100353, 157976, 165051, 179884, 5300, 173874, 75478, 176513, 79771, 113101,
    156826, 148279, 75627, 177925, 86437, 96127, 100704, 129264, 115468]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -2, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [29, 33660, 13542, 13560, 25441, 76469, 114676, 126899, 19583, 202, 5771, 134227, 61065, 72008,
    55775, 77933, 46271, 23752, 14338, 59553, 29771, 25566, 101404, 76617, 6664, 29776, 158029,
    56133, 140708, 6809, 19915, 21940, 72134, 50435, 31592, 55754, 72321, 110347, 55511, 19454,
    31250, 22567, 61095, 21582, 61213, 72307, 134947, 39156, 19079, 59905, 166375, 76987, 56031,
    34662, 62896, 62929, 147779, 148434, 7610, 143657, 135269, 166442, 46892, 46896, 166393,
    149896, 77246, 149979, 24030, 155659, 166689, 137422, 162296, 109154, 73081, 137441, 86273,
    34632, 5823, 97597, 938, 31680, 831, 134339, 26073, 81686, 159069, 96344, 90507, 176051,
    30176, 147916, 20017, 9220, 51216, 92892, 73490, 103337, 98387, 149613, 145065, 8169, 47144,
    136113, 42057, 90611, 176088, 155728, 86240, 98520, 24831, 71432, 24073, 54456, 166190,
    148170, 151657, 58119, 176265, 179888, 43688, 138518, 151847, 177013, 91076, 179916, 85707,
    123617, 112952, 179927, 44579, 120476, 37766, 164038, 179937, 165035, 48876, 148298, 130208,
    58935, 152450]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [31279, 130752, 19499, 13789, 33902, 25535, 50363, 25547, 54227, 71968, 25270, 33259, 29738,
    6653, 18946, 78147, 86584, 54201, 80282, 67905, 18008, 154535, 136006, 39580, 35063, 1782,
    78962, 131402, 157460, 51032, 47709, 5846, 79035, 18906, 6932, 26283, 150459, 113864, 154350,
    40619, 76965, 145825, 2793, 30090, 9448, 49629, 123382, 179967, 177125, 28662, 129069, 129079,
    173697, 173063, 177028, 177044, 94532, 113326]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [17139, 19499, 29797, 25535, 227, 25547, 86584, 130991, 29738, 18946, 78147, 67905, 18008,
    124698, 33883, 14354, 24214, 61986, 32755, 123007, 50363, 144082, 1161, 51176, 5846, 6932,
    51291, 96627, 40619, 76965, 176070, 30090, 18344, 155868, 9448, 179967, 177180, 179981, 85584,
    129069, 176941, 177028, 94532]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [134816, 33902, 227, 153728, 71968, 101421, 24214, 78147, 18008, 18906, 124698, 127021, 916,
    51176, 17531, 39135, 31921, 62953, 26283, 61986, 154350, 95534, 76965, 32755, 125412, 96082,
    82560, 54430, 150661, 69067, 98899, 8868, 61536, 179967, 175162, 37526, 155196, 85584, 86468]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [55405, 31279, 130752, 33902, 50363, 429, 81790, 54227, 71968, 55488, 86584, 34011, 6653,
    101421, 153728, 78147, 18946, 157460, 227, 39135, 154535, 35063, 51032, 14156, 5846, 79035,
    62953, 136006, 18906, 35047, 26283, 35086, 150459, 154350, 95534, 96627, 40619, 1838, 145825,
    127021, 30090, 69067, 9448, 49629, 148812, 166196, 179993, 94121, 129079, 173697, 173063,
    180004, 177044]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [29, 33660, 13542, 18696, 186, 76469, 126899, 202, 134227, 247, 77933, 31268, 55775, 104632,
    23752, 29771, 46257, 78175, 14338, 72134, 25773, 87260, 6809, 90787, 140708, 72008, 31594,
    61095, 25729, 76617, 72321, 24214, 19454, 21940, 80176, 55511, 18008, 85839, 21608, 72307,
    6932, 59866, 47179, 19079, 61986, 143657, 166375, 76985, 77260, 51176, 17531, 31921, 53221,
    62896, 30123, 147779, 1041, 111749, 25289, 96344, 166442, 96627, 176051, 178326, 123007,
    20017, 176070, 125412, 24030, 163141, 137422, 5823, 97597, 938, 832, 35717, 159069, 51289,
    131318, 92445, 3039, 135817, 76929, 30176, 178520, 163131, 121318, 23029, 115972, 178483,
    51216, 179381, 63633, 71742, 8037, 47578, 69065, 98415, 145065, 162296, 87476, 52585, 73081,
    176088, 155728, 155868, 137441, 151546, 166190, 151657, 58119, 180019, 4346, 138518, 177180,
    173867, 21238, 74628, 178943, 83605, 179981, 91076, 4755, 105005, 180039, 123644, 120466,
    121944, 180056, 165035, 58793, 29056, 147396, 180004, 86989, 144830, 80493]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [5674, 17139, 61065, 19499, 19583, 17449, 25535, 6664, 19915, 23963, 153728, 25566, 158693,
    21582, 5771, 14354, 50435, 114676, 55754, 86584, 130991, 144082, 29776, 25547, 101404, 50363,
    33883, 31250, 22567, 39156, 34632, 19945, 62929, 26073, 134947, 148434, 7610, 135269, 96989,
    20170, 149896, 56855, 148747, 149613, 112101, 18344, 86273, 24073, 54456, 151847, 177013,
    177122, 179927, 129069, 129072, 177028, 125211]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [32675, 55405, 52497, 50297, 61067, 39364, 17139, 17449, 25535, 18745, 114676, 25566, 97529,
    5771, 29845, 6646, 19583, 19499, 51143, 23963, 101394, 33883, 29797, 31250, 22567, 18733,
    61312, 25610, 19945, 30891, 39156, 26283, 149862, 129813, 90175, 8490, 1935, 158745, 137492,
    56855, 85150, 51424, 148747, 48002, 101654, 112101, 123377, 148170, 129072, 125211, 94576]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [134816, 55405, 21552, 52497, 114676, 14409, 29845, 87268, 6646, 17449, 51143, 101421, 13560,
    374, 13832, 39135, 119076, 227, 39156, 26999, 143709, 5881, 26073, 34675, 30891, 26283, 86564,
    41636, 127011, 90175, 56855, 48002, 136457, 148412, 121932, 129072, 84025, 180067]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [134816, 61065, 19583, 52497, 17139, 13560, 114676, 14409, 153728, 5771, 21582, 55754, 39156,
    101421, 22567, 29776, 119076, 158021, 227, 78147, 26073, 143709, 127021, 90175, 34632, 39135,
    61213, 62953, 30891, 148434, 26283, 7610, 134352, 26999, 154350, 41636, 149979, 158745,
    155659, 48002, 4332, 102936, 83569, 175162, 37526, 179927]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [134816, 54018, 55405, 13560, 18698, 52497, 17126, 21552, 76471, 134227, 55767, 84983, 227,
    23752, 202, 29771, 153728, 158362, 155350, 87268, 165800, 150293, 374, 32523, 158029, 87260,
    31592, 49499, 150113, 80700, 6571, 80176, 119076, 14409, 144926, 46422, 101421, 153716, 30891,
    39325, 95534, 39135, 26073, 39156, 134352, 131225, 163047, 78147, 46735, 51176, 17531, 830,
    34508, 53221, 76871, 30123, 62953, 7576, 131187, 26999, 143709, 166442, 46910, 68063, 159630,
    95337, 121384, 79494, 101634, 52832, 26084, 91327, 62896, 1041, 34675, 154535, 46742, 81686,
    26283, 51289, 165372, 7629, 26186, 155518, 86564, 25289, 129998, 154350, 51615, 176051,
    163057, 101577, 26393, 77246, 59955, 77315, 41117, 110800, 115920, 127021, 20304, 2569, 23029,
    115972, 125412, 18197, 155801, 163141, 8037, 30849, 175602, 17896, 15339, 92736, 165442,
    92933, 99151, 155624, 119228, 47572, 54430, 69065, 47596, 26931, 126203, 61536, 93656, 112710,
    28219, 166196, 80852, 151657, 58119, 136457, 43752, 104172, 16373, 159155, 160480, 180085,
    152024, 159173, 121932, 84025, 180067, 165607, 81076, 96524, 84144, 103058, 48872]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [33660, 29, 13542, 61065, 29776, 71968, 55754, 14325, 22567, 130520, 33902, 47179, 95220, 97597,
    31921, 59866, 18906, 7610, 61986, 143657, 20205, 51216, 24030, 171160, 61801, 155659, 150661,
    166190, 4332, 121948, 180102, 165035, 180112, 147396]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [33660, 29, 13542, 31268, 29845, 13832, 46209, 55785, 51143, 90787, 149282, 19509, 67589,
    143657, 31921, 59866, 18008, 40165, 124739, 23838, 171160, 61801, 180129, 68596, 61676, 28109,
    178720, 166190, 37730, 129072, 121944, 180102, 165035]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [46018, 29, 136486, 84974, 31268, 13832, 33405, 19498, 97576, 46209, 55785, 51143, 630, 19509,
    101374, 5710, 33902, 71968, 95220, 61312, 59866, 67589, 14325, 145009, 150180, 31921, 33531,
    19737, 14371, 149267, 145859, 62120, 119733, 1838, 121628, 97769, 20205, 153844, 63680, 77123,
    8154, 27280, 178720, 37730, 100244, 180112, 109945]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [46018, 61065, 84974, 175, 19498, 72151, 53205, 630, 71968, 55754, 14325, 101374, 5710, 33902,
    95220, 150180, 67589, 18906, 130520, 34516, 134339, 145859, 7610, 7660, 143657, 40165, 104781,
    1838, 20205, 162990, 141261, 163013, 163029, 41923, 63680, 77123, 155659, 150661, 8146, 4332,
    162369, 121944, 165035, 148888, 180112, 147397]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [134816, 29, 55405, 13560, 227, 23752, 61065, 55775, 84983, 76471, 84974, 134227, 33902, 202,
    29771, 153728, 32523, 87268, 55488, 150293, 130520, 39156, 22567, 72008, 31592, 55754, 14325,
    124698, 122775, 80700, 29776, 13703, 158029, 87260, 80176, 101421, 110347, 71968, 153716,
    18906, 101374, 95220, 47179, 148434, 96344, 95534, 78147, 31782, 134339, 61213, 26073, 62953,
    154535, 134947, 7576, 7610, 134352, 26999, 143709, 166442, 163047, 7680, 166375, 1838, 76985,
    95337, 121384, 60762, 916, 34632, 46735, 14156, 39135, 830, 34516, 52832, 46487, 53221, 76871,
    24527, 46742, 81686, 26283, 51289, 26186, 143657, 129998, 154350, 101730, 163057, 46896,
    101577, 166393, 20205, 77246, 127021, 20304, 2569, 141261, 9220, 125412, 96358, 155801,
    163013, 57367, 164887, 155874, 17896, 15339, 110485, 41923, 150862, 92736, 165442, 85079,
    92933, 99137, 20882, 155624, 155659, 47572, 54430, 150661, 98387, 69067, 61536, 180145,
    166190, 166196, 166212, 4332, 180169, 43756, 16373, 28535, 163735, 163750, 121932, 147056,
    164038, 100288, 165035, 180191, 147143, 148888, 81076, 48876]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [33660, 31279, 110454, 77933, 101404, 39420, 72321, 72353, 6653, 59553, 130752, 61095, 119076,
    56031, 136006, 97597, 134301, 49698, 35047, 35063, 80264, 145825, 51216, 24030, 102373, 48546,
    129079, 37766, 173063]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [33660, 18696, 77933, 39420, 72321, 119076, 13542, 51176, 97597, 30891, 6571, 35047, 165372,
    41636, 178326, 149979, 51216, 24030, 163141, 48002, 112710, 151657, 10764, 37766, 180102,
    86468]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [46018, 18698, 175, 21552, 111491, 52497, 72151, 81220, 158362, 46422, 119076, 5710, 153593,
    92328, 150180, 51176, 34508, 30891, 165372, 131225, 51615, 68915, 163141, 163029, 77123,
    163164, 8146, 112710, 10764, 165607, 96524, 84158, 180112, 147397]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [33660, 18698, 31279, 21552, 39420, 72353, 6653, 22095, 59553, 119076, 92328, 153593, 35047,
    19062, 41636, 145825, 180192, 149979, 95553, 51216, 163029, 102326, 102373, 112710, 10764,
    88638, 180112]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (0,4,4) (0,-1,0) (1,0,1) R01.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (0,4,4) (0,-1,0) (1,0,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo1.R01.NegY
