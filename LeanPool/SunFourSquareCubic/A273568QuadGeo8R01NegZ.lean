/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R01Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R01.NegZ
/-- Packed bitset 0 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask0 : Nat := sunMask% [
  "9f99bffbbbfb9d9bbfffffffd9d9f99d99b99999b9ffffff99b9bfbfbbfbf99df99999f9ddfdfdf99fb99f",
  "99bfd9f9b9dddffd99d9bdffffff99bbb9bfd9bffb9fb9bff9b9999bf9g151/bbbfb999b9fffffff9d99f9",
  "99999999d99f99b9ff999f9f99b99bfd99f999f9dddfdddff9999999999d99f999999ff999f9b9dddfddbb",
  "bbbbb9999f9b9fb9bffb99f99f9g145/9d99f9ffffffdddfdfffffff9d99fb9d99bd9dff999d99ff9dd99f",
  "9d999ffd99f9ffffffdddffdfd9999ffffff9ffdf99d999d9dd9b9ddddddfdb999fddddf9f9fb9bff9f99d",
  "fb999db99bffbffbddffdg13/bbbbbb99bb99ffffff9dbd9f99b99bfdfdfd99bbdddfffddf9bfd9ffffff9",
  "9bb9df9b99999f9b9dffdddd9b9dfb9b99f9bbfb9bff99999bb9bg12/bbfbbffffffffbbbffbbbbbfbbbbb",
  "fbbbbfffbbbffbbbbbffbbfffbbg12/bfffbbbbbfbbbbffbbfbbffbffbfffffffbbbbffbbbbbfbbbfbfbff",
  "bbfbfbbbffdddg10/9b9ffffffff999fbf999dbf9f9fbf999fff9999fff999bf9b9fbf999dffddddffbfbb",
  "fffbbbbf9ff9ff9f99g20/9999fffdfffffffbbf99b9b9df9ddg18/d9f9fdb9f99d99f99df9f9fff9f99g1",
  "2/d99f9ddfffffffdfddd99f99d9ff99d99f99dg12/99f9fdbffbbffbffbdfffbbf99fb9d9fffbfffffff9",
  "d9fbffffffffddfffbd9fbf9d9fbf9d9fff9d9fbf9f9fbffdbfffffffffdddffffd9fffbd9fbf9dffbfdd9",
  "fbffddfbfdddfff9dffffbd9fbf9fbfbfbfffbf9d9fbffdfdddffffffddffdfffffffddfdfdddffddfdfdd",
  "ddffdffddfddffdfdfffdfffddffdddddfdddfdffdddffdddddfdddffffffddfdfdfdfdddfdfffffdfddfd",
  "ffffdfffdddddffddg145/d9999fbbbbbf99b9ffffffff999f9ffffffffbbbbf9d9fff9999ff9999bf999f",
  "9f999d9fffffff99b99f9999ff9bb99fd99f9f9d9b9fffffff9b9f9f9999ffbbfbbfffffff99b9dff99f9f",
  "fbbbbfddfdffffffff9fff9fdddddfbb9b9fbbbfff99d9ff9d9fff999f9f999d9fddddffbbbbbf999f9fdb",
  "999f9d99ff9d9bffdfdddfffffff9999g10/99df99bdbg288/9ff99ffbfbbf99fb9fffffff99f9ff99f99f",
  "99f99f99fffffbfbg11/bff99f9dfdffdfffdf99f99f99fffffff99f99f99ffbfddfddf99fd9fb9f99f9bf",
  "fbfbffbbfffffff9d999dfbbbbf999b9fffffffbbbbff99999d9b99fd9999ff99999f99999ff999fdg14/b",
  "bbfbd999f99fd9d99999d99dbbdffffff99b99dffffffdb9fbdbff99fffffffdd9dffffffffd9g10/bfbff",
  "f99ffff999dffb9bdff999dff999dfff99dfff99dffddddfffdddfff9fdff99bdffffffff9ddfffffffff9",
  "fbdffbf9dff9bbg15/bd9f99ffffffb99f9fffffffb9bff9999f99999f999d9fffffffff99df9bf99ff9bb",
  "bffbdddfddf99f99dddfff99bf99999f9999dfbbffffffbfffbbb9ffdf9f9fb9ffff99bbbfbbg144/9d999",
  "9fbbfbb999b9fffffff9999f999999fd999f99f99fff9999f999b9bf99fff999bd9ddddfdf99d999999999",
  "9b99bffffff99f9b9dddfdd9db9fbb99fbf9b9ff9fff9dg151/9f9f9ffbbfbf99ff9fffffffb99fff999fd",
  "f999fff999fff99bf9fbbbfbff99fffffffffdddfdff9ffffbbbfbf99bf9f999f9f99ffbfffdfdf9fbf9ff",
  "bbg13/9f999fdf9df9d9fbbbfb99dfdffffffff999f9f9f9f99999d9999bffdddddf9f99dbfdddfd9999d9",
  "ddddddfb99fbb999d999b9d9bd9fdb99d9ffddddfdb9bbd9ffffff9bdffdbff9d9999bd9ddddddfffffffd",
  "dfdfffffffddddfdddfddddddddfddddfffddddfddddfffdddfdddddddddddddfddfddddddddddfdfddddd",
  "ddffffffdddddddffdddfddddfdfdffdfffdfddddfffdfdfddffffff9fff9fffffff999ff9g12/9f9fffb9",
  "9f9fddffdfffffff999fd9dddffdfd9f99999f9999ff99dddffd99dfb9ffffff99bf99b99f9f9b9fb9bfff",
  "99999f99dd9f99ffffff999b9fffffff999dfd9999f999b9999d99ffbbbbbf999b9bf9f9f9f999d9ffffff",
  "f99b99999999ffffff9999f999d9b9ddddddbbff99bd99df9f9fb9bff999999f99fffffffbbbffb9fbffff",
  "ffff9999ffb99bffd999ff9999ff9999ff9fd9fff9f9ffffffffddddfff999fffb99ff99bbff999fff99d9",
  "ffddddff99bbfffd99ff9b9fffbffbffdddfff9d9b9bfbbbbf999f9fffffff999bf9999bb9ffffff9d9bff",
  "bbfbbfbbbbbbfddffd9f9bdfdddfddf99bd9bd9b9999bb99999ff9fddfffdddfddfffffff9bbbfbbbfbbbf",
  "fb99bbfbbb"]

/-- Packed bitset 1 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask1 : Nat := sunMask% [
  "9f99bffbbbfb999bbfffffff9999f99999b99999b9ffffff99b9bfbfbbbbf999f99999f9ddfdfdf99fb99f",
  "99bf99f9b9dddffd99d9b9ffffff99bbb9bf99bffb9fb9bff9b9999bf9g151/bbbfb999b9fffffff9999f9",
  "99999999999f99b9ff999f9f99b99bf999f999f9d9dfdddff9999999999999f999999ff999f9b9dddfddbb",
  "bbbbb9999f9b9fb9bffb99f99b9g145/9d99f9ffffffdddfdfffffff9d99fb9d99b99dff999d99ff9d999f",
  "9d999bfd99f9ffffffdddffdfd9999ffffff9fb9f99d99999dd9b9ddddddfdb999fddddf9f9fb9bff9f99d",
  "fb999db99bffbbbbddffdg13/bbbbbb99bb99ffffff99b99f99b99bfdfdfd99bbd9dfffddf9bf99ffffff9",
  "9bb99f9b99999f9b9dffddd99b99fb9b99f9bbfb9bff99999bb9bg12/bbbbbffffffffbbbffbbbbbfbbbbb",
  "fbbbbffbbbbbfbbbbbffbbbffbbg11/bbfffbbbbbfbbbbffbbbbbffbfbbfffffffbbbbbfbbbbbfbbbfbfbf",
  "fbbfbbbbbffdddg10/9b9ffffffff999fbf9999bf9f9fbf999fff9999fff999bf9b9fbf999dffddddffbfb",
  "bfffbbbbf9bf9bf9f99bg19/9999fffdfffffffbbf99b9b9df99dg18/99f9fd99f99d99f99df9f9fff9f99",
  "g12/d99f9ddfffffffdfddd99f99d9ff99d99f99dg12/99f9fdbbfbbffbffbdbffbbf99fb9d9fffbffffff",
  "f9d9fbffffffffd9fff9d9fbf9d9fbf9d9fff9d9fbf9f9fbffdbfffffffffdddffffd9fbfbd9fbf9dffbf9",
  "d9fbffddfbfdddfff9dffbfbd9fbf9fbfbfbfffbf9d9fbffdfdddffffffddffdfffffffddfdfdddffddddf",
  "ddddffdffddfddfddfdfffdfffddffdddddfdddfdffdddffdddddfdddffffffddfdfdfdfdddfdfffffdfdd",
  "fdffffdfffdddddffddg145/d9999fbbbbbf99b9ffffffff999f9fffffffbbbbbf999fff9999ff9999bf99",
  "9f9f999d9fffffff99b99f9999ff9bb99f999f9f9d9b9fffffff9b9f9f9999ffbbfbbfffffff99b99ff99f",
  "9ffbbbbfddfdffffffff9fff9fdddddfbb9b9fbbbfff9999ff999fbf999f9f999d9fddddffbbbbbf999f9f",
  "9b999f9999ff9d9bffdfdddfffffff9999g10/999f99b9bg288/9ff99ffbfbbf99fb9fffffff99f9ff99f9",
  "9f99f99f99fbfffbfbbg10/bff99f9dfdffdfff9f99f99f99fffffff99f99f99ffbfddfddf99f99fb9f99f",
  "9bffbfbffbbfffffff9d999dfbbbbf999b9fffffffbbbbff99999d9b99fd9999ff99999f99999ff999fdg1",
  "4/bbbfb9999f99b99d99999d99dbbdffffff99b99dffffff9b9fbdbff99fffffff9d9dffffffff99g10/bb",
  "bfff99ffff999dff99bdff999dff999dfff99dfff99dffddddfffdddfff9fdff99bdffffffff99dfffffff",
  "ff9fbdffbf9dff9bbg15/9d9f99ffffff999f9fffffff99bff9999f99999f99999fffffffff999f9bf99ff",
  "9bbbffbdddfddf99f99dddfff99bf99999f9999dfbbffffffbfbfbbb9ff9f9f9fb9bfff99bbbfbbg144/9d",
  "9999fbbbbb999b9fffffff9999f999999f9999f99f99fff9999f999b9bf99fff999bd9ddddfdf999999999",
  "9999b99bffffff99f9b9dddfdd99b9fbb99fbf9b9fb9bff99g151/9f9f9ffbbfbf99ff9fffffff999fff99",
  "9f9f999fff999fff99bf9fbbbfbff99fffffffffdddfdff9ffffbbbfbf99bf9f999f9f99ffbfffdfdf9fbf",
  "9ffbbfbg11/9f999f9f9df9d9fbbbfb999fdffffffff999f9f9f9f99999d9999bffdddddf9f99dbfdddfd9",
  "999d9ddddddfb99fbb999d999b9d9b99fdb99d9ffddddfdb9bbd9ffffff9b9ff9bff9d9999bd9ddddddfff",
  "ffffddfdfffffffddddfdddfddddddddfddddfffddddfddddfffdddfdddddddddddddfddfddddddddddfdf",
  "dddddddffffffdddddddffdddfddddfdfdffdfffdfddddfffdfdfddffffff9fff9fffffff999ff9g12/9f9",
  "fff999f9fddffdfffffff999fd9dddffdf99f99999f9999bf99dddffd99dfb9ffffff99bf99b99f9f9b9fb",
  "9bfff99999f999d9f99ffffff999b9fffffff9999f99999f999b9999999ffbbbbbf999b9bf9f9f9f999d9f",
  "ffffff99b99999999ffffff9999f999d9b9ddddddbbbf99b9999f9b9fb9bff999999b99fffffffbbbff99f",
  "bffffffff9999ff999bff9999ff9999ff9999ff9f99fff9f9ffffffffddddfff999fffb99ff99bbff999ff",
  "f99d9ffddddff99bbfff999ff9b9fffbffbffdddfff9d9b9bfbbbbf999f9fffffff999bf9999bb9ffffff9",
  "99bffbbfbbfbbbbbbfddffd9f9bdfdddfddf99b99b99b9999bb99999ff9fddfffdddfddfffffff9bbbfbbb",
  "fbbbffb99bbfbbb"]

/-- Packed bitset 2 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask2 : Nat := sunMask% [
  "g11/bbg17/dfdg15/9fffbfbfffffffdffbbffffbdfffffffdg13/bbffffffffdfffffffff9fffbbffdfff",
  "ffdfbbbfffbbffdg179/dg25/bfffdg17/dg13/bg11/bg11/bfffdfffffdfbfffffbfffdg161/dfdg18/df",
  "fffffffdfffffdfdfffffdg15/dffdffdffdg20/dffdg14/dg19/dfffffbg43/dfff9fffff9ffffffddfff",
  "dddfffdg17/9g11/bbffffffdfffdfffffffdffffdffffdfffffbbg66/bg39/bg25/bfffbg23/dg41/bfff",
  "fffbg10/dg11/bbffff9g42/bffffdg35/ddg16/dg12/dffffdg12/dg11/dg23/dg22/ddbfffbg49/bfffb",
  "g35/bg31/bfffbfbg23/dfffdg18/dffffffdg29/dfffddfffffddfffffffffdg12/dg34/dg189/dfffffd",
  "g17/dg11/dg59/dg14/bffdg17/dg29/dffdfffff9g14/dffbg14/dg35/dg469/dg17/9fffff9g77/9g151",
  "/bfffbfffffffbfdg15/dfdfddffffffdfdg17/dffdbg10/dffffffdfdffffffffdffffffffdfbg19/dfdf",
  "bdffff9g439/bfffbfffffff9g19/dfffffffffdfdg17/dg51/9fffbg17/bfffffffbg10/bg36/dfffdf9g",
  "11/bffffbg12/bffffbg36/dffffdbffffbfffffbg16/dg13/dg11/dg11/dg10/dfffffddfffddfffffdg3",
  "4/ddg66/dfdg21/9fdfffffdfffffdfff9g29/9g17/bg15/bfffffffffdfdg27/dfffffffbfffff9g12/bg",
  "11/dffdfbg15/dff9g10/bbffdfffffdffdffff9fffdff9g48/bfffffbg59/bg11/bg61/dg17/dfffffdg6",
  "2/bg11/b"]

/-- Packed bitset 3 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask3 : Nat := sunMask% [
  "g11/bg20/dg29/dffbg38/dg14/bffdg497/dfffffdg23/dg29/dg17/dg86/dfffffddg34/bg18/dg226/b",
  "g23/bg89/dg29/dg257/dffffffdg64/dg230/dg125/dg29/dffdfffff9g17/bg774/bg29/dffffdffffff",
  "dg22/dg11/dg17/dg524/dg17/dg51/bg29/bg125/dg47/dg11/dg11/dg10/dfffffddffffdg108/dfdg29",
  "/dg39/bg227/bg59/bg73/dg17/dg68/bg12/"]

/-- Packed bitset 4 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask4 : Nat := sunMask% [
  "g11/bg18/dg31/dffbfffffbdg31/dfffffffffbfffbbffdfffffdffbffffffffdg287/dg182/dffffffff",
  "dfffffdg26/dg26/dg17/dg25/bg53/bffffffdfffffddg21/bg11/bg36/bg106/bg95/bffffffbg22/bbf",
  "fffbg132/dg11/dg47/dg179/dffffffdg40/ddg247/dfffffdg29/dg697/bg259/dffffdffffffdg22/dg",
  "11/dffffffdg10/dg10/bg667/dg29/bg41/dg47/dg11/dg11/dg10/dffffffdffffdfffffdg402/bg59/b",
  "g160/bg12/"]

/-- Packed bitset 5 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask5 : Nat := sunMask% [
  "g11/bg50/dffbg38/dg14/bffdg227/dg59/dfffffdg173/dg20/dffffffffdfffffdg26/dffdffdg20/df",
  "fdg14/dg86/dfffffddg34/bg18/dg340/dg29/dg29/dg48/bg53/bg101/dg22/dffffffdg29/dffffdg29",
  "/dg230/dg164/bg17/bg774/bg41/dg22/dg11/dg17/dg30/dg593/bg10/bg36/dg22/bg54/dg47/dg11/d",
  "g11/dg10/dfffffddffffdg108/dfdg35/dg77/dg29/dg26/bg11/dffdg17/dff9g14/dg309/"]

/-- Packed bitset 6 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask6 : Nat := sunMask% [
  "g11/bg18/dg31/dffbffffffdfffffffdg23/dfffffffffdffffbffdfffffffffbffffbffdg209/dg65/dg",
  "11/dg182/dffffffffdfffffdg26/dffdffdg20/dffdg14/dg69/dg16/dfffffddg34/bffffffdg11/dg16",
  "/bg132/bg76/bg23/bg89/dg47/dg11/dg23/dg203/dffffffdg64/dg230/dg17/dg71/dg867/bg41/dfdg",
  "17/dffdg11/dg17/dffffffffdg21/dfdg602/bg36/dfffffdg34/bg36/dfffffbffffbfffffbg30/dg11/",
  "dg11/dg10/dfffffddffffdg41/dg518/dfffffdg74/b"]

/-- Packed bitset 7 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask7 : Nat := sunMask% [
  "ffffbffffffbffffbg13/dfffffbfffbbg20/dffbffffffdg21/bfffffffffdfffffffff9fffbbbfdfffff",
  "fffbbfffbbbffffbg153/bfffffbbg25/dffbffdfdfdfdfff9fffffffbfffdg13/9fdb9fffff9g10/bbfdf",
  "ffffbffbbg13/bffb9fffdfdg180/dffffffffdg32/dg26/dffffffffdffffffffdg20/ddfff9ffffffbg2",
  "8/bfffffffdfffdffffb9ffffffddfffdddffffdg15/bbg11/bfffffffdffbdg12/bfffb9fffffbbg16/bg",
  "23/bg25/bg39/bfffffffbg11/bfffffbfffbfffffbfffdg13/dg27/dbfffffbfffffb9fffffffffdfffff",
  "ffdg10/bbfffff9g27/dg13/bfffdf9f9g34/dfffffffffbfffffbg14/9g28/dg18/9ffbfdbg14/bffbfff",
  "fdg160/dg13/dffffdffffdddfffffffffdg31/dfffddffffddg16/ddg28/ddg160/dg33/dfdfffffdffff",
  "ffdffdfddg16/dfffffddffffffffdg14/dg459/bfffffbg41/bg35/bg65/bbg23/dfffdbfffffbffffdbd",
  "fffff9fffdg23/db9fffffdfffffffffdfbg29/dfffffffdg47/dg23/dg41/dg29/bfdf9g25/dfffddbfdf",
  "9ddfdg17/dffdg11/dffffffdg10/dffffffffdfbfffffffbg21/9g594/bg24/bffbf9ffffffdfffffdg11",
  "/9ffff9dg11/bffbf9g18/dffffdbffbfbffffffbfffffbffbfbfffffbdfdfdg11/dg13/dfffffffdfdfdf",
  "dfffffffffdfffffffdffdfffffddfffddg44/dg167/dg32/dfffffdffdbfffffbg32/bfdbg16/dbffffff",
  "fdbfffffbg11/bffbfdbfdffdfffffffffbg29/bfffffbffffffffbg32/bfffffbg20/bffbg29/bfffffbb",
  "fffffbg28/bg11/bbg72/bfffbbfffffbb"]

/-- Packed bitset 8 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask8 : Nat := sunMask% [
  "ffffbg25/dg31/dffbffffffdg31/dfffffffff9fffbbffdffffffffbbfffbbfffffbg153/bfffffbg42/b",
  "g25/bg21/bfffffffbffbbg16/bbfffdg182/dffffffffdg32/dg26/dffffffffdffffffffdg20/dffffbg",
  "43/dfffffffffbffffffdffffffdffffdg15/bbg11/bfffffffdg20/bbfffffbbg114/bg17/bg55/dg12/b",
  "bfffffffffdg19/bfffffbg41/bfffdfbfbg94/dg18/9ffbfdg15/bfffffffdg174/dffffdffffffdg41/d",
  "ffffdg23/dg29/dg194/dg14/dffdg26/dffffffffdg474/bfffffbg184/dbffffffbfffdg129/dg65/dg5",
  "9/dffffdffffffdg22/dg11/dffffffdg10/dg10/bfffffffbg21/bg667/bg29/bffbffffffffbfffffbff",
  "bg38/dg11/dfdfffffffffdfffffffdffdg56/dg462/bbg120/bfffbbfffffff"]

/-- Packed bitset 9 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask9 : Nat := sunMask% [
  "g16/bg19/bfffbbg20/dffbffffffdg21/bfffffffffdfffffffff9fffbg12/bbfffbbfffffbg202/bffff",
  "fffbg39/bfffffffbfffbg13/bfffbg186/dffffffffdg32/dg26/dffffffffdffffffffdg20/dg48/dfff",
  "ffffffbffffffddfffffdffffdg16/bg11/bfffffffdg21/bfffffbbg66/bg47/bg11/bfffffbg55/dg95/",
  "dfffbg113/9g203/dffffdfffffddg41/dg10/dg17/dg29/dg922/bfffdg25/bg15/dfbg85/dg65/dg59/d",
  "ffffdbfffbddg22/dg11/dffffffdg10/dg10/bfffffffbg21/bg757/dg11/dfdg17/dffdg520/bg47/bg7",
  "2/bffffbfffffbf"]

/-- Packed bitset 10 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask10 : Nat := sunMask% [
  "g11/bg18/dg31/dfffffffffdg31/dfffffffffdffffbbfdffffffffbbffffbfffffbg186/dg11/dg11/bg",
  "19/dg53/dg182/dffffffffdg32/dg26/dffffffffdffffffffdg32/bg36/dg16/ddffffddffffdg36/dg2",
  "8/bg66/bg65/bg55/dg95/dfffbg65/dg47/dfffffbg197/dffffdffffffdg46/dg23/dg29/dg194/dg14/",
  "dfffffdg23/dg674/dg11/dg23/dg243/dfdg17/dffdg11/dg17/dffffffffdg626/bg36/dfffffdg34/9g",
  "18/dffffdfffffbg12/bg10/bg30/dg11/dg11/dg10/dfffffddffffdg629/bg11/b"]

/-- Packed bitset 11 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask11 : Nat := sunMask% [
  "g30/dfffffbffffbg20/dfffffffffdg31/dfffffffff9ffffbbfdffffffffbbffffbfffffbg210/bg47/b",
  "g208/dffffffffdg32/dg26/dffffffffdffffffffdg20/dg48/dg16/ddfffffdffffdg36/dg28/bg66/bg",
  "65/bg13/dg41/dg95/dfff9g113/9fffffbg197/dffffdfffffddg41/dffffdg23/dg29/dg902/dg11/dg1",
  "1/dg227/dg33/bfdffddfdg17/dffdg11/dffffffdg10/dg18/bg646/dg71/dg30/dfdg27/dfffffffdfff",
  "dfdg17/dffdg336/bfffffbg11/bg286/bg11/b"]

/-- Packed bitset 12 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask12 : Nat := sunMask% [
  "fffffffbbffb9ddg15/9dfffbg12/9dbfffbffffbffdfffbbbffffdg17/bg12/dfffffffffdffffbbfdfff",
  "ffffffbffffbg157/bbfffd99g15/9bfffdffffff9fbfffffffff9dfffffddffdbbfffddfdffff99ffffbb",
  "fffb9g28/bd9fffbf9g173/dg20/dffffffff9ffffdfffffdbg20/dff9ff9g23/9fffffdfffff9fddfffff",
  "dg63/dfffffdg10/ddffffddffffdg17/dffffffdffffdffffffdg11/dg71/bg11/bg23/bg29/bg11/bg25",
  "/9g20/bffffffff9g20/bff9fffffdg11/bffbg32/9fffffdffffffffbg37/dfffdg29/dfffffdfffffffd",
  "fffdfdfffffffffdg23/dg24/bg29/bg11/9fffff9dbfff9fbffffdg10/ddfffffdg10/bg30/dg10/bg24/",
  "dg16/ddfffdffffffdg12/dfffffffffddffffdddfffdg29/dfdfffdg12/dg163/bfffffbfffff9g35/9ff",
  "fff9fffffdfffff9g23/bg29/9g29/bg35/bfffffbg16/bfffbfffffffbbffffbbffbffbffbg26/bg453/b",
  "fbfffffffff9dbg15/ddg10/df9fff9d9fff9ffffffddg17/bfffffdfffbdg10/dg23/df9g17/bg10/bg28",
  "/bfbfffffbfffffbffffbfffffbbg21/bbbg27/bfbfffbbbg15/bfbg10/ddg15/bg11/9f9g16/ddffdbfbf",
  "ffffdffdfffffffddffffdfffdffffffdfdg21/df9g602/bdg18/bfffbg12/dfffff9ffffbg19/bfffffff",
  "ffbbffff9ffffffdg10/dfbfffdffffffdfffffbffffbg19/dg16/ddg10/dffffffdffffddfffffdfffdff",
  "fffdddfffdfdg11/dfffdg12/ddfffdfffffdg36/9g29/9fdfffbg17/dfdffdddfffdffbff9fbg16/dfdff",
  "bfffffffbfffdbdffff9f9g17/bffbfffffffd9g35/bffffddffbf9fffbfbbffbfffffffddffdf99g17/df",
  "f9fffffffbfffffd9fffffdffffffffbg14/bg22/9g12/9ffffddfffffdffff9g17/9bffffbbffffbg12/d",
  "ffffdfffffbfffffdfffffbg16/bfffffffbg39/bg17/9f9g11/dffdffbfffbbbg15/dffffdffffffffbff",
  "fbfbfffbg11/"]

/-- Packed bitset 13 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask13 : Nat := sunMask% [
  "g13/dg40/bfffffffdg10/dg17/bg12/dg14/bffdfffffffffbffffbg205/dfffffdg29/dg29/dg358/dg1",
  "6/dfffffddg34/dg90/bg35/bg41/bg299/bg53/bg35/bg41/bg24/dg28/dg12/dfffffffffdffffffddff",
  "fdg29/dg194/dg35/dg160/bfffbg13/bfffbg547/dg226/bg41/dg725/dg41/bffffbg36/bffffbg48/dg",
  "11/dg10/dfffffddffffdg108/dfdg28/dg11/bg29/bfffffdg35/ddg40/dg11/bfffbfffffffdfffdfddg",
  "17/dff9fffffffbffffffdg82/9g17/dfffffbg29/bfffffdfffffbg107/bg52/"]

/-- Packed bitset 14 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask14 : Nat := sunMask% [
  "ffffffffbffbbg17/dg17/dfbfffbfffffffdfffbfbg35/dfffffffffdffffbffdfffffffffbffffbg158/",
  "bg53/dg59/9g179/dg20/dffffffffdg35/dffdg108/dg16/ddffffddg41/dg95/bg65/bg25/9g29/9g20/",
  "bff9fffffdg11/bffbg32/9g339/dffffdffffffdg259/dg35/dg17/dg665/bg273/bg13/dg27/df9g17/d",
  "ffdbfbffffffffdg17/dffffffffdg626/bg36/dfffffdg34/bfffffbg36/bffffbg36/dg11/dg11/dg10/",
  "dfffffddffffdg17/dg23/dg36/bg145/bg35/bg20/bg11/dffbg35/bg29/bg35/bg35/bfffffbg125/dg1",
  "7/bg57/"]

/-- Packed bitset 15 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask15 : Nat := sunMask% [
  "g12/dg17/bg18/dbfffbfffffffdfffffbffffdg17/bg12/dfffffffffdffffbffdfffffffffbffffbg163",
  "/dg41/dfffffdfffdfffffdg19/bg29/dg358/dfffffdg17/dg29/dg95/bg11/bg23/bg41/bg349/bfffff",
  "bg129/dg22/ddffffddffffdg404/bg16/bg17/bbfffffbffbg26/bg453/bg47/bfffffbg35/bg103/bfff",
  "ffbffffbfffffbbg21/bbbg29/bfffbbbg15/bg13/dg15/bg31/dfffbfbfffffdg27/dfdg23/bg603/dg22",
  "/bg12/dg46/bg23/dg12/bffffbg60/dg10/dfffffddffffdg41/dg66/dfffffbg17/dffffffdg11/bg16/",
  "dg12/bfffffdffffbfbg28/dg41/dg11/bfffbfffffffdfffdfdg29/bg59/bg12/dffffddfffffdffff9g2",
  "3/bbg28/bfffffdfffffbg84/bg17/bffffbbg29/bfffffbg15/"]

/-- Packed bitset 16 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask16 : Nat := sunMask% [
  "g12/dfdg15/9ffffbg12/9dbfffbffffbffdfffbbfffffdg17/bg12/dfffffffffdffffbbfdfffffffffbf",
  "fffbg217/bg17/bfffffbg388/dfffffdg10/dfffffddg29/dg11/dg83/bg11/bg53/bg11/bg25/dg20/bg",
  "29/bffffffffdg11/bffbg32/9g165/bg29/bg17/9dbfff9fbffffdg10/ddfffffdg10/bg30/dg10/bg41/",
  "dffffdffffffdg22/ddffffdg41/dg938/bfffffbg135/bfbfffffbfffffbffffbfffffbg22/bbbg29/bff",
  "fbg17/bg12/ddg47/dfffbfffffffdg10/dg16/dg652/bg12/dg46/bg17/dg18/bg42/dg17/dffffddffff",
  "fdfffdfffffdddfffdfdg28/ddfffdfffffdg66/9fffffbg17/dfffffddfffdfffff9fbg16/dfdg10/bfff",
  "dg37/dg41/dg23/dfffdfdg35/dg53/bg12/bg16/bg17/bfffffbbg28/bg28/bg47/bg31/dfffffbfffbbb",
  "g29/bfffffffffbg11/"]

/-- Packed bitset 17 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask17 : Nat := sunMask% [
  "fffffffbbffb9d9g15/9dfff9f99ff9ffffff99bfffffbffbf9dffd9dfff9ddg12/dffff9g12/dffffffff",
  "fdffff9bfdffffbfffbbffffbf9bff9g151/bbfff999g15/bbg10/9g11/9fbffffddfff99ffffdfdg10/b9",
  "fffb9ffff999fffffffffdddffffbbfffb99ffffbg11/99g147/9fdff9ffffffdddg15/9ffffdffffff9f9",
  "fff9ddfff9d9g15/ddg16/bffffb9dfffdffffffdfdffdfdbff9fddfffbffffbbffffbffffffdffffbffff",
  "fbg19/bfffbfbfffbffffffddffffd9fffbfdfffdf9fffddffffdg13/9fffffbfffbg12/ddfffffdffffff",
  "fffbfffffffdfffbg12/bbg17/bffffffbfffbbbffffbbg10/bffffbbg23/bbfffbbg22/bbg10/bg25/9g1",
  "6/bfffbf9fffbfb9g11/dffbf9fffbfdffffffdg11/bffbf9g29/b9g16/99fff9g29/b9fffffdfffffbfff",
  "ff9g16/b9g17/9g28/d9ffffbffffffbg11/9g153/dfffffffdg16/ddfffdffffffdg12/dg10/dffffdg17",
  "/dg19/dfffdfdg23/dfffdg866/9g10/bbg16/9ffffffdffffb9fffff9ffff9fffff9dg23/dffffdfffff9",
  "9g28/bg46/b9fffff99fffbfffffbbbfffb99ffff9dffff9fffffddg10/9ffffbbbg23/bfffbf9fffbg17/",
  "bf9ff9fffffffddg23/dff99f9fffffffffbffffbfddff9fffffbfffffdfffffffdffffbdbffb9d9ff9ffd",
  "g14/bffffffbffffbfffffbg590/bffbg19/bfffbf99ff9fb9fffdddfffdfdffffddffdffffffdddg10/99",
  "ff9ffbffbbfbffbffdfffdfdffdfbbff9g12/bffffff99ff9dfdg10/dg16/ddfffffddfffffdffffddfffd",
  "ddffffddffdfdfffddddffdg13/dfffffddfffffffffdddffddffffdfddg33/bg53/bbfffbg13/bffffbbf",
  "ffbg19/bfffbg17/bfbfffbdfbff9ffffffddg16/99fffffdfffdbfbfffbbbfff99bffbf9fffbg19/9bg11",
  "/bffbg11/dfbfff9bfbfffbffffbbffffbfbbff9fffffffbbfffbbg16/bbfffffbffffbbbfffbbbfffbfff",
  "fffbg23/bbfffffffffbfbg17/bfffffbfffbbg16/bg29/b9fff9g12/bbg11/ddg10/ddg11/bfffffffffb",
  "99ff9ffdfffffdffdfffffff9bfffbbfffbfffffbfbfffb"]

/-- Packed bitset 18 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask18 : Nat := sunMask% [
  "ffffffffbffbbfbg15/dg17/dfbffffffffbffdfffbfffffdg31/dfffffffffdffffbbfdfffffffffbffff",
  "bfffffbg152/bg33/9g11/9fffffffdfffbg19/9g35/dg17/9g182/dffffffffdg68/dffffffffdg69/dff",
  "fffdffffbfffffdfffffddffffdg36/dg28/bg44/bfffffbg15/bg25/bg27/bg11/bg55/9g20/bffffffff",
  "dg14/bg32/9g339/dffffdffffffdg46/dg23/dg29/dg878/bg35/dg11/dg23/dg201/bg41/9f9g17/dffd",
  "g11/dg26/dg626/bg36/dfffffdg34/9g18/dffffdg18/bg10/bg30/dg34/dfffffddffffdg41/dg36/bg1",
  "75/bfffffbg35/bg26/dffffffffbg17/bffdffffffffbg35/bg41/bg143/bg50/bfffffb"]

/-- Packed bitset 19 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask19 : Nat := sunMask% [
  "g11/bbg17/dffffdffdff9ffffffdg13/dffdffffffdg31/dfffffffffdffff9bfdffffffffbbffffbffff",
  "f9g444/dg17/dffffdffffff9fdfffdfffffdg17/dg23/bg11/dffffdffffffffdfffbffffbbg11/dg10/b",
  "g36/dfffffdg10/dfffffddffffdg23/bg12/dg16/bg11/bg12/bg53/bg29/bg35/bg55/dg77/dg17/dfff",
  "9g113/dfffffbg197/dffffdffffffdg46/dg23/dg29/dg902/dg11/dg11/dg227/dg35/dff99fdg17/dff",
  "9fffffbfffffdg17/bbffffbg17/bg17/bg623/dg71/dg30/dfdg27/dfffffffdfffffdfffffffffdfffff",
  "ffdffdfffffddffffdg251/dg71/dffffffbfffffbfffffbg10/dg42/bg53/bg29/bg113/bg46/b"]

/-- Packed bitset 20 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask20 : Nat := sunMask% [
  "fffffffbbffb9fdg15/dffffbg12/9dbffffffffbffdfffbffffffdg17/bg12/dfffffffffdffffbbfdfff",
  "ffffffbffffbfbbffbg446/dg20/dffffffffdffffdfffffddg38/bg19/dfff9g24/dg47/ddffffddfffff",
  "dfffdfffffddffffdg36/ddg23/dg46/bfffffffbg10/bffffbg24/bbg27/bbg10/bg25/9g20/bffffffff",
  "9g20/bffffffffdg11/bffbg32/9g17/bg296/dg24/dffffdffffffdg23/dffffdg17/dg53/dg878/bg29/",
  "bfffffbg135/bfffffffbffffbbffffbfffffbg17/bffffbbbg27/bfbfffbg22/dfffffffddg47/dffdg11",
  "/dfffffffdg645/bg19/bfffbg12/dfffffdg34/dfffffbg12/dg23/bffffffbfffbdg12/dg17/dg17/dff",
  "fffdfffffdfffdfffffdddfffdg30/dg10/dg36/bg72/bg29/bg21/bfbfffbfffffdfffffffdg41/dg29/d",
  "g57/dfffffffbbg22/bg12/bg16/bg23/bbg57/bg47/bg37/bg34/9bg14/bfbfffb"]

/-- Packed bitset 21 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask21 : Nat := sunMask% [
  "g11/b9fdg15/dffff9ffdffdffffff9bfffffffffbffdffd9ffffddg18/bg12/dfffffffffdffffbbfdg14",
  "/bg438/9ffff9ffffffffdg15/dffffdffffffbfdfff9fffffdfdg15/dg22/b9ffffdg17/9ffffffbg17/d",
  "g47/dfffffdg10/dfffffddffffdg36/dg71/bffffffbg11/bffffbg24/bffffbbg60/dg16/bg12/dg16/b",
  "g12/dg16/bg29/bdg16/bg297/dg24/dffffdffffffdg28/dg17/dg53/dg895/bg18/dg10/bdg35/dg28/b",
  "g47/bg10/bffffffbg11/bfffffbg17/bg34/bfffffbg22/dffffffffdg23/dffdg17/bffdff9fffffbfff",
  "ffdg18/9fdff9g17/bffffffbg10/bg593/bg19/bfffbfffffdffdfffffdfffdfdfffffdfffffffffdfdg1",
  "0/bfffbffffffbffffbffdfffdg30/bdffbdg43/dfffffdfffffdfffffdffdfffffddfdffdg20/dfffffff",
  "ffdfffffdffffdg168/dffffdffffffdg17/dg10/dg12/dg64/dg23/dg31/bg10/bg18/bg23/bg89/bg16/",
  "bbg46/bbg23/bg15/bfffffb"]

/-- Packed bitset 22 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask22 : Nat := sunMask% [
  "ffffff3fef321fdf001fcf081fcff41fcfa81fcf005fff449fcffcffff62ffcf90ffffff5fcf54ffffff1f",
  "ff911fff1cffffff1fcf001ffff21fcf201fcf0f3fefa21fcf001ffff07f6f327f6f327f7f327f7f3aff6f",
  "faffffffff6ff67fff3afffffeff7f32ffefb2ffffff7f6f77ffffff7f7fb37fff3fff6f327f7f3b7f6ff2",
  "7fff3b7f6f7f7f7f337f6f327f6fb29fdf9f3f7f335fff551f5f1dfffff11f5f991f5f111fdf11bf5f95ff",
  "7f11ffdf551fff117f7f7fffffff5f7ff5ffffff1f5f115f5f151f5ff91f5f3f1fff1f7f7f331f5f191f5f",
  "911fdf00ffffffdfdf88ffcf081fdff11fcf8a9ffff11fff19ffefacffdf04ffffff9fff205fcf54ffffff",
  "1ffff15fcf4cffcf009fcf40ffffff9fcfa01fcf0f3fff237fef229fcf001f4f183f6faa5fdf08bf6faa1f",
  "4ff89f5f8cffffff9fcf8f9ffffcff7f08ffff185fff4c5f4ffdffffff3f7fbbffffff1f4f081f4f081f4f",
  "f9ff7f281f4f0f3f6f3a9fcf881f4f289fcf88bf6ffaffffffdf4f289f4ff8bfcf8c9f4f2f9fcf089fff8c",
  "ff5f08ffcf5c9fff08df4f7dffffff9f7ff99f5f0f9f4f089f4f08ff6ffe9f5f289f4f0fbfefaa9f4f0c9f",
  "4f081f5f11ffffff1f5f1f1f5f195f5ff11f5fbf1f5f111fdf119f5f95ff5f51ffdf511fff115f7ff5ffff",
  "ff5f7ff51f5ff93f5fff9fff9b3f7ff3g12/3fff331fff111f5f139f4f0fffffffff5f4f1f4f0f5fffff1f",
  "4fff1f5f1f1fdf1f9f4fffffdf8fffef3f1fff0f5f4f5fffffff1f7f9f1f4f0f5f6f4f3f6f2f1fcfff1f4f",
  "2f1fcf0f3f6fffdfcfaf1f4f0f9f4f0f3f6f2f3f5f0f1fcf0fff4fff1f5f9f3f6f2f1fcf0f9f5f9fff5f0f",
  "ffcf5fffff0g13/3f7fbf1f4f0fffffff9f4f0fffffff1fff2f1fdf5fffffff3f6f2f1f4f0f9fcfbfbfeff",
  "f9fdf9fdfcfdfdfcfff9fcf9f9fcf9fffffff9fcf9fffff9fffff9f9fff9fffeg13/9f9fff9fffcf9fffcf",
  "9f9fcfff9fcfbf9fcf9fbfefff9fcf9fbfef9fbfcffc7f6f261f5f041f4f0c1f4fff1f4ffc1f4f041fcf04",
  "9f6f84ff5f14ffcf141fff245f6ff4ffffff1f7f959f4f0c9f4ff69f4f051f4ff41f4fa61f4f0f3f6f2f3f",
  "6f279fefccffcf89bfefaa9fff889fcf889fcff89fcfc89fcf889fff889fdf9dffdf88ffcfb89fff88g12/",
  "dfff99bfcf889fdf88ffcfce9fcff89fcfa89fcf8fbfeffadffff8bfffaa5f4f04bfefae9fdf045f5f5c3f",
  "4ff43f4ffd3f6f275fcf449f4f84ff7f26ffff141fff045f4f54ffffff1fff955fff0c1f4f051f7f04ffdf",
  "fd9f4f241f4f0f3f6f2f9fef8c1f4f0f3f7ff27fef2fbf7f223f6f6a3f6ff33f6faf3f6f233fef2abf6fa6",
  "ff7f22ffef3f3fff227f7f76ffffff3f7ff37fff7e3f6f22ffffff3f6ff6ffffff3f6f2f3f6faf3f6f22ff",
  "ffffff4f1g15/cf1aff7ff3ff6fbaff4f10ffff10ff4ff4ff5f10ffff10ffffffff4f55ffffffff7f91ff4",
  "f1cff4f10ff4f36ffffffffcfb8ff4fffff6f32ff4ff0ffcf301f6f203fef22ffffff1fff4f3f6ff21f5f9",
  "91f4f113fef229f4f8cff5f00ffff101fff30ff4f5cffffff5f7ff11f5f2a5fcf443fcf811f4ff13f6f229",
  "fcf8f3f6f2f5f4f441ffff2ffffff3f6f235fff441f4f5fffffff1f5ff91f4f001fcf009f4f84ffffffffc",
  "f10ffff205f4f74ffffff1f7ff13f6f2aff4f009f4f101f5ff01f4f609fdf9f3f6f231f4f001f4f00bf7f0",
  "4ff6f77bf5ff8bfff08bf6ff2bfcfc8bfcf18ffffffff4f84ff5f54ffcf10bfff00ff4f7fffffffbf7f99f",
  "f4f4cbf4f10bfcf04bf4ff0ff6f20bf5f1fbfefaaffcf8abf4f001fff087ffffa5fff28ffff0f1ffff8fff",
  "fff1ffff91fff189fff8fffff5cffff983fff485fff5cffffff1fff991fff09ffffff1fff281fffff1fff2",
  "f3fffafbfffaa1fff085fff081f4f043f6f221f5f001f4f081f4ff01f4f881fcf001fcf00ff4f84ff7f62f",
  "fcf10ffffff7fffd4ffffff5ffff51f4f889f4f009fff001f4ff01f4f215fcf4f7f6f2f1fff829fcf8c1ff",
  "ff0fffff25ffff01ffff81ffff01ffff81ffff41ffff0bffff6g11/c5ffff47ffff4ffffff1ffff31ffffa",
  "1ffff0ffffff1ffff01ffff11fffff7ffff61ffff03ffff25f7f243f6f229f7f281f6f281ffff81f7fbf5f",
  "6ff01fef20ffffffff7f20ffef3c1fff205f6f74ffffff1f7fb13f6f68ffffff1f7f311f7ff11f6ff01f6f",
  "2fff6fef1f6f20ffff3f9fcf88bfefaaffff98bfcfafffcffc9fffac9fcf889fcf88ffcf8cffffb9ffcf9c",
  "9fffa8ffeffeffffff9fff999fcf88ffffffbfefaag16/8fffffffbfcf989fdf99g150/3f6f227fff4c3f6",
  "f2fbf4ff13f6faa3f4f403fcf00bf4f84ff5f80ffcf54ffffff7f4f54ffffff3f7f91ffffff3f4f013f4f2",
  "8bf6ff03f6f223f4f0fbfefaa3f4f0f3f4f205f4f4f7f6f665f7f445f4f4c5f4ff45f6fcf5f4f44dfcfccd",
  "f4fc4ff5f54ffcf54dffffc5f4f54ffffff5f7fd75f4f4c7f4f445f6fc45f5ff5ffffff5f6f4fffefee5f4",
  "f44g150/1f6ff83f6f225f7f4c3f6f2a5f6ff41f6f8c5f7f111fef009f7f97ff7f00ffef105fff447feff6",
  "ffffff1f7f9f1f6f083f6f825f6f44bffff03f6f201f6fff7fef769fef88bfef881fdf91g12/9fcf881fcf",
  "ff3fefaa1fcf821fcff0ffffffffdf8fffff901fff80dfcfdcffffff1fff919fcf881fcf801fdf801fcff0",
  "1fdfa0ffcf8f3feff23fefa25fcfc67f6f2f3f7f3f3f7fff3f6f2f3f6fff3f6faf3fff2f3fef2fbfefafff",
  "7f2fffef3fffffffffefffffffff7f7fffffffff3f6faf3f6f2f7f6fffbf6f2f3f6f2fbf6f3fff7f2f3f6f",
  "2f"]

/-- Packed bitset 23 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask23 : Nat := sunMask% [
  "ffffff3fef221fdf001fcf081fcff01fcf881fcf005fff449fcffcffff22ffcf10ffffff5fcf54ffffff1f",
  "ff911fff08ffffff1fcf001ffff01fcf201fcf0f3fef221fcf001ffff07f6f327f6f327f7f327f6f3aff6f",
  "f2ffffff7f6ff27fff32fffff6ff7f32ffef32ffffff7f6f77ffffff7f7fb37fff3f7f6f327f7f337f6ff2",
  "7f7f337f6f3f7f7f337f6f327f6f329fdf9f3f7f335fff551f5f19fffff11f5f991f5f111fdf119f5f95ff",
  "5f11ffdf551fff117f7f7fffffff5f7fd5ffffff1f5f111f5f111f5ff11f5f3f1fff1f3f7f331f5f111f5f",
  "111fcf00ffffff9fdf88ffcf081fdff11fcf881ffff11fdf11ffcf84ffdf00ffffff1fff005fcf54ffffff",
  "1ffff15fcf4cffcf001fcf00ffffff1fcf201fcf0f3fff233fef221fcf001f4f083f6f2a1f5f083f6f2a1f",
  "4ff81f4f88ffffff9fcf8f9ffffcff5f08ffcf185fff4c5f4ffdffffff3f7fbbffffff1f4f081f4f081f4f",
  "f9ff4f281f4f0f3f6f2a9fcf881f4f089fcf88bf6ffaffffff9f4f089f4ff89fcf889f4f0f9fcf089fff8c",
  "ff5f08ffcf5c9fff08df4f5dffffff9f7ff99f4f0f9f4f089f4f08ff6ffe9f4f289f4f0fbfefaa9f4f089f",
  "4f081f5f11ffffff1f5f1f1f5f191f5ff11f5f9f1f5f111fdf119f5f95ff5f11ffdf111fff115f5ff5ffff",
  "ff5f7ff51f5ff91f5fff9fdf993f7ff3g12/3f7f331fff111f5f111f4f0fffffffff5f4f1f4f0f1fffff1f",
  "4fff1f4f0f1fdf1f9f4fffffdf8fffef3f1fff0f5f4f5fffffff1f7f9f1f4f0f5f4f4f3f6f2f1f4fff1f4f",
  "2f1f4f0f3f6fff9fcf8f1f4f0f1f4f0f3f6f2f1f5f0f1f4f0fff4fff1f5f9f3f6f2f1fcf0f9f5f9fff5f0f",
  "ffcf1fffff0g13/3f7fbf1f4f0fffffff1f4f0fffffff1fff2f1f5f1fffffff3f6f2f1f4f0f9fcf9fbfefb",
  "f9fdf9fdfcfdf9fcfff9fcf9f9fcf9fffffff9fcf9fffdf9fffff9f9fff9fffefffffffff9fff9f9fff9ff",
  "fcf9fffcf9f9fcfff9fcfbf9fcf9fbfefff9fcf9f9fcf9f9fcffc3f6f261f5f041f4f0c1f4fff1f4ffc1f4",
  "f041fcf049f4f84ff5f04ffcf141fff045f4f54ffffff1f7f951f4f0c1f4ff41f4f051f4ff41f4f241f4f0",
  "f3f6f2f3f6f279fcf8cffcf89bfefaa9fff889fcf889fcff89fcf889fcf889fff889fdf9dffdf88ffcf989",
  "fff88g12/9fff999fcf889fcf88ffcfcc9fcff89fcfa89fcf8fbfeffa9ffff8bfffaa1f4f04bfefae1f5f0",
  "45f4f4c1f4ff41f4ffd3f6f275fcf449f4f84ff7f26ffcf141fff045f4f54ffffff1fff951fff0c1f4f051",
  "f4f04ff5ff51f4f241f4f0f3f6f2f9fcf8c1f4f0f3f6ff23f6f2f3f7f223f6f2a3f6ff33f6faf3f6f233fe",
  "f22bf6fa6ff7f22ffef3f3fff227f6f76ffffff3f7ff37fff6e3f6f22ffffff3f6ff2ffffff3f6f2f3f6f2",
  "f3f6f22ffffffff4f1g15/4f18ff7ff3ff6fbaff4f10ffff10ff4ff4ff5f10ffff10ffffffff4f55ffffff",
  "ff7f91ff4f18ff4f10ff4f10ffffffffcfb8ff4fffff6f32ff4ff0ff4f101f4f003f6f22ffffff1fff0f3f",
  "6ff21f5f991f4f013fef229f4f84ff5f00ffff101fff00ff4f54ffffff1f7ff11f4f085f4f441f4f011f4f",
  "f13f6f229fcf8f3f6f2f5f4f441ffff0ffffff3f6f235fff441f4f0fffffff1f4ff91f4f001fcf009f4f84",
  "ffffffffcf10ffff005f4f54ffffff1f7ff13f6f2aff4f001f4f001f4ff01f4f209fdf9f3f6f231f4f001f",
  "4f00bf4f00ff6f67bf5ff0bfff08bf6ff2bf4f88bf4f00ffffffff4f84ff5f44ffcf10bfff00ff4f5fffff",
  "ffbf7f91ff4f4cbf4f00bf4f00bf4ff0ff4f20bf5f1fbfefaaffcf88bf4f001fff083ffffa1fff08ffff0f",
  "1ffff8ffffff1ffff91fff089fff8fffff4cffff981fff085fff5cffffff1fff991fff09ffffff1fff081f",
  "ffff1fff2f3fff2fbfffaa1fff081fff081f4f003f6f221f5f001f4f081f4ff01f4f881f4f001fcf00ff4f",
  "84ff7f22ffcf10ffffff5fff54ffffff5fffd51f4f081f4f001fff001f4ff01f4f215f4f4f3f6f2f1fff00",
  "9fcf881ffff03ffff21ffff01ffff81ffff01ffff81ffff01ffff09ffff4g11/85ffff45ffff4ffffff1ff",
  "ff11ffff81ffff0ffffff1ffff01ffff11fffff7ffff61ffff03ffff21f6f203f6f221f7f201f6f281ffff",
  "01f7fbf1f6ff01fef20ffffffff7f20ffef301fff205f6f74ffffff1f7fb11f6f28ffffff1f7f311f7ff11",
  "f6ff01f6f2fff6f6f1f6f20ff7f3f9fcf88bfefaaffdf889fcf8fffcffc9fff889fcf889fcf88ffcf8cffd",
  "f99ffcf989fff88ffeffeffffff9fff999fcf88ffffffbfefaag16/8fffffff9fcf989fdf99g150/3f6f22",
  "7fff443f6f2f3f4ff13f6faa3f4f003fcf00bf4f84ff5f00ffcf54ffffff7f4f54ffffff3f7f91ffffff3f",
  "4f013f4f003f4ff03f6f223f4f0fbfefaa3f4f0f3f4f005f4f4f7f6f665f5f445f4f4c5f4ff45f4fcf5f4f",
  "44dfcfccdf4fc4ff5f44ffcf54dffffc5f4f54ffffff5f7fd55f4f4c5f4f445f4f445f5ff5ffffff5f4f4f",
  "ffefee5f4f44g150/1f6ff03f6f225f7f443f6f2a5f6ff41f6f881f7f111fef009f7f95ff7f00ffef105ff",
  "f447f6f76ffffff1f7f9f1f6f081f6f005f6f441ffff01f6f201f6fff7f6f769fef889fef881fdf91g12/9",
  "fcf881fcfff3fefaa1fcf801fcff0ffffffffdf8fffff901fff80dfcfdcffffff1fff911fcf881fcf801fc",
  "f801fcff01fcfa0ffcf8f3feff23fefa25fcfc43f6f2f3f7f3f3f7fff3f6f2f3f6fff3f6faf3fff2f3fef2",
  "fbfefafff7f2fffef3fffffffffefffffffff7f7fffffffff3f6f2f3f6f2f7f6fff3f6f2f3f6f2f3f6f3ff",
  "f6f2f3f6f2f"]

/-- Packed bitset 24 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask24 : Nat := sunMask% [
  "g16/bdg17/d9fdfbdg20/dffdffffffdffffdg16/bdffffffbfdfbf9fffff9fdfbdffffbfbfffbfbfdfbdb",
  "ffffdffffbg11/bg89/bg11/bg17/bg13/bfffbg31/bg15/bfffffffbg29/bfffffffffbfbfffffbfffbg1",
  "3/bfffbfbfffbg145/dfdffdg29/dffffff9fdg27/dffffdffffffbg19/dfffdfdffdffffffffdfffbffff",
  "fbfdffdfffffdffffffbg29/9fffbfffffffdfffffffffbffffffddfffffdffffdffffff9ffffdffffbfff",
  "ffffbfffbfffffffdffffdffffbfbfffbfbfffbfffffbg37/bfffffbg23/bg29/bg11/bg17/bfffffbffff",
  "fbfffffffdg41/dg77/dg17/dfff9fdg29/dfffbfffffdfdfffffdg11/dg21/bfffffffdg21/9fffffffdg",
  "15/bfdg177/dffffddffffddg41/dg10/dg17/dg29/dg154/bg29/bg17/bg35/bg11/bg11/bfffffbg11/b",
  "g299/bfffffbg29/bg77/bfffffbg25/bfffbg25/bg47/bg17/bfffbfbfffffbfffffffffbfbfffbg17/bg",
  "27/dg17/dg11/dg25/bfffdg11/dfbfffdg23/dfbfffffffdffffdg11/dg18/dffffddfffffdg16/dg11/d",
  "g17/dg12/dfffffdg31/dfbfbfffbffffffdg12/dfdffdbfdfbd9fdg17/dffdg11/dffffffdfffffffdffd",
  "bfffffbfffbfbfffff9fdffdg10/bfbfffbfbfdfbg618/dg23/dg47/dg30/dfdg14/dg12/dfffffdfdfffd",
  "fdfffdfdg11/dffdg68/dffdg150/dg29/dfffffdg29/dg17/dg207/bfbfffbg31/bg15/bg67/bfffbffff",
  "fbfbfffbf"]

/-- Packed bitset 25 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask25 : Nat := sunMask% [
  "g16/bg18/dbfffbg21/dfffffffffdffffdg16/bdffffffffdfffdfffffdg23/bffffdg432/dfdg32/dfff",
  "fffdfdg27/dffffdg26/dffffffffdffffffffdg20/dg36/bg11/dfffffffffbffffffddfffffdffffdg16",
  "/bfffffffbfffbfffffffdg17/bfffbfffffbg37/bg59/bg29/bfffffbg55/dg95/dfff9g113/dg23/bg17",
  "9/dffffdfffffddg41/dg10/dg17/dg29/dg756/bg65/bg23/bg49/dg29/dg25/bg15/dfbg37/dg40/dfff",
  "fffdg28/dg96/dfdffdbfffbddfdg17/dg21/dg11/bfffffbg11/dffffdg16/bfbfdfbg721/dfdg27/dg11",
  "/dfdg541/bg47/bg77/bfffffbf"]

/-- Packed bitset 26 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask26 : Nat := sunMask% [
  "g35/dfffffdg95/dfffffdg434/dffdg29/dffffffffdg32/dg26/dffffffffdffffffffdg11/dffdfffff",
  "dg65/dg11/dg41/dg344/dg11/dfffffdg11/dg29/dg29/dg200/dfffffdg101/dg926/dg41/dg29/dg14/",
  "dg35/dg35/dg68/dg29/dffdfffffdg20/dg29/dg26/dg20/dg725/dg41/dg89/dg585/"]

/-- Packed bitset 27 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask27 : Nat := sunMask% [
  "g35/dffdffdg20/dffdg11/dg26/dg14/dg17/dfffffdg434/dffdg29/dffffffffdg32/dg26/dffffffff",
  "dffffffffdg20/dg65/dg11/dg677/dg77/dg29/dg914/dg11/dg41/dg44/dg35/dg35/dg68/dg35/dffdf",
  "fdg17/dg14/dg683/dg71/dg32/dg35/dfffffdg17/dg657/"]

/-- Packed bitset 28 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask28 : Nat := sunMask% [
  "g35/dfffffdg23/dg71/dfffffdg434/dffdg29/dffffffffdg59/dffffffffdffffffffdg11/dffdfffff",
  "dg65/dg53/dg314/dg41/dfffffdg272/dg107/dg1013/dg11/dg23/dg104/dg14/dg23/dg20/dg53/dffd",
  "g20/dg644/dg47/dg32/dg41/dfffffdg83/dg585/"]

/-- Packed bitset 29 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask29 : Nat := sunMask% [
  "g23/dfffffdg11/dg23/dg71/dfffffdg88/bg17/bg29/bg297/dffdg20/dffdg14/dg32/dg26/dfffffff",
  "fdffffffffdg11/dffdg28/bg30/dg11/dg11/dg16/bg11/bg12/dffffbfffffbfffffbfffffbdg290/dfb",
  "fffffbfffffbfffffffffdfffffdg11/dfffffdg37/bfffdg11/dg17/dg13/bfffffbg21/dg29/dg53/dg6",
  "2/dg17/dg11/dg35/dg53/dg238/bg11/bg17/bg269/bg23/bg17/bfffffbg83/bg11/bg17/bg113/bg11/",
  "bg17/bfffffbfffffbg11/bdg11/dffffbdg17/dg11/dffffffffdffdg22/bdffdg11/dfbg12/dffdfbfff",
  "ffffffdg155/dfffffffbffffffdffdfbffffffdffdffffffffdg20/dffdg23/dffdg20/dfffffdg10/bff",
  "fffbfffdfbg291/dfffffffbfffffffffdfbg21/dfffffdg11/dg25/bg35/bg11/bfffffbg1009/"]

/-- Packed bitset 30 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask30 : Nat := sunMask% [
  "g23/dg17/dg101/dg434/dffdg38/dg32/dg26/dffffffffdffffffffdg11/dg62/dg11/dg11/dg41/dg31",
  "4/dg29/dg11/dfffffdg41/dg11/dg17/dg206/dg11/dg89/dg887/dg17/dg11/dffffffffdffdg23/dffd",
  "g11/dg14/dg170/dg29/dffffffffdg20/dg29/dg26/dg20/dg1443/"]

/-- Packed bitset 31 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask31 : Nat := sunMask% [
  "g605/dg83/dg95/dg28/bg11/bg12/dg10/bfffffbfffffbg600/dg17/dg11/dg328/bg11/bg17/bg269/b",
  "g47/bg83/bg11/bg17/bg113/bg11/bg17/bfffffbg36/dg17/dg11/dg11/dg22/bdg29/dffffbg180/dg1",
  "1/dg11/dg47/dg23/dfffffdg436/bg11/bfffffbg1009/"]

/-- Packed bitset 32 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask32 : Nat := sunMask% [
  "g41/dg536/dffdg38/dg59/dffffffffdffffffffdg11/dg62/dg11/dg53/dg23/dg332/dfffffdg41/dg1",
  "1/dg17/dg218/dg35/dg923/dg11/dg23/dg11/dg65/dg170/dg14/dg23/dg20/dffdg23/dffdg26/dg20/",
  "dg1443/"]

/-- Packed bitset 33 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask33 : Nat := sunMask% [
  "g23/dfffffdg35/dg707/dg11/dg53/dg23/dg599/dg29/dg35/dg941/dg17/dg11/dg65/dg185/dg23/dg",
  "23/dg23/dg29/dg1464/"]

/-- Packed bitset 34 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask34 : Nat := sunMask% [
  "ffffffbffffb9fdff9g12/dffff99fdff9ffffff9fdffffffffbffdffdffffffdg11/9g17/bfdfffffffff",
  "9ffff9bfdffffffffbfffff9g11/bg59/bg23/bg11/bg17/bg11/bfffffbfffffbg288/9fdff9ffffffdfd",
  "g15/dffffdffffff9fdfff9g16/9ffffffdfdfffffffffbffffbffffff9ffffdffffffdffffdfffff9ffdf",
  "ffbffffbdffff9bffffbdffff9fffffbg24/dg11/dg10/bfffffddffff9dffffdg18/dffffbg12/dg16/bf",
  "fffffdffff9g12/bg29/bfffffbg17/bg29/bfffffbg35/bfffff9g13/dg21/9fffff9fdfff9fdfffffdff",
  "fffffff9fffffdfdfffffffff9g11/dg11/dfffffffdfffbfdfffffffffdfffff9fdfff9fdg11/dg27/9fd",
  "fffffdg11/dg21/bg19/dfffffffff9fffffbfdg15/9fdg147/bffffdffffffbg17/dffffdffffff9fffff",
  "9g17/9ffffdg12/9ffffdffffff9g11/dffffdg24/9ffffdg864/bg11/bg53/bg17/bg11/bfffffbg23/bg",
  "17/bffff9fffffbfffff9g18/bffff9bfffffbg16/bfffff9fffffdg11/9fffffbffffffbg11/bfffffbff",
  "fffbffffbg11/dbfdffdbffffbbfdffdg18/bfdff9bfdg14/bffdff9g11/dg17/bbfdff9bg11/bfdff9g17",
  "/bbfdffddffff9fffffbdffffdg12/dffff9dffffddg22/dg11/dffffffdffffbfffffbfffff9g17/dg17/",
  "9fffffbdffffdffffffdffffdg12/dfffffdffffddg22/dfffffddffffdffffffdffffdg18/dffffdg18/d",
  "ffffdg332/dffdffdg11/dfffffdffdffffffffdg23/dffdffdffffffffdffffffffdg17/dfffdfdg27/df",
  "ffffffdfffdfdfffdfdfffffdfffffdfffdfffffdfdg23/dfffffffffdfdg21/dg155/dfffffbfffffdg17",
  "/dfffffdfffff9fffff9g47/bg23/bg11/dfffffbg155/bg29/bfffffbfffffbg47/bg41/bfffff"]

/-- Packed bitset 35 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask35 : Nat := sunMask% [
  "g12/9g23/9fdg23/dfffffffffdg31/dfffffffff9fffffbg455/9fdfffffffffdg29/9fdfffdg23/dg23/",
  "bg11/dg13/dfffbg11/bg53/dg17/dfffffdg83/bg29/bg53/bg41/bg149/9g113/9g23/bg191/dg1255/d",
  "fffffffffbg23/bfdfffbfdg17/dg33/bg17/bg23/bg725/dfdg35/dfffffdg17/dg225/dg35/dg83/bg17",
  "/bg155/bg35/bg53/bg41/bfffff"]

/-- Packed bitset 36 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask36 : Nat := sunMask% [
  "g17/dg17/dfffffdg23/dg53/dg458/dffdg29/dffffffffdg68/dffffffffdg86/dfffffdg71/dg332/df",
  "ffffdg272/dg53/dg53/dg1013/dg11/dg23/dg101/dffdg14/dg20/dffdg20/dffdg53/dg20/dffdg149/",
  "dg35/dg23/dfffffdg422/dffdg47/dg26/dfffffdg35/dfffffdfffffdg11/dg657/"]

/-- Packed bitset 37 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask37 : Nat := sunMask% [
  "g11/b9fdg15/dffffb9fdffbffffff9g10/bffdfffffffffdg31/dfffffffffdffffbbfdg14/bg438/9fff",
  "fbffffffdg29/9fffff9g16/bffffffdg23/bg22/bffffffbfffffdffffbbfffffdffffbfffffbg36/dg10",
  "/bg12/dg28/bg41/bg42/bg23/bg29/bg41/bfffffdg13/dg21/9fffff9fdg11/dfffffffff9g41/dfffff",
  "ffdfffffdfffffffffdfffffbfdfffbg41/9g71/dfffffbg197/dg11/dg65/dg899/bg11/bg83/bg29/bg2",
  "2/bfffffbg24/bfffffbfffffbg16/bfffffbg23/bg24/bfffffbg23/bffffbffdg21/bfdffbg17/bffdff",
  "bg29/bbffffbg17/bg17/bbfdg617/dg17/dfffffdg11/dg29/dg35/dfffdg37/dfffffdfffffdfffffdg1",
  "5/dfdg33/dfdg21/dg155/dg29/dfffffdg95/dg197/bfffffbg47/bg41/bfffff"]

/-- Packed bitset 38 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask38 : Nat := sunMask% [
  "g36/dg35/dg41/dg130/bg41/bg293/bg36/9fffffbg23/dg23/bg11/dg10/bffffffbfffffdffffbbg71/",
  "dffffbdg28/bg36/dffffbg42/bfffffbg47/bfffffbg35/bfffff9g35/9g71/dg23/dfffff9fffffbg13/",
  "dg27/9fdfffffdg53/dfffffffffdfffffffdg207/dfffffdg59/dg29/dg869/bg65/bg29/bfffffbg23/b",
  "g17/bffffbg30/bffffbbfffffbg16/bfffffbg23/bffffffbg17/bfffffbg28/bg29/bg23/bg29/bg23/b",
  "g17/bg638/dfffffdg41/dg17/dg17/dg297/bg41/bg47/bg23/bg17/bg293/"]

/-- Packed bitset 39 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask39 : Nat := sunMask% [
  "g17/dg11/dfffffdg29/dg23/dg29/dg26/7fffff7g20/eg11/eg14/7ffffffffeg35/eff7fffff7ffeg23",
  "/eff7ffeg144/bg23/bg41/bg17/bg17/bg11/bg34/cg11/cffffffdffffdfffffcffffffdg10/efffffdf",
  "ffffedffffcdg34/edffffdg18/dffffefffffeffffffbffffeg12/9fdffcfffffcbg16/cfffffdfffffc9",
  "ffffcdfdfffffffff9ffffd9fdfffbg17/9ffffcg11/edfdffebffffc9fdffdffffffff5fffffffffdfdff",
  "dffffffdf7ffd9fdfff9f5ffdff7g14/ddf7g15/9fffffbfffffbfffffbf7g21/dfffffbfdfff9g23/dg11",
  "/9g11/9g41/bg11/bg11/dg11/bfffffdfffffbfffffbf7fffff7fffff5g11/dfffff5fffffffffdfdfff9",
  "f5fffff7g33/9f5g11/5fffffffff9fffffffdg11/7g167/5ffdffffffdfdfffff5ffcff7ffedfffffdfff",
  "fdff5ffdfffffefffffedf7fffffffffdffffddf5g11/7fffdf7ffdg20/7ffffffffeffdffdg26/dfff9ff",
  "fff9fffffffdffdffdffdffdffdbffffdg12/dffffdffdfffbfffffffdfff9ffffdffffffffdfffbg161/b",
  "f7ffeffffffff7g35/7ffeg17/eff7ffeffffffbg10/eg12/bf7g11/7g11/7g11/5g35/7ffeffffffff7ff",
  "eff5ffdfffffdg26/7ffffffffeffdffeg11/eff5ffffffffeg162/bg10/eg23/effdfff9fdffcffffffff",
  "dffffffffcfffffeffffffdfffffbffffeffffffffdffe9ffffefffffcffdfffbg10/effdffcbf7fffff7f",
  "ffff7ffcffffffbffffeffffffbffffcffffffff7ffcff7fffffffffbfffffff7fffffffffbg10/ebg10/e",
  "bf7ffcfffffcffffffbffffefffffebffffdbg23/bg11/bfffffbfffffbg17/bg35/bfffffbg17/bg19/7g",
  "11/7g77/7g17/7g17/7g15/dffffdg11/dg11/dffffffdffffddg22/dg18/dfffffdg58/eff7g15/bffffe",
  "ff7fffff7ffebg13/7ffffffffefffffeg12/bg29/bffffeg14/7ffeffffff9ffffcbffffefffffcg11/cf",
  "ffffcbffffe9fdfffffdffcfffffdffdffcbffffeg12/bg17/bffffeg26/dffebfdffdg161/cg17/eg20/d",
  "fffffdffcffffffffdg29/dffffffffcffffffffdffffffffeffdfffffdffcg290/7fffbfffffff7g17/7f",
  "ffff7fffffffffbf7fffff7g35/7fffbg11/bg13/7g21/dfdffdg18/dfdffffffffedfffffdfdg11/dffff",
  "ffffedffffcffdffeffffffdfffffdfdffeffffffffdffefffffedffffdffdg17/dfffff7fffbf7fffff7g",
  "21/bfffffbfffffbfffffff7g39/bg25/7fffbf7fffff7fffbf7fff"]

/-- Packed bitset 40 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask40 : Nat := sunMask% [
  "g17/dg17/dg29/dg53/dg653/dg11/dg53/dg23/dg332/dfffffdg41/dg11/dg17/dg200/dg17/dg35/dg9",
  "35/dg23/dg11/dg1016/dffdg38/dffffffffdffffffffdg11/dfffffdg723/"]

/-- Packed bitset 41 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask41 : Nat := sunMask% [
  "g17/dg11/dfffffdg29/dg719/dg53/dg23/dg593/dg17/dg53/dg59/dg83/dg749/dg41/dg23/dg77/dg6",
  "05/dg23/dfffffdg107/dg725/dg113/dg168/"]

/-- Packed bitset 42 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask42 : Nat := sunMask% [
  "g185/eg23/eg35/eg11/eg23/efffffeg438/bffffeg24/bg29/9ffffedg17/9g40/eg11/eg36/dg11/dfd",
  "g21/dg17/dg41/dfffffffdfff9g35/bg11/bg41/bg11/bg29/dfffffbfffffbg13/dg17/dfffffffffdfd",
  "fff9g43/dg11/dfffffffff9fffffffdg200/efffffedfffffdg16/efffffeg18/dg17/dg34/eg36/dg13/",
  "dfffffdfffffffffbg25/dg11/dfffdg13/dfffbg599/bg37/dfff9fdg11/dg45/dg17/bg13/dfffbg16/e",
  "g48/bg28/eg17/eg12/bffffefffffeg905/eg20/dfffffdffeffffffffdg29/dffffffffeffffffffdfff",
  "fffffeg11/eg294/bg41/bg130/edfffffffdg11/dffffffffedfffffffdffeg14/dg11/dfffffffffdfff",
  "ffffdg17/dg147/"]

/-- Packed bitset 43 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask43 : Nat := sunMask% [
  "g152/7g32/eg14/7ffffffffeg35/eg38/7ffeg443/eg23/eg29/eg53/eg11/eg11/eg14/7g23/7g11/5ff",
  "fff7g17/7g35/7g29/dg179/dg59/dg11/dg17/dg611/7g62/eg32/7g11/7g71/7g41/7g11/dffeg11/eff",
  "5ffffffffeg200/dfffffdg11/dg77/dg305/7g95/7g182/eff7g29/7ffeg14/7ffffffffeg83/eg35/eff",
  "ffffffdg14/eg41/eg32/dg164/eg17/eg20/dfffffdffeffffffffdg29/dffffffffeffffffffdfffffff",
  "feg11/eg720/"]

/-- Packed bitset 44 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask44 : Nat := sunMask% [
  "ffffff999d999b9d99b99f9bffffff9bfdd9fddfdd9ffd99999f99f99fb9dfdfdd99fd9db99d9f9ffd99f9",
  "9df9bbbfbf999fd9df9d9ffd9df9dffd9b999dddffffff99bd9bbbbffbg144/9bfff99bfdf9dbfdf9fbfff",
  "bffffff9bfdf9ffffff9ffdfffffffffbfffd9ffdf99bfdf99bfdffdbfdf9fbfff9bbfffb9bfdf9dffdff9",
  "ffdfddbfdf99bffffbbfffbfbfdfbbbfdf9f9ff9f99b99fd9b99fb9bf9g19/9bbb9f99bb9fffbg10/9f99f",
  "9fb99f99b99ffbbbbfffffff99b9dffffddffdbdffdffddf99bf9g13/99b99ff9ff99f9df9ff9db99f9df9",
  "9fffffffff9d9fffffffbffbbf9fb99f9df9dffd999f9f999f9f9ffffddddfdfddffbfbbbf9d9d9ffddfff",
  "ffffbf9f999g19/9f99fddffddddfdddddfdddfdffddffffffddfddg13/ddfffffdfffdddfdddfdffddddf",
  "fddddfdddfffffdffffffdffddddffddfddfdfdddfdddddffddfffffffdfdffddfddfffffff9999ddddddd",
  "dg12/bbfbffffdffd9bd99d99bbddfbbfbf99d99d9bf9bd99b9ddfffffff99bfdbfbbff99d9dddf999f9d9",
  "dfdd9f99db9fb9dbfbbbf999d9ff9999d9bff999b99ff9bbd999bdf99ffffffbbfbfbffffff9b9f99fffff",
  "ffb9f999bf9999bf99b9f9fbffffffffb9999bbbffb9b99dfdf9f9f9f9df9fbfbbbfb999dbbbbbb9b9d9b9",
  "bb999g144/99ff9d99f99b9999999b9f99ffffff99f9d9fddfddffffff99bb9ffb9f9999d99d99f9f99999",
  "9f99b999f99999bffbbbf9f9f9df99df9d9df9d9f999ddddddbbbbfb999d9f999ff999ff999dbf9999b999",
  "ddffddffffff99f9d9fdfddd9bb999fffffff9bf9999f99999f99999b9bfdbf999fffdddg12/dff99fbdbd",
  "f9ffffff99b99dffffff99bddb99b99999ffff99f99f99f99f99ff9fffffff99f9dffdfddf9ff99f99fb9f",
  "ffffdffffffffdffdfffffff99f99ffbf99fbfffbfffffffdffddf9dfdffd9f99f99f9bfbbfbbf99fdff99",
  "f99g290/dffddfd9d9dfbbbbbf99g10/bfbfbffddddff9f99f99b99f99f99f9ff9bf9f9b9fb999df99f99f",
  "dddddfbfbbbf9dbd9ffb99ffffffff9f999fffffffbbbbff9fd9bf9f99bf9ff9bffddddfffffff99f99fff",
  "ffff9f9d9fdddddfb9999f99b99f99f99f9d999f9f999f999ddf9f999f999d9fffffff9b9d9fffffffdddf",
  "df9f999f99f9dfffffff99d9bfb9f99g144/bfffbffbbbbfbbbbffbbbfbfffffffbbfbfffffffffbbbbfbf",
  "bbbffbbffffbffbfbbfbbfbbbbbfbfbbbffbbbffbbbbbfbbbbffffbbbfbfbffffbfbbffbfffffbbbbfbbbf",
  "bfffffffbbffbbbbfbbbbbbbbfbbbfbbfffffffbfbfbffffffbbbbbbbbbbbbfbbfbbbbffbbfbfbbbbbbfbf",
  "bbbbbbfbbbfbbbbbbbbbfffbffbfbfbfbffbfbfbbbbfbbbfbbbbbbffffffbbbbbb99ffd9999b99f99f9ff9",
  "9f99ffffff99fbfbfddfdd9b9b9f999b99fbbfbb9fdb99bbfbbb999b9dd99b99fddf99bbbbbb999bd9df9b",
  "9f9dbffbffffffd99bddbbbfbb99ff9bdbdbf999fff999fff999fbf9d9fff9ffffff99f9fffdfdfd9ff9f9",
  "fffffff9fff9ddfdfd99f9fd99f9fdddfdfdf9ffffbbfbfb99fbf9fff9fffffffffdfffd9ff9fdfffbfb99",
  "fdff99f9f9g144/9fff99b99f9999f999999f99ffffff99f9d9fdddfd9b9999999bd9f9fff999d9d9f9f99",
  "999d99d999999f999b9bbbfbbfffffffffb9f9d9ff9d9fdf99bdf9dbbbbfb999d9g151/9bfff99999f9999",
  "9f9d99ffdffffffd9f9f9ffffffdb99f9dddffdf99ff999d9fbffffff9999fdbbfffbf999f9bbbbfbddddf",
  "dff99ff9f9df9d9fbffdfddffffffff99ddfb9999f9d9ffbd99ffb999ffffdffffdffffffb9g10/bbffb9f",
  "9ffb9f9ffb999ffb999ffb999ffbdf9ffbffbffbbbbffbbg12/9dfffddfffb99fffbdffffff9bfffbfffff",
  "f9bffd9ffffff999dd9999fd9ffffff99f9f9fdfddd9bd9d99ffbd9fbbffbddddddddfddf9999dddb99d9f",
  "99bd9bbbbfbdddddfdf99dfddddfdf9fdddffffffbbbbfbfbfffb999ff999ff99b9ff99d9ffd999ff99fff",
  "fffd9ffdffdffddg13/9ff9f9fff9b99ff9999ffddfdff99f9ff99bbffbbbbfffbdfffdf9dfff9fbff9999",
  "ffddbbffbb99ff9b99fff99bff9999999d999f9999bfb9ffffff99f9d9ffffffbb99f9f99b99f99f9f99d9",
  "d9ddfdddffffff999999f999d9ffffff9999f9df999f9f9df9dbfb99dd99ffbbbbbb999d9b999f999ffff9",
  "g12/999ff9ffffff9ff9ffffffffbfbbfb999bf9ffffffbbfbffd9f9f99999ff9999f9fb99f9bbbffb9999",
  "f9df99ff9d9df9d9f9f99999fdffffff999dfbbbbffb"]

/-- Packed bitset 45 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask45 : Nat := sunMask% [
  "ffffff999d999b9d99999f9bffffff9bfdd9fddfdd9ffd99999f99f99fb9dfdfdd99fd99999d9f9ffd99f9",
  "9df9bbbfbb999fd9df9d9ffd9df9dffd9b999d9dffffff99bd9bbbbffbg144/9bfff99bfdf99bfdf9fbfff",
  "bffffff9bfdf9ffffff9bfdfffffffffbfff99bfdf99bfdf99bfdff9bfdf9fbfff9bbfffb9bfdf9dffdff9",
  "ffdf9dbfdf99bffffbbfffbfbfdfb9bfdf9f9ff9f99b99f99b99f99bf9g19/9bbb9f99bb9fffbg10/9f99f",
  "9fb99f99b99ffbbbbfffffff99b9dfdffddffdbdffdffddf99bf9g13/99b99ff9ff99f9df9ff9db99f9df9",
  "9fffffffff9d9fffffffbfbbbf9fb99f9df99ffd999f9f999f9f9ffffddddfdfddffbfbbbf9d9d9ffd9fff",
  "ffffbf9f999g19/9f99fddffddddfdddddfdddfdffddffffffddfddg13/ddfffffdfffdddfdddddffddddf",
  "fddddfdddfffffdffffffdffddddffddfddfdfdddfdddddffddfffffffdfdffddfddfffffff99999dddddd",
  "dg12/bbfbffffdffd9b999d99bb9dfbbfbf99d99d9bf9bd99b99dfffffff99bfdbbbbbf9999dddf999f9d9",
  "dfdd9f99d99fb9dbbbbbf999d9ff9999d9bff999b99ff9bb9999b9f99ffffffbbfbfbffffff9b9f99fffff",
  "ffb9f999bf9999bf99b9f9fbffffffffb9999bbbfbb9b99dfdf9f9f9f9df9fbfbbbfb999dbbbbbb9b9d9b9",
  "bb999g144/99ff9999f99b9999999b9f99ffffff99f9d9fddfddffffff99bb9ffb9f9999d99999f9f99999",
  "9f99b999f99999bbfbbbf9f9f9df999f9d9df9d9f999ddddddbbbbfb999d9f999ff999ff9999bf9999b999",
  "ddffddffffff99f9d9fdfddd9bb999fffffff9bf9999f99999f99999b9bf9bf999fffdddg12/dff99f9dbd",
  "f9ffffff99b99dffffff99bd9b99b99999ffbf99f99f99f99f99ff9fffffff99f9dffdfddf9bf99f99fb9f",
  "ffff9ffffffffdffdfffffff99f99ffbf99fbbffbfffffffdffddf9dfdffd9f99f99f9bfbbfbbf99fdff99",
  "f99g290/dffddf99999fbbbbbf99g10/bfbfbffddddfb9f99f99b99f99f99f9ff9bf9f9b9fb999df99f99f",
  "dddddfbbbbbf99bd9ffb99ffffffff9f999fffffffbbbbff9fd9bf9f99bf9ff9bffddddfffffff99f99fff",
  "ffff9f9d9fdddddfb9999f99b99f99f99f9d999f9f999f9999df9f999f99999fffffff9b9d9fffffffdddf",
  "df9f999f99f9dfffffff99d9bfb9f99g144/bbffbfbbbbbfbbbbffbbbfbfffffffbbfbfffffffffbbbbfbb",
  "bbbffbbfffbbffbfbbfbbfbbbbbfbfbbbffbbbffbbbbbfbbbbffffbbbfbfbffffbfbbffbffffbbbbbfbbbf",
  "bfffffffbbffbbbbfbbbbbbbbbbbbfbbfffffffbfbfbffffffbbbbbbbbbbbbfbbfbbbbfbbbfbfbbbbbbbbf",
  "bbbbbbfbbbbbbbbbbbbbfffbffbbbfbfbffbfbfbbbbfbbbfbbbbbbffffffbbbbbb99ff99999b99f99b9ff9",
  "9f99ffffff99fbfbfddfdd9b9b9f999b99fbbfbb9fdb99bbfbbb999b9d999b99f99b99bbbbbb999bd9df9b",
  "9f9dbffbffffff999b9dbbbfbb99ff9b9b9bf999fff999fff999fbf999fff9ffffff99f9fffdfdfd9bf9f9",
  "fffffff9fff9ddfdfd99f9f999f9fdddfdfdf9ffffbbfbfb99fbf9fff9fffffffffdfffd9ff9fdbbfbfb99",
  "fdff99f9f9g144/9fff99999f9999f999999f99ffffff99f9d9fdddfd9b9999999b99f9fff999d999f9f99",
  "999999d999999f999b9bbbbbbffffffdffb9f9d9ff9d9f9f99b9f9dbbbbfb999d9g151/99fff99999f9999",
  "9f9999ff9ffffff99f9f9ffffff9b99f9dddffdf99ff999d9fbffffff9999fdbbfffbf999f9bbbbfbddddf",
  "ddf99ff9f9df9d9fbffdfddffffffff999dfb9999f999ffb999ffb999ffbfdffffdffffff99g10/9bffb9f",
  "9ffb9f9ffb999ffb999ffb999ffbdf9ffbffbffbbbbffbbg12/9dfff9dfffb99fffbdffffff9bffbbfffff",
  "f99ffd9ffffff9999d9999fd9ffffff99f9f9fdfddd9b99d99ffbd9fbbffbddddddddfddf9999dd9b99d9f",
  "99bd9bbbbfbdddddfdf99dfddddfdf9f9d9ffffffbbbbfbfbfffb999ff999ff9999ff9999ff9999ff99fff",
  "fff99ffdffdffddg13/9ff9f9fff9b99ff9999ff9df9ff99f9ff99bbffbbbbfffbdfffdf9dfff9fbff9999",
  "ff9dbbffbb99ff9b99fff999ff99999999999f9999bfb9ffffff99f9d9ffffff9b99f9f99b99f99f9f99d9",
  "99ddfdddffffff999999f99999ffffff9999f9df999f9f9df9dbfb999999ffbbbbbb999d9b999f999ffff9",
  "g12/999ff9ffffff9ff9ffffffffbbbbfb999bf9ffffffbbfbfb99f9f99999ff9999f9fb99f9bbbffb9999",
  "f9df99ff9d9df9d9f9f99999fdffffff999dfbbbbbfb"]

/-- Packed bitset 46 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask46 : Nat := sunMask% [
  "g12/9bdg15/9bfffbfddffdffffffddfffdfffffbdfdfff9bfffdfdg17/bg10/dfdfffffffffdffffbbfdg",
  "14/bg150/9g11/dg29/dg12/bffff9ffffd9bfffddg12/bffffbbg10/dg12/bg41/bbg35/bfffffbg17/bf",
  "fffbfffffbbg35/bg26/9ffffffffdg20/9g17/9ffdg23/dffdg11/bffffffffdffffffffbfffff9g72/dg",
  "11/dg11/dg29/dg11/dg77/bfbfffffbfffbfffffbfffffffbg15/bfbg15/bg11/bg11/bfbg14/9fffffff",
  "fbg20/bg25/bfffdfbg18/9ff9ffbg20/bfbfffbff9fffffbfffff9g153/9ffffdffffff9dbg15/b9fff9f",
  "dfffdffffffddbffffbbffb9bg10/d9fffffdfffdf9fff9bffffbg12/dffff9dbfff9g24/bffff9ffffffb",
  "bg16/9bfffdffffffdffffdfffffffbfffb9fffff9bfff9dbfffffffffbfffffdg18/bffff9g18/bg448/d",
  "g35/dfffffffddg20/dffdffdfddffdfdfffdg29/dg59/9fffffdfffffdfffff9fffffbfffff9fffff9fff",
  "ffdg41/9g168/bg11/bbbg16/bg16/bfbfffffbffffbg28/bbbg15/bg18/bbfffffbfffffffffbg11/bbg1",
  "7/bg18/bffffbbfffbbfffffbfffffbbg10/bffffbbbg29/bfffbbbg28/ddg15/bfffffffdg21/9fdfffbf",
  "ffffdf9fffffdffffdg16/dfdfffbg12/dbfffffbfffbg587/9ffff9ffffffdg18/bfffbffffffdffffddf",
  "fffdfbbffbg13/bbffffbfffbffffffffbffbg12/bffff9g18/bffffbffffffdffffdg25/dg15/dfdfffdf",
  "dfffffffffdfffffdddfffdg30/ddfffddffffdg65/ddfffff9ffff9g12/dfffffddfffdfffffdffbffbg1",
  "2/dfffffdffffdfffffdffffffbfbg20/9fffffff9g27/dg13/9fffffffffbfbfffbfdfffffdfffdf9fffd",
  "g19/dfffffbfffffdfffffbfffffffffbg37/bfff9ffffffffdffdfddffdf9dffffbdffbfffffdfffffff9",
  "fff9fbbffbg14/dffffffffbfbfff9fdg12/9ffbffffff9ffffbg24/9g17/bfbffbg12/dg12/dffffff9ff",
  "dbbbg15/9ffff9dbfffffdbfffffffffbfdffbffffff"]

/-- Packed bitset 47 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask47 : Nat := sunMask% [
  "g12/dg17/bg22/dfffffbdffffffbfffdfdg17/bg10/dfdg14/bbfdg14/bg215/dfffffdg408/dg11/dg11",
  "/dg29/dg101/bfffffbg23/bg41/bg330/bg18/bffffbbffffbg11/dg41/bg70/dg17/dfffffdfffffdg55",
  "2/dg21/dffdffdfdfffdg35/dg312/bg47/bfbfffffbg33/bfbg101/bfffffbfffbg29/bfbg29/bg35/dg1",
  "5/bg35/bfffffffdg27/dfdg17/bg609/dg22/bffffffdfffffdffffdfffffbg35/bg17/dg18/bffffbg55",
  "/dfffdfdfffffffffdfffffdddfffdg30/ddfffdfffffdg77/dg19/dfffdfffffdg29/dfffffdg29/bffff",
  "fffdg41/9fffffffffbfbfffbfffffffdfffdg25/dfffffbfffffdg53/bg17/ddg10/bg17/bfffffbbg34/",
  "dg22/bg47/bg17/dg12/dg11/bg16/dffffdfbfffffdg10/bg11/"]

/-- Packed bitset 48 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask48 : Nat := sunMask% [
  "g12/9fdg15/bffffbg12/ddfffffffffbdfdfff9bfffdfdg17/bg10/dfdfffffffffdffffbbfdg14/bg162",
  "/dg29/dg12/bffff9ffffd9bfffddg12/bffffbbg10/dg12/bg186/dg20/bg20/dg23/dffdg11/bg23/9g7",
  "2/dg11/dg41/dg11/dg79/bfffffbfffbfffffbg23/bg29/bg11/bg348/dg23/dfffffdg69/dg65/dg936/",
  "bg11/bfbg33/bfbfffffbg71/bg28/bg36/bffffbbfffbbfffffbg17/bffffbbbg29/bfffbbbg29/dg51/b",
  "fffffffdg27/dg25/bg622/bfffbffffffdfffffdg10/bg19/bg15/bg36/bg11/dffffdg43/dfffffdffff",
  "fffffdfffffdddfffdg30/dg10/dg66/dg23/dfffffddfffdfffffdfffffbg12/dg16/dg29/dfffffffdg4",
  "1/dg23/dfffdfdg35/dg53/bg29/bg17/bfffffbbg28/bg28/9g47/bg17/dg12/dffffff9fffbbbg28/dbf",
  "ffffffffbffffbffffff"]

/-- Packed bitset 49 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask49 : Nat := sunMask% [
  "g31/bg27/bdg12/dg17/bg10/dfdg14/bffdg14/bg192/dg17/dg11/dg29/dg389/dg11/dg29/dg91/bfff",
  "ffbfffffffffbg23/bg43/bg352/bfffffbg11/bg41/bg83/bg569/ddg28/ddg98/bg35/bg216/bg30/bg2",
  "4/bffffbg28/bbbg41/bfffffffffbg49/bfffffbfffbg29/bfbg117/bfffffdfdg27/dfdg615/bg41/dg3",
  "18/dg125/9g23/dfffffbg23/dfffffbfffffdg53/bfffbg13/ddg10/bg17/bfffbfbbg32/bfdg12/9ffbf",
  "fffffbffffbg73/dg11/bg23/bfffffdg22/"]

/-- Packed bitset 50 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask50 : Nat := sunMask% [
  "g12/bg17/dfffffffdffdffffffdffffdfffffbdfffffbffffdg30/dfdg14/bbfdg14/bg443/9g29/9g17/",
  "9ffdg23/dffdg11/bg23/9g72/dg53/dg89/bfbfffffbfffffffffbg23/bg29/bg28/bffffffffbg20/bg5",
  "0/bffbg239/dg17/bg59/9g59/dg719/bg17/bg17/bg216/bg11/bfbg129/bg11/bg37/bfffffbfffbg13/",
  "bg15/bfbg29/bg59/dg21/bfffffbfffffffdfffffdg21/dfdg615/bffff9g29/bffffffdfffffdffffdff",
  "bffbg14/bg17/bg44/bg203/bg29/dg65/dg35/dg41/dfffffdg89/dg14/dg20/dg11/dffbg32/dg54/dg1",
  "13/"]

/-- Packed bitset 51 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask51 : Nat := sunMask% [
  "fffffff99ff99b9g15/9bfff9fddffdffffff9b9ffff9bffbffdffd99fffdf9fffffffffbffffffbbfffff",
  "99ffddfdffffddfffdffffbbf9g14/bg295/dfffffbffffd9g28/9fffffd9g17/9g11/9g17/9g11/dffffd",
  "fffffb9g23/dfff9f9dffffddg20/9g13/bfffff9dfffffdffbfffffff9ffffffdffdg11/bf9fff9g13/df",
  "ff9g24/ddfffdfffffdfdg16/ddg16/ddfffffdg11/dfffdfdfffdg24/dg11/ddg22/ddg11/ddffffddg23",
  "/dfffbfdffff9bffffbbfffb9dfffbbfffff9g16/bfbffffbdg11/dffffbffffbbg17/ddfff9ffff9fffff",
  "f9fbg15/bbfffbffffff9f9ffbg12/9bfff99bfffbdfdg15/bbg10/dfdfffdfdffffbfffbfb9ffdbfbffbf",
  "fffff9bbg147/9g11/ddg16/99fff9fdfffdffffff99fffffbfffb9ffffdffffffd9fffffdfff9ffffffbf",
  "fffbf9fff9fffffffdffffd9fff9fdfffdbbfffbffffff99fff9fdfff9fffffbf9g17/dfffdg11/9ffffff",
  "f9fffbf9fffffffff9fbfffffffffbg25/dg29/9fff9g864/bg11/bbbg16/bg12/bfffbfbg10/bg18/bg16",
  "/bbg22/bfffffbbg20/bfbfffbbbg17/bg10/bffffbfbbffffbbffbbbfffbfbfffbfbg16/bbbffbg19/bff",
  "fbbfbfffbbbffbfffffffbfffbfdfff9f99ff9fddg23/dffdg13/bbffbbffffbbbfffbffdffdf99ff9ffff",
  "ffbbfffbf99ff9dg18/d9ffdbfbffbfffffbdfdffdg576/9ffff9ff9ffbg19/bfffbffffffdf9ff9ffdfff",
  "fb9ffbdfdfffffffffdbdffdfbg12/bg11/dfffdfdg11/dg14/b9b9ff9dffffff9fff9d9g35/9fffff9fff",
  "bd9fff9ddfffdddfffdf9g11/bfffbg12/dfffffdffff9fffffdg30/d99g27/dg12/bfffbffffffddg15/d",
  "fffffffbfffbfddfffffdfffdddffff9fffdffffffffbffbfffffbd99ff9ddfffdfdffffddg16/ddfffffd",
  "fffdg13/dffffdfffffddfffdfffffffdfffdg24/ddfffffffffdfffffdg12/dffffddffffdfbbfff99g16",
  "/bbg10/bf9ffdfffffff9dfff99dffdddfffdfffffff9fffdg13/d9ffddfdfffdfdfffdffffdfd9fffffbg",
  "11/dffdg30/dg17/dddg21/dddffffdg17/ddfffffdg16/ddg21/"]

/-- Packed bitset 52 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask52 : Nat := sunMask% [
  "g12/bfdg15/9ffffbfddffdffffffdg10/bffdfff9bfffdfdg17/bfffffddffddfdfffffffffdffffbbfdg",
  "14/bg443/9ffffffffdg20/9g20/dg23/dffdg11/bfffffdg17/9g24/dg47/dffffffdg15/dfdfffdg24/d",
  "g11/ddg70/bfffffffbffffbbfffbbffffbbg22/bfbffffbg22/bbg27/bffffffffbg20/bg25/bfffbfbff",
  "ffffdg46/b9g314/dg29/dg35/dg936/bg11/bfbg29/bfffbfbg29/bg17/bg58/bg17/bg10/bfffffffbff",
  "ffbbffffbfffffbg22/bbbg29/bfffbg30/ddg23/dg21/bfffffbfffffffdfffffbg16/ddfffdg23/bg624",
  "/bfffbffffffffbg11/bffbg19/bg12/bg51/dg48/dfffffdfffffdfffdfffffdddfffdfdg28/dfffffdff",
  "ffdg66/dg23/dg16/dg13/ddfffffdg10/9fffdg29/dfffffffdg23/dfffdg13/dg23/dfffdg91/bg12/bg",
  "16/bg17/bg18/bg75/dg48/dg17/ddfffffdg16/dg22/"]

/-- Packed bitset 53 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask53 : Nat := sunMask% [
  "ffffffffbffbbf9g15/9ffffbffdfffffffff9fbfffffbffbffdfff9dfffffdg16/bg13/dfffffffffdfff",
  "fbbfdg14/bg443/bfffffffdg21/bg19/dg17/dg21/bfdg17/dfffbg24/dg47/dffffffdg11/dfffffdg64",
  "/ddg46/bfffffffbfffffbfffbfffffbg23/bfbg27/bg23/dffffbffffffbfbg20/bffffff9f9g15/bffff",
  "b9fffffffdg15/bg17/dg13/9g15/9fbg304/dg41/dfffbg11/bg37/dg33/bg864/bg11/bfbg29/bfffffb",
  "g29/bg17/bg50/bg36/bfffffffbfffffbffbfffffbfffffbg18/bfbffbg24/bfbfffbg16/bfffffbffbff",
  "ffddg23/dg20/bbffffbfffffbfffffffddfffffffffbffffbfddffbg24/bg10/bdfdg587/bffbg23/bfff",
  "fffffbfffffdfffff9ffbffdg29/bg11/dfffdg13/dg15/9f9ffbdg12/dg35/dfffffdg11/dg11/dg28/df",
  "ffffdg42/dg52/ddg30/dfffffdg10/dg22/ddffffdg12/dg41/dg23/dg72/bfffbg17/bg11/bfbg15/bg3",
  "7/bg23/bg165/"]

/-- Packed bitset 54 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask54 : Nat := sunMask% [
  "g12/bg17/dffffdffdffdffffffdg10/bffdfffbffffdg18/bfffffffdfffdfdfffffffffdffffbbfdg14/",
  "bg443/9g50/dg23/dg14/bg23/9g29/dg42/dg22/dfffffdg24/dg11/dg79/bfffffbfffbfdfffbg23/bfb",
  "fffffdg21/bg28/bffffffffbg104/bffffffffbg159/9g40/dffffffdg10/b9g22/9g17/9g17/bg59/dg2",
  "3/bg11/bg11/bg924/bg11/bfbg65/bg17/bg29/bg27/bg37/bfffffbg33/bfbg29/bg59/dg21/bfffffbg",
  "13/9g17/dfffdg23/bfbg591/9ffff9g36/dg13/bffbg32/bg44/bg233/dg14/dfffffdg44/dg35/dg41/d",
  "g65/dg65/dg11/dg14/bffdg17/dffffffffbg45/dg113/"]

/-- Packed bitset 55 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask55 : Nat := sunMask% [
  "ffffffff9ffbbfbg15/dfffffffdg17/bffbffffffbg23/bfffffff9fffdfdfffffdfffdffffbbf9g14/bg",
  "336/9g71/dfffffbg28/bg95/bg17/bg54/dg17/dg53/dg35/dg43/dfffbfffffffbfffffbfffbfffffbg2",
  "3/bfbfffffdg11/dfffffffffbg19/dfff9ffffbffffffbfbg15/bg29/bfffffbg23/bg11/dfffffdfdfff",
  "fffffbffffffbfbfffffffffdg304/bg47/bg11/bg936/bg11/bfbg65/bg17/bg29/bg20/bfffffbbg29/b",
  "ffffbffbfffffbffbbg29/bfbg59/bg119/bg591/9ffffbff9ffbg35/bffdfffff9ffbg14/dg17/bg11/dg",
  "17/dg15/dfdg245/dg39/dfffffdg107/dg29/dg13/bg89/bfffdfffffdfffffdg13/bg159/"]

/-- Packed bitset 56 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask56 : Nat := sunMask% [
  "g12/bffffbg12/dfffffffdfffffffffdfdfffffdffbdfffff9ffdffffddg13/bbg10/bdfddffffddfbfff",
  "ffb9fddg13/bg192/dffdg14/dffdg11/dg26/dfffffdffdg46/bbg35/bffffbg12/bffffbg11/bg11/bbg",
  "22/bg54/bg22/dffffffdg11/9ffffddg11/bfffffbffffdg87/dg53/dffdg29/dg53/dffbfbbffffbffff",
  "ff9ffbff9fffff9g14/bffbffffddfffffbffbfbfffffffffbffbg10/ddg13/bffffffffbg18/bfbg27/bf",
  "ffffbfbg14/bffbffbffbfffbg19/bg14/bffbg167/bg41/bfffdg11/dg13/bg11/bfffdfffffdfbfffffb",
  "fffdg11/dg23/bg47/9fffff9g35/9g487/bg17/bffdg11/9fffffbffbg20/dffbg17/bg35/bg11/bg47/b",
  "g17/bg17/bg11/bg186/bg13/bg15/bffbg41/bffbfffffffbfffbfbbfffffbg34/bfffffffffbg11/bg20",
  "/bg16/bfffffbfffbg25/bfffbfbbg28/bbg58/dfffdfffffdfdfffffffff9fffffbffbffffffffdfdg17/",
  "dfffdfdfffbfbg33/bffffbg11/bg12/9g11/dffdg13/bg45/dg14/9ffdg452/bffffbffffffbfbbfbg12/",
  "dffffbffffffdffdffdfffffffbffbg14/bfffbffffbffffffffbg12/9ffbfbdfbg21/dfbg155/bg47/bff",
  "fffbg38/dg11/dg93/dfffffdg41/dg11/dg28/bg27/bfbfffffffffdffffdg12/9fffffdg11/dfbffbg11",
  "/9ffbfff9ffffbffbfffffbffddg10/9ffbffffffbffffbg42/9ffffbg24/9g10/bfffffbffffffdg17/9g",
  "23/"]

/-- Packed bitset 57 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask57 : Nat := sunMask% [
  "g38/dg17/dffbg59/bffdg14/bg192/dg17/dg97/bg41/bg17/bg407/bfffffbg33/bg17/bg25/dg14/bff",
  "ffffffbg20/bg35/bg14/bffbffbg26/bg14/bffbg209/bg53/bfffffbg650/dg29/dg134/bg216/bg13/b",
  "g15/bg59/bfbg41/bfffffffffbg11/bg37/bfffffbfffbg29/bfbg89/dfffdfffffffdg15/bg41/bg611/",
  "bg41/dg13/bg17/bg17/bg15/bg472/bg29/bg14/dg32/bffbg32/bg14/9ffbffffffbffffbg83/bg54/"]

/-- Packed bitset 58 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask58 : Nat := sunMask% [
  "g12/bg25/dg17/dffbg29/bbg10/bdfdg14/bbfdg14/bg308/bg59/bg11/bg35/bg77/dg23/dg165/dg91/",
  "bfffffbfffffffffbg23/bfffffffdfffffffffbg11/bg13/dg14/bffffffffbg56/bg14/bffbffbg26/bg",
  "14/bffbg209/bg41/bg11/bg803/bg17/bg29/bg186/bg13/bg119/bfffffffffbg11/bg37/bfffffbfffb",
  "g29/bfbg29/bg59/dg21/bfffffbg13/dg17/dfffdfdfffbg611/bffffbg36/dg13/bffbg14/bg17/bg15/",
  "bffffbg23/bg203/bfffffbg38/dg477/"]

/-- Packed bitset 59 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask59 : Nat := sunMask% [
  "g17/bg20/dg17/dffbg59/bffdg14/bg308/bg41/bg143/dg23/dg257/bfffffbg33/bg17/bg25/dg14/bg",
  "65/bg23/bg23/bg17/bg887/bg32/9fffffbffbg20/dg134/bg216/bg13/bg119/bfffffffffbg11/bg37/",
  "bfffffbfffbg29/bfbg93/dg65/bg40/bg53/bg60/dg455/bg11/bfbg27/dg13/bg17/bg17/bg200/bg53/",
  "bg50/dg93/dg59/dg167/bffffbg89/bg24/dg23/"]

/-- Packed bitset 60 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask60 : Nat := sunMask% [
  "g12/bg25/dg11/dfffffdffbg30/bg10/bffffffffdffbfffffbdfddg13/bg368/bg11/bg11/bg101/dfff",
  "fffdg11/dffffddg197/dg53/dffffbfffffbffffffdg11/dg14/bfffffffdg36/dg13/bffffffffbg56/b",
  "g20/bg26/bg17/bg251/bg105/dg661/bg65/bg17/bg198/bg13/bg63/bfffffffbg57/bg11/bg43/bfffb",
  "g25/bfffbfbg111/bg17/dg29/bg611/bg11/bfbg41/bg17/bfffbg13/bg42/dg262/dg93/dg59/dg311/"]

/-- Packed bitset 61 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask61 : Nat := sunMask% [
  "ffffffdfddffbg20/dffffdffffffdg10/dffbg15/dg14/bfffffdfdfffdfddffffdfffdffffb9fddg13/b",
  "g298/dfffffffffbg27/9fffff9g21/dfffbg21/dfbfffffffdfffffffdfffff9fbfdg23/dbg27/bg13/bf",
  "ffffbfffffffff9dfffffdffff9fffffddg10/bfffff9fbfffdg13/bg33/dg23/dg14/dg50/dffdffdffdg",
  "11/dg14/dg17/dg28/dfffbff9ffbfbbffffbffffff9dfbffbfffffddg13/bfbfffffddfffff9dfffdffff",
  "fffffbffbdg10/dg13/bffffffffbg77/bfffffbg20/bffffffffbffffffffbg150/bfffdg28/ddfffffdf",
  "ffffffdffbffffffffbff9ffbffbfbfff9ff9ff9dbg15/bfbdff9dg13/dffddfbffffffffddg11/dfffffd",
  "bfffbg23/ddg18/bfff9fffffbdbfffbfffff9dbg21/bg29/dfbg46/dfffffdg23/dg11/dg526/bg16/bbf",
  "bffbffffffbfffffbfbffbbfffffbg40/bg14/bg150/bfffffffbbffbfbg18/bg35/bffffbbffbfbbg16/b",
  "bg28/bbg14/bffffbfffbfbbg20/bffffffffbffbfbffbfffffbffbbg29/bfbbg25/bg30/df9fdg27/dfff",
  "ffffff9f9fffffffffbfffffbg11/df9fdfffffffbfffffffdfffdfdfdfdg11/dfdfdfbfbg591/bffffbdf",
  "b9fbbfbbg26/dff9fbffffffffbffbg14/bfffbg13/bg12/9g14/dg14/dfbg48/bg23/bg23/bg29/bg27/d",
  "g28/dfffffddfffffdg16/ddg33/ddfffffddfffdg37/dfffffdg29/dg19/dg15/dfffffdg37/dfffdg23/",
  "dbffbfffffbg32/bg22/dfffffffdfffdbg12/dfbffbdfbfdfffffffdfffffdfffffffbfffffffdbg150/"]

/-- Packed bitset 62 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask62 : Nat := sunMask% [
  "g12/bg25/dg20/bg30/bfffffffdfffdfdfffffdfffdffffbbfdg14/bg336/dfffffbg65/dfffffbg28/bg",
  "95/bg90/dg53/dg79/dfffffffffbfbfffffbfffffffffbg23/bfbfffffdg21/bg28/bffffffffbg77/bg2",
  "6/bffffffffbffffffffbg150/bg47/dg11/bg22/bg17/bg101/bg11/bg11/bg686/bfffffbg14/bffbg21",
  "3/bg11/bfbg65/bg17/bg29/bg15/bg11/bg37/bfffffbfffbg29/bfbg89/dg21/bfffffbg13/9g17/dfff",
  "dg19/dfffbfbg591/bffffbg50/bffbg14/bg17/bg44/bg248/dg11/dg465/"]

/-- Packed bitset 63 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask63 : Nat := sunMask% [
  "ffffffdfdfffbg46/bg30/bfffffffdfffdfdfffffdfffdffffb9fdg14/bg336/9g71/dfffff9g28/bg41/",
  "bg53/bg90/dg53/dg89/bfffffffbfffffffffbg23/bfbfffffdg21/bg28/bffffffffbg77/bfffffbg20/",
  "bffffffffbffffffffbg198/dg71/dg34/bg47/bg11/bg936/bfffffffbfffbfbg63/bfbg17/bg29/bg15/",
  "bffffbfffffbbg29/bffffbffffffffbffbg92/bg119/bg591/bffffbdfbffbg35/bffffffffbffbg14/bf",
  "ffbg13/bg27/dg265/dg11/dg279/dg11/dfffffdg167/"]

/-- Packed bitset 64 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask64 : Nat := sunMask% [
  "g12/bg32/dg10/dffbg30/bfffffffdfffdfddffffdffffffffb9fddg13/bg336/dg31/bg23/bfffffffdg",
  "13/9fbfdg24/bg47/bfffffffffddg10/dfffffdg17/dfbfffdg140/dg17/dg68/dg10/bffffffdffbffff",
  "ffffddg13/bfbfffffddfffffddg13/bg14/dg13/bffffffffbg77/bfffffbg20/bffffffffbffffffffbg",
  "184/dfffffdg22/dg14/dg22/bfffddg13/dffddg10/dg67/bfffdffffffdbg112/dfffffdg582/bffbg14",
  "/bffbg62/bg150/bg11/bfbg63/bfbg17/bg29/bg15/bffffbffffffbg43/bffbbg58/bg102/dg23/dfffd",
  "fdg11/dfffdg595/bg11/bfbg41/bg17/bfffbg13/bg12/dg14/dg14/dg74/bg53/bg62/ddg64/ddfffdg4",
  "65/"]

/-- Packed bitset 65 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask65 : Nat := sunMask% [
  "ffffffdfddg23/dg22/dffbg15/dg14/bfffffffdfffdfddffffdfffffffff9ffdg13/bg336/dg77/9g28/",
  "bg95/bg90/dg53/dfffffdg11/dg71/bfffffffbffffffdffbffffffffdg14/bfbfffffddfffffdg14/bg1",
  "4/dg13/bffffffffbg77/bfffffbg20/bffffffffbffffffffbg198/dg14/dg38/dffdg14/dffdg11/dg67",
  "/bfffdg17/dg53/dfbg870/bfffffffbfffbfbg59/bfffbg19/bg29/bg15/bffffbffffffbg43/bffbg804",
  "/bfffffdfbdffbfbg41/bg17/bfffbg13/bg12/dg14/dg14/dg74/bg53/bg62/dg23/dg35/dfffffdffffd",
  "g465/"]

/-- Packed bitset 66 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask66 : Nat := sunMask% [
  "af22ff8f00f38f15f38f2ff38f10f38f00fbcf4cf7g14/09f3ff46ff9f3ff38f38ff8f89ffffffffaf2af3",
  "8f0fff8f00f3cf45f78ff0f38f04f38f4fff8f00f3ffffffef5cffff6ff6ffffffff5ff6ef5cfeef4cfeef",
  "4cf6ef4cf6ffffffff4df7ff4cfeff7fffeffcffefcdfeffffffefeef6ef4df6ef4cf6efccfeeffef6efdc",
  "ffef4ff6efdcfeff4cf6ffffff9ff9f39ff9f3bffff3bffbf39ff9fbdffff79ffdf39ff9fffff9fffff9ff",
  "9ff9f39ff9fffff9g13/7dff9f79ff9f3dffff79ff9f39ffdf39ffff3fff9f3fff9f38ff0f3cff4f68ff9f",
  "afffff28ff0f3cff0facff4f69ff0f2fff0fffffaf3fff0fa9ff9fa8ff0f2cffdfeg12/8ff0f2cff4f6fff",
  "fff8ffafb8ff4ffffffff9ff0f2ffffff8ff8fb8ff8fa8ffff2afffff8ff0f2fff2faffffff9ff0f28ff0f",
  "ffffcf7fff1fb9ffff28ff0f28ff9feffffffaffaf28ff0f2bff5f3cffff68ff0f38ff4f28ffff3cff4f6a",
  "ff2f68f88fb8f88fa8ffdfaaf8ffa8f98fa8ff8faffffff8f88fa8f88ffff8afbff8afa9fa9fa8f9ffaafa",
  "ffeffffffafaffe8fc8fa8f88ffcfccg14/cfcffe9fd9ffcffffa9f10f39ff4f2df31f39f1ff2bf14f2fff",
  "fffdf5ff69f11f39f10ffff3af3ff10fa9f31ff9ff0fa9f9ffeffffffbfbef29f10f29f30f2df55f79ff0f",
  "29f14faff7ff69f10f29f10f29ff1f3ffffff9f31fa8f1ff2df55f6af10fbcf55f68f18f2af32ffff18fff",
  "f10fe9f3fffffffffcfddfeffffffafbff28f14f29f11f3cf5cf68ff0f2ff14fe8f9ff28f10f28f10f28f9",
  "8ff9f8fff8f51f38f8ffbff10f3bf11fbffffff8f00fb9f04g10/20fbff35f7af32f38f8fffffffffaf2af",
  "39f00f3ef44f7cfc4ff8ff0f39f05f3ffffff9f02f3ff00f38f88fb8f88fa8f99faff8fff8fb8faafaaffc",
  "fccfe9ff9fb8f88ffffaafbff88fedfa9faffffffafaffeffffffeffefe8f89fa8f98faefccfe8ff8ff8ff",
  "cfa8f9ffaafa8fa8f88faffffffdf18f3df13f3df4ff6df10ffdf1ffaffeef6df20fedf00ffff08f3ff2af",
  "aff21f2ff32f2df99fefffffffffef2df00f2ff51f3df55f7dff8faff04f6df0ff2df20f3df08f28f00f38",
  "f00f28f9ffaffffff8ffaf2af22ffcfc4f6ffffffff04ffff08f3ffffff9f21f2cf54f68f8ffeffffffaf2",
  "ef28f00f28f00f2cfc4f69ff9fb8f06f28f0ffa9f08f2ff00f2cf44f78f88f28f99facf4ff68ff2fffffff",
  "fcf44f78f04f68f0cffff08ffff00fa9f31f28f54faaf8ffeffffffff3af28f4fffaf22f2cff4f69ff1f3c",
  "f44f68f8ff2cf81f3af22f3ff08ffff08f2ff5df6ffcffeff58f3g15/8f2ffffffff08ffff08faff2ff2ff",
  "38f2ff89feffffffffaaf2ff0cf3ff0ff2ff4cf6fffff2ff1df3ffffffff6cf2ff08f2cf54f7cfc4f6cff5",
  "f6cfcff6cf56f6df44feeff4f7cf4ffecf44fffffcf7ff44fedf65f6ef7effcfcffeffffffef6efeffffff",
  "cf44f6cff5f6cff4f6ffffffcf6ff6ffffffcf44f6af22f3cfe4f6cfbff2cf2ff2af3afa9f20fbdf75f7af",
  "20f28f20ffff28ffff64fe9f21f2af30ff8fa9ffffffffaf2af28ff0f29f31f7cff4f68ff0f29f24f2ffbf",
  "fb8f20fe8fa0f29f11ff9f11f39f13f39f1ff39f11f39f11ffdf55f7ff91f39f11ffff1df3ff11fb9fb9fb",
  "df11f3bf99g14/df55ffbf1fffdf5ff79ff1f39f15f39f1ff3ff73f39f11fb8f20f38f20f28f3ff28ffff2",
  "8f30f28f20faef64f6df3ff38f24ffff28f3ff28fa9f21f69f30f28fa9feffffffaf2ff69f33f7cfe4f6cf",
  "f4f68ff0f28f65f28f2ff29fa0f29f6ff2bf33f3af22f2aff3f6af2ff2af32f2af22feef66f6aff2f2bf3f",
  "ffff2af3ff2afabf23f2af32f2afebfeffffffaf2af2ffffffaf22f2ff77f7aff2f6ffffffafaffaaf23f6",
  "ef22f2cf00f3cf02f2cf55f6df8ff2cff4f6ef32ffcf44f6g14/2af3ff01fadf21f2ffffffcf89feffffff",
  "ef2af2cf04f2cff0f2df55f7cff0f2cf44f6df0ff6cf14f2cf80f2g144/9f11f39f11f39f35ffff3ff3dff",
  "5f3ff19ffdf55f79f11f39f15ffff39f3ff9dffff31f39f11f39f99g10/7ff79f99fbdf19f3fffffffff1g",
  "14/df55f7ffffff8f04f7af0ff68ffdfe8f1fff8f14f69f14fecf44f6af24fe8f04ffff3cf7ff04fefffff",
  "fcf16f68f8dfeffffffaf2ef6fffcff8f04f6fff7f68ff4f68f0ff68f8ffe8f8cfeffffff8f0fff8f2fff8",
  "f1fff8f0fff8f1fffaf0fffff4fff8f0fffaf2fffff3fffffffffdf6fff8f5fff8fcfffffffffef2fffcf4",
  "fff8f0fffef6fff8fffff8f8fff8f0fffffffff8f0fff8f00f38f00f38f11f28f0ff28f10f28f00facf44f",
  "68f20f2ffffffff08f3ff46feff21f28f11f2afafffffffffef2bff9f31f38f41ffeff4f6aff2f38f84f28",
  "f0ff29f00ff9f00f28f18ff8f9fffffffff8f1ffffff0ffaf14ffef5fff8f10ffcf12ffff19ffff3aff9ff",
  "1ff8f90ff8f99ffffffffaf3affaf10ff8f10ffdf55ffcff5ff8ff4ff8fffff8f14ffffffffcff4f7cff4f",
  "fcff5f6cffff6cff4f6cffffecffcfeeff4f6fffffffffcf7fff4fedff5f7ffffffeffffeg11/7cff4f6ff",
  "f4fedffcf6cff4f6dff4f6effff6cff4f6cff5f68f0ff38f41f3cf55f78ffff39f11f3g12/8f89fb8f01ff",
  "ff09fffff1fbffffff9f11f38f89ffffffffbf3bf3af63f3cf45f7cf4ff7fff1f38f05fb8f0ff38f01fb8f",
  "01f38f00f7af88fe8f31f6af2ff6cf54f6af32fecf44f68f1ff6af22ffff08f7ff00fe9fe9fe8f10f68ff9",
  "feffffffef6ff7df11f79f11f7ef6ef78ffff6cf04f6df0fffaf22f6cf41f6g144/"]

/-- Packed bitset 67 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask67 : Nat := sunMask% [
  "af22ff8f00f38f11f38f0ff38f10f38f00fbcf44f7g14/08f3ff44ff9f3ff38f10ff8f89ffffffffaf2af3",
  "8f0fff8f00f3cf44f78ff0f38f04f38f0fff8f00f3ffffffef4cffef4ff6ffffffff4ff6ef5cf6ef4cfeef",
  "4cf6ef4cf6ffffffff4cf7ff4cfeff6fffeffcffefcdfeffffffef6ef6ef4cf6ef4cf6efccfeeffcf6efcc",
  "ffef4ff6efccfeef4cf6ffffff9ff9f39ff9f39ffff3bffbf39ff9fbdffdf79ff9f39ff9fffff9fffff9fb",
  "9ff9f39ff9ff9ff9g13/79ff9f39ff9f3dffff79ff9f39ffdf39ffff3fff9f3fff9f38ff0f3cff4f68ff9f",
  "afffff28ff0f38ff0facff4f68ff0f2fff0fffff8f3fff0fa9ff9fa8ff0f2cffdfeg12/8ff0f2cff4f6fff",
  "fff8ff8fb8ff4ffffffff8ff0f2ffffff8ff8fb8ff0f28ffff28fffff8ff0f2fff2faffffff8ff0f28ff0f",
  "ffffcf7fff1fb9ffff28ff0f28ff9feffffffaffaf28ff0f29ff1f3cffff68ff0f38ff4f28ffff3cff4f6a",
  "ff2f28f88fb8f88fa8ff9fa8f8ffa8f98fa8ff8faffffff8f88fa8f88ffff88fbff88fa9fa9fa8f9ffaafa",
  "ffeffffffafaffa8f88fa8f88ffcfccg14/cfcffe9f99fb8ffffa9f10f39ff0f29f11f39f1ff29f10f2fff",
  "fffdf5ff69f11f39f10ffff3af3ff10fa9f31ff9ff0f29f9ffeffffffbf3af29f10f29f10f2df55f79ff0f",
  "29f14f2ff7ff69f10f29f10f29ff1f3ffffff8f11f28f1ff2cf54f68f10fbcf54f68f10f2af32ffff18f3f",
  "f10fa9f3fffffffffcfddfeffffffaf3ff28f10f29f11f3cf54f68ff0f2ff14f28f1ff28f10f28f10f28f8",
  "8fb8f8fff8f11f38f8ffbff10f39f11fbffffff8f00f38f00g10/00fbff21f3af32f38f8fffffffffaf2af",
  "38f00f3cf44f7cf44ff8ff0f38f05f3ffffff8f00f3ff00f38f88fb8f88fa8f99faff8fff8f98faafaaffc",
  "fccfe9ff9fb8f88ffffaafbff88fa9fa9faffffffafabfeffffffeffefe8f88fa8f88facfccfe8ff8ff8ff",
  "cfa8f8ffa8f88fa8f88faffffffdf00f3df11f3df4ff6df10ffdf0ffaff66f6df00f2df00ffff08f3ff22f",
  "aff21f2ff32f2df89fefffffffffaf2df00f2ff11f3df55f7dff8faff04f2df0ff2df00f3df00f28f00f38",
  "f00f28f1ff2ffffff8ff0f2af22ffcf44f6ffffffff00ffff08f3ffffff9f21f2cf54f68f8ffeffffffaf2",
  "af28f00f28f00f2cf44f69ff9fb8f04f28f0ff28f00f2ff00f2cf44f78f00f28f99facf4ff68ff0fffffff",
  "fcf44f78f00f28f00ffff08ffff00fa9f21f28f10f28f8ffeffffffff2af28f0fffaf22f2cff4f69ff1f3c",
  "f44f68f0ff28f01f3af22f3ff08ffff08f2ff5df6ffcffeff18f3g15/8f2ffffffff08ffff08faff2ff2ff",
  "18f2ff89feffffffff2af2ff08f3ff0ff2ff4cf6fffff2ff1df3ffffffff08f2ff08f2cf44f7cf44f6cff5",
  "f6cf4ff6cf54f6cf44fecff4f7cf4ff6cf44fffffcf7ff44fedf65f6ef76ffcfcffeffffffef6ef6ffffff",
  "cf44f6cff4f6cff4f6ffffffcf4ff6ffffffcf44f6af22f3cf64f68f3ff28f2ff2af32f28f20fbdf75f78f",
  "20f28f20ffff28f3ff64fe9f21f28f30ff8fa9ffffffffaf2af28ff0f29f31f3cff4f68ff0f28f24f2ffaf",
  "fb8f20f28f20f29f11ff9f11f39f11f39f1ff39f11f39f11ffdf55f7ff11f39f11ffff19f3ff11fb9fb9fb",
  "9f11f39f99g14/df55ff9f1fffdf5ff79ff1f39f15f39f1ff3ff33f39f11f38f20f38f20f28f3ff28ffff2",
  "8f30f28f20facf64f69f3ff38f20ffff28f3ff20fa9f21f28f30f28fa9feffffffaf2af29f31f3cf64f6cf",
  "f4f68ff0f28f25f28f2ff28f20f28f2ff2bf33f3af22f2aff3f2af2ff2af32f2af22faef66f6aff2f2bf3f",
  "ffff2af3ff22fabf23f2af32f2afabfeffffffaf2af2ffffffaf22f2ff77f7aff2f2ffffffafaffaaf23f2",
  "af22f2cf00f3cf00f2cf55f6cf0ff2cff4f6ef22ffcf44f6g14/2af3ff00fadf21f2ffffffcf89feffffff",
  "ef2af2cf00f2cff0f2df55f7cff0f2cf44f6cf0ff2cf00f2cf00f2g144/9f11f39f11f39f11ffff3ff39ff",
  "1f3ff11fbdf55f79f11f39f11ffff19f3ff99fbff31f39f11f39f99g10/7ff79f99fb9f11f3fffffffff1g",
  "14/df55f7ffffff8f04f78f0ff68ffdfe8f0fff8f14f68f04fecf44f68f04f68f04ffff0cf7ff04fefffff",
  "f8f14f68f8dfeffffffaf2ef6fffcff8f04f6fff6f68ff4f68f0ff68f8ffe8f8cfeffffff8f0fff8f0fff8",
  "f1fff8f0fff8f1fff8f0fffcf4fff8f0fffaf2fffff1fffffffff9f2fff8f1fff8f8fffffffffaf2fffcf4",
  "fff8f0fffef6fff8fffff8f0fff8f0fffffffff8f0fff8f00f38f00f38f11f28f0ff28f10f28f00facf44f",
  "68f00f2ffffffff08f3ff44feff21f28f10f2afabffffffffaf2aff9f11f38f00ffcff4f6aff2f38f04f28",
  "f0ff28f00ff8f00f28f10ff8f1fffffffff8f1ffffff0ff8f10ffcf5fff8f10ff8f10ffff19ffff32ff9ff",
  "1ff8f10ff8f99ffffffffaf3aff8f10ff8f10ffdf55ffcff5ff8ff4ff8fffff8f10ffffffffcff4f7cff4f",
  "fcff5f6cffff6cff4f6cffffecffcfecff4f6fffffffffcf7fff4fedff5f7ffffffeffffeg11/7cff4f6ff",
  "f4f6cff4f6cff4f6cff4f6effff6cff4f6cff5f68f0ff38f01f3cf55f78ffff39f11f3g12/8f89fb8f01ff",
  "ff09fffff1fbffffff8f11f38f89ffffffffbf3bf3af23f3cf45f7cf4ff7fff1f38f05f38f0ff38f01f38f",
  "01f38f00f78f88fe8f11f6af2ff6cf54f6af22fecf44f68f0ff6af22ffff08f7ff00fe9fa9fe8f10f68ff9",
  "feffffffef6ef79f11f79f11f7ef66f78ffff68f04f68f0fffaf22f68f01f6g144/"]

/-- Packed bitset 68 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask68 : Nat := sunMask% [
  "ffffff9f9ffbbf9g15/9f9ffbdfdg17/bffbffdfff9ffffbffffff9g11/bg13/9fffffdfffdffffb9f9fff",
  "ffffffdffffbg50/dg11/dg23/dg17/dfffffdfffffdg11/dg17/dg147/9ffffbg29/bffffff9ffffbg11/",
  "bg11/bffffffdg17/9ffffbg12/dffffb9g16/bffffff9ffffb9g28/bffffff9fffff9g16/b9ffffbfffff",
  "f9g11/bffffb9ffffbbg11/dffffbfffffbbg11/bfffffdg29/dg17/dg17/dg29/dg35/dfffffdg11/bg31",
  "/dfffbf9fffbf9fffffbfffffdfffbg23/bfbfffbf9g11/dfffffffffbg17/bfdfff9ffffbffffffbfbg15",
  "/bffffbffffff9f9ffbffffffff9fffffffff9g11/dfdfffffffffbffffbdfdfffbf9fffdfdffffffffbff",
  "9fffbfbfffffffff9fbg321/dg11/dfffffdg29/dg29/dg23/dfffffdg869/9g11/bfbg15/dg11/dfbfff9",
  "fbg15/9g11/9fbg15/9fbg27/bfbfffffffff9fffffbffffbfffffbbg29/bffffbbg10/bfffffbbffffbg1",
  "8/bffffbffffffbg23/bffffbg11/bfffffbffbffbg44/bffbfffffbg29/bfffffbg17/bffffffffbfffff",
  "fffbffbffbg288/bfffffbfbfffbg17/bfbfffffffffbfbfffffbfffffbg21/bfbfffffffffbfbffffffff",
  "fbfbg21/bfbg15/bfffffbfbfffbf9g15/bfbfffffdfffbf9g11/bg17/dfffbfdg11/bfffffdfffff9g17/",
  "bg17/9fffdffffbdf9ffbg18/dfbffbdfdfffdfbffbffffffff9ffbffdg11/dg17/bfffdfbffbffdg15/df",
  "9ffbffffffdfffffdf9ffbdfffffdf9g23/9fffffdfffdf9fffff9fffffdfffffffffdfffffffdfffff9g1",
  "1/bfffffbfffffffffdfdfffdfffffdg11/dg11/dfffffdg29/dg29/dg29/dg41/dg149/9fffffbfffffbg",
  "17/bfffffdfffffbg23/9g29/dfffffbg11/dg23/dg149/"]

/-- Packed bitset 69 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask69 : Nat := sunMask% [
  "ffffff9fdffbbfdg15/9ffffbffdg20/bffdfff9g23/bg13/dfffffffffdffffbbfdg14/bg294/9g41/dg7",
  "1/dfffffbg23/9ffffb9g28/bffffffbfffff9g16/bg30/dffffbbg16/bfffffbbg17/dg47/dg47/dg41/d",
  "g43/dfffbfdg17/dfffbg23/bfffffffdg41/dfff9g29/bg11/9fdg11/dfffffffff9g23/bfffffdfffffb",
  "fdfffdg13/dg15/dg323/dg11/dg65/dg29/dg869/bg11/bg113/bg22/bfffffbg30/bg22/bfffffbg18/b",
  "ffffbffffffbg23/bffffbg23/bg47/bfffffbg29/bfffffbg35/bg588/dfdffbg23/bdfdg17/dffbffdg1",
  "1/dg21/dffffbffdg17/dg15/dfdfffdfffffdg31/dfffffdfffffdfffffdfffffffffdfffffffdg33/dff",
  "fffdg29/dg65/dg29/dg41/dg155/bfffffbg29/bg59/bg185/"]

/-- Packed bitset 70 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask70 : Nat := sunMask% [
  "ffffffbg83/bg29/bg121/dg41/dg147/9ffffbg29/bffffffdg28/bg47/bbg16/bg12/9g35/9g53/9ffff",
  "fbg23/bg17/dg65/dg29/dg35/dfffffdg53/bfdg39/bfffffbfdg41/dfff9g43/dg21/dg23/bfffffdfff",
  "ffbfdfffdg13/dfffbg11/dg335/dfffffdg59/dg23/dfffffdg869/bg65/bg29/bg29/bg220/bfffffbg3",
  "5/bg17/bg17/bg590/dg29/dg17/dg17/dg29/dg17/dg21/dfffffdfdg33/dfdfffffdfffffdfffffffffd",
  "fffffffdg33/dfffffdg17/dg335/dg29/dg29/dg17/dg23/dg149/"]

/-- Packed bitset 71 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask71 : Nat := sunMask% [
  "ffffff9ffffbg18/9g28/bg30/bg23/dfffff9g16/bg336/9g53/dg23/9g167/dg29/dg65/dg41/dg53/bg",
  "17/bg23/bg53/9ffffbg24/bg11/9ffffbg18/bg23/bfffffdg11/dg10/bffffffbg11/dg1301/bg148/bf",
  "ffffbg30/bffffbg11/bg804/dffffbdffffbg18/dg16/bg11/bg36/dg23/dg17/dg149/dg35/dg59/dg41",
  "/dg155/bg35/bg53/dg17/dg173/"]

/-- Packed bitset 72 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask72 : Nat := sunMask% [
  "ffffffffbfffffbg17/bg23/bg65/bg314/bg65/bg410/bfffffbg41/bg50/bffffffffbg29/bffbg71/bf",
  "fffffffbg1325/bg65/bg17/bg50/bfffffbg35/bg11/bg11/bg128/bffbg41/bg26/bg311/bg35/bfffff",
  "bfffffbg239/bffbg20/bg14/bffffffffbffbg38/bffbg20/bg29/bg23/bg11/bg53/bg621/"]

/-- Packed bitset 73 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask73 : Nat := sunMask% [
  "g14/bfffffbg11/bg23/bg23/bg41/bg29/7g11/7g20/efffffeffffffff7ffffffffeg32/7ffeff7g23/7",
  "ffefffffeff7g147/bffffbg11/afffffbg11/afffffedffffeg17/e9ffffa9ffffag29/eg11/b9g16/ag1",
  "2/9g11/bg23/9g23/9fffffdg23/dfffffbfffffdg11/bg11/dg11/9ffffbbfbffeffffffbfbffbg11/aff",
  "ffff9fbffbffbg14/e9fbffa9g17/bffffedffffbbg23/dffffedfffffdg11/dfffffff3fff9f3ffbg12/d",
  "f7fffffffff9f3fffff3fffffbfffff3fff9ffffb9fbfffffffffbffffbdf3fffbf7ffbff7fffffffff9f3",
  "g15/dfffffbg13/3fffbfbg11/3g11/3fffbf3fffff7fffffbfffff7g21/bfffffff7fffbf7g21/bfbffff",
  "f7g27/dg23/dfffffdg29/dg41/dg11/dg161/df3fffffffffdf7g11/3ffefffffedffffedg16/eff3ffef",
  "f7fffdg16/edfbfffff7fffdf7g11/3fffdf3ffeff7fffdg10/bff7g23/7fffdg13/3ffffffffbffffff9f",
  "3ffbdf7fffbg13/7fffff3ffbff7fffdg10/bff3fff9f7fffff7ffbg158/7ffeg35/affffffffbfffffbff",
  "aff7ffefffffeg32/7ffffffffaff7g11/7ffbff7g38/effffffdf7ffeff7g17/7ffeff7fffdg13/7ffeg1",
  "1/eg11/effffffdffffeg156/9fffff9g10/bg26/bffbdfbfffffbffbffbffbffbffbfffffbbfbg27/dg10",
  "/bffffff9fbffffffffbdfffffbfffffff7ffeff3ffabffffbffffffffbffag14/7fffff7fffffbffabfbf",
  "ffbffffabfbfffffffffbffffeff7ffffffffeg18/bfbffefffffeg164/7g17/3g23/3ffbfffffbg29/bff",
  "3ffbfffffbff7ffffffffbffffffff3ffffffffbg150/9ffffbdf7fffff3fffff3g11/3fffdf7fff9f3fff",
  "df7fffff3ffbffbfffff3ffbffffffdg17/dfbffbff7ffbg24/df7fffffffffdfffffff7ffefffffedf7g2",
  "0/eff7fffff7fffff7ffffffffeg12/dg25/7ffeg12/df7g21/bfffffbfbg11/bg11/bfffffffffbfbg11/",
  "bg15/bfffffbg100/eg11/eg29/eg35/eg17/eg12/dfffffdg11/dg23/dfffffdg17/dg41/dg17/dfffffd",
  "g11/dfffffdg28/edffffefffffeg17/edg29/dffffefffffedffffefffffeg18/dfffffbffffbbfffffff",
  "7fffbffffbg18/bfbffbbf3fffff7ffffffffbffffffbf7ffbbg13/7ffbfffffbg17/bbfbfffff7fffff7f",
  "fbg17/efffffeg17/edg10/eg17/edffffefffffeg41/effffffdg11/dg149/"]

/-- Packed bitset 74 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask74 : Nat := sunMask% [
  "g152/7g47/7g41/7fffff7g23/7g11/7g147/bffffbg11/bg17/bffffffdg23/9g10/bg41/b9g16/bg12/d",
  "g35/9g23/dfffffdg23/dfffffbg29/dg17/bg59/bffffbbg17/bg10/bbg47/dg29/df7fffffffff9f7g21",
  "/9g17/bfffffff7g11/7g497/7fffffffffdfffffdg25/7g29/7fffdf7g17/7g20/bg30/dg22/bffffff9f",
  "fffbg29/bffffffdg17/bg599/bg41/dg16/bfffffbfffffbg30/dg10/bffffffbg10/bffffffbfffffff7",
  "fffff7g35/7fffff7fffffffffbfffffbg25/7g27/bg175/7g41/7ffbfffffbg29/bff7g11/7ffffffffbf",
  "fffffff7ffffffffbg1019/bbfffffff7g33/bfffffff7ffffffffbg11/bg14/7ffbfffffbg17/bbg16/bg",
  "42/dg29/dg221/"]

/-- Packed bitset 75 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask75 : Nat := sunMask% [
  "g152/7g32/eg14/7ffffffffeg32/7ffeg38/7g164/bg59/bg41/bg17/bg161/eg23/eg29/efffffag23/e",
  "fffffbg29/eg26/7g23/7g17/7g41/7g11/7g11/7g602/bg53/bg11/bg29/bg257/efffffeg32/7fffffff",
  "faff7g11/7ffbg41/eg56/7g26/eg11/eg602/7g17/7g23/7ffbfffffbg29/bff7g11/7ffffffffbffffff",
  "ff7ffffffffbg158/7g35/7g11/7g14/bg29/bg32/7g17/7ffeg29/eff7g11/7ffffffffeg257/eg95/eg7",
  "32/"]

/-- Packed bitset 76 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask76 : Nat := sunMask% [
  "g14/bg17/bg23/bg65/bg314/bg65/bfffffbg41/bg17/bg350/bg11/bg29/bg23/bg461/bg23/bg35/bg9",
  "53/bg53/bg11/bg263/bffbg41/bfffffbg11/bffffffffbffffffffbg1446/"]

/-- Packed bitset 77 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask77 : Nat := sunMask% [
  "g14/bfffffbg11/bg23/bg863/bg41/bg23/bg461/bg23/bg89/bg143/bg641/bg35/bg77/bg17/bg47/bg",
  "509/bfffffbg23/bg53/bg809/bg77/bg309/"]

/-- Packed bitset 78 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask78 : Nat := sunMask% [
  "ffffff9fbdfbffbg17/bdg22/bffbg14/bdg14/bfbfffdfbfffdfbdfbdffdfffffdff9fbdfb9fffffdffdf",
  "bg39/dg11/dg59/dg17/dg11/dg152/bffffbdg10/bg24/9ffffbg11/bg11/bfffffbdg17/dffffbg17/b9",
  "g28/bg41/bg53/bg17/bg24/dfffffdg41/dg47/dfffffdfffffdg17/dg11/dg11/9ffdg26/dg11/bfffff",
  "ffbffffffdffbffffffffdff9fbfffffffffbfbffffffdffdffdffdffdfffffdffbfbfffffffffdffdffff",
  "ffff9ffffbffffffffbg27/bfbffbg30/dg11/bfbfffffbfffdfbffbdg10/bffffffbfbffbfffffbg150/d",
  "g35/dffdffffffffdg14/dg32/dffdffdffdg14/dffdffdffffffffdffdg22/bg27/dg13/bg11/bfffffbf",
  "ffdg23/dfbg23/bfffdfbg12/dg29/dffdg38/dg29/dffdfffffdffdfffffdfffffdffdg17/dg29/dfffff",
  "dg71/dfffffdg317/dg29/dg23/dg11/dg29/dg11/dfffffdg11/dg152/bfffffbfbfffbfbg59/bfffbg19",
  "/bg29/bg15/bffffbbffffbbg19/bfffffffffbffffbffffffffbffbffffffbffffbg32/bffbg44/bg47/b",
  "g71/bg591/9ffffbdfbdfbbfbffbg14/bfffdffdfffffdfbffffffffbffbg14/bffbbg13/bfffdffdfbdff",
  "dfffffdffffffff9fbffbdfffffdffdffdfffffbfffffbfbg23/bfffffffffbfbg11/bfffffffffbffffff",
  "fbg17/bg27/bfffffbg17/dg35/dffdfffffdg17/dg32/dffdfffffdffdffdg182/bfffffbg29/bfffffbg",
  "29/bg209/"]

/-- Packed bitset 79 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask79 : Nat := sunMask% [
  "ffffffffbffbffbg41/bffbg32/bfffffbfffffbg17/bg14/bg782/bg35/bg56/bffffffffbg29/bffbg44",
  "/bfffffbg20/bffffffffbffffffffbg353/bg11/bg65/bg884/bg83/bg29/bg20/bfffffbg35/bg11/bg9",
  "2/bg119/bg596/bffbffbg35/bg11/bg32/bg59/bg35/bg47/bg627/"]

/-- Packed bitset 80 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask80 : Nat := sunMask% [
  "ffffffffbfffffbg41/bg41/bfffffbg332/bg41/bg23/bg416/bg65/bg26/bffffffffbg29/bffbg50/bf",
  "ffffbffbg11/bffffffffbffffffffbg1316/bg83/bg50/bg41/bg23/bg35/bg92/bg71/bg599/bg23/bg1",
  "4/bg11/bg41/bg20/bffbg26/bg23/bg11/bg675/"]

/-- Packed bitset 81 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask81 : Nat := sunMask% [
  "ffffffdffdffffbg18/dg25/bg14/bdg14/bfbfffdfbg21/bfffffbg10/bg336/9g53/dg23/bg28/bg95/b",
  "g48/dg95/dfffffdg29/dg11/dg41/bfffffffbffffffdffbffffffffdg14/bfbffffffdffdffdg14/bg11",
  "/dffdffffffffbffffbffffffffbg27/bffffbg42/bfbfffffbg20/bffffffffbffffffffbg311/bg41/bg",
  "21/dg53/dfbg12/dg101/dg23/dg731/bfffffffbfffbfbg59/bfffbg19/bg29/bg15/bffffbffffffbg29",
  "/bffffbg816/bffffbdfbdffbfbffbg41/bg18/bg17/dffdfbfffdg14/bfbfffffffffdfffffdg13/bg33/",
  "bg23/bg25/bg90/dg23/dg35/dfffffdg470/"]

/-- Packed bitset 82 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask82 : Nat := sunMask% [
  "ffffffffbfffffbg83/bfffffbg332/bg11/bg41/bg11/bfffffbg41/bg368/bg35/bg29/bg26/bfffffff",
  "fbg29/bffbg44/bfffffbfffffbffbg11/bffffffffbffffffffbg353/bg47/bg29/bg878/bfffffbg83/b",
  "g50/bg41/bg59/bg764/bfffffbffbg29/bg11/bg17/bg23/bg20/bg29/bg35/bg47/bg627/"]

/-- Packed bitset 83 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask83 : Nat := sunMask% [
  "ffffffffbg11/bfffffbg29/bg41/bfffffbg120/dg23/dg29/dg37/bg41/bg65/bg11/bg11/bfffffbfff",
  "ffffffdfffffdfffffdfbg23/bfffffbfffdg17/dfffffdg13/bg17/bg321/dg28/bg11/bffffffdg16/bf",
  "ffffbdfffffdfffffdfffffdffffbg12/dg13/bg14/bffbg20/bffbg44/bg11/bffbg11/bffffffffbffff",
  "ffffbg302/bg17/bdffffbg11/bdg10/bffbffffffffbffffffffbffbdg25/bfffffffffdfbffbg12/dfbg",
  "81/dg29/dfffffdfffffdg17/dg47/dfffffdg29/dg41/dg17/dg119/dg23/dg227/dg41/dg17/dg160/bg",
  "17/bg41/bg11/bg17/bg482/bg21/dfbfffffffffdfffffffbg11/bg11/bfffffffffdg17/dfffffdg11/d",
  "g322/bffffffffbffbffffffdfbffbffffffdfffffffbffffffffbffbg17/bffbg18/dfbfffdfffffdg10/",
  "bfffffbg735/"]

/-- Packed bitset 84 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask84 : Nat := sunMask% [
  "ffffffffbg428/bg65/bfffffbg41/bg17/bg350/bg11/bg29/bg23/bg26/bg38/bffbg59/bg11/bffffff",
  "ffbffffffffbg302/bg23/bg11/bg23/bg53/bg953/bg11/bg935/bg23/bg14/bffffffffbffbg17/bffbg",
  "20/bg20/bg741/"]

/-- Packed bitset 85 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask85 : Nat := sunMask% [
  "g20/bfffffbg29/bg863/bg11/bg29/bg23/bg461/bg17/bg41/bg53/bg911/bg41/bg11/bg935/bg23/bg",
  "23/bg23/bg41/bg741/"]

/-- Packed bitset 86 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask86 : Nat := sunMask% [
  "ffffffffbg17/bg71/bg338/bg11/bg29/bg23/bfffffbg41/bg17/bg350/bg11/bg23/bg29/bg26/bg38/",
  "bffbg44/bg14/bg11/bffffffffbffffffffbg302/bg17/bg29/bffbffffffffbffffffffbffbg41/bg14/",
  "bg878/bg59/bg29/bg917/bffffffffbg29/bg11/bg17/bg23/bg20/bg741/"]

/-- Packed bitset 87 in the quad geo8r01neg z certificate. -/
noncomputable def certificateQuadGeo8R01NegZMask87 : Nat := sunMask% [
  "g920/bg18/dg23/dfffffdfffffdg10/bg12/dg28/bg107/bg311/bg17/bg29/bg11/bg11/bdg35/dffffb",
  "g96/dg35/dfffffdg17/dg47/dg35/dg41/dg17/dg143/dg227/dg41/dg17/dg160/bg17/bg41/bg606/df",
  "ffffdg11/dg322/bg11/bg11/bg47/bg41/bfffffbg735/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R01NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R01NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R01NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R01NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R01NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R01NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R01NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R01NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R01NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R01NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R01NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R01NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R01NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R01NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R01NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R01NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R01NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R01NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R01NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R01NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R01NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R01NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R01NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R01NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R01NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R01NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R01NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R01NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R01NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R01NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R01NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R01NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R01NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R01NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R01NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R01NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R01NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R01NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R01NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R01NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R01NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R01NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R01NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R01NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R01NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R01NegZMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R01NegZMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R01NegZMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R01NegZMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R01NegZMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R01NegZMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R01NegZMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R01NegZMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R01NegZMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R01NegZMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R01NegZMask55
private noncomputable def m54 : Nat := certificateQuadGeo8R01NegZMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R01NegZMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R01NegZMask58
private noncomputable def m57 : Nat := certificateQuadGeo8R01NegZMask59
private noncomputable def m58 : Nat := certificateQuadGeo8R01NegZMask60
private noncomputable def m59 : Nat := certificateQuadGeo8R01NegZMask61
private noncomputable def m60 : Nat := certificateQuadGeo8R01NegZMask62
private noncomputable def m61 : Nat := certificateQuadGeo8R01NegZMask63
private noncomputable def m62 : Nat := certificateQuadGeo8R01NegZMask64
private noncomputable def m63 : Nat := certificateQuadGeo8R01NegZMask65
private noncomputable def m64 : Nat := certificateQuadGeo8R01NegZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo8R01NegZMask67
private noncomputable def m65 : Nat := certificateQuadGeo8R01NegZMask68
private noncomputable def m66 : Nat := certificateQuadGeo8R01NegZMask69
private noncomputable def m67 : Nat := certificateQuadGeo8R01NegZMask70
private noncomputable def m68 : Nat := certificateQuadGeo8R01NegZMask71
private noncomputable def m69 : Nat := certificateQuadGeo8R01NegZMask72
private noncomputable def m70 : Nat := certificateQuadGeo8R01NegZMask73
private noncomputable def m71 : Nat := certificateQuadGeo8R01NegZMask74
private noncomputable def m72 : Nat := certificateQuadGeo8R01NegZMask75
private noncomputable def m73 : Nat := certificateQuadGeo8R01NegZMask76
private noncomputable def m74 : Nat := certificateQuadGeo8R01NegZMask77
private noncomputable def m75 : Nat := certificateQuadGeo8R01NegZMask78
private noncomputable def m76 : Nat := certificateQuadGeo8R01NegZMask79
private noncomputable def m77 : Nat := certificateQuadGeo8R01NegZMask80
private noncomputable def m78 : Nat := certificateQuadGeo8R01NegZMask81
private noncomputable def m79 : Nat := certificateQuadGeo8R01NegZMask82
private noncomputable def m80 : Nat := certificateQuadGeo8R01NegZMask83
private noncomputable def m81 : Nat := certificateQuadGeo8R01NegZMask84
private noncomputable def m82 : Nat := certificateQuadGeo8R01NegZMask85
private noncomputable def m83 : Nat := certificateQuadGeo8R01NegZMask86
private noncomputable def m84 : Nat := certificateQuadGeo8R01NegZMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49215, 14, 100628, 48220, 10014, 26625, 157772, 48165, 69653, 107769, 34624, 48466, 260706,
    243473, 157821, 161234, 242096, 48507, 100675, 128486, 157940, 279567, 103074, 69791, 34669,
    52616, 64655, 27006, 108722, 315981, 69897, 107181, 49289, 466, 45791, 366, 43665, 10351,
    193355, 128505, 94333, 10354, 49269, 187419, 34588, 94946, 70030, 64590, 331610, 360370,
    70135, 11755, 27514, 42775, 317001, 360385, 287976, 43625, 287358, 266398, 49373, 27785,
    310144, 277837, 80474, 286031, 252758, 222541, 94825, 287362, 107055, 115674, 879, 11879,
    28530, 53939, 45281, 136405, 70866, 226551, 70648, 103503, 158007, 125773, 62101, 95266,
    108381, 160813, 35071, 35930, 49946, 112284, 150746, 161517, 123190, 11497, 12020, 80390,
    70618, 260839, 80518, 42653, 1144, 101644, 185747, 53964, 30693, 129524, 35831, 12328, 266468,
    81170, 46329, 2151, 61703, 11683, 79722, 38110, 112528, 150886, 63209, 286175, 80784, 211748,
    348637, 36226, 81196, 327151, 189284, 13703, 303948, 37943, 54306, 12922, 255525, 222817,
    2826, 12431, 82085, 71346, 163606, 163144, 268243, 205862, 205878, 187048, 13608, 286817,
    124650, 197595, 158451, 193559, 29590, 29612, 71276, 71665, 220777, 84359, 360402, 360416,
    316672, 82941, 315725, 127805, 209513, 103350, 198540, 360439, 163399, 223257, 346183, 116724,
    82291, 280989, 266927, 127515, 178090, 2718, 13805, 360453, 82260, 294013, 266495, 177008,
    266930, 359978, 167297, 284829, 147458, 103788, 73238, 330182, 280801, 284757, 360466, 212234,
    325776, 150084, 50689, 360481, 143297, 74394, 116908, 279365, 268683, 348523, 280130, 56322,
    83432, 84650, 282690, 40920, 127479, 129205, 281028, 112801, 255751, 66565, 164268, 175936,
    166340, 180661, 285747, 137329, 343700, 273143, 322791, 5470, 151762, 267881, 56405, 68735,
    4573, 31457, 117076, 239733, 17106, 250696, 4834, 4874, 55989, 170507, 164364, 3489, 83780,
    271629, 287469, 255952, 261439, 83810, 50271, 14583, 69087, 153379, 31660, 15873, 117847,
    190487, 178211, 45582, 293695, 110305, 261809, 123825, 291631, 250714, 137550, 220853, 325244,
    325301, 281081, 152946, 38543, 16179, 85441, 117912, 131404, 30539, 200698, 124793, 30582,
    103476, 55563, 330388, 273653, 240513, 178068, 360500, 36419, 286973, 273358, 217853, 40821,
    105392, 151636, 131707, 278110, 123735, 127599, 113166, 104998, 127325, 83409, 170064, 65447,
    242379, 83446, 335606, 262380, 285743, 110164, 360518, 286261, 247130, 229719, 50959, 61954,
    112830, 14484, 31408, 65608, 229595, 15513, 218053, 83675, 105720, 279934, 284909, 162316,
    189895, 50215, 193794, 136876, 334341, 143544, 360537, 98237, 249780, 96049, 273568, 325067,
    304945, 144384, 252959, 331332, 50317, 16143, 158861, 129506, 286282, 29229, 270991, 171120,
    63496, 285460, 303073, 153598, 330010, 187698, 230854, 74697, 287081, 360546, 172204, 291728,
    245173, 263636, 323531, 360562, 164878, 196917, 234305, 98978, 75081, 323649, 311346, 360578,
    231056, 114314, 7183, 231094, 344967, 167818, 313657, 75319, 183154, 58180, 41700, 360607,
    275138, 231241, 286736, 347885, 21115, 21147, 360611, 183263, 332476, 21178, 360635, 75507,
    21285, 286335, 67843, 109084, 108585, 283427, 287088, 283498, 283516, 287146, 88813, 255216,
    334394, 360650, 313835, 88875, 283618, 286367, 260584, 291106, 281197, 177670, 360663, 360687,
    112008, 58791, 360695, 154728, 275476, 224948, 22108, 154743, 336311, 328180, 37167, 328242,
    173179, 33186, 120011, 360716, 360727, 360738, 59134, 279938, 75810, 214969, 287338, 173253,
    110878]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [225101, 75939, 328314, 75984, 249884, 188889, 183925, 173305, 173322, 173344, 283772, 120256,
    227378, 330549, 106476, 247916, 360756, 360779, 360785, 360801, 360817, 198038, 360845,
    360855, 240049, 168761, 247460, 264339, 179214, 343564, 114520, 8468, 8501, 173747, 285170,
    168062, 103966, 76511, 76512, 283962, 238274, 247496, 90443, 360872, 360885, 307078, 360909,
    173929, 238403, 336519, 360925, 360928, 184278, 194945, 241774, 360951, 360975, 267535,
    360984, 238497, 361000, 286483, 336592, 90713, 211328, 361009, 361028, 215735, 215747, 361040,
    289577, 51753, 330588, 9304, 361066, 90883, 346522, 23803, 215868, 166639, 160110, 316974,
    361085, 60178, 361094, 23877, 215955, 333104, 53252, 225331, 225361, 330614, 246309, 333149,
    361104, 225414, 361120, 193110, 343832, 333165, 232327, 178898, 361148, 24155, 361155, 156387,
    174488, 264981, 329069, 281273, 310851, 211362, 257676, 276765, 329110, 361176, 361191,
    361204, 91638, 77418, 361229, 336861]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [47, 93902, 48130, 34409, 52559, 45167, 34341, 78849, 63124, 69627, 27048, 26812, 38796, 169421,
    100800, 383, 46044, 282298, 252731, 193319, 79157, 107094, 53441, 208112, 61677, 198428,
    286012, 37568, 94459, 27196, 249953, 205438, 44700, 259568, 34700, 197551, 247972, 287320,
    43875, 882, 44638, 94571, 701, 198434, 285676, 169445, 272319, 179245, 205406, 125609, 94848,
    268157, 49545, 94089, 26931, 193, 150781, 11836, 139296, 64169, 279589, 44787, 330282, 13747,
    67099, 1991, 269619, 42728, 261036, 189298, 95133, 1410, 128727, 124604, 70814, 1518, 28367,
    101101, 48901, 64908, 123524, 169223, 44754, 28557, 64929, 271390, 1950, 261146, 151405,
    286196, 81242, 14796, 252844, 226779, 12948, 197407, 163383, 285515, 82135, 65310, 116366,
    236611, 270143, 179476, 147696, 65070, 149377, 199725, 139039, 100976, 108363, 43893, 44603,
    268228, 39381, 1478, 287246, 1096, 279570, 163817, 108867, 268106, 79954, 95564, 199735,
    147431, 71122, 38220, 284808, 158994, 206342, 13718, 14803, 286947, 285692, 327251, 261539,
    71743, 249728, 101763, 68442, 317595, 240996, 164121, 104919, 14112, 143757, 131598, 72224,
    153124, 185939, 73266, 137093, 193716, 82550, 97764, 138797, 131838, 127296, 128910, 40847,
    42919, 194161, 140410, 262065, 198719, 83527, 101462, 105536, 126219, 170488, 143534, 144179,
    282576, 113393, 229771, 98180, 14575, 38460, 43280, 201455, 29184, 153555, 143689, 18167,
    136921, 62016, 131560, 159588, 31955, 280862, 74604, 51280, 286721, 330037, 74793, 99023,
    57998, 256733, 313640, 287108, 286338, 220939, 75930, 165251, 361233, 361263, 361270, 283916,
    328606, 329819, 283944, 287158]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26591, 78770, 34608, 9966, 10034, 179070, 52590, 165, 94191, 26794, 123101, 150542, 26687,
    211452, 39206, 108759, 28107, 287248, 271374, 272322, 53874, 290028, 101568, 63292, 158900,
    150821, 54066, 52889, 1823, 208829, 39922, 71560, 175868, 288106, 2633, 270001, 95788, 14096,
    268549, 268698, 152660, 179596, 200764, 282615, 285090, 263914, 270514, 22794]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 7, -8) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [9969, 78770, 10034, 26640, 78799, 157757, 26687, 179070, 157782, 52590, 123101, 165, 42561,
    114841, 26794, 157903, 268011, 161221, 211452, 272322, 28107, 169246, 2633, 95788, 104347,
    39206, 195828, 63292, 158900, 52889, 1823, 95508, 161362, 180457, 39922, 71560, 180615,
    282530, 124768, 200764, 282478, 281114, 263914, 270514, 242590, 128239, 121686]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 5, -8) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26591, 9966, 34608, 78799, 10034, 161806, 61612, 293745, 52590, 94191, 165, 199409, 35176,
    161221, 300404, 287248, 269596, 271374, 107110, 44024, 108759, 290028, 101568, 158908, 54066,
    299082, 288106, 38224, 95788, 14096, 278066, 152660, 30231, 301982, 241400, 179596, 200764,
    361280, 330070, 220695, 22794]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [26591, 78770, 157757, 78799, 252739, 52590, 293745, 26687, 94191, 199409, 161221, 26794, 39206,
    107110, 28107, 300404, 282478, 104420, 108759, 290028, 63292, 12007, 299082, 161362, 80801,
    71552, 288106, 95788, 180615, 152660, 179596, 281114, 21615, 361280, 215103, 22794, 121686]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 48130, 52541, 52559, 26640, 34367, 34341, 157757, 78799, 26687, 27048, 106976, 10216,
    45194, 38796, 100769, 42561, 26812, 69944, 94009, 252731, 61677, 100800, 26794, 79157, 94089,
    27736, 42844, 249953, 43721, 114841, 44638, 49545, 268011, 34573, 37568, 39206, 679, 44700,
    303863, 259568, 103098, 193, 169445, 303819, 272393, 129458, 261005, 26935, 161221, 94263,
    222493, 157903, 69930, 189118, 94571, 701, 150671, 100765, 104347, 242116, 11989, 299022,
    125534, 260688, 272322, 163817, 150781, 196142, 71004, 104540, 261036, 53791, 142174, 279589,
    28107, 161362, 11728, 180457, 1991, 220168, 108363, 43893, 268106, 208829, 286947, 189140,
    71681, 177033, 28928, 249728, 3969, 82135, 180615, 65310, 43060, 200302, 4104, 72244, 190059,
    65070, 55023, 105536, 126219, 84329, 66466, 35889, 1360, 189298, 199236, 95346, 279570,
    108867, 205701, 199767, 79954, 48615, 95564, 167010, 271390, 28440, 71122, 38210, 71552,
    151405, 286196, 44134, 198198, 71739, 12948, 201655, 36298, 101359, 160899, 304251, 212450,
    286685, 158723, 185939, 137093, 168617, 193716, 179476, 82546, 128910, 140410, 279640, 83527,
    16803, 212535, 84761, 137302, 31302, 272938, 50185, 30138, 261414, 117048, 249532, 316937,
    273464, 244342, 272951, 151920, 140912, 252901, 113393, 144219, 273518, 179596, 56217, 124768,
    163277, 18167, 136921, 143703, 181200, 273636, 282478, 131560, 16320, 361302, 74620, 361321,
    74793, 281114, 20875, 164888, 313586, 161074, 57998, 256733, 106265, 313638, 286338, 202830,
    270514, 361338, 110851, 361353, 317187, 75930, 361233, 275947, 283916, 109124, 59762, 23553,
    284093, 361365, 284105, 361384, 276272, 107722, 287158, 286773, 284173]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 1, -4) (1, 1, 0) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [9969, 78770, 45167, 123101, 78849, 195235, 52590, 38906, 235446, 282340, 43875, 45248, 49437,
    179070, 163068, 169421, 291500, 103168, 272319, 70826, 286837, 169246, 104919, 195828, 2288,
    61792, 123524, 169223, 95508, 277935, 197407, 101784, 113056, 95788, 153124, 180932, 42919,
    123411, 282676, 286850, 17552, 353974, 183388, 242590, 287643, 286464, 59980]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 3, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [93902, 9969, 78770, 10194, 10190, 78849, 112080, 260743, 45252, 163068, 123101, 94350, 179070,
    195235, 34453, 169421, 49437, 103168, 272319, 70826, 169246, 35350, 132769, 34434, 45171,
    291500, 195828, 28666, 150936, 1243, 277935, 201683, 212192, 96713, 73520, 40312, 115151,
    229728, 236916, 178234, 183388, 242590, 110991]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 1, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26591, 93902, 78770, 45167, 78849, 107110, 94191, 94350, 12005, 198428, 27196, 34434, 169421,
    169223, 28690, 195235, 136333, 287246, 330282, 101763, 197407, 163383, 311146, 153124, 286850,
    17552, 31876, 143736, 353974, 183388, 283833, 276806]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26591, 93902, 10194, 10190, 80, 27284, 317043, 45252, 94350, 208714, 169421, 49437, 195235,
    103168, 70826, 28690, 132769, 34434, 45171, 291500, 195828, 80504, 150936, 197407, 35350,
    153124, 278069, 280539, 286850, 17552, 48580, 143736, 183365, 183388, 283833]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [93902, 26591, 34409, 52559, 34341, 45167, 9966, 78799, 78849, 63124, 293763, 198428, 161806,
    148643, 26894, 161221, 26973, 293745, 199409, 208112, 44638, 94191, 128538, 205438, 27196,
    259216, 249953, 287320, 317039, 100869, 111540, 11235, 361405, 259568, 163738, 34820, 107110,
    330907, 361420, 48230, 285676, 44700, 53676, 115645, 101026, 94571, 150587, 220133, 317529,
    176942, 260688, 100765, 94781, 95342, 158908, 12007, 169223, 44754, 44780, 44002, 1518,
    101101, 11836, 299082, 28557, 199735, 2880, 108759, 28367, 286837, 35260, 282728, 300404,
    128797, 187685, 139296, 104420, 35889, 279570, 124604, 150781, 108800, 64908, 123524, 48615,
    95564, 161362, 28440, 95724, 166030, 68588, 200119, 288106, 330282, 13747, 252844, 285692,
    101763, 313161, 355308, 322715, 14016, 268321, 151464, 236611, 270143, 131035, 304873, 152660,
    67296, 229771, 304591, 132561, 131560, 12119, 294029, 261036, 39381, 287246, 163817, 271391,
    250192, 151405, 114976, 206338, 178820, 13718, 151081, 197407, 63347, 189740, 36281, 116322,
    317595, 13045, 222854, 82162, 240996, 104919, 143178, 153124, 73266, 83094, 152272, 101961,
    82550, 83291, 233757, 31504, 286850, 177978, 170480, 301982, 282576, 241400, 190446, 144218,
    179596, 209679, 66855, 241408, 55334, 330377, 153414, 83856, 131223, 361430, 187521, 97038,
    181580, 327322, 132457, 31729, 47088, 330356, 123872, 181734, 17552, 98341, 193644, 201455,
    153555, 171255, 233838, 281089, 136921, 84218, 149096, 31928, 361441, 283374, 327808, 361465,
    230928, 330037, 330477, 74793, 235570, 231454, 220939, 361481, 207359, 361280, 361500, 172824,
    154687, 172998, 257124, 37128, 58925, 227362, 264100, 343169, 203246, 154987, 316775, 361508,
    306780, 361355, 330538, 361233, 220691, 313949, 120349, 275947, 361528, 22794, 283833, 228768,
    163542, 174268, 328791, 328826, 280195, 328926, 102857, 225529, 121463, 289666, 287158,
    361540, 334795, 186350, 156648]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [48130, 301597, 157782, 100769, 101049, 61677, 69627, 193319, 193, 27048, 52590, 100, 10316,
    282290, 61612, 34700, 37568, 208797, 165, 205406, 383, 169445, 272381, 882, 320048, 108718,
    35176, 279869, 260819, 94848, 272319, 701, 235284, 269596, 38796, 79157, 81242, 62416, 287248,
    282478, 94089, 271374, 1478, 95133, 1410, 35103, 63293, 64931, 44787, 115698, 290849, 158994,
    1991, 71743, 68674, 116366, 72224, 185939, 179476, 143534, 113393, 151943, 43280, 62394,
    140496, 205760, 30407, 143689, 62016, 286721, 286338, 179705, 75930, 165251]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 7, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47, 252739, 26687, 193, 61677, 383, 157757, 100769, 45194, 37568, 114841, 69627, 94350, 317043,
    27048, 38796, 266369, 252731, 882, 68231, 79157, 169445, 94848, 272319, 26812, 272322, 701,
    63292, 81242, 49179, 1991, 94089, 26931, 282290, 64169, 49581, 142174, 70814, 108867, 44787,
    28275, 268065, 286196, 277912, 35498, 286947, 71743, 65002, 361567, 180615, 65310, 72224,
    185939, 179476, 144179, 252901, 113393, 273518, 190241, 43280, 286721, 318120, 286338, 21615,
    75930, 165251, 215103, 156036, 328812, 174301]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 5, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [157843, 80, 101049, 10048, 301597, 205406, 112116, 34700, 69886, 383, 69627, 108718, 100769,
    111507, 269596, 37570, 100, 114841, 10316, 317043, 193319, 12107, 35176, 282290, 272319,
    68231, 111319, 94848, 320048, 35155, 279869, 158275, 235284, 290849, 62416, 287248, 282478,
    44589, 312151, 44603, 35103, 63293, 208822, 64931, 268094, 128771, 109704, 68674, 72224,
    131686, 180873, 179476, 107393, 3329, 131068, 151921, 15607, 43280, 62394, 279422, 205760,
    261472, 144495, 312943, 210145, 89242, 258922, 332791, 324092, 306911, 328804, 62764, 361569]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 7, -8) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [157843, 239546, 80, 101049, 157757, 112116, 383, 252731, 100, 100769, 34434, 108718, 111507,
    269596, 38796, 317043, 266369, 35155, 361584, 114841, 61677, 158275, 68231, 79157, 315709,
    290849, 196006, 64872, 1193, 95417, 235284, 49179, 180615, 123174, 64169, 35103, 63293, 28690,
    64931, 54022, 44787, 361607, 109704, 82249, 84435, 180865, 130681, 151921, 143590, 144303,
    62416, 320686, 144495, 287248, 55579, 286721, 355985, 210145, 183689, 89242, 332791, 324092,
    349328, 215103, 156482, 361569, 114719, 9714]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 5, -8) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [93902, 26591, 34413, 34341, 34367, 80, 78799, 26687, 157757, 63124, 252739, 252731, 100769,
    61677, 26894, 107784, 161221, 79157, 169421, 34434, 94191, 94156, 266369, 114841, 125567,
    259216, 94350, 94840, 107110, 94571, 317043, 115645, 287320, 222449, 169445, 49545, 317039,
    361607, 208714, 100765, 12005, 169223, 268065, 142174, 28690, 44780, 44787, 46119, 27949,
    101101, 286837, 123524, 161362, 1243, 136333, 64169, 261036, 299082, 272422, 299022, 361619,
    206342, 353867, 49179, 67372, 109704, 180615, 65310, 43060, 304251, 66476, 80504, 136940,
    108867, 189540, 64908, 271390, 28275, 166030, 250049, 13747, 39958, 343926, 151081, 113038,
    249728, 101763, 197407, 237045, 82135, 199877, 35605, 151464, 104919, 137093, 294334, 170475,
    66855, 198758, 83856, 62451, 244144, 16050, 131560, 108363, 294029, 10937, 35498, 54125,
    198198, 159102, 101784, 36298, 101357, 317595, 361567, 180842, 311146, 72244, 140375, 168619,
    159219, 220546, 117657, 38413, 200547, 286850, 151920, 144179, 56056, 190241, 201374, 309049,
    261768, 144303, 212415, 62394, 361634, 123797, 361656, 361430, 29168, 334357, 270824, 302670,
    17552, 62517, 136921, 131466, 181200, 5634, 361677, 214226, 318120, 330037, 330477, 361685,
    278389, 231454, 361280, 88857, 361707, 172824, 361715, 361736, 192202, 89056, 257051, 361756,
    172980, 172998, 173016, 37128, 361774, 318419, 345378, 173138, 59104, 361504, 361787, 332791,
    324092, 330538, 215103, 275947, 227406, 173504, 283833, 361804, 23646, 361811, 23789, 361835,
    111024, 361850, 342358, 361858, 179796, 102857, 361873, 91206, 343661, 361901, 66075, 289666,
    42025, 361907, 265028, 361569, 114719, 186350]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47, 52559, 45167, 38796, 78849, 27048, 193, 208112, 249953, 259568, 26931, 44638, 303863,
    42561, 27196, 220133, 282290, 199409, 39206, 44700, 198428, 205438, 68231, 26812, 37568,
    100923, 111540, 260688, 53791, 95401, 286947, 1991, 201655, 94089, 272322, 189298, 279589,
    150773, 11836, 193872, 108883, 1950, 151405, 286196, 330282, 252844, 71743, 226779, 189740,
    322715, 2880, 200302, 240996, 14112, 83111, 244342, 85006, 144219, 201455, 31876, 31928,
    74793, 361930, 361353, 361948, 165251, 120349, 22794, 156036, 328812, 174301, 287158, 156648]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 3, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 48130, 93982, 27048, 249953, 127368, 10194, 26640, 94089, 303863, 42561, 193, 34573,
    272322, 125534, 39206, 310729, 196142, 150671, 45252, 26935, 69930, 53791, 28440, 26812,
    291500, 104347, 123174, 104540, 189298, 1991, 260688, 1360, 279570, 268106, 95401, 95564,
    151405, 286196, 286685, 272902, 190059, 280539, 144219, 132769, 31928, 143736, 361302, 219123,
    74793, 183365, 361967, 165251, 361233, 361971, 287158, 77276, 361989]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 1, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [93982, 52559, 45167, 239546, 100, 44638, 198428, 293763, 157843, 249953, 27196, 259568, 199409,
    298928, 35155, 220133, 101026, 176942, 111507, 100869, 44700, 53676, 68231, 208112, 34820,
    158275, 293745, 111540, 26973, 716, 95342, 2880, 260688, 310729, 123174, 49581, 28367, 35260,
    28440, 317529, 268094, 2003, 322715, 54412, 240996, 84433, 15107, 132561, 337405, 12119,
    108759, 39381, 28557, 48615, 284671, 95564, 1950, 71142, 128651, 151405, 71243, 330282,
    252844, 189740, 82162, 144218, 143590, 153414, 362003, 132414, 132457, 15975, 62416, 320686,
    201455, 149096, 143737, 74793, 361930, 355985, 183689, 203246, 89242, 306780, 361948, 8155,
    313949, 22794, 328791, 362019, 280195, 287158]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 3, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [126912, 48130, 93982, 239546, 100, 293763, 26640, 43594, 42561, 26973, 34573, 298928, 716,
    68231, 69930, 100923, 179220, 310729, 42931, 26812, 34874, 11023, 95004, 158275, 43788,
    123174, 1360, 193872, 84433, 12119, 108759, 49581, 205701, 45378, 35260, 95401, 284671, 44100,
    194048, 322715, 2269, 131674, 15107, 280539, 144219, 68765, 315118, 131205, 362003, 273693,
    271569, 181181, 35798, 143723, 149096, 194359, 50409, 74579, 143737, 361302, 20616, 219123,
    74793, 361930, 183365, 361948, 155059, 8155, 361971, 22794, 120655, 246250, 362033, 121537,
    284127]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [93902, 47, 285609, 48130, 34367, 26640, 78799, 100769, 107769, 48507, 100796, 69791, 39075,
    44575, 270381, 42521, 94346, 69930, 392, 161806, 243473, 180162, 48466, 34434, 108722, 45171,
    68248, 34573, 27244, 285628, 49269, 157821, 69871, 42561, 217525, 79211, 39370, 311432,
    272290, 280329, 247083, 129442, 210783, 291500, 310716, 48193, 53626, 280313, 280761, 236132,
    247972, 70372, 222298, 53772, 79768, 229291, 205568, 11639, 317043, 158166, 45252, 124532,
    39599, 49531, 46022, 45296, 315695, 310692, 300266, 115681, 49989, 27949, 279570, 272430,
    150924, 161362, 1243, 28530, 279589, 66476, 71093, 196142, 95401, 95564, 271390, 64668,
    104540, 35930, 80504, 80616, 28082, 42643, 46119, 28666, 12005, 11497, 193872, 208200, 158371,
    300357, 80373, 1831, 48615, 44808, 1754, 1360, 176001, 268234, 282177, 95503, 142174, 70519,
    52870, 1737, 286175, 70700, 79722, 196124, 206227, 1193, 38127, 150821, 200098, 178068,
    178768, 36194, 45470, 112983, 327153, 286947, 206443, 12914, 272738, 209075, 54488, 201154,
    136465, 266751, 286189, 54918, 247745, 272846, 72185, 206614, 81607, 52759, 74345, 311146,
    181312, 181657, 101977, 278113, 163461, 4118, 113166, 362061, 362065, 50887, 181432, 126217,
    152511, 130280, 84339, 116665, 170700, 228162, 190005, 64977, 272578, 335546, 280989, 111899,
    163981, 166030, 2591, 198352, 46329, 50433, 67362, 346248, 71276, 187084, 151081, 362086,
    201620, 223245, 294233, 360402, 280411, 12948, 169191, 178949, 186673, 169711, 36298, 229440,
    272495, 82085, 82135, 35350, 199877, 2897, 161929, 304251, 268325, 287800, 201683, 104919,
    346183, 35640, 136977, 54899, 243653, 167322, 235482, 35365, 140186, 13293, 81546, 209612,
    268576, 272902, 131622, 29896, 53038, 357157, 362105, 218247, 185939, 137093, 176106, 131738,
    280105, 190059, 178285, 212299, 290926, 362123, 151698, 181664, 83291, 117657, 320175, 268658,
    348066, 73409, 74394, 236661, 83409, 5413, 113175, 4220, 55029, 129207, 166033, 40279, 164581,
    101462, 40312, 73667, 278203, 66567, 212535, 4734, 4743, 201357, 96957, 280539, 153332,
    144179, 313024, 144219, 362131, 159532, 152804, 149968, 129506, 16179, 304997, 229103, 262243,
    220566, 132769, 249603, 30686, 262286, 243362, 74165, 136457, 46716, 321278, 200801, 81637,
    193950, 80966, 130296, 130101, 116079, 197465, 127056, 139077, 222740, 209053, 117958, 196511,
    272607, 310457, 180804, 286196, 71211, 123607, 222817, 201639, 108844, 316117, 97571, 29664,
    220168, 277937, 127795, 209515, 340946, 30908, 35591, 112365, 30914, 268314, 200261, 261217,
    13191, 326881, 228208, 81533, 31048, 71503, 117475, 262325, 73189, 340990, 152288, 82546,
    50689, 97770, 179088, 17904, 228382, 83356, 211959, 44264, 110157, 50175, 181376, 223403,
    335606, 226940, 362148, 255412, 244342, 362172, 17103, 201728, 338171, 168647, 30196, 176180,
    189893, 309031, 193794, 170507, 153358, 209656, 212607, 218097, 218124, 190463, 362176, 83769,
    273534, 229802, 266822, 17248, 15745, 18059, 270824, 39837, 85441, 311692, 351965, 362207,
    141061, 131536, 309253, 74265, 247988, 200302, 222655, 123638, 63747, 71461, 169962, 96631,
    151636, 258475, 84650, 74431, 126204, 187211, 193789, 151920, 140912, 137499, 137516, 31618,
    181734, 85834, 105187, 127677, 101511, 196250, 189944, 171284, 362217, 319552, 273793, 287022,
    362230, 362241, 230083, 305114, 362261, 362272, 362299, 362304, 212921, 362322, 362341,
    362360, 362382, 197765, 362385, 362411, 86138, 362426, 18438, 362437, 293049, 362453, 362469,
    362487, 147979]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [316233, 362496, 344294, 237282, 362515, 196812, 362536, 362546, 255034, 235756, 5784, 145042,
    362574, 362578, 282937, 305252, 148062, 362603, 362615, 362639, 64262, 362642, 362670, 32189,
    133511, 142477, 114034, 288648, 316276, 251253, 145564, 177620, 362675, 19594, 202201, 335963,
    312337, 213607, 362695, 362706, 287854, 316761, 118949, 224306, 362733, 74620, 362743, 283296,
    362753, 283354, 362768, 362799, 182876, 119024, 162442, 221269, 362804, 362828, 274902,
    362834, 248367, 296319, 219186, 251583, 75018, 362850, 196919, 311335, 362867, 352655, 274986,
    341746, 88150, 330200, 191727, 362881, 306247, 224705, 346310, 7086, 275009, 362899, 275035,
    362927, 362936, 106265, 343973, 296500, 199016, 235323, 154239, 362949, 191878, 346090,
    183358, 346975, 334277, 183365, 67906, 168714, 45675, 362962, 176389, 362990, 32946, 363007,
    363008, 258863, 245550, 363030, 363049, 361500, 360650, 363064, 275356, 363072, 281197,
    275401, 363089, 361967, 363106, 313870, 348211, 166142, 360727, 59104, 363122, 7968, 7999,
    363141, 363159, 108631, 110878, 225025, 361504, 38663, 363175, 363198, 33402, 192484, 363205,
    22569, 89620, 363221, 219383, 361255, 317320, 363246, 311885, 22739, 363258, 275947, 173536,
    363271, 285163, 45000, 363285, 324285, 184035, 363299, 167984, 168761, 215300, 283903, 215331,
    120655, 114495, 187964, 363318, 309989, 178639, 155485, 102750, 359832, 76554, 316498, 90383,
    59560, 238274, 363330, 128334, 329864, 363345, 276094, 241672, 363375, 77118, 77131, 77145,
    247562, 287158, 42025, 276727, 330104, 24337, 165946, 51802, 42050, 361191, 257720, 363384,
    44538, 363405, 187037, 77418, 77469, 174694, 60705, 363415, 363434, 174718, 361989, 114781,
    91698, 77563, 125075, 363454, 363456, 156700, 326216, 47846, 232682, 354361, 265245, 91942,
    279698, 100148, 227560, 276935, 276967, 228831, 232694, 228836, 330691, 134499, 24952, 277029,
    216571, 354152, 363475, 363497, 363513, 363532, 174918, 363541, 265374, 315963, 134587,
    282026, 252332, 277103, 321904, 363558, 228886, 363575, 363587, 284341, 242685, 246749,
    298279, 278975, 350081, 279000, 308351, 363600, 363621, 157158, 233064, 135299, 185431,
    289813, 363633, 363649, 34055, 363675, 280705, 93097, 363681, 346041, 335135, 363696, 280730,
    363726, 363743, 34247, 363746, 185563, 363768, 93683, 363790, 93735, 363800, 106888, 234954,
    353673, 220044, 122868, 363808, 363831, 359871, 317292, 26522, 281391, 129134, 205313, 26534,
    363840, 205333, 281397, 157705, 217452]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [14, 49215, 26659, 9969, 100630, 48165, 69653, 48220, 34341, 26687, 103098, 112080, 10190,
    157772, 66923, 252731, 260706, 27048, 161234, 10351, 106976, 193, 94387, 10194, 157757,
    239537, 10216, 127368, 26812, 26794, 27284, 100765, 94263, 11728, 260743, 94840, 193355,
    34588, 107808, 43665, 166005, 196038, 61677, 249953, 163068, 169445, 114841, 279567, 42775,
    279265, 157903, 272322, 100675, 128494, 103074, 222493, 27514, 272319, 125534, 39206, 70135,
    49437, 104347, 26935, 150781, 150936, 53791, 36226, 103503, 260839, 35069, 158007, 39381,
    150746, 95346, 70826, 28107, 168479, 161528, 226551, 299022, 70648, 206371, 272458, 143736,
    53964, 294013, 44601, 80082, 115786, 35889, 242852, 261028, 43916, 52863, 209412, 161509,
    28349, 163838, 108867, 80388, 70618, 12165, 44787, 205878, 68397, 268138, 28424, 187048,
    71122, 1991, 189140, 54306, 71681, 3922, 198198, 205951, 166818, 13045, 304002, 101394, 82260,
    72244, 278069, 96713, 168619, 278110, 101451, 31243, 152344, 128896, 83383, 65070, 4142,
    125289, 281028, 105536, 110164, 239733, 4758, 229728, 98086, 286231, 3489, 98180, 144238,
    171120, 72701, 117912, 14694, 136921, 5110, 273636, 103476, 50362, 5128, 178234, 167638,
    361302, 274794, 274844, 176219, 154550, 279938, 275760, 281207, 183925, 275869, 245869,
    343355, 342021, 103966, 187317, 280865, 363860, 225562, 281273, 211362, 359620, 340755,
    281293, 60720]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [93982, 69691, 45791, 45194, 679, 268011, 26625, 34624, 38796, 157940, 52616, 78995, 37568,
    208112, 78938, 100800, 34453, 70150, 136405, 94089, 111540, 260688, 49373, 701, 268106,
    169246, 261005, 97501, 82003, 195828, 268243, 11989, 11027, 71004, 129914, 44134, 3969, 4104,
    212450, 286685, 103788, 212192, 15042, 159205, 29922, 273037, 105465, 73520, 16803, 236916,
    56217, 132718, 29201, 181178, 281089, 206172, 56255, 55563, 363883, 332309, 183388, 33072,
    109124, 276690, 281438]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [267825, 114812, 11349, 157940, 34699, 222449, 78938, 34461, 100748, 34868, 111540, 11027,
    268106, 158275, 243973, 1983, 280898, 97501, 72909, 159205, 29922, 273037, 236916, 281056,
    74740, 363894, 263879]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [267825, 114812, 45791, 157940, 52616, 34699, 222449, 260688, 161221, 100748, 266398, 49373,
    136405, 11027, 268106, 28690, 211748, 286817, 39958, 286685, 103788, 29922, 74793]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [267825, 114812, 885, 222025, 11349, 34699, 222449, 100748, 34461, 161221, 49373, 136405, 11027,
    158275, 142800, 28690, 178090, 243973, 1983, 97501, 39958, 28905, 29922, 263879, 345145,
    108617]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [14, 49213, 267825, 26659, 9969, 37533, 48165, 93982, 69653, 93959, 112080, 103098, 78770,
    34381, 252731, 78938, 10146, 66923, 279567, 69691, 103074, 64489, 106976, 94840, 27048, 94387,
    34588, 34699, 157903, 38854, 94326, 279265, 70135, 11349, 193, 38796, 10216, 161234, 280291,
    127368, 10194, 123064, 260743, 280964, 193355, 114841, 49359, 157757, 39206, 69328, 128494,
    34461, 222449, 34868, 103502, 111546, 104347, 168452, 80388, 150936, 96257, 260839, 103288,
    260924, 80082, 115786, 97305, 35889, 128711, 28349, 150781, 28107, 70529, 28116, 168479,
    158275, 49946, 280360, 115714, 68397, 268138, 28424, 80810, 261130, 243973, 1983, 101319,
    189140, 72909, 163104, 28905, 205951, 101794, 101359, 13045, 163945, 96481, 128824, 95880,
    72244, 159205, 151681, 31243, 152344, 131823, 105465, 65070, 97865, 40270, 212060, 105536,
    73700, 209257, 351652, 109024, 236916, 152772, 98180, 256110, 164680, 153379, 274794, 274844,
    20652, 74740, 263667, 280564, 177670, 245869, 280585, 110957, 276100, 280865, 215561, 363905]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [34341, 114812, 48220, 26687, 78963, 157940, 35069, 11052, 71122, 36226, 249715, 177033, 96713,
    29922, 144102, 176219, 280954]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [69612, 44700, 11728, 39268, 53435, 272354, 222025, 277842, 78973, 147424, 71122, 158509,
    272458, 82020, 159102, 187425, 96713, 29922, 340916, 139440, 363924, 280863, 343157]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [34341, 100630, 114812, 48220, 26687, 78973, 161221, 222025, 95004, 35069, 11052, 885, 36226,
    13655, 39958, 178110, 280863, 346874]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69612, 114812, 43580, 78973, 222025, 95004, 147424, 36226, 13655, 39958, 72912, 140703, 340916,
    280863, 309755]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [26591, 14, 49215, 100630, 34341, 48165, 26625, 93982, 69653, 80, 48220, 26687, 157772, 252731,
    260706, 10354, 100765, 94009, 10194, 27284, 10216, 157757, 26812, 34624, 114841, 128494,
    49545, 94840, 885, 466, 42670, 150690, 716, 208714, 100748, 287362, 42775, 179220, 27785,
    166005, 196038, 169445, 100675, 287358, 52616, 161221, 222449, 49369, 95004, 136405, 96257,
    294013, 43916, 147409, 28690, 205878, 36226, 49179, 35523, 39958, 103788, 360466, 31243,
    363950, 48580, 103476, 103503, 150730, 35069, 294029, 158007, 80518, 158241, 108867, 12020,
    80388, 70618, 12165, 44780, 44787, 29310, 68397, 187048, 353867, 13805, 198198, 206474, 39973,
    197407, 67162, 101795, 2269, 304002, 35605, 64177, 72244, 217809, 83087, 217853, 168619,
    159219, 101451, 17104, 288359, 194284, 170475, 220185, 3489, 261768, 3552, 73954, 38543,
    158861, 363967, 69427, 316187, 105823, 30510, 171255, 212129, 363982, 124793, 201524, 153598,
    103885, 153072, 361302, 361677, 219123, 318120, 363992, 345145, 231454, 287146, 364005,
    283669, 283681, 364022, 183925, 330538, 360779, 240049, 257316, 321015, 364037, 364059, 77161,
    216258, 361219]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [111283, 26659, 10351, 34413, 249953, 193, 161234, 45791, 34699, 94191, 64043, 61677, 127368,
    272322, 10014, 39206, 222493, 27514, 94571, 104347, 53791, 268106, 168479, 50362, 55563,
    26935, 70769, 70826, 226551, 63209, 150936, 211748, 286817, 1991, 54306, 343926, 3939, 169668,
    223257, 229728, 136921, 206172, 273636, 167638, 143736, 279938, 324092, 265028]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [267825, 26659, 94387, 34699, 127368, 11349, 222025, 287320, 104347, 39206, 26935, 142800,
    111546, 34868, 53980, 1277, 199236, 150746, 158275, 28424, 150936, 13608, 178090, 1983, 52959,
    206371, 1991, 189140, 178110, 36460, 304735, 152344, 162327, 274844, 108617]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [111283, 100654, 10014, 34413, 45791, 127368, 242096, 63221, 239546, 491, 94571, 222493, 100917,
    107110, 123524, 157940, 68239, 288035, 158275, 53980, 70769, 150955, 125773, 61719, 64908,
    151010, 226551, 44100, 28275, 13608, 286817, 97501, 343926, 3939, 178110, 151464, 82291,
    237097, 83161, 162327, 84114, 136921, 35798, 63496, 5236, 167638, 143737, 88875, 332791,
    324092, 8155, 198038, 329110, 336861]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [111283, 34381, 280291, 100654, 10014, 108789, 34413, 78947, 34699, 150660, 63221, 93921, 11349,
    127368, 491, 26794, 100917, 64043, 53980, 125534, 107110, 95141, 150936, 178110, 347864,
    340681, 157940, 104347, 70769, 288035, 168479, 142800, 1991, 71680, 3922, 343926, 169668,
    101378, 167297, 193702, 137210, 162327, 84114, 206172, 200765, 50362, 108617, 99283, 364075,
    215189, 155300, 364090, 364099]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [26591, 93909, 315672, 26659, 26612, 100630, 80, 26625, 34381, 93982, 78947, 205599, 26687,
    27284, 64043, 106976, 128494, 26979, 34699, 127368, 94326, 491, 26794, 124481, 111546, 179220,
    217619, 28302, 211530, 161234, 233586, 34798, 94413, 885, 208714, 95295, 10194, 80212, 166005,
    38796, 280291, 196038, 108789, 10093, 42931, 222025, 37729, 150660, 63118, 287320, 222493,
    147202, 11349, 70161, 222449, 169445, 150936, 34868, 168452, 103288, 53980, 12281, 80107,
    28214, 1812, 161528, 28424, 177967, 35831, 294029, 43916, 1277, 52855, 39381, 37881, 35239,
    196101, 70840, 147409, 95141, 142800, 61816, 11259, 269919, 284671, 29310, 111363, 81157,
    96309, 253961, 1991, 101318, 228346, 201606, 3922, 168887, 116251, 39958, 178110, 327374,
    143864, 35718, 261700, 45585, 348156, 206172, 220871, 200765, 5120, 347864, 272083, 142826,
    95004, 108363, 268208, 42728, 11131, 97305, 158194, 35069, 12137, 158007, 44746, 290978,
    95239, 288035, 95372, 11838, 80388, 168479, 44752, 158129, 28690, 48953, 11513, 79802, 129905,
    105269, 272541, 205902, 255652, 330339, 130112, 180799, 5315, 288078, 205907, 82828, 3843,
    80773, 103581, 96257, 72814, 104824, 72855, 151411, 13655, 111418, 189140, 125803, 343926,
    72909, 185784, 197407, 163388, 187425, 4031, 101795, 52991, 29684, 223591, 101392, 169743,
    292436, 164134, 54474, 209521, 170190, 54526, 167343, 38396, 14973, 277873, 35383, 273002,
    195398, 162093, 84433, 83086, 84448, 177066, 340965, 130639, 278069, 143185, 168617, 95610,
    341106, 304403, 35706, 127101, 83200, 304735, 270148, 72384, 137210, 209270, 284909, 28651,
    36668, 15616, 331719, 162327, 101479, 152765, 171201, 166400, 15742, 144259, 206732, 3552,
    67324, 69427, 29201, 260624, 48580, 248609, 363982, 364116, 50362, 178405, 201524, 168945,
    85573, 153072, 340681, 250775, 364138, 273817, 18315, 364145, 364172, 132969, 305179, 311240,
    98550, 280863, 274844, 364179, 176228, 364199, 346874, 364214, 364233, 309755, 164834, 191646,
    245487, 202805, 108617, 364245, 280572, 222143, 264244, 165247, 275793, 313930, 285215,
    196369, 179871, 364264, 77161, 281433, 197449, 216254, 216258, 361219, 364283, 37353, 239078,
    364288]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [267825, 49213, 14, 48165, 48220, 252731, 93959, 34343, 157772, 43580, 466, 94387, 220395,
    42662, 94840, 125534, 69328, 26935, 161221, 104347, 39206, 103502, 261036, 136405, 150781,
    12165, 44787, 1983, 101451, 361302, 20652]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [267825, 69612, 49213, 43580, 100675, 37533, 69328, 94387, 78938, 93959, 298928, 10146, 103502,
    150781, 12165, 49946, 243973, 179337, 72209, 143228, 15143, 74740]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [14, 111283, 48220, 34343, 43580, 100654, 48894, 157772, 43564, 69821, 93921, 157757, 104178,
    10014, 69653, 34624, 199532, 42662, 68239, 94840, 70769, 10216, 114841, 100675, 112564,
    163897, 52616, 150730, 11674, 261036, 161517, 12165, 44787, 187049, 270063, 81036, 193984,
    344228, 49179, 71680, 261161, 101359, 35605, 194071, 132314, 137613, 363950, 96095, 112907,
    355392, 364304, 190729, 220644, 210134, 159873, 364005, 219357, 364322, 89560, 363860]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [267825, 111283, 66770, 127251, 9987, 48894, 68239, 43580, 45743, 34343, 93921, 78770, 69373,
    78973, 100675, 27391, 348, 38847, 30712, 132235, 124429, 11674, 125645, 63711, 163897, 12625,
    344228, 179337, 163841, 317615, 217817, 83199, 15143, 262002, 233757, 55903, 169288, 132314,
    15658, 83798, 301846, 311227, 220644, 177128, 231490, 159873, 364344]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [49215, 14, 34341, 78799, 34413, 63124, 157757, 80, 100, 100769, 111507, 43592, 293763, 242096,
    198428, 157843, 243473, 114841, 100796, 310430, 238, 37619, 111546, 34434, 161221, 68231,
    26894, 94191, 45171, 44611, 109198, 286012, 42844, 392, 38872, 107808, 69871, 44638, 157866,
    27196, 68248, 79043, 112116, 178762, 100765, 125567, 607, 27875, 364355, 327131, 646, 80122,
    287320, 107110, 94571, 317529, 361584, 107784, 298991, 112156, 317039, 94840, 279265, 308860,
    80246, 70270, 317043, 42670, 53723, 241191, 199628, 27736, 12107, 268094, 95459, 28082, 1523,
    129988, 108800, 1193, 205862, 196006, 38110, 64908, 123524, 44780, 150924, 28275, 39131,
    43918, 39659, 160795, 49581, 196124, 12007, 79944, 80373, 61719, 1243, 66476, 12119, 269894,
    70569, 151010, 36029, 69445, 12294, 97316, 28525, 10937, 286837, 71142, 12963, 109704, 103503,
    123174, 80082, 11131, 49905, 169223, 124520, 272430, 80798, 71531, 13684, 2003, 159033,
    198215, 331630, 101763, 12989, 355308, 12417, 217781, 272493, 82102, 158549, 116339, 103350,
    200272, 240996, 81419, 269618, 161529, 226551, 199767, 286817, 14748, 364369, 361619, 37943,
    285692, 67372, 228344, 54853, 13810, 201000, 343926, 362086, 198198, 158333, 63355, 316672,
    82041, 160838, 161882, 169250, 2880, 217800, 62231, 96477, 2269, 16406, 364388, 13829, 67162,
    177051, 299422, 272476, 71951, 82316, 261020, 299022, 353867, 194048, 299443, 186673, 237097,
    84435, 254948, 73291, 73299, 181661, 178266, 117604, 129198, 190354, 15107, 294334, 82550,
    112750, 244033, 317116, 303276, 15173, 72384, 147696, 343685, 304422, 268658, 170036, 152389,
    188337, 74431, 176147, 335606, 128942, 300136, 118052, 55029, 98016, 73692, 339690, 300650,
    262099, 118067, 5451, 55117, 310244, 130896, 313091, 16923, 15401, 50985, 127124, 164653,
    243958, 69044, 67046, 311637, 50192, 280512, 4743, 334855, 38413, 137459, 315100, 315028,
    364403, 337409, 229771, 362176, 113408, 138837, 153414, 56118, 98237, 83856, 109055, 179938,
    62416, 320686, 237195, 47104, 294672, 322382, 337405, 330356, 149343, 212116, 56217, 17552,
    84114, 152979, 30510, 311688, 143677, 97178, 30551, 38069, 223099, 63496, 267220, 247216,
    334613, 117354, 178949, 262316, 310751, 170749, 40777, 15018, 218228, 136797, 112726, 151638,
    159219, 130681, 329988, 212326, 113166, 316148, 258475, 364423, 123411, 50175, 97921, 82629,
    212042, 16760, 126217, 66812, 40327, 67246, 50959, 253930, 15367, 322791, 126246, 180721,
    15408, 295037, 315742, 46981, 304847, 284892, 102210, 364437, 189893, 41169, 218092, 105732,
    144218, 62358, 309215, 259413, 31660, 361656, 273568, 304945, 327322, 29168, 132561, 112844,
    240446, 334357, 302670, 181601, 41292, 69427, 193644, 316187, 67614, 124793, 315573, 334923,
    152079, 271424, 364453, 230854, 229153, 364464, 20616, 323441, 214226, 364481, 114280, 318120,
    20754, 330477, 74793, 364507, 199007, 287295, 219213, 164862, 87994, 343307, 364524, 323558,
    183000, 251586, 167760, 362881, 172407, 364542, 299662, 253231, 364550, 364569, 316370,
    251664, 364585, 38655, 187247, 315347, 75317, 183154, 75348, 51321, 346365, 296530, 187567,
    7326, 313707, 7345, 258809, 21178, 251779, 364604, 275223, 364617, 364628, 361930, 364645,
    259213, 41757, 334708, 207315, 364656, 363008, 361280, 364678, 255216, 364700, 162583, 259861,
    154648, 202962, 202976, 115301, 323889, 89044, 360663, 231554, 119763, 361756, 364705, 202999,
    364721, 257124, 326076, 334759, 346473, 154743, 183689, 364738, 192322, 89242, 364765]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [214838, 328252, 186147, 245693, 210227, 279938, 332764, 296868, 311848, 306780, 332791, 364332,
    324092, 8155, 364773, 22599, 364793, 364806, 313949, 316817, 313963, 275947, 283818, 22794,
    330091, 364827, 240049, 22860, 187943, 311900, 248777, 320339, 314083, 316494, 106549, 364846,
    8470, 173747, 120677, 283944, 173806, 364850, 339772, 90282, 90298, 307059, 215464, 316625,
    8610, 90340, 364874, 328653, 90443, 45016, 314162, 45693, 287406, 128338, 8808, 219440, 33427,
    173967, 162692, 364883, 280627, 336528, 215633, 195019, 77022, 215703, 342310, 51739, 364899,
    316840, 9064, 178883, 215735, 257492, 321057, 178653, 328826, 362019, 297429, 364926, 49049,
    361094, 174345, 204037, 307477, 364934, 121254, 193110, 91261, 333155, 184810, 60426, 99795,
    361901, 48414, 331445, 324486, 9491, 121567, 310851, 364950, 361907, 232488, 317019, 179876,
    47807, 9714, 204284, 60657, 156593, 314397, 184971, 184984, 259565, 174692, 156648, 9905,
    333307]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [26591, 93902, 48216, 9966, 100628, 108718, 52559, 10014, 10048, 48165, 260706, 157821, 196415,
    142050, 64655, 157940, 94156, 260688, 199409, 208112, 10351, 27006, 68283, 205599, 94333,
    249489, 259568, 287358, 34820, 317001, 48501, 44002, 249953, 150587, 361420, 42775, 100869,
    361405, 334906, 111319, 315709, 53676, 35155, 108317, 115645, 27514, 235284, 163738, 189231,
    287976, 293745, 34588, 27724, 150781, 28367, 150886, 80390, 108381, 64931, 11235, 35103,
    80237, 35260, 208822, 95564, 266603, 71665, 45238, 95342, 266468, 101101, 178820, 68588,
    313161, 268325, 142065, 35904, 39381, 45281, 63293, 158908, 288035, 125773, 62101, 158275,
    95417, 28557, 54022, 348637, 36226, 282728, 330282, 81921, 250274, 151081, 300400, 197407,
    28957, 322715, 317595, 128797, 222854, 315725, 82162, 241325, 273336, 143178, 181349, 212234,
    127569, 273070, 301982, 144384, 143737, 104420, 267663, 294029, 261036, 80518, 150856, 284670,
    101736, 151405, 124642, 166030, 200119, 54259, 81252, 288106, 13747, 39958, 255525, 189740,
    236513, 82135, 187685, 199859, 52993, 151464, 268595, 97681, 270143, 180865, 178139, 131707,
    153167, 236793, 312961, 127286, 241233, 164557, 228382, 131035, 151921, 36616, 15607, 4851,
    190421, 218124, 15658, 14583, 143590, 364967, 15873, 190487, 117143, 334600, 144344, 325067,
    171053, 175984, 30367, 31729, 47088, 62465, 325301, 181734, 218159, 311664, 158861, 223470,
    161618, 31876, 171255, 85441, 136921, 16235, 149096, 98425, 198263, 182925, 331126, 310978,
    323531, 283516, 235570, 58380, 364976, 361481, 287146, 313816, 88875, 210145, 326783, 37128,
    58966, 318419, 203160, 316775, 188889, 330538, 177167, 363221, 215103, 220691, 360785, 227406,
    361528, 235066, 365005, 184057, 365008, 314207, 365032, 215761, 328753, 330588, 335060, 9304,
    102857, 246309, 184695, 186638, 121292, 207715, 225503, 346608, 297653, 287158, 193274,
    361573, 276765, 365050, 334795]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [161234, 26625, 35176, 78849, 208511, 269596, 49269, 44589, 69886, 383, 58, 45167, 34624, 48466,
    301597, 103027, 69653, 52616, 79021, 287362, 157782, 80474, 101049, 312787, 303806, 128486,
    48230, 27793, 290849, 101026, 310716, 161362, 320048, 220133, 123825, 312943, 285441, 34700,
    281606, 64794, 124604, 1518, 44754, 199735, 286031, 128771, 46329, 68674, 143165, 72224,
    83094, 152272, 107393, 3329, 170488, 144167, 179573, 43280, 123803, 310303, 226529, 132718,
    294369, 282478, 330837, 275342, 124205, 361504, 228768, 24155, 249259, 329110, 336861]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [161234, 252731, 26625, 35176, 157772, 49269, 69886, 239546, 69653, 34624, 100675, 45167,
    301597, 48466, 104061, 287362, 298928, 101026, 360385, 52616, 64156, 161362, 128486, 10468,
    285676, 320048, 64169, 158007, 28440, 70648, 220133, 169910, 36298, 64872, 61703, 124604,
    1518, 44754, 28690, 48615, 44787, 365062, 46329, 13848, 152272, 17106, 170480, 143544, 131223,
    132414, 123825, 291631, 132718, 285441, 117338, 355985, 231454, 188851, 361504, 51550, 75939,
    349328, 228768, 316656, 24155, 174488, 329110, 336861]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [111283, 269596, 193319, 34624, 35176, 64156, 58, 69728, 157782, 34521, 63599, 69653, 79021,
    123101, 312787, 44589, 103025, 217612, 208511, 69668, 69886, 179220, 303868, 70371, 290849,
    45167, 101049, 27793, 303806, 70108, 310716, 293858, 220133, 301597, 104061, 10468, 13035,
    123825, 312943, 285441, 26856, 303055, 35015, 124604, 1518, 70835, 28108, 44754, 28690,
    320048, 53731, 128771, 54303, 151331, 71366, 2974, 130639, 186406, 50656, 107393, 3329,
    161010, 179573, 123803, 131281, 226529, 97062, 131384, 123457, 316467, 155288, 316656, 9771,
    166738]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [46, 241170, 93982, 69728, 64156, 69886, 157772, 34624, 66923, 103025, 52616, 58, 27215, 287362,
    34521, 104061, 298928, 239546, 70371, 128486, 10468, 27793, 303806, 179220, 94061, 303827,
    70108, 124605, 36298, 13035, 71366, 94114, 26856, 312787, 112284, 64872, 1455, 129951, 45378,
    95266, 28690, 300240, 52971, 169910, 126063, 365086, 316117, 308969, 270898, 101371, 2974,
    131666, 50656, 239684, 107393, 304751, 152352, 3329, 161010, 179573, 191541, 330845, 182956,
    231454, 316467, 89806, 289577, 316656, 9771, 166738]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [26591, 93902, 48220, 100628, 100654, 26625, 10014, 93982, 157772, 48165, 241170, 239546, 34624,
    64156, 64655, 43625, 157940, 10468, 175724, 100675, 27006, 26973, 298928, 52616, 64590,
    249489, 27785, 27215, 27514, 42775, 53676, 287362, 317001, 199456, 179220, 40568, 287358,
    365062, 228043, 34588, 150886, 80388, 300240, 129951, 108381, 28690, 44787, 64758, 95004,
    62101, 266468, 35260, 158275, 70618, 294029, 64872, 136940, 266495, 286167, 266603, 46329,
    169910, 126063, 272746, 107317, 360402, 36298, 199863, 359978, 127805, 136333, 12137, 42653,
    150821, 125773, 45378, 95266, 284671, 250612, 36226, 166030, 250049, 13718, 222612, 39958,
    151081, 101332, 249728, 197407, 82162, 151464, 50559, 104919, 346183, 180842, 127286, 159239,
    131108, 261439, 15873, 255969, 123810, 84051, 143737, 261036, 44746, 12328, 36217, 195663,
    288106, 49179, 35516, 365086, 101371, 163399, 115996, 212450, 268595, 103788, 131666, 152273,
    280105, 277992, 212511, 117657, 152352, 131014, 280539, 3349, 170475, 169290, 193794, 235555,
    56056, 360537, 364967, 62388, 123803, 362003, 132414, 229854, 96049, 331332, 123892, 270991,
    302553, 85441, 170593, 143723, 149096, 74579, 87823, 361677, 365090, 87884, 365114, 365131,
    47393, 231454, 183425, 207359, 287146, 313816, 186117, 361715, 345287, 37128, 365136, 22151,
    318419, 126746, 346412, 360716, 296821, 360738, 106408, 361504, 51550, 177167, 215103, 309892,
    360785, 365162, 22824, 184057, 361804, 215747, 289577, 330588, 335060, 365172, 361085, 246250,
    23857, 156251, 365193, 361858, 102857, 184695, 184713, 184741, 365215, 178723, 342499, 289666,
    121537, 361569, 329110, 365226, 334795, 336861]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [26687, 9966, 108718, 252731, 69653, 10351, 260706, 157821, 161234, 259568, 94333, 249953,
    208112, 266369, 235284, 35155, 189231, 101026, 48466, 34820, 108317, 115645, 128486, 199409,
    100869, 161362, 48501, 260688, 94156, 70093, 28367, 71665, 293745, 279880, 112284, 61703,
    95342, 101101, 95417, 286031, 287976, 116221, 330282, 255525, 71346, 17104, 83810, 144384,
    325244, 104420, 45238, 80518, 28557, 95564, 54022, 271390, 151405, 13747, 189740, 68442,
    71343, 2151, 322715, 2202, 241325, 131707, 144303, 361634, 190487, 131223, 144344, 123825,
    291631, 84006, 223470, 136921, 131560, 331126, 310978, 360562, 283516, 88875, 316775, 349328,
    360779, 9304, 225503, 24155, 174488, 276765, 365245, 77418]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [66305, 111283, 26687, 252731, 69653, 260706, 93921, 107771, 107008, 94156, 100748, 70093,
    266369, 128486, 491, 34874, 169445, 279880, 45762, 94061, 79614, 100923, 27949, 161362,
    107885, 70769, 61703, 158241, 17104, 112284, 45238, 80518, 199748, 108867, 101101, 12165,
    271390, 28424, 330282, 71276, 167297, 311146, 131707, 17932, 284863, 144187, 83810, 305052,
    361634, 132420, 303200, 170572, 136921, 131466, 101511, 5634, 131560, 159574, 112856, 365250,
    88875, 58606, 257051, 365264, 313870, 59104, 173444, 360779, 90713, 365287, 234450, 9304,
    365245, 77418, 185010]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [46, 9966, 108718, 104061, 10048, 34521, 69728, 199409, 259568, 249953, 94114, 10351, 272374,
    107008, 94333, 235284, 312787, 208112, 104295, 108317, 205599, 157821, 128486, 94061, 103025,
    34874, 293745, 48501, 115758, 28424, 223542, 270898, 71366, 26856, 303827, 150707, 158900,
    310436, 158241, 80237, 45394, 151405, 206330, 330282, 71665, 54129, 255525, 200175, 189740,
    316117, 71343, 322715, 241325, 2974, 256087, 16527, 131706, 15638, 98341, 223470, 98425,
    191541, 330845, 182956, 58380, 88875, 316775, 188889, 360779, 9304, 365245, 365048, 166738]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46, 111283, 26687, 34521, 259568, 66905, 78947, 93921, 26856, 272374, 69728, 107008, 100748,
    303827, 64527, 279880, 104295, 168479, 166014, 108789, 94118, 491, 115758, 95417, 94061,
    39306, 320573, 39517, 150707, 61703, 71366, 293745, 70769, 288035, 300283, 28557, 28424,
    189740, 316117, 311146, 131706, 304343, 316572, 152842, 131536, 131561, 98425, 365250, 364976,
    316775, 365300, 8333, 173444, 365326, 365287, 234450, 9304, 166738]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 26591, 111283, 48216, 9966, 108718, 100628, 10048, 48165, 58, 34521, 94061, 104061, 175724,
    34673, 69886, 38909, 312795, 239546, 157782, 42759, 10468, 115408, 199409, 64156, 157821,
    315981, 103025, 27306, 94333, 259568, 205599, 249953, 108317, 44589, 258405, 161822, 27410,
    317001, 70371, 10351, 27514, 70108, 157923, 303806, 315709, 179220, 150492, 208511, 27793,
    64616, 40568, 300300, 94114, 26856, 69728, 158908, 80237, 142065, 64872, 310436, 28690,
    322715, 82162, 67418, 71366, 294029, 150707, 268242, 107065, 95342, 35103, 68502, 1455, 63293,
    70835, 28108, 125773, 150886, 62101, 111844, 35260, 44752, 284671, 95564, 64931, 282490,
    81157, 163974, 166030, 206330, 13718, 54303, 126063, 250274, 189740, 316117, 294251, 71343,
    82957, 13035, 241325, 137329, 125983, 301982, 179573, 137664, 35015, 104420, 267663, 64794,
    300357, 44746, 44660, 209420, 129982, 35073, 150856, 70505, 288035, 300283, 45378, 140326,
    28557, 208822, 11523, 128651, 36226, 250049, 288106, 168904, 39958, 54129, 255525, 261177,
    55645, 2131, 82962, 270898, 82135, 199863, 151331, 294466, 315725, 329634, 2974, 131666,
    130639, 180873, 212234, 50656, 312961, 82542, 50717, 107393, 31221, 105566, 107222, 167488,
    68719, 66817, 144063, 149964, 147483, 159374, 270400, 41089, 65610, 15526, 35735, 3329,
    132140, 144159, 131108, 4851, 190421, 161010, 167237, 14583, 31605, 96065, 223470, 161618,
    131384, 3606, 123457, 149096, 153605, 98386, 143737, 335002, 313657, 332431, 313693, 364976,
    362990, 365335, 316775, 316789, 316467, 235066, 33486, 121071, 246140, 284105, 114593, 276415,
    9181, 316656, 335060, 9304, 9771, 166738]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [93902, 52559, 34609, 10014, 78819, 196415, 123101, 260688, 63599, 27006, 69668, 208112, 101049,
    157940, 268325, 285441, 301597, 42775, 303055, 53833, 45238, 270045, 35969, 150781, 115939,
    266603, 28829, 81953, 317595, 103649, 270143, 181349, 96726, 236793, 164557, 309139, 206173,
    235574, 88875, 360785, 335047]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [93902, 9987, 157772, 10014, 241170, 63599, 260688, 93982, 27006, 208112, 157940, 64043, 42775,
    104295, 95130, 268325, 312943, 45238, 39381, 270045, 124605, 80390, 158275, 266603, 28829,
    169910, 2785, 12432, 317595, 181349, 164557, 231454, 88875, 59207, 360785, 89806, 311931]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [93902, 9987, 34609, 52559, 78819, 187503, 63599, 69668, 27006, 64043, 61612, 150511, 93982,
    104295, 229277, 45238, 95130, 285441, 303055, 303827, 34883, 270045, 124605, 35969, 150773,
    71102, 115939, 189540, 68520, 199740, 28829, 300580, 81953, 2793, 104883, 317595, 14888,
    186701, 272784, 300635, 181349, 164557, 206173, 278262, 88875, 297003, 302211, 315411]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [43536, 9987, 78819, 93921, 10014, 157772, 93982, 187503, 193319, 63599, 61612, 69668, 107008,
    52616, 64043, 195806, 157940, 267994, 303827, 229277, 95130, 158271, 28829, 14888, 39306,
    104295, 158389, 124605, 150773, 71102, 68520, 158275, 28597, 169910, 2793, 104883, 169704,
    313011, 63473, 206173, 312943, 67790, 254207, 59207, 297003, 302211, 311931]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 111283, 114812, 9966, 93921, 100654, 100628, 157772, 10014, 93982, 34521, 42529, 329,
    66923, 104061, 34624, 107008, 94061, 409, 26744, 239546, 64156, 34673, 64043, 10468, 26856,
    94825, 107181, 259568, 107832, 52616, 10351, 40568, 267994, 100748, 103025, 104295, 70150,
    272374, 249953, 108317, 69728, 37659, 272298, 303880, 179220, 293980, 69379, 94118, 157940,
    27110, 195806, 199532, 491, 176831, 27514, 70108, 166014, 34588, 253589, 39306, 80356, 266495,
    293745, 64527, 303827, 150856, 158908, 168479, 1757, 115758, 39517, 294029, 95130, 129951,
    310436, 158275, 80145, 211769, 169704, 71366, 44746, 44660, 300283, 199740, 72848, 250049,
    13718, 169910, 126063, 72873, 200175, 107317, 270898, 2896, 176949, 95809, 178792, 125983,
    117022, 41089, 65610, 3349, 152842, 16296, 161493, 150707, 35904, 70769, 42643, 28371, 288035,
    199748, 45378, 95417, 28557, 158291, 284671, 54022, 11523, 205878, 223542, 81157, 49179,
    35518, 161538, 272746, 189740, 316117, 2785, 55635, 2131, 2970, 163399, 40087, 304310, 256087,
    152273, 147665, 131706, 50656, 239684, 164557, 304751, 149175, 97847, 304331, 16680, 112792,
    294343, 96923, 304793, 259277, 287224, 55081, 68719, 147483, 310489, 67266, 212742, 15526,
    164306, 200547, 316572, 169288, 131108, 161010, 179573, 167237, 14579, 63473, 152972, 117912,
    3606, 305013, 312943, 131478, 170593, 149096, 84305, 143737, 365348, 119235, 88192, 313628,
    306273, 365369, 313640, 45637, 313693, 364976, 287146, 316775, 43451, 285108, 313916, 316467,
    302211, 225231, 365387, 284051, 195785, 169027, 121071, 246140, 284103, 41976, 9165, 365287,
    9304, 311931, 365400, 91002, 47778, 287650, 9771, 365048]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [93902, 26591, 9987, 108718, 10048, 42775, 27006, 27215, 80388, 157821, 94333, 100675, 175724,
    150886, 44787, 161378, 267663, 136940, 36226, 163974, 166030, 322715, 268595, 280539, 190421,
    98341, 85441, 131561, 313816, 306807, 173469, 360071]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [93902, 26591, 78947, 52703, 26625, 94437, 287362, 108789, 27215, 228043, 175724, 66956, 161378,
    37729, 1403, 44787, 131536, 100675, 108722, 320573, 12137, 158389, 163897, 166030, 101159,
    311146, 268595, 309140, 190421, 85441, 111621, 131561, 313816, 173444, 173469]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [43536, 9987, 108718, 61612, 10048, 161378, 63599, 46043, 220375, 312821, 27410, 108785, 66956,
    189133, 187503, 175724, 37729, 303806, 320573, 1403, 266468, 158271, 39958, 158389, 49633,
    150886, 62101, 123233, 28597, 36217, 166030, 50433, 28829, 308990, 268595, 107222, 170421,
    61954, 313109, 190421, 85441, 317146, 316353, 119293, 254207, 173469, 360071]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [26591, 43536, 9987, 78947, 52703, 10048, 49217, 293782, 189133, 108789, 61612, 27215, 187503,
    161378, 100692, 175724, 37729, 303806, 66956, 1403, 158271, 101159, 131536, 100675, 108722,
    320573, 158389, 95627, 163897, 70618, 223570, 308990, 53038, 212193, 250421, 66585, 4689,
    229729, 30216, 166075, 47454, 254207, 173469]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [26591, 46, 111283, 315672, 100654, 93921, 10014, 34624, 43592, 34669, 238, 111546, 104178,
    48894, 285628, 106968, 491, 27211, 69897, 196415, 242096, 111507, 160723, 100675, 108722,
    45171, 100748, 128505, 270381, 94413, 112116, 198428, 366, 107008, 233556, 10522, 311048,
    259178, 69347, 210750, 303811, 52747, 280761, 111296, 115579, 279869, 320573, 311032, 221957,
    311432, 115741, 11177, 211530, 199537, 11334, 885, 258405, 222251, 104558, 109415, 112250,
    287362, 150407, 108789, 63221, 53696, 268059, 108817, 285662, 279845, 112564, 95004, 288035,
    158275, 70618, 160813, 286175, 95459, 310436, 42653, 1812, 168479, 28557, 284671, 28424,
    66466, 53939, 64758, 12281, 39517, 39131, 12137, 125645, 95627, 158241, 79944, 80388, 208185,
    268228, 158194, 49606, 12020, 71003, 48953, 54022, 70769, 188384, 28478, 268208, 300363, 1110,
    129951, 63703, 61816, 272430, 11131, 1277, 161517, 205826, 29310, 70648, 189540, 270063,
    260208, 116615, 299166, 316108, 116089, 223123, 130112, 12710, 114934, 2488, 200071, 108927,
    178949, 187425, 101795, 222835, 331632, 270898, 50518, 210978, 304243, 81411, 208938, 365408,
    365436, 73735, 50959, 190190, 65608, 113318, 151865, 170961, 280539, 5592, 164360, 36632,
    152724, 309168, 101124, 220411, 193931, 255652, 40601, 116626, 149120, 147275, 67084, 209053,
    12779, 180462, 178068, 177008, 81157, 161846, 311114, 361619, 13684, 101159, 13718, 211777,
    49179, 303950, 222612, 71680, 39958, 343926, 272746, 300404, 261161, 223570, 197608, 71806,
    197407, 163388, 48970, 272476, 109704, 113056, 163121, 127795, 343385, 2269, 201132, 261208,
    200261, 151464, 360439, 178013, 16434, 142233, 54936, 181293, 322587, 125824, 304083, 152212,
    209219, 311146, 29900, 223340, 73238, 14367, 131666, 167429, 131706, 282545, 190085, 178285,
    365442, 250356, 5451, 4368, 340083, 285747, 291038, 15408, 50966, 55140, 73821, 212742,
    127126, 4546, 309098, 66585, 171188, 51030, 163232, 35735, 69046, 117076, 209270, 365464,
    115151, 351652, 304343, 96953, 144119, 300657, 188539, 131108, 161010, 132235, 56056, 15658,
    171201, 320111, 229802, 189907, 365482, 159532, 152842, 261768, 211054, 294962, 273620, 84114,
    69427, 139185, 220871, 131536, 5236, 295023, 249603, 97215, 243362, 80966, 337168, 208993,
    12684, 1918, 97465, 96257, 30818, 286196, 45325, 211769, 97501, 101318, 67362, 344099, 228346,
    308944, 201620, 294208, 97539, 288171, 49692, 316117, 166245, 279608, 2170, 62246, 223606,
    200272, 54526, 130009, 13191, 142948, 167343, 206512, 292319, 14180, 110045, 139048, 66529,
    158648, 304078, 56295, 164254, 209612, 200373, 130532, 195398, 96661, 217809, 346746, 365501,
    84462, 256087, 188453, 151636, 277974, 159219, 233728, 178266, 228361, 190351, 229902, 84545,
    83200, 85642, 212299, 299271, 304735, 15160, 153198, 233757, 360481, 15309, 229526, 322791,
    201258, 46972, 30089, 170881, 112830, 365509, 206653, 240725, 55906, 4804, 295044, 344175,
    190225, 209679, 30273, 113408, 14579, 31611, 187505, 281085, 17552, 30460, 302553, 357852,
    131444, 363982, 132769, 5128, 278244, 124946, 1892, 62135, 199822, 29462, 180587, 258437,
    200175, 159196, 177066, 152273, 147665, 97747, 137197, 137210, 247130, 16923, 5470, 65565,
    189893, 67324, 40482, 18155, 171255, 35798, 168683, 152121, 365520, 317876, 171286, 212809,
    137698, 190631, 273790, 365540, 365553, 355392, 273817, 262470, 309294, 364304, 311227,
    362385, 341224, 330302, 18440, 365568, 311232, 98550, 365594, 237485, 312283, 285770, 145162,
    365604, 295503, 182151]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [365624, 365640, 365661, 365666, 230426, 359369, 293089, 365687, 209751, 305390, 313316, 365702,
    365714, 256284, 254028, 191101, 337465, 365743, 365745, 63842, 6378, 213531, 110503, 295740,
    19415, 310675, 360328, 305524, 209893, 137954, 334674, 87097, 209918, 213607, 305606, 32261,
    206985, 305622, 358088, 213869, 57557, 365775, 365785, 20230, 219035, 41513, 365801, 20258,
    98854, 365811, 171930, 365838, 365855, 365857, 365878, 355006, 230845, 191480, 311764, 87655,
    224260, 365889, 224272, 68879, 311790, 287581, 20507, 191900, 178462, 365911, 278340, 177101,
    37071, 21198, 21241, 251779, 286307, 7499, 355065, 365934, 245465, 306399, 365936, 335321,
    67887, 365955, 281164, 365983, 88674, 287705, 362982, 210102, 365995, 287146, 108617, 315386,
    363030, 180065, 58606, 231490, 51438, 313854, 207381, 172802, 366002, 154648, 159873, 366020,
    333996, 306678, 316775, 106408, 7946, 259915, 7960, 7999, 159947, 89520, 114443, 335033,
    365300, 51564, 22467, 364022, 120224, 183903, 366043, 8155, 155100, 183927, 8204, 366060,
    108139, 366073, 245753, 106451, 364806, 99283, 366083, 179188, 361263, 109114, 128147, 195643,
    173444, 331508, 173503, 339134, 366110, 360801, 366121, 306925, 363271, 364827, 365005,
    366136, 249134, 257311, 366147, 365326, 366160, 306952, 311900, 366177, 366194, 280598,
    358670, 162694, 238430, 8891, 366211, 360928, 155678, 335193, 276214, 345443, 23495, 307163,
    366233, 366254, 307194, 203520, 307200, 76911, 343607, 366258, 155879, 343291, 366276, 220298,
    192926, 343748, 264581, 160041, 41976, 174109, 60001, 366289, 314187, 366318, 366320, 314225,
    9165, 366342, 60084, 203651, 366364, 366381, 366389, 198139, 215828, 307383, 366403, 234515,
    264814, 260462, 77073, 77118, 363860, 366419, 121537, 364950, 179871, 284127, 340322, 361569,
    204224, 47807, 366438, 45046, 366454, 366479, 103974, 361540, 24485, 91592, 366484, 100043,
    156629, 318841, 134124, 51811, 146294, 366499, 100076, 366527, 125399, 134221, 286565, 238580,
    188005, 366530, 366550, 280015, 366563, 287176, 281984, 232694, 225816, 324602, 92107, 342839,
    366577, 141610, 366598, 286600, 366612, 252467, 366626, 366643, 366665, 221917, 240315,
    162877, 366686, 366698, 366710, 141631, 277269, 314648, 366735, 135155, 366739, 78521, 366756,
    366769, 277339, 216962, 366791, 366800, 316895, 308320, 366824, 290705, 185429, 366833,
    366851, 233112, 366868, 366890, 366900, 321944, 366916, 366939, 93095, 25867, 366954, 366969,
    363696, 162964, 366991]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [93902, 49215, 14, 34343, 100628, 63124, 80, 26687, 100, 26625, 34413, 93982, 157757, 239546,
    293763, 79043, 34588, 26744, 78947, 94437, 329, 157772, 94061, 100769, 52616, 68239, 40568,
    27785, 70372, 44611, 107055, 150643, 70093, 228043, 34573, 317043, 169445, 107110, 94840,
    150660, 160743, 179220, 34434, 317039, 114841, 157940, 199456, 112152, 27949, 129988, 29664,
    35069, 261020, 136608, 199767, 44787, 101763, 36298, 101378, 104919, 38413, 364403, 98170,
    363967, 111621, 38069, 12119, 196006, 261036, 43916, 150955, 38110, 12005, 80373, 45378,
    193872, 161529, 63308, 108381, 28690, 38127, 44100, 1243, 36194, 127515, 12788, 166030,
    200939, 272611, 71276, 125248, 101332, 359978, 163399, 82316, 180842, 162093, 317830, 84433,
    235016, 280105, 72384, 15582, 201728, 3349, 169290, 193794, 218092, 35754, 229616, 181734,
    41278, 38543, 129506, 286282, 193644, 363950, 5011, 30510, 72673, 63496, 362207, 168945,
    152079, 38572, 223525, 361930, 255216, 291878, 245557, 366996, 367018, 8040, 364322, 231859,
    215103, 341928, 275947, 361804, 365287, 289577, 234450, 367033, 314288, 367044, 314308,
    334795, 174692, 363415]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, -4) (1, 1, 0)
  c65 = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [48130, 34367, 78799, 48220, 109198, 66905, 243473, 124532, 252731, 69930, 27514, 34868, 42775,
    199532, 62101, 128494, 161221, 279570, 161362, 150730, 1360, 115869, 123190, 125773, 64908,
    95266, 12165, 205862, 185747, 13810, 151081, 316672, 82041, 30908, 169743, 72978, 346183,
    152342, 250696, 15768, 16179, 124793, 149096, 101511, 131561, 194343, 74165, 162583, 332791,
    324092, 22794, 329110, 77418, 336861]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, -8) (1, 1, 0)
  c66 = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [48130, 43564, 311010, 34367, 78799, 45252, 48220, 10194, 44586, 124532, 166005, 26640, 79844,
    66905, 69930, 64043, 34868, 26794, 115869, 64527, 42775, 28116, 163897, 169743, 347864,
    340681, 161221, 39306, 1360, 279570, 196142, 129905, 180485, 35523, 194048, 72963, 2897,
    71366, 346183, 152342, 167223, 137499, 16179, 206172, 200765, 112907, 220644, 367066, 32946,
    183477, 367083, 367090, 45000]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -3, -8) (1, 1, 0)
  c67 = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [48130, 93938, 44638, 48220, 259568, 69728, 157843, 44586, 109198, 27006, 26794, 64156, 66905,
    303827, 78799, 27514, 104295, 94571, 199532, 39306, 115758, 300283, 196142, 112907, 117354,
    94118, 1360, 1403, 163897, 124520, 205862, 180485, 201000, 316672, 217781, 116339, 71366,
    72978, 346183, 212193, 305013, 149096, 200765, 131561, 194343, 296821, 310851, 336861]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -1, -8) (1, 1, 0)
  c68 = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [267824, 93938, 27250, 44586, 66905, 79844, 205496, 39306, 104295, 317001, 94118, 129905, 48507,
    100917, 161493, 160795, 70700, 115869, 95401, 163897, 161362, 71310, 82041, 177051, 226786,
    115022, 176949, 71366, 169743, 152342, 102237, 162329, 273534, 45000, 307293]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -3, -8) (1, 1, 0)
  c69 = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [93902, 26612, 285609, 93938, 93909, 34343, 26625, 80, 43564, 26687, 10194, 205438, 93982,
    94437, 26794, 42529, 68239, 94162, 44586, 66905, 69930, 27191, 64043, 63168, 48507, 169445,
    233586, 95295, 229291, 157843, 217619, 27244, 45743, 28302, 70372, 228043, 78947, 150660,
    11813, 104061, 311010, 45252, 160743, 43852, 45762, 103168, 205496, 166005, 124447, 139971,
    317001, 199532, 79844, 736, 199456, 179220, 163897, 100917, 196101, 11674, 80616, 37881,
    115869, 95239, 71093, 95401, 187049, 188142, 103288, 104420, 70700, 35030, 35069, 261036,
    12294, 168452, 1417, 101062, 136608, 28116, 38127, 260862, 79802, 271390, 129905, 1737, 12948,
    48274, 29684, 223591, 72963, 209515, 35591, 242408, 71366, 169743, 164134, 104919, 54474,
    294533, 132249, 331727, 101479, 109056, 340077, 220566, 206172, 200765, 74257, 340681, 272083,
    108363, 196006, 158371, 43916, 80504, 282177, 107065, 79722, 30712, 44746, 290978, 129931,
    27949, 28214, 279570, 28349, 12005, 196142, 80239, 142800, 11259, 79976, 64929, 44787, 158416,
    44808, 193950, 116079, 200832, 180799, 308896, 101142, 82828, 103581, 72814, 178768, 36194,
    163981, 166030, 179321, 115006, 96309, 201606, 168887, 116251, 321397, 178110, 35553, 3974,
    178114, 39993, 4031, 29664, 82150, 65018, 48347, 176949, 4076, 346183, 136465, 74322, 170190,
    329618, 243653, 304044, 226591, 40756, 206530, 317615, 12548, 38396, 73122, 14973, 262316,
    218247, 95610, 327366, 83121, 101997, 226893, 131746, 83199, 151681, 181664, 163644, 152342,
    35718, 344148, 187211, 17089, 15583, 17104, 168647, 194284, 304523, 169288, 28651, 143534,
    131120, 309140, 66620, 273218, 44331, 344259, 137499, 301989, 3489, 273534, 15745, 129506,
    63648, 72673, 127677, 260624, 111621, 248609, 367109, 362207, 347864, 168945, 17748, 153072,
    223525, 112907, 186068, 250775, 102376, 364138, 364145, 166142, 367129, 168720, 315406, 8040,
    311992, 162632, 364322, 231855, 231859, 257294, 225188, 367140, 45000, 311405, 367154, 307293,
    276414, 367174, 162741, 339291, 156175, 165363, 367192, 367207, 278650, 236238, 186318,
    297733, 307792, 284187, 364283, 279000, 239078, 367229, 364288, 93002, 34055, 280713, 277450,
    138536]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -3, -4) (1, 1, 0)
  c70 = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [49215, 48130, 34413, 100630, 37549, 34367, 44575, 157757, 34381, 348, 26640, 157772, 39075,
    78799, 100, 100769, 222493, 107047, 128494, 27785, 1360, 329, 52616, 34434, 49989, 150936,
    114841, 294029, 80107, 150955, 196124, 161528, 28690, 44100, 35518, 159078, 101332, 341061,
    36298, 2897, 287800, 272846, 13325, 167377, 143851, 363967, 149372, 29246, 50362, 363141,
    215189, 228727, 167984, 367044, 234604, 24585, 361219, 350081, 363649, 157240]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -5, -8) (1, 1, 0)
  c71 = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [267824, 48130, 127251, 66770, 78770, 44575, 128494, 37549, 34798, 100630, 9987, 26640, 26924,
    10268, 34434, 94542, 69821, 43614, 97305, 131738, 63100, 64668, 80107, 52878, 150936, 288078,
    341061, 151208, 196432, 81472, 117502, 168617, 143851, 270023, 15143, 83291, 201736, 218124,
    294883, 83798, 15742, 367241, 187305, 215189, 167984, 215331, 280730]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -7, -8) (1, 1, 0)
  c72 = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [267824, 12, 49215, 63124, 34413, 239546, 26694, 100630, 157757, 37549, 44611, 27250, 107047,
    235466, 27785, 64527, 177, 94118, 157940, 39306, 104295, 294029, 38111, 129988, 158908, 28690,
    44100, 71310, 35754, 90653, 365287]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -5, -8) (1, 1, 0)
  c73 = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [267824, 29, 12, 37549, 34434, 63084, 177, 27250, 10235, 26694, 266369, 78899, 38111, 158908,
    39659, 44100, 255892, 151208, 3360, 131149, 83798, 9253]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -7, -8) (1, 1, 0)
  c74 = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [49215, 14, 93938, 43536, 34343, 63124, 100, 34413, 100628, 93982, 37659, 49217, 52703, 157757,
    45194, 239546, 293763, 34521, 157843, 44638, 42529, 69728, 78947, 27250, 157772, 252720, 329,
    66905, 94061, 64043, 27110, 94437, 34588, 80145, 27785, 293782, 100765, 157866, 107808, 43665,
    150660, 160743, 64156, 189133, 259568, 179220, 310430, 52616, 310144, 195806, 303827, 107110,
    37619, 34434, 68239, 303806, 94571, 199532, 64527, 646, 104295, 39306, 66956, 94118, 158908,
    163897, 115758, 101763, 104420, 160795, 196006, 43916, 269894, 38110, 1403, 95130, 28371,
    196142, 1193, 205862, 266495, 187049, 303931, 226786, 131561, 199717, 35038, 35069, 294021,
    35904, 254485, 53851, 11683, 64792, 261020, 28525, 151071, 196116, 95372, 12005, 45378, 95401,
    272347, 161529, 199767, 63308, 28690, 44100, 1243, 152131, 226574, 81252, 272611, 13829,
    35555, 2131, 116339, 72963, 2896, 176949, 71366, 163399, 31111, 212193, 73255, 254948, 316134,
    31221, 131807, 72384, 15270, 68705, 125983, 73775, 64200, 46981, 41089, 311637, 3349, 169290,
    309140, 30216, 162329, 35754, 98170, 309215, 56217, 3580, 181601, 82775, 305013, 38069,
    149096, 74087, 194343, 166075, 112907, 74265, 38655, 345012, 346570, 256796, 275232, 178484,
    347922, 354709, 210227, 311848, 203291, 363141, 311868, 120193, 179015, 307293, 307339,
    365287, 187354, 310851, 307713, 307852, 174692, 311958]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -1, -4) (1, 1, 0)
  c75 = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [267824, 52541, 109198, 114841, 161221, 44586, 199456, 293745, 157940, 34573, 298991, 112156,
    129988, 300283, 79618, 44787, 316672, 217781, 104919, 38413, 316572, 96963, 9304]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -1, -8) (1, 1, 0)
  c76 = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [267824, 52541, 70372, 205496, 79844, 44586, 199456, 34573, 157940, 100700, 112156, 129988,
    79618, 44787, 129905, 161362, 71310, 255892, 177051, 30908, 95848, 104919, 96963, 341928,
    297030, 45000]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -3, -8) (1, 1, 0)
  c77 = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [26687, 154, 109198, 66923, 70150, 267994, 80, 100769, 104061, 114841, 161221, 10290, 199409,
    103025, 10235, 100692, 34673, 679, 129988, 293745, 48501, 26856, 70108, 112156, 300283,
    158271, 293980, 13634, 30908, 269618, 158389, 80356, 79618, 142811, 1757, 72848, 72873, 40087,
    250421, 41048, 67266, 4689, 38413, 229729, 200547, 316572, 152612, 83699, 96963, 304556,
    311664, 170571, 63648, 144495, 117912, 200765, 62094, 117354, 45637, 306691, 311999, 173469,
    99377, 367258, 328740]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -1, -8) (1, 1, 0)
  c78 = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [267824, 52541, 79844, 161221, 44586, 199456, 10235, 100700, 34573, 100917, 48501, 300283,
    79618, 161362, 71310, 255892, 311507, 30908, 4076, 250421, 311601, 152612, 96963, 304556,
    297030, 367271, 9253]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -3, -8) (1, 1, 0)
  c79 = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [49215, 12, 267824, 93938, 43536, 63084, 63124, 26687, 100, 26694, 49217, 37659, 9987, 43564,
    239546, 10235, 78899, 45194, 310430, 154, 125512, 37619, 42529, 27785, 34521, 27250, 100765,
    44586, 195806, 27191, 455, 310144, 646, 79844, 69728, 104061, 329, 157843, 311010, 66905,
    78947, 293782, 61577, 311573, 157866, 52616, 112142, 157772, 104295, 177, 100700, 68239,
    100917, 199456, 38111, 48507, 39306, 196101, 12005, 163897, 29664, 68486, 35904, 53851, 11683,
    30712, 293917, 37881, 269894, 95130, 1120, 158908, 95372, 95141, 196142, 95401, 272347, 53747,
    281641, 63308, 39659, 161362, 36195, 226574, 81252, 35518, 28857, 68617, 177256, 29616, 71310,
    255892, 294267, 12443, 35590, 176949, 95848, 188433, 4076, 357157, 220520, 250421, 45505,
    190354, 196617, 244319, 31221, 152325, 41048, 140446, 16943, 125983, 31352, 4517, 41089,
    221229, 3349, 152612, 162329, 98170, 166400, 47420, 311368, 256796, 231304, 367280, 306373,
    275232, 187943, 311397, 90653, 307293, 307339, 9253, 297394]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -3, -4) (1, 1, 0)
  c80 = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [34343, 100628, 52541, 34413, 93982, 157940, 10268, 205496, 43916, 27949, 43757, 70372, 101763,
    82150, 169743, 104919, 276414, 339291]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -5, -8) (1, 1, 0)
  c81 = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [29, 52541, 37549, 10268, 205496, 27949, 140321, 101763, 82150, 4033, 104919, 132270, 344069,
    276414, 278650]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -7, -8) (1, 1, 0)
  c82 = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [100628, 52541, 34413, 93982, 10258, 161221, 43916, 43757, 101763, 2131, 178792, 243746, 131639,
    30216, 96963, 187354, 311563]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -5, -8) (1, 1, 0)
  c83 = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [29, 80145, 108317, 104325, 115402, 303843, 308867, 205496, 10268, 140321, 178768, 195663,
    13621, 303931, 2131, 198572, 132001, 367301, 30216, 96963, 344069, 276414, 346596]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -7, -8) (1, 1, 0)
  c84 = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo8.R01.NegZ
