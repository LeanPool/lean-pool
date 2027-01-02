/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R01Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R01.NegZ
/-- Packed bitset 0 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask0 : Nat := sunMask% [
  "fff9b9ffffffddfdfdd9f9fdbbfbbf9bf9bd9dfdb9ddfdfffdfdfdfdf9b9fdfdfffbfbbbb9f9f9fbfbffff",
  "ffff9bf9bff9f9b9g114/9fdb99bbbbbbddfdfdd999fbbbbbbb99999d99fdb9fddddffdfdddfdf999ddddd",
  "f99d9b9bbbffbfbbbbb99b99999999ff999b9g12/b99d99ddfdfd999df9bbbfbbd99d9d99ffb9dddfdffdd",
  "ddffdfd99dddddf99ddb9f99dd9fbbfbb99bf99999d9ff99db9ffffffbfbbbfbbbbfbffffffbbfbfbbbbfb",
  "bffffffbbfffbg15/bfbfffffffbfbbfbbfbfbfbbbbbbfbbbbbbbbbffbbbbbffffffdf9f99db9d99fffdfd",
  "dbbdf9ffbfbbdb9d9fdffdf9ffffffffddfdff9db9dfdddfdbfdb9fb9df9fbffbfffbdd9db9d9ffb9db9ff",
  "ffffffbbfbbfbffbffffffbfbfffbfbbbbbfbbbfbffffbg14/bbbbffffffbffbbbbfbbfbffffffbfbbffbf",
  "bbffffbbfbffffff9fb999dbbf99ddfdff9fb9f9bbbbbf99b99d99fdb9fdfddffdfdffffb9d9ddfddf9ff9",
  "b9fffffffbbbbb99ff9999b99ff9bbb9ffffffffdddddfdfddddfdfdg12/ddffffddfdfddfdddfffffffff",
  "dfdddfdddfddddfffddddfffffffddfdfdfffffffdddfdffffff9f99bf999b9ffffdffbf99ffbbbbffdddf",
  "df9ffdffdddddffddddg13/99d9fff999dffbbbbffffddf99d99ff999g10/ddddf99f99fdfdfdf999f9ffb",
  "bbbf9999dfbfdfffddfdffddddfff99f9fddddff9d9b9f99bd9fbfbbbfffdddfbbfbff9bbf9ffffff9f999",
  "99999b9ddfdfd99f9f9fbbbbb99d99dffffffdddddffdddddfd99b9ffffff99dfb9ffdddffbbbbb99f9999",
  "99b9ff9fdb9ffffff9f9f99999f9fddffff999ff9bbbffb9bff9d99ffffdddfffffdfddfd9f99dddfdfb9d",
  "fb9bb9fd9fbbffbf9bf9999df9ff9ffb9g114/dfddfdddddfdddfdfdddddfdffffffdfdffdffffffddddff",
  "fddffdfddffffdddffddddfffdddfdffffffddfdfdfdddfffddffdffffff9f99db9f9fdbddfdff9d9dfbbf",
  "bbfb9999df9bfdfbddfddffddddffd99dbdddddf9bd9fbg12/ddffdf9999dff999fbffffffbf9999ffffff",
  "fffdfdb999fbbbbbbfb999ddb9fdbfffdfdffdddfffffffffdfddfffffffb9f9d9fbbbbbbbbf99bf99dff9",
  "99b9ffffff9f9f999ddf99ddfffddddffdbfbffbfffffffdffb9fddfdffddfddfd9f99dfdfdfffffffbddf",
  "d9ffffbb9fbf999d9f9ffd9fb9ffffffdf99f9b999f9ddfffd9999f9bfbbbb9b99bdf9fdb9ddddffffddfd",
  "ff99b9ddddff99f9f9b999f9fbfbfbbfbbb99999fff9b9b9ffffffbf99dfb999fffdfdff9999ffbbbbbf99",
  "f99f99fdbfdddfffffdfdfffffffdddddfddfdfff99fdffbbfbf9fb9bfb99f9ff999ffffffff"]

/-- Packed bitset 1 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask1 : Nat := sunMask% [
  "g17/ddfffffbfffffbfffffbfffbbg28/bffffff9g12/bfffbfffffbbg142/bfffff9g11/dg11/9g29/dff",
  "fdf9g21/df9bg16/bg11/bfffffffffdfdfffff9bffffffffdfffffdg13/bbffdf9g31/bg53/bg10/bbfff",
  "fbg11/bg14/dfdffffffdg16/dg15/dfffffdffdffdg11/dg13/ddffdfdffffffdg12/bffffbffffffbfff",
  "ffbfffbfbfffbfbffffbg16/bbffffffbfffbg13/bg16/bg42/9ffffbffffdg11/d9ffffdf9g16/b9fffd9",
  "9fffdffffff9g42/dg19/dfffffdfffdfdg32/dg12/bfdfbfffffffbfffffbfffffffffdfbfffffffdfdff",
  "fdg15/bfdg13/bfffffdfbfdf9g23/bg23/9fffffffffdfffffdfdfffdfffffdfdfffffbfffdg13/dfffff",
  "bg19/9fffbffffffddfffffffffbf9fff9dg16/dfffffbdffffff9fffbg11/bfdfffddffff9fffffbg13/9",
  "fdfdfffffff9fffffbfffff9fffdf9fffffffdg11/dfdfffdfdfbfdfffbg15/dfbfdg129/dg11/dg11/dg5",
  "3/dg33/dg23/dg15/dfdfffffffffdfdg23/dg36/dg26/dfffffdg13/dg12/9ffffbbffff99ffdfffffffb",
  "9g16/9g29/bbffdfdfffffffffdfdbffdfdg18/bg16/bg18/bffffffbfffffffffbfffffbdffffbbg17/9f",
  "fffffbfffffbffff9g11/dbfffffffffb9g14/dfffffffff9g11/9fffdf9fffbfffdfffffdg11/dfffdg15",
  "/bfffffffbfff9g13/"]

/-- Packed bitset 2 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask2 : Nat := sunMask% [
  "g17/ddfffffbg11/bg40/bg23/bg233/bg77/bg36/bg53/bg10/bfffffbg11/bg14/dg41/dfffffdfffffd",
  "g11/dg17/dg21/bffffbffffffbfffffbg11/bffffbg17/bffffffbg34/bg42/bffffbg17/bffffffbg16/",
  "bbffffbg11/bg42/dg64/dg14/dfffffffffbfffffbg11/bfffffffdfffffdg15/bfdg23/dg59/dfffffdf",
  "ffffdfffffdg11/dg149/dg35/dg11/dfffffdfffffdg23/dg129/dg11/dg11/dg202/dg26/dfffffdg26/",
  "9fffffbfffff9ffdffffffff9g47/bg17/bg66/bg22/bg17/9ffffffbg10/bg11/dg11/9g14/dfffffffff",
  "dg11/dfffff9fffffffdfffffdg11/dfffdg41/"]

/-- Packed bitset 3 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask3 : Nat := sunMask% [
  "g17/ddfffffbfffffbfffffbfffbbg28/bffffff9g12/bfffbffffffbg230/dfbbg16/bg21/dfffffffbg3",
  "0/bffdfbg138/dg32/dfffffdffdffdg11/dg14/dffdffffffffdg17/bg16/bfffffbffffffbg17/bg10/b",
  "g30/bg47/bg17/bg23/bbffffbg11/bg42/dg29/dg34/dg14/dfbfffffffbfffffbg11/bfffffffdfffffd",
  "g17/dg21/bfdfbg47/bfffffffffdfffffdfffffdfffffdfffffffbfffdg19/bg127/dfdfffffffffdg11/",
  "dfffffdfffffffdg17/dfffffdg23/dg129/dg11/dg11/dg53/dg148/dg26/dfffffdg26/9ffffbbfffff9",
  "ffdffffffff9g16/bg29/bbffdg11/dfffffdg20/bg42/bfffffffffbg30/dg29/dg11/dg24/9g11/9ffff",
  "f9fffbfffdfffffdg11/dfffdg15/bfffffffbfffbg13/"]

/-- Packed bitset 4 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask4 : Nat := sunMask% [
  "g17/ddfffffbfffffbfffffbg40/bg23/bg233/bg77/bg36/bg53/bg10/bbffffbg11/bg14/dg41/dfffff",
  "dg17/dg39/bffffbffffffbfffffbfffffbfffffbffffbg24/bg17/bg16/bg42/9g22/dffffff9g16/b9ff",
  "ff9g11/9g42/dg89/bfffffbg11/bg29/bg85/dfffffdfffffdfffffdg11/dg51/dg11/bffffdg30/9g263",
  "/dg11/dg11/dg127/dg11/dg62/dg26/dfffffdg32/bfffff9g11/9g47/bg41/bg35/bg23/dfffffbg17/d",
  "g29/dg11/9g14/dfffffffffdg11/9fffffdfffffffdfffffdg11/dfffdg41/"]

/-- Packed bitset 5 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask5 : Nat := sunMask% [
  "g17/ddfffffbfffffbfffffbg40/9g23/bg230/dffbg38/dg17/dg20/bffdg33/bg53/bg10/bbffffbg11/",
  "bg23/dg32/dfffffdffdg14/dg17/dffffffffdg17/bffffffbg11/bfffffbffffbg17/bg41/bg42/9g22/",
  "9ffffff9g16/b9ffff9g11/9g42/dg29/dg34/dg24/bfffffbg11/bg29/bg85/dfffffdfffffdfffffdg11",
  "/dg147/9g11/9fffffbfffff9fffff9g29/bfffffbg149/dg11/dg11/dg202/dg26/dfffffdg26/9fffffb",
  "fffff9ffdffffffff9g47/bffdg11/dfffffdg20/bg35/bffffffbg16/dfffffbg17/9ffffffbfffffbg16",
  "/dg11/9g14/dfffffffff9g11/9fffff9fffffffdfffffdg11/dfffdg41/"]

/-- Packed bitset 6 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask6 : Nat := sunMask% [
  "g12/dffffddfffffbfffbfbfffff9fffb9g16/b9g10/bffffff9g12/bfffbfffffbbg131/dfffbfffffffb",
  "ffffddfffffbffdfdffffffdffffd9ffffdffffbfffffffbfffbfbfffbd9fffbg22/df9bg16/bbg11/bfff",
  "fffffdfdfffff9bffdfdfffdg13/bfffffbbffdg140/ddg11/dfffdffffffdg11/dffdffdffdfffdffffff",
  "fdg17/dfdffffffdg144/bfffffbffffbg17/bfffffffffbg11/bfbbffffbbffbfffffffbg42/dffffdg24",
  "/dg34/dg12/bfdfffffffffbffbffbfffffffffdfbfffffffdfdfffdg17/dffffffbg12/dfbfdf9g47/9ff",
  "fffffffdfffffdfdfffdfffffdfdfffdfbfffdbg12/dfffffbg127/9fdfffdfffff9fffffbg11/9fffffdg",
  "19/dfdfffdfffbg15/ddbfdfdffffffdg120/dg11/dg34/dg23/dffffffdffffdg11/dg12/9fffdbdfffff",
  "bfffffbfffff9ffbdf9ffffbdfffffffffdg31/dfffdfbffbfffffffbg23/dfffbg11/bfdffffffffdfdff",
  "fdg13/dg10/bf9fffbbbffff99ffdbdfffffb9g16/9bg17/bg10/bbffdfdfffffffffdf9fffdfdg18/bfff",
  "ffbffdf9fffffbg18/bffffff9fffffbfffbbdffbbdffffbbdg15/b9fffffffffbffbffbg17/bffffffb9g",
  "24/9ffbffffffbf9fffdf9fffbfffdfffffdfdfffffffffdfdfdg15/bfdfffffbfff9g13/"]

/-- Packed bitset 7 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask7 : Nat := sunMask% [
  "g18/dfffffbfffffbfffffbfffbbg16/bbg10/bffffff9g12/bfffbfffffbbg135/bg65/bfffffbg22/dfb",
  "bg38/dfffffffbg30/bffdg140/dg41/dg41/dg155/bg17/bfffffffffbg11/bfbbffffbg11/bg42/dg29/",
  "dg34/dg14/dfffffffffbffbffbg11/bfffffffdfffffdg17/dg21/bfdfbg47/bg35/bg23/bg127/dfdfff",
  "dfffffdg17/dg25/dfffffdg153/dg11/dg58/dffffffdffffdg11/dg39/bg59/bg31/dfffbg11/bg10/df",
  "ffffdg26/9fffbbbfffff9ffdbffffffb9g16/bg18/bg10/bbffdg11/dfffffdg20/bfffffbg10/bg25/bf",
  "ffffffffbfffffbdg22/bdfffffffffbg23/bffffffbdg24/9ffbffffffff9fffff9fffbfffdfffffdg11/",
  "dfffdg23/bfffbg13/"]

/-- Packed bitset 8 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask8 : Nat := sunMask% [
  "g18/dfffffbfffffbfffff9g22/9g30/bg10/bg158/dg92/bg11/bffffffffdg11/dg26/bffdg141/dg11/",
  "dg226/bg17/bg23/bbg16/bg42/dg64/dg24/bfffffbg11/bfffffffdfffffdg17/dg21/bfdg49/bg35/bg",
  "23/bg183/dg279/bg71/bg61/dfffffdg26/bffffbbfffffbffdfffffffbbg35/bg28/bfffdg26/bg42/bf",
  "ffbfffffbg23/bg41/bg25/9fffffffffbf9fffff9fffbfffdfffffdg11/dg21/dfffffbg17/"]

/-- Packed bitset 9 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask9 : Nat := sunMask% [
  "g17/ddfffffbfffffbfffffbg40/9g23/bg230/dffbg29/bffffffffdg38/bffdg140/dg38/dffdg14/dg1",
  "7/dffffffffdg150/bg22/bg23/bbffffbg11/bg72/dg34/dg14/dfffffffffbfffffbg11/bfffffffdfff",
  "ffdg17/dg21/bfdg59/dfffffdfffffdfffffdg11/dg147/9fdfffffffff9fffffbg11/9g25/dfffffdfff",
  "bg17/bfdg129/dg11/dg65/dg148/dg26/dfffffdg26/9fffffbfffff9ffdffffffff9g35/bg14/dg11/df",
  "ffffdg20/bfffffbg29/bffffff9g10/bdffffdfffffbg17/9g41/9g24/9g11/9fffff9fffffffdfffffdg",
  "11/dfffdg23/bg17/"]

/-- Packed bitset 10 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask10 : Nat := sunMask% [
  "g18/dfffffbfffffbfffffbffffbg17/bg17/9g23/bg230/dffbg29/bffffffffdg11/dg26/bffdg141/dg",
  "11/dg25/dfffffdg183/bfffffbffffbg17/bg23/bbg16/bg42/dffffdg59/dg14/dfffffffffbfffffbg1",
  "1/bfffffffdfffffdg17/dg21/bg61/dfffffdfffffdfffffdg11/dg149/dg80/dffdffffffffdg167/dg2",
  "3/dg11/dg11/dg24/bfffffbfffffbfffffbg53/bg61/dfffffdg32/bfffffbffdffffffffbg35/bg14/dg",
  "11/dfffffdg20/bfffffbffdg33/9fffffbfffffdg41/bg79/dfffffdg11/dg45/"]

/-- Packed bitset 11 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask11 : Nat := sunMask% [
  "g17/dfffffdfbfffffbg11/dg17/dg11/dfffbfbg17/bfff9g247/bg11/dfffffddfffffdg16/ddffffdff",
  "fffbfffffbfffff99g33/bbfffbfffffbg42/bffffffbfffbfffffffbbffffbfffbg14/dffffffffdg14/d",
  "ffffffffdffffffffdffdg38/dffffffffdg12/bfbffbffffffbg11/bfbfffbffffbg24/bg17/bg16/bg30",
  "/bfffffbfffff9g23/dfffff9g16/b9ffff9g11/9g12/dfdffffffffdg18/ddffffffdg15/dfdg10/dg10/",
  "ddfffdfffffffdfffdg12/ddg10/bfffffbfffffddffff9fffffdg23/bdfffffdbg16/dfffffdg17/bbg22",
  "/99ffffbfffffddfffffdfffffbffffddffff9ffffffbg16/bbffff9g16/bfbg16/bffffbbg24/bfffffff",
  "ffbbg23/bbg21/dg11/9bfffbbbfffb9bffff9bffffdg10/dffffffdfffffbbffffbffffffbfffbfbfff9f",
  "bfffffbfff9g120/ddg10/dg11/dfdg28/ddfffdddg15/ddfffffddffffdg18/9ffbg11/bfffffbf99ffff",
  "bfffbfdfffffddg10/ddffffbdg22/b9ffffffffbg23/dfdfffbfffffffddffffdffffffdfffffdg22/dff",
  "fbfffffbfffff9ff9ffffdfff9g47/bg35/bfffffbg17/bg12/bbfffbffffff99fffdbffffbdg10/bddfff",
  "ffffffdffffffddffff9fffffbg16/9fffffff9fff9g14/dfffffffff9g11/9dffff9fffffdddfffffdg10",
  "/ddfffddfffffdbg16/d9ffffdg10/"]

/-- Packed bitset 12 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask12 : Nat := sunMask% [
  "g17/dg13/bg41/dfffbg19/bfffbg259/dg12/dg17/dffffdg11/bfffffddg33/bbg52/bffffffbfffbg13",
  "/bfffbg14/dg41/dg41/dg21/bffffbffffffbg11/bfffffbffffbg24/bg17/bg16/bg36/bfffff9g29/9g",
  "16/b9ffff9g11/9g23/dg18/ddg22/dfdg52/dg10/bfffffbffffffdffffbg29/bffffffdg17/dfffffdg1",
  "7/bg23/9fffffbg12/dg10/ddg34/dg40/bbg34/bg60/bg17/bg29/bg11/bfffffbg11/bg124/dg23/dg35",
  "/dg72/bfffffbg12/dg11/dg29/dg46/dg12/dfffffdg22/dfffffffffbfffff9ffdffffdfff9g47/bg41/",
  "bg17/bg17/bg29/bg47/dfffffff9fff9g14/dg21/9fffffdfffffdfdfffffdg10/ddfffdffffffdg23/dg",
  "10/"]

/-- Packed bitset 13 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask13 : Nat := sunMask% [
  "g17/dg59/bg23/bg272/dg41/9g33/bg53/bg10/bg17/bg14/dffffffffdg14/dffffffffdg50/dfffffff",
  "fdg14/bffbffffffbg11/bfbfffbffffbg24/bg17/bg16/bg36/bfffff9g23/dfffff9g16/b9ffff9g11/9",
  "g12/dfdffffffffdg42/dfdg38/dg24/bfffffbg11/bg29/bg49/bg23/9g11/dfffffdfffffbfffffdg29/",
  "bg21/bg59/bg25/bg21/dg11/9fffffbfffff9fffff9g29/bfffffbg149/dg11/dg65/dg55/9g17/dg41/9",
  "g32/dg14/dg11/dfffffdg26/bfffffbfffff9ff9ffffffff9g89/bg35/bffffff9g11/dg10/bdg23/9fff",
  "ffbg16/dg11/9g14/dfffffffffdg11/dfffffdfffffdfdfffffdg11/dfffdfffffffbg33/"]

/-- Packed bitset 14 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask14 : Nat := sunMask% [
  "g17/dfffffffbfffffbg11/dg17/dg15/bg19/bfffbg247/bg11/dfffffddfffffdg17/dffffdfffffbfff",
  "ffbfffffd9g87/bffffffbg11/bbffffbg18/dg23/dg59/dg26/bg29/bg59/bg72/dg34/dg23/dg18/ddg2",
  "2/dfdg52/dg23/dg41/dg17/dfffffdg17/bg29/bg29/bg23/bfffffbg40/bbg24/bfffffffffbg60/bfff",
  "ffbg11/bg29/bg11/bfffffbfffffbfffffbg150/dg29/dfffffdg23/dg52/bg12/dg11/dffffbg23/b9g3",
  "8/bfffffffddg11/dfffffdg22/dfffffffffbfffffdffdffffdfff9g89/bg17/bg47/bfdg53/9fff9g14/",
  "dg21/9dffffdfffffdddfffffdg10/ddfffdffffffdg17/d9ffffdg10/"]

/-- Packed bitset 15 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask15 : Nat := sunMask% [
  "g17/dfffffffbfffffbg11/dg17/dg11/dfffbg19/bfff9g247/bg11/dfffffddfffffdg17/dffffdfffff",
  "bfffffbfffffd9g34/bg52/bffffffbg11/bbffffbg18/dffffffffdg14/dffffffffdg50/dg23/bffbg20",
  "/bffffffffbg59/bg42/dg29/dg16/bg17/9g12/dfdffffffffdg26/dg15/dfdg10/dg23/dfffdg13/dg23",
  "/dg41/dg17/dfffffdg17/bg23/9fffffbfffffdg17/dfffffbg23/bfffffdg16/bg49/bfffffffffbbg23",
  "/bbg21/dg17/bbffffdfffff9bffffdg17/dfffffbbffffbffffffbfffbfbfff9fbfffffbfff9g121/dg24",
  "/dg28/ddfffffdg16/dfffffddg46/bfffffbfffbffffffffdg17/dg22/b9ffffffffbg37/ddffffdfffff",
  "fdfffffdg22/dfffbfffffbfffffdffdffffdfff9g83/bfffffbg17/bg144/ddg10/dddfffffdg10/ddfff",
  "dfffffffbg16/d9ffffdg10/"]

/-- Packed bitset 16 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask16 : Nat := sunMask% [
  "g12/dffffddbffffbbffff9bfffdffffffddg17/dfffffbfffffdfffbfbg17/9fff9g241/bfffffbfffffb",
  "fffffbfffbffdg14/bffdg16/bfffbfbfffbfb9fffff9ffbffffffbfffffbffffbfffffffbfffffbg41/bf",
  "fffbffffbfbfffbbffffbfbfffffbfffbg14/dffdfffffddg11/dfdfffdffffdg11/dffdffdffffffdg25/",
  "dffffffffdffffffffbg27/bfbfffbffffbg14/bffbffffffbg17/bfffffffbfffffbffbffffffbfbfffdb",
  "bffddfffffdg11/bbbfff9bg18/bff9ffffff9g12/bfffb9bfff9fbbffffbbff9g12/dfdffddffffdg24/d",
  "fdg17/dg10/dg10/ddfffdfffffffddffdffffffbfbfffddbg15/bfffffddffff9fffffdg23/bdfffffdbg",
  "16/dfffffdg17/bbg22/99ffffbfffffddfffffdfffff9ffffddffffdffffffbg16/bbffffdg125/bg15/b",
  "fbfffbfbfffff9fffffdfffffffffdfdfff9fdfffff9g11/bfffbf9fff9f9fffff9fff9g121/ddffffffff",
  "dg31/ddffffddffffddffffddg16/dfffdfddfffffdffdffffffbfbg15/dffffbbffffb99ffff9bfffbddf",
  "ffffddfffffbffbffffff9bdg15/ddfffff99fffff9ffbg23/dfbfffbfbfffffddffdf9ffffffdfffffdg2",
  "2/dfffbfffffbfbfff9ffdffff9fff9ffffffffbffffdfffdfffffdg25/ddffffddffdfd9fffffdg20/bff",
  "fff9fd9ffffd9g16/dfffdffffffdg11/dffffdffffffddg15/dfdffffdg24/dfffffdfffdg13/dg10/dg1",
  "1/ddfffffdffffdddfffffdg10/ddfffddffffffbfffffffffdffffffd9ffffdg10/"]

/-- Packed bitset 17 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask17 : Nat := sunMask% [
  "g17/ddfffffbfffffbg46/bg23/bg314/9g140/dg23/dg11/dg38/dffffffffdg36/bfbfffbffffbg17/bg",
  "41/bg36/bfffff9g22/bffffff9g16/b9ffff9g11/9g12/dg10/dg83/dg30/bg11/bg29/bg49/bg23/9g11",
  "/dfffffdfffffbfffffdg29/bg212/dg11/dg251/bg11/bffffffffdg50/bg23/dg14/dg11/dfffffdg26/",
  "bfffffbfffff9ffdffffffff9g50/dg11/bfffffdg20/bfffffbff9g141/dg11/dg13/dfffffdg11/dfffd",
  "fffffffbg33/"]

/-- Packed bitset 18 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask18 : Nat := sunMask% [
  "g12/dffffddfffffbfffffbg46/bg23/bg263/bg17/bffdg26/bffdg141/dg11/dfffffdg29/dg25/dg45/",
  "bfffffbffffbg17/bg41/bg36/bfffffbg29/bg17/bg29/dg10/dg24/dg41/dffffdg11/dg30/bg11/bg29",
  "/bg85/dfffffdg11/dg242/dg11/dg122/dg41/dg11/dfffffdg20/dffdffffffffdg30/bfffff9fffff9f",
  "fffbdfffffffdg33/dg16/bg50/dfffffdg32/bfffffbffdffffffffbg23/dg26/dg17/dg20/bfffff9ffd",
  "g33/dg11/dg11/dg23/dg85/dfffffdg11/dg45/"]

/-- Packed bitset 19 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask19 : Nat := sunMask% [
  "g25/bfffffbg11/dg17/dfffffbfffffdfffbfbg17/bfff9g247/bg53/bg12/9g15/bg71/bg52/dg14/dff",
  "ffffffdg50/dffffffffdffffffffbg29/bffffffffbg59/bg42/dg29/dg47/dfdffffffffdg26/dg17/dg",
  "22/dfffdfffffffdfffdg13/dg23/dg41/dg17/dfffffdg17/bg23/9fffffbfffffdg17/dg29/bfffffdg1",
  "41/bfbfffbfbfffffbg41/bfffbfbfff9fbfffffbfff9g121/dg53/dg23/dfffffdg18/bg20/bfffffbf9f",
  "ffffbfffbfdfffffddg17/dg16/dfffffb9ffffffffbg23/dfffffbfffffffddffffdffffffdfffffdg22/",
  "dg15/dffdffffdfff9ffffffffbg53/bg26/bfffffbffbg153/ddfffffdffffdddfffffdg10/ddfffdffff",
  "fffbg16/d9ffffdg10/"]

/-- Packed bitset 20 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask20 : Nat := sunMask% [
  "g101/bg241/bfffffbg53/bg11/bdg153/dfffffdg55/dg45/bfffffbffffbg59/bffffffbfffffdg29/9g",
  "29/9g288/bfffffbg53/bg147/bfffffbg53/bfffff9g11/9g164/dg11/dg26/dg11/dg29/bfffffbfbfff",
  "ffbfffbffffffffdg16/bg23/bfffffffffbg25/bfffbfbffffffdffffbffffffdfffffdg34/bfffbffdff",
  "ffbg27/dg44/dg20/bfffff9ffdg167/dfffffdg11/dg29/dg15/"]

/-- Packed bitset 21 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask21 : Nat := sunMask% [
  "1f6fdf1f4f441fff405fffd4bfff441f4f58dfcfc8ffffffffcf401fdfd1ffffffff4f7fffdff11f4f43ff",
  "ffffff4f4f5f7f51ffcfc91fff1f1fff001fff401fff5f3fff0f1fff101ffff01fff0affff191ffff03fff",
  "46ffff3f3ffff05fff461fff001fff1f5fff40ffffdf1f6f5f9fcfdf9f4f5f1fdf5fbfffcf1f5f5f1f7f4f",
  "1f4fcfffcf5f3f6fef3f6fcfff6f7f3fffff1f4f4f3fffcf3fef6fdf6f4fffefef1f6f9f1f4f003fefe33f",
  "cf143fff081f5f111f5f001f6f22ffcf021f6ff0ff4f4cffffff3fdff21f4f329fcf881f5f0f7f6f00ffcf",
  "c9dfffffdfffccdffffcdfffdfffffcg11/ccdfffceffffccdffffcffffccg11/cffffeedfffccffffdfdf",
  "ffcdffffefdfefdfffffff5f4f4f5fcf5fffffff5fff5f5f4f4f5f4f4fffffdfff4fcf7f4f6fff6f7f7fff",
  "ffff4f4f7f4f5f7f4f4fdfefcfffcfcf3f6f7f3f6f233f6fef3fef32bfffea3f7f323f6fa2g11/33f6ff23",
  "f6f66ff6f3f7feff63f7ff37f6f663fef2f7f6f22ffeffb3fef1f1f4f201fff605fcf54ffff001f4f111f4",
  "f011f4f02ffcf801f4f803f5f55ffcfbf7fcff41fcff21f4ff4ff4f1f7f7f00ffcfd99fef9f9f4f009f4f4",
  "25fdf553fff00ff6f335f7f001f4f03ffef2f1f4f903f4f46ff6f3fffdff11f4f021f4f003fff2f5fff11f",
  "fefc93f6f5fff4fffbf4f4f3fcfdf3fffff7f5f5f3f4f4f3f4f4fffcf4f7f4fcfbfcf4fff4f7f7fffff3f4",
  "f4f3f4f4f3f5f4f7f6f4fffcfcfff6fbfff4fc4ff5fc4ffcff4fffff4ff5f94ff6f84ff4fc6ffcf84ff4fa",
  "7ff4fc4ff6fbfffcfffff4f87ff4f85ff4f8fff6f84ffcfcdg110/6fffff4f02ff5f40ffcf10ffff00ff4f",
  "14ff4f00ff4f02ffcf00ffffffff5f5fff6f3ffffff0ff4f82ff6f00ff4fffff6f80ffcfcbbfff9f9ffff8",
  "dfffdbdfffdebffff89fff98dfffa89fff8affff899fff88bfffceffffbfbffff8g10/889fff8fffff88ff",
  "ffff3f6f1f7f5fc43f4f447fcf143fff04ffffff3f4f24ff4f46ffcf043f4fc43f4f4cff4fff3fcff4ff5f",
  "1f7f5f157f4f0fffef8cffcfed9fef9f5f5f551fff511fcf903fff001f4f1f1f4f001f4f02ffcf801f5f91",
  "ffffffffcg11/cf8a1f4f0f1f4f0fdfff88ffdfd91f6f1f3f6f261f4f421fcf123fff131f4ff29f4f021f5",
  "f06ffdf0fffffffff4fe6ffffff3fcff6ff4f025f4f4a1f4f0f5f6f0fffefeb1f6f1f1fff201f4f401fcf1",
  "f3fff001f4f10ffffffff5f13ffef041fcf903f5f44ff4f7fffffff1f5f021f4f4f1f4f0f5f6f4fffcff99",
  "fef9f1f4f0f1f4fff9fcf9f3fff8f1f4f1f1f4f0f5f5f1fffcf0f3f4f8fff4f4fff4f3f3fefff1f4f0f3f6",
  "f2f5f4f0f5f6f0fffcfcfffefdfffffeeffcfc8ffcf98ffff99ffdf98ffcf88ffcf8effcf88ffffffffdfd",
  "dffcfffffeg11/cfa8ffcfffffefccffcfcb"]

/-- Packed bitset 22 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask22 : Nat := sunMask% [
  "g24/bfffffbg83/bffffdfffffdbfffffbfffbfbfffbdfffffdg11/dfffffdbfffffffffbffffffdg12/bg",
  "10/dg14/dg23/dg11/dg69/bfdfbfffffffbfffffbfffff9fdfbf9g13/dg11/dfffffffffbfffffffffbf9",
  "fdfffbfdg141/dg11/dfffffdg19/dfffffdg159/bg23/bg29/bg23/bg29/9fffbddg11/bfffbdffffbfdf",
  "ffbdg16/bg11/bg11/bf9ffffdffffbffffffdg14/dfffffffffbfffffbfffffffdfffbfffffffdfffffdg",
  "35/dfffbfdg49/bfffffbg17/bg35/bg129/dffffffffdfffffdffffffffdg29/dg14/dg11/dg11/dg122/",
  "dffdg11/dg26/dffdffdfffffdg11/dffdffffffffdffdffdffffffffdg24/bfffffbg11/bg99/bfffdg11",
  "/dfffffdg11/dg19/bfffffffffdfffffffbg17/bg23/bg23/bfffdg23/dfffffdfbg21/dfffffffffdfff",
  "ffbfffbf9fdfbfffffbfffdg11/dfbfffdfffffffffbg19/dfffffffbg35/bfffffbfffffbfffdfffffdg1",
  "1/dg23/dg21/"]

/-- Packed bitset 23 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask23 : Nat := sunMask% [
  "g24/bfffffbg94/dbfffffbfffbfbfffbg24/dbfffffffffbffffffdg74/dg93/dfffffdg25/dg19/bffff",
  "fffffdg141/dg11/dg245/bg23/bg59/dg47/bg47/bg11/bg105/bg59/bg138/dg44/dg26/dg11/dg240/b",
  "g17/bg115/dfffffdg31/bfffffffffdfffffffbg65/bfffdg29/dfbg31/dfffffbfffbf9fffbfffffffff",
  "dg13/bfffdfffffffffbg19/dfffffffbg35/bfffffbfffffbfffdfffffdg11/dg45/"]

/-- Packed bitset 24 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask24 : Nat := sunMask% [
  "g260/dg1052/dg71/dg386/dfffffdg11/dg29/dg77/dg89/dg47/dg59/dfffffdg11/dg23/dg21/"]

/-- Packed bitset 25 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask25 : Nat := sunMask% [
  "g332/dg41/dg11/dg29/dg488/dg47/dg11/dg338/dffffffffdg71/dg11/dg122/dg41/dffdffdfffffdg",
  "26/dg11/dg158/dfffffdg41/dg77/dg29/dg23/dg35/dg11/dfffffdg29/dg59/dfffffdg11/dg45/"]

/-- Packed bitset 26 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask26 : Nat := sunMask% [
  "g356/dg17/dg11/dg23/dfffffdg476/dg11/dg47/dg359/dfffffdffffffffdg56/dg176/dffdffdfffff",
  "dg23/dg161/dg11/dfffffdg41/dg77/dg23/dfffffdg47/dg11/dg11/dg35/dg59/dfffffdg11/dg23/dg",
  "21/"]

/-- Packed bitset 27 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask27 : Nat := sunMask% [
  "g248/dg11/dg35/dg56/dg11/dg47/dg17/dg238/bg11/bg35/bg23/bfffffbg138/dfffffdffffbfffffb",
  "dffffbg23/bg18/dffffbg351/dffdfffffdffffffffdfbfffdffdffffbg42/dg10/bg36/dg11/dg17/dg2",
  "9/dg32/dfffffffbfffffbg11/bfffffffffdffdffdffdffdg11/dg11/dfffffffbg12/dg140/dg11/dfff",
  "ffdg11/dg17/dg11/dg29/dffdffffbfffffbdffdfbg18/dg32/dfffffffbg27/dg17/dg23/dg35/dg37/b",
  "fffffbfffffffffdfffffdfffffdg11/dg23/dg21/"]

/-- Packed bitset 28 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask28 : Nat := sunMask% [
  "g260/dg1052/dfffffdg65/dg47/dg11/dg326/dfffffdg11/dg29/dg215/dg59/dfffffdg11/dg23/dg21",
  "/"]

/-- Packed bitset 29 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask29 : Nat := sunMask% [
  "g893/dg10/bdg47/dffffbg354/dfffffdg65/dg47/dg11/dg17/dg29/dg40/bfffffbg11/bg53/bg246/d",
  "g11/dg214/bg79/"]

/-- Packed bitset 30 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask30 : Nat := sunMask% [
  "g353/dg11/dg47/dg479/dg11/dg47/dg359/dfffffdffffffffdg56/dg176/dfffffdfffffdg11/dg11/d",
  "g161/dg11/dfffffdg29/dg44/dg11/dg56/dg53/dg23/dg35/dg59/dfffffdg11/dg23/dg21/"]

/-- Packed bitset 31 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask31 : Nat := sunMask% [
  "g365/dg47/dg17/dg455/dfffffdg59/dg359/dfffffdg17/dg47/dg185/dg281/dg11/dg294/"]

/-- Packed bitset 32 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask32 : Nat := sunMask% [
  "9g11/9ffff9dfffffbfffff9ffff9fffff9g12/9ffff9g41/bfffff9g216/9fffffbfdffbbffffbffffffb",
  "ffffbffdffb9fdffbdg11/9ffffbffdfffffffffbffffbfffffb9fdffbbfdffffffffbffdffbdfffffdfff",
  "fddffffddg23/dg11/dg29/dffffdg11/dg24/dg11/dfffffdfdg17/dfffffdg23/dfffffffffdfffffffd",
  "g15/bg17/bffffbbffffbg12/bffffbg30/bg10/bfffffbbfffff9fffff9fffffdg17/9fffffdg11/9ffff",
  "fbg23/9g463/dffffffff9fffffbfffffbffdfffffdg11/dg32/bfffff9ffdffffffff9ffdffbffffffbff",
  "ffbfffffbffffffbffffbfffffbfffffbg18/bg16/bg23/bffffffbfffffffdg15/bg11/bfdffdffffffff",
  "dfffbfdffdbfdfffffffffbg13/dffdg11/dffdffdbg11/bg10/bbffffbbfffffbffffbffdfffffdfffbfd",
  "ffbg26/dg14/bffdffbg17/bfffffbffffffffdffbffffffffdfffffdg32/bfffffbffdg14/bdg10/bdfff",
  "f9dg10/bdfdff9ffffffffdfffffffffdfdfffffdfffffdg14/bffdfffffdfffdfffffffdff9ffffffffdf",
  "ffffffffdg11/dfdfffffdfffdfdg11/dg11/dg23/dfffdg55/dfffffdg11/dg23/dfffffdg11/dfff"]

/-- Packed bitset 33 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask33 : Nat := sunMask% [
  "g12/dfffffdfffffbfffff9g317/bfffffffdfff9g17/9fffffffdg21/9fffffbfdg141/dg11/dfffffdg1",
  "9/dfffffdg33/dg41/bfffffbg53/bg53/bg17/bg29/bg463/dg83/dg131/dg41/dfffffdfffffdg185/dg",
  "11/dfffffdg41/dg59/dg11/dfffffdg29/dg23/dfffffffffdg11/dfdg11/dg11/dg35/dg59/dfffffdg1",
  "1/dg45/"]

/-- Packed bitset 34 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask34 : Nat := sunMask% [
  "g356/dg29/dg23/dfffffdg185/dg23/dg686/dg14/dg56/dffdg131/dg41/dfffffdfffffdg23/dffdg15",
  "8/dg11/dfffffdg74/dg14/dg53/dfffffdg23/dg23/dg11/dg11/dg35/dg59/dfffffdg11/dg23/dg21/"]

/-- Packed bitset 35 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask35 : Nat := sunMask% [
  "9g11/dg11/bfffff9ffffbg65/bg254/dg59/dg15/dg11/dg125/dfffffdg49/dfffffffffdg41/bffffbb",
  "g53/bg10/bffffffbg35/bg17/bg508/bfffffbg53/bfffffbg11/bg122/dg41/dg11/dg23/dg44/bfffff",
  "bg11/bffffffffdg35/dg14/bg29/bffffffffdg11/dfffffdg38/bffdg15/dg11/dg49/dg20/bffdfffff",
  "dg23/dg23/dfffffffffdfdg23/dg23/dg59/dfffffdg11/dg23/dfffffdg15/"]

/-- Packed bitset 36 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask36 : Nat := sunMask% [
  "bg11/bg17/bffffbfffffbg65/bg216/9g11/bg19/dfff9fdg15/9fffffffdfffffffffbg13/dfffbg155/",
  "dfffffdfdg23/dg23/dfffffffffdg41/bffffbbg17/bffffbg30/bg10/bfffffbbfffffbfffffbg23/bg1",
  "7/bg592/bffffffbffffbfffffbg11/bfffffbfffffbg35/bg23/bg14/dg27/bfdg11/dfffbfdfffffdg23",
  "/dg152/bffffffffdffbffffffffdfffffdg38/bg17/bg11/bdffffbg12/dfdffbg18/dg28/bffdfffffdg",
  "11/dffbffffffffdg23/dfffffdfffffdg11/dg35/dg59/dfffffdg35/dg17/dfff"]

/-- Packed bitset 37 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask37 : Nat := sunMask% [
  "ffffffbffffebg17/bffffeg18/bg23/bg13/7fffff7g231/df7ffcg20/dfffdf5ffdg20/5g11/dfffff5f",
  "ffffdffcffffffff7g117/dg11/df5g15/dfffffdf5g23/dg17/dfffff5g21/bg28/ebffffebg17/bffffe",
  "g18/bg11/bg10/eg14/7g47/7fffff7g23/7fffff7fffff7g129/bg47/bg17/bg247/7fffff7fffff5ffdg",
  "11/dffdfffff5ffdg44/7ffdff5fffff7g15/bffffeg17/efffffeg18/bffffeg29/ebg10/effffffff7ff",
  "fff5fffff5g14/dffffffbf5ffdffdfffffdfffbf5ffdbfdfffffffffbg13/5ffdff7g15/bg29/bg11/bg1",
  "3/7g29/7g14/effffffdg11/dg17/dfdffeffffffffdfffffdg35/dffeg20/7fffbffffe9f5ffdg11/c9fd",
  "ffeg18/9ffffcg26/dfff9f5g14/ddfffffdf5fffdf5g15/dfdfffff5g11/dfffffdg33/df5fffff7g20/e",
  "fffffcg11/dffdffefffffdffdfffffdg35/dffcg18/"]

/-- Packed bitset 38 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask38 : Nat := sunMask% [
  "g335/dg20/dfffffdffdg20/dg23/dffdg140/dg71/dg683/dffdg14/dfffffdg50/dffdg131/dfffffdg3",
  "5/dfffffdffdffdg23/dg161/dg11/dfffffdg71/dffdg11/dffdg53/dfffffdg14/dffffffffdg23/dg23",
  "/dg35/dg59/dfffffdg35/dg21/"]

/-- Packed bitset 39 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask39 : Nat := sunMask% [
  "ffffffbffffeg18/bffffeg294/dg25/dfffdfdg23/dg23/dffeg138/dfdg15/dfffffdfdg23/dg23/dg21",
  "/bg28/ebffffebg17/bffffeg30/bg589/dfffffdg53/dg21/bffffeg17/efffffeg18/bffffeg29/eg11/",
  "eg14/dfffffdg21/bfdg15/bfdfffffdfffffffffbg13/dg21/bg29/bg11/bg97/dffeffffffffdfffffdg",
  "38/eg29/edfdg14/edfdffeg18/dffffeg26/dfffffdg21/dfdfffdfdg15/dfdfffffdg17/dg35/dg59/df",
  "ffffdg35/dg21/"]

/-- Packed bitset 40 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask40 : Nat := sunMask% [
  "g11/eg23/eg62/7g233/7g23/dfffff5g23/5g17/7fffffdg143/5g23/7g23/dg23/5g56/eg23/eg590/7f",
  "ffff7g29/5g47/7g11/7g20/eg23/eg23/eg41/eg14/5fffff5g23/5g17/5g29/5g107/7g53/dffeg50/dg",
  "32/effdg17/dffeg23/eg26/dfffffdg23/dfffff5g17/dfffff5g17/dg35/7g26/eg20/dg53/dg21/"]

/-- Packed bitset 41 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask41 : Nat := sunMask% [
  "ffffffd999b9fb99bffbfbbbbbfbfb999dffb9b9b9ddddfd999fb9bbbfbffdddfdf99bb9999dbbbbfbbbff",
  "fffff99db999f9b99999fd9f99dbddddddfb999ffbbbbffbfbbb999dbf99b999ddddddb9df99bbbfbffddd",
  "dddddffd999d9bbbfbbbfffffff99d9999f99999999dg110/9d9ffffffffb9d9ffbbfbfbbffbf9b9dbf9db",
  "d9fddfddfb9bf9fbbbfbffdffdfd99f9ffddddffbffbffffffff99d9f9dfd9fffffff9f999dbd99fdff9b9",
  "dfbffbffbfbbf999dbf99b99dddfddd9f9f9dbbffbffdddddffffff9f9d9fbbfbbffffffff99ddd99f99d9",
  "999ffffdfdddfdffdffddddg12/dfdfffdffddddfdddddffffdg12/dfdfdddfdddg15/dfdddfffdddfffdd",
  "bf99f9bd99b9ff9db9ffbfbbffffffbf9fbfbdf9b9ffddfdbd9fbdffbfbffdfdfffd9fb9bd9dbfbffbbbff",
  "fffffd9db9bdf9b9ff9bbddffddddddfddffdfdg13/dddfffffffffddddfddddfdffffffffddddddddfdff",
  "dfddg14/dddddddfddddfdddd9f9999999d99fb9d99fbbbbbbbfbbbffffff99b99bfddddd999f9fbbbfbff",
  "dddddfffbbb999dfbg13/99dbf99f9d999999fffbbbbf999f9ff9f99fbfbbbfbfbfbfdffbff9b999ffdddd",
  "f99f99fbbfbffddddff99bd9f99d9bfbfbbbfffffff99fddfdfdfdffbbbf9ffd9999f9d9fffffffbfbbbbb",
  "fbbb9fffbfbbfbfbddffdddfff99ffffbffdfdddf9fb9999ff9bg13/9ff9999f99bfffbbfffbbbbbfbbfbf",
  "fbbfbffffffbffbbbbbbfbfbbg16/bbbfbffffffffbfbbbbbffbbbffbbbfffffffbbfbbffffffbbbfbfdff",
  "b99d9ff99fffffffffbfbbbfffb99fdbf99f99fddfddd99ff99fbffbffdfdfdf9fbf9bbffbfbbfbbbfffff",
  "ff9ff99d9f9f99ffd9dbf9f99d99f99ff9d99ffbfbbbbffbbf99dbf9dbd99dfdddd999f99bbbffffddfdfd",
  "99f99999f9fbbffbbfffffff99d9d99ff99df9ddd9f99f99b99fbfb99f9fbbbfbfbfbfbfb9dffffffffdfd",
  "ffdbbbffbbbbfffffddffdb9bfbffffffbffbfbfffffffb9df99bf9f99f99fddf9999g13/bffbbfffbfbd9",
  "fdbfd9bb99ddfdddd9df99ffbfbffdddddd99b9ffffffffbfbbffffffff99d99dffb99dd99fd9fdb999fdb",
  "f9fbdb99fbfbbbbbfbbf9ddfbf99fb99dfdfdd9bdfb9bbffbg13/9ddf9bbbfbbbfffffff9df9999fb99bbf",
  "bffbfbfbbbbbfbbfbfffbfbbffbbbffbbffffffbfbffbffffffbbbfbbbbbfbffffffffbbfbbbbffbbfbffb",
  "bfffffffbbffbfbffbbbbbfbg109/9f99f999f9f9fb99f9ffbbfbbbfffb99ffff9db9ffdddffd999ff9bbf",
  "ffffddffddd9bf9d99dfbbbfbfbfffffff99dff99f9fbf999fd"]

/-- Packed bitset 42 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask42 : Nat := sunMask% [
  "g23/bfbfffbfbg11/dg17/dfffffbfffffbfffbg19/9fff9fdg245/bg11/dfffffdffffffbfffffbffffdf",
  "ffffbdg10/bg11/d9g45/9fffffdfffffdg19/dfffffffff9fffffbg13/9fffffffff9f9fffffffffdfdff",
  "dg18/dfdfffdffffdffffffdg23/dg19/dfffffffffdg16/bffffffffbffbffffffffbffffffffbg14/bg3",
  "5/bffffffffbg50/dfffdddg10/ddfffdg24/ddffffdfffdg12/dffffdfffffdg18/ddfffffdg28/ddg23/",
  "dfffdg13/dfffdfffffdfffffbfbfffbfdfffff9fff9g29/df9fffffbfffbfffffff9fffffdfffdg12/bbg",
  "16/bfffff9fffffbbffffdfffffdg18/bfffddbg17/bfffffbg16/bffffbg17/bbbg24/bg10/bg10/bffff",
  "bfffffffbbfffffffffbbbg14/bg11/bbbfffb9fffff9bg10/9g18/bfffdbbfffffbfffbfffffffbfffffb",
  "fff9g12/dddg11/bfffbbffffffdfffbfffffdfdfff99bg15/dfffff9fffffbbg11/99g11/9g35/dg29/df",
  "ffffdg23/dg38/bfffffbfbfffffbfffbfffffffbdfffffbfffffdffffbdg22/b9ffffffff9ff9g11/dff9",
  "fffffffbfffbfbfffffddffff9fff9ffdfffffdg22/dfffbfbfffbffffffffdffffdfff9g12/bbg28/bfff",
  "fbffffffbg23/bbfffbfbfffbfffffffbfffffbfffbbbg118/bg13/bfffbfffff9dffff9dffffdddfff9dd",
  "g10/ddfffdfffffddffffbg12/d9ffffdfffffd9fff"]

/-- Packed bitset 43 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask43 : Nat := sunMask% [
  "g23/bfbfffbfbg11/dg17/dfffffbfffffffffbg19/bfff9fdg245/bg11/dfffffdg12/bg11/dg10/bg11/",
  "ddg87/bg19/bg23/dg23/dg59/dg26/bg29/bg59/bg67/dffffdg24/dfffffdfffdg23/dg18/ddg34/dg42",
  "/dg23/dg41/dg17/dfffffdg17/bg29/bg29/bg23/bfffffbg40/bbg24/bg21/bffffbg35/bg11/bbbfffb",
  "bfffff9bg29/bffffbffffffbfffbfffffffbfffffbfff9g31/bffffffdg58/99g77/dg29/dg38/bfffffb",
  "fffffffbfffbffffffffdg11/dffffbg23/b9ffffffffbffbg26/bfffffffdg41/dfffffffffbg13/dfff9",
  "g47/bg35/bfffffbg17/bg145/dg11/dfffffdg11/dg11/dg17/dfffffdfffffdffff"]

/-- Packed bitset 44 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask44 : Nat := sunMask% [
  "g23/bfbfffbfbg11/dg17/dfffffbfffffffffbg19/bfff9fdg245/bg11/dfffffdg12/bg10/bdg10/bg11",
  "/d9g45/bg31/dfffffffffbg19/9g23/dffdg20/dffffffffdg50/dg26/bg20/bffffffffbg14/bg44/bg5",
  "5/dg11/dffffdg24/dfffffdfffdg12/dg10/dg54/ddg23/dfffdg13/dg17/bfffffdfffff9g35/dfffffb",
  "g11/bfffffdg17/bg29/bg29/bg23/bfffffbg16/bffffbg17/bg26/bg10/bg10/bffffbfffffffbbg38/b",
  "bbfffbffffffbbg33/dbffffffbfffbfffffffbfffffbfff9g176/dfffffdg23/dg38/bfffffbfbfffffbf",
  "ffbg20/dffffbdg22/b9ffffffffbffbg26/bfffffffddffffdg39/bg14/dffffdfff9g13/bg33/bg35/bf",
  "bfffbg13/bfffbfbg118/bg17/bfffff9dffffbfffffddg17/ddfffdfffffddffffbg12/d9ffffdfffffd9",
  "fff"]

/-- Packed bitset 45 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask45 : Nat := sunMask% [
  "g23/bfffffffbg35/bfffffffffbg19/bfffbfdg257/dg18/bg10/bdg22/ddg45/9fffffdg25/dffffffff",
  "f9g19/9fffffffff9f9fffffffffdfdg21/dfdfffdg11/dg23/dg19/dfffffffffdg16/bg11/bg77/bg54/",
  "ddg11/ddfffdg24/ddg51/ddg34/dg42/dg15/bfffffffdfffff9g41/bfffbfffffffbg23/bg22/dffffff",
  "bffffdfffffdg18/bffffdg18/bfffffbg40/bbg24/bg21/bffffbg35/bg11/bbffffbbfffff9g30/bffff",
  "bffffffbfffbfffffffbg24/dg23/dg58/99g11/bg35/dg29/dg29/dg38/bfffffbfffffffbg24/dffffbg",
  "23/b9ffffffffbff9g26/bfffffffdfffffdg45/bg17/bg12/bg29/bg35/bg174/dg17/dg11/dg11/dg17/",
  "dg11/dffff"]

/-- Packed bitset 46 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask46 : Nat := sunMask% [
  "g23/bg77/9g278/bg11/dg23/dg45/9fffffdg25/dfffffffff9fffffbg13/9fffffffff9f9g11/dffdg18",
  "/dfdfffdffffdffffffdg23/dg19/dfffffffffdg16/bg20/bffffffffbg14/bg35/bffffffffbg54/dg13",
  "/dfffdg25/dg21/dg65/dg28/dg17/dfffffdfffffbfffffbg11/9g41/bg17/dg36/dg11/dfffffdg23/dg",
  "41/bffffbg44/bg21/bffffbffffffffbg26/bg11/bbffffbbfffffbg11/bg22/dbg10/bg32/dg15/bffff",
  "fffdfffbg11/9g17/dfffff9g19/9g11/bg65/dg68/bfffffbg11/bg14/bfffffdfffffdg23/9ffffffff9",
  "ff9g26/bg17/9g59/9g12/bg41/bg53/bg119/bg23/9fffff9fffffdfffff9g17/dfffffdg35/"]

/-- Packed bitset 47 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask47 : Nat := sunMask% [
  "g14/dg14/bfddffffdfffffdfffffdg11/ddg20/bffffffffdff9fdfff9fddg243/bbg10/9dbfffddffffb",
  "dffffbfbffffdfffffbdffffdfffffbg11/99g15/dffffdbdbffdff9ffdg12/9dffffddfffdffffffbffff",
  "fbffffffddfffffffff9g18/d9ffdfdfffd9d9ffffffffdffffffffdffdg12/dfdfffdffffdg30/dg19/df",
  "fdfffffddg13/bffbffbffbffbfffffffffbfbfffbffffbffffffbfffffffbg15/bg19/bffffffffbfffff",
  "fdfffffdfdg34/dfffffdg11/ddfffdfdffffdg17/ddffffdffffdfdg118/dfffdfffff9fffffbfbfffbfd",
  "fffff9fff9g29/dfbfffffbfffbfffffffbfffffdfffdffffffdffffdbbfffdg12/bfffff9fffffbbffffd",
  "g24/bfffddbg17/bfffffbg16/bfbffbg12/bffffbg24/bfbg10/bg15/bfffffffbbffbffffffbbbg10/bg",
  "15/bbbfffbfbffffbbg10/bg22/dbbfffffbfffbfffffffbfffffbfff9bg12/bbfffffbfffffffffbbg10/",
  "bfbfffffffffbg23/bffffffbg11/bbffffbg15/dfbbffffbfff9fbbffbfbfffbg26/bfffffdg20/bfffff",
  "ffbfff9fbfff9ff9g26/bfffffbf9fffffbbffbfdfffffddfffffbfffffdffffbdg22/99ffffffffbfd9ff",
  "fdffffdffffffffdffdfbfffbbbffff9ddfff99ffffdfdfffbfdg21/9dfffbg14/dff9f9fff9bbg11/bfff",
  "bfbfffbfbfffbg32/bg16/bfffbfbfffbffffffffbffbfbfffbfbbg118/dfffffb9fffffbffffbfffff9ff",
  "fffdfffffddfffffdg10/ddg10/9fffffbg11/99ffff9fffff99fff"]

/-- Packed bitset 48 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask48 : Nat := sunMask% [
  "g43/dg17/dg39/9g247/bg11/dfffffdg17/dfffffbdffffdfffffbg11/d9g45/bg41/bg40/dg26/dfffff",
  "fffdg50/dg47/bffffffffbg14/bg35/bffffffffbffffffdg65/dg156/dg17/bfffffdfffff9g41/bg11/",
  "bfffffdg17/bg29/bg29/bg23/bfffffbg16/bffffbg17/bg26/bg26/bfffffffbbg10/bbg26/bbbfffbfb",
  "ffffbbg33/dbffffffbfffbfffffffbfffffbfff9g119/dg11/dg44/dg38/dffdg26/bfffffbfbfffffbff",
  "fbffffffffdfffffbg10/bg23/b9ffffffffbffbffffffffdg13/bfffbfbfffffddffff9ffffffdfffffdg",
  "26/bg14/dffffdfff9fbg11/bg71/bg17/bfffffbg143/dfffffdfffffddfffffdg10/ddg28/d9ffffdfff",
  "ffd9fff"]

/-- Packed bitset 49 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask49 : Nat := sunMask% [
  "g43/dfffffdg11/dg35/dfffbg314/dg15/dfffffbg23/9g41/9g65/dfdfffdg55/dg45/bfffffbg64/bg2",
  "53/dfffffdg59/dg249/bfffffbg53/bg17/bg170/bfffffdg20/bg17/bff9g26/bfffffbfdfffffffffbf",
  "dfffffddg40/dfffffffffbfddg26/bfffffffddffffdffffffdfffffdg22/dg18/dffffdg33/bg59/bfff",
  "fffffbg11/bg155/dfffffdg11/dg29/9g11/9fff"]

/-- Packed bitset 50 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask50 : Nat := sunMask% [
  "g101/9g258/dfffffdfffffbfffffffbg11/dg23/dg29/dg15/9fffffdg25/dfffffffff9g19/9ffffffff",
  "f9f9g17/dg15/dfdfffdffffdg50/dg35/bg11/bg23/bg35/bffffffffbg233/dfffffdfffffbfffffbg11",
  "/9g41/bg17/dg36/dg11/dg29/dg41/bg49/bg35/bg38/bfffffbffffffbg11/bg22/dbg10/bg149/dg11/",
  "bg32/dg20/bg17/9ffdg26/bfffffbg11/bg14/bfffffdfffffdg23/9ffffffffbff9g26/bffffffffdg11",
  "/dg47/dg323/bg11/bfff"]

/-- Packed bitset 51 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask51 : Nat := sunMask% [
  "g14/dg17/dg50/bg17/bffdg255/dfffffdfffffbfffffbfbg11/dg23/dg45/dfffffdg35/dg29/dg19/dg",
  "15/dfdfffdg55/dg45/bfffffbg11/bg23/bg28/bg245/bfffffbg53/bg54/dg11/dg29/dg41/bg17/bg31",
  "/bg35/bfffffffffbfbg26/bfffffbg53/bg48/bg11/bg11/bg23/bg64/bg26/bfffffdg20/bg17/bff9g2",
  "6/bfffffbg32/dg29/dffffffffbffdg26/bbfffff9fdfff9fffffdg49/dfffffffffbg16/bg11/bg53/bf",
  "ffffbffffffffbffffffffbffbg203/bg11/bfff"]

/-- Packed bitset 52 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask52 : Nat := sunMask% [
  "ffffffffd9fbffd9fffffbfbfffffffffdg11/dg25/bfffffbg21/9fbffddg17/9g11/bg11/9fffffdg53/",
  "9fbfffbg140/dfddffdfffffdfffffbfffffffbg11/9ffffffdg16/ddffdffdg22/9bg11/bff9fdg29/dff",
  "fffffff9ffffffffbg10/9fff9ffbff9f9bffffffffdfdfffffddg14/dfdfffdffdffdffdffdg23/dffdg1",
  "6/dfffffffffdg14/bfbffbffbfffffbg15/bg16/bg14/bg11/bffffffffbffffffbfbffbbg50/dg13/dff",
  "fdg25/dfffffffffdfdfffffffff9ffdffffbdfffffbg14/9fb9fffffdffbfffffffbffffffdffffffff9f",
  "fdg17/dfffff9ffbfbbg11/dfffffffbfffbfbfffffbfffffffff9g31/bfffdfffffbfbg15/dfffffbffff",
  "ffffdffdfbg11/bfffbfbdffffffffbffdfffffdg14/dffffffffdffffbg18/dff9fbfffbg19/bg12/bg41",
  "/bffffbfffffbffffffffbg26/bg11/bfffffb9ffdff9ffbffffffff9g14/dffffffffbg10/bg12/dff9g1",
  "6/dfffff9g17/ddffffbdfffffdffdg17/df9fffdg19/9dffdfffffffbg12/9ffffdbfbfffffffffbfbffd",
  "dg28/dg18/bfbfffffffffdg37/bfffffbg26/bfffffddffff9g12/bg10/9dfffffffbff99g11/bg11/bfb",
  "g15/bg41/bfbg21/bffffffffbg29/bg11/bg53/bg119/9ffbfbfffbfbg11/b9fffff9ffbffdfffff9g17/",
  "dfffffdffffbfffbfbg12/dffffbfffbff"]

/-- Packed bitset 53 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask53 : Nat := sunMask% [
  "ffffffffdg95/dg249/dfffffdfffffdfffffbfffffffbg11/dg23/dg29/bg15/9g31/dfffffffff9g19/9",
  "fffffffff9f9fffffffffdfdg21/dfdfffdfffffdfffffdg23/dg19/dfffffffffdg16/bfffffbfffffbg4",
  "7/bg84/dg13/dfffdg25/dfffffffffdfdg39/dfbfffffffffbg23/9g52/bfffffbfffffbg41/bg11/bg54",
  "/dg11/dfffffdg23/dg65/bg88/bg11/bfffffbbfffff9g11/bg23/bg10/bg32/dfffffbg17/dfffffbg53",
  "/9g11/bg35/dg29/dg68/bfffffbg26/bfffffdg29/9g11/9g26/bg59/bg30/bg29/bg11/bg275/"]

/-- Packed bitset 54 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask54 : Nat := sunMask% [
  "ffffffffdffbg11/bg53/bg23/bffdg249/dfffffdfffffdfffffbfffffffbg11/9g23/dg29/9g15/9g31/",
  "dfffffffff9g19/9fffffffff9f9g11/dfffffdg15/dfdfffdg11/dg43/dg29/bffbfffffbg32/bg14/bg2",
  "0/bffffffffbg54/dg13/dfffdg25/dfffffffffdfdg128/bfffffbfffffbg41/bg11/bg54/dg11/dfffff",
  "dg23/dg65/bg41/bg19/bg26/bg11/bfffffb9fffff9g11/9g23/bg10/bg32/dfffff9g17/dfffffbfffff",
  "ffffdg17/dfffffdg19/9g11/bg20/bg11/bffdg29/dg20/bg47/bfffffbg26/bfffffdfffff9g23/9ffff",
  "ffffbff9g117/bg29/bg11/bg173/9g23/9fffff9fffffdfffff9g17/dfffffdg35/"]

/-- Packed bitset 55 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask55 : Nat := sunMask% [
  "ffffffffdg95/dg249/dg11/dfffffbfffffffbg11/dg23/dg29/dg15/dfdg29/dfffffffffdg19/dfffff",
  "ffffdfdfffffffffdfdfffffdg15/dfdfffffffffdfffffdg23/dg19/dg26/bfffffbfffffbg47/bg11/bg",
  "17/bg54/dg13/dfffdg25/dg11/dg128/bfffffbfffffbg41/bg11/bg35/bg11/bfffffbdg11/dfffffdg2",
  "3/dffffbg23/bg36/bg61/bg26/bg11/bfffffb9fffffbg11/bg23/bg10/bg38/9g17/dg15/dg19/dfffdg",
  "19/9g11/bg17/dg17/dg98/bfffffbg26/bfffffdfffff9g23/9ffffffffbff9g117/bg29/bg11/bg178/b",
  "fffffbg11/bg47/bfffffbg17/bffffff"]

/-- Packed bitset 56 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask56 : Nat := sunMask% [
  "ffffffffddfbfffdfffffffbg21/dg53/dfbffdg249/dfddffdfffffdfffffbfffffffbg11/9ffffffdg16",
  "/dfffdffdg22/dg17/dg29/dg29/dfffffffffdfdg11/dfffffdg17/dffffffdfffffdg29/dg16/dg29/bf",
  "fbfffffbg32/bg14/bg11/bffffffffbffffffffbffbg236/bfffffbfffffbfffffffffdg31/bfffdfffff",
  "ffbg15/dg17/dfbg11/bfffffbdg11/dfffffdg28/bg18/dffdfbg36/bg41/bg19/bg38/bfffffb9ffdff9",
  "g11/9g14/dffffffffbg10/bg12/dffdg22/bg30/dffdg43/bg11/bg12/dfffffffbg11/bffddg28/dg20/",
  "bg47/bfffffbg26/bfffffddffff9g23/9ffffffffbff9g117/bg29/bg11/bg53/bg119/bffffbg17/bbff",
  "fffbg11/bg28/bfffffbg17/bffffff"]

/-- Packed bitset 57 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask57 : Nat := sunMask% [
  "ffffffffd9fbffd9fffffbfbffffffffdg11/ddg17/dg13/bfffbfbg17/bffddg16/9bffffbffffffbfbff",
  "dfffffbbffffdfffffffdfffbfffffdfdfffdfffffffdffffbg18/dfff9bdg123/9dg14/9f9dffdfffffdf",
  "fdffbfffffbfbg11/9ffffffdg16/ddffdffdg22/dg15/dfdfffdg25/dfdg11/dg15/dfffdfffdfdfdg125",
  "/bffbffbg11/bfffbffbffffffffbfffffffbg14/bbg10/bffffffffbffffffbfbg239/bfffbfbfffffbff",
  "fffffff9g30/dbfffdfbfffbfbg15/dfffffbffffffffdffffbg11/bfffbfbdffffffffbffdfffffdfffdg",
  "17/dffffffbg18/dff9fbfffbg32/bfbg39/bg19/bg36/bfbfffffb9ffdff9ffbfffffdff9fffdg10/dfff",
  "fffffbffffffffbfbg12/dff9ffbg13/dfffff9dffffffffbfffffffddffbfbddfdfddff9g17/dfffdffff",
  "fdg15/9dffffffdg15/d9fffff9fbfffffffffbfbffddg10/dg17/dg18/bfbfffffffffdfffff9fbffdg26",
  "/bfffbfbffffffffbfdg11/dfffbfffffdddfff9fdg10/bg10/9dfffffbdbff99ffffffff9fdbg11/bffbf",
  "ffff9fdfff9ffbdfdfffffdfffffbg37/dfffdfffdfbffbffffffffbg13/bg27/bg19/bg23/bfffffffffb",
  "fbg117/9ffffbg12/bfffff9g11/dfffff9fffffbg11/dg10/bfffbfbffffffffbfffdffbfbffbbff"]

/-- Packed bitset 58 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask58 : Nat := sunMask% [
  "ffffffffdffbg11/bffffffffdg68/bffdg249/dfffffdfffffdfffffbfffffffbg11/9g23/dg29/dg15/d",
  "g31/dg29/dfffffffffdfdg125/bffbg38/bg14/bg20/bffffffffbg239/bfffffbfffffbg41/bg11/bg35",
  "/bg11/bfffffbdg11/dfffffdg28/bg18/dffffbg78/bg19/bg38/bfffffb9fffff9g11/9g23/bg10/bg12",
  "/dg19/dfffff9g17/dfffbfbfffffdfff9g43/9g32/bg11/bg14/dg17/dg20/bg20/dg26/bfffffbg26/bf",
  "ffffdfffff9g23/9ffffffffbff9g117/bg41/bg53/bg119/9ffffbg18/9g11/dfffff9g17/dg10/bfffff",
  "bg12/dffffbffffff"]

/-- Packed bitset 59 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask59 : Nat := sunMask% [
  "ffffffffdffbg11/bffffffffdg50/bg17/bffdg233/dg15/dfdfffdfffffdfffffbg19/9g23/dg29/dg15",
  "/dfdfffdg25/dg29/dfffffffffdg130/bg18/bg11/bg34/bg257/bfffffbfffffbg41/bg11/bg35/bg11/",
  "bfffffbdg11/dfffffdg28/bg18/dg41/bfbg59/bg38/bfffffbg53/bg60/bfffffdfffff9g17/dg58/bg1",
  "1/bg14/dg17/dg20/bg17/bffdg26/bfffffbg32/dg29/dffffffffbffdg33/dfffffdfffffdfffffdg47/",
  "dg31/bg47/bg23/bg11/bg122/bg80/bffffffffbffbfff"]

/-- Packed bitset 60 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask60 : Nat := sunMask% [
  "ffffffffddfbfffdfffffffbg77/bffdg55/dg47/dfffffdg123/ddg14/dfddffdfffffdfffffbg19/9fff",
  "fffdg16/ddffdffdg22/dg17/dg29/dfdg11/dg15/dfffffffffdfdg125/bg41/bg35/bg270/dg35/dg23/",
  "dg19/bg11/bfffffbdg11/dfffffdfffdg24/bg18/dffdfbg36/bg41/bg19/bg38/bfffffb9ffdff9g11/9",
  "fffdg19/bg10/bg12/dffdg22/bdg22/bdfffffdffdg27/dg15/bdffffffdg16/dfffffffbg11/bffddg10",
  "/dg17/dg20/bfffffffffdg10/dg26/bfffffbg10/dg11/dfffbfffffdddfff9g23/9dffffffdbff9g43/d",
  "g59/dg13/bg41/bg19/bg23/bfffffffffbfbg117/bffffbg18/bg17/bfffffbg22/bfffffbg24/"]

/-- Packed bitset 61 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask61 : Nat := sunMask% [
  "g23/bffffffffdg11/dg38/bg17/bffdg32/bg200/9g15/9fffffdfffffdfffffbg43/dfffdg25/dg17/dg",
  "29/dg29/dfffffffffdg149/bg11/bg314/dg35/dg23/dg31/bfffffbdg11/dfffffdg28/bg18/dffffbg3",
  "6/bg61/bg38/bfffffb9ffdff9ffffffffdff9g34/bg12/dfffffbg20/dg23/dffdffdg47/dg29/dg28/dg",
  "38/bg20/dg26/bfffffbg32/ddffffdg23/ddfffffffbffdg51/dg47/dg310/bg24/"]

/-- Packed bitset 62 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask62 : Nat := sunMask% [
  "8ff9f68f00f28f0ff6ff40f38f44f68f00fa8f88facf10ffcf28f3cfc7f78f4cf2cf4ffbffffffff32f2ff",
  "93f3ef00f68ff0fa9f11f38ffaf69ffbf3cff7f6fffaf38ff3f28ff2fe8ffafadff3ff8ffafb9ffaf28ff2",
  "f2cffffffffef6cff3f6fff7f7bff2f6cff6f7cff3ff8ff8ff8f00ff8f0fffff98ff8f50ff8f0fff8f08ff",
  "cff0ff8ffaff8f02ffaf62ffcf0ffffffcffcf62fffffbffaf02ff8ff8ff8f00ff8ffbf68f22f28f8bfbff",
  "02f3ffffffbf13f38f1af2df22ffaf2bff8f02ff8fc2f2ff8ffbfffef2ffffffff93f3af8afefff2f2ffff",
  "ffcff8f78f04f28f01f2ff01f38f40f28f80f28f88f2ff00ffaf2af38f06ff8f4ff3ef2ff3fffdf3cfaafa",
  "ff9bf3ef00fefff8f28f2ff2cffef6cfc4f6cf4ff6ffcfffffffffcf45f6cf4cfedf57ffcf4cf7cff7f6cf",
  "cffeef6ff7fffcf6cf66f6ffdff7ef44f6cff4f7ef66f6bffbf7fffffffff3f2fffbffaff2f2aff2f2affa",
  "ffffffffaffaf3aff2f2fff2f2effffffffef6eff6f2fff3f3bff3f7eff2f2effaf2bfffffbf33ffbf3fff",
  "ff33ffbf73ffff33g11/3ffbffbffbf3fffff77ffff3g11/33fffff7ffbfb3fffffbffbf33g113/df6ff23",
  "f2ffe5f2ff21f3ff63f2ff21f6ff29faff2fffff2ff3ff23faffe1f2fffff3fffdf6ff23f2ffb3f3ff21f6",
  "fff1f2ffa1f2cffaf6fffff2eff3f2fff2f3cff2f2cff2f2effafacfffffcffbf3dff2f2cff2f2efffffff",
  "fef2dff2f3fff3f3eff2f6cff2facff2f29ff9f79f00f28f09f2fff4f78fc0f2af00feffccf6cf00ffafaa",
  "fb9f42f28f40f2ff8ffbfffcf6cf62f2ff93f7af88ffcff4ff8f00f2fffbf7ff77g10/11f3ff71f3ff11f3",
  "ff19fbff99ffff19f3ff13f3g11/7fffff3ffbbfbffd3f3ff33f7fffff3ff15f39ff9f78ff0f2cff1f2fff",
  "0f3aff8fa8ff0f28ff8f2cff1ff9ff9f38ffff28ff0f2cffff7fffcf2fff2f2fff3f3aff0f6aff0f2cff4f",
  "68ff8f68f04ff8f09f3ff20f7ffc8faffffff8f08f2cf00ff8ff8f38f02f28f40fafffffffffef2cf22faf",
  "f9ff3aff2f68ff0f28ff2f28ff8f6cf64f6fffffffff0fb8f60fa9f40f28f4ff2cfc8ff8f48f38f42f2ff4",
  "0f2cf6ff3ffffffff67f2ffd7f7aff0f68ff0f2af52f29ff9f7afaafa8f89faff01f38f40f28f00f28ff8f",
  "2cf00ff8f09f38f8affff51f3g11/3ffffffff9bfbbf11ff8ff0f28ff0f2cff8f6ef23facf23f2ff20f3ff",
  "62f2cf24f2ffffffcf20ffef28f3cf22f2fff8facf2ff3fffff2cf32f2ffb7f3ff31f7eff0f2efa8fadff9",
  "ff9f1fff9f11ffff91ff9f51ffbf15ff9f19ffdf1fffbf7bffbfdbffffffffdf1ffffffdffdf73g10/11ff",
  "9ff1ffff11fffffff6ff40f2ffffffff00f3ff40f2ff00f2ff28f2ff00ffff08f3ff02faff41f2ff0fffff",
  "fcf6fffafaffd3f3ff01f6fffff2ff00f6"]

/-- Packed bitset 63 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask63 : Nat := sunMask% [
  "9fffffdfdffb9fdfffffffffbfffff9fdffbffdffbdfdfffffffffdfdfffffdfffdfdg14/bffdffbffdfff",
  "dffffb9fdffbg216/9g11/9f9g17/9fff9f9fffdfffffbfffff9f9g29/9fffffdg15/dfffff9fffff9g11/",
  "bfffff9g17/bfffff9g23/dg23/9g17/dfdg15/dfdfffdfdg15/dg31/dfffffdfffdg28/bg12/bffffbbg1",
  "1/bg34/bfffffbbg16/bbfffffbfbfffbg11/bg23/bfffffbfbg35/bfffffffffbfbg458/bfffffbg53/bf",
  "ffffbg11/bfffffbg11/bfffffbffffffbffffbfffffbbffffbffffffbg28/bg12/bg10/bffffffbffffff",
  "fdfffbffffbg11/bffffffbf9ffbffdfffbfffffbf9fffffdg14/bfffffbff9ffbbg10/bfffffbg23/bfff",
  "ffbffffffffdffbffffffffdfffffdfffffdg23/dg14/bffdfffdg11/dfdffbfffffbfffffbdfdfffdffff",
  "fdfdfffffdfffdg31/dffbffdg14/bdg10/bdfbffbfffffbffffffdfbffbffffffdg23/dg11/dffffbffbf",
  "fbffbg11/bffbffffffdfdg23/dfffffdfffdfdg11/dg11/dfffffffffdg13/dg26/bg11/bg11/bfffffbf",
  "fdfffffdfffff9fffffdg23/dffbff9ffffffffbff9fff"]

/-- Packed bitset 64 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask64 : Nat := sunMask% [
  "g41/bg59/bg222/9g35/9fdfffdg11/bg37/dg15/dg11/dg17/dg107/dfffffdfdg53/dfffdg41/bfffffb",
  "g53/bg16/bbg53/bg508/bfffffbg53/bg17/bfffffbg11/bg12/bffffbg11/bg35/bg23/bffffffbg53/b",
  "fffffffdg20/bg17/bfffffbg23/bfffffbg11/bffffffffdg50/bffdg26/bffffffffdg11/dfffffdg41/",
  "dg14/bg11/bg11/bg59/bg23/bg152/dfffffdg11/dg29/dg11/dfff"]

/-- Packed bitset 65 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask65 : Nat := sunMask% [
  "9g11/9g17/9ffffbfffffbg12/dg11/dg16/bg12/dg10/bg216/dg31/dfffdfdg15/dg31/dg21/dfffffdf",
  "ffffdg17/dg23/dg65/dfdg15/dfffffdfdg47/dfffffdfffdg41/bffffbbg46/bffffffbg16/bg563/bff",
  "fffbg59/bg17/bg11/bfffffbg11/bfffffbfffffbg59/bg14/dfffbg23/bfdffbg12/bfdfffffdg23/dff",
  "bg11/bfffffbg23/bfffffbffffffffdffbffffffffdg35/dg17/dg122/bdffffbfffffbffffffdffffbg4",
  "7/bg23/bffffffdfdg23/dfffffdfffffdg11/dg11/dg23/dg101/dg21/"]

/-- Packed bitset 66 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask66 : Nat := sunMask% [
  "g12/9g17/9g10/bdg40/bg12/dffffb9g257/9fffffdfffffbfffffbg65/dg17/dg71/dg35/dfffffdg59/",
  "dg28/bg12/bfffffbg11/bg34/bffffffbg580/bfffffbg53/bg35/bfffffbg11/bffffffbffffbffffffb",
  "g52/bg23/bg11/bg53/bg17/bg29/bfffffbg11/bg59/bg125/bfffffbfffffbg59/bg143/bg89/bffffff"]

/-- Packed bitset 67 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask67 : Nat := sunMask% [
  "g41/bg41/bg17/bfffffbg623/bg23/bg563/bfffffbg53/bg23/bg11/bfffffbg11/bg11/bg59/bg47/bg",
  "14/bg44/bfffffbg23/bfffffbg11/bg185/bfffffbfffffbg59/bg20/bffbg149/bg14/bg44/bffbfff"]

/-- Packed bitset 68 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask68 : Nat := sunMask% [
  "ffffffbf3ffeg18/bfbffafffffbg23/afffffbg11/ag11/effffffff3ffbg222/df7fffdg23/df7g15/df",
  "ffffdg34/efffffeg17/efffffeg65/eg11/efffffefffffedg11/df7g15/dfffffdf7fffff7g15/dg31/7",
  "fffdg11/bg29/bffffabg17/bffffafffffbg17/bg23/ag378/dfffffdg17/dg145/7g14/bfffffbffbfff",
  "ff7ffbffbg11/3g47/3ffbbfffffbffffafffffbfffffbg11/abffffbg12/bffffag35/ebffffag11/edf7",
  "fff9f3g21/9f7ffbff3fffffffff9fbffag26/bfffffffff9ffffafffffbbg22/bfffffbffffffbf7ffbg1",
  "2/bg49/7ffbdg16/effffffdg11/dg55/7g14/efffffefffffadfbffafffffbfffffbdfbffaffffffffbg1",
  "4/affffffdg11/dffffbg17/effbffaffffffdf7fffdf7g23/7fffff7g47/7fffdfffffff7ffffffffefff",
  "ffeg20/bffafffffbffbg11/bffag35/efffffaffbffe"]

/-- Packed bitset 69 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask69 : Nat := sunMask% [
  "ffffffbg23/bffffbfffffbg41/bg20/7ffbg222/df7g27/df7g177/dg11/df7g15/dfffffdf7fffff7g51",
  "/dg41/bffffbbg17/bffffbg23/bg23/bg563/bfffffbg77/bffffffbffffbfffffbg17/bbffffbg12/bff",
  "ffbg41/bg14/7fffbf7g21/bf7ffbff7fffffffffbffffbg41/bfffffbg23/bfffffbffffffff7ffbg62/7",
  "fffdg23/dg11/dg82/bdffffbg12/dffffbg23/bffffffdg16/bg23/bffffffdf7fffdf7g23/7fffff7g47",
  "/7g11/7g38/bfffffbg59/bffffff"]

/-- Packed bitset 70 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask70 : Nat := sunMask% [
  "g11/eg23/afffffbg23/eg17/ag23/bg224/7g29/7g56/eg134/7g23/7g104/eg23/ag23/bg23/ag548/7g",
  "32/bg65/bg11/bfffffbg17/afffffbg17/ag41/eg14/7fffff7g23/7ffbg17/bg41/bfffffbg38/7ffbg6",
  "5/bg107/eg11/afffffag17/ag23/ag47/affffffff7fffff7g23/7g53/7g20/efffffeg23/ag59/eg11/e"]

/-- Packed bitset 71 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask71 : Nat := sunMask% [
  "ffffffffbg23/bffbfffffbg41/bg20/bffbg599/bg47/bg563/bfffffbg77/bg11/bfffffbg23/bg59/bg",
  "47/bffbg11/bffbg26/bg14/bfffffbg23/bfffffbg11/bg185/bffbffbfffffbg35/bg23/bg23/bg143/b",
  "fffffbg14/bffbg41/bffbfff"]

/-- Packed bitset 72 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask72 : Nat := sunMask% [
  "ffffffdffdfbg11/bffffff9fffff9ffdfbdfffffdg14/dffdg16/bg12/dffffb9ffffbg11/bg17/bg11/b",
  "g72/dfbfffffbfffffbg11/bfffdfbdffdffdffdfffffffbg11/bffffffdffdg13/bfffdg47/dfffffdg71",
  "/dg29/dg41/dg23/dg130/bg12/bfffffbg11/bg34/bg255/dg17/dfffffdg59/dg19/bg11/bfffffbdg10",
  "/bdfffffdg47/dffffbfffffbffffff9fbdfffffdg14/bfbdfffffdffdfbdffffffffbffffffffdg11/dg1",
  "6/bffffffdff9fbg26/bfffffbfffdfffffdfffffdg37/bg23/bg11/bfffdfbg11/bfffdff9ffdfbdffdff",
  "bg17/dg16/bfffffffffdfffffffbg15/dfffffdg23/dg43/bg15/dfbfffffbg23/bfffffbg11/bfffdg17",
  "/dg19/bfffffffffdfffffffbg36/dg11/dfffffdg67/bffbfffffbffbffbg26/bg17/bffbg11/bfffffff",
  "fbffffffffbffbffbg119/bg29/bffffffffbfffffbg11/bg14/bffffffffbg11/bfff"]

/-- Packed bitset 73 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask73 : Nat := sunMask% [
  "g11/bg11/bg59/bg17/bg1118/bg59/bg11/bg26/bfffffbg53/bg35/bfffffbg11/bg53/bg17/bg89/bg1",
  "7/bg29/bfffffbg71/bg125/bfffffbffbffbg59/bffffffffbg11/bg122/bg44/bg35/bg11/bfff"]

/-- Packed bitset 74 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask74 : Nat := sunMask% [
  "g23/bg17/bg41/bg17/bfffffbg1112/bg11/bg59/bg26/bfffffbg53/bg23/bg17/bg11/bg11/bg59/bg8",
  "9/bg17/bfffffbg23/bfffffbg11/bg59/bg131/bffbffbg59/bg23/bg149/bffffffffbfffffbg47/bfff"]

/-- Packed bitset 75 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask75 : Nat := sunMask% [
  "g30/bfffffbg26/dg19/bg17/bg35/bg92/bg21/dffdffdffdffdfffffffbg11/bffffffdffdg65/dfffff",
  "dg143/dg23/dg149/bg11/bg314/dg59/dg38/dg11/dg95/bg71/dg28/bfffffbfffdfffffdfffffdg37/b",
  "g39/dg13/bffffff9ffdffdffdffbg17/dg16/bfffffffffdfffffffbg21/dg67/bg15/dfbg29/bfffffbg",
  "33/dg29/dfffffffbg36/dg17/dg331/bg26/bffffffffbg11/bfff"]

/-- Packed bitset 76 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask76 : Nat := sunMask% [
  "g137/bg1181/bfffffbg53/bg23/bg29/bg71/bg89/bg47/bfffffbg53/bg17/bg386/bg47/bfff"]

/-- Packed bitset 77 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask77 : Nat := sunMask% [
  "g32/bg11/bg41/bg17/bg32/bg11/bg23/bg405/dg11/dg23/dg17/dfffffdg575/dffffbdfffffdffffbf",
  "ffffbg24/dg23/dffffbg26/bfffffbfffffbfffffffffdfffffdg31/bg23/bg17/bg23/bg17/bg41/bg26",
  "/bg18/dfbffbdfffffdffffbffbg39/dfffffffbg23/bfffffbg11/bg23/bg17/bg17/bg128/bffbffbffb",
  "fffffffffdg11/dfffffdfffffffbg11/bg11/bffbg12/dfffffffbg14/bg17/bg11/bg59/bg30/dffffbf",
  "fbfffdfbffffffffbfffffbffbg33/dg10/bfff"]

/-- Packed bitset 78 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask78 : Nat := sunMask% [
  "g32/bg11/bg59/bg1115/bg11/bg59/bg26/bfffffbg53/bg23/bg17/bg23/bg59/bg50/bg11/bg50/bg23",
  "/bfffffbg11/bg23/bg167/bfffffbg47/bg11/bg23/bg149/bffffffffbfffffbg47/bfff"]

/-- Packed bitset 79 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask79 : Nat := sunMask% [
  "g32/bg53/bg17/bg1127/bfffffbg53/bg263/bg11/bg281/bg233/bg17/bfffffbg47/bfff"]

/-- Packed bitset 80 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask80 : Nat := sunMask% [
  "g137/bg1181/bfffffbg53/bg23/bg101/bg137/bfffffbg53/bg17/bg254/bg11/bg113/bfffffbg47/bf",
  "ff"]

/-- Packed bitset 81 in the quad geo1r01neg z certificate. -/
noncomputable def certificateQuadGeo1R01NegZMask81 : Nat := sunMask% [
  "g1220/bdg10/bg54/dffffbg48/dg214/bg11/bg300/dg11/dfffffdg47/dg22/bg17/bg11/bg59/bg53/b",
  "fffffbg47/bfff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R01NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R01NegZMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R01NegZMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R01NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R01NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R01NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R01NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R01NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R01NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R01NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R01NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R01NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R01NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R01NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R01NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R01NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R01NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R01NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R01NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R01NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R01NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R01NegZMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R01NegZMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R01NegZMask23
private noncomputable def m25 : Nat := certificateQuadGeo1R01NegZMask24
private noncomputable def m26 : Nat := certificateQuadGeo1R01NegZMask25
private noncomputable def m27 : Nat := certificateQuadGeo1R01NegZMask26
private noncomputable def m28 : Nat := certificateQuadGeo1R01NegZMask27
private noncomputable def m29 : Nat := certificateQuadGeo1R01NegZMask28
private noncomputable def m30 : Nat := certificateQuadGeo1R01NegZMask29
private noncomputable def m31 : Nat := certificateQuadGeo1R01NegZMask30
private noncomputable def m32 : Nat := certificateQuadGeo1R01NegZMask31
private noncomputable def m33 : Nat := certificateQuadGeo1R01NegZMask32
private noncomputable def m34 : Nat := certificateQuadGeo1R01NegZMask33
private noncomputable def m35 : Nat := certificateQuadGeo1R01NegZMask34
private noncomputable def m36 : Nat := certificateQuadGeo1R01NegZMask35
private noncomputable def m37 : Nat := certificateQuadGeo1R01NegZMask36
private noncomputable def m38 : Nat := certificateQuadGeo1R01NegZMask37
private noncomputable def m39 : Nat := certificateQuadGeo1R01NegZMask38
private noncomputable def m40 : Nat := (sunMask% ["g365/dg47/dg899/dg23/dg47/dg185/dg281/dg306/"])
private noncomputable def m41 : Nat := certificateQuadGeo1R01NegZMask39
private noncomputable def m42 : Nat := certificateQuadGeo1R01NegZMask40
private noncomputable def m43 : Nat := certificateQuadGeo1R01NegZMask41
private noncomputable def m44 : Nat := certificateQuadGeo1R01NegZMask42
private noncomputable def m45 : Nat := certificateQuadGeo1R01NegZMask43
private noncomputable def m46 : Nat := certificateQuadGeo1R01NegZMask44
private noncomputable def m47 : Nat := certificateQuadGeo1R01NegZMask45
private noncomputable def m48 : Nat := certificateQuadGeo1R01NegZMask46
private noncomputable def m49 : Nat := certificateQuadGeo1R01NegZMask47
private noncomputable def m50 : Nat := certificateQuadGeo1R01NegZMask48
private noncomputable def m51 : Nat := certificateQuadGeo1R01NegZMask49
private noncomputable def m52 : Nat := certificateQuadGeo1R01NegZMask50
private noncomputable def m53 : Nat := certificateQuadGeo1R01NegZMask51
private noncomputable def m54 : Nat := certificateQuadGeo1R01NegZMask52
private noncomputable def m55 : Nat := certificateQuadGeo1R01NegZMask53
private noncomputable def m56 : Nat := certificateQuadGeo1R01NegZMask54
private noncomputable def m57 : Nat := certificateQuadGeo1R01NegZMask55
private noncomputable def m58 : Nat := certificateQuadGeo1R01NegZMask56
private noncomputable def m59 : Nat := certificateQuadGeo1R01NegZMask57
private noncomputable def m60 : Nat := certificateQuadGeo1R01NegZMask58
private noncomputable def m61 : Nat := certificateQuadGeo1R01NegZMask59
private noncomputable def m62 : Nat := certificateQuadGeo1R01NegZMask60
private noncomputable def m63 : Nat := certificateQuadGeo1R01NegZMask61
private noncomputable def m64 : Nat := certificateQuadGeo1R01NegZMask62
private noncomputable def m65 : Nat := certificateQuadGeo1R01NegZMask63
private noncomputable def m66 : Nat := certificateQuadGeo1R01NegZMask64
private noncomputable def m67 : Nat := certificateQuadGeo1R01NegZMask65
private noncomputable def m68 : Nat := certificateQuadGeo1R01NegZMask66
private noncomputable def m69 : Nat := certificateQuadGeo1R01NegZMask67
private noncomputable def m70 : Nat := certificateQuadGeo1R01NegZMask68
private noncomputable def m71 : Nat := certificateQuadGeo1R01NegZMask69
private noncomputable def m72 : Nat := certificateQuadGeo1R01NegZMask70
private noncomputable def m73 : Nat := certificateQuadGeo1R01NegZMask71
private noncomputable def m74 : Nat := (sunMask% ["g32/bg71/bg1463/bg281/bg233/bg23/bg47/bfff"])
private noncomputable def m75 : Nat := certificateQuadGeo1R01NegZMask72
private noncomputable def m76 : Nat := certificateQuadGeo1R01NegZMask73
private noncomputable def m77 : Nat := certificateQuadGeo1R01NegZMask74
private noncomputable def m78 : Nat := certificateQuadGeo1R01NegZMask75
private noncomputable def m79 : Nat := certificateQuadGeo1R01NegZMask76
private noncomputable def m80 : Nat := certificateQuadGeo1R01NegZMask77
private noncomputable def m81 : Nat := certificateQuadGeo1R01NegZMask78
private noncomputable def m82 : Nat := certificateQuadGeo1R01NegZMask79
private noncomputable def m83 : Nat := certificateQuadGeo1R01NegZMask80
private noncomputable def m84 : Nat := certificateQuadGeo1R01NegZMask81

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [24159, 14, 17092, 25137, 140029, 17226, 114677, 49227, 31465, 103364, 111226, 50327, 134223,
    134769, 78106, 38829, 369, 71888, 13645, 110169, 33893, 135017, 59610, 50892, 134249, 90776,
    139282, 25647, 126854, 105228, 91275, 120919, 122784, 80554, 13627, 6219, 400, 39189, 101353,
    72048, 33798, 33933, 33992, 562, 171042, 35027, 76634, 141504, 96066, 96712, 744, 6968,
    171091, 292, 13939, 96836, 130820, 137043, 656, 76839, 17403, 1090, 30890, 6321, 5905, 1579,
    78857, 105201, 31074, 1255, 126996, 81187, 34509, 34470, 6006, 33442, 78837, 51582, 30151,
    96626, 76928, 72540, 120047, 97540, 53103, 14957, 95507, 125809, 2408, 1495, 94776, 121799,
    73236, 56737, 90158, 82228, 66346, 1953, 63955, 144740, 85165, 36098, 102243, 186653, 186657,
    186684, 95342, 42177, 131488, 71017, 105929, 26878, 93106, 77453, 51909, 51926, 25347, 56905,
    73555, 82577, 82472, 131604, 142046, 90612, 102520, 54496, 105652, 131670, 131829, 125988,
    8362, 128134, 72906, 170583, 186702, 178141, 145038, 114864, 119838, 60751, 27380, 66305,
    159513, 135697, 3115, 135885, 146069, 68943, 115958, 186717, 14801, 103999, 77422, 26811,
    53026, 51778, 186735, 96289, 101837, 126071, 35551, 92903, 2177, 85060, 51827, 106019, 82422,
    119973, 186738, 171170, 8791, 97807, 101922, 103439, 73546, 57201, 15422, 171123, 139947,
    69366, 41566, 9416, 87757, 162291, 139963, 174101, 161232, 170844, 2257, 35636, 15495, 73608,
    8931, 186767, 186771, 172359, 186797, 186812, 52083, 186818, 142490, 170632, 128770, 186845,
    148145, 186854, 118312, 95613, 127522, 123393, 186872, 144550, 123412, 88614, 90316, 175660,
    168063, 16330, 172436, 144249, 136462, 138411, 10906, 160176, 179478, 4376, 126586, 93822,
    144608, 4493, 80896, 145261, 161616, 54332, 179408, 186888, 186909, 186926, 167751, 176681,
    79685, 48513, 93996, 186933, 11253, 174339, 107148, 132980, 186953, 114445, 133006, 44041,
    172629, 112840, 173665, 144265, 4699, 162212, 142765, 107283, 58323, 180032, 58344, 100198,
    83731, 94136, 28751, 80955, 95101, 142799, 83775, 162366, 144875, 167331, 37417, 186969,
    50728, 186984, 11791, 157905, 4892, 44451, 107475, 11864, 125158, 170891, 144001, 139639,
    48745, 141120, 147023, 157928, 187005, 107593, 183453, 178295, 133216, 143043, 187012, 16526,
    109833, 184233, 81405, 185646, 52249, 187035, 172880, 16574, 139667, 154125, 160731, 78647,
    187052, 187061, 139994, 187075, 19302, 144903, 187101, 81092, 138924, 143237, 48943, 84342]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [47, 45998, 23506, 136487, 49248, 23531, 81174, 141656, 50312, 18756, 71949, 60992, 14056,
    17353, 17713, 17238, 54200, 80503, 85635, 6954, 33943, 54619, 111240, 144162, 76517, 136421,
    118970, 144921, 144932, 72280, 17955, 31732, 21642, 76774, 90467, 654, 53128, 130739, 33906,
    144949, 130893, 61303, 34669, 6093, 122846, 40541, 24336, 145333, 66068, 30810, 97664, 14167,
    72200, 39148, 79307, 46825, 72516, 141738, 102078, 92153, 98033, 20150, 30173, 40605, 128385,
    2538, 47470, 9429, 130793, 63090, 34370, 989, 130802, 76863, 6076, 76876, 31805, 49322, 66086,
    24516, 50956, 144433, 86620, 26154, 137257, 40509, 125946, 85117, 144106, 40561, 124962,
    103962, 140727, 20575, 92408, 35890, 47397, 135150, 63393, 144964, 15766, 3051, 56788, 112225,
    57085, 51748, 41165, 27155, 9176, 51368, 119870, 140100, 114012, 23062, 77392, 80037, 144499,
    72979, 97243, 96913, 141765, 98465, 55059, 105796, 86841, 2298, 43350, 43498, 169551, 28191,
    187108, 107086, 145220, 104903, 74462, 4676, 44092, 142778, 142821, 160502, 122419, 11704,
    11796, 160605, 162018, 144894, 133670]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [13535, 50297, 130768, 55690, 511, 91212, 108962, 76460, 19564, 22487, 70923, 38938, 145300,
    54725, 166615, 134379, 122659, 77000, 109079, 67958, 131683, 42041, 162307, 112563, 135416,
    145232, 176570]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [5569, 50297, 62540, 55690, 97529, 25499, 144420, 31627, 31957, 6133, 22487, 19581, 38938, 871,
    70923, 34335, 19726, 72212, 105606, 103830, 135788, 111795, 67958, 36010, 63513, 142028,
    136205, 112563, 145232, 89144, 142993, 145357, 176570, 5443]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [13535, 130768, 103669, 29835, 33983, 511, 108962, 126887, 91202, 19564, 61114, 105240, 22487,
    17381, 79129, 22446, 5943, 50941, 77940, 145300, 56231, 134379, 73261, 131683, 162307, 158936,
    171360, 144324, 182644]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13535, 50297, 29835, 511, 126887, 22487, 158140, 19726, 22446, 72212, 6120, 145300, 105606,
    166615, 53445, 77000, 111795, 73261, 131683, 120020, 132559, 112563, 145232, 171360, 187125,
    38119]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 25165, 23506, 136487, 50297, 25499, 60, 55690, 18756, 60992, 141656, 50312, 49248, 23531,
    17353, 17713, 17238, 31957, 13733, 80503, 144843, 6954, 54200, 134837, 21634, 76774, 76517,
    144733, 72278, 34165, 6120, 90467, 22487, 81834, 124701, 6133, 654, 33906, 72212, 95662,
    40541, 6076, 66068, 54619, 103830, 141738, 98033, 130793, 24336, 989, 34335, 72289, 19726,
    30810, 38952, 66086, 24516, 79307, 140261, 72516, 102078, 92153, 144104, 63381, 41124, 2538,
    47470, 187136, 62452, 34732, 54035, 1035, 885, 49322, 137010, 72200, 50956, 144433, 86620,
    26154, 105606, 26167, 137257, 103935, 40509, 98637, 85117, 54738, 135788, 119616, 124962,
    103962, 137290, 92408, 35890, 22938, 63393, 111795, 59999, 82242, 3051, 95457, 57085, 27155,
    9176, 119870, 140100, 114012, 154975, 105977, 35534, 63603, 78451, 36208, 80037, 144499,
    72979, 173846, 73031, 141765, 98465, 91713, 105796, 32268, 32986, 2298, 36638, 132559, 90993,
    142479, 169547, 28191, 138367, 85954, 145232, 116952, 74462, 88997, 142778, 11594, 109744,
    89144, 144894, 142993, 5011, 187162, 140886, 133317, 145357, 133666, 140977]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [5569, 81174, 71949, 62540, 19548, 144420, 121718, 130864, 130739, 136421, 118970, 130893,
    19581, 14056, 61303, 871, 59647, 144949, 33943, 130802, 97664, 135760, 149862, 46825, 32858,
    125946, 97726, 30173, 140727, 67958, 15766, 63513, 144803, 77392, 42141, 97243, 96913, 136205,
    55059, 43350, 113035, 11704, 162018, 100263, 176570, 5443]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [5569, 45998, 13561, 71949, 130779, 65902, 33758, 19548, 39575, 33739, 140042, 110312, 130864,
    134746, 130893, 19581, 130739, 14056, 61303, 77178, 5881, 59647, 118970, 125067, 871, 51016,
    62634, 96939, 70768, 31845, 135760, 1726, 161123, 30173, 136138, 140727, 137270, 41730, 63513,
    144803, 136205, 27517, 172483, 107313, 107390, 176570, 144826]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [13535, 45998, 158140, 81174, 17955, 130739, 136421, 118970, 33943, 111240, 14056, 34669, 61303,
    96939, 22446, 5881, 144949, 46825, 15608, 125946, 140727, 73261, 131683, 9606, 3271, 96913,
    55059, 43350, 145220, 187125, 113039, 11704, 176570, 5442]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [13535, 45998, 158140, 130779, 141146, 65902, 33739, 140042, 110312, 6341, 92072, 134746, 59647,
    125946, 96939, 5881, 1586, 32858, 99104, 124637, 9606, 3271, 26990, 68183, 4458, 172483,
    145220, 93886, 107313, 144323, 187125, 113035, 11704]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [45998, 13535, 158140, 136487, 76491, 18758, 110155, 46076, 5708, 17353, 153192, 60992, 81174,
    144162, 141648, 29835, 23531, 348, 125457, 19554, 17713, 159345, 33969, 166358, 79211, 17955,
    21642, 54550, 72375, 90042, 101240, 263, 125641, 171056, 76519, 136421, 126887, 53128, 80225,
    78257, 121757, 111240, 105240, 25517, 14167, 39148, 150069, 54619, 92573, 7666, 40605, 128385,
    17381, 54035, 38976, 47180, 23554, 6093, 46825, 126950, 125946, 92153, 91343, 144106, 119771,
    20575, 92408, 77000, 73261, 20964, 149591, 49918, 171112, 30383, 15934, 98443, 96913, 63090,
    988, 97552, 1066, 111509, 22446, 66068, 97664, 86620, 140743, 122846, 121784, 119616, 114127,
    40627, 135150, 131683, 95770, 150866, 166134, 26502, 14871, 49945, 73838, 48047, 101946,
    64295, 91766, 93120, 55038, 97838, 90235, 79562, 15476, 48079, 41586, 86841, 132559, 90993,
    88454, 106887, 106927, 145220, 43881, 74486, 55336, 169758, 158123, 50159, 133016, 44062,
    156492, 171360, 161999, 142821, 170642, 11704, 187181, 139708, 170161, 107843, 124369, 133670,
    113337]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [23506, 130768, 61114, 14056, 17208, 39278, 25949, 18841, 130739, 85635, 149847, 6248, 108962,
    654, 17238, 24336, 171073, 17511, 49248, 6076, 72200, 77940, 76863, 19938, 30810, 153249,
    67637, 79129, 144949, 144433, 145300, 59901, 40509, 131325, 20000, 40541, 30173, 14712,
    134379, 80039, 85239, 85263, 104736, 105796, 161983, 74462, 187190, 187210, 37319, 144324,
    124903, 187230, 182644]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47, 14056, 49248, 130739, 17238, 654, 26037, 24336, 1586, 144949, 144921, 80039, 34370, 72289,
    6076, 96939, 19726, 30810, 144433, 40509, 15608, 40541, 56662, 47817, 35890, 98465, 87487,
    159581, 174923, 103449, 55059, 105796, 2298, 187241, 123765, 160700, 110259, 133503, 38119]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [130768, 61114, 19549, 153182, 14056, 76537, 17208, 154932, 18841, 130739, 72256, 55720, 49456,
    108962, 171073, 24336, 149847, 32522, 18857, 72082, 1586, 79129, 72200, 97571, 77940, 79285,
    150508, 105297, 17511, 19938, 967, 153249, 67637, 144949, 81243, 144433, 40509, 131325,
    114843, 14712, 56662, 134379, 51695, 85239, 85259, 104736, 161717, 187241, 130646, 171328,
    11534, 37319, 144324, 94455, 124903, 173092, 171634, 182644]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [55376, 19549, 46058, 76537, 49248, 154932, 149847, 39381, 49456, 171073, 24336, 72082, 1586,
    144921, 22312, 159265, 26037, 15608, 47817, 92917, 17208, 31521, 68771, 19726, 67637, 81243,
    26152, 20000, 14712, 56662, 87621, 47998, 85239, 92995, 104736, 187241, 187262, 74767, 11534,
    133503, 94455, 171634, 85454]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [45998, 13535, 158140, 50299, 13840, 18758, 46076, 17353, 60992, 17700, 29835, 130779, 141648,
    97490, 23531, 17713, 348, 6236, 125457, 125641, 187278, 76774, 90042, 72375, 6341, 144162,
    76517, 105240, 140094, 166358, 126887, 26037, 121757, 263, 90467, 80225, 1586, 6268, 68523,
    150069, 81243, 34669, 5881, 92573, 15608, 125946, 40605, 128399, 153270, 72289, 96939, 19726,
    54035, 1035, 38952, 38976, 66086, 167951, 103935, 122846, 92153, 20000, 119616, 53445, 35890,
    111795, 73261, 92917, 150866, 87621, 20964, 97552, 111509, 22446, 23571, 90550, 26152, 140743,
    150460, 157502, 80761, 141834, 76914, 40627, 178162, 140397, 131683, 59999, 82089, 140338,
    178147, 69240, 33605, 173846, 73031, 149591, 166134, 82571, 73838, 48047, 30383, 102470,
    92995, 15934, 141765, 139968, 105798, 132559, 114412, 90993, 187285, 132796, 145220, 187262,
    169758, 148204, 50711, 172564, 107183, 156492, 74767, 4870, 74904, 44165, 187305, 89031,
    161985, 113035, 167346, 11704, 92191, 75543, 187230, 109949, 171822, 187315, 5442]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47, 81174, 5708, 25499, 55376, 136487, 110155, 81834, 153192, 17238, 25517, 136421, 54619, 654,
    111240, 17955, 21642, 22487, 49248, 24336, 66068, 102078, 80039, 9269, 63090, 6076, 30810,
    14167, 6093, 72212, 144433, 46825, 72516, 141738, 40509, 166615, 77000, 30367, 96913, 120020,
    43350, 169906, 187335, 123765, 160700, 187181]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 23506, 55690, 25499, 110155, 81834, 141146, 80503, 108969, 68506, 110312, 654, 136487,
    134837, 65902, 6076, 22487, 49248, 54619, 72516, 102078, 66068, 59866, 885, 72212, 144433,
    54738, 166615, 80037, 9269, 98289, 120020, 142479, 105023, 142778, 11594, 144323, 109744]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [153568, 55376, 81172, 19549, 5708, 68506, 76537, 79211, 101240, 187348, 17238, 159345, 90806,
    153192, 25517, 159265, 171056, 110155, 136421, 149847, 39381, 17955, 31521, 154932, 33969,
    17208, 22312, 78257, 111240, 54619, 63090, 51039, 66068, 23554, 6093, 39148, 46825, 126950,
    134439, 56281, 119771, 67976, 98289, 30074, 47998, 98443, 90235, 79562, 41586, 74486, 55336,
    130641, 11534, 144323, 187181, 94455, 12248]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [61760, 23506, 25499, 18698, 81172, 86994, 55376, 68506, 76537, 90630, 110155, 159345, 111491,
    153192, 141146, 108969, 5708, 19549, 110312, 187348, 33969, 22312, 46058, 78257, 145742,
    111240, 51039, 77178, 92352, 72212, 54619, 144433, 7660, 41668, 15786, 67976, 9269, 2819,
    104821, 8732, 66487, 98289, 30367, 30074, 120020, 155753, 161714, 43881, 144323, 12248, 29075]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [45998, 47, 144121, 23506, 50297, 22299, 38829, 23531, 17700, 54200, 50325, 80630, 13722, 38789,
    65902, 50892, 140042, 71951, 338, 134746, 13625, 76510, 25499, 130779, 90776, 62783, 68523,
    18756, 141146, 187365, 144145, 114807, 150150, 108958, 126854, 144132, 130961, 119505, 34143,
    187381, 80503, 6236, 39189, 90467, 95642, 67410, 39809, 32650, 110312, 34298, 120854, 108858,
    13939, 885, 5881, 22617, 31845, 31957, 61927, 19726, 103767, 1090, 38952, 14537, 654, 39575,
    6341, 34528, 67589, 90021, 72289, 76837, 31074, 72212, 51016, 51176, 96836, 96939, 20056,
    34470, 70724, 85117, 176695, 18096, 128451, 31768, 72754, 32944, 35890, 135141, 137471, 78204,
    140757, 78218, 8455, 115922, 112229, 112243, 66227, 66398, 187402, 92499, 2341, 29945, 51553,
    95488, 141724, 187414, 68705, 145793, 47716, 39932, 174064, 145004, 126921, 140261, 90550,
    130421, 135788, 78188, 166615, 40980, 131405, 32755, 137183, 97229, 72734, 103410, 111772,
    15196, 178314, 35251, 67208, 41668, 147841, 63883, 131829, 67457, 41730, 146008, 67271,
    140100, 140115, 23062, 187438, 122937, 24671, 187136, 115972, 51463, 30367, 158444, 71052,
    73031, 9606, 3271, 57248, 15495, 70941, 59696, 96945, 135748, 1363, 62095, 178176, 177236,
    49799, 127795, 59878, 131187, 170723, 56390, 51582, 141834, 56267, 40605, 145656, 139359,
    92408, 178520, 187442, 7467, 140506, 139316, 20262, 60715, 82089, 140338, 21782, 143744,
    32122, 36010, 3115, 129615, 105901, 141253, 15316, 144499, 72979, 124637, 99132, 41435, 71033,
    137420, 66578, 115317, 131632, 2244, 141765, 87476, 63811, 187470, 57269, 77492, 105798,
    68183, 92515, 42083, 50546, 26154, 140743, 92573, 137257, 161123, 1495, 20168, 178162, 68014,
    26827, 173846, 87629, 68136, 98509, 137432, 42244, 95369, 159671, 187473, 87883, 82678,
    177350, 187503, 155944, 145702, 69521, 187513, 155985, 187522, 187538, 21066, 116081, 64471,
    187564, 187580, 69665, 57629, 21134, 64580, 158253, 187585, 187609, 137925, 42681, 42783,
    187626, 137971, 187640, 186113, 187663, 158589, 132262, 187674, 71481, 169316, 178653, 69975,
    187694, 64801, 93433, 187698, 172322, 187713, 21226, 110389, 187732, 187753, 43312, 141589,
    116634, 119010, 187767, 78995, 170632, 148520, 85273, 169547, 126539, 107011, 178382, 112718,
    74144, 55302, 4105, 109616, 28253, 187779, 140676, 172483, 145220, 4493, 85954, 187801,
    138490, 175058, 187813, 140514, 132935, 162540, 112860, 4665, 187836, 184792, 154795, 187848,
    117177, 16478, 187305, 107313, 144323, 21332, 187871, 138609, 62288, 167331, 187881, 81583,
    145325, 44393, 160575, 91498, 187897, 37626, 187908, 178346, 142993, 178295, 145347, 117529,
    187934, 143181, 38004, 104400, 187938, 113288, 140937, 140959, 187963, 75879, 187977, 140222,
    156898, 12510, 144667, 12565, 120581, 140620, 76028, 187991, 114586, 108128, 144676, 135553,
    143308, 138974, 140634, 59214, 120643, 45323, 185749, 179198, 179215, 178071, 68390, 188011,
    124931, 188019, 188046, 12959, 65566, 143526, 65633, 65664, 152850, 188056, 45809, 118020,
    188069, 29665, 188088, 139895, 126801, 188107]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -1, -2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [14, 24159, 5569, 13571, 136487, 55690, 25137, 33739, 76436, 50312, 17717, 60, 103364, 13542,
    76517, 17226, 17092, 134769, 17353, 31465, 400, 60992, 140708, 62540, 59608, 46201, 19548,
    76774, 111226, 71902, 6952, 34012, 21634, 19581, 72048, 22487, 369, 13819, 14342, 13644,
    34421, 34509, 59866, 6006, 6120, 103935, 90612, 2298, 33798, 81819, 18857, 62634, 989, 76863,
    1255, 29902, 34732, 70768, 1035, 66086, 130820, 96306, 135760, 105606, 1726, 2408, 20000,
    30151, 76928, 144104, 155594, 36372, 56737, 59999, 71606, 118233, 3051, 60751, 41124, 9161,
    144803, 188124, 1983, 99104, 131488, 106019, 15346, 95356, 26864, 137209, 81525, 136205,
    35656, 27519, 142479, 138441, 174537, 58344, 94136, 83843, 50728, 133129, 44451, 141115,
    89144, 141122, 187005, 140918, 144826]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [13561, 33758, 33906, 29887, 134837, 6219, 6307, 126886, 80175, 130864, 49248, 67914, 17531,
    1579, 49322, 24516, 118970, 111478, 140727, 137270, 36412, 66346, 63513, 47470, 3175, 137403,
    80910, 4585, 88997, 125158, 95204, 140995, 133687]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [134817, 13561, 17159, 140029, 55404, 33758, 49248, 134837, 31521, 17531, 19945, 56056, 6307,
    130864, 3175, 138423, 132844, 93886]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [134817, 158140, 140029, 55404, 114677, 49248, 32522, 134837, 31521, 111509, 72200, 105240,
    54619, 6219, 130878, 143682, 93886]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [134817, 13561, 158140, 140029, 55404, 32522, 31521, 19945, 111509, 56056, 105240, 130878,
    143682, 137591, 41117, 93886]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [14, 24157, 134817, 5569, 13571, 13561, 55690, 33739, 76436, 140029, 13840, 126886, 46201,
    19548, 76471, 19499, 90061, 5781, 135042, 130878, 19894, 59608, 6688, 13542, 71952, 135058,
    31465, 136074, 56056, 19581, 13819, 105240, 111478, 24361, 136487, 33798, 46271, 59866, 70768,
    1726, 2408, 5823, 62634, 39050, 134280, 19945, 5995, 29902, 1035, 145864, 96306, 143682,
    135760, 103935, 150460, 131318, 32889, 1866, 137591, 73222, 71606, 118233, 178147, 15786,
    2577, 82533, 176836, 128464, 131502, 15346, 26864, 158313, 144522, 146541, 163583, 138423,
    138441, 93886, 142702, 132904, 10985, 156444, 48700, 83843, 11864, 144892, 147016]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [17159, 55404, 17226, 50363, 33758, 71902, 136951, 21634, 6307, 22897, 51667, 56751, 3175,
    132844]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33660, 60, 17159, 33758, 62540, 46461, 30123, 6006, 19785, 55560, 166393, 111969, 56751]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [17092, 158140, 55404, 46209, 22312, 71902, 111509, 6006, 400, 165207, 36372, 56751, 137209]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [33660,55404,46209,22312,34388,1704,15608]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [13535, 14, 24159, 18698, 140029, 158140, 68506, 76517, 17226, 46209, 59608, 22312, 31521,
    141504, 14399, 13840, 96721, 39364, 103364, 60992, 76770, 17353, 134249, 55510, 76634, 400,
    105240, 14178, 72048, 33798, 32522, 130820, 140094, 6120, 6258, 71559, 144433, 22916, 176825,
    53445, 153270, 111795, 56737, 155753, 158081, 97540, 53103, 77178, 92352, 19945, 111509, 1035,
    66086, 1586, 7556, 143682, 150460, 157502, 2468, 30151, 40549, 105652, 22932, 140397, 73236,
    59999, 115761, 170583, 15786, 73270, 82236, 9269, 99104, 15346, 30350, 141268, 97026, 26864,
    42215, 140837, 150705, 90612, 139968, 86261, 32986, 10612, 138443, 144608, 161714, 93886,
    188137, 188147, 58344, 83731, 94136, 74904, 89031, 156650, 140908, 94601, 84342]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [13571, 54019, 136487, 17092, 55690, 13542, 6219, 111226, 134769, 71902, 17717, 81172, 25137,
    33739, 150069, 22628, 14342, 49227, 59866, 1579, 96306, 32858, 119616, 178326, 93106, 158772,
    53056, 143237]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [134817, 13571, 17092, 71902, 13542, 33739, 76436, 13819, 56058, 5995, 1186, 59866, 70768,
    111478, 96306, 165207, 1726, 2408, 72393, 36372, 162524]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [54019, 17092, 141648, 25137, 153192, 110155, 111226, 55690, 134769, 71902, 46056, 81172, 29833,
    1579, 33969, 187348, 49227, 51039, 105201, 22446, 34554, 150069, 178326, 59982, 131683, 77315,
    104821, 66487, 105744, 158772, 53056, 115847, 86743, 107224, 100105, 160452, 11704, 143237]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [54019, 153192, 13542, 55690, 29833, 81172, 92072, 33739, 76436, 46567, 187348, 46056, 150069,
    22628, 14342, 178326, 46290, 51039, 134280, 153209, 5995, 38894, 1186, 70768, 34554, 14371,
    34675, 1704, 168502, 96306, 165207, 8997, 78351, 78355, 41636, 119733, 104781, 26343, 77246,
    59982, 118233, 60721, 47947, 158772, 188162, 107224, 100105, 120421, 188184]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [13535, 46037, 161528, 13588, 13571, 18698, 140029, 158140, 55690, 33739, 76436, 13542, 19548,
    31521, 60992, 46209, 76471, 94631, 17312, 13840, 33768, 13819, 68506, 141675, 61053, 78864,
    33798, 22312, 17353, 46056, 31288, 136074, 14296, 6880, 46567, 46601, 187348, 33933, 62634,
    29902, 6879, 56058, 111478, 14342, 5823, 5995, 81819, 32801, 51039, 39050, 134280, 19945,
    1186, 34388, 30891, 60554, 105240, 165207, 8997, 131318, 176825, 46290, 18857, 97540, 948,
    153209, 111509, 38894, 70768, 832, 23571, 34675, 35027, 1586, 77877, 18008, 105811, 177259,
    1704, 96306, 143682, 51289, 157502, 72393, 78351, 20590, 77246, 137095, 137109, 47369, 122978,
    20592, 122674, 7150, 162787, 111808, 161169, 41117, 178147, 60721, 15786, 73270, 3160, 47947,
    143792, 15346, 30350, 87612, 158313, 144522, 153365, 112101, 137401, 2226, 150705, 110524,
    155728, 158081, 32986, 109390, 188204, 188219, 64463, 106887, 188231, 93886, 132904, 88811,
    162524, 179715, 107224, 105005, 104382, 170301, 115468, 29206, 188241, 118697, 188257]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [24157, 14, 134817, 32522, 59608, 22437, 1035, 66086, 72116, 1726, 150460, 2408, 92445, 137591,
    56751, 71606, 118233, 26864, 138441, 10985]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [24157, 33660, 134817, 59608, 145864, 1726, 2408, 131225, 26318, 137591, 118233, 176176]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [14, 54019, 39364, 59608, 76517, 76537, 72116, 6120, 72050, 137, 32522, 62032, 1035, 14371,
    59647, 49689, 39983, 150460, 104781, 178326, 41334, 26864, 140837, 97045, 138443]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [134817, 54019, 46007, 154603, 14079, 13681, 17504, 17297, 14371, 72116, 127413, 137, 32522,
    62032, 33531, 1041, 39983, 56197, 92445, 177229, 188272, 147967, 2114, 2819, 145634, 31120,
    93113, 121153]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [24159, 14, 49157, 55376, 158140, 17226, 110155, 114677, 17208, 49227, 103364, 153182, 18758,
    153568, 76491, 78257, 33952, 5708, 46076, 111240, 153736, 292, 153192, 29835, 19549, 76537,
    157459, 127926, 125457, 91275, 55854, 121719, 115517, 80554, 46058, 105240, 90465, 39306,
    33969, 6132, 263, 348, 34083, 393, 171091, 1586, 80211, 78857, 159265, 81243, 34249, 18841,
    171042, 33893, 46290, 76837, 150069, 34145, 149282, 96838, 1066, 23571, 60555, 6976, 35018,
    38976, 96712, 97552, 14371, 34774, 121845, 78146, 988, 39063, 967, 59878, 87377, 78947, 92573,
    126142, 96692, 32035, 20575, 111509, 22446, 47180, 26294, 80761, 76914, 119616, 35817, 126950,
    81295, 9504, 150529, 78204, 73667, 56751, 109224, 67976, 162069, 90188, 69154, 114178, 2579,
    188124, 187136, 186717, 71419, 35552, 26864, 92917, 86831, 87621, 55586, 20935, 20964, 26920,
    73824, 87721, 73874, 150677, 159663, 103449, 86261, 24129, 35264, 90101, 20642, 125988, 87639,
    115922, 114878, 47072, 97023, 119878, 1950, 114012, 20771, 187438, 77392, 22339, 56826, 73334,
    31102, 57333, 103985, 162271, 121903, 154288, 141896, 66240, 63630, 163140, 154396, 36570,
    186684, 105991, 150823, 104821, 188303, 173846, 121367, 92763, 150916, 119973, 41435, 179516,
    188307, 41446, 171155, 103342, 158058, 174050, 64295, 47631, 27280, 93003, 104691, 114718,
    8895, 82492, 145058, 42009, 35616, 2229, 143809, 174109, 158074, 170836, 41586, 47670, 86841,
    95724, 182095, 157714, 135436, 188330, 21224, 169489, 48399, 88454, 142490, 187293, 188340,
    151521, 160018, 48463, 118312, 188357, 180568, 43614, 188377, 19241, 188392, 10770, 139488,
    37005, 136462, 144561, 139529, 16344, 43673, 174522, 129703, 157846, 161280, 116882, 188412,
    186092, 116904, 179478, 77596, 88750, 160318, 4584, 145263, 162202, 175058, 50711, 188418,
    158123, 162214, 156525, 95061, 188444, 160452, 16478, 89031, 120379, 74943, 95105, 161985,
    37340, 144289, 162364, 168141, 86941, 175886, 83847, 162007, 129045, 48731, 44507, 156698,
    147023, 168165, 161656, 142993, 178295, 37689, 174041, 123715, 122483, 81388, 109833, 188455,
    188476, 165008, 124352, 188489, 170054, 188498, 188526, 160731, 21410, 188531, 188557, 188572,
    178257, 188588, 188601, 23869, 75524, 180120, 188623, 172982, 170180, 100505, 152367, 103084,
    188632, 12248, 109949, 152373, 44932, 171634, 188644, 16672, 75645, 171808, 37930, 161672,
    144901, 29154, 176977, 29177, 117554, 160780, 80146, 113335, 75913, 59006, 77722]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [13535, 45998, 140029, 136486, 78106, 50327, 111226, 13645, 38829, 22312, 134249, 31521, 76519,
    141059, 159345, 59610, 33933, 32522, 122784, 17955, 49456, 141648, 400, 149847, 90042, 19554,
    79211, 101321, 52539, 24215, 90806, 33798, 130136, 171073, 81174, 154932, 22489, 72256,
    120854, 126876, 71888, 110169, 101353, 55724, 46486, 6093, 130820, 24282, 7660, 122832, 72540,
    40627, 49268, 54035, 14957, 5905, 23554, 39148, 85870, 161515, 51582, 125946, 72393, 92153,
    14712, 119771, 121799, 77000, 85180, 18271, 51909, 166134, 171193, 48047, 101946, 60110,
    77136, 68771, 97540, 53103, 17403, 105201, 34509, 101537, 67637, 126921, 125809, 7666, 102078,
    86205, 158726, 128399, 131683, 153855, 79483, 150866, 56519, 149591, 47110, 111599, 24735,
    73857, 85239, 69366, 18312, 15934, 82591, 98443, 90235, 79562, 47637, 15950, 73608, 8931,
    157741, 188668, 144622, 169633, 160292, 174707, 43881, 117074, 171328, 130352, 151895, 100200,
    162341, 11704, 152270, 117342, 107734, 86400, 78647, 24969, 94455, 172975, 152345, 18574,
    139994, 12303, 138861]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [141137, 31675, 50892, 134223, 46393, 90776, 31465, 136421, 6968, 135026, 80225, 25513, 17713,
    97571, 171056, 54641, 166358, 23531, 20056, 92323, 35027, 79129, 72200, 108962, 77940, 110208,
    131325, 79285, 17302, 51171, 66068, 134400, 34470, 162244, 76634, 46825, 141738, 26551,
    161808, 103962, 150508, 7740, 20910, 91766, 90698, 103889, 43711, 161717, 4470, 74486, 130646,
    174339, 169797, 185461, 144324, 188680, 124903, 170161]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [25137, 50892, 13627, 90776, 17329, 136421, 166358, 6356, 17713, 171056, 54641, 92323, 35027,
    139256, 17353, 141504, 56132, 15608, 47817, 73236, 31465, 60992, 63090, 51039, 66068, 76634,
    51201, 46825, 26551, 56281, 82228, 15887, 73538, 91766, 103889, 151486, 43711, 74486, 174339,
    74767, 188680, 188703, 85454]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [54019, 141137, 31675, 46393, 31465, 17564, 6255, 6968, 135026, 86130, 39273, 166358, 97571,
    15551, 21927, 54641, 171056, 17329, 17302, 39117, 79129, 79285, 51171, 96862, 66068, 134400,
    60491, 72200, 162244, 7580, 51201, 46825, 59900, 141738, 162485, 161808, 30172, 150508, 7740,
    95542, 91766, 90702, 103889, 115845, 161717, 4470, 188719, 130646, 185461, 144638, 81583,
    188727, 188747]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [46, 46393, 17329, 21927, 135026, 15551, 56132, 54641, 35027, 139256, 162244, 95542, 851, 51039,
    39117, 77178, 92352, 60491, 7580, 15608, 26551, 161808, 47817, 7740, 2819, 141964, 82110,
    111872, 24786, 115845, 102520, 166714, 35691, 142413, 128740, 119010, 151486, 4870, 188680]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13535, 45998, 140029, 18698, 46209, 50327, 13645, 22312, 31521, 19605, 59610, 141146, 159345,
    111491, 32522, 49456, 33933, 39325, 122784, 130136, 188767, 79211, 72167, 90806, 39364,
    141059, 81172, 149847, 101353, 158191, 56132, 120854, 126876, 33798, 72050, 72256, 35027,
    39293, 68506, 130820, 76634, 38952, 1212, 7660, 122846, 134439, 72540, 47817, 119771, 51039,
    77178, 92352, 71559, 5881, 5905, 34554, 23554, 51201, 125809, 22916, 128399, 166734, 103854,
    77000, 73236, 131683, 82228, 2819, 85180, 98306, 51909, 97540, 53103, 105201, 1090, 135771,
    95507, 7666, 177267, 87095, 158726, 56281, 131405, 139359, 94776, 63849, 62708, 170583, 73270,
    158387, 179490, 87464, 30350, 150866, 158444, 149591, 166134, 87818, 73538, 48047, 102439,
    60110, 15934, 82591, 159412, 115847, 158081, 144608, 175043, 99802, 43881, 85582, 188719,
    74534, 107148, 173679, 188770, 37155, 151981, 162341, 152270, 86400, 103021, 187044, 188703,
    165117, 172975, 170245, 19302, 117502, 138861, 85454, 38119, 12404, 94601, 84342, 188792]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [134769, 25137, 76517, 50892, 38829, 68523, 90776, 90042, 101321, 187365, 21927, 141648, 72375,
    55724, 134249, 141504, 171073, 111226, 154932, 166358, 6356, 60992, 19554, 136421, 400, 31465,
    71888, 17353, 110169, 24282, 68771, 19726, 54035, 67637, 6093, 39148, 26152, 125946, 14712,
    121799, 153270, 111808, 71017, 59819, 15887, 101946, 90235, 79562, 8931, 188668, 43711,
    161714, 74486, 44041, 24969, 94455, 124896]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [32465, 54019, 55690, 50299, 76517, 90787, 25137, 68523, 90776, 84983, 111226, 141648, 97490,
    134249, 130779, 97576, 38829, 50892, 101481, 187365, 400, 17353, 13627, 71888, 145743, 110169,
    72289, 96939, 19726, 77877, 24282, 161808, 40605, 35890, 41668, 105652, 59982, 71606, 111808,
    41117, 9269, 47947, 71017, 59819, 120149, 137432, 161714, 58242, 44041, 144323, 11704]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [46, 76519, 38829, 55690, 25137, 136486, 111226, 87195, 21927, 134249, 55724, 154932, 24282,
    15551, 110169, 19554, 53126, 52539, 17329, 54641, 67637, 114127, 41668, 95542, 68771, 39117,
    46486, 60491, 77877, 39148, 168502, 92153, 161808, 14712, 7740, 134379, 79349, 59982, 77136,
    120149, 142413, 128740, 188668, 12119, 173171, 188806]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46, 54019, 25499, 55690, 111226, 87195, 130779, 96054, 97576, 68523, 101481, 15551, 136486,
    141524, 62783, 39117, 53126, 17329, 24282, 114127, 79349, 34388, 30123, 67637, 77877, 168502,
    161808, 24403, 41668, 95540, 111808, 120149, 160203, 161714, 43835, 102769, 136862, 104398]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 13535, 54019, 136486, 17329, 32522, 76519, 18745, 159353, 50325, 76508, 31521, 46393,
    22312, 49456, 21927, 23753, 96054, 86130, 6523, 358, 24282, 110169, 141059, 81172, 154932,
    139256, 110203, 80649, 162229, 61157, 19554, 52539, 72167, 72050, 22489, 15551, 307, 135026,
    162244, 150140, 31910, 1212, 39148, 7580, 128399, 54641, 134852, 46486, 101537, 60491, 67637,
    79129, 6093, 111712, 20119, 7660, 59900, 122832, 95530, 14712, 114127, 134379, 79349, 77000,
    15275, 15295, 42020, 851, 68771, 150040, 39117, 96862, 34508, 150051, 71559, 54805, 17467,
    61212, 95485, 19645, 129923, 7632, 161515, 51582, 158710, 114843, 72393, 86205, 161808,
    155592, 56283, 82012, 119771, 7740, 95540, 161842, 92690, 78218, 99040, 26725, 36506, 27196,
    32151, 96289, 158197, 101837, 20361, 126095, 8636, 57170, 8057, 20869, 153855, 2819, 15316,
    67312, 47959, 131525, 77136, 111872, 159412, 24786, 73608, 115845, 35691, 43621, 142572,
    136479, 144595, 160203, 160292, 142679, 127618, 43881, 151895, 162341, 117199, 81583, 115414,
    11947, 172750, 58750, 188821, 12119, 37941, 12333]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [45998, 141137, 97284, 59610, 414, 34062, 120854, 86595, 97571, 17965, 31675, 101353, 53126,
    49268, 72200, 53103, 38902, 19628, 141738, 162485, 79285, 26230, 85180, 150866, 145074,
    161717, 169633, 185461, 140937]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [45998, 18696, 59610, 34062, 120854, 53126, 140029, 51039, 53103, 77877, 22617, 168502, 22916,
    92153, 162485, 108999, 85180, 150866, 98306, 120149, 169633, 188836, 4870, 162369, 152270,
    100338]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [45998, 18696, 141137, 25499, 34062, 86605, 97571, 81773, 17965, 53126, 67914, 5899, 168502,
    141738, 127810, 92153, 162485, 24388, 101846, 150866, 71047, 9400, 145074, 179787, 162369,
    100338, 154137]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [21952, 18696, 33405, 25499, 104632, 55690, 161781, 61082, 61348, 39188, 53126, 50908, 5899,
    34358, 67914, 51039, 830, 77877, 108999, 114823, 154365, 159597, 68984, 2779, 98306, 71047,
    154716, 83433, 160176, 162540, 179787, 37154, 162369, 100338]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 55404, 54019, 136486, 18696, 55690, 33677, 25499, 50325, 31521, 18745, 159353, 17329,
    32522, 22312, 49456, 21927, 61348, 46132, 162170, 96054, 6523, 141524, 23753, 52531, 72167,
    81172, 628, 80647, 137004, 22617, 72050, 87195, 53126, 130556, 39188, 15551, 307, 77877,
    78175, 7580, 39117, 67637, 24282, 111712, 134379, 114823, 54641, 150040, 51039, 92352, 830,
    34508, 71559, 54805, 5881, 60491, 161513, 95530, 131236, 114127, 79349, 77000, 15275, 8581,
    15295, 186657, 69012, 33317, 17467, 155395, 34554, 34388, 1293, 23554, 79129, 19645, 129923,
    125809, 155563, 114843, 72393, 86205, 161808, 56246, 155592, 56283, 108999, 24403, 82012,
    111948, 7740, 103854, 154365, 95540, 161842, 92690, 170583, 73270, 115944, 2593, 1935, 66354,
    91362, 81312, 36506, 27196, 158197, 101837, 126095, 57170, 8057, 136510, 2819, 53579, 67312,
    30350, 98306, 85667, 111872, 159412, 62187, 61581, 115845, 85200, 35691, 36786, 188859,
    151588, 158823, 136479, 83433, 160176, 160203, 43835, 102769, 162540, 158880, 151891, 91107,
    107401, 162369, 81583, 172746, 156750, 58750, 5183, 152270, 136862, 86400, 84276]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [45998, 13535, 140029, 76519, 19554, 135026, 154932, 110203, 110169, 358, 46393, 1212, 31910,
    53103, 77178, 38952, 162244, 158710, 14712, 47817, 119771, 85180, 150866, 77136, 42215, 36582,
    24786, 99806, 188836, 43881, 179787, 37155, 162341, 12119]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [45998, 13535, 140029, 141146, 130779, 62783, 186, 141675, 101481, 85769, 39364, 134155, 29902,
    119771, 77178, 38952, 35027, 26427, 112161, 129596, 42215, 36582, 56975, 71078, 107040,
    161714, 99802, 188836, 43881, 37211, 74991, 169938, 162341]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [21952, 76519, 76508, 33405, 50893, 161781, 126855, 150113, 135026, 154932, 110203, 150140,
    50908, 46393, 31910, 34358, 29902, 162244, 358, 150051, 101537, 97951, 59900, 158710, 141825,
    14712, 166375, 119771, 26427, 78218, 9564, 96289, 162130, 68984, 47959, 71047, 77136, 24786,
    154716, 112710, 144595, 99802, 43881, 179787, 37154, 12119]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [21952, 13535, 13560, 76508, 141146, 62783, 175, 50893, 6646, 186, 141675, 101481, 150113,
    134155, 150140, 50908, 46393, 135026, 31910, 96939, 29902, 38952, 110203, 129578, 34358,
    77178, 33531, 19737, 67665, 19860, 143682, 59900, 155575, 158710, 154683, 141825, 19103, 9219,
    162130, 68984, 57436, 154716, 107040, 116975, 179787, 162155, 169938]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [13535, 46, 54019, 161528, 18696, 21914, 23753, 5708, 32522, 19605, 18756, 46123, 94631, 5636,
    62783, 19549, 141675, 76510, 33923, 134155, 46056, 71951, 55690, 141146, 76537, 65902, 68506,
    50325, 130779, 187348, 161552, 130903, 103734, 103711, 121719, 161541, 144176, 125744, 558,
    62787, 20075, 6880, 96054, 39325, 72050, 6132, 76587, 188868, 105195, 715, 126887, 101481,
    46290, 38952, 34388, 6120, 19860, 61348, 32694, 51039, 97590, 5881, 23571, 46760, 6646, 15551,
    39364, 70724, 1041, 72116, 96836, 92352, 14371, 77877, 19945, 19737, 76837, 77178, 18857,
    67589, 967, 61193, 122882, 49745, 91603, 62081, 178326, 82012, 99026, 99044, 66450, 63647,
    155822, 153844, 2819, 41334, 106019, 97243, 141268, 77453, 92591, 114691, 97917, 179467,
    47309, 1682, 63177, 168502, 8261, 150460, 61986, 155518, 78188, 87095, 121784, 131236, 124516,
    97229, 154365, 35828, 188891, 72610, 159389, 77009, 188903, 59752, 20592, 171137, 7133, 15685,
    63072, 162928, 135341, 20262, 140397, 67965, 59982, 73270, 9219, 125080, 158210, 186735,
    32151, 158197, 71750, 163081, 54942, 186657, 106005, 9269, 164720, 64138, 63680, 150916,
    42215, 36582, 27313, 47670, 188915, 40042, 137157, 158507, 135771, 7660, 26186, 157502,
    131225, 176825, 72393, 30151, 140370, 174402, 26343, 20575, 66284, 29969, 122674, 18134,
    178197, 179361, 32958, 34978, 77280, 154373, 47397, 161842, 92690, 129596, 112205, 67944,
    8362, 52679, 18203, 161185, 149908, 115884, 125102, 36570, 2779, 51463, 31114, 158387, 87464,
    155709, 66578, 82101, 188943, 20981, 159412, 104724, 63811, 150705, 115847, 96581, 27348,
    71078, 143682, 51289, 26294, 177267, 72540, 155592, 158726, 56283, 72562, 9490, 19107, 56698,
    170583, 82236, 68063, 68121, 155753, 111900, 188959, 42270, 159671, 66623, 131923, 69504,
    69521, 188969, 102555, 188982, 161909, 153984, 116193, 178550, 71175, 181924, 177471, 177486,
    9994, 126322, 27775, 142253, 158555, 156079, 189002, 189010, 130610, 158255, 42783, 161962,
    137971, 93389, 158589, 126388, 42868, 10304, 106597, 157702, 189033, 120320, 57856, 189044,
    189066, 86107, 142510, 10728, 179339, 189077, 4299, 189096, 160176, 179478, 107040, 161714,
    189112, 175058, 33089, 156400, 189134, 52181, 74462, 162524, 160348, 189151, 107224, 162530,
    4773, 187848, 94070, 189162, 100105, 158936, 158958, 189171, 115073, 158677, 189186, 91107,
    169938, 162341, 37340, 158659, 189204, 152022, 167331, 156619, 188184, 174041, 96674, 92040,
    172746, 165273, 94369, 100271, 179359, 109810, 120538, 24887, 37880, 118529, 58764, 170019,
    189219, 52251, 119124, 189237, 189248, 107675, 110259, 159300, 12145, 189272, 189286, 181113,
    136362, 189309, 145357, 100605, 37960, 107960, 187977, 48943, 188792, 156868, 12488, 189312,
    189336, 140220, 156898, 189355, 12510, 189375, 70240, 189387, 173285, 66776, 177964, 65126,
    189406, 152487, 140620, 183088, 189417, 76040, 70326, 108288, 138992, 189427, 189443, 52331,
    189469, 52367, 29372, 189485, 65520, 70405, 81432, 12933, 143526, 189488, 65664, 139113,
    162839, 189518, 179303, 89879, 84730, 189528]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -1, -2) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [45998, 24159, 14, 50299, 158140, 140029, 68523, 81172, 49227, 13840, 29833, 17353, 60992,
    159265, 46686, 46209, 6341, 78864, 114677, 31521, 72163, 22312, 153192, 25271, 81243, 33969,
    90465, 101353, 46499, 23531, 263, 150069, 39283, 158191, 22617, 66086, 22916, 134439, 161808,
    53445, 178520, 26864, 98306, 137432, 139968, 97540, 51176, 72289, 96939, 111509, 22446, 71559,
    34554, 35027, 7556, 59878, 35717, 161123, 40549, 131405, 139359, 41668, 112161, 56737, 77315,
    140757, 59999, 47427, 53573, 104821, 47947, 173846, 105744, 30350, 92917, 158444, 87629,
    73031, 158772, 9606, 131632, 62187, 90612, 86261, 158081, 138475, 158877, 74904, 89031,
    156570, 74991, 144323, 161985, 189544, 44741, 189554, 29177, 80146, 75913, 94601, 84342]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [23506, 49157, 159345, 55376, 134249, 111226, 110155, 153568, 25499, 78271, 13625, 76517, 59608,
    35018, 400, 187365, 17226, 53103, 97552, 19726, 1035, 130820, 176695, 105652, 115761, 71606,
    97026, 30367, 150866, 140837, 105798, 22385, 43881, 160452, 91174, 117529, 113288, 143237]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [23506, 134249, 46007, 25499, 59608, 76517, 85769, 186, 76469, 14342, 187365, 13625, 130820,
    53205, 46567, 176695, 13939, 5823, 39050, 134280, 153209, 19726, 31074, 1186, 1035, 67665,
    34675, 125892, 96306, 8997, 97932, 56390, 78351, 148486, 78355, 41636, 35129, 166615, 77246,
    15786, 31120, 109336, 30367, 140837, 189571, 187801, 126628, 117529, 113288]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [46018, 23506, 136486, 49157, 25499, 46007, 39306, 110155, 153568, 78271, 49460, 76517, 55376,
    186, 130820, 53205, 46567, 17226, 35018, 30123, 125809, 176695, 78355, 26427, 73667, 140837,
    22385, 160452]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [134816, 46018, 49157, 78271, 46007, 186, 76469, 46186, 25931, 39050, 67665, 30123, 34675,
    97415, 148486, 78355, 35817, 19103, 92408, 3221, 145325]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [45998, 13588, 144121, 46037, 46018, 50299, 158140, 140029, 25499, 186, 76469, 46007, 60992,
    50893, 31521, 13840, 76438, 80630, 137, 46209, 13681, 46186, 68523, 140042, 31580, 96721, 263,
    17353, 22312, 13625, 60873, 154603, 14296, 14342, 39809, 46601, 187365, 348, 33531, 59647,
    25931, 97415, 46567, 39790, 39050, 38894, 80282, 62032, 51176, 153209, 5995, 19726, 885,
    34675, 30891, 60554, 101353, 148486, 41636, 150503, 178520, 20056, 13939, 5823, 97540, 134280,
    34437, 111509, 1090, 1186, 34337, 67665, 35027, 1586, 72212, 49689, 128499, 15000, 51553,
    145846, 141796, 127795, 39983, 78351, 51615, 161123, 78355, 35129, 20168, 139359, 92408,
    77246, 101794, 178474, 36361, 161867, 140280, 59999, 82205, 47427, 161169, 15786, 145634,
    47947, 31120, 8732, 143792, 179490, 98289, 73031, 155720, 134516, 98948, 131632, 35635, 62187,
    139968, 137441, 98541, 109352, 189584, 189600, 105005, 172668, 115071, 58375, 74991, 189622,
    152041, 75098, 145325, 107734, 117529, 176530, 115468, 189645, 111375, 70526, 189658]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [24159, 23506, 6341, 29833, 81172, 90776, 90467, 90021, 22617, 33768, 23531, 32801, 31074,
    29902, 34554, 18008, 97932, 176695, 131405, 7150, 56737, 8455, 158772, 77524, 156570]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [134816, 23506, 13542, 136074, 19966, 17312, 17504, 17297, 31074, 90021, 122260, 33768, 23531,
    32801, 62634, 34528, 178444, 189665, 26196, 72476, 7150, 35890, 162787, 35315, 73672, 60721,
    164798, 127952]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [24159, 12, 134816, 23531, 29833, 53092, 71559, 34554, 90021, 35817, 72476, 131405, 19103,
    56737, 155878, 109336, 66487, 26878, 156568, 44296]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 29, 134816, 29833, 135817, 56495, 145656, 35817, 19103, 155878, 109336, 176513]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [24159, 14, 21952, 46018, 136486, 25499, 55376, 186, 76469, 18745, 49460, 33677, 114677, 46007,
    81172, 49227, 49157, 153568, 22312, 17208, 33969, 31521, 158693, 33405, 50893, 13832, 29833,
    72167, 110155, 78271, 6521, 429, 52531, 50908, 90465, 53126, 46186, 33952, 46567, 46077, 916,
    988, 39063, 30123, 22617, 103854, 86261, 35691, 263, 20056, 80282, 96862, 33531, 34508, 71559,
    34554, 67665, 1293, 34774, 59647, 150069, 59878, 87377, 51201, 137259, 161513, 141825, 78355,
    108999, 35817, 19103, 112161, 150529, 155528, 56737, 47427, 77357, 115922, 31102, 8581, 36506,
    41864, 162130, 186653, 35598, 109336, 66487, 30350, 26864, 3221, 77460, 57438, 154716, 2281,
    19241, 151672, 88610, 10770, 144563, 159002, 83433, 188412, 158855, 162155, 156568, 170792,
    136862, 29177, 75913]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [134816, 158140, 140029, 25165, 103364, 23531, 141524, 17329, 60992, 97540, 79129, 39306,
    101353, 24282, 150127, 161123, 74991]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [134816, 13560, 158140, 140029, 25165, 23531, 60992, 97540, 51176, 25929, 101353, 150127,
    161123, 155878, 8732, 74991]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [13560, 175, 307, 59630, 141524, 39306, 39346, 120855, 81790, 150113, 17329, 70923, 25610,
    54805, 17467, 35018, 97415, 110203, 155575, 158710, 36438, 15295, 68984, 71419, 3213, 155722,
    129703, 77621, 151878, 158898, 95119, 37416, 84276]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [134816, 13560, 158140, 17126, 25165, 175, 141524, 17329, 60992, 51176, 25610, 25929, 150113,
    39346, 36438, 151933, 156598, 74991]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [24159, 12, 134816, 21952, 46018, 13560, 25499, 186, 76469, 158140, 46209, 120855, 50893, 13832,
    76438, 13860, 50842, 84972, 51143, 150127, 149267, 29833, 39649, 46007, 77857, 153747, 17208,
    154603, 25929, 46186, 50908, 54664, 101353, 97415, 136486, 263, 13918, 67665, 30123, 35817,
    19103, 39050, 51176, 153209, 5995, 33531, 38894, 34554, 59647, 35115, 62120, 141825, 161123,
    78355, 135817, 150503, 131405, 103854, 150543, 161867, 140280, 56737, 47427, 36096, 122961,
    85780, 179381, 155878, 47947, 179490, 109336, 66487, 92935, 16301, 88610, 136457, 136477,
    43673, 156568, 156598, 74991, 138605, 44296, 152041, 160543, 164124, 147166]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [49157, 140029, 25165, 13840, 78271, 17353, 97540, 39063, 33969, 148486, 155528, 26878, 3221]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat := [29,25165,13840,17353,885,35129,47817]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [17126, 25165, 49227, 18810, 175, 155350, 78271, 52531, 39346, 53424, 36438, 26878, 20882,
    151933]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [29, 33677, 17126, 33405, 175, 14156, 59866, 39063, 51080, 149880, 25289, 26878, 98800]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,7,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,5,-8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,3,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,1,-8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,7,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,5,-8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,3,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,3,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,1,-8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,1,-4) (1,1,0) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-1,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-3,-8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (0,4,4) (7,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-5,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (0,4,4) (5,-7,-8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-1,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-3,-8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-1,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (0,4,4) (3,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-5,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-7,-8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-3,-4) (1,1,0) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,7,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,5,-8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,3,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,1,-8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,7,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,5,-8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,3,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,3,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,1,-8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,1,-4) (1,1,0) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-1,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-3,-8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-5,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-7,-8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-1,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-3,-8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-1,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (0,4,4) (-5,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-5,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (0,4,4) (-7,-7,-8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (0,4,4) (-3,-3,-4) (1,1,0) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,-1,-2) (1,1,0) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (0,4,4) (0,0,-1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo1.R01.NegZ
