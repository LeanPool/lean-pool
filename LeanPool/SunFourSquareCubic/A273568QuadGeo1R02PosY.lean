/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R02Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R02.PosY
/-- Packed bitset 0 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask0 : Nat := sunMask% [
  "f6f66f77ff7f6ff66f66f6ef66f66f66f6ffeffeff66ffef66f66f77f7fffefeef6fff6f6ef67f66f66f6e",
  "f66f77f77f7ff77f66ff7f6f644fefcfffff665f6fd44fef666fefcccf6ff65f6f444fff445f6f44ffef46",
  "5f7fdf5f6ff45f6f454f6f446f7fd55fff555f6fff4f44e6ff64efff4ce6ff55d7ff55f4ffccefff4ff4ff",
  "64c4ff4fc4ff44f4ff45c7ff4ccfff4cfcff5cc4ff6dccff55d5ffdddfff4fcfffffffff5ddf7f5d775f5d",
  "df5f5d555fff555fffffff7d555f5d555fffffff5d5fff5ddf7f7ff7ffddf55f5dd57f5dd5ff5fd55fffff",
  "ff40ef4ff88fff103f4f22ffefd55f4ffaafff4f8f5fa9cfcf24ff7ff44fff204f4ff1ff5f1cff5f805f6f",
  "193f7f15ff7f1f1fff830f4ff2f04ff0ff6ff4ff6ff0f0cff0f0fff0ff4ffff05ffffafff1f4cff0f2fff0",
  "f24g10/27ffff14ffcf46ff1fffffdf55ff2ff4ff4644f64cf6ffeeecfc4d45fcccccf4444ffdfc45ff444",
  "4f44444f4544ffe66e6fffffff4cf45fffffff5d557fffffff5d555f4f4f4f4ff0ff44ffff00f2ff04f8ff",
  "70f0ff00ffffcff8ff28f0ff11f5ff8ffffff4f6ffa0fffff8f0ff00f2ff08f4ff11f1ff19f1ff8g113/cf",
  "b8cfca9fffffffffeebeefcf98cfca98cfcfdcdfefdccfca9ccfcaf8ffcf9fcffbffefcefadffbd8efcf9c",
  "efffdddfffffffca9fcfef644fffffffcf764fffffffff6c4ffff44fffffffef54cfcf444fcf44ffef6e6f",
  "ffcf6fefff5fef676fcf4c7fdfd75fffdddfcf4f4f41205f008f7f00224f2fba6f40804f8888cf6f22ff21",
  "434f20046f0020ff00024f22af6f9ff9df0040ff0804ff91f15f1b115f820ffff030fff08f6fff224ff090",
  "fff008fff00f6fff045fff404ff80f4ff444fff4464ff4cf4ffffffff0504ff80ffff1d15ff9115ffa0f4f",
  "ef666f1f9f7f1f226f0f904fcf88cf0f204f4f005f2f405f0f044f1f11ff1f135f1fff5g13/4f04ef1fffd",
  "f1f115f0f0f4f446cff44cf6f022a4f11995fffffff00084f4f085f2848cf000c4f2108ffffffff4ccf4f0",
  "8ff7f10484ff80cef31db5f19395f13ff5f502fff128f6ff9bbdf10904ff2226f54464f5f005f31405f153",
  "55f9000ffffffff11afffd8f8df18f04f18046fffffff19515f12ff6f40ff4f00ff6f44ff4f00ff4f42ff4",
  "f99ffdfffffdff0ff4f00ffcf0fffff00ff4f00ff4f2aff7fffff4f2aff6f35ff5f19ff5f02ff4f4f224fc",
  "fff6f4ff24f6f9f4f4f8f4fff004f4f005fefc8cfcf044f4f00ff4f124f4f9f4f7ff05f4f4f4ffff46f5fd",
  "75f5f117f4f0f4f40224f408f6f0026cg19/4f02dff0424fc0064f888afff40a4fffffff48f2ff44564f08",
  "0f6f11d35f1d13ff020f4f44764f008f6fff674fffffffff88cf04004f4f105f21c04ff8accf0200ff001b",
  "cf0f8f4f08f05f01c1ff28046f15dbff1d915f220f4f"]

/-- Packed bitset 1 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask1 : Nat := sunMask% [
  "f6f66f77ff7f6ff66f66f66f66f66f66f67feffeff66ff6f66f66f77f7fffefeef6fff6f6ef67f66f66f6e",
  "f66f77f77f7ff77f66ff7f6f644f6fcf7fff665f6fd44f6f666fefcccf6ff65f6f444fff445f6f44ff6f46",
  "5f7fdf5f6ff45f6f454f6f446f7fd55fff555f6fff4f44e6ff64efff44e6ff55d7ff55f4ffccefff4ff4ff",
  "64c4ff4fc4ff44f4ff45c7ff44cfff4cf4ff54c4ff6dc4ff55d5ff5ddfff4fcfffffffff5ddf7f5d775f5d",
  "df5f5d555fff555fffffff7d555f5d555fffffff5d57ff5ddf7f7ff7ff5df55f5d557f5dd5ff5f555fffff",
  "ff406f4ff88fff103f4f22ff6f555f4ffaafff4f0f5fa9cfcf24ff7ff44fff204f4ff1ff5f1cff5f005f6f",
  "193f7f15ff7f1f1fff030f4ff2f04ff0ff6ff0ff6ff0f04ff0f0fff0ff4ffff05ffff27ff1f44ff0f2fff0",
  "f24g10/27ffff14ffcf46ff1fffffdf55ff2ff4ff4644f64cf6ffeeecf44d45fcccccf4444ff5f445ff444",
  "4f44444f4544ff66666fffffff4cf45fffffff5d557fffffff5d555f4f4f4f4ff0ff00ffff00f2ff04f0ff",
  "70f0ff00ffffcff8ff20f0ff11f5ff8ffffff4f6ff20fffff8f0ff00f2ff08f4ff11f1ff19f1ff0g113/cf",
  "b8cfca9fffffffffeebeefcf98cfca98cfcfdcdfefdccfca9ccfcaf8ffcf9fcffbffefcefadffbd8efcf9c",
  "efffdddfffffffca9fcfef644fffffffcf764fffffffff644ffff44fffffffef544fcf444fcf44ffef666f",
  "ffcf6fefff5fef676fcf447fdfd75fffdddfcf4f4f41205f008f7f00224f2fb26f40004f8888cf6f227f21",
  "434f20046f0020ff00024f22af6f9ff9df0040ff0804ff11f15f1b115f020ffff030fff08f6fff224ff090",
  "fff000fff00f6fff045fff404ff00f4ff444fff4464ff4cf4ffffffff0504ff80ffff1d15ff9115ff20f4f",
  "6f666f1f9f7f1f226f0f904fcf88cf0f204f4f005f2f405f0f044f1f11ff1f135f1fff5g13/0f046f1fff5",
  "f1f115f0f0f4f446cff44cf6f022a4f11995fffffff00084f4f085f20484f000c4f2108ffffffff44cf4f0",
  "8ff7f10484ff80c6f31db5f19395f13ff5f502fff128f6ff9bbdf10904f72226f54464f5f005f31405f153",
  "55f1000ffffffff11afff98f8df10f04f18046fffffff19515f12ff6f40ff4f00ff6f04ff4f00ff4f42ff4",
  "f99ffdfffff5ff0ff4f00ff4f0fffff00ff4f00ff4f2aff7fffff4f2aff6f35ff5f19ff5f02ff4f4f224f4",
  "fff6f4ff24f6f9f4f4f0f4fff004f4f005fefc8cf4f044f4f00ff4f124f4f9f4f7ff05f4f4f4ffff46f5fd",
  "75f5f117f4f0f4f40224f008f6f00264g19/4f025ff0424f00064f888afff4024fffffff08f2ff44564f08",
  "0f6f11d35f1d13ff020f4f44764f008f6fff674fffffffff88cf04004f4f105f21404ff8accf0200ff0013",
  "4f0f8f4f08f05f0141ff28046f15d3ff1d115f220f4f"]

/-- Packed bitset 2 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask2 : Nat := sunMask% [
  "g111/dg29/dg17/dg47/dg35/dg11/dfffffdfffffdg89/dg11/dg35/dg17/dg24/dg11/dg17/dg29/dg34",
  "/ddg17/dg16/ddg10/dg12/dg16/ddg16/ddfffffdg328/ddg15/bfffffffdg10/ddfffffffffbffffffdf",
  "fffbfdg11/dg27/bg19/dg11/dg17/dfffffdg47/dfffffffffbdg10/bfffffbfffffbdffffbdg16/bffff",
  "fbdffffbfffffbg12/dg17/dffffbg24/dg17/dfffffddfffffdg11/dg34/ddg21/bg11/bg23/bfffffbg6",
  "5/bg17/bg13/dg35/dg41/dffffdg29/ddffffdg41/ddg11/dg17/dfffffdg11/dfffffdfffffdg11/dg35",
  "/dg27/bfdg16/9dffff9dffffddffffdg41/dffffbfdg41/dfffffdg17/dg17/dg29/dg21/bbdfffbfffff",
  "ffdffffbdfffbg12/bdfffbfffffffdg16/bffffffdfffbfff"]

/-- Packed bitset 3 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask3 : Nat := sunMask% [
  "g243/dg11/dfffffdfffffdg89/dg11/dg53/dg24/dg11/dg47/dg466/ddg15/bfffffffdg10/ddfffffff",
  "ffbffffffdffffbfdg39/bg31/dg82/dg23/dffffbdg16/bfffffbdffffbg18/dg17/dffffbg48/dg18/dg",
  "34/ddg239/dg34/dg47/ddg135/bg18/9dffff9fffffdfffffdg41/dffffbfdg41/dg23/dg75/bg17/bg17",
  "/bg35/bfff"]

/-- Packed bitset 4 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask4 : Nat := sunMask% [
  "g111/dg47/dg83/dg11/dfffffdfffffdg89/dg90/dg11/dg47/dg466/ddg15/bg18/ddfffffffffbg11/b",
  "fdg39/bg31/dg81/bdg16/bffffffdffffbdg16/bfffffbfffffbg18/dg17/dffffbg67/dg165/bg67/dg4",
  "1/dg34/dg60/dg35/dg23/dg35/dg27/bg18/9dffff9fffffdg47/dffffbfdg65/dg17/dg57/bg17/bg12/",
  "bffffbg35/bfff"]

/-- Packed bitset 5 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask5 : Nat := sunMask% [
  "g111/dg47/dg47/dg35/dg17/dg95/dg11/dg53/dg24/dg11/dg17/dg29/dg34/ddg17/dg28/dg47/ddfff",
  "ffdg328/dg16/bg29/bg11/bg41/bg31/dg17/dg53/dg10/dg10/bfffffbffffffdffffbg17/bg11/bffff",
  "fbg12/dg17/dffffbg24/dg23/ddg17/dg34/dg130/bg17/bg13/dg35/dg137/dg17/dfffffdg17/dg17/d",
  "g35/dg52/ddffffdg47/dffffbfdg47/dg17/dg47/dg27/bg13/dfffbg13/dfffbfffffffdg23/dfffbfff"]

/-- Packed bitset 6 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask6 : Nat := sunMask% [
  "g448/dg11/dg47/dg35/dg17/dg17/dg59/dfffffdg353/dg11/dfffffffffbg11/bfdg39/bg31/dg17/dg",
  "53/dg39/bg17/bg11/bfffffbg35/bg49/dg17/dg35/dg129/bg349/dfffffdg57/bfdg41/dfffffdg17/d",
  "g47/dg23/dfffbfffffffdfffffdfffbg13/dfffbfffffffdg23/dfffbfff"]

/-- Packed bitset 7 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask7 : Nat := sunMask% [
  "ffff7g10/77ffff7g35/7g17/77ffff77g16/77fffffffff7d5fffffffff7f5ffff7g17/7ffffff5fff7g1",
  "1/7fdg10/5dffffd5fffff7g10/55fffffdg22/7fffffdg11/7fffffdfffffdg29/7fffffdg33/d775g16/",
  "5g15/d7dg10/7g16/df55ffff57g10/55g11/7g11/dg11/dg17/dg29/5g11/7g20/bf9dffffffffdfffff9",
  "ffdffffffffdfffffffbfffffbfff9fdfffbfbg23/ddffffdg11/ddffbffdg22/7g11/7fffff77fff7f7g1",
  "0/7ffff7g60/7fffffdfffffdg11/bfffbf9fffffdg27/bfffffff5g130/b9dg15/bg24/dfffbbffffbfbf",
  "fffbfdg38/bbfdffffddg22/ddffffdg11/ddg29/dg22/ddfffffdff9397g15/bffff9f9g11/bfff97f7ff",
  "93ffff9bbffff3fffffbg10/9fdfffffdg11/d7ffbbfffff3bg17/7fffffbg11/7ffffffdfffbg13/dg16/",
  "7dg16/7ffffbg130/9bfdffffffffdg11/9ffdff93ffffdbg16/9fffff9ffdg20/bg113/dff5g11/5ff9ff",
  "dfffffdffdg11/9ff5g17/5ffffffffbff7fffff5fffff7g11/dfffff7fff7f5g10/7ffffbfdg10/7ffff7",
  "37ffff9dg10/7ffff7g12/55fffff5g16/d7fffbfffffbbg12/dg29/dfffffffffbfffffbfdg17/dg23/df",
  "fdffdg28/5fffff77ffdfd5g17/dffffffffdfddffff5fffffd7g10/55fffffdf"]

/-- Packed bitset 8 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask8 : Nat := sunMask% [
  "g448/dg11/dg47/dg465/bg17/bg41/bg49/dg23/dg99/bffffffdg22/bfffffbfffffbfffffbg30/dffff",
  "bg239/bfdg197/dg11/dfffffdg41/dg35/dg27/bg18/bfffff9g53/dffffbg19/dg47/dg151/"]

/-- Packed bitset 9 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask9 : Nat := sunMask% [
  "g337/dg35/dfdg35/dg36/dg11/dg47/dg32/bfbdg26/dg13/bfffdg37/dg15/bffdg136/dg17/9fffffdg",
  "166/bbdg40/dfffbg14/dg47/dg22/ddg16/dg60/dg26/9fdg21/9fffffdg47/bg269/bbffffdg17/dg29/",
  "bg116/dg59/dg88/9g64/bbg12/dg45/bfdg41/dg109/"]

/-- Packed bitset 10 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask10 : Nat := sunMask% [
  "g243/dg17/dg41/dg71/dg35/dg36/dg11/dg82/bdg17/dg83/dg328/bg16/bg24/dg58/bg30/ddg16/dg3",
  "0/dg29/dg21/bffffff9g22/bg11/bg41/bfffffbbg46/bg53/bg131/bg29/bg169/dg23/dg83/dg40/dg3",
  "0/dg27/bfffffbbg58/bg90/dg41/dg20/"]

/-- Packed bitset 11 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask11 : Nat := sunMask% [
  "g111/dg131/dg17/dg113/dg47/dg24/dg11/dg17/dg29/dg34/9dg17/dg16/bg11/dfffffbg23/ddg16/d",
  "dfffffdg328/9g16/bg29/bg11/bg41/bg31/dg17/dg53/dfffffdfffbdg16/bffffffdg22/bg11/bfffff",
  "bg12/dg17/dffffbg49/dg17/dg17/dg153/bfdg59/dg137/dg11/dfffffdfffffdg17/dg17/dg35/dg46/",
  "bfffffddg52/dffffbg49/dg17/dg47/dg41/dg17/dg11/dg23/dfffffff"]

/-- Packed bitset 12 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask12 : Nat := sunMask% [
  "ffff7f7fff7f7fff7f7g11/7g21/7g23/7fffff7g13/7fff7f7ffffffffd5fffffffff7fff7g13/dffffff",
  "f7f7ffd5fffdf5fffdfffffff7fffffff7fff5fffff7f7f5f7fffffffff5d5fffffdffdffff7dffff5ffff",
  "f5ddfffddfffffdffff7fffff7dfdff5fdfffdfffff5dg10/5dfffffddfff7fddffdddfffffffff5fdffff",
  "fffff7fff7fff7f7g15/5fffffffff7ffd5fffdd5g26/dfd5f7fdd7ffdddff7ffddffffffffdff7ff9ffff",
  "5f7f7fffffffddffdfffbfff7fbf7ff9ffdf3fff7ffddfff3dff7ffbffff1dff5ff9dfff1b3f7f9g13/5f5",
  "fffff5ffbfffffdffffffffdg17/7ffffffffbffdff9fffffdff7g17/5fffff7ff9ffffffff5fffff5ffff",
  "fff7fffffffffdfddfd5fddfddf7dg11/dfd5f5ffddfdg29/7fff7fffffff5ffd5f7g224/dffdbg12/bg11",
  "/9g12/dffdb9dffdbfbffdffffffbg13/dffdfbdffffddffffffffdfdg30/ddg16/ddfffffffdfdg19/dg2",
  "1/dddfffdfdffffffffbfffffd7fffffbbfff9f9ffffbfffffbffff9fffffbbffffdfffffffbfffbbfffff",
  "fbfff9fdfffffffff9f9ffff1dffff7ffffdfdfffdff7fffffdffdddfffdf9ffff3fffffff7ffffddfff9f",
  "5ffdfffffdff7g14/dfd5fff1ffffdd9ffff3d5fffdfdfffffff5fff7f5f7f7f1fd95fdff9dfbfffff7f7f",
  "7ffffddf9fddffffdbffffffffbg17/5f5dffdfffdfff5d5fdf5f5ffdffff5dff7f5fff5f19ff5fffffff3",
  "g17/1bffffb9g16/3bfffffbff5ffbffffbfffdf3fff7f5fff5ffffffffbg11/bfbffffffff7fffff7fbff",
  "ffbffff3fbfffbbbbffffffffbbbffffbfbg20/3fffff7ffffffdff5fffff7fddff5ff9ffdfdbffdfbdg11",
  "/9ff5f9fffdf9ffffffdff7fbbffffbfff7fffff5fbbff7fbfffff9fff5fdfff5fffffdfdfffffdg15/dff",
  "fffffffbffffffddfdfdfdfffdfffdg15/dfffdffffffdffffdfdfdffdffdfdffffdg10/dd7g23/3ffff9f",
  "f5fdb9fffbbbffffdfb7fffffffddffffffdf7f9b1f7f99dbff9f1fffdf5f7fffff5f1fff7g16/bdf3ffff",
  "f7fff7f7fffdfffbfdf9f9bff1ffbffbfbfff9ffbdfffdfff3f9f7fffdbff1f9f5fffffff"]

/-- Packed bitset 13 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask13 : Nat := sunMask% [
  "ffff7fffffff7fff7g13/7g45/7fffff7g17/7f7fffffffff5g35/7f7fff5g17/7g17/7f7fff7g11/5ffff",
  "fdfffffff7fffff7g23/7fffff7fffff7g23/7g11/7g29/7fffffff7f7g15/7fffffffff7fffdg35/5g17/",
  "dg11/7g19/dfffdg17/df7g11/7g11/7fff5fffffff5fbf7g23/dg17/dg41/7g17/7fffff7g11/5fffff5f",
  "ffffff7g23/7g15/7f7g51/7f7g227/dg43/bfffffffffdg41/dg33/dg17/dg29/dg23/dfffffdg21/bg29",
  "/bg17/bg29/7g41/7g13/dg51/7g23/7f7g49/bg17/7g13/7f7g13/7fff7g11/dg49/7fffffffff5g19/7f",
  "ff7g113/dfffffffdfffdfffffdfdfffdg17/dg25/bfffffffffdg13/9fffdfdfffffffffdfffffffdg33/",
  "dg49/dfffffdg17/dg33/dg37/dg11/dg15/5fdfff7g25/7fff7f7fffdg29/dfffffff7fff7fffffffdfff",
  "5fffffff"]

/-- Packed bitset 14 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask14 : Nat := sunMask% [
  "ffff7fffffff7fff7g59/7fffff7g17/7f7ffffffffdg10/7fff7g23/7fff7g35/7f7fff7fffffffff7dg2",
  "6/7g23/7ffdff7g11/7g11/7g14/dg62/7ffddffffdg29/ddf7ffd7g10/dg12/7g19/dfffdg17/df7g11/7",
  "g11/7fff7fffffff5fff7g23/dffffffffdffffffffdg26/bg11/dg20/5fffff7g11/7fffff5g19/dffddf",
  "ddfddf7dg11/dfd5f5g47/dffdff7g224/dg16/bg24/dffdbfdffffffffdg41/dg32/ddg16/ddg29/dg22/",
  "dffffffdg21/bffff9f9g15/9fffffbbg24/bfffffdg16/7g12/dg41/ddfffbg30/ddg15/3dg22/7f7f3g7",
  "9/7f7fffff7g19/59g10/7g17/7bfffffdg16/7fffffffffdg19/7g114/dff5fffffffddff5ffffffffbff",
  "dffdg11/9ff5fdg12/dg14/7fffff5fffff7fffffff9fff7fdfff7fffffdfffffffdg32/ddfdg11/dg15/d",
  "g19/dfffffdg17/dg33/dfdg35/dg17/dfffffffff5g25/7g11/7g33/dfffffff7fff7fffffffdfff7ffff",
  "fff"]

/-- Packed bitset 15 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask15 : Nat := sunMask% [
  "ffff7f7fff7f7fff7g59/7fffff7g13/7fff7f7fffffffffdg41/dfffffffffdg29/dg27/7dg34/7dffff7",
  "g11/5g11/7g29/5fdfffffffff7fff7g31/7fff5g39/dfffffffff7g15/7ff9ffffdg30/9ffff7ffffffdf",
  "fff7dg10/7fff7fffffff5bff7g17/5fffffdffffffffdffffffffdg26/bfffffdfffffdg20/5fffff7g11",
  "/7fffff5g20/dffdfffffff7g12/dff5f7g35/7fff7fffffff5fff5f7g228/bg52/dg23/dg17/dfdg59/dg",
  "41/dg22/d7g10/bg17/9fffffbfffffdg42/7g10/dg44/dffffffffdfffffdg20/dfff1g11/3fffffdfdff",
  "fffff7fff7f5fffffffffdg23/dg53/5fdfff7fffffff7dff7ffffffff9g10/7g17/7bfffffdg16/7fffff",
  "ffff5g13/7fffff5fff5g110/dffdfffffffddffdffffffffbg17/9ffdg14/dg20/dg13/dfffdfdfffdfff",
  "ffdfffffffdg33/dfffffffffdfffdg15/dg19/dg12/dg11/d7g28/9ff5g14/dg10/dg11/db1f7ffffffff",
  "f1fffdfdf7g109/"]

/-- Packed bitset 16 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask16 : Nat := sunMask% [
  "ffffff7g89/7fffff7fffffffffdg41/dg29/dg32/dffff7dg34/7dffff7fdfffffffffddg10/5dg16/ddg",
  "12/dfffffffff7fffffffff7g15/5fffffffff7fffdfffff5g26/dff5fffdffffddfff7g15/7fffffffdg3",
  "5/7fff7g19/5fff5g11/7fdg15/5fffffdffffffffdffffffffdg29/dffffffffdg20/7fffff7g11/5ffff",
  "fdfffffff7g23/7g15/7f7g39/7fffffff7fff7f7g228/bg46/dfffffdg31/dfffffffffdfdg57/dfdg58/",
  "bfffffd7g10/bg17/9g35/bg11/dffffffbfffff7ffffdfffffdffffffffdffdg12/7g13/dfffdf5ffffff",
  "ffdg24/1ffffddfffff3f5fffdfdfffffff7fff7fff7g71/7g11/7f7fff7fffffffff7fff7f5fff7g13/7g",
  "17/7g23/7fffffffff5g11/df7fff7f7fff7ffffffffbg11/bg10/7g25/bg39/7fffff7ffffffdffdfffff",
  "ffddffdffffffffbg17/9ffdfffffdffffffffdg20/dg13/dfffdfdfffffffffdfdfffffdg33/dfffdfdg4",
  "1/dfdg12/dg10/dd7g28/dff5g14/dg24/5f7fdddg11/7f7fffff7f7fff7g31/7g13/bg29/bfffffffff7f",
  "ff7fffffff"]

/-- Packed bitset 17 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask17 : Nat := sunMask% [
  "f7fffff7ffffeg12/7g10/eg29/efffffeg18/7g10/e7ffffffff4g17/cfefff6fffffffefff5fffff5fff",
  "ff5fffffffefff5fffffffefff5fefff6fffff6g11/5fefff6ff7fffff7ffffcfeg10/7g10/efffffe7fff",
  "fcfefffffffffd7ffffefefffffffffdg11/d7g22/dfffffdfff7g15/7g13/dfdf7f5g29/5fffffffdffff",
  "fdfff5g11/4g11/5fffffffdfff5g13/efffffffff7fffffffefffcfffffffdfff5fcfffefffff7fffff7f",
  "dfffffffff4fffffcg17/cg29/cg11/4g11/7fffff6fffff6g11/5fffffdff7g22/efffeg14/7ff7ffffff",
  "feffffff7g26/7g11/7fefffeg223/dbbg15/cfffffffbfffcfffffefffffdfbfffcfffffcfbffffbffffc",
  "ffffffbg22/cbbg15/cg15/5g17/dfcfff5fcfefffffefffffffffefff5feg11/dfffdfffffdfcfff5ff77",
  "ffffbbfffffafffffbffff3afffffbg10/3ffffff2fffffefffffaffff3ag10/3fffffbg12/3ffff33ffff",
  "77ffff7ff7fffef5fffffffffefffff7fffffff7fffffcfff6f4ffffffff7ef4g21/effff7ff7fff7f5fff",
  "ffcfffffffffbfffff3f7fffffffefafffbf3fffefffffefffffaf2f7fbfbfffffffffbg19/afeffffffff",
  "f7f7fffffffff6fffffff7f8f2f7g13/9f3fffdfffffffffcf9f3fffefeg11/efffafff7f9fff4fffafffb",
  "fff5fbf3f7fbfff7g14/bbffffbfffff3af6g11/7fffffffbfbfffbfbfffffffffb3ag27/bfff7ff3ff6ff",
  "fffdfffffffdffffffbffdfdfffdf9g12/bffdf9fffdfffffff9fffdfffffffbfffffffffdffbffffbffff",
  "f9fffdfdbffffffffdfdfffffcg11/cfafdg11/dfefffdfcfafdg13/eg11/dg15/dfffffffcfbfdff77fff",
  "f7ffffdf7g25/dff7ff5fdg12/7ff5g13/d7ffffffff7fd7ffffdf7ffff77f7fff7f4fdfff7fff6f5fffff",
  "ffffbfcfff3fffcfff5fffff4fffafcf8fafff8fffdfefafff8fffdf8fffffffaf6fbfffff9fbf5fef3fef"]

/-- Packed bitset 18 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask18 : Nat := sunMask% [
  "g12/eg23/eg29/eg35/eg163/eg17/eg151/eg19/dfffdg31/efffeg11/dfcfffeg23/cfffffdg17/cg29/",
  "dg11/cg23/eg11/dfffffdg25/efffeg25/eg275/dg25/bg15/dfbfffffffffdfbg39/dfbg31/dg17/dg53",
  "/dfdg159/dfffffdg11/dg35/dg21/bfffffffffefffffbfffffefffffefffffafafffbfbg53/eg11/ag41",
  "/eg11/eg67/eg19/bfffffbg41/bg23/dg11/dfffff9g17/9g11/9g35/9fffffdg17/cg11/eg15/dfefffd",
  "fcfefdg13/eg35/cfbfdg13/dg27/dfffffdfdg15/dg13/dg17/dg15/cfdg21/cfffbfffcfffdfffffcfff",
  "afefafafff9fffdfefefffffffffcfffffffefffffffffdfffdfefbfff"]

/-- Packed bitset 19 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask19 : Nat := sunMask% [
  "g112/dg35/dfffffdfffffdg23/dg23/dg161/dg35/dg17/dg31/dfffdg47/dfdg27/dfffffdg17/dg29/d",
  "g47/dfffffdg331/dg47/dfffffdfbg39/dfbg31/dg17/dfffffffdg45/dfffffdg15/bg11/bfffffbg17/",
  "bg11/bfffffbg29/bfffffbg49/dfffffdg47/dg37/bg17/bfffffbg135/dg73/bfffffbg41/bg15/dffff",
  "fffdfffffffffdfdfffdfbg15/df9fffdfffffffdg35/9fffdfdg17/dg27/dfffffdfdfffdg49/dfbfdg13",
  "/dg27/dfffffdfdg47/dg15/dfdg19/bfdfffbfffdfffdfffffdfffbfffffbfff9fffffffbfffffffdf9ff",
  "fffffbfffffffffdfffdfffbfff"]

/-- Packed bitset 20 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask20 : Nat := sunMask% [
  "g228/dg47/dg53/dfffffdfff7g29/dfffff5g29/5fffffffdfffffdg15/5g19/dfffdg23/7g23/5g11/7f",
  "ffff7g11/5fffffdg17/dg29/dg23/7fffff7fffff7g11/5fffffdg47/7g41/7g11/7g230/bg28/dg17/df",
  "ffffdfbg39/dg17/dg41/dg35/dg141/5g23/7fffffdfff7f5g41/7fff7f5fffffdg51/7g47/7f7g17/7fd",
  "fff7g59/7fffff5g11/7fffff7fffff7g14/bbffffbfffffbbg29/bg11/bg51/dffffffbffffdg18/bg41/",
  "bg10/dfffffdfffffffffdfdfffffdg11/dfffdg11/dfffffdfffffdg41/dg27/7g31/7g41/7g15/7f7fff",
  "ff7fffff7g15/bg13/7g15/bg29/bf7g11/7fff7fff"]

/-- Packed bitset 21 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask21 : Nat := sunMask% [
  "g12/eg23/eg29/eg35/eg125/cfeg21/efffffefffffffefffffffffdfffffefefffffffffdg35/dfffffd",
  "g33/dfff7f7g29/5g13/dfff5g31/dfff5g23/7fffffffeg15/5fcfffefffff7g17/4fffffcg17/cg29/cg",
  "23/7g11/7g11/dfffffdg25/efffeg25/eg33/7g11/7g265/eg11/cfffffdfbg39/cfbg57/dfefffffeg15",
  "5/7g37/7fffffdfff7f5g45/7fdfffffdg15/bfffffffffefefffbfffffefffffefffffff6f7fbfbg41/7f",
  "7fffffffff6fffffffff8g41/efeg11/efffffff7fffff4fffeg11/7f7fbfff7g15/bg11/ef6g27/bg11/a",
  "g27/bfff7fffff7g13/dg11/dfffff9g29/bg35/9fffffdg11/dfffffcg11/efeg13/dfffffdfffefdg25/",
  "dg75/7g41/7g17/7fff7fefffff7g17/efffffffefff7fffff6fffffefffffffafffffeg21/7fffffffbff",
  "f7fef3fff"]

/-- Packed bitset 22 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask22 : Nat := sunMask% [
  "fbf33b3bfb337fff7ffbf7333bf3b37fff77g10/333ff337fff7773bfff3ffffff3bf3337ff777bffbbbff",
  "ffff3ff7333bff33bfb19bbf999b5f7f573f15131ff393fff557ffffff1ff9331f1f57ff55771f1f1g13/5",
  "f5d571f1113ffffff1f11ff1f9f13dff7df7f5fd7dfffdf5f55d75ff5d7dff5d7ffffff5ffdf75f55dfff5",
  "5d75f5fd7ffffff5f5dd75f55d7dfdddg13/5fdfd7b9b11f7d5d57ffffff395d1739f1977df557ffffff3f",
  "f93ffd5557fd5557391f57ffffff3951177f55573f1117ffffffff1137bb9f17bbb33b391b5bffffdfffff",
  "ff19f3db5df7ffffffff9ffbbb19131ffd7f5f1d1f1bffffff3b733f5f577f1f331bg12/1b9ffbbbb15f3f",
  "19577dff5fbd9ddg10/ddfffffff3ff97739135ffd55573d1f77g14/55573f1977ffffff7f5577bb9f57ff",
  "ffff7f7f7f5d7fff5d555f5df5df5df55fffffffdffd7f5f5d5ffd555f5d7f5fffffff5f55ff5f5f5f5f55",
  "5fffffff5f557f5fdfdg115/391f1b5d7fff991f5b3fffbf5dg10/1fff3bfffffffd5f5f1f1f1bffffff3f",
  "5f1b5f5fffff1ffbffffff1f1ffb1b9f1b99b11b3979135d7f573b3733fffffffdf557ffffff3ffd331951",
  "17fd5577197f13ffffff9fd99bffffff9f111fffffffbf99bb1b9f53dffddfffdddfffffffdffddffffddg",
  "13/dffdffffdfdfffdddfdfdfffffffffdfdddfffffffdffdg10/ddffffdfdff9b91fffffff5d7f57593d1",
  "359ff935dfd57ffffff5ff973591f17fd5d57591ff3ffffff59d9935ffdd7g12/7f3b3f5b9ff3d9b19bf91",
  "993dg11/59f1937ff7f7ffffff5ff9b35f1197ffffff5d5fd7fffffff951f35f55d75f1f93ffffffff11b3",
  "fb9f9bf9f11f3959535d7f7f195d1319f1975dfd57ffffff1ff933995157ff5557g18/5f55575f5557ffff",
  "ff5f5577dfdf57ffffff391b975d7fd71917f7ffffff7ff7f7ffffff9ffbbf19139ffddfff191f97ffffff",
  "1d539f5f57d71f1f9fffffff1f33b71b9f97g108/ddf55ff95d13dd7f779915f3b9ff93ddf557ffffff9ff",
  "9739f1117fd5557ddff53ffffff99f99bdf55579f1113ffffff9f91339b9f1f99ff1b3d191b5d7f5fb99df",
  "bfdfddf5dff5fffffff1fffbf195f1ffd5d5f195f1bffffff39591bdf5f5g13/1f1f3b1f9ffb9bb11b3b19",
  "135f7f5f1b5ff3fffffffff557ffffff5ffd771f1f17ff55771b3f13ffffff1b51135f5f771f1113ffffff",
  "1f113f5fdf5fddf55ffdfd57fdff577dfd5fffffff5df5d7ffffff5ffd7f7ff777fdf557fdffd7ffffff5d",
  "f557fff5575ffd5fffffff7ff577ffff57"]

/-- Packed bitset 23 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask23 : Nat := sunMask% [
  "fffb7g11/7ffbf77ffbffffffff7g16/3fffff7g17/77ffff77g16/7g22/7ffffff7g11/7g16/5fffffdg2",
  "4/dg16/77g141/dfddffff55g14/d57ffff77g23/55fffd57g10/77fffdf5g17/dfffffffdfffdg21/3g25",
  "/7fdf5f7fdfff7g15/dfffffbb5g11/5ffffddg11/dg10/97fff53ffff57ffffbg17/55fffffd7g10/77ff",
  "fff5g22/77fddfddffdf55g10/d7fffdffffdd7g24/7g146/dffff99ffdg37/bfbfffffffffbfff5fdfdg1",
  "5/bfbfffdf9f5ffbfbdg28/ddg10/dfffbfbffffffffdg37/bfffdfdfdfffffdg13/dffddffffddg16/dff",
  "ffdg24/ddfffffffdg19/dfdg17/7fffff7fd9g23/9fffffdffffddg10/ddffffdg21/7fdbffffffbbg46/",
  "9g29/57dfffdg11/37ffff9ffffffbg14/9fffdg19/bfffffffdbffffdg27/dfddg38/9bg22/bffffff91f",
  "fffddg15/9dffffdfdfdfffdg11/7fffdb9g115/7g11/7f9ffdg11/dg11/b7ffff3ffffffffdg11/dff9ff",
  "fff77ffff57g10/77fdfff7ffdff5ffffffffd7f7fbffffffffddffdff5fffffffbffffff9dffffd5fff9d",
  "g10/bbf95fdf5f5g13/bf3f7fdfdfffffbbg12/dg16/dg11/dffffbg11/bfffffffffdff9ffffdg15/bfff",
  "ffdfdfdg34/5g11/d7ffffffffdfffffdg13/77ffff5fffffd7g10/77fffff5f"]

/-- Packed bitset 24 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask24 : Nat := sunMask% [
  "g16/7g34/7fffff7g17/77ffff7g17/7g22/7g35/7g214/d77fffff7g23/7fffff57g10/77fffff5g17/dg",
  "11/dg47/7g11/7g21/bbdg11/7g28/bffff77fffff7g23/7fffffd7g11/7fffff5g26/dfdfffdf5g11/dff",
  "fffffffdf7g269/bdg40/dfffbg56/dfffffdg22/ddg16/dg60/dg26/9g23/9fffffdg44/7ffbffffffbbg",
  "46/bg30/7g17/7g165/93ffffdg17/dg29/bg158/7g41/7g23/5g23/dg47/7g23/7fffffffffbbg12/dg45",
  "/bg43/dg34/7g41/7fffff7g26/"]

/-- Packed bitset 25 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask25 : Nat := sunMask% [
  "fffbg47/bfffff7g23/7g17/7g58/7g30/dg17/7g165/d77fffff7g23/5fffffdg11/7ffffff5g29/dg47/",
  "7g33/bb5g40/9ffff73fffff7g23/5fffffdg18/5g28/dfffdfdg11/dfffffffffdf7g220/bg13/7g27/bf",
  "5ffbfbdg40/dfffbfbg54/dfffffdg22/ddg16/dg60/dg50/dfffffdg17/dg29/bffffffbg47/bg30/7g17",
  "/7g165/9fffffdg17/dg29/bg145/dg17/7g23/dfffff7fffffdg11/7fffffffffdff5g23/dffdg17/9fff",
  "ffdg17/bg36/bbg12/dg16/dg11/dffffbg11/bg12/9g30/dg34/dg11/dg29/7fffff5fffffdg20/"]

/-- Packed bitset 26 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask26 : Nat := sunMask% [
  "fffbg18/7g28/bfffff7g23/7g17/7g106/77g165/df7ffff77g28/ddg11/7ffffdf5g25/dfffdg47/7fff",
  "dfffdg25/bb5g40/9fffff3ffff77g22/d5fffffdg11/7ffffff5g32/dg13/dg281/bdg40/dfffbfbfffff",
  "fffdg37/bfffdfffdfffffdg13/dffffffffddg16/dg29/ddfffffffdg21/dg23/7g32/dg47/bffffffbg7",
  "8/7g16/37g11/bg14/dfffdg19/bffffffffbg34/ddg38/dg23/bffffff9fffffdg30/dg11/7fffdb9g129",
  "/dg26/bfffff3g23/9fffff7g17/7ffdfffffffff5g23/dg13/bg33/5fffdf5g13/bg13/bbg12/dg28/dg1",
  "6/bg12/9ffffdg21/dfdfdg46/dfffffffffdg19/7fffff5fffffdg11/7ffffffff"]

/-- Packed bitset 27 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask27 : Nat := sunMask% [
  "ffff7g11/7ffff77g11/7g22/7g17/77ffff7g17/7g22/7ffffff7g59/dg16/77g165/df7ffff77g23/ddf",
  "fff57g10/77fffffdg17/dg11/dg47/7g11/7g21/bbdg11/7fffffdg11/dg10/bfffff3ffff77g22/75fff",
  "ffd7g11/7fffff5g23/7ffdfddffdg13/d7g280/bdg29/dg10/dfffbfbg54/dfffffdg22/ddg16/dg30/dg",
  "29/dg23/7ffdg23/9fffffdg44/7ffbffffffbg47/bg30/7dg15/37ffffbg130/bg29/9bffffdg17/dffff",
  "ffffdg15/7ffffbg116/7g11/7g29/7g35/7fffff7g11/7g11/5g23/dg47/5fff7f7g17/7fffffffffbbg1",
  "2/dg33/bg11/bg12/bg30/dg46/dg29/77ffff5fffffd7g11/7fffff5f"]

/-- Packed bitset 28 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask28 : Nat := sunMask% [
  "fbfbg42/7ffffbfffff7fffbg13/77g22/7g50/9g17/9fbg15/dffdff9ffdffffffff9f35ffffbg112/df7",
  "5g22/ddg22/7ffff777ffddfdg11/7fffd55fffddg10/75ffffdf7fffbf7g19/dfffdg29/dg17/7fdfdf7f",
  "dfbg15/dfdfffffb35g28/ddfffffffbff9fffff3ffff77dfffdg17/d5fffff9g10/75ffffff5g32/dfd5f",
  "ffffffdffd7g13/dfffdg31/dffdffdfdfdg140/dg10/dg33/7fdg23/dfff7fdbb35g11/dg28/d7ffbfbff",
  "fff77fdbffdg33/bdffdfffdfdfffdg22/ddg13/dffdg12/dg16/ddfffffffdg19/dfdg29/dg26/dfffff9",
  "g11/dffffffffdg20/bffffdfbg21/dfffdg13/dffffffff3g12/dg15/d7dfdfdg11/3g12/bg38/bff9fff",
  "ffbg28/dfdfffddg11/dg24/dg25/9ffffffbfffffdg17/dffffdfdfdf9f9fffffffffdf7fffdb9g144/df",
  "fffffffbffbfffff3ffffffffdg14/9fffff5ff9g11/dff5fffffffffdff5g11/dg11/dffdff5fffffffbf",
  "fffffbfffffd7f5fbfdg10/dff5fffdfdg25/9fbbg29/dg11/dg14/9fbg12/dffffdg15/9fbdffdfffffdd",
  "ffdg26/dfdffffffffdffdfffffffffdffdg16/7fffff55fdffdg20/"]

/-- Packed bitset 29 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask29 : Nat := sunMask% [
  "fbfbg42/7ffffbfffff7g41/7g89/dfffffdg11/7g143/ddg22/7g12/dg16/55ffffdg11/7ffffff7g25/d",
  "fffdg29/dg17/7fdfff7fdg25/bb5g40/9fffff3fffff7dg22/5fffffdg18/5g32/dfdg11/dg14/dg186/d",
  "g44/7fdg23/dfff7ffbbb5g40/d7ffbfbfffff77fdfffdg37/dfffdfffffdg22/ddg16/dg38/dg21/dg56/",
  "dg17/dg29/bffffffbg48/3g29/7g29/bg83/dg62/bffffffbfffffdg17/dffffdfffdg19/dbg145/dg17/",
  "7ffffffffdg14/dfffff5g17/7fffffffffdff5g23/dffdg10/bffffffbfffffdff5fbg21/dg27/bbg29/d",
  "g11/dg16/bg12/dg65/dg41/7fffff5fffffdg20/"]

/-- Packed bitset 30 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask30 : Nat := sunMask% [
  "fffbg47/bg98/dg17/dfbg15/dffdffdffdg10/bg305/dg29/bbg41/9fffff3g10/dg17/d5fffff9g51/df",
  "dffffffffdffdg56/dfdg142/dg46/dg23/dg50/dfffbfbffffffffdg41/dg32/dg14/dffdg38/dg19/dg5",
  "8/dg17/dg29/bffffffbg48/3g29/7g16/bg12/bg41/9fffffbg28/dfffffddg62/9ffffffbfffffdg17/d",
  "ffffdfffff9g17/dg158/bfffff7ffffffffdg14/bffffffff9g133/bbg29/dg11/dg16/bg12/dffffdg69",
  "/dg65/"]

/-- Packed bitset 31 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask31 : Nat := sunMask% [
  "fffbg47/bg154/bdffffbg162/7ffff7g41/77g10/bg77/dg29/bbg41/dfffffbffff7g23/ddfffff9g10/",
  "7dg39/dg13/dg50/dg150/dg70/dg50/dfffbg10/dbg36/bdffdfffffdg26/dg17/dg38/dg19/dg58/dfff",
  "ffdg41/bffffdfbg21/dg26/7g29/7ffdfdg11/3g12/bg38/bff9fffffbg28/dfffffddg62/bg12/dg28/9",
  "g17/dg155/bffbfffff3g23/bffffffff9g11/dff7g50/bffffffbffffff7g54/bg41/dg53/dfffffffffd",
  "g29/dg23/dg28/dg23/"]

/-- Packed bitset 32 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask32 : Nat := sunMask% [
  "fffbg42/7ffffbg47/7g70/bg35/35ffffbg138/ddg22/7ffff7g19/7fffffffffddg11/5ffffdf7g25/dg",
  "51/7fffdf7fdg25/bbdg40/dfffff3ffff7fdg21/d5fffff9g11/5ffffff5g32/dfd5g10/d7g49/dffdg26",
  "9/dfffbfbffffffffdg37/bdffdfffffffffdg22/ddg16/dg29/ddfffffffdg21/dg56/dg47/bffffffbg2",
  "1/dg55/d7dfdfdg11/3g12/bg38/bff9fffffbg34/ddg11/dg50/bffffffbfffffdg28/bfdfffffffffdf7",
  "fffdfdg144/dg11/bfffff3g23/9fffff7ff9g11/dff5g50/bffffffbg60/bbg41/dg16/bg12/dffffdg17",
  "/bdg39/dfdg11/dfffffffffdffdg16/7fffff5fffffdg20/"]

/-- Packed bitset 33 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask33 : Nat := sunMask% [
  "fbfbg47/bfffff7fffbg13/7g11/bg47/7g17/dg10/77g22/dg18/dffff9fffdg29/dg29/dg23/dffdg20/",
  "bdg17/dffffbff7g17/bfffdf7ffff57fffdg12/7fffffffffbf99g11/5fffb9ffffbbg46/bg24/7fffffd",
  "fffffbg21/bbbg10/dfffffdg29/9fffffd5fffbdg18/dfffffbg66/dffdg26/7ffffffffdffdffffffffd",
  "ffdg140/bg77/bfffffddg11/dg17/dg13/dffd9fffffdffffd9g12/dbg23/9ffdbffffdg17/dg26/dg10/",
  "dfffdg13/dg29/dffffdg17/dg11/dg13/9fffdfffffddffffdg12/dbg23/bfffbg31/7g20/dff7g22/53f",
  "fffd7ffdfdg17/9ffff9fbfffffffffdfffffdg11/dg10/bff9ffb9f3ffff57g22/dfffffddg11/dffffdg",
  "16/dfffffdg25/bfffbfbfffddffffbg12/dbfffff7g22/dg112/dg11/dg10/bfffffddg10/bffbff9ff3f",
  "ffddffffdg13/bffffd7ff9f9fffffffff9ff3ffff9fffbbg40/bfffffbbg25/bg32/9ffbg14/dg26/dff9",
  "g11/9g14/3g20/9ff1ffdfffffddg29/dg13/dfffffffffdf7g17/7fffff5fffffdg20/"]

/-- Packed bitset 34 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask34 : Nat := sunMask% [
  "fffbg47/bfffff7g17/7g112/dg18/dffffdg156/bfffff7ffff77g26/bfbbg11/7g10/bg77/dfffffbg22",
  "/bbg10/dfffffdg29/bfffffd5ffffdg18/dg72/dg50/dffdg224/dg44/dfffbg10/dg38/dffdfffffdg17",
  "/dg26/dg10/dfffdg48/dg43/bfffffffffdfffffdg126/d7ffdfdg63/bff9ffbbfbffffdg29/ddg11/dff",
  "ffdg16/dg41/ddg47/dg124/dg17/dg10/bffbffbff3fffffffffdg13/bfffff7ff9g11/dff7g50/bfffff",
  "bbg61/bg41/dffbg11/9g14/bg23/dffdfffffddg29/dg13/dfffffffffdg19/7fffff5fffffdg20/"]

/-- Packed bitset 35 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask35 : Nat := sunMask% [
  "fffbg47/bg101/dg34/dg18/dg140/bg26/7ffff7g27/bg18/bbffffbbg77/dg27/bbbg16/dg29/bffffff",
  "5g23/dg72/dg53/dg140/bg144/bg13/bg27/bffffdg17/dg26/dg14/dg43/dg48/bg113/7g32/dfdg24/b",
  "g38/bff9ffbffbffffdg23/dfffffddg16/dg16/dg37/bfffdg184/bg17/bffbffbff3ffffdg18/bffffff",
  "ff9fdfffffffffdfffffff9g45/bfffffbbg58/9ffbg14/dg26/dffbg11/9g35/dffdffdfffffddg53/dg5",
  "2/"]

/-- Packed bitset 36 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask36 : Nat := sunMask% [
  "fffbg47/bg35/bg100/dg27/dg59/dg23/dg47/bg26/7ffff7g47/bffffbbg46/bg30/dfffffbg21/bfbg1",
  "0/dg35/bffffff5fffbdg18/dfffffbg120/dg140/bg77/bg66/bg37/bfffbffffdg59/dg43/dg48/bg53/",
  "bg59/7g28/dfffdfdg63/bffbffbff3ffff5g23/dfffffddg16/dg16/dg37/bfffddffffbg42/dg112/dg1",
  "1/dg10/bg17/bffbffbffbfffddffffdg22/9f9fffffffffdffbffff9ffffbg40/bfffffbbg58/9ffbg44/",
  "bg11/dg35/dffdffdfffffddg53/dg52/"]

/-- Packed bitset 37 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask37 : Nat := sunMask% [
  "fffbg47/bg35/bg65/dg10/77g22/dg27/dg59/dg74/7g23/7fffff7g16/7fffffffffbfbbg21/bbg46/bg",
  "24/7fffffdfffffbg22/bbg10/dfffffdg29/9ffffff5ffffdg18/dfffffbg66/dffdg26/7ffffffffdffd",
  "g11/dg224/ddg11/dg31/dfffffffffdffffdg41/dfffffdg17/dg26/dg14/dg13/dg78/bg110/dg25/7ff",
  "fffdfffdfdg17/dg45/bff9ffbff3ffff5g29/ddg11/dffffdg16/dfffffdg31/bfffdg161/dg11/dg28/b",
  "ffbff9ffbfffffffffdg22/9fbfffffffff9g11/bg41/bfffffbbg61/bg41/dff9g11/dg14/7g23/dffdff",
  "fffddg43/dfffffffffdf7g17/7fffffdfffffdg20/"]

/-- Packed bitset 38 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask38 : Nat := sunMask% [
  "fffb3f7bff3f7fff7ffbf73ffbfbbg17/bf7ffb3ffff7ff7g14/77ffff77ffffbbfffffff7ff7ff7fffffb",
  "fb99fffff9fffffdf3ff7bffffb9fffff5fffffff3ffd3fffffffff57ff3g19/df5f3f1f1fffffff3f15ff",
  "ffdfdfdfffff7g11/7fffffdg17/7ffdff7ff7ffff57ff5g19/d7ffffddg14/5fdfffbdf91f7fff5g14/df",
  "99f7g14/93ffdf55ffd57g17/33fffffff3fd11g10/5ffffdfdfbbbf7fb9g16/ddffdffdg10/bfffff3dff",
  "7ffd7fff7dg14/7fffdfff1f3f5g15/dffffbbb5f7fff5f7dffffbdg14/dfffffff3ffbff39f3dffd57ffb",
  "dg18/d75fff1b7fffffff7f57ffffdf5g11/7f5fffff5dfd5ffffffffdg13/d7f5ffd5g29/5f5ff55fffff",
  "ff5ff5ff7g221/ddf9bff9fffffdfffffbffbffffffffdg13/dffd9f9bffdffffdg23/dffdg10/9fffdfff",
  "ffdffddg13/dffdfffffddg16/dg10/dfffdg15/dg21/ddffffffdff9ff1fffffffff7f7fffff3ff9ff9ff",
  "fff7g10/9fffbff3ffd7ffffdg13/b9ffffddg15/7fffffffffdffdffffffbfdg11/dfffff7g11/7ff9bf5",
  "fffdfffffff5g20/5df5f1f9fffffffff37ffffdfdfffffff3fff5f5f7f7f1ffd1fdff99g13/3ff93f9ff1",
  "5fff5g29/55dfffffffff55ffdfdf7fffffff7dffdf5dffdf19g10/7g11/bfffbf19fffffdg20/bfffffff",
  "3fff9fffffff1fffffdfffdg109/ddfdffffffffdd7g10/9fffffdg10/bff9ff9ff3fffff7fffdg13/bfff",
  "ff7ff9f3fffffffff9fb5ffdfffff9fffffbfffff5f7g12/dg14/bfffff9fffffffdfff5g19/dg15/1ffff",
  "f5fdffffbb9dfffffffff7ffffbg25/d7f9fffffff7g18/35fffdf7f9f11g10/15ffdfdf7fddfd5ffdff5g",
  "19/7dg10/7ffdfffffffffdf7fffdg13/77ffff55f7ffd5fffffff7ff7ffffff5f"]

/-- Packed bitset 39 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask39 : Nat := sunMask% [
  "ffff7g11/7ffff77g52/77ffff77g16/7g29/7g24/7fffffffffdg25/7fffff7fffffffff55g161/d7ffdf",
  "ffffddg29/dd7g10/dg10/bf7g71/7fffffffdf7f7g20/bbfdffffffffdg35/9f7fffddffffdg18/d75fff",
  "ff7fffffffffd7ffffff5g23/7ffffffffdg13/d7fdg47/dffdg227/bg41/dffdbfbffffffffdg41/dg50/",
  "dg30/dg21/ddffffffdff9g14/7fffff7g22/dfffbfffffdfffffdg19/dg16/7g54/dg35/5dfff5g11/37f",
  "fffdg15/dfffff9ffddg19/bffdffdffbffffdg29/ddg10/ddffdfdg21/99g22/bffffff9fffffdg40/bff",
  "fffdfffdg110/dg11/dg17/dg16/dg12/dg22/dg11/9fffffdg17/dg35/dg11/dg35/dfffffdfffffffbbg",
  "44/dg26/bffffdfffdfdg11/dfffdfdg111/"]

/-- Packed bitset 40 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask40 : Nat := sunMask% [
  "fffbbg14/bff3g23/bffffbfffff7g17/77ffff77g123/75ffffdg157/7ffdf7ffff57g18/7fffffffffdd",
  "g11/5ffffdfdg77/7fffdfffdg24/bbfdffffffffdfffffdg29/9fffffd5ffffdg18/df5g15/7fffffff5g",
  "23/7ffffffffdg13/d7fdg33/7g13/dffdg246/bg22/dffdbfbffffffffdg41/dfffffffffdg13/dg26/dg",
  "10/dfffdg15/dg29/dffdg20/3fffffbg16/bfffffffffdfffffdg14/bg76/dg35/5dfffdg11/77ffffdg2",
  "1/9fff9g19/bff9bf9ffbffffdg29/ddg11/dffffdg22/9g26/bff9fffffdg161/dg11/dg17/dg10/bff9f",
  "f9ff3fffff7fffdg13/bfffff7ffdg11/dff5ffdg47/bfffffbfffffffdg53/bbg41/dff9g26/bffffdg18",
  "/dffdfdffffdffdg40/dfffffffffdfffffdg13/7fffff5fffffdg18/5f"]

/-- Packed bitset 41 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask41 : Nat := sunMask% [
  "fffbbfffffbg11/3g23/bffffb3ffff7g17/77fffff7ffffbbg64/dg10/77g22/dfffff1g17/dfffdg50/7",
  "ffffffffdg20/7fffffdg30/dg17/bg16/93ffff77ffdd7g26/bfd99g10/5ffffdfdfbbbfffb9g34/bffff",
  "fbdff7ffdg20/7fffffff9f3f7g20/bbfdfffffdffdfffffdg29/9ffdffd5ffffdg18/df5fff5f7g15/df5",
  "g23/7g23/7fdfff5g29/5fdffddg10/5g224/ddfffff9fffffdfffffbg25/dfffbfffffdffffdg23/dg17/",
  "dfffffdg17/dg26/dg10/dfffdg48/bffbg17/bfffffbg16/9fffbfffffdfffffdg13/bffffffdg70/dffd",
  "g32/5ffdf5fbg10/7ffffdfffffffffbfffdfffffffbfff1g19/bff9bfbff35fff5g29/5ddg10/dffffdf7",
  "g14/dffdff9g26/bffbfffffdg20/bg11/9g17/dg110/dg11/dg28/bffbff9ffbfffffffffdg13/bffffff",
  "ff9fbfffffffff9fffffdfffffbfffffbg35/bfffffbg62/bdg40/dff9g26/35fffff7g16/5ffdfff7g109",
  "/"]

/-- Packed bitset 42 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask42 : Nat := sunMask% [
  "ffffff7fff7g11/7g34/7g17/77fffff7g13/7fffff7g23/3g15/7fffffff3ffd7fffffffff57ff3g19/df",
  "ff3f3f7g15/dg48/dfffff7ffffffffdg19/d7ffffddg14/dfdfffffffff7fff5g19/7g14/d7ffdfdfffdd",
  "g18/bffffffffbfddg11/dg15/9g23/dg10/bfffff3dfffffdffff7dg14/7fffffff9fbg25/dffffffffdg",
  "20/dg14/9fffffd5ffffdg18/df5fff5f7fffffffff5fffffdf5g19/dfff5g23/7f5ffdg30/5g16/5ff7g2",
  "28/bg37/dfffbfbffffffffdg23/dffdg14/dg50/dg10/dg41/dg34/bg19/dfffbfffffd7ffffdg13/bfff",
  "ffdg16/7g54/dg35/5dfff1g11/77ffffdfffffffff3fff5fdfffff1fff5g19/bffdff9ff1ffff5g29/55g",
  "10/55ffdfdf7ffffffffdffdffffffff9g29/bfffffdg50/dg110/dg10/ddg11/bfffffdg10/bfffff9g12",
  "/dg22/9g11/9fffffdg61/dg55/dg43/dg26/bdfffdfff9f9g11/dfffdfdg111/"]

/-- Packed bitset 43 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask43 : Nat := sunMask% [
  "9b999f33511fffdfdf531f1ff7373f777fff13151fff119fd3f1ff33119f13f1ff1f191fffd75f5fd57f93",
  "191f9f9d9f3fff3f53151fdffddf7f755ffffddf7f7f7fff777f7f7f7fdfffdf7ff55fffffff5f755f5ff5",
  "ff5f757ffff77f5ff75f7f7f5fdffdffffffff5ff55fdbfddfb1555fffffffb33f7fb33f7ff77f7fd1155f",
  "ff955f99f55fd11d5f91f5ff95f55fffff5fd7d5df9115ff9d9ddf9ff55fd3155fffffff77555ffddddf35",
  "1f5fb7373f777f7f35b11f3f111ffff13f35915f75f5ff75111fffd77fffffffbd999fbd999f3ff1ffff9d",
  "9fbbbfbf31171ffdddff1f1f1fbb773f77ff7f31151f3f151f91f51f11351f11f5ff155d5fffd75f57d57f",
  "11351f999d9f1ff51ffffffff99f9fff5f5ffddffff15f1ffffffff77f7ff31f3fff1f9ff1ff1fff1ffff9",
  "g12/df5ff7df5ff11f1g11/7ff31f1f99b99ffffffffdfddf11ff1ff3373fffffff31311fff3f1fd1f91ff",
  "fffff13f1ff1fb11ffff75f57fd5f11b11f99f99ffff11f57351f99999f31131ffddddf111f1fb3377f777",
  "f7f11119f3f1fff99f1ff33333fb3f3ff3df11fffd75f57d55f55555f99d99f5ff15fdb9d9fbbbfbfb3bff",
  "fffffffbbbfbfb33fbg13/7f7fbfb3ffff733fbff3ffff373g31/bf7f3fbf99999fb999fffddfdf999fbg1",
  "3/9f999fffdddfbbfbbf99f9ff99f9ff9dd99fffdfffdfdfdfddfddf99b99f9ffb9fdbfd9f99d9ffffffff",
  "fdddffffffffbfbg10/d99ffbf99ffbbfbff999fff99f9ff9d99ffffdfffdffdffffffffbbbbff9fffffdb",
  "9dfffbfbbf73111fffdddf5f1f1ff77f7f777f7fdb999ffff99fd3f1ff53155fd7f5fff7337ffff75f57f5",
  "5f575dffdb999f7ff33f57351g14/dddff111f3fb3373f777f7f13113f3ff1bf91f13f11113f13f5ff3f33",
  "3fffd7ff5fd57f11113f9999bffff17f5b15bfffffff35511ffddddf155f1ff7773fffffff15517fbff99f",
  "95f15f55591f15f5ff95df1fffffdf57d5fff5511fddd99f5ff55f575f3ff9f99ff1f91ffdfddff1ff9ff3",
  "f7bff7ff7ff1f11ffff11ff3f93ff1f11ff1f1fff5f91ffff75ff7f77ff9f11ffdfbfffff19ff3f51ffd99",
  "9ffb99bffddddf115f1fbbffbff77f7f11111f3f111fd1f11f11315f11f1ff15391fffdfdf77f77fffffff",
  "fbfbff1fff1f53151fbd99fffdddfffdddffffffffbfbfffffffff9d99ffbf99ff9ff9ff9d99fffdfdg14/",
  "dfddff9d99ffbd9bff9ff9ffdf9dffbffbffbfbbffffffffbbbfffffbg15/bfbfffbbfbffbbbbg29/bfffb",
  "bbg15/d99df31995ffddddf519f5fb3b77fffffff31915f3f91ff91f15f11955f19f1ffff91dfffd75f57d",
  "55f1191ff99d9df3ff15f53957f99fb9fb3f33fffffff11ff1fffffff77ff7fddfddf3ff19f99fd1f91f11",
  "ff1f1ff15f71ffff75ff7f55f7df55f99f99f9ff11fffffff"]

/-- Packed bitset 44 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask44 : Nat := sunMask% [
  "ffbbbf7bf73fffffff7b3f3fff373g16/3bffffbff7b33ff7ff3g11/77ffff77ffffbbfffffff7fffff7ff",
  "fffdffddffffddfffffff7f7fffff777f7fff7fffffff7ff5dfffffff5f77ff5ff5g11/77fffffff7f7fff",
  "dffdffffffffdffdffdbfdffbd55dfffffffbb7ffffb7g18/5df9ff5dfdf5fff9df5g16/d7df9fddffdddd",
  "dfffffffdf5fdfffffff7f5d5fffffff3d7fffff373f7fff7fffffff3ff11ffff53ffd93g17/7ffffffffb",
  "f999ffd9f9f3ff1ffffdddfbbbfff39377ffdg12/777f7fff7fffffffbfffff9ff77f1937ff1df7g11/77f",
  "ffffff9fbfffffffffbg12/b9f9fff5f5ffddg31/dfffff9fff1ffffdg18/df5fff5f5g15/5f5g17/df5ff",
  "f5g23/5fdffd5g10/7g11/75ffffd5f5ff55fdffdfffff5ff7ff7g116/bbbfffffffffbbffbfff3fbg26/b",
  "bg45/7f7fffddfdfff9fdfffddfffd9bg24/dfffffbffd9fbffddf9g20/dffdfffdb9fffffbg21/ddg11/b",
  "g18/9ffbffbff999fffddf9g17/dfffffffffbbbffdffffffffdfffffffffbbfbfffdfdfff3f9fff7f7fff",
  "ff7g10/99ffff3ffff57fffff5g11/75ffff5dffffffffb999ffff7ffff77g15/ddg11/373f7fff7ffffff",
  "f3ff1bfdfff7f1dffff3ff5g11/7fffff57f1f193fdd99bffffbffff55ffffffff3f555fffdfdf1f7f1fff",
  "773g13/bff99f9ff15fff5bg22/d5ffffffffdfdf9ffff5ffdf5f7ff9ff9ff9fd1ffdffdff9fffffbf7bff",
  "fff7g10/99ffff9fff9fbfffdf1g11/75ffff77ffff11ffdfbfffffdfffff55fffbbbffbbfbffffffffbg2",
  "2/bff3bffff3bf3b33ff7ff3g32/3fffff7f77ffbdbdfffffffffdg12/bg15/bff9ff9ffbff9fbbfffdfdg",
  "20/9fbffffffbff9ff9ffdfffffbfffffbfbg33/bfffffbfffffbbbbg33/bbg16/d99dffd9ddffddfdg25/",
  "7ff5ff9fff5f3bbfff1df1g10/d75fffdf7f1f91ffd9f9dffff5ffdfddg110/"]

/-- Packed bitset 45 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask45 : Nat := sunMask% [
  "ffffff7g20/7g26/7ff7g38/7g14/ddfffffdg19/7fff7fffffff7fffdfffffffff77fffff5g20/7f7g28/",
  "dg11/bfffffbg25/7g11/7g16/d7fffffffffdg12/dfffffffff7fff5g17/bf7g11/7fff1ffffd3ffddg29",
  "/d99ffd9f9ffffdg15/9fffffdg38/7f7dfffffdg22/dg27/dffffffffdg32/dfffffdfff5ffffdg18/df5",
  "fff5f7g15/df5g19/dfff5g23/5ffffddg29/5f5ffd5g10/5ff7g221/ddfdfff9fffffdfffffbg34/ddfff",
  "fdg23/dffdfffdfdg68/dfdg67/dfffffbg23/9fffffffff7ffffffdg17/ddfffffffff999g43/7g11/7ff",
  "fbfdfffff5dg28/5f1ffffd9fbfffffffffdg19/dfdfff1ffff7bg17/9fdff15g41/9ffff5ffdfff7ffdff",
  "fffdffdfffffdff9ffffffffbg26/dg32/9ffdg14/dg110/dg11/dg34/dfffffdffffffdg22/dg11/dffff",
  "fdg97/bg97/7fffbffffbfbfffff7g116/"]

/-- Packed bitset 46 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask46 : Nat := sunMask% [
  "fffbbf7fffbg11/3ffff7bg16/bbffffbff7ff7ff7g14/77fffff7ffffbbfffffff7fffff7g14/ddffffff",
  "f7g35/7ff7ff7g23/7g23/dffffffffdg41/7ffff5fffdg25/ddffffddffffffffdg11/7ffddg16/7bg16/",
  "b3ffff53ffdd7g17/7ffffffffbfd99ffd9f9ffffdffffffffbbbfffb9g34/bfffffbfff7f5dg20/7fffff",
  "ff9fbg22/bbfdfffffdffdg38/dfff5ffffdg18/df5fffdf7g15/df5g19/5fff5g23/7fdffd5g22/7fffff",
  "f5f5ffd5g10/dff7g119/bbg10/bbffffffffbg79/ddfdfff9fffffdfffffbg34/ddffffdg23/dffdfffdf",
  "dg68/dfdfffdg69/bg22/bbffffbg24/dfffffdg55/7g17/dg11/7g23/1fffffdf9g11/dfffffffffbffdd",
  "fffffff3fff1fffffbg13/bffbbfbff15fff5g37/9ffffdffffdf7ffbff9ffdfddffdffdff9fffffff7bg2",
  "2/9fffdg32/9ffdfbfffffdffffffdg110/dg11/dg28/bffbff9ffbffdffffffdg22/9fbffffffbff9ffff",
  "fdfffffbfffffbg35/bfffffbg42/bbg18/9dffffdffffffdg31/9fff5f7fffff5g14/75fffff7f1ff9ffd",
  "ff9dffffdffdg113/"]

/-- Packed bitset 47 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask47 : Nat := sunMask% [
  "ffbbfffff7g16/37g28/77fffff3g23/bg29/dg47/7fffff5g29/dg70/dffffdg29/dg35/dffffff7g24/d",
  "fffddg29/99g11/9ffffdffffbfffffbg101/bbfffff5ffffdg42/5ffffdg18/dfffffdg17/5g54/dg29/d",
  "fffffdfffffdfffffdg135/bffffff3g88/bg11/bg43/bg28/bbfffffbg21/dg37/bfffddffffdf9g165/d",
  "g12/3g28/dg35/dbg11/dg54/1g29/dg17/dfffffffff9fffffbfdfffdfffff9fffffbg25/dfffdfffffdf",
  "5g23/dfffdfffffffdg117/dg11/dg37/bfffffffffdg31/bfffffbg16/bg82/bbg18/bg59/7g152/"]

/-- Packed bitset 48 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask48 : Nat := sunMask% [
  "g26/77g28/77g84/7g21/77fffff5g29/dg11/dg63/df5g27/dg42/7fffffff7g11/7fffff7fffdg29/ddd",
  "fffffdffffdg36/7g23/7ffdg56/dffffffffdg38/dffffffffdg20/7fffff7g15/7f7g17/dfffff7g23/7",
  "fffffdg28/d7ffffd5ffffdfffff5fffff7g129/bffffff3g28/bbg47/7ffffdfdfffffffffdfffff9g35/",
  "9fbfffdf9g23/dffffb9g27/dg41/99ffffffbg27/bbbg135/dg12/3f7g26/dg30/9ffffdbg11/dg25/7g2",
  "9/5ffffbg23/dg12/dffff5ffffff7ffdg17/9fffffbg29/9fffffdf5g18/7ffffd7g10/dfffff57g57/3f",
  "fffff3g40/77fffdg11/dg47/dg102/bbg34/bg70/bg35/bfbfffff7g116/"]

/-- Packed bitset 49 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask49 : Nat := sunMask% [
  "ffbbg22/bg18/bfffffbg11/bg23/bffffbg11/bg12/dg47/7ffdffdg20/7g17/7fffffdffffffdg12/7g2",
  "7/ddffffff5fffdg23/dfdffffddfffdg29/bd5fffbf37g23/1fffdd7ff7ff5g11/7ffffffffbf99fffd9f",
  "fffff9ffff9fffbbbfff399fffffffffbg23/3fbfff99g30/dfff9fbfffddffff3g12/bbfffff5ffffdfff",
  "ffddg23/7ffff9ffffff5ffffdg12/dfffffdfffff9g17/9g51/dffdffffffff7g14/7fffffdff5ffdg11/",
  "dff7g119/bbg10/bbffffbbg16/7g72/bbg10/bg41/bfbg27/bbbfffffbfffbffff99g11/dg10/bfbg15/b",
  "ffbffbbfffffdffff99f9g10/dg16/bbbffdfffffdb9g48/bfffff9g34/ddg11/bffffbg28/bf7ff7g17/d",
  "df7ffffffff7ff7g10/d7ffffffff1ffbffd9g11/b9fffffffffbdddffffffffbf7g21/bffbffbdf3ffff5",
  "g23/ddffffd9fffdfffffffdff7fdffffbfffff9fdfffdfffff9fffffbf7g21/bf9fffdfffffbf3g23/9ff",
  "fdfbfffff9g10/bdfffb9dfffdfffffddffffbg16/3f37g14/19f5g10/dg21/3fffff5bdfffbdbbffffdff",
  "ffdg10/bg17/bfbbff9ffbfffddffffdg22/9f9ffffdfbff9ffbffff9fffbffbffbfbg33/bfbfffbbfbg39",
  "/bbbg17/9fffffdffffffffdg29/9ff9ffffffff5ff5g11/7fffffdff1ff9fffffdff3ffdff5ffffffdfff",
  "ffff7ffffffffddg10/7g11/7ff7ffddfdfffdf7fffdf5g11/7fffffdff7ffdfffdfdg14/"]

/-- Packed bitset 50 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask50 : Nat := sunMask% [
  "fffbg41/bfffffbg35/bg29/dg47/7ffdg47/dg59/dg71/bff7g23/3fffff7g17/7ffffffffbfbbg11/bff",
  "ffffffbbbfffb9g34/bfffff9dg30/dfff9fbfffddg17/bbfffffdffffdfffffdg29/9ffffff5ffffdg18/",
  "dfffff9g17/dg51/dffdg23/7ffffffffdffdg11/dg122/bbg16/bg90/bbg52/bg37/bffffffffdg59/dg9",
  "2/bg53/bg35/7g20/dg25/d7ffffffff9ffbffdg13/dfffffffffbfddg32/bffbffbff3ffff5g24/dg17/d",
  "ffffdg16/dfffffdfffffff7g21/bf9fffdfffffbg29/dfbfffffdg116/bdbg10/dg10/bg17/bffbff9ffb",
  "fffdfffffdg22/9fbffffffbff9ffbffffffffbfffffffbg33/bfffffbbg41/bbbg17/9fffffdffffffffd",
  "g29/9g11/dg14/7g17/dfffffdffdg113/"]

/-- Packed bitset 51 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask51 : Nat := sunMask% [
  "fffbg41/bfffffbg35/bg29/dg47/7ffdg47/dg59/dg23/dg74/3g52/bffffbbffffbg41/bg30/dfffffbg",
  "23/bfffffdffffdg35/bffffff5ffffdg18/dfffffbg105/dffdg11/dg140/bg90/bbg52/bg37/bfffbfff",
  "fdg59/dg43/dg48/bg53/bg59/7g32/dffbg16/9fffffffffbfddg32/bffbffbff3ffff5g24/dffffd9g11",
  "/dffffdg54/bg41/bfffffdg10/bfffff9g33/bg17/bg41/dfffffbdbfffffdffffdg10/bg17/bffbffbff",
  "bfffddffffdg22/9f9ffffffbffdffbffff9fffbffbg38/bfffffbbg41/bfbg17/9fffffdg38/bg11/dg38",
  "/dffdffffffdg53/dg52/"]

/-- Packed bitset 52 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask52 : Nat := sunMask% [
  "ffbbg41/bg41/bffffbg24/dg47/7ffdg47/dg59/dg23/dffffffdffffdg37/7g77/bffffbbffffbg36/bg",
  "41/bffffdg18/bfffff5ffffdg30/7g11/5ffffdg18/dfffff9g17/9g84/dffdffdg11/dg140/bg90/bbg5",
  "2/bg37/bfffbfffffdg11/dg41/dffffddg34/dfffffdfdg48/bg53/bg92/dfffffdg13/9g48/bffbff7ff",
  "ff5g24/dg17/dffffdg96/bfffff9g10/bfffff9g33/bf3g15/9g35/bfffffdfffffbdbfffffdffffdg10/",
  "bg17/bfbbffbffffffddffffdg22/9f9ffffffbffbffbffff9fffbffbg38/bg48/bfbg17/9fffffdg38/bg",
  "11/dg20/dg11/dfffffdffdg113/"]

/-- Packed bitset 53 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask53 : Nat := sunMask% [
  "ffbbg22/bg18/bfffffbg11/bg23/bg29/dg47/7fffffdg93/dffffffdg29/dffffddg41/7g24/9fffddg4",
  "2/9ffffdffffbbffffb9g71/dfffffbffffdg18/bfffff5ffffdg35/dffffff5ffffdg18/dfffff9g17/dg",
  "54/dg29/dfffffdg11/dg231/bbg52/bfbg27/bbbfffffbfffffffff9g11/dg12/bg18/bfffffffffdffff",
  "f9f9g89/bfffffbg47/bg33/bg65/9g12/dg48/bfffff3ffff5g24/dg17/dffffdffffbfffffbfdfffdg11",
  "/bg25/dfffdfffffbf3g27/dfbfffffdg10/bffffb9g36/7g17/7g40/dffffdbg10/dg31/bfffffbfffdff",
  "fffdg24/bffffffbfffffbg11/bffffbg82/bbbg17/9fffffdg41/9g11/5g23/9fffffdfffffdg116/"]

/-- Packed bitset 54 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask54 : Nat := sunMask% [
  "ffbbfffff9g16/bg24/dg11/9g16/ddffff99fffffdg10/9dg11/dg47/7fffffdg29/dg63/dffffffdffff",
  "dg23/ddffffddg30/dg10/7g17/bffffffdfffddffffffdg29/bfffff9ffff9dfffbbfffffbg16/bg23/dg",
  "35/9bffff9bg17/bfffff7ffffdg30/7ffffdffffff7ffffdg23/dbg17/3ffffffdg47/dg29/dfffffdfff",
  "ffdfffffdfffff7g165/bg60/bbg45/bfffffffbg28/bbfffffbfffbfffff9g11/dfdg28/bg10/9dffffdf",
  "9g39/b9dg17/dg35/dg52/bg28/b3g22/dfffff95g28/9fffff9g11/b1g54/5ffff5bfffff5g17/dg10/df",
  "fffffdffff5ffff9f9fffff9fffdg11/bg25/dfff9f3fffdf1g21/9f9fffdfbfffff9fffff5ffffbbffff9",
  "bg34/7ffffff7g11/3g41/7fffdbfffffdffffdg30/bg10/ddffffdg24/9ffffffbfffffbffff9ffffffbf",
  "fffbbg34/bg10/bfbg33/bbbg17/9fffff9g41/5g11/5g17/dfffff9fffffdfffffdfffffdg110/"]

/-- Packed bitset 55 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask55 : Nat := sunMask% [
  "ffbbfffff9g53/9g17/dfffff9fffffdg23/dg47/7fffffdg29/dg63/dffffffdg29/dffffdg42/7g28/dd",
  "g42/9ffffddfffbg83/bfffffdg18/bfffff7ffffdg30/7ffffdffffff7ffffdg24/bg17/7ffffffdg77/d",
  "fffffdfffffdfffffdfffff7g165/bg60/bbg45/bfffffffbg28/bbfffffbfffffffff9g11/dg41/9fffff",
  "df9g177/b3g22/dg35/bfffff9g12/5g59/5bfffff5g17/dg10/dffffffdffff5ffff9g11/dg11/bg29/9f",
  "3fffff3g21/bf9fffdfbfffffdfffff5ffffbbffff9bg34/7g18/3g41/7fffdg11/dg41/dfffffdg31/bff",
  "fffbg11/bg51/bfbg33/bbbg17/9fffff9g53/5g17/dfffff9fffffdfffffdfffffdg110/"]

/-- Packed bitset 56 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask56 : Nat := sunMask% [
  "ffbbfffffdg53/9g16/dfffffddfffffdg23/dg47/7fffffdg29/dg70/dg29/dffffddg41/7g28/ddg47/9",
  "ffffbbfffffbg82/dg18/bfffff7ffffdg30/7g11/7ffffdg42/bg84/dfffffdfffffdg177/bg60/bg46/b",
  "fffffffbg29/bfffffbfffbfffff9g11/dg41/9fffffdf9g39/b9g136/bg65/9g11/b9g59/5g47/dg12/dg",
  "47/3fffff3g23/dfffffbfffffbg10/bbffff9g35/7g18/3g45/dbfffffdffffdg41/ddffffdg24/dfffff",
  "fbfffffbffff9ffffffbffffbg46/bfbg33/bbbg17/9fffffdg41/7g11/5g17/dfffffdfffffdg122/"]

/-- Packed bitset 57 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask57 : Nat := sunMask% [
  "fffffffffdg53/9g17/dfffff9fffffdg77/dg29/dg70/dg29/dffffdg42/7g28/ddg52/bbfffffbg16/bg",
  "59/bbffffdg18/bfffff7ffffdg30/7g16/dg24/bg17/7g84/dfffffdfffffdg177/bg60/bg46/bfffffff",
  "bg29/bfffffbg21/dg41/9fffffff9g237/bfffff9g12/7g95/dg11/7g66/7g41/7ffffbbffff9g35/7g18",
  "/3g45/dg11/dg41/dfffffdg31/bfffffbg11/bg87/bbbg17/9fffffdg53/5g17/dfffff9fffffdg11/dg1",
  "10/"]

/-- Packed bitset 58 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask58 : Nat := sunMask% [
  "fffffffff9g53/9g17/dg11/dg11/dg11/dg53/dg29/dg63/dffffffdffffdg29/dg42/7g29/dg47/dffff",
  "bg23/bg84/bfffff7ffffdg30/7ffffdg11/dg127/dg11/dg177/bg61/bg45/bfffffffbg28/bbfffffbg2",
  "1/dfdg39/9dffffff9g40/dg137/3g22/dfffff9dg34/9g12/dg174/7g46/bbffffdbg34/7g18/3g45/dg1",
  "1/dg41/dfffffdg101/bg35/bbbg17/9fffff9g53/5g17/dg11/dg11/dg110/"]

/-- Packed bitset 59 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask59 : Nat := sunMask% [
  "fbb9ffff75fffffffff7fffff737ffff7g11/7g10/337fffff1ffff7dg11/dfffbb9fffffdfffffffff775",
  "fffffddfff75dg21/7f7g21/77fffff5ffff7f7g22/dg23/5dffffffff7ff7g23/7fffffdfffdffff5f5ff",
  "ffff5ffffffff7g11/dffdffff55ff7f5g111/bffffffffdg11/7ffbff7g17/7fffff5ff5fffff5fffff5g",
  "17/9ffdg20/9bfdfff7ffffdfffff9g24/7fffffffdffffffffdg17/7ff7ff1bf7g15/7ffffbfddg11/dff",
  "3fffff3f7g18/7fffffdg10/dfffff77g10/d7ff3f55ffffdfffff55ff7f7g10/77fffffffff5ff7g11/7f",
  "ffffffff7g10/777fff7fffffdf55ffffffff7dd5ff5dd5ffddddffff55ffffffffbbg16/bffffff3g17/7",
  "g10/bbffff7g42/7ffffdfdffffddfffdfffff9g35/9fbfffdf9fffddg11/dffffffdffffb9g27/dfdg39/",
  "9dffffdf9fffddg160/dg12/3f7fff7f7g20/15g13/7g15/9f7ff9bg11/dg25/7g29/7g10/5ffffffdg23/",
  "dffff55ffffffff9g11/dfdfff1fffffbg20/7ffffffff1f7fff5f5fff7g11/7ff7ff9f57ffdfffffffdff",
  "f7f5ffff9bdfff9fffffffdg35/dfff33fffff3g41/7fffdg11/dg41/dfffffdg54/bg46/bbbg33/bbg18/",
  "bg21/3ff7g23/7ffbfffffff7fffff7fffffffff7fffff3fffffbfffffff77g115/"]

/-- Packed bitset 60 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask60 : Nat := sunMask% [
  "ffbg16/7fffff73g28/33g11/7g166/7ff7g23/7fffffdffffffff5ffffffff5ffffffff7g11/dffdg122/",
  "bg20/7fffff7g23/7ff7fffff5fffff7g17/9g23/9bfdffffffffdfffffdg32/dffffffffdg17/7ff7ff5f",
  "f7g23/dg11/dg29/7fffffdg29/7fffff5g11/5g141/3g29/bg52/dg11/dfffff9g35/9fffffdfffffdg24",
  "/bg28/dg42/dg10/dg161/dg12/3f7g26/55g29/9ffffdg38/7g29/7g41/dfffff5ffffffff9g17/1fffff",
  "bg29/1fffff5g17/7ff7ff9ff7g21/9fdg11/dg35/dfffbg52/dg11/dg41/dfffffdg138/bg70/bg29/3ff",
  "fffbffffffff7g115/"]

/-- Packed bitset 61 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask61 : Nat := sunMask% [
  "ffb9g22/37g28/7ffffff1g17/dfffff9fffffdg71/7fffffdg29/dg70/dffffdg29/dg125/bg83/9g24/b",
  "g10/dg47/dg23/9bg17/7ffffffdg77/dfffffdfffffdfffffdfffff7g136/3g28/bg107/bfbfffffbg28/",
  "bbg27/dg41/9dffffdf9g178/3g28/95g34/9bg11/dg66/5g35/dfffffffff9g11/dg11/bg29/9f7fffdf5",
  "g21/9fdfffdfffffffdfffff5ffffbbg53/bfffff3g41/7fffdg11/dg41/dfffffdg101/bfbg33/bbg18/b",
  "g59/7g152/"]

/-- Packed bitset 62 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask62 : Nat := sunMask% [
  "fffdfffff5g17/7g35/5fffffdg11/dfffffdfffffdg11/dg11/dg47/7fffffdg29/dg75/dg29/dg125/bg",
  "59/dfffffdg17/9g23/dbfffff7ffffdg30/7g16/dg23/dbg84/dg17/dfffff5fffffdg148/3g17/7g118/",
  "bg36/bg28/dfdg39/9dffffff9fffdg174/3g28/9dg34/9g79/7g101/7fffff7g23/7g28/dg48/7fffff3g",
  "45/dg11/dg41/dfffffdg101/bfbg33/bbg231/"]

/-- Packed bitset 63 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask63 : Nat := sunMask% [
  "g25/7g29/3g221/5g17/7g11/dg191/5g17/9g35/dfffff9g41/dg23/5g41/bfffff3g59/3g156/3g29/bg",
  "64/dfffff9g35/9fffffdg30/bg28/dg42/dffffdfffffdg174/3g28/ddg29/9ffffdg179/7fffff7fffff",
  "7g11/7g84/bg64/dg41/dfffffdg101/bg35/bbg40/7g59/7g130/"]

/-- Packed bitset 64 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask64 : Nat := sunMask% [
  "f76ff6f77ff7ffeffef7fff6f77ff6ffeffef7fff7fffffeff6ff6f76ff6f76fffff6ff6ff7ff7ff6ff6ff",
  "effef7fff7ff6ff6f77ff6ffefccf9bf99fffffff9ff88fbefbfffefcffbff89f9ff88fffffff9afc8fdaf",
  "aafdefefffff9dfdefccf9bf9bfdffccffefdcfbbfa8f1ff26f5bf93ff8f02f1ff16f3af2efffffff3ff23",
  "f1ff0affcf12f1ffc6f59fb3fdff46ff9f17f19f0ffffffff1af0fff8f12f79f03fffffff55f55f5ff44f7",
  "ff6ef76f66ff5f4ff7ff45f5ff4fff4f44fffffff76ff6f54f46ff5ff5f5cf4ff54f44f55f44ff4ff4ffff",
  "fff1ff01fffffff5fff3f1ff0bf3ff27ffffcff3ff03f9ff29ffff01f1ffc1f5ff21f5ff45ffff15f9ff89",
  "f1ff11f3ff23fffff9f3ff03f9ff82fdfffdfdff20fbff88fbfff6ffff41fbff2bf9ff19ffff8ffffffffd",
  "ffafffff5fffff55fbff22fdff44g10/14fbff11f1ff44f3fffbf5ffc0f1ff40f3ff6efffffffdffe9f1ff",
  "58ffffd1f3ff44f5ff60fffff4ffff57f1ff41f1ff51f1ff60ffff54f7ffc2fbaffaff1ffbfd8ffaf1fffa",
  "f32ffeff4ffbf1fffbf5ffffff6ffef10ffaf50ffafd5fffff5ffff10ffaf54ffef10ffaff6ffefb1ffaf1",
  "0f00f99f99f72f00fbff00f32f26ff5ff1f3ff23f1ff0aff4f00f10f50f50f60f54f44ff3f37f14f08f54f",
  "44f11f00ff0f50f31f11f1ff2af1df3df59f2ff1ff28f3bf2effff68f1ff29f1ff68fffffff99f6af5ff29",
  "f5ff6cfffffff9df28f1ff28f5bf38ff9f38f39f28fffffff39ff3f58ff2fffffff3bff7ffcffaf5fff3f3",
  "fffaffcff2f18ff2f7fff2f5cff6fffff7f1aff2f98ffff18ff2ffcff2f3fff2g109/50f2ff53f3ff50f2f",
  "f5ffffff2f2fff6f6ff5ff2ff5ff2fff4f6ff54f6ff52feff54f6g11/7ff70ffff51f3fff2f3fff9fbffd4",
  "f64fffffff50ff0f9ff00ff2f26ff7ff1f5ff45fdff98ff4f0ff10f40ff4f64f54f64g10/00f10f80f10f0",
  "3ff4f5ff31f01ff8f00ff9f11ffff00ffff00ffffaeff4f40ffff81ffffffff5f30ff0f40ff1f31ff6f44f",
  "f1f15ff2f08ff0f0fff1ff0ff0f10ff5f00f99f1ff99f9ffd9ffff1fffff3ef2fffcf4ff1ff4ff1ff0ffff",
  "f0ff19f5ff59f2ff5cfffff9f1ff9fffff38f0ff5ff4fff8f1ff39f0ff9ff9ff9ff99fdffdff9ff99fbfff",
  "fffffd9f9ffd9f9ff99ffff99f9ffd9fdfffffdffddffff9df9ff99f9ffbbffff9bffff99ffffbdffcfdcf",
  "f9f99ffff99ffff98ffafbeffcfd9ffff99ffff98ffcf98fffff8ff9ff9ffcfdcff9fbdff8fb8ffffffff8",
  "f98ffff98fffffff59f13fbbfbbf50f1ffffffff3fff7ffcf58f1ff19f1ff18ff5ff0f10f50f52f30fffff",
  "fff5f55f90f10f10f10f10ff0ffff10fbdf98f32f36f33f33f72f32fffffffb2f37ff6f72f3ff73f3ff3ff",
  "f6f32f33f7ff72f32ff6ff6ff3f37f32f3af32ff6f32ff2ff2f3ffbbfba"]

/-- Packed bitset 65 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask65 : Nat := sunMask% [
  "ffeg47/eg11/eg23/eg11/eg118/5g12/effff5fffff7eg10/7fffff5ffffffcffffdfffff5g29/5g12/dg",
  "16/7ff6ff7ff7g11/7ff7ff7ff7ff6fff4f6g14/7ff7fffdffff7ff6fffdffff7ff7fffeg10/dff6ffffff",
  "ffdg14/7fffffefffff7ffdffffffff7ffdffeffdffffffff7fffff7fffffeffdff7fffff7g11/6fffffef",
  "fffffffdffffffffeg11/6fffff7ffdff7fffffeffffffffdg14/7ffffffffdff6g11/7fffff7ff5ffefff",
  "fffffdffeff5ffffffffeffffffffdfffff5g17/7g14/7ff7fffffdff7g11/7g224/5g11/7bffff7g17/5f",
  "ffff9g11/d9g10/5g11/9fffff9g17/3g17/dbg10/3g11/5fffff3g12/8ffff7fffff5g11/1g11/1ffffff",
  "effff3g113/5g11/5bf3ff5ffffff3g10/7ff3ff5ff3fff7f7ffdfffffdffffffff7g15/3ffff5ff3fff3f",
  "bfff9g17/bg11/ef2g11/7fffffbfffef6fffdg13/7g15/8fefffffafffef7fffbfffffeg19/2fffffafff",
  "ff6fffffbfffffffff5fffff8fefff9fffffff7fffbf3fffff2fff4g11/2f3fff7f6fffff7fffffffffbg1",
  "1/ef2fffff6g11/3fffff7fffbg41/ef3fffff7ffdg11/dfffff9g17/bfffff9g17/dg23/bg24/eg13/bff",
  "fffffffafbg11/bfffffbfffcg25/bg17/bfffffbffffffff7ff7g11/7g20/7fffff7ff7g14/7g26/7ff7f",
  "fffffff7g11/7fffffffff3fbfffffffffbfbfffff7fffff7fffff3g27/bfbfffffffff7g13/3fffbfff"]

/-- Packed bitset 66 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask66 : Nat := sunMask% [
  "g230/eg35/eg97/7g41/7g29/6g23/7g11/7g35/7fffffeg11/7g11/6fffffeg17/eg23/7g29/7g434/bg8",
  "4/eg199/7g53/7fff7g59/eg49/7fffffffffeg53/eg19/7g21/7f7fffff7fffff7g23/6g77/7g20/bg23/",
  "bg66/eg47/eg61/7g41/7g65/7fffffffff7g25/7fffff7g53/7fffffff"]

/-- Packed bitset 67 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask67 : Nat := sunMask% [
  "g230/eg35/cg53/dg19/7g33/df7g29/7fffdg25/6g23/7g11/7g11/7g29/efffff7fffff7g11/6fffffeg",
  "17/eg29/eg23/7g11/6g11/7g35/eg47/7g11/7g11/7g237/bg107/bg41/8g173/bg11/3g13/7fffffffff",
  "7f7g33/3fffffff7fff3fffffdg43/7g11/6g41/efffff7g83/7fffff6g17/7fffff7g15/bg11/eg29/bg7",
  "0/bg23/bg66/eg23/eg23/cg103/7g41/7g23/7g35/7fffff7g53/7fffffff"]

/-- Packed bitset 68 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask68 : Nat := sunMask% [
  "g217/dg23/7g11/7fffff5g11/dfffff5g29/5g29/7ff7ff7ff7g11/7fffff7ff7ff7fffdf7g33/dffff7g",
  "17/dff7g35/7ffdffffffff7ffffffffdffffffff7g14/dff7g17/7g35/7fffff7ffdff7g38/dg20/7ff5g",
  "17/7g17/dfffff5g35/7fffffdg14/7g224/dg35/dfffff9g11/d9g22/9fffff9g36/bg10/bg17/bg12/9g",
  "22/bg11/bg125/5g11/7bffff7g17/7ff7ff5ff3fff7f7ffdg14/7g15/bffff5ff3fff3fbg35/bg11/7fff",
  "ffbfffff7g17/7g23/bfffff7g77/7g11/7g17/7fffff7g15/bg41/bg43/bffffffffdg41/dg17/dg62/bg",
  "11/bg11/bfffffbfffdg43/bfffffbffffffff7ff7g11/7g20/7fffff7ff7g14/7g26/7ff7ffffffff7g11",
  "5/"]

/-- Packed bitset 69 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask69 : Nat := sunMask% [
  "g217/dg23/7g11/7fffff5g11/dfffff5g29/5g32/7g17/7fffff7ff7ff7fffdg23/dffff7ff7ffffffff7",
  "g20/7g35/7g29/7g35/7g35/7fffff7fffff7g386/dg35/dfffffdg12/dg22/dg53/bg17/bg12/dg34/9g1",
  "25/dg38/7ffdffbg44/dff3fff7fbg35/bg11/7fffffbg23/7g23/bfffff7g57/dfffffdfffffdg35/7f7f",
  "ffff7fffff7g23/3fffff7g65/bfffff7g20/bg17/bfffffbg80/bg11/bg11/bfffffbfffdg43/bfffffbf",
  "fffffff7ff7g11/7g20/7fffff7ff7g14/7g29/7g124/"]

/-- Packed bitset 70 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask70 : Nat := sunMask% [
  "ff7fffff7g17/7g29/7g41/7fffff7fffffffdffbbf9ffffffffbffbffbffbfffffdffffffff9ff9ffffff",
  "ff9bg10/dg17/9bf9g20/dfffffdffffffdffffbfffffbg17/9g17/dfffffdg23/9g12/dg11/5f5fffff7f",
  "ffff7fff7f7fff5f7ffffffffdff5fffff5g14/dffdg14/ddfdffddfdg14/dff5ffffffffdg14/7fffffdf",
  "fffffff9ffbfffff1ffdfffffdg23/9ff1ffbffbg11/5fffffdffdfffffdffffffffbffbffffffff5fffff",
  "fff9ff9fffff9ffffffffdg20/7ffdff7g11/1fffff5ffdff5ffbfffffdffdff9ff7ffbg17/dff5fffffdf",
  "fbfffffdg20/5ff9ff5ff9ffffffff5fffffdg218/dfffff9fffffd9ffff9fffffbbg16/dg11/9g11/dg17",
  "/dfffffdbg29/9g10/bffffffdg10/bg11/b9g34/bbfffffdg118/d7g10/d9ffffdffffff3fffff7f7ffff",
  "ffffdff3fffff7ffdfffffdg20/7fff1ffffd9fbfff3f3fffdg25/3fffffbg17/9fffff5g29/dg11/9ffff",
  "f5g17/5fffff5g17/5g47/5fffff5g11/5fffff5ffffffffbbfbfffbffffbg26/bfffffbffbbg41/bfbfff",
  "fffffdffdffffffffdffdffffffffbffffffffdffffffff9ff9fffff9ffbfffffdg20/dfffffbfffffbfff",
  "ff9g11/dfffff9fffff9g29/9fffff9g17/dg23/9fffffbg15/bfffffbg10/bg17/bff7ffffffffbbg28/b",
  "bf7ffbbfffffff7g115/"]

/-- Packed bitset 71 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask71 : Nat := sunMask% [
  "g217/dg41/dg17/dg29/dg12/dg19/7fffff7fffffffff5f7g11/5fffff5g17/dg15/dg22/dff5ffffffff",
  "dg29/9ffffffff7ffdfffffdg23/9ff7ffbg14/5fffffdffffffffdg11/bffffffffdg17/dffffffffdg20",
  "/7ffdff7g11/5fffff5g44/dff7g38/dff7g11/7g237/bg28/dg11/dg11/dg54/bg17/dg23/9g160/dg12/",
  "bffffdg12/7g13/7fffff7ffdfffffdg24/1ffffdffffff3fffffdg25/7g29/7g47/5g41/5g47/5g17/5ff",
  "fff7g15/bg41/bg52/dffdffffffffdffdg17/dffffffff9ffdfffffdffffffffdg20/dg17/dg11/dg41/d",
  "fffffdg17/dg83/7g41/7g127/"]

/-- Packed bitset 72 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask72 : Nat := sunMask% [
  "g112/dg29/dg11/dg41/dg26/dg35/dg47/dg12/dg13/5g21/5f7g11/5fffff5g33/dfdffddfdg14/dg11/",
  "dg29/9ffffffff7ffdfffffdg23/bg20/7fffffdffdfffffdg20/dg17/dffffffffdg20/7fffff7g11/7ff",
  "fff5g23/7g23/7g35/7fffff7g11/7g230/9fffffdg29/dg11/9g35/dg48/dg23/9g35/bfffffdg136/dg1",
  "2/7f7g11/7fffff7ffdfffffdg20/7fff1ffffd9fffff3fffffdg25/7g23/dg47/dfffff5g17/5fffffdg1",
  "7/5g47/7fffff5g11/dfffff5ffffffffbg11/bg35/bbg52/dg11/dg29/dg17/dg197/bg11/bbg28/bbf7f",
  "fbg124/"]

/-- Packed bitset 73 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask73 : Nat := sunMask% [
  "g56/7g47/7g154/dg17/dg29/dg38/7fffff7fff7f7g11/7fffff7g33/dg22/dg11/dg14/7g14/9fffffff",
  "f7ffdfffffdg23/9g20/7g14/dg20/7g26/dg20/7ffdff7g11/7fffff7g14/dfffffdff7g20/dff7g38/df",
  "f7ffdffffffff7g224/dg11/ddffff9g23/dg11/dg29/dffffffbg29/dg28/bg12/9g34/bbg136/ddffffd",
  "g12/7g10/dff7fffff7ffdg30/1ffffdg12/dg25/7g29/7g47/7g89/7fffff7g17/7g57/bg52/dg11/dg29",
  "/dg17/dg179/bg17/bg41/bff7ffbffffffff7g115/"]

/-- Packed bitset 74 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask74 : Nat := sunMask% [
  "g56/7g41/7g118/dg12/dg28/dg17/dg29/dg32/7fffff7fffff7fff7f7g11/7fffff7g33/dg22/dg11/dg",
  "29/9ffffffff7ffffffffdg23/9g20/7g14/dffffffffbg11/7ffffffff9ffbg14/dg23/dg14/3fffff7ff",
  "dg11/dfffffdg23/dg41/dff7ffdffffffff7g237/9ffffbg23/dg11/dg29/dg36/9g10/bg17/bg12/9g34",
  "/bg137/d9ffffdg12/7g10/dff3fffff7ffdg30/1ffffdffbfff3fbg35/bg17/bfffff7g41/bfffff7g89/",
  "7fffff7g11/7fffff7g15/bg41/bg43/bffffffffdg11/dg29/dg17/dg62/bg77/bfffffbg50/bg41/bff7",
  "ffbffffffff7g115/"]

/-- Packed bitset 75 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask75 : Nat := sunMask% [
  "g25/77g28/77g160/dg20/7ff7ff7g14/7ff7g14/5ffffffff7ffffffff7g11/dg14/7g110/9ffbfffffff",
  "f5fffffbff3fffff3g14/bffffffff3ffffffff5fffff7g17/9g20/7ff9ffbffffffffdfffffbffbg11/7f",
  "fffffffbff3fffffbffffffffdg23/dg14/3fffff7ff9g11/dfffff9ff7ff3ff7g14/3g11/7g23/7fffff1",
  "fffff9ffffffff7fffffffffbg23/3g23/7fffff1g29/5fffffdg17/bfbg11/bfffffbfff7fbg21/7fbfff",
  "1g29/5g22/dg11/dfffff9g35/d9ffffdg23/dffffffbg28/dg29/bg12/9g10/dg17/9bffffbbg136/dfff",
  "ffdffffff3f7fff7g13/bfff7f7ffd5g13/7g15/1ffffdffbfffffbg29/7fffffbg17/bfffff7g41/bffff",
  "f7g77/7g11/7g17/7fffff7fff9fbg47/bfffbg29/dg13/bffffffffdg11/dfffffdg35/dfffffdg62/bff",
  "fffbfffbfbg23/bg39/bfbfffffbg11/bg11/3ffffffff3g29/7g29/3fffffbffffffff3g115/"]

/-- Packed bitset 76 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask76 : Nat := sunMask% [
  "g25/7g29/77g181/7ff7ff7g14/7g17/5g29/dg14/7g122/5g29/bffffffff7ffffffff5g23/9g20/7g14/",
  "dffffffffbg11/7ffffffffbff3g14/dg23/dg14/3fffff7g14/dfffff9ff7ff3ff7g14/7g11/7g23/7fff",
  "ff1fffff9ffffffff7g131/bfffffbfffffbg27/9g70/9g35/d9g28/dg35/dg29/bg12/9g10/dg18/bffff",
  "bg137/dg18/7g13/bffffffffdg30/1ffffdffbfffffbg35/bg17/bfffff7g41/bfffff7g89/7g17/7ffff",
  "f7g101/bg20/dfffffdg35/dfffffdg62/bg11/bg65/bfffffbg23/7ffffffff3g59/3fffffbffffffff7g",
  "115/"]

/-- Packed bitset 77 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask77 : Nat := sunMask% [
  "g25/77g28/77g181/7ff7ff7g17/7g14/5g29/dg14/7g110/dg26/7g23/7ffffffff5g23/9g20/7ffdg11/",
  "dg20/7g26/dg23/dg14/7fffff7ffdg11/dfffff9ff7ff3ff7g56/1fffffdffffffff7g171/bg52/dg11/d",
  "fffff9g35/dfffffdg30/bg28/dg42/dg10/dg23/bbg136/dg12/3f7fff7g19/7ffdg30/1ffffdg38/7g29",
  "/7g47/7g89/7g23/7g57/bg52/dg11/dg41/dfffffdg72/bg65/bg40/3g59/3fffffbffffffff7g115/"]

/-- Packed bitset 78 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask78 : Nat := sunMask% [
  "g25/7g29/7g185/7g35/5g17/7g11/dg191/7g17/9g35/dfffffbg41/dg23/dg41/bfffff3g59/3g108/df",
  "ffffdg41/7g29/9g64/dfffff9g35/d9ffffdg30/bg28/dg42/dg10/dg17/9bg142/dg12/bg28/ddg29/9f",
  "fffdg318/dg34/dg41/dfffffdg138/bg40/3g59/3g130/"]

/-- Packed bitset 79 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask79 : Nat := sunMask% [
  "g25/77g28/7g182/7ff7ff7g14/7ff7g14/5ffffffff7g20/dg167/bg23/7g17/9g35/dffffffffbg11/7f",
  "fffffffbff3g14/dg23/dg35/dfffffbff7ff3ff7g14/3g35/7fffff1fffffdffffffff7g33/3g23/7ffff",
  "f9g29/dg77/9g29/dg40/bg36/9g64/dg29/bg12/dg10/dg17/9bg142/dg12/bg19/bffffffffdg30/9fff",
  "fdffbfffffbg35/bg65/bfffff7g77/7g11/7g17/7g107/bg20/dg41/dfffffdg170/3ffffffff3g59/3g1",
  "4/3g115/"]

/-- Packed bitset 80 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask80 : Nat := sunMask% [
  "g56/7ff7g11/7g11/7g14/7ff7g128/df77ffff77f7ff7ffffffff7ff7ff5g11/dfffff5fff7ffff77g10/",
  "7ffffffff5ff7g11/7g14/7ff7fffff7ff7ff7fffff7fffff7ff7ff7fffdg23/dg11/dg34/5g23/7ff3ffd",
  "g23/5ff7g11/bff5g20/7g14/dfffdg16/7fffff7ffdff7g14/dg15/dfffffffdg20/7g14/dfffffbfffff",
  "3ff7ffffffffdfff9f1g11/7fffffffff9fffffdfffffff1fffbf1fffff1ff7fffff7g21/dg35/7fffff5f",
  "fffffffbg17/bff5g11/7g59/dffdffdffdfffffdg20/dg37/bffbffbg20/9g12/dffffffff9fffffdffff",
  "fff9fffff9ffffffffbg26/ddg22/dfffbfbg12/dffbg31/9g137/dg26/7ffdff3ffffffffd5g10/dg18/d",
  "ffffdff3fff7fbg35/bffffff7ffff77ffffbg18/7ffff77g22/3fffff7g24/dfffff7g17/7ffffffffdff",
  "dffdff5g10/77fffffdffff7fffdg13/7fffff7g29/bg71/bg20/dg29/dfffffffffbfffffffdg21/bg40/",
  "bdg10/bg11/bdffffffffdffffffffbfffffdffffffffdfbdg16/bfffffbg23/3ffffffff3g11/3ff3ff3f",
  "f3ffffffff7fffff7g17/bfffff3fffffbffffffff3g115/"]

/-- Packed bitset 81 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask81 : Nat := sunMask% [
  "g230/dg10/7g11/7fffff5g11/dfffff5g29/5g32/7fffff7g11/7fffff7fffffffffdg23/dg70/7ff7ffd",
  "g23/7ff7g35/7g35/7fffff7fffff7g59/7g368/9g12/dg22/9g42/dg22/dfffffbg12/dg34/9g167/dffb",
  "ffffffffdg35/dffbfffffbg35/bg11/7fffffbg23/7g23/bfffff7g57/dfffffdg43/7fffff7g29/bg71/",
  "bg131/bg11/bg11/bfffffffffdg43/bfffffbg23/3g20/3ff3ff3ff3g14/7g17/bg11/bffffffff3g115/"]

/-- Packed bitset 82 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask82 : Nat := sunMask% [
  "g56/7g41/7g142/7g11/7fffff5g11/dfffff5g29/5g161/7ff7ffdg23/7g17/dg20/7g35/7fffff7fffff",
  "7g59/7g44/5g11/7g23/7fffffdfffff5ffffffff7g171/dg29/dg40/bg23/dg12/dg22/bfffff9g36/dg2",
  "2/dfffffbg12/dg34/9g164/7ffdff3ffffffffdg35/dff3fff7fbg35/bg11/7fffffbg47/bfffff7g77/7",
  "g11/7g17/7fffff7g101/bg131/bg11/bg11/bfffffffffdg43/bfffffbg23/3g20/3ff3ff3ff3ffffffff",
  "7fffff7g17/bfffffbfffffbffffffff3g115/"]

/-- Packed bitset 83 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask83 : Nat := sunMask% [
  "g56/7g181/7ff7ff7g14/7g11/dfffff7ffffffff7g11/7ffffffffdff7g188/5g74/7g11/7g80/bfffff3",
  "ff7g14/3g11/7g23/7fffff3fffff5ffffffff7g63/5g29/7g77/dg70/bg36/dg94/bg12/dg34/9g170/bf",
  "fffffffddg34/dffbfffffbg35/bg17/bg47/3fffff7g77/7g11/7g17/7g107/bg131/bg11/bg65/bfffff",
  "bg23/3ffffffff3g35/7g23/3fffffbffffffff3g115/"]

/-- Packed bitset 84 in the quad geo1r02pos y certificate. -/
noncomputable def certificateQuadGeo1R02PosYMask84 : Nat := sunMask% [
  "g56/7ff7g11/7g11/7g14/7ff7g131/7fffff7f7ff7ffffffff7ff7ff7g11/dfffff7fff7ffff77g10/7ff",
  "ffffffdff7g158/7ff7g26/dff7g71/7fffff7fffff7g234/bg17/bg14/7g133/bffbffbg20/bg12/dg14/",
  "dfffffff9g14/bg50/dfffffbg12/dffbg31/9g170/bffffffffddg34/dffbfffffbg35/bffffff7ffff77",
  "ffffbg23/7g23/3fffff7g30/7g17/7g28/77g28/7g107/bg60/bg29/bg40/bdg10/bg11/bdffffffffdff",
  "ffffffbg34/bfffffbg23/3ffffffff7g11/3ff3ff3ff3ffffffff7fffff7g29/bffffffff3g115/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R02PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R02PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R02PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R02PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R02PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R02PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R02PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R02PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R02PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R02PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R02PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R02PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R02PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R02PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R02PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R02PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R02PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R02PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R02PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R02PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R02PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R02PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R02PosYMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R02PosYMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R02PosYMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R02PosYMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R02PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R02PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R02PosYMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R02PosYMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R02PosYMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R02PosYMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R02PosYMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R02PosYMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R02PosYMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R02PosYMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R02PosYMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R02PosYMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R02PosYMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R02PosYMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R02PosYMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R02PosYMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R02PosYMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R02PosYMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R02PosYMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R02PosYMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R02PosYMask46
private noncomputable def m47 : Nat := certificateQuadGeo1R02PosYMask47
private noncomputable def m48 : Nat := certificateQuadGeo1R02PosYMask48
private noncomputable def m49 : Nat := certificateQuadGeo1R02PosYMask49
private noncomputable def m50 : Nat := certificateQuadGeo1R02PosYMask50
private noncomputable def m51 : Nat := certificateQuadGeo1R02PosYMask51
private noncomputable def m52 : Nat := certificateQuadGeo1R02PosYMask52
private noncomputable def m53 : Nat := certificateQuadGeo1R02PosYMask53
private noncomputable def m54 : Nat := certificateQuadGeo1R02PosYMask54
private noncomputable def m55 : Nat := certificateQuadGeo1R02PosYMask55
private noncomputable def m56 : Nat := certificateQuadGeo1R02PosYMask56
private noncomputable def m57 : Nat := certificateQuadGeo1R02PosYMask57
private noncomputable def m58 : Nat := certificateQuadGeo1R02PosYMask58
private noncomputable def m59 : Nat := certificateQuadGeo1R02PosYMask59
private noncomputable def m60 : Nat := certificateQuadGeo1R02PosYMask60
private noncomputable def m61 : Nat := certificateQuadGeo1R02PosYMask61
private noncomputable def m62 : Nat := certificateQuadGeo1R02PosYMask62
private noncomputable def m63 : Nat := certificateQuadGeo1R02PosYMask63
private noncomputable def m64 : Nat := certificateQuadGeo1R02PosYMask64
private noncomputable def m65 : Nat := certificateQuadGeo1R02PosYMask65
private noncomputable def m66 : Nat := certificateQuadGeo1R02PosYMask66
private noncomputable def m67 : Nat := certificateQuadGeo1R02PosYMask67
private noncomputable def m68 : Nat := certificateQuadGeo1R02PosYMask68
private noncomputable def m69 : Nat := certificateQuadGeo1R02PosYMask69
private noncomputable def m70 : Nat := certificateQuadGeo1R02PosYMask70
private noncomputable def m71 : Nat := certificateQuadGeo1R02PosYMask71
private noncomputable def m72 : Nat := certificateQuadGeo1R02PosYMask72
private noncomputable def m73 : Nat := certificateQuadGeo1R02PosYMask73
private noncomputable def m74 : Nat := certificateQuadGeo1R02PosYMask74
private noncomputable def m75 : Nat := certificateQuadGeo1R02PosYMask75
private noncomputable def m76 : Nat := certificateQuadGeo1R02PosYMask76
private noncomputable def m77 : Nat := certificateQuadGeo1R02PosYMask77
private noncomputable def m78 : Nat := certificateQuadGeo1R02PosYMask78
private noncomputable def m79 : Nat := certificateQuadGeo1R02PosYMask79
private noncomputable def m80 : Nat := certificateQuadGeo1R02PosYMask80
private noncomputable def m81 : Nat := certificateQuadGeo1R02PosYMask81
private noncomputable def m82 : Nat := certificateQuadGeo1R02PosYMask82
private noncomputable def m83 : Nat := certificateQuadGeo1R02PosYMask83
private noncomputable def m84 : Nat := certificateQuadGeo1R02PosYMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 18693, 55392, 23805, 30725, 76441, 78903, 5659, 50899, 23749, 250, 32518, 59577, 130774,
    136423, 92132, 49236, 76474, 52508, 13777, 101201, 135028, 25505, 86532, 31277, 61064, 13829,
    84967, 46268, 90048, 21605, 55731, 22109, 134241, 19715, 33526, 38936, 34348, 67676, 30118,
    153255, 140713, 39369, 55514, 183465, 101408, 53303, 46513, 121760, 25629, 87273, 78172,
    55833, 51173, 53097, 34442, 408, 6237, 14351, 52513, 25992, 81814, 54661, 6564, 178412, 6283,
    199050, 31352, 131025, 50381, 52909, 25230, 97394, 25243, 39779, 953, 5924, 6776, 46511,
    32649, 51146, 63092, 17534, 56187, 25926, 148467, 55913, 23998, 30886, 78119, 31932, 29891,
    46568, 46295, 19624, 54696, 26573, 129987, 72641, 102217, 56317, 103423, 15165, 81984, 53044,
    177309, 96865, 21708, 135214, 97207, 174069, 73108, 105602, 19082, 153784, 149877, 57038,
    166516, 34855, 46850, 150506, 114826, 101807, 122687, 47006, 68811, 73155, 63068, 77057,
    34991, 72940, 149913, 85785, 78460, 179378, 30262, 8046, 18215, 77090, 24701, 126161, 82566,
    101884, 54427, 150658, 103437, 98878, 8836, 57216, 66561, 51490, 57255, 143819, 87481, 104744,
    67483, 87489, 105393, 130540, 15008, 112135, 145804, 135230, 40054, 50559, 178441, 67746,
    159056, 165371, 130267, 77214, 7330, 199058, 144098, 32016, 150466, 30187, 178517, 178175,
    77235, 35197, 17842, 22771, 32947, 109063, 68828, 78442, 79364, 2557, 68013, 149541, 20322,
    165403, 56829, 36053, 176067, 115977, 175595, 121892, 125417, 63987, 154300, 21675, 2770,
    153849, 47512, 157527, 86228, 126179, 3218, 73034, 41447, 113930, 112093, 79539, 110511,
    20424, 161244, 80058, 26978, 51978, 57427, 155865, 63835, 77529, 199074, 22921, 131159, 52619,
    56278, 26344, 46930, 54877, 35793, 34903, 72547, 32511, 66145, 168398, 127737, 41739, 119853,
    41128, 159613, 112037, 49608, 41144, 15796, 85139, 79402, 162129, 63644, 165433, 77435, 69017,
    47933, 92248, 105922, 8139, 178496, 171157, 50506, 137355, 9379, 64222, 48013, 56926, 104020,
    68601, 158070, 53629, 73623, 137452, 154713, 158092, 166712, 98528, 71069, 27353, 137243,
    54508, 27032, 23827, 63940, 187137, 186712, 119979, 92980, 79570, 137398, 105586, 35640,
    97113, 120173, 21084, 96475, 110370, 199100, 199118, 3433, 106202, 198866, 125332, 42518,
    106211, 199127, 177452, 191106, 120208, 153991, 116204, 195951, 10008, 146315, 165494, 193293,
    154003, 199137, 88173, 137976, 183910, 88193, 199155, 64812, 158617, 178668, 27885, 166797,
    30522, 185057, 165859, 109533, 128336, 199182, 199198, 178703, 99588, 199211, 109545, 27913,
    43078, 99626, 138104, 199224, 199245, 178716, 199255, 32306, 199271, 10328, 199288, 156201,
    184433, 194554, 95968, 199305, 145716, 116685, 60655, 159992, 93639, 93653, 156325, 166179,
    178739, 158636, 151593, 138366, 127853, 4092, 184107, 16288, 116736, 195517, 10742, 28314,
    167102, 136688, 190564, 159005, 130492, 4349, 178821, 4370, 178838, 88708, 4417, 186532,
    136884, 161727, 4558, 126633, 145237, 135476, 184116, 156416, 43891, 146871, 136741, 168095,
    55345, 177718, 102933, 83580, 176297, 114733, 99950, 179743, 99952, 129740, 179982, 154790,
    90351, 179744, 91081, 11356, 199321, 54337, 170777, 199337, 156540, 97248, 199348, 199371,
    58378, 197757, 117235, 177848, 156758, 199387, 48825, 164167, 117435, 89334, 179052, 197713,
    115429, 109868, 58830, 147355, 175270, 170152, 199392, 159238, 192820, 165996, 179056, 179077,
    12279, 179100]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [84199, 117515, 86667, 176571, 37983, 199412, 12381, 199439, 143233, 65219, 167591, 114563,
    183189, 190434, 140627, 180888, 179162, 164370, 108203, 179174, 168904, 121991, 170433,
    199453, 108252, 179206, 170815, 65352, 178282, 199460, 52326, 199473, 199495, 144706, 147596,
    179226, 199506, 140659, 152711, 154169, 139055, 78724, 31441, 121164, 161012, 199534, 45582,
    199550, 162842, 25076, 179306, 65718, 199567, 199569, 103505, 110583, 199585, 124592, 197652,
    199615, 164668, 76292, 108668, 157353, 45820, 199621, 108713, 168318, 199639, 199650, 199676,
    31474, 199685, 199699, 29639, 71365, 113703, 199722, 29680, 199733, 170968, 191736]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 24144, 35, 134827, 46029, 50330, 46010, 46220, 62542, 71919, 13847, 46610, 128366, 205,
    46279, 161546, 18761, 80653, 17775, 149295, 5804, 25494, 19472, 633, 19865, 21545, 103309,
    5699, 61098, 97418, 13557, 5990, 1575, 38962, 81714, 121726, 97537, 134277, 34331, 52894,
    17463, 54055, 144840, 155558, 90584, 167995, 190532, 126083, 13907, 20053, 30099, 150046,
    72300, 76846, 38883, 34529, 38915, 62926, 70729, 34393, 1052, 18017, 95283, 115504, 125897,
    1701, 32820, 135766, 50408, 35110, 157491, 131230, 62117, 96349, 189723, 144375, 27373, 72462,
    40637, 90180, 115941, 131435, 51381, 69197, 20813, 60073, 47473, 98260, 2727, 102270, 32154,
    79454, 125091, 189730, 9315, 80338, 155890, 131848, 79489, 129975, 151505, 156277, 190055,
    61664, 28096, 58019, 129689, 156343, 176743, 119094, 168414, 28241, 88623, 160102, 10725,
    116757, 118540, 147155, 141563]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [33664, 46137, 72004, 33392, 60848, 29778, 61353, 90127, 17205, 349, 153160, 297, 96851, 38949,
    40098, 57303, 103843, 66316, 82547, 30962, 8623, 77440, 98319, 36799]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [33664, 46137, 33392, 60848, 17205, 125746, 90127, 158016, 349, 77190, 17178, 55447, 96851,
    30802, 38949, 61200, 97678, 66025, 86183, 56427, 57303, 103843, 69156, 153817, 19124, 82547,
    51432, 36799]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [81767, 33734, 60848, 144095, 29778, 90127, 125746, 349, 22125, 7604, 153160, 33878, 97678,
    30763, 126983, 57303, 145816, 69156, 66316, 169537, 199744, 179334, 93758]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [45995, 72004, 60848, 90127, 33734, 297, 22125, 46757, 153160, 22435, 38949, 7604, 145816,
    103843, 66316, 141879, 56838, 77440, 171001, 188854, 186869]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [24144, 134827, 46031, 49213, 49183, 17178, 13557, 13716, 50330, 97350, 31510, 46245, 55711,
    60848, 84984, 81767, 29766, 76462, 31589, 50340, 46220, 71919, 205, 111222, 5699, 150195,
    72378, 103309, 5691, 38770, 25189, 103710, 23956, 13662, 125746, 130906, 140703, 39803, 97418,
    55937, 188873, 119081, 61224, 266, 134847, 144840, 121726, 49422, 158016, 90127, 61360, 87230,
    30802, 6424, 95283, 34022, 349, 19506, 70733, 1052, 149295, 14123, 17393, 66025, 34395,
    140064, 34413, 34331, 61323, 97678, 23566, 95272, 79169, 35110, 126983, 96349, 190532, 20578,
    46945, 115296, 167959, 105493, 35246, 103970, 21784, 90180, 73708, 60073, 36081, 73758, 24504,
    49951, 34637, 39096, 55447, 34529, 38915, 38962, 1701, 32820, 50408, 97953, 155558, 131230,
    189723, 57303, 86166, 1860, 180193, 167712, 40245, 188906, 77050, 77847, 35854, 179372, 56296,
    7101, 15171, 47831, 69156, 145042, 150611, 51381, 47473, 109307, 159523, 77409, 135730, 41247,
    2727, 20346, 102270, 30240, 24027, 158223, 122972, 79454, 53561, 125091, 71758, 109109, 9315,
    15334, 98276, 73438, 158754, 164791, 64166, 155066, 98894, 155685, 180140, 149602, 151505,
    156279, 169537, 168414, 28241, 116757, 43687, 93758, 23853, 12019, 159322, 191047, 102986,
    147155, 84147, 103071, 155239, 199763, 113464, 65201, 111122, 68358, 199789, 59229, 125256,
    129781, 79866, 13008, 108406, 173377]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 35, 33664, 33392, 46137, 46010, 32493, 21581, 62542, 19865, 46167, 13847, 128366, 144095,
    144188, 39161, 72300, 161546, 633, 5668, 226, 29868, 52894, 81714, 154538, 86183, 157491,
    190609, 144375, 27373, 115943, 153817, 22345, 19124, 32154, 129975, 190055, 36799, 118540,
    100364]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 60423, 33392, 38747, 98, 32493, 46137, 22568, 31320, 62542, 21581, 153721, 39161, 17080,
    158141, 144188, 130760, 154538, 72300, 190609, 5668, 17383, 29868, 81714, 633, 128362, 126957,
    26557, 147904, 115943, 153817, 63611, 92889, 61664, 119089, 132652, 199794, 197989, 48757,
    197698, 100364, 113088]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 38747, 113776, 32493, 46010, 98, 21945, 144188, 39161, 46620, 17080, 226, 61098, 144095,
    22125, 154538, 30763, 87253, 52465, 17383, 153598, 1210, 80536, 18017, 125897, 26146, 165676,
    51401, 163138, 79489, 129975, 176743, 119089, 179334, 197698, 100364]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 46610, 46010, 80653, 62542, 19865, 13847, 161546, 128362, 144095, 633, 72300, 22125,
    30763, 226, 29868, 52894, 1030, 81714, 18017, 125897, 144375, 145816, 27373, 115943, 19124,
    98260, 32154, 79489, 129975, 165717, 28096, 58019, 176743, 199744, 179334]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [24144, 134132, 49213, 46010, 33734, 62852, 81767, 13692, 38770, 62760, 17235, 5588, 17308, 349,
    111222, 25189, 153160, 54242, 205, 29739, 278, 17435, 46225, 19472, 71919, 18720, 97350, 226,
    141670, 23956, 50340, 76890, 125756, 6424, 103691, 56153, 39476, 56111, 30763, 87007, 33886,
    144095, 25760, 144840, 39815, 24236, 80653, 87253, 90127, 50974, 34353, 61323, 95283, 85836,
    6749, 17383, 38883, 1030, 23566, 14103, 96071, 140064, 79183, 61098, 79164, 76590, 150046,
    97636, 66025, 34395, 22125, 1297, 39223, 95519, 102052, 96349, 145816, 8174, 130795, 55447,
    6823, 1575, 22649, 70733, 1052, 154532, 18017, 125897, 90651, 32820, 165210, 26278, 51286,
    61999, 92449, 126983, 57303, 176698, 35735, 34881, 190532, 24428, 77996, 167712, 115300,
    167959, 35862, 47011, 105493, 59802, 24633, 2604, 176863, 47473, 3157, 164787, 26868, 101971,
    73049, 63809, 51952, 24819, 82517, 73652, 97537, 18824, 18005, 20530, 79186, 72462, 188904,
    179372, 56296, 153927, 177216, 21784, 60736, 150611, 69197, 176841, 60073, 56856, 199816,
    73758, 98260, 18198, 41247, 20346, 30254, 24027, 71731, 175615, 81706, 17912, 63653, 47910,
    9315, 190702, 26857, 150921, 98320, 15885, 64235, 98388, 49951, 63739, 159659, 90834, 62180,
    23113, 48091, 32244, 87762, 137568, 111901, 93047, 129975, 119352, 165717, 28096, 28120,
    178755, 176743, 127567, 28241, 10725, 116757, 179334, 52127, 74322, 199827, 128887, 83551,
    103591, 74507, 88868, 156463, 114432, 178916, 163846, 173860, 167268, 74633, 104934, 182271,
    151882, 94337, 80082, 147155, 147225, 103603, 52266, 176543, 80155, 199763, 113464, 167576,
    199844, 199870, 129298, 192879, 120659, 170824, 127705, 76373, 89938, 52450, 70669, 84955]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 45995, 46031, 46220, 49183, 31510, 60848, 50330, 46245, 33765, 17178, 46053, 13847, 76462,
    110171, 39280, 168983, 51153, 61224, 21618, 188873, 62542, 29868, 62926, 39193, 55937, 49422,
    131019, 153891, 103970, 76499, 39096, 34413, 39036, 130818, 97418, 6810, 1701, 189723, 31771,
    15171, 90180, 48073, 20053, 921, 134277, 72300, 96841, 5990, 52894, 97678, 7561, 7604, 131230,
    176818, 7853, 34971, 35246, 67213, 69156, 171001, 93008, 98514, 103811, 8951, 151505, 156279,
    168414, 199879, 84100, 199899, 68356, 199905, 65336, 108738, 168942]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [46031, 13557, 17178, 49183, 46220, 17080, 31510, 60848, 103309, 98, 84984, 46245, 25637,
    150195, 51153, 76462, 31589, 52465, 29766, 21945, 110171, 168983, 61360, 31320, 21618, 188873,
    46620, 153598, 39193, 49422, 6810, 103968, 5691, 134847, 34413, 29868, 1210, 34022, 55937,
    131019, 61224, 1701, 192178, 189723, 90180, 163138, 158782, 48073, 921, 14123, 34331, 97678,
    15516, 95272, 149295, 22509, 165676, 97953, 131230, 154349, 46945, 120884, 81967, 72811,
    15171, 35246, 67213, 146073, 51401, 155791, 18180, 51217, 79454, 73438, 102491, 137411, 53632,
    103811, 8951, 21685, 151505, 156279, 168414, 93977, 100055, 100134, 178990, 84100, 100364,
    113088, 89475, 199932, 199905, 199949]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [45995, 5544, 31247, 17178, 17080, 114681, 32602, 49183, 17341, 60848, 33765, 134847, 62776,
    46053, 39280, 68518, 52465, 98, 110171, 80191, 21945, 17344, 50861, 19494, 103653, 22549, 270,
    29802, 153598, 55937, 61224, 22027, 67916, 130932, 97584, 1210, 49422, 165676, 189723, 31771,
    15171, 103968, 137411, 21685, 29868, 55467, 15516, 6018, 79127, 95272, 131201, 22509, 8299,
    147898, 76940, 85661, 72811, 3054, 66316, 51401, 8532, 137497, 155791, 105567, 26515, 59830,
    57207, 158782, 21017, 181654, 199960, 199982, 149753, 43524, 93794, 80611, 199996, 84100,
    199899, 21499]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [45995, 31247, 46220, 17080, 33399, 50330, 32602, 84984, 114683, 33765, 29842, 13847, 187353,
    68518, 110612, 25581, 46053, 39280, 76499, 158180, 21945, 17344, 19494, 270, 60689, 134277,
    153598, 80506, 110205, 122793, 55937, 200000, 29802, 22027, 32812, 7561, 1701, 103968, 111607,
    21685, 67916, 130932, 5990, 1103, 34529, 1199, 38915, 55467, 7604, 186415, 147995, 8299,
    85661, 31771, 7484, 72811, 72816, 127791, 67213, 90166, 3054, 181360, 66316, 141879, 51401,
    8532, 2127, 47896, 98757, 47942, 73438, 105567, 66526, 121396, 47973, 137388, 158782, 98514,
    103811, 151505, 199980, 28128, 60961, 93794, 195191, 4581, 167187, 93977, 169845, 199879,
    192745, 80466, 148423, 179104, 199905, 65336, 29437, 152855]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [45995, 161525, 46029, 61761, 17190, 46010, 62852, 205, 46118, 25494, 21545, 13847, 19531,
    33765, 19472, 46220, 13692, 62542, 29842, 13665, 33734, 17304, 71890, 50330, 25573, 54189,
    46225, 144095, 18720, 29739, 76499, 187353, 46053, 141670, 266, 60689, 68518, 150228, 18761,
    84984, 173972, 120842, 188873, 153160, 29802, 20053, 46769, 96538, 95238, 86581, 55937, 6749,
    1599, 6445, 39223, 166421, 97545, 134277, 5990, 17463, 62926, 34393, 18005, 23958, 38883,
    18017, 122793, 76590, 162782, 150046, 97636, 61323, 1019, 96841, 1103, 38915, 22125, 54055,
    5960, 62057, 47721, 158502, 7561, 1701, 32820, 26201, 144375, 92405, 24428, 77996, 35246,
    60736, 66316, 150611, 59802, 24633, 141879, 69197, 56838, 47473, 2188, 47942, 64235, 90834,
    111607, 62180, 102517, 98514, 130795, 39096, 72300, 76842, 6823, 34529, 1575, 1297, 72217,
    175447, 14997, 167860, 20500, 68706, 52594, 155459, 137123, 7229, 66101, 189668, 1681, 63168,
    125897, 96319, 165210, 135762, 178450, 7604, 51286, 131313, 92432, 98624, 147995, 171963,
    35735, 145816, 188886, 31771, 188906, 167959, 7484, 35862, 179372, 153891, 171976, 7853,
    63375, 67213, 73291, 95754, 20813, 60073, 56856, 3157, 80338, 73438, 26857, 95703, 150921,
    171001, 40858, 64179, 15885, 61291, 41495, 69350, 155685, 15428, 67359, 42008, 64320, 2239,
    188934, 98476, 22069, 150716, 98490, 52578, 48091, 91724, 98496, 183517, 2279, 73646, 77516,
    103811, 8951, 93047, 21043, 94910, 60639, 60232, 186229, 93418, 200016, 200047, 43204, 193619,
    151505, 199980, 28096, 28120, 156343, 176743, 119094, 60961, 74160, 169845, 104992, 199879,
    200058, 75443, 148423, 75636, 37909, 90862, 133604, 176543, 170901, 80155, 199763, 113464,
    179104, 200072, 200081, 68356, 129298, 199905, 45354, 200108, 170824, 65336, 129336, 179281,
    117823, 152863, 113673, 117969]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 50294, 140016, 49465, 35, 50306, 94634, 134150, 72004, 46279, 97321, 46064, 297, 32625, 633,
    56153, 103309, 139295, 195417, 46757, 5804, 278, 19536, 159367, 6137, 50462, 154640, 56404,
    131230, 141836, 52894, 38949, 1052, 81714, 92227, 96955, 162949, 26149, 50408, 35110, 176818,
    97715, 1498, 115941, 41318, 155890, 42218, 35621, 115850, 155737, 186170, 3316, 121572,
    177377, 169252, 69995, 138175, 156277, 190055, 28240, 115084, 147155]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 24144, 35, 49465, 76890, 90127, 46064, 134150, 46279, 17235, 50306, 56153, 5804, 278, 55467,
    6137, 131230, 141836, 134551, 17344, 34353, 1030, 38962, 1052, 81714, 25762, 35110, 157491,
    96349, 57303, 176818, 46899, 40637, 115943, 35621, 155737, 186170, 156279, 58019, 178755,
    168414, 127567, 28241, 104934, 130067, 151882, 147155]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [24144, 49213, 31247, 50294, 140016, 33399, 19494, 17235, 13773, 72004, 39280, 90127, 5588,
    21937, 17435, 158180, 46606, 39476, 24236, 134150, 22027, 1052, 25760, 110205, 46426, 3054,
    141248, 50340, 278, 34353, 1030, 143695, 34839, 1498, 40637, 127791, 2604, 8532, 2127, 98320,
    73063, 137568, 104934, 104226, 192745, 80466, 192879, 200123, 84707]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 140016, 50294, 33399, 13622, 21937, 19494, 134150, 134836, 94634, 139295, 46064, 72004,
    158180, 13773, 95448, 144164, 22027, 46757, 32625, 103309, 31087, 46740, 118981, 98308, 77905,
    51013, 1030, 38949, 66024, 162161, 6137, 50462, 154640, 131230, 115326, 155737, 34353, 105204,
    52894, 1052, 81714, 60508, 92227, 157491, 1498, 72723, 137098, 7489, 127791, 69381, 15498,
    115850, 137568, 3316, 121572, 64474, 177377, 88394, 104934, 104226, 115084, 192745, 80466,
    33120, 104371, 187994, 198464, 188006, 84707]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [24144, 17178, 52465, 17080, 54017, 49213, 49183, 46010, 22549, 98, 76462, 111222, 76441, 97350,
    31510, 92132, 49236, 52504, 50899, 5691, 17308, 349, 333, 134847, 110171, 13907, 23956,
    121247, 22568, 46387, 134241, 22109, 25637, 113776, 103653, 53294, 19774, 24197, 31320, 953,
    18824, 15516, 1297, 408, 6237, 6564, 140703, 136437, 49422, 24236, 14123, 17383, 29868, 79127,
    153756, 121729, 143618, 61360, 119052, 34353, 38883, 56153, 19711, 61224, 56111, 34348, 67676,
    66025, 70733, 87212, 164687, 95272, 34022, 104637, 55731, 485, 51077, 6520, 150195, 62572,
    23791, 34323, 136007, 6922, 78925, 30798, 140063, 87230, 34292, 22323, 130795, 34529, 97678,
    90127, 1210, 79169, 180193, 34855, 53428, 1853, 40637, 124226, 34919, 51641, 15694, 73108,
    165676, 35110, 92449, 79186, 87090, 26201, 40548, 150466, 98089, 120884, 115296, 72791,
    193193, 70887, 29933, 22509, 26557, 80257, 147898, 131159, 178465, 145627, 105493, 103970,
    125026, 21784, 78442, 90180, 9146, 145042, 20792, 113908, 125421, 122947, 24027, 41886, 2851,
    112114, 57303, 77996, 35854, 68811, 59789, 72858, 47405, 7910, 200130, 78386, 9135, 27098,
    27127, 22845, 27421, 77381, 82278, 63940, 22345, 51401, 8558, 155791, 18180, 52673, 157513,
    162614, 20346, 102270, 64053, 57374, 36209, 176810, 17912, 47100, 114249, 47108, 49951, 98863,
    63745, 159659, 77968, 36576, 183501, 48073, 87762, 169095, 176870, 50634, 111901, 53632,
    63835, 55102, 51345, 179535, 41680, 53465, 112215, 61485, 53389, 66291, 146049, 77332, 161180,
    158409, 36433, 9071, 63443, 20713, 41768, 72932, 30240, 162143, 53561, 35587, 95568, 141917,
    56504, 47569, 57207, 98408, 173899, 57216, 77144, 23113, 98528, 8951, 36329, 54510, 166464,
    146637, 165717, 93661, 192118, 169537, 168023, 36916, 200159, 119089, 127843, 168414, 199794,
    43687, 190577, 4370, 178838, 136884, 188234, 139541, 83462, 160306, 99777, 160329, 99830,
    91980, 178916, 163846, 114733, 104942, 200168, 179743, 80915, 200177, 179744, 179772, 151882,
    90358, 100134, 110410, 97248, 37138, 96175, 152046, 90393, 89129, 179836, 37584, 124543,
    183634, 81022, 183164, 177093, 182391, 86965, 179846, 75346, 135518, 102986, 197698, 147155,
    100364, 5305, 118562, 173887, 170125, 192801, 113088, 200197, 200219, 200236, 139744, 75622,
    94504, 191604, 200250, 38186, 12550, 38305, 113464, 113508, 190416, 183189, 114613, 152585,
    199949, 129781, 189431, 79866, 199487, 127386, 79885, 183708, 52762, 200271, 200282, 200289,
    65577, 200313, 127705, 186438, 200332, 84869, 62490, 181228, 186377, 52450, 157429, 143598,
    33207, 168942, 70699]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [30, 161522, 13557, 55392, 158141, 38747, 17345, 103309, 60848, 46245, 46268, 76474, 13716,
    21945, 13617, 78903, 32518, 13777, 21581, 153721, 135028, 14351, 18720, 84967, 130760, 125746,
    39161, 416, 71919, 61064, 84986, 87273, 149435, 46768, 29766, 55770, 25762, 81779, 188873,
    103710, 119081, 14334, 79164, 49494, 101408, 50340, 34413, 55447, 26074, 144840, 140713,
    54091, 130774, 51173, 33524, 30118, 23566, 154538, 46568, 158016, 55514, 39525, 26146, 143696,
    31589, 136423, 18861, 39096, 61323, 76874, 1052, 80536, 30886, 131019, 7573, 90651, 35083,
    105602, 129987, 166378, 34637, 17534, 30802, 153255, 46751, 153784, 103931, 86569, 126983,
    189723, 190609, 163050, 46945, 77050, 150346, 109063, 79364, 8481, 73758, 159523, 21675,
    55578, 159619, 77435, 47910, 101647, 87481, 24344, 819, 26089, 56187, 46817, 102052, 155507,
    155578, 85882, 96349, 154349, 95523, 41641, 20578, 72781, 171143, 26664, 72641, 15147, 144472,
    15171, 127008, 49608, 67080, 41178, 68956, 20322, 47477, 115977, 109307, 51762, 135730, 79454,
    85785, 163138, 183838, 30042, 47512, 2120, 175615, 17893, 2197, 98276, 92248, 119188, 98894,
    92980, 90834, 51490, 57255, 35640, 41591, 156279, 28214, 166205, 163660, 161281, 33075,
    187800, 4569, 50065, 48532, 191175, 192712, 11303, 83580, 179968, 151865, 130067, 91081,
    100016, 199321, 23853, 48757, 191047, 165610, 78656, 192057, 191120, 159248, 179077, 86473,
    176575, 89475, 192153, 170680, 108203, 192881, 185832, 200340, 184349, 13008]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [134827, 46031, 60423, 32493, 13829, 195, 18693, 31277, 33392, 5699, 153733, 266, 25243, 33891,
    34395, 144188, 39803, 51146, 101201, 38859, 72136, 92889, 126161, 46220, 13662, 95225, 38962,
    61200, 155032, 121726, 149295, 22921, 1827, 40660, 63081, 35246, 67213, 115571, 56772, 60073,
    154300, 153849, 73438, 3218, 9379, 68601, 4092, 65201, 164374, 89651, 192920]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [134827, 46031, 60423, 32493, 195, 5699, 121229, 17269, 19443, 17361, 55860, 14103, 67570,
    13662, 72005, 33891, 17236, 72136, 72154, 130517, 38859, 101521, 46490, 34395, 149295, 56684,
    46220, 95225, 31076, 38962, 1827, 77224, 105355, 115571, 147973, 141248, 154300, 92889, 4082,
    165030, 192878, 164374, 89651, 192920, 160944]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [18693, 17341, 226, 195, 31277, 121229, 17269, 22088, 19443, 31261, 134145, 200356, 17361, 5668,
    17435, 72005, 38859, 97584, 14103, 33891, 62852, 50861, 101521, 22027, 68701, 47174, 34395,
    113756, 92417, 56684, 3157, 95225, 92325, 6661, 61999, 72434, 1827, 77226, 188904, 121650,
    115571, 147973, 146073, 105896, 20028, 141248, 144750, 197950, 158782, 137411, 63809, 4082,
    36973, 93794, 165030, 147401, 108144, 164370, 160944]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [134827, 46031, 18693, 13829, 226, 31277, 39815, 101201, 34395, 46220, 13662, 68701, 1575,
    25230, 51146, 149295, 188904, 81967, 149541, 47460, 18198, 3157, 78119, 53097, 6254, 22921,
    76735, 121650, 35246, 67213, 56772, 146073, 60073, 154300, 30262, 125091, 153849, 81706,
    126161, 3218, 9379, 68601, 28096, 4082, 55345, 165030, 12032, 108144, 164374, 89651, 192920,
    160944, 38493]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 161522, 13557, 60423, 55392, 17249, 158141, 121229, 76474, 46245, 25459, 13716, 17341,
    72005, 32518, 134145, 17269, 17361, 21581, 71954, 84967, 125756, 200356, 39161, 80497, 416,
    130517, 13617, 60848, 71919, 87273, 81779, 14103, 153721, 25762, 19443, 135028, 84986, 33524,
    55860, 29764, 18861, 39096, 144840, 137047, 6661, 18951, 50340, 55770, 62852, 34521, 68701,
    154538, 166354, 158016, 101363, 61064, 53097, 26074, 148447, 122778, 101408, 55514, 131019,
    26048, 33891, 95225, 130846, 34413, 55447, 76874, 47174, 193250, 26146, 105602, 126983, 31589,
    101521, 22027, 34637, 55805, 17534, 61323, 819, 30802, 155032, 7573, 49565, 155578, 86569,
    190609, 163050, 1827, 20578, 46945, 26664, 150346, 47830, 115571, 8481, 143790, 36020, 47460,
    144750, 159523, 17893, 2197, 97797, 42030, 47141, 55083, 61200, 171064, 103931, 59916, 154349,
    56449, 95523, 166378, 77226, 148377, 55557, 162902, 62438, 171143, 122902, 72641, 52649,
    15147, 72811, 169044, 127008, 147973, 67080, 23001, 27437, 41178, 141248, 9225, 2033, 109299,
    115837, 51772, 8602, 155798, 135730, 35549, 92889, 163138, 183838, 164890, 197950, 47918,
    15334, 92248, 60765, 102388, 92980, 166700, 162293, 57255, 26978, 20468, 83250, 185141,
    182153, 4082, 166201, 166217, 163724, 77598, 4391, 33389, 83554, 60290, 130067, 83683, 118473,
    44155, 89186, 129074, 165030, 191047, 189218, 200376, 200389, 108144, 182812, 193205, 185716,
    192878, 164374, 192881, 160944]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [46031, 38747, 5699, 5668, 103309, 61115, 14351, 13777, 195, 30886, 67570, 18720, 38859, 130551,
    79164, 140713, 72154, 31076, 80536, 46751, 72136, 113756, 103710, 119081, 56684, 79364, 55578,
    17236, 136423, 92325, 51173, 26089, 78879, 90651, 105355, 77050, 146005, 154300, 15834, 51434,
    98894, 51490, 24799, 161281, 50065, 179968, 151865, 192920, 68422]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [13521, 38747, 60435, 101339, 153582, 5668, 29779, 61115, 59551, 17236, 31582, 19910, 168,
    157465, 18720, 79164, 34251, 149974, 71887, 67570, 25540, 136423, 92325, 150185, 51029, 77176,
    31076, 134288, 62940, 80536, 46751, 113756, 81225, 153784, 54862, 154300, 2120, 82317, 98894,
    51978, 24799, 179968, 135499]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [13521, 101339, 61115, 14351, 153582, 29779, 49711, 197016, 226, 17435, 144164, 19910, 157465,
    31582, 61098, 101303, 140713, 62760, 50861, 25540, 51029, 81225, 90651, 54862, 7401, 40671,
    71887, 92325, 19808, 97584, 77176, 34251, 91250, 153784, 72434, 97747, 76962, 128457, 126053,
    8591, 69381, 63809, 36973, 93858, 28743, 194110, 173066]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [77920, 71887, 61115, 14351, 18693, 97584, 21945, 157465, 18720, 54548, 140713, 19910, 149435,
    79164, 72332, 90651, 92417, 149974, 78903, 50861, 92325, 51173, 62940, 80536, 30886, 113756,
    81225, 119081, 34613, 54862, 7401, 56684, 79364, 21675, 17435, 25540, 26089, 38936, 46751,
    91250, 153784, 189723, 72434, 121650, 146005, 20322, 175615, 8719, 63809, 163660, 36973,
    93794, 179968, 117144, 192153, 200340]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [13521, 16, 161522, 13557, 17341, 5704, 62760, 17345, 153582, 226, 114681, 22088, 121229,
    134145, 25452, 31261, 5766, 49470, 50861, 31582, 14103, 71887, 125756, 17275, 84967, 61098,
    39161, 14351, 111234, 144164, 17435, 19910, 17361, 141670, 13706, 14334, 55514, 18951, 26048,
    25555, 62852, 39096, 76753, 101407, 140713, 17942, 71954, 18861, 34251, 101315, 193250, 78899,
    92325, 97584, 158016, 56449, 2505, 149974, 31589, 29764, 22027, 55805, 97636, 26074, 153598,
    91250, 54862, 72434, 47806, 40268, 9225, 115837, 155798, 197950, 64104, 166700, 34629, 130846,
    68701, 47174, 148447, 39359, 171064, 24120, 90651, 170727, 92417, 105602, 49565, 150440,
    153784, 8273, 96327, 143696, 8299, 59916, 154349, 163050, 7691, 34868, 166378, 97747, 76962,
    77226, 148377, 55557, 7401, 128457, 67026, 46945, 40671, 121650, 26664, 72641, 2041, 8591,
    144750, 51772, 8602, 41247, 131774, 183838, 159617, 2197, 92248, 40837, 60765, 102388, 92980,
    153344, 162293, 63809, 47141, 79043, 73919, 98517, 86284, 116757, 36973, 116826, 52127,
    174531, 132871, 177175, 179982, 118473, 112949, 194110, 94400, 189218, 200411, 125204, 12867,
    160944, 45546, 65652]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [17249, 5588, 101339, 32518, 158141, 135028, 101408, 71919, 144840, 162875, 50340, 13716, 79164,
    46568, 46245, 84986, 17534, 18005, 26278, 20578, 150346, 158782, 24833, 33891, 153721, 95225,
    51173, 55447, 61323, 155032, 25762, 141751, 126983, 102084, 129987, 95523, 159523, 135730,
    21675, 17893, 150658, 163724, 93794, 11303, 89186, 173066, 86473, 113234, 200389, 16757]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [85627, 101339, 17249, 32518, 50358, 29779, 38834, 158141, 157465, 144840, 81225, 101363, 50340,
    65917, 52548, 162875, 13716, 25540, 95225, 22619, 101303, 96718, 39865, 26278, 20578, 46245,
    38806, 33891, 153721, 19808, 51029, 61323, 33524, 55467, 1031, 81779, 141751, 124221, 105441,
    1827, 150346, 159523, 98450, 4391, 93858, 118349, 11221, 138539, 11303, 80070, 89186, 129082,
    173708, 173066, 192820, 16757, 133911]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [21534, 85627, 101339, 17249, 24173, 60423, 50358, 157465, 38834, 52548, 50340, 1152, 18005,
    65917, 29779, 25542, 95225, 22619, 26278, 47519, 33765, 33254, 153721, 19808, 67916, 51029,
    55467, 1031, 30802, 22044, 30884, 39865, 90896, 50578, 150340, 32550, 77477, 118349, 138539,
    129056, 173066, 16736]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [101339, 5588, 50358, 5629, 38834, 144840, 52548, 85774, 162875, 17235, 55467, 79164, 46568,
    65917, 38806, 136423, 18005, 158782, 24833, 33765, 25542, 67916, 51173, 55447, 1031, 30802,
    30884, 61333, 39865, 141751, 102084, 50578, 21675, 163138, 47519, 41900, 135100, 150658,
    77477, 127157, 93794, 200431, 118349, 74529, 138539, 154790, 173066, 148297, 133911, 31200,
    200437, 70515]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 18693, 17341, 5588, 278, 78903, 72005, 62760, 134145, 77920, 17345, 17435, 21945, 226, 250,
    46268, 32518, 50340, 62852, 19443, 50861, 31273, 125756, 61064, 14351, 14103, 21605, 84967,
    61098, 103710, 71919, 17235, 141670, 50974, 23566, 72332, 55514, 29766, 25760, 144840, 140713,
    153598, 79164, 46568, 87253, 51173, 97584, 30118, 18005, 85774, 6937, 87108, 26048, 33524,
    47174, 6823, 1052, 129987, 76940, 178517, 87010, 72641, 72679, 144750, 73758, 21675, 3157,
    175615, 97636, 17526, 55447, 68701, 38936, 22125, 90896, 90651, 131201, 153784, 61999, 126983,
    8299, 96349, 154349, 166378, 167712, 47011, 72811, 163126, 59802, 24633, 95782, 149541, 47460,
    20322, 56856, 186712, 163138, 35602, 90834, 158782, 8174, 137411, 162293, 87481, 53629, 73919,
    24833, 1575, 19624, 35042, 92417, 26146, 51286, 105602, 102052, 56405, 102084, 72385, 72434,
    46918, 76962, 54877, 34903, 24428, 85661, 76735, 188904, 20599, 121650, 18145, 63068, 177216,
    146073, 41178, 40739, 105896, 20028, 141248, 187137, 115977, 41247, 71731, 79459, 81706,
    92248, 3259, 40837, 150658, 92980, 79539, 63809, 21017, 21685, 2299, 181654, 129975, 199960,
    151593, 176743, 180557, 127157, 163660, 116757, 36973, 58122, 179334, 52127, 93794, 77569,
    199827, 4558, 74529, 83570, 173860, 74633, 179968, 117144, 154790, 199321, 199337, 142741,
    180042, 120479, 75375, 84100, 102965, 78656, 192820, 52266, 147401, 86473, 144819, 200460,
    200389, 167576, 114563, 140627, 164370, 108203, 120659, 170815, 124056, 182843, 31200, 160944,
    38493, 161012, 65652, 117986, 199650, 199699, 101123, 29659, 199733, 180999]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [161522, 55392, 5544, 13557, 114681, 103309, 46225, 158141, 13716, 46245, 60848, 13777, 13829,
    18720, 87273, 21618, 39161, 101201, 84986, 30763, 46620, 101408, 130774, 34413, 30886, 14334,
    120872, 143696, 205, 135028, 136423, 119081, 51146, 710, 189723, 76474, 31589, 46295, 78119,
    53097, 25230, 6254, 85849, 96071, 39369, 192178, 17893, 2197, 26089, 26074, 18017, 131019,
    32820, 46945, 67213, 49608, 23827, 47477, 159523, 79454, 159619, 47512, 47910, 3218, 131521,
    101971, 22069, 60532, 27353, 156279, 100055, 178990, 179077, 192153, 200477, 200340]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [161522, 13557, 103309, 114681, 121229, 60848, 158141, 21571, 18720, 46245, 13716, 49470, 76474,
    39161, 5766, 87273, 71887, 80497, 17275, 31261, 111234, 84986, 86699, 101408, 136423, 14334,
    6661, 19910, 17361, 130774, 18861, 119081, 143696, 153721, 31589, 39096, 34413, 26074, 30886,
    148447, 131019, 189723, 148377, 2505, 149974, 150346, 79364, 22027, 92325, 55805, 130846,
    62940, 193250, 35075, 141751, 8273, 95523, 77226, 105329, 46945, 26664, 127008, 147973, 49600,
    67080, 47477, 2041, 8587, 51772, 159523, 155798, 135730, 79454, 183838, 159619, 17893, 2197,
    8719, 47918, 102388, 156279, 132871, 187208, 151850, 179930, 179077, 192881]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [161522, 5544, 114681, 5704, 21571, 49470, 153582, 17275, 5766, 18861, 30884, 39161, 19910,
    50358, 50870, 33765, 31261, 13706, 71887, 111234, 144164, 136423, 14334, 101407, 177205,
    17361, 19494, 144095, 139310, 18951, 143696, 31589, 25542, 67916, 67772, 148447, 34251, 85849,
    155565, 20130, 148377, 23001, 23827, 27451, 155798, 130846, 34521, 26074, 6018, 76753, 34613,
    170727, 86068, 149974, 119598, 31771, 26664, 35864, 165390, 2041, 8591, 51772, 8602, 148742,
    135100, 101938, 77477, 185161, 85302, 116826, 132871, 177175, 118473, 112949, 179930, 194110,
    189218, 192881, 23332, 200481, 125271, 70515]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [55392, 5544, 114681, 153160, 49470, 17275, 60848, 46245, 13829, 130774, 136423, 5766, 67916,
    87273, 101201, 19472, 39161, 46620, 101408, 6661, 23977, 31261, 120872, 71887, 18720, 30763,
    86699, 39369, 13692, 19494, 101407, 51146, 119598, 31860, 135028, 25555, 46295, 30884, 97394,
    85849, 26278, 155565, 189723, 31771, 35864, 199816, 105922, 77477, 22027, 78119, 153255,
    25230, 154532, 77214, 86068, 26664, 32925, 57325, 23827, 2041, 8587, 148742, 8719, 101971,
    48091, 27353, 87489, 156279, 125539, 177175, 179077, 199412, 170824, 38430, 125271, 200503,
    29680]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [24144, 30, 50358, 114681, 22549, 5629, 76462, 111222, 54250, 17275, 71887, 153582, 25452,
    13692, 33765, 97350, 78899, 13776, 21945, 31263, 5704, 62760, 17341, 23958, 22570, 49470,
    136423, 5766, 46387, 17235, 50861, 134145, 72005, 19494, 333, 22109, 46426, 61098, 6564,
    80191, 81918, 101407, 81778, 111234, 14351, 103653, 6749, 68701, 177205, 226, 77881, 14103,
    67419, 136095, 19660, 113822, 77920, 6018, 135953, 6937, 31963, 30798, 92325, 56153, 23977,
    53016, 6785, 86159, 97628, 14367, 90113, 171064, 39865, 90896, 39506, 101521, 76753, 97636,
    31922, 18005, 30884, 24348, 97584, 96840, 1104, 19624, 67916, 32812, 97678, 70733, 25230,
    47696, 153598, 79304, 108915, 147898, 76940, 140375, 178534, 76735, 31771, 56296, 70806,
    81191, 61149, 95519, 14660, 122830, 19082, 155565, 8299, 20130, 98045, 20148, 54877, 72462,
    56664, 72481, 124226, 35864, 18145, 32933, 153911, 47011, 148665, 113967, 38936, 22509,
    144443, 39996, 56405, 59906, 135789, 20173, 72434, 7730, 24428, 85661, 113882, 144472, 3054,
    67253, 27451, 20753, 148704, 2638, 26727, 17887, 148735, 148742, 23088, 124799, 15355, 64273,
    136607, 77968, 77477, 137411, 48057, 48073, 22027, 130846, 92417, 96349, 46899, 97747, 47806,
    17842, 49869, 163126, 112033, 95321, 71624, 159021, 165390, 187137, 146081, 2041, 8587, 73758,
    173553, 197950, 92240, 80829, 99148, 40858, 60765, 171106, 68099, 101938, 73557, 79539, 63759,
    42030, 47143, 73623, 87762, 176085, 24833, 17933, 159056, 131159, 3064, 22841, 2568, 8505,
    56856, 141248, 8562, 23078, 64053, 19146, 57374, 71739, 24701, 98757, 15841, 41900, 73464,
    158754, 85174, 119220, 3259, 166128, 79526, 64179, 61291, 49937, 64320, 134521, 20424, 63809,
    24812, 27508, 111901, 27341, 73652, 129975, 199960, 149753, 200516, 93653, 146640, 146660,
    151557, 146686, 79642, 185161, 112705, 165766, 97176, 154061, 127157, 4181, 116737, 176230,
    36973, 127577, 161326, 10914, 90326, 135462, 4351, 52127, 4454, 136884, 136711, 88722, 194609,
    161725, 172510, 99777, 176287, 118412, 83554, 177175, 149381, 138550, 176297, 74633, 80611,
    179720, 99952, 179982, 21256, 200177, 11352, 28715, 104992, 171345, 185445, 112949, 149766,
    180638, 200531, 176373, 28773, 145694, 160621, 123687, 44525, 37598, 176400, 152203, 62612,
    11919, 30547, 176647, 149062, 190909, 122720, 194814, 200551, 165295, 174253, 44671, 184817,
    176492, 48825, 147146, 5238, 44761, 180708, 16619, 28968, 12162, 176524, 96525, 181254,
    117446, 103603, 197559, 103030, 125740, 140469, 170255, 138816, 94496, 75687, 148297, 89413,
    129229, 123895, 176543, 182620, 30602, 94537, 29198, 110278, 129271, 105091, 107954, 16715,
    75815, 79795, 200563, 144819, 138921, 80480, 170390, 199899, 66830, 45271, 120630, 185716,
    192879, 200584, 164370, 108203, 200594, 170433, 200610, 12758, 185782, 162426, 103135, 199473,
    45428, 12810, 135568, 16802, 31200, 125271, 166067, 12867, 79885, 197971, 104472, 54163,
    45525, 12983, 200634, 70515, 181203, 200642, 200671, 199567, 192963, 105114, 45673, 103214,
    13242, 200673, 100953, 200695, 100991, 195350, 200714, 198805, 29614, 62490, 49112, 200729,
    59409, 153060, 154919, 53170, 168942, 188102]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [17080, 52465, 46010, 49213, 5544, 76441, 33734, 5588, 49236, 17308, 19443, 46268, 60689, 17435,
    121247, 62852, 13907, 144095, 125756, 79164, 15516, 1297, 503, 46568, 134847, 14276, 153255,
    95651, 85774, 119052, 18017, 6520, 87108, 55518, 61064, 34613, 26048, 39476, 38883, 135071,
    85849, 787, 25555, 130795, 6823, 34348, 136007, 31860, 70887, 17383, 18824, 47174, 22125,
    154532, 79183, 87007, 90651, 102052, 176698, 20530, 76962, 149974, 136159, 167712, 68811,
    63375, 20028, 122947, 190702, 22649, 78959, 178450, 153784, 2473, 62157, 86068, 145808, 98089,
    81937, 120884, 115296, 188904, 122900, 35854, 177216, 78434, 51721, 57325, 24633, 51401,
    158744, 20846, 175595, 2681, 144750, 157513, 174834, 21675, 129966, 98388, 101971, 77144,
    158782, 8174, 51952, 26961, 82517, 141670, 14123, 97537, 55447, 164687, 62940, 5960, 131201,
    147826, 165210, 73131, 105602, 61999, 20012, 55557, 7401, 40637, 34903, 128457, 178465, 72811,
    15694, 27378, 22984, 23827, 66325, 20813, 128154, 41247, 20350, 150801, 176810, 164906, 2160,
    197930, 145647, 179536, 81706, 63653, 8767, 79489, 137398, 183517, 41591, 2299, 199982,
    165717, 28261, 200745, 200754, 163660, 116757, 58122, 93794, 200431, 99830, 52945, 173860,
    114733, 104934, 80915, 118473, 133141, 182391, 129056, 200769, 133218, 197757, 105040, 182475,
    200796, 118562, 170125, 147281, 139748, 52266, 176947, 86473, 104356, 86976, 113464, 167576,
    113508, 140627, 113528, 23332, 120659, 160919, 38396, 79866, 160944, 76149, 76245, 127705,
    199650, 65845]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31247, 13773, 98, 183773, 49183, 21534, 101201, 71919, 349, 278, 135010, 153160, 250, 17344,
    62776, 50309, 19774, 18693, 21605, 13829, 87230, 92132, 408, 200000, 72021, 140713, 61360,
    50899, 84967, 49422, 61224, 120872, 25581, 55731, 39035, 50974, 68518, 46295, 63092, 130932,
    51173, 1030, 79127, 144840, 101252, 139310, 77214, 34855, 52619, 178517, 63068, 199816,
    105922, 135028, 134241, 31273, 150046, 33526, 55467, 23566, 6237, 78925, 73108, 129987,
    102217, 159603, 59802, 20332, 155791, 186712, 176067, 85139, 162614, 66429, 79402, 41222,
    102270, 73416, 56926, 59830, 57216, 155717, 36576, 140833, 184875, 52578, 146637, 10725,
    157837, 179334, 4370, 195191, 4558, 102933, 199321, 44136, 74748, 199337, 102965, 148423,
    44958, 129298, 200803, 38430, 189456, 76324, 180999]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [98, 49183, 5691, 24173, 349, 278, 135020, 17345, 59564, 52504, 50903, 144164, 25891, 92132,
    136954, 31589, 19774, 65937, 49422, 21605, 84967, 65917, 52548, 140703, 140713, 61360, 34521,
    18959, 29764, 55731, 23566, 144840, 139310, 136437, 188866, 150195, 87230, 134241, 25542,
    46295, 63092, 51173, 29868, 34529, 1031, 61200, 79127, 148447, 34251, 78925, 34855, 52619,
    178517, 180193, 63068, 27421, 52673, 9287, 135100, 36576, 73919, 76504, 34353, 5845, 22044,
    6237, 87238, 14640, 73108, 147873, 51286, 150440, 129987, 154349, 50578, 150466, 148377,
    136160, 40268, 179371, 26686, 34990, 63357, 47460, 155791, 51772, 162614, 32720, 114712,
    155717, 73063, 79043, 53632, 146637, 180557, 179334, 160190, 74309, 88708, 74529, 164982,
    154790, 107273, 199337, 177093, 194110, 102965, 44958, 190416, 192881, 200437, 184418, 180999]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13521, 134828, 98, 183773, 50294, 49183, 85627, 135020, 62776, 33254, 144164, 21534, 50899,
    17344, 68518, 31589, 51146, 84963, 65917, 97652, 53303, 52504, 136954, 135028, 76504, 80679,
    150071, 97376, 139310, 52548, 34251, 120872, 9287, 25542, 39035, 72196, 91217, 130932, 34521,
    55467, 148447, 6237, 188866, 73108, 147873, 168918, 50578, 145872, 77996, 136160, 34990,
    85139, 140805, 27201, 73416, 99102, 101621, 118247, 200820, 114712, 198993, 195191, 75283,
    179230]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [134828, 13554, 50294, 55394, 183773, 13773, 33962, 21534, 153160, 135010, 62776, 101201, 24173,
    76474, 13829, 130867, 17344, 21605, 68518, 52548, 46661, 97652, 136954, 25581, 84967, 135028,
    46295, 139310, 188866, 97489, 120872, 53303, 29908, 52508, 144164, 31273, 150029, 130932,
    1199, 148447, 55492, 77214, 34990, 66429, 30962, 270, 134277, 976, 34521, 38949, 22044,
    111447, 144838, 143695, 7604, 77996, 7121, 159603, 66312, 59802, 61946, 56866, 85139, 32720,
    99102, 91217, 105922, 101621, 82436, 126198, 146637, 88517, 10725, 198993, 195191, 163847,
    186341, 129298, 84534, 178058, 108236, 179230, 189456]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13521, 17080, 49213, 52465, 46010, 98, 85627, 76441, 38806, 49236, 52504, 24173, 110171, 31508,
    50899, 17435, 84963, 121247, 144164, 33254, 31589, 62852, 13907, 125756, 136954, 71954, 72021,
    95650, 503, 65917, 52548, 134847, 15516, 49422, 188866, 34251, 25542, 38883, 134791, 30802,
    79123, 162254, 139310, 158016, 55518, 25555, 25901, 34521, 150071, 18959, 26048, 87238, 76504,
    34529, 5845, 6237, 17775, 87230, 24120, 76962, 149974, 63357, 38834, 55805, 55467, 164687,
    1031, 34348, 47174, 22125, 136007, 79183, 148447, 170727, 143634, 14640, 150440, 153784,
    113861, 46850, 62157, 50578, 150466, 148377, 34903, 194324, 20623, 181701, 179371, 26686,
    34990, 70889, 175594, 2681, 129966, 8066, 197930, 127422, 9287, 22890, 118247, 77144, 36576,
    2299, 81810, 14123, 51029, 134277, 29868, 61200, 38993, 22044, 1210, 154532, 54095, 90651,
    77186, 147826, 73108, 147873, 165676, 105602, 167937, 168918, 143696, 54862, 20012, 7401,
    40637, 149893, 136160, 40268, 178465, 15694, 9225, 164871, 144750, 51772, 41222, 41247, 30240,
    86769, 179536, 135100, 105541, 47108, 59838, 98388, 114712, 32221, 166700, 8174, 73049, 40901,
    73063, 21007, 85210, 82517, 163683, 10847, 88708, 118349, 160329, 117094, 91980, 74570,
    173860, 164982, 114723, 60290, 118473, 28743, 129056, 75283, 181551, 12105, 198073, 147266,
    200219, 183676, 200437, 76245, 105138, 70683, 184418]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [49183, 5544, 161522, 92132, 101339, 5691, 5588, 22088, 13706, 17308, 29764, 55731, 18861,
    85774, 349, 17345, 61062, 14276, 67762, 150195, 52619, 17361, 134241, 17383, 52673, 122947,
    85679, 50870, 34353, 130795, 30099, 18824, 95272, 165210, 73131, 61999, 163050, 77226, 157513,
    162614, 20346, 21675, 176810, 158782, 79043, 93794, 198930, 104942, 179743, 154790, 182475,
    192820, 200835]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [161522, 60423, 17249, 92132, 5691, 21534, 29843, 101339, 31582, 17308, 29779, 150028, 50340,
    13706, 134241, 29764, 55731, 18861, 71998, 46530, 1152, 22619, 61062, 17383, 72196, 101315,
    150195, 80691, 145872, 52673, 159617, 85679, 50870, 17361, 130795, 31335, 25594, 30099, 67762,
    39359, 23791, 165210, 49565, 54733, 163050, 34868, 77226, 157513, 166080, 122947, 20350,
    77088, 95838, 32550, 52693, 174531, 198930, 104942, 179743, 182474, 200835]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [161522, 60423, 17249, 92132, 5691, 5544, 29843, 21534, 101339, 31582, 25244, 150028, 13706,
    29764, 18861, 39035, 71998, 135020, 14276, 1152, 188765, 80691, 120872, 52619, 72196, 97376,
    85848, 35066, 145872, 52673, 17361, 61062, 34629, 67762, 23791, 35725, 42103, 40515, 34868,
    161820, 27201, 2798, 77088, 163160, 85679, 51908, 32550, 24788, 8226, 198930, 75733, 200835]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [134828, 5544, 60423, 5588, 21534, 17308, 188765, 135020, 1166, 97376, 85774, 120872, 80679,
    14276, 39660, 61062, 17383, 39035, 171079, 52673, 91217, 17942, 6823, 22649, 72196, 165210,
    61999, 35783, 145872, 157513, 20350, 27201, 2798, 145647, 200820, 87820, 98863, 87725, 32550,
    93794, 198930, 200769, 139748]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13521, 134828, 49213, 17080, 46011, 52465, 60423, 183773, 5544, 135020, 85627, 49236, 84963,
    33254, 144164, 31589, 38806, 52504, 50803, 21534, 145731, 150029, 25244, 25878, 136954,
    188765, 34251, 24173, 71954, 125746, 79164, 17942, 61062, 39660, 130867, 120872, 134847,
    25555, 25901, 14276, 1166, 39035, 52548, 87238, 76504, 25542, 79123, 6237, 65917, 80679,
    150071, 139310, 85848, 54095, 149974, 77088, 9287, 38834, 150190, 17383, 181701, 34990,
    175594, 41222, 8066, 197930, 127422, 91217, 145647, 60090, 32550, 81810, 51029, 134277, 980,
    34521, 54803, 34348, 34556, 137023, 22044, 5960, 50957, 154532, 136007, 148447, 188866, 90651,
    147873, 125472, 135282, 40515, 50578, 196647, 7401, 40204, 145872, 136159, 20623, 122676,
    7121, 70889, 98721, 121359, 51772, 131772, 26782, 166080, 64043, 53408, 73416, 161209, 2798,
    99102, 85082, 8767, 20951, 51908, 200820, 105563, 98388, 57217, 114712, 115742, 200754,
    200853, 163683, 197418, 198930, 132890, 117094, 75283, 107623, 110422, 12105, 147251, 147280,
    147354, 139748, 197833]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [5588, 33962, 135028, 6416, 68518, 34529, 13907, 46511, 33427, 70827, 150440, 131791, 129966,
    6823, 102024, 62157, 34903, 56866, 2681, 179536, 163160, 87725, 93794, 195191, 118349, 200869,
    200769]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [17249, 103306, 29843, 50899, 71979, 95650, 55781, 34529, 6424, 46509, 22153, 49422, 13906,
    34629, 62157, 129966, 22890, 134791, 150440, 42103, 34903, 8602, 92721, 161878, 163160, 59838,
    28391, 118349]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [33747, 134782, 17251, 5588, 135028, 71979, 55781, 134250, 95650, 34529, 149159, 6416, 157463,
    46509, 33962, 13906, 22153, 39792, 62157, 97780, 70827, 102024, 91534, 77252, 104682, 68962,
    56866, 119698, 161878, 22890, 195191, 4532, 118349, 146908, 200869, 146953, 103045, 109953]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [49165, 33747, 5588, 134782, 33962, 22294, 55781, 71979, 135028, 62776, 134250, 24274, 157463,
    34383, 46509, 22153, 39792, 72154, 50294, 68518, 70827, 97503, 20579, 77252, 56866, 119698,
    87725, 15424, 195191, 146908, 146953, 109953]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [134828, 17080, 55394, 17162, 50294, 5544, 13773, 21534, 60689, 24173, 33962, 17344, 145731,
    135020, 5588, 153176, 33828, 150029, 68518, 46268, 84963, 61062, 110612, 25581, 135028,
    183773, 62776, 52508, 79164, 34251, 33427, 65937, 52548, 29802, 144095, 141670, 55492, 125756,
    95651, 130867, 39476, 144164, 130932, 46661, 39660, 97652, 136954, 14276, 18017, 46511,
    188866, 97477, 72154, 80706, 53303, 55979, 15516, 14506, 80679, 34383, 153255, 19598, 39035,
    147873, 149974, 29908, 15386, 14483, 150190, 34426, 134277, 31791, 46448, 1199, 62940, 38993,
    22044, 5960, 144838, 7640, 176735, 110334, 136159, 31860, 122676, 122900, 7121, 34990, 15694,
    127737, 57325, 68545, 175595, 85139, 42132, 64016, 77088, 82436, 101912, 98388, 15424, 68779,
    81810, 14123, 976, 17463, 76739, 54365, 137023, 54065, 72196, 78959, 90651, 77186, 19060,
    7604, 97972, 81210, 50578, 121618, 20579, 77996, 128457, 115300, 148015, 52656, 26686, 27378,
    66312, 68003, 32121, 24633, 61946, 126008, 63939, 149552, 199816, 56866, 36117, 158422,
    131791, 32720, 99102, 145647, 197147, 164732, 118127, 118247, 79489, 20951, 51908, 105567,
    137344, 69343, 98363, 98382, 101639, 146633, 88517, 28261, 10725, 167078, 197418, 200889,
    93794, 198993, 195191, 163847, 75283, 197757, 89216, 107688, 107711, 170125, 186341, 139748,
    141423, 187994, 129298, 140627, 200899, 141452, 200926, 179230, 78808, 68461, 59382]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [45995, 46010, 13554, 25555, 140016, 136079, 5736, 17308, 126911, 34348, 134847, 31273, 130794,
    22633, 34613, 87007, 86068, 101935, 270, 50381, 1030, 136007, 39223, 143695, 26181, 77214,
    168918, 34903, 149893, 15081, 159603, 59802, 141879, 127422, 179536, 47950, 105922, 126198,
    123388, 177882, 86473, 84534, 170500, 110583]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13521, 49213, 46011, 13554, 85627, 52465, 60423, 33254, 31589, 25878, 49236, 17308, 134847,
    25542, 65917, 13907, 136007, 139310, 68755, 181701, 9287, 76504, 34521, 47174, 148447, 6237,
    153784, 168918, 34903, 136160, 20623, 64043, 179536, 57217, 10707, 114723, 29125]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13521, 49213, 46011, 85627, 33747, 134250, 33254, 22294, 134782, 38869, 49236, 76504, 31589,
    80195, 50838, 5736, 25542, 136563, 25878, 34170, 24274, 39792, 9287, 17202, 136079, 134847,
    50381, 39019, 136007, 148447, 22633, 39854, 168918, 149893, 20623, 70889, 64043, 53408,
    119698, 127422, 105922, 55027, 57217, 146908, 110422, 147354, 29125]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [45995, 13521, 136490, 46011, 134250, 13554, 33747, 134782, 126911, 6438, 145756, 140016,
    136079, 5736, 13814, 17308, 39792, 87007, 86068, 118206, 101935, 60090, 270, 1174, 1265,
    122628, 127422, 47950, 105922, 57191, 55027, 57217, 177882, 170500]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [45995, 134828, 17190, 50294, 114683, 110612, 17308, 71890, 17344, 130743, 14062, 19494, 90048,
    25581, 13692, 33765, 32602, 33399, 76474, 141670, 86532, 68518, 23956, 50857, 60689, 29802,
    13665, 55438, 19531, 76441, 101201, 29842, 135028, 31273, 49453, 147863, 135055, 140326,
    131101, 177205, 72332, 81890, 14293, 196628, 19848, 150228, 95238, 6566, 53209, 144920, 79164,
    141189, 147799, 39223, 166421, 39669, 53303, 25674, 50392, 135953, 173972, 130932, 76890,
    158180, 110205, 39035, 39182, 141680, 52513, 29899, 30884, 87007, 32812, 34442, 153255, 46295,
    1199, 5960, 39150, 18017, 14123, 953, 54365, 22027, 55467, 47696, 1030, 71707, 30118, 25230,
    17534, 55447, 35735, 31364, 90502, 40985, 72547, 41028, 166529, 136159, 177216, 98236, 35307,
    137594, 67070, 73225, 112215, 158413, 49869, 92859, 20813, 150756, 8532, 141248, 2127, 128483,
    81706, 98308, 101996, 33299, 62057, 2359, 26139, 178450, 7604, 111582, 46817, 15605, 92432,
    171963, 79186, 131241, 2473, 140383, 86068, 7383, 81928, 85661, 20579, 77996, 115300, 188904,
    171976, 7121, 72816, 122265, 35372, 200939, 114154, 96640, 109208, 159470, 82200, 46713,
    40728, 118777, 127737, 60744, 159603, 68013, 68030, 59802, 165403, 56829, 3157, 157527, 8108,
    47942, 105922, 141295, 3218, 73021, 40858, 15859, 134328, 14965, 125797, 87439, 87310, 54696,
    39908, 92618, 68716, 47721, 7229, 7251, 98624, 98654, 26201, 177285, 34881, 135843, 166722,
    35862, 72811, 15694, 70789, 70806, 27075, 112192, 139374, 78414, 146048, 47449, 3054, 41743,
    181360, 23827, 41144, 40739, 82278, 25329, 199816, 9268, 98757, 30319, 124799, 72993, 64148,
    79489, 51908, 79526, 68103, 139408, 155074, 63733, 177301, 22755, 108991, 115590, 115566,
    2383, 177254, 77214, 92449, 56262, 76962, 81937, 23655, 20599, 161140, 78223, 60732, 186013,
    145647, 63677, 64134, 64179, 15396, 48013, 69350, 15428, 69399, 82616, 150930, 82671, 200945,
    177338, 200968, 169154, 145705, 197191, 137682, 125106, 42403, 69676, 161249, 57616, 199118,
    200978, 3433, 27661, 82869, 106226, 200992, 27835, 42682, 106316, 172199, 126365, 163373,
    116328, 201014, 54277, 198570, 200047, 80392, 177546, 201032, 177561, 184513, 179574, 201055,
    16271, 187737, 114997, 172379, 10617, 149736, 83202, 201068, 78520, 125514, 151505, 199982,
    119361, 179608, 28096, 28128, 123388, 146686, 177600, 79642, 43524, 177622, 4092, 166201,
    28263, 93794, 74322, 86900, 4454, 195191, 180167, 88722, 4466, 139541, 93879, 145237, 141305,
    135476, 93905, 127215, 146819, 43891, 88860, 177651, 88868, 177711, 148568, 94024, 138572,
    48559, 88901, 141377, 178225, 123538, 160475, 196088, 96184, 112990, 94217, 89092, 155153,
    187860, 156631, 118511, 163945, 198011, 123654, 83844, 157916, 201077, 161748, 89129, 179793,
    24870, 177782, 107517, 141110, 92097, 140537, 159322, 147119, 148847, 201101, 77701, 141402,
    107680, 44761, 179879, 170125, 84147, 117446, 177859, 147281, 170205, 125740, 177907, 176947,
    75687, 38205, 156911, 140564, 173274, 177957, 75987, 177977, 201106, 149397, 177996, 143276,
    120620, 113464, 114563, 60839, 178025, 135560, 178042, 125233, 129298, 140627, 201133, 178058,
    178074, 170824, 12769, 21499, 70491, 76211, 118945, 84746, 164552, 178080, 170500, 199569,
    84773, 201150, 103214, 199585, 108533, 201156, 201179, 115226, 101038, 201198, 117969, 201201]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [16, 5580, 18693, 46010, 13554, 140016, 144095, 21605, 144164, 150029, 29812, 25494, 46225,
    13814, 61064, 94634, 270, 153160, 21945, 134836, 29739, 13847, 18761, 52508, 67806, 13773,
    72004, 33734, 79986, 49236, 25629, 95448, 193042, 125780, 80506, 97489, 6749, 97636, 34393,
    408, 144137, 22005, 199050, 63092, 18005, 144156, 46769, 51173, 76842, 66024, 1287, 1297,
    6237, 122793, 67423, 73291, 126036, 81814, 51013, 5990, 38883, 6823, 24238, 63008, 112135,
    31771, 72641, 56317, 103423, 90166, 143751, 141879, 20332, 145922, 56856, 176067, 197950,
    150826, 26857, 82436, 82566, 66526, 61291, 56926, 78119, 130795, 134277, 31932, 19715, 31087,
    1103, 38936, 34348, 22125, 526, 92227, 92512, 145804, 135212, 62092, 66101, 1701, 199074,
    51286, 33454, 26181, 137254, 97972, 131313, 27005, 34855, 98045, 131368, 150466, 35793, 67861,
    137098, 167959, 122991, 7489, 122878, 81984, 80028, 66316, 49608, 24633, 115977, 77090, 80338,
    40781, 190702, 101621, 171157, 131576, 15910, 101935, 155685, 137557, 69599, 177377, 201223,
    96475, 199100, 142192, 200016, 64812, 128621, 104130, 140681, 194653, 201236, 83552, 112837,
    114733, 80466, 199387, 19289, 117331, 147212, 179077, 187994, 198464, 179174, 84534, 201249,
    129336, 31441, 121164, 117823, 127688, 104600]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [61761, 49213, 55392, 23519, 49165, 46029, 205, 60855, 23805, 61, 351, 55731, 34116, 5659,
    139295, 134241, 39820, 130734, 46268, 39053, 59577, 17463, 67676, 54055, 53044, 54877, 18099,
    72723, 153891, 7853, 34991, 41128, 153849, 87705, 198052, 60232, 179104, 201268, 200579,
    199905]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [61761, 49213, 55392, 17235, 205, 62776, 5659, 46387, 39476, 134241, 55731, 34116, 23805, 5588,
    46268, 54055, 92248, 32518, 59577, 14276, 51186, 67676, 55937, 53044, 126941, 63168, 54877,
    40637, 7853, 73155, 34991, 41128, 137497, 47473, 178496, 105567, 137355, 98320, 201282, 60232,
    179104, 201268, 200579, 164370, 199905, 170815, 200123]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [24144, 5544, 17235, 97350, 21534, 39476, 78899, 125468, 62776, 24184, 17202, 72268, 171064,
    5588, 351, 136079, 97584, 29980, 137497, 34383, 17463, 38949, 22649, 46304, 72723, 166573,
    41129, 95468, 51401, 106028, 131286, 57189, 69343, 98361, 60090, 19037, 40870, 11230, 11861,
    149928, 201304, 200123, 32420]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [24144, 23519, 49165, 61, 5544, 97350, 130526, 130734, 24184, 60855, 78899, 54197, 84984,
    101368, 122628, 136079, 39820, 80236, 17202, 96934, 17463, 171055, 137497, 26899, 5588, 46220,
    351, 34383, 39053, 34529, 38949, 46304, 18099, 72723, 41129, 2588, 14892, 57189, 69343,
    171212, 19037, 142691, 132989, 11861, 179104, 201268, 130414, 200579, 201304, 32420]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [16, 24144, 49213, 18693, 5544, 46010, 17080, 21534, 21605, 33734, 17235, 62776, 13773, 144095,
    5588, 22549, 153160, 21945, 46268, 62760, 61064, 54242, 25189, 17341, 55492, 80191, 39476,
    24184, 270, 6018, 72268, 6937, 787, 13814, 1297, 6749, 97636, 153598, 19624, 39506, 78119,
    150046, 14276, 97584, 1575, 22649, 6237, 26181, 176698, 40637, 34903, 24428, 31771, 90166,
    20332, 137497, 56856, 176067, 175615, 47896, 190702, 92240, 73034, 105567, 98388, 130795,
    67916, 31932, 38936, 22125, 18005, 165210, 95519, 7640, 122830, 8299, 96349, 76940, 46930,
    54877, 68811, 103423, 66316, 57325, 24633, 51401, 115977, 197950, 101621, 56926, 137388,
    101971, 60655, 146637, 93661, 3985, 148536, 201323, 99830, 141327, 192694, 52945, 173862,
    74633, 178938, 114733, 37598, 201330, 52266, 70302, 164370, 201304, 170815, 124056, 117823]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [55392, 13554, 140016, 13847, 80208, 50340, 49236, 29812, 52508, 134241, 55731, 408, 97489,
    162161, 87273, 122793, 349, 79183, 22921, 126038, 150029, 63092, 51173, 134277, 66024, 80506,
    24236, 1701, 137254, 153784, 97972, 155507, 136590, 166516, 34855, 168398, 73291, 143751,
    145922, 60073, 82436, 137355, 98878, 8836, 155685, 102491, 57216, 68601, 112837, 83580,
    199391, 179077, 187994, 84534, 192903]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [55392, 25555, 22109, 80208, 77920, 72005, 278, 111222, 50340, 34613, 52465, 71887, 52508,
    55731, 408, 6424, 134241, 171064, 17275, 13777, 349, 22921, 2604, 51173, 34348, 66025, 70733,
    23566, 76753, 92417, 34855, 52619, 31860, 193193, 168398, 69156, 1976, 2160, 59830, 98878,
    8836, 146019, 57216, 68601, 149753, 80611, 199391, 58830, 179077, 199899, 201357]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [5580, 55392, 13554, 140016, 122793, 111222, 5704, 349, 71887, 49236, 52508, 97489, 144164,
    50358, 17275, 171064, 127422, 150029, 34383, 134277, 38949, 66025, 70733, 61149, 76753, 79183,
    137254, 153784, 22921, 7401, 128457, 31860, 143751, 165390, 99094, 91217, 82436, 57189, 69343,
    80611, 170255, 187994, 84534]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [5580, 13554, 140016, 29812, 122793, 349, 22005, 71887, 49236, 52508, 97489, 6695, 136079,
    144164, 87116, 50358, 1287, 171064, 150029, 34383, 134277, 70779, 17463, 38949, 34348, 66024,
    70733, 46304, 76753, 80506, 137254, 34855, 31860, 137098, 95468, 143751, 145922, 126036,
    82436, 57189, 69343, 98363, 60090, 68601, 112839, 199391, 187994, 201357, 198464, 84534]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30, 24144, 5580, 5544, 13554, 17080, 17162, 21534, 5588, 22549, 62776, 54250, 17235, 5736,
    150029, 78899, 140016, 144164, 90625, 52508, 71887, 61062, 19568, 62760, 136954, 21945, 5704,
    13814, 113822, 136079, 24173, 97350, 270, 13773, 39476, 122628, 134782, 144095, 80191, 122793,
    6695, 50358, 46268, 171064, 126911, 5845, 76753, 6438, 153582, 81191, 34383, 137023, 66024,
    95519, 141879, 137497, 56858, 127422, 98363, 60090, 98388, 55027, 130794, 134277, 31932,
    70779, 17463, 38949, 22649, 70733, 61149, 26181, 137254, 56405, 51570, 35758, 30155, 76940,
    54877, 55557, 131392, 149974, 31860, 137098, 148015, 52656, 179371, 85052, 113882, 81984,
    66312, 71624, 143751, 68545, 24633, 51401, 126038, 106028, 82436, 105567, 61291, 57189, 69343,
    98382, 101935, 40870, 137559, 142668, 172510, 194653, 141313, 91423, 37598, 147013, 184817,
    194913, 192065, 187994, 66830, 198464, 84534, 201304, 173937, 78808, 200673]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [136490, 46010, 351, 22005, 25189, 61018, 29812, 1297, 46304, 6937, 150381, 190702, 73818,
    33734, 24348, 22125, 1287, 122676, 20332, 31122, 66526, 56926, 101971, 146934, 112839, 201330,
    59203]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [55394, 46010, 22570, 153160, 25189, 61018, 97636, 17275, 33734, 25452, 1297, 190702, 92240,
    17341, 68701, 153598, 131337, 81210, 128457, 122676, 137344, 66526, 101971, 163847, 80611,
    107711, 164370, 68461]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [55394, 25400, 136490, 22570, 97337, 97477, 25936, 39792, 153176, 17341, 24348, 118206, 114712,
    134250, 68701, 108915, 131337, 72708, 122676, 201373, 31122, 118125, 137344, 114281, 136607,
    107711, 91543, 68461]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [136490, 97337, 60855, 77920, 17202, 61018, 33828, 29812, 1297, 25936, 46368, 46304, 39792,
    87793, 118206, 114712, 33734, 68701, 1287, 122676, 140409, 31122, 190702, 118125, 137344,
    66526, 56926, 171212, 101971, 112839, 107711, 91543]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [24144, 5580, 23519, 136490, 13554, 5544, 61018, 140016, 65891, 55714, 5588, 150029, 90625,
    52508, 78899, 97350, 134782, 62776, 18761, 38816, 61062, 33705, 13773, 50358, 17202, 154599,
    5736, 33920, 19568, 60855, 126868, 29812, 13814, 62760, 153188, 21945, 136079, 270, 162233,
    122628, 46370, 90801, 143618, 39476, 56053, 61930, 80506, 171064, 125780, 76462, 72004, 19955,
    97489, 46264, 195209, 110309, 150099, 111248, 33734, 351, 144164, 122793, 6438, 17515, 134836,
    126911, 34383, 97636, 976, 46304, 1287, 39707, 35793, 97584, 1103, 5837, 38949, 66024, 1297,
    137001, 56437, 131368, 72723, 9503, 72612, 31771, 137098, 29980, 27046, 99014, 41083, 111970,
    128114, 66316, 71624, 141879, 20332, 137497, 66526, 98361, 118206, 60090, 134277, 51186,
    105204, 46452, 31932, 70779, 17463, 137023, 22125, 33454, 7640, 137254, 1715, 131313, 2405,
    27005, 72434, 26212, 166573, 150381, 85052, 34997, 81984, 35903, 41673, 15713, 144494, 77965,
    40716, 137301, 159473, 131692, 72911, 105863, 131418, 67468, 90166, 114867, 143751, 2588,
    145922, 126036, 175615, 105730, 106028, 131286, 82436, 105567, 82566, 131576, 15910, 14892,
    57189, 69343, 56926, 64248, 101935, 171212, 19037, 137557, 194573, 88743, 194653, 175086,
    112839, 121086, 189543, 37374, 78577, 194787, 11861, 59099, 70235, 60370, 38296, 187994,
    198464, 59203, 84534, 201304, 12758, 200123, 173937, 117823, 13117]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30, 61, 49165, 21605, 130526, 46010, 97337, 144095, 46225, 25494, 71955, 72300, 34348, 34393,
    101368, 171055, 98174, 39053, 193042, 26181, 67861, 190702, 61291, 179077, 130414]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [30, 17162, 21605, 46010, 130526, 49236, 33747, 144095, 199050, 171055, 21534, 25494, 34348,
    80191, 101368, 103423, 190702, 62897, 22649, 61149, 26181, 51570, 54877, 67861, 148015, 27378,
    68545, 61291, 140681]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [30, 17080, 17162, 38766, 24173, 130526, 17097, 22549, 97337, 5845, 136954, 144095, 113751,
    21534, 33747, 5704, 80191, 153582, 155405, 22649, 61149, 39820, 51570, 81210, 76940, 31860,
    148015, 122676, 27378, 68545, 61291, 29520]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [61, 49165, 17162, 33747, 130526, 39267, 97337, 17097, 21534, 136954, 130951, 113751, 25494,
    71955, 31047, 39053, 38883, 34496, 39820, 24247, 51571, 144101, 150546, 36377, 144968, 90155,
    9064, 61291, 177079, 44926, 23352, 157048, 29520]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo1.R02.PosY
