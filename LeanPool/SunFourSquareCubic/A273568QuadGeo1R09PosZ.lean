/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R09Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R09.PosZ
/-- Packed bitset 0 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask0 : Nat := sunMask% [
  "ff91ffffbffffff1fdffd9f9fffffbff91fdff9df9g14/91ffff99fdff99f9ffd7fdffbff9fff1f9ff91f9",
  "ffffffffdffd9ffb959fff3fdff7f7ffffff9ff7139ff3fd9ff331ffffffbffb339ff3119ff355dff79fff",
  "f777dff391fff755fff7ddffffffdfff559f11ff9f1fff9f11f1ff11f99ff1f39f91ff9f99f9ffffffbf3b",
  "f39f11f1ffffffdf19f1ff55ffdf31f1fff9f3bf53f1ffffffdfdffd9f51959f1f5f9f91f1ff1199ffffff",
  "bf11f59f1151ffffffbf3b379f111f9f1155ff999bff57f1df3115ff9111bf9999g12/df11b59f1fffff11",
  "f1ff33bb9fff139f9ff5g12/bf3b339f351fffffffdf11f1ff5511dfb999ff9111ff5199ffffffdf5f57ff",
  "55ddffdf5fffffffff7g11/75f5ffd555ffffffff7f77ff5555ff5f5fff57d5ffffffff775fffd555ff77f",
  "7ffffffff5fdfbffbb7ffff3ffffbf3ffffbfffff77bffbf7g12/bffb33fffffffffb77g10/33fffb33fff",
  "b37bffbf3g12/df55df9f1f1fbf19ffff99d9bff1139f91g14/bf3b33ffffffdf5557df1f91ff5515ff331",
  "1ffd555bf1199ffffffdf5f55g108/9f35959f3f1f9f71f1ff31999ff3f39f31f59f311bffffffbffb339f",
  "31119f3155df31f3fff531df3313ffb111bf3195ffffffdfff759ff3959fff1fbff3f1fff3999ff3139ff3",
  "f59ff351fffffffffbbf9ff3119ff355dff3dffff7f1dff3f1ffff51bff3d1ffffffdfff5f9f11959f1f1f",
  "9f11f1fff1d9fff113bf99fd9f9999ffffffbf3b37ffffff9f1155df5191ff5511ff7333ff9515bf999dff",
  "ffffff5f55ff1197ff5f5fff11f1ff119ffff1f3ff11f5ff1119ffffffff3b33ff1111ff3155ff55d5fff5",
  "19ffbf99ff91f1ff3fb7ffffffff5ff5ff9595df3f9fdf11f5ff119fdff99fdf13fddf193fffffffff3b37",
  "df1fd5df1f55dff1d5ff5515df3115ff9f95ff1195ffffffff5f55ff1ff5ff1f1fff1ff1ff1f9dffff9bff",
  "ffffff3f1fffffffff3f3fff1f11ff1f5dff5fd5ff5f53ff3ff9ff9f11ff3fb3g10/559f9f9ddf7f5f9f1f",
  "ffffff9dfffff79f1ff79f1f17ffffffbf3f37df5f55ff1ff5df3f95ffffffff3f95ffffffbf1f95ffffff",
  "df5f5g109/df31bfdf7f5fdf37f1ff3199dff153df31f5ff3511ffffffff7ff7dff111fff9fddfb191ff7f",
  "15df31g10/3393ffffffdfffddff77ffbf3f3ffff7fffff7ffbff33fbf33g14/bf7fffbffbbfbf337fff33",
  "bfffffffff73g10/33bfffffffff7f7f9f11959f1f1fffffffff11999fff139f19f59fbd99g12/df55559f",
  "1155df31dfff5515dfb999ffb111bf19d1ffffffdf5fd5"]

/-- Packed bitset 1 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask1 : Nat := sunMask% [
  "fff9g17/bg35/dffffbbg47/bddg22/dbdffffdfffbg19/dbffbdg13/dffffdg11/dg15/dg23/9ffdg38/b",
  "fffffdffdffffdg11/dg72/dg50/dfdg18/dfffdg46/ddfdffffdg11/dffffffdfffdg36/dg23/dg22/dg2",
  "3/dg64/bg31/bg231/ddg25/dffdg23/dffdfbg48/bfdg15/bfffffbffdffffdfffbg29/bfffffffddffff",
  "dg11/dffffffdffffffffddg22/ddffffdg26/9fbfdg10/ddg34/9g16/bffffffbfffffffdg21/dg17/ddd",
  "ffffdg24/dg113/dg14/bg38/dg17/bfffff9g29/dg56/bfffffbg13/ddg11/dg10/dg112/9g20/dfffdbf",
  "ffdfdfffffbg17/dg11/bg23/bffffffdfffddg62/bbg152/"]

/-- Packed bitset 2 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask2 : Nat := sunMask% [
  "fff9g17/bg35/dffffbg48/bg24/dg10/bg20/bg50/dg23/dffdg47/dg140/dg20/dfffdg73/dfffdg436/",
  "dg26/dffdg23/dffdfbg48/bg17/bfffffbg11/bg38/dg32/dg23/dfffffdg26/9fbg48/9g16/bffffffbg",
  "29/dg24/dg309/bg37/dg112/bg20/dfffdg73/dfffdg63/bg153/"]

/-- Packed bitset 3 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask3 : Nat := sunMask% [
  "fffbg17/bg89/bg24/dbdffffdfffbg38/dffffdg51/bffdg47/dffffdg137/dg18/dfffdg73/dfffdg437",
  "/dg25/dg80/bfdg15/bfffffbffdffffdfffbg38/dffffdg18/dfffffffffdg23/dg82/bg23/bfffffffdg",
  "46/dg24/dg113/dg71/bg35/dg62/bg13/ddg22/dg112/bg20/dfffdffffffdg66/dfffddg216/"]

/-- Packed bitset 4 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask4 : Nat := sunMask% [
  "fffbg17/bg40/bg231/dg161/dfffdg49/dg23/dfffdg83/dg23/dg355/dg80/bg17/bfffffbg140/9fbg4",
  "8/bg23/bg364/bg37/dg133/dfffdg73/dfffdg63/bg153/"]

/-- Packed bitset 5 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask5 : Nat := sunMask% [
  "fffbg17/bg40/bbg230/dg16/dg125/dg18/dfffdg47/dfdg16/dffffffdfffdg172/bg31/bg258/dg80/b",
  "fdg15/bfffffbfffffffdg33/bg25/dg16/dg23/dg31/bfbfdg11/dg34/bg23/bfffffffdg46/dg24/dg11",
  "3/dg71/bg35/dg56/bfffffbg26/dg10/dg112/bg20/dfffdbfffffdfffffbg29/bg23/bffffffdfffddg6",
  "2/bbg152/"]

/-- Packed bitset 6 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask6 : Nat := sunMask% [
  "fff9g17/bfbfffffbg11/bg21/dg19/9g27/bddg18/dfff9bdffffdfffbbg37/dffff9ffffdffffffdg14/",
  "bdg23/9ffffffff9ff9g38/dff9g29/9bg15/bbbg10/dff9g45/bffffbbfffbg20/dg18/dfffdg66/dffff",
  "ffdfffdg190/bbbfffbbffffffbg231/d9g16/bbfffffffdffdfffff99g35/bfdffb9ffffb9g22/bfdg15/",
  "bfbfffbfbdffffdbffbfbg27/bfffffffbdffffdg11/9g14/bfbg23/bg11/bbg35/bffffffffbfbfffbg18",
  "/9g17/bfffffbfffffffdfff99g35/bfffff9dffffffffbg14/dffbf9g22/b9g10/bbg28/bffffffbffffb",
  "9fffbfdfffbg17/bffdg71/bfffff9g23/dffbf9dg16/bg45/bg13/9dffffffffbffdg122/b9bg15/bfbfd",
  "ff9dbdffffdfffdf9g27/bfbg20/bffbffffffdfffdg29/bg52/bg10/bg18/bg25/bffffffbffffbg26/bb",
  "g11/bfbffbbffffbffbg12/"]

/-- Packed bitset 7 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask7 : Nat := sunMask% [
  "fffbg17/bg110/dfffdfdffffdg42/dffffdffffdffffffdg48/dg41/dffbg30/bg31/dg76/dg18/dfffdg",
  "66/dffffffdfffdg437/9g16/bffffffffdffffffffbg36/bfdffb9fffffdg22/bfdg24/dffffdfffbg29/",
  "bffffffffdffffdg11/dg16/bg72/bg33/bg31/dfffbdg41/dg29/bg216/dg16/bg45/bg13/9dg11/dg123",
  "/bbg19/dfffdg40/bg32/dfffdg82/bg134/"]

/-- Packed bitset 8 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask8 : Nat := sunMask% [
  "g21/bg61/dg54/dg79/bg33/dg41/dffbg62/9g95/dfffdg73/dfffdg196/bg240/9g25/dffffffffbg36/",
  "bfdffb9fffffbg58/bg29/bg42/bg72/bg10/bg22/bg17/bg17/bdg41/ddg26/bfbg35/bg35/bfffffbfff",
  "bg131/bf9g17/bg45/bg13/9dffffffffbg125/bbbg15/bfbfdfffdg40/bg22/bfffffffffdfffdg217/"]

/-- Packed bitset 9 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask9 : Nat := sunMask% [
  "fffbg17/bfbfffffbg11/bg176/bg75/dffbg29/bbg31/bg45/bg30/dg18/dfffdg66/dffffffdfffdg191",
  "/bbg244/bg16/bbfffffffdffffffffbbg35/bffffb9fffffdg22/bfdg15/bfffffbffdffffdbffbg29/bf",
  "fffffffdffffdg11/dg14/bfbg23/bg11/bbg35/bg33/bg23/bfffffffdfffbg42/dg24/dffbfbg22/bbg1",
  "0/bg36/bg33/bffdg77/dg26/bf9dg16/bg45/bg26/dg122/bbbg19/dfffdbfffffdfffffbg27/bg25/bff",
  "ffffdfffdg29/bg52/bg134/"]

/-- Packed bitset 10 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask10 : Nat := sunMask% [
  "fffbg17/bfbfffffbg53/dg134/bg33/9ffbg38/dg32/bg17/bg14/9g50/bg25/dg18/dfffdg66/dffffff",
  "dfffdg191/bg245/9g25/dffffffffbg38/dffb9fffffbg42/bfffffbffffffbffbg29/bfffffffbg17/bg",
  "14/bfbg23/bg11/bg36/bffffffffbfbfffbg18/bg17/bg17/b9g41/9dg26/bfbg23/bg11/bg41/bfffbff",
  "fffbg125/bf9dg16/bg45/bg23/bffdg122/bbbg15/bfbfdffbdbg39/bg22/bffbffffffdfffdg138/bg38",
  "/bbg11/bffffbbffffbg15/"]

/-- Packed bitset 11 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask11 : Nat := sunMask% [
  "ffbfffffbg14/9fffffbfffffdfffffbg20/bfffffbff9g23/bg11/dg114/dg16/ddg29/dffffdg18/dg16",
  "/dg11/dg10/7g12/dg16/5dg10/7g11/5g17/7fffff7fffffddg12/dffffddg17/dfff5fdg23/dfff7g17/",
  "5fdfffffffff7fffffddffffffdfff5fffffdg35/7g11/7fffffffff7f5g17/dfffff7g17/dfbfffbg77/b",
  "bg11/bg228/9fffbf9fff3g11/9fffffffdfffffffff1fffffffbfffffffff5fbfffffdfffffffff3fffff",
  "3fffff7fbfff9fffffffdfffffffff9dffff3g11/9dffff1ffffffdfffff9g17/dffff5g12/bg10/7fffff",
  "d9g10/5g111/bfffffff7fffffffffbf9ffffffbfffffdffff59g16/5fffbfdffffffdg22/bg21/7g23/7g",
  "19/7fff7g53/7ffdff7g11/bf9g15/7f3fffffffffbf7fff7f5dg11/dffff7bg10/7fffffbg11/7fffbf9d",
  "g16/9dg14/7f1fffffffbfbf7fff7fdfffffffffbffdg22/9dffffffff7f5g109/dfffffdg17/dfffdbdff",
  "ffdffff99g17/dffffffdffffdffffffdg15/9bffffffdfffddffffffff3fbg37/bg13/3f7g39/7f7g109/"]

/-- Packed bitset 12 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask12 : Nat := sunMask% [
  "g62/bfffffbg171/dg53/dg161/dfffdg47/dfdg23/dfffdg65/dg17/dg23/dg347/dfffffffdg71/dffff",
  "fffffdg17/dfffffdg35/dg173/dg41/dg171/bg29/bg107/bg17/bg171/dfffdg73/dfffdg49/bg13/bg1",
  "53/"]

/-- Packed bitset 13 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask13 : Nat := sunMask% [
  "ffbg20/bfffffbg11/bg20/bg32/bg11/dg186/dg16/dg125/dg18/dfffdg49/dg16/dffffffdfffdg83/d",
  "g23/dg96/bg232/bg17/9fffffffdfffffffffbg19/bg21/bg30/dg29/dg59/dg142/dffffffbfffffdg18",
  "5/dg14/bg89/bffdg16/9g17/bg27/bg26/dg10/dg133/dfffdbdffffdffffbbg17/dg35/bffffffdfffdd",
  "g62/bg153/"]

/-- Packed bitset 14 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask14 : Nat := sunMask% [
  "g29/bg11/bg180/dg17/dg29/dffffdg18/dg28/dg40/7g11/7g11/7g17/7g31/dg17/dfff5g49/dg23/df",
  "ff5fffffdg57/7g19/dg23/dg84/bg262/dg17/7g19/bg21/7fffff7g23/dg23/5ffffffdg23/dffff7g23",
  "/7g17/5g131/dffffffbfffffdffff7bg98/7g19/7g60/dff7g13/dg17/7g11/7fff7ffdg28/7g17/7g57/",
  "7g47/7f7g115/dg17/dfffdbg11/bg17/dg18/dg23/dfffddffffffff7g53/7f7g39/7f7g109/"]

/-- Packed bitset 15 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask15 : Nat := sunMask% [
  "g23/bfffffbg11/bg180/dg17/dg29/dffffdg18/dg28/dg10/7g29/7g11/7g29/7g25/dfffffdg17/dfff",
  "5fdg23/dg23/dg23/dfffdfffffdg35/7g11/7fffffffff7g19/dfffff7g17/dg83/bg241/bfffbfffff7g",
  "11/9g17/3g17/5g23/3g29/bfffff7g11/bfffff3g59/7g17/7g119/7g11/9ffffffbfffffdffff7g17/5g",
  "81/7g23/7g56/dff7g29/7g17/7g55/bg17/bg15/7f3g15/7g47/7f7g109/dfffffdg17/dfffdbdffffdff",
  "ffbbg24/dg11/dg23/dfffddffffffff7fbg51/7g41/7f7g109/"]

/-- Packed bitset 16 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask16 : Nat := sunMask% [
  "ff9fffffbg14/bfffffbffffffffbffbg20/dfffffdfffffdffffffff9ffffffff9ff9ffffffffdffdg108",
  "/9f9fff9f9g14/b9ffffbbfbfff9f9ff9ffffffbfbg23/dfffdffffdfffffbbfdff9ffffffdfdffd9fffdf",
  "9fdfdg11/dfffffffffdfff9fdfdfffffffbfffffbfdfffffdg11/dfffdfffdfffffffbg17/dffffddg17/",
  "dfffdfdg23/dfffdfffffffdg11/dffffdg10/ddffffffdfffdfffdfddg29/dffdfddg14/dfddffffffffd",
  "g13/dg21/dfdg23/bg25/bg28/bffffbbffffffbffffbg14/dfdfdf9f9fffffffffbfdbbfff9fbg17/bfbf",
  "bfffffffffdfdfdf9g13/99ffffffbf9f99ffffffffdfdg109/dfffbddfffdg11/9fffffffdffffdffff9g",
  "11/bfffff9dffffffdg15/9fffffbfffff9dffffffdffffdbfffffbg16/bbfffffbfffffbffffbg12/bg22",
  "/bg11/bbffffbg122/9fffffdfdfffffffffbf9ffffffbff9ffdff9f9fffffffffbfbfffbf9fffffdfffdg",
  "13/99ffffffffbfbfffffffffdffdffbg25/bfffbfffffbfbfffffffffbg35/bfbfffbfbg15/9ffdg14/bg",
  "17/bg11/bfffff9fffffdfffffdfffffdffffffffdg26/9f9dg16/9fffffffff9fffff9f9fffffffffbfbf",
  "ffdfddffdfffffbg26/dffffffffdg111/dfbfbfdfffdg13/dfffdbdfbffdffbf99g24/dg11/dg13/bf9bf",
  "fffffdfffdg25/bfffbfbfbg21/bfffbg33/bfbg19/bg13/bffbbffffbg38/bg14/bffbffbbfbffbg12/"]

/-- Packed bitset 17 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask17 : Nat := sunMask% [
  "ffbg20/bfffffbg11/bg53/bg149/bg48/dg16/9g125/dg18/dfffdg49/dg16/dffffffdfffdfffffdg35/",
  "ddg40/dg23/dg83/bbg244/bg17/bfffffffdfffffffff9g41/bg66/bg35/bg17/bg142/bffffffbfffffd",
  "ffff9g41/9g24/dffbg25/bg84/dg104/bf9dg16/bg17/9g27/bg26/dg122/bfbg19/dfffdbdffffdffff9",
  "9g53/bffffffdfffdg217/"]

/-- Packed bitset 18 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask18 : Nat := sunMask% [
  "g23/bfffffbg11/bg41/9g156/dg11/dg41/dg65/9g53/bg22/dg18/dfffdg66/dffffffdfffdg36/dffff",
  "ddg40/dg23/dg83/bfffffffbg238/dg16/bfffffffdfffffffff9g41/9fffffbg13/dg28/bffffffbffff",
  "fbffffbg35/bg12/bffffbg142/bffffffbfffffdffff9g41/99g10/bg41/bg11/bg53/bg18/dg77/dg29/",
  "dg16/bg17/9g54/dg144/dfffdbdffffdffffbbg52/bbffffffdfffdg138/bg53/bffffffbg17/"]

/-- Packed bitset 19 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask19 : Nat := sunMask% [
  "g23/bfffffbg11/bg180/9fdg14/bdg49/dfffdg25/dffdffffffffdg31/dg15/dfffffdg11/dg33/dffff",
  "fdg17/dfffdfdg23/dg23/dg23/dfffdg39/dfddg26/dg13/dg21/dfdg83/bg241/dg21/9fffffffdffffd",
  "ffff9g17/ddffffffdg15/bg19/dffffdg41/bg182/dg13/9ffffffbffdffdffffdg17/dfffffffffdg35/",
  "dg241/dfffffffffdfffffdfdg15/dfdg45/dg111/dfffffdg17/dfffdbdffffdffff99g24/dg11/dg23/d",
  "fffdg217/"]

/-- Packed bitset 20 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask20 : Nat := sunMask% [
  "g23/bfffffbg11/bg198/dg11/dffffdg36/dg23/dffffdg22/dg17/dg67/dg23/dfffdfdg35/dg35/dfff",
  "dfffdg35/dfddg26/dg13/dg21/dfdg83/bg27/dg21/bfff9fbg33/dfdfdg13/9bg20/dfdg109/dg21/9ff",
  "fffffdfffffffffdg41/bfffffbg13/dffffdg41/bg196/9ffffffbfffffdffffdg42/bg262/dg17/dg175",
  "/dg23/dfffdbdffffdffffbbg60/dfffdg25/bfffbfbg101/bg83/"]

/-- Packed bitset 21 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask21 : Nat := sunMask% [
  "g13/a8a8ffffbbbff8a88fffffff9ca88fdceccf88a88fbfaaefccecdfc9f98ff8eaaf8fa88ffaeaafccec",
  "df88b98fbfbffcecdcefffffffaabafaeabafaaabaa8a8f8f99c988cccdcd888988ffffffeccdccc899f98",
  "88d8faaffaafaebaa999d99888988ffffffceccceffffffffddddeeeefecfccccfeefefcdccdcddfdddfff",
  "fffffeeeeecfcfcccdcedccccdeccfcccfeefeeffffffddddddddddddfafc8ffffffffacc8faeeeaf88fc8",
  "f8aff8f8dcf8fddfddfb9fd9fbbeeafecceffc8dffff8fc8f98ff8ffaeeafafeeafaccd8fffffffdfddddf",
  "fffffffeefeefeeeecdcfcccfcfcfddcceccfcccccdcccfffefefedcccccddcfccfcccfffffffffeeeeddd",
  "dddcdffccddddddea888cg12/eeafaecb88fdfaaf8fcfea8dceccccca88ecfbaaaeffffffce98ccce8c8ec",
  "af88cfaaabedb9dddcaab8cdbd9dfaf8fcafffffffa8f88aeafaaa8cf88ae8f8fffffffeecfcca88f8cffb",
  "fbffcefecf89f88a88f8aa8ff88faafaab99f9da8cff9f9dfddceccecfffffffecceceeeeeeccceeccecfe",
  "fffffffdddffdeeeeefffeeeeecccecccdcecfceceeccfeeeffffffcccdfcceddecfdddfd8b8888fffffff",
  "b8889efaaab898888fb8f8f8fc888fdcccc8bac89bbaaaefdccccebfaaa898cfacdfcccfbaabacb8ca8898",
  "9e999dfdfdb9999fffffffb9fd9fffbbbdb99fbdb9f9fd9f99bfffffff99999fbbbbffddddfd999d9d99db",
  "bd9f999fbbbbbd99dd9ddddfdd9d9f9g13/bfbffbffbfbbbfbfbbfffffbbfbfbfffffffffbfffbfbg11/bf",
  "bbbfffbbbfbfbfbfbffbbfffbbbfbfbbbfbfbebaabaffffffffaaeefffbbbfeaaaaeaafafebfaafeeeeeeg",
  "13/efeeefafaafeaaeeafffffffaaaaeeaaeaafffffffbfbfbdbfb99fffffffbff9fbffbbbbbffbb9bffdf",
  "dbf999dffdddbbfbbbfbfbbffffdfddbfd999bfd9f9bff99ffffff9bff99dbf9f99ffdf9bbbfbffffffffa",
  "feafaebebfaabeafaabfafaffeafeffeffaabeaffbbfffeefeefeabeffafbeafbaffbffabeefaabeafaaff",
  "afbfffff8f8cf8fffffffaf8f8aeaafa9999f98a8fffcfc8f9cccefc999ff9bbaafefdddfdc89cfaf8ccfa",
  "8ff8f8fbfafa88ccf89c89f8bbfbfbca8f88fffffffb8f8fffffbbcc8f89ca8f8fcfcf8fcccfecc8cf88ff",
  "afaeeccfccc99f8fff8f8fc8ff8dfaefaeg12/dddff9g108/8fa899ffffffffae89afafaf9fbfd99fbf9fa",
  "feafbdffdddafa889ffffffffeccdcffa898ffd8fffffffffaeabbfbebb8fa9899ff9d9dffdddfffffffbf",
  "999bffbbf99fdf99bff9f99f9f9ddffddffffffbbffbffdfdddfff999ffffffdffdddffffff99fd9999f99",
  "99bf9db8af8f8fffffffa8cf9aeaafa8888f88a9ffff9f8f9cccefcf88ff8bbaafeecccfcc898f9ffffffc",
  "8f8f8faaafa888cf89889ffd9d9f9"]

/-- Packed bitset 22 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask22 : Nat := sunMask% [
  "g21/bfbg14/eafffffefefffffffffaffffeffdfffffefffffbfffafcffffffffeefdffeffeg10/deg22/e",
  "a9f8fffffffffdffffffffbafffffffffcfccff9bf9g11/effefeeffffffdfeffdffffffffccg20/dffcff",
  "ffefffdfccffdffdg20/dfdcffffffffdffcg14/dffdg11/deg25/9fffff9fdfefdffdfffffdffbffeefff",
  "dfffffdfffffffffdfffefffefefbfeeeg15/dg17/eeeedfffceg17/cfffeefffffeg10/eg16/eeeedfdff",
  "dfffffedfdfdg111/dfeeg22/eeffbg14/dffffeg11/ecg16/acffbfaebf9fbdfffffdffdg222/d9g25/df",
  "fffffff9g11/bbg10/ddffffddfffffbfdffb9fffffbg13/dg28/bbffffbbfffffbffbg29/bffbffffbg12",
  "/bffffbg14/bbbg17/bffffeffffaffffffaag33/bffbffffffffafag22/b9g16/bbbbffffb9fffffdff99",
  "g10/bbffffbffffffffdfffddbfffbfdfff9dffffffbfffbfdffdffdfffffffbfbg19/bffeefbfbfffbffe",
  "affffeg18/effffeffbfbfbfffffbfffbfefbfbg125/8f8eg16/bbffffdbffag19/8fffafaeffcfecffffd",
  "fffbfbfffff8dffefaeg14/dg113/b99g15/afaf9fffdfffffffbffaffdffdfffffccg13/dffaffbfffbg1",
  "1/afbfbfbfffffffdfffdffffddg17/bfbffdffffffffbffdfffffffdg17/dffffddfffffffffdddffffff",
  "fffddffffdfdffffdffffeg16/eefe9ffffb9ffffffffeffdffefcffffffffeffefffffddffbffffffffdf",
  "fafcffbbff9faff8dfefffdfffff"]

/-- Packed bitset 23 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask23 : Nat := sunMask% [
  "g21/bfbg14/eag22/effdfffffeg11/cffffffffeeffffeffeg35/ebfefffffffffdg19/cfecg17/effefe",
  "fffffffffeffdffffffffecg28/efffdfccffdg35/dffcg17/dg12/eg25/9fffff9fdfffdg35/dfffefffe",
  "fefffeg39/dfffdg63/dfffffffffdfdfdg156/dg17/cg17/eg244/9g25/dffffffff9g38/dffb9fffffbg",
  "42/bffffffbffffffffbg37/bg32/bfbg22/effffeffffffeag36/bffffffffafag49/dfffffdffddg37/d",
  "fffddg15/dffdfffffffbfbg34/eaffffeg18/eg11/bfffffbfffbg131/8f8g17/bbffffffffeg23/efeff",
  "fcffeg17/dg20/dg113/b9bg17/afdfffdg10/eg52/bfffffffffdfffdffffdg23/dffffffffbffdg41/dd",
  "g10/dfffffdffffffdffffeg26/bffffffffeg16/eg24/afeffbbffffafffffefffffffff"]

/-- Packed bitset 24 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask24 : Nat := sunMask% [
  "g23/bg14/eg23/effdfffffeg11/cg14/effeg10/dg25/bg11/dg19/dfddg30/dffffdffffffffecg28/ef",
  "ffdfecffdg53/dffdg11/deg25/dfffff9fdfefdg35/dfffefffffffbg41/dfffdg61/dfdfffffffffdfdf",
  "dg111/dffeg59/dg17/dffffffff9ffffffffdg226/9g25/dffffffff9g24/dg13/dffbbfffffbg13/dg35",
  "/bffffffffbg50/bg19/bbg23/effffeffffffeag47/ag23/dg25/dfffffdffddg37/dffffdg12/dffdffd",
  "fffffffbfbg25/bfffffbffeaffffeg36/bfffffeg129/8f8eg17/bffffffffeg23/efeeffcfefffffffff",
  "bffffffffdffffbg15/dg113/b9bg15/efffdfffdfffffffbffag50/bfbfffffffffdfffdffffdg23/dfff",
  "fffffbffdfffffffdg33/dfdfffffffffdfffffdfdfffffffffeg16/eefeg15/eg16/eg24/afeffffffffb",
  "fffffefffffffff"]

/-- Packed bitset 25 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask25 : Nat := sunMask% [
  "g23/bg14/eg23/effdfffffeg11/cffffffffeg125/eg29/efffdfefffdg35/dg33/eg25/dfffff9fdfefd",
  "g19/dg15/dfffefffffefffeg17/dg17/effedfffceg28/eg33/dffdffffffdfdfdg113/eeg22/eeg35/eg",
  "16/acffffag239/9g25/dg47/dfff9fffffbg13/dg28/bfffffbbfffffbg40/bg17/bg14/bfbg27/afffff",
  "ffag36/bg10/ag23/9g35/9g41/9dg26/bg25/efffbfffffffag23/eg17/bfffbfffffbg125/8f8g18/bff",
  "ffffffag23/efeeffcffeg16/8dg20/dg113/bfbg19/dfffdg13/dg49/bfffffffffdfffdfffffdg19/bg1",
  "1/bg95/9ffffb9g25/effefffffdg12/dffffcffbfffffaffcg12/"]

/-- Packed bitset 26 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask26 : Nat := sunMask% [
  "g23/bg14/eg23/effdg17/effffffffeffffffffeg116/eg29/efffdfefffdg23/dg29/dg41/dfffff9fdf",
  "ffdg11/bfffffffdfffffdfffffffffdfffefffffffbfefeg15/dg21/dfffcg23/efffffeg29/efffdffff",
  "fffffdfdfdg111/dffeg22/eeg22/eg11/eg17/afffffafff9ffffffffdffdg249/dg21/bg17/dg11/bfff",
  "ffbg13/dg29/bffffbbfffffbg40/bg12/bg19/bg37/ag36/bg10/ag43/bffffb9fffffdfff9g11/bg13/d",
  "fffddffffffdfffbdffffffbfffbfdfffffdfffffffbg21/bfffffbfffffbfffag33/bfffffffbfffffefb",
  "g127/affeg17/bffffffffeg19/9fffefeeffeffcffffdfffbffffffffdffffaeg150/9fffdg13/dg45/ef",
  "bfffbfffffffdfffdg25/bg11/bg33/ddg11/dg10/dffffffdg26/effefffffbg26/effefffffdg17/cfff",
  "fffffag15/"]

/-- Packed bitset 27 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask27 : Nat := sunMask% [
  "g23/bg16/bg11/9fffffbfffefddffffdeffeg14/effefdfffdffag21/bbg12/bffffbfffffffdffdfffff",
  "9bfffffffffddddfffdfdg24/9f9bf9ffffffffeeg11/dg11/effffefffdfecffdg23/dffdffffeeg20/df",
  "fdg11/eag11/efffffffaffcefcfffef8fcfafdffffffffdbfbffeafefdfffffdfffffffffdfffafffffff",
  "afefag37/dfffdfffffffdfffffdfffffffffdfffffffffdfdfdg23/dfdfffffffffdfdfdfffaaag13/efe",
  "ffffffdffffef8fffea8feffcfcfff8eg19/efeefffff9bffffafeffbfdfefaffeffffdffffffbg10/ddff",
  "fffbfffffdffffbg17/bfffbfbg12/dg10/bfffffbfff9f9fffdff9g23/defeffeefffecefefeg12/dffff",
  "efffefefffdffddfffecffeffedg11/cfcffffffffeffdg18/bbg19/bfdd9ffffffdffffffbffbbfffddg1",
  "7/dffffffbffffdg18/bg11/dg10/dffdfff9fdff9g11/bbg10/ddffffddg10/bbfffffbg13/dg20/bffff",
  "ffffbffffbbfffffbffbg37/bg12/bfffffbffbfbbffffbffaafafffffffffbg13/bffffbfeffeag36/bg1",
  "0/ag35/dffffffbbffffb9fffdfdff99g10/bbg13/dfffddffffffdfffbdffffffbfffbfdff9ffbffffbff",
  "bfbg11/afffffffbfffffbfffbfaffeaffffeg14/efffffefffffefbeffffffbffffeefbfffffafffffbg1",
  "15/afaag10/affffffbffffd9ffefag17/9fffafaeffefcdffffdfffaffffffffdffffaeg129/abg13/eff",
  "fff9fffdfffffffaffaffdffdfffffeg20/eg15/efbffebfffffff9fffdg17/99ffffff9ffdffffff9f9g1",
  "0/dffffffbg14/dddffffffdffdfdffffffdffddf9ffff99ffffffffeg13/dffeefefffff9fffffffffaff",
  "fffeg10/effeffeffcg15/afcffffffffafffffabffffffff"]

/-- Packed bitset 28 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask28 : Nat := sunMask% [
  "g23/bg34/bfffefddfffffeffeg26/ag48/dfffffffffbg18/dg38/eeg28/efffdfecffdg23/dfffffffeg",
  "21/dffdg12/ag11/eg13/dfffff9fcfafdfffffffffbfbffeafffffffffdfffffffffdfffefffffffbfffb",
  "g37/dfffdg61/dfdfffffffffdfffdfffaaag15/effffffdffffefffffea8ffffcfffff8g29/9fffffafff",
  "fbfdfffefffffffdg24/bfffffdg26/bg35/bffffffff9g226/bg25/dffffffff9g11/bbg10/ddfffffdg1",
  "0/bbfffffbg13/dg44/bg50/bffffffffbfbffffffffaafag33/eeg97/dfffffdffddg25/dfffddffffffd",
  "ffffdg12/dffdg10/bfbg11/eg13/bg14/eg28/beffffffbfffffefbfffffbg121/afaag10/effffffbfff",
  "ffdg22/9fffafaeffefcfffffdfffaffffffffdffffag130/bg20/dfffdfffffffbffaffdffdfffffeg36/",
  "efbg11/dfffdg28/dffffffffbg10/dffffffbg15/ddfffffffffdfdg10/dffffffdfffffffffeg16/eefe",
  "g15/eg16/eg24/afeffffffffbfffffabffffffff"]

/-- Packed bitset 29 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask29 : Nat := sunMask% [
  "g58/bfffefddffffffffeg23/dg51/dg28/dg24/bfbffbffffffffeg29/efffffefffdg23/dfffffffeg49",
  "/efffffffefffffcfffefffefefdg25/dfffffffffdg11/efeg39/dfffdg13/dfffffffffdfffffffffdfd",
  "g25/dfdfffffffffdfffdg21/eg11/efcfffefafeg49/bfdfefbfffffffdffffffbg11/dfffffbg32/bg14",
  "/dg20/bfffffdg26/dffffffefffffefffeg21/efefffdffddfffefffffffdg11/cfcg139/dg13/dg33/dg",
  "17/bfffffbg13/dg95/bg11/bffffbffaffbg34/eg83/dg13/dfffdg31/dfffddg11/dg26/bg13/ag17/bg",
  "39/bfffffffbfffffeg129/eg13/eg39/efefffffddffffdfffeg13/eg151/dfffdfffffffbfffffdg45/e",
  "fbg11/9fffdg18/9g18/bg17/bg41/bffff9g26/eg71/ag15/"]

/-- Packed bitset 30 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask30 : Nat := sunMask% [
  "g23/bg38/effdffffffffeg17/effffffffag116/eg29/efffdfefffdg23/dfffffffeg49/eg11/efdfffe",
  "fdfcfffdg19/dfffffdfffffffffdfffefffffffffefeg37/dfffdg13/dg47/dfdfffffffffdfdfdfffag1",
  "7/eg11/efafffef8g11/eg36/effbfdffffffeffffdg24/bfffffdffffbg17/bfffbfbg23/bfffffbfff9f",
  "bffffffdg34/ecffffeg17/efffefefffffffdfffecg18/dfcffffffffeffdg141/dfffffdg15/bg11/dff",
  "fffdg11/bfffffbg13/dg29/bffffbffffffbg40/bg12/bfffffbffffbbffffbffaffag34/ag36/bg10/ag",
  "42/bbfffffdfffffdfff9g11/bg13/dfffddg11/dffffffbfffbfffffffbffffbffbg13/efffffffbg11/b",
  "fffag33/bfffffffbfffffefbfffffbg121/affag10/effffffbffffd9ffffbg21/afaeffefcdffffdfffa",
  "ffffffffdffffaeg150/9fffdfffffffbfffffdg45/efbg11/9fffdg18/bffffffbfffffffffbg19/bg15/",
  "ddg11/dg10/dffffff9bg25/effefffff9g26/effefffffdg17/cffffffffag15/"]

/-- Packed bitset 31 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask31 : Nat := sunMask% [
  "g23/bg28/9fffffffffefddffffffffeg17/efdfffdg80/dg26/dffdffffffffeg29/efffdfefffdg23/df",
  "ffffffeg49/efffffffefffefcfffefdfcfffdg17/efdfffffdg21/efeg39/dfffdfffffffdfffffdg19/d",
  "fdg25/dfdfffffffffdfffdg19/eg13/efdfffef9g31/efefffffffbfffffffffbfdfefffffffffdffffff",
  "bg10/ddfffffbg10/bg17/bfffbfbg12/dg10/bfffffbfffffffffdg26/dffffffefffefefffeg21/efeff",
  "fffffdfffeg19/cfcg53/dfdg21/dg61/dg13/dfff9fdg15/bg29/bfffffbg13/dg29/bg11/bg53/bg11/b",
  "ffffbffaffbg28/bfefffbg83/dffffffbbfffffdfffdfffffbg11/bg13/dfffddg18/bfffbfffffffbfff",
  "fbffbg13/ag23/bg33/bfffffffbfffffeg129/eg13/eg11/dg27/efefffffddffffdfffeg13/eg145/eff",
  "fff9fffdfffffffafffffdg45/efbg11/9fffdg17/d9ffffff9fffffffff9g19/bg15/ddg18/dfffdfffff",
  "fdg26/eg35/efffffeffdg26/ag15/"]

/-- Packed bitset 32 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask32 : Nat := sunMask% [
  "g23/bfffffafffffff9effafffffff8g11/ccffdffffffffcffef8fffafffffffecffdg120/cfeffeg11/d",
  "eeeffecfffeffeefefcdeffcdg17/ecfffcffffffeefffeccffecfeffeeg12/dffffdfag11/eefffffffff",
  "88ffeffeffef8ddfffdfffdfb9ffdfbbefffeccffffbdfffffffffd8ffcffaffefafefeg13/dfdg14/efff",
  "ffeddffcedfdfeffddfefffffcffddfcfffffefffffffdfffffdg15/eeffdfddffffffdfdfddea8g15/eea",
  "ffefbfffffaafafffef8defffeffeefeffbafaeffffffff9ffdffffffeaffcffafffefbbg11/dfdfefeffe",
  "g11/eaeafffaeffaaaeafafffffffefffefaeafeffffffffeefeeffffffaeaffaeeffaffeffefbfbg15/ce",
  "cg10/ecffcefeffeecffeeeeffeg13/eeefefffffefeccfeddfdffdfceffefcfffeffffffffdffdfffffff",
  "fdffdbg13/8ffdefbfffedffceffffffbfefaeffffcfafafafbfafaefdcfccffffbfad8ffeefffccffffbe",
  "efcfacg12/dg12/bfff9fffffbfbfffbdfffbfd9ffdbfffffff9ffbffffffffdfffffffffdf9fffbfbffbb",
  "fbffbbfffffbffffffdffffdg18/bfffffbbfffbbfffffbbfffbg13/bg17/bfffbg12/bbfffbg12/efaffe",
  "ffffffffeffefffffbfeffabg12/efffeg17/eefbffbfefeffafffffffaffaeeaafag14/bg11/bffffbfff",
  "ffbbffbbfbfffffbff9fffffffbbffbffbffbg11/ddbffffffbff99ffffffbbffbg12/dbfbg10/bffffeef",
  "fffaaffafafbfffafffafefffffaag10/efffeffbffffafbffffaffbffaffefaabfag122/aaffefffffffb",
  "affffffffbffffcbfaafefffefcfffffeff8efcfffefeefcefecffbfdfffag10/bffeeg17/dg108/dfbg14",
  "/9efefffdfffdbffffffffeffbdfffdfefeg14/dffffffcg15/abffbfbbffffffdfffdg14/bfff9bfffff9",
  "9fffbffffbff9fffbdfffdfffffffbbffbffdffdfffff9dffffffdfffddg10/dg13/aafffefffffffecffd",
  "aeaffaaafffaaafffffbfffdeg11/bbaffeeecffcfb9fffffffffeafff8fbfffbba8ffcg12/"]

/-- Packed bitset 33 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask33 : Nat := sunMask% [
  "g23/bfffffbg35/dg17/bg11/dg120/dg23/dg11/dg107/9fdg23/dfffffdfffffffffdg11/bg41/dfffdg",
  "37/dfffffdg22/dffffffdfffdfffdg37/dg27/dffdg10/dg23/dg31/bg41/bfffffffffbfffffffbg233/",
  "dg28/bdg46/bffffbbffffbffffffbffffffdg29/bffffbbfffffbg40/bg12/bffffbg14/bg25/bg48/bg1",
  "0/bg47/bbg10/9g29/ddg10/99g10/bg15/bg25/bfffbfffffffbg41/bfffffffffbfbg123/bg20/bfffff",
  "fffbfffffffdg24/dg150/dfbg21/dfffdbg58/bfffbfbbffffffdfffdg25/bg107/bffffbg38/bg14/bff",
  "ffffbfbg15/"]

/-- Packed bitset 34 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask34 : Nat := sunMask% [
  "g23/bg14/effag20/effdffffffffeffffffffeffffffffeg125/eg17/eg11/efffdfefffdg79/efffffff",
  "ffefffefffffffcfdfffdfffffffffdfffffffefdfffffdg13/efffffffefefeg15/dg21/dfffcg23/efff",
  "ffefffffffdfffffdg15/eg13/dfdfdfff8g29/afffffef8dg10/efffffeeg22/effffffeffbg13/dfffff",
  "feg11/eg10/eaffbg19/eg11/eeg11/effffafffffefffbg17/dg11/effeffffffefffeeeg21/eg13/dfff",
  "fdg11/eg20/dg141/dfffffdg15/bg29/bfffffbg13/dg29/bffffbbfffffbffffbg35/bg12/bg19/bg71/",
  "effag10/ag43/bffffbg10/9g11/bg17/ddg11/bffffffbfffbg231/affeg17/bffffdbffag23/efeeffef",
  "fcffffdfffag13/eeg150/dfffdg13/dg29/dg15/afffffbfffffffdfffdg18/bffffffbffffbg11/bg12/",
  "bg15/ddg59/efffffbg11/dg17/efffffcffbg14/afffffbffbg15/"]

/-- Packed bitset 35 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask35 : Nat := sunMask% [
  "g23/bfffffbg11/bfffffffdg190/dg11/dffffdg23/dg36/dffffdg38/dg69/dg23/dfffdfdg35/dfffff",
  "dg29/dfffdfffbg29/bfffffff9dg14/bfbfffffffffbg23/bg11/dfdg31/bg51/bfffffffbg19/dg63/df",
  "dg35/dg17/bg21/bfffbg13/bfbfbfffffddffffbg17/bfffffbg13/dg16/bfffffbfffffbdfffffdfffdb",
  "g10/bg24/bffffbfffffbbg12/dffffdg29/bg11/bg35/bg166/bbg10/9g11/bfffffbg11/dg12/bg10/bg",
  "231/bg11/bg13/dg11/dffffffffdffdg15/bg38/dg108/dfbg14/bffffffdfffdbg11/bg46/bbffbfbfff",
  "ffffdfffdg25/bg29/bfffbg11/bg61/bg29/bfbg51/"]

/-- Packed bitset 36 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask36 : Nat := sunMask% [
  "g29/eg31/ceg11/effffeg11/eeg125/eg21/dffffffeefffdg24/cg11/eg11/eg23/eg11/eefffffffffe",
  "effeffeffefdfdg10/dffdfffffffefefffffdg10/efffffeffefefefeg41/eeffffeg71/ddefeg28/eeff",
  "fffffdffffffffeefefffffeeg19/efffffffffeg14/dfffffeg16/eeffffeffeeffeg28/eefeeg13/efff",
  "fffffeg19/dfdg10/eeffdffffffeeffeeeeffeg14/effefffffeg20/efffeg38/effdefffffedg24/efef",
  "ffeffefdefcg12/eeffffeffffffefffeg13/dg29/dfffffdfffdffffffffdg21/dg30/dffffdg108/efeg",
  "62/effffffffeffefffffffeffeeg58/dg29/ddg253/eeg11/eg41/efeeg10/dfffeg14/eg214/eg17/dg1",
  "8/dffffffddg35/dffffffffddg54/eefffeffffffeeg28/eefffeg12/eefffefffffffeg16/"]

/-- Packed bitset 37 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask37 : Nat := sunMask% [
  "g23/bff8g16/dffffffff9ffffffffcefddfebfffffaffffefffffffffefcefdff8bff8g115/eeg13/dffe",
  "eg11/efffdfefffddg12/effffcffffdefffffeeg10/eg11/dg11/eg11/eefefffffffecffefcfffefcfcf",
  "ffddfffffdffdfffffffefdfffcedg10/efffffeffffefefeg37/dfdfcfdfdfefdfffffdfdg13/effddfcf",
  "dfffffdg17/dddfffffffffdfdfdfebag15/eeffffdbbffffbaf9fffef9ffffffffecfeffbbfbg13/ceaff",
  "efaffbfffffbedbbfdffafffcdfdg26/bffffffffbfbg17/bg15/bg13/bfffffbfffbfbg26/eefecffffff",
  "cccfefcfffeffffffffddffffeefefffefefffffffdeffecg18/cccffffefffcg20/efcdefffffedcfffff",
  "ffffefcfdffddfffffefefffeffefdcfcfeffffeedfffeeffffefffffeefffeg18/bfffffffbffd9ffffff",
  "dbffffdbff9fdbffdffffffff9ff9g13/dffffdfffffffbffbffbffbfd9ffdffdfffddffff9g13/bg10/bb",
  "g10/bbg17/bg17/bfffbg12/bbfffffbfffbbffffbefaffag17/bg18/eeeg16/efffefaffffffeffafffff",
  "ffaffaeg17/bg16/dfbffffbbbffffdfffdfdfff9g11/bg13/dbff9ddbfffffbg10/9bffbfffffffbffffb",
  "bfbg10/affafaeffffbbbfffefbfffafffbg19/eeffffeabfffefbfffbaffbffaffefbabfeffaffffbg113",
  "/ebaffafffffffbafeffffffbffbfdffbbg23/afeeeeefecdbffdfffag10/affeeg12/dg113/bg15/cfeff",
  "fff9fffdfffffffbg35/dg15/afbfffbfffffff9fffdg14/bff99ffffff9bfffffbff9ffbfffffdg10/bbg",
  "14/9dg18/dfffdff9fff99g10/efffffffefffdfefffeff9ffffb9ffffbfffffedfffffdffffbbffefedff",
  "cfabffdfffffffafffefffffbfa9g15/"]

/-- Packed bitset 38 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask38 : Nat := sunMask% [
  "g23/bg38/effdffffffffeg17/eg143/eg11/efffdfefffdg23/dfffffffeg47/efffffffffefffefcfffe",
  "fcfcfffdfffffffffdfffffffefdfffffdg21/efefeg37/dfffdfffffffdfffffdg23/dfffffdg17/dfdff",
  "fffffffdfdfdfffag15/eg13/afbfffef9g11/eg29/bffffffeffbfdg45/bfbg17/bg29/bfffffffffbg39",
  "/efffefefffeg17/efffffefffffffdfffeeg18/cfcg77/dg75/dfffbfdg15/bg29/bfffffbg13/dg29/bg",
  "11/bg40/bg12/bg11/bffffbffaffag36/eg31/effag10/ag42/bbg15/9g11/bg17/ddg18/bfffbfffffff",
  "bffffbg18/eg17/eg23/efffffefffffeg21/eg123/affag17/bffffdfffbg23/efeeffefecffffdfffag1",
  "3/eeg144/efffff9fffdg43/dg15/afbfffbfffffff9fffdg18/bffffff9fffffffffbg19/bg15/9dg30/b",
  "g28/eg32/bffffffffcffbg14/effffffffbg15/"]

/-- Packed bitset 39 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask39 : Nat := sunMask% [
  "g52/9ffffffffcffddfeffffffeffffeg11/cefdffcg134/dffeeg15/dfefffdg18/efffffefffffeeg10/",
  "eg11/dg26/efffffffecffefcfffefcfcfffdffffffdffdfffffffefdfffeedg10/efffffeffffefeg39/d",
  "fffffdfdfffdfffffdg18/ddfffdfffffdg17/dddg11/dfffffag21/dfffffffaf9fffef9g11/eg19/cfaf",
  "ffffffbfffffffdfbfdfffffffffdg35/bfbg47/bfffffbg43/cdffefcfffeg17/efffefefffffffdfffeg",
  "19/cfcg53/dfdg20/ddg70/bffffdbff9fdbg11/bffbg26/bffbg14/dfffffffffdg110/ag39/efeg29/eg",
  "57/bbffffdfffdg31/dfffdddbfffffbg10/bbg10/bfffffffbg10/bffaffeg12/bfffffffbg20/efffffe",
  "ffffffbffffeffbffaffeffafffffeg120/eg13/eg11/dg36/dffffdfffeg10/effeg143/efeg53/dg15/e",
  "fbg11/bg18/bff9dffffff9bffffffff9ffbg16/bbg14/ddg18/dfffdffdfffdg23/dfeg11/bbffffbg17/",
  "bbffffefffdg13/ag11/abg15/"]

/-- Packed bitset 40 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask40 : Nat := sunMask% [
  "g43/dg17/cg12/effffefffffffffefeeg142/eeg15/dfefffddg12/effffcg11/eeg10/eg35/eefffffff",
  "ffecffefcfffefcfcfffddfffffdffdfffffffefdfffdfdg10/efffffeffffefefeg45/dg71/dg27/dffff",
  "fffefffffefdffffffffeffeg19/ceeffeg11/eg139/eefffffffffccffefefffeffffffffdfffffeffeff",
  "fffeg31/eeeg29/effdefffffedg12/effffdffffffffefffeffefdcfcg12/eeffffeffffffefffeg37/df",
  "ffffdfffffdg12/dffdg13/dffffdg35/dg150/eeeg20/effffffffeffefffffffeffeg59/dg29/ddg266/",
  "eg46/eefecffffdfffeg14/eg214/eg17/dg18/dffffffdg18/dg26/ddg49/efffdfefffeg19/eg17/edff",
  "cfffffdfffffffefffefffffffeg16/"]

/-- Packed bitset 41 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask41 : Nat := sunMask% [
  "g26/cg16/dg17/cfffffeffffffeffffeg11/dg143/eeg17/effffdg12/effffcfffffefffffeg11/eg35/",
  "eg10/ecffefcfffefcfcfffddfffffdffdfffffffefdfffcedg10/efffffeg154/dfffffffefdfffefdfff",
  "ffffffefeg19/ceeg15/dfffdg145/cdefefefffeffffffffdffffffefefffffeg11/eg19/dg31/efffeg1",
  "7/efcfdffdffffffeg10/dcfdfefffffefffffeg53/dfffffdfffdfdg29/dg191/efeg29/eg63/dfffdg31",
  "/dfffdfdg17/dg30/efffffeg41/efffffeg11/efffffeg144/eg55/dfffeg13/eg215/eg43/dfffffffff",
  "dg35/dg50/efffffeg23/eg17/edffffeg11/eg12/dg15/"]

/-- Packed bitset 42 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask42 : Nat := sunMask% [
  "11ffff1f5fffffffff99fff99ffff91f5ff915dff9fffffffdfff931fff9ffffff115fff13dff9ffffff19",
  "5ff9ffffff917ff9bffffb11ff1f19ff1113ff5199ff9f1fff1f19ff5115fff1fffffff5ff9113fff113ff",
  "5b13ffff33fffbg18/11ff199fffd9ffffff195f11935f519fdf991fff11115f1117ff11fffffff5fff519",
  "5f91137fd15f5fff13dff9575f573bff33ffffff997f119fdfd9f1ff1ff95f11f3ff73f9df99ffff11f15f",
  "11f5ff11fffffff5ff11f15ff1f35f59fffffff3dffbf1ff33f9df99fffffff17ff1ffdff955ffff5dff5d",
  "d7ff55ddffdf5fff5fddffdff5ff55fffffffdffdd5dfff557ff5f55ffffd7ffffd5ff5g13/d7ff55dfffd",
  "dddffdfffffffd7ff55dfdfdffffffff55f5f55df55fffffff5ff55555f5f575f7555ffff57fffd555f577",
  "d5f55ffffffddffdddfdfdd33ff7f3f7f33337fffbbffbbffffff337f33g13/7ff73337fb3337f73337fff",
  "77ffff337f3f7f7f77ffffff337f33bffffb77ff1f1f5f11135f519fdf995fff55135f1917df11fffffff7",
  "ff91ffffff1f5f519bdfff57dffd13df135bdf15ffffff137f139fdfd911ff9f997f9f935fdb99df991fff",
  "99f37fbb17ff99fffffff7ffff11ff99135fddb3fffff3dff9115f9bbb7fbbffffff11ffb9g115/3ff3fff",
  "7f77f77ff7g10/33f37f33f7ff33g10/bbff7f33f37f73ff7ffffbfffff37f77fb7f33fffffff3ffb7g115",
  "/5fffffd5f13f75fd3ffdf99ffff11f75f55f5df51fffffff5ff19f57f1ff7df5ff55ffff7dffff55f53fd",
  "7f11fffffff57f9fffdfdbf5ff5f5dff55dfdfdddddfdd5fff55555f5555df7ffffffff5ff55555f5557ff",
  "55777fff57dffdffffff5d5f55ffffff557ffdffffff11ffff5d5ff5535f51d9df991fff51ffffff1fdf31",
  "fffffff5ff11115f11135f59f15fff13dff9115f1b595f11ffffff117f11dfdfd9d9ff9f5d5f55335f559f",
  "df9f1fff95f15f1717df15fffffff5ff17115f15fffffff9dg11/df9g13/117f159fdfdd95ff1f995f1393",
  "5ff799df9b9fff1ff15ff395df13fffffff5ff13ffffff935fd3ffffff93dffbdfdff7d95f9bffffff917f",
  "1f9fdfdb5fff1f5fff555fff59ffffff5fff115f5f115fdf11g18/5fff5f5f5fffffffff5f5f135f5f11ff",
  "ffffdf7f9fdfdfd933ff7f3b7f3f3f7f7fbfffbf3fffbfb37f3f37ff3g11/3f33ff3ff37f7f337fff33fff",
  "f337f3f3b7f3g19/77ff7f7fff77f37f73bbffbbbfff33g10/bbfffffff7ff33ffffff337f73f77fff33g1",
  "0/3b7f3bffffff3b7f33bffffb"]

/-- Packed bitset 43 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask43 : Nat := sunMask% [
  "ffffffbg12/bfffffffffbffffffbffffbg12/b7g10/b3ffffbg29/bffffbg116/7g40/7g11/77g10/7fff",
  "ff77g35/5ffdf7ff7fffdffdg13/5ff7dfffffff7ff7ffffffff75ffdffffffffdffff7fffffddffdg18/d",
  "dffffdffffdf7fffdg12/dffffff5ff7g13/ddg11/7ffffd7ffffdg23/dffffffdg11/7ff7dg14/dffff7f",
  "f7ffffffff7ff7fffffffffdffdfffffff7ffffffdfffffdf7dg14/dfffbg12/bfffffbffbg31/bfffbbff",
  "ffffbbg10/bbffbg19/bffffbffffffff5ffdfbffffffdffdg11/df7dff9fffffff7g12/5ffbfbffffffdf",
  "fff3dffbg23/bf9ffbf9fffff9bfffff9ffbg14/7ffbg13/97ffbf9bfffdb3fffff3ffff93ffbffbffbg12",
  "8/bff3fffff7ff7g14/3ffffffff7fffbg16/3bf7g11/bg14/3bg127/dffffffff7ff7fffbffffbffffff9",
  "fffffdf5ff79g10/7ff5ff3ffffffff7g21/9g17/bg32/7g23/7g29/7g21/ddffffff7fffdf5f7dfddfbfd",
  "fff7dffffff9fdf3ffffffff7ff7f955fbd935ffdf7ffff93ffffb35fbffd5f7dg19/bffbfffffffbb7f7f",
  "ffffbg17/bg11/7fff7g45/bg113/dfff7fdfff7ddfff79ffffffdfff79df5ffddfdf3dg24/dg11/df5fbb",
  "ffdfb9g17/9ffff7fbf7fbfffff7g44/37fffffffffb3ffffb37fffff7f3g23/7fffff7fff7f7ffbffbfff",
  "ff3bg30/bb7ffbffffffb3g11/bff3bg17/b"]

/-- Packed bitset 44 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask44 : Nat := sunMask% [
  "g19/bfffffffffbg11/bg25/7g156/7g40/7g11/77g16/77g35/dg31/7ffffffff7ff7ffffffff7dg11/df",
  "fff7fffffddg22/dg11/7fffdg37/dg11/7g41/dg30/dfffffff7ffffffff7g12/dg23/df7g15/dg82/bff",
  "bg350/bffbfffff7g17/3g12/bg16/7g29/7g128/dffffffff7ffffffbffffbffffffbfffffdffff7bg10/",
  "7ff5ff7ffffffff7g72/7g53/7g22/dffffff7fffffdffdffffbg17/3ffffffff7ff7ff75ffdfffffff7g1",
  "1/37ffffd5f7g20/bffbg35/bg11/7fff7g176/9g11/bg10/bg66/dg10/bg50/77g16/37g135/"]

/-- Packed bitset 45 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask45 : Nat := sunMask% [
  "g29/bg11/bg290/dg11/dg20/dg20/dg11/dg11/dffdg18/ddffffdg10/dg12/dg23/ddg16/dfffffdg23/",
  "dffffffdg30/dg29/dg23/dffdg14/dfffbg81/bg377/bg12/bg47/bg127/dg15/bffffbffffffbfffffdg",
  "19/dg33/dg246/bg203/dfffffdfffffdffff9ffffffdffffbdfdffdffdfbdg24/dg11/dg28/dg10/bg77/",
  "bg127/"]

/-- Packed bitset 46 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask46 : Nat := sunMask% [
  "g19/bfffffffffbg11/bg13/7g11/7g39/bg116/7g52/77g16/77g35/dffdg25/5ff7g11/7ffffffff75ff",
  "dffffffffdffff7fffffddffdg139/7g26/7g146/bg27/bg361/7fffbg17/bg166/7ff7fffbffffbffffff",
  "bfffffff7ff7bg10/7ff7ff7ffffffff7g39/bg32/7g23/7g29/7g130/bg14/7g23/bg11/7fff7g199/bg4",
  "1/bg35/bfffff7g44/77g16/37fffffff3g127/"]

/-- Packed bitset 47 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask47 : Nat := sunMask% [
  "9dg16/dbfffb9ffffb9ffff99ddffbfffffffdffffb9fff9ffffff9fdfff9bdffbffffff99dg135/bfffbf",
  "bbfffbffffbbbfffbfbbffbfbfffbbg12/bbffbbbbg10/bbfffbffffffbbffbbg19/bffffffdfdbfbfffbf",
  "bdfdbfffffbfbdfdbffffdbg13/bdffbfbdg11/dffbfbfffbfbdfdbg14/dfffddffffdfffddfffffdfffff",
  "fdfffdfddffdffdffdg13/ddffffdfffdfdfffffdfffffdfffdg19/dg22/ddfdg11/dfdfffdfddg14/dfff",
  "dfdffddfffffdfffffdfffdfffdffdg12/dfdfdfbbg10/bbfffffbffbfffffffbbffbbg46/bg31/dfdf999",
  "bdfffdfdfdbffffdfbbffbb9fdf99g10/9fffffff9fdfff9bdfffdfdffffbff9bg18/dfdfdfbg11/bffffb",
  "ffff9fbffffbffffbbbfffbbg12/bdff99bfffddbg10/bfdff9fbfffbbg154/bbffffbbfffffbg10/bffff",
  "fbbfbg11/bg14/bbg127/dffffffffbfffdffbffdf9fffff9bffdfddfddfdffffffffdff9ffdff9fffffdf",
  "ffdfffffdffffdfffbfdfff9g14/dfdg218/9g10/bbdffdffdfdfffffdff9dfdfbfffddfffffffdffdffdd",
  "fddg44/dg111/dfffffdfffdddffff9ffffffdfffdbdfdfd9ffdf99g18/dfffffdg11/dfff9fdfdf99g12/",
  "dfdfffffffffbg17/bfffbfbfffbg17/bfbbffbffbffffbbg16/bfffbg38/bffffbg47/bbg10/bbg22/"]

/-- Packed bitset 48 in the quad geo1r09pos z certificate. -/
noncomputable def certificateQuadGeo1R09PosZMask48 : Nat := sunMask% [
  "g23/bfffffbg11/bg197/bg65/bg26/dg11/dg19/dg15/dfffffdg11/dg11/dg21/ddffffdg10/dg12/dg2",
  "3/ddg16/dfffffdg23/dg43/dffdg20/dg19/dfffdffdg14/dfdg23/bg59/bg31/dfdfffbg28/bg18/dfdf",
  "ffdfffffdfdffffffffbg20/dfffbg21/9g17/bg17/dfbg18/dff9fffffbg155/bg12/bg47/bg127/dg15/",
  "bffff9ffffffbfffffdffffdg14/dffdg481/dfffffdfffffdffff9ffffffdfffdbdfdffdffdf99g24/dg1",
  "1/dg25/dfffffffffbg81/bg91/bg35/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R09PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R09PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R09PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R09PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R09PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R09PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R09PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R09PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R09PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R09PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R09PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R09PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R09PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R09PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R09PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R09PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R09PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R09PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R09PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R09PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R09PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R09PosZMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R09PosZMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R09PosZMask23
private noncomputable def m25 : Nat := certificateQuadGeo1R09PosZMask24
private noncomputable def m26 : Nat := certificateQuadGeo1R09PosZMask25
private noncomputable def m27 : Nat := certificateQuadGeo1R09PosZMask26
private noncomputable def m28 : Nat := certificateQuadGeo1R09PosZMask27
private noncomputable def m29 : Nat := certificateQuadGeo1R09PosZMask28
private noncomputable def m30 : Nat := certificateQuadGeo1R09PosZMask29
private noncomputable def m31 : Nat := certificateQuadGeo1R09PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo1R09PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo1R09PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo1R09PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo1R09PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo1R09PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo1R09PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo1R09PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo1R09PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo1R09PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo1R09PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo1R09PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo1R09PosZMask42
private noncomputable def m44 : Nat := certificateQuadGeo1R09PosZMask43
private noncomputable def m45 : Nat := certificateQuadGeo1R09PosZMask44
private noncomputable def m46 : Nat := certificateQuadGeo1R09PosZMask45
private noncomputable def m47 : Nat := certificateQuadGeo1R09PosZMask46
private noncomputable def m48 : Nat := (sunMask% ["g2160/"])
private noncomputable def m49 : Nat := certificateQuadGeo1R09PosZMask47
private noncomputable def m50 : Nat := certificateQuadGeo1R09PosZMask48
private noncomputable def m51 : Nat := (sunMask% ["g2160/"])
private noncomputable def m52 : Nat := (sunMask% ["g2160/"])
private noncomputable def m53 : Nat := (sunMask% ["g2160/"])
private noncomputable def m54 : Nat := (sunMask% ["g2160/"])
private noncomputable def m55 : Nat := (sunMask% ["g2160/"])
private noncomputable def m56 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [24148, 35, 161525, 49192, 19380, 17147, 18693, 17256, 5591, 13761, 50330, 18761, 33810, 195,
    139295, 254, 343, 71991, 71918, 19536, 76499, 21605, 25573, 187353, 134150, 46053, 50907,
    65891, 141670, 49463, 130774, 159352, 46587, 14191, 90030, 33988, 39312, 118981, 34114, 55943,
    60508, 130906, 130962, 121722, 188873, 54804, 31041, 970, 62916, 72121, 493, 72063, 6137,
    125774, 193048, 6117, 19865, 61353, 710, 126894, 110763, 34520, 1052, 104625, 92075, 137005,
    14119, 145332, 34393, 39369, 150132, 18830, 47684, 46303, 6737, 76842, 18929, 68692, 62900,
    54072, 62951, 18850, 38949, 70729, 167997, 6052, 50375, 135766, 8251, 195614, 26322, 46856,
    31362, 140383, 56278, 124621, 53442, 215543, 164754, 159384, 77020, 188906, 59749, 32942,
    56299, 143695, 174415, 32016, 26346, 104792, 169016, 102125, 62007, 124521, 97216, 35833,
    188886, 72623, 29980, 122687, 121547, 102219, 34991, 109083, 20667, 161855, 92703, 112192,
    140384, 67952, 155521, 24612, 159603, 57074, 32110, 95754, 115941, 23827, 20776, 20332,
    187437, 186704, 41851, 8603, 3139, 66251, 125077, 71403, 54797, 36199, 183828, 69017, 150921,
    77440, 7281, 155589, 119800, 154352, 102183, 30002, 7120, 178305, 166679, 111954, 92676,
    131652, 67067, 92706, 15259, 147933, 148695, 82395, 139389, 47047, 35943, 20723, 124253,
    66306, 135708, 68544, 3088, 59802, 176077, 164868, 109303, 57149, 18198, 161196, 153849,
    51466, 179540, 144500, 47938, 119191, 71051, 27324, 8930, 8945, 166378, 137272, 32947, 174642,
    82209, 170586, 8002, 80028, 73708, 122946, 150635, 125091, 47636, 98932, 66591, 30408, 159417,
    104729, 150716, 102517, 27353, 55092, 177546, 62213, 22264, 221131, 213033, 128745, 16271,
    77544, 157739, 114429, 207847, 106890, 74026, 83228, 61664, 188862, 112707, 158826, 202369,
    50048, 28240, 16290, 10725, 176231, 10742, 198289, 203473, 4213, 217536, 86526, 4294, 189093,
    99745, 144615, 161727, 93875, 99790, 33100, 207009, 198612, 74451, 11128, 86324, 158933,
    158947, 221588, 156536, 115084, 74891, 151976, 217561, 74934, 189199, 95092, 11590, 169951,
    37323, 210430, 220461, 115401, 156614, 120420, 188181, 140176, 121088, 196565, 83857, 50184,
    139621, 94286, 58554, 44502, 125161, 89140, 141121, 94309, 154505, 212712, 192353, 5093,
    94380, 156749, 75384, 165293, 194836, 194856, 221687, 118540, 218875, 133368, 52246, 119129,
    188497, 102986, 107678, 159305, 12156, 189269, 216875, 145344, 100592, 117567, 38122, 188789,
    89559, 59049, 189341, 208980, 156911, 123965, 12499, 189382, 66773, 196299, 152490, 201784,
    199763, 179104, 114567, 65239, 206884, 164347, 144794, 200108, 178280, 52326, 110574, 16807,
    189460, 31424, 100887, 78722, 16830, 139854, 190480, 81429, 197092, 181041, 139131, 78814,
    189507, 76235, 89882, 117783, 196701, 152849, 189525, 129444]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [3, 46031, 55392, 5540, 38715, 46004, 38772, 13565, 81761, 76474, 30717, 76450, 46220, 100,
    17205, 103307, 25492, 18720, 50829, 50880, 13746, 77868, 13865, 46268, 19604, 25926, 97422,
    5804, 266, 87273, 161546, 195417, 154598, 33799, 46064, 54661, 55915, 120858, 154488, 128362,
    153189, 46570, 144408, 297, 19501, 81832, 149295, 5773, 150189, 19742, 819, 22119, 637, 81177,
    921, 72300, 38919, 34472, 72315, 56209, 7707, 108996, 30262, 97681, 62628, 53097, 62417, 5990,
    33526, 38883, 22435, 26089, 29891, 34594, 34348, 67676, 1701, 79229, 167928, 210967, 62117,
    34845, 96976, 90944, 131392, 114130, 79409, 130588, 53465, 161862, 140277, 7970, 57314,
    135713, 36053, 115979, 41861, 119931, 54917, 85785, 63644, 79457, 9315, 124788, 171001, 87481,
    155865, 98528, 73644, 93653, 220446, 221185, 211332, 91114, 138710, 117235, 80088, 37892,
    157995, 143197]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 21528, 33664, 52508, 19472, 97545, 19715, 54059, 76893, 92346, 101250, 56153, 140713,
    56392, 2420, 78340, 61426, 186869, 43684, 104932]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [17178, 33664, 25152, 118845, 110150, 49222, 54059, 76893, 90476, 166029, 92346, 113769, 56392,
    61426, 9341, 114389]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 25152, 140016, 19472, 90781, 101250, 21528, 52508, 33878, 29825, 31532, 141659, 97545,
    134277, 19715, 54059, 92346, 86754, 20579, 186869, 205837]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [33664, 140016, 25152, 110150, 52508, 33878, 31532, 90781, 97545, 61930, 105237, 90476, 86754,
    22841, 9341, 186869, 11559, 81074]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 46031, 46004, 38715, 13565, 30717, 33392, 100, 38772, 110150, 76450, 76484, 49222, 25492,
    17205, 118845, 154598, 5804, 18728, 33664, 50880, 153189, 55853, 97422, 266, 71936, 297,
    19501, 33799, 46064, 153733, 21545, 161546, 46570, 128362, 31532, 31677, 76893, 150099, 39851,
    81177, 31780, 90476, 637, 81832, 150189, 62628, 30118, 1280, 72170, 113847, 18865, 96934,
    96548, 34472, 34594, 6518, 1412, 167928, 126131, 125949, 86754, 198027, 7707, 40190, 108996,
    114130, 7970, 57314, 119885, 115979, 101824, 155737, 35662, 20053, 97681, 921, 46720, 13938,
    72300, 96851, 62417, 5990, 19742, 67676, 46324, 30791, 87388, 51212, 8996, 62117, 34845,
    90942, 82146, 130578, 56748, 112010, 162078, 27420, 82547, 98258, 79400, 85789, 8047, 79457,
    64103, 9314, 9341, 109134, 69031, 98528, 73644, 50692, 37006, 43684, 211332, 62599, 120435,
    202453, 44436, 190213, 37692, 209697, 100285, 172861, 37892, 52237, 102961, 81074, 157995]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [25152, 126, 5540, 103307, 25926, 19373, 141529, 19604, 46220, 13865, 53097, 23556, 55915,
    120858, 72276, 149295, 17447, 22119, 113769, 125827, 61426, 66367, 36053, 55778, 51173, 23928,
    76571, 166029, 150124, 30167, 90944, 79409, 22978, 60054, 176404, 156697, 80088, 172873]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25154, 126, 31518, 38817, 19373, 25428, 141529, 46216, 772, 78268, 55778, 13998, 166029, 72276,
    149295, 39359, 38754, 38857, 17447, 39016, 120858, 125617, 103382, 7337, 90944, 66367, 144175,
    29830, 23928, 60550, 76571, 113769, 191062, 125827, 61426, 94769, 173578, 162612, 57183,
    92728, 37413, 156697, 75797]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [140016, 25152, 5540, 103307, 25926, 81761, 120858, 46220, 97545, 72276, 102135, 51173, 22119,
    34289, 90944, 23526, 1701, 14718, 79409, 162612, 17880, 30262, 10545, 186869, 90351, 104261,
    58392, 176404, 100298, 80088]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [140016, 25152, 19373, 25428, 141529, 46220, 772, 149295, 54199, 97545, 166029, 78268, 81678,
    39016, 125617, 66367, 38754, 23526, 144175, 29830, 34753, 76571, 191062, 125827, 166610, 7355,
    178175, 94773, 25336, 173578, 163145, 20381, 57183, 74916, 58392, 100298]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [45987, 13593, 46031, 5540, 50294, 46010, 140016, 38715, 76474, 25492, 46220, 52508, 46158,
    31532, 50880, 90781, 100, 13692, 266, 154598, 131048, 21545, 76450, 68518, 174765, 61930,
    78172, 61025, 33799, 96732, 141659, 105237, 87273, 22005, 25926, 52903, 39820, 103307, 22119,
    97418, 39779, 130724, 33526, 1199, 134277, 59857, 34348, 67676, 67423, 22841, 20053, 97545,
    72300, 1067, 19715, 38883, 31799, 1599, 30886, 134951, 55915, 1701, 56209, 137254, 92440,
    40592, 20165, 56477, 178517, 20579, 153891, 135713, 66342, 146013, 1939, 115977, 51173, 39748,
    953, 46324, 72217, 46570, 1412, 167928, 51286, 125949, 210967, 86754, 34845, 198027, 77235,
    137098, 122991, 27046, 127320, 67205, 22941, 109210, 161862, 140277, 72911, 82192, 41104,
    60736, 158738, 134521, 98953, 87481, 62182, 155737, 172335, 125514, 93653, 177604, 53877,
    178379, 186869, 156464, 205837, 219627, 211332, 11559, 81567, 83802, 11863, 220507, 123791,
    199439, 100776, 111079, 220356, 45309, 45354, 188006, 189632, 76219, 29471, 77823, 117826,
    84744]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [3, 16, 55396, 13565, 33734, 5804, 18720, 81761, 46268, 19604, 55514, 38772, 29825, 195417, 297,
    81177, 34472, 72315, 637, 35621, 155865, 190051]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [3, 5804, 13565, 81761, 19501, 38772, 30717, 18720, 140083, 46268, 297, 120858, 54197, 53097,
    19742, 38919, 108996, 36053, 46064, 153189, 97681, 921, 22435, 34472, 34594, 72315, 195417,
    637, 34289, 72276, 92383, 114130, 150399, 56748, 9341, 69031, 35621, 73644]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [55396, 17179, 23519, 81761, 46268, 33734, 23526, 18720, 54197, 140083, 76890, 65949, 643,
    209815, 13622, 76441, 46187, 1569, 165137, 19604, 46727, 86587, 19955, 120858, 31765, 7484,
    178128, 105888, 140420, 20909, 67473, 154713, 68186, 83241, 208641]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [17179, 23519, 25428, 297, 81761, 33734, 21945, 23526, 643, 54197, 76441, 13622, 46187, 140083,
    114130, 19604, 46727, 49473, 120858, 67010, 31765, 7484, 67921, 56748, 178128, 3110, 20909,
    61562, 68186, 186798, 143004, 161414, 110052, 152513]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 45987, 50294, 140016, 38715, 33393, 46220, 25428, 25492, 38754, 297, 23526, 49222, 153189,
    81177, 54197, 21545, 266, 31532, 125617, 46675, 55505, 153733, 68518, 140083, 772, 33799,
    19501, 38919, 105237, 135060, 34289, 49473, 22309, 22119, 97545, 34753, 34594, 5972, 90476,
    113847, 22435, 33980, 8996, 137254, 122835, 86754, 134442, 131392, 178175, 114130, 56748,
    3057, 115977, 9276, 30321, 13938, 51173, 96934, 71562, 34724, 1599, 1697, 34845, 125953,
    166610, 198027, 7355, 40190, 108996, 72475, 178517, 22941, 140277, 82192, 162078, 135713,
    41140, 146005, 2604, 64103, 9314, 26867, 164807, 87616, 20909, 40845, 9393, 155737, 98516,
    158092, 50692, 172338, 186798, 211063, 93653, 186869, 88739, 127601, 28455, 90351, 219627,
    4839, 187308, 81567, 144870, 143986, 182398, 161414, 220507, 94321, 52237, 123791, 157995,
    143246]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [46031, 46004, 13565, 30717, 5540, 110150, 76450, 100, 5804, 18720, 97418, 103307, 61930, 25926,
    17205, 46064, 50880, 38772, 141659, 46570, 637, 921, 98624, 90944, 90781, 97681, 62628, 19742,
    34472, 34348, 46324, 787, 1412, 56209, 14718, 77235, 82146, 79409, 130578, 72911, 122701,
    63460, 9341, 69031, 73644, 58392, 83802, 176404, 81074]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23519, 46031, 46004, 13565, 52503, 110150, 18720, 100, 23729, 30717, 17205, 71936, 38772,
    76571, 46570, 31780, 165797, 633, 51212, 134356, 921, 62628, 19742, 34472, 30118, 145972,
    1412, 167928, 80318, 90942, 67921, 130578, 63460, 2517, 25336, 145934, 169092, 106850, 74916,
    58392, 162010, 202453]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23519, 17179, 46010, 141659, 19373, 5540, 23733, 90781, 19604, 31799, 103307, 100, 17705,
    134277, 78172, 33427, 1199, 61930, 22005, 76450, 46158, 13622, 34348, 134951, 741, 21945,
    39748, 1067, 19715, 46324, 46570, 102023, 56209, 167928, 210967, 40592, 67921, 63878, 161862,
    72911, 140772, 110804, 3110, 158738, 164785, 68186, 172335, 176283, 156464, 11863]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [23519, 17179, 13565, 110150, 52503, 30717, 23733, 19373, 100, 29830, 141659, 61930, 731, 33427,
    17705, 59605, 90781, 76703, 46158, 14168, 149426, 741, 134356, 1911, 62628, 31780, 39748,
    105212, 19742, 102023, 56209, 8324, 96639, 40592, 67921, 63878, 72911, 110804, 145934, 150879,
    105598, 172335, 106850, 148517, 123458, 176283, 11863, 170886]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [3, 13565, 17147, 126841, 38754, 110150, 17205, 49220, 103369, 46118, 94634, 96608, 97321,
    153171, 25492, 52503, 46216, 76486, 25428, 78268, 225, 266, 111237, 153733, 297, 31271,
    153189, 71991, 81678, 159352, 187353, 141060, 144175, 29830, 158034, 167827, 19501, 1217,
    81815, 936, 62900, 62951, 60550, 6413, 72036, 90476, 104654, 6137, 119486, 110302, 19536,
    97444, 105237, 125468, 91270, 33980, 55843, 51005, 111528, 125617, 144141, 121722, 718, 78159,
    70918, 39066, 23595, 103327, 105156, 34269, 22328, 149295, 96709, 55505, 659, 62628, 22435,
    970, 110188, 97422, 79202, 34156, 150189, 18865, 34724, 127404, 171055, 6979, 31780, 54804,
    6052, 31723, 34594, 30791, 46303, 49473, 14549, 115564, 59654, 47756, 92560, 95691, 7337,
    41037, 72095, 63325, 92580, 92514, 42080, 33304, 162783, 59716, 47728, 14621, 111680, 161795,
    131138, 32004, 1697, 8996, 103382, 110209, 76927, 144101, 96697, 215551, 18850, 113847, 39935,
    2392, 47296, 102023, 145972, 141741, 134356, 62117, 127757, 126964, 90942, 94769, 112146,
    122856, 86754, 122270, 150540, 87442, 139389, 67973, 119835, 114191, 60024, 97018, 165400,
    26814, 98311, 109134, 103331, 47973, 8827, 163115, 188175, 174096, 80059, 33326, 77497, 24140,
    112137, 35271, 70953, 130603, 150568, 7943, 87642, 115935, 186691, 109221, 69167, 35995,
    68544, 41140, 111835, 63519, 119885, 25336, 187427, 98711, 57149, 82547, 105705, 54260, 53039,
    101832, 30264, 36199, 8047, 125091, 124757, 71414, 82323, 64103, 150826, 145953, 40770, 30321,
    30347, 150865, 40806, 40845, 200829, 114755, 171186, 171109, 134503, 73847, 91698, 105789,
    80587, 61822, 118209, 143820, 41599, 30440, 92676, 82146, 200936, 20625, 140384, 174642,
    125993, 162078, 114867, 140414, 54405, 164868, 115828, 98258, 158223, 163145, 9314, 97238,
    121370, 92740, 150921, 77440, 41430, 22516, 55599, 20938, 140432, 26917, 14888, 73827, 174063,
    102434, 73885, 9393, 145057, 20990, 104729, 150716, 51953, 53063, 54442, 2272, 169148, 149637,
    127954, 202296, 127968, 54156, 109439, 21810, 64368, 93226, 42359, 96428, 145669, 97074,
    188214, 214882, 60199, 149698, 60212, 145162, 57581, 116092, 190932, 64474, 161893, 9833,
    204261, 156047, 186238, 175804, 9874, 199125, 116160, 27681, 124309, 217988, 187602, 16028,
    158571, 187669, 202334, 109530, 57774, 166871, 146504, 198590, 178716, 95584, 95420, 16137,
    221640, 205160, 97136, 16182, 33026, 10432, 159980, 43262, 123306, 146567, 157727, 169500,
    114429, 217511, 50034, 62265, 188345, 156276, 61664, 110750, 151532, 188862, 36873, 36893,
    160031, 106971, 118309, 28190, 163640, 215564, 221662, 10742, 18453, 36992, 136451, 144572,
    186286, 178798, 190818, 189093, 116901, 28401, 88739, 160315, 126644, 4581, 175071, 88819,
    198612, 102838, 28568, 91479, 141352, 188431, 218162, 4670, 158864, 94067, 156512, 89034,
    170789, 58392, 95077, 189185, 95116, 161996, 144300, 170651, 62599, 197473, 210084, 83850,
    162010, 194779, 202453, 44436, 48726, 83901, 44502, 205032, 176920, 141121, 161653, 83947,
    178298, 174038, 96687, 89194, 58663, 190881, 122727, 123740, 100285, 221677, 194856, 18475,
    117290, 84113, 52237, 28905, 85388, 154468, 188497, 188515, 21423, 221972, 188544, 178268,
    129156, 23856, 125198, 29039, 107842, 170185, 221040, 188629, 201680, 12245, 156831, 44937,
    171647, 75632, 37909, 161669, 175989, 109975, 29167, 176988, 117567, 100743, 194974, 174308,
    58995]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -1, 2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [43, 18693, 33664, 19373, 144114, 38715, 46004, 97282, 118845, 25573, 195, 55434, 351, 17340,
    5591, 22309, 141529, 50894, 71936, 31532, 46137, 17310, 18728, 21930, 21605, 19442, 772,
    13623, 46053, 150037, 23928, 80650, 50375, 34520, 130887, 81177, 25892, 25702, 6518, 34393,
    14191, 80504, 166029, 161581, 101396, 72063, 175562, 80208, 61353, 50907, 13938, 96548, 62916,
    54072, 76571, 13998, 39312, 87190, 96851, 5990, 633, 40593, 1574, 34472, 60486, 1280, 23567,
    165797, 144425, 191062, 95306, 1695, 135766, 51212, 26189, 118852, 155589, 167997, 134374,
    69171, 921, 62411, 19742, 68692, 38919, 17462, 76874, 39016, 15527, 72170, 95496, 20109,
    189676, 81474, 80289, 147837, 125820, 155558, 34845, 80318, 174415, 56278, 27361, 124621,
    53442, 161855, 112010, 170586, 1894, 57314, 2604, 66367, 145934, 63976, 197140, 51892, 983,
    145340, 71562, 26089, 122895, 105835, 92601, 155469, 47259, 125949, 114838, 76814, 7707,
    92818, 108996, 56477, 169016, 114130, 95545, 143736, 92703, 162977, 8476, 63429, 2517, 105673,
    51753, 118892, 54768, 63962, 121352, 41851, 109303, 173578, 53490, 164779, 15834, 54787,
    41287, 57183, 3163, 51466, 53574, 69017, 54973, 71022, 153964, 26867, 105598, 159417, 2948,
    98490, 115850, 169092, 42259, 131924, 137691, 159818, 3469, 220308, 174470, 197264, 210529,
    220594, 189023, 178592, 71233, 158576, 106705, 106723, 174221, 191504, 217764, 151593, 203559,
    176231, 43663, 160198, 43828, 91295, 151976, 44465, 77692, 156749, 149805, 118540, 175239,
    162113, 84281, 160773]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [30717, 38772, 62530, 33392, 126, 23746, 38857, 46064, 55717, 141670, 38817, 100, 65891, 55778,
    6737, 110198, 5804, 134150, 46720, 30118, 1309, 54571, 148463, 34056, 92862, 110619, 154598,
    31677, 14119, 76842, 76893, 128362, 137123, 47777, 85874, 56617, 8603, 97681, 72300, 6816,
    29891, 47181, 46751, 46620, 39369, 154640, 92644, 166551, 56573, 35075, 166378, 102125,
    112172, 159461, 161862, 53378, 2567, 3088, 3105, 20776, 47477, 115979, 79400, 51434, 64067,
    2802, 92728, 71178, 42844, 197876, 50048, 88843, 94309, 75384, 190332, 170053, 103010, 75797]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [30717, 38772, 62530, 149, 49640, 33392, 126, 71921, 38857, 23746, 121744, 30725, 38817, 380,
    110198, 54199, 113728, 100, 130811, 53214, 76619, 110619, 154598, 5804, 141138, 14119, 29891,
    76703, 166551, 47777, 85874, 56617, 92862, 55717, 154937, 14157, 6816, 47181, 46751, 162249,
    39880, 137121, 56573, 98046, 119766, 159461, 53386, 141993, 9088, 121326, 139399, 47477,
    24672, 79400, 51434, 96300, 64067, 2802, 47489, 92728, 82663, 110886, 211922, 142422, 197876,
    160067, 50048, 83805, 122484, 190332, 176541, 75797]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [45987, 140016, 38772, 49192, 30717, 46064, 33920, 380, 130774, 141670, 5804, 54199, 6737,
    150132, 100, 46720, 493, 39369, 65891, 14119, 30118, 30743, 76703, 81832, 134150, 29891,
    154640, 49784, 125897, 7561, 1412, 153789, 56617, 166378, 119766, 137272, 141977, 66306, 3088,
    135713, 150611, 20776, 2188, 91724, 98528, 181783, 73973, 197876, 50048, 74916, 94321, 103010]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [45987, 140016, 23729, 141138, 121744, 38817, 33920, 380, 54199, 55717, 19567, 113728, 110198,
    76619, 731, 76703, 104792, 67921, 92862, 143717, 154937, 55800, 130815, 105212, 6117, 136911,
    135207, 105421, 166551, 56209, 153789, 56617, 166378, 119766, 137272, 141977, 9088, 27385,
    121326, 139399, 135715, 23025, 20776, 92728, 102517, 9703, 211922, 97123, 57606, 27810, 10550,
    142422, 120420, 83805, 160571, 170053]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 19373, 19408, 134168, 149, 49640, 25477, 118845, 110619, 351, 136957, 141138, 38817, 17340,
    22309, 141531, 19442, 71921, 54199, 380, 121744, 13623, 50907, 71936, 46137, 61154, 81177,
    17310, 21930, 50894, 31532, 19567, 113728, 18728, 31933, 161581, 127904, 56029, 110198, 6271,
    80650, 150037, 1192, 23928, 95472, 76619, 620, 94690, 104625, 55717, 25892, 25702, 166029,
    101396, 162249, 72063, 6518, 87190, 130833, 62411, 105212, 96548, 547, 76571, 633, 162238,
    154937, 49265, 1574, 60486, 62829, 731, 76703, 191062, 17662, 87322, 105406, 187416, 130815,
    19951, 5990, 134407, 101548, 76874, 38987, 34472, 23567, 60468, 111916, 105417, 166551, 47277,
    56369, 51212, 85874, 56617, 162926, 174415, 87015, 143717, 60073, 919, 19742, 34538, 38919,
    17462, 147789, 15527, 59636, 136012, 72170, 95300, 20109, 2360, 15032, 47283, 128436, 56576,
    90644, 80289, 135766, 56209, 155558, 51571, 125949, 122835, 76814, 80318, 98046, 32878, 40593,
    167997, 27361, 119766, 134374, 103394, 178174, 95545, 105657, 159598, 53386, 82074, 1894,
    121326, 92862, 66367, 63976, 68118, 159417, 169092, 101522, 54652, 983, 134857, 96851, 145340,
    71562, 26089, 39016, 54072, 59692, 92601, 135207, 137121, 111654, 47259, 111723, 147837,
    153789, 72521, 149116, 114838, 86054, 176690, 96639, 14709, 155589, 124621, 114818, 101774,
    26422, 51357, 166672, 143736, 141977, 67921, 131652, 63405, 161855, 20278, 92707, 24595,
    95775, 9088, 2517, 95468, 68024, 139399, 20746, 51753, 36035, 24672, 57328, 63962, 121352,
    173578, 164779, 96300, 64067, 8027, 54787, 57183, 57395, 2802, 159629, 121274, 92728, 15321,
    67315, 47921, 22867, 71022, 105598, 2948, 24799, 73605, 86254, 186164, 110886, 193466, 137691,
    204527, 22211, 220308, 173996, 174470, 197264, 27810, 71233, 95962, 209246, 201481, 179553,
    106705, 91916, 212945, 174223, 191504, 106987, 203559, 176893, 151616, 4170, 216235, 160112,
    93742, 198305, 160198, 160297, 142682, 43828, 10995, 88971, 156536, 11472, 75094, 83805,
    122183, 160571, 79019, 174573, 77692, 122484, 208610, 80083, 140546, 170053, 105061, 130113,
    45126, 160773]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [46004, 144114, 18693, 195, 62530, 126, 33684, 17447, 38857, 130887, 30725, 5591, 140038, 5894,
    119516, 33392, 23746, 150054, 34393, 80504, 131241, 18830, 34520, 53214, 144425, 19777, 766,
    95496, 154316, 148711, 136072, 13938, 1067, 6816, 62916, 22461, 154669, 56573, 189676, 143645,
    176728, 157491, 34845, 131163, 30167, 26398, 103843, 102151, 114130, 159461, 35413, 137474,
    41851, 77411, 51434, 158777, 94891, 189023, 163420, 197876, 151593, 160067, 166236, 44149,
    91295, 58529, 83916, 156749, 143165, 75797]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45987, 50274, 126, 81760, 25172, 62530, 76475, 18693, 38857, 23729, 19678, 130887, 150143,
    33392, 137049, 17518, 46053, 150056, 185970, 14534, 34051, 766, 136072, 55800, 18830, 6816,
    5894, 72315, 22461, 148463, 53214, 86592, 91643, 114059, 154316, 112171, 148711, 36026, 17378,
    5809, 97544, 17398, 62417, 1067, 31080, 134788, 33592, 14170, 71517, 131083, 71387, 25800,
    19777, 87305, 92638, 143645, 26161, 53431, 26353, 78332, 144491, 41702, 35413, 137474, 27160,
    15939, 88167, 122336, 10321, 160067, 58529, 155312, 28787, 83933, 107558, 143165, 75797]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [45987, 144114, 140016, 18693, 76475, 33684, 23729, 25573, 130887, 33920, 34092, 119516, 25800,
    55800, 17398, 14253, 34520, 134788, 14170, 80504, 34051, 95496, 114059, 13938, 18830, 62916,
    71387, 80208, 19777, 92638, 176728, 26189, 155506, 40974, 131163, 114130, 118231, 112010,
    23025, 40747, 36026, 47636, 158777, 15939, 30410, 90617, 9703, 122336, 157908, 58529, 222563]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [45987, 50274, 97289, 25172, 76475, 31670, 17518, 17229, 23729, 78109, 63103, 25618, 14534,
    34051, 150056, 136072, 17378, 14253, 14170, 72315, 22461, 71387, 53214, 25800, 91643, 114059,
    26993, 155707, 90617, 17398, 62417, 1067, 34496, 34656, 134788, 14958, 5859, 33592, 71517,
    131083, 19777, 92638, 125820, 155506, 59917, 26353, 78332, 112171, 41702, 1911, 40747, 27640,
    122336, 95936, 10321, 173931, 28787, 83933, 107558]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [45987, 140016, 49192, 19373, 50330, 70, 25573, 351, 23729, 54199, 139295, 5591, 121744, 22309,
    33920, 380, 31532, 81177, 17310, 22571, 14191, 13998, 39733, 34092, 130133, 731, 56137,
    104625, 34520, 149850, 39312, 54235, 60468, 741, 772, 171094, 39369, 126907, 34578, 136911,
    162238, 97545, 18830, 47684, 97362, 61885, 76703, 38987, 72063, 213663, 105212, 5916, 23567,
    6117, 90786, 72170, 87286, 56209, 80318, 38919, 1574, 191317, 8251, 15605, 114818, 143717,
    15896, 158092, 101522, 49265, 13938, 50375, 71562, 1258, 68692, 34656, 95300, 189676, 7561,
    135766, 51212, 33455, 137254, 125820, 122835, 198027, 56278, 147906, 159395, 131392, 103394,
    114130, 56699, 141977, 67921, 131652, 56748, 147938, 170586, 73708, 2604, 23025, 40747,
    179503, 26867, 3220, 71051, 18253, 9379, 60099, 139942, 104016, 30410, 90617, 169092, 19742,
    101549, 39280, 15032, 51579, 22921, 34845, 176690, 96639, 119766, 103843, 102151, 26422,
    69106, 161855, 159479, 140772, 110804, 35943, 27385, 95468, 135708, 68919, 135715, 9299,
    69017, 47921, 26843, 157483, 8125, 164807, 26884, 69326, 47986, 64233, 93132, 73895, 67339,
    27310, 68601, 56957, 139958, 105598, 159417, 115850, 102517, 86254, 137435, 145100, 181383,
    22211, 69615, 57606, 148091, 158576, 223281, 189983, 172225, 43138, 126422, 214477, 57844,
    203134, 106723, 10550, 213326, 142422, 91004, 211063, 217764, 169561, 167005, 187246, 28455,
    188783, 156536, 74901, 74916, 151976, 183387, 210445, 120420, 186981, 58529, 143986, 170886,
    180666, 170053, 44734, 147163, 103008, 147287, 100482, 172964, 198393, 138848, 85443]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [24148, 35, 18693, 46004, 30717, 13761, 38715, 18761, 141529, 19380, 100, 33393, 150132, 46053,
    68518, 76571, 97573, 195, 130774, 165797, 53442, 71936, 25892, 34393, 30118, 493, 65891, 921,
    130815, 96851, 5990, 34472, 39016, 125646, 633, 7707, 137272, 178175, 112010, 2517, 68003,
    66367, 20776, 159629, 197140, 155737, 98516, 41625, 128745, 160198, 43828, 179744, 37335,
    120435]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 18693, 25148, 154937, 141138, 71936, 195, 103677, 17229, 46137, 18728, 46685, 33684, 17340,
    46053, 21930, 76475, 55717, 25892, 14253, 95450, 175562, 94690, 19567, 76571, 13623, 21605,
    31933, 96548, 161581, 162251, 38816, 17398, 134788, 34472, 60486, 14170, 87190, 130887, 20109,
    128436, 1695, 40593, 159427, 71034, 919, 96851, 31041, 76874, 14944, 125646, 76619, 124707,
    92638, 96795, 47259, 47277, 56383, 155506, 56617, 14709, 7707, 167997, 134374, 143736, 159598,
    112010, 8476, 95775, 121326, 1911, 105673, 51753, 118892, 66367, 159629, 197140, 145087,
    137691, 204527, 97123, 71233, 69958, 95936, 215026, 128745, 160297, 43828, 10995, 11472]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [24148, 32476, 17229, 25148, 103677, 33684, 19380, 50294, 113755, 141659, 13761, 59605, 46053,
    68518, 149426, 97573, 23526, 195, 17362, 130774, 90781, 38816, 65891, 25534, 164679, 162251,
    53442, 84986, 125646, 493, 97503, 92075, 150363, 40592, 33393, 13622, 72300, 17398, 96934,
    19715, 14253, 46493, 136012, 157491, 8324, 1502, 150500, 178175, 40716, 105657, 62167, 78412,
    1911, 68003, 128472, 56932, 2249, 98516, 172335, 172338, 177546, 4480, 217867, 130652, 58255,
    187308]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [54002, 19380, 25148, 17229, 18769, 103677, 71936, 17724, 154937, 14253, 33393, 19715, 90882,
    94690, 6361, 68518, 134788, 131083, 95450, 25892, 17398, 6896, 54570, 25649, 20516, 49676,
    46493, 14170, 149426, 620, 111623, 114059, 178181, 56383, 105620, 38816, 13622, 21930, 19567,
    31933, 125646, 403, 177298, 47277, 50559, 85859, 20278, 64251, 173898, 141531, 919, 130815,
    55448, 34496, 96548, 1052, 72378, 92638, 47259, 128436, 111723, 104753, 8324, 105657, 159598,
    78412, 159458, 77331, 140351, 109271, 105673, 145041, 3110, 128470, 15321, 158384, 51944,
    171183, 47626, 55035, 145087, 48125, 69677, 128197, 27640, 18394, 69958, 126442, 216932,
    215026, 27969, 53079, 213510, 219479, 217867, 130652, 219132, 11472]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [45987, 140016, 19373, 25477, 78109, 50330, 134168, 17229, 76475, 17518, 54199, 13632, 141138,
    38816, 31532, 141531, 19442, 33920, 22309, 121744, 380, 46137, 126907, 13623, 19567, 23729,
    71936, 55717, 136911, 731, 31933, 127904, 95450, 741, 171094, 14253, 111462, 149850, 130133,
    94690, 154937, 25892, 59636, 25618, 90882, 61885, 76703, 105212, 134788, 34578, 131083,
    166029, 90786, 134407, 17462, 14944, 33592, 80504, 161577, 25800, 620, 60468, 55448, 17398,
    96548, 38987, 14170, 71387, 125646, 403, 162251, 76619, 21647, 47259, 56383, 101522, 55800,
    17982, 97545, 19951, 34656, 5916, 1574, 23567, 136012, 111916, 87336, 114059, 166551, 47277,
    128436, 125820, 155506, 80318, 114818, 103394, 143717, 179503, 173898, 49273, 919, 56029, 983,
    61316, 5990, 34496, 1258, 68692, 171084, 95300, 92601, 92638, 15032, 111723, 85859, 33455,
    114838, 56617, 32878, 14709, 150491, 147906, 72422, 101774, 178174, 87015, 114130, 166672,
    159598, 20278, 135680, 40747, 128470, 15321, 137532, 149588, 171183, 9378, 64251, 112084,
    90617, 86254, 130815, 19742, 840, 101548, 153260, 39016, 177298, 59692, 189676, 147837, 51579,
    86054, 176690, 40974, 96639, 121802, 103843, 69106, 135139, 200135, 141977, 105657, 163000,
    159479, 95775, 47045, 9096, 121326, 1911, 135708, 68024, 139399, 145041, 118892, 23025, 2643,
    77403, 33614, 131507, 197140, 79478, 49915, 51935, 57186, 155840, 112077, 60099, 85242, 55035,
    27310, 68601, 15939, 145087, 73605, 169094, 24049, 219831, 22211, 69645, 69677, 96468, 27640,
    71233, 151217, 122336, 126393, 223281, 95936, 88296, 126442, 169392, 216932, 95962, 215026,
    10321, 209246, 213731, 219479, 119344, 159990, 217764, 127542, 148541, 167005, 198305, 160198,
    144611, 160297, 213022, 43828, 10995, 215348, 11059, 117087, 172591, 88971, 184169, 221590,
    11472, 128984, 120354, 196984, 83805, 37481, 212690, 194207, 170884, 170053, 117331, 170111,
    167450, 18563, 198393]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35, 19408, 46158, 49192, 139295, 351, 33684, 17310, 18830, 56137, 149, 17340, 18728, 25573,
    34092, 81177, 87190, 104625, 46685, 34520, 1192, 72170, 56576, 56193, 51212, 15605, 166514,
    71034, 159417, 54652, 13938, 38919, 147789, 76571, 6271, 140333, 20109, 2360, 7273, 7561,
    155558, 122835, 98046, 56278, 143736, 161855, 27385, 41755, 95468, 20746, 66367, 159629,
    67315, 157483, 26867, 105598, 102517, 186164, 106065, 204527, 128745, 156536, 188677, 186981,
    44734]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [50274, 13576, 19408, 31670, 351, 55770, 110619, 92139, 25172, 22571, 31737, 49348, 67694,
    87190, 18728, 46542, 17378, 91643, 17340, 55876, 139253, 111421, 140333, 72277, 63103, 39089,
    66073, 1192, 134951, 71517, 19777, 72170, 56576, 155558, 26993, 131221, 104753, 162926, 33832,
    81177, 68778, 96851, 38919, 49676, 95472, 6271, 105835, 20109, 20516, 135766, 111569, 8258,
    161735, 161855, 95468, 20746, 66367, 92728, 102308, 40799, 71034, 93132, 155079, 155707,
    105598, 49968, 186164, 142325, 153410, 198601, 106705, 128745, 168409, 212263, 11360, 217252,
    173109, 177115, 181323]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [54002, 25148, 103677, 49192, 92213, 70, 139295, 351, 31737, 6361, 17340, 49348, 34092, 139253,
    56137, 17724, 66073, 25573, 81177, 34520, 25649, 140333, 20516, 15605, 896, 6896, 87322,
    111569, 105620, 137254, 122835, 104753, 143736, 78412, 159458, 109271, 66367, 102308, 157483,
    26867, 40799, 48125, 189982, 10211, 27969, 203134]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [54002, 27, 134216, 30734, 139295, 92213, 49192, 31670, 49348, 149, 95472, 91587, 67694, 91643,
    25573, 17724, 139253, 51152, 51208, 66073, 196802, 25649, 81866, 130865, 20516, 56193, 155558,
    33832, 81177, 17378, 38911, 47684, 87322, 56576, 111569, 105620, 122835, 41755, 66367, 90973,
    99126, 102308, 157483, 26867, 40799, 118184, 142325, 189982, 99599, 204985, 212263, 146915]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [24148, 45987, 23519, 17179, 19380, 50294, 5560, 22294, 130724, 33393, 13761, 25428, 50330,
    46158, 18761, 25494, 23526, 17705, 54197, 21537, 17362, 13622, 31273, 130774, 141659, 25575,
    351, 19604, 90781, 126907, 65891, 68518, 76499, 39426, 199050, 167905, 67423, 39820, 165137,
    39371, 19715, 1103, 31041, 38949, 61930, 144137, 119516, 188762, 90763, 6737, 14094, 125468,
    130972, 80506, 14078, 113755, 110309, 92075, 87007, 113810, 56107, 34430, 134849, 121742,
    125774, 49473, 72378, 51013, 51173, 39748, 103770, 31087, 207106, 59636, 72217, 134951, 14932,
    46727, 76842, 96841, 62900, 49265, 23544, 47181, 70729, 22119, 72300, 96934, 9479, 125659,
    85104, 72723, 72767, 34999, 20053, 166618, 24398, 7355, 92405, 178517, 32942, 63068, 102023,
    1426, 92560, 51571, 176698, 56262, 40592, 20546, 97216, 36340, 178175, 31765, 187455, 7462,
    30002, 127320, 178319, 67205, 35903, 95544, 62167, 60710, 140277, 78223, 3044, 146005, 67274,
    9181, 66387, 140105, 176077, 115977, 101915, 50520, 2249, 98476, 27512, 7281, 1498, 125496,
    153870, 102151, 119800, 41673, 67921, 22941, 119438, 56727, 147933, 72911, 115762, 82094,
    115935, 67468, 20690, 1883, 63495, 3110, 60621, 77425, 26843, 148990, 126146, 30321, 3220,
    126109, 73034, 20899, 82566, 8814, 14892, 150647, 101935, 73845, 18306, 40868, 137557, 102506,
    66591, 2930, 87481, 137429, 60168, 77497, 30440, 63831, 55092, 40190, 31880, 111954, 147852,
    63878, 94859, 110804, 140351, 105888, 2129, 26822, 51466, 124624, 41917, 3170, 41430, 87616,
    57212, 92998, 15923, 101971, 134334, 67359, 33326, 172335, 201480, 215799, 187724, 187737,
    155019, 207847, 156266, 216708, 154029, 119023, 187770, 193681, 83249, 110750, 148517, 169542,
    178379, 112707, 77563, 28240, 140681, 4480, 85967, 127601, 140527, 176283, 132938, 11137,
    136741, 93955, 220035, 123510, 107143, 94010, 112819, 132995, 184789, 28717, 74856, 187308,
    37206, 107324, 80980, 155143, 37346, 169956, 145312, 157908, 212593, 143986, 11863, 28791,
    154088, 183444, 178298, 100551, 12277, 113148, 75706, 204671, 189567, 187923, 143168, 31000,
    75882, 218907, 100776, 216088, 197570, 213250, 79827, 140211, 156911, 195621, 12499, 144662,
    117611, 212158, 204059, 201768, 193905, 170919, 187998, 214129, 211010, 144681, 135564,
    157028, 125241, 138963, 129313, 45318, 24999, 194267, 167605, 178074, 188006, 129346, 91540,
    111156, 65555, 181185, 221432, 152863, 122547, 198736, 175475, 108544, 139151, 215428, 66990,
    134073, 45820, 201931, 110594, 108713, 209495, 38621, 108733, 108813, 221570, 29676, 139898,
    124130, 108818, 126812, 188102]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [5580, 49192, 161525, 13593, 17147, 140024, 46174, 52508, 46220, 76474, 76441, 33734, 61025,
    76450, 61040, 29825, 90048, 22309, 29802, 13814, 71955, 103634, 21945, 46053, 34289, 55931,
    124173, 104625, 162233, 145731, 67010, 166421, 187353, 61070, 80183, 22005, 122793, 46570,
    17256, 21605, 1199, 29891, 19955, 52836, 18929, 105237, 149850, 6375, 19042, 72093, 34442,
    34644, 62690, 19826, 193048, 1701, 92440, 125953, 46303, 134277, 34520, 47684, 34753, 46304,
    34393, 61147, 1599, 30886, 135809, 26210, 104792, 114826, 215551, 77235, 22359, 70789, 24612,
    159603, 1939, 20332, 164807, 26899, 8827, 126198, 181639, 3012, 97545, 17526, 31932, 5992,
    164679, 31799, 34348, 26322, 46856, 137272, 102125, 62007, 154356, 20579, 137098, 188906,
    77028, 77044, 122991, 27046, 32947, 92676, 90107, 141848, 144962, 140384, 92706, 155521,
    155547, 147938, 41104, 110839, 66316, 59802, 128472, 141248, 186704, 155885, 82296, 173585,
    25352, 73818, 54419, 47986, 137365, 98863, 110511, 61822, 20413, 161244, 27353, 8945, 54508,
    172338, 77544, 48424, 36765, 106890, 206782, 127630, 177651, 107105, 93997, 48564, 130094,
    50170, 183381, 121076, 81567, 141121, 125344, 220507, 177882, 18534, 50744, 86473, 37909,
    170288, 38114, 220356, 210393, 208641, 45354, 65342, 76219, 29471, 76235, 196701, 45682,
    105131, 129489]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [134828, 18693, 46010, 5540, 81761, 154598, 50857, 13692, 100, 139295, 59577, 33526, 5591,
    103307, 33810, 72121, 33799, 17344, 18850, 1569, 67676, 46324, 62951, 46426, 60508, 6596,
    174765, 14119, 824, 62916, 24369, 34782, 1202, 22471, 177216, 109083, 57074, 32110, 140420,
    97828, 57216, 43387, 115350, 148129, 130510, 199392, 156857, 140627, 220753]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 19373, 18693, 32476, 46010, 5540, 5591, 100, 159352, 14119, 33810, 90883, 741, 33799, 14191,
    72121, 72063, 56748, 23733, 6052, 50375, 46324, 62951, 140083, 97503, 119732, 109083, 57074,
    102517, 83865, 199439]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [134828, 19373, 18693, 46010, 5540, 153572, 13537, 19494, 5665, 13692, 50857, 130867, 113762,
    140045, 171677, 23733, 46324, 1202, 165797, 25674, 46426, 17344, 14119, 824, 24369, 34782,
    6596, 171055, 22471, 177216, 67878, 15774, 95468, 56858, 15411, 148129, 94217, 170013, 199392,
    156857, 109955, 140627, 65541]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [5489]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 19373, 49192, 17147, 140016, 46174, 46220, 5591, 22309, 23733, 39733, 76783, 97503, 60468,
    6271, 171055, 772, 139295, 145731, 96732, 741, 59605, 72093, 14191, 72121, 153733, 90016,
    71955, 68692, 105237, 140083, 149850, 72063, 122835, 1599, 72193, 130825, 187267, 6052, 50375,
    46493, 18929, 15605, 46856, 72392, 144101, 26605, 104792, 215551, 141848, 56748, 24612,
    159603, 128472, 97545, 1052, 157491, 198027, 137272, 102125, 62007, 94773, 69106, 166679,
    140384, 147938, 140772, 170586, 82233, 51703, 85944, 90189, 95468, 1911, 73708, 77365, 41140,
    67253, 1939, 20027, 9314, 15341, 97039, 25352, 73818, 131570, 15896, 98361, 93132, 73885,
    57233, 30410, 150716, 102517, 86254, 22388, 8945, 172338, 211115, 177546, 77544, 211063,
    58008, 116673, 118309, 167005, 161727, 4610, 107263, 156536, 89034, 80964, 213771, 44328,
    120420, 157892, 160630, 141121, 154505, 186992, 220507, 44833, 182497, 107842, 86473, 143246,
    38122]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32476, 76441, 76450, 33734, 100, 90048, 153189, 50309, 25826, 159352, 14119, 104625, 195,
    21605, 162233, 33810, 21945, 187353, 113847, 14168, 78172, 22005, 6137, 46570, 97996, 17256,
    33799, 81177, 134277, 62916, 46304, 57074, 20332, 13812, 29802, 46303, 5992, 34520, 1199,
    31799, 34348, 62951, 61147, 87273, 90883, 210967, 26322, 166378, 26346, 154356, 114130, 20667,
    144962, 124253, 158738, 20413, 161244, 181639, 27353, 93653, 165766, 198612, 127630, 93997,
    83630, 74891, 81567, 83865, 221501, 38087]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [5489]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [5489]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [5489]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [5489]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [5489]
private theorem eq55 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [5489]
private theorem eq56 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,3,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,1,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,3,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,1,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-1,2) (1,1,0) R09.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 19 dirs17 dirs19 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo1.R09.PosZ
