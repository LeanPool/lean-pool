/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R09Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R09.PosZ
/-- Packed bitset 0 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask0 : Nat := sunMask% [
  "fff1fd9ff3719ff1f19ff9b9dff131fff575bffbbf9ff131ffffff9ff1319fffb99ff135fff133dff135ff",
  "fff19fff35ffffffdff3f9bff33f9ff1b1ffd5fd9ff311bf33f3bf15119f1111ffffffbffb339f511g19/9",
  "f9999ff9999df1315ffffff9f1f15ffffffdf75d5bfff3fdf5111ff91ff9ff3319f11f19f1131ff5f39fff",
  "57ffffbbb9f1335ffffff9f31f19fff339f1139ff1131df1135ff1f33dfdg14/dbf333f9ff131ffbffb9ff",
  "f15df5ff5df9fd99f1f11ff5f57bfff339fff11ffffffbf3f119fff159f1f11ff1f11ff5f55ff5f91bf1f9",
  "5g10/11bf3f7fdf1f13fff1f9fff31ffff1f19ff531dff555fffdddbfff779ff111ffffff9ff1919ff313f",
  "ffffffff115fff135ffff11dfff55ffffffdff111ffffff9ff11fffffff9ff3519f91f59f15599ff9d9ff5",
  "557bffb73df5555ffffffdf3151ffffff9f1151ff1351df9155ff3f59bf3f77ffffffdf3151bf337fff195",
  "1fff5ffdff75fff77ffdf555g17/7fdf5f5fffffffdff55fdff7ffdf555fffd55fdf55dfffdfdfdfdf5fff",
  "ffffdf757fff777fff777g127/9ff3119ff9f99ff111ffffffff5555fffbb39f1111ffffff9f31139ff711",
  "ffffffff3333fff3b7ffffff9f1f15ffffffdf3911ffffff9f9157fff5ffffffff9ff1f19ff1119ff111ff",
  "f575ffffff9ff153ffffff9ff9119ff3119ff111ffff19dff91fffff11bfffb7ffffffdfff11bff33f9ff1",
  "19fffffffff719ff55f9ff151fff15f9g10/7bffb51dffffffff373bffffffff15f9ff1d59ff151dffff99",
  "g14/353dff373fffdf9dffffff9ff3359f31f59f3115bf31f5ff755fbffb379f711dffffff9fb99d9ffb15",
  "df31f5ffffffdf311fff3f159fff15ffffffdfb99fff333fff7115fff1f9bfffb39f9ff9ffb3b3df5191ff",
  "55d5bffbb39ff191ffffffdf39919ff3f3bf1f91ff1f91df1195ffff919f1f95ffffffdf31b1bfbbbf9ff1",
  "91ffbfff9fff159ffff59f1f159f1f15ff5f55ffff379f3ffdffffff9f3f15ffff37bf3f37ff1f15ff1ff5",
  "ff1f159f1f15ffffffdf3f17bfff3f9f5f15g122/9bf9ffffff9f9bffbf5f919ffff1ff5dd5fffffb9f1b9",
  "1ffffffbf39919ffb919f1991fffbb3df1995ffdf999f5f95ffffffdf3991ffffff9f3f99ffdfffdff7f7f",
  "fffffdfddffdff5d7ff5fd7fffff7df55dfffffffdf7ffffff7f7df5ddfff55d7df55d7ffdfdfdfffd7fff",
  "fffdf75d7ff77ffdf55d7g12/9f11f3dff5579f1113ff5557bffb339f1113ffffff9f3f13dff75fdf5557f",
  "f1113df1f1fff9f1bbf3f3fffffffdf3153bf333fff5557ffd9f99fff119f51f19f51119f5f93fff5f5bff",
  "b33dff111ffffff9f751f9ff3119f5131ff71ffdf5115ffdf99bf7f37ffffffdf7555bff33fffffffff99f",
  "99ff3bf9f11f1ffffff9f13b3ff55f5fffbf3fff1f1ffffff9f71bf9ff3b3df55f5fff9f9df11b5ff1fb19",
  "f1g11/31b1ff77ff9f15b3fff1f99ff3919f51f3df55d59f5991ffddddfffff79f5591g12/9ff3919f5191",
  "ff5191df51b5ff7f91g12/df71f1bf7fbf9f5191ffdffddfff55df5ff5g14/5fd5ffff77df5f55ffffffdf",
  "7f75dfffdddf5f55ff5f55df5f55ff5f55df5f55ffffffdfff5dffff7fffdfddffd9fbffffff9fdbfbbf73",
  "339f5113fffddfbffb3f9f5f17ffffff9f711ffff313bf5153ffd99bdfd99fff5f1f9f5f57ffffffdf7713",
  "bfffbf9f5113g120/"]

/-- Packed bitset 1 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask1 : Nat := sunMask% [
  "fff1fd9ff3719ff1f19ff9b9dff131fff575bffbbf9ff131ffffff9ff1319fffb99ff135fff133dff135ff",
  "fff19fff35ffffffdff3f9bff33f9ff1b1ffd5fd9ff311bf33f3bf15119f1111ffffffbffb339f511g19/9",
  "f9999ff9999df1315ffffff9f1f15ffffffdf75d5bfff3fdf5111ff91ff9ff3319f11f19f1131ff5f39fff",
  "57ffffbbb9f1335ffffff9f31f19fff339f1139ff1131df1135ff1f33df5g14/dbf333f9ff131ffbffb9ff",
  "f15df5ff5df9fd99f1f11ff5f57bfff339fff11ffffffbf3f119fff159f1f11ff1f11ff5f55ff5f91bf1f9",
  "5g10/11bf3f7fdf1f13fff1f9fff31ffff1f19ff531dff555fffdddbfff779ff111ffffff9ff1919ff313f",
  "ffffffff115fff135ffff11dfff55ffffffdff111ffffff9ff11fffffff9ff3519f11f59f15599ff9d9ff5",
  "557bffb73df5555ffffffdf3151ffffff9f1151ff1351df1155ff3f59bf3f77ffffffdf3151bf337fff195",
  "1fff5ffdff75fff77ffdf555g17/7fdf5f5fffffffdf755fdff7ffdf555fff555fdf55dfffdfdfdf5f5fff",
  "ffffdf757fff777fff777g127/9ff3119ff9f99ff111ffffffff5555fffbb39f1111ffffff9f31139ff711",
  "ffffffff3333fff3b7ffffff9f1f15ffffffdf3911ffffff9f9157fff5ffffffff9ff1f19ff1119ff111ff",
  "f575ffffff9ff153ffffff9ff9119ff3119ff111ffff19dff91fffff11bfffb7ffffffdfff11bff33f9ff1",
  "19fffffffff719ff55f9ff151fff15f9g10/7bff351dffffffff373bffffffff15f9ff1d59ff151dffff99",
  "g14/353dff373fffdf9dffffff9ff3359f31f59f3115bf31f5ff755fbffb379f711dffffff9fb99d9ffb15",
  "df31f5ffffffdf311fff3f159fff15ffffffdfb99fff333fff7115fff1f9bfffb39f9ff9ff33b3df5191ff",
  "55d5bffbb39ff191ffffffdf39919ff3f3bf1f91ff1f91df1195ffff919f1f95ffffffdf31b1bfbbbf9ff1",
  "91ffbfff9fff159ffff59f1f159f1f15ff5f55ffff379f3ffdffffff9f3f15ffff37bf3f37ff1f15ff1ff5",
  "ff1f159f1f15ffffffdf3f17bfff3f9f5f15g122/9bf9ffffff9f1bffbf5f919ffff1ff5dd5fffffb9f1b9",
  "1ffffffbf39919ffb919f1991fffbb3df1995ffdf999f5f95ffffffdf3991ffffff9f3f99ffdfffdff7f7f",
  "fffffdfddffdff5d7ff5fd7fffff7df55dfffffffdf7ffffff7f7df5ddfff55d7df55d7ff5fdfdfffd7fff",
  "fffdf75d7ff77ffdf55d7g12/9f11f3dff5579f1113ff5557bffb339f1113ffffff9f3f13dff75fdf5557f",
  "f1113df1f1fff1f1bbf3f3fffffffdf3153bf333fff5557ffd9f99fff119f51f19f51119f5f93fff5f5bff",
  "b33dff111ffffff9f751f9ff3119f5131ff71ffdf5115ffdf99bf7f37ffffffdf7555bff33fffffffff99f",
  "99ff3bf9f11f1ffffff9f13b3ff55f5fffbf3fff1f1ffffff9f71bf9ff3b3df55f5fff9f9df11b5ff1fb19",
  "f1g11/31b1ff77ff9f15b3fff1f99ff3919f51f3df55d59f5991ffddddfffff79f5591g12/9ff3919f5191",
  "ff5191df51b5ff7f91g12/df71f1bf7fbf9f5191ffdffddfff55df5ff5g14/5fd5ffff77df5f55ffffffdf",
  "7f75dfffdddf5f55ff5f55df5f55ff5f55df5f55ffffffdfff5dff7f7fffdfddffd9fbffffff9fdbfbbf73",
  "339f5113fffddfbffb3f9f5f17ffffff9f711ffff313bf5153ffd99bdfd99fff5f1f9f5f57ffffffdf7713",
  "bfffbf9f5113g120/"]

/-- Packed bitset 2 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask2 : Nat := sunMask% [
  "fffbffbffffbbffbg38/bfffffbg14/bg13/bg36/dfffddbg11/dg41/9fffdfffffddg17/dffffffdffffd",
  "bg14/bffbfffffbffbg23/bg14/bfffffbfffffbg44/bg14/dfffdfdfffffdfffffffffdfffffdg25/dg28",
  "/bg40/dfffffffdfffffdfffffffffdg19/bfffdffffbg11/bdg17/dfffffffdffbdg22/bdg10/dg17/bg1",
  "7/dg11/ddffffbdg28/9dffffbg18/dg46/ddg35/dg277/dffffdffffffdfffddg28/dfdfffffdfffdg18/",
  "dg12/dfffdbg39/dfdg26/bg11/bdffffbg14/9g15/dfdffbg15/9ffffdffbg14/dg33/bfddfbg11/bffff",
  "fbg17/bbffffbbg11/dg23/dddffffddfffbfbg14/bddffffbffffbfffffffdfffbffffffff9g14/bbfbg1",
  "4/bfffdfffffbg41/dg11/bg13/bfffffbg194/bg12/bfffffdfffffbg28/dffffffdffbf9g30/dffdffdf",
  "fddfffffdg19/dg20/ddg17/dfffffffdfffdg28/dffdg15/dg19/dg11/dffdffffffdg28/ddg16/9ffdff",
  "ff9dffffdffffffdfffdg10/bfbg12/dffddfdffffdfffdfffff9g13/9g21/bg17/bffffb9fdg17/dfffbf",
  "bg15/dfffffbg11/9fdffbg23/b9g17/dg11/dffdffdffffffdfffffdg25/9fffffbffffffffddg49/dfff",
  "fddg22/dg18/dfffffdffffddg28/dg27/dffffffffdg11/dffdg26/dffdg11/dg32/dg137/"]

/-- Packed bitset 3 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask3 : Nat := sunMask% [
  "ffffffbg47/bfffffbg14/bg54/dg115/bg32/bg14/bfffffbfffffbg44/bg152/dg33/dffffbg11/bdg25",
  "/dfffdg22/bdg10/dg17/bg17/dg11/dfffffbdg28/9dffffbg18/dg47/dg35/dg277/dg11/dfffdg29/df",
  "ffffffdg35/dfffdg40/dg40/bdg35/dffffbg15/bg56/bffdfbg17/bg18/bffffbg36/ddg10/bg16/bdff",
  "fffbg12/dg27/bbg16/bg51/dg11/bg19/bg213/dfffffbg35/dffbg35/dffdffddg25/dg20/ddg17/dfff",
  "ffffdfffdg28/dg53/dffffffdg28/ddg41/dg10/bg17/ddg10/dfffff9g35/bg17/bfffffdg23/bg17/df",
  "ffffbg11/9g28/b9g74/bg71/dg41/dfffffdfffffdg56/dg20/dffdg26/dffdg182/"]

/-- Packed bitset 4 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask4 : Nat := sunMask% [
  "fffbffbffffbbffbg38/bfffffbg14/bg13/bg40/ddg58/dffffffdg17/dg11/dg15/bffbfffffbffbg23/",
  "bg14/bfffffbfffffbg44/bg152/dg33/dffffbg11/bdg25/dg26/bdg28/bg30/dffffbdg29/dffffbg18/",
  "dg47/dg313/dg11/dfffdg29/dfffffffdfffdg31/dfffdg123/bg15/9ffffdffbg14/dg33/bfddg13/bff",
  "fffbg17/bbffffbbg36/ddg46/dg12/bg15/bg16/bfffdfffffbg67/bfffffbg207/bfffffdfffffbg28/d",
  "ffffffdffbfdg36/dfffdg25/dg21/dg17/dfffffffdfffdg89/dg29/dg16/bffdffffddffffdffffffdff",
  "fdg10/bg14/dfffdfdffffdfffffffffbg35/bg17/bg53/bg11/bfdg27/bg42/dg31/9g65/dffffddg41/d",
  "fffffdffffddg107/dg185/"]

/-- Packed bitset 5 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask5 : Nat := sunMask% [
  "g54/bg20/bg120/dg82/bg14/bg11/bg44/bg36/dfffffdg109/dfffffffffdg19/bfffdffffbg11/bdg17",
  "/dfffffffdffbdg52/bg65/bdffffbg66/dg35/dg277/dg11/dfffdg29/dfffffffdg35/dfffdg81/bg41/",
  "bg72/bffdg19/bg18/bffffbg37/dfffffdffffbg23/bg12/dg27/bbg16/bg51/dg31/bg219/bg38/bg38/",
  "dfffdg25/dg21/dg17/dfffffffdfffdg89/dg29/dg52/bg71/bg47/bg23/bg11/bg28/bbg42/dfffffdg3",
  "1/bg65/dg41/dg11/dg65/dg11/dg29/dg185/"]

/-- Packed bitset 6 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask6 : Nat := sunMask% [
  "fffbg50/bg20/bg114/dffffffdg17/dg11/dg15/bg35/bg14/bg11/bg44/bg287/bg30/dg35/dffffbg66",
  "/dg35/dg277/dffffdffffffdfffddg28/dfffffffdfffdg18/dg12/dfffdbg80/bg41/bg38/dg33/bfddf",
  "bg11/bfffffbg17/bbffffbg37/dg10/bfbg21/bffffbfffffffdg12/bg14/bbfbg14/bg51/dg25/bfffff",
  "bg194/bg24/bg38/bfbg36/dfffdg25/dg21/dg17/dfffffffdfffdg89/dg29/dg16/bffffffffdg11/dg1",
  "4/bfbg12/dg10/dg23/9g21/bg47/bfbg21/bg11/bfdg26/bbg42/dg37/bfffffffffdg55/dg41/dg10/dd",
  "g65/dg11/dg29/dg47/dg137/"]

/-- Packed bitset 7 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask7 : Nat := sunMask% [
  "ffffffbffffbbffbffbffbg32/bffbffbffffbffffbffffbfffffbbffffffbg15/bfbffffffbffffbfffdf",
  "dbffb99bfbbffbfbdbfdg11/bffbbbg26/bfbbffb9bdffbbg10/bffdffffffdffdddffffbffffffbfffbff",
  "bfffffbfbbffffbbg17/bbg13/bfffffbffffbffffbbfffbbfffbbbg27/bbbfbffffbg249/bdffff9g12/d",
  "dfffffffffbg17/ddg16/bddfffbfffffffdg15/dddfffbg14/dg47/dfffdfdg311/9fffffffffbfdfffdg",
  "25/9fff9fbfffffffffbbg10/9ffffffbg12/dfff9bffffffbg15/9g11/bg45/bfffffffdg27/bdbfffbfb",
  "g13/9fffbd9ffbffbffbbffffffdg33/bfdg15/bfffffffdffffddfffffffffbbffffbbg10/df9g22/ddg1",
  "0/bbg15/d9ffffffbffffbbffff9dffff9ffffffbfffffdg10/bbg11/bffffffdffffdffffffbfbfbfdfff",
  "dg29/9fffffffffbfbfffbfddffbfffffbffdg18/bfffffbg137/dfffffbg22/bg12/bffd9fdfffffffbfb",
  "fffffbffffbg12/ddfffffffffbbbg30/dfffffdfffdg25/dg21/dfffffdg11/dfffffffdfffdg136/9f9d",
  "fff9ddff9ffdff9bfffffdg10/bbbg12/dffd9fdffbf9ffffbbfffffffffb9ffffffbg21/bbg12/dfffbg3",
  "1/bg15/9g17/9fdfffbg23/9fbg11/bfffdf9g12/dffdffffffddg30/9g14/d9dg11/9g29/bffffffdffff",
  "ddg41/dfffffdffffdg11/dg24/dffffdg15/9ffffffffdffbfffffbbfdfffdg10/bg14/dffddffffbg17/",
  "b9g19/dfff9fffffbffffbg122/"]

/-- Packed bitset 8 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask8 : Nat := sunMask% [
  "ffffffbffffbbffbffbg35/bffbffbg14/bffffffbg47/ddffbbffffbfbfdg11/bffbbg34/bfdg17/dffff",
  "ffdffffdffffbg10/bffbfffffbffbg23/bbg13/bfffffbfffffffffbbg10/bg28/bbg257/dg17/dg10/bg",
  "18/dg16/bdg29/dffffbg66/dg313/dg11/dfffdg29/dg43/dfffdg23/bg11/bg89/bg13/9fffbdg17/dg3",
  "3/bfdg39/bbffffbbg35/ddg40/bbffffddffffbg23/bg19/dg11/bfbfbfdfffdg41/bfffffdfffbg213/b",
  "fffffdg34/dfffffffffbg32/dfffffdfffdg25/dg21/dg17/dfffffffdfffdg136/bffdfff9ddfffffdff",
  "fbfffffdg10/bbg13/dfff9fdffffdfffffbg10/bg28/bbg64/bg17/bfdg27/bg32/dfffffffffddg30/9g",
  "15/ddg48/dffffddg41/dfffffdffffdg36/dffffdg24/dg227/"]

/-- Packed bitset 9 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask9 : Nat := sunMask% [
  "ffffffbffffbbffbffbg38/bffbfffffffffbffffbffffffbg22/bg20/bfff9fffbbffffffffdg11/bffbg",
  "35/bg26/dfffdfffffbg395/dg10/bg18/dg119/dg313/9g11/dfffdg25/dfffdfbg10/bg30/dfffdg23/b",
  "g93/bfbfffffbg17/bdg17/dg33/bg30/ddfffffffffbbfffffbg12/dg22/ddg28/9g17/ddffffbg12/dg1",
  "0/bg19/dg11/bfffffdfffdg41/bfffffdfffbg27/bg149/bg76/dg42/dfffffdfffdg25/dg39/dfffffff",
  "dfffdg136/bf9dfffbfdfffffdg20/bg14/dfffbg11/bbg10/bg29/bg12/dg71/dg47/bg12/dfffffffffd",
  "dg30/bg15/ddg165/bffffffffdg26/bg23/bg38/dfffffffffbg127/"]

/-- Packed bitset 10 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask10 : Nat := sunMask% [
  "g12/bffbffbffbg35/bffbfffffffffbffffbfffffbbg49/bfbbffffbfffdg45/bbfffbfdffbbg13/dffff",
  "ffdffffdffffbg10/bffffffffbfbbfffffbg17/bbg19/bfffffffffbfffffffffbbbg28/bbg286/bg18/d",
  "g22/bg24/dffffbg380/dfffffffffbfdfffdg29/9g11/bg11/bg19/dfff9g35/bg45/bg41/bfbg36/dg33",
  "/bfdg15/bg23/bfffffbg13/dg22/dg11/bg35/ddffffbg12/dg10/bg31/bfbfffffffdg29/dg17/dg175/",
  "dg28/bg18/dg20/bg23/bfbg30/dfffffdfffdg25/dg21/dg17/dfffffffdfffdg136/bf9ffffffdfffffd",
  "ffbbfffffdg10/bfbg12/dfff9fdffffdfffffbfffffffffbbg28/bbg12/dg35/bg15/bg17/bfdfffbg23/",
  "bg19/9g12/dfffffffffddg30/9g15/ddg54/dg41/dfffffdffffdg36/dffffdg24/dg11/dfffdg25/dfff",
  "dg43/dfffdg133/"]

/-- Packed bitset 11 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask11 : Nat := sunMask% [
  "g12/bffbffbffbg35/bffbffffbffffbffffbffffffbg24/bffffffbffffbg14/bbffffffffdg11/bfffbb",
  "g26/bfbbfffbbg15/bffdffffffdfffffffffbffffffbfffbffffffffbfbbfffffbg18/bg19/bfffffffff",
  "bfffffffffbfbg29/bfbg260/bg12/ddg28/dg433/dg11/dfffdg25/dfff9g11/bg11/bg19/dfff9g81/bg",
  "35/bfbfffffbg25/bffbfffffffdg33/bg30/ddfffffffffbbfffffbg12/dg22/dg11/bg35/9dffffbg12/",
  "dg10/bg31/bfffffdfffdg47/dg37/bg137/dfffffbg22/bg16/bfffffffffbfbfffffbg17/ddg10/bbg30",
  "/dfffffdfffdg25/dg21/dg17/dfffffffdfffdg136/bf9ffffffdfffffdffbg18/bbg12/dfffbffffbfbf",
  "ffffbg10/bg29/bg12/dg35/bg35/dg29/bg11/bfffffbg12/dfffffffffddg30/bg15/9dg41/bg132/dg2",
  "27/"]

/-- Packed bitset 12 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask12 : Nat := sunMask% [
  "g54/bfff3fffffbbg10/3bg12/bfff3g39/7fffffff5dffff7g47/99ff7f7fffffffff7ffdg11/dffff3g1",
  "9/dffffdffff7dffff7dg10/bbg12/9g10/bg11/dff7f7g24/dff3f3g29/dfffff5g29/3fffff1g11/5g11",
  "/bfffffbg11/9fffff7g159/7ffffffffbg44/3ffbg14/bfdbff3g23/7fffffffdg35/5g17/dfff7ffffff",
  "fdfffffdg15/7g141/dg21/dfffffbg17/bfffffdg11/bbg16/9fffffffdfff9bg24/dffffdffff5fdfff5",
  "dffff7g23/1fffff1g11/19ffff7fffff9dg12/dfff9fffff3g21/7ffdffff7g35/3g15/bf7bff7fffffff",
  "bbg17/dff3fbg21/7fffffff5dfffffdff7f5g29/5dg38/bfffff3g37/dfff7fddffffbbg23/bg10/9g11/",
  "9bff3fbfffffffffbfbbg14/bg51/9g31/bg15/dg149/dg19/7ffffffffbg23/bg24/bg16/bg36/dfffdff",
  "f7g21/dg21/dg17/dfffffffdfffdg35/7g11/5fbfffbg23/5fffffffffbf1fffff7fffff9fffbf3ffffff",
  "fffbfdfbfbf3g21/7ffdg23/bg23/9g14/7ffffffffdff7g14/dg14/bff9g29/dfffffbg22/bbg11/9ff7g",
  "23/bfbfff7g21/dg11/dfffdfffffdg41/bg11/dg23/bg19/dffffdg14/7ffdg18/dg10/dg11/dffffffff",
  "7f7fff7fffffffffdffffdg24/dfffffffff7fdfff5fffffdg19/dfff5g27/7fdfff7f5fffffffdfffdg13",
  "3/"]

/-- Packed bitset 13 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask13 : Nat := sunMask% [
  "g196/dg153/bg37/dg47/dg29/dg239/dg71/dg313/dg11/dfffdg29/dfffffdg37/dfffdg123/bg157/df",
  "ffffdg41/dg27/bg17/bg51/dg31/bg15/dg281/dfffdg25/dg21/dg25/dfffdg47/dfbg27/dg11/dg29/d",
  "fbfbg131/bg101/bg39/dfffdfffffdg97/dg41/dg77/dg11/dg29/dg185/"]

/-- Packed bitset 14 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask14 : Nat := sunMask% [
  "g54/bg22/bg119/9g17/dg11/dffffbg47/bg13/bg55/bfbg35/dg29/bg17/dg17/bg11/9g239/dg71/dg3",
  "5/dg277/dffffdffffffdfffddg28/9g18/9g11/dg12/dfff9g30/dg56/bffbg29/dffbfbg36/dg35/dg38",
  "/bfffffbg37/dfffffddffffbbg34/dg27/bfbbg14/bg51/9g31/bg15/dg149/dg28/bg65/bg36/dfffdg2",
  "5/dg21/dg17/dfffffffdfffdg47/dfbg37/bfdg15/bfbg11/dfbfbfbg48/bg23/dg59/dg29/dfffffbg35",
  "/9g26/bg43/dfffffdg97/dg22/dg18/dg10/dg11/dg54/dg11/dfffdg25/dfffdg43/dfffdg133/"]

/-- Packed bitset 15 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask15 : Nat := sunMask% [
  "g54/bfff7g17/7bg12/bfff7g39/7fffffff7fffff7g48/dg29/dffff7g19/dg41/bg55/7g31/dfffff5g2",
  "9/7fffff5g11/5g29/dg174/bg64/dbg26/7fffffffdg35/5g21/7fffffffdg163/dg51/dg37/dfffdg25/",
  "dffffdffff5fdfff5dg28/5fffff5g11/7fffff7fffffddg12/dfffdg27/7ffdg40/7g17/7bff7ffffffff",
  "bg17/dg34/7g41/7g83/dfff7fddfffffbg46/dbff7g14/bg66/bg47/dg281/dfffdfff7g69/dfffdg35/7",
  "g11/dfbg27/5g11/5fffff7fffffdfffff7g13/bfff7g21/7ffdg23/bg23/dg14/7g11/7g32/bg29/dffff",
  "fbg35/bff7g29/7g21/dg11/dfffdfffffdg53/dg48/dg17/dg29/dg11/dffffffff7f7fff7g39/dffffff",
  "fff7fdfff5g29/7g27/7fdg151/"]

/-- Packed bitset 16 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask16 : Nat := sunMask% [
  "g54/bfff3g18/bg16/3g39/7fffffff7fffff7g47/bdff7g11/7g14/dffff3g19/dffffdg11/dg10/bbg12",
  "/bg22/dff7g26/dff7fbg29/dfffff5g29/bfffff3g11/5g17/bg11/9fffff7g159/7ffffffffbg44/7g19",
  "/dbg26/7fffffffdg35/5g21/7g171/dg89/dg29/dffffdffff5fdfff5dg28/1fffff3g11/b9g11/dg12/d",
  "fff9fffff3g24/dg40/7g17/7bg29/dg34/7g11/7g29/7g83/dfffffddffffbbg34/9g15/7g13/bbg66/bg",
  "197/dg19/7ffffffffbg102/dfffdfff7g69/dfffdg35/7g11/5fbfffbg23/7g11/1g17/3g13/bfff3g21/",
  "7g26/bg38/7g11/7g62/dfffffbg22/bg12/9ff7g25/bfff7g33/dfffdfffffdg77/bg39/7g53/7fffff7g",
  "39/dfffffffff7fdfff5g29/5g35/7g145/"]

/-- Packed bitset 17 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask17 : Nat := sunMask% [
  "fffffdffffff9ffff99g16/dbfffbfffffb9ffffffdffffdg17/bffffbffffffdffffbdg18/bffffbffdff",
  "dffffffbfbffbffdfdfdffffdg12/dfdfdg27/df99ffbg11/9fbdffffffdfffffffffbffffffbg12/bf9ff",
  "fbfdg19/bfbf9g15/bg13/9fbfffbfbg25/bfbfbfbg257/9ffffdg16/dfffffffdfffddg11/dg29/dg12/d",
  "fffddbg29/dfdfdg21/dfdg39/dfffffdg279/dfffffffffdfdfffdg25/dfff9g17/bg25/dfff9fffffbg2",
  "1/dff9ffdg20/bg35/9ffbfbffffffdg14/bfbdffbfbg19/9fffff9fffdffffffdffffdfffffff9fffddff",
  "ffffdfffddg34/ddffffffdfffdg18/dffffffff9ffdg10/dfffdfddffffbfffff9dg11/dg16/9fffffbff",
  "fffffffbffdffffffffbfbdg14/bg15/9fdfdfdfffdfffdfdfffffffdg11/dfffdg15/9fdg27/bfdffffff",
  "fbg137/9f9fffffdfdfdg16/b9f9fdbg10/9ffffffbg10/bbg16/dg11/bbffffffffbffbffdg15/dfdfffd",
  "fffdg25/dg19/dg19/dfffffffdfffdg31/dfffdfffffffffdfdfbfffbf9fff9g27/9f9fffbfbfff9fffff",
  "bfbfffffffffbfdfbfbfbfffffffffdff9ffffffdffffbdfffdfdfffdffffffdfffffbg12/dfff9ffffffb",
  "g16/bfffdfffffffbfffffffdfffdfffffbfffffffffdffdg18/dfffffffdffdfffffbg12/dfffbg18/9ff",
  "bfbfff9ffdff9g11/bfb9g17/9ffffff9fdffbdfdfdfffffddffdfddffffff9fff99g12/bg13/dfb9ffffb",
  "ffffffdg12/dffffdbfffbffffffbg132/dg11/dfffdg13/dg11/dfffdg17/dg17/dfffffffdfffdg133/"]

/-- Packed bitset 18 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask18 : Nat := sunMask% [
  "g12/bg64/bffffbg42/dg11/bg58/b9ffbg11/bffdg16/bg19/bg27/bg39/bfbg27/bfbg353/dg385/dg11",
  "/dfffdg29/9g17/bg25/dfff9g93/bg29/bfbg36/dg95/dg22/dfffffddffffbg35/9fffffbg12/dffffff",
  "ffbfbg15/bg51/dg197/9g11/dg16/bg65/bg36/dfffdg25/dg39/dfffffffdfffdg47/dg41/dg29/dg18/",
  "9ffffffdffffbg23/bg12/dg10/bg59/dg29/dfffffbg35/9ffffffffbg61/dfffffdg41/bg175/dg11/df",
  "ffdg25/dfffdg35/dfffffffdfffdg133/"]

/-- Packed bitset 19 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask19 : Nat := sunMask% [
  "g18/bg58/bg36/bffffbg76/b9g17/dffffffdfffffffffbffffffbg40/bg19/bg21/bg29/bfbg304/dg29",
  "/dg16/ddbg383/dg11/dfffdg25/dfff9g43/dfff9g95/bg23/bfffffbg25/9g10/dg64/ddffffffdfffdg",
  "18/dg22/dfffffddffffbg18/dg16/9fffffbg12/dg10/bg41/dfffffdg41/dg29/dg145/dg11/dg16/bg1",
  "6/bg17/bbg16/dg11/bbg30/dfffffdfffdg25/dg39/dfffffffdfffdg138/bffffffdfffffdg16/dfffff",
  "bg12/dfffbffffffbg16/bg29/bg12/dg18/dg10/dfffffbg12/dg22/bg47/bg12/dfffffffffddffffddg",
  "24/bg15/b9g11/dg12/dffffdg11/bg132/dg41/dfffdg35/dg145/"]

/-- Packed bitset 20 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask20 : Nat := sunMask% [
  "g12/9ffff9g17/dg18/dffffdg17/bg17/dg44/dg53/dfb9g14/dffdg16/bg19/bfdfffffdg19/bg71/bg3",
  "53/dg33/dfdg349/dfffffffffdfdfffdg29/9g43/dfff9fffffbg24/bg23/bg35/bg34/bg29/dffffffdf",
  "fffdg67/dfffdg41/dfffffddffffbg18/dg16/9g18/dg10/bg33/dg11/dg21/dg19/dg177/9g11/dg16/b",
  "g23/bg11/bg66/dfffdg25/dg19/dg19/dfffffffdfffdg35/dfffffffffdfdfbfffbg33/df9g31/bfffbg",
  "24/bg17/dfffffbg23/bg59/dg18/dfffffffdffdfffffbg12/dg22/bg28/bg27/dg13/dfffdg43/bg35/b",
  "g139/dg15/dg25/dfffdg35/dfffffffdfffdg133/"]

/-- Packed bitset 21 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask21 : Nat := sunMask% [
  "g12/dffffdg17/dbg17/dffffdg17/bg17/dg44/dg55/b9g17/dffffffdfffffffffbg27/dg19/bfbfdg63",
  "/bfffbfbg257/dg46/dg42/dfffddbg31/dfdg21/dfdg325/dfffffffffdfdfffdg25/dfff9g43/dfff9ff",
  "fffbg48/bg70/bg36/dffffdfffffff9fffddffffffdfffddg34/ddffffffdfffdg30/dg10/dfffdfddg10",
  "/ddg11/dg16/dg18/dg11/dg44/dg219/dg11/dg16/b9g22/bg11/bg29/bg36/dfffdg25/dg39/dfffffff",
  "dfffdg35/dfffffffffdfdfbfffbf9fff9g29/9g31/bfffbg12/bffffffdg22/dfffffbg23/bg36/dg22/d",
  "g18/dfffffffdffdfffffbg12/dg51/bg33/dfdfffffddffdfffffffffbfff9g29/b9g29/dg372/"]

/-- Packed bitset 22 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask22 : Nat := sunMask% [
  "ffffff8ff988ddfddd88fcffcdfccfeffc8ca8fff8fcfdecf9f9d9d9f9f9bbfbfbeafaaafbf9f9aafeff88",
  "f8f8c8ff88fffffffff889ffffff88f8f8f89a888a89f8eeeeeeaacc8fcdccecffffffb99fb9cfccecd9c9",
  "a8f9fd9ffbfbfbeaaaaa9ff99feefeef888ffccccfccffffff8faa8b9bff998af8f9f98aaa8989acfdddfd",
  "ffccbfcdcfeccb88aca98fafffffff8988afd99fb9bbfbfbfbfaaaffffffebbeaf898ff9cdcfecffffffcf",
  "ffedb9f9bd899ff8f88ff9dddffdcccfff8ccfffcdcffceaaffea88ff8cccffdafaffadb9ff9bffffbeeaf",
  "ffbbfff9aabfffffffffc88ff8ffffff8faff999fff988aff8ff9a88ffffffcfddccafffafcfdcccdf988c",
  "afbf88cfdeec8f9888df999dbffbfbffbbbb9ff999afbeafdfddfdcf9f88ffffff8fbf8fffffffff98f9ff",
  "ffffb8a988effcfcaaec8fedfdcceaa88cefaff8g13/9b999fbfbfffaaaaabbf999aabebfa8a8f8eaafaaf",
  "fffffefa8f9bff999f8e8f9fffffffcedcefccccefccecffdcccefecccefccffefcccfffdcdceg22/dffef",
  "eeffcccfefdffdfffffffffeccffdfddffcccfff8fb8888f98accfccc88fe8fcffccccaf88ca8ff88ccfce",
  "c89ff8affffffbffbfbeefefa9ff9b9affeaf8cf8f8ccff9affffffaff88999f99999fffbg121/8ff8a888",
  "f8acccfeef8cf8fcfcfcefaaf8ef99f9bcccfee898f8ad99f9fbbfffbeaafaaffffffbbbfbf888ffac8ff8",
  "affffff8fbf9bfbff9b8c8fffffffff888988cdccccffffffcdfcccdafcfca88f8acccceffffffff99f99b",
  "bfbffeeaafadffdddaabeaf8cf8f8cfcfccffffff8fb8a99ff99d8f88f8fffb998fff88ffffff9ffdbfcff",
  "cfccff88caffff8cffcec8ffa88dff999fffbfbeffaea9ffd99affeaf8ff8f8ffff99ffffff8ff8899ff99",
  "f8ff8f8f88af8aaebfaccccfcfffffffdccfcca88fca88ff8ccccfd8f88f8d999f9bffbfbffffff9ff9fda",
  "afeff88f8f8c88ff8ffffff9fa9f9ffffff9988f8f89a8a9999f9dccfcebaeeafddcccfda888fbcffc8dcc",
  "cef99f888d999f9bbfbfbfaaaaa9bff99baffaf98fcf9g14/a989bffbbbbafafff88f88ffffffcccccc8ac",
  "c8fcdccccca8a8cf99f99ddddffffffffd999f9ffffffeaaaaa9bfb9bbbbfff8c88facccfccffffffefecc",
  "d99fbf9fffffff99ff9999999dddddd99ddffdddddddb999db99fd9dddffdb99f99d999bffbfbfbfbbbbb9",
  "bf999bfffbfffffffdddfddffffffbffbbbd9f999ddddfdf99bd999d9f9ffffff99ddffdddddddbb9fdbd9",
  "fd9ddddfdbbbbfbd999d9ffffffffbbff9bf9d9bbbfffb9f9ffd9dfddffffff9fb9d9fdfdddbbbbfbff8f8",
  "8ff9ff9ffcfccffcfcfffdfceff9f9dff8f88fffffdff8f88ff9f99fffffbffafafffff99ffffafff8ff8f",
  "fafacffffffffaf89ffff99ff8ffcf88ae88889aaddddfd88dcafedcceefeccecaa8fa8ccccecffffffd99",
  "9b9bffbfbeaaaaa9bf9bfafbeafbbbbfbc98fa8ffffffcfeced9bf9b9ffffffffdb88cf9988ffffffc8df8",
  "fcdfdecca9f8cf89fa8ffffffc99988d99b99ffffffebffaadbf999fabfafcf99f8cf9f9cffffffcfb989d",
  "9f9d9c8dbf8faeaaaffffffccccccdddddfedffcccac88cffffffcccceffffffff9d99ffbfbfbffffff9bf",
  "99deafeaf98c8f8cacf8fffffff8fe88dffffffc8cafafaaaaffaabafeefeefbbffbfefeeffeaefafaaaff",
  "fffffffabaaafffbbbffffffffaaabffbfbbfaabeaffaaaffeeafafffffffbfbfbffbfbbfaafafff89aaa8",
  "8998accdcce88dc8fffffffda98ffa89f8accdcee99d8fad9d9bbbffbfbeabaee9bf99bbabeaf8899ffc89",
  "f8ag12/99f99bfffffffeaaaa8f898accdccc8accafcdcdccca888ca88ff8dcccec8988f8f999bbfbfbfbe",
  "aeabag12/8a8cf8f8ff88ffffffffa88999f999af88f8"]

/-- Packed bitset 23 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask23 : Nat := sunMask% [
  "ffffff8ff988ddfddd88fcffcdfccfcff88ca8fff8fcfdecf9f999d9f9f9bbfbfbeafaaafbf9f9aafeff88",
  "f8f8c8ff88fffffffff889ffffff88f8f8f89a888889f8eeeeee88cc8fcdccecffffffb99fb9cfccec9989",
  "a8f9f99fbbfbfbeaaaaa9ff99feefeef888ff8cccfccffffff8faa8b99ff9988f8f9f98aaa8989a8ddddfd",
  "ffccbfcdcfeccb88aca98fafffffff8988afd99fb9bbfbfbfbfaaaffffffabbeaf898ff9cdcfecffffffcf",
  "ffed99f9b9899ff8f88ff9dddffdcccfff88cfffcdcffceaaffea88ff8cccffdabaffad99ff9bffffbeaaf",
  "ff9bfff9aabfffffffffc88ff8ffffff8faff999fff988aff8ff9a88ffffffcfddccafffafcfdcccdf988c",
  "afbf88cfdeec8f9888df9999bffbfbffbbbb9ff999afbeafdfddfdcf9f88ffffff8fbf8fffffffff98f9ff",
  "ffffb8a988effcfca8ec8fedfdcceaa88cafaff8g13/9b999fbfbfffaaaaabbf999aabebfa8a8f8eaafaaf",
  "fffffafa8f9bff999f8a8f9fffffffccdcefccccefccecffdcccefecccefccffefcccfffdcdceg22/dffef",
  "eeffcccfefdffdfffffffffeccffdfddffcccfff8fb8888f98accfccc88fe8fcffccccaf88ca8ff88ccfce",
  "c89ff8affffffbbfbfbeafafa9bf9b9affeaf88f8f8c8ff9affffff8ff88999f99999fffbg121/8ff8a888",
  "f8acccfeef8cf8fcdcfcefa8f8eb99f9bcccfee898f8ad99f9bbbfffbeaafaaffffffbbbfbf888ffac8ff8",
  "affffff8fbf9bf9ff9b888fffffffff888988cdccccffffffcdfcccdaf8fca88f8accccefffffffd99b99b",
  "bfbfbeaaafadffdddaabeaf88f8f8cfcfccffffff8fb8a99ff9998f88f8fffb998fff88ffffff9ffdbfcff",
  "cfccff88caffff8cffcec8ffa88dff999fffbfbeffaaa9ff999affeaf8ff8f8ffff99ffffff8ff8899ff99",
  "f8ff8f8f88af8aaabfaccccfcfffffffdccfcca88fca88ff8ccccfd8f88f8d999f9bffbfbffffff9ff9f9a",
  "afeff88f8f8c88ff8ffffff9fa9f9ffffff9988f8f89a8a9999f9dccfcebaeeafddcccfda888fb8ff88dcc",
  "cef99f888d999f9bbfbfbfaaaaa9bff99baffaf98f8f9g14/a989bbfbbbbafafff88f88ffffffcccccc88c",
  "c8fcdccccca8a8cb99f99ddddffffffffd999f9ffffffeaaaaa9bfb9bbbbfbf8888facccfccffffffcfecc",
  "d99fbf9fffffff99ff9999999dddddd99ddffdddddddb999db99f99dddffd999f99d999bfbbfbfbfbbbbb9",
  "bf999bbbfbfffffffdddfddffffffbfbbbb99f999ddddfdf99bd99999f9ffffff99ddffdddddddb99fdb99",
  "fd9ddddfdbbbbfbd999d9ffffffffbbff9bf9d9bbbfff99f9ffd99fd9ffffff9fb9d9ddfdddbbbbfbff8f8",
  "8ff9ff9ffcfccffcfcfffdfceff9f9dff8f88fffffdff8f88ff9f99fffffbffafafffff99ffbfafff8ff8f",
  "fafa8ffffffffaf89ffff99ff8ff8f88aa88889aaddddfd88dcafcdcceefecceca88fa8ccccecffffffd99",
  "9b9bffbfbeaaaaa9bf9bfafbeafbbbbfbc98fa8ffffffcfeced99f9b9ffffffff9b88cf9988ffffffc8df8",
  "fcdddecca9f8cf89fa8ffffffc99988d99b99ffffffebbfaadbf999fabfafcf99f8cf9f98ffffffcfb989d",
  "9f999c89bf8faeaaaffffffccccccdddddfcdffcccac88cffffffcccceffffffff9d99ffbfbfbffffff9bf",
  "999aafeaf98c8f8c8cf8fffffff8fe889ffffff88cafafaaaaffaabafeefeefbbffbfefeeffeaafafaaaff",
  "fffffffabaaafffbbbffffffffaaabffbfbbfaabeaffaaaffeaafafffffffbfbfbffbfbbfaafafff89aaa8",
  "8998accdcce88dc8fffffffda98ffa89f8accdcee9998fad999bbbffbfbeabaaa9bf99bbabeaf8899fbc89",
  "f8ag12/99f99bfffffffaaaaa8f898accdccc88ccafcdcdccca888ca88ff8dcccec8988f8d999bbfbfbfbe",
  "aaabag12/8888f8f8ff88ffffffffa88999f9998f88f8"]

/-- Packed bitset 24 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask24 : Nat := sunMask% [
  "ffffffbffb9ffffdffbffcfffffecfffffffbg20/9ffbffffffffaaffff9ffbffeg23/a8fffffffbffffff",
  "fdefcbf8bf9ffeeffbfccffdfcefcffffffbfffb9g26/aabbdff9bffffeg10/dfddffffffdfba9fffffbdf",
  "ffefbffeeg11/dffffecffffefeg11/eg28/eeg10/eeg23/effffdg257/bfffffcfffffeefffffccg11/cg",
  "15/ddg10/afefff9ddg17/eg15/dddg16/dg100/dg260/dfffffffffefdfffceg10/bbg12/dfff9fbffffb",
  "ffffbag10/bg12/bffffff9fff9fffffff9g11/df8b8fffddffffffffdffecfffffffff9feg27/aaffdfff",
  "dg27/bcaffffd9g10/bf9g12/bffffffffefcg33/bfbfffafaffffffbffeg12/99ffffffbffa9fffff9fbf",
  "fff8ffcffcffeffeffceg10/cefcffffffffdffcg15/dg17/dfdfffeg10/cffcg21/effffdffadfdffddfc",
  "fffbfefefdfffcfffffffbfffe8g26/afaa9fff99bg25/afefbfffffbg131/bffff9ffffff9fdg17/bff9g",
  "15/bbfffffffffbbbfbfffbbbfffbfffffffffdfddffffffbfffbfffffffdffffdfffbfb9ffbfbffffff9f",
  "fdffdfffdg25/dffddg16/9fbg16/dfffffffdff9dffffddfbffbfbg122/caf99fdfafdffdff9fdcffffde",
  "efffffffbfdfa9g12/dff9bfbffffbffebabfffffffffeafffffffffdffdg15/dbdg11/cdfffd9g12/dfff",
  "eg12/8g12/dfffdg11/efdffff9ffffeg11/dcg10/cfffffffdffff8ffeffag12/dfddffffffcdg33/bfff",
  "fffff9fff9dffffbg19/9g13/ebfag10/eg57/eeg11/eg35/efffffafeffffffdffcfffffeg18/bg22/bff",
  "fffbfedffffffffeg12/beg15/dbg127/"]

/-- Packed bitset 25 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask25 : Nat := sunMask% [
  "ffffffbg11/bffffffffeeg31/bffffffffeag10/eg24/efffffffbfffffffdfffbf8fffffefffffcfffdf",
  "ceffffffffbg31/efffdffdg26/dfffdfffffbffffefffffeg24/eg40/eeg10/eeg23/eg268/cg12/cg12/",
  "cg15/ddg10/efeg23/eg15/ddg118/dg260/dfffffffffefdfffcg31/bffffbfffffag23/bffffffdfffdf",
  "ffffffbg13/8feg57/aeffffffdg27/bcbffffd9g70/bfffffefefffffffffeg12/9dfffffffffabfffff9",
  "ffffffefffffcffeffeg14/eg14/cg15/dg17/dfdfffeg10/cffcg21/efffffffedfdfffdfffffbfffffdg",
  "16/cg26/bfffdffffdg30/bfffffbg131/bffffbffffffbg22/dg26/bg23/dffdg29/bbffffbffffff9fff",
  "ffdfffdg25/dg39/dfffffffdffddffffddg129/caf9dfffafdffdffdfdfffffdfeg12/dg12/dff9bfffff",
  "fbffefabfffffffffeeg28/dbg12/cg35/cg35/dg60/dfdfffffffcg34/bg12/ddg38/ebfag68/eg63/dff",
  "dg47/bfffffffeg22/beg16/bg127/"]

/-- Packed bitset 26 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask26 : Nat := sunMask% [
  "ffffffbg11/bg41/bffffffffeafffffffbg27/bg202/eeg10/eeg23/eg268/efffffeefffffdg12/cg16/",
  "dg10/afeffffddg17/eg16/ddg16/dg100/dg260/dfffffffffefdfffdg31/bffffbfffffag23/bffffff9",
  "fffdg21/bfdffffdffffffffdfffdg39/aaffdfffdg27/bcbffffd9g12/dg12/bg44/bfffffafeffffffbf",
  "feg12/9dffffffbffa9fffff9ffffffeffcffdffffffffeeg22/dffdg33/dfdfffeg10/cffdg21/effffff",
  "ffdfdfffdfffffbg22/cg26/bfffdffffdbg29/bg137/bffffbffffff9g19/bffdg26/bfffffffffbg13/d",
  "ffdffffffbg23/9ffffbffffff9fffffdfffdg28/ddg35/dfffffffdff9dffffddg129/effbdfffbfdffdf",
  "fbfffffffdg14/dg12/dff9bfbffffbffebabfffffffffeeg12/dg15/dbdg11/dfffff9g29/dg28/efffff",
  "fdffffeg11/ddg10/cg31/dfddffffffdg34/bg12/ddg38/ebfag68/eeg11/eg35/eg23/eg47/bfeg23/eg",
  "144/"]

/-- Packed bitset 27 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask27 : Nat := sunMask% [
  "g18/bfffffffffeg31/bfffffffffag35/afffffffbfffffffdg17/cfffdfcffcffffffbfffbbg26/afbbf",
  "fffbg18/dffffffdfbfdfffffbffffffbg28/eg11/eg29/eg11/eg23/eg281/ccg11/cg16/dg36/eg16/dg",
  "379/dfffffffffefdfffcg25/dfff9fbfffffffffbg31/dfff9fffffff9g73/ag35/bfafffffbg25/bg10/",
  "cg41/eg22/9dg10/9fffff9fbffffcfffffcg20/cffeg11/dg35/dg14/cffcg36/dfffffbfffefdfffcg11",
  "/edg26/bfffffffddg26/bfefffffffbg143/bfdg20/9g16/bfffffffffbfbfffffbg15/dfddg10/bfffff",
  "ffdffffdfffffbg12/9fffffdfffdg25/dg39/dfffffffdfffdfffffdg129/effbffffffdfffff9fffffff",
  "dfefffffffbfffabg12/dfffbfbffffbffefabg10/ag29/bg12/dg18/dg16/8g12/dg22/dg36/dffff9ffe",
  "ffag12/dfdfffffffcdg46/bdg24/dg13/effag68/eg63/dg58/eg23/eg144/"]

/-- Packed bitset 28 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask28 : Nat := sunMask% [
  "g18/bfffffffffcg31/bfffffffffafffffffbg27/8g161/eg11/eg29/eg11/eg23/eg281/cg12/cg16/dg",
  "17/ddg17/eg16/ddg378/dfffffffffefdfffcg31/bg41/9fffdg41/eg11/eg27/ag37/bfffffbg12/9g12",
  "/bg46/bfffffaffffffbg15/99ffffffbfff9fffff9ffffff8ffcffdffffffffeg11/dg11/dffdg50/effd",
  "g38/efffffefefffffeg11/e8g26/afaaffff99g28/eg151/bg19/bff9g26/bfffbffffbbg16/dffffffbg",
  "16/dg18/9fffffdfffdg48/bg16/dfffffffdfffdfffffdffffffbg122/effbffffffdfffffbfffffffdfe",
  "g11/a9g12/dfffbfbffffbffffabg10/ag12/dg16/bdg11/dg18/dfffeg12/9g12/dg15/efdffff9ffffeg",
  "11/ddg10/cg33/dfffffffcg43/bfffbdffffbg19/bg13/effag68/eg122/edg22/eg144/"]

/-- Packed bitset 29 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask29 : Nat := sunMask% [
  "ffffffbfff9fffffdfag11/effe8g11/eg13/bffffffffeafffffffag27/9g142/dg23/cg17/dg17/eeg10",
  "/eeg23/effffdg140/dffdffafffafffffffff99fdffffbdffffffffddfddff9bfbffbfbffbbbfbffdb9af",
  "bfefffffffffbfa8ffffffefffeg19/bfbb9ffffeffffeeafffffdfefaeadffbffdg16/dffffbffffaafab",
  "ffbfbffbg11/bffag16/ddffeag11/ddg22/ddfffffffffdfffffffdg58/dg18/bfffffffefffbfdfffdff",
  "fffdfffff9dfffffcbfff9fffffffbfffffeffffe9fffbfafffag11/9fffffffafffcfdfff9g131/dbbfbf",
  "fbdfffffffcfefdfdfdfffffceffdfdbcfcfefbfdfffffffffbffffbeffffaffffffffbg14/affffff9fff",
  "dfffffdfffag11/bddffffcdfffffffdfffdffffcffffffdfdfefeg11/dffffbffffaeffdfffdg25/eff8b",
  "fdffdbg11/99g12/bffdg11/8bcfffff9effffdffff9dfff9fffffbfbfffafaffffffaffebg11/99ffffff",
  "aff89ffffdbffffff8ffcffdffffffffeeg10/dfffffdcffffdffdffefffffddfffffdg17/dfffffeg10/e",
  "ffdfffffffffdg20/dfddfdffefffbfeg11/cffffffff9ffdffffffdffdffdffbfffffffeffa9ffff9bg29",
  "/bffffbfffeg124/dffd9ffff9ffffff9g19/bff9g26/bffb9ffff9bg23/bfffffdffff9fffffdffffdd9f",
  "f9f9ffffffbfffffdfffdffff9g41/bf9g16/dfffffff9ff9dffffdddfffbfbg126/9ff9bfdffdg17/ceff",
  "fffbfdfffefffffffdff9bfbffffffffeaf9ff9bffffeag25/dffdbg11/d9ffffb9ffffffefffafffffffe",
  "fffefffffbbg10/9g13/efffefffff99ffffag11/9dg10/8g31/dfddffffffdfffd99dffffffffcfeg11/d",
  "ffffbffffffff9fff9dffffbfffffffffef8fffffff9fff8fffffffffebfag32/eg35/eeg11/eg35/effff",
  "ffffdffdffffffffdfdcg10/98ffffbfffdfdffffffbg16/bbfedg19/bffeg144/"]

/-- Packed bitset 30 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask30 : Nat := sunMask% [
  "ffffffbfffbfffffffbg14/eag25/bffffffffeefffffffbg194/eg35/eeg10/eeg23/eg155/efffffffff",
  "9bg20/dffbbfbffbfffffbffffffffbfbfefffffffffbfag11/eg23/9ffffefffffeafffffdfffffafffff",
  "fdg16/dg10/afeg23/eg16/ddg39/dg77/dg252/dfffffffdfffffffcfefdfffdfffffefffdffbg29/ag23",
  "/bffffff9fffdfffffffffag11/bfdffffcffffffffdfffdffffcg24/dfffffffffaeffdfffdg28/8fffff",
  "dbg11/99g12/bg38/bfffffbfbfffafaffffffbffeg12/99ffffffbffadfffffbffffffaffcffdffffffff",
  "eeg17/cffffdffdg33/dfffffeg10/effdg30/dfdffdffefffbfeg11/cffffffff9g26/effadffffdbg29/",
  "bg133/dffdg12/9g19/bff9g26/bffbfffffdbg23/bg10/dg12/9ffffbffffffbfffffdfffdffff9g60/df",
  "ffffffdff9dffffddffffbfbg126/dfffbfdffdg38/dff9bfbfffffffffefdffdfffffeg30/bg11/ddffff",
  "f9g22/effffffbg28/effffffdffffeg11/ddg10/cg31/dfddffffffdfffdddg37/dfffddg24/dg13/effe",
  "g68/eeg11/eg35/eg23/eg11/9g35/bfedg22/eg144/"]

/-- Packed bitset 31 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask31 : Nat := sunMask% [
  "ffffffbfff9fffffdg13/efff8g11/eg13/bg45/dg203/eg11/eg175/eg13/9g47/bg21/eg27/bg11/eg14",
  "1/dg85/bfffffffefffffdfffdfffffdffffffdg18/bfffffefffffdfffffffffag19/afffcfffffbg131/",
  "dfbfbffbdfffffffcfefdfffdfffffefffdffbcfcfeg19/effffbg30/9fffdfffffffffag11/bfdfffffdf",
  "ffffffdfffdg13/dfefeg11/dfffffffffafffdfffdg35/bg11/9dg28/bffffff9effffdg17/bfffffbg10",
  "/bg11/ddffffffefffdfffffbffffffbffcffdffffffffeg23/dffdffeg47/effdg32/dffdffefffffeg11",
  "/effffffff9ffdg23/effbfffffdg35/bg128/dffdg12/dg19/bg29/bffbfffffdg24/bg10/9g10/df9fff",
  "fbg12/dfffdg65/dfffffffdfffdg12/bg126/dfffbfdg29/dfffefffffffdfffbfbfffffffffefdg39/bg",
  "11/ddffffb9ffffffefffefffffffefffeffffffbg24/efffefffffdfffffeg11/dg11/cg33/dfffffffdf",
  "ffdfdfffffffffcg27/dfffddg28/cfffffffffeg71/eg71/dg17/bfffffdg23/bg171/"]

/-- Packed bitset 32 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask32 : Nat := sunMask% [
  "g34/8g11/eg23/afffffffbg27/dg203/eg11/eg23/eg165/9g21/dg23/bfbg11/bffag95/eg23/eg58/df",
  "ffffffffdg327/dfffffffcfefdfdfdfffffeeffdffbdfcfeg13/bffffbfffffaffffffffbg14/bffffff9",
  "fffdfffffffffag27/dfffdg13/dfefeg21/afffdfffdg35/bg12/9g28/bcg11/dg17/bfffffaffffffbff",
  "fbg11/99ffffffbfffdfffffbffffff8ffcffdffffffffeg11/dfffffdfffffdffdg50/effdg38/efffffe",
  "g11/effffffffdffdg23/effafffff9g164/dffdg12/dg19/bg29/bfffbffffbbg23/bg10/9fffffdg24/d",
  "fffdg48/bg16/dfffffffdfffdfffffdffffffbg132/dg21/efffffbfffffefffffffdfffbfbfffffffffa",
  "f9fffbg35/bg12/dg28/effffffbg28/efffffd9ffffeg11/dg11/cg33/dfffffffdfffdf9fffffffffcg2",
  "7/bfffbdffffbg23/cfffffffffeffeg68/eg69/dfdg17/bfffdfdg23/bffedg19/bffeg144/"]

/-- Packed bitset 33 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask33 : Nat := sunMask% [
  "ffffffbfff9fffffdfeg11/efff8g11/eg23/ag35/dg203/eg11/eg23/eg151/eg22/dffffffffdffdg14/",
  "bffffffffdffbg45/bfbfbfffffffffefeg15/bg29/affbbffffbffbg35/eg37/dfffffffffdfffffffdg7",
  "7/bfffffffefffffdfffdfffffdfffff9dfffffdg12/bfffffefffffffffbfffffag19/afffcfdfff9g131",
  "/dbbfbffbdfffffffcfefdfffdfffffcfffdffbcfcfefffdg15/effffbffffffffbg21/9fffdfffffdfffa",
  "g11/bg15/dg17/dfeg23/afffdg35/dg15/99g28/bfffffffeffffdffffddg11/bfffffbg10/bg11/ddfff",
  "fffefffdfffffbffffff9ffcffdffffffffeg17/dfffffdffdg50/effdg32/dffdffefffffeg11/effffff",
  "ffdffdg23/effbfffff9g164/dffd9ffff9ffffffdg19/bg32/bbffffbg24/bfffffdffff9fffffdffffdf",
  "9ffff9g12/dfffdg48/9g16/dfffffffdfffdfffffddfffffbg126/9fffbfdg21/efffffbfdfffeg13/bff",
  "fffffffaf9fffbg31/dfffbg11/d9ffffb9ffffffefffefffffffefffefffffbbg10/dg13/efffefffff9b",
  "ffffeg11/dg11/cg33/dfffffffdfffdfdfffffffffcg32/dg14/efcg11/cfffffffffeg71/eg71/dg11/9",
  "fffffbfffffdg23/bg171/"]

/-- Packed bitset 34 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask34 : Nat := sunMask% [
  "g17/daeffffffffcfefff8daefffffeffefffffddfffff9ffffffeeffaffffff9bg15/d9g10/89ffffffae",
  "fff9f8dfffffffffeeffeefacfcffffffeg12/cfcfeffdffaffdffdfffffffeaafabbfff9feeffefffffff",
  "fcefccffffffcfbf8fdfffb9aafffbfddg10/dffffffcfffffdfefffffffafafafffffffad8fafd9ffbfbb",
  "fffffbffefffffffebbfag23/efbfffbfabg256/eg12/dffccfbffdffffffeg13/9ffd9fffffffbffeffbf",
  "fd9bbg11/bffeaffffffeffffdbfffd9fffffdg13/dfffffddfdffddfffffdfdffffffffddffffddfdg38/",
  "dg20/dg248/8g10/ccfffff8ffcfdfffcffaff8fffffbfccffefbfffbfd9ff9fbbffffeaffaffffffffbg1",
  "1/bg10/cfff9ffbffbfaeg16/efefeg11/effbffffafefabffefeg13/bbffffffaffbffffffebbg21/efbf",
  "abbfffbg12/9g12/9g10/cffff9cffffffdffffcbfff9cdfff99fffffbfffffaffffffbfffbg11/d9fffff",
  "fdfff9bdfff9fbffff8f8cffdfffffffceffcfffffffddffeea9ffceeaffecccffdff8ffcdffffdg18/eag",
  "11/8affdffffffdfbffdfffffffbfffcg14/efeeffefefffdfcfffcf8fffffeg11/8cfffff9ffffffffafa",
  "affff99g26/afcbg144/ddfffdbdffffddffddffffffffbffbddfffdfffffff9ffbffbfffbffbfbfbbffbb",
  "bg12/dffddg10/bbg11/dfddff9g12/9dffffdddfdfffffffbffffbffffffbg23/bffff9bg12/dffdfffff",
  "ffdfffd9fdffddg11/bffffffffefecffffcfffdfceff9f9dffafaafffffdg20/afafffff99ffffaffffff",
  "fffafecg16/bbffdffdf9effaffffffddffff8cfffffddfeefecfecafffaacccfecffffffd9ffb9bffffbe",
  "eafeaffffffafbfafffffffffaff8g12/9bffb9g11/dg18/ddffedeaff8dfeffabffffffedff8dd9fff9ff",
  "ffffefffabfbff99faffag11/ddffffffcfff89fdffddfffffffaeffaffffffefefeeffdfdfffffccfbdf9",
  "dffffffefffeg25/bbffbdeaffaffffffffeefefffffffefef8dfffffffacffeffeg27/efefeg33/eg13/e",
  "g11/eg19/eg126/eeffeffffffeefffebbfffffffffeeeaffeaeaffffeeffeafaffefffffffbfffbeaeffa",
  "g19/afffaffffffffaffbbbfffbffaffa"]

/-- Packed bitset 35 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask35 : Nat := sunMask% [
  "g18/bfffffffffdfffffddbg22/9g10/bffffffbg17/9g10/99ffffffbffffbffdg17/dg47/bfbbffffbg1",
  "7/ddffffffdfbfffffffbffffffbffdg17/dg19/bg19/bg19/bfbg29/bfbg273/ddg28/dg49/bg31/dg351",
  "/dg11/dfffdg25/dfff9g11/bg31/dfff9g49/bg23/bfffffffbg35/bfbfbfffbg25/9g10/dfffffdg29/b",
  "fffffbg10/bg11/d9ffffffdfff9bffffbfbffffbfffffdg26/dg62/dg52/dfffdfdg24/dg16/ddg26/bfd",
  "g151/bfffffdfffddg11/bg16/bffffffbffbfbfffffbbg16/ddg10/bbg17/bg12/9fffffdfffdg48/bg16",
  "/dfffffffdfffdbg137/bffffffdfffff9g16/dbfffbbg12/dfffbfbffffbfffffbg10/bg12/dg16/bg12/",
  "dg18/dg10/dfffffbg12/dg22/9ffffbg23/b9g17/bg14/dfffffffddffdfddg40/bdg29/dg372/"]

/-- Packed bitset 36 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask36 : Nat := sunMask% [
  "g18/efffffffffcfefff8g11/eg23/ag35/8g161/eg11/eg29/eg35/eg281/cfffffdffffffeg16/dg18/d",
  "g17/eg12/bfffddg40/dfffffffffdg327/dfffffffffcfdfffcfffffafffffbfcfffefffffffdfff9fbff",
  "fffefffbg31/dfff9g41/eg11/efffefeg21/ag33/efffafffffbg12/9g28/bdg11/dg10/9dfffffbfffff",
  "ag22/d9g10/9g12/8ffcffdffffffffeg11/dfffffdg59/effdg38/efffffefefffffefffcfffffffeg18/",
  "dffffffffafaaffff9dg28/cg157/dfffdfffffffffbg19/bfffffffffbfbfbfffbbg16/ddg10/bg12/dg1",
  "8/dfffffdfffdg48/bg16/dfffffffdfffdfffffdg129/effaffffffdfffffefffffffdfffffffecffffaa",
  "efdfecffffffdfffbdbffffbefffeag20/bffdg16/b9g11/dg18/dfffefeg10/bg12/dffffdffffffefffe",
  "ffffff9g16/ddg10/8fffffdfffffffffeffag14/dfdfffffcfffdf9g37/bfffbdg28/8g12/eg32/eg35/e",
  "g291/"]

/-- Packed bitset 37 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask37 : Nat := sunMask% [
  "g17/dg17/dbg15/dg24/9g16/ddg18/bg57/bg23/bg35/bg27/dg19/bffffffffddg57/bfffbfbg303/d9g",
  "47/dbg31/dfdfffffffffdfdg15/dg310/dg10/ddffffffffdfdfffdfffffbfffffbg11/bfdfff9g43/dff",
  "f9fffffbg43/bffffbg64/bfbfffbg12/9g23/dfffffdffffffdffffdbfffffdfffddfffffbg28/ddfffff",
  "fdfffdbffffffbffffffddg10/dfffdg14/dffdg14/dffdfffffdg35/dg11/dg40/dfffdfdg17/dg23/dg2",
  "7/bfdg145/ddg10/dfffdg12/bdg15/bffffffbg10/bbg13/dffdg11/bbg13/dfffbg18/dfffdfffffffbf",
  "fffbffffffbg28/bg24/dfffdbg17/bg11/dffffdfffffffffbfbfffffbbfffffdg29/bg14/bg19/bg12/b",
  "ffffffdg22/dbffffbg16/bffffffbg26/bffdg12/bfffbg12/dg18/dg10/dfffffbfffffffdfffddg21/b",
  "g29/b9g32/dfdfffffddffdf9g41/bdg28/ddg372/"]

/-- Packed bitset 38 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask38 : Nat := sunMask% [
  "g18/eeffffffffcfeffffdfffffffeffeg20/effeffffffdg17/dg18/eg126/dg26/eg11/effffffffddg1",
  "9/eg35/eg282/eg11/eg53/eg56/dg17/dg61/dg248/cg10/dcfffffeffdfffffdffeffdfffffffceg10/d",
  "dffdfffffffeg39/dfffffffeeg32/efffffffffefefffefeg21/eg37/eg18/dg23/cfffffcg11/cfffffd",
  "ffffddg11/eg22/ddg10/dg12/efccg10/ceg10/dffffeedffeffeffeeeefffffcffcdg36/eeffdg38/eff",
  "fffefffffffdfffcg20/cg14/effeffffddg28/dg152/dffffffffddg25/dg39/dg29/dg71/dg56/eg23/e",
  "g53/effdg26/effeffffffdfffffceg12/cfecfffffedfcfedg18/eeffeeg23/cg12/dffffdg11/dg19/df",
  "fedeefffffeffefffffffedfffdddg10/efffefffffdg17/ddg10/cffdffddffffffffeg17/dfdfffffcff",
  "fdfdfffffffeg49/efeg57/efeg33/eg291/"]

/-- Packed bitset 39 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask39 : Nat := sunMask% [
  "g12/ddffdfccffffddffcfefff8ffffffffcffefffffffd9fffffbfffffaffaffbffffabg10/dbg14/cg13",
  "4/dg26/efdg18/dffffdg15/eg11/eg19/dfffeffdg132/9g15/eg11/df9ffcffbffbffffffefdffcfffff",
  "fbffffbffbfffdffffdafbfffffffffdfbff8g20/dff9g38/bffbg13/bfffffbfffffbafbabbfffbbbbfbf",
  "ffffffebbffag12/bffffbfbfffbg19/eeg10/ecfceffffffffdfffffdfcg23/dffeffeg29/dffefffffff",
  "fdcg12/cfffcfffffffdfffddffffbfffffecefffcfffffffbfffffeffffeffffbdafffafffffffeffffef",
  "fffffafffcfdfff9dg127/9ffdfffffffdcffffffcfcfdfdfcffaafcfffbfffcccfefefcfffffffffbbfff",
  "feag10/bbbfffffffffcag10/9fffdfffffdffe9g16/dg10/ddfffffafffcffffffdccg10/dfffdfbfffff",
  "eaffbdffffdg12/dffffdffffff9ffffb9fffffff9ff9ffff99g28/bcffffffeffffdffffddffff99fffff",
  "bfffffabfff99afffbg11/d9ffffffafff9bffffbffffff8fccffdffffffdeeg10/ddfffea9fffffbg11/c",
  "ffdf9g16/dfffffeag10/caaffdffffffdg12/bfffff9df9ffffffffdefdfffefefffffeffbeg10/ddfeff",
  "fffeffdfff9fbfffffbefaafbff99ffffag23/8bg30/cfdfffddffffebbffeffffffddg28/bbffffbbbfff",
  "ffffffcffffeffffffeffffff9fff9fffffffdfff9g12/ddffffdg13/bg10/dfffdddffbg11/bbbfffbbbf",
  "ffbfffffffdfffddffffffbfffbbddff99fffffdffffddg18/dfdfdg43/9ffff9bg15/ddffffff9fffdbff",
  "ffddfffffbff8fb9g14/cg11/9ffdffbffbfffffdffdffdg14/bfbg21/affdg17/bffdffdffaffaffffffd",
  "dg11/ddfffffcffcffffbbcfcfecffffffd9ffb9bffffbeeffaa9bffbfffbfbfffffffcffff8ffffffefff",
  "ef9bffb9g10/99g12/eeffefddffefcaffafffffbbffffffedffcdd9fffdffffffefffafdbff9bfaffafff",
  "ffffcfffdfffffffcfff8bf9fff9fafffbfeeg16/ddfdffdffdfffdf9fffffffeccg27/bfffbfeeffaffff",
  "fffeeefcg11/8fffffffffdg34/eefeg15/efeg14/eefffffffffeeffeg32/eg23/ddg10/b9fffffbffbfd",
  "dffefdfffef9fffbfffffffabffefffffffeg11/abffag13/bfffbg126/"]

/-- Packed bitset 40 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask40 : Nat := sunMask% [
  "g16/dfefffffffffdfeg15/eg23/ag35/cg203/eg35/eg151/eg13/9ffcg14/dffdg23/deg13/bff8g23/d",
  "g71/afffffbg17/ag12/bffffbg40/dg17/dg23/dg295/dfffffffffcfdfffdfffffcfffffffcfffeg13/b",
  "fffffeg35/9fffdg57/eg23/ag56/9g28/bcffffffefffffffffddffff9dfffffbfffffaffffffeg15/d9f",
  "fffffafff9g12/8ffcffdffffffffeg11/dfffffdg17/dffdg38/effdg38/efdfffefefffffffffeg11/dg",
  "14/dffffffffefaaffff99g28/cg138/dg12/dfffffdg13/bg19/bg11/bfbfffbbg24/bfffbfdfffb9ffff",
  "fdfffffdg18/dfffdg43/bffff9g16/dfffffff9fffdfffffddg128/effaffffffdg13/dfffffcffcffffb",
  "bcfcfeeg10/bfbffffbefffaabfffbg18/9g12/9fffb9g11/dg24/eg10/bg10/dffffffdffffffefffefff",
  "ff9bffffeg11/dg11/8g15/eg17/dfdfffffdfffdf9g37/bfffbfefffefffffffffefeg11/8g45/eg35/eg",
  "291/"]

/-- Packed bitset 41 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask41 : Nat := sunMask% [
  "g16/dffeg14/9g11/effffffffbg11/affaffbg32/cg182/dg20/eg35/effdg148/eg11/dg19/dffdg14/b",
  "ffffffffdffbg38/dg38/bg28/bafffbbfffffbbg27/bffffffbg56/dg85/cfffdfffffffdfffdfffffbg2",
  "5/eg10/dffffag19/afffcfdfff9g128/bg10/dcffffffcg11/afffffffffcdcfffffdg15/ebg11/bbg10/",
  "eg23/ebg27/dg17/dfeg14/dfffffffeafffdffffdg30/dg15/9dg28/bfffffffefffffffffddffff9dg22",
  "/bg11/ddffffffefffdfffffbffffffdfccffdffffffdeeg17/dg17/dffdfbg16/dffffffag11/eeffdfff",
  "fffdg12/bffffffff9fffffffffefdg15/eg11/dfeg12/dffffffffefafffffddffffag158/dfffdg12/df",
  "ffffdg13/bg14/dfdffbg11/bg31/bfffffddff9dfffffdffffddg66/9ffffdg16/dg17/ddg128/effffff",
  "fffddg11/ddfffffcfffffffbfdfcfeg19/eeffaf9bffffffbfbg25/9bffbg11/ddg12/efffeffdffffeff",
  "fefffffbffffffffdffdff9fffdffffffefffeffbffdffeffag11/dg11/cff9fffdfeg24/dfdfffffffffd",
  "fdfffffffffcg37/efffffffffefcg11/cg45/eg35/eg70/ddg11/bfffffbffffddg10/9g11/bbg40/bg13",
  "0/"]

/-- Packed bitset 42 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask42 : Nat := sunMask% [
  "g16/dffeg23/effeg20/effeg35/cg134/dg47/dffffdg15/eg35/effdg132/dg15/eg16/eg12/efdffeg4",
  "1/eg92/eg26/eg56/dg17/dg25/dg35/dg25/dg11/dffffdg41/dg30/dffffdg127/dg10/dcffffffeg10/",
  "eefffffffffccefffefeg15/eg48/eg48/eg23/eg56/dg29/cffffffeg10/dffffddg11/eg22/ddg10/dg1",
  "2/cffcfffffffffdg13/dfffefdg17/cffdg38/effdg38/efdg15/eg11/dg23/effeffffddg28/dg31/dg9",
  "0/dfffdfffffffdfffdg13/dg35/dg39/dg23/dfffffdg71/dg47/dg14/cg71/effdg20/dffdffeffeffff",
  "ffddg11/ddfffffcffcffffffdfcfeg19/eeffeeg23/dg12/dffffdg11/dg19/dffffceg16/edffcdddg10",
  "/efffefffffdg17/dg11/cffdfffdffffffffeg19/dfffffffffdfdfffffffeg49/efeg21/dg34/eefeg15",
  "/efeg14/eeg291/"]

/-- Packed bitset 43 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask43 : Nat := sunMask% [
  "g19/eg26/eg23/eg35/eg134/dg47/dffffdg15/eg35/effdg132/dg15/eg29/efdg21/dg43/dg71/eg82/",
  "eefeg15/dg25/dffeffeg32/eg22/dg11/dg77/dg132/dg11/cffffffeg10/eefffffffffcdefffefeg15/",
  "eg24/eg23/eg35/eg12/eg23/eg93/efffffffffdfffffdg35/dg11/dg15/cg27/eg19/cg21/dg19/eg41/",
  "efdg15/eg10/ddg10/dg20/dg29/dg151/ddg29/dffffddg442/efffefffffffeeg16/edffdffdg10/efff",
  "efffffdffeffeg11/dg11/cffdg12/eg19/dg11/dfffffffefcg37/efffffffffefeg21/dg34/eeg17/eg1",
  "7/eg10/eg280/"]

/-- Packed bitset 44 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask44 : Nat := sunMask% [
  "f3fffb11ff111bff11g12/55ff5533ff339bffd9f5ff99g22/1355ff5511fff111ff5599ffdbg13/bff331",
  "15ffd55ff75115f31f15f3f77ff7755df75g12/137fb9fffffff3ff37fffffff55f315f5f75ffffff115f3",
  "5d15f335f5f71737fbf777f77ffffff15ff11115f15f15f1155ff5d555fd5fbffbb135ff1g13/3fff3ffff",
  "fffddf99555f5511ff11ffffffd5df57ffff113f7f3f337f33135ffb11ff1f15df19f15f9955ff5d7f7f7f",
  "337f3f9bffb9115f99ffffffff7f3bffffffff5f59555fdd337f3b315f1fd15f1f5f5f1f337f3f337f3b11",
  "5ff933ffb3b15f91f15f9f55ffd5557fddbbfffb135f97155f9dfffffff37fb3fffffff55fd1555fd5f15f",
  "91d9df9d91ff937f5f91337fbf337fb3115ff915ff91115f91fb5f91ffffffd55fd5bfffbb137f91f15fb9",
  "g10/bbg12/55dff5115f91ffffffb15f935f5fd133ffbf337fb31fdfff1fff1f1f5f1fff5f1f5fff5f5f5f",
  "ffbf7fff3f5f1f1f7f9fffffffff7f3fffffffff5fdf7f5fff1fdf1f3f5f1f9f5f1f5f5f1f3fff3fbf7f3f",
  "fd5fff55ff55555f55f55f5d55ff555f5f557f7f77775f55f7g11/77f77fffffff7ff77dfdfdd555f55fff",
  "ffff55f575f5ff577fffff77f7711fffb11fff155fff5ffffff55fff555fff573fff3fffff311fff9g11/3",
  "fffffff5fff155fff533fffbf7fff5b1fff35ffff133fffff3fff3517ff9f1ff1f51ff11f15f1155ff55f5",
  "5f75737f33737f33775fdffffffff37f33fffffff55f11775f55dfdf9df95f15d15f335fdf11f37f3ffbff",
  "bbf7dffdf3ffbff3df3ffffffff7fffff7df75f3fff3f7df31f3dfb9fffffff3ff33fffffff7ff33f7df75",
  "f7df31fbdf35f3df33ffdf75fbffbff3ff33f3fff913ff9113ff11f3ff3157fff5f7ff55ffffff13ff1113",
  "ffbffffffff3ff33fffffff7ff1157ff551fff119bff9d93fff35fff11ffffffbbffbb777fff55ff55fddf",
  "fdf5fff575ff55755f55777f77575f55755fddfffffff7ff77fffffff55f5d555f55555f57555f55d55f57",
  "5f7f5577ff7fffffff117ff911fff1fffffff15ff1f7fffdf75ff5b37ff3135ff1f15ff9fffffff37ff3ff",
  "fffff55ff7ffffff115ff1115ff5b37ff75f5fff3f7fff33fff3ffffff31ffff155f59f77f7755ff555f5f",
  "57337fb31fff13337fbbfffffff37ff7ffffffff5f115d5fd5115f11f15f15915f137f7f73337f3f337f33",
  "ffffff11ff51115ff9f1ff11ddffddf77f773f7fb3175f5f115f99fffffff3ff33fffffff57f11d5ff5599",
  "df995dff55df5f1fffffff33ffff337f3b77ffff55ff5ffffffffd5ffd55ff57d55f57ffffff575f5f55ff",
  "fdg19/55f7f777f7775df55555f57d55f5fdf7f5577ff7g13/33ff33fffffff55f11ffffff5d5f55337f33",
  "1b5f11f37fbffffffff37f33fffffff55f13555f551f5f11377f379f5f13ffffffb37f3f777f77515ff911",
  "fff1155ff1f37ff355fff5f55ff5337ff3g19/37ff3fffffff55ff1d55ffd155fff337ff7997ff35f5ff13",
  "37fff337ff3115ff911ffbf11ff33f1ff33d5ff75755ff5337f333bdf3111fff9fffffff37f33fffffff55",
  "f3ff55f75315ff199ffbdb37f33ffff31f77f7fffffff1f5fff1fff1f195f1ffb5f5f5dff5f5d5f7f3b7f3",
  "f1bff1g14/b7f3ffffffffd5f3f5fff7f397f1f1b5f1f9d5f1f5f5f3f3b7f3f3b7f3f3ffffb3fff333f7f3",
  "3ffffbf7fff777f7ff73fff333f7ff33fffbbffffffff7f3bffffffff7ff3ffffff7f7f777f7ff7ff7f7f7",
  "f7ff33f7fff3f7f33395ff9b9fff9915f11f1df1155ff55dddffd337f33535f15117ff9fffffff37f3ffff",
  "ffff55f11dddffd9ddf99115f15d55f575f5f31337fbf337f33g120/"]

/-- Packed bitset 45 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask45 : Nat := sunMask% [
  "f3fffb11ff1113ff11g12/55ff5533ff339bffd9f5ff99g22/1355ff5511fff111ff5599ffdbg13/3ff331",
  "15ffd55ff75115f31f15f3f77ff77555f75g12/137fb9fffffff3ff37fffffff55f315f5f75ffffff115f3",
  "5d15f335f5f71737fbf777f77ffffff15ff11115f15f15f1155ff5d555fd5fbffbb135ff1g13/37ff3ffff",
  "fffddf99555f5511ff11ffffffd55f57ffff113f7f3f337f33135ffb11ff1f155f19f15f9955ff5d777f7f",
  "337f3f9bffb9115f99ffffffff7f3bffffffff5f59555fdd337f3b315f1fd15f1f5f5f1f337f3f337f3b11",
  "5ff933ffb3315f91f15f9f55ffd5557fddbbfffb135f97155f9dfffffff37fb3fffffff55fd1555fd5f15f",
  "91d9df9d91ff937f5f91337fbf337fb3115ff915ff91115f91f35f91ffffff555fd5bfffbb137f91f15fb9",
  "g10/bbg12/555ff5115f91ffffffb15f935f5fd133ffbf337fb31f5fff1fff1f1f5f1fff5f1f5fff5f5f5f",
  "ff3f7fff3f5f1f1f7f9fffffffff7f3fffffffff5fdf7f5fff1f5f1f3f5f1f9f5f1f5f5f1f3fff3f3f7f3f",
  "f55fff55ff55555f55f55f5d55ff555f5f557f7f77775f55f77g10/77f77fffffff77f77dfdfdd555f55ff",
  "fffff55f575f5ff5777ffff77f7711fffb11fff155fff5ffffff55fff555fff573fff3fffff311fff9g11/",
  "3fffffff5fff155fff533fffbf7fff5b1fff35ffff133fffff3fff3517ff9f1ff1f51ff11f15f1155ff55f",
  "55f75737f33737f33775fdffffffff37f33fffffff55f11775f55dfdf9df15f15d15f335f5f11f37f3ffbf",
  "fbbf7dffdf3ff3ff3df3ffffffff7fffff7df75f3fff3f7df31f3dfb9fffffff3ff33fffffff7ff33f7df7",
  "5f7df31f3df35f3df33ffdf75fbffbff3ff33f3fff913ff1113ff11f3ff3157fff5f7ff55ffffff13ff111",
  "3ffbffffffff3ff33fffffff7ff1157ff551fff119bff9d93fff35fff11ffffffbbffbb777fff55ff55fdd",
  "ffdf5fff575ff55755f55777f77575f55755fddfffffff77f77fffffff55f5d555f55555f57555f55d55f5",
  "75f7f55777f7fffffff117ff911fff1fffffff15ff1f7fffdf75ff5337ff3135ff1f15ff9fffffff37ff3f",
  "ffffff55ff7ffffff115ff1115ff5b37ff75f5fff3f7fff33fff3ffffff31ffff155f59f77f7755ff555f5",
  "f57337fb31fff13337fbbfffffff37ff7fffffff75f11555fd5115f11f15f15915f137f7f73337f3f337f3",
  "3ffffff11ff51115ff9f1ff11ddffddf77f773f7fb3175f5f115f99fffffff3ff33fffffff57f1155ff559",
  "9df9955ff55df5f1fffffff33ffff337f3b777fff55ff5ffffffff55ffd55ff57555f57ffffff575f5f55f",
  "ffdg19/55f7f777f77755f55555f57d55f5f5f7f55777f7g13/33ff33fffffff55f11ffffff555f55337f3",
  "3135f11f37fbffffffff37f33fffffff55f13555f551f5f11377f379f5f13ffffff337f3f777f77515ff91",
  "1fff1155ff1f37ff355fff5f55ff5337ff3g19/37ff3fffffff55ff1555ffd155fff337ff7917ff35f5ff1",
  "337fff337ff3115ff911ffbf11ff33f1ff3355ff75755ff5337f33335f3111fff9fffffff37f33fffffff5",
  "5f3ff55f75315ff199ffbdb37f33ffff31f77f7fffffff1f5fff1fff1f195f1ffb5f5f5dff5f5d5f7f3b7f",
  "3f1bff1g14/b7f3ffffffffd5f3f5fff7f397f1f1b5f1f9d5f1f5f5f3f3b7f3f3b7f3f3f7ffb3fff333f7f",
  "33ffffbf7fff777f7ff73fff333f7ff33fffbbffffffff7f3bffffffff7ff3ffffff7f7f777f7ff7ff7f7f",
  "7f7ff33f7fff3f7f33315ff9b9fff9115f11f15f1155ff55dddffd337f33535f15117ff9fffffff37f3fff",
  "fffff55f11dddffd9ddf99115f15d55f575f5f31337fbf337f33g120/"]

/-- Packed bitset 46 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask46 : Nat := sunMask% [
  "f7fffbg25/5fffdbffffbfffff9ffffbdg22/3fffffff95fffdbfff7g23/bbg13/77ffff55f7ff7ff7g20/",
  "3fffdfffffff3ff3ffffffff5ff3dff7g10/b7f3fffffffff5ffdf77fbg20/77ffff55f7ff5g11/bffbff3",
  "g17/3g11/dffffff7fff91g22/bf7f3fb77f3fbffffbg14/dffddfff7dffffffbfffbffffffd9ffffdg10/",
  "3g11/79ff7fffff7fbfbf7f3fffffffdf5f3fbf7fbfff7fffbbfffbg13/dffffdffffdfdfffdg12/ddfffd",
  "g10/bbfffffffdfffdfffffffbffbdg16/b9ffffffbbfffbg13/7ffffff5g11/dfffffffbbf77g19/bbg20",
  "/7fbg15/5ffbf3ffbff37fbbbg13/7fffffffffdfff7fffffffbfffffff7fffbfffbg27/7fffdfff7fffff",
  "3fffffffdf7fffbfffffbfff3g121/b3fffbfffffff7g34/95fffdg19/7fffbfffffff3g16/dfffffbg10/",
  "bf3g11/7fffff75f7ff7ff7df7df7ffffffff37ffbf7g11/3ff3ffffffff7ff39ff7fffffdfbdfb7f7ffff",
  "fffffdf3ff37f3ffbffbbg13/7g11/7g15/bfffffdf7g11/3ff3bfffffff7ff3bfffffff7df3fffff3g11/",
  "7dfffffff3ff3bg19/7ff7ff7fffff7ff7g14/3g11/7ff7g19/bfff7fbbg22/bbg27/dffff7fffff7dg11/",
  "dg32/7fffff5f7fff7f7fffffffff7f7fffff7fffffffbg31/dg51/9fffffbg11/dfdfffff7g33/d5fffff",
  "fff7ffbffbffffffffbffbffffffff3g14/3fffffffd15f3ffbffbfffffffff7f7fff7f3ff37f3g20/7ff7",
  "ffffffff7ff7ffffffbf77fffb1g11/3ff3bfffffff7ff3bffffff9bdfbfffff7g20/37f3bg25/7fffff7g",
  "17/7g35/7g23/7g29/5ff7fffffffffdf7fbfffbfffdg16/7ff7ffffffff7ff3fffffff9fffbfffff3g14/",
  "7ff7ff7ff7g15/7g20/dbffffbg23/bg14/7fffbf7fffff7g11/7g15/b3fffbfffffff7g10/d5ff7ffddff",
  "dbbfffbfbfff999fffdfffffff3ff3bfffffff7ff7fff7g25/bfff7f7fffffffbg23/dffffffddg10/bg17",
  "/bffbffffffffdg10/b9ffffbbg14/bfffffbfbbffbg29/7g15/7ffbg16/3bg20/7f7fff7g14/bbf7fffbf",
  "7f3bg19/5df7fdfff7ffddg11/5g16/7g11/dg10/dddfffff7f7g20/7ff7g121/"]

/-- Packed bitset 47 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask47 : Nat := sunMask% [
  "f7fffbg25/5fffffffffbg34/3ffffffff7ffffffff7g38/77ffff5df7ff7ff7g44/dff3dg14/7f3ffffff",
  "fffdffdf7ffbg26/7dffff5g35/bg11/dg36/7g37/7g35/bg11/7g11/bfffff3g11/bg165/dffffffffbg2",
  "3/bg41/bf3g90/7fffffff7fffffbg218/7fffbg43/3g11/7fffff7fffff7fffdf7ff7g26/3ff3ffffffff",
  "7ff3g11/bdfbg14/bff3ff3g20/7g59/7ff7bffffffffdfbfffff3g12/dg34/7ff7fffff7ff7g26/7g26/7",
  "g59/7g57/5f7fff7f7g57/dg71/dfffff7g280/7g53/7g23/7g29/dg12/dfffffffbg35/bg11/bg45/7g26",
  "/bg23/bg14/7g11/7g28/7g23/7ff7ffddg40/7ff7fff7g29/7f7g38/ddg28/bg11/dg11/9g26/bg35/7g5",
  "7/7f7fff7g17/7g28/7ff7fffff7ffdg29/7g23/ddfffff7f7g145/"]

/-- Packed bitset 48 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask48 : Nat := sunMask% [
  "g31/dfffdg54/bg49/dg55/bdg26/dffdffffbg27/dffffdg47/dg82/bfffbg23/bg25/bg15/bfbg163/df",
  "fffffffbg62/dffbg48/bg71/bg233/dfffffbg40/dg46/b9g28/bfffffbg48/bg35/bg29/dg167/dg116/",
  "dg71/dg176/bg23/bg11/bg194/dfffbfffbg35/bg84/bg23/bg59/bg18/ddfffffddffdbffffbg22/bbg4",
  "0/bg45/dg40/dg38/bg151/dffffffdg41/dg166/"]

/-- Packed bitset 49 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask49 : Nat := sunMask% [
  "f7fffbg25/7fffffffffbg34/3g17/7g38/77ffff5dg52/7ffbg17/bg14/77fbg26/55g16/bg23/3g48/7g",
  "85/7g17/bg26/bg63/bg74/7g19/bbg23/bg43/3ffbg101/bg146/3fffbfffffff7g59/7fffbg175/7g27/",
  "bg31/7ff3bg16/3g56/7ff7g26/7g138/7g11/7f7g17/7g398/7g77/7g29/dg20/bg35/bg57/7g50/bg55/",
  "7g71/7ff7fff7g29/7f7g113/bfffffbg72/bg44/7g28/7g72/7f7g145/"]

/-- Packed bitset 50 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask50 : Nat := sunMask% [
  "g12/bffffbg12/dffffdbfffff9ffff9fdfffbg23/bg12/bdfffdg24/d9dffdffffffbbffbbfbdffffffff",
  "fdfdg15/bfffbffffffffbffbg11/b9g12/bddffdffffffdfdffdfbffbg19/bbfffffbdffbfdfffdffffff",
  "fbffbb9bdff9g13/bfffbg10/bbg29/dbfffbfbbffffbbfffbg13/bdffbddfffdffffffbbffffdffff9bdf",
  "ff9g20/dff9g12/bbg10/dfdfffbbffffbbg124/99fff9ffffffbfffbg13/dfdfffbfffbfdfffddffffb9g",
  "48/dfffddbbffbfffffff9g19/dfdfdfffffdfdfffbg11/bg25/dfdg17/dfffffffdfdfdfbfffffbg125/9",
  "9g22/ddfffdfffffffbg10/bdfffdg19/dfffdg17/dffffffdffffdbffffffbffffd9g11/bffbffbffdfdd",
  "ffdffffffffbffbffbg17/bg29/bg10/dfffbffbffbffbg17/bffbg20/bfffbg19/bffbbg11/bg34/bffbf",
  "ffffffff9ffffffbffffbfbfffbfffffdffffddffffff9bffd9bg16/bg11/9g13/bffddffffffdfffd9fff",
  "fffbbg29/dffdfffdfddffffffdfdfddffffddg20/dfdg14/ddfddffffffdfffddg12/bbg17/bdg11/dfff",
  "ffffff9g30/ddg29/dfffffffffbbg32/dddfffdfbbffbg11/bg21/df9dg13/9dfddg13/bffbfbbg16/bbf",
  "fffffffdfddffdfffffffbffffb9fdfdfbdff9bfffffffbffbbfffffffdff9bg13/dffdg14/bffffbbg24/",
  "dfffddffdg20/dfffdg20/dg27/dfffddg34/dfffffffdfdfdfffffbb9fff9bg26/df9bg12/bg17/bfffbf",
  "fffffff9dff9ffffffbffffbfbfffbddfffdffdffdbbfffbg23/bg24/bbg10/dfdffbbg11/9ddff9ffffff",
  "bg11/ddfffdffdffdbbffbbffffffbdfff9g19/dffbg13/bbg14/b9g24/bfffbfffdfdfffffdfffdffffff",
  "fffbfff9g17/bg11/bg13/bg13/dfbfffffbfbg17/bffffbg24/bffffbg16/bbg41/bbg12/dfffdg22/ddd",
  "ffffdffffffdfffddg25/dffddg13/dffddffffffdg137/"]

/-- Packed bitset 51 in the quad geo5r09pos z certificate. -/
noncomputable def certificateQuadGeo5R09PosZMask51 : Nat := sunMask% [
  "g17/bg17/dbfffff9ffff9g29/bg62/dg55/b9g26/dffdffffbg27/dffffdg14/bf9fdg63/bfffbfbg25/d",
  "fffdffffdffffffbfffffdffffdbffffdg23/9g30/bg163/dg14/dg58/ddg32/dg11/dfffbg11/bg27/dg3",
  "1/bfffffbg173/bdfffdg48/dffffdbg33/dffdffdg77/bfffffbg48/bg35/bg90/bg99/dfffffddffffff",
  "dffffdffffddg98/dg71/dg159/ddg15/b9fffffbdg15/bg11/bg184/dfffffffffdfdfffffbf9g33/9g31",
  "/bfffbg12/bg11/bg17/dfffffbg23/bg78/ddffffffdffdbffffbfffffffdfffdg22/bg29/bg41/dfffdg",
  "31/bg11/bg35/bg155/dg13/dg30/dffdg25/dg137/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R09PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R09PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R09PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R09PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R09PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R09PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R09PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R09PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R09PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R09PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R09PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R09PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R09PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R09PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R09PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R09PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R09PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R09PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R09PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R09PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R09PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R09PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R09PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R09PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R09PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R09PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R09PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R09PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R09PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R09PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R09PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R09PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R09PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R09PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R09PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R09PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R09PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R09PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R09PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R09PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R09PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R09PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R09PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R09PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R09PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R09PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R09PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R09PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R09PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R09PosZMask49
private noncomputable def m48 : Nat := (sunMask% ["g2880/"])
private noncomputable def m49 : Nat := certificateQuadGeo5R09PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo5R09PosZMask51
private noncomputable def m51 : Nat := (sunMask% ["g2880/"])
private noncomputable def m52 : Nat := (sunMask% ["g2880/"])
private noncomputable def m53 : Nat := (sunMask% ["g2880/"])
private noncomputable def m54 : Nat := (sunMask% ["g2880/"])
private noncomputable def m55 : Nat := (sunMask% ["g2880/"])
private noncomputable def m56 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [33844, 35, 214869, 23947, 26133, 7314, 68819, 24027, 18401, 70634, 26185, 182413, 33505, 30261,
    29701, 35989, 100503, 100446, 27216, 105859, 47467, 339, 18699, 302, 46488, 92403, 68887,
    176246, 212312, 190406, 18884, 24512, 74687, 144273, 169470, 27465, 74089, 630, 171438,
    128523, 183821, 151035, 255512, 54105, 200132, 194773, 47772, 121543, 35590, 169078, 113661,
    189364, 27769, 151052, 209835, 128535, 159849, 36126, 8441, 190256, 183903, 36267, 150410,
    219008, 274465, 731, 134484, 106343, 156600, 113712, 188704, 180342, 70965, 8176, 176404,
    19744, 64908, 34112, 924, 69655, 64930, 46912, 150751, 33647, 142135, 8430, 29752, 77032,
    43999, 88862, 19296, 100909, 181092, 73599, 131430, 24588, 221995, 76256, 131791, 65405,
    83790, 77359, 21337, 260084, 120507, 205372, 121993, 77226, 36886, 194853, 169586, 127086,
    65545, 113805, 48552, 9520, 250951, 151087, 168370, 128129, 206713, 49124, 20549, 240723,
    135866, 41433, 79800, 107824, 106698, 250172, 248021, 79815, 19908, 36649, 206857, 48452,
    112173, 10776, 133854, 131904, 3276, 173402, 36992, 184504, 9249, 48757, 204713, 29886,
    113244, 33249, 55821, 80629, 11935, 74477, 10852, 49310, 114257, 190273, 84829, 190488,
    120895, 56892, 28025, 37699, 37168, 159981, 102768, 145792, 134242, 188315, 210015, 21704,
    211443, 80114, 135997, 44267, 3497, 72572, 11314, 161848, 46106, 102383, 72652, 195736,
    166447, 189896, 10436, 193715, 57261, 71042, 140585, 128090, 10159, 72390, 9278, 145125, 9751,
    151937, 212418, 160040, 21520, 194260, 12018, 69451, 194899, 99810, 233717, 102082, 11079,
    155643, 233641, 50665, 57859, 131956, 89961, 100270, 100128, 95104, 152096, 190295, 3403,
    110061, 49596, 232965, 87241, 136817, 93037, 282264, 3526, 150772, 176952, 102849, 12428,
    46116, 190859, 206830, 90126, 102392, 133186, 106934, 151100, 219833, 108683, 90206, 10457,
    89644, 113144, 57282, 2941, 37944, 11738, 11745, 50552, 2970, 11833, 55305, 37098, 174939,
    50053, 206879, 79859, 200727, 145322, 114769, 129189, 49533, 57951, 113266, 28672, 102237,
    35671, 102317, 161701, 111439, 11372, 215673, 4237, 266274, 129283, 120114, 165579, 86141,
    86146, 107066, 127938, 12825, 276544, 219124, 161013, 133444, 292404, 130098, 248259, 284711,
    51022, 14580, 22713, 185313, 248292, 249203, 107936, 187755, 249221, 88254, 238526, 281954,
    103218, 115814, 232864, 38918, 252086, 244945, 81656, 231774, 285385, 266335, 14758, 178337,
    211129, 115948, 236991, 5574, 253076, 185657, 120177, 191597, 243578, 246565, 172295, 111762,
    111783, 146964, 116221, 232768, 215853, 277777, 263067, 5945, 270407, 204019, 87920, 259262,
    143393, 257680, 191766, 249108, 15521, 103954, 215386, 153578, 242190, 164029, 134837, 151285,
    194867, 269661, 293819, 226335, 165335, 126311, 186260, 116768, 239233, 193845, 285646,
    116812, 168218, 211820, 281231, 273844, 202605, 234539, 124606, 52403, 6459, 245223, 281444,
    126408, 241784, 128439, 250682, 43003, 39977, 104554, 271896, 250713, 272491, 46305, 250757,
    180958, 238469, 236447, 239379, 251644, 275348, 250069, 214708, 138774, 112711, 245332,
    202888, 268796, 233173, 254535, 211701, 156221, 202908, 213753, 216506, 209126, 221623, 91379,
    250828, 160861, 52959, 194154, 172390, 17002, 29413, 153930, 234736, 62674, 160324, 53058,
    279268, 236564, 193546, 148421, 254174, 263200, 261795, 209256, 91633, 86937, 197093, 179510,
    268800, 40517, 17360, 228287, 292107, 259489, 236678, 216524, 279384, 125369, 175435, 278605,
    250895, 94263]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [35216, 249088, 226454, 70555, 248835, 108951, 105436, 113307, 251985, 192498, 174775, 182841]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 78320, 63839, 63812, 7284, 63916, 23906, 35924, 105834, 53869, 112809, 107692, 159835,
    24070, 7396, 71504, 249, 33190, 18834, 210835, 85573, 43126, 541, 18649, 63982, 27245, 7485,
    64015, 113544, 199263, 108066, 8628, 31391, 317, 205656, 193608, 45453, 163706, 166090, 34014,
    54658, 55021, 8800, 64178, 74036, 64813, 132851, 206440, 139863, 200328, 203653, 160572,
    106178, 210988, 1267, 44108, 71786, 24229, 69078, 64624, 33576, 121935, 142177, 49798, 69611,
    8868, 106197, 26348, 24992, 27540, 84971, 109886, 106157, 113495, 1255, 43943, 24406, 194227,
    144988, 36626, 190681, 169609, 172672, 145053, 195681, 127505, 112018, 9123, 1841, 31850,
    131924, 120614, 199945, 184400, 176938, 233245, 142433, 21176, 140414, 106210, 1373, 54006,
    24548, 64459, 27827, 112151, 1054, 71724, 28307, 964, 145034, 106603, 66329, 189005, 57698,
    28362, 118526, 10062, 87612, 166341, 120583, 20460, 119940, 10120, 161537, 135784, 44065,
    235267, 28129, 56666, 211601, 254449, 128770, 184084, 12049, 11005, 122490, 198881, 114302,
    49494, 25309, 114336, 11170, 128149, 210665, 194832, 223511, 209907, 65902, 238210, 210680,
    149642, 136475, 277144, 10334, 145707, 37264, 12394, 99089, 44633, 172009, 20855, 4158, 99104,
    132690, 102554, 135595, 95338, 132707, 240831, 78529, 31820, 94981, 60146, 278153, 166994,
    110232, 115777, 153054, 275109, 208405, 215375, 88647, 254741, 153503, 15618, 158781, 275794,
    224840, 251056, 257945, 7246]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 73532, 165, 176199, 30295, 205985, 47232, 63870, 27264, 24035, 189481, 94715, 78953, 54388,
    27695, 92612, 76584, 1418, 235257, 109637, 189950, 154813, 72475, 92783, 120529, 57130,
    193443, 72289, 107084, 152985, 175579, 32233, 279163, 291259]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [35376, 47232, 68777, 30295, 64095, 78953, 200268, 135185, 76481, 154553, 194819, 24035, 36131,
    19403, 54079, 43596, 27695, 31400, 188745, 48967, 129113, 235257, 109637, 189950, 154813,
    72475, 57036, 193443, 107084, 261422, 266868, 172255, 216408, 152985, 51722, 32233, 78650,
    279818, 227919, 167559]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 35376, 188512, 73532, 127069, 190395, 30295, 63870, 27264, 205985, 43596, 69177, 24035,
    108120, 41313, 54388, 886, 94715, 1418, 136778, 188745, 10045, 267278, 154813, 92783, 57130,
    72289, 241345, 279163, 291259, 186435, 167559]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [35376, 188512, 23930, 73532, 127069, 47232, 30295, 68777, 64095, 24035, 43596, 69177, 108120,
    78953, 151692, 886, 19403, 136778, 129113, 109637, 154813, 92783, 57114, 72669, 72289, 261422,
    266868, 51070, 22760, 152985, 250127, 167559]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 63839, 63812, 68777, 23930, 23906, 105822, 105844, 46784, 35924, 47232, 53869, 249, 112809,
    24070, 100416, 203653, 27245, 71504, 210835, 43709, 204517, 63968, 43126, 64095, 108066,
    54427, 541, 113544, 200179, 166090, 42423, 79021, 135185, 24207, 7766, 206440, 76481, 8800,
    44108, 64624, 71786, 120809, 194827, 64813, 206403, 203723, 73745, 43596, 403, 69611, 1267,
    1373, 24548, 964, 136778, 139764, 135200, 109886, 113495, 1406, 132851, 165498, 9123, 31850,
    140414, 24992, 54006, 886, 27540, 84971, 30800, 26550, 1255, 19403, 45468, 28307, 100554,
    144988, 36626, 145032, 166341, 161537, 44065, 56106, 120614, 10956, 251020, 95091, 210665,
    94396, 154655, 89377, 233245, 31816, 73734, 47971, 48357, 70919, 152184, 106603, 109898,
    36535, 169415, 87585, 87612, 145053, 119940, 254445, 176797, 129113, 211031, 135510, 109637,
    74728, 152218, 155622, 12049, 10995, 198885, 11032, 49494, 122523, 200757, 200773, 12141,
    197559, 3957, 220527, 2535, 86258, 37188, 65918, 261070, 149642, 89375, 114603, 98810, 182542,
    37237, 49579, 216586, 49616, 94420, 86405, 20855, 4158, 142896, 109825, 152157, 102554, 95338,
    22662, 261422, 266868, 207898, 152985, 32233, 78650, 215375, 275262, 153503, 51911, 249834,
    279818, 73278, 222754, 221482, 15988, 107311, 247012, 268901, 6469, 158783, 104451, 227919,
    245259, 45221, 259959, 186430, 158838, 29287, 209068, 193927, 209143, 7246]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35376, 7284, 27165, 7396, 18649, 199263, 160573, 63916, 154553, 200268, 204387, 78770, 317,
    163706, 100644, 54079, 131924, 74036, 34014, 54658, 210988, 24087, 41318, 31391, 26348, 1054,
    223371, 135784, 9587, 44491, 154813, 21176, 193391, 47988, 71137, 190681, 48967, 120583,
    10120, 28129, 56666, 101258, 11170, 80107, 37264, 184400, 176938, 110078, 78529, 56523,
    166994, 51722, 164007, 178898, 208665, 275794, 70467]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [182301, 35378, 27165, 43566, 69068, 68857, 199263, 580, 35892, 160573, 63912, 154553, 78770,
    24956, 200268, 54079, 204387, 53881, 108120, 142156, 163706, 100644, 252662, 78417, 54658,
    199534, 24087, 41318, 31391, 7660, 171449, 169393, 223371, 602, 44491, 20233, 193391, 47988,
    71137, 181117, 1054, 34014, 120583, 55991, 133981, 9587, 84847, 33208, 2615, 3412, 37264,
    184400, 176938, 110078, 229032, 215408, 112675, 284415, 70467]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [188512, 35376, 7284, 7396, 160572, 77125, 63916, 106157, 47697, 100644, 78417, 34014, 1054,
    163706, 54923, 31391, 85611, 74036, 106197, 26348, 108120, 47754, 210988, 135784, 154813,
    21176, 106057, 135246, 84991, 151692, 223371, 139861, 172672, 10120, 127757, 235267, 101258,
    199945, 11170, 223511, 102789, 37264, 184400, 176938, 110078, 76392, 11435, 78529, 56523,
    291236, 166994, 51068, 218632, 160754, 88647, 178898, 168351, 275794, 16415, 29268, 251056,
    250042]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [188512, 35376, 7396, 27165, 35892, 199263, 580, 77125, 63916, 69068, 113326, 252662, 78417,
    106057, 24956, 108120, 142156, 169393, 210988, 193391, 41318, 85611, 54399, 7662, 84991,
    71137, 181117, 199534, 54923, 55225, 154813, 24173, 31391, 47988, 171449, 55991, 10120,
    127757, 197618, 11136, 11170, 44491, 3412, 80107, 184400, 56523, 244164, 51068, 74592, 178898,
    251056, 70467]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [63795, 18377, 63839, 63818, 70598, 7284, 188512, 23930, 35924, 63916, 105834, 73532, 45453,
    127069, 63870, 18428, 43596, 71504, 69177, 53869, 7396, 33190, 47447, 160572, 95974, 190395,
    134364, 176360, 229661, 64178, 85505, 151692, 88527, 31391, 63982, 43126, 47754, 54641, 34014,
    64813, 167934, 369, 64015, 30295, 24962, 135246, 54006, 160615, 88034, 26348, 205985, 70996,
    8800, 200328, 226633, 135200, 108120, 44108, 69078, 223371, 210988, 28129, 210665, 65902,
    74036, 106210, 189868, 27526, 106157, 113495, 19403, 94715, 964, 76584, 106178, 36626, 190681,
    195681, 135784, 246621, 168535, 199945, 28471, 205786, 11005, 86082, 114089, 12205, 154813,
    57523, 232934, 106197, 24208, 29951, 24548, 109886, 27827, 214308, 1255, 1342, 1353, 43943,
    48357, 25086, 45468, 24406, 1418, 139861, 111979, 136778, 144988, 77341, 106603, 249060,
    235152, 142177, 118526, 10045, 189526, 172672, 267278, 254445, 66370, 10120, 161537, 156655,
    235267, 76332, 135878, 188984, 27990, 37032, 25244, 26657, 206519, 122490, 92935, 114302,
    192695, 49492, 25309, 34551, 28554, 11170, 154655, 96742, 49510, 66665, 238220, 34634, 2711,
    96549, 72632, 72669, 132690, 107001, 142739, 102554, 135595, 129306, 72289, 78529, 21176,
    261422, 266868, 235187, 51070, 231689, 291469, 51224, 60527, 153054, 249260, 198358, 103293,
    88647, 254741, 186074, 15628, 250127, 167256, 242934, 283854, 258943, 222769, 138841, 236591,
    257273, 30207, 17177, 62827, 275913, 248767, 236624, 262630]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [3, 16, 78324, 23906, 249, 541, 54658, 108066, 78426, 47278, 47286, 47015, 24070, 41313, 24207,
    112809, 54388, 84971, 194227, 1708, 211952, 121051, 142433, 255228, 224840]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [3, 23906, 249, 27245, 24070, 163706, 100644, 541, 108066, 47697, 203653, 112809, 71786, 194227,
    120614, 106057, 403, 140414, 84971, 112151, 75004, 92823, 200753, 50715, 95091, 3957, 65910,
    225810, 142433, 287660, 115777, 22760, 246701, 215375, 107311, 292760, 255228, 224840]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [78324, 32799, 106059, 47278, 47015, 47286, 451, 29730, 163706, 24207, 108066, 223095, 54388,
    75004, 210999, 194227, 1708, 135910, 105881, 47079, 64385, 77089, 25018, 84971, 131643, 70837,
    184236, 56825, 194282, 200753, 50715, 212238, 225810, 42636, 42647, 11419, 212507, 133432,
    246682, 133474, 191799, 229411, 285607, 256951]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [32799, 249, 36017, 69068, 35892, 163706, 47286, 47015, 451, 93874, 24207, 47697, 192613, 32876,
    203653, 112809, 35477, 54388, 75004, 210999, 37188, 105881, 47079, 64385, 92807, 84971,
    108245, 70837, 131564, 111136, 120614, 48782, 72404, 112039, 176632, 92823, 56825, 95091,
    225810, 42636, 101800, 95338, 142433, 22760, 246682, 246701, 256951]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 63795, 70598, 68777, 188512, 23906, 63916, 23930, 46785, 35924, 69068, 7396, 35892, 249,
    112809, 203653, 85611, 108066, 106057, 204517, 63968, 95974, 580, 77125, 27245, 78417, 31391,
    47697, 151692, 43596, 47754, 35477, 24207, 19403, 70996, 54923, 210988, 33943, 169393, 8800,
    25086, 64243, 47792, 64599, 106197, 1373, 108120, 48024, 1029, 106157, 48357, 964, 223371,
    172672, 73734, 135200, 84971, 26550, 108245, 180459, 43202, 69078, 45468, 1418, 136778, 48492,
    10045, 49841, 33664, 164616, 120614, 95091, 154813, 76392, 112336, 132690, 142873, 101811,
    242843, 1971, 135246, 109886, 145032, 176797, 10120, 129113, 211031, 127757, 101258, 92823,
    205786, 251020, 152001, 192695, 25309, 11170, 12141, 197559, 94396, 37188, 238220, 65910,
    30931, 102789, 225810, 149642, 96549, 2766, 129050, 2773, 72669, 24871, 145826, 120073,
    109825, 135595, 95338, 233245, 37561, 31816, 56523, 244164, 287660, 266868, 51068, 22760,
    146814, 51224, 246682, 246701, 160754, 103269, 270847, 236340, 82051, 283373, 215375, 241579,
    147482, 162769, 221482, 107311, 248570, 259959, 29268, 288208, 209068, 167598, 33762, 226612]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63812, 63839, 159835, 190395, 33190, 541, 53869, 7284, 64095, 69177, 160572, 45453, 43126, 483,
    34014, 403, 30295, 44108, 127069, 64015, 140414, 26348, 84991, 113495, 36626, 135784, 199945,
    142433, 21176, 71504, 1267, 106210, 24548, 112151, 24406, 75004, 111979, 144988, 66329,
    113356, 161537, 235267, 9123, 49494, 189263, 200753, 210665, 3957, 220527, 96742, 31680,
    57114, 102554, 78529, 153054, 275262, 88647, 167256, 224840]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63812, 63839, 32799, 105822, 73527, 53869, 537, 64095, 18675, 403, 44108, 199534, 100416,
    140414, 54399, 113495, 181117, 257362, 198971, 199945, 1267, 24548, 27540, 84991, 112151,
    142156, 144988, 66321, 55991, 165498, 12049, 11136, 200753, 200773, 210665, 3957, 220527,
    44461, 44491, 225395, 102554, 125892, 142433, 229019, 175689, 152985, 74592, 275262, 23124]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63818, 32799, 190395, 33190, 27165, 63870, 69177, 7284, 160572, 45453, 24173, 43126, 46771,
    205985, 30295, 44108, 549, 34014, 127069, 26348, 84991, 113495, 1353, 24406, 94715, 75004,
    29978, 199945, 21176, 64385, 92807, 106210, 24548, 27540, 76584, 144988, 198971, 101179,
    66370, 181694, 135784, 114313, 66665, 225395, 142678, 142739, 102554, 78529, 90409, 84718,
    142433, 229019, 222948, 130527, 236329, 116267, 171093]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [32799, 73527, 190395, 111617, 27165, 63870, 69177, 160572, 41318, 45453, 24173, 33183, 83717,
    18675, 106079, 46771, 8452, 1434, 651, 549, 29978, 127069, 140414, 100987, 75004, 34096,
    198971, 199945, 12036, 127760, 12108, 120567, 64393, 27540, 84991, 55194, 194243, 181694,
    135784, 109637, 106826, 79979, 11136, 66665, 37734, 225395, 269849, 14623, 175689, 247426,
    222948, 196541, 275262, 252440, 263821]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 23947, 23906, 63878, 131354, 134336, 134873, 63912, 105846, 35892, 203635, 35924, 73527,
    69068, 30261, 150233, 77051, 203653, 204517, 249, 100503, 113326, 43079, 212312, 24207, 18801,
    46490, 18707, 83732, 27324, 24036, 189636, 7611, 36039, 53992, 210835, 339, 193391, 41318,
    74037, 200052, 30792, 8083, 42423, 78417, 419, 27245, 161278, 151624, 47532, 27216, 47613,
    638, 109458, 225935, 199263, 134421, 169393, 24654, 76824, 200282, 54029, 100101, 64624,
    32859, 71613, 222099, 150382, 987, 36112, 100768, 150751, 194827, 134503, 1373, 111659, 87187,
    76260, 100909, 206460, 194773, 31492, 210530, 46563, 151458, 131385, 36267, 257362, 188268,
    183293, 169109, 76797, 199534, 54399, 30800, 215737, 54551, 73745, 140414, 135200, 24992,
    88921, 47971, 19403, 83950, 171449, 109126, 180459, 8448, 181117, 73734, 65405, 65423, 84991,
    142156, 70919, 134484, 27540, 24588, 135439, 85238, 142785, 48554, 72349, 2074, 216134, 79620,
    161496, 65490, 128947, 220365, 9406, 21277, 172080, 150257, 83836, 109898, 200524, 10776,
    165498, 133854, 10132, 250951, 109637, 168484, 78447, 55052, 55859, 214388, 131651, 98896,
    36611, 199400, 136778, 55225, 172528, 83983, 140561, 55991, 200011, 211031, 215110, 150757,
    131904, 65599, 164843, 19805, 24792, 2398, 36985, 26550, 278206, 175516, 1564, 160030, 3001,
    79653, 57672, 134524, 194853, 189526, 9113, 20549, 56274, 85259, 198885, 65864, 195623, 96795,
    89318, 99005, 102804, 37734, 225810, 118566, 114603, 84853, 49579, 21677, 20781, 156979,
    58671, 247531, 277108, 211040, 76392, 102369, 72652, 99768, 114476, 109797, 57310, 233658,
    69968, 35690, 66922, 66975, 90327, 156751, 98850, 222498, 58460, 94187, 90363, 31816, 125892,
    87649, 155618, 109987, 10916, 206879, 114257, 197618, 28205, 194439, 150511, 197549, 151984,
    127760, 86213, 152001, 149588, 11032, 77363, 33059, 122530, 44461, 37188, 102772, 156435,
    111399, 44491, 65918, 219287, 122655, 134246, 99033, 165167, 127784, 89377, 89399, 80095,
    49596, 86362, 31669, 86405, 227144, 129390, 136064, 12394, 11314, 142842, 44632, 2690, 121038,
    3612, 2766, 20952, 37377, 72679, 69920, 225993, 136157, 77397, 233679, 66956, 120868, 218305,
    25591, 233757, 223551, 37944, 152157, 95338, 96038, 106474, 110198, 57559, 242843, 4299,
    160109, 89820, 25643, 121995, 154762, 200727, 145302, 99802, 164388, 87203, 88484, 28672,
    180593, 41697, 10334, 28717, 214365, 96539, 112334, 142678, 31696, 72669, 101811, 10457,
    106993, 282462, 180641, 26946, 43295, 184545, 96956, 189986, 207030, 84089, 77722, 150526,
    155574, 13134, 77770, 21148, 145525, 156886, 233245, 22234, 225382, 93857, 107066, 248069,
    114855, 129483, 134035, 269342, 215766, 157135, 199632, 166536, 194473, 231068, 268456, 38142,
    283053, 162206, 223780, 97256, 201317, 285723, 169014, 207296, 122994, 270283, 59376, 136992,
    215707, 44980, 259775, 220735, 252073, 25738, 238753, 207464, 240302, 150293, 285000, 97610,
    244877, 201531, 267395, 220784, 240098, 272783, 201768, 185232, 224064, 87862, 67579, 84942,
    185276, 262376, 142282, 170727, 99578, 67637, 81370, 244164, 198520, 75658, 130117, 81461,
    249199, 178290, 282555, 249221, 240676, 146701, 278021, 229032, 260413, 108713, 130253,
    281954, 203991, 185398, 153006, 133474, 74592, 60542, 51315, 290637, 244973, 249260, 249273,
    158074, 5380, 5394, 123841, 249301, 103353, 290413, 178364, 39084, 75790, 14927, 252603,
    249327, 208009, 103451, 249334, 246369, 248411, 111502]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [270354, 158330, 208170, 249397, 249425, 208235, 279362, 71360, 247548, 247801, 249452, 210781,
    280862, 202249, 160240, 251516, 290555, 84359, 249456, 174040, 61369, 246889, 216253, 153407,
    249482, 82032, 147230, 73247, 187874, 215375, 275262, 15521, 291044, 124354, 73262, 67902,
    241579, 31044, 202392, 265788, 278738, 112588, 257023, 165772, 52050, 186104, 104082, 162636,
    73278, 104246, 199698, 211820, 162785, 61793, 273844, 247012, 116919, 249631, 42054, 6605,
    280653, 45187, 208761, 227964, 82655, 269280, 174318, 259959, 247182, 229635, 186430, 143624,
    31085, 250768, 202678, 188029, 112688, 46905, 74333, 251669, 228042, 138519, 224902, 249712,
    188042, 138605, 189045, 16641, 138648, 226600, 237172, 138687, 208997, 153668, 260558, 68253,
    43383, 246331, 6939, 16850, 169382, 159044, 143756, 167598, 40428, 47193, 40476, 246023,
    226612]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43, 47232, 26133, 27165, 193362, 7315, 63812, 23930, 24027, 68819, 105822, 68777, 182413,
    182301, 64036, 30282, 35989, 71518, 43596, 64095, 64161, 18699, 47467, 29701, 100416, 108066,
    63968, 24956, 35477, 120567, 112809, 106057, 76481, 7766, 74089, 36384, 71643, 69655, 89018,
    193625, 27650, 209835, 8176, 19744, 537, 111898, 176327, 121543, 79021, 111232, 580, 252662,
    78369, 75078, 47819, 77125, 71786, 156600, 120809, 8539, 43126, 1267, 46912, 886, 44108, 1406,
    230970, 194697, 121921, 47792, 203723, 135185, 8430, 877, 71137, 70965, 109886, 1255, 964,
    121814, 206424, 131791, 7662, 106343, 36296, 54658, 132851, 169586, 177012, 173402, 50665,
    12141, 3957, 168605, 71131, 48139, 1971, 77032, 43999, 113726, 131800, 41631, 151061, 56555,
    174992, 145032, 113805, 120583, 111331, 9146, 136792, 109956, 211072, 69492, 122523, 155643,
    200757, 37699, 145361, 2615, 37237, 216586, 168618, 250143, 110123, 160008, 216720, 29933,
    84971, 24225, 924, 100554, 71951, 55063, 55101, 66230, 86000, 144988, 48452, 166341, 231039,
    176797, 119976, 74728, 120614, 57773, 251020, 12049, 92708, 99808, 200773, 197559, 12146,
    84847, 154655, 80014, 33208, 31657, 113266, 3412, 49616, 140696, 21762, 35671, 176952, 173504,
    161848, 26836, 219067, 109825, 72274, 4237, 34761, 86573, 86146, 11814, 58905, 250213, 207194,
    30070, 233933, 242737, 87792, 129654, 115335, 157281, 13469, 227177, 166747, 255775, 175094,
    250361, 212921, 250387, 223868, 74575, 214959, 13920, 261000, 51126, 118664, 207898, 152985,
    211129, 130414, 51564, 137858, 160798, 213291, 143393, 78650, 6196, 51911, 208470, 249834,
    279818, 222754, 292846, 107311, 202605, 6469, 250634, 158783, 291981, 62437, 245332, 209068,
    213690, 23401, 82875, 29367, 211701]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [88322, 78770, 68857, 78725, 53881, 403, 166090, 45446, 46784, 53869, 24087, 190406, 160573,
    200268, 274465, 43709, 54105, 244705, 206403, 204397, 8800, 24512, 74687, 41588, 108120,
    24406, 46842, 100976, 211525, 151087, 24070, 92403, 181068, 83790, 64556, 36372, 219008,
    252517, 9063, 36886, 145053, 9591, 160040, 56892, 57282, 69611, 26709, 47988, 24548, 113495,
    1054, 48357, 19636, 1992, 114171, 19891, 36626, 119940, 128800, 71042, 180479, 25182, 161537,
    79266, 57841, 210665, 50256, 188315, 3403, 72572, 50833, 134448, 57261, 152353, 127938,
    212810, 227197, 4594, 251248, 269166, 146233, 176092, 38440, 204954, 118815, 208037, 227530,
    5881, 249108, 215018, 213590, 52403, 160834, 284415]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [74659, 117, 88322, 189698, 53869, 53881, 100449, 69544, 45446, 160573, 200268, 274465, 78725,
    24087, 30417, 244705, 19471, 206403, 204397, 46784, 24070, 205929, 19729, 100976, 106079,
    113615, 252517, 55264, 7643, 317, 41588, 69611, 181068, 19228, 219008, 19636, 135368, 151735,
    26709, 24550, 106366, 46842, 114171, 86163, 55201, 149391, 128800, 180479, 161537, 79266,
    101348, 79446, 57841, 173158, 66665, 34661, 229740, 89498, 211928, 134448, 114714, 89677,
    152353, 156908, 35744, 212810, 140969, 175689, 199902, 204954, 246833, 227530, 120236, 158691,
    213590, 52403, 213764]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63795, 188512, 176246, 403, 24173, 85611, 274465, 190406, 113544, 54105, 200132, 244705, 7396,
    92403, 211525, 219008, 53869, 41589, 108120, 24406, 54923, 114171, 36886, 160040, 11136,
    57282, 73599, 113495, 48357, 46842, 83790, 106079, 1992, 71042, 10120, 263831, 173158, 210665,
    220527, 94396, 50257, 145691, 188315, 120072, 127938, 115087, 250250, 233944, 168322, 113001,
    87908, 51068, 175689, 51224, 208037, 120236, 249108, 61688, 162769, 284415]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [63795, 188512, 74659, 18675, 78725, 24173, 189698, 160573, 85611, 204397, 30417, 27295, 7643,
    317, 100976, 651, 113615, 29978, 205929, 64599, 87351, 181068, 106079, 55264, 173158, 48357,
    19743, 46842, 183711, 149391, 71042, 79446, 205786, 263831, 66665, 260971, 211928, 134448,
    212810, 175689, 51224, 120236, 249108, 158691]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 27165, 7315, 74659, 68829, 105822, 68777, 117, 69544, 27200, 35877, 182301, 182413, 189698,
    112809, 64161, 45446, 7643, 176209, 181480, 43652, 64095, 64036, 43596, 30282, 85778, 160573,
    63968, 100449, 71518, 100416, 76489, 120567, 317, 24956, 204397, 7766, 144273, 78725, 27295,
    205929, 215726, 54680, 106079, 19471, 85827, 206424, 155455, 43925, 172832, 131458, 121921,
    206403, 19636, 79021, 252517, 69578, 43942, 203723, 120809, 71643, 877, 8176, 79219, 1406,
    64947, 537, 651, 84644, 77125, 135185, 1267, 89018, 524, 121814, 252662, 30417, 190442, 36296,
    206016, 47819, 216758, 87351, 164814, 100976, 65426, 113615, 47792, 214880, 8539, 161558,
    7662, 8430, 71137, 107739, 43202, 19729, 46842, 111898, 93805, 43165, 54627, 132563, 19228,
    219494, 190557, 3016, 1781, 55661, 3957, 168605, 77139, 151735, 181068, 8118, 1029, 118425,
    106366, 131800, 65053, 135368, 66230, 86163, 192789, 226012, 184241, 65559, 149391, 19951,
    101467, 235257, 120507, 74728, 79446, 79790, 177012, 57773, 50032, 200749, 122523, 173158,
    200773, 12141, 12146, 31657, 66665, 3332, 37237, 168618, 175025, 215759, 3686, 114660, 216720,
    29929, 28900, 151849, 128662, 48139, 215462, 1971, 24225, 34143, 41631, 24670, 100554, 9051,
    144141, 86000, 128991, 111954, 79380, 49840, 136376, 166341, 120583, 72186, 180479, 111331,
    101348, 111136, 109964, 69850, 122132, 205786, 203820, 251020, 92708, 79514, 12092, 25293,
    20710, 197559, 86258, 33208, 177048, 86290, 269849, 216578, 204624, 34641, 34661, 161680,
    156813, 72250, 169856, 96923, 2897, 212357, 134448, 66863, 89667, 4239, 110910, 34761, 86573,
    26528, 201001, 77780, 140920, 12858, 11814, 35744, 34810, 122834, 151155, 274443, 212810,
    129654, 4478, 13424, 67359, 227177, 255775, 136948, 140969, 223850, 123223, 149859, 214959,
    4935, 201744, 137677, 22626, 78048, 282399, 247692, 237211, 263670, 121124, 51126, 51239,
    171672, 150592, 219139, 153054, 204924, 199902, 130414, 204954, 121219, 182395, 103412, 51564,
    236280, 137858, 160798, 213291, 248471, 153422, 143393, 213370, 283661, 163994, 15720, 186093,
    147482, 293819, 158691, 174205, 178849, 230275, 269837, 39761, 214691, 260533, 213590, 285465,
    131008, 257778, 165051, 291981, 257303, 52598, 208874, 62437, 245334, 82820, 82875, 16927,
    233470, 232497, 138965]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [24027, 63812, 88322, 26133, 193362, 24087, 108066, 47353, 18834, 35477, 112151, 36384, 53869,
    53881, 33647, 121543, 132851, 55011, 188550, 46912, 27827, 19744, 176327, 27473, 574, 46784,
    24070, 43643, 47467, 88880, 109886, 193625, 71786, 113805, 140625, 50665, 29701, 43126, 88560,
    924, 134824, 113726, 71724, 69655, 55101, 113911, 144988, 55201, 176797, 79266, 120614,
    155641, 200757, 154655, 80014, 80458, 21762, 161742, 30498, 212501, 136130, 86146, 59163,
    201329, 175094, 75749, 81656, 5412, 236329, 265092, 78650, 213690, 213764]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [63795, 88322, 70610, 26133, 35396, 105835, 108066, 205224, 53881, 47500, 18675, 47353, 200143,
    68839, 33647, 27406, 176327, 27473, 121543, 64797, 46912, 183801, 120544, 46784, 188550,
    43643, 43126, 24622, 88880, 119750, 107869, 3703, 88560, 27827, 134824, 574, 71786, 3075,
    101021, 56087, 79266, 107816, 167996, 96322, 50764, 30498, 136130, 144156, 22162, 67170, 2971,
    59163, 256158, 257495, 46287, 227376, 229018, 181953, 75749, 81656, 236305, 236329, 265093,
    213690, 213764]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63795, 24027, 188512, 193362, 26133, 47500, 108066, 105835, 205224, 18675, 35989, 27473, 46912,
    64797, 36384, 176327, 121543, 29978, 71786, 29701, 109886, 111232, 169586, 27805, 119750,
    107869, 3703, 43126, 113726, 48357, 209835, 55101, 135674, 48452, 10120, 79266, 161582,
    120614, 155643, 200757, 50764, 30498, 166445, 144156, 207070, 2971, 59163, 257491, 227376,
    14623, 51224, 75749, 81656, 236305, 103910, 132401, 249834, 213690]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63795, 70610, 35396, 105835, 43702, 188538, 47500, 205224, 47353, 18675, 108093, 68839, 188550,
    27473, 29978, 135674, 88880, 99739, 169586, 27805, 119750, 107816, 107869, 223474, 194313,
    181634, 134824, 48388, 2190, 136350, 3075, 11885, 10120, 101021, 56087, 79266, 161582, 49920,
    242090, 50764, 193577, 110096, 166445, 136130, 22162, 207070, 2971, 59163, 257491, 227376,
    229018, 225855, 51224, 75749, 207933, 236305, 213690]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [63795, 188512, 27165, 68777, 24027, 68819, 111617, 23930, 70634, 76760, 182413, 24173, 64036,
    35989, 85131, 18699, 112809, 43596, 106057, 85611, 18675, 108066, 76489, 87309, 215726,
    225958, 127010, 76523, 549, 580, 100554, 34096, 167947, 43779, 24129, 8725, 214308, 78969,
    54105, 30417, 144099, 131791, 64393, 164814, 113726, 183711, 106079, 54717, 71923, 85742,
    77125, 205378, 43202, 48357, 281359, 651, 84644, 79078, 36296, 209835, 168956, 64599, 71643,
    1267, 8176, 87351, 144273, 54085, 165257, 135086, 205746, 216758, 70965, 48024, 1029, 106157,
    964, 29978, 47819, 198971, 1971, 886, 109886, 98747, 168552, 111136, 11136, 161848, 41589,
    8430, 108245, 71910, 36835, 55101, 211008, 86000, 10674, 36649, 169586, 133125, 188809, 20472,
    176797, 9520, 10120, 9146, 195512, 189016, 263831, 96700, 190488, 199588, 120015, 79979,
    173158, 37699, 96743, 66665, 46106, 45890, 24871, 145826, 211928, 89644, 75390, 247948,
    161906, 73715, 129283, 56523, 31589, 84971, 924, 34079, 55063, 66230, 175006, 85857, 145032,
    27911, 71042, 129113, 57727, 168370, 161582, 37642, 120614, 222424, 205786, 92708, 12108,
    107878, 258674, 200769, 197559, 145792, 86290, 149642, 119870, 120072, 142890, 102467, 80551,
    25485, 226026, 145488, 145216, 109825, 57493, 110910, 201001, 136724, 50552, 210077, 250213,
    115087, 13255, 253830, 252554, 256156, 115335, 250387, 229945, 149869, 168322, 252311, 97728,
    178049, 269590, 22618, 137677, 250511, 91329, 133444, 292400, 248234, 51068, 22760, 175689,
    118664, 51224, 246682, 247445, 120236, 265191, 147095, 67832, 143393, 191766, 249114, 132401,
    194729, 249834, 164029, 258538, 147482, 292846, 126591, 162769, 178898, 268378, 240459,
    131121, 124808, 274456, 148036, 217798, 226667, 232414, 198032, 158986, 32461, 245334, 209068,
    153737, 82875, 29350, 211701]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [33844, 35, 26133, 105822, 63812, 7314, 18401, 26185, 46785, 95974, 200132, 44108, 176246, 537,
    183903, 219008, 71786, 100416, 64095, 135045, 121543, 156592, 92403, 63968, 108120, 131430,
    83790, 54923, 135185, 210988, 120507, 136792, 190273, 84829, 50665, 11170, 120567, 7662, 877,
    106343, 73599, 47792, 144988, 120583, 160040, 87475, 69492, 200753, 3957, 220527, 80014,
    100128, 113266, 225395, 219833, 57282, 102554, 4237, 248259, 185310, 247692, 152985, 219139,
    81656, 208470, 202605, 251056, 112711, 62437, 202908]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 74657, 105822, 26133, 7315, 35372, 30282, 78725, 205929, 64161, 189698, 182301, 105835,
    100416, 27295, 317, 63968, 64253, 206424, 131458, 29701, 113615, 121543, 71786, 135185, 37751,
    131992, 64095, 120567, 133208, 46912, 230970, 93805, 8539, 151061, 233764, 226002, 149391,
    166341, 120507, 80014, 113266, 260971, 219833, 4237, 7662, 1406, 41631, 132762, 121814,
    176327, 47792, 9051, 55264, 120583, 79446, 109956, 57773, 50032, 87475, 200749, 107869, 12146,
    3957, 2546, 31657, 50764, 12217, 166447, 2897, 212363, 180630, 29929, 77780, 151155, 282474,
    129654, 204867, 201744, 5166, 22626, 185310, 14623, 157954, 247692, 51126, 219139, 81656,
    103910, 208470, 87945, 186093, 158691, 67988, 62437]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [33844, 45436, 70598, 74022, 35372, 7314, 18401, 83717, 190395, 95974, 118282, 35966, 31391,
    33183, 74064, 183903, 47754, 92403, 176246, 127069, 33864, 106197, 128523, 151692, 226002,
    108120, 33943, 135151, 135045, 121543, 54923, 190187, 181708, 46785, 63968, 1418, 100762,
    210988, 55194, 172672, 151087, 12036, 190273, 108594, 30864, 34634, 120567, 69078, 100987,
    47792, 19908, 48492, 49841, 135501, 160040, 84829, 102766, 122461, 262763, 100128, 11215,
    113266, 102789, 37751, 225395, 181551, 2891, 219833, 4237, 182665, 14623, 187755, 247426,
    246726, 219139, 81656, 283473, 227583, 289857, 153578, 186146, 241714, 221499, 202605, 202909]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [76146, 74657, 7315, 35372, 205224, 24156, 100416, 199544, 46785, 95974, 33190, 795, 189819,
    85771, 205929, 96011, 28078, 30282, 131458, 7881, 47843, 171869, 206424, 226002, 134884,
    19570, 45527, 45922, 233764, 27295, 106197, 34143, 111321, 106366, 1406, 225916, 55194,
    166341, 120583, 50664, 131970, 37751, 34634, 120567, 118317, 47913, 20246, 133208, 48139,
    134231, 41631, 524, 132762, 100762, 132563, 47792, 65053, 96208, 12036, 190273, 106812,
    108594, 134565, 28572, 3957, 11215, 50764, 131992, 12217, 37324, 260971, 2891, 114482, 180630,
    119188, 220327, 43277, 25552, 77780, 190963, 195924, 173555, 201721, 241241, 196247, 146531,
    22626, 182665, 185306, 225426, 157954, 247692, 247426, 107187, 246726, 219143, 220958, 253102,
    15384, 226708, 289857]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [63795, 188512, 27165, 7315, 68777, 74657, 108093, 35877, 70634, 105835, 182301, 182413, 47500,
    78725, 43596, 189698, 100416, 64161, 331, 18768, 7643, 68839, 27295, 188538, 205224, 317,
    96011, 85611, 87309, 18675, 29775, 106079, 106057, 76489, 47843, 205929, 189153, 172832,
    131458, 651, 225916, 549, 225958, 206424, 155455, 33190, 127010, 795, 98692, 204397, 30447,
    64778, 43202, 46842, 132762, 183711, 29978, 77125, 43942, 524, 84644, 30417, 36296, 135086,
    34096, 85771, 205378, 43089, 877, 1240, 113615, 45527, 132563, 48139, 87351, 181058, 1406,
    64534, 19570, 168956, 216758, 226012, 181634, 70965, 48024, 1029, 1326, 131802, 113691,
    139929, 214880, 200459, 211008, 190557, 135674, 169586, 233764, 140544, 169617, 149391, 48526,
    120583, 107816, 232539, 131992, 85194, 64393, 77139, 7662, 34143, 135296, 118425, 46553,
    48357, 19743, 41631, 96208, 135442, 2190, 3075, 10045, 166341, 10120, 56641, 111331, 27805,
    111136, 79446, 128771, 238548, 12092, 173158, 12141, 66665, 86290, 161848, 37324, 260971,
    3686, 220327, 25552, 199627, 232923, 144156, 34761, 194313, 151849, 26732, 1483, 9051, 66230,
    55873, 45922, 113911, 86000, 84675, 128991, 111954, 86163, 10674, 27898, 177406, 106623,
    171518, 72186, 56032, 101348, 161582, 49920, 227132, 109956, 266481, 205786, 211072, 79883,
    92708, 87475, 125935, 56851, 34498, 200749, 107869, 200773, 129195, 3957, 30864, 33210, 2546,
    152061, 50764, 28216, 12217, 114419, 110096, 72250, 57169, 166445, 211928, 44670, 212363,
    180630, 161900, 195767, 85009, 226026, 102930, 145488, 57493, 46676, 201001, 77780, 207070,
    108390, 181340, 140921, 50552, 11814, 2971, 166518, 151155, 59163, 129654, 252554, 290669,
    13424, 152575, 146094, 223850, 99480, 4905, 123223, 149859, 4935, 222893, 185057, 220803,
    196247, 230026, 129880, 279569, 47159, 269624, 205846, 137677, 22626, 227376, 30701, 229018,
    185310, 157954, 247692, 175689, 237211, 263670, 216408, 51224, 107187, 171672, 234219, 219139,
    130337, 204924, 247453, 236305, 120236, 158446, 253102, 221206, 226223, 15384, 110416, 174087,
    189602, 242734, 283661, 292651, 186093, 215888, 158691, 252403, 175755, 178849, 266651,
    202553, 292760, 260533, 240459, 121485, 131165, 148036, 217798, 209019, 245334, 82820, 121405]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35, 24027, 105822, 63870, 112809, 111617, 68829, 24173, 18699, 27200, 35989, 30282, 117, 64036,
    63968, 8176, 206403, 108066, 47819, 64095, 78969, 64253, 47792, 135185, 34634, 1267, 215462,
    113726, 188957, 121814, 100554, 93805, 8539, 55188, 119750, 50032, 37751, 24871, 120567,
    64599, 41589, 71643, 133208, 164814, 144273, 209835, 151061, 85857, 65000, 27911, 71042,
    176797, 211253, 120507, 120614, 122132, 79514, 37699, 166452, 145792, 113266, 30498, 169856,
    96923, 2897, 110910, 28900, 32108, 269590, 275604, 216008, 108783, 143393, 249834, 147482,
    293819, 174205, 292846, 29350]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [18360, 70610, 105822, 68829, 112809, 43702, 27200, 78794, 92548, 35396, 128603, 64036, 43897,
    134884, 85131, 100645, 181480, 27473, 85742, 206403, 99739, 149247, 121814, 19237, 47819,
    42414, 47353, 8176, 94686, 31422, 47792, 71643, 1267, 1965, 24540, 215462, 48269, 47936,
    134824, 65426, 100554, 93805, 263771, 135185, 8539, 80291, 144421, 223474, 8430, 29951,
    182427, 100976, 188957, 99759, 19228, 65000, 136350, 182452, 180479, 101023, 74728, 69850,
    122132, 79514, 86258, 166452, 31657, 169856, 96923, 2897, 136138, 89667, 25485, 57471, 66990,
    21074, 22162, 28900, 58513, 4536, 67359, 162435, 32108, 146541, 51239, 207933, 220958, 216008,
    215855, 108783, 111519, 73195, 178737, 153422, 143393, 108806, 214691, 285465, 208874, 272557,
    213690]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [76146, 35372, 24173, 112809, 111617, 192580, 92548, 24156, 64036, 43897, 142306, 134884, 7881,
    255500, 78969, 199544, 64790, 118370, 85742, 35989, 85131, 131789, 188957, 113726, 165257,
    171869, 47819, 55188, 8176, 8725, 94670, 111321, 225968, 27518, 263771, 50664, 34634, 24871,
    102467, 47913, 64599, 20246, 1267, 214308, 47936, 65426, 54709, 151061, 80291, 27911, 71042,
    122132, 263831, 190273, 106812, 28572, 11215, 37751, 109543, 2891, 223474, 72692, 86101,
    140942, 190963, 292823, 162439, 146531, 130172, 247426, 246726, 220958, 229279, 256692, 73195,
    143393, 249114]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [76146, 27, 47250, 180264, 112809, 111617, 192580, 53868, 24173, 92548, 105822, 68829, 24156,
    142306, 199544, 43702, 134884, 255500, 35989, 128019, 176449, 118370, 117, 131789, 113514,
    94686, 171869, 206403, 71680, 93805, 263771, 211583, 71042, 50664, 118317, 64599, 215462,
    176485, 214308, 963, 87519, 80291, 65000, 27911, 114023, 166452, 11215, 37751, 2891, 72692,
    57471, 140942, 4536, 220958, 229279, 175988]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [33844, 63795, 32799, 70598, 7304, 7314, 46785, 18401, 35892, 70634, 63870, 26185, 35926, 69068,
    35991, 43081, 176246, 190395, 33505, 33183, 7410, 33190, 18884, 95974, 105859, 69177, 45453,
    36017, 74064, 127069, 92403, 74687, 24129, 24207, 369, 46488, 78891, 100762, 85182, 169470,
    150389, 154562, 54107, 128523, 121455, 26312, 88527, 257347, 32876, 161241, 34112, 25086,
    1971, 1434, 183903, 223371, 189864, 48246, 24680, 19246, 45468, 75004, 210988, 64385, 92807,
    77061, 76826, 33943, 24588, 221995, 964, 189153, 1418, 64599, 108120, 24654, 106157, 20277,
    106197, 1207, 109886, 69078, 1342, 31492, 133208, 135200, 108245, 41589, 189151, 119920,
    19908, 235152, 48411, 127466, 28381, 10759, 10062, 189526, 48672, 48698, 49213, 9278, 135878,
    41433, 94896, 151937, 248021, 74469, 27526, 27426, 189514, 36886, 36661, 48482, 172672, 65571,
    10087, 49865, 151769, 128737, 260084, 135501, 65245, 189420, 131924, 41694, 189781, 96194,
    27990, 171969, 140074, 80306, 66460, 159871, 42477, 11860, 193641, 101435, 198971, 55271,
    181694, 9534, 79763, 211031, 72026, 204450, 26651, 69772, 142426, 9317, 79815, 49275, 66502,
    56825, 12036, 106826, 84036, 129160, 194282, 74483, 56892, 11112, 25317, 203830, 79990,
    131956, 30930, 119178, 155661, 11508, 10492, 175665, 219080, 12722, 129306, 257191, 209977,
    24927, 57559, 99263, 2979, 135784, 30620, 187580, 32993, 190595, 225589, 154619, 181735,
    102766, 145322, 192695, 205239, 206292, 87727, 189541, 169988, 79535, 174968, 2533, 49510,
    12205, 96795, 28611, 145691, 122641, 80409, 134242, 89344, 80433, 31680, 112334, 229847,
    96549, 112344, 3663, 2773, 187630, 96898, 24871, 57169, 140330, 134455, 57197, 111016, 69942,
    140780, 75390, 156879, 66939, 37902, 235498, 25511, 210028, 189986, 86528, 12630, 75260,
    187731, 189917, 11647, 38047, 215694, 4237, 129283, 96648, 155572, 57542, 4299, 102610,
    140921, 160099, 84714, 57647, 12872, 135627, 101338, 235267, 168283, 258983, 248038, 154772,
    84840, 86258, 96812, 225810, 37751, 166469, 3612, 145200, 42636, 101800, 24819, 142873,
    126040, 99843, 66836, 189888, 75369, 66956, 190324, 70106, 66975, 109845, 57493, 152157,
    118613, 34784, 72813, 154874, 31589, 248234, 111162, 266868, 182665, 249857, 227399, 248259,
    134282, 178290, 203963, 282395, 81516, 119492, 67664, 60322, 280258, 272827, 185363, 203972,
    248309, 115814, 51224, 246682, 246726, 115897, 185472, 222948, 81656, 231774, 158074, 246526,
    236230, 244647, 111762, 5741, 22930, 237485, 25915, 248432, 214976, 289688, 121646, 247544,
    247567, 224461, 29160, 183522, 226223, 85367, 282636, 260475, 67832, 251516, 103714, 266360,
    288791, 248470, 51745, 238300, 248495, 270407, 232023, 153383, 153407, 124192, 185979, 153451,
    124244, 150966, 195417, 283373, 15506, 189612, 275287, 51887, 126262, 119641, 15570, 67916,
    150029, 15628, 155196, 147405, 29209, 151285, 168089, 193477, 127391, 82288, 248540, 235367,
    248554, 61688, 274375, 213508, 82326, 258935, 39735, 221499, 248570, 252440, 234543, 82427,
    193319, 6409, 186539, 186547, 40190, 251685, 68216, 138601, 104901, 117246, 212148, 290049,
    131203, 199469, 124962, 141507, 104976, 289652, 153707, 209068, 70462, 52678, 248576, 6976,
    105102, 156211, 248604, 221623, 188672, 110716, 117505, 165864, 105220, 110738, 159226, 53058,
    199762, 251825, 182771, 199332, 193544, 154052, 188924, 30207, 266591, 275913, 248767, 192288,
    91648, 171259, 179510, 154204, 150178, 203221, 209321, 154246]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [84949, 148591, 197218, 117824, 91944, 214038, 17569, 248835, 63295, 108951, 98295, 148778,
    95773, 245685, 187161, 274391, 63298, 179768, 125653, 286360, 174803, 255415, 17770, 35820,
    273533, 139301, 167887, 23676, 172493, 159663, 269770, 261980, 98507, 95847, 148975, 291196,
    282755, 244683, 228573, 143948, 68680, 187418, 139608, 163679, 171421, 26124, 53699, 105765,
    273607]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [18377, 214869, 23947, 188520, 7340, 63916, 63902, 73532, 24027, 47286, 105881, 105834, 85505,
    7396, 41313, 85536, 7440, 88034, 85120, 125760, 33864, 27331, 100467, 87381, 142306, 106059,
    8151, 31391, 29701, 47015, 85566, 144273, 47697, 93874, 215721, 220165, 255512, 194773, 43126,
    24962, 26370, 47748, 189364, 160615, 34014, 274465, 43779, 30295, 150751, 151692, 26412,
    128715, 229697, 212322, 98719, 302, 54388, 100101, 29752, 190256, 47772, 74897, 70996, 36126,
    131791, 65405, 106210, 71910, 73599, 131641, 214308, 113712, 100811, 100909, 24457, 205985,
    19256, 134805, 206713, 211601, 101408, 102908, 47079, 886, 24562, 8725, 183753, 100792, 1255,
    70837, 111979, 144988, 127086, 182463, 48576, 128090, 9579, 49108, 161558, 128129, 88974,
    79800, 112218, 26657, 11933, 56756, 26794, 199945, 28471, 20681, 28554, 145678, 96734, 100270,
    76396, 145826, 166447, 161875, 3733, 37477, 42898, 89716, 184357, 10514, 12642, 198509, 71306,
    100954, 1029, 19701, 70806, 1353, 142155, 249060, 184236, 169586, 126719, 101179, 10120,
    133854, 250951, 131564, 27805, 28129, 168370, 34464, 168535, 33664, 188636, 65649, 149425,
    135866, 76332, 10268, 10277, 189202, 25244, 55821, 50073, 205786, 152278, 11005, 69492,
    157053, 155641, 50672, 11170, 212238, 86082, 89961, 113266, 34634, 125989, 122256, 218408,
    111439, 136604, 72632, 195736, 31749, 120073, 89644, 107001, 120681, 25425, 77397, 232711,
    164261, 226060, 102519, 85304, 142739, 133803, 38052, 99239, 41846, 50886, 50552, 76629,
    133432, 75661, 235187, 103137, 249221, 51068, 231689, 60807, 141246, 232768, 236329, 175616,
    264399, 236357, 147095, 73247, 153468, 248518, 134837, 247503, 147613, 269390, 242934, 283854,
    116812, 208620, 61777, 165347, 273844, 147700, 148030, 274456, 275365, 199196, 288209, 211754,
    138841, 125016, 250805, 211701, 263686, 236564, 285607, 213847, 261803, 236624, 40658, 94263,
    240546, 249088, 182841, 117970, 188162, 139398, 284222, 83557, 139515]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [181196, 7284, 26133, 63818, 68829, 47278, 23930, 18428, 84624, 47366, 18699, 64178, 47447,
    181092, 188557, 29730, 176404, 209835, 182413, 54006, 19296, 229661, 64908, 26545, 9996,
    113805, 55309, 206519, 46912, 26348, 25018, 47987, 24548, 36358, 43999, 48357, 19397, 151454,
    1708, 72390, 9249, 9751, 50665, 120899, 114089, 102816, 31910, 46116, 72669, 11419, 3703,
    37909, 67009, 172317, 190032, 255613, 229411, 147468, 239233, 168218, 222769, 236485, 82741,
    254174, 17177, 163095, 171234, 213922, 236880, 179938, 94085, 160369, 94100]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 45436, 27165, 7284, 26133, 23930, 63818, 68819, 212312, 47447, 549, 182413, 135151, 18699,
    209835, 160572, 29730, 35477, 64178, 181092, 113495, 210999, 46912, 26348, 924, 176404, 27827,
    43999, 48357, 29978, 8800, 145032, 21337, 246620, 50665, 37188, 114089, 180641, 21048, 102554,
    95338, 266274, 254741, 186260, 239233, 168218, 32263]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [181196, 7284, 27165, 26160, 26133, 63818, 18337, 27238, 47278, 18428, 84624, 7377, 204260,
    47366, 74833, 176451, 188557, 225935, 29730, 64178, 47447, 181092, 154546, 273419, 24048,
    48099, 176404, 113805, 206519, 47492, 64216, 8869, 8407, 26348, 47987, 26280, 1021, 26545,
    19397, 151454, 94749, 101369, 10882, 190632, 77567, 120899, 102816, 161666, 269841, 28757,
    110069, 170035, 11419, 12529, 12544, 37909, 12663, 237502, 120350, 222769, 17177, 263200,
    17287, 95798]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [7265]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 27165, 188512, 23947, 23930, 63916, 63902, 7396, 24027, 85611, 36039, 31391, 225935, 24173,
    83717, 204517, 135151, 54085, 134884, 134364, 580, 85597, 105967, 84644, 549, 35477, 210999,
    100467, 180459, 128715, 47754, 205775, 43779, 18707, 36267, 118370, 29978, 886, 94670, 48357,
    151692, 128129, 27540, 26550, 1029, 71910, 34079, 214308, 9449, 200488, 19953, 36112, 924,
    54029, 131641, 113712, 100987, 47772, 27911, 183389, 36649, 77341, 182463, 71042, 140585,
    176797, 250951, 246620, 168370, 33664, 206715, 161582, 101258, 96700, 47913, 8725, 133125,
    10120, 129113, 151087, 212568, 189032, 121995, 25201, 28453, 113258, 205786, 101664, 107878,
    120015, 102105, 274525, 120895, 79979, 184520, 11215, 251104, 98986, 225395, 161666, 200653,
    102198, 188645, 136604, 142678, 133186, 140721, 101811, 145826, 2891, 31749, 89644, 215673,
    189317, 89716, 77397, 232711, 180641, 184545, 141978, 177348, 247731, 44286, 12642, 86101,
    36806, 223547, 142739, 145515, 232923, 95338, 122709, 90409, 50552, 76631, 75407, 133432,
    155026, 51068, 51169, 204898, 172317, 130527, 61169, 130673, 224512, 76929, 191766, 147482,
    202466, 247503, 186260, 168218, 32263, 273844, 62167, 73355, 236484, 188074, 269930, 68283,
    23377, 16847, 6964, 125016, 192134, 225741, 7220, 125091, 68379]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [45436, 47286, 105881, 68819, 87381, 47015, 70645, 125760, 106057, 182413, 112809, 160572,
    274465, 212312, 144273, 29701, 36050, 215721, 43126, 194773, 18675, 190256, 70996, 209835,
    144988, 145032, 203653, 27331, 30295, 181092, 1353, 24457, 71702, 205985, 19256, 8800, 127086,
    199945, 33864, 142306, 47079, 100101, 73599, 150751, 43999, 100909, 8341, 34096, 139846,
    111979, 184236, 169586, 134805, 133854, 28129, 9146, 161984, 188636, 120614, 69492, 114313,
    50665, 212238, 113266, 190859, 3733, 184357, 109825, 2941, 266274, 214925, 28899, 249221,
    283314, 165347, 288209, 211701]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [7265]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [7265]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [7265]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [7265]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [7265]
private theorem eq55 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [7265]
private theorem eq56 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (4,1,2) (7,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (4,1,2) (5,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (4,1,2) (3,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,-1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,3,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,1,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,3,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (4,1,2) (-3,1,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 19 23 dirs19 dirs23 (4,1,2) (-1,-1,2) (1,1,0) R09.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done0 : Certified 19 23 dirs19 dirs23 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 23 dirs19 dirs23 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo5.R09.PosZ
