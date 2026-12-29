/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R09Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R09.PosZ
/-- Packed bitset 0 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask0 : Nat := sunMask% [
  "9f11959f1f5f9f19f1ff99b9ffffb39f1fffff1119ffffffbf3b339f11119f1155ff33f7ff5511ff311fff",
  "9111ffb99fffffffdf5ff5bf1fb5bf1f5fbf15f1ff1799bff513ffffffbf151fffffffff7f77bf151fff57",
  "55fff591ff5511ffbd99ff9595bf15b1g12/9ffdddffffff9ff9f9fffb999ff91f9ff9ff9ffb19ffffffbf",
  "fb3fbff9ff9ff95ddffdfdfffd1fdfff19fff919bffbbbffffffdfff5fdff5f5bfff1f9ff5f3fff1999ffb",
  "139ff1f59ffb11ffffffbffb339ff1119ff15ddff991fff511dff119ffff55bff1d1ffffffdfffd59fff97",
  "9fff1f9ff1f3fff59b9ff11b9ff3ff9ff11bffffffbfff339fff139ff557g10/13fffffffff113bff1d3ff",
  "ffffdfff579f99ff9f9fffbfbbffff99f99fffff9f99fd9f99f9ffffffbfbbfb9f99f9ff99fddf99f9ffdd",
  "f9dfb9f9ff9ff9ffddfdffffffdfdffdffd5dfff9fffff91f5ff9999fff113ff91f5g14/bb33ff9191ff99",
  "ddff9191ffd515ffb111ff9171g14/df5dffffff9f3f1f9f11ffff119f9ff1179f31ff9f1117ffffffbf3b",
  "f79f1117ffffffff1f9fff5517dfb11fffd557bf1197ffffffdf5f579f1ff59f9fff9f9ff9ff1fff9ffff3",
  "9f1ff59f1ff1ffffffbf7ff39f5ff19f1ff5ff1ff1ff7fffdf3ff1ff9ff1bf1ff1ffffffdf5ff5bfbbbfbf",
  "bfbfbffbfbffbbbfbfffbfffbbffbfbbbbg12/bffbbfbffbffffbfbbffffbbffbbbbffbbbbg18/9f13979f",
  "1f5fdf57ffff1399ffffffff1bf59f1311ffffffbf3bb3ffffff9f1355ffffffffdf99ff3311ff9751bf9b",
  "bfffffffdfdfd5ffffff9f1f1f9f19f1fff1999ff1139f11f59f1151ffffffbf3b339f11119f1155df1f91",
  "ffd511ff31f1ffffffbf3191ffffffdf5f5f9f11f79f1g11/19f99ff1f39f15f59f11f9ffffffbf3bf39f3",
  "1f19f11f5df95f1ff55f5dff1f9ff91f1bf11f1ffffffdf5ff5ffb9f5ff7fffff39f1fffdfdfff9f3ff3df",
  "5ff3df7g11/7ff39f1ff39f5fff9f1ff7ff9ff39f1ffb9f9ff39f1ffffffff7ff7ff55d5ff9f1fff91f9ff",
  "5fdffff193ff11f5g14/3f33ff1111ff11f7ff9191ff7511ff3b19ff9191ff9993ffffffff5f55df55f5df",
  "9fffff55fdff11f9ffffffdf11f5g14/3bffdf11ffdf55f5ff55f7ff55f1dfbdf9ff99f9ff33f3g12/9f11",
  "9dff9f3f9f11f1ff119ddff113bf33f79f9999ffffffbf3b379fd11f9f91d5ff33b3fff531df3111ff9111",
  "bf1191ffffffff7f779f919d9f9f1f9fb1f1ffb3bbfff1139ff9f5ffb111ffffffbfbb339f9f119f9155df",
  "9f91ffd511dfb119ffdf11ffdff1ffffffdfdf759f11b5ffbfbfdf55f5ffffff9ff113bf33f79f1111ffff",
  "ffbf3b33ffffff9f9fdddf1191ff5515df3111ff9311bf9999ffffffdf7fd59f3395df7f5f9f3bf9ffffff",
  "bfffbb9fbbfdff3311ffffffff7f77df3315ffffffdffb99ff7f1fff3711fff791bf3399g120/bf37bfdf5",
  "f5fdf11ffff91ff9ff99f9f11ff9f111fffffffbf3f3f9f9d9f9f315fdf159fffdddfdf391fff911fbf139",
  "fffffffdfdf5fdf57d5df3f1fff1df5ffbfffdffd9fdf15f5df9f9dffffffff3f37ff3fb7ff1555df1595f",
  "ff515df3555ffd515fff7d7ffffffdf5f57df11959f1f5f9f91f5ffffff9ff5139f13f59f3311ffffffbf3",
  "b37ffffff9ff155df9999ff5575df3111ff9111ff1993ffffffdf7ffd9f999f9f9f9f9f9ff9ffdddd9ff99",
  "fbfbbff9f999dffffffbfbbbbff9f999f99ddff9999ffdd99ffffffff999fbf999bg12/9f91d59f1f1f9f1",
  "3f9ff11bfdfff13ff11f59ff113ffffffbf3b33ff11919f1155df1191ff5511dff111ff9151g18/dff195b",
  "fff1f9ff1f1ffffb99ff1139ff3f59ff531fffffffffb339ff1119ff555dff999fff513dff119fff111bff",
  "1d1ffffffdfffdd9f399d9f3f9f9fb5f1ffb9b9bff1ffffffff9f3113ffffffff7bf39f3111bf3155df31b",
  "1fffd11g15/191ffffffdf7f559f119d9f1fff9f11f5ff119d9fff1f9f91f59f1115ffffffbf3b3fdf9115",
  "bf33ffff37f7ff5515df315fffffffbf119dffffffdf5f55g108/"]

/-- Packed bitset 1 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask1 : Nat := sunMask% [
  "9f11959f1f5f9f11f1ff99b9ffff339f1fffff1111ffffffbf3b339f11119f1155ff33f7ff5511ff311fff",
  "9111ffb99fffffffdf5ff5bf1fb5bf1f5fbf15f1ff1799bff513ffffffbf151fffffffff7f77bf151fff57",
  "55fff591ff5511ffbd99ff9515bf15b1g12/9ffdddffffff9ff9f9fffb999ff91f9ff9ff9ffb19ffffffbf",
  "fb3fbff9ff9ff95ddffdfdfffd1fdfff19fff919bffbbbffffffdfff5fdff5f5bfff1f9ff5f3fff1999ff3",
  "139ff1f59ff311ffffffbffb339ff1119ff155dff191fff511dff111ffff55bff1d1ffffffdfff559fff97",
  "9fff1f9ff1f3fff59b9ff1139ff3ff9ff113ffffffbfff339fff139ff557g10/13fffffffff113bff1d3ff",
  "ffffdfff579f99ff9f9fffbfbbffff99f99fffff9f99fd9f99f9ffffffbfbbfb9f99f9ff99fddf99f9ffdd",
  "f9dfb9f9ff9ff9ffddfdffffffdfdffdffd5dfff9fffff91f5ff9199fff113ff91f5g14/bb33ff9111ff99",
  "ddff9191ffd515ffb111ff9171g14/df5dffffff9f3f1f9f11ffff119f9ff1179f31f79f1117ffffffbf3b",
  "f79f1117ffffffff1f9fff5517df3117ffd557bf1197ffffffdf5f579f1ff59f1fff9f9ff9ff1fff9ffff3",
  "9f1ff59f1ff1ffffffbf7ff39f5ff19f1ff5ff1ff1ff7fffdf3ff1ff9ff1bf1ff1ffffffdf5ff5bfbbbfbf",
  "bfbfbffbfbffbbbfbfffbfffbbffbfbbbbg12/bffbbfbffbffffbfbbffffbbffbbbbffbbbbg18/9f13979f",
  "1f5fdf57ffff1399ffffffff13f59f1311ffffffbf3b33ffffff9f1355ffffffffdf99ff3311ff9751bf9b",
  "bfffffffdf5f55ffffff9f1f1f9f11f1fff1999ff1139f11f59f1151ffffffbf3b339f11119f1155df1f91",
  "ff5511ff31f1ffffffbf3191ffffffdf5f5f9f11f79f1g11/11f99ff1f39f15f59f11f1ffffffbf3bf39f3",
  "1f19f11f5df15f1ff55f5dff1f1ff91f1bf11f1ffffffdf5ff5ff39f5ff7fffff39f1ff7dfdfff9f3ff3df",
  "5ff3df7ffffffff7ff7ff39f1ff39f5fff9f1ff7ff1ff39f1ffb9f9ff39f1ffffffff7ff7ff55d5ff1f1ff",
  "f11f1ff5fdffff113ff11f5g14/3f33ff1111ff11f7ff1191ff7511ff3311ff9111ff1193ffffffff5f55d",
  "f55f5df1fffff55f5ff11f9ffffffdf11f5g14/3bffdf11ffdf55f5ff55f7ff55f1dfbdf9ff99f9ff33f3g",
  "12/9f1195ff1f3f9f11f1ff119ddff113bf33f79f9999ffffffbf3b379f511f9f1155ff33b3fff531df311",
  "1ff9111bf1191ffffffff7f779f91959f9f1f9fb1f1ffb3bbfff1139ff1f5ffb111ffffffbfbb339f9f119",
  "f9155df9f91ffd511dfb111ffdf11ffdff1ffffffdfdf759f11b5ffbfbfdf55f5ffffff9ff113bf33f79f1",
  "111ffffffbf3b33ffffff9f9fdddf1191ff5515df3111ff9311bf1199ffffffdf7f559f3395df7f5f9f33f",
  "1ffffffbfffbb9fbbfdff3311ffffffff7f77df3315ffffffdffb99ff7f1fff3711fff711bf3399g120/bf",
  "37bfdf5f5fdf11ffff11ff9ff99f9f11ff9f111fffffffbf3f3f9f9d9f9f315fdf159fffdddfdf311fff91",
  "1fbf139fffffffdf5f5fdf57d5df3f1fff15f5ffbfffdffd9fdf15f5df9f9dffffffff3f37ff3f37ff1555",
  "df1595fff515df3555ffd515fff7d7ffffffdf5f57df11959f1f5f9f11f5ffffff9ff5139f13f59f3311ff",
  "ffffbf3b37ffffff9ff155df9999ff5575df3111ff9111ff1193ffffffdf7ffd9f999f9f9f9f9f9ff9ffdd",
  "dd9ff99fbfbbff9f999dffffffbfbbbbff9f999f99ddff9999ffdd99ffffffff999fbf999bg12/9f11d59f",
  "1f1f9f13f1ff11bfdfff13ff11f59ff113ffffffbf3b33ff11119f1155df1191ff5511df7111ff9151g18/",
  "dff195bfff1f9ff1f1ffffb99ff1139ff3f59ff531fffffffffb339ff1119ff555dff999fff513dff119ff",
  "f111bff1d1ffffffdfffdd9f31959f3f1f9f35f1ffb9b9bff1ffffffff9f3113ffffffff7bf39f3111bf31",
  "55df31b1ff7511g15/191ffffffdf7f559f11959f1fff9f11f5ff119d9fff179f11f59f1115ffffffbf3b3",
  "fdf1115bf337fff37f7ff5515df315fffffffbf119dffffffdf5f55g108/"]

/-- Packed bitset 2 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask2 : Nat := sunMask% [
  "g20/bg39/bfffffffbg44/dg14/bg50/bfffff9ffffdbg11/9g15/dg20/dfffffdffdfffffbg17/dg17/df",
  "fdg164/dffdg29/dg15/dg51/bffbffffffdffffdfffffbg20/bfffffbffbffffffdffffdg18/dffffdfff",
  "ddg22/9dg28/dffffbbfffffbfffffddg51/bbfffffbg248/bg16/bg65/dg26/bg14/dfffffdg51/ddffff",
  "dfdg40/ddfffffdg135/bg58/bbg49/dg56/bg14/dg33/dfdg72/dg164/ddg46/dffffffdg52/bg11/bg20",
  "/dg14/ddg25/dfffdg244/9fffffdfffffbg23/bdg17/dg23/dg220/9dg34/bg19/d9fbfdfffbbfbffffd9",
  "g17/bg123/9fdg17/bdff9fbdffffdg21/dfd9ffffffffbfbfffffbdffff9g11/dg33/bfbg17/bg33/dd9g",
  "17/dg10/ddfff9fdg14/bbg17/bg17/dfdg17/dg17/dg120/"]

/-- Packed bitset 3 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask3 : Nat := sunMask% [
  "g60/bg129/dg55/dffdfffffbg203/dg32/dg77/dg71/dg67/bg65/bg439/dg190/bg58/bg107/bg48/dg2",
  "39/ddg53/dg85/dg290/9fffffdg48/dg23/dg220/bg56/9g182/bg191/9g16/bbg17/bg17/dg158/"]

/-- Packed bitset 4 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask4 : Nat := sunMask% [
  "g68/bg44/dg14/bg61/dg372/bffffffdffffdfffffbg26/bffbffffffdffffdg18/dffffdg128/bg272/b",
  "g113/dg52/dffffffdg47/dg135/bg290/dg165/dg53/dg131/dg760/bfdg18/dffbffdffffdg42/dffffd",
  "g47/bg53/bg35/dg14/bbg194/"]

/-- Packed bitset 5 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask5 : Nat := sunMask% [
  "g20/bg39/bg129/dg301/dg77/dg104/bg34/bg505/dg190/bg58/bg107/bg289/dg106/bg323/bg54/dg2",
  "44/bg56/bfbfdfffbg171/dffbffdg98/bg89/bg16/bbg194/"]

/-- Packed bitset 6 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask6 : Nat := sunMask% [
  "g20/bg39/bfffffffbg44/dg65/bfffffbffffdbg11/9g304/dg61/dffffdfffffbg20/bfffffbffbg30/d",
  "ffffdg62/bg65/bffffffbg331/dg26/bg73/dffffffdg40/dg142/bg58/bbg106/bg445/dg29/dg762/dg",
  "18/dffbfbdffffdg33/bfbfffffbdffffbg11/dg33/bfbg17/bg34/dbg17/dg11/dg20/bbg73/dg120/"]

/-- Packed bitset 7 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask7 : Nat := sunMask% [
  "g20/bbbbfffffbfffffffffbbbg26/bbffffffbfffffbfffbbbg23/bdg14/bfbffffd9fffffffbffd9g30/",
  "bffffbbfffddbffff9fffbdf9g232/9g17/bbfffbbbfffffffffbbbg21/dg12/bg10/b9ffffdg16/bg20/b",
  "ffffffdffffd9ffff9g26/bffbffffffdffffdffbg15/dffffdfffddg23/bffffdg29/dffffbfffffffbff",
  "ffd9g23/dg21/bbbfdff9ffffffffdffddg35/bffff99fffffdg17/dg113/bg17/bfffffbg11/bg35/bfff",
  "ffbfffffbg41/bbg11/d9ffff9g35/bffff99ffffffffbg43/dffffffdfffdddg39/dfdg11/dg256/9bg39",
  "/bfbfffffbffffd9ffbbg50/dffdfdg45/dg137/dg23/ddfdffffffffddg37/dffddfffffdg21/bffdg22/",
  "bfffffffbffffdg26/bg13/bfffbfffffbffdg11/dffffbg23/bbg10/bbg50/bffbg233/dg22/dffffdfdf",
  "fffddg21/dg24/dg17/dg220/ddg28/dffdffddg37/dffffdffffdg22/9fdg16/bfdff99fdffffddffffdg",
  "21/dfffffbffffffbfdff99dfffb9ffffdfdg33/bbbg12/bff99bg27/bfbffffbbg15/dfdg11/dg20/bbff",
  "ffffffdffdfdg32/bfffffffbfdffdg11/dfdffffffdffffdg108/"]

/-- Packed bitset 8 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask8 : Nat := sunMask% [
  "g39/bg28/bbffffffbg35/bdg14/bfbg17/9g30/bffffbfffffdg12/9g232/dg17/bbg15/bbg35/bg11/dg",
  "42/bffffffdffffddg31/bffbffffffdffffdg18/dg81/bfffffdg45/bg199/bg17/bg53/bg54/bg11/dg4",
  "1/bfffffdg486/dffffdg208/dg11/dg41/dg107/bg354/dg29/dffffdg47/dg271/dg76/dg16/bfdfffff",
  "dffffddg32/bffffffbfdffbbdg11/dg35/bg52/bbg50/bbg73/dg120/"]

/-- Packed bitset 9 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask9 : Nat := sunMask% [
  "g68/bfffffffbfffffffffbfbg23/bg15/bfbfffffdg11/9g30/bffffbfffffdfffffbfffbg235/dg17/bb",
  "g15/bbg90/bg47/bg11/dg92/bfffffffbfffffdg47/bg323/bbg12/9g40/bffff9dffffffffbg421/ddff",
  "bbg264/dg11/dg41/dg27/bg33/bg45/bfffbfffffbg379/dg319/dfffdg89/bg46/bffffffbffffbbdfff",
  "bg43/bg15/bbg35/bbg50/bbg46/bfffffffbg139/"]

/-- Packed bitset 10 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask10 : Nat := sunMask% [
  "g20/bg47/bfffffffbg35/bdg14/bfbg13/bfffbg35/bbffffdbg11/9g316/dg21/bg20/bffffffdffffdg",
  "32/bfffffffffdffffdg18/dffffdg28/bg39/bfffffffbfffff9g45/bffffffbg53/bg264/bg12/dbg45/",
  "9dg52/dffffffdg47/dg268/9g40/bg12/dg377/bg83/bg23/bbg65/bg256/dg59/dg313/dffffdg27/bg1",
  "8/bfdffbg41/bffffffbfdffbbdg11/dg33/bbbg52/bbg17/dg11/dg20/bbg73/dg120/"]

/-- Packed bitset 11 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask11 : Nat := sunMask% [
  "g29/bg10/bg27/bg17/bfbg23/bdg14/bfbg13/bfff9g36/bffffdfffffffffbff9g232/bg17/bbg15/bbg",
  "47/bg42/bg59/dg28/dg63/bg13/dg45/bfbg13/dfffdg65/dg239/bg13/bg40/bffffbfffffffffbg367/",
  "9bg39/bfffffffbffffdfffbbg264/dg11/dg37/dfffdg30/dg22/bg53/bg12/dg40/bbg62/bffbg268/dg",
  "65/dg253/dg98/bffffffffdg32/bffffffffdffbfdfffbfffffffdg33/bbbg16/dg36/bg17/dg32/bbfff",
  "fffffdg37/bfffffffffdg16/dffffffdg113/"]

/-- Packed bitset 12 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask12 : Nat := sunMask% [
  "bfffffbfbf7fffffffffbfbg17/bfffffffbfff7fffff7fbfff7fffbfffffff3g11/7fffffbg17/bfff3g1",
  "3/bg15/7f1g11/7g18/bffff5bffff9bffffffbffff9g130/3g11/9fffff3g11/5g11/7fffffdfffffdg11",
  "/dfffff5fffff7fffffdg11/dfdfffffdg15/dfffff5fdfffffffff5g11/7fdfffdfdg15/5g11/7g13/dff",
  "f5fbfffffdg13/bfffdfffffdffffddffff9g12/dfffffffbfffffbffbg44/bg11/bfb9ffffbffffffdg14",
  "/bg11/bfffffbff9ffffbfffffbbffff7g17/7dffffffbfff3fffffffffbfbfffff3fff7fffffff3ffffff",
  "fbfbfffff7g19/bfffff3fffff7g15/7fffff7ffddg17/dfffffdffffdg18/dffffddf7ffffffffdffffff",
  "dg16/dffffffff7fffffbfffbfbg11/bg47/bg39/bf3fdf9f3f7fffffffffbf9dffffffff7ffddf7ffdfff",
  "fffbg11/9fbf5g11/9fffff5fffffffbg25/3fbg11/9fffffdbff7ffdff7f59g10/7ffffffdff3g13/1bg1",
  "6/bbffffffff7f7fbf3fffbf3g23/7g23/7fffbfffffffbg35/7fffffbfffff7g20/bff7g50/bg26/7ffdf",
  "fbg19/bg21/bf7fffffffff3g13/3fffff7g251/7g17/7g11/7g17/7g17/7g31/bfffffffffbg13/dfff1g",
  "12/bg18/bfffdffffff9ffff1fdg11/bfff99ffffffdfffddg28/bbg22/7fff7f7g12/bffffbffffffbg10",
  "/bbg120/bfffbfffff7fffffffffbfffdfffbfdg17/bfbf7fffffff9fbf7fdfbfffffffffdfff5fffff7g1",
  "7/dfffffdg23/dg11/dg11/7g35/7fffffdg11/7g131/ddg16/ddg16/ddffffdffffffdg22/dg13/dfffff",
  "dg17/dffffbffffffdg22/ddfffffdffffbffffffdg29/dffffdbfffbg11/bdg28/7fffffffdfff5fdffff",
  "fffff3fdfff1g11/ddffffffdfffddbfbfbg15/bfb9g32/7f5dbf3f5fffbff9ffff9bg16/9dg10/7dfffff",
  "fff3g11/bfddg14/7f9dffffffffbf7fffff5dff3g13/5g17/9dffffffff7f7g109/"]

/-- Packed bitset 13 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask13 : Nat := sunMask% [
  "g20/bg27/bg11/bg123/dfffffdg263/dfffffdg31/dg15/dg25/dg25/bfffffffffdg31/bfffffbg59/bg",
  "41/bg389/bg41/bg431/bg393/dg35/bg287/dg23/bfbg11/bg43/dg239/dg41/dg253/dfffdg21/bg39/b",
  "g67/bg29/bg11/bg153/"]

/-- Packed bitset 14 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask14 : Nat := sunMask% [
  "g20/bg19/bg19/bfffffffbg43/bg17/bg17/bg36/bffff9bg11/9g250/dfffffffdg29/dg41/dg35/dfff",
  "fdfffffbg20/bfffffbg59/bfbfffffbg33/bfffffbg13/bg351/bg19/bg107/dfffffdffffffdg316/bg3",
  "3/bg429/bg41/dg33/bbg53/bg11/bg232/dg23/dg246/dffffdg156/dg16/bg59/9g12/dg34/bbg36/bff",
  "fdg12/bg17/dg11/dg20/bg19/bg18/dg35/dg120/"]

/-- Packed bitset 15 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask15 : Nat := sunMask% [
  "g52/7fffffffbfff7g23/7g102/bg154/dfffff7g23/7g29/5fffff7g17/dg23/dfffff5fdfffffffff7g1",
  "1/7fdfffffdg27/7g13/dfff5g31/dffffdg18/dg88/dg52/7g18/dg114/dg17/dfffffdg23/dfffffdf7g",
  "15/dg35/bg238/bg10/7bg10/7fffffffff7g41/7g140/bg53/bg76/7fffffffff7g19/7g390/bg60/dfff",
  "fdg29/bg22/7fff7g26/bg156/dfffffdg21/7fffffff9g99/7g185/dg36/dg161/dbg45/7g29/5g19/dff",
  "fdg117/7g50/dg156/"]

/-- Packed bitset 16 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask16 : Nat := sunMask% [
  "bfffffffff7g11/bg17/bg11/7fffff7fbg27/7g23/bg17/bg17/bg41/bbg142/bg11/9fffff3g23/7ffff",
  "fdg23/5fffff7g17/dfdfffffdg15/dfffff5fdfffffffff7g11/7fdfffffdg27/7g13/dfff7fbg23/dfff",
  "ffdffffdg18/dg75/bbffffbg53/bbffff7g241/bg109/7f7g11/bg59/7g35/bg11/bfffffdbfffffdff7f",
  "7bg10/7ffffffdff7g43/7fbfffffbf7g23/7g23/7fffbg43/7g139/bg53/7g359/bg13/dfff1g31/bg17/",
  "dg23/dffffdg28/bbg22/7g30/bg244/dg23/dg59/7g17/7g131/dg35/ddg161/dbfffbg11/bg29/7fffff",
  "ffdfffffdg15/1g19/dfffddbfffbg17/bbg36/bf7g43/7fffffffff7g29/7g20/dg44/7g111/"]

/-- Packed bitset 17 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask17 : Nat := sunMask% [
  "g20/bfbbffffbbbfbfffffbfbbffffffbfffffbfffbfffffffffbg17/bfbbffbfbg13/bfffbdbf9fdfffff",
  "ffffbfbg13/bfbf9g13/bf9f9g15/dffbffff99ffffffbf9ff9g126/bfffbg11/9bbfffbbfffffd9fffd9g",
  "10/bf9fff9fffffdg13/dfff9fffffffbfffd9ffffffdfffdd9fffbfdfffdg11/9f9fff9bdfffff9fff9bg",
  "10/bf9fffdg29/bfbfffdbffffffdfffffbfffffdg16/b9g11/dffffdg12/9g11/dg10/bdffffdg18/dfff",
  "fdffdfdfffdg11/bf9bffff9g23/bfff9g11/9fffffdfffffff9bffbffbg14/dfdg11/9fffffffffbf9f9f",
  "ffff9fbfffbfbfbfffffffbfbg17/9fffffdfffffff9fffffffffdfdfffffffdfdfdg115/bg17/bg11/bg1",
  "7/bg53/bfbfbfbfbg13/bfffffffffbfffbfbfbfffffffbg33/bfffffffbfbg23/bfbg17/9fff9ffdff9fd",
  "dffffffffbfbfffdffdffdfffff9fffffdffffffffdg10/9dg12/bf9fffbf9g15/bffffbbffffdbfbff9ff",
  "ffffbfffffbfbfffffdfffffbfffffdffffffff9ffbffbbf9ffbffffffffdffdg110/dfdfff9fdg17/9bff",
  "dg17/bfbfffffffffdfffff9ffffffffbffffdfffbffbg16/dg217/bfbfffbfbg39/bfbfffbfbg56/dffff",
  "bg17/9bg10/bg23/dg24/bffff99g10/ddg24/bfffbbbfbffffffffbg14/bfbg31/bfbffbg228/dfffdfdf",
  "ffdg17/9fdf9fffdfbf9fffffffffbfbg11/dfdf9fffffffffdfffffffffbfffffdfffffffdfdfdg109/9f",
  "9f9f9f9f9g11/dfffff9fbfbfff9f9f9dffffffbfbfbfff9fddffdfdfffdfffffdg11/bfbfbf9f9bg12/df",
  "9ffddf9fbfffffffffbfbfdfffffff9ffddfffbfffffffffbfffffdfbdffffffdfdfffffdfffdffffdg24/",
  "dfff9fbfff9g11/bg29/bg11/dfdg11/dfff9dffffbfbfffddffffffdfffddbfffbdbfbg11/bfbbbg15/dg",
  "23/dfffbffffffffbg16/99g11/dffffff9g13/bf9f9fff9f9f9ffdbfbfbfffffffbfffbg25/dg11/bf9f9",
  "dffffffdfffddg108/"]

/-- Packed bitset 18 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask18 : Nat := sunMask% [
  "g20/bfbg17/bg27/bg43/bdg14/bfbg13/bfff9g36/bffff9bg11/9g377/dg60/dffffdg28/bg39/bg13/b",
  "g45/bfbfdg43/bg13/9g23/dg145/bg93/bg113/dffffffdffffddg68/bg241/bg431/bg66/dg10/ddg28/",
  "bbg65/bg232/dg23/9g11/9g285/bg17/bfbfdg11/dfffbg37/dg51/bg41/dg13/dfff9g12/dg34/bbg16/",
  "dg23/dg12/bg50/bg19/bg54/dg120/"]

/-- Packed bitset 19 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask19 : Nat := sunMask% [
  "g22/bbfffffbbfffffffffbbg46/bfffffbg35/bg13/bfffbg36/bfffffbffffffbffffbg148/bg35/dg25",
  "/bfffdfffffffdg27/bfffffbbg10/bbg46/bfffffdbg35/bdg16/dg36/dffffdg18/dg87/9g47/bffffff",
  "fbfffffbg69/dg145/bg93/bg13/bg45/bg53/bg114/dg208/9bg47/bffffdg23/dg419/bdg40/bbg11/bg",
  "53/bg256/dg11/dg23/dg29/dg11/dg222/dg16/bfdg11/dfffbg131/dg13/dfffddg11/dg34/bbg16/dg3",
  "6/bg17/dg34/bfdfffbf9ffffdg54/bffffdffffffdg113/"]

/-- Packed bitset 20 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask20 : Nat := sunMask% [
  "g22/bg17/bg73/bg15/bg13/bfffbg36/bffffbbg138/bfffbg11/9bffffbbfffffd9fffd9g12/dfffdg19",
  "/dfff9g19/dffffdg22/dfffffdg11/dg17/dg49/bg23/dg11/dffffdg12/dg61/dg19/bg27/dg11/dg13/",
  "bbg20/dg13/bg13/dfffffdfffffbfffbg27/dg13/bg19/dfdfdg115/bg29/bg93/bg95/bg17/dffffffdg",
  "20/dffdffdfffffdfffffdg33/bfffffbg29/bg187/dg19/bg33/dg379/bg17/9bg76/ddg28/bbg11/bg31",
  "0/9fffdfffffff9g63/dg219/dfffffdfdfbg11/bfdfffffffdfffdfffbg15/dffdffffffdfdfffffdfffd",
  "g35/bfffbg11/bg43/dg11/dfff9g19/dfffddbg21/bbg53/bg52/dfffff9fffdffdffffbg65/ddg108/"]

/-- Packed bitset 21 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask21 : Nat := sunMask% [
  "g22/bbffffffbfffffffffbbg46/bbg40/bg13/bfffbg36/bffffbbg154/bfbfffbfffffff9fffdg23/dg1",
  "3/dfffdg19/dg27/dg109/9g16/dg24/dg10/bg24/dfffffffdg25/bg39/dg13/bg21/dg71/dfffffdg271",
  "/bg113/9ffffffdg38/dg62/bfffffdg38/dg14/bg14/dffdg136/bbffdg35/dg20/bg234/bg135/dg35/d",
  "g24/bg42/bfffbbg11/bg282/dg27/9fdfdfffdfff9g23/dfdfdfffffffffdfffffffffbg13/dfdfdg239/",
  "bfdg10/ddg29/dfdfffffdfffdg93/dfdg11/dg29/bg21/bbbg39/dg12/bg52/bfffffbg187/"]

/-- Packed bitset 22 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask22 : Nat := sunMask% [
  "9b9f99fffffffb9f99bfbfbb999ff99f9fdffddf99fddfdf999f99bfbfbffddfdffbbfbfbfbfbbfffffffb",
  "bfbb999fddbbbfbfffdfd9aafeaafffffffaaefabfaeaaaaeeaeaaafafabfeaaffffffabaeaafbafaefeee",
  "eeffffffafaeaaaaffaafaaeaaaaafaaabefaabffffb8afdf8fffffffefdfcaefbfa89f9f8aaffff89f9f8",
  "ccfdfcc8fff8bbfbfeecfdfcc8f9f9fafdfaaafbfafefffeaafffa88fbf899f9f9g13/ab88fffffff88a88",
  "fcaff9f8ff88fccfccf88af8fbbabbfecfccfeabaaf88ac8fccfccffaaaaf98ad8fccedcfb9f9fffbc888f",
  "ffffffac88cfefaaafaebaafacf8ffbeaaafffffff8c888ffefaffcccecfffffffcccceffffffffeaaaf8c",
  "c98f8cf88f9d9f9caf888fffffffaf888aefaaa88f88cfaff8ffdf8a8fcfccc88ff88bbfbaeecfcdcc8f98",
  "888fc8a8cf8f8fafbaaecfccc99f99999f9dd8a8888fffffffefcceaeaaea88888ccecfcg13/898888bbea",
  "aefffffff89888888c8eaff888faaaea89fcc88f89a899d9db8a9c88fffffffefcccfebaaaffffff8b9f8f",
  "89d8c8ccdcccc89888ffffffecdcccc8b8a89f9d9bfffffffafaaa889cf8f89b8999d9f9g108/aa8888fff",
  "ffffa898caeaaafaa8ffcfa8fcfabc9a8eeccccafa888fbabbfeeccccea98f8abfc8aaaf888fbeaabaafc9",
  "8aaab88bbddd9aaaaaafffffffaa888aeaaaeffffff9bbf9f89e888ccedcc88e8f8bbaaeeffffffc8b8888",
  "8ac9aa8f889fffffff8aca888a98899fdd9affaaafffffffaeaaaffffffaaaaaaeaffafabefeaeefeeeaaa",
  "aaaffffffeeeeeefababafaaeafaafaaafaaaaaaaaeaaaaabbafffffffaffa8fffffffa88f8feaaabf8888",
  "8fa8f8fffc888fceccdfa8888fbaaafffccccf8b888fccc8afffffffaeaaaf89f88f8f988fffbfbg121/a8",
  "89cfffffff9f898db9f9fd9c898ffffffca8c98fbfffeecccdcc8f898cc9c9ac8ffd8faaabbcccfdec8c99",
  "8d9d9dfceefccfffffffaaf88bfbffb88af889faf8fffffffcceffd88af88bbafafecefccc8ffc899bf9ba",
  "8ff88feefee99bf9988afa8g114/cf98cffffffffa88cfefaaefc888cfca8fcfc9c8cfcccdffc8a8fffbea",
  "effccccfc8facfe8cccfd8f8cffabaefff8ccfc88bcfdbd9df8e89f8fffffffe888caeaaaa888c8aaaafff",
  "89c888ccddccbbbbbbffaaaeecccccc89e98888caa88f888faaaaa8a8c889999f999d9ddcffedffffffffe",
  "dedcffffff88aab8ffffff89ca98ffffff888a98bbabbfefcffcc89a98a88e9af8fb98ffffff888e98889b",
  "9999dbd98afaf8fffffffaf8f8ffffffdffffdaaffff8ff8facefcfc8af8f8bbfafeeffcfeeaf8ff8afcfa",
  "8af9fcfafaff8afcfc8af9f8dffdfdg108/cfccccfffffffa8888aeaafa8888888a8f8fcdefcccccfff888",
  "888bbbbbffdddddd89f89aaaeaa88f888fbbbbf888cc8888988fddddd8a88fafffffffa88aafffffffa8c8",
  "a8aff9f89ce8affffffcccfcefffffffddddfcf988a999d9bf8f88afaeafaccfcfe8a898a99d9dfaaaaeaf",
  "ffffffaaeeaaeaaeeffffffaaafefabeaeaeeeeeeaaaaeebfabeeeeefeefefeeeeeeeeeaafaeafaebefaaa",
  "eeaaaebeafbfffbaa9cacfffffffe9facaebeae8adfac9a9faf99fcacccdcec89bcaebbbeaeffffffe89cb",
  "c889caefffffffafeaf889cfcc8bdad99fdfd8a88c8fffffffeccccaebaef8888c88a8fff99dbf9eefeee8",
  "88fc8ffffffececccc998c88a8cdacaf8e8fbfbfb888cd88cc9c89fd9d98ff88ffffffffadc88afeaaa98f",
  "9889bdf9ff9c888ccccccg12/ecccccc8d888cacc8accfcccfffffbcccfcc88c9c899d9d9g13/a88aaaeaa",
  "af88888f8a8fcg13/888888bbbbbfffffffcc9898888f8a8af888ffaaaa888df8c8898f99d9d99b9f99fff",
  "ffffa8f88aebfaa888ff89f8f8f89cff8dddfffaaafaabbaffeecffcccf9f88888faa88ff88faafea888f8",
  "8888f8899dfdf"]

/-- Packed bitset 23 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask23 : Nat := sunMask% [
  "9b9f99fffffffb9f99bfbfbb999ff99f9f9ff9df99dddfdf999f99bbbfbffddfdffbbfbbbbbfbbfffffffb",
  "bfbb999f99bbbfbfffdfd9aafeaafffffffaaefabfaeaaaaaeaaaaafafabfeaaffffffabaeaafbafaefeee",
  "eeffffffafaeaaaaffaafaaeaaaaafaaabafaabbfffb8af9f8fffffffefdfcaefbfa89f9f8aaffff89f9f8",
  "ccfdfc88fff8bbfbfeecfdfcc8f9f9f8fdfaaafbfafefffeaafffa88f9f899f9f9g13/ab88fffffff88a88",
  "f8aff9f8ff88fccfccf88af8fbbabbfecfccfeabaaf88ac8fccfccffaaaaf98ad8fccedcf99f9fffbc888f",
  "ffffffac888fefaaafaebaafacf8ffbeaaafffffff8c888ffefaffcccccfffffffcccceffffffffeaaaf8c",
  "c98f8cf88f9d9f98af888fffffffaf888aefaaa88f888faff8ff9f888fcfccc88ff88bbfbaeecfcdcc8f98",
  "888fc8a88f8f8fafbaaccfccc99f99999f9d98a8888fffffffefcceaeaaaa888888cecfcg13/898888bbaa",
  "aefffffff89888888c8a8ff888faaaaa89fc888f89a899d9db8a9888fffffffefcccbebaaaffffff8b9f8f",
  "89d888ccdccc889888ffffffecdcccc898889f9d9bfffffffafaaa889cf8f8998999d9f9g108/aa8888fff",
  "ffffa8988aeaaafaa8ff8fa8f8fabc988eeccccaf8888fbabbfeeccccea98f8abfc8aaaf888fbaaabaafc9",
  "8aa8988bbd9d9aaaaaafffffffaa888aeaaaaffffff9bbf9f89e888ccedcc88a8f8bbaaaeffffffc8b8888",
  "8ac9a88f889fffffff8aca888a98899f9d9affaaafffffffaaaaaffffffaaaaaaaaffafabefaaeefeeeaaa",
  "aaaffffffeeeeeefababafaaeafaafaaafaaaaaaaaeaaaaabbafffffffaff88fffffffa88f8feaaabf8888",
  "8fa8f8fffc888fccccdf88888fbaaafffccccf89888f88c8afffffffaaaaaf89f88f8f988fffbfbg121/a8",
  "898fffffff9f898db9f9fd9c898ffffffc88898fbfffeecccdcc8f898c89c9ac8ff98faaabbcccfdec8899",
  "8d9d9dfceefccfffffffaaf88bfbfbb88af889faf8fffffffccefdd88af88bbafafecefccc8bf8899bf9b8",
  "8ff88feefee99bf9988afa8g114/cf98cffffffffa88cfefaaefc888cfca8fcfc9c8cfcccdffc888fffbaa",
  "effccccfc898cfc88ccfd8f8cffabaefff8ccfc889cfd9d9df8a89f8fffffffa8888aeaaaa88888aaaafff",
  "89c888ccddccbbbbbbffaaaeecccccc89898888c8a88f888faaaaa888c889999f999d9d9cffedffffffffe",
  "dedcffffff888a98ffffff89ca98ffffff888a98bbabbfefcffcc89a98888e9af8fb98ffffff888e98889b",
  "9999dbd98af8f8fffffffaf8f8ffffffdffffdaaffff8bf8facefcfc8af8f8bbfafeeffcfecaf8ff8afcfa",
  "8af9f8fafaff8afcf88af9f8dffdfdg108/cfccccfffffffa8888aeaafa8888888a8f8fcdcfcccccfff888",
  "888bbbbbffdddddd89f89aaaeaa88f888fbbbbf888c88888988fddddd8a88fafffffffa888afffffff8888",
  "a8aff9f89c88affffffcccfcefffffffddddfcf988a999d9bf8f88afaaafaccfcfe88898a99d9dfaaaaeaf",
  "ffffffaaaeaaeaaeaffffffaaafefabeaeaeeeeeeaaaaeabfabeeeeefeefefeeeeeeeeeaafaeafaabefaaa",
  "eeaaaabeabbfbfb8a9cacfffffffa9dacaebeae889fac9a9faf99fcacccdcec899caebbbeaeffffffc89cb",
  "c889caefffffffabeaf889cfc889dad99fdfd8a88c8fffffffeccccaebaef8888c88a8fff99d9f9eefeee8",
  "88fc8ffffffecccccc998c8888cda88f8c8fbbbfb888cd88889c89fd9d98ff88ffffffffad888afeaaa98f",
  "9889bdf9ff9c888ccccccg12/ecccccc8d88888cc8accfcccfffffbcccfcc88c98899d9d9g13/a888aaeaa",
  "af88888f8a8f8g13/888888bbbbbfffffffc89898888f8a88f888ffaaaa888df888898f99d9d99b9f99fff",
  "ffffa8f88aebfaa888ff89f8f8f89cff8dddfdfaaafaabbaffeecffcccf9f88888f8a88ff88faafaa888f8",
  "8888f8899dfdf"]

/-- Packed bitset 24 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask24 : Nat := sunMask% [
  "g29/b9fdfffffdf9g11/dg19/bfffbg11/bfffffddg255/eefdg11/dffeffffffcfffefffffffcffffeeg1",
  "5/efefdfffdg17/9g17/aaffffeefffffffffbag10/dcfffffaffffdfeg22/affffddag17/eg17/abg22/d",
  "ffffffbg10/dfffff8bg10/dg11/cfffffdffffffff9d9g27/cg18/dfffffeafffffffffbd9fffffbffffc",
  "cffffeefffffcfffffffffdg23/bfbbffffffbfbg18/bg20/bfbfbg10/bffbg130/eg18/bffffeg42/bg10",
  "/effffffbffffeg33/abfffffffffbfff9febg32/bfbfffffff9dffffffffaebcdfeg37/eeffffffffefef",
  "fffffeg35/eg10/eeffeffeg10/aeg15/bebfffdeaffffffffcbcffffdfdfff9affffbafffedccfffd99g1",
  "4/ebaeffdf88fffdfcg142/dbff9fffdfdb9g11/9fffffffffcffddffa9cffbffbdfffdcffbbffffffffdg",
  "13/eg20/bfffffaffag23/bg14/bg11/effffffffbffbffeffeg116/99g20/dffddfdf9fffdffddfdffdff",
  "fffdg10/dddg13/dff9dfffbfffffdfffffffffdfffdfff8ffeg18/bffffabfafffbg10/cffffbffffffff",
  "fcffcff9fb8g10/bfffaffebf8fb8g36/bffffbffffffffefbg11/bfbfafbg11/bg12/effffffbfaffag23",
  "0/dg24/cfeffffffffefcg10/ccg10/dddffdfddg21/eccffffffffdfdfff99g23/ddbffffffbfff9g11/d",
  "g10/ddfff999fbfbfbbfff99ffffbg11/dffffffdg112/cfeg15/effdffffeffffffdffdffdffcfdffffff",
  "fffefeffffffffddfdg24/dffdffdfffffff8ceg15/baeffffcceffafffffdffffffefeffffeg10/ddfff9",
  "8ddffbffffff8fcfffbffff8cdcffedg29/bbbbffdff9ffffffff99fdffdfdg15/dffdff999ffffbbdffdd",
  "dffffffdffffddffdfddg25/bbbfdfffffdf9g23/bbbfffffffffbffbffbfbbfffffffffbffdffdf9dffdf",
  "fdg113/"]

/-- Packed bitset 25 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask25 : Nat := sunMask% [
  "g30/9fdfffffdf9g35/bg11/bg347/dg17/aag15/bag17/effffdfeg27/dg37/ag41/dfffffeg11/dg17/d",
  "ffffffff9d9g27/cg25/eg17/bffffcdffffeeg15/dg349/bg13/9feg43/9dffffffffafffffeg38/eg17/",
  "eg35/eg14/effeg250/dg33/cffdfffffeffbfffffffdcffbbg22/eg29/eg50/eg14/eg119/ddg20/dffdd",
  "fdffffffffddg21/ddg14/dffddfffffffffdfffffffffdfffffffag29/efffbg25/effdg16/bfffbfffff",
  "ag55/bg15/eg26/effffffffag233/dg24/dg10/efcg22/dfdg27/eg10/dfdfffddg23/dg53/dg137/eg17",
  "/eg14/dfffffdffffdfffffffffefeg50/dcg16/bfeffffcfeffffffffdffffffefeg15/dg10/bffffff8f",
  "cfffbffffdcfffffdg29/bfbg15/bbg35/bbg50/bbbfffffffffdg41/bfbg10/bg11/dg116/"]

/-- Packed bitset 26 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask26 : Nat := sunMask% [
  "g30/9fffffffff9g47/bg262/eg14/dffeg10/efffffffcfffffeg17/efdg21/dg18/ag15/bag17/effffd",
  "feg27/dg37/ag59/dg17/dffffffff9ddg27/cg25/eg22/cfffffeeg15/dg309/bg38/ag14/bfebg42/bff",
  "fffffffbfffffeg38/eg17/eg35/eg14/eg13/eeg32/dfcg17/efffffccg22/efffdffffffffcg142/dg33",
  "/cffdffffffffbfffdffffcg12/dg13/eg20/bffffffffeg50/effffffffbg125/ddg20/dffddfdfdfffdf",
  "fddffffdg16/dfdg13/dffdg10/dg13/dfff8g29/eg29/dffdg16/bfffffffff9g55/bg15/eg35/bg341/d",
  "dg23/dg53/dg137/eg17/effdffffeffffffdfffffdffffdg48/dfffffdfffffff8cg23/cffffefffffdff",
  "ffffeg17/dg17/8fffffbffffddfffffdg148/dg41/bg12/bg128/"]

/-- Packed bitset 27 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask27 : Nat := sunMask% [
  "g30/9fdfffffdf9g47/bg347/bg18/afffffeg10/ag17/effffffeg22/bffffffag17/eg17/ag47/ag11/d",
  "g26/9fdg63/bfbg11/dfffffeg15/dg23/bfffffffffbfbg188/eg18/bffffeg53/eg56/bfffbfeg43/bff",
  "fffffffaffeg40/eeffffffffefeg42/eg11/eg17/eg32/cg26/cfffffbg20/dffcg148/dbffbg29/cg14/",
  "bffffdcffbg239/dg21/dfffdfdfffffffffdg21/dfdg13/dfffdfffffffffdfffffffffdfffffff8ffeg2",
  "3/effag29/cffcffbfbeg10/bfffbffeffcffcg41/bg10/bg15/eg26/effffffffaffag230/dg35/efcg23",
  "/ddg38/dfdfff9g25/dbg10/9g27/bfbg11/9g138/eg18/dffffeffffffdfffffdg16/eg50/bfeg15/bfff",
  "ffffceg34/dfffbg14/cg11/cg35/bbg15/bg30/bfffffbg50/bfffffffffdf9g35/bg33/dg113/"]

/-- Packed bitset 28 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask28 : Nat := sunMask% [
  "g30/9fffffffff9g47/bfffffdg257/eg13/dfffffffffcfffefffffffcfffffeg17/efffffdg36/ag28/e",
  "fffffeffffffeg22/afffffdg36/abg46/cg11/dg56/cg55/eg15/dg243/bg65/bg53/bfeg35/bfffffffb",
  "fffffffffafbfffeg38/effffffffefeg42/eg10/efffeffeg11/eg17/bg14/dfcg11/afffffafffffceff",
  "ffdg17/afffdfaffffffeg142/dbffdfffdfdf9g11/9fffffffffcffdffffffffbfffdffffcg12/dg13/eg",
  "20/bfffffbffeg23/bg26/effffffffbg125/9g21/dfffdfdfdfffdfffdg21/dfdg13/dg13/dg13/dfff8g",
  "29/eg19/bfffffffffdg19/bfffffffffcg39/bffffbffffffffefbg13/bfafbg31/bfag367/dg11/bg11/",
  "dg29/bg23/dg114/eg18/dffffeffffffdfffffdg25/dffdg24/dg13/bg49/eg11/dg18/cg164/dg23/bfb",
  "g15/bg141/"]

/-- Packed bitset 29 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask29 : Nat := sunMask% [
  "g16/99ffffff9fffff9fffffffff9g47/bbffffdg142/bffffffffbfffffbff9fffffdfdfffffffffbffff",
  "fdfddffdg11/bffffffffbg33/eg10/ecg16/effffffcfffefffffffcfffffefffeeffffffefffffefffff",
  "dg15/efeg11/9g15/dfcg16/ecfffefefffedg10/eeg11/eafffccdfffcg12/bg11/befeffbffaffdcg11/",
  "effffdffffffcfffffeffffddfeffdefffffffeff9ffffffefeffdffffffffbfffffffffeg25/efcfcg16/",
  "dffbffebg19/effcfffffeefffffffafcfffbg298/bg29/bg15/bfaffebg12/bfafefffeffffeffffffffa",
  "ag14/effeffffffbfffffffffaebfefabffbffffbg16/aeg11/eg10/effffffefffbafffffffffefeeg15/",
  "bfeffffafffafefffabg23/dfefffbfbg10/9fffdbcffffdfffff9affffbaffffdfefffddg16/bafffdfef",
  "fff9fag129/b9cg10/d8ffdfbfdfda9g11/9fffffffefcffccffffcefbeffcffffcffffffcfcfdfcfcbfef",
  "fffffffefeg11/88fffffbcfffe9ffef8fffffffcfffffffffefffbfbffffffdffffddffffffefffeeffff",
  "ffffbfbfdfbffbg117/eeg10/dcfefffffdffccfcfdfcfcffffffffdfffffcfffffeefffddcfefffffeffe",
  "ffdffceffffeffffdccfffdfffffdfdfffag37/bg11/bfffffffffdg19/bfffffffff8fffff9fffffdg27/",
  "bffefbffffff9feadg13/bfafbfffffffdfdfdeg18/9fafff9f9bfbfffffffffafag11/cffffffdffffdaf",
  "ffff9ff8ffdg11/bffbfeeffdfeeg11/cffffffffeffeffeff9ffdfddg223/bg13/bg10/ddg11/bg11/dff",
  "fffffffdg11/bffffffbbffffbffffffffbffbff9fdfdg126/deffefecffffedfffefdffcefcffcfdg18/e",
  "fddfceffefeg12/cfdeffcffdffdfffffffag13/edg10/dfffffffffdffffffffeffffeg11/ddg17/cffff",
  "ffff8g31/dcefeefeffffffffdfffffdedfdffefcg18/cfdffcefeefecffffcffffffcfcfffcfcffcffdg1",
  "8/bbbfffbfffffddfffdfdg21/bbbfffffffffdfffffbffbfffdfffffbbbfffffffff9g12/bbg10/88efff",
  "fadffffd9fff8f8fffffdfffffffffafbfffffefffeeeffffefffffecffffcfffffecfffcf9ffff89fffdf"]

/-- Packed bitset 30 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask30 : Nat := sunMask% [
  "g17/bg12/9fffffffff9g47/bbg261/eg17/effffffdfffefffffffcfffffefffeeg12/efffffdg45/dg18",
  "/edfffefefffedg10/eg17/dddfffeg149/cg24/ebg22/cfffffeeg358/bfbfffbg14/bg45/bfffffffffb",
  "fbfffbbg55/eg35/effffefffffffffeg26/efffbfbg14/dbcg10/bbg12/effffdg16/bafffdffffffbfag",
  "129/bfeg10/ddffdfffdfdb9g11/9fffffffffcffdfffffffffeffdffffcg12/dffbg10/eg14/afffffbff",
  "ffffffeg50/effffffffbfffffbffbg138/dffdffdfdfffdffffffffdfffffdg10/dg15/dffdg10/dg17/a",
  "g49/bfffffffffdg29/9fffffbg47/eg15/bfag33/bfbg341/bg37/bg11/dg21/bffffffbbffffbg11/bff",
  "ffffdg130/efffffffeg15/eg29/eg34/ag35/dg53/9g55/dfdffffdg18/dffffdffffffdg11/dfffffdff",
  "ffdg21/bg40/bbbg15/bffffffdfffffbfbfffffffffbg116/"]

/-- Packed bitset 31 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask31 : Nat := sunMask% [
  "g16/d9g76/dg285/efffffffcfffffeg17/eg35/9g15/dg19/dfffefefffeg11/eg17/cfdg29/eg35/dfff",
  "ffefffffffefffefffffffefffffffffeg49/efcfcg19/bfffbg19/efffffffffefffffffafffffbg525/e",
  "g111/dg139/9dg10/dfffdfbfffffbg11/9g13/cffffdefffffcffffdffffffcfcfdfefdg11/eg13/8dfff",
  "ffbdfffffffef8g35/ddffffffeg15/bg145/dg37/dg15/dg13/dfffffdg11/eg49/bfffffffffdg29/8ff",
  "fff9g45/bfeg51/bfag20/bg18/dfffffefffffbfffffdg11/bfffffefffffeg11/cg11/efffffbffffddg",
  "223/bg37/bg11/dg29/bg13/bfffff9fffdg133/eg17/eg29/eg17/efffffeg13/ag89/8g31/ddffeg45/c",
  "fdffdffffffcffffdffffffffcfffffdffdg34/dfffffdg33/dg44/bg10/89fffffbdg11/bfffffdffffff",
  "fffbfffffffefffefeg11/cffffdffffffcfffdfbffff99fffdf"]

/-- Packed bitset 32 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask32 : Nat := sunMask% [
  "g17/bg12/dfffffffff9g53/dg245/eg11/eg23/efffefffffffcfffffeg11/efffffefffffdg47/eg17/c",
  "fffefefffeg11/eg13/afffcfdg37/bfffdg23/dg49/bg37/cfeg19/bfffbg29/efffffffbfffffbg298/b",
  "g29/bg124/eeg11/eg10/eg11/ag30/effffafffefefffbg26/efffffbg10/bfffdfcg11/afffffaffffff",
  "effffdg17/afffdfeffffffag131/eg10/ddffdfbfdfdf9g11/9fffffffffcffdg12/dffffcffffffdfcfd",
  "g30/afffffbfffffbffffbg48/eg10/bffffffbg138/dfffcfdfdfefdg21/efffdfcg13/dfffefffffffff",
  "dfcg11/dfffag49/bfffffffffdg19/bfffffffffcfffffbg33/bffffbffffffffeg15/bfag14/eg18/bfa",
  "fffffbffbg358/dg11/bg11/dg21/bfffffffbg19/bfffdg133/dffffedfffefdfffefdg25/dffdg18/dfd",
  "fffffffffdfffffffag13/eg35/eg11/dg18/cffffffffag47/dfffffdfdfdg23/dfdffdffffffdffffdg1",
  "7/dffdg20/bg10/dg27/bfbfffffffffdfffffbffbg11/bg34/eefffffedffffddfffffdfffffdffffffff",
  "feg18/efffffedffffdfffffedfffcffffffedfffdf"]

/-- Packed bitset 33 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask33 : Nat := sunMask% [
  "g16/d9g22/dg53/dg157/bg28/ddg23/bg45/eg27/efffffffcfffffeg17/efffffdg15/eg13/9g35/dfff",
  "efefffeg11/eg13/efffcfdg29/efefffffefffcg23/dfffffefffffffefffefffffffefffffffffeg73/b",
  "fffbg19/efffffffffefffffffeg334/bg196/afffeg38/bg14/dg53/dg139/9dg14/dfbfdfdf9g11/9g19",
  "/efffffeg11/cfcfdfefdg25/8dfffffbcfffefffff8fffffffcg27/ddffffffeg15/bg183/dg29/dfffff",
  "dg11/ag59/dg19/bfffffffffcfffffdg33/bg11/dfefdg49/9fag391/dfffffffffdg11/bfffffffbg19/",
  "9fffdg126/defffffefffffffffefffffffeg23/efdffdg18/efdfffeg13/ag13/eg48/dg26/ag31/ddg14",
  "/dfffffdfdg25/cfdffdffffffeg19/dffdg34/dg39/dg44/bg10/89effffbdfffffffff8f8fffffdg17/e",
  "fffefeg11/eg11/cfffdfffffff9fffdf"]

/-- Packed bitset 34 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask34 : Nat := sunMask% [
  "g13/b9ff9bfbffbf9fffb9f9ffffddf99ffffdfb9df9fbfffbfffffffffbfbfbfbg10/bffbbbb9fddfffff",
  "fffdffdeeg11/aaffbbfbg15/abffabffffffafafaffbbfaffeefefffffffafaffbeaffabfaffafbfbfbbg",
  "133/eg10/beffaffeffbf9fff8fcfffcfffff8fbfffbfefffcfffffbfffffffccffcffeffefbfff9g15/cf",
  "fefffffffaeffffefffafafffafadfag14/befafffffeffdefeefffffffccffeg10/aafaffdaffffffffdf",
  "ffcafffefffffffbfff9affffa88ff9efaffbffdfffdfffffff9ff9fffffbefcffffdbff9df8fffacffff8",
  "fefffeg12/dfffddbbg11/effffeeg28/afcf8fbbeg10/bbf9fffffffefff8ffaffeg39/bffaffffff8b9f",
  "afbbffeaffffcffa9g15/dbbfbd9f9ffbfffffffaffeaaa9ff8ffffffdfdffdg113/efffffffefffcfefff",
  "faafffefffffffbfffcefffffbffffffbffffeffffdfbfffdabfffefafffcfbffffaafffcg11/dbbbg10/a",
  "affabg12/bbfbfbbefaaffffffbaeg16/bbfbfbabffafaffabfffffffaafaeg17/efffffffeeffefffffff",
  "affaefaffafffefeeffffeffaafaffffffffeefeefbbfbffaaffffafffefbffbffaffeeg25/b9ff9fffffb",
  "f9ff9bfbffbfffdfdfffffdffbff9ffbbfbfffdfddfbff9dfddg10/bffbbfb9f99g134/8ffcg10/9adf9fb",
  "fdfdf9fffffffff9f9fffffffefcffdffffffffbffbcfffdcfffffbefcfdeffffffdfdfdg217/df9g10/ag",
  "10/caffcfcaafefcbffcfcfffffeaaffffbefefffcfcffbffffeacfffdaffcffaffefff8fffffffffdfdfd",
  "ffe8ffefffffffecffefffffffcffeefaafffffefafffffeg11/bffdcfeefb9fbffccffeffffabfaffeafa",
  "cfeag25/efffeffffffbaffbafffffffbefbbg12/bbafbfffeffefbbfffffaffafefffeffffffbaaffag22",
  "8/cfcffeffffffff8ffcffffffcfff8e8fffffcfefcccfffffaf8f8g11/dddf9fdfaffffecfff8cffffbfa",
  "fffccffffffffdfdffffffefffffffe9ffefffffffeff8a8effbf8dcf8affffffeccfcffffffffdffdfdf9",
  "f9fdddfffffff8afefffeeefffeffffffdfffdg109/eebffefffffffe9ffcfebfffcefffedeffffddffefc",
  "fffeffdbfafffbfbeffffffff9fbdcc9g35/ag11/effcefbffffffffeffffff99fffdffffffadafeffffff",
  "ffdffdddbbfffabaffecbffecfbffffabaffcg12/9g12/bffffbffffb99ffdf9bffbff9ff9bdfffdg14/df",
  "fffdbfffddbfffbddffddg23/dg14/9fffffbfff9fff9f9f9g15/b9dfffbbbfbfffffffdf9fdd999g15/bb",
  "9ffdffffffdfffddffdg10/efffceeffffddffffdfcfffcddffcdfffffeeefeffffffefdffddffffffeccf",
  "fefffffffeffeeefcfccffffffdfdfdf"]

/-- Packed bitset 35 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask35 : Nat := sunMask% [
  "g29/b9fffffffff9g31/bg15/bfffffdg33/bg15/bfffbg36/bg12/bfbffbg184/dg13/dfffdg11/dg36/b",
  "g64/bfffffdbg35/bbg46/dg11/9g24/bg67/bf9g11/9g45/bfffffffffbfbfffbg31/bfbfdg17/bg13/dg",
  "135/bg47/bg67/bfffbg35/bffffbffffbfffffffffbfbg41/bg117/dg26/dfffffdg20/dff9g148/9bff9",
  "g29/dg14/bffffdg23/dg217/df9g21/dg37/dg15/dg13/dfffffffffdfdfffff9g29/bg29/dfffff9fbg1",
  "1/bfffffffffdffbg36/bfffbbg10/bg49/bfbffbg364/9bffffffbfff9g23/dfff9f9g11/9bg134/bg17/",
  "bfffdg11/dg31/9fbddg37/bg17/bg15/dg27/dfdfbfffffffffdffffdg11/dg12/dg22/bbg15/dg25/dff",
  "ffddffffbg50/bfffdfff9fdf9g39/dg22/dffffffdfffdg109/"]

/-- Packed bitset 36 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask36 : Nat := sunMask% [
  "g17/bg12/9fffffffff9g11/dg17/bg281/eg23/efffffffefffcg17/efffffeg21/dg20/afffffeg22/ef",
  "ffffefffeffeffffffffeffeg10/aag41/aafffdg12/dg29/dffffffeffffag78/bg23/efffffffffeg42/",
  "affffffafbg41/bg13/eaag130/eg11/effffffaffffeg11/eeg17/eg11/effffefffffeffffffag31/aff",
  "ag14/bfffbfeg35/bg17/afbg27/effeg11/effffffffefeeg10/ag30/effffbfffffeg36/bg14/dfdg11/",
  "bfffffbg11/9g17/bbffffbg135/affeg10/dbff9fffdfdf9g11/9fffffffefcffdffffffffbffbeffffeg",
  "18/dg223/9g21/cfffcfcfbfffcfffdg17/efffdfcfffffffefffffffffeg19/dfdfdfff9g29/bg29/dfff",
  "ff9fbg11/bg49/bffffbffffffffefbbg12/bfafbg24/effffffbfag353/bg13/dbg10/bbg10/dg11/dfff",
  "9fdg11/bbg22/dg114/eg18/cffffeffffffdfffefcfffffffffeffffffeffffffffdffdg38/ag11/eg14/",
  "eg11/dg10/eg11/dfffbg14/effffffffag38/bbfffdf9fffffffff9bdg23/dffffdfffffbg44/bg13/dff",
  "f9g23/bfbfffffffffbfffffbg17/bg13/dfffdg14/effffffdfffffdfefffcfdffcdg21/ddg11/eg12/ef",
  "efefffffffdfdfdf"]

/-- Packed bitset 37 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask37 : Nat := sunMask% [
  "g23/bfffffbbf9ffffddf99fffffffdffdfbfffbfffffffffbfbfbg19/bg11/dffdg14/bffbg18/bfffbff",
  "fffffffbfbfffbfbg18/bffffbbffffffbfbg147/bfffbfffffff9fffdg11/9fbfffffffffdfffffbg19/b",
  "g46/bg22/bg20/dg14/bg42/b9fff9ffffffffdfffdfffffffdffbfffffbfffffffdg10/bfffffbg18/dff",
  "fdfbg67/bfbg87/bg21/9g251/bfbg11/bg17/bfffbfffbbg30/bffffbfffffbffffffffbfbg41/bg21/bf",
  "bg15/bfbg66/bffffffffdg26/dfffffffdg15/bffbg137/bg13/9bff9fffffdf9fffffffffbf9g24/bg28",
  "/dg219/bg89/bg17/9g29/bg35/9ffffdfffffffffbg48/bfffbbg10/bbg14/bfbg18/bg12/bfbg231/dg2",
  "7/9f9fffffdfffdg11/bg11/dfdfffdfbg15/bfbg15/dg15/bg13/9bbfffffbddf9bg22/dfff9fdffdffff",
  "ffffbbg134/bg11/bfffffffffdg11/ddg12/bfbfffffbfffffffff9fbg73/9dfffdfffffffdg14/dfdfff",
  "ffbg17/bg17/9g22/bbg41/dfffffdffffbg29/dg14/bfffffffffbfffbfbfbg39/bg17/bfbg123/"]

/-- Packed bitset 38 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask38 : Nat := sunMask% [
  "g17/dfffffffdffffdfffffffffdffffffffdffdg55/eeg11/eg36/efeffffffffeefeg13/eeg196/efffd",
  "g45/cg10/eeffffefffffefffefeg18/efefffffeffdeffefffffffeeffeg10/eefeg12/dffffeg15/deff",
  "ffeecfffeg31/dfffffffffdfcfffefffffefefffeg16/ddg18/eg31/efeg25/efffffffffeg42/effffff",
  "dfdg39/dg16/eeeg141/dg11/eg35/dfffffdfffffeg29/dg13/eeg34/eeg22/eg17/eeg161/dfdg32/dg1",
  "71/effdfffdfdfdg11/dfffffffefeg15/effffeffffffefefffffffffdfffdg273/efffffeg29/eg11/df",
  "fffecg10/eg11/dfffffeeg28/defffffdffffceg10/efffffeeg28/eg11/eg51/efffffefffffffeg370/",
  "dfffffdg24/dffdfdfdfdfddg28/dg113/eg16/dfeffffcefffedfffffdg15/effffffeffffffffdffdg38",
  "/eg11/effdg11/effffffdg12/dg11/dfffddg16/effffffffeg15/dg23/dfffffdg30/dffffdffffdg146",
  "/dg10/efffdeeffffddffffdfcfffdfdg20/efdffddfffffffcfffefffffffeffeeefefefffffffdfdfdf"]

/-- Packed bitset 39 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask39 : Nat := sunMask% [
  "bbg14/d9ffffff99ffffdfffdfffff9g29/bffffffbg12/9bffdg13/eeg11/aaffbbffffbffffffebafbfb",
  "bffbffffffffbafaffffffffeefeg13/aefffffafffbaaafeffbfffbbffffbg31/bffffbfffffddg10/bbf",
  "ffffdfffddbfffffbffffbbg10/bffffff9fff9g19/effcffffffffcefeg20/eefefffefffffffcffeffeg",
  "14/effeffdffdffdg12/eg10/eef9cfefffafeefffffffeg15/cfcfffffeffdcffcffffffffeffeg10/aaf",
  "ccfdffefff8fffffbeag11/affafefffffaaffcffbg20/afffffafefffffebffaffaffffaeffffffffefef",
  "ffefffffffbfffdfabfffag11/eeg11/efefeg15/efefbbffbg19/effffffbffeaffffffffbffabffffbae",
  "bffafffffffeffdcfffffaffffffdb9f9ffffffffddffff99f9fffffffecdfffeabfbedfbg13/ba889ffff",
  "cfff9ffdff9g108/aaaffafffffffaafacefefffaaafffffefefffffffeeffffffafaffbafbffeefedebbf",
  "fdfbfffafaffbefbffafaaffbffabffabffff9aaeffafffffffaafbaaeeffeffffffffbfbfabefffeeefff",
  "feeffffbaffeffffffeabfbeeaag16/aafbffabffabffffbg13/aefaafffffffaaffffbfffffbeffffefff",
  "ffaffaffffffffeefeeg13/affbefaffaafbeffffabffag29/bg10/9fffdf9g11/bfffffbg11/9ffdg14/b",
  "bfddfbffdfffbg127/aaf9cfffffffbffdffb9fbfdbdf9ffffffffa8f9fffffffeecffdfffffffefffbeef",
  "ffefeffffcecfdffaffffdfffffeffffeg10/88fffffb8fffefffff8fffffffcg27/dcdfffffaffffeffff",
  "ef9fff9ffffff8g116/bg10/bffdffffffffbbfcffbffeffbffdfffdg10/bffefffffcfffffcffffffffbf",
  "ffffbffffff9fcffbffffffdfdffeag10/eafbffeeffffccffffbbfffffffbffcdffffbbfbfffefbffddff",
  "ffb9fbff9bfffffffbffaffbffacffff9bg22/effdeffffff9cg10/dfffdg13/bg16/efefffafffffeffff",
  "ff9cfffffcfffbg335/bffffffffbfbbffffffffbfffdfff9fffffbg20/ddfdfdf9fdfdfbffbffffbfffff",
  "fbg11/b9fdfdffffffafffffffefffag16/eg23/effeffeefefffefefffeg13/effeffefffbffffffeefff",
  "eg11/deefffecedfffdfffffdfffffccfffffdffeg13/efdffcg18/ccdffffeffffdffffdbfag11/efcdff",
  "ffff9fafffffffffdbg11/dafeffffffffdefccdfbg14/efbfffb99affffdfff9bg21/dcefeffedeffdfdf",
  "dfffffcfdfdceg16/dffffcedffcffeffeeefffeg13/dfffcffdffdg13/bbfbffffffffbdfdfff9g16/ddf",
  "ffffbfbfffffffff9ffdf9bffbg10/bbf99ffff9ffffffdfdfbbfffbfffffffeff88aeffffd99fffdf8f8f",
  "8fdfffdddfffffffffbbbfffecffcccf9ffff8fffeeefffffaffeecdcfcffcbffa9fdfdf"]

/-- Packed bitset 40 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask40 : Nat := sunMask% [
  "g17/bg12/dfffffffff9g29/bg23/dg257/eg23/efffefffffffcfffffeg17/efffffdg15/eg20/ag10/eg",
  "17/cfffffefffeffeffffffffeffeg10/aaffffdg31/efffffafffdg37/eg11/ag11/eg11/bg23/eg11/ef",
  "efeg19/bfffbg19/efffffffffeg21/bffag26/bfbg25/efffffefbfbeffbg14/aag16/bg218/effafffff",
  "fffaffag16/bfbfeg29/bfbeffbg17/afbg12/bg14/effeg20/eg13/afffffffffefeeg17/effffag42/bg",
  "10/bfffdfdg11/bfffffbg11/9g17/bbffdfbg135/affeg10/dfff9fbfdfdf9g11/9fffffffefcffdg11/b",
  "effffeffffffcfcfdfffffffdg22/afffffbefffffffffbfffffffeg35/effffeg10/bg123/bg25/cfffff",
  "eg23/efffffcg27/9fcfffffffffdfdfffag29/bfffffffbg21/dfffff9fbg11/bfffffffffcg39/bg29/b",
  "g16/eg11/effffffbg355/bg49/dfffffffdfbfffffffbg19/9fffdg133/cfffffdfffffdfffffcfffffff",
  "ffeg13/efdffcg18/eg11/dfffffffag49/eg12/dffbg14/effffffffag32/eefeffeffffdfdfdfffffcfd",
  "fdg23/cfdffcffffffeffffeg20/dg17/bg13/dfff9g23/bfbfffffffff9fffffbg17/9g32/eefffffdfff",
  "ffdfefffcfdfffdg17/efffccg11/eeg10/ecfcfcfffffffdfdfdf"]

/-- Packed bitset 41 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask41 : Nat := sunMask% [
  "g16/ddffffff9bffffdfffffffff9g53/dg157/bg17/bbfffffdfffddffffffbg16/bffffffdfffdg31/df",
  "feg20/effefffefffffffcffeffeg20/dffdg15/eg13/9ffeg32/cfffffeffdeg11/eg13/effccfdg14/eg",
  "14/eg11/cg23/eg17/effefffffeffffffffeg20/bg16/eg35/bbffbg19/effffffbffeg79/eeffffeeg22",
  "/eefffffeg480/dg34/dg17/ddffffdg132/ef9dfffffffbfffffb9fffdbdf9ffffffffeff9g20/effffee",
  "g10/cecfdffeg26/8dffffffcfffffffff8fffffffcg27/ddffffffefffffffffefdfff9ffffffdg142/ef",
  "ffffeg23/efffffeg45/ag17/eg11/bfffffffbg41/bfffffffffefffffbg25/dfffffffbeg10/dfffdg13",
  "/bg18/eg16/9cg401/ddfdfffffffdfbfffffffbg19/bfdg128/deeffffceffffdfffffdfffffcg23/efdf",
  "fdg18/ccdffffefffffffffdffeg13/cdg31/dffeg32/bfffff9ag31/ddfffffffeffffffdfffffcfdfdfe",
  "g21/cedffdffffffeeg17/dfffdg34/dg20/dg18/dffffdg23/dg11/bg14/8deeffffd9ffffffef8f8ffff",
  "fdg11/bfffffecffedcffffff8fffffefffffbffffcdefdffcffffbfffff"]

/-- Packed bitset 42 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask42 : Nat := sunMask% [
  "g17/dfffffffdffffdfffffffffdg218/dg17/dfffdg55/eg11/effeg23/efffefffffffcg56/eeffffeff",
  "fffeg26/efffffefffeffeg22/eefeg34/efffffeg48/efffffeg26/dg19/eg33/eg25/efffffffffeeg41",
  "/eg65/efeg141/dg47/dfffffdfffffeg29/dg13/eeg23/eg10/eg23/eg17/eeg161/dg34/dg156/effdg1",
  "4/dfffdfdfdg11/dfffffffefeffdg12/effffeffffffefeg259/efffffeg23/efffffeg56/eeffffeefff",
  "fdg17/cg12/effffddfffffdffffdg17/eeg28/eg10/dcg10/dfffdg32/efffefffffefffffffeg370/dg3",
  "1/dfdfdfdfffdg160/dfefffeceffffdfffffdfffffcefffffdffeg15/dffdg18/eeg15/dg14/effdg18/d",
  "g12/dg11/defecdg25/eg32/dffffffdfffffdfdfffffcfdfdceg16/dffffffdffdffffffeffffeg145/ef",
  "ffdfefffffdffffffdfffffdffffdg17/cffccfffffffcfffefefffffeffeeffefefffffffffdfdf"]

/-- Packed bitset 43 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask43 : Nat := sunMask% [
  "g24/ddffffdfffffffffdg53/dg163/ddg17/dg59/eg11/defeg20/eefefffefffffffcffeffeg20/dffdg",
  "26/eeffffefffffeg24/cfcfffffefffeg25/effddfdg41/eg23/eg17/effefffffeg46/eg59/eg42/eg16",
  "/dfdfdffffffffdfffffddfdfffffffecdfffeeffffdg17/dfdg11/dg131/eg11/eg17/efffffefffffeg2",
  "99/dg34/dg17/ddg137/eg17/dg19/dfffffffefeg15/eg11/dfdfdg257/efffffeg23/efffffeg63/efff",
  "ffcg29/efffffdfffffdg23/dg28/eg11/eg10/dfffdg32/eg16/ddg402/dfdfdfdfffdg69/eg23/effeff",
  "effefffffeg52/eeffffcedfffdfffffdfffffccfffffdffeg37/dddg39/dg11/dg12/defefffffffffefe",
  "g26/dg40/dfffffdfffffffcfdfdceg21/efdfffffffffeg150/efffffefffffddfffffdfdfffdffffdg17",
  "/cffefffdffffcfffffefffffeffeffddfdfffffffffdfff"]

/-- Packed bitset 44 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask44 : Nat := sunMask% [
  "33ff3f7fff7fffffffbbffbbffffff33ff73bfffbbfffffff7ff3333ff3337ff73f3ffff37g10/3bff33ff",
  "ffff33ff33bffffb73ff3f3b7ffbb37f73bbffbfbffff7fb7f3f37ff3bfffffff7ff7333ff33337f77ffff",
  "ff73fffb337f333b7f33ffffffbbffbbfffffb1fff1fffffff1b5f5199df99dfff9959df113fff33g12/19",
  "5f1f5fdf55ffffff1bdff99f7f13195f1fffffff1d7f519fdfdf11ff1fbbffbbf3df5199df991fff1111df",
  "f115df11fffffff5ff1513df9ff3df591ddfff57dffd11df1f3bff33ffffffd1ff159fdfd95fff1f595f13",
  "d35f73dddfdf5fff13515f3fdfdf1bfffffff5ff33517f13535ff3515fff53dffb515f13595f13ffffff59",
  "7f1bdfffdfb3ff7fddff7dbfff7b99ffbf9fff1991ff1995ff19fffffff5ff1991ff39b3ff5991ffff93ff",
  "f9f1ff1bddff5dffffffd5ff7d9fffd9b7ff3f7f7f7f337f7fbfffbb3fff33g22/bbffffff337f73377fff",
  "ffffff337f333b7f33ffffff337f33bffffb1fff1f3f7f335f5f539fdf991fff115f5f551fff11g10/331f",
  "5f913f7ff35f5fff1fdff91f5f331fff11ffffff1f7f1f9fdfd9f1ff1f5f5f11135f519ddf991fff911f5f",
  "11g13/5fff1115f11135f51f9dfff13fff9555f5799ff9bffffff917f919fdfd9fbffbf9fdfd99bdfd999d",
  "f99bfff99fddfdf9dff99g10/9f99dfb9fffffff9dfff9fdffbffffff99df99ffffffbbffbbffffff77ff3",
  "f7f7f37737f77fbffbf7fff3ff37f3777fff7fffffff7ff37737ff773ff77737fffffffff7f7f77g13/bff",
  "bfffffff1dff1f195f111b5f5399dfbf1fff1119ff111ddf11fffffffdff11195f111b5f51195fff9bdff9",
  "195f133f7f33ffffff1bff11ffdfdb15ff1f1d5f551fff55ffffff9fff9d195f1595ff15fffffff5fff519",
  "7f151f5f55115ffff7dffd115f1f195f1dfffffff1ff159fdfdd33ff3f3b7f3377ff77bbffbb3fff33337f",
  "7377ff77fffffff7ff33b3ff3333fff3777fff33g10/bbffbbffffff337f3bbffffb13ff5f1b5f91bbfffb",
  "dbdf991fff11535f1117df11fffffff7ff99ffffff335f51ffdfff13dffd135f131fff11ffffff337f339f",
  "dfd91fff5f1fdf51df5f559fdfd99fff511f5f51ffdf51g10/511f5fdfffffff9f5fff5fdff91f5f5f9fdf",
  "d9ffffff1f7ff19fdfd991ff5fd9df99135f5199df997fff77115f1115df55fffffff5ff1111df199bdfd9",
  "115fff53dff9915f339fff99ffffff117f119fdfdb33ffff3b7ff3337ffbbffffbfffff33f7ffb77fff3ff",
  "fffff7fff3337ff3bffffb7f7fff33fffb337ff33b7ff3ffffff33fff3bffffb33ff3f19ff1113ff5199ff",
  "999fff9911ff1115ff11fffffff5fff511ff1113ffd11fffff57fffd51ff3799ff99ffffff11ff199ffff9",
  "3fff3fbbffbb337f7bbbffbb3fff33337f7337fff3fffffff7ff33337f33337f7f337fffbbfffb337fbbg1",
  "2/b37f33ffffff11ffff59fff113fff1bffff91ffff111fff115fff1fffffff5fff111ffff13fff191ffff",
  "33fff911fff359fff1ffffff55fff59ffffb33ff3f5f5f5f135fdf9bdf9f1fff5f135f1g14/7ff1f135f1f",
  "135f7f135fffffffff135f1f3b5f1fffffff13ff1f9fdfdf13ff5f1b7f919fdff9ffffff3fff11135f139f",
  "df99fffffff7ff339bff99535f5113dfff13dff9135ff31bdf51ffffff137f11dfdfdf13ff1fffffff1f5f",
  "519fff993fff11ffffff17df51fffffff5ff11f15f11135f5199dfff57dff9115f13fd5f55ffffff117f11",
  "dfdfdd31ffffbb7fbfff5fddffdfdd3fff9f315fb9bdff99fffffff5ff99315fd9335fd9b15fff77dffdff",
  "ffff3f5fd9ffffffb9ffbdffffff5fff5f5d7f55577f5dddffdf5ffff7557f5755ff5ffffffff5ff57557f",
  "d557ff55557fff57ffff557f575d7f55ffffff577f55dfffdd11ff1f99df9d135f5599df9d1ffff5ffffff",
  "37ff37fffffff7ff371f5f9d137f55115fffbbffff115f1fd95f15ffffff157f15dfdfdd99ffbf1f5ff713",
  "5f5fbbffbb3fff13f15f13g13/5ff1f337f33175f53115fff9fdffbffffff7d5f57ffffff1f7f13bffffbf",
  "fffff397f91337fd1b9ff993fff91317f99f5ff91fffffff7ffd5f17f91ffffff757fff33fff9317f93g12",
  "/31ff91ffffdd7bff3f7bff333bff73bbffbf3fffb33bff333fff37g10/33bbff33fbff73fbffff3bffff3",
  "bff333bff77ffffff3bfff3bffffb"]

/-- Packed bitset 45 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask45 : Nat := sunMask% [
  "33ff3f7fff77ffffffbbffbbffffff33ff73bfffbbfffffff7ff3333ff3337ff73f3ffff37g10/3bff33ff",
  "ffff33ff33bffffb33ff3f3b7ff3337f73bbffbf3ffff7f37f3f37ff33fffffff7ff73337f33337f77ffff",
  "ff73fffb337f333b7f33ffffffbbffbbfffffb1fff1fffffff1b5f5199df99dfff99595f113fff33g12/19",
  "5f1f5f5f55ffffff1bdff91f7f13195f1fffffff1d7f519fdfdf11ff1fbbffbbf3df5199df991fff1111df",
  "f115df11fffffff5ff1513df1ff3df5115dfff57dffd11df1f3bff33ffffff51ff159fdfd95fff1f595f13",
  "535f73dddfdf5fff13515f3f5fdf13fffffff5ff33517f13535ff3515fff53dffb515f13595f13ffffff51",
  "7f13dfffdfb3ff7fddff7dbfff7b99ffbf9fff1991ff1995ff19fffffff5ff1991ff39b3ff5991ffff93ff",
  "f9f1ff1bddff5dffffffd5ff7d9fffd937ff3f7f7f7f337f77bfffbb3fff33g22/bbffffff337f73377fff",
  "ffffff337f333b7f33ffffff337f33bffffb1fff1f3f7f331f5f539fdf991fff115f5f551fff11g10/331f",
  "5f113f7ff35f5fff1fdff91f5f331fff11ffffff1f7f1f9fdfd9f1ff1f1f5f11135f519ddf991fff111f5f",
  "11g13/5fff1115f11135f51f9dfff13fff9555f5799ff9bffffff117f119fdfd9bbffbf9fdfd99bdfd999d",
  "f99bfff99fddfdf9dff99g10/9f99dfb9fffffff9dfff9fdffbffffff99df99ffffffbbffbbffffff77ff3",
  "f7f7f37737f77fbffbf7fff3ff37f3777fff7fffffff7ff37737ff773ff77737fffffffff7f7f77g13/bff",
  "bfffffff1dff1f195f111b5f5399dfbf1fff1119ff111ddf11fffffffdff11195f111b5f51195fff9bdff9",
  "195f133f7f33ffffff1bff11ffdfdb15ff1f1d5f551fff55ffffff9fff9d115f1515ff15fffffff5fff511",
  "7f151f5f55115ffff7dffd115f1f195f15fffffff1ff159fdfdd33ff3f3b7f3377ff77bbffbb3fff33337f",
  "7377ff77fffffff7ff3333ff3333ff73777fff33g10/bbffbbffffff337f33bffffb13ff5f1b5f11bbfffb",
  "9bdf991fff11535f1117df11fffffff7ff11ffffff335f51ffdfff13dffd135f131fff11ffffff337f339f",
  "dfd91fff5f1f5f515f5f559fdfd91fff511f5f51ffdf51g10/511f5f5fffffff1f5fff5fdff91f5f5f9fdf",
  "d9ffffff1f7ff19fdfd911ff5f99df99135f5199df997fff77115f1115df55fffffff5ff11115f119bdfd9",
  "115fff53dff9115f339fff99ffffff117f119fdfdb33ffff3b7ff3337ff3bffffbfffff33f7ff377fff3ff",
  "fffff7fff3337ff3bffffb7f7fff33fffb337ff33b7ff3ffffff33fff3bffffb33ff3f19ff1113ff5199ff",
  "999fff9911ff1115ff11fffffff5fff511ff1113ff511fffff57fffd51ff3799ff99ffffff11ff119ffff9",
  "3fff3fbbffbb337f73bbffbb3fff33337f7337fff3fffffff7ff33337f33337f7f337fff33fffb337f33g1",
  "2/337f33ffffff11ffff19fff113fff1bffff91ffff111fff115fff1fffffff5fff111ffff13fff111ffff",
  "33fff911fff359fff1ffffff55fff59ffffb33ff3f5f5f5f135f5f9bdf9f1fff5f135f1g14/7ff1f135f1f",
  "135f7f135fffffffff135f1f3b5f1fffffff13ff1f9fdfdf13ff5f1b7f119fdff9ffffff3fff11135f139f",
  "df99fffffff7ff339bff99535f51135fff13dff9135ff31b5f51ffffff137f11dfdfdf13ff1fffffff1f5f",
  "519fff993fff11ffffff17df51fffffff5ff11f15f11135f5199dfff57dff9115f13fd5f55ffffff117f11",
  "dfdfdd31ffff3b7fbfff5fddffdfdd3fff9f315fb9bdff99fffffff5ff99315fd9335fd9315fff77dffdff",
  "ffff3f5fd9ffffffb9ffbdffffff5fff5f5d7f55577f55ddffdf5ffff7557f5755ff5ffffffff5ff57557f",
  "55577f55557fff57ffff557f575d7f55ffffff577f55dfffdd11ff1f99df9d135f5599df9d1ffff5ffffff",
  "37ff37fffffff7ff371f5f15137f55115fffbbffff115f1f595f15ffffff157f15dfdfdd99ffbf1f5ff713",
  "5f5fbbffbb3fff13f15f13g13/5ff1f337f33175f53115fff9fdffbffffff7d5f57ffffff1f7f13bffffbf",
  "fffff397f91337fd1b9ff993fff91317f91f5ff91fffffff7ffd5f17f91ffffff757fff33fff9317f93g12",
  "/31ff91ffffdd3bff3f3bff333bff73bbffbf3fff333bff333fff37g10/333bff33fbff73fbffff3bffff3",
  "bff333bff77ffffff3bfff3bffffb"]

/-- Packed bitset 46 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask46 : Nat := sunMask% [
  "bfff3fffff7ffffffffbffbg17/bffffffff7ff7ff7ff3fb7fffff3ffffb7g11/bff7g23/bfbfffffbbfff",
  "ffbffbg13/bfffbg32/bg11/bg140/bff3ff7bfdffbfffff3bdfffffddfffbfffffff7ff7fdg10/bdfffff",
  "d7ffffd7ffffffff7g13/dfffffdfff7fdfffffdfff7g13/dfffffffff7g11/7fdg11/dfffffdg15/7g13/",
  "dfffffbbg10/bffffbf9ffffdfffffdffffd9dg16/9ffffbfbfff99bg11/bfffbfdfffdg26/7g13/bg37/b",
  "bfffbbg11/bbffbbfb7f7g13/bffffbdfffffbfffffdg10/dffffffdffffd9ffffdg12/9ffff9bg11/dfff",
  "ff9ffffbfffffdg12/9ffff9ffffffdf5fff9f5fffffdfffdfffffdfdg21/9ddfff9b5ffffbffff9bffffd",
  "f5g21/bg11/9ffffd9fdffdf9dffdffffffffdfffbg17/9g12/bffff9fdg10/bdffdg22/7fff7f7fff7f7g",
  "20/7g11/7ff7ffffffff7fffff7g46/9fffbddf5ffff9ffbfdffff9dffffd9ddf79g10/7fbd5f39bb5ff99",
  "fffff9bfffbbb5fbg21/dffbg109/bff3fbf7f3ff7ff7ffbffbfffff3bff7ffff7ff7g11/7fb7ffbfbffff",
  "bffffffb3g11/bffbbg12/bffffbdfff7fdf5ffdbffffffbffbdffffbg20/7g10/b35fffffffff97ffffdf",
  "5g21/9g221/bbffffff7fffb37ffbg11/bg11/bfffffff7ffffb77ffbg12/b3fffbf3fffbg18/bffffbbbf",
  "f3fdfffbddffffdf9ffbg14/5ffb9g13/dffb9fbfff9dfffffdfffffd3g22/bffffbbfff3fbfffbfb37f7b",
  "fbffbfffffbg20/7ff7ff77f3fffffffbbffffbffffff3ffbbg24/b9fffffffffdg23/dbg24/bfffbfffff",
  "fbbfffbg11/9g12/bfffffbbff3fff7f7ff35fffffffffdfffffdf5g16/7ff7fb77fbf9bffff93g17/b5fb",
  "g13/bfdfffdfff7fffffff9fdg13/3fffdfff9fffbffffffff7ff7g13/9fffffd7ffff9fdffffbdf7g13/d",
  "g19/5ff9g11/9ffffffffdff9g17/9fffff9ffffffffdfffffdfffff5ffdg14/dffdg14/dffdffdffdg13/",
  "dfffdg13/ddffdg26/dg129/d9ff3fbfffbdfffffff9ffbddg24/7ff7f9fffbd9ffffd93ffffbffffff3ff",
  "bg19/dffffdb9g10/b37f7ffbg32/7fffffffbf7fffb3ffffbg12/d7f7g13/bg13/7ffdf7fffdfffffdfff",
  "ffdg11/dfffffff7fffff5fffdfffffff7fffff3g33/dffff3fffff7fffff7fffffbfffffbg23/7fbg47/b",
  "fffff"]

/-- Packed bitset 47 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask47 : Nat := sunMask% [
  "g22/bg17/bg11/7fffff7g29/7g23/bffffffffbfffffbg20/bg185/bffbfffffdffbfffff3g20/7ff7g35",
  "/7g59/7g11/7g35/7g20/bg17/bg15/dg25/bg54/7g79/7g135/dfffffdg17/dg22/ddfffff7g17/7g46/b",
  "g206/bg11/bffffffbg10/7bg10/7fff7f7fff7g17/7g136/bffbffffffff7g38/7ff7g74/bg26/7g12/7g",
  "17/7g256/3g15/bg11/bfffffff7fffff7g23/bfffbg25/bffbfffffbffffffdg22/bbg19/bg17/3g32/bf",
  "ffffbff3fffbfbffbfffffbg20/7ff7ff77f7g20/3ffbg134/bffbfffff7fffdg34/7ff7ffffffffbfffff",
  "7g18/dg17/dg17/dg13/7fffdg16/7ff7g33/df7g48/bg11/bg44/7g35/dffdg37/ddffdg26/dg130/bffb",
  "g14/dffbdg28/7g26/3ffbg141/7ffffffffdfffffdfffffdg19/7fffff5fffdfffffff7g148/"]

/-- Packed bitset 48 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask48 : Nat := sunMask% [
  "bg21/bg17/bg19/bg11/bg47/bg23/bfffbg185/bg11/bfffffbg187/bg11/bg11/dg11/9g17/dg34/dg13",
  "2/bfffffdg17/dfffff9g17/dg17/dg41/dfdfffdfdfffffffffdfffffdfdg21/dddfff9g11/bg41/bffff",
  "fbg23/bg35/bg149/dfffbfdfdfffffffbffffffbdffffdbffffbg13/ddffdffdfffffffff9g31/dg227/d",
  "g53/dg261/bg11/bffffbg11/bg11/bg30/bg10/bg24/bfffffffffbfdffffdg22/bg25/dfffffdfffffdg",
  "35/bfffbfbffffbffffbfffffbg43/bfffffffffbbg156/dfffffdfdg27/dfffffdg19/dg17/dfffdg11/b",
  "fdg13/bfffdfff9fffbg25/dfffffdfffffdfffffffdg15/dg34/bg11/bg80/dffdffdg20/dg13/ddffdg2",
  "6/dg130/dffffbfffbg11/bg37/dfffffdfffffbfffffffffbg19/dffffdbg11/bg47/bg11/bg52/dg23/d",
  "g13/dfffdg156/"]

/-- Packed bitset 49 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask49 : Nat := sunMask% [
  "g10/7g11/bg17/bg11/7fffff7g29/7g32/bfffffbg20/bg44/bg143/bfffffdffbfffff3ffffffffdg14/",
  "7g164/bg17/bg41/bfffdg13/bfffbfffffdg149/dg11/dg23/bg29/dg79/bg57/dffdffdf9fffdfffffff",
  "fdg52/bfffdg26/7fffffff7g20/7g14/7ffffffff7fffff7g50/bdg10/bffffff9fffffdffff7bg10/7ff",
  "fff7ffffffdg16/bg249/7g52/bg18/7g244/bg11/3g15/bg11/bg17/bg19/3fffbg23/bg11/dfffffdg47",
  "/dg151/dfffffffffdg23/dg25/bg27/dg28/7g41/7ff7g30/dg35/dg13/3fffdfffffffbg11/7g27/dfff",
  "ffff7g36/bg11/bg11/bg17/bg62/dffdg23/dg13/ddg29/dg130/bffffffffbdfffffff9ffbg29/7g26/3",
  "g27/dg119/dfffffdg11/dg25/dg51/dg10/7g11/bfffffbg23/7g55/"]

/-- Packed bitset 50 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask50 : Nat := sunMask% [
  "bg18/bffbbfffffffbffffffffbbg10/bffbffbbbg11/bg11/bbffbg25/bfffffbbfffffbffbffffffffbf",
  "fffbfffbg13/bbffbbg13/bfffbfbffbbfbg130/b9ffffbfffbbfbfffbdbffbbbfffbbf9fffb9dffdbffff",
  "fffdff9f9bffffffffdfbg11/d9ffdg19/dfffdfffffffffdf9bffffffffdfdfffff9bffdfbfffff9bg10/",
  "bfffffdbffdfffffdg14/bffdfbbg16/dfbbffffdffffdbffffbdfffbf9fff9fffffffddfffdfffffffdff",
  "9f9fffb9fbffdf9bfffffbfffbfbfffbfdffddg12/dfffdg25/bfffbg23/bg13/bg12/bffbfbbffbbg18/9",
  "fffffbfffbbdfffffdfdffbbfffbbdfdfddg18/dfffddg12/dfdffbffffbbdffffdg19/bffffdfdfffdg11",
  "/dfffff9fdg16/dffff99dfff9bdffffbffff9bg10/9dg28/bfffffbg11/bg11/bg17/bg17/bg11/bg33/b",
  "ffbfffffbffbffffffffbffbg17/bg14/bg50/b9g16/9bf9ff99fffffbfffffffdffbff9dff9fbdfddfbdf",
  "fffbdffff9ff9bffffbbg14/dg11/dffdg16/bff9ffbdfdg11/dfffff9ffbfffdffdfbdfffffdffff9ffbf",
  "f9dfbdg14/dffdg114/bfffbbbg11/bfffbbffffbbbfffbg11/bfffffffbg23/bffffbg126/99ffffdfffb",
  "f9bffffdbffbfffffffbbffbfbg12/dff9f99ff9f9bffdfbbffffdbffffd9ffbf9fff9g13/dfffdfbfffff",
  "bfffffbbg40/bbg16/bbfffffbg28/bbffffdfffd9dffffdfbfffb9fffdb99ffdb9dffdg14/9ffd99bffdd",
  "9fffffdfffffdfffff99ffdbg17/dffffffbfffbbbbfffbfbffbfbfffbbg11/bg13/bffbbffffffbbffffb",
  "ffffbg30/ddffffdfffff9bfff9ffffff9ffffb99fff99dfff9fffffffdg17/bffffbbfffbf9fffbdffffd",
  "g12/dg11/dfdfffdfffffdfdfdfdfffdfdfdfdg17/dfdfdfdfdfffffdfdfffffffffdfffdfffdfdg15/dfd",
  "fdfffffdfffdf9fdg13/9fdfdf9f9fff9g11/bffffffffbffdf9bdfff9bffffdbffff9bdfdg13/dfdfdfbg",
  "11/bfdffdffffffbfff9bffffffbfdfd9g10/9fffffddbfdfddbfdfffffdfffffff9bffdfddg17/dfdg12/",
  "dffdffdfdfffffdffddffffdffddfffffffdffdffddfddffffdfffdfffffdg11/dg21/dfffffdffffddfff",
  "fddfffffdfffffdg23/ddfffdffffffdfffffdfffffddffffddg23/9ffffbfff9ddffffddbff9g13/bfffb",
  "g11/bf9fffff9fffdd9bffffbbffffd9ff9fd9ff9dg12/dffffd9bg10/9bfffffbffffbffffff9ffdg14/d",
  "ffdfbbffffbfffdf9bffff9g45/bg11/bg17/bg68/bffffffffbffbfffffbffbfffffbffbg20/bffbfffff",
  "bg11/bg34/"]

/-- Packed bitset 51 in the quad geo3r09pos z certificate. -/
noncomputable def certificateQuadGeo3R09PosZMask51 : Nat := sunMask% [
  "g22/bg17/bg19/bg11/bg15/bg25/bfffffbfffffffffbg13/bfffbg41/bbg142/bffffffbffffbbffffbb",
  "ffffffdfffdbg12/dg23/ddffdg19/dfffdg23/dg17/dg17/dg47/dfbg11/bg11/dg11/dg17/dg11/dg10/",
  "bfffffbfffffdg100/bg31/bfffbfdg17/dg23/dg17/dfffffffffbg31/dfdfffdg11/dfffffdfdg21/ddd",
  "fff9fdfffffffff9g12/dg28/bfffffbg23/bg35/bg45/bg11/bg95/bg17/dbfffffdfffffbg13/ddffdff",
  "dg11/dffffdg24/dg247/bg187/9fffffffffbf9g47/bg11/dfffffdfffbfffffbg19/bg11/bg59/bg35/b",
  "g23/dfffdbg10/dg17/dd9fffffdfffffdfffffdg10/bg17/dg12/bffffbffffbfffffbbg11/bg30/bg251",
  "/dg11/bfdg13/9fffdfff9fff9g25/dfffffdfffffdfffffffdg15/dfdg17/dffdg10/dbffffffffdfd9g1",
  "6/ddg14/dfffffff9fffdffdg17/dfdg12/dffdffdfdfffffdg11/ddg14/dfddg14/dg11/dg130/dffffbf",
  "ffbg11/bg37/9fffffdfffffbffffffdff9g19/dffffdbg11/bg47/bg11/bg57/bg17/bg175/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R09PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R09PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R09PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R09PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R09PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R09PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R09PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R09PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R09PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R09PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R09PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R09PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R09PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R09PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R09PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R09PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R09PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R09PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R09PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R09PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R09PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R09PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R09PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R09PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R09PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R09PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R09PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R09PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R09PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R09PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R09PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R09PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R09PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R09PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R09PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R09PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R09PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R09PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R09PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R09PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R09PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R09PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R09PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R09PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R09PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R09PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R09PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R09PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R09PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R09PosZMask49
private noncomputable def m48 : Nat := (sunMask% ["g3240/"])
private noncomputable def m49 : Nat := certificateQuadGeo3R09PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo3R09PosZMask51
private noncomputable def m51 : Nat := (sunMask% ["g3240/"])
private noncomputable def m52 : Nat := (sunMask% ["g3240/"])
private noncomputable def m53 : Nat := (sunMask% ["g3240/"])
private noncomputable def m54 : Nat := (sunMask% ["g3240/"])
private noncomputable def m55 : Nat := (sunMask% ["g3240/"])
private noncomputable def m56 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [36308, 35, 240037, 74552, 28292, 69932, 8163, 25368, 8183, 51634, 147, 211151, 206, 343,
    141188, 27453, 206320, 70256, 277657, 203158, 69989, 76747, 70050, 79237, 470, 20486, 82777,
    47140, 231896, 70326, 39223, 118543, 109871, 8841, 8805, 135310, 52116, 59552, 184442, 79669,
    20671, 701, 70395, 198618, 109945, 198594, 51838, 371, 51937, 174821, 52050, 85303, 92380,
    280361, 94592, 46206, 47435, 100318, 59965, 206365, 217475, 110145, 52315, 241240, 130386,
    212497, 204630, 138200, 80220, 217139, 123142, 151093, 76100, 35892, 145686, 247960, 70887,
    102670, 1348, 27588, 39804, 102739, 137070, 168390, 110410, 70603, 9523, 21671, 52710, 26365,
    237028, 218543, 239918, 102897, 107495, 70716, 82673, 1393, 25639, 151188, 21285, 21208,
    52673, 92392, 151212, 36567, 156846, 2083, 158172, 144627, 110602, 189289, 2192, 94536,
    206638, 76087, 2025, 156898, 128300, 53352, 313911, 82442, 110643, 119860, 280428, 165851,
    186001, 182261, 146157, 182097, 41241, 29608, 53656, 55800, 11289, 10993, 50036, 280448,
    204726, 246089, 30064, 280320, 40495, 282840, 259574, 212575, 129344, 173960, 30139, 48815,
    152103, 249629, 120516, 241349, 111250, 180929, 249281, 11271, 151580, 146953, 85948, 169307,
    96965, 100780, 230930, 138567, 213573, 185158, 191332, 87229, 100897, 101803, 279518, 122455,
    121749, 124414, 12274, 54045, 181025, 166587, 55305, 213157, 280390, 55358, 194427, 199099,
    279468, 280447, 232488, 235754, 111724, 29210, 175427, 71421, 166217, 144199, 71895, 281627,
    119015, 46082, 23216, 121499, 239385, 26715, 102813, 104683, 31841, 95501, 95544, 22514,
    72002, 214219, 138597, 118746, 116552, 100841, 124653, 158241, 185875, 29352, 144651, 105064,
    181012, 237720, 111516, 12123, 76285, 197644, 143166, 83698, 276761, 117220, 107672, 263426,
    235077, 37056, 229425, 63347, 120765, 225048, 72890, 26898, 206589, 205110, 81178, 78282,
    55593, 213391, 152715, 208408, 71644, 146652, 54220, 37851, 75280, 77500, 54496, 169022,
    11364, 92863, 54723, 194282, 169575, 158539, 232220, 237096, 214330, 117001, 254025, 232232,
    23449, 13178, 252706, 3698, 143150, 82316, 40683, 117233, 131505, 72834, 111691, 63435, 72305,
    72325, 105449, 12854, 50318, 232532, 72355, 32431, 252536, 55653, 259166, 320091, 263114,
    303914, 300683, 242599, 261995, 279566, 198203, 279599, 282659, 253419, 135902, 15489, 278325,
    122719, 15625, 135562, 262090, 281877, 42728, 94311, 112961, 88464, 295616, 306909, 274718,
    170479, 172979, 321823, 314842, 309567, 125875, 281958, 271253, 265430, 15717, 306021, 56584,
    33096, 327394, 176869, 265440, 176902, 313547, 318741, 249015, 246811, 326327, 140216, 43422,
    265141, 15913, 165968, 280953, 80084, 312223, 280981, 180827, 24442, 209669, 293016, 279226,
    38037, 277404, 43893, 303986, 84478, 273639, 126477, 92946, 252685, 129065, 215346, 314925,
    287121, 187354, 16541, 307118, 251025, 251041, 126669, 89128, 218403, 299967, 95009, 184705,
    195471, 212208, 67786, 296560, 121877, 220758, 252309, 161297, 267441, 299984, 279814, 184734,
    184749, 16945, 238862, 291172, 318313, 255151, 283912, 306430, 213026, 313355, 306097, 311886,
    89617, 317422, 114374, 281103, 258364, 7572, 179751, 243144, 281155, 44247, 287307, 177509,
    281181, 142074, 35383, 49869, 215634, 51525, 135719, 7670, 187673, 207758, 78767, 189605,
    281206, 177585, 291185, 289607, 90195, 57829, 57861, 278774, 215762, 44806, 177965, 7985,
    288078, 121237, 281235, 161947, 267709, 202286, 202315, 273934, 165041, 18011, 98997]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [167078, 288270, 215862, 74133, 300074, 243459, 171331, 99072, 102507, 262746, 74171, 212836,
    270622, 58321, 115213, 179950, 38461, 90507, 300140, 251448, 74194, 167791, 165145, 18346,
    127391, 326641, 18408, 58462, 210551, 318383, 180577, 227392, 68916, 239064, 295682, 300185,
    257567, 99403, 44922, 213435, 78867, 321710, 90734, 247662, 69189, 281312, 239129, 196082,
    216814, 99574, 234521, 58640, 178326, 300217, 69285, 311540, 253445, 279385, 234544, 115392,
    285762, 180072, 19121, 304205, 135035, 99650, 227636, 273687, 234593, 290680, 135131, 128904,
    217919, 45331, 69420, 279056, 300439, 273707, 256269, 245780]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 84736, 69919, 58939, 20109, 123713, 47085, 116, 59012, 47097, 115810, 49, 51563, 58974,
    25358, 154027, 25333, 73, 76669, 20274, 27280, 236047, 27382, 109777, 76704, 218, 51623,
    59108, 82869, 145198, 85179, 70346, 230854, 28436, 39430, 70140, 69968, 118951, 130985, 8508,
    70119, 240058, 20956, 36391, 288617, 8390, 28427, 20708, 74600, 36348, 59259, 28501, 52134,
    165683, 222635, 51925, 82267, 145150, 82987, 163220, 236058, 28455, 28471, 36632, 740, 20388,
    28730, 52426, 38811, 92441, 52327, 60265, 31740, 442, 48032, 52692, 211202, 237055, 116850,
    25808, 8553, 52788, 102596, 145644, 21122, 93407, 52844, 9166, 1561, 110877, 94676, 87034,
    83198, 163786, 71187, 33185, 21118, 141262, 3088, 102412, 33234, 224116, 52597, 85523, 145551,
    48464, 1463, 52492, 92488, 110169, 9990, 21753, 110450, 208026, 151995, 61356, 48117, 71348,
    72640, 10505, 216425, 34093, 212604, 54703, 137944, 124891, 237110, 208501, 3722, 2614,
    168486, 93708, 93715, 29883, 101740, 2750, 143828, 249197, 232248, 54052, 4049, 236167,
    105282, 306283, 257292, 87145, 278169, 46517, 56130, 235325, 88254, 286510, 278352, 56426,
    192017, 172974, 113062, 84322, 43125, 15750, 113211, 318593, 233711, 133907, 233805, 170904,
    89610, 305657, 155860, 34792, 255349, 149493, 129272]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 31656, 192629, 224034, 138154, 150850, 94164, 20641, 115949, 52906, 79936, 128410, 33352,
    118671, 95819, 79841, 151176, 71672, 27700, 204608, 21401, 79707, 74776, 1831, 47493, 182295,
    131912, 138696, 111981, 41825, 130676, 143990, 286320, 113648, 233993, 189586, 220985]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [38688, 35869, 136957, 74566, 25306, 25424, 163233, 69955, 135788, 236934, 165446, 118671,
    94164, 20641, 138154, 100423, 21426, 52906, 154637, 243885, 236573, 128410, 173932, 232038,
    155220, 34128, 188367, 225056, 41825]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 38688, 31656, 51702, 27264, 69955, 224034, 138154, 150850, 151176, 171869, 118671, 95819,
    79841, 154781, 39747, 222675, 71672, 33257, 118980, 52946, 79707, 33352, 1831, 138696, 111981,
    41825, 233397, 209805, 220985]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [38688, 35869, 25424, 157509, 69955, 94458, 135788, 171869, 243885, 20188, 165446, 51702,
    115906, 84846, 94164, 32755, 151176, 71672, 21426, 154637, 163284, 183704, 167226, 80766,
    138696, 225056, 78246, 117501, 220985]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 69919, 58939, 47085, 20109, 116, 47097, 51563, 58974, 49, 35869, 25424, 69955, 165446,
    136957, 59012, 115810, 74566, 115792, 73, 25333, 109777, 230854, 27288, 27382, 115826, 8508,
    236043, 218, 51623, 94164, 36391, 115949, 145198, 31673, 59108, 36348, 70346, 240058, 85149,
    69968, 135788, 20956, 100423, 163233, 31740, 74600, 84846, 38811, 36632, 740, 32755, 192771,
    237481, 59928, 243885, 28471, 8553, 154637, 36609, 163284, 79312, 52788, 33185, 50905, 52625,
    145648, 20862, 151509, 224143, 96247, 25942, 59622, 9166, 21426, 82987, 110169, 9990, 241897,
    207346, 128410, 29225, 173932, 172264, 144497, 231296, 182169, 37459, 230710, 87034, 27652,
    116239, 102412, 91301, 33234, 224116, 21753, 75246, 197002, 120405, 122094, 168962, 216425,
    211356, 94676, 63107, 306454, 104744, 237110, 2469, 111503, 3669, 62204, 234991, 80701,
    184018, 29858, 55178, 3949, 41413, 261661, 191366, 54052, 55365, 206444, 50879, 236167,
    225056, 304317, 12512, 112669, 158487, 278169, 235325, 88246, 312906, 286510, 238313, 84322,
    281477, 274846, 215188, 130676, 121015, 76415, 250898, 247108, 233805, 283855, 304756, 140719,
    235925, 283458, 44112, 210055, 226959, 24614, 149493]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [38688, 142, 154027, 213929, 198541, 51447, 85179, 8390, 115979, 232038, 51925, 25808, 145150,
    245629, 165683, 60401, 118671, 76704, 70119, 20641, 39430, 155084, 52692, 163220, 92441,
    236058, 28436, 20708, 48032, 9224, 141262, 143747, 211202, 52906, 110450, 110877, 84952,
    71348, 11207, 34093, 313490, 53869, 122116, 265216, 95555, 7234, 308910, 278668, 140759,
    187582, 270285, 319049, 34792]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [38690, 142, 213929, 59025, 58994, 118940, 91172, 76704, 82267, 75852, 115979, 20686, 257320,
    51447, 8390, 145148, 245629, 36700, 232038, 20641, 155084, 52692, 165683, 92441, 146098,
    118671, 49926, 206350, 116326, 1429, 52906, 110450, 116416, 11207, 53869, 122116, 124364,
    63404, 152458, 54133, 13701, 265216, 92929, 283306, 95555, 161129, 296693, 7234, 140755,
    283097, 270285, 319049, 58008]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [38688, 123713, 154027, 28427, 91173, 198541, 115906, 35142, 39430, 52329, 131332, 70119, 82267,
    145150, 165683, 236058, 60265, 20188, 28455, 25808, 39787, 60401, 174925, 218556, 107834,
    76704, 71187, 52692, 52906, 110450, 208026, 110877, 84952, 71348, 34093, 229374, 313490,
    208501, 72773, 22115, 265216, 43125, 308910, 140759, 279833, 142053]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [38688, 213929, 82199, 58994, 118940, 131095, 35142, 51447, 82267, 25808, 115979, 257320,
    249766, 109812, 70533, 245629, 206350, 131332, 229277, 232038, 155084, 85440, 165683, 60401,
    107834, 20188, 28455, 32685, 116326, 39787, 52492, 8973, 26578, 174925, 218556, 80312, 34093,
    229374, 313490, 11616, 125729, 179634, 43125, 185373, 7234, 114307, 142053, 319049]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [69875, 20121, 69919, 58939, 47096, 58974, 116, 69955, 154027, 115810, 20188, 31673, 218,
    115906, 109777, 8367, 49540, 236047, 59108, 82747, 150787, 28427, 80401, 76704, 145150,
    104157, 145194, 59532, 20388, 51623, 20426, 157509, 25808, 94458, 230854, 32693, 118556,
    32389, 39430, 85179, 130985, 70346, 31740, 79591, 102335, 740, 59491, 163220, 171869, 198468,
    91173, 163233, 175190, 118951, 35943, 189017, 131003, 145553, 84846, 33257, 236058, 103117,
    28455, 48462, 1463, 9179, 1362, 110169, 52329, 163284, 60265, 173702, 33185, 168836, 232067,
    52597, 145551, 48464, 171938, 52625, 208501, 41716, 234991, 182173, 72781, 107834, 154781,
    116326, 3088, 110060, 39787, 92488, 110445, 77913, 208026, 151995, 95737, 71870, 61510,
    281370, 186026, 185743, 32044, 167226, 237106, 86898, 158046, 86928, 168482, 30440, 230710,
    81064, 232171, 193274, 12512, 59809, 138215, 28683, 9224, 77815, 102604, 21122, 33234, 71672,
    52426, 123107, 26095, 198660, 80252, 11705, 198436, 138299, 135871, 110877, 80868, 33352,
    11768, 61356, 48119, 41229, 207848, 224732, 240991, 216388, 84952, 136252, 71348, 75336,
    234935, 231464, 219431, 232056, 53077, 10617, 22440, 10149, 166704, 192807, 33555, 47381,
    152213, 151287, 123987, 211356, 13087, 212604, 94682, 108917, 137944, 251909, 104744, 111465,
    158553, 163625, 53805, 2532, 13801, 63197, 240164, 30367, 103303, 55133, 151620, 236167,
    105282, 272354, 285953, 83762, 147630, 78246, 71617, 287539, 22115, 11616, 46517, 96918, 3075,
    135385, 56130, 215050, 170271, 326501, 300706, 181783, 229741, 56353, 242790, 117501, 265216,
    220246, 233397, 172974, 266215, 6293, 43125, 292777, 209807, 284422, 129658, 133907, 268562,
    233805, 281420, 323056, 118846, 211550, 275236, 130195, 73913, 95581, 307623, 328196, 74042,
    149436, 220985, 128750, 322155, 264758, 68465, 157360, 327441, 278831, 141141, 293735, 241523,
    95592, 205750, 309370, 211724, 294816, 101358, 252620, 268999, 173375, 270734, 279018, 108440,
    212450, 108491]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [3, 16, 84740, 20109, 123713, 27280, 51563, 8508, 73, 28436, 128239, 25358, 70140, 95819, 48032,
    27264, 51440, 49, 59012, 69968, 118671, 141206, 8553, 288617, 39747, 116773, 151176, 222635,
    232323, 222675, 224116, 26578, 61976, 180977, 111981, 41825, 278169, 286510, 233711, 7123,
    245280, 34792, 226979, 243226]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [3, 20109, 82197, 25424, 123713, 8508, 35142, 73, 27280, 47085, 51563, 109812, 25358, 27264,
    20956, 70140, 70119, 95819, 212067, 163248, 9990, 115792, 49, 69968, 8553, 52788, 288617,
    151176, 31798, 59012, 224116, 93407, 52844, 38811, 131008, 82987, 116850, 2429, 77344, 278169,
    286510, 113062, 133379, 233711, 279833, 255349, 149493, 220960]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [84740, 35119, 49823, 25307, 58959, 82197, 123713, 27264, 35142, 25344, 49, 70140, 27280, 51440,
    70216, 95819, 212067, 100237, 141206, 115946, 116773, 116152, 70027, 28436, 20246, 51712,
    130379, 244401, 151176, 222635, 95940, 185596, 71187, 9936, 9665, 145520, 82427, 28889,
    131008, 36781, 242138, 122376, 276510, 29295, 120529, 33759, 71487, 168858, 62034, 96411,
    214443, 77344, 55577, 278169, 128496, 233711, 67398, 310333]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35119, 82197, 25307, 25424, 27264, 123713, 73, 35142, 32313, 25344, 109812, 141206, 212067,
    115792, 70216, 76734, 93407, 47234, 70027, 28436, 172314, 20246, 185596, 145520, 131111, 1561,
    33569, 131008, 36781, 122376, 29295, 85923, 33759, 168858, 109451, 112171, 96411, 217318,
    40891, 77344, 279536, 286510, 42871, 324776, 56928, 326164, 215935, 38617, 239226, 183351]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 69875, 58939, 47097, 58974, 25424, 73, 58994, 69955, 82197, 115906, 20188, 35142, 74566,
    236043, 109812, 31673, 115792, 70533, 59108, 32693, 25808, 20389, 32685, 157509, 52108, 51623,
    218, 212067, 36182, 76734, 91173, 204548, 74600, 8553, 84846, 60401, 163233, 93361, 93407,
    52860, 163248, 135788, 96247, 48462, 145551, 110169, 9432, 52329, 28455, 1463, 131008, 32373,
    163284, 173702, 135368, 131332, 39787, 76029, 1362, 20862, 55746, 71870, 219431, 27652,
    142677, 52597, 212081, 131111, 26095, 151074, 120651, 21753, 80868, 172264, 240991, 218556,
    129416, 10523, 122376, 211356, 122572, 112171, 208501, 63197, 158288, 72773, 37459, 229394,
    12512, 185208, 11616, 218268, 116756, 52388, 25940, 116326, 47286, 91301, 1549, 52492, 240803,
    32794, 36761, 261071, 11760, 61043, 116416, 71348, 74771, 40138, 29024, 61510, 11337, 63107,
    103190, 138583, 169597, 237106, 229374, 72731, 2532, 313490, 86898, 111503, 158038, 86928,
    168482, 12205, 107834, 29858, 147591, 124461, 205805, 50879, 37620, 287192, 285953, 83762,
    232497, 21603, 5055, 193274, 107739, 112669, 199403, 63657, 37180, 24185, 84286, 117501,
    286510, 271569, 266215, 291073, 6293, 43125, 157127, 324674, 218336, 212709, 274972, 28074,
    274107, 277543, 278490, 31188, 277860, 233805, 281420, 323056, 140719, 80327, 82710, 182894,
    57290, 292265, 161374, 7367, 130195, 195557, 230001, 294052, 234054, 167067, 288738, 74043,
    31295, 197402, 149493, 68192, 221026, 327441, 277909]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [69919, 20109, 35869, 51563, 47085, 116, 154027, 115810, 8508, 27280, 28427, 145194, 145150,
    165446, 94458, 39430, 70346, 69968, 740, 171869, 32755, 163220, 189017, 59012, 25333, 82747,
    52788, 33569, 60265, 50852, 52625, 145648, 59928, 236058, 9990, 110445, 151509, 230710,
    109777, 20956, 32748, 102731, 232075, 110060, 123107, 38811, 1561, 47234, 208026, 241897,
    110877, 207346, 116850, 29225, 174925, 94676, 104744, 167226, 3722, 234991, 182173, 236167,
    104245, 78246, 13701, 278169, 312906, 265216, 76415, 133907, 211550, 73913, 95581]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [35119, 69919, 20109, 35869, 47085, 116, 27280, 35521, 70346, 165446, 80403, 51447, 32755,
    115979, 25333, 185588, 740, 245077, 192771, 189017, 59012, 31740, 32748, 21390, 82987, 249766,
    20956, 52788, 155084, 206350, 100423, 8973, 59928, 80252, 11022, 120405, 76833, 26331, 85440,
    36645, 38811, 279999, 75246, 241897, 207346, 29225, 216389, 85874, 50858, 94676, 53712,
    192838, 144523, 234991, 182169, 80701, 4460, 13701, 125654, 186775, 125729, 176699, 88480,
    76415, 217391, 7202, 283458, 258963]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35119, 25307, 35869, 116, 28427, 145150, 82747, 185588, 154027, 35525, 740, 32765, 32389,
    70346, 32313, 20246, 118556, 115810, 94458, 171869, 25801, 28436, 163220, 189017, 60265,
    47234, 206992, 109777, 154781, 236058, 50858, 241743, 47715, 35943, 92488, 123107, 33569,
    138299, 36781, 137090, 94676, 167226, 192838, 234991, 182173, 217714, 63384, 40891, 78246,
    287539, 125654, 265216, 120867, 56928, 211550, 73913, 95581, 141141]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35119, 25307, 20109, 35869, 47085, 116, 165446, 192646, 28427, 35525, 80403, 94458, 32765,
    25801, 32748, 171869, 185596, 20956, 145150, 223586, 52788, 163220, 249766, 154091, 206992,
    51842, 206342, 144180, 85440, 123107, 47234, 29183, 85874, 53712, 241743, 47715, 100423,
    35943, 76132, 21426, 33569, 1785, 241897, 207346, 29225, 232110, 216389, 219370, 50858,
    110840, 172351, 61605, 167226, 192838, 234991, 182173, 138992, 40891, 131735, 78246, 13701,
    261383, 253607, 250627, 250951, 283297, 211550, 135679, 318098]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 20109, 25424, 47097, 115792, 73, 192617, 58994, 165446, 25333, 74564, 154041, 25507, 59102,
    51447, 185596, 118940, 177, 218, 168021, 277657, 413, 28501, 74592, 80403, 31902, 85127,
    50741, 70533, 82777, 32748, 32755, 82267, 122014, 153999, 193436, 52108, 217053, 8841, 156684,
    145268, 109892, 190764, 136646, 85139, 184442, 157540, 145198, 8685, 157509, 135788, 8934,
    70708, 85440, 84846, 21426, 100423, 27588, 764, 155084, 206350, 33209, 25639, 120651, 84823,
    76867, 249766, 948, 129687, 1348, 80474, 60401, 52307, 26331, 102897, 1302, 35647, 216255,
    196334, 31827, 39638, 168754, 9432, 138200, 29451, 145520, 142677, 21257, 52426, 26355,
    151082, 121742, 203234, 184490, 9990, 204595, 31952, 25940, 31798, 1071, 39689, 76132, 21285,
    27652, 60112, 91301, 94592, 52844, 32794, 36645, 116326, 93407, 48462, 52860, 36567, 118247,
    234902, 102850, 141450, 108813, 71781, 141477, 179224, 279493, 256537, 144199, 80312, 72410,
    249781, 3128, 84924, 208011, 49985, 77409, 223609, 168918, 131401, 32933, 10934, 116821,
    22298, 144627, 92564, 213117, 241897, 29225, 47749, 204161, 120053, 110757, 248596, 301006,
    228386, 71895, 141332, 154842, 155118, 198907, 204971, 124029, 50036, 172202, 11034, 36761,
    180400, 2184, 172245, 157784, 120405, 71310, 280424, 61397, 216389, 61043, 74771, 3502,
    236586, 39941, 198920, 128290, 212122, 116416, 185354, 112104, 179275, 173987, 86448, 72060,
    277296, 142290, 303784, 75526, 232147, 12189, 62252, 34315, 237813, 29858, 3949, 54031,
    230520, 4001, 27888, 83757, 256059, 48163, 107949, 121536, 249820, 130584, 12460, 131735,
    235583, 80010, 12654, 93768, 96672, 55499, 4460, 207206, 72305, 63972, 54133, 13701, 55646,
    41148, 94573, 112082, 22514, 116526, 23343, 23419, 182120, 183704, 232234, 135453, 117087,
    199581, 185192, 117122, 158076, 251922, 172535, 169403, 294993, 208539, 80701, 143150, 13292,
    276747, 2733, 263468, 217178, 93708, 78105, 55309, 33865, 143854, 22618, 131505, 103002,
    55358, 152305, 236167, 32536, 97387, 40883, 40896, 39032, 111194, 26920, 304317, 121785,
    12512, 156998, 112447, 120585, 120608, 12660, 298634, 145861, 104196, 147275, 155330, 112536,
    193757, 155345, 86109, 48696, 282857, 279535, 120827, 211975, 4563, 132042, 208408, 252538,
    94744, 3316, 171974, 53698, 63102, 199485, 222430, 29740, 204772, 103190, 54723, 182283,
    34119, 230486, 192838, 184863, 232389, 54965, 158319, 248817, 147053, 2750, 63323, 197661,
    145014, 256993, 165540, 103011, 235754, 152440, 240451, 240956, 158099, 146461, 137291,
    172593, 271912, 71580, 112627, 26977, 208339, 101003, 263237, 54097, 12854, 129628, 22918,
    175825, 235099, 47822, 252556, 175852, 236624, 305149, 214555, 256650, 73105, 309134, 324194,
    322388, 158945, 35746, 261764, 218586, 175953, 299670, 314653, 159116, 30785, 314667, 328532,
    49669, 78301, 300581, 232688, 208828, 139392, 109086, 159219, 159343, 166252, 300593, 283476,
    225433, 238032, 181144, 229653, 237165, 194569, 64824, 254266, 300267, 280599, 167485, 314567,
    155418, 147853, 273544, 240844, 179424, 314318, 257898, 179468, 304574, 147896, 109666,
    323005, 139504, 236681, 300289, 301111, 325413, 30969, 280694, 236298, 23892, 233005, 182511,
    259469, 169904, 108301, 254510, 15010, 166302, 235993, 91893, 254537, 154239, 282956, 24084,
    285400, 125425, 160004, 106469, 280777, 209288, 248956, 310228, 233219, 207248, 148459,
    279536, 279552, 279612, 73551, 197249, 125692, 112882, 231103, 286510, 279621, 240854, 42720]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [253607, 6131, 300751, 298083, 250452, 6195, 238244, 306984, 279644, 119369, 125826, 6250,
    266436, 298151, 15674, 15689, 240521, 43323, 300783, 176849, 176869, 43422, 279712, 177030,
    300803, 277514, 218336, 298196, 51516, 167571, 193786, 279733, 66869, 212709, 37989, 253785,
    177246, 88672, 155679, 252883, 88706, 155706, 177289, 43743, 237233, 250850, 164681, 82604,
    278522, 250902, 170655, 28119, 28144, 329490, 7045, 252919, 43957, 250951, 281344, 233782,
    315323, 308856, 170761, 187354, 16541, 309357, 270088, 281420, 315488, 304756, 252972, 185373,
    308878, 235907, 230809, 228647, 277055, 212208, 314971, 209937, 278613, 252309, 235925, 73903,
    249081, 279814, 258963, 259182, 161501, 238774, 161514, 161529, 257255, 7460, 272963, 89610,
    258364, 89704, 287311, 149327, 35383, 264588, 89902, 51525, 73997, 44301, 238868, 177561,
    7649, 17067, 264626, 210113, 293610, 300959, 78745, 277242, 294052, 74017, 81626, 165670,
    74043, 315601, 17293, 195752, 262596, 195792, 121136, 264824, 300966, 198382, 44537, 44585,
    253008, 136634, 24768, 279914, 300978, 284071, 134672, 276004, 267581, 279932, 156012, 295079,
    295124, 141110, 210337, 68548, 318098]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43, 217010, 58939, 69932, 145122, 25465, 35869, 8163, 69955, 136957, 84762, 32693, 25532,
    213929, 147, 351, 8183, 76704, 31740, 141188, 197995, 92304, 27382, 59108, 79669, 36391,
    20247, 145176, 94164, 20368, 115826, 59086, 28322, 49926, 20956, 48320, 27288, 91172, 36632,
    231896, 8553, 470, 75852, 70009, 76747, 79312, 245077, 76100, 25390, 115979, 245629, 59552,
    69989, 121992, 240077, 203306, 203388, 20671, 20686, 150932, 31934, 207953, 154637, 79936,
    109871, 47435, 145648, 168042, 84891, 192771, 60076, 243885, 123142, 76833, 50905, 8973,
    237481, 137070, 241240, 118266, 96247, 237028, 257320, 32455, 121635, 82673, 2083, 145671,
    27553, 116239, 21371, 102412, 46206, 21390, 9166, 38811, 70981, 28789, 163233, 224227, 34006,
    224143, 70887, 224116, 240803, 20862, 110145, 82987, 163284, 252450, 242125, 165869, 39462,
    52788, 33185, 151049, 1031, 1052, 50025, 145644, 52710, 213646, 218182, 145686, 102739,
    138383, 248770, 219314, 248658, 32509, 154874, 92749, 100650, 144608, 53282, 224533, 80868,
    136313, 237597, 151509, 124257, 11900, 211356, 306454, 182169, 53869, 122633, 175485, 111594,
    199099, 206444, 279468, 152336, 96656, 211401, 236623, 86775, 146642, 55653, 48546, 232067,
    143747, 45966, 138471, 124206, 83116, 280380, 40402, 288993, 77864, 29183, 154896, 172264,
    71429, 35921, 245544, 229277, 124876, 11337, 13115, 94676, 63107, 32021, 54703, 11386, 63754,
    137944, 100841, 214330, 124643, 229374, 124306, 2469, 72731, 181012, 78046, 231296, 12088,
    87229, 3669, 62204, 3698, 237720, 188337, 12123, 121749, 143166, 12274, 166587, 12294, 261661,
    280390, 26833, 62431, 4195, 124460, 2818, 232488, 37620, 218139, 63448, 152428, 21603, 138992,
    5055, 118791, 61748, 55468, 213391, 71644, 103564, 300540, 138046, 14115, 141731, 282564,
    132161, 237888, 158969, 303601, 237135, 325540, 14307, 143264, 181129, 307921, 314699, 191662,
    292591, 225456, 238134, 236481, 321835, 225902, 164508, 88256, 125729, 176699, 88480, 197786,
    233421, 238293, 233433, 82565, 238313, 84322, 265430, 236375, 265141, 157127, 15913, 80084,
    179691, 217745, 226544, 273639, 197346, 226639, 238665, 161129, 67786, 140719, 38219, 7234,
    299984, 119437, 114140, 16823, 307977, 195591, 114307, 313355, 311886, 7572, 275383, 142053,
    319049, 135719, 226959, 311956, 78767, 220948, 149493]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [49, 59012, 59025, 129787, 47085, 118671, 51563, 20559, 27271, 116, 142, 8508, 165430, 25989,
    120419, 145148, 35892, 203158, 109777, 28471, 82287, 60211, 69968, 82811, 222351, 115949,
    52024, 59916, 35538, 36348, 21139, 59622, 221569, 173815, 194427, 51838, 21208, 39592, 107495,
    151212, 95972, 165683, 218543, 259488, 197002, 146098, 11207, 120718, 122116, 230710, 47493,
    232499, 205110, 152715, 139311, 185229, 232671, 235158, 264002, 286661, 225961, 281877,
    233450, 143322, 283306, 241140, 114546, 17363, 251351]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [59012, 59025, 47085, 129787, 118671, 35157, 116, 142, 8508, 20559, 27271, 183659, 165430,
    47157, 332, 184416, 33217, 25989, 120419, 145148, 222351, 35892, 109812, 214120, 115995,
    60211, 85615, 82199, 35538, 109777, 32685, 171792, 221569, 115890, 80398, 240105, 29428,
    28758, 165687, 131351, 263726, 173815, 194427, 230854, 39592, 9240, 35263, 85368, 80252,
    21719, 110479, 54260, 197002, 110894, 208052, 11207, 116988, 118762, 71541, 158553, 119886,
    230710, 47493, 138676, 40812, 232499, 231011, 12888, 237827, 318829, 237866, 232671, 235158,
    286661, 265638, 225961, 143322, 235405, 316647, 241140, 114546]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69875, 59012, 39223, 74552, 47085, 20188, 51563, 8508, 118671, 116, 51792, 332, 82199, 203158,
    701, 69968, 109812, 35892, 109777, 32685, 82287, 60094, 218543, 59928, 47303, 131111, 85368,
    95972, 216425, 51838, 21208, 39592, 213349, 21139, 107495, 39787, 52625, 26095, 70603, 80252,
    185744, 197002, 175427, 116988, 303757, 144651, 48917, 208521, 230753, 158288, 287106, 232171,
    232499, 205110, 152715, 278169, 225114, 32602, 185229, 232671, 261995, 282659, 281877, 43125,
    56972, 80139, 316647, 241140, 316680, 114957]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69875, 59025, 129787, 35157, 118671, 70112, 27271, 332, 35521, 165430, 184416, 183659, 51792,
    145148, 171792, 115995, 82199, 32685, 35263, 82287, 60094, 109812, 85368, 221569, 130484,
    95120, 115890, 240105, 9523, 47421, 110316, 28758, 131351, 158288, 72781, 295604, 123255,
    8805, 21208, 60024, 9240, 48059, 70801, 151319, 218543, 21719, 263726, 27769, 123452, 286542,
    175427, 214311, 230885, 81981, 116988, 54806, 303757, 119886, 144523, 230753, 34233, 287106,
    231011, 152675, 12888, 318829, 315780, 139311, 232671, 81295, 125771, 144817, 329504, 182894,
    241140, 316680, 114957]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 35157, 27271, 25465, 35869, 129787, 136957, 203144, 32693, 59025, 20247, 213931, 28322,
    207901, 25532, 351, 48320, 20368, 141188, 94164, 82199, 32685, 109812, 75852, 76747, 81946,
    115824, 70112, 183659, 240400, 59086, 217037, 237446, 332, 27288, 20956, 32720, 51843, 91172,
    184416, 104156, 70009, 109777, 145148, 8553, 115890, 20389, 95885, 611, 171792, 245629,
    240077, 39462, 25390, 150932, 115995, 221569, 118963, 115979, 145648, 138169, 31934, 203306,
    203388, 80514, 193257, 80536, 204561, 60076, 165430, 240105, 109871, 8863, 9523, 8973, 102578,
    192771, 237481, 141289, 243885, 95120, 85368, 70981, 28758, 180617, 163233, 52672, 21355,
    116239, 48501, 110316, 1892, 145686, 130484, 257320, 82673, 92542, 47715, 47421, 48059, 45966,
    28612, 163248, 137120, 71192, 224143, 192756, 60024, 39592, 9240, 52710, 46206, 213646, 21390,
    9166, 21559, 28789, 131351, 124206, 166638, 224237, 263726, 221614, 268536, 54260, 146000,
    286542, 208052, 165869, 52788, 151049, 48546, 184087, 50025, 21369, 145640, 1272, 76106,
    218207, 39787, 94468, 20862, 32455, 207373, 248770, 32509, 83108, 92525, 92558, 151874,
    110450, 93574, 10993, 144612, 22319, 110648, 157908, 94636, 172264, 157807, 237597, 2324,
    116437, 2454, 11207, 124257, 11900, 214311, 208434, 230885, 29668, 13115, 100841, 303757,
    72735, 93139, 266093, 87229, 97229, 123184, 41735, 87239, 216907, 206418, 175485, 30494,
    111614, 103408, 62431, 4099, 217196, 63360, 40812, 96656, 123255, 55468, 86775, 12888, 110362,
    1052, 217665, 232067, 145549, 237030, 218182, 21551, 38811, 1362, 28740, 219314, 21719,
    237568, 190622, 185825, 175204, 259296, 27769, 53282, 85729, 85751, 110894, 29210, 93453,
    41226, 169246, 35921, 124876, 26765, 84989, 72000, 63107, 248807, 37367, 54806, 229374,
    124306, 2469, 3584, 144523, 71567, 222432, 169367, 86899, 12088, 129374, 48917, 54913, 105090,
    230753, 228985, 168486, 188337, 182169, 249386, 12205, 287106, 230710, 189832, 197644, 53997,
    97317, 63841, 48680, 111594, 12294, 63869, 55373, 26833, 13921, 22711, 63448, 21603, 138771,
    138992, 236623, 231011, 72333, 55562, 81178, 22933, 81192, 172653, 237827, 318829, 239535,
    237888, 303601, 315780, 237135, 256689, 232671, 30803, 105828, 81295, 159306, 254223, 179405,
    182445, 263937, 314699, 225456, 257347, 65047, 321321, 250112, 222483, 23845, 291743, 301914,
    316590, 106438, 225827, 216581, 144244, 321835, 194737, 164508, 235315, 189372, 88256, 233320,
    318929, 176699, 125771, 179617, 88480, 310998, 197786, 233421, 276821, 220343, 238293, 240320,
    299741, 93205, 230571, 209496, 207029, 143322, 43352, 236375, 241069, 195027, 217747, 205502,
    148685, 257125, 238570, 144006, 277854, 226544, 273639, 286847, 135626, 133883, 289452,
    170778, 297193, 228609, 276994, 243057, 57059, 7212, 140719, 229937, 7234, 182894, 7341, 7372,
    16823, 258988, 247248, 316647, 306077, 223256, 114307, 44112, 50566, 270226, 243182, 319552,
    142091, 238890, 114546, 301436, 81685, 216741, 84681, 114957, 236772, 31366]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [217010, 69932, 8163, 92304, 51737, 197995, 69955, 147, 51572, 47157, 79675, 36391, 231896,
    75895, 59108, 27382, 8183, 142, 49926, 121992, 33309, 49516, 85615, 241240, 214120, 76729,
    79312, 206552, 79300, 224151, 96247, 29428, 35263, 224116, 165704, 80398, 47435, 52625, 21694,
    21411, 252450, 138383, 100650, 222351, 213349, 27553, 36592, 168042, 118266, 248658, 154874,
    173815, 92749, 110479, 2083, 80868, 306454, 83597, 124643, 189239, 78046, 208510, 204855,
    248310, 32085, 121749, 276761, 138676, 239491, 232488, 77703, 81092, 213391, 55653, 315773,
    282564, 292591, 250301, 235405, 114140, 255341, 315129]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [69875, 75778, 49816, 123712, 76729, 51737, 39228, 142205, 25790, 33309, 69955, 59108, 69989,
    27382, 108587, 52019, 35521, 206552, 92304, 26044, 70682, 165494, 214120, 79300, 222351,
    224151, 28919, 110047, 263790, 142, 33217, 108765, 198571, 39416, 29428, 26058, 224116, 1319,
    52491, 168042, 96479, 120802, 37780, 224042, 275730, 80398, 151127, 108883, 1131, 47282,
    46190, 21694, 21411, 248658, 173815, 100650, 118331, 129894, 83163, 92759, 48757, 120718,
    208510, 248310, 239491, 124460, 232488, 81092, 41091, 159212, 259350, 82559, 233242, 250338,
    209420, 122238, 313504, 113584, 166025, 79520, 114140, 314452, 255341, 290052]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [69875, 217010, 8163, 49816, 51572, 184399, 197995, 59108, 49926, 49516, 77026, 69955, 51980,
    121992, 775, 50806, 51792, 108587, 52019, 35521, 35263, 224116, 45817, 145386, 60094, 50937,
    55653, 39416, 145612, 47282, 118266, 248658, 92749, 100650, 29183, 118331, 146790, 80868,
    206774, 219601, 11386, 124643, 78046, 263790, 72781, 4195, 232488, 81092, 295604, 213391,
    290305, 282564, 159249, 218329, 122238, 15913, 215427, 239722, 114140, 316680, 121118, 255331,
    315129, 215667]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69875, 75778, 8163, 49816, 76729, 145129, 39228, 45774, 142205, 25325, 33309, 110072, 25790,
    108587, 52019, 131110, 35521, 206552, 50806, 26044, 45817, 70682, 165494, 39378, 20614, 35263,
    28919, 224042, 108765, 198571, 39416, 26058, 224116, 21411, 60094, 182001, 146790, 80398,
    116219, 224151, 108883, 145386, 145612, 47282, 1157, 1548, 1319, 52491, 21694, 118331, 189307,
    206774, 54495, 208521, 94249, 29838, 246103, 96479, 72781, 93695, 248310, 239491, 81092,
    295604, 41091, 63616, 259350, 218329, 250338, 226051, 122238, 313504, 179674, 113584, 166025,
    249372, 114140, 314452, 316680, 121118, 255341, 202213]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [69875, 74552, 20188, 35869, 69955, 8163, 86, 184399, 82199, 211151, 32693, 8183, 351, 20464,
    59108, 197995, 35521, 48320, 109812, 25914, 32685, 8553, 332, 207696, 33435, 20956, 91173,
    184416, 51792, 20389, 51980, 197445, 145218, 8805, 59456, 59552, 25390, 192683, 20686, 168366,
    20486, 20671, 223818, 157597, 75108, 47715, 8973, 60094, 154344, 173702, 157557, 102670,
    151188, 102739, 77026, 192771, 241240, 110337, 109871, 70801, 145500, 110143, 123142, 76833,
    47435, 110316, 39787, 131111, 240803, 102578, 110244, 163233, 163248, 9523, 52388, 47286,
    237028, 20862, 110410, 163284, 55746, 59765, 35263, 110145, 218543, 91386, 50937, 224227,
    52788, 184087, 212081, 1549, 269240, 216291, 92525, 80842, 29499, 189042, 242125, 53282,
    123452, 80868, 138263, 172264, 175427, 168962, 85874, 219431, 131618, 12123, 279468, 211401,
    194366, 295604, 154408, 55560, 11616, 261383, 131540, 21208, 45817, 141242, 28789, 248774,
    143112, 165837, 144608, 218556, 50858, 110840, 116988, 251909, 112171, 53712, 277945, 23449,
    181012, 87229, 48917, 158288, 188337, 218482, 124720, 72781, 12205, 287106, 124461, 40852,
    72890, 285953, 21603, 138992, 236623, 5055, 182317, 123255, 112454, 87045, 259326, 236997,
    29911, 199714, 242238, 246386, 46470, 87096, 83878, 63657, 91750, 158487, 185208, 55653,
    37180, 21671, 241850, 280380, 288993, 154874, 29183, 198436, 30064, 240991, 136313, 146149,
    258770, 11869, 13087, 63107, 81981, 26777, 100841, 13138, 124643, 237106, 211261, 229374,
    2469, 144523, 72731, 78046, 231310, 208521, 237720, 119064, 158091, 263790, 37620, 287192,
    118791, 164007, 249940, 147280, 40362, 12686, 77728, 132012, 179189, 179210, 81178, 152675,
    147400, 146652, 208677, 289088, 282564, 214593, 139271, 280514, 5213, 250112, 164298, 322683,
    300505, 191713, 301914, 240652, 301704, 32145, 184669, 301216, 254472, 174773, 194671, 252844,
    153005, 193597, 42570, 235888, 280757, 209231, 191929, 174208, 176599, 302182, 66019, 66044,
    160174, 88256, 253417, 125729, 314802, 144817, 88480, 197786, 157127, 15913, 280089, 312223,
    179685, 148578, 205502, 201209, 192337, 317231, 250627, 82586, 257125, 261124, 177406, 197346,
    209849, 215346, 95009, 329504, 7202, 67786, 140719, 38219, 299984, 313591, 182894, 135679,
    16823, 16881, 316680, 149387, 165644, 288738, 31295, 264670, 149493, 155929, 212019, 17541,
    161813, 279897, 280186, 326512, 288052, 327441, 202213, 31379, 187927, 144974, 216756]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [36308, 35, 47085, 58939, 35157, 116, 69932, 213929, 39223, 701, 147, 28292, 115890, 190990,
    59086, 115979, 245077, 69989, 76734, 79669, 118266, 257320, 141188, 51838, 121635, 2083, 470,
    151093, 35892, 70603, 279999, 96247, 232075, 76100, 21390, 52492, 145648, 131008, 217475,
    207346, 206444, 93827, 70887, 116239, 45966, 85368, 26095, 218182, 32455, 75246, 2192, 71348,
    131332, 229277, 3556, 95544, 211356, 213566, 94676, 11386, 144651, 2532, 313490, 213682, 3698,
    234991, 182169, 101803, 147591, 152428, 86775, 46489, 72355, 152715, 71644, 217745, 76415,
    273639, 113838, 241140, 135719, 226959, 78767, 114896]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 35157, 25465, 59024, 25532, 25325, 51572, 20368, 154541, 147, 145148, 75852, 70009, 59086,
    76704, 115824, 115890, 27288, 70112, 190990, 20247, 69989, 240077, 218655, 31934, 115979,
    80536, 118266, 115995, 116239, 144180, 141188, 240107, 9240, 48059, 224116, 21390, 70981,
    257320, 141289, 32455, 2083, 165869, 96247, 1508, 145386, 145612, 1272, 232067, 76100, 102412,
    85368, 130484, 21705, 100650, 286542, 237597, 13115, 94676, 229572, 34150, 12888, 110362,
    46206, 1157, 45966, 218182, 94468, 145686, 145648, 237568, 151852, 92749, 151874, 118331,
    11070, 146790, 208052, 206757, 116437, 245548, 229277, 11386, 137944, 214330, 303757, 13178,
    119886, 93465, 3584, 12088, 97229, 168486, 182169, 147593, 35274, 229616, 86775, 136277,
    71644, 300540, 303601, 256689, 274296, 232671, 278267, 81295, 159958, 106438, 320305, 179621,
    233421, 327883, 217745, 193400, 226544, 273639, 113838, 238665, 243057, 211536, 201579,
    114140, 135719, 226959, 78767, 114957]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [36308, 49436, 154541, 25325, 69932, 192646, 51572, 115906, 39223, 701, 147, 28292, 20246,
    20363, 59024, 35142, 190990, 171819, 240107, 25474, 69989, 20734, 118266, 35943, 70603, 9818,
    204588, 141188, 470, 51838, 51842, 223586, 102414, 93361, 154091, 198495, 28455, 145386,
    145612, 76100, 109998, 39804, 9108, 207346, 71870, 219370, 93827, 70887, 217215, 144180,
    52492, 26095, 131008, 60449, 146069, 23015, 11760, 206757, 71348, 1845, 172351, 96945, 11337,
    11386, 191334, 169597, 185875, 13178, 144649, 2532, 313490, 158038, 163875, 101803, 147591,
    137963, 218139, 158658, 46488, 71644, 272285, 179621, 327883, 320109, 273639, 182733, 296560,
    211536, 201579, 78728, 161374, 130195, 78767, 278774, 44806]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [81874, 35157, 35170, 20368, 154541, 25325, 28292, 27329, 192646, 76734, 59024, 45774, 8768,
    190990, 136210, 102390, 198571, 723, 213931, 70112, 25608, 39249, 20734, 71001, 896, 45755,
    51842, 82810, 223586, 145612, 1157, 31934, 85415, 257320, 115890, 224213, 130484, 154091,
    20246, 198495, 9240, 102414, 109998, 21390, 826, 131008, 61177, 144604, 80226, 26056, 217215,
    48465, 27682, 35943, 52492, 76029, 85368, 70981, 83149, 288971, 151874, 192794, 11670, 146069,
    118331, 146790, 71830, 219721, 169597, 144649, 138654, 97229, 168486, 124685, 96479, 147593,
    35274, 21984, 213702, 158658, 152428, 186121, 128477, 12620, 197670, 203447, 122201, 108060,
    46488, 191508, 237297, 303601, 106221, 32616, 164374, 252816, 308612, 206863, 159958, 106438,
    82340, 179621, 298110, 327883, 67098, 226544]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [69875, 35157, 8163, 59024, 32693, 82199, 20224, 20247, 203144, 213931, 28322, 25325, 25790,
    20464, 115824, 48320, 20368, 217037, 59086, 192683, 104143, 32685, 332, 35521, 198495, 109812,
    183659, 81946, 70112, 45755, 115890, 107463, 70009, 50806, 184416, 31698, 51792, 145148,
    45774, 104156, 245629, 197445, 20389, 198571, 39378, 136210, 108587, 168646, 190990, 723,
    223818, 240073, 115995, 240107, 80536, 157599, 121992, 102390, 896, 85495, 39416, 168366,
    222184, 110337, 85392, 45817, 35263, 219253, 8973, 102578, 192771, 60094, 277472, 110262,
    32455, 9240, 47715, 48059, 1157, 144180, 211205, 31934, 826, 168784, 110244, 185639, 52672,
    80226, 145612, 232067, 48465, 71053, 166638, 192756, 9523, 1272, 9691, 218207, 39787, 1892,
    70981, 224213, 180617, 130484, 257320, 94636, 151049, 145386, 47282, 109998, 70801, 74850,
    85368, 138169, 248774, 137120, 151852, 92525, 151874, 141265, 286542, 208052, 11137, 2324,
    1845, 36794, 110840, 219601, 48902, 216907, 48546, 184087, 76833, 145549, 116052, 110316,
    218182, 145686, 203505, 169209, 21719, 237568, 263726, 248349, 217226, 257673, 120668, 144471,
    53282, 85767, 118331, 203541, 146790, 138263, 206757, 206774, 237597, 85874, 50858, 219586,
    13115, 81981, 11395, 13146, 229374, 112226, 211372, 313490, 129374, 3690, 87239, 72781, 35274,
    136844, 96656, 182317, 123253, 128477, 154408, 97529, 236997, 197670, 62843, 37722, 46470,
    142574, 179210, 136277, 83878, 50318, 91750, 158487, 60024, 217665, 96042, 21390, 151319,
    38811, 28612, 102715, 300555, 83108, 154874, 246220, 288971, 218746, 29183, 25894, 260753,
    110648, 157908, 169246, 240991, 249401, 136313, 35921, 116437, 218556, 23325, 84989, 214219,
    248807, 30279, 167150, 290724, 189238, 93465, 144523, 71567, 158028, 169367, 213005, 213682,
    48917, 208521, 228985, 237720, 97229, 117137, 119064, 168486, 188337, 182173, 246103, 12205,
    13878, 287106, 93491, 147593, 63360, 96575, 22711, 158658, 138755, 141644, 21603, 236623,
    40920, 194362, 295604, 211942, 14007, 23641, 158443, 49055, 249940, 112490, 245639, 249851,
    199714, 203661, 219697, 40362, 242238, 147306, 12686, 77736, 105385, 184618, 265282, 55560,
    63616, 152675, 81192, 139080, 131540, 64074, 73103, 64087, 290305, 256670, 289088, 329529,
    91765, 282564, 214593, 256689, 186279, 64472, 64497, 319486, 81295, 159249, 200252, 317366,
    322683, 191713, 256363, 291743, 301914, 297925, 184669, 169859, 306830, 209089, 324895,
    155456, 256914, 252812, 65579, 164374, 174773, 252816, 252856, 106438, 168547, 269597, 225827,
    218329, 298465, 160211, 88256, 250338, 117497, 42697, 125771, 192000, 179617, 88480, 197786,
    327883, 276821, 220343, 240320, 313504, 130529, 217747, 153132, 254835, 140346, 254869,
    187174, 220555, 126235, 120979, 257125, 261124, 226544, 296300, 286843, 289452, 170778,
    238665, 276994, 243057, 16668, 299705, 201579, 182894, 215488, 258988, 322546, 142091, 293592,
    316680, 121118, 255331, 165644, 284039, 289595, 127009, 38312, 206289, 312641, 24749, 149580,
    247313, 89993, 46697, 255450, 212019, 44570, 17541, 227091, 229167, 253027, 297349, 258435,
    260315, 216741, 141099, 114957, 202213, 31366, 144974, 216756, 68563, 190294]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35, 74552, 211151, 25465, 25532, 351, 27288, 76704, 35869, 184399, 8553, 51572, 91172, 49926,
    51843, 69955, 75852, 20956, 77026, 25390, 145500, 59108, 95120, 51980, 47421, 221569, 115979,
    59765, 47435, 775, 163284, 141289, 82673, 224237, 71192, 26058, 116239, 46206, 45966, 22173,
    21551, 218543, 163248, 259296, 206016, 54913, 40852, 86775, 55653, 8863, 116219, 110362,
    21369, 1549, 237028, 94468, 110145, 163233, 124206, 185825, 268536, 26765, 63107, 54703,
    63754, 124643, 23449, 124306, 3584, 222432, 78046, 87229, 12123, 124685, 41735, 263790,
    124461, 232488, 269367, 81178, 237135, 250112, 236481, 254339, 302182, 189372, 298106, 15913,
    205502, 193400, 273639, 140719, 38219, 16823, 226959, 177662]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [75778, 20152, 49816, 25465, 35170, 76704, 59168, 36455, 26309, 8553, 142205, 224042, 351,
    25532, 27288, 91172, 35869, 115906, 109777, 39228, 51843, 129787, 75852, 85188, 33435, 76146,
    154655, 70682, 51656, 141188, 74628, 59911, 32720, 108765, 20820, 47421, 45966, 131110, 960,
    82673, 61268, 168701, 224151, 39592, 46206, 213646, 21394, 21551, 224237, 192794, 29210,
    122094, 248310, 8863, 71192, 116219, 1052, 26058, 21369, 145640, 71088, 1548, 20862, 219314,
    185825, 60903, 259296, 268536, 77192, 54278, 158511, 54495, 124257, 222432, 96455, 54913,
    249386, 101804, 239491, 40953, 246133, 193701, 183770, 121814, 146529, 86775, 147706, 22933,
    81279, 254339, 297977, 325236, 87918, 189372, 226169, 205502, 6823, 38058, 113584, 277854,
    273639, 140719, 249372, 228658, 314452, 17368, 327386, 256322, 247420, 48254, 315645]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [81874, 74552, 154541, 138005, 86, 35170, 20188, 25465, 211151, 76704, 35869, 27367, 25532, 351,
    8768, 192644, 115906, 207696, 71001, 8553, 77026, 91173, 51843, 51980, 145500, 39249, 74628,
    131111, 21394, 29499, 151968, 39228, 211173, 26056, 102670, 47435, 102040, 288993, 40453,
    192794, 52388, 59765, 101747, 144604, 165837, 158183, 123452, 80868, 219721, 169597, 211261,
    144649, 96455, 97186, 96479, 40852, 26947, 40999, 122201, 121814, 141680, 81178, 22933, 11616,
    55653, 174034, 250112, 325236, 254426, 153005, 308612, 193597, 206863, 302182, 298110, 15913,
    307009, 280005, 313831]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [81874, 27, 47166, 49816, 74552, 211151, 138005, 35170, 20188, 25465, 27367, 192644, 115906,
    59168, 207698, 36455, 76146, 91172, 51843, 51656, 39228, 39249, 211173, 74628, 35891, 131110,
    70908, 45966, 21394, 185825, 40453, 61268, 151968, 29210, 193495, 245982, 26056, 48501, 25684,
    71088, 102040, 60903, 92558, 54278, 96455, 97186, 54913, 249386, 46399, 179155, 40999, 122201,
    121814, 93779, 208234, 316810, 183795, 139571, 254339, 106218, 250136, 325236, 254426, 200542,
    87918, 194697, 226169, 15913, 307009, 308189, 272845, 313831]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [36308, 69875, 35119, 25307, 28292, 32662, 198468, 35142, 25801, 82197, 31665, 25474, 20246,
    31692, 59108, 115906, 118951, 109812, 198487, 185596, 236043, 206320, 115824, 351, 28436,
    192683, 104143, 59192, 70050, 405, 102335, 59532, 244401, 217049, 198604, 49516, 59362,
    280074, 136059, 293034, 248225, 76734, 50741, 25808, 70535, 94458, 20798, 171819, 190764,
    121994, 20734, 196910, 33257, 47234, 36205, 145551, 39787, 45957, 189017, 52329, 151095,
    28582, 156844, 33569, 110145, 163233, 9290, 247960, 1407, 171938, 9421, 145520, 35943, 21048,
    75954, 39880, 36534, 91511, 157572, 219287, 21490, 75048, 207998, 71049, 240491, 85564, 21109,
    116326, 217215, 131111, 118609, 59973, 27652, 141262, 1477, 240803, 26095, 175190, 25695,
    71672, 116052, 27588, 84846, 151126, 25940, 102604, 123107, 76087, 47715, 60112, 239406,
    248683, 207088, 260752, 261071, 166541, 46077, 189340, 166694, 230903, 212133, 230731, 219332,
    175265, 53401, 197064, 155207, 61026, 222387, 135954, 206058, 138263, 165515, 260671, 186001,
    29024, 61510, 122376, 46316, 119015, 169022, 10573, 212591, 55800, 47381, 166565, 151287,
    185743, 217158, 205873, 192786, 93102, 198436, 72583, 245109, 110643, 95737, 83049, 11760,
    50969, 61043, 168962, 136252, 29259, 188309, 219370, 28993, 261504, 29581, 146888, 129344,
    116268, 169005, 180929, 22460, 53624, 192807, 45910, 171904, 30239, 109451, 123987, 86327,
    122559, 214431, 213573, 138583, 138597, 158046, 30367, 55936, 13866, 63201, 72781, 229394,
    248329, 27907, 46456, 139053, 179191, 63554, 94721, 190778, 194399, 103061, 93827, 188425,
    135385, 52673, 23015, 261583, 119860, 129839, 188297, 2184, 71348, 37227, 235008, 2324,
    212575, 22440, 179078, 208175, 216402, 208184, 122572, 30279, 304471, 251909, 169573, 54798,
    232220, 32044, 167226, 277945, 116585, 240147, 168482, 185896, 124689, 182173, 12205, 107834,
    103303, 62298, 204908, 256993, 40891, 236982, 63488, 283237, 22806, 158718, 104196, 131773,
    81165, 138844, 80035, 249608, 152605, 188374, 93779, 96782, 307570, 83313, 108060, 263237,
    41515, 26262, 78246, 87130, 224988, 14019, 232540, 146605, 29401, 49650, 49126, 146667, 54220,
    208668, 2170, 75336, 234935, 71942, 11859, 11345, 61605, 13087, 212604, 63107, 180994, 237106,
    214348, 217318, 117137, 63360, 207332, 51172, 48163, 40828, 50264, 62520, 81064, 111675,
    158423, 272354, 175682, 147630, 117387, 111172, 47680, 63951, 33950, 35728, 72257, 147273,
    76339, 26985, 188525, 105398, 61838, 146642, 252538, 233292, 278310, 323832, 206252, 329466,
    73551, 88283, 125654, 226002, 281851, 318929, 220209, 198208, 37951, 226125, 229806, 222511,
    314075, 120867, 233405, 196621, 209452, 122730, 133365, 174305, 324776, 278426, 278438,
    278458, 117538, 6293, 31147, 326413, 195075, 51516, 180827, 187087, 157138, 274972, 38037,
    288683, 148851, 81567, 311108, 209752, 242955, 128584, 277829, 130173, 170661, 316987, 128605,
    273639, 265844, 31188, 67423, 160947, 278553, 187300, 267402, 289452, 123294, 170782, 283297,
    217763, 281036, 288866, 183865, 189479, 304756, 271124, 228638, 184705, 277020, 290017,
    278597, 278613, 220725, 38184, 211550, 82710, 114097, 215483, 238763, 44005, 277094, 238774,
    229975, 278693, 184976, 278726, 67959, 187508, 278741, 195792, 306121, 265168, 149632, 300966,
    90030, 198382, 303252, 312685, 155936, 234152, 36079, 262660, 202061, 174550, 202091, 90137,
    264873, 255676, 46767, 295674, 44729, 174583, 251312, 278799, 68434, 210309, 44768, 301634,
    197424, 301462, 267682]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [316708, 278815, 256818, 253078, 287006, 138122, 8077, 278831, 141141, 101231, 253333, 281261,
    162011, 165082, 171339, 197863, 278869, 326580, 102505, 278880, 210488, 252596, 58321, 115213,
    58336, 171420, 165131, 278938, 162247, 241523, 127471, 222867, 165231, 318383, 99283, 324028,
    101358, 215935, 213290, 326605, 38531, 329551, 127606, 309790, 322321, 234562, 213462, 227636,
    221425, 323403, 279056, 183421, 45419, 270902, 178673, 108496, 293887, 279081, 74439, 166459,
    74455, 69635, 271706, 253234, 45501, 82733, 293965, 211034, 100072, 329559, 256600, 234817,
    58860, 19984, 319986, 211130, 206963, 150780, 35825]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [240037, 74552, 8140, 20121, 47096, 49, 69955, 20188, 115810, 25344, 69989, 32693, 20310,
    277657, 45706, 28427, 70216, 219203, 70346, 185657, 70256, 70147, 198538, 8367, 28455, 470,
    188996, 32389, 32313, 95149, 28851, 154514, 120419, 25446, 8491, 28706, 188285, 79237, 27453,
    118543, 60434, 157509, 223818, 85291, 20486, 25368, 118527, 20500, 121703, 35892, 276355,
    116773, 31937, 33336, 141206, 91173, 93406, 91477, 241240, 110169, 9579, 218535, 236056,
    163284, 261500, 79669, 138215, 28683, 110060, 145686, 120645, 60265, 20537, 145150, 154781,
    70887, 52710, 1463, 92488, 92707, 50139, 198660, 271240, 9224, 9318, 76833, 212089, 48464,
    9179, 85451, 283455, 131215, 30064, 122413, 240991, 263735, 146157, 258770, 36902, 70766,
    157557, 33234, 52597, 91313, 59752, 110384, 145553, 131003, 29183, 77913, 151995, 135942,
    129117, 36781, 216388, 71342, 72642, 228386, 144199, 30139, 48815, 10617, 120529, 11271,
    155265, 62024, 33759, 168858, 96411, 307458, 214330, 158072, 232157, 232490, 4276, 219511,
    156705, 173529, 169447, 311393, 236997, 104886, 138830, 77344, 55577, 175827, 22115, 12943,
    102897, 77811, 21120, 102414, 107495, 52492, 70716, 26355, 80868, 33352, 190591, 246089,
    175427, 151546, 137805, 166668, 33723, 157854, 249281, 53656, 166704, 23216, 152213, 104683,
    75427, 22514, 111385, 100780, 163408, 138920, 11395, 204772, 137003, 54727, 112152, 191332,
    80674, 237096, 234969, 23449, 167209, 313490, 208501, 163875, 101803, 287106, 30440, 122455,
    237758, 147591, 168181, 117301, 77668, 72890, 23573, 279306, 63435, 23603, 4354, 111724,
    283550, 259326, 96692, 97539, 112469, 62826, 249940, 86694, 175810, 12709, 154421, 41078,
    87096, 219532, 72305, 51065, 55560, 101026, 231353, 81178, 139056, 232584, 105469, 55624,
    3014, 208408, 87404, 46517, 83967, 22139, 56130, 279612, 84272, 254669, 56290, 285450, 312223,
    287854, 280981, 212709, 278490, 295806, 262194, 179714, 164701, 292777, 43893, 304014, 78641,
    310814, 252685, 170740, 31221, 215354, 268562, 238670, 95556, 321293, 167036, 281420, 252309,
    195494, 279812, 130195, 73913, 262489, 238817, 177730, 264816, 195848, 31335, 279897, 179894,
    74090, 277967, 114896, 266043, 68593, 8042, 161947, 68867, 183217, 212857, 294816, 312717,
    304877, 239064, 173375, 127579, 297449, 279018, 128853, 234593, 178435, 183351, 108491,
    107107, 19543, 301557, 263078, 256935, 293900, 293909]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [204284, 51440, 58959, 76681, 116, 51156, 154027, 51623, 92380, 141188, 49823, 27264, 8163,
    123713, 70378, 69932, 51712, 8660, 35223, 8183, 51634, 211151, 103117, 80401, 25564, 109945,
    28889, 70027, 25536, 91129, 31740, 46206, 191159, 110269, 33323, 59965, 53026, 146878, 259572,
    41066, 230854, 150787, 48510, 47355, 207718, 82427, 131008, 26393, 110445, 71270, 37204,
    285102, 53077, 151580, 276309, 72696, 191445, 212618, 13182, 86551, 263802, 248723, 55133,
    152336, 87045, 152517, 175753, 172638, 194731, 197266, 177171, 233805, 95009, 251293, 127157,
    243647, 300439, 273707, 19591]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 49436, 116, 8183, 141188, 51623, 51156, 115792, 8163, 51838, 32765, 8841, 35525, 104157,
    217475, 51634, 51712, 136211, 277747, 212067, 109945, 8373, 80401, 109871, 206992, 69932,
    70027, 20671, 48462, 46206, 76029, 112171, 21671, 71057, 102670, 237028, 32794, 75074, 1362,
    102739, 110269, 70603, 110445, 154089, 75280, 146162, 13178, 87229, 86551, 112669, 287539,
    96889, 11616, 259166, 177171, 16013, 316265, 281002, 143572, 126477, 56928, 233805, 95009,
    212762, 68465, 279449, 322204]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [204284, 115792, 35565, 35525, 58959, 51156, 76681, 316, 69946, 59125, 253517, 8327, 8373,
    25564, 35223, 70430, 8319, 135296, 8660, 70282, 70378, 103117, 70027, 80401, 39338, 26393,
    110269, 25536, 32794, 212524, 59965, 85923, 276309, 206559, 245077, 71057, 48510, 144180,
    207718, 76029, 21265, 1627, 39725, 154089, 26173, 86178, 206992, 71270, 157782, 285102,
    204743, 53065, 54554, 100549, 181954, 11386, 166740, 137946, 91613, 112171, 182118, 183704,
    212618, 13178, 96455, 12088, 86551, 34290, 119900, 26872, 152517, 172638, 260649, 136012,
    255031, 229933, 308002, 210768, 273707, 178662, 69522]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [8081]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 74552, 69955, 20188, 8319, 141188, 115792, 8183, 35525, 32693, 192646, 8367, 8373, 20389,
    219203, 32748, 28455, 8415, 70147, 8863, 118543, 8491, 32765, 135296, 109871, 211151, 223818,
    463, 74592, 20486, 60401, 188996, 157509, 20671, 109945, 52445, 118270, 218543, 277747, 76029,
    163284, 9818, 207698, 212067, 241240, 60094, 26429, 91173, 144180, 9579, 276700, 20537,
    145150, 212089, 31951, 283455, 100344, 91313, 154091, 206992, 30064, 76132, 26365, 151074,
    248243, 53352, 246089, 172264, 79894, 218556, 146157, 21208, 21671, 9224, 157557, 76833,
    71057, 102414, 91307, 52710, 142677, 52597, 93361, 137821, 32794, 75074, 77913, 80868, 146817,
    305206, 240991, 47658, 50858, 39941, 258770, 146162, 228386, 129416, 144199, 204743, 112171,
    116569, 142290, 34194, 54943, 63187, 163875, 241743, 154408, 249940, 55560, 101026, 175827,
    185208, 11616, 47286, 59765, 31798, 102670, 70801, 1549, 52492, 70716, 118247, 39804, 1362,
    145686, 158172, 146069, 172224, 122314, 175427, 116416, 219431, 301006, 137090, 30139, 48815,
    110840, 172351, 199485, 22514, 71988, 23343, 163422, 191444, 131618, 53712, 191334, 116552,
    214330, 266657, 211261, 167211, 180958, 230847, 144649, 214442, 158020, 313490, 158076, 12123,
    232157, 263790, 101803, 72890, 23575, 37620, 4276, 235000, 236622, 111762, 219511, 40984,
    259326, 169447, 236997, 223461, 40362, 203447, 86749, 138830, 77728, 48696, 132012, 219532,
    111974, 95381, 112669, 83878, 32431, 22918, 81178, 105469, 213391, 208408, 209319, 66159,
    306009, 233348, 186680, 266310, 295255, 236889, 279644, 122736, 43044, 186853, 267244, 309563,
    291073, 15913, 117582, 233561, 280981, 212709, 155569, 16013, 292752, 264443, 317231, 278490,
    140431, 316265, 292777, 277340, 238582, 303986, 266370, 316420, 252685, 56928, 260032, 215354,
    84493, 281420, 285613, 95009, 80327, 215471, 182894, 16823, 279812, 130195, 259174, 309668,
    195549, 46670, 212019, 279897, 215706, 114896, 44806, 260982, 68501, 31379, 117877, 68593,
    161947]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [49436, 8163, 25424, 116, 25344, 82747, 115810, 277657, 25368, 32389, 51634, 32313, 8841, 70346,
    28427, 470, 130985, 147, 45706, 69989, 51623, 20308, 79669, 95149, 51838, 118556, 136211,
    110169, 70603, 69932, 39223, 25446, 26027, 138215, 217475, 33336, 70887, 1463, 91477, 102739,
    236056, 60265, 2025, 248279, 29239, 173960, 87229, 22115, 154781, 48462, 207300, 35892, 59752,
    110384, 237028, 198660, 120645, 80436, 110269, 36781, 71342, 76265, 168465, 111385, 100780,
    96411, 13178, 37459, 287106, 279518, 30442, 232488, 172593, 77344, 87404, 259166, 83967,
    37851, 84272, 265216, 172979, 242939, 276943, 275117, 126477, 31221, 268562, 95556, 252309,
    212243, 73913, 262489]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [8081]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [8081]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [8081]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [8081]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [8081]
private theorem eq55 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [8081]
private theorem eq56 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,-1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,3,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,1,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,3,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,1,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,-1,2) (1,1,0) R09.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done0 : Certified 17 29 dirs17 dirs29 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 29 dirs17 dirs29 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo3.R09.PosZ
