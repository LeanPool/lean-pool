/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R09Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R09.PosZ
/-- Packed bitset 0 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask0 : Nat := sunMask% [
  "fff33fffffff9f1131bf3f379ff9999f11f9df557fffffff9f11119ff111ff555d9ffff59f19919f1f37ff",
  "ffff9f199fdf5fdf9f11139f5193ff11b19f7191ff5f579f511fffffffbff5f9bf9d99ffffffff1f51ffff",
  "11ffffffff555g17/d5ff5519bf3f15bff591bf3f35ffffffbf9d91ff75d7bf1513bffd99bf1fb1bf5591f",
  "fffffbfdd9g13/dff9f9ffffff9fff199ff9199ff959dfff5fffffff9ffd599ff91ffffd1d9ff99d9ff99f",
  "ffff5dffffff9fff99ffffff9ff91b9fff19bffbb99ff999dfff5dfff91bffffff9ff133dff55d9ff9f9ff",
  "ff119ff9119fff51g12/9ff1119ff311fff719fff99d9ff193bfff37ffffff9ff991dff5f79ff113ffffff",
  "9ffbb9bff3bbffffff9ff113g12/9ff11b9fff339fff1f9ff153fff153g12/9ff1139ff117fff51b9fff17",
  "9ff1939fff17ffffffdff993dff5d7bff3f39ff1139ff1b39fff93dfff57dffd5fffffffbffdf99f99f99f",
  "f9fdbf9ffb9ff9f9bffbfbg12/9f99f99ff9f9ff9df99fb9fd9f99f9bf9ffdffffffdfdffddfddff9f99ff",
  "9fd9f9ffffff9fd9f9dffffd9fd9fbfffffffff931ff9551ffb133ff9f91fff551ff9151g14/9111fff1f1",
  "ff951fffb99ffff199ff9ff5ffffffff9f91fff7f7ff9313ffd9b9ff91b1ffd191ffff77fff333ffffff9f",
  "f937ffffff9f3f379f1f17dff5579f1157df555fffffff9f9117fff19fff55ff9f35179f319fdf5f57ffff",
  "ffdf5fd7dff5d79f119f9f5917bf11b7ff5197df5f579f5157ffffff9ffff59f9fff9f5ff19fdff99ffff5",
  "bf1ff1g12/9f1ff9ffffffff1ff9ff3ff5bf3ff39f1ff5ffffffbf1ff1df5ff7bf3ff3bffff39ffff19f5f",
  "f1ffffff9f5ff3g12/bffbbbbfbbffbfbfbfbffbbbbfbbfbg12/bfbbbbbffbbbffbfbfbfbbbfffffffbfff",
  "bg19/bfbbbbbffbbbbfbbbbbffbbbffffffbffbbbg12/9f13119f13319f1f199fff1f9f1f51dff75ffffff",
  "fbf1331bff311ff9ff99f33f5bfb3b3df5f55ffffff9fff91dfdfdfff13139f5311ffffffffd7dfff7f779",
  "f53f3ffffff9ff1319f11f39f5139bf1f119ff9119f1151dff57g13/bff155ffffff9f31ff9f51b19f1f1f",
  "ffffffbf3ffbdfdddf9f11f39fd1119f11b19f5391df5f579ff91fffffff9ff1f1df11f19f11f19f1ff19f",
  "f1f1ffffffdf5dffffffff9f19f1bff1f1ff35f99f3ff59f5ffd9f3ff5ffffff9f19f1ff7ff7bf11fb9ff1",
  "f19f15f39f7ff1dffff5dfd5f7fffffffff9ffff39f1ff7df5ffbffdfff9f1ff39f1g23/1ff3df9ff39f5f",
  "f3bf3ff7ff5fffffffff9f1ff7df7ff3fffff7df5ff39f1ff79f1fffffffffdf3g14/9191fff3f3ffdfd5f",
  "ff555ff5d55ff555fffffffff1f11fff111ffffffff3115fff3f3ff1f15ffffffff5fddg14/5111ff11b1f",
  "fffffff5f55fff9dbffffffdff5f5ff11f1df91f1df5ff3fff3f3ff1ff1df55ffffffffdf11f1dff1f5ff5",
  "5f9df31f5ffffffff1fffffffffdf19f1dff5f7df13f7ffffffdf11f1ffffffffdffddf55f7ffffff9ff1b",
  "f9f11119f99b99f1f139ff111ff1151df557fffffff9f15199ff111ffffff9fb99f9f1191bf1f15g12/df5",
  "5d79f111f9f5135ffffff9f5191dfff55df5557ffffff9ff1319f91119fbf319f9f11bfff119fd3f1dfdf5",
  "fffffff9f91199fff11ff9d199fb115df91b19f9f15ffffff9f9997fff7f7dfd5579ff1119f91b19fd191d",
  "fdf559fd193ffffff9ff9f9dff5559f91319f5f11ffffff9f1155df575fffffffbf3f339ff111ff773bfff",
  "fff9f11939f1f17ffffff9f9991ffffff9f11539f51119f91b5ffffffdfdfdd9f5113ffffff9ff3b19f331",
  "1df777dbfbfb3dff7d5bf33ffdf775g13/bff33fff3719ff3317ffffff9f3f15ffffff9f3f99df77d79ff3",
  "139ffb9b9f33ff9f73d1df7f559f7313g150/9ff13f9f111f9f357fff3f3fdff1ffffd9dg13/9f111f9ff1",
  "1fff9d9fff319f9f999f9f9f1fffffffbf199fdf55df9f191fffffff9f91bfffffffff5f5f9f511fffffff",
  "dffd37df15b5ff3735ff1f3fdff515df1555df555fffffffdf151ddff515ffffffdf35f5df9d9fff3f37ff",
  "ffffdf1d95fffdffdf1517fff555df1fbfdf5f97df5f55dfdd9fffffff9ff1319f3113bf333bff1f11bff3",
  "339f11d1df555fffffff9f13119ff111fff59f9f311f9f51919f5ff5ffffffdf1991df5dd7df1193bff7bb",
  "ff11f19f5191df5f55g12/dffffd9f9999ff99bbbf9f999ff99d9ff9d9dfdddg13/9ff999ff9f99ffb99d9",
  "f999fbfbfbfffffffdf999fffffff9ffbbbbff999bffbbb9fd9f9dfdfdd9fd99bffffff9ff1319f191fff1",
  "1399f1f159ff115bf1551df5f5fffffff9f11119ff111ff373b9ff11d9f11919f1f1fffffff9f1991df55d",
  "fbf33339f51179f11b19f51fddfff55df5513fffffffff1319ff11f9ff5319fff119ff3119ff151g18/9ff",
  "111fff5199ff1359fff91dfff55ffffff9ffbb1dffddf9ff11b9ff111ffffff9ff191dffff59ffffbfffff",
  "f9fff319f7191df333f9f3f159ff111ffffffdf755fffffff9f31119ff11ffff5f9ffffff9f3191dfbf15f",
  "fffffbf3995ff75d79f31179f7f519f71b19f7191df7f559f7193ffffff9ff1359f99bdff71359f1f979ff",
  "1159f99dddf555fffffffbf333fdff5d5ff151f9ff99d9ff1959fff15ffffffdf5dd5df5dd7df11579f519",
  "79f11b59f5f95dfdf55bffbg152/"]

/-- Packed bitset 1 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask1 : Nat := sunMask% [
  "bff33fffffff9f1131bf3f339ff9999f11f1df555fffffff9f11119ff111ff555d9ffff59f11919f1f37ff",
  "ffff9f199fdf5fdf9f11139f5113ff11b19f5191ff5f579f511fffffffbff5f1bf9d99ffffffff1f11bfff",
  "11ffffffff555g17/55ff1519bf3f15bff591bf1f35ffffffbf1d91ff55d7bf1513bffd99bf15b1bf5591f",
  "fffffbfdd9g13/9ff9f9ffffff9fff199ff9199ff959dffd5fffffff9ff9199ff91ffffd199ff99d9ff99f",
  "dfff5dffffff9fff99ffffff9ff91b9fff199ff9b99ff999dfff5dfff91bffffff9ff133dff5559ff9b9ff",
  "ff119ff1119fff51g12/9ff1119ff111fff519fff99d9ff193bfff37ffffff9ff991dff5f79ff113ffffff",
  "9ff9b9bff3b3ffffff9ff113g12/9ff1139fff339fff1f9ff113fff153g12/9ff1139ff113fff51b9fff17",
  "9ff1939fff17ffffff9ff993dff5d79ff1f39ff1139ff1b39fff93dfff57dff55fffffff9ff9f99f99f99f",
  "f9f99f9ffb9ff9f9bffbfbg12/9f99f99ff9f9ff9df99fb9fd9f99f99f9ffdffffffdfddfddfddff9f99ff",
  "9fd9f9ffffff9fd9f9dffffd9fd9fbfffffffff131ff9111ff9133ff9f11fff111ff9151g14/9111fff1f1",
  "ff951fffb99ffff191ff9ff5ffffffff9f91fff7f7ff9113ffd9b9ff91b1ffd191ffff77fff333ffffff9f",
  "f137ffffff9f1f379f1f17dff5579f1157df555fffffff9f1117fff117ff55ff9f31179f119fdf5f57ffff",
  "ffdf5fd7dff5d79f11179f51179f11b7ff5197df5f579f5117ffffff9ffff19f1fff9f1ff19f9ff99ffff1",
  "9f1ff1g12/9f1ff1ffffffff1ff9ff3ff5bf3ff39f1ff5ffffff9f1ff1df5ff7bf3ff3bf7ff39ffff19f5f",
  "f1ffffff9f5ff3g12/bffbbbbfbbffbfbfbfbffbbbbfbbfbg12/bfbbbbbffbbbffbfbbbfbbbfffffffbfbf",
  "bg19/bfbbbbbffbbbbfbbbbbffbbbffffffbffbbbg12/9f13119f13319f1f119fff1f9f1f51dff75ffffff",
  "f9f13119ff311ff9ff99f33f5bf33b3df5f55ffffff9ffb91dfdfdfff13139f5311ffffffff57dfff7f779",
  "f53f3ffffff9ff1319f11f39f11319f1f119ff1119f1151df555g13/9ff111ffffff9f31ff9f11b19f1f1f",
  "ffffffbf3fb3dfdddf9f11f39f51119f11b19f5191df5f579ff11fffffff9ff1f19f11f19f11f19f1ff19f",
  "f1f1ffffffdf55ffffffff9f11f19ff1f1ff15f99f3ff59f1ff19f1ff5ffffff9f19f1ff7ff79f11f39ff1",
  "f19f11f39f5ff1df5ff5df55f7fffffffff9ffff39f1ff7df5ffbff9fff9f1ff39f1g23/1ff3df9ff39f5f",
  "f3bf3ff7ff5fffffffff9f1ff7df7ff3fffff7df5ff39f1ff79f1ffffffff79f3g14/1111fff1f3ff5f55f",
  "ff555ff5555ff555fffffffff1f11fff111ffffffff3115fff3b3ff1f15ffffffff5dd5g14/5111ff11b1f",
  "fffffff5f55fff99bffffffdff5f5df11f1df11f1df1ff3fff3f3ff1ff1df55ffffffffdf11f1dff1f1ff1",
  "5f9df31f5ffffffdf1fffffffffdf19f1dff5f7df11f3ffffffdf11f1ffffffffdffddf51f3ffffff9ff13",
  "f9f11119f99b99f1f139ff111ff1151df555fffffff9f11119ff111ffffff9fb99f9f11919f1f15g12/df5",
  "5d79f111f9f5131ffffff9f5191dfff55df5557ffffff9ff1319f91119f9f319f9f119fff119f91f1dfdf5",
  "fffffff9f91119fff11ff95199fb1159f91b19f9f15ffffff9f9993fff7f7dfd5579ff1119f91b19fd191d",
  "fdf559fd113ffffff9ff9b9dff5559f11319f1f11ffffff9f1151df555fffffffbf3f339ff111ff373bfff",
  "fff9f11939f1f17ffffff9f1991ffffff9f11139f51119f11b1ffffffdfdfdd9f5113ffffff9ff3319f331",
  "1df7775bf3f33dff755bf33ffdf775g13/bff33fff3719ff3317ffffff9f3f15ffffff9f3b91df77d79ff3",
  "139ffb9b9f33ff9f7391df7f559f7313g150/9ff13f9f111f9f113fff3f3f9ff1ffff99dg13/9f111f9ff1",
  "1fff9d9fff311f9f999f9f1f1fffffff9f199fdf55df9f111fffffff9f11bfffffffff5f5f9f511fffffff",
  "dff537df1515df1535ff1f1fdff515df1555df555fffffffdf1515dff515ffffffdf35f5df9d9fff3f37ff",
  "ffffdf1d95fffdffdf1517fff515df1fbfdf5f97df5f55dfdd9fffffff9ff1319f1113bf3333ff1f11bff3",
  "339f1151df555fffffff9f11119ff111fff51f9f311f9f11919f1ff5ffffff9f1991df55d79f1113bff333",
  "ff11f19f5191df5f55g12/dffffd9f9999ff99bb9f9f999ff9999ff9d9dfdddg13/9ff999ff9d99ffb99d9",
  "f999fbfbfbfffffff9f999fffffff9ff9bb9ff999bfbbbb9fd9f9dfdfdd9fd99bffffff9ff1319f111fff1",
  "1319f1f119ff1119f1151df5f5fffffff9f11119ff111ff373b9ff1159f11919f1f1fffffff9f1991df55d",
  "7bf33339f51139f11b19f51f1dfff559f5113fffffffff1319ff11f9ff1319fff119ff1119ff151g18/9ff",
  "111fff5199ff1159fff919fff15ffffff9ff9b1dffddf9ff1139ff111ffffff9ff191dffff59ffffbfffff",
  "f9fff319f31119f313f9f3f119ff111ffffffdf755fffffff9f31119ff11ffff5f9ffffff9f31919f3f15f",
  "fffff9f3991df75d79f31139f7f119f31b19f7191df7f559f7113ffffff9ff1359f999dff11359f1f179ff",
  "1159f99dddf555fffffffbf333fdff555ff151f9fb99d9ff1959fff15ffffffdf5dd5df55d79f11179f511",
  "79f11b59f5f95df5f55bffbg152/"]

/-- Packed bitset 2 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask2 : Nat := sunMask% [
  "g24/bg49/bfffbfbfffffffffbg59/bfffddg27/ddg17/dffffdfdbfbffdfffdfdbg26/dg10/bff9fffddg",
  "25/dg17/9ffffffffbg20/dffffffffdff9ffbfffff9g14/9g17/dffffffffbff9ffdffdffffffffdg158/",
  "dfffdfffffffdfffdfdfffdfffffdg28/dffdfffdffffddg13/dfffffdffddg19/dfffdfffffffdffdffff",
  "ffffbffffb9ffffdg11/bdg29/dg10/dffffffffbff9bfbfffffffffdffffddfffffdfffffdffff9ffffff",
  "dfffffdffffdg15/bffffffdg17/dffffdg28/bdffffbbdffffddfffbg25/dffff9fffff9g26/bffbfffff",
  "fffbg20/bg34/bfffffbbg218/bfffffbg11/bg34/bg18/bg34/bg89/dfffffdffbg26/dg17/dg52/dg16/",
  "dg18/ddg17/dg21/ddffffdfffffdfffffffdg171/bg29/bg31/bg27/bfbg20/bbfbg92/bg11/bg14/dg20",
  "/bg14/dg30/dg20/dg14/dffffdg36/dffdffdg14/dg17/dg174/dg35/dffffdffffffdg34/ddfffffdg22",
  "/dffffffffbffbffdfffdg22/bffffffdg67/dg17/dg332/bfffffddg23/dffffdg35/dg17/bg59/dg101/",
  "dg158/9ffffdfffffbffffdfffffdfffffdffffddg17/ddffbff9ffffffffbbffbfbfffffffffdffbg17/9",
  "d9fffffb9g10/ddg158/bffdfffffbffffbffffff9ffffffffdg20/dffffffffdffdffbfdfffff9dg11/bf",
  "fbfbdffdffdfffffdff9f9g12/dffffdg18/bfffddg10/dfbfffdg11/dg22/df9fffffffffbd9g12/bffbf",
  "dfffffffffdg13/dbffddg52/dg35/bfdg33/dfffff9ffffb9g13/dg156/"]

/-- Packed bitset 3 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask3 : Nat := sunMask% [
  "g24/bg53/bg11/bg63/dg28/ddg22/dffffbffffffdffbg26/dg10/bg51/bffffffffbg20/dffffffffdff",
  "9ffbfffffbg14/dg35/dffffffffdg176/dfffdfffffdg28/dffffffdffffddg13/dffffffffdg32/dffdg",
  "32/dg29/dg35/dg35/dg20/bffffffdg17/dffffdg28/bdffffbbdffffddfffbg30/9fffff9g26/bg11/bg",
  "55/bfffffbg225/bg11/bg53/bg133/bg114/dg59/dg11/dg179/bg29/bg59/bg22/bbg94/bg11/bg102/d",
  "g77/dg17/dg215/dg41/ddfffffdg22/dffffffffbg458/bfffffddg23/dffffdg35/dg17/bg59/dg101/d",
  "g186/dffffddg17/dg15/bbffbfbfffffffffdg20/9dfffffffbg11/dg158/bg20/bg44/bg98/bg50/bg14",
  "/bffbg26/bg56/dg71/dfffff9ffffbbg170/"]

/-- Packed bitset 4 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask4 : Nat := sunMask% [
  "g24/bg55/bfffffffffbg63/ddg28/dg27/bffdffffffbg40/dg322/dg13/dfffdfffffdg35/dfffffdg13",
  "/dg29/dfffdfffffffdg11/bffffbfffffdg12/dg29/dg23/bg11/dffffdg12/dffff9g12/dffffdg22/dg",
  "17/dg33/bfffffbfdfffffdfffbg25/dg37/bg11/bg55/bg231/bg11/bg34/bg18/bg34/bg98/bg26/dg16",
  "7/dg171/bg29/bg59/bfbg21/bfbg92/bg11/bg14/dg35/dg370/dg35/dfffffdg31/bfffffffffdg1144/",
  "bffffffffbg11/9g41/dffbfffffffddg17/dg11/dffffdg12/dffffdg36/bg50/bfbg12/bffbg161/bfff",
  "ffbg13/dg156/"]

/-- Packed bitset 5 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask5 : Nat := sunMask% [
  "g24/bg49/bfffbfbfffffffffbg63/dg55/bfbfffffffffbg45/dg331/dfffdfffffdg31/dfffdfffffdg1",
  "9/dg23/dfffdfffffffdg35/dg29/dg35/dg29/dfffffdg20/bg58/bg17/bg363/bg11/bg53/bg133/bg13",
  "3/dg41/dg220/bg59/bg118/bg11/bg373/dg35/dg47/dg37/bffbg29/bg92/dg332/bffffffdg23/dg58/",
  "bg336/dg11/dg23/dg15/bbffbfbg30/bffffffffbg170/bg20/9g41/dffbffffffffdg14/bffdg14/bg56",
  "/bg50/bg14/bffbg26/bg92/bg41/bffffbbg170/"]

/-- Packed bitset 6 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask6 : Nat := sunMask% [
  "g74/bfffffbfffffffffbg63/ddg28/dg17/dfffffffffbffdffffffbg40/9ffffdg317/dg23/dg35/dfff",
  "ffdg23/dg23/dg24/bfffffdg42/dg22/9bfbfffffffffdfffffdg11/dffff9ffffffdfffffdffffdg74/b",
  "fffffbg11/bg63/bffbffffffffbg20/bg34/bfffffbbg224/bg65/bg133/bg133/ddg40/dg18/dg171/bg",
  "29/bg59/bfbg20/bbfbg92/bg11/bg35/bg459/bfffffffffdg1144/bg50/dg11/dffbfdfffff9dg14/bfb",
  "dg11/dffbf9g12/dffffdg22/ddg28/dg34/bd9g12/bffbg25/dbfffdg88/bfdg39/bffffbbg13/dg156/"]

/-- Packed bitset 7 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask7 : Nat := sunMask% [
  "g14/bbbbg36/bg22/bffbfbfffffffbfbg18/bbbfffbffbfffbbfffffffffbbg13/bfbd99g27/ddg17/dff",
  "ffddffffffdfffdffbfffbdffffffbfbd99g15/d9ffffffbfffd99fffffffffd9g304/99g22/9dg23/9fff",
  "fd9fffff9ffffddbffffdg10/99fffffdg16/bfbffff9g19/bffffb9ffff9bg41/9g22/9fffffdffffffdf",
  "fffddg11/dffff9ffffff9ffff9dffffdg16/bffffddg22/ddg27/bddfffffbffffddfffbg11/bf9g16/db",
  "ffffdg29/bbfffffffbfbfbg16/9dg23/dffffdg12/bg23/dfffffffdfff9ffff9fffffd9fdffffffffbdg",
  "157/bfffbg43/bfffbfffffffbfffbfffffffbfffbg29/bfffffffbfffbg11/bg21/bfbbg17/ddg17/bfff",
  "9bffffff9fffffffffbbdfffddffffff9fff99g36/dg69/dg41/dg10/dfdfffffdg15/ddg303/bffbfffff",
  "bg16/ddffffdg17/dbfffffffffbfdfffffbffbf9dg10/ddg15/b9ffffbf9g11/dffffdg43/dffdg14/dg4",
  "1/dg20/dg176/dffdg54/dfdfffdffffdffdfffdfffffffdffddg13/dffdg14/dfffffdffdffffffffbg10",
  "/dbfbg39/bfffbfffffbg17/bg29/bdg35/bg76/bg11/bbg17/bg11/bg10/bg304/dfdg21/dddfffddg30/",
  "dg22/ddg15/dddg10/dffffffdfffddg301/dffddg22/ddfdfffdg13/dfffdfffffffdfffddfffddddfffd",
  "g28/dfffffdfddffdfffffffddffddg10/bbfdff99fbfffbg16/9ddg18/9fff9ffffddf9ffbbfffff9ddff",
  "fdfffffff9fffbddfffdfffffffdff99dfffffffffd9ddffffdg12/bffffbbff999g42/bg20/d9fffff9df",
  "fffffbff99dffffdg18/dfffd99g24/9fb9bdfffbbg16/dfdg26/bfff9ffbbdfffdbd9fffbdg12/dg11/df",
  "f9bffff9ff9ffffddffffdfffbg152/"]

/-- Packed bitset 8 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask8 : Nat := sunMask% [
  "g15/bbg63/bfbfffffffbg20/bbffffbg32/bfbf9dg28/dg17/dg12/dffffffbfffbg42/9g315/b9g22/bd",
  "g29/bfffff9fffffdfffffdg10/bffffffdg16/bfbffff9g19/bffffb9ffffdg42/dg35/dffffdg12/dfff",
  "f9ffffffbffffddffffdg16/bfffffdg51/bfffffffbfffffdfffbg31/bg43/bg281/bg63/bfffffffbfff",
  "bg41/bg36/bg41/bg17/bg17/9g560/bfbg12/dg23/dg11/dg370/dg11/dg61/bg11/bg574/dg22/dfffff",
  "dg30/dg23/dg35/dg306/dg59/dg11/dg40/dg11/ddg15/bfdffbffbfffbg16/bg32/bffbffffffbddg11/",
  "bfffffdg11/dfffbdg12/dffffdg18/bfffbg65/bfffffbfffffffbffbg59/bbffffbg46/bffffffbbdfff",
  "fbdg33/bbffffbg13/dg156/"]

/-- Packed bitset 9 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask9 : Nat := sunMask% [
  "g77/bffffbfffffffbg21/bbffffffbfffbg11/bg13/bfbf9g29/dg17/dg12/dffffffbg11/bffff9g16/b",
  "g11/99g10/bg304/b9g22/bdg29/bfffff9fffffdfffffdg10/bffffffdg43/bffffbbg47/bg40/dg17/9f",
  "fffffbffff9g22/bfffffdg23/dg27/bfffffffbfffffdg35/bg35/bg71/bg47/bg169/bg47/bg23/bg123",
  "/dbffffffbfffffffffbbdfffdfffffff9ffff9g36/dg477/dg24/bfffffffffbfdfffffbffbfbg28/bbff",
  "ffff9g382/dg11/dg61/bg609/dfffffdg30/dg52/dg313/dfffdg23/dfffffdg29/dfffffffdfffdg36/d",
  "g12/dg15/bffffbg59/bffffffbg18/dg17/dg10/bdg18/bffffbbffbbg43/bg21/bfffffbfffffffbffbg",
  "58/bbbg51/bfffffffbdffffbdg33/bbg175/"]

/-- Packed bitset 10 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask10 : Nat := sunMask% [
  "g14/bfbg63/bfffffffffbg21/bg37/bfbf99g28/dg17/dg12/dffffffbg45/d9g10/dg305/dg23/dg35/d",
  "fffffdfffffdg17/dg23/dg24/b9ffff9g42/dg22/dg12/dfffffdg11/dffff9ffffffdffffddffffdg16/",
  "bfffffdg51/bg13/dg35/bg34/bffffffffbfbg18/bg260/bg59/bg11/bg81/bg41/9fffffff9fffffffff",
  "bfdfffdfffffffbg41/dg69/dg60/dg320/bg25/dfffffdg28/bg10/bg30/b9ffffbg13/dffffdg439/bg1",
  "1/bg45/bfffffbg47/bg36/bg89/bg17/bg352/dfffffdg95/dg301/dg59/dffffdg47/dg12/dg14/bbfdf",
  "fbbg43/dfffbfffffffdffbffffffbfdg11/bfffffdg11/dffbfdg12/dffffdg12/bffffbbfffd9g64/9ff",
  "fffdfffffffbffbg25/dffff99g26/bbbffffbbg52/bfdfffffdg34/bffffbfffffffdfffffdg156/"]

/-- Packed bitset 11 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask11 : Nat := sunMask% [
  "g14/bfbg73/bfbg19/bbffffffbfffbbg24/bfbf99g46/dg12/dffffffbg11/bfbf9g17/bg11/99g315/b9",
  "g22/bdg23/bfffffbfffff9fffffdfffffdg10/b9fffffdg18/bg24/bffffbbffff9g83/dg17/bg11/dg22",
  "/bfffffdg23/dg27/bfffffffbfffffdg15/bf9g17/bg34/bbfffffffbfbfbg16/bg24/dg17/bg23/dffff",
  "fffdg15/9g169/bg59/bg11/bg79/bfbg41/bfffffffbfffffffffbg13/bfffbbg491/bg22/ddffffdg28/",
  "bfdffffffffbg30/bbffffff9g378/dfffdfffffffdfffdfffffffdfffdg13/dg23/dg69/bfffffbg84/bg",
  "88/bbg17/bg11/bg340/dfffffdg53/dg29/dg313/dg59/dg11/dg40/ddg11/dg17/dffbg59/bffffffffd",
  "g11/dffffddg11/dffffdg11/dg18/bffffbbfff99g64/9fffffdfffffffbffb9dg23/dffff99g24/bfbbb",
  "dfffbbg18/dg26/bfffdffbbdfffffddg17/dg11/dfffbfffffff9g167/"]

/-- Packed bitset 12 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask12 : Nat := sunMask% [
  "ffff3fffffffbfff3fffff3fffffffffbg15/bfffffffff7fffff7fffffffffbfbfffbfffffffffbg11/bf",
  "bf3g13/bfffbg11/7fffffffbffffbffff99g10/5g15/7g19/dfff7ffbbf3f7dffff9bbg21/dfffff5ffff",
  "fffff7fb9bfffdg11/dg155/3fffff5g11/dg11/dg17/9g11/3fffffdfffff9g29/5g29/7g17/dfdfff7ff",
  "fff7g11/dg23/7fffff7fdfffdfffffdg19/dfffdg19/dfffdfdfffffdfff5g18/9g41/bdg10/dg11/9bfb",
  "fffffffffdfffffdfffff9fbg15/dg10/dg16/3bffff7fffbf3fffffbfffffffffbffbg16/bfffffffffbf",
  "7fffbffffffffdffbg14/bg10/7g23/7g13/bfffbfffffffbf3f3fffffbfffffffff3g15/bfffffffffbff",
  "fffffff3f7fff3fbg25/bfffbfff7g13/bfffff7g25/dffffddg29/dg19/7ffdff7g23/7g20/ddg13/7g21",
  "/bfbg17/bg15/bg13/bg15/bg23/bfbg47/7f1ddfff3ddg13/7fffffff7fffffffbfffbfffff1dffffff9f",
  "bffdffbfbfdg11/bfffffdfffdfffbf1fff7ffdg14/7f7fdf7g13/7bff7ffbfffff9g22/7g17/ddfffffff",
  "f3fffff7fbfffbg11/7fffffffdfffbffffffff9ff3ff9ffffdfff7f7g51/7fffffffffbg13/3fffbfbfff",
  "ffffffbg11/bfffffff7fffffbg11/3fffbg31/7ffbg20/bffbg26/3ffbffffffff3g20/bff7g17/3ffbg3",
  "4/bg21/7fffff7f7g27/3f7fffffffffbg11/7g17/7fffff3fbg11/7g311/7fffff7fffff7g35/7fffff7f",
  "ffff7g35/7g23/7g13/bffffbffffdfdfff7dg40/bfffff3bg36/9fff5ffffff9g12/dffffddg15/bbffff",
  "ffff7f7fffffbg17/7g17/3fffffffff3f7g24/bff7fffffff3ffffffbff7g13/7g167/9f9fbf7g17/dg13",
  "/dfffdfffff1fffbg13/bfffbfffffffffbfffffdfffffbfff3fffffffffbfbg11/7fffff5g11/7g11/7g3",
  "5/dg83/dg161/ddg10/dg11/dg23/ddfffffdg47/dg22/dg24/9g30/dffffbdffffbfffffbdffffdg18/df",
  "fffbdg23/dg10/ddg15/3fffff1g23/dg19/dfff1fffff7fdfff7dffff9ddg11/bfffffdfffffdfff9g24/",
  "dg12/bffffbffff99ffff7fffff3g15/7fffffffffbfffbbg11/9ffffffff3f99g12/bf7fffffffffbg10/",
  "9ff7fb9bfff9fffff7fff7g13/3fffffffff7f7dffff9fffffffffbfdfff7f5g11/bfffffdg12/dfffffdg",
  "14/7g11/bf5fff7fffff3fbfffff9fffff7dg156/"]

/-- Packed bitset 13 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask13 : Nat := sunMask% [
  "g74/bfffffbg21/bfbg49/dg47/dfffffffbfffffffffdg23/dfffffdg17/dg341/dg41/dg19/dfffdg19/",
  "dfffdfffffffdg65/dg23/bfbg15/dfffffdfbg15/dg85/bg17/bg363/bg65/bg23/bg145/bg119/bg23/b",
  "g245/bg11/bg149/bg35/bg459/bg101/9g23/dg317/bfbg19/dg23/dfffbg17/bg15/dg19/bg337/dg11/",
  "dg23/dg239/dg23/dg19/dfffdg17/dfdg17/dfffffdfffdg111/bg27/bg17/bg127/bg11/bg171/"]

/-- Packed bitset 14 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask14 : Nat := sunMask% [
  "ffffbg11/bfffffbg51/bfbfffbfffffffffbg13/bfbg13/bfffbg29/b9g46/dfffffffbfbffdffffffbg2",
  "1/dfffffdg12/9ffffdg11/dg329/dg31/dfffdfffffdg19/dfffdg19/dfffdfffffffdfffdg18/9g42/dg",
  "10/dg11/9bfbfffffffffdfffffdfffff9fbg15/dg10/dg16/bg57/bfffffbg375/bg65/bg23/bg57/bg41",
  "/bfffffffffbfffffffbg27/bfbg95/dg21/bg19/dg12/dffbffdg322/bg57/bg11/bg35/bg459/bg101/9",
  "g23/dg21/bbg16/bg35/bfffffffffbg26/bg10/bffffffbg454/dg162/dg10/dg11/dg23/dffffffdg47/",
  "dg22/dg155/bfffffbg43/dfff9fffffffdffffdffff9ddg11/bfffffdfffffdfff9g37/bffffbffffb9g1",
  "0/bg42/9g10/99g12/bg11/bg16/dbfff9g90/dg32/bg11/bfffffffbffffffdg156/"]

/-- Packed bitset 15 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask15 : Nat := sunMask% [
  "g12/bfffffffff7g25/bfffffffff7g43/bfff7g13/bg23/bffffbg59/bbg10/bg41/bg172/7fffff7g11/",
  "dg11/dg29/7g11/dg29/5g49/dg21/dg41/dg19/dfffdg23/dfdfffffdfff5g18/dg42/dg10/dg11/9bg17",
  "/dfffffdg17/dg10/dg16/7fffff7g53/7g12/dg52/7g175/dg29/dg85/7g21/bg35/bg243/7bg34/7g72/",
  "bg14/7g167/7g26/bg26/7ffbffffffff7g23/7g83/7f7g75/7g13/7g457/dg89/9g10/dg12/dffffdg26/",
  "7g25/7g17/7g11/7g27/7g14/bg16/7g169/9g21/dg23/5g43/bg27/7fffff5g317/dg11/dg23/ddfffffd",
  "g47/dg22/dg155/7fffff7g43/dfff5g11/7g25/dfffffdfffdg195/7g23/7g71/7fffff7g14/dg156/"]

/-- Packed bitset 16 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask16 : Nat := sunMask% [
  "g12/bfffbfffff3g25/bfffffffff7fffff7g11/bg13/bg11/bfff3g13/bfffbg19/bffffbffffbg55/bg1",
  "1/bg39/bbg172/3fffff7g11/dg11/dg29/3g11/bg29/5g29/7g19/dg21/dg41/dg19/dfffdg19/dfffdff",
  "fffffdfff5g18/dg42/dg10/dg11/9bg11/dfffffdfffffdg17/dg27/bbffff7g11/bg12/bg28/7g30/bg3",
  "4/7g313/bg35/bg29/bg75/bfffffbg23/7g17/3g17/bg29/3fff7g37/7bg11/dg22/7g17/dg54/9g10/df",
  "ff7g53/7fffffffffbg17/bg31/7g17/7g181/bg27/7f7g29/7g21/7g23/7fbg11/7g450/bffffffdffffd",
  "g40/bffffffbg36/9fff5ffffffdg34/bfffffffff7fffffffbg17/7g17/3g36/bff7fffffffbffffffbg1",
  "6/7g437/dg173/dg11/dg23/ddfffffdg47/dg22/dg155/3fffff3g43/dfff1fffff7fffff7fffff9dg12/",
  "bfffffdfffffdfffdg37/bffffbg16/bg25/bg16/bg10/9bg12/bf7g25/bbbfffffffff7g27/7ffdg20/7g",
  "38/dg14/7g17/7fffff7g171/"]

/-- Packed bitset 17 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask17 : Nat := sunMask% [
  "g12/bfbfbg13/bffffbg30/bfffffffbfbfffbfffffffffbfffbg11/bfffffbbfffffbbfffbbg18/bffff9",
  "bf9f99g46/dfffdffdbffffdffffdfbfbfffffffffbfff9fffffdfbf9f9fffff99bfdfb9ffdf99g10/dg15",
  "1/9fffbbdfffddg18/9fffd9g18/dfffffffffb9ffffddffffbfbg17/dfffffbfffbfffffffdffff9g30/9",
  "fff9bg22/dbg18/dfff9fffffbb9fffdfffff9fdfffdg11/bfdfffdfbg11/9fffbb9fff9bg23/99ffff9g4",
  "2/dg10/dfffffdfffffdbg11/dfffffdfffffdg10/bffffffdffffdffffffdg15/bbff9fdg23/dbg26/9fb",
  "fffffdfffffdg15/9f9bffffffffbfffffdfbg11/bbg18/dfffbfffffffbfbfbg13/bg27/9g11/dfffbf9g",
  "15/dfdfffffdf9fff9fdfdf9fff9fbfffdf9fffffffdfffdg157/bfffffbg17/bg35/bg11/bg23/bg11/bg",
  "37/bfbfffffbg13/bg27/bfffffffbfffffffffbg13/bfffbfffffffffbfbg42/dff9fffffffbg17/dg23/",
  "dg21/9fdfffffffffbfffffdfffffdfffffdf9dff9fbdffdffdg23/9ffffffffdg23/dg23/bff9fffffdff",
  "dffdbfbfffffffffbffffbg17/9bfdfffbffffbg172/9bg22/dfffdfdg17/9g11/dfffffffff9fdg27/df9",
  "bffbfbbg16/dg295/bg11/bfbg47/bfffbfffffffbfffbfbfffffffffbg58/9g10/bg41/9fffffbbg16/dg",
  "11/bg11/dfffff99ffffbdg24/bfffbbbfbfbbg46/bg31/bfffbbg10/bfffffbbbfbfffbffffbg306/dfff",
  "bfdf9fbfffffbg13/dfffdfdfdfdg13/dfff9fffffffdg13/bfffffffffdf9f9g17/dfdfffbfffffbg11/d",
  "g151/dffffd9fffbbffbg15/9fffd9dfdfdg13/dfff9fff9ff9ffffffff9f9fbfbfffffffffdf9f9g17/99",
  "bfffbf9fdff9ffffffdfffdfffffffdfffbddfffbfff9fbg21/dg15/dfffbfffbfbfdffffdffdfbfff9g23",
  "/bfbfdfdfbfff9fbddfdffdffffffdg15/bd9fff9g43/dfff9fffffffdffffdffff9ddfffdfffffff9fffb",
  "fdfffdf9fff9g17/9dg18/bfffb9bfff99g53/9ffffffffbf9fffffdfffffffbfbf9fffffffbfbffffffff",
  "fbfffb9ffff99g18/9ffffd9f9fbdffffbg13/9fffdddfffdg13/dfffdfffffff9fffddffffddbg13/dfdf",
  "dfdfdfdfdfdfdfdf9fdf9fbdffdffdg162/"]

/-- Packed bitset 18 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask18 : Nat := sunMask% [
  "g16/bg57/bfbfffbfffffffffbg29/bfffbg27/bfb9g46/dfffffffbffffdffffffbg21/dfffffdg12/bff",
  "ffdg11/dg329/dg35/dfffffdg23/dg23/dg24/bfffff9g42/dg22/dbg11/dfffffdfffffdg10/bffffffd",
  "g27/bg57/bg85/bfffffffbfbfbg41/9g11/dfffbfbg23/dfdfffdfdg15/bg11/dg163/bg53/bg11/bg81/",
  "bg41/bg17/bg75/bg49/dg21/bg32/dffbffdg322/bg69/bg35/bg517/bfffffbg41/dffffffdg35/bg52/",
  "bg36/bg17/bg322/bfffbfbfffffbg23/dg17/bg77/dg305/bfffbfbg37/dfffbfffffffdffffdffffbg42",
  "/ddg11/dg15/bfffffbg43/dfff9fffffffdffffdffff9fdg11/bfffffdfffffdfffdg37/bffffbffffbbg",
  "64/9g13/bg33/9g27/bfbdg59/dfffffdg38/bg171/"]

/-- Packed bitset 19 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask19 : Nat := sunMask% [
  "g12/bfffbg13/bg45/bg17/bg17/bbffffffbfffbbg24/bfffbbg78/bfffbg17/bffffffbffffbbg162/bf",
  "ffbfdfffdg43/dfffffffffbfffffdfffffbg19/dg17/dg39/9bg22/dg23/bfffffbfffffdfffffdfffffd",
  "g11/bfffffdg18/bg29/b9ffff9g42/dg22/dg12/dfffffdg16/bffffffdffffdg22/bfffffdg23/dg59/d",
  "g17/bg35/bfffffffbfffbg13/bg27/dg17/bg23/dfffffffdfffbg11/9g11/dg157/bg23/bg35/bg93/bg",
  "13/bg27/bfffffffbfffffffffbg13/bfffbg264/dfffffdg35/dg184/9bg22/dfffffdg71/bffffffbg16",
  "/dg455/bg41/bfffffbg47/bdg35/bffffbbg82/bbg17/bg11/bg340/dfffffdg53/dg41/dg299/bfdfffb",
  "g43/dfffbfffffffdffffdffffbg35/bffffffddffffdffffffdg17/dg51/dfffffffdfffffffffdfffffd",
  "fffffffdfffffdfffdg23/ddg18/bffffbffffddg64/9fffffdfffffffbfff9g24/dffffd9g24/9fffbdff",
  "ffbg18/dg30/dffffdfffffdg18/dg11/dfffbfdg173/"]

/-- Packed bitset 20 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask20 : Nat := sunMask% [
  "g12/bfffbg59/bg13/bg15/bg13/bfffbg19/bffffbffffbbg54/bg11/bg23/bfffbfffffffbfffbbg168/",
  "9fffbbfffffdg22/dbg18/dfffffffffbfffffddffffbfbg23/bg16/9g58/dg35/dfffffdg23/dg23/dg24",
  "/dfffff9g42/dg22/dbg17/dfffffdg45/bbg29/bg56/dffbg48/dfffbg53/9g11/dfffff9g15/dfffffff",
  "df9fff9g17/bg175/bg53/bg11/bg23/bg11/bg39/bfffffbg41/bg17/bg29/bg42/dg52/dg21/dg23/dff",
  "ffffffdffdfbdffdg135/bfffffbg177/bg27/dg79/bg462/9g10/bg41/bfffffbbg40/dffffff9ffffbg2",
  "9/bbg52/bg36/bg10/bffffffbg322/bfffdfbfffffbg21/dfdg17/bg59/bg17/dg295/dffffdffffbg27/",
  "dg15/dfffbfffffbfdffffdffffbfffdg25/bg11/bfffdfffffffffdg16/dffffbg43/dfff9fffffffdfff",
  "fdffff9ddg11/bfffffdfffffdfffdg37/bffffbffffbbg53/bg10/9g13/bg23/bfffbbg29/dg34/dg17/d",
  "g12/dfffffdg20/dfffffdfdg11/bfffdg165/"]

/-- Packed bitset 21 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask21 : Nat := sunMask% [
  "g12/bfffbg13/bffffbg30/bg39/bffffffbfffffbbfffbbg18/bfffffbfffbbg54/bg23/bg11/bg10/bff",
  "ffbbffffbbg162/9fffbfdg27/dg19/dfffffffffbfffffdg31/bfffbg71/dg35/dfffffdg23/dg48/d9ff",
  "ff9g42/dg16/dfffffdg18/dfffffdg49/dg135/dfffbfffffffbfffbg13/bg27/9g11/dfffffdg23/df9f",
  "ff9fdfffffffdfffffffbg317/bfffffbg41/bg47/bg42/dffdfffffffbg17/dg23/dg21/dg23/dfffffff",
  "fdffffbdffdg35/dg50/bfffffdffdffdg35/bffdg181/bbg26/dg19/bg59/bbg402/bg58/9g10/bg41/9f",
  "ffffbbg40/dffffff9ffffbg25/bffffbbfffbbg46/bg31/bffffbg10/bffffffbffffffbg311/dfffbfdf",
  "dg25/dfdfdfdg49/dg23/dfffbfffffbg307/dffffddfffbg27/dg15/dfffbg15/dfffffdg25/bffffffff",
  "fdfbdffdffdg23/d9g47/dfffdfffffffdffffdg18/9fffffdfffffdfffdg17/ddg18/bfffbbg59/bg10/d",
  "g41/bbfffffbg28/bfffffbg101/bg169/"]

/-- Packed bitset 22 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask22 : Nat := sunMask% [
  "ffffff999f99999fb9b99fff9f9f99bfbf99ffffff99ff99ffffff999f9fffffff9fffd9999ff99f9f9999",
  "9f9d999fbd999fd9ffff99f99fbbd99fbb99df99ffffff99bf9b999ff9affefaaaaeababaeaabbbffbbfbf",
  "afafaefafeeefeaafeafffffffaeafaeeeeeeebfffbbebfefabefeaabbbfbbbbbfbbbbbffbfffffaaafeaa",
  "eabfaaaafeabaaaeafaabeaaafaeaeffffffc8f9f8fff9f888fffafff9f8ecfdfdffffff8cf9fffffffff8",
  "fffe8af9f88ff9f888f9f898f9f8fffff899f9f999f9f9fffff8ccfdfceafbfa88f9f8aafbffccf9fae8f9",
  "f888f88fcceccfc9a9af88afff8fb88ffffffffceccg13/8aafffeaaeaf8ff88f8ff8ff98a88faaeaaffff",
  "fff99b9dfffaf8f88a9afcefddf89ef9g13/88a88ff8f888f8c888fdcaa8facff9ffddccffe898fffffffa",
  "feaafffffff8cf8effcc88fff988f9c8fafecdccf8f8cff9d999f9d9d9ffcff8fefaaaf8f98afffffffeee",
  "effffffff8c88888f8c899f99989f8f899fff98ff888a8f8a9fefefe8ff898ffffff88ff8aa8f888bff88f",
  "88f8f8dcfcfd8afc8899ff9999f9d9ffff8888f8a8ccfdcc88f888aafaaff8f88b88f89caafaaa8888c9cd",
  "ccecffffffffdcccececfcfcffee99f99bfffffffbbffb8888888ff8a88888f8ffffff88cac89b99d999d9",
  "dfff8f888c88a8c8998888f888aaaaafa89a8a88888888f9888898889fb9b9babffbcfdcdca8b888ffffff",
  "88ff98ffffff889f8a8898889ff99b8899faffffff889c88999fd99999dfff9f988898a8f8d988f8f88caf",
  "baaf889a8a889888g144/aaf88caac898eb88a8aa8ff8af9c88aaa888fecfceaff888ffffffab8f8abb888",
  "caff8f8aa88f8bac889aa8888bb9999fb99f9ff8fc8ae89a8ea99f8fac888aaaaffaa988faa998c98f89ca",
  "8a88889a8a899bff98fbf88a8e888fcecfe98f888ffffff88af8a88a8f88ffa8988f8fad8f8888aa88899b",
  "999g10/aaa8a8b8ffffff99f999ffffff88b8ca88a8f8aafaeaaaaaafabaaaaaabffaafbaaaaafaaafeeee",
  "eaafaaafffffffaefaag12/aaaafabaaaabeeeeefbbbfbbbbfbfbffeffeaaaaaafbbbbbaaeafaaaaaefaab",
  "afbbabaaafffffff8a888f999bbf8cff8ff9888ffa8f8fccccef8f888fffffffaafaaf88ff8fff988f88ff",
  "8f9a888f9b999f99999f99fd9fffffff898a8f9998ff9f888fafaaff8988af888fag144/c8f898ccdc98eb",
  "aabaffffffefb898e8e898ffccdefcff98ffffffc88f9bc888fbcff8f8eb8ff8dd8f99c88898fbfbbfd999",
  "d9ffefdcc889b8f89998ffffffeaaabfc9f89bc98898ffffffceefccc9afa888aff88fbf8aa8af88fcefce",
  "8fff88ffffff88afaa88ef999fff9f8faff8baffaa88ef88g18/aaafaae8ff8f99ff99ffffff88bf8a88ef",
  "88g145/8f8cfc888cfd988ffca8fffef98cfe8a9fffcfccff8f8cfffffffc89fffc88fcfcff8cfd999ffdf",
  "88cff888cfd999dfd999dfff8fcfc988ffc899cfc8cfffeaaaefc898cfc888cf99f999ccccec9999b9baaf",
  "faffffffa8a888fccccea8f888ffffff888f8abaaeaa8ff888ffffffbaabaaa88888fbbbbb99dfd9ff8f8f",
  "cccceceabbaa88c88cffffffccdcff99999988fad8898b98899eb8faaffa8ffa98a8bafafddfdf88fa9fff",
  "ffffa98f9affffffaffafaaaaffad99b9f88ca989bfb99999bdfff9f99c8aabaffffff88ca98baafbf88fa",
  "9a8a8a988af8f88af8f88bfff8eafffaaff8f8aaf8ffffffff8af8f8ffffffeafffaffffff8ff8f8aaf8f8",
  "9af8f89bf9ffbbf9ff9bfbfffffff88af8fafafbf8g12/8af8fb8af8fag144/9ff999888fa8abaaaaff8ff",
  "89f9999a8ac89fcccce88f888ffffff8cfffa88f8cffff89888c8f89888888889c899999fffffffff8f888",
  "889e8c899898acf88aaaaff88988af8c88988f88acdccce898faa889ffbafbeaae8a8fafcccee98f88afff",
  "fff888f8a8888aa8ff88a8889fa98c8af88888a99999bb9b9dfff8f8a88fcaafb999b88c88affffff89988",
  "a88898affffffbbfbfbabaafaeafffeafbaeafaeaeafeeeefeafaeaffffffafafeaaaaaeaffffffaaaafab",
  "aafeabbbbfbbbbbfbbbbffbffafeaafaafaeabfeeaaefeabaabefaafaeabaaaeac8fcac889caf899cec9a9",
  "ffc8f9facfefceffcdfee88ffacffffff889fbe88fcac8fffac8adcff9c9cacafbeaeg14/bfaefcbfaccf9",
  "dbf88dcacffffffc89cae889cfc88f8c89999f9898fe8888ff98fb8ccfffffffeeeee88f8c8ffffff889fc",
  "ecccccc8ff8c8888afada89c8888adf99dfd9dddddfff8fcadcccecccddff88e8c8fffffffabafa8888c88",
  "8f888ccecdcc9c8e888cff88fdc88f9f99fffeeeeg12/88cf8a88f88a8ff88988c8f8f8ca88f8d88899d99",
  "999d9f9ffcf88cccfeccad989f9f999aaeaaf88ff8a88c88888f8888888888988ba88fff8afbaaaa8a888f",
  "fffff8ff888ffffffca9f8f888fcf8ff8888f88f8dccccc888888fddddd9999f9ff9fc88888a8cf998888c",
  "8feaaaaaf88f88a88c988f8fff8889f888f8fa88c8ff88f9f88afaf98ffffff88ff8fffffff999f9b88ff9",
  "ccfff88ffffff98ff98ca8fc8999ff9b99fd9ff8f88889ffaf89f8a88cf88aaafaf889f8aaaafaa"]

/-- Packed bitset 23 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask23 : Nat := sunMask% [
  "ffffff999f99999fb9999ff99f9f99bfbf99ffffff99ff99ffffff999f9bffffff9fff99999ff99f9f9999",
  "9f99999f99999fd9ffff99f99fb9d99f9999df99ffffff999f9b999ff9affefaaaaeaaabaeaabbbffbafbf",
  "afafaefafeeefeaafeafffffffaaafaaeeeeeebfffbbaafefabafeaabbbfbbbbbfbbbbbffbfffffaaafeaa",
  "eabfaaaaeeaaaaaeafaabeaaafaeaaffffff88f9f8fff9f888fff8fff9f8ecfdfcffffff88f9fffffffff8",
  "fffa88f9f88ff9f888f9f898f9f8fff9f899f9f999f9f9fffff8ccfdfceafbfa88f9f8aafbff88f9fa88f9",
  "f888f88fcceccf89a8af88afff8fb88ffffffffceccg13/88afffaaaaaf8ff88f8ff8ff98a88faaaaaffff",
  "fff99b9dfffaf8f88a8afccfdcf88ef8g13/88a88ff8f888f8c888f9c8a8f8cff8ffdcccffe888fffffffa",
  "faaafffffff8cf8affc888fff888f8c8f8fcccccf8f88ff9d999f9d9d9ffcff8fafaaaf8d988fffffffeee",
  "effffffff8c88888f88899f99989f8f899fff98ff888a8f888fefefe8ff888ffffff88ff8a88f8888ff88f",
  "88f8f8dcfcfc88f88899ff9999f9d9ffff8888f8a8ccfdcc88f888aafaaff8f88a88f888aafaaa888888cd",
  "ccecffffffffdcccececfcfcffce99f999ffffffbbbffb8888888ff8888888f8ffffff8888889999999999",
  "dfff8f888888a8c8998888f888aaaaaf88988a88888888f8888898889f99b9aabffacfdccca8b888ffffff",
  "88ff88ffffff889f8a8898889ff9998898f8ffffff889888999f999999dfff9f888898a8f89988f8f888af",
  "baaf88988a889888g144/aaf888aa8888ab88a8aa8ff8af9888aaa888fecfceaff888ffffffaa8f8aaa888",
  "8aff8f8aa88f8ba8888aa8888bb9999fb99d9ff8f88aa88a8ea99f8fac888aaaaffaa988faa888888f8888",
  "8a88889a8a899bff98fbf88a8a888fcecfe88f888ffffff88af8a88a8f88ff88888f8f898f88888a88899b",
  "999g10/aa88a8a8ffffff99f999ffffff88b88a88a8f8aafaaaaaaaafabaaaaaaaffaafbaaaaafaaafeeee",
  "eaafaaafffffffaafaag12/aaaafabaaaaaeeeeefbbbfbbbbbbfbffefeeaaaaaafbbbbbaaeafaaaaaafaab",
  "afbaaaaaafffffff88888f999b9f88ff8ff9888ffa8f8fccccef8f888fffffffaafaaf88ff8fff888f88ff",
  "8f88888f99999f99999f99fd9fffffff888a8f8998ff8f888fafaaff8988af888f8g144/c8f898c88898eb",
  "aabaffffffcf9898e8a898ffccdef8ff98ffffffc88f9ac888f8cff8f8c88ff8d88f98c88898fbbbbbd999",
  "d9ffcfdcc888b8f89998ffffffeaaabfc8f89bc88898ffffffccefcc89afa888aff88fbf88a8af88fcefce",
  "8fff88ffffff88af8a88af889fff9f8faff8baffaa88af88g18/aaafaac8bf8f99ff99ffffff88bf8a88af",
  "88g145/8f8cfc888cfc988ffc88fffcf98cfe8a8fffcfccff8f8cfffffffc88fffc88fcfcff8cfd999ffdf",
  "88cff888cfd999dfd999dfff8fcfc888ffc899cfc8cfffeaaaefc898cfc888cf99f999cccccc9999b9aaaf",
  "faffffffa8a888fcccce88f888ffffff888f8aaaaaaa8ff888ffffffbaaaaa888888bbbbbb999fd9ff8f8f",
  "cccceceabbaa88c888ffffffccdcff99999988fa98888a98898ab8faaffa8ffa98a8aaf8fddfdf88fa9fff",
  "ffff888f9affffffaffabaaaaffa999b9f888a9899fb99999bdfff9f99888ab8ffffff88ca98aaafbf88fa",
  "9a888a988af8f88af8f88bfff8aafffa8ff8f8aaf8ffffffff8af8f8ffffffaafffaffffff8ff8f88af8f8",
  "9af8f89bf9ff9bf9ff9bf9fffffff88af8f8faf9f8g12/8af8fb8af8f8g144/9ff999888f88abaaaaff8ff",
  "89f9999a8a888fcccce88f888ffffff88fffa88f88ffff8888888f898888888888899999fffffffff8f888",
  "888a8c8998888cf88aaaaff88988af8888988f88accccce898faa888ffaafbaaaa8a8fafcccce88f88afff",
  "fff888f8a88888a8ff88a8888fa98888f88888a99999b9999dbff8f8a88f8aaf9999b88c88affffff88988",
  "a88888affffffbbfbfbabaafaaafffaafbaeafaaaeafeeeefaafaeaffffffafafeaaaaaeaffffffaaaafab",
  "aafeabbbbfbbbbbfbbbbbfbffafeaafaaeaeabfeaaaefeaaaaaefaabaeaaaaaea88fcac889cac899cac889",
  "ffc8f9facecfceffcdfee88ffacffffff889fae88fcac8fffac889cff989cacafbeaeg14/9facf89faccf9",
  "daf88dcacffffff889cae889cfc88f8c89999f9898fe8888ff88f98c8fffffffeeeee88f8c8ffffff888fc",
  "acccccc8ff8c88888f89888c88888cf999fd9dddddfff8fc8ccccecccddff88c8c8fffffffabafa8888c88",
  "8f888cccccc89c8a888cff88fd888b9f99fffeeeeg12/88cf8a88f8888ff88888c8f8f8c888f8c88899d99",
  "999d9f9ffcf88cccfecc8d988f9f999aaeaaf88ff8a88c88888f8888888888988a888fff8afbaaaa8a888f",
  "fffff8ff888ffffff888f8f888f8f8ff8888f88f8dccccc888888dddddd9999d9ff8f888888a8cf998888c",
  "8f8aaaaaf88f88a888888f8fff8888f888f8fa8888ff88f9f88afaf88ffffff88ff8fffffff999f9b88ff8",
  "88fff88ffffff98ff88888f88999f99999fd9ff8f88888ff8f89f8888cf88aaafaf889f8aaaafaa"]

/-- Packed bitset 24 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask24 : Nat := sunMask% [
  "ffffffdfdfddg23/dg18/9fff9fffffffbffffdffdffdg12/9fdfbdg16/bbdffffb9fdf9bffffffdfffbg2",
  "98/ecfffffffffefeg23/dg13/dffffffffeeffffedg25/dfffdfffffffdfefffdfffdfdfefdg22/9dffff",
  "9dag21/9dg23/8efffd8fffff9afffdfeffffcg10/b9ffffddg17/eag10/eg13/bg10/9g42/bg28/dfffff",
  "fbffffdg12/bffff9ffffffbffff8g21/eefffdcg23/dg28/9c8ffffebffffcg16/9fdffffddfffffffffe",
  "dafffffeffffd9g10/eg11/bbfffbbfbg21/bg25/bffbbg26/bfbffbg12/bffffbfffffbfffbbg169/bfff",
  "feg23/eg18/bg11/bffffeffffffbg29/bg10/efffffeg18/bffbffffba98ffeg18/ag20/bfff9adfaaffb",
  "ffafbfffefedfffdcffffff9ffb99g36/dffafeg10/efffefffffeg19/eeg22/eeg14/eg53/eg24/99ffff",
  "dg17/9fdffdddg21/efffffff9ffffffcffef88fffffffffbd9fffffbffffffffd9bbffffdffff98affffe",
  "ffffdfeg156/dfdefdffeeg17/eddffdg15/dffffbdf8afffffaf9fffffedf9f99g26/ebbbffffd8g12/dg",
  "19/effeffeg44/eg14/eg62/eg153/9dfff99fffffdg17/9g26/df9fdffffbdfffddffdf9fdfffffffdffb",
  "dffffbffffffffdffdffffffffdfdfffffffffdff9ffffffffbfffbffffffcg23/eg18/bfffbbffeg31/bb",
  "g23/ag24/bfffffbfbfbbg54/bffffaffffffffbfbfffffffbfffbbbg13/efbbffffffbfefbag10/beg297",
  "/dffffcffcfffeg17/dddfffddg18/efffffffffedcffddfdg16/dg15/cdedffffffffcfceffeefffffefe",
  "fffffffff99g28/9g20/bfffbbfff9fffffbfbffddffbfdfbfffffffff9b9bg12/bfffbbffffffbfd99bg1",
  "0/bg154/cffdfdcfffffcg17/cffffdg15/dg16/cffdfffdfdffcg36/dfdfffffffffdffcfefffffffffcc",
  "fff99ffffffeg41/cfffcccffffbffffeefeffffceffffffffdfddfffddfffffffffecfdfffffffff8ccg1",
  "8/bfff9fdffdddg42/9fff9fdffbffbffbfffffdffffff99ffffffbffb9dbff9fbg12/dfffd9g32/bfb9g2",
  "1/dfdg18/dfffbfff9fffffffbdfffdfddffffdg12/dff9fbffffffdfddbbdffff9dfdfffffffffdfffbg1",
  "51/"]

/-- Packed bitset 25 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask25 : Nat := sunMask% [
  "g35/dg18/bg19/dffdg12/9fdg19/bbffffffdfffdfffffffdfffbg448/ddg22/9dg23/eeffff8fffff9ef",
  "ffdfeg41/eg24/bg53/bg28/dg11/dg17/9ffffffbffff8g21/eefffdg24/dg28/9dfffffebffffcg16/9f",
  "fffffdg10/edg11/ddg313/bg47/bg23/bg123/daffffffbg11/dffffcg48/dg15/efffeg49/eeg68/eg31",
  "8/eg18/ddg23/bfffffffffafdfffffeff9ffdg26/ebbffffff8g32/eg50/eg236/ddg52/dfdfffffdg19/",
  "dg17/dffdg32/bg53/bg97/bg86/bg14/effbg10/bag10/beg302/dffffffeg23/ddg28/eddffddg35/ded",
  "ffffffffcfcfffeg48/dg40/ddg16/dg29/ddg167/effffdefffffeg17/eg37/effdfffdfdffcg36/dfdff",
  "fffffffdg14/eefff99g48/efffdceffffbfffffffefffffeffffffffdffdfffdg13/dfffffffff8ecg18/",
  "bg53/bffffffffbffbffbg20/bfffffbffbfbg50/bfbg22/dfdg26/9fffffffbdfffdfdfffffdg15/9g10/",
  "ddbffffffdffdg165/"]

/-- Packed bitset 26 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask26 : Nat := sunMask% [
  "g35/dg18/dg35/9g21/bbfffffb9fff9bffffffdg353/dfffffffffeg31/dfffdfffffffdfefffffffdfdf",
  "eg54/bdg23/eeffff8fffff9efffdg42/eg25/bg53/bg28/dffffffbffffdg12/bffffbffffffbffff8g21",
  "/eeg57/bcfffffebffffcg16/9ffffffdg10/edg11/d9g10/eg350/bg23/bg29/bg68/ag20/bffffafffaf",
  "fbffafffffefffffffeg51/eg12/eg29/eeg23/eg14/eg53/eg50/dffffdg29/dffffffdg17/dg14/dffff",
  "fffdfffffeeg177/eg18/ddg18/dffffbffeffffffafdffffffdf9ffdg26/efffffffd9g12/dg359/dfffd",
  "g25/dg17/dffdg36/bg54/bg59/bg134/effbg10/bag11/eg512/dg17/dg29/ddg167/eg11/eg17/eg46/d",
  "ffcg36/dfdfffffffffdg14/eeg11/eg41/eg10/bfffffeg23/dg10/ecg11/9eg198/dg26/bfffffffbdff",
  "fdfdfffffdg26/ddbbfffff9ffdg165/"]

/-- Packed bitset 27 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask27 : Nat := sunMask% [
  "g35/dg18/9g19/dffdg12/9fdg19/bbfffffb9fdf9bffffffdg453/dag22/dg23/afffffafffff9efffffe",
  "ffffcg11/9fffffdg43/bg10/9g42/bg28/dg11/dg12/bffffbg11/cg22/efffdg53/bfefffffbg21/9fdg",
  "15/efag11/9g23/bg103/bg15/bg169/bffffeg23/eg30/bffffeffffffbg29/bg10/efffffeg72/bfffbf",
  "ffffffbg10/efffffeffffffbfffbbg52/efffeg119/eg77/eg14/cg17/9fffffbg11/bg11/bg173/dg22/",
  "ddg35/dfffffeff9fddg26/effffffff8g320/dg65/dfffdfdfdfffffffdg17/dg23/dg22/cg46/bfffeg5",
  "6/eg32/bfbbg59/eg22/bbg14/effbg11/ag11/eg302/dffdg22/ddffffdg30/dffdffdg16/dg17/edffff",
  "ffffcfcfffeg19/bg49/bfffbg15/dfffbg13/9f9bg12/bfffbbffffffbfffbbg168/dfdg65/dfffdfdffc",
  "g36/dfdfffffffffdg15/efffbfffffffeg41/cfffffeg12/effffceg11/dffffdg12/dg10/ccg18/bg53/",
  "bg35/bfffbfbffffbg50/bfbdg23/dg26/bfffffffbdfffffddffffdg12/dg11/dfdfbfdffffddfdffffff",
  "fffdg155/"]

/-- Packed bitset 28 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask28 : Nat := sunMask% [
  "g35/dg18/dfffdfffffffbffffdg18/9ffffdg16/bbdffffbbfff9bffffffdg303/cg11/eg37/dffffffff",
  "fefffffdg25/dfffdfffffffdfefffdfffffffefdg77/efffffafffff9ag10/cg35/eg79/bg28/dffffffb",
  "ffffdg12/bffffbg11/ag22/eg57/bfffffffbg21/9fffffffdfffffffffefffffffefffff9g361/bg53/b",
  "g89/bfffffffafffbffffbg11/eg53/eg10/eg29/eeg92/eg53/dfdg29/9g11/bbg28/bbffffdfffff9bg1",
  "1/eg184/ddffdg15/dg16/9ffffffff9f99g35/9g12/dg85/eg62/eg154/dg57/bg11/dfffff9fdfffffff",
  "dg17/dg13/dfffffffffdg155/bg65/bffffag10/bg27/efbbffffffbfffbag454/9g49/bg19/dfffffdfb",
  "g25/bfffbfffffffbfdf9g201/dg41/dffcg38/dfffffffffdg15/cg11/eg41/cg23/ceg16/dg12/dg10/c",
  "cg224/bfffffffbdfffffdfffffdg26/dfbffffffdffdg165/"]

/-- Packed bitset 29 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask29 : Nat := sunMask% [
  "g54/dfffdfffffffbffffdg18/9ffffdg16/bfffffbb9fff9bffffffdg184/9fffffdffffffdg20/9ffbff",
  "9fffffffdg17/bg27/df9ffffffdffdg12/dg11/eg39/effffffeeffffedffffeg24/dg21/eg24/e8g11/e",
  "fffffffffddeg29/efffefcffff99g10/dg10/dg35/eeg14/eg14/dffffffffbffdffefffeg11/dfffffff",
  "afffefeff9cffff9dg10/dffffffffbg17/bffbefefffdfaffbefeffffffff9ffffffffeffeeg21/dceg13",
  "/bfffbfffffffffbfffefbcfffffcbffffeg14/bf9fffbffddg10/dg11/d9ffffefffffeg325/bg41/bg11",
  "/bg17/bg46/bg19/afbfffbffbbg12/effffffbfbffbefabffaffafbfffefffffffag28/bg21/bafeg10/e",
  "g21/bbaeffffaeg10/bfffffffffeffeg14/eg17/bffffffbg11/bg16/eg30/dg11/bbafffbfeffdddffff",
  "f8g22/99g40/9bfffff9ffff98affffffffd9feg150/eg14/effffffffeffab8efeedcffdfffffffdfffff",
  "ffcfffdbffaffffffefdffefffdfdff9g12/dfffddg17/9g12/dg51/dfffff8cffffffdg15/9fffeffffff",
  "ffag28/afffff8fdfffdbffffffffbffeg153/ecg10/cffffffffefdceg17/dg13/dfffcfffffffffddfff",
  "fdcffffffffdfdg15/dffdffefffcfcfdfffeffeffdfddg12/bg27/efbg11/bfffffffff9g65/dfbg22/eg",
  "20/9fffbbffffffffdfff9fff9g19/bffafaffffffdfdg18/bdg10/abfffffff9fdf9affffffdffaffffff",
  "ffag26/efcaffag13/dg11/ag11/8fffcff9ffcf8g24/9ff9fffffffbg12/dg303/9g28/bg20/bfffffdff",
  "dffbff9ffffdfffdfddffffffffdf9fffbffbffffffffbfffbfffffff9fdd9fffffffff9bg152/effeeg10",
  "/cffffffffdfdffdfffeefffdfffcfffeg33/dcfcg30/efffffcfdffcffffffdfdg13/cg11/eg29/ecg10/",
  "eeg10/ddffffffffcffcg16/dg23/ccg18/effedg19/cfdefcg24/cfffffcffedfefffdfffcffdffcffcff",
  "ffffffdffffffffdffffffdg19/eeg60/9dg10/dfffbffffffd99fffdfdfffdfdg27/9bffffff9ffd9g11/",
  "9g24/efffffffdfffb9g12/8fff8g13/dfffdfffff9cffffff9ffff8g12/bfffdbg16/8b9fffadeg17/"]

/-- Packed bitset 30 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask30 : Nat := sunMask% [
  "g54/dfffdfffffffbffffdg18/9ffffdg16/bffffffbdfffdfffffffdg315/eg39/effffffeeg35/dg21/e",
  "g24/eg12/eg41/efffefdffffb9g21/dg36/eg161/eeg21/dfeg27/bfffffbcfffffebg21/bfffffffdg10",
  "/dg11/ddffffefffffeg367/bg29/bg66/bfbffffffbbg19/bfbffbffbbffbffbfbg76/eg23/efffffeeg2",
  "3/eg14/eg53/eg42/bbffffbfeffdg31/9g40/bbfffffdfffffcefffffffffbfeg165/eg11/bbfffffdcff",
  "dg15/dfffdbfffffffffefdffffffdfdg15/dfffdg18/9g12/dg94/eg53/eg176/dg33/dg13/ddg14/dg17",
  "/dffdffffffffdfdfffffffffdg15/bg29/bg133/bfffbg83/bg12/eg454/bg28/bg20/bg14/bffffdg17/",
  "9ffffffbffffffffbfffbfffffffffdddg166/eg11/eg17/eg49/eg228/dg29/dfffffdfffdfffffdg12/d",
  "g118/dfffbfffffff9dfffdfdg33/dbffffff9ffdg165/"]

/-- Packed bitset 31 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask31 : Nat := sunMask% [
  "g58/dg12/dg23/dg23/bffffdg311/dg11/eg39/efffffffeg35/dg21/eg25/8g11/eg41/efffefdfffff9",
  "g21/dg51/eg45/dfffffffefffefefffcg47/efffffdfefffefeg17/efffeg21/dg15/bfffbfffffffffbf",
  "ffefbfffffffbg19/bfbfffbfffdg23/dg336/bg41/bg11/bg17/bg190/eg29/eg39/eg53/eg53/dg95/dg",
  "153/eg23/eg21/dg12/bg11/dffefffffdg19/dg18/9g70/8dffffffdg15/9g41/efffff8g195/dg33/dg1",
  "3/dfffffdfffffffffdg17/dg11/dfdg11/dg13/bg29/bg11/bg75/dg63/bfffbg65/bg31/eg58/bg11/9g",
  "11/9g24/dg10/bg316/9g49/bg19/dfffffdfffffffffdf9fffbg11/bfffbfffffffdfdfdfffffffff9g19",
  "5/eg71/eg173/efffdg19/cfdg27/cfffffcfffdfefffdfffcfffffcffdffffffffdg97/ddg10/dg11/ddf",
  "ffffdg41/dg48/dffffbg12/8fff8g13/dfffffffffddg11/9g12/bffffbg16/8fdffffdg18/"]

/-- Packed bitset 32 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask32 : Nat := sunMask% [
  "g54/dfffdfffffffbffffdg18/9ffffdg16/bffffffbbfff9bffffffdg303/dg11/eg39/efffffffefffff",
  "dg29/dg21/eg25/9g11/efffffffffdg31/efffefdfffff9g21/dg35/eg69/bfffffffffdfffffdg19/bg1",
  "7/bfffffffffdg29/eg51/bfffffbfffffffbg19/bf9fffbfffdg23/9g336/bg41/bg29/bg190/eg21/bff",
  "effffeeg20/effeg14/eg17/bg35/eg44/affffffffdfdg29/9g41/bfffffdfffff9bffffffffdffeg185/",
  "effdg20/bffaffffffffdffffffffdff9g16/dg18/9g12/dg81/bg12/ag28/bg179/cg21/dg33/dfffcfff",
  "ffffffdfffffdfffffffffdg17/dfffffffffefffdfffffffffdg15/bg51/9g65/dfbg48/bg36/bffffag4",
  "0/bfffffffbfffbag454/9g49/bg19/dfffffdg27/bfffbfffffffbfdf9fffffffffbg157/eg19/dfdffff",
  "fffefffdg41/dffcg38/dg37/eg41/eg24/dg16/dg23/ccg22/dg19/dfdg27/dfffffdfffdfffffdfffdff",
  "fffdffdffffffffdg109/dfffbfffffff9dfffffdfffffdg28/bffffff9g40/efffffffdg35/dfffdfffff",
  "dcg11/cg16/dg23/eg19/"]

/-- Packed bitset 33 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask33 : Nat := sunMask% [
  "g58/dg12/dg23/dg23/bffffdg192/9g12/dg34/dg17/bg29/dg22/dg11/eg39/eg43/dg47/9g11/eg41/e",
  "g11/9g21/dg35/eg15/eg45/dfffffffefffefeg51/efffffffefffefeg17/efffeg37/bfffbfffffffffb",
  "fffefbfffffffbg19/bf9fffbfffdg23/dg336/bg41/bg11/bg17/bg190/eg21/bfffffffbg11/bg27/eg5",
  "3/eg44/bffffffffdg95/dg153/eg23/eg21/dfffffffeffffbffaffffffffdffffffffdg19/ddg17/9g64",
  "/dfffff8dffffffdg15/9g12/bg28/afffff8g195/dg47/dfffffdg11/dg41/dg13/bg29/bg11/bg75/dg5",
  "9/dfffbg23/bffffbffffffffdg41/dfdg455/9g49/bfffffdg13/dfffffdg15/bg11/bfffbfffffffffdf",
  "dfffffffff9g153/efffeg21/dffdffffefffdfffefffeg67/efffffeffffdg34/eg29/edg10/eg11/ddg1",
  "1/dg16/dg23/cdg18/efffdg19/cfdffdg24/cfffffcfffffefffdfffcfffffcffdffffffffdffffffffdf",
  "fffffdg81/ddg10/dg11/ddfffffdg41/dg48/dg17/8fff8g13/dfffffffffddg24/bffffbg16/8fffffeg",
  "19/"]

/-- Packed bitset 34 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask34 : Nat := sunMask% [
  "g12/999fbg13/bffff9g18/99ffdfffffff9ffff9d99fffff9f9bffffffd9ffbd9ddfddffff99f99fbbd9f",
  "ffbbfdf99g18/afffffbaafababafag38/effefefefefbfffbbefffffffffabffffffbbbfbfbffffbfffff",
  "baaffabebffabfbffbbg12/afag147/aeff8fccffcfedffeg37/8effffffffafbfff9fefffffffffag13/d",
  "dffdfffffaf8cffafceffffbdff9g13/befffffefffffaffcafdcfeg17/dag19/affafffefabffff9af9cf",
  "feffdfceg11/bfdffdbffeffafeffeaf8ff8fffffffffefeg13/afffd9ffff9989g16/affff9g18/88ffbf",
  "afffbbffff9fe8fffcfffffdffffff99ff9d9fffdbffffdfaaffbaccffddeafffaeg11/eafffebfffbfecc",
  "fdfefefeg13/edg23/bffffabafafbfffbfeccg15/bbbfdfbfdfdfffafffaf8fafe8ff8fb8ff8g19/eeff8",
  "9ffffff9fbfbg13/affff8g18/caff8fabbfff9fff9bdag20/ddbfffdffffff98affa8faff89faff8eefff",
  "efffffffaafffag144/affffdaffffeebg16/abfffcg18/abffffbfffffbffffcg18/bbfffdfffffdfffff",
  "caefffceafffdfafffeeg11/aafffefffffffabfaafbafag13/bbffeag18/baffafbbafffbffffbfafffef",
  "fffaaffffffbfbfbbg10/aafeeffeg24/baaffafeffeffaafeffbffag14/bffeeg19/eg26/affffffffbbf",
  "bfffffffffeffefaafaefbffbffaeffeffeg10/bbg10/9ff9ffddfbg18/9fddg16/bffbffbbffbffff99fb",
  "dffdffbf99fffffff9ff99fffffbfffffff9ffb9f9ff9ff9ff9bg13/bbg147/effff9cfff9ag18/efffd8f",
  "fdfdg13/cfffbfffffffdffff8fffffeff9f99g10/bfffdfd9ffefdccfcffcffff99g316/cfcecfcfdbag1",
  "5/ebffffffffdg20/bafeg15/8fcfffffffdbbfffdfdfdfffffffcfffffeaffeffbdfffefffefffffffeae",
  "ffffffffbfdffeef9dfbg20/ddg16/8ffaffbafabffffbfffffffffafaafffffffbffbbffffffff8faffcc",
  "feefaffabf9dfbg15/bffbbffffbbbafbag54/bffffafeeffeffbfbfffffffbbffbbbfffffffffbffeafba",
  "ffffffbfefbaffefffffffffbaaffag288/bfffbf8f8faceg17/afffcdffdfdg13/8g16/ccfcffcff9f9df",
  "fffff9fbf9fffffffffbfbf8fafeccfff8dffcf8eeg13/efffbfff9bcdcfce8dbfag13/effffafddg15/bd",
  "ffbfafffab9ffffedccffeffcfag14/dffdfff9f8aadffaaffffffaeefaag12/aeaffag144/efffadcc9fa",
  "fcd9g19/effddg15/ccffbfefffafffffffcedfffff9facg20/bfaeffbfaeffffbfecdfacg12/eebffffff",
  "fff99bfff89afeg38/9ffcfffffffdffffdc9affeffffccffffff99ffddddffdfffafceddfffcffffffb9e",
  "fccg12/afaffebfff99ddffddddg17/bg22/99ff9fbbffbb9fff9bd9ffffffff99g12/bdfff9ffffbdffff",
  "fffbff99ffffd9g12/bbfffbbffffd99bfbd99bfbg13/b9ffddg18/dfffdfbbbfffffff9ddffffdffffddg",
  "10/dd9ddffdffdfdd999fbfdfffddb9dg27/ccffedcfcfeg17/dcg18/ddffdg11/dcg10/dcffffffddfffd",
  "fddfddffcfcdfffffffefffffccfcg13/eeefff"]

/-- Packed bitset 35 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask35 : Nat := sunMask% [
  "g12/bfffbg18/dg18/dfffdfffffff9ffffdg18/dfffbg17/bbfffffbbfff9bg18/bfffffbfbffbg58/bbg",
  "18/bfffbfbffffbffffffbfffbbffffbbffffbbg166/dg49/dg15/dg25/dg11/dfffffdfffffffffdg29/d",
  "bg46/bfffffbfffff9bg10/dg17/dg17/bg25/bffff9fffff9g71/dg11/dg12/bffffbg38/dg51/bfbfbfb",
  "fffbg19/bfbfdfbfffdfffffffbfdfffffffffbfff9g23/9fffffffbfbfbg13/bg27/dg35/dfffffdfffff",
  "ff9fffbfffffbfffff9g169/bg23/bg29/bfffffbg41/bg49/bfbg13/bg27/bfbfffffbffffbg18/bfffbb",
  "g140/bg19/bg45/dg23/dg38/dfffffdg11/9fffffbg11/9g11/bg173/bg22/dfffdfdg30/bffffffff9fd",
  "g27/dfffffffbbg326/bg47/bg17/9fffffffffdg17/dg40/bffffffffdfbg21/dg19/bfffffbg29/bbg14",
  "/dfffffffbg25/bffffbbfbfbbg59/bg18/bfffbbbg16/bffffffbffffbg454/9bg52/bfbfffffbfffffff",
  "dfffffdg27/bfffbbg10/bbg166/bddfffbg27/dg15/dfffbg15/dfffff9ffdg28/bfffffbfffdffdg24/d",
  "fbg49/dg23/ddffffffdffffddfffdg23/ddg18/bfff99dfffddg42/dfffffbg21/ddg12/bffffbg16/b9f",
  "fffd9g26/bfbdffffbg37/dfffdfffbfffffff9dfffffdg18/dg11/dfdfbfdffffdffdg165/"]

/-- Packed bitset 36 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask36 : Nat := sunMask% [
  "g35/dg18/dfffdfffffffbffffdg18/dfffbdg16/bbdffffbbfff9bg306/efffcg11/eg37/cfffffffffef",
  "ffffdg11/eg13/dfffdfffffffcfffffcfffffffffdg35/eg41/afffefefffff9affcfffffdfcg17/dg17/",
  "9fffffffffeg15/eg53/afffffefffffffffdg12/dffffffbfffddg12/affffaefffddeffffaeg47/eg29/",
  "efbfafbfffbg19/bfbfffbfffdfffffffafafffefffafffff8g19/efffag30/eg18/efffefefbg45/afffb",
  "affffabffffag163/ag29/effffeg18/bg16/eg36/affffeeg10/eeg47/bg23/bfffbfffafffbffffbg10/",
  "baffffffbfffbg53/eg29/eeg46/afffffffffbg17/bg17/eg53/dg31/9g23/dbg16/bbffff9fffff9bg16",
  "2/eg29/efffdfffdg15/cg16/9ffffffff9f99g10/bg13/effffefffff9g316/cg35/dg21/bfeg15/bfeff",
  "fffffdfffffffffdfffffffcfffffefffefffdfffeg75/bfffbg31/bg23/bfffdfbg19/bg65/bffffaffff",
  "ffffbfbg27/afbaffffffbfffbaffeg451/9g49/bfffbg15/dfffffdg27/bfffbbffffffbfffbbg162/eff",
  "feg29/efffdg15/dg25/dfecg29/effffffefdffcg34/eg41/cg12/dg10/cdg16/dg12/cg10/ccg22/9g49",
  "/dfff9fffffbg17/99g17/bg16/bbg82/dfffbfffffff9dfffffdffffddg26/dfbffffffdffdg37/eg18/c",
  "g34/dcg10/dcg16/dg21/cfcg19/"]

/-- Packed bitset 37 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask37 : Nat := sunMask% [
  "g12/bd9fbg13/bffff9g19/dffdfffffffbffff9fddfffff9fdffffffffdffbg11/99ff9fbbfdfffbbfff9",
  "bg18/bfffffbfbfbbg54/bffffbg18/bfffbfbffffbfffffbbfffbbffffbbffffbbg162/bfff9g59/bffff",
  "fdg35/bfdfffbfdfffffbfff9g30/bfdg44/bg11/dbfdffffffffdg14/dffdffffffbfffffffdffbg29/dd",
  "ffffbbg42/dfffbg11/dffdfffdg22/dbffffdfbfffbbg90/bfbfbfbg23/bfbfffbfffffffbfffbfbfffff",
  "ffffbg27/9fffffffbfbfbg37/dfff9g35/dfbfffdfffffff9fffbfffffbfffff9g315/bfbbffbfbg13/bf",
  "fffbg22/bfbfbfffbffffbg18/bfbfbg11/bbg44/bfffffffbg75/bg17/bfbfffffbg38/ddg23/dg26/bff",
  "fff9ffdffdg23/bg11/bfdfffffffffbg167/bg28/dfffdfdg17/bg12/bg10/dg11/bg23/bbg326/bg47/b",
  "g17/bg68/bffffffffdg23/dg16/dffffffbffbg14/bg23/9fffffdg11/dg21/bffffbbfbfbbg54/bffffb",
  "g18/bfffbbbg13/bfbbffffffbffffbg306/bfffbfbg23/bfffdfffffdg13/dg27/dfffffff9fff9g19/df",
  "ffbfffff9g19/bfffdbffffffbfbfbg18/bffdg16/dffbfbg12/ddfffffdg25/9fffffbbg10/bbg166/bdf",
  "fffbg27/dg15/ddffbg15/dfffff9g23/bfbfffbfbfffffbfffdffdg24/bffffffdg41/dffdfffffffdfff",
  "fdfdffffffffdfffffff9dffffdfffdfffffdg17/ddg22/99fffffffdg40/ddff9fbffffbfffffffdfffff",
  "fffdg13/bffffbg16/b9ffffd9g18/bfffffbfbfbfffffbg79/bg11/bfbfbg175/"]

/-- Packed bitset 38 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask38 : Nat := sunMask% [
  "g13/dg40/dfffdg12/dddffffffffdfffffffddfffdg11/dffffffddffffffffdg19/eg13/efeg55/eg35/",
  "eeffefefffeg169/efffdg65/dfeg35/cfffffefffffffffdg20/eg12/cfeg38/eg14/deffcffeffdfdg29",
  "/eefcg12/efeg67/ecffffefffffffffdfeefffefffffdg24/eefffeeffffdefffffeg31/efeg13/eg41/e",
  "feg33/efefefefffeg25/eeffddg29/eg18/ceffdfefffffffffdfdeg20/ddg12/cefffcffffddffffdg16",
  "8/dg29/eg59/dfffffdfffffdfffffcfffffdg38/eg47/eg10/efffefffffeg25/eeffeg187/ddg23/dg31",
  "/dg44/dffdfffffdg163/eg34/effdfdg30/efffffeffffdg21/efffcffffeg332/eg47/eg17/eg118/cff",
  "ffffeg41/cffffeeg11/dg92/efffffeg31/efffeg466/dg50/dg16/dfdfffffdg207/efffedg32/dg15/d",
  "dffffffffefffffffeeffffffdffcg28/eeffffffffdfeg32/dffeg38/dffdg12/dfffffeffffddg38/efc",
  "g23/ddfffffffdg40/ddffdg13/ddffffffffddg218/cfeg18/eg34/dcg10/dcg20/dg17/cfeg19/"]

/-- Packed bitset 39 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask39 : Nat := sunMask% [
  "g12/ddg16/bfffbbffffffbfffbfffffffdfffdfffffffbfffddddg16/ddfffdg16/bfd9fffbbfff9fffff",
  "fff9fffbg22/efffffffbfbfffafeffbfeefffbfffbfffffffffbfeg12/bebfffffffffbffffffbfbg15/a",
  "affabeaffabbfffbfeeffeffabffbg35/9g12/9g12/9fffffbfff9bffffdd9fffdg13/dfff9g19/bfffbfd",
  "g23/dffdffffffffdffeg20/eefeg15/effffeffffffffdffffffffdffcg21/effffcefeffefffffdffdg2",
  "0/cff9g11/efffffffffdffdg16/befffffffcffeg11/98ffcfffffdfcg15/dfd9ffcff9ffffaafcg11/ee",
  "feg13/eg41/efffbfffffffaaffcfaeffffbfff9feag10/abffffbfff9g13/aaffafefffcfefffbfefffef",
  "fag10/efffeg11/eg23/eebfffbffffffffbbfffbbbffbafffbbefefffffffffefffffbfbffbbfffffffbf",
  "bfafaffeefffabffffaffffffffbbfffffffffc8ff9g19/efdffcffbffaffffff8ffffcffffff899fdf899",
  "ffcffff9fd89fffffffff9f9ff9bfbfddbfdfdfff9ff9aaffbaffff99fcff9ffffffff89ffag150/abffag",
  "11/efffffffffbff9bbeffafeefeeaffffcffffffabffefbbaffceffff8eaeffdfbefafabfff8ffffb9fff",
  "ff9ffaff9afefa8eafff9feefafeeeffffabg13/bg19/afbffabbffbffeeffffffffeffffffbbbfffafaff",
  "fafffbbeaffffffffbaebbffabfbfbg12/baaefbag20/bffafffffffaffeg11/efffffffffbffafbffbbfe",
  "efefffffbffffffffaeg16/afffffbffebg10/bbfffffbffeffffbbffbfbfffbffffffffeffffebffbg19/",
  "dg12/dffbffffffffdfffffff9g14/ddfffffff9g20/dff9bffdfdffffffffdffbbfdff9ffdff9ffffffff",
  "ddffbg150/ceffdg19/efbfffffefbaffcfffffffdfffffffeaffffcf8ffbfffff8fbfffdffdf99cffffcf",
  "fffbfffdfd9ffeffdcefffcfafff9g13/bfffbg18/dfffeg23/ce8fff8cffffffdfffff8ffff9bfff9fcff",
  "ffdffffaa8ffffeg18/afffafffff8g173/cg21/dffffbbfffffffefffffdffffffffb9ffffb9g10/b9fff",
  "ffffefffdfffffbfffffdfdffffffffbbfffffffcfffdfffffffeffb9g10/9ffbffffffffdg17/bffbg11/",
  "bffffffff88ffffaafffffffbg14/9ffffffbfbfffffffff9fbffceg10/ddfbg19/dcffdfffffffdg11/df",
  "fffbbfffffffffdf9fffdfffffffbg11/bffffafeffffffffdfddfffedfffffffffdffffffffefffafffff",
  "fbfffdffefffffeg442/9fff9fffffffdg11/bfffffffbffbffffffbfffbfffffffbdffff9ddffbbffffbd",
  "d9ffffddg15/bfffffffffbbbfffbbfffffbbfffbffffffffdbffbg35/bfffffag10/eeg25/eg15/bfffff",
  "bfffffbfffffbfffffefeffeffefffffeffeffffffaffffffcfffefffffffdg11/dfdffdffffffffdfffcf",
  "ffecffffffccdffffcfffcffffffeefffffddfeceffffeg19/dfffccfffffecdfeffffffffeg22/ddffeff",
  "fffff9fbffdffffffffefee9fffecfffffff9ffcfffffffbfffd9fbfffffbffc99dg10/dfffdfffbffbdde",
  "ffcfffffffdffcg19/cfffdffffffffdg10/cfdffcffffffffeffeg12/cfffdfcffffeffffddcdcffffdcf",
  "dcffdffcffffffdfdffdffcffdcceffcg13/eeffffcfffefffffff9g24/bffbg16/9dfffffffb9fdff99ff",
  "fffffb9ff9ffdfddfddffbffbfdffddffffffffdffdf99fbbfffff9fdg15/bfffffff8g14/efffffff8fff",
  "ffffafbaffffff8fff8g13/ddfffdefff9cg10/dffbbffeffffffbfdffbff9fb98f9ffaf8ff8ffdcfafeee",
  "ffff89ffaffffff"]

/-- Packed bitset 40 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask40 : Nat := sunMask% [
  "g12/ddg16/bfffbbffffffbfffbfffffffdfffdfffffffbfffddddg16/9dfffdg16/bfd9fffbbfff9fffff",
  "fff9fffbg22/efffffffbfbfffafaffbfeefffbfffbfffffffffbfeg11/bbebfffffffffbffffffbfbg15/",
  "aaffabeaffabbfffbfeeffeffabffbg35/9g12/9g12/9fffffbfff9bffffdd9fffdg13/dfff9g19/bfffbf",
  "dg23/dffdffffffffdffeg20/eefeg15/effffeffffffffdffffffffdffcg21/effffcefeffefffffdffdg",
  "20/cff9g11/efffffffffdffdg16/befffffffcffeg11/98ffcfffffdfcg15/dfd9ffcff9ffffaafcg11/e",
  "efeg13/eg41/afffbfffffffaaffcfaaffffbfff9feag10/abffffbfff9g13/aaffafefffcfafffbfefffe",
  "ffag10/efffeg11/eg23/eebfffbffffffffbbfffbbbffbafffbbefefffffffffefffffbfbffbbfffffffb",
  "fbfafaffeefffabffffaffffffffbbfffffffff88ff9g19/efdffcfbbffaffffff8ffffcffffff899fdf89",
  "9ffcffff9fd89fffffffff9f9ff9bfbfddbfdfdfff9ff9aaffbaffff99fcff9ffffffff89ffag150/abffa",
  "g11/efffffffffbff9bbaffafeefeeaffffcffffffabffefbbaffcaffff8eaaffdfbefafabbff8bfffb9ff",
  "fff9ffaff9afafa8eafff9feefafeeeffffabg10/bffbg19/afbffabbffbffeeffffffffeffffffbbbfffa",
  "fafffafffbbeafffffbffbaabbffabfbfbg12/baaafbag20/bffafffffffaffeg11/efffffffffbffafbff",
  "bbfeefefffffbffffffffaeg16/afffffbffebffffffffbfbbfffffbffeffffbbffbfbfffbffffffffefff",
  "fabffbg19/dg12/dffbffffffffdfffffff9g14/ddfffffff9g20/dff9bffdfdffffffffdffbbfdff9ffdf",
  "f9ffffffffddffbg150/ceffdg19/efbfffffefbaffcfffffffdfffffffeaffffcf8ffbfffff8fbfffdffd",
  "f99cffffcffffbfffdfd9ffeffdcefffcfafff9g13/bfffbg18/dfffeg23/ce8fff8cffffffdfffff8ffff",
  "9bfff9fcffffdffffaa8ffffeg18/afffafffff8g173/cg21/9ffffbbfffffffefffffdffffffffb9ffffb",
  "9g10/b9fffffffefffdfffffbfffffdfdffffffffbbfffffffcfffdfffffffeffb9g10/9ffbffffffffdg1",
  "7/bffbg11/bffffffff88ffffaafffffffbg14/9ffffffbfbfffffffff9fbffceg10/ddfbg19/dcffdffff",
  "fffdg11/9ffffbbfffffffffdf9fffdfffffffbg11/bffffafeffffffffdfddfffedfffffffffdffffffff",
  "efffaffffffbfffdffefffffeg442/9fff9fffffffdg11/bfbfffffbffbffffffbfffbfffffffbdffff9d9",
  "ffbbffffbdd9ffffddg15/bfffffffffbbbfffbbfffffbbfffbffffffffdbffbg35/bfffffag10/eeg25/e",
  "g15/bfffffbfffffbfffffbfffffefeffeffefffffeffeffffffaffffffcfffefffffffdg11/dfdffdffff",
  "ffffdfffcfffecffffffccdffffcfffcffffffeefffffddfeceffffeg19/dfffccfffffecdfeffffffffeg",
  "22/ddffefffffff9fbffdffffffffefee9fffecffffffb9bfcfffffffbfffd9fbfffffbffc999g10/dfffd",
  "fffbffbddeffcfffffffdffcg19/cfffdffffffffdg10/cfdffcffffffffeffeg12/cfffdfcffffeffffdd",
  "cdcffffdcfdcffdffcffffffdfdffdffcffdcceffcg13/eeffffcfffefffffff9g24/bffbg16/9dfffffff",
  "b9fdff99fffffffb9ff9ffdfddfddffbffbfdffddffffffffdffdf99fbbfffff9fdg15/bfffffff8g14/ef",
  "ffffff8fffffffafbaffffff8fff8g13/ddfffdefff9cg10/dffbbffeffffffbfdffbff9fb98f9ffaf8ff8",
  "ffdcfafeeeffff89ffaffffff"]

/-- Packed bitset 41 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask41 : Nat := sunMask% [
  "g54/dfffdfffffffbffffdg18/dffffdg16/bffffffbbfff9g311/dg11/eg53/dg39/eg13/dg23/9g11/ef",
  "ffffffffdg31/eg11/9affcfffffdg31/eag14/eg15/eg53/afffffefffffffffdg19/bfffdg13/afffffe",
  "fffdfefffffeg33/eg45/bfffafffbg19/bfbfffbg11/efefffefffafffffag19/efffbg19/effffefffff",
  "ag18/efffffefbg27/bfbfffbg11/effffeffffbbffffbg192/dg41/dg23/dfffffdg11/dfffffdg28/bg1",
  "9/bfbfffbg23/bfffffffafffbffffbg10/bag26/efbeg34/eg21/bffeg52/eg11/bg15/bg17/eg44/bfff",
  "fffffdg31/9g23/dbg16/bbffff9fffff9g163/eg23/eg10/effdg15/efffffffaffffffffdffffffffdfb",
  "9g16/d9ffffffeffffefffff9g84/efffffffffbg37/efffbg179/cg21/dg35/bg11/dfffffffeffffffff",
  "fbg25/eg87/ag31/bg27/dfbg48/bg36/bffffag41/affffffbg455/bfff9g49/bg11/bfffffffdfffffdg",
  "15/bg11/bfffbfffffffbfffbg163/efffeg19/dfdffdffffffffdg41/dfecg29/effffffefdg37/efffff",
  "ffffbffdg28/eg11/ddg10/cdg16/dg12/cg10/cg19/efffdg19/cfdffcg24/cfffdfefffffffffdfffcff",
  "fffcfdcg12/dffffdg26/eg73/dfffbfffffffbdfffffdffffddg10/ddg14/dfbffffffdg40/efffffffcg",
  "10/eg34/dcg10/dg39/cfeg19/"]

/-- Packed bitset 42 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask42 : Nat := sunMask% [
  "g34/bfffffffbfffbfffffffdg11/bffffdddg16/ddfffdg16/bffdffffffffdffffffff9g183/dg12/dg1",
  "2/bfffffbfffdbfffffdbfffdg13/dg56/dffffffffdffeg39/effffeffffffffdg38/efffffeg54/dg28/",
  "eg14/9fffffffffdg31/effcg12/eg76/effffffffdg23/dg17/eg73/bfffbffffffffbbffffbbfffafffb",
  "g19/bfbfffbg13/eg13/effffffffbbg10/eg22/eg17/eg11/efffffeg12/eg34/eeg623/dg12/dg11/dg5",
  "2/dg17/dfffffdg18/dg177/efffffffffbg11/dfffffffeaffffffaffffffffdfbffffffdfbdg14/dfddf",
  "fffffeefffffefffdg64/dfefff8dffffffdfffffdffffdffffdfdffffdg30/efffafffff8g173/eg77/eg",
  "35/eg29/bg41/bg15/afffffffbg23/bg50/eg22/dg15/df9g23/bg33/dffffffffeg14/dg451/bfff9g49",
  "/bdffffdfffffbfffffdddfffffdg15/bg11/bfffbg179/eg33/dfffcfffeg14/efffdfffffffeffffffdf",
  "edg30/efffffefdfeg35/eg29/edg22/ddfbffffffffcdg16/dfffffffffeg13/cg23/dffffffffdg10/cf",
  "dffdg24/cfffffefffffffffdfffcfffffcfddg14/dffdffffffcceg79/ddffffffffdg14/dffdffdffffd",
  "dfffffffdffddg13/ddffffffffdg25/ag14/efffffff9g17/8fff8g18/dffffddg10/dg32/8ff8fffefef",
  "ffeg15/"]

/-- Packed bitset 43 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask43 : Nat := sunMask% [
  "g12/ddg40/dg16/ddg17/ddfffdg18/ddffffffffdg205/dg12/dg15/ddffffdg13/dfffdg52/dffffffff",
  "dg42/eg13/dg11/dg21/effffcffeffeffffffffdg35/efffffffffdg28/eg14/dcffcfffffdg20/dffeff",
  "dffffeefcg11/eefeg73/efffffffffdfeg36/effffefffffefffffeg33/eg49/efffffefeg38/eefffeff",
  "fffeg20/eg22/effffefffffeg18/efffffeg47/eefffeg209/eg11/dg23/cg17/dfffffdfffffdfffffdf",
  "ffffcfffffdg53/eg32/eg20/eg25/eeffeg187/dg12/dg11/dg70/dfffffdg196/efffffffeffeg24/efe",
  "ffffffffcg10/dddffffdffffffffdffdffeffdcffffcfffffdg316/eg125/eg26/dg41/cffffffeg41/df",
  "fffceg11/dg22/effdfffffffdg11/dg15/dfdg28/eg12/ddg23/efffeg13/eg452/dfffffffdg42/dg16/",
  "dfdfffffdg211/eg33/dfffdg11/ddg16/efffffffdffcg29/cffffffefdfeg31/ddffefffffffdg30/dg1",
  "4/ddg10/ddddg38/cg23/dffffffffdg10/cfdffeg24/cfffffeg10/dcfcfffffcfdcffdffdg11/dffcffd",
  "g19/eeg160/eg14/eg53/dcg10/dg21/dg17/cfeg19/"]

/-- Packed bitset 44 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask44 : Nat := sunMask% [
  "g12/ddg40/dg17/dg17/ddg23/dffffffffdg205/dg29/dg18/dg65/dg23/eefeg15/effffeffffffffdg4",
  "4/effffffffdg74/cg14/dfffffffffdg17/dg16/cg11/eeg76/effffffffdg89/eg23/eg25/eg47/efffe",
  "fffffeg20/eg22/eg17/dg11/cfffffefffffffffdfdg21/dg23/dfffffdg195/efffffeg35/efffffeg47",
  "/eg316/dg12/dg11/dg59/dg213/efffffffeg29/eg35/dg337/eg113/eg87/eg59/dg22/eg10/dg11/dg1",
  "5/dfdg84/eg460/dg42/dg16/dfdg184/effeg29/efffffffdg25/dfffdg18/eg10/effffffddg39/efdfe",
  "g31/dfffefffffffdg17/dg27/dg11/dg41/cg32/dg12/dg27/cg15/dfcfcfffffcg17/dg28/eeg160/eg1",
  "4/eg53/dg11/dg32/cffdfffcfeffeg16/"]

/-- Packed bitset 45 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask45 : Nat := sunMask% [
  "ffffff33ff3333ff3333ff3b33ffb73fffb33fff3f77ff77bffff373ff73f3ff33ffffff77ff77fbfffb33",
  "ff3333ff37ffffff33ff3377fff733ff333bff3f3fffb33fff33ffffff33ff73337f33f37f33337f3ff37f",
  "b3bffffb3f7fff77ffff33fffb737fb3f3ffb333ff73777f77337ff333ff3333ff3fff7f773b7f3b337ffb",
  "337f33fb7f3f7f7fff337f33g12/19dff119ff111f5f19f95f91195f911f5fff7ddf5539fff15f5f11ffdf",
  "751bff115f5f5f395ff3fffffffd5f11ffffff5d5f111d5ff11b5f331dff3f3f7f3339df19ffffff1fff11",
  "19df715fdf55f5df5d11df9115df911fdfffd5df5d15fff1f1df15f3df31fbff9955df5533fff313df1111",
  "df1355df5511df51d9fff9f1dfb119df1fbfff3333ff33ffffff53ff13515fb3515f1ff37fbb515f93515f",
  "93ffffffdfdfdf51fff3515ff3f3ffbb57ff5755ff57515ff3515f13ffffff555f57555f13515ff3515f33",
  "595f1f7f7f3353ff13fffffffdffdd91fff9ffffffd1ff1999fff9ffffff9fff1fd5ff5d91ffffd1ff19ff",
  "fffd93ff19d5ff7db5fff9b7ff3b91ff59ddff5dd5ff5fffffffb1ff399bff1fbfffbb91ff1dffffff33ff",
  "33777f7f337f33337f3b337fb33f7fb3ffffff777f7733fff3737ff3f3ff7333ff33777ff7ffffff777f77",
  "337ff37f7f7fbbffbbbbg10/3b7f3f3fff33337f33ffffff1fff111f5f315f5f579fdf995f5f911f5fd1ff",
  "ffffff5f551ffff1dfdf99ffffff3fff115f5f551f5ff11f5f111f5f155f7f559fff991f5ff31f5f313f7f",
  "3f3f7ff39fdfb9ffffff1fff111f5f31315f1119df99117f91115f911f5f1f555f5511fff1ff5f11fbdfb9",
  "f3ff15fffffff95ff1ffffff117f11ffffff9f5f51115ff111ff31195f1fffff33337ff3ffffff99ff9999",
  "dfbb99df99dddfddd9df9999df99bfdf9fffffff99fff9f9df99ffffbb9bff9bffffff99dff9b9ff9999df",
  "99dfdfdff9df99d9dff999ffbd99df9fbffffb99df99g12/737f37f37f37737f3f737fbf737fb77f7f3f77",
  "7f7777fff7737f37fbffbf73fff77f7f77737ff7737fb7f37f3f7ffff7f37f37737ff7737ff77b7f3f7f7f",
  "37737f37ffffff59ff111b5fb119ff3199df9919ff919fdfdf9f5f1f5d7f5519fff95d5f55fbdf319bff11",
  "5d5f55195ff91fff11395f19fffffffd5f55195ff1195f311b5f1f3f7ff3595ff1ffffff51ff15517f3555",
  "5f5531df1d135f9d5f7ff5bf7fff5f7f5515fff5737f37ffdf3513fff55f5f555d5ff5117f1555ff55757f",
  "55115f5531dfff935f35195f1f3f7fb799df9dffffff7bfff3337f3f337f3333ff7b3f7fb3337fb33fff3f",
  "777f7fb3fff3f37f33ffff333bff33777f77337ff3337f3333ff3b777f7fffffff337ff7ffffbb3f7f3f3f",
  "7f3f337f33ffffff13ff119fdfb9ffffff135f1b777ff71f5f91bf5f1f575f5517fff1535f11fffff913ff",
  "11575f5513fff1737f3b135f11775f55135f1513fff1337f33fb5fffbfffbf935f11ffffff1fff513f7f77",
  "1fdf719fff5f3f7ff31f5fd11f5f5fff7f7f3ffff95f5f51ffff711ffff1ff5f551f5ff1ffffff1f5f515f",
  "df553f7ff31f5ff93f7f731fff5f3f7f735f5f5dffffff13ff11115f3157ff55195f5fffffff1f5ff11fff",
  "1f555f5f11fff1f15f15f3df311bff11555f5599dff9915ff13f7f33555f55ffffff115ff113ff3f195f1f",
  "3f7f371f5f11ffffff33fff3777ff7ffffff337ffb337ff333fffb3ffffff77ff7fffffb777ff7fbfff333",
  "fff3f77fff3f7ff3337ffbbbfffb7f7ff733fff7bbfffbffffff3b7fff3f7ff3bbfffbffffff99ff9955ff",
  "bf1fff11f1ff1f11ff91ffffff1fffff55ff5511fff1d9ff99ffff3133ff5357ff7511fff111ff1111ff31",
  "d5ff5511ff1111fff119ff3f3bff3fbfffbb11ff11ffffff33ff3b3b7f33337f33337f3b737ff3ffffffbf",
  "ff3f777f7737ffff737f33fffff333fff37f7f77337fff3b7f3333ff3b777f77bfffbbbbfffbffffff3b7f",
  "3f3f7f373bff33fffffff9fff151fff151fff133fffb11fff111fff11fffff55fff533fff373fff3fffff7",
  "57fff575fff531fff191fff11ffff155fff511fff115fff111fff119ffff3ffff799fff9ffffff53ff5f13",
  "5f3f135f1fffffff135f9f935f9f5f5fff777f7ffffffff35f1ff3dfbf13ff1f575f5f135fff135f5f337f",
  "7fffffff135f1f17ffff135f3f1b7f3f7f7f7f335f1fffffff3fff33135f33137f11135f3f9bdfd913ffb1",
  "1f5f1fd75f5513fff1737f33f3dfbf53ff39ff7f77137ff11f5f19135f11ffffff3f7f33ffffff135f31fb",
  "5f1f3f7f3333df11ffffff99ff51115f31117f19515f19115f91115f911f5f1f777f77ffffff515f11f3df",
  "31fffffff77f77115ff1337fbf515f11555f55f17f15f15ff9115f31597f3f3f7f33115f11g12/315fbb31",
  "5f99315f99f55fdd315f993f5fdf755fdd31fff9715f9df3dff973ff99755fddb15ff9315f99315fff777f",
  "dd3f5fb9ffffff337fbb395f9fbfffbb315f99ffffff55ff5557ff75557f55f57f5dddffdd557fdf5f7f5f",
  "777f7755fff5ddffddffff75dfffdd55ff55f57ff5557ff755fff5557f55777ff7577ff57f7f755d7f7f7f",
  "7f77557fdfffffff51ff15155f35ffffffd55f5d195f95ffffff1f5f1ff77f77ffffff515f15f7df3713ff",
  "3d775f555f5ff5115f15115f155f5f755f5fd7ffffff115f75195f1fffffff115f95ffffff99ff9b555f77",
  "555f5f337ffb555ff7115f935f5fff777ff711fff3555f13f3df3b13ff3377ff771f5ff3f15f13115f13g1",
  "2/93fff3315f339d5fff7fff77117f93ffffff3fff91fffffff17f91bbff99337f9f337fbb3fff9ffd7fd5",
  "35fff9717f91fbffb937ffb1f5ffd5ffffff317f91337fb3757ff5757fd5317ff33f7fb3f97f9fbfffbb33",
  "7ff3ffffffbbffbf3fff373bfff33bff3b3bffb73bffb33fff3f7fff77fbfff37bff33fbff333bff33ffff",
  "773bfff37fff77ffffff7fff773bff337ffff7bbff733bff7f3fff33fbfff7ffffff"]

/-- Packed bitset 46 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask46 : Nat := sunMask% [
  "ffffff33ff3333ff3333ff3b33ffb33fffb33fff3f77ff773ffff373ff33f3ff33ffffff77ff77fbfffb33",
  "ff3333ff33ffffff33ff3377fff733ff333bff3f3fff333fff33ffffff33ff33337f33f37f33337f3bf37f",
  "b3bffffb3f7fff77ff7733fff3737f33f3ff3333ff33777f77337ff3337f3333ff3f7f7f77337f33337ff3",
  "337f33fb7f3f3f7fff337f33g12/195ff119ff111f5f19f95f91195f911f5fff5d5f5519fff15f5f11ffdf",
  "751bff115d5f5f195ff1fffffff95f11ffffff195f11195ff1195f3119ff1f3f7f33195f11ffffff1fff11",
  "11df315fdf55f5df5d11df9111df911fdfff55df5511fff1f1df11f3df31fbff9955df5533fff311df1111",
  "df1155df5511df1199fff9f1df3119df1f3fff3333ff33ffffff51ff13515f33515f1f737f3b515f93515f",
  "93ffffffdddfdf51fff3515ff3f3df3357ff5755ff57515ff3515f13ffffff555f57515f13515ff3515f33",
  "595f1f7f7f3351ff13ffffffddffdd91fff9ffffff91ff1991fff9ffffff9fff1fd5ff5d91ffffd1ff19ff",
  "fffd93ff19d5ff5d91fff9b3ff3b91ff19d5ff5dd5ff5fffffff91ff3999ff1fbfffbb91ff19ffffff33ff",
  "33777f7f337f33337f3b337fb33f7fb3ffffff777f7733fff3737ff3f3ff3333ff33777ff7ffffff777f77",
  "337ff3777f7fbbffbbbbg10/3b7f3f3f7f33337f33ffffff1fff111f5f315f5f559fdf991f5f911f5f91ff",
  "ffffff5f551ffff1dfdf99ffffff1fff115f5f551f5ff11f5f111f5f115f5f559fff991f5ff11f5f313f7f",
  "3f3f7ff39fdf99ffffff1fff111f5f31115f11115f19115f91115f911f5f1f555f5511fff1ff5f11fbdfb9",
  "f3ff11fffffff15ff1ffffff115f11ffffff1f5f11115ff111ff31195f1fffff33337ff3ffffff99ff9999",
  "dfb999df99dddfdd99df9999df999fdf9fffffff99fff9f9df99ffffbb9bff99ffffff99dff999df9999df",
  "99dfdfdff9df9999dff999dfb999df9fbffffb99df99g12/737f37737f37737f3f737fbf737fb77f7f3f77",
  "7f7773fff7737f37fbffbf73fff77f7f77737ff7737f37737f377f7ff7737f37737ff7737ff77b7f3f7f7f",
  "37737f37ffffff19ff11195f3119ff1199df9919ff919fdf9f1f5f1f5d5f5519fff15d5f55fbdf311bff11",
  "5d5f55195ff11fff11195f11fffffffd5f55195ff1195f31195f1f3f7ff3195ff1ffffff11ff15115f3555",
  "5f55115f1d115f951f5ff53f7fff555f5511fff5737f37ffdf3513fff55f5f55555ff5115f1555ff55555f",
  "55115f15115ff5115f35195f1f3f7f3799df9dffffff33fff3337f3f337f33337f3b3f7fb3337fb33fff3f",
  "777f7733fff3737f33ffff3333ff33777f77337ff3337f3333ff33777f7fffffff337ff3ffffbb3b7f3f3f",
  "7f3f337f33ffffff13ff119fdfb9ffffff135f19777ff71f5f911f5f1f575f5513fff1535f11fffff913ff",
  "11575f5513fff1337f33135f11575f55135f1113fff1337f33fb5fffbfffbf135f11ffffff1fff513f7f73",
  "1f5f511fff5f3f7ff31f5fd11f5f5f7f7f771ffff15f5f51ffff711ffff1ff5f551f5ff1ffffff1f5f515f",
  "5f553f7f731f5ff13f7f731fff5f3f7f735f5f55ffffff11ff11115f3155ff55115f1fffffff1f5ff11fff",
  "1f555f5f11fff1f15f11f3df3113ff11555f5599dff9115ff13f7f33555f55ffffff115ff111ff3f195f1f",
  "3f7f331f5f11ffffff33fff3777ff7ffffff337ffb337ff3337ff33f7fff777ff7fffff3777ff7f3fff333",
  "fff3777fff3f7ff3337ff3bbfffb7f7ff7337ff3bbfffbffffff3b7fff3f7ff3bbfffbffffff99ff9911ff",
  "3f1fff11f1ff1f11ff91ffffff1fffff55ff5511fff1d9ff99ffff3113ff1155ff5511fff111ff1111ff11",
  "55ff5511ff1111fff111ff3f3bff3fbfffbb11ff11ffffff33ff33337f33337f33337f3b337fb3ffffff3f",
  "7f3f777f7733ffff737f33fffff333ff337f7f77337fff337f3333ff33777f77bbffbbbbfffbffffff3b7f",
  "3f3f7f3333ff33fffffff1fff111fff111fff133fffb11fff111fff11fffff55fff533fff373fff3fffff1",
  "57fff555fff511fff111fff11ffff155fff511fff111fff111fff119ffff3ffff399fff9ffffff13ff1f13",
  "5f3f135f1fffffff135f9f135f9f1f5fff777f7ffffffff35f1ff3df3f13ff1f575f5f135fff135f1f337f",
  "3fffffff135f1f13ffff135f3f1b5f1f7f7f7f135f1fffffff3fff33135f31135f11135f1f9bdf9913ff91",
  "1f5f1f575f5513fff1737f33f3df3f13ff11ff7f77135ff11f5f11135f11ffffff3f7f33ffffff135f31fb",
  "5f1f3f7f33135f11ffffff11ff11115f31115f11115f19115f91115f911f5f1f777f77ffffff515f11f3df",
  "31ffffff777f77115ff1337f3f115f11555f55f15f11f15ff1115f31195f1f3f7f33115f11g12/315fb931",
  "5f99315f99755fdd315f993f5f9f755fdd31fff9715f99f3dfb933ff99755fdd315ff9315f99315fff755f",
  "dd3f5f99ffffff337fbb395f9fbfffbb315f99ffffff55ff5555ff75557f55f57f5dddffdd557fdf5f7f5f",
  "777f7755fff5ddffddffff75dfffdd557f55f57ff5557ff555fff5557f55777f77557ff55f7f755d7f5f7f",
  "7f77557f5fffffff11ff15115f35ffffff555f5d115f95ffffff1f5f1f777f77ffffff515f15f3df3513ff",
  "15555f555f5ff5115f15115f155f5f555f5f55ffffff115f35195f1fffffff115f15ffffff99ff9b555f77",
  "555f57337ffb555ff7115f931f5fff777ff711fff3515f13f3df3313ff13777f771f5ff3f15f13115f13g1",
  "2/11fff3115f33195fff7f7f77115f13ffffff3fff91fffffff17f91b9ff99317f9f337fb33f7f9f757fd5",
  "31fff1717f91fbffb933ff9175ffd5ffffff317f91337fb3757fd5757fd5317ff13f7fb3f97f9fbfffbb33",
  "7ff3ffffffbbffbf3bff333bfff33bff3b3bffb33bffb33fff3f7fff77fbfff37bff33fbff333bff33ffff",
  "773bfff37fff77ffffff7fff773bff337ffff73bff333bff3f3fff33fbfff3ffffff"]

/-- Packed bitset 47 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask47 : Nat := sunMask% [
  "g12/bbff3fbfff3fbbffbg19/bffffff3ff7ff7ff7g11/7ffffffff3ff3fb3ff3fffffffbfff3fffffffb7",
  "ff3fbbffbfbg17/bffffbfbffbfffffffbfffbffbfffbfffffbbg11/bbffffffffbffbfffbbbg34/bfffbf",
  "fffffbbbffbbfbg170/3bfdff7fdfff7fffff7fdfffbbf7ffbg14/7fffbfffffff3ff3ffbffffdfff7ffff",
  "fffdbff3fd1ff3bffffffd5ff7ffffffbf1fffbg13/7ff7g19/dfff7g67/dg29/dg17/dfff7g14/9fffdg1",
  "2/99g23/dfffffbfff9fffffdbbffffdffffdbg11/ddg10/ddg15/9dg10/bddg10/bfffbbf7ff7ff37f3fb",
  "f7f3bbfffbbffffbg14/bfffff37ffff3ff7fffffffff7g15/b3fffbffffffbfffffbg11/bbffbfffff3bg",
  "12/9g11/dfffff9ffff9dffffdfffffbg12/9ffff9fffff9ffffffbfffffdffffddg10/dg12/9g16/9bfff",
  "ffbg17/bfffffff7fffbbffff9fdfff99fffffb5g15/9bg11/bg18/5fffffffffbb7g21/ddffffdddg11/7",
  "fffffffffddfffdffffff99dfffdffffddffffdfbffffbg11/bbfffffbdffdffffffbbg10/bffffff9fffd",
  "99dg20/d99fffff9g10/ddg17/77f7ff77fffff7g17/7f7ffffffff7fffff77f7ffffffff7ffffff7f7fff",
  "fffff77fffff7f7ffffffff7ff7fff7g22/7g11/dff79fbffbf99ff3fffffffddg10/df7f3ffffffff9fff",
  "9ff7f7dfffff9bbg12/5fffdfff3dff5f7ffffffffddf7fbffff9ffffff9bdfffbf7ffbg164/7fbfb37f3f",
  "bffffbffffbbff7ffbg13/3fffbg10/3bffff7fff7f7ffffffff7ff7fb3ff3bf7g10/bf7g13/bffffffff7",
  "ff7g17/bdffffffdfdg11/5fbfbfff3g24/dbbg10/9ffffffbff3fb37fbff7g16/b37f3ffbdfffbfffbfd7",
  "5f7g295/b7fffff77fffffffffbf7ffbbbfffbf3ffffbg18/77ffffbfffbb3ffffff7fffbf7ffff37fffbb",
  "fffbfffffff7ffffbffffbg12/bf7g15/ddffb9f5ffff9fff3ffffffff9ffb9ffffff9g21/bffffffbb7g1",
  "6/d5ffbdf1ff3fffffff95ff7fbffffbf9ff3fbbffbfbfffbbd5ff7ffffffff7ffbfffffffb37f3fbfffbf",
  "fbfffbffffffbfff3g24/bf3g10/bf7fffff7f7fb3ff3bf7ffffbfffbfbffffbffffffbbffffbfff3g14/d",
  "fff9f9g10/bffffbb9fff9ffffffbg11/bffffbfffffbg17/dbffffffdfffdbffffbfffffffdffffbfffff",
  "bbfff9b9ffffbffffffdg10/dffffffbdfbf93ff7fffffffdbffbffbdfbg20/75f7ffbdffff3ffffdfff7f",
  "ffdffff37f7fb37f7fffffff97g10/9fdf3fffffffff7f7ff77f7g14/3dfffb3ff3fffffff9bfffffbffff",
  "bfffbfffffff93fffff7ff3ff3ffbff3g10/bfffffffdfbg45/dg14/9ff7g11/5ff9fffffdff7ffbff7g17",
  "/5ffdffdff9ffffffff7fffff7fffff7fffff5ffbg14/7ffbff5ffbffffffff7ffbg19/dg12/dffdffffff",
  "ffdg23/dffdffdffdffffffffdffdfffffffddffdg32/dg11/dg154/5ff3dfdff3g13/99ffbdg25/3ff7df",
  "7ff7ff3ff7g13/dfffbdb3ff7fffffffdg11/d5ff7d99ffbfffffffd5g10/bdfffffdfffff7ff7fbg12/37",
  "fffff7fffffffffb5g11/3g14/7fbffffff17f7fb17f7g19/b1ff7fbfffffffff7fff7g14/dfffffff17ff",
  "ffffffdfffffff3g17/7fffff37ffdg17/dfffffff17ffdf77g10/5ffffff7fffff7ffffbg22/bffffffff",
  "f3g11/7fffffbfffffbfbg21/3fffff3fbfffffffff7fbfffffffff7g13/bfffbg13/bfffffbfff3g13/"]

/-- Packed bitset 48 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask48 : Nat := sunMask% [
  "g22/3g35/7fffff7g41/bg11/7fffffbg24/bfbffbg38/bffffffffbffbfffbg55/bg170/3ffdff7g11/7f",
  "fffffff7g17/7g11/bffbffbffffffff7g26/dg11/dg17/7g146/7g14/bfffdg43/bfffffffffdfbg83/7f",
  "f7ff77g46/7ff7fffffffff7g55/7g237/5g34/dg59/bg17/bg71/bg170/7bg34/7g12/bg26/7g32/bg14/",
  "7g167/7fbff37g20/bg13/bg14/3bffff7fff7f7g33/7g22/7ff7g17/bg21/7fffffff7g75/7g316/7ffff",
  "f7g23/3g35/7g45/bg37/7g50/bg62/bffbg32/37fffffffbg17/3g24/bf3g38/bffffffbfffffffbfffff",
  "fff7g164/bdfbff3g17/bdg22/7ff7ffbdffff3g12/dg35/df7g11/7ff7ff7g14/7fffff7g35/7fffff7ff",
  "7ff7fffff7g66/dg14/bg26/7fffff7g35/7g38/bff7g11/7g22/dg51/dffdffdg56/dg166/5ff3dfdff3g",
  "50/7fffff7ff7g44/5ff7dg173/dfffffff57g16/3g23/7g47/dffffff7fffff7ffffbg166/"]

/-- Packed bitset 49 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask49 : Nat := sunMask% [
  "g12/bfffffbfffbg25/bg41/bg11/bfffbfffffffbfffbfbfffbg19/bffffbffffbg25/bg11/bg16/bbg46",
  "/bbfffbbg172/bffdg56/bg50/dg183/dg47/9fffffdg11/dbg11/dg11/dg185/9g11/dfffff9g29/9g17/",
  "bg11/dg23/9g41/bg11/bfffff9g29/dg31/dg33/ddfffffddg33/bg23/bg11/bg17/bg11/bg35/bg174/d",
  "fff9ffffff9dg51/9bg13/dg23/dffffffff9ffffffbfdg319/bg21/dfffffffbg77/bfffdg327/bg17/bg",
  "28/bbg11/bg34/bg30/dffff9ffffff9g23/9g21/bffffffbg36/9g10/bffffffbfffbg23/bfffffffbfff",
  "ffbfffbg13/bfffbg24/bg24/bffffbffffffbfffbffffffbffffffbg167/dfffffffdfffdg19/dg29/dg1",
  "7/dg21/dg11/dfdg35/dfffbg23/bfffbfffffff9fffffffffbg90/bg89/bg17/bg37/dg51/dffdffdg56/",
  "dg166/dfffdfdffbg79/bg11/dg30/dg10/bdfffffdg10/bg29/bdg28/bg11/bdg23/dffffbg28/dffffff",
  "fdg63/dg210/"]

/-- Packed bitset 50 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask50 : Nat := sunMask% [
  "g22/3g41/7g41/bg11/7fffffbg24/bg16/bffbfffbfffffbg13/bg11/bfffbg47/bfffffffbg170/3ffdg",
  "14/7g11/bg26/bffbffbffffffff7g26/dg11/dg17/7g161/bfffdg55/bg249/dfffffbg17/9g35/dg62/7",
  "ffffbg17/bg29/bg83/dfffdfffffffddg14/dfbg35/bg21/dg23/dfffffff9g11/dg17/77ffff77g25/7f",
  "fffffff7g17/7ffffff7f7fffffffff7g23/7g22/7g15/9ffffbg29/3g12/9g11/bg22/7g24/9g328/bg21",
  "/7fbfffff3g74/77ffffbg11/77f7g296/7fffff7g17/bfffff3g29/bfffff3g45/bg37/7g21/dg59/dg43",
  "/7ff7g152/dfff9fbg17/9fff9g23/bg31/dfffdg13/dg17/9g11/dg18/dffff7g18/dg34/7g20/7g27/df",
  "7g11/7fffff7g14/3fffff3g11/bg14/bffffffff3g11/3ffbff7g18/dg47/dg14/bg26/7ffbg38/7g11/7",
  "g26/bff7g11/7ffbg19/dg77/ddffdg32/dg11/dg154/5fffdfdffbg14/9fffdg31/7fffff7ff7g18/dg25",
  "/5ff7dfdg11/5g159/dfffffff5g17/3g57/dg31/bg44/7g11/bg29/3g11/7g29/bg23/3g13/"]

/-- Packed bitset 51 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask51 : Nat := sunMask% [
  "g12/bfffbbbbg10/bffffbbg11/bffffffbg35/bffbfffffffbfffbbffffffbbffbbbfffbg19/bffffbg13",
  "/bg16/bg11/bbg11/bffbbbbfffbffffffbbffffbbffbfbbffbfffffffbfffbbbbfffbbbffbbffffbg163/",
  "9ffffb99fffbdg17/bfff9bg12/9ffffffbfffffbffbffbffdbffffffbbffffdg17/9fffdbd9fffbfbffbb",
  "g32/dffbffdfbg15/df9bg28/bbffffdfffffdfffdfffffdfdg11/dfffff9bffdffbffdfbbffff9fffffbb",
  "ffffdffffffffdfffd9bfff9fffffff9fff9g16/dfffffffddffffd9ff9fffffff9bffd9ddfffdbfffffbf",
  "ffbfbbfffbddffdfdfffdffffffff9fff9ffffdfbfffbbddffdg19/bbfffbbffffbffffffbfffbbg19/bff",
  "fffbffffbbfffbg18/bbfffbffffffbffffbbbg10/bfffffbfffbbg12/9ffff9ffffffdfdfff9fdff9ffff",
  "ffbfdff9g18/dfff9fffffffbfffd9dfffdfffffffdfff9dffdfdfdfffdd9fff9b9fdffbffdff9bfffbfbf",
  "fffbdffffdffffff9fffff9fdfffffdfffb9dfffffffff99dg16/bg11/bg17/bdfffffffffbbg10/bg11/9",
  "9ffffbfdg27/bfffffbg17/bfffffbg29/bg11/bfffffbfffffbg23/bg11/bg24/bffbfffffbffbg11/bff",
  "bg20/bffbffbfffffbg20/bfffffbg11/bffffffffbg29/dfff9fbdfbbf9ffb9g14/dfdg20/dffdffffffb",
  "fbfffbfffffff9dg10/9df9bg10/dffddff9f9dfb9ffdfdffffffbg13/dfffdf9ffbffddffdfbg29/dffff",
  "fbffbfffffbffbfffdffdffdfddffff9ffbffffffffdfffdffdffff9dffffbffbfffffbfffffbffdfffdg1",
  "50/bffffbbfffbbffffffbg11/bfffbbbg11/bfffffffffbfffffffbffffbffffffbfffffffffbfbfffbbg",
  "12/bffffbbfffbbffffffbfffbg157/9fffffdbffbfffffffddg29/dfffffbffbfffffbf9bffffdfffdffb",
  "fffff9g10/ddg10/99ffff9bffbfbfffbfbfffbfffffdfffffffbg17/bbg11/bffffbg29/bg11/bfffffbb",
  "ffffbbg10/bfffffbbg16/bg17/9dfff9ddffff9ffff9fbg16/9g11/9bfffdd9ffdffffffbbbg10/99ffff",
  "99ffddd9g10/9fffff9dfff999ffffbg10/bg12/bffffbbbffbbbbffbfbbg16/bg18/bffbffffffbbbg10/",
  "bbg10/bbffbbg10/bbbffffbffffffbfffbfbfffbg14/dfff9f9fff9ffffffbbfffbffffff99fff9dg11/b",
  "bg23/dfffdb9ffff99fffd9ffffbfdfffdfffffb9dfff9fbfff9bg11/ddfffdffffffdfffffdfdg21/dfdf",
  "dg23/dg13/dfdfdfdfdfffdfdfdg13/dfffdfdfffffffdg19/dfffffffbfffff9bdfffbbg16/9bffbf9fdf",
  "dfffffffdffffffbffbfffffffdbg10/bbffff9fff9g25/dbdfbfffdfdg11/dfffffffbffff9ffffffbfff",
  "b9ffdff9ffffffbfdfd9bfdfdg17/bfffffbbg12/bfdfffbfffbfffdf9bffdfddffff9fffdffbg10/bfbff",
  "fbbffffddg13/dg11/ddffdg14/dfdg12/dfdffdg11/dffddfdffffffffddfddfddfffffffddg20/dfdfff",
  "fffffdffddffffffdffffddffffdfffffffdfffdffffffddffffdg11/ddfffdddg16/ddg22/ddfffdfffff",
  "fdffffdfffffdg12/ddg11/dfffd9dffbfffffffddfffdg12/9fffdg13/d9ff9fffffffdbfffdfffffddff",
  "fff99ff9d99ff9fdfffffdfffdg13/bfff9ffffffffdfffdffffff9dffffddffffddffffbbg10/99ffffdg",
  "11/9bffffddffdffbg16/9ffffff9ffdf99ffdg19/bbffffbg11/ddg23/bffbffbg11/bffbg20/bffbg50/",
  "bffffffffbfffffbg29/bffbfffffbg11/bffbg14/bfffffbffbffffffffbg11/bg50/bg13/"]

/-- Packed bitset 52 in the quad geo8r09pos z certificate. -/
noncomputable def certificateQuadGeo8R09PosZMask52 : Nat := sunMask% [
  "g12/bfffbfbg29/bg57/bfffffffbfffffbfffbg19/bffffbg30/bg11/bg16/bbg35/bfffbffffffbbfffb",
  "bg168/dffffffdffffdg21/dbg12/dg15/bg37/dfffdg12/bg58/dg41/dg47/dg11/dg18/9g60/dffffdg2",
  "4/dg29/dg34/bg11/bg59/bg48/9g11/dfffff9g39/bfffffffbfffffdg29/9fffbg17/bg19/bfffffffdf",
  "ffffffffbfdg11/dg47/dg33/9dffffffdg33/bg23/bg29/bg23/bg23/bg39/bfffffbg41/bg86/dfff9ff",
  "fffbfdffbg17/dg20/dffdffffffbg14/dg14/bg17/9ffffffffdfdg317/bg107/bg169/9fffffffffbg47",
  "/bfffffffbfffffdfffdg43/bfffbg11/dfffffffbg17/bg17/bg29/bg23/bg11/bg41/ddfff9fdffff9g2",
  "3/9g21/dffffffbbg23/ddg10/9g10/99dffffbg33/bbffffffbg17/bg53/bffffbg10/bffffffbffffffb",
  "g311/bfffffffdfffbg23/9fdfdfffffffdfffffffffbg55/dfffbg17/dg12/9g14/dff9g10/dfffdfdg17",
  "/bg36/bg10/9ffffffbg10/bg26/dg12/dffdg14/dg16/dffdg17/dg45/dg13/dg152/dfffdfdffbg44/df",
  "f9g18/dg12/bg11/dfffdg13/bfff9ffffffffdg10/bdfffffdg10/bg29/bg41/bdg22/bfffffbg39/bg10",
  "1/bg169/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R09PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R09PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R09PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R09PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R09PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R09PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R09PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R09PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R09PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R09PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R09PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R09PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R09PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R09PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R09PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R09PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R09PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R09PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R09PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R09PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R09PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R09PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R09PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R09PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R09PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R09PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R09PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R09PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R09PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R09PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R09PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R09PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R09PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R09PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R09PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R09PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R09PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R09PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R09PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R09PosZMask39
private noncomputable def m38c0 : Nat := certificateQuadGeo8R09PosZMask40
private noncomputable def m39 : Nat := certificateQuadGeo8R09PosZMask41
private noncomputable def m40 : Nat := certificateQuadGeo8R09PosZMask42
private noncomputable def m41 : Nat := certificateQuadGeo8R09PosZMask43
private noncomputable def m42 : Nat := certificateQuadGeo8R09PosZMask44
private noncomputable def m43 : Nat := certificateQuadGeo8R09PosZMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo8R09PosZMask46
private noncomputable def m44 : Nat := certificateQuadGeo8R09PosZMask47
private noncomputable def m45 : Nat := certificateQuadGeo8R09PosZMask48
private noncomputable def m46 : Nat := certificateQuadGeo8R09PosZMask49
private noncomputable def m47 : Nat := certificateQuadGeo8R09PosZMask50
private noncomputable def m48 : Nat := (sunMask% ["g4320/"])
private noncomputable def m49 : Nat := certificateQuadGeo8R09PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R09PosZMask52
private noncomputable def m51 : Nat := (sunMask% ["g4320/"])
private noncomputable def m52 : Nat := (sunMask% ["g4320/"])
private noncomputable def m53 : Nat := (sunMask% ["g4320/"])
private noncomputable def m54 : Nat := (sunMask% ["g4320/"])
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49204, 35, 315669, 9954, 100643, 34395, 93932, 10003, 269869, 48817, 43589, 193316, 37645,
    270368, 94400, 69803, 227, 26939, 270, 68232, 93986, 303752, 94454, 53447, 161327, 108735,
    63140, 106965, 486, 27206, 112121, 27124, 34656, 107829, 69870, 355, 70001, 320560, 402481,
    189111, 287317, 70172, 179927, 747, 198452, 229272, 52742, 233561, 279856, 308859, 272303,
    53515, 220378, 249574, 169501, 280772, 39017, 221356, 222246, 136366, 70267, 188158, 52925,
    270397, 286019, 150529, 317048, 179058, 280337, 315598, 112049, 108828, 285651, 287375,
    150410, 94763, 268054, 189512, 150993, 189560, 28467, 39504, 3703, 161504, 158252, 300274,
    80393, 205839, 28544, 286170, 43915, 300358, 103518, 310441, 189545, 160800, 38120, 198628,
    29299, 39126, 1264, 101085, 107982, 43922, 79941, 1817, 158207, 49886, 101005, 53844, 36002,
    28421, 28446, 70780, 61771, 260897, 70645, 42640, 63706, 72786, 97310, 125632, 268233, 11126,
    95620, 12025, 28258, 272419, 205691, 45312, 52939, 222617, 67120, 187436, 270911, 151461,
    167304, 178073, 266951, 81140, 286201, 327144, 250061, 322557, 13689, 163997, 211788, 49174,
    97488, 209062, 255524, 201019, 159054, 166801, 272459, 71795, 338071, 109701, 82975, 13975,
    50488, 261205, 178008, 54168, 236605, 73010, 16447, 300083, 54515, 151505, 110032, 54933,
    181280, 54968, 14276, 152217, 396475, 70998, 158973, 30831, 250216, 35339, 12804, 2600, 13735,
    303939, 67375, 81947, 343933, 300409, 201625, 288166, 249719, 197605, 294443, 82145, 163132,
    2256, 2914, 304015, 44194, 50529, 210991, 163950, 360442, 54498, 13194, 151522, 139045, 40747,
    40759, 168548, 149009, 66540, 158645, 209572, 294100, 258503, 209609, 13394, 343336, 40801,
    178271, 178272, 300455, 15157, 16600, 137184, 153187, 233744, 97850, 16677, 188348, 282702,
    65450, 198698, 300350, 50795, 181401, 131921, 165886, 162205, 311157, 259264, 285742, 185992,
    46219, 29038, 15304, 105588, 73764, 31362, 55145, 73808, 200418, 266797, 130994, 14541,
    188520, 171193, 177291, 35738, 117081, 201344, 188534, 131113, 187630, 344170, 36629, 31606,
    61813, 378292, 14804, 61902, 378807, 272635, 142953, 14185, 71428, 152167, 304067, 56296,
    164243, 40152, 14994, 29893, 95586, 405707, 365488, 330183, 131679, 73298, 147676, 84500,
    168616, 151641, 147682, 31191, 44891, 341115, 233899, 229891, 84556, 212294, 365455, 360492,
    301899, 65368, 226921, 226629, 222989, 280829, 304492, 278179, 72506, 170386, 5446, 115102,
    247135, 291027, 50950, 310494, 50178, 65552, 63378, 3262, 206640, 4559, 139495, 65605, 31480,
    221220, 362173, 365461, 167534, 55919, 144122, 229613, 280534, 300668, 250695, 176177, 98104,
    161023, 190236, 63444, 164357, 233675, 271617, 187516, 309208, 17563, 84127, 16167, 4994,
    171258, 131449, 363971, 131469, 132780, 38066, 153037, 278249, 152084, 5241, 348744, 243375,
    194360, 153587, 315064, 66638, 408606, 71870, 291570, 286674, 143773, 84451, 256090, 95978,
    282556, 186407, 239689, 299274, 97794, 278146, 55762, 128897, 319380, 131903, 16757, 107477,
    73738, 15362, 322794, 73885, 334858, 170972, 178338, 304346, 248641, 4809, 17144, 5589,
    171212, 138836, 85835, 273625, 38536, 40495, 18150, 139196, 147595, 348763, 168678, 152118,
    282166, 36970, 224333, 353982, 198264, 352536, 323452, 362764, 37015, 234302, 365103, 224398,
    377349, 172268, 32657, 420256, 303395, 168688, 332364, 411347, 372795, 74910, 196898, 415417,
    172327, 219227, 381963, 309786, 88118, 311338, 388468, 75136, 407151, 330197, 429533]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [365353, 392228, 432553, 214427, 183087, 235316, 224779, 354072, 178451, 365914, 88372, 278345,
    191922, 311837, 332429, 269170, 172520, 408127, 286739, 21187, 21262, 7494, 370870, 88537,
    365921, 425841, 390302, 32887, 251927, 58274, 408957, 286347, 359383, 360254, 210116, 68925,
    423272, 258862, 430423, 172815, 363100, 366015, 172821, 154645, 159884, 366025, 412173, 89396,
    316778, 275714, 7957, 7973, 397079, 363162, 219344, 159942, 120152, 99254, 114438, 75910,
    59236, 225088, 423556, 8150, 183930, 76034, 425560, 432971, 108134, 188190, 372996, 397108,
    179193, 368501, 173449, 316828, 306858, 313968, 331513, 313992, 366099, 275970, 364822,
    366133, 249123, 297053, 240050, 306949, 320333, 129064, 347371, 332887, 332903, 299755,
    184071, 421181, 366188, 336338, 301143, 173752, 22971, 278523, 392332, 418929, 392342, 388597,
    324372, 364865, 430445, 370966, 392359, 76735, 339969, 59618, 45680, 194912, 366207, 418487,
    358659, 59682, 240899, 332989, 335190, 386572, 247512, 59816, 366281, 192915, 77015, 343753,
    41981, 276283, 211331, 411963, 366368, 395016, 198134, 215833, 419328, 307386, 99713, 393253,
    328782, 210391, 297403, 207659, 339307, 351320, 90957, 395906, 264803, 260451, 399262, 349809,
    180119, 361580, 204227, 354578, 24354, 232485, 405195, 91597, 401638, 259552, 204386, 403666,
    60744, 324514, 383238, 433517, 125402, 351803, 156734, 302833, 134205, 134208, 265195, 286570,
    238585, 276866, 366543, 276896, 276926, 412395, 249352, 174843, 92036, 356538, 241973, 260482,
    225813, 92102, 376971, 342675, 257813, 281311, 247587, 43499, 47908, 391066, 330119, 25071,
    78137, 368175, 259962, 413810, 243099, 257927, 257964, 78211, 92463, 374495, 216770, 308149,
    122169, 422984, 219919, 366588, 242696, 204459, 286597, 366617, 146590, 324686, 366639,
    221904, 162864, 135137, 398178, 314645, 269805, 432421, 126839, 141691, 207880, 416189,
    216975, 265726, 366794, 239041, 161177, 370437, 366821, 290716, 33988, 366873, 308422, 290738,
    234850, 135393, 321941, 366934, 93098, 416206, 25862, 162969, 412482]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 114800, 93951, 34322, 34382, 78798, 63129, 81, 69659, 233547, 105, 311023, 150257, 37654,
    104048, 10036, 78948, 10230, 78861, 34518, 125509, 310419, 38795, 199422, 27138, 94062,
    161799, 27788, 64144, 49228, 48502, 94175, 94327, 79163, 49255, 64038, 38869, 112203, 94274,
    70214, 69957, 27300, 220339, 217556, 124537, 100760, 26740, 291323, 150665, 285, 772, 180223,
    195795, 157986, 10736, 161218, 111563, 43645, 293816, 70375, 235276, 49358, 79378, 303816,
    205495, 310732, 45775, 10852, 94957, 103173, 46045, 38855, 49288, 327115, 104298, 458, 311066,
    79849, 42540, 107780, 38887, 30709, 28368, 12010, 158125, 10473, 196015, 377863, 1262, 150950,
    1398, 28336, 196106, 35997, 29539, 294002, 35056, 1361, 112280, 293904, 11166, 229069, 53806,
    158296, 39632, 1319, 64395, 12102, 346536, 226563, 12843, 108389, 104844, 330276, 67381,
    97505, 13944, 223594, 209510, 242166, 71914, 236791, 101984, 273437, 41100, 82778, 273663,
    34560, 293949, 104425, 28050, 49870, 80081, 35027, 254480, 189304, 282188, 199239, 290991,
    28091, 95242, 150892, 196131, 11697, 44077, 1652, 39654, 44105, 271379, 12065, 28130, 185753,
    259704, 116183, 344032, 104823, 45467, 271515, 177325, 168890, 113026, 177958, 340938, 209090,
    54344, 159091, 255897, 200215, 200226, 62228, 46365, 72991, 117980, 302605, 201135, 14051,
    109712, 112719, 304246, 195300, 181323, 14398, 15056, 181648, 189770, 84580, 316171, 309009,
    211977, 250350, 304469, 226680, 3112, 15223, 164616, 243910, 41045, 16879, 126225, 68716,
    374443, 159344, 255343, 343860, 125959, 105620, 310508, 130983, 51012, 4624, 105678, 17035,
    288362, 200567, 291688, 181095, 44324, 55496, 97153, 73982, 340064, 228067, 294413, 287262,
    131533, 247224, 166070, 224340, 274829, 110635, 330832, 422994, 332327, 384567, 306176,
    318204, 296505, 275087, 320940, 326397, 420715, 419474, 179152, 248748, 214860, 89915, 187946,
    376746, 168091, 184348, 395425, 317401, 99966, 69597]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 252741, 149, 43623, 260663, 161391, 293762, 27105, 107809, 303041, 129739, 126932, 108304,
    34419, 115745, 125703, 260868, 123186, 45391, 150899, 28569, 64940, 97486, 303926, 179351,
    286959, 294223, 201658, 261181, 384884, 84666, 97940, 15258, 117776, 304812, 218411, 3586,
    5116, 224653, 228637, 59722, 174588, 348335, 121620]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [52528, 48813, 93971, 161391, 43623, 100633, 94127, 34400, 111537, 217585, 319325, 34419, 27105,
    287347, 199457, 126932, 123186, 208717, 294528, 150786, 64789, 125703, 260868, 196121, 95256,
    45391, 150899, 312118, 16654, 97940, 117776, 304812, 3586, 103869, 5116, 85546, 412529,
    306048, 224653, 228637, 327931, 108112, 307353, 174588, 121620]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 52528, 93971, 43623, 37536, 161391, 226509, 293762, 107809, 303041, 45257, 100793, 34419,
    129739, 35921, 209080, 198571, 80501, 260868, 279583, 95256, 150899, 28569, 64940, 69463,
    261181, 384884, 84666, 74491, 255934, 15258, 73892, 218411, 228637, 410254, 231951, 207599,
    174588]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [52528, 48813, 93971, 34346, 43623, 100633, 94127, 44627, 26636, 157842, 222460, 226509, 319325,
    34400, 34419, 126932, 64940, 208717, 217604, 64789, 196121, 40776, 50890, 294872, 103869,
    98417, 412529, 408868, 207599, 174588, 121620]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 93951, 34322, 157742, 34346, 100633, 78798, 48813, 63129, 69659, 93971, 34400, 81, 150257,
    157810, 37654, 157744, 105, 311019, 78861, 34518, 78948, 310419, 94048, 27788, 44627, 42540,
    49228, 64038, 49255, 94127, 126932, 287355, 112203, 179225, 10736, 499, 205380, 195795,
    252755, 49409, 111537, 100760, 772, 150665, 208717, 217585, 319325, 34447, 161218, 107168,
    49288, 94957, 28130, 298971, 115453, 107105, 199457, 64789, 312841, 79736, 217604, 108796,
    150950, 303795, 104298, 303816, 293949, 95357, 1398, 95150, 38887, 35056, 1361, 1262, 49916,
    158125, 199770, 158296, 129918, 185745, 12102, 271515, 10473, 12122, 28512, 38103, 97335,
    1524, 95242, 196121, 35117, 45391, 124517, 1652, 44105, 64395, 1238, 1953, 163911, 290125,
    209090, 54344, 13944, 167073, 200226, 304246, 163402, 181323, 109800, 178134, 125265, 3112,
    15223, 159345, 105168, 104425, 115745, 80095, 28372, 196131, 53806, 11828, 280388, 259696,
    81831, 344032, 277908, 96295, 226563, 193684, 97505, 218221, 178127, 169249, 200215, 62228,
    46365, 72991, 346190, 31114, 212204, 46907, 14398, 101984, 82559, 196550, 170041, 316171,
    190394, 402660, 211977, 311584, 304469, 143387, 229076, 181415, 164588, 278170, 127648,
    304813, 31326, 30053, 83614, 295024, 369354, 309145, 55974, 200567, 44326, 15624, 162359,
    3583, 181612, 327291, 209393, 73982, 18142, 82778, 103869, 228067, 102358, 166070, 227160,
    194742, 224340, 274829, 372752, 412529, 306048, 330832, 6961, 388451, 224695, 299651, 362915,
    228647, 320940, 255204, 326397, 420715, 119606, 203288, 186501, 429629, 168045, 59415, 297220,
    353085, 8623, 316511, 351296, 398094, 307100, 287395, 404520, 161723, 375033, 195115, 121620,
    9879, 69597, 185019]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [52528, 235277, 260749, 199422, 161391, 220339, 64144, 80113, 10036, 124537, 310732, 217556,
    69367, 10230, 45775, 69957, 49358, 311066, 285, 327115, 300179, 28336, 79849, 27300, 27105,
    103173, 104048, 107780, 94327, 79378, 205495, 150786, 196015, 282178, 30709, 12843, 255897,
    71914, 294532, 16654, 368545, 35873, 268251, 125703, 260868, 150853, 11037, 79631, 271379,
    114995, 117405, 2659, 38018, 211831, 17760, 44217, 226613, 15056, 84580, 243881, 140779,
    137282, 117776, 138824, 97153, 200719, 56233, 85546, 420246, 296505, 108112, 173432, 215434,
    289288, 276039, 121095, 429140]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [52530, 269597, 235277, 100780, 161391, 199420, 103036, 100697, 220339, 104048, 123060, 10230,
    124537, 335144, 69367, 45775, 34684, 49358, 79378, 327115, 300179, 66918, 27105, 293182,
    205495, 111563, 303832, 682, 150786, 49576, 268255, 79631, 114995, 299411, 294532, 368545,
    282178, 150853, 129993, 11037, 108382, 243597, 103611, 81927, 2659, 38018, 166306, 17760,
    36315, 44217, 226613, 317829, 194125, 212521, 140777, 236709, 364408, 97153, 200719, 304645,
    98945, 420246, 183063, 173456, 307029, 276039, 155734, 429140, 307772]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [52528, 235276, 38795, 260749, 199422, 157842, 220339, 79451, 80113, 10036, 222460, 310732,
    45775, 38855, 123061, 311066, 49358, 70377, 79849, 26636, 111563, 327115, 70138, 205493,
    104048, 107780, 94327, 196015, 30709, 28336, 64940, 159091, 255897, 34560, 112149, 28050,
    269631, 368545, 35873, 282178, 11166, 129993, 229069, 79631, 11697, 108382, 271379, 104823,
    12843, 103611, 114995, 158530, 38018, 96683, 84580, 97153, 98417, 110635, 98945, 355799,
    224655, 318204, 296505, 411492, 8037, 309998, 257374, 155532, 348118, 376777, 121095, 162776,
    99966]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [52528, 100780, 150244, 220339, 327126, 79451, 80113, 10036, 310732, 335144, 69367, 45775,
    34684, 38855, 112149, 180263, 34493, 79378, 293182, 26636, 157945, 365071, 125531, 111563,
    44557, 49576, 268251, 108382, 243597, 159091, 340979, 34560, 682, 11166, 129993, 79631,
    271379, 166019, 103611, 117405, 81927, 2659, 38018, 299411, 166306, 226613, 130669, 294532,
    255417, 101465, 364408, 97153, 56233, 67628, 98945, 420246, 391479, 106450, 307029, 155532,
    376777, 121095, 429140, 384049, 372087]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [93891, 26617, 93951, 34346, 78798, 63128, 93971, 26636, 150257, 157842, 46045, 10036, 100793,
    10207, 66372, 38795, 311023, 205427, 78948, 112091, 26740, 104048, 94274, 199422, 529, 48502,
    69751, 235276, 27194, 142077, 94062, 43623, 42540, 109185, 78861, 94175, 34560, 64038, 229286,
    222460, 247086, 49358, 10736, 103268, 157986, 310732, 293816, 235399, 150665, 128466, 45775,
    70138, 129455, 330953, 772, 94957, 226509, 247977, 70377, 123061, 79473, 205493, 217556,
    217585, 180315, 161799, 327115, 45257, 311066, 79849, 228038, 139949, 38855, 303041, 217604,
    35117, 64940, 108796, 196015, 80501, 158125, 229069, 158296, 79973, 39632, 129916, 107780,
    28368, 210952, 11697, 109985, 27534, 311090, 271379, 67381, 239572, 242166, 250350, 255934,
    176171, 28050, 12248, 30709, 128706, 290991, 11166, 28336, 12010, 150892, 28121, 199774,
    28699, 74273, 176014, 209080, 52976, 200215, 209510, 242405, 195300, 81425, 329629, 136978,
    95964, 179083, 130669, 406671, 83132, 101984, 196550, 338149, 153259, 50890, 255417, 73642,
    98094, 282578, 300708, 152994, 200752, 104425, 35873, 294020, 1361, 11150, 254480, 35950,
    80613, 279583, 95242, 196131, 158100, 44077, 112315, 1652, 151035, 48618, 12162, 40548,
    260851, 280990, 110020, 36207, 259704, 97486, 104823, 12843, 200132, 330276, 71644, 189196,
    272614, 408414, 168890, 39957, 223232, 54344, 159091, 209117, 29689, 62228, 104705, 112719,
    346186, 235309, 103694, 348670, 243671, 81489, 50155, 201711, 253550, 73135, 14960, 209208,
    36397, 277884, 31093, 40776, 53027, 16456, 181323, 181648, 236791, 17869, 82559, 181675,
    319469, 149178, 304326, 316153, 152373, 56309, 226648, 226680, 83470, 5410, 4217, 74491,
    164588, 65161, 335643, 149277, 288362, 168650, 144139, 220430, 169285, 153337, 237166, 143523,
    309145, 200567, 159481, 82695, 294872, 44326, 139121, 31617, 301853, 43282, 259081, 97141,
    327291, 97153, 113534, 387145, 97170, 85476, 340064, 103869, 294413, 85533, 31982, 180767,
    177992, 412529, 355799, 423002, 87885, 32674, 332327, 411845, 191694, 75074, 214397, 119220,
    318204, 161102, 343978, 395362, 214884, 306710, 315395, 411492, 41851, 225193, 242238, 343573,
    309990, 285842, 347385, 245885, 428423, 367880, 155472, 316511, 243042, 238287, 342132, 45013,
    307100, 128347, 361020, 207599, 114620, 413611, 90791, 184487, 203741, 162776, 276719, 24378,
    99966, 77445, 363578, 298128, 279728, 246736, 350082, 366805, 366856, 92988, 100267, 34058,
    287425, 138533]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [3, 16, 114804, 34322, 69646, 34447, 64144, 81, 37536, 69659, 193350, 34382, 161218, 79378,
    34518, 175791, 69335, 161391, 69360, 10473, 105, 129739, 294002, 35027, 35921, 80102, 1319,
    44105, 12065, 64395, 255897, 294262, 2179, 71914, 243910, 15258, 291688, 73982, 166070,
    364257]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [3, 34322, 34400, 150244, 37536, 34382, 157744, 69659, 81, 34518, 109276, 112203, 94327, 217632,
    105, 499, 161218, 27788, 129739, 10473, 64144, 1262, 44105, 64395, 200226, 294002, 64162,
    35027, 129993, 196121, 49644, 108368, 39654, 1319, 28130, 185753, 12102, 104844, 13944,
    186684, 46365, 316171, 304469, 291688, 73982, 166070, 405056, 224416, 8712, 314313]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [114804, 48143, 66783, 78783, 34368, 37536, 69646, 243484, 193350, 81, 42578, 69335, 69360,
    94376, 129860, 109276, 157947, 34447, 103173, 129739, 69808, 35921, 80102, 1834, 291323,
    250650, 161218, 310711, 294000, 64162, 70919, 101543, 12301, 28535, 108810, 52867, 108368,
    163773, 169235, 1238, 158024, 159009, 2179, 101869, 272835, 129337, 320040, 124656, 81569,
    280378, 153211, 211962, 147743, 55814, 126184, 5400, 363955, 73982, 85452, 338193, 47404,
    192415, 89625, 173478, 379578, 381088, 364261, 336862, 342729, 42305]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [48143, 34400, 37536, 193350, 34368, 150244, 105, 243484, 157744, 284613, 94376, 104094, 100780,
    69335, 53409, 109276, 45969, 103173, 34447, 80102, 63218, 52613, 310711, 42731, 196121, 1238,
    200226, 167388, 362048, 83477, 48204, 294000, 101543, 1262, 12301, 44737, 269902, 108368,
    1208, 44105, 163773, 35507, 48969, 198556, 198674, 304228, 13064, 46365, 4088, 101869, 272835,
    164238, 280378, 35386, 152341, 211962, 143387, 5400, 206042, 266813, 73982, 85452, 396925,
    224416, 47404, 192415, 173478, 341985, 336862, 342729, 42305, 242672, 363660, 351540, 277443]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 93891, 100633, 34322, 34346, 78798, 63129, 34400, 93971, 105, 157842, 100780, 26636, 10036,
    311019, 150244, 78948, 125531, 94048, 26741, 157744, 157945, 44557, 161218, 94837, 34560,
    79451, 10736, 103268, 112149, 70138, 310732, 34447, 222460, 80113, 150665, 49110, 104094,
    228038, 45775, 100760, 123061, 327115, 43813, 217632, 52613, 217585, 70080, 128706, 95357,
    1119, 180224, 70377, 217604, 38855, 10473, 80501, 150950, 95242, 108368, 11864, 11150, 1262,
    199239, 287235, 1524, 196121, 229069, 35117, 199770, 377563, 12793, 12122, 129993, 28372,
    12010, 48616, 12162, 64940, 44105, 36207, 166019, 14779, 200934, 243597, 29560, 128769,
    159091, 46365, 304246, 201138, 163402, 104922, 293665, 316171, 250350, 48631, 15223, 118057,
    209286, 316573, 153337, 309038, 15771, 177426, 259080, 129519, 105168, 294413, 141042, 35056,
    11166, 158100, 28703, 271379, 1238, 50002, 72803, 104823, 35507, 290125, 3965, 82062, 112695,
    186684, 198674, 169249, 200215, 200226, 209510, 84444, 375272, 179083, 304388, 46907, 340979,
    178134, 130669, 117987, 82559, 83207, 16634, 196550, 248287, 129346, 50890, 255417, 101465,
    38400, 28637, 288362, 83681, 169281, 28646, 193807, 143523, 291688, 44326, 201363, 113411,
    31617, 209393, 97153, 73982, 201444, 105188, 363939, 103869, 102354, 180767, 98417, 377843,
    412529, 47404, 391479, 75048, 408304, 224655, 172359, 119220, 373765, 245341, 362979, 382048,
    267495, 367001, 166131, 203288, 259668, 264249, 8037, 364021, 8201, 337830, 257374, 155532,
    264395, 392687, 238287, 312107, 165303, 128347, 380872, 207599, 234463, 328745, 162776,
    384049, 108211, 412312, 402641, 314313, 317014, 99966, 427508, 334788, 174697, 174707, 185019]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [93951, 48813, 69659, 233547, 100793, 38795, 235276, 199422, 48502, 78861, 43623, 150257, 499,
    94127, 94175, 112203, 217556, 46045, 64038, 44627, 109276, 772, 205493, 112091, 27788, 43676,
    129916, 226509, 311066, 247977, 79849, 108796, 196015, 30709, 199753, 28130, 64395, 45969,
    79736, 63218, 49358, 35873, 1361, 377863, 28336, 158125, 196131, 11697, 158296, 12102, 97486,
    96295, 12843, 163911, 408414, 67381, 13944, 158530, 226799, 115011, 81360, 112719, 346186,
    235309, 304469, 278170, 73642, 4769, 200567, 43282, 3583, 181612, 18142, 166070, 98945,
    418371, 75074, 318204, 343978, 309990, 316511, 307100, 287395, 361020, 184487]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [93951, 48143, 48813, 157742, 243476, 78861, 44627, 499, 94127, 26995, 112203, 69367, 109187,
    772, 42540, 327126, 107105, 150257, 27788, 293182, 247977, 108796, 49576, 36016, 4088, 43676,
    104298, 64395, 252755, 79736, 365071, 376002, 1361, 1398, 97335, 95150, 158125, 196131,
    199753, 11828, 124517, 54023, 28130, 81831, 103611, 163911, 13944, 72991, 212204, 181323,
    109800, 211977, 223398, 125265, 300133, 73642, 140779, 3583, 181612, 18142, 123486, 56233,
    112902, 229164, 224340, 98945, 306048, 299651, 391754, 318205, 186501, 8473, 59415, 364863,
    297220, 316511, 351296, 398094, 307100, 287395, 276766, 372087, 9879]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [48143, 48813, 243476, 38795, 100793, 199422, 235276, 48502, 43623, 112091, 64038, 217556, 772,
    44637, 34873, 150257, 46045, 109276, 34493, 247977, 108796, 176014, 45969, 226509, 311066,
    79849, 49358, 42778, 303041, 196015, 54023, 129916, 63218, 72839, 97486, 198556, 200291,
    362048, 35873, 1361, 12248, 30709, 44737, 269902, 115856, 168457, 28336, 158125, 196131,
    11697, 158296, 271515, 12843, 222786, 408414, 67381, 272751, 218221, 304228, 13064, 112719,
    235309, 81425, 95964, 53027, 292480, 338149, 5400, 73642, 65481, 4769, 98094, 144170, 273201,
    152847, 3581, 181604, 55527, 196922, 182996, 75084, 214397, 343978, 309990, 347385, 155472,
    316511, 307100]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [48143, 48813, 252726, 243484, 38795, 100793, 235276, 26995, 109187, 48479, 217556, 69874,
    44637, 166769, 46045, 109276, 34873, 45969, 327126, 27788, 199422, 107105, 34493, 49360,
    226509, 63218, 4088, 43676, 42778, 94622, 54023, 268130, 72839, 408414, 362048, 38575, 178919,
    49576, 12248, 44737, 115856, 45292, 35202, 125760, 199753, 187045, 128648, 222786, 12927,
    211824, 198556, 235309, 81425, 96683, 53027, 137215, 55740, 242374, 300133, 5400, 130805,
    363929, 144170, 55527, 18142, 30554, 98398, 97281, 194742, 393016, 98945, 75084, 346987,
    192465, 285835, 347385, 47562, 316511, 287395, 276766]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 34322, 34400, 63129, 157744, 105, 220089, 112235, 100780, 43589, 78942, 69367, 243484,
    34739, 10395, 53431, 79176, 310419, 227, 34447, 26849, 68234, 26883, 123076, 38924, 34420,
    100752, 109187, 43676, 44627, 397, 38869, 42766, 115415, 68245, 94837, 112121, 293748, 107781,
    111563, 260157, 279276, 107105, 249557, 193385, 198452, 68339, 303788, 221954, 284655, 293182,
    53515, 376002, 11864, 287317, 287355, 198487, 79495, 39419, 42592, 972, 45305, 70259, 166238,
    266658, 222498, 327126, 868, 177927, 241194, 189512, 80113, 258414, 42659, 53718, 12102,
    268083, 1524, 129993, 114823, 35117, 39126, 28372, 151023, 108382, 104547, 49576, 43915,
    198628, 109418, 160790, 101543, 36016, 12122, 28360, 79949, 28404, 39654, 158151, 268130,
    112497, 28095, 111847, 1698, 70647, 129529, 115745, 42731, 11126, 38099, 11042, 64162, 287235,
    95357, 49916, 1105, 124517, 272419, 161371, 269631, 80081, 97321, 28512, 125703, 49636,
    199770, 1238, 12010, 226554, 128638, 308924, 36077, 13443, 348772, 109663, 143039, 96245,
    101286, 81831, 151427, 243597, 200138, 209062, 331619, 236526, 109701, 2850, 166306, 302605,
    241001, 164120, 167304, 112397, 266893, 302503, 112936, 1907, 269650, 104795, 139376, 12774,
    80787, 71526, 353862, 103627, 292388, 198212, 158320, 261352, 299411, 12428, 167073, 62228,
    46365, 210991, 188434, 4088, 81414, 178008, 108754, 66980, 299011, 2346, 193926, 271521,
    109675, 248873, 30770, 228144, 68425, 40659, 325016, 233611, 142133, 148779, 348626, 364380,
    364393, 81259, 405396, 291635, 228341, 13823, 290125, 81947, 201019, 249719, 300600, 96327,
    13006, 101781, 177046, 189233, 169263, 166285, 82242, 151035, 357486, 285496, 49732, 37946,
    346245, 343933, 63350, 63371, 186684, 29744, 50632, 375274, 46892, 83095, 136784, 273390,
    186407, 268340, 123720, 129187, 190367, 112739, 143293, 170002, 170041, 250443, 188348,
    128931, 255905, 222989, 300133, 118057, 300489, 40282, 16801, 41038, 5446, 40330, 310249,
    16918, 84839, 73764, 83614, 295024, 64197, 127129, 164640, 31480, 64228, 63392, 268430, 69049,
    248641, 15608, 241397, 312993, 337420, 3515, 123806, 98224, 350398, 304956, 171081, 143630,
    179951, 237192, 123435, 125428, 102317, 337392, 65727, 330361, 30382, 126379, 181612, 84127,
    18142, 48585, 346791, 30554, 85554, 30675, 348763, 74196, 74580, 261067, 72859, 104683,
    170736, 104974, 95963, 180850, 300445, 254953, 218248, 194125, 229677, 73286, 195847, 162158,
    130669, 14398, 181648, 74372, 294323, 82559, 357177, 143934, 127596, 113155, 196550, 268671,
    316153, 258470, 364426, 316171, 105435, 291366, 65413, 236676, 125265, 124749, 97932, 196199,
    16757, 280829, 15233, 164594, 130817, 72500, 66803, 68712, 15304, 334476, 67235, 73738,
    304813, 322794, 201253, 180732, 16948, 241361, 73835, 4559, 315731, 309089, 4641, 132098,
    4746, 334858, 31507, 46539, 38400, 17144, 102223, 132112, 83681, 169281, 41180, 315033,
    105737, 200569, 291688, 85016, 344170, 164357, 3430, 315107, 310264, 47033, 30284, 167602,
    229984, 364962, 361653, 181563, 109046, 291620, 201396, 240435, 331543, 250548, 261451,
    325310, 209384, 212121, 16109, 302659, 209393, 97153, 40500, 316182, 105215, 363939, 30499,
    17620, 143664, 84235, 334918, 181217, 330385, 303084, 267225, 97281, 180356, 43130, 218233,
    110096, 281675, 301903, 402660, 348518, 162205, 73530, 255417, 74509, 126214, 140779, 374443,
    15370, 221220, 48930, 272945, 320178, 41161, 177426, 210804, 16167, 311685, 426326, 273714,
    262429, 273729]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [196689, 190632, 218544, 18226, 392052, 409618, 402414, 375297, 149990, 426558, 273902, 364158,
    368343, 273931, 86150, 390753, 250943, 351133, 389164, 18448, 123980, 351695, 86195, 137856,
    213034, 182009, 218656, 392933, 237236, 286038, 254005, 190981, 237322, 410055, 223751,
    315802, 362533, 295440, 227009, 402731, 230250, 251009, 282948, 392953, 259113, 237467,
    237472, 421591, 5872, 341441, 365621, 365637, 221641, 375870, 268935, 305362, 325858, 316253,
    247877, 115203, 331847, 315204, 209830, 209870, 311295, 111718, 344476, 6285, 425528, 63841,
    248709, 396804, 142464, 65881, 234189, 133537, 348982, 334687, 393788, 319704, 114126, 267374,
    248323, 382719, 237733, 369156, 213706, 256458, 371623, 334689, 106188, 188742, 114190,
    327650, 223979, 208571, 333894, 207031, 312368, 202586, 358085, 259304, 133866, 20271, 365837,
    332193, 146222, 171962, 149654, 329749, 392868, 6850, 388393, 329763, 296184, 395959, 271146,
    417847, 87744, 229164, 128993, 274846, 20613, 32603, 127976, 323452, 362754, 361448, 182855,
    98945, 364492, 114277, 318117, 20767, 330464, 364502, 227208, 199002, 230954, 219200, 164851,
    248401, 20957, 227249, 418776, 182997, 251599, 183019, 256676, 321503, 299651, 403298, 110685,
    371684, 316383, 102667, 354072, 245341, 255204, 335262, 75353, 296543, 7315, 313702, 7356,
    347872, 88472, 345054, 364637, 259200, 287113, 168715, 154446, 41744, 362971, 334713, 345154,
    220934, 210116, 336238, 267472, 154645, 347048, 202901, 202975, 323900, 360666, 369865,
    231567, 428225, 348206, 364716, 411465, 364732, 257129, 289221, 214702, 334762, 267511, 58910,
    382805, 165147, 364751, 296805, 275630, 364752, 245680, 367134, 376600, 279951, 33288, 296905,
    259668, 260342, 203306, 225032, 415471, 332794, 225057, 317184, 328309, 313925, 76034, 303008,
    22602, 249901, 120302, 394801, 354231, 128132, 428535, 195638, 120336, 378394, 363259, 275942,
    375336, 330086, 364822, 353010, 240060, 22857, 404505, 429629, 238054, 187946, 184071, 238097,
    316483, 364835, 297115, 278523, 392328, 283941, 23055, 173795, 364863, 347969, 399124, 393189,
    215447, 163508, 215496, 8623, 90345, 45013, 314175, 45680, 287395, 128351, 329881, 240909,
    393226, 339233, 343266, 276237, 215644, 246104, 249184, 195014, 41921, 238508, 184355, 192904,
    215706, 51734, 174110, 234446, 174114, 316837, 368976, 23631, 33529, 60106, 215738, 215752,
    257497, 321068, 99703, 370194, 192980, 366372, 395016, 328745, 178640, 393253, 391946, 187373,
    403560, 41995, 215895, 384049, 373197, 421851, 318728, 215978, 63874, 297483, 121277, 303469,
    425314, 207746, 393356, 60431, 361888, 393361, 347697, 48403, 340596, 399262, 425442, 232446,
    91457, 156538, 232485, 317014, 179881, 430365, 9727, 384180, 354909, 99979, 204344, 60668,
    156604, 371504, 184966, 184981, 259552, 100038, 9879, 174697, 403666, 333302]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43, 285602, 9955, 100643, 34346, 34395, 157742, 93932, 100633, 269597, 34505, 48813, 93971,
    10003, 94228, 104048, 193316, 42540, 37654, 64448, 26939, 26752, 49255, 94081, 260267, 269869,
    94127, 107829, 78948, 69803, 94048, 27788, 199448, 303752, 124464, 34684, 78926, 157810,
    126932, 49288, 157945, 111537, 178919, 161218, 123060, 103036, 52613, 107168, 112149, 114849,
    104298, 10473, 486, 303832, 70080, 298971, 195795, 199457, 188158, 79378, 39202, 70107, 53536,
    229272, 179225, 10779, 222010, 319325, 66918, 64038, 39504, 266524, 112203, 272401, 217604,
    109254, 179927, 180209, 308859, 115453, 158905, 114875, 312841, 160746, 335144, 53608, 294016,
    64789, 150853, 80156, 40565, 330146, 150786, 261048, 300278, 266506, 166003, 268255, 94661,
    150529, 252755, 217585, 112049, 150950, 125632, 80361, 95150, 36002, 11828, 115760, 44105,
    1744, 42974, 317048, 208717, 43831, 40090, 287209, 104425, 158372, 199753, 28544, 185745,
    29400, 185795, 322557, 43994, 14411, 293665, 4852, 293949, 49892, 70780, 1262, 53844, 260868,
    310441, 1652, 294281, 2322, 304124, 130304, 96213, 124959, 253728, 12377, 344032, 200950,
    271515, 211788, 117405, 36251, 294443, 279605, 169686, 29665, 209138, 82975, 82145, 44217,
    71946, 294521, 147676, 294532, 273019, 101984, 239870, 294346, 412968, 50795, 131921, 212542,
    236709, 4336, 344126, 185992, 222283, 105604, 152559, 117081, 28646, 82695, 161023, 36629,
    309208, 129374, 49886, 95620, 53806, 45391, 28703, 280388, 12162, 108304, 130110, 293230,
    62138, 210969, 140079, 304191, 268112, 142928, 277908, 45312, 35339, 250651, 346708, 97505,
    55611, 178127, 270911, 338082, 72991, 44194, 346190, 82311, 256090, 46907, 178134, 167430,
    178271, 15157, 211956, 48548, 143941, 5390, 181401, 261630, 165886, 304492, 73642, 127648,
    73685, 287221, 218318, 175947, 159345, 31362, 311463, 126295, 164319, 304876, 4809, 143506,
    153337, 188534, 131113, 187630, 98104, 375464, 301994, 85026, 83822, 113411, 259080, 201444,
    302563, 141042, 131487, 153037, 97217, 67628, 5284, 97257, 84316, 168974, 138887, 198790,
    292542, 300748, 171392, 118212, 282813, 44396, 248673, 118365, 148055, 285015, 362633, 221622,
    113890, 274223, 182267, 391672, 305613, 351711, 224335, 377843, 87820, 198264, 352536, 393016,
    372752, 330832, 315339, 418789, 391754, 183063, 313637, 320940, 315861, 416494, 119606, 32887,
    315985, 335009, 408270, 162574, 402313, 7973, 397079, 225088, 313992, 360812, 332850, 22797,
    336338, 301151, 307029, 184140, 342052, 351296, 398094, 242637, 192667, 376777, 121005,
    155734, 155767, 429140, 99713, 204227, 185019]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [81, 27263, 69659, 100697, 37543, 161391, 235277, 38887, 78861, 150257, 46038, 199420, 300189,
    43922, 108796, 69870, 311429, 402481, 10936, 129780, 289969, 220339, 80243, 499, 53636, 28130,
    189560, 111535, 287375, 79736, 186903, 255899, 223006, 108735, 37740, 320560, 27892, 10736,
    95321, 35056, 34849, 12334, 196131, 158296, 34965, 189294, 43172, 117778, 4700, 55919, 44324,
    34518, 34656, 163747, 303795, 368869, 35027, 101085, 196121, 63681, 11037, 79631, 28421,
    13415, 13432, 294048, 240487, 97433, 320455, 2659, 54344, 312178, 13944, 50488, 322565,
    212204, 40801, 95600, 278146, 181415, 241309, 105588, 368312, 105647, 229740, 4870, 309145,
    304645, 18179, 423933, 432077, 224398, 420246, 416455, 425841, 426478, 332812, 173456, 301101,
    59415, 307100, 194912, 366470]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [108707, 48213, 27263, 239547, 37543, 161391, 45185, 235277, 46038, 78861, 150257, 150244,
    199420, 27423, 282296, 266477, 285, 300189, 115903, 108796, 43857, 142111, 27804, 402481,
    10491, 157826, 37740, 290980, 10936, 289969, 220343, 211824, 223006, 34518, 44557, 138733,
    303795, 368869, 95321, 35056, 34849, 12334, 94622, 123244, 196131, 39446, 13415, 375453,
    189294, 2252, 43172, 44326, 163747, 320560, 27892, 80510, 1398, 101085, 71091, 125760, 63681,
    11037, 79631, 205691, 34965, 80243, 116119, 112416, 166019, 12844, 114996, 28816, 107339,
    322710, 36315, 40801, 175933, 181415, 291673, 50988, 368312, 248039, 105647, 4870, 309147,
    301971, 105232, 330001, 18179, 317881, 171289, 86405, 5844, 402760, 432077, 32643, 318173,
    416455, 318205, 8037, 173456, 59415, 366470]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [93891, 69659, 53447, 161391, 34493, 150244, 125531, 108796, 26636, 402481, 78861, 10036, 69870,
    79451, 28130, 189560, 129780, 287375, 94763, 150257, 499, 311429, 37740, 320560, 111535,
    44557, 35056, 1398, 97335, 94622, 196131, 43922, 158296, 80174, 116119, 127512, 159091,
    211824, 181415, 55919, 44326, 35027, 196121, 158252, 125760, 79627, 48616, 160800, 286170,
    28421, 79736, 331692, 97433, 166019, 2659, 13944, 50488, 71870, 2914, 212463, 40801, 311584,
    198698, 15223, 144122, 4870, 309145, 36704, 4994, 97187, 317881, 171289, 365545, 86405,
    432077, 32643, 416455, 388468, 251611, 186501, 173456, 173752, 59415, 316511, 307100, 194912]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [93891, 108707, 48213, 235277, 34493, 239547, 37543, 161391, 125531, 150244, 199420, 300189,
    285, 26995, 142111, 10491, 128496, 94320, 42778, 289969, 179236, 157826, 111535, 287375,
    116119, 44557, 43857, 138733, 95331, 1101, 10936, 94622, 43922, 331692, 211824, 322710, 43172,
    223006, 34849, 196121, 125760, 266477, 11037, 79627, 205691, 150760, 63323, 39446, 13415,
    128648, 166019, 114996, 28816, 220506, 304239, 36315, 81425, 291019, 262039, 248287, 164269,
    96944, 144122, 143657, 330001, 171272, 86405, 432077, 424335, 318205, 194912, 234449, 385115,
    366470]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 9955, 108707, 100653, 48213, 37543, 157742, 100633, 34505, 48813, 269597, 64448, 26752,
    193316, 150244, 239547, 94228, 268024, 94048, 94081, 46038, 260689, 64468, 10491, 269869,
    94127, 103036, 142076, 111322, 285, 44557, 34684, 27788, 111545, 44576, 315968, 178919,
    199420, 69875, 235277, 94320, 157808, 126932, 26741, 285629, 150257, 78926, 123060, 10473,
    312790, 157826, 79400, 298971, 112149, 300189, 53608, 27423, 253609, 282314, 303832, 70080,
    228031, 368869, 109442, 142111, 64061, 79251, 195219, 125587, 27892, 115453, 280388, 266524,
    335144, 303104, 180209, 199457, 179236, 112049, 138733, 27804, 64613, 11828, 252755, 80156,
    217632, 128496, 179225, 44767, 28703, 289969, 189481, 42974, 266506, 125681, 312841, 40565,
    193481, 161811, 43831, 70107, 10779, 35084, 150760, 319325, 315696, 27937, 63280, 199753,
    53806, 63323, 95534, 94661, 109464, 39446, 139954, 303795, 294016, 80510, 150950, 290980,
    260868, 142162, 158905, 30721, 125760, 286832, 79627, 68535, 71014, 70857, 217585, 112416,
    270064, 43857, 72783, 129971, 1592, 34849, 10936, 63277, 94622, 266477, 11037, 45391, 115760,
    44104, 235289, 294281, 304124, 80704, 304191, 247117, 206266, 250287, 44194, 39744, 255670,
    255715, 223006, 105555, 159363, 132231, 153044, 35018, 293949, 104425, 28050, 150786, 49892,
    64869, 80561, 95331, 80361, 38989, 185745, 13415, 222717, 3826, 375453, 128646, 151392, 45312,
    200950, 271515, 114996, 211788, 285693, 36251, 112680, 71715, 211824, 198516, 211842, 322710,
    294479, 338082, 178789, 161922, 117445, 82311, 14411, 159242, 241244, 107404, 178272, 176135,
    262039, 211977, 412968, 236838, 304482, 218318, 50934, 344126, 222283, 16890, 107160, 50988,
    368312, 31451, 17035, 17208, 301971, 161023, 179578, 151946, 151961, 41186, 161631, 143657,
    144539, 137667, 206174, 105232, 153065, 313150, 294000, 53998, 150853, 310441, 107966, 300278,
    28544, 61771, 200791, 357752, 222042, 130110, 293230, 124959, 322520, 314956, 12712, 211061,
    320596, 1953, 158973, 111371, 277908, 36239, 185795, 166019, 35339, 163088, 272727, 13834,
    55611, 160831, 400381, 2786, 36277, 220510, 304239, 270911, 315712, 329647, 36315, 177404,
    71384, 2963, 95886, 81425, 211934, 162105, 178963, 273019, 389400, 239870, 151670, 226919,
    175933, 248287, 3067, 282669, 43172, 143941, 50795, 96918, 261630, 116951, 376081, 244070,
    73642, 29991, 180716, 61967, 105604, 291673, 197661, 36567, 35732, 126295, 164305, 304876,
    143506, 153337, 131113, 132171, 187630, 82695, 36629, 375464, 85026, 40384, 16136, 38527,
    294370, 110344, 102335, 294385, 123468, 367117, 141042, 30574, 107565, 168974, 330001, 418641,
    300748, 331734, 250893, 171447, 248673, 102444, 410974, 86405, 341422, 320805, 425113, 113890,
    310952, 274231, 390558, 331861, 415953, 323130, 182267, 432077, 391672, 36959, 423201, 141406,
    182794, 172110, 429259, 87820, 36979, 327811, 159680, 363902, 296272, 234316, 358343, 231055,
    418797, 253216, 318205, 119280, 306284, 7153, 183063, 249808, 335293, 355953, 397081, 8037,
    192438, 257212, 349354, 89868, 360840, 22797, 302210, 428605, 257334, 336393, 285840, 315915,
    427168, 357061, 353191, 155734, 23504, 393243, 412600, 114604, 335065, 174275, 297376, 204227,
    333225, 417793, 166751, 307831]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [34395, 285602, 93932, 10003, 69673, 93971, 69737, 27138, 49255, 124464, 78948, 303752, 260267,
    107092, 107835, 107168, 37654, 103063, 52613, 282296, 115903, 78861, 69803, 293762, 195795,
    317048, 160746, 43635, 71091, 66918, 161218, 104089, 303769, 179927, 53536, 123244, 43923,
    39557, 222010, 330146, 302320, 236709, 4852, 147512, 34518, 64491, 64038, 39504, 1262, 64789,
    299112, 101085, 63681, 188315, 42911, 128774, 189294, 107339, 217668, 294521, 72308, 178134,
    212542, 4336, 316710, 185992, 31362, 105647, 28646, 4870, 98104, 139168, 302561, 295408,
    362633, 274223, 149595, 235803, 67779, 235059, 332850, 376777]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [93891, 102994, 66776, 69673, 69737, 53452, 78948, 93971, 107092, 124464, 69788, 195245, 26995,
    34620, 37654, 293770, 64038, 282296, 104089, 94941, 100663, 222010, 301592, 161218, 179927,
    49886, 71091, 43923, 266641, 39319, 81932, 302320, 4852, 147512, 45185, 64491, 267658, 368545,
    1262, 101085, 158125, 123244, 63681, 12163, 39557, 221089, 304175, 253875, 300373, 42911,
    128774, 300585, 81964, 361565, 72366, 50741, 143451, 28646, 302561, 62083, 295408, 149595,
    235803, 133848, 274881, 254380, 235583, 317480, 316784, 235059, 337740, 297667, 189424]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [93891, 34395, 285602, 10003, 66776, 241183, 93971, 78948, 69788, 66918, 260267, 42778, 104450,
    94941, 26995, 53536, 1101, 301592, 161218, 68278, 179927, 308859, 266598, 983, 331692, 250177,
    117405, 81932, 294521, 72366, 4852, 267658, 49886, 1262, 208247, 49941, 160746, 140079,
    250617, 344032, 273326, 72308, 178134, 144104, 28646, 98104, 139168, 302563, 125297, 171392,
    326536, 295408, 362632, 41726, 235583, 317480, 332850, 385115, 385295]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [93891, 102994, 66776, 10003, 69673, 53452, 279562, 61678, 69788, 195245, 34620, 26995, 104089,
    42778, 293770, 100663, 301592, 1101, 266641, 68278, 70779, 12163, 266598, 150680, 243543,
    39319, 54264, 81932, 115970, 180876, 302320, 242434, 72366, 4852, 147512, 49886, 158125,
    123244, 101088, 208247, 39557, 127493, 369120, 81769, 253875, 250177, 300373, 128774, 81964,
    361565, 273326, 178134, 300464, 143451, 284887, 98104, 287456, 302561, 186737, 362632, 235803,
    383211, 235583, 183373, 317480, 316784, 9206, 297757]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [93891, 100643, 166769, 34395, 34346, 100633, 26636, 48813, 93971, 10003, 111816, 241183, 34493,
    64448, 260267, 94228, 157945, 269869, 26939, 78948, 150244, 125131, 26816, 27788, 10473,
    123061, 34938, 272000, 125531, 111545, 44557, 161218, 26995, 26741, 112149, 248571, 64579,
    27206, 302466, 249500, 286170, 115574, 243161, 49360, 125550, 79309, 104259, 53608, 199518,
    210739, 42778, 308859, 150564, 70107, 189560, 150410, 217604, 150545, 34545, 301762, 104450,
    139954, 287375, 217632, 43857, 45292, 199548, 150529, 252755, 317530, 40565, 217585, 1101,
    211517, 150527, 80174, 100932, 228038, 272033, 64869, 357214, 317048, 208520, 136320, 44665,
    196121, 95620, 48616, 266598, 82062, 294016, 12325, 94622, 43922, 45391, 28703, 44805, 200791,
    35339, 211704, 13975, 151461, 97310, 101005, 49892, 1262, 42640, 266473, 36002, 38120, 107289,
    127493, 321267, 272512, 196564, 190326, 199811, 138768, 13579, 127510, 128648, 166019, 45459,
    211824, 162059, 346186, 84459, 48631, 164269, 4809, 98104, 56233, 125760, 205695, 1218,
    285726, 294281, 250617, 344036, 55624, 36260, 360415, 2050, 101366, 200215, 2914, 359703,
    304015, 104922, 273326, 36461, 293665, 131867, 83429, 412968, 198698, 165886, 101469, 130805,
    55042, 218318, 144122, 194285, 316573, 4852, 132171, 187630, 110248, 36629, 113411, 31617,
    309208, 393428, 62393, 361643, 15884, 132403, 229843, 96060, 97073, 103828, 331337, 39824,
    201444, 74564, 84316, 28258, 369134, 116639, 293226, 124959, 322520, 97442, 142932, 179351,
    14779, 211788, 35507, 112695, 198674, 200226, 304246, 163402, 360505, 268585, 291019, 31143,
    72308, 178134, 95978, 15157, 273080, 137215, 211956, 48548, 248287, 129346, 3067, 50795,
    181401, 84728, 255754, 304492, 376081, 212538, 149076, 408428, 164305, 67534, 280534, 250693,
    170470, 143506, 153337, 193807, 131113, 49011, 36704, 259080, 110273, 403223, 187532, 123823,
    62482, 132680, 158848, 73982, 139168, 123468, 141042, 376097, 346829, 5191, 102358, 330001,
    149421, 144655, 393679, 326536, 86405, 177892, 394473, 201998, 145528, 313434, 305613, 393481,
    244937, 319743, 251399, 389615, 383748, 133872, 98849, 210014, 219069, 327768, 230801, 141406,
    20502, 224335, 377843, 390878, 357281, 198266, 352536, 361664, 365103, 363902, 361319, 291081,
    87989, 162514, 251611, 214369, 365353, 418797, 391754, 253216, 318205, 214451, 224779, 154456,
    231443, 172815, 192155, 172821, 402313, 345290, 154678, 119850, 345346, 406113, 390961,
    388564, 360730, 59123, 7973, 317480, 203288, 264249, 51539, 120177, 257212, 339041, 313968,
    309897, 360812, 332838, 120489, 22821, 365000, 8473, 418366, 336366, 243039, 238287, 59618,
    395005, 242637, 194912, 60012, 198134, 215833, 365177, 278625, 203947, 246275, 47708, 114664,
    225496, 156445, 363865, 385115, 286504, 276766, 99966, 204331, 347814, 174707, 185019]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [49204, 35, 48213, 157742, 9954, 93932, 53447, 107829, 78926, 157826, 79451, 70080, 104298,
    166003, 193316, 94048, 320560, 180224, 94127, 272303, 310732, 104094, 229264, 158252, 95150,
    286019, 178919, 69870, 335144, 365071, 486, 179927, 158424, 29299, 28130, 94763, 43994, 39504,
    61706, 125632, 260868, 70967, 150760, 12162, 54023, 1744, 43831, 271515, 117405, 71870, 82311,
    14411, 15223, 127648, 15771, 129374, 199457, 35056, 80501, 70780, 150950, 150853, 158905,
    300278, 199753, 160800, 63323, 271379, 260897, 160746, 200950, 322557, 36251, 159091, 29665,
    209138, 82975, 270911, 50488, 209510, 54475, 236605, 46907, 40801, 294532, 226921, 131899,
    5390, 131921, 261630, 73642, 287221, 28646, 188534, 309038, 82695, 161023, 44326, 83822, 4994,
    131469, 123486, 153037, 67628, 168974, 87820, 296381, 388468, 283632, 106450, 173449, 22797,
    173752, 285842, 59415, 66748, 392342, 351296, 398094, 340548, 234463, 99713, 90957, 176583,
    166751]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 108705, 157742, 48213, 9955, 34505, 269597, 26752, 104048, 94081, 285, 199420, 78926,
    94048, 157808, 157826, 103036, 104298, 70080, 10779, 193316, 94127, 142111, 195219, 150853,
    179236, 178919, 179927, 158252, 193481, 268255, 260868, 63277, 94661, 138733, 303832, 150786,
    150950, 158905, 95150, 12162, 42974, 335144, 130304, 185795, 322710, 94320, 64789, 125632,
    142162, 95331, 199753, 286832, 150760, 63323, 109464, 2323, 151392, 200967, 271515, 189289,
    82311, 262039, 43172, 301971, 161023, 112853, 310441, 300278, 115760, 44105, 287455, 43831,
    130086, 62138, 210969, 211061, 270064, 200950, 114996, 104664, 36251, 220506, 29665, 209138,
    2154, 270911, 272771, 329647, 36315, 2963, 81425, 113110, 153129, 46907, 14411, 226921,
    176135, 282669, 211977, 143941, 83420, 282703, 261630, 73642, 50934, 304876, 96944, 28646,
    82695, 85026, 294370, 143657, 250585, 168974, 125297, 198790, 300748, 282813, 410974, 380331,
    432077, 391672, 87820, 198305, 315339, 183063, 7171, 335009, 22797, 285840, 184140, 392342,
    342052, 351296, 398094, 289543, 375062, 265031, 366470, 340788, 166751, 361216]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49204, 66316, 107766, 252726, 9954, 93932, 45775, 53447, 79451, 157842, 260719, 26731, 70138,
    193316, 69874, 94048, 70080, 310732, 180224, 11882, 49240, 272303, 27936, 286019, 94763,
    199364, 38855, 107872, 222460, 158252, 80209, 268076, 486, 69870, 70780, 125632, 115864,
    95150, 12162, 54023, 29299, 222786, 209510, 61706, 44737, 35202, 229069, 158100, 101088,
    160800, 63323, 271379, 187045, 361624, 200948, 50488, 44217, 81425, 279933, 144170, 18148,
    117909, 48479, 80501, 150950, 128706, 103518, 63277, 199753, 150760, 160746, 159091, 272771,
    44194, 304388, 153129, 46907, 44891, 226921, 55740, 131921, 261630, 363929, 96944, 28646,
    309038, 113404, 15765, 132425, 153531, 16063, 129519, 105169, 17575, 38066, 126410, 112853,
    194360, 74152, 87820, 393016, 388468, 359383, 291917, 402183, 173449, 283788, 360774, 173752,
    66748, 369955, 392342, 395048, 234463, 90957, 176583, 179047, 361216]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [111266, 108705, 48213, 9955, 252726, 26752, 48162, 199364, 301592, 253597, 48502, 70080,
    260719, 104094, 195219, 142043, 61678, 293192, 180224, 157826, 34776, 69874, 27474, 571,
    39294, 70019, 303832, 281595, 1034, 179236, 175725, 61611, 125579, 95331, 115799, 222786,
    178919, 61706, 142162, 163885, 286832, 42974, 240480, 94320, 66359, 35202, 101088, 54023,
    94809, 293957, 335144, 62138, 151392, 250651, 114996, 104664, 83365, 96944, 171016, 126410,
    150786, 35056, 158010, 261031, 80527, 209419, 63277, 115912, 63323, 271379, 94661, 784,
    130086, 304125, 116060, 149049, 200024, 149127, 54108, 196487, 294130, 304168, 80704, 270064,
    180491, 361624, 200967, 189289, 81932, 36251, 273347, 143785, 262039, 294340, 50934, 279933,
    144170, 301971, 83823, 14586, 190490, 181543, 361425, 206737, 132450, 47120, 144391, 153531,
    63654, 16230, 186737, 112853, 152101, 125297, 207298, 296241, 360575, 234316, 374827, 332570,
    374945, 402561, 264129, 203235]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38c0 : List Nat :=
  [93891, 9955, 108705, 48213, 100633, 269597, 10003, 64448, 26752, 260719, 239547, 150244, 219,
    69788, 269869, 26960, 100663, 111322, 10491, 48502, 94081, 142043, 279562, 26816, 301592,
    157808, 142076, 285629, 285, 125531, 157945, 142063, 111545, 44557, 199420, 94320, 78926,
    147111, 61611, 61678, 26741, 157826, 42674, 63985, 44015, 112149, 26995, 300189, 205609,
    70019, 228031, 68278, 27474, 142111, 147124, 361392, 571, 199518, 195219, 150564, 335144,
    53608, 249500, 150582, 43831, 169467, 303832, 784, 139954, 179236, 150545, 66359, 49360,
    211519, 293957, 43857, 42778, 301762, 189481, 139366, 80174, 95069, 115632, 115655, 1101,
    286832, 42974, 109464, 252755, 222528, 290856, 125579, 142162, 95331, 128730, 266598, 357214,
    1034, 243543, 315696, 27937, 150768, 266477, 101088, 287973, 104425, 35084, 45292, 163827,
    63277, 63280, 158905, 150760, 63323, 95534, 94661, 235289, 130304, 124655, 211824, 294000,
    49886, 80561, 290980, 95218, 150853, 94622, 80224, 163885, 115912, 284659, 294281, 272512,
    322520, 240480, 80704, 254922, 270064, 127510, 151392, 206337, 178825, 81932, 250287, 82097,
    82138, 128784, 233659, 82311, 242434, 72366, 83365, 98104, 181543, 117146, 313150, 267658,
    150786, 294016, 101005, 44665, 147229, 70801, 142806, 49941, 64395, 200791, 2323, 357752,
    12643, 112416, 222717, 272584, 206266, 375453, 250177, 45312, 36239, 189289, 250651, 114996,
    67375, 206427, 112695, 400881, 322710, 82082, 317590, 200215, 315712, 36315, 178789, 71946,
    81425, 211934, 17839, 97692, 233862, 273368, 46907, 180876, 72308, 127580, 241244, 84556,
    151670, 176135, 55762, 262039, 43172, 83429, 212521, 412968, 374603, 166860, 55042, 50934,
    96944, 279933, 4833, 301971, 370683, 151946, 151961, 132231, 148795, 41186, 287456, 152000,
    178373, 179395, 361643, 190490, 170534, 325062, 62419, 41233, 31740, 61986, 158848, 294370,
    143657, 144539, 16230, 30574, 346829, 5191, 112853, 152101, 240524, 42640, 115864, 70879,
    125760, 1671, 208247, 130086, 369120, 116060, 149049, 200024, 36112, 124959, 12712, 81769,
    327168, 3848, 142932, 35323, 128648, 180491, 81183, 200948, 229300, 13792, 36251, 13834,
    55611, 400381, 282507, 198674, 239573, 220506, 53004, 338082, 177404, 95886, 212449, 273333,
    291019, 281015, 31143, 74353, 153129, 226872, 178134, 14411, 131702, 44248, 102047, 239870,
    55714, 48548, 226629, 129346, 3067, 282669, 211977, 131867, 194172, 268678, 65059, 45533,
    65078, 311585, 282703, 262076, 84728, 241282, 101469, 166296, 376081, 164305, 46515, 304878,
    144122, 194285, 189890, 170487, 36613, 4852, 132171, 267121, 375464, 190474, 212403, 15884,
    273537, 171016, 334597, 361425, 144341, 96060, 273566, 171040, 132450, 294683, 47120, 144391,
    55439, 97073, 237224, 153531, 62482, 132680, 38527, 105169, 161631, 110336, 117909, 50335,
    294415, 123486, 186737, 158895, 316732, 330001, 125297, 198790, 295255, 311222, 230175,
    362431, 171447, 400945, 118305, 98580, 86405, 133241, 118506, 362632, 292619, 368413, 145528,
    57120, 87172, 323175, 87200, 393827, 389589, 207001, 337495, 224025, 145963, 251399, 389615,
    36959, 327768, 230801, 182720, 372747, 421095, 198266, 36979, 172234, 377342, 363902, 234316,
    214397, 418797, 318205, 119280, 327943, 183059, 41726, 235583, 332550, 332570, 374945, 126685,
    183630, 119850, 347134, 154866, 203235, 346409, 173174, 317480, 203288, 264249, 347234,
    257212, 391832, 285120, 215115, 348455, 360796, 332838, 227395, 219419, 89868, 360840, 22797,
    364992, 428605, 339186, 336393, 285840, 59455, 388608]
private theorem eq38c0 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -3, 4) (1, 1, 0)
  c38c0 = m38c0 := by decide +kernel
private noncomputable def c38c450 : List Nat :=
  [343253, 174161, 376796, 9206, 215772, 328764, 184524, 335065, 297419, 321112, 433523, 311558,
    166641, 174353, 184698, 114664, 225496, 91355, 385115, 433358, 276752, 156573, 366470, 284149,
    417793, 385295, 185019]
private theorem eq38c450 : m38c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -3, 4) (1, 1,
  0) c38c450 = m38 := by decide +kernel
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -3, 4) (1, 1, 0)
  (c38c0 ++ c38c450) = m38 := (fastChain eq38c0 eq38c450)
private noncomputable def c39 : List Nat :=
  [35, 34395, 100653, 157742, 34505, 166769, 104048, 94228, 34493, 26939, 241183, 94048, 123060,
    69875, 93971, 78948, 10473, 48813, 94127, 217632, 217604, 66918, 178919, 103036, 10779,
    161218, 308859, 1262, 128496, 27788, 70107, 199457, 64869, 140030, 104450, 199548, 287375,
    193481, 70080, 34849, 10936, 289969, 983, 294246, 138733, 303795, 79627, 187045, 150529,
    217585, 112049, 127493, 185795, 198516, 178272, 140722, 268255, 1592, 95620, 300274, 95150,
    11828, 28703, 71014, 250617, 344032, 35339, 13734, 211788, 285693, 71715, 82975, 294479,
    44194, 39744, 273019, 107404, 226919, 143941, 50795, 181401, 73642, 218318, 284887, 67534,
    4809, 143506, 131113, 187630, 161023, 40384, 201444, 102335, 123468, 141042, 105232, 300748,
    326536, 322924, 352536, 128080, 253216, 197056, 358605, 243039, 184140, 194912, 289543,
    204331, 166751]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [26664, 102994, 100653, 34505, 66776, 104048, 157742, 48162, 35173, 293770, 49303, 69875,
    150257, 94228, 195245, 53452, 79008, 157842, 123060, 199364, 10473, 193316, 103394, 69673,
    136228, 103036, 48813, 63102, 125131, 385419, 27717, 125550, 70080, 70107, 64869, 79627,
    268024, 45806, 148687, 27804, 35018, 112049, 44576, 138733, 80510, 44767, 28437, 151097,
    147512, 303795, 10779, 28466, 70779, 209417, 34849, 140030, 30721, 68535, 70857, 260906,
    198516, 140722, 105232, 199457, 293949, 268255, 1507, 107966, 11828, 28703, 48618, 44104,
    187045, 208783, 80279, 14720, 188315, 236723, 247117, 185795, 35339, 163088, 13734, 211788,
    71649, 285693, 81964, 160831, 36277, 82975, 361565, 180020, 71359, 71384, 39744, 273019,
    159242, 175933, 236838, 244066, 143451, 168670, 143506, 131113, 40384, 334193, 46614, 132403,
    126315, 131292, 325243, 17585, 294385, 29235, 123468, 244471, 322924, 285008, 383211, 133848,
    171938, 327811, 296272, 128080, 358343, 407940, 326772, 388556, 224953, 345346, 173089, 89245,
    313898, 22469, 243039, 174275, 176551, 336723, 166751]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [111266, 104048, 26636, 94228, 252724, 166769, 284596, 34493, 34505, 208658, 199364, 157842,
    48162, 136228, 10473, 69875, 37575, 330320, 1262, 48813, 53452, 293192, 385419, 94934, 199548,
    125550, 70107, 61706, 125131, 123061, 272000, 79301, 243161, 39102, 253597, 158010, 373548,
    104450, 175725, 175762, 64869, 44767, 28437, 94809, 127493, 62138, 236731, 261332, 151097,
    201444, 261033, 209417, 35202, 270046, 1507, 54023, 260906, 187045, 304168, 282495, 35339,
    163088, 222786, 211788, 50434, 273347, 159242, 140722, 294340, 181401, 168670, 304518, 144170,
    15659, 132403, 17585, 5855, 251236, 133554, 222100, 374827, 231443, 220657, 345346]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [111266, 27, 69618, 78860, 166769, 26636, 34493, 100653, 34505, 199364, 208658, 157742, 48162,
    136228, 284596, 252724, 157842, 66776, 385419, 53452, 293192, 103394, 37575, 69875, 253597,
    123060, 79008, 138733, 272002, 49303, 373548, 175762, 175725, 303795, 70779, 70716, 80361,
    30721, 95279, 188315, 62138, 206388, 151097, 15659, 43342, 299071, 209417, 35202, 1507, 11067,
    1154, 44767, 39553, 187045, 28437, 189586, 314956, 304168, 236731, 282495, 163088, 222786,
    285693, 49750, 140722, 281033, 84974, 250693, 144170, 110248, 83851, 304939, 250717, 325243,
    201444, 105232, 326536, 285008, 5855, 211229, 7059, 128080, 358343, 173089]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [49204, 93891, 48143, 9954, 100780, 48817, 48479, 10050, 270368, 42572, 78948, 157842, 161799,
    150244, 260711, 243484, 311019, 48502, 27124, 100793, 46045, 53409, 107872, 108735, 157808,
    142063, 79032, 93986, 389, 34545, 34447, 529, 68232, 68245, 34560, 94839, 104094, 310732,
    236137, 129455, 375971, 37704, 48204, 11642, 272303, 327115, 109276, 27448, 103202, 95065,
    259166, 45257, 45969, 150529, 316027, 49526, 211492, 288007, 27762, 272382, 11213, 161345,
    79765, 229286, 217585, 247977, 70377, 63218, 49149, 115692, 123111, 34824, 27726, 54008,
    44685, 11988, 44737, 70801, 208197, 64940, 44805, 279583, 108368, 1141, 48616, 70647, 61706,
    282188, 46122, 124589, 70522, 74273, 271379, 176012, 101543, 80501, 299314, 80613, 11166,
    28095, 269902, 35080, 70967, 136611, 12162, 161375, 196131, 189545, 199774, 28699, 1238,
    261031, 12248, 28543, 142163, 129993, 272419, 70632, 64162, 158100, 1834, 1196, 28258, 280976,
    36207, 112986, 197590, 14791, 50444, 346245, 261332, 206427, 286176, 28978, 101869, 272835,
    302542, 31045, 103759, 27936, 327144, 45459, 261522, 373825, 81220, 13735, 46334, 327164,
    408414, 54120, 14829, 206438, 201625, 201642, 223236, 209080, 112695, 186684, 198674, 220165,
    82138, 30927, 243758, 50529, 261228, 185911, 304246, 287797, 14077, 4088, 346186, 81425,
    35637, 136988, 50104, 151505, 370670, 151522, 272200, 222868, 46412, 13280, 66530, 50155,
    81520, 82471, 103451, 73105, 36397, 13394, 81610, 178073, 180809, 72839, 286201, 111894,
    104823, 271515, 114968, 180357, 304222, 2699, 12927, 272751, 104683, 209090, 36260, 12953,
    247993, 351841, 198556, 304228, 277948, 2908, 209510, 340945, 359703, 54460, 201138, 200291,
    104922, 123341, 269677, 13194, 270090, 376077, 151544, 209572, 243671, 12567, 96634, 302609,
    73121, 269693, 53027, 217832, 268340, 278124, 319469, 268671, 362048, 73420, 44261, 299559,
    5400, 153259, 129210, 50890, 181429, 50907, 55318, 123806, 102260, 233796, 312234, 304939,
    17378, 244138, 230021, 65727, 16063, 201428, 206146, 17533, 85376, 39824, 302677, 55527,
    17575, 72684, 144538, 48587, 85476, 132780, 30673, 262275, 278264, 320654, 280406, 169194,
    13064, 35594, 247756, 211559, 50603, 71494, 212449, 29893, 84429, 131679, 340979, 327275,
    162158, 151641, 322760, 329995, 302360, 82559, 83207, 212294, 290915, 362118, 151711, 31236,
    83286, 240580, 102087, 211962, 348079, 73396, 104993, 83394, 84631, 83420, 152423, 97911,
    50795, 65138, 162205, 84728, 255417, 166044, 40282, 116975, 40984, 40309, 278198, 285742,
    66570, 62350, 378145, 338174, 217896, 201344, 168650, 17122, 96944, 153337, 294849, 144170,
    335419, 132327, 273523, 365485, 152809, 15756, 31631, 18054, 15849, 98224, 109908, 190516,
    132425, 343469, 290837, 261805, 304952, 40437, 124993, 320675, 190306, 65260, 209373, 62454,
    244151, 226542, 55439, 98327, 147856, 250548, 85367, 206820, 117252, 212121, 270821, 152945,
    129519, 73982, 127664, 85452, 97170, 351952, 38066, 85533, 179955, 383030, 126410, 340808,
    101514, 347863, 189941, 31982, 243375, 194362, 128987, 97486, 199866, 326892, 40776, 179083,
    84459, 280802, 223357, 218250, 176111, 178272, 16634, 220559, 278146, 258470, 362076, 223398,
    124749, 392788, 164594, 16779, 212538, 4746, 105697, 168670, 316573, 152603, 169281, 176185,
    309038, 187630, 153347, 209653, 137494, 3483, 15771, 46635, 273680, 31701, 290040, 212667,
    140949, 206737, 378129, 153512, 41233, 123823, 331543, 278230, 187539, 270974, 103869, 201463,
    181193, 97187]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [5647, 334918, 102354, 98417, 283322, 198264, 393016, 20668, 361448, 291058, 362809, 230943,
    388417, 296241, 422994, 87870, 219199, 176249, 47404, 354040, 87989, 196922, 430190, 331143,
    98991, 418756, 311338, 182996, 75084, 172359, 288994, 306250, 214397, 191739, 365353, 224716,
    343978, 235318, 383881, 245316, 37100, 333954, 414260, 414276, 202797, 210103, 21553, 32945,
    267458, 220932, 283551, 336167, 245539, 178507, 7792, 384951, 332670, 192155, 363100, 202901,
    114419, 89017, 356050, 341845, 341865, 346454, 257046, 326026, 356071, 231633, 227932, 154706,
    224953, 214743, 367812, 386289, 419650, 89172, 293018, 89252, 431547, 33199, 275634, 166141,
    395362, 154948, 360730, 188850, 415742, 214918, 317480, 211288, 108634, 110867, 225008, 99254,
    114438, 258921, 225036, 38666, 394772, 411883, 363187, 296962, 366038, 377693, 354498, 89625,
    361244, 361258, 108155, 109119, 324119, 120372, 317317, 283788, 363235, 311872, 360788,
    275942, 306912, 285158, 89915, 228730, 44997, 247446, 215305, 397649, 228741, 228760, 342018,
    337694, 316049, 280925, 90257, 155472, 102739, 329847, 339780, 163508, 359829, 343253, 392687,
    316511, 238287, 363343, 329861, 360890, 281807, 238339, 363356, 241669, 328682, 395048,
    402910, 363912, 23884, 382303, 394000, 387240, 339390, 340571, 342390, 203994, 204006, 411134,
    326571, 377763, 330639, 24055, 33673, 121358, 388672, 342460, 412836, 382337, 368078, 342490,
    422749, 193220, 405598, 77126, 63916, 176583, 193268, 179047, 276730, 204227, 378575, 77188,
    340340, 42049, 361194, 91581, 385287, 257717, 363381, 284182, 363392, 187024, 60716, 363418,
    204386, 423896, 114768, 271224, 91711, 165576, 51810, 77558, 433517, 91800, 363443, 396552,
    326213, 134195, 314434, 265195, 246542, 126752, 47853, 24747, 406676, 317439, 342553, 219700,
    425371, 174826, 276926, 265232, 392127, 279711, 307975, 100153, 227557, 276938, 242885,
    411169, 185150, 228841, 241972, 241825, 257821, 385455, 407377, 42189, 363529, 265363, 299882,
    315958, 134582, 52008, 382425, 394069, 412446, 368148, 42305, 363572, 413810, 336945, 430225,
    242672, 279728, 394089, 246736, 138396, 314658, 350092, 278997, 233061, 185434, 363644,
    175240, 239092, 363660, 366893, 138522, 291222, 34058, 363670, 280716, 320023, 286632, 363692,
    25860, 425963, 334313, 122522, 394137, 234881, 141792, 325566, 141817, 394153, 93313, 412698,
    248556, 226191, 384483, 239351, 226256, 233343, 394188, 308688, 207979, 373441, 61339, 63035,
    127213, 239364, 277677, 34250, 363759, 363765, 363797, 106885, 26329, 122873, 363834, 175579,
    53351, 356693, 329548, 335389, 78572, 217437, 124393, 175611, 423490, 138701, 421249, 136158,
    427757, 302994, 129118, 331303, 371125, 52526, 129123, 243467, 300068, 205324, 241955]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [315669, 26617, 9980, 63128, 81, 93971, 26636, 34395, 34368, 10036, 10207, 38931, 10331, 94376,
    247940, 128466, 125120, 49240, 43623, 127365, 45775, 64038, 10080, 94339, 163747, 37645,
    106965, 161247, 38795, 161327, 34694, 486, 157947, 94400, 69335, 260746, 38855, 128573,
    208658, 312802, 189467, 402481, 193350, 123061, 27206, 64579, 42785, 317048, 180315, 303041,
    103173, 70132, 335473, 199422, 287317, 103268, 80102, 150665, 287367, 359955, 27289, 26868,
    70172, 222460, 109361, 280772, 11697, 80322, 217604, 45400, 37740, 311064, 107829, 235399,
    147215, 158372, 168457, 27534, 11723, 79849, 369471, 340876, 49358, 79603, 27432, 103518,
    11827, 44077, 208182, 260897, 270, 70837, 196121, 40548, 34873, 28050, 35834, 158207, 11150,
    158252, 28685, 109985, 112315, 95278, 129916, 189560, 29689, 292441, 29256, 11126, 35873,
    128706, 28336, 35242, 28368, 210952, 61813, 151035, 79973, 163773, 223207, 50488, 14960,
    209208, 209354, 108358, 28467, 42725, 35056, 158010, 35921, 43915, 12301, 52858, 291510,
    229069, 12017, 1817, 80393, 72786, 158140, 1208, 39632, 79540, 29299, 150933, 28446, 378292,
    12843, 243597, 377316, 52956, 101162, 222617, 159009, 3965, 43994, 218221, 38270, 169673,
    159091, 13006, 82086, 233682, 223594, 2256, 151205, 235714, 30930, 16447, 36342, 294100,
    277884, 35386, 83075, 17901, 341132, 147739, 83477, 223411, 123769, 363928, 159481, 15731,
    301853, 132352, 310274, 171011, 14668, 206797, 117218, 252952, 103836, 97153, 29212, 152994,
    74077, 220874, 201529, 322680, 45607, 1264, 199239, 290991, 42640, 115864, 95242, 300573,
    158296, 158419, 286170, 45312, 13689, 163997, 200132, 250650, 3935, 168890, 223583, 178099,
    261352, 241230, 187436, 109701, 13975, 163132, 2179, 62228, 39744, 210991, 167308, 178000,
    236605, 329629, 371559, 286213, 14239, 54933, 348670, 253550, 164238, 56298, 280378, 346739,
    304388, 341119, 292480, 17869, 127088, 303259, 179089, 270026, 45340, 151692, 226905, 152341,
    97848, 316153, 152373, 83362, 188348, 137250, 140406, 198698, 226680, 74456, 300350, 131929,
    83470, 300509, 343413, 304492, 164616, 176171, 16809, 335643, 351657, 206042, 284896, 261705,
    36613, 270578, 143523, 105737, 144182, 312993, 15659, 152752, 300708, 177426, 138836, 152847,
    62393, 153447, 83914, 187532, 117871, 110328, 190543, 211037, 199952, 3581, 98339, 85415,
    40472, 363955, 261476, 194319, 67603, 54735, 72688, 159543, 363971, 131469, 364121, 141079,
    200752, 168956, 354974, 271427, 158888, 164815, 66638, 143733, 74268, 74678, 274860, 363989,
    411007, 164847, 411347, 404298, 397756, 88687, 254430, 267455, 58525, 210135, 108618, 183451,
    245556, 106356, 267495, 412147, 345265, 334029, 338850, 341814, 224891, 380678, 227375,
    192297, 126730, 173121, 343185, 412173, 275753, 264249, 210249, 192415, 413542, 183835,
    188190, 59334, 178553, 341925, 238013, 242238, 22837, 404505, 89957, 287305, 114484, 225322,
    358583, 173752, 343573, 309998, 245885, 418929, 367880, 23061, 403481, 243042, 420109, 184225,
    339969, 128347, 346156, 336724, 165416, 318764, 23986, 342416, 207746, 393356, 276630, 60355,
    47780, 174542, 196380, 91457, 24378, 99966, 77326, 307831, 91597, 358901, 417514, 336862,
    342729, 253723, 403813, 408004, 424506, 128424, 78211, 92463, 219881, 238854, 422984, 416189,
    141698, 161177, 366821, 290712, 290738, 93022, 52322, 366934, 93098, 52441, 277542, 354374,
    246933, 126902, 326338, 138608]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [267836, 69646, 100653, 34346, 78783, 66783, 69686, 42578, 10003, 69808, 93932, 69360, 193316,
    37536, 124416, 42540, 26939, 269869, 68980, 94274, 48151, 69751, 34604, 34905, 205427, 95256,
    150589, 52925, 109185, 222030, 308859, 196015, 250119, 300083, 104417, 294000, 70919, 169235,
    180224, 45275, 139949, 38382, 101984, 139121, 12309, 30709, 125632, 196106, 70540, 300274,
    150892, 63681, 38120, 127395, 330276, 280451, 239572, 2886, 189167, 2914, 127556, 82984,
    194074, 112719, 50557, 14185, 158181, 201711, 96597, 109751, 140694, 181648, 117639, 153211,
    218301, 55814, 259268, 4870, 309145, 153367, 271617, 53158, 17371, 177448, 229860, 144368,
    171092, 405329, 177125, 173478, 379578, 309910, 381088, 8558, 76735, 194912, 99782, 403782,
    374491, 412482, 373379, 409928, 414710]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 66316, 34346, 100643, 10003, 193316, 269869, 157744, 69808, 93932, 68980, 69870, 10213,
    69751, 79008, 235276, 42578, 109185, 150589, 94062, 42778, 10736, 286019, 94763, 52613, 94274,
    44637, 142077, 186668, 196015, 101005, 150993, 26939, 308859, 70780, 180224, 330276, 239572,
    36299, 294000, 49892, 1119, 300274, 158125, 63681, 38120, 110020, 52939, 193684, 209117,
    270911, 115011, 71853, 304015, 242334, 194074, 181648, 236791, 117639, 259268, 65481, 271617,
    139121, 84127, 152118, 224416, 367001, 76735, 194912, 265008, 246398, 317014, 315640]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [267836, 69646, 37520, 157744, 93962, 78783, 48461, 69686, 109169, 204, 124416, 42578, 34604,
    10213, 69751, 34493, 10167, 34905, 94200, 94274, 48151, 222030, 139869, 150589, 10159, 69780,
    109185, 79045, 400347, 53773, 52925, 68980, 139949, 34448, 68384, 237053, 38382, 65481, 94266,
    12309, 45223, 254480, 260958, 150768, 196106, 70540, 52867, 63681, 79967, 28273, 127405,
    185821, 330276, 319437, 280451, 239572, 2886, 116355, 242334, 112719, 50557, 14185, 158181,
    66497, 53009, 110084, 54976, 195694, 280476, 140694, 187160, 153211, 218301, 40259, 55814,
    139121, 53158, 153398, 273558, 229860, 171092, 205796, 84079, 167708, 405329, 390082, 329785,
    197171, 318830, 343850, 403782, 277109, 279069]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9937]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 34346, 93971, 10036, 26636, 193316, 34395, 157744, 10159, 10207, 199364, 10213, 125501,
    45775, 53431, 26741, 125531, 247940, 252726, 94339, 10331, 43676, 10367, 34493, 38855, 161327,
    26883, 44637, 189467, 310711, 64579, 27206, 70138, 302495, 42799, 80174, 160750, 53515, 35453,
    479, 199422, 360396, 123061, 317048, 287375, 217604, 11882, 222460, 42778, 27289, 100752,
    272002, 11723, 52613, 70172, 175762, 1119, 80113, 70365, 168457, 286170, 369471, 101005,
    49892, 79725, 208182, 79540, 294000, 42640, 196121, 40548, 68384, 189560, 151072, 11126,
    108754, 11150, 1262, 115864, 28226, 71058, 150782, 158252, 150993, 123521, 54023, 29299,
    222786, 35507, 243732, 3965, 2878, 2256, 164120, 128706, 161504, 94622, 147420, 229069, 36002,
    72786, 205695, 11254, 38120, 187045, 72803, 378292, 159003, 353862, 13689, 71607, 193556,
    277924, 299387, 176870, 116246, 193684, 163867, 38270, 159091, 63363, 109701, 13975, 315712,
    304015, 81379, 266994, 229469, 235714, 188131, 118057, 84092, 316182, 363939, 67603, 5060,
    103481, 201529, 322680, 35056, 294020, 158010, 199239, 35202, 43922, 124924, 80393, 160800,
    37979, 167023, 243697, 13719, 300600, 54372, 82062, 160845, 163132, 151185, 116365, 107927,
    236605, 72249, 375272, 46884, 304388, 284762, 130669, 168616, 95978, 235013, 36461, 341115,
    292480, 273052, 151692, 244044, 365455, 293665, 273080, 149178, 301903, 65405, 55740, 96804,
    48631, 143348, 242374, 226680, 74456, 223411, 222989, 255754, 101465, 304492, 130805, 363929,
    15258, 48315, 211121, 284896, 170470, 84995, 110248, 152752, 177426, 187532, 273566, 273573,
    30343, 132543, 110308, 117871, 262214, 205796, 16019, 16032, 67327, 85392, 85847, 97153,
    261476, 212140, 363971, 285467, 271427, 152118, 103872, 66638, 20627, 263583, 361664, 355773,
    404298, 415417, 172327, 110659, 346305, 418797, 286347, 332593, 231443, 179686, 366025,
    360666, 341814, 231565, 187287, 289207, 119831, 154725, 382805, 328146, 361763, 227375,
    231719, 411482, 346409, 367001, 283692, 219344, 264249, 75833, 8201, 287718, 354519, 188190,
    59319, 184071, 321018, 155457, 343573, 347385, 103955, 302822, 339767, 264395, 360869, 240622,
    246275, 418504, 303447, 396246, 106651, 307660, 174485, 45699, 402641, 91457, 276766, 424929,
    160148, 99966, 216243, 334788, 401652]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [66316, 100643, 10003, 269869, 34368, 112091, 34400, 43623, 127365, 26995, 235276, 64038, 69335,
    38795, 157945, 69870, 70001, 402481, 308859, 150589, 150665, 107829, 34694, 486, 103268,
    10736, 311064, 53447, 80102, 286019, 94763, 49240, 38931, 303041, 27432, 128573, 287317,
    49360, 3703, 95279, 109332, 45400, 93932, 34873, 205526, 79603, 35873, 70780, 63681, 210952,
    79973, 79849, 12843, 67120, 50488, 151461, 117639, 208658, 34955, 104342, 28467, 300358,
    28336, 158125, 35117, 11827, 11697, 1817, 151035, 150933, 52939, 218221, 178099, 169673,
    350440, 293236, 2914, 236561, 14917, 178008, 152341, 212313, 226629, 129346, 16677, 188348,
    74485, 259268, 209286, 301853, 132352, 190543, 3581, 84127, 54735, 131469, 200752, 143733,
    411347, 58525, 245556, 21848, 345265, 224891, 173121, 159977, 287305, 337830, 173752, 309998,
    245885, 243042, 314313, 246398, 336862]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [9937]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9937]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9937]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9937]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9937]
private theorem eq55 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 1, 4) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [9937]
private theorem eq56 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -1, 2) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,3,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,1,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,3,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,1,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-1,2) (1,1,0) R09.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 23 29 dirs23 dirs29 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo8.R09.PosZ
