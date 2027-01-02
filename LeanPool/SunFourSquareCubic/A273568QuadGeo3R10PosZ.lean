/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R10Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R10.PosZ
/-- Packed bitset 0 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask0 : Nat := sunMask% [
  "f557ffdd5f5f777ff7dddfdf57f5ddfffffffddddfffffff777777df5555ffffffddddfd55555555fd5d5d",
  "5555dffddg13/7757555f5f5f5fff55575fdf5ff75fffffffdfdfdfffffff7777f7ff5755f77777ffdfdd5",
  "7575557ff55dfdfdd5fd775g12/75575dffffff555f5d555fdf77f77f55555ffddddfffffff777f7fff55f",
  "d777fffddddfd55dd5f5f5ffdf7555d7f777g13/7557555d5f5f5ddf55dddfdf77f75f555555dddddfffff",
  "ff77777fff5555777777dfdddd555555555d55555f5f5fd555g13/55f575d5f5ffd5f57f55fdf57f55f555",
  "75g15/7777ff5557777777ffffff577557ffffff555557g19/757f5ff5f5fd75f55d75fffd7ff5dd75575d",
  "fdddffffffff77777ff5555ffffffdfddddd7d5d5d75df5d7ffd5df5555g13/5d77ffddffff5df55f5dfdf",
  "f7f75g20/7f777ffd755fffffffddfdfffffffffdf75f5d775ffd755g13/77f775dff5fddffdd555fdf57f",
  "55d75755ddddddg13/dfddddg12/555557ffffff5555555f5555g13/55f55dfdf5fdddfddf55fffd7ff5dd",
  "57f55dddfdffffffff77f7fdf5fd5f77ff7ffdfddd55fdfff5f55d55f55df5f55g18/7f7f7f777f777f7ff",
  "f77f77ff77777g12/77f777fff7777ff777ffffff77f777777f7f7777777ff777g12/7fd7555fff5ffffff",
  "f5fdfdf5fff5f5fd755dfdfdfffffff7ff7f7ffffff7ff777ffffffdfdfdd5fdf5d5ff755dfdg17/dfdddf",
  "dfdfdfdfddffffdfdffddddfdddddfdddg13/dfdfddffffffdfdffddfdddddfddfdffffffdffdddg12/7f5",
  "7f55f5fffff5ff55f5fff7fffffdfddfddfddffffffff7f77f7dff5fd7f77f7dfddfdff55f55ffdf5ff75f",
  "75f55f5g12/7ff777ff7f7f7f7f777fffff7ff77f7f7777g12/7ff7f7ff77777f7777ffffff7f77777fff7",
  "7ffffff7f7777g120/7557f5dd5ffffddffd555fffdffdfd7555f5g18/df55f5fffffffdddfd55ddf55f5d",
  "f7ddddfd7ff7f7g12/75575ffd5f5f555f55555fdf57f55dff7777dddddfffffff77f777dfd55f77f7f7dd",
  "fddd55ff5555fd5f5555555f5555g12/75f75f5dff5f55ff5f55ffdf77f55f5ff55ffdfddfffffff7ff77f",
  "dfff7f77f77fddffdf55f55f5ffd5f55ff5f5ffdg21/ddfff555ff5ffffffdffffd5f57f5g12/7777f7g12",
  "/dddffdf557f5555ff55557f57f7g15/757fdf5d7fff557fdf557fdfdfffdf5f7fdfddffdfffffff7f7fff",
  "df7fdf777fffddffff5f7fdff77ffff5ffdf5f7fdg13/7d5f575f5f5f55df5f555fdf5fff5d555f55dddfd",
  "fffffff7f7f77df5fd5777f77fddfdf555f55555f555f5f55g126/7557ff5d7f5f75ff55777fff5ff55f55",
  "5fd5dfdfdg13/df5ff5f77777dfdddd555555ddfdddf5d5555f5f57g13/ddfdd5d5f5ff55ff5ffffff57f5",
  "5d5d5555dddddfffffff777777ff555577f77ffddddd555555555d755555555f5557g13/ddfddfddfdfddd",
  "fdddddfdfdffdddffffffddfddg13/dfdfddffffffdddfddddddddffffffdddddfdfdddg13/75d755fffff",
  "ff55f5d755fdff7ff5d5f5555dddddfffffff777777ff5555777f77dddddd555555555d55555d557f5555g",
  "12/75f7f5fd7fff757ff5fd7fffffffff7f77fdg12/777ff7ff77f77777f7fdfdfd7575f7757ff57ff7f5f",
  "f7ff7g12/757f7d5d7f5f55ff5dddffdff7fffdffffffddg10/77ff7fdf7f5d777f7fddfffd55ff5d5d7f5",
  "fffffff5fff5dg13/557fddd5fffd55f55df5fdfd7f75df5d755dddfdffffffff77777dfd755f77ff7dfdf",
  "ddf55755d55f5fffffffdf5f5dg13/ddfdddfdfdfdddfffdddfdfdffdddddfddfddddg26/dddddddfdddfd",
  "dddddffffffdfddddg12/"]

/-- Packed bitset 1 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask1 : Nat := sunMask% [
  "g78/77g33/7g12/7g42/7g10/7fffff77fff7ffffff7g35/5g11/dfddg22/dfff7g17/dfdffffffdg133/7",
  "g18/dffdffffdg27/77g22/7ffff7g23/dg23/ddffffdg20/dg26/7fffff5g19/dg54/dffdg20/dff5fdff",
  "fdg23/7g12/dg37/ddg27/dfff5fffff7g13/dg29/dg24/dg16/7ffffffdffffdg135/5g12/dg13/dff5g4",
  "2/dffffdg51/dfdffdffdg20/dffdg174/7g41/7g11/7g17/7g126/dfff5g12/7g12/dfdfdg36/7ffff77f",
  "fff7ffffff7g44/dfdfffff7g51/dfdg199/7ffffd5g137/dg16/dg11/dddg40/7fffff7g168/dg40/7g13",
  "/dffffdg124/dfffdg282/77ffff7g54/7fffdg29/df7g16/7g11/7ffffdg17/dg29/7g25/7g15/7g14/df",
  "fdg30/dg11/dffdg44/dfdffdg24/"]

/-- Packed bitset 2 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask2 : Nat := sunMask% [
  "g113/7g134/ddg46/dg140/7g18/dffdffffdg51/7ffff7g47/ddg25/dg32/7g77/dg20/dffdg29/7g50/d",
  "g32/7fffff7g43/dg24/dg164/7g12/dg13/dg45/dg88/dg174/7g41/7g290/dfdg264/dg155/dg11/dfdg",
  "215/dg59/dg472/7fffdg29/df7g33/dg138/dg11/dffdg44/dfdffdg24/"]

/-- Packed bitset 3 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask3 : Nat := sunMask% [
  "g113/7g12/7g53/7g17/7g35/5g11/dfdg27/7g17/dfdg140/7g18/dg35/77g22/7ffff7g47/ddffffdg20",
  "/dg32/5g77/dg20/dffdfffffdg74/dg28/dfff5fffff7g13/dg29/dg24/dg23/dffffdg135/5g29/7g42/",
  "dg64/dg23/dg174/7g41/7g11/7g17/7g126/dg16/7g14/dfdg54/7g312/dg154/dg11/dfdg215/dg59/dg",
  "411/7g60/7fffdg29/df7g172/dg11/dffdg44/dffffdg24/"]

/-- Packed bitset 4 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask4 : Nat := sunMask% [
  "g113/7g55/7g17/7fff7g56/dg47/dffffffdg133/7g18/dffdffffdg51/7ffff7g47/ddg25/dg32/5g74/",
  "dg23/dffdfdfffdg23/7g12/dg38/dg27/dfff5fffff7g43/dg24/dg164/7g12/dg13/dg45/dffffdg51/d",
  "fdffdg26/dg174/7g41/7g160/7g396/d7g154/dg11/dg48/7g168/dg54/dffffdg476/dg29/dg30/7ffff",
  "dg73/7g30/dffdg120/"]

/-- Packed bitset 5 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask5 : Nat := sunMask% [
  "g113/7g12/7g42/7g10/7g17/7g35/5g11/dfdg23/dfff7g26/dg133/7g18/dffdffffdg27/77g22/7ffff",
  "7g47/ddg25/dg32/5g74/dg23/dffdfffffdg23/7g12/dg38/dg27/dfff5fffff7g43/dg24/dg28/dg135/",
  "7g12/dg13/dg45/dg56/dfdffdg23/dg219/7g11/7g17/7g156/dfdg161/dg592/dg54/dffffdg411/7g64",
  "/dg60/7ffffdg138/dg11/dg47/dfdffdg24/"]

/-- Packed bitset 6 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask6 : Nat := sunMask% [
  "g57/77g28/77g22/7d5g12/7fffdg34/7ddf7f7ffffffff7fffffffffddffffdd7ff7f5g13/5d7ddg12/5f",
  "ffdfffff7fd7f7dffddddg15/dfff7g15/7ffffffff7d5ddg127/dffdg14/5ffdfdff7ffd7g26/7f77f7g2",
  "0/55f757g20/dg21/dffffddffff5dfdg17/dg27/dffff5dfdff5g13/dd7g23/75g28/75dg20/dffdffd77",
  "5fff7d5g36/57ff5df7f7ffdddddg15/dddg25/55d755fff7f7g13/5dg28/7fffffddg15/dfdg23/dfffd5",
  "df7g43/77g32/7fffff7fffffff7fff77ffffff7fff7f7ffff7g14/dfd5g12/5fffdf5fffdfffffd5ffffd",
  "g19/7fff7g13/dfdfdf5ffff5dg19/dfdg23/ddffffddffddg19/dg34/ddg148/7g31/7g11/7fff7g13/7g",
  "126/5g16/7fffffdffffdf7fdfdg18/dffffdg12/7ffff7g12/7g19/d7dg28/7g38/7fff7fffffff5ff55f",
  "7ff7g15/5g16/5fffdf77ff5fdfffdffdfddg13/dfff7g13/7fff7fdfffdff5ff5g96/7fddffff5dffdg12",
  "8/dfdg13/dfffdfdffffddfffdfdfffdg13/dfdfddg24/dfdffdg145/7g11/7ffdfffdfdg23/7g10/7g10/",
  "dddfffdg232/5d7d5g13/5ffdff7ff5fdff5dfdddddg16/77g19/dddfdd55fd5f7fd7d7g13/7f7g15/dg13",
  "/7g38/7ff7ffffffff7g41/ddffdff7fffdffffffddg16/dfff5f77ff7fffffff7fff7fdfffdfffffff5ff",
  "ffdg30/dg12/7g22/dfdffdf7g14/7fffdg11/dffdg30/ddffdfffffffdffdffddddg38/ddffddg24/"]

/-- Packed bitset 7 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask7 : Nat := sunMask% [
  "g113/7g12/7g53/7g17/7ffff7g16/dg13/5fffdfffffffdg25/dfff7g174/7ffffdfffffdg29/77g22/7f",
  "fff7g47/ddffffdg20/dg32/5g76/ddg20/dffdfffff5g42/d7g30/dg28/dfff5fffff7g13/dg54/dg23/d",
  "ffffdg94/7g11/7g27/ddg16/dfdg10/5g42/dfffdg301/7g11/7g17/7g126/dg16/7g16/dg76/dg104/dg",
  "16/dfffdf7fffffdg41/7fffffdfffdg104/dfffffdg148/dg10/dg205/7g72/dg256/7ffffdg47/dfdfff",
  "7fffff7fdg87/7g11/7g42/dfffff7fffdg28/dff7g20/dg151/dg11/dg77/"]

/-- Packed bitset 8 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask8 : Nat := sunMask% [
  "g111/7f7g57/7g284/dfffffdg79/dg32/dffdg17/dg53/dg56/dg20/dffdg48/dffffdffffffdfdg17/dg",
  "53/dg35/dg17/dg23/dg137/dg21/dg10/dg42/dg11/dg484/dg23/dg50/d7g122/dg11/dg295/dg26/dff",
  "ffffdg19/dffdg194/dg36/7g16/dg261/dfffffdfdg53/dg90/7g110/dg11/dg143/dg11/dfffffdfdg69",
  "/"]

/-- Packed bitset 9 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask9 : Nat := sunMask% [
  "g111/7f7g51/7fff7f7g26/7g35/dg11/dg25/dfff7g26/5g152/dfffffdg29/77f7g20/7ff7f7g42/dfff",
  "fddffffdg20/dg32/5g19/df7g23/7g29/7g22/dffdfff7f5fffff7g36/57fffdg27/dg26/7dfff5fffff7",
  "g13/dg54/dg23/dffffdg94/7g11/7g28/5g29/5g42/dg58/dfffffdg240/7g11/7g17/7g126/dg33/dg54",
  "/7g20/7g83/7g208/dffffdg421/7g11/dffffdg256/7ffffdg47/dfdffd7fffff7fdff7g84/7g11/7g48/",
  "7fffdg31/7g16/dg11/dffffdg138/dg11/dg47/ddfffdg24/"]

/-- Packed bitset 10 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask10 : Nat := sunMask% [
  "g111/7f5g53/df7f7g26/7ffffdg30/dg11/d7fffffdfdg16/dfff7g24/7f7g129/dg17/dffffdff7ffd7g",
  "28/77g22/77f7g22/dg53/dg53/d7g53/7fdg20/dffdfff7fffffff5g36/dffffdf7ffffddddg17/dg26/7",
  "7f7fffffff7g13/ddg28/7fffffddg15/dfdg28/7g46/7g47/7g11/7fffff7g52/7g24/7g323/7g29/7g12",
  "6/dg22/dffffdfffffdg23/dg50/d7g68/7g11/7fffff7g35/dfffff7fffffdffffffdfdg14/dg17/7ffff",
  "fdffffff7g99/7fffffff7g132/dg26/dffffffdg210/7ffffffdg36/7g16/dg261/dfffffddddg38/dddf",
  "fdffffffffdg18/7g15/dg52/7ff7ffffffff7g41/ddfffffffffdfffffffdg16/dffffff7g16/dg11/dff",
  "ffdg30/dg12/7g22/dfdffff7g18/dg11/dg33/dg11/dfffffdddg39/ddfffdg24/"]

/-- Packed bitset 11 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask11 : Nat := sunMask% [
  "g24/7g24/7g22/77fffff7g30/77f7g43/777fffff7fff777fffffffff7fff7f7fff7g42/dfffff7ff7ff5",
  "d57fffdddffffffff7f7fffff55fdffffffddddfddfffff5f5ffdfff5fdg20/7g28/d7ffffdg11/77g10/7",
  "7g10/5fffff77g32/7g18/dff5fffff7g23/5ff7ff7ffffffffdg11/5ffff7g20/7g15/dfdfffdfffffdff",
  "dfdg15/7ffff5dg10/dffffff7f5ffddfdfffff5fffff5g15/7g23/7g28/d7fffffffffddg11/dff5fdf7f",
  "5fffff7g14/7ff7g12/dfdfffffffff7f7dfdg18/dffdfdg12/dg11/5ffff5ffdff5g14/7g21/dfffffddg",
  "18/7fffdf5ffff77fffffdfffdg11/ddffffdg125/7ff7f7g12/dfdfffffffff7fd7f5dg23/7ff7fffffff",
  "fdffffd5ffffddffffddfdg42/dffffddfdffddg16/dffdg11/dffffffffddfdg11/dg12/7f7g21/7g35/7",
  "g16/77g10/77g17/7ffff7g24/7f7ff7g24/7g11/7ffff7g12/7ffff7g125/7g14/dffffffdfffd5dfdg20",
  "/ddfdfffffffdddfdfdfffdfffffffdfdfdg258/dfffffdf57f7g14/7g16/ddffdfdf7f5d75ff5g54/7f7g",
  "15/7f7fffff7fff777fffffffff7ffffff77g45/dfffffdfffffdfffffdg36/7fff5d7fff5fffff5g129/7",
  "g28/dg30/7fffffdfffff7g11/5ffffdg141/dfffffdg12/dfdg14/dffffdffffffddfffdg12/dffdffdg4",
  "7/5fd5ffddddfffffffff7f7ffffdffdffffffddddff55f7f5dfdff55ffff57fdff7g12/7ffff7g42/777f",
  "ffffffff7ffffffffdfd77fff7g32/7g53/7fffff7g27/7g50/7f7ffdg11/7g10/77ffffffffdf5fff5ff7",
  "g11/dffdg120/"]

/-- Packed bitset 12 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask12 : Nat := sunMask% [
  "g49/7g29/7g33/7g43/7g11/7g11/7fff7f7fff7g56/dg47/dffffffdg133/7g18/dffdg32/7g23/7ffff7",
  "g48/dffdg23/dg25/dfffff5fffff5g68/dg23/dffdfdfffdg23/7g51/dg31/5fffff7g42/dg25/dffff7g",
  "28/dg130/7g12/dfdg11/dg45/dffffdffffffdg44/dffffddg22/dffdg20/dffdg192/7g11/7g22/7g125",
  "/7g342/dfffffdfdg45/d7dg153/dfffffdfffffdg42/7fff7f7g168/dg59/dg210/dg176/77g22/77g124",
  "/7g78/7g15/7g14/dffdg120/"]

/-- Packed bitset 13 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask13 : Nat := sunMask% [
  "g79/7g30/77f7g51/7fff777g15/7fff7g42/dg11/dfd7g22/55g29/5g133/7g18/dffdg32/7ff7g20/7ff",
  "ff7g20/7g21/dfffffdffdfdg20/5dg22/dffdfffff5fffffdg15/7g23/7g28/d7g22/dff5fff7f5g36/dg",
  "13/7g24/dg14/dg16/5fffff7g14/7g27/dg25/5fffff7fffffffffdg12/dg135/7g29/7g99/dffffddfdg",
  "20/dg23/dffdg11/dg180/7g11/7g17/7g156/d7dfdg37/dfffdg278/7g40/dffffd75g354/7g28/dg30/7",
  "g11/7g11/dffffdg411/7g91/7fffff7g27/7g52/7g25/7g11/dfff5g14/dffdg120/"]

/-- Packed bitset 14 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask14 : Nat := sunMask% [
  "g243/7ff7fdg15/7f7fffff55g10/dfffffffff7f7ffffff5g51/dg47/7g52/dffdg29/dg14/dg11/dg41/",
  "dfffffdfffffdffdg17/7fffffdg17/7g88/dg11/dg11/dffdfffffdg23/7g26/7dg23/dfdg29/5g48/dg2",
  "5/5fffff7fffffdfffdg11/dg136/7g134/dg23/dffdg20/dffdg204/7g210/dfffdg15/dfdg258/dfffff",
  "df5g34/ddffffff7ffd75ff5g54/7f7g17/7fffffffff77g10/7ffffff77g45/dfffffdfffffdg47/dffff",
  "5fffff5g158/dg242/dfffffffdfffdg15/dg50/dffdg15/7f7fffffffdg12/dff7ffdffff5g72/777g21/",
  "7g97/7g106/7fffffffffdg144/"]

/-- Packed bitset 15 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask15 : Nat := sunMask% [
  "g24/7g24/7g22/7ffffff7g154/dfffff7ff7ff5ff7g23/5g11/dg17/5g69/7g11/7g11/dfffff7g33/7g1",
  "8/dff5fffff7g23/7ff7ff7ffffffffdg11/5ffff7g36/dfffffdfffffdffdfdg21/dg23/dfdfffff5g21/",
  "7g23/7g28/d7fffffffffddg11/dffdfff7f5g38/dg12/dfdg21/dg31/5g48/dg25/5fffff7fffffdfffdg",
  "11/dg136/7g29/7g99/dfffffdfdg20/dg23/ddfdg137/7g24/7ffff7g24/7g11/7g148/7g14/dg10/dfff",
  "dg20/dg10/ddffdfdg15/dg264/dff7f7g14/7g16/ddffffdf7ffd75ff5g74/7g10/7g17/77g312/dg17/d",
  "g215/dg69/7f7g14/ddddfffdf7ffdfdffddg23/7ffff7g42/77g19/dfd7g97/7g106/7fffffffffdfdg14",
  "2/"]

/-- Packed bitset 16 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask16 : Nat := sunMask% [
  "ffffffff7g15/7g23/77fff7fffff7g12/7fffff77g28/7f77f77f7g39/7777f7fff7f7f777g14/77fff7f",
  "fffff7g35/ddffff7ff7ff55fffffdfdffffffff7ffffffff5ff77fffffdfdfdddfdfffffffff7f7g44/7f",
  "f7fff7fff7g12/7777ffff77ff7777g14/777ff777ffff7ffff7g13/dfff75dg11/dffffdff5ff55g19/7f",
  "7fff7ff77f7g11/5f7ffffff77f7f7g20/dffdff5fffffffffdfffffdg24/7fff7ff5df7ffffffffdffdff",
  "fdf7dfdffdf7fff7g19/dd7g15/dfffffff7g28/d7f7fffffffddg11/dff5fff7f7fffff5g19/dg10/ddff",
  "ff5ffdfd75fffdg18/dffdg14/ddg10/77f7f7ff5ff5g13/d5ff5g18/dffffdd5fff5g13/77fffdf5fffff",
  "7fffffdffddg12/7fff7df5ff5g18/7f7g15/7ffffff7g16/7g11/7g11/7g11/77ffff7g17/7ff7f7g29/7",
  "g12/7ffff7ffffff7ff7g14/7g31/dfffdfdg15/dffdfddffffdffddg16/dg18/dffdffffdffffffdffffd",
  "g120/7ffff7ff7g15/7ff7ff7ffff7g12/7ff7f7ffffff7ff7ffffffff7ff7f7g12/7ffff7g120/7d57ffd",
  "ddg15/dffdfd7dfff5g18/df55f7fffffffdddfdddfdfd7f7ff7ffffff7g17/7f57ffffdfffffffffdg17/",
  "dg11/7ff7ffffd7ffffffffdfffff5fffff5fffff7ff7ff5f5g130/ddg20/dfffff7g31/ddffdfdf7f5f75",
  "ff7f7fff7ff7g21/7f7g21/7g17/7f7fffff7fff777fffffffff7ffffff77g11/7g231/7ff7ff5dg16/7ff",
  "5ff5g30/7f7ffdfdfff5ff5ffddg10/dfdg124/ddffdfddfffffffffddffffdffdfdffffffddfdg14/dfdg",
  "15/ddfdfdg12/dfdg34/dg10/5fffffddddffffffff777ff7ff77f7ffffffddddfdfdf5f5dddffd77ffff7",
  "f5ff7g12/7dfffffdg11/dg28/77fff7ffffff77fffffdfdfd7dfdf775fff57g23/7ffffd5f7fffffffffd",
  "dfffffffffdg18/77ffffdf7fff777fffffffffddfffdddg10/5ffffdg18/dd7fffffffffdfffffdffffff",
  "5g17/77g10/77fffdfdffdfdfff5ff5g11/dffdg13/dffffdfdfffffffffdg11/ddffffdddg27/dfdffdff",
  "ffffddfffdffffffdfdffdg12/"]

/-- Packed bitset 17 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask17 : Nat := sunMask% [
  "g24/7g54/7g30/77f7g51/7fff777g14/77fff7ffffff7g35/dg11/dffffffdfdg17/5g29/7g133/7g18/d",
  "ff7ffdg29/77f7g20/7ffff7g42/dg31/5g21/dfdffdfffff7g21/7g23/7g28/d7g22/dff5fff7f7fffff7",
  "g30/dfffff5ffffdg27/dg14/dg11/7ffff7fffff7g14/7g27/dg23/df5g15/dg148/7g29/7g101/dfffff",
  "dffddg16/dg26/dg11/dg180/7g11/7g17/7g154/dfffffdg21/dg15/dfffdff7g29/77g14/dg53/dg14/7",
  "ffdfdg158/7g37/dfff5f75ff7g351/7g59/7g11/7g16/dg261/dfffffddddg16/77g20/dddffd7fffff7f",
  "dff7g72/7g11/7g91/7fffff7g27/7g78/7g11/dfffdff5g11/dffdg30/dg11/dfffffdddg39/ddfffdg24",
  "/"]

/-- Packed bitset 18 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask18 : Nat := sunMask% [
  "g24/7g86/7f7g55/7f7g26/7g35/dg11/d7fffffdfdg17/5fff7g23/7f7g129/dg17/dffffdff7ffd7g28/",
  "77g22/77f7g22/dffdg18/dg31/dg28/7g23/df7g15/dg37/7g25/dfff7fffffff5g31/dffffdffffdf7g2",
  "5/dg14/dg11/77f7fffffff7g13/ddg28/7g22/dfdg15/dg12/7g46/7g35/7g11/7g11/7fffff7g20/7f7g",
  "29/7g24/7ff7g320/7g29/7g126/dg22/dffffdfffffdg18/dfdg15/ddfffdg12/7g19/d7g52/d7g14/7g1",
  "1/7fffff7g154/dg43/dfff5fffffff7g409/7g11/7g16/dg261/dfffffddddg38/dddffdffffffffdg16/",
  "dg17/dg40/77g10/7ffff7fffffd7g41/ddfffffffffdg24/dfffff77g10/dffffddg11/5ffffdg30/dfff",
  "ffdffffff7g29/7g11/dg18/dffdg30/dg11/dfffffdddg39/ddfffdg24/"]

/-- Packed bitset 19 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask19 : Nat := sunMask% [
  "g24/7g24/7g22/7ffffff7g31/7f77f7g40/777fffff7fff777g14/77g46/dfffff7ff7ff5dfffffffdg17",
  "/5fffffffffdfdffdg170/dg98/dfffffdg32/dg20/dffffdg27/7g23/7g29/7fffffffffdg15/5fff7g38",
  "/dfffff5ffdff7ffffdg18/dffdg14/dg11/7g47/dfffffdg18/77fffff5fffff7fffffdfffdg143/7ff7f",
  "7g29/7g24/7ff7g14/7g56/dffdffffdffddg16/dg21/dffffdg132/7ffff7ff7g21/7ffff7g15/7ffffff",
  "ff7ff7ffffffff7ff7f7g169/dfffdg20/dg10/ddffdfdfffdff7g45/dg47/dfffffdg178/7g31/ddffffd",
  "f7f5ff5ff7g30/7f7g21/7g17/7f7fffff7fff777g16/77g246/7g59/7g11/7g284/ddddfffffffff77fff",
  "ff77ffffffffddddfffdf7fddddffd7g23/7g47/77g10/7ffffffffdfd7ffff7g86/7fffff7g76/dg29/7f",
  "ffffffffdfdfff5ffdg45/dg11/ddffffdddg27/dfdffdffffffdffffdg24/"]

/-- Packed bitset 20 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask20 : Nat := sunMask% [
  "g24/7g47/7ffffff7g31/7f7g55/7f7g14/77g46/dg11/57fffffffdg17/5g11/dffddg268/dfffffdg32/",
  "dg13/dffffffdffffdg27/7g53/7fffffffffdg15/5fff7g44/5fffff7g26/dg14/dg11/7ff7g25/7g18/d",
  "fffffdffff7g20/dg11/dfffdg146/7f7g29/7g24/7ff7g68/dg13/ddg38/dffffdg156/7fffff7g29/7ff",
  "7g11/7g175/5g20/dg10/ddffdfdfffdg86/d7g14/7fffff7fffff7g166/7g31/ddffdfdfff5ffdff7g85/",
  "7g10/7ffffff7g247/7g26/5g30/7f7ffffdffffff7ffddg274/dfffffddddg17/7ffffffffddddfdfffff",
  "fdddffdg84/77fffffffdff7ffff7fdfffdg85/7g77/7g29/7ffffffdg57/dg11/dfffffdddg27/dfdffdf",
  "fffffddfffdg24/"]

/-- Packed bitset 21 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask21 : Nat := sunMask% [
  "919ff1ffffff999ff19d9ff9d19ff1fffff1f1dff1919fff919ff1bffff3fffffff99ffd959ff199dff1f3",
  "bffbd7dff5919fffd5fff5a0f4f4ffffffaaecf8fcecfca2eef4ffffffa0f4f1e4e4f4a1e4f0ffeff0f4e6",
  "ffb9fdf1ffffffa0efffe2e6faa2fff8a9ecffe4ecf491d1f1ffffff80c1f09fc9f880c3f082ffff80c1f3",
  "c4ddf4d0cff09fc9f0c4c7ff8fd9f5f0d9ff88cff8e2e3faaaf3fa80c1ffc4cdf4g12/8080f09c88f8aaa2",
  "f2c6fff48ff4f19191f18080ff9fd9f1ffffff98d8f88480f180cff0e2a2ff92b9f08080ffd4ccf48c88fc",
  "ffffff8481fffdb9fd8482fc86fff4c4c0f58480f48481f49fcff5c4ceffffffffafa8fdffffffe6a2fe8e",
  "98fc858fffc4ccf4c080f0ffffff8c88ffbc89f88882fff2fff080c0f98084f4809ff09fd9f1c4c6ffa898",
  "f88888f980cff0e2a3fac6d4f49191ffccccfc8090f0ffffffc4c4f49c8afb888afac6fff4ffffffc080f0",
  "8184f09fd9f1c5c6ff889cf0f081f5afcff0e2a2fa8a90f088a0ffc4dcf4888cffffffffc4c4f4fc88fc90",
  "83f0a2fff280d4f1808ff0g12/e4c6ff88b8f09fb1f1ffffffe2f2fa8291f0f080ffc4ccf4c5def4ffffff",
  "c4d6f4ffffffcfdefcc7fff4fcd6f5c4d6f4c4d6f4ffdefedff6ffcfdef7c5d6ffffffffe6f6fec6d6f4cc",
  "d6ffffffffaa80f0ffffffa281f0be88fca2aff4a2fff0a2c1f1a280ffaf80f0ffcff0efe6ffaabaf2a280",
  "f1a2dff0e3a2fba2f0f0a388fff6dcf48080f0ffffff8080ff9c88fdffffff93fff1a0c4f18080f080c0f0",
  "9ff8f0c4d6ff8898f08080f1c4cff4ffffff92f0f09191ffccccf4a2a2faffffffb3f3fbffffffaaa2faa2",
  "fffaa2e2fba2a2faa2a3faffffffe6e6ffaabafaf2a2ffe2fffaf2a2faaab3fae6e6ffe6eefe91fff1ffff",
  "ffb3b3f39d99f9919bf193fff19fd1ff9d9df99391f19fd9f1dfdfff999df1g13/7b3fb9391f5f991ffd5f",
  "df58088g15/cf8f8c092f8d7fffd80c4f98890f88080f8ffffffc4c6fffbbafa8090ff80fffce2a2fa82f1",
  "f88880fffccefcg13/080f0fc88f8f092f0f3fff1f2c0ffff88f0f084fffff8f0f4cefff8f8f0f490f1f0c",
  "ff0f2a2fbf6dff4f0c0fff6eeffd4effcffffff90aff8ffeffe98aff09ffff0ffffff90aff1ffffff9feff",
  "1ffefff98fff091bff1b8eff0f2fffa92bff090ag10/180f8fffffff5ccf4ffaffeff9bf1fffff2ffcff1f",
  "181f0f180f4ffccf1f5c6fffddcf4f191f1f1cff0f3affaf3b2f2f988fff5cff4cfd4f6fffffff080f2df8",
  "8fac082f2d3fff3c1c0f3c481f2c080f6dfc8f3c4cfffdcdef6e480ffd8cff2f6f6fef298f6e082ffd4ccf",
  "fc4c4f4ffffff8480f49c88f8808af0e2fff28fc0f1e6e7f6a2a3f2ffc8f0e4c6ff889af08084f580fff2e",
  "2a2fa8690f0b3a2ffc4cff4c4f4ffffffffc4f6f49cf8f880f2f0ffffffc4f4f580f0f180f0f09ffffff4f",
  "7ffa8fcf880f1f1f0fff0ffffff82f0f488f8ffc4fff48ac8f8ffffffa2aaffffffff939ff1a2fff282f8f",
  "3ffffff8288f09fc8f0cfceffaa98ff8288f1ffffffe2aaff82f8f48288ffc6ccf4a8g11/1ffff9cffff8f",
  "ffffcfffff99ffffc4ffff80ffff9fffffc4ffff8affff82ffff81g10/8affff91ffffc4g17/080f09c88f",
  "8ffffff82fff082cff18080ff8f80f09fd9f1f7f7ff9898f18080f188cff0ffbbff8290f0a2a2fffccefc9",
  "09cf0g13/d89f8b88af092fff092ccf1b2eaf2d4ccf49ff8f0d4ceffb898f09199f190fff0f2eafad6fcf4",
  "f288ffd4ccffaaaafaffffffaaaafabeaafaaaaafbaafffaaaeafbaaaaffaaaefebffafbeeefffaabafaaa",
  "aafbaaefffeaebffaabafag12/e580f4fffffffbb2f69f88fc83cff483ffff89c0f5c5c4f48188f4bfeaf6",
  "c5c6ff8998f4ffffff89cffcf3eaffc7d4f4c180ffc5cef48084f4fffffff080f09c98ffccc6f482fffaff",
  "ffff9191f1808ff0ffffffc4c6ff8998f08080f1c4cff4ebe2fa8290f0ffffffccccfc8ff4f0ffffff8084",
  "f09c8cf880f7f093fff1c0f4f18f84f0c4c4f49fdcf0c4c6ffffffff828cf1c0cff4ffbffb82fff08084ff",
  "ccccfcg12/91d1f39c88ff8f82f082fff0ffffff9f99f18880f09fc8f8e4c6ff8c98f0f880ff80cff0e3a2",
  "fafa9af8c080ffc4ccf5b3bff3ffffff919ff39d9ff9919ff19ffff191dff1919fffb7bff39fdff1dfffff",
  "9f9ff1919ff191fff1f3bffb939ff1939fffd5dfff"]

/-- Packed bitset 22 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask22 : Nat := sunMask% [
  "919ff1ffffff919ff19d9ff9919ff1f3fff1f1dff1919fff919ff1bffff3fffffff99ff1919ff191dff1f3",
  "bffbd7dff5919fffd5fff5a0e4f0ffffffa8ecf8fcecfca0e6f0ffffffa0f4f1e4e4f4a0e4f0ffeff0e4e6",
  "ffb9fdf1ffffffa0efffe2e6faa2fff0a8ecffe4ecf491d1f1ffffff80c1f09fc9f880c3f082ffff80c1f1",
  "c4d5f480cff09fc9f0c4c7ff8fd9f1f0d1ff88cff8e2e3faa2f3f280c1ffc4cdf4g12/8080f09c88f8a2a2",
  "f2c6fff48ff0f19191f18080ff9fd9f1ffffff8898f88080f180cff0e2a2ff8291f08080ffc4ccf48c88fc",
  "ffffff8481fffd99fd8482f486fff484c0f58480f48481f49fcff5c4c6ffffffff8f88fdffffffe6a2fe8e",
  "98fc848fffc4ccf48080f0ffffff8888ff9c89f88082fff2fff080c0f18080f0809ff09fd9f1c4c6ff8898",
  "f08888f980cff0e2a3fac6d4f49191ffc4ccf48080f0ffffffc4c4f49c88f9888af8c6fff4ffffff8080f0",
  "8080f09fd9f1c4c6ff8898f0f081f18fcff0e2a2fa8290f08080ffc4dcf48888ffffffffc4c4f49c88f880",
  "83f0a2fff280d0f1808ff0g12/c4c6ff8898f09f91f1ffffffe2f2fa8291f0f080ffc4ccf4c4d6f4ffffff",
  "c4d6f4ffffffcfdefcc6fff4f4d6f5c4d6f4c4d6f4ffdef4cfd6ffcfdef5c4d6ffffffffe6f6fec6d6f4c4",
  "d6ffffffffa280f0ffffffa281f0be88f8a28ff0a2fff0a2c1f1a280ffaf80f0ffcff0efe6ffaabaf2a280",
  "f1a2dff0e2a2fba2f0f0a280ffe6dcf48080f0ffffff8080ff9c88f9ffffff93fff180c0f18080f08080f0",
  "9ff8f0c4d6ff8898f08080f1c4cff4ffffff82f0f09191ffc4ccf4a2a2faffffffb3b3fbffffffa2a2faa2",
  "fffaa2e2fba2a2faa2a3faffffffe6e6ffaabafaf2a2ffa2fffae2a2faa2b3fae6e6ffe6eefe91fff1ffff",
  "ffb3b3f39d99f99193f193fff19fd1ff9999f99191f19fd9f1dfdfff9999f1g13/3b3fb9391f1f191ffd5d",
  "df58080g15/cf8f88082f8d7fffd80c0f98090f88080f8ffffffc4c6fffabafa8090ff80fff8e2a2fa82f1",
  "f88080ffc4ccfcg13/080f0fc88f8f092f0f3fff1f0c0ffff80f0f080fffff8f0f4c6fff8f8f0f090f1f0c",
  "ff0f2a2fbf6dff4f080fff6eeffd4eff4ffffff90aff0ffeffe90aff09ffff0ffffff90aff1ffffff9feff",
  "1ffefff98bff091bff190eff0f2fffa92bff090ag10/180f0fffffff5c4f4ffaffaff93f1fffff2ffcff1f",
  "181f0f180f0ffc8f1f5c6fffddcf4f191f1f1cff0f3affaf3b2f2f988fff5cff4cfc4f6fffffff080f2df8",
  "8fac082f2d3fff3c0c0f3c081f2c080f2dfc8f3c4c7ffccdcf6c080ffc0cff2f6f6fef290f2c080ffc4ccf",
  "fc4c4f4ffffff8080f09c88f88082f0a2fff28fc0f1e6e7f6a2a3f2ffc8f0c4c6ff8898f08080f180fff0e",
  "2a2fa8290f0a2a2ffc4cff4c4f4ffffffffc4f4f49cf8f880f2f0ffffffc4f4f580f0f180f0f09ffffff4f",
  "7ff88f8f080f1f1f0fff0ffffff82f0f088f8ffc4fff48a88f8ffffffa2aaffffffff939ff1a2fff282f8f",
  "1ffffff8288f09fc8f0cfceff8a98ff8288f1ffffffe2aaff82f8f08288ffc6ccf480g11/0ffff9cffff8f",
  "ffff8fffff91ffff80ffff80ffff9fffffc4ffff88ffff80ffff80g10/8affff80ffffc4g17/080f09c88f",
  "8ffffff82fff080cff18080ff8f80f09fd9f1f7f7ff8898f18080f180cff0ffbbff8290f0a2a2fffcccfc9",
  "088f0g13/c89f8908af092fff090c8f1b2aaf2d4ccf49ff8f0d4ceff9898f09199f190dff0f2aafad6fcf4",
  "f088ffd4ccffaaaafaffffffaaaafabeaafaaaaafbaafffaaaeafbaaaaffaaaafabffafbeeefffaabafaaa",
  "aafbaaefffeaabffaabafag12/8180f4fffffff3a2f69f88fc818ff483ffff81c0f5c5c4f48180f4bfeaf6",
  "c5c6ff8998f4ffffff89cffcf3a2ffc7d4f48180ffc5ccf48080f0fffffff080f09c88ffc4c6f482fff0ff",
  "ffff9191f1808ff0ffffffc4c6ff8898f08080f1c4cff4e2a2fa8290f0ffffffccccfc8ff4f0ffffff8084",
  "f09c8cf880f7f093fff180f4f18f84f0c4c4f49fdcf0c4c6ffffffff8084f180cff0ffbffb82fff08084ff",
  "ccccfcg12/9191f19c88ff8f82f082fff0ffffff9f91f18080f09fc8f8c4c6ff8898f0f080ff80cff0e2a2",
  "fafa98f88080ffc4ccf5b3bff3ffffff919ff19d9ff9919ff19ffff191dff1919fffb3bff39fdff1dfffff",
  "9f9ff1919ff191fff1f3bffb939ff1919fffd5dfff"]

/-- Packed bitset 23 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask23 : Nat := sunMask% [
  "g18/dfffffdffffdffffffffdffddg25/dffdfffff7dfdffdg11/5g15/7f7g14/effffffffdg11/dg17/df",
  "ff7fffffffdffffffffefffffeffffffffdffeg27/dfeffffffffddffffffffdg10/dfffffefffffffffdf",
  "dffdg24/dfe5g26/dffdfffff7ffdffff7ffffffdff5f7ffdfffffddfdffffffdfdffdg18/dffff5fff7g1",
  "3/eg15/dffdff7fedg11/dff5f6fffdg37/efffffeg14/cff6g17/eg11/4ffcffdfffff6ffdfffffdg11/d",
  "ffcffefffffdffdffeffeffdff4g14/dg27/dffff4g11/6ffffffdffffdffffffdffffefffff7ffdffcffe",
  "ffefffff4g41/dffffffdfddfddg23/dffffdfff7f7g15/7f7fff5g10/dff6g29/4ffdffddffff7ffdffff",
  "fdffeffffffdfdg21/dffff6g32/effffffffeg41/efffff7fffffeffeffffffff6g14/dffeg29/5ffcffd",
  "fff7f7ffdg12/7g10/efffffcfffffffffdffffdg17/eg23/efffffeg11/eg47/eg122/eg26/eg15/7feg1",
  "5/7fffffffefff7g17/7feffeg30/dg13/7fffffffffdfffffdfffffdfdg11/dg11/dg15/dg32/dffffdff",
  "fff5ffffffdg16/dffffffdffffdg23/7dg13/c5g41/5fffffdffffcdg17/7g10/effffff7ffffedg11/5g",
  "14/dffffffff7ffdffffffffdffdff5fffffdffdg11/dffffffff7ffdg20/7g43/eg32/dffcg11/effeffe",
  "ffdffcg35/eg47/eg11/eg11/eg14/cdfeg18/dffffdfffffedffdg10/ddffdfcffdffffffffdg17/eg150",
  "/dg13/4ffcffdffffffffddg16/dffdfff7f7ffeg11/d7f4g14/ddfeg23/cffffffdfcdfdfffffeffddfff",
  "ffffeg38/edg119/dfeg15/dfefffffedfffffdfddffdffdfeg11/eg30/dfdffdg15/dg14/dffdffdff7ff",
  "dg14/7ffffdg12/7ffdfdfffffe7ffdfcfffffefffdfdg33/dg11/dffffddfffffdg11/dg23/dg11/dffff",
  "ddg29/dfefffdg29/dfcfffffffffdfdfffffeg17/dfffffeg14/7g12/dg11/dffff5dfdffddg23/dfdffd",
  "g23/7dg11/"]

/-- Packed bitset 24 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask24 : Nat := sunMask% [
  "g111/7g59/7g34/eg108/7g143/7feg15/7g43/eg20/eg20/eg11/eg11/eg41/eg53/eg47/efffffeg131/",
  "7g29/eg11/7g137/7g68/eg35/efffffeg56/efffffeg11/eg197/eg33/7g11/7g17/7g232/e7g71/7g17/",
  "7g157/eg47/eg47/eg59/eg59/eg20/eg197/eg36/7ffffeg56/effffffffeg20/eg38/eg146/eg17/eg11",
  "/eg122/e7ffffeg209/eg141/"]

/-- Packed bitset 25 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask25 : Nat := sunMask% [
  "g111/7g59/7g16/eg126/7g143/7feg15/7f6g62/eg20/eg11/effeffffffffeg41/eg53/eg53/eg131/7g",
  "29/eg11/7g206/eg35/efffffeg56/efffffeg209/eg15/7feg15/7g11/7g17/7g232/eg53/eg18/7g17/7",
  "g17/7g41/7g29/7g67/eg95/eg86/eg32/eg20/eg197/eg36/7ffffeg12/7g43/eg29/eg38/eg140/effff",
  "feg17/eg87/7g35/7g16/eg209/eg141/"]

/-- Packed bitset 26 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask26 : Nat := sunMask% [
  "g111/7f7g57/7g16/eg83/eg186/7feg59/eg20/eg20/eg11/7ffeffffffff6g41/efffff6g107/6g105/7",
  "f7g17/7g29/6g11/7g11/eg35/6g155/7ffeffffff7f7g15/7g16/eg56/efffffeg11/eg47/eg149/eg33/",
  "7g11/7g17/7feg155/7g74/e7g52/eg18/7g17/7g17/7g23/7g17/7g29/7g67/eg59/eg35/eg71/eg14/eg",
  "32/eg20/eg197/eg36/7ffffeg56/effffffffeg20/eg185/eg17/eg11/eg93/7g17/7g11/7ffffeg191/e",
  "g159/"]

/-- Packed bitset 27 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask27 : Nat := sunMask% [
  "g111/7g59/7g16/eg17/eg108/7g143/7feg15/7f6g41/eg20/eg20/eg11/7ffeffffffff6g23/effeg14/",
  "eg53/6g53/eg131/6g29/6g11/7g11/eg161/eg29/7ffeg35/efffffeg56/eg17/eg170/eg26/eg15/7feg",
  "15/7fffffffefff7g17/7g157/7g74/e7g41/7g10/eg18/7g17/7g17/7g23/7g17/7g29/7g67/eg95/eg47",
  "/eg38/effeg29/eg20/eg197/eg36/7ffffeg12/7g19/eg23/eg29/eg38/eg122/eg17/efffffeg17/eg87",
  "/7g35/7g16/eg155/eg53/eg23/eg117/"]

/-- Packed bitset 28 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask28 : Nat := sunMask% [
  "g59/7g47/7fff7ffffffffeg16/eg33/7g16/efffeffffeefffffefeffffffffeg15/7g23/7fffffff7g11",
  "/7g33/7g149/7fefffff6fff7fffff7f6g11/7g29/eg17/7ffefffffffffefffffffeffeg11/6efefffeff",
  "ff6g11/7eg10/eefefffffffffeffffeeg16/eg35/6g24/eg23/effffeg17/7g113/6ffffffeg16/eg12/e",
  "ffff7g18/efffffeg17/eg29/eff7ffffeffffffff7g15/7ffffeg12/7ffefffffeff7ffffffffefffffef",
  "ffffffeffffffff7fffffeffffffeff7ffffeg14/7efeffffffffeg11/6g11/eefe7ffffeg12/7fffff7ff",
  "fffffeffeffeg23/effffffefeg21/eg29/efffffefeg119/eg26/effffffffeffffffffeg23/eg65/7fff",
  "ff7g11/7g95/7g23/7g50/e7g13/eg17/7fffffffff7f6ffffffffeff7g11/efff7g13/efff7ffffefffff",
  "fff6g15/7g11/7g17/7g14/eg11/eff7g20/eg13/eff6g11/effeffeg11/effeg11/eg20/eg35/6g23/eg4",
  "7/eg38/effeffffffeg22/eg20/efffefffffeg17/efffffeg16/eg66/eg23/eg37/effeg12/efeg11/eg2",
  "1/eff7ffffefffffffffeff7ffefeffffffffefffffeg17/efffffeg17/eg11/eg38/eg137/effefffffef",
  "fffffefeffffffffeg42/eg19/eg12/7g11/7g22/eg12/7ffeffffeffffffffefffeffffeg239/7g23/7ff",
  "fff7g23/7g48/"]

/-- Packed bitset 29 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask29 : Nat := sunMask% [
  "g111/7g59/7g16/effffffffeg33/7g23/7fffffff7g195/7g11/7fffff7f6g62/eg32/effeffffffffeg2",
  "3/eg17/eg53/eg53/eg131/6g41/7g261/7g19/eg212/eg44/eg23/eg254/eg14/eg27/7f6ffffffffeg14",
  "/efff7g17/7ffffeg24/7g29/7g29/7g34/eff6g11/efffffeg11/effeg32/eg59/eg47/eg38/effeg29/e",
  "g20/eg234/7ffffeg12/7g19/eg53/eg38/eg140/eg23/eg62/eg24/7g35/7g16/eg351/"]

/-- Packed bitset 30 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask30 : Nat := sunMask% [
  "g59/7g51/7g76/eg42/7g23/7g53/7g149/7g11/7fffff7g64/efffffffffeg25/efffeg17/eg107/eg23/",
  "eg136/7ffffffeg34/7g18/efffffeg80/7g17/7ffefffffeff7ffffffffeg227/eg121/eg323/e7g41/7f",
  "7ffffffffeg18/7g17/7g74/eg11/eg37/eff7g32/eg179/efffffffffeg43/efffefffffeg17/eg89/eg1",
  "13/efffffffeg15/eg362/7g35/7ffeg17/eg244/7g102/"]

/-- Packed bitset 31 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask31 : Nat := sunMask% [
  "g111/7g25/eg33/7g16/effffffffeg33/7g23/7g53/7g149/7fefffffffff7fffff7f6g41/eg20/eg20/e",
  "g11/6ffeffffffff6g23/effeg14/eg53/6g53/eg131/6g41/7g281/eg23/eg188/eg44/eg23/eg179/7g7",
  "4/e7g13/eg17/7fffffffff7f6ffffffffeg14/efff7g17/7g124/eff6g29/effeg92/eg47/eg38/effeg2",
  "9/eg20/eg197/eg41/eg32/eg23/eg17/eg191/efffffeg17/eg87/7g35/7g25/eg239/7g29/7g72/"]

/-- Packed bitset 32 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask32 : Nat := sunMask% [
  "g107/7fff7g76/eg42/7g23/7g53/7g169/7g59/7g12/eg23/efffffeffff7g36/eg107/eg136/7ffffffe",
  "g34/7g18/efffffeg47/efffffffeg29/eg15/efffffeg11/eg227/eg121/eg35/eg287/e7g41/7f7fffff",
  "fffeg18/7g17/7g13/7g110/eff7g32/eg11/eg56/7g110/eg53/eg117/eg61/eg15/eg13/eg29/eg15/eg",
  "263/eg137/eg17/eg244/7g102/"]

/-- Packed bitset 33 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask33 : Nat := sunMask% [
  "g12/ddfff5ddffffd5fff5fffffffddfffdfffffd5g22/dddffddddff5ffffffd7dff5ffffffdffffdf6f6",
  "f7fffffffeeg10/efef7ffffffeefeffeff6ffefeeffffeffff6e6g14/e6efffe6f6ffe6g17/7g10/def5f",
  "ddffffff4fffdc6ffffdcfdffeg18/7f7fffffdfdfdfdfffffffffeffffeeg125/efefefffffffcfdfffdf",
  "ffffefefedefffffffeffdffdfeddfdg11/eg11/cg11/efefefcfeffffffdffcfffefefeffffffddfdfffc",
  "fffeccfffff6fff5ccfcffcffcf4c4g11/6feffeefcfcfcfcfdccfffde6fffeg12/cffefcf7f7fffffffff",
  "ceff5dcg28/cfecg10/eeffddfdfffcf5fdffeff5fefffeeef4f4ffffffcffcfcg12/ddfdfdfffffffdfff",
  "dg12/dffffdg24/dffdfdg14/ddfdffffffdfddfdf7dff6ffffffdefff5ffffffcffffcc7fff5fcdfffcff",
  "ff4c4dg15/cfdfffcfdg15/c6fff4g14/eg10/efffffeefffe6g12/dfffefffffefcfffffefffffffffeef",
  "fffeedfffe6dfffe7ffffeg13/dffffff7f7fffffffff6g19/7efeefffff7f7efeg12/effeffefeeff6fff",
  "feg12/6f6g11/ef7f6fefffffffff7ffffffffeffefeffffffeefeffeff6fef6f7fffffffff6f6g11/efff",
  "6fffff7ffffeef7fefffffffffefeg110/eeg20/effefeffffffeffeffeff6ffefe6g10/e6fffffefeeff6",
  "ffefffffeffefeeff7feffffffffeefeg109/7g22/ddfffddffff5ffffffdffff5g19/dfffdddfffdfffff",
  "7f7fffff7g17/7c6g10/ceffffeg24/7fffdceffffeeg11/efffdf7fff5fffff7fffff7f6g10/cffffff7f",
  "ffffffffef7ffdfffffc6ffffd7fffffffdffdff5ffc6f5fffffffff7ffffdeffffeef5ffdefffff6f7fff",
  "6fdffffffffdffdfff7cff6fffffffdfff5fffffffdfff4f7fff7ffdffffffff6ffffffffefffffeg10/dd",
  "ffdfffff7f7fffff7fffeffffffffcffcg15/ef7fffffefefefefffffffefefffffff7g13/6fffffffefef",
  "ffffff6fff7fffffffefefeg13/ecffefffffffeeeffffffffdffffdeeffffdffdffffffffeeeeffffeeff",
  "ffffffeedcffdfddfdffffffeffeg14/cfccfcfeg22/eg17/efffffe6g11/7ffffeg12/7g10/eg11/eg20/",
  "6ffddeffeffffffcffffdefefffcff4ffcfdcfffffffff7f7ffdddcfdcdd4fdcdcffdffffffc7d4fcfffff",
  "fffdffffefefeg19/cfefcdeffffdfccfffffefefffffffffefff6efffffdcfcddddfdd4fffdf6fefef6fc",
  "fcffffffdfccg112/ceg11/effffefffcffffecfffffcdcdffcffffcfdccffffeeffffffffcdddfcffffff",
  "cdcffdffffffcfdcfdg13/7f6fffffffffde4f5ddffffcdfef6g12/dff5f7f5eg10/7e6ffcdfcffeff6ffd",
  "5eff5eff6fec7fff6g15/7ffffffffddffffddfffff5fffdd7fffdffffffdff5fdf7g11/7g10/dffdfdd5f",
  "ffdffffffd7fffdffffffdffdfdg12/ddddffffffffcffeffe6g10/dffdffccccffffeefff6efffccdcfff",
  "cdcffffffffe7fefffedfffffffffcfecg14/dfffffddffffddfffddffffddddfffdg23/dfdffdffffffdd",
  "fffdffffffdfdffdffffffdfdfff"]

/-- Packed bitset 34 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask34 : Nat := sunMask% [
  "g18/ddffffd5fffdfffffffdg40/ddg31/7f7g55/7f7g45/7g16/dffffffdfffdd7fffffdfdg21/7ffffff",
  "fffdfdfdg159/dg10/dg44/dg51/dfffffdg45/dfffffffdfffdf7g23/7g16/ddg46/dg16/dg11/5g37/df",
  "ffdg42/dffdg33/7dff7g18/dffffff7fff7fddg27/dfdfffdg17/dffff7g37/7g59/7g57/7g363/7g141/",
  "7g22/ddfffdfffff5g31/dfffdddfffdg32/d7g107/7g14/dffffff7ffffdffffffffdg26/dffffffff5ff",
  "dffffff7f7g45/dfffdg43/dfffdfffffff7g407/7ffffffdffffff5fffdg12/dg44/dffffffdfddg32/df",
  "fdfdddfffdg134/dg27/dfffffddddg38/dddffdffffffffdffdg13/7f7g15/dg41/7f7fffdfffffff7fff",
  "ffffdg42/ddfffff5fffdd7fffdg25/7g10/dffffdddg10/dffffdg36/dffffff7g29/7ffffdddffffdg11",
  "/7ffffffdg33/ddg10/dfffffdddg27/dfdffdffffffddfffdffffffdfdffdg12/"]

/-- Packed bitset 35 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask35 : Nat := sunMask% [
  "g42/dg29/dffffdg33/7g10/eg21/eg26/7g16/effffff7ffeg32/7g229/edg11/dffdfefffdg23/dg13/e",
  "fffffeg35/eg11/7eg10/6g18/effffcg12/effffeg36/dg70/efffffeg41/dg12/dg29/dffdfdg32/dff6",
  "g23/cg12/dffff6ffdg15/cfdfffcg17/effffeg32/eg29/efffffefffffffffefffffeg11/efffffeg32/",
  "7g19/7efeffffff7f7ffeg21/efffffffeg56/eg17/eg42/effffeg122/eg26/eg15/7ffffe7g19/efff7g",
  "17/7feg149/dfffff5ffffffdg28/dg38/c7g10/eg30/7g10/eg18/7g17/7g32/dg11/dg14/dfffffdg14/",
  "dfffffeffdg70/dg38/dg53/eg47/eg23/eg14/cffeg24/efffffdg19/efffffffffefdg15/eg89/eg23/e",
  "g37/effeg12/efeg11/dg20/dffffffffefffffffffeffffeg17/eg23/cg17/eg24/dffffdg140/dg17/ef",
  "fffffffecfffffcfcdffdffffeffcdg38/eg32/7g13/6g12/dffdg17/7ffcg17/eff7feg36/dg11/dffffd",
  "g36/dffffdg86/eg11/dg15/eg41/dg11/dffffddfdfffdg65/"]

/-- Packed bitset 36 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask36 : Nat := sunMask% [
  "g19/dfffffffff5g19/5g23/dfffdg33/7g25/7g31/7f7g62/dg11/d7fffffffdg21/7f7fffffffffdfdg1",
  "59/dg31/dg23/dg51/dg28/d5g21/dfffdg35/7g13/7ddg46/ddg15/7g11/7g41/dg42/dffffdg32/dff7g",
  "24/dffff7g12/d5g18/dfffdg22/7g91/7g31/7f7g29/7g151/7g187/7g23/7g169/dfffff5g31/dfffdfd",
  "fffdfffff7g26/d7g45/dg23/dfffff7g153/7g11/df7fff7g37/dfffdg109/7fff7g301/7f7g11/5g61/d",
  "dfffffdfddg21/7ffffffdffdddfdfdf7g172/ddddfffffffffdfdg14/dddffdg39/7g13/7fdg29/5g11/7",
  "f7fffdfffffff7fff7fff7fff7g38/ddfffffffffdd7fffdg13/7g11/7g10/dg66/7g17/dg11/7ffffdddg",
  "57/dg10/ddfffffdddg69/"]

/-- Packed bitset 37 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask37 : Nat := sunMask% [
  "g12/dffff5ddfffff5g47/dfffdg13/7fff7ffffffdffffdf6f7g10/eg10/eg22/efeefffffffffef6g14/",
  "eeefffeff7fffeg17/7g13/7ffdg11/dfffffdffdg23/7fffffffdfdfdg141/eg17/dfffffefffefeg57/e",
  "fefffeg13/efffeg17/efcg22/e4g11/efeffeefffcfcfcfdfeffffeffffeg15/efcf7f7g13/5dcg28/cff",
  "cg14/ddfffffcf5fdfffff7fffffffef6f7ffffffcffcfdg12/dffdfdg59/dg31/7dff6ffffffdffff7g11",
  "/ecg18/4g16/dfdfffeg18/6fff6g31/efffffeg12/dg34/efffff6g24/dffffff7f7fffffffffeg19/7g1",
  "2/efeg12/effeffffeeff6g31/eg218/eg48/7g11/eg11/6g28/eeg135/dfffffffffdg31/dfffdfdfffdg",
  "13/7g18/c7g46/eeffffeeg15/dfffff7g11/7f6g10/cg28/6g23/6g29/eg11/eg17/7cff6g11/5fffffff",
  "dfff6fffff7ffdg17/eg16/dfffdg13/7g12/cffcg17/7fffffeg37/efffffffffefffffff6fff7fffffff",
  "efefeg247/dg31/cg11/7fffdfffffdf4ffeg14/6g15/efffeg23/edeffffdfdg18/efffeg11/dfffffeff",
  "fffffffeg12/dfcg113/cg17/effffffffeefffffdfddg10/ecg14/cddffcffffffefeg12/eg29/5f5ffff",
  "fffdfff6g19/dg13/6ffedg15/7effffeg21/7g14/ddfffff5ffffdffffdg13/7g41/7g46/eg17/cdecg32",
  "/eg17/cfecg110/"]

/-- Packed bitset 38 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask38 : Nat := sunMask% [
  "g12/bffffdfffffff5fffffffff5ffffffbg30/5fffdbffff7fffffff7fff5g11/dfff7ffffffffafeg10/",
  "7efffffffffa7f7ffe7e7fff7e7fffffffff7f7g14/a7efffeg11/afffffeffffff7g10/bff3ffbffbg14/",
  "bff3fff7g10/bffbfff7g11/7fbffbg14/3fff7g119/eeg11/cffffdfffffeeffffeg11/ccffeffcg10/eg",
  "12/effdg11/efedffcfdffffffcffcfefffeffffffeffbfffff9fcfcf7fffffff7e6f3ffaff5f6f4ffffbf",
  "fffff4f7ffaffffcfcf9fda6fff7eff7fef6f7f4g11/cf6fff6g11/efcg10/eefff6g18/bg18/4ffffafff",
  "f7effffefffff6afffffeffffefeafffffffffefedfcffcdfcfeag15/af8ffeg13/effffaebffefffdfdff",
  "fffffffbfffe9bfeffffffffcdfcf7fff6ffffffeffffcffffffffdfffeg12/5dff7f4dg15/efdff7eg18/",
  "6fff6g13/eafffffffffef8ffffecffffeafffefffffffdfffe6ffffffcfffffefffffffffeebfffe6ffff",
  "e6ffffefbffff7ffffe7bfffffdffff6f7f6ffffffeff3fffeeg14/7e6e7ffe6a3f6f6e7fffffbfff6ffff",
  "eebff6e7abg15/6f3fff7b7ffeffffefeabfeffffffbffbfffffffffeabffffffffeeebffbebbfefefbfff",
  "ffffffeffffaebg10/effffffbffefefbfeeeffffffeffeg12/bff3ffbffbg13/7bfd5ffbdddfff7f7g15/",
  "dfff7g15/3ffffdff7fdf5fffffdfff7abg21/493ffffffffb6c5fffcf5fef591fffffffff5ffffffbffef",
  "4b1ffb6ffffffbffffffbfcfdb5ffffeg112/efffeffffffbffffcfffffefcfffffffff4ffffffbg11/bg1",
  "2/dfff4fdfffdbffff7g11/5b4g12/a7feffffffffcdfcg17/7fffffff581f6ff89ffffeffff7f7fffddff",
  "4fff1fdffffffffbffef7f7f6fdbdffffcffcfffffeffffffff99feffd9fef69bg10/dbfff6d9f6f6f9fff",
  "ffffff6fffffefff7fffffffefff7fffffef79bf6f6ffffffdffff7e7f6ffffffff81ffffd9fffdcffffff",
  "ffeffc1ffffe7ffffa3ffffebfffdg11/5f5fdffffffffb3fff7f3fff7b7ffffcffcg15/7fdfcfbfcg18/b",
  "ff3f7ffffffbffffffcffffbffffcf4fffffeg11/efbfcbcg12/effefffffffffbfffffffff79ffffefffe",
  "f7g11/efbffffebfffffffffe9g17/bffff6fbfcf7fdffffcdfcfeg17/eg23/7fffff6g11/7ffffeffffff",
  "6g23/7g28/bdcffdg11/ea7efffb59fffff8g15/bdfffdf5afffefefffffbffff79ffce7ffffffcffcfeff",
  "feg20/8bfffefffffefffffefbfeffffffbffbfffcg11/dbbfffefffffffffefffffffeffffffcg113/eg1",
  "7/cffcffcfffffffffefcdffedcdfeffcg15/edg24/dffcedfdffefcffcfeg13/5fdfffffffcf7g15/df1f",
  "ffcg11/cf7ffadg10/eefff7effffefeg15/eg12/efeffefccffcf6fffffffff5ffffffffcff6f4g11/5g1",
  "2/effde6eg10/6fff4efffffefcffcg12/bffbffbfebffffcbffeg11/bf99fffdedffffebfff5fffffd9g1",
  "5/effbffff9bffedbdffefcdfffffff7g12/bddffdfd9ffffffff5bfdfffbfdfffffbfffbg28/7ffbfffff",
  "dfffbfbfffffdfff"]

/-- Packed bitset 39 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask39 : Nat := sunMask% [
  "g111/7ffffffffeg37/eg12/7g16/efffeg38/7g23/7g53/7g169/eg41/eg30/eg10/eg11/7efffffeffff",
  "6g23/eg12/effffeg17/eg17/eg12/effff6g53/eg131/6ffffffeffffeg29/7g18/efffffeg47/effffff",
  "feg29/efffffefffffffffefffffeg11/eg28/effffffeff7g19/7efe7fffff7f7ffe7g19/eeg20/7g13/e",
  "ffeffeg30/efeffffffffeg59/eg110/eg44/eg23/eg179/7g74/e7feg11/eg17/7fffffffff7f6fffffff",
  "feg14/efff7g13/efff7g13/eg47/7g62/eff6g32/eg68/eg23/eg47/eg38/effeg29/eg20/eg50/eg66/e",
  "g61/eg15/efeg11/eg29/eg26/efffffeg41/eg188/effeg12/efefffeffffeffeg15/eg56/7g47/7ffeg1",
  "7/effffeg342/"]

/-- Packed bitset 40 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask40 : Nat := sunMask% [
  "g35/7ffffffbg101/bfffffffefffffeg45/bg47/bg17/bg304/7ffffffbffff7ffffffbg88/7g48/eg11/",
  "eg131/eg34/7g18/efffffeg47/efffffffeg29/efffffefffffffffefffffeg11/eg673/ag32/7fffffff",
  "faff7ffffffffeg29/bg11/bg119/eff7g38/efffffeg99/bg11/bg55/eg53/eg29/bg87/eg59/bfeg15/e",
  "g13/ag29/efffffbfffffbfffeg65/bg19/bg177/efffffffeg21/eg29/eg77/eg17/eg35/eg31/eg29/ef",
  "ffffeg15/eg124/7g12/bg16/7bfffffbfffffffbfffbg31/bfffffffffbg11/"]

/-- Packed bitset 41 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask41 : Nat := sunMask% [
  "g17/dfffffff5g47/dfffdfffff7fffffff7fff7g11/dfff7g21/7g11/7f7fffffffff7f7g11/7g45/7g13",
  "/7g23/7g53/7g123/eg17/dfffffefffffeg11/cfffeg29/dg11/efefffeg11/cfefffeg17/cfcffffffff",
  "f7e6f7fffffdfff4g11/ef7ffeffffcfcfdfdf6fff7effffeg17/cf7g17/cg53/cfffffffff7g11/7g26/e",
  "dfdffeffcfeeg17/cffeg27/dfdg13/efffeffffffffeffef7fff6g20/dfffeg13/dffff4dg17/dfffeg18",
  "/6fff6g31/efffffeg12/dffffeffffffdg22/efffff7g11/7g12/dffffff7f7fffffffff7g19/7e6e7fff",
  "ffffff6eg15/effffeeg18/6g15/eg218/eg22/7g23/7f7g23/7fff7g24/eg112/eg23/cfffffffffdg37/",
  "dfffdg32/e7fefffffffffdfdg17/7fffffffdddfeffcdffffeg11/dffcfffdfdg13/7f7f6ffffffffcffc",
  "fffffeg19/6g17/efffef6g17/eg11/efffffffffefffffeg13/7e7f6fffffffff7fffffffffdcg11/d5ff",
  "ffeg28/df5fdfffffffff7fff7f7g10/cffcg17/dfcfffcg37/efffffffffcfcfffffeg11/efffeg14/eff",
  "eg25/eg17/effffffeg10/eg23/eg12/effeg128/eg15/e7effffddfffffdg16/dfffdfdffffffeg10/7g1",
  "2/cg29/cffffefffffefffffefffeg25/dfffffefffffffffeg14/cg113/eg20/cffcfffffffffefcdfffd",
  "cffeffcg15/edg34/efcffcfeg13/dfdfffffffcg17/dfdfffcg11/effffedg11/effffeffffffeg30/eg1",
  "0/6fffffffffdffffffffcffef5g29/6eg10/6fffeffffffefeffeg26/efffeg19/eg33/eg131/"]

/-- Packed bitset 42 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask42 : Nat := sunMask% [
  "g434/eg23/eg17/dfffffcg41/dg11/eg231/eg13/eg17/cg21/eg25/dg11/eg15/eg13/dfffeg13/dg23/",
  "dfffeg47/efffffffcfffffeg23/cfffffefffffffffefffffeg11/eg283/dg47/dg65/dg53/eg221/eg47",
  "/efffffeg47/eg137/cg17/efffffeg53/eg113/eg53/eg47/eg131/eg15/eg13/eg29/eg53/cg225/efff",
  "ffffcfffffcg15/eg25/dg11/eg69/eg17/eg35/eg31/cg35/eg243/"]

/-- Packed bitset 43 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask43 : Nat := sunMask% [
  "f7f7777ff777f77777ffffff7f7fff777f77g12/77f77f777777g12/77f77ff77fff7f7777ffffff7777f7",
  "7f77f777f7f77f77ff7777f7ffffffff7ffff777g15/777ff77f7f77f77f7g12/7777f77f77f7g14/77f7f",
  "ff77f5d555fffffffdffddf5ff7df5dd75fddfddg13/5d55ff5f555fddddffdffddf5f7ddf5f555fffffff",
  "5d7dff7f7f7f77ff77ddffddf7ff75dfffdd5fffdf75fff5ddffddffffff75ff7d55ffdf5fff5dddfffd57",
  "ff5d55ffd5g12/d5ffd57ffff77ff7775df557d5f557dffddf5ff5df55f57fdfffdffffffff5f75f55f557",
  "5ff5f7ddffffd7f55f55f5d75fff77ffffff5df5df7ff77f7fff777ff5755ff555dfffdd5ff5df5ff575g1",
  "5/75d5ff555fffddddffffd5ff55ddffdddfff555ffffff5ff5f57ff777f7f7777f7777777777ffffff7f7",
  "7g32/7f7777ffffff77f77f7777f77f7777ffffff777ff77f7f77ffffff7f7777df5d55dfffdd5f75df5f5",
  "55dg12/7ff75d5f55557f7ff7ffffff5ff75d5f55dd5ffd55ffffff7ff5df7ff77777f7775f575555575fd",
  "fdfdd5ff7df5f5f55g12/75777f7557555f5755fddffd57f75d75f7d5dfffddffffffd557d57f77f7g108/",
  "77f777ffff77g12/7ff7fff77777g18/777ff77ff777g12/7777g20/7ff7777fff7f5d55555d5555dfddfd",
  "5f75df5df555ddddfdfffffffd7f5d5d5f555f5555ffffff5ff55f5d55d5g12/5f55d57f7777g108/7ff77",
  "77f77f77ff777ffffff7f77ff7f7777g14/777ffff7777ff777ffffff7ff77ffff7f7g12/7f77f7ff77777",
  "7f7775d5555777f77dfdfdd5f75df555555dddfddffffff77775d5555557f5d55ddddfd57f55d5555d5dfd",
  "dddffffff7777f77f77777ff7775dd755ffffffdfdfdddf77df7dff55g12/7f7ffd5d57d5ffffffdddffd5",
  "fff5d5d57dfdfdfddffffff5d57f57f7777fffffffd575f55575fdfdfdf5f77df55575fdddfdfffffff75f",
  "75f55d75f5fd7dfdfdfff57ff5f55d7ff5ff75ffffffffd57df7f7f7g109/77f77ffd5755ffffffdfffdd7",
  "f77df555755g12/75775d5577555f5f55fddffd57f77d5557d5dfffddffffff5577d57ff77777f7777f777",
  "777777fffffff7f77ff7777f7g12/77777f7777777f77g11/77f7777f7g12/7777f7g114/77ff7f5fff5f5",
  "7ff5fdfffdf5fffdfdfffdg13/77ff5f57ff5f5fff7g13/57ffdf7fff5fffffff57ffdfffffff77f7775f5",
  "f55ffffffdfdddd7f7fdf5f55d7g18/dffdfdff5555ffffff5ff55d5757f55fd555ffffff5755d57f77777",
  "7f7775d75555f5555dffddd7f75df555555dfddfdffffff75775d5555555f5df5ddddfd57f55d5555d55f5",
  "555ffffff555dd57f7f7777f7ff7f77ff5f7ddddffdfd5f75df5575ddddfdddffffff7577dd5575dd5f75d",
  "dg12/5f75df5f75dfffffff7575fdffffff7ff7ff5d755555755ddffddf5f75ffffffffddfdddffffff75f",
  "77d557555dffdddddfdfd57f55dddffdd5f7575ffffff5775d57f777777ff77dddddd557d55dfdddd5f7df",
  "fffffffddddddffffff777f7f5f5d5d5f5d55ddddfd7fff7f555fdfff7f77ffffff555dd5ff7f7777f7775",
  "f55f7555557dfdddf7f7ddf55555g13/77777f777777df5557ffffffdffddfffffffff5557ffffff555ff7",
  "7f7777ffffff7df55f75f555fffddd7ff5df77f55dfdfdddg18/7ff555fdfdfdfffddd7df5d5g13/dfddd7",
  "ff7777ff7777fff775dd555dfdfdd5ff5df5dd755g12/7dff5d5dd5555fd555ddddfd5fff5d5df5d55fdd5",
  "5ffffff5dd5f5fff777"]

/-- Packed bitset 44 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask44 : Nat := sunMask% [
  "g11/7f77ff7ffffff7f7g22/7fffff7g17/7fffff77fff7g17/7f7ff7g114/7f5g15/7ff7ff7fdg23/57g1",
  "0/dfffffffff7f7ffffff7g14/7f7fff7fffffddfffffffff7ffffff7fffff7dfff7ddg10/77ffffd7g10/",
  "ddffff57ffff57g22/7ffff77fffff5ff7ffffffffdffdff7ff5ff5ffdffdg14/7fffff5ff5ff5ffffffff",
  "dff7ffffffff5g20/7g11/7f7dffff5dffffdfffdffdffdf5g15/7fffffdfffffffdfffffffff5fdfffdfd",
  "fff5f5g21/7ff7f77f777fff7ffffff7f77g44/77f7ff777fff7ff7f7g12/7f7fffffffff7ffff7fffffdf",
  "ffffdffffff7f7dfdg12/7ffffffffdff7f7g21/7ffdf5g12/7ffff7ffffffdf57f7f75fffdfdfffffffff",
  "5fdff7g12/7ff7ffff57ff7f57fffddfff5ff7ff77f7f7g18/7f7ff7g108/7ff7f7g29/7g42/7ff7g26/7f",
  "ffff5d5ff55d5ff5dfdffdff77ff5ffff5dddg11/7ffffd5fff7f57fdffffff5fffff5f5ff5g18/7f77f7g",
  "111/7ff7f77f77ffff7ffffff7fffff7f7ff7g14/77fffff7fffff7ffffffff7ff7g28/77f7fff7f7fdf5f",
  "5f7fffffffffdfff5g27/dfffffffdfffffffff7f5fdfffffffffdfdg15/7f7fffffffddg11/dffdffffff",
  "fdfffdg19/d57fffffffffddffdfffffdffd7fffffffdg242/dffdffffffdffffdff77ffdf5ff5g14/7fff",
  "ddffffdfdffdfddffffff7fdd75ff5g30/7ff7ff777fffffffff7f77ff7f7g15/7ff7fff777ff7ff7g11/7",
  "fff777g242/7g23/7fffff7g41/7g155/dffffddffdfdfffdfffffffffdg16/ddfffffffdg20/dffdg26/5",
  "df5fd77ffffdfffff7ff5g20/77f7ffd5ffffdffdfdddfdfd57f5fddffffd5ffff5g12/7ff7ff7ffff7fff",
  "ffdg36/777fffff7dfffffffdfffdfd7g31/7ffffff7f7ffffff7f7ff7ffffffff7g23/77g10/77g23/7f7",
  "g14/77f7fffffffdfffffdfffdfffffdfff7g37/dfffffdfffffdg35/77g13/dfff7fffff7fdff5g24/7ff",
  "fffffdffd7ffffd7ffffdfffffdg17/7"]

/-- Packed bitset 45 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask45 : Nat := sunMask% [
  "g243/7ff7fdg23/d7g10/dfffffffff7f7ffffff7g16/7g34/dg17/7g17/dg11/7g55/dfffffdg23/dffdf",
  "fdffffffffdg11/dg35/dfffffdg11/dffdg17/7fffffdg17/7g11/dg145/dg14/7dfdg21/dg31/5g17/7g",
  "14/dfffffdfffffffff7g17/7ff7ffff57ff7f57ffffdfff7ff7ff7g25/7g114/7f7g29/7g107/dg20/dff",
  "fffdg17/dffdg140/7fff7g59/7g163/dg34/d57fffffffffddg20/dg252/dg13/5ff7g14/7fffffffffdf",
  "dffffddffffff7ffd75ff5g37/7g13/7ffff7g18/7g11/7g11/7fff77g471/dffffddg35/ddg28/dg36/7g",
  "13/5g21/7f7ffdfffffdffdfffdffffdff7fffffffdg24/7ffff7g42/7f7fffff7dg14/7g38/7ffffffff7",
  "g38/7g10/77g41/7g19/dg53/dg144/"]

/-- Packed bitset 46 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask46 : Nat := sunMask% [
  "g240/7ff7ff7g26/7g29/7g51/dg35/dg11/7g55/dfffffdg23/dg62/dffff5dg38/dg23/dfdfffff5g132",
  "/7g10/dg12/7ffdfdg21/dg26/7ffff5g17/7g35/7g180/7ff7f7g29/7g42/7g41/dfdffddg11/dffffddg",
  "35/dfffffdffffdg140/7fff7g11/7fffff7ffff7g36/7g163/dg10/dfffdg21/7fffffffffdfffdffffff",
  "ffdffffffffdg264/dffff7g31/dfffffff7ffdf5ff5g30/7ffffff77g15/7g17/7g11/7g18/77g243/7g2",
  "3/7fffff7g41/7g155/dffffddffffffffdfffffffffdg16/dg29/dffdg33/7g13/5g20/7ff7g14/ddfdff",
  "fff7ffdffffd5g23/7ffff7g42/7f7g18/dfd7g47/7g112/dg53/dg56/dg50/dg11/dg24/"]

/-- Packed bitset 47 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask47 : Nat := sunMask% [
  "g224/5g21/7g47/7f7g94/dg11/7g49/dfffffdfffffdffdg20/dffdffdffffffffdg11/dg35/dg44/dg17",
  "/dfffffdfffffdg158/7ffdg14/7ffffffffdff7f7g21/7g17/7g16/7g36/7g11/7g11/7g143/7ffff7g29",
  "/7g42/7g36/d5ff5ffffffdfdffdffffffdffff5ddg17/dg16/dfffffdf7ff5g23/7g116/7ff77g37/7g21",
  "/7g40/7fffdf5g15/dg27/dfffffffdg11/dg13/dg17/7fffffffddg14/dfffffffdfffdg19/dg24/dffff",
  "ffffdg245/dffffffdffffdff7ffffffff5g18/ddffffdfdffdg12/d75ff5g378/7g41/7g155/dffffdg19",
  "/dg16/ddg28/dg131/7ffff7fffffdg36/7f7ffffffdg14/7g40/7g20/7g62/7g14/7ff7fffffffdffffff",
  "fffdfffffdg41/dfffffdg41/7g14/dfffffffff7ffffdg24/7g10/d7fffff7g28/7"]

/-- Packed bitset 48 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask48 : Nat := sunMask% [
  "f7fff7fffffff77ff7ffffff7f7fff77g16/7ffffff7g16/7ffffff77fff7g17/7f7ff777f7f77f77ff777",
  "g11/7g23/77ff77f7ffff77g14/7777ff7ff7g26/5df5ffffffffdfffff5fffff5df7fffffdg14/7ff5fff",
  "ffffffdfdffdffdg167/dfffffdg83/dfd5ffff5dffffd5g28/d7ffdg13/dfffdfddffdfdfffffdg17/7f7",
  "f7f7ffffff777ff7ffffff7f7g45/7ff7ff7777f77ff7g16/7ff7ffffff7f77ffdfffffdfffff7f7dff7ff",
  "5g14/7fffff5ff5g14/5ff7ffffffff5g20/7fff7fff75fffff57g10/5fffff5ffff7g12/7dffff7fffff7",
  "ffffffdffff5g11/dg131/7ff7g29/7g20/7f7fff7ff7g14/7f77g23/7ff7fffff5f5dfd5fdff5ffffff5f",
  "7dff5ff5f5g14/7ffd5f5fff7f77ffffffff5ff5ff5f75f5g20/7ff7g111/7f7ff77ff7ffff7ffffff7fff",
  "ff7ff7f7g14/77ffffffff7ff7g11/7g28/77f7g111/7fffdd7fdffffffffdffdfffffffdfff5g14/7ffff",
  "d57fffffffffddffdfffffdff57fffffffdg14/77f7fffffffdd7ff57ffffdfffff5f7fff77f7ffdddffff",
  "fffff7df7ff55d7ffffffffdfffff5fffff55d7ff5ff7g14/7f7g111/77f7fffd57fdg18/55f7f7g18/5d7",
  "7fffffffffddfff5ff7fd5f57f5g18/7ff7f7ffffff7f77g14/7f7g27/7777ff7f77g11/7ff7777f7g240/",
  "77f7ff7g17/7fffff5g32/7g11/5ffdfdfff5ff7g23/7ffff75fdg21/5fdffddg10/77fdfff5ffff7fffff",
  "ddfdfff5fdfff7fdfff7fdg14/7fff7ff7ff7f77ff5f7fffdffffd5ffdff5df5ffddfdffffffff7d77fd5d",
  "7ffffff7g14/5f77ff5ff7g26/7f7fffff7fffffffff7f7g21/7ff7ff7777g17/7ffffffff7ff7g20/77ff",
  "fffdfdfd757ff5g30/7f7ffffffdff7f7fffffffff7fffff757g27/7ff7ff7f77ff77g12/7fff77f7g14/7",
  "f7fff7777g44/7f77fffffffffdfffff5fff5g13/7g35/dfffdfffffdg43/ddffddfdfffdfffffddg17/df",
  "ffddddg21/ddfffddffffdg18/"]

/-- Packed bitset 49 in the quad geo3r10pos z certificate. -/
noncomputable def certificateQuadGeo3R10PosZMask49 : Nat := sunMask% [
  "g13/77ff7ffffff7g54/7g22/7f7ff7fff7f77g44/7fffff7fffff7g14/77g46/dfffff7fffff5dg25/7ff",
  "fffffffdg268/dffff5dfffffdg32/dg13/dfffdfddffdfdfffffdg21/7f7fffffff7fff7g69/7g44/7ffd",
  "ff7ff5g23/dg26/7g20/7fffffff7g29/7g31/dg148/7ff7g29/7g44/7f7g33/dfdfffdfdffdffffffdfff",
  "ffdffffdg20/dg15/dfffffdffffdg137/7ff7g15/7fffff7ff7f7g15/7ffffffff7ff7g11/7g28/77f7g1",
  "11/7fffddg11/dg10/dfffdg20/57fffffffffdfffdfffffdff7ffffffffdg242/dg21/dff7f7g18/dg12/",
  "dfffffff7fddf5ff5g30/7f7g47/7fff7g18/77g243/7ff7g20/7fffff7g32/7g11/7g152/dfffffdfffff",
  "dffdffffffffddg16/dg29/dg71/7ff7fffff7g17/7ffffffff7g40/dg30/7f7fffffffff7g11/7g47/7g8",
  "9/7g12/dfffffffffdg53/dg49/dffffdfdfffdfffffddg46/dffffddffffdg18/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R10PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo3R10PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo3R10PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo3R10PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R10PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo3R10PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo3R10PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo3R10PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo3R10PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo3R10PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo3R10PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo3R10PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo3R10PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo3R10PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo3R10PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo3R10PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo3R10PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo3R10PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo3R10PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo3R10PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo3R10PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo3R10PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo3R10PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo3R10PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo3R10PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo3R10PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo3R10PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo3R10PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo3R10PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo3R10PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo3R10PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo3R10PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo3R10PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo3R10PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo3R10PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo3R10PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo3R10PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo3R10PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo3R10PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo3R10PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo3R10PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo3R10PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo3R10PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo3R10PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo3R10PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo3R10PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo3R10PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo3R10PosZMask47
private noncomputable def m48 : Nat := (sunMask% ["g3240/"])
private noncomputable def m49 : Nat := certificateQuadGeo3R10PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo3R10PosZMask49
private noncomputable def m51 : Nat := (sunMask% ["g3240/"])
private noncomputable def m52 : Nat := (sunMask% ["g3240/"])
private noncomputable def m53 : Nat := (sunMask% ["g3240/"])
private noncomputable def m54 : Nat := (sunMask% ["g3240/"])
private noncomputable def m55 : Nat := (sunMask% ["g3240/"])
private noncomputable def m56 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [36308, 81882, 25260, 74552, 28292, 25434, 115849, 80367, 25368, 38719, 35516, 118949, 141188,
    85118, 27453, 32870, 51634, 47958, 20457, 206, 343, 20341, 189183, 213925, 79301, 95813,
    231896, 39223, 51937, 212069, 59354, 74683, 655, 59392, 70395, 79251, 248225, 70454, 47699,
    85303, 102565, 74598, 108570, 102368, 115935, 118184, 47140, 247960, 151188, 39600, 241240,
    60094, 130386, 75094, 166527, 118681, 206365, 48425, 9280, 206346, 102897, 102696, 211193,
    21651, 36745, 110261, 230822, 100318, 47727, 131109, 52315, 93417, 137070, 21068, 76803,
    50895, 21671, 107495, 1567, 110145, 310108, 231964, 47435, 26365, 25971, 100592, 156846,
    122339, 1508, 1401, 102400, 102670, 116341, 46206, 110005, 52934, 237028, 156898, 53356,
    253984, 35987, 100561, 70895, 25639, 75046, 46176, 74854, 228314, 50036, 241903, 214275,
    120516, 119015, 169022, 96138, 53656, 37299, 224403, 76100, 1348, 10993, 40469, 313911, 61313,
    249629, 29608, 11271, 248288, 269267, 157872, 102813, 27574, 27588, 294006, 29529, 45914,
    245431, 121499, 29651, 26715, 1459, 146041, 169307, 104683, 29318, 72002, 112133, 230940,
    138567, 54835, 157984, 29352, 242035, 181012, 142300, 3616, 102428, 100897, 101803, 103276,
    279518, 122455, 169616, 4924, 96489, 55123, 144538, 40634, 124414, 197634, 143166, 77573,
    40683, 166587, 87311, 55358, 263430, 184202, 77653, 225048, 120575, 77695, 26898, 218133,
    291868, 186117, 193264, 46429, 219511, 199686, 97503, 213602, 12654, 158716, 259326, 249917,
    203447, 152578, 138802, 81165, 138830, 54118, 12814, 118374, 63579, 72305, 72345, 94721,
    29987, 120863, 14058, 158842, 230965, 12953, 249717, 37851, 95501, 95544, 22514, 136328,
    13063, 214219, 179279, 268346, 111404, 163434, 165760, 169575, 158539, 180994, 269299, 87229,
    208527, 29788, 252706, 3698, 3728, 83171, 12156, 232157, 41705, 76301, 212641, 91674, 83698,
    12274, 54045, 80928, 107672, 236959, 230518, 143850, 131505, 147090, 199099, 120765, 111658,
    107949, 50093, 72834, 232488, 111691, 63435, 79471, 22730, 111720, 61740, 62649, 77327,
    266291, 173535, 40339, 147252, 164007, 27930, 11535, 62842, 169465, 145929, 96763, 246171,
    83313, 101026, 50318, 232532, 152715, 257187, 208408, 3036, 252536, 55668, 13728, 141699,
    12969, 259152, 130617, 118384, 322099, 300683, 242599, 261995, 306860, 235317, 198203, 81443,
    262032, 88338, 66332, 66366, 305404, 242774, 75673, 42728, 94311, 112961, 112986, 113002,
    278358, 306909, 81482, 278409, 93195, 323539, 6291, 297082, 200895, 66569, 27075, 313545,
    249015, 246811, 280959, 80084, 196678, 259900, 43476, 117582, 15922, 193400, 160554, 293020,
    264441, 38047, 265335, 308819, 67094, 261119, 160646, 43841, 126421, 179731, 190864, 233724,
    295397, 7078, 84457, 279270, 209808, 84478, 275150, 160896, 275152, 283814, 16451, 160940,
    126477, 92946, 273934, 18011, 307340, 119653, 326637, 296393, 183146, 74171, 58321, 90505,
    74194, 320778, 165206, 327422, 58462, 210551, 192430, 282320, 99298, 68916, 212278, 295682,
    183286, 99403, 270791, 44944, 272096, 221262, 210697, 295773, 115311, 81759, 244328, 313210,
    309788, 299875, 285762, 135020, 311289, 239842, 46906, 135035, 99650, 227636, 273317, 273687,
    162687, 234593, 135131, 128904, 99780, 104029, 273707, 256269, 282471, 90887, 45425, 128954,
    294478, 301580, 304224, 127971, 74426, 308506, 150511, 91011, 298997, 101651, 91066, 231392,
    100142, 49887, 100179, 249695, 256031, 183621, 323644]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [20090, 27238, 203122, 58939, 136949, 59012, 20109, 123713, 25358, 51563, 58974, 47085, 49,
    94364, 47600, 236043, 206330, 28436, 154514, 185594, 70159, 204548, 184421, 165411, 214118,
    271488, 36429, 28453, 121667, 293032, 28568, 241822, 185048, 70119, 51631, 26021, 740, 76669,
    20272, 59108, 198505, 137046, 29095, 273754, 221596, 228870, 59259, 145150, 20388, 39667,
    52394, 85455, 21048, 52286, 75978, 3309, 20502, 8570, 50031, 76835, 244784, 116131, 196334,
    137933, 110163, 33263, 21077, 261141, 75246, 79699, 110877, 207354, 23160, 36391, 1386, 52806,
    151168, 49980, 91313, 70913, 52625, 52350, 38811, 60421, 92834, 244590, 191302, 196375,
    297689, 128290, 180653, 22440, 82288, 11939, 59839, 138215, 28683, 198630, 21118, 75993,
    212081, 70708, 52768, 191002, 145285, 27498, 146771, 116850, 72593, 22400, 100537, 10176,
    204760, 116180, 152182, 61599, 53104, 217298, 93621, 116527, 94676, 278080, 137944, 172471,
    307458, 141538, 128433, 182293, 40739, 54052, 61657, 108865, 77668, 158700, 11501, 298636,
    311608, 40372, 4462, 276795, 146646, 41612, 41839, 116738, 83904, 5126, 165552, 222255,
    209373, 323658, 43391, 240352, 149140, 293440, 289638, 313872, 315706, 185251, 238973, 162220,
    227841, 150588]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [25764, 31656, 58997, 203145, 118931, 393, 8150, 79841, 203276, 102626, 237051, 10387, 228340,
    20641, 153978, 121703, 22165, 121742, 23182, 172406, 96585, 63448, 46175, 206465, 319304]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25764, 8150, 47974, 165, 8405, 85203, 35869, 203276, 121742, 27473, 236573, 124306, 20641, 464,
    153978, 135850, 22165, 154637, 10387, 23182, 172406, 97003, 37001, 119872, 61665, 63448,
    155345, 94395, 172653, 238359, 206465]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [31656, 203145, 118931, 31688, 393, 47096, 79841, 102626, 25833, 237051, 228340, 48368, 50739,
    121703, 151095, 121740, 189852, 95312, 208184, 108913, 96585, 46175, 105443, 238359, 181305,
    203880, 206465, 120952, 58214]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [25764, 203145, 118931, 8165, 8150, 47974, 79841, 70431, 8405, 25833, 22159, 31902, 121703,
    85357, 154637, 10166, 172406, 124306, 96585, 121805, 208431, 238359, 203880]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27238, 58939, 136957, 20109, 59012, 51563, 58974, 47085, 25764, 53, 236043, 35869, 70064,
    59108, 47974, 204548, 70159, 174831, 27288, 241822, 188285, 92378, 271488, 204294, 51631,
    36391, 26021, 740, 109892, 198505, 214118, 28453, 85203, 95720, 20272, 8405, 79675, 36632,
    82991, 80214, 93295, 70913, 36609, 168386, 480, 8570, 50031, 85357, 22165, 213550, 21477,
    3311, 28471, 145606, 244784, 207300, 52625, 52768, 84846, 22191, 154637, 221596, 94176,
    287157, 27498, 261141, 75246, 156890, 82288, 23160, 94164, 464, 22159, 151168, 33234, 100423,
    116131, 33968, 52350, 118173, 38811, 196334, 121742, 22285, 79699, 207354, 154947, 60634,
    53104, 198638, 52806, 1520, 75074, 9166, 20848, 21048, 131027, 21077, 92834, 297689, 72593,
    22400, 100581, 29311, 199485, 104744, 124306, 119872, 13803, 287116, 182295, 26977, 156556,
    120827, 274256, 75993, 48462, 212081, 173761, 151074, 146771, 128290, 116850, 131592, 219560,
    318441, 84989, 172406, 278080, 103155, 137944, 219663, 141538, 180291, 158046, 131662, 63197,
    4911, 34275, 263790, 96467, 107824, 55309, 83198, 61657, 121542, 205805, 61665, 168410, 63448,
    97405, 121805, 158700, 11501, 311608, 242238, 146545, 208349, 100709, 141686, 276795, 41120,
    63972, 182353, 146646, 41604, 83920, 138878, 41162, 208431, 165552, 310710, 221920, 222255,
    318467, 282969, 112878, 318929, 176699, 194852, 117518, 84322, 125963, 323658, 283761, 319524,
    215188, 238359, 201143, 133586, 155667, 126334, 275070, 317962, 306053, 289638, 119955,
    185251, 58297, 262762, 284711, 222876, 99279, 312724, 165282, 249499, 45054, 325528, 134981,
    318563, 196831, 282448, 251722, 253198, 285855, 178800, 323717, 45602]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [123727, 39159, 203122, 185594, 8150, 28436, 38690, 51447, 121667, 184421, 153978, 130991,
    293032, 51974, 185048, 154514, 39258, 165411, 74709, 52394, 60401, 70745, 52286, 204462,
    91313, 137933, 137046, 70119, 59259, 135850, 52764, 228240, 60204, 60316, 75978, 11939,
    198541, 20502, 9224, 52531, 60421, 27473, 244590, 196383, 3316, 23182, 152182, 22493, 158219,
    217298, 116527, 97003, 63125, 122116, 108865, 77668, 4462, 111211, 94395, 116738, 83908,
    278163, 172653, 209373, 173133, 253228, 107353, 319758]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [20090, 43, 240033, 58994, 59025, 38690, 69953, 8150, 165, 165411, 51447, 115862, 123604, 32435,
    257320, 177, 20686, 155080, 85323, 193968, 204448, 70119, 36378, 20641, 39667, 52394, 118247,
    3324, 26508, 61599, 158219, 97003, 214320, 248825, 108865, 77668, 61748, 116738, 83908,
    172653, 88252, 66208, 209373, 67257, 28187, 255016, 213971, 316344]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [20090, 123713, 94364, 8165, 8150, 177, 47600, 8919, 121667, 184421, 293032, 185048, 76669,
    185594, 154514, 198468, 52394, 52816, 165411, 70431, 28739, 108793, 137046, 52286, 70119,
    36378, 82267, 52764, 70745, 137933, 104511, 10166, 11939, 59259, 59839, 9695, 70708, 26125,
    244590, 152182, 61599, 93621, 240265, 128433, 63303, 77668, 4462, 111211, 83904, 172653,
    209373, 203880, 285563, 255016]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [20090, 58994, 115862, 109812, 198468, 177, 51447, 123604, 154514, 76669, 25474, 52388, 28739,
    91313, 76029, 52816, 108793, 51884, 36378, 82267, 123884, 10166, 31902, 25940, 71057, 9695,
    70708, 8973, 118247, 27473, 257320, 145285, 3316, 158219, 214320, 206129, 63323, 108865,
    235000, 242209, 154408, 158825, 48696, 62959, 116738, 88252, 67196, 28187, 255762, 213971,
    107353, 298884, 234838]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [20090, 58939, 20099, 58974, 47096, 203145, 94364, 198468, 236043, 49459, 206330, 31688, 82747,
    184421, 185594, 118661, 104157, 76669, 154514, 70159, 80401, 109824, 740, 59385, 47600, 28453,
    50739, 79591, 25474, 59108, 79841, 241822, 293032, 93302, 185048, 51631, 25785, 464, 20388,
    228870, 79609, 145150, 121703, 39642, 207919, 82267, 28683, 104511, 102626, 59192, 74839,
    8491, 85455, 191002, 121740, 131003, 21077, 95312, 25833, 8570, 138215, 77817, 118235, 93375,
    171938, 144182, 123884, 39787, 52816, 28739, 21048, 287157, 52225, 175186, 110877, 30207,
    152182, 151095, 91313, 26073, 36601, 70708, 84846, 1362, 60421, 21490, 146771, 77276, 123637,
    10166, 82288, 60634, 104744, 172471, 206155, 63303, 54052, 96585, 156467, 141686, 41839,
    48462, 212081, 71685, 52625, 248683, 53225, 155184, 22400, 22440, 10176, 204760, 93114, 93621,
    71988, 11345, 208184, 108913, 137944, 222642, 240265, 128433, 276759, 138975, 163689, 79434,
    123658, 121540, 124473, 77668, 63384, 208211, 81064, 232171, 272354, 163968, 285953, 62618,
    282780, 40921, 244779, 257740, 63490, 128384, 143488, 169439, 41468, 311608, 175810, 199744,
    239940, 83349, 276795, 105443, 79475, 55560, 71617, 147404, 112672, 54155, 83920, 228298,
    310710, 186645, 288403, 326507, 300706, 186680, 133451, 306039, 238359, 308814, 148552,
    254775, 203880, 133596, 313400, 323669, 278467, 148970, 302105, 38080, 305477, 58125, 161967,
    215870, 324155, 273265, 262762, 313163, 162220, 290230, 45054, 227526, 196810, 196831, 123402,
    99680, 221425, 121345, 108491, 19543, 251700, 173583, 190470, 312141, 268501, 272165, 150588,
    298531, 253819, 154315, 323717]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [27238, 25358, 203122, 59012, 136949, 123713, 118931, 49, 393, 198505, 51563, 121667, 33263,
    52286, 48368, 70119, 59259, 50031, 196334, 276673, 20272, 165411, 214118, 271488, 36429,
    244784, 145328, 75246, 3309, 196375, 237051, 116527, 29097, 28568, 59839, 25941, 151176,
    49980, 131126, 137999, 82656, 75978, 297689, 212600, 94676, 229386, 182293, 243904, 61657,
    46175, 63699, 165552, 222255, 206465, 155612, 293440, 308439, 227841]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25358, 59012, 47085, 8165, 109812, 51563, 198505, 53, 123713, 70119, 70431, 22159, 33263,
    47974, 271488, 221596, 28471, 204548, 121667, 36429, 50031, 20272, 165411, 214118, 94164,
    196334, 52286, 75246, 128290, 207354, 100581, 94676, 55309, 59259, 29095, 1386, 9695, 244784,
    151176, 38811, 110030, 151019, 75978, 92834, 196375, 116850, 154947, 61599, 53104, 217298,
    124306, 243904, 83198, 124505, 121805, 146490, 139053, 63699, 165552, 288434, 187259, 218433,
    134981, 218454, 288129, 323403, 163092]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25307, 70027, 123713, 70216, 76679, 118931, 109812, 150803, 49, 48368, 70535, 20492, 144407,
    85244, 33263, 214155, 59259, 20424, 184086, 196334, 82656, 9633, 52286, 28436, 184060, 81941,
    224184, 39727, 214118, 28471, 49498, 29097, 28568, 36429, 82427, 189844, 81961, 75978, 196375,
    237051, 20272, 165411, 185615, 130379, 244784, 232079, 151176, 93406, 165497, 9196, 70747,
    26233, 229386, 53969, 243904, 143657, 191421, 2889, 236993, 37076, 63699, 213170, 326413,
    155612, 292138, 323403, 135235, 120239]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [25307, 70027, 123713, 204294, 70216, 8165, 109812, 53, 231872, 70535, 82783, 47974, 77004,
    33263, 28436, 76003, 82656, 9633, 39761, 52286, 184060, 59258, 28471, 20492, 39727, 29097,
    22159, 144448, 151019, 81961, 75978, 199485, 165411, 232079, 93406, 165497, 116052, 110030,
    207321, 156890, 297689, 71450, 100581, 175442, 80674, 143659, 191421, 146490, 139053, 22069,
    152640, 63699, 196713, 187253, 67404, 171276, 19884, 297556]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [20090, 58939, 58974, 58994, 8165, 53, 94364, 150908, 198468, 236043, 49459, 204294, 177,
    185594, 76669, 109812, 47974, 154514, 59108, 25474, 82783, 51631, 70431, 26021, 204548,
    184421, 28455, 8405, 32685, 464, 20272, 36378, 36632, 82267, 52816, 207321, 52388, 84846,
    104511, 131003, 31902, 71057, 93361, 1549, 144182, 76029, 85357, 120651, 28739, 151019,
    229484, 71450, 25940, 141262, 22159, 47282, 9695, 52693, 232079, 91307, 173761, 36601, 171938,
    123884, 26125, 110030, 135368, 123637, 82288, 1520, 212081, 35951, 39787, 116131, 104218,
    1362, 146771, 156890, 155184, 72593, 154947, 230376, 77276, 10166, 109451, 100581, 219576,
    80684, 229374, 124306, 128384, 86745, 141686, 22069, 116756, 27652, 93344, 48462, 70708,
    75074, 20862, 145285, 297689, 180285, 146200, 22400, 22440, 10176, 93114, 199485, 218120,
    138583, 194272, 173991, 214320, 141538, 48945, 138961, 2778, 206170, 121542, 61665, 21968,
    81064, 235000, 287192, 83762, 103474, 204931, 107739, 121805, 169439, 156467, 146490, 151751,
    96782, 86109, 101003, 276795, 41120, 211983, 55560, 152640, 152670, 241633, 146642, 185208,
    41162, 37868, 310710, 221934, 288403, 81470, 125658, 186680, 318929, 66403, 81524, 209532,
    277543, 299404, 285563, 160621, 67196, 275056, 288434, 38080, 135610, 31188, 315475, 58125,
    255762, 197855, 185251, 273265, 212809, 231682, 230639, 318563, 196831, 264992, 221425,
    121345, 69412, 279066, 302549, 171616, 312141, 272165, 323717]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47085, 20109, 59012, 35869, 51563, 203145, 118661, 198505, 27290, 93302, 293032, 70159, 740,
    109892, 47600, 206330, 79841, 241822, 85203, 79591, 185048, 271488, 20388, 145606, 221596,
    137046, 214118, 80214, 261141, 28471, 145150, 118235, 70913, 60421, 287157, 52286, 92834,
    75246, 95312, 23160, 94164, 36387, 25833, 198630, 244784, 75993, 207300, 33968, 52350, 196334,
    21048, 131027, 207354, 116850, 208184, 94676, 128433, 206155, 55309, 83198, 244779, 12660,
    41468, 311608, 105443, 83920, 138878, 165552, 186645, 187259, 317962, 119955, 262762, 288129,
    99680, 251700, 74455, 150588]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [27238, 47085, 59012, 20109, 35869, 25764, 51447, 51562, 115862, 27290, 70159, 740, 93302,
    109892, 271488, 123604, 241822, 26141, 85127, 221596, 198505, 85203, 26371, 80214, 261141,
    79699, 145606, 92834, 75246, 23160, 94164, 36387, 76833, 244784, 33968, 52350, 8973, 52768,
    38811, 22191, 21048, 131027, 22285, 198436, 207354, 131592, 29311, 206129, 55309, 63323,
    83198, 108865, 244779, 158692, 11501, 12660, 41468, 311608, 242238, 158825, 156556, 63972,
    163785, 41604, 83920, 138878, 200855, 88706, 317962, 285308, 213423, 58297, 262762, 213979,
    282448, 298884, 234838]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [25307, 123584, 51562, 203145, 150801, 35869, 75906, 20220, 118661, 740, 93302, 59385, 231872,
    184060, 47600, 70159, 79845, 70535, 25785, 123604, 185048, 39727, 28436, 145150, 77004, 26371,
    60421, 95312, 25833, 59192, 32765, 118235, 76003, 287157, 173977, 54052, 59258, 8570, 8491,
    198630, 70934, 26073, 116052, 207300, 21048, 248279, 10581, 131592, 11345, 208184, 213562,
    175442, 4049, 63384, 130517, 154408, 41468, 311608, 219697, 139053, 105443, 147404, 83920,
    326507, 300706, 148552, 88703, 88966, 143572, 90351, 262762, 202640, 99680, 251700, 74455,
    253234, 150588, 298531, 253819, 171756, 154315, 45660, 268079]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [25307, 47085, 20109, 27238, 203145, 35869, 150801, 51562, 20298, 118661, 27290, 93302, 184060,
    109892, 231872, 47600, 20220, 25785, 79845, 123604, 26141, 145606, 70535, 145150, 1408, 26371,
    221596, 95312, 59192, 32765, 118235, 204617, 116152, 77004, 287157, 81954, 13663, 59258,
    94164, 76833, 52834, 76132, 33968, 60389, 198436, 207354, 10581, 131592, 230246, 208184,
    213562, 81981, 206129, 63323, 154408, 260784, 152531, 219697, 139053, 72333, 105443, 29962,
    138878, 302112, 88966, 317962, 285308, 74455, 298884, 150588]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [20090, 20109, 27238, 240033, 58994, 8191, 74564, 91141, 20272, 177, 189183, 198468, 51631,
    204294, 145161, 20474, 25513, 59102, 51447, 150789, 70050, 20800, 85127, 70094, 51830, 432,
    45749, 27445, 31902, 82267, 122014, 36466, 145216, 109892, 123604, 222358, 39449, 145198,
    25619, 8739, 20767, 166067, 8685, 145268, 230873, 28540, 181817, 193982, 82873, 85203, 52934,
    71216, 45978, 168774, 84846, 22191, 120649, 145606, 9695, 33968, 70708, 100423, 1459, 27588,
    241884, 168754, 52693, 25639, 21426, 84823, 48540, 174732, 196334, 168386, 997, 79924, 204115,
    204648, 213550, 29451, 79209, 206350, 102897, 47328, 118247, 203234, 9432, 38748, 74854,
    241827, 174847, 36681, 138200, 221596, 25940, 48462, 52850, 50832, 219251, 9951, 173761, 1356,
    76132, 121742, 235551, 21313, 59949, 27652, 26331, 71057, 21526, 151194, 36567, 120287,
    151074, 75074, 52834, 151793, 3128, 208011, 151857, 83445, 138389, 124029, 218972, 91273,
    2111, 179224, 213117, 206387, 263747, 230985, 204161, 280424, 256543, 54459, 71887, 301006,
    228386, 85894, 9665, 116341, 151331, 141332, 77409, 138510, 108813, 181946, 100502, 269349,
    110483, 40000, 50036, 156890, 92564, 80864, 207378, 92755, 2149, 71850, 85865, 71310, 122080,
    239417, 37225, 74950, 145831, 142902, 301214, 174927, 248596, 154709, 80312, 166655, 71895,
    213562, 179275, 204772, 296880, 165760, 23419, 97036, 158539, 214320, 185881, 13180, 37001,
    276747, 230520, 4001, 282757, 131505, 41760, 12654, 219414, 256959, 245456, 199712, 112536,
    246394, 41035, 86109, 102850, 155118, 151846, 107578, 198907, 60544, 185086, 204971, 72546,
    22285, 11043, 199452, 146051, 72593, 3455, 2271, 110736, 244453, 3502, 3510, 40176, 180285,
    217274, 131592, 23160, 169024, 110982, 181699, 191252, 29311, 53706, 172419, 214217, 182283,
    34119, 131626, 53722, 104745, 182124, 183704, 54835, 211251, 135453, 229377, 2733, 263466,
    248817, 206129, 48678, 214467, 55309, 143854, 55358, 83757, 256059, 39032, 301855, 26920,
    12660, 152531, 86665, 146490, 147275, 143504, 124988, 155330, 72302, 155345, 104926, 48696,
    55499, 86764, 72305, 55535, 292832, 63972, 55646, 5144, 23725, 12938, 168461, 49985, 157721,
    198920, 3316, 128290, 207354, 110800, 241366, 281619, 276508, 257618, 120478, 46077, 154947,
    71450, 100537, 11253, 147541, 91445, 100581, 94573, 30264, 112082, 22514, 116526, 29318,
    119174, 172440, 212600, 230940, 23392, 156799, 37535, 216444, 63323, 77623, 120757, 208581,
    206170, 61657, 107949, 37609, 256993, 108865, 112376, 236167, 4278, 97387, 236185, 33909,
    97405, 152440, 131735, 146461, 97535, 93772, 40339, 61763, 137291, 164009, 193757, 169465,
    83859, 26977, 156556, 54097, 184627, 63558, 120827, 211983, 37759, 146605, 29962, 175825,
    182353, 208408, 232355, 182255, 208431, 14058, 158842, 5154, 60604, 53356, 152140, 10664,
    219560, 199485, 222430, 23339, 147053, 2750, 197661, 22681, 152305, 61665, 21968, 32536,
    34367, 104196, 158825, 146545, 121829, 274256, 87141, 235099, 197628, 47822, 305966, 305149,
    214553, 73105, 219730, 309134, 237878, 296967, 283191, 324194, 132223, 322388, 14146, 158945,
    323791, 237125, 143222, 280552, 276384, 317503, 166244, 300593, 283476, 78358, 64762, 237165,
    242479, 300267, 167468, 237199, 249449, 167485, 314567, 289183, 147853, 273544, 105969,
    314719, 179411, 314318, 320003, 145047, 5480, 147896, 264052, 139466, 109666, 78417, 109681,
    166946, 106098, 139482, 148055, 264102, 139545, 317522, 23856, 300289, 200443]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [305176, 325415, 148125, 310688, 23892, 176377, 272543, 159723, 186523, 275763, 65475, 233005,
    186528, 283277, 259469, 274560, 271787, 108301, 269554, 98653, 15010, 166302, 24058, 209142,
    87940, 155546, 319691, 65798, 93169, 143939, 316415, 200700, 139643, 46586, 24084, 5814,
    285400, 125425, 76371, 191881, 15213, 160004, 31046, 170136, 221920, 205382, 166980, 197249,
    316144, 225991, 66332, 170369, 296202, 112882, 113100, 15635, 33406, 298151, 276844, 43323,
    300775, 56730, 36277, 66803, 323843, 276514, 319551, 192246, 117578, 298196, 177180, 273606,
    133643, 264479, 177246, 88706, 148886, 260691, 237237, 209753, 160646, 155743, 250850, 173111,
    170617, 32649, 160758, 250898, 28119, 329490, 288434, 190864, 252919, 280341, 38080, 275933,
    209805, 76421, 306053, 265844, 285308, 213423, 250951, 117714, 315327, 249062, 247096, 56960,
    271622, 305550, 314915, 187346, 238682, 16541, 309357, 166000, 251041, 319660, 270088, 304756,
    299957, 185373, 170958, 177465, 308878, 247151, 247171, 57562, 255206, 311882, 307222, 210073,
    161606, 258362, 281129, 217405, 161620, 89708, 243144, 270224, 155868, 89775, 319055, 319558,
    89902, 238868, 7649, 17067, 264626, 210113, 74017, 187695, 74043, 114587, 315601, 129765,
    195752, 161693, 309692, 255417, 243338, 264824, 245571, 198382, 44535, 157299, 153553, 303265,
    222301, 141001, 300978, 301065, 264858, 276004, 267581, 271842, 270435, 295124, 78829, 313366,
    258527, 270517, 119571, 251347, 322181, 90278, 68548, 17946, 318098, 296380, 307315, 255762,
    267735, 179924, 243514, 212809, 214073, 183146, 270622, 179950, 74194, 319304, 115237, 270791,
    157408, 44944, 321710, 221262, 150007, 69126, 213979, 230639, 272153, 78960, 257368, 245664,
    31557, 115311, 196831, 202736, 264992, 69253, 19406, 197897, 284226, 202944, 292510, 90851,
    308483, 323929, 184004, 271686, 162771, 156629, 311318, 248535, 99840, 227841, 173572, 46974,
    243847, 298606, 258710, 171649, 19665, 306221, 165357, 19711, 178704, 127967, 302573, 156258,
    207695, 228819]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [81882, 43, 20137, 217010, 58939, 25260, 136957, 32699, 53, 81919, 25390, 35516, 343, 118949,
    59108, 8405, 141188, 20772, 214118, 51884, 241822, 51614, 20247, 121992, 204548, 165, 59392,
    25764, 35548, 27288, 212069, 163157, 80367, 20686, 70102, 36391, 70454, 20608, 303, 74600,
    115935, 32435, 35869, 197999, 25594, 94164, 464, 145176, 79225, 93295, 198505, 480, 115862,
    736, 32870, 32886, 168366, 76873, 137070, 257320, 231964, 154637, 47127, 36632, 47140, 28778,
    110145, 230818, 74655, 50895, 155082, 22159, 70899, 76100, 46206, 1567, 52985, 48546, 76833,
    27553, 47417, 46190, 212081, 47435, 27574, 21390, 45966, 52350, 26365, 76848, 241240, 261141,
    75246, 53300, 70064, 47203, 145671, 60015, 1031, 96247, 163322, 198711, 198638, 21371, 213646,
    102829, 234908, 39600, 116131, 8973, 237028, 9166, 20848, 100318, 283531, 60581, 228895,
    222207, 10993, 204448, 279489, 83510, 241903, 26508, 61313, 249629, 29051, 29610, 111264,
    158219, 71490, 172406, 104979, 219663, 169575, 111466, 29352, 22663, 103474, 242209, 62649,
    70887, 21118, 52806, 93344, 92542, 145640, 1520, 218197, 1304, 118173, 22165, 207373, 72408,
    124144, 131804, 71255, 181990, 288997, 151251, 53143, 116819, 146771, 297689, 197004, 158499,
    22400, 86855, 30238, 136329, 103155, 137944, 37367, 12013, 232232, 2715, 144538, 80959,
    107861, 166587, 27902, 55373, 26833, 199099, 97362, 121542, 2818, 72882, 249816, 63448,
    152411, 79457, 186070, 61748, 22747, 142582, 104947, 86775, 207204, 72333, 62959, 2981,
    280499, 152713, 257187, 3036, 146642, 41604, 120863, 112688, 138878, 172653, 218273, 218296,
    284284, 138046, 240602, 205138, 303601, 252796, 98374, 98407, 198117, 236485, 328360, 250147,
    112813, 88228, 33081, 253419, 135902, 233368, 318929, 279669, 326327, 272737, 80084, 43476,
    15922, 179691, 177222, 279257, 209784, 209808, 160896, 283814, 160940, 18011, 58297, 74171,
    121288, 325528, 295773, 127679, 318563, 316344]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35093, 59025, 85323, 82815, 47311, 95850, 21477, 27271, 51563, 25539, 217037, 28453, 28471,
    84875, 221569, 222739, 97053, 85118, 47727, 93043, 244784, 151168, 70913, 228314, 61866,
    272211, 137212, 146200, 47368, 35317, 55780, 199526, 124653, 119872, 62165, 62470, 120567,
    279305, 77327, 296933, 238115, 281816, 253732]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35093, 59025, 85323, 82815, 47303, 95850, 59362, 51562, 25539, 20592, 27271, 217037, 9240,
    35643, 55780, 33289, 29428, 93043, 8956, 221569, 80492, 61866, 96268, 263726, 272211, 168901,
    47368, 35317, 61138, 199526, 163447, 119872, 107680, 62470, 279305, 77327, 296933, 238115,
    139552, 253732, 293829]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [35093, 74552, 82815, 47311, 36378, 51563, 28453, 95850, 49459, 8714, 85118, 20592, 35643,
    131111, 82288, 224361, 115849, 21651, 47727, 244784, 228314, 146200, 120516, 35317, 47668,
    93114, 199526, 97053, 124653, 119872, 77327, 296933, 299224, 139203, 218637]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35093, 59025, 47303, 51562, 59362, 20592, 27271, 217037, 85118, 36378, 9240, 35643, 55780,
    163447, 119886, 115849, 151151, 48059, 204617, 141225, 80492, 263726, 47368, 199526, 141538,
    112226, 22599, 62470, 279305, 296933, 218637, 238115, 139552, 301704, 293829]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [35093, 81882, 41, 20137, 59025, 32699, 27271, 51562, 8150, 217037, 35869, 197999, 213925,
    20247, 70102, 303, 163157, 25764, 51614, 27288, 190698, 59362, 165, 206550, 81919, 355, 20592,
    25390, 47303, 207901, 277974, 25404, 115862, 343, 198505, 231907, 53, 32870, 94164, 32685,
    32765, 221569, 115935, 47136, 32435, 36387, 142223, 80536, 102578, 92419, 80221, 464, 47127,
    35215, 230818, 80492, 70064, 9240, 46206, 35643, 234908, 92528, 70899, 48059, 48465, 102829,
    1892, 118173, 27712, 85626, 21559, 28740, 102610, 207373, 269259, 71255, 263726, 168901,
    268536, 47368, 55780, 158219, 100565, 104979, 172483, 111466, 229374, 119886, 52788, 192756,
    245988, 21355, 163322, 198711, 155082, 198638, 21371, 1272, 47421, 91307, 1520, 145549,
    213646, 109996, 110374, 76126, 207300, 39787, 45966, 52489, 204617, 39600, 103077, 85357,
    8973, 183677, 94468, 20848, 224262, 91523, 104556, 72408, 224237, 101709, 1725, 283531,
    272211, 190608, 206001, 138525, 39983, 207177, 92558, 151874, 86255, 29051, 232115, 184075,
    245427, 212139, 36916, 26765, 224572, 37367, 163447, 219663, 144218, 303757, 163864, 167200,
    120729, 112226, 62165, 96506, 22599, 144542, 276532, 111612, 4028, 4035, 55373, 72892, 249816,
    214522, 117387, 111819, 169497, 158452, 224970, 104947, 4553, 287536, 101049, 12888, 2981,
    152713, 158487, 169179, 199884, 94268, 214528, 296933, 240602, 205138, 269421, 256689, 221852,
    65078, 238115, 198117, 139552, 256363, 250147, 139693, 102244, 238185, 176562, 58246, 221149,
    58297, 262776, 251452, 202447, 121288, 325528, 293829, 295773, 184299, 316344, 18953]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [217010, 25260, 75895, 241822, 85323, 141167, 25539, 36632, 20772, 59392, 28778, 214120, 145671,
    60015, 29428, 8956, 26365, 25971, 76873, 96268, 3152, 60581, 22400, 29610, 214298, 61138,
    111373, 199526, 12013, 169575, 167219, 107680, 97362, 103464, 186070, 253732]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [75778, 49816, 69983, 85323, 25260, 108587, 25539, 20772, 275738, 21474, 25790, 107504, 32724,
    116010, 79232, 100318, 3152, 33289, 224116, 46190, 85532, 20832, 76873, 77183, 72534, 214298,
    138567, 137944, 12013, 212181, 103464, 281760, 23916, 5973, 253732, 115327]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [217010, 49816, 25260, 231872, 108587, 36632, 20772, 21474, 115849, 116010, 79232, 237028,
    76873, 28778, 60581, 169571, 36378, 151151, 116131, 52350, 26365, 141225, 100318, 246044,
    214298, 111373, 81981, 128994, 281760, 328360]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [75778, 49816, 69983, 231872, 85323, 108587, 59315, 70543, 21474, 9661, 25790, 224064, 79232,
    50759, 107504, 104504, 116010, 45774, 20832, 76873, 100219, 151125, 116219, 100318, 72534,
    207830, 212181, 103464, 13649, 55560, 23916]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [81882, 74552, 51562, 115849, 53, 32699, 33435, 192683, 165448, 35869, 109812, 35516, 197999,
    80367, 145174, 118949, 59108, 25390, 343, 27290, 36378, 8405, 36632, 231872, 94164, 185588,
    70102, 32685, 47958, 76699, 51884, 47974, 115862, 47140, 70454, 70535, 150838, 82783, 211193,
    79225, 74598, 102368, 464, 85118, 59315, 150801, 20686, 136642, 20592, 47303, 59354, 204548,
    85478, 213925, 212069, 59362, 76983, 222166, 92794, 163157, 52388, 157597, 70064, 8778,
    178940, 150824, 27534, 52788, 109996, 35643, 71107, 102578, 26371, 92466, 21208, 50895, 76833,
    168366, 60094, 110244, 230822, 76803, 131111, 8973, 32886, 110145, 36579, 22159, 28778, 26125,
    241240, 110030, 192756, 70766, 93344, 151151, 232079, 102400, 1520, 116052, 144182, 102610,
    100318, 151019, 124219, 198436, 10400, 92392, 222672, 70801, 35951, 39787, 204617, 26365,
    237028, 168067, 1362, 20862, 269240, 167182, 288997, 207177, 151251, 189042, 242125, 240211,
    85729, 83510, 241903, 144538, 40774, 102596, 91307, 100344, 1549, 86135, 165837, 294006,
    10993, 146771, 155184, 29223, 146808, 224334, 22428, 10581, 123637, 11271, 37314, 192815,
    241437, 169307, 219576, 11869, 81981, 116552, 229374, 2778, 78120, 87336, 77653, 103474,
    12486, 111758, 154408, 96678, 242238, 55560, 152640, 144719, 147400, 152713, 138878, 52673,
    184087, 47435, 183673, 1942, 101709, 60793, 172145, 3194, 131388, 151412, 29499, 61313, 22400,
    169022, 53656, 146211, 245431, 252262, 93114, 172406, 268346, 62117, 80670, 105028, 277951,
    29352, 317468, 147027, 101817, 189836, 80928, 146347, 194082, 263426, 214510, 22663, 136263,
    26896, 111691, 182317, 291868, 225081, 111762, 62649, 295604, 72242, 219511, 259326, 224928,
    156467, 147244, 199711, 29911, 36042, 131773, 86749, 97609, 12686, 208349, 91715, 87096,
    206677, 269367, 63579, 94708, 72333, 50318, 37136, 41808, 252536, 29987, 112688, 239465,
    152742, 249717, 218273, 296933, 73166, 64387, 98207, 191620, 147833, 292581, 166931, 139436,
    244889, 281760, 240644, 301704, 169875, 173609, 159758, 256914, 174775, 328847, 252836,
    153038, 253290, 203728, 285279, 159923, 109418, 323187, 266952, 322099, 285435, 254669,
    318929, 257102, 257494, 157127, 272737, 15922, 323564, 264443, 155621, 266559, 220600, 313298,
    252905, 170606, 311134, 7001, 122810, 209784, 247072, 18011, 313685, 284965, 293835, 258789,
    282467, 128954, 150439, 304224, 49397]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [36308, 58939, 28292, 47085, 25260, 25764, 76669, 8165, 20337, 35548, 49459, 740, 32870, 28455,
    75094, 26021, 59392, 47727, 70899, 115890, 76029, 116131, 1567, 116152, 257320, 11038, 141188,
    47127, 115935, 36387, 47219, 47417, 75246, 158219, 95544, 25434, 198505, 480, 32435, 48546,
    50031, 27574, 45966, 228314, 54339, 313911, 249629, 29610, 37299, 30238, 136329, 96973, 94676,
    11501, 23635, 169439, 173535, 72257, 138802, 81165, 145881, 100711, 86775, 257187, 41604,
    120863, 81443, 262032, 43476, 320109, 292138, 43841, 160896, 283814, 58125, 58297, 249499,
    31550, 325528, 223654, 295773]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 20137, 25260, 154541, 51572, 25325, 20247, 355, 35610, 35548, 116010, 190990, 81919, 8346,
    25764, 32870, 290291, 20608, 190698, 21474, 32435, 100242, 70899, 207953, 115935, 1567, 92419,
    480, 36387, 79232, 35215, 92542, 59775, 47417, 286542, 111466, 217037, 141188, 9240, 145640,
    76100, 257324, 80492, 47368, 158219, 104979, 172483, 303757, 152411, 79457, 129456, 41604,
    198505, 115890, 48546, 163322, 198711, 155082, 48059, 46206, 48465, 76126, 1304, 234908,
    20832, 171938, 45966, 116131, 59647, 103077, 52512, 118173, 218178, 120437, 124144, 130510,
    26508, 249629, 29610, 224458, 121513, 96988, 94676, 37367, 163447, 141538, 119886, 112226,
    63379, 137963, 116685, 111819, 104947, 11589, 13649, 232559, 12888, 3036, 87403, 81192,
    139552, 191769, 98603, 139693, 170250, 113195, 215161, 58297, 223654, 295773, 316344]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [36308, 28292, 25260, 51572, 25325, 154541, 94364, 25474, 8165, 20337, 184060, 154514, 35548,
    355, 49459, 76669, 20734, 20457, 47727, 25434, 28455, 59775, 76029, 60449, 54339, 59258, 480,
    115935, 79845, 32765, 224116, 110005, 110374, 36601, 171938, 85391, 1567, 116152, 75094,
    313911, 141188, 20363, 47219, 1408, 27574, 228314, 94468, 9108, 52816, 275952, 249629, 230376,
    41239, 29610, 228414, 37299, 45914, 224458, 95544, 211353, 96973, 55845, 163859, 62165, 23561,
    169439, 173535, 62843, 219697, 139053, 13663, 232532, 257187, 87401, 81470, 262032, 81524,
    320109, 67196, 302112, 195303, 31550, 223654]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [28292, 8165, 25325, 154541, 35170, 27329, 355, 35548, 198000, 69929, 184060, 224064, 93324,
    69983, 115914, 20669, 25434, 49459, 47193, 189804, 59450, 185043, 20298, 20734, 60156, 28455,
    25652, 51842, 48444, 136210, 21474, 217037, 20363, 48546, 49565, 108599, 92419, 207953,
    257324, 80552, 154095, 79232, 35215, 32765, 1408, 9240, 47417, 218197, 76029, 9706, 120437,
    192786, 93453, 157908, 45774, 26056, 93361, 103077, 1892, 52512, 85626, 116152, 76915, 80492,
    138525, 189731, 224458, 95501, 86976, 145881, 77736, 179331, 115890, 79845, 80226, 142683,
    48465, 171938, 118173, 216247, 241846, 75094, 151874, 54337, 275952, 26512, 146918, 104641,
    230376, 41239, 121513, 211353, 96973, 172483, 303757, 112226, 78090, 55413, 137963, 168518,
    158443, 33950, 83852, 207470, 62843, 295238, 13649, 87401, 194549, 132511, 249338, 252802,
    80056, 206855, 318183, 31012, 81524, 229898, 44931, 31550, 223654, 288582, 316344, 178572,
    248518, 273362, 253651]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [49903, 49424, 20137, 20156, 51562, 115849, 35861, 203144, 32699, 192683, 198000, 25790, 25325,
    231872, 217037, 20247, 109812, 69983, 355, 27290, 213925, 81919, 184060, 8346, 70543, 36630,
    35215, 32435, 28421, 35548, 79232, 116010, 76699, 36378, 165448, 115862, 185588, 115826,
    32870, 115890, 47127, 32685, 150801, 51884, 115935, 50759, 108587, 20592, 185043, 59315,
    121992, 115995, 50802, 20608, 218096, 39416, 190702, 93295, 190990, 136210, 240107, 59362,
    47303, 85478, 183659, 92466, 80536, 47136, 60156, 71107, 21474, 157572, 32765, 9240, 283148,
    32455, 224064, 92528, 47417, 48059, 26365, 168366, 102578, 110244, 47232, 237497, 110022,
    151151, 70801, 35643, 183673, 92419, 241846, 231946, 80552, 79225, 60024, 80226, 1408, 59775,
    109996, 144180, 103077, 52512, 85626, 130484, 32377, 52315, 45774, 76833, 1272, 85368, 120437,
    102610, 245988, 71210, 217665, 48546, 198638, 93344, 35951, 39787, 204617, 85353, 1892,
    218178, 1362, 100318, 80492, 72534, 288971, 146808, 206729, 175626, 224334, 219576, 224458,
    121513, 81981, 172483, 116685, 141634, 248332, 27626, 156528, 245647, 70766, 155082, 116770,
    222672, 218197, 171938, 8973, 118173, 38811, 28612, 216247, 273746, 249789, 60723, 138525,
    72526, 39983, 207830, 141265, 231985, 85775, 29223, 93453, 26512, 85841, 110678, 154921,
    116892, 2324, 85874, 22387, 121477, 228414, 53656, 37314, 36807, 86345, 95501, 163557, 104979,
    169571, 128994, 229374, 144542, 217182, 78090, 82304, 22663, 179136, 249816, 63379, 191395,
    158658, 136846, 34344, 182317, 108010, 225081, 235581, 72989, 14007, 158443, 97516, 156467,
    228444, 80021, 41480, 29911, 62843, 249851, 96733, 203661, 145885, 77736, 129456, 9208, 50031,
    60120, 91307, 48465, 116052, 76003, 52489, 224262, 207373, 279288, 166638, 101709, 263726,
    207177, 151874, 144471, 83502, 85729, 286542, 155184, 248245, 54337, 130510, 26508, 110648,
    94626, 138263, 212120, 11137, 211241, 237597, 35921, 206629, 214204, 122367, 39951, 204743,
    104641, 10581, 10166, 47380, 229343, 136329, 211353, 96988, 37367, 105028, 97077, 112226,
    189836, 97330, 191389, 136263, 121760, 26896, 96608, 13464, 241693, 295604, 62723, 97477,
    154408, 97489, 147244, 311609, 207470, 154166, 136131, 131773, 219697, 242238, 112592, 12686,
    253851, 295238, 71183, 206673, 142574, 138449, 207204, 94708, 13649, 55560, 50318, 152640,
    62937, 199387, 232559, 158487, 87403, 41808, 112707, 165552, 155385, 152742, 296933, 105496,
    223117, 269421, 218637, 87517, 256689, 266787, 64387, 106041, 322683, 284336, 236675, 139552,
    242495, 256363, 301704, 250147, 65457, 259413, 266890, 169875, 182505, 308592, 273832, 292632,
    252856, 49688, 80056, 228488, 102244, 179558, 261973, 112813, 218876, 316142, 226002, 285451,
    329644, 242865, 257102, 276852, 6553, 113195, 215165, 317598, 24377, 272737, 218348, 250560,
    143001, 126165, 264443, 291328, 291392, 220639, 226379, 184766, 223258, 190187, 322575, 89646,
    283436, 258992, 89754, 17020, 326263, 300931, 142091, 293592, 316680, 121118, 315070, 251222,
    288011, 127009, 38312, 127180, 68420, 215760, 168635, 121206, 114957, 114961, 156083, 306441,
    293699, 18110, 58297, 251452, 311253, 44931, 119983, 167135, 294114, 223654, 293829, 295773,
    311267, 316344, 305924, 45425, 128943, 150439, 273362, 253651, 150544]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 81882, 35093, 27267, 197999, 108768, 74552, 206550, 100242, 343, 94164, 25764, 8150, 53,
    25390, 25404, 36387, 70102, 219222, 163157, 142223, 80221, 277974, 198505, 464, 85118, 178940,
    234908, 230818, 288997, 158219, 29352, 20298, 52788, 116219, 163322, 1520, 46206, 1549, 39600,
    145938, 71255, 206001, 60883, 268536, 241437, 47368, 252262, 26765, 163447, 119886, 4035,
    111819, 287536, 252536, 41604, 281760, 236481, 285279, 253722, 176562, 190117]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 35093, 69879, 75778, 49816, 343, 8150, 27267, 25404, 35170, 206550, 207893, 100242, 129787,
    198428, 53, 59066, 107504, 76146, 109801, 464, 283519, 163157, 277974, 313, 231907, 294286,
    82673, 51715, 102829, 230822, 72892, 79457, 109777, 198505, 224151, 1249, 46206, 213646,
    21394, 76915, 268536, 10496, 158676, 77316, 111819, 158452, 238185, 176562, 293572, 57995,
    287030, 282315, 202447]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [81882, 74552, 115787, 35170, 154541, 53, 69929, 118949, 20582, 464, 192644, 115914, 47974,
    93324, 51842, 8778, 25434, 80367, 204548, 108599, 25404, 70198, 222166, 92794, 163157, 52388,
    21394, 173695, 35610, 9706, 20298, 47958, 70064, 25652, 178940, 102414, 131111, 95989, 76915,
    288997, 154091, 1549, 25863, 230822, 104504, 29499, 189042, 77192, 192786, 129942, 313904,
    29247, 146918, 224399, 11869, 116552, 168518, 52788, 1249, 26056, 33241, 1521, 102670, 93361,
    168067, 104556, 156497, 84853, 131388, 86135, 242125, 198051, 231443, 246368, 29352, 86976,
    197634, 2778, 78120, 55413, 41440, 158676, 12486, 111758, 199711, 175580, 40999, 71162,
    207739, 87096, 61810, 269369, 218273, 304335, 158975, 186215, 65060, 244889, 84176, 281760,
    252802, 301955, 154209, 285279, 318183, 140489, 98996, 167085, 31550, 197932]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 81874, 27, 69879, 8150, 109801, 207893, 223023, 20582, 49816, 74552, 25404, 35174, 76146,
    69929, 115914, 145309, 69941, 51820, 178940, 156670, 277974, 59621, 21394, 22173, 197201,
    158676, 25434, 245982, 82958, 185710, 268536, 77192, 268738, 146817, 41440, 77316, 111819,
    252536, 139436, 84176, 148084, 200471, 318183]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [36308, 81882, 25307, 28292, 8165, 94364, 53, 20220, 166044, 203145, 38719, 35516, 198468,
    59108, 118951, 109812, 198487, 185594, 236043, 25785, 49459, 184060, 25474, 20800, 109824,
    28436, 192683, 59362, 59385, 36362, 85283, 28597, 93324, 248225, 432, 70535, 464, 20492,
    70050, 8405, 59258, 31665, 47600, 20798, 171819, 59462, 20571, 59192, 8570, 20734, 120014,
    33569, 110145, 93417, 26125, 77004, 241825, 196910, 104511, 76003, 85626, 93375, 39787, 21536,
    168067, 191002, 118609, 70895, 151095, 96048, 207998, 9421, 240491, 91511, 94176, 39727,
    75048, 75954, 211193, 110005, 157572, 219287, 247960, 77817, 70934, 116052, 21048, 145285,
    217207, 131109, 25971, 21490, 93088, 33644, 197068, 146832, 166700, 52673, 27652, 25940,
    102596, 232079, 116341, 26073, 36601, 35951, 27574, 1356, 171938, 144182, 84846, 198041,
    219332, 175265, 155184, 155207, 61026, 166541, 46077, 169005, 119015, 190592, 169022, 10573,
    71450, 60634, 205873, 52693, 144448, 102400, 123884, 198436, 29507, 111232, 49600, 22440,
    37299, 151287, 230246, 100581, 76087, 9695, 248683, 72583, 11235, 123637, 10176, 151587,
    109451, 1479, 240211, 232056, 86327, 11345, 208184, 138583, 163859, 62149, 230758, 168482,
    100901, 248364, 63201, 229394, 22585, 206155, 55214, 236959, 54052, 13392, 96565, 50264,
    256993, 96585, 2889, 40891, 151710, 46456, 139053, 249608, 152605, 232307, 11580, 83349,
    32421, 188417, 259152, 37843, 119170, 172406, 96973, 30279, 163434, 194058, 54798, 158559,
    11453, 105064, 240153, 158046, 117137, 102428, 185896, 124675, 72781, 12205, 124346, 124355,
    144127, 244031, 48133, 138961, 117220, 80957, 40697, 189952, 194318, 111629, 37060, 80766,
    23561, 79434, 224840, 12417, 62520, 61665, 81064, 111675, 158423, 272354, 40872, 83762,
    242218, 199338, 105301, 117387, 152451, 111172, 61740, 130517, 248745, 158718, 169439, 199711,
    151741, 131773, 86745, 96782, 83313, 108052, 179191, 71183, 55450, 61838, 105443, 71616,
    232532, 118649, 199403, 146642, 146667, 41162, 97754, 37868, 83385, 33381, 288403, 226002,
    220209, 229777, 112918, 226125, 229806, 6041, 42758, 295263, 314075, 300741, 233405, 113036,
    95411, 133308, 307539, 278409, 174305, 133381, 324776, 93206, 117538, 66569, 133451, 306039,
    81524, 140128, 279669, 295314, 313815, 238359, 239978, 176983, 209563, 318215, 140247, 326413,
    254798, 252303, 278467, 126144, 140372, 288683, 43735, 209752, 133738, 93233, 240961, 279366,
    130173, 126421, 226444, 316987, 128605, 88966, 160896, 248620, 273639, 265844, 31188, 67404,
    216953, 274015, 281261, 74131, 171339, 197863, 210488, 74169, 74181, 58329, 115213, 165131,
    90520, 165178, 18344, 101939, 210551, 99289, 101358, 212278, 196022, 314157, 317304, 184277,
    311261, 270800, 202640, 270823, 210676, 31536, 272096, 99476, 69126, 150018, 290764, 217895,
    202719, 196831, 118487, 162589, 202755, 127692, 290091, 263035, 311540, 239138, 309790,
    275612, 299875, 135035, 227636, 221425, 19235, 255935, 323403, 230216, 279066, 150176, 183421,
    324041, 317321, 45419, 31602, 74439, 166459, 74455, 69663, 253234, 272165, 150588, 100072,
    253819, 128152, 171756, 234817, 128204, 319986, 35825, 323644]
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [20090, 74552, 58960, 47096, 70216, 27453, 231872, 245, 25434, 20457, 118661, 51830, 25368,
    74655, 79841, 47703, 36432, 85244, 31902, 8491, 142815, 154514, 121703, 214155, 184421, 31937,
    310108, 123858, 277682, 185048, 116152, 224184, 75094, 21077, 82267, 145150, 206346, 60094,
    9280, 213925, 28455, 91479, 82656, 9633, 52225, 131003, 32723, 20424, 29097, 102565, 20500,
    102897, 118235, 59752, 92488, 145553, 51708, 25833, 33185, 76833, 39600, 228314, 85451, 60421,
    138293, 263747, 95312, 110860, 11271, 155265, 104683, 102368, 192725, 154781, 28683, 1401,
    31802, 93406, 137811, 107495, 70708, 52816, 9196, 36781, 54541, 33723, 77276, 91575, 184345,
    29071, 245431, 110983, 185788, 224411, 175319, 23308, 269299, 240265, 63303, 190776, 188403,
    138215, 70766, 46176, 74854, 35892, 198660, 116815, 1567, 28739, 276510, 82288, 53656, 62024,
    248288, 131440, 62062, 199777, 71988, 34093, 163422, 138920, 80674, 13138, 266657, 229386,
    29352, 276380, 224753, 204697, 80928, 260423, 107672, 78101, 4049, 194427, 78138, 78175,
    36005, 199093, 237676, 77668, 32536, 143659, 287192, 191421, 62630, 193264, 156705, 156467,
    27930, 175810, 73020, 138802, 112546, 54118, 63579, 208396, 72305, 78252, 55560, 22902, 4591,
    259662, 54155, 29995, 164027, 155390, 261251, 22139, 81443, 213170, 300706, 299372, 176650,
    226100, 56584, 293297, 56632, 56739, 203880, 293020, 153164, 264441, 261119, 220613, 81559,
    148970, 252903, 126290, 313318, 38080, 140543, 304014, 326233, 78641, 84457, 113683, 90313,
    202315, 324077, 171276, 300076, 262762, 319288, 134840, 282314, 162220, 68791, 192392, 156111,
    316320, 313685, 230643, 234505, 202777, 321719, 31597, 123402, 35449, 183351, 108491, 127823,
    107147, 19543, 183425, 150511, 268220, 255980, 25148, 135235, 298531, 154315, 251866, 273479,
    249695, 45660, 74496]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [32870, 123584, 48368, 115849, 198460, 150803, 104157, 81941, 85118, 31688, 79609, 81961,
    123713, 48485, 212069, 75978, 51631, 20274, 20388, 70027, 206, 70159, 740, 194189, 230822,
    343, 80401, 49498, 8668, 39370, 184086, 82427, 21410, 80300, 51634, 76679, 356, 93302, 144407,
    248223, 59809, 165497, 46206, 156846, 237051, 47958, 130379, 21208, 21671, 48510, 102670,
    36745, 146771, 281627, 104658, 45914, 219630, 105041, 128433, 263430, 151620, 111720, 175747,
    172638, 169195, 41839, 14058, 130617, 11640, 326507, 186680, 160554, 329657, 135579, 160940,
    321177, 212935, 273317, 273687, 273701, 315740]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [32870, 123584, 48368, 115849, 198460, 80367, 150803, 104157, 33548, 85118, 189183, 102553,
    204294, 79609, 212069, 76803, 70027, 47140, 48425, 115935, 32765, 51634, 20308, 76029, 230822,
    151019, 343, 80401, 49498, 253517, 80300, 47958, 76679, 93302, 79251, 21208, 59809, 192756,
    22159, 102670, 100592, 156846, 36745, 199485, 22069, 1508, 71057, 48462, 46206, 1549, 52934,
    237028, 110030, 156890, 281627, 94219, 204685, 169307, 45914, 105041, 128433, 197634, 263430,
    151620, 111720, 154408, 112528, 172638, 142574, 120863, 158842, 130617, 326507, 262032,
    186680, 294613, 211496, 160940, 273317, 273687, 128904, 19976]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [203122, 51734, 48368, 198460, 35565, 104157, 8327, 81941, 28375, 102553, 51897, 21410, 204294,
    356, 95186, 70027, 81961, 20308, 150803, 33548, 194189, 76679, 80401, 253517, 150838, 71057,
    224115, 155004, 39370, 59809, 192756, 48510, 9059, 82427, 70951, 76029, 21265, 94219, 74709,
    151151, 151168, 1549, 151319, 1627, 286557, 52997, 281619, 204685, 156774, 166722, 218228,
    105041, 63281, 128433, 263430, 138706, 218713, 117393, 130596, 112528, 172638, 169195, 41839,
    13772, 294613, 211496, 133791, 285025, 296406, 273317]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [8081]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [20090, 74552, 115849, 80367, 51562, 51734, 150801, 85118, 231872, 20457, 204294, 95139, 25434,
    118661, 79845, 150824, 229173, 184421, 36432, 188996, 33548, 32765, 28455, 51897, 253517,
    47958, 47136, 82783, 123604, 75094, 82267, 8491, 145150, 240052, 116152, 310108, 36745,
    151019, 47974, 206346, 60094, 213925, 1549, 76029, 36579, 110030, 131003, 146012, 102368,
    21208, 71057, 76132, 1362, 31902, 92392, 76833, 22159, 70801, 228314, 151074, 45978, 104218,
    230822, 33669, 91375, 151946, 96138, 11271, 128277, 93344, 102670, 118235, 212081, 1459,
    53352, 313911, 146817, 281619, 276508, 94219, 10581, 77276, 204685, 53656, 189332, 45860,
    254002, 45914, 48854, 219576, 107672, 87297, 211283, 4276, 235000, 168518, 154408, 13663,
    55560, 192756, 21671, 173761, 70708, 26365, 75074, 28739, 85753, 245431, 224403, 213562,
    175442, 80684, 116552, 13138, 182124, 183704, 95370, 167211, 229366, 124306, 118366, 276757,
    194082, 131893, 102996, 214397, 263426, 23575, 287192, 80773, 146428, 62630, 224899, 223413,
    97503, 156524, 219697, 206677, 269369, 142574, 246326, 63579, 22069, 152640, 22902, 105469,
    257187, 29987, 155390, 130617, 118384, 22139, 209319, 262032, 233348, 186680, 56548, 207036,
    137662, 56739, 294613, 15922, 211496, 264441, 220613, 148970, 313306, 252905, 38080, 84457,
    84478, 135610, 275152, 266370, 130179, 82389, 178212, 320801, 321719, 128904, 301504, 69412,
    298347, 183425, 302573, 207665, 193219, 320124, 298884, 91066, 115728, 249695, 74496]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [58960, 32870, 27453, 75906, 192, 189183, 47699, 26143, 25368, 343, 154514, 48425, 79251, 80300,
    51634, 245, 51937, 82656, 181509, 21077, 115935, 185048, 224176, 123858, 214292, 26027,
    212069, 36567, 59752, 156846, 60421, 76803, 74839, 206365, 95312, 20308, 47219, 31802, 46176,
    168774, 46223, 145553, 282543, 9280, 146911, 82288, 155265, 185788, 51708, 102565, 25833,
    33185, 154781, 1401, 1408, 47727, 93406, 48462, 47435, 74854, 52934, 207300, 107495, 39600,
    100592, 198660, 1567, 146771, 248279, 40469, 248288, 169307, 102813, 104683, 46118, 269299,
    242035, 240265, 53969, 77653, 77695, 208211, 143659, 191395, 204349, 193264, 12654, 138802,
    172638, 54118, 276795, 72305, 72345, 241633, 120863, 153164, 88703, 261119, 126290, 187253,
    202315, 171276, 262762, 271423, 264992, 118901, 273687, 25148, 298531, 154315, 228860, 45660,
    268079]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [8081]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [8081]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [8081]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [8081]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [8081]
private theorem eq55 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [8081]
private theorem eq56 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,3,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,1,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,3,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,1,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-1,2) (1,1,0) R10.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 29 dirs17 dirs29 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo3.R10.PosZ
