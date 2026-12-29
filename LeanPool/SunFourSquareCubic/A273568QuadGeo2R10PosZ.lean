/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R10Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R10.PosZ
/-- Packed bitset 0 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask0 : Nat := sunMask% [
  "7ff755ffffff5fff5555ffdf77f77fddfdddddfddg19/77f777dffdddf5f555f5fd5555f5555ff5d5g14/7",
  "77fffffffdd5ff5fd5fdfdff55dfff777dddddfffffffff7777df5555ff7f77ddfdddffffffdd5d55ddddd",
  "ddf5d55g13/ddfff5d5f7fdddfff5f5fff5ff57f55557fddfdffffffff77777fdf557ff7f7ffddddff5555",
  "7f55ddffff557fff557g13/7557f5dd5ffff55ff5777fffdffdfd75f5f5dddfffffffff7777f7dfd5f5777",
  "7f7ddddfd5555f5555df57555fddfd5f5g12/75ff575dff5fffffff55ffdf57f5df57f55fddfddfffffff7",
  "ff777dfffdd7ff777ddffdf55f55555fd555ff55ffff555g12/755f555d5f5ff55f55755fdf57ff5d77777",
  "7g12/777777ffffff777ff7dddddf5555d5555d555f55555f5555g18/5dff5f555fff557fdfdffddf55555",
  "ffddddfffffff77777fdfdddg13/dddddf555f5fffffff5f555g121/75f7577f5f7f7f7f5f7d5fdf7ff55f",
  "755577fddfdfffffff777777ffddff777777ffdddf75555f755d5f755557ff5757g13/5f7555dff5f77ff7",
  "777ffff57f55d55f55fddfddffffffff7f777dffdd57ff777fdfddd55f75575ff5555f5555ff555g13/ddf",
  "dddfdfdfdddfddg10/ddfddddddddddg13/dfdfddffffffddddddffffffddddfdfddfdg19/7f5f55ffffff",
  "5fff55ff5fdf5ff55ddff555dfdddfffffff7f7777g14/dddddf55555f5dfddfdddfff5555g12/7f575d5f",
  "5f5f5f5f755f5fdf5ff55fdfddddffdddfffffff7f7777dfd555ff7777dfddddff7777ff5dd57f55d77ff7",
  "77g12/7f5f75ff5fdf5fdf575f5fdfdfff5d5f5f55dfdfdg13/df5f557fff7fdfdfdd5f7f57ffdf555f7f5",
  "7ff5f55g12/755f57ffffff755f57ffffff77ff5f755f57fddfdg17/57fffffffddfdf755f57755f57755f",
  "57g18/755755dd5f5f555f55555fdf57f55dffffffddfddg13/df5557777777dddddd75ff55575d55f5557",
  "55f5555g12/7757d75d5fff555fdf777fff57f5df5555dffddddfffffff7777f7df55d77777f7fddddf7d5",
  "5d7555dff5555d75f55d7g14/dfdddddfff555ffd555fdf57ff5f555f5dffdfdfffffff7g12/77f7fdddfd",
  "d555f5f777f7f555fdd5f5f5dg14/dfdd5f5fdf5f5f555f5fdf7ff77f5f5575dfddffffffff7f7777df555",
  "d7f7f7fdfdddd5f555f5ffd555ff5f55f575g13/7777f75d5fdf555fd5755g27/7777f7df5dd5ffffffdfd",
  "ddd5d55dffdfddd5555d55f55d5g18/5d5fdf555f5f555fffffffff555f5fdfdddg13/df575f777ffffddd",
  "dfdddfdffffffff7555f5f5d5g122/55755df5fffdd7f55ffffffdffdddd55755dddddffffffff77f77df5",
  "555fff777ffffffd55577d55d5dd55555df5555g120/"]

/-- Packed bitset 1 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask1 : Nat := sunMask% [
  "fffff7g71/7f7fff7fffff7fffff7g36/dg53/dfdff7ffffffffdg16/dg16/7fffffdffdffddfdg38/77g3",
  "5/dg16/7fffffdffdfffffdg23/dfff7g11/7ffff5fffff7dffffdg143/7fffffdg10/7g24/77g10/77fff",
  "fddffff7ffdf75ffff7g39/dfffdddg45/5dg11/dg232/dfff7g18/dffdffddfdg39/7fff7f7g10/dffff7",
  "g17/dg23/dffddfdg20/dffdg25/dg27/dg21/dffdffdfdg44/dg62/dg47/dfffff7fffff7g36/dffffdg2",
  "6/dg15/7fffffffdg14/dg125/5g50/ddfff7g27/7ffdg47/dg23/ddff7g11/7ffff7ffffff7ffdf77ffff",
  "7g97/dfffdg211/dg40/dg11/dddg23/dg30/dffdfdg147/dffdfdg26/ddg20/d5dffffdfdffffdffdg120",
  "/"]

/-- Packed bitset 2 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask2 : Nat := sunMask% [
  "g240/dffdffdffdg314/dg35/77g16/dfffff7fffff5ffff7g39/dffffddg46/dg11/dg261/ddg58/dg46/",
  "dfffdg22/dffdg75/dffdffdg157/dg48/dffffdg26/dg23/dg14/dg125/7g50/ddg31/7ffdg99/7ffff7f",
  "ffff7g354/dg11/dddg57/dfdg147/dffdg28/ddg20/dfdg11/dffdg120/"]

/-- Packed bitset 3 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask3 : Nat := sunMask% [
  "g188/dg11/dg16/dg22/dfffffddg137/7g22/7g155/dg10/7g24/77g10/7fffffddffff7ffff75g96/ddg",
  "244/dg22/dfffffddg81/dg23/dfffdg22/dffdg25/dg27/dg27/dfdg107/dg47/dg48/dffffdg26/dg15/",
  "7fffffffdg192/dg110/7g16/7ffffff7ffff7fffff7g97/dfffdg252/dg11/dddg23/dg33/dfdg147/dg3",
  "1/ddg20/ddfffffdffffffdg123/"]

/-- Packed bitset 4 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask4 : Nat := sunMask% [
  "g240/dffdffdffdg92/7fffffdffdfffffdg23/dg20/5fffff7fffffdg149/dg35/77g16/dfffff7ffdff5",
  "g44/dffffddg45/7dg11/dg255/dffdffddg105/dffddg22/dffdg78/dg49/dg110/dfffff7fffff7g36/d",
  "ffffdg50/dg14/dg125/7g50/ddg34/dg75/7g23/7ffff77ffff7g97/dfffdg252/dg11/dddg23/dg30/df",
  "fdfdg147/dffdg28/ddg20/d7dffffffdg128/"]

/-- Packed bitset 5 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask5 : Nat := sunMask% [
  "g77/7g110/dg11/dg39/dffdffddfdg92/7g14/dg23/dfff7g16/dfffff7dg190/77g10/7fffffdfffff7f",
  "fdff5g44/dffffddg46/dg267/dffdffddg105/dfffdg22/dg81/dg49/dg110/dfffff7g42/dffffdg26/d",
  "g15/7fffffffdg140/7g50/ddg110/7g16/7ffffff7ffff7fffff7g97/dfffdg211/dg40/dg11/dddg23/d",
  "g30/dffdfdg147/dffdfdg26/ddg20/dffffffffdfffffffdg120/"]

/-- Packed bitset 6 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask6 : Nat := sunMask% [
  "fff7f7g13/7fffff7f7g47/777fffffff7f77ffff7f7g36/dg53/dddfddffffffdfdfdg14/ddg15/7fffff",
  "dfffffd7f5ffdffdg21/7f7g28/d7g15/ddg15/7g16/5dddg17/dffdf7g18/dffd75dffdffdff5g13/7ffd",
  "g14/5ffffdff7dfd7ffdfddffdg13/dfffdffff77g10/77fdfffdfdff55ffff7dg14/5fff5g12/75g11/7f",
  "7f7g24/77g10/7ff7ffddffff5ffd755ff7fdg30/d5ffffdffffff7fddffffddg13/dffddg19/dddfdffff",
  "fffdg234/dffdg19/57f75fd7f5dg19/dffffffff7ffffffff7fff77ffffff55fff7g20/dfddg22/ddffff",
  "dfdddg15/dfdfddg20/dffdfddfdg23/d5g16/dfdffffddff5d5dffddg34/7ffffdfffdfdfdfffdg17/d7d",
  "dg21/7ffffffddg21/7ddg15/7f7fffffdffd7f7fff7g16/dff5g16/dfdfffddffffffdfdfdg13/dfdf7dg",
  "12/7fff77ffdfdd7fff77g20/dg34/ddg40/ddffffddg22/5f7dg13/ddffdfd7ff5fffffffdfffdg16/5df",
  "f7f77g20/7f77ffff7g19/7g12/77ffffd7ffdfffffdffdffdg13/dfffdf77g15/7ffffff57fff7fffff7g",
  "312/ddffdg37/ddg10/dfffdfdfdg15/dfdfdg27/dfdfdfdfdg122/7d7d5g18/dfffddf7f7f7fdfddg13/d",
  "fd55g19/ddffdfd5f55fdfd7d5g120/"]

/-- Packed bitset 7 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask7 : Nat := sunMask% [
  "fffff7g71/7g17/7g36/dg53/dfdg28/dg16/7fffffdfffffdg112/7g25/7g22/7g10/7g138/75g15/7g24",
  "/77g10/7fffffddffff7ffff75g36/5g38/dg20/dg245/dffdg19/dfffffdg54/dg27/dg23/dg26/dffdg2",
  "5/dg26/d5g16/dffffffdfffff5g44/dg62/dg22/dg24/dg46/dfdg31/dffdg12/7fffffffdfdg134/dg16",
  "/ddfffff7g35/7g64/7g39/df7g16/7ffffff7ffff7fffff7g313/dg40/ddg36/dg33/dfdfdg145/dffffd",
  "g26/dg21/ddfffffdffffffdg123/"]

/-- Packed bitset 8 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask8 : Nat := sunMask% [
  "fffff7g21/7g47/7f7g15/7g38/dg53/dfdg51/dfffffdfffffdg56/7g146/dfffffdg152/7ffdg11/dg41",
  "/dg53/dg11/dg260/7ffdg32/7g13/7g32/dg26/dg26/dffdg20/dffdg53/dfffffdg39/7ffffdg11/dg18",
  "/7g79/dfffffffff7g19/7g30/dg22/dg159/7g14/dg17/dg26/7g29/7g19/7g71/7g390/dg53/dg127/dg",
  "21/dffffdg26/dg21/dg137/"]

/-- Packed bitset 9 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask9 : Nat := sunMask% [
  "g27/7g47/7f7fffffffff7g44/dg53/dfdfffffffffdfdg16/dg22/dfffffdg61/dg71/dffff7g18/dfff7",
  "dffffffdg42/7g35/7g11/7ffdg64/7g24/77g10/7ff7ffddffff7ffdf75g96/ddg244/dg22/5ff7ffdg32",
  "/7g21/dg27/dg23/dg26/dg23/dffdfdg27/5g18/dfffffdffff5g39/7ffffdg62/dg47/dg29/7g18/dfff",
  "fdg42/7g16/7g127/df7g14/dg38/5fff7f7g104/7g16/7ffffff7ffff7fffff7g313/dg40/dg11/dg25/d",
  "g33/dfdg147/dffffdg26/d5g20/ddfffffff5fffffffdg120/"]

/-- Packed bitset 10 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask10 : Nat := sunMask% [
  "g27/7g47/7f7fffffff7f7g44/dg53/dfdg28/dg22/dfffffdfffffdffdg21/7f7g46/dg32/ddddg20/df7",
  "g18/dffd77fffffffffdg31/dffffdfffffd7fffffdg16/dg54/dfff5g13/dg11/7fff7g24/77g10/7ff7f",
  "fdg11/5ffffdg30/ddffffdffffff7fffffffdg14/dffdg20/ddg10/dg234/dg22/5ff7ffd7g22/dffffff",
  "ff7ffffffff7g12/7g154/dfffffdffff5dffdg35/7ffffdg11/dg17/dffdg51/7g19/7fffffdfff7g25/5",
  "g30/dg17/dffffdg12/7ffff7fffffd7g60/dg41/dg29/df7g14/ddffffdg11/dg20/5fffff7g49/7g48/d",
  "fffff77g15/7ffffff77fffffffff7g354/ddg16/dg17/dg35/dg127/d7fdg18/dffffdfffffffdfdg14/d",
  "fddg20/ddfffffff7g128/"]

/-- Packed bitset 11 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask11 : Nat := sunMask% [
  "g27/7g45/7f7f7f7fff7fff7g148/dfffdffdffdd55ffdffdfffffffff777g20/dff7g16/dg15/7ff7g20/",
  "dffdff7df5ffddg11/7fffffff5ffffffffddfdfff5ffff5ffdff7df5ffdg17/7ffff7g12/dfffff7ff7ff",
  "ffffffddg10/7ff7g11/7ffdg11/5ffff7g11/7g60/77f7ffffffff77fffffdfdff55f7ffdffdff5ff5ff5",
  "g44/dffff5dfffdddg10/7g28/7dg135/7ff7f7g24/7df5f7g13/7f7ffffffff77g10/75f7ff77fdff7df5",
  "f7fffff7g17/7g18/dffdffddfdfffdg11/7ffffdffdfffffffffdfdfffffffff7fff7g11/7g44/ddfddfd",
  "dg14/dfdffdffffffdffdfdffffffdffffdg26/7ff7g18/7ff7ffdffff5dffdg29/dfddff7fdff7fffdffd",
  "g55/dffdg11/7ffffffffdg17/7ff7ff5fffff7fffff7g12/7f7ff7g24/5ffff5dfdg21/7g11/dffff7ffd",
  "ff5fffff7g128/77f7g21/7ffffffffddg18/55fff777ffddfffff5ffffd75df5g24/7f7g21/5fffff5f5f",
  "ffffdfffffffff7f7fffdfdfff7f7fffffdfff7ffff7ffffff5ffff75ffff7g43/dfffdg25/7fffffdfffd",
  "fffffff7fffffdfffdg175/777ffdf5dg23/dfdddf5f7fffff7g30/dfdfffffffffdddfffdfddg14/dfdg1",
  "0/ddg18/dffdfdg147/dffdfffd77f5fddg17/5dfdg13/7f7f7d7fdffdffdf5fffff5g120/"]

/-- Packed bitset 12 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask12 : Nat := sunMask% [
  "g73/7fff7g162/dffdffdfddg58/dg39/dffdfffdfdg23/dg20/5fffff7ffdffdg173/77g10/77g10/77ff",
  "ffdfffff7ffdff5g44/dffffddg45/7dg248/7g18/dffdffddfdg15/7g29/7g60/ddg22/dffdg239/5ffff",
  "f7fffff7g72/7g19/dffdg264/dfffffdfdg15/7fffffffdfff7g23/7ffff75ffff7g97/dfffdg182/dg28",
  "/dfdg50/dfdg23/dg30/dffdfdg147/dffdg28/ddg20/d7fffffffdg128/"]

/-- Packed bitset 13 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask13 : Nat := sunMask% [
  "g27/7g47/7f7f7fff7fff7g152/dffdffdd55g38/dg19/dg18/7g20/dffdfffff5g23/5g15/dffff5fffff",
  "7df5ffdg185/77g10/5df7ffdfffff7ff7ff5g44/dffffddg45/7dg267/dffdffddfdg45/7g60/ddfdg20/",
  "dg21/dg31/7ff7g24/dffff5g36/dff7fdff7g62/dg47/5fffff7fffff7g14/7ff7g66/dffff7ffdff5fff",
  "ff7g128/77f7g50/d5fff777g68/dg35/7g11/7ffff7ffffff7ffff75ffff7g47/dg49/dfffdg182/dg28/",
  "dfdg38/dg11/dddg23/dg30/dffdfdg147/dffdfffff7g23/dg20/d7fffffffdg128/"]

/-- Packed bitset 14 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask14 : Nat := sunMask% [
  "g27/7g47/7g11/7g148/dfffdffdffdd5dg15/777g20/dff7g35/7g20/dffdff7dfdg15/7fffffff5fffff",
  "ffffdg10/5ffffffff5g176/77f7ffffffff77fffffdffff5ff7ffdfffff5ff7g52/5dg16/7g28/7g139/7",
  "f7g27/dg15/7f7g20/7ff7ff77fffffff5f7g23/7g18/dffdffddfdg15/7fffffffdfffffffffdg11/7fff",
  "7g56/dg23/dffdg11/dffffffdg187/7ffffffffdg20/7ff5fffff7g78/7g287/dfffff5f5g15/7fffffff",
  "dfff7f7fffffdfff7g11/5ffff7g49/dg29/7fffffdfffdfffffff7fffffffffdg175/777ffff7g26/dfff",
  "5f7g48/dfdg23/dg11/dg171/dffdg29/dg20/d7ffffdffdg128/"]

/-- Packed bitset 15 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask15 : Nat := sunMask% [
  "g27/7g47/7g11/7g152/dffdffddf5g15/777g20/dff7g32/7ff7g20/dffdfffdfdg15/7fffffff5ffffff",
  "ffddfdffffffff5ffdfffff5g20/7ffff7g18/7ff7g20/7ff7g11/7ffdg11/5ffff7g72/77f7ffffffff77",
  "fffffdfdff5df7ffdffdff5ff7g70/7g28/7g136/7ff7f7g27/5f7g13/7f7ffffffff77g10/7ff7ff77fdf",
  "f7ff5f7g42/dffdffddfdg33/dfdg13/7g57/dg22/dfffffffffdffdfdffffffdg34/7g29/7g39/7g67/dg",
  "14/7g29/7ff5fffff7g18/7g29/7ffffdg24/7g28/7g129/7f7g50/d5fff777fffffffffdg34/7g23/5fff",
  "ff7g17/7fffffffdfff7f7fffffdfff7g11/5ffff7g49/dfffdg25/7fffffdfffdg17/dg175/777ffff5g2",
  "4/dfddff5f7g48/dg25/dg11/dg171/dffdfffff7g23/dg17/7ffd7ffffdffdg128/"]

/-- Packed bitset 16 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask16 : Nat := sunMask% [
  "fffffdg12/ddffff7ff7fffdffffddg23/7f7ffdffdfffdf7f5fdfffd77f7ff5g19/77g20/dff7fffffff7",
  "dfdg11/77f7dff7f7ff7fffdffffdffffffdf5ff5ffffffdf5ff5g13/ddfffdf5g15/5ffdff55ffffdffdf",
  "fffffff7777ffdf57fff7f7ffdddfffdff5g16/5g15/7fd7ffdddg15/dffdfdfdfffddddfffffffff77f7f",
  "fdfd5fff7f7fffffffffdfdfd5fdffd77f7ffffdffdg12/7ffff75dg10/ddffff7ff7ff57ffffddg10/7ff",
  "ff7dffffffff7ffdfffffddfdfd5dfff5g11/7g12/7dfff5g13/dg10/77fff7g12/77f7ffffffff77ffffd",
  "dfdff5df5f5ffffff7ffff75ffffdg18/7g23/77g16/7f7g27/777fffffffff7g234/dffff7g17/5ff5ff5",
  "5g22/dffffffff7fffdfdffffffff77fffff7g23/dfffdg25/dfffdddddg14/dfdfffffffffddfdfdfffff",
  "fdddffdg24/7f7ff5g18/dff7ffdffff5dffdffffffff7f77f7g15/dfddff7f55f7g11/7ffdg14/dffdg24",
  "/dffffdffdfffffffff7f7ff7dffff7ff7fffffdffdfffff7ffdffd7ffff77g17/7ffff5g12/dfffffdfff",
  "fd5ffff5dg17/dg17/7ffff7fffff57ffff7g19/d5ff7g18/7fffff75fff7fddg28/ddffffdfff7f55ff7f",
  "7fff7g18/7d77f5dd5fffffffffddffffdffdfdffffffddfdg14/df55f77777ffdddffd7dg34/7fdff75f5",
  "g15/5fffff7fffffffdfffffffff7f7ff7df5ff77f7fffffdfff7ffff75f5fff7ffff7ff5ff7g14/dffddd",
  "dg10/dffff5fffff55fffdffdg22/77fffddfffdffffff7f7fff77ffff5f5ffdg120/7f77f7ff7g39/7777",
  "ffdf5g15/5df5fffdfffd77f7g26/5d7fffffffffddg10/55ffffdfddg14/df57fff77ffffdddfffdg11/7",
  "f7ff5f5g124/d57f7g18/dffdfffffff7fdddfffffffff77ff7df5df7g15/5f7d5fffffff7f7ff7ff7g120",
  "/"]

/-- Packed bitset 17 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask17 : Nat := sunMask% [
  "g27/7g47/7f7fffffffff7g47/7g34/7g17/5ff5ffffffffdg39/dfffffdfffffdffdg32/dg19/dg18/7g3",
  "2/dddg17/d5fff7g11/dffff5fdfff7ff7ffffdg33/dffffffff7ffffffffddg25/7g14/dg64/7g24/77g1",
  "0/5df7ffffffff7ffff75g95/77g10/7g257/5fffffdg23/dg24/7g63/ddfddg14/dfdg21/dfdg29/7ff7g",
  "18/dfffffdffff5dffdg32/dff7fdff7g62/dg41/7fffffdfffff7g23/7g30/dg17/dg17/7ffff7fffff5f",
  "ffff7g128/77f7g12/dg17/ddg18/55fff777g49/7g18/dg29/dfffff7g16/7ffffff7ffff7fffff7g47/d",
  "g25/77g17/7g207/dg53/dg11/dfffffdfddg14/dfdg33/dfdg147/dg12/dg19/dg20/d5fffffff7g128/"]

/-- Packed bitset 18 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask18 : Nat := sunMask% [
  "g24/7ff7g47/7f7ffffff77f7ff7g71/dg23/dfdfffffffffdfdffdg13/ddg21/dfffffd7ffffdffdg21/7",
  "f7ffffffffdg19/dg17/d7g31/dddg16/dff5fff7g18/dffdf7f7ffffdffdg42/d7g22/dg17/ddg35/dfff",
  "5g13/dg11/7fff7g24/77g10/7df7f5g12/7ffffdg43/7g58/7g234/dg22/5ff7ffd7g22/dffffffff7g21",
  "/7g154/dfffffdfffffdffdg32/dff7g34/dffdg71/7ffdffdg29/5g24/dffff5dg17/dg17/7ffff7fffff",
  "d7g24/ddg34/ddg34/dfffffddg28/df7g14/ddffffdg11/ddg19/5ff7ff7g49/7g71/7g17/7g300/ddg52",
  "/ddg16/dg17/dg30/7ffff5g126/dd7f7g18/dg14/dg16/ddg19/7ddfffffff7g128/"]

/-- Packed bitset 19 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask19 : Nat := sunMask% [
  "g27/7fffdffffddg23/7f7ffdffffffdf7f5fdfffd7ff7g23/7g23/7fffffff7g14/77g10/7ffffffffdff",
  "ffffff5ffdg32/7g15/5ffdff5dffffdffdfffffffff777ffdfdg15/dff7g32/7ff7g32/dg11/77ffffffd",
  "5g20/5fdffffff7g20/7fffff7g17/7ff7g20/7fffffdffffffff7ffdg11/5g29/7ffff7g42/77f7ffffff",
  "ff77fffffdfdff5df7f7ffffff7g29/7g23/7g17/7f7g27/77g250/7g17/dffdff5dg22/dffffffff7fffd",
  "fdffffffff7g161/dff7ffffffffdffdg29/dffdfffff5f7g62/dffdg11/7g26/7fffffdg24/7ffff7g24/",
  "5ffff5dg35/7g65/7ffff7g41/7f77ff7g27/7f7ff7fffffffffdfffffdffdffffffffddfdg16/55ff7777",
  "ffffffff7dg34/7fffff7f7g15/5fffff7fffffffdfffffffff7fffffdfdfff7f7fffffffff7ffff75f5ff",
  "f7g54/dfffdg25/77g17/7g143/7g45/df5g15/5df7fffdfffd7ff7g50/dfffffdfddg14/dfdg11/dg174/",
  "dfffffff7fdg11/7fffffffdg17/7f7d5fffffff7g128/"]

/-- Packed bitset 20 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask20 : Nat := sunMask% [
  "g36/dg26/7ffdffdfffff7f5fffffdg59/7dg29/dffffdffffffdfdffdg48/dfffff57ffffdffdg21/7f7f",
  "fddffffdg38/7g31/ddg17/dff5fff7f7g14/7fdffdfff7g44/7g29/dffffffff7ffdfffffddfffffdg33/",
  "7g54/77ffffdfffff5df7f5g60/77g46/77g268/5fffff57g22/dffffffff7fffdfdffffffff7g161/dfff",
  "ffdfffffdffdg29/dffdfffff5g106/7ffdffd7g28/7g12/dfffffdfffff5ffff5dg35/7ffff7ffffff7g4",
  "7/7fffff77fff7g41/7f7fff7g27/7f7g12/dfffffdg11/ddfdg14/dfd5ff7ff7ffddfffdg41/7g71/7g61",
  "/7g29/7fffffdfffdg198/dfdg15/5df7fffdfffdfff7g38/dg11/5fffffdg17/dff7g374/"]

/-- Packed bitset 21 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask21 : Nat := sunMask% [
  "8080f0ffffff8490f09c89f88083f082fff8c4cff58084f48888f8ffc8f0c4c6ff9899f28190f191dff1e6",
  "e6fec290f08280ffe4cdf4g12/8cc8faffffff888afbfbfffb88ccf99999f98888f89fc8f8cccefff898f9",
  "8888fd88cffaeaaafa8a9ff88898ffdcccfd8182g16/eeff8f8aff8fffffc1c0ff8580ff8580ffffffffc7",
  "c6ff8bf8ff9999g15/3d1ffa3aaffc5ccff9191f1ffffffbfbbfb9f99f9ffffff9bfff59fd1f1919fff919",
  "1f19ff9f1f5d7ffbbfbf3d5ddffbfdff5f3b3fbff91f1f3f3ffd5ddf780fff0g11/0fc9ffc909ff0c2fff1",
  "e4dff5ffdff5809ff49ffff8f4dfff8a9fff889ff9f0dff0f2bffa939ff1c09fffc4dff4a4a1f0ffffffb1",
  "b9f1bca9f8ffffffb2fff0a8eff9ffffffe4e5f4ffffffe4e7ffeffff4a0a1f1bffff8e2abfaa2bff8f0a1",
  "ffe4edf49f91f3ffffff8080f29c88fa8882f2e6ffff8ff0f38888fa99d1f39fc8faffffff8898f28082f3",
  "81eff2e2f2fa8390f28f80ffc4fcf7aff2f2ffffff89f8f09ef8f888f2f08afff88af0f188f0f0aaf2f29f",
  "f8f0cef6ffffffff88f0f18cfff0fafffaaaf0f088f0ffccfcf5g108/8ca8ffffffff8280f29d88fa9593f",
  "393fff3ffffff8888fa8088f2ffffffc7c6ff8898fa8f80f3b3fff3e2a2faffffff8080ffc4ccf6999bf9f",
  "fffffcccefdffffffcccefcaefffa99dbf9fbaafaf88af89fcff8cccfff889af8888af988cff8eaaffa8f9",
  "ff8988affcceefcg12/cf80f09f88f88f8af88ffff08fc0f1afe2ffcf80f89fccf0ffffffff98f09f91f18",
  "fcff0ffbbffff90f0ffffffcffff48fc2f0ffffff9fdff19ffaffcfc2ff8ffffaffd2f19fc2f28fd2f09fe",
  "affcffeffffdaf18feaf38fcff8efe6fa8fd3f0afd2ffcfcff48ffcf0g12/9cf8f8ffffffc6fff490f8f1f",
  "0f8f484f9f0dff8f8ccffff88f8f2e6fff7a1fff0e2fafaa2fef2a2faffc4fcf6f4c4f4ffffff8085f0dcc",
  "cfc8196ffa2fff0e4c5f5c084f08884f89ffcf4c4f6ff8c9cf28185f380cff0e2a6faffffff8084ffc5ccf",
  "4f9f5f1ffffffd991f19d99f9999ff9ffffff99d1ff9991f1ddd5f5dfd9f1dfd7ff9999f1ffffffbbfff3f",
  "fb3fbbfb3f3999bffddddf5f081f0fffffff0c1fafda9faf083f0f2fff0f0cff1f081f0f291f0ffc9f0f4f",
  "ffff8d9f0f081f1f0cff0f2a3faf291f0f18ffff6eff6f0fff0fffffff08ff0fc8ff9f4cff0f6fff4ffcff",
  "1f19ff9f0aff0ffcff0f4cffffcdff4ff8ffff6fff2f2affaf29ff8ffafffffcff48084f0ffffff988cf89",
  "c8cf884f6f082fff084d4f58084f080a4f09fccf0c4deff889cf08084f180cff0e2a6fea2b6f288acfff5c",
  "cf4c484f0ffffffc084fadd9df9c086f0c6fff0c0c6f3c884f0c084f0ffffffc4cfffd99dffe084ffc8cff",
  "0ffffffd39dffc084g20/b2e2f29ceff8c4e6f482fff082e1f1f4e4ffc4e4f49fe9f8cce6ffa8f8f4f0e8f",
  "1f0eff0e2e2fa83f0f0a0e0ffc4ecf480a8ffffffff8181ff9c98ff82a2ffc2ffff88d8fff0a0ff80f0fff",
  "fccffc6c7ff88b9ff91f1ff80cfffe2a2ff8290ffc082ffc4fcff8080f4ffffff8098f09c88f888aaf882f",
  "ff4afc0ff8284f08080f09fc8f2ffffffc898f8c294f180fff0e2a2feffffff888fffc4eefc8083f0fffff",
  "f8081f0fc8df8f483f0ffffffa2e3f3ffffff8889fcffffffc4c7ff88b9f08083f188cff8e6e7ffe2b3f2c",
  "6c5ffccfdfc"]

/-- Packed bitset 22 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask22 : Nat := sunMask% [
  "8080f0ffffff8090f09c89f88083f082fff0c4cff58080f08888f8ffc8f0c4c6ff9899f28190f191dff1e6",
  "e6fe8290f08280ffe4cdf4g12/8888faffffff888afbfbfffb88c8f99999f98888f89fc8f8cccefff898f9",
  "8888f988cffaeaaafa8a9ff88898ffdcccfd8182g16/eeff8f8aff8fffff81c0ff8180ff8180ffffffffc7",
  "c6ff8bf8ff9999g15/391ffa3a2ffc5ccff9191f1ffffffbfbbfb9f99f9ffffff93fff19fd1f1919fff919",
  "1f19ff9f1f5d7ffbbfbf3d5d5ff9fdff1f3b3fbff91f1f3b3ffd5ddf780fff0g11/0fc9ff8909ff082fff1",
  "c4dff5dfdff5809ff09ffff8f4dfff8a9fff889ff9f0dff0f2bffa939ff1809fffc4dff4a0a1f0ffffffb1",
  "b1f1bca9f8ffffffb2fff0a8eff9ffffffe4e5f4ffffffe4e7ffeffff4a0a1f1bffff8e2a3faa2bff0f0a1",
  "ffe4edf49f91f3ffffff8080f29c88fa8082f2e6ffff8ff0f38888fa9191f39fc8faffffff8898f28082f3",
  "81eff2e2f2fa8390f28f80ffc4fcf7aff2f2ffffff89f0f09ef8f888f2f08afff88af0f188f0f0aaf2f29f",
  "f8f0cef6ffffffff88f0f188fff0fafffa8af0f088f0ffccfcf5g108/88a8ffffffff8280f29d88fa9193f",
  "393fff3ffffff8888fa8080f2ffffffc7c6ff8898f28f80f3b3fff3e2a2faffffff8080ffc4ccf6999bf9f",
  "fffffcccefdffffffcccefc8afffa99dbf9fbaafaf88af89fcff8cccfff889af8888af988cff8eaaffa8f9",
  "ff8988affcceefcg12/8f80f09f88f88f8af88ffff08fc0f1afa2ff8f80f09fc8f0ffffffff98f09f91f18",
  "fcff0ffbbffff90f0ffffffcffff48fc2f0ffffff9fdff19ffaff8fc2ff8ffffaffd2f19fc2f28fd2f09fe",
  "affcffeffffdaf18fe2f38fcff8efe2fa8fd3f0afd2ffcfcff48ff8f0g12/9cf8f8ffffffc6fff490f8f1f",
  "0f8f080f9f09ff8f8ccffff88f8f2e6fff781fff0e2fafaa2faf2a2faffc4fcf6f4c4f4ffffff8085f0dcc",
  "cfc8196ff82fff0c4c5f58084f08084f09ffcf0c4f6ff889cf28185f380cff0e2a6faffffff8084ffc5ccf",
  "4f9b1f1ffffff9991f19d99f9999ff9ffffff99d1ff9991f1ddd5f59fd9f1dfd7ff9999f1ffffffbbfff3f",
  "bb3fbbfb3f3999bffddddf5f081f0fffffff081f2fda9faf083f0f2fff0f0cff1f081f0f291f0ffc9f0f4f",
  "ffff899f0f081f1f0cff0f2a3faf291f0f18ffff6eff6f0fff0fffffff08ff0fc8ff9f08ff0f6fff4ffcff",
  "1f19ff1f0aff0ffcff0f4cffffcdff4ff8ffff2fff2f2affaf29ff0ffafffffcff48084f0ffffff988cf89",
  "c8cf880f6f082fff080d4f18084f080a4f09fccf0c4d6ff889cf08084f180cff0e2a6faa2b6f288acfff5c",
  "cf4c084f0ffffffc084f2dd9df9c086f0c2fff0c0c6f3c084f0c084f0ffffffc4c7ffd99dffc084ffc0cff",
  "0ffffffd395ffc084g20/b2e2f29ceff8c4e6f482fff082e1f1f4e4ffc4e4f49fe9f0c4e6ff88f8f0f0e0f",
  "1f0eff0e2e2fa83f0f0a0e0ffc4ecf480a0ffffffff8181ff9c98ff82a2ff82ffff88d8fff0a0ff80f0fff",
  "fc8ffc6c7ff88b9ff91f1ff80cfffe2a2ff8290ff8082ffc4fcff8080f0ffffff8090f09c88f888aaf882f",
  "ff08fc0ff8280f08080f09fc8f2ffffff8898f88290f180fff0e2a2faffffff808fffc4eef48083f0fffff",
  "f8081f09c89f8f083f0ffffffa2e3f3ffffff8889f8ffffffc4c7ff88b9f08083f188cff8e6e7ffa2b3f2c",
  "6c5ffccfdfc"]

/-- Packed bitset 23 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask23 : Nat := sunMask% [
  "fff7g23/7g17/5g11/dg35/7fffff5g46/ddfdfffdffffddffffeg14/dffffffffdffeffeffefffffffffd",
  "g10/eg17/efffdfffffdfffffdfedfffff7fffffdg14/dg26/7ffffeg11/dg27/dffff5dfddfddfffffffd",
  "ffffffdfdfff7g16/dffdg15/7g32/dfffffdfffffffdg15/dg11/dg13/dg11/dfffdg32/dfeg11/dg15/d",
  "g23/7f7g17/cfff5g32/dg17/dg11/dffdffffffffdg11/dg11/dffffffffdg227/dg14/dffdfffff7ffdg",
  "20/dg11/7g13/7g11/effffffdg13/dg26/dffffffdfdffdffffffffdfffdfdffdg11/dffffffffdffdg44",
  "/edfefffffcfffff5g15/dg16/dffcfff7f7ffdffcffffffffdg17/d7f6g12/dfffffdff7fffffffefffff",
  "dfff7f6ffdfffdfeg11/dffdffeff7dfcffcffeffefff7g19/7g24/dffff5dg10/7ffffffdffffdg17/7ff",
  "fffdg26/effeg29/cfffffdg17/cg20/effdg14/eg12/7g14/dfffffdg11/dg26/7ffdg26/7ffdg14/5f7g",
  "15/dfffff7fffffff7fffffffff5g11/dg17/7f7g15/7f7g233/eg39/dfefffdg31/eg12/dffdg26/dfeff",
  "edff7feffffffdfeffffff7fffffdffdfeffeg11/effeff7ffffffffeffeg20/eg42/7g10/effffff7g22/",
  "effffff7ffffe7g10/ddf7g18/dffffdfffffffffdffdffff6g18/dffffcfffff7dffffcg12/dg13/dg24/",
  "7g22/ddg25/7ffdg15/dg11/"]

/-- Packed bitset 24 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask24 : Nat := sunMask% [
  "fff7g23/7g17/7g47/7g103/eg20/eg35/eg54/7ffffeg248/eg435/7g35/7g25/eg149/efffffeg45/7ff",
  "fffffeg51/7g17/7f6ffffffffeg17/eff7g11/efff7g19/7g41/7g171/7g59/7g29/7g17/7f7g21/7g17/",
  "7g31/7g15/7g277/eg35/eg69/7g28/eg35/eg42/7g10/effffff7g29/7ffffeg14/7g71/7g138/"]

/-- Packed bitset 25 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask25 : Nat := sunMask% [
  "fff7g41/7g47/7fffff7g64/eg32/eg111/7g689/7g35/7g227/7g37/7g21/7g17/7f6ffffffffeg17/eff",
  "fffeffffffffefff7g19/7g41/7g279/7f7g21/7g17/7g47/7g412/eg35/eg42/7g10/eg36/7ffffe7g13/",
  "7g41/6g87/7g80/"]

/-- Packed bitset 26 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask26 : Nat := sunMask% [
  "fff7g23/7g17/7g47/7g124/eg35/eg54/7g49/7g203/eg51/7f7g17/eg363/7g35/7g227/7g35/7g23/7f",
  "ffffffefffffffff7f6ffffffffeg20/7g11/efff7g19/7g29/7g11/7g29/7g65/eg23/eg20/eg30/7g59/",
  "7g29/7g17/7f7g21/7g17/7g29/7f7g15/7f7g392/eg53/eg42/7g10/eg36/7g19/7g71/7g138/"]

/-- Packed bitset 27 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask27 : Nat := sunMask% [
  "g45/7g47/7fffff7g64/eg96/7g47/7g49/7g27/7g35/7g575/7g35/7g172/eg54/7g37/6g21/7g17/7f6f",
  "fffffffeg23/effffffffefff7g19/7g29/7g11/7g171/7g59/7g29/7g17/7f7g21/7fffffff7g57/7g358",
  "/effefff7feg26/effeg11/effeg14/eg20/eg42/7g10/eg36/7fffff7g55/6g23/eg63/7g80/"]

/-- Packed bitset 28 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask28 : Nat := sunMask% [
  "ffe7ffffffffefffffffeg15/efefffeff7g10/efffeg23/efffffeff7ffeff7g58/efffffeg17/eg14/eg",
  "54/eff7g20/efffffeg26/7ffeg46/7g23/7fff7g35/7fffffff7g29/eg36/efffffeg23/eg13/eg32/eg1",
  "4/eg15/efffffefeg15/efffffffeffffffffeg113/6ffffffeffffefffffefffff6g17/6g48/eg10/7g13",
  "5/7f7fffff7ffffffeg17/eff7ffffffffeff7ffffffffeg13/effffffff7g128/eg17/e7g10/eg24/7fff",
  "feg32/6g21/7g17/7f6ffffffffeg15/efefffffefffeffffefff7ffeg16/7g29/7g24/efffffefffffeg1",
  "7/eg236/7g11/7g11/7g65/7g290/eg11/eg55/effefff7f6ffffffeg13/eg12/7ffeffffeffeg14/effff",
  "ffeg13/efffffffffeff7g29/7g10/efffeg32/7ffeff7g25/effeffeg14/e7fffff7f6ffeg20/eg26/eg1",
  "1/e7f6g14/effefff7feffffffefe7g10/eg15/effffeffffffffeg12/7ffefeffffffffe"]

/-- Packed bitset 29 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask29 : Nat := sunMask% [
  "ffe7g41/7g10/eg42/7g64/eg17/eg14/eg57/7g53/7g77/7g35/7g575/7g35/7g11/7g22/eg192/7ffffe",
  "g32/7g21/7g17/7f6ffffffffeg17/efffffeffffffffefff7g19/7g321/7g11/7g11/7g65/7g401/7g46/",
  "eg12/7g29/7g10/eg36/7fffff7g25/eg21/7fffffff6g23/eg26/eg36/7g65/7g14/"]

/-- Packed bitset 30 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask30 : Nat := sunMask% [
  "ffefffffffffeg25/efffeff7g10/efffeg32/7ffeff7g176/efffffeg29/eg70/7fff7g35/7g74/efffff",
  "eg23/eg239/eg83/eg146/7g14/eg17/eff7ffffffffeff7ffffffffeg169/eg36/7ffffeg32/7g21/7g28",
  "/eg15/efefffffefffeffffffff7g74/eg11/eg254/7g11/7g11/7g65/7g365/7g35/7ffeg43/effffffff",
  "feg43/efffeg35/eg58/7g87/7g11/7g53/7g14/"]

/-- Packed bitset 31 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask31 : Nat := sunMask% [
  "ffeg17/eg17/effffff7g10/eg36/7fffff7g287/7g35/7g575/7f7g33/7g11/7g160/eg18/7g35/7g37/6",
  "g21/7g17/7f6ffffffffeg17/efffffeffffffffefff7g19/7g29/7g291/7g11/7g11/7g65/7g365/7f6g4",
  "1/effeg14/eg20/eg12/7g29/7g10/eg36/7fffff7g25/eg21/7fffff7f6g23/eg39/7g23/7g11/7g68/"]

/-- Packed bitset 32 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask32 : Nat := sunMask% [
  "ffefffffffffefffffffeg15/efefffeff7g10/eg36/7ffeff7g152/eg29/eg104/7g35/7g74/efffffeg2",
  "3/eg13/eg69/eg148/7ffffffeg34/7g59/7g150/eg20/7ffffffffeff7ffffffffeg22/7g158/eg24/7g3",
  "7/7g21/7g28/eg15/efefffffefffeffffffff7ffeg83/eg254/7g11/7g11/7g65/7g365/7g35/7ffeg29/",
  "eg13/efffffffffeg43/eg39/eg31/eg24/7f7ffeg59/e7g16/effffff7ffffffffefe7g10/eg15/eg13/e",
  "g12/7ffeg11/"]

/-- Packed bitset 33 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask33 : Nat := sunMask% [
  "fff6f6fffffffff4f5fefffeeefff6eefffdeeffffeff4f4fffffffffefffff7fffefdfefff5fdfffffdff",
  "ffffeef4ffffffffeffdfcg12/dcceffffffffeefeffffffffccdefffffffdecceffffeefffefffffcfefd",
  "ccdefddddfffffffffcedffcffffffdffefdffceg16/efffcffeffdfffffcfccffeff4fff5c4fffffffff7",
  "e6ffcffeffdfddg16/d7g10/dcfff7d7g26/dffffddffdffdfffffd5f5fffffffff7f7g16/dffdf7f7ffff",
  "ddfdffffffdfddfffffff6g11/5ffffffd4fff4c6ffffecdfffffffffd5dg10/6ffffeeffffccdffdf4dff",
  "5ffffffd7dff5g13/7f7f6fffffffdfdfdfdfffeg11/dfdg10/e5f5fffffffff7f7ffeffffeedf5fdg12/e",
  "7fffcffffffeffdffffd7fffffffffddff7ffffffddfffff7g10/dffdffffd7g14/ddfdffdddffff5fffff",
  "7f7ffd7f5ffffffffdffdg219/efeg14/dfffffd5ffffd7g10/cffcfff6feg11/6fffdfcffcff4fff7ffff",
  "e6f6g14/cffcg15/eeeg15/eg24/effffeefffffffffeeffffeeeg21/efeeg14/dg11/cffeffcg17/cfccg",
  "16/dcffdfd7ffcg13/ddffffffffcfffffffcefeg18/effeffeg14/ef6ffdfffffeefffffefffffefdffff",
  "ffefcffdeffefeeg13/cffcfffff7g12/dg11/cffff5dffffffffdf4cffdfffffeg14/eg10/5effefeg12/",
  "effefef6cef6ffffffddedf5ffffffc5feffe6fff5fccdffffffffccfcfffffefff6feffddddffffffffe4",
  "cff5f7g16/cfccfcfff7f7ffffffdddff5ddffffddfffdffffffddfdg23/7ffddddfdg15/7fffff7f7ffff",
  "ffffdffdfefff6fffffffccffffffffef4fff4f6fff5fccffffffdfcf6dfffffeffff6fffffcfdfefcddfd",
  "f4cff5f6fffef6ddf4ffffffffeffefeg11/ccffffceffffcfffff6ffffffcg22/6effffcg11/7g11/6dg1",
  "1/cg112/6e7f7g13/dfffff7fef7ffffffccdfffcff4f7d4f4fffffffffeeg10/cd4ffcccffdg37/ef6f7d",
  "ceffeg12/dg11/c4e6ffffeffffeefffecfefefcfefff6eff7e6f6fec7fef6ffffffdfffffffeeffffffff",
  "dfd5ffffffffefffffcfffffcfdcfffff4ffcffcffffefffffe7ffdffdffdff5ffcfefffeffeffdfd7ffff",
  "ffffcffcg111/6e7f7fffffffee7f7ffeffefefffeffffffefefffffffffeeeg10/7f7fffefffefffffffe",
  "effff7f7fff6f7f6ffffffeffffe"]

/-- Packed bitset 34 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask34 : Nat := sunMask% [
  "g63/7g11/5fdg97/dfffdfffffffddg29/dg21/dfffffdfffffdfddg21/7f7ffdfffffdg19/dg16/7dg32/",
  "ddffdg21/7f7g16/dffdf7f7g44/d5ffffd7g29/7g10/ddfffffdg29/7g17/dg15/dg25/7g11/df5fdg17/",
  "dg36/ddfffff7g40/ddfffffdfffff7ffffdg257/d5ffffd7g31/7fffdffffdff7fffffffff7g154/dffff",
  "fdg37/dfffdff7ffdg13/dg17/dg68/dffffffffdffdg29/7g24/dffff5dg46/dg26/dff7g19/dffffffff",
  "f7fddg40/ddg30/7g14/ddffffddg10/dffdg23/7ffddg19/7g25/7g19/5g11/dg23/7fffffdg11/dfffff",
  "7fffffffff7g303/dg50/ddg16/dg30/dfffffdg11/7ffffdg341/"]

/-- Packed bitset 35 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask35 : Nat := sunMask% [
  "g15/7g14/efffffeffffffff5g44/eff7g152/dfffffcffdg11/dg14/cfffffdg37/dg27/dffffddffdffd",
  "ffffffff5g11/7g23/7g50/cfffffefdg27/efffffcg70/dg15/5g14/efffffeffdfdg12/effffeg54/dff",
  "fffffdg15/dfffffdg269/dg11/dg32/7ffffffffeff5ffffffffeff7g178/cdg16/dffffff7g37/eg24/e",
  "g16/6ffdfffffeg14/dffffffffefffeffffeg23/7g12/dg16/5dg10/7g24/eg11/effffeg48/effff5g30",
  "/dg44/7g14/dg20/dg26/dg26/7g19/6g17/eg11/7g35/eg17/efffffeg231/7f7g39/7f7fff5g23/5g47/",
  "7ffdfeffeg12/dg13/efffffefffffffffeffffeg12/effffeg20/eg12/7g22/ddfffff7fffffdffffeg18",
  "/5g17/7g125/7g104/"]

/-- Packed bitset 36 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask36 : Nat := sunMask% [
  "g17/7g11/7g33/7g11/5fdg67/dg29/dfffdfdg36/dg27/dfffffdfddfffffffffdfdg14/dfffffdffdg35",
  "/7g31/ddffdffffffffd5f7fffffffff7f7g23/7g50/d7g16/dg12/7g10/ddfffff7g33/7g13/dg15/dg13",
  "/5f5fffffffff7g11/df5fdg33/7g27/7g19/7g27/7g274/d7g31/7fffdg11/7fffffff7g176/dffdg20/d",
  "g37/dg68/dg54/dg11/dffff7dg11/dg76/7g13/7fff7g47/7g27/7f7g11/7ddfffffffffdfffffffdfdg2",
  "6/dddffdg15/7fffffff7g17/7g23/7f7fffffdg11/7g11/7fffffdg15/7g43/dg11/7ffffffdg22/7ffff",
  "fdg167/dg28/d5f5g21/df5g50/dg17/dg11/dg383/"]

/-- Packed bitset 37 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask37 : Nat := sunMask% [
  "fffff7fffffffff5f5fefffffefff7eefffdg27/7fffefffffff7fdg13/ef6g11/dg112/cg17/effffffff",
  "fdfffffdfddg23/effcffffffffdg28/ddfff7f7g26/dffffddffdffffffffd5f5g11/7g23/7g14/dfddff",
  "fffff6g19/cfff6ceg29/effffeeffffecfffdfefff7g11/7g13/7f7g44/e7f7g11/7ffffffffeg29/eg19",
  "/dff7g48/dg12/7g11/7g13/dg219/eg16/dg11/dg36/dg11/7g22/eg78/eg84/ecg16/dg44/eg24/eg25/",
  "eefffffefffffffdffffffefefffeffffeg17/cg18/dg16/7dg11/dffdfffffeg14/eg10/7effffeg12/ef",
  "fefeg12/dffdf5fffffff7ffffeefff5ffddffffffffccfcfffffffffeffffddg10/eg23/cfdcfefff7fff",
  "fffffdfffffddfffffdg13/dg26/ddg19/7fffff7g19/eg65/eg17/eg17/eg14/cffffceffffcfffffeg35",
  "/cg23/eg12/cg114/7f7g23/7g21/4g23/5g83/6ffffefffffffffeffffffffeffffeffffff7fffffeg16/",
  "eg11/d5g22/ddg16/eg18/5g17/7g11/eg111/ee7g10/efffffeffefefffeg19/eeg16/efffefffffffeeg",
  "10/6f7f6ffffffeffffe"]

/-- Packed bitset 38 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask38 : Nat := sunMask% [
  "ffabffffffffbf91fffccdfffc8bffeeffffeecfffaf85fffe89ffffeffffdf7ffbc9ffffdffffbfffffff",
  "f7fffed7ffeeb5ffffddg140/efffffeffdffeffffffdfdg14/eg29/efffffeffdfff7b7g10/bg20/dbffd",
  "ffb5bffff5f5ffbffffff5f7g22/b7fffffffff7f7ffffddfffffff6g11/cfffffff49fffeefffde6dffff",
  "ffff7g13/4ffffaebfffecfffdf6fff7fffffff7fff5e4ffffefdffcf7a3ffffffffbfbbg19/eg13/7e7ff",
  "fffffff7f7fffffff7efbbg11/bfffffffff7bfffeffffeg42/bfddffffdfffbg18/7fffff7fff7fffffff",
  "7ffffbffffffffdfffffff7ffffffaffffdfefffdfcffffeefffdefffffaefff7feffffbg17/edfffdaeff",
  "f7g11/5fcfffffffffdg111/bffffffffbf81ffbfc9g20/acf9ffffebfffffffff7f7ffac9fffefe5ffb7f",
  "fffefb3fffffffff6b5ffefcdffffbbg27/efffebffbffffbffefcag10/cfffffdfffdfcabfdfeefffffbf",
  "fffffffcffffffefeffeg21/9ffffcbg11/3ffffefffffc9ffffeg11/dffffff1g11/bg25/6g12/bffbfff",
  "fffffeg11/bfebf6ffffffbfebg13/5efefffafefffeffffefffff6eg10/cfffff6g12/bdf9g13/4b7f9ff",
  "fffffff5f9fffffbfffdffffaffff6e7fffff7fff7effffeffffffefffffeffffeg19/cddfcffbfffeefff",
  "4e6ddfff69df6feg11/4ffffad9ff6efbfffag17/afbdffefdffefffff7g12/bfffffffbfffffffffbg31/",
  "bg18/7ffffb7ffbfbg12/3g10/d3fffffdffffd3g10/dg11/d1fffffbg19/dfffffffffbffffdbfdg13/eg",
  "12/8ffffccffffcfffffeg11/d9g22/cffffffaffffeg11/edfffffbfffffcg17/cdfcfffffffeffffefff",
  "fefefdffeeeffefcefffffeffffcfffffeg10/eeg11/efffeecfdffffcdfefff7f7g15/dfdfff7fffffff5",
  "fffffffff7f7fff5g31/7g36/bg12/6e7fffffffff6f7fffffffffce7ffbfebfffef7ffacfff4feeffdf6e",
  "ffffff7fef7fff4a4g11/6eg11/c5fffefffff6e7fffefffffeddfff6f7fffcffffffeffffefffffdfffff",
  "5f5fffeeffffff7fff7f7fff5f7fffffffff6eg11/99fefcc9feg11/6fffffff685f6ff8g16/cbffef6f5f",
  "ffffff7fffbfffffffffcbfffffeffffea3ffffffffaf89fcffcffcfc83ffffffffefe7fffffffffc8dfff",
  "ffffff6f7ffacbffcfffffdaeeg10/6b3fee6fdffeffdfc"]

/-- Packed bitset 39 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask39 : Nat := sunMask% [
  "ffeg17/eg15/efefffeff7g10/eg30/7fffff7g158/eg29/eg44/7g47/7g11/7g23/7g37/eg12/efffffeg",
  "29/efffffeg70/eg36/eg401/eg20/7ffffffffeff7ffffffffeff7g55/eg71/eg39/7g10/eg24/7g37/6g",
  "24/eg16/6ffffffffeg23/efffeffffeg23/6g29/6g30/efffffeg34/eg201/7g17/7g11/7g35/7g275/7f",
  "7g29/7fffffffff7f7fff7g106/eg15/effffeffffffffeffffffffeg20/eg12/7g29/7g10/eg18/7g17/7",
  "g124/e7ffffffffeffffeffeffeg12/efe7g10/eg20/effffffffeg26/e"]

/-- Packed bitset 40 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask40 : Nat := sunMask% [
  "ffag17/eg21/bfafffffafffffeg41/bg153/eg107/bfffffbfbfffffffffbg31/bg57/eg29/efffffeg23",
  "/eg13/eg69/efbg23/bg51/bg70/7ffffffeg29/effff7g210/afffffffeg21/eg11/efbg11/bg53/bffff",
  "fbg23/afffffefffffbg65/efffffeg62/7g48/bfeg15/efefffffefffeg11/eg29/bg16/7bg29/efffffe",
  "g509/efefffffefffffeg39/eg16/7g29/7g11/7g126/eg13/eg15/ag13/eg53/eg23/eg74/7g62/afffff",
  "ffffefffffffeg15/eg13/ag15/eg13/eg11/bfffeg11/"]

/-- Packed bitset 41 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask41 : Nat := sunMask% [
  "g15/5fffefffffefffffefffffeg25/7fffeg25/7g11/dg146/effdg26/eg38/dfff7f7g31/dfffdfffdff",
  "fff5f5g11/7g23/7g16/ddg27/cdfffeeffffeedg22/effffeeffffecfffdfeg15/7g13/7e7g59/7ffffff",
  "ffeg29/eg49/ddffffdg28/7g11/7g13/dfffffff7g11/dfffffffdg51/dfffff7g11/7g11/dg128/eg22/",
  "cffffffeg16/dffffeg11/eg17/eg66/eg11/eg30/eg29/dg17/efffffcdg16/dg44/6g24/eg13/effefff",
  "fffffeg14/dffffffffefffeffffeg17/cg35/7fffdg11/dg14/efffffeg10/7effffeg12/effffeg31/ef",
  "ff5f6ddfffedffeg13/efffffdg36/dffefffff7g81/7fffff7g17/7g10/d7g10/dg11/dg11/d5g57/eg12",
  "/cffffceg10/eg11/ddg22/cg11/eg24/cg114/7f7g17/dg11/5g15/5g31/7g63/7g10/e7g14/effffcfff",
  "ffdffeffffff7fefffff6g13/6eg11/c5fffefffff6effffefffffeddfffefffffdffffffeffffefffffdf",
  "ffffdf5fffeeffffff7fff7f7g123/ee7g10/cffdffeffcfccfffffffffefe7fffffffffceg10/efffffef",
  "ffefffffdfeeg10/6f7feffffffefffff"]

/-- Packed bitset 42 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask42 : Nat := sunMask% [
  "g20/cg23/efffffcg17/dg177/efffffeg205/dfffefffffeg29/efffffeg37/eg47/eg21/eg79/dfffffd",
  "g323/eg15/efffffeg11/eg73/eg53/eg47/efffffcg17/dg69/eg25/eg23/efffeg89/efffffeg11/eg26",
  "5/dg23/dg431/eg15/eg13/eg29/eg23/eg29/eg23/eg137/efffffffffefffffffefffffefffffffffeg1",
  "3/eg29/eg27/"]

/-- Packed bitset 43 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask43 : Nat := sunMask% [
  "ffffff5df5575ff555fffffffff5ff55f555ddfddfffffff75f75dfffffffff555ddfdfd57f55dd5fdd55f",
  "f57fffffffdff5d57ff77f77f77f5d7555575555dfdddd7f77ff55f755dffdfdffffff75777df555755f75",
  "57ddddfd57f55d5555dd5f5555ffffffdfdddd7ff77777f7775d5575555f55ffdddd5f75ff555555ddfddd",
  "ffffff75f75d5555555f55fddddffd5ff55df5d5f5g12/55f5d5ffffff77f7775d5555555dd5dfdddddf75",
  "fffddddddfdfddffffff75ffdd5555555f55d5ddffff77f77f5d55d5df5555ffffff555dd57f77777ff777",
  "5d5755ffffffdfdfdd7f7g21/75775d5d5fd5ff7777dfdffd57f75d5d77d5g12/5557d5ff7ff777f777df7",
  "d75557575dffdfdg24/75777d5575755f75f5fdfdff57f5fd5575f5dffffdffffff5575f77f777f77ffff7",
  "f7f7f777f7fffffff7fffff777f7g13/7f7f7f77ffff7f7f7fffffff77ff7f777g15/777fff7f7f7ffff77",
  "7fd5555fdf555ffddddfffffffd55f5g13/d775dffffffff5555fdfdfdfff55dfdffdfff5555ffffffff75",
  "d5ffffff77f7f75df5f555f5f5dffffd5ff5fff5f5f5ddfdfdfffffff5f7fd55f5f57ffff7ffffff57f5fd",
  "55f5f5fff5f5ffffff55f5ff7ff7fff7f7777f7f77777777ffffffdffddf555d55g12/757f5d55d5555f55",
  "55fdddffffffff7f77f75f5555ffffff5555d5fff77777f7775f557d575575dffdfdffffff5f5dg14/7777",
  "7d575f75dfddfddfddfddffdfd5f55ff7f557dffffff5755f57f77f777f777dffddf577755fffddd5f75df",
  "577555dffdddfffffff777dd577555ffffffdffdfddff55ddffddf5f7555ffffff5775d5ffffff77f7775d",
  "5f555555f5dfddddffffff5ff5fdddddddffffff757fdd55d555ff7777ffffff57ff5d77f7f75f5555ffff",
  "ff5555d57f7f7777f7f7fdfff555f5f5dffdfd5fffff55f5f5ddfffdffffff75f7fd77f7f75ff7f5ffffff",
  "77f7ff55f5ffdff5f5fffffff5f5f57ff7f77ff77f7f77f7777777g12/777777g14/77ff7777777f7777ff",
  "ffff77f77f7777f77f7777ffffff77f7f77f7777f7f7ff7f77ff55f5f7dfddfd5f7dff7777f7ddddfdffff",
  "fff577fd5555f55f75f5ffffff57f5fd55d5f5g12/ddddffff77f7ffffffdfdfdddfdfddffffffdfffdfdf",
  "ffdddfdfdg11/dddfdfdddfdfdddfdffdffffdddfdfdddfdffdffffffffdfddffffff77f7775f7555557f5",
  "5dffdfd5ff5dff57555fdffddg12/7577555f755fddfdfdffffff7575d5dffdddffffff5575d57f7777f7f",
  "777fd5555ffffffffddddfff7dffdfdddfdddfdfffffff7777ff55755ff5d55fdddfdfffffff555d5g13/5",
  "55d5ff777ffffffffd5555d5f55ddfdddf7f77ff77f777g13/5775d555557ff55f5ddddfd5ff55df555d55",
  "f5557ffffff5555d57f7f77ffffff5d755d7ff7ffffffff5ff5df5d555dddddddffffff7d775f5d557d5f5",
  "55ddddffdfff55d5d55dd5f5f5dg12/7f777f7ff7f75f75f55f55f5ffddfddffdff5f5ff5dfddfdffffff7",
  "f77fd5f5ff55ff5f5dfddfd5ff5fd5ffdf55f5ff5ffffff5f55f57f77f777f7775df7f555ff55fffffffff",
  "ddf7ff777ddfdddffffff75f75d55fd55ffffffddfdfd57f55d55f7d55ff555g12/7ff777g108/"]

/-- Packed bitset 44 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask44 : Nat := sunMask% [
  "g12/dffff5fffffffff7ff7dfff5ddg10/7ff7g13/ddffffdd7f7fddffffd7ff7g14/7ff7g113/7ffdd55g",
  "10/dfffff7dffdd5dffdg12/7f7ffffffffdfddffffffffdff5g32/7ff7ff5d55ffff5g11/75fffdfdffdf",
  "dg10/7fffff555ffdf5fffddffff77ffff5f55ffdff5g14/7f77ff7ffff7fdf7f5ffffffdffffd7g23/7ff",
  "7ffddg10/dg11/5g28/7fffff7dffff7f5ffffdffdg26/77f7ffddfdff7ff5fffdffff57f5ffdffdg20/7f",
  "f7ffffffff7fffff777fffffffff7fffff7f7g15/7f7fffffffff7f7g15/777g21/7f7g111/7ff7f77ff5f",
  "57ffffdfffffdfffffffdfdf5g13/7f7fff5f5ff7g11/77f5fd77f5f5fff5f5g12/7ff7fffffff7ffffff7",
  "77ff7fffffffffdff7ffdf7g12/777fffffd5ff7f55ffffddffffffff7ff7f77ff7f7g15/7f77g11/7f5g1",
  "5/5f5dg14/7f77ffdf5fffdfddffdffdffdffdff5ff5ff7g23/7ffff7g11/7ffffff7ff7ff7ffff7g48/7f",
  "f7g26/dffff5df5ffdg12/dffffddfdg11/7fffdfffffff7g20/7dffff5g18/7ff7f7fdfffdddfffffffdf",
  "dffffff5dfdfdddg22/5ff7ffffffff7ff7fffff5fffff5f7g12/7ff7f77g11/777ff7g14/7ff7g20/77g1",
  "5/7f7ffff77f7fff7f7g12/7f77f7fff7ffff77ff5dfff7dfddffff7dffffffffddg16/ddd5ff5f75fdfff",
  "fff77f5fd5fd5f5g30/dfdffddffffdg12/dfffffffdg15/dfdfffdfdffddfdffdfffffdffdfffdffffdg2",
  "9/df7fffffffdfffff7fffdfdfdg27/7fffdfdfdfffffff7f7fdfffdfdg26/5ff5g23/dffdg17/7g11/dff",
  "dffffffff5ff5g20/7g10/d5dg39/777g10/ddfdfffffffff5ffffddfd5ff5f7g12/7f7g12/dg20/dfddff",
  "dfdg15/dfdfffdffdffffdffffffdffffffffdg137/5df7f755fff7fffffffffdff7ffff7fdg17/5fdg15/",
  "7f7ff57f7ffdff5f7g12/7ff7f7g108/"]

/-- Packed bitset 45 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask45 : Nat := sunMask% [
  "g12/dffff5fffffffff7fffdfffdg35/dfff7fffffffd7ff7g17/7g113/7ffff7g11/dffffffdffff7g16/",
  "7f7ffffffffdfddg11/7g38/7g20/dfffdfdg15/7fffffdf5ffdffffffdg10/5ffffffff5g20/7ffff7g42",
  "/7ff7g26/7g28/7g48/77f7ffddfdff7ff7fffdffff5ff7ffdg26/7g15/7g18/7g17/7g28/77g135/7ff7f",
  "7ffffff7g20/df7g13/7f7ffffffff7g11/7ff7fff7fffffff5f7g15/7fffffff7g11/7fffffffffdfffff",
  "df7g13/7fffffffdfffffdg19/7g23/7g14/dg15/dfdg23/dg21/dg29/7g26/7g94/dg35/7g32/7fffff7g",
  "18/7g11/ddg16/7dfdfdg39/7g11/7f7g15/7g230/dffffdg12/dg23/dfdfffdfdfffffdffdg12/dffffdg",
  "31/7g13/7fffdfdfdg27/7fffdfffdfffffff7fffffffdfdg26/7g47/7g26/dg20/7g11/7g40/777g23/7f",
  "ffffffdfff5f7g14/7g35/ddg20/dfdfffdfffffffdg159/ddg13/dfffffff7g19/dfdg17/7ffd7ffffdff",
  "df7g15/7f7g108/"]

/-- Packed bitset 46 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask46 : Nat := sunMask% [
  "g12/dffff5fffffffff7fffdfffdddg28/dffffdfff7fffffffd7ff7g14/7ff7g118/7g11/dffffffdffdd",
  "fdffdg14/7g20/dff7g32/7ff7ff7g24/dfdffdg20/5ffffffffddg10/5ffdfffff5g14/7ff7ff7ffff7g1",
  "2/dfffff7g23/7ff7ffdg11/dg11/5g28/7g13/5g34/7ff7ffffffff7ff7fffdffff5ff7ffdffdg20/7ff7",
  "ffffffff7fffff777g15/7g17/7f7g27/777g21/7g146/dg47/dfffffdg25/7ffffff77fff7fffffffffdf",
  "f7ffdf7g24/7ff7fffffdffffffff7ffff7g21/7f7g14/dg15/dffdg20/dg11/dffdffffffffdg29/7ffff",
  "7g11/7ffffff7ff7fffffff7g86/5g23/dg11/7g11/7g20/7fffff7g18/7g11/ddg16/7ffffdddg22/7g11",
  "/7g14/7f7g12/7ff7ff7g11/777ff7g17/7g44/7ff7g18/7f7ff7fff7ffff7fff5dfff7dfdffffffdfffff",
  "fffddg16/dff5ff7f77g14/5fddf5g36/dg17/dfffffffdg15/dg16/dg12/dffffdg45/7fffdfffdg27/7f",
  "ffdfdfdfffffff7fffffffdfdg26/7g26/dffdg32/dg11/5g20/7g78/7fffffdfd5ff5g14/7f7g36/dffdf",
  "dg15/dg173/ddfff7fffffffffdfffffff7fdg19/dg17/7ffd7ffffdffdf7g15/7f7g108/"]

/-- Packed bitset 47 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask47 : Nat := sunMask% [
  "g17/5g12/7dfff5ddg27/dffffffdg10/d7g17/7g120/dddg10/dffffffdg32/dfddg51/dfdg21/dfdffdg",
  "18/dfdffffffffddg10/5ffffffffdg14/7fffff7ffff7fdfffdg11/dg24/7g29/7g28/7g11/7ffffffdff",
  "dg26/7g11/7g14/dffdffdg20/7g55/7g28/77g23/7g111/7ffff7fffff57ffffdfffffdg11/5g19/dffff",
  "7g11/7ffffff7fff5fffff5g12/7g17/7g17/7ffdg16/7fffffffff7f5dfffffdffffffff7g41/7g17/7g1",
  "7/7f7g33/7g23/7g29/7g53/7g34/7ffdg23/dg15/dfffffff7g20/7fffff7g30/ddfffffffdfdg65/7g30",
  "/7ffff7g65/7g140/dfffdffffdg12/dg23/dfffffdg10/dg12/dffffdg39/dfffffffffdfdfdg31/dfdfd",
  "fffffff7fffdfffdfdg29/dg23/dg44/7g23/7g65/ddfdg21/dg14/7g14/dg23/dffdfdg15/dfffffdg23/",
  "dg138/dfff7ddg13/dff7ffff7fdg17/dfdg21/7ffffdffdg14/7ffff7g108/"]

/-- Packed bitset 48 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask48 : Nat := sunMask% [
  "ffffff5df5ffdffff5fffffffffdfffdfdfdddg10/7g14/7ffdffdfffff7fdddfdfdg18/7ff7ff77f7ffff",
  "ffff575fffdfdfff7f7fffd5f7f7dg11/7f77fff55fff7f77ffddfffd5ff7fd5557fddffffdg12/7ff7f7f",
  "fffff5f55fdffffffffdffddf7dff55f5f5dffdg14/dff7ffffffffddfffd5ff5fdg30/77f7ff5d55fdg14",
  "/7ffffdfdfddg11/7dfffd55f5ffff77g14/5f55fddff7g16/77ff7ff7f75df7fdg12/7g23/7ff7fd5dg10",
  "/dfffff5ff7fd5dfff5g24/77fff7dffffdf5fff5dffffdg24/7df7fdffffff7ff7ffffffff5ff5fdfffff",
  "fdffffdg12/7ff7ff7fffff7fffff777g15/77g16/7f7fff77g16/7fffff777g21/7f7g220/7f7ff7f7fff",
  "777g15/55fdg14/7f7fffffffff7f77fffdfdffffffff7ff7fffff7g17/7g14/7g17/7g17/7f7fffff7g21",
  "/7f77ff7g23/7ffff7dffdffdffffdfffffd5f7fff7ff5f5dffdg10/77fd5f75ffffffffdffdfddfffffdf",
  "fdff5g29/7d5ffd755ff5g15/dfffddfffffffff7d7fff75fdffff7fffffffff7g11/7ffffdg17/7g13/7f",
  "ff7dffffd5fffff5ff5f5dg11/7ff7g20/7ff7fff7f5fffff7fdg12/7ff7ff7ff7ffffffff777ff7g12/77",
  "f7f7g39/7fff777f7fff7g16/77f7f7f7ffff77ff55fff7dfdffd5f7dffffffffddfdg14/5555ff7f77g14",
  "/57d5f5g20/77f7ffffffdfdffddfdfffffffffdfffffdfffffffdg14/ddfdfffffffffdffffdfffffddfd",
  "ffddffffdg21/7f7ff77fdff7ff5fffffdfffdfff7f7f7fdg24/77fffdfdfdfffffff575f5g20/77f7g115",
  "/dfdg10/dfffff7g27/5555g14/5ff5fffdddfd5ff7g14/7f7fffffffff7f77ff7g17/5ff7ffdfdg15/df5",
  "7ffff7fffdfdfffffffff7f77ffdg17/7f7g112/7f7f7ffffffd5fff7fffffffffdfffff7f7fdg11/df7ff",
  "d5fdffffffffddfdfffff5ffd5f7ffdff7g17/7f7g108/"]

/-- Packed bitset 49 in the quad geo2r10pos z certificate. -/
noncomputable def certificateQuadGeo2R10PosZMask49 : Nat := sunMask% [
  "g12/dffff5g13/dfffdddg10/7g14/7ffdffffffff7fdfffffdg18/7ff7g116/5f5g11/dfffdffdff5df5f",
  "fdg20/7g14/5ff5g32/7ff7ff5ddg22/dfdffdg11/7ffffffff5g20/5fddfffff7g17/7ff7ffff75dg16/7",
  "g23/7ff7ffdg11/dg11/5dfff5g29/7dffffff5fff5g30/7ff7ffffffff7g11/5ff5fdg24/7ff7ffffffff",
  "7fffff777g15/7g17/7f7g27/777g21/7g227/7fffff77g16/7dfdg26/7ff7fffdfdffffffff7g26/7g110",
  "/7ffff7g18/7g10/7g110/dg11/7ffffffdffff7g75/5ffffddg35/7g29/7g17/777ff7g12/7ffff7g43/7",
  "7ff7g20/7ff7fff7ffff7fff5dfff7dfdfffdffdffffffffddg16/dfd5ff7f77g50/dfdfffdg17/dffffff",
  "fdg15/dfdg20/dffffffdffffdg85/dfffdfffffff7g190/df5g15/5ff5ffffffff5ff7g14/7f7g39/dfdg",
  "15/dfdg171/ddfff7fffffffffdfffff7f7fdg19/dg17/7ffd5ffffdff7g17/7f7g108/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R10PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R10PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R10PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R10PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R10PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R10PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R10PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R10PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R10PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R10PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R10PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R10PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R10PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R10PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R10PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R10PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R10PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R10PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R10PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R10PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R10PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R10PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R10PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R10PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R10PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R10PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R10PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R10PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R10PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R10PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R10PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R10PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R10PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R10PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R10PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R10PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R10PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R10PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R10PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R10PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R10PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R10PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R10PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R10PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo2R10PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo2R10PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo2R10PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo2R10PosZMask47
private noncomputable def m48 : Nat := (sunMask% ["g2592/"])
private noncomputable def m49 : Nat := certificateQuadGeo2R10PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo2R10PosZMask49
private noncomputable def m51 : Nat := (sunMask% ["g2592/"])
private noncomputable def m52 : Nat := (sunMask% ["g2592/"])
private noncomputable def m53 : Nat := (sunMask% ["g2592/"])
private noncomputable def m54 : Nat := (sunMask% ["g2592/"])
private noncomputable def m55 : Nat := (sunMask% ["g2592/"])
private noncomputable def m56 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [31748, 70282, 22236, 63768, 25012, 6834, 60, 22395, 68975, 22488, 33567, 31196, 78310, 44274,
    40422, 17017, 286, 439, 16933, 155311, 34005, 31276, 17236, 95951, 17323, 350, 43432, 31912,
    127334, 76906, 50906, 559, 68019, 40259, 72743, 176245, 50518, 25198, 44363, 173957, 63899,
    50816, 59547, 203137, 34379, 17975, 98157, 189742, 17926, 51404, 175028, 97882, 102157, 59746,
    118277, 108583, 179126, 51301, 124938, 80822, 134114, 50975, 51114, 136259, 128779, 76922,
    50998, 22857, 72927, 69058, 45070, 60197, 7782, 167324, 141816, 173998, 18377, 60272, 45267,
    84450, 65965, 61461, 35278, 38596, 1040, 100158, 119692, 127152, 157436, 19035, 65402, 2820,
    113852, 188829, 92284, 23402, 126958, 9267, 52537, 160089, 176670, 147592, 45531, 32237,
    180283, 25443, 51539, 19091, 189926, 121258, 61478, 45719, 61519, 189979, 198358, 190077,
    254817, 173787, 32249, 2165, 216061, 155794, 137574, 170368, 134337, 198325, 115490, 149371,
    170729, 28964, 69521, 147888, 216916, 120028, 77406, 141358, 47557, 82348, 96733, 113657,
    90988, 53013, 195573, 96352, 169912, 108123, 2532, 90102, 127690, 115747, 54159, 151575,
    11585, 250771, 93023, 175998, 87478, 47629, 47636, 53390, 118348, 127962, 40164, 93428,
    192651, 71682, 85771, 127196, 20473, 20486, 93130, 9356, 46114, 10938, 146537, 90940, 185370,
    46163, 159818, 84939, 174550, 33818, 80044, 53741, 210107, 11177, 142392, 185390, 89997,
    182321, 179539, 69598, 40585, 233224, 164991, 197989, 3411, 169524, 134793, 115618, 142201,
    82046, 221413, 10477, 108565, 185263, 32184, 157380, 11612, 85757, 71659, 145708, 86791,
    79476, 18843, 10755, 157399, 18857, 164896, 127998, 90741, 239898, 185963, 226552, 261258,
    178664, 168511, 175628, 147425, 205751, 185999, 224504, 233393, 103835, 228931, 236008,
    215211, 110649, 181529, 186089, 106583, 239359, 186101, 171468, 239374, 48139, 233441, 194206,
    114021, 5312, 263243, 103911, 42982, 196096, 37009, 143812, 143868, 254346, 257715, 153234,
    158847, 131587, 256233, 176572, 153336, 141167, 248311, 166005, 252085, 259826, 177557,
    155582, 67461, 30487, 254218, 123349, 153369, 14454, 5724, 212903, 117041, 153390, 265681,
    162621, 120266, 220111, 205973, 147220, 206963, 205203, 250683, 133086, 83672, 156192, 105180,
    49663, 33333, 140971, 133324, 186867, 258583, 83758, 239642, 155085, 33386, 58041, 255785,
    246924, 214182, 231165, 111934, 236320, 16280, 95511, 182105, 208564, 16399, 180081, 261019,
    238217, 235495, 16555, 264999, 141071, 192144, 223512, 22055, 162179, 50092, 89543, 239154,
    63724, 89554, 135821, 95760, 38456, 196843, 238317]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [16810, 23958, 167106, 50283, 50324, 114165, 102049, 16829, 22322, 22383, 44115, 39805, 63805,
    40272, 50429, 150453, 135875, 65805, 22421, 167200, 16912, 25172, 167844, 44271, 87392, 68372,
    59294, 100387, 198734, 151112, 64168, 173674, 237576, 7876, 84389, 220832, 180207, 91773,
    59760, 24504, 65929, 34324, 101686, 84435, 207243, 80674, 135891, 44825, 127394, 31886,
    151685, 98232, 59394, 365, 31331, 164029, 120862, 1332, 25592, 31869, 168906, 80784, 141877,
    2888, 102250, 97836, 31461, 108805, 974, 60332, 167264, 227338, 163706, 99546, 53136, 69378,
    172815, 38893, 125056, 86174, 91616, 162318, 190036, 138011, 151930, 92054, 174451, 24657,
    183548, 80891, 164596, 88057, 92385, 29802, 114404, 138147, 192563, 81058, 82270, 66946,
    53814, 127491, 121993, 26233, 66125, 98806, 54023, 92941, 93401, 62022, 142021, 61242, 99522,
    38859, 142038, 19555, 20423, 39275, 26348, 35723, 222493, 131090, 110388, 253727, 171346,
    217808, 42915, 147126, 106179, 126287, 238758, 255245, 85373, 240083, 87301, 222032, 22044,
    252988, 112288, 255908]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [27928, 50309, 22564, 163991, 167129, 68778, 98115, 196870, 100375, 17298, 107653, 22611, 59240,
    26381, 994, 120796, 34410, 31846, 64212, 86416, 101649, 96510, 175610, 69613, 34904, 53280,
    212815, 108370, 123488, 259954, 87324]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [163991, 22564, 72851, 17298, 196870, 245, 50458, 40438, 107653, 22739, 28551, 112954, 31846,
    124836, 50958, 26381, 994, 776, 189792, 45283, 86416, 101649, 175610, 69613, 53922, 195563,
    105991, 34904, 2513, 53294, 212815, 110506, 15661, 259954, 253985, 255347]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [27928, 167129, 68778, 196870, 98115, 17298, 100375, 124836, 107653, 76996, 59240, 50958, 95888,
    60059, 17918, 34410, 31846, 86416, 96510, 175610, 208862, 69613, 54526, 121043, 53280, 3586,
    212815, 103963, 15661]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22564, 167129, 98115, 40438, 100375, 124836, 107655, 28551, 160020, 31846, 200699, 95888,
    31507, 98142, 60077, 59599, 17918, 52446, 64448, 86416, 220551, 101649, 115504, 96510, 208862,
    69613, 195563, 105991, 34904, 54526, 53280, 3586, 12079, 212815, 103963, 67393, 15661, 95140,
    259954, 253985]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23958, 50283, 50324, 114173, 16829, 22322, 44115, 39805, 95806, 22564, 50429, 44238, 167200,
    124836, 80674, 17060, 383, 50458, 78607, 16912, 141695, 167734, 24040, 72851, 167844, 91556,
    77930, 44271, 59294, 154589, 40438, 220832, 331, 17266, 107655, 19574, 98142, 198734, 28760,
    22739, 120862, 38892, 24536, 180203, 34512, 84389, 151818, 59760, 138011, 97826, 101948,
    200699, 25886, 1332, 184671, 136746, 2096, 65929, 163706, 98232, 24657, 164596, 225642,
    121408, 220551, 164029, 24504, 42372, 160020, 65329, 65044, 167753, 29593, 137806, 227332,
    52446, 141877, 1957, 190036, 138383, 183548, 200929, 92649, 3076, 146981, 130048, 69378,
    70625, 974, 33692, 175267, 91616, 178399, 151930, 51572, 87721, 96443, 52555, 101649, 77254,
    92385, 29802, 66832, 130178, 78109, 147759, 170676, 114513, 102825, 33828, 69575, 52769,
    187841, 187445, 99598, 41485, 79026, 109300, 127491, 149426, 90021, 195563, 61787, 105991,
    98806, 54023, 173163, 85074, 164886, 142243, 212427, 30238, 62022, 134637, 147839, 107391,
    12079, 19555, 39243, 20423, 77437, 43860, 194279, 39275, 46377, 131090, 253727, 171346,
    110506, 47874, 55826, 181477, 201031, 262772, 190990, 211388, 119273, 191002, 198388, 186212,
    196041, 147126, 223011, 224081, 257748, 199395, 204712, 113090, 261185, 126287, 79414, 221078,
    62750, 67487, 161368, 15661, 95140, 177945, 85373, 232653, 263613, 148940, 182900, 105746,
    259954, 253985, 133952, 265767]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [167106, 102063, 33943, 70668, 163999, 33522, 17298, 135875, 44534, 25172, 34170, 100387,
    150453, 108799, 237576, 151112, 68372, 60332, 34324, 63805, 146653, 87392, 38570, 51410,
    91773, 44825, 86174, 112954, 127394, 203963, 189792, 84435, 453, 365, 31461, 108805, 172815,
    1320, 50886, 31886, 101686, 2888, 92054, 80891, 138147, 136112, 137937, 38859, 26348, 110388,
    247136, 258102, 56264, 95119, 264663, 22044, 252980, 255347]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [16810, 43, 50306, 197473, 33522, 163999, 135875, 50369, 17502, 245, 257, 101956, 59350, 72715,
    96106, 63805, 76995, 159744, 162256, 189800, 38570, 172815, 108782, 97550, 25602, 1320, 41347,
    34324, 101686, 84435, 2888, 66096, 10897, 179464, 138147, 84998, 163422, 130215, 81103, 26348,
    141140, 110388, 195104, 56264, 191230, 123488, 145033, 39634]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [16810, 102049, 40272, 257, 135875, 65805, 7351, 100387, 150453, 237576, 151112, 135891, 7872,
    163972, 68372, 60322, 34324, 63805, 59599, 59350, 87392, 8260, 31507, 127394, 31886, 84435,
    207243, 109068, 80891, 121431, 31461, 108805, 95888, 172815, 91850, 86174, 101686, 2888,
    92002, 92054, 19860, 115504, 179464, 81058, 54526, 38859, 26348, 110388, 42915, 67393, 100633,
    95119, 264663, 222032, 22044, 252980]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [16810, 50306, 22685, 163972, 257, 65805, 101956, 22498, 59350, 76995, 127394, 96106, 162256,
    183204, 38570, 95888, 61288, 97550, 41347, 25602, 207243, 121431, 78555, 31461, 1320, 84435,
    175865, 184949, 51879, 115504, 138147, 81058, 163422, 101246, 194112, 100871, 122121, 23592,
    81103, 26348, 211366, 195104, 56264, 100633, 191230, 111890, 148959, 21979, 98105]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [16810, 50283, 16819, 44115, 68778, 163972, 63805, 167129, 65805, 150453, 50429, 42003, 44377,
    124836, 135891, 22421, 87392, 80674, 481, 68372, 97836, 59294, 100375, 44271, 59394, 78582,
    50937, 68343, 151112, 40272, 31331, 127394, 22697, 31507, 45112, 198734, 237576, 22498, 84389,
    95888, 65929, 38893, 28701, 167264, 174248, 8209, 68061, 64168, 59760, 120844, 164029, 17571,
    60059, 180207, 31886, 17918, 31846, 134495, 200699, 8260, 80749, 91659, 91850, 44832, 60322,
    7855, 146791, 80784, 102250, 213144, 108805, 25886, 98142, 125056, 34324, 60077, 29593,
    219125, 70862, 206436, 115185, 2888, 113900, 80891, 164596, 23409, 19960, 208862, 105991,
    122018, 203167, 127709, 67074, 19555, 20423, 60179, 86179, 42372, 120755, 97548, 92002, 60909,
    84482, 51879, 115504, 96510, 29802, 19984, 138589, 82270, 168051, 24685, 33854, 96773, 109357,
    167386, 11306, 182444, 125715, 225455, 92941, 10429, 54526, 142243, 53136, 60583, 18744,
    35653, 30238, 53280, 38859, 3586, 10780, 125395, 2633, 88312, 212150, 131094, 253727, 165623,
    236201, 13958, 42919, 196041, 103963, 67393, 56230, 247891, 211497, 222981, 147126, 110888,
    208950, 211618, 203271, 62750, 67487, 246649, 123473, 222370, 246024, 222225, 15657, 95140,
    177945, 85373, 37891, 253618, 235408, 148959, 27814, 258838, 172503, 124484, 209126, 40385,
    89581, 112302]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [167106, 102049, 23958, 22322, 50324, 44142, 22383, 98115, 114165, 135875, 100387, 16912, 91773,
    167200, 220832, 31869, 84435, 43927, 173674, 59240, 44825, 59839, 151685, 34410, 146712,
    81532, 76996, 172815, 1332, 25592, 8154, 163706, 98232, 151930, 64448, 24657, 138147, 146573,
    127491, 121043, 222493, 171346, 106179, 255245]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [102049, 22322, 50324, 39805, 22383, 24504, 135875, 107655, 100387, 40438, 167200, 16912, 1332,
    180175, 84435, 33635, 31869, 59599, 167844, 220832, 151685, 225642, 974, 172815, 163706,
    98232, 64448, 24657, 183548, 19860, 220551, 233931, 41485, 109300, 146573, 127491, 98806,
    62022, 143525, 106179, 191233, 255245, 256314, 182135, 265767]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [102049, 44142, 22267, 22383, 98115, 65783, 43927, 173674, 59179, 16912, 135875, 149852, 119831,
    72844, 31869, 33635, 91773, 25172, 7974, 59839, 119819, 180175, 8154, 138310, 146712, 96935,
    25592, 84435, 61422, 24657, 86624, 233931, 99596, 145674, 26848, 54195, 3615, 44052, 170716,
    143525, 256623, 14099, 56271, 201837, 141183]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [102049, 22267, 167734, 43927, 24504, 40438, 59179, 135875, 25172, 149852, 124876, 189680,
    33635, 192260, 59839, 180175, 8154, 84435, 146712, 125328, 225642, 86624, 59350, 1092, 60307,
    179957, 61422, 98232, 151930, 19860, 220551, 233931, 154696, 99596, 146573, 127491, 26848,
    113232, 39223, 170716, 143525, 234806, 246620, 201837, 191233, 62753, 63497, 214035, 256314,
    255639, 141183]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [16810, 50283, 50306, 22322, 44115, 163972, 65805, 124876, 42003, 257, 167734, 78555, 16912,
    59350, 97826, 87392, 124836, 150453, 40438, 44271, 59599, 167844, 127394, 22498, 24504,
    207243, 17697, 101948, 120844, 1085, 65929, 180175, 174248, 201849, 200722, 31461, 31507,
    17571, 96224, 184671, 168906, 95888, 167257, 45142, 98142, 91678, 134669, 70783, 121431,
    200699, 19574, 8268, 80749, 81454, 98232, 92002, 176705, 169555, 174451, 146714, 19860, 51879,
    115504, 19960, 105991, 3962, 53136, 127949, 20423, 46363, 25886, 42372, 60266, 1354, 33692,
    29593, 190032, 61422, 60909, 151930, 52473, 183548, 151996, 136313, 26053, 220551, 101649,
    134719, 138589, 164720, 81058, 146981, 33854, 9483, 146573, 127491, 149426, 195563, 225455,
    224395, 113232, 127709, 18744, 39223, 70461, 30238, 54195, 119030, 38859, 12079, 23592,
    108190, 92496, 128645, 2599, 74137, 61262, 77437, 43860, 35217, 126935, 87496, 212150, 253727,
    236432, 47874, 107977, 234134, 246219, 67364, 216136, 103963, 67393, 225252, 147126, 263826,
    94009, 153265, 100633, 246649, 191233, 191254, 114936, 255225, 15661, 95140, 133112, 101529,
    148942, 235412, 148959, 221200, 159372, 27814, 264881, 21979, 76505, 58755, 231054, 133952,
    89581, 95782, 175545, 238712]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39805, 50324, 16829, 167129, 44238, 50429, 80674, 167200, 107655, 22421, 24042, 91556, 220832,
    78582, 151112, 84435, 127129, 40272, 17266, 33635, 28551, 72851, 7872, 59294, 38893, 198734,
    68343, 237576, 1332, 59760, 164029, 974, 45112, 120862, 97548, 25716, 31886, 167264, 17918,
    8209, 151818, 163706, 2888, 80891, 164596, 92385, 19555, 108805, 24536, 91850, 160020, 60322,
    34324, 84389, 70862, 115185, 24657, 149866, 225642, 121408, 88057, 233931, 109300, 109357,
    11306, 142243, 60583, 67074, 213069, 69378, 196041, 247891, 223011, 203271, 62750, 67487,
    177945, 85373, 240083, 258838, 172503, 253985, 265767]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23958, 50324, 39805, 16829, 95806, 22564, 22685, 50429, 105813, 167200, 44238, 33590, 220832,
    17060, 24042, 78582, 107655, 72851, 91556, 101956, 50458, 17266, 59294, 38892, 198734, 162256,
    974, 1092, 120862, 24536, 1320, 97550, 160020, 60307, 233186, 96106, 163706, 127811, 164596,
    22739, 76995, 73133, 175865, 151818, 70862, 247741, 213233, 225640, 121408, 192556, 99598,
    3804, 109357, 35516, 194112, 173163, 142243, 31082, 19555, 81103, 69378, 211366, 195104,
    196041, 223011, 143883, 221078, 203271, 62750, 105623, 98105, 141169]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [22267, 167129, 101920, 22685, 80674, 127129, 33590, 22421, 151112, 25172, 149852, 40272, 78582,
    101956, 189680, 17266, 28551, 44377, 33635, 59294, 192260, 17778, 50937, 120500, 7855, 134495,
    213144, 22697, 45112, 28620, 44897, 91659, 91850, 60322, 127811, 193651, 80891, 46062, 73375,
    86624, 1092, 60059, 24536, 81484, 97548, 59839, 60307, 31886, 78908, 167264, 42577, 84482,
    149866, 179459, 82270, 92797, 24685, 109357, 167386, 29882, 26848, 142243, 62022, 67074,
    10780, 217048, 130148, 69378, 216855, 88312, 153129, 247891, 143883, 203262, 203271, 62750,
    67487, 216797, 56600, 57696, 258500, 258838, 172503, 255639, 124484, 141183]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [23958, 22267, 39805, 16829, 100705, 167129, 22685, 105813, 17002, 127129, 149852, 24042, 22421,
    40272, 33590, 91556, 78582, 101956, 189680, 17266, 107655, 120500, 22697, 38892, 91653, 91850,
    162256, 78782, 8438, 974, 1092, 44897, 7855, 73133, 80764, 127811, 86624, 81103, 160020,
    60307, 25716, 167264, 175865, 40556, 69431, 142093, 247741, 42577, 32213, 213233, 121408,
    96543, 92797, 169010, 194116, 125744, 136356, 18799, 3604, 11722, 39260, 130148, 175780,
    222981, 223011, 143883, 221078, 57696, 258500, 87230, 255639, 141169]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [16810, 16829, 23958, 197473, 22322, 50306, 6879, 63780, 76853, 16912, 257, 155311, 71003,
    28441, 163972, 44271, 167734, 127334, 76900, 184564, 95951, 50520, 72668, 22420, 105813,
    59350, 17137, 78310, 17060, 70953, 72851, 120608, 91556, 182998, 34153, 120590, 100750, 22963,
    7395, 17519, 136275, 7565, 120548, 188777, 101956, 25420, 147513, 159758, 31826, 69011, 24324,
    50996, 98142, 76995, 60197, 19574, 45142, 70733, 45168, 25716, 244916, 97550, 41347, 194025,
    209170, 119799, 162256, 233186, 68129, 175865, 208779, 31989, 25443, 65044, 120804, 196902,
    51175, 125030, 18298, 60748, 974, 160022, 180203, 184671, 29551, 167753, 120697, 119196,
    50949, 34538, 40309, 44976, 119844, 42374, 64119, 120862, 31531, 25886, 65929, 136259, 38892,
    100158, 189742, 71388, 243704, 206276, 218364, 227422, 200722, 172887, 183259, 45819, 8849,
    19156, 156761, 51797, 73206, 18438, 117724, 66674, 38754, 87680, 115301, 120930, 9676, 125219,
    1917, 134463, 43644, 45631, 129827, 77206, 52446, 66722, 61422, 100987, 225214, 140411,
    151930, 156799, 106650, 225138, 145536, 99471, 151946, 105931, 219142, 174644, 219163, 19742,
    92196, 146537, 138147, 78065, 46163, 74266, 106461, 125790, 100871, 203167, 26910, 31082,
    11612, 212427, 203168, 113068, 117711, 85855, 29925, 164399, 127740, 167361, 51507, 79913,
    45648, 19035, 190032, 222664, 180937, 19179, 61009, 46589, 45929, 40046, 128941, 176662,
    149252, 92300, 8639, 170368, 129539, 156623, 220551, 178419, 170729, 10938, 60561, 73597,
    192403, 30045, 87818, 113224, 102752, 109133, 84998, 170588, 100506, 31737, 81976, 127883,
    99065, 11449, 82439, 82053, 11994, 53144, 18799, 85757, 127922, 47636, 118344, 108172, 81103,
    128645, 74137, 18843, 53425, 29031, 73732, 82604, 18857, 65607, 185410, 35278, 51749, 248390,
    201338, 169490, 70783, 213233, 151532, 19860, 225640, 130178, 140489, 224430, 117883, 20242,
    185390, 40585, 162367, 157350, 66210, 107803, 158569, 127910, 145690, 105991, 11362, 169020,
    183351, 90063, 106092, 169912, 85074, 113920, 142226, 96896, 147818, 122067, 136356, 99704,
    122121, 82067, 69245, 102001, 12079, 79079, 54305, 185072, 176753, 112439, 46377, 216855,
    87496, 66668, 194480, 169476, 188829, 174451, 102251, 29656, 183548, 51572, 136313, 155794,
    137570, 147590, 89785, 121408, 129904, 9356, 253381, 121963, 2451, 109320, 90021, 53036,
    24711, 42747, 67026, 194112, 184322, 147839, 10610, 10665, 10703, 43860, 169118, 117965,
    193743, 241549, 134941, 62174, 74517, 243209, 54760, 130460, 88495, 12606, 39371, 221507,
    130670, 263659, 213456, 253033, 4465, 229519, 36123, 82971, 85282, 259728, 147064, 243450,
    181220, 169596, 258219, 210204, 209999, 265303, 68213, 247823, 195833, 193320, 217621, 247850,
    88661, 194889, 77637, 160143, 13047, 13065, 171163, 222751, 241046, 69833, 165424, 241059,
    217653, 261361, 237244, 143034, 202266, 183899, 218416, 261128, 204321, 145872, 157799,
    195861, 103685, 138985, 222436, 254535, 4992, 139050, 246584, 211366, 13704, 152880, 155736,
    245297, 236432, 171346, 219639, 139182, 195104, 110506, 47874, 247861, 20981, 165700, 165725,
    257895, 48103, 21024, 42894, 263677, 175780, 160954, 180376, 235345, 197132, 116740, 157193,
    158091, 56264, 137593, 237836, 237145, 147126, 158813, 257156, 241654, 237181, 143901, 123019,
    168760, 94009, 247941, 123080, 110973, 153265, 254362, 248621, 75272, 191130, 144017, 14309,
    208976, 14334, 238691, 153336, 186256, 204772, 199454, 141557, 104155, 162559, 30478]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [242499, 254184, 221078, 211621, 14452, 191207, 246651, 94145, 191230, 104192, 153390, 67511,
    148459, 201065, 148470, 244591, 104335, 199463, 136206, 171779, 230705, 148518, 187553,
    139509, 258194, 248002, 104461, 37446, 49033, 211765, 137231, 148731, 211839, 148743, 200754,
    144414, 166326, 212677, 217291, 243024, 195145, 201275, 193970, 70056, 191515, 226883, 181778,
    199686, 94857, 37693, 155131, 201605, 231563, 124030, 75921, 161709, 70117, 250665, 184130,
    238844, 228682, 223267, 104950, 228696, 126540, 200540, 43291, 256507, 128413, 219991, 132875,
    132882, 196431, 129159, 260865, 43780, 191672, 179659, 49303, 132943, 49334, 105076, 95029,
    166522, 49429, 15661, 15693, 147249, 30678, 102047, 218090, 234760, 196513, 161753, 166683,
    174923, 148942, 16118, 111890, 235412, 49896, 231165, 221200, 105478, 198493, 49999, 16245,
    245044, 16529, 105623, 210675, 209122, 76574, 58755, 90578]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [70282, 43, 179074, 16857, 50283, 22236, 44115, 114173, 22395, 28907, 95806, 439, 59329, 63974,
    22446, 68975, 31196, 17266, 135867, 43432, 16903, 25198, 59311, 70625, 17236, 31228, 44190,
    24040, 50458, 245, 17323, 167200, 17502, 100760, 173957, 134197, 51061, 44687, 22564, 97826,
    78607, 167844, 51133, 108583, 107655, 59270, 28556, 51114, 17460, 17395, 44363, 129328,
    115151, 108833, 59252, 44238, 17472, 183204, 189800, 29597, 70319, 22739, 59970, 170053,
    18377, 50816, 25602, 96199, 38596, 38570, 45203, 1320, 98157, 168425, 157436, 138011, 24210,
    77254, 192556, 17713, 50975, 24144, 17591, 33692, 60272, 22857, 198734, 71241, 163706, 2032,
    66096, 216061, 73230, 187926, 101649, 66832, 52669, 92627, 215972, 164966, 3411, 113883,
    173163, 61279, 101948, 200699, 23180, 17975, 17571, 80749, 184583, 45199, 119692, 1258, 40006,
    169047, 162329, 115347, 201323, 100805, 172877, 113852, 98232, 61478, 121344, 200186, 180283,
    200929, 73583, 52613, 77268, 69521, 61634, 92649, 41459, 169519, 3804, 79026, 108986, 179539,
    82373, 35516, 164807, 30125, 109362, 245074, 195065, 195563, 61787, 180131, 225455, 178472,
    54023, 2572, 39243, 40598, 10755, 112591, 195448, 164896, 108080, 69378, 206519, 54641,
    142457, 74460, 152203, 245108, 4616, 119708, 190607, 20620, 228313, 168511, 258673, 175648,
    118089, 21076, 153149, 252012, 211512, 237162, 224602, 43761, 223011, 139400, 80245, 251664,
    62750, 67487, 224808, 117041, 111156, 199778, 154289, 37863, 214182, 145033, 39634]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [30837, 63805, 31276, 39999, 72715, 59327, 22659, 6834, 50369, 383, 50732, 81354, 70943, 69058,
    18956, 170261, 121777, 19781, 46692, 29802, 179464, 96543, 81901, 73946, 98806, 3962, 256627,
    177945, 245101, 105180, 235807]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [30837, 50802, 63805, 31276, 33590, 365, 17440, 39991, 44133, 72715, 59327, 50369, 22659, 383,
    70943, 7769, 193594, 1129, 81354, 28673, 70345, 127765, 164584, 96543, 118542, 110075, 101910,
    97776, 235807]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [30837, 63768, 31276, 33590, 17440, 39999, 70943, 7690, 6834, 42003, 78555, 50732, 383, 68083,
    167324, 1129, 69058, 121777, 160387, 164584, 87721, 118542, 3962, 193098, 254517, 105180]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [30837, 50802, 63805, 33590, 365, 17440, 39991, 59327, 50369, 28673, 78555, 68083, 1129, 924,
    9629, 121777, 127765, 164584, 96543, 82246, 73950, 92866, 97776, 235807, 50006]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [30837, 70282, 41, 16857, 63805, 95806, 28907, 59252, 50369, 135867, 167816, 59329, 16903,
    33590, 44133, 167200, 225590, 24040, 189699, 44190, 403, 245, 22446, 439, 22604, 17440, 39991,
    59327, 168886, 70319, 25630, 170029, 22564, 176245, 41044, 212793, 50802, 156586, 51061,
    164001, 28556, 51133, 40621, 29597, 167785, 70625, 134197, 70345, 365, 28673, 115151, 17236,
    33605, 129328, 137832, 7740, 118291, 65167, 59970, 184583, 193594, 45049, 112341, 119692,
    1320, 128634, 178347, 127765, 71241, 192556, 77347, 17959, 38596, 170053, 41131, 66005, 96041,
    200869, 50975, 23180, 7769, 45199, 1129, 924, 149935, 184646, 188661, 60307, 174432, 137819,
    76916, 183773, 189201, 114336, 125434, 1862, 61365, 87748, 125213, 115347, 121358, 164584,
    200186, 223585, 147607, 188572, 149375, 73583, 54344, 96543, 11010, 82246, 92635, 92649, 3256,
    169519, 3804, 108986, 82373, 127859, 245074, 113883, 92866, 180131, 183576, 64524, 39125,
    122015, 187875, 71324, 185212, 54233, 122165, 29730, 82579, 40598, 10755, 61262, 212937,
    112591, 121693, 44065, 145520, 206519, 74460, 236422, 265533, 55270, 190607, 110075, 150165,
    122754, 253194, 131033, 88811, 85807, 136444, 244290, 88897, 243089, 136696, 141631, 37863,
    228743, 124176, 145033, 203779, 97776, 158300, 39634, 235807, 21823]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [179074, 59311, 22395, 31276, 17460, 22659, 22236, 97826, 72715, 187926, 117535, 18377, 198734,
    50816, 162329, 134650, 34765, 164966, 18671, 173163, 113456, 152203, 162696, 85473, 101910]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [64930, 59311, 17460, 22659, 22815, 184718, 59151, 97826, 223578, 72715, 22236, 68769, 33627,
    22702, 87421, 81468, 90683, 51162, 17860, 187926, 96199, 29917, 44758, 121436, 18671, 46319,
    83363, 209383, 85473]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [179074, 59311, 22395, 17460, 22236, 68769, 97826, 33627, 18377, 59839, 90683, 189680, 65360,
    162329, 190012, 73230, 125328, 69521, 180908, 173163, 152203, 214182, 50006]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [64930, 50691, 22815, 90683, 68769, 22702, 59151, 72715, 33627, 87421, 81468, 189680, 72446,
    50575, 59839, 29917, 51162, 65360, 213254, 214774, 162329, 121436, 119227, 180908, 229036,
    46319, 102964, 165361, 157706, 103622, 165557, 209383, 85473]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [70282, 44115, 100705, 63768, 22395, 59252, 135848, 28907, 70696, 22685, 158475, 68975, 31196,
    22529, 29371, 72410, 33590, 439, 22446, 24042, 78331, 40422, 43432, 17323, 189680, 50691,
    78555, 174433, 17440, 50906, 113730, 78002, 134197, 44687, 176245, 69062, 39991, 145484,
    17502, 80764, 182934, 173957, 167844, 50802, 125080, 40438, 124966, 120670, 78186, 78782,
    7498, 73133, 168906, 25638, 170205, 40556, 97826, 1320, 98157, 51133, 65166, 8438, 80749,
    173998, 17591, 60272, 178347, 17395, 17697, 101948, 200699, 68083, 1092, 17571, 60266, 45199,
    207243, 65382, 25958, 169047, 61404, 8268, 1354, 60307, 33760, 28673, 18956, 134445, 1481,
    121777, 162329, 19056, 24210, 222655, 101649, 115504, 52613, 158934, 40330, 51114, 1129,
    149935, 43496, 183773, 150295, 125434, 9629, 1862, 121131, 81699, 9634, 1903, 71393, 1984,
    247741, 66096, 34846, 180283, 61549, 147888, 115730, 96798, 141964, 172968, 231874, 69617,
    180908, 122325, 137641, 90102, 224379, 138248, 10755, 217049, 195598, 24504, 1085, 167257,
    7188, 68001, 176644, 40006, 141849, 76944, 206430, 221351, 45352, 61478, 227428, 232893,
    189979, 146714, 23402, 126958, 97936, 254817, 32249, 219206, 9370, 78986, 164796, 169519,
    200926, 69598, 53874, 164807, 73981, 127859, 245074, 10302, 134793, 195563, 29882, 61851,
    200128, 178472, 173131, 120122, 192449, 229036, 41320, 127709, 185263, 70461, 112412, 30238,
    256336, 151278, 11643, 175984, 87478, 78121, 11722, 2572, 192651, 157399, 112463, 91028,
    195448, 127196, 206519, 181071, 259172, 243429, 130674, 209827, 182546, 159210, 225809,
    229752, 126017, 190652, 163835, 142987, 160158, 143018, 143067, 118610, 150165, 130984,
    131033, 128669, 255528, 217739, 222824, 195883, 169175, 32779, 168511, 237131, 245312, 158718,
    237805, 234134, 143563, 42932, 14023, 104044, 225252, 223011, 143883, 239969, 178777, 99972,
    75387, 30505, 80283, 212894, 224808, 67499, 162621, 153397, 199778, 136696, 95249, 105180,
    255785, 124176, 214182, 158275, 233896, 149111, 237505, 192113, 182900]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [31748, 39805, 50283, 22236, 25012, 60, 22564, 6834, 65805, 95806, 31228, 42003, 17266, 167200,
    16929, 108583, 86214, 50458, 120527, 28556, 107655, 350, 163706, 59270, 170053, 17975, 24536,
    22857, 50816, 179126, 200713, 2820, 113852, 121431, 31276, 124836, 25198, 22739, 119692,
    29597, 100447, 127811, 2165, 47374, 164720, 92627, 99598, 146981, 109300, 179539, 3411,
    113883, 197782, 35576, 69378, 194206, 126253, 113090, 80245, 265681, 156283]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 16857, 22236, 68769, 127373, 44148, 22301, 16903, 403, 59329, 59311, 17266, 365, 31228,
    212458, 107655, 95806, 50458, 70625, 235523, 22564, 33627, 69394, 31370, 156586, 115151,
    108583, 29597, 59970, 157038, 102139, 70319, 25198, 44363, 924, 45203, 84322, 183204, 189800,
    61443, 174694, 92635, 108986, 71324, 96934, 22739, 41131, 50975, 7782, 184583, 22857, 17472,
    51162, 128623, 65360, 189201, 127765, 100805, 197977, 113848, 73230, 32045, 39927, 164584,
    89839, 52669, 99598, 73950, 109300, 164618, 179539, 82373, 23109, 30125, 3411, 113883, 180131,
    74460, 221475, 21076, 5626, 166070, 50006]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31748, 22236, 44148, 22301, 25012, 127373, 60, 127129, 6834, 22498, 124876, 120500, 17266,
    42003, 17374, 33627, 31228, 16929, 149852, 403, 127394, 65805, 31276, 31507, 108583, 113852,
    17017, 7855, 22911, 127811, 121431, 157382, 17236, 124836, 44363, 107655, 118277, 1040,
    119692, 45070, 69394, 174248, 2095, 184963, 2165, 138326, 32213, 80941, 86624, 182307, 47374,
    164720, 92797, 164618, 179539, 23109, 3411, 125744, 113232, 73655, 254777, 35576, 39223,
    178676, 175648, 166070, 265681, 214033]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [68769, 25012, 87403, 22301, 127373, 23985, 120500, 31228, 403, 188248, 120527, 212458, 193209,
    107655, 163648, 31276, 50458, 25567, 69394, 78572, 149852, 155724, 17002, 42003, 50794,
    151107, 73008, 25630, 59151, 40940, 39865, 17374, 115151, 128623, 189800, 29597, 126837,
    70625, 113298, 102139, 99004, 78763, 77937, 33627, 28566, 50575, 59839, 17533, 120903, 214774,
    100805, 89839, 92635, 53895, 3885, 224167, 71324, 254777, 39221, 96934, 350, 7740, 41131,
    184583, 1205, 72927, 7219, 22857, 51162, 51632, 126896, 129566, 1849, 179045, 127765, 84670,
    1564, 113848, 3685, 28140, 138326, 39014, 39927, 164584, 170395, 140383, 80941, 80001, 170743,
    174702, 226596, 73950, 164618, 90011, 180139, 197782, 43734, 173176, 118805, 145708, 125832,
    23592, 109514, 126977, 234929, 88548, 257310, 122754, 88815, 30315, 222150, 29302, 165660,
    178676, 156834, 246213, 81007, 144162, 166070, 214033, 85462, 50006, 76669]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [42319, 16876, 41968, 16857, 68769, 167128, 28907, 158475, 22301, 163648, 22702, 135848, 135867,
    59248, 168397, 70625, 70586, 64993, 16903, 176245, 31228, 149852, 41044, 120527, 24042, 59329,
    403, 72410, 33590, 365, 22645, 188248, 59151, 87403, 63847, 70319, 189680, 50691, 168365,
    33627, 33605, 157038, 17440, 39991, 197499, 78002, 29567, 90683, 100760, 50802, 156590,
    151107, 96027, 89700, 170205, 78607, 179840, 34200, 102139, 120670, 29597, 40556, 78555,
    212458, 17472, 113298, 8395, 188306, 118758, 17697, 77937, 129319, 18053, 78617, 51162, 18148,
    8194, 50539, 1129, 86474, 50575, 59839, 180161, 17888, 78763, 25630, 7740, 170053, 81468,
    1320, 188661, 60307, 137819, 61279, 60266, 924, 68001, 69394, 28673, 73133, 200699, 108811,
    64257, 17727, 1092, 119692, 1354, 33760, 25906, 129257, 65360, 134445, 237584, 129848, 178404,
    19056, 175570, 45352, 73950, 108986, 233222, 121533, 100854, 41320, 24461, 157382, 17959,
    41131, 8268, 7630, 129328, 120770, 43496, 126896, 118463, 125434, 214774, 127765, 61404,
    197977, 24210, 66096, 52048, 194222, 120947, 32116, 2277, 96154, 117646, 66811, 39927, 164584,
    97936, 201305, 129986, 82246, 92635, 20209, 169519, 182423, 96798, 3885, 146859, 224167,
    66555, 183576, 157081, 173131, 173176, 61967, 52329, 229036, 185212, 99500, 254777, 118805,
    39221, 18780, 112412, 73441, 256340, 138248, 122165, 192651, 39242, 102964, 40330, 1085,
    173998, 22857, 121109, 187919, 183773, 114336, 40624, 1862, 141849, 229709, 162329, 84670,
    71393, 108028, 1984, 61443, 127792, 45702, 79763, 51539, 61491, 45378, 214385, 174002, 113347,
    34663, 138047, 183069, 150536, 200902, 107732, 189963, 64444, 167945, 92284, 213145, 223585,
    34846, 147607, 125328, 89839, 188572, 99547, 219206, 93157, 80001, 19991, 96543, 26145,
    226596, 92649, 212516, 3256, 147943, 217012, 34854, 113427, 96737, 109300, 164618, 53895,
    92802, 112521, 73981, 127859, 170593, 3452, 195555, 61787, 167402, 61798, 195573, 180908,
    29882, 61851, 200128, 137641, 11966, 54053, 85738, 71324, 130101, 127709, 136350, 35584,
    19498, 176480, 65572, 11643, 239717, 87478, 78121, 11722, 163131, 170667, 195598, 11778,
    96934, 91028, 99764, 4113, 20486, 206519, 103174, 165361, 229752, 227592, 110075, 163835,
    207701, 219456, 190695, 247359, 103622, 122754, 209383, 131033, 88811, 103658, 90821, 67297,
    29302, 47768, 32779, 107852, 210323, 101318, 42932, 21076, 14023, 225066, 225128, 211512,
    225252, 237850, 175192, 223011, 143883, 255098, 93969, 123097, 232051, 104098, 65683, 32898,
    144054, 177840, 94497, 144377, 248878, 104652, 15177, 226865, 208289, 196383, 238042, 247425,
    57548, 254089, 212953, 243111, 67755, 261423, 37863, 173547, 37896, 182877, 97776, 182083,
    39634, 161915, 50006, 242175, 206827, 162077, 237505, 76669]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [30837, 70282, 41, 100705, 63805, 44115, 63768, 22395, 225590, 17002, 439, 17323, 95806, 22564,
    59327, 90880, 115151, 22446, 84322, 134197, 22604, 97826, 96041, 145484, 180726, 77347, 50458,
    118291, 65167, 184583, 193594, 51114, 45199, 7188, 149935, 178347, 9629, 69410, 73230, 232893,
    32045, 52537, 61549, 81218, 99598, 82373, 180131, 10755, 255528, 169175, 219619, 214182,
    203779, 158300]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [30837, 41, 59095, 64930, 63805, 107147, 170021, 439, 22604, 33635, 225590, 95806, 44133,
    189699, 229775, 163932, 84322, 134197, 168886, 87421, 238971, 7029, 91513, 193594, 65329,
    28931, 96041, 65846, 72446, 149931, 112341, 175267, 29917, 17744, 42068, 8427, 213254, 200888,
    1481, 138566, 192556, 77347, 64524, 54233, 82579, 10755, 203197, 145520, 157706, 165557]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [70282, 63768, 100705, 44115, 43424, 120500, 178292, 95819, 193209, 127373, 78331, 22685, 40422,
    78572, 25326, 17002, 60272, 145484, 134197, 78782, 65166, 182934, 105858, 126837, 68975,
    25537, 31370, 193055, 22604, 25567, 45199, 76916, 29917, 167844, 40438, 238971, 120903, 1481,
    136602, 138128, 101649, 77347, 236661, 38592, 8438, 1008, 193594, 51114, 17988, 7188, 988,
    184646, 69062, 178347, 7498, 78186, 38742, 9629, 169047, 179045, 129873, 46661, 53580, 61549,
    9370, 170743, 81218, 147888, 221365, 115730, 197782, 165069, 64581, 10755, 12826, 265183,
    160158, 152588, 118610, 255528, 169175, 178676, 234134, 5461, 75253, 188191, 85462, 214182]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 59095, 27, 70274, 170021, 63805, 44115, 100705, 63768, 95806, 225590, 178292, 91513,
    145484, 183711, 44428, 34304, 22604, 96127, 65329, 238971, 193594, 72927, 87421, 69062,
    105858, 120903, 9629, 86362, 200888, 23279, 71160, 129873, 19089, 114593, 203197, 12826,
    211463]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [31748, 70282, 22267, 25012, 6834, 136252, 167129, 33567, 31196, 163972, 127129, 124876, 17120,
    22697, 42003, 149852, 22498, 167834, 146650, 29581, 33985, 212793, 50474, 33635, 59350, 481,
    43432, 22529, 50802, 50937, 158475, 17355, 78572, 203137, 40272, 17438, 140283, 50918, 25172,
    31786, 72723, 25493, 27937, 17374, 98942, 124836, 203963, 34512, 28701, 29593, 96199, 91659,
    91850, 76922, 167264, 174248, 17236, 25886, 45049, 72927, 25704, 51177, 87392, 18184, 8268,
    100158, 23004, 17918, 170161, 107675, 95888, 167257, 31507, 42372, 60266, 24200, 208783,
    50539, 45237, 45142, 59656, 195209, 190032, 45681, 156799, 121258, 176705, 125328, 45601,
    180767, 192260, 44897, 114285, 1354, 98142, 59839, 7855, 60077, 194062, 127811, 98232, 92239,
    2165, 32111, 169476, 77247, 51828, 8925, 129607, 26589, 96161, 86529, 80749, 119692, 96222,
    207380, 212133, 2016, 69431, 125510, 169071, 189926, 42577, 45979, 155412, 118277, 81484,
    50996, 61422, 91976, 73173, 222651, 247741, 86332, 92569, 73375, 92000, 170368, 9885, 102524,
    86624, 233931, 114388, 154696, 107967, 80044, 53772, 130272, 92750, 82348, 41290, 99596,
    96737, 53878, 40585, 202034, 130314, 26793, 26804, 150562, 154771, 234856, 92918, 180139,
    90038, 92941, 82038, 134610, 121548, 91462, 88206, 175984, 54233, 44052, 19541, 62047, 128645,
    102627, 35217, 39260, 175344, 170716, 130148, 126935, 93130, 26067, 239004, 61549, 140369,
    134522, 25855, 140472, 9957, 101151, 101153, 26665, 147757, 174550, 52236, 35422, 210107,
    182281, 52756, 228161, 163404, 71279, 253380, 101224, 24685, 9483, 167386, 141964, 164991,
    207437, 218633, 69617, 109139, 98813, 35078, 42745, 173131, 53064, 102888, 125744, 175901,
    170617, 238988, 61967, 61993, 122350, 185402, 140525, 53156, 127709, 10555, 54195, 100821,
    107391, 138248, 138277, 3544, 10780, 155438, 79079, 54564, 29899, 125395, 10813, 47687,
    216855, 90741, 243471, 131094, 253727, 229549, 168511, 120193, 27348, 209405, 187481, 152938,
    137077, 235984, 240486, 259538, 257273, 190972, 75164, 93644, 93653, 239929, 143525, 234806,
    233428, 27412, 234150, 79341, 179340, 193926, 103949, 160960, 72020, 158054, 248183, 254549,
    236394, 226535, 210371, 5444, 165869, 263826, 14230, 254363, 203262, 140821, 165986, 32947,
    123290, 177557, 5606, 123345, 251316, 249125, 265681, 56600, 196235, 257364, 57683, 57696,
    85936, 245015, 196513, 245861, 236170, 258500, 57802, 220934, 258583, 191836, 155048, 160048,
    176166, 162663, 215550, 15986, 141036, 253127, 254142, 186979, 95360, 231165, 95417, 148959,
    67805, 159722, 221200, 196683, 58132, 239767, 166755, 161872, 240947, 172495, 208572, 261019,
    145127, 263157, 197427, 201522, 258267, 234058, 255639, 76497, 129231, 16553, 228829, 210675,
    209126, 127319, 244030, 145300, 50039, 252988, 141183, 146521, 239154, 124703, 126727, 140231,
    16799, 89651]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [16810, 63768, 68778, 60, 22395, 189680, 22488, 80674, 43927, 17017, 40263, 44377, 150453,
    95951, 167785, 22421, 127394, 100375, 135891, 350, 31968, 151112, 72844, 127330, 78908, 7902,
    176245, 31912, 118703, 31846, 31276, 97836, 120853, 38893, 81454, 31886, 51404, 146791,
    180175, 66646, 80822, 44348, 45112, 17571, 120800, 127152, 8154, 179957, 134114, 28566, 65929,
    174433, 45267, 18280, 189979, 102250, 76906, 167316, 141816, 173998, 189742, 44832, 60322,
    180207, 69169, 69209, 206430, 134495, 60909, 216057, 53565, 89765, 23409, 217349, 125674,
    86179, 98157, 129319, 25443, 33648, 219125, 65402, 175920, 146712, 126958, 80891, 160089,
    190077, 81203, 189613, 228028, 185390, 109357, 61945, 92964, 93009, 10611, 192651, 76984,
    20473, 20486, 125415, 174484, 46391, 60059, 19591, 69058, 97548, 18391, 22857, 213213, 2015,
    190058, 86261, 141380, 155798, 213144, 198325, 32237, 51879, 152142, 9356, 29802, 46114,
    170733, 146537, 198232, 47374, 9983, 205567, 86544, 52901, 151198, 211226, 3415, 169532,
    52311, 120122, 2532, 10429, 127690, 190140, 203741, 160463, 157380, 234108, 35661, 71659,
    67074, 108190, 92496, 2599, 2633, 39292, 141293, 69378, 77985, 141108, 4134, 239898, 118907,
    250201, 99828, 175791, 114021, 228401, 68295, 165754, 211497, 161013, 173792, 116777, 147126,
    136187, 176572, 14337, 104173, 153369, 14454, 108715, 203271, 67487, 246649, 212903, 191254,
    223188, 213891, 63497, 87128, 156192, 140021, 203043, 124220, 235408, 145014, 111906, 90540,
    27814, 233863, 16260, 16280, 210645, 112034, 105537, 256314, 222009, 184049, 172570, 201719,
    205529, 42166, 231054, 97452, 112302, 178272, 208724, 230652, 196843]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [44142, 101920, 63805, 102049, 16914, 78310, 59394, 68372, 203135, 44274, 17323, 78582, 51301,
    64168, 286, 65783, 119819, 59294, 120755, 8209, 97882, 130175, 44271, 40422, 119831, 140334,
    164155, 60146, 71425, 59179, 404, 45199, 77128, 42079, 173957, 7612, 34250, 129848, 34637,
    188829, 45531, 195573, 3615, 108071, 439, 31331, 164029, 7782, 84813, 34324, 1957, 19035,
    179796, 115185, 107946, 9267, 134337, 114383, 74232, 96763, 106087, 28601, 127962, 71682,
    53393, 85771, 81292, 212815, 256623, 196096, 201837, 155582, 123433, 62753, 199751, 206963,
    214035, 264059, 37891, 95400, 214567, 21836, 22055, 172662, 40385, 67918, 95760]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [101920, 68975, 76888, 78310, 59394, 155311, 86137, 78582, 68019, 167734, 65783, 51301, 44274,
    286, 59294, 207069, 97882, 40422, 16964, 25198, 59179, 17323, 31331, 140320, 24161, 439,
    40309, 136269, 17778, 45199, 173957, 188829, 9267, 45531, 195573, 7782, 1092, 120755, 120713,
    34324, 19035, 187823, 193651, 254817, 134337, 180283, 114383, 134719, 159818, 168051, 96733,
    121955, 102902, 102947, 127962, 71682, 35692, 85771, 79476, 157399, 81292, 246287, 196096,
    201837, 155582, 62753, 120266, 186811, 214035, 37891, 95400, 214567, 21836, 22055, 95760]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [167106, 44142, 22685, 59394, 25063, 68372, 86137, 167734, 65783, 85836, 207069, 124966, 91780,
    7612, 29430, 16964, 140334, 164155, 198860, 59179, 95872, 136269, 34250, 23201, 60146, 163709,
    130175, 134671, 33628, 404, 66272, 44957, 1388, 113870, 136760, 86610, 3615, 209311, 31331,
    164029, 44943, 44824, 25894, 40309, 17778, 45199, 77128, 17745, 34324, 42079, 137777, 1957,
    70862, 192490, 129848, 179796, 193651, 170348, 9267, 175552, 172816, 114383, 74232, 113407,
    41299, 96763, 183319, 183351, 35883, 102902, 53240, 121676, 71682, 79476, 108071, 43860,
    157399, 18856, 93444, 81292, 157507, 246347, 87491, 75017, 205618, 201837, 155582, 161307,
    111156, 186811, 222310, 214035, 95479, 258040, 237563, 172662, 67918, 22183]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [6785]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [16810, 63768, 60, 22330, 44115, 22395, 68975, 22685, 189680, 17017, 150453, 22421, 207069,
    167734, 187717, 350, 31968, 40438, 176245, 40422, 197508, 97882, 78555, 1085, 120804, 101956,
    125080, 80764, 120500, 65929, 40309, 136269, 65965, 180175, 73133, 31276, 124938, 17697,
    97836, 17571, 168906, 76906, 28566, 141816, 1205, 17778, 173998, 25567, 98157, 189742, 174433,
    29917, 17745, 207243, 183259, 189979, 45535, 180283, 8438, 1041, 68001, 91678, 142093, 174451,
    80891, 136313, 52537, 156623, 32048, 46721, 51879, 1092, 25894, 69058, 50573, 60307, 69209,
    206430, 200722, 2095, 193651, 60909, 61519, 146714, 126958, 183548, 9267, 160089, 11010,
    96733, 92797, 194116, 85043, 102902, 35631, 23592, 192651, 35692, 85771, 190248, 20473, 65166,
    40328, 1388, 105858, 33648, 65402, 32213, 92284, 147592, 254817, 152142, 170729, 19960,
    146537, 10952, 211260, 47374, 96543, 159818, 228028, 41485, 185390, 92802, 11307, 127857,
    151198, 3415, 52311, 29882, 169010, 120122, 90102, 243857, 127690, 53136, 39223, 157380,
    234108, 30238, 102947, 119030, 145708, 26959, 78119, 67074, 108190, 92496, 2599, 61262, 43860,
    40811, 195452, 221642, 261404, 258284, 236432, 93510, 228344, 183720, 205751, 246219, 67364,
    216136, 103963, 165754, 143808, 147126, 143883, 256233, 176572, 32938, 246649, 212903, 216797,
    191254, 162621, 72123, 243089, 205973, 177997, 262831, 124220, 214182, 145014, 87230, 21789,
    233863, 16280, 112034, 210777, 182925, 208670, 231054, 145408, 89640, 178258, 234390, 22200,
    230652, 196843]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [68778, 43927, 80674, 155311, 272, 78310, 22488, 50518, 24504, 44274, 33760, 40259, 25198,
    31523, 439, 95951, 151112, 127394, 80822, 146791, 17323, 44999, 45112, 96224, 173957, 78908,
    201849, 167324, 127152, 68019, 7902, 187823, 53565, 44348, 44377, 174484, 51114, 97548, 45168,
    60322, 24161, 19035, 134495, 213144, 146573, 16964, 127330, 31331, 19591, 33694, 120713,
    22857, 140320, 18280, 134114, 219125, 130264, 134671, 188829, 23402, 190077, 19860, 220551,
    179539, 109357, 233224, 208862, 169532, 127910, 74036, 127962, 71682, 79476, 62082, 157399,
    81292, 69378, 87496, 4134, 239898, 32779, 103927, 136187, 155582, 14454, 203271, 67487,
    120258, 213891, 63497, 256314, 22055, 205529, 95760]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [6785]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [6785]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [6785]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [6785]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [6785]
private theorem eq55 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [6785]
private theorem eq56 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,3,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,1,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,3,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,1,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,-1,2) (1,1,0) R10.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 23 dirs17 dirs23 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo2.R10.PosZ
