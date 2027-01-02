/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R10Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R10.PosZ
/-- Packed bitset 0 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask0 : Nat := sunMask% [
  "f7f5fd55f5d555f5555ffd5d55f5d5ffffffddfdfd57f55555f555d5f75555ff557ff777ffffff55f577f5",
  "fff5ddffdfffffff55f5dd77f777ffffffffd55ddd55d5ff7777fd7575df55d5ffffffddfd7fffdddfddf5",
  "75g14/7777ffffffdd55f7fd5f55dfdfddffffffdd5555fff777ff5555f7d57f7777ff55557f55757ff55f",
  "ffffffffddddff57577fffffffdf757f57f77f7f77ffffffff5555fff55f7fdddfffffffff55577f77777f",
  "77557ff7d5ff55d5f5ffffffddfdfd55f5fdfffffff77ff757f5f55555f5dd75f55577f57f77f7fffffff5",
  "55f7fdfffdfddffdfffffffdfffdffffff7755f5f7f55d55f5d555f55575f57555f5d5fffffff7ff775ff5",
  "557df555ddfdfd55f7577fff77fffffff5f577f5ff55ddffddffffff55f555ffffff77f57fffffff5d75d5",
  "5f55575575fdddfdddfffffff55d75575555555555dd7557ff7755g12/55d577f57f55g12/5555557777f7",
  "f75555f7d55fffffff77777f55755f5557dfffffffd5fd7f575f5f7555ffddf55f5d77ff7f777fffffff55",
  "55fff55f5fdddfffffffffd5557f7f777g128/7d55f7df5d7fdfddff575577555d7fffffff55d77fffffff",
  "ddddff57557757777g12/75f5f7f7ff77fddfdffffffff55557ffffff777757f7f55f55f5f575f55555f55",
  "5d7f5d5ffffffd5fd7557f55755f555d5fd5555f7d57ff777ffffff55f57ff5ff55ddffddffffff55ff557",
  "7f77777f555ffddddddfdddddddddddfddfddddfdffffffddddfddfddddddddddg24/ddddfffddfddg12/d",
  "dddfdffffffffdfddffffff5f55f55f55d55f755f5fd5f5ffffffdfddfd5f55fd5f55dfdf75f55f7755ff7",
  "7f7ffffff5f557fffff55dfffddffffff5f555f7f7777ff5555fff5dd7f7ff7dfdfdd5ff5555f57d5fffff",
  "fdf5df55f5dd55f5dd5df75555f77577f7f7fffffff5f7577ff5f5ddfffddffffff5f5d7fff777f7ff555f",
  "fff7f5f5fd55fff555f7f555f5fd5ffffffff5f757f7f775fdf55dfff55ff7f55ff7f77ffffff5fdf77ff5",
  "f55ffdfddffffff5f7f577f7f777f5f55ffffff755fd7755f57757f5f75ffd7fffffff55f77ffffff777f7",
  "7f57f57f57f577fff77ffffff7f5f77f55f77fddfdfffffff755f57777f77775f5ff7d55d5dd5dd55d75d7",
  "f77d555ffddffffffd55f7d57555555d555f575555577557f7777fffffff55577fdffdddddfddffffff555",
  "55d777777777f7fffdfdf5555d7575fd7ddfdff77fff7fffffff77ff75f55d77f77f7d57ff7f5f7f77f7ff",
  "fffffff5555f7f55fd7ddffdfffffffd555d7f777f77755f7g12/555f5d557f5d575ffdffffffd55f7d575",
  "f5d555f7fd57f5d557f5d7f7f7fffffff575f7ff5df5dg12/555ffd777f7f775f5dffddfd5f5fd5df55f55",
  "f75555f55d5ffffffdf5d755fd5555f5555df775f5f77557f7777ffffff5f55f7ffdfddg12/5f5555fff77",
  "7ffffffffdddfffffff5755ddffffff5555d7fffffff77ff7f7f5d5f55dddff75df5577f77f77f7ffffff5",
  "d55fff55fd5fddg10/55fd57777f77757d5f7f55f5555df55d55ff5755f5755dffffffff55d7fdfdddf555",
  "f5fd5755f55ff5f7f77ffffffff55557ff57f5g13/55555f7f7f7f77555g123/d55dffffffd55f5ff7777f",
  "d755f5ffffffd55d7ff75555d55ff5d57555d57755fff77fffffffd5557fff7f7ffdffddffffffd55555f7",
  "ff77f7f55g121/"]

/-- Packed bitset 1 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask1 : Nat := sunMask% [
  "g13/7fff7g35/7fffffff7fffffffff7g37/7g16/dfdffffffff7ffffffdfdff7g18/dffff7g17/7g14/df",
  "f7g17/7g13/7g10/ddfffff7g19/dg14/dfffff57ffff7g23/dg17/7g12/7ffffddfdg14/5ffdg20/dg11/",
  "55g23/dfffffdg154/ddfffffffdf7fffffffffdg11/dffffffffdffff7fdg29/dfff7g31/7fdfffffffff",
  "7g66/dg10/ddg268/7fdffddfffff7fdf7f7fff7dffff7ffffffdg23/d5g23/5fff7fdg31/dg20/dfddfdf",
  "ffffffffdffffffffdfdffdg31/ddffdg36/dfddfdffdg33/dfdfffdg25/dffffffffddffffdg29/dfffff",
  "fffdffffffff7ffdff5g23/7g32/dffdfffffdg32/dfffdg11/7fdffdffffffffdg11/dffdg11/dg36/7g1",
  "44/dddfdf7fffffffff7g14/dfffffffffdfdff5f5fffffdfffffffff7ffffffffdffffdfffddddg16/7g2",
  "2/dffff7ffffff7ffff7g36/7g13/dfffffdfffdg16/7g25/dfffdg37/dfffffdfffdg23/dg162/dfdffdg",
  "32/dffdg31/dfffdg33/dffdffdfffffdffffffffdffdg10/ddffffffffdfdfffddffffddg18/dg162/dff",
  "fffffffddffff7ffffdffffdffffffdfddffffffffdffffdd5ffffd5g29/dfffdg144/"]

/-- Packed bitset 2 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask2 : Nat := sunMask% [
  "g279/dg14/dfffffdg314/dg11/dg20/dffff7fdg65/7g89/ddg270/dg11/dg44/ddg23/dfffffdg52/dfd",
  "dfdfffffffffdffffffffdfdffdg31/ddffdg78/dfdfffdg34/dg56/dff5g23/7g35/dg42/dg11/7g13/dg",
  "11/dg51/7g192/5fffffdfffffffff7g13/dfffdfdg17/7g22/dffff7ffffff7ffff7g36/7g40/7g29/dg3",
  "7/dfffffdg190/dfdg35/dffdg69/dg20/dffdg10/ddffffffffdfdfffffffffddg181/dg10/dffff7ffff",
  "fffffdffffffdfddffffffffdffffdd5ffffd5g178/"]

/-- Packed bitset 3 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask3 : Nat := sunMask% [
  "g128/dg17/dg59/dg34/7g37/dg14/dffffff7g119/7g184/dffffffffdg11/dg20/dffff7fdg155/ddg27",
  "0/dffddfffffffdg20/dg23/ddg23/dfffffdg52/dfddg20/dfdffdg31/dg42/ddfdffdg35/dg38/dfffff",
  "dg38/dg11/dff5g23/7g74/dfffdg16/dffffffffdg11/dffdg48/7g144/dfdfff7g41/5fffffdg23/dfff",
  "ffdg17/7g22/dffff7g48/7g40/7g67/dfffffdg231/dg31/dfffdg33/dffdffdg14/dffdg10/ddfffffff",
  "fdfdfffddffffddg181/dg10/dg21/dfddffffffffdffffdd5ffffd5g178/"]

/-- Packed bitset 4 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask4 : Nat := sunMask% [
  "g252/dg26/dg14/dg35/dg56/dg20/dg12/dg23/dg169/df7fffffffffdg25/7fdg77/7g77/ddg270/dg11",
  "/dg20/dg24/dg23/dfffffdg31/dg20/dfddg11/dffffffffdfdffdg32/dffdg78/dfdfffdg35/dg52/7ff",
  "dff7g56/dffdg42/dg11/7g25/dg212/7g14/dfffffffffdffff5f5fffffdfffffffff7g13/dfffddddg16",
  "/7g22/dffff7ffffff7ffff7g60/dg16/7g73/dfffdg23/dg203/dg69/dg11/dffffffffdffdg10/ddffff",
  "ffffdfdg10/dg181/dfffffffffddffff7ffffdffffdffffffdfddffffffffdffffdfffffff5g29/dg148/"]

/-- Packed bitset 5 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask5 : Nat := sunMask% [
  "g13/7fff7g35/7g17/7g56/dg17/dg59/dg34/7g10/ddfffff7g19/dg14/dg66/7ffffddfdg14/7ffdg20/",
  "dg36/dg160/dffffffffdf7fffffffffdg20/dffff7fdg155/ddg273/ddfffff7fdf7f7fff7fffff7fffff",
  "fdg48/dfffffdg52/dfddg20/dfdffdg35/dg36/dfddfdffdg33/dfdfffdg34/dfffffdg38/dffffffff7f",
  "fdff7g65/dg32/dfffdg11/7g13/dg11/dg196/dddfdg11/7g31/5g15/7g13/dfffdfddg16/7g22/dffff7",
  "ffffff7ffff7g77/7g305/dg72/dffdg14/dffdg10/ddffffffffdfffffddg197/ddffff7ffffdffffdfff",
  "fffdfddffffffffdffffdd5g184/"]

/-- Packed bitset 6 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask6 : Nat := sunMask% [
  "g13/7f777g31/7f777fffffff7fffffff7f7fffffffff7f7g21/7fff7f77g10/dddffddddg12/dfdffdfff",
  "fffdffdffffffffdffdfdg31/ddffdffdfddg20/ddfdf7f5g10/d5g10/dfffffffffdfddg14/dfffff77f7",
  "ff7ff7fffffffff7d7fffffffffddg15/7ff7ff7fdffff7ffffdddg15/7ffffdg18/dddffdg25/7dffffdf",
  "ffdfdfffdg23/7fff7ffddfdffdfff5fffffffdffdg21/df55ffffffff7g19/7fffdfffffdffdg11/7g10/",
  "d7fffffffddfdfffff57fffffffdffdfdfffffffffdfdffffffd5ff77ddff7ffff7g15/7f7f7fffffdg12/",
  "7ff777fffffffffdg51/5fdffdfff7fdg19/dffffddfdffddg268/7fd5fddfdfff5f5f7ffffffdffdf7fff",
  "fffdg23/55ffff7ff7f7fffffff7fffffdffdffdg22/7fff57ffffdfddffddg12/dfdffdffffffdg11/ddd",
  "fddg31/dffddg36/dfddfddfd5f7ffffffdfddfdg18/dfd5dfdffffffff7fffff7f7ffffffffd7ffffffdd",
  "ffffddffffff7ff77ffff77fffd575fff7fdffffffffdfdfffffffffdff5ffffffffdg11/dg30/7g12/ddg",
  "15/7fffff7d5ffffffdfdffddfffdfffffff5g13/dffdffffffdfdf55dfff7g21/dff7ffffddg12/7fff77",
  "7fff7f7g12/ddffffdg41/dg24/dfffffdffffddg23/dg10/dfdffd5f77g38/5ff7fd5f7fffff7ffffffff",
  "f7f7fffdffdffdffdg10/77ff7f7g20/d7ffd7g35/7g29/7fdffdfffffdg12/7f7g254/dg44/dffddg31/d",
  "ffddfdg26/ddfffddfdfddg14/dffdg20/dfdfdfffffffddg18/dg35/dfdg124/55dfffffffddf5fffffff",
  "dffff5ffffffdfddffffffffd5dff5d5ff7fd5f7g41/777fffffffff5g122/"]

/-- Packed bitset 7 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask7 : Nat := sunMask% [
  "g13/7fff7g35/7fffffff7fffffffff7g37/7g18/dg15/dfdfffffffffdg11/dg72/7g34/dg17/dfffff77",
  "ffff7g12/7g11/dg16/7g90/7g101/7g64/ddg16/dg23/dffff7ddg23/7g131/ddg271/dfddg16/dg11/dg",
  "23/ddg29/dg34/ddfffdg12/dfdffdg18/dfdg77/dffdffdg11/dffdg20/dfdg18/7g23/dffffff7g22/df",
  "fffffffdg11/dff5g98/dfffdg11/dg13/dg11/dfddg48/7fffff7g138/dfffff7g41/5ffffdg30/dg17/7",
  "g22/dffff7g89/7g256/dg47/dg71/dfdg17/dg23/dfdfdfffffffddg183/dg30/dfdfffffffffdffffdff",
  "ffffd5g178/"]

/-- Packed bitset 8 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask8 : Nat := sunMask% [
  "g15/7f7g35/7g15/7f7fffffffff7g23/7fffff7g16/dg15/dfdfffffffffdg11/dg86/7g20/dg17/dg14/",
  "7g41/7g140/dg11/dg101/dffffffff7ffffffffdg23/dffff7dg26/7g92/dg311/dffffffff7f7ffffffd",
  "ffff7g41/7g54/dffffdg12/dfdffdg98/dffdffd7f7ffffffffdffdg20/d7g17/7f7g23/dfffffffff7ff",
  "fff7ffffd7fffffffdffffffffdg11/dff5ffffffffdg11/dg30/7g13/dg15/7g14/dfffffdg11/dg23/df",
  "fff5dg52/7g147/7g53/7g41/7g20/dffff7g35/7g53/7g378/dg17/dg23/dg196/dg30/dg11/dfdg54/7g",
  "134/"]

/-- Packed bitset 9 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask9 : Nat := sunMask% [
  "g13/7f7f7g35/7g15/7f7g56/dg15/dfdg59/dg34/7f7g10/dg11/dg11/ddg14/dg11/7ff7g10/dg10/ddg",
  "15/7g12/7ffffdddg15/7g55/dffffdg37/7ffddffffdg11/dg66/dg34/ddfdfffff5ffffffffdffdg25/7",
  "ddg46/7ff7g94/dffffddffffddg268/7ffffddfdfff7f5g20/dg29/7ff7g15/dfffffdg34/ddfffdg24/d",
  "g48/dfffdg36/dfddfdffd7ffffffffdfddfdg39/7f7ffffffffdg14/dffffff7ff7g19/dffffffffdg11/",
  "dff7ffffffffdg56/dg36/dg11/7g28/7g53/77g138/dfdfff7g41/5g13/7g15/dfffffdg13/7fff7g22/d",
  "ffff7g89/7g337/dfffdg36/dfddg14/dffdg226/dfffffffffdffffdffffffdfddg14/d5g49/7g134/"]

/-- Packed bitset 10 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask10 : Nat := sunMask% [
  "g15/7f7g31/7g19/7f7fffffffff7g43/dffdffdg12/dfdffdffffffdg55/dffdg25/7g13/5g20/dg17/dg",
  "11/7ff7g21/dg16/7fffff7ffffff7g78/dg45/ddffffdg11/dffdg63/dg25/dffffffffddfffffff5ffff",
  "ffffdffdfdg11/dfffffff7fff7ddg25/7g35/dg51/7ffffdg25/dg10/ddg268/7ffffdffffffff5ffffff",
  "ffdffdffffffffdg29/7ff7g21/dg22/7g131/dfdffdffd5ffffffffdfddfdg21/7g17/7f7ffffffffdg14",
  "/dffffff7ff7g10/d5fffffffdffffffffdg11/dff5ffffffffdg42/7g13/dg21/7ffffffffdffffddg11/",
  "dg16/dg11/7dg52/77fffff7g18/dg41/dg35/dg43/7g39/dg13/7g11/7fffffffffdg40/dffff7g35/7g5",
  "3/7f7g376/dg17/dffdg217/dfffffffdg22/dfdg10/7g55/7g11/dg122/"]

/-- Packed bitset 11 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask11 : Nat := sunMask% [
  "f7f7fffffff7f7f7f7g29/7fff7f7fffff7fffffffff7f7g39/7f7g127/7fffff777ffddfffff7fffff55g",
  "10/dddffdf5fffffffffdffdg10/77ffffffffdffdfff5ffffdfdg17/7g10/7f7fffff7g15/7f5g33/7f7g",
  "17/dfffdg35/7fffff7f7f7f5fff5f7ffff5ff7g19/7fff7f7fffffff5f7ff7ffff7g11/7fffff7fdfffdf",
  "fffffdff7f5g21/7f7dff5f7ffffffddfdfffffffffdfdff5ffff7f7fff7fffdf7fff7g14/5ffff7f7fff7",
  "g12/5ff5f7g25/77g22/dffffff7fffff7ffffffdfffd7fffff7g16/55ffffddg11/5dffff7g142/dfffff",
  "ffff775f5g33/7f7g14/7ffdf7g21/dg21/7fffff5fdf7f7fff7f7g10/ddfffffffff7f7g11/5g19/dfff5",
  "fff7fdg33/dffffffffdffdffffffdfddffffffffdfddffdfdffdg33/dffffdffdg12/dffffdg20/77f7ff",
  "f5ffffffff7ff7g14/df7fffff77ffdffdf5ffffffff77f7ffffffdg11/dffffdffffff7fffffff77f7g14",
  "/7fffffdffdfffff7ff5g17/5ff5g11/7ff7fffff7g17/dffffffffdffffffff5fffff7g17/7ff7dg10/77",
  "f7g15/7ffff7g11/7ff7ffdff7ff7g14/7ff7ffdffdffffffdf7ff7ff7ff7g135/7g13/7g13/ddfffdf7ff",
  "5f7f7f7fffdf5fdf7fdfff7f7fffffffffdf7fdfffddddffdffffffdf55fdf777f7g18/dffff7ffffff7g1",
  "7/7ffff7ff7g39/dg11/dffff7fffff7g25/7fffff7g11/dfffffffffdg13/5fffdg23/dg19/7g177/5fff",
  "ffffffdffff77ffff77f7ffffffdg25/7ff7ff77f7g18/ddddffffffffdfddfffffffffdddffdfdfffffff",
  "ffdffdfffdg23/dg167/d5ffff7ffffdff5ffffffffdfddfffffffff77ff7dffdfff7f7fffff7g16/7ffff",
  "dfffdffffffdf75f5f7g130/"]

/-- Packed bitset 12 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask12 : Nat := sunMask% [
  "f7fffffffff7f7fff7g35/7g17/7g41/7g152/dg11/ddg50/dfdg54/dg57/dg165/7fffff7fffffffdfdff",
  "fffffffdfdfffffffff7g28/7g23/7g30/7g78/dg274/7fffff7fff7fffffff7g10/ddg11/7g11/5g29/dg",
  "33/dg18/dfddg11/dg46/dffdg173/7ffdg32/7g26/dg57/7g40/dg311/7ffffff7g65/dg16/7fffff7g43",
  "/dg23/dfffdg23/dg294/dffdg10/ddg219/7ffffdffdffffffffdfddfffffffff7g11/7g29/dg148/"]

/-- Packed bitset 13 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask13 : Nat := sunMask% [
  "f7f7fffffff7f7f7f7g51/7f7g169/7ffffff7fffddfffff7fffffd5g11/ddg14/dg14/7ffffffffdg11/d",
  "fdg17/7g10/7fffffff7g15/7f7g35/7g21/dg163/7fffff5f7fffffffdfdg11/dfffffffff7fffffffff7",
  "fff7g14/5g23/7ff7g27/77g47/7fffff7g22/ddg11/7fffff7g262/7fdf7f7fff7f7g10/dg12/7g11/5g2",
  "9/dg42/dffdg68/dffdg38/77f7fff5ffffffff7ff7g22/7fffdffffdffffffff77f7ffffffdg11/dffffd",
  "ffffff7g25/7fffffdffdfffff7ff5g32/7ffffffff7g17/dffffffffdffffffff7g23/7ff7dg10/77f7g3",
  "2/7ff7ffdg38/7ff7ff7g138/7g13/7g25/7g11/df7fffff7f7g13/dfffddddg11/77fff77g21/dffff7ff",
  "ffff7g65/dg16/7g73/dfffdg252/dg55/ddffffffffdffdg10/dg15/dffffffdg191/dfffff7ffffdg11/",
  "dffdfffffffff7ffffdffffff7f7fffff7g21/dg13/7g134/"]

/-- Packed bitset 14 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask14 : Nat := sunMask% [
  "g15/7g43/7fffffffff7f7g41/7g145/7fffff55g11/dg46/dffffdfdg17/7g34/7f7g35/7g21/dg169/7f",
  "ffffffffdfdfffffffffdffff5ffff7f7fffffffff7fff7g14/7g23/5ff5g28/7g47/7g29/dg11/ddffff7",
  "g153/75f5g33/7f7g41/dg39/7g23/7g11/7g100/dfdffdg38/dffdg17/dg158/5g17/dff5g11/7g26/dg1",
  "7/dfffff7g33/7f7g35/7ffdg20/7g15/dfffffff7g273/7g65/dg16/7fffff7g25/7g17/dg23/5fffdg23",
  "/dg19/7g177/5g14/77fffff7g37/7ff7ff7g30/dfddg10/dfffdg216/7ffffdff5ffffffffdg12/7g11/7",
  "f7fffff7g21/dg148/"]

/-- Packed bitset 15 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask15 : Nat := sunMask% [
  "f7f7g11/7g31/7fff7fffffff7fffffffff7f7g41/7g127/7g17/7fffff55g11/ddffdf5g12/dg27/dffff",
  "dfdg17/7g10/7f7g21/7f7g35/7g21/dg53/7ffff5ff7g19/7fff7fffffffff7f7ff7g16/7fffff7fdfffd",
  "ffffffdff7f5g27/7ffffffffdffdfffffffffdfdff5ffff7f7fffffffdf7fff7g14/7ffff7g18/5ff5f7g",
  "26/7g29/7g17/7g23/7g177/75f5g33/7f7g19/7g21/dg33/7fffff7g10/ddfffffffff7f7g11/7g27/7fd",
  "g67/dffdfdg41/dffdg12/dffffdg36/7ff7g23/7fffffff7fffffffff7f7g30/7g10/7g32/5g17/5ff5g1",
  "1/7ff7g23/dffffffffdffffffffdfffff7g51/7ffff7g11/7g11/7g17/7g12/dffff7fffff7g163/ddfff",
  "df7ff5f7f7g11/7fffff7f7g11/7fdfffddddffdg13/77ff7g30/7g17/7ffff7g42/dg16/7fffff7g25/7f",
  "ffff7g11/dfffffffffdg13/7g225/7fffffffffdffff77fffff7g37/7ff7ff7g30/dfddg10/dfffdg216/",
  "7ffffdff5ffffffffdffdfffffffff7g11/7f7fffff7g21/dg17/7g130/"]

/-- Packed bitset 16 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask16 : Nat := sunMask% [
  "fffffd7ffff5d5f5f55ffdfd7ff7f7ffffffdffdfdf7fff5f7f7f7dff7f5fffffffff7f7ffffff5ffff7fd",
  "fffdddg10/ddfffd77g12/d7fddf57f5ff7ff7fffff5dfdff5g14/dffffff7f7g15/7f7ffffffdffff7fff",
  "ffddfdffdffffffdff7f7g11/7f7d7ff7ff7ffd5f5ff75fdfffd5g11/ddff575fffffffffdff5ffffffff7",
  "ff7ffffffff5ffffffddfffdddfffffffff55f7ff7f7fff77fffff7ffff5dd5ffffffffddfffd77f7fffff",
  "ffff7ffff57fffdf7f7fffff7g11/7g15/dfffdg13/dfffdffffff7ff7fffff7ff5df5f5fffff575fdff55",
  "f5f5g11/7fffff5fff7f7fffdfdffffff7g16/7fdfffdddfffdffffffd5f5f5ffffff77f7ffffffff5df5f",
  "5dff5f75dfdffdffdfdfffffffffdf577fff7f7fff7dff5f7g18/5ffff7fffffdg12/55f5f57g24/77ffff",
  "7ffff77g16/7f7ffff77g15/7f7fffffffff7g24/7g257/7f7ff5df5fff5f5fff7fffff7f7ffffffffd7fd",
  "ff57fffff7g16/7ff7ffffffff5g11/ddg22/77f7ffffdfffddfdfdddddfdfdfdg14/dfdffddfdg33/dfff",
  "fffddffdg12/dffdfdg18/5f7ff5df75ff5ffdff5ff5f5g20/77fffff5f5ffffffff77f7ffffff5g11/dff",
  "ffdffffff5ff5ff7ffffffff7f7fffffd7f7ff7dfdffd7ffff75f5ff7ffffffdf5ff7df5ff5g11/7ffffff",
  "7f7fffffffff5ffff7ffdfffdffffdffffff5fffffff7fff7ffff7ffffff5ffff5dfffff5ffff55g16/57f",
  "fff7fffff7dffff5g11/7ffffff5ffff7fffffdg12/dffff77fffff7g18/5ffff75ffff75fff7fffffff75",
  "ff7fffffff77ff7fffff7g18/7ffff7ffdffffddfffffffff75fff77f7fff77g10/7fd5fdf7f7ff7ffff55",
  "5g11/77fff575ff5f7f7f7fff5f5ffffff7f77f7g11/7fdfffddddffdffffff55f5fd777fff77ffffffdff",
  "f5f5ff7df5ff7ffffff7ffff7ffffffff7ff77ffff7ff7ffffffff7g18/7ffff7ffffffdg16/7ff7fff7ff",
  "ff7g19/5ffff575ffdffffffd75ffd575ffdf77g15/7f7fffffffff5g24/5g10/77g161/77ff7g15/5g20/",
  "5ffffffddffdfddg10/5fff7777g10/7f7ff5f55ffdfd5fff5fdff57f5fffffffff75fffdfffffff7fffdg",
  "11/7ff7g33/dfdff7f7ffff7f7g124/dfffffffffd55ffff7ffffdff5f7ffffffd75dfff77ff7f77ff7dff",
  "df7g18/dg12/dg10/ddf5f7f7fffff7f7g122/"]

/-- Packed bitset 17 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask17 : Nat := sunMask% [
  "g13/7f7f7g31/7f7g17/7f7g11/7g41/dffdffdff7ff7ffffffffdg24/7g17/7f7g11/7fffffdffdffdfff",
  "ffffff7f7g13/7g10/ddg11/d5g11/ddg14/dg14/7ffffffff5g11/dfdg15/7f7g10/7ffffddddg14/77g5",
  "9/dg40/ddg16/dg26/7g39/dg13/7g20/ddfdffdff5f7ffffffdffdg11/dfffffffff7fffffffff7g18/5f",
  "fff7g18/7ff7g63/7g16/7f7fffffffff7g282/7ffffddfffff7fdfffffffff7g10/dg12/7g16/7g11/5g1",
  "2/dg34/dffdfdg24/dg52/dg36/dffffdff75ffffffff5ffdg22/77fffffff5ffffffff77f7ffffff5g11/",
  "dffffdffffff7g22/dffffffffdffdffffffff5g11/dg20/7ffffffff7g26/dg35/ddg11/7g34/7g47/77g",
  "139/ddfdf7g10/ddg33/5fffffffff7f7g11/7fdfffddddffdfffffffff7fff77g15/dfffffdffff7fffff",
  "f7g65/dg16/7g80/7g249/dg47/dfddffffddffffffffdffdg10/dg15/dg198/dg10/dg11/dffdffffffff",
  "f7ffffdg23/dg12/dg13/7g134/"]

/-- Packed bitset 18 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask18 : Nat := sunMask% [
  "g15/7f7g31/7g19/7f7g50/dffddfdffdg77/dffdffdg25/7d7g11/5fffffffffddg11/dg15/dffdg11/7f",
  "fffffffdg11/dddg15/7fffff77fffff7g22/77g31/7g27/dfffdg24/7g11/ddfdg14/d5fdg57/dffffddg",
  "23/7g11/dfdfffff5g11/dfdg11/dfffffff7fff7fff5f7g29/dg12/7ff7f77g35/77g23/7g311/7ffffdf",
  "fdfffdf5g20/dg12/7g16/7ff7ffffffffdg11/ddg22/77g130/dffffffff5ffffffff5ffdg23/7fffff5g",
  "11/7ffffffffdg23/7ff7g11/7fffffffdffffffffdffdffffffffdff7ffffffffdg20/7g35/dg30/dffff",
  "ddg11/dg16/dg11/7dffff5g18/dg10/dg17/77fffff7g18/dg11/dg65/ddg36/dfffff7ffffffff5dg31/",
  "5ffffffff7ff7g15/dffffddg10/7ff7ffffffff7g22/7g89/7g330/dg13/dg28/7f7ffdg17/dg41/7ff7g",
  "45/7g126/dg10/ddg21/dfdg10/7fff7dffdg33/dg13/7f7g132/"]

/-- Packed bitset 19 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask19 : Nat := sunMask% [
  "g12/dff7f5fffffdg23/5f7f7ffdffff5fffffffff7f7g18/ddg42/7ff7fffffdg20/dffffff7g31/7ffff",
  "ffffdffdfffffffff7f7g13/7g10/dffffff7fffffd5g11/dfff5f5fffffffffdffdg11/7ffffffff7g11/",
  "dfdg15/7f7g10/7g17/dfffff7f7g111/5ffff5ff7g23/7g14/7g23/ddg10/dg29/dff5fffdffffdffdg21",
  "/7fffffffdf7g18/7ffff7g18/5ff5f77g25/7g27/7f7g21/7g11/7g282/7f7g11/7fff7g16/dfffff7fff",
  "fff7g16/7ff7ffffffff7g12/dg163/5ffffffff5ff5g23/7fffffdg11/7ffffffff7g11/dg11/5ff7g28/",
  "dffdffffffff5g17/5ff5g11/7g35/dg14/7g21/dg10/dg18/7ffff7g11/7g11/7g30/dffff77g35/77g23",
  "/7g28/7ffff7g23/77f7g33/55g16/5f7ff5f7f7fffffff5ffffff7ff7f7g11/7ffffffdddffdg13/77g21",
  "/df7ff7ffffff7g17/7ffff7g42/dg16/7g31/5fffff7g15/dff7ffdg270/7g28/77f7g23/ddffffffffdf",
  "fdg10/dfffdg11/dg204/7ffffdff5ffffffffdg12/7ffffdffdg33/dg10/dff5f7f7g130/"]

/-- Packed bitset 20 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask20 : Nat := sunMask% [
  "ffffff7ffff5dff7f5fffdfd7g11/dffffdfffff5ffffffdff7f5fffffffff7f7g11/7ffffffdg31/dffdd",
  "fd7f5fffff7fffffdg20/dffffff7g31/7ffffffdffffdfffffffff7f7g13/7ffff7ff7ffd5f5fffffdfff",
  "ddg11/dfffffdfffffffffdff5g11/7g38/7ffffff7fffff7ffff5dd5fffffffffdfffd77g11/7ffff5fff",
  "fdg66/7ff7ffffffff5df5fffffffffdffffd5fdg23/7g14/7g23/ddg22/77f7ffffffff5df5ffdff5fffd",
  "ffffdffdg13/5fffffff7ffffdff5f7g23/7g18/7ff7f77g35/77g16/7ffffff7g311/7ffff5ffffffdf7g",
  "20/d7g11/7g16/7ff7g21/dg22/77g130/5fffffdff5fffffdff5ffdg23/7fffff5g11/7g32/7ff7g11/7f",
  "fffffff7ffff7ffdffdffffff7fdg11/dff7ffdffdg11/7ffffff7g28/dffffff7g23/5ffff5dg10/dg17/",
  "57ffff7ffffffdffff5g11/7g35/77fffff7g29/77g23/7fffffffff7g23/7g18/7ffff77fffff77g10/7f",
  "d5fdg11/d5g17/5fdff5fffffffffdf5ffffff7ff7f7g11/7ffffffddfffdffffff7ff7ffffffff7g16/7f",
  "ffff7g23/7fffff7g11/7g23/7g23/7g31/dfffff7g11/7fffdfffffdg67/7g161/7fff7g49/dg15/777g1",
  "6/5ff7ffdg11/5g92/7g362/"]

/-- Packed bitset 21 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask21 : Nat := sunMask% [
  "fa8af8cfcdfcddd5f588f8ffc4ecf4aff8f4848ff0f098f4f188ffc080f0ffffffff93f1c6ccf4afb2ff88",
  "88f8888ff8ffffffffa0f1af88f88084fff89af88a89fcdfddffaaf8ffcccffcccfcfc999ff9cfccfc99c8",
  "f8f8f8f8ffffffef8af88f88ffeffeff8888f8888ff8ffffff9fbbfbccfcfccefcfff182ff8989fffdd5ff",
  "fff8ffc5cfff81f8ff898ffff188ff8390ffc180ffffffffeff2ffabfbffafb2ffa3afff898fffffffffcf",
  "f4ff8180ff818ffff3bff3999df9ddf5f59df9ffd5dffd91f9f5919ff191d9f1b7b3f7d193f1ffffffff93",
  "ffffffffbfbfffffffff999ff9ffffff9fb9fd9191f991bffff09ff088bffadfdff588ffffc4dff490fff4",
  "80bff0889ff0b19ff1g12/ef9ff0829ff0afbfffd5dff5889fffffffffcfbfffffffff909fffffffffa8a9",
  "f8fdf5f5acfbffe4fdfde0fdffe0aff0a8a9f0a1eff0e0a1f0ffffffefa3f0a2a9f0afb3ffe4f5f4e8aff0",
  "ffffffafa1f3afa1ffffe9ffffffffa889faffffff88f8ffc4ccf680f8f6ffffff99d9f7adf9fac08ff3ff",
  "ffffef82f2828ff2afb3ff8080f7cdcff6ffffff8fa0f3ffffff8888fff8faf8c8f9fafffff7ffffffccfc",
  "f488f8f4affff888f8f08ff0f0dff3ffffffffeff6f18ef8f0aff2ff88f0f088fff2ffffffaff0f388f0f8",
  "88f0g123/0faff8f89fafdd5f7fcfdffc6ccf6f8f8fed19ffff0c8f6c180f2e080f6ffffffef86f2ffffff",
  "afbfffc0f0f2888ff2ffffffffb0fff280fa80g10/898bf8dddffdffffffcdcffc88fafecfcffe898affff",
  "ffffea8af8ffffffefcaf88a8af8afbaff8c9af8888ff8ffffff8faaf9ffffff88caffff8af89f8ff8dff5",
  "f78ff8ffcfccf48ff9f4ffffffaf88f08f80f0cf80f0ffffffef82f28f8cf0afbaff8fa0f0ff9ff1ffffff",
  "9fb1f98ff4f8ff80ffffc2f0afebfadfd7f59ffbffcfcef48ffeff8fcfff8fcaf88fcaf8cfc2f0ffffffef",
  "cff08fcaf0aff2ff8ff2f08fcff0ffffff9fe2f18fc2f89fd3fff0faf08ff9f8ddfdf788f8ffc4fdff80fc",
  "ff84fff08ff8f081f8f0c0f9f0ffffffeffaf89af8f0affbffccfcf5g12/8ffff184faf9aafaffff9ff1ff",
  "ffffddf5f588fcffe4ddf480fcf4999ff980fff28384f0c08ff0ffffffff86f0828cf0bfb7ff9fa4f0888f",
  "f4ffffffefe6f78fccf88084fff99ff19f99f9ddd5f599f9ffddddf59ff9ffbbfffb999ff1999fffd991g1",
  "0/93f1bbbbf3bff3ffd991f9dddffdffffff9ff1f1ddd5fd9d91fff08bf0f88ff8fddff5fafbfffccdfcf0",
  "f9f4f48ff0f0c9f0f3b3f2f081f0ffffffff83fff28ff0ffb7fff1f1fff8cff1ffffffffa1f1f5d5fdf9f9",
  "ffff8ff0ff9ff9fddff5fcfffff4dff6f1fff4f08ff0f19ff5f18ff0ffcff0ffffffff8ffff6cff5ffbg10",
  "/8aff4ffffffffaff1ff8ff8f28ffff086f8889dfaddddf588fcffe4ccf4f5fdf5838ff0c08cf0ffffffc0",
  "84f8ffffffef86f8828cffafbeff99b5f1888ff0ffffffcfe4f5aa8cf8ffffffff96f0cc8df8ffffffd9fd",
  "ffdfccf4c0fcfcc08ff0ffffffc18ff0efaff2ffffffefcff4c29cf0efb6ffc084f0c88ff4ffffffcfa4f1",
  "c086fac084fff2e2f288edf8ddfdfd99f9ffc4fcf488f8fcg30/eff2f082f8f0eff6ffffffff88g10/8fe8",
  "fdfffffff0e2fff0f3fff999ffddfdff89f8ffc4ccff80ffff888fff8088ff8180ffc081ffffffffefa2ff",
  "f28cffffb2ffa2a2ff999fffffffff8fafff9090ff80f0fffcc6f488c9faddf5f588f9ffffffff90f8f5c0",
  "8ff2a2aaf2d180f0c080f0g12/8288f0afb2ff8080f4888ff0ffffffcfe4f58880f8g12/8f8bf8ddddf58a",
  "f9ffc4cdffc0f9f4808ff08089f8a3a3f2c081f0ffffffeff3f2ffffffafbbff8881f0g14/a9f99391f98c",
  "85ff"]

/-- Packed bitset 22 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask22 : Nat := sunMask% [
  "fa8af8cfcdfcddd5f588f8ffc4ecf48ff8f4808ff0f098f0f180ffc080f0ffffffff93f1c6ccf4afb2ff88",
  "88f8888ff8ffffffffa0f1af88f88080fff89af88a89f8dfddff8af8ffcccffcccfcfc999ff9cfccfc9988",
  "f8f8f8f8ffffffef8af88f88ffeffeff8888f8888ff8ffffff9fbbfbccfcfccefcfff182ff8989ffddd5ff",
  "fff8ffc5cfff81f8ff898ffff188ff8390ffc180ffffffffeff2ffa3fbffafb2ffa3afff898fffffffffcf",
  "f4ff8180ff818ffff3bff39999f9ddf5f599f9ffd5dff591f9f5919ff19199f1b3b3f3d193f1ffffffff93",
  "ffffffffbfbfffffffff999ff9ffffff9fb9f99191f991bffff09ff088bffadfdff588ffffc4dff490fff4",
  "80bff0809ff0919ff1g12/ef9ff0829ff0afbfffd5dff5889fffffffff8fbfffffffff909fffffffffa8a9",
  "f8fdf5f5a8fbffe4fdf5a0f9ffa0aff0a0a9f0a1aff0e0a1f0ffffffefa3f0a2a9f0afb3ffe4f5f4a8aff0",
  "ffffffafa1f3afa1ffffa1ffffffff8889faffffff88f8ffc4ccf680f8f6ffffff9199f389f9fac08ff3ff",
  "ffffef82f2828ff2afb3ff8080f3cdcff6ffffff8fa0f3ffffff8888fff8faf888f9fafff7f7ffffffccfc",
  "f488f8f48ffff088f8f08ff0f0dff3ffffffffeff2f18af8f0aff2ff88f0f088fff2ffffffaff0f388f0f8",
  "88f0g123/0f2ff8f89fafdd5f7fcfdffc6ccf6f8f8fe919ff3f088f28180f2e080f2ffffffef82f2ffffff",
  "afbfff80f0f2888ff2ffffffffb0fff280fa80g10/898bf8dddffdffffffcdcffc88fafecfcffe898affff",
  "ffffea8af8ffffffef8af88a8af8afbaff889af8888ff8ffffff8faaf9ffffff888affff8af89f8ff8dff5",
  "f78ff8ffcfccf48ff9f4ffffff8f88f08f80f0cf80f0ffffffef82f28f88f0afbaff8fa0f0ff9ff1ffffff",
  "9fb1f18ff0f8ff80ffffc2f0afebfadfd7f59ffbffcfcef48ffaff8fcfff8fcaf88fcaf8cfc2f0ffffffef",
  "cff08fcaf0aff2ff8ff2f08fcff0ffffff9fe2f18fc2f89fd3fff0faf08ff9f8ddfdf788f8ffc4fdff80f8",
  "ff80fff08ff8f081f8f0c0f9f0ffffffeffaf092f8f0affbffc4fcf5g12/8ffff180faf9a2faffff9ff1ff",
  "ffffddf5f588fcffc4ddf480fcf4999ff980fff28384f0c08ff0ffffffff86f0828cf0bfb7ff9fa4f0888f",
  "f0ffffffefe6f78f84f88084fff99ff19f99f9ddd5f599f9ffddddf59ff9ffbbfff3999ff1999fffd991g1",
  "0/93f1bbbbf3bfb3ff9991f1dddff5ffffff9fb1f1ddd5fd9991fff083f0f88ff8fddff5fafbfffccdfcf0",
  "f9f4f08ff0f089f0f3b3f2f081f0ffffffff83fff28ff0ffb3fff1f1fff88ff1ffffffffa1f1f5d5fdf9f9",
  "ffff8ff0ff9ff9fddff5fcfffff4dff6f1fff4f08ff0f19ff1f18ff0ff8ff0ffffffff8ffff6cff5ffbg10",
  "/8aff0ffffffffaff1ff8ff8f28ffff086f0889dfaddd5f588fcffc4ccf4f5fdf5838ff0808cf0ffffffc0",
  "84f0ffffffef86f0828cffafb6ff91b5f1888ff0ffffffcfe4f5aa8cf8ffffffff96f0c88df8ffffffd9fd",
  "ffdfccf4c0fcf4c08ff0ffffffc18ff0efa7f2ffffffefcff4c29cf0efb6ffc084f0c88ff0ffffffcfa4f1",
  "c086fac084fff2e2f288e9f8ddfdfd99f9ffc4fcf488f8fcg30/eff2f082f8f0eff6ffffffff88g10/8fe8",
  "f9fffffff0e2fff0f3fff999ffddfdff89f8ffc4ccff80ffff888fff8088ff8180ffc081ffffffffefa2ff",
  "f288ffffb2ffa2a2ff999fffffffff8fafff9090ff80f0fff4c6f48889faddf5f588f9ffffffff90f8f580",
  "8ff2a2aaf29180f0c080f0g12/8288f0afb2ff8080f0888ff0ffffffcfe4f58080f8g12/8f8bf8ddd5f58a",
  "f9ffc4cdff80f9f4808ff08089f0a3a3f2c081f0ffffffeff3f2ffffffafb3ff8081f0g14/a9f99391f980",
  "81ff"]

/-- Packed bitset 23 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask23 : Nat := sunMask% [
  "fffffffffdfffff7fffffdg47/7g11/7g23/7fffffdg10/dffdffcdfdfffffffffdffffeffefffffcfffff",
  "dg11/eg14/effeg20/cffdg15/dfffffdffffefffdffdfffff5fffffdffffefffffffffdfeg12/7ffdffdg",
  "11/7g20/dg20/7g20/dff5ffdffdg13/5g15/7f7dfd7g11/7g25/dg26/dfffdfffffdfdg75/dfdg36/dfff",
  "ff5g25/cg11/7fff5g53/5g17/dg44/dfdg33/dfdg273/dffdfefff5f7fffdfffffffefffffedg32/7f6g1",
  "8/dg35/dffffddfdffdg104/cffcffdffdfff5f7fffdffffeff6g20/e7f6ffd5g10/e7f6g23/dfffffffff",
  "7fffff5ffffd5ffffeffcffeffeffd7g10/eff6ffffffdfcg11/effeffd7g23/7ffffffffdfcffdg15/7ff",
  "fff7ffffffffdffffddffff7dg17/dffff5g11/7dg52/7g29/dg11/efffffefffffdffffffffeffeg17/eg",
  "20/effcffffffffeg11/eg18/7ffdg38/7g11/7g11/7ffffffffdg20/7g25/7g17/7g15/7f7g27/7g23/7f",
  "7fff5fffffdg283/dg29/eg23/cg21/dfffffffedfedfeffffffdffdg47/7f6fffffffff7g35/7g40/eg18",
  "/7g10/e7g34/effffff7fffff7ffffcffcfffffffffdg19/ddfeg14/6g38/effeffffffffe7f7g18/dffff",
  "fdfddffdg16/7ffdff7fffffffff7f7dfdg12/7g41/5fffffdff"]

/-- Packed bitset 24 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask24 : Nat := sunMask% [
  "g15/7g53/7g11/7g23/7g40/effefffffeg17/eg14/effeg63/7g53/7g41/7g43/7g695/efff7f7g11/eff",
  "fffeg35/6g194/effeg20/e7g16/e7f6g33/7fffff7fffff7fffffffefffffeg14/eff6ffffffffeg11/ef",
  "feg27/7g29/7g49/7g11/7g53/7g147/7g53/7g67/7g17/7g15/7f7g27/7g23/7f7fff7g319/eg129/7g10",
  "6/e7g34/effffff7fffff7fffffffeg32/eg14/6g50/e7f7g132/"]

/-- Packed bitset 25 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask25 : Nat := sunMask% [
  "g15/7g53/7g11/7g91/eg135/7g41/7g289/eg453/7f7g53/7g170/eg48/7fffff7g10/e7g35/7g11/7fff",
  "feffefffffffff7g22/eg14/efff7g23/7g29/7g25/7g35/7g53/7g269/7g33/7f7g27/7g29/7g449/7g35",
  "/7g40/eg18/7g10/e7g34/effffff7fffff7ffffeffeg32/eg14/6g50/e7f7g63/7f7g15/7g41/7fffffff",
  "f"]

/-- Packed bitset 26 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask26 : Nat := sunMask% [
  "g15/7g53/7g11/7g64/eg41/effeg20/eg42/7g10/eg42/7g41/7g263/7g25/eg11/7fff7g53/7g383/7g2",
  "39/7g35/7fffff7g10/e7g35/7fffff7fffff7fffffffeg23/7ffffffffeg14/efff7g23/7g29/7fffff7g",
  "43/7g11/7g53/7g65/eg17/eg20/effeffffffffeg11/eg18/7g41/7g11/7g11/7g29/7g25/7g33/7f7g27",
  "/7g23/7f7fff7g319/eg117/7g11/7g35/7g59/7g10/e7g34/effffff7fffff7fffffffeg32/eg14/6g38/",
  "effeffffffffe7f7g132/"]

/-- Packed bitset 27 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask27 : Nat := sunMask% [
  "g15/7g53/7g11/7g64/effeg62/eg78/7g17/7g41/7g59/7f7fff7g11/7g211/eg453/7g226/eg48/7ffff",
  "f7g10/e7g35/7g11/7ffffeffeg23/6ffffffffeg14/efff7g23/7g10/eg18/7fffff7g19/7g23/7g11/7g",
  "201/7g41/7g11/7g11/7g29/7g25/7g35/7g27/7g29/7g373/eg63/7f7fffffffff7g35/7g40/eg18/7g10",
  "/e7g34/effffff7fffff7ffffeffeg32/eg14/6g38/effeffffffffe7g65/7f7g15/7g41/7ffffffff"]

/-- Packed bitset 28 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask28 : Nat := sunMask% [
  "ffeg12/7ffeg19/eg11/eg27/eff7ffffffffefeg32/eg20/effeg23/eg38/eg75/eff7fffff7ffffffffe",
  "g11/eg11/eg20/7g55/7fffff7fff7g53/7g13/eg12/eg10/eg11/efffff7fffff7g17/7g18/eg11/eg67/",
  "eg65/eg140/7g11/eg11/eg11/6g17/7ffffffeg16/7ffffffeffff7g147/7f7ffffffffeg39/effff7fff",
  "fffeg13/eg18/7g110/eg19/eg47/e7fffff7g10/eg36/7g10/e7ffffeffefffffffff7g13/effffffffef",
  "ffffffffefeffefff7g23/7ffffffffefeff7g11/7fff7fffff7g19/7eg28/7eg17/eg11/eg362/7g29/7g",
  "314/eg11/eg23/eg83/eg11/eff7ffffffffeg11/eg14/7g40/eg18/7g10/eg12/7g20/efeffffff7fffff",
  "7ffffeffeg32/eg12/7f6g38/effeffffffffe7fffff7g25/7efffffffeg11/efffffffffefe7f6g12/eff",
  "ff7ffffffeg25/effffff7fffff7ff"]

/-- Packed bitset 29 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask29 : Nat := sunMask% [
  "ffeg12/7g22/eg11/eg30/7g43/eg47/eg117/7g59/7g65/7g53/7g623/7f7g53/7g170/eg47/e7fffff7g",
  "10/eg36/7g10/e7ffffeffefffffffff7g22/eg11/effefff7g23/7g13/7g15/7g25/7g423/7g29/7g449/",
  "7g35/7g40/eg18/7g10/eg12/7g22/effffff7g10/effeg32/eg14/6g50/e7g65/7g59/7ffffffff"]

/-- Packed bitset 30 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask30 : Nat := sunMask% [
  "ffeg12/7ffeg19/eg11/eg30/7g206/eg17/eg100/7fffffffff7g53/7g26/eg83/eg359/eg152/7f7g48/",
  "effff7g170/eg47/e7fffff7g10/eg36/7g10/e7ffffeg12/7g22/eg11/eg30/7g13/7g15/7g25/7eg28/7",
  "eg17/eg374/7g29/7g434/eg14/7g35/7g40/eg29/eg33/efeg53/eg14/7g50/eg66/7g59/7fffff7ff"]

/-- Packed bitset 31 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask31 : Nat := sunMask% [
  "ffeg12/7g22/eg42/7g10/eg320/7fff7g53/7g13/eg23/eg11/efffff7fffff7g561/7f7ffffffffeg44/",
  "7g39/7g130/eg48/7fffff7g10/eg36/7g10/e7ffffeffeg23/effffffffeg14/eg27/7g10/eff7g15/7ff",
  "fff7g19/7g29/7g393/7g29/7g449/7g35/7g40/eg18/7g10/eg35/effffff7fffff7ffffeffeg32/eg12/",
  "7f6g38/effeffffffffe7g65/7g59/7ffffffff"]

/-- Packed bitset 32 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask32 : Nat := sunMask% [
  "ffeg12/7ffeg19/eg11/eg27/eff7ffffffffefeg195/eg17/eg11/eg11/eg76/7fffff7fff7g53/7g26/e",
  "g28/7fffff7g17/7g18/eg79/eg206/7g35/7g17/7g23/7g11/7g147/7f7g48/effff7ffffffeg13/eg18/",
  "7g130/eg47/e7fffff7g10/eg36/7g10/e7ffffeg12/7g22/eg11/eg30/7ffffffffefeff7g11/7fff7fff",
  "ff7g19/7eg28/7eg17/eg11/eg362/7g29/7g434/eg11/eff7ffffffffeg11/eg14/7g40/eg29/eg33/efe",
  "g66/7f7g50/effffff7g34/eg11/eg27/eg11/eg25/effffff7ffffffff"]

/-- Packed bitset 33 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask33 : Nat := sunMask% [
  "fefffcfffdfdfff5f5effcfffffcf5fffffffefffcfefff4fffefffff7f5fffffffff7f7fffdf5eg11/eef",
  "ffcfffffffffefdeg12/cdefcdfdffdfffffffefefffeeg15/efcg10/cfefcffffffefeefeg18/ceeffcff",
  "ffffdg11/eefefff5d6fffffffffdf5fffffcfffdcfffffffffcfcffff5cfffffffffc5f4ffffffffeff6f",
  "fffffffeg11/eg11/cff4ffcfcfffefcffff7g16/ddfdfff7g11/7ffffd5fffdf7f7ffddf7fdfffffffff7",
  "g32/dffffdfffffff7fffffcdffcddffffdfdff5ccffffd4fff5ffffffe6fff6cfdff4f7fff7g18/d7dff5",
  "g12/dcg10/cg12/6g11/dfdfffff5ffedg17/7fff4fffffff7fff6e5f5f4g13/7fff5eg11/edfff4ffffff",
  "eff5f7effffffffdg21/dffffd5ddf7g12/dddff7ffffffdffff7fffffffff7g20/ddfff7fffffffff7f7g",
  "253/4feffdffdfffdf7fffefdffdffcffffffffd7fffff4fffff7ffffe6f7ffffffffeff6ffffffffeg11/",
  "ddg17/6ffffe6g30/efffffffffefefffffeg10/efeffffffffefefffffffffeg23/effeg16/cfffdfdfff",
  "dff5ffcffcffdfdcg14/efcfffeff6fffff5g10/e6ffdfffffeg23/dff5ffdfffffffd5fffffefcfffffff",
  "fdff5ffffffffcff5ffffffefcfffefcffdfffefefffef4ffffffefeff6ffdff5eg11/efeff5g11/5ffcg1",
  "2/efedffdfddffdf7cffdffdg16/4cffff6effef6cffdf4ffffffeffffedffff5eg23/cffff7cfffffeffe",
  "fffffffdffffffddfdf5ccfcfff4fdf5ffffffdfdffdffffffe7fff6f7fff5ffffffffeef6d7ddf5g12/cc",
  "eff4ffffffefeef7efcfffe6cdffffffffdfddfdfff7f7ddfdffdffdg14/ddfff5fffffffdfdg11/7f7fff",
  "ff7g12/ddfffdffffffdff5fddddg10/ccffcfddffdffdff5fefffffeedfffffffff6cff7fdfff5f7fff7g",
  "19/7dff5g13/ceff5g11/7f5dffffffdffffeg11/dffffcfffff6dg10/7dffff5dffff7g23/7dg16/ceg11",
  "/efffffeffff6cg125/d6fddddg27/c6cff5ffffffeffff7g19/7fff5eg11/eceff5ffffffcfeff5c5cg10",
  "/6e6fedfffffddffffdfffffd6fef7g36/eff6f6dffff7eg11/eeg10/efeefffffffff6e6fffff7ffffddg",
  "14/dfddffffffffcfcfffdfdffffff7ffcff5g10/e6ffffddg14/dg11/cfefffdfdfffeff4g139/7ffffff",
  "feefffffffffe6efffe6effee7f7f6e6f7ffffffffeff7feffffffeg25/effff7ffffeeefff"]

/-- Packed bitset 34 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask34 : Nat := sunMask% [
  "fffffdfffdfdfff7f5fffdfffffdf7g11/dg17/5fffffffff7f7g50/dffdffdffdg83/dg25/7d7g11/5fff",
  "ffdfffddg11/dg15/ddf5g11/7g35/7g15/7g16/ddfffff7g23/7f7ffdff7g11/7g56/ddffffdffffffdff",
  "ffd5g64/ddg35/dfdfffff5fffdg21/5fffffff7fff7fdf5f7g79/dffffd7dg27/dg35/ddg269/7ffffdff",
  "dfffdf7ffffffffdffdffffffffdg12/7g19/7g20/ddg154/dfdfffdff5ffdffdffdfddg23/7fffff5g11/",
  "7g35/7g11/7fffffffdffffffffdff5g11/5ffffffffdg20/7g35/dg30/dffffddffff7dfffffdg16/5g11",
  "/7dffff5g47/7g25/dfff7fffffffdfff7ffffffffdg14/7fffff7g31/dg15/7g21/dfffff7ffffffffdg3",
  "0/dfdg11/7g20/ddg13/7g21/dfffffffff7g35/7g53/7f7g371/7f7ffdg17/dg44/7g47/7g362/"]

/-- Packed bitset 35 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask35 : Nat := sunMask% [
  "fffffffffdfffff7ffeffdfffffdg41/7ffffffffeg11/eg17/eg146/dfffffdg14/dg17/dffdffffffffe",
  "g11/eg11/eg17/eg29/dffdg20/dffffdfff7ffdff7g11/7g64/dfffefffffdg17/dfdg45/dg11/eg26/df",
  "fffffffeg22/4g11/7eff5fcg35/dg12/eg35/dffdg14/dfdfffffffffdg35/dg275/dffdfffff7fffffdf",
  "fdffdffffffffdg17/eg11/eg11/eg11/dg151/cfffffdg12/dfffffdg23/7fffff5g10/e7g35/7g11/7ff",
  "fffffcffffffffdff5g11/5ffffffffcg14/eg17/7ffffffeg11/efeffdg30/dffffddffff7cfffffdg16/",
  "4dffff7effff6cffffcffffffeffffeffffffeg29/eg23/dffff5g11/dffffffdffffdffffffeffff6ffff",
  "fdg11/6g30/effff7g21/dg14/dffdg29/dg11/7g20/dg34/eg11/7g35/7g312/dg34/5g11/7g41/dg11/7",
  "g17/edg11/dfffffdg41/eff7ffffffffeg11/eg11/eg13/e7g10/ddg28/cg18/5g10/e7g34/eg12/7g173",
  "/7g17/7g50/"]

/-- Packed bitset 36 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask36 : Nat := sunMask% [
  "fffffffffdfdfff7f5fffdg19/dfffff5fffffffff7g11/7f7g35/dg20/dffdg32/dg50/dg39/dfffffdff",
  "fddg11/dfffffdfffffffffdffdg44/dg18/7g17/dfffff7g11/7ffffd7fffdf7f7ffdff7fdfffffffff7g",
  "32/dffffdfffffff7g10/ddg11/dffffd5g16/dg47/ddg23/7g11/dfdfffff5fffdg21/5fffffff7ffffff",
  "f5f7g45/5f7g37/7g79/7g255/7ffffdffffffdf7g20/d7fffff7fffff7g40/ddg154/dfffffdff5fffffd",
  "ffdffdg23/7fffff5g11/7g32/dff5g28/dff5ffffffffdg11/dg56/dg30/dffffddffff7g23/5dffff7ff",
  "ffffdffff5g77/7fffffff7g23/7g57/7fffffff7g10/dfddfdg12/dg17/dffff5fffffffffdg11/7f7g18",
  "/ddfffdfffffffff7g21/dfffffffff7g19/7fff7fffff7f7g57/7f7g24/dffffdfffff7dg10/7fffff7df",
  "fff7g65/7g130/dddg28/7fff7g65/7f7g16/dfffffdg11/dg44/7g47/7g362/"]

/-- Packed bitset 37 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask37 : Nat := sunMask% [
  "fefffffffdfdfff5f5effcfffffcg13/dfffff5fffeg19/7fffdf5eg11/eefffdfffffffffefdg147/dg27",
  "/ddfffffffffdffdffffffffeffeffffffffeg11/eg11/dfffffcfcfffeffffff7g16/ddfdfff7g16/ddff",
  "fdf7f7ffdffffdfffffffff7g45/7fffffffffeddfffffffffdccffffdcg10/effff6dg10/7g18/dffffdg",
  "12/dcg23/eg22/eg22/6fffffff7fff6effffeg13/7fff7g30/eg35/d7fdg26/dg35/dg16/7g253/6ffffd",
  "ffffffdfffffeffffdg11/dffffff5fffff7g16/eg11/eg11/ddg17/6g67/effffffffeg35/effeg16/eff",
  "fffdffffff5fffffcfffffcg16/dffffff7fffffdg11/6g35/5g19/eg11/5g18/efcg12/efefffefefffff",
  "feffff6ffdffdeg11/effff5g11/5ffcg15/dffdffdffdf7cg22/4dffff7effef6cffdfcffffffeffffedf",
  "fff5g30/cfffffeffeg14/ddfdf5fffffff4fdffffffffdfdfffffffffe7fff6g18/d7ddf5g13/dfff7fff",
  "fffeffef7ffdfffe6g10/dffdg14/dffdg29/dg11/7g20/ddg10/dff5fffdg15/efffffdfffffdg29/dg29",
  "/dg17/dg26/eg16/cfffffeg17/ddg29/dg16/ceg17/effffeeg129/dg34/5g11/7g41/5ffffffdffff5g1",
  "4/efffdg17/dg41/eff6ffffffffeg11/eg11/efeeg10/e6g10/dg18/dg10/cg12/7fffffdg11/6ffffddg",
  "28/efffffdffffff7g139/7fffffffeefffffffffefefffffffffe7f7f6eeg10/effffeffffffeg25/efff",
  "f7ffffeeffff"]

/-- Packed bitset 38 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask38 : Nat := sunMask% [
  "ff8ffffffdfffdf5ffecfdfffdedg10/cffffddffffdg19/3ffffddffaff7ffffffffecag12/dffbfbbfff",
  "fe7g137/dg20/effffffdg13/dffffffffeg11/eg11/eg17/eg19/bg10/dfdfffddffdffffffbfffffbfdf",
  "fdf7f7f7f5f7g11/7g10/bg11/bg16/7f7fdf7bfffffffffbfbffffffffdecfffffcfffcffffffafbffcbf",
  "9ffff7fff5g19/7dff5g13/cbg22/6g22/eg17/efaffeffbff7f7fff6e7f3feffffffeffbfeb7fbf7bfbbg",
  "10/bg15/afa7ffffebffffffffbfddg17/dg16/dg10/7g17/7fff7bg16/7fffffffffdg31/7g18/affffdf",
  "dfff5fffff5g12/effff7bffffdbg11/eefff7g11/7fffffdfeg130/bf99fffdf7fffffdfffecdg10/9fff",
  "f5dfffe5f7g14/eg11/ag12/cag12/5ffff81g15/dbbfdg14/effcg12/bdbg21/efeffeffbbfdg14/bffdf",
  "fffffffeffdfffffffffbffffdfffffdg12/dfffffdg16/dffffff7fffff1g10/ebg35/5g10/e3ffffdffc",
  "bffbfffffff5g11/dffffffafcg14/cg12/efeff6bfdff5ag11/efeff5ffffffffeff5afcbfcfffbg11/df",
  "ffdfdf7edfffffffdffffffffeffffcbffff5e5fffceff9fcffffffeffbfebffff5eg30/5fffdfffbg19/7",
  "fffffffcfdfcffffffbf9ffdb5fff7e7fff4g17/6b7ddf5bfbfffffffffefbff6ffffffeffff7ffddfcf6f",
  "ffffffff7bg29/bfffffbfbg24/7ffbfbff7bff7g23/7f7ffffffffb7fffffffdffdffdfffffdg20/dffff",
  "ffffdg21/bffffdffffff7g13/dfffffffffdfdffd5g10/8fffffbg10/cfffffeg12/8ffffd9ffffdg30/b",
  "g10/cag17/effffeefffffdffcfdddfffdfffdfcfdfffecdfcg11/cfddffdffffffeefdfcg11/effddffeg",
  "12/eeffeffffffeffdffeeeffeg11/5g21/dfdg11/dg11/5g17/7fffffdfff7g13/5g11/5fff7fffff7fff",
  "ffff7bdfffdg13/cfffcg36/eff3ffb7fbf5eff7ffffffffeeg10/efeffdfffffff7e3fffffffffddg16/e",
  "eg11/cg18/5g10/e7fff7ddg28/effffcddfff6f7ffffdffefddffffdf5fffcfdg16/bfffffbffffdf7f6f",
  "4f1feg14/9bfffff7fffffffffeaffeffffffffe5fffc81feg23/dfffdfffccdffffffffafafffffbfffe7",
  "f7fee4f9fcffffffeff3feffffffaffbg22/edfdf7d5fdfeffff"]

/-- Packed bitset 39 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask39 : Nat := sunMask% [
  "ffeg12/7ffeg19/eg30/7ffffffffeg11/efeg213/eg11/eg11/eg86/7g11/7g68/eg10/eg11/eg11/7g23",
  "/7g83/eg12/effffeg137/7g297/7g50/eg11/eg26/7g43/eg141/7fffff7g10/eg36/7g10/e7fffffffeg",
  "11/7g20/eg14/eg17/7fffff7eg11/efeff7g11/7g29/7eg22/efffff7effffeeffffeffffffeg10/7eg23",
  "0/7g463/7g53/7g41/eg36/eff7fffffff7eg11/eg11/eg13/e7g40/eg18/7g10/e7g34/eg12/7g160/eff",
  "fffffffeff7feeg11/eff7ffffffffeg25/eg15/"]

/-- Packed bitset 40 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask40 : Nat := sunMask% [
  "g38/eg39/bg13/eg213/eg11/eg11/eg37/bg27/bfffffbg10/7g26/bg35/bg21/eg23/bfbffffffff7g13",
  "8/bfffffbfbg176/7g35/7g12/effff7g23/7g11/7g140/bg17/eg11/bg27/eg11/eg13/eg35/bg17/eg41",
  "/eg35/eg83/eg57/bg10/7g18/bfeg32/7bfffffag11/efeff7g11/7g29/7eg23/bffff7eg17/efffffbg5",
  "53/eg51/eg13/efffffffffeg70/7g53/7g18/bg59/efffffbg17/eg11/eg55/eg29/eg35/eg68/7g92/ef",
  "ffffffffbfag27/eg11/ag25/eg15/"]

/-- Packed bitset 41 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask41 : Nat := sunMask% [
  "fffffffffdfffff5fffefdfffffdg47/dfffff7fffffffffeg13/dg149/dg27/dg22/eg11/eg11/eg17/eg",
  "30/dfdg22/dffff7f7g17/7g45/7g21/decfffffcfffcffffffeffffcffdffffffff7g20/dg16/cg23/eg2",
  "2/eg17/efeffefffff7f7fff6g19/7fff7g30/efeg18/dg17/dg45/7fff7g17/7g41/7g23/dg11/7g17/7g",
  "23/7g11/7g145/dg12/eg16/5ffffe7g16/eg11/eg12/dg18/eg75/effffeg32/eg36/dfffffdg23/7g53/",
  "5g10/eg20/5g11/dffffffffcg14/eg12/effff6ffdffdeg11/effff5g11/5efcg18/dfffffdf7efffffff",
  "fdg13/cfffff7effffeg12/effffefffff5g59/7fffffffcfdfcffffffffdffdg11/6g19/7ddf5g29/7ffd",
  "ffff6g73/7g11/7g23/7f7g29/dg20/dg35/dg35/dg28/cfffffeg12/effffddg46/ceg22/eeg164/dg11/",
  "7g23/dfff7g13/5g11/5g23/dg17/eg36/eff7fffffff5fff7ffffffffeg11/efeffdffffffffeg10/dg30",
  "/cg30/7ffffddg28/efffffdffff6g141/dfffffffccfffffffffefefffffffffe7f7feg12/eff7fefffff",
  "feg25/effdf7dffffeffff"]

/-- Packed bitset 42 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask42 : Nat := sunMask% [
  "g38/cfffffdg29/dg17/eg23/eg189/eg11/eg11/eg73/dg93/eg25/dg29/dg111/eg41/efeg395/eg21/e",
  "g17/eg11/eg13/eg17/eg113/eg173/cg35/dfffeg11/efeg15/efcg27/eg29/eg17/eg331/dg71/dg435/",
  "eg35/efeg11/eg29/eg11/cg35/dg29/efffffdg155/eg11/efffffffffeg17/eg11/eg25/eg15/"]

/-- Packed bitset 43 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask43 : Nat := sunMask% [
  "ffffff5df55557f555fff55dffffff55f55555f55d55f555f7f7fffffffff7ff77f7f7775ffdd577ff775d",
  "f5f555ff77g12/77ff77fff777dfdffd5d5555555f55f5555d7777ff55d555ffffffdd55557777ffffffff",
  "f777777ff777g10/775f5555555ff5d5555555d555f77f7777f777ddffff5d575555f555f555fddddddfff",
  "ffffffdddd5555f5ff77g17/777555dd577ff7f5df7555f5f55d5d55755f5557f7f7777f777ffffff5dd55",
  "f55d555f55f5d77f7ff555555f7777fddddddf777g10/7777ffffff555dd577ff77dd555f7f5f55f777775",
  "5d555777f777ff777dddffd5d5755d55755f5575f5557df55575d77777f555f577f77fffffffff7777777f",
  "f77f55fdd77ff77fd5775dddfddd5f755dddfddffffff77f777ddfffd5df5f55f7575fd757dddfdfffd757",
  "5fdfdfd55f5757777g10/777g13/77fff7fd7575fffffff5757555f57577ff7777ff77ffffff7fff7f777f",
  "7ff77f7f77ffff77ff7fffffff777f7f777g10/77f7f77ff7f777fff7fff7f7f7f7f777f7ff77f7f77ff7f",
  "77ff7ff7ff7ffdffffff7777fd5d55fd555dfd55dfff5755fd555dfd5f55ff7g11/7777fff777fffff7fff",
  "f77fd5555ff7f77ff5555ffd555fffff7fff7f7ffffff5df5f55df5f5fff5ff55f5ff55f5f555f5fd55f5f",
  "577f7fffffffff7f7f7fff7f755fdf577fff7ffffffd5fff5f5f5f575fdf5ffffff77f7f7ddfffd5d55555",
  "55555f55f5d555fdf55557555555d7777777777fffffffff777777ff777555dd577ff775f5555ffffffd55",
  "555g12/77f777dfdfff5f5575575575g12/5755755f55fd5755757777g17/777575df777ff7f5f57755fff",
  "75d7557557d575g12/dfffff5f755557f555f7755d5775ff777777ffffff5775557777fffffffff7777777",
  "f77757fdd777fff75ff755577fd5dff55557f555g18/5fffd5555555f5f55d7555df5555555f555d555555",
  "7777fffffffff7777777f777555ddffffffffddddf55ff55d5755555d5dff77f7ff7f777ddfffd5df5f555",
  "f5fff5fffd77f7fff7f5f5ffffff77fff777f7fffffffff7f7f777fff755fff7ffffff5df5f555fff5d5fd",
  "f555f5f777fff777f7ffffffff7f77ff77777ff7777f7777ff7777777777ffffffff7777fffffffff77777",
  "77f777777ff777ff777f7777fffffff7777777f7777f7f7f77f777ffffff5fd5f55555f5f5f5fd555dff77",
  "77f7555ffd5555f57777fffffffff7f7f777f7f7777ff7f7fff7ddfdfd555ff5dd57f5fffffff77ff777f7",
  "ffdfdfffdfdfdfdfdfddffdffddfdfdfdfdfdfdfdffdg30/dfdfdg13/dfdfdddfdfdg25/7f7777fffffff5",
  "7d5d5575df5575555575dd557575g13/77f77f7f777f57dd577ff77df7555f77f77fff555fffffff77ff77",
  "7f777fddffdfd5555f557f5f7777ff555dffffffff5557dfffffffff7fffffffff777f7f7f777f55dd5f7f",
  "f7ffd57ddf77f77f5757df5d5f5ff7f77fff7f7ffffff5d5555f5f557f5f55d5555ff7755f5f55f5f5d555",
  "577f7g10/77777ff77fd55ddff7ff777d55f5555f55ff7777f5d555777f77g12/5f555d5d555fff555d5d5",
  "7df5d557d5d555d5df55dg14/7f7f7ff77f5d5dfdfffffffdfddd5f5f5fdd55fd5dd57f7f7f7f7ff77fdfd",
  "fff5f57f55f55f5ffddfd5f55ffdfddfd5f55ff5f55f77ff7g10/77ff7ff7f75f5df57ffff75f55f55f5ff",
  "5ff77f75fd5f57f7ff77ff7f7fdfffdddfdfd55ff55f5f55f55f5dfd5f7f555f55dffffff77g11/7f77f77",
  "f77755fdd57ffff7ddfddd55ff55d5f5555df55577g130/"]

/-- Packed bitset 44 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask44 : Nat := sunMask% [
  "g15/7g33/7f7fffffffff7fff7ffffff5ffffdffffff5dfff5ddg16/7ffff7fff7f7g120/dg14/7fff57ff",
  "ffdfdg10/dfffdf5g27/d5g10/ddffffdfdg12/5ffff7ffff7f7g17/7fffdfffff7f7g21/7f7g10/77ffff",
  "ffffd5ffff7fffffdddg15/dfdfff777fff7ff7fffffffdfffffffff7fff5g27/77ff7fffffffff7f7f777",
  "fff7fffffdfffffffdfff5ddfffdffffffdffffdffffff77f7g17/7fffdffffddfdfffffffffdffff5ff7f",
  "777g13/7g14/7ffff7fffff7g12/5ff5f777fffffffff7g14/7g27/7f7fff7g12/77fff77fffff7ffff7ff",
  "fff7f7g22/7g154/75f5g14/7ff7f777f7g20/77ffff7ffff7g18/7ffdf5ffffff77f7f7g14/77fff77fff",
  "777g11/dfff7f77f777f7fffffffff7f7ff7ff7ff77ffff7fffffffdg27/77fff7dfdg11/77g20/dfdfffd",
  "fdfff7ff7g17/7ff7fffff7fffff5f5g18/5g38/7ff7g17/7ff7ff7g11/7f77ff7f77g10/77g10/7ffffff",
  "7ff7f7g38/dfffffffffdfffffdf5ff5g14/7ff7ffffffdg13/dfffdffff5ffffffffdfffff7ffffffff7d",
  "g18/dg22/7ffff77ff7g11/7f77ffff7fdg10/5ffff5fdfff5ffffffdffdff7ffff77ff7g16/77ffffffff",
  "7777g20/77f7g10/77f7ffffff77ffff7g23/7ffff77f7ffff7g41/ddfff7f77f777f7fffffffff7f7f777",
  "f7f777fffffffff7ddfffddddff5g13/77ff777f7ffffdg21/dfdg45/dg17/dffffdg43/7fffff5f5fffff",
  "ffffdfffffffffdg13/7fffff7fffff5g15/dg19/7fffff7f7fffffffdffffffff7g11/5g35/7ff7fffff7",
  "g14/5ffdg14/dff7ff7ff7g21/7g31/d7g13/77f77ff7fff7fffffffff7g21/5f77f7ff7g30/dfdg11/dff",
  "fdg47/dfdg166/5ffff5ff5g20/77g11/7f7ff77f7f7ddffff7g12/dfff7g12/77g130/"]

/-- Packed bitset 45 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask45 : Nat := sunMask% [
  "g15/7g49/7ffffff5ffffdffffffdffff5ddg16/7ffff7g126/dg18/7fffffdg12/dfffdfdg27/dg11/dff",
  "fffdfdg17/7g24/7fffffffff7f7g35/7ffffffffdfffff7fffffdg23/7g30/7g27/7g13/7f7f77ffff7ff",
  "fffdg11/7fdg15/dg27/7fffffffffdg11/dffff5ffff7g15/7g14/7ffff7g18/5ff5f7g74/7g23/7g177/",
  "75f5g44/7g10/7g21/df7g37/7g35/7g58/dfdg33/dfdfffdfdg39/dfdg57/7ff7g38/7ff7ff7g29/7g61/",
  "dff7g14/7g23/dg23/7g51/7ffff7g15/7f7fffff7g12/dffff7fdg10/dffdfffffff7g248/dg69/dg17/d",
  "g48/7fffffdg11/dg23/7g27/dg44/7g11/5g35/7ff7g20/dffdg17/7g59/dg21/7g37/7ff7ff7g30/dfdg",
  "11/dfffdg216/7ffffdff5g33/7f7fffff7g21/dg148/"]

/-- Packed bitset 46 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask46 : Nat := sunMask% [
  "g15/7g35/7g13/7g24/ddg16/7ffff7g145/5fffffdfdg10/dfffdfdg45/dfdg17/7g28/dfffff7f7g35/7",
  "g75/5g27/7g13/7f7f77ffff7g18/ddfffdffffffdffffdg27/7fffdffffdffdfffffffffdffffdfffff77",
  "g13/7g14/7ffff7g18/5ff5f7g54/7g19/7fff7g11/7g186/dfdg77/dg29/7fff7fffff7g16/7ffff777f7",
  "fffffffff7f7ff7ff7g52/dg33/dfdfffdfdg60/dg38/7ff7g20/7ff7g11/7f7fff7f7g30/7ff7g40/dg17",
  "/dff7g14/7ff7g38/dfffff7g28/dg22/7ffff77ff7g11/7f7fffff7g30/dg10/7g20/7fffffffff77g22/",
  "77g12/7ff7g12/7g23/7ffff77f7g46/ddfff7ffff777f7g11/7f77ff7f7g11/7ffffffdddffdg13/77ff7",
  "ffffffffdg87/dffffdg43/7fffff5f7fffffffffdfffffffffdg13/7g72/7g11/5g35/7ff7fffff7g35/7",
  "fffff7g53/dg14/77f77ff7g37/77f7ff7g30/dfdg11/dfffdg216/7ffffdff5g21/7g11/7f7fffff7f7g1",
  "9/dg17/7g130/"]

/-- Packed bitset 47 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask47 : Nat := sunMask% [
  "g65/7g24/ddg16/7ffff7g126/dg37/dg51/dfdg135/7g58/7g18/77fff7g19/dg65/dffffdffff7g30/7f",
  "fff7g18/7ffff7g79/7g219/7g35/7g18/7ffff7g26/7fffff7g17/dfff7g23/7g67/7g63/7g107/7g35/7",
  "g53/dfffffffdg17/7g27/dg19/7fffffffffdg46/7g17/7fffff7g19/dg42/7g63/7g23/7ffff77f7g131",
  "/dg87/dg48/7g17/dg23/7fffff7g66/7g47/7ff7g41/7g59/dg18/7g41/7f7g47/dfffdg47/dfdg166/7g",
  "46/77fff7ffffff7g12/dg16/7g131/"]

/-- Packed bitset 48 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask48 : Nat := sunMask% [
  "ffffff5df5f5fff7f7fffdfdg12/5ffdfd5ffff5fff7g13/7fff7f75ffdf57ffff7ffffff5dg16/7ffff7f",
  "ff7f7dfdffddf57f5f77ff7f57ffd7f7g15/dfdffff7g11/777f7g17/7ffffffdfdffdffffff5ff7f5ff7f",
  "f777fff7ddfffffff7f7f7f7f7f57dfdfdddg10/ddfd5fdff5g21/7ff777ff777g10/5f5ff5ffffff5ff5f",
  "57f7ff777f7f7ffffff5dd5fffffffff57ffd77g11/7f7ffdffffdf7f7g11/7ffffffff555dfd77g10/7f7",
  "fffffffff5fdffd777fff7ff7ffdffffd5df7f5f7f7f7f5ffffd5g10/7ff7ff5ffff7g13/7f7f777fff7f7",
  "fffdg12/ddfffdffffffdffffdffffff77f7f7ddfffd5df5f5fff7fffdfdfddffdg11/dfddffffd77g13/7",
  "g14/77fff7g18/5ff5f577fff7g19/7fffff77fff77g16/7fffff77g11/77ffff7fffff77fff7g11/7f7g2",
  "2/7g244/ddffff5d7fffff77fff57fff557fffffffff5775ff7fffff77f7fffffffff777ff7ff7ffffffff",
  "77g46/7f77ffff77g20/7f77ff7g26/7ff7f7fff7g11/7g11/7ff7g14/dfffff5f75f5ffffffff7dffdffd",
  "g20/7ff7g10/77f7fff7f75ffff77ffff7ffffffdffff5ffffff5ff5f5g18/7ffff5f77ff7f7fdfd755fff",
  "ffffff7f5dfdffdff5g14/7ff777ffff7f5dg14/7dfff5ffffff7fddfff77ffff7fff7ffffff5ff5f5fff7",
  "fff7fffdf7g16/7ffff77ff7fffffffff7f7f777fff757fff7g17/5ffffffdff5f777fff77ff7g15/777ff",
  "f7ffff77g11/77fffffffff77f7g20/777ff777fff7g18/7ff7f7ff7fff77f7ffffffff5fd5f5fffffff5f",
  "dfd555dffffffff575ffd5fdff577f7fffffffff7f7f777f7f7777ffff7fff7ffffffdd5ff5g13/77ff777",
  "f7ffdfdfffdfdg14/ddg11/dfdffdg30/dfdg15/dffffdg43/57dfff57dfffffffff777fffffff5g13/77g",
  "10/57ff5fffff7ffffffff7ff7g13/77ff7f7f7f7g126/5d57fff7f7g21/75fffffffff7g13/77f7ffffff",
  "f7fffffffff7ffffff7f7ff7ffffffffdff7777ff7g12/5f57ffff77ffff7fff5g11/5f5fffdg23/7ff7ff",
  "ff5g15/7f7g11/dfff7fffff7ff7g123/dffffddfdfff7fffff5fdffdffdffffffffd7f5fffffffff7g22/",
  "dffdg15/dg10/dff5f7f7g130/"]

/-- Packed bitset 49 in the quad geo5r10pos z certificate. -/
noncomputable def certificateQuadGeo5R10PosZMask49 : Nat := sunMask% [
  "g15/7fffffffdg18/5ffff5fff7g13/7fff7f7g18/ddg16/7g146/7fff5fdfffdddg10/dfff5fdg33/7g11",
  "/dfdfffffffff5ff5ff7f7fff77g23/dfffff7g23/7f7g11/7g50/7ff7g21/5ffffd5g21/7g13/7f7f77g2",
  "3/ddfffdffffffdffffdffffff77f7g17/7fffdfdfddffdg14/dffffd77g13/7g14/7ffff7g18/5ff5f57g",
  "35/77g16/7fffff7g13/7g15/7g296/7fff5fffff7g16/7fffff77f7fffffffff7f7ff7ff7ffffffff7g20",
  "9/7ff7g10/77f7fff7f7ffffff7g23/7ff7g40/5g17/dff7g14/7ff7g38/ddffff7ffffffff7g23/dg18/7",
  "ffff77g16/7fffff7g30/dfffff7fffff7g19/7fffffffff77g22/77g28/7ffff7g18/7ffff7ff7fff77g2",
  "8/55g10/dfdfff5fdff577f7fffffffff7f7f77ff7f7g11/7g25/77fff77f7ffffdg20/dg66/dffffdg43/",
  "5fffff7g21/dg13/7g53/7g186/77f7g41/77f7g33/dg13/dfffdg216/5fdffdffdg21/7g41/dg10/dff5f",
  "7f7g130/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R10PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo5R10PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo5R10PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo5R10PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R10PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo5R10PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo5R10PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo5R10PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo5R10PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo5R10PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo5R10PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo5R10PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo5R10PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo5R10PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo5R10PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo5R10PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo5R10PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo5R10PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo5R10PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo5R10PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo5R10PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo5R10PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo5R10PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo5R10PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo5R10PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo5R10PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo5R10PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo5R10PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo5R10PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo5R10PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo5R10PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo5R10PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo5R10PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo5R10PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo5R10PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo5R10PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo5R10PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo5R10PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo5R10PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo5R10PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo5R10PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo5R10PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo5R10PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo5R10PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo5R10PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo5R10PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo5R10PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo5R10PosZMask47
private noncomputable def m48 : Nat := (sunMask% ["g2880/"])
private noncomputable def m49 : Nat := certificateQuadGeo5R10PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo5R10PosZMask49
private noncomputable def m51 : Nat := (sunMask% ["g2880/"])
private noncomputable def m52 : Nat := (sunMask% ["g2880/"])
private noncomputable def m53 : Nat := (sunMask% ["g2880/"])
private noncomputable def m54 : Nat := (sunMask% ["g2880/"])
private noncomputable def m55 : Nat := (sunMask% ["g2880/"])
private noncomputable def m56 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [33844, 76154, 23947, 43513, 47244, 7314, 76, 24027, 18401, 105840, 63936, 84614, 100446, 68887,
    212312, 33196, 18884, 106063, 36037, 18699, 302, 46488, 33864, 142310, 83738, 53990, 27422,
    47467, 76521, 275017, 111238, 87312, 47543, 92453, 8470, 100501, 200181, 27463, 18910, 171438,
    127494, 127020, 100752, 119895, 53897, 169470, 151035, 255512, 88102, 149218, 144299, 121543,
    193398, 54645, 113661, 189364, 36267, 139850, 19126, 54780, 108170, 64578, 48368, 113726,
    45498, 69655, 36126, 106343, 48240, 19705, 48387, 64735, 911, 176404, 64930, 94670, 100909,
    142135, 83790, 48552, 212339, 10852, 65405, 41388, 8430, 8443, 1295, 221995, 19908, 194851,
    48452, 142785, 79379, 106231, 242070, 113805, 112173, 10776, 168963, 222179, 79815, 33249,
    55821, 74477, 181100, 189157, 1663, 27911, 36892, 2197, 55580, 120819, 108287, 55642, 9278,
    83820, 206627, 101435, 28381, 71042, 9249, 200425, 84751, 151937, 212418, 174939, 149471,
    49310, 101651, 190273, 84829, 102764, 99810, 242339, 214479, 168982, 131956, 100270, 3328,
    96795, 11205, 2604, 33318, 114400, 156960, 156380, 106885, 210007, 87235, 189295, 10349,
    136817, 282264, 11314, 21830, 176952, 243199, 161848, 65936, 102392, 45890, 195736, 189900,
    129258, 110123, 10436, 44666, 77695, 57261, 69952, 136165, 190324, 172175, 212259, 66990,
    12684, 223539, 4237, 142947, 120114, 165579, 86141, 86146, 22230, 214925, 11745, 50552, 67173,
    145600, 160040, 149573, 194260, 12003, 12018, 69451, 122634, 200727, 190488, 102122, 11079,
    227034, 155643, 172764, 44412, 114769, 2543, 166458, 145776, 159981, 80383, 49533, 50314,
    134242, 188315, 96438, 190295, 102237, 3403, 110061, 135997, 35671, 102317, 150772, 102849,
    50835, 46116, 190859, 206830, 228592, 90126, 129052, 57097, 250207, 58194, 2803, 90206,
    113144, 57282, 25425, 80551, 80205, 97030, 222502, 2941, 37944, 33346, 136252, 266274, 149740,
    102950, 26538, 42714, 127938, 49728, 133444, 292404, 284711, 51022, 14580, 249919, 284477,
    248292, 87908, 187755, 123731, 272825, 224147, 238526, 281954, 103218, 216410, 75725, 170738,
    155116, 244945, 86771, 239092, 60528, 170773, 231774, 285383, 255685, 202029, 249299, 272172,
    170836, 178337, 81753, 103404, 253076, 250531, 123937, 221108, 120177, 191597, 146933, 198566,
    25872, 111762, 111783, 224367, 263894, 15178, 39305, 277777, 67754, 234266, 190029, 61277,
    147095, 236376, 280862, 265596, 130735, 81911, 61388, 270407, 253120, 143393, 153460, 213353,
    256742, 282649, 193020, 107295, 249108, 267651, 15521, 281795, 221623, 243841, 251782, 62569,
    160861, 284835, 206228, 244666, 73437, 62674, 160324, 156566, 182739, 172422, 91529, 279268,
    62717, 167658, 182779, 262387, 17121, 234800, 209256, 267433, 251868, 254490, 35205, 189686,
    171277, 192399, 84553, 148602, 83203, 259489, 217980, 125299, 279384, 143813, 221811, 254323,
    172579, 148696, 281270, 175435, 278605, 94261, 197202, 70555, 259580, 73462, 108951, 125514,
    95773, 274508, 113307, 17642, 203368, 98331, 45392, 192498, 74015, 174775, 277732, 262668,
    276252, 76086, 244421, 255447, 83458, 139385, 187271, 76442, 228517, 183594, 209674, 291186,
    188183, 143944, 245775, 241997, 263331, 139636, 274069]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [18330, 26150, 180194, 63812, 204271, 7284, 23935, 47251, 68829, 23906, 139872, 53869, 45676,
    43709, 85566, 7499, 36000, 180240, 71518, 118272, 88034, 119877, 24037, 54427, 188218, 63982,
    74036, 71523, 96000, 279, 100669, 180277, 43075, 29824, 92533, 64864, 92409, 189637, 194831,
    69160, 317, 8628, 112838, 180352, 183685, 34014, 145053, 108076, 64178, 33576, 203804, 33656,
    182986, 169754, 120583, 204414, 181065, 109872, 76773, 964, 206360, 92467, 119940, 150243,
    30357, 77434, 106210, 1373, 28057, 94848, 1255, 100832, 188788, 118526, 164247, 25469, 8597,
    851, 24531, 27353, 106157, 69074, 43993, 1342, 127184, 161243, 1673, 125799, 169415, 211237,
    200502, 190709, 55226, 140577, 37042, 206519, 69457, 12049, 194284, 69512, 195720, 25309,
    57841, 96313, 127795, 37827, 58691, 72596, 177164, 210938, 41737, 110078, 30041, 126504,
    77665, 4222, 72679, 34353, 75390, 28248, 11550, 145220, 21089, 46983, 177369, 72813, 57606,
    142433, 21176, 95419, 109248, 191466, 193752, 78062, 121107, 5626, 236164, 245046, 231098,
    130509, 22930, 237482, 249388, 61086, 185764, 130648, 133517, 266364, 5981, 275695, 224626,
    78220, 175729, 224656, 88647, 147292, 6196, 244524, 202994, 221682, 88686, 176006, 143876,
    17879, 228503, 95847, 209648, 18067]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [29625, 74666, 18786, 176199, 214246, 63912, 64104, 164814, 134365, 176229, 33926, 85529, 24115,
    200253, 47726, 36346, 66321, 149376, 120565, 92657, 192649, 142155, 131804, 76584, 69715,
    76869, 188812, 187554, 75049, 56756, 77522, 12091, 274518, 79978, 41490, 96553, 102369,
    102901, 72753, 225377, 222912, 291288, 39603, 153481]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [176199, 18786, 18628, 214246, 53946, 63912, 24003, 134365, 83670, 30295, 19403, 200253, 200091,
    206416, 33926, 85529, 92657, 70919, 48967, 41310, 76481, 120565, 8160, 164814, 192649, 1406,
    25086, 131804, 76584, 31244, 76869, 113870, 50634, 192695, 79978, 233344, 41490, 102369,
    160008, 102901, 238662, 58444, 107046, 222912, 103061, 266868, 60828]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [29623, 74666, 18786, 127069, 214246, 88714, 64104, 176229, 71142, 19403, 24962, 25086, 70917,
    36346, 33926, 149376, 204442, 120565, 24225, 70800, 192649, 142155, 76584, 19246, 77341,
    249060, 109163, 75309, 76869, 75049, 65685, 56756, 21542, 12091, 192695, 187630, 47062, 72753,
    225377, 113417, 51070, 291288, 99717]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [53775, 18628, 88714, 47613, 164814, 134365, 41310, 30295, 19403, 92657, 25086, 33926, 66321,
    149376, 120567, 8160, 24225, 192649, 131804, 76584, 70917, 19246, 77341, 249060, 109163,
    69715, 76869, 188812, 65685, 56756, 12091, 192695, 233344, 102369, 187630, 21945, 238662,
    266868, 51070, 60828, 187815, 254743, 230835, 99717]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [26150, 63812, 204271, 47251, 23906, 105822, 139872, 83670, 45676, 53869, 47390, 88034, 180240,
    18628, 41310, 85505, 43709, 71523, 27245, 85529, 71518, 118272, 54427, 18834, 63982, 216535,
    53946, 351, 47574, 36000, 25062, 100611, 33656, 100572, 180277, 43079, 164814, 31625, 139764,
    134365, 88824, 139784, 203804, 92409, 76481, 194827, 183826, 181273, 192623, 92533, 120567,
    24003, 108066, 1406, 964, 36240, 166314, 64864, 145053, 331, 851, 181065, 109872, 19403,
    70919, 200303, 151050, 151726, 71643, 77434, 24531, 1373, 151733, 100832, 150257, 152184,
    119940, 79468, 41588, 8597, 27353, 19530, 27426, 70975, 48083, 111659, 144384, 43993, 131804,
    71874, 101952, 188788, 28364, 200502, 118526, 156389, 37042, 107751, 113870, 9809, 140229,
    274628, 11032, 252840, 119870, 89968, 49579, 37820, 28728, 189986, 67025, 243216, 233245,
    107046, 54800, 24225, 135301, 76773, 1255, 1342, 36535, 169415, 48427, 31244, 69715, 74751,
    20053, 65685, 87663, 57773, 89866, 112970, 195720, 79978, 122523, 206292, 249854, 145670,
    12141, 50220, 106838, 66736, 168002, 145361, 89377, 72475, 50383, 102217, 37226, 21729,
    140709, 3464, 127795, 58691, 93977, 128546, 102369, 169866, 4218, 72679, 160008, 12511, 75390,
    200963, 12588, 12605, 25485, 21010, 226045, 136668, 57504, 95419, 266868, 78062, 73091,
    282555, 146701, 205716, 152940, 293185, 252627, 115886, 118721, 5412, 231098, 60828, 249388,
    283473, 173966, 267045, 266364, 84359, 254743, 147292, 291044, 6196, 51911, 91437, 243890,
    213824, 163028, 245427, 276813, 276515, 245933, 255361, 174675, 164183, 179998, 209648,
    143905, 53506, 244078]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [180194, 35378, 35863, 27165, 7284, 176207, 7499, 18786, 74412, 68829, 63912, 100602, 112838,
    206416, 189637, 29699, 317, 71137, 181109, 200253, 223371, 119877, 389, 96000, 74036, 200091,
    92467, 100669, 164247, 106210, 54298, 34014, 54658, 190709, 120583, 56705, 79512, 25309,
    57841, 110078, 126504, 77665, 183408, 58444, 103061, 123684, 22930, 185764, 265022, 78220,
    244524, 88686, 228503]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [43, 18330, 35378, 214865, 27165, 53775, 176207, 83727, 63912, 112838, 27650, 206424, 189637,
    222368, 68829, 64214, 54029, 181117, 174864, 119877, 64303, 7662, 92467, 106042, 71137, 54298,
    34014, 48945, 120583, 49871, 176856, 223388, 44186, 220283, 79512, 57841, 3412, 144471,
    247531, 183408, 51034, 236282, 243022, 91765]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [18330, 35909, 7284, 53775, 68829, 71545, 85566, 47613, 19035, 112838, 189637, 7499, 279, 85611,
    64214, 96000, 36355, 200253, 34014, 8624, 92467, 106157, 55021, 76869, 119877, 150243, 30357,
    74036, 106210, 135246, 192649, 182986, 77341, 136352, 55529, 190709, 120579, 21486, 206519,
    37096, 25309, 57841, 96313, 80107, 212676, 110078, 72813, 21176, 191466, 51070, 5626, 236164,
    226275, 88647, 244524, 87267, 88686, 99717]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [18330, 35909, 53775, 27165, 83727, 24173, 24087, 27650, 85567, 47613, 19035, 189636, 113326,
    222368, 142356, 198436, 85611, 64214, 7662, 71137, 181117, 174864, 204661, 200091, 92467,
    106042, 189833, 77341, 120579, 32853, 182986, 65210, 176856, 21486, 44186, 220283, 122451,
    25309, 3412, 80107, 247531, 183408, 35680, 142234, 10531, 21176, 133517, 226275, 182247,
    99717]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [18330, 7284, 47251, 74666, 35909, 68829, 29623, 139872, 88034, 53869, 85505, 43075, 85566,
    127069, 85776, 88714, 78720, 35966, 24037, 63982, 74036, 108076, 71545, 47449, 47613, 29824,
    105925, 108129, 78780, 43598, 126841, 33656, 180277, 96000, 203804, 160615, 119877, 190395,
    150243, 369, 76773, 8833, 31625, 139764, 19403, 24962, 229661, 194831, 180352, 64864, 27353,
    55021, 188712, 92533, 69160, 64178, 77434, 24393, 43993, 34014, 19246, 33926, 120579, 24222,
    1207, 94848, 181065, 1255, 25086, 964, 73629, 111979, 206519, 24531, 106210, 135246, 26710,
    24225, 28057, 125829, 94339, 48083, 100703, 109872, 100794, 1342, 140104, 19300, 36626,
    136352, 1673, 190709, 118526, 205248, 149376, 169754, 76869, 34202, 9295, 65685, 107751,
    56756, 161367, 194901, 69512, 25309, 177453, 2762, 112344, 4222, 34353, 175665, 28860, 85304,
    181341, 204442, 106207, 48163, 8735, 70800, 127184, 76584, 70917, 77341, 249060, 109407,
    109163, 200502, 48482, 214448, 48736, 188984, 37096, 109976, 25254, 69457, 181735, 86195,
    12091, 150911, 129152, 56344, 203836, 96313, 44533, 77568, 31923, 37820, 127795, 37827, 89507,
    28728, 20851, 136525, 41737, 2711, 238602, 126040, 187630, 93100, 145826, 77679, 96937,
    114700, 75390, 21945, 28248, 114512, 177205, 97008, 184363, 12642, 219080, 57504, 96648,
    78518, 72813, 21176, 22656, 191466, 266868, 185305, 203963, 130239, 51439, 189573, 123862,
    116025, 236164, 276666, 238413, 60805, 231102, 141246, 216015, 130698, 116352, 78625, 219589,
    5997, 116480, 224626, 175729, 147292, 121278, 51877, 217880, 202994, 221682, 88686, 176006,
    214776, 17366, 278909, 278164, 117970, 141600, 17879, 228503, 95847, 209648, 285969, 253746,
    230835, 18067, 99717, 53536, 105671, 35323]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26150, 180194, 47278, 63812, 23935, 63888, 204271, 23906, 63910, 64104, 71523, 100669, 188218,
    47015, 85770, 183685, 180240, 176229, 43967, 463, 8922, 36346, 204412, 92467, 75049, 135935,
    189637, 8597, 1373, 55743, 37042, 72679, 57606, 249388, 224656, 87277, 225077]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [63812, 23935, 204271, 23906, 41310, 180240, 71523, 36000, 92409, 100526, 35475, 85182, 183685,
    279, 36355, 19035, 189637, 1373, 204414, 43738, 20053, 197542, 58691, 120567, 8597, 19530,
    8160, 194783, 92467, 69715, 65210, 37042, 12049, 122523, 80496, 233344, 172007, 218394, 2748,
    20952, 218341, 72679, 66939, 25471, 21010, 189994, 145220, 57606, 142433, 95419, 109248,
    121107, 249388, 133517, 224656, 87277, 197028, 117836, 248864, 94584]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47278, 23935, 63888, 188218, 188520, 63910, 71523, 100669, 54388, 53802, 47015, 204496, 109484,
    35475, 204412, 8004, 93791, 176229, 203648, 7516, 43967, 36355, 463, 85182, 218278, 8922,
    85770, 189637, 100473, 19035, 206243, 27926, 118550, 279, 8597, 19509, 190247, 79139, 69074,
    144425, 65210, 75049, 140064, 135935, 211087, 120062, 218341, 24871, 189994, 126078, 22163,
    220461, 126107, 57606, 121107, 194531, 249388, 198587, 255592, 224656, 87277, 63658]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63888, 188520, 63910, 35892, 139740, 64214, 47015, 54388, 92807, 204496, 85182, 47721, 8004,
    111253, 100473, 7516, 206243, 35475, 36355, 463, 93791, 8922, 194373, 197542, 992, 1373, 8160,
    71142, 142155, 194783, 144425, 55252, 65210, 243212, 75049, 211087, 79883, 152001, 175025,
    80496, 24871, 66939, 189994, 86127, 84718, 121107, 158166, 249388, 255592, 224656, 83293,
    143905, 63658]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [18330, 53775, 47251, 35909, 23906, 46785, 41310, 100526, 139740, 88714, 85776, 85567, 85611,
    35966, 64214, 108066, 203804, 33658, 96000, 47613, 638, 93791, 111253, 43598, 135134, 163721,
    92409, 64383, 7599, 76773, 161243, 139764, 19403, 43738, 31625, 25086, 194783, 36355, 32859,
    182986, 188712, 30357, 64599, 24531, 69257, 964, 200303, 19137, 65210, 49841, 120579, 8160,
    180459, 109872, 220009, 77341, 118526, 69715, 79468, 243212, 49180, 206615, 992, 26710, 24225,
    64772, 48024, 55210, 2249, 205248, 210582, 76869, 21329, 34202, 65685, 266673, 274628, 11032,
    129160, 69512, 25309, 175025, 28728, 44632, 20851, 4222, 72679, 12511, 114700, 145220, 67025,
    135595, 181341, 242843, 122588, 31816, 1373, 19530, 135246, 54800, 144384, 106157, 48304,
    70917, 144425, 48411, 200502, 48476, 19939, 140577, 37096, 87649, 25250, 79883, 150911,
    152001, 173472, 11043, 125879, 206292, 80107, 129369, 37820, 80496, 233344, 93977, 49697,
    122314, 94927, 218394, 2748, 2766, 42658, 20952, 187630, 24871, 93100, 212355, 206070, 42902,
    136157, 75390, 21968, 200963, 66939, 226045, 177205, 12642, 86127, 216596, 142234, 98850,
    109825, 77791, 131753, 72805, 21163, 22656, 244164, 266868, 194524, 51070, 121107, 130239,
    173966, 226704, 266364, 130755, 226275, 39580, 249048, 51877, 6196, 178815, 88686, 199332,
    63041, 63061, 110774, 68512, 278610, 148828, 205645, 163481, 280703, 154337, 240033, 94584,
    95847, 143905, 99717, 53536, 244078, 165915, 293783]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63812, 204271, 45676, 7284, 139872, 85505, 83670, 53869, 47390, 71523, 78720, 88034, 18834,
    63982, 43075, 142105, 120567, 24037, 85182, 183826, 180240, 35475, 145053, 119877, 30295,
    92533, 180277, 1207, 69074, 8833, 64864, 66321, 27353, 106210, 24222, 8735, 164814, 43993,
    131804, 34014, 55021, 19246, 92467, 166314, 101952, 190709, 107751, 206519, 85304, 8597,
    77434, 28057, 8624, 180352, 136352, 149376, 21486, 48736, 20053, 37042, 86195, 127795, 58691,
    212676, 177156, 136525, 41737, 102369, 28240, 57504, 96648, 10568, 142433, 21176, 114736,
    191466, 236164, 60828, 249388, 133517, 5997, 116480, 224626, 147292, 87267, 214776, 159443,
    117836, 278164, 248864, 258094, 209648]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63812, 26150, 204271, 45676, 139872, 83670, 24173, 47390, 105822, 53869, 85505, 18628, 18834,
    63982, 43059, 53946, 35462, 183826, 43079, 142356, 189636, 118309, 257362, 180240, 113326,
    106042, 189833, 204661, 120567, 181117, 79165, 174864, 166314, 66321, 198971, 83727, 24003,
    981, 27353, 1342, 101952, 21486, 37042, 107751, 154736, 140414, 70975, 48083, 164814, 135301,
    128787, 20053, 155463, 113870, 88995, 101992, 194901, 122451, 79979, 122523, 37226, 89968,
    73814, 12358, 102369, 35680, 243216, 10531, 57504, 150526, 109245, 67129, 10568, 142433,
    21176, 15119, 233558, 147292, 291044, 153920, 182247, 174675, 92080, 180051, 42791, 159752]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [188520, 7284, 85505, 27165, 43075, 24173, 190395, 78720, 88034, 7516, 63910, 18834, 63982,
    126841, 24037, 85182, 105925, 78780, 100473, 142105, 113326, 204496, 35475, 92807, 35462,
    47721, 180277, 47449, 30295, 27353, 55021, 180352, 106207, 106210, 24222, 1207, 100703,
    113495, 43993, 1342, 34014, 190709, 21486, 188984, 106696, 107751, 108479, 88995, 85304,
    84718, 134884, 133208, 28057, 1240, 8735, 24393, 70800, 100811, 127184, 76584, 85836, 111979,
    128787, 48490, 198971, 101179, 66370, 181694, 65258, 48736, 56756, 206519, 189490, 194901,
    86195, 79979, 136525, 41737, 2711, 77679, 194957, 96937, 28248, 97008, 28879, 96648, 10568,
    142433, 21176, 204934, 158166, 191611, 236164, 141246, 158391, 255613, 224626, 147292, 117970,
    180051, 274057]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26150, 204271, 111617, 27165, 83670, 24173, 18834, 43059, 63910, 78720, 43079, 126841, 35462,
    24037, 118309, 142105, 85182, 183826, 189833, 190395, 134884, 88060, 113326, 651, 79165,
    83727, 120567, 174864, 180352, 43116, 27353, 69264, 8452, 85742, 177402, 198971, 231419,
    106696, 107751, 199568, 122523, 177156, 155673, 11766, 84718, 140414, 133208, 1207, 70975,
    48083, 8735, 164814, 33530, 131804, 100987, 181694, 21486, 65258, 48736, 165428, 94825, 88995,
    101992, 56756, 189490, 79979, 89968, 169727, 214365, 136525, 41737, 119188, 129465, 233757,
    10531, 83932, 145515, 150526, 96648, 10568, 247426, 39158, 191611, 173875, 273294, 182247,
    174675, 141695, 63577, 183130, 42791, 139651]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [18330, 23947, 53775, 26150, 214865, 23906, 87331, 63912, 35924, 73527, 83727, 203655, 100503,
    113326, 43079, 53897, 77051, 30345, 45676, 189636, 120490, 7599, 85567, 212312, 53992, 78828,
    200052, 106063, 142310, 83732, 24036, 118309, 64214, 18801, 84614, 18628, 83670, 18939, 47613,
    638, 109458, 74099, 30792, 42423, 78417, 161264, 150382, 71613, 210538, 27490, 257092, 7891,
    259991, 183826, 26370, 142356, 19530, 140414, 992, 70975, 24654, 76824, 33530, 180459, 83950,
    27540, 47078, 257362, 981, 36126, 54029, 111659, 144384, 32859, 88090, 70919, 100909, 270964,
    151458, 194827, 135193, 77445, 183293, 214278, 76797, 200303, 54551, 139798, 31567, 65405,
    48083, 181117, 211513, 134503, 19626, 73745, 8160, 25039, 54800, 76260, 181273, 189833,
    228587, 1373, 109872, 33611, 194390, 31492, 174864, 134484, 19403, 131804, 72349, 135452,
    128787, 2266, 172530, 48476, 65228, 34156, 3174, 109660, 164616, 101968, 190507, 9882, 181654,
    79620, 161496, 65490, 131605, 76234, 106595, 101952, 169596, 142785, 69715, 113817, 135497,
    200011, 133981, 211039, 9563, 211593, 164843, 79440, 128755, 56274, 56812, 206871, 114257,
    28205, 200727, 122451, 112970, 89968, 49579, 180593, 94416, 173449, 66896, 42902, 136157,
    21943, 200963, 85264, 44282, 25591, 222498, 67044, 65043, 161379, 55084, 156662, 131845,
    278206, 175510, 160030, 220365, 240213, 19903, 57672, 150257, 189504, 200488, 10776, 140591,
    133854, 10132, 250951, 19805, 21381, 195597, 2438, 109693, 65703, 274628, 56777, 10916,
    197618, 194439, 197549, 92902, 11018, 152001, 149588, 113392, 120009, 89283, 11032, 155635,
    73814, 204634, 20781, 21729, 41697, 135997, 58652, 149497, 227144, 37820, 129390, 121038,
    173436, 129424, 2748, 2766, 212201, 183043, 20952, 37377, 169866, 57183, 89653, 57310, 172175,
    70096, 169935, 90327, 84108, 10531, 66102, 109839, 2937, 152157, 94187, 238012, 90363, 13134,
    57559, 155673, 11774, 242843, 160109, 125892, 214388, 165235, 242310, 19939, 55991, 32895,
    120505, 2398, 87620, 246118, 19988, 172066, 49180, 168963, 65685, 199568, 29886, 176632,
    113870, 101992, 246450, 169761, 28473, 34527, 31951, 49605, 10334, 28717, 164211, 11314,
    93977, 21826, 42604, 44632, 96539, 218394, 247531, 46116, 102369, 12467, 180641, 122422,
    97007, 218305, 226048, 166422, 233757, 204472, 142234, 98850, 37944, 150526, 110902, 93857,
    31816, 25643, 122219, 121995, 21486, 101558, 194039, 44186, 94825, 106254, 151937, 112244,
    281669, 2690, 112334, 93055, 112367, 72679, 10451, 183408, 106993, 12511, 96936, 28796, 67025,
    155555, 187676, 4299, 78553, 240238, 211848, 269342, 233827, 80763, 170159, 266292, 166536,
    90572, 122994, 211107, 285311, 273691, 229564, 212879, 270283, 217034, 288355, 44966, 99418,
    277288, 146245, 123086, 238753, 266777, 22402, 133405, 180702, 28984, 262342, 285673, 170555,
    207464, 236005, 260992, 288933, 244877, 170579, 270239, 206102, 180748, 97734, 165634, 180758,
    166935, 14192, 132191, 22539, 201768, 95574, 155766, 67579, 84942, 262376, 170727, 137692,
    137744, 243417, 81402, 279610, 244164, 198520, 243459, 178290, 128305, 282555, 185333, 240676,
    146701, 205718, 267591, 103171, 229032, 260413, 130176, 123841, 210217, 219933, 290413,
    221049, 204975, 115991, 39158, 51590, 246369, 248411, 213239, 15119, 130486, 108747, 111502,
    130602, 178635, 256207, 249425, 247791, 208235, 279362, 185877, 255111, 153285, 210781,
    280862, 202243, 290555, 84359, 81961, 237577, 130743, 216253, 147230, 120470]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [153460, 213353, 39580, 107265, 187874, 275262, 76943, 15521, 291044, 25981, 241579, 61500,
    31044, 202392, 239168, 278738, 147345, 104082, 78256, 29222, 15778, 15799, 116608, 273315,
    227797, 249609, 208675, 141347, 189343, 39865, 6605, 275774, 280653, 116944, 138342, 257311,
    244224, 133594, 250709, 174318, 124726, 259959, 247182, 186430, 109427, 215429, 167390,
    188029, 217699, 16541, 124786, 276293, 230451, 271969, 104822, 138519, 138605, 138648, 218988,
    153668, 260558, 68253, 148121, 124954, 43383, 31308, 237914, 125025, 245360, 192089, 229311,
    238051, 254535, 259427, 246023, 226612, 186738, 287570, 270515, 62569, 257961, 284584, 292027,
    62616, 148236, 91481, 160324, 70504, 250857, 17025, 278065, 172422, 284429, 40527, 241949,
    117741, 17418, 290644, 182247, 203289, 286335, 63234, 91924, 174675, 92073, 267103, 92080,
    68605, 276816, 282738, 222898, 179935, 280703, 154308, 63516, 291186]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [76154, 43, 193362, 18393, 27165, 63812, 43513, 180265, 47251, 35909, 105822, 204271, 71518,
    24027, 105844, 193387, 64161, 69062, 92409, 18834, 7485, 46488, 183190, 150235, 47390, 76481,
    64036, 76521, 64063, 180240, 85647, 18699, 53946, 108066, 128703, 63936, 27650, 120567, 24003,
    73635, 169470, 54717, 121543, 121921, 47823, 64070, 69655, 222368, 54613, 198436, 18884,
    27422, 47467, 30300, 71137, 64459, 48368, 182505, 206424, 204661, 8430, 1295, 25062, 112151,
    1406, 31629, 152184, 64735, 911, 851, 41388, 7662, 54298, 214303, 113726, 10627, 56534,
    113805, 48552, 99810, 129018, 214479, 195720, 79978, 33061, 122523, 227034, 3395, 2664, 87235,
    3480, 247411, 71643, 24531, 151733, 24225, 106343, 77032, 189157, 113673, 19107, 1471, 85001,
    55063, 55101, 267212, 98747, 73664, 222198, 56555, 71018, 181679, 194851, 48452, 108287,
    169617, 21329, 120583, 220283, 155463, 183020, 80307, 154736, 88995, 140686, 101651, 79512,
    200749, 190295, 3412, 190838, 189295, 142659, 140312, 161848, 109543, 26836, 90112, 128546,
    58194, 45890, 110123, 37442, 66874, 25625, 31593, 210067, 58903, 272651, 207196, 233933,
    252065, 204840, 175462, 5469, 249336, 173875, 236282, 15178, 249393, 158463, 221254, 270407,
    143393, 174087, 213383, 233294, 23124, 267651, 147292, 6196, 288981, 244666, 285503, 171288,
    187035, 17395, 179552, 281270]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32757, 68829, 7314, 71523, 106, 180277, 33196, 64127, 351, 54227, 142154, 102764, 189142,
    192649, 83790, 89052, 151784, 107751, 9809, 140229, 37226, 112285, 75223, 150772, 266804,
    163974, 243022, 91765]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [32757, 18346, 68829, 69544, 35462, 47244, 47269, 106, 64127, 351, 8063, 85504, 100473, 33196,
    317, 89082, 189142, 25044, 180416, 142154, 122049, 206615, 206524, 112285, 75223, 91765]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32757, 35462, 47244, 69544, 7314, 85611, 351, 614, 100473, 33196, 197443, 48240, 220266, 89052,
    206615, 107751, 140229, 160040, 150772, 228592, 134261, 266804, 123278, 91765]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [32757, 68829, 35462, 69544, 47244, 64127, 85611, 317, 8063, 100473, 89082, 1961, 106211, 25044,
    142154, 45498, 220266, 122049, 206615, 206524, 199596, 150772, 134261, 95280, 35083, 91765,
    165123]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [32757, 76154, 41, 18393, 27165, 69544, 68829, 131358, 47244, 7356, 71518, 105822, 64036, 87311,
    47269, 64127, 180240, 43594, 246103, 71668, 266, 181480, 35462, 64161, 85647, 150235, 189698,
    8063, 193387, 113161, 76481, 169470, 85504, 53779, 92409, 100453, 43652, 176209, 128703, 317,
    233209, 25062, 30417, 118398, 18884, 35429, 30300, 43165, 54613, 54717, 267212, 181449, 911,
    1961, 7662, 192649, 19729, 76217, 31629, 144141, 10627, 98747, 106211, 8430, 151733, 877,
    27311, 25044, 71137, 87351, 181058, 77034, 142154, 65426, 1471, 55063, 135368, 66236, 184172,
    122049, 89082, 135860, 206615, 220281, 183020, 20084, 206524, 152255, 25293, 206799, 199596,
    99814, 195720, 33061, 190838, 210007, 247411, 58678, 28740, 140312, 26836, 3682, 43248, 45890,
    134261, 95280, 66874, 136704, 77760, 201003, 24925, 31978, 210077, 58903, 272651, 207196,
    277695, 175462, 212973, 257508, 123484, 284674, 160977, 146522, 81279, 166965, 35083, 277862,
    250845, 244666, 148245, 87287, 40600, 165123]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [63812, 18346, 24027, 193362, 106, 64063, 18834, 108066, 189142, 8597, 180416, 70768, 155461,
    101651, 80070, 171288, 213976, 63165]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [70610, 106, 64063, 27406, 200366, 24527, 7451, 35419, 70768, 47894, 18346, 108066, 54458,
    189142, 180416, 140117, 101651, 194049, 22463, 201750, 269624, 213976]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [24027, 74657, 193362, 64063, 35419, 100473, 108066, 70768, 55101, 101651, 79883, 3395, 194049,
    150772, 62694, 171288, 17395]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [70610, 24527, 68959, 35419, 54458, 74657, 70768, 181634, 73783, 168552, 168393, 194049, 42614,
    42652, 136130, 22162, 3814, 22463, 268272, 269624, 171288]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [76154, 27165, 47244, 47251, 111617, 24027, 131344, 35909, 69544, 76760, 24173, 111253, 64036,
    78362, 24129, 43594, 35462, 105840, 100526, 85776, 85131, 46488, 92409, 87309, 85611, 18699,
    651, 76521, 127020, 135134, 88060, 100473, 197443, 169470, 64599, 87351, 47823, 108066, 94670,
    76773, 43116, 8452, 45498, 30417, 79165, 182986, 85742, 911, 92496, 19107, 183917, 19137,
    120579, 204661, 71643, 41388, 71804, 8430, 84971, 1295, 48240, 88862, 135086, 161243, 259667,
    65210, 198971, 55640, 24531, 69257, 106157, 113726, 48387, 964, 54717, 27862, 268094, 144957,
    77341, 106231, 106885, 64735, 19542, 85001, 55063, 55101, 85991, 98747, 220266, 216140,
    248006, 210593, 168552, 1663, 144425, 145032, 27911, 177402, 2249, 108287, 86060, 48552,
    206615, 79883, 49468, 190488, 199588, 173472, 79979, 129369, 75390, 136654, 97030, 127938,
    27311, 24225, 64930, 135330, 235521, 85852, 10674, 20472, 71042, 214434, 212418, 136462,
    88995, 174939, 87471, 258682, 56886, 122523, 190295, 31675, 218371, 72550, 56981, 72588,
    122183, 3550, 58714, 11333, 161848, 109551, 133186, 93100, 189896, 10436, 44666, 229836,
    114700, 177205, 129465, 216596, 12684, 65332, 223547, 67129, 112380, 77760, 26532, 145551,
    44331, 136724, 177369, 24925, 190879, 50552, 56523, 210077, 157121, 261101, 173607, 123019,
    136991, 214811, 252622, 25736, 204840, 182377, 123278, 212997, 252311, 226563, 137482, 207651,
    279573, 160991, 284891, 5093, 137677, 81295, 133444, 14602, 287545, 170836, 211121, 81712,
    236977, 103404, 191611, 193773, 141237, 286588, 245117, 158463, 67754, 103668, 147095, 236376,
    15360, 67832, 226704, 81911, 266364, 75862, 130755, 61388, 143393, 226275, 282649, 23124,
    251782, 288981, 108878, 171288, 273294, 252017, 139385, 118078, 94584, 143905]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [33844, 43513, 63812, 76, 204271, 18401, 105822, 7314, 46785, 180240, 18834, 193398, 63936,
    36000, 119895, 139784, 53946, 47467, 120567, 64070, 76273, 121543, 18884, 27422, 76481, 33196,
    302, 134911, 30300, 7662, 106343, 1406, 31629, 94742, 194851, 79379, 139764, 24003, 851,
    64772, 48368, 83790, 55210, 65583, 154736, 101651, 160040, 149573, 102046, 200749, 227034,
    3480, 247411, 282264, 49697, 122314, 134261, 162118, 66990, 243216, 72805, 67173, 249919,
    201941, 123937, 221108, 173875, 283477, 67812, 249108, 267651, 6196, 244666, 187271, 76442]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 18393, 43513, 74657, 64161, 204271, 64063, 193387, 18834, 232906, 105822, 7356, 46799,
    120567, 317, 63936, 53946, 76481, 54458, 35419, 176327, 69020, 121543, 189698, 47467, 71668,
    113691, 206424, 100453, 18884, 27422, 7662, 128703, 144111, 10627, 1961, 77032, 100800,
    142154, 70768, 31629, 212518, 267212, 226002, 101180, 134261, 24003, 877, 182996, 1406, 45699,
    189157, 113673, 198436, 140117, 66236, 95987, 55128, 233764, 242070, 49871, 89082, 183020,
    154736, 9799, 10882, 101651, 102046, 200749, 3412, 165179, 3480, 247411, 95280, 212363, 66874,
    120665, 232921, 201003, 2971, 267817, 272651, 240286, 257508, 30701, 185310, 249807, 213209,
    173875, 236259, 61393, 233294, 267651, 6196, 250845, 86903, 40602]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [33844, 43513, 76, 142105, 105884, 18401, 139740, 7314, 78720, 35966, 35419, 46785, 63936,
    190395, 18834, 100752, 85182, 47467, 134884, 121543, 18884, 120567, 188712, 24351, 136772,
    79379, 302, 1961, 45699, 194859, 226002, 76869, 101651, 108594, 33196, 139764, 220038, 181634,
    64772, 1240, 106343, 100987, 19908, 55210, 252530, 49841, 41694, 34202, 223162, 160040,
    149573, 282264, 49697, 122314, 177156, 35680, 66990, 4237, 72805, 84718, 2971, 22656, 249919,
    178337, 221108, 173875, 283473, 289857, 244666, 162983, 91764, 246246, 279385, 76442, 154337,
    240033]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [74657, 109099, 7356, 105884, 205224, 36000, 96011, 232906, 78720, 100453, 120567, 46785, 53946,
    134884, 210841, 76481, 206424, 118398, 134911, 100800, 54458, 84625, 35419, 204496, 33196,
    113691, 85771, 141845, 18527, 220038, 1961, 7662, 64772, 54585, 79072, 144111, 212518, 101180,
    302, 181634, 8868, 48208, 54298, 106366, 34108, 31629, 267212, 133224, 55128, 233764, 12036,
    34498, 114482, 134261, 72805, 64385, 1205, 877, 1240, 182997, 1406, 45699, 42509, 128703,
    98778, 66236, 96210, 37626, 76246, 55210, 252530, 242070, 41694, 44083, 92579, 160054, 108594,
    99794, 57840, 12390, 156813, 122331, 140312, 2891, 194954, 95280, 212363, 76892, 162118,
    243216, 145515, 232921, 152353, 84704, 2971, 219551, 195075, 252065, 184970, 276959, 257508,
    30701, 115725, 178345, 181993, 103651, 253102, 61393, 283373, 233294, 61443, 99598, 165864,
    105210, 87287, 63144, 139455]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [27165, 45759, 47244, 18364, 45424, 18393, 74657, 131344, 69544, 43594, 7356, 108093, 46799,
    128, 36000, 76474, 105835, 85776, 35973, 78362, 53779, 205224, 189698, 64161, 76481, 35462,
    317, 105844, 64032, 43652, 182413, 100473, 96011, 24357, 100453, 87309, 68839, 651, 182301,
    35419, 85611, 134911, 150235, 70657, 35429, 54064, 69020, 18527, 18979, 8091, 85504, 30417,
    54458, 194769, 181058, 85771, 8514, 118398, 232906, 1240, 85753, 79165, 19636, 183917, 19137,
    92611, 45498, 69217, 113691, 98692, 19216, 205378, 43116, 84625, 7662, 877, 87351, 100800,
    189157, 135086, 31535, 132934, 200459, 204661, 1961, 27311, 182996, 54298, 1326, 113673, 8507,
    70768, 31629, 267212, 86022, 55236, 36559, 242070, 200673, 1804, 28153, 232539, 247411,
    207026, 220038, 8868, 1406, 45699, 142154, 27850, 8349, 1483, 211230, 98778, 95987, 259667,
    73783, 168552, 181679, 36892, 77341, 226002, 74049, 171518, 20441, 86060, 55640, 10120, 56641,
    127747, 27805, 128998, 177012, 144997, 87645, 183020, 20084, 10882, 79883, 34498, 106885,
    31679, 243171, 140312, 172900, 211928, 200876, 134261, 95280, 120665, 195767, 102886, 141990,
    43304, 199627, 232921, 64385, 181634, 48139, 54585, 106366, 66236, 55873, 55128, 45922, 10674,
    45939, 152184, 2190, 177406, 48526, 101467, 49871, 45953, 79399, 20532, 200931, 161582,
    151784, 122049, 89082, 206615, 25224, 92579, 37096, 48837, 151974, 92823, 84765, 121722,
    87471, 102046, 106828, 99794, 199596, 200749, 214478, 56886, 57840, 258995, 211444, 218371,
    56981, 165179, 194049, 156813, 3550, 72621, 184405, 122331, 58714, 109551, 131688, 136083,
    251130, 238655, 198494, 260971, 3682, 43248, 93100, 44670, 212363, 229836, 26884, 66874,
    220327, 77395, 145477, 97030, 89740, 149717, 65332, 243216, 127311, 3814, 22208, 28264,
    132709, 24925, 50531, 151847, 3895, 106490, 33363, 35746, 49752, 210077, 267817, 195924,
    277695, 216217, 22463, 75594, 212997, 38514, 222893, 266852, 129851, 129880, 257508, 195107,
    123484, 279569, 268272, 160977, 269624, 81279, 81295, 30701, 155903, 185310, 207827, 152917,
    220980, 283976, 178345, 130414, 81712, 191611, 171733, 199369, 193773, 236280, 119539, 158432,
    196574, 156540, 247544, 86874, 253102, 185900, 196621, 153264, 277020, 260475, 67830, 238363,
    253220, 291740, 39850, 240459, 61913, 131079, 131099, 16594, 131165, 82820, 288592, 254553,
    35083, 277864, 99598, 286702, 279229, 251798, 250845, 148245, 62694, 87287, 171288, 17395,
    179552, 259489, 40602, 273292, 165123, 40887]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [32757, 76154, 41, 111617, 68829, 47251, 24027, 111253, 71668, 105822, 100526, 8063, 64127,
    193387, 85647, 53946, 128703, 18699, 108066, 911, 25062, 169470, 10627, 92409, 64599, 106211,
    77034, 161243, 55063, 211086, 49468, 190295, 3412, 58678, 26836, 145437, 184337, 201003,
    272651, 284674, 166965, 148199]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [32757, 63799, 41, 70610, 68829, 105822, 47269, 193379, 35396, 85647, 71668, 113161, 35475,
    7296, 23866, 7413, 263771, 64127, 192649, 87199, 10627, 911, 106211, 1205, 68959, 25062, 935,
    48269, 8452, 77034, 48388, 8539, 1471, 85006, 144141, 211086, 42615, 26836, 96923, 34393,
    201003, 200898, 260268, 212973, 282498, 284674, 166965, 104610, 124779, 82875, 126492, 148199]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [76154, 47251, 111617, 7296, 23866, 111253, 35909, 92409, 24173, 210841, 46480, 134884, 176386,
    192580, 85131, 182856, 85742, 204496, 188957, 118370, 131577, 94656, 263771, 210575, 141845,
    65210, 64772, 48269, 76773, 27518, 210593, 9068, 144425, 162042, 235288, 41388, 1205, 182427,
    69257, 79194, 161243, 55063, 145032, 9476, 252530, 20598, 122132, 203811, 263831, 42615,
    211046, 2891, 96986, 127938, 72805, 183440, 184970, 292823, 137482, 282498, 284674, 254291,
    60291, 165864, 94253, 63144]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27, 63799, 41, 76146, 47251, 105822, 111617, 71668, 68829, 182856, 23866, 204496, 118370, 7296,
    263771, 180264, 192580, 28042, 46927, 1205, 192649, 36416, 85006, 10627, 9068, 36496, 176732,
    9476, 42615, 2891, 201003, 260268, 282498, 166965]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [33844, 76154, 7304, 7314, 46785, 18401, 63910, 105840, 35892, 35909, 53802, 18656, 142105,
    139740, 78720, 100501, 190395, 181434, 160570, 45453, 36017, 35475, 64214, 369, 46488, 24129,
    233209, 53978, 111253, 100526, 85182, 192598, 47721, 257092, 47613, 206243, 43738, 127069,
    78891, 64383, 88714, 204496, 85631, 154562, 92453, 93791, 35991, 26312, 228591, 18884, 183921,
    31625, 96000, 180352, 188712, 54553, 24684, 19246, 214316, 223371, 36240, 139764, 24531,
    106157, 25086, 55021, 64385, 106207, 19509, 19542, 24393, 33943, 27839, 92807, 33990, 109886,
    189864, 108120, 70800, 36355, 1342, 31492, 94656, 11860, 101113, 48490, 106231, 171969, 981,
    64599, 71647, 133208, 65397, 1295, 181100, 125829, 169596, 36657, 108287, 10062, 65210,
    198971, 55271, 10087, 101461, 41694, 32993, 34202, 65258, 88960, 96194, 214448, 165436, 80306,
    151937, 8735, 144384, 100985, 48304, 964, 144425, 267259, 36892, 19908, 2190, 26746, 101435,
    205248, 55580, 79722, 128737, 140591, 49213, 65013, 9278, 48736, 33020, 79815, 79488, 42477,
    142133, 1207, 24654, 221995, 149376, 3158, 181694, 9295, 26710, 49275, 101651, 11984, 12036,
    69512, 206292, 205975, 204342, 174968, 131956, 30930, 225810, 37751, 89363, 114414, 215198,
    175894, 102317, 72604, 156813, 49697, 122314, 119407, 94927, 102849, 229847, 228592, 4195,
    112344, 24871, 140332, 134455, 57197, 111016, 114700, 102864, 11508, 177466, 28248, 25511,
    219080, 12674, 223539, 4237, 102586, 257191, 41449, 244774, 107062, 102610, 28918, 133862,
    87663, 109976, 258983, 154619, 211087, 181735, 198330, 199562, 102122, 84036, 129160, 73680,
    205239, 11112, 242083, 215120, 154772, 233637, 111368, 2511, 226758, 84840, 154645, 86258,
    50299, 145691, 134242, 80433, 155661, 2613, 31675, 72550, 21746, 89450, 189295, 12379, 42626,
    101800, 112334, 58720, 170030, 129052, 65940, 194460, 126040, 66836, 187630, 47106, 212363,
    77695, 96937, 102446, 2916, 3786, 119188, 206070, 89705, 42902, 75390, 156858, 83887, 175665,
    66939, 44735, 22015, 37902, 226022, 102925, 43277, 122404, 249898, 90249, 28860, 190324,
    189994, 187655, 229258, 189917, 142234, 83932, 215694, 136252, 77414, 99237, 155572, 142947,
    67129, 201004, 4253, 10568, 77791, 72310, 57559, 72813, 287204, 133444, 50968, 14527, 259226,
    266868, 249857, 110224, 130143, 227399, 284460, 203963, 231678, 282395, 60322, 199500, 121107,
    203972, 257568, 146814, 271573, 263846, 51224, 202006, 275094, 222948, 81656, 244973, 231774,
    237420, 230087, 14806, 265104, 250513, 282587, 158211, 128560, 30123, 14980, 289330, 244647,
    283110, 111762, 121646, 211309, 247544, 226225, 255592, 124182, 282638, 67832, 103714, 266360,
    279619, 61337, 263785, 208348, 51745, 238296, 270407, 232023, 153383, 107295, 15506, 275287,
    15570, 221623, 117443, 243841, 221674, 271179, 117505, 182185, 234710, 165864, 105210, 282321,
    110738, 199332, 193544, 154052, 289104, 53119, 248742, 259472, 274968, 271744, 171259, 154265,
    40527, 17366, 160359, 217980, 87065, 17501, 267924, 117777, 167812, 63234, 91944, 17569,
    98303, 205193, 289148, 274391, 179768, 277732, 262668, 256316, 255415, 163481, 83414, 118007,
    273533, 164183, 76442, 172493, 289385, 154320, 265493, 289155, 95847, 276048, 244683, 228573,
    180051, 291200, 95875, 73493, 142095, 209741, 23792, 259661, 139597, 163690, 98598, 273607]
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [18330, 47244, 188520, 23947, 76, 74666, 63888, 24027, 85505, 100446, 126841, 88034, 43075,
    41313, 47015, 106063, 7516, 150243, 85566, 302, 142306, 33656, 47449, 119877, 181449, 8004,
    33864, 113161, 230979, 203648, 181464, 100473, 180405, 163721, 109484, 7719, 26370, 24037,
    76773, 54335, 88102, 149218, 1255, 33926, 83738, 54388, 24962, 119895, 160615, 8318, 106210,
    48282, 118422, 127494, 19256, 54780, 35584, 108076, 64772, 194783, 72102, 34014, 8922, 74897,
    194373, 141957, 33196, 48163, 85923, 194831, 111979, 233775, 149425, 36726, 135884, 216183,
    189210, 8443, 100703, 192633, 119926, 113491, 43993, 113726, 100811, 75097, 2197, 184230,
    127086, 194880, 168963, 188984, 79800, 26665, 55821, 56756, 183429, 12642, 22163, 144375,
    181341, 36126, 8405, 48240, 100792, 43945, 142155, 96156, 100909, 77341, 249060, 101340,
    76869, 101179, 9231, 200425, 55769, 144330, 140229, 74477, 145600, 56782, 149573, 21542,
    69451, 163895, 114257, 69457, 11005, 150911, 160079, 89969, 90060, 120062, 37820, 136042,
    72588, 206830, 156992, 195736, 77679, 172849, 203868, 173449, 21945, 44719, 155347, 177205,
    97008, 37944, 58768, 149740, 102950, 58484, 120114, 152353, 84718, 204442, 50552, 120693,
    22656, 133436, 182669, 108719, 170836, 238413, 60805, 60982, 195270, 287462, 275206, 187826,
    150962, 193020, 175729, 174152, 276749, 206228, 155308, 244666, 164551, 143813, 117970, 92250,
    143923, 276072, 105671, 98556, 112772, 35323]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [47278, 85492, 7284, 68829, 41274, 84614, 176229, 139872, 18699, 43625, 69160, 85776, 41244,
    53897, 64178, 63982, 74036, 65026, 108170, 26545, 218278, 46808, 8833, 27286, 27353, 19705,
    176539, 73629, 27911, 242070, 19989, 9789, 106885, 8867, 24548, 94848, 190247, 79139, 94715,
    229661, 151454, 54645, 136352, 151892, 71042, 21455, 9249, 75049, 92655, 135935, 206519,
    12003, 122634, 77568, 28728, 114512, 57606, 191466, 130239, 244198, 51533, 282145, 234723,
    214776, 46452, 236882, 244421, 18067, 245775, 63658, 263331]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [27165, 43513, 7284, 83704, 84614, 63936, 53897, 18699, 108170, 85776, 27422, 218278, 212312,
    64178, 63982, 41388, 27353, 151440, 27911, 133826, 242070, 21455, 183995, 107751, 108479,
    106885, 992, 45498, 94715, 229661, 54645, 26385, 27903, 113805, 243212, 206519, 12003, 12018,
    28728, 44666, 102431, 114512, 184363, 86127, 266274, 78518, 165579, 26532, 214925, 112392,
    130239, 244198, 62569, 46452, 197202, 228503, 244421, 18067, 263331, 139636]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [180194, 27165, 18337, 47278, 85492, 7284, 204260, 7377, 176229, 41274, 139872, 24173, 113202,
    43625, 35420, 151697, 65026, 74036, 218278, 31478, 64178, 70711, 168492, 88912, 19989, 164823,
    56317, 1021, 26545, 190247, 94715, 176539, 100676, 43116, 21455, 92655, 12663, 78518, 95367,
    130239, 76014, 234723, 219687, 236890, 244421, 63658, 287727, 141762, 279787]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [7265]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [18330, 47244, 23947, 27165, 63902, 76, 23914, 47251, 24027, 85776, 126841, 24173, 43079, 302,
    33658, 85611, 163721, 100473, 183826, 218278, 26370, 24037, 108170, 83738, 135134, 161243,
    27540, 76773, 35584, 19137, 43116, 127494, 194783, 88060, 33196, 180459, 79165, 139850,
    200488, 64772, 113726, 75097, 183389, 184230, 55640, 20623, 56756, 108076, 220038, 27311,
    54800, 134231, 64930, 32859, 182986, 118370, 79468, 48704, 106696, 134884, 992, 69257, 1021,
    54029, 45498, 27911, 77341, 252530, 71042, 49180, 79800, 65685, 183995, 108479, 122065,
    150911, 190488, 56886, 106885, 177156, 72679, 12642, 102950, 152353, 48240, 48387, 9231,
    145600, 11043, 214479, 274525, 79979, 218371, 37820, 80496, 58122, 90126, 133186, 212246,
    189896, 200876, 44666, 164239, 102431, 26906, 127628, 96953, 177205, 177348, 86127, 102538,
    140849, 232923, 149740, 26532, 95366, 84718, 50552, 22656, 207856, 170836, 170872, 250531,
    187785, 149978, 250024, 286588, 67754, 235359, 130673, 246866, 241447, 84359, 130755, 39580,
    277864, 62577, 206228, 291995, 244666, 16998, 29419, 63061, 168848, 143813, 163260, 197178,
    98216, 205182, 45392, 205645, 267103, 76086, 291660, 240033, 83511, 63577, 99717, 292715,
    187399, 98556, 42791, 188207, 144021, 35323, 193203, 125730, 139651, 144082, 265072]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [188520, 43513, 74666, 85505, 63936, 106063, 47015, 88034, 142306, 84614, 113326, 7599, 7516,
    27490, 31364, 119877, 212312, 33603, 149218, 27422, 119895, 77327, 53897, 47449, 53990, 18699,
    41388, 8004, 151440, 88102, 160615, 8318, 101179, 911, 119926, 19256, 188984, 10436, 266274,
    181341, 64735, 100703, 192633, 113491, 100811, 19403, 100909, 26385, 85836, 111979, 133826,
    194880, 242070, 76869, 21329, 243212, 149425, 26657, 55821, 74477, 12003, 12018, 79883,
    282264, 28728, 190859, 77679, 136157, 97008, 165579, 214925, 130239, 238413, 236376, 193020,
    276749, 62569, 63041, 83293, 117970, 244421, 92250, 263331, 139636, 274057]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [7265]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [7265]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [7265]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [7265]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [7265]
private theorem eq55 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [7265]
private theorem eq56 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,3,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,1,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,3,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,1,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,-1,2) (1,1,0) R10.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 23 dirs19 dirs23 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo5.R10.PosZ
