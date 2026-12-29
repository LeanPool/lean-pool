/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R10Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R10.PosZ
/-- Packed bitset 0 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask0 : Nat := sunMask% [
  "f7d75fffff5ff7ff5dffdfdff7ffdff7d57dffdddffffffff7f77fffd57ff7ff7fffdddfffd55dfffffff7",
  "f5fdffd55dg12/7557d55d7fff555fd5ffffff5ff5df5555d5g12/7777f7df55d777f7f7dddddd77f7f755",
  "7dd5f5d5d55f55ddg12/7557555d5f5f555f5f555fdff7f55f55d55fdddddfffffff777777g12/dfdddd55",
  "f55f555d55555d5f7f7f77g12/757f555d7f5f57ff5557ffdf5ff5fd5575d5ddfddfffffff77ff77df7555",
  "777777ddfddd5f775555fd57f575555f7d55g12/7d57d55d5fdff77ff7777fff5fffdd5f5fd5g12/7f77f7",
  "df75f5fffffffddddd5555d55d5dd555d5d55f55ddg122/5f75dddf7fff7f77d55fffd7fd7dd55d77g13/7",
  "ff77fffffff77f77ffffffdd5d77d55df5d55d75df5d75g18/5f5f5f775f5f77dfdf77f55d57d55fdffddf",
  "ffffff777777ffffff7f7777dfdddf57555ff75d555755f55f5555g12/7557d55d5f5ffd5f555f5fdf57f5",
  "dd555d55dddddg13/df5555777f77ffffff575df57f7f775f55557f555dg14/77f5dd7f5fd57f55d57fdfd",
  "7f5fddd7555ddfddffffffff7f777df75d5f77777ddfdddd5f575d57f57d5f555df7555g13/577555dff5f",
  "55ff5555ffdf57f75d557755ddffdg13/df7755777777ddffdd5577555f7f55d5ff557ff755g12/7f77f7f",
  "fffff7f7f777f7ffffff77g21/7777ffffff7f7777ffffff7f7777ff7f77ffffff7f7f77g121/5d77f5f7f",
  "7f555ff7557fff5ff57f5557ffddddfffffffff77777df55f7777f77fdfdff555d775f5d775f5ff75ff577",
  "g13/55ff5fd5f5ff55fd7f55fdfffff5ff75f55fdffdffffffff77f7fffdf55f77f77fddfddg13/ddfddff",
  "7f77g13/ddfdddddfdfddffdfdfdfdfffffffdddfdfdddfdg13/dfdffdffffffffdfddfdffdddddfddffff",
  "ffdfdg123/75575f5d5f5f555f55dddfdf57fd5f55555dddddg14/dfffddffffffdddddf555555555dffff",
  "ffff7f5755g12/777f777f7f7f77ff77777fff77f77f777777g20/77g20/7f7ff7ffffff7f7777g12/775f",
  "d5ff5f5ff75f55775fdf77ff5d775d55ffdddg15/d555777777fffddd7fdf55ffdddd7775557f5d55g12/"]

/-- Packed bitset 1 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask1 : Nat := sunMask% [
  "g109/dfffdg21/dffdffdfdg20/ddg27/dfdfddfdffdg17/7g19/7fdffdg42/7ffffdfdffdfffdfffffff7",
  "g17/7g29/7g25/7g17/7fff7fffff7fffff7g17/5g18/dffffdg27/dfdg18/5fdff57fffffffdffdg150/d",
  "fddg44/dfdffffffdffdfdg128/5g12/dg11/dfdg23/dg20/7g11/5ffdffdg37/7ffffdg30/7g11/7fffff",
  "7fffffdffffdg18/dg16/dfffffd7g33/d77g11/7ffff5ffffffdfffd7ffffdg17/7g12/7g71/7g157/dg4",
  "7/dg28/dfff5g29/5g20/dffff7g23/dfffdfffff7g30/dg11/dg47/dffffdffffffdfdg195/7g17/7g35/",
  "7g59/7g11/7g125/"]

/-- Packed bitset 2 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask2 : Nat := sunMask% [
  "g221/7g19/7fdffdg138/7g51/7g18/dffffdg27/dfdg32/dffdg150/dfddg44/dg11/dfdg141/dg11/dfd",
  "g23/dg32/7ffdffdg37/7ffffdg30/7g28/dg41/d7g52/dg34/7g12/7g71/7g238/7g50/dffff7g33/7g10",
  "4/dg249/7g71/7g125/"]

/-- Packed bitset 3 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask3 : Nat := sunMask% [
  "g138/dffdg51/dffffdfdg20/7g19/7ffffdg64/7g125/5g18/dffffdg27/dfdg32/dg153/dfddg44/dfdf",
  "ffffffffdfdg128/5g12/dg11/dfdg23/dg20/7g11/5ffdg40/7ffffdg30/7g23/dffffdg18/dg22/d7g34",
  "/77g16/dffffffdffff7g22/7g12/7g71/7g238/dg29/dg20/dg28/dfffdg101/dffffffffdg213/7g35/7",
  "g71/7g125/"]

/-- Packed bitset 4 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask4 : Nat := sunMask% [
  "g221/7g19/7g61/dg25/7g55/7g17/7fff7fffff7fffff7g17/7g18/dg32/dfdg18/7ffff7ffffffffdffd",
  "g150/dffdg44/dffffffffdffdfdg141/dg11/dfdg23/dg32/5ffdffdg37/7ffffdg30/7g23/dffffdg76/",
  "dg25/dfffdfffffdg17/7g12/7g71/7g238/7g50/dffff7g33/7g30/dg11/dg47/dg11/dg311/7g11/7g12",
  "5/"]

/-- Packed bitset 5 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask5 : Nat := sunMask% [
  "g135/dffdffdg22/ddg27/dfffddfdffdg17/7g19/7fdg59/dfffffff7g17/7g55/7g27/7fffff7g17/7g1",
  "8/dffffdg27/dg26/7fffffffdffdg150/dfddg44/dfdffffffdffdfdg141/dg11/dfdg23/dg32/5ffdffd",
  "g37/7ffffdg30/7g23/dffffdg130/7g12/7g71/7g289/dg28/dfffdg101/dffffffffdg195/7g17/7g35/",
  "7g71/7g125/"]

/-- Packed bitset 6 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask6 : Nat := sunMask% [
  "f7f7dg17/dfffffdg28/77g16/77g55/dfffdfdffdfdg50/dfdddfdfddg13/dd7d7g12/d5ffdff7ffdff7f",
  "7ffdddddg34/77fdddfdddfdddffffff7g122/dff5g18/5ffffdg24/dffdfdg24/5fddf55fdffdg150/dff",
  "dg44/dfdffddfdffddfdffdg121/5ffd5g12/dfffdffff7ddffffffdfdddg15/d55ff7g24/d555ffd7ddg4",
  "2/dfffffddg16/dffffff7ff7g11/7ffffffff5ffffdg18/5f7g14/d5ffff57ffffdff7ffddg16/dff7ff7",
  "7f7g14/dfffffddffff7g22/7g12/7ffffffff7g35/7g26/7g126/7d7g15/7g11/7f7ffffdg17/d7fff7g1",
  "5/7ffdg12/7f7g14/dffdg16/dg11/ddfdffdg15/dg28/dffddg19/ddfddg16/dg33/dffdg20/dfddfffff",
  "fffdg147/7fff7ffff7g41/77g13/7ff7f7g30/77ffff77fffffff7g23/7g32/7ff7g18/d5g16/df7fff5d",
  "fffdd5fffddg15/d5dd7ff7g16/dfddfffddd7fdff5g12/"]

/-- Packed bitset 7 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask7 : Nat := sunMask% [
  "ffffdg17/dg109/dfffffdffffdg54/dfdfdg18/7g19/7g69/7g125/5g18/dffffdg29/dg29/5dfdg201/d",
  "fdfffffffffdfdg127/d5g12/dfffdg33/dfdg30/5ffdfdg43/dg30/7g23/dffffdg18/dg16/ddffff57ff",
  "ffdg29/77g16/dffffffdffff7g22/7g12/7g71/7g144/7g197/dfffdg77/dffffffffdg213/7ffff7g30/",
  "77ffff77g64/7g125/"]

/-- Packed bitset 8 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask8 : Nat := sunMask% [
  "g132/dfffffdffffdg54/dfdg18/7f7g30/dfdg36/7ffdfdffdg134/dff7g18/dg34/dg30/dfdg201/dfdf",
  "ffffffffdfdg128/7g12/dffffffff7ffffffffdfdg53/d7g44/dg59/dg130/7g21/7g35/7g155/7g89/7g",
  "205/dg207/7g17/7g107/7g70/dffffff7g16/dg11/dg15/"]

/-- Packed bitset 9 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask9 : Nat := sunMask% [
  "fff7g53/7g17/7g56/dfffffdffffdg53/ddfdffdg15/7f7g19/7g69/7g125/5g18/dffffdg27/dg26/7ff",
  "fffffdffdg150/dg47/dfdfffffffffdfdg128/7g83/7g48/dg30/7g23/dffffdg130/7g21/7g35/7g26/7",
  "g205/dg32/dg29/dg20/dg28/dfffdg74/dg26/dffffffffdg147/7g50/7g14/7g41/7g65/7g125/"]

/-- Packed bitset 10 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask10 : Nat := sunMask% [
  "g132/dfffffdffffdg54/dfdffdg14/d7f7g30/ddddg35/7ffdddffdg11/7g122/dff5g18/dg29/dffdfdg",
  "32/dffdg198/dfdffdffffffdfdffdg125/7g55/7g25/7g50/dfffffddg16/dffffff7g23/7ffffdg130/7",
  "g21/7g35/7g26/7g127/d7g52/d7g159/ddffdg50/dg23/dffdffffffffdg147/7g50/7g14/7g41/7g65/7",
  "g41/7g31/d5ff7ff7g16/dfffffffff7fdg15/"]

/-- Packed bitset 11 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask11 : Nat := sunMask% [
  "g33/7fdg13/7f7g23/7fdg32/7g24/7ffff77f7g13/777ffff77fffff7fffffffff7f7f7fffffffff7f7g3",
  "6/dfdg28/7f7g14/dfddffd5ffffdfddfdddfdfffffff7g17/7g29/7g13/7g11/7g17/7fff7fffff7fffff",
  "7g12/7f77g20/dfffff5f7g21/dffdg14/57ffff7f7fff5dffffffdg153/ddfdg44/dfddffddfdffdfdg35",
  "/dfff7fffff5fdfffdg23/7f7fffdfdfff5fffffff5ff5ffffff5fdff5g39/7ffff7g24/7fff77g10/7fff",
  "7ff7ff7fff7f7g36/dg11/dffff5dffdg17/dffffffffdffdffdffffdfffff7dffdf5dffff7g14/77g23/7",
  "fffff7fffdg23/777fffffffdfdfffdfffffdfdfffdfffffdg12/7f77f7g21/7g23/7ffffffff7f7ffffff",
  "fff7ff7f7g12/7g149/5ffdff7g23/dffdff7g11/5ffff75ffff77ffff75ffff7g14/7ff7g14/dg11/7ff7",
  "fdg18/dffff7ffffffdffdg13/dfffdfffff7g30/dg11/ddffffdddg29/dffdfdfffddffffdffffffdg125",
  "/7ff7g20/dfffff5fd5ffffddg14/dffffdffffffdffdff5ff7ffdf5dffffffff7ffffdg36/7ffffffff7f",
  "7g42/7f7ff7g11/7g120/"]

/-- Packed bitset 12 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask12 : Nat := sunMask% [
  "g157/7g23/7fff7g79/7g23/7g39/7g43/7g11/7g17/7fff7fffff7fffff7g36/dg32/dg20/7g13/dg153/",
  "dffdg44/dffffffffdffdfdg196/7fff7fffff7fffff7g107/5fffff7g97/dfffdfffffdg17/7g84/7g185",
  "/7g11/7fffff7fffff7fffff7g22/7g14/dg35/dg38/7g43/dg46/dg11/dg197/7g113/7ffff7g11/7g120",
  "/"]

/-- Packed bitset 13 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask13 : Nat := sunMask% [
  "g75/7fdg32/7g24/7fffff7f7g20/77fffff7g11/7f7g102/ddffffdfdffdg11/7g17/7g29/7g25/7g17/7",
  "fff7fffff7fffff7g14/77g20/dg32/dg14/5fffff7f7fff7fffffffdg153/dffdg44/dfdffffffdffdfdg",
  "155/7g28/77g17/7g45/dg11/dg41/dffffdg11/5dffff7g14/77g23/7fffff7g27/7f7g13/dfffffffdff",
  "fdg20/77f7g21/7g34/7fffffffff7ff7f7g12/7g149/5g35/7g11/5fffff5fffff7fffff5g73/dg28/dff",
  "fdg36/dg12/dg41/dfffddffffdffffffdg128/7g29/7g38/7ff7ffff7fffffffff7g41/7g53/7f7g135/"]

/-- Packed bitset 14 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask14 : Nat := sunMask% [
  "g267/7g105/7g11/7g17/7g31/7g20/dfffff5f7g24/dg14/5fffff7f7g165/dg47/dfffffdg43/dffffff",
  "fff5g29/7fffffffdfffdg10/5g215/7fffff5g21/7g23/7g33/7fffffffffdg11/dfffffdg21/7f7g21/7",
  "g23/7ffffffff7g11/7ff7g170/7g29/7g11/7fffff7fffff7g43/dg35/dg11/dffdg67/dg36/dffffffff",
  "fdg140/7g20/dg34/dg12/5fffffdfdg105/7f7ff7g132/"]

/-- Packed bitset 15 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask15 : Nat := sunMask% [
  "g35/dg13/7f7g23/7g191/7g105/7g11/7g17/7g28/7ff7g20/dfffff5g26/dg14/5fffff7f7g165/ddfdg",
  "44/dfddffdffdg40/dfff7fffff5g29/7f7fffdfdfffdg10/5g51/7g29/7g29/7g77/dg11/dg13/7fffdf5",
  "g21/7g23/7fffff7g27/7g49/7f7g21/7g23/7ffffffff7g11/7ff7g170/7g29/7g11/7fffff7fffff7fff",
  "f7g38/dg14/7g20/dg32/dg36/dg12/dg36/dffdfdffffdffffdg132/7ff7g20/dfffff5ff5g32/dfffff5",
  "ff7ffdfdg51/7g10/7g42/7f7g135/"]

/-- Packed bitset 16 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask16 : Nat := sunMask% [
  "ffd7g45/7f7g16/dffffff7fdg14/dffdg12/7d5ff57f7g15/5ffdff5dfff5g12/7f77f7ff77f7fff7ffff",
  "ffff7ff7f7g12/5f5ffdg14/57f5dd5fffffffffddfffffff5fff7ffffddddfffffffff777g14/dfddfddd",
  "f5ffdddffdf7ffffff7ff7g13/dfffd5dg10/dfffff5ffdff55fffdfffdffffffff77fffffffdf777ffffd",
  "dfdfddffffd55fff7f7fff77ffff7g13/d57f55d5g15/5ffffddffffdg18/dff5g11/dfd5dfff77f7ff777",
  "f7f7ff5ffdg122/5ff5dfdfffffffffdg11/d7fff7g13/7fff7ffffffff7fffffffffdffdffd75ff5f7fff",
  "7df5ffdg20/5g15/7ffffd57g28/7f7fffdfdfff5ffffff75ff5ffffff5f5ff5g14/7ff7ff7g47/77f7f77",
  "g17/7ff7fff7f7g21/7f5dg11/dffffffff7ffdffff5dffdg11/7f7fff5f7fff7ffdffdfddff5f5dffff7f",
  "ff7f7dffff5g122/7ff7g21/7g22/77f7ffffffff7g12/7f7g12/7f7g129/7g17/5fffff5fffffdg16/7df",
  "fff77g11/5ffff75fffff7ffff75ffff7g31/dg36/dg52/ddffddddfffffffffdg11/ddg24/dg11/dffdfd",
  "fffddfdffdffffffdfdg123/7df7ff7g17/dffdff55fffffdfdg26/ddfffffdf5f5d5g10/7ffffdg14/7g2",
  "1/7g31/7g21/7f7g11/7g20/7g25/7fff7g21/7f7f7f7g20/77fff77ffff7g12/"]

/-- Packed bitset 17 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask17 : Nat := sunMask% [
  "g75/7fdg54/dfffffdffffdg54/dfdffdg14/77f7g12/dg17/ddddg32/ddffffdddffdg11/7g122/7g21/5",
  "g29/dffdg14/5dffff7f7fff7fffffffdg153/dg47/dfdfffffffffdfdg180/7fff77g17/7ffffff7g38/d",
  "g11/dffff7dg35/dffffdg11/7dffff7g122/7ff7g21/7g34/7g12/7g14/7g149/5g29/dfffff7g11/5fff",
  "f75fffff7ffff75ffff7g68/dg69/dg11/dg25/dg16/dfffddffffdffffffdg128/7g71/7g14/7g41/7g31",
  "/7g21/7f7g135/"]

/-- Packed bitset 18 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask18 : Nat := sunMask% [
  "ffd7g71/7fdg54/dfffffdffffdg54/dfdffdg14/d7f7g12/ddfffffff7ffffffffddddg32/ddf7ffdddff",
  "dg11/7g121/ddff5g18/5ffffdg24/dffdg14/5dfff7ffffff77ffffffdffdg122/dg15/dg11/dg41/dfff",
  "ffdfdfffffffffdfdffdg125/7g55/7g25/7g23/7f5g12/dffffffff7ffdffff7dffdg17/7g14/dff7f5df",
  "fffffff7ffdffff5g125/7g21/7g47/7g14/7g149/dfffffdfffffdg35/dfffffdg11/dg126/ddffdg12/d",
  "g11/dg25/dg16/dfffddfdffdffffffffdg126/7g71/7g14/7g41/7g114/7g25/7fff7f7g21/7ffff7g17/"]

/-- Packed bitset 19 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask19 : Nat := sunMask% [
  "g49/7f7g23/7fdg156/dg32/7g14/dfddffdfffffdfdffdg73/7g11/7fffffdfffdfffffdf7g31/7ffff7g",
  "15/dfffffdg23/dffdg14/5fffff7f7g165/dg47/dfdg51/7fffff5g29/7f7fffdfdfff5fffffff5ff5g81",
  "/7fff7g25/7g38/dg11/dfffffdffdg17/dffffffffdffdffdffffdfffff7g137/7g21/7g23/7g23/7f7g1",
  "44/7g17/7fffff7g29/7g11/7ffff77fffff7g149/dg12/dg36/dffdfdfffddffffdg132/7ff7ff7g17/df",
  "ffff5ffffffffdg26/dffffffff7f5dg53/7g53/7f7g135/"]

/-- Packed bitset 20 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask20 : Nat := sunMask% [
  "fff7g64/dffffff7fdg54/5fffff5ffff5g27/7ffffffff7ff7g35/7f7g12/dg12/7ffffddddg26/dfddfd",
  "ddf7ffdddffdg59/dg21/dfffffffffdfdfdfffffdfdg52/5fffffdg23/dg14/dff5dg147/7g12/dg11/d7",
  "fff7g36/dfffffd7dg51/7fffff5g35/dfdfff5fffffffdff5g81/7fff7g25/7g23/7f7g12/dg11/dffff7",
  "dffdg17/7fffff7fffffdfddffffdfffff7fff7g133/7g69/7g217/7g156/dg11/dg40/dfdfffddffffdg1",
  "35/7g26/7g44/7f7g54/7g53/7g60/7g25/7fff7f7g20/7g23/"]

/-- Packed bitset 21 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask21 : Nat := sunMask% [
  "f092f0fffffff082fffc8af8ff82f0fffffff0c2f1f182f0f082f0fffef0f4c6fffc9ff0ffc2f1f8cff8f2",
  "a2faf6d6f5f88afff6eeg15/aabfa9c89f88a8bffffffff88c9f98889f98889f8ffffffccdfff8899f9888",
  "9ff8afffaebabfaceddfc8889fffffffffdd5f5ffffffddd5f5ddddffdff7f5fffff7ddd5f5ddd5f5g11/7",
  "ddf7ffddddf5fff7f7dddffdffffffdfd5ffddd5ffdddff588f8ffffffffbafaff9cfaffccfeff8affff8a",
  "ffff8ff8ffd9ffff9ff8ffecfeff88f8ff8cf8ff98ffffeafaffbffaffaff8ffccfcffd5ddf5ffffffefee",
  "f6ddddffc4eff4c6fff4c4dcf5cfecf4c4cfffdfedf4ffffffcfdcf4c4cdf5ffffffe6eefed7ddf5c4ceff",
  "c4ccf480f8f4g12/9ef8fc81faf5f2ffff80faf580fff490fff4bffaf6d4feff88f8fd8cf8fd80fff4e2fa",
  "fe82f8f5a2f8ffd5fcff8f8ff2fffffff2aff29c8ff880eff082fff0ffffff909ff0c08ff0ffdffff4efff",
  "b89ff0908ff180cff0e3fffad79ff5a0cffff4cff4f0c8f8ffffffa0f8f0bc88f8a08af886fff0f3eaf380",
  "8af0a2aaf6dfc8f0c4ceffffffff80c8f380dff2e2aafa8298f08f98fff4ccf48f80f0ffffffc184f1df88",
  "f9a9a2f083fff08fc0f38180f0aba0f09fe8f0d5ceff9d98f08188ff89cff1e3a2fb8390f88180fff5cfff",
  "c480f0ffffffe2a2f2dd99f9df93f3c2fff0c0f0f3f6b2f2c083f0dfd9f1d5dfffc898f0c080f1ffeff2e2",
  "a2fac2f0f0c0f0ffecccfcg110/8af0ffffffff8ff4ffbef8ff82f0effff0efc6f1ef82f0ff83f2fffffff",
  "fd6ffffdaffef82f3ffffffffa2feef92f8ef82ffefcef482f8f0ffffff8accf89efaf8828af082fff0f6c",
  "cf58a89f0a2aaf29fc8f0c6dfff8a9cf0ffffff83dff0ffffff829ff08288ffffffffafb6g11/2ffbfbaff",
  "bfb2ffafffffaff2ffafb2ffafb2fffffaffeff6ffafbaffafb2ffbfffffefb2ffafb6ffafb2ffeffeff8f",
  "8cf8ffffff82f0f09c88f89393f182fff0cfc0f18080f0a3a2f3bfeaf2d5dfffffffffcfc4f5ffffffe3f2",
  "fa82f0f08480ffe6eef6888ff8ffffff898fff9c8ffaffffff8afff08fcffff88ff0a88ff09fcff0cfcfff",
  "889ff4f8aff588cff1eaaffag12/dddff7g108/8fa0f1ffffff8fe4f99fa8fd9fbff1bffff3afe2fbaff8f",
  "9g18/8ffef1ffa0ffffffffefa2ffafb2ff8fa0ffcfecfdccfcfcffffff8080f89c88fc8086fc8afff881c",
  "0f98480f8ffffff9fccf8ccceff8898f8ffffff80dfffffffffca90f8919fffd4cdfd80f0ffffffffc4c4f",
  "ffc88ff8082ff82fffff8f0ff80c0fff18fffffc8ffc4c6ff8f98ffffffffd1dfffe2a2ff8290ff8080ffd",
  "dddff"]

/-- Packed bitset 22 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask22 : Nat := sunMask% [
  "ffdg17/effefffffcffffffffeffffffffeg11/dffffffffdffeffefffffcffcffffffffdffdffeg33/dg2",
  "0/dffffdg17/dffdffeg11/effedfdffcdfeg11/d5f7g18/dff7ffffffffdfddfddffff7g20/dffdfff7ff",
  "dfdffdg15/7g11/dg14/dfffffdg11/dfffffdffdg11/dffffffffdg11/dg34/7g41/6g11/eg14/eg11/ef",
  "feffffffffeg32/efffffdg11/dfffff6g11/eg35/7g14/cff6g12/dfeffedffffcg12/dffff7ffdg23/ef",
  "f7dfdffcfffffedfdff5ffeg120/7f6g21/7feffffffffeffffff7g10/effeg20/efffffeffffff7ffffe7",
  "g10/d5g23/7ffdfffffdffdfffff7ffffdfffdfddg10/dffffff7g14/dffffffff7g118/eff6g17/efff7g",
  "10/effffff7g17/7g22/eg11/eg120/7g23/7g65/7fffff7g118/cffeg12/dfeffeg30/dfcffcffffffdff",
  "ffdffefffdfcffdffeffeg128/eg17/eg17/eg35/e7g17/7g35/dfffff7g17/5g11/dg35/7g17/dg16/edf",
  "ffff7g11/dfffff5ffffdfffffcdfffff7g16/dfffffefffffd7ffffe5ffffffff"]

/-- Packed bitset 23 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask23 : Nat := sunMask% [
  "g29/eg17/eg171/7f7g21/7g19/7g27/7g145/7g41/eg11/eg14/eg14/eg41/eg23/7g107/7g29/7fffffe",
  "fffffeffffffffeg120/7f7g21/7feffffffffeg17/effeg20/eg12/7fffff7g226/eff7g17/efff7g10/e",
  "ffffff7g17/7g34/eg120/7g23/7g65/7g376/eg35/e7g17/7g41/7g17/7g47/7g59/7g10/eg41/effffff",
  "fff"]

/-- Packed bitset 24 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask24 : Nat := sunMask% [
  "g29/effffffffeg35/eg144/7g23/7g19/7g27/7g379/eg50/eg14/effffffffeg120/7g23/7feg29/eg39",
  "/7g35/7g17/7g29/7g23/7g118/eff7g21/7g10/eg24/7g34/eg120/7g23/7g65/7g340/eg35/eg35/e7g1",
  "7/7g41/7g17/7g47/7g59/7g10/eg36/7ffffefffffffff"]

/-- Packed bitset 25 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask25 : Nat := sunMask% [
  "g219/7f7g21/7g19/7g27/7g145/7g41/7g173/7g17/efffffeg17/7g29/7g17/7g125/7g23/eg29/eg33/",
  "7g41/7g17/7g29/7g142/eff7g17/efff7g10/effffff7g17/7g155/7g23/7g65/7g124/eg20/eg32/effe",
  "g20/eg173/eg36/7g17/7g41/7g17/7g47/7g59/7g10/effffff7g44/"]

/-- Packed bitset 26 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask26 : Nat := sunMask% [
  "g20/eg17/eg35/eg144/7g23/7g19/7g27/7g145/7g41/6g11/eg14/eg14/eg128/eff6g14/effefffffeg",
  "17/7g26/eg23/eg122/6g23/eg15/7g13/eg39/7g35/7g17/7g29/7g23/7g118/eff7g21/7g10/eg24/7g3",
  "4/eg120/7g23/7g65/7fffff7g118/eg20/eg32/effeg14/efffffeg137/eg17/eg17/eg35/e7g17/7g41/",
  "7g17/7g47/7g34/effffff7g17/7g10/eg36/7g14/"]

/-- Packed bitset 27 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask27 : Nat := sunMask% [
  "fffffeg14/effefffffeffffffffeg11/effffffffeg11/effefffffeffffffffeg129/7g11/7g11/7f7ff",
  "fff7fff7fffffff7g27/7g17/7fffff7g44/efffffeg23/efffffeg52/eg29/eg11/eg14/eg14/efffffff",
  "feffffffffeg110/effeg11/effeffefffffeg20/eg20/effeg14/effffffffeffffffffeg35/7g75/7fef",
  "fffffeff7g11/7f6ffffffffe7fffff7ffffefffffeffeg12/efffffffefffefffffeg32/7g11/7g11/7ff",
  "fff7g29/7g17/7fffff7g118/eff7g23/7ffffffefefffefffffffeg45/efeffffffff7g111/7g11/7g11/",
  "7ffffffffeff7ffeg17/eg29/eff7ffeg121/efffffffffeg22/7g11/7ffffffffeffeefffffeffffeffef",
  "ffffefffeg22/7g110/efffffffffeff7g13/7ffffffefe7ffeg31/e7ffffffffefffffeff7g29/7g11/7g",
  "17/7g47/7g17/7g11/7ffffeffffff7g11/7fffff7ffffefffffeg36/7ffffefffffffff"]

/-- Packed bitset 28 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask28 : Nat := sunMask% [
  "fffffeg17/eg14/eg32/effefffffeg138/7g11/7g11/7g19/7g27/7g23/7g337/eg11/efffffeg47/effe",
  "g14/effffffffeg120/7fefffffffff7g11/7g10/e7fffff7g10/effeg20/eg42/7g11/7g17/7g29/7g23/",
  "7g118/eff7g32/eg59/eg132/7g11/7g11/7g53/7g169/7g170/eg12/7g22/eg35/e7g17/7g41/7g17/7g4",
  "7/7g29/7g11/7g11/7fffff7g10/eg36/7ffffefffffffff"]

/-- Packed bitset 29 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask29 : Nat := sunMask% [
  "g74/efffffeg138/7g11/7g31/7g27/7g23/7g50/eg23/efffffeg325/eg144/7ffffffffeff7g11/7g10/",
  "eg17/eg15/eg50/7g29/7g53/7g118/eff7g32/efffeg53/eg134/7g11/7g11/7g53/7g169/7g170/effff",
  "fffffeff7g22/e7ffeg31/e7g17/7g41/7g17/7g47/7g17/7g11/7g11/7g11/7fffff7g47/7g14/"]

/-- Packed bitset 30 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask30 : Nat := sunMask% [
  "fffffeg14/effefffffeffffffffeg35/efffffeg138/7g11/7g11/7f7g17/7g27/7g23/7g133/eg29/eg2",
  "6/eg14/eg128/effeg11/effeffefffffeg41/effeg68/7g75/7fefffffffff7g13/6g15/7g77/7g11/7g1",
  "1/7fffff7g29/7g23/7g118/eff7g23/7ffffffffeg192/7g11/7g11/7g53/7g124/eg32/7g11/7fffffff",
  "feg17/efffffeg137/eg12/7g13/7ffffffffe7g34/e7g17/7g29/7g11/7g17/7g47/7g29/7ffffeffffff",
  "7g11/7fffff7g10/eg36/7g14/"]

/-- Packed bitset 31 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask31 : Nat := sunMask% [
  "g20/eg29/eg23/efffffeg138/7g35/7fffffff7g27/7g17/7fffff7g50/eg23/efffffeg271/eg29/eg23",
  "/eg144/7ffffffffeff7g22/eg11/efffffeg15/eg11/eg38/7g29/7g172/eff7g36/efffffffeg45/eg10",
  "/7g123/7g11/7ffffffffeff7g53/7ffeg121/efffffffffeg34/7ffffffffefffffffffefffffffefffff",
  "efffeg22/7g110/efffffffffeff7g20/efe7ffeg31/e7g17/7g41/7g17/7g47/7g17/7g11/7ffffefffff",
  "f7g11/7fffff7ffffefffffeg36/7g14/"]

/-- Packed bitset 32 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask32 : Nat := sunMask% [
  "f6d6fffffffffcfefffceffeg13/cfffffff6fdf4e7fffffefff6eefffcdfffffd6fdfccffdfffffff6d6f",
  "dffffffffeeg47/dfddddg16/dddfdddfdg34/d7f7ffffffddd5ffddffffdg11/ddddffdffff5g15/7ffff",
  "ddfdfff7ffdddffdg18/dfdffdfefefffffffffefeffdeffffccfeffceffffceffffcffcffddfffffffeff",
  "fefeffccfcffcffeffdcfffffefffffffeffffffffcffcfff7dff7ffffffffeef7ddffffdffff5d6fff5fe",
  "feffdffdf5d5cg15/dffcffdcdg10/6fefff7ddf5ffffffffccfdg110/cff6g11/7deeffec7fff4c6fff5f",
  "fffffdffff4c6cg10/7g10/defffdc6cfffe7ffffd7dff5ffffffffcffeg13/cfffdfdeffee4fffcc6fff5",
  "ffefffcffffce6eg10/eefffffffffccffffc4dff7ffffffd7dff5ffffffffcffcfffef6fffffffff6f7ff",
  "ffffeffffefffffffffefffff6f6fffffffffefff7fffffffffeeffeffeffff7eff6ffe7fffeg13/6f6f6f",
  "ffffffef6f7ddfffffffff7cffff7ccfcfffff7f7c4f7fffffffff7fffffcfcfcccf5fdfffff7e6f6fec6f",
  "cf4ffffffeffefeg110/eff6ffffffffeff7fffffefffef7ffffffefeefffffff6ffe7g11/efffffefffff",
  "6g11/6feeff6g15/7fff7ffffffffddfdfffffff7fff5d7fff5ffddg28/dffdffffffd7dffdffffffdfdff",
  "5g42/efffffefffffefffffeg17/efffffeg11/efffffeg126/eefffffffffddffffdefffeffffffcefff7",
  "g11/5ecefffffefffffefffcffffdfcfffdcdeff5eefffeg128/e7ffffffffdff4fddfefffdffff5ffffff",
  "efeeffeffcg20/cffefffff5ffffffffefffffeff6ffffffffcffcfffeg10/ddcfffffffffccg10/cfcfff",
  "cg13/effffeefffccdfffffffffd7dfffffffffcedfffffffffdfdffff6fefffffffffec4fffeeffff6fef",
  "fe6fffffefcffeff4g10/eefff6e6ffffddg10/dffff7fffff6dcg14/"]

/-- Packed bitset 33 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask33 : Nat := sunMask% [
  "f7d7g64/dffffff7g16/dffdg84/ddfdg34/d7f7g12/ddg16/ddddg28/dffdfff7ffdddffdg42/dfffffdd",
  "g40/ddffffdfffffddg30/dff7g18/dg41/dfffffddg18/dffdg122/dff7g12/dg10/dg42/dffffddfdfff",
  "ffffffdfdffdg125/7g55/7g25/7g23/7f7g24/dffff7ddfdg31/dddf5fdfffffffff7ffdffff5g125/7g6",
  "9/7g374/dg11/dg40/dfdfffddffffdg135/7g71/7g203/7g44/"]

/-- Packed bitset 34 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask34 : Nat := sunMask% [
  "ffdg17/effeg26/eg17/dg84/dg22/dffddffdg34/d7f7fffffffff7ffdg17/dfddffdffff7g20/dffdfff",
  "7g50/dg17/cfffffdg23/cfffffcg37/dff7ffffffffefffdg23/dffdf7g18/dfffffdg145/cff6g12/dfe",
  "ffefffff4g12/dffff7ffcg21/dffffdg59/ddffff5ffffffdg29/dg40/6fffffffff7g13/eg15/7g26/eg",
  "11/eff7ffeffffeg17/efffffffff7g14/cfffffcffdfffff7fffff7g19/ccff7fdffffffefffffeffffeg",
  "122/eff6g23/7ffffffefeffffffffeffe7g23/7g170/efffffeg47/efffffeg127/eg15/dffffeffffffe",
  "g25/efffffffffdffffdfffffdffefffeffffeg128/e7g11/7ffffeffffffff7ffffffefeg36/7ffffffff",
  "efffffeff7g50/eg29/eg23/eg31/e7ffffeg24/7g10/eg51/"]

/-- Packed bitset 35 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask35 : Nat := sunMask% [
  "g49/7f7g23/7g104/ddfdg35/7f7g12/dg17/dfddg23/7ffffdffdfff7g81/dg17/dg42/dg27/d7g34/dff",
  "fffddg144/dff7g11/7dg10/5d7fff7g12/d7g11/7g10/dffffff7g15/7g41/dd7g17/7g22/dg96/7g25/7",
  "g23/7f7g11/7dg10/7dffff7dffdffffffffdff7g19/ddff5fdfffff7fff7fffffff7g125/7g11/7g11/7g",
  "21/7g23/7g374/dg11/dg18/dg21/dfdfffdg141/7g14/dg10/7g36/dffffffff5g171/7g29/7f7g44/"]

/-- Packed bitset 36 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask36 : Nat := sunMask% [
  "f7g17/eeffeg25/6eg10/efffffeg11/eeg10/eg12/eg70/ddffdfdfdg35/7f7ffffffdff5ffdg44/7ffff",
  "fffdfff7g33/eg13/effdefffffcg22/ddg16/ccffffeffffffeg13/effffffffcffcfff7g12/eeffddg46",
  "/dffffffeg17/7g126/cffeg11/7dfeffefffff6cg17/cfeg27/efffffeg10/7g11/eg17/dfffffff5ffff",
  "dffff5g13/7g23/dg30/dffdfffff6fffffffff6f7g11/eg27/eg13/efffeffeffff7eff7fff7fffeg13/e",
  "fffefffffffffeg14/cfffffdffdffffffffccg21/cg12/effffefefffeffffffeffefeg113/6g23/7g21/",
  "7g11/eg11/6g13/eg19/7fff7ffffffffdffdfffffff7fff7fffff5ffddg55/7g42/eg53/eg132/eefffff",
  "ffffdfffffdefffeffffffdffff7g20/efffffffffcffffdfcfffdefeff7effffeg128/e7g11/6fddfefff",
  "fffff7g36/cffffffff5ffffffffeffffffff6ffffffffcffcg14/dfdg10/cg10/dfdg17/effffeffffccd",
  "g10/7g22/dfdffff6g12/e6fffeeg35/eg36/eg14/"]

/-- Packed bitset 37 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask37 : Nat := sunMask% [
  "ffbff6g14/effcff8g17/9ff7ff8g17/9fffffefffffeffffffffeffdffdffbfffffeg29/bbg14/bf9dg21",
  "/d9ffdfdfdg10/bg24/7g11/5fffffdfffff7g11/5fffdg17/df7fffffff5fff7g17/7fffdf5fffffffffe",
  "g17/cfffffcg10/eeffffeffffffdg16/ecffffecfdfffeffffeg14/dffeffdg16/effefddfffffeg10/ef",
  "dffffedfeg26/eg17/dffdfeg120/effeffffffffeffebfcffcffefffeg11/bf9fffffcg15/bfbffefffff",
  "fafefffefffffffdffdeg10/ef7g10/bffffdffdffdf59ffffffff5f7fffffddffff7bg27/b7ffffffbfff",
  "ff9ffdbfbfffffdffdfff7f6ffffffeff7fdfffffffdg10/eff7fff5f7fffff7fffffffff5fffffdfff4e5",
  "ffffefffffeff7fff7fffcg13/6fffeffffffeff3fefffffffff3ffeffffce6f1fff6f3fef4f3fffffbfff",
  "5ffffeffffcg12/effffff6fffce4f7ffeffffeg110/ebf6g21/3ffffffffefffffefeffeffe3g11/7g10/",
  "e3g11/3feffffffefffffefeffef7fff7ffffffffdffdbffbfdf79ffffffff5ffddffbfbbf7f7bbffbffbg",
  "33/79ff5g14/bg12/3ffbffbffffb7ffefffffaff7g17/bffffffffeg19/bfffffb7ffafb7g117/eafffff",
  "ffffefaffffcfffeg11/5fffffffeaff7ffffffffefffffffffecfffcfcaffdeeeff7efbffeg128/e7ffff",
  "ffffeff5fdffedg13/7efe7ffeffdg20/effff5ffe5ffffffffeffffffff7fffffdffeffdg14/af91fffec",
  "9fcf4a7ffeefffcafc1ffa4f1feffffffffeffffcffffac9ffcffffffbg13/dffeb5bfffffcdfdf6f7g10/",
  "e7fffeebffffa3fffffffffef3fff7e3ffffefffffeg11/bg10/7ffffffbffff6b3g14/"]

/-- Packed bitset 38 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask38 : Nat := sunMask% [
  "fffffeg14/effeg26/eg29/eg138/7g11/7g23/7g35/7g68/efffffeg23/efffffeg52/eg29/eg170/effe",
  "g14/effeg26/eg20/eg35/eg35/7g77/6ffffffeff7g23/7fffff7fffff7g19/eeg11/eff7g25/effffffe",
  "ff7feg12/effffeeff7fffff7fefff7g19/eg12/eg133/eff7g30/eg13/e7g23/7g11/7g25/7g29/7g11/7",
  "g96/eg181/efffffffffeg10/eg11/7g11/7ffffffffefffffffffeffffeffffffffefffeg133/e7ffffff",
  "ffeff7ffffeg15/efe7ffeg32/7ffffffffeffffffff7g137/7ffffeg18/7fffff7g10/eg36/7g14/"]

/-- Packed bitset 39 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask39 : Nat := sunMask% [
  "g152/bg41/bg165/efffffeg23/efffffeg11/eg67/eg29/eg161/eg21/bfbfffffeg92/7g50/bffffffff",
  "fbg23/eg59/eg11/eg241/eff7g36/efefffffeg23/eg21/eg53/bfbfffffbg41/bg17/bg15/bg17/ag49/",
  "bfffffffffafbg119/efffffffffeg22/7g11/7ffffffffefffffffffefffffffefffffffffeg133/effff",
  "fffffeg23/efffffeg23/efffffffefffffffffeg151/eg23/eg11/eg51/"]

/-- Packed bitset 40 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask40 : Nat := sunMask% [
  "g153/dg21/dfffdfffdg47/5g23/7fffdg19/7fffffffdfff7g17/7g33/cfffffcg10/eg12/dg16/ecffff",
  "effdfffeffffeg17/effdg16/effffdffffffeg10/efdffffedfeg170/effeffffffffefffffeffcffffff",
  "eg13/dfffffcg29/eg26/eg25/5dffffffff7f7fffffddffff7g54/dffffffff6fffffffff7g23/7g11/7g",
  "19/eg12/eff7fff7fffeg233/6g30/eg10/eg27/7g31/efffff7ffffffffdffdfffffdf7dffffffff5ffdd",
  "fffffffff7g41/7fff7g27/7g14/efffffeff7g26/eg150/eeg16/cfffeg11/5fffffffeeg11/effffffff",
  "fecfffdfcfffdfffff7effffeg128/e7g11/7fdffeg14/7efe7fffffdg20/effffffff5ffffffffeffffff",
  "ff7ffffffffeffdg16/dg10/4efffffffffefcffffcg12/effffeffffecdg40/eg12/effffeefffffeg10/",
  "effffffeg11/eg22/7g11/6g16/"]

/-- Packed bitset 41 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask41 : Nat := sunMask% [
  "g360/eg29/efffffeg11/eg49/eg17/eg191/cfffffeg17/dfffffcg29/eg11/dg41/dg17/dg75/eg23/eg",
  "35/eg11/eg373/dg65/dg51/eg29/eg151/efffffffffeg31/eg11/eg27/eg133/efffffffffeg23/eg29/",
  "eg17/eg49/efffefffffeg29/efdg59/eg23/eg11/eg51/"]

/-- Packed bitset 42 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask42 : Nat := sunMask% [
  "ffffffdddfffffffffdfdffddfffffdfdffdg13/dfffdfdffffdfdffddddffddffffdg18/dddffdffffff7",
  "ff7f75d55555d55f5dfdddd5f75df5d5755ddddddffffff7d77dd5d5555dff55dffffff7ff77g19/7ff7ff",
  "7f7f77ffffff5d5d55555555dfdfdddf75ff555555ddddddfffffffd77fd55555d5f55f5dfddfd57f55d55",
  "55d57f7777ffffff5555d57f777ff7ff7ffd555df777ffffdfddff75dff5555dfdfdddfffffff5f75ff555",
  "5dff5f5dfdddfdf7f55df5f5dfff5f5dfffffff555fdff777f77f7ff5f55dfd555dfdfdddf5f75df55f5dg",
  "14/dffdf55f5df5ff5ffddddffd7f5ff5f55dg13/5555dfffffff77f7777f7777d5f55fdfdfdf5f75dff55",
  "555ddddddffffff75775d55555f5f5f55ddddfd57f55d5555d55fd555ffffff7777f77f777777f77f5f555",
  "f775f5ddfddddffffff55555dg12/77775d5555dd7f7f7fffffff57f5dd5557df5f555dg12/7f777f77ff7",
  "7ffffff77f777dfdddf5f7fdf55555dddddddffffff77775dffffff5f5f55ddddff57f55d5755d5ffd5d5f",
  "fffff5d55d77fff7777f7ff7f77ff77f7ffffffff7f77ff777g15/7777ff7ff7ff7f7fffffffff77f7ff77",
  "77ffff77ffffffff777g118/7f77fff7f77f7f777ffffffff77fff77777g27/777g13/777f7ff7777fffff",
  "ff7f7f7ff777f77ff777ff77777f777fffffffff7ff77f777g12/7ff77ffff7777ff777ffffff77ff7f77f",
  "7f77fff7fffffff77f7ff7ff7777ffff77f7ff7555dd7dfdddd5f7ddf555dd5fdddddffffff777fff557dd",
  "55fddd5fdddfd57ffdf555fdf5f5dd5ffffff555ddfff7ff7fffff77fff77g12/7fffff77fff7g12/7fff7",
  "f77ff777fff77ffffff77ff7f77ffff7fff77ffffff77g16/5d55757ff777dfdddd5f75dfdd5557dfddfdf",
  "ffffffd775d5dd5557f555fddddfd5ff55dfd55df5fd55dffffff5d55d5fff77777ff775d5f55755f55dff",
  "fdf5f7fdff55f57dfdfddffffff757f5f777ff75f5f55fddffdf7ff7d5f5fd5g12/555fd57f7f77f7ff77d",
  "d5555d55df5dfdddddf75dff55555g13/5775dd55555df5555dfddfdd7f55dd5f5f5ff55d5ffffffd775dd",
  "ff777777f7775dd55777f77fffffffdfffdf55d55dfdddddg21/55fdddffd57f55dd5d5d55fd555ffffffd",
  "5d5d5ffff7777ff777f7f77f77f77ffffff7f7ffff77f77g12/777f7f77ff777f7f77ffffff77ff7f7f7ff",
  "77f7f77g12/7f7f7777f7f7fffffff7f777fffffffff7g20/77f77f77f777fff777g18/7fff77ffffff77f",
  "7f77ff777"]

/-- Packed bitset 43 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask43 : Nat := sunMask% [
  "g18/dfdffdffffffdfdffdg26/dffddfdffdg152/7g41/77fffff7ffff77g16/77fffff7g27/d7ffff7g12",
  "/7g10/dg11/7ffffff7fffff7ffffdg11/7g24/7fff7ff7ff5f55g17/dff5dfdg20/d5f5fffffffffdddff",
  "d7f5ff7f77g152/dg11/dg23/dddg21/dfdfffdg43/dfff7f7fff5ffffddg23/5f5fffdfdfffdfffffff5f",
  "f5g33/7ff7g11/7ff7ff7g26/7ff7g11/77ffff7ff7fffff7g131/7ffff7ff7f7fff7fffffffff7fffffff",
  "7g45/7f7fffff7g14/77ff7ffff7fffffff7fff7fffffffff7g20/7ff7ffffffff7g11/77g31/7f77g11/5",
  "5ffffdffffdffffff7ffffffdg11/7fffff5ffff5ffffdfdfffd57ffff57ffff5ffffdg23/77g23/7ffff7",
  "g24/7g11/7fffff7fffff7ffff7g24/7f7ff7fffff7dfdffd7f7g23/7ffffddfff7f7fffdddffdffffffff",
  "5fff5ffffdg25/ddffffddff5dg12/dfff7dfdg21/dfdffdffdffdffffffdffff5g132/7ff7f75fd5f77g1",
  "7/5fdfffffdg27/dffffd5ff5fddfdffddffdfdg23/77f7ff7f7fff7ffffff7f7ffffffff7g12/777fffff",
  "ffff7f7fffffffff77ffff7f7ff7fffff7g12/7f7ffffff7f7g21/7g27/7f7fffff7g20/7ffff7g12/7fff",
  "f7"]

/-- Packed bitset 44 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask44 : Nat := sunMask% [
  "g30/dfdffdg26/dg161/7g41/77g10/77g16/7g76/7g29/7g28/7ff7ffff7g18/dff5g24/dfdfffffffffd",
  "dfffdfffff7f7g165/dg47/dfffffdg43/dfffffffff5g29/7fdfffffdfffdfffffffdff5g243/7ffff7g1",
  "8/7g55/7fffff7g23/7g11/7fffffffff7g23/7ffffffff7g11/7g32/7f77g11/5fffffdg11/7g29/5g10/",
  "d5fffff5fffff5ffffdg23/7g24/7g29/7g11/7fffff7fffff7ffff7g26/7ffffffff7dfdg35/dfffff7ff",
  "fffdg11/5fffdffffdg49/dg28/dfdfffffdfffffffffdg137/7ff7ff7fffff7g59/5fffffdg34/77f7g26",
  "/7g12/7f7fffffffff7f7g15/7f7ff7g20/7g111/"]

/-- Packed bitset 45 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask45 : Nat := sunMask% [
  "g20/dg14/dg188/7g41/77g28/7g40/7g23/dg29/dg11/7g28/7ff7ffff7g18/dff5g23/dff5fffffffffd",
  "fdffdfffff7f7g165/dg47/dfdfffdg43/dfff7fffff5fffffdg23/7fffffdfffffdfffffffdff5g48/7ff",
  "fff7g26/7ff7g11/7fffff7ffffffff7g131/7g23/7g55/7fffff7g23/7g11/7fffffffff7g23/7fffffff",
  "f7g11/7g32/7f7g138/7g29/7g11/7fffff7fffff7ffff7g144/dg12/dffffdfdg32/dffffffdffffdg132",
  "/7ff7ff7fffff7g17/5fffffffdg27/dfffff5ff7ffdfdg32/77f7ffff7fff7ffffff7g10/7g12/7f7g27/",
  "7f7ff7g18/7f7g111/"]

/-- Packed bitset 46 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask46 : Nat := sunMask% [
  "g30/dffffdg26/dffffffffdg152/7g41/7g29/7g35/7g53/7g16/7g24/7g249/dg23/ddg22/dfdfffdg43",
  "/dg39/7fdfffdfffffdfffffffdg251/7ff7g23/7g47/7fffff7g18/7ffff7g11/7g30/7g11/7g11/7g34/",
  "7g113/7g24/7ffff7g24/7g11/7fffff7g10/7g133/ddfffffdg21/dfdg21/dg17/dg137/7ffff7fffff77",
  "g100/7ff7ff7g23/7g12/7f7fffffffff7f7fffffffff7fffff7f7ff7fffff7g12/7f7g111/"]

/-- Packed bitset 47 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask47 : Nat := sunMask% [
  "g18/dfdffddfffffdffffdg13/dfffdfdg10/dddfffdffffdg30/7ffff77f7fff5d5ff5ffffff5ffdff5df",
  "ff5ddddffffffff7d77fd5d55fffff7ffffffff7ff7g26/7f7g11/7ffff77g11/7ffff7f7f7g14/77fff77",
  "7fffff7g11/7fff77ff7g25/7fffffd7dfdf77ffffffffdfffdfff5fdfdfffdfffffffffdfffff57dffff7",
  "ffffdfdfdfffdfdf5fdfffffffdg14/7fff77ffff5f5dg14/dffdff55fdg20/55fdffffffffddddffdffff",
  "f7f7g135/77f7ffdfd5ff7ffffddfdffdffffff57f5fdg12/7ff7fdffffff7f7fffffffff5ff5fd575fff5",
  "ff7fdg14/77g14/7fffffffdfff7fffff5ffffddg23/7fffffdfdfff5ffffdffdffdg23/7g12/7g11/7fff",
  "ff77g22/7ff7ff7g11/7ff7ff7ff7fffff7g129/7f7ffff7ffff7fff7g15/7f7g43/7f7f7g20/77fff7fff",
  "7fffffff7fff7g30/7ff7ffffffff7g44/7f77ffff7ff7fffdddfffffdffdff7fff55fdf5fdddg15/57fff",
  "7ffffffdddff5fffffd55fffdffffdg24/7g17/7fffff77fff7g19/7g16/7fffff77ffff7g131/7ffff7fd",
  "5fff7d5ff5dg12/dfff7dfdg10/d7fff7f7fff7f7ffffddffdfffffd5f5ff5g20/7g111/7ff7f77ff7ff7g",
  "11/dfffff5ff5ffffddg23/7ffdfffff5ff5fddfd7f55ff7fdg19/7fff77f7ffff7fff7ffffff7g10/7g12",
  "/7f7ffff7ffff7f7g15/7f7ff77g17/7f7ff7f7f7f7fffffff7fff7g37/7f7fffff7g20/7g17/7ffff7"]

/-- Packed bitset 48 in the quad geo1r10pos z certificate. -/
noncomputable def certificateQuadGeo1R10PosZMask48 : Nat := sunMask% [
  "g20/dg14/dg41/dg146/7g24/7g16/77g63/dfffff7g13/dg29/dfffffffffdfdfdfffffdf5fdfffffffdg",
  "24/df5g15/dffdffdg23/dffdfffffffffdfdffdfffff7f7g153/dg11/dg47/dfdfffdg47/7fffff5fffff",
  "dg23/7fffffdfffffdfffffffdffdg48/7fffff7g26/7ff7g11/7fffff7ffffffff7g131/7fffffffff7ff",
  "f7g15/7f7g47/7g20/77fffffff7g11/7g33/7ffffffff7g44/7f7g114/7g17/7fffff7ffff7g36/7fffff",
  "7fffff7g138/ddffffdffffdg12/dg39/dfffffddffffdg132/7ff7ff7fffff7g11/dfffff5ff5ffffdg27",
  "/dfffff5ff5fddfdg40/7g10/7g23/7f7g27/7f7g21/7f7ffffffff7fffffff7fff7g39/7fffff7g20/7g2",
  "3/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R10PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R10PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R10PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R10PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R10PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R10PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R10PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R10PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R10PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R10PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R10PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R10PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R10PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R10PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R10PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R10PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R10PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R10PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R10PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R10PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R10PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R10PosZMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R10PosZMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R10PosZMask23
private noncomputable def m25 : Nat := certificateQuadGeo1R10PosZMask24
private noncomputable def m26 : Nat := certificateQuadGeo1R10PosZMask25
private noncomputable def m27 : Nat := certificateQuadGeo1R10PosZMask26
private noncomputable def m28 : Nat := certificateQuadGeo1R10PosZMask27
private noncomputable def m29 : Nat := certificateQuadGeo1R10PosZMask28
private noncomputable def m30 : Nat := certificateQuadGeo1R10PosZMask29
private noncomputable def m31 : Nat := certificateQuadGeo1R10PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo1R10PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo1R10PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo1R10PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo1R10PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo1R10PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo1R10PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo1R10PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo1R10PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo1R10PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo1R10PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo1R10PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo1R10PosZMask42
private noncomputable def m44 : Nat := certificateQuadGeo1R10PosZMask43
private noncomputable def m45 : Nat := certificateQuadGeo1R10PosZMask44
private noncomputable def m46 : Nat := certificateQuadGeo1R10PosZMask45
private noncomputable def m47 : Nat := certificateQuadGeo1R10PosZMask46
private noncomputable def m48 : Nat := (sunMask% ["g2160/"])
private noncomputable def m49 : Nat := certificateQuadGeo1R10PosZMask47
private noncomputable def m50 : Nat := certificateQuadGeo1R10PosZMask48
private noncomputable def m51 : Nat := (sunMask% ["g2160/"])
private noncomputable def m52 : Nat := (sunMask% ["g2160/"])
private noncomputable def m53 : Nat := (sunMask% ["g2160/"])
private noncomputable def m54 : Nat := (sunMask% ["g2160/"])
private noncomputable def m55 : Nat := (sunMask% ["g2160/"])
private noncomputable def m56 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [24148, 54010, 17100, 49192, 19380, 17147, 31497, 33676, 53199, 17256, 25199, 23724, 13761,
    76480, 46080, 33810, 31254, 13913, 254, 343, 13797, 124671, 49463, 159352, 71918, 39712,
    46587, 55943, 167905, 141525, 140085, 49403, 52547, 39162, 31027, 447, 208713, 80214, 14119,
    14398, 126894, 91206, 54233, 66037, 6710, 193048, 61888, 34215, 38841, 14501, 150101, 90796,
    86151, 125774, 71989, 31041, 38921, 19863, 72368, 110763, 39043, 97557, 68692, 54072, 18850,
    39750, 6052, 46453, 5996, 145332, 47684, 34726, 23542, 164675, 98547, 7281, 73146, 30002,
    6737, 50375, 34520, 62916, 23932, 140266, 127747, 14774, 159384, 102219, 54804, 62900, 46856,
    141816, 14755, 121648, 143687, 145631, 63365, 109083, 15740, 20667, 148695, 82395, 24612,
    63923, 47047, 112246, 174848, 57074, 114187, 187437, 176077, 27171, 41851, 36105, 71403,
    54797, 36199, 183828, 92730, 99135, 82458, 90213, 15867, 26911, 15900, 153243, 130279, 68603,
    61822, 154627, 97846, 30408, 73638, 8220, 115747, 41696, 92716, 15259, 139389, 63452, 8002,
    3065, 66310, 143759, 51759, 105535, 119875, 40745, 20776, 24684, 41818, 30202, 109303, 66251,
    36140, 119925, 41274, 8665, 99084, 94812, 95577, 179548, 78987, 47938, 119191, 87609, 141915,
    154409, 155616, 71051, 69322, 8827, 47996, 101915, 150649, 155079, 153332, 118209, 36294,
    8930, 63831, 8945, 55092, 181427, 22264, 221131, 182101, 201041, 212944, 123359, 207847,
    192608, 43385, 10636, 43401, 151444, 96012, 142461, 142474, 188862, 53887, 128231, 221771,
    167005, 202369, 16290, 176239, 203473, 86526, 99745, 52164, 198947, 144615, 169636, 99790,
    207009, 207071, 210723, 11128, 149316, 86324, 130642, 114446, 133022, 48564, 74585, 21233,
    182270, 213082, 60319, 83696, 179786, 217887, 221588, 156536, 109743, 74891, 38171, 189341,
    208980, 48960, 208999, 114538, 196299, 114567, 164347, 118937, 200812, 45335, 108229, 221698,
    170703, 65315, 45368, 125451, 178280, 162413, 52320, 216384, 160942, 189460, 100887, 38432,
    152703, 29404, 84692, 118711, 89803, 70485, 165967, 197092, 118730, 152780, 164534, 108410,
    200127, 78814, 76235, 117783, 196701, 152849, 108466, 194083, 129444, 170502, 168271, 167663,
    223334, 13303, 113624, 110123, 200704, 29553, 170526, 129489, 210908, 183246, 65831, 62381,
    52454, 168940, 221777]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [13530, 18678, 134130, 38715, 46004, 5540, 118837, 13565, 38772, 81761, 32604, 101328, 153583,
    30717, 31056, 31677, 50894, 61025, 19604, 122216, 103634, 153228, 21584, 155416, 50829,
    121749, 23976, 110163, 141061, 135060, 80163, 199048, 13744, 86117, 5739, 34472, 33807, 65897,
    50835, 327, 61070, 84976, 162894, 19656, 24205, 134245, 31267, 25552, 183312, 2416, 13938,
    14149, 34594, 47181, 39851, 56213, 176656, 8325, 154268, 7069, 85217, 128141, 68131, 62628,
    18865, 39020, 46324, 1309, 1412, 32860, 34845, 51341, 77044, 101799, 15674, 21763, 56693,
    81728, 7932, 20625, 36371, 77340, 87536, 102225, 63636, 157535, 31123, 140428, 8814, 66520,
    166660, 73895, 110787, 191980, 23132, 222325, 93563, 83190, 188134, 127199, 184122, 146792,
    128920, 219247, 223357, 202596, 104223, 50166, 221185, 81111, 16942]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [21561, 38757, 17412, 21528, 134169, 96733, 34318, 56392, 147878, 46216, 78259, 61001, 25325,
    130741, 61309, 70919, 25226, 26432, 35248, 71775, 105150]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [17412, 46216, 29710, 59542, 213, 61001, 25226, 148444, 90522, 55811, 31350, 96733, 150267,
    56392, 147878, 54393, 112189, 80587, 111887, 128764]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [21559, 90781, 21528, 134169, 78259, 56393, 147878, 62778, 24330, 130741, 61309, 70919, 34333,
    136005, 86754, 25325, 82094, 9274, 71775, 69374, 160165, 102812, 105150, 45947]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [38735, 134169, 17412, 29710, 78259, 62778, 46351, 31350, 96733, 56393, 147878, 86754, 35248,
    35920, 73753]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [18678, 38715, 46004, 13565, 38772, 118845, 59542, 101328, 32604, 153583, 30717, 17412, 61025,
    19501, 31677, 29710, 61001, 50835, 50894, 134838, 38987, 118991, 18728, 61087, 135060, 72036,
    31350, 72323, 13744, 124173, 183312, 34614, 96733, 101448, 153228, 84976, 55811, 60506,
    137074, 33807, 134245, 13938, 14149, 31723, 34594, 148444, 162894, 23976, 103388, 30917,
    65897, 72188, 31271, 25552, 31780, 936, 96548, 34472, 39020, 162871, 86754, 47181, 79173,
    39851, 62888, 1412, 56213, 125949, 120883, 31880, 7069, 101799, 67672, 46324, 1309, 32860,
    34845, 15189, 56693, 20625, 35920, 36371, 41741, 26691, 92879, 62030, 25338, 103998, 36497,
    73753, 64103, 30347, 109134, 18253, 91706, 73885, 163115, 97828, 80587, 112112, 111887,
    191980, 60143, 93561, 62259, 215978, 214781, 123454, 128920, 178904, 215477, 160378, 50166,
    216104, 183195, 219581, 182815, 139807, 192943, 117713, 154170, 29355, 192958, 190473, 216166,
    16900, 214249, 147770, 59391, 32419, 199027, 23909]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [5540, 134130, 81775, 19373, 25399, 25154, 121749, 21603, 19604, 90522, 80163, 103634, 147878,
    110163, 15527, 25658, 72250, 150267, 46216, 141061, 86117, 5739, 87279, 122216, 199048,
    150205, 76814, 68859, 21763, 112189, 77340, 157535, 31123, 222325, 208248]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [13530, 43, 38754, 161521, 38735, 25154, 38817, 59615, 127888, 19373, 46216, 225, 46287, 13998,
    110163, 81652, 168448, 213, 141061, 86117, 15527, 167944, 76814, 8325, 82085, 48426, 219614,
    91289]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [13530, 5540, 38735, 25445, 81761, 225, 130724, 6231, 50829, 121749, 147878, 86117, 327, 61070,
    80163, 110163, 141061, 5739, 46351, 150205, 51129, 176656, 85217, 68131, 199048, 122216,
    103634, 14443, 125659, 105391, 102225, 157535, 140428, 23132, 81111, 199483, 16942]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [13530, 38735, 38754, 25445, 59615, 225, 19373, 130724, 50829, 61071, 168448, 150267, 17362,
    141060, 15527, 81652, 103634, 34753, 14443, 103716, 76814, 82085, 36189, 120979, 56957, 68131,
    222325, 198935, 81111, 122009]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [13530, 38715, 5540, 13555, 25445, 101328, 21559, 130724, 134169, 61025, 50829, 55712, 90781,
    32515, 61152, 25534, 121749, 31267, 52903, 61070, 33807, 62778, 122216, 141659, 103634, 76597,
    153228, 78129, 61094, 162894, 39705, 199048, 23976, 17362, 55788, 134245, 21584, 31534, 34269,
    51129, 17513, 31056, 72093, 31799, 80183, 174765, 86754, 86117, 90633, 134849, 1067, 134951,
    56393, 167939, 154268, 127320, 15189, 35248, 18865, 61315, 52892, 34736, 47181, 22119, 46324,
    90918, 26552, 2416, 34845, 31880, 122673, 20625, 102225, 68131, 60549, 1412, 78281, 56209,
    34805, 51637, 77044, 101799, 105391, 59763, 59958, 68892, 36371, 131705, 17881, 173563, 63636,
    158420, 30268, 30863, 47888, 9274, 157535, 9314, 110480, 126146, 54973, 119204, 150915, 68583,
    64271, 102527, 207692, 114995, 205280, 129702, 160165, 188134, 102812, 4607, 50083, 167215,
    221876, 219627, 85701, 218421, 81111, 197106, 38282, 207354, 162430, 174598, 199483, 201814,
    127388, 218226, 29355, 204720, 198490, 79904, 76219, 162830, 152806, 65709, 16968, 181221,
    108813, 195173]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [134130, 46004, 18678, 153583, 46160, 118837, 38772, 81761, 78259, 46214, 141061, 655, 183312,
    24205, 50835, 24330, 80163, 19656, 22781, 7061, 13744, 110163, 130741, 61309, 70919, 34333,
    34472, 24369, 155331, 25325, 81728, 71775, 51942, 8790, 173901, 47616, 27512, 170362, 105131,
    105150, 153059]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [46004, 153583, 38772, 30717, 81761, 29710, 141061, 80163, 31350, 65897, 327, 34472, 24205,
    121742, 13744, 110163, 71982, 50835, 25552, 34594, 135060, 183312, 125659, 166739, 80678,
    14443, 40713, 73753, 53615, 8790, 27254, 27512, 23132, 191475, 170362, 195075, 153059]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [17179, 140024, 46160, 81761, 46187, 46214, 78259, 50855, 1569, 655, 38810, 19604, 121244,
    153184, 50835, 327, 71961, 19656, 24205, 79148, 110163, 130741, 141061, 46727, 86587, 55868,
    121742, 164694, 13744, 153712, 5756, 24330, 38951, 24369, 95267, 127927, 131135, 155331,
    77024, 63557, 111277, 71775, 164807, 47616, 27512, 67153, 195075, 105131]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [17179, 140024, 46160, 81761, 46187, 46214, 25428, 134838, 655, 19604, 34313, 121244, 31350,
    110163, 71961, 46727, 92367, 121742, 166739, 111277, 155344, 80197, 153712, 5756, 95267,
    131135, 155331, 77024, 165657, 72938, 63557, 53560, 27512, 56963, 18455, 59097, 195075,
    105131, 18663]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13530, 38715, 38735, 38754, 25445, 130724, 33393, 134838, 50829, 225, 29710, 32515, 25534,
    61071, 71982, 61152, 62778, 33807, 153228, 17362, 134849, 103634, 23978, 135060, 121749,
    31534, 46351, 31350, 718, 13744, 5791, 34490, 97486, 120873, 65897, 46399, 34736, 34269,
    131135, 31754, 56393, 127320, 72093, 92367, 96550, 47181, 95267, 54393, 34845, 154268, 80197,
    13938, 18865, 38987, 34594, 22119, 5972, 8996, 86754, 176826, 125953, 91527, 167957, 77044,
    61511, 68131, 111887, 82112, 49473, 26552, 162502, 103792, 56693, 35920, 8357, 61476, 131705,
    155765, 73753, 36189, 30863, 47921, 54973, 30321, 8814, 137546, 98357, 73847, 93128, 56957,
    102527, 136203, 175971, 98516, 168994, 215799, 18455, 28455, 94022, 44124, 219627, 4839,
    218421, 212239, 81111, 59067, 170362, 59097, 190380, 70271, 89630, 183112, 129778, 201814,
    218226, 200442, 190473, 216166, 208264, 16968, 181221, 49130, 104531, 153059, 199670, 108813,
    70676, 221570, 195173, 38698, 18663, 181599, 59530]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [13565, 46004, 30717, 38772, 134169, 32604, 59542, 5540, 153583, 101328, 61025, 50835, 55712,
    52903, 121742, 137074, 31056, 86117, 31267, 61315, 55811, 72036, 162894, 199048, 183312, 1412,
    18730, 34472, 46324, 60549, 61094, 122216, 56209, 90918, 51637, 15189, 59763, 35248, 40713,
    20625, 9014, 9274, 157535, 126146, 86268, 207692, 106850, 199483, 29355]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [18678, 13565, 38772, 46004, 30717, 101328, 153583, 59542, 32604, 17412, 81652, 31299, 61025,
    59615, 141060, 148444, 61094, 137074, 34472, 55811, 72036, 162894, 103716, 1412, 18730, 31271,
    183312, 92369, 114068, 129552, 67921, 20625, 9014, 79400, 51953, 106850, 50034, 62259, 208779,
    122009, 196439]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [17179, 140024, 81616, 134169, 61025, 141659, 5540, 55712, 31267, 5756, 76597, 46214, 19604,
    155344, 55788, 71961, 61094, 81652, 46727, 31799, 39705, 19373, 153712, 90633, 134951, 121742,
    210967, 166739, 17513, 121244, 134245, 61315, 1067, 46324, 6095, 60549, 122216, 34313, 56209,
    167928, 167939, 51637, 105391, 67921, 59958, 68892, 110366, 30268, 157535, 3170, 27512,
    160165, 50083, 199483, 127388, 29355, 79904, 117826, 181005]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [17179, 18678, 13565, 134169, 30717, 153583, 59542, 55712, 46214, 13738, 141659, 31299, 155344,
    81652, 121244, 61094, 72036, 731, 137074, 19373, 18730, 59615, 31271, 90633, 121742, 51637,
    67921, 17513, 31056, 46727, 31780, 31723, 148444, 56209, 114068, 20210, 9014, 130603, 54926,
    101832, 105598, 106850]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [13530, 13565, 17147, 38735, 18678, 161521, 38754, 5599, 49220, 61859, 46216, 25492, 52503,
    59589, 13744, 225, 124671, 59615, 153191, 31271, 38841, 71991, 81678, 134838, 130724, 159352,
    33807, 86538, 5791, 61071, 32604, 141060, 59542, 6052, 17525, 92367, 19923, 34724, 97444,
    154617, 51005, 158042, 52915, 62951, 148444, 54665, 55811, 97360, 72036, 17475, 119472, 718,
    19042, 103716, 39043, 936, 62900, 110467, 25881, 81652, 19980, 127902, 110302, 30791, 55505,
    22640, 148470, 97422, 104654, 22328, 95216, 23542, 14303, 6413, 119497, 14043, 34269, 81815,
    18850, 113847, 6867, 79202, 19682, 6995, 137074, 31780, 197015, 150189, 1217, 49473, 31723,
    24242, 194036, 34518, 54804, 61205, 62628, 18865, 23595, 34594, 5996, 14621, 68741, 32004,
    1697, 33449, 126953, 110217, 95691, 97994, 104755, 127757, 126964, 31370, 105446, 215543,
    174820, 92231, 70849, 92514, 33304, 149532, 59741, 122243, 56213, 92369, 130429, 141741,
    141814, 90942, 14751, 114828, 150568, 119810, 139389, 67979, 26814, 87027, 8827, 73847,
    163115, 80587, 61822, 92580, 128506, 128415, 59716, 2392, 102023, 145972, 97957, 134356,
    176694, 145881, 35271, 92676, 165657, 20625, 35920, 7943, 87442, 72899, 78211, 35475, 164868,
    163011, 166106, 101832, 82405, 82316, 9341, 98311, 158447, 109134, 69039, 149584, 98329,
    49926, 54428, 102434, 146016, 134501, 91698, 47129, 57235, 111887, 118209, 80059, 32240,
    33326, 30440, 8963, 8996, 125833, 86754, 162897, 34941, 137119, 7804, 73146, 46994, 105500,
    15189, 188277, 82146, 8341, 35373, 130603, 98711, 54260, 175568, 41274, 30268, 161887, 64103,
    72963, 47909, 30321, 66482, 30347, 92740, 63717, 200829, 137546, 87817, 114717, 51244, 9393,
    145057, 150714, 134553, 53063, 104035, 136207, 51536, 103823, 27359, 137242, 112146, 122856,
    35835, 120883, 154268, 178313, 122697, 27199, 36199, 9314, 40770, 22516, 105789, 130279,
    20990, 191980, 51953, 36294, 30458, 9462, 53654, 197060, 127954, 48115, 202296, 196832,
    174140, 21810, 106110, 42359, 214882, 60199, 60212, 102542, 127328, 163305, 217988, 104090,
    88113, 198175, 187602, 165491, 193284, 71204, 3630, 158565, 3637, 109478, 94979, 196710,
    220333, 186513, 181234, 202334, 217391, 122361, 10183, 88288, 16107, 57774, 64879, 64886,
    166871, 146504, 21166, 57806, 206496, 3785, 221640, 32317, 205160, 151331, 16153, 97150,
    33030, 21178, 57846, 3859, 214499, 116570, 43262, 106674, 85996, 213504, 146567, 149464,
    186762, 163504, 190799, 114429, 88457, 217513, 204974, 149737, 50034, 85798, 221662, 18455,
    160144, 186286, 178798, 175864, 216521, 126617, 198947, 160315, 219614, 99790, 126644, 162197,
    179701, 205638, 93935, 116992, 160332, 112762, 219247, 141352, 94022, 109692, 172609, 88905,
    102939, 74691, 80067, 195686, 4670, 107247, 88936, 169888, 80127, 184175, 50166, 156538,
    109743, 74891, 58392, 94154, 189185, 172694, 189626, 155159, 196140, 170651, 62599, 197473,
    138666, 138716, 190881, 122727, 89219, 122486, 100285, 164096, 194856, 37864, 188467, 18475,
    221687, 84113, 52237, 194871, 48794, 188497, 105083, 221972, 188565, 24941, 12180, 129156,
    100457, 125198, 182492, 172981, 107842, 113122, 48861, 147385, 147398, 145354, 205061, 109975,
    144045, 129276, 105098, 100743, 174308, 38087, 197110, 38171, 180824, 121952, 156968, 201768,
    205996, 160942, 61729, 108335, 190473, 212870, 13108, 45676, 152954, 25088, 122582, 214253,
    59391]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -1, 2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [54010, 43, 13609, 144114, 19373, 46004, 31497, 38715, 17100, 25445, 134217, 50894, 118845,
    22315, 65897, 76484, 144171, 23724, 153583, 17310, 53199, 343, 61119, 136422, 14308, 39712,
    54233, 168448, 23756, 135060, 108901, 213, 14528, 61087, 162894, 62767, 23928, 54072, 80504,
    17412, 33726, 13623, 18728, 13998, 52515, 125774, 46080, 5773, 14149, 50375, 96548, 140085,
    113983, 25892, 13938, 34579, 38987, 34472, 39016, 15527, 80289, 60901, 140266, 125949, 131652,
    63898, 63460, 64073, 62411, 46453, 68692, 62693, 92599, 39936, 54624, 155469, 8251, 103388,
    7663, 56421, 76814, 34845, 40644, 7069, 143736, 7932, 20667, 162977, 131705, 82395, 82085,
    47047, 8002, 66249, 24016, 8665, 3163, 197140, 54973, 3195, 192431, 18253, 105598, 49980,
    2948, 93039, 57452, 95391, 131924, 207912, 181383, 178602, 197319, 18395, 212944, 207847,
    151444, 216235, 144615, 189111, 4839, 74784, 189341, 52723, 125248, 59309, 45401, 216384,
    141101, 195033, 29404, 192958]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [23493, 138, 50835, 134245, 30751, 38817, 17347, 79173, 54575, 39203, 130799, 39750, 153203,
    1192, 47181, 46324, 62794, 68810, 112189, 99045, 54797, 109321, 119231, 200962, 203898,
    194406, 27806, 200483, 178280, 143466]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [23493, 138, 13546, 33676, 49640, 71961, 61024, 17347, 54575, 39750, 30743, 130799, 59843,
    153203, 47181, 147789, 49696, 79173, 14512, 62794, 137121, 82039, 67028, 18146, 54797, 203898,
    196998, 207940, 143384, 143466]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [23493, 49192, 32515, 30751, 33676, 6778, 54575, 71961, 147795, 49640, 39750, 6737, 49696,
    14512, 62794, 694, 111679, 63180, 54797, 36189, 119231, 188199, 217282, 203898, 178280,
    143466, 216166]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [23493, 30743, 33676, 49640, 71961, 55800, 39750, 6479, 38817, 153203, 14512, 39426, 137121,
    111679, 137459, 15804, 41839, 36189, 2802, 188199, 9703, 203898, 181781, 27806, 27810, 198786,
    207940, 204092, 216166]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [23493, 54010, 41, 13609, 19373, 5644, 94638, 49640, 33676, 50894, 33726, 38787, 186151, 61887,
    61024, 136957, 141138, 61119, 6479, 65897, 71925, 81497, 136070, 314, 30743, 125774, 17310,
    343, 51108, 62767, 213, 18728, 155379, 22315, 141525, 187366, 31530, 39426, 108901, 125402,
    17412, 13623, 144171, 130833, 56029, 38817, 17436, 355, 944, 14149, 96548, 38987, 14512,
    54624, 111684, 919, 62411, 25892, 153203, 145332, 38919, 46483, 34579, 34472, 135207, 39936,
    155469, 137121, 178541, 82039, 67028, 122909, 18146, 63217, 137459, 9031, 162977, 8377,
    131705, 113983, 82085, 47047, 41839, 66249, 64073, 8027, 2802, 54973, 47537, 192431, 18253,
    154631, 18339, 207912, 181781, 27810, 197319, 18395, 186143, 181029, 93519, 203134, 70213,
    140595, 196998, 207940, 195033, 192958]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [17100, 13546, 144114, 94623, 138, 17347, 46542, 13938, 66095, 14308, 56011, 39712, 67049,
    121547, 30202, 119945, 15303, 69050, 131924, 29404]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [50274, 138, 14308, 19678, 17518, 71387, 17347, 185978, 56011, 17100, 46079, 13546, 46542,
    31080, 33592, 66095, 51634, 67049, 121547, 7877, 53543, 126090, 69050, 20431, 112112, 69916,
    45401, 29327, 29354]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [17100, 144114, 155344, 71961, 13938, 71387, 14308, 92599, 121547, 7877, 82395, 162264, 36189,
    188199, 9703, 45401, 29327, 29404]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [50274, 17518, 71387, 46079, 56011, 39251, 46542, 55448, 51189, 840, 33592, 66095, 67049, 7877,
    53543, 126090, 36189, 121360, 20431, 69916, 196730, 132486, 173931, 183661, 29327, 29354,
    38520]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54010, 19373, 33676, 49192, 25445, 94624, 49640, 110152, 53199, 71982, 80197, 126907, 23724,
    22571, 22315, 76480, 65897, 61152, 18730, 17310, 343, 155344, 31530, 31254, 71961, 61885,
    135060, 91266, 108901, 13998, 39426, 54233, 148342, 30743, 118108, 60666, 140085, 39162,
    101286, 731, 39251, 60450, 101224, 147795, 90796, 97486, 141525, 13938, 14501, 31350, 72093,
    50375, 101549, 23928, 153248, 14512, 6906, 125774, 20089, 14647, 47684, 164675, 96550, 38987,
    87280, 95300, 140266, 55033, 101522, 34578, 54072, 1632, 105835, 145855, 92793, 111679, 78944,
    67921, 140772, 63923, 41831, 121352, 122963, 64073, 14473, 71051, 15896, 47986, 73895, 105598,
    169092, 134849, 19742, 59859, 61389, 67722, 34845, 7339, 159384, 20210, 63217, 69106, 56693,
    115747, 66293, 131705, 82395, 47047, 8002, 87556, 61511, 164779, 53519, 36140, 24016, 36189,
    155882, 145941, 47921, 157483, 165452, 3220, 71036, 26884, 101913, 30380, 93128, 67339, 73599,
    90832, 68131, 154627, 145075, 180258, 49980, 93039, 137435, 166713, 85203, 188199, 106052,
    9703, 137661, 217282, 181383, 181781, 124319, 27726, 210537, 220594, 219209, 3523, 125438,
    198786, 132292, 102721, 194521, 43138, 10250, 70105, 214477, 110956, 208001, 203134, 80391,
    215799, 213326, 212944, 207847, 106850, 142461, 203473, 209311, 99768, 156395, 189111, 103595,
    148570, 133008, 48564, 83722, 100159, 196077, 84360, 12604, 139771, 178280, 59299, 45401,
    129778, 201814, 189460, 29385, 29404, 216166, 175345, 152870, 16942]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [24148, 38715, 19380, 46004, 30717, 31497, 17100, 13761, 33393, 13793, 17412, 153583, 50829,
    23756, 39712, 101448, 25552, 34472, 86151, 54097, 111737, 32515, 39750, 39016, 76814, 46856,
    46080, 145332, 62693, 14774, 159598, 113983, 82085, 8814, 57186, 175971, 73638, 83696, 109716,
    59067, 189341, 108494, 208264, 183246]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 13609, 17100, 103677, 17229, 33684, 5644, 31497, 355, 13623, 14528, 49452, 23756, 144171,
    153583, 71925, 23818, 125402, 17412, 33407, 62767, 34472, 196787, 65922, 130887, 46080, 25892,
    46483, 62693, 125646, 51108, 76814, 8377, 82085, 141138, 39750, 944, 46453, 153203, 134788,
    47699, 39016, 92599, 155469, 128436, 14774, 18146, 143736, 200135, 159598, 113983, 173570,
    96290, 2802, 18339, 42390, 197319, 181029, 28317, 74784, 141101]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [24148, 19380, 31497, 17229, 103677, 33684, 17100, 25534, 76444, 13761, 55712, 141659, 23756,
    13793, 13913, 17362, 355, 46493, 50829, 121244, 34490, 47699, 103634, 121742, 33393, 46080,
    72368, 46856, 40250, 148695, 32515, 866, 14078, 8324, 14774, 207762, 56932, 40876, 201041,
    192608, 43385, 83700, 170502, 208264]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [19380, 17229, 18769, 103677, 5644, 78907, 25552, 23756, 71925, 355, 76444, 130512, 55712,
    121244, 46079, 55448, 13711, 46493, 39194, 33393, 92326, 134788, 31612, 30825, 124988, 14189,
    122211, 13738, 153712, 47699, 62693, 61132, 98634, 919, 25892, 34451, 207113, 34473, 39016,
    114059, 63308, 40250, 113983, 35504, 95829, 57186, 112084, 32515, 944, 134407, 49691, 14078,
    90882, 92638, 15575, 90644, 147903, 134761, 145901, 130581, 162262, 101813, 135731, 49915,
    79523, 95852, 64249, 82471, 40876, 18338, 175971, 42388, 166777, 52048, 197319, 64781, 27969,
    189097, 194597, 50083, 185468, 211313, 219555, 185781]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [32687, 13609, 19373, 32464, 13580, 33676, 5644, 94624, 134168, 49640, 71961, 25552, 33407,
    25541, 160, 17518, 78109, 31530, 76475, 155344, 22315, 71925, 17229, 38787, 61152, 76484,
    141138, 126907, 23756, 130512, 141525, 18730, 110152, 62767, 13623, 355, 14528, 39344, 61024,
    121244, 46079, 55448, 61885, 13711, 162251, 14211, 80504, 731, 6987, 49452, 55800, 54072,
    30743, 92326, 17982, 67913, 944, 61316, 34451, 47699, 840, 23928, 38987, 71387, 61087, 25800,
    39426, 56029, 134788, 46483, 39016, 39251, 125646, 90882, 60450, 125406, 122211, 25892,
    134284, 153203, 134407, 34578, 34473, 59636, 14512, 144832, 114059, 155587, 163000, 148067,
    14253, 96548, 33592, 62693, 49691, 1632, 137121, 128436, 78944, 90644, 14647, 176732, 118854,
    80318, 158735, 135855, 124522, 63308, 18146, 63217, 162977, 8377, 113983, 158412, 162262,
    119908, 41855, 173570, 64073, 2802, 155831, 26915, 57186, 64249, 112084, 55033, 919, 51174,
    134849, 19742, 150056, 207113, 76619, 94723, 177298, 67722, 155461, 47277, 147837, 7309, 7339,
    40974, 81215, 32878, 150491, 56479, 137173, 101774, 103394, 178174, 87015, 114130, 40644,
    134761, 187453, 56299, 7877, 69106, 200135, 82371, 53466, 159598, 8415, 82395, 8457, 110844,
    63923, 47047, 35492, 41839, 73745, 61511, 135731, 122963, 96290, 163139, 36189, 51799, 155882,
    197140, 121360, 165452, 3220, 49915, 140434, 101913, 73539, 97810, 30380, 112077, 82471,
    40876, 47638, 145079, 2949, 22374, 188199, 137661, 42388, 181781, 52048, 198786, 64781,
    199212, 171619, 83046, 186143, 208001, 106735, 127166, 194597, 213022, 142708, 104894, 99916,
    75374, 194826, 197542, 133653, 214560, 207940, 125248, 193960, 208368]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [23493, 54010, 41, 49192, 13738, 343, 65897, 61119, 118108, 17310, 187366, 144171, 145766, 6479,
    17436, 80197, 71982, 108901, 136070, 71520, 51108, 125774, 17412, 13938, 65922, 2360, 137459,
    131705, 154627, 18339, 105598, 82597, 219094, 197319, 210577, 181029, 110956, 203134, 45401,
    201814, 141101, 29404, 216166]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [23493, 45991, 41, 50274, 17130, 61119, 343, 5552, 144163, 25172, 17436, 110619, 136949, 81497,
    187366, 108901, 51108, 136070, 71897, 155379, 191279, 130716, 40399, 39936, 98046, 30180,
    1856, 121270, 80047, 92728, 47537, 18339, 93039, 144208, 197319, 210577, 196730, 132486,
    203134, 184820, 166270, 114538, 197006]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [54010, 5552, 17130, 49192, 103677, 65897, 80197, 76427, 25445, 153712, 131106, 23818, 60666,
    135060, 140333, 13738, 17436, 118108, 108901, 53199, 31254, 153248, 6906, 135960, 40399,
    15896, 50375, 47684, 134951, 31350, 61132, 61389, 98634, 40250, 143736, 115747, 102267, 41406,
    71036, 19027, 93128, 134802, 70907, 98932, 205536, 169092, 106052, 27969, 203134, 189097,
    208354, 151778, 162385, 185781, 201814, 216166, 219302, 153538]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [45991, 41, 27, 54002, 17130, 5552, 136949, 153712, 71897, 33948, 51108, 187366, 118108, 49192,
    134216, 17436, 153256, 149167, 135960, 6079, 47684, 66095, 61389, 40399, 2360, 56193, 1755,
    90973, 118184, 47537, 64741, 196730, 132486]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [24148, 54010, 17179, 19380, 5560, 110460, 134169, 25199, 23724, 130724, 33393, 13761, 46214,
    76480, 25428, 25445, 38810, 17513, 32515, 121244, 17362, 71989, 141659, 55712, 19604, 126907,
    24298, 55923, 19765, 61132, 167905, 39426, 39705, 25575, 34269, 31056, 80197, 71982, 90781,
    14078, 127886, 14094, 113755, 194036, 56107, 21537, 49473, 31041, 39286, 46399, 62778, 153712,
    62047, 134849, 6095, 14331, 34430, 121742, 34313, 61231, 113810, 66037, 131135, 143622, 6737,
    155331, 46727, 23544, 31754, 62900, 47181, 81680, 154313, 131327, 161734, 189717, 14691,
    72384, 134446, 34490, 26090, 207106, 22119, 134951, 125659, 176728, 153789, 167939, 158704,
    176690, 14932, 39748, 59636, 95267, 7281, 125945, 159384, 167957, 30002, 127320, 34999,
    122230, 49265, 92326, 13942, 141737, 7453, 31880, 95544, 56716, 79411, 62167, 41081, 56727,
    9062, 111829, 9181, 60621, 176851, 87556, 184882, 161190, 101813, 30264, 159542, 67280, 73779,
    77425, 98286, 78987, 54973, 85183, 126109, 8814, 131568, 87043, 115312, 118223, 104735, 27512,
    30440, 111954, 47394, 143731, 67921, 22941, 92716, 8357, 94859, 120080, 95769, 3044, 63495,
    36474, 158380, 105535, 40745, 95807, 207747, 61958, 119908, 159530, 36130, 105722, 2792,
    24507, 99084, 2129, 26843, 3170, 126146, 30321, 98309, 155616, 158447, 15916, 101913, 166147,
    124274, 73847, 50520, 136841, 77151, 93014, 2930, 180258, 48069, 40915, 102527, 104035, 60168,
    8934, 63831, 55092, 201480, 182101, 135429, 155019, 207847, 208726, 154029, 74041, 74062,
    193681, 112648, 178379, 77563, 28302, 52700, 157792, 18455, 93753, 161309, 216521, 130488,
    172464, 127601, 176283, 169657, 112745, 192666, 173659, 74556, 107143, 83582, 44071, 169859,
    28717, 74856, 153463, 202773, 201735, 197570, 213250, 38185, 59097, 117611, 65081, 114538,
    204059, 201768, 67533, 211014, 121130, 196338, 157028, 129313, 68387, 164403, 164421, 212826,
    100797, 219350, 185781, 179216, 220974, 120699, 117738, 190473, 164500, 162658, 89771, 152748,
    91540, 219369, 221432, 195075, 164534, 200127, 194277, 124080, 170502, 192980, 84831, 195354,
    201203, 120783, 162692, 117993, 66990, 110594, 181221, 209495, 199670, 108757, 79973, 108813,
    212204, 221570, 195173, 113715, 76412, 124130, 108818]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [13530, 49192, 33676, 17147, 140024, 46160, 61025, 71918, 29825, 122216, 155344, 13913, 121749,
    103634, 17256, 24256, 31031, 39231, 153184, 135016, 31267, 6647, 120873, 175539, 23976, 90633,
    95647, 90565, 71961, 55868, 79148, 91206, 81497, 141525, 86117, 38951, 60678, 6196, 5756,
    18865, 34520, 80183, 19042, 125953, 61070, 72093, 97557, 47684, 164679, 34736, 86151, 56393,
    92463, 46856, 22359, 105391, 63365, 5992, 35014, 62690, 1040, 14501, 129929, 79192, 130155,
    178540, 102183, 77028, 102219, 35248, 150587, 72938, 164807, 102397, 30408, 33884, 61315,
    52836, 54804, 61147, 150441, 141816, 14774, 77044, 178305, 51357, 166679, 54892, 70951, 15740,
    131705, 24612, 150606, 142012, 109303, 63557, 64092, 71735, 157535, 9314, 105930, 87609,
    99142, 73013, 26911, 69322, 47986, 47616, 15475, 69092, 20453, 56963, 85203, 32261, 32981,
    30458, 68170, 73654, 106044, 168994, 24847, 77544, 188134, 102812, 217887, 100040, 54351,
    173237, 111042, 217938, 160942, 199483, 201814, 204720, 76219, 152806, 76233, 211587, 13058,
    196701, 129489, 76294, 52452, 70693]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [61012, 5540, 81616, 29770, 130741, 81761, 174765, 33810, 86587, 33416, 13746, 343, 50855,
    14119, 68692, 1569, 140085, 33807, 254, 356, 31593, 29852, 6041, 34782, 61094, 164694, 1772,
    101328, 46187, 19558, 38841, 18850, 6052, 38921, 52892, 24369, 46324, 1202, 127927, 25818,
    167903, 120888, 98998, 109083, 115747, 148695, 71403, 71775, 162189, 153243, 131587, 67473,
    157718, 212944, 210723, 37096, 196299, 38258, 65192, 67153, 174598, 127388, 195733, 182965,
    181005, 18663]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [31497, 19373, 5540, 81616, 53199, 174765, 13812, 50855, 52547, 46080, 33810, 254, 124671,
    159352, 14119, 164694, 134838, 6041, 145332, 68692, 34782, 61094, 171677, 73146, 46187, 343,
    38841, 6052, 38921, 46324, 140085, 26460, 109083, 115747, 148695, 139389, 63452, 71403, 36189,
    71036, 153243, 131587, 8220, 212944, 196299, 38258, 65192, 52320, 174598, 108466, 195733,
    182965, 181005, 18663]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [134130, 19373, 13537, 153572, 5665, 61012, 130741, 81506, 5540, 29770, 101286, 101328, 13812,
    19431, 62991, 164694, 1772, 67577, 50855, 356, 171677, 134838, 6041, 961, 1569, 76743, 34338,
    24369, 46324, 34782, 40244, 105358, 98998, 78410, 40771, 131587, 137421, 146566, 77614, 11385,
    37096, 220214]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [5489]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13530, 49192, 33676, 17147, 19373, 46174, 53199, 134838, 13913, 121749, 61152, 31350, 155344,
    31271, 24256, 153765, 23978, 90633, 68692, 81652, 101224, 171677, 137074, 120873, 141525,
    71961, 60678, 91527, 31254, 18865, 34578, 91206, 164694, 19042, 105500, 22640, 54072, 161540,
    56393, 176826, 130155, 35248, 47684, 59859, 164679, 34736, 72193, 14501, 97486, 46856, 77987,
    40244, 105391, 63365, 26884, 69092, 85203, 73654, 72093, 6052, 54804, 46493, 166571, 14774,
    35231, 98674, 155486, 69106, 166679, 20259, 115747, 131705, 24612, 63923, 150587, 63452,
    142012, 20841, 109303, 56889, 61511, 63559, 174841, 36167, 131266, 30863, 9314, 40771, 141283,
    101627, 69322, 19027, 93128, 73885, 73599, 98932, 145057, 134553, 98486, 51953, 22193, 32261,
    30458, 168994, 140155, 212944, 4197, 151743, 220828, 11319, 156536, 100159, 52320, 103133,
    201814, 222803, 204720, 108410, 16888, 196701, 194083, 129489, 210908, 108662, 157365, 49130,
    195142, 70693, 68482, 38698, 18663]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [140024, 31497, 61025, 46080, 124671, 86117, 103634, 5791, 159352, 122216, 19682, 17256, 240,
    13812, 14119, 52547, 210967, 154268, 33884, 81678, 101522, 38921, 96550, 61147, 140085, 31027,
    79192, 73146, 177231, 109083, 33810, 343, 38841, 61315, 5996, 145332, 14168, 86151, 6196,
    22660, 178540, 77024, 15740, 148695, 139389, 47047, 71403, 157535, 71036, 26911, 47986,
    153243, 15475, 8220, 68170, 203473, 190105, 217887, 160942, 199483, 29404, 108466, 195733,
    70676, 181005, 181599]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [5489]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [5489]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [5489]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [5489]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [5489]
private theorem eq55 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [5489]
private theorem eq56 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,3,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,1,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,3,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,1,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-1,2) (1,1,0) R10.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 19 dirs17 dirs19 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo1.R10.PosZ
