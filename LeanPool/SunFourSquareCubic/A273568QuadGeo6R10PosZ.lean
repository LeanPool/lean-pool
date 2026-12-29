/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R10Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R10.PosZ
/-- Packed bitset 0 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask0 : Nat := sunMask% [
  "f7d55d5775d75555555f75f5555dd5ffffffd55df7575555ddddffffffff557755g12/557d77f55f55dddf",
  "ddffffff5fd55d777777775555f7f75f575fd5fffffff7775557f7d5ffffffd75f75fffffff75755d77755",
  "57f7557f7ff7ffffff575777f77f77ffdfddffffff5757f57777777f5755f7d55fffffffd555fd57755d77",
  "77fffffffff77fff575d5ddddfddd5f55df5775dg13/5557ff77f7fdddfddg18/77555ff7df5f5f55d5fff",
  "fff5575557777f7g12/577f755f7555d57555d57f757f7f7fffffff55557ff57fd7dfdffdffffffdddddd7",
  "7f7f7775755f7d5df5555d755555755f5575575d7ffffffdd5f77ffffff555777f575575df7777f7ff7fff",
  "fffd55577f55f57ddffdg13/777777775557f7d55dd755d5d7d575d77d55d755d5ffffffd7fd75df555dd7",
  "5555f77755d77755ff77ffffffffd755f7f7df55dfdfddffffffdfddddf77777f7f555f7f77ff5dfd5fddf",
  "ddf5f755f5d7d5fffffff5df75f7d757f5d755f5f755f5f755ffff7ffffffff5d777ffdf5dfddfddg16/77",
  "fffffff7d75dff57d55fdd57g18/d57d755f555f777777ddfddd757755g12/75557ff55f55dddfdfffffff",
  "5755d57777777f5555ffdf5dddffd5d5df55f77ff7f55ff7g14/dfdddd5f55d57f5fd57f55ff7f77ffffff",
  "d55f77f55f55g12/d55ff5f77f7ff77f55f7f77f7777f7777777777777g24/777777f7777777f7777f7f77",
  "fffffff77777f77f7g14/7f7f7ffffff777777ffd75f5fd7d55fdf555ff7555fd7d5ffffffdfdf755ff755",
  "5fd755ffffff5ff75dffff77ffffff5fd777ffdfd5ffdfddffffff5fd755fff7777ff7d5ffdddfdfffdddf",
  "dddfdffddddfddddfffffffffdfddfddddffffffdffddddfffddg12/dfddffffdfdfdfdfddffffffdfdddd",
  "ffffffffdfddffd5fd5f55f55ff5f55ff5f55fd5f5ffffffdf7df5dfddfdffffffdffdfd5f77f57f77f7ff",
  "ffff5f55f7ff5ff5dfdffdffffffffddfd7f77f77f55f7fff7ffff77f77ff77fffffffff77f7ffffffff7f",
  "7f7ff7777ff777ffffff7ff7777f7777ffffffff777fff7f77g12/7f77f7ff77777f77f7g122/d5fd5555f",
  "5f55ff5d577f555d5ffffffffd55df55f5ff555d5ffd5f5ff5d77f5ff77f7ffffff555ff7f55ff5dddffdf",
  "fffff5555f5ffffff77d5f5f7d55d5555d5ff557555f5555555d5ffffffdd5d75575dd5555f55d575d5557",
  "f557ff77fffffff5d7577ff5fdfdfffddffffffdfddddf77777777555f7f57fdff5df55f55f77f7ff77g10",
  "/d5fd7f7ff55f55f55fddfddfdff75f7ff7ffffffff5df57ff5ff5fddffdffffffff5f55f77f77f77f55ff",
  "fd7fddfdffd5557f55577f57557f5fffffff55ff55757f55557f5d577f55577f57f77f7ffffff55f7f7f55",
  "ffffddffdffffff555ff5ffffff7f77f5f7ffdffd7fdf557fdffdffdf557fdffffffff5ffff777fdf557ff",
  "fd57fdf557fdf7f7g10/57ffff57fdg13/557fdff77fff777fdff7df7d555fd7575f575f7f55555ff7ffff",
  "ffd55f7557ff5555df55d57f55df7f55ff7f77ffffff555ff7f57f55dfdfddffffff575f5f777f77g127/7",
  "d5fd5555d5555555557555555fd5ffffffd55d755755555555f5d577555ff7557f77f7fffffff55577f77f",
  "f7dfdfddffffff5d55557f777ff75555f7dd5d7555d5dddddd5775555555d5ffffffdf5f75dfdddd555d5d",
  "d57555757755g12/5d5577f55ff5dddfddffffff5555f57777777f55f5fffdddddfdddfdddddddfdfdddff",
  "ddffffffddfdfddfddfdffffffddffdddg17/dfddffffffffdddfddffffffddddddffffffffddddffd55d5",
  "575df5555555f75ff5555fdffffffdf5f755f7557ddddddd57555ffffffff77f7ffffff755777f55fd5g12",
  "/5f555577f777775555f7f5fd7df5f5757ffd7577f57575f5fffffff57df57ff5f775f5f5f575f57577f5f",
  "f77f7g13/57ff5fdg10/7575f57777f7ff75f5f7ff5d557fdd7f7f5d557f5d557fdfffffffddfffdd77f5d",
  "557f5dd57f5dffffff7f7f7ffffffff57f7ff5ff5dg12/557f5d777fff777f5df7d75dd557d5d557ddd577",
  "d5d557d5ffffffd55f75f75755fffffff57755d5f755ff7f77ffffffd5f777g18/d5575df77777f75f7dff",
  "ddddffffffddddddddffddddddddffffffdfddfddfddddddddddddfddddffffdg12/ddfffffddfddfdffdf",
  "fffffffddddfffffffffddfd"]

/-- Packed bitset 1 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask1 : Nat := sunMask% [
  "f7d55d5775d75555555f75f55555d5ffffffd55df7575555ddddffffffff557755g12/557d77f55f55dddf",
  "ddffffff5f555d777777775555f7f75f5757d5fffffff7775557f7d5ffffffd75f75fffffff75755d77755",
  "5777557f7ff7ffffff575777f77f77ffdfddffffff5757f57777777f5755f7d55fffffff5555fd57755d77",
  "77fffffffff77fff57555ddddfddd5755df5775dg13/5557ff77f7fdddfddg18/77555ff7df5f5755d5fff",
  "fff5575557777f7g12/577f755f7555d57555557f757f7f7fffffff55557ff57fd7dfdffdffffffdddddd7",
  "7f7f7775755f7d5df5555d755555755f5575575d7ffffffd55f77ffffff555777f575575577777f7ff7fff",
  "fff555577f55f57ddffdg13/777777775557f7d55dd755d5d75575d77555d755d5ffffffd7fd75df555dd7",
  "5555f77755d77755ff77ffffffffd755f7f75f55dfdfddffffffdfddddf77777f7f555f7f77ff5dfd5fddf",
  "ddf5f755f5d7d5fffffff5df75f7d757f5d755f5f755f5f755ffff7ffffffff5d777ffdf5dfddfddg16/77",
  "fffffff7d75dff57d55f5557g18/d57d7557555f777777ddfddd757755g12/75557ff55f55dddfdfffffff",
  "5755d5777777775555ffdf5dd5ffd5d55f55f77ff7f55ff7g14/dfddd55f55d57f5fd57f55ff7f77ffffff",
  "d55f77f55f55g12/d55ff5f77f7ff77f55f7f77f7777f7777777777777g24/777777f777777777777f7f77",
  "ffffff777777f77f7g13/77f7f7ffffff777777ffd75f5fd7d55fd7555ff7555fd7d5ffffffdfdf755ff75",
  "55fd755ffffff5ff75d7fff77ffffff5fd777ffdfd5ffdfddffffff5fd755fff7777ff7d5ffdddfdfffddd",
  "fdddfdffddddfddddfffffffffdfddfddddffffffdffddddfffddg12/dfddffffdfdfdfdfddffffffdfddd",
  "dffffffffdfddffd5fd5f55f55ff5f55ff5f55f55f5ffffffdf7df5dfddfdffffffdffdfd5f77f57f77f7f",
  "fffff5f55f7ff5ff5dfdffdffffffffddfd7f77f77f55f7fff7ff7f77f77f777fffffffff77f7ffffffff7",
  "f7f7ff7777ff777ffffff7ff7777f7777ffffff7f777fff7f77g12/7f77f7ff77777f77f7g121/7d5fd555",
  "5f5f55ff55577f55555ffffffffd55df5575ff55555ffd575ff5577f57f77f7ffffff555ff7f55ff5dddff",
  "dffffff5555f5ffffff7755f5f7d55d5555d5ff557555f5555555d5ffffffd55d755755d5555f55d575d55",
  "57f557f777fffffff557577ff5fdfdfffddffffffdfddddf77777777555f7f57f5ff5df55f55f77f7ff77g",
  "10/d5fd7f77f55f55f55fddfddf5ff75f7ff7ffffffff55f57ff5ff5fddffdffffffff5f55f77f77f77f55",
  "ff7d7fddfdffd5557f55577f57557f5fffffff55ff55757f55557f5d577f55577f57f77f7ffffff55f7f7f",
  "55ffffddffdffffff555ff5ffffff7777f5f7ffdff57fdf557fdffdffdf557fdffffffff57fff777fdf557",
  "fffd57fdf557fdf7f7g10/57ffff57fdg13/557fdff77fff777fdff7df7d555fd7575f575f7f55555ff7ff",
  "ffffd55f7557ff55555f55d57f555f7f557f7f77ffffff555ff7f57f55dfdfddffffff575f5f777f77g127",
  "/7d5fd5555d5555555557555555fd5ffffffd55d755755555555f5d577555ff7557f77f7ffffff755577f7",
  "7ff7dfdfddffffff55555577777ff75555f7d55d7555d5dddddd5775555555d5ffffffdf5f75dfdddd555d",
  "5dd57555757755g12/555577f55ff5dddfddffffff5555f57777777f55f5fffdddddfdddfdddddddfdfddd",
  "ffddffffffddfdfddfddfdffffffddffdddg17/dfddffffffffdddfddffffffddddddffffffffddddf7d55",
  "d5575df5555555f75ff5555fdffffffdf5f75577557ddddddd57555ffffffff77f7ffffff755777f55fd5g",
  "12/5f555577f777775555f7f5fd75f5f5757ffd7577f57575f5fffffff57df577f5f77575f5f575f57577f",
  "5ff77f7g13/57ff5fdg10/7575f57777f7ff75f5f7ff5d557fdd7f7f5d557f5d557fdfffffffddfffd577f",
  "5d557f5dd57f5dffffff7f7f7ffffffff57f7ff5ff5dg12/557f5d777fff777f5df7d75dd557d5d557ddd5",
  "77d5d557d5ffffffd55f75f75755fffffff57755d57755ff7f77ffffffd5f777g18/d5575df77777f75f7d",
  "ffddddffffffddddddddffddddddddffffffdfddfddfddddddddddddfddddffffdg12/ddfffffddfddfdff",
  "dffffffffddddfffffffffddfd"]

/-- Packed bitset 2 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask2 : Nat := sunMask% [
  "f7g11/7g10/7ffff7g31/7g40/7fffff7g12/7g17/7fff7fffff7g30/77ffff7g18/7fff7g33/dg20/7g23",
  "/dfdfffdg37/dg153/dffdfffffffff7fff7fffff7ffffffdfdfffffffffdfdg15/7ffff7ffffffffdffff",
  "7fff7dg17/77g16/dfdfffffdff5fffff7dffff5g18/dffff5ffffffdffffdg20/dfffdfdg40/ddffdffff",
  "f7g14/dg47/dffdffdffdg25/7fffdffdffddffdf7g36/dg10/dg14/dffff5dffddfdg16/7g16/ddfffff5",
  "dffff7g34/d5fffff7g18/dffffddg165/dfdff5ffffffdfdff7ffffffdfdfffffffffdffff5g11/dg14/d",
  "fffffdg20/7g27/dg10/dffdfffffffffdg46/dg398/dfffdfdfdfffffffff77g11/dffdffffffffdfffff",
  "dfffff7g10/7g30/7ffff7g15/dfddffdfdg12/dfddf5ffffffdg11/dfdff5dfffffdg25/dfffdffffdg15",
  "2/dffffddffff7ffffffdg11/dfffffffffdfdfffd5ffffdg24/5dg154/7ffffddffffdfdfffffffffdfdg",
  "23/dffdd5fffffffffdg24/dfdffdg13/7g133/dffffddfff7dffff7ffffffdg11/dg16/7g24/dg11/dg15",
  "0/dfdg33/dg51/dg149/7fdfffffdfff7fffff7g19/dg15/7ffff77g23/7g22/77g21/dfffffff7g33/dg1",
  "2/7g41/77g17/dfffdfddffdffffffffdff7ffffffffdg16/7fffff5fffdg43/7g22/dfdffdffffffdfddf",
  "dffffffdfddg14/dg10/dg23/dg30/"]

/-- Packed bitset 3 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask3 : Nat := sunMask% [
  "g29/7g91/7g17/7g41/7g61/dg46/dg41/dg176/7ffffffdg11/dg40/7g18/7g25/dff5ffffffdffff5g18",
  "/dffff5g32/dfffffdg44/dg20/dg47/dfffffdg28/7fffdffffffdffff7g36/dg34/dffdg16/7g23/7dff",
  "ff7g34/d5fffff7g23/ddg165/dfdff5ffffffdfdff7g18/dffff5g53/7g41/dfffffffffdg445/dg33/dg",
  "67/7g15/dfdg21/df5ffffffdg11/dfdff5dfffffdg25/dg167/dffff7ffffffdg21/dfdfffd5g29/ddg15",
  "4/7g10/dfdfffffffffdfdg26/dd7g36/dg16/7g143/7dffff7ffffffdg28/7g36/dg150/dfdg33/dg51/d",
  "g149/7fdfffffffff7fffff7g19/dg15/7g29/7g22/7g30/7g33/dg55/7g142/dfdffdffffffdfdffdffff",
  "ffdffdg49/dg30/"]

/-- Packed bitset 4 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask4 : Nat := sunMask% [
  "f7g27/7g91/7g27/7g31/7ffff7g56/dg46/dfffdg37/dg153/dffdg19/7ffffffdg11/dg59/77g16/dfdf",
  "ffffdff5ffffffdffff5g18/dffff5g32/dfffffdg41/dffdg20/dg47/dffdffdffdg25/7fffdffffffdff",
  "ff7g36/dg34/dffdg16/7g16/ddfffff7dg39/d5fffff7g190/dfdff5ffffffdfdff7ffffffdg11/dffff5",
  "g53/7g41/dfffffffffdg445/dfffdfdg24/dffdg20/7g10/7g35/7g15/dffdffdg14/dffdg20/dfdfffdf",
  "ffffdg25/dg161/dfffffdg11/dg11/dg11/dffff5g29/ddg159/dfffffdfdg38/ddg37/dffdg152/ddfff",
  "7dg11/dg11/dg53/dg388/7fdfffffdfff7g25/dg15/7g52/77g63/dg55/7g142/dfdffdffffffdfddfdff",
  "ffffdg52/dg30/"]

/-- Packed bitset 5 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask5 : Nat := sunMask% [
  "g24/7ffff7g72/7g18/7g17/7fff7g37/7g61/dg46/dg41/dg176/7ffffffdg11/dg40/7g18/7g25/dff5f",
  "ffff7dffff5g18/dffff5g11/dg20/dfffdfdg40/dfffdg20/dg47/dfffffdg28/7fffdffffffdffdf7g36",
  "/dg10/dg23/dffdg40/5dg39/d5fffff7g190/dfdff5g11/7g18/dffff5g11/dg20/dg20/7g27/dg10/dff",
  "dfffffffffdg445/dfffffffdfffffffff7g15/dg67/7g266/dffff7ffffffdg21/dfdfffd5g29/ddg154/",
  "7g22/dg28/dd7g34/dg18/7g133/dfffffffff7dffff7ffffffdg28/7g187/dfdg33/dg51/dg149/7fdfff",
  "ffffff7fffff7g19/dg15/7fffff7g23/7g87/dg54/7g24/ddffdffffffffdff7g25/7fffff5fffdg174/"]

/-- Packed bitset 6 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask6 : Nat := sunMask% [
  "f7g11/7g15/7g72/7fffff7g12/7g17/7fff7g42/7g77/7g25/dfffdg37/dg153/dffdfffffffff7ffffff",
  "fff7ffffffdfdfffffffffdfdg57/77g16/dfffffffdff5fffff7dffff5g18/dffff5g32/dfffffdg40/dd",
  "ffdfffff7g14/dg47/dffdffdffdg25/7fffdffffffdffdf7g36/dg30/ddffdffdg33/ddfffff5dg39/d5g",
  "196/dfdff5ffffffdfdff7ffffffdg11/dffff5g53/7g27/dg13/dfffffffffdg46/dg398/dfffdfdfdfff",
  "ffffff7g15/dg67/7g18/dffdg14/dfddffffffffdg11/dfffffdg31/dg161/dffffddffff7ffffffdg11/",
  "dg11/dffff5g29/ddg401/ddfff7dffff7ffffffdg11/dg16/7g425/7fffffffdfff7fffff7g19/dg15/7g",
  "75/dg41/dg54/7g143/dfdffdg18/dg52/dg30/"]

/-- Packed bitset 7 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask7 : Nat := sunMask% [
  "f7f77ffffffff7f77g12/7g72/7ff77f7ff77f7fff7ff7f7dg24/5g11/dg10/ddffffff77ffff7g35/7g11",
  "/7ff7fff7f5ffffffffdffffdffffff7g24/ddfddd5ff7ff5g17/7d7fffffffffddfdg19/7fd55g124/5df",
  "dffddg16/df7ffffffdg11/d5f7fff5ff7ffff7g15/7f7f7ffffdffdffdg13/77g15/ddfdfffdfdff5ffff",
  "ffdffff5ffffffdffffdffffffdffff5ffffffdg25/dfffffdffdg23/5fff7fffddfddfddfddg20/dg10/d",
  "ff5g27/d7f7ffdfddffdfddg25/7f77dffffdddffdf7g18/dg14/777dfffff7ff7g15/7d7fffddfddffdfd",
  "g13/77ff7f7ff5f5ffff7fdffffff5df7g32/ddfffd5ff7fd5g18/dg28/7ff7ffffffff7ff7ffffffff7ff",
  "77g40/7f77g52/7fff77ffff5fffffdddfdf55ffffff5fdff5ffffffdffffdffffffdfdf55ffffff5g19/d",
  "ff7ffffffffdfddffffff7ffff7ffff7fffffddfffddg10/ddg12/dfffffffffdg46/dfffffdfddg20/dg1",
  "39/7g35/7g59/7g130/dfdfffdfdg15/dffffffffdffdfdffffffd5fdffdfffff7g10/7g13/dfffdg12/7g",
  "11/7ffdfdfff5dfdfddg14/5fddffffffffdfdg21/5ffffffff7g16/dfdfffffdg17/7f7fffffffff7fdff",
  "ddfddff5g31/ddfd5fddg10/7g18/dffdffdffdg11/7f77ff7f7ffd5ffffffdffdffdf5dff5ffffffffdff",
  "5ffffffffdffdfffffff5dff5f5g15/7fffffff7fff7fddffffddffdg11/7g11/5g126/dfdfdfffdfdg36/",
  "ddg33/dfffdfddg145/7ffffffdddff7dd5fffffffffdg11/ddfffffffff7f5fff7ff7g21/dg11/dfdg10/",
  "77ffff7ffffd7g245/55dfffddfd5d555ffffffffdffdffffffdffffdffffffddddddddg50/7777f77f7fd",
  "5f5f7f5fffdfdfffdg37/5fffdfffffdg23/dfffffdg16/77f7fffff5ffffff5dddffdfffff7fffffff5g1",
  "1/dffffdg24/7g39/7f77ffffffffddffff7ffdfffddddffdffffffdfdg28/7ff7ff5g17/7g29/7ff7g19/",
  "ddddddffffffdfddfdffffffdffffdffffffddddddffffffdg25/dfddg26/ddfd"]

/-- Packed bitset 8 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask8 : Nat := sunMask% [
  "f7g27/7g72/7fffff7g12/7g27/7g31/7ffff7g35/7g18/7g48/dfffd7g23/7g12/dg153/dg22/7ffffffd",
  "g11/dg59/77g15/ddfdfffffdff5g11/5ffffffdg11/dffff5g38/dg41/dffdg34/dg39/dffdg25/7fffdf",
  "fffffdffff7g35/7dg37/dg16/7g16/dffffff7dg35/dfffd5g65/7g11/7g46/77g62/dfffffffdfdff5ff",
  "ffffdfdff7ffffffdg11/dfffd5g38/dffdg11/7g497/dfffffdg24/dg11/dg11/7g10/7g54/dg17/dg35/",
  "dg65/dg41/dfffffddg35/dg36/dfffffdg11/dg23/dffff5g190/dfffffffdg38/ddg37/dffdg152/dfdf",
  "f7dg11/dg11/dg53/dg279/dfdg11/dfffffffffdg11/dfdg57/77g11/7g106/77g119/7g142/dfdffdfff",
  "fffdfdffdffffffdg11/dfdffdg66/"]

/-- Packed bitset 9 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask9 : Nat := sunMask% [
  "g29/7g119/5g23/dg63/7g248/dg22/7ffffffdg11/dg76/dffdfffffdff5g11/5g23/5g161/dg29/dffff",
  "fddffff7g18/dg17/dg71/dfffffffdg35/dg200/dfffff7ffffffdffff7g18/dfdff5g41/dg11/7g497/d",
  "fffffdg24/dg11/dg77/dfdg15/dfdg42/7g56/dg41/dfffffdg73/dg17/dg23/dg195/dfdfffffdg38/dd",
  "g193/dfffffdg11/dg11/dg12/7g53/7g11/7g254/dfdg11/dg21/dfdfffdg61/dg54/7g59/7fffff7g38/",
  "dg215/dfdffdffffffdfdffdffffffdg11/dfdffdg62/dfff"]

/-- Packed bitset 10 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask10 : Nat := sunMask% [
  "f7g11/7g15/7g72/7fffff7g12/7f7g62/7g54/7g22/7g29/d7g35/dg151/7ffdffdg19/7ffffffdg71/77",
  "g15/ddfdfffffdff5ffffffdffff5ffffffdg16/7g32/dfffffdg30/7g10/dffdg20/dg41/dfffffdffdff",
  "dffdg25/7fffdfffffddffdf7g35/7dg25/dffffddffdffdg15/77g16/dffffff7dg40/5g65/7g11/7g123",
  "/7ffffffdfdff7ffffffdg16/7g53/7g27/dg13/dfffffffffdg445/dfffdfdg24/dffdg31/7g51/7ffdg1",
  "7/dfdfffffffffdfdg47/dg161/dfffffdg11/dg11/dg16/5g29/ddg401/ddfff7dg11/dg11/dg16/7g24/",
  "dg282/7fffffdffd7d5f5ffffffffdffdffffffdg70/777g11/7fffffffdg146/dg72/7g142/dfdffdg18/",
  "dg52/dg30/"]

/-- Packed bitset 11 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask11 : Nat := sunMask% [
  "f7g27/7g72/7fffff7fffff7ffffff7g39/dg24/7g35/7g11/7ff7fff7g52/d5g24/d7fffffffffdg24/dd",
  "g128/dg20/df7ffffffdg12/7f7fffdg25/7fffffffffdg16/77g15/dffdfffffdff5g11/5g11/dg11/7g3",
  "8/dffdg32/dffdg68/d7g10/dffdg25/7fffdfffffddffdf7g33/7ffdg25/d7g10/dg15/77ffff7ff5g16/",
  "dg40/5g53/7g11/7g112/7g22/7g11/7g23/7g551/dfffffdg24/dffffdg29/7g42/7g11/dfdg15/dfdfff",
  "ffffffdfdg30/7g44/7g11/dg47/ddg10/7g24/dg16/77ffff7ffdg10/dffdfddff5g11/5ffffffffdffdf",
  "ffffff7fffff5g15/7g19/ddffdg150/dfdfffffdg39/dg37/dg155/dfffffdg11/dg11/dg10/7f7g28/dg",
  "35/dg248/dffffffdfddfdffffffffdg27/dg61/dffff7g11/dg37/7fffdg35/dg16/77fffffff5fffffff",
  "fdg29/dffffdg67/7g22/dddfffffffffdfdg28/7g53/7g22/dddffdg18/dffffdg74/dfff"]

/-- Packed bitset 12 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask12 : Nat := sunMask% [
  "f7fffff7fff7f7g10/77g16/7ffff7g13/7g21/7g18/7fffff7ffff7fffffff7f7fff77ff7fffffff7fff7",
  "g25/7fff7fffffff7f7ffff7ff7g11/7f7fff7g14/77f7g36/7f77g14/5f5fffffffffdffffdg26/7fffdd",
  "dg35/7g16/77g17/7g16/dffffff7g16/77g22/7g13/7fffff7f7g15/7ffffffffdg26/7g25/7g18/7ff7f",
  "7fffffffff7ffff77f7ffd5f5fffff7dff5g14/df5ffdff77f7fffff5ff7ffdg20/dfffdfdffdffffffdfd",
  "dfdff77f7g13/7fff7fdfffdf7fff7f5dg10/ddfffffdff7f7f7fffffffdg26/dffdffdffdg29/dff7ff7d",
  "ffdf7g24/dfdfffff7fffdffdfdff7ffdg12/7fffffff5ff5ffdfffffffff5f5dfdg25/5dg39/dffffff57",
  "fffff7g33/df5g147/dfdff5ffffff5fd7ffffffffdfdffffffffdfff7f7fffffffff7fdg12/dfffffffdf",
  "f5g12/7fd7f5fff7f7g21/dg10/dg17/dffdfffffffffdfdg44/ddg37/7g38/7fff7f7ff7g11/7ff7g21/7",
  "ffff7g32/7g15/7g25/7ff7g30/7f7fffff7ff7g131/dff7ff7fd5ff5fffff7g13/dddffffdffdffffffff",
  "fdfffd7ffdg17/7ff7ff7fddg12/df5g255/7fdfffffff557f5f7fff7f557fffffffffdffffdf7ff7f777f",
  "7dffff7f5f7fdff77f7ffffffdffffff55g15/df5ff5g13/7ffffff7g35/7fffff7g10/77fffff7g33/7f7",
  "ffff77g10/7fffdf7fff7dg11/dg11/dfffffdffff5f7fff7dg23/dg11/dg18/7fff7g129/7fffffffff7d",
  "7fff7fffff7dg11/ddffffdffff7f7g11/7fffff7g11/dg22/dg140/dg31/dfdffdg11/dffffdg18/dg23/",
  "dffdfdg15/7fdf7f7ffd5d5f5ffffff75d5ffffffffdfffff7ffff7ffffffdffdfdg18/7ffff7f5dff7g12",
  "/dfd5f577f7f7fffffff7fffdfffff7f77ffdf7fff77f7dg11/dff7ffff7fffffffffdf5f77ffdff7ff7g1",
  "3/77ffdg44/7g35/7g17/7g33/7fffff7f7g10/7fffdf77ffffddffdf7fff7ffd7fffffffffddg20/5f5f7",
  "fdff7g36/7fdg132/"]

/-- Packed bitset 13 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask13 : Nat := sunMask% [
  "f7g22/77g35/7g40/7g10/7g13/7fff7fffffff7fff7g25/7fff7fffffff7fffffffff7g17/7g17/7g104/",
  "dg183/dg52/7g18/7ffff7g17/7fffff7fffff7dffdg25/7fffff5fffffdg24/dg22/7g43/ddg20/dg26/d",
  "ffdffdg32/dfffff7fffff7g41/dfffffdg20/dffdffdg40/7g47/7g195/7g35/7g11/dg20/dg20/7fffff",
  "7g32/dg32/dg251/7g41/7g131/dfffff7g11/7g13/dfdg67/7g271/7fffff5dg10/dg11/7g11/5g24/dg1",
  "54/7fffff7fff7g12/dg24/7fff7g36/dg18/7fff7g139/7fffff7fffff7dg22/7g195/dg31/dfdg201/7g",
  "11/7g13/dg11/dg21/7g166/7g18/7g18/dg10/dg21/5f5fffdg174/"]

/-- Packed bitset 14 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask14 : Nat := sunMask% [
  "f7fffffffff7f7g10/77g35/7g40/7fffff7g12/7f7ffff7g10/7fff7g37/7f7fffffff7g32/7g39/7f77g",
  "26/dg37/dg150/7fffff7g17/7ffffffffdg26/7g44/7g19/7ff7fffdf5fffff7dffdg22/7ffffffff5ff7",
  "ffdg20/dfffdfdffdg14/7g22/dfffdfffff7g14/dg47/dffdffdffdg29/dff7ff7dffdf7g32/7fffdffff",
  "dff7ffdg20/dffdffdg11/7g28/5dg39/dffffff57g194/7g89/7g27/dg10/dg32/dg206/7g77/7fffff7g",
  "134/dff7ff7fd7ffffffff7g15/dg22/7g44/7g265/55ffff7fffff55g22/77fffdg30/ddg17/7g388/7df",
  "fff7fffff7dg11/dg10/7g195/dg33/dg201/7g11/7fffff7g19/dg21/7g72/7g35/7g17/7g39/7f7g14/d",
  "ff7ffffddffdffffffffdg11/dg20/5f5fffdff7g171/"]

/-- Packed bitset 15 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask15 : Nat := sunMask% [
  "g24/7g22/7g54/7g10/7g150/7f77g14/7fdg41/7fffffdg52/7g35/dg47/7g46/dg98/7ffffffffdff5g6",
  "2/dg11/dg54/ddfffffdg14/dg26/dfffffdg32/dg38/dg14/dff7ffdg20/5ff5ffdg11/dffdg74/7g39/d",
  "fdg224/7g17/7fffff7g32/dg17/dffdg11/dg44/dg161/7g44/7g30/7fffffff7g134/dffffffff7g22/d",
  "g24/7g44/7g257/dg13/7g17/dffffdffff7f7fffffffff7f5fffdfff7f7g14/5g15/dfdffdg73/77g39/7",
  "ffffff77g14/dg18/dg17/dffff5g42/dg22/7g145/7fffff7dg17/dffff7g54/dg240/dfdg17/dfffffff",
  "ff7fffffffff7f5g19/7g11/dg29/7g12/dff5f5f7fff7g20/7g12/dg14/7g18/7g72/7g87/7fffff7f7g2",
  "8/7fffffff7fffffffffdg21/5f5f7fdg39/7fdg132/"]

/-- Packed bitset 16 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask16 : Nat := sunMask% [
  "f7g22/77g21/7g13/7g40/7fffff7ffff7g150/7ff7g14/5g47/dg54/7g83/7g13/7g23/7ffffffffdg52/",
  "7g18/7ffff7g30/dffdg14/dffffdg11/5g30/dffffdffffffdffffdfffff7g25/7fffff7dg10/ddfffffd",
  "ffff7f7fffffffdg26/dfffffdffdg29/dg38/dg12/dfdg26/dff5ffdg11/ddfdg73/77g39/dfdg224/7g2",
  "3/7g32/dg17/dffdg11/dg44/ddg160/7g75/7fffffff7g134/dg31/ddfffffdffdg14/7g28/ddg14/7g25",
  "5/7fdffffffff77fff7fffff557fffffffffdffffdf7ff7f7f7fffffff7fff7fffff7f7g14/5g17/dffdg5",
  "6/7g16/77g46/7g269/7fffff7dg11/ddffffdffff7g227/dfdg65/dfdg15/7fdfffffffff7fffffffff5d",
  "5g19/7fffffffffdfdg25/ddff7g15/7f7f7fff7fffffff7fffdg18/7ffdg11/dff7ffff7g11/5f7ffffff",
  "fff7g17/dg44/7g93/7f7g14/dg20/dg10/ddg20/5f7g45/dg132/"]

/-- Packed bitset 17 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask17 : Nat := sunMask% [
  "f7fffffffff7f77ff77ffff7777g16/77ff7g30/7ffff7g18/7fffff7f7fff7ffff7f7f7ff7f7g10/7fff7",
  "g13/7g19/7f7ffffff7ffff7ffffff7ffff7g19/7f7ff777fff7ff7fff7g16/dffdfd77f7fffffffff7fff",
  "f57g10/dg35/ddfffdg42/77fff77777f7g12/777ff7ff7ffffff7f7ffffff7f7g39/77ffff77f7f7fff7f",
  "f5ff5f7d5f5ff55fdff55f5f7ffffffdffff7fffffff7f7fffff5f7g31/dg16/77ffff77f7f7f7dffddf5d",
  "f5f7ddf5d7fdf5d75df5ffffffdffdf5df5ffdff7ff7fffff5ffffffff7g14/7ffdffddfdffdffffffdffd",
  "fdf77ffff7fff7f7f7fffddffdfddffdfffff5g13/7dff5ffdffff7f7f7g29/7ffdffdffdffdg25/7f7fdf",
  "f77f5dffdf7g19/77ff75fdffff777f7dffdfdg18/7ffffffddffdfddfffffffff57f5fdffffff7ff7f7ff",
  "dffdddfffdd5dffff7fff7g20/dffdg20/7ff7g11/7g18/d5fffff7fffff7fffff7g11/77g99/77fffffff",
  "7ff7ff7ffffffff7ffff77ff7f7g11/7fffff7fff7f7g17/7ffffff7ffff7g30/7ff7f7ffdfffdfffffdff",
  "dffdffdffdfddfdg11/ddfdffdffffffdffdfdg18/dfffffffdg15/dffdg137/7ffff77f7g14/77g14/7ff",
  "ff7fffff7g48/7fffffff7g131/d7fd5df5f5fddff5ddfff77ff7ffffffffdf5df55f5ff5fff7fffffdg10",
  "/7ff7g13/ddffdddg10/dffdg11/7ffffd7ff5f57ffffffff5fffff5f57ffffffffdf5fffff5g12/7fffff",
  "fff7ff7ffffffff5fffffffdfffdg11/dg14/7g125/7fdffdffdf557f5f5fff5f557f5fffffff75ff5f77f",
  "f5f777fffff7f5fffffffff7f7g11/7fddffffddffdfffffff5fff5g11/7f7ffffff7ffff77g22/7g12/7g",
  "17/7g34/7fffff77ffff7g246/d7fffdd5ffd5dfff55fdff55dg11/ddffdfdffff7f7fffff7ffffffff7ff",
  "7g32/ddffff7ffffff7g129/dg12/ddfdfddffffdfffffffffdfddfdffdg30/dg23/ddfdfdg14/d7fd5f75",
  "ffd555f55ffffff555fdg12/5ffff7ffffffdffdfdg23/7ffdg18/7f777ffff7ff7f7f7fffd7ffdf5fdfff",
  "f75fff57ffdf5g17/7fffffffffdfdg11/7g13/dfffdfdg10/75fdf5g11/7fffffd5f7fffff7fff5ffffd5",
  "57fffffffffdffffdd7fffdff7g15/7f7g16/dfffdg13/7ffff777g11/dffddd7ffff55ffdffffffd5dff5",
  "g13/75ff5g11/7g42/d5fffdf77g11/dffdffffffdddffdddg16/dfdffdffdffdffffffdg34/dg30/"]

/-- Packed bitset 18 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask18 : Nat := sunMask% [
  "f7g11/77fffffffff777g75/7fffff7f7g10/7f7g62/7ffff7g49/7g22/7g29/dg35/ddg151/7ffdffdg15",
  "/7g10/dg12/7g58/77g15/ddfdffdfffff5ffffffdf7fffffffffdg13/7ffffffff5ffffffff7g17/dfffd",
  "fdffdg14/7g12/7fffddffdfddffdg20/dg12/7g34/dffdffdffdg25/7f7fdfffffddffdf7g32/77ffdfff",
  "fdg18/7ffffffddffdffdfffffffff7ff7g20/ddfffff5dg360/dg43/dg206/7g83/7g134/dfffdfdfdg25",
  "/dg83/7ffdg17/df5fffffffffdfdg39/dfffffffdfffdg154/dffdffdf55ff5fffffff55g11/dg10/77ff",
  "ffffff7g11/7g11/7fddg20/7g380/ddfff7dg10/7dg11/ddfffffffff7f7g311/7fddffdffd5d5f5fffff",
  "ff5ddg26/dffffdg47/777g11/7fffffffdg124/7fffffffff7f7g41/7g39/7f7g14/dfdfffffddffdffff",
  "ffffdg82/77g21/dddffdg18/dfdg50/dg30/"]

/-- Packed bitset 19 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask19 : Nat := sunMask% [
  "f7g15/7ffffff77g76/7fffff7fffff7ffffff7f7g62/7ffff7g42/7ff7fff7g22/7g29/dg35/ddg151/7f",
  "fdffdg14/55fdf7ffffffdg12/7fffffff5f7g31/dg16/77g11/7dffddfdffdffdff5fffffff7dff5fffff",
  "fdffffdg11/7fffff5g26/dffdffdffdg13/7g13/7fffdfffdg39/7f7g35/dfffffdg25/7f7fffffffddff",
  "df7g33/7f7dffdfdg25/ddffdffdfffffffff7ff7ffffffff7ff7ffffdfffffffffdfdg94/7fffff7fffff",
  "7g112/7ffffffff7g20/7ffff7g21/7f7g17/7g42/7ff7g484/dffdfffffdg24/dfdffdg29/7g13/ddffdg",
  "32/dfffffdg15/7fdg11/dg27/7ff7g16/dg158/dffdffffddff5fffffff5fff5ffffffffdffdfffffff7f",
  "ffffffff5g11/7g19/ddffdg11/7g374/dfffffddffffdg10/7dg11/dg10/7fffffff7g57/7g246/dffdff",
  "fdffddddfdffffffffddfdg24/dffdfdg61/7fffdfffdfdg47/dg25/dfffffdg33/ddg17/55g10/dffffdg",
  "24/7g22/dg18/77g12/dffdfffffffddffdffffffd5dg82/7g22/dddffdg18/dfdffdg78/"]

/-- Packed bitset 20 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask20 : Nat := sunMask% [
  "f7g12/7fffffffff777g17/7ff7g54/7fffffff7g10/7f7g62/7ffff7ffffff7g26/7g38/7ff7g14/5g11/",
  "dg35/ddg273/dfffffffffdf5fffffddffdg14/dffffdg11/dg30/dffffdffffffdffffdg13/7f7g13/dff",
  "fffdg25/7f7g43/dg27/7ffffffffdffdf7g24/5fdffffff7ffdffdfdg18/7g13/dfffffffff5ff5fdg24/",
  "dfdg29/dg198/7g43/7fff7g83/dffffffffdfddg13/ddfdffdffffffdffdfdg42/dffdg137/7g22/77g14",
  "/7g59/7g142/dg11/5fdg18/dffdffdg46/dg52/dfdg63/dg11/dg140/7fdffffffff57f5f5fffdf577g13",
  "/dff7ff7f7f7fffffff7fffffffff7f7g11/7g23/5g13/7g12/7g94/7g253/7g10/dffff7fffff7dg11/df",
  "ffffdffff7g19/7g293/7fdffffffdfd5f5fffffff755g14/7ffff7ffffffdffffdg45/7f777g11/7fffdg",
  "13/7fffd7ffdg19/7g11/dg11/7g33/dfdg26/7fffffffff7f7g81/7f7g14/dffffffffdffdffffffffdg1",
  "7/dff5g11/7g47/dg24/dfdffdfdg16/dfdffdffdffdffffffdg65/"]

/-- Packed bitset 21 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask21 : Nat := sunMask% [
  "f7g11/7fff7ffffff77g21/7g54/7g11/7ffffff7f7ff7g59/7ffff7g11/7g21/7ff7ffffffff7fff7g19/",
  "dff77g11/7ffff5g11/dg35/ddg157/dfffdfdfffffdfffdfdg63/dg29/7fffddffdf5f7fdf5fffffddffd",
  "ffffffffdffff5dffffdg11/dg23/7g11/dg25/7f7fffdfffdg11/dg13/7g11/7f7g31/7g11/dg27/7ffff",
  "f7fddffdg26/5fdffffff7ffdffdfdg42/7ff7ffffffff7ff7ffffdfffdfffffdfdg29/dg38/7g25/7ffff",
  "f7g127/7ff7ff7g14/7g46/7g42/7ff7ffffdg18/dffdffdg14/dfdffdffffffdffdfdg183/7fffff7g92/",
  "7g139/dffdfdfff5fffffffdg18/dff5ffdff7g74/dfffffd7g14/7fdg11/dfffffdg72/7g127/dffdffff",
  "5dff5fdfffdf5g11/7dff5fffff7f7fffffffff5g11/7g19/dfffdg11/7g25/7g23/7g71/7fffff7g246/d",
  "7fffdddffd5fffffdfdff55dg22/7fffffff7ffffffff7ff7g292/d7fddff5ffd5d5f5fffffff7ddg19/7f",
  "fffffdffffdg23/7g23/7f7fffffff7fff7fffd7ffff5fffffffdfffdg23/7g11/dg31/dg34/7g17/77g82",
  "/77g23/5dg10/ddg17/dff7g11/7g49/7g12/dffdffffffdddffdg18/dfdffdffdffdg72/"]

/-- Packed bitset 22 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask22 : Nat := sunMask% [
  "f19ff1fbbffbdddff59bffffd5dff599ffff919ff1919ff1999ffff3bff3ffffffff9ff1939ff1bfbfffd5",
  "dff5999ff1ffffff9fbff1999ffb959ffff4e6f4fffffffdf5f5b9fdffefecf4a0fdf4a8eff4a0fcffa1ef",
  "f0e0e4f0g12/afecf0bff7ffa2e7f2a8fff0ffffffafe4f1a0e4fca8e6fff0c3ffffffffddf5fdcff9ffc4",
  "cdf49ff9f5a0cff280c9f089c9f8c0f3ffffffffefc3f482c9f0fff3fff0c1f088eff0ffffffffe1f3c0c1",
  "f881d5fff082ff8889f8dfd5ffaaffffc4ccf4b2faffffffffcfaff0898fffc88cfaffffffef82f18e88f8",
  "afbaff80c1f0889ff0ffffff9fb1f19080f880a0ffffa2f4cfedfcdfd5f58cf8ffc4cdf485f8f4848ffffc",
  "8afc8580f4e480f6ffffffef82f4a6aff6bfb3ff8f80f48c8fffffffff8fa0f5848ffc8498fff082f09d99",
  "f9fdd5f5fcffffc4ccf484f8f4cccff58888f091b1f1f080f0ffffffef82f082a8f0afbaff8084f0f88ff1",
  "ffffff8fa8f98080f88f80fff1b3f1f88bf8ffffff88f8ffffffff80f8f4808ff08088f88180f0f081f0ff",
  "fffffff3f1f28af0afb2ffa081f0af8ff0fffffffff0f9fffffff08ffff2a2f29f89f8ddddf7affeffc4cd",
  "f481f8ffc88ff18088f2a7a2f2c088f0g12/8a88f8afb2ff8480f0cccff6ffffff9fb1f19090f88490fff4",
  "d6f5ffffffdfd7f5ccfeffffffffc4fef4c6dff4ccdefcc5d6f4c4d6f4ffffffeff6f4c6deffeff6ffffff",
  "fffcdff4ffffffdff7ffc4d6fcc4f6fff6c6f4aa89fcffd5f5g12/b2f9f4f39fffa288f0ab88f8eafffcff",
  "ffffff8af8a288f0aff2ffe6c4ffbb9fffffffffafa9f9a28fffb7b1fff0c2f08889f8fdd5f598f8ffc5cd",
  "f4fffcf4c4eff48088f09191f1e2a2f2ffffffef93f0f28cf0afb2ff808fff8fcff0ffffff9fb9f9f8a0f8",
  "c4c6fff2a6ffabaffffff7ffbbfbffeeeefeb3fbffa6affaa3aafaffb3fbe2eefaffffffffb3fba2aaffbf",
  "b3ffa2a2fafag10/afa2ffa2a2fae6e6fff193f19f99f9ddd5f599f9fff5ddf591f9f591bff1ffffffff91",
  "f1d5ddf5ffffffffd7f1bfbff3bffbff9191f19b9ff1ffffff9fb1f1ffffff9193fff88bfa888bf8ddddfd",
  "aafaffdfddfd91fffdcccffc80abf881f4f8c080f8ffffffff93f9ffffffeffeff8480f9b9fff9ffffff8f",
  "a2f98880f880f0fff0c2f8f889ffffd5f5f8fafff4ccf4f1f9f5f0fff8f088f0fd88f8f0c0f2ffffffff9f",
  "f1f288f0ffbafff4c5f4facff0ffffffffa0fff080f8f2a2fff0aff0b8fff8ffffff98fffff4efff9ffff4",
  "90aff090aff0b3aff2f0bff0ffffffffaff092aff0bfbfffb0aff0baaffaffffff9fafff90aff890affff1",
  "82f4fd8df8fffffff9f8fffdccfcf1f8fff98ff0f188f0f190f0f180f1ffffffff83f0fb8af0ffbbfff181",
  "f1f98ff0ffffffffa0f1f1f0f8f5c4ffffffffc989faffffffcafaffc4cffec1fff6c08ff2c088f2d591f3",
  "c080faffffffefafffe3eaf2ffb3ffc080fac8fffaffffffcfa4f3c080fad1f1fff082f08f89f8ddd5f5cd",
  "fcffc4eff580fff4a08ff0a2ebf2a180f0d080f0ffffffeff2f0828af0afb2ff90c4f0888ff0ffffffffa2",
  "f19898fac080fffff6f4f8fdf8fdfdf7ccffffccfcf49ff9f584fff480f8f081f8f1d0f0f1ffffffeff2f0",
  "8ff8f0aff2ffa0f1f0b9fff1ffffffcff0f180fff9f0f8fff3caf09a89f8ffddf5caf8ffc6ccf482f8f4cf",
  "ffff8288f183f8f0c288f0ffffffef9af082f8f0fffaff939ff5cedff5ffffff8ff9f99a98f89a88fff0ff",
  "ff88ffffddffff99ffffe5ffff84ffff80ffff88ffff81ffffcg11/efffff86ffffafffffc5ffffccg10/8",
  "g11/90fffff4c6f4f889faffffff88f9ffd5dff586f8f48ffff0a2eaf28180f0d480f1ffffffeff2f28288",
  "f0afbaffc4c4ff8afff0ffffff8ff8f98080f8c081fff08af09989f8fdddf598f8ffd4cff490fff4d0fff0",
  "ffffff9199f1f2aaf2ffffffff8af09288f0bfbaffffffff988ff0ffffff9fa8f99199fffffffffbaefaaa",
  "abfaffffffbbfbffeefefeeefefeafaffaeeeefeabaefaeaaffag12/aaaafaffffffbbbbfbaaaffaffffff",
  "afebfbafaafaaabafff5c6f48fc9fcddd5f589ffffd5ccf4g12/8188f68180f4c98cfcffffffff82ff8398",
  "f4fffaff8181f4abafffffffff8fa8f5c1f0fc8988fff193f18f89f8dddff588f8g20/80f8f08180f0c88f",
  "f8g12/8f88f0afb2ffa480ff888ff0ffffff9fb1f18480f88480fff086f2888ffaffd5f5ffffffc4ccf480",
  "fdf4cf8ff184ccf2g18/ef86f4868cffafb6ff8084f0g12/8fe4f18384f88084fff4c6f4faaffaddd5f5f8",
  "f8ffc5ccf491f9f5fffffff0caf09180ffc082f0g20/bffff081f099bff3ffffff9fb1f1c088f89191fff1",
  "9ff1ffffffdddff5d9ffffd5dff591fff591dff1939ff5919ff1f19ff3ffffffff9ff1bb9ff1ffbfffb3bf",
  "ffbbbff3g12/d19ff9919fff"]

/-- Packed bitset 23 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask23 : Nat := sunMask% [
  "f19ff1fbbffbdddff599ffffd5dff591ffff919ff1919ff1999ffff3bff3ffffffff9ff1939ff1bfbfffd5",
  "dff5999ff1ffffff9fbff1919ff9919ffff4e6f4fffffffdf5f5b9fdffefecf4a0fcf4a0eff0a0fcffa1ef",
  "f0e0e4f0g12/afecf0bff7ffa2e6f2a8eff0ffffffafe4f1a0e4f8a0e4fff0c3ffffffffddd5f58ff9ffc4",
  "cdf49ff9f580cff080c9f089c9f8c0f1ffffffffefc3f082c9f0fff3fff0c1f088cff0ffffffffe1f180c1",
  "f880c1fff082ff8889f8dfd5ffaaffffc4ccf4a2faffffffff8f8ff0818fffc888f8ffffffef82f18a88f8",
  "afbaff8080f0888ff0ffffff9fb1f18080f88080ffff82f4cfcdfcddd5f58cf8ffc4ccf484f8f4848ffff4",
  "88f48580f4c480f4ffffffef82f4a6aff6bfb3ff8f80f48c8fffffffff8fa0f5848ffc8480fff082f09999",
  "f9fdd5f5f8ffffc4ccf480f8f4c4cff58088f09191f1f080f0ffffffef82f08288f0afbaff8080f0f88ff1",
  "ffffff8fa8f98080f88f80fff193f1f889f8ffffff88f8ffffffff80f8f4808ff08088f08180f0f080f0ff",
  "fffffff3f1f288f0afb2ff8080f08f8ff0fffffffff0f1fffffff08ffff2a2f28f89f8ddd5f5affaffc4cc",
  "f480f8ff808ff18088f0a3a2f2c080f0g12/8a88f8afb2ff8080f0cccff4ffffff9fb1f18080f88080fff4",
  "d6f5ffffffdfd7f5ccfeffffffffc4fef4c4dff4ccdefcc5d6f4c4d6f4ffffffefd6f4c6deffeff6ffffff",
  "fffcdff4ffffffdff7ffc4d6fcc4d6fff6c6f4aa89f8ffd5f5g12/a2f8f4f39fffa288f0ab88f8eafff8ff",
  "ffffff8af8a288f0aff2ffe6c4ffbb9fffffffffafa9f9a28fffb391fff082f08889f8fdd5f588f8ffc4cc",
  "f4fffcf4c4cff48088f09191f1e2a2f2ffffffef82f0f288f0afb2ff808fff8f8ff0ffffff9fb9f9f080f8",
  "c4c4fff2a2ffaaabfffff7ffbbfbffe6eefeb3fbffa2affaa2aafaf3b3fbe2a2faffffffffb3fba2aaffbf",
  "b3ffa2a2faaafffbffffffafa2ffa2a2fae6e6fff193f19f99f9ddd5f599f9ffd5ddf591f9f5919ff1ffff",
  "ffff91f1d5d5f5ffffffff93f1bfbff3bffbff9191f1999ff1ffffff9fb1f1ffffff9191fff88af88889f8",
  "ddd5fdaafaffdfddfd91fffdcccffc8088f881f0f8c080f8ffffffff93f9ffffffeffeff8080f999fff9ff",
  "ffff8fa0f98080f880f0fff082f0f889ffffd5f5f8f8fff4ccf4f1f9f5f0fff0f088f0f988f8f080f0ffff",
  "ffff9ff1f288f0ffbafff4c4f4f88ff0ffffffffa0fff080f8f2a2fff0aff098fff8ffffff98ffffd4efff",
  "9ffff490aff090aff0b3aff2d0aff0ffffffffaff092aff0bfbfff90aff0baaffaffffff9fafff90aff890",
  "affff182f0f989f8fffffff9f8fff5ccf4f1f8fff18ff0f188f0f180f0f180f1ffffffff82f0f388f0ffb3",
  "fff180f1f98ff0ffffffffa0f1f1f0f8f5c4ffffffffc889faffffffc8f8ffc4cff6c0fff6c08ff2c088f2",
  "d191f3c080f2ffffffefafffe2aaf2ffb3ffc080f2c8fffaffffffcfa0f3c080fad1f1fff082f08f89f8dd",
  "d5f5ccfcffc4cff580fff4808ff0a2aaf28180f0c080f0ffffffeff2f08288f0afb2ff8080f0888ff0ffff",
  "ffffa0f18888f88080fffff6f4f8f9f8ddf5f5ccffffc4fcf49ff9f580fff080f8f081f0f1c0f0f1ffffff",
  "eff2f08ff8f0aff2ff80f0f099fff1ffffff8ff0f180fff9f0f0fff28af08a89f8dfddf58af8ffc6ccf482",
  "f8f4cfffff8288f183f8f0c288f0ffffffef8af082f8f0fffaff939ff1cecff5ffffff8ff9f98288f88a88",
  "fff0ffff88ffffddffff99ffffc4ffff80ffff80ffff88ffff81ffffcg11/efffff82ffffafffffc4ffffc",
  "cg10/8g11/80fffff4c6f4f889f8ffffff88f8ffd5dff580f8f48ffff0a2aaf28180f0c080f1ffffffeff2",
  "f28288f0afbaffc4c4ff88fff0ffffff8ff8f98080f88081fff08af09889f8ddddf598f8ffd4cff490fff4",
  "90fff0ffffff9199f1f2aaf2ffffffff8af09288f0bfbaffffffff988ff0ffffff9fa8f99199fffffffffa",
  "aafaaaabfaffffffbbfbffeeeefeeefefeaaaffaeeeefeabaafaeaaffag12/aaaafaffffffbbbbfbaaaffa",
  "ffffffafabfbafaafaaaaafff5c6f48f89fcddd5f589ffffc5ccf4g12/8188f48180f4c988fcffffffff82",
  "ff8388f4fffaff8180f4abafffffffff8fa0f581f0fc8988fff193f18f89f8dddff588f8g20/80f8f08180",
  "f0c88ff8g12/8f88f0afb2ff8080ff888ff0ffffff9fb1f18080f88080fff086f0888df8dfd5f5ffffffc4",
  "ccf480fcf48f8ff1808cf0g18/ef86f0828cffafb6ff8084f0g12/8fa4f18084f88084fff4c6f4faabfadd",
  "d5f5f8f8ffc4ccf491f9f5fffffff088f08180ffc080f0g20/bffff081f0999ff1ffffff9fb1f18080f891",
  "91fff19ff1ffffffdddff599ffffd5dff591fff5919ff1919ff1919ff1f19ff1ffffffff9ff1939ff1ffbf",
  "ffb3bfffbbbff3g12/919ff9919fff"]

/-- Packed bitset 24 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask24 : Nat := sunMask% [
  "ffdffdffffffdfdfffdg10/7ffffffdfdff5g29/7g20/dffdg11/7ffffffffdfffffeg14/dg11/7fffff7f",
  "ffff5ffffffffeg54/7fffff7ffffe7ffffcfffffffffdff5fddffdffffeffffffffdg14/efffdff7g10/e",
  "g21/dfeg11/e7g10/d5ffffdfffdfddfdg17/7g24/dffdg47/7f7fffffffff5fffffffedffdfefff5f7dff",
  "dfffffff7fffff6dg14/7f6fff5g32/dg14/7g16/cffcffdffdffdff5ffffffffeff6fffff5fffff5g11/7",
  "ffdg11/eff6g20/cffdg32/cffcffffffdg22/6g11/7g38/cffcg35/ddffdf7g11/7ffffffdg14/7ffdffd",
  "g23/7ffffffffdfdg12/7f7fffffffff5ffffdffdffffffdfdff5dg16/4dfdff4g11/6dfdg65/effeffeff",
  "efffff7g17/6g14/eg17/effeg50/dfffffeffeffffffdfffffffeff6g11/4fffffffff7f7g27/7g10/cff",
  "cg15/7ffffc7g31/eg11/eg200/effeffeffeg26/effefffffffff7g59/7g13/dfffdfffff5g13/7fffff5",
  "g21/7g37/dfffffffff7fffffdfffff7fffffffdfffffdffffffdg17/dffffdg11/7g68/cfffffcdg11/df",
  "fffeg11/eg17/d5g11/7g34/effffffdffffcfffffffffdffdffffffffdg32/7ffdffdg23/7ffffffffdg1",
  "4/7fffffdfffff5ffffeffeffcffefffff5ffffffffeff7fffff4ffcff4ffffffffeg20/eg20/cffcg20/c",
  "g14/eg17/eg11/eg80/cfffdfcdfeffddffdg16/eg17/edffdg13/eg18/dfdffdg15/dg136/cdfeg17/7ff",
  "fff4fffff4fffffffff7feffd7g37/cg15/5ffffd7ffffdffdffffffffddfddfffffffeffeg11/eg48/dfd",
  "ffdg146/dffcfffdfcdfddfddg10/eg24/dfddg58/dfffffdg15/dg31/e7g38/dfcg12/7fffff5ffffe5ff",
  "ffffffdg28/ddffffdg80/efffffefffffdg107/dffdffffffdfdff5dg10/7fffff5dffff5g74/dfff"]

/-- Packed bitset 25 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask25 : Nat := sunMask% [
  "g41/7g65/7g41/7fffff7fffff7ffffffffeg65/e7g107/7g11/7g127/efffffeg17/7g95/eg11/7ffffff",
  "ffeff7fffff7fffff7g11/7g14/effeg89/6g11/7g239/6g83/7g17/7g14/eg17/eg62/eg14/eff6g11/6g",
  "11/7g95/eg11/eg209/eg39/7g59/7g181/7g92/eg42/7g34/eg11/eg128/efffffefffff7ffffffffeff7",
  "fffff6ffeg11/eg20/eg44/eg14/eg29/eg89/eg23/eg17/eg17/eg219/7g65/7g31/eg215/efffffeg17/",
  "eg140/e7g59/7ffffe7g362/"]

/-- Packed bitset 26 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask26 : Nat := sunMask% [
  "g71/7g35/7g14/eg113/e7g17/7g89/7g11/7g137/7f7g39/7g47/7g16/effeg47/7g17/7g89/eg11/7g20",
  "3/7g23/eg11/6g68/eg14/7g50/eg92/efffffffff7f7g57/7fffff7g43/eg200/eg48/7g125/7g47/7g11",
  "/7g55/7g68/eg66/7g34/eg132/7ffffeffeg11/7g20/eg77/eg44/eg80/eg50/eg227/efffffffff7ffff",
  "f7g307/eg165/7g53/7g11/7g124/eg134/7g102/"]

/-- Packed bitset 27 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask27 : Nat := sunMask% [
  "g29/7g77/7g123/7ffffe7g17/7g10/eg65/eg11/e7g11/7g127/efffffffff7f7g11/7g21/7fffff7g67/",
  "eg11/7ffffffffeff7g11/7g11/7g14/effeg20/eg68/6g11/7g41/eg41/7g11/7g21/7g29/7g35/7g55/6",
  "g134/eg77/eff7g11/6fffffffff7f7g38/effeg15/7ffffe7g43/eg203/eg45/7g334/eg11/eg18/7g11/",
  "7g34/eg96/7g35/7fffffffeg11/7ffffffffeff7ffffffffeff6g29/eg20/effeg20/eg44/eg131/eg17/",
  "eg219/7fffff7g53/7g34/eg14/eg203/eg165/7g40/eg12/7g10/e7g362/"]

/-- Packed bitset 28 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask28 : Nat := sunMask% [
  "g29/7g11/7g65/7g14/eg102/7fffff7ffffe7g17/7g89/7g11/7g127/efffffffff7f7g33/7f6fff7g47/",
  "7g16/effeg35/7g11/7g17/7g20/eg68/6g11/7g41/eg185/6g11/6g68/eg65/eg77/eff6g11/6ffffffff",
  "f7f7g38/eg18/7ffffeg32/eg11/eg200/eg48/7g241/7g68/eg23/eg30/7g11/7g34/eg66/7g53/7g11/7",
  "ffffeffeg11/7ffffffffeff7ffffffffeff7g50/effeg20/eg32/eg11/eg80/eg50/eg227/efffffffff7",
  "fffff7g53/7g37/eg11/eg227/eg141/7g53/7g10/e7g124/eg237/"]

/-- Packed bitset 29 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask29 : Nat := sunMask% [
  "g47/7g23/7g35/7g14/effefffffffff7g10/effeg18/efeffefff7g44/eff7g10/e7g17/7g31/7g23/7g3",
  "3/7fffff7fffff7g137/7f7g33/7f6fff7g47/7g16/effeg32/effffffff7fffff7g12/effff7g20/eff7f",
  "fffffefeg11/eg44/effffffeffff7g24/eg16/6g161/7eg22/effffffeffff6g68/eg14/7g30/efeg17/e",
  "g33/efeg12/7g28/effeffffffffeffefffffffff7f7fff7g20/eg11/efeg18/7ffffefffffeg23/effeff",
  "ffffffeffeg60/efeg137/eg50/eg113/7fffffffff7g37/7fffffffff7fffff7fffff7g49/7fffff7g68/",
  "eg44/7fffffffff7g10/eff7g20/effeffffffffeff7g30/eg28/7fff7g14/eg23/eg14/7f7g14/effeg11",
  "/7ffffffffeg11/effffffff7ffeff6g38/eff6g20/eg32/eg11/eg80/effeg12/efffffffeffeg18/efff",
  "feg12/eg23/eg25/eg69/eg11/eg23/eg35/eg22/effffffefe7fffff7g44/effffffff7g10/effeg98/eg",
  "153/efffffffeffeg18/efeg53/eg33/eg29/efe7f6g36/effffefffffffff7g11/7g259/7g29/7g47/7g2",
  "4/"]

/-- Packed bitset 30 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask30 : Nat := sunMask% [
  "g71/7g35/7g14/eg47/effefff7g47/7g10/e7g17/7g89/7fffff7fffff7g139/7g35/efff7g47/7g16/ef",
  "feg32/eg32/7g23/7g65/eg11/7g41/7g161/7g35/6g68/eg14/7g32/eg17/eg102/7f7fff7g53/7g49/eg",
  "200/eg174/7g37/7fffffffff7g67/7g68/eg54/7g46/eg66/7g53/7g16/effeg11/7g20/eg11/eg44/7g2",
  "0/eg44/eg80/eg50/eg237/7fffff7g64/effeg404/e7g53/7g11/7g259/7g77/7g24/"]

/-- Packed bitset 31 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask31 : Nat := sunMask% [
  "g47/7g23/7g35/7g14/eg12/7g41/7g47/7g10/eg18/7g89/7fffff7fffff7g173/7fffff7g47/7g16/eg3",
  "5/effffffff7g23/7g30/efeg63/effff7g203/7eg29/effff7g83/7g30/efeg51/efeg12/7g160/eg63/e",
  "feg137/eg164/7fffffffff7g37/7fffffffff7fffff7g55/7fffff7g68/eg54/7g46/eff7g30/eg47/eg4",
  "0/7g14/eg14/7g20/effffffff7ffeff7g41/7g20/eg125/eg15/eg47/eg119/eg35/eg35/eg29/efeg447",
  "/eg29/eff7g53/7g11/7g259/7g77/7g24/"]

/-- Packed bitset 32 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask32 : Nat := sunMask% [
  "g47/7g23/7g35/7g14/effeg47/efff7g47/7g10/eg18/7g89/7fffff7fffff7g137/7f7g33/7f6fff7g47",
  "/7g16/effeg32/effffffff7fffff7g17/7g20/eff7ffffffffeg11/eg44/eg11/7g41/6g185/eg11/6g68",
  "/eg65/eg35/eg164/eg11/eg200/eg284/7fffff7g68/eg54/7g37/effffffffeff7g134/effeg11/7ffff",
  "ffffeg11/effffffff7g44/eff6g20/eg32/eg11/eg80/effeg47/eg62/eg164/eg80/effeg405/7f6g41/",
  "efffffffff7g11/7g259/7g77/7g24/"]

/-- Packed bitset 33 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask33 : Nat := sunMask% [
  "g47/7g23/7g35/7g14/eg12/7g10/eg30/7g77/7g89/7fffff7fffff7g139/7g35/7g113/7g18/effff7g3",
  "0/eg95/eg178/7eg29/effff7g68/eg14/7g30/efeg51/efeg161/eg11/eg63/efeg137/eg284/7fffff7g",
  "68/eg44/7fffffffff7g10/eg23/eg11/eff7g119/7g14/eg14/7ffffffffeg11/effffffff7ffeff7g38/",
  "eff7g20/eg125/eg23/eg159/eg11/eg23/eg35/eg29/efeg173/eg183/eg89/eg34/7g36/eg286/7g29/7",
  "g47/7g24/"]

/-- Packed bitset 34 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask34 : Nat := sunMask% [
  "f5dffdfffffffddff5dffffff7fff7ffffffd7dff7d5dff5fffffff7g16/d7dff5g12/ddfff5g11/5dddff",
  "fffdffff6e6g11/7f7g24/e6g10/e6fff7g31/efff7ffffffefe7ffe6ffffeee6fff4f7ffffffffdff5fdc",
  "ffdfff5fdfdffffffe7ffffc4fffdffffffc4g10/eff7ffd7fdfdg12/ccg13/7ffffffffe7f5g125/efedf",
  "fdffdffdffdcfcffdcfdffffffffdffffffcfffefffefefcfcg33/cg10/dffcfffefffffefefff4fefcddf",
  "dfdfdfdf5fcffffdffcf5ffffffcefff5dffffdf7fff7fcfcf5ffffffeffef6d7fdf5g13/cfff5ffffffcf",
  "fcfdc4fffffffcfff7f7fffdfffdffffffdg17/e6eff7cceffff7f7f7g19/7fff7eg11/efeff4g30/dffdf",
  "ddffdffffffffdfdffdffffffdfdffdfddfffffffffdffdfdg12/dfddfdg13/dg10/dffdfddddfffffddff",
  "ffdffdffffffdfdfffccg23/ddffcf7fff6f5fff7ffffffeffff6d7dg33/c4ffffe6fffff6efffffdfffff",
  "dg22/7dfffeeefffffffffeeg12/effff7g28/efefffeecffff7fffffff6g22/eff7ffffffeffff6eg11/e",
  "ff6f6g11/6fffff7eg13/eg21/efe6fffff6g11/7fffffffffefefffffffff6fffee7g10/e6feg47/6ffeg",
  "133/effeg36/efeffefff7ffeffefeg18/eg25/efffffeg130/5fffdfdfffdffffffddfffff5g10/d7fff5",
  "d5fff7fffff7f5g15/7f7fff5g30/ddg12/cefffddg10/dfffffdceg10/cffff5cffffffefff5g12/e7fff",
  "fdg16/dg12/eefff5fffff7d7ffffffffdffdffffffffceg16/c6ffffeefffff7f7ffcefdffffffffeffff",
  "ff7g16/ceg10/cff5ffc6fffff7f5fffdcffcffdffffddff5fdfffff5eff5fffffff7cff4f7eff6f7fffff",
  "7fff7g11/6fffff5g13/deff4g11/5fffffff7cffffffefeg11/7fefffffffff7fffffff6fff6fffffff7f",
  "ef7f7fff7fffffffffef6g23/7fffffffffef7f6fffff6ffffffcefcdfddfdffdffddefdfffeccfdffffff",
  "dfffffcecffdfffefecefcfeffffffeffefeg18/cg11/cffdfddefffffecffff6g23/7g10/eefffffeffff",
  "f7ffffeg11/effffff7ffffeg12/eg10/eg12/efffff5c6fdfdddffffffffcdfdffd5dffdffffffeffffee",
  "7effee7fefef5f6fdffffffeff6fed7ddfdeg23/cffcfdd5dfffe7cffff5dffdfffffffddffdfcfeffdfcf",
  "fdfffffffefffeg13/6fefeffffffffeffed7dg27/dfecfdd5dg130/dcefcdffdffddddfdfdffffffccfdg",
  "12/ddg10/cdfefcffffffffeeffdfddfdg24/efeeffffffffefccfff5f7ffdffdfdffffffcdfeg20/cdfff",
  "eeff6f6cdfffcg12/dffdf5g12/cdfff6ffffffdff5fde7efffffe4fffdf7ffdffffffff7ffffffffddfdf",
  "dffffffdffffdd5g25/7g32/dffffdf7fffff7f5ffffcefffffffffdddffffffffd5ddg15/4cffff7ffffe",
  "efeg32/ddg10/dfffffc4eg11/dffdffffffdddffddg17/dfdffdffdffdfffffffdg52/dddfffffffff"]

/-- Packed bitset 35 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask35 : Nat := sunMask% [
  "f7fffdfffffffdffffdffffff7fff7g61/dfffdg11/7g13/7f7g101/7fff7fffffff7fff7f7g14/dffdg32",
  "/ddg34/ddg13/7g140/dffdfffffdffddfdffddfdffffffffdg18/dfdg33/dg33/dfdfffdfdfff5fdfffff",
  "ffff5g11/5g11/7fdfff5g31/dfffdg13/7g11/7fffffdfffdffffffdg22/7fffffff7fff7g41/dg35/ddf",
  "fdg38/dffdfdg62/dfffffffffdfdfffddg29/7fff7fdg53/7g11/7g147/7g11/7g29/7g45/7g293/7g189",
  "/7fffdfdfffdffffffddfffff5g10/dffffdg13/dg66/dfffffdg17/dg11/dg30/7g56/dffdffffffffdg3",
  "2/7ffdffdg32/dg14/7fff7fffffff7g10/dffffdfff5fdfffff7fff5ffffffffdff5fffffff7fffffffff",
  "7g31/dfffdg385/7dffffdddfffffffffdfffff5dg22/7fffffdf7g64/dffdfffffffddffdffffffdfdffd",
  "g212/dffdfffdffddddfdffffffffddfdg24/ddfffdg61/7f7fffffdfdfffffffdg31/7fffdfffdg31/dg1",
  "3/7g11/7ffffffffdg29/dffffdg67/7g12/dg10/ddfffffffffd5dg82/7g12/dffdffffffdddffddg17/d",
  "fdffdg78/"]

/-- Packed bitset 36 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask36 : Nat := sunMask% [
  "fffffdg12/dg10/7ffffffdffff7fffff5g59/7g14/eg51/eg47/eff7g10/e7g17/7g89/7g11/7g127/edf",
  "fdfffffdffdffdffdffdffffffffdg16/efffdg67/cfffffdfffff7g23/5fffffdfffff7fffffdffffffef",
  "fff6g23/dffffffefffffeg22/dffffffdg22/7dg10/7g24/eg16/cg33/dfddffdffffffffdfdffdffffff",
  "dg17/dffdfdg62/dffdffffffffdfffcg25/dffffffff6g17/7g36/eg13/eg51/eg13/eg33/efeg44/7g11",
  "/6g29/7ffffffeg13/eg23/eg44/eg12/eg53/eg133/eg48/7g193/dfffffdffffffdg23/dffff7g74/cff",
  "fffdg17/cg17/dg23/e7g34/eg21/dffdffffffffcg35/eg11/eg23/cg17/eg13/cffcffdffffffff5ffff",
  "ffffeff5ffffffffcff4fffff7g23/eg20/effcg20/eg44/eg29/eg50/cffcdfddffffdfffdffdffffcdfd",
  "g12/dffffdfffffecffdffffffffeffffeg18/cg25/eg57/eg11/eg11/eg23/eg35/eg10/dg11/effffffe",
  "ffffefffffdg42/eg19/dffdffffffffdffdffffffdfcffdg11/eg207/dg16/cdg14/dg11/cffffcffffff",
  "ffeg57/dffffdffffffcg29/eff7f6cffffcg30/cg14/7ffeffffffff7ffffffffdg29/dffffddg79/cg11",
  "/dg29/dfffffffffeg53/eg13/dffdg12/dg17/dffffdffdg75/"]

/-- Packed bitset 37 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask37 : Nat := sunMask% [
  "f7g11/ddff5fffffff7g12/dffff7dff5g59/5g13/7f7g13/7g87/7fff7fffffff7fff7f7g17/dfff7g11/",
  "7ffffd7g10/dg35/ddg23/7f7g131/dfffffdfffdfdfffdfdg93/7ffffddfdfdfdfdf7fffffffffdffffff",
  "ffdffff5dffffdf7fffffffdfdg31/dfffdffffffdffdfdg13/7f7fffdfffdg25/7fff7dffffff7f7g43/d",
  "g30/dffffddffdg38/dffdfdg31/dg10/dffdfdg24/dfdffffdg24/dffff7fffffffff7g49/7fffff7ffff",
  "f7g35/7g77/7fffffff7g37/7g29/7g51/7g11/7g21/7fffff7g61/7g381/dfffdfffffffdg21/7fffff7g",
  "23/7g55/ddg10/dfffffddg11/dffff7dg24/7g39/7fffff7f7g130/dffffddff5fffffff5g11/7dff5f7f",
  "ff7f7fffffffff7g11/7g19/dfffdg11/5g29/7g19/7fff7g17/7g11/7g35/7f7g253/7fffdfdfffffffff",
  "dfdffd5g23/7fffffff7g11/7g32/dg12/7fffff7g11/ddffdffffffdfdg82/7g136/dffdg16/ddg26/dff",
  "ffdg61/7f7fffffffdfffffffdg31/7fffffffdg45/5fdfffffffff7ffffffffdg17/dg11/dffffdd7g58/",
  "dffffdf7fffff7g17/ddfffffffffd5dg16/7dg57/dffffff7g46/dfdffdffdffdg72/"]

/-- Packed bitset 38 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask38 : Nat := sunMask% [
  "f7g11/dg11/7g10/dfffffd7fff5g24/dffff7g29/dfdg11/7eg12/7g75/eg10/efefffffffffefe6fff7g",
  "16/dffdfff5fdg15/dfffdffffffddg34/ddg23/7f7g127/eg13/cfffffcg27/efcg53/eg11/6fffefdfdf",
  "dfdfdf7g18/effff5fffffdf7fff7fcfcffffffffeffef6f7fdf5g13/cfff5ffffffeffcffe4g17/dfffdg",
  "29/7ddfffff7fff7g19/7fff7g17/5g30/dffdfddffdffffffffdfdg27/dffffdg12/dfddfdg24/dffdfdg",
  "30/ccg23/ddffff7fff6fdg16/d7dg33/ecffffe6fffff6g36/dg16/eg59/7g40/effff6g29/7g44/eg245",
  "/eg48/7g58/eg130/7fffffdfffdfffffffdfffff7g17/5g11/dg17/7g35/dg12/efffffdg10/dfffffdce",
  "g10/cffff5dg10/dg13/7ffffdg16/dg12/eefff5fffff7f7g51/7fffffeg17/7g17/eg17/6g12/effeffd",
  "ffffdfff5fffffff7eg11/cff4f7fff7f7g21/efffff5g14/eff4g11/dfffffff7effffffffeg11/7feg21",
  "/6fffffff7fef7g17/6g23/7fffffffffef7f6g251/7g16/edfdg14/eg11/effffffdfeffffffffeff6fff",
  "7fdffeg30/5ffffe7g17/dfffffdffffffcg14/eg60/dfeeffd5g139/dg16/ccg14/ddg10/cdfefcg12/df",
  "ddfdg27/effffffffefeeg13/dffffffedfeg21/dfffffff7f7edfffcg15/df5g12/effff6fffffffff5fd",
  "fffffffff6ffffffffdg29/dffffdd5g25/7g32/dffffdfffffff7f7ffffeg10/dg29/5dg12/eg32/ddg16",
  "/cdeg129/"]

/-- Packed bitset 39 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask39 : Nat := sunMask% [
  "fffff5g19/dfffdffffffbfffffb5fff5fdg21/7b7fff7g29/5bdg12/eg12/7g20/bfffffb7fffff7ffffe",
  "7g16/bfffffbff7ffffffffeg11/efeg11/e7g17/7g20/bg18/7fbg11/3g35/7fff7f7fff7f7g127/cffff",
  "fdfffffdfcfffffccg16/ddffdfffffcfcg12/eg38/dfeeffeg11/4bdf9fdfdf5f7g18/effffdbffff5f7f",
  "7f5fcf9ffffffffeff3f6b7fbf5ag12/cfff5ffffffeffdffe4fffcfff3fffffff7g30/afffffbdg11/4g1",
  "5/7f7fff7ag16/6g19/effffffbffebfb9fdfffdg10/ddfdffffffefag15/eef9fcg12/bf99fdag13/eg12",
  "/dfdfe99fffebfffffdff5g12/ecg18/dffcfddfffe5fff4f5fffdffffffeffffff7dg16/efff6g12/ecff",
  "fcffffffffcfffffbg34/7bfffefffffeeg36/bfffffffffefeg10/7g12/bbg19/eg11/efffff7fffffff7",
  "f3g11/7f7f7bfffefbfffffffffefeg16/ef7fef7efffffag22/eeffeffffffffeffeg12/eeg22/bfbg10/",
  "eg10/efefffafebfeg12/bfdffffdf5f7fffffffffdg27/5fdg11/7f7ffffffbffbg35/3ffff8ffeg45/7f",
  "cf5f3fdg31/dfffdg13/df9fff6f3g127/cfdfffdfffffffcfffffcg16/b5fff7fffff6f4g15/6f7fff7g1",
  "3/efffeg12/b4fffcffffffff8ff4ffddfffffffffdfdfffdcdfcg13/59ff5fffffff5fffdffffffffe3ff",
  "ff9bf5ffbbfffffffffdaffeffffffffeff5f5fffef7g12/ddg15/edffeg11/efffffff7fff7f6fbfeg13/",
  "7fbf7ffbbg13/eg11/7f699feffffffffcff4ff99fffdfff5ffffffffeffdffffffff8ffcf7fff7f5f7fff",
  "7f3g11/bfef7fff5ffb3g10/aff4ffffffffeffdfd99fef7e7fffffff4fdfffdfffff7fcfffffffffcffff",
  "ffbffffcfffffff5fff5f4f3fdfffffffff3f6fffbf5g27/7f5b4g12/cffcff99fdfffffdfefdfffecdfcg",
  "13/7fffdfffffcf6fbg13/efff9g19/dg11/dfef9fcfeabg50/efffffeg11/effffff7ffffeg23/eg35/ed",
  "fffffffffdffffffaffffeffffffeffffcf5fffdffffffefffffb7fffdbfbg26/db59ffdffffffff8ffefd",
  "dffffdfffffcffffffcffeg11/eg15/bg10/effebf9bffbfbbg22/efffbd9bg136/ddg17/dg15/ddfffedf",
  "ffcedfffdg14/ddfdg27/dg10/eg12/9ffffffffecg23/dfffffdf7f4ecfffcg15/9f5bg11/effff4fffff",
  "ffff5fdacf9fcfef3ffffeg14/5g18/efcffdf5dff7g18/effff6f7ffffeg23/efeffde7cffcf6efffffcg",
  "10/dfffffdfdg21/7dffff5ffffeffbg33/dbg15/edddfff7bbffff9ff5g11/7fffffffddg14/dffdff5fd",
  "fffdfdg15/7bf9fffffbg11/bff7g13/d9ffdffffff"]

/-- Packed bitset 40 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask40 : Nat := sunMask% [
  "g47/7g23/7g35/7g14/eg51/eg62/7g17/7g53/7g35/7g11/7g175/eg71/eg11/7g29/7fffff7g12/effff",
  "7fffff7g17/7ffffffeg94/7eg16/6g162/eg22/effffffeffff6g68/eg45/efffffeg47/efeg44/eg11/e",
  "g15/7g11/7f7ffffffeg13/eg23/efffffeg23/effeffffffffeffeg12/eg49/eg137/eg284/7fffff7g17",
  "/7fffff7g44/eg44/7g20/e7g25/effffffffeff7g65/7g23/7g29/7g14/effeg11/7ffffffffeg11/effe",
  "fffff7g29/7g14/eff6g20/eg32/eg11/eg80/effeg20/effeg23/eg62/eg57/eg11/eg11/eg23/eg35/eg",
  "22/effffffeffffeg68/effeg23/eg11/eg62/eg183/effffeeg83/eg32/7f6effffeg17/7g12/effffeff",
  "fffffff7g11/7g362/"]

/-- Packed bitset 41 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask41 : Nat := sunMask% [
  "g47/7g23/7bg34/7g48/bfffffbg29/bfffffbg443/bffff7fffff7g17/7ffffffbg16/7g102/eg16/7g16",
  "2/eg29/effff7g114/eg53/efeg779/bff7g20/eg23/eg11/eff7g119/7g29/7ffffffffeg11/effffffff",
  "7g44/eff7g20/eg131/bg17/eg89/ag69/eg11/eg23/eg35/eg17/bg11/eg23/bfffffffbg111/bfbfffbf",
  "bg23/eg183/eg89/eg34/7g24/bg11/eg67/eg27/eg35/efeg11/eg140/7g29/7g24/bfbfffffbg14/7g24",
  "/"]

/-- Packed bitset 42 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask42 : Nat := sunMask% [
  "g43/7fff7g23/7f7fff7g29/dfdg25/7g119/7g93/7fffff7g135/dfffffdfefffffcg17/dfffffffffeg5",
  "3/dfeg17/dfdfdfdf5g20/effffdfffffff7fff7g12/eff7f6f7fff5eg12/cfff5ffffffeffdffe4g46/ef",
  "fffffdg29/7ffffeg16/7g33/dfdfffdg10/ddffffffffefeg39/eg13/eg12/dfdfedffffeg22/ecg18/df",
  "fcfddffff7fff6g12/effffff7dg34/cg125/7g33/eg11/eg29/7f7ffffeg30/efffff7eg490/dfffdffff",
  "fffcfffffeg17/5g29/7g17/eg17/5g19/dfffffffffdfdfffdcdfcg13/5dff7g21/7fffffffdg26/eff5f",
  "5fffff7g45/efffffff7fff7g19/7fff7g17/eg11/7f6g23/dfff5ffffffffeffdffffffffcffcf7fff7f7",
  "f7g19/efffff5fff7g10/eff4g11/dfffffff7eg22/dfffffffffcg11/efffffff7fff7g15/7f7fffff5g2",
  "9/df4g29/efffffeeffeg23/eg17/eg37/efffffeeg141/edfffffffffdffffffeffffeffffffeffffeg12",
  "/effffff7g35/5dg22/dfffffdffffffcffeg11/eg29/eg32/eg144/dg17/dg16/dfffeffffeg20/ddfdg2",
  "7/dg10/eg12/dffffffffecg23/dg31/df5g12/effff4fffffffffdfdecg27/dg18/effffdf7g22/effffe",
  "f7g28/efeffdefcffff6eg46/7g64/eg131/"]

/-- Packed bitset 43 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask43 : Nat := sunMask% [
  "g506/eg17/dg65/eg287/eg39/eg13/eg17/dg27/eg19/dfffffdfffeg17/eg101/eg53/efeg761/eg77/e",
  "g161/eg11/cg53/eg11/eg11/eg149/eg231/eg29/eg175/eg179/dfffeg67/eg21/eg71/eg17/eg49/eg2",
  "7/eg11/eg23/efefffefcfffffeg243/"]

/-- Packed bitset 44 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask44 : Nat := sunMask% [
  "ffffff7ff7f77777f7f7777f777fff77777f77f77ff7f7777777fffffffff7f7777ff777ffffff77ff777f",
  "777f777f7ff7f777ffffff777f777ff777ffffff7f77f7777ff7f777ffffffff7777f7g12/7f7g10/777f7",
  "ffffff777ff7f7ffff7f77f7777ff7f777f7f7f7ff777ffff7f7f7dddfffffffff5f555ffd5d5f7d55df5d",
  "557f5df55f5d555f7f7g11/7f7f7ff77f5dddff7fff7f5d57dfdddfdg19/7ff77fddfffd5dff5555ff5ff5",
  "ff5d55ffdfddffdd55ff5d55ff5577g17/7ff7755fff777ff777fff7755fff5f5ffd5ddffdd77ff7f77ff7",
  "7ddffffddfddf55f557f5f55f77f7fffffd575df55f55f55777f7g20/5dfdf7ffffff7df5f7ffffffd5f7f",
  "f55f55777ff7777f7f7dffffd5ff5555ff5f5fff55d5ff5df5ff5555ff55d5ff5557ff7g12/777fff775ff",
  "dd57fff775ff5555fff55fff5f55fff55ffff777ff777ffffff7f77f7777777f7777ff7ffff77777777777",
  "f7777f7g13/7777777ff77777ff7f7fff77f777f777f77f7f777g13/7ff77dffffd5f55555f5555ff555d5",
  "f55df5f55555ff55d5f55557f77g20/7f7ff77fff775f55f5ff5f55df55575fd5f5ffffff7ff777dddffd5",
  "d5755555755fdfffdf5f7df5dd755f5575fdddfddg13/777f777ff77555fd5f7ff77ffffff555f55dddfdd",
  "55d75577fff7g132/7f7777777777f7777ff777ff77777777777ffff7777777fffffffff7777777f777777",
  "ff7ffffff7f7f77fffffff77777ffffff777ff777f777fddffddd55557df555fd557ddddddf7f77f75d575",
  "d5d5555g14/77777ff7f75f5ddfffffff7f777f5f5f55fd55555dd55f7f7f777ff777g126/7f7f7f7ff777",
  "fff77f7f77ff7f77777ff77fffffffff7g11/777f7ff7777f7ff77ffff77f77777f7f77ff77f77ff77fff7",
  "f777ff7f7dddffd7f5555555555f555fd5555ff55f55555555ff575f7g13/7777777f7ff555dd577ffff5d",
  "5555575f55f57555f5f555777f7777ff77dfdffd5d77555d57d5fdf75f7f77ff5df7555d577ddddfdd7f77",
  "g10/77777ff7ff5d7ff57fff77ffffff5d5f5ddd5f557fff77ffffff7ff77fdfdfff5d577ff5575ffff75f",
  "dddfdf555f5f7ff77f55575f7f77fffffffff77f7fffffff55dfdf7fff7f7d575f575f5fdf5fdf55d75f77",
  "7f7ff7f77g121/ddfffd7d5fdd555755f5575d5557dfd5f75555575d5757557777fffffffff7777777f777",
  "557fd577fff75f5755fffffff7777775d755ffffff77f777ffffff7f77f777ff77ff77ffff77ff77fff777",
  "777f7777777f77fffffffff7777777f777777ff777ff777f777f777f77f777f777f77777ff7777fff7g120",
  "/dfffff7fff5f57ff5ff7ff5f57ffdf57ff5f57ff5f57ff5f77g16/77ff7f57ffdff7ff7f5fff5f57ff7fd",
  "7ffdffffffff7ff7f7fff7fdfdffd5f5d55575555f7555d575fdf5755fdf755fddfdddd777g10/777f777f",
  "7775f5dd777ff77ffffff575f57dfdddddfdfddf77f777ff777dddffd5df555fffffff7555d5555dfd5555",
  "555555d555555f7f7fffffffff77777g18/5d5755555f55d55755ffffff777f77ffffffddfffdffffff557",
  "5dff575fd7777ffddfdddf575dd55fdfd777g10/777ff77f7ff557ddd77fffffd7fddffffffd575dd55fdd",
  "df7fffffff7ffddfffd5d755d557555ffffff7777ff557555ffffff7777777777fffffffff7777fffffff5",
  "77dd577ff775d75575f7f5ff5f55555f555777f777ff777dddffd5d5d55555d55f55f5d5f5dfffdddddd55",
  "d5d55fd557g12/7ff77f7ff7755ddd7ffffff5d5f55d55f5ff55d5555dd55ffffff7fff77dddfff5f5d5f5",
  "55d57f5d55fffffff55555755d75ff555577777fffffffff77f77f7ff77755dd777ff7f5f55575ffff7d55",
  "d5755df57777f77f7f777fffffd7df555f5f5d5f5f5dd75f5df7df55575f55d75ff55g13/7f777fffffff5",
  "fdd5ffffff7df55575ff5ff5f5f5f5f57d77ff77ffffffdddffd5fd555dddddffddf5f7dd7ff5fd5575dd5",
  "fdfdd5757ff7g11/7777ff7777dddf77fff777fd5555ddf55ddd555ffffff7fff77ffffff"]

/-- Packed bitset 45 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask45 : Nat := sunMask% [
  "ffffff7ff7f77777f7f7777f777fff77777f77777ff777777777fffffffff7f77777f777ffffff77ff777f",
  "777f777f7ff7f777ffffff777f777ff777ffffff7f77f7777ff7f777ffffffff7777f7g12/7f7g10/777f7",
  "ffffff777ff7f7ffff7f77f7777ff7f777f7f7f7ff777fff77f7f7dddfffffffff5f555ffd5d5f7d55df5d",
  "557f5df55f5d555f7f7g11/7f7f7ff77f5dddff7fff7f5d57dfdddfdg19/7ff77fddfffd5dff5555ff5ff5",
  "ff5d55ffdfddffdd55ff5d55ff5577g16/77ff7755fff777ff777fff7755fff5f5ffd5ddffdd77ff7f77ff",
  "77ddffffddfddf55f557f5f55f77f7ff7ffd5755f55f55f55777f7g20/55fdf7ffffff7df5f7ffffffd5f7",
  "ff55f55777ff7777f7f7dffffd5ff5555ff5f5fff55d5ff5df5ff5555ff55d5ff5557ff7g12/777fff775f",
  "fdd57fff775ff5555fff55fff5f55fff557fff777ff777ffffff7f77f7777777f7777f777fff7777777777",
  "7f7777f7g13/7777777ff77777ff7f7fff77f777f777f77f7f777g13/7ff77dffffd5f55555f5555ff555d",
  "5f55df5f55555ff55d5f55557f77g20/7f7ff77fff775f55f5ff5f55df55575fd5f5ffffff7ff777dddffd",
  "5d5755555755fdfffdf5f7df555755f5575fdddfddg13/777f777ff77555fd5f7ff77ffffff555f55dddfd",
  "d55d75577fff7g132/7f7777777777f7777ff777ff77777777777ff7f7777777fffffffff7777777f77777",
  "7ff7ffffff7f7f77fffffff77777ffffff777ff777f777fddffd5d55557df555fd557ddddddf7f77f75d57",
  "5d5d5555g14/77777ff7f75f5ddfffffff7f777f5f5f55fd55555dd55f7f7f777ff777g126/7f7f7f7f777",
  "7fff77f7f77ff7f77777ff77fffffff7f7g11/777f7ff7777f7ff77ffff77f77777f7f77ff77f77ff77fff",
  "7f777ff7f7dddffd7f5555555555f555fd5555ff55f55555555ff575f7g13/7777777f7ff555dd577ffff5",
  "d5555575f55f5755575f555777f7777ff77dfdffd5d77555d57d5fdf75f7f77ff5df7555d577ddddfdd7f7",
  "7g10/77777ff7ff5d7ff57fff77ffffff5d5f5ddd5f557fff77ffffff7ff77fdfdfff5d577ff5575ffff75",
  "fdddfdf555f5f7ff77f55575f7777fffffffff77f7fffffff55dfdf77ff7f7d575f575f5fdf5fdf55d75f7",
  "77f7ff7f77g121/ddfffd7d5fdd555755f5575d5557df55f75555575d5757557777fffffffff7777777f77",
  "7557fd577fff75f5755fffffff7777775d755ffffff77f777ffffff7f77f7777f77f777ff7777ff77fff77",
  "7777f7777777777fffffffff7777777f777777ff777ff777f777f777f77f777f777f77777ff7777fff7g12",
  "0/dfffff7fff5f57ff5ff7ff5f57ffdf57ff5f57ff5f57ff5f77g16/77ff7f57ffdff7ff7f5fff5f57ff7f",
  "d7ffdfffffff77ff7f7fff7fdfdffd5f5d55575555f7555d575fdf5755fd7755fddfdddd777g10/777f777",
  "f777575dd777ff77ffffff575f57dfdddddfdfddf77f777ff777dddffd5df555fffffff7555d5555df5555",
  "5555555d555555f7f7fffffffff77777g18/5d5755555f55d55755ffffff777f77ffffffddfffdffffff55",
  "75dff575fd7777ffddfdddf575dd557dfd777g10/777ff77f7ff557ddd77fffffd7fddffffffd575dd55fd",
  "dd77fffffff7ffddfffd5d755d557555ffffff7777ff557555ffffff7777777777fffffffff7777fffffff",
  "577dd577ff775d75575f7f5ff5f55555f555777f777ff777dddffd5d5d55555d55f55f5d5f5dfffddddd55",
  "5d5d55fd557f7g10/7ff77f7ff7755ddd7ffffff5d5f55555f5ff55d5555dd55ffffff77ff77dddfff5f5d",
  "5f555d57f5555fffffff55555755575ff555577777fffffffff77f77f7ff77755dd777ff7f5f55575ffff7",
  "d55d5755df57777f77f7f777fffffd7df555f5f5d5f5f5dd75f5df75f55575f55d75ff55g13/7f777fffff",
  "ff5fdd5ffffff7df55575ff5ff5f5f575f57d77ff77ffffffdddffd5fd555dddddffddf5f7dd7ff5fd5575",
  "dd5fdfdd5757ff7g11/7777ff7777dddf77fff777fd5555ddf55ddd555ffffff7fff77ffffff"]

/-- Packed bitset 46 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask46 : Nat := sunMask% [
  "g14/7fffffffff777g20/7f7g11/7g22/7g23/7f7ff77ffff7g122/dg17/7fff7f77g14/7f5fff7g17/7ff",
  "7g16/5g33/dg18/5ffff55g10/ddg34/77ffff7ffff77ffff7ddfff7ffffffdfffff77g10/dg14/7ffffff",
  "ff7ff7ffffffffdfffffdfffff7g23/dg11/7g20/5ffffffff7ff7g26/dff5g17/7fdfff7g13/7g17/7fff",
  "ff7dffff5ffffffdffff5fffff7fffff7g19/77g40/7f7f7g20/7ffffffff7g29/dg38/5fff7g23/7fffff",
  "7fffff7f5ff5ffdff5ffffff7fddfdffffff7fffffffdg11/77g28/dg16/777f777fff777fffffffff7g18",
  "/5fd7f7g146/77g10/77g20/7ff7g10/77ffffffff7g16/7g18/7f7ff77ff7f7ffdg16/d7fffdfdg10/dff",
  "ff5fd7f5g14/77f77ff7g14/7fffffdg11/dfdfffffffff7ffff7g135/7g10/77g34/77ff7ff7f7g12/7f7",
  "ff7fffff7ffffff7ff7ffff7ffffff7f7fffffdg13/5fffff5f7fffffffffdfffffff7f7g13/7f7fff7f7f",
  "ff5fffdg11/dfffff5fffffffffdfdf7fff7f7ffffffdffdffffffff77g10/77fffffffffddffffffffdg1",
  "4/77f7g11/dg13/ddg14/7fffffffff7g247/dg13/57g16/dffffdf57f7f7f7fffffffff77ffff7f7f7f5f",
  "ffdffffffdf5ffdg14/dffdg56/77ff7ff7fffffffff77ffffff7ff77ffff7g23/7ffffff7g275/7g22/77",
  "g17/7ffff7fffff7g180/dg17/dffffdg30/dfffdg24/dffdfdg12/dffffdfffffffff7ffffffff77f7g14",
  "/7ff7f7g13/7f7fffffffff7fffdffffff5dfff7dg11/dff5f577fff77ff7f7fffffdffffffff7ffffffff",
  "f7f7dg14/7ffff77g12/7fff7f7fff7g12/7f7g18/dffffffff7g19/7g29/77f77g22/77g29/7ffff77f7f",
  "f7fff7f7fffffdg13/5fffffff7fffffffffdfffffffff5g13/7f7f7fffffff5fffdfffffffdfff5g15/7f",
  "dg14/dffdg20/dg11/dfffffdff5g17/77ffff7g17/5fffff5g17/7ffffff"]

/-- Packed bitset 47 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask47 : Nat := sunMask% [
  "g242/dg21/7f77g16/dg41/7g58/7g11/dg82/dg35/dg35/dg71/dff5g62/dg11/dg142/dg38/dg41/5ff5",
  "ffdg14/dg14/dg12/7g46/77ff7g187/7g11/77g34/77ffffffff7g16/7g20/7ff7ffffffffdg23/dg17/d",
  "ffdg218/7g44/7g30/7fffffff7g131/dffdffffffff77g21/ddg23/77f7g26/dg14/7g257/dg13/7g17/d",
  "ffffdfdg16/7fffffff7f7fffffdffffffdf5g20/dg73/77g322/7g256/dg34/dg24/dffffdg17/dffffff",
  "fff7fffffffff7f7g19/7g29/dffffffdffff7g12/dff5f5g17/dffffffff7fffffffff7f7dg14/7ffff7g",
  "86/7g87/7fffff7f7g14/dg13/7fffffff7fffffffffdg23/7f7g25/7g15/7fdg132/"]

/-- Packed bitset 48 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask48 : Nat := sunMask% [
  "g242/dg21/7f77g14/7g96/5fffff7g83/7g154/dffdg19/dg35/7ffffffdffffdffffffdffffdfffff7g1",
  "31/dg38/dfff7g29/7g13/dffdffffff7fddfdg77/7fffff7g11/7g182/77g20/7ff7g10/77g46/7ff7fff",
  "fffffdg21/dfdg15/dfdffdg54/dfdg161/7g35/7g39/7fffffff7g131/dffdg21/7fffffffffddg23/77g",
  "27/ddg272/dg13/5g17/dffffdfdffff7f7fffffffff77ffffff7f7g32/dffdg60/7g12/77g39/7ffffff7",
  "g275/7g22/77g28/7g180/dg17/dffffdg59/dffdfdg17/dfffffffff7ffffffff77f7g14/7ffff7g54/df",
  "f5f577fff7g11/dg18/7f7dg14/7ffff77g12/7fff7fffff7g33/dg28/7g33/7g53/7fffff7f7g14/dg13/",
  "dg17/dg23/7fff7g41/dg14/dffdg32/dfffffdffdg72/"]

/-- Packed bitset 49 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask49 : Nat := sunMask% [
  "g242/dg17/7g23/dg21/7g72/7g17/dg82/dg35/dfffffdg167/dg193/dg47/dg92/77g16/7g218/7g45/7",
  "f7ff7ffffffffdg17/7g16/dffffdfdff5g254/7fff7ffff7g30/7fffffff7g28/7g17/dfffffffff7g13/",
  "7fffff7g54/dffdg56/7g29/dg272/dg13/77g16/dffffdfdg16/77ffff7fff7g475/7g10/7g203/dg202/",
  "dg36/7ffff7g86/7g87/7ffff77f7g14/dg13/7g17/dfffffffff5g13/7g63/dg32/dg26/77ffff7g48/"]

/-- Packed bitset 50 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask50 : Nat := sunMask% [
  "g11/7f77ff7f77fff777fffffffff77fffffffff77g12/7fff7g24/7g19/7fff7ffff7ffffff7f77f7f77f",
  "f7g43/7f7f7g13/7g12/7ff7fffffffff7ff7f7ffff7f7f7ddg19/dff7g11/7ff7ff5fffff7g17/7fffff5",
  "dfdg14/ddg22/7ff7g143/dg53/dg29/dg14/dffffd7ffdf5fffff7fffdfd5ffdffffffff5ffdfd5ffffd7",
  "g16/77ffff7ffffff7ffff7ffffff5ffff5ffffff5ffff5fffff77ffff7ffffff7f7ff7g25/777g21/7g10",
  "/77fff7f7fff7ffffff7ffff7g24/dfffff5f77ffff77g20/7ff7ff5fdffffff7g20/7f7fff7g13/5fffff",
  "ffff5fd5ffffffff7ff7ffdfffff7dfffff7fffffdg41/7fff777ffff55fffff7fff7g23/7f7fff7g132/7",
  "f77g10/7fffff7fffffffff7f77ffffffff7ff7g10/77ff7fffff7f7g33/7f7fff7ff7ffffdfffdfffffff",
  "f7f7ff7dfddfddg10/57fd5fdff5g14/77f7g24/5f5ff5ffffff5fd5ff7f7ff7g132/7f7ffffff7g10/7g3",
  "5/77g10/7g15/7f7ff7ffffff7ff7ffffffff7ff7f7g122/dffdfd77f5fff7f7fdg18/5ffdffdffffff7g1",
  "0/77fffffffffd7ff5g13/ddg24/7ffdfdffffdd7g14/dddfffffffff7ff7ffffdffffff7g10/7g11/dfff",
  "7g11/5f5fffffffff5fd7fff77ffff7f7g122/ddfffdffdffff777f7f57ffd757fffffffff575ffd5fdff5",
  "f7f7fffffffff777ff7ff7f7f57ff577g22/7fdff5g18/7f77f7f7ffffff7g16/7f7ffffffff7ff7ffffff",
  "fff777f7f7f7f7777ff7f7fff7ffffff7f7ff7ffffff7ff7f7f7fff777fff7g240/dfdfffffddfff7fffff",
  "7fdff57dg10/7d5ffdfdfff77g13/7ff77f7ff5fddff77g22/dfdffff7ffff7fffffffdffdg14/7dfdff5d",
  "g10/dffdffdffdg14/77g28/5ffdg14/7fffffffffddfffdg13/d7dfd7f7g11/75fddffffdg18/7ff7ffff",
  "7dfdg24/dffdfdfffffffff7ffffffff7f77fff777f7ffffff777g15/7ffff7g24/777ff777fff7g18/7ff",
  "7f7777ff77ff7f7fffffd7dfff5fffffff57ffd7f7dg14/7fffff7g12/7fff7f7fff775fdf7g13/dg13/df",
  "5ffffff7ffff7ffffff7f7ffff77g33/7ff7g15/7ffff777ffff7g10/7g11/7fffff777ffff7f7fffffffd",
  "fdfffff7fffffdfffdf5g11/7fffdfffff5g13/7fff7fffffff7fff5g29/dg12/dddffdg13/dg16/dfdffd",
  "g32/dg15/dddffdg24/"]

/-- Packed bitset 51 in the quad geo6r10pos z certificate. -/
noncomputable def certificateQuadGeo6R10PosZMask51 : Nat := sunMask% [
  "g14/7fffffffff777g20/7g13/7fff7g44/7fff7ffff7g105/7g38/7g17/5g47/ddg273/dg15/dfddffdg1",
  "4/dffffdg17/7g17/7ffffffdffffdffffffdffffdg11/7g135/7g26/7fdffffff7g26/7g13/dfffffffff",
  "7fd5ffffffff7ff7g63/7fff7g17/7g182/7g21/7ff7g10/77g46/7fff7ff7ffffdg21/dfdg15/dfdffdg5",
  "4/dfdg150/7g10/7g35/77g38/7ff7ffffffff7ff7f7g122/dffdg13/dg18/dfffffdg17/77g27/ddg24/7",
  "ffffdg23/dg77/dg140/dffffffff77fff5fffdg18/dfdff7f7g12/77fffff7f7g32/dff5g60/7g12/77g4",
  "6/7ffff7g264/7fffff7g22/77g13/7ff7ff7ffffffff7g180/dfdfdg18/dffffdg54/dffdfdg27/7fffff",
  "ffff7g16/7ffff7g57/7f777fffffff7f7fffffdg18/7f7dg14/7fffff7g12/7fff7fffff7g33/dg28/7g3",
  "3/7g53/7fffff7f7g14/dg41/5g13/7fff7g41/dg14/dffdg13/dg16/dfdg52/dfffdg24/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R10PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R10PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R10PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R10PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R10PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R10PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R10PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R10PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R10PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R10PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R10PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R10PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R10PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R10PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R10PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R10PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R10PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R10PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R10PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R10PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R10PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R10PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R10PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R10PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R10PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R10PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R10PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R10PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R10PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R10PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R10PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R10PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R10PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R10PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R10PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R10PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R10PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R10PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R10PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R10PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R10PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R10PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R10PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R10PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R10PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R10PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R10PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R10PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R10PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R10PosZMask49
private noncomputable def m48 : Nat := (sunMask% ["g3600/"])
private noncomputable def m49 : Nat := certificateQuadGeo6R10PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo6R10PosZMask51
private noncomputable def m51 : Nat := (sunMask% ["g3600/"])
private noncomputable def m52 : Nat := (sunMask% ["g3600/"])
private noncomputable def m53 : Nat := (sunMask% ["g3600/"])
private noncomputable def m54 : Nat := (sunMask% ["g3600/"])
private noncomputable def m55 : Nat := (sunMask% ["g3600/"])
private noncomputable def m56 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [38260, 88362, 27467, 50681, 54796, 27482, 127017, 22465, 127056, 75568, 91502, 30013, 34758,
    130261, 158868, 119870, 80279, 258488, 111877, 80262, 85429, 104133, 252536, 40951, 76198,
    118890, 111520, 127295, 129416, 49588, 55089, 22974, 209118, 153542, 88665, 242901, 153116,
    120048, 144839, 312648, 102384, 55239, 119925, 63193, 31143, 206990, 338649, 134134, 184139,
    109621, 9558, 229977, 250934, 109662, 129977, 224061, 120289, 183839, 83619, 134152, 23906,
    55579, 100905, 153998, 134883, 252652, 279016, 64126, 145506, 38521, 120357, 23420, 80566,
    50921, 10304, 1651, 51691, 64502, 23684, 340972, 111976, 222219, 241185, 30166, 89708, 241174,
    55589, 51666, 51702, 22898, 127986, 55687, 104924, 48398, 111572, 188703, 166087, 303394,
    144485, 155550, 200198, 64957, 102440, 42331, 57165, 48569, 243168, 231202, 266384, 56639,
    40407, 80395, 51284, 1558, 120597, 243063, 28409, 49663, 120621, 56034, 55880, 78058, 120665,
    38986, 137816, 173256, 130050, 240883, 234837, 155288, 76443, 12185, 53300, 215327, 3419,
    65362, 154275, 171191, 104859, 43223, 263341, 311897, 220172, 28012, 183256, 262213, 171282,
    92255, 348188, 275351, 105931, 177266, 78268, 101622, 256302, 66088, 147859, 122140, 138102,
    177306, 176890, 128301, 261916, 39439, 14518, 58827, 57350, 226600, 338079, 166329, 93909,
    14683, 175790, 109960, 43579, 122390, 266969, 177388, 144721, 66961, 130122, 106499, 202716,
    12766, 118394, 43632, 89824, 123124, 230733, 266757, 284868, 38113, 166563, 122690, 156461,
    42981, 156664, 148198, 173996, 66381, 115469, 99010, 263498, 251165, 145740, 29386, 203465,
    58613, 100011, 93460, 24225, 135382, 25052, 138345, 14230, 25451, 283076, 181709, 13180,
    267656, 25566, 253018, 85471, 163521, 316781, 189090, 176879, 132402, 33982, 203141, 250503,
    153800, 98941, 243555, 39479, 4482, 128318, 135207, 195450, 279837, 176607, 43808, 236908,
    81453, 98945, 176929, 186264, 37726, 88707, 83719, 48722, 32429, 2905, 224109, 121673, 132434,
    203347, 171362, 205684, 177547, 215866, 263387, 2944, 261307, 2978, 237971, 156300, 181802,
    122420, 173567, 161325, 48819, 243688, 154393, 87581, 226511, 121811, 66208, 145715, 127908,
    122482, 195380, 12769, 323594, 297664, 171546, 282502, 297717, 36432, 226678, 171614, 287358,
    115493, 105801, 333550, 136320, 29339, 32083, 93396, 87672, 59067, 136763, 68425, 29372,
    176706, 174019, 77792, 78799, 59108, 293304, 251542, 103637, 77889, 186761, 340178, 247898,
    345042, 190652, 264052, 340524, 305327, 251264, 233516, 32908, 357376, 331528, 212420, 232211,
    333450, 71109, 327737, 294200, 17481, 313995, 230149, 59477, 304248, 290211, 337046, 360939,
    345506, 160878, 270591, 273554, 103694, 273576, 71484, 6475, 26380, 268415, 306578, 306031,
    276861, 328350, 307918, 59922, 271751, 262190, 71659, 225334, 265571, 45535, 123854, 214604,
    134704, 259533, 209719, 276948, 351613, 324264, 232240, 167965, 167982, 324326, 299933,
    322430, 217456, 228419, 305447, 7293, 54729, 187118, 256663, 239151, 349536, 168065, 145149,
    358988, 270758, 279006, 272569, 341846, 189553, 289681, 189573, 245130, 364253, 60058, 268627,
    204782, 182487, 341367, 85782, 132961, 193969, 18350, 317680, 168438, 344145, 347856, 217830,
    29565, 277633, 343488, 210528, 107807, 62097, 200629, 73893, 208691, 62168, 151148, 117149,
    189796, 182757, 188043, 293504, 203507, 342248, 361419, 312563, 191154, 103883, 237561,
    326429, 189852, 189859, 321255, 308431, 347161, 246346, 20921, 188295, 108460, 288645, 361470,
    113451, 126322, 330185, 316681]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [344680, 151380, 169537, 269767, 316702, 210993, 201327, 260545, 364059, 234668, 288817, 255624,
    357351, 117492, 234710, 196565, 47683, 142460, 317042, 47698, 294718, 363330, 113523, 361428,
    133428, 266672, 361689, 133463, 276087, 109061, 255724, 347535, 169631, 246687, 74991, 299501,
    265139, 255942, 50608, 271053, 255992, 219252, 265183, 88272, 278978, 142845, 347170, 277921,
    98085, 172679, 169803, 308585, 202155, 151812, 256068, 299362, 248628, 316162, 188541, 364295,
    347630, 109354, 109365, 48061, 299413, 324213, 248671, 311522]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [22266, 29814, 219394, 75396, 9076, 248687, 63134, 170064, 27502, 65, 54811, 52716, 102364,
    257563, 144821, 100702, 143008, 9227, 83134, 40912, 50909, 224042, 31125, 708, 203530, 232502,
    75703, 75743, 219445, 214809, 109545, 38400, 232005, 63220, 31095, 246972, 50211, 252568,
    37880, 83107, 28021, 63563, 213710, 9530, 38295, 22612, 76260, 64405, 35391, 300122, 164302,
    155181, 120163, 240204, 199, 63387, 22694, 10122, 23614, 219642, 29994, 23573, 104518, 50929,
    55932, 104546, 23922, 64513, 37955, 23286, 23736, 164533, 248694, 154006, 55390, 82266,
    252808, 57693, 10552, 112243, 51306, 171022, 51321, 76353, 81050, 164734, 247044, 56073,
    219662, 206938, 56304, 234903, 155754, 308634, 30452, 56578, 122060, 81377, 67668, 43678,
    327548, 173636, 1645, 136214, 104964, 80780, 64689, 40462, 38723, 114171, 10227, 236617,
    219583, 172859, 307385, 211359, 173752, 101030, 121430, 92829, 77428, 87444, 12020, 214037,
    181541, 80707, 131398, 36261, 31937, 200943, 163597, 226894, 42575, 43556, 200300, 68049,
    220215, 290674, 13680, 3015, 176650, 13730, 131219, 216093, 13834, 33801, 192379, 171689,
    249147, 68820, 189962, 68376, 34047, 3157, 43017, 128622, 53014, 165111, 115604, 293230,
    77906, 219909, 29468, 336914, 268088, 341514, 217119, 354863, 362628, 280338, 17734, 271776,
    149875, 145632, 7185, 211266, 128867, 17972, 332384, 140536, 305770, 217639, 168177, 302892,
    104053, 72541, 294971, 81992, 300310, 318409, 205856, 74124, 109100, 74959, 49371, 181232,
    33452, 335172, 182965, 343958]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [33529, 9126, 86273, 75512, 100665, 163229, 55294, 242845, 214837, 9499, 377, 27622, 206332,
    172730, 1149, 89540, 56168, 219612, 112018, 215332, 123139, 22737, 63918, 22844, 134206,
    100381, 86079, 112567, 93975, 88559, 232918, 111332, 78555, 297657, 211384, 128629, 344933,
    268478, 241420, 355550, 45678, 268691, 255273, 199939, 194976]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [9126, 98406, 48158, 9397, 75512, 100665, 163229, 37837, 242845, 75680, 27622, 173101, 336,
    172730, 242955, 222030, 89542, 64165, 219612, 134206, 209259, 215332, 22737, 63918, 76608,
    10043, 100381, 297629, 86079, 88559, 232918, 111332, 293907, 123139, 166481, 77762, 128629,
    121891, 354382, 268478, 45678, 314096, 326324, 185047, 278469]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [33527, 49464, 33544, 86273, 104122, 153149, 53923, 9499, 377, 206332, 214837, 27945, 48363,
    1149, 89540, 56168, 137464, 123139, 50800, 51656, 80403, 3217, 1678, 100914, 88693, 134204,
    112018, 51890, 112567, 24682, 111305, 88559, 78555, 297657, 211384, 156509, 94110, 344933,
    241420, 273635, 355550, 124181, 72453, 255273, 260310, 194976, 30908]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [63103, 9141, 9126, 48158, 9397, 104122, 86273, 55133, 163229, 247105, 37837, 27945, 48363,
    222030, 89540, 173101, 209259, 33742, 80403, 3217, 63918, 82365, 100381, 51890, 112567,
    258870, 111332, 293907, 94110, 121891, 99064, 259635, 299938, 260310]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [29814, 75396, 63134, 248687, 54811, 98406, 170064, 69, 52716, 257563, 48158, 100625, 37837,
    100665, 143008, 30989, 83134, 75680, 83107, 50909, 63220, 38295, 119996, 214809, 120115,
    219445, 31125, 708, 263175, 232502, 9397, 75743, 85835, 170184, 40912, 226050, 246972, 37880,
    109545, 50215, 55142, 28021, 163229, 76260, 213710, 23557, 86694, 104200, 109572, 31111,
    38376, 9530, 63563, 400, 336, 38498, 103960, 232142, 314629, 173101, 38769, 184882, 240204,
    102208, 29994, 23573, 91010, 51321, 55985, 219642, 38597, 23736, 134206, 236195, 48682, 1109,
    82333, 127347, 63918, 230684, 41389, 81050, 104546, 56073, 89359, 85555, 13002, 105052,
    215332, 39333, 53379, 1645, 1597, 222030, 83743, 80780, 89542, 171022, 64492, 164734, 64165,
    219583, 226035, 312658, 82573, 285100, 38794, 252808, 100381, 131824, 131744, 221592, 243507,
    185571, 35953, 109940, 56618, 67668, 135188, 345595, 159464, 78292, 88528, 211083, 43824,
    15482, 43678, 327548, 67264, 211392, 112941, 173636, 67504, 105856, 115604, 224969, 28367,
    80480, 101437, 10174, 37611, 111563, 40462, 82346, 102529, 56781, 143188, 87395, 56535,
    206384, 165485, 92829, 184203, 87444, 215364, 214037, 236894, 306165, 340907, 267538, 184166,
    81377, 93669, 131398, 183285, 31937, 200943, 226894, 290908, 15322, 32343, 115215, 134270,
    251807, 87525, 271325, 258785, 3801, 216038, 138877, 53163, 121691, 184266, 66956, 43556,
    211907, 13680, 232918, 111332, 147666, 293907, 67088, 13730, 77600, 13834, 33801, 67255,
    172845, 256368, 122789, 249147, 106744, 68820, 118417, 91136, 220371, 43017, 132198, 53014,
    121891, 99064, 77906, 324881, 77147, 293647, 244771, 71024, 217119, 274587, 130611, 217163,
    354382, 280338, 327776, 29528, 268478, 354397, 145632, 7193, 211266, 259635, 261105, 17972,
    71974, 332384, 358025, 124164, 168177, 187177, 313507, 128912, 7821, 187351, 72541, 296107,
    292668, 62043, 274232, 300310, 269604, 282741, 74330, 234626, 318098, 85090, 272158, 235412,
    151456, 314403, 109100, 181141, 225662, 75093, 338587, 308600, 33452, 62853, 335172, 343958]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [9076, 40775, 40274, 219394, 30941, 9126, 9227, 75703, 120106, 33571, 144821, 242845, 75512,
    80245, 172730, 54567, 203530, 23286, 64405, 232005, 242955, 64081, 63387, 10552, 129558,
    75826, 10043, 37955, 219662, 64108, 155181, 55390, 82266, 56304, 297629, 209259, 166235,
    34854, 23922, 55427, 247008, 64460, 154006, 181413, 232768, 234903, 131915, 101550, 121430,
    101595, 11366, 77428, 14535, 113883, 118275, 3015, 131219, 29273, 203811, 166481, 106707,
    77762, 24933, 128622, 128629, 67526, 219909, 336914, 354863, 268232, 45678, 140536, 72173,
    314096, 49371, 181232, 185047, 278469]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22266, 43, 40274, 261377, 75703, 30941, 75473, 98431, 75807, 271056, 63103, 144821, 9126,
    80245, 75512, 279288, 232005, 54567, 127094, 22737, 88731, 225772, 111148, 23286, 297629,
    38330, 34227, 170497, 10043, 219662, 232768, 131915, 101550, 173462, 243156, 105979, 112560,
    171422, 99805, 283058, 336914, 354863, 71927, 240920, 314096, 347480, 188029, 328221]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22266, 9076, 40821, 63103, 75703, 9126, 102364, 144821, 55133, 9141, 242845, 199, 100702, 9227,
    88731, 83209, 64405, 247105, 232005, 22875, 23286, 119065, 225772, 48363, 10552, 112243,
    51306, 75826, 82365, 23922, 10043, 27997, 155181, 55390, 247321, 38330, 33742, 3217, 64689,
    37955, 219662, 219612, 111599, 154006, 23769, 209161, 234903, 155754, 308634, 121430, 77428,
    32409, 175746, 42575, 153347, 114659, 290674, 131219, 68376, 99807, 165111, 219909, 336914,
    354863, 182332, 140372, 72173, 314096, 231645, 49371, 181232, 185047]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22266, 40821, 63103, 30941, 98431, 119812, 127094, 271056, 27575, 54567, 55133, 100703, 173124,
    232004, 242955, 279288, 247105, 91511, 88731, 111148, 54988, 33742, 22875, 56006, 82365,
    23922, 119065, 101550, 171264, 136228, 136894, 38330, 3217, 37895, 170497, 1196, 76839, 27997,
    30081, 164533, 234903, 131915, 272911, 101580, 1999, 76732, 57066, 77428, 105979, 40509,
    68557, 153347, 166481, 106707, 77758, 171689, 99807, 140116, 348722, 140372, 146226, 354907,
    314096, 188029, 181232, 185047]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22266, 9076, 63134, 49464, 33527, 40821, 170064, 102364, 100625, 224042, 257563, 33544, 89211,
    40878, 104122, 100702, 91408, 153149, 50211, 100720, 31125, 53923, 708, 129861, 75743, 91468,
    9499, 38400, 83209, 144821, 219445, 86273, 113821, 279725, 50766, 203530, 86769, 127205,
    37880, 152985, 232491, 336, 63220, 85881, 63368, 9530, 55133, 246972, 129889, 146779, 23922,
    111599, 225999, 119952, 27945, 22612, 314629, 80519, 191586, 88731, 64405, 55537, 164533,
    164302, 1645, 129558, 248694, 23573, 112018, 51656, 48363, 120625, 55932, 171022, 164713,
    10227, 23614, 76260, 22978, 30452, 80403, 10552, 80780, 27856, 23736, 247321, 155754, 111169,
    214037, 112243, 51306, 28132, 28038, 10271, 219704, 89540, 114171, 89411, 37955, 164649,
    206938, 41338, 134204, 234903, 173752, 308634, 121430, 172893, 56578, 65507, 220122, 112386,
    240354, 173513, 323251, 51278, 260869, 241221, 81377, 293618, 32409, 283111, 42660, 176650,
    92455, 28367, 3217, 1678, 136214, 77199, 55964, 104964, 64689, 215139, 76323, 100914, 76353,
    1157, 63798, 83768, 28927, 196218, 120772, 101030, 173462, 153744, 302067, 56618, 175707,
    77428, 87444, 262681, 51890, 202518, 24074, 36014, 114384, 57993, 105979, 80707, 112567,
    77009, 147849, 67668, 131398, 58093, 293875, 101674, 31937, 58451, 68605, 3865, 260898, 41835,
    135270, 43556, 224982, 58540, 14753, 303762, 119768, 201725, 147676, 13730, 211384, 33801,
    211392, 247642, 195400, 231218, 192379, 92470, 90410, 82697, 94110, 159280, 34047, 165938,
    136779, 176738, 115604, 77906, 219909, 26271, 353064, 340940, 360770, 341514, 95115, 293321,
    364130, 295585, 17734, 132812, 7205, 355550, 17972, 124181, 328944, 196457, 72453, 344621,
    60206, 180192, 255233, 306962, 353619, 260310, 188103, 344951, 151519, 358073, 231645, 308503,
    322694, 339062, 357792, 180980, 109090, 344775, 355280, 62853, 356135, 129318]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [29814, 219394, 27502, 75396, 75520, 248687, 232502, 75703, 65, 50800, 575, 75510, 54811, 83107,
    214809, 232005, 252291, 214837, 377, 104518, 56168, 104544, 247044, 302513, 55390, 82266,
    252808, 137464, 122060, 63387, 31097, 10122, 81050, 1498, 31594, 54010, 155311, 213710,
    164624, 307385, 235704, 32271, 85634, 152076, 163597, 226894, 78555, 94015, 68820, 273635,
    81992, 321412, 21886, 30908, 33452, 335172]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [27502, 75396, 248687, 48158, 9141, 119812, 214809, 232502, 75703, 69, 54811, 109572, 170251,
    109545, 40912, 31111, 83107, 50890, 225017, 232005, 100238, 104546, 213710, 120526, 199,
    37611, 164734, 247044, 35391, 29994, 55390, 82266, 252808, 43678, 119918, 63387, 31095, 22875,
    104518, 34854, 10174, 64492, 23878, 307385, 136696, 197471, 340907, 156175, 155936, 3801,
    53163, 42575, 153347, 207288, 290947, 263422, 68820, 362628, 302892, 74124, 314403, 339079,
    33452, 335172]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [75520, 230808, 75816, 119812, 63162, 88421, 65, 249184, 232502, 75991, 575, 9244, 50800,
    169987, 83107, 31111, 9636, 111103, 55658, 75510, 119897, 131644, 265238, 252291, 10817,
    88441, 232005, 246912, 22664, 100238, 213710, 199, 22732, 203551, 52538, 22875, 10122, 104544,
    31594, 76507, 35391, 89088, 232571, 206324, 55390, 82266, 170582, 252808, 235704, 214837,
    63387, 31097, 104518, 55918, 56004, 1498, 64741, 243096, 307385, 243412, 57057, 185949,
    241282, 163597, 13476, 90235, 223697, 159602, 78555, 144550, 94015, 198117, 48929, 344933,
    273635, 152405, 239644, 30908]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [75520, 230808, 75816, 9141, 40804, 119812, 69, 249184, 75991, 9244, 575, 55289, 9636, 31111,
    89247, 111103, 10817, 170251, 119897, 252291, 225017, 88441, 222350, 75510, 22732, 100238,
    83404, 120526, 134117, 10122, 35391, 89088, 55390, 82266, 63386, 31097, 83743, 34268, 37611,
    28423, 56004, 247044, 1498, 64741, 41137, 170582, 307385, 57057, 136228, 48554, 121549,
    185949, 24528, 90235, 258831, 171436, 290663, 94015, 43678, 68820, 114933, 48929, 344933,
    6793, 323136, 289716, 239644, 180778, 307229, 33452]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22266, 63103, 63134, 9141, 69, 40821, 102364, 48158, 54369, 257563, 40878, 100703, 104122,
    119812, 170268, 119918, 31127, 100720, 9397, 75855, 203530, 34749, 200185, 50766, 9311,
    134117, 109545, 336, 28021, 654, 111103, 246972, 63220, 55133, 50890, 37882, 164382, 38330,
    89247, 111599, 170251, 146779, 38376, 27997, 164533, 41379, 104546, 23922, 120526, 33742,
    88731, 82346, 56006, 10227, 247044, 120625, 37611, 23878, 82365, 23614, 64513, 225017, 247105,
    155754, 222303, 224969, 80403, 112243, 222030, 83743, 10271, 64492, 64637, 63988, 219642,
    25132, 222350, 234903, 171264, 136228, 111169, 48363, 3217, 77199, 27856, 89337, 89542, 76353,
    56061, 307385, 221592, 76732, 109940, 56618, 39335, 165517, 24528, 325561, 14221, 306165,
    118163, 101689, 105278, 41835, 153347, 53224, 195400, 15489, 106689, 4287, 67504, 91164, 1109,
    1373, 98526, 76138, 285100, 209161, 56781, 131744, 87234, 184207, 236894, 197471, 105911,
    57974, 305016, 340907, 130071, 222378, 240838, 40509, 131398, 31928, 293875, 98866, 106034,
    57293, 13319, 32315, 155936, 68557, 262585, 32409, 67913, 48587, 159583, 68107, 290674,
    290947, 258870, 201724, 86433, 13730, 36430, 78605, 81485, 171557, 118936, 82680, 33805,
    211691, 67255, 93299, 211392, 122705, 105692, 171689, 12856, 122789, 106744, 68820, 92470,
    189962, 43712, 137008, 53513, 32576, 106794, 198106, 78772, 67446, 159280, 173658, 77809,
    132198, 99807, 350752, 165938, 48929, 136779, 131881, 219909, 272970, 353064, 360770, 289379,
    79290, 271489, 274587, 295585, 259516, 7205, 17972, 332384, 358025, 45720, 124164, 314096,
    134020, 62043, 187942, 180206, 353619, 260310, 333196, 20479, 136515, 223479, 21097, 354237,
    88197, 202080, 286639, 231645, 324158, 338004, 310735, 180951, 180980, 307229, 109100, 98049,
    240070, 246762, 312616, 355280, 33452, 62853, 185047, 200067, 75290]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [75396, 9076, 52716, 170064, 248687, 98406, 100625, 91408, 83107, 54811, 219445, 144821, 50211,
    226050, 129861, 214809, 232502, 708, 22612, 100238, 76260, 37837, 75743, 109572, 38291, 9530,
    86273, 224042, 10552, 213710, 64405, 23736, 154006, 308634, 30452, 31111, 27945, 164302,
    164734, 314629, 29994, 55390, 247321, 105052, 35953, 214037, 92455, 1645, 91010, 80780, 10174,
    38498, 56073, 155181, 85555, 86694, 38794, 236195, 83768, 100381, 121430, 165502, 78235,
    92829, 77428, 87444, 85627, 267538, 81377, 267463, 112567, 31937, 3801, 135270, 43556, 263422,
    131219, 13834, 249147, 94110, 115604, 77906, 95115, 362628, 259635, 261105, 272158, 314403,
    339062, 339079, 240004, 85211, 225662, 202116, 335172]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [75396, 29814, 170064, 248687, 98406, 52716, 54567, 127094, 54810, 100625, 173124, 50215, 98431,
    232004, 91511, 37837, 109572, 708, 226050, 50259, 28771, 28093, 38291, 164734, 38605, 76260,
    214809, 75743, 23736, 48682, 1645, 111148, 76839, 56073, 85555, 29994, 38794, 209238, 272911,
    30452, 87444, 136894, 55784, 10174, 170376, 240204, 86694, 30217, 236195, 100381, 131915,
    267538, 163567, 43824, 3801, 258831, 106263, 209142, 135270, 82663, 77653, 13834, 77758,
    249147, 110336, 105856, 67526, 217119, 35099, 337005, 146226, 214725, 150201, 187351, 72541,
    314403, 355835, 225662, 202116, 335172]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [230808, 9076, 30941, 9244, 232491, 54810, 100625, 37837, 50211, 169985, 91408, 75991, 82210,
    55289, 219445, 129861, 708, 86277, 91468, 152985, 100238, 249184, 119897, 75743, 9530, 28771,
    136894, 63368, 9499, 34797, 127205, 10552, 314629, 41167, 30452, 22396, 75510, 63386, 27945,
    164302, 55981, 34268, 114171, 83404, 64405, 23736, 22978, 114411, 112386, 92455, 51656,
    104964, 80780, 76323, 103461, 76260, 56073, 196218, 281771, 308634, 30438, 121430, 48554,
    185340, 87444, 51890, 226812, 112567, 58093, 31937, 90235, 258831, 260898, 209142, 101339,
    171436, 106451, 135314, 78753, 13997, 94110, 164090, 95115, 364130, 70975, 71024, 337005,
    6738, 355550, 146226, 150201, 95923, 46270, 85211]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [29814, 248687, 98406, 169985, 30941, 54810, 37837, 91408, 232491, 129861, 50215, 98431, 86277,
    226050, 75991, 152985, 109572, 100238, 50259, 28771, 28093, 22396, 63368, 34797, 38605,
    314629, 88434, 136894, 64245, 127368, 127613, 63386, 164302, 667, 50947, 1451, 164734, 111148,
    83404, 120940, 86079, 114411, 78235, 77758, 75510, 55981, 34268, 55784, 80425, 86836, 170376,
    240204, 38794, 196218, 121283, 131915, 272911, 185340, 112567, 114474, 152077, 258831, 106263,
    209142, 78544, 273015, 87629, 266737, 77653, 111349, 216099, 189174, 200965, 114942, 35040,
    78753, 110336, 94110, 210134, 70975, 244771, 35099, 337005, 6738, 193533, 155428, 268460,
    146226, 259635, 150201, 187179, 355754, 246137, 358893, 97557, 151213, 272158, 151519, 355835,
    316328, 274445, 354762, 229946]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22266, 27467, 63103, 29814, 261377, 102339, 75512, 40836, 85303, 98431, 246919, 119927, 136894,
    50215, 63193, 52716, 232004, 145402, 9311, 100703, 258488, 63214, 54567, 164313, 22714, 27929,
    169973, 98406, 22912, 91511, 75634, 75662, 55014, 304, 48277, 33742, 88731, 30005, 30018,
    173124, 131586, 34808, 31202, 256858, 49543, 90945, 197568, 654, 85843, 183246, 83229, 314612,
    9571, 318935, 226050, 23035, 55133, 252656, 28367, 51321, 38498, 10447, 203220, 31303, 191292,
    222264, 185138, 184882, 41101, 41389, 82346, 56006, 241174, 89708, 91063, 85540, 213710,
    232142, 134206, 219538, 155528, 256879, 240887, 1255, 160543, 10078, 263228, 221459, 263187,
    53952, 237907, 31483, 118012, 31796, 10448, 164734, 104546, 191343, 38537, 240204, 222030,
    89337, 55784, 28411, 50972, 10344, 56034, 10227, 226035, 64621, 76785, 55856, 188703, 23441,
    234868, 91770, 56061, 109733, 111148, 76839, 1373, 88941, 219642, 89397, 276265, 184638,
    77992, 226190, 252987, 215453, 303394, 120940, 121283, 272911, 121362, 163473, 56399, 38605,
    77215, 81079, 80620, 144473, 219730, 137949, 77233, 65117, 206346, 155225, 42026, 25106,
    311033, 184157, 154242, 315111, 147046, 28834, 260796, 247301, 65726, 66504, 285100, 90005,
    30217, 165301, 191630, 128050, 147259, 252708, 2025, 120682, 241673, 257599, 202560, 290833,
    226375, 235756, 92207, 197855, 235047, 220086, 232168, 130322, 163567, 122060, 189026, 240838,
    138476, 31928, 210165, 189090, 13374, 171322, 36376, 258685, 258785, 279773, 258831, 110202,
    166367, 77653, 242050, 114848, 92434, 122705, 221622, 320263, 110300, 114942, 226294, 176444,
    89452, 28787, 165158, 89937, 89729, 184657, 93587, 102804, 77287, 98831, 166700, 38794,
    183258, 131797, 166712, 103832, 146969, 2496, 82407, 314741, 51244, 279748, 152916, 243484,
    170728, 258896, 56618, 285194, 11942, 39333, 173256, 242328, 306165, 200344, 147816, 25480,
    185628, 181709, 247502, 93669, 57235, 39389, 241308, 247546, 128242, 145006, 290862, 147867,
    122179, 119193, 93874, 159550, 175790, 159566, 114598, 147646, 48587, 4642, 148118, 237971,
    159583, 263406, 28605, 53482, 133761, 207288, 343890, 232914, 87581, 226511, 265416, 78544,
    138319, 177421, 33805, 67255, 203448, 29287, 290982, 238240, 226947, 190169, 165877, 12856,
    115493, 263498, 189966, 43712, 272943, 87672, 159617, 15012, 206413, 110336, 303868, 122828,
    58606, 201422, 185416, 198131, 347643, 52631, 118466, 91164, 25052, 247234, 190079, 35884,
    82542, 81100, 82550, 266060, 102822, 90077, 51426, 265386, 155918, 51871, 166221, 76732,
    136228, 247448, 38984, 11879, 192122, 109940, 184207, 251750, 311901, 54518, 203732, 118163,
    112556, 122039, 252365, 110018, 189085, 112609, 32315, 163529, 191939, 25655, 58465, 177547,
    93946, 166856, 260941, 263387, 53169, 175804, 43571, 122403, 290661, 4680, 29188, 257926,
    159265, 128536, 115358, 66252, 53224, 152250, 93284, 192062, 12839, 172901, 122789, 35033,
    106746, 198081, 101829, 78772, 263018, 203465, 145587, 173675, 32605, 324881, 35901, 195283,
    164211, 147182, 87052, 197413, 336793, 129985, 129614, 48545, 243507, 86400, 190226, 37996,
    105025, 87234, 57165, 25347, 43256, 305014, 257624, 109960, 78481, 211907, 25746, 262718,
    300624, 173996, 251839, 77758, 172912, 262277, 77792, 155992, 210134, 216142, 113030, 84041,
    219909, 272970, 253444, 68983, 327522, 238364, 156768, 357529, 69121, 139087, 258975, 295212,
    26025, 184959, 110405, 257668, 340448, 338119, 311958, 207827, 312052, 320689, 297862, 318919]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [44079, 285596, 257121, 358120, 244257, 49765, 300708, 259104, 314908, 329245, 53566, 224496,
    263681, 116270, 207858, 90605, 221906, 90617, 357737, 148796, 139577, 280028, 309784, 203291,
    44271, 297919, 5319, 291215, 174115, 330369, 343923, 178208, 162008, 183998, 178225, 70239,
    203483, 149085, 330982, 202826, 331446, 356350, 193149, 275439, 174285, 333914, 167579,
    227803, 167636, 16862, 16888, 225271, 328607, 301715, 336245, 313426, 149347, 295420, 220587,
    178504, 154721, 5712, 345984, 160863, 99847, 214634, 163822, 335629, 309870, 311840, 117032,
    319224, 94926, 149576, 123390, 283180, 345042, 361655, 285727, 264112, 182276, 149594, 233516,
    129777, 235263, 103173, 327737, 274587, 348391, 336983, 275194, 359250, 330599, 231063, 6481,
    228221, 220674, 193469, 149766, 323298, 284910, 334840, 17700, 59897, 307944, 299836, 95558,
    341940, 309131, 220741, 214604, 157637, 280389, 144624, 140372, 315569, 364308, 211266,
    343208, 167965, 324326, 196432, 146226, 71974, 344547, 182447, 131483, 95616, 351513, 288026,
    140607, 337155, 286821, 124274, 145661, 72314, 179104, 245142, 46026, 7477, 79383, 237669,
    79399, 313480, 124359, 314096, 132961, 357459, 79425, 292023, 81863, 187337, 46246, 217838,
    206866, 7821, 268743, 72541, 338257, 18464, 136338, 264324, 351396, 319583, 350208, 183452,
    60489, 18771, 141055, 228874, 289910, 323873, 308796, 288283, 168631, 179692, 61428, 321072,
    158460, 46558, 150685, 213044, 158552, 351195, 277351, 357573, 343444, 172280, 46717, 363576,
    351230, 26797, 168857, 19479, 168891, 46884, 280904, 357587, 245754, 229062, 150820, 315874,
    223172, 294553, 294567, 302323, 292395, 274135, 264600, 125614, 73369, 172357, 309509, 322618,
    325669, 174896, 133080, 340598, 141583, 296023, 319696, 280950, 187709, 248387, 349045,
    292493, 158730, 277477, 322633, 239587, 20046, 187771, 218384, 297101, 61547, 281019, 335962,
    357612, 237507, 294585, 8934, 297107, 141807, 158807, 194465, 347365, 292652, 274859, 326477,
    351988, 341585, 180312, 234411, 292721, 117211, 108051, 321597, 214574, 231008, 62527, 272158,
    194690, 133273, 359404, 296290, 88191, 213454, 286639, 210993, 208931, 355864, 319867, 21752,
    109100, 225978, 194997, 176221, 88261, 109136, 360868, 88272, 191242, 246762, 175230, 47887,
    196171, 345461, 98073]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [88362, 43, 235618, 22329, 30941, 75396, 50681, 40821, 219433, 248687, 83134, 69, 109545,
    235659, 127060, 130261, 206990, 89267, 271056, 75568, 100783, 88665, 224838, 9213, 75622,
    9397, 37837, 109572, 336, 214703, 271, 63220, 158868, 164328, 214809, 38295, 54988, 232502,
    27706, 80264, 400, 127295, 127094, 49588, 76198, 83369, 34758, 34227, 85353, 49511, 37616,
    184878, 31818, 250930, 75680, 80335, 34902, 279016, 173101, 109662, 704, 23906, 1196, 120289,
    153998, 252652, 38376, 55589, 120597, 10174, 89542, 37937, 104539, 12171, 131915, 83665,
    104924, 51284, 80740, 28751, 64165, 170376, 279288, 114190, 203317, 118922, 237284, 262261,
    56781, 137429, 120653, 1999, 92829, 56639, 132380, 40509, 183285, 185981, 34915, 86345, 31937,
    226894, 43832, 271325, 207457, 177388, 173567, 106499, 119781, 4748, 1109, 224969, 86334,
    1385, 1597, 30159, 23240, 23352, 37611, 221782, 111572, 64492, 134152, 55985, 81050, 54582,
    159402, 138364, 156079, 159095, 336804, 312658, 78058, 100381, 137347, 82597, 131824, 297629,
    127645, 131744, 143188, 262213, 261875, 24476, 57066, 64957, 35785, 203333, 57127, 171282,
    43223, 87444, 340149, 53379, 127522, 37381, 340907, 267538, 36227, 267656, 197994, 67650,
    147842, 57272, 316781, 144530, 85679, 203347, 152197, 181802, 52859, 13680, 111332, 293907,
    29372, 236342, 283058, 147755, 138345, 309186, 313816, 244311, 313884, 5338, 182052, 359648,
    149002, 339404, 333450, 294200, 35099, 238816, 348722, 217163, 268415, 262176, 360996, 312759,
    225334, 350620, 354397, 358813, 305429, 301071, 299933, 240920, 212664, 17972, 228419, 358025,
    212813, 187351, 351734, 136501, 288700, 85090, 328221, 316702]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [37173, 106, 219445, 63523, 29847, 31125, 127017, 54811, 83107, 235645, 91502, 31111, 240177,
    23557, 55687, 76260, 114295, 243156, 305287, 128278, 105235, 82333, 1645, 1651, 49663, 243008,
    23286, 82379, 23965, 104608, 173462, 90169, 57286, 101689, 3801, 15482, 2978, 137877, 353932,
    151148]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [37173, 22282, 80344, 54796, 106, 100624, 29847, 119897, 9807, 54810, 235645, 98535, 243156,
    82333, 243008, 221484, 240177, 64769, 104608, 173462, 30438, 65512, 112379, 109882, 161296,
    131398, 238296, 294979, 68557, 295114, 3801, 159248, 14802, 238471, 306413, 169395, 311398,
    239957, 272187]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [37173, 80344, 54796, 630, 240163, 127017, 119897, 31125, 54811, 91502, 38330, 127347, 98535,
    55687, 131398, 37263, 1651, 155288, 49663, 63988, 82365, 64769, 30438, 121997, 256302, 101689,
    68557, 295114, 3801, 84240, 41835, 151148, 169395, 272187]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [37173, 80344, 54796, 29847, 235645, 127017, 54810, 119897, 9807, 91502, 55675, 38330, 98535,
    111922, 86924, 37263, 3217, 49663, 243008, 23397, 64769, 30438, 130360, 65512, 109882, 89671,
    161296, 164052, 101689, 68557, 57410, 173548, 14802, 137877, 238471, 115868, 169395, 239957]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [37173, 88362, 41, 22329, 30941, 9164, 158862, 80344, 54796, 83134, 29847, 54810, 9126, 235645,
    37837, 136633, 206990, 119877, 214703, 100624, 63139, 109545, 50762, 186, 75622, 83188,
    100783, 271, 302055, 232082, 9807, 235659, 102383, 69, 214809, 127094, 49584, 336, 34758,
    109572, 75680, 127295, 38291, 34749, 34797, 111986, 86701, 49511, 34227, 37263, 86936, 99603,
    250930, 111922, 86924, 55985, 160527, 1558, 1579, 3217, 120597, 1597, 243008, 98535, 64177,
    55675, 221484, 23397, 240177, 156079, 65244, 262261, 89671, 131712, 76767, 226144, 80740,
    321713, 154154, 63945, 37895, 10174, 221782, 63920, 54059, 170376, 81056, 54582, 64769, 90975,
    203317, 159406, 266940, 104608, 332940, 30463, 57066, 121950, 130360, 65512, 185571, 35785,
    202587, 203333, 92829, 263251, 171282, 340149, 240355, 243168, 109882, 37381, 112525, 112560,
    36227, 132380, 197994, 161296, 164052, 86345, 185993, 294989, 68557, 43832, 57410, 57438,
    12668, 85679, 262702, 114652, 159248, 52859, 173548, 91133, 14802, 137877, 300240, 251165,
    67446, 207625, 238471, 345751, 115868, 212175, 244311, 313884, 244577, 174336, 79110, 97475,
    319105, 133245, 169395, 117369, 117405, 239957, 316702]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [235618, 22282, 75396, 106, 82087, 31818, 232504, 83369, 243156, 40509, 80264, 38376, 1385,
    248896, 137585, 138364, 173462, 24476, 64957, 57127, 56639, 144713, 188725, 226894, 57298,
    266824, 231820, 181802, 146022, 13680, 353007, 70100, 5338]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [82018, 52744, 106, 22282, 127322, 34836, 31246, 98601, 117824, 109662, 23554, 232504, 85360,
    1385, 76214, 248896, 131123, 76116, 56178, 83369, 137584, 163151, 15205, 144713, 203764,
    66074, 266824, 231820, 146022, 213809, 77068, 70100, 16565, 214502, 32780, 162917, 175087]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [235618, 52744, 127017, 119897, 31818, 127322, 80264, 64165, 82365, 83369, 109662, 23554, 40509,
    38330, 38376, 1385, 138364, 56639, 144713, 203764, 66074, 13268, 101689, 173567, 182052,
    175087]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [82018, 52744, 109531, 75999, 242816, 53943, 127322, 48318, 83369, 111592, 247070, 117824,
    109662, 23554, 85360, 76214, 248896, 131123, 76116, 10621, 163151, 15205, 144713, 42649,
    213809, 12917, 70100, 16565, 214502, 32780, 175087, 278333]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [88362, 30941, 54796, 54810, 127017, 40821, 158848, 80344, 69, 134117, 119812, 130261, 164326,
    63220, 37837, 109545, 214703, 50762, 100720, 119918, 75622, 9397, 127056, 203524, 169985,
    83147, 85353, 109572, 91502, 75991, 34749, 127094, 54988, 38330, 336, 89247, 153116, 75680,
    111520, 88665, 49588, 206990, 164382, 38376, 76198, 229977, 240163, 102381, 667, 80262, 30078,
    279016, 119897, 64492, 55687, 91718, 111986, 38611, 111922, 31818, 76275, 109662, 1579,
    176349, 120289, 27997, 64126, 120340, 250934, 120526, 170251, 76767, 51284, 120597, 37616,
    34902, 184878, 28771, 51676, 3217, 64637, 247044, 170376, 83619, 237284, 247105, 81216, 1109,
    224969, 104924, 86334, 98606, 23878, 98535, 102529, 82365, 83431, 247263, 138364, 118916,
    51214, 207071, 156079, 332940, 222350, 127619, 271224, 216099, 68820, 105801, 40407, 1558,
    221782, 89542, 80425, 55880, 76138, 64769, 30347, 65136, 65680, 80889, 215628, 328360, 225861,
    56781, 137347, 120653, 131915, 131744, 262213, 171282, 205671, 258571, 89671, 101622, 40509,
    176542, 101689, 68557, 93188, 161704, 54126, 106263, 221489, 138812, 78725, 303337, 120252,
    1551, 37895, 171000, 98590, 37611, 1418, 49663, 219630, 90975, 102428, 307445, 294853, 1787,
    290932, 312658, 127720, 130422, 207205, 185508, 207132, 147322, 200198, 64957, 24518, 43223,
    243168, 24528, 197753, 121997, 323252, 340907, 105979, 222319, 138102, 58144, 316781, 276398,
    230087, 41835, 166870, 118082, 14701, 122382, 68642, 211898, 68107, 173548, 173567, 66208,
    293907, 24137, 171550, 42845, 171557, 156635, 341682, 211392, 284888, 42975, 189174, 106689,
    115469, 112941, 171689, 190353, 333550, 93398, 13997, 39657, 29372, 106794, 198106, 176706,
    67446, 41992, 84027, 77809, 99807, 53014, 130140, 121891, 350752, 293304, 67504, 276465,
    275872, 139119, 344018, 307601, 341034, 274900, 313816, 345813, 204147, 87833, 276638, 332667,
    244340, 52870, 313884, 333895, 110700, 167616, 341134, 329034, 204340, 79110, 291464, 315451,
    317587, 278546, 186802, 340941, 178713, 338701, 340524, 251264, 70975, 357481, 357376, 35099,
    204574, 6738, 268415, 262176, 360996, 146517, 318686, 232240, 304339, 17972, 228419, 358025,
    168177, 228561, 150201, 327345, 18200, 295704, 237468, 134020, 179191, 245304, 326776, 140820,
    212813, 97475, 208718, 73988, 97557, 188041, 113451, 333658, 210574, 88216, 355835, 361700,
    143973, 173046, 142746, 255992, 113579, 312616, 169803]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [38260, 50681, 75396, 22465, 248687, 9141, 54369, 214809, 144839, 88401, 40912, 170184, 75568,
    28021, 127295, 38291, 23922, 80566, 27482, 158868, 34758, 31127, 127186, 170497, 279288,
    234903, 92763, 155550, 49511, 400, 34227, 708, 111572, 63988, 252589, 78058, 1999, 31937,
    48363, 10174, 155288, 50947, 134152, 127368, 100381, 131824, 171264, 57066, 203333, 127522,
    281784, 132380, 256302, 43824, 152197, 13834, 42981, 236342, 147755, 138345, 225334, 240920,
    327334, 272569, 187351, 351734, 151148, 189796, 353623, 314403, 255724, 181141, 240068,
    202116, 312626]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 22329, 50681, 248687, 9164, 54383, 9386, 214951, 235659, 119877, 214809, 83188, 75568,
    232082, 184812, 235645, 127295, 127322, 38291, 127186, 23707, 23397, 279292, 158868, 111572,
    55841, 23554, 1901, 34758, 37263, 63945, 10174, 243008, 170497, 55675, 99603, 226097, 203317,
    266940, 87029, 171183, 56639, 31937, 4748, 400, 34227, 85360, 11047, 1385, 80740, 54059,
    81050, 54582, 159406, 137968, 224073, 78058, 251707, 131824, 163321, 57066, 203333, 57127,
    127522, 283076, 293618, 256302, 203764, 183285, 43832, 57410, 52859, 130122, 111332, 191732,
    66391, 300240, 251165, 77913, 147755, 138345, 115868, 212175, 244311, 16307, 249718, 328823,
    244577, 174336, 184019, 140116, 333450, 212458, 294200, 238816, 268462, 299933, 240924,
    146265, 187351, 351734]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38260, 50681, 127052, 22465, 9141, 40878, 102364, 91408, 54369, 120048, 232491, 75568, 100238,
    127295, 34797, 23705, 80566, 23922, 164533, 1891, 27482, 158868, 1385, 63945, 234903, 31127,
    400, 22603, 86277, 111572, 64417, 78058, 92763, 155550, 63386, 54639, 48363, 1651, 51691,
    1678, 50947, 134152, 76116, 76368, 127368, 196218, 171183, 155754, 78119, 104838, 57127,
    185340, 165517, 92309, 57410, 32409, 129539, 156386, 122729, 51632, 92470, 67526, 212458,
    193533, 268460, 225334, 168065, 272569, 358893, 151148, 88197, 102112, 255724, 316328, 98049,
    322804]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [9141, 9164, 127052, 131339, 119877, 40912, 75449, 48318, 54369, 91408, 27482, 37298, 242816,
    235645, 22495, 80566, 279292, 31127, 22603, 34797, 55841, 226097, 84083, 249184, 127186,
    86277, 11047, 63945, 55605, 23705, 23922, 127114, 48363, 80403, 82326, 51063, 170497, 23554,
    224073, 51379, 197720, 234903, 37263, 55026, 159316, 1678, 50947, 55675, 164737, 23397,
    118903, 64300, 234887, 263238, 86924, 266940, 309675, 92698, 163321, 31937, 57410, 32409,
    106671, 27748, 85360, 131712, 100801, 80740, 51691, 55981, 159009, 10271, 243063, 134154,
    55985, 30166, 76116, 76368, 117886, 11082, 99603, 127368, 131781, 87112, 236809, 159406,
    251707, 171183, 155754, 65387, 57066, 57083, 28254, 203333, 165517, 156122, 106028, 92309,
    3877, 209140, 58964, 42612, 57492, 134292, 177647, 297717, 42856, 156386, 106578, 325576,
    111620, 50017, 252379, 123290, 78753, 300240, 68458, 85993, 25020, 127962, 15142, 4308, 77913,
    84463, 259092, 16307, 249718, 345960, 49121, 32780, 244577, 160136, 320209, 178725, 212458,
    268460, 72233, 327334, 228633, 187351, 358893, 278333, 302042, 286664, 47792, 181085, 188425,
    310490]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [30941, 52911, 52512, 22316, 22329, 54796, 54810, 127017, 9164, 158848, 80344, 129949, 40885,
    128, 54383, 50762, 40912, 37829, 119812, 63139, 119877, 100720, 232082, 127060, 127003,
    119897, 9386, 235645, 75999, 203524, 127322, 100624, 30965, 169985, 127186, 83147, 54988,
    53970, 9931, 38330, 85360, 37263, 22755, 184812, 127154, 127094, 22495, 200155, 34227, 34749,
    34758, 38374, 53943, 127295, 102381, 49511, 667, 63728, 234887, 145700, 34329, 49584, 34797,
    85353, 48318, 11047, 82326, 111986, 99603, 120340, 300114, 242816, 55985, 170497, 248711,
    184878, 131781, 55579, 263238, 34311, 111922, 86924, 23554, 86334, 1579, 247070, 64637,
    243008, 55675, 86936, 76275, 91718, 252618, 109662, 120518, 176324, 159009, 131123, 98535,
    55841, 23397, 87112, 159316, 80740, 63885, 3217, 77937, 1678, 63945, 51117, 98590, 55605,
    80425, 85889, 170376, 23707, 81056, 64300, 309308, 49616, 258537, 30347, 34933, 51379, 247263,
    257345, 215628, 137357, 252688, 92208, 40509, 12668, 101746, 106263, 131712, 76767, 76551,
    1558, 321713, 49895, 37611, 127986, 10474, 76432, 76116, 76368, 30061, 164737, 76138, 219583,
    159406, 137968, 224073, 156079, 332940, 65244, 262261, 144876, 102614, 250302, 234905, 1901,
    163321, 251726, 272840, 38639, 40366, 49926, 326463, 251728, 252325, 57066, 203333, 211057,
    89671, 135021, 144713, 132380, 101622, 106028, 13268, 164052, 101691, 12649, 58144, 85679,
    3925, 156270, 211898, 201700, 148144, 222491, 130122, 207519, 52077, 166478, 42845, 156386,
    325576, 272492, 271224, 42975, 120252, 100801, 77199, 63760, 83743, 37895, 1418, 76214,
    241185, 219630, 56675, 237113, 55878, 23684, 64769, 89608, 90975, 275335, 2281, 3348, 225861,
    56781, 87029, 251707, 171183, 131841, 65387, 170676, 287118, 155197, 85944, 65948, 267435,
    34554, 121086, 43187, 30438, 121950, 185553, 65512, 35785, 84156, 340149, 201638, 258571,
    24528, 281784, 162760, 12533, 13148, 156122, 203875, 293618, 101263, 58067, 222319, 147842,
    252888, 138102, 185650, 43832, 57410, 90212, 105466, 159511, 42612, 68642, 68107, 88573,
    111332, 293907, 191732, 266116, 144572, 4748, 278594, 266742, 177647, 171557, 221497, 106578,
    222049, 270313, 67293, 284888, 134681, 35014, 287358, 25833, 106671, 93361, 50017, 106689,
    171689, 252379, 285245, 93398, 300240, 106794, 25942, 29394, 41992, 12917, 57598, 58639,
    43028, 25020, 293304, 283058, 58675, 78813, 161119, 251858, 110356, 139119, 338107, 274900,
    244311, 313406, 244340, 16307, 35072, 175928, 116564, 249718, 257468, 233423, 116693, 333844,
    273274, 149100, 341739, 32780, 244577, 174336, 161445, 70848, 160136, 140004, 291565, 320217,
    178725, 251264, 70975, 184019, 357481, 357377, 212458, 313954, 35099, 206231, 238816, 206802,
    335698, 6738, 360669, 262176, 304339, 354411, 358025, 362226, 84827, 204731, 150201, 327334,
    298620, 241445, 158441, 316934, 242530, 239337, 305585, 320227, 349707, 329607, 213115,
    125547, 169142, 49275, 158790, 354653, 97475, 108083, 169395, 117369, 278333, 119674, 239957,
    333658, 277800, 286664, 47792, 142746, 188396, 40721]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [37173, 88362, 41, 109545, 214703, 214809, 29843, 206990, 9807, 69, 100783, 91502, 109572,
    38291, 160527, 75622, 336, 83188, 250930, 86701, 9126, 134117, 120597, 64177, 119918, 235659,
    10174, 221782, 63920, 54582, 203317, 266940, 138364, 258619, 240355, 56639, 103578, 185993,
    294989, 42649, 52859, 173567, 68383, 29372, 176706, 67446, 115868, 212175, 313884, 319397,
    204340, 319105]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [37173, 41, 75383, 82018, 27434, 29843, 100783, 52744, 136633, 37298, 235651, 9088, 40292, 69,
    214809, 83188, 281, 54915, 82130, 250934, 84083, 336, 117824, 323358, 9126, 119825, 1012,
    120597, 101437, 243056, 10174, 221782, 63920, 63999, 64177, 117989, 89137, 266940, 42223,
    105984, 52859, 131446, 225041, 15553, 59126, 212175, 313884, 319397, 125971, 236991, 319105,
    133245, 117248]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [88362, 9088, 27434, 109545, 40821, 75670, 75449, 37298, 69, 134117, 209076, 215042, 27482, 336,
    224024, 22822, 231181, 84083, 127114, 130261, 120597, 76235, 104341, 250934, 155569, 249184,
    55026, 10009, 102529, 202457, 225722, 236809, 121319, 275282, 114717, 75680, 27748, 1109,
    104924, 51691, 101437, 221782, 134154, 23878, 30166, 37616, 11082, 118903, 190047, 111592,
    88961, 309675, 92698, 267357, 155754, 57083, 258619, 243168, 307522, 226825, 15305, 67950,
    297735, 37444, 173520, 225041, 201724, 171550, 42856, 176656, 130130, 300417, 313884, 191435,
    198749, 190730, 302828, 245020, 220903, 72233, 305498, 246153, 97557, 188041, 62270, 117405,
    302042, 88197, 277788, 143973]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27, 41, 88354, 75383, 27434, 9088, 219432, 224024, 37302, 83188, 27482, 52744, 22822, 82130,
    75449, 9126, 249184, 175582, 75461, 127114, 10009, 103999, 23831, 10174, 161229, 225722,
    92698, 247088, 223441, 173520, 201724, 319397, 198749, 318803]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [38260, 88362, 9096, 9141, 102364, 69, 22396, 54369, 22465, 75510, 127056, 40804, 40821, 63162,
    63220, 130263, 119812, 214871, 203530, 257563, 91408, 119925, 232491, 304, 75991, 336, 22732,
    63368, 9530, 75634, 9397, 63386, 22912, 119952, 153149, 100767, 188610, 109621, 91643, 134117,
    119918, 314612, 252291, 50890, 100238, 234822, 55289, 75855, 104122, 249184, 111103, 40903,
    55133, 229977, 176324, 164533, 237927, 22978, 98615, 102208, 261707, 111599, 129953, 41167,
    226126, 10717, 206938, 23736, 134082, 10273, 35665, 120289, 214030, 1383, 10122, 222030,
    100905, 27997, 1373, 10554, 136214, 56004, 83404, 263185, 170502, 89708, 51691, 38580, 76116,
    64517, 120625, 1678, 83768, 92698, 12318, 165517, 311897, 1109, 41093, 76544, 48363, 40407,
    28367, 160493, 51666, 51306, 89337, 243063, 89540, 1451, 30166, 170582, 215647, 155574,
    196218, 76732, 136228, 57083, 128138, 230874, 43209, 112386, 12421, 120252, 80395, 80403,
    77199, 48398, 28145, 55981, 27856, 226160, 28411, 76785, 28423, 76353, 86836, 82365, 28919,
    1863, 173752, 155754, 308634, 102440, 28254, 78235, 121541, 11942, 43243, 13093, 241208,
    236189, 51890, 119599, 32263, 51284, 55964, 134152, 120617, 24045, 220122, 258639, 41364,
    305016, 147508, 283076, 112556, 252365, 112609, 4389, 88498, 102224, 222559, 31961, 31981,
    78307, 66848, 201336, 235133, 145967, 13425, 15400, 235550, 161704, 90235, 54154, 58509,
    109962, 37730, 24652, 226511, 106451, 106492, 119778, 105590, 41899, 226643, 67088, 127908,
    165783, 13730, 52099, 348539, 41928, 42873, 93330, 175831, 195392, 25878, 106794, 3107,
    350752, 25007, 224911, 136779, 82477, 103637, 24229, 105911, 12574, 57993, 250492, 209277,
    226812, 112567, 36228, 25537, 147829, 57272, 211313, 98891, 37406, 92331, 132402, 192272,
    51910, 122938, 186227, 115181, 57336, 14451, 110060, 43388, 232875, 226429, 93772, 186264,
    122298, 242378, 36065, 222583, 57391, 276398, 266825, 171322, 32409, 93202, 85648, 106250,
    121673, 249348, 3865, 121691, 209142, 215866, 138643, 224982, 176976, 145027, 171436, 68107,
    287275, 78456, 159602, 49739, 119272, 66208, 86433, 128568, 294875, 36430, 78605, 81481,
    81492, 266737, 166478, 171557, 341680, 183655, 94015, 220305, 211393, 122668, 32554, 112941,
    112956, 138812, 166586, 48914, 81549, 137008, 272943, 35040, 93396, 68376, 15024, 323061,
    39693, 82697, 68462, 12882, 99031, 94110, 174019, 102573, 165938, 48929, 164090, 131881,
    298151, 294165, 360770, 222895, 254134, 241823, 123398, 296771, 317651, 79288, 17433, 81818,
    146115, 208362, 327212, 291797, 95274, 123497, 210375, 270560, 254318, 328436, 157455, 6386,
    45093, 86518, 312303, 347273, 6524, 221942, 157488, 353775, 261662, 271697, 295585, 225310,
    262176, 330631, 318672, 174434, 343188, 150025, 323705, 45720, 168065, 288026, 124166, 45845,
    221707, 272569, 193946, 270058, 95807, 289716, 158066, 196657, 315665, 305122, 268578, 300383,
    174632, 187217, 124359, 268651, 134020, 95923, 182502, 124466, 356464, 245308, 46270, 304406,
    104053, 95990, 18463, 213266, 210528, 294960, 218686, 296607, 229347, 187954, 62097, 189789,
    337851, 299117, 126194, 182801, 250080, 62313, 74143, 188180, 239793, 304774, 292737, 36963,
    223280, 311861, 310370, 235607, 246346, 188295, 21004, 205892, 230537, 169482, 223479, 335423,
    352670, 327861, 328981, 261232, 229647, 88197, 344951, 126379, 108694, 111244, 169537, 357782,
    206688, 102112, 239992, 151519, 175172, 85155, 278371, 264915, 323200, 360321, 288835]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [317042, 129207, 362763, 126667, 142534, 219130, 362583, 126684, 363816, 133428, 169569, 74991,
    98002, 301566, 47855, 98049, 230572, 40720, 278978, 117585, 336051, 196171, 321400, 354762,
    344215, 191251, 277964, 98180, 103727, 49384, 263142, 230589, 357836, 344784, 321956, 133956,
    347961, 339771, 22130, 98354]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [22266, 54796, 230808, 27467, 100625, 75520, 63120, 49464, 75816, 30013, 27482, 119870, 152985,
    213, 48241, 50211, 37880, 129861, 136633, 9636, 200185, 281731, 9244, 80335, 55014, 86273,
    119897, 144839, 63695, 144821, 246912, 222120, 100702, 9499, 152869, 131644, 30018, 23573,
    10304, 111877, 111520, 9847, 80566, 27945, 64126, 31127, 88731, 22664, 31097, 55658, 64502,
    232571, 34835, 33742, 22692, 153542, 120597, 64405, 89088, 55537, 146779, 164302, 127368,
    34497, 10817, 24528, 54639, 28719, 50929, 76323, 221782, 98606, 10227, 303586, 197711, 121430,
    104924, 51656, 234845, 28132, 98526, 34268, 98590, 54037, 114345, 49663, 22898, 55687, 1498,
    236617, 31594, 23922, 64741, 340972, 243096, 98682, 102853, 258105, 155550, 101030, 171272,
    57057, 98688, 48554, 100023, 11900, 242283, 240354, 231202, 220132, 111169, 220172, 284199,
    25463, 163556, 66088, 92455, 118948, 261424, 155258, 240883, 83743, 104964, 64689, 219704,
    114171, 104544, 91935, 23684, 63826, 221484, 76241, 78058, 54406, 128071, 154275, 302067,
    31769, 28261, 28297, 340149, 11964, 42402, 275351, 12021, 77468, 135178, 13239, 163521, 83719,
    32041, 93833, 67913, 105479, 223697, 175772, 67979, 135270, 122420, 159264, 290674, 24682,
    257637, 198311, 111316, 145715, 146037, 266757, 136320, 43712, 132578, 29339, 15087, 224472,
    226972, 122828, 145740, 94073, 33812, 89881, 159280, 303337, 198117, 59108, 293304, 251542,
    165972, 353064, 251278, 293321, 364130, 336673, 299918, 355550, 168100, 18113, 316529, 317952,
    62028, 239644, 180192, 73864, 314314, 200629, 73893, 194484, 353603, 117149, 188041, 324547,
    151380, 97912, 142487, 361689, 347912, 109090, 265912, 317375, 269852, 327148, 62853, 206576,
    256068, 203123, 40230, 231167, 129318, 75309, 345000]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [127017, 9076, 100612, 214796, 34758, 113821, 214837, 48218, 33544, 88421, 91502, 50800, 170064,
    100720, 169987, 85881, 265238, 31046, 63193, 75743, 22612, 54392, 250934, 50793, 51077, 88441,
    82266, 48236, 86769, 708, 279725, 28038, 155288, 222223, 164713, 136696, 11389, 52538, 1645,
    1651, 1558, 55918, 203220, 10246, 211773, 38521, 86684, 211977, 53300, 120772, 215327, 144485,
    24518, 202518, 13126, 177266, 251071, 58057, 101643, 13476, 110186, 119768, 87672, 284625,
    34047, 25015, 112511, 70973, 217553, 145149, 152405, 196519, 316702, 151670, 266672, 50603]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [30941, 50681, 9076, 127017, 214796, 34758, 113821, 75568, 100720, 91502, 50800, 169987, 85881,
    35516, 265238, 63193, 250934, 49588, 34797, 120526, 279725, 37611, 155288, 222219, 164713,
    76138, 38521, 83619, 170251, 50921, 258488, 86769, 52538, 1651, 1558, 112243, 170376, 86684,
    247105, 144485, 121092, 38986, 173256, 173825, 118163, 15178, 101643, 122390, 29235, 135314,
    87345, 87672, 29386, 70975, 145149, 337868, 246163, 113523]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [219394, 30941, 22273, 248676, 9076, 9185, 100612, 214837, 37565, 214796, 170064, 48218, 113821,
    88421, 136610, 50800, 80245, 35516, 265238, 50793, 175463, 54934, 75721, 52538, 76418, 88441,
    103474, 136696, 114383, 55001, 86769, 243085, 127346, 112243, 222223, 1243, 170376, 76138,
    53328, 40389, 121092, 153002, 251071, 58057, 101643, 135314, 114793, 25015, 70973, 45696,
    145149, 152405, 355909, 358893, 196519, 337868, 328240]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9057]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [22266, 54796, 27467, 30941, 127017, 75534, 54810, 169985, 27482, 100720, 152985, 91502, 50215,
    129861, 37882, 200185, 86277, 31127, 55001, 119897, 54934, 35516, 226050, 206052, 103395,
    89247, 111520, 164382, 98511, 265238, 30018, 250934, 146779, 64126, 80566, 35685, 88731,
    127368, 164302, 34797, 153542, 340972, 49584, 98590, 114345, 38611, 120526, 170251, 9499,
    54639, 120597, 55627, 82350, 38521, 1945, 220172, 76767, 3217, 34268, 37611, 1418, 221782,
    222219, 98606, 170376, 219634, 37616, 92763, 348188, 33742, 104924, 51656, 1558, 49663, 22898,
    104372, 64637, 98535, 10227, 23684, 117886, 103461, 23614, 76138, 28209, 234903, 120665,
    247105, 155542, 30438, 258619, 24528, 197753, 11973, 130050, 105278, 32315, 2944, 297664,
    13987, 94073, 33808, 4287, 293304, 91154, 1551, 89397, 83743, 219622, 23878, 55687, 23922,
    78058, 129614, 28573, 111169, 197876, 173825, 247502, 135182, 153617, 85457, 101689, 163521,
    68557, 32425, 67913, 67950, 128483, 153347, 319967, 261307, 173548, 253279, 274884, 28621,
    111318, 135314, 111349, 170833, 166963, 24802, 266757, 30285, 93299, 15489, 165877, 115495,
    105801, 29339, 32091, 78753, 68351, 176706, 145740, 29386, 203465, 132175, 159280, 127943,
    24981, 57598, 303337, 78799, 127962, 251542, 353064, 251278, 70975, 35099, 328350, 307918,
    225334, 228314, 146226, 358025, 193793, 239157, 212744, 46100, 344145, 124510, 96005, 268752,
    329641, 246137, 200629, 203048, 358893, 337868, 251443, 326925, 188041, 62271, 136515, 302042,
    279217, 133316, 196565, 363330, 113523, 194865, 345561, 109100, 308574, 301952, 352067,
    256068, 205631, 229946, 22224]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [50681, 230808, 100625, 75568, 63120, 34758, 213, 9244, 82210, 258488, 35540, 144821, 10304,
    9311, 111877, 9636, 63193, 30013, 23573, 144839, 83619, 31202, 112243, 55658, 1498, 243088,
    28095, 80519, 49949, 136894, 127295, 27945, 247044, 308623, 89088, 197269, 171272, 48554,
    284199, 92455, 28027, 155258, 104964, 76323, 219704, 155288, 171022, 114171, 236617, 64741,
    137298, 64405, 50921, 281771, 154275, 121430, 30452, 38986, 173256, 57165, 118163, 87087,
    58489, 67979, 122390, 122420, 173567, 145715, 297717, 43678, 333550, 136320, 87672, 32576,
    59108, 67504, 364130, 271489, 355550, 245130, 317952, 62043, 361689, 347912, 80101, 62853,
    345000]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [9057]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9057]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9057]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9057]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9057]
private theorem eq55 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [9057]
private theorem eq56 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,3,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,1,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,3,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,1,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-1,2) (1,1,0) R10.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 29 dirs19 dirs29 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo6.R10.PosZ
