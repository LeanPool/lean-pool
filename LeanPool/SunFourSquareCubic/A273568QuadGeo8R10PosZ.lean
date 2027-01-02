/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R10Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R10.PosZ
/-- Packed bitset 0 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask0 : Nat := sunMask% [
  "55f557ffffff5d757f77f7f7ddfdfd5555fff5555ffffffff5f55757f555dddddd5ff5555f5d555f5f55ff",
  "ffff55555fd555f7555f5d5f55dff555d555755fffffffd5555fffffff57f755dfdfddf7577f5757f557ff",
  "55ffffffdfdfdfffffffff575f5fffd5dfdfdd7f57f55f5fd55f7f55775f577fff775777d7575f5d5ff75d",
  "d75fd5d7575ffffffff7575fffffff5df55fdd55fdffffff5555fd5ff55d55d55d55f75fffffff75575f55",
  "f55dddddfddfdddf5f555d5f7f5d755f5f5fdf5d7777ffd55fdd5f5d5dff57dd5dd75ffffffff5555fffff",
  "ff5df557dd555f5d557f5557f557fd55555f55g12/75555f77f777dddfdfffdddd5f55557f7f7f755f5755",
  "555555d5ff555f5d7ffd555555d577777g25/dff75755557f5755f755f5575d5d575f55ffffffff7555577",
  "5f55ffddddf5f55f75f5d575f5f57f55f5f555557d555d7555f5f5f55575555d7ddffdfffffffd57d5ffff",
  "ffff7ff55dfd555dfddffd755f5dff555f7777ff7777g14/7ff77dfdddddf5555df555ddf5f55f77f57d75",
  "55ddff5ffd75f5fdfddddf75dd5dfdddfffffffd75555fffffff5ff55ffd755f5f77ff5d7f5f5f755ffd77",
  "5g13/5d757f5f7fdfddfdfffdfddffd755ffdf5ff5df57f5df55f7fff7f5df5fffdfddf5d7f5f5d75g10/7",
  "77ffffff55fd55dd5555555f7f5555f555f555555d5555d55fffffff75d557f5ff55ddddff5f5ff57f77f7",
  "5f5ff7f5df5f7555557df5d7575fdf5f55557555d555d55g19/d5ff5fdddf55d55f7fd55ff5d5ff55ddff5",
  "5d55g10/55f7fffffffdddfdddf5f55df5f75df5f75ff5f5fd55f55d75fd7ff7f7fff7f77d55fd5d55f5ff",
  "fffffd55ff5ffffff77f777fff77777777f7ff7f77ff7f7777777777f7fffffff77777777f777ffffff7f7",
  "777ffffffff7f77g12/7777f77f7f7f7f7f777777f7ff777g19/7fff77dfd755fff77f5fd7fd5fff555fdf",
  "575ff75fffffff7fd7775ff755dfdfff5fd7f55ff777dfdfdd7fdf577ff777dfdfff5fdf5d5fd755ffffff",
  "5fd75fffffffdfd755ffffffdffdfddfdddfdfdfffffddfddffdfddfdddg22/ddddfdddddfddffdfddfddf",
  "dfdfffffdfffffffdfdddfdfdffddfddddffffffdfdddfffffffdffddfffffff5ff5f5df5df55f55ffffff",
  "ff5ff5f55f55f55fddg10/77f75ff5f5ffffff5f5ff55f5ff55f7ff57f5ff75f5ffd7f7ff77f5ffd5f55f5",
  "5f55f7dg11/df5ff5ffffff7ff777ff777f7f777fffffff7ff7777f77f7ff7f7fffffff7f777f7fff77fff",
  "fff7f77777f77777f7f777f7f7f7ff7f77f77f77fff7f7f7777ffffff7f777g10/777g150/55f5f5fd55f5",
  "ffffff5f55f5ddfdfdf55ff55555ffffffff7555f755f5f5ddddfd5ff5f7ffffff7f5ff5755ff7555df555",
  "55f7555fffffffff7555f5g12/d555f5ffffff57f555df5555ddddff5575f555f555f5555577777fffffff",
  "f5755f55f57dffffffff55555f5575ffffff775f5f5f5755555fd7555f5d5f5555ffffff55575fffffffd5",
  "5555ffffff55f55fffffff57f57f55f5ff75ff5f55f7ff55ff5fffffff75f55fffffffddfddf5ff55ffff5",
  "5f5fff5fffff5f55f55f77f7ff55ffdf5ff55f55f5ff55f55fffffffd5f55fffffffddfffddff7f555f7ff",
  "5d57f5fffffff5d7f57557ffffffff7557ff55f7f5dddffdffffff5f57f55f5ff7ff5ff755d7f55557f7d5",
  "5ffd5f5ff55557f55557ffffffffd757f5g12/dd7fdf557fff777fff55ffdfff7fdg13/7fffdf5fffdfddf",
  "fdfff7fdf7f7fdf5f7fdf757fdf557fdf557fdf557fdfdfffff55ffff55ffdfffffffdd7fdfffffff55ff5",
  "fff5f55ffffff777ff755ff5555df5dg12/755f57f5ff57ddffdd5f5fd55f5f555f7f75755f57555f555d5",
  "ff7555f5d5f5f55555fdfdddfdfffffffd55f55g150/55fd57dd557575577fffffff55f5d5f555555555df",
  "ffffff75555755f555ffffff5f5fd5dfdddfffffff77df57555555f55ff7575f5dff55d5555fdf55555fff",
  "ffffddddddffffff55f555ff7777777f7ff555f577f7777f77f755555ffffffff5555755f555dddddfdf55",
  "7f5f55755f5ff5fdffdf5555dd5f5df7575f5d5ff5fff755f555575fffffffd57555ffffffdfffdddddddf",
  "fdddfffdddfdddfdddfdfdfddddddffffffffddddfddfddddfdddddfdddddfdddfffdfddffdfdg13/ddffd",
  "ddfdddddddddddfdddfffffffddddddffffff55f555df555f555f7f555ff575ff555555555557ffffffff7",
  "777775df555dfdddd5f557ddfdddd5f5f5ff75f575755557555df777f7f5f5d575ff5d555d57fffffffd55",
  "555fffffff5f5f5fd75f57575fff575f5ffffff7777f777f7fffffffff577f775f5f5fdfffd7f75f5fffff",
  "f7f7ff5757ffffdfffdfffffff57fff7f77f7ffffff75f5fffffffffdfffdffffff55ff5dddfffd5f7f7f5",
  "57ffd5fff5d577f5d557fffffffff757f5f55ff5dddfffd5f7f5f5fff5d5f7f5d757f5ff57f5d5d7fdf557",
  "f5dff7f5d557fdd557f5fffffffd57f5fffffffd7f755dd5775f55f7fd557f5d5f755dddfddd55f5ffffff",
  "ff55757ffffffdddfdfdf5755dff755ff7f77f55f57d55755d55fd7d55f5ddf57dfdf5fd5d55f5fffffffd",
  "dfffdg12/dddddddfddffddddfdddfdddffffffdddg10/dfddfddfddddddfdddffddddfdddddfffddfdffd",
  "fddddddffffffdddfddffdddfddddfddfddffffffffddddddffffff"]

/-- Packed bitset 1 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask1 : Nat := sunMask% [
  "55f557ffffff55557f77f7f7ddfdfd5555f7f5555fffffff75f55755f555dddddd5ff5555f55555f5f55ff",
  "ffff55555f5555f7555f5d5f555ff555d555555fffffffd5555fffffff57f755dfdfddf7577f5757f557ff",
  "55ffffffdfdfdfffffffff575f57ff55dfdfdd5f57f55f57555f5f55775f577f77775757d7575f5d5ff755",
  "5757d557575ffffffff7575fffffff55f55fdd55fdffffff5555fd5ff55d55555d55f55fffffff75555f55",
  "f55dddddfddfdddf5f555d5f5f5d755f5f5f5f5d7777ff555f5d5f555dff55dd55555ffffffff5555fffff",
  "ff55f557dd555f55557f5555f555f555555f55g12/75555777f777dddddfffdddd5f55557f7f77755f5755",
  "55555555ff555f5d5ff5555555d577777g25/ddf55755557f5555f755f5575555575f55ffffffff7555575",
  "5f557fddddf5f55f75f55575f5f57755f5f5555575555d7555f5f5f55575555d7ddffdfffffffd5555ffff",
  "fffd7ff55df5555dfddffd755f5d7f555f77777f7777g14/7ff77dfdddddf5555df5555df5f55f75f57d75",
  "555dff5ffd75f5fdfddddf755d5dfdddfffffffd75555fffffff5f755fdd755f5d77ff5d7f5f5f755ffd77",
  "5g13/5d757f5f7f5fddfdfffdfddffd755ffdf5ff5df57f5df55f7fff7f5df5fffdfddf5d7f5f5d75fffff",
  "fff7f777ffffff55f555dd5555555f7f5555f555f55555555555555fffffff755557f5ff55ddddff5f5ff5",
  "7f77775f5ff7f55f5f55555555f5d7555f5f5f55555555d555555g19/d5ff5fdd5f55d55f7fd55ff5d5ff5",
  "5d5ff55d55g10/55f77ffffffdddfdddf5f55df5f75df5f75ff5f57d55f55d55fd7ff7f7fff7f77d55fd5d",
  "55f5fffffffd55ff5ffffff77f777fff77777777f7ff7f77ff777777777777f7fffffff77777777f777fff",
  "fff7f7777ffffff7f7f77g12/7777f77f7f7f7f77777777f7ff777g19/7fff77dfd7557ff77f5fd7f55fff",
  "555fd7575ff75fffffff7fd7775ff755dfdfff5fd7f55fd777dfdfdd7fdf577ff777dfdfff5fdf5d5fd755",
  "ffffff5fd75fffffffdfd755ffffffdffdfddfdddfdfddffdfddfddffdfddfdddg19/dffddddfdddddfddf",
  "fdfddfddfdfdfffffdfffffffdfdddfdfdffddfddddffffffdfdddfffffffdffddfffffff5ff5f5df55f55",
  "f55ffffffff5ff5f55f55f55f55ffffffff7f77f75ff5f5ffffff5f5ff55f5ff55f5ff57f5ff75f5ff57f7",
  "7f75f5ffd5f55f55f55f7dfdfffffffffdf5ff5ffffff7ff777ff77777f777fffffff7ff7777f77f77f7f7",
  "fffffff7f777f7fff77ffffff7f77777f77777f7f777f7f7f7ff7777f77f77f7f7f7f7777ffffff7f777ff",
  "fffffff7777g150/55f5f5dd55f5ffffff5f55f5ddfdfdf55ff55555ffffffff7555f755f5f5ddddfd5ff5",
  "f7ffffff5f5ff5755ff75555f55555f7555fffffffff5555f5g12/d555f5ffffff55f555dd5555ddddff55",
  "55f555f555f5555577777fffffff75555755f575ffffffff55555f5575ffffff755f575f5555555fd7555f",
  "5d5f5555ffffff55555fffffffd55555ffffff55f55fffffff55f57f55f5ff55ff5f55f5ff55ff5fffffff",
  "75f55fffffffddfddf5ff55ffff55f5fff5fffff5f55f55f77f7ff55ff5f5ff55f55f5ff55f55fffffffd5",
  "f55fffffffddfffdddf7f555f7ff5557f5fffffff557f55557ffffffff7557ff55f7f5dddffdffffff5f57",
  "f55f5ff77f5ff75557f55557f7555ffd5f57f55557f55557ffffffffd557f5g12/dd7fdf557fff777fff55",
  "ffdfff7fdg13/7fffdf5fffdfddffdfff7fdf5f7fdf5f7fdf757fdf557fdf557fdf557fdfdfffff55ffff5",
  "5ffdfffffffd57fdfffffff55ff5fdd5f55ffffff777ff755ff55555f55g12/755f57f5ff57dddfdd5f5f5",
  "55f5f555f5f75755f57555f55555ff7555f5d5f5f55555fdfdddfdfffffffd55f55g150/55f557dd557555",
  "557fffffff55f555f5555555555fffffff75555755f555ffffff5f5f55dfdddfffffff755f57555555f55f",
  "f7555f5d5f5555555fdf55555fffffffddddddffffff55f555ff777777777ff555f577f77777777755555f",
  "ffffff75555755f555dddddf5f557f5f55755f5ff5fdffdf5555555f55f7555f5d5ff577f555f555575fff",
  "ffffd55555ffffffdfffdddddddffdddffddddfdddfdddfdfdfddddddffffffffddddfddfddddfdddddfdd",
  "dddfdddfdfdfddffdfdg13/ddffdddfdddddddddddfdddfffffffddddddffffff55f555dd555f555f7f555",
  "ff555ff555555555555ffffffff77777755f555dfdddd5f5575dfdddd5f5f5f755f575555555555d7777f7",
  "f5f55575ff5d555557fffffffd55555fffffff5f5f5fd75f57575ff7575f5ffffff7777f77777fffffffff",
  "575f775f5f5fdfffd7f75f5ffffff7f7ff5757ff7fdfdfdfffffff57fff7f77f7ffffff75f5fffffffffdf",
  "ffdffffff55ff5dddfffd5f7f7f557ffd5fff5d557f5d557fffffffff757f5f55ff5dddfffd5f7f5f5fff5",
  "d5f7f5d757f5ff57f5d557fdf557f5d5f7f5d557fdd557f5fffffffd57f5fffffffd5f755dd5775f5577fd",
  "557f5d5f755dddfddd55f5ffffffff55757ffffffdddfdfdf5755dff755ff7f77f55f57d55755d557d7d55",
  "f5ddf5757df5fd5d55f5fffffffdddffdg12/dddddddfddffddddfdddfdddffffffdddg10/ddddfddfdddd",
  "ddfdddffddddfdddddfdfddfdffdfddddddffffffdddfdddfdddfddddfdddddffffffffddddddffffff"]

/-- Packed bitset 2 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask2 : Nat := sunMask% [
  "f7fff7ffffff7fffff77g35/7g22/7g12/7fffffffff7g31/7g23/7g45/7g17/77g16/7fffff7g63/dg38/",
  "dffdffdfddffffdfff5g11/dfdfff7g23/dfdg11/ddg158/dffff7fffdffdg11/dfffffffddg15/7fdffff",
  "ddffdfdffffffff75fdg15/dfddg32/dffdg16/dfffdfffffdg41/dffffdg12/dffffdffffffdfdffddg22",
  "/ddfdg26/7ffdffffdfffffdg15/7g19/dfffffddg11/dff7ffdg10/ddg23/dg28/7ffffdfdff7d5ffffdf",
  "fdg13/7g23/7ffffffffdffffffff7g23/7g18/dddg22/7ffffdfdfffd7ffffd5g10/ddfffff5g22/ddg12",
  "/dfffdfdfffffffffd5dfffdfdg15/dddg201/dffff7g18/dffff7ffffffdfdffdfffff7dfdffdg12/dfdg",
  "33/dfdg66/dg22/dg17/ddfffffffdg14/dg195/7g47/7g214/7fffff7ffffffdffdfffffffffdfffffdfd",
  "g14/ddg27/dg12/5ffdfffdg11/dg33/7dfffffdffdg53/dfffffffdg12/dfdff5dfdffffffffdg14/dg17",
  "1/dg12/dg11/7g46/dfdfffffffffd5dg10/dg16/dddg195/d7g23/5g21/ddg12/5dffddfdffffdfffdfff",
  "fffdddfffdddfffffffffd5dg154/7ffffffdffff7g25/dg34/dg16/7g42/ddg173/dfffffffffdfffffdg",
  "17/dfffffffffdg49/dfffdg169/7g11/7g16/7ffffff7g17/7g13/dffffffff7g77/7fffff75g17/dg23/",
  "dfffdg11/dfffffdfffffff5fffdfffffffdfffdfffffffdfffdfdg41/dg11/dfffffddg32/dg23/7ffdff",
  "ffdg17/ddg14/dg12/dffffffffdffdffdg32/dffdffffffffdffdffffdffddg11/dffdfdg24/dfddfffff",
  "fffdffdfdffffff"]

/-- Packed bitset 3 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask3 : Nat := sunMask% [
  "g101/7g137/7fffff7g105/dg10/dg47/dg11/ddg182/dffffffffdg17/dffffdg14/77g20/dg32/dffdg2",
  "0/dg52/dg12/dffffdffffffdfdffdg24/dfdg56/7g26/dg11/dff7ffdg11/dg23/dg39/dg22/7g32/dfff",
  "fffff7g23/7g19/ddg33/dg17/ddfffffdg23/dg28/dfdfffdg17/ddg202/dffff7g18/dg11/dfdffdffff",
  "ffdfdffdg12/dg35/dfdg108/dfffffffdg258/7g246/dfdg43/dg19/dg11/dg97/dfffffffdg12/dfdff7",
  "dg10/dg14/dg196/7g46/dfdg10/5g28/dddg195/dg46/ddg12/7dffddg17/dfdfffdfdg204/dg34/dg16/",
  "7g42/ddg183/dfffffdg17/dfffffffffdg49/dfffdg198/7g150/dg23/dfffdg25/5fffdfffffffdfffdf",
  "ffffffdfffdfdg181/dg50/dffdg23/dfdg24/dfddffffffffdg11/"]

/-- Packed bitset 4 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask4 : Nat := sunMask% [
  "g19/7g81/7g31/7g23/7g64/7g22/7g102/dffdffffddffffdfff5g11/dg29/dg13/ddg182/dg46/75g53/",
  "dffdg16/dfffdg52/dg12/dffffdg35/ddfdg56/7g26/dg11/dff7ffdg71/dfffd5g21/7g32/dffffffff7",
  "g23/7g19/ddg29/dfffdffffff7g10/ddfffffdg23/dg28/dfffffdg17/ddg202/dg23/dg13/dffdffffff",
  "dfdffdg12/dg35/dfdg66/dg49/dg258/7g246/dg16/ddg47/dg11/dg97/dg20/dfffffdg25/dg196/7g48",
  "/dg10/5g29/ddg195/dg46/ddg17/dg10/dffffffdg17/dg163/dffff7g60/dg16/7g42/ddg477/7g40/7g",
  "84/7g17/dg23/dfffdg25/5g11/dfffdfffffffdfffdg183/dg62/dg11/dffdg26/dfddg20/"]

/-- Packed bitset 5 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask5 : Nat := sunMask% [
  "g18/7g59/7g22/7g119/7g17/7fffff7g105/dg10/dg47/dg11/ddg167/dg14/dffffffffdg17/dffffdff",
  "fdfdffffffff75fdg15/dg35/dffdg20/dfffffdg41/dffffdg12/dffffdffffffdfdffdg24/dfdg40/dg3",
  "5/dffffffdg11/dfffffdg10/ddg23/dg39/dfffffdffdg13/7g41/7g23/7g19/ddg33/dfffffddg10/ddf",
  "ffffdg22/dg17/dfdfffffffffd7ffffdg17/ddg202/dffff7g18/dg11/dfdffdfffff7dfdffdg12/dg35/",
  "dfdg89/dg26/dg14/dg243/7g230/dfffffffffdfffffdfdg15/dg27/dg31/dg347/7g59/5dg10/dg16/df",
  "dg195/d7g46/dg12/7fffddg17/dfffffdg11/d7g193/dg34/dg16/7g42/ddg183/dg23/dg59/dfffdg198",
  "/7g38/dg139/dg11/dg29/dg11/dg55/dffffffdg32/dg23/7g25/ddg14/dg150/"]

/-- Packed bitset 6 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask6 : Nat := sunMask% [
  "f7fff7g12/77g35/7g45/7g31/7g23/7g63/77g16/7fffff7g105/dffdfddffffdfff5g11/dfdg27/dg13/",
  "ddg167/dg14/dffffffffdg15/7fdffffdfffdfdffffffff75fdg51/dffdg20/dfffffdg41/dffffdg12/d",
  "ffffdffffffdfdffddg22/ddfdg26/7fffffffdfffffdg15/7g19/dffffffdg11/dff7ffdg10/ddg23/dg2",
  "8/7ffffffdfffddffffdffdg13/7g23/7g17/7g23/7g18/dfdg22/7ffffffdfffd7fffff7g10/ddg42/dg1",
  "5/d7ffffdg17/dddg201/dffff7g18/dffff7ffffffdfdffdfffff7dfdffdg12/dg35/dfdg89/dg26/dg14",
  "/dg195/7g47/7g214/7g15/dg15/dfdg15/dg47/dg11/dg97/dg20/dfdfffdg25/dg196/7g48/dg10/5g11",
  "/dg17/ddg454/7ffffffdffff7g25/dg34/dg16/7g42/ddg470/7g131/7g46/dg11/dfffffdg23/dg11/dg",
  "186/dg47/dg11/dg16/dg24/dfdfffffffffdg11/"]

/-- Packed bitset 7 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask7 : Nat := sunMask% [
  "f7f777ffffff7ff7ff77fff7fffffffff7g20/77fff7ffffff7ff777g10/77g13/7g35/7f77g17/ddf7f7f",
  "f77fff5f7ffdg25/7fffdfffffdd7ff7f5ffffd7g19/7ffd7g31/7f7dg26/5fffddfffdffffffdd5ff5g14",
  "/5f57fdddffddfdddfffd7fd5fff5dffffffdfff7g25/dfffdffffffff7d55g157/dfffdf7dffff57fff7d",
  "ff55f5dfd77dffdg14/77ff5ffdffdfdfffffffffdf5fff57fdg11/5ffdg31/ddfd5g13/dffffddfdfffdf",
  "dff5dg40/dffffffffdffddffffdffffffdfffffdg22/ddfdg26/7ffffddfdf7fffddff5fdf75ffff775g1",
  "9/df7fffddfdfffdfddffdfd7ffdffffddfffffff5g40/777fffffff7ff77ddddfd55dfff55fff5d5f55f7",
  "5ff75f5dd5g17/57dddg14/7fffffffddfffffffff7dffd7g13/dffdddddfdg20/7ff7fdddfffd5dffff7f",
  "fffd5ff7fddffffd5dg22/dg12/dfffffff7fffdfffdfff7fd7g16/ddffffffdfffffffffddg11/7ff7fff",
  "ffff77ffff7ffff7fffffff7ff77g18/7ffff7g22/7g13/77fff7g60/7fdffddfffdf5fff77g18/5fff57f",
  "fffff5fdff5fffff7dfdfddffdfffffff7g27/dfdfffffffdfdfd5g26/dffdg33/ddg15/dffdffdg19/dg2",
  "1/ddg12/dg155/7g23/7f7fffffffff7g13/7fff7fffffff7g11/7fff7g53/7g152/7fff7g12/dffffdddg",
  "10/d5fdg14/55fff7ffffff7g11/7ffff7fffffffffdff55g17/dg17/7fff7g14/dddfdfddff5fffffdff5",
  "g41/5g16/dfffdff7df5fffdg21/dfdfffffffdfdddffffffff7ff7fffffff57fdff7ffffff5ff5ff7g34/",
  "5ffd5fffffdf5fff5fffffffd5fd5f77g17/dg17/5fd7g18/dg11/7fffffff7fff7f7g17/7fff7ffdg17/d",
  "ff7fffffff5fffff5fff7g19/ddg11/dff5g180/dffffdg22/dfdfffdfffdfdfffdfdddffffdffffffdfff",
  "dfdg17/dfffdg13/dfdfddg151/7ff7fffddfff7f7g15/7f77ffffddg33/dg16/7ff5ff7g24/dddfffffff",
  "ffdddg296/7ff7fdffddf55dfff55dff5f5ff5f75ff75f5dg16/dffdfdfdfdf5fff7fffdfdd5fdf5fffdg1",
  "0/dg22/ddddg21/7f7fffffdfff7g23/7g16/77fdfffdg16/7g12/dg58/ddffff7fffff55fffddfff5f57f",
  "f7df7g16/55fffffdfffd5fff5fffffdddfff5dfdfffff5ffdfddffdg13/ddffddffffdg25/dddffdf5fff",
  "fddfffdf5ff7fddfffddfdg22/ddfffdfff7dg22/7fddg16/dfffffdddfffffffffdffffdg12/dddddddfd",
  "dffdddffdddfddffffffffdg22/dddfdddfffddffffffdfffddfdffffddfddg19/ddffffdfddffffffffdd",
  "fddfffffff"]

/-- Packed bitset 8 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask8 : Nat := sunMask% [
  "f7fff7ffffff7g53/7ffff7g61/7g23/7ffff77fff7f7g45/7fffff7g23/7g61/7g17/5ffdg19/dddfffff",
  "dfdfffdfff5fffdfffffffdg29/dfffdffffffff7dg159/dg23/dg47/5g53/dg17/dfffffdg52/dg12/dff",
  "ffdg35/ddfdg26/7g17/7g11/7g26/dfffffffdfffdfd7ffdg64/7fff7dfdfffd5fffffffff7fffffffdff",
  "f7f5g39/7g23/7g19/ddg22/7g10/dffffff7fffff7ffffddfffff5g36/dg15/dfffffdg17/ddg17/dg11/",
  "7g10/77ffff7g12/7g142/dg23/dg13/dff7ffffffdfdfddg48/dfdg327/7g35/7g11/7g214/7g31/dg17/",
  "dg10/7g11/7g36/dg40/dg83/dfffdg21/dfdg20/7g10/57ffff7ffffff7g40/7fffdfffffff7fffdfffff",
  "ffd5ffff7g18/dg17/7g41/7fffff7g42/dg10/5g29/ddg195/dg46/ddg17/dg17/dg17/dg156/7ffffffd",
  "ffff7g26/dg50/7g42/dg298/7ffffdfffff5ffffff7fffff7g11/7dg23/dg15/5fdg64/7g11/7g23/7g40",
  "/7g84/7g41/dfffdffffdfffffdfffffddfffffffdffffffffdg14/dfffdg174/dg71/dffffdffffffdg29",
  "/dfdg21/"]

/-- Packed bitset 9 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask9 : Nat := sunMask% [
  "g59/7g23/7g75/7fffffff7g41/dfff7f5fffff7g23/7g336/dg17/dfffffdffff7dg41/dffff7g83/7g41",
  "/dffffffffdffffffffdg35/dg29/7g17/7g11/7g26/dfffffdffdffdff7g71/7dfdfffdg10/7g11/7ffdg",
  "20/7dfdg14/7g23/7g17/dg36/dg11/dfffffdfffffdfdg35/dg15/dfffffdg17/dg203/dg23/dffff7fff",
  "fffffdff7ffffffdffffdg48/dfdffdg606/dg11/dg22/7g23/7g68/dg15/dg44/7g26/dg137/dg371/dg4",
  "6/ddffffdg12/dg35/dffffdg158/dffffff7g17/7g100/dg303/dfffffdg25/dg21/dfdg11/dfffdg68/7",
  "g146/dg47/dg10/dg12/dg17/dg17/dffffdg174/dfffffdg11/dg35/dg17/dffffdg36/dg23/"]

/-- Packed bitset 10 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask10 : Nat := sunMask% [
  "f7fff7ffffff7fffff77g34/77g10/7ffff7g11/7g49/7g23/7f7ff77g49/7f7fffff7g23/7g61/7ffffdg",
  "12/5g22/dddfffdfddffffdfff5g11/dg29/dg12/7d5g158/dg17/dff7ffdffffffffdg15/7g10/dg11/5f",
  "fff7g48/dffdg20/dfdfffdfdfffdg40/dg12/dffffdg35/ddfdg26/7fffffffdf7fffddffffdf7fffff7f",
  "7g19/dfffffddg11/dff7g57/7fffffffff7fff7dfdfffddffffdfffffd5f7ff7ffff7g41/7g18/7ffff7g",
  "13/dfffddfdg22/7ffffdfdfffdffffff7ffffd5ffffddg29/dg12/dg15/dfffffdg17/ddg29/7g10/77ff",
  "ff7g12/7g22/7g109/dfffffffffdffff7g18/dg11/dfdff5fffff7dffffdg48/dfdg66/dg260/7g35/7g1",
  "1/7g214/7g12/dfffffddg11/dfdg14/5dg10/7g11/7ffff7fffffffffdff5g18/dg36/dfffffffffdffff",
  "fdff7g41/7g20/dfffffdg25/dg202/7g53/5g29/ddg454/7ffffffdffff7f7g17/7fffffdg34/dg16/7g4",
  "2/ddg297/7ffffdfffff5fdffff7dffff7g11/7dg23/dg94/7g23/7g40/7g71/dg11/d5ffffdg12/7g16/d",
  "ffffffdfffddg10/ddffffdfffffff5g22/ddfffdg174/dfffffffdfffdddfffddg11/dg28/dg11/dg11/d",
  "g29/dfdfffffffffddg10/"]

/-- Packed bitset 11 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask11 : Nat := sunMask% [
  "g12/7g41/77g10/7ffff7g11/7g13/7g57/df7f7ff77fffdg45/7f5fffff7g19/7fff7g61/5fffddg11/d5",
  "g28/dfddffffd7fd5ffffdffffffdg29/dg12/7d5g158/dg17/dffdff5dfdf7dg17/77g10/dg11/5ffff7f",
  "dg11/5g57/dffffffffdffdg50/dffffffffdg35/dg29/7fffffdfff7fffffffdfffffffff7f5g21/7g16/",
  "dff7g57/7fffffffff7fff7dfdffd5fffff77fffff7g11/5ddg37/7fffffffdg10/7ffff7g13/dfffddg24",
  "/7g10/d5g10/d5ffffddffffdfdg35/dg15/dffffff7g16/dg17/dg12/7g10/77ffff7g12/7g22/7g42/7g",
  "64/7g11/7g23/7g11/7ffff7fffff7g420/7g239/dffffdddg10/ddg16/7g11/7g11/7ffff7g12/5dg17/d",
  "g36/dfffffffff5fffffdg44/7g26/5g35/dg12/7g10/77ffff7ffffff5fffff7g34/5ffdffffffff5g17/",
  "77g17/dg17/5fdg45/7g17/7g35/dfffff5fff7g19/dg12/dffdg180/dffffdg38/dffddffffdffffffdff",
  "fffdg17/dg17/dffffdg151/7ffffffdffff7f7g15/7f7fffffdg34/dg22/7g25/dg10/ddg302/dfffffdd",
  "ffffdddffdfdg11/ddg16/dg18/dfffdg18/dg22/ddfdg23/7fffffffff7g23/7g40/7g12/dg58/dg11/d5",
  "fffdffffffdffffdg18/dg11/dg10/ddffffdfdfffffdg22/ddfffdg32/dffff7ffffddfffff7ffffddfff",
  "fdfdg27/dg29/ddg16/dffffffdg10/dg17/dfffffdfffffdddffdddg40/dffffdffffffdffffdffffffdg",
  "29/dg11/ddg10/"]

/-- Packed bitset 12 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask12 : Nat := sunMask% [
  "f7g16/77g10/77g23/7g10/7ffff7fffff7fffff7fffffff7fffffffff7f7g11/7fff7g13/7g11/7f7f7ff",
  "fffff777g13/7g38/77f7ff7ff7fffff7g11/7fffff7f7g11/77ff7g14/7g12/7g20/5ff7fffffffffdg11",
  "/dg13/dfdffffffff5ffd5f7ffdffffffdfdffdfffffffdg16/dddg10/dd5g27/5g29/5g24/7g16/5g11/5",
  "g11/d7g42/5ff7ff7ffffffffdffffffffdffffffff7ff7f7fffdfffffdffdffdfffffff75ffff7fffffff",
  "ff7f7dffff7g18/dg11/dffdg20/dfddffdff5ffdff7f5ffffffff7g21/dfddfdg12/df7ff5ffffffdf5ff",
  "ddg20/df5dfddg21/7fff7fffffffdf7fff5f7fff5f7f5fff7f7g13/5fffff5ffffffdg11/dff7ffdg10/5",
  "dg23/dg18/7f7g18/df5fffdffdff5ffff55ffdf7g15/dfffffff7ffffffff7fffff7ff7ff7ff7ffffffff",
  "ddf57ffff7g17/5dfdg33/d7ffffd5ffffd5ffffddg17/5g10/dfffffff7fffff5fffff5fffffffffd7fff",
  "fdf5g15/dd5g16/77g158/7fffffffff7ff7g10/d5ffff7g12/7ff7ffdffff7ffffff5ffff5ffffffdffff",
  "dfffffffff7ffdfdg33/dfd7g29/dfffffffdg39/dffffdffdffdg17/dffffffffdg14/dg26/7g18/7ffff",
  "f7g22/7fffff7ffffffff7ff7fffff77f7ff7ffffffff7fff7g22/7g14/7g23/7fffffffff7ffff77ffff7",
  "g30/7ffff7fffff77f7ff7g11/7ff7g194/7g15/dfffdfffdfdfff7fd5dfffffffffdfffffdfff7ffddfdf",
  "ffdf7ffffffff5ff5ffffffff7ff7ffdff7fdg11/dfdf5g343/dffffff7g15/ddffffdfdffdffffffff7ff",
  "7ff7ff7fffffff5d7ffff7ff7f5g10/d5f7f5dddfffffffffd75ff5g19/77fff77ffff77g42/7fffff7fff",
  "7f7g10/7ffffff7ffff7g59/7ffffd7fff5d7g27/7fffffdg12/dffff7ffffffd7fff5dffffff7g10/d7ff",
  "ffdg11/d7fff7g151/7g11/7d7g17/5ffffddg34/dg16/7f7g22/dg200/dfdg17/dfdfffdffffdffdg50/d",
  "dfdffdffdffffffffdffdfffffffff7fff7ffffffdfdffff5fffff5fff5fffdfff5dfffffffff77f7f7ddf",
  "dffffddfd5ff5fdg18/d7fff5g18/dff5f5ddddg33/77dg14/7g18/7fff7g12/7ffdf5ffffff7f7ff7g39/",
  "dg38/7fffff7g13/7fffffffff7g17/7f7g11/7g11/7g23/7g17/7g10/7f7f7fffffff55ffff5f7fffff7f",
  "dfdfffff75g12/7g16/77f5fffff5ff7ff7fffffff7f7f7ffdg23/dg10/dfffdg150/"]

/-- Packed bitset 13 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask13 : Nat := sunMask% [
  "f7g16/7g11/7g24/7g45/7g31/7g87/7g23/7g105/dg10/dg47/dg11/ddg167/dg14/dffffffffdg17/dff",
  "fffdg13/75g17/dffff7g18/dg11/dffdg26/dffdg38/dffdfdg12/dffffdg12/dg20/dffdg78/dffffffd",
  "g11/dfffffdg35/dg41/dffffffdg13/7g23/7g17/7g23/7g20/dg33/dfffffdg11/dg29/dg13/dfffffdg",
  "15/dfdg15/dfdg225/dffff7g18/dffffdg12/dfdg33/dfdg30/dg52/dffdffdg17/dffffffffdg14/dg24",
  "2/77g214/7g25/dfff7fffdg15/dfffffffdfdg17/dg31/dfdg368/ddffffdfdg40/dg16/dfdg195/d7g27",
  "/7fffffdg12/dg17/dg17/dfffffdg11/d7g155/7g72/dg244/dg23/dg262/7g271/dffffdg11/dffffffd",
  "g59/dg23/dg14/dg150/"]

/-- Packed bitset 14 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask14 : Nat := sunMask% [
  "f7g16/77g10/7g24/7g10/7ffff7g11/7g17/7g31/7g23/777g52/77f7ff7ff7fffff7g11/7fffff7g105/",
  "dg10/5fff5f7fffffffffdfdg27/dg14/5g167/5ff7ff7ffffffffdffffffffdg17/dffffffffdg10/75ff",
  "ff7g12/dffff7g30/dffdg26/dffdg38/dffdfdg12/df7ff5ffffffdfdffddg20/dfddfddg25/7fffffffd",
  "f7fffdf7g11/7f7g19/dffffffdg11/dff7ffdg10/ddg23/dg18/7g20/dfffffdffdffffffffdffdf7g23/",
  "7ffffffff7fffff7ff7fffff7g17/7g17/ddfdg33/d7fffff7g10/ddg28/dfffffff7fffff5fffff5fffff",
  "ffffd7ffffdg17/dddg230/7g11/7g93/dg52/dffdffdg26/dg14/dg179/7g15/7g35/7g11/7f7g212/7g1",
  "5/dfffffffffdfff7fd7dg15/dg24/7ff5ffffffff7g10/dg11/dfdg352/7g15/ddffffdfdg17/7g10/5g1",
  "1/dg16/dddg454/7g11/7f7g17/7fffffdg34/dg16/7g227/dg23/dg59/dg185/7g16/7g38/dffffffff7g",
  "44/dg38/7g61/7g11/7g64/55ffff5g11/dffffffdg32/5ffffffff7ff7g11/7g26/dg165/"]

/-- Packed bitset 15 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask15 : Nat := sunMask% [
  "g18/7g11/7g46/7g23/7g17/7g231/dg10/5fff7f7g54/5g27/dg29/7g53/5g11/dg43/dg14/dffffffffd",
  "g17/dfffffdg14/dg17/dg23/dg11/dg32/dg41/dg14/dg17/dg20/dffdg78/dffffffdg11/dfffffdg35/",
  "dg48/dg13/7g15/dfffffff7g14/7fffff7g81/dg11/dg29/dg13/5fffff5g15/df5g15/df5g176/7g53/7",
  "g158/dffdg29/dg14/dg179/7g62/77f7g17/7g194/7g25/dfff7ff7dg15/dfffffffdg16/7ffdg17/7g13",
  "/dfdf5g350/7g15/ddffffffdffdffffffff7ff7ff7g22/5g11/5fff5dfdg35/7fff77g54/7fff7f7g17/7",
  "g75/dg34/dg12/dg17/dg17/dg17/dg168/7dg23/ddg34/dg244/dg23/dfffffffdg53/dfffffdg21/7fff",
  "7ffffffdffffff7g13/dfff7g11/7ffffdffdfffffdfdg51/7f5dffdg33/77dg14/7g18/7g28/7g103/7ff",
  "fffffff7g31/7g35/7g28/7f7f7fffffff5dffff7g11/dg66/dg23/dg165/"]

/-- Packed bitset 16 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask16 : Nat := sunMask% [
  "f7g16/77g10/7g24/7g15/7fffff7fffff7g17/7f7g15/7g13/7g217/dg14/5g11/dg29/dg14/5g27/5g29",
  "/5g41/7g11/5g11/dg43/5fffff7ffffffffdg17/7ff7f7fffdg19/75ffff7g17/7g18/dg11/dg29/dffdf",
  "fdffff5g30/dffdfdg12/dffff5ffffffdffffdg21/df5dffdg21/7fff7fffffffff7fff7f7fff5f7f5fff",
  "7f7g13/7fffff5ffffffdg11/dff7g13/5dg23/dg18/7g29/dfffffff5fffdf7g15/dfffffff7g14/7ffff",
  "ffff7g17/7g17/5g36/d7g11/5ffffddg17/5g10/dg13/5g16/7ffffdf5g15/dd5g176/7g53/7g11/7g101",
  "/dg44/dffdg29/dg14/dg179/7fffffffff7ffff77g35/7ffff7fffff77ffff7g14/7g194/7g19/dfffdff",
  "fff7ff7g10/dfffffdfff7ffdffdfffff7g11/5ffffffff7ff7ffdg16/dfff5g350/7g16/dffffdfdffdff",
  "ffffff7ffffffff7fffffff5d7fffffff7f5g16/dfdfffffffffd7g24/7ffff7fffff7g48/7g16/7ffffff",
  "7g346/7g60/dg16/7g225/dfdg17/dfdfffdfffffffdg53/dfffffdg11/dfffffffff7fff7ffffffdfdfff",
  "f5fffffdg11/7g11/7f7f7fdffffffddfffff7g20/dffffdg21/5f5dfddg33/7g16/7g18/7fff7g12/7fff",
  "f7ffffff7ffff7g39/dg44/7g23/7g17/7g25/7g23/7g28/7fff7fffffff5dffff7g11/dfffff7g33/7g19",
  "/7fff7ffdg23/dg10/dg154/"]

/-- Packed bitset 17 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask17 : Nat := sunMask% [
  "f7fff7ffffff7f7fff77g10/7fffffff7g15/77g10/7ffff77f7ff7fffff7g14/7ff777g12/7ff7777g10/",
  "77fffffffff7ff7f7fffffff777ff77f7ff7ffff7g38/77f77f7ff77ffff777fff77ffff77f7ff77f7g10/",
  "77ff7f777g20/dffdffdff7fdg12/5ff5fd55fffd77g23/dfdfddffdff5ffffd5ffffdffffff5ffffdffff",
  "ffd5g13/7fd5ff7fffffffff5f5g11/7f7ff77ff7ff7ff77f7ff77ffff77fff7g18/77f7g20/7g11/7777f",
  "7fffffff7g10/77f7f7g30/dffff7fdfdff77f7ff55f5f7ddfdff7g17/77f5ffffffffdffdff7ffff75fff",
  "f7f5g15/755g10/55f5f7g12/d5fdfffffffff7fff5ffffffdfddffd7ddfddffff5g25/7fffffffdfdfffd",
  "f5ffffffdffff5f77ff7d75ffdffffffd75g10/77df5dfddffffffffd75df7fffffff5fff5fff7f5f7f7ff",
  "f5d7fdf5f7f5fff7f5g19/5f7fffddg11/dff7g13/5dff5fffff7f5dg11/dff7f5d7g11/7f7ffffff55fdf",
  "5df5ff5ddffff55f5fd55f5f5fffffff7g17/5g16/7f7ff7fffffff5dffffdddfd7ffff757g10/7d55f557",
  "dg21/d7ffffdfdff5d55fffffffffd5fff5ddffffff7g21/ddfffdff7ff7df5ffddffff5ffffffd5fff5df",
  "5ff7g12/d55ff5d55fffffffffd77ff7ffffff77g10/777fff7fffff7fffff77g34/7f7g29/7fff7f7ffff",
  "fffff777g27/7ffff7fff7f7fff7ff7fffff7ffff77ffff7g18/7ff7ffffffff7ff7f7fffff7ffffff7fff",
  "f77ff7f7ffffff7g32/7f7ffffffdffdfddfdg11/ddfddffffddg26/dffdfddfdffffffdfdffdg18/dfdff",
  "fffdffdg12/dfddg164/7ff7f7ff7fff7f77ffffffff7ff7f77ff7f7ff7g27/7f77f77ffff77ffff7fffff",
  "f7ff7f77f7g21/7f7g12/7f7g150/5df5f5ff77f7ffffffdfdffdddfdfdfdfff57f7g15/5df5ffddddfd7f",
  "f7ffffffff7ffff57d5ff75d5df55f5fff5d5g10/df5f5g14/77f7ffffff5ff7ffff57ffffffff5ff7ff5f",
  "f7ffffffff7g17/5ff7g10/77ff5g13/5fff7fffff5f5fff7f7g15/5f5fffffffffdf57g153/dfffdfffff",
  "ff7f7fffff7g15/77g16/5f7fffddffdg17/7fffffff5f7ffff5ff7f55ffdg13/ddg10/75ff7g14/7fff77",
  "7fff77ffff77g28/7g13/7fff7f7fff7fffff777fff77ffff7f7g15/77fffff7g12/7g297/55fdffdfd7ff",
  "75f7ffffffffddfdfff7f7g20/55f5ffffffff5fffffdfdfffffffff7fdfff55d7g20/5fdfff77f7ffffff",
  "ffddddg152/dfffffdg18/dfdfdfdfffdg18/dfffffdfdg11/dffffffffdffdg27/ddddffdfddffffffffd",
  "dddffffffff55f5f5dff7ff555ffff5dffdf5fff5ddg23/dffffffddff5f75ffdfdg11/5ff7ffffff7f5ff",
  "f7f7g12/5f555d5g25/5fffff5f5fffff5fdfdffffff7g23/77fffffdfffdfffdfdffffff7ffff5fffffff",
  "dg28/75fdg26/dffffd5fffff55ffff5ffffd5ffffdg18/ddfffffdfffd5f7fff5ffffd5ffffdf57ffff57",
  "ffdffffff557ffdffffff557ffdf5g11/77fffffffffd7fff5df5ff5f55fffd5dffdd7fff5ddffffff7g27",
  "/dffff5dffff5fffff7fffffff75ff5dfdfffd55ffdffffffdf5fffdddfffffffffddg16/dfdffddg11/dd",
  "fffdg30/dddffddffffdffffffdffffffdffffdddffdffffffdddffdffffffdddffddfdfffffffffddg10/"]

/-- Packed bitset 18 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask18 : Nat := sunMask% [
  "f7fff7ffffff7fffff77g10/7g23/77g10/7ffff7g11/7g17/7f7g29/7g23/777g52/77f7ff7ff77ffff7g",
  "11/77ffff7ff7g48/7g14/dg11/77g25/dfddffdfffffffd5ffffdffffffdffffdfffffff5g16/dg12/7f5",
  "g163/7fffdff77f7ffd7f7ffdfffff7g17/77fdffffffffdg11/5ffff7g19/7g28/d7fdg20/dfdfffdfdff",
  "fdg40/dg12/dffffdffffffdf5ffdg23/ddfdg26/7fffffdfff7fffdd7fffdf7fffff7f7g19/dffffffdg1",
  "1/dff7g13/ddg23/dg18/7fffffffff7fff7ff5ff5ddffffdff5ffd5f7g27/7g18/7ff7g18/7ffff7g13/d",
  "fffddfdg29/dfffd7g10/d5ffffddg28/dfffffff7fffff5g15/d7ffffdg17/dddfffffdg200/7g35/7fff",
  "ff7g86/ddg52/dffdg29/dg14/dg173/7fff7f7g15/7g35/7f7fffffffff7g214/7ff7ff7g13/dfffffdff",
  "f7ff7g16/dg27/7ffffffff7g10/d7g10/dfdg29/7ffff5fffffffffdff7ffdff7g40/77g26/dg25/dg203",
  "/7g16/dffffffdg20/7fffffff5fffffffff7f57ffdg13/ddg454/7ffffffd7fff7f7g17/7g40/dg16/7g3",
  "41/7fff7fff7ff555ffff5dffff5fffffdg23/dffffffddff5g37/7g12/dfdddddg33/7fffff7g49/dffff",
  "ffff7g44/dg32/7fffff7g47/7f7g23/7g52/7ffffffdffdf55ffff5g11/dg39/dg31/57ffdg13/ddg45/d",
  "dg40/dffffdffffffdg11/dddffdfffffffdg16/dfdfffffffffddg10/"]

/-- Packed bitset 19 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask19 : Nat := sunMask% [
  "g12/7fffff7g35/77g10/7g16/7g36/7g36/7f7ff77f7g47/7g20/7g10/7g19/7f7g44/dg10/d77g28/dff",
  "dfffffffd5ffffdffffff5g29/5ff7fffffffff7f5g158/dffffffdffff77f7ffdffdfffdfdff7g17/77g1",
  "0/dffdg13/7fdg46/d5fdg20/dfdfffd7dffddg53/dffffdffffffdg28/ddg28/7fffffdfff7fffdf7fdfd",
  "fffffff7f5g19/df7g19/7g57/7f7ffffff77fff7dfdffddfffff77f7fff7g11/7g17/5g21/7fffffffddg",
  "14/7g15/dfd57g23/7ffffdfdfffd7g10/d5fffffdg42/dg15/ddg22/dddg15/d7g10/77g10/77ffff7g12",
  "/7g130/7g11/7ffff7g18/7g11/7ff7fffffff7g12/7ff7g41/7g296/7g11/7g53/7g11/7g11/7g215/dfd",
  "ffdddfffffdfff57g17/5dg10/7g11/7ffff7fddfff7dg23/dg21/7ffffff7fffffffdfffffffff7ff7g47",
  "/7g16/dg48/7g189/7g17/7g27/7fffffffdfffffffff7g19/dg12/dg442/7ffffffdffff7f7g15/7f7g82",
  "/dffffff7g10/ddg302/dg12/ddffdfdg29/dg10/dfffffffdg11/dg33/ddg27/7fffffdf5fffffffdfdg4",
  "5/dffffffff7ffff5fffffffdg28/7dg28/dfffff7fffff55ffffdg10/dg18/dg11/5g10/ddffffdfdffff",
  "fdg22/ddfffdg25/7ffffdfdffdf5dfffd5fffdf7fffffdg34/dg47/dffffffdg10/ddg16/dfdffddg11/d",
  "dg40/dg11/dg11/dg23/dddfffdg11/ddg10/"]

/-- Packed bitset 20 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask20 : Nat := sunMask% [
  "f7g10/7fffff77g10/7g23/77g10/7fffffff7ff7fffff7g17/7f7g12/7ff7g24/7ff7f7fffffff777ffff",
  "ffff7g43/77ffffffff7ffff777fff77ffff77ffff7ff7g10/77ff7g33/7g17/7ffffffff7g41/5g11/5g1",
  "2/dg16/dg12/df5g167/dg17/dg23/dg11/dg47/dg17/dg26/dffdffdg58/7fffff7g27/df5dffdg21/5ff",
  "f5fff7fdfff7fff5f7fff5f7fffff7f7g19/5g21/7g13/5fff7g39/7f7ffffff5ffff5ff5ff5dfffffdffd",
  "ff5g67/dffd7ffff7g12/7ffff5g24/dfffffffdfffd7g10/d5ffffddg42/5g15/d7ffffdf5g15/dd5fffd",
  "fdg10/7g154/7ffff7fff7f7fff7g38/7ff7ffffffff7g17/7ffff77ff7g43/7ffffffdffffdg14/ddffdg",
  "49/dffdg29/dg12/dfdg173/7fff7f77ffffffff7ff7ff7ff7g32/7f77fffffff77ffff7ffffff7ff7ffff",
  "7g36/7g153/dfff5ff7ff7g13/dfffffffff7ff7g16/dg27/5ffffffff7fffff5fffff7g10/dfff5g24/df",
  "ffffffdfffffffffdfffffdg29/dg41/dg23/dfdg170/dfffffff7f7g22/7g16/dg27/7fffffff5f7fffff",
  "ff7f57g28/7fff7g14/7fff777fff77ffff77g28/7g13/7fffff7fff7fffff7f7fff77ffff7f7g334/7fff",
  "fffd7fff7f7g15/7f7g21/7f7g33/7f7g22/dg315/57fff5fff7fffffffff7dffffdfffffdg23/dg10/5f7",
  "5g16/7ff7g14/7g12/5f5dfddg25/5fffff5f7g55/dffffffff7ffff7g39/dg32/7fffff7fffff7g41/7f7",
  "g23/7g21/7f7g28/7fff5fffffff5dffff7dg10/dg59/7fff7ffdg23/dg10/dg76/dg11/dg12/ddffdg19/",
  "dffffdfdfffffffffddg10/"]

/-- Packed bitset 21 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask21 : Nat := sunMask% [
  "fffff7ffffff7fffff7g11/7g23/77g10/7fffff7ffff7fffff7g17/7f7g15/77g26/7f7fffffff7f7ffff",
  "ffff7g44/7ffffffff7ffff777fff77ffff7fffff7g13/7fff7fff7g26/dff7g17/5ffddffff77g28/dffd",
  "ff7fffff5g11/5g12/7g16/5ff7g177/dg13/dfffdfdg35/dg33/dg11/dfdg44/d7fdfddg30/7g13/dg15/",
  "7fff7g13/7g11/7fdf5g29/5fff7f5fff7fff5f7fdfffffffff7f5g19/5g21/7g13/dfff5g48/5ffdfddfd",
  "ffdg12/5ffdg44/7g19/dffdg21/dfdg24/dfffffdfdff7d7g10/d5ffffddg42/dffffffff7ffffffdffff",
  "7fffff7g12/d5dfffdg167/7ffff7fff7f7fff7ff7fffff7fffff7ffff7g18/7ff7ffffffff7ff7fffffff",
  "7ffffff7ffff77ff7g50/dffffddfdg11/ddfddg49/dffdg29/dg12/dg170/7ffffffff7ff7ffffffff7ff",
  "7fffff7g32/7ff7ffffffff7g11/7ff7g26/7g172/dfffff7ffffffffdffdfdfffffffff5g19/dg27/7fff",
  "ffffdfff5g19/dfffdg24/7fffffffdfffffffff7ff7ff7ff7g26/7ff7g11/7ff7g47/7g172/dfffffff7g",
  "23/7g17/dg27/7fffffffdfffffffff7f5g52/77ffff77fffff7g46/7fffff7g11/7g23/77g316/dffdffd",
  "fd7ff75f7fffffffffdfdfff7f7g20/7ff7ffffffff5g23/7ff7g20/5fdfff7ff7g308/dff5f5dff7fffff",
  "ffff7dffff5ffffdg24/dg18/dg14/7g27/5f5dff7g25/dfffff5f5fffff5fdfdg45/dffffffff7ffff7ff",
  "fffffdg28/7g35/7fffff7fffff7g41/7fffff7g12/7g28/77g33/7ffdff7f5dffff7fffff7fffffdg45/7",
  "g72/dfdffddg53/dg11/dg12/ddffdfffffffdfffdffffffdddffddg23/"]

/-- Packed bitset 22 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask22 : Nat := sunMask% [
  "f99ff9999ff9919fff999ff5999ff9bfbff3ffffffd9fff5ffffff93g10/9f9ff19fdff191fff191fff599",
  "9ff1f19ff9f3fff59f9ff3d19ff191fff1ffffff999ff9919ff1ffe4f0a8eff8e1e4ffb1f5f1b0fff1afe5",
  "f0ffffffaaf4ffffffffa0f4faeceefcaff4f0efe6f0ffffffa0e6f0b9fdf9f0edf0f2eff0a0f6f8f2f7f2",
  "a0f4f1a0e4ffffffffa0e7f4ffffffccc9f8ffc1fff1f9f1c4dff4e4e5f580e1f288f9f0fffffff0c1f28a",
  "cbf88fc9f08fc3f080f9f0ffc5f09fd1f9f2eff2f2eff6c4c5f4e2e7f280e1f08fd1fff4c1f0c0c9f08080",
  "f4ceccfc81f0ff9191f1829ff0b0a1f18888fag12/8f82f2d88aff8f88f98ffaf880f8f081c4f0fffffff0",
  "81f0f0cff88f85f0c0f4f080f0f08482ffffc4ff8081f284a0fc8c88fca582ffd7d5f59f9ff5a4a1f4d488",
  "f6aef2f6ffffff848ff68f8ffe8f81f4afcafcc4f9f484c4f49d91f5f481fff48ff4c48ff4c5a4f6ffffff",
  "8c80ffc5c4f4848ff49090f099f9f98180ff9191f1809ff2a0a1f8a2a2f28ff0f0g12/a88afa9f80ff8fd2",
  "f0ccfcfd80fff09991f9fffffff4cff48884f0c4acf088e0f08494ff8080f18285f4c4c5f4c888fc9180ff",
  "919ff1c4dff5e4e5f482fff288f0f2ffffffd191f3888af88f88f89fd3f380f8f080c4f0dfd5f5f0a3fff0",
  "8ff08c84f0c88df28ae8f9c080ffa082f08081f08080f08898f99f91ffb3f3f3919ff1ffffff8080ffccf4",
  "f4ffffff808ff2888ff8ffffff8fcaf0ffffff8084f09999f1f081f0f19ff08084f0f0a5f080f0f08f80ff",
  "8082f08889ffc4d6f6ccdefcd5d7ffd5dff5c4dff4ecffffc4d6ffcff6f6ffffffc4d6f6dddffdcfd6f4ff",
  "d6f4e6fef6e6f6f6dff7f5f5d7f5ffffffccf6f4c4d6fcc6f6f4ffffffc6d6fcc4d7f5b391f9aac8f8e382",
  "ffb3b3f3a29ff0a2f1f0ffffffaff0f0ffffffa380f2ffffffef80f0afc2f0aff8f9a284f0ff91f1f281f0",
  "f28ff8a284f0e2a6f2f3e0f0e2c0ffa280f0a291f4888ff4b9f9f99180ff919ff1809ff0a0e1f080a0f29f",
  "f8f8ffffff818ff2888af88f83f1cff3f080f8f08084f49991f1f491f0f2bff28084f0ffffff80f0f0ffff",
  "ff8880f88085f0a2a2faeefeffa3aaffb3b3fba2bffaa2a3faf2affaaef2fafffffff6a2fag12/afe2fab2",
  "fbfbe6f6febbbffbf2a3faf2affab2a6fff2a6faa2e2faa2a2fff6efffbab3faffffff9b99f99191ff91d1",
  "fff19ff9b1b3f19191f3g12/93f3f3999bf9df91f9ffdff1d1f9f19195f19d99f9f191f1ff9ffd9195f1f1",
  "95f191f1f19199ff91bff19191ffccc4fc88a8f89191ff9999f981dffcb4a1f88080fa88f0f8g13/a8bf8c",
  "f90f88fe2ffa0f8f88084f89b9ff9f191fff88ff8a084f8f08ff880e0f888a2ff8880f880f1f8f888f8f8f",
  "8f9f3a2fffffffff09ff0f1f1f1f0c0f2f9f4f0fffffff0a0f3ff8af9ff80f0fffff0f4f9f1f084f4fbb3f",
  "7f083f2f5dff5f195f1f2a6f2f0e1f0f2fafff190f1f081f0ffffff98affc9fafff91bff190fff0b1aff09",
  "4aff29ffff8ffffff90aff298aff99fffff9ffff0b2fff290eff099bff1fffffff3aff2b3bff3f0ag15/90",
  "aff0f6eff4f7eef7f988f8f3b2fff391f1f3dff0f1f1f0f980faf9f0fffffffff5c4f6ff8bffffa0f0ffe2",
  "f3f9f8f9ff84f0fffffff1c3f4ffaff2f195f1f1ccf0f1e0fcf180fff1f0f0f99bf8f080f2c888faf3a2ff",
  "d991f3e0bff2f0a1f2c880f2ccf0f2fffffff191f3c88afacfc4f6cfc2f3c0f8f2f084fadf91fbf081f2f2",
  "8ff2fffffff08ff2d8f8fec088ffd088f3c081f2c0f0f0fcccfc9191ffb3b3fbffffffa0a1f28480f28cf0",
  "f0ffffff8080f6988af8afa2f2ffffff80fdf08084f0d991f1f0c9f0f08ff8c4ccf4e2a6f288e0f4ffffff",
  "8880f0c089f080f0f088f8f891f1fff7f7f7a0fff0e0f1ff84f0ff8af0f0ffffff80f0f2ffffff8ff0f2af",
  "fff291f9ff80f4f09ff3f9f2fffff1fff1c8fcf8fffffff0f0f08ff2ff80f0f088fdf88af8f08ac8f8838f",
  "ffbbbbfba2bff2aaabf8ffffff8af8f0ffffffe3aaf2ffffff8f8ff8afcaf882f8f0ffffff9f99fffa8fff",
  "f28ff0828cf2e2aeg14/8aa8f98289f28fffff9affffa3ffff91ffff9fffffa8ffff82ffff88g11/0ffff8",
  "9ffff8fffffcfffff88ffff81ffffd9fffff0fffff8ffff84ffffc0ffff88ffffc4ffff80ffff88ffff808",
  "8f0ccccfca3a2ffff91f1a09ff0a2a7f38888fa8ff0f8ffffff8c90f288faffcf80f08fc2f0g12/9991fff",
  "083f0f08ff08084f0c084f380e1f088a0ff8490f0f0c1f091c8f0feeefe9f88ff9199f1ffffffb0a9f8fff",
  "fff99f9f1ffffff908ff2ff9bf99f8cf0bfcaf090f9ff908cf0999bf9f0a9f0f08ff090fcf0f1fdf190faf",
  "09099fff088f09089f0g12/abaaffbbfbfbbabffafaebfaaaaaffaafefaffffffafaafaaaaafaafaafabfe",
  "afaeefefebbbffbbbbbfbfaabfafbaffaaaaefaeabfffaaeffaaaabffaaaafaaaabfa8180f48988fe8180f",
  "fd5d7f5819ff4f7f5f5898afe89fff4ffffff8988ff89cafc8ffff48fcaff9df8f48f84f4fffffff189f4f",
  "3aff6f5acf4c184ff81e0f48188ffffffff8181f58084f08a8df8818fffdfd5f5g13/2a3f288fcf8ffffff",
  "80b0f6ddcefc8f88f88fe2f280f9f4ffffff99dff1f889f0ff8ff29084f0g18/8080f08881f09195f1ccec",
  "fc8f84ff9195f1889ff0a0a5f0afa6f2aff6f2ffffff808cf28c9ef88ff4f08ff6f0c0fcf08084f49995f1",
  "f0c5f1f08ff0c4cfffd195f5fff5f1c4c4ff82fff0ffffff8290f0cdccfc818fff99fbf9b6fff2a1a1f080",
  "80f28ff8f8ffffffc290f288cfffcf80f08fc2f0c4fcf48084f8b9d1f1f889f8f08ff0888df8cf84f0a8e8",
  "fc9391ff88f8f888c1f0ff9ff9999ff99f9fff979ff1999ff9b5bff1b3bff399g16/99dff99f9ff1ffffff",
  "91fff1919ff1999ff1f19ffff19ff1919ffbf19ff391fff1919fff999fff99bff9"]

/-- Packed bitset 23 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask23 : Nat := sunMask% [
  "999ff9999ff9919fff919ff1999ff9bfbff1ffffff99fff1ffffff91g10/9f9ff19fdff191fff191fff199",
  "9ff1f19ff1f1fff19f9ff1d19ff191fff1ffffff919ff1919ff1afe4f0a8eff8a1e4ffb1f5f1a0fff0afe5",
  "f0ffffffa8f4ffffffffa0e4f2eceefcafe4f0afe6f0ffffffa0e4f0b9f5f1f0e5f0f0eff0a0e4f0e2e6f2",
  "a0e4f0a0e4ffffffffa0e5f0ffffff88c9f8ffc1ff91d1f1c4dff4e4e5f480c1f288f1f0fffffff0c1f288",
  "cbf88fc1f08fc3f080f9f0ffc5f09fd1f1f2eff2f2eff2c4c5f4e2e7f280e1f08fc1fff0c1f080c1f08080",
  "f0ccccfc81f0ff9191f1809ff0a0a1f08888fag12/8f80f2888aff8f88f88ffaf880f8f08084f0fffffff0",
  "81f0f08ff08f84f0c0f4f080e0f08080ffcfc4ff8081f08480f48c88fc8580ffd5d5f5959ff5a4a1f48480",
  "f6aef2f6ffffff848ff68f8afc8f80f48fcafc84f8f48484f49d91f5f481fff48ff4848ff4c484f4ffffff",
  "8480ffc4c4f4848ff48080f099f9f98180ff9191f1809ff0a0a1f0a2a2f28ff0f0g12/888af88f80ff8fc2",
  "f0ccfcfc80fff09991f1fffffff4cff48084f0c084f080e0f08080ff8080f08081f0c4c4f48888f88180ff",
  "919ff1c4dff4e4e5f480fff288f0f0ffffff9191f3888af88f88f89fd3f180f8f08084f0ddd5f5f081fff0",
  "8ff08084f0c084f088e8f88080ff8080f08081f08080f08888f89f91ffb3b3f3919ff1ffffff8080ffccf4",
  "f4ffffff808ff2888ff8ffffff8fc2f0ffffff8084f09991f1f081f0f08ff08084f0c084f080e0f08f80ff",
  "8080f08889ffc4d6f4ccdefcd5d7ffd5d7f5c4dff4ecffffc4d6ffcff6f4ffffffc4d6f6dddffdcfd6f4cf",
  "d6f4e6fef6e6f6f6ddd7f5f5d7f5ffffffc4d6f4c4d6f4c4f6f4ffffffc4d6f4c4d7f4b391f1aa88f8a380",
  "ffb3b3f3a29ff0a2f1f0ffffffaff0f0ffffffa280f2ffffffaf80f0afc2f0aff8f0a284f0bb91f1f281f0",
  "f28ff0a284f0e2a6f2a2e0f0a280ffa280f0a281f0808ff099f9f98180ff919ff1809ff0a0a1f08080f28f",
  "f8f8ffffff808ff2888af88f80f08ff2f080f8f08084f09991f1f081f0f2aff28084f0ffffff80e0f0ffff",
  "ff8080f08081f0a2a2faeeeefea3a2ffb3b3fba2bffaa2a3faa2affaaaf2faffffffa2a2fag12/afe2faa2",
  "fafae6e6febbbffbf2a3faf2affaa2a6ffe2a6faa2e2faa2a2ffe6effea2a3faffffff9999f99191ff9191",
  "ff919ff1b1b1f19191f3g12/91f1f3999bf99f91f19fdff191f9f19195f19999f9f191f1ff9ff19195f1d1",
  "95f191f1f19191ff919ff19191ffc4c4fc8888f89191ff9999f9809ff8a0a1f88080fa88f0f8g13/88af88",
  "f80f88fc2ff80f8f88084f8999ff9f191fff08ff88084f8c08ff880e0f88080ff8080f880f1f8f888f8f8f",
  "8f8f3a2fffffffff09ff0f1b1f1f080f2f8f0f0fffffff080f2ff8af8ff80f0fffff0f0f8f0f084f0fbb3f",
  "3f081f0f5dff5f195f1f2a6f2f0e0f0f0f0fff080f0f081f0ffffff98aff89fafff91bff190bff0b0aff09",
  "0aff29ffff0ffffff90aff298aff89fffff9feff0b2fff290aff099bff1fffffff2aff2b3bff3d0ag15/90",
  "aff0d4eff4f7e6f6f988f8f3a2fff191f1f19ff0f1a1f0f180f2f9f0fffffffff5c4f6ff8affff80f0ffe2",
  "f2f9f8f8ff84f0fffffff181f0ffaff2f195f1f184f0f1e0f0f180fff1f0f0f989f8c080f2c888fae3a2ff",
  "d191f3c09ff2e0a1f2c080f2c8f0f2ffffffd191f3c88afacfc4f6cfc2f2c0f8f2c084f2df91f3f081f2f0",
  "8ff2ffffffc08ff2c8e8fac080ffc080f2c081f280f0f0ccccfc9191ffb3b3f3ffffffa0a1f08080f288f0",
  "f0ffffff8080f2888af8afa2f2ffffff80f8f08084f09991f1f081f0f08ff0c4c4f4e2a6f280e0f0ffffff",
  "8080f08081f080f0f088f8f891f1fff7f7f780fff0a0f1ff80f0ff88f0f0ffffff80f0f2ffffff8ff0f0af",
  "fff291f9ff80f4f099f1f1f0fffff1fff188fcf8fffffff0f0f08ff0ff80f0f088f9f882f8f08a88f8838f",
  "ffbbbbfba2bff2aaa9f8ffffff8af8f0ffffffa2aaf2ffffff8f8ff08fcaf082f8f0ffffff9b99fff28fff",
  "f28ff0828cf0e2aeg14/8a88f88289f08fffff88ffffa3ffff91ffff8fffffa0ffff80ffff88g11/0ffff8",
  "8ffff8fffff8fffff80ffff80ffff99fffff0fffff0ffff80ffffc0ffff80ffffc4ffff80ffff80ffff808",
  "0f0ccccfca3a2ff9f91f1809ff0a2a3f28888fa8ff0f0ffffff8080f288faff8f80f08fc2f0g12/9991fff",
  "081f0f08ff08084f0c084f080e0f08080ff8080f0f081f09088f0feeefe9f88ff9199f1ffffffb0a9f0fff",
  "fff99f9f1ffffff908ff29f9bf99f88f09fcaf090f8ff908cf09999f1f089f0f08ff090fcf0d1fdf190e8f",
  "09088ff9088f09089f0g12/abaaffbbbbfbaabffaaaabfaaaaaffaafafaffffffafaafaaaaafaafaafaafe",
  "afaeefefebbbffbbbbbfbfaabfafaaffaaaaefaeaaeffaaeffaaaaaffaaaafaaaabfa8180f48988fc8180f",
  "fd5d5f5819ff4f5f5f58988fe89fff4ffffff8988fe898afc8ffff48fc2ff81f8f48f84f4fffffff181f4f",
  "18ff4f184f4c184ff81e0f48180ffffffff8181f48080f08888f8818fffd5d5f5g12/a2a2f288f8f8fffff",
  "f8080f2cccefc8f88f88fc2f080f8f0ffffff999ff1f081f0ff8ff08084f0g18/8080f08081f09195f1ccc",
  "cfc8f84ff9195f1809ff0a0a5f0afa6f2aff6f2ffffff8084f2888ef88ff4f08ff6f080fcf08084f09995f",
  "1f085f0f08ff0c4cfffd195f19ff5f1c4c4ff80fff0ffffff8080f0ccccfc818fff99f9f9a2bff2a0a1f08",
  "080f28ff8f8ffffff8080f2888fff8f80f08fc2f0c4fcf48084f09991f1f889f8f08ff0888cf8cf84f088e",
  "8f89191ff88f8f88081f09f9ff1999ff99f9fff919ff1999ff9b1bff1b3bff399g16/999ff99f9ff1fffff",
  "f91fff1919ff1999ff1f19ffff19ff1919ff1d19ff191fff1919fff919fff999ff9"]

/-- Packed bitset 24 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask24 : Nat := sunMask% [
  "f99ff9999ff9919fff919ff5999ff9bfbff3ffffffd9fff5ffffff93g10/9f9ff19fdff191fff191fff599",
  "9ff1f19ff1f3fff59f9ff3d19ff191fff1ffffff919ff9919ff1ffe4f0a8eff8e1e4ffb1f5f1b0fff1afe5",
  "f0ffffffaaf4ffffffffa0f4f2eceefcaff4f0efe6f0ffffffa0e6f0b9f5f1f0e5f0f2eff0a0f6f8f2f7f2",
  "a0f4f1a0e4ffffffffa0e7f4ffffffccc9f8ffc1fff1f1f1c4dff4e4e5f580e1f288f1f0fffffff0c1f28a",
  "cbf88fc1f08fc3f080f9f0ffc5f09fd1f1f2eff2f2eff6c4c5f4e2e7f280e1f08fd1fff4c1f0c0c1f08080",
  "f4ceccfc81f0ff9191f1829ff0b0a1f18888fag12/8f82f2d88aff8f88f98ffaf880f8f081c4f0fffffff0",
  "81f0f0cff08f85f0c0f4f080f0f08482ffffc4ff8081f284a0f48c88fca582ffd7d5f59f9ff5a4a1f4d480",
  "f6aef2f6ffffff848ff68f8ffe8f81f4afcafcc4f9f484c4f49d91f5f481fff48ff4c48ff4c5a4f6ffffff",
  "8480ffc5c4f4848ff49090f099f9f98180ff9191f1809ff2a0a1f0a2a2f28ff0f0g12/a88afa9f80ff8fd2",
  "f0ccfcfd80fff09991f1fffffff4cff48084f0c4a4f080e0f08494ff8080f18285f4c4c5f4c888fc9180ff",
  "919ff1c4dff5e4e5f482fff288f0f2ffffffd191f3888af88f88f89fd3f380f8f080c4f0dfd5f5f0a3fff0",
  "8ff08484f0c085f28ae8f9c080ffa082f08081f08080f08898f99f91ffb3f3f3919ff1ffffff8080ffccf4",
  "f4ffffff808ff2888ff8ffffff8fc2f0ffffff8084f09991f1f081f0f19ff08084f0f0a5f080f0f08f80ff",
  "8082f08889ffc4d6f6ccdefcd5d7ffd5dff5c4dff4ecffffc4d6ffcff6f6ffffffc4d6f6dddffdcfd6f4ff",
  "d6f4e6fef6e6f6f6dff7f5f5d7f5ffffffc4f6f4c4d6fcc6f6f4ffffffc6d6fcc4d7f5b391f1aac8f8e382",
  "ffb3b3f3a29ff0a2f1f0ffffffaff0f0ffffffa380f2ffffffef80f0afc2f0aff8f1a284f0ff91f1f281f0",
  "f28ff0a284f0e2a6f2f3e0f0e2c0ffa280f0a291f4808ff4b9f9f99180ff919ff1809ff0a0e1f080a0f29f",
  "f8f8ffffff818ff2888af88f83f1cff3f080f8f08084f49991f1f491f0f2bff28084f0ffffff80f0f0ffff",
  "ff8080f88085f0a2a2faeefeffa3a2ffb3b3fba2bffaa2a3faf2affaaef2fafffffff6a2fag12/afe2fab2",
  "fbfbe6f6febbbffbf2a3faf2affab2a6fff2a6faa2e2faa2a2fff6efffb2b3faffffff9b99f99191ff91d1",
  "fff19ff1b1b3f19191f3g12/93f3f3999bf9df91f1ffdff1d1f9f19195f19d99f9f191f1ff9ff59195f1f1",
  "95f191f1f19191ff91bff19191ffc4c4fc88a8f89191ff9999f981dffcb4a1f88080fa88f0f8g13/a8bf8c",
  "f90f88fe2ffa0f8f88084f89b9ff9f191fff88ff8a084f8f08ff880e0f880a2ff8080f880f1f8f888f8f8f",
  "8f9f3a2fffffffff09ff0f1f1f1f0c0f2f9f4f0fffffff0a0f3ff8af9ff80f0fffff0f4f9f1f084f4fbb3f",
  "7f083f2f5dff5f195f1f2a6f2f0e1f0f2f2fff190f1f081f0ffffff98affc9fafff91bff190fff0b1aff09",
  "4aff29ffff0ffffff90aff298aff99fffff9ffff0b2fff290eff099bff1fffffff3aff2b3bff3f0ag15/90",
  "aff0f6eff4f7e6f7f988f8f3b2fff391f1f3dff0f1f1f0f180f2f9f0fffffffff5c4f6ff8bffffa0f0ffe2",
  "f3f9f8f9ff84f0fffffff1c3f4ffaff2f195f1f1c4f0f1e0fcf180fff1f0f0f99bf8f080f2c888faf3a2ff",
  "d191f3e0bff2f0a1f2c080f2ccf0f2fffffff191f3c88afacfc4f6cfc2f3c0f8f2f084f2df91f3f081f2f2",
  "8ff2fffffff08ff2d8f8fec080ffd080f3c081f2c0f0f0fcccfc9191ffb3b3f3ffffffa0a1f28480f28cf0",
  "f0ffffff8080f6988af8afa2f2ffffff80fdf08084f0d991f1f0c1f0f08ff8c4c4f4e2a6f280e0f4ffffff",
  "8080f0c081f080f0f088f8f891f1fff7f7f7a0fff0e0f1ff84f0ff8af0f0ffffff80f0f2ffffff8ff0f2af",
  "fff291f9ff80f4f09ff3f1f2fffff1fff1c8fcf8fffffff0f0f08ff2ff80f0f088fdf882f8f08ac8f8838f",
  "ffbbbbfba2bff2aaabf8ffffff8af8f0ffffffe3aaf2ffffff8f8ff0afcaf082f8f0ffffff9f99fff28fff",
  "f28ff0828cf2e2aeg14/8aa8f98289f28fffff9affffa3ffff91ffff9fffffa8ffff82ffff88g11/0ffff8",
  "9ffff8fffffcfffff88ffff81ffffd9fffff0fffff8ffff84ffffc0ffff80ffffc4ffff80ffff80ffff808",
  "0f0ccccfca3a2ffff91f1a09ff0a2a7f38888fa8ff0f0ffffff8490f288faffcf80f08fc2f0g12/9991fff",
  "083f0f08ff08084f0c084f380e1f080a0ff8490f0f0c1f091c8f0feeefe9f88ff9199f1ffffffb0a9f0fff",
  "fff99f9f1ffffff908ff2ff9bf99f8cf0bfcaf090f9ff908cf0999bf9f0a9f0f08ff090fcf0f1fdf190faf",
  "09099fff088f09089f0g12/abaaffbbfbfbbabffafaebfaaaaaffaafefaffffffafaafaaaaafaafaafabfe",
  "afaeefefebbbffbbbbbfbfaabfafbaffaaaaefaeabfffaaeffaaaabffaaaafaaaabfa8180f48988fe8180f",
  "fd5d7f5819ff4f7f5f5898afe89fff4ffffff8988ff89cafc8ffff48fc2ff95f8f48f84f4fffffff181f4f",
  "3aff6f5a4f4c184ff81e0f48180ffffffff8181f58084f08a8df8818fffdfd5f5g13/2a3f288fcf8ffffff",
  "80b0f6ddcefc8f88f88fe2f280f9f4ffffff99dff1f081f0ff8ff29084f0g18/8080f08081f09195f1ccec",
  "fc8f84ff9195f1809ff0a0a5f0afa6f2aff6f2ffffff8084f28c9ef88ff4f08ff6f0c0fcf08084f49995f1",
  "f0c5f1f08ff0c4cfffd195f5fff5f1c4c4ff82fff0ffffff8290f0cdccfc818fff99fbf9b6fff2a1a1f080",
  "80f28ff8f8ffffffc290f288cfffcf80f08fc2f0c4fcf48084f0b9d1f1f889f8f08ff0888df8cf84f0a8e8",
  "fc9391ff88f8f880c1f0ff9ff1999ff99f9fff979ff1999ff9b5bff1b3bff399g16/99dff99f9ff1ffffff",
  "91fff1919ff1999ff1f19ffff19ff1919ffbf19ff391fff1919fff999fff99bff9"]

/-- Packed bitset 25 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask25 : Nat := sunMask% [
  "ffffffffdffdg12/dfdg44/ddfdffdfffff5fffffddg23/dffffddffff7g26/effdffe7fffff7f5fffffff",
  "ff7f5g29/dfff7f5ffe7f7g11/dg11/7g21/7f7g17/7ffffffffeg12/dfddfdffffff5fdg21/dffdfdffdf",
  "fcdffdfc7ffdffffdffefffdg29/dff7fffff7ffffc5fdffdffffff5ffffddfdffffffdfddg11/5f5dfddg",
  "17/7f7dfffffffddfdfffffddffffdfffffdg30/dff5f7fff7g10/dff7fff5g14/dff5f7dffffffffdf7dg",
  "17/dffff6dffffffffdfefffffedffff7fffffedffffffff5g19/efffffffff7ffffffffdffff7g11/dffe",
  "fffffdff5ffdg41/dfffffdffffffffdfffffdg29/cffeg11/cff5ffdg11/effcffeffffffff5dfdffffff",
  "ff4g18/dfffffdfdfffffdffedfdff7dffff5g30/dffffedfefffffefffffeffffffff7fffdffffddfddg1",
  "0/7g14/ddg19/7dfdfffffffffdg26/df7g15/dfddff5f7fff7g10/ddg13/edg10/7ffdfffffffffdfdg15",
  "/dffff7ffdffdfffff6ffdff4g11/edg10/7g12/dffffcfffff7ffffffdffffcffdff7ffffffffeffeffef",
  "fffffff7g11/6g23/6ffffffffeffeg29/7g17/effeffeg32/efffdfdffdffdg27/dffff6ffffffffc7f7f",
  "ff7f6dffff5ffeffcfff7g29/7ffffffffdfc7fcdff7f7g35/eg23/eg29/eg29/eg171/7ffffeffeg21/7f",
  "eg50/eg12/7g28/e7ffffeffefff7g13/dfff7g17/5f5g29/dfff5f5fffff5fffff5fffffdfff7fffff7f7",
  "g35/5fff5g20/dffffddg11/dg22/7g23/7fffffdg47/7fffff7ffffffffcdg10/d5ffffdg30/5g11/dfff",
  "ff7g10/eg48/5ffffdffffff5g11/7fffff5g11/7g26/dffffffff5fffff7ffdg11/dff7fffff7g35/dffd",
  "ff5g13/cg23/6g23/7ffdg20/5g17/7g17/effeffeffffffffcg20/eg59/efffffeg11/eg35/eg11/effff",
  "fffffdfffffdffdfeg20/dg23/effffffffcffcffcffcdffffdg48/dfedfddfdg150/dffffcdfcffe7g17/",
  "7f7fffdg17/5f6g14/d7f5g21/7f7g20/edfeffe7ffffd7f4fff5f7ffffffffeffeffffffffddfdg11/eg2",
  "6/dfffffedfcffcffedg10/edffffffffdg20/dffffeffffffffcdfcdg152/dfffffdffdfffffdfdffdffd",
  "ffffffffddfdg21/dfdffffffffedfdfffdffffdfffffcg30/dffffeg12/dfddfffff5ffffcdffffffffdf",
  "ddg35/dffdfdg12/7g14/dg47/dfd5g13/dg42/dfffffdffffdffffffdfffffdg10/dg24/dffffdg32/cff",
  "fffffffdg17/dfdg15/dfffffdfdfffffffffdfffffdg35/dfffffffefffffffffdfffffdg13/dffddffff",
  "fdfdff5dfdg33/dffffdfffff5ffffffdffffdfffffdg30/dffff7ffffffdfdfffdfffff"]

/-- Packed bitset 26 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask26 : Nat := sunMask% [
  "g83/7g74/e7fffffff7g45/7f7ffeg26/7g21/7g143/7fffff7fffff7g211/eg11/efffffefffff7g35/ef",
  "ffffffff7g28/eg104/effeg11/eg17/effeffeffffffff7g11/eg41/7g41/effefffffefffffeg164/eg1",
  "1/7g47/6fffff6g23/7g17/eg17/eg20/effffffff7g35/7ffffffffeg32/7g20/eg35/eg44/6ffffffffe",
  "ff7g11/7g119/eg59/eg171/7ffffeffeg23/eg63/7g29/7ffffeffeg209/7g23/7g53/7g14/eg290/eg23",
  "/eg47/7g17/7g17/eg95/efffffeg59/eg65/effffffffeffefffffeg56/eg161/efffffe7g59/7g52/e7g",
  "25/eg56/efffffeffeg56/eg224/eg75/7ffffeg567/"]

/-- Packed bitset 27 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask27 : Nat := sunMask% [
  "g83/7g68/effffff7g53/7ffffe7g47/7g143/7fffff7fffff7g155/7g55/7g17/efffff7g59/7g122/eg1",
  "4/7g17/eg23/eg41/7fffff7g227/7g53/7g23/7g35/efffff7g59/7ffffffffeg32/7g20/eg80/7ffffff",
  "ffe7fffff7fffffff7g39/7g10/e7fefff7f7g35/eg255/7ffffeffeg23/eg63/7g28/e7ffffeffeg21/7g",
  "61/7g23/7g101/7g23/7g53/7g153/7g11/7g125/7g13/eg89/7g119/eg59/eg74/effffffffeg56/eg161",
  "/effefff7g41/7g70/e7fffff7g16/effeg23/eg32/efffffeffeg56/eg300/7g137/7g313/7g120/"]

/-- Packed bitset 28 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask28 : Nat := sunMask% [
  "g83/7g68/efffffe7fffffff7g45/7ffffeff7g23/7g21/7g28/eg59/effffff7g10/eg36/7fffff7ffffe",
  "7g155/7g19/7g11/7g41/efffff7fffffefffffffff7g19/efffffffff7g28/effffffff7g95/effeg11/e",
  "ff7g17/eg11/7g11/6g41/7g41/eg47/7g77/7g21/7fffff7g37/7g53/6g11/eg11/7g17/eg17/eg20/eg5",
  "3/eg53/eg35/eg53/e7fffffff6fffff7ffeffefff7g29/7g10/e7feg95/eg29/eg171/7ffffeffeg21/7f",
  "eg50/eg12/7g34/effeg233/7g53/7g14/eg77/eg60/7g11/7g17/7g35/7fffff7g17/7g151/7g32/eg86/",
  "eg11/eg47/eg80/effeg56/eg161/effffff7g17/7g41/7g46/efffffe7g22/effeg23/eg32/efffffeffe",
  "g56/eg242/eg57/7ffffeg287/eg113/eg165/"]

/-- Packed bitset 29 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask29 : Nat := sunMask% [
  "g83/7g68/effffff7fffff7g47/7ffffe7g47/7g143/7fffff7fffff7g155/7g17/7f7g53/efffff7g59/7",
  "g122/eg14/7g17/eg11/7g11/eg41/7fffff7g227/7g53/6g23/7g23/7g11/efffff7g68/eg53/eg89/e7f",
  "ffffff6fffff7g39/7g10/e7fefff7f7g35/eg255/7ffffeffeg23/eg63/7g28/e7ffffeffefff7g229/7g",
  "53/7fffff7g57/7g77/7g11/7g11/7fffff7g53/7g17/7g47/7g103/7g32/eg134/eg86/effffffffeg56/",
  "eg161/effefff7g41/7g70/e7g22/effeg23/eg32/efffffeffeg47/effffffffeffeg275/eg21/7ffffeg",
  "66/7g65/7g154/eg279/"]

/-- Packed bitset 30 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask30 : Nat := sunMask% [
  "g47/7g29/7fffff7g68/effeeff7fffff7g13/eg18/eg14/7ffefe7feg42/eff7g14/efeffeg29/7g27/7f",
  "7g23/7g39/7f7fff7fffff7f7fffff7g147/7fffffffefffffffff7f7fffff7g17/6g11/7fffffffff7g13",
  "/7g59/6g12/eg16/7efeffeffffffeffff6g12/eg17/eg35/efffffefeg14/7efefffeg10/eg17/7effffe",
  "g11/7g12/eg16/7effff7g42/eg11/effffeg144/eg22/7effff6eg11/eg11/eg22/6eg35/eg10/7g11/ee",
  "ffff7fff7ffffffffeg11/effff7eg11/eg11/eff7f7ffffffffe7ffffffffeg35/efffffffe7f7eg11/ef",
  "f7g25/7fffffeg17/effffffefeff7ffffffffe7ffeff7f6effff7g39/7g10/e7feeff7f6efefffffffffe",
  "g16/eefeffeg20/eg63/efeffeffeg14/eg146/efffffeffeg17/effeffeg11/eg80/efffffeffeg21/7g4",
  "1/7g19/7g21/7g37/7fff7g25/7fffff7g29/7g17/7fffff7g53/7fffff7ffeg12/7g13/6fffffeg20/e7f",
  "7g62/e7feffeffffff7f6fffffffff7g11/7fffff7f7fffff7g17/7g11/7g12/eff7ffeg47/eg10/7g14/e",
  "ffeg20/eg14/6ffffffffeg68/7g29/eg65/eg47/eg17/eg29/eefeffeg20/eg11/efffefeffeeg35/eg19",
  "/efffefefffeg11/eg17/eg11/eg29/efffffeg59/eg13/effefff7ffffffffeffffeffefffffffffeg11/",
  "eff7g11/7g44/eg13/e7fffff7g10/efffffeffeg56/efffffeffeg47/effffffffeffeg150/efefffffef",
  "feeg11/effffeg12/effffeg12/eg11/efeg47/effeeg13/efffefe7ffffeffeeg41/effff7ffffffffeff",
  "fefe7f7effff7g54/eff7f6g311/7g59/7g41/7g18/"]

/-- Packed bitset 31 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask31 : Nat := sunMask% [
  "g83/7g68/effefff7fffff7g13/eg33/7ffffe7g47/7g77/7f7g23/7g39/7fffff7fffff7f7g153/7g17/7",
  "f7g35/7g23/7g182/eg14/7g17/eg23/eg41/7fffff7g227/7g53/7g125/7ffffffffeg53/eg80/7ffffff",
  "fff7fffff7g47/7g11/7fffff7g37/eg254/efffffeffeg23/eg92/efffffeffeg21/7g61/7g21/7g41/7g",
  "61/7g23/7g53/7ffffffffeg32/eg20/e7f7g62/efffffeffffff7fefffffffff7g11/7fffff7g53/7g79/",
  "eg143/eg188/eg11/effffffffeg56/eg161/effefff7g41/7g70/e7fffff7g10/efffffeg59/efffffeff",
  "eg56/effeg296/e7g137/7g313/7g120/"]

/-- Packed bitset 32 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask32 : Nat := sunMask% [
  "g83/7g81/7g47/7ffffe7g47/7g77/7g233/7g65/7g116/eg17/eg17/eg41/eg16/7ffffffeg59/eg16/7f",
  "ffff7g42/eg184/7eg17/eg11/eg22/7eg46/7g30/eg11/eg17/eg11/eff7f7ffffffffe7ffffffffeg43/",
  "e7g17/7g146/efefffffffffeg115/eg161/eg125/efffffeg66/7g19/7g63/7g61/7g23/7g53/7fffffff",
  "feg53/e7f7g62/e7ffffeg38/7g35/7g12/efffffeg47/eg10/7g131/7g218/eg11/efffefefffeg55/eff",
  "fffffffeg11/eg29/eg35/eg89/eg17/eg11/eg73/eg17/eg65/eg65/eg153/eg11/eg11/eg35/eg11/eg5",
  "3/eg17/eff7ffffffffeg41/eg17/eff7ffeg62/7g313/7g59/7g60/"]

/-- Packed bitset 33 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask33 : Nat := sunMask% [
  "g77/7fffff7g81/7g13/eg33/7ffffe7feg45/7g77/7g71/7fffff7g155/7g17/7f7g35/7g23/7g89/7fff",
  "ffeg86/eg14/7g41/eg41/7fffff7g227/7fffff6g47/6g47/7g11/eg74/eg53/eg194/efffffeg254/eg2",
  "6/eg98/efffffeffeg179/7g29/7g17/7fffff7g53/7ffffffffeg26/6fffffeg21/7f7g62/e7feg11/6g2",
  "06/eg212/eg47/eg26/eg11/efffffeffeg56/eg281/eg17/eg65/efffffeffeg47/effffffffeffeg179/",
  "eg95/eg21/7g55/7g15/7fffffff7g57/7g313/7g120/"]

/-- Packed bitset 34 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask34 : Nat := sunMask% [
  "g47/7g29/7fffff7g81/7g47/7ffffe7g47/7g16/eg60/7g77/7g175/7fffff7g29/7g96/eg16/7eg11/ef",
  "fff7g12/eg17/eg41/eg16/7efffffeg29/eg16/7g12/eg16/7fffff7g42/eg11/eg149/eg22/7g18/eg11",
  "/eg22/7g47/7g30/eg11/effff7g12/eg11/effff7ffffffffefffffffffeg43/eff7eg11/eg149/efeg27",
  "/efeg87/efefffffeg161/eg29/eg95/efffffeg176/7fffff7g29/7g77/7ffffffffeg54/7f7g62/e7fff",
  "feffffffff7g29/7fffff7g17/7g11/7g77/7g38/eg14/7g272/eg23/eg11/efffffeg59/efffffefffeg1",
  "1/eg29/eg95/eg37/efffffffffeg11/eg73/eg17/eg65/eg65/eg153/eg11/eg11/eg17/eg17/eg11/eg5",
  "3/eg29/eg41/effff7g12/efffffeg59/eg316/7g59/7g60/"]

/-- Packed bitset 35 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask35 : Nat := sunMask% [
  "g13/7ffffdddffddddffdg24/d7g10/dfdfffffdff7fffff5ffffffdddffdf5dffdf7g12/dff5g27/6f7ee",
  "effff7e6fff7f7fffffff7g25/6f7ffeeeefffff6ffefeeffffffffe6eef7fffffff6eff7ffeg10/6fff7f",
  "6f6f7g12/e6e7ffffffffccfffdfff7ffffffffc6fffde5f5fdg30/cffdffefffffdffdfdffffffdffffdf",
  "ffffff6g13/7ffc6f7ffcff5ffffffffe6g149/efcffdefefefdfeffffffffdffffffdfdfeddfdg14/deg1",
  "0/dffdfffffefefffdfedcfcfeddfdfffefffffdg10/ddfcffffffffdffcfffffffffefffefffcf4ddfffd",
  "cdfcffd5fdfdccfff6effdfeg24/eefefffffcffeffef4cffcfde5ffffddfdfdfffffff6g10/c4fcf5eefe",
  "ffcffcffffffffe6fff6fff5f5cceefcf7e6fff5fffdd4fff5effdf4g18/d5f5ffeeeeffcfecfffffff7ff",
  "fcf4ccecfffff5f5fcfffff6efffffffffcdeff7deeeffcff6g17/dfddddffddg24/dddg14/ddg21/dffff",
  "fffdddfffddffdfdddfdg15/dfddfffffffddg14/eeffffdddffdd5g10/c5dff4edffffdfdg15/ccg10/cf",
  "dfffffdff4effff6ffffffdffff5f7dff5g12/c4dffdd7g17/6fff7ffffffefffffe7cg11/dfffe7g22/e7",
  "g10/efcfffffffffefffffffcg16/6efffffffffe6efffffefffefdfffffffffe6fffffffff7ffffffffee",
  "ffffffffeffff6eff7f6fffff7g12/eg11/efe7fffffff6effef6efeef6fff7f7g27/6f6g12/efe7f6eefe",
  "ffeeg13/7ffe6fffee7f7fef7g17/6f6g14/effefeffffffe6fefefffffffefffef6g11/6f6ffe6f6ffeg1",
  "4/7g149/6ffefeefefff7ffffffffeffffefff7fefff7g22/eg15/effffeefeeg16/eg15/efeefeffe6fff",
  "fffffeff7feg156/dfffffd5fffdfdfff5fdfff5d5fff7g12/d5g21/5fffff7d5fff5ddfff5fffffff7g11",
  "/5g23/7fffffffeffffcg10/7d7fff7dffff5f7fffdg17/5f6g11/7g11/effffcefffffffff5cfffffeg10",
  "/7eefff5fffffff6g17/5ffdffffff7f7ffdff5fff6fffff7f7ffdff5g21/effffdff5ffefffffcffdfff6",
  "fdffdff5fffffdg26/cffdffffffffe6f7fffffff4fdfffcf5fffff7g17/5dff7g13/5g39/5f5cff4f5cg1",
  "6/dg17/7eff6fffffffffefef7fffff7fffff6fff6g25/6feg11/efffffff7fffffff6fef6fffffff6g25/",
  "ef6g13/efffeeefcfecedefdg13/efffeeg23/effeffffffffcfcfffefcefccffcfcffffffdfddfffecfff",
  "fedfffffffffeeeeg20/eeeffeeffffffeffffe7g41/6ffffefffffefffffeg11/e7g11/6fffffeg10/e6f",
  "fffeg17/eeffffeffefecdcefcf7f7ffffffffe5dffdf7f7ffdg17/cdf4ffffffffcfc4ffefeefcg15/7ff",
  "f5cffdf5dfffffffffc5ccffc5e7fecfe4g11/7fffffefcfeeefedfecfffdddg13/eg32/efffffcefcdfff",
  "ffdcfcfdfffffffcedfcf4dg15/d4fffedffdfffffffff6effeg144/effcfccfeefecdceffdddffdeddffc",
  "fffdffdddg15/edfcffefeeffffffffefeeffdffcfcffccfcfffffffdcdfcffeg10/dddffcdeefecfccfff",
  "fffffefefffffffffcfeffcc5efffdff5fdg30/e7f6ffffefffcfecffeffeffeffdf4ffffffddfffdfdedf",
  "cffeg33/efe7f7ffffffddfffddff5ffd5f5ffdffffdfff5fdfff7g14/ddfdffffffffdff5fffffffddffd",
  "fdf5fdfdddf5fdf5fdfdf5g10/d5f5fdfff7ffdff5g14/eeffffddcefff5cfffddfffff6fffffdfdffdffd",
  "g14/e6feffeeeffffffcg14/cfccfffddffffcddfff5cfffffffffcfcfffeceeffdfddffffffffeeefffff",
  "ffffdddffddfdfffdfdffdddg40/dg11/dffffdffffffdddffdfddffffddg10/ddfffddffffffdg15/"]

/-- Packed bitset 36 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask36 : Nat := sunMask% [
  "g24/ddg28/dg11/dg10/7fffff7ffffffddfffff5g21/dg37/7f7fff7f7g47/7g19/7fffffff7fff7g19/7",
  "f7g27/dfffdg12/dg10/dg30/dffdffffffffdffffdffffffdg29/dff7g167/dg20/dg11/dg29/dffdg15/",
  "dffffddfdg20/dffdg31/dfdfffdfdfffff5fffdfdg57/dfdfffffdg27/dg29/5fdfffdf7fffff5fffdd5f",
  "ffffffff5g18/d5g21/7fffff7g30/dfffffdg26/dfdfddffdg25/dddg15/dg29/ddffffdfffffdg19/dfd",
  "dg30/ddfffd5g10/d5fffffdffffdfdg35/dff7fffff7ffffffdffffff7fff7g12/dg60/7g23/7g157/7ff",
  "fffff7g11/7fff7g29/7g311/7g29/7g272/dffffdfdg28/dg28/7fdfff7ddg60/dg48/7g11/7g16/dg60/",
  "5fffffffff7f7ffdff5fff7fffff7f7g32/dff5ffffffffdg70/dfffffdg43/5g41/5fff7g19/dg462/dff",
  "ff7f7g15/7f7g23/5g11/7g27/5g19/dg31/dg14/ddg52/dffddffffffdg205/dfdg12/dddffdfdg10/ddd",
  "g16/dg22/dffffdffdg10/dg22/ddg33/df5fffffff5fdg31/7g27/5fffffffdg59/dfffdffffffd5ffffd",
  "g10/dg18/ddg10/dg10/ddffffdfdg28/dffffdg31/ddffff7ffffddfffff7g10/dg49/dg10/dg16/dffff",
  "ffdg29/ddffddg11/ddg40/dg11/dffffdg36/dg23/"]

/-- Packed bitset 37 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask37 : Nat := sunMask% [
  "g23/dg53/7fffff5ffffffdg28/5g45/7g47/7ffefeg48/7g53/7g83/7g11/7g161/dg20/dg11/dg17/dg1",
  "4/dfffffffefffffefffffedffdg20/dffdg11/dg38/eg35/eg17/effffdg35/5eg53/effff4g18/dfffff",
  "eg16/7fffff4g30/dffff7g36/dg25/ddg14/dg62/dfddffffffffdg14/eg11/dg13/dfffefffffdfdg15/",
  "dg19/dff4eg11/dg10/7g12/dffffddg35/eg17/eg23/eg13/efffffffffeg43/eg75/eg13/e7fffffff6e",
  "ffff6effff6fff7g29/7g17/7g32/effffeg36/eg11/effffeg11/eg18/eg170/7g29/7g49/eg44/e7g170",
  "/dg10/dg30/dg22/7fffff7dffff5dg73/dg36/7g11/7g77/dg14/dffdg14/dg32/dffefffffcg11/dffdf",
  "ffffdg145/6g131/eg35/eg18/effdg26/eg37/cfffffcffccffffcg60/eg11/eg47/eg11/eg47/eg47/ef",
  "dg27/eg13/effffffffdg50/eg27/dfffffffdg14/eg32/efffffcffcdfffffdffffdg11/eg18/dffffeg1",
  "62/effdffffffffdfffffdfdffdefdfffffffffdfdg15/effdffeg11/efefffdffffcfffffdg11/eg20/ef",
  "feffddg26/cfffffdff5fdg30/eg17/efffffeffff7ffffffdg50/7g14/dg41/dg22/ddg35/dffffdg42/d",
  "g41/eg23/eg29/dfffffefefffffdg33/dfdffddg53/dffffdg36/dg23/"]

/-- Packed bitset 38 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask38 : Nat := sunMask% [
  "g25/dg29/7g18/dff7fffff7fffffffddffff5fffff7g15/5g27/7f7g13/7f7g33/7g13/7g15/7fff7ffff",
  "fff7fff7g13/7fff7fff7g27/dg16/dffffff5g34/dffdffffffffdg11/dg12/7g13/7ffdg170/dfffffff",
  "ffdg55/dg21/dfdfffffffffdg11/dfdg29/df5fdfffdddfdg53/dfffffffdfffffff7g17/7g10/dffdf5g",
  "29/5fdfffdfffffff5fffdg11/5g18/d5g21/7fffff7g11/5fffffff7g10/ddfff7dg26/dfdfddffdg42/d",
  "dg35/ddffdfdg19/dfdg32/dfffdg11/d5fffffdg34/dfffffffdffffffff7ffffffdffff7f7fff7g12/d5",
  "dfffdg54/7g23/7g59/7g33/7g27/7f7g33/7fffffff7g11/7fff7f7g73/7g29/7f7g45/7g11/7f7fffff7",
  "g167/7g29/7fffff7g271/dg11/5g19/dg21/dfffff7fffff7fdfff5g56/dg10/7f7fffffffff5f7g21/5f",
  "7g11/7g27/7g195/dfffffdg25/7g17/5g41/5fff7f5dg58/7fffff7g29/7g21/7fffffff7fff7fffffff7",
  "g341/dg17/dfffff7f7g20/ddf5g11/7g23/7g20/d5ffffdff7g25/dffffffdffffffddg53/dffddg24/7g",
  "187/dfdg12/dfdffffdg29/dfdg39/dg17/dddffdg34/dfdfffffff5fdg31/7f7g11/dg13/7fffffffdg59",
  "/dfffddg11/dg10/dg18/ddg10/dg10/ddffffdf7ffffddfffdf7g16/d5fffdg31/ddffffddfffddfffff7",
  "g65/ddffffdg53/ddffddg53/dg11/dg11/dfdffdfffffffddg10/ddfffdg23/"]

/-- Packed bitset 39 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask39 : Nat := sunMask% [
  "g19/dfffdg53/7fffff7ffffffddg27/5g27/eg10/eefff7f7g33/6g13/7ffefeefffffffff6g18/eg18/7",
  "g14/e6e7g33/7f7g35/dffffffffdffdfdffffffdg26/7ffdffffffffdg159/eg11/dg41/eg21/eg11/eg5",
  "3/efffcf5ffffffedfcffffffffeefff6fffffeg24/eefefffffcffeffefeeffffdf5g33/5effefffffcff",
  "ffffffe6fff6fffdf5g13/7g10/effff7g18/d7ffffeefefffffcg11/cf5ccfcfffff5g25/7fffffffff6g",
  "52/ddg14/dg31/ddg13/dg15/dfddffffffffdg14/eeg10/ddg11/dfff6efffffdg17/ccg12/dfffffdffe",
  "effff7ffffffdg23/dfffffdg18/6fff7g14/dg16/7g23/7g30/dg16/eg24/dg10/6fffffffff7ffffffff",
  "eeffffffffeffff6g11/7g26/e7fffffff6effef6effff6fff7g29/6g16/e7f6g291/6g29/7g53/eg16/eg",
  "23/eg178/5fffdg31/dg29/5fffffdg47/7fffffffeg15/7dg10/7f7g21/5g13/7g11/effffdeg16/eg24/",
  "6g75/eg23/6g53/6fffffffff7g13/7g35/5g45/cfdcg34/7fff7g19/7fffffefff7g25/6g21/7fffffff7",
  "fff7g33/eg15/efffeg313/dfffff7f7g20/edg13/cg23/7g23/cffeffffffff4g11/7g14/dfeeg19/eg32",
  "/efffffcefedfffffdcfeg15/eg16/dg18/6effeg144/effcfdg12/dfdffdedfffcffffffdfdg15/edffff",
  "effeffffffffefeeffdffcfcg17/cg15/dffffeeffffccffffffffefeg57/eg14/dffeffeffeffff7fffff",
  "ffdg46/eff7g14/dffdfffff7ffdffffdfff7g20/ddg21/ddffdfdf7ffffdff5fffffffffdg10/dff7fdff",
  "fffffff5g32/ddg34/e7g13/cg14/cfdcfffdg11/dcfffffffffdfffffefeeffffddg10/eg147/"]

/-- Packed bitset 40 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask40 : Nat := sunMask% [
  "fdg11/dfffffdfffdffffffbg12/dfff5g24/bffff7b5fff5b7g33/5g13/dfffff7g16/efffffb7f7ffbff",
  "fffbff7g21/7g13/7ffefeg10/7ffffbg13/efffeg11/aff7fff7e7ffffffffa7eg28/7fffff7f7fffffff",
  "fbg12/7f3fffffbfffffbfffffbfff7g37/7ffb7fffffff7fff7f7fffffbg147/ceg10/dg12/dffdffffff",
  "ffdffffeg11/cffffffeffeffffffffcffcfdfffeffdffcg20/cffcg14/cg10/dcffcfff5ffffffffeffdf",
  "fffffffa7ffffbff3feffffffeffff5g12/ecfffefff1ffbffbffedfdfdb5ffffbff7g14/ecfdfefffff5e",
  "ef3f6f4f7fffff1f7a6fffcecg17/7g10/effff6bffff7acfff7g12/acfffeg11/7f5fff6ecfffffffff7g",
  "12/ecfffefffff7fffffff4fffff4g10/eebbg11/dffffffffbf9g11/ddffeefffdffffffafffffafaffcf",
  "fffffbfcbffffffffee9dfcbfbfffffdbfdfffffffefdfcfffdfdaffbfcffedfffecffebef9ffecdg10/dg",
  "11/5dff4efffffffdfffeffff7ffffffe4dg11/dfffffdff4e7g15/7ffdg10/cfffcfffffdf7fff5ffffff",
  "f6fffff6ffffff9fffffffffeg11/efbffff7g10/eg11/e7g12/efffefdfffeffffff69g16/e8fffeecg10",
  "/7effff6cffff7bfffe69g22/7bff7e6fff6fffffff7fff7g14/bg11/e3fffffff6e7fbf6efbff6ffb7f7f",
  "ff7fffebfffeeefffffffffe6f3f6ffffffffa3fef6f7fefeabg21/ebffeefeffeffffffbg12/eabg14/af",
  "fbffbffbffeefffebfbffffffbfffefffffeefffffffffaeeffeffefffffffffbfbbg27/5dfffb7f3f7bff",
  "df7g12/b7f3fffdfbg13/7g31/dddfffffff7b5f3f7f7dffff5g11/ce5fffffffffdfdffffddfdb5fffcb7",
  "a3fff7fdffbdfffdg13/eabfcffd9ffbfefffbffffcb7bffebfffffffd1fffccffffccffdffffffb5fbfdf",
  "ee7fffc83feb4g167/5fff5fefff6f7fff7b7ffffbffffdfffffff6g16/bffff6f7fff6b4fff4bffff7g41",
  "/6f6fffcffeg16/79dfdf7fff4f7f3f6g19/5f5ffffabffffe5fffffffffdf9ffff9dfdffffffffd7fdffe",
  "g12/df5f5e3fcf7e7fff5fff6ffdbfcffdbg17/df7f7bff7ffbbfffffff7fffff7fffffff799ffffbffeff",
  "ddffffdbfffffdfef69dfeffbffffffdfffedg16/efbfffffffff699fff6b9fefdg11/dfdfff7b7fffffff",
  "ff7a3fffffffffdfff5fffffff589fffdfffffff3fffffffff5fdg16/dbfdfd9ffffdfdfcfffffffdf3f5f",
  "fffffff81fffffffffeg17/7f7f7b6fff7fff3ffffffffbefff5ffffffb5f3g14/bffff7b5fbfff5fff5ff",
  "f7fffffffffdfffffcfffcfffffffff3f4fffffff6f3ffbcfffcfff9g16/bg11/ebfefffffffeg12/ag11/",
  "cfffffcffcfffffcg14/dg10/ecdfeg19/eedfff6abffeg11/effffff7g17/7ffffeg12/6ffffeg11/eg11",
  "/eg23/eeg17/6g10/eeg24/9ffdb59ffdb7afffbfdfffeg11/ad9g11/dfffffdffdg12/bfbfffffdffdfd8",
  "ffffdcffcg13/deg10/ddffdfdcg15/bg11/bfabfeffffffbg25/cfffbfcbfefdffffbc9g12/bfffefffff",
  "cfffeffffffbcfffffefffffcaffebc8ffeg144/edcdffffffffeffdffffdffdeddffcffffffffdfffedff",
  "fdffffffedddffedeffcffffffefeffffffdfcg14/dffdfffffffdedfdfffdfffdfffcg12/edcdfdfcf5ff",
  "ffffffeffffffff7f7g18/acfffdffffffag14/bffaffbf7affbf7ffffffbffff7fff9fdfffffffcfdfcg1",
  "9/cf5f6ecf1fdg12/effffffddff7efdff5e7eff6ffffffeffff7fffffffecfffeffffcffffffeffff4edf",
  "ffcf7dffffffff7ffdffdfcefffeccffffffff5fffffff4cffff6fff6ffffffff9g15/bdffffb7g10/b7ff",
  "ffag11/e7bbffadeffffff9ffbfdg11/9dffbg12/dcffffdcdffffffffadebfff7ddfffdfdfffdfdffff9g",
  "15/bffff5bdbfffffffffbffff7bdg16/bdfffdg17/5bffff7ffffffffdffffd9ffffddffffffff7bdffff",
  "ffdffffd9fffbfbffd"]

/-- Packed bitset 41 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask41 : Nat := sunMask% [
  "fdg11/dfffffdfffdffffffbffff7fffffffdfff5g24/bffff5b5fff5b5ffffbffff7g23/5g13/dfffff7g",
  "16/efffffb7f7ffbfffffaff7g21/7f7g11/7ffefeg10/7ffffbg13/efffeg11/aff7fff7e7ffffffffa7e",
  "g28/7fffff7f7ffffffffbg12/7f3fffffbfffffbffbffbfff7g37/7ffb7fffffff7fff7f7fffffbg147/c",
  "eg10/dg12/dffdffffffffdffffeg11/cffffffeffeffffffffcffcfdfffcffdffcg20/cffcg14/cg10/dc",
  "ffcfff5ffffffffeffdffffffffa7ffffaff3feffffffaffff5g12/ecfffefff1ffbffbf7edfdfdb5ffffb",
  "ff7fffffffffdffffecfdfcfffff5aef3f6f4f5fffff1f7a6fffcecg16/b7fff7ffffffe7fff6b7fff7acf",
  "ff7fffffffdffffacfffeg11/7f5fff6a4fffffffff7g12/ecfffefffff7fffffff4fffff4g10/aebbg11/",
  "dffffffffbf9ffdffffffbfddffeefffdffffffafffffafaffcffffffafcbffffffffae9dfcbfbfffffd9f",
  "dfffffffefdfcfffdfdaffbfcffcdfffecffebef9ffecdg10/dg11/5dff4effffff7dfffeffff7ffffffe4",
  "dg11/dfffffdff4e7g15/7ffdfffffffffecfffcfffffdf7fff5fffffff6dffff6ffffff9fffffffffeg11",
  "/ef9fffe7g10/eg11/e7g12/cfffefdfffefffffe69g16/e8fffeecg10/7effff6cffff7bfffe69g22/7bf",
  "f7e6bff6fffffff7fff7g12/efbg11/e3fffffff6e7fbf6efbff6ffb7f7fff7fffebfffeeefffffffffe6f",
  "3f6ffffffffa3fef6f7fefeabg21/ebffeefeffeffffffbg12/eabg14/affbffbffbffeefffebfbffffffb",
  "fffefffffeefffffffffaeebfeffefffffffffbfbbg27/5dfffb7f3f7bffdf7g12/b7f3fffdfbg10/dff7g",
  "31/dddfffffff7b5f3f7f5dffff5fff7fffffffcc5fffffffffdfdffffddfdb5fffcb7a3fff7fdffbdfffd",
  "g13/eabfcffd1ffbfefffbffffcb7bffebfbfffffd1fffc8ffffccdfdffffffb5f3fdfee7fffc81feb4g16",
  "7/5fff5f6fff6f7fff7b7fff7bffffdfffffff6g16/bffff4f7fff6b4fff4bffff7g41/6f6fffcffeg16/7",
  "95f5f7fff4f7f3f6fffffffdg11/5f5ffffabffffe1fffffffffdf9ffff9df5ffffffffd7fdffag12/df5f",
  "5e3fcf7e7fff5fff6ff9bfcff99g17/df7f7bff7ffbbfffffff7fffff7fffffff799ffffbffeffddffffdb",
  "fffff9fef69dfeffbfffffddfffe9g16/efbfffffffff699fff699fefdg11/dfdfff7b7fffffffff7a3fff",
  "ffffffdfff5fffffff581fffdfffffff3fffffffff5fdg16/d9fdfd9ffffdfdfcfffffffdf3f5ffffffff8",
  "1fffffffffef7fffffffffdfffff7f7f7b6fff7fff3ffffffffbefff5ffffffb5f3g14/bffff7b5fbfff5f",
  "ff5fff7fffffffffdfffffcfffcfffffffff3f4fffffff6f3ffbcfffcfff9g16/bg11/abfefffffffefffd",
  "ffffffffabg10/cfffffcffcfffffcg14/dg10/ecdfeg19/eedfff6abffeg11/effffff7g10/effffff7ff",
  "ffeg12/6ffffeg11/eg11/eg23/eeg17/6g10/eeg16/efffffff9ffdb59ffda7afffbfdfffeg11/ad9g11/",
  "dfffbfdffdg12/bfbfffffdffdfd8fffedcffcg13/deg10/5dffdfdcg15/bg11/bfabfeffffffbg25/cfff",
  "bfcbfebdffffbc9g12/bfffefffffcfffeffffffbcfbfffcdffffc8ffebc8bfeg144/edcdffffffffeffdf",
  "fffdffdeddffcffffffffdfffedfffdffffffedddffedeffcffffffefeffffffdfcg14/dffdfffffffdedf",
  "dfffdfffdfffcg12/edcdfdfcf5ffffffffeffffffff7f7g18/acfffdffffffaff3g11/9ffaffbf7affbf7",
  "ffffffbffff7fff9fdfffffffcfdfcg19/cf5f6acf1fdg12/effffff5dff5efdff5e7eff6ffffffeffff7f",
  "fffffeccfffeffffcffffffeffff4edfffcf5dffffffff7ffdffdfccfffeccffffffff5fffffff4cffff6f",
  "ff6ffffffff9g15/bdffffb7g10/b7ffffag11/e7bbffadeffffff9ffbfdg11/9dffbg12/dcfffedcdffff",
  "fdffadebfff7ddfffdf9fffdfdffff9g15/bf9ff5bd9fffffffffbffff7bdg16/bdfffdg13/dfff5bffff7",
  "ffffffffdffffd9ffffddffffffff7bdffffffdffffd9fffbdbffd"]

/-- Packed bitset 42 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask42 : Nat := sunMask% [
  "g77/7fffff7g35/7g36/effffffff7g47/7ffefeg45/eff7g14/efeg120/7g11/7g223/eg11/efffffeg59",
  "/eg12/eg22/eg24/effffeg12/eg40/7eg17/effffeg30/effffeg24/eg22/6g35/7g168/eg28/6eg23/eg",
  "22/6eg46/7g30/eg11/eg29/eg13/efffffffffeg43/eg15/eg34/eg38/e7fffffff6effff6g39/7g17/7f",
  "effeg26/eeffffeg36/eg47/efffffffeg161/eg26/eg35/eg17/eg44/eg188/7g47/7g68/eg26/6fffffe",
  "g21/7g61/7fff7g19/eg41/7g371/eg17/eg68/efffffeffefffffeg56/efffeg11/eg47/eg11/eg65/eg5",
  "9/eg73/eg17/eg65/eg219/efefffffffffeg11/effffeg30/eg11/efeffffffffeg41/eg14/effffff7ff",
  "ffffffeffffffff7g32/eg17/efffffeg59/eff7g434/"]

/-- Packed bitset 43 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask43 : Nat := sunMask% [
  "g30/bg16/7g24/bffff7fffff7g35/7g48/bfffffbg107/bfeg459/bfffffbg16/7g77/7g11/7bg35/eg10",
  "/7effff7g12/eg16/7fffff7g246/effff7ffffffeg22/7g47/7g30/eg11/eg17/eg11/eg13/efffefffff",
  "eg29/efeg11/eg15/eg439/eg29/eg29/eg11/eg53/eg305/eg17/bffffffff7g38/eg50/7ffefffffefff",
  "fffff7g29/7fffff7g11/7g134/eg14/7g120/bg47/bfffffbg59/bg37/eg23/ag11/efffffeg35/eg29/a",
  "g15/eg29/eg17/eg47/eg29/eg25/bfffffffffbfafffbfffffeg67/eg17/eg17/eg15/bg11/bg37/efffb",
  "g47/bg17/bg151/efffffffffeg11/eg17/eg17/efefffffffffefeg65/eg15/eg41/ag17/affff7ag59/e",
  "g17/eg11/efffffefeg39/efffffeg29/efeg179/bg20/7bfbfffffffffbg46/7g54/bfffff"]

/-- Packed bitset 44 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask44 : Nat := sunMask% [
  "g19/dfffdg19/dfff5g29/7fffff5g35/5g19/7g23/7g49/7g15/7g37/7g15/7g35/7f7g83/7g171/eg11/",
  "dg15/dg25/efffffffffeg11/cg11/cg49/dfffcfffdffffffffeffdffffffffeffffffff7feg11/5g12/e",
  "efffefff5ffffffffeffdfdfffffffff7g25/5eff7f6f4g10/e6fffcg19/7g10/effff7fffff7fffff7g13",
  "/eg21/7fcfffffffff7g23/7fffffff4g17/eg36/dffffffffdg12/efeffeg19/eddfdffffffffdffdg15/",
  "dfdeffffeffedfffffffffefffffeg23/ddff4eg16/7ffffffecg12/dfffffdffcg17/7ffdg20/dfffff5g",
  "13/6g35/7g23/7g29/6dg16/edg22/6dg10/6dg22/7ffffeefff6fffffff7g30/e7fffffff6effff6fffff",
  "6fff7f7g27/7f6g13/ef7feg291/7g27/7e7fff7g24/eg11/eg10/7g13/7ffffeg23/e7fffffffff7g167/",
  "5fffdfeg21/dg37/4g53/6fffdg19/7ddfdfffffcfff7f7g19/5g13/5g11/dffffddfdffffffffd7fdffeg",
  "12/df5fff7fffff7g10/dffcg41/7fffff7g17/eg17/ef6fffeg49/6fffeg13/dfdfff7f7g21/dfff5ffff",
  "fff5g25/dg21/ddg18/7f5g37/7fffffefff7fff7g13/5g29/7fffffff5fff5fff7fffffffffdg19/7fcg1",
  "3/cfffcg56/eg11/efffffeffefffffeg55/eeg172/ddffdf7efffffdg29/dffffffffdg20/dffdg25/deg",
  "50/eg32/cfffffdg10/cdg16/eg35/ccg150/dg16/dffdeffffcffffffffdffffdfffdffffffedffffefef",
  "feffffffefeffffffdfcg14/dffdg15/dfffffffcg12/edcffdg54/eg17/efffffeffff7g15/dfdg36/eg2",
  "5/dfffefdffdfffffeg20/efffeffffeg11/dfffffcf7dg11/dffdfdeg14/dfffffff4cg52/7g16/e7ffff",
  "efeg41/eg15/efeg165/"]

/-- Packed bitset 45 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask45 : Nat := sunMask% [
  "g578/eg35/dg23/eg65/dg11/eg317/dg11/dg21/eg37/dg29/eg69/eg13/dfffffdg23/dg69/eg29/eg13",
  "/efffffffffeg43/eg15/eg319/dg101/dg17/eg29/eg29/efffffdfffffeg23/dg29/eg305/eg59/effff",
  "feg53/efffffeg503/eg11/efffffeg65/eg179/eg95/eg17/cg65/cfffffdg215/dfffffffffefffffffd",
  "fffeg13/dg15/efffffefefffffffffefeg23/dg41/eg57/eg17/efffffeg59/eg25/dfffffdg71/dg29/e",
  "g303/"]

/-- Packed bitset 46 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask46 : Nat := sunMask% [
  "77f777f77f7777f7777777777777777f77777f7f7fffff77fff7f777777777f77777f777777777g13/777f",
  "fffffff777777f777ff7777777f7f7f7f77f777f777ffffff77f7f7777ff7f777f7ffffff7f77f7ffffff7",
  "77ffffff7f777f7f77777ff7777f7f777f7ffffff77f7f777f7f777f7f7ffffff7777f7f777ff7777f7ff7",
  "7ff7f77g20/5dd5ff7d57fffffffffd575fddffff7f7ffffd555f5df5ffddfddfff557f5f755f5f55df5df",
  "5ffffffff5d5fffffffff5d755ffd555fffffff5df57f5f5fff7df55fffffff55ff555dff555fff5555ff5",
  "555ff5d55ff7577ff7ffdff5555fff555ff5557ff75ffffdd55ff5577fff7ffffff55g10/d5ff5fffffd5f",
  "5ff555dff5ddffff555ff75ffffff5ff55755f75755f55f77f77755f757ddfdff77ff7ffff5d755f5f775f",
  "5f7f7f5ff57f55755f55755f5f777ff7f55f5f7dfffdf55f557f5f55755f5575df55f5ff5f755fd57g12/5",
  "ff555ffffffdffddd5ff755ffffff7fff7fffffd55ff5ff5ff555dffdfddffdddfff5555ff5f57fff775ff",
  "7fdffffff5ff5dg10/7555ff55fdffdff5ff555ffffff77f7777777777f777f7777777777777ff777fffff",
  "fff777777fff7777ff7777777777777777777f7f7f7ffffff7777f7ffffff7777f7ffffff7f777f7f777f7",
  "f77f777f777ffffff5ff5555f55555ff555dfdddd5f5f555f7575ffffffff55555ffdf55f5d55g12/5f555",
  "55ff5f57f7f775f57f5dfffddffffffff55555f5d55g12/dfff55ffffff5ff75f5f5775575755555fd5d57",
  "7755577757f7f7ffd5f5555f7f5555755dfdffd57775557575df5fff5ffffff5577f5dfdffd5f7755f557d",
  "55557555d575dfff7f577f7g152/77ff77777777f7777777777f777f7777777777ff7fffffff77f7ff7777",
  "f7ffffff7777f7g12/77777777f7ffffffff777777f7777777f7f77f777f7f77f777ff77ffffff5dfd555f",
  "57557f7777fddfdd5df755g13/df5555df5f55d5f555f5575dff5555d55555df5fd7ff7775d55fdffffff5",
  "f7555fd77f55d55555d555d5f55f55ff575g150/7ff7777f77777f77777fff777f77777f777f7g14/7f77f",
  "7f777f7f777f77777f77f77ff7f77f77777f77ffffffff7f7777ff7777ffffff7f777f7f7ff77ff777ffff",
  "ff55f555df55555555f5ffffff5557d555f575f77f7fffffff55f5f5ffffffdfddfd57f55555d75555f7f5",
  "7f777f5555f5ffdfdd557555f55555777f775d555ddffdfff5f555ffffff5df7557f7777ffffffdd5f555d",
  "57755f77757f7f7ffd577d7df7f55dd7555f57757f77f55d57555df7f5ffffff5d57f5ffdfddff77f7fd57",
  "5d5d57555dff5d5f57ff5df75dffffff55f75f55575f55ffff55575f57575f55777f77ff7ffd575f55f7ff",
  "55575f77777fff775f5557ff55f7fff7777f5f7fffdfffdffffffff5575f55f77f5d5f5f5f57ff55f75g15",
  "1/ddffdd55575f5757555757f5557755ffffff777f7ffd575555f7f5fddfdd5f57755f7757f7777755f7f5",
  "7777777557f5ffffff55775ff5f755557f557ff7ff5f57f555ff55g12/7777777777777777777777f7ffff",
  "fff7ffffff777f77f7ff7777777777f77777777f77f777f7ff7f777777f7f7g24/7f777f7f77f777f777g1",
  "50/57ff5f57ff5f57ff5fffffff57ff5fdfffff77ff7fffff7f57fffff7ff5f57ffff57ff5fdfffdf77fff",
  "f77ff7f77g10/57ff5ff7ff5f57ff5f5fff5f5fffff77ff5fffffff77f777575557575555ffffffdfdfdd7",
  "77777777f7fff555557f5f57777775755ff57755577555557f5f5777f775755f5ffffff5f7555f7f5d55f5",
  "f555f55fd5f75f577fd55ffffff5df55557555755f7fd555f55555775557575ffffffff777755f5f555555",
  "557dd7557f55ff77f775ff5f5777fff55fff5dfdfdd557555f777ff5555555d757d5f55f5f7f777ffffff5",
  "5f5dd557fdd5575ddffffff5577fdf577fdfffffffd75dd55f5fd5577dd57f5fd5775dd55f5dd75f7fd7f7",
  "7ff5577fddffffd5f75ddffffff5575df5d7ddddf75fd5df5ddffffff55f55557f555557555f7755ffdffd",
  "d557d7d777fffff777755f5f5ddfddd5f75755775f555f555ffffff7777f755f5f5dfffdd7f7777f575557",
  "d75555d757d5f75fd55f5dfffffff5fff55555d55555d55d55d55dddfddf57d7fffffffff7f7755fff5555",
  "d55575d775ffd55dddddd5ffdf5f7ff77555df5dfdfdd5f7d57f57d5d575f555d5dddffffff55fd55fffff",
  "fddfddf555577555f577777f75557f75d7577777fffff77f755f5f7dddddff7557f577577777f775ff5f7f",
  "f77775555g15/55557555d57fd555f5f55f755f5d7ffffff7ff55575f55575f55577f55577f75775f57777",
  "ff7ffdf5557ff5f575f555fffffd7ff57575f555g12/77f7f7fffffdfffffff5f5d77ff77f7dfd5dfffdfd",
  "75f5f5ffffffddfddd5dd5d55df5555dd5575dff555df5757fff7ffdd555fdf5f55ddd555fdd755ff755fd",
  "ff5d5df5f77ff7777dd5f5ffffff5df555fdd555fdd5555dd55d7fdff55df7f5ffffff"]

/-- Packed bitset 47 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask47 : Nat := sunMask% [
  "77f777f77f7777f7777777777777777f77777f7f7fffff777ff7f777777777f77777f777777777g12/7777",
  "f7ffffff777777f7777f7777777f7f7f7f77f777f777ffffff77f7f7777ff7f777f7ffffff7f77f7ffffff",
  "777fffff77f777f7f77777f77777f7f777f7ffffff77f7f77777f777f7f7ffffff7777f7f777f77777f7ff",
  "77ff7f77g20/5d55ff5d57fffffffffd575fddffff7f7ffffd555f5df5ffddfddfff557f5f755f5d555f5d",
  "f5ffffffff5d5fffffffff5d755ffd555fffffff5df57f5f5fff5df55fffffff55ff5555ff555fff5555ff",
  "5555ff5555ff7577ff7ffdff5555fff555ff5557ff75ffffdd55ff5577fff7ffffff55fff7ffffff55ff5f",
  "ffff55f5ff555dff5d5ffff555ff75ffffff5ff55755f75755f55f77f77755f757ddfdff77ff7ffdf55755",
  "f5f755f5f7f7f57757f55755f55755f5f777f77f55f5f7dfffdf55f557f5f55755f5575df55f5ff5f755f5",
  "57g12/5ff555ffffffdffddd5ff755ffffff7fff7fffff555ff5ff5ff555dffdfddffdddfff5555ff5f57f",
  "f7775ff7f5ffffff5ff55g10/7555ff55fdffdff5ff555ffffff77f7777777777f77777777777777777f77",
  "77ffffffff777777f7f77777f7777777777777777777f7f7f7ffffff7777f7ffffff7777f7ffffff77777f",
  "7f777f7f77f777f777ffffff5ff5555f55555ff555dfdddd5f57555f7575ffffffff55555ff5f55f5555g1",
  "2/5f55555ff5f57f77775f57f5dfffddffffffff55555f5555g12/5fff55ffffff5ff75f5f577555575555",
  "5f555577755577757f7f7ffd575555f7f5555755dfdffd577755555755f5fff5ffffff5577f5dfdffd5f77",
  "55f557555557555d575dfff7f577f7f7g150/77ff77777777f77777777777777777777777777f7fffffff7",
  "7f7ff7777f7ffffff7777f7g12/7777777777f7ffffff777777f7777777f7f77f777f7f77f777f777fffff",
  "f5df5555d57557f7777dddfdd5df755g13/df5555df5f55d5f555f55755ff5555d55555df5f57ff7775d55",
  "f5ffffff5f7555fd77f55d55555d555d5f55f55ff575g150/7ff7777f77777f77777ff7777f77777f777f7",
  "g11/7ff7f77f7f777f7f777f77777f77f77ff7f77f77777f77f7ffffff7f7777ff7777ffffff7f777f7f7f",
  "f77ff777ffffff55f5555f55555555f5ffffff555755557575777f7fffffff55f5f5ffffffdfddfd57f555",
  "55575555f7f57777775555f5dfdfdd557555f55555777f775d555ddffdff55f555ffffff5df7557f7777ff",
  "ffff5d5f555d57755f77757f7f7ffd57755df7f55d57555f57755f77f55d57555df7f5ffffff5d57f5ffdf",
  "dd7f77f7fd57555d57555dff5d5f57ff5df755ffffff55f75f55575f55ffff55575f55575f55777f77ff7f",
  "fd575f55f7ff55575f77777ff7775f5557ff55f7ff77777f5f7fffdfffdffffffff5575f55f77f5d5f5f5f",
  "57ff55f75g151/ddffdd55575f5557555557f5557755ffffff777f7ffd575555f7f5dddfdd5f5775577757",
  "f7777755f7f57777775557f5ffffff55775ff5f755557f557f777f5f57f555f755g12/7777777777777777",
  "77777777ffffff777fffff777f77f7ff7777777777f77777777f777777f7ff77777777f7f7g24/7f777f7f",
  "77f777f777g150/57ff5f57ff5f57ff5fffffff57ff5f5fff7f77ff7fffff7f57fffff7ff5f57ff7f57ff5",
  "fdfffdf57ffff77ff7f77g10/57ff5ff7ff5f57ff5f5fff5f5fffff57ff5fffffff77f777575557575555f",
  "fffffdfdfdd777777777f7fff555557f5f577777757557f57755557555557f5f57777775755f5ffffff5f7",
  "555f7f555575f555f55fd5f75f557f555ffffff55f5555555575577f5555f55555775557575ffffffff777",
  "755f5f555555557557557755f7777775ff5f577777f55fff5dfdfdd557555f777775555555d757d5f55f5f",
  "7f777ffffff55f5dd557fdd5575ddffffff5577fdf577fdfffffffd75dd55f5fd5577dd5775fd5775dd55f",
  "5dd55f7fd7f77ff5577fddffffd5f75ddffffff5575df5d75dd5f75fd55f5ddffffff55f55555f55555755",
  "5f5755ffdffdd557575777f7fff777755f5f5ddfddd5f75755775f5557555ffffff7777f755f5f5dfffdd7",
  "77777f575555575555d757d5f75f555f55fffffff5fff55555d55555d55555d55dddfddf57d7fffffffff7",
  "f7755fff5555d55575d77577d55dddddd5ffdf5f7ff77555df5dfdfdd5f7d57f57d55575f555d5d5dfffff",
  "f55fd55ffffffddfddf555577555f577777f75557f7557577777fffff77f755f5f7dddddff755775775777",
  "777775ff5f7ff77775555g15/555575555575d555f5f55f755f557ffffff7ff55575f55575f55575f55575",
  "f75775f57777ff7ffdf5557ff5f575f555fffffd7ff57575f555g12/77f7f7fffffdfffffff5f5577ff77f",
  "7df55dfffdfd75f5f5ffffffddfddd5dd5555df5555dd5575dff555df5757fff7ffdd555fdf5f55dd5555f",
  "d5755ff755fdff555df5f77ff7775dd5f5ffffff5df555fdd555fdd5555dd55d5fdff55df7f5ffffff"]

/-- Packed bitset 48 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask48 : Nat := sunMask% [
  "f7g16/77fffff7ffff7ffff7g18/777fff7g10/7ff7ff7g13/77g10/7ffffff7fff777ff7g12/77fff7g18",
  "6/7g11/7ff7g10/5g11/5fff7ff7ffffffff7f7g12/7g29/7g13/7ffffffdfffffddffff7fffff55fff7g1",
  "2/77fff7ffffff5g11/dfffff7g11/55g11/5fffffffff7f5fff7g13/5g25/5fffff7fffff7ffdfffff7g1",
  "1/7ff5ff7ff5fffff5g14/5ff5ffffffff7ff7ffdg17/5ff5ffdg11/dg29/dffdffdff7g31/7fffdg17/7f",
  "7fffff7dffffdfffffffff7g13/5dffdffffffffdff5f7ffffff77f7f7ffffffff77fff777ff77f7f77ff7",
  "g15/7fffff77fff7f77g10/7ffffff7ffffffff777ff7g18/7f77g26/7g19/ddfffffff57ffff7g15/dfdf",
  "f7ff7g14/7fff7ffdf57f7fff7fdff5fffffdffffffffdffdg23/7ffffff5g11/d7f7ffd55ffff5fff7ddf",
  "7f77g12/5f7f7ffffffdfdfffffffffdf5ffffdfff7fffffff777f7dfdg14/75d57f7dfdfffffffff77f7g",
  "152/7ffff7ffffffff77ffff7fff7ffff7ffffff7g11/7ff7ff7ff7f7ffffff7ffff7g12/7f77f77ff7g11",
  "/7ffff7ff7g18/7ffff7fffffffdfff5g13/ddfff5df7f5g19/dfffd7f7fff7f77fffff7ffff5ffffdf7fd",
  "7ffff77f77g13/dff7ff5ffffffdfdg165/7ff7f7ffffffff77ff7fffff7ff7f77ff7g17/7f7ffffff7f7f",
  "ff7ff7f7ff7fff7ff7f77ff7g22/7g58/5f7fffff5f7f7g25/dfffff7f7fffff5fdf7f7fff7fff7fff7fff",
  "ffdg13/7fff7fffdfffffffff5f5fffffffffdf7g16/7ffffdfffdfff7ffff7g10/df7fdffd7f7ff57ffff",
  "f7f7ff5ff5fff7f5fffffffd57f5ffdg16/df7f5g13/dg298/ddfffdffffffd7d7ffdf5ffff5fff5ffffff",
  "ff7g17/dfffdf57fffff7ffff7ff7fff7f7f777f7f5d7fffffffff5f7fffffff5d5g16/d7fff7g20/7fff7",
  "777g26/7ff7ff7777ff7f77g10/7fff7ff7ffff77ff77f7g351/7g16/77g23/7ffff7fffff7g11/7g11/77",
  "g40/7g155/dg24/dfffdfdg28/dffdffffffffdffffdfdfffdffffffdffffdg18/dffdffdffdffffffffdf",
  "fdffffffff77f7f5ffffffdffffff7f5fffdffffdffdff77g10/75f5f5fffdff7ffdff7ff7f7g13/7f7f75",
  "5fff5fffffffff7fffffff77df5f5dffdffffffff55g23/77dffff7ffffffffdf7fdg14/77fff5ffffff7f",
  "ffff7ffff7ffffff7ffff7f7fff77g10/dg21/dg44/7ff7f7fff7f77f7fffffffff7ffff7ffffffff7fff7",
  "ff7f7ff7ff7fff7f7ffffff7f77g16/7ff77f7ff7g12/7ff7g11/7f5fffffff5fffff7f7fffff7f7f5fff7",
  "f7g13/7fdg15/7f7fffff5g13/7f7f7fffffdg31/df7f7g11/dg12/7fdffffffff5ffffff7g16/d7fdff77",
  "fdg14/d7fffff7g28/5fffff5ffdfffffffff7ffff7ffffff"]

/-- Packed bitset 49 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask49 : Nat := sunMask% [
  "g362/5fff7ff7g53/7g27/dg11/5g17/7g53/5g11/5g17/5g25/dg14/dg26/dfffffdg14/dffdg14/dg23/",
  "dg11/dg32/dfffff7g35/dg17/7g23/7g14/dg188/dfffffff5fffff7g15/dfffffff7g14/7ffffffdf7g1",
  "7/dffffffffdg33/7g32/7g17/7g22/5g23/dg17/5g18/7g152/7ffff7ffffffff77g32/7ff7fffffff7ff",
  "ffff7g38/7g43/dg23/dg44/dffffffffdg23/dfffffdffffffffdg179/7fffffffff7ffff7g36/7ffffff",
  "f7fff7ffff7g205/df7g21/dfffdfff7ffff7g23/dffffff7g11/7f5g14/dg16/df7f5g312/dffffdfffff",
  "fd7d7ffdg19/7g21/dfdg11/7ff7fff7f7g19/5fffffffff5f5g16/d7fff7g20/7ffff7f7g52/7ffffff7g",
  "363/7g41/7g232/dg28/dfdg28/dg18/dg34/dfffffdg11/dg12/7f7f5ffffffdffffff7f5fffdffffdffd",
  "fff7g11/5fdfffffdfffffdfffff7g35/7g11/7f5dffdg33/77dg13/df7g17/7fff7g12/7g11/7ffff7g39",
  "/dg44/7ff7fffff7ffff7fffffffff7g32/7g34/7g18/7g11/7f5fffffff5fffff7fffffff7fff5fffff7g",
  "31/7fffffff7g23/dg186/"]

/-- Packed bitset 50 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask50 : Nat := sunMask% [
  "g324/7g37/5fff7ff7ffffffff7g14/7g29/7g27/dg11/5g59/7g11/5g11/5g43/dg41/dg59/dg44/dffdf",
  "fdg34/7fffdg19/7fffff7dffffdg23/5dffdg164/7g20/dfffffff57ffff7g15/dfffffff7g18/7ffff7f",
  "fffff7fdff5fffffdffffffffdffdg59/7g53/7g11/7g23/7g168/7ffff7ffffffff77g20/7g17/7ff7f7f",
  "fffff7ffff7g14/7ff7fff7g11/7ffff7ff7g35/dg18/dffffdg44/dffffffffdg23/dfffffdffffffdfdg",
  "179/7fffffffff7ffff77g35/7ffff7ff7fff7ffff77g25/7g178/df7g21/dfffdfff7ffff7g10/dffffff",
  "f7f7ffdffffff7f7fffffffff7f5ffffffff7ff7ffdg16/df7f5g312/dffffdfffffff7f7g22/7g21/dfdg",
  "11/7ff7fff7f7ff7ff7f5d7fffffffff5f7fffffff5g18/d7fff7g20/7fff77g34/7g19/7fff7fffffff7f",
  "ff77g353/7g17/7g23/7g10/7g23/77g196/dg28/dfdg28/dffdg15/dfffdg30/dffdfffffdffffffffdff",
  "dffffffff77f7f5ffffffdffffff7fffffdffffdffdff77g19/dfffffdff7ff7g15/7fff757fff5g18/7df",
  "5f5dffdg33/77dg15/7g46/7ffff7f7fff7g33/dg44/7g13/7g27/7g25/7g17/7fff7f7g32/5fffffff5ff",
  "fff7g11/dfffff7g33/7fffff7g13/7fff7g37/dg72/dg59/dg21/"]

/-- Packed bitset 51 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask51 : Nat := sunMask% [
  "g362/5g100/dg71/5g11/5g17/5g40/dg26/dg20/dffdg14/dg23/dg11/dg32/dg98/dg167/7g20/dfffff",
  "fff7g25/7g27/7f7g57/7g28/7fffff7g17/7g29/7g48/7g155/7ffff7g42/7fffff7g11/7g19/7ff7g20/",
  "7ff7g31/dfff5g13/dg29/dfffdffffffff7g11/5ffffdfffdfffff7g17/dff7fffffffffdg172/7g12/7f",
  "ffff7ffff7g23/7ffffff7g13/7fffffffff7g84/5fffffffff7f7g41/dfff7g17/dg13/7fffffffdfffff",
  "ffff5fdfffffffffdg23/dfffdffffffff7g17/dg17/5ff7g20/dg16/dfffdg312/dffffdffffffdfdfffd",
  "ffffff5fff5ffffffff7g35/7ff7fffff7ff7ff7g13/5fffffffff5g18/d7fff7g469/7g28/7fffff7g65/",
  "7g155/dg24/dfffdfdg47/dfffdg30/dg17/dg30/7g17/7g11/7g83/7g25/dg13/dg23/dffffff7g22/7ff",
  "fff7g11/dg66/7ffff7fffff7ff7fffffffff7ffff7ffffffff7fff7fffffff7ff7fffff7g30/7f7g15/7g",
  "16/5g23/7f5fff7f7g15/dg23/7g23/dg35/7g60/7fdfff7g23/7g28/5ffffffffdfffffffff7ffff7ffff",
  "ff"]

/-- Packed bitset 52 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask52 : Nat := sunMask% [
  "fffff7ffffff77fff7777ffff7ffff7ffff7ff7g15/777fff7fffff7ffff7777ff7g25/7fff7ffffffff7f",
  "f77f7g10/7g10/7ff7f7777ff7f777f7ffffff7g30/7f7ff7f77ffff77f7ffffff77fff777f7f777fff7g1",
  "8/777ff7ff77g26/5df7fffdg13/7ffddffff7g26/7ffffffff7ffdff5ff5ffffffff5dg11/df5g14/5ff7",
  "fffffffffdf5g155/dg29/dg35/dfffffdfffffdg11/dg23/dg17/dg26/dffdfd5ffff5g36/dffdfdfffdf",
  "5fffff77ffff77g14/dg13/5dg11/dffdf7ffffff7ffff77777f77f77fff777ffffffff7ff7f7g18/777ff",
  "f7f77ffffffff777ff7f7f7f7ffffff7777f7fffffffff7f7ffffff7f7fff7f77fffffffff7f7f7ffffff5",
  "ff5ffdf5fff5ff5ffdffdffffffff5ff5g20/5f7dg14/7ffdff7ff7ff7f7fff5f5g21/7f5dg14/dg11/5ff",
  "fff5ffff757ffff7dffffd5fff7ddffff7g29/5ffff7fffffff7fff7ffffff57fff7dg17/55fff75g12/7g",
  "154/7fffff7f77ffff77ffff7fff7fffff7ff7g20/7f77ffffffff7ff7g14/7f77ff7ff7g10/77g11/7g31",
  "/5ff5ff7ffffffffdffd5ff7f5g26/7fff7f77fffff7f77f5dfdfff5fdffffff5f55fdffffffff75f5ffff",
  "ff5f55f55f57ffffffffdffff7g153/7f77f7fff7f77f77ffffffff7f77ff7g26/7fffffff77f77f7ff77f",
  "f7f77f77f77ff7g26/7f7g12/7f7g151/df7f5ff77f7ffffffff7ffffdfffdfff7f5ff7g16/df7ffff77ff",
  "ff77f7fd5ff5fff7f5fffffffd5ff5ffdfffff77f7fffffffdf7f5g13/dg10/5df7ff57d7ff77ffff5577f",
  "fd7f7ff55f7ff77g16/d5f7g11/7ff755g10/777ffffffffdg17/5df7ff7f7fffffffffddf7g152/ddfffd",
  "555fffd7d7f57f77ffd5f7f5ffffff777g16/dg10/5f77fff77ff757f7f5ffffff7557fffffffff577g26/",
  "d7fff7g12/7f77f77777f77777ff77f7f7g24/777fff7f77ffff77f77f7ff777f7ffffffff77f7g26/7ff7",
  "g311/7ff57d7ff77d7g15/7g22/77f7ffffffff5ff5ff77fdff57f5ffffffff77f7g20/5fdfff5ff7g23/5",
  "fdff57fffff7fdfffffdfff7fdfff5fdg20/7g12/7g13/dg11/dffdffdfff5fdg27/7ffffffff5dffff5df",
  "fffff77fffffffffdf7fdfdf7fdg18/5d7fff7fffff5f75ff7dfdff7ff7fd7f77ff5d77fddffffdg12/5d7",
  "5ff7f7fffffffffddfdffffffff7ff7f777f7f7fffffff777ffffffff77ffff777g21/7f7g23/77f777fff",
  "7ffffffff77f7ffffff7f77f77f77fffffffff7g15/5757ff5f57df5f57dfdfdfffdf7fdg20/777fff7f7f",
  "fffffdfdffffff7ffff7f7fff77ffdg10/7df7g12/7f7g33/77ffff7f77ff7ff7fffff7fff77g23/7fff7f",
  "f7ff777fff7ff7ffffffff7777g20/777fffff77fffffffff7f7g13/5f5fff5f5fff5f7fffdf7fff7f5fff",
  "7f7g33/5f5fff5g13/7g41/5g16/dddffddffffdg12/ddfffdg18/ddg10/dffffdfffffddg24/dfffdffff",
  "fffdfffddfdfffffffffddg10/"]

/-- Packed bitset 53 in the quad geo8r10pos z certificate. -/
noncomputable def certificateQuadGeo8R10PosZMask53 : Nat := sunMask% [
  "fffff7ffffff7fffff77g10/7ffff7g18/77g15/7ff7ff7g25/7g12/7ff7g13/7g10/7ff7f7fffffff7f7g",
  "53/7ffffffff7ffff7ffffff7ffff7g19/7fff7g51/7ffffffff7g41/5g11/5g12/dg16/dg12/df7g314/d",
  "ffdffdg58/7fffff7g29/5dg11/dffdf7g11/7fffffffff7fff7f7g11/7f7g19/7g21/7g13/7fff7g48/7g",
  "20/dffffffff7ff5g52/7fff7f5g64/7g11/5fff7fdg51/7fffffff7fff7g19/dfff7g13/7g154/7g13/77",
  "ffffffff7g29/7ff7ffffffff7ff7g14/7f7fff7ff7g55/dg14/dfffdffffdg44/dffffffffdg23/dg12/d",
  "fdg177/7f77g11/7f77ff7g35/7f7ff7ff77ffff7g205/df7f5g19/dfffdfff7ffff7g16/df7g11/7f7g11",
  "/5fffffffd5ff5ffdg16/df7f5g13/dg84/dg213/ddfffdfffffff7f7g22/7g16/dg12/77ffff7ff7fffff",
  "7fffffff5d7fffffffff5g28/d7fff7g18/7f7fff77ffff77g28/77g12/7fffff7fff7g11/77g343/7ffff",
  "ffff77f7g15/7g23/7f7ffffffff7g23/77f7g194/dg24/dfffdfdfffdg19/dg19/dfffffffdg30/dffdg1",
  "4/dffdffffffff7ff7f7g13/7g16/77g51/777fff7g21/7f7g37/77ffffffdfffffffff7g46/7ffff7f7ff",
  "f7g66/7g11/7g13/7g27/7g25/7g21/7f7g32/5fffffff5fffff7g11/dg39/7fffff7g13/7g41/dg88/dg3",
  "6/dfffddfdfffffffffddg10/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R10PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R10PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R10PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R10PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R10PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R10PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R10PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R10PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R10PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R10PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R10PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R10PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R10PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R10PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R10PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R10PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R10PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R10PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R10PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R10PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R10PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R10PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R10PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R10PosZMask23
private noncomputable def m22c450 : Nat := certificateQuadGeo8R10PosZMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R10PosZMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R10PosZMask26
private noncomputable def m25 : Nat := certificateQuadGeo8R10PosZMask27
private noncomputable def m26 : Nat := certificateQuadGeo8R10PosZMask28
private noncomputable def m27 : Nat := certificateQuadGeo8R10PosZMask29
private noncomputable def m28 : Nat := certificateQuadGeo8R10PosZMask30
private noncomputable def m29 : Nat := certificateQuadGeo8R10PosZMask31
private noncomputable def m30 : Nat := certificateQuadGeo8R10PosZMask32
private noncomputable def m31 : Nat := certificateQuadGeo8R10PosZMask33
private noncomputable def m32 : Nat := certificateQuadGeo8R10PosZMask34
private noncomputable def m33 : Nat := certificateQuadGeo8R10PosZMask35
private noncomputable def m34 : Nat := certificateQuadGeo8R10PosZMask36
private noncomputable def m35 : Nat := certificateQuadGeo8R10PosZMask37
private noncomputable def m36 : Nat := certificateQuadGeo8R10PosZMask38
private noncomputable def m37 : Nat := certificateQuadGeo8R10PosZMask39
private noncomputable def m38 : Nat := certificateQuadGeo8R10PosZMask40
private noncomputable def m38c0 : Nat := certificateQuadGeo8R10PosZMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R10PosZMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R10PosZMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R10PosZMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R10PosZMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R10PosZMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R10PosZMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R10PosZMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R10PosZMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R10PosZMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R10PosZMask51
private noncomputable def m48 : Nat := (sunMask% ["g4320/"])
private noncomputable def m49 : Nat := certificateQuadGeo8R10PosZMask52
private noncomputable def m50 : Nat := certificateQuadGeo8R10PosZMask53
private noncomputable def m51 : Nat := (sunMask% ["g4320/"])
private noncomputable def m52 : Nat := (sunMask% ["g4320/"])
private noncomputable def m53 : Nat := (sunMask% ["g4320/"])
private noncomputable def m54 : Nat := (sunMask% ["g4320/"])
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49204, 111274, 9954, 60, 34395, 34410, 157769, 124438, 161797, 193316, 115374, 37645, 44566,
    48508, 27124, 157951, 53429, 79174, 38910, 69803, 26939, 270, 68232, 49240, 208662, 123082,
    70001, 107093, 129733, 303752, 53447, 139845, 100758, 157871, 160760, 63140, 94470, 148650,
    139328, 27366, 79436, 179927, 285670, 79477, 205530, 161274, 94722, 128598, 217474, 210939,
    53515, 169501, 280772, 101222, 406956, 70267, 125673, 188158, 166963, 303852, 317048, 80174,
    179058, 139896, 64729, 11632, 49401, 150581, 27468, 221055, 104227, 161433, 270397, 302310,
    136366, 277817, 150529, 28064, 160784, 3703, 205691, 38120, 40556, 189560, 61771, 28446,
    49886, 101005, 53844, 150774, 261040, 1765, 101085, 79641, 45381, 95638, 66980, 12035, 150927,
    43915, 1382, 300274, 12017, 70851, 198628, 79540, 321884, 129948, 36002, 107968, 70981, 28258,
    44755, 11075, 35491, 270005, 43984, 209411, 95620, 1218, 169237, 81140, 310213, 327144,
    378292, 250061, 2600, 52939, 163909, 117411, 116252, 255524, 201019, 159054, 73010, 16439,
    223277, 201168, 267030, 39770, 116749, 227813, 168548, 66530, 38387, 54968, 258503, 14276,
    35925, 281642, 158973, 250216, 322557, 187062, 209465, 128773, 13735, 346710, 81289, 69033,
    343933, 104683, 166801, 54508, 72001, 209555, 373565, 291570, 160933, 56296, 272885, 396475,
    13394, 150993, 35339, 12812, 12934, 402526, 158595, 151522, 40759, 48976, 149009, 12789,
    186377, 81947, 249719, 271562, 151505, 14966, 143773, 14994, 405707, 280473, 281020, 40801,
    73298, 143215, 147682, 16600, 163637, 112774, 167445, 102083, 282702, 223388, 50795, 189850,
    338250, 3110, 162205, 153257, 74476, 17979, 195874, 280829, 304482, 285742, 15267, 115102,
    377891, 15356, 130928, 50178, 73764, 304822, 31362, 50963, 127113, 139495, 130994, 14541,
    4645, 188520, 17044, 167184, 177291, 85737, 4773, 248641, 168670, 17144, 250695, 140892,
    187630, 304531, 63444, 69061, 197716, 139135, 14582, 309208, 393428, 123806, 98236, 322646,
    15891, 343469, 15923, 118131, 35772, 230007, 178395, 144431, 132624, 344200, 147864, 117202,
    227869, 322811, 147542, 16167, 30474, 4994, 139188, 260633, 385433, 131469, 220569, 107565,
    153037, 194348, 16339, 284787, 152076, 152084, 147595, 348744, 128985, 72234, 40152, 286674,
    222204, 170226, 137084, 131689, 84474, 136796, 84500, 168616, 31191, 186415, 44891, 105410,
    341115, 292492, 152293, 143891, 127094, 83205, 29980, 228381, 278156, 50751, 180958, 55762,
    128897, 236826, 16673, 319380, 143339, 362064, 126149, 131899, 5382, 300350, 131921, 222989,
    165886, 123763, 343421, 170386, 185992, 46219, 29038, 365427, 180697, 310494, 158765, 72575,
    63378, 200448, 3262, 147791, 130991, 67286, 315739, 31480, 221220, 73885, 15558, 362173,
    304870, 17107, 48315, 15589, 229613, 176177, 51056, 3387, 294851, 259759, 65623, 403206,
    233675, 271617, 209334, 17242, 138836, 259412, 326869, 153455, 233796, 403223, 288142, 181568,
    153512, 186034, 212423, 206797, 208294, 261445, 261857, 17563, 124901, 97161, 261476, 302554,
    17620, 348157, 38066, 181634, 62017, 62042, 330389, 194360, 315064, 66638, 353982, 32603,
    198264, 352536, 20629, 361448, 420017, 425813, 362792, 51281, 234302, 230912, 224398, 364482,
    361317, 403257, 296278, 87881, 153820, 256629, 310985, 172327, 219227, 381963, 408896, 430190,
    88042, 315339, 153916, 420515, 372834, 154095, 348175, 191718, 429533, 362882, 88162, 57996,
    301001, 214406, 425827, 392228, 338482, 231091, 296499, 393103, 343990, 224779, 318277,
    354072, 364588, 248634]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [315877, 315350, 88372, 172520, 323808, 21262, 251816, 338640, 410852, 365921, 425841, 296625,
    251927, 283445, 7557, 283481, 41726, 58330, 286347, 359383, 360254, 316426, 183426, 391776,
    210116, 68898, 68925, 363004, 252066, 384934, 165093, 88924, 159886, 289142, 404412, 338846,
    369857, 22023, 404447, 425904, 419494, 272223, 207430, 119822, 425935, 419641, 406113, 231705,
    275630, 173137, 89252, 89270, 290524, 231719, 412546, 388564, 214841, 33193, 376604, 412173,
    124246, 59107, 120124, 22335, 275714, 7984, 203290, 264243, 129401, 120152, 361511, 328300,
    59236, 41845, 377670, 328320, 76034, 425560, 432971, 188190, 59315, 372996, 397108, 280844,
    433517, 396552, 302833, 350684, 419267, 331257, 257764, 401700, 290597, 356485, 377469,
    276866, 285242, 185113, 134425, 412395, 249352, 91945, 284273, 160222, 174843, 92036, 240214,
    247593, 43499, 399418, 47908, 51968, 330119, 379315, 388770, 225937, 370378, 150211, 390316,
    278841, 413810, 372387, 243099, 390682, 232803, 242696, 25332, 204459, 25349, 25370, 148899,
    247795, 386150, 146590, 324686, 326289, 390331, 400086, 374608, 252490, 366629, 135137, 78453,
    315530, 277258, 269805, 426508, 265670, 366730, 126839, 141691, 207880, 416189, 92874, 363626,
    234753, 298326, 289855, 33988, 265791, 366871, 359160, 160445, 135393, 394102, 185532, 100307,
    350129, 425945, 279029, 412482, 359236, 334309, 428886, 330988, 135648, 149811, 426350,
    267809, 210581, 205034, 210603, 205046, 226268, 226276, 374577, 326338, 26193, 324880, 356664,
    124335, 363767, 157486, 379406, 236002, 148619, 208047, 227958, 48085, 266144, 383453, 382648,
    122975, 429653, 147047, 423494, 424761, 243467, 26557]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26586, 37510, 266306, 34351, 34382, 69619, 34322, 78798, 69659, 81, 100653, 127260, 311019,
    78861, 266336, 243482, 34421, 279242, 94062, 128466, 142032, 107780, 94327, 78948, 270378,
    94351, 243125, 282294, 38951, 266400, 94274, 38853, 34949, 136277, 101528, 161228, 10852,
    150659, 49255, 168390, 94512, 285, 199422, 287359, 236139, 43781, 26740, 49358, 270746,
    150333, 249962, 189229, 26870, 772, 258414, 80181, 27448, 260681, 220099, 10458, 136307,
    45263, 79163, 97335, 289948, 199669, 150384, 357146, 37834, 103338, 12179, 267651, 53806,
    158100, 199774, 39881, 299958, 108391, 294002, 49856, 70915, 158006, 377863, 112280, 158125,
    205855, 28130, 28021, 38214, 280990, 271515, 29562, 2002, 104858, 209058, 320629, 198200,
    293949, 35873, 294020, 1361, 150805, 189304, 199239, 107957, 12002, 49636, 28677, 229069,
    96128, 11493, 70550, 11260, 103318, 1319, 185745, 64395, 70254, 300396, 29577, 327187, 116239,
    67387, 28864, 113026, 3965, 81324, 136592, 81571, 138756, 261923, 127452, 206079, 206126,
    322666, 247224, 28050, 196009, 49578, 158372, 266581, 11166, 28091, 39843, 49609, 1638,
    226556, 151035, 158296, 53903, 208176, 111857, 49599, 188166, 13612, 97505, 218221, 223620,
    139100, 130485, 17821, 50159, 103734, 253536, 142291, 158687, 96636, 81564, 152221, 14979,
    206623, 268601, 273349, 131640, 177069, 140669, 136783, 46907, 152276, 72303, 211943, 131709,
    50668, 304746, 341126, 196181, 53111, 15287, 288308, 31326, 16985, 126001, 244089, 243930,
    51012, 64228, 46499, 317468, 267090, 136871, 206687, 190215, 344251, 335419, 137482, 132187,
    44324, 15624, 301996, 152758, 49019, 138824, 36701, 273536, 233947, 140499, 96056, 299996,
    331421, 132641, 206096, 250747, 187833, 113505, 262265, 113537, 140571, 137675, 294413, 3647,
    159569, 262279, 153626, 186754, 274829, 245166, 370809, 380433, 396915, 417414, 355784,
    278378, 21191, 172620, 346124, 191998, 231340, 385586, 306455, 202841, 108622, 270522, 224807,
    203098, 422045, 343185, 328352, 235181, 324106, 231856, 291295, 246542, 400031, 77876, 239221,
    404791, 405313, 419152, 334216, 126904, 249458, 122877, 354630, 428504]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [260663, 108714, 9990, 314902, 27266, 94072, 377, 178917, 166238, 107809, 34614, 53578, 54060,
    37889, 208122, 180332, 286842, 167009, 266620, 248812, 71625, 2629, 35529, 178218, 125703,
    260868, 53878, 70521, 54070, 95278, 280396, 163790, 139874, 29543, 81238, 242290, 54583,
    143160, 270126, 147654, 151626, 95606, 368304, 3246, 201356, 143506, 50223, 200616, 84123,
    3586, 131380, 387149, 65777, 16364, 405329, 423216, 274881, 20962, 359395, 202889, 225057,
    277626]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [260663, 9990, 314902, 27266, 78986, 34467, 48813, 178917, 43623, 166238, 480, 303824, 37889,
    27060, 94016, 205380, 111537, 34614, 664, 208717, 158433, 10357, 208122, 112497, 125703,
    286842, 167009, 266620, 71625, 226759, 178218, 150786, 260868, 35078, 95194, 70513, 54070,
    280396, 163790, 29543, 81259, 378070, 242290, 242315, 140287, 147654, 95606, 239870, 368304,
    197501, 338174, 84123, 3586, 65777, 16364, 274881, 424595, 313779, 356032, 225057, 277626,
    404004]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [42568, 63128, 108714, 34921, 314902, 27266, 94072, 377, 178917, 166236, 68243, 107809, 205380,
    248812, 64528, 27726, 49334, 180332, 200132, 53578, 260868, 53878, 70513, 95278, 142805,
    266544, 139874, 389756, 294236, 300600, 209080, 250288, 164238, 270126, 178965, 147654,
    368304, 3246, 201356, 237166, 50223, 144313, 109944, 84123, 387149, 16364, 405329, 74790,
    332629, 202889, 428917, 187287, 427143, 277626]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [10005, 9990, 34921, 48813, 42766, 43623, 178919, 10357, 107809, 27060, 205380, 208717, 27726,
    49334, 167013, 71625, 226759, 158527, 46656, 35078, 53878, 54070, 286842, 95258, 95278,
    280388, 3733, 266604, 81259, 300600, 209080, 250288, 378070, 140287, 143158, 178965, 368304,
    3246, 338174, 143506, 237166, 3586, 131380, 103869, 65777, 30566, 332629, 202889, 356032,
    361741, 187287, 399359, 149844]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [37510, 34322, 157742, 69619, 78798, 69659, 85, 48813, 311019, 78861, 128466, 69710, 266336,
    27060, 78948, 94016, 27138, 78986, 94062, 239, 107835, 49255, 219, 205380, 94351, 34949, 772,
    34467, 10357, 284623, 111537, 161218, 282294, 136277, 287355, 53488, 222526, 243562, 94512,
    178919, 221354, 45865, 27448, 208717, 260681, 61750, 281582, 166238, 49409, 222242, 38853,
    112207, 480, 293807, 129464, 289948, 108822, 10458, 267945, 258414, 27573, 37834, 126932,
    38887, 49288, 150384, 95357, 97335, 107075, 400, 293949, 151066, 95148, 96128, 11495, 1652,
    28021, 81324, 49856, 35062, 1524, 158125, 286842, 280388, 5304, 28130, 64395, 375413, 1953,
    29562, 302542, 158687, 112497, 1361, 49578, 104534, 28360, 28372, 54070, 53792, 79949, 79653,
    11260, 111857, 126944, 277908, 81273, 300600, 158527, 209090, 218221, 140155, 378070, 170731,
    348670, 242315, 196009, 35078, 49609, 49636, 108876, 125779, 151035, 39881, 185745, 49599,
    70647, 81831, 348626, 96295, 271515, 178829, 200126, 71625, 327187, 116239, 290125, 28864,
    97505, 346720, 254972, 108003, 152144, 277890, 103734, 81564, 200393, 65440, 3099, 15223,
    159325, 31326, 241361, 197501, 273180, 17035, 35732, 178218, 250717, 206096, 85554, 36857,
    247224, 104417, 158372, 38103, 39843, 193500, 70954, 1299, 270044, 1638, 1782, 63301, 158296,
    79797, 81259, 67387, 186899, 177964, 292388, 223620, 139100, 243787, 261401, 130485, 286223,
    17821, 253536, 123688, 221190, 96636, 143158, 140669, 136783, 72316, 127452, 14398, 136815,
    268615, 117650, 304746, 196181, 316171, 15191, 299280, 111926, 181415, 212542, 109859, 15446,
    65569, 51002, 4664, 64228, 46499, 385085, 338174, 206687, 344251, 137482, 190232, 15624,
    301996, 3515, 31590, 244277, 261427, 162359, 36756, 62387, 153436, 399639, 273536, 140499,
    56131, 190307, 142439, 273606, 250548, 109956, 181737, 209393, 113505, 40487, 117276, 105188,
    3586, 103869, 137675, 131481, 65777, 5147, 5161, 350909, 226723, 153626, 128993, 224340,
    274829, 245162, 396925, 412529, 420240, 355784, 87861, 249801, 6961, 390906, 214324, 224695,
    407162, 167784, 349259, 289047, 285797, 424595, 278378, 415837, 88581, 202841, 108622, 420064,
    359429, 356032, 224807, 263985, 407225, 348206, 398930, 345346, 275547, 380713, 306740,
    354474, 225057, 361941, 8156, 8197, 76019, 328352, 51605, 324106, 8299, 24709, 399359, 377483,
    368110, 420198, 410605, 238715, 397345, 419116, 292065, 411750, 235241, 204592, 78524, 239223,
    405030, 93329, 100422, 390184, 324878, 249458, 122877, 354630, 412505, 61544, 428504]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [53383, 52530, 260671, 108348, 266306, 9990, 27266, 142032, 100653, 208122, 243482, 79378,
    235277, 94327, 69367, 285, 26870, 49358, 303824, 80044, 260749, 80113, 299040, 94745, 107780,
    168390, 70323, 189229, 103338, 43781, 100741, 79163, 136307, 150333, 158100, 1804, 37889,
    79868, 199669, 70254, 2002, 250326, 517, 12179, 368545, 35873, 294020, 112280, 125703, 107957,
    80181, 188166, 253630, 301601, 136592, 327115, 294010, 150786, 70915, 158006, 260868, 161518,
    95194, 95247, 12334, 11037, 70550, 39151, 71084, 163790, 158433, 104858, 360288, 268601,
    72303, 95606, 212233, 282554, 239870, 164565, 262371, 132187, 334342, 152758, 49019, 36701,
    206079, 331421, 206126, 262265, 136915, 123486, 31982, 186754, 274881, 330842, 313779, 402455,
    306455, 183520, 21983, 397036, 343185, 89318, 356200, 192445, 275825, 8069, 235181, 92055,
    404791, 419152, 126904, 389719, 205062, 404004, 377263]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [43, 26586, 315665, 52530, 260671, 93969, 9990, 258416, 94327, 335144, 100653, 39202, 303832,
    94198, 43715, 111563, 49358, 168390, 49274, 100741, 136307, 157914, 69367, 12179, 161518,
    253630, 294010, 12112, 129967, 368545, 125703, 53998, 95247, 111847, 11037, 1804, 167013,
    158151, 158433, 111369, 50021, 261557, 49758, 39721, 208286, 250326, 35682, 147654, 95606,
    294532, 212233, 15082, 239870, 159492, 49019, 40500, 131379, 206835, 274881, 330842, 313779,
    347011, 358492, 89318, 356200, 192437, 8069]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26586, 9990, 127260, 10005, 142032, 100653, 10848, 236139, 94327, 94745, 42766, 125531, 94198,
    111563, 49358, 168390, 270746, 148969, 43781, 107780, 70550, 199774, 35149, 189229, 199669,
    70254, 2002, 79163, 136307, 368545, 158100, 95258, 266620, 301601, 243482, 49274, 43645,
    12179, 129967, 35873, 158006, 290019, 107957, 28677, 167013, 80181, 188166, 280990, 136592,
    81571, 206079, 46656, 132641, 206118, 136915, 31982, 220099, 294020, 70915, 11166, 95194,
    44077, 48616, 3733, 139327, 357336, 229296, 29577, 209058, 209080, 250288, 50159, 138756,
    268601, 130669, 53111, 282205, 250385, 51012, 152758, 301853, 14597, 49019, 137521, 331421,
    217914, 131338, 123487, 131533, 346829, 159569, 206835, 380433, 417414, 402455, 361741,
    343185, 275825, 235181, 126904, 205062, 404004, 149844, 377263, 353819, 425671]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26586, 34493, 150244, 157798, 258416, 236139, 335144, 69367, 125531, 42766, 39202, 43781,
    69916, 111563, 270746, 291492, 150608, 37889, 199669, 148969, 136307, 157914, 281561, 70550,
    35149, 94198, 12112, 95258, 1804, 280905, 49758, 96327, 49274, 115415, 129967, 158006, 11166,
    161518, 28677, 48616, 39721, 253630, 250326, 35682, 206079, 46656, 325310, 147416, 44077,
    226556, 167013, 158151, 206337, 113026, 103627, 261557, 55611, 138762, 117520, 130669, 294532,
    239870, 123739, 49019, 137521, 210804, 217914, 144465, 131338, 136915, 123486, 346829, 361690,
    391479, 88553, 313779, 245478, 395794, 58728, 361741, 192212, 369882, 126709, 165147, 296851,
    315407, 8069, 106450, 308587, 277642, 394180, 377263, 353697, 410792]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26586, 108714, 69619, 78798, 63128, 100653, 127260, 311019, 42568, 270378, 78861, 128466,
    161381, 112091, 243482, 94274, 69753, 529, 34421, 161228, 94062, 142032, 79032, 107780, 480,
    10331, 142077, 78948, 205380, 94351, 220099, 107809, 235399, 38853, 68243, 772, 109185,
    150272, 279864, 136277, 101528, 111563, 266400, 34921, 199422, 287359, 10513, 45865, 49334,
    94512, 27448, 166236, 10458, 26740, 49358, 61750, 80181, 199669, 107849, 43645, 107197,
    249962, 229282, 27726, 267651, 49856, 27762, 299958, 272239, 158125, 53722, 139327, 100951,
    180315, 28719, 375413, 70449, 139874, 150805, 189304, 266581, 27534, 39881, 108391, 301601,
    70915, 290019, 107957, 12002, 147416, 158100, 95258, 70550, 162035, 28021, 280990, 271515,
    320625, 113026, 348670, 31083, 268185, 35873, 294020, 1361, 199239, 11166, 35080, 180322,
    70562, 168474, 142805, 199774, 1315, 266604, 261125, 300396, 29560, 200132, 277926, 101327,
    28864, 294236, 300600, 209080, 3965, 139100, 50159, 160851, 261311, 136592, 158687, 73105,
    221190, 268601, 40200, 304388, 261923, 131709, 357817, 201249, 67518, 98080, 317468, 237166,
    152758, 301853, 273536, 144313, 233947, 171100, 46656, 16017, 211037, 237225, 140563, 294413,
    31982, 104431, 28050, 101539, 128706, 28091, 39843, 28677, 229069, 44077, 1638, 109985,
    205829, 95278, 151035, 158296, 12162, 311090, 79797, 12265, 150931, 12843, 211766, 389756,
    116239, 408414, 329629, 67426, 103694, 277890, 108406, 302542, 81489, 168918, 253550, 291347,
    209611, 311149, 397521, 46437, 111877, 270126, 46890, 131640, 233864, 280802, 14362, 152276,
    130669, 378859, 143909, 17869, 340904, 190094, 341126, 360494, 36493, 126225, 53111, 15287,
    346752, 188508, 126001, 3246, 51012, 105069, 382933, 31542, 220430, 267090, 169281, 55946,
    267129, 200567, 273201, 82695, 282588, 83717, 300708, 299577, 102240, 110328, 299996, 84054,
    117228, 217914, 117252, 187833, 17533, 143650, 85476, 103869, 252984, 30566, 287262, 159569,
    295008, 206835, 354972, 186754, 412032, 162463, 396915, 422994, 74790, 227242, 323806, 415837,
    338631, 400717, 172620, 191998, 395254, 431837, 32962, 390031, 367772, 108622, 345265, 187287,
    427143, 126724, 343185, 275759, 275825, 8156, 390996, 328352, 324106, 77625, 246542, 249331,
    399359, 400031, 174816, 342597, 431394, 424549, 60987, 92787, 78524, 314658, 370439, 175194,
    363645, 384364, 366856, 279814, 404756, 404791, 246903, 111220, 334216, 126904, 298657,
    343135, 249462, 354630, 142701, 175611, 353819]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [37510, 69646, 34351, 34382, 266306, 34322, 279242, 150333, 266336, 69335, 94072, 64528, 81,
    94327, 243125, 53578, 38953, 258414, 45263, 112032, 69659, 79163, 377, 294002, 271381, 199696,
    260681, 377863, 64395, 189279, 360369, 70254, 103338, 72206, 127452, 11226, 125578, 136307,
    158372, 112280, 53878, 38214, 128759, 13612, 97505, 44159, 198200, 104876, 46351, 292388,
    223620, 17821, 103734, 29879, 164238, 81569, 140669, 50668, 97763, 304746, 374443, 64228,
    301996, 362015, 109944, 250549, 16364, 274829, 405329, 187237, 21191, 224807]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [34382, 34351, 34322, 10005, 266336, 85, 260681, 150244, 69659, 178919, 94327, 52611, 289948,
    79163, 38951, 97335, 45263, 150430, 37834, 282294, 38887, 243125, 53806, 271381, 64395, 70254,
    294002, 377863, 258414, 271481, 103338, 158527, 140155, 142247, 103734, 72206, 127452, 14597,
    126932, 287327, 136307, 49578, 158372, 49636, 1671, 48616, 205627, 38214, 327187, 186899,
    292388, 223620, 378070, 17821, 205747, 29879, 52760, 140669, 14398, 50668, 304746, 68712,
    374443, 31326, 117009, 368304, 64228, 338174, 143506, 136871, 190215, 137482, 15624, 301996,
    140499, 250548, 274829, 278378, 224807, 291295, 359147, 351540]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69646, 34351, 279242, 94376, 69335, 64528, 81, 205443, 150333, 150244, 66330, 248804, 294002,
    94839, 243503, 38953, 111317, 27192, 258414, 94747, 45263, 112032, 52611, 79163, 38887, 53775,
    70254, 27212, 112280, 1821, 271381, 282347, 11377, 103338, 127452, 14597, 282294, 287327,
    11226, 125578, 136307, 158372, 97326, 269902, 68525, 1208, 101638, 163773, 293976, 111353,
    38214, 128759, 72839, 158490, 159009, 72893, 186899, 104876, 46351, 101869, 101878, 103734,
    164238, 180639, 211909, 52760, 50668, 29958, 97763, 144047, 206624, 84902, 338174, 362015,
    250720, 30422, 29204, 271426, 292201, 187237, 378323, 75591, 283552, 224807, 89172, 389631,
    188850, 124838, 225059, 402609, 121816, 174775, 77715, 60959, 319980, 287188, 298678, 410799]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [10005, 94376, 94198, 85, 69335, 205420, 150244, 94839, 377862, 150430, 52611, 286885, 112032,
    79162, 38887, 112127, 38953, 97335, 45263, 70254, 104572, 11377, 53809, 103338, 27212, 287327,
    11226, 136307, 271381, 205627, 53775, 111353, 158527, 108947, 140155, 103451, 127452, 14597,
    30673, 158372, 97326, 269902, 1413, 70967, 48616, 1208, 163773, 70655, 271481, 72839, 229296,
    377316, 158490, 186899, 46351, 223620, 101869, 378070, 164238, 140669, 177086, 136815, 97763,
    144047, 368304, 273180, 194228, 64228, 362015, 83871, 14646, 250548, 30422, 201444, 249600,
    326506, 248372, 227230, 345056, 363098, 338864, 89172, 376624, 361941, 59225, 174775, 316876,
    319980, 351540, 394180, 298678, 38737]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [26586, 34322, 69619, 78798, 10005, 85, 127260, 311019, 205596, 205420, 243482, 150244, 94198,
    125531, 161218, 142032, 44557, 78948, 480, 10357, 112127, 205380, 34949, 38855, 236139,
    322201, 45865, 42766, 43781, 49288, 111563, 270746, 279864, 28305, 287327, 95357, 35149,
    180315, 199669, 49274, 61750, 139327, 293807, 377862, 150608, 28719, 205627, 70550, 150430,
    95148, 48616, 49599, 271481, 142970, 11150, 128706, 35244, 35971, 28372, 107957, 158100,
    299126, 3733, 1953, 377563, 161440, 158527, 140155, 301601, 129967, 199239, 11166, 193500,
    270044, 70801, 1524, 12002, 229069, 125779, 29560, 226759, 300600, 3965, 13216, 101869,
    378070, 65330, 149158, 348670, 67457, 73105, 138762, 294020, 49578, 11988, 290019, 49636,
    286842, 1671, 167013, 79797, 50002, 344232, 112984, 178829, 327187, 116239, 285695, 186899,
    209080, 209100, 351903, 139100, 205747, 261280, 302542, 236629, 304073, 253550, 136592, 81564,
    52760, 304314, 304388, 190068, 15287, 43254, 67518, 316573, 237166, 344251, 14597, 15771,
    244124, 273536, 109910, 131338, 209393, 201444, 31982, 104431, 150745, 28091, 115866, 35080,
    28677, 44077, 11260, 12162, 229296, 299221, 233864, 140669, 280802, 130669, 14398, 136815,
    82541, 159254, 109859, 305039, 294808, 188508, 282205, 201249, 117009, 368304, 126001, 273180,
    105069, 64228, 5541, 158789, 5558, 46499, 272945, 229753, 83681, 169281, 143506, 270578,
    152697, 137482, 109036, 15624, 132327, 31590, 14574, 300708, 177426, 83871, 102240, 83902,
    181563, 290841, 237192, 291620, 210804, 46656, 144452, 250548, 217914, 210797, 123450, 18118,
    110342, 48587, 5062, 74077, 103869, 141042, 123487, 138860, 30566, 346829, 350909, 295008,
    74251, 117347, 84334, 412040, 245162, 350565, 380433, 396925, 420240, 74790, 128021, 361690,
    390892, 391479, 323806, 345056, 172620, 88568, 365939, 194812, 423518, 383149, 381071, 363098,
    356032, 58728, 361741, 89038, 154684, 345346, 386289, 264129, 290501, 154926, 59140, 376624,
    259676, 426843, 183835, 275825, 225059, 361941, 390992, 324106, 257791, 92015, 121971, 326280,
    138341, 366744, 100200, 333453, 321637, 239092, 175281, 351540, 335085, 425658, 141852,
    277642, 334216, 394180, 149844, 211399, 234949, 377263, 45145, 419289, 314854, 247933, 428504,
    425671]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [266336, 78861, 128466, 161381, 69659, 48813, 69710, 27138, 260681, 34421, 178919, 94062,
    107809, 270378, 94351, 772, 52611, 208505, 199422, 282294, 243562, 43623, 49251, 10848,
    266400, 27726, 10513, 289948, 108822, 37834, 10458, 94512, 189229, 107075, 38887, 26740,
    43645, 136307, 136277, 27448, 34921, 158006, 97335, 80181, 375413, 188166, 70254, 108391,
    126932, 49358, 53792, 79949, 1315, 2002, 12179, 1361, 158125, 95258, 96128, 64395, 277908,
    271515, 113026, 17821, 158687, 206623, 261923, 241361, 301853, 206118, 49856, 150805, 158372,
    266581, 39843, 11495, 199774, 151035, 108382, 39881, 28130, 150931, 258414, 261125, 280990,
    81259, 71625, 218221, 81324, 223620, 272200, 277890, 261401, 286223, 50159, 103734, 291347,
    152221, 273349, 136783, 127452, 123739, 304746, 53111, 346752, 31326, 3246, 51012, 17035,
    98080, 144139, 105130, 267090, 190232, 152758, 3515, 43282, 49019, 36756, 153436, 233947,
    140499, 299996, 17533, 113505, 117276, 159569, 274829, 363997, 278378, 415837, 191998, 402455,
    224807, 263985, 187287, 203098, 343185, 8156, 235173, 291295, 246542, 427941, 78524, 138443,
    384364, 126904, 404827, 249462, 354630, 353819]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37510, 157742, 34493, 78861, 266336, 27138, 69658, 48813, 94062, 69710, 78986, 27060, 69367,
    157798, 772, 260681, 69990, 175717, 258416, 243562, 115415, 34467, 94351, 281561, 108822,
    178919, 49251, 376002, 37834, 157914, 27448, 35309, 289948, 126932, 49856, 96327, 96128,
    54023, 64395, 34979, 107075, 277908, 49758, 115549, 1361, 104534, 97335, 151066, 95258, 11495,
    158151, 81324, 35682, 197501, 62387, 153436, 273606, 226710, 206096, 340066, 293949, 39843,
    161518, 70954, 1638, 1782, 108382, 5304, 39881, 348626, 206337, 81259, 71625, 67387, 103627,
    261401, 286223, 242293, 17821, 170731, 50632, 136783, 127452, 196181, 31326, 241361, 260280,
    17035, 35732, 3515, 301852, 36756, 279403, 137521, 206079, 325310, 132680, 113505, 40479,
    117276, 159583, 330001, 128993, 249801, 245478, 428433, 426176, 426099, 263985, 417940,
    348206, 165147, 343199, 296851, 306740, 51605, 307887, 77547, 24709, 326233, 430832, 122459,
    308587, 319161, 343012, 211385, 354630, 410792, 412505, 43527, 61544]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [34493, 69658, 128466, 161381, 205441, 48813, 103042, 27138, 26684, 772, 107813, 79032, 94062,
    34421, 94351, 52611, 69990, 199422, 94839, 208505, 69753, 10458, 43623, 199364, 79162, 34921,
    10331, 44637, 125596, 266400, 54023, 27448, 375413, 53775, 43645, 34979, 27762, 108391, 49856,
    260950, 1315, 176014, 12265, 80181, 49358, 101543, 269902, 124589, 180322, 95258, 11504,
    271381, 150931, 104572, 72839, 271515, 222786, 13719, 113026, 242293, 50159, 29879, 73121,
    127452, 346752, 98094, 382933, 301853, 233947, 30673, 267651, 150805, 266581, 44737, 39843,
    70967, 300573, 158125, 151035, 158296, 70655, 261125, 280990, 180811, 261522, 300396, 348506,
    211766, 408414, 104876, 218221, 159142, 108406, 291347, 158687, 103451, 221190, 397521, 40200,
    273349, 46890, 97763, 123739, 360494, 107224, 53111, 322784, 3246, 14546, 40378, 220430,
    144155, 273201, 167536, 110248, 152758, 43282, 49019, 17346, 294928, 299996, 14646, 211037,
    30422, 208234, 17533, 40501, 62524, 131380, 85476, 159569, 193848, 128993, 318107, 191998,
    187287, 89172, 364739, 343199, 346413, 75694, 8156, 235173, 291295, 314434, 246542, 174775,
    265337, 424549, 265642, 373817, 92787, 78524, 319980, 308587, 246903, 298657, 249462, 354630,
    326422]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [37510, 166769, 34493, 69658, 161381, 205441, 27138, 48813, 199364, 34421, 79032, 107813, 26684,
    69990, 175717, 258416, 199422, 208505, 281561, 178919, 266400, 64076, 79162, 44637, 128524,
    80469, 125550, 54023, 158024, 104572, 35309, 289948, 158077, 375413, 126932, 115549, 94622,
    34979, 94839, 208247, 1315, 348506, 408414, 96327, 150716, 260950, 28226, 95258, 11504,
    271381, 150931, 70655, 111346, 222786, 13719, 242293, 158687, 73121, 30673, 266581, 44737,
    161518, 124589, 70969, 35997, 108382, 158298, 128648, 97478, 261522, 179351, 271515, 211766,
    81259, 220810, 371559, 261401, 50159, 158341, 317661, 40200, 46884, 218248, 247174, 83254,
    322784, 3246, 197501, 53139, 218399, 167536, 3515, 301853, 14646, 30422, 85476, 84201, 117941,
    159583, 3648, 170622, 163964, 364637, 426176, 172928, 187287, 165147, 380713, 89172, 364739,
    343199, 219314, 225148, 285134, 249298, 219614, 246542, 174910, 160327, 265642, 373815,
    427941, 122459, 373421, 382922, 228009, 211385, 429226, 354630, 410792]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [26586, 37510, 315665, 34322, 112235, 43849, 293748, 157951, 79176, 115404, 208662, 123076,
    78942, 69367, 205429, 199433, 26826, 34745, 124438, 27060, 94198, 26849, 34420, 175717, 93986,
    27168, 115415, 42766, 111563, 448, 61605, 94014, 69862, 37637, 281561, 333723, 260157, 287355,
    198487, 198452, 199465, 107105, 258416, 79495, 376002, 311417, 396004, 314918, 221954, 205478,
    27882, 46095, 48875, 293807, 267945, 166238, 266658, 11864, 229055, 287971, 222498, 222242,
    39419, 267635, 229036, 268152, 317571, 258414, 281582, 68288, 310175, 289948, 52732, 107124,
    64700, 317548, 49465, 189512, 27745, 80301, 193500, 70954, 1638, 70647, 272089, 61750, 196009,
    100997, 43915, 44077, 107056, 1299, 48918, 66980, 125779, 108382, 150608, 114823, 129967,
    64162, 115745, 42731, 112497, 49576, 260874, 261040, 1524, 95148, 28404, 101543, 111847,
    63301, 70851, 198628, 268130, 128638, 1105, 151066, 28372, 1155, 115833, 158151, 49872, 95357,
    35117, 1698, 125703, 161518, 79949, 193456, 1718, 161371, 49636, 286842, 151035, 80081,
    268235, 11042, 108754, 150745, 28360, 36077, 357750, 348772, 228323, 112936, 80774, 104795,
    2556, 205733, 81831, 348626, 300600, 96327, 43984, 341059, 404019, 39733, 62228, 302605,
    54448, 319440, 164120, 292373, 167304, 54473, 178008, 351637, 82313, 142117, 2338, 250140,
    109675, 188307, 61849, 243625, 111369, 104822, 2604, 243597, 71214, 304675, 54120, 13819,
    290125, 81947, 343933, 103627, 104683, 249719, 292388, 39721, 197265, 101174, 261352, 236526,
    2850, 166306, 71829, 167073, 291543, 161914, 166285, 82242, 188434, 16409, 340883, 4088,
    187104, 180835, 50632, 180850, 300445, 218248, 195847, 14398, 273390, 302360, 74372, 84554,
    241361, 260280, 127113, 197501, 73835, 309089, 243957, 64228, 15558, 360538, 364962, 330374,
    123806, 126330, 109910, 350398, 294675, 331543, 97101, 205810, 16109, 3769, 211571, 109631,
    126966, 197562, 209452, 149151, 12757, 3850, 269650, 46770, 148779, 223541, 96295, 49732,
    344234, 72859, 266726, 81259, 71625, 180356, 180596, 186899, 346720, 74310, 151306, 198212,
    71807, 12947, 189233, 63371, 198672, 201081, 46365, 5331, 112473, 201163, 304019, 73010,
    351903, 72016, 220810, 148998, 151505, 139092, 302542, 67457, 253550, 46859, 123688, 96636,
    239855, 268591, 143158, 303242, 95963, 280473, 143177, 229877, 136783, 194125, 229677, 162158,
    130669, 84519, 186407, 268340, 143860, 292492, 123720, 187787, 405411, 284768, 65183, 41038,
    15267, 153305, 4371, 15304, 340086, 43219, 304813, 49831, 126243, 16948, 84839, 159369,
    144065, 15497, 105069, 55190, 268430, 3304, 132098, 48930, 82685, 149276, 260306, 248641,
    131103, 252908, 190232, 312993, 310264, 152831, 36714, 312919, 198755, 218135, 62387, 170528,
    51095, 181563, 164403, 351017, 41237, 123435, 206089, 125428, 123861, 102317, 210804, 250548,
    30382, 261451, 147542, 153525, 126352, 325310, 209384, 149328, 126379, 17557, 18118, 18142,
    346791, 322848, 85533, 85554, 74196, 261067, 116644, 320604, 46791, 261522, 405396, 96315,
    163867, 169198, 66491, 74323, 123341, 147326, 46408, 261401, 286223, 149158, 205747, 149009,
    66530, 72123, 139417, 292505, 54583, 266780, 258503, 244019, 56296, 35682, 84438, 167413,
    280802, 389146, 281675, 83180, 190068, 109859, 68712, 72531, 273136, 15362, 73764, 83614,
    74559, 240730, 196234, 83681, 193817, 259759, 98106, 291688, 85016, 304531, 144204, 304547,
    152773, 3515, 144271, 162359, 175855, 405722, 15923, 47084, 110308, 237192, 291620, 218477,
    201396, 17481]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [226710, 206096, 16140, 116570, 209393, 97153, 105184, 270966, 363941, 17620, 43305, 132742,
    43312, 84235, 62060, 5168, 330389, 356706, 348763, 247225, 74239, 74580, 97281, 163964, 84334,
    170145, 68634, 136686, 136994, 299221, 169784, 96585, 294100, 127862, 143934, 374443, 241151,
    284889, 96934, 320178, 85759, 17144, 237166, 259760, 235686, 370723, 315045, 167602, 244277,
    312224, 97039, 178218, 54719, 123450, 40500, 16167, 110342, 171115, 51195, 4981, 3619, 72730,
    290265, 317856, 273714, 196680, 262429, 273729, 196689, 273772, 190632, 18226, 132819, 390718,
    392052, 409618, 402414, 375297, 319572, 400660, 426558, 392694, 273902, 364158, 368343,
    273931, 221555, 390753, 302697, 236057, 44390, 98565, 415811, 341441, 398703, 400145, 368636,
    5948, 182184, 234032, 105989, 375870, 305372, 383625, 325858, 188634, 115193, 316253, 113935,
    316042, 315204, 389120, 255345, 247315, 213401, 400162, 309459, 285029, 6285, 425528, 191075,
    150182, 235784, 408744, 222445, 310665, 63841, 57045, 19336, 202021, 369704, 426050, 269008,
    313418, 319687, 310674, 62574, 234189, 133537, 360333, 202198, 269058, 374234, 283131, 137977,
    138013, 369156, 374477, 213724, 369756, 331426, 124040, 251341, 202275, 400202, 320892,
    394585, 87315, 260323, 207031, 124086, 118723, 125370, 241551, 376378, 138122, 259304, 365782,
    210819, 365837, 194617, 110606, 115264, 182714, 332193, 213993, 146222, 414140, 329751,
    207278, 87664, 331484, 87695, 274751, 383843, 6850, 395959, 6908, 172112, 150016, 207306,
    417847, 387705, 128993, 412751, 245162, 274846, 32603, 127976, 362754, 361448, 182855, 341626,
    98945, 396915, 32657, 415398, 365113, 389248, 227208, 269130, 191625, 227249, 224591, 415183,
    75283, 255204, 335262, 433396, 58164, 311820, 326008, 248634, 110734, 382003, 355046, 187562,
    67782, 256800, 374902, 433045, 345054, 32806, 7488, 410852, 410768, 75571, 426175, 326475,
    253375, 364637, 202763, 313779, 334282, 327961, 269193, 426176, 381071, 168715, 154446,
    256930, 362971, 345154, 393126, 336179, 365996, 202841, 334389, 365340, 255248, 418877,
    418579, 347048, 338813, 388222, 202991, 321715, 330506, 58728, 340480, 406817, 326937, 326762,
    289199, 177711, 306561, 179179, 172949, 428225, 89083, 348206, 282146, 267511, 58910, 22142,
    419641, 409020, 389303, 430308, 356115, 165147, 264125, 231705, 89162, 323973, 275630, 264163,
    99212, 421148, 126751, 214841, 367134, 296851, 424668, 259668, 395584, 249871, 225032, 183835,
    225057, 225148, 173317, 76034, 324106, 249901, 120302, 394801, 354231, 128140, 428535, 22689,
    339072, 220688, 89772, 22736, 247907, 215203, 363259, 361523, 275957, 285142, 375336, 22774,
    353010, 242234, 365376, 306984, 184071, 228760, 179029, 238097, 173679, 342165, 397164,
    414853, 23365, 370032, 194975, 246104, 358723, 189007, 336575, 41921, 69164, 429142, 174110,
    234446, 195049, 168121, 195091, 60095, 33523, 297311, 267543, 215752, 99703, 370194, 215787,
    192980, 23726, 426217, 397217, 345529, 187373, 203828, 403560, 41995, 281886, 234512, 215895,
    297424, 90979, 373197, 207689, 246218, 421851, 106633, 187479, 337249, 318728, 387240, 63874,
    276544, 414531, 399916, 121277, 303469, 121305, 207746, 33683, 343658, 297555, 99792, 337340,
    24087, 418327, 430343, 234548, 307568, 393361, 398538, 77109, 340596, 424473, 47781, 232446,
    359621, 397288, 91457, 24354, 60611, 228798, 403628, 336803, 430365, 372083, 340340, 339596,
    427508, 366476, 384180, 354909, 99979, 204344, 425596, 9813, 410547, 9879, 77472, 43468,
    403666, 336860, 77547, 249275, 286542, 102904, 219614, 324543, 396556, 399330]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1,
  0) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [351803, 232594, 420177, 24709, 134205, 350691, 331249, 141440, 141469, 297885, 47853, 357317,
    249331, 216466, 342568, 399359, 366553, 307973, 375121, 297934, 160222, 185136, 426694,
    253465, 377483, 354291, 204413, 342851, 353528, 33831, 252425, 25306, 185184, 280698, 33843,
    25332, 25349, 25370, 253858, 25430, 134878, 210529, 269472, 400086, 122310, 411750, 279768,
    252514, 398469, 293726, 185339, 278929, 126839, 122459, 387037, 321954, 271961, 359530,
    135576, 241910, 406403, 308587, 329391, 298557, 370549, 93189, 175361, 334405, 373396, 61216,
    37408, 303595, 395678, 149811, 93283, 382922, 243107, 329469, 266061, 390184, 211385, 61339,
    63035, 149871]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1,
  0) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, 2) (1, 1, 0)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [111274, 43, 285602, 26601, 69619, 34395, 157742, 85, 94081, 27138, 161797, 100774, 94143,
    69710, 178919, 94228, 193316, 69916, 266336, 26939, 68232, 78948, 78986, 111537, 10357,
    282294, 157871, 49255, 400, 126932, 43715, 480, 100760, 94470, 303832, 43628, 48813, 260681,
    27395, 70111, 34794, 94182, 269881, 39202, 260271, 34467, 189455, 157798, 161218, 49288,
    291492, 199448, 94038, 106985, 69803, 63140, 179927, 44646, 136366, 319, 38910, 335144,
    302306, 44566, 357214, 188158, 303852, 208717, 63175, 27124, 768, 79285, 45869, 150529,
    220091, 79309, 49609, 100847, 180209, 104553, 104417, 28064, 12112, 40548, 39050, 94016,
    94997, 260920, 160784, 39134, 71518, 1573, 115866, 270044, 95620, 54070, 300274, 108876,
    158424, 28604, 61771, 317048, 158527, 159054, 81324, 43120, 17833, 294532, 239870, 293949,
    97310, 35062, 104534, 49892, 38103, 124606, 35997, 53792, 48908, 1652, 1782, 299013, 44755,
    11260, 280388, 12162, 38989, 292425, 29400, 81795, 1953, 277908, 272727, 49172, 116239,
    270005, 49758, 253630, 158576, 348670, 95586, 73231, 95974, 212484, 226903, 68701, 344126,
    305039, 200418, 161978, 177289, 187630, 137482, 229839, 309208, 158372, 3703, 35925, 53998,
    107968, 11828, 43749, 79653, 167013, 150927, 260855, 11075, 49648, 64395, 2322, 68409, 97366,
    239606, 28764, 170685, 80683, 103559, 2511, 268126, 36182, 158973, 228089, 322557, 187062,
    50424, 197591, 167266, 250651, 250230, 117411, 28864, 50021, 261557, 55611, 108003, 28901,
    101333, 250156, 140155, 17821, 181290, 170731, 208286, 228101, 81564, 250326, 372227, 226596,
    14994, 131689, 84474, 282518, 147654, 168596, 151637, 273019, 136815, 44891, 268615, 105410,
    341115, 16600, 130860, 144015, 65196, 294787, 222283, 180672, 15356, 31326, 50178, 15446,
    3262, 273180, 65609, 151838, 311463, 35732, 369356, 126295, 186027, 170455, 209259, 131023,
    144087, 385085, 304860, 167534, 3387, 301983, 344251, 65623, 63452, 241405, 15624, 375464,
    301996, 50247, 83822, 294969, 123909, 281073, 181737, 311673, 40487, 117276, 131379, 103869,
    385433, 84189, 65777, 153037, 16330, 206835, 206197, 348744, 3671, 102354, 164805, 327400,
    292542, 118212, 365746, 387630, 234159, 274386, 396853, 274881, 427284, 412529, 330842,
    291755, 296278, 390892, 348188, 416494, 315350, 183315, 88553, 425855, 424067, 7557, 306405,
    423272, 21676, 395794, 359429, 356032, 347931, 397079, 306740, 379161, 192409, 347234, 361941,
    8069, 89553, 328320, 306823, 106424, 51605, 385847, 423539, 401679, 375113, 356485, 232685,
    307949, 185113, 174843, 92036, 122200, 370418, 66116, 204592, 277258, 252555, 175151, 141691]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [48101, 94223, 9954, 48508, 100653, 157769, 38853, 27573, 37543, 69659, 38887, 289969, 285629,
    239, 115374, 13432, 95606, 294010, 35882, 34849, 129948, 101588, 96128, 11495, 12017, 158296,
    1804, 79540, 28446, 81699, 12381, 16439, 152144, 152225, 72248, 143215, 277973, 147682, 29942,
    117639, 377891, 197661, 159492, 31643, 138836, 348911, 244830, 414090, 133633, 349036, 134425,
    92055, 252490]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [48101, 94223, 69990, 48508, 100653, 285, 43857, 69658, 111305, 37543, 139906, 285629, 239,
    48239, 109356, 69637, 289969, 95606, 95466, 68477, 64662, 294002, 35882, 1592, 34849, 12334,
    101588, 11495, 150636, 1804, 280362, 149117, 200791, 247867, 12381, 110008, 170184, 152144,
    300089, 14145, 208259, 36334, 117520, 29942, 378835, 4431, 72544, 197661, 180992, 5572,
    159492, 295094, 419847, 244830, 133633, 416769, 372691, 391984, 400288, 92055, 345797, 416161]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [48101, 125531, 9954, 69990, 48508, 157769, 69659, 38853, 49274, 48239, 239, 48616, 38120,
    115374, 377862, 1592, 129948, 101588, 147416, 96128, 11495, 158296, 79540, 200791, 140218,
    261103, 12381, 39916, 110008, 16439, 152144, 158687, 117520, 143215, 65209, 377891, 46490,
    138836, 295094, 218623, 348911, 252490]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [48101, 94223, 125531, 69990, 100653, 157769, 285, 43857, 69658, 37543, 49274, 109356, 285629,
    48239, 139906, 115374, 35882, 200791, 95466, 272033, 1592, 34849, 10936, 101588, 48616,
    227848, 280362, 149117, 12381, 39918, 110008, 16439, 14145, 163168, 36334, 117520, 72544,
    46490, 197661, 5572, 159492, 171272, 421552, 244830, 372691, 416161, 157109]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [111274, 48101, 41, 26601, 100653, 9990, 69658, 157742, 37543, 94228, 285629, 48813, 94223,
    69990, 268024, 94081, 260271, 266336, 220091, 69637, 94038, 260681, 85, 52581, 319, 64468,
    44637, 39118, 267993, 285, 111305, 27124, 111537, 260689, 340521, 43628, 64061, 157798, 43857,
    189455, 45869, 79285, 79309, 63136, 49251, 480, 108829, 44566, 157871, 43715, 48239, 44557,
    289969, 109464, 139954, 124499, 302306, 63175, 126932, 139906, 195263, 94016, 109356, 104417,
    35882, 95620, 95466, 103488, 294002, 260920, 12112, 97310, 101588, 107966, 1215, 29400, 96227,
    71518, 79627, 150636, 280362, 163770, 64395, 200791, 81634, 222717, 1909, 247847, 3826,
    372227, 226596, 17833, 95586, 73231, 261970, 64662, 94997, 28048, 104534, 52809, 80510, 1592,
    38103, 34849, 35997, 30721, 300274, 108876, 163881, 48908, 64914, 63323, 40548, 227848, 79542,
    61771, 149117, 107306, 127698, 97376, 28764, 80683, 112618, 12712, 169878, 110008, 170188,
    221369, 14145, 163168, 103705, 36334, 181290, 73076, 96614, 206586, 250326, 117468, 130582,
    233724, 72219, 400913, 117520, 168596, 176100, 151637, 29942, 378835, 83127, 115045, 129193,
    362126, 244315, 226903, 65196, 344126, 15356, 137357, 72544, 197661, 180992, 200418, 3262,
    35732, 170455, 131023, 144087, 5572, 170976, 148795, 151987, 229839, 333772, 39819, 85835,
    85414, 63658, 40487, 294370, 107565, 153044, 5263, 223512, 206835, 278271, 330001, 212899,
    311209, 250893, 419847, 171449, 148138, 312315, 372691, 67700, 194582, 430675, 141406, 194663,
    87660, 413173, 172110, 114261, 385847, 389315, 391984, 307949, 297953, 100178, 265311, 400288,
    122200, 165615, 416161, 204592, 252555, 157109, 430832]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [285602, 27138, 34395, 94143, 48508, 161218, 103360, 103063, 49288, 282296, 104553, 39050,
    100760, 299112, 101085, 54070, 49609, 12162, 167013, 243334, 247867, 2511, 36182, 300089,
    208259, 17821, 348670, 81564, 95606, 277973, 16600, 190102, 305039, 161978, 301983, 159492,
    147512, 309208, 421552, 416769, 77527, 375113, 92036]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [102994, 66776, 94143, 10091, 108705, 27700, 161218, 293838, 52571, 79242, 103360, 157882,
    147136, 136366, 282296, 44580, 106960, 104553, 27570, 70070, 2322, 34671, 12287, 101085, 1800,
    112368, 95438, 180525, 378819, 304258, 40731, 17821, 81564, 236872, 147512, 331881, 235803,
    255446, 422577, 207237, 214082, 77527, 401679]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [285602, 66776, 108705, 34395, 94143, 157769, 161218, 136366, 157882, 49288, 100760, 103360,
    39050, 27570, 49274, 106960, 104553, 52571, 208247, 2511, 348670, 81564, 273326, 217983,
    218266, 97763, 84764, 236872, 167534, 131151, 421552, 268778, 423539, 375113, 91985]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [102994, 66776, 108705, 136219, 136366, 157882, 68311, 147136, 11405, 79242, 103360, 104553,
    27570, 293776, 106960, 94847, 61678, 139320, 52571, 34671, 1625, 140026, 101085, 95509,
    208247, 79797, 180525, 378819, 40661, 123631, 273326, 218266, 73344, 84764, 236872, 147512,
    131151, 294969, 85476, 249600, 66638, 235803, 422577, 146271, 421095, 423539, 134295, 378265,
    121950]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [111274, 69619, 166769, 34395, 69658, 157769, 85, 111816, 94228, 34493, 161797, 114842, 150244,
    69990, 125131, 260271, 48813, 199446, 78948, 34545, 49288, 125531, 69916, 205441, 126932,
    243476, 49274, 104075, 157798, 480, 94470, 10357, 94038, 68232, 106985, 112127, 100758, 63140,
    139328, 26939, 277817, 44557, 115374, 94839, 199518, 64076, 270746, 125550, 236139, 28305,
    37934, 27395, 128524, 70111, 272285, 34979, 302310, 94016, 161218, 79309, 115549, 104311,
    95027, 115846, 139954, 150564, 136366, 104227, 205627, 43857, 150529, 35149, 317048, 150430,
    39238, 44646, 139906, 272033, 270044, 357214, 39050, 80174, 49491, 11988, 150782, 70550,
    299013, 211517, 97310, 161418, 49892, 1101, 70969, 48908, 48616, 40548, 28719, 79540, 189560,
    169237, 348506, 206337, 49758, 158527, 377862, 35997, 95620, 108876, 45381, 28258, 38120,
    167013, 79797, 49648, 49599, 81634, 80933, 354398, 261103, 110008, 13579, 194047, 285695,
    270005, 55624, 28901, 304073, 226872, 84494, 117520, 118018, 5558, 273566, 94997, 35062,
    261039, 38103, 35080, 70801, 101588, 94622, 36002, 1671, 44755, 285724, 200791, 28764, 170685,
    239770, 62202, 142932, 128648, 293492, 2586, 206323, 340633, 209080, 36260, 73231, 218266,
    112745, 167445, 255768, 305039, 365427, 50188, 372523, 167534, 315093, 3387, 137482, 309208,
    138836, 361643, 83871, 175824, 83902, 290044, 190284, 142439, 46656, 147866, 97073, 206797,
    217914, 14703, 85502, 74564, 194364, 35925, 321884, 1625, 107968, 70981, 28699, 150636, 1218,
    196564, 149125, 130127, 54766, 179351, 327187, 71741, 101869, 71428, 40745, 378070, 39770,
    242293, 261280, 81508, 54968, 105358, 235495, 217983, 131689, 84474, 151637, 82553, 242434,
    16552, 273084, 66811, 284864, 188508, 84809, 322784, 151747, 16928, 72575, 415018, 177289,
    164305, 206057, 143506, 187630, 301983, 110248, 65623, 67567, 201361, 132327, 14582, 301852,
    14597, 326869, 196661, 226701, 117202, 404902, 244172, 31819, 103828, 62486, 132680, 294969,
    85835, 170565, 40487, 73982, 201444, 30474, 4998, 348157, 340066, 103869, 46230, 141042,
    346829, 350909, 16339, 5249, 313150, 348744, 3667, 128985, 66638, 170622, 351971, 426332,
    262473, 218619, 421552, 268778, 413751, 331806, 362450, 218788, 365709, 133455, 395699,
    145372, 365746, 387630, 201998, 337480, 171744, 87022, 110514, 118600, 331388, 47327, 125341,
    424299, 20096, 32416, 210014, 356966, 133967, 395198, 141392, 6803, 146271, 172110, 207281,
    336064, 283245, 363902, 287292, 390892, 327868, 408896, 251712, 275149, 251840, 425855,
    424067, 306405, 287770, 254430, 402448, 426099, 328063, 416558, 192155, 359429, 361741, 89038,
    417940, 430981, 419494, 172977, 345346, 406113, 203214, 89248, 388564, 75725, 264243, 379161,
    192385, 186183, 192409, 361941, 328320, 378593, 423539, 424486, 232637, 174843, 285913, 78320,
    66116, 258102, 284412, 430832, 135179, 253517, 233207, 242734, 430052, 234881, 330753, 277642,
    205034, 141864, 355143, 226268, 401930, 394180, 138595]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [49204, 60, 157742, 9954, 199391, 157871, 78986, 10005, 27138, 43628, 44566, 43715, 34949,
    260681, 178919, 179927, 49251, 205380, 38910, 111537, 270, 139862, 335144, 266336, 69803,
    94182, 772, 34467, 285670, 53749, 101222, 159054, 34410, 193316, 400, 1652, 280388, 54023,
    158024, 161440, 48508, 27124, 38855, 157826, 12017, 1215, 63321, 5304, 158424, 39881, 127512,
    280905, 253958, 116239, 28864, 55611, 158576, 272497, 294532, 43254, 273606, 322811, 63175,
    45869, 104534, 209411, 1382, 35244, 28677, 79641, 150760, 11260, 150927, 260855, 61771,
    377563, 361624, 12812, 271515, 221477, 272727, 117405, 222868, 48976, 117468, 13394, 95974,
    31326, 15446, 3262, 273180, 14574, 153436, 15891, 137521, 152880, 369270, 144391, 299991,
    132624, 227869, 299589, 144465, 117276, 131379, 260633, 153037, 214208, 88553, 88924, 338846,
    126709, 429596, 290524, 41845, 51605, 285134, 232685, 326233, 399390, 204592, 157109, 330988,
    135648, 233321, 210581, 226276, 326338]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 26601, 108705, 94143, 27138, 157871, 178919, 340026, 94081, 78986, 157742, 111537, 285,
    157882, 43715, 10186, 303832, 49251, 210751, 179927, 169467, 79242, 27570, 44566, 38910,
    189455, 335148, 69803, 34467, 400, 291492, 103360, 285629, 157826, 35882, 1215, 124499,
    163701, 109356, 52571, 193316, 260681, 27124, 272401, 29400, 294532, 48239, 71518, 1382,
    53998, 280388, 12162, 63323, 95586, 168596, 63658, 249600, 106960, 45869, 104534, 142162,
    294046, 163885, 43749, 53749, 11260, 208247, 95534, 227848, 163770, 64395, 351574, 292425,
    239606, 256044, 123295, 103559, 97408, 211766, 272727, 253958, 116239, 72893, 50021, 261557,
    46340, 56282, 49765, 137100, 147654, 95974, 270200, 65196, 130892, 236872, 180672, 3262,
    273180, 85026, 294898, 294370, 147577, 55545, 107565, 223512, 206835, 206197, 350929, 206211,
    112901, 74258, 125297, 292542, 262549, 312315, 213982, 214082, 296544, 381202, 253328, 88553,
    159793, 413214, 397079, 89426, 316449, 122200, 204592, 157109]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49204, 60, 208505, 127260, 9954, 205420, 52571, 10005, 157871, 27138, 199364, 34847, 178919,
    179927, 69803, 270, 199669, 205380, 44637, 227848, 166963, 80209, 34410, 79162, 26731, 107813,
    158024, 101222, 222786, 48508, 27124, 279864, 260950, 208247, 54023, 161440, 159054, 38855,
    400, 44737, 128706, 28091, 290019, 12017, 158298, 63321, 11504, 49951, 97478, 193670, 13719,
    253958, 223236, 304388, 43254, 171020, 193316, 294020, 150716, 3703, 209419, 1382, 71058,
    28677, 79641, 281642, 150760, 12162, 127512, 361624, 200948, 12812, 211766, 221477, 201623,
    48976, 73105, 101931, 302609, 13394, 40801, 83254, 236872, 115102, 310494, 3262, 273180,
    14574, 137521, 14646, 227869, 322811, 38503, 201428, 350565, 380433, 214208, 114285, 296618,
    296651, 108596, 88924, 281721, 296714, 364739, 264129, 343199, 285134, 232685, 257791, 377469,
    265642, 207880, 329409, 228009, 226276]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [108705, 10005, 48162, 142043, 199391, 93929, 52571, 199364, 301592, 340026, 78986, 310425,
    178919, 34410, 157850, 293776, 124417, 111537, 285629, 48508, 169467, 303832, 208133, 26731,
    69874, 27570, 107813, 44637, 189455, 125579, 54023, 335148, 104499, 270, 38855, 79242, 210751,
    163820, 208247, 79996, 124499, 163701, 109356, 34756, 106960, 48239, 157826, 115568, 1215,
    227848, 148695, 284647, 158024, 272401, 61678, 1382, 163885, 115912, 95534, 317526, 101222,
    2421, 223236, 49372, 39118, 45869, 43749, 158927, 163770, 11194, 308918, 101133, 29400,
    193670, 361624, 222786, 211766, 72893, 201623, 340929, 46340, 55611, 49765, 65209, 117761,
    5463, 301944, 211141, 63658, 249600, 150786, 128706, 95104, 290980, 229069, 53749, 63321,
    109432, 304125, 272526, 28741, 200024, 81000, 239606, 196487, 40661, 236468, 200967, 221477,
    104664, 151455, 108003, 300613, 239586, 158576, 167352, 163414, 272497, 103456, 137100,
    270200, 236872, 180672, 237143, 229964, 15439, 194223, 344142, 107523, 152880, 56169, 200641,
    299589, 261470, 294370, 188566, 55545, 206211, 74152, 112901, 132837, 125297, 417694, 171447,
    335895, 426598, 305434, 396849, 368641, 234212, 20383, 134019, 172232, 376441, 114285, 408892,
    326397, 296544, 318293, 413214, 395304, 290466, 360013, 421696, 126685, 51483, 264129, 285134,
    257791, 238581, 377468, 157109, 207880, 228009]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38c0 : List Nat :=
  [66304, 26668, 66879, 26601, 108705, 69658, 157769, 48805, 111514, 94224, 269597, 142043,
    114842, 69990, 94081, 199391, 103009, 301592, 285629, 64468, 150244, 111537, 10186, 269869,
    52571, 49286, 34629, 125531, 157882, 48239, 100663, 52581, 49274, 205441, 285, 69916, 43715,
    38789, 94847, 157810, 104075, 243476, 220091, 106960, 157798, 44566, 157871, 239547, 63175,
    68311, 44557, 157826, 125625, 287313, 124417, 147124, 199518, 68274, 340026, 169467, 27792,
    125579, 103360, 63216, 106985, 63136, 44637, 45855, 10731, 301762, 64076, 163701, 150564,
    136366, 43857, 27892, 10914, 195990, 45869, 70267, 317526, 303898, 293776, 39118, 272285,
    53961, 79996, 95027, 369020, 284647, 312825, 115549, 28305, 270044, 109464, 139954, 124499,
    179236, 79242, 64782, 35882, 115846, 43817, 150422, 27570, 147229, 1215, 227848, 109356,
    211492, 61678, 272035, 28482, 108876, 48908, 150760, 12035, 163770, 357214, 43831, 161418,
    163820, 11988, 63277, 104613, 208247, 139906, 12112, 95501, 95104, 38960, 70969, 52895, 53792,
    115912, 109432, 81854, 175869, 290980, 142162, 1402, 101588, 266477, 36002, 1671, 44755,
    95534, 101133, 81634, 223148, 239606, 29400, 142932, 80804, 250201, 160888, 206337, 211766,
    158527, 164111, 117520, 270200, 84764, 167211, 149076, 279933, 148795, 3452, 56108, 218435,
    361643, 28048, 150786, 377862, 1101, 63683, 46703, 163885, 43749, 70981, 299013, 63323,
    208176, 150636, 49599, 64395, 357138, 130275, 285726, 254474, 127698, 200791, 2421, 354398,
    256044, 222717, 40661, 236468, 310456, 71141, 13589, 128648, 340633, 285695, 72893, 72915,
    201623, 340929, 209080, 217772, 49765, 360405, 167065, 95763, 378809, 209504, 223605, 268550,
    95886, 81425, 30980, 103703, 164247, 143756, 211934, 43120, 17833, 273326, 137100, 226872,
    84494, 360469, 168596, 95974, 268615, 277991, 303259, 17901, 250355, 236872, 14448, 132031,
    16928, 15439, 372515, 186027, 144087, 29065, 194285, 261683, 137482, 164340, 67567, 131151,
    41186, 181106, 159533, 132394, 361425, 273566, 273571, 211141, 55396, 62425, 117202, 206797,
    132680, 294370, 131399, 55545, 85500, 346829, 153571, 223512, 112901, 66638, 74258, 266853,
    261039, 35925, 1501, 27937, 53998, 1625, 188390, 49976, 28719, 79797, 200024, 81000, 45422,
    104641, 12712, 241204, 272584, 35323, 252818, 229439, 193670, 2586, 179351, 206323, 114996,
    104664, 12890, 206427, 151455, 46340, 55611, 108003, 55624, 160821, 211704, 261572, 400381,
    112703, 337977, 177374, 222844, 72952, 82082, 128790, 67407, 200215, 338082, 82222, 233659,
    300613, 160913, 243658, 268562, 153101, 261280, 123346, 97628, 254978, 304073, 250326, 233724,
    36426, 212178, 153111, 164521, 16481, 261940, 176096, 115045, 97763, 242434, 65196, 4348,
    355331, 117761, 84809, 180672, 151747, 125964, 126259, 31351, 46490, 370719, 295038, 139488,
    249534, 107523, 142428, 315093, 189890, 51056, 370683, 65619, 315109, 132327, 3483, 85052,
    151987, 294898, 255953, 333772, 55303, 36752, 179401, 85174, 29110, 312651, 56492, 83946,
    144374, 220858, 293544, 344201, 56169, 97073, 217914, 200641, 299589, 228406, 237224, 141002,
    187838, 62482, 261470, 294969, 63658, 382981, 85462, 357855, 144539, 46230, 17712, 30574,
    31950, 313150, 249600, 350929, 206211, 194364, 351971, 195457, 250806, 364141, 218619, 125297,
    212899, 421552, 292542, 410931, 171449, 312315, 407710, 292619, 148147, 182362, 87022, 234198,
    349000, 383498, 368641, 213640, 102460, 323175, 373963, 358034, 337495, 389411, 145963, 20096,
    344845, 234212, 141373]
private theorem eq38c0 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -3, 4) (1, 1, 0)
  c38c0 = m38c0 := by decide +kernel
private noncomputable def c38c450 : List Nat :=
  [197916, 133901, 237839, 356966, 230801, 44415, 20383, 87660, 146271, 421095, 134019, 413173,
    114261, 167715, 377342, 376441, 363902, 227194, 352597, 390892, 7265, 127163, 75324, 154272,
    411407, 296544, 381202, 424900, 259438, 41726, 383149, 287770, 413214, 166540, 176400, 374945,
    395304, 416558, 313853, 252155, 380126, 119689, 347073, 401393, 430981, 126685, 427451,
    183630, 347134, 51483, 296761, 154866, 276128, 198063, 357067, 392396, 382276, 345459, 243291,
    373099, 385265, 176540, 111017, 328706, 414490, 163676, 375616, 168804, 429051, 99861, 385115,
    276766, 424928, 33781, 333227, 366445, 404577, 417793, 350670, 38707, 185017, 148883, 51868,
    401700, 377468, 410588, 174843, 303516, 400288, 285913, 66116, 204592, 122369, 333362, 157109,
    324808, 253517, 330753, 277624, 329483, 416217, 355143, 228009]
private theorem eq38c450 : m38c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -3, 4) (1, 1,
  0) c38c450 = m38 := by decide +kernel
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -3, 4) (1, 1, 0)
  (c38c0 ++ c38c450) = m38 := (fastChain eq38c0 eq38c450)
private noncomputable def c39 : List Nat :=
  [48101, 111274, 41, 69619, 166769, 34395, 100653, 260271, 94223, 37539, 260681, 157742, 85,
    78986, 161218, 236139, 9990, 49251, 480, 94038, 115374, 26939, 126932, 189455, 195263, 302306,
    108829, 97310, 378819, 95586, 73231, 38103, 10936, 140030, 35997, 95620, 79627, 79653, 28764,
    247847, 3826, 123631, 181290, 228101, 130582, 164493, 217983, 218266, 136815, 341107, 112745,
    15356, 170455, 167534, 170976, 220839, 40487, 206835, 387630, 67700, 172166, 423539, 238581,
    409324, 216499, 100178, 122200]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [48101, 41, 93895, 102994, 100653, 69637, 48162, 37539, 9990, 66776, 157742, 78906, 85, 52611,
    103394, 10053, 302310, 480, 104499, 150257, 260681, 147136, 385419, 201, 385134, 94223, 69811,
    107968, 112049, 268304, 170463, 149295, 85511, 10779, 104417, 44019, 97310, 80510, 70779,
    107966, 11059, 79627, 11828, 95509, 53902, 80965, 378819, 2471, 29660, 30930, 38307, 123631,
    29856, 273329, 322613, 189769, 170976, 337412, 147512, 161629, 17585, 85476, 103869, 86904,
    148170, 305491, 67700, 422591, 194663, 297264, 248478, 423537, 121950]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [111274, 69619, 166769, 161797, 85, 48162, 93929, 284596, 125131, 199364, 34410, 252724, 157850,
    480, 208133, 27222, 68224, 125550, 34493, 302310, 104499, 94390, 310425, 69874, 175762,
    129797, 228063, 34756, 385419, 236139, 148695, 39102, 310159, 95466, 48616, 11194, 139320,
    97310, 136412, 158139, 54023, 378819, 300395, 261332, 294291, 164493, 137460, 110248, 110273,
    178396, 94016, 129527, 28332, 38103, 107968, 45381, 70550, 53749, 38120, 64934, 101639,
    169237, 196487, 28764, 112418, 282421, 13579, 72847, 50434, 12902, 49758, 28901, 269677,
    239586, 53009, 163414, 81508, 101931, 71498, 103456, 130582, 218266, 351069, 107495, 194240,
    177289, 5558, 167534, 167536, 149295, 320099, 190516, 175824, 45581, 369271, 47124, 290063,
    40487, 85476, 85511, 159583, 316728, 171355, 408644, 387616, 133554, 425280, 145798, 224023,
    242060, 245084, 365865, 379037, 410720, 172232, 254190, 290466, 345346, 275611, 121788,
    232637, 257791, 238581, 216499, 398205, 175357, 277479, 277642, 279129, 141864]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 27, 111266, 93895, 69619, 157742, 100653, 166769, 284596, 9990, 48166, 196029, 27222,
    103394, 34410, 53520, 175762, 66776, 385419, 93929, 157850, 259361, 93957, 30721, 210910,
    170976, 110248, 101577, 11067, 158139, 95509, 39553, 36040, 64934, 112368, 96153, 378819,
    292457, 247847, 300395, 179437, 170463, 291708, 147512, 287470, 320099, 281060, 85511, 153034,
    159583, 43342, 316728, 325323, 145580, 305491, 425280, 145712, 67700, 375653, 245084, 365865,
    159817, 290466]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [49204, 111274, 9954, 10005, 127260, 85, 26684, 208505, 205420, 26944, 78948, 161799, 150244,
    260711, 243482, 311019, 268010, 235274, 46045, 53409, 52611, 94198, 529, 68232, 34545, 340521,
    79098, 93986, 10357, 79162, 27168, 150272, 79032, 10458, 448, 94839, 480, 27212, 45865, 37704,
    333727, 27124, 272241, 45969, 150529, 125673, 35149, 104572, 317569, 139327, 327115, 53488,
    27448, 103202, 316027, 277817, 259166, 211492, 199669, 288007, 27762, 123111, 126944, 161345,
    53775, 272382, 11213, 249962, 142032, 34828, 27726, 205380, 43645, 266400, 279864, 79497,
    11705, 1702, 40556, 44737, 150927, 266581, 260950, 95148, 158100, 80604, 48616, 158298,
    299126, 28719, 150735, 44685, 290019, 271381, 150931, 64162, 299314, 70967, 12162, 70655,
    101543, 12248, 11988, 35244, 150774, 28096, 28699, 104823, 14791, 193578, 101869, 151544,
    209572, 243671, 261280, 302542, 50155, 103451, 73105, 150835, 124589, 74273, 116693, 180811,
    72839, 45322, 327144, 46334, 277926, 408414, 261332, 206427, 223236, 209090, 28978, 151505,
    151526, 272200, 208259, 242293, 211559, 136592, 82471, 143130, 302609, 73121, 82485, 36397,
    116458, 13394, 129967, 209411, 28091, 269902, 35971, 70801, 293882, 48918, 28258, 280990,
    97486, 261522, 2586, 300396, 54120, 14829, 209080, 36260, 50104, 226588, 48976, 376077,
    164198, 66530, 50603, 228101, 292505, 304073, 158687, 180639, 269693, 11152, 260874, 115866,
    35080, 142805, 281642, 199774, 271515, 13735, 186899, 269677, 326882, 152165, 28535, 354748,
    212449, 131625, 46890, 84459, 411222, 147682, 268340, 329989, 82541, 83254, 319469, 167445,
    240580, 278146, 190373, 211975, 83445, 226937, 97919, 5400, 16779, 73594, 55855, 140755,
    278181, 170380, 285742, 175947, 72527, 161579, 115100, 137360, 50188, 46475, 3246, 200505,
    190204, 36572, 273465, 105697, 378145, 338174, 217896, 55905, 29065, 55929, 190454, 365485,
    15746, 14597, 126330, 109908, 102260, 233796, 343469, 304939, 17378, 144355, 171100, 117252,
    278226, 201428, 206146, 131338, 17533, 327353, 152945, 40501, 261484, 55527, 85476, 201463,
    237023, 220569, 138860, 181634, 30566, 85533, 340808, 193848, 330389, 30673, 31982, 114968,
    2699, 40776, 84429, 304314, 84438, 40200, 281020, 178965, 327275, 136796, 162158, 322760,
    143909, 129193, 97763, 31236, 102087, 104993, 83388, 48629, 279382, 128916, 152423, 73472,
    50795, 65138, 262371, 162205, 392788, 153259, 304794, 382691, 50907, 244057, 40984, 65211,
    305039, 55112, 69243, 206624, 200402, 282201, 170890, 83614, 170435, 63378, 280480, 4623,
    151816, 194228, 241151, 118107, 240730, 4715, 5558, 15558, 149277, 152588, 40378, 152603,
    169281, 309038, 170495, 294849, 152672, 83711, 132220, 288124, 63452, 387363, 190444, 362181,
    132327, 3483, 3530, 14574, 43282, 15771, 123806, 190516, 218463, 181568, 206737, 153493,
    153512, 190306, 226542, 46656, 144452, 85359, 14646, 147866, 250548, 217914, 30422, 16140,
    73982, 51210, 48587, 5050, 85502, 82794, 38066, 123487, 295008, 102354, 128987, 167637,
    338293, 287746, 198264, 361448, 291058, 380433, 388417, 422994, 128021, 248372, 412888,
    415423, 354040, 417133, 6976, 430190, 331143, 418756, 405919, 182996, 214397, 191739, 402106,
    7200, 154192, 219244, 318277, 306309, 20965, 345021, 418403, 21070, 167840, 263795, 286737,
    408129, 402172, 245411, 424595, 21266, 251808, 172620, 88581, 296651, 263859, 178485, 7557,
    327961, 333954, 395254, 315985, 336124, 32945, 58479, 267458, 416544, 328100, 332670, 192155,
    21987, 378480, 187440]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [281747, 224945, 367812, 386289, 264125, 89172, 364739, 165174, 264129, 343199, 89252, 401439,
    431547, 166141, 395362, 352869, 154948, 75725, 44492, 188850, 317480, 219314, 275759, 129401,
    192416, 407291, 231769, 59225, 41845, 411883, 432963, 395395, 51810, 249274, 24595, 100111,
    433517, 91800, 396552, 314434, 265195, 246542, 331257, 232652, 51868, 24747, 406676, 232671,
    257791, 219700, 425371, 399359, 307975, 121925, 92015, 92036, 241972, 253455, 257821, 407377,
    385930, 174915, 247593, 43499, 399418, 397685, 291451, 47908, 386943, 52008, 363561, 424517,
    412446, 368148, 42305, 278876, 342771, 126787, 176651, 257927, 299934, 430225, 232816, 430401,
    326280, 395654, 242700, 260496, 413828, 379371, 160327, 258069, 252460, 146639, 333313, 64319,
    142598, 403148, 360160, 326311, 150038, 265622, 265642, 165648, 60987, 126816, 157099, 92775,
    373815, 308311, 135178, 334152, 290723, 239092, 366893, 157216, 404756, 359179, 160460,
    356581, 298396, 383320, 34060, 366915, 277445, 52326, 329344, 425963, 61183, 351813, 61205,
    373396, 93257, 325566, 52447, 146912, 359263, 93313, 277642, 207979, 373441, 127213, 160561,
    298760, 239364, 277677, 394198, 234949, 404857, 53349, 335389, 217437, 175611, 423490, 302994,
    129118, 52526, 378707, 243467, 300068, 247067]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, 2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [26586, 108714, 78784, 60, 63128, 34395, 94376, 37645, 128466, 161381, 325, 34410, 69335, 10331,
    157951, 34421, 220099, 42766, 107809, 69753, 267993, 69862, 49240, 208658, 270, 49334, 100847,
    139328, 10590, 101222, 38855, 111563, 26868, 158024, 112032, 44579, 235399, 199422, 287327,
    287359, 128598, 52736, 286885, 28021, 161228, 34921, 38953, 104518, 361602, 11377, 48508,
    11226, 109361, 79436, 293976, 80174, 406956, 180315, 11632, 123082, 139845, 27192, 49358,
    27432, 217474, 169570, 80181, 109289, 112282, 12017, 112315, 260897, 42785, 100997, 103518,
    95258, 27534, 282347, 70449, 125596, 104431, 28050, 29256, 142165, 44803, 310213, 52933,
    206519, 38089, 43915, 53844, 1413, 70821, 300573, 28685, 79641, 44077, 109985, 1208, 266604,
    28446, 243597, 200132, 13719, 161549, 3965, 329629, 159142, 95927, 72137, 164238, 12301,
    199239, 28527, 107957, 71088, 180322, 162035, 95638, 205689, 151035, 79797, 163773, 250061,
    12843, 377316, 29560, 211766, 163909, 327253, 29631, 104876, 29801, 371559, 14229, 348670,
    160851, 253550, 55700, 301601, 160933, 211909, 12594, 53033, 304388, 406665, 72361, 17901,
    164545, 341126, 29993, 357817, 200448, 167184, 67518, 319493, 301853, 55429, 237225, 85390,
    116570, 74077, 354974, 74266, 117347, 11150, 150805, 158372, 97326, 80609, 129948, 168474,
    70981, 12789, 250216, 159009, 71733, 162067, 148998, 301792, 291347, 72234, 300629, 303242,
    137064, 273349, 131689, 84474, 143215, 242363, 36461, 31191, 14444, 17869, 50711, 179089,
    159254, 144047, 29038, 255335, 151721, 201249, 161603, 72575, 312205, 51012, 151799, 325047,
    110199, 177291, 166378, 14546, 38421, 67534, 270578, 209306, 152758, 197716, 17242, 300708,
    362015, 233947, 144431, 299996, 211037, 117228, 206098, 317722, 261857, 17563, 41304, 244185,
    85511, 153037, 223488, 141087, 159569, 84243, 45607, 249600, 3667, 326506, 84334, 352534,
    341615, 346849, 227230, 75420, 269170, 75591, 191998, 348424, 210135, 183451, 345265, 404412,
    224891, 203029, 165148, 346413, 183835, 275825, 186830, 225059, 390996, 324106, 215087,
    232637, 284251, 375113, 356485, 225775, 174775, 238581, 185113, 400031, 279978, 174816,
    265246, 388749, 77928, 25332, 271940, 398161, 308211, 358997, 424549, 78393, 366644, 25557,
    92734, 316876, 92787, 260614, 426508, 370439, 290712, 146732, 33984, 366856, 93007, 416206,
    135557, 226081, 246903, 26016, 210603, 226276, 326338, 351733, 260551, 227958, 266144, 354630,
    38737, 419297, 93790, 205301, 208065, 326422, 160650]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [69646, 64528, 100653, 157769, 260652, 124438, 205443, 44566, 94274, 66330, 115374, 42568,
    142077, 108892, 302310, 107849, 94351, 79477, 94978, 111353, 111317, 109185, 49401, 26939,
    107780, 772, 64677, 101085, 198628, 255597, 10513, 161274, 61750, 49856, 103338, 26740,
    222030, 107197, 189304, 68525, 169225, 12265, 73010, 147387, 142247, 221190, 94062, 260795,
    101528, 267651, 28064, 70919, 1263, 1382, 300282, 129903, 80389, 101638, 3929, 12934, 101878,
    109751, 56296, 268601, 152276, 29958, 143891, 31287, 144059, 84902, 259759, 83717, 98236,
    178395, 208234, 29204, 62017, 271426, 20656, 230912, 187237, 378323, 108622, 224807, 126724,
    134152, 242883, 431394, 232872, 60959, 157177, 126904]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [64528, 123048, 157769, 260652, 124438, 44566, 205443, 115374, 94274, 66330, 142077, 108892,
    45788, 107849, 79477, 302310, 157871, 44637, 150430, 26939, 63140, 161274, 49401, 104227,
    109185, 222016, 49856, 198628, 38910, 61750, 377862, 101085, 205627, 64729, 108391, 37809,
    160784, 12265, 35491, 69033, 205747, 54968, 221190, 17044, 94062, 267651, 28064, 158006,
    79725, 261021, 1382, 261040, 300282, 11504, 70851, 1218, 12934, 300600, 73010, 267030, 56296,
    268601, 124673, 190068, 368304, 259759, 83717, 14582, 118131, 178395, 208234, 260633, 348157,
    16339, 117334, 214154, 230912, 400717, 272223, 338864, 126724, 75751, 134152, 276874, 431394,
    390331, 265791, 160445, 92962, 363838, 325702, 314854]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [266306, 69646, 260652, 10167, 69734, 64528, 48461, 34493, 69929, 94274, 142077, 52572, 222465,
    94978, 107780, 45750, 111353, 111317, 222030, 100741, 109185, 66330, 128578, 205443, 94105,
    150340, 377862, 255597, 139068, 45788, 260795, 139869, 49856, 189304, 1263, 11504, 280445,
    103727, 221190, 167413, 45338, 103111, 34865, 64076, 267651, 158006, 79725, 291506, 169225,
    1219, 330276, 12934, 362094, 55600, 376122, 299478, 205747, 123647, 261275, 109751, 110084,
    268601, 268628, 170401, 220839, 83717, 147504, 205796, 97110, 55462, 273253, 208234, 236992,
    302588, 16339, 271426, 170623, 153753, 187237, 231250, 364637, 224807, 75751, 299808, 157177,
    92962, 414908, 235967, 325702, 185706]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9937]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [26586, 34330, 157769, 60, 69619, 34395, 69658, 205441, 69734, 115374, 34493, 34410, 161381,
    128563, 125531, 107813, 34421, 247940, 69929, 270, 38855, 45788, 161274, 28305, 139328,
    101222, 199422, 44637, 158024, 180315, 63136, 111563, 10331, 49491, 123151, 161228, 42766,
    112127, 302310, 150430, 52736, 406956, 46053, 199364, 236139, 80174, 205627, 123082, 287327,
    115549, 205530, 109289, 48508, 175762, 377862, 49401, 270746, 128524, 64076, 101005, 49892,
    270044, 54023, 104431, 199239, 28226, 1765, 94622, 28677, 180322, 12017, 79797, 3733, 3965,
    233705, 315613, 14966, 294020, 80609, 161518, 71058, 129948, 107968, 70550, 11504, 189560,
    1218, 12826, 348506, 13719, 299387, 161440, 300600, 104876, 329629, 227813, 123647, 38391,
    128706, 36002, 79641, 44077, 243697, 222786, 211766, 193556, 285695, 151306, 13216, 378070,
    159142, 371559, 205747, 253550, 160933, 12594, 304388, 109859, 151747, 144065, 73885, 67518,
    110248, 181113, 56476, 74073, 84233, 200745, 273658, 322826, 56264, 74266, 150745, 1382,
    70981, 261125, 194047, 327187, 16439, 162077, 209555, 39770, 14998, 247174, 168616, 36461,
    190068, 29980, 83292, 159254, 29993, 284864, 188508, 84809, 322784, 55132, 117009, 126001,
    200448, 197501, 72625, 221220, 105059, 5541, 158789, 53139, 311194, 14546, 279933, 83681,
    176177, 167536, 252908, 309156, 235686, 31590, 300708, 177426, 181567, 118153, 117202, 227869,
    261445, 244172, 29220, 4998, 14703, 132742, 302588, 346829, 322680, 194348, 159583, 16339,
    85582, 3667, 74152, 315064, 66638, 113561, 170622, 84334, 214154, 341615, 350565, 355773,
    172327, 269170, 251927, 364637, 418835, 88924, 404412, 187287, 264080, 231719, 75751, 412173,
    203290, 225148, 354519, 188190, 216353, 232637, 134205, 128400, 232689, 388749, 397326,
    308164, 285917, 419133, 390331, 400086, 78393, 366644, 122360, 138341, 141665, 207880, 308348,
    165678, 146732, 175252, 100267, 414908, 107758, 416206, 157385, 300056, 418575, 277494,
    373421, 399527, 210603, 228009, 226276, 394180, 205239, 308770, 147031, 314854, 424761,
    247933, 93790, 425002, 355177, 208065, 326422, 411215, 208101]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [108714, 128466, 103042, 44566, 37645, 78784, 124438, 69335, 157951, 79174, 208658, 48867,
    322201, 10590, 35311, 108892, 325, 368303, 112032, 64729, 26939, 157871, 34955, 70001, 217474,
    198628, 34921, 222016, 128598, 235399, 104227, 28021, 69753, 38910, 293968, 270397, 139845,
    29256, 101085, 44755, 169570, 80181, 100951, 351557, 11632, 310213, 35491, 52933, 140165,
    27432, 38089, 1413, 107957, 95258, 1208, 266604, 12265, 250061, 200132, 113026, 54968, 301601,
    50711, 17901, 177291, 250511, 98094, 61750, 28050, 43915, 1524, 300573, 151035, 70851, 61771,
    12843, 163909, 29593, 327253, 12934, 158527, 73010, 67426, 267030, 200330, 258503, 164238,
    56296, 273349, 131689, 143215, 346766, 310494, 304822, 3262, 17044, 64228, 270578, 259759,
    304531, 282578, 14582, 362015, 17346, 15923, 288142, 299996, 211037, 317722, 261857, 201444,
    260633, 348157, 85511, 153037, 189951, 117334, 345265, 235173, 281980, 431394, 92787, 33984,
    246903, 210581, 141852, 298657, 326338, 429226, 124335, 45145, 354630, 38737, 425671]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [9937]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9937]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9937]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9937]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9937]
private theorem eq55 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 1, 4) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [9937]
private theorem eq56 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -1, 2) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,7,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,5,8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,3,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,1,8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,7,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,5,8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,3,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,3,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,1,8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,1,4) (1,1,0) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-1,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-3,8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-5,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-7,8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-1,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-3,8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-1,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-5,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-7,8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-3,4) (1,1,0) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,7,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,5,8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,3,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,3,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,1,8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,1,4) (1,1,0) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,3,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,1,4) (1,1,0) R10.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,1,2) (1,1,0) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-1,2) (1,1,0) R10.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 23 29 dirs23 dirs29 (5,2,5) (0,0,1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo8.R10.PosZ
