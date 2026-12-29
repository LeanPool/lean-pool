/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x7 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x7f3` for the tripleq19x7face3 case. -/
noncomputable def q19x7f3 : Tree :=
  (.split [] (.split [o19x967, o19x5203, o19x5210, o19x5315, o19x933, o19x1397, o19x5219,
    o19x1074, o19x5455, o19x5456, o19x1289, o19x1080, o19x5211, o19x5398, o19x5223, o19x1065,
    o19x5215, o19x1283, o19x5170, o19x902, o19x5457, o19x1567, o19x5389, o19x907, o19x1244,
    o19x1526, o19x5397, o19x5458, o19x5405, o19x5459, o19x950, o19x5460, o19x5461, o19x802,
    o19x1535] (.split [o19x969, o19x5189, o19x876, o19x5238, o19x5134, o19x5135, o19x5462,
    o19x1090, o19x5221, o19x851, o19x5182, o19x1064, o19x1048, o19x5142, o19x5217, o19x1051,
    o19x5205, o19x1581, o19x5463, o19x1053, o19x5197, o19x928, o19x1056, o19x1544] (.split
    [o19x818, o19x5214, o19x5212, o19x5236, o19x5464] (.leaf [o19x837])
 (.leaf [])
 (.leaf [o19x5228])
 (.leaf [o19x837]))
 (.leaf [o19x762,o19x5236,o19x5228])
 (.split [o19x935,o19x5212] (.leaf [o19x5465])
 (.leaf [o19x5465])
 (.leaf [o19x5465])
 (.leaf []))
 (.split [o19x5218,o19x1061,o19x5212] (.leaf [o19x5264,o19x818,o19x837])
 (.leaf [o19x935,o19x818])
 (.leaf [o19x5264,o19x935])
 (.leaf [o19x818,o19x1405])))
 (.split [o19x5218, o19x1102, o19x5135, o19x766, o19x851, o19x5214, o19x5182, o19x5466, o19x5222,
   o19x1064, o19x5467, o19x958, o19x5119, o19x5212, o19x5236, o19x5468, o19x5410, o19x5228,
   o19x5469, o19x5465, o19x1053, o19x1100] (.split [o19x5189, o19x762, o19x894, o19x5193] (.leaf
   [])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x1544]))
 (.leaf [o19x762,o19x894,o19x768,o19x1302,o19x5470])
 (.split [o19x762,o19x894,o19x1302,o19x5470] (.leaf [o19x768])
 (.leaf [o19x768])
 (.leaf [])
 (.leaf []))
 (.split [o19x5189,o19x1235,o19x5197,o19x1544] (.leaf [o19x5193])
 (.leaf [o19x894,o19x5193])
 (.leaf [])
 (.leaf [])))
 (.split [o19x5218, o19x969, o19x935, o19x1235, o19x1239, o19x1635, o19x5471, o19x1114, o19x1198,
   o19x5472, o19x1064, o19x1302, o19x5293, o19x5294, o19x5235, o19x1351] (.split [o19x5189,
   o19x5238, o19x5135, o19x851, o19x958, o19x5119, o19x5473] (.leaf [o19x5463])
 (.leaf [o19x1053])
 (.leaf [o19x5319])
 (.leaf [o19x5205,o19x1053]))
 (.split [o19x5135,o19x766,o19x5467,o19x958,o19x5119,o19x5474] (.leaf [o19x5189,o19x851])
 (.leaf [o19x762,o19x894])
 (.leaf [o19x5189,o19x5319,o19x1596])
 (.leaf [o19x5189,o19x5319,o19x1596]))
 (.split [o19x5189,o19x5319,o19x766,o19x5336,o19x1596,o19x958] (.leaf [])
 (.leaf [o19x5467])
 (.leaf [])
 (.leaf []))
 (.split [o19x5189,o19x5238,o19x5319,o19x1395,o19x5336,o19x1596,o19x5474] (.leaf [o19x5205])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x5205])))
 (.split [o19x5218, o19x969, o19x5189, o19x5238, o19x1235, o19x1405, o19x5221, o19x1635,
   o19x5475, o19x1064, o19x5160, o19x5205, o19x5293, o19x5476, o19x1053, o19x5294, o19x1544]
   (.leaf [o19x5113, o19x5264, o19x1270, o19x1589])
 (.split [o19x5197] (.leaf [o19x5264,o19x5462,o19x1051])
 (.leaf [o19x5462])
 (.leaf [o19x1395,o19x5462,o19x1545])
 (.leaf [o19x5264,o19x5462,o19x1545]))
 (.split [o19x5264,o19x1287,o19x1270,o19x1545] (.leaf [o19x1589])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x1589]))
 (.leaf [o19x5113,o19x5264,o19x1270,o19x1589])))
 (.split [o19x5218, o19x969, o19x935, o19x5477, o19x1289, o19x5478, o19x1104, o19x5479, o19x5335,
   o19x5466, o19x1092, o19x939, o19x1302, o19x1065, o19x958, o19x5480, o19x5481, o19x5177,
   o19x1623, o19x5469, o19x5482, o19x5474, o19x965, o19x5196, o19x1056, o19x1351, o19x5483,
   o19x5484, o19x5328, o19x5485, o19x5226] (.leaf [o19x967, o19x762, o19x888, o19x5213, o19x5135,
   o19x766, o19x1235, o19x1397, o19x971, o19x5219, o19x894, o19x5455, o19x961, o19x1592,
   o19x1064, o19x5467, o19x780, o19x5119, o19x5470, o19x1244, o19x871, o19x1535])
 (.leaf [o19x1018,o19x967])
 (.split [o19x1007, o19x762, o19x1387, o19x1388, o19x5213, o19x5319, o19x1395, o19x5351,
   o19x1238, o19x5455, o19x961, o19x948, o19x5486, o19x5355, o19x1285, o19x5374, o19x1636,
   o19x1390, o19x1222, o19x1552, o19x1265, o19x5487, o19x5488] (.leaf [o19x1018])
 (.leaf [o19x1018])
 (.split [o19x844,o19x1016] (.leaf [o19x5181])
 (.leaf [o19x5181])
 (.leaf [])
 (.leaf []))
 (.split [o19x967,o19x5367] (.leaf [o19x844])
 (.leaf [o19x844])
 (.leaf [o19x844])
 (.leaf [o19x5489])))
 (.split [o19x967, o19x5315, o19x5213, o19x5319, o19x1395, o19x1235, o19x1397, o19x5219,
   o19x5455, o19x1635, o19x1592, o19x1222, o19x5170, o19x1244, o19x5490, o19x1012] (.leaf
   [o19x762, o19x766, o19x894, o19x5456, o19x5211, o19x1064, o19x5467, o19x907])
 (.leaf [o19x844,o19x762,o19x766,o19x894,o19x961])
 (.split [o19x1279,o19x894,o19x961,o19x5336,o19x5472,o19x5491,o19x5356] (.leaf [o19x762,o19x5467])
 (.leaf [o19x844])
 (.leaf [o19x1191,o19x762])
 (.leaf [o19x1191]))
 (.split [o19x1279, o19x5336, o19x5472, o19x5491, o19x5215, o19x5356, o19x907] (.leaf [o19x5189,
   o19x766, o19x5211, o19x5467])
 (.leaf [o19x766,o19x894,o19x5211,o19x5467])
 (.leaf [o19x5189,o19x1281])
 (.leaf [o19x5189,o19x766,o19x5211]))))
 (.split [o19x1191, o19x5203, o19x1388, o19x1281, o19x5319, o19x1287, o19x1395, o19x1279,
   o19x1289, o19x5355, o19x1285, o19x1635, o19x1104, o19x5283, o19x5335, o19x1375, o19x1092,
   o19x1552, o19x5246, o19x5340, o19x1302, o19x5237, o19x5321, o19x5215, o19x1411, o19x1550,
   o19x965, o19x1553, o19x1382, o19x1209, o19x5358, o19x1301, o19x5483, o19x5492, o19x5407]
   (.split [o19x967, o19x969, o19x935, o19x5213, o19x1235, o19x1397, o19x5219, o19x5234,
   o19x5305, o19x5455, o19x1239, o19x1080, o19x5479, o19x5472, o19x939, o19x1596, o19x5356,
   o19x5322, o19x5493, o19x5474] (.split [o19x5218, o19x5189, o19x1592] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x5218,o19x5227,o19x5374,o19x1592] (.leaf [o19x5367])
 (.leaf [o19x5367])
 (.leaf [o19x5367])
 (.leaf [o19x5367]))
 (.split [o19x1120, o19x5227, o19x1275, o19x5248, o19x5359, o19x5494, o19x5253, o19x5259,
   o19x5367] (.leaf [o19x5218])
 (.leaf [o19x5218])
 (.leaf [o19x5353])
 (.leaf [o19x5218]))
 (.split [o19x5218,o19x5189] (.leaf [o19x1592,o19x5314])
 (.leaf [o19x1592])
 (.leaf [o19x5238])
 (.leaf [o19x5238,o19x1592])))
 (.split [o19x969, o19x1120, o19x1387, o19x5227, o19x935, o19x5213, o19x1275, o19x936, o19x1288,
   o19x1282, o19x1238, o19x5455, o19x1016, o19x5374, o19x1130, o19x1390, o19x939, o19x5322,
   o19x5333, o19x5469, o19x5386, o19x5474, o19x5487, o19x5490] (.split [o19x5168, o19x876,
   o19x5219, o19x948, o19x1239, o19x1596, o19x1065] (.leaf [o19x5218, o19x967])
 (.leaf [o19x5218])
 (.leaf [o19x967,o19x1220])
 (.leaf [o19x5218,o19x967]))
 (.split [o19x5168,o19x1220,o19x876,o19x948] (.leaf [o19x762])
 (.leaf [o19x844])
 (.leaf [])
 (.leaf [o19x967,o19x5219]))
 (.split [o19x967,o19x1296,o19x1220,o19x1596] (.leaf [o19x5219,o19x1539])
 (.leaf [])
 (.leaf [o19x5238,o19x5219])
 (.leaf [o19x5238,o19x5219]))
 (.split [o19x967,o19x5219,o19x1239,o19x1596,o19x1539,o19x1096] (.leaf [o19x5168,o19x876])
 (.leaf [o19x5168,o19x1220,o19x876])
 (.leaf [o19x5168,o19x1220])
 (.leaf [o19x5238,o19x1124])))
 (.split [o19x967, o19x5239, o19x1220, o19x1120, o19x5238, o19x5227, o19x1275, o19x5346,
   o19x1235, o19x1397, o19x5219, o19x1288, o19x1282, o19x1238, o19x5374, o19x1332, o19x5399,
   o19x1596, o19x5285, o19x5297, o19x5342, o19x1294] (.split [o19x5213, o19x936, o19x1124] (.leaf
   [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x1296,o19x1102,o19x936] (.leaf [])
 (.leaf [])
 (.leaf [o19x1018])
 (.leaf []))
 (.split [o19x1296,o19x936,o19x1124] (.leaf [])
 (.leaf [o19x1018])
 (.leaf [o19x1018])
 (.leaf [o19x1018]))
 (.split [o19x1192,o19x1124] (.leaf [o19x936,o19x1402])
 (.leaf [o19x936])
 (.leaf [o19x936])
 (.leaf [o19x1402])))
 (.split [o19x967, o19x5239, o19x1120, o19x5238, o19x5227, o19x1275, o19x5265, o19x1235,
   o19x1397, o19x1124, o19x1239, o19x5353, o19x1063, o19x5399, o19x5401, o19x1596, o19x5248,
   o19x5403, o19x5356, o19x5322, o19x1402, o19x5257, o19x5342, o19x1155, o19x5474, o19x5402,
   o19x1294] (.split [o19x1102, o19x933, o19x5346, o19x5282, o19x5274, o19x5359] (.leaf
   [o19x5218])
 (.leaf [o19x5218])
 (.leaf [])
 (.leaf [o19x5218]))
 (.split [o19x1102,o19x5213,o19x5346,o19x5359] (.leaf [o19x935,o19x5282,o19x5494])
 (.leaf [o19x935,o19x5494])
 (.leaf [o19x1192])
 (.leaf [o19x1192,o19x5274]))
 (.split [o19x1102,o19x1192,o19x5346,o19x5274,o19x5359] (.leaf [])
 (.leaf [o19x5213])
 (.leaf [])
 (.leaf []))
 (.split [o19x1192,o19x5274] (.leaf [o19x1102,o19x5315,o19x5234,o19x1405,o19x5359])
 (.leaf [o19x1102,o19x5346,o19x5234,o19x5359])
 (.leaf [o19x1102,o19x5359,o19x5332])
 (.leaf [o19x5281,o19x5332,o19x1370]))))
 (.split [o19x967, o19x5315, o19x1287, o19x1395, o19x1235, o19x1397, o19x5234, o19x1172,
   o19x1405, o19x1239, o19x1080, o19x5336, o19x1420, o19x1114, o19x1198, o19x5472, o19x5398,
   o19x5491, o19x5481, o19x5495, o19x5496, o19x5497, o19x5356, o19x5228, o19x1574, o19x5307,
   o19x1556, o19x1527, o19x1557, o19x5498, o19x5293, o19x5294, o19x1553, o19x5288, o19x1561,
   o19x5326, o19x1535] (.split [o19x5218, o19x969, o19x5189, o19x5238, o19x933, o19x5157,
   o19x5456, o19x1063, o19x1537, o19x5217, o19x1234, o19x1580, o19x5155, o19x5215, o19x5170,
   o19x5205, o19x5314, o19x1545] (.leaf [o19x1058, o19x5475, o19x1135, o19x1270, o19x1589])
 (.split [o19x5475,o19x770] (.leaf [o19x5455,o19x1270,o19x950,o19x1589])
 (.leaf [o19x5455,o19x950])
 (.leaf [])
 (.leaf [o19x1362,o19x1591]))
 (.split [o19x1191,o19x1362,o19x5219] (.leaf [o19x5475])
 (.leaf [o19x5475])
 (.leaf [])
 (.leaf [o19x5360,o19x5475]))
 (.leaf [o19x1362,o19x1058,o19x5360,o19x5475]))
 (.split [o19x5218, o19x969, o19x5189, o19x933, o19x5219, o19x5456, o19x1289, o19x1635, o19x1596,
   o19x1537, o19x5215, o19x5170, o19x5343, o19x5474] (.split [o19x5238, o19x5455, o19x5475,
   o19x1064] (.leaf [o19x5427, o19x5211, o19x5205])
 (.leaf [o19x5319,o19x1592,o19x5211])
 (.leaf [o19x1191,o19x5319,o19x1592])
 (.leaf [o19x1191]))
 (.split [o19x5319,o19x5455,o19x1592,o19x965,o19x5314] (.leaf [o19x5238])
 (.leaf [o19x1191,o19x1279])
 (.leaf [o19x1191,o19x1275])
 (.leaf [o19x1191,o19x5238]))
 (.split [o19x1191,o19x1281,o19x5319,o19x1063,o19x965,o19x5314] (.leaf [o19x963])
 (.leaf [o19x1275])
 (.leaf [o19x5238])
 (.leaf [o19x5238]))
 (.split [o19x1191,o19x5238,o19x1281,o19x1063,o19x5314] (.leaf [])
 (.leaf [o19x5319])
 (.leaf [o19x5319])
 (.leaf [o19x5373])))
 (.split [o19x1191, o19x5239, o19x5238, o19x1281, o19x5265, o19x1122, o19x5282, o19x5306,
   o19x5266, o19x5242, o19x1635, o19x1197, o19x5471, o19x1063, o19x5335, o19x5404, o19x5246,
   o19x5399, o19x5340, o19x1596, o19x5248, o19x5321, o19x1216, o19x5253, o19x1609, o19x1402,
   o19x5338, o19x1155, o19x1349, o19x5358, o19x1301, o19x5314, o19x1595] (.leaf [o19x5218,
   o19x933, o19x5170])
 (.leaf [o19x5218,o19x933,o19x1275])
 (.split [o19x5189,o19x5203,o19x1275,o19x5360,o19x5308,o19x1137,o19x1370] (.leaf [o19x5218])
 (.leaf [o19x5218])
 (.leaf [o19x1120])
 (.leaf [o19x1384]))
 (.split [o19x5218,o19x5360] (.leaf [o19x5499])
 (.leaf [o19x5170])
 (.leaf [])
 (.leaf [])))
 (.split [o19x5218, o19x1191, o19x5189, o19x5239, o19x5238, o19x1362, o19x1440, o19x1195,
   o19x5219, o19x5360, o19x5242, o19x1197, o19x1063, o19x1596, o19x1537, o19x1580, o19x5314]
   (.split [o19x1306] (.leaf [o19x5475])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x1160]))
 (.split [] (.leaf [o19x1306])
 (.leaf [o19x5170,o19x1393])
 (.leaf [o19x5373])
 (.leaf [o19x1306,o19x1393]))
 (.leaf [o19x5373])
 (.split [o19x1306] (.leaf [o19x5449])
 (.leaf [o19x1393])
 (.leaf [o19x5373])
 (.leaf [o19x5449])))))
theorem okq19x7f3 : (covered 19 dirs19 (3, 3, 5) (0, -1, 0) (1, 0, 1) q19x7f3 |||
  (sunMask% [
      "280002008z100/2z332/8280000000002z228/1z125/4004z19/2z22/8z153/484z18/20000000",
      "400004z12/1z27/2z250/43000118000000000800000040000000008z60/2z833/4000004z424/",
      "8z1532/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
