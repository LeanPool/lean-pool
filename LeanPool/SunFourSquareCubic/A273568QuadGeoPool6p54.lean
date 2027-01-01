/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p54 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool54` for the quad geo pool6p54 case. -/
noncomputable abbrev gPool6p54_pool54Part0000 : BasePool := (.leaf ⟨((4865, 5992, -2956), (-4120,
    5569, 4508), (5260, -1180, 6265)), 3, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0001 : BasePool := (.leaf ⟨((3625, 1856, 7192), (-7360,
    1975,
    3200), (-1000, -7808, 2519)), 3, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0002 : BasePool := (.node gPool6p54_pool54Part0000
    gPool6p54_pool54Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0003 : BasePool := (.leaf ⟨((-2335, 3328, 7196), (-7280,
    -3871, -572), (3140, -6500, 4025)), 3, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0004 : BasePool := (.leaf ⟨((5335, -6208, -1144), (3520,
    4169,
    -6208), (5240, 3520, 5335)), 4, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0005 : BasePool := (.node gPool6p54_pool54Part0003
    gPool6p54_pool54Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0006 : BasePool := (.node gPool6p54_pool54Part0002
    gPool6p54_pool54Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0007 : BasePool := (.leaf ⟨((-4705, -2624, 6268),
    (-3760, -5345, -5060), (5660, -5732, 1849)), 4, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0008 : BasePool := (.leaf ⟨((4225, 6572, 2696),
    (-6700, 4729, -1028), (-2360, -1660, 7745)), 4, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0009 : BasePool := (.node gPool6p54_pool54Part0007
    gPool6p54_pool54Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0010 : BasePool := (.leaf ⟨((505, 2876,
    -7732), (-1340, -7615, -2920), (-8140, 1432, 1)), 4, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0011 : BasePool := (.leaf ⟨((55, -4432, -6976),
    (3760, -6199, 3968), (-7360, -3200, 1975)), 4, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0012 : BasePool := (.node gPool6p54_pool54Part0010
    gPool6p54_pool54Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0013 : BasePool := (.node gPool6p54_pool54Part0009
    gPool6p54_pool54Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0014 : BasePool := (.node gPool6p54_pool54Part0006
    gPool6p54_pool54Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0015 : BasePool := (.leaf ⟨((7775, -2156, 1792), (-140,
    -5575, -6100), (2800, 5708, -5281)), 4, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0016 : BasePool := (.leaf ⟨((-2975, 7268, 2576), (2300,
    -1799, 7732), (7360, 3500, -1375)), 4, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0017 : BasePool := (.node gPool6p54_pool54Part0015
    gPool6p54_pool54Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0018 : BasePool := (.leaf ⟨((6265, 3500, 4100), (340,
    6017,
    -5656), (-5380, 4456, 4417)), 4, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0019 : BasePool := (.leaf ⟨((4705,
    -6268, 2624), (-5660, -1849, 5732), (-3760, -5060, -5345)), 4, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0020 : BasePool := (.node gPool6p54_pool54Part0018
    gPool6p54_pool54Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0021 : BasePool := (.node gPool6p54_pool54Part0017
    gPool6p54_pool54Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0022 : BasePool := (.leaf ⟨((-185, 6476, 5132), (-8140,
    -1025, 1000), (1420, -5032, 6401)), 4, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0023 : BasePool := (.leaf ⟨((-7775, -1792, 2156), (-2800,
    5281, -5708), (-140, -6100, -5575)), 4, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0024 : BasePool := (.node gPool6p54_pool54Part0022
    gPool6p54_pool54Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0025 : BasePool := (.leaf ⟨((-1735, -8060, 580), (-7900,
    1567, -1856), (1700, -944, -8033)), 4, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0026 : BasePool := (.leaf ⟨((505, -7732, 2876), (-8140,
    1,
    1432), (-1340, -2920, -7615)), 4, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0027 : BasePool := (.node gPool6p54_pool54Part0025
    gPool6p54_pool54Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0028 : BasePool := (.node gPool6p54_pool54Part0024
    gPool6p54_pool54Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0029 : BasePool := (.node gPool6p54_pool54Part0021
    gPool6p54_pool54Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0030 : BasePool := (.node gPool6p54_pool54Part0014
    gPool6p54_pool54Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0031 : BasePool := (.leaf ⟨((-6815, -2320, 4060), (4640,
    -2465, 6380), (-580, 7540, 3335)),
    3, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0032 : BasePool := (.leaf ⟨((3325, -266, -7562), (-3610,
    -7315, -1330), (-6650, 3838, -3059)), 1, 6,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0033 : BasePool := (.node gPool6p54_pool54Part0031
    gPool6p54_pool54Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0034 : BasePool := (.leaf ⟨((6045, -3510, 4410), (-5310,
    -5715, 2730), (1890, -4830, -6435)), 0,
    0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0035 : BasePool := (.leaf ⟨((-435, 7830, -2610), (-3510,
    -2541, -7038), (-7470, 738, 3459)), 0, 5, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0036 : BasePool := (.node gPool6p54_pool54Part0034
    gPool6p54_pool54Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0037 : BasePool := (.node gPool6p54_pool54Part0033
    gPool6p54_pool54Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0038 : BasePool := (.leaf ⟨((-435, -2610, 7830), (-7470,
    3459, 738), (-3510, -7038, -2541)),
    0, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0039 : BasePool := (.leaf ⟨((-8135, 580, -1340), (-1460,
    -3335, 7420), (-20, 7540, 3385)), 1, 0,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0040 : BasePool := (.node gPool6p54_pool54Part0038
    gPool6p54_pool54Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0041 : BasePool := (.leaf ⟨((8135, 1340, -580), (-20,
    3385,
    7540), (1460, -7420, 3335)), 1, 0,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0042 : BasePool := (.leaf ⟨((-1145, -6940, -4340), (8140,
    -505, -1340), (860, -4460, 6905)), 3, 0, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0043 : BasePool := (.node gPool6p54_pool54Part0041
    gPool6p54_pool54Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0044 : BasePool := (.node gPool6p54_pool54Part0040
    gPool6p54_pool54Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0045 : BasePool := (.node gPool6p54_pool54Part0037
    gPool6p54_pool54Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0046 : BasePool := (.leaf ⟨((2785, -4540, -6320), (580,
    6815, -4640), (7760, 1120,
    2615)), 3, 0, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0047 : BasePool := (.leaf ⟨((575, 5800, 5860), (-8200,
    1015,
    -200), (-860, -5800, 5825)),
    4, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0048 : BasePool := (.node gPool6p54_pool54Part0046
    gPool6p54_pool54Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0049 : BasePool := (.leaf ⟨((6985, -3760, -2320), (-2320,
    -6815, 4060), (-3760, -2780,
    -6815)), 4, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0050 : BasePool := (.leaf ⟨((-3885, -270, 7290), (270,
    -8259, -162), (7290, 162, 3891)),
    0, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0051 : BasePool := (.node gPool6p54_pool54Part0049
    gPool6p54_pool54Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0052 : BasePool := (.node gPool6p54_pool54Part0048
    gPool6p54_pool54Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0053 : BasePool := (.leaf ⟨((-2115, 6990, -3870), (-5310,
    -4221, -4722), (-5970,
    1278, 5571)), 0, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0054 : BasePool := (.leaf ⟨((7225, 3196, 2428), (3140,
    -7615, 680), (2500, 328,
    -7871)), 1, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0055 : BasePool := (.node gPool6p54_pool54Part0053
    gPool6p54_pool54Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0056 : BasePool := (.leaf ⟨((7225, 2428, 3196), (2500,
    -7871, 328), (3140, 680,
    -7615)), 1, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0057 : BasePool := (.leaf ⟨((2785, -7760, -580), (160,
    673,
    -8236), (7780, 2764, 377)),
    2, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0058 : BasePool := (.node gPool6p54_pool54Part0056
    gPool6p54_pool54Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0059 : BasePool := (.node gPool6p54_pool54Part0055
    gPool6p54_pool54Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0060 : BasePool := (.node gPool6p54_pool54Part0052
    gPool6p54_pool54Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0061 : BasePool := (.node gPool6p54_pool54Part0045
    gPool6p54_pool54Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0062 : BasePool := (.node gPool6p54_pool54Part0030
    gPool6p54_pool54Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0063 : BasePool := (.leaf ⟨((65, 6440, -5180), (3640,
    -4673,
    -5764), (-7420, -2236, -2873)), 2, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0064 : BasePool := (.leaf ⟨((-2785, 580, 7760), (-7780,
    -377,
    -2764), (160, -8236, 673)), 3, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0065 : BasePool := (.node gPool6p54_pool54Part0063
    gPool6p54_pool54Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0066 : BasePool := (.leaf ⟨((1535, -140, -8120), (140,
    8263,
    -116), (8120, -116, 1537)), 4, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0067 : BasePool := (.leaf ⟨((-1535, 8120, 140), (-8120,
    -1537, 116),
    (140, -116, 8263)), 4, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0068 : BasePool := (.node gPool6p54_pool54Part0066
    gPool6p54_pool54Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0069 : BasePool := (.node gPool6p54_pool54Part0065
    gPool6p54_pool54Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0070 : BasePool := (.leaf ⟨((-8265, 0, 0), (0, 4959,
    -6612),
    (0, -6612, -4959)), 0, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0071 : BasePool := (.leaf ⟨((6045, 1890, 5310), (-4410,
    6435, 2730), (-3510,
    -4830, 5715)), 0, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0072 : BasePool := (.node gPool6p54_pool54Part0070
    gPool6p54_pool54Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0073 : BasePool := (.leaf ⟨((7587, 3270, 234), (666,
    -2115,
    7962), (3210,
    -7290, -2205)), 0, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0074 : BasePool := (.leaf ⟨((4865, -1160, -6580), (6680,
    1015, 4760), (140, -8120,
    1535)), 3, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0075 : BasePool := (.node gPool6p54_pool54Part0073
    gPool6p54_pool54Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0076 : BasePool := (.node gPool6p54_pool54Part0072
    gPool6p54_pool54Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0077 : BasePool := (.node gPool6p54_pool54Part0069
    gPool6p54_pool54Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0078 : BasePool := (.leaf ⟨((5517, 5370, -3006), (-1494,
    5085,
    6342), (5970, -3690, 4365)), 0, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0079 : BasePool := (.leaf ⟨((6867, 3210, 3294), (1494,
    -7155, 3858),
    (4350, -2610, -6525)), 0, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0080 : BasePool := (.node gPool6p54_pool54Part0078
    gPool6p54_pool54Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0081 : BasePool := (.leaf ⟨((333, 5706, -5970), (2730,
    -5715,
    -5310), (-7794, -1758, -2115)), 0, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0082 : BasePool := (.leaf ⟨((97, -6500, 5104), (-1660,
    4985,
    6380), (-8096, -1100, -1247)), 1, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0083 : BasePool := (.node gPool6p54_pool54Part0081
    gPool6p54_pool54Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0084 : BasePool := (.node gPool6p54_pool54Part0080
    gPool6p54_pool54Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0085 : BasePool := (.leaf ⟨((7937, -1420, -1816),
    (1460, 8135, 20), (1784, -340, 8063)), 1, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0086 : BasePool := (.leaf ⟨((4537, -3620, 5884), (580,
    -6815, -4640), (6884, 2960, -3487)), 1, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0087 : BasePool := (.node gPool6p54_pool54Part0085
    gPool6p54_pool54Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0088 : BasePool := (.leaf ⟨((199, 2668, -7820),
    (7820, 2465, 1040), (2668, -7424, -2465)), 1, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0089 : BasePool := (.leaf ⟨((263, -1540, 8116), (8260,
    -65, -280), (116, 8120, 1537)), 2, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0090 : BasePool := (.node gPool6p54_pool54Part0088
    gPool6p54_pool54Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0091 : BasePool := (.node gPool6p54_pool54Part0087
    gPool6p54_pool54Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0092 : BasePool := (.node gPool6p54_pool54Part0084
    gPool6p54_pool54Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0093 : BasePool := (.node gPool6p54_pool54Part0077
    gPool6p54_pool54Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0094 : BasePool := (.leaf ⟨((-1375,
    -6700, -4640), (3500, -4735, 5800), (-7360, -1000, 3625)), 2, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0095 : BasePool := (.leaf ⟨((-4735, 5960,
    3220), (-6280, -5335, 640), (2540, -2080, 7585)), 2, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0096 : BasePool := (.node gPool6p54_pool54Part0094
    gPool6p54_pool54Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0097 : BasePool := (.leaf ⟨((6335,
    -4840, -2180), (-56, -3455, 7508), (-5308, -5740, -2681)), 2, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0098 : BasePool := (.leaf ⟨((-5825,
    -860, -5800), (-3676, 6905, 2668), (4568, 4460, -5249)), 2, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0099 : BasePool := (.node gPool6p54_pool54Part0097
    gPool6p54_pool54Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0100 : BasePool := (.node gPool6p54_pool54Part0096
    gPool6p54_pool54Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0101 : BasePool := (.leaf ⟨((1245, -6210, 5310), (3690,
    -4365, -5970), (7290, 3270, 2115)), 0, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0102 : BasePool := (.leaf ⟨((-8135, 20, -1460), (1340,
    3385,
    -7420), (580, -7540, -3335)), 3, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0103 : BasePool := (.node gPool6p54_pool54Part0101
    gPool6p54_pool54Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0104 : BasePool := (.leaf ⟨((-6045, 5454, 1422), (-1890,
    3,
    -8046), (-5310, -6210, 1245)), 0, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0105 : BasePool := (.leaf ⟨((-5085, 6174, 2082), (5970,
    3357, 4626), (2610, 4350, -6525)), 0, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0106 : BasePool := (.node gPool6p54_pool54Part0104
    gPool6p54_pool54Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0107 : BasePool := (.node gPool6p54_pool54Part0103
    gPool6p54_pool54Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0108 : BasePool := (.node gPool6p54_pool54Part0100
    gPool6p54_pool54Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0109 : BasePool := (.leaf ⟨((6985, -4400, -400), (-3280,
    -4663, -5984), (2960, 5216, -5687)), 2, 5,
    20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0110 : BasePool := (.leaf ⟨((6335, -2180, -4840), (5308,
    2681, 5740), (56, -7508, 3455)), 3, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0111 : BasePool := (.node gPool6p54_pool54Part0109
    gPool6p54_pool54Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0112 : BasePool := (.leaf ⟨((-6003, 4350, 3654), (-5046,
    -6525, -522), (2610, -2610, 7395)), 0, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0113 : BasePool := (.leaf ⟨((-7395, -2610, -2610), (3654,
    -6003, -4350), (-522, -5046, 6525)), 0, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0114 : BasePool := (.node gPool6p54_pool54Part0112
    gPool6p54_pool54Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0115 : BasePool := (.node gPool6p54_pool54Part0111
    gPool6p54_pool54Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0116 : BasePool := (.leaf ⟨((-2349, 7482, -2610), (-1218,
    2349, 7830), (7830, 2610, 435)), 0, 4, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0117 : BasePool := (.leaf ⟨((4031, -7192, 580), (5800,
    3625,
    4640), (-4292, -1856, 6815)), 2, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0118 : BasePool := (.node gPool6p54_pool54Part0116
    gPool6p54_pool54Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0119 : BasePool := (.leaf ⟨((-6707, 4826, 190), (874,
    893,
    8170), (4750, 6650, -1235)), 3, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0120 : BasePool := (.leaf ⟨((6061, 5510, 1102), (-3002,
    1805, 7486), (4750, -5890, 3325)), 3, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0121 : BasePool := (.node gPool6p54_pool54Part0119
    gPool6p54_pool54Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0122 : BasePool := (.node gPool6p54_pool54Part0118
    gPool6p54_pool54Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0123 : BasePool := (.node gPool6p54_pool54Part0115
    gPool6p54_pool54Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0124 : BasePool := (.node gPool6p54_pool54Part0108
    gPool6p54_pool54Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0125 : BasePool := (.node gPool6p54_pool54Part0093
    gPool6p54_pool54Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0126 : BasePool := (.node gPool6p54_pool54Part0062
    gPool6p54_pool54Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0127 : BasePool := (.leaf ⟨((3885, -4590, -5670), (-7290,
    -2205,
    -3210), (270, 6510, -5085)), 0, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0128 : BasePool := (.leaf ⟨((-7155, 3510, 2190), (2610,
    435,
    7830),
    (3210, 7470, -1485)), 0, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0129 : BasePool := (.node gPool6p54_pool54Part0127
    gPool6p54_pool54Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0130 : BasePool := (.leaf ⟨((-5149, 3382, 5510), (2090,
    -5795,
    5510), (6118, 4826, 2755)), 3, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0131 : BasePool := (.leaf ⟨((-5491, 1862, 5890), (2470,
    7885, -190),
    (-5662, 1634, -5795)), 2, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0132 : BasePool := (.node gPool6p54_pool54Part0130
    gPool6p54_pool54Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0133 : BasePool := (.node gPool6p54_pool54Part0129
    gPool6p54_pool54Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0134 : BasePool := (.leaf ⟨((-55, 7360, 3760), (640,
    -3745,
    7340), (8240, 340, -545)), 4, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0135 : BasePool := (.leaf ⟨((2425, 5300, -5860), (-7900,
    1735, -1700),
    (140, 6100, 5575)), 4, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0136 : BasePool := (.node gPool6p54_pool54Part0134
    gPool6p54_pool54Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0137 : BasePool := (.leaf ⟨((-6045, 1890, -5310), (5454,
    -3,
    -6210),
    (-1422, -8046, -1245)), 0, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0138 : BasePool := (.leaf ⟨((-6531, 5058, 270), (-3042,
    -4269, 6390),
    (4050, 4950, 5235)), 0, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0139 : BasePool := (.node gPool6p54_pool54Part0137
    gPool6p54_pool54Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0140 : BasePool := (.node gPool6p54_pool54Part0136
    gPool6p54_pool54Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0141 : BasePool := (.node gPool6p54_pool54Part0133
    gPool6p54_pool54Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0142 : BasePool := (.leaf ⟨((2695, -6860, 3740),
    (-1540, -4345, -6860), (7660, 1540, -2695)), 2, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0143 : BasePool := (.leaf ⟨((3357, -6174, 4350), (5970,
    5085, 2610), (-4626, 2082, 6525)), 0, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0144 : BasePool := (.node gPool6p54_pool54Part0142
    gPool6p54_pool54Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0145 : BasePool := (.leaf ⟨((4077, -1914, 6930), (-4950,
    -6525, 1110), (5214, -4698, -4365)), 0, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0146 : BasePool := (.leaf ⟨((2835, 6030, -4890), (7746,
    -2547,
    1350), (-522, -5046, -6525)), 0, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0147 : BasePool := (.node gPool6p54_pool54Part0145
    gPool6p54_pool54Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0148 : BasePool := (.node gPool6p54_pool54Part0144
    gPool6p54_pool54Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0149 : BasePool := (.leaf ⟨((-5085, 5670, -3210),
    (5046, 6003, 2610), (4122, -354, -7155)), 0, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0150 : BasePool := (.leaf ⟨((-7101, 4182, -630), (-2682,
    -3501, 6990), (3270, 6210, 4365)), 0, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0151 : BasePool := (.node gPool6p54_pool54Part0149
    gPool6p54_pool54Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0152 : BasePool := (.leaf ⟨((3357, 4350, -6174),
    (-4626, 6525, 2082), (5970, 2610, 5085)), 0, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0153 : BasePool := (.leaf ⟨((-4221, 5310, 4722), (-6990,
    -2115, -3870), (-1278, -5970, 5571)), 0, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0154 : BasePool := (.node gPool6p54_pool54Part0152
    gPool6p54_pool54Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0155 : BasePool := (.node gPool6p54_pool54Part0151
    gPool6p54_pool54Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0156 : BasePool := (.node gPool6p54_pool54Part0148
    gPool6p54_pool54Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0157 : BasePool := (.node gPool6p54_pool54Part0141
    gPool6p54_pool54Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0158 : BasePool := (.leaf ⟨((4077, -4950, 5214), (1914,
    6525, 4698), (-6930, -1110, 4365)), 0, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0159 : BasePool := (.leaf ⟨((-4851, 6618, 990), (-1782,
    -99,
    -8070), (-6450, -4950, 1485)), 0, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0160 : BasePool := (.node gPool6p54_pool54Part0158
    gPool6p54_pool54Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0161 : BasePool := (.leaf ⟨((-7585, 1420, 2960), (140,
    7585,
    -3280), (-3280, -2960, -6985)), 3, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0162 : BasePool := (.leaf ⟨((-4705, -5660, -3760),
    (-5860,
    5695, -1240), (3440, 1960, -7255)), 3, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0163 : BasePool := (.node gPool6p54_pool54Part0161
    gPool6p54_pool54Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0164 : BasePool := (.node gPool6p54_pool54Part0160
    gPool6p54_pool54Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0165 : BasePool := (.leaf ⟨((7585, -2080, -2540), (640,
    -5335, 6280), (-3220, -5960, -4735)), 3, 0, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0166 : BasePool := (.leaf ⟨((-5715, 90, -5970), (5862,
    -1485, -5634), (-1134, -8130, 963)), 0, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0167 : BasePool := (.node gPool6p54_pool54Part0165
    gPool6p54_pool54Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0168 : BasePool := (.leaf ⟨((-8253, -270, -354), (354,
    -7965, -2178), (-270, -2190, 7965)), 0, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0169 : BasePool := (.leaf ⟨((6525, -2610, -4350), (3858,
    7155, 1494), (3294, -3210, 6867)), 0, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0170 : BasePool := (.node gPool6p54_pool54Part0168
    gPool6p54_pool54Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0171 : BasePool := (.node gPool6p54_pool54Part0167
    gPool6p54_pool54Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0172 : BasePool := (.node gPool6p54_pool54Part0164
    gPool6p54_pool54Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0173 : BasePool := (.leaf ⟨((-6531, 5058, -270), (-3042,
    -4269, -6390), (-4050, -4950,
    5235)), 0, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0174 : BasePool := (.leaf ⟨((2495, -6040, 5060), (-232,
    5249, 6380), (-7876, -2068,
    1415)), 1, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0175 : BasePool := (.node gPool6p54_pool54Part0173
    gPool6p54_pool54Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0176 : BasePool := (.leaf ⟨((6569, -5008, -280), (4400,
    5975, -3640), (2408, 2744,
    7415)), 1, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0177 : BasePool := (.leaf ⟨((-3641, -3188, 6700), (6380,
    2465, 4640), (-3788, 7216, 1375)),
    1, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0178 : BasePool := (.node gPool6p54_pool54Part0176
    gPool6p54_pool54Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0179 : BasePool := (.node gPool6p54_pool54Part0175
    gPool6p54_pool54Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0180 : BasePool := (.leaf ⟨((-5047, -6496, 800), (-6304,
    4553, -2800), (1760,
    -2320, -7735)), 1, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0181 : BasePool := (.leaf ⟨((-2425, 5300, -5860), (-4852,
    3839, 5480), (6236, 5048,
    1985)), 1, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0182 : BasePool := (.node gPool6p54_pool54Part0180
    gPool6p54_pool54Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0183 : BasePool := (.leaf ⟨((2785, 160, 7780), (-1616,
    8095,
    412), (-7612, -1660,
    2759)), 1, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0184 : BasePool := (.leaf ⟨((-3641, 6700, -3188), (3788,
    -1375, -7216), (-6380, -4640,
    -2465)), 1, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0185 : BasePool := (.node gPool6p54_pool54Part0183
    gPool6p54_pool54Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0186 : BasePool := (.node gPool6p54_pool54Part0182
    gPool6p54_pool54Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0187 : BasePool := (.node gPool6p54_pool54Part0179
    gPool6p54_pool54Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0188 : BasePool := (.node gPool6p54_pool54Part0172
    gPool6p54_pool54Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0189 : BasePool := (.node gPool6p54_pool54Part0157
    gPool6p54_pool54Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0190 : BasePool := (.leaf ⟨((7265, -3760, -1180),
    (-3104, -3935, -6572), (2428, 6220, -4871)), 1, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0191 : BasePool := (.leaf ⟨((-3647, 5080, 5404),
    (-2440, 4865, -6220), (-7004, -4340, -647)), 1, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0192 : BasePool := (.node gPool6p54_pool54Part0190
    gPool6p54_pool54Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0193 : BasePool := (.leaf ⟨((2425, 5860,
    -5300), (6236, 1985, 5048), (4852, -5480, -3839)), 1, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0194 : BasePool := (.leaf ⟨((-6649, 4820, 932),
    (1868, 3935, -7024), (-4540, -5440, -4255)), 1, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0195 : BasePool := (.node gPool6p54_pool54Part0193
    gPool6p54_pool54Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0196 : BasePool := (.node gPool6p54_pool54Part0192
    gPool6p54_pool54Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0197 : BasePool := (.leaf ⟨((-4703,
    -2540, 6304), (-5260, 6215, -1420), (-4304, -4820, -5153)), 1, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0198 : BasePool := (.leaf ⟨((-5215,
    -6160, -1780), (-6304, 5345, -28), (1172, 1340, -8071)), 1, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0199 : BasePool := (.node gPool6p54_pool54Part0197
    gPool6p54_pool54Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0200 : BasePool := (.leaf ⟨((2465,
    6380, 4640), (-3188, -3641, 6700), (7216, -3788, 1375)), 1, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0201 : BasePool := (.leaf ⟨((4703, -6304,
    2540), (-4304, -5153, -4820), (5260, 1420, -6215)), 1, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0202 : BasePool := (.node gPool6p54_pool54Part0200
    gPool6p54_pool54Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0203 : BasePool := (.node gPool6p54_pool54Part0199
    gPool6p54_pool54Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0204 : BasePool := (.node gPool6p54_pool54Part0196
    gPool6p54_pool54Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0205 : BasePool := (.leaf ⟨((1705, 3760, -7160), (-7888,
    -841, -2320), (-1784, 7312, 3415)), 1, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0206 : BasePool := (.leaf ⟨((4423, -6836, -1420), (-2836,
    -223, -7760), (6380, 4640, -2465)), 2, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0207 : BasePool := (.node gPool6p54_pool54Part0205
    gPool6p54_pool54Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0208 : BasePool := (.leaf ⟨((5407, -6224, -580), (2176,
    2593, -7540), (5860, 4780, 3335)), 2, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0209 : BasePool := (.leaf ⟨((545, 8240, 340), (-3616,
    545,
    -7412), (-7412, 340, 3641)), 2, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0210 : BasePool := (.node gPool6p54_pool54Part0208
    gPool6p54_pool54Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0211 : BasePool := (.node gPool6p54_pool54Part0207
    gPool6p54_pool54Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0212 : BasePool := (.leaf ⟨((-4423, -3940, 5764), (-6980,
    2335, -3760), (164, -6880, -4577)), 2, 3, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0213 : BasePool := (.leaf ⟨((-7807, 1400, -2324), (-1960,
    1985, 7780), (1876, 7900, -1543)), 2, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0214 : BasePool := (.node gPool6p54_pool54Part0212
    gPool6p54_pool54Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0215 : BasePool := (.leaf ⟨((6497, 1760, -4796), (4400,
    2015, 6700), (2596, -7820, 647)), 2, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0216 : BasePool := (.leaf ⟨((-3199, 6680, -3668), (-4568,
    -4865, -4876), (-6100, 140, 5575)), 2, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0217 : BasePool := (.node gPool6p54_pool54Part0215
    gPool6p54_pool54Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0218 : BasePool := (.node gPool6p54_pool54Part0214
    gPool6p54_pool54Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0219 : BasePool := (.node gPool6p54_pool54Part0211
    gPool6p54_pool54Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0220 : BasePool := (.node gPool6p54_pool54Part0204
    gPool6p54_pool54Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0221 : BasePool := (.leaf ⟨((-7735, 1040, -2720), (-16,
    -7735, -2912), (-2912, -2720,
    7241)), 2, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0222 : BasePool := (.leaf ⟨((-6535, -1660, 4780), (-1436,
    8095, 848), (-4852, -160,
    -6689)), 2, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0223 : BasePool := (.node gPool6p54_pool54Part0221
    gPool6p54_pool54Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0224 : BasePool := (.leaf ⟨((-4225, -6700, -2360), (-748,
    -2311, 7900), (-7064,
    4252, 575)), 2, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0225 : BasePool := (.leaf ⟨((2689, -6152, 4820), (6280,
    4735, 2540), (-4652, 2836,
    6215)), 2, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0226 : BasePool := (.node gPool6p54_pool54Part0224
    gPool6p54_pool54Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0227 : BasePool := (.node gPool6p54_pool54Part0223
    gPool6p54_pool54Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0228 : BasePool := (.leaf ⟨((-5953, -5060, 2696), (-580,
    -3335, -7540),
    (5704, -5620, 2047)), 3, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0229 : BasePool := (.leaf ⟨((4423, -1420, -6836), (-6380,
    2465, -4640),
    (2836, 7760, 223)), 3, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0230 : BasePool := (.node gPool6p54_pool54Part0228
    gPool6p54_pool54Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0231 : BasePool := (.leaf ⟨((5407, -580, -6224), (-5860,
    -3335, -4780),
    (-2176, 7540, -2593)), 3, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0232 : BasePool := (.leaf ⟨((7175, 2140, 3500), (3364,
    -7105, -2552), (2348,
    3640, -7039)), 3, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0233 : BasePool := (.node gPool6p54_pool54Part0231
    gPool6p54_pool54Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0234 : BasePool := (.node gPool6p54_pool54Part0230
    gPool6p54_pool54Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0235 : BasePool := (.node gPool6p54_pool54Part0227
    gPool6p54_pool54Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0236 : BasePool := (.leaf ⟨((-4225, -2360, -6700),
    (-7064,
    575, 4252), (-748, 7900, -2311)), 3, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0237 : BasePool := (.leaf ⟨((-2209, -1100, -7888),
    (-4012,
    7225,
    116), (6880, 3860, -2465)), 3, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0238 : BasePool := (.node gPool6p54_pool54Part0236
    gPool6p54_pool54Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0239 : BasePool := (.leaf ⟨((-7073, -3760, -2036), (3200,
    -7265, 2300), (-2836, 1180, 7673)), 3, 3, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0240 : BasePool := (.leaf ⟨((-7807, -2324, 1400), (-1876,
    1543, -7900), (1960, -7780, -1985)), 3, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0241 : BasePool := (.node gPool6p54_pool54Part0239
    gPool6p54_pool54Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0242 : BasePool := (.node gPool6p54_pool54Part0238
    gPool6p54_pool54Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0243 : BasePool := (.leaf ⟨((-3199, -3668,
    6680), (6100, -5575, -140), (4568, 4876, 4865)), 3, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0244 : BasePool := (.leaf ⟨((-5335, -4280, -4640),
    (328, 5879, -5800), (6304, -3928, -3625)), 4, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0245 : BasePool := (.node gPool6p54_pool54Part0243
    gPool6p54_pool54Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0246 : BasePool := (.leaf ⟨((4537, -1684, -6700),
    (1516, 8063, -1000), (6740, -680, 4735)), 4, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0247 : BasePool := (.leaf ⟨((7777, 2336, -1540), (-1936,
    7777, 2020), (2020, -1540, 7865)), 4, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0248 : BasePool := (.node gPool6p54_pool54Part0246
    gPool6p54_pool54Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0249 : BasePool := (.node gPool6p54_pool54Part0245
    gPool6p54_pool54Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0250 : BasePool := (.node gPool6p54_pool54Part0242
    gPool6p54_pool54Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0251 : BasePool := (.node gPool6p54_pool54Part0235
    gPool6p54_pool54Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0252 : BasePool := (.node gPool6p54_pool54Part0220
    gPool6p54_pool54Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0253 : BasePool := (.node gPool6p54_pool54Part0189
    gPool6p54_pool54Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0254 : BasePool := (.node gPool6p54_pool54Part0126
    gPool6p54_pool54Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0255 : BasePool := (.leaf ⟨((-5575, 6100, -140), (-3668,
    -3199, 6680), (4876, 4568, 4865)), 4, 1,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0256 : BasePool := (.leaf ⟨((4183, 344, -7120), (-6056,
    -4183, -3760), (-3760, 7120, -1865)), 4, 1, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0257 : BasePool := (.node gPool6p54_pool54Part0255
    gPool6p54_pool54Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0258 : BasePool := (.leaf ⟨((5335, 4640, 4280), (-6304,
    3625, 3928), (328, -5800, 5879)), 4, 2, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0259 : BasePool := (.leaf ⟨((-4537, 6700, 1684), (-6740,
    -4735, 680), (1516, -1000, 8063)), 4, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0260 : BasePool := (.node gPool6p54_pool54Part0258
    gPool6p54_pool54Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0261 : BasePool := (.node gPool6p54_pool54Part0257
    gPool6p54_pool54Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0262 : BasePool := (.leaf ⟨((-3385, 4540, -6020), (-3364,
    -6815, -3248), (-6748, 1120, 4639)), 4,
    3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0263 : BasePool := (.leaf ⟨((3415, -2440, -7120), (-904,
    -7895, 2272), (-7472, -160, -3529)), 4, 3, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0264 : BasePool := (.node gPool6p54_pool54Part0262
    gPool6p54_pool54Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0265 : BasePool := (.leaf ⟨((-3385, -6020, 4540), (6748,
    -4639, -1120), (3364, 3248, 6815)), 4, 4,
    7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0266 : BasePool := (.leaf ⟨((3415, -7120, -2440), (7472,
    3529, 160), (904, -2272, 7895)), 4, 4, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0267 : BasePool := (.node gPool6p54_pool54Part0265
    gPool6p54_pool54Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0268 : BasePool := (.node gPool6p54_pool54Part0264
    gPool6p54_pool54Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0269 : BasePool := (.node gPool6p54_pool54Part0261
    gPool6p54_pool54Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0270 : BasePool := (.leaf ⟨((4343, 3976, 5800), (-5176,
    -2807, 5800), (4760, -6680,
    1015)), 4, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0271 : BasePool := (.leaf ⟨((5569, 4508, -4120), (1180,
    -6265, -5260), (-5992, 2956,
    -4865)), 4, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0272 : BasePool := (.node gPool6p54_pool54Part0270
    gPool6p54_pool54Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0273 : BasePool := (.leaf ⟨((5503, 3896, -4780), (904,
    -6847, -4540), (-6100,
    2500, -4985)), 4, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0274 : BasePool := (.leaf ⟨((1015, 1160, -8120), (5080,
    6335, 1540), (6440, -5180,
    65)), 3, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0275 : BasePool := (.node gPool6p54_pool54Part0273
    gPool6p54_pool54Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0276 : BasePool := (.node gPool6p54_pool54Part0272
    gPool6p54_pool54Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0277 : BasePool := (.leaf ⟨((-3069, 7470, -1758), (-6450,
    -1485, 4950),
    (4158, 3210, 6381)), 0, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0278 : BasePool := (.leaf ⟨((-435, 7830, 2610), (1674,
    2643,
    -7650), (-8082,
    126, -1725)), 0, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0279 : BasePool := (.node gPool6p54_pool54Part0277
    gPool6p54_pool54Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0280 : BasePool := (.leaf ⟨((-319, -4060, 7192), (6692,
    -4345, -2156), (4840,
    5740, 3455)), 2, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0281 : BasePool := (.leaf ⟨((-1079, 1040, -8128), (-6128,
    -5545, 104), (-5440, 6040,
    1495)), 4, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0282 : BasePool := (.node gPool6p54_pool54Part0280
    gPool6p54_pool54Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0283 : BasePool := (.node gPool6p54_pool54Part0279
    gPool6p54_pool54Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0284 : BasePool := (.node gPool6p54_pool54Part0276
    gPool6p54_pool54Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0285 : BasePool := (.node gPool6p54_pool54Part0269
    gPool6p54_pool54Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0286 : BasePool := (.leaf ⟨((-6559, 640, -4988), (-4688,
    -3745, 5684), (-1820, 7340, 3335)), 4, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0287 : BasePool := (.leaf ⟨((-1079, -8128, 1040), (5440,
    -1495,
    -6040), (6128, -104, 5545)), 4, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0288 : BasePool := (.node gPool6p54_pool54Part0286
    gPool6p54_pool54Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0289 : BasePool := (.leaf ⟨((6401, 5032, 1420), (-1000,
    -1025,
    8140), (5132, -6476, -185)), 4, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0290 : BasePool := (.leaf ⟨((4541, -6650, -1862), (-1862,
    -3325,
    7334), (-6650, -3610, -3325)), 4, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0291 : BasePool := (.node gPool6p54_pool54Part0289
    gPool6p54_pool54Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0292 : BasePool := (.node gPool6p54_pool54Part0288
    gPool6p54_pool54Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0293 : BasePool := (.leaf ⟨((7315, 2090, 3230),
    (3686, -5795, -4598), (1102, 5510, -6061)), 4, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0294 : BasePool := (.leaf ⟨((7315, 3230, 2090), (-1102,
    6061, -5510), (-3686, 4598, 5795)), 4, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0295 : BasePool := (.node gPool6p54_pool54Part0293
    gPool6p54_pool54Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0296 : BasePool := (.leaf ⟨((-4365, 6210, 3270),
    (-3690, 1245, -7290), (-5970, -5310, 2115)), 0, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0297 : BasePool := (.leaf ⟨((3325, -5890, 4750),
    (-3154, -5795, -4978), (6878, 190, -4579)), 3, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0298 : BasePool := (.node gPool6p54_pool54Part0296
    gPool6p54_pool54Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0299 : BasePool := (.node gPool6p54_pool54Part0295
    gPool6p54_pool54Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0300 : BasePool := (.node gPool6p54_pool54Part0292
    gPool6p54_pool54Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0301 : BasePool := (.leaf ⟨((-7875, -1110, 2250), (-2502,
    2925, -7314), (186, -7650, -3123)), 0, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0302 : BasePool := (.leaf ⟨((-8135, -1420, -340), (-860,
    6215, -5380), (1180, -5260, -6265)), 4, 0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0303 : BasePool := (.node gPool6p54_pool54Part0301
    gPool6p54_pool54Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0304 : BasePool := (.leaf ⟨((-2979, 6930, 3378), (-5970,
    -4365, 3690), (4878, -1110, 6579)), 0, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0305 : BasePool := (.leaf ⟨((-3555, -6990, 2610), (-4878,
    4365, 5046), (-5646, 630, -6003)), 0, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0306 : BasePool := (.node gPool6p54_pool54Part0304
    gPool6p54_pool54Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0307 : BasePool := (.node gPool6p54_pool54Part0303
    gPool6p54_pool54Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0308 : BasePool := (.leaf ⟨((-4995, 4890, 4410), (-4698,
    -6525, 1914), (4614, -1350, 6723)), 0, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0309 : BasePool := (.leaf ⟨((6237, -4830, -2466), (-5166,
    -6435, -462), (-1650, 1890, -7875)), 0, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0310 : BasePool := (.node gPool6p54_pool54Part0308
    gPool6p54_pool54Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0311 : BasePool := (.leaf ⟨((-6093, -4026, -3870),
    (-4410,
    -45, 6990), (-3426, 7218, -2115)), 0, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0312 : BasePool := (.leaf ⟨((5517, 1494, -5970), (-5370,
    5085, -3690), (3006, 6342, 4365)), 0, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0313 : BasePool := (.node gPool6p54_pool54Part0311
    gPool6p54_pool54Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0314 : BasePool := (.node gPool6p54_pool54Part0310
    gPool6p54_pool54Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0315 : BasePool := (.node gPool6p54_pool54Part0307
    gPool6p54_pool54Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0316 : BasePool := (.node gPool6p54_pool54Part0300
    gPool6p54_pool54Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0317 : BasePool := (.node gPool6p54_pool54Part0285
    gPool6p54_pool54Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0318 : BasePool := (.leaf ⟨((-4803, 4554, -4950), (4950,
    -1725, -6390),
    (-4554, -6678, -1725)), 0, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0319 : BasePool := (.leaf ⟨((-2135, 2320, -7640), (-3152,
    -7511, -1400),
    (-7336, 2552, 2825)), 1, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0320 : BasePool := (.node gPool6p54_pool54Part0318
    gPool6p54_pool54Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0321 : BasePool := (.leaf ⟨((-3487, 6884, 2960), (-5884,
    -4537,
    3620), (4640, -580, 6815)), 1, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0322 : BasePool := (.leaf ⟨((5729, -2428, -5440), (5860,
    3655, 4540),
    (1072, -7004, 4255)), 1, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0323 : BasePool := (.node gPool6p54_pool54Part0321
    gPool6p54_pool54Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0324 : BasePool := (.node gPool6p54_pool54Part0320
    gPool6p54_pool54Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0325 : BasePool := (.leaf ⟨((-7127, 640, -4136), (-3520,
    -5335, 5240), (-2264, 6280, 4873)), 1, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0326 : BasePool := (.leaf ⟨((-5729, 5440, 2428), (1072,
    4255,
    -7004), (-5860, -4540, -3655)), 1, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0327 : BasePool := (.node gPool6p54_pool54Part0325
    gPool6p54_pool54Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0328 : BasePool := (.leaf ⟨((-5825, 5860, -200), (5156,
    4985, -4108), (-2792, -3020, -7169)), 1, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0329 : BasePool := (.leaf ⟨((-6601, -4720, 1568), (368,
    2135,
    7976), (-4960, 6440, -1495)), 1, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0330 : BasePool := (.node gPool6p54_pool54Part0328
    gPool6p54_pool54Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0331 : BasePool := (.node gPool6p54_pool54Part0327
    gPool6p54_pool54Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0332 : BasePool := (.node gPool6p54_pool54Part0324
    gPool6p54_pool54Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0333 : BasePool := (.leaf ⟨((6601, -1568,
    4720), (-4960, -1495, 6440), (-368, -7976, -2135)), 1, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0334 : BasePool := (.leaf ⟨((7361, -3748,
    -280), (-220, 185, -8260), (3752, 7364, 65)), 1, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0335 : BasePool := (.node gPool6p54_pool54Part0333
    gPool6p54_pool54Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0336 : BasePool := (.leaf ⟨((-2335, 7280,
    3140), (3328, 3871, -6500), (-7196, -572, -4025)), 1, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0337 : BasePool := (.leaf ⟨((3265, -3080,
    -6940), (6328, -3071, 4340), (-4196, -7028, 1145)), 2, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0338 : BasePool := (.node gPool6p54_pool54Part0336
    gPool6p54_pool54Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0339 : BasePool := (.node gPool6p54_pool54Part0335
    gPool6p54_pool54Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0340 : BasePool := (.leaf ⟨((-4343, -6776, 1880), (2824,
    343, 7760), (-6440, 4720, 2135)), 2, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0341 : BasePool := (.leaf ⟨((3679, -4672, 5740), (-2320,
    -6815, -4060), (7028, 196, -4345)), 3, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0342 : BasePool := (.node gPool6p54_pool54Part0340
    gPool6p54_pool54Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0343 : BasePool := (.leaf ⟨((2425, -7900, 140), (1508,
    319,
    -8120), (7756, 2408, 1535)), 4, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0344 : BasePool := (.leaf ⟨((-5945, -4060, -4060), (4676,
    -6815, -32), (-3332, -2320, 7199)), 4, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0345 : BasePool := (.node gPool6p54_pool54Part0343
    gPool6p54_pool54Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0346 : BasePool := (.node gPool6p54_pool54Part0342
    gPool6p54_pool54Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0347 : BasePool := (.node gPool6p54_pool54Part0339
    gPool6p54_pool54Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0348 : BasePool := (.node gPool6p54_pool54Part0332
    gPool6p54_pool54Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0349 : BasePool := (.leaf ⟨((5767, -5860, -844), (3100,
    1985, 7400), (-5044, -5480, 3583)),
    4, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0350 : BasePool := (.leaf ⟨((1015, -8120, 1160), (7192,
    319,
    -4060), (3944, 1508, 7105)), 2, 4, 19,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0351 : BasePool := (.node gPool6p54_pool54Part0349
    gPool6p54_pool54Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0352 : BasePool := (.leaf ⟨((-1235, -2470, 7790), (190,
    -7885, -2470), (8170, -190, 1235)), 4, 0, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0353 : BasePool := (.leaf ⟨((-2755, -5510, -5510), (6118,
    -5149, 2090), (-4826, -3382, 5795)), 4, 4, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0354 : BasePool := (.node gPool6p54_pool54Part0352
    gPool6p54_pool54Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0355 : BasePool := (.node gPool6p54_pool54Part0351
    gPool6p54_pool54Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0356 : BasePool := (.leaf ⟨((-4345, 6860, -1540), (-1540,
    -2695, -7660), (-6860, -3740,
    2695)), 1, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0357 : BasePool := (.leaf ⟨((-6381, -3210, 4158), (4950,
    -1485, 6450), (-1758, 7470,
    3069)), 0, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0358 : BasePool := (.node gPool6p54_pool54Part0356
    gPool6p54_pool54Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0359 : BasePool := (.leaf ⟨((5715, 2610, -5370), (4722,
    -6525, 1854), (-3654,
    -4350, -6003)), 0, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0360 : BasePool := (.leaf ⟨((-1543, -7780, 2324), (-7900,
    1985, 1400), (-1876,
    -1960, -7807)), 1, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0361 : BasePool := (.node gPool6p54_pool54Part0359
    gPool6p54_pool54Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0362 : BasePool := (.node gPool6p54_pool54Part0358
    gPool6p54_pool54Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0363 : BasePool := (.node gPool6p54_pool54Part0355
    gPool6p54_pool54Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0364 : BasePool := (.leaf ⟨((2041, -580, -7988), (-4388,
    6815, -1616), (6700, 4640, 1375)), 3, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0365 : BasePool := (.leaf ⟨((3745, -7360, 340), (6256,
    2975,
    -4508), (3892, 2300, 6919)), 3, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0366 : BasePool := (.node gPool6p54_pool54Part0364
    gPool6p54_pool54Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0367 : BasePool := (.leaf ⟨((-6905, 4340, 1340), (-3052,
    -6239, 4480), (3364, 3248, 6815)), 4, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0368 : BasePool := (.leaf ⟨((-3357, 4626, -5970), (-4350,
    -6525,
    -2610), (-6174, 2082, 5085)), 0, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0369 : BasePool := (.node gPool6p54_pool54Part0367
    gPool6p54_pool54Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0370 : BasePool := (.node gPool6p54_pool54Part0366
    gPool6p54_pool54Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0371 : BasePool := (.leaf ⟨((1805, 5510, -5890),
    (-3002, 6061, 4750), (7486, 1102, 3325)), 1, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0372 : BasePool := (.leaf ⟨((-5715, 5370, -2610), (3654,
    6003, 4350), (4722, 1854, -6525)), 0, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0373 : BasePool := (.node gPool6p54_pool54Part0371
    gPool6p54_pool54Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0374 : BasePool := (.leaf ⟨((1543, -2324, 7780), (-1876,
    -7807, -1960), (7900, -1400, -1985)), 1, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0375 : BasePool := (.leaf ⟨((-1961, -5552, -5800), (6320,
    2615, -4640), (4952, -5536, 3625)), 2, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0376 : BasePool := (.node gPool6p54_pool54Part0374
    gPool6p54_pool54Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0377 : BasePool := (.node gPool6p54_pool54Part0373
    gPool6p54_pool54Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0378 : BasePool := (.node gPool6p54_pool54Part0370
    gPool6p54_pool54Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0379 : BasePool := (.node gPool6p54_pool54Part0363
    gPool6p54_pool54Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0380 : BasePool := (.node gPool6p54_pool54Part0348
    gPool6p54_pool54Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0381 : BasePool := (.node gPool6p54_pool54Part0317
    gPool6p54_pool54Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0382 : BasePool := (.leaf ⟨((-1735, 3380, -7340), (4372,
    -5921, -3760), (-6796, -4672, -545)), 2, 4, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0383 : BasePool := (.leaf ⟨((3745, 340, -7360), (3892,
    6919,
    2300), (6256, -4508, 2975)), 2, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0384 : BasePool := (.node gPool6p54_pool54Part0382
    gPool6p54_pool54Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0385 : BasePool := (.leaf ⟨((-6905, 1340, 4340), (-3364,
    -6815, -3248), (3052, -4480, 6239)), 4, 3, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0386 : BasePool := (.leaf ⟨((435, -7830, -2610), (3870,
    -2115, 6990), (-7290, -1590, 3555)), 0, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0387 : BasePool := (.node gPool6p54_pool54Part0385
    gPool6p54_pool54Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0388 : BasePool := (.node gPool6p54_pool54Part0384
    gPool6p54_pool54Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0389 : BasePool := (.leaf ⟨((-4705, -5860, 3440), (-5660,
    5695, 1960), (-3760, -1240, -7255)), 1,
    0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0390 : BasePool := (.leaf ⟨((-6535, -5060, -20), (-4820,
    6215, 2540), (-1540, 2020, -7865)), 4, 0, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0391 : BasePool := (.node gPool6p54_pool54Part0389
    gPool6p54_pool54Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0392 : BasePool := (.leaf ⟨((6435, 4410, -2730), (-4998,
    6435, -1386), (1386, 2730, 7677)), 0, 3, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0393 : BasePool := (.leaf ⟨((1725, 7650, -2610), (-7794,
    867, -2610), (-2142, 3006, 7395)), 0, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0394 : BasePool := (.node gPool6p54_pool54Part0392
    gPool6p54_pool54Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0395 : BasePool := (.node gPool6p54_pool54Part0391
    gPool6p54_pool54Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0396 : BasePool := (.node gPool6p54_pool54Part0388
    gPool6p54_pool54Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0397 : BasePool := (.leaf ⟨((2115, -1590, -7830), (7290,
    3699, 1218), (3270, -7218, 2349)),
    0, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0398 : BasePool := (.leaf ⟨((1415, 8140, -220), (220,
    185,
    8260), (8140, -1420, -185)), 3, 0, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0399 : BasePool := (.node gPool6p54_pool54Part0397
    gPool6p54_pool54Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0400 : BasePool := (.leaf ⟨((-6905, -2260, 3940), (-4540,
    3655, -5860), (-140, -7060, -4295)), 3, 0,
    20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0401 : BasePool := (.leaf ⟨((7175, 2140, -3500), (140,
    -7175, -4100), (-4100, 3500, -6265)), 4, 0, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0402 : BasePool := (.node gPool6p54_pool54Part0400
    gPool6p54_pool54Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0403 : BasePool := (.node gPool6p54_pool54Part0399
    gPool6p54_pool54Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0404 : BasePool := (.leaf ⟨((-575, -7900, 2360), (-3100,
    -1985, -7400), (7640, -1400,
    -2825)), 4, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0405 : BasePool := (.leaf ⟨((-1485, -4806, 6558), (-8070,
    1683, -594), (-990, -6510,
    -4995)), 0, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0406 : BasePool := (.node gPool6p54_pool54Part0404
    gPool6p54_pool54Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0407 : BasePool := (.leaf ⟨((-2115, 7794, 1758), (5970,
    333,
    5706), (5310, 2730,
    -5715)), 0, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0408 : BasePool := (.leaf ⟨((6089, -5200, 2048), (5552,
    5975, -1336), (-640, 2360,
    7895)), 1, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0409 : BasePool := (.node gPool6p54_pool54Part0407
    gPool6p54_pool54Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0410 : BasePool := (.node gPool6p54_pool54Part0406
    gPool6p54_pool54Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0411 : BasePool := (.node gPool6p54_pool54Part0403
    gPool6p54_pool54Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0412 : BasePool := (.node gPool6p54_pool54Part0396
    gPool6p54_pool54Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0413 : BasePool := (.leaf ⟨((-599, -8240, 232), (3632,
    -55, 7424), (-7400, 640, 3625)), 1, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0414 : BasePool := (.leaf ⟨((6215, -2020, 5060), (2332,
    -5951,
    -5240), (4924, 5368, -3905)), 1, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0415 : BasePool := (.node gPool6p54_pool54Part0413
    gPool6p54_pool54Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0416 : BasePool := (.leaf ⟨((6329, 1628, 5060), (5060,
    -4255,
    -4960), (1628, 6896, -4255)), 1, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0417 : BasePool := (.leaf ⟨((7265, 3200, 2300), (3760,
    -7073,
    -2036), (1180, 2836, -7673)), 1, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0418 : BasePool := (.node gPool6p54_pool54Part0416
    gPool6p54_pool54Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0419 : BasePool := (.node gPool6p54_pool54Part0415
    gPool6p54_pool54Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0420 : BasePool := (.leaf ⟨((1145, 860, 8140),
    (8156, 575, -1208), (-692, 8200, -769)), 2, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0421 : BasePool := (.leaf ⟨((5473, 5200, -3364), (-2720,
    -2015, -7540), (-5564, 6100, 377)), 2, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0422 : BasePool := (.node gPool6p54_pool54Part0420
    gPool6p54_pool54Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0423 : BasePool := (.leaf ⟨((575, 5860, -5800), (-7076,
    3335, 2668), (4232, 4780, 5249)), 3, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0424 : BasePool := (.leaf ⟨((385, -7060, -4280), (364,
    4295,
    -7052), (8248, 140, 511)), 3, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0425 : BasePool := (.node gPool6p54_pool54Part0423
    gPool6p54_pool54Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0426 : BasePool := (.node gPool6p54_pool54Part0422
    gPool6p54_pool54Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0427 : BasePool := (.node gPool6p54_pool54Part0419
    gPool6p54_pool54Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0428 : BasePool := (.leaf ⟨((2807, -6680,
    -3976), (5800, -1015, 5800), (-5176, -4760, 4343)), 3, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0429 : BasePool := (.leaf ⟨((-7337, -2320,
    3016), (400, -6985, -4400), (3784, -3760, 6313)), 3, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0430 : BasePool := (.node gPool6p54_pool54Part0428
    gPool6p54_pool54Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0431 : BasePool := (.leaf ⟨((2425, 5300,
    5860), (4852, 3839, -5480), (-6236, 5048, -1985)), 3, 4, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0432 : BasePool := (.leaf ⟨((3961, 3452,
    -6380), (-1700, -6625, -4640), (-7052, 3536, -2465)), 3, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0433 : BasePool := (.node gPool6p54_pool54Part0431
    gPool6p54_pool54Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0434 : BasePool := (.node gPool6p54_pool54Part0430
    gPool6p54_pool54Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0435 : BasePool := (.leaf ⟨((5921, 2272, 5300), (-3440,
    -4705, 5860), (4628, -6404, -2425)), 3, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0436 : BasePool := (.leaf ⟨((-6815, -580, -4640), (-1828,
    7879, 1700), (4304, 2428, -6625)), 3, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0437 : BasePool := (.node gPool6p54_pool54Part0435
    gPool6p54_pool54Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0438 : BasePool := (.leaf ⟨((-4985, -4780, 4540), (-6100,
    5503, -904), (-2500, -3896, -6847)), 3, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0439 : BasePool := (.leaf ⟨((-4031, -580, -7192), (-892,
    -8135, 1156), (-7160, 1340, 3905)), 4, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0440 : BasePool := (.node gPool6p54_pool54Part0438
    gPool6p54_pool54Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0441 : BasePool := (.node gPool6p54_pool54Part0437
    gPool6p54_pool54Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0442 : BasePool := (.node gPool6p54_pool54Part0434
    gPool6p54_pool54Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0443 : BasePool := (.node gPool6p54_pool54Part0427
    gPool6p54_pool54Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0444 : BasePool := (.node gPool6p54_pool54Part0412
    gPool6p54_pool54Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0445 : BasePool := (.leaf ⟨((-2759, -6388, 4460), (7340,
    -545, 3760), (-2612,
    5216, 5855)), 4, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0446 : BasePool := (.leaf ⟨((8071, -28, -1780), (1340,
    -5345, 6160), (-1172, -6304,
    -5215)), 4, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0447 : BasePool := (.node gPool6p54_pool54Part0445
    gPool6p54_pool54Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0448 : BasePool := (.leaf ⟨((1207, -8176, 80), (-2576,
    -457,
    -7840), (7760, 1120,
    -2615)), 4, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0449 : BasePool := (.leaf ⟨((385, 5240, 6380), (-3080,
    6017,
    -4756), (-7660, -2156,
    2233)), 4, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0450 : BasePool := (.node gPool6p54_pool54Part0448
    gPool6p54_pool54Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0451 : BasePool := (.node gPool6p54_pool54Part0447
    gPool6p54_pool54Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0452 : BasePool := (.leaf ⟨((435, -6786, 4698), (7830,
    1827,
    1914), (-2610,
    4350, 6525)), 0, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0453 : BasePool := (.leaf ⟨((-4705, 5660, 3760), (5860,
    5695, -1240), (-3440, 1960,
    -7255)), 2, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0454 : BasePool := (.node gPool6p54_pool54Part0452
    gPool6p54_pool54Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0455 : BasePool := (.leaf ⟨((-2015, -6100, 5200), (-6700,
    4225, 2360), (-4400,
    -3640, -5975)), 3, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0456 : BasePool := (.leaf ⟨((-3555, 6990, -2610), (4878,
    4365, 5046), (5646, 630,
    -6003)), 0, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0457 : BasePool := (.node gPool6p54_pool54Part0455
    gPool6p54_pool54Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0458 : BasePool := (.node gPool6p54_pool54Part0454
    gPool6p54_pool54Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0459 : BasePool := (.node gPool6p54_pool54Part0451
    gPool6p54_pool54Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0460 : BasePool := (.leaf ⟨((1485, 990, -8070), (-6450,
    -4851,
    -1782), (-4950, 6618, -99)), 0, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0461 : BasePool := (.leaf ⟨((5575, 2156, -5708), (140,
    -7775, -2800),
    (-6100, 1792, -5281)), 3, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0462 : BasePool := (.node gPool6p54_pool54Part0460
    gPool6p54_pool54Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0463 : BasePool := (.leaf ⟨((1705, 6160, -5240), (7984,
    -2135, 88),
    (-1288, -5080, -6391)), 1, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0464 : BasePool := (.leaf ⟨((1805, 8018, -874), (7790,
    -1501, 2318), (2090,
    -1330, -7885)), 1, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0465 : BasePool := (.node gPool6p54_pool54Part0463
    gPool6p54_pool54Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0466 : BasePool := (.node gPool6p54_pool54Part0462
    gPool6p54_pool54Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0467 : BasePool := (.leaf ⟨((-2205, 3210, -7290), (-6510,
    -5085,
    -270), (-4590, 5670, 3885)), 0, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0468 : BasePool := (.leaf ⟨((-1731, 6930, 4158), (-6930,
    915, -4410),
    (-4158, -4410, 5619)), 0, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0469 : BasePool := (.node gPool6p54_pool54Part0467
    gPool6p54_pool54Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0470 : BasePool := (.leaf ⟨((2615, -7136, 3248), (7840,
    2345,
    -1160), (80, 3448, 7511)), 3, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0471 : BasePool := (.leaf ⟨((-5149, 3382, -5510), (2090,
    -5795, -5510),
    (-6118, -4826, 2755)), 4, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0472 : BasePool := (.node gPool6p54_pool54Part0470
    gPool6p54_pool54Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0473 : BasePool := (.node gPool6p54_pool54Part0469
    gPool6p54_pool54Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0474 : BasePool := (.node gPool6p54_pool54Part0466
    gPool6p54_pool54Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0475 : BasePool := (.node gPool6p54_pool54Part0459
    gPool6p54_pool54Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0476 : BasePool := (.leaf ⟨((1725, -2610,
    7650), (-2142, 7395, 3006), (-7794, -2610, 867)), 0, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0477 : BasePool := (.leaf ⟨((-6435, 2730, -4410),
    (1386, 7677, 2730), (4998, 1386, -6435)), 0, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0478 : BasePool := (.node gPool6p54_pool54Part0476
    gPool6p54_pool54Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0479 : BasePool := (.leaf ⟨((1415, -220, -8140),
    (8140, -185, 1420), (-220, -8260, 185)), 1, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0480 : BasePool := (.leaf ⟨((-185, 1420, -8140), (8260,
    -185, -220), (-220, -8140, -1415)), 2, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0481 : BasePool := (.node gPool6p54_pool54Part0479
    gPool6p54_pool54Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0482 : BasePool := (.node gPool6p54_pool54Part0478
    gPool6p54_pool54Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0483 : BasePool := (.leaf ⟨((-6905, 3940,
    -2260), (-140, -4295, -7060), (-4540, -5860, 3655)), 2, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0484 : BasePool := (.leaf ⟨((-6185, -5440,
    -680), (-2720, 3935, -6740), (4760, -4820, -4735)), 3, 0, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0485 : BasePool := (.node gPool6p54_pool54Part0483
    gPool6p54_pool54Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0486 : BasePool := (.leaf ⟨((-1347,
    7290, -3654), (-8154, -1245, 522), (-90, 3690, 7395)), 0, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0487 : BasePool := (.leaf ⟨((819, -4050,
    7158), (8130, 1485, -90), (-1242, 7050, 4131)), 0, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0488 : BasePool := (.node gPool6p54_pool54Part0486
    gPool6p54_pool54Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0489 : BasePool := (.node gPool6p54_pool54Part0485
    gPool6p54_pool54Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0490 : BasePool := (.node gPool6p54_pool54Part0482
    gPool6p54_pool54Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0491 : BasePool := (.leaf ⟨((-7347, -3654, -990), (-3690,
    7395, 90), (846, 522, -8205)), 0, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0492 : BasePool := (.leaf ⟨((-7395,
    -3654, -522), (-3690, 7347, 846), (90, 990, -8205)), 0, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0493 : BasePool := (.node gPool6p54_pool54Part0491
    gPool6p54_pool54Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0494 : BasePool := (.leaf ⟨((-2115,
    1758, 7794), (-5310, 5715, -2730), (-5970, -5706, -333)), 0, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0495 : BasePool := (.leaf ⟨((6215, 5060,
    -2020), (4924, -3905, 5368), (2332, -5240, -5951)), 1, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0496 : BasePool := (.node gPool6p54_pool54Part0494
    gPool6p54_pool54Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0497 : BasePool := (.node gPool6p54_pool54Part0493
    gPool6p54_pool54Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0498 : BasePool := (.leaf ⟨((6329, 5060, 1628), (1628,
    -4255, 6896), (5060, -4960, -4255)), 1, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0499 : BasePool := (.leaf ⟨((5369, -6220, -892), (-6092,
    -4865, -2744), (1540, 2440, -7745)), 1, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0500 : BasePool := (.node gPool6p54_pool54Part0498
    gPool6p54_pool54Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0501 : BasePool := (.leaf ⟨((-6215, -2540, -4820), (5260,
    -4703, -4304), (-1420, -6304, 5153)), 1, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0502 : BasePool := (.leaf ⟨((-7265, -2300, -3200), (1180,
    -7673, 2836), (-3760, 2036, 7073)), 1, 5, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0503 : BasePool := (.node gPool6p54_pool54Part0501
    gPool6p54_pool54Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0504 : BasePool := (.node gPool6p54_pool54Part0500
    gPool6p54_pool54Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0505 : BasePool := (.node gPool6p54_pool54Part0497
    gPool6p54_pool54Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0506 : BasePool := (.node gPool6p54_pool54Part0490
    gPool6p54_pool54Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0507 : BasePool := (.node gPool6p54_pool54Part0475
    gPool6p54_pool54Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0508 : BasePool := (.node gPool6p54_pool54Part0444
    gPool6p54_pool54Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0509 : BasePool := (.node gPool6p54_pool54Part0381
    gPool6p54_pool54Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p54_pool54Part0510 : BasePool := (.node gPool6p54_pool54Part0254
    gPool6p54_pool54Part0509)

/-- Generated certificate root. -/
noncomputable def pool54 : BasePool := gPool6p54_pool54Part0510

theorem pool54_ok : poolValid 19 29 dirs19 dirs29 pool54 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
