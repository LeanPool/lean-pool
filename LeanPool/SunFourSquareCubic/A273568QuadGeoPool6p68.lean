/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p68 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool68` for the quad geo pool6p68 case. -/
noncomputable abbrev gPool6p68_pool68Part0000 : BasePool := (.leaf ⟨((5335, 328, 6304), (4280,
    5879,
    -3928), (-4640, 5800, 3625)), 1, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0001 : BasePool := (.leaf ⟨((-2785, -1348, 7664), (-7580,
    2311,
    -2348), (-1760, -7820, -2015)), 1, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0002 : BasePool := (.node gPool6p68_pool68Part0000
    gPool6p68_pool68Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0003 : BasePool := (.leaf ⟨((65, 8008, 2044), (-8120,
    -319, 1508), (1540, -2020, 7865)), 4, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0004 : BasePool := (.leaf ⟨((4025, -1388, 7084), (-6100,
    -4991,
    2488), (3860, -6440, -3455)), 4, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0005 : BasePool := (.node gPool6p68_pool68Part0003
    gPool6p68_pool68Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0006 : BasePool := (.node gPool6p68_pool68Part0002
    gPool6p68_pool68Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0007 : BasePool := (.leaf ⟨((-1245, -7290, 3690),
    (-8154, 1347, -90), (-522, -3654, -7395)), 0, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0008 : BasePool := (.leaf ⟨((-8163, -666, 1110), (1110,
    45, 8190), (-666, 8238, 45)), 0, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0009 : BasePool := (.node gPool6p68_pool68Part0007
    gPool6p68_pool68Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0010 : BasePool := (.leaf ⟨((4985, 692, -6556), (4780,
    5281,
    4192), (4540, -6320, 2785)), 1, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0011 : BasePool := (.leaf ⟨((-6815, -2320, -4060),
    (-4480,
    1183,
    6844), (-1340, 7844, -2233)), 4, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0012 : BasePool := (.node gPool6p68_pool68Part0010
    gPool6p68_pool68Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0013 : BasePool := (.node gPool6p68_pool68Part0009
    gPool6p68_pool68Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0014 : BasePool := (.node gPool6p68_pool68Part0006
    gPool6p68_pool68Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0015 : BasePool := (.leaf ⟨((3385, -6748,
    -3364), (6020, 4639, -3248), (4540, -1120, 6815)), 4, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0016 : BasePool := (.leaf ⟨((-5945, 5684, 812),
    (4060, 3335, 6380), (4060, 4988, -5191)), 4, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0017 : BasePool := (.node gPool6p68_pool68Part0015
    gPool6p68_pool68Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0018 : BasePool := (.leaf ⟨((6381, -3210, -4158),
    (4950, 1485, 6450), (-1758, -7470, 3069)), 0, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0019 : BasePool := (.leaf ⟨((7155, 2190, 3510), (162,
    -7155, 4134), (4134, -3510, -6237)), 0, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0020 : BasePool := (.node gPool6p68_pool68Part0018
    gPool6p68_pool68Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0021 : BasePool := (.node gPool6p68_pool68Part0017
    gPool6p68_pool68Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0022 : BasePool := (.leaf ⟨((-3459, -7038,
    2610), (-738, -2541, -7830), (7470, -3510, 435)), 0, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0023 : BasePool := (.leaf ⟨((7965, -1530, -1590),
    (1590, 8109, 162), (1530, -462, 8109)), 0, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0024 : BasePool := (.node gPool6p68_pool68Part0022
    gPool6p68_pool68Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0025 : BasePool := (.leaf ⟨((2785, -1760, -7580),
    (-7664, -2015, -2348), (-1348, 7820, -2311)), 1, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0026 : BasePool := (.leaf ⟨((7841, 80, 2612),
    (-1312, 7265, 3716), (-2260, -3940, 6905)), 1, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0027 : BasePool := (.node gPool6p68_pool68Part0025
    gPool6p68_pool68Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0028 : BasePool := (.node gPool6p68_pool68Part0024
    gPool6p68_pool68Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0029 : BasePool := (.node gPool6p68_pool68Part0021
    gPool6p68_pool68Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0030 : BasePool := (.node gPool6p68_pool68Part0014
    gPool6p68_pool68Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0031 : BasePool := (.leaf ⟨((5369, -892, 6220), (1540,
    -7745, -2440), (6092, 2744, -4865)), 2, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0032 : BasePool := (.leaf ⟨((505, -7316, 3812), (-4460,
    -3455, -6040), (6940, -1688, -4159)), 2, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0033 : BasePool := (.node gPool6p68_pool68Part0031
    gPool6p68_pool68Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0034 : BasePool := (.leaf ⟨((7585, 3220, -640), (140,
    -1927,
    -8036), (-3280, 7364, -1823)), 2, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0035 : BasePool := (.leaf ⟨((-3625, -4640, 5800), (7360,
    -1375, 3500), (-1000, 6700, 4735)), 4, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0036 : BasePool := (.node gPool6p68_pool68Part0034
    gPool6p68_pool68Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0037 : BasePool := (.node gPool6p68_pool68Part0033
    gPool6p68_pool68Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0038 : BasePool := (.leaf ⟨((7155, -1494, 3858), (-3210,
    -6867, 3294), (2610, -4350, -6525)), 0, 5, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0039 : BasePool := (.leaf ⟨((5641, 88, 6040), (-1240,
    8105,
    1040), (-5912, -1616, 5545)), 1, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0040 : BasePool := (.node gPool6p68_pool68Part0038
    gPool6p68_pool68Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0041 : BasePool := (.leaf ⟨((-575, 8200, -860), (8168,
    449,
    -1180), (-1124, -932, -8135)), 1, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0042 : BasePool := (.leaf ⟨((-2849, -1232, 7660), (640,
    8095, 1540), (-7732, 1124, -2695)), 1, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0043 : BasePool := (.node gPool6p68_pool68Part0041
    gPool6p68_pool68Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0044 : BasePool := (.node gPool6p68_pool68Part0040
    gPool6p68_pool68Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0045 : BasePool := (.node gPool6p68_pool68Part0037
    gPool6p68_pool68Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0046 : BasePool := (.leaf ⟨((-2785, -580, -7760), (2332,
    7801, -1420), (7424, -2668,
    -2465)), 2, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0047 : BasePool := (.leaf ⟨((-6185, 4760, -2720), (4760,
    6697, 896), (2720, -896, -7753)),
    3, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0048 : BasePool := (.node gPool6p68_pool68Part0046
    gPool6p68_pool68Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0049 : BasePool := (.leaf ⟨((-65, -1540, -8120), (8260,
    263,
    -116), (280, -8116, 1537)), 3,
    5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0050 : BasePool := (.leaf ⟨((2425, 4628, -6404), (-5300,
    5921, 2272), (5860, 3440, 4705)), 3, 6, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0051 : BasePool := (.node gPool6p68_pool68Part0049
    gPool6p68_pool68Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0052 : BasePool := (.node gPool6p68_pool68Part0048
    gPool6p68_pool68Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0053 : BasePool := (.leaf ⟨((2015, -4400, 6700), (-1760,
    6497, 4796), (-7820, -2596, 647)),
    4, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0054 : BasePool := (.leaf ⟨((185, 3380, 7540), (3380,
    -6913,
    3016), (7540, 3016, -1537)), 2, 5,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0055 : BasePool := (.node gPool6p68_pool68Part0053
    gPool6p68_pool68Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0056 : BasePool := (.leaf ⟨((1805, 5510, 5890), (-3002,
    6061, -4750), (-7486, -1102, 3325)), 2,
    4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0057 : BasePool := (.leaf ⟨((6905, 3676, 2668), (860,
    -5825,
    5800), (4460, -4568, -5249)), 4, 5, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0058 : BasePool := (.node gPool6p68_pool68Part0056
    gPool6p68_pool68Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0059 : BasePool := (.node gPool6p68_pool68Part0055
    gPool6p68_pool68Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0060 : BasePool := (.node gPool6p68_pool68Part0052
    gPool6p68_pool68Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0061 : BasePool := (.node gPool6p68_pool68Part0045
    gPool6p68_pool68Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0062 : BasePool := (.node gPool6p68_pool68Part0030
    gPool6p68_pool68Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0063 : BasePool := (.leaf ⟨((-2755, 1102, -7714), (190,
    8189, 1102),
    (7790, 190, -2755)), 3, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0064 : BasePool := (.leaf ⟨((6185, 2720, 4760), (3808,
    3031,
    -6680), (-3944,
    7192, 1015)), 1, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0065 : BasePool := (.node gPool6p68_pool68Part0063
    gPool6p68_pool68Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0066 : BasePool := (.leaf ⟨((-3415, 2960, 6920), (7120,
    -1193, 4024), (2440,
    7624, -2057)), 1, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0067 : BasePool := (.leaf ⟨((4295, -5564, -4348), (3940,
    -2335, 6880), (-5860,
    -5648, 1439)), 3, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0068 : BasePool := (.node gPool6p68_pool68Part0066
    gPool6p68_pool68Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0069 : BasePool := (.node gPool6p68_pool68Part0065
    gPool6p68_pool68Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0070 : BasePool := (.leaf ⟨((7175, 2572, 3196), (-3500,
    479,
    7472),
    (2140, -7840, 1505)), 4, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0071 : BasePool := (.leaf ⟨((3361, -6752, -3380), (-3760,
    -4705, 5660),
    (-6548, -764, -4985)), 1, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0072 : BasePool := (.node gPool6p68_pool68Part0070
    gPool6p68_pool68Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0073 : BasePool := (.leaf ⟨((-6919, 4292, -1420), (-3620,
    -6815,
    -2960), (-2708, -1856, 7585)), 1, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0074 : BasePool := (.leaf ⟨((-575, -7064, 4252), (-2360,
    4225,
    6700), (-7900, -748, -2311)), 1, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0075 : BasePool := (.node gPool6p68_pool68Part0073
    gPool6p68_pool68Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0076 : BasePool := (.node gPool6p68_pool68Part0072
    gPool6p68_pool68Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0077 : BasePool := (.node gPool6p68_pool68Part0069
    gPool6p68_pool68Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0078 : BasePool := (.leaf ⟨((5975, 2360,
    5200), (-5704, 2825, 5272), (-272, -7400, 3671)), 2, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0079 : BasePool := (.leaf ⟨((-385, -3080,
    -7660), (-7592, -2881, 1540), (-3244, 7108, -2695)), 3, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0080 : BasePool := (.node gPool6p68_pool68Part0078
    gPool6p68_pool68Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0081 : BasePool := (.leaf ⟨((-263,
    -1540, -8116), (8260, 65, -280), (116, -8120, 1537)), 4, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0082 : BasePool := (.leaf ⟨((-2551, -680,
    -7832), (5032, 6185, -2176), (6040, -5440, -1495)), 4, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0083 : BasePool := (.node gPool6p68_pool68Part0081
    gPool6p68_pool68Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0084 : BasePool := (.node gPool6p68_pool68Part0080
    gPool6p68_pool68Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0085 : BasePool := (.leaf ⟨((1975, 3200, -7360), (7808,
    -2519, 1000), (-1856, -7192, -3625)), 4, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0086 : BasePool := (.leaf ⟨((2345, -1160, 7840), (-3448,
    -7511, -80), (7136, -3248, -2615)), 4, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0087 : BasePool := (.node gPool6p68_pool68Part0085
    gPool6p68_pool68Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0088 : BasePool := (.leaf ⟨((4871, -2428, 6220), (-1180,
    7265, 3760), (-6572, -3104, 3935)), 2, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0089 : BasePool := (.leaf ⟨((5795, -5662, -1634), (-5890,
    -5491, -1862), (190, 2470, -7885)), 2, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0090 : BasePool := (.node gPool6p68_pool68Part0088
    gPool6p68_pool68Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0091 : BasePool := (.node gPool6p68_pool68Part0087
    gPool6p68_pool68Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0092 : BasePool := (.node gPool6p68_pool68Part0084
    gPool6p68_pool68Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0093 : BasePool := (.node gPool6p68_pool68Part0077
    gPool6p68_pool68Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0094 : BasePool := (.leaf ⟨((-4365, -5970, 3690), (3006,
    -5517, -5370), (6342, -1494,
    5085)), 0, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0095 : BasePool := (.leaf ⟨((-7127, -4120, 736), (1000,
    -265, 8200), (-4064, 7160, 727)),
    3, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0096 : BasePool := (.node gPool6p68_pool68Part0094
    gPool6p68_pool68Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0097 : BasePool := (.leaf ⟨((265, 8152, -1336), (-4120,
    1289, 7048), (7160, 440, 4105)), 2,
    6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0098 : BasePool := (.leaf ⟨((-5951, -2020, 5368), (2332,
    6215, 4924), (-5240, 5060, -3905)), 3, 3, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0099 : BasePool := (.node gPool6p68_pool68Part0097
    gPool6p68_pool68Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0100 : BasePool := (.node gPool6p68_pool68Part0096
    gPool6p68_pool68Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0101 : BasePool := (.leaf ⟨((2825, 2360, 7400), (-5704,
    5975, 272), (-5272, -5200, 3671)), 1,
    3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0102 : BasePool := (.leaf ⟨((-3625, 7400, -640), (-7192,
    -3319, 2360), (1856, 1592, 7895)), 1, 4, 20,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0103 : BasePool := (.node gPool6p68_pool68Part0101
    gPool6p68_pool68Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0104 : BasePool := (.leaf ⟨((-727, -8200, 736), (7160,
    -265,
    4120), (-4064, 1000, 7127)), 2, 3, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0105 : BasePool := (.leaf ⟨((-1247, -6380, -5104),
    (-1100,
    -4985, 6500), (-8096, 1660, -97)), 2, 3, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0106 : BasePool := (.node gPool6p68_pool68Part0104
    gPool6p68_pool68Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0107 : BasePool := (.node gPool6p68_pool68Part0103
    gPool6p68_pool68Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0108 : BasePool := (.node gPool6p68_pool68Part0100
    gPool6p68_pool68Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0109 : BasePool := (.leaf ⟨((6199, -3200, -4432), (3968,
    -1975, 6976), (-3760,
    -7360, 55)), 2, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0110 : BasePool := (.leaf ⟨((-4295, 5860, -3940), (-4124,
    -5825, -4168), (-5732, -200,
    5951)), 2, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0111 : BasePool := (.node gPool6p68_pool68Part0109
    gPool6p68_pool68Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0112 : BasePool := (.leaf ⟨((265, 5960, -5720), (3256,
    -5335, -5408), (-7592,
    -2080, -2519)), 3, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0113 : BasePool := (.leaf ⟨((8095, -1540, 640), (-1124,
    -2695, 7732), (-1232,
    -7660, -2849)), 3, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0114 : BasePool := (.node gPool6p68_pool68Part0112
    gPool6p68_pool68Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0115 : BasePool := (.node gPool6p68_pool68Part0111
    gPool6p68_pool68Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0116 : BasePool := (.leaf ⟨((97, 2720, 7804), (-7120,
    -3935,
    1460),
    (4196, -6740, 2297)), 3, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0117 : BasePool := (.leaf ⟨((3463, -4900, -5684), (4900,
    -3265, 5800),
    (-5684, -5800, 1537)), 3, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0118 : BasePool := (.node gPool6p68_pool68Part0116
    gPool6p68_pool68Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0119 : BasePool := (.leaf ⟨((-1607, 6980, -4124), (7580,
    2785,
    1760), (2876, -3440, -6943)), 3, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0120 : BasePool := (.leaf ⟨((3137, -7160, 2684), (-7640,
    -2815,
    1420), (-316, -3020, -7687)), 3, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0121 : BasePool := (.node gPool6p68_pool68Part0119
    gPool6p68_pool68Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0122 : BasePool := (.node gPool6p68_pool68Part0118
    gPool6p68_pool68Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0123 : BasePool := (.node gPool6p68_pool68Part0115
    gPool6p68_pool68Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0124 : BasePool := (.node gPool6p68_pool68Part0108
    gPool6p68_pool68Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0125 : BasePool := (.node gPool6p68_pool68Part0093
    gPool6p68_pool68Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0126 : BasePool := (.node gPool6p68_pool68Part0062
    gPool6p68_pool68Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0127 : BasePool := (.leaf ⟨((-3415, 2320, 7160), (7312,
    -841, 3760), (1784, 7888, -1705)), 3, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0128 : BasePool := (.leaf ⟨((-2615, -7504, 2272), (7760,
    -2135, 1880), (-1120, 2728, 7721)), 3, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0129 : BasePool := (.node gPool6p68_pool68Part0127
    gPool6p68_pool68Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0130 : BasePool := (.leaf ⟨((5831, -5660, -1508), (-4508,
    -5695, 3944), (-3740, -1960, -7105)), 4, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0131 : BasePool := (.leaf ⟨((7393, -2320, 2876), (-3520,
    -2465, 7060), (-1124, -7540, -3193)), 4, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0132 : BasePool := (.node gPool6p68_pool68Part0130
    gPool6p68_pool68Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0133 : BasePool := (.node gPool6p68_pool68Part0129
    gPool6p68_pool68Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0134 : BasePool := (.leaf ⟨((-7615, 2920, -1340), (1432,
    -1,
    -8140), (-2876, -7732, -505)), 4, 4,
    18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0135 : BasePool := (.leaf ⟨((-7265, -2428, 3104), (-1180,
    -4871, -6572), (3760, -6220, 3935)), 4, 6, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0136 : BasePool := (.node gPool6p68_pool68Part0134
    gPool6p68_pool68Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0137 : BasePool := (.leaf ⟨((-6815, -580, 4640), (-3620,
    -4537, -5884), (2960, -6884, 3487)), 4, 6,
    15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0138 : BasePool := (.leaf ⟨((2975, -7360, 2300), (-6256,
    -3745, -3892), (4508, -340, -6919)), 1, 3, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0139 : BasePool := (.node gPool6p68_pool68Part0137
    gPool6p68_pool68Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0140 : BasePool := (.node gPool6p68_pool68Part0136
    gPool6p68_pool68Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0141 : BasePool := (.node gPool6p68_pool68Part0133
    gPool6p68_pool68Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0142 : BasePool := (.leaf ⟨((-5153, -1420, 6304), (-4820,
    6215, -2540), (-4304,
    -5260, -4703)), 3, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0143 : BasePool := (.leaf ⟨((1505, 8068, 976), (-2140,
    1351,
    -7868), (-7840, 1180,
    2335)), 4, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0144 : BasePool := (.node gPool6p68_pool68Part0142
    gPool6p68_pool68Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0145 : BasePool := (.leaf ⟨((319, -7192, -4060), (8120,
    1015, -1160), (1508,
    -3944, 7105)), 4, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0146 : BasePool := (.leaf ⟨((-6707, -874, 4750), (4826,
    -893, 6650), (-190, 8170,
    1235)), 3, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0147 : BasePool := (.node gPool6p68_pool68Part0145
    gPool6p68_pool68Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0148 : BasePool := (.node gPool6p68_pool68Part0144
    gPool6p68_pool68Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0149 : BasePool := (.leaf ⟨((-1705, 3760, 7160), (-6160,
    -5345, 1340),
    (5240, -5060, 3905)), 3, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0150 : BasePool := (.leaf ⟨((-4131, -2670, -6642),
    (-6030,
    -2835, 4890),
    (-3858, 7290, -531)), 0, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0151 : BasePool := (.node gPool6p68_pool68Part0149
    gPool6p68_pool68Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0152 : BasePool := (.leaf ⟨((-189, 3402, 7530), (7098,
    -3789, 1890),
    (4230, 6510, -2835)), 0, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0153 : BasePool := (.leaf ⟨((3935, -3760, 6220), (-7120,
    -3415, 2440), (1460,
    -6520, -4865)), 2, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0154 : BasePool := (.node gPool6p68_pool68Part0152
    gPool6p68_pool68Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0155 : BasePool := (.node gPool6p68_pool68Part0151
    gPool6p68_pool68Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0156 : BasePool := (.node gPool6p68_pool68Part0148
    gPool6p68_pool68Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0157 : BasePool := (.node gPool6p68_pool68Part0141
    gPool6p68_pool68Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0158 : BasePool := (.leaf ⟨((-3, -1350, -8154),
    (-2646, 7725, -1278), (7830, 2610, -435)), 0, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0159 : BasePool := (.leaf ⟨((435, -7290, -3870), (-4698,
    -3405, 5886), (-6786, 1890, -4323)), 0, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0160 : BasePool := (.node gPool6p68_pool68Part0158
    gPool6p68_pool68Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0161 : BasePool := (.leaf ⟨((-3, -2646, -7830),
    (1350, -7725, 2610), (-8154, -1278, 435)), 0, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0162 : BasePool := (.leaf ⟨((6045, -5310, -1890),
    (-5634, -5613, -2250), (162, 2934, -7725)), 0, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0163 : BasePool := (.node gPool6p68_pool68Part0161
    gPool6p68_pool68Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0164 : BasePool := (.node gPool6p68_pool68Part0160
    gPool6p68_pool68Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0165 : BasePool := (.leaf ⟨((5897,
    -1000, -5704), (5720, -265, 5960), (-904, -8200, 503)), 1, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0166 : BasePool := (.leaf ⟨((-727, -8200,
    -736), (7160, -265, -4120), (4064, -1000, 7127)), 1, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0167 : BasePool := (.node gPool6p68_pool68Part0165
    gPool6p68_pool68Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0168 : BasePool := (.leaf ⟨((959, -8200,
    -388), (7112, 1025, -4084), (4100, 140, 7175)), 1, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0169 : BasePool := (.leaf ⟨((-7687, 3020, -316),
    (1420, 2815, -7640), (-2684, -7160, -3137)), 1, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0170 : BasePool := (.node gPool6p68_pool68Part0168
    gPool6p68_pool68Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0171 : BasePool := (.node gPool6p68_pool68Part0167
    gPool6p68_pool68Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0172 : BasePool := (.node gPool6p68_pool68Part0164
    gPool6p68_pool68Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0173 : BasePool := (.leaf ⟨((-841, -2320, -7888), (-4112,
    6985, -1616), (7120, 3760, -1865)), 1, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0174 : BasePool := (.leaf ⟨((-4553, 2800, 6304), (2320,
    7735, -1760), (-6496, 800, -5047)), 1, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0175 : BasePool := (.node gPool6p68_pool68Part0173
    gPool6p68_pool68Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0176 : BasePool := (.leaf ⟨((-3233, -5300, -5456), (6100,
    1735, -5300), (4544, -6100, 3233)), 1, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0177 : BasePool := (.leaf ⟨((2695, -3740, -6860), (-3364,
    -7105, 2552), (-7052, 1960, -3839)), 1, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0178 : BasePool := (.node gPool6p68_pool68Part0176
    gPool6p68_pool68Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0179 : BasePool := (.node gPool6p68_pool68Part0175
    gPool6p68_pool68Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0180 : BasePool := (.leaf ⟨((7265, -3940, 80), (3716,
    6905,
    2612), (-1312, -2260, 7841)), 1, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0181 : BasePool := (.leaf ⟨((1345, -8060, 1240), (-5828,
    -71, 5860), (-5704, -1828, -5695)), 1, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0182 : BasePool := (.node gPool6p68_pool68Part0180
    gPool6p68_pool68Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0183 : BasePool := (.leaf ⟨((-553, 3104, 7640), (-6496,
    4553, -2320), (-5080, -6160, 2135)), 1, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0184 : BasePool := (.leaf ⟨((2593, 2176, 7540), (-6224,
    5407, 580), (-4780, -5860, 3335)), 1, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0185 : BasePool := (.node gPool6p68_pool68Part0183
    gPool6p68_pool68Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0186 : BasePool := (.node gPool6p68_pool68Part0182
    gPool6p68_pool68Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0187 : BasePool := (.node gPool6p68_pool68Part0179
    gPool6p68_pool68Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0188 : BasePool := (.node gPool6p68_pool68Part0172
    gPool6p68_pool68Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0189 : BasePool := (.node gPool6p68_pool68Part0157
    gPool6p68_pool68Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0190 : BasePool := (.leaf ⟨((-4039, 6452, -3220), (3020,
    4865, 5960), (6548,
    1736, -4735)), 1, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0191 : BasePool := (.leaf ⟨((1985, 3620, 7160), (-7972,
    1721, 1340), (-904, -7228,
    3905)), 1, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0192 : BasePool := (.node gPool6p68_pool68Part0190
    gPool6p68_pool68Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0193 : BasePool := (.leaf ⟨((-3871, 5828, 4400), (3740,
    -2695, 6860), (6272, 5204,
    -1375)), 1, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0194 : BasePool := (.leaf ⟨((7775, -2800, 140), (1568,
    4001,
    -7060), (2324, 6668, 4295)),
    1, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0195 : BasePool := (.node gPool6p68_pool68Part0193
    gPool6p68_pool68Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0196 : BasePool := (.node gPool6p68_pool68Part0192
    gPool6p68_pool68Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0197 : BasePool := (.leaf ⟨((4535, 5120, 4640), (-5888,
    -41,
    5800), (3616, -6488,
    3625)), 1, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0198 : BasePool := (.leaf ⟨((-6905, 4540, -140), (4508,
    6881, 800), (556, 592, -8225)), 1,
    4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0199 : BasePool := (.node gPool6p68_pool68Part0197
    gPool6p68_pool68Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0200 : BasePool := (.leaf ⟨((5215, 3316, 5488), (3860,
    4025,
    -6100), (-5120, 6412, 991)), 1,
    5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0201 : BasePool := (.leaf ⟨((265, 8200, 1000), (-7160,
    727,
    -4064), (-4120, -736, 7127)), 1, 5, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0202 : BasePool := (.node gPool6p68_pool68Part0200
    gPool6p68_pool68Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0203 : BasePool := (.node gPool6p68_pool68Part0199
    gPool6p68_pool68Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0204 : BasePool := (.node gPool6p68_pool68Part0196
    gPool6p68_pool68Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0205 : BasePool := (.leaf ⟨((-5345, 28, 6304), (1340,
    -8071,
    1172), (6160, 1780,
    5215)), 1, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0206 : BasePool := (.leaf ⟨((6815, -196, -4672), (4060,
    4345, 5740), (2320, -7028, 3679)),
    1, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0207 : BasePool := (.node gPool6p68_pool68Part0205
    gPool6p68_pool68Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0208 : BasePool := (.leaf ⟨((2135, -7984, -88), (-6160,
    -1705, 5240), (-5080, -1288,
    -6391)), 1, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0209 : BasePool := (.leaf ⟨((-6215, 3916, -3788), (5260,
    2815, -5720), (-1420, -6712,
    -4609)), 1, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0210 : BasePool := (.node gPool6p68_pool68Part0208
    gPool6p68_pool68Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0211 : BasePool := (.node gPool6p68_pool68Part0207
    gPool6p68_pool68Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0212 : BasePool := (.leaf ⟨((1375, -7988, -1616), (-6700,
    -2041, 4388),
    (-4640, 580, -6815)), 1, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0213 : BasePool := (.leaf ⟨((-1375, -7360, -3500),
    (-2576,
    -2975, 7268),
    (-7732, 2300, -1799)), 2, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0214 : BasePool := (.node gPool6p68_pool68Part0212
    gPool6p68_pool68Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0215 : BasePool := (.leaf ⟨((7615, -2360, 2180), (2104,
    -575,
    -7972), (2428, 7900, 71)), 2, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0216 : BasePool := (.leaf ⟨((5303, 6320, 496), (3760,
    -2615,
    -6880),
    (-5104, 4640, -4553)), 2, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0217 : BasePool := (.node gPool6p68_pool68Part0215
    gPool6p68_pool68Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0218 : BasePool := (.node gPool6p68_pool68Part0214
    gPool6p68_pool68Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0219 : BasePool := (.node gPool6p68_pool68Part0211
    gPool6p68_pool68Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0220 : BasePool := (.node gPool6p68_pool68Part0204
    gPool6p68_pool68Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0221 : BasePool := (.leaf ⟨((185, -8260,
    220), (-7364, -65, 3752), (-3748, -280, -7361)), 2, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0222 : BasePool := (.leaf ⟨((6583, -4640, 1856),
    (2080, 5335, 5960), (-4544, -4280, 5417)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0223 : BasePool := (.node gPool6p68_pool68Part0221
    gPool6p68_pool68Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0224 : BasePool := (.leaf ⟨((-41, 5800, 5888),
    (6488, -3625, 3616), (5120, 4640, -4535)), 2, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0225 : BasePool := (.leaf ⟨((-3671, 5200, -5272), (-272,
    -5975, -5704), (-7400, -2360, 2825)), 2, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0226 : BasePool := (.node gPool6p68_pool68Part0224
    gPool6p68_pool68Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0227 : BasePool := (.node gPool6p68_pool68Part0223
    gPool6p68_pool68Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0228 : BasePool := (.leaf ⟨((-7687, 2516,
    -1700), (-2516, -2687, 7400), (1700, 7400, 3265)), 2, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0229 : BasePool := (.leaf ⟨((1697, -6496,
    -4820), (-7504, -3103, 1540), (-3020, 4060, -6535)), 2, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0230 : BasePool := (.node gPool6p68_pool68Part0228
    gPool6p68_pool68Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0231 : BasePool := (.leaf ⟨((-4535,
    6880, -640), (1312, 1609, 8000), (6784, 4288, -1975)), 2, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0232 : BasePool := (.leaf ⟨((2681, 6092,
    4900), (7340, -3745, 640), (2692, 4144, -6625)), 2, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0233 : BasePool := (.node gPool6p68_pool68Part0231
    gPool6p68_pool68Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0234 : BasePool := (.node gPool6p68_pool68Part0230
    gPool6p68_pool68Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0235 : BasePool := (.node gPool6p68_pool68Part0227
    gPool6p68_pool68Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0236 : BasePool := (.leaf ⟨((-97, 8096, 1660), (5104,
    -1247,
    6380), (6500, 1100, -4985)), 2, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0237 : BasePool := (.leaf ⟨((-2495,
    -6440, -4540), (-7672, 3071, -140), (1796, 4172, -6905)), 2, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0238 : BasePool := (.node gPool6p68_pool68Part0236
    gPool6p68_pool68Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0239 : BasePool := (.leaf ⟨((4705, 5860, 3440), (-388,
    4409,
    -6980), (-6784, 3812, 2785)), 2, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0240 : BasePool := (.leaf ⟨((-841, -7312, 3760), (-2320,
    -3415, -7160), (7888, -1784, -1705)), 2, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0241 : BasePool := (.node gPool6p68_pool68Part0239
    gPool6p68_pool68Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0242 : BasePool := (.node gPool6p68_pool68Part0238
    gPool6p68_pool68Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0243 : BasePool := (.leaf ⟨((7511, -3448, -80), (-1160,
    -2345, -7840), (3248, 7136, -2615)), 2, 4, 14,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0244 : BasePool := (.leaf ⟨((-4729, -6628, 1420), (-3100,
    575, -7640), (6028, -4904, -2815)), 2, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0245 : BasePool := (.node gPool6p68_pool68Part0243
    gPool6p68_pool68Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0246 : BasePool := (.leaf ⟨((-673, -5536, 6100), (7664,
    1823, 2500), (-3020, 5860, 4985)), 2, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0247 : BasePool := (.leaf ⟨((-1015, -5080, -6440),
    (-7192,
    -2569, 3160), (-3944, 5992, -4105)), 2, 4, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0248 : BasePool := (.node gPool6p68_pool68Part0246
    gPool6p68_pool68Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0249 : BasePool := (.node gPool6p68_pool68Part0245
    gPool6p68_pool68Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0250 : BasePool := (.node gPool6p68_pool68Part0242
    gPool6p68_pool68Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0251 : BasePool := (.node gPool6p68_pool68Part0235
    gPool6p68_pool68Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0252 : BasePool := (.node gPool6p68_pool68Part0220
    gPool6p68_pool68Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0253 : BasePool := (.node gPool6p68_pool68Part0189
    gPool6p68_pool68Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0254 : BasePool := (.node gPool6p68_pool68Part0126
    gPool6p68_pool68Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0255 : BasePool := (.leaf ⟨((-575, 3100, 7640),
    (2852, -7111, 3100), (7736, 2852, -575)), 2, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0256 : BasePool := (.leaf ⟨((-7255, 3632, 1576), (-3760,
    -7351, -368), (1240, -1040, 8105)), 2, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0257 : BasePool := (.node gPool6p68_pool68Part0255
    gPool6p68_pool68Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0258 : BasePool := (.leaf ⟨((7265, -2428, -3104),
    (1180, -4871, 6572), (-3760, -6220, -3935)), 2, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0259 : BasePool := (.leaf ⟨((6905, -556, -4508), (140,
    8225, -800), (4540, 592, 6881)), 2, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0260 : BasePool := (.node gPool6p68_pool68Part0258
    gPool6p68_pool68Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0261 : BasePool := (.node gPool6p68_pool68Part0257
    gPool6p68_pool68Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0262 : BasePool := (.leaf ⟨((-7895, 1336, 2048),
    (2360, 5975, 5200), (-640, 5552, -6089)), 2, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0263 : BasePool := (.leaf ⟨((2135, -7504, 2728), (-7760,
    -2615, -1120), (1880, -2272, -7721)), 2, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0264 : BasePool := (.node gPool6p68_pool68Part0262
    gPool6p68_pool68Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0265 : BasePool := (.leaf ⟨((-7735, 2912, 16),
    (2720, 7241, -2912), (-1040, -2720, -7735)), 2, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0266 : BasePool := (.leaf ⟨((5057, 6520, 476), (6440,
    -4865, -1780), (-1124, 1460, -8057)), 3, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0267 : BasePool := (.node gPool6p68_pool68Part0265
    gPool6p68_pool68Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0268 : BasePool := (.node gPool6p68_pool68Part0264
    gPool6p68_pool68Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0269 : BasePool := (.node gPool6p68_pool68Part0261
    gPool6p68_pool68Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0270 : BasePool := (.leaf ⟨((505,
    4460, 6940), (-7316, 3455, -1688), (-3812, -6040, 4159)), 3, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0271 : BasePool := (.leaf ⟨((-4087, 6520,
    -3016), (7160, 3415, -2320), (-584, -3760, -7337)), 3, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0272 : BasePool := (.node gPool6p68_pool68Part0270
    gPool6p68_pool68Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0273 : BasePool := (.leaf ⟨((-1343,
    -7900, -2024), (-1700, -1735, 7900), (-7976, 1700, -1343)), 3, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0274 : BasePool := (.leaf ⟨((7609,
    500, -3188), (-212, 8225, 784), (3220, -640, 7585)), 3, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0275 : BasePool := (.node gPool6p68_pool68Part0273
    gPool6p68_pool68Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0276 : BasePool := (.node gPool6p68_pool68Part0272
    gPool6p68_pool68Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0277 : BasePool := (.leaf ⟨((4553, -4640, -5104), (160,
    6185, -5480), (6896, 2920, 3497)), 3, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0278 : BasePool := (.leaf ⟨((-7351, 3760, 368), (-3632,
    -7255, 1576), (1040, 1240, 8105)), 3, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0279 : BasePool := (.node gPool6p68_pool68Part0277
    gPool6p68_pool68Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0280 : BasePool := (.leaf ⟨((6905, -4460, 860), (4276,
    5855,
    -3968), (1532, 3760, 7199)), 3, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0281 : BasePool := (.leaf ⟨((-5345,
    -6160, -1340), (6304, -5215, -1172), (28, -1780, 8071)), 3, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0282 : BasePool := (.node gPool6p68_pool68Part0280
    gPool6p68_pool68Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0283 : BasePool := (.node gPool6p68_pool68Part0279
    gPool6p68_pool68Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0284 : BasePool := (.node gPool6p68_pool68Part0276
    gPool6p68_pool68Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0285 : BasePool := (.node gPool6p68_pool68Part0269
    gPool6p68_pool68Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0286 : BasePool := (.leaf ⟨((809, -8000, -1912), (-5312,
    -1975, 6016), (-6280, 640, -5335)), 3, 3,
    16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0287 : BasePool := (.leaf ⟨((-7511, 80, 3448), (-3248,
    2615,
    -7136), (-1160, -7840, -2345)), 3, 3, 17,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0288 : BasePool := (.node gPool6p68_pool68Part0286
    gPool6p68_pool68Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0289 : BasePool := (.leaf ⟨((-7879, 580, -2428), (-1828,
    -6815, 4304), (-1700, 4640, 6625)), 3, 3,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0290 : BasePool := (.leaf ⟨((2759, 7780, -412), (-7612,
    2785, 1616), (1660, -160, 8095)), 3, 3, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0291 : BasePool := (.node gPool6p68_pool68Part0289
    gPool6p68_pool68Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0292 : BasePool := (.node gPool6p68_pool68Part0288
    gPool6p68_pool68Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0293 : BasePool := (.leaf ⟨((7169, -2792, 3020), (200,
    -5825, -5860), (4108, 5156, -4985)),
    3, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0294 : BasePool := (.leaf ⟨((-3905, 5240, -5060), (-5368,
    -5951, -2020), (-4924, 2332, 6215)), 3,
    4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0295 : BasePool := (.node gPool6p68_pool68Part0293
    gPool6p68_pool68Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0296 : BasePool := (.leaf ⟨((2297, 7804, 1460), (-4196,
    -97,
    7120), (6740, -2720, 3935)), 3,
    4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0297 : BasePool := (.leaf ⟨((185, -8060, 1820), (8060,
    577,
    1736), (-1820, 1736, 7873)), 3, 5, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0298 : BasePool := (.node gPool6p68_pool68Part0296
    gPool6p68_pool68Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0299 : BasePool := (.node gPool6p68_pool68Part0295
    gPool6p68_pool68Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0300 : BasePool := (.node gPool6p68_pool68Part0292
    gPool6p68_pool68Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0301 : BasePool := (.leaf ⟨((-2135, 6440, 4720), (-1880,
    4343, -6776), (-7760,
    -2824, 343)), 3, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0302 : BasePool := (.leaf ⟨((-6625, 2428, 4304), (1700,
    7879, -1828), (-4640, -580,
    -6815)), 3, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0303 : BasePool := (.node gPool6p68_pool68Part0301
    gPool6p68_pool68Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0304 : BasePool := (.leaf ⟨((1865, 7888, 1616), (7120,
    -841,
    -4112), (-3760, 2320,
    -6985)), 3, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0305 : BasePool := (.leaf ⟨((-6215, 4292, -3356), (5380,
    4031, -4808), (-860, -5800,
    -5825)), 3, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0306 : BasePool := (.node gPool6p68_pool68Part0304
    gPool6p68_pool68Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0307 : BasePool := (.node gPool6p68_pool68Part0303
    gPool6p68_pool68Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0308 : BasePool := (.leaf ⟨((385, 4280, 7060), (1960,
    -6913,
    4084), (8020,
    1484, -1337)), 3, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0309 : BasePool := (.leaf ⟨((1985, 3100, 7400), (3620,
    6457,
    -3676), (-7160, 4124,
    193)), 3, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0310 : BasePool := (.node gPool6p68_pool68Part0308
    gPool6p68_pool68Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0311 : BasePool := (.leaf ⟨((4025, -2564, -6748), (3140,
    -6335, 4280), (-6500,
    -4648, -2111)), 3, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0312 : BasePool := (.leaf ⟨((7415, 280, -3640), (-1960,
    -6647, -4504), (-3080,
    4904, -5897)), 3, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0313 : BasePool := (.node gPool6p68_pool68Part0311
    gPool6p68_pool68Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0314 : BasePool := (.node gPool6p68_pool68Part0310
    gPool6p68_pool68Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0315 : BasePool := (.node gPool6p68_pool68Part0307
    gPool6p68_pool68Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0316 : BasePool := (.node gPool6p68_pool68Part0300
    gPool6p68_pool68Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0317 : BasePool := (.node gPool6p68_pool68Part0285
    gPool6p68_pool68Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0318 : BasePool := (.leaf ⟨((-6815, 4640,
    580), (-2960, -3487, -6884), (-3620, -5884, 4537)), 3, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0319 : BasePool := (.leaf ⟨((-2815, -4904,
    -6028), (7640, -575, -3100), (1420, -6628, 4729)), 3, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0320 : BasePool := (.node gPool6p68_pool68Part0318
    gPool6p68_pool68Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0321 : BasePool := (.leaf ⟨((-3455,
    -4372, -6104), (-3860, -4729, 5572), (-6440, 5180, -65)), 3, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0322 : BasePool := (.leaf ⟨((5335,
    -6280, 640), (5240, 4873, 4136), (-3520, -2264, 7127)), 3, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0323 : BasePool := (.node gPool6p68_pool68Part0321
    gPool6p68_pool68Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0324 : BasePool := (.node gPool6p68_pool68Part0320
    gPool6p68_pool68Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0325 : BasePool := (.leaf ⟨((-4105, 5992, 3944), (3160,
    -2569, 7192), (6440, 5080, -1015)), 3, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0326 : BasePool := (.leaf ⟨((-2785, -7664, -1348), (1760,
    -2015, 7820), (-7580, 2348, 2311)), 3, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0327 : BasePool := (.node gPool6p68_pool68Part0325
    gPool6p68_pool68Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0328 : BasePool := (.leaf ⟨((-2135, -6160, -5080), (7984,
    -1705, -1288), (-88, -5240, 6391)), 4, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0329 : BasePool := (.leaf ⟨((4553, -4640, 5104), (-6880,
    -2615, 3760), (-496, -6320, -5303)), 4, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0330 : BasePool := (.node gPool6p68_pool68Part0328
    gPool6p68_pool68Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0331 : BasePool := (.node gPool6p68_pool68Part0327
    gPool6p68_pool68Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0332 : BasePool := (.node gPool6p68_pool68Part0324
    gPool6p68_pool68Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0333 : BasePool := (.leaf ⟨((377, 5260, 6364), (-7540,
    2815,
    -1880), (-3364, -5720, 4927)),
    4, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0334 : BasePool := (.leaf ⟨((377, 7540, 3364), (6100,
    2015,
    -5200), (-5564, 2720, -5473)), 4, 3, 2,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0335 : BasePool := (.node gPool6p68_pool68Part0333
    gPool6p68_pool68Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0336 : BasePool := (.leaf ⟨((7105, -4060, 1160), (676,
    3335,
    7532), (-4168, -6380, 3199)), 4, 3, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0337 : BasePool := (.leaf ⟨((3583, 7400, -844), (-5480,
    1985, -5860), (-5044, 3100, 5767)), 4, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0338 : BasePool := (.node gPool6p68_pool68Part0336
    gPool6p68_pool68Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0339 : BasePool := (.node gPool6p68_pool68Part0335
    gPool6p68_pool68Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0340 : BasePool := (.leaf ⟨((-4183, -6440, -3056), (5800,
    -1015, -5800), (4144, -5080, 5033)), 4,
    3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0341 : BasePool := (.leaf ⟨((-1375, 7360, -3500), (2576,
    -2975, -7268), (-7732, -2300, -1799)), 4, 3,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0342 : BasePool := (.node gPool6p68_pool68Part0340
    gPool6p68_pool68Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0343 : BasePool := (.leaf ⟨((-6751, -20, 4768), (-2932,
    6535, -4124), (-3760, -5060, -5345)), 4,
    3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0344 : BasePool := (.leaf ⟨((-3041, -7360, -2212),
    (-5488,
    3745, -4916), (5380, -340, -6265)), 4, 3,
    13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0345 : BasePool := (.node gPool6p68_pool68Part0343
    gPool6p68_pool68Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0346 : BasePool := (.node gPool6p68_pool68Part0342
    gPool6p68_pool68Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0347 : BasePool := (.node gPool6p68_pool68Part0339
    gPool6p68_pool68Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0348 : BasePool := (.node gPool6p68_pool68Part0332
    gPool6p68_pool68Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0349 : BasePool := (.leaf ⟨((41, 5800, -5888), (6488,
    3625,
    3616),
    (5120, -4640, -4535)), 4, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0350 : BasePool := (.leaf ⟨((-3265, -7580, -440), (-1700,
    263, 8084),
    (-7400, 3284, -1663)), 4, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0351 : BasePool := (.node gPool6p68_pool68Part0349
    gPool6p68_pool68Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0352 : BasePool := (.leaf ⟨((1495, 8096, 728), (-4960,
    1495,
    -6440),
    (-6440, 728, 5129)), 4, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0353 : BasePool := (.leaf ⟨((7225, -3748, 1436), (-2500,
    -1889, 7648), (-3140,
    -7120, -2785)), 4, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0354 : BasePool := (.node gPool6p68_pool68Part0352
    gPool6p68_pool68Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0355 : BasePool := (.node gPool6p68_pool68Part0351
    gPool6p68_pool68Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0356 : BasePool := (.leaf ⟨((-6625, 4732, -1424), (4900,
    6599,
    -868), (640, -1540, -8095)), 4, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0357 : BasePool := (.leaf ⟨((-1015, -8120, -1160), (200,
    -1193,
    8176), (-8200, 976, 343)), 4, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0358 : BasePool := (.node gPool6p68_pool68Part0356
    gPool6p68_pool68Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0359 : BasePool := (.leaf ⟨((6985, -4336, 848), (2960,
    3415,
    -6920), (3280, 6152, 4439)), 4, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0360 : BasePool := (.leaf ⟨((3625, 7424, -232), (640,
    -55,
    8240),
    (7400, -3632, -599)), 4, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0361 : BasePool := (.node gPool6p68_pool68Part0359
    gPool6p68_pool68Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0362 : BasePool := (.node gPool6p68_pool68Part0358
    gPool6p68_pool68Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0363 : BasePool := (.node gPool6p68_pool68Part0355
    gPool6p68_pool68Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0364 : BasePool := (.leaf ⟨((575, 6628, -4904),
    (3100, -4729, -6028), (-7640, -1420, -2815)), 4, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0365 : BasePool := (.leaf ⟨((-915, 630, -8190),
    (-630, 8211, 702), (8190, 702, -861)), 0, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0366 : BasePool := (.node gPool6p68_pool68Part0364
    gPool6p68_pool68Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0367 : BasePool := (.leaf ⟨((385, 8020, 1960),
    (-7060, 1337, -4084), (-4280, -1484, 6913)), 1, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0368 : BasePool := (.leaf ⟨((1975, 6784, 4288),
    (-640, 4535, -6880), (-8000, 1312, 1609)), 1, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0369 : BasePool := (.node gPool6p68_pool68Part0367
    gPool6p68_pool68Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0370 : BasePool := (.node gPool6p68_pool68Part0366
    gPool6p68_pool68Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0371 : BasePool := (.leaf ⟨((4735,
    -6548, -1736), (3220, 4039, -6452), (5960, 3020, 4865)), 1, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0372 : BasePool := (.leaf ⟨((2465, 7216,
    3188), (4640, 1375, -6700), (-6380, 3788, -3641)), 3, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0373 : BasePool := (.node gPool6p68_pool68Part0371
    gPool6p68_pool68Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0374 : BasePool := (.leaf ⟨((-3335,
    1820, -7340), (-4060, 6337, 3416), (6380, 4984, -1663)), 3, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0375 : BasePool := (.leaf ⟨((-2695, 7732,
    -1124), (-7660, -2849, -1232), (-1540, 640, 8095)), 4, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0376 : BasePool := (.node gPool6p68_pool68Part0374
    gPool6p68_pool68Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0377 : BasePool := (.node gPool6p68_pool68Part0373
    gPool6p68_pool68Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0378 : BasePool := (.node gPool6p68_pool68Part0370
    gPool6p68_pool68Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0379 : BasePool := (.node gPool6p68_pool68Part0363
    gPool6p68_pool68Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0380 : BasePool := (.node gPool6p68_pool68Part0348
    gPool6p68_pool68Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0381 : BasePool := (.node gPool6p68_pool68Part0317
    gPool6p68_pool68Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0382 : BasePool := (.leaf ⟨((2135, 88, 7984), (5080,
    -6391,
    -1288), (6160, 5240, -1705)), 4,
    5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0383 : BasePool := (.leaf ⟨((8135, -932, -1124), (-1180,
    -449, -8168), (860, 8200, -575)), 4, 6, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0384 : BasePool := (.node gPool6p68_pool68Part0382
    gPool6p68_pool68Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0385 : BasePool := (.leaf ⟨((7225, 1436, -3748), (-3140,
    -2785, -7120), (-2500, 7648, -1889)), 4, 6,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0386 : BasePool := (.leaf ⟨((-5335, -4640, -4280),
    (-2080,
    6583, -4544), (5960, -1856, -5417)), 4, 6, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0387 : BasePool := (.node gPool6p68_pool68Part0385
    gPool6p68_pool68Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0388 : BasePool := (.node gPool6p68_pool68Part0384
    gPool6p68_pool68Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0389 : BasePool := (.leaf ⟨((5545, 5456, 2792), (-3760,
    55,
    7360), (4840, -6208, 2519)), 4,
    6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0390 : BasePool := (.leaf ⟨((1735, 5300, -6100), (-3380,
    6143, 4376), (7340, 1576, 3457)), 4, 6, 9,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0391 : BasePool := (.node gPool6p68_pool68Part0389
    gPool6p68_pool68Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0392 : BasePool := (.leaf ⟨((-6265, -4100, -3500),
    (-1180,
    -4193, 7024), (-5260, 5824, 2593)), 4, 6,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0393 : BasePool := (.leaf ⟨((1505, 8068, -976), (-2140,
    1351, 7868), (7840, -1180, 2335)), 3, 5, 9,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0394 : BasePool := (.node gPool6p68_pool68Part0392
    gPool6p68_pool68Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0395 : BasePool := (.node gPool6p68_pool68Part0391
    gPool6p68_pool68Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0396 : BasePool := (.node gPool6p68_pool68Part0388
    gPool6p68_pool68Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0397 : BasePool := (.leaf ⟨((-3625, -7424, 232), (-4640,
    2465, 6380), (-5800, 2668,
    -5249)), 4, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0398 : BasePool := (.leaf ⟨((7337, -3016, -2320), (-3016,
    -1537, -7540), (2320, 7540,
    -2465)), 1, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0399 : BasePool := (.node gPool6p68_pool68Part0397
    gPool6p68_pool68Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0400 : BasePool := (.leaf ⟨((-5545, -6040, -1040), (4840,
    -3455, -5740), (3760,
    -4460, 5855)), 2, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0401 : BasePool := (.leaf ⟨((6815, -4640, 580), (-1120,
    -2615, -7760), (4540, 6320,
    -2785)), 4, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0402 : BasePool := (.node gPool6p68_pool68Part0400
    gPool6p68_pool68Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0403 : BasePool := (.node gPool6p68_pool68Part0399
    gPool6p68_pool68Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0404 : BasePool := (.leaf ⟨((1245, 5310, 6210), (-1422,
    -6045, 5454),
    (8046, -1890, 3)), 0, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0405 : BasePool := (.leaf ⟨((-7895, 160, 2440), (-1504,
    6185, -5272), (-1928,
    -5480, -5879)), 1, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0406 : BasePool := (.node gPool6p68_pool68Part0404
    gPool6p68_pool68Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0407 : BasePool := (.leaf ⟨((6497, -2596, 4400), (-4796,
    -647, 6700),
    (-1760, -7820, -2015)), 1, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0408 : BasePool := (.leaf ⟨((-4511, -4400, 5348), (-6752,
    1375, -4564),
    (1540, -6860, -4345)), 2, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0409 : BasePool := (.node gPool6p68_pool68Part0407
    gPool6p68_pool68Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0410 : BasePool := (.node gPool6p68_pool68Part0406
    gPool6p68_pool68Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0411 : BasePool := (.node gPool6p68_pool68Part0403
    gPool6p68_pool68Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0412 : BasePool := (.node gPool6p68_pool68Part0396
    gPool6p68_pool68Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0413 : BasePool := (.leaf ⟨((4417, -5960,
    3644), (6680, 4865, -140), (-2044, 3020, 7417)), 2, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0414 : BasePool := (.leaf ⟨((-4183, -3760, -6056),
    (-7120, 1865, 3760), (-344, 7120, -4183)), 2, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0415 : BasePool := (.node gPool6p68_pool68Part0413
    gPool6p68_pool68Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0416 : BasePool := (.leaf ⟨((4865, -6520,
    -1460), (3512, 959, 7420), (-5684, -4988, 3335)), 2, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0417 : BasePool := (.leaf ⟨((5951, 5732, -200),
    (-3940, 4295, 5860), (4168, -4124, 5825)), 2, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0418 : BasePool := (.node gPool6p68_pool68Part0416
    gPool6p68_pool68Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0419 : BasePool := (.node gPool6p68_pool68Part0415
    gPool6p68_pool68Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0420 : BasePool := (.leaf ⟨((97, 7804,
    2720), (4196, 2297, -6740), (-7120, 1460, -3935)), 2, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0421 : BasePool := (.leaf ⟨((8135, 932, -1124),
    (1180, -449, 8168), (860, -8200, -575)), 2, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0422 : BasePool := (.node gPool6p68_pool68Part0420
    gPool6p68_pool68Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0423 : BasePool := (.leaf ⟨((7415, -3640, 280),
    (-3080, -5897, 4904), (-1960, -4504, -6647)), 2, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0424 : BasePool := (.leaf ⟨((-265, 5960, -5720),
    (-8200, 503, 904), (1000, 5704, 5897)), 2, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0425 : BasePool := (.node gPool6p68_pool68Part0423
    gPool6p68_pool68Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0426 : BasePool := (.node gPool6p68_pool68Part0422
    gPool6p68_pool68Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0427 : BasePool := (.node gPool6p68_pool68Part0419
    gPool6p68_pool68Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0428 : BasePool := (.leaf ⟨((1721,
    -1340, -7972), (-7228, -3905, -904), (-3620, 7160, -1985)), 3, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0429 : BasePool := (.leaf ⟨((-4151,
    4400, 5632), (-1232, 5975, -5576), (-7040, -3640, -2345)), 3, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0430 : BasePool := (.node gPool6p68_pool68Part0428
    gPool6p68_pool68Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0431 : BasePool := (.leaf ⟨((-1799, -7780, -2132), (-868,
    -1985, 7976), (-8020, 1960, -385)), 3, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0432 : BasePool := (.leaf ⟨((4025, -3140, 6500), (-2564,
    6335, 4648), (-6748, -4280, 2111)), 3, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0433 : BasePool := (.node gPool6p68_pool68Part0431
    gPool6p68_pool68Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0434 : BasePool := (.node gPool6p68_pool68Part0430
    gPool6p68_pool68Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0435 : BasePool := (.leaf ⟨((4183, -5800, 4144), (6440,
    1015, -5080), (3056, 5800, 5033)), 3, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0436 : BasePool := (.leaf ⟨((6017, -5240, 2156), (3080,
    385,
    -7660), (4756, 6380, 2233)), 3, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0437 : BasePool := (.node gPool6p68_pool68Part0435
    gPool6p68_pool68Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0438 : BasePool := (.leaf ⟨((-1505, 7040, 4060), (-6416,
    1505, -4988), (-4988, -4060, 5191)), 3, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0439 : BasePool := (.leaf ⟨((1375, -8140, 400), (596,
    505,
    8228), (-8128, -1340, 671)), 3, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0440 : BasePool := (.node gPool6p68_pool68Part0438
    gPool6p68_pool68Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0441 : BasePool := (.node gPool6p68_pool68Part0437
    gPool6p68_pool68Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0442 : BasePool := (.node gPool6p68_pool68Part0434
    gPool6p68_pool68Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0443 : BasePool := (.node gPool6p68_pool68Part0427
    gPool6p68_pool68Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0444 : BasePool := (.node gPool6p68_pool68Part0412
    gPool6p68_pool68Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0445 : BasePool := (.leaf ⟨((3199, 6380, 4168), (-7532,
    3335, 676), (-1160, -4060,
    7105)), 3, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0446 : BasePool := (.leaf ⟨((-5057, 6440, -1124), (-6520,
    -4865, 1460), (476, 1780, 8057)),
    3, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0447 : BasePool := (.node gPool6p68_pool68Part0445
    gPool6p68_pool68Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0448 : BasePool := (.leaf ⟨((7865, 1540, -2020), (-2044,
    -65, -8008), (-1508, 8120, 319)),
    3, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0449 : BasePool := (.leaf ⟨((-8135, 1340, 580), (1156,
    3905,
    7192), (892, 7160, -4031)), 3, 3, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0450 : BasePool := (.node gPool6p68_pool68Part0448
    gPool6p68_pool68Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0451 : BasePool := (.node gPool6p68_pool68Part0447
    gPool6p68_pool68Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0452 : BasePool := (.leaf ⟨((-4703, 3200, -5996), (-80,
    7265, 3940), (6796, 2300, -4103)), 3,
    3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0453 : BasePool := (.leaf ⟨((1537, 5960, -5516), (5800,
    -4735, -3500), (-5684, -3220, -5063)), 3, 3,
    9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0454 : BasePool := (.node gPool6p68_pool68Part0452
    gPool6p68_pool68Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0455 : BasePool := (.leaf ⟨((4511, 1540, 6752), (5348,
    4345,
    -4564), (-4400, 6860, 1375)), 3, 3,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0456 : BasePool := (.leaf ⟨((-3455, -2260, -7160),
    (-7468,
    1849, 3020), (776, 7732, -2815)), 3, 4, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0457 : BasePool := (.node gPool6p68_pool68Part0455
    gPool6p68_pool68Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0458 : BasePool := (.node gPool6p68_pool68Part0454
    gPool6p68_pool68Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0459 : BasePool := (.node gPool6p68_pool68Part0451
    gPool6p68_pool68Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0460 : BasePool := (.leaf ⟨((5897, 5704, -1000), (-904,
    -503, -8200), (-5720, 5960,
    265)), 3, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0461 : BasePool := (.leaf ⟨((-6713, -3316, -3500), (-116,
    -5887, 5800), (-4820, 4760,
    4735)), 3, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0462 : BasePool := (.node gPool6p68_pool68Part0460
    gPool6p68_pool68Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0463 : BasePool := (.leaf ⟨((727, 4064, -7160), (-736,
    -7127, -4120), (-8200,
    1000, -265)), 3, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0464 : BasePool := (.leaf ⟨((-5575, 6100, 140), (-5708,
    -5281, 2800), (2156, 1792,
    7775)), 3, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0465 : BasePool := (.node gPool6p68_pool68Part0463
    gPool6p68_pool68Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0466 : BasePool := (.node gPool6p68_pool68Part0462
    gPool6p68_pool68Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0467 : BasePool := (.leaf ⟨((-4127, -7120, 764), (3520,
    -2785, -6940),
    (6236, -3140, 4423)), 4, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0468 : BasePool := (.leaf ⟨((-2057, -4840, -6376), (-680,
    6665, -4840),
    (7976, -680, -2057)), 4, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0469 : BasePool := (.node gPool6p68_pool68Part0467
    gPool6p68_pool68Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0470 : BasePool := (.leaf ⟨((5249, -6380, 232), (5932,
    4985,
    2876),
    (-2360, -1660, 7745)), 4, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0471 : BasePool := (.leaf ⟨((-7393, 3520, -1124), (2320,
    2465, -7540),
    (-2876, -7060, -3193)), 4, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0472 : BasePool := (.node gPool6p68_pool68Part0470
    gPool6p68_pool68Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0473 : BasePool := (.node gPool6p68_pool68Part0469
    gPool6p68_pool68Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0474 : BasePool := (.node gPool6p68_pool68Part0466
    gPool6p68_pool68Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0475 : BasePool := (.node gPool6p68_pool68Part0459
    gPool6p68_pool68Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0476 : BasePool := (.leaf ⟨((3913, 3440,
    6416), (-7280, 1865, 3440), (-16, -7280, 3913)), 4, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0477 : BasePool := (.leaf ⟨((-2233, 6380, -4756),
    (-4060, 3335, 6380), (6844, 4060, 2233)), 1, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0478 : BasePool := (.node gPool6p68_pool68Part0476
    gPool6p68_pool68Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0479 : BasePool := (.leaf ⟨((-5951, -5240, 2332),
    (-5368, 3905, -4924), (2020, -5060, -6215)), 1, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0480 : BasePool := (.leaf ⟨((-1415, 5060, 6380),
    (-7876, -2495, 232), (2068, -6040, 5249)), 4, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0481 : BasePool := (.node gPool6p68_pool68Part0479
    gPool6p68_pool68Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0482 : BasePool := (.node gPool6p68_pool68Part0478
    gPool6p68_pool68Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0483 : BasePool := (.leaf ⟨((4577, 3760,
    -5764), (-6880, 2335, -3940), (-164, 6980, 4423)), 3, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0484 : BasePool := (.leaf ⟨((-7777, 2320, 1564),
    (1120, 6815, -4540), (-2564, -4060, -6727)), 4, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0485 : BasePool := (.node gPool6p68_pool68Part0483
    gPool6p68_pool68Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0486 : BasePool := (.leaf ⟨((4865, -5960,
    3020), (1736, 4735, 6548), (-6452, -3220, 4039)), 3, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0487 : BasePool := (.leaf ⟨((-1985, 7400, 3100),
    (7160, 193, 4124), (3620, 3676, -6457)), 3, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0488 : BasePool := (.node gPool6p68_pool68Part0486
    gPool6p68_pool68Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0489 : BasePool := (.node gPool6p68_pool68Part0485
    gPool6p68_pool68Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0490 : BasePool := (.node gPool6p68_pool68Part0482
    gPool6p68_pool68Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0491 : BasePool := (.leaf ⟨((2925,
    -5454, 5478), (4350, 6003, 3654), (-6390, 1590, 4995)), 0, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0492 : BasePool := (.leaf ⟨((-7745, -2440,
    1540), (-2744, 4865, -6092), (892, -6220, -5369)), 3, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0493 : BasePool := (.node gPool6p68_pool68Part0491
    gPool6p68_pool68Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0494 : BasePool := (.leaf ⟨((1015,
    5800, 5800), (8200, -575, -860), (-200, 5860, -5825)), 1, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0495 : BasePool := (.leaf ⟨((-1081, 2780,
    -7708), (4292, 6815, 1856), (6980, -3760, -2335)), 1, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0496 : BasePool := (.node gPool6p68_pool68Part0494
    gPool6p68_pool68Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0497 : BasePool := (.node gPool6p68_pool68Part0493
    gPool6p68_pool68Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0498 : BasePool := (.leaf ⟨((-1705, 5240, -6160), (7304,
    -1705, -3472), (-3472, -6160, -4279)), 1, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0499 : BasePool := (.leaf ⟨((-1015, 1160, 8120), (-200,
    -8183, 1144), (8200, -56, 1033)), 1, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0500 : BasePool := (.node gPool6p68_pool68Part0498
    gPool6p68_pool68Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0501 : BasePool := (.leaf ⟨((-4423, 500, 6964), (6700,
    -2015, 4400), (1964, 8000, 673)), 2, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0502 : BasePool := (.leaf ⟨((-545,
    -3760, -7340), (-5216, 5855, -2612), (6388, 4460, -2759)), 3, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0503 : BasePool := (.node gPool6p68_pool68Part0501
    gPool6p68_pool68Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0504 : BasePool := (.node gPool6p68_pool68Part0500
    gPool6p68_pool68Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0505 : BasePool := (.node gPool6p68_pool68Part0497
    gPool6p68_pool68Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0506 : BasePool := (.node gPool6p68_pool68Part0490
    gPool6p68_pool68Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0507 : BasePool := (.node gPool6p68_pool68Part0475
    gPool6p68_pool68Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0508 : BasePool := (.node gPool6p68_pool68Part0444
    gPool6p68_pool68Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0509 : BasePool := (.node gPool6p68_pool68Part0381
    gPool6p68_pool68Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p68_pool68Part0510 : BasePool := (.node gPool6p68_pool68Part0254
    gPool6p68_pool68Part0509)

/-- Generated certificate root. -/
noncomputable def pool68 : BasePool := gPool6p68_pool68Part0510

theorem pool68_ok : poolValid 19 29 dirs19 dirs29 pool68 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
