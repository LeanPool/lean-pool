/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p85 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool85` for the quad geo pool6p85 case. -/
noncomputable abbrev gPool6p85_pool85_part_0000 : BasePool := (.leaf ⟨((4105, 1336, -7048), (-7160,
    265, -4120), (-440, 8152, 1289)), 2, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0001 : BasePool := (.leaf ⟨((3415, -2320, 7160), (-2960,
    6815,
    3620), (-6920, -4060, 1985)), 4, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0002 : BasePool := (.node gPool6p85_pool85_part_0000
    gPool6p85_pool85_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0003 : BasePool := (.leaf ⟨((199, 6532, -5060), (5060,
    3905,
    5240), (6532, -3224, -3905)), 1, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0004 : BasePool := (.leaf ⟨((-6815, 4060, 2320), (4676,
    5945, 3332),
    (-32, 4060, -7199)), 1, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0005 : BasePool := (.node gPool6p85_pool85_part_0003
    gPool6p85_pool85_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0006 : BasePool := (.node gPool6p85_pool85_part_0002
    gPool6p85_pool85_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0007 : BasePool := (.leaf ⟨((-3655, -4540, -5860), (7004,
    -4255, -1072), (-2428, -5440, 5729)), 1, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0008 : BasePool := (.leaf ⟨((-5887, -5800, 116), (4760,
    -4735, 4820), (-3316, 3500, 6713)), 1, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0009 : BasePool := (.node gPool6p85_pool85_part_0007
    gPool6p85_pool85_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0010 : BasePool := (.leaf ⟨((-1271, 1240, -8072),
    (-3928, -7255, -496), (-7160, 3760, 1705)), 1, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0011 : BasePool := (.leaf ⟨((5047, 6304, -1760),
    (-6496, 4553, -2320), (-800, 2800, 7735)), 1, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0012 : BasePool := (.node gPool6p85_pool85_part_0010
    gPool6p85_pool85_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0013 : BasePool := (.node gPool6p85_pool85_part_0009
    gPool6p85_pool85_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0014 : BasePool := (.node gPool6p85_pool85_part_0006
    gPool6p85_pool85_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0015 : BasePool := (.leaf ⟨((-1375, -400, -8140), (2848,
    7711, -860), (7636, -2948, -1145)), 1, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0016 : BasePool := (.leaf ⟨((4865, -4084, 5288), (4340,
    6905, 1340), (-5080, 1988, 6209)), 1, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0017 : BasePool := (.node gPool6p85_pool85_part_0015
    gPool6p85_pool85_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0018 : BasePool := (.leaf ⟨((-1145, -4196, -7028), (6940,
    3265, -3080), (4340, -6328, 3071)), 1, 5, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0019 : BasePool := (.leaf ⟨((1735, -1700, 7900), (-580,
    8033, 1856), (-8060, -944, 1567)), 1, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0020 : BasePool := (.node gPool6p85_pool85_part_0018
    gPool6p85_pool85_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0021 : BasePool := (.node gPool6p85_pool85_part_0017
    gPool6p85_pool85_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0022 : BasePool := (.leaf ⟨((-7111, 2852, 3100), (3100,
    -575, 7640), (2852, 7736, -575)), 2, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0023 : BasePool := (.leaf ⟨((5249, -2068, 6040), (-6380,
    -1415, 5060), (-232, -7876, -2495)), 2, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0024 : BasePool := (.node gPool6p85_pool85_part_0022
    gPool6p85_pool85_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0025 : BasePool := (.leaf ⟨((4225, 6100, -3640), (2132,
    2951, 7420), (6776, -4732, -65)), 2, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0026 : BasePool := (.leaf ⟨((1439, -6880, 4348), (5648,
    -2335, -5564), (5860, 3940, 4295)), 2, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0027 : BasePool := (.node gPool6p85_pool85_part_0025
    gPool6p85_pool85_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0028 : BasePool := (.node gPool6p85_pool85_part_0024
    gPool6p85_pool85_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0029 : BasePool := (.node gPool6p85_pool85_part_0021
    gPool6p85_pool85_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0030 : BasePool := (.node gPool6p85_pool85_part_0014
    gPool6p85_pool85_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0031 : BasePool := (.leaf ⟨((-2689, -4652, 6280), (4820,
    -6215, -2540), (6152, 2836,
    4735)), 4, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0032 : BasePool := (.leaf ⟨((-7489, 580, 3448), (-2948,
    3335, -6964), (-1880, -7540,
    -2815)), 4, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0033 : BasePool := (.node gPool6p85_pool85_part_0031
    gPool6p85_pool85_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0034 : BasePool := (.leaf ⟨((-841, 3760, 7312), (7888,
    -1705, 1784), (2320, 7160,
    -3415)), 4, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0035 : BasePool := (.leaf ⟨((5129, -1400, 6328), (-6328,
    -2825, 4504), (1400, -7640,
    -2825)), 4, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0036 : BasePool := (.node gPool6p85_pool85_part_0034
    gPool6p85_pool85_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0037 : BasePool := (.node gPool6p85_pool85_part_0033
    gPool6p85_pool85_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0038 : BasePool := (.leaf ⟨((7967, -1744, -1340), (-1856,
    -8033, -580),
    (-1180, 860, -8135)), 2, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0039 : BasePool := (.leaf ⟨((809, -8120, 1312), (-2488,
    1015, 7816), (-7840,
    -1160, -2345)), 4, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0040 : BasePool := (.node gPool6p85_pool85_part_0038
    gPool6p85_pool85_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0041 : BasePool := (.leaf ⟨((-5695, 2524, -5432), (5660,
    -185, -6020),
    (-1960, -7868, -1601)), 4, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0042 : BasePool := (.leaf ⟨((1485, -4806, -6558), (-8070,
    -1683, -594),
    (-990, 6510, -4995)), 0, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0043 : BasePool := (.node gPool6p85_pool85_part_0041
    gPool6p85_pool85_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0044 : BasePool := (.node gPool6p85_pool85_part_0040
    gPool6p85_pool85_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0045 : BasePool := (.node gPool6p85_pool85_part_0037
    gPool6p85_pool85_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0046 : BasePool := (.leaf ⟨((185, -1420, -8140),
    (-5132, -6401, 1000), (-6476, 5032, -1025)), 1, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0047 : BasePool := (.leaf ⟨((3913, -6416, 3440), (-16,
    -3913, -7280), (7280, 3440, -1865)), 2, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0048 : BasePool := (.node gPool6p85_pool85_part_0046
    gPool6p85_pool85_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0049 : BasePool := (.leaf ⟨((1537, -8120, 116), (8120,
    1535, -140), (116, 140, 8263)), 2, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0050 : BasePool := (.leaf ⟨((991, -7412, 3520), (2260,
    3655,
    7060),
    (-7888, 116, 2465)), 1, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0051 : BasePool := (.node gPool6p85_pool85_part_0049
    gPool6p85_pool85_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0052 : BasePool := (.node gPool6p85_pool85_part_0048
    gPool6p85_pool85_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0053 : BasePool := (.leaf ⟨((-841, -3760, -7312), (-7888,
    -1705, 1784), (-2320, 7160, -3415)), 1, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0054 : BasePool := (.leaf ⟨((1247, -8140, 704), (-6380,
    -1415, -5060), (5104, 220, -6497)), 1, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0055 : BasePool := (.node gPool6p85_pool85_part_0053
    gPool6p85_pool85_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0056 : BasePool := (.leaf ⟨((-4423, 164, 6980),
    (-5764, 4577, -3760), (-3940, -6880, -2335)), 1, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0057 : BasePool := (.leaf ⟨((7585, 784, -3188),
    (-640, 8225, 500), (3220, -212, 7609)), 1, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0058 : BasePool := (.node gPool6p85_pool85_part_0056
    gPool6p85_pool85_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0059 : BasePool := (.node gPool6p85_pool85_part_0055
    gPool6p85_pool85_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0060 : BasePool := (.node gPool6p85_pool85_part_0052
    gPool6p85_pool85_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0061 : BasePool := (.node gPool6p85_pool85_part_0045
    gPool6p85_pool85_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0062 : BasePool := (.node gPool6p85_pool85_part_0030
    gPool6p85_pool85_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0063 : BasePool := (.leaf ⟨((-3335, 580, 7540), (5060,
    -5953, 2696), (5620, 5704, 2047)), 1, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0064 : BasePool := (.leaf ⟨((-7585, 1856, 2708), (-2960,
    -6815, -3620), (1420, -4292, 6919)), 1, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0065 : BasePool := (.node gPool6p85_pool85_part_0063
    gPool6p85_pool85_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0066 : BasePool := (.leaf ⟨((6457, 1540, -4924), (2180,
    6335, 4840), (4676, -5080, 4543)), 2, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0067 : BasePool := (.leaf ⟨((-1351, -1180, 8068), (7868,
    -2335, 976), (2140, 7840, 1505)), 2, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0068 : BasePool := (.node gPool6p85_pool85_part_0066
    gPool6p85_pool85_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0069 : BasePool := (.node gPool6p85_pool85_part_0065
    gPool6p85_pool85_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0070 : BasePool := (.leaf ⟨((5695, 1240, -5860), (-3352,
    7361, -1700), (4964, 3548, 5575)), 2, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0071 : BasePool := (.leaf ⟨((2183, 7556, -2540), (7844,
    -1567, 2080), (1420, -2960, -7585)), 2, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0072 : BasePool := (.node gPool6p85_pool85_part_0070
    gPool6p85_pool85_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0073 : BasePool := (.leaf ⟨((-6905, -3716, 2612), (3940,
    -7265, 80), (2260, 1312, 7841)), 2, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0074 : BasePool := (.leaf ⟨((-1799, 7268, -3500), (2300,
    -2975, -7360), (-7732, -2576, -1375)), 3, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0075 : BasePool := (.node gPool6p85_pool85_part_0073
    gPool6p85_pool85_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0076 : BasePool := (.node gPool6p85_pool85_part_0072
    gPool6p85_pool85_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0077 : BasePool := (.node gPool6p85_pool85_part_0069
    gPool6p85_pool85_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0078 : BasePool := (.leaf ⟨((-1823, -2500, -7664),
    (-5860,
    -4985, 3020), (-5536, 6100, -673)), 3,
    2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0079 : BasePool := (.leaf ⟨((1823, 5860, -5536), (-2500,
    -4985, -6100), (-7664, 3020, 673)), 3, 2,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0080 : BasePool := (.node gPool6p85_pool85_part_0078
    gPool6p85_pool85_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0081 : BasePool := (.leaf ⟨((-2807, -5800, 5176), (6680,
    1015, 4760), (-3976, 5800, 4343)), 3,
    3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0082 : BasePool := (.leaf ⟨((-5945, -5740, -140), (5684,
    -5855, -1312), (812, -1040, 8159)), 3, 3, 8,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0083 : BasePool := (.node gPool6p85_pool85_part_0081
    gPool6p85_pool85_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0084 : BasePool := (.node gPool6p85_pool85_part_0080
    gPool6p85_pool85_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0085 : BasePool := (.leaf ⟨((4927, 1880, 6364), (5720,
    2815,
    -5260), (-3364, 7540, 377)), 3,
    3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0086 : BasePool := (.leaf ⟨((265, -4120, -7160), (-8152,
    -1289, 440), (-1336, 7048, -4105)), 3, 4, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0087 : BasePool := (.node gPool6p85_pool85_part_0085
    gPool6p85_pool85_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0088 : BasePool := (.leaf ⟨((-55, 640, 8240), (1408,
    -8119,
    640), (8144, 1408, -55)), 3, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0089 : BasePool := (.leaf ⟨((-2495, -2428, -7496), (5060,
    -6521, 428), (-6040, -4460, 3455)), 3, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0090 : BasePool := (.node gPool6p85_pool85_part_0088
    gPool6p85_pool85_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0091 : BasePool := (.node gPool6p85_pool85_part_0087
    gPool6p85_pool85_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0092 : BasePool := (.node gPool6p85_pool85_part_0084
    gPool6p85_pool85_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0093 : BasePool := (.node gPool6p85_pool85_part_0077
    gPool6p85_pool85_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0094 : BasePool := (.leaf ⟨((2849, 640, 7732), (1232,
    8095,
    -1124), (-7660, 1540,
    2695)), 4, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0095 : BasePool := (.leaf ⟨((2233, 6380, -4756), (-1780,
    5215, 6160), (7756, -640, 2783)),
    4, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0096 : BasePool := (.node gPool6p85_pool85_part_0094
    gPool6p85_pool85_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0097 : BasePool := (.leaf ⟨((5545, 1040, -6040), (-6128,
    1079, -5440), (104, 8128, 1495)),
    4, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0098 : BasePool := (.leaf ⟨((7585, 2960, -1420), (2080,
    -1567, 7844), (2540, -7556, -2183)), 4, 5,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0099 : BasePool := (.node gPool6p85_pool85_part_0097
    gPool6p85_pool85_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0100 : BasePool := (.node gPool6p85_pool85_part_0096
    gPool6p85_pool85_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0101 : BasePool := (.leaf ⟨((2785, 7648, -1436), (-7120,
    1889, -3748), (-3140, 2500,
    7225)), 1, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0102 : BasePool := (.leaf ⟨((7199, -3760, -1532), (-3968,
    -5855, -4276), (860, 4460,
    -6905)), 2, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0103 : BasePool := (.node gPool6p85_pool85_part_0101
    gPool6p85_pool85_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0104 : BasePool := (.leaf ⟨((-5191, -812, -6380), (6380,
    385, -5240), (812, -8216,
    385)), 4, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0105 : BasePool := (.leaf ⟨((-4105, 5464, -4648), (3160,
    6185, 4480), (6440, 448, -5161)),
    3, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0106 : BasePool := (.node gPool6p85_pool85_part_0104
    gPool6p85_pool85_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0107 : BasePool := (.node gPool6p85_pool85_part_0103
    gPool6p85_pool85_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0108 : BasePool := (.node gPool6p85_pool85_part_0100
    gPool6p85_pool85_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0109 : BasePool := (.leaf ⟨((2465, 2320, -7540), (-5632,
    6049, 20), (5524,
    5132, 3385)), 3, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0110 : BasePool := (.leaf ⟨((3335, 7532, 676), (-6380,
    3199,
    -4168), (-4060, 1160,
    7105)), 2, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0111 : BasePool := (.node gPool6p85_pool85_part_0109
    gPool6p85_pool85_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0112 : BasePool := (.leaf ⟨((7223, 1936, 3520), (1936,
    -8023, 440), (3520, 440,
    -7465)), 4, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0113 : BasePool := (.leaf ⟨((3041, -5488, -5380), (-7360,
    -3745, -340), (-2212, 4916,
    -6265)), 1, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0114 : BasePool := (.node gPool6p85_pool85_part_0112
    gPool6p85_pool85_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0115 : BasePool := (.node gPool6p85_pool85_part_0111
    gPool6p85_pool85_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0116 : BasePool := (.leaf ⟨((-3079, -6628, 3860), (-7580,
    3265, -440),
    (-1172, -3704, -7295)), 1, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0117 : BasePool := (.leaf ⟨((1705, 3472, -7304), (-6160,
    -4279, -3472),
    (-5240, 6160, 1705)), 1, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0118 : BasePool := (.node gPool6p85_pool85_part_0116
    gPool6p85_pool85_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0119 : BasePool := (.leaf ⟨((3385, 6748, -3364), (-6020,
    4639, 3248),
    (4540, 1120, 6815)), 2, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0120 : BasePool := (.leaf ⟨((-2015, -2720, -7540),
    (-5200,
    -5473, 3364),
    (-6100, 5564, -377)), 2, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0121 : BasePool := (.node gPool6p85_pool85_part_0119
    gPool6p85_pool85_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0122 : BasePool := (.node gPool6p85_pool85_part_0118
    gPool6p85_pool85_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0123 : BasePool := (.node gPool6p85_pool85_part_0115
    gPool6p85_pool85_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0124 : BasePool := (.node gPool6p85_pool85_part_0108
    gPool6p85_pool85_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0125 : BasePool := (.node gPool6p85_pool85_part_0093
    gPool6p85_pool85_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0126 : BasePool := (.node gPool6p85_pool85_part_0062
    gPool6p85_pool85_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0127 : BasePool := (.leaf ⟨((-3041, -2212, 7360), (-5380,
    6265, -340), (-5488, -4916, -3745)), 3, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0128 : BasePool := (.leaf ⟨((2047, -5620, -5704), (7540,
    3335, -580), (2696, -5060, 5953)), 4, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0129 : BasePool := (.node gPool6p85_pool85_part_0127
    gPool6p85_pool85_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0130 : BasePool := (.leaf ⟨((-3809, 2720, 6812), (-7312,
    -2015, -3284), (580, -7540, 3335)), 4, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0131 : BasePool := (.leaf ⟨((-6919, 1420, 4292), (2708,
    7585, 1856), (-3620, 2960, -6815)), 3, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0132 : BasePool := (.node gPool6p85_pool85_part_0130
    gPool6p85_pool85_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0133 : BasePool := (.node gPool6p85_pool85_part_0129
    gPool6p85_pool85_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0134 : BasePool := (.leaf ⟨((4609, -2440, 6412), (88,
    7745,
    2884), (-6860, -1540, 4345)), 3, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0135 : BasePool := (.leaf ⟨((-769, 8140, 1208), (-692,
    1145,
    -8156), (-8200, -860, 575)), 3, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0136 : BasePool := (.node gPool6p85_pool85_part_0134
    gPool6p85_pool85_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0137 : BasePool := (.leaf ⟨((1289, -4280, -6952), (-3448,
    -6665, 3464), (-7400, 2360, -2825)), 3, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0138 : BasePool := (.leaf ⟨((967, 5356, 6220), (-6644,
    -3167, 3760), (4820, -5440, 3935)), 1, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0139 : BasePool := (.node gPool6p85_pool85_part_0137
    gPool6p85_pool85_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0140 : BasePool := (.node gPool6p85_pool85_part_0136
    gPool6p85_pool85_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0141 : BasePool := (.node gPool6p85_pool85_part_0133
    gPool6p85_pool85_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0142 : BasePool := (.leaf ⟨((5281, -692, -6320), (4780,
    -4985, 4540), (-4192, -6556,
    -2785)), 1, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0143 : BasePool := (.leaf ⟨((-2233, -6844, -4060), (7844,
    -1183, -2320), (1340, -4480,
    6815)), 1, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0144 : BasePool := (.node gPool6p85_pool85_part_0142
    gPool6p85_pool85_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0145 : BasePool := (.leaf ⟨((1927, 3220, -7364), (140,
    -7585, -3280), (-8036, 640,
    -1823)), 1, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0146 : BasePool := (.leaf ⟨((6905, -3940, -2260), (3716,
    7265, -1312), (2612, 80, 7841)),
    1, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0147 : BasePool := (.node gPool6p85_pool85_part_0145
    gPool6p85_pool85_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0148 : BasePool := (.node gPool6p85_pool85_part_0144
    gPool6p85_pool85_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0149 : BasePool := (.leaf ⟨((6697, -4760, -896), (4760,
    6185, 2720), (-896, -2720,
    7753)), 1, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0150 : BasePool := (.leaf ⟨((1961, 5552, -5800), (-6320,
    -2615, -4640), (-4952, 5536,
    3625)), 1, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0151 : BasePool := (.node gPool6p85_pool85_part_0149
    gPool6p85_pool85_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0152 : BasePool := (.leaf ⟨((3713, -7384, 20), (3016,
    1537,
    7540), (-6740, -3380,
    3385)), 1, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0153 : BasePool := (.leaf ⟨((-7865, -20, 2540), (-692,
    7969,
    -2080), (-2444, -2192,
    -7585)), 2, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0154 : BasePool := (.node gPool6p85_pool85_part_0152
    gPool6p85_pool85_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0155 : BasePool := (.node gPool6p85_pool85_part_0151
    gPool6p85_pool85_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0156 : BasePool := (.node gPool6p85_pool85_part_0148
    gPool6p85_pool85_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0157 : BasePool := (.node gPool6p85_pool85_part_0141
    gPool6p85_pool85_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0158 : BasePool := (.leaf ⟨((5279, 5120, 3772), (-6128,
    2785, 4796), (1700, -5860, 5575)), 2, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0159 : BasePool := (.leaf ⟨((6049, 4960, -2668), (368,
    -4255,
    -7076), (-5620, 5060, -3335)), 2, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0160 : BasePool := (.node gPool6p85_pool85_part_0158
    gPool6p85_pool85_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0161 : BasePool := (.leaf ⟨((-1015, 4760, -6680), (-3944,
    -6185, -3808), (-7192, 2720, 3031)), 2, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0162 : BasePool := (.leaf ⟨((-65, 1540, 8120), (-2044,
    7865,
    -1508), (-8008, -2020, 319)), 2, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0163 : BasePool := (.node gPool6p85_pool85_part_0161
    gPool6p85_pool85_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0164 : BasePool := (.node gPool6p85_pool85_part_0160
    gPool6p85_pool85_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0165 : BasePool := (.leaf ⟨((3745, 4144, 6092), (640,
    6625, -4900), (-7340, 2692, 2681)), 2, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0166 : BasePool := (.leaf ⟨((4735, 5800, 3500), (5960,
    -1537,
    -5516), (-3220, 5684, -5063)), 2, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0167 : BasePool := (.node gPool6p85_pool85_part_0165
    gPool6p85_pool85_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0168 : BasePool := (.leaf ⟨((-4865, 1780, 6440), (-1460,
    -8057, 1124), (6520, -476, 5057)), 2, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0169 : BasePool := (.leaf ⟨((7105, -2552, -3364), (-1960,
    3839,
    -7052), (3740, 6860, 2695)), 2, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0170 : BasePool := (.node gPool6p85_pool85_part_0168
    gPool6p85_pool85_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0171 : BasePool := (.node gPool6p85_pool85_part_0167
    gPool6p85_pool85_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0172 : BasePool := (.node gPool6p85_pool85_part_0164
    gPool6p85_pool85_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0173 : BasePool := (.leaf ⟨((-6335, 4840,
    2180), (5080, 4543, 4676), (1540, 4924, -6457)), 2, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0174 : BasePool := (.leaf ⟨((-2057, -6376, 4840),
    (7976, -2057, 680), (680, 4840, 6665)), 3, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0175 : BasePool := (.node gPool6p85_pool85_part_0173
    gPool6p85_pool85_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0176 : BasePool := (.leaf ⟨((-3671, 272, -7400),
    (5200, 5975, -2360), (5272, -5704, -2825)), 3, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0177 : BasePool := (.leaf ⟨((-263, 116, 8260), (-8116,
    1537, -280), (-1540, -8120, 65)), 3, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0178 : BasePool := (.node gPool6p85_pool85_part_0176
    gPool6p85_pool85_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0179 : BasePool := (.node gPool6p85_pool85_part_0175
    gPool6p85_pool85_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0180 : BasePool := (.leaf ⟨((2785, -160, 7780),
    (1616, 8095, -412), (-7612, 1660, 2759)), 3, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0181 : BasePool := (.leaf ⟨((-4663, -4400, 5216), (-3280,
    6985, 2960), (-5984, -400, -5687)), 3, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0182 : BasePool := (.node gPool6p85_pool85_part_0180
    gPool6p85_pool85_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0183 : BasePool := (.leaf ⟨((-959, 4100, -7112), (-388,
    -7175, -4084), (-8200, -140, 1025)), 3, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0184 : BasePool := (.leaf ⟨((3031, 2720, 7192), (3808,
    6185,
    -3944), (-6680, 4760, 1015)), 3, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0185 : BasePool := (.node gPool6p85_pool85_part_0183
    gPool6p85_pool85_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0186 : BasePool := (.node gPool6p85_pool85_part_0182
    gPool6p85_pool85_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0187 : BasePool := (.node gPool6p85_pool85_part_0179
    gPool6p85_pool85_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0188 : BasePool := (.node gPool6p85_pool85_part_0172
    gPool6p85_pool85_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0189 : BasePool := (.node gPool6p85_pool85_part_0157
    gPool6p85_pool85_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0190 : BasePool := (.leaf ⟨((4729, -4372, -5180), (-3860,
    3455, -6440), (5572, 6104, -65)), 3, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0191 : BasePool := (.leaf ⟨((5345, -4124, -4768), (5060,
    6535, 20), (3760, -2932, 6751)), 3, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0192 : BasePool := (.node gPool6p85_pool85_part_0190
    gPool6p85_pool85_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0193 : BasePool := (.leaf ⟨((-1271, 872, 8120), (-1960,
    7945, -1160), (-7928, -2104, -1015)), 4, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0194 : BasePool := (.leaf ⟨((4663, -3280, 5984), (-4400,
    -6985, -400), (5216, -2960, -5687)), 4, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0195 : BasePool := (.node gPool6p85_pool85_part_0193
    gPool6p85_pool85_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0196 : BasePool := (.node gPool6p85_pool85_part_0192
    gPool6p85_pool85_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0197 : BasePool := (.leaf ⟨((673, 5536, 6100), (-7664,
    -1823, 2500), (3020, -5860, 4985)), 1, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0198 : BasePool := (.leaf ⟨((-575, -860, -8200), (1124,
    8135, -932), (8168, -1180, -449)), 2, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0199 : BasePool := (.node gPool6p85_pool85_part_0197
    gPool6p85_pool85_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0200 : BasePool := (.leaf ⟨((2695, 7052, -3364), (-6860,
    3839, 2552), (3740, 1960, 7105)), 4, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0201 : BasePool := (.leaf ⟨((-1145, 7028, -4196), (-4340,
    3071, 6328), (6940, 3080, 3265)), 3, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0202 : BasePool := (.node gPool6p85_pool85_part_0200
    gPool6p85_pool85_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0203 : BasePool := (.node gPool6p85_pool85_part_0199
    gPool6p85_pool85_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0204 : BasePool := (.node gPool6p85_pool85_part_0196
    gPool6p85_pool85_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0205 : BasePool := (.leaf ⟨((-7519, 3380, -592), (2092,
    3385, -7244), (-2720, -6740, -3935)), 1, 2,
    15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0206 : BasePool := (.leaf ⟨((4639, -6020, 3248), (6748,
    3385, -3364), (1120, 4540, 6815)), 2, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0207 : BasePool := (.node gPool6p85_pool85_part_0205
    gPool6p85_pool85_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0208 : BasePool := (.leaf ⟨((-1697, 8000, -1196), (-5200,
    -2015, -6100), (-6196, -500, 5447)), 3, 2, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0209 : BasePool := (.leaf ⟨((2335, 1180, 7840), (7868,
    -1351, -2140), (976, 8068, -1505)), 1, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0210 : BasePool := (.node gPool6p85_pool85_part_0208
    gPool6p85_pool85_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0211 : BasePool := (.node gPool6p85_pool85_part_0207
    gPool6p85_pool85_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0212 : BasePool := (.leaf ⟨((-287, -5660, 6016), (-8260,
    185, -220), (16, -6020, -5663)), 1, 3, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0213 : BasePool := (.leaf ⟨((-1145, 6940, -4340), (4196,
    -3265, -6328), (-7028, -3080, -3071)), 1, 3, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0214 : BasePool := (.node gPool6p85_pool85_part_0212
    gPool6p85_pool85_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0215 : BasePool := (.leaf ⟨((-4001, -7120, -1268), (7232,
    -3935, -724), (20, -1460, 8135)), 3, 2, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0216 : BasePool := (.leaf ⟨((6185, -2920, 4640), (3160,
    7615, 580), (-4480, 1340, 6815)), 1, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0217 : BasePool := (.node gPool6p85_pool85_part_0215
    gPool6p85_pool85_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0218 : BasePool := (.node gPool6p85_pool85_part_0214
    gPool6p85_pool85_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0219 : BasePool := (.node gPool6p85_pool85_part_0211
    gPool6p85_pool85_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0220 : BasePool := (.node gPool6p85_pool85_part_0204
    gPool6p85_pool85_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0221 : BasePool := (.leaf ⟨((-6815, 2320, 4060), (32,
    7199,
    -4060), (-4676, -3332,
    -5945)), 1, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0222 : BasePool := (.leaf ⟨((3529, 7120, -2272), (7472,
    -3415, 904), (-160, -2440, -7895)),
    2, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0223 : BasePool := (.node gPool6p85_pool85_part_0221
    gPool6p85_pool85_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0224 : BasePool := (.leaf ⟨((-5951, 3940, -4168), (-5732,
    -4295, 4124), (-200, 5860, 5825)),
    2, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0225 : BasePool := (.leaf ⟨((-6359, 4288, -3080), (5120,
    6185, -1960), (1288, -3416, -7415)), 1,
    1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0226 : BasePool := (.node gPool6p85_pool85_part_0224
    gPool6p85_pool85_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0227 : BasePool := (.node gPool6p85_pool85_part_0223
    gPool6p85_pool85_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0228 : BasePool := (.leaf ⟨((-2887, -6700, 3884), (2540,
    -4735, -6280), (7316, -1000,
    3713)), 1, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0229 : BasePool := (.leaf ⟨((-3871, 3740, 6272), (-5828,
    2695, -5204), (-4400, -6860,
    1375)), 1, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0230 : BasePool := (.node gPool6p85_pool85_part_0228
    gPool6p85_pool85_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0231 : BasePool := (.leaf ⟨((-5545, 1040, -6040), (-1616,
    -8105, 88), (-5912,
    1240, 5641)), 1, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0232 : BasePool := (.leaf ⟨((457, 7840, -2576), (1120,
    -2615, -7760), (-8176, 80,
    -1207)), 1, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0233 : BasePool := (.node gPool6p85_pool85_part_0231
    gPool6p85_pool85_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0234 : BasePool := (.node gPool6p85_pool85_part_0230
    gPool6p85_pool85_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0235 : BasePool := (.node gPool6p85_pool85_part_0227
    gPool6p85_pool85_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0236 : BasePool := (.leaf ⟨((479, 428, 8240), (1420,
    -8135,
    340),
    (8128, 1396, -545)), 1, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0237 : BasePool := (.leaf ⟨((4865, -424, 6668), (6440,
    2495,
    -4540), (-1780,
    7868, 1799)), 1, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0238 : BasePool := (.node gPool6p85_pool85_part_0236
    gPool6p85_pool85_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0239 : BasePool := (.leaf ⟨((1705, 1288, 7984), (-5240,
    6391, 88), (-6160,
    -5080, 2135)), 1, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0240 : BasePool := (.leaf ⟨((55, -3632, -7424), (8240,
    599,
    -232), (640, -7400,
    3625)), 1, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0241 : BasePool := (.node gPool6p85_pool85_part_0239
    gPool6p85_pool85_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0242 : BasePool := (.node gPool6p85_pool85_part_0238
    gPool6p85_pool85_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0243 : BasePool := (.leaf ⟨((575, -3100, -7640), (-6628,
    -4729, 1420),
    (-4904, 6028, -2815)), 2, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0244 : BasePool := (.leaf ⟨((3031, -2720, -7192), (-3808,
    6185, -3944),
    (6680, 4760, 1015)), 2, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0245 : BasePool := (.node gPool6p85_pool85_part_0243
    gPool6p85_pool85_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0246 : BasePool := (.leaf ⟨((6049, 2320, 5132), (5632,
    -2465, -5524),
    (-20, 7540, -3385)), 2, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0247 : BasePool := (.leaf ⟨((8225, 212, 784), (-500,
    7609,
    3188), (-640, -3220,
    7585)), 2, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0248 : BasePool := (.node gPool6p85_pool85_part_0246
    gPool6p85_pool85_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0249 : BasePool := (.node gPool6p85_pool85_part_0245
    gPool6p85_pool85_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0250 : BasePool := (.node gPool6p85_pool85_part_0242
    gPool6p85_pool85_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0251 : BasePool := (.node gPool6p85_pool85_part_0235
    gPool6p85_pool85_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0252 : BasePool := (.node gPool6p85_pool85_part_0220
    gPool6p85_pool85_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0253 : BasePool := (.node gPool6p85_pool85_part_0189
    gPool6p85_pool85_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0254 : BasePool := (.node gPool6p85_pool85_part_0126
    gPool6p85_pool85_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0255 : BasePool := (.leaf ⟨((4831,
    -6292, 2320), (3380, -185, -7540), (5792, 5356, 2465)), 3, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0256 : BasePool := (.leaf ⟨((-4417, -1340,
    -6856), (-6020, -3385, 4540), (-3544, 7420, 833)), 3, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0257 : BasePool := (.node gPool6p85_pool85_part_0255
    gPool6p85_pool85_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0258 : BasePool := (.leaf ⟨((3839, 1960,
    7052), (2552, 7105, -3364), (-6860, 3740, 2695)), 3, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0259 : BasePool := (.leaf ⟨((-1, 8140, -1432),
    (7732, -505, -2876), (-2920, -1340, -7615)), 3, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0260 : BasePool := (.node gPool6p85_pool85_part_0258
    gPool6p85_pool85_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0261 : BasePool := (.node gPool6p85_pool85_part_0257
    gPool6p85_pool85_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0262 : BasePool := (.leaf ⟨((-41,
    6488, -5120), (5800, -3625, -4640), (-5888, -3616, -4535)), 3, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0263 : BasePool := (.leaf ⟨((343,
    -2824, -7760), (-6776, 4343, -1880), (4720, 6440, -2135)), 3, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0264 : BasePool := (.node gPool6p85_pool85_part_0262
    gPool6p85_pool85_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0265 : BasePool := (.leaf ⟨((1415, -6380, 5060), (-8140,
    -1247, 704), (220, -5104, -6497)), 3, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0266 : BasePool := (.leaf ⟨((2785, -6940, 3520), (3140,
    4423, 6236), (-7120, -764, 4127)), 3, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0267 : BasePool := (.node gPool6p85_pool85_part_0265
    gPool6p85_pool85_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0268 : BasePool := (.node gPool6p85_pool85_part_0264
    gPool6p85_pool85_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0269 : BasePool := (.node gPool6p85_pool85_part_0261
    gPool6p85_pool85_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0270 : BasePool := (.leaf ⟨((1375, 1616, -7988), (4640,
    -6815, -580), (-6700, -4388, -2041)), 3, 6,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0271 : BasePool := (.leaf ⟨((-3385, -3380, 6740), (7540,
    -1537, 3016), (20, 7384, 3713)), 3, 6, 17,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0272 : BasePool := (.node gPool6p85_pool85_part_0270
    gPool6p85_pool85_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0273 : BasePool := (.leaf ⟨((-6185, 4480, 3160), (-448,
    -5161, 6440), (5464, 4648, 4105)), 1, 4, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0274 : BasePool := (.leaf ⟨((-6919, 4292, 1420), (-3620,
    -6815, 2960), (2708, 1856, 7585)), 2, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0275 : BasePool := (.node gPool6p85_pool85_part_0273
    gPool6p85_pool85_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0276 : BasePool := (.node gPool6p85_pool85_part_0272
    gPool6p85_pool85_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0277 : BasePool := (.leaf ⟨((-5279, 3772, 5120), (-1700,
    5575, -5860), (-6128, -4796, -2785)), 2,
    4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0278 : BasePool := (.leaf ⟨((-4127, -764, -7120), (-6236,
    4423, 3140), (3520, 6940, -2785)), 2, 4, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0279 : BasePool := (.node gPool6p85_pool85_part_0277
    gPool6p85_pool85_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0280 : BasePool := (.leaf ⟨((-1799, -868, 8020), (-7780,
    -1985, -1960), (2132, -7976, -385)), 3, 4,
    1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0281 : BasePool := (.leaf ⟨((7105, 3364, 2552), (3740,
    -2695, -6860), (-1960, 7052, -3839)), 2, 5, 7,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0282 : BasePool := (.node gPool6p85_pool85_part_0280
    gPool6p85_pool85_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0283 : BasePool := (.node gPool6p85_pool85_part_0279
    gPool6p85_pool85_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0284 : BasePool := (.node gPool6p85_pool85_part_0276
    gPool6p85_pool85_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0285 : BasePool := (.node gPool6p85_pool85_part_0269
    gPool6p85_pool85_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0286 : BasePool := (.leaf ⟨((-4871, 1180, 6572), (2428,
    -7265, 3104), (6220,
    3760, 3935)), 2, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0287 : BasePool := (.leaf ⟨((-2057, -6920, -4024), (2440,
    3415, -7120), (7624,
    -2960, 1193)), 2, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0288 : BasePool := (.node gPool6p85_pool85_part_0286
    gPool6p85_pool85_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0289 : BasePool := (.leaf ⟨((3455, 3860, 6440), (4372,
    4729,
    -5180),
    (-6104, 5572, -65)), 1, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0290 : BasePool := (.leaf ⟨((-1633, 7840, -2044), (7280,
    2335, 3140), (3556,
    -1180, -7367)), 3, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0291 : BasePool := (.node gPool6p85_pool85_part_0289
    gPool6p85_pool85_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0292 : BasePool := (.node gPool6p85_pool85_part_0288
    gPool6p85_pool85_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0293 : BasePool := (.leaf ⟨((7585, -3280, -140), (-2912,
    -6559,
    -4100), (1516, 3812, -7175)), 3, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0294 : BasePool := (.leaf ⟨((5695, -5860, 1240), (4964,
    5575, 3548),
    (-3352, -1700, 7361)), 3, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0295 : BasePool := (.node gPool6p85_pool85_part_0293
    gPool6p85_pool85_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0296 : BasePool := (.leaf ⟨((6265, -4916, -2212), (-340,
    -3745,
    7360), (-5380, -5488, -3041)), 2, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0297 : BasePool := (.leaf ⟨((-6623, -1264, 4780), (4736,
    673, 6740),
    (-1420, 8140, 185)), 3, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0298 : BasePool := (.node gPool6p85_pool85_part_0296
    gPool6p85_pool85_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0299 : BasePool := (.node gPool6p85_pool85_part_0295
    gPool6p85_pool85_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0300 : BasePool := (.node gPool6p85_pool85_part_0292
    gPool6p85_pool85_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0301 : BasePool := (.leaf ⟨((545, 7340, 3760), (-6796,
    -1735, 4372), (4672, -3380, 5921)), 2, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0302 : BasePool := (.leaf ⟨((-1271, -872, 8120), (1960,
    7945,
    1160), (-7928, 2104, -1015)), 2, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0303 : BasePool := (.node gPool6p85_pool85_part_0301
    gPool6p85_pool85_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0304 : BasePool := (.leaf ⟨((-2465, 3520, -7060), (-7888,
    -991, 2260), (116, 7412, 3655)), 2, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0305 : BasePool := (.leaf ⟨((4417, 6844, 1400), (956,
    -2233,
    7900), (6920, -4060, -1985)), 2, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0306 : BasePool := (.node gPool6p85_pool85_part_0304
    gPool6p85_pool85_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0307 : BasePool := (.node gPool6p85_pool85_part_0303
    gPool6p85_pool85_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0308 : BasePool := (.leaf ⟨((-3335, -7540, 580),
    (6964, -2815, 3448), (-2948, 1880, 7489)), 3, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0309 : BasePool := (.leaf ⟨((3625, 7424, 232), (-7360,
    3625, -1000), (-1000, 232, 8201)), 3, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0310 : BasePool := (.node gPool6p85_pool85_part_0308
    gPool6p85_pool85_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0311 : BasePool := (.leaf ⟨((-2015, 2720, 7540), (5200,
    -5473, 3364), (6100, 5564, -377)), 3, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0312 : BasePool := (.leaf ⟨((-1961, -5800, 5552), (4952,
    3625,
    5536), (-6320, 4640, 2615)), 4, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0313 : BasePool := (.node gPool6p85_pool85_part_0311
    gPool6p85_pool85_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0314 : BasePool := (.node gPool6p85_pool85_part_0310
    gPool6p85_pool85_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0315 : BasePool := (.node gPool6p85_pool85_part_0307
    gPool6p85_pool85_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0316 : BasePool := (.node gPool6p85_pool85_part_0300
    gPool6p85_pool85_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0317 : BasePool := (.node gPool6p85_pool85_part_0285
    gPool6p85_pool85_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0318 : BasePool := (.leaf ⟨((1289, -4280, 6952), (-3448,
    -6665, -3464), (7400, -2360, -2825)), 4, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0319 : BasePool := (.leaf ⟨((1537, -280, -8116), (8120,
    -65,
    1540), (-116, -8260, 263)), 4, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0320 : BasePool := (.node gPool6p85_pool85_part_0318
    gPool6p85_pool85_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0321 : BasePool := (.leaf ⟨((5715, 4722, 3654), (-2610,
    6525, -4350), (-5370, 1854, 6003)), 0, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0322 : BasePool := (.leaf ⟨((4985, -6556, -692), (4540,
    2785, 6320), (-4780, -4192, 5281)), 2, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0323 : BasePool := (.node gPool6p85_pool85_part_0321
    gPool6p85_pool85_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0324 : BasePool := (.node gPool6p85_pool85_part_0320
    gPool6p85_pool85_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0325 : BasePool := (.leaf ⟨((-263, -1700, 8084), (7580,
    -3265, -440), (3284, 7400, 1663)), 2, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0326 : BasePool := (.leaf ⟨((1247, -704, -8140), (-5104,
    -6497, -220), (-6380, 5060, -1415)), 3, 1, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0327 : BasePool := (.node gPool6p85_pool85_part_0325
    gPool6p85_pool85_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0328 : BasePool := (.leaf ⟨((2519, -2792, -7360), (4840,
    -5545, 3760), (-6208, -5456, -55)), 3, 4, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0329 : BasePool := (.leaf ⟨((-2617, 556, 7820), (4556,
    6817,
    1040), (-6380, 4640, -2465)), 3, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0330 : BasePool := (.node gPool6p85_pool85_part_0328
    gPool6p85_pool85_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0331 : BasePool := (.node gPool6p85_pool85_part_0327
    gPool6p85_pool85_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0332 : BasePool := (.node gPool6p85_pool85_part_0324
    gPool6p85_pool85_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0333 : BasePool := (.leaf ⟨((1025, -5684, 5912), (-140,
    5945, 5740), (-8200, -812, 641)), 3,
    6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0334 : BasePool := (.leaf ⟨((5687, -5984, -400), (-5216,
    -4663, -4400), (2960, 3280, -6985)), 3, 1,
    11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0335 : BasePool := (.node gPool6p85_pool85_part_0333
    gPool6p85_pool85_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0336 : BasePool := (.leaf ⟨((2183, -7556, 2540), (-7844,
    -1567, 2080), (-1420, -2960, -7585)),
    3, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0337 : BasePool := (.leaf ⟨((-65, -8260, 280), (-7364,
    185,
    3748), (-3752, -220, -7361)), 3, 2,
    11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0338 : BasePool := (.node gPool6p85_pool85_part_0336
    gPool6p85_pool85_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0339 : BasePool := (.node gPool6p85_pool85_part_0335
    gPool6p85_pool85_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0340 : BasePool := (.leaf ⟨((-127, -2540, 7864), (20,
    -7865,
    -2540), (8264, -20, 127)),
    4, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0341 : BasePool := (.leaf ⟨((7223, -1936, -3520), (-1936,
    -8023, 440), (-3520, 440, -7465)), 1, 1,
    20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0342 : BasePool := (.node gPool6p85_pool85_part_0340
    gPool6p85_pool85_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0343 : BasePool := (.leaf ⟨((-3905, -7160, -1340), (-904,
    1985, -7972), (7228, -3620, -1721)),
    1, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0344 : BasePool := (.leaf ⟨((6433, -5120, 844), (4720,
    5215,
    -4340), (2156, 3860, 6983)), 1, 2, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0345 : BasePool := (.node gPool6p85_pool85_part_0343
    gPool6p85_pool85_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0346 : BasePool := (.node gPool6p85_pool85_part_0342
    gPool6p85_pool85_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0347 : BasePool := (.node gPool6p85_pool85_part_0339
    gPool6p85_pool85_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0348 : BasePool := (.node gPool6p85_pool85_part_0332
    gPool6p85_pool85_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0349 : BasePool := (.leaf ⟨((-8119, -1408, -640), (-640,
    -55, 8240), (-1408,
    8144, -55)), 1, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0350 : BasePool := (.leaf ⟨((-5281, 5708, -2800), (6100,
    5575, -140), (1792, -2156,
    -7775)), 1, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0351 : BasePool := (.node gPool6p85_pool85_part_0349
    gPool6p85_pool85_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0352 : BasePool := (.leaf ⟨((-2425, -7756, 1508), (140,
    1535, 8120), (-7900,
    2408, -319)), 1, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0353 : BasePool := (.leaf ⟨((6215, 5060, 2020), (4924,
    -3905, -5368), (-2332, 5240,
    -5951)), 2, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0354 : BasePool := (.node gPool6p85_pool85_part_0352
    gPool6p85_pool85_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0355 : BasePool := (.node gPool6p85_pool85_part_0351
    gPool6p85_pool85_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0356 : BasePool := (.leaf ⟨((6727, 1564, -4540), (-2564,
    7777, -1120),
    (4060, 2320, 6815)), 2, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0357 : BasePool := (.leaf ⟨((7871, -328, 2500), (680,
    -7615,
    -3140), (2428,
    3196, -7225)), 2, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0358 : BasePool := (.node gPool6p85_pool85_part_0356
    gPool6p85_pool85_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0359 : BasePool := (.leaf ⟨((7465, -440, -3520), (-440,
    8023, -1936), (3520,
    1936, 7223)), 2, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0360 : BasePool := (.leaf ⟨((-6335, -4280, 3140), (-1160,
    5887, 5684), (-5180, 3916,
    -5113)), 2, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0361 : BasePool := (.node gPool6p85_pool85_part_0359
    gPool6p85_pool85_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0362 : BasePool := (.node gPool6p85_pool85_part_0358
    gPool6p85_pool85_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0363 : BasePool := (.node gPool6p85_pool85_part_0355
    gPool6p85_pool85_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0364 : BasePool := (.leaf ⟨((6391, 5240, 88), (-1288,
    1705,
    -7984), (-5080, 6160, 2135)), 3, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0365 : BasePool := (.leaf ⟨((-7111, 3100, 2852), (-2852,
    575, -7736),
    (-3100, -7640, 575)), 3, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0366 : BasePool := (.node gPool6p85_pool85_part_0364
    gPool6p85_pool85_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0367 : BasePool := (.leaf ⟨((-3871, -1820, -7072),
    (-7228,
    -185,
    4004), (-1040, 8060, -1505)), 3, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0368 : BasePool := (.leaf ⟨((5687, 400, 5984), (-2960,
    -6985, 3280),
    (5216, -4400, -4663)), 3, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0369 : BasePool := (.node gPool6p85_pool85_part_0367
    gPool6p85_pool85_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0370 : BasePool := (.node gPool6p85_pool85_part_0366
    gPool6p85_pool85_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0371 : BasePool := (.leaf ⟨((5641, -5800, -1688), (-5288,
    -3625, -5216), (2920, 4640, -6185)), 3, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0372 : BasePool := (.leaf ⟨((-2233, -6380, -4756),
    (-1780,
    5215, -6160), (7756, -640, -2783)), 3, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0373 : BasePool := (.node gPool6p85_pool85_part_0371
    gPool6p85_pool85_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0374 : BasePool := (.leaf ⟨((-7865, 20, -2540), (692,
    7969, -2080), (2444, -2192, -7585)), 3, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0375 : BasePool := (.leaf ⟨((7423, -2164, 2920), (2764,
    7673,
    -1340), (-2360, 2180, 7615)), 3, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0376 : BasePool := (.node gPool6p85_pool85_part_0374
    gPool6p85_pool85_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0377 : BasePool := (.node gPool6p85_pool85_part_0373
    gPool6p85_pool85_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0378 : BasePool := (.node gPool6p85_pool85_part_0370
    gPool6p85_pool85_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0379 : BasePool := (.node gPool6p85_pool85_part_0363
    gPool6p85_pool85_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0380 : BasePool := (.node gPool6p85_pool85_part_0348
    gPool6p85_pool85_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0381 : BasePool := (.node gPool6p85_pool85_part_0317
    gPool6p85_pool85_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0382 : BasePool := (.leaf ⟨((8057, -476, -1780), (1124,
    -5057, 6440), (-1460, -6520, -4865)), 3, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0383 : BasePool := (.leaf ⟨((-5215, -6380, -640), (1780,
    -2233, 7756), (-6160, 4756, 2783)), 3, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0384 : BasePool := (.node gPool6p85_pool85_part_0382
    gPool6p85_pool85_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0385 : BasePool := (.leaf ⟨((7465, 1760, -3080), (1760,
    4393, 6776), (3080, -6776, 3593)), 3, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0386 : BasePool := (.leaf ⟨((2135, 7336, 3152), (-7640,
    2825, -1400), (-2320, -2552, 7511)), 3, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0387 : BasePool := (.node gPool6p85_pool85_part_0385
    gPool6p85_pool85_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0388 : BasePool := (.node gPool6p85_pool85_part_0384
    gPool6p85_pool85_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0389 : BasePool := (.leaf ⟨((-193, -4124, -7160), (-3676,
    6457, -3620), (7400, 3100, -1985)), 4, 1, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0390 : BasePool := (.leaf ⟨((55, 7424, 3632), (-640,
    3625,
    -7400), (-8240, -232, 599)), 4, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0391 : BasePool := (.node gPool6p85_pool85_part_0389
    gPool6p85_pool85_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0392 : BasePool := (.leaf ⟨((-7081, -2008, -3760), (-680,
    -6665, 4840), (-4208, 4456, 5545)), 1, 1, 1,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0393 : BasePool := (.leaf ⟨((647, 7004, 4340), (5404,
    -3647,
    5080), (6220, 2440, -4865)), 1, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0394 : BasePool := (.node gPool6p85_pool85_part_0392
    gPool6p85_pool85_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0395 : BasePool := (.node gPool6p85_pool85_part_0391
    gPool6p85_pool85_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0396 : BasePool := (.node gPool6p85_pool85_part_0388
    gPool6p85_pool85_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0397 : BasePool := (.leaf ⟨((4865, -5260, -4120), (6580,
    2887, 4084), (-1160, -5684, 5887)),
    1, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0398 : BasePool := (.leaf ⟨((1991, -6412, -4820), (6580,
    -1535, 4760), (-4588, -4984, 4735)), 2, 1,
    13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0399 : BasePool := (.node gPool6p85_pool85_part_0397
    gPool6p85_pool85_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0400 : BasePool := (.leaf ⟨((185, -1820, 8060), (7228,
    -3871, -1040), (4004, 7072, 1505)), 3, 1,
    9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0401 : BasePool := (.leaf ⟨((-7295, 440, -3860), (-88,
    8191,
    1100), (3884, 1012, -7225)), 3, 1, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0402 : BasePool := (.node gPool6p85_pool85_part_0400
    gPool6p85_pool85_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0403 : BasePool := (.node gPool6p85_pool85_part_0399
    gPool6p85_pool85_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0404 : BasePool := (.leaf ⟨((2111, 6748, 4280), (6500,
    -4025, 3140), (4648, 2564, -6335)),
    3, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0405 : BasePool := (.leaf ⟨((-3839, 5300, -5048), (4852,
    -2425, -6236), (-5480, -5860, -1985)), 3,
    3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0406 : BasePool := (.node gPool6p85_pool85_part_0404
    gPool6p85_pool85_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0407 : BasePool := (.leaf ⟨((-2825, 4504, 6328), (-7640,
    -2825, -1400), (1400, -6328, 5129)),
    1, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0408 : BasePool := (.leaf ⟨((3655, -5860, -4540), (-2428,
    -5729, 5440), (-7004, -1072, -4255)), 4,
    1, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0409 : BasePool := (.node gPool6p85_pool85_part_0407
    gPool6p85_pool85_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0410 : BasePool := (.node gPool6p85_pool85_part_0406
    gPool6p85_pool85_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0411 : BasePool := (.node gPool6p85_pool85_part_0403
    gPool6p85_pool85_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0412 : BasePool := (.node gPool6p85_pool85_part_0396
    gPool6p85_pool85_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0413 : BasePool := (.leaf ⟨((6521, -2428, -4460), (-5060,
    -2495,
    -6040), (428, 7496, -3455)), 2, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0414 : BasePool := (.leaf ⟨((-7265, -80, -3940), (3200,
    4703, -5996),
    (2300, -6796, -4103)), 2, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0415 : BasePool := (.node gPool6p85_pool85_part_0413
    gPool6p85_pool85_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0416 : BasePool := (.leaf ⟨((185, 7228, 4004), (1820,
    3871,
    -7072),
    (-8060, 1040, -1505)), 3, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0417 : BasePool := (.leaf ⟨((199, -6532, -5060), (-5060,
    3905, -5240),
    (6532, 3224, -3905)), 3, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0418 : BasePool := (.node gPool6p85_pool85_part_0416
    gPool6p85_pool85_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0419 : BasePool := (.node gPool6p85_pool85_part_0415
    gPool6p85_pool85_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0420 : BasePool := (.leaf ⟨((545, 1396, -8128), (340,
    8135,
    1420), (8240, -428, 479)), 3, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0421 : BasePool := (.leaf ⟨((8225, -212, -784), (500,
    7609,
    3188),
    (640, -3220, 7585)), 3, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0422 : BasePool := (.node gPool6p85_pool85_part_0420
    gPool6p85_pool85_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0423 : BasePool := (.leaf ⟨((-449, 8200, -932), (8168,
    575,
    1124),
    (1180, -860, -8135)), 1, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0424 : BasePool := (.leaf ⟨((-6815, -2780, -3760),
    (-4292,
    1081, 6980),
    (-1856, 7708, -2335)), 2, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0425 : BasePool := (.node gPool6p85_pool85_part_0423
    gPool6p85_pool85_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0426 : BasePool := (.node gPool6p85_pool85_part_0422
    gPool6p85_pool85_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0427 : BasePool := (.node gPool6p85_pool85_part_0419
    gPool6p85_pool85_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0428 : BasePool := (.leaf ⟨((2825, -7400, 2360),
    (5272, 3671, 5200), (-5704, -272, 5975)), 3, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0429 : BasePool := (.leaf ⟨((-8225, -500, 640), (-812,
    5191, -6380), (-16, -6412, -5215)), 1, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0430 : BasePool := (.node gPool6p85_pool85_part_0428
    gPool6p85_pool85_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0431 : BasePool := (.leaf ⟨((-5215, 3860, 5120),
    (4340, 6983, -844), (-4720, 2156, -6433)), 1, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0432 : BasePool := (.leaf ⟨((-1975, 7360, -3200), (6976,
    -55, -4432), (-3968, -3760, -6199)), 4, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0433 : BasePool := (.node gPool6p85_pool85_part_0431
    gPool6p85_pool85_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0434 : BasePool := (.node gPool6p85_pool85_part_0430
    gPool6p85_pool85_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0435 : BasePool := (.leaf ⟨((1985, -7160,
    3620), (904, 3905, 7228), (-7972, -1340, 1721)), 3, 3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0436 : BasePool := (.leaf ⟨((-4609, -6860, -88),
    (6412, -4345, 2884), (-2440, 1540, 7745)), 3, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0437 : BasePool := (.node gPool6p85_pool85_part_0435
    gPool6p85_pool85_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0438 : BasePool := (.leaf ⟨((-5345, -3760,
    5060), (-4768, 6751, -20), (-4124, -2932, -6535)), 4, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0439 : BasePool := (.leaf ⟨((3935, -4820, 5440),
    (-1868, -6649, -4540), (7024, 932, -4255)), 4, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0440 : BasePool := (.node gPool6p85_pool85_part_0438
    gPool6p85_pool85_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0441 : BasePool := (.node gPool6p85_pool85_part_0437
    gPool6p85_pool85_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0442 : BasePool := (.node gPool6p85_pool85_part_0434
    gPool6p85_pool85_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0443 : BasePool := (.node gPool6p85_pool85_part_0427
    gPool6p85_pool85_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0444 : BasePool := (.node gPool6p85_pool85_part_0412
    gPool6p85_pool85_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0445 : BasePool := (.leaf ⟨((5345, -6160, 1340), (1792,
    3169, 7420), (-6044, -4508, 3385)), 1, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0446 : BasePool := (.leaf ⟨((41, -5120, 6488), (-5888,
    4535,
    3616), (-5800, -4640, -3625)), 3, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0447 : BasePool := (.node gPool6p85_pool85_part_0445
    gPool6p85_pool85_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0448 : BasePool := (.leaf ⟨((841, -2320, 7888), (4112,
    6985,
    1616), (-7120, 3760, 1865)), 3, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0449 : BasePool := (.leaf ⟨((-3487, 2020, -7216), (-5380,
    -6215, 860), (-5216, 5060, 3937)), 3, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0450 : BasePool := (.node gPool6p85_pool85_part_0448
    gPool6p85_pool85_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0451 : BasePool := (.node gPool6p85_pool85_part_0447
    gPool6p85_pool85_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0452 : BasePool := (.leaf ⟨((8135, 1180, 860), (-1340,
    7967,
    1744), (-580, -1856, 8033)), 3, 6, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0453 : BasePool := (.leaf ⟨((2335, -1180, 7840), (-7868,
    -1351, 2140), (976, -8068, -1505)), 3, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0454 : BasePool := (.node gPool6p85_pool85_part_0452
    gPool6p85_pool85_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0455 : BasePool := (.leaf ⟨((-3641, -3788, 6380), (-6700,
    -1375, -4640), (3188, -7216, -2465)), 2, 1, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0456 : BasePool := (.leaf ⟨((2689, -7148, -3160), (-7060,
    -3655, 2260), (-3352, 1964, -7295)), 2, 1, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0457 : BasePool := (.node gPool6p85_pool85_part_0455
    gPool6p85_pool85_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0458 : BasePool := (.node gPool6p85_pool85_part_0454
    gPool6p85_pool85_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0459 : BasePool := (.node gPool6p85_pool85_part_0451
    gPool6p85_pool85_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0460 : BasePool := (.leaf ⟨((6313, 3784, -3760), (3016,
    -7337, -2320), (-4400, 400,
    -6985)), 2, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0461 : BasePool := (.leaf ⟨((7679, 3020, 472), (-2828,
    6535,
    4196), (1160, -4060, 7105)),
    2, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0462 : BasePool := (.node gPool6p85_pool85_part_0460
    gPool6p85_pool85_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0463 : BasePool := (.leaf ⟨((-4031, 5800, 4292), (4808,
    5825, -3356), (-5380, 860, -6215)),
    2, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0464 : BasePool := (.leaf ⟨((-4343, 2824, 6440), (6776,
    -343, 4720), (1880, 7760, -2135)), 2, 4,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0465 : BasePool := (.node gPool6p85_pool85_part_0463
    gPool6p85_pool85_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0466 : BasePool := (.node gPool6p85_pool85_part_0462
    gPool6p85_pool85_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0467 : BasePool := (.leaf ⟨((4001, -7232, 20), (7120,
    3935,
    -1460), (1268, 724, 8135)),
    3, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0468 : BasePool := (.leaf ⟨((8183, 1144, 200), (56, 1033,
    -8200), (-1160, 8120, 1015)), 3, 1, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0469 : BasePool := (.node gPool6p85_pool85_part_0467
    gPool6p85_pool85_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0470 : BasePool := (.leaf ⟨((7199, -1532, -3760), (-860,
    6905, -4460), (3968, 4276, 5855)), 3, 4, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0471 : BasePool := (.leaf ⟨((479, 2572, 7840), (3500,
    -7175,
    2140), (7472, 3196, -1505)), 4, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0472 : BasePool := (.node gPool6p85_pool85_part_0470
    gPool6p85_pool85_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0473 : BasePool := (.node gPool6p85_pool85_part_0469
    gPool6p85_pool85_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0474 : BasePool := (.node gPool6p85_pool85_part_0466
    gPool6p85_pool85_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0475 : BasePool := (.node gPool6p85_pool85_part_0459
    gPool6p85_pool85_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0476 : BasePool := (.leaf ⟨((2695, -1540, -7660), (-1124,
    -8095, 1232), (-7732, 640,
    -2849)), 4, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0477 : BasePool := (.leaf ⟨((185, 220, 8260), (3748,
    7361,
    -280), (-7364, 3752, 65)), 4,
    4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0478 : BasePool := (.node gPool6p85_pool85_part_0476
    gPool6p85_pool85_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0479 : BasePool := (.leaf ⟨((6185, 2920, -4640), (1688,
    5641, 5800), (5216, -5288, 3625)), 4,
    4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0480 : BasePool := (.leaf ⟨((841, -7888, -2320), (-3760,
    1705, -7160), (7312, 1784, -3415)), 4, 4, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0481 : BasePool := (.node gPool6p85_pool85_part_0479
    gPool6p85_pool85_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0482 : BasePool := (.node gPool6p85_pool85_part_0478
    gPool6p85_pool85_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0483 : BasePool := (.leaf ⟨((-5575, 3772, -4796), (-1700,
    5279, 6128), (5860, 5120, -2785)),
    4, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0484 : BasePool := (.leaf ⟨((-6815, -3760, 2780), (4640,
    -6047, 3196), (580, 4196, 7097)), 4, 6, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0485 : BasePool := (.node gPool6p85_pool85_part_0483
    gPool6p85_pool85_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0486 : BasePool := (.leaf ⟨((-7255, 3928, 496), (1240,
    1271,
    8072), (3760, 7160, -1705)), 4, 6, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0487 : BasePool := (.leaf ⟨((-2615, -6320, 4640), (-5552,
    -1961, -5800), (5536, -4952, -3625)), 2, 1, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0488 : BasePool := (.node gPool6p85_pool85_part_0486
    gPool6p85_pool85_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0489 : BasePool := (.node gPool6p85_pool85_part_0485
    gPool6p85_pool85_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0490 : BasePool := (.node gPool6p85_pool85_part_0482
    gPool6p85_pool85_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0491 : BasePool := (.leaf ⟨((-6457, -3676, -3620), (4124,
    -193, -7160), (3100, -7400,
    1985)), 2, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0492 : BasePool := (.leaf ⟨((3199, -4168, 6380), (1160,
    7105, 4060), (-7532, -676, 3335)),
    4, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0493 : BasePool := (.node gPool6p85_pool85_part_0491
    gPool6p85_pool85_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0494 : BasePool := (.leaf ⟨((5369, -1508, 6100), (-2140,
    7105, 3640), (-5908, -3944, 4225)),
    4, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0495 : BasePool := (.leaf ⟨((377, 580, 8236), (-3140,
    -7615,
    680), (7636, -3160, -127)), 4, 2, 10,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0496 : BasePool := (.node gPool6p85_pool85_part_0494
    gPool6p85_pool85_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0497 : BasePool := (.node gPool6p85_pool85_part_0493
    gPool6p85_pool85_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0498 : BasePool := (.leaf ⟨((1537, 8120, -116), (-280,
    -65,
    -8260), (-8116, 1540, 263)), 3,
    3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0499 : BasePool := (.leaf ⟨((4735, 3220, -5960), (3500,
    5063, 5516), (5800, -5684, 1537)), 1, 6, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0500 : BasePool := (.node gPool6p85_pool85_part_0498
    gPool6p85_pool85_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0501 : BasePool := (.leaf ⟨((-673, 1964, -8000), (-6964,
    -4423, -500), (-4400, 6700, 2015)), 2, 4,
    19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0502 : BasePool := (.leaf ⟨((-1505, -4060, 7040), (-4988,
    -5191, -4060), (6416, -4988, -1505)), 4, 4,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0503 : BasePool := (.node gPool6p85_pool85_part_0501
    gPool6p85_pool85_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0504 : BasePool := (.node gPool6p85_pool85_part_0500
    gPool6p85_pool85_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0505 : BasePool := (.node gPool6p85_pool85_part_0497
    gPool6p85_pool85_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0506 : BasePool := (.node gPool6p85_pool85_part_0490
    gPool6p85_pool85_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0507 : BasePool := (.node gPool6p85_pool85_part_0475
    gPool6p85_pool85_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0508 : BasePool := (.node gPool6p85_pool85_part_0444
    gPool6p85_pool85_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0509 : BasePool := (.node gPool6p85_pool85_part_0381
    gPool6p85_pool85_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p85_pool85_part_0510 : BasePool := (.node gPool6p85_pool85_part_0254
    gPool6p85_pool85_part_0509)

/-- Generated certificate root. -/
noncomputable def pool85 : BasePool := gPool6p85_pool85_part_0510

theorem pool85_ok : poolValid 19 29 dirs19 dirs29 pool85 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
