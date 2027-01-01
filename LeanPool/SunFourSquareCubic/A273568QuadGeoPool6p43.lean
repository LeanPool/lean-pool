/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p43 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool43` for the quad geo pool6p43 case. -/
noncomputable abbrev gPool6p43_pool43_part_0000 : BasePool := (.leaf ⟨((7105, 1508, -3944), (-3740,
    5831, -4508), (1960, 5660, 5695)), 3, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0001 : BasePool := (.leaf ⟨((2495, -6440, 4540), (424,
    4865,
    6668), (-7868, -1780, 1799)), 4, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0002 : BasePool := (.node gPool6p43_pool43_part_0000
    gPool6p43_pool43_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0003 : BasePool := (.leaf ⟨((65, 8260, 280), (-7364, 185,
    -3748), (-3752, -220, 7361)), 4, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0004 : BasePool := (.leaf ⟨((7105, -2140, -3640), (3364,
    7175,
    2348), (2552, -3500, 7039)), 4, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0005 : BasePool := (.node gPool6p43_pool43_part_0003
    gPool6p43_pool43_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0006 : BasePool := (.node gPool6p43_pool43_part_0002
    gPool6p43_pool43_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0007 : BasePool := (.leaf ⟨((-6815, 32, 4676),
    (-2320, -7199, -3332), (4060, -4060, 5945)), 4, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0008 : BasePool := (.leaf ⟨((-4735, 6700, 1000),
    (6740, 4537, 1516), (680, 1684, -8063)), 4, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0009 : BasePool := (.node gPool6p43_pool43_part_0007
    gPool6p43_pool43_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0010 : BasePool := (.leaf ⟨((2615, -6224, 4768),
    (-3760, 3415, 6520), (-6880, -4232, -1751)), 4, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0011 : BasePool := (.leaf ⟨((-575, -7972, -2104),
    (7900, 71, -2428), (2360, -2180, 7615)), 4, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0012 : BasePool := (.node gPool6p43_pool43_part_0010
    gPool6p43_pool43_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0013 : BasePool := (.node gPool6p43_pool43_part_0009
    gPool6p43_pool43_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0014 : BasePool := (.node gPool6p43_pool43_part_0006
    gPool6p43_pool43_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0015 : BasePool := (.leaf ⟨((-2615, -2272, -7504), (1120,
    7721, -2728), (7760, -1880, -2135)), 4, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0016 : BasePool := (.leaf ⟨((55, 5456, -6208), (3760,
    -5545,
    -4840), (-7360, -2792, -2519)), 4, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0017 : BasePool := (.node gPool6p43_pool43_part_0015
    gPool6p43_pool43_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0018 : BasePool := (.leaf ⟨((-377, 580, 8236), (7540,
    -3335,
    580), (3364, 7540, -377)), 1, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0019 : BasePool := (.leaf ⟨((2755, 190, -7790), (-1102,
    8189, -190), (7714, 1102, 2755)), 1, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0020 : BasePool := (.node gPool6p43_pool43_part_0018
    gPool6p43_pool43_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0021 : BasePool := (.node gPool6p43_pool43_part_0017
    gPool6p43_pool43_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0022 : BasePool := (.leaf ⟨((1235, 2698, 7714), (-8170,
    589,
    1102), (-190, -7790, 2755)), 4, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0023 : BasePool := (.leaf ⟨((1235, -2698, -7714), (8170,
    589, 1102), (190, -7790, 2755)), 1, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0024 : BasePool := (.node gPool6p43_pool43_part_0022
    gPool6p43_pool43_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0025 : BasePool := (.leaf ⟨((-3325, -3610, 6650), (-7334,
    3325, -1862), (-1862, -6650, -4541)), 1, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0026 : BasePool := (.leaf ⟨((-3935, -4820, 5440), (-6740,
    4735, -680), (-2720, -4760, -6185)), 1, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0027 : BasePool := (.node gPool6p43_pool43_part_0025
    gPool6p43_pool43_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0028 : BasePool := (.node gPool6p43_pool43_part_0024
    gPool6p43_pool43_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0029 : BasePool := (.node gPool6p43_pool43_part_0021
    gPool6p43_pool43_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0030 : BasePool := (.node gPool6p43_pool43_part_0014
    gPool6p43_pool43_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0031 : BasePool := (.leaf ⟨((3905, 5060, 5240), (-1340,
    -5345, 6160), (7160, -3760, -1705)),
    1, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0032 : BasePool := (.leaf ⟨((4535, 640, -6880), (5120,
    5215,
    3860), (4640, -6380, 2465)), 3, 0, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0033 : BasePool := (.node gPool6p43_pool43_part_0031
    gPool6p43_pool43_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0034 : BasePool := (.leaf ⟨((65, -5180, -6440), (-1540,
    -6335, 5080), (-8120, 1160, -1015)), 4, 0,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0035 : BasePool := (.leaf ⟨((7735, -1760, 2320), (-2720,
    -2015, 7540), (-1040, -7820, -2465)), 1, 0, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0036 : BasePool := (.node gPool6p43_pool43_part_0034
    gPool6p43_pool43_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0037 : BasePool := (.node gPool6p43_pool43_part_0033
    gPool6p43_pool43_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0038 : BasePool := (.leaf ⟨((65, 5180, 6440), (1540,
    -6335,
    5080), (8120, 1160, -1015)), 1,
    0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0039 : BasePool := (.leaf ⟨((6185, -4480, 3160), (4640,
    6815, 580), (-2920, 1340, 7615)), 2, 0, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0040 : BasePool := (.node gPool6p43_pool43_part_0038
    gPool6p43_pool43_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0041 : BasePool := (.leaf ⟨((1975, -3200, -7360), (3200,
    7265, -2300), (7360, -2300, 2975)), 2, 0,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0042 : BasePool := (.leaf ⟨((-1015, 5080, -6440), (-1160,
    6335, 5180), (8120, 1540, -65)), 4, 0, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0043 : BasePool := (.node gPool6p43_pool43_part_0041
    gPool6p43_pool43_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0044 : BasePool := (.node gPool6p43_pool43_part_0040
    gPool6p43_pool43_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0045 : BasePool := (.node gPool6p43_pool43_part_0037
    gPool6p43_pool43_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0046 : BasePool := (.leaf ⟨((6525, 4350, 2610), (-4626,
    3357, 5970), (2082, -6174,
    5085)), 0, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0047 : BasePool := (.leaf ⟨((2157, -7074, 3690), (-270,
    -3885, -7290), (7974, 1782,
    -1245)), 0, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0048 : BasePool := (.node gPool6p43_pool43_part_0046
    gPool6p43_pool43_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0049 : BasePool := (.leaf ⟨((1341, 6138, -5370), (-5862,
    4509, 3690), (5670,
    3210, 5085)), 0, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0050 : BasePool := (.leaf ⟨((-1827, -4350, -6786),
    (-4014,
    6525, -3102), (6990,
    2610, -3555)), 0, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0051 : BasePool := (.node gPool6p43_pool43_part_0049
    gPool6p43_pool43_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0052 : BasePool := (.node gPool6p43_pool43_part_0048
    gPool6p43_pool43_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0053 : BasePool := (.leaf ⟨((-4851, 990, -6618), (-6450,
    1485, 4950),
    (1782, 8070, -99)), 0, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0054 : BasePool := (.leaf ⟨((99, -4950, -6618), (8070,
    1485,
    -990), (1782,
    -6450, 4851)), 0, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0055 : BasePool := (.node gPool6p43_pool43_part_0053
    gPool6p43_pool43_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0056 : BasePool := (.leaf ⟨((621, -4830, 6678), (1890,
    -6435, -4830), (8022,
    1890, 621)), 0, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0057 : BasePool := (.leaf ⟨((-3357, 4026, 6390), (-7290,
    -3555, -1590), (1974, -6282,
    4995)), 0, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0058 : BasePool := (.node gPool6p43_pool43_part_0056
    gPool6p43_pool43_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0059 : BasePool := (.node gPool6p43_pool43_part_0055
    gPool6p43_pool43_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0060 : BasePool := (.node gPool6p43_pool43_part_0052
    gPool6p43_pool43_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0061 : BasePool := (.node gPool6p43_pool43_part_0045
    gPool6p43_pool43_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0062 : BasePool := (.node gPool6p43_pool43_part_0030
    gPool6p43_pool43_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0063 : BasePool := (.leaf ⟨((2157, 7074, -3690),
    (270, -3885, -7290), (-7974, 1782, -1245)), 0, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0064 : BasePool := (.leaf ⟨((-2835, -7434, 2238),
    (-7530, 3213, 1134), (-1890, -1650, -7875)), 0, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0065 : BasePool := (.node gPool6p43_pool43_part_0063
    gPool6p43_pool43_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0066 : BasePool := (.leaf ⟨((3405, -6966,
    2862), (7290, 3837, 666), (-1890, 2250, 7725)), 0, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0067 : BasePool := (.leaf ⟨((-5715, -1134, -5862),
    (5970, -963, -5634), (90, -8130, 1485)), 0, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0068 : BasePool := (.node gPool6p43_pool43_part_0066
    gPool6p43_pool43_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0069 : BasePool := (.node gPool6p43_pool43_part_0065
    gPool6p43_pool43_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0070 : BasePool := (.leaf ⟨((7395, -2142,
    3006), (-2610, 1725, 7650), (-2610, -7794, 867)), 0, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0071 : BasePool := (.leaf ⟨((-5085, -2082,
    -6174), (2610, 6525, -4350), (5970, -4626, -3357)), 0, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0072 : BasePool := (.node gPool6p43_pool43_part_0070
    gPool6p43_pool43_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0073 : BasePool := (.leaf ⟨((-435,
    4698, 6786), (-7290, -3405, 1890), (3870, -5886, 4323)), 0, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0074 : BasePool := (.leaf ⟨((7415, -280,
    3640), (-3640, 65, 7420), (-280, -8260, -65)), 2, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0075 : BasePool := (.node gPool6p43_pool43_part_0073
    gPool6p43_pool43_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0076 : BasePool := (.node gPool6p43_pool43_part_0072
    gPool6p43_pool43_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0077 : BasePool := (.node gPool6p43_pool43_part_0069
    gPool6p43_pool43_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0078 : BasePool := (.leaf ⟨((3935, 1460, 7120), (-6220,
    4865, 2440), (-3760, -6520, 3415)), 2, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0079 : BasePool := (.leaf ⟨((-2785, 6980, -3440), (3140,
    -2335, -7280), (-7120, -3760, -1865)), 2, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0080 : BasePool := (.node gPool6p43_pool43_part_0078
    gPool6p43_pool43_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0081 : BasePool := (.leaf ⟨((-1827, -6786, 4350), (-6990,
    3555, 2610), (-4014, -3102, -6525)), 0, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0082 : BasePool := (.leaf ⟨((5619, 2142, 5670), (2142,
    6531,
    -4590), (-5670, 4590, 3885)), 0, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0083 : BasePool := (.node gPool6p43_pool43_part_0081
    gPool6p43_pool43_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0084 : BasePool := (.node gPool6p43_pool43_part_0080
    gPool6p43_pool43_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0085 : BasePool := (.leaf ⟨((5517, 3006, -5370), (-5970,
    4365, -3690), (1494, 6342, 5085)), 0, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0086 : BasePool := (.leaf ⟨((6867, 1806, 4230), (4590,
    -2205, -6510), (-294, 7758, -2835)), 0, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0087 : BasePool := (.node gPool6p43_pool43_part_0085
    gPool6p43_pool43_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0088 : BasePool := (.leaf ⟨((4323, -1890, -6786), (-5886,
    3405, -4698), (3870, 7290, 435)), 0, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0089 : BasePool := (.leaf ⟨((4851, 990, 6618), (-6450,
    -1485, 4950), (1782, -8070, -99)), 0, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0090 : BasePool := (.node gPool6p43_pool43_part_0088
    gPool6p43_pool43_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0091 : BasePool := (.node gPool6p43_pool43_part_0087
    gPool6p43_pool43_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0092 : BasePool := (.node gPool6p43_pool43_part_0084
    gPool6p43_pool43_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0093 : BasePool := (.node gPool6p43_pool43_part_0077
    gPool6p43_pool43_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0094 : BasePool := (.leaf ⟨((1827, 1530, -7914), (-1914,
    7965, 1098), (7830, 1590, 2115)),
    0, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0095 : BasePool := (.leaf ⟨((-861, -8190, 702), (-8190,
    915,
    630), (-702, -630, -8211)), 0, 2, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0096 : BasePool := (.node gPool6p43_pool43_part_0094
    gPool6p43_pool43_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0097 : BasePool := (.leaf ⟨((-4995, 2190, -6210), (4158,
    -4995, -5106), (-5106, -6210, 1917)), 0, 2,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0098 : BasePool := (.leaf ⟨((99, 4950, -6618), (-8070,
    1485,
    990), (1782, 6450, 4851)), 0, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0099 : BasePool := (.node gPool6p43_pool43_part_0097
    gPool6p43_pool43_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0100 : BasePool := (.node gPool6p43_pool43_part_0096
    gPool6p43_pool43_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0101 : BasePool := (.leaf ⟨((-6867, 4350, -1494), (3294,
    6525, 3858), (3210, 2610, -7155)), 0, 3,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0102 : BasePool := (.leaf ⟨((-3891, 7290, -162), (-7290,
    -3885, 270), (162, 270, 8259)), 0, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0103 : BasePool := (.node gPool6p43_pool43_part_0101
    gPool6p43_pool43_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0104 : BasePool := (.leaf ⟨((4269, -3042, -6390), (5058,
    6531, 270), (4950, -4050, 5235)), 0, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0105 : BasePool := (.leaf ⟨((483, -5994, 5670), (5670,
    -3885, -4590), (5994, 4158, 3885)), 0, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0106 : BasePool := (.node gPool6p43_pool43_part_0104
    gPool6p43_pool43_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0107 : BasePool := (.node gPool6p43_pool43_part_0103
    gPool6p43_pool43_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0108 : BasePool := (.node gPool6p43_pool43_part_0100
    gPool6p43_pool43_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0109 : BasePool := (.leaf ⟨((-45, -6990, 4410), (-5886,
    3123, 4890), (-5802, -3114, -4995)),
    0, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0110 : BasePool := (.leaf ⟨((333, 5706, 5970), (2730,
    -5715,
    5310), (7794, 1758, -2115)), 0, 4,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0111 : BasePool := (.node gPool6p43_pool43_part_0109
    gPool6p43_pool43_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0112 : BasePool := (.leaf ⟨((6867, 3294, 3210), (4350,
    -6525, -2610), (1494, 3858, -7155)), 0, 4,
    18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0113 : BasePool := (.leaf ⟨((2205, -7758, 1806), (-6510,
    -2835, -4230), (4590, -294, -6867)), 0, 5, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0114 : BasePool := (.node gPool6p43_pool43_part_0112
    gPool6p43_pool43_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0115 : BasePool := (.node gPool6p43_pool43_part_0111
    gPool6p43_pool43_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0116 : BasePool := (.leaf ⟨((-435, 2610, 7830), (7470,
    3459,
    -738), (-3510, 7038, -2541)), 0,
    5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0117 : BasePool := (.leaf ⟨((-3885, 4158, 5994), (4590,
    -3885, 5670), (5670, 5994, -483)), 0, 5, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0118 : BasePool := (.node gPool6p43_pool43_part_0116
    gPool6p43_pool43_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0119 : BasePool := (.leaf ⟨((-1485, 2946, 7578), (7470,
    -2547, 2454), (3210, 7290, -2205)), 0, 5, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0120 : BasePool := (.leaf ⟨((2835, 4230, -6510), (-7530,
    -189, -3402), (-1890, 7098, 3789)), 0, 5, 10,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0121 : BasePool := (.node gPool6p43_pool43_part_0119
    gPool6p43_pool43_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0122 : BasePool := (.node gPool6p43_pool43_part_0118
    gPool6p43_pool43_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0123 : BasePool := (.node gPool6p43_pool43_part_0115
    gPool6p43_pool43_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0124 : BasePool := (.node gPool6p43_pool43_part_0108
    gPool6p43_pool43_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0125 : BasePool := (.node gPool6p43_pool43_part_0093
    gPool6p43_pool43_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0126 : BasePool := (.node gPool6p43_pool43_part_0062
    gPool6p43_pool43_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0127 : BasePool := (.leaf ⟨((1485, 90, -8130), (7050,
    -4131,
    1242), (-4050, -7158, -819)), 0, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0128 : BasePool := (.leaf ⟨((5235, -5886, 2502), (270,
    -3027, -7686),
    (6390, 4950, -1725)), 0, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0129 : BasePool := (.node gPool6p43_pool43_part_0127
    gPool6p43_pool43_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0130 : BasePool := (.leaf ⟨((65, -3640, -7420), (-280,
    7415,
    -3640),
    (8260, 280, -65)), 1, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0131 : BasePool := (.leaf ⟨((3415, 2960, -6920), (2320,
    6815, 4060), (7160,
    -3620, 1985)), 3, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0132 : BasePool := (.node gPool6p43_pool43_part_0130
    gPool6p43_pool43_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0133 : BasePool := (.node gPool6p43_pool43_part_0129
    gPool6p43_pool43_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0134 : BasePool := (.leaf ⟨((-1415, -220, 8140), (8140,
    185,
    1420),
    (-220, 8260, 185)), 3, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0135 : BasePool := (.leaf ⟨((2349, 6282, -4830), (7482,
    -99,
    3510), (2610,
    -5370, -5715)), 0, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0136 : BasePool := (.node gPool6p43_pool43_part_0134
    gPool6p43_pool43_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0137 : BasePool := (.leaf ⟨((4323, -6786, 1890), (3870,
    435,
    -7290), (5886,
    4698, 3405)), 0, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0138 : BasePool := (.leaf ⟨((-3357, 1974, 7290), (6390,
    4995, 1590), (-4026, 6282,
    -3555)), 0, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0139 : BasePool := (.node gPool6p43_pool43_part_0137
    gPool6p43_pool43_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0140 : BasePool := (.node gPool6p43_pool43_part_0136
    gPool6p43_pool43_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0141 : BasePool := (.node gPool6p43_pool43_part_0133
    gPool6p43_pool43_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0142 : BasePool := (.leaf ⟨((-3027, -5886, 4950), (270,
    5235,
    6390), (-7686, 2502, -1725)), 0, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0143 : BasePool := (.leaf ⟨((-1971, 2190, 7722), (270,
    7965,
    -2190),
    (-8022, -270, -1971)), 0, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0144 : BasePool := (.node gPool6p43_pool43_part_0142
    gPool6p43_pool43_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0145 : BasePool := (.leaf ⟨((2157, 270, -7974), (7074,
    -3885, 1782),
    (-3690, -7290, -1245)), 0, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0146 : BasePool := (.leaf ⟨((1347, -90, -8154), (-3654,
    -7395, -522),
    (-7290, 3690, -1245)), 0, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0147 : BasePool := (.node gPool6p43_pool43_part_0145
    gPool6p43_pool43_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0148 : BasePool := (.node gPool6p43_pool43_part_0144
    gPool6p43_pool43_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0149 : BasePool := (.leaf ⟨((-7347, 990, -3654), (-846,
    -8205, -522), (-3690, -90, 7395)), 0, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0150 : BasePool := (.leaf ⟨((99, -4950, 6618), (8070,
    1485,
    990),
    (-1782, 6450, 4851)), 0, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0151 : BasePool := (.node gPool6p43_pool43_part_0149
    gPool6p43_pool43_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0152 : BasePool := (.leaf ⟨((-3837, 666, 7290), (-2250,
    7725, -1890),
    (-6966, -2862, -3405)), 0, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0153 : BasePool := (.leaf ⟨((-8163, -666, -1110), (1110,
    45,
    -8190), (666,
    -8238, 45)), 0, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0154 : BasePool := (.node gPool6p43_pool43_part_0152
    gPool6p43_pool43_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0155 : BasePool := (.node gPool6p43_pool43_part_0151
    gPool6p43_pool43_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0156 : BasePool := (.node gPool6p43_pool43_part_0148
    gPool6p43_pool43_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0157 : BasePool := (.node gPool6p43_pool43_part_0141
    gPool6p43_pool43_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0158 : BasePool := (.leaf ⟨((-3885, -4158, -5994),
    (-4590, -3885, 5670), (-5670, 5994, -483)), 0, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0159 : BasePool := (.leaf ⟨((2835, -3006, -7158),
    (2670, 7533, -2106), (7290, -1590, 3555)), 0, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0160 : BasePool := (.node gPool6p43_pool43_part_0158
    gPool6p43_pool43_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0161 : BasePool := (.leaf ⟨((-1725, 2502, 7686),
    (-6390, -5235, 270), (4950, -5886, 3027)), 0, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0162 : BasePool := (.leaf ⟨((-5565, -4230, -4410),
    (-4410, 6909, -1062), (4230, 1638, -6909)), 0, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0163 : BasePool := (.node gPool6p43_pool43_part_0161
    gPool6p43_pool43_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0164 : BasePool := (.node gPool6p43_pool43_part_0160
    gPool6p43_pool43_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0165 : BasePool := (.leaf ⟨((-6435,
    4830, -1890), (1890, -621, -8022), (-4830, -6678, -621)), 0, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0166 : BasePool := (.leaf ⟨((8211, -630,
    702), (630, -915, -8190), (702, 8190, -861)), 0, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0167 : BasePool := (.node gPool6p43_pool43_part_0165
    gPool6p43_pool43_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0168 : BasePool := (.leaf ⟨((483, -5670,
    -5994), (-5994, 3885, -4158), (5670, 4590, -3885)), 0, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0169 : BasePool := (.leaf ⟨((6525, -1110,
    4950), (4698, 4365, -5214), (-1914, 6930, 4077)), 0, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0170 : BasePool := (.node gPool6p43_pool43_part_0168
    gPool6p43_pool43_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0171 : BasePool := (.node gPool6p43_pool43_part_0167
    gPool6p43_pool43_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0172 : BasePool := (.node gPool6p43_pool43_part_0164
    gPool6p43_pool43_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0173 : BasePool := (.leaf ⟨((-3, 1890, -8046), (5454,
    -6045,
    -1422), (-6210, -5310, -1245)), 0, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0174 : BasePool := (.leaf ⟨((6579, 3690, 3378), (-1110,
    -4365, 6930), (4878, -5970, -2979)), 0, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0175 : BasePool := (.node gPool6p43_pool43_part_0173
    gPool6p43_pool43_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0176 : BasePool := (.leaf ⟨((-435, 7290, -3870), (-4698,
    -3405, -5886), (-6786, 1890, 4323)), 0, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0177 : BasePool := (.leaf ⟨((2157, 3690, 7074), (7974,
    -1245, -1782), (270, 7290, -3885)), 0, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0178 : BasePool := (.node gPool6p43_pool43_part_0176
    gPool6p43_pool43_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0179 : BasePool := (.node gPool6p43_pool43_part_0175
    gPool6p43_pool43_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0180 : BasePool := (.leaf ⟨((-6861, 3798, -2610), (-2502,
    861, 7830), (3870, 7290, 435)), 0, 4, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0181 : BasePool := (.leaf ⟨((-531, 3858, 7290), (-6642,
    4131, -2670), (-4890, -6030, 2835)), 0, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0182 : BasePool := (.node gPool6p43_pool43_part_0180
    gPool6p43_pool43_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0183 : BasePool := (.leaf ⟨((-1485, 7578, -2946), (-3210,
    2205, 7290), (7470, 2454, 2547)), 0, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0184 : BasePool := (.leaf ⟨((4365, 3270, 6210), (-630,
    -7101, 4182), (6990, -2682, -3501)), 0, 5, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0185 : BasePool := (.node gPool6p43_pool43_part_0183
    gPool6p43_pool43_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0186 : BasePool := (.node gPool6p43_pool43_part_0182
    gPool6p43_pool43_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0187 : BasePool := (.node gPool6p43_pool43_part_0179
    gPool6p43_pool43_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0188 : BasePool := (.node gPool6p43_pool43_part_0172
    gPool6p43_pool43_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0189 : BasePool := (.node gPool6p43_pool43_part_0157
    gPool6p43_pool43_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0190 : BasePool := (.leaf ⟨((-3497, 5104, -5480), (-6896,
    -4553, 160), (-2920,
    4640, 6185)), 1, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0191 : BasePool := (.leaf ⟨((7105, 2140, 3640), (-1508,
    -5369, 6100), (3944, -5908,
    -4225)), 1, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0192 : BasePool := (.node gPool6p43_pool43_part_0190
    gPool6p43_pool43_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0193 : BasePool := (.leaf ⟨((1663, 4984, -6380), (3416,
    -6337, -4060), (-7340,
    -1820, -3335)), 1, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0194 : BasePool := (.leaf ⟨((-4865, 5080, -4340), (-5288,
    -6209, -1340), (-4084,
    1988, 6905)), 1, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0195 : BasePool := (.node gPool6p43_pool43_part_0193
    gPool6p43_pool43_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0196 : BasePool := (.node gPool6p43_pool43_part_0192
    gPool6p43_pool43_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0197 : BasePool := (.leaf ⟨((-185, -3380, 7540), (-6292,
    -4831,
    -2320), (5356, -5792, -2465)), 1, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0198 : BasePool := (.leaf ⟨((-2143, -6124, 5120), (-4876,
    -3193,
    -5860), (6320, -4540, -2785)), 1, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0199 : BasePool := (.node gPool6p43_pool43_part_0197
    gPool6p43_pool43_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0200 : BasePool := (.leaf ⟨((-1633, -2044, -7840),
    (-3556,
    7367, -1180), (7280, 3140, -2335)), 1, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0201 : BasePool := (.leaf ⟨((-8095, -160, -1660), (-848,
    -6689,
    4780), (-1436, 4852, 6535)), 1, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0202 : BasePool := (.node gPool6p43_pool43_part_0200
    gPool6p43_pool43_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0203 : BasePool := (.node gPool6p43_pool43_part_0199
    gPool6p43_pool43_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0204 : BasePool := (.node gPool6p43_pool43_part_0196
    gPool6p43_pool43_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0205 : BasePool := (.leaf ⟨((2785, -6320,
    4540), (-4192, -5281, -4780), (6556, -692, -4985)), 1, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0206 : BasePool := (.leaf ⟨((2495, 5060,
    -6040), (7876, -1415, 2068), (232, -6380, -5249)), 1, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0207 : BasePool := (.node gPool6p43_pool43_part_0205
    gPool6p43_pool43_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0208 : BasePool := (.leaf ⟨((-1889,
    2500, 7648), (3748, 7225, -1436), (-7120, 3140, -2785)), 1, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0209 : BasePool := (.leaf ⟨((1351, 1180,
    8068), (7868, -2335, -976), (2140, 7840, -1505)), 1, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0210 : BasePool := (.node gPool6p43_pool43_part_0208
    gPool6p43_pool43_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0211 : BasePool := (.node gPool6p43_pool43_part_0207
    gPool6p43_pool43_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0212 : BasePool := (.leaf ⟨((3583,
    -5480, 5044), (7400, 1985, -3100), (844, 5860, 5767)), 1, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0213 : BasePool := (.leaf ⟨((-2425, 140,
    -7900), (-724, 8225, 368), (7868, 800, -2401)), 1, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0214 : BasePool := (.node gPool6p43_pool43_part_0212
    gPool6p43_pool43_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0215 : BasePool := (.leaf ⟨((-959, 7420,
    -3512), (4988, 3335, 5684), (6520, -1460, -4865)), 1, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0216 : BasePool := (.leaf ⟨((3745, 640, -7340),
    (4144, 6625, 2692), (6092, -4900, 2681)), 1, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0217 : BasePool := (.node gPool6p43_pool43_part_0215
    gPool6p43_pool43_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0218 : BasePool := (.node gPool6p43_pool43_part_0214
    gPool6p43_pool43_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0219 : BasePool := (.node gPool6p43_pool43_part_0211
    gPool6p43_pool43_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0220 : BasePool := (.node gPool6p43_pool43_part_0204
    gPool6p43_pool43_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0221 : BasePool := (.leaf ⟨((2783, -640, -7756), (6160,
    5215, 1780), (4756, -6380, 2233)), 1, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0222 : BasePool := (.leaf ⟨((7105, 2140, 3640), (-3364,
    7175, 2348), (-2552, -3500, 7039)), 1, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0223 : BasePool := (.node gPool6p43_pool43_part_0221
    gPool6p43_pool43_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0224 : BasePool := (.leaf ⟨((-7615, 1340, -2920), (-2876,
    505, 7732), (1432, 8140, 1)), 1, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0225 : BasePool := (.leaf ⟨((2689, 3160, -7148), (-3352,
    7295, 1964), (7060, 2260, 3655)), 1, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0226 : BasePool := (.node gPool6p43_pool43_part_0224
    gPool6p43_pool43_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0227 : BasePool := (.node gPool6p43_pool43_part_0223
    gPool6p43_pool43_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0228 : BasePool := (.leaf ⟨((-4183, -3760, 6056), (-7120,
    1865, -3760), (344, -7120, -4183)), 1, 2, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0229 : BasePool := (.leaf ⟨((-2881, -1540, 7592), (7108,
    2695, 3244), (-3080, 7660, 385)), 1, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0230 : BasePool := (.node gPool6p43_pool43_part_0228
    gPool6p43_pool43_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0231 : BasePool := (.leaf ⟨((-1207, 80, -8176), (-7760,
    -2615, 1120), (-2576, 7840, 457)), 1, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0232 : BasePool := (.leaf ⟨((-4417, 6020, -3544), (1340,
    -3385, -7420), (-6856, -4540, 833)), 1, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0233 : BasePool := (.node gPool6p43_pool43_part_0231
    gPool6p43_pool43_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0234 : BasePool := (.node gPool6p43_pool43_part_0230
    gPool6p43_pool43_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0235 : BasePool := (.node gPool6p43_pool43_part_0227
    gPool6p43_pool43_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0236 : BasePool := (.leaf ⟨((6185, -1960, 5120), (-3416,
    -7415, 1288), (4288, -3080,
    -6359)), 1, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0237 : BasePool := (.leaf ⟨((-641, 8200, -812), (-5912,
    -1025, -5684), (-5740, 140,
    5945)), 1, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0238 : BasePool := (.node gPool6p43_pool43_part_0236
    gPool6p43_pool43_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0239 : BasePool := (.leaf ⟨((3745, -7340, 640), (5684,
    3335,
    4988), (-4688, -1820,
    6559)), 1, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0240 : BasePool := (.leaf ⟨((4865, 1460, -6520), (5684,
    3335, 4988), (3512, -7420, 959)),
    1, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0241 : BasePool := (.node gPool6p43_pool43_part_0239
    gPool6p43_pool43_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0242 : BasePool := (.node gPool6p43_pool43_part_0238
    gPool6p43_pool43_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0243 : BasePool := (.leaf ⟨((-3935, 5440, -4820), (7024,
    4255, -932), (1868,
    -4540, -6649)), 1, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0244 : BasePool := (.leaf ⟨((-1865, 3760, 7120), (-1616,
    6985, -4112), (-7888,
    -2320, -841)), 1, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0245 : BasePool := (.node gPool6p43_pool43_part_0243
    gPool6p43_pool43_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0246 : BasePool := (.leaf ⟨((5953, -4760, 3196), (4760,
    1535, -6580), (3196,
    6580, 3847)), 1, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0247 : BasePool := (.leaf ⟨((-1567, -7900, 1856), (-8060,
    1735, 580), (-944, -1700,
    -8033)), 1, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0248 : BasePool := (.node gPool6p43_pool43_part_0246
    gPool6p43_pool43_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0249 : BasePool := (.node gPool6p43_pool43_part_0245
    gPool6p43_pool43_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0250 : BasePool := (.node gPool6p43_pool43_part_0242
    gPool6p43_pool43_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0251 : BasePool := (.node gPool6p43_pool43_part_0235
    gPool6p43_pool43_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0252 : BasePool := (.node gPool6p43_pool43_part_0220
    gPool6p43_pool43_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0253 : BasePool := (.node gPool6p43_pool43_part_0189
    gPool6p43_pool43_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0254 : BasePool := (.node gPool6p43_pool43_part_0126
    gPool6p43_pool43_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0255 : BasePool := (.leaf ⟨((-3655, -2260, -7060),
    (-1964,
    -7295, 3352), (-7148, 3160, 2689)), 1, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0256 : BasePool := (.leaf ⟨((5855, -3760, 4460), (-5216,
    -545, 6388), (-2612, -7340, -2759)), 1, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0257 : BasePool := (.node gPool6p43_pool43_part_0255
    gPool6p43_pool43_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0258 : BasePool := (.leaf ⟨((-503, 904, 8200), (-5704,
    5897,
    -1000), (-5960, -5720, 265)), 1, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0259 : BasePool := (.leaf ⟨((-2785, -3520, -6940), (5008,
    4831, -4460), (5956, -5708, 505)), 1, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0260 : BasePool := (.node gPool6p43_pool43_part_0258
    gPool6p43_pool43_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0261 : BasePool := (.node gPool6p43_pool43_part_0257
    gPool6p43_pool43_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0262 : BasePool := (.leaf ⟨((5641, -1688, 5800), (2920,
    -6185, -4640), (5288, 5216, -3625)), 1, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0263 : BasePool := (.leaf ⟨((3463, -5684, 4900), (-5684,
    1537, 5800), (-4900, -5800, -3265)), 1, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0264 : BasePool := (.node gPool6p43_pool43_part_0262
    gPool6p43_pool43_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0265 : BasePool := (.leaf ⟨((2615, -5536, 5552), (-4640,
    3625, 5800), (-6320, -4952, -1961)), 1, 5, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0266 : BasePool := (.leaf ⟨((-6265, 4508, -2956), (1180,
    5569, 5992), (5260, 4120, -4865)), 1, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0267 : BasePool := (.node gPool6p43_pool43_part_0265
    gPool6p43_pool43_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0268 : BasePool := (.node gPool6p43_pool43_part_0264
    gPool6p43_pool43_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0269 : BasePool := (.node gPool6p43_pool43_part_0261
    gPool6p43_pool43_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0270 : BasePool := (.leaf ⟨((-1145, -692, -8156), (-8140,
    -769, 1208), (-860, 8200, -575)),
    1, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0271 : BasePool := (.leaf ⟨((-6905, -2612, -3716),
    (-2260,
    7841, -1312), (3940, -80, -7265)), 1, 5,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0272 : BasePool := (.node gPool6p43_pool43_part_0270
    gPool6p43_pool43_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0273 : BasePool := (.leaf ⟨((2825, -6952, 3464), (7400,
    1289, -3448), (2360, 4280, 6665)), 1, 5,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0274 : BasePool := (.leaf ⟨((-4345, 7028, -196), (-5740,
    -3679, -4672), (-4060, -2320, 6815)), 1, 5, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0275 : BasePool := (.node gPool6p43_pool43_part_0273
    gPool6p43_pool43_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0276 : BasePool := (.node gPool6p43_pool43_part_0272
    gPool6p43_pool43_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0277 : BasePool := (.leaf ⟨((1505, -976, -8068), (7840,
    2335, 1180), (2140, -7868, 1351)),
    1, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0278 : BasePool := (.leaf ⟨((185, 1820, 8060), (-1820,
    7873,
    -1736), (-8060, -1736, 577)), 1, 5,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0279 : BasePool := (.node gPool6p43_pool43_part_0277
    gPool6p43_pool43_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0280 : BasePool := (.leaf ⟨((-6815, 3364, -3248), (-4540,
    -3385, 6020), (1120, 6748, 4639)), 1,
    5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0281 : BasePool := (.leaf ⟨((-1495, -2176, 7832), (5440,
    -6185, -680), (6040, 5032, 2551)), 1, 5, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0282 : BasePool := (.node gPool6p43_pool43_part_0280
    gPool6p43_pool43_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0283 : BasePool := (.node gPool6p43_pool43_part_0279
    gPool6p43_pool43_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0284 : BasePool := (.node gPool6p43_pool43_part_0276
    gPool6p43_pool43_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0285 : BasePool := (.node gPool6p43_pool43_part_0269
    gPool6p43_pool43_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0286 : BasePool := (.leaf ⟨((-6625, 4304, -2428), (-4640,
    -6815, 580),
    (-1700, 1828, 7879)), 1, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0287 : BasePool := (.leaf ⟨((-2335, -3328, 7196), (7280,
    -3871, 572), (3140,
    6500, 4025)), 1, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0288 : BasePool := (.node gPool6p43_pool43_part_0286
    gPool6p43_pool43_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0289 : BasePool := (.leaf ⟨((6905, -4276, 1532), (-4460,
    -5855, 3760), (-860,
    -3968, -7199)), 1, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0290 : BasePool := (.leaf ⟨((-7945, 872, -2104), (1960,
    -1271, -7928), (-1160,
    -8120, 1015)), 1, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0291 : BasePool := (.node gPool6p43_pool43_part_0289
    gPool6p43_pool43_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0292 : BasePool := (.node gPool6p43_pool43_part_0288
    gPool6p43_pool43_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0293 : BasePool := (.leaf ⟨((-65, 2044, 8008), (-1540,
    7865,
    -2020), (-8120, -1508, 319)), 1, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0294 : BasePool := (.leaf ⟨((-6185, -1688, -5216),
    (-2920,
    -5641,
    5288), (-4640, 5800, 3625)), 1, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0295 : BasePool := (.node gPool6p43_pool43_part_0293
    gPool6p43_pool43_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0296 : BasePool := (.leaf ⟨((265, 1336, 8152), (-7160,
    4105,
    -440), (-4120, -7048, 1289)), 1, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0297 : BasePool := (.leaf ⟨((1375, 7216, -3788), (-4640,
    -2465,
    -6380), (-6700, 3188, 3641)), 1, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0298 : BasePool := (.node gPool6p43_pool43_part_0296
    gPool6p43_pool43_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0299 : BasePool := (.node gPool6p43_pool43_part_0295
    gPool6p43_pool43_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0300 : BasePool := (.node gPool6p43_pool43_part_0292
    gPool6p43_pool43_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0301 : BasePool := (.leaf ⟨((-2695, -3364,
    7052), (-3740, 7105, 1960), (-6860, -2552, -3839)), 1, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0302 : BasePool := (.leaf ⟨((-2015, -500,
    -8000), (-6700, -4423, 1964), (-4400, 6964, 673)), 1, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0303 : BasePool := (.node gPool6p43_pool43_part_0301
    gPool6p43_pool43_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0304 : BasePool := (.leaf ⟨((6905, 1796,
    4172), (-4540, 2495, 6440), (140, -7672, 3071)), 1, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0305 : BasePool := (.leaf ⟨((6985, -4400, 400),
    (-3280, -4663, 5984), (-2960, -5216, -5687)), 1, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0306 : BasePool := (.node gPool6p43_pool43_part_0304
    gPool6p43_pool43_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0307 : BasePool := (.node gPool6p43_pool43_part_0303
    gPool6p43_pool43_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0308 : BasePool := (.leaf ⟨((5335,
    640, 6280), (-3520, 7127, 2264), (-5240, -4136, 4873)), 1, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0309 : BasePool := (.leaf ⟨((4255, -7004,
    1072), (4540, 3655, 5860), (-5440, -2428, 5729)), 1, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0310 : BasePool := (.node gPool6p43_pool43_part_0308
    gPool6p43_pool43_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0311 : BasePool := (.leaf ⟨((-7895,
    -1856, -1592), (640, 3625, -7400), (2360, -7192, -3319)), 1, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0312 : BasePool := (.leaf ⟨((-3455,
    -6440, 3860), (-2488, 4991, 6100), (-7084, 1388, -4025)), 2, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0313 : BasePool := (.node gPool6p43_pool43_part_0311
    gPool6p43_pool43_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0314 : BasePool := (.node gPool6p43_pool43_part_0310
    gPool6p43_pool43_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0315 : BasePool := (.node gPool6p43_pool43_part_0307
    gPool6p43_pool43_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0316 : BasePool := (.node gPool6p43_pool43_part_0300
    gPool6p43_pool43_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0317 : BasePool := (.node gPool6p43_pool43_part_0285
    gPool6p43_pool43_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0318 : BasePool := (.leaf ⟨((185, -1420, 8140), (-5132,
    -6401, -1000), (6476, -5032,
    -1025)), 2, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0319 : BasePool := (.leaf ⟨((4417, 4456, -5380), (5656,
    -6017, -340), (-4100, -3500,
    -6265)), 2, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0320 : BasePool := (.node gPool6p43_pool43_part_0318
    gPool6p43_pool43_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0321 : BasePool := (.leaf ⟨((-5249, -4232, -4780), (5800,
    -575, -5860), (2668,
    -7076, 3335)), 2, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0322 : BasePool := (.leaf ⟨((505, -4460, -6940), (-5708,
    4831, -3520), (5956, 5008,
    -2785)), 2, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0323 : BasePool := (.node gPool6p43_pool43_part_0321
    gPool6p43_pool43_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0324 : BasePool := (.node gPool6p43_pool43_part_0320
    gPool6p43_pool43_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0325 : BasePool := (.leaf ⟨((1735, 580, 8060), (7108,
    -4031,
    -1240),
    (3844, 7192, -1345)), 2, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0326 : BasePool := (.leaf ⟨((-3871, -3328, -6500),
    (-7280,
    2335, 3140), (572,
    7196, -4025)), 2, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0327 : BasePool := (.node gPool6p43_pool43_part_0325
    gPool6p43_pool43_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0328 : BasePool := (.leaf ⟨((-6583, 1856, -4640), (4544,
    5417, -4280),
    (2080, -5960, -5335)), 2, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0329 : BasePool := (.leaf ⟨((2815, -7160, 3020), (-776,
    -3455, -7468),
    (7732, 2260, -1849)), 2, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0330 : BasePool := (.node gPool6p43_pool43_part_0328
    gPool6p43_pool43_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0331 : BasePool := (.node gPool6p43_pool43_part_0327
    gPool6p43_pool43_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0332 : BasePool := (.node gPool6p43_pool43_part_0324
    gPool6p43_pool43_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0333 : BasePool := (.leaf ⟨((-1735, 7340, -3380),
    (6796, -545, -4672), (-4372, -3760, -5921)), 2, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0334 : BasePool := (.leaf ⟨((-3913, 7280, 16), (-3440,
    -1865, 7280), (6416, 3440, 3913)), 2, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0335 : BasePool := (.node gPool6p43_pool43_part_0333
    gPool6p43_pool43_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0336 : BasePool := (.leaf ⟨((1799, 2300, 7732), (7268,
    2975, -2576), (-3500, 7360, -1375)), 2, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0337 : BasePool := (.leaf ⟨((1849, -3020, -7468), (-7732,
    -2815, -776), (-2260, 7160, -3455)), 2, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0338 : BasePool := (.node gPool6p43_pool43_part_0336
    gPool6p43_pool43_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0339 : BasePool := (.node gPool6p43_pool43_part_0335
    gPool6p43_pool43_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0340 : BasePool := (.leaf ⟨((-991, 5120,
    6412), (-5488, -5215, 3316), (6100, -3860, 4025)), 2, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0341 : BasePool := (.leaf ⟨((6265, 340, -5380),
    (4916, -3745, 5488), (-2212, -7360, -3041)), 2, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0342 : BasePool := (.node gPool6p43_pool43_part_0340
    gPool6p43_pool43_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0343 : BasePool := (.leaf ⟨((-2311, 7580,
    -2348), (1348, 2785, 7664), (7820, 1760, -2015)), 2, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0344 : BasePool := (.leaf ⟨((-1505, -8060,
    1040), (5668, -1799, -5740), (5824, -332, 5855)), 2, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0345 : BasePool := (.node gPool6p43_pool43_part_0343
    gPool6p43_pool43_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0346 : BasePool := (.node gPool6p43_pool43_part_0342
    gPool6p43_pool43_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0347 : BasePool := (.node gPool6p43_pool43_part_0339
    gPool6p43_pool43_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0348 : BasePool := (.node gPool6p43_pool43_part_0332
    gPool6p43_pool43_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0349 : BasePool := (.leaf ⟨((-5129, -728, 6440), (-6440,
    1495, -4960), (-728, -8096, -1495)), 2, 4, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0350 : BasePool := (.leaf ⟨((1345, 1240, 8060), (-7192,
    4031, 580), (-3844, -7108, 1735)), 2, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0351 : BasePool := (.node gPool6p43_pool43_part_0349
    gPool6p43_pool43_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0352 : BasePool := (.leaf ⟨((7039, -2552, 3500), (-3640,
    -7105, 2140), (2348, -3364, -7175)), 2, 4, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0353 : BasePool := (.leaf ⟨((-3655, -5860, 4540), (-2428,
    5729, 5440), (-7004, 1072, -4255)), 2, 4, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0354 : BasePool := (.node gPool6p43_pool43_part_0352
    gPool6p43_pool43_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0355 : BasePool := (.node gPool6p43_pool43_part_0351
    gPool6p43_pool43_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0356 : BasePool := (.leaf ⟨((2465, -2668, -7424), (7820,
    -199, 2668), (-1040, -7820, 2465)),
    2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0357 : BasePool := (.leaf ⟨((4295, 5732, -4124), (-3940,
    5951, 4168), (5860, -200, 5825)), 2, 5, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0358 : BasePool := (.node gPool6p43_pool43_part_0356
    gPool6p43_pool43_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0359 : BasePool := (.leaf ⟨((-3335, -2948, -6964), (580,
    7489, -3448), (7540, -1880, -2815)), 2, 5,
    5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0360 : BasePool := (.leaf ⟨((385, 3244, 7592), (7660,
    2695,
    -1540), (-3080, 7108, -2881)), 2, 5, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0361 : BasePool := (.node gPool6p43_pool43_part_0359
    gPool6p43_pool43_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0362 : BasePool := (.node gPool6p43_pool43_part_0358
    gPool6p43_pool43_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0363 : BasePool := (.node gPool6p43_pool43_part_0355
    gPool6p43_pool43_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0364 : BasePool := (.leaf ⟨((2335, -1856, -7708), (-3760,
    6815, -2780), (6980, 4292,
    1081)), 2, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0365 : BasePool := (.leaf ⟨((-1495, -8128, -104), (5440,
    -1079, 6128), (-6040, 1040,
    5545)), 2, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0366 : BasePool := (.node gPool6p43_pool43_part_0364
    gPool6p43_pool43_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0367 : BasePool := (.leaf ⟨((4985, -6100, 2500), (3020,
    -673, -7664), (5860, 5536,
    1823)), 2, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0368 : BasePool := (.leaf ⟨((-185, 220, -8260), (-6020,
    -5663, -16), (-5660, 6016, 287)),
    2, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0369 : BasePool := (.node gPool6p43_pool43_part_0367
    gPool6p43_pool43_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0370 : BasePool := (.node gPool6p43_pool43_part_0366
    gPool6p43_pool43_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0371 : BasePool := (.leaf ⟨((-2495, 424, 7868), (6440,
    4865,
    1780), (-4540, 6668,
    -1799)), 2, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0372 : BasePool := (.leaf ⟨((5695, 1828, -5704), (5860,
    -71,
    5828), (1240, -8060, -1345)),
    2, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0373 : BasePool := (.node gPool6p43_pool43_part_0371
    gPool6p43_pool43_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0374 : BasePool := (.leaf ⟨((3385, 2092, 7244), (3380,
    -7519, 592), (6740, 2720, -3935)),
    2, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0375 : BasePool := (.leaf ⟨((-2335, 5648, -5564), (-6880,
    1439, 4348), (3940, 5860, 4295)), 2, 6,
    16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0376 : BasePool := (.node gPool6p43_pool43_part_0374
    gPool6p43_pool43_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0377 : BasePool := (.node gPool6p43_pool43_part_0373
    gPool6p43_pool43_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0378 : BasePool := (.node gPool6p43_pool43_part_0370
    gPool6p43_pool43_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0379 : BasePool := (.node gPool6p43_pool43_part_0363
    gPool6p43_pool43_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0380 : BasePool := (.node gPool6p43_pool43_part_0348
    gPool6p43_pool43_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0381 : BasePool := (.node gPool6p43_pool43_part_0317
    gPool6p43_pool43_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0382 : BasePool := (.leaf ⟨((-1415, -5060, 6380), (220,
    -6497, -5104), (8140, -704, 1247)), 2, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0383 : BasePool := (.leaf ⟨((223, -2836, -7760), (-6836,
    -4423,
    1420), (-4640, 6380, -2465)), 3, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0384 : BasePool := (.node gPool6p43_pool43_part_0382
    gPool6p43_pool43_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0385 : BasePool := (.leaf ⟨((-7511, 3152, -1400), (-2320,
    -2135, 7640), (2552, 7336, 2825)), 3, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0386 : BasePool := (.leaf ⟨((3905, -7160, 1340), (7192,
    4031,
    580), (-1156, 892, 8135)), 3, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0387 : BasePool := (.node gPool6p43_pool43_part_0385
    gPool6p43_pool43_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0388 : BasePool := (.node gPool6p43_pool43_part_0384
    gPool6p43_pool43_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0389 : BasePool := (.leaf ⟨((-6625, 4900, -640), (2692,
    2681, -7340), (-4144, -6092, -3745)), 3, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0390 : BasePool := (.leaf ⟨((-6143, 4376, -3380), (-1576,
    3457, 7340), (5300, 6100, -1735)), 3, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0391 : BasePool := (.node gPool6p43_pool43_part_0389
    gPool6p43_pool43_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0392 : BasePool := (.leaf ⟨((199, -2668, -7820), (-7820,
    2465, -1040), (2668, 7424, -2465)), 3, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0393 : BasePool := (.leaf ⟨((5249, 232, 6380), (6040,
    2495,
    -5060), (-2068, 7876, 1415)), 3, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0394 : BasePool := (.node gPool6p43_pool43_part_0392
    gPool6p43_pool43_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0395 : BasePool := (.node gPool6p43_pool43_part_0391
    gPool6p43_pool43_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0396 : BasePool := (.node gPool6p43_pool43_part_0388
    gPool6p43_pool43_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0397 : BasePool := (.leaf ⟨((-3839, -4852,
    -5480), (-5300, -2425, 5860), (-5048, 6236, -1985)), 3, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0398 : BasePool := (.leaf ⟨((2047, 2696,
    7540), (5704, -5953, 580), (5620, 5060, -3335)), 3, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0399 : BasePool := (.node gPool6p43_pool43_part_0397
    gPool6p43_pool43_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0400 : BasePool := (.leaf ⟨((-2759, -412,
    7780), (1660, -8095, 160), (7612, 1616, 2785)), 3, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0401 : BasePool := (.leaf ⟨((-7615, 580, -3160),
    (1532, 7801, -2260), (2824, -2668, -7295)), 3, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0402 : BasePool := (.node gPool6p43_pool43_part_0400
    gPool6p43_pool43_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0403 : BasePool := (.node gPool6p43_pool43_part_0399
    gPool6p43_pool43_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0404 : BasePool := (.leaf ⟨((-641,
    5912, 5740), (8200, 1025, -140), (-812, 5684, -5945)), 3, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0405 : BasePool := (.leaf ⟨((-4103, 2300,
    6796), (-3940, -7265, 80), (5996, -3200, 4703)), 3, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0406 : BasePool := (.node gPool6p43_pool43_part_0404
    gPool6p43_pool43_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0407 : BasePool := (.leaf ⟨((-3193, 4540,
    -6124), (-5860, 2785, 5120), (4876, 6320, 2143)), 3, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0408 : BasePool := (.leaf ⟨((4345, -5740, 4060),
    (2156, -3455, -7192), (6692, 4840, -319)), 3, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0409 : BasePool := (.node gPool6p43_pool43_part_0407
    gPool6p43_pool43_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0410 : BasePool := (.node gPool6p43_pool43_part_0406
    gPool6p43_pool43_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0411 : BasePool := (.node gPool6p43_pool43_part_0403
    gPool6p43_pool43_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0412 : BasePool := (.node gPool6p43_pool43_part_0396
    gPool6p43_pool43_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0413 : BasePool := (.leaf ⟨((-2825, 7640, -1400), (-7336,
    -2135, 3152), (2552, 2320, 7511)), 3, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0414 : BasePool := (.leaf ⟨((-2687, -4780, 6184), (20,
    6535,
    5060), (-7816, 1660, -2113)), 3, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0415 : BasePool := (.node gPool6p43_pool43_part_0413
    gPool6p43_pool43_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0416 : BasePool := (.leaf ⟨((-5417, 5960, -1856), (4280,
    5335, 4640), (4544, 2080, -6583)), 3, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0417 : BasePool := (.leaf ⟨((575,
    -2360, -7900), (-7064, -4225, 748), (-4252, 6700, -2311)), 3, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0418 : BasePool := (.node gPool6p43_pool43_part_0416
    gPool6p43_pool43_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0419 : BasePool := (.node gPool6p43_pool43_part_0415
    gPool6p43_pool43_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0420 : BasePool := (.leaf ⟨((7295, -440, 3860), (-3704,
    -3265, 6628), (1172, -7580, -3079)), 3, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0421 : BasePool := (.leaf ⟨((1081, 2780, 7708), (-4292,
    6815, -1856), (-6980, -3760, 2335)), 3, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0422 : BasePool := (.node gPool6p43_pool43_part_0420
    gPool6p43_pool43_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0423 : BasePool := (.leaf ⟨((4609, 5720, -3788), (-6712,
    2815, -3916), (-1420, 5260, 6215)), 3, 2, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0424 : BasePool := (.leaf ⟨((-5033, -1960, 6256), (-3160,
    -6185, -4480), (5744, -5120, 3017)), 3, 2, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0425 : BasePool := (.node gPool6p43_pool43_part_0423
    gPool6p43_pool43_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0426 : BasePool := (.node gPool6p43_pool43_part_0422
    gPool6p43_pool43_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0427 : BasePool := (.node gPool6p43_pool43_part_0419
    gPool6p43_pool43_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0428 : BasePool := (.leaf ⟨((967, 3860, -7244), (-7540,
    -2465, -2320), (-3244, 6880,
    3233)), 3, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0429 : BasePool := (.leaf ⟨((2297, -1460, -7804), (6740,
    -3935, 2720), (-4196, -7120,
    97)), 3, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0430 : BasePool := (.node gPool6p43_pool43_part_0428
    gPool6p43_pool43_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0431 : BasePool := (.leaf ⟨((991, -3520, -7412), (-7888,
    -2465, 116), (-2260, 7060,
    -3655)), 3, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0432 : BasePool := (.leaf ⟨((-7615, -1340, -2920), (2876,
    505, -7732), (1432, -8140, 1)),
    3, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0433 : BasePool := (.node gPool6p43_pool43_part_0431
    gPool6p43_pool43_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0434 : BasePool := (.node gPool6p43_pool43_part_0430
    gPool6p43_pool43_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0435 : BasePool := (.leaf ⟨((-127, -2540, -7864), (20,
    -7865, 2540), (-8264, 20,
    127)), 3, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0436 : BasePool := (.leaf ⟨((-553, -7640, 3104), (5080,
    2135, 6160), (-6496, 2320, 4553)),
    3, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0437 : BasePool := (.node gPool6p43_pool43_part_0435
    gPool6p43_pool43_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0438 : BasePool := (.leaf ⟨((2785, 3140, 7120), (-1436,
    -7225, 3748), (7648, -2500,
    -1889)), 3, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0439 : BasePool := (.leaf ⟨((5975, 3640, 4400), (-2744,
    7415, -2408), (-5008, 280, 6569)),
    3, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0440 : BasePool := (.node gPool6p43_pool43_part_0438
    gPool6p43_pool43_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0441 : BasePool := (.node gPool6p43_pool43_part_0437
    gPool6p43_pool43_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0442 : BasePool := (.node gPool6p43_pool43_part_0434
    gPool6p43_pool43_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0443 : BasePool := (.node gPool6p43_pool43_part_0427
    gPool6p43_pool43_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0444 : BasePool := (.node gPool6p43_pool43_part_0412
    gPool6p43_pool43_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0445 : BasePool := (.leaf ⟨((-6905, 860, -4460), (-3676,
    -5825, 4568), (-2668, 5800, 5249)), 3, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0446 : BasePool := (.leaf ⟨((-3487, -4640, -5884), (2960,
    -6815, 3620), (-6884, -580, 4537)), 3, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0447 : BasePool := (.node gPool6p43_pool43_part_0445
    gPool6p43_pool43_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0448 : BasePool := (.leaf ⟨((-2551, 6040, -5032),
    (7832, 1495, -2176), (-680, -5440, -6185)), 3, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0449 : BasePool := (.leaf ⟨((-2311, 748, -7900), (6700,
    -4225, -2360), (-4252, -7064, 575)), 3, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0450 : BasePool := (.node gPool6p43_pool43_part_0448
    gPool6p43_pool43_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0451 : BasePool := (.node gPool6p43_pool43_part_0447
    gPool6p43_pool43_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0452 : BasePool := (.leaf ⟨((-4673, -2236,
    -6440), (5764, 2873, -5180), (3640, -7420, -65)), 3, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0453 : BasePool := (.leaf ⟨((-3455, 6440, -3860),
    (2488, 4991, 6100), (7084, 1388, -4025)), 3, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0454 : BasePool := (.node gPool6p43_pool43_part_0452
    gPool6p43_pool43_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0455 : BasePool := (.leaf ⟨((-2825, 1400, -7640),
    (2552, -7511, -2320), (-7336, -3152, 2135)), 3, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0456 : BasePool := (.leaf ⟨((-2615, -6880, 3760),
    (-4768, -1751, -6520), (6224, -4232, -3415)), 3, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0457 : BasePool := (.node gPool6p43_pool43_part_0455
    gPool6p43_pool43_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0458 : BasePool := (.node gPool6p43_pool43_part_0454
    gPool6p43_pool43_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0459 : BasePool := (.node gPool6p43_pool43_part_0451
    gPool6p43_pool43_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0460 : BasePool := (.leaf ⟨((-5569, -4508, -4120), (1180,
    -6265, 5260), (-5992, 2956, 4865)), 3, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0461 : BasePool := (.leaf ⟨((-967, -7244, 3860), (-3244,
    -3233, -6880), (7540, -2320, -2465)), 3, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0462 : BasePool := (.node gPool6p43_pool43_part_0460
    gPool6p43_pool43_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0463 : BasePool := (.leaf ⟨((-2825, 2552, 7336), (-1400,
    7511, -3152), (-7640, -2320, -2135)), 3, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0464 : BasePool := (.leaf ⟨((2465, 2668, 7424), (-7820,
    -199, 2668), (1040, -7820, 2465)), 3, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0465 : BasePool := (.node gPool6p43_pool43_part_0463
    gPool6p43_pool43_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0466 : BasePool := (.node gPool6p43_pool43_part_0462
    gPool6p43_pool43_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0467 : BasePool := (.leaf ⟨((-3335, -4780, 5860), (7540,
    -2593, 2176), (580, 6224, 5407)), 3, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0468 : BasePool := (.leaf ⟨((-2345, 6968, -3776), (-3640,
    2551, 6968), (7040, 3640, 2345)), 3, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0469 : BasePool := (.node gPool6p43_pool43_part_0467
    gPool6p43_pool43_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0470 : BasePool := (.leaf ⟨((3385, 1340, 7420), (6020,
    4417,
    -3544), (-4540, 6856, 833)), 3, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0471 : BasePool := (.leaf ⟨((7225, -2428, 3196), (-2500,
    -7871, -328), (3140, -680, -7615)), 3, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0472 : BasePool := (.node gPool6p43_pool43_part_0470
    gPool6p43_pool43_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0473 : BasePool := (.node gPool6p43_pool43_part_0469
    gPool6p43_pool43_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0474 : BasePool := (.node gPool6p43_pool43_part_0466
    gPool6p43_pool43_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0475 : BasePool := (.node gPool6p43_pool43_part_0459
    gPool6p43_pool43_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0476 : BasePool := (.leaf ⟨((1705, -7984, 1288), (6160,
    2135, 5080), (-5240, -88,
    6391)), 3, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0477 : BasePool := (.leaf ⟨((3745, -6256, 3892), (-7360,
    -2975, 2300), (-340, -4508,
    -6919)), 3, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0478 : BasePool := (.node gPool6p43_pool43_part_0476
    gPool6p43_pool43_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0479 : BasePool := (.leaf ⟨((-7105, 4168, -676), (1160,
    3199, 7532), (4060, 6380,
    -3335)), 3, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0480 : BasePool := (.leaf ⟨((4105, 3944, 5992), (6440,
    1015,
    -5080), (-3160, 7192,
    -2569)), 3, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0481 : BasePool := (.node gPool6p43_pool43_part_0479
    gPool6p43_pool43_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0482 : BasePool := (.node gPool6p43_pool43_part_0478
    gPool6p43_pool43_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0483 : BasePool := (.leaf ⟨((3415, -2320, -7160), (-3760,
    -7337, 584),
    (-6520, 3016, -4087)), 3, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0484 : BasePool := (.leaf ⟨((2615, 4768, 6224), (-6880,
    -1751, 4232), (3760,
    -6520, 3415)), 3, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0485 : BasePool := (.node gPool6p43_pool43_part_0483
    gPool6p43_pool43_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0486 : BasePool := (.leaf ⟨((2135, 6160, -5080), (2320,
    4553, 6496), (7640,
    -3104, -553)), 3, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0487 : BasePool := (.leaf ⟨((-3655, -6044, 4292), (-5860,
    -575, -5800), (4540,
    -5608, -4031)), 3, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0488 : BasePool := (.node gPool6p43_pool43_part_0486
    gPool6p43_pool43_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0489 : BasePool := (.node gPool6p43_pool43_part_0485
    gPool6p43_pool43_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0490 : BasePool := (.node gPool6p43_pool43_part_0482
    gPool6p43_pool43_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0491 : BasePool := (.leaf ⟨((-3265, -1700, 7400), (7580,
    -263, 3284), (-440, 8084, 1663)), 3, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0492 : BasePool := (.leaf ⟨((1985, 4060, 6920), (7900,
    -2233,
    -956), (1400, 6844, -4417)), 3, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0493 : BasePool := (.node gPool6p43_pool43_part_0491
    gPool6p43_pool43_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0494 : BasePool := (.leaf ⟨((5575, 3668, 4876), (6100,
    -3199,
    -4568), (-140, 6680, -4865)), 3, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0495 : BasePool := (.leaf ⟨((2465, 7540, -2320), (-3860,
    -967,
    -7244), (-6880, 3244, 3233)), 3, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0496 : BasePool := (.node gPool6p43_pool43_part_0494
    gPool6p43_pool43_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0497 : BasePool := (.node gPool6p43_pool43_part_0493
    gPool6p43_pool43_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0498 : BasePool := (.leaf ⟨((3385, 5132, 5524), (20,
    6049, -5632), (-7540, 2320, 2465)), 3, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0499 : BasePool := (.leaf ⟨((6313, -3016, 4400), (-3784,
    -7337, 400), (3760, -2320, -6985)), 4, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0500 : BasePool := (.node gPool6p43_pool43_part_0498
    gPool6p43_pool43_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0501 : BasePool := (.leaf ⟨((-2695, 1540, 7660), (7108,
    -2881, 3080), (3244, 7592, -385)), 4, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0502 : BasePool := (.leaf ⟨((-7585, 1420, -2960), (2708,
    6919,
    -3620), (1856, -4292, -6815)), 4, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0503 : BasePool := (.node gPool6p43_pool43_part_0501
    gPool6p43_pool43_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0504 : BasePool := (.node gPool6p43_pool43_part_0500
    gPool6p43_pool43_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0505 : BasePool := (.node gPool6p43_pool43_part_0497
    gPool6p43_pool43_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0506 : BasePool := (.node gPool6p43_pool43_part_0490
    gPool6p43_pool43_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0507 : BasePool := (.node gPool6p43_pool43_part_0475
    gPool6p43_pool43_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0508 : BasePool := (.node gPool6p43_pool43_part_0444
    gPool6p43_pool43_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0509 : BasePool := (.node gPool6p43_pool43_part_0381
    gPool6p43_pool43_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43_part_0510 : BasePool := (.node gPool6p43_pool43_part_0254
    gPool6p43_pool43_part_0509)

/-- Generated certificate root. -/
noncomputable def pool43 : BasePool := gPool6p43_pool43_part_0510

theorem pool43_ok : poolValid 19 29 dirs19 dirs29 pool43 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
