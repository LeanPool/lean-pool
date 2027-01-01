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
noncomputable abbrev gPool6p43_pool43Part0000 : BasePool := (.leaf ⟨((7105, 1508, -3944), (-3740,
    5831, -4508), (1960, 5660, 5695)), 3, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0001 : BasePool := (.leaf ⟨((2495, -6440, 4540), (424,
    4865,
    6668), (-7868, -1780, 1799)), 4, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0002 : BasePool := (.node gPool6p43_pool43Part0000
    gPool6p43_pool43Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0003 : BasePool := (.leaf ⟨((65, 8260, 280), (-7364, 185,
    -3748), (-3752, -220, 7361)), 4, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0004 : BasePool := (.leaf ⟨((7105, -2140, -3640), (3364,
    7175,
    2348), (2552, -3500, 7039)), 4, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0005 : BasePool := (.node gPool6p43_pool43Part0003
    gPool6p43_pool43Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0006 : BasePool := (.node gPool6p43_pool43Part0002
    gPool6p43_pool43Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0007 : BasePool := (.leaf ⟨((-6815, 32, 4676),
    (-2320, -7199, -3332), (4060, -4060, 5945)), 4, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0008 : BasePool := (.leaf ⟨((-4735, 6700, 1000),
    (6740, 4537, 1516), (680, 1684, -8063)), 4, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0009 : BasePool := (.node gPool6p43_pool43Part0007
    gPool6p43_pool43Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0010 : BasePool := (.leaf ⟨((2615, -6224, 4768),
    (-3760, 3415, 6520), (-6880, -4232, -1751)), 4, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0011 : BasePool := (.leaf ⟨((-575, -7972, -2104),
    (7900, 71, -2428), (2360, -2180, 7615)), 4, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0012 : BasePool := (.node gPool6p43_pool43Part0010
    gPool6p43_pool43Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0013 : BasePool := (.node gPool6p43_pool43Part0009
    gPool6p43_pool43Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0014 : BasePool := (.node gPool6p43_pool43Part0006
    gPool6p43_pool43Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0015 : BasePool := (.leaf ⟨((-2615, -2272, -7504), (1120,
    7721, -2728), (7760, -1880, -2135)), 4, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0016 : BasePool := (.leaf ⟨((55, 5456, -6208), (3760,
    -5545,
    -4840), (-7360, -2792, -2519)), 4, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0017 : BasePool := (.node gPool6p43_pool43Part0015
    gPool6p43_pool43Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0018 : BasePool := (.leaf ⟨((-377, 580, 8236), (7540,
    -3335,
    580), (3364, 7540, -377)), 1, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0019 : BasePool := (.leaf ⟨((2755, 190, -7790), (-1102,
    8189, -190), (7714, 1102, 2755)), 1, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0020 : BasePool := (.node gPool6p43_pool43Part0018
    gPool6p43_pool43Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0021 : BasePool := (.node gPool6p43_pool43Part0017
    gPool6p43_pool43Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0022 : BasePool := (.leaf ⟨((1235, 2698, 7714), (-8170,
    589,
    1102), (-190, -7790, 2755)), 4, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0023 : BasePool := (.leaf ⟨((1235, -2698, -7714), (8170,
    589, 1102), (190, -7790, 2755)), 1, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0024 : BasePool := (.node gPool6p43_pool43Part0022
    gPool6p43_pool43Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0025 : BasePool := (.leaf ⟨((-3325, -3610, 6650), (-7334,
    3325, -1862), (-1862, -6650, -4541)), 1, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0026 : BasePool := (.leaf ⟨((-3935, -4820, 5440), (-6740,
    4735, -680), (-2720, -4760, -6185)), 1, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0027 : BasePool := (.node gPool6p43_pool43Part0025
    gPool6p43_pool43Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0028 : BasePool := (.node gPool6p43_pool43Part0024
    gPool6p43_pool43Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0029 : BasePool := (.node gPool6p43_pool43Part0021
    gPool6p43_pool43Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0030 : BasePool := (.node gPool6p43_pool43Part0014
    gPool6p43_pool43Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0031 : BasePool := (.leaf ⟨((3905, 5060, 5240), (-1340,
    -5345, 6160), (7160, -3760, -1705)),
    1, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0032 : BasePool := (.leaf ⟨((4535, 640, -6880), (5120,
    5215,
    3860), (4640, -6380, 2465)), 3, 0, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0033 : BasePool := (.node gPool6p43_pool43Part0031
    gPool6p43_pool43Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0034 : BasePool := (.leaf ⟨((65, -5180, -6440), (-1540,
    -6335, 5080), (-8120, 1160, -1015)), 4, 0,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0035 : BasePool := (.leaf ⟨((7735, -1760, 2320), (-2720,
    -2015, 7540), (-1040, -7820, -2465)), 1, 0, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0036 : BasePool := (.node gPool6p43_pool43Part0034
    gPool6p43_pool43Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0037 : BasePool := (.node gPool6p43_pool43Part0033
    gPool6p43_pool43Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0038 : BasePool := (.leaf ⟨((65, 5180, 6440), (1540,
    -6335,
    5080), (8120, 1160, -1015)), 1,
    0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0039 : BasePool := (.leaf ⟨((6185, -4480, 3160), (4640,
    6815, 580), (-2920, 1340, 7615)), 2, 0, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0040 : BasePool := (.node gPool6p43_pool43Part0038
    gPool6p43_pool43Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0041 : BasePool := (.leaf ⟨((1975, -3200, -7360), (3200,
    7265, -2300), (7360, -2300, 2975)), 2, 0,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0042 : BasePool := (.leaf ⟨((-1015, 5080, -6440), (-1160,
    6335, 5180), (8120, 1540, -65)), 4, 0, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0043 : BasePool := (.node gPool6p43_pool43Part0041
    gPool6p43_pool43Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0044 : BasePool := (.node gPool6p43_pool43Part0040
    gPool6p43_pool43Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0045 : BasePool := (.node gPool6p43_pool43Part0037
    gPool6p43_pool43Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0046 : BasePool := (.leaf ⟨((6525, 4350, 2610), (-4626,
    3357, 5970), (2082, -6174,
    5085)), 0, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0047 : BasePool := (.leaf ⟨((2157, -7074, 3690), (-270,
    -3885, -7290), (7974, 1782,
    -1245)), 0, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0048 : BasePool := (.node gPool6p43_pool43Part0046
    gPool6p43_pool43Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0049 : BasePool := (.leaf ⟨((1341, 6138, -5370), (-5862,
    4509, 3690), (5670,
    3210, 5085)), 0, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0050 : BasePool := (.leaf ⟨((-1827, -4350, -6786),
    (-4014,
    6525, -3102), (6990,
    2610, -3555)), 0, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0051 : BasePool := (.node gPool6p43_pool43Part0049
    gPool6p43_pool43Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0052 : BasePool := (.node gPool6p43_pool43Part0048
    gPool6p43_pool43Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0053 : BasePool := (.leaf ⟨((-4851, 990, -6618), (-6450,
    1485, 4950),
    (1782, 8070, -99)), 0, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0054 : BasePool := (.leaf ⟨((99, -4950, -6618), (8070,
    1485,
    -990), (1782,
    -6450, 4851)), 0, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0055 : BasePool := (.node gPool6p43_pool43Part0053
    gPool6p43_pool43Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0056 : BasePool := (.leaf ⟨((621, -4830, 6678), (1890,
    -6435, -4830), (8022,
    1890, 621)), 0, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0057 : BasePool := (.leaf ⟨((-3357, 4026, 6390), (-7290,
    -3555, -1590), (1974, -6282,
    4995)), 0, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0058 : BasePool := (.node gPool6p43_pool43Part0056
    gPool6p43_pool43Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0059 : BasePool := (.node gPool6p43_pool43Part0055
    gPool6p43_pool43Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0060 : BasePool := (.node gPool6p43_pool43Part0052
    gPool6p43_pool43Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0061 : BasePool := (.node gPool6p43_pool43Part0045
    gPool6p43_pool43Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0062 : BasePool := (.node gPool6p43_pool43Part0030
    gPool6p43_pool43Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0063 : BasePool := (.leaf ⟨((2157, 7074, -3690),
    (270, -3885, -7290), (-7974, 1782, -1245)), 0, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0064 : BasePool := (.leaf ⟨((-2835, -7434, 2238),
    (-7530, 3213, 1134), (-1890, -1650, -7875)), 0, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0065 : BasePool := (.node gPool6p43_pool43Part0063
    gPool6p43_pool43Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0066 : BasePool := (.leaf ⟨((3405, -6966,
    2862), (7290, 3837, 666), (-1890, 2250, 7725)), 0, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0067 : BasePool := (.leaf ⟨((-5715, -1134, -5862),
    (5970, -963, -5634), (90, -8130, 1485)), 0, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0068 : BasePool := (.node gPool6p43_pool43Part0066
    gPool6p43_pool43Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0069 : BasePool := (.node gPool6p43_pool43Part0065
    gPool6p43_pool43Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0070 : BasePool := (.leaf ⟨((7395, -2142,
    3006), (-2610, 1725, 7650), (-2610, -7794, 867)), 0, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0071 : BasePool := (.leaf ⟨((-5085, -2082,
    -6174), (2610, 6525, -4350), (5970, -4626, -3357)), 0, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0072 : BasePool := (.node gPool6p43_pool43Part0070
    gPool6p43_pool43Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0073 : BasePool := (.leaf ⟨((-435,
    4698, 6786), (-7290, -3405, 1890), (3870, -5886, 4323)), 0, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0074 : BasePool := (.leaf ⟨((7415, -280,
    3640), (-3640, 65, 7420), (-280, -8260, -65)), 2, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0075 : BasePool := (.node gPool6p43_pool43Part0073
    gPool6p43_pool43Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0076 : BasePool := (.node gPool6p43_pool43Part0072
    gPool6p43_pool43Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0077 : BasePool := (.node gPool6p43_pool43Part0069
    gPool6p43_pool43Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0078 : BasePool := (.leaf ⟨((3935, 1460, 7120), (-6220,
    4865, 2440), (-3760, -6520, 3415)), 2, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0079 : BasePool := (.leaf ⟨((-2785, 6980, -3440), (3140,
    -2335, -7280), (-7120, -3760, -1865)), 2, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0080 : BasePool := (.node gPool6p43_pool43Part0078
    gPool6p43_pool43Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0081 : BasePool := (.leaf ⟨((-1827, -6786, 4350), (-6990,
    3555, 2610), (-4014, -3102, -6525)), 0, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0082 : BasePool := (.leaf ⟨((5619, 2142, 5670), (2142,
    6531,
    -4590), (-5670, 4590, 3885)), 0, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0083 : BasePool := (.node gPool6p43_pool43Part0081
    gPool6p43_pool43Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0084 : BasePool := (.node gPool6p43_pool43Part0080
    gPool6p43_pool43Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0085 : BasePool := (.leaf ⟨((5517, 3006, -5370), (-5970,
    4365, -3690), (1494, 6342, 5085)), 0, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0086 : BasePool := (.leaf ⟨((6867, 1806, 4230), (4590,
    -2205, -6510), (-294, 7758, -2835)), 0, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0087 : BasePool := (.node gPool6p43_pool43Part0085
    gPool6p43_pool43Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0088 : BasePool := (.leaf ⟨((4323, -1890, -6786), (-5886,
    3405, -4698), (3870, 7290, 435)), 0, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0089 : BasePool := (.leaf ⟨((4851, 990, 6618), (-6450,
    -1485, 4950), (1782, -8070, -99)), 0, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0090 : BasePool := (.node gPool6p43_pool43Part0088
    gPool6p43_pool43Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0091 : BasePool := (.node gPool6p43_pool43Part0087
    gPool6p43_pool43Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0092 : BasePool := (.node gPool6p43_pool43Part0084
    gPool6p43_pool43Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0093 : BasePool := (.node gPool6p43_pool43Part0077
    gPool6p43_pool43Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0094 : BasePool := (.leaf ⟨((1827, 1530, -7914), (-1914,
    7965, 1098), (7830, 1590, 2115)),
    0, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0095 : BasePool := (.leaf ⟨((-861, -8190, 702), (-8190,
    915,
    630), (-702, -630, -8211)), 0, 2, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0096 : BasePool := (.node gPool6p43_pool43Part0094
    gPool6p43_pool43Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0097 : BasePool := (.leaf ⟨((-4995, 2190, -6210), (4158,
    -4995, -5106), (-5106, -6210, 1917)), 0, 2,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0098 : BasePool := (.leaf ⟨((99, 4950, -6618), (-8070,
    1485,
    990), (1782, 6450, 4851)), 0, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0099 : BasePool := (.node gPool6p43_pool43Part0097
    gPool6p43_pool43Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0100 : BasePool := (.node gPool6p43_pool43Part0096
    gPool6p43_pool43Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0101 : BasePool := (.leaf ⟨((-6867, 4350, -1494), (3294,
    6525, 3858), (3210, 2610, -7155)), 0, 3,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0102 : BasePool := (.leaf ⟨((-3891, 7290, -162), (-7290,
    -3885, 270), (162, 270, 8259)), 0, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0103 : BasePool := (.node gPool6p43_pool43Part0101
    gPool6p43_pool43Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0104 : BasePool := (.leaf ⟨((4269, -3042, -6390), (5058,
    6531, 270), (4950, -4050, 5235)), 0, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0105 : BasePool := (.leaf ⟨((483, -5994, 5670), (5670,
    -3885, -4590), (5994, 4158, 3885)), 0, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0106 : BasePool := (.node gPool6p43_pool43Part0104
    gPool6p43_pool43Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0107 : BasePool := (.node gPool6p43_pool43Part0103
    gPool6p43_pool43Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0108 : BasePool := (.node gPool6p43_pool43Part0100
    gPool6p43_pool43Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0109 : BasePool := (.leaf ⟨((-45, -6990, 4410), (-5886,
    3123, 4890), (-5802, -3114, -4995)),
    0, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0110 : BasePool := (.leaf ⟨((333, 5706, 5970), (2730,
    -5715,
    5310), (7794, 1758, -2115)), 0, 4,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0111 : BasePool := (.node gPool6p43_pool43Part0109
    gPool6p43_pool43Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0112 : BasePool := (.leaf ⟨((6867, 3294, 3210), (4350,
    -6525, -2610), (1494, 3858, -7155)), 0, 4,
    18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0113 : BasePool := (.leaf ⟨((2205, -7758, 1806), (-6510,
    -2835, -4230), (4590, -294, -6867)), 0, 5, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0114 : BasePool := (.node gPool6p43_pool43Part0112
    gPool6p43_pool43Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0115 : BasePool := (.node gPool6p43_pool43Part0111
    gPool6p43_pool43Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0116 : BasePool := (.leaf ⟨((-435, 2610, 7830), (7470,
    3459,
    -738), (-3510, 7038, -2541)), 0,
    5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0117 : BasePool := (.leaf ⟨((-3885, 4158, 5994), (4590,
    -3885, 5670), (5670, 5994, -483)), 0, 5, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0118 : BasePool := (.node gPool6p43_pool43Part0116
    gPool6p43_pool43Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0119 : BasePool := (.leaf ⟨((-1485, 2946, 7578), (7470,
    -2547, 2454), (3210, 7290, -2205)), 0, 5, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0120 : BasePool := (.leaf ⟨((2835, 4230, -6510), (-7530,
    -189, -3402), (-1890, 7098, 3789)), 0, 5, 10,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0121 : BasePool := (.node gPool6p43_pool43Part0119
    gPool6p43_pool43Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0122 : BasePool := (.node gPool6p43_pool43Part0118
    gPool6p43_pool43Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0123 : BasePool := (.node gPool6p43_pool43Part0115
    gPool6p43_pool43Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0124 : BasePool := (.node gPool6p43_pool43Part0108
    gPool6p43_pool43Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0125 : BasePool := (.node gPool6p43_pool43Part0093
    gPool6p43_pool43Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0126 : BasePool := (.node gPool6p43_pool43Part0062
    gPool6p43_pool43Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0127 : BasePool := (.leaf ⟨((1485, 90, -8130), (7050,
    -4131,
    1242), (-4050, -7158, -819)), 0, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0128 : BasePool := (.leaf ⟨((5235, -5886, 2502), (270,
    -3027, -7686),
    (6390, 4950, -1725)), 0, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0129 : BasePool := (.node gPool6p43_pool43Part0127
    gPool6p43_pool43Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0130 : BasePool := (.leaf ⟨((65, -3640, -7420), (-280,
    7415,
    -3640),
    (8260, 280, -65)), 1, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0131 : BasePool := (.leaf ⟨((3415, 2960, -6920), (2320,
    6815, 4060), (7160,
    -3620, 1985)), 3, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0132 : BasePool := (.node gPool6p43_pool43Part0130
    gPool6p43_pool43Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0133 : BasePool := (.node gPool6p43_pool43Part0129
    gPool6p43_pool43Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0134 : BasePool := (.leaf ⟨((-1415, -220, 8140), (8140,
    185,
    1420),
    (-220, 8260, 185)), 3, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0135 : BasePool := (.leaf ⟨((2349, 6282, -4830), (7482,
    -99,
    3510), (2610,
    -5370, -5715)), 0, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0136 : BasePool := (.node gPool6p43_pool43Part0134
    gPool6p43_pool43Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0137 : BasePool := (.leaf ⟨((4323, -6786, 1890), (3870,
    435,
    -7290), (5886,
    4698, 3405)), 0, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0138 : BasePool := (.leaf ⟨((-3357, 1974, 7290), (6390,
    4995, 1590), (-4026, 6282,
    -3555)), 0, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0139 : BasePool := (.node gPool6p43_pool43Part0137
    gPool6p43_pool43Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0140 : BasePool := (.node gPool6p43_pool43Part0136
    gPool6p43_pool43Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0141 : BasePool := (.node gPool6p43_pool43Part0133
    gPool6p43_pool43Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0142 : BasePool := (.leaf ⟨((-3027, -5886, 4950), (270,
    5235,
    6390), (-7686, 2502, -1725)), 0, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0143 : BasePool := (.leaf ⟨((-1971, 2190, 7722), (270,
    7965,
    -2190),
    (-8022, -270, -1971)), 0, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0144 : BasePool := (.node gPool6p43_pool43Part0142
    gPool6p43_pool43Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0145 : BasePool := (.leaf ⟨((2157, 270, -7974), (7074,
    -3885, 1782),
    (-3690, -7290, -1245)), 0, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0146 : BasePool := (.leaf ⟨((1347, -90, -8154), (-3654,
    -7395, -522),
    (-7290, 3690, -1245)), 0, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0147 : BasePool := (.node gPool6p43_pool43Part0145
    gPool6p43_pool43Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0148 : BasePool := (.node gPool6p43_pool43Part0144
    gPool6p43_pool43Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0149 : BasePool := (.leaf ⟨((-7347, 990, -3654), (-846,
    -8205, -522), (-3690, -90, 7395)), 0, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0150 : BasePool := (.leaf ⟨((99, -4950, 6618), (8070,
    1485,
    990),
    (-1782, 6450, 4851)), 0, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0151 : BasePool := (.node gPool6p43_pool43Part0149
    gPool6p43_pool43Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0152 : BasePool := (.leaf ⟨((-3837, 666, 7290), (-2250,
    7725, -1890),
    (-6966, -2862, -3405)), 0, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0153 : BasePool := (.leaf ⟨((-8163, -666, -1110), (1110,
    45,
    -8190), (666,
    -8238, 45)), 0, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0154 : BasePool := (.node gPool6p43_pool43Part0152
    gPool6p43_pool43Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0155 : BasePool := (.node gPool6p43_pool43Part0151
    gPool6p43_pool43Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0156 : BasePool := (.node gPool6p43_pool43Part0148
    gPool6p43_pool43Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0157 : BasePool := (.node gPool6p43_pool43Part0141
    gPool6p43_pool43Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0158 : BasePool := (.leaf ⟨((-3885, -4158, -5994),
    (-4590, -3885, 5670), (-5670, 5994, -483)), 0, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0159 : BasePool := (.leaf ⟨((2835, -3006, -7158),
    (2670, 7533, -2106), (7290, -1590, 3555)), 0, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0160 : BasePool := (.node gPool6p43_pool43Part0158
    gPool6p43_pool43Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0161 : BasePool := (.leaf ⟨((-1725, 2502, 7686),
    (-6390, -5235, 270), (4950, -5886, 3027)), 0, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0162 : BasePool := (.leaf ⟨((-5565, -4230, -4410),
    (-4410, 6909, -1062), (4230, 1638, -6909)), 0, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0163 : BasePool := (.node gPool6p43_pool43Part0161
    gPool6p43_pool43Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0164 : BasePool := (.node gPool6p43_pool43Part0160
    gPool6p43_pool43Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0165 : BasePool := (.leaf ⟨((-6435,
    4830, -1890), (1890, -621, -8022), (-4830, -6678, -621)), 0, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0166 : BasePool := (.leaf ⟨((8211, -630,
    702), (630, -915, -8190), (702, 8190, -861)), 0, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0167 : BasePool := (.node gPool6p43_pool43Part0165
    gPool6p43_pool43Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0168 : BasePool := (.leaf ⟨((483, -5670,
    -5994), (-5994, 3885, -4158), (5670, 4590, -3885)), 0, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0169 : BasePool := (.leaf ⟨((6525, -1110,
    4950), (4698, 4365, -5214), (-1914, 6930, 4077)), 0, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0170 : BasePool := (.node gPool6p43_pool43Part0168
    gPool6p43_pool43Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0171 : BasePool := (.node gPool6p43_pool43Part0167
    gPool6p43_pool43Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0172 : BasePool := (.node gPool6p43_pool43Part0164
    gPool6p43_pool43Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0173 : BasePool := (.leaf ⟨((-3, 1890, -8046), (5454,
    -6045,
    -1422), (-6210, -5310, -1245)), 0, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0174 : BasePool := (.leaf ⟨((6579, 3690, 3378), (-1110,
    -4365, 6930), (4878, -5970, -2979)), 0, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0175 : BasePool := (.node gPool6p43_pool43Part0173
    gPool6p43_pool43Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0176 : BasePool := (.leaf ⟨((-435, 7290, -3870), (-4698,
    -3405, -5886), (-6786, 1890, 4323)), 0, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0177 : BasePool := (.leaf ⟨((2157, 3690, 7074), (7974,
    -1245, -1782), (270, 7290, -3885)), 0, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0178 : BasePool := (.node gPool6p43_pool43Part0176
    gPool6p43_pool43Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0179 : BasePool := (.node gPool6p43_pool43Part0175
    gPool6p43_pool43Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0180 : BasePool := (.leaf ⟨((-6861, 3798, -2610), (-2502,
    861, 7830), (3870, 7290, 435)), 0, 4, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0181 : BasePool := (.leaf ⟨((-531, 3858, 7290), (-6642,
    4131, -2670), (-4890, -6030, 2835)), 0, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0182 : BasePool := (.node gPool6p43_pool43Part0180
    gPool6p43_pool43Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0183 : BasePool := (.leaf ⟨((-1485, 7578, -2946), (-3210,
    2205, 7290), (7470, 2454, 2547)), 0, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0184 : BasePool := (.leaf ⟨((4365, 3270, 6210), (-630,
    -7101, 4182), (6990, -2682, -3501)), 0, 5, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0185 : BasePool := (.node gPool6p43_pool43Part0183
    gPool6p43_pool43Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0186 : BasePool := (.node gPool6p43_pool43Part0182
    gPool6p43_pool43Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0187 : BasePool := (.node gPool6p43_pool43Part0179
    gPool6p43_pool43Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0188 : BasePool := (.node gPool6p43_pool43Part0172
    gPool6p43_pool43Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0189 : BasePool := (.node gPool6p43_pool43Part0157
    gPool6p43_pool43Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0190 : BasePool := (.leaf ⟨((-3497, 5104, -5480), (-6896,
    -4553, 160), (-2920,
    4640, 6185)), 1, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0191 : BasePool := (.leaf ⟨((7105, 2140, 3640), (-1508,
    -5369, 6100), (3944, -5908,
    -4225)), 1, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0192 : BasePool := (.node gPool6p43_pool43Part0190
    gPool6p43_pool43Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0193 : BasePool := (.leaf ⟨((1663, 4984, -6380), (3416,
    -6337, -4060), (-7340,
    -1820, -3335)), 1, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0194 : BasePool := (.leaf ⟨((-4865, 5080, -4340), (-5288,
    -6209, -1340), (-4084,
    1988, 6905)), 1, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0195 : BasePool := (.node gPool6p43_pool43Part0193
    gPool6p43_pool43Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0196 : BasePool := (.node gPool6p43_pool43Part0192
    gPool6p43_pool43Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0197 : BasePool := (.leaf ⟨((-185, -3380, 7540), (-6292,
    -4831,
    -2320), (5356, -5792, -2465)), 1, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0198 : BasePool := (.leaf ⟨((-2143, -6124, 5120), (-4876,
    -3193,
    -5860), (6320, -4540, -2785)), 1, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0199 : BasePool := (.node gPool6p43_pool43Part0197
    gPool6p43_pool43Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0200 : BasePool := (.leaf ⟨((-1633, -2044, -7840),
    (-3556,
    7367, -1180), (7280, 3140, -2335)), 1, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0201 : BasePool := (.leaf ⟨((-8095, -160, -1660), (-848,
    -6689,
    4780), (-1436, 4852, 6535)), 1, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0202 : BasePool := (.node gPool6p43_pool43Part0200
    gPool6p43_pool43Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0203 : BasePool := (.node gPool6p43_pool43Part0199
    gPool6p43_pool43Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0204 : BasePool := (.node gPool6p43_pool43Part0196
    gPool6p43_pool43Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0205 : BasePool := (.leaf ⟨((2785, -6320,
    4540), (-4192, -5281, -4780), (6556, -692, -4985)), 1, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0206 : BasePool := (.leaf ⟨((2495, 5060,
    -6040), (7876, -1415, 2068), (232, -6380, -5249)), 1, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0207 : BasePool := (.node gPool6p43_pool43Part0205
    gPool6p43_pool43Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0208 : BasePool := (.leaf ⟨((-1889,
    2500, 7648), (3748, 7225, -1436), (-7120, 3140, -2785)), 1, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0209 : BasePool := (.leaf ⟨((1351, 1180,
    8068), (7868, -2335, -976), (2140, 7840, -1505)), 1, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0210 : BasePool := (.node gPool6p43_pool43Part0208
    gPool6p43_pool43Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0211 : BasePool := (.node gPool6p43_pool43Part0207
    gPool6p43_pool43Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0212 : BasePool := (.leaf ⟨((3583,
    -5480, 5044), (7400, 1985, -3100), (844, 5860, 5767)), 1, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0213 : BasePool := (.leaf ⟨((-2425, 140,
    -7900), (-724, 8225, 368), (7868, 800, -2401)), 1, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0214 : BasePool := (.node gPool6p43_pool43Part0212
    gPool6p43_pool43Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0215 : BasePool := (.leaf ⟨((-959, 7420,
    -3512), (4988, 3335, 5684), (6520, -1460, -4865)), 1, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0216 : BasePool := (.leaf ⟨((3745, 640, -7340),
    (4144, 6625, 2692), (6092, -4900, 2681)), 1, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0217 : BasePool := (.node gPool6p43_pool43Part0215
    gPool6p43_pool43Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0218 : BasePool := (.node gPool6p43_pool43Part0214
    gPool6p43_pool43Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0219 : BasePool := (.node gPool6p43_pool43Part0211
    gPool6p43_pool43Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0220 : BasePool := (.node gPool6p43_pool43Part0204
    gPool6p43_pool43Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0221 : BasePool := (.leaf ⟨((2783, -640, -7756), (6160,
    5215, 1780), (4756, -6380, 2233)), 1, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0222 : BasePool := (.leaf ⟨((7105, 2140, 3640), (-3364,
    7175, 2348), (-2552, -3500, 7039)), 1, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0223 : BasePool := (.node gPool6p43_pool43Part0221
    gPool6p43_pool43Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0224 : BasePool := (.leaf ⟨((-7615, 1340, -2920), (-2876,
    505, 7732), (1432, 8140, 1)), 1, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0225 : BasePool := (.leaf ⟨((2689, 3160, -7148), (-3352,
    7295, 1964), (7060, 2260, 3655)), 1, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0226 : BasePool := (.node gPool6p43_pool43Part0224
    gPool6p43_pool43Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0227 : BasePool := (.node gPool6p43_pool43Part0223
    gPool6p43_pool43Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0228 : BasePool := (.leaf ⟨((-4183, -3760, 6056), (-7120,
    1865, -3760), (344, -7120, -4183)), 1, 2, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0229 : BasePool := (.leaf ⟨((-2881, -1540, 7592), (7108,
    2695, 3244), (-3080, 7660, 385)), 1, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0230 : BasePool := (.node gPool6p43_pool43Part0228
    gPool6p43_pool43Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0231 : BasePool := (.leaf ⟨((-1207, 80, -8176), (-7760,
    -2615, 1120), (-2576, 7840, 457)), 1, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0232 : BasePool := (.leaf ⟨((-4417, 6020, -3544), (1340,
    -3385, -7420), (-6856, -4540, 833)), 1, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0233 : BasePool := (.node gPool6p43_pool43Part0231
    gPool6p43_pool43Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0234 : BasePool := (.node gPool6p43_pool43Part0230
    gPool6p43_pool43Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0235 : BasePool := (.node gPool6p43_pool43Part0227
    gPool6p43_pool43Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0236 : BasePool := (.leaf ⟨((6185, -1960, 5120), (-3416,
    -7415, 1288), (4288, -3080,
    -6359)), 1, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0237 : BasePool := (.leaf ⟨((-641, 8200, -812), (-5912,
    -1025, -5684), (-5740, 140,
    5945)), 1, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0238 : BasePool := (.node gPool6p43_pool43Part0236
    gPool6p43_pool43Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0239 : BasePool := (.leaf ⟨((3745, -7340, 640), (5684,
    3335,
    4988), (-4688, -1820,
    6559)), 1, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0240 : BasePool := (.leaf ⟨((4865, 1460, -6520), (5684,
    3335, 4988), (3512, -7420, 959)),
    1, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0241 : BasePool := (.node gPool6p43_pool43Part0239
    gPool6p43_pool43Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0242 : BasePool := (.node gPool6p43_pool43Part0238
    gPool6p43_pool43Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0243 : BasePool := (.leaf ⟨((-3935, 5440, -4820), (7024,
    4255, -932), (1868,
    -4540, -6649)), 1, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0244 : BasePool := (.leaf ⟨((-1865, 3760, 7120), (-1616,
    6985, -4112), (-7888,
    -2320, -841)), 1, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0245 : BasePool := (.node gPool6p43_pool43Part0243
    gPool6p43_pool43Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0246 : BasePool := (.leaf ⟨((5953, -4760, 3196), (4760,
    1535, -6580), (3196,
    6580, 3847)), 1, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0247 : BasePool := (.leaf ⟨((-1567, -7900, 1856), (-8060,
    1735, 580), (-944, -1700,
    -8033)), 1, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0248 : BasePool := (.node gPool6p43_pool43Part0246
    gPool6p43_pool43Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0249 : BasePool := (.node gPool6p43_pool43Part0245
    gPool6p43_pool43Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0250 : BasePool := (.node gPool6p43_pool43Part0242
    gPool6p43_pool43Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0251 : BasePool := (.node gPool6p43_pool43Part0235
    gPool6p43_pool43Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0252 : BasePool := (.node gPool6p43_pool43Part0220
    gPool6p43_pool43Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0253 : BasePool := (.node gPool6p43_pool43Part0189
    gPool6p43_pool43Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0254 : BasePool := (.node gPool6p43_pool43Part0126
    gPool6p43_pool43Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0255 : BasePool := (.leaf ⟨((-3655, -2260, -7060),
    (-1964,
    -7295, 3352), (-7148, 3160, 2689)), 1, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0256 : BasePool := (.leaf ⟨((5855, -3760, 4460), (-5216,
    -545, 6388), (-2612, -7340, -2759)), 1, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0257 : BasePool := (.node gPool6p43_pool43Part0255
    gPool6p43_pool43Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0258 : BasePool := (.leaf ⟨((-503, 904, 8200), (-5704,
    5897,
    -1000), (-5960, -5720, 265)), 1, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0259 : BasePool := (.leaf ⟨((-2785, -3520, -6940), (5008,
    4831, -4460), (5956, -5708, 505)), 1, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0260 : BasePool := (.node gPool6p43_pool43Part0258
    gPool6p43_pool43Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0261 : BasePool := (.node gPool6p43_pool43Part0257
    gPool6p43_pool43Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0262 : BasePool := (.leaf ⟨((5641, -1688, 5800), (2920,
    -6185, -4640), (5288, 5216, -3625)), 1, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0263 : BasePool := (.leaf ⟨((3463, -5684, 4900), (-5684,
    1537, 5800), (-4900, -5800, -3265)), 1, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0264 : BasePool := (.node gPool6p43_pool43Part0262
    gPool6p43_pool43Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0265 : BasePool := (.leaf ⟨((2615, -5536, 5552), (-4640,
    3625, 5800), (-6320, -4952, -1961)), 1, 5, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0266 : BasePool := (.leaf ⟨((-6265, 4508, -2956), (1180,
    5569, 5992), (5260, 4120, -4865)), 1, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0267 : BasePool := (.node gPool6p43_pool43Part0265
    gPool6p43_pool43Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0268 : BasePool := (.node gPool6p43_pool43Part0264
    gPool6p43_pool43Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0269 : BasePool := (.node gPool6p43_pool43Part0261
    gPool6p43_pool43Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0270 : BasePool := (.leaf ⟨((-1145, -692, -8156), (-8140,
    -769, 1208), (-860, 8200, -575)),
    1, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0271 : BasePool := (.leaf ⟨((-6905, -2612, -3716),
    (-2260,
    7841, -1312), (3940, -80, -7265)), 1, 5,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0272 : BasePool := (.node gPool6p43_pool43Part0270
    gPool6p43_pool43Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0273 : BasePool := (.leaf ⟨((2825, -6952, 3464), (7400,
    1289, -3448), (2360, 4280, 6665)), 1, 5,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0274 : BasePool := (.leaf ⟨((-4345, 7028, -196), (-5740,
    -3679, -4672), (-4060, -2320, 6815)), 1, 5, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0275 : BasePool := (.node gPool6p43_pool43Part0273
    gPool6p43_pool43Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0276 : BasePool := (.node gPool6p43_pool43Part0272
    gPool6p43_pool43Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0277 : BasePool := (.leaf ⟨((1505, -976, -8068), (7840,
    2335, 1180), (2140, -7868, 1351)),
    1, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0278 : BasePool := (.leaf ⟨((185, 1820, 8060), (-1820,
    7873,
    -1736), (-8060, -1736, 577)), 1, 5,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0279 : BasePool := (.node gPool6p43_pool43Part0277
    gPool6p43_pool43Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0280 : BasePool := (.leaf ⟨((-6815, 3364, -3248), (-4540,
    -3385, 6020), (1120, 6748, 4639)), 1,
    5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0281 : BasePool := (.leaf ⟨((-1495, -2176, 7832), (5440,
    -6185, -680), (6040, 5032, 2551)), 1, 5, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0282 : BasePool := (.node gPool6p43_pool43Part0280
    gPool6p43_pool43Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0283 : BasePool := (.node gPool6p43_pool43Part0279
    gPool6p43_pool43Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0284 : BasePool := (.node gPool6p43_pool43Part0276
    gPool6p43_pool43Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0285 : BasePool := (.node gPool6p43_pool43Part0269
    gPool6p43_pool43Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0286 : BasePool := (.leaf ⟨((-6625, 4304, -2428), (-4640,
    -6815, 580),
    (-1700, 1828, 7879)), 1, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0287 : BasePool := (.leaf ⟨((-2335, -3328, 7196), (7280,
    -3871, 572), (3140,
    6500, 4025)), 1, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0288 : BasePool := (.node gPool6p43_pool43Part0286
    gPool6p43_pool43Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0289 : BasePool := (.leaf ⟨((6905, -4276, 1532), (-4460,
    -5855, 3760), (-860,
    -3968, -7199)), 1, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0290 : BasePool := (.leaf ⟨((-7945, 872, -2104), (1960,
    -1271, -7928), (-1160,
    -8120, 1015)), 1, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0291 : BasePool := (.node gPool6p43_pool43Part0289
    gPool6p43_pool43Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0292 : BasePool := (.node gPool6p43_pool43Part0288
    gPool6p43_pool43Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0293 : BasePool := (.leaf ⟨((-65, 2044, 8008), (-1540,
    7865,
    -2020), (-8120, -1508, 319)), 1, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0294 : BasePool := (.leaf ⟨((-6185, -1688, -5216),
    (-2920,
    -5641,
    5288), (-4640, 5800, 3625)), 1, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0295 : BasePool := (.node gPool6p43_pool43Part0293
    gPool6p43_pool43Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0296 : BasePool := (.leaf ⟨((265, 1336, 8152), (-7160,
    4105,
    -440), (-4120, -7048, 1289)), 1, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0297 : BasePool := (.leaf ⟨((1375, 7216, -3788), (-4640,
    -2465,
    -6380), (-6700, 3188, 3641)), 1, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0298 : BasePool := (.node gPool6p43_pool43Part0296
    gPool6p43_pool43Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0299 : BasePool := (.node gPool6p43_pool43Part0295
    gPool6p43_pool43Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0300 : BasePool := (.node gPool6p43_pool43Part0292
    gPool6p43_pool43Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0301 : BasePool := (.leaf ⟨((-2695, -3364,
    7052), (-3740, 7105, 1960), (-6860, -2552, -3839)), 1, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0302 : BasePool := (.leaf ⟨((-2015, -500,
    -8000), (-6700, -4423, 1964), (-4400, 6964, 673)), 1, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0303 : BasePool := (.node gPool6p43_pool43Part0301
    gPool6p43_pool43Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0304 : BasePool := (.leaf ⟨((6905, 1796,
    4172), (-4540, 2495, 6440), (140, -7672, 3071)), 1, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0305 : BasePool := (.leaf ⟨((6985, -4400, 400),
    (-3280, -4663, 5984), (-2960, -5216, -5687)), 1, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0306 : BasePool := (.node gPool6p43_pool43Part0304
    gPool6p43_pool43Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0307 : BasePool := (.node gPool6p43_pool43Part0303
    gPool6p43_pool43Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0308 : BasePool := (.leaf ⟨((5335,
    640, 6280), (-3520, 7127, 2264), (-5240, -4136, 4873)), 1, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0309 : BasePool := (.leaf ⟨((4255, -7004,
    1072), (4540, 3655, 5860), (-5440, -2428, 5729)), 1, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0310 : BasePool := (.node gPool6p43_pool43Part0308
    gPool6p43_pool43Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0311 : BasePool := (.leaf ⟨((-7895,
    -1856, -1592), (640, 3625, -7400), (2360, -7192, -3319)), 1, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0312 : BasePool := (.leaf ⟨((-3455,
    -6440, 3860), (-2488, 4991, 6100), (-7084, 1388, -4025)), 2, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0313 : BasePool := (.node gPool6p43_pool43Part0311
    gPool6p43_pool43Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0314 : BasePool := (.node gPool6p43_pool43Part0310
    gPool6p43_pool43Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0315 : BasePool := (.node gPool6p43_pool43Part0307
    gPool6p43_pool43Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0316 : BasePool := (.node gPool6p43_pool43Part0300
    gPool6p43_pool43Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0317 : BasePool := (.node gPool6p43_pool43Part0285
    gPool6p43_pool43Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0318 : BasePool := (.leaf ⟨((185, -1420, 8140), (-5132,
    -6401, -1000), (6476, -5032,
    -1025)), 2, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0319 : BasePool := (.leaf ⟨((4417, 4456, -5380), (5656,
    -6017, -340), (-4100, -3500,
    -6265)), 2, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0320 : BasePool := (.node gPool6p43_pool43Part0318
    gPool6p43_pool43Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0321 : BasePool := (.leaf ⟨((-5249, -4232, -4780), (5800,
    -575, -5860), (2668,
    -7076, 3335)), 2, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0322 : BasePool := (.leaf ⟨((505, -4460, -6940), (-5708,
    4831, -3520), (5956, 5008,
    -2785)), 2, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0323 : BasePool := (.node gPool6p43_pool43Part0321
    gPool6p43_pool43Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0324 : BasePool := (.node gPool6p43_pool43Part0320
    gPool6p43_pool43Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0325 : BasePool := (.leaf ⟨((1735, 580, 8060), (7108,
    -4031,
    -1240),
    (3844, 7192, -1345)), 2, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0326 : BasePool := (.leaf ⟨((-3871, -3328, -6500),
    (-7280,
    2335, 3140), (572,
    7196, -4025)), 2, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0327 : BasePool := (.node gPool6p43_pool43Part0325
    gPool6p43_pool43Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0328 : BasePool := (.leaf ⟨((-6583, 1856, -4640), (4544,
    5417, -4280),
    (2080, -5960, -5335)), 2, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0329 : BasePool := (.leaf ⟨((2815, -7160, 3020), (-776,
    -3455, -7468),
    (7732, 2260, -1849)), 2, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0330 : BasePool := (.node gPool6p43_pool43Part0328
    gPool6p43_pool43Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0331 : BasePool := (.node gPool6p43_pool43Part0327
    gPool6p43_pool43Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0332 : BasePool := (.node gPool6p43_pool43Part0324
    gPool6p43_pool43Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0333 : BasePool := (.leaf ⟨((-1735, 7340, -3380),
    (6796, -545, -4672), (-4372, -3760, -5921)), 2, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0334 : BasePool := (.leaf ⟨((-3913, 7280, 16), (-3440,
    -1865, 7280), (6416, 3440, 3913)), 2, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0335 : BasePool := (.node gPool6p43_pool43Part0333
    gPool6p43_pool43Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0336 : BasePool := (.leaf ⟨((1799, 2300, 7732), (7268,
    2975, -2576), (-3500, 7360, -1375)), 2, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0337 : BasePool := (.leaf ⟨((1849, -3020, -7468), (-7732,
    -2815, -776), (-2260, 7160, -3455)), 2, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0338 : BasePool := (.node gPool6p43_pool43Part0336
    gPool6p43_pool43Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0339 : BasePool := (.node gPool6p43_pool43Part0335
    gPool6p43_pool43Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0340 : BasePool := (.leaf ⟨((-991, 5120,
    6412), (-5488, -5215, 3316), (6100, -3860, 4025)), 2, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0341 : BasePool := (.leaf ⟨((6265, 340, -5380),
    (4916, -3745, 5488), (-2212, -7360, -3041)), 2, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0342 : BasePool := (.node gPool6p43_pool43Part0340
    gPool6p43_pool43Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0343 : BasePool := (.leaf ⟨((-2311, 7580,
    -2348), (1348, 2785, 7664), (7820, 1760, -2015)), 2, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0344 : BasePool := (.leaf ⟨((-1505, -8060,
    1040), (5668, -1799, -5740), (5824, -332, 5855)), 2, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0345 : BasePool := (.node gPool6p43_pool43Part0343
    gPool6p43_pool43Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0346 : BasePool := (.node gPool6p43_pool43Part0342
    gPool6p43_pool43Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0347 : BasePool := (.node gPool6p43_pool43Part0339
    gPool6p43_pool43Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0348 : BasePool := (.node gPool6p43_pool43Part0332
    gPool6p43_pool43Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0349 : BasePool := (.leaf ⟨((-5129, -728, 6440), (-6440,
    1495, -4960), (-728, -8096, -1495)), 2, 4, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0350 : BasePool := (.leaf ⟨((1345, 1240, 8060), (-7192,
    4031, 580), (-3844, -7108, 1735)), 2, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0351 : BasePool := (.node gPool6p43_pool43Part0349
    gPool6p43_pool43Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0352 : BasePool := (.leaf ⟨((7039, -2552, 3500), (-3640,
    -7105, 2140), (2348, -3364, -7175)), 2, 4, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0353 : BasePool := (.leaf ⟨((-3655, -5860, 4540), (-2428,
    5729, 5440), (-7004, 1072, -4255)), 2, 4, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0354 : BasePool := (.node gPool6p43_pool43Part0352
    gPool6p43_pool43Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0355 : BasePool := (.node gPool6p43_pool43Part0351
    gPool6p43_pool43Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0356 : BasePool := (.leaf ⟨((2465, -2668, -7424), (7820,
    -199, 2668), (-1040, -7820, 2465)),
    2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0357 : BasePool := (.leaf ⟨((4295, 5732, -4124), (-3940,
    5951, 4168), (5860, -200, 5825)), 2, 5, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0358 : BasePool := (.node gPool6p43_pool43Part0356
    gPool6p43_pool43Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0359 : BasePool := (.leaf ⟨((-3335, -2948, -6964), (580,
    7489, -3448), (7540, -1880, -2815)), 2, 5,
    5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0360 : BasePool := (.leaf ⟨((385, 3244, 7592), (7660,
    2695,
    -1540), (-3080, 7108, -2881)), 2, 5, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0361 : BasePool := (.node gPool6p43_pool43Part0359
    gPool6p43_pool43Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0362 : BasePool := (.node gPool6p43_pool43Part0358
    gPool6p43_pool43Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0363 : BasePool := (.node gPool6p43_pool43Part0355
    gPool6p43_pool43Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0364 : BasePool := (.leaf ⟨((2335, -1856, -7708), (-3760,
    6815, -2780), (6980, 4292,
    1081)), 2, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0365 : BasePool := (.leaf ⟨((-1495, -8128, -104), (5440,
    -1079, 6128), (-6040, 1040,
    5545)), 2, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0366 : BasePool := (.node gPool6p43_pool43Part0364
    gPool6p43_pool43Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0367 : BasePool := (.leaf ⟨((4985, -6100, 2500), (3020,
    -673, -7664), (5860, 5536,
    1823)), 2, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0368 : BasePool := (.leaf ⟨((-185, 220, -8260), (-6020,
    -5663, -16), (-5660, 6016, 287)),
    2, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0369 : BasePool := (.node gPool6p43_pool43Part0367
    gPool6p43_pool43Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0370 : BasePool := (.node gPool6p43_pool43Part0366
    gPool6p43_pool43Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0371 : BasePool := (.leaf ⟨((-2495, 424, 7868), (6440,
    4865,
    1780), (-4540, 6668,
    -1799)), 2, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0372 : BasePool := (.leaf ⟨((5695, 1828, -5704), (5860,
    -71,
    5828), (1240, -8060, -1345)),
    2, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0373 : BasePool := (.node gPool6p43_pool43Part0371
    gPool6p43_pool43Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0374 : BasePool := (.leaf ⟨((3385, 2092, 7244), (3380,
    -7519, 592), (6740, 2720, -3935)),
    2, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0375 : BasePool := (.leaf ⟨((-2335, 5648, -5564), (-6880,
    1439, 4348), (3940, 5860, 4295)), 2, 6,
    16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0376 : BasePool := (.node gPool6p43_pool43Part0374
    gPool6p43_pool43Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0377 : BasePool := (.node gPool6p43_pool43Part0373
    gPool6p43_pool43Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0378 : BasePool := (.node gPool6p43_pool43Part0370
    gPool6p43_pool43Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0379 : BasePool := (.node gPool6p43_pool43Part0363
    gPool6p43_pool43Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0380 : BasePool := (.node gPool6p43_pool43Part0348
    gPool6p43_pool43Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0381 : BasePool := (.node gPool6p43_pool43Part0317
    gPool6p43_pool43Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0382 : BasePool := (.leaf ⟨((-1415, -5060, 6380), (220,
    -6497, -5104), (8140, -704, 1247)), 2, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0383 : BasePool := (.leaf ⟨((223, -2836, -7760), (-6836,
    -4423,
    1420), (-4640, 6380, -2465)), 3, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0384 : BasePool := (.node gPool6p43_pool43Part0382
    gPool6p43_pool43Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0385 : BasePool := (.leaf ⟨((-7511, 3152, -1400), (-2320,
    -2135, 7640), (2552, 7336, 2825)), 3, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0386 : BasePool := (.leaf ⟨((3905, -7160, 1340), (7192,
    4031,
    580), (-1156, 892, 8135)), 3, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0387 : BasePool := (.node gPool6p43_pool43Part0385
    gPool6p43_pool43Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0388 : BasePool := (.node gPool6p43_pool43Part0384
    gPool6p43_pool43Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0389 : BasePool := (.leaf ⟨((-6625, 4900, -640), (2692,
    2681, -7340), (-4144, -6092, -3745)), 3, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0390 : BasePool := (.leaf ⟨((-6143, 4376, -3380), (-1576,
    3457, 7340), (5300, 6100, -1735)), 3, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0391 : BasePool := (.node gPool6p43_pool43Part0389
    gPool6p43_pool43Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0392 : BasePool := (.leaf ⟨((199, -2668, -7820), (-7820,
    2465, -1040), (2668, 7424, -2465)), 3, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0393 : BasePool := (.leaf ⟨((5249, 232, 6380), (6040,
    2495,
    -5060), (-2068, 7876, 1415)), 3, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0394 : BasePool := (.node gPool6p43_pool43Part0392
    gPool6p43_pool43Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0395 : BasePool := (.node gPool6p43_pool43Part0391
    gPool6p43_pool43Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0396 : BasePool := (.node gPool6p43_pool43Part0388
    gPool6p43_pool43Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0397 : BasePool := (.leaf ⟨((-3839, -4852,
    -5480), (-5300, -2425, 5860), (-5048, 6236, -1985)), 3, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0398 : BasePool := (.leaf ⟨((2047, 2696,
    7540), (5704, -5953, 580), (5620, 5060, -3335)), 3, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0399 : BasePool := (.node gPool6p43_pool43Part0397
    gPool6p43_pool43Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0400 : BasePool := (.leaf ⟨((-2759, -412,
    7780), (1660, -8095, 160), (7612, 1616, 2785)), 3, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0401 : BasePool := (.leaf ⟨((-7615, 580, -3160),
    (1532, 7801, -2260), (2824, -2668, -7295)), 3, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0402 : BasePool := (.node gPool6p43_pool43Part0400
    gPool6p43_pool43Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0403 : BasePool := (.node gPool6p43_pool43Part0399
    gPool6p43_pool43Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0404 : BasePool := (.leaf ⟨((-641,
    5912, 5740), (8200, 1025, -140), (-812, 5684, -5945)), 3, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0405 : BasePool := (.leaf ⟨((-4103, 2300,
    6796), (-3940, -7265, 80), (5996, -3200, 4703)), 3, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0406 : BasePool := (.node gPool6p43_pool43Part0404
    gPool6p43_pool43Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0407 : BasePool := (.leaf ⟨((-3193, 4540,
    -6124), (-5860, 2785, 5120), (4876, 6320, 2143)), 3, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0408 : BasePool := (.leaf ⟨((4345, -5740, 4060),
    (2156, -3455, -7192), (6692, 4840, -319)), 3, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0409 : BasePool := (.node gPool6p43_pool43Part0407
    gPool6p43_pool43Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0410 : BasePool := (.node gPool6p43_pool43Part0406
    gPool6p43_pool43Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0411 : BasePool := (.node gPool6p43_pool43Part0403
    gPool6p43_pool43Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0412 : BasePool := (.node gPool6p43_pool43Part0396
    gPool6p43_pool43Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0413 : BasePool := (.leaf ⟨((-2825, 7640, -1400), (-7336,
    -2135, 3152), (2552, 2320, 7511)), 3, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0414 : BasePool := (.leaf ⟨((-2687, -4780, 6184), (20,
    6535,
    5060), (-7816, 1660, -2113)), 3, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0415 : BasePool := (.node gPool6p43_pool43Part0413
    gPool6p43_pool43Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0416 : BasePool := (.leaf ⟨((-5417, 5960, -1856), (4280,
    5335, 4640), (4544, 2080, -6583)), 3, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0417 : BasePool := (.leaf ⟨((575,
    -2360, -7900), (-7064, -4225, 748), (-4252, 6700, -2311)), 3, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0418 : BasePool := (.node gPool6p43_pool43Part0416
    gPool6p43_pool43Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0419 : BasePool := (.node gPool6p43_pool43Part0415
    gPool6p43_pool43Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0420 : BasePool := (.leaf ⟨((7295, -440, 3860), (-3704,
    -3265, 6628), (1172, -7580, -3079)), 3, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0421 : BasePool := (.leaf ⟨((1081, 2780, 7708), (-4292,
    6815, -1856), (-6980, -3760, 2335)), 3, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0422 : BasePool := (.node gPool6p43_pool43Part0420
    gPool6p43_pool43Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0423 : BasePool := (.leaf ⟨((4609, 5720, -3788), (-6712,
    2815, -3916), (-1420, 5260, 6215)), 3, 2, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0424 : BasePool := (.leaf ⟨((-5033, -1960, 6256), (-3160,
    -6185, -4480), (5744, -5120, 3017)), 3, 2, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0425 : BasePool := (.node gPool6p43_pool43Part0423
    gPool6p43_pool43Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0426 : BasePool := (.node gPool6p43_pool43Part0422
    gPool6p43_pool43Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0427 : BasePool := (.node gPool6p43_pool43Part0419
    gPool6p43_pool43Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0428 : BasePool := (.leaf ⟨((967, 3860, -7244), (-7540,
    -2465, -2320), (-3244, 6880,
    3233)), 3, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0429 : BasePool := (.leaf ⟨((2297, -1460, -7804), (6740,
    -3935, 2720), (-4196, -7120,
    97)), 3, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0430 : BasePool := (.node gPool6p43_pool43Part0428
    gPool6p43_pool43Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0431 : BasePool := (.leaf ⟨((991, -3520, -7412), (-7888,
    -2465, 116), (-2260, 7060,
    -3655)), 3, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0432 : BasePool := (.leaf ⟨((-7615, -1340, -2920), (2876,
    505, -7732), (1432, -8140, 1)),
    3, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0433 : BasePool := (.node gPool6p43_pool43Part0431
    gPool6p43_pool43Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0434 : BasePool := (.node gPool6p43_pool43Part0430
    gPool6p43_pool43Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0435 : BasePool := (.leaf ⟨((-127, -2540, -7864), (20,
    -7865, 2540), (-8264, 20,
    127)), 3, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0436 : BasePool := (.leaf ⟨((-553, -7640, 3104), (5080,
    2135, 6160), (-6496, 2320, 4553)),
    3, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0437 : BasePool := (.node gPool6p43_pool43Part0435
    gPool6p43_pool43Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0438 : BasePool := (.leaf ⟨((2785, 3140, 7120), (-1436,
    -7225, 3748), (7648, -2500,
    -1889)), 3, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0439 : BasePool := (.leaf ⟨((5975, 3640, 4400), (-2744,
    7415, -2408), (-5008, 280, 6569)),
    3, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0440 : BasePool := (.node gPool6p43_pool43Part0438
    gPool6p43_pool43Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0441 : BasePool := (.node gPool6p43_pool43Part0437
    gPool6p43_pool43Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0442 : BasePool := (.node gPool6p43_pool43Part0434
    gPool6p43_pool43Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0443 : BasePool := (.node gPool6p43_pool43Part0427
    gPool6p43_pool43Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0444 : BasePool := (.node gPool6p43_pool43Part0412
    gPool6p43_pool43Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0445 : BasePool := (.leaf ⟨((-6905, 860, -4460), (-3676,
    -5825, 4568), (-2668, 5800, 5249)), 3, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0446 : BasePool := (.leaf ⟨((-3487, -4640, -5884), (2960,
    -6815, 3620), (-6884, -580, 4537)), 3, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0447 : BasePool := (.node gPool6p43_pool43Part0445
    gPool6p43_pool43Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0448 : BasePool := (.leaf ⟨((-2551, 6040, -5032),
    (7832, 1495, -2176), (-680, -5440, -6185)), 3, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0449 : BasePool := (.leaf ⟨((-2311, 748, -7900), (6700,
    -4225, -2360), (-4252, -7064, 575)), 3, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0450 : BasePool := (.node gPool6p43_pool43Part0448
    gPool6p43_pool43Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0451 : BasePool := (.node gPool6p43_pool43Part0447
    gPool6p43_pool43Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0452 : BasePool := (.leaf ⟨((-4673, -2236,
    -6440), (5764, 2873, -5180), (3640, -7420, -65)), 3, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0453 : BasePool := (.leaf ⟨((-3455, 6440, -3860),
    (2488, 4991, 6100), (7084, 1388, -4025)), 3, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0454 : BasePool := (.node gPool6p43_pool43Part0452
    gPool6p43_pool43Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0455 : BasePool := (.leaf ⟨((-2825, 1400, -7640),
    (2552, -7511, -2320), (-7336, -3152, 2135)), 3, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0456 : BasePool := (.leaf ⟨((-2615, -6880, 3760),
    (-4768, -1751, -6520), (6224, -4232, -3415)), 3, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0457 : BasePool := (.node gPool6p43_pool43Part0455
    gPool6p43_pool43Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0458 : BasePool := (.node gPool6p43_pool43Part0454
    gPool6p43_pool43Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0459 : BasePool := (.node gPool6p43_pool43Part0451
    gPool6p43_pool43Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0460 : BasePool := (.leaf ⟨((-5569, -4508, -4120), (1180,
    -6265, 5260), (-5992, 2956, 4865)), 3, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0461 : BasePool := (.leaf ⟨((-967, -7244, 3860), (-3244,
    -3233, -6880), (7540, -2320, -2465)), 3, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0462 : BasePool := (.node gPool6p43_pool43Part0460
    gPool6p43_pool43Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0463 : BasePool := (.leaf ⟨((-2825, 2552, 7336), (-1400,
    7511, -3152), (-7640, -2320, -2135)), 3, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0464 : BasePool := (.leaf ⟨((2465, 2668, 7424), (-7820,
    -199, 2668), (1040, -7820, 2465)), 3, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0465 : BasePool := (.node gPool6p43_pool43Part0463
    gPool6p43_pool43Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0466 : BasePool := (.node gPool6p43_pool43Part0462
    gPool6p43_pool43Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0467 : BasePool := (.leaf ⟨((-3335, -4780, 5860), (7540,
    -2593, 2176), (580, 6224, 5407)), 3, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0468 : BasePool := (.leaf ⟨((-2345, 6968, -3776), (-3640,
    2551, 6968), (7040, 3640, 2345)), 3, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0469 : BasePool := (.node gPool6p43_pool43Part0467
    gPool6p43_pool43Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0470 : BasePool := (.leaf ⟨((3385, 1340, 7420), (6020,
    4417,
    -3544), (-4540, 6856, 833)), 3, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0471 : BasePool := (.leaf ⟨((7225, -2428, 3196), (-2500,
    -7871, -328), (3140, -680, -7615)), 3, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0472 : BasePool := (.node gPool6p43_pool43Part0470
    gPool6p43_pool43Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0473 : BasePool := (.node gPool6p43_pool43Part0469
    gPool6p43_pool43Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0474 : BasePool := (.node gPool6p43_pool43Part0466
    gPool6p43_pool43Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0475 : BasePool := (.node gPool6p43_pool43Part0459
    gPool6p43_pool43Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0476 : BasePool := (.leaf ⟨((1705, -7984, 1288), (6160,
    2135, 5080), (-5240, -88,
    6391)), 3, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0477 : BasePool := (.leaf ⟨((3745, -6256, 3892), (-7360,
    -2975, 2300), (-340, -4508,
    -6919)), 3, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0478 : BasePool := (.node gPool6p43_pool43Part0476
    gPool6p43_pool43Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0479 : BasePool := (.leaf ⟨((-7105, 4168, -676), (1160,
    3199, 7532), (4060, 6380,
    -3335)), 3, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0480 : BasePool := (.leaf ⟨((4105, 3944, 5992), (6440,
    1015,
    -5080), (-3160, 7192,
    -2569)), 3, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0481 : BasePool := (.node gPool6p43_pool43Part0479
    gPool6p43_pool43Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0482 : BasePool := (.node gPool6p43_pool43Part0478
    gPool6p43_pool43Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0483 : BasePool := (.leaf ⟨((3415, -2320, -7160), (-3760,
    -7337, 584),
    (-6520, 3016, -4087)), 3, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0484 : BasePool := (.leaf ⟨((2615, 4768, 6224), (-6880,
    -1751, 4232), (3760,
    -6520, 3415)), 3, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0485 : BasePool := (.node gPool6p43_pool43Part0483
    gPool6p43_pool43Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0486 : BasePool := (.leaf ⟨((2135, 6160, -5080), (2320,
    4553, 6496), (7640,
    -3104, -553)), 3, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0487 : BasePool := (.leaf ⟨((-3655, -6044, 4292), (-5860,
    -575, -5800), (4540,
    -5608, -4031)), 3, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0488 : BasePool := (.node gPool6p43_pool43Part0486
    gPool6p43_pool43Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0489 : BasePool := (.node gPool6p43_pool43Part0485
    gPool6p43_pool43Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0490 : BasePool := (.node gPool6p43_pool43Part0482
    gPool6p43_pool43Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0491 : BasePool := (.leaf ⟨((-3265, -1700, 7400), (7580,
    -263, 3284), (-440, 8084, 1663)), 3, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0492 : BasePool := (.leaf ⟨((1985, 4060, 6920), (7900,
    -2233,
    -956), (1400, 6844, -4417)), 3, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0493 : BasePool := (.node gPool6p43_pool43Part0491
    gPool6p43_pool43Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0494 : BasePool := (.leaf ⟨((5575, 3668, 4876), (6100,
    -3199,
    -4568), (-140, 6680, -4865)), 3, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0495 : BasePool := (.leaf ⟨((2465, 7540, -2320), (-3860,
    -967,
    -7244), (-6880, 3244, 3233)), 3, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0496 : BasePool := (.node gPool6p43_pool43Part0494
    gPool6p43_pool43Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0497 : BasePool := (.node gPool6p43_pool43Part0493
    gPool6p43_pool43Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0498 : BasePool := (.leaf ⟨((3385, 5132, 5524), (20,
    6049, -5632), (-7540, 2320, 2465)), 3, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0499 : BasePool := (.leaf ⟨((6313, -3016, 4400), (-3784,
    -7337, 400), (3760, -2320, -6985)), 4, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0500 : BasePool := (.node gPool6p43_pool43Part0498
    gPool6p43_pool43Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0501 : BasePool := (.leaf ⟨((-2695, 1540, 7660), (7108,
    -2881, 3080), (3244, 7592, -385)), 4, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0502 : BasePool := (.leaf ⟨((-7585, 1420, -2960), (2708,
    6919,
    -3620), (1856, -4292, -6815)), 4, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0503 : BasePool := (.node gPool6p43_pool43Part0501
    gPool6p43_pool43Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0504 : BasePool := (.node gPool6p43_pool43Part0500
    gPool6p43_pool43Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0505 : BasePool := (.node gPool6p43_pool43Part0497
    gPool6p43_pool43Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0506 : BasePool := (.node gPool6p43_pool43Part0490
    gPool6p43_pool43Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0507 : BasePool := (.node gPool6p43_pool43Part0475
    gPool6p43_pool43Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0508 : BasePool := (.node gPool6p43_pool43Part0444
    gPool6p43_pool43Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0509 : BasePool := (.node gPool6p43_pool43Part0381
    gPool6p43_pool43Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p43_pool43Part0510 : BasePool := (.node gPool6p43_pool43Part0254
    gPool6p43_pool43Part0509)

/-- Generated certificate root. -/
noncomputable def pool43 : BasePool := gPool6p43_pool43Part0510

theorem pool43_ok : poolValid 19 29 dirs19 dirs29 pool43 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
