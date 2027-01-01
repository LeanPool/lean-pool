/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p19 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool19` for the quad geo pool1p19 case. -/
noncomputable abbrev gPool1p19_pool19_part_0000 : BasePool := (.leaf ⟨((3365, -1916, -2912), (2180,
    4315, -320), (2720, -1088, 3859)), 4, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0001 : BasePool := (.leaf ⟨((-4435, 1720, -920), (520,
    3245,
    3560), (1880, 3160, -3155)), 4, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0002 : BasePool := (.node gPool1p19_pool19_part_0000
    gPool1p19_pool19_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0003 : BasePool := (.leaf ⟨((-1377, 714, 4590), (-4386,
    1377,
    -1530), (-1530, -4590, 255)), 0, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0004 : BasePool := (.leaf ⟨((255, -810, 4770), (-1530,
    -4545, -690),
    (4590, -1470, -495)), 0, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0005 : BasePool := (.node gPool1p19_pool19_part_0003
    gPool1p19_pool19_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0006 : BasePool := (.node gPool1p19_pool19_part_0002
    gPool1p19_pool19_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0007 : BasePool := (.leaf ⟨((-4165, 2380, -680), (1972,
    3995, 1904), (1496, 1360, -4403)), 4, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0008 : BasePool := (.leaf ⟨((1615, -1330, -4370), (3230,
    -2945,
    2090), (-3230, -3610, -95)), 3, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0009 : BasePool := (.node gPool1p19_pool19_part_0007
    gPool1p19_pool19_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0010 : BasePool := (.leaf ⟨((-1071, 2550, -3978), (1122,
    -3825, -2754), (-4590, -1530, 255)), 0, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0011 : BasePool := (.leaf ⟨((1915, 4420, -520), (-4420,
    1955,
    340), (520, 340, 4805)), 2, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0012 : BasePool := (.node gPool1p19_pool19_part_0010
    gPool1p19_pool19_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0013 : BasePool := (.node gPool1p19_pool19_part_0009
    gPool1p19_pool19_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0014 : BasePool := (.node gPool1p19_pool19_part_0006
    gPool1p19_pool19_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0015 : BasePool := (.leaf ⟨((-1983, 306, -4410),
    (2070, 4335, -630), (3906, -2142, -1905)), 0, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0016 : BasePool := (.leaf ⟨((-1935, 4386, 702), (-1530,
    -1377, 4386), (4170, 1530, 1935)), 0, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0017 : BasePool := (.node gPool1p19_pool19_part_0015
    gPool1p19_pool19_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0018 : BasePool := (.leaf ⟨((275, 4000, -2720), (2720,
    2125, 3400), (4000, -1720, -2125)), 4, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0019 : BasePool := (.leaf ⟨((-3805, -1220, 2740), (2180,
    1915,
    3880), (-2060, 4280, -955)), 4, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0020 : BasePool := (.node gPool1p19_pool19_part_0018
    gPool1p19_pool19_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0021 : BasePool := (.node gPool1p19_pool19_part_0017
    gPool1p19_pool19_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0022 : BasePool := (.leaf ⟨((1041, -4338, -1890),
    (-4662, -609, -1170), (810, 2070, -4305)), 0, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0023 : BasePool := (.leaf ⟨((-1627, 1136, 4420), (464,
    -4627, 1360), (4540, 880, 1445)), 2, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0024 : BasePool := (.node gPool1p19_pool19_part_0022
    gPool1p19_pool19_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0025 : BasePool := (.leaf ⟨((-2555, 1892, -3656), (-3740,
    731, 2992), (1720, 4400, 1075)), 3, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0026 : BasePool := (.leaf ⟨((-805, 2848, 3836), (2240,
    3661,
    -2248), (-4220, 1400, -1925)), 3, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0027 : BasePool := (.node gPool1p19_pool19_part_0025
    gPool1p19_pool19_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0028 : BasePool := (.node gPool1p19_pool19_part_0024
    gPool1p19_pool19_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0029 : BasePool := (.node gPool1p19_pool19_part_0021
    gPool1p19_pool19_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0030 : BasePool := (.node gPool1p19_pool19_part_0014
    gPool1p19_pool19_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0031 : BasePool := (.leaf ⟨((493,
    -4624, 1360), (-1360, -1445, -4420), (4624, 68, -1445)), 3, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0032 : BasePool := (.leaf ⟨((-1445, 2720,
    -3740), (-1360, -3995, -2380), (-4420, 340, 1955)), 3, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0033 : BasePool := (.node gPool1p19_pool19_part_0031
    gPool1p19_pool19_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0034 : BasePool := (.leaf ⟨((1935,
    -1530, -4170), (2070, 4335, -630), (3930, -1530, 2385)), 0, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0035 : BasePool := (.leaf ⟨((-1445, -1360,
    -4420), (-1360, -4301, 1768), (-4420, 1768, 901)), 4, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0036 : BasePool := (.node gPool1p19_pool19_part_0034
    gPool1p19_pool19_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0037 : BasePool := (.node gPool1p19_pool19_part_0033
    gPool1p19_pool19_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0038 : BasePool := (.leaf ⟨((1935, 1530, -4170), (-2070,
    4335, 630), (3930, 1530, 2385)), 0, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0039 : BasePool := (.leaf ⟨((1615,
    1330, 4370), (-646, 4655, -1178), (-4522, -190, 1729)), 2, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0040 : BasePool := (.node gPool1p19_pool19_part_0038
    gPool1p19_pool19_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0041 : BasePool := (.leaf ⟨((-1445,
    880, -4540), (2720, -3685, -1580), (-3740, -3020, 605)), 2, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0042 : BasePool := (.leaf ⟨((-639, -1902,
    -4410), (3402, 2961, -1770), (3390, -3330, 945)), 0, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0043 : BasePool := (.node gPool1p19_pool19_part_0041
    gPool1p19_pool19_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0044 : BasePool := (.node gPool1p19_pool19_part_0040
    gPool1p19_pool19_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0045 : BasePool := (.node gPool1p19_pool19_part_0037
    gPool1p19_pool19_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0046 : BasePool := (.leaf ⟨((-495, -2310, -4230), (126,
    -4257, 2310), (-4818, 126, 495)), 0, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0047 : BasePool := (.leaf ⟨((-1075, -4664, 752), (4280,
    -635, 2180), (-2000, 1148, 4261)), 3, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0048 : BasePool := (.node gPool1p19_pool19_part_0046
    gPool1p19_pool19_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0049 : BasePool := (.leaf ⟨((-4061, 1148, -2380), (2380,
    3485, -2380), (1148, -3164, -3485)), 4, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0050 : BasePool := (.leaf ⟨((1197, -4104, 2280), (2280,
    2565, 3420), (-4104, 228, 2565)), 0, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0051 : BasePool := (.node gPool1p19_pool19_part_0049
    gPool1p19_pool19_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0052 : BasePool := (.node gPool1p19_pool19_part_0048
    gPool1p19_pool19_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0053 : BasePool := (.leaf ⟨((2555, -4060, -680), (-3740,
    -1955, -2380), (1720, 1780, -4165)), 2, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0054 : BasePool := (.leaf ⟨((-3805, 2740, 1220), (2060,
    955,
    4280), (2180, 3880, -1915)), 3, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0055 : BasePool := (.node gPool1p19_pool19_part_0053
    gPool1p19_pool19_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0056 : BasePool := (.leaf ⟨((2725, -4000, 220), (3280,
    2075,
    -2900), (2300, 1780, 3875)), 3, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0057 : BasePool := (.leaf ⟨((925, -3220, -3500), (-3500,
    -2875, 1720), (-3220, 2200, -2875)), 3, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0058 : BasePool := (.node gPool1p19_pool19_part_0056
    gPool1p19_pool19_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0059 : BasePool := (.node gPool1p19_pool19_part_0055
    gPool1p19_pool19_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0060 : BasePool := (.node gPool1p19_pool19_part_0052
    gPool1p19_pool19_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0061 : BasePool := (.node gPool1p19_pool19_part_0045
    gPool1p19_pool19_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0062 : BasePool := (.node gPool1p19_pool19_part_0030
    gPool1p19_pool19_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0063 : BasePool := (.leaf ⟨((-595, 4520, -1640), (680,
    1715,
    4480), (4760, 320,
    -845)), 2, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0064 : BasePool := (.leaf ⟨((1565, 4420, 1220), (-4580,
    1445, 640), (220, -1360, 4645)), 3,
    0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0065 : BasePool := (.node gPool1p19_pool19_part_0063
    gPool1p19_pool19_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0066 : BasePool := (.leaf ⟨((-879, -3222, 3510), (1278,
    3279, 3330), (-4590, 1530, 255)), 0, 1,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0067 : BasePool := (.leaf ⟨((849, 3582, -3150), (1818,
    -3201, -3150), (-4410, -630, -1905)), 0, 1, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0068 : BasePool := (.node gPool1p19_pool19_part_0066
    gPool1p19_pool19_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0069 : BasePool := (.node gPool1p19_pool19_part_0065
    gPool1p19_pool19_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0070 : BasePool := (.leaf ⟨((-2529, 1278, 3930), (-822,
    -4671, 990), (4050, -150, 2655)), 0,
    1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0071 : BasePool := (.leaf ⟨((801, 2718, -3930), (-282,
    -3951, -2790), (-4770, 690, -495)), 0, 1, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0072 : BasePool := (.node gPool1p19_pool19_part_0070
    gPool1p19_pool19_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0073 : BasePool := (.leaf ⟨((-1935, 4170, -1530), (-702,
    -1935, -4386), (-4386, -1530, 1377)), 0, 2,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0074 : BasePool := (.leaf ⟨((-2655, 3930, 990), (1278,
    1935,
    -4254), (-3846, -2070, -2097)), 0, 3, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0075 : BasePool := (.node gPool1p19_pool19_part_0073
    gPool1p19_pool19_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0076 : BasePool := (.node gPool1p19_pool19_part_0072
    gPool1p19_pool19_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0077 : BasePool := (.node gPool1p19_pool19_part_0069
    gPool1p19_pool19_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0078 : BasePool := (.leaf ⟨((-4335, -738, 2034), (-1530,
    -2175, -4050), (1530,
    -4266, 1713)), 0, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0079 : BasePool := (.leaf ⟨((-255, -4806, 558), (-4590,
    417,
    1494), (-1530, -450,
    -4575)), 0, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0080 : BasePool := (.node gPool1p19_pool19_part_0078
    gPool1p19_pool19_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0081 : BasePool := (.leaf ⟨((-3077, 1564, -3400), (-3364,
    773, 3400), (1640,
    4520, 595)), 2, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0082 : BasePool := (.leaf ⟨((-1955, 4060, -1780), (4148,
    989, -2300), (-1564, -2452,
    -3875)), 2, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0083 : BasePool := (.node gPool1p19_pool19_part_0081
    gPool1p19_pool19_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0084 : BasePool := (.node gPool1p19_pool19_part_0080
    gPool1p19_pool19_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0085 : BasePool := (.leaf ⟨((-2989, 680, -3752), (-2248,
    -4165, 1036),
    (-3080, 2380, 2885)), 2, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0086 : BasePool := (.leaf ⟨((-3995, -980, -2560), (-2516,
    -485, 4112),
    (-1088, 4720, -109)), 2, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0087 : BasePool := (.node gPool1p19_pool19_part_0085
    gPool1p19_pool19_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0088 : BasePool := (.leaf ⟨((-355, 4820, 340), (-4580,
    -227,
    -1564),
    (-1540, -436, 4573)), 2, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0089 : BasePool := (.leaf ⟨((485, -980, -4720), (2516,
    -3995, 1088), (-4112,
    -2560, 109)), 3, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0090 : BasePool := (.node gPool1p19_pool19_part_0088
    gPool1p19_pool19_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0091 : BasePool := (.node gPool1p19_pool19_part_0087
    gPool1p19_pool19_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0092 : BasePool := (.node gPool1p19_pool19_part_0084
    gPool1p19_pool19_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0093 : BasePool := (.node gPool1p19_pool19_part_0077
    gPool1p19_pool19_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0094 : BasePool := (.leaf ⟨((-2125, 1720, -4000),
    (-4216, -1925, 1412), (-1088, 4100, 2341)), 3, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0095 : BasePool := (.leaf ⟨((-1075, -4280, 2000),
    (4664, -635, 1148), (-752, 2180, 4261)), 3, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0096 : BasePool := (.node gPool1p19_pool19_part_0094
    gPool1p19_pool19_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0097 : BasePool := (.leaf ⟨((3451, -2620, -2168),
    (68, -3035, 3776), (-3400, -2720, -2125)), 3, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0098 : BasePool := (.leaf ⟨((-2669, -3808, 1360),
    (-4000, 2725, -220), (-592, -1244, -4645)), 3, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0099 : BasePool := (.node gPool1p19_pool19_part_0097
    gPool1p19_pool19_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0100 : BasePool := (.node gPool1p19_pool19_part_0096
    gPool1p19_pool19_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0101 : BasePool := (.leaf ⟨((901, 4232,
    -2180), (3400, -2125, -2720), (-3332, -1024, -3365)), 3, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0102 : BasePool := (.leaf ⟨((-275, 224,
    -4832), (-2720, 3995, 340), (4000, 2732, -101)), 3, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0103 : BasePool := (.node gPool1p19_pool19_part_0101
    gPool1p19_pool19_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0104 : BasePool := (.leaf ⟨((1885, -4420,
    620), (-1972, -221, 4420), (-4004, -1972, -1885)), 4, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0105 : BasePool := (.leaf ⟨((-1619, 4280, 1592),
    (-2408, 635, -4156), (-3880, -2180, 1915)), 4, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0106 : BasePool := (.node gPool1p19_pool19_part_0104
    gPool1p19_pool19_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0107 : BasePool := (.node gPool1p19_pool19_part_0103
    gPool1p19_pool19_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0108 : BasePool := (.node gPool1p19_pool19_part_0100
    gPool1p19_pool19_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0109 : BasePool := (.leaf ⟨((1531, 4580, 392), (2908,
    -1285,
    3656), (3560, -920, -3155)), 4, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0110 : BasePool := (.leaf ⟨((4531,
    992, 1400), (640, -4645, 1220), (1592, -956, -4475)), 4, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0111 : BasePool := (.node gPool1p19_pool19_part_0109
    gPool1p19_pool19_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0112 : BasePool := (.leaf ⟨((-4165,
    -680, 2380), (-2248, 2989, -3080), (-1036, -3752, -2885)), 4, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0113 : BasePool := (.leaf ⟨((-179, -2728,
    -4000), (-4840, -5, 220), (-128, 4004, -2725)), 4, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0114 : BasePool := (.node gPool1p19_pool19_part_0112
    gPool1p19_pool19_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0115 : BasePool := (.node gPool1p19_pool19_part_0111
    gPool1p19_pool19_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0116 : BasePool := (.leaf ⟨((955,
    -2740, -3880), (2188, -3259, 2840), (-4216, -2312, 595)), 4, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0117 : BasePool := (.leaf ⟨((37, 3584,
    3260), (-1984, -2963, 3280), (4420, -1360, 1445)), 4, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0118 : BasePool := (.node gPool1p19_pool19_part_0116
    gPool1p19_pool19_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0119 : BasePool := (.leaf ⟨((-4475,
    -472, 1796), (1400, 2221, 4072), (-1220, 4280, -1915)), 4, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0120 : BasePool := (.leaf ⟨((-635, -4280,
    2180), (1880, -2245, -3860), (4420, 340, 1955)), 2, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0121 : BasePool := (.node gPool1p19_pool19_part_0119
    gPool1p19_pool19_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0122 : BasePool := (.node gPool1p19_pool19_part_0118
    gPool1p19_pool19_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0123 : BasePool := (.node gPool1p19_pool19_part_0115
    gPool1p19_pool19_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0124 : BasePool := (.node gPool1p19_pool19_part_0108
    gPool1p19_pool19_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0125 : BasePool := (.node gPool1p19_pool19_part_0093
    gPool1p19_pool19_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0126 : BasePool := (.node gPool1p19_pool19_part_0062
    gPool1p19_pool19_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0127 : BasePool := (.leaf ⟨((1445, -4420, 1360), (68,
    1445,
    4624), (-4624, -1360, 493)), 2,
    2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0128 : BasePool := (.leaf ⟨((-4165, -1496, -1972), (-680,
    4403, -1904), (2380, -1360, -3995)), 3, 6,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0129 : BasePool := (.node gPool1p19_pool19_part_0127
    gPool1p19_pool19_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0130 : BasePool := (.leaf ⟨((-3379, 40, -3472), (472,
    4805,
    -404), (3440, -620, -3355)), 3, 2, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0131 : BasePool := (.leaf ⟨((1445, -2720, -3740), (1360,
    3995, -2380), (4420, -340, 1955)), 4, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0132 : BasePool := (.node gPool1p19_pool19_part_0130
    gPool1p19_pool19_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0133 : BasePool := (.node gPool1p19_pool19_part_0129
    gPool1p19_pool19_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0134 : BasePool := (.leaf ⟨((-3859, -2720, 1088), (-2720,
    3995, 340), (-1088, -340, -4709)), 3, 2,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0135 : BasePool := (.leaf ⟨((3663, 366, -3150), (-810,
    -4545, -1470), (-3066, 1638, -3375)), 0, 4, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0136 : BasePool := (.node gPool1p19_pool19_part_0134
    gPool1p19_pool19_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0137 : BasePool := (.leaf ⟨((3485, -2380, 2380), (3220,
    3355, -1360), (-980, 2560, 3995)), 2, 0, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0138 : BasePool := (.leaf ⟨((1715, -4520, 320), (680,
    595,
    4760), (-4480, -1640, 845)), 3, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0139 : BasePool := (.node gPool1p19_pool19_part_0137
    gPool1p19_pool19_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0140 : BasePool := (.node gPool1p19_pool19_part_0136
    gPool1p19_pool19_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0141 : BasePool := (.node gPool1p19_pool19_part_0133
    gPool1p19_pool19_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0142 : BasePool := (.leaf ⟨((945, -4710, -630), (-2466,
    63,
    -4170), (4062, 1134, -2385)), 0,
    4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0143 : BasePool := (.leaf ⟨((1565, 1220, 4420), (3796,
    2275,
    -1972), (-2572, 4100, -221)), 2, 2, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0144 : BasePool := (.node gPool1p19_pool19_part_0142
    gPool1p19_pool19_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0145 : BasePool := (.leaf ⟨((-2245, 3220, 2840), (-724,
    2875, -3832), (-4232, -2200, -851)), 3, 2,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0146 : BasePool := (.leaf ⟨((-255, 1530, -4590), (-810,
    -4545, -1470), (-4770, 690, 495)), 0, 0, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0147 : BasePool := (.node gPool1p19_pool19_part_0145
    gPool1p19_pool19_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0148 : BasePool := (.node gPool1p19_pool19_part_0144
    gPool1p19_pool19_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0149 : BasePool := (.leaf ⟨((-2655, 990, 3930), (-150,
    4671,
    -1278), (-4050, -822, -2529)),
    0, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0150 : BasePool := (.leaf ⟨((485, 980, 4720), (4652,
    -1339,
    -200), (1264, 4552, -1075)), 2, 1, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0151 : BasePool := (.node gPool1p19_pool19_part_0149
    gPool1p19_pool19_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0152 : BasePool := (.leaf ⟨((-1915, -3224, -3068), (-520,
    -3155, 3640), (-4420, 1768, 901)), 4, 6,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0153 : BasePool := (.leaf ⟨((-1377, 1530, -4386), (-4590,
    255, 1530), (714, 4590, 1377)), 0, 2, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0154 : BasePool := (.node gPool1p19_pool19_part_0152
    gPool1p19_pool19_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0155 : BasePool := (.node gPool1p19_pool19_part_0151
    gPool1p19_pool19_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0156 : BasePool := (.node gPool1p19_pool19_part_0148
    gPool1p19_pool19_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0157 : BasePool := (.node gPool1p19_pool19_part_0141
    gPool1p19_pool19_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0158 : BasePool := (.leaf ⟨((-187, 4760, -884), (-4216,
    -595, -2312), (-2380,
    680, 4165)), 2, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0159 : BasePool := (.leaf ⟨((255, -3510, 3330), (1530,
    -3105, -3390), (4590, 1230,
    945)), 0, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0160 : BasePool := (.node gPool1p19_pool19_part_0158
    gPool1p19_pool19_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0161 : BasePool := (.leaf ⟨((-3859, 2720, -1088), (2720,
    3995, 340), (1088, -340,
    -4709)), 2, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0162 : BasePool := (.leaf ⟨((-95, 4370, -2090), (-950,
    2033,
    4294), (4750, 494, 817)), 3,
    5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0163 : BasePool := (.node gPool1p19_pool19_part_0161
    gPool1p19_pool19_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0164 : BasePool := (.node gPool1p19_pool19_part_0160
    gPool1p19_pool19_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0165 : BasePool := (.leaf ⟨((-3825, -1530, 2550), (1530,
    -4575, -450), (2550, 450,
    4095)), 0, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0166 : BasePool := (.leaf ⟨((-2125, 4280, -800), (3400,
    1075, -3280), (-2720, -2000,
    -3475)), 2, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0167 : BasePool := (.node gPool1p19_pool19_part_0165
    gPool1p19_pool19_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0168 : BasePool := (.leaf ⟨((3995, -2380, 1360), (-2380,
    -1819, 3808), (-1360,
    -3808, -2669)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0169 : BasePool := (.leaf ⟨((-3355, -2560, 2380), (-1360,
    3995, 2380), (-3220, 980,
    -3485)), 2, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0170 : BasePool := (.node gPool1p19_pool19_part_0168
    gPool1p19_pool19_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0171 : BasePool := (.node gPool1p19_pool19_part_0167
    gPool1p19_pool19_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0172 : BasePool := (.node gPool1p19_pool19_part_0164
    gPool1p19_pool19_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0173 : BasePool := (.leaf ⟨((3155, -3400, -1400), (-1400,
    595,
    -4600), (3400, 3400, -595)), 2, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0174 : BasePool := (.leaf ⟨((-1445, -4580, -640), (4420,
    -1565, 1220),
    (-1360, -220, 4645)), 2, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0175 : BasePool := (.node gPool1p19_pool19_part_0173
    gPool1p19_pool19_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0176 : BasePool := (.leaf ⟨((-1445, 4540, -880), (3740,
    605,
    -3020),
    (-2720, -1580, -3685)), 2, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0177 : BasePool := (.leaf ⟨((1915, -4420, 520), (4420,
    1955,
    340), (-520,
    340, 4805)), 3, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0178 : BasePool := (.node gPool1p19_pool19_part_0176
    gPool1p19_pool19_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0179 : BasePool := (.node gPool1p19_pool19_part_0175
    gPool1p19_pool19_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0180 : BasePool := (.leaf ⟨((-4795, 680, -140), (-520,
    -4165, -2420),
    (-460, -2380, 4195)), 2, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0181 : BasePool := (.leaf ⟨((4195, -2380, 460), (-2420,
    -4165, 520), (140,
    -680, -4795)), 3, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0182 : BasePool := (.node gPool1p19_pool19_part_0180
    gPool1p19_pool19_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0183 : BasePool := (.leaf ⟨((3155, 3400, 1400), (1400,
    595,
    -4600), (-3400,
    3400, -595)), 3, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0184 : BasePool := (.leaf ⟨((2395, -4060, 1120), (1540,
    -355, -4580), (3920, 2620,
    1115)), 3, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0185 : BasePool := (.node gPool1p19_pool19_part_0183
    gPool1p19_pool19_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0186 : BasePool := (.node gPool1p19_pool19_part_0182
    gPool1p19_pool19_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0187 : BasePool := (.node gPool1p19_pool19_part_0179
    gPool1p19_pool19_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0188 : BasePool := (.node gPool1p19_pool19_part_0172
    gPool1p19_pool19_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0189 : BasePool := (.node gPool1p19_pool19_part_0157
    gPool1p19_pool19_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0190 : BasePool := (.leaf ⟨((3519, 2550, 2142),
    (-1890, 4095, -1770), (-2742, 450, 3969)), 0, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0191 : BasePool := (.leaf ⟨((3105, -1530, -3390), (1122,
    -3825, 2754), (-3546, -2550, -2097)), 0, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0192 : BasePool := (.node gPool1p19_pool19_part_0190
    gPool1p19_pool19_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0193 : BasePool := (.leaf ⟨((4335, 1530, -1530),
    (1278, -4575, -954), (-1746, 450, -4497)), 0, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0194 : BasePool := (.leaf ⟨((-255, -4590, -1530),
    (-4806, 417, -450), (558, 1494, -4575)), 0, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0195 : BasePool := (.node gPool1p19_pool19_part_0193
    gPool1p19_pool19_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0196 : BasePool := (.node gPool1p19_pool19_part_0192
    gPool1p19_pool19_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0197 : BasePool := (.leaf ⟨((2079, -4230,
    1122), (1470, -495, -4590), (4122, 2310, 1071)), 0, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0198 : BasePool := (.leaf ⟨((447, 3150, 3654),
    (-3654, -2175, 2322), (3150, -2970, 2175)), 0, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0199 : BasePool := (.node gPool1p19_pool19_part_0197
    gPool1p19_pool19_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0200 : BasePool := (.leaf ⟨((-3231, -3390,
    -1242), (-2070, 3105, -3090), (2958, -1530, -3519)), 0, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0201 : BasePool := (.leaf ⟨((81, -2658,
    4050), (-4842, 81, 150), (-150, -4050, -2655)), 0, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0202 : BasePool := (.node gPool1p19_pool19_part_0200
    gPool1p19_pool19_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0203 : BasePool := (.node gPool1p19_pool19_part_0199
    gPool1p19_pool19_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0204 : BasePool := (.node gPool1p19_pool19_part_0196
    gPool1p19_pool19_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0205 : BasePool := (.leaf ⟨((-255, -3510, -3330), (2754,
    -2847, 2790), (-3978, -1746, 2145)), 0, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0206 : BasePool := (.leaf ⟨((1905, 2142, 3906), (630,
    -4335,
    2070), (4410, -306, -1983)), 0, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0207 : BasePool := (.node gPool1p19_pool19_part_0205
    gPool1p19_pool19_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0208 : BasePool := (.leaf ⟨((-2655, 3738, -1566), (-3330,
    -945, 3390), (2310, 2934, 3087)), 0, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0209 : BasePool := (.leaf ⟨((3105,
    -3510, -1230), (3630, 2511, 1998), (-810, -2202, 4239)), 0, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0210 : BasePool := (.node gPool1p19_pool19_part_0208
    gPool1p19_pool19_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0211 : BasePool := (.node gPool1p19_pool19_part_0207
    gPool1p19_pool19_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0212 : BasePool := (.leaf ⟨((-255, 4302, -2214), (-1530,
    -2175, -4050), (-4590, 486, 1473)), 0, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0213 : BasePool := (.leaf ⟨((495, 4590, -1470), (2310,
    1071,
    4122), (4230, -1122, -2079)), 0, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0214 : BasePool := (.node gPool1p19_pool19_part_0212
    gPool1p19_pool19_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0215 : BasePool := (.leaf ⟨((2175, -2322, -3654), (-2970,
    2175, -3150), (3150, 3654, -447)), 0, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0216 : BasePool := (.leaf ⟨((2149, 3232, 2900), (800,
    -3475,
    3280), (4268, -976, -2075)), 2, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0217 : BasePool := (.node gPool1p19_pool19_part_0215
    gPool1p19_pool19_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0218 : BasePool := (.node gPool1p19_pool19_part_0214
    gPool1p19_pool19_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0219 : BasePool := (.node gPool1p19_pool19_part_0211
    gPool1p19_pool19_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0220 : BasePool := (.node gPool1p19_pool19_part_0204
    gPool1p19_pool19_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0221 : BasePool := (.leaf ⟨((2909, 3740, 1012), (1012,
    -1955, 4316), (3740, -2380, -1955)),
    2, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0222 : BasePool := (.leaf ⟨((-4205, 2320, -640), (-1904,
    -3995, -1972), (-1472, -1460, 4379)), 2,
    2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0223 : BasePool := (.node gPool1p19_pool19_part_0221
    gPool1p19_pool19_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0224 : BasePool := (.leaf ⟨((-355, 4820, 340), (-196,
    -355,
    4828), (4828, 340, 221)), 2, 3, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0225 : BasePool := (.leaf ⟨((4027, -1460, 2264), (2060,
    -955, -4280), (1736, 4520, -173)), 2, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0226 : BasePool := (.node gPool1p19_pool19_part_0224
    gPool1p19_pool19_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0227 : BasePool := (.node gPool1p19_pool19_part_0223
    gPool1p19_pool19_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0228 : BasePool := (.leaf ⟨((805, -4220, 2240), (1660,
    -1883, -4144), (4480, 1456, 1133)), 2, 5, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0229 : BasePool := (.leaf ⟨((1285, 2908, 3656), (-4580,
    1531, 392), (-920, -3560, 3155)), 2, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0230 : BasePool := (.node gPool1p19_pool19_part_0228
    gPool1p19_pool19_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0231 : BasePool := (.leaf ⟨((1445, 2020, 4160), (-1564,
    4315, -1552), (-4352, -880, 1939)), 3, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0232 : BasePool := (.leaf ⟨((635, 4420, 1880), (-4732,
    901,
    -520), (-824, -1768, 4435)), 3, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0233 : BasePool := (.node gPool1p19_pool19_part_0231
    gPool1p19_pool19_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0234 : BasePool := (.node gPool1p19_pool19_part_0230
    gPool1p19_pool19_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0235 : BasePool := (.node gPool1p19_pool19_part_0227
    gPool1p19_pool19_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0236 : BasePool := (.leaf ⟨((3461, 2152, -2620), (2840,
    205,
    3920), (1852, -4336, -1115)), 3, 4,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0237 : BasePool := (.leaf ⟨((3485, 3220, 980), (3332,
    -3101,
    -1660), (-476, 1868, -4445)), 3, 4, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0238 : BasePool := (.node gPool1p19_pool19_part_0236
    gPool1p19_pool19_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0239 : BasePool := (.leaf ⟨((805, 4580, 1360), (740,
    1243,
    -4624), (-4720, 976, -493)), 3, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0240 : BasePool := (.leaf ⟨((-5, -4840, 220), (3080,
    -173,
    -3736), (3740, 136, 3077)), 3, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0241 : BasePool := (.node gPool1p19_pool19_part_0239
    gPool1p19_pool19_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0242 : BasePool := (.node gPool1p19_pool19_part_0238
    gPool1p19_pool19_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0243 : BasePool := (.leaf ⟨((2885, 2380, -3080), (3892,
    -1819, 2240), (-56, -3808, -2995)), 4, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0244 : BasePool := (.leaf ⟨((-2461, 1852, -3740), (-460,
    4195, 2380), (4148, 1564, -1955)), 4, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0245 : BasePool := (.node gPool1p19_pool19_part_0243
    gPool1p19_pool19_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0246 : BasePool := (.leaf ⟨((2509, 4112, -520), (-3440,
    2405, 2420), (2312, -884, 4165)), 4, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0247 : BasePool := (.leaf ⟨((-1379, 2900, -3628), (-772,
    -3875, -2804), (-4580, -220, 1565)), 4, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0248 : BasePool := (.node gPool1p19_pool19_part_0246
    gPool1p19_pool19_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0249 : BasePool := (.node gPool1p19_pool19_part_0245
    gPool1p19_pool19_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0250 : BasePool := (.node gPool1p19_pool19_part_0242
    gPool1p19_pool19_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0251 : BasePool := (.node gPool1p19_pool19_part_0235
    gPool1p19_pool19_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0252 : BasePool := (.node gPool1p19_pool19_part_0220
    gPool1p19_pool19_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0253 : BasePool := (.node gPool1p19_pool19_part_0189
    gPool1p19_pool19_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0254 : BasePool := (.node gPool1p19_pool19_part_0126
    gPool1p19_pool19_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0255 : BasePool := (.leaf ⟨((1517, -2000, 4144), (-3440,
    2405,
    2420), (-3056, -3700, -667)), 4, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0256 : BasePool := (.leaf ⟨((3661, -2248, 2240), (-1400,
    1925,
    4220), (-2848, -3836, 805)), 4, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0257 : BasePool := (.node gPool1p19_pool19_part_0255
    gPool1p19_pool19_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0258 : BasePool := (.leaf ⟨((2597, 3904, -1220), (-3904,
    2797,
    640), (1220, 640, 4645)), 4, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0259 : BasePool := (.leaf ⟨((-403, 2704, 4000), (-4496,
    1253, -1300),
    (-1760, -3820, 2405)), 4, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0260 : BasePool := (.node gPool1p19_pool19_part_0258
    gPool1p19_pool19_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0261 : BasePool := (.node gPool1p19_pool19_part_0257
    gPool1p19_pool19_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0262 : BasePool := (.leaf ⟨((3995, 2380, 1360), (1460,
    187,
    -4616), (-2320, 4216, -563)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0263 : BasePool := (.leaf ⟨((2725, -3808, 1244), (-4000,
    -2669, 592),
    (220, -1360, -4645)), 4, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0264 : BasePool := (.node gPool1p19_pool19_part_0262
    gPool1p19_pool19_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0265 : BasePool := (.leaf ⟨((-1915, 2236, -3848), (-4420,
    -1445,
    1360), (-520, 4048, 2611)), 4, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0266 : BasePool := (.leaf ⟨((-4165, -680, 2380), (-1496,
    4403, -1360),
    (-1972, -1904, -3995)), 4, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0267 : BasePool := (.node gPool1p19_pool19_part_0265
    gPool1p19_pool19_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0268 : BasePool := (.node gPool1p19_pool19_part_0264
    gPool1p19_pool19_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0269 : BasePool := (.node gPool1p19_pool19_part_0261
    gPool1p19_pool19_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0270 : BasePool := (.leaf ⟨((-2511, -1998, -3630),
    (2202, -4239, 810), (-3510, -1230, 3105)), 0, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0271 : BasePool := (.leaf ⟨((3969, 1770, 2142), (450,
    -4095, 2550), (2742, -1890, -3519)), 0, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0272 : BasePool := (.node gPool1p19_pool19_part_0270
    gPool1p19_pool19_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0273 : BasePool := (.leaf ⟨((-4767, 306, -810), (630,
    4335, -2070), (594, -2142, -4305)), 0, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0274 : BasePool := (.leaf ⟨((945, 3738, -2934), (3330,
    -2655,
    -2310), (-3390, -1566, -3087)), 0, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0275 : BasePool := (.node gPool1p19_pool19_part_0273
    gPool1p19_pool19_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0276 : BasePool := (.node gPool1p19_pool19_part_0272
    gPool1p19_pool19_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0277 : BasePool := (.leaf ⟨((-2555, -680, -4060),
    (-1960, 4403, 496), (3620, 1904, -2597)), 2, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0278 : BasePool := (.leaf ⟨((3421, 3020, -1628), (3428,
    -2915, 1796), (140, -2420, -4195)), 3, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0279 : BasePool := (.node gPool1p19_pool19_part_0277
    gPool1p19_pool19_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0280 : BasePool := (.leaf ⟨((1445, -4160, -2020),
    (-4352, -1939, 880), (-1564, 1552, -4315)), 3, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0281 : BasePool := (.leaf ⟨((-805, -2848, -3836),
    (-2240, 3661, -2248), (4220, 1400, -1925)), 2, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0282 : BasePool := (.node gPool1p19_pool19_part_0280
    gPool1p19_pool19_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0283 : BasePool := (.node gPool1p19_pool19_part_0279
    gPool1p19_pool19_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0284 : BasePool := (.node gPool1p19_pool19_part_0276
    gPool1p19_pool19_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0285 : BasePool := (.node gPool1p19_pool19_part_0269
    gPool1p19_pool19_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0286 : BasePool := (.leaf ⟨((-1075, -4688, 584), (2000,
    91,
    4412), (-4280, 1220, 1915)), 3, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0287 : BasePool := (.leaf ⟨((-595, -1400, -4600), (4760,
    -827, -364), (-680, -4564, 1477)), 3, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0288 : BasePool := (.node gPool1p19_pool19_part_0286
    gPool1p19_pool19_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0289 : BasePool := (.leaf ⟨((-4655, -1178, -646), (190,
    1729, -4522), (1330, -4370, -1615)), 2, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0290 : BasePool := (.leaf ⟨((-95,
    -4370, 2090), (950, 2033, 4294), (-4750, 494, 817)), 2, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0291 : BasePool := (.node gPool1p19_pool19_part_0289
    gPool1p19_pool19_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0292 : BasePool := (.node gPool1p19_pool19_part_0288
    gPool1p19_pool19_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0293 : BasePool := (.leaf ⟨((3519, 2550, -2142), (-2958,
    3825, -306), (1530, 1530, 4335)), 0, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0294 : BasePool := (.leaf ⟨((3043,
    2380, 2924), (476, 3485, -3332), (-3740, 2380, 1955)), 2, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0295 : BasePool := (.node gPool1p19_pool19_part_0293
    gPool1p19_pool19_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0296 : BasePool := (.leaf ⟨((595,
    -3400, 3400), (-4760, -901, -68), (680, -3332, -3451)), 3, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0297 : BasePool := (.leaf ⟨((4195, 460,
    -2380), (140, -4795, -680), (-2420, 520, -4165)), 2, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0298 : BasePool := (.node gPool1p19_pool19_part_0296
    gPool1p19_pool19_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0299 : BasePool := (.node gPool1p19_pool19_part_0295
    gPool1p19_pool19_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0300 : BasePool := (.node gPool1p19_pool19_part_0292
    gPool1p19_pool19_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0301 : BasePool := (.leaf ⟨((-3805, -2740, -1220),
    (-2060,
    955, 4280), (-2180, 3880, -1915)), 2, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0302 : BasePool := (.leaf ⟨((-945, -4590, 1230), (3330,
    255,
    3510), (-3390, 1530, 3105)), 0, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0303 : BasePool := (.node gPool1p19_pool19_part_0301
    gPool1p19_pool19_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0304 : BasePool := (.leaf ⟨((-4645, -1360, 220), (-640,
    1445, -4580), (1220, -4420, -1565)), 2, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0305 : BasePool := (.leaf ⟨((845, -4760, 320), (-1640,
    -595,
    -4520), (4480, 680, -1715)), 3, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0306 : BasePool := (.node gPool1p19_pool19_part_0304
    gPool1p19_pool19_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0307 : BasePool := (.node gPool1p19_pool19_part_0303
    gPool1p19_pool19_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0308 : BasePool := (.leaf ⟨((849, -3582, 3150), (-1818,
    -3201, -3150), (4410, -630, -1905)), 0, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0309 : BasePool := (.leaf ⟨((-255, 4590, 1530), (4806,
    417,
    -450), (-558, 1494, -4575)), 0, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0310 : BasePool := (.node gPool1p19_pool19_part_0308
    gPool1p19_pool19_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0311 : BasePool := (.leaf ⟨((-2655, -2550, -3150), (3150,
    1071, -3522), (2550, -3978, 1071)), 0, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0312 : BasePool := (.leaf ⟨((945, 4410, 1770), (3390,
    639,
    -3402), (-3330, 1902, -2961)), 0, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0313 : BasePool := (.node gPool1p19_pool19_part_0311
    gPool1p19_pool19_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0314 : BasePool := (.node gPool1p19_pool19_part_0310
    gPool1p19_pool19_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0315 : BasePool := (.node gPool1p19_pool19_part_0307
    gPool1p19_pool19_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0316 : BasePool := (.node gPool1p19_pool19_part_0300
    gPool1p19_pool19_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0317 : BasePool := (.node gPool1p19_pool19_part_0285
    gPool1p19_pool19_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0318 : BasePool := (.leaf ⟨((1309, 4012, -2380), (4220,
    35,
    2380), (1988, -2716,
    -3485)), 2, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0319 : BasePool := (.leaf ⟨((-1915, -520, 4420), (-3848,
    2611, -1360), (-2236, -4048,
    -1445)), 2, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0320 : BasePool := (.node gPool1p19_pool19_part_0318
    gPool1p19_pool19_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0321 : BasePool := (.leaf ⟨((-1363, -4216, 1960), (1816,
    -2363, -3820), (4280,
    -340, 2245)), 2, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0322 : BasePool := (.leaf ⟨((2363, -1684, 3880), (-2516,
    3013, 2840), (-3400, -3400,
    595)), 2, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0323 : BasePool := (.node gPool1p19_pool19_part_0321
    gPool1p19_pool19_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0324 : BasePool := (.node gPool1p19_pool19_part_0320
    gPool1p19_pool19_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0325 : BasePool := (.leaf ⟨((-805, -1660, 4480), (-4220,
    -1883, -1456),
    (2240, -4144, -1133)), 2, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0326 : BasePool := (.leaf ⟨((-3299, 3332, -1220), (340,
    1955, 4420), (3532,
    2924, -1565)), 3, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0327 : BasePool := (.node gPool1p19_pool19_part_0325
    gPool1p19_pool19_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0328 : BasePool := (.leaf ⟨((2125, 3776, -2168), (2720,
    -3035, -2620),
    (-3400, -68, -3451)), 3, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0329 : BasePool := (.leaf ⟨((-703, -646, 4750), (-3154,
    -3553, -950), (3610,
    -3230, 95)), 2, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0330 : BasePool := (.node gPool1p19_pool19_part_0328
    gPool1p19_pool19_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0331 : BasePool := (.node gPool1p19_pool19_part_0327
    gPool1p19_pool19_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0332 : BasePool := (.node gPool1p19_pool19_part_0324
    gPool1p19_pool19_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0333 : BasePool := (.leaf ⟨((-3485, -2380, 2380), (-3332,
    1955,
    -2924), (476, -3740, -3043)), 3, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0334 : BasePool := (.leaf ⟨((4335, 630, -2070), (-1530,
    -2385,
    -3930), (-1530, 4170, -1935)), 0, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0335 : BasePool := (.node gPool1p19_pool19_part_0333
    gPool1p19_pool19_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0336 : BasePool := (.leaf ⟨((-1615, 4294, -1558), (-3230,
    95, 3610), (3230, 2242, 2831)), 3, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0337 : BasePool := (.leaf ⟨((-4095, 282, -2574), (-1170,
    4095,
    2310), (2310, 2574, -3393)), 0, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0338 : BasePool := (.node gPool1p19_pool19_part_0336
    gPool1p19_pool19_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0339 : BasePool := (.node gPool1p19_pool19_part_0335
    gPool1p19_pool19_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0340 : BasePool := (.leaf ⟨((-4335, 2034, -738), (1530,
    1713, -4266), (-1530, -4050, -2175)), 0, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0341 : BasePool := (.leaf ⟨((-485, 4480, -1780), (-3616,
    845,
    3112), (3188, 1640, 3259)), 2, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0342 : BasePool := (.node gPool1p19_pool19_part_0340
    gPool1p19_pool19_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0343 : BasePool := (.leaf ⟨((-595, -2632, 4024), (-4760,
    -251,
    -868), (680, -4060, -2555)), 2, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0344 : BasePool := (.leaf ⟨((-1955, -340, -4420), (2380,
    3995,
    -1360), (3740, -2720, -1445)), 4, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0345 : BasePool := (.node gPool1p19_pool19_part_0343
    gPool1p19_pool19_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0346 : BasePool := (.node gPool1p19_pool19_part_0342
    gPool1p19_pool19_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0347 : BasePool := (.node gPool1p19_pool19_part_0339
    gPool1p19_pool19_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0348 : BasePool := (.node gPool1p19_pool19_part_0332
    gPool1p19_pool19_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0349 : BasePool := (.leaf ⟨((3043,
    -3740, 476), (-2924, -1955, 3332), (-2380, -2380, -3485)), 2, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0350 : BasePool := (.leaf ⟨((2363, 340,
    4216), (2516, -3995, -1088), (3400, 2720, -2125)), 4, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0351 : BasePool := (.node gPool1p19_pool19_part_0349
    gPool1p19_pool19_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0352 : BasePool := (.leaf ⟨((1935, 1530,
    4170), (-2070, 4335, -630), (-3930, -1530, 2385)), 0, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0353 : BasePool := (.leaf ⟨((-3043, -476, 3740),
    (-2380, -3485, -2380), (2924, -3332, 1955)), 3, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0354 : BasePool := (.node gPool1p19_pool19_part_0352
    gPool1p19_pool19_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0355 : BasePool := (.node gPool1p19_pool19_part_0351
    gPool1p19_pool19_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0356 : BasePool := (.leaf ⟨((2363,
    3400, 2516), (-4216, 2125, 1088), (-340, -2720, 3995)), 3, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0357 : BasePool := (.leaf ⟨((-255, 3978,
    -2754), (4770, -255, -810), (-810, -2754, -3903)), 0, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0358 : BasePool := (.node gPool1p19_pool19_part_0356
    gPool1p19_pool19_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0359 : BasePool := (.leaf ⟨((-2995,
    -1120, 3640), (-1120, 4685, 520), (-3640, -520, -3155)), 2, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0360 : BasePool := (.leaf ⟨((1955, -4060,
    1780), (3740, 2555, 1720), (-2380, 680, 4165)), 2, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0361 : BasePool := (.node gPool1p19_pool19_part_0359
    gPool1p19_pool19_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0362 : BasePool := (.node gPool1p19_pool19_part_0358
    gPool1p19_pool19_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0363 : BasePool := (.node gPool1p19_pool19_part_0355
    gPool1p19_pool19_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0364 : BasePool := (.leaf ⟨((-355, 340, -4820), (-2740,
    -3995, -80), (-3980, 2720, 485)), 4, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0365 : BasePool := (.leaf ⟨((2125,
    -3400, 2720), (1720, -2125, -4000), (4000, 2720, 275)), 4, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0366 : BasePool := (.node gPool1p19_pool19_part_0364
    gPool1p19_pool19_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0367 : BasePool := (.leaf ⟨((-495,
    -690, -4770), (4554, 1503, -690), (1578, -4554, 495)), 0, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0368 : BasePool := (.leaf ⟨((-1041, -4662,
    810), (-4338, 609, -2070), (1890, -1170, -4305)), 0, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0369 : BasePool := (.node gPool1p19_pool19_part_0367
    gPool1p19_pool19_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0370 : BasePool := (.node gPool1p19_pool19_part_0366
    gPool1p19_pool19_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0371 : BasePool := (.leaf ⟨((-3299, -1220, 3332), (-3532,
    1565, -2924), (-340, -4420, -1955)), 2, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0372 : BasePool := (.leaf ⟨((-275, -2720, -4000), (-224,
    -3995, 2732), (-4832, 340, 101)), 2, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0373 : BasePool := (.node gPool1p19_pool19_part_0371
    gPool1p19_pool19_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0374 : BasePool := (.leaf ⟨((-221, 4420, -1972), (-2572,
    1565, 3796), (4100, 1220, 2275)), 2, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0375 : BasePool := (.leaf ⟨((1445,
    -880, 4540), (4624, 205, -1432), (68, 4760, 901)), 2, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0376 : BasePool := (.node gPool1p19_pool19_part_0374
    gPool1p19_pool19_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0377 : BasePool := (.node gPool1p19_pool19_part_0373
    gPool1p19_pool19_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0378 : BasePool := (.node gPool1p19_pool19_part_0370
    gPool1p19_pool19_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0379 : BasePool := (.node gPool1p19_pool19_part_0363
    gPool1p19_pool19_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0380 : BasePool := (.node gPool1p19_pool19_part_0348
    gPool1p19_pool19_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0381 : BasePool := (.node gPool1p19_pool19_part_0317
    gPool1p19_pool19_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0382 : BasePool := (.leaf ⟨((-2333, 3244, -2740), (-1244,
    2467, 3980), (4060, 2620, -355)),
    2, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0383 : BasePool := (.leaf ⟨((-2275, -1972, 3796), (-4100,
    -221, -2572), (1220, -4420, -1565)), 2, 6,
    2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0384 : BasePool := (.node gPool1p19_pool19_part_0382
    gPool1p19_pool19_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0385 : BasePool := (.leaf ⟨((2405, -1300, 4000), (-620,
    -4667, -1144), (4160, 56, -2483)), 2, 6,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0386 : BasePool := (.leaf ⟨((595, -56, 4808), (-680,
    4795,
    140), (-4760, -692, 581)), 2, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0387 : BasePool := (.node gPool1p19_pool19_part_0385
    gPool1p19_pool19_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0388 : BasePool := (.node gPool1p19_pool19_part_0384
    gPool1p19_pool19_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0389 : BasePool := (.leaf ⟨((1741, -3112, 3280), (4520,
    1285, -1180), (-112, 3484, 3365)), 3, 1, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0390 : BasePool := (.leaf ⟨((2483, -56, 4160), (1144,
    4667,
    -620), (-4000, 1300, 2405)), 3, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0391 : BasePool := (.node gPool1p19_pool19_part_0389
    gPool1p19_pool19_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0392 : BasePool := (.leaf ⟨((581, 1720, -4492), (1192,
    -4435, -1544), (-4660, -920, -955)), 3, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0393 : BasePool := (.leaf ⟨((4027, 1460, -2264), (-2060,
    -955, -4280), (-1736, 4520, -173)), 3, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0394 : BasePool := (.node gPool1p19_pool19_part_0392
    gPool1p19_pool19_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0395 : BasePool := (.node gPool1p19_pool19_part_0391
    gPool1p19_pool19_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0396 : BasePool := (.node gPool1p19_pool19_part_0388
    gPool1p19_pool19_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0397 : BasePool := (.leaf ⟨((-221, -4420, 1972), (2572,
    1565, 3796), (-4100, 1220, 2275)),
    3, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0398 : BasePool := (.leaf ⟨((-3931, 880, -2692), (1808,
    -2765, -3544), (-2180, -3880, 1915)), 3, 3,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0399 : BasePool := (.node gPool1p19_pool19_part_0397
    gPool1p19_pool19_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0400 : BasePool := (.leaf ⟨((1531, 392, -4580), (3560,
    -3155, 920), (-2908, -3656, -1285)), 3, 4,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0401 : BasePool := (.leaf ⟨((2395, -4060, 1120), (2212,
    2309, 3640), (-3584, -1288, 2995)), 3, 4, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0402 : BasePool := (.node gPool1p19_pool19_part_0400
    gPool1p19_pool19_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0403 : BasePool := (.node gPool1p19_pool19_part_0399
    gPool1p19_pool19_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0404 : BasePool := (.leaf ⟨((595, 4760, -680), (4600,
    -763,
    -1316), (-1400, -484, -4613)), 3,
    6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0405 : BasePool := (.leaf ⟨((-2509, -2312, -3440), (520,
    -4165, 2420), (-4112, 884, 2405)), 4, 1, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0406 : BasePool := (.node gPool1p19_pool19_part_0404
    gPool1p19_pool19_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0407 : BasePool := (.leaf ⟨((901, 68, 4760), (-4540,
    -1445,
    880), (1432, -4624, -205)), 4, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0408 : BasePool := (.leaf ⟨((-4627, -1136, 880), (464,
    1627,
    4540), (-1360, 4420, -1445)), 4, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0409 : BasePool := (.node gPool1p19_pool19_part_0407
    gPool1p19_pool19_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0410 : BasePool := (.node gPool1p19_pool19_part_0406
    gPool1p19_pool19_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0411 : BasePool := (.node gPool1p19_pool19_part_0403
    gPool1p19_pool19_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0412 : BasePool := (.node gPool1p19_pool19_part_0396
    gPool1p19_pool19_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0413 : BasePool := (.leaf ⟨((-1939, -4160, 1552), (4352,
    -1445, 1564), (-880, 2020,
    4315)), 4, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0414 : BasePool := (.leaf ⟨((255, 1530, -4590), (-4590,
    -1377, -714), (-1530, 4386, 1377)),
    0, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0415 : BasePool := (.node gPool1p19_pool19_part_0413
    gPool1p19_pool19_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0416 : BasePool := (.leaf ⟨((1935, -1530, 4170), (2070,
    4335, 630), (-3930, 1530, 2385)), 0,
    0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0417 : BasePool := (.leaf ⟨((-2765, 680, -3920), (3880,
    -595, -2840), (-880, -4760, -205)), 3, 0, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0418 : BasePool := (.node gPool1p19_pool19_part_0416
    gPool1p19_pool19_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0419 : BasePool := (.node gPool1p19_pool19_part_0415
    gPool1p19_pool19_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0420 : BasePool := (.leaf ⟨((-3439, 1102, 3230), (2090,
    -2945, 3230), (2698, 3686, 1615)),
    3, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0421 : BasePool := (.leaf ⟨((-3077, -1564, 3400), (3740,
    -1445, 2720), (136, 4352, 2125)), 3, 4, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0422 : BasePool := (.node gPool1p19_pool19_part_0420
    gPool1p19_pool19_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0423 : BasePool := (.leaf ⟨((955, -2740, 3880), (-2060,
    -3805, -2180), (4280, -1220, -1915)), 3, 0,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0424 : BasePool := (.leaf ⟨((-355, 1540, -4580), (-4060,
    2395, 1120), (2620, 3920, 1115)), 4, 0, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0425 : BasePool := (.node gPool1p19_pool19_part_0423
    gPool1p19_pool19_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0426 : BasePool := (.node gPool1p19_pool19_part_0422
    gPool1p19_pool19_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0427 : BasePool := (.node gPool1p19_pool19_part_0419
    gPool1p19_pool19_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0428 : BasePool := (.leaf ⟨((2385, 1530, 3930), (3714,
    1377,
    -2790), (-1998, 4386,
    -495)), 0, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0429 : BasePool := (.leaf ⟨((-849, 18, 4770), (4518,
    -1551,
    810), (1530, 4590, 255)), 0, 1,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0430 : BasePool := (.node gPool1p19_pool19_part_0428
    gPool1p19_pool19_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0431 : BasePool := (.leaf ⟨((1521, -2310, -3978), (450,
    -4095, 2550), (-4578, -1170, -1071)), 0,
    3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0432 : BasePool := (.leaf ⟨((3903, 810, -2754), (2754,
    255,
    3978), (810, -4770, -255)), 0, 3, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0433 : BasePool := (.node gPool1p19_pool19_part_0431
    gPool1p19_pool19_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0434 : BasePool := (.node gPool1p19_pool19_part_0430
    gPool1p19_pool19_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0435 : BasePool := (.leaf ⟨((3485, 2380, -2380), (1148,
    -4061, -2380), (-3164, 1148,
    -3485)), 3, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0436 : BasePool := (.leaf ⟨((3997, -1804, -2060), (-796,
    -4253, 2180), (-2620, -1460,
    -3805)), 3, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0437 : BasePool := (.node gPool1p19_pool19_part_0435
    gPool1p19_pool19_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0438 : BasePool := (.leaf ⟨((2629, 2420, -3272), (-1972,
    4165, 1496), (3560, 520,
    3245)), 3, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0439 : BasePool := (.leaf ⟨((109, 1088, 4720), (2560,
    3995,
    -980), (-4112, 2516, -485)), 3,
    4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0440 : BasePool := (.node gPool1p19_pool19_part_0438
    gPool1p19_pool19_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0441 : BasePool := (.node gPool1p19_pool19_part_0437
    gPool1p19_pool19_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0442 : BasePool := (.node gPool1p19_pool19_part_0434
    gPool1p19_pool19_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0443 : BasePool := (.node gPool1p19_pool19_part_0427
    gPool1p19_pool19_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0444 : BasePool := (.node gPool1p19_pool19_part_0412
    gPool1p19_pool19_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0445 : BasePool := (.leaf ⟨((3245, 520, -3560), (-1496,
    -4165,
    -1972), (-3272, 2420, -2629)), 4, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0446 : BasePool := (.leaf ⟨((1915, -520, -4420), (3848,
    2611, 1360),
    (2236, -4048, 1445)), 4, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0447 : BasePool := (.node gPool1p19_pool19_part_0445
    gPool1p19_pool19_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0448 : BasePool := (.leaf ⟨((-901, -3332, 3400), (-2180,
    3365, 2720),
    (-4232, -1024, -2125)), 4, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0449 : BasePool := (.leaf ⟨((3995, -1088, -2516), (2240,
    3859, 1888),
    (1580, -2720, 3685)), 4, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0450 : BasePool := (.node gPool1p19_pool19_part_0448
    gPool1p19_pool19_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0451 : BasePool := (.node gPool1p19_pool19_part_0447
    gPool1p19_pool19_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0452 : BasePool := (.leaf ⟨((4195, 2380, -460), (2420,
    -4165,
    520), (-140, -680, -4795)), 2, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0453 : BasePool := (.leaf ⟨((-901, -68, -4760), (-3332,
    -3451, 680),
    (-3400, 3400, 595)), 4, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0454 : BasePool := (.node gPool1p19_pool19_part_0452
    gPool1p19_pool19_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0455 : BasePool := (.leaf ⟨((-3995, 1088, 2516), (-2720,
    -2125, -3400),
    (340, -4216, 2363)), 4, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0456 : BasePool := (.leaf ⟨((-495, -4386, 1998), (-2790,
    -1377, -3714), (3930,
    -1530, -2385)), 0, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0457 : BasePool := (.node gPool1p19_pool19_part_0455
    gPool1p19_pool19_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0458 : BasePool := (.node gPool1p19_pool19_part_0454
    gPool1p19_pool19_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0459 : BasePool := (.node gPool1p19_pool19_part_0451
    gPool1p19_pool19_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0460 : BasePool := (.leaf ⟨((3681, 2310, 2142), (3150,
    -2655, -2550), (-42, 3330, -3519)), 0, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0461 : BasePool := (.leaf ⟨((2851, 668, -3860), (-2060,
    -3805,
    -2180), (-3332, 2924, -1955)), 3, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0462 : BasePool := (.node gPool1p19_pool19_part_0460
    gPool1p19_pool19_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0463 : BasePool := (.leaf ⟨((901, 3068, 3640), (4420,
    -1915, 520), (1768, 3224, -3155)), 3, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0464 : BasePool := (.leaf ⟨((2405, 1300, -4000), (620,
    -4667,
    -1144), (-4160, 56, -2483)), 3, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0465 : BasePool := (.node gPool1p19_pool19_part_0463
    gPool1p19_pool19_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0466 : BasePool := (.node gPool1p19_pool19_part_0462
    gPool1p19_pool19_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0467 : BasePool := (.leaf ⟨((3245, -1496, -3272),
    (520, -4165, 2420), (-3560, -1972, -2629)), 4, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0468 : BasePool := (.leaf ⟨((1615, 1330, 4370), (-3230,
    -2945, 2090), (3230, -3610, -95)), 2, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0469 : BasePool := (.node gPool1p19_pool19_part_0467
    gPool1p19_pool19_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0470 : BasePool := (.leaf ⟨((-945, -1230, -4590), (3390,
    3105, -1530), (3330, -3510, 255)), 0, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0471 : BasePool := (.leaf ⟨((-95, -3610, 3230), (2242,
    2831,
    3230), (-4294, 1558, 1615)), 4, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0472 : BasePool := (.node gPool1p19_pool19_part_0470
    gPool1p19_pool19_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0473 : BasePool := (.node gPool1p19_pool19_part_0469
    gPool1p19_pool19_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0474 : BasePool := (.node gPool1p19_pool19_part_0466
    gPool1p19_pool19_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0475 : BasePool := (.node gPool1p19_pool19_part_0459
    gPool1p19_pool19_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0476 : BasePool := (.leaf ⟨((-3825,
    -1530, 2550), (-2754, 255, -3978), (1122, -4590, -1071)), 0, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0477 : BasePool := (.leaf ⟨((-2765, -680,
    3920), (-3880, -595, -2840), (880, -4760, -205)), 2, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0478 : BasePool := (.node gPool1p19_pool19_part_0476
    gPool1p19_pool19_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0479 : BasePool := (.leaf ⟨((-2511, 1998,
    3630), (-2202, -4239, 810), (3510, -1230, 3105)), 0, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0480 : BasePool := (.leaf ⟨((3825, -150, 2970),
    (-2550, -2655, 3150), (1530, -4050, -2175)), 0, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0481 : BasePool := (.node gPool1p19_pool19_part_0479
    gPool1p19_pool19_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0482 : BasePool := (.node gPool1p19_pool19_part_0478
    gPool1p19_pool19_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0483 : BasePool := (.leaf ⟨((4257,
    2226, -630), (630, -2385, -4170), (-2226, 3582, -2385)), 0, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0484 : BasePool := (.leaf ⟨((-3931, -880,
    2692), (-1808, -2765, -3544), (2180, -3880, 1915)), 2, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0485 : BasePool := (.node gPool1p19_pool19_part_0483
    gPool1p19_pool19_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0486 : BasePool := (.leaf ⟨((95,
    -4750, -950), (-4750, 95, -950), (950, 950, -4655)), 2, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0487 : BasePool := (.leaf ⟨((-4655, 1178,
    646), (-190, 1729, -4522), (-1330, -4370, -1615)), 3, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0488 : BasePool := (.node gPool1p19_pool19_part_0486
    gPool1p19_pool19_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0489 : BasePool := (.node gPool1p19_pool19_part_0485
    gPool1p19_pool19_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0490 : BasePool := (.node gPool1p19_pool19_part_0482
    gPool1p19_pool19_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0491 : BasePool := (.leaf ⟨((-1445, 2720, 3740), (4352,
    2125, 136), (-1564, 3400, -3077)), 4, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0492 : BasePool := (.leaf ⟨((-945,
    4590, -1230), (-3330, 255, 3510), (3390, 1530, 3105)), 0, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0493 : BasePool := (.node gPool1p19_pool19_part_0491
    gPool1p19_pool19_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0494 : BasePool := (.leaf ⟨((4403,
    -1496, -1360), (-680, -4165, 2380), (-1904, -1972, -3995)), 3, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0495 : BasePool := (.leaf ⟨((-3859,
    1088, 2720), (1088, 4709, -340), (-2720, 340, -3995)), 1, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0496 : BasePool := (.node gPool1p19_pool19_part_0494
    gPool1p19_pool19_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0497 : BasePool := (.node gPool1p19_pool19_part_0493
    gPool1p19_pool19_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0498 : BasePool := (.leaf ⟨((187, -4760, -884), (-4216,
    -595, 2312), (-2380, 680, -4165)), 1, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0499 : BasePool := (.leaf ⟨((3043,
    -2924, 2380), (3740, 1955, -2380), (476, 3332, 3485)), 1, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0500 : BasePool := (.node gPool1p19_pool19_part_0498
    gPool1p19_pool19_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0501 : BasePool := (.leaf ⟨((-901,
    4420, -1768), (4420, 1445, 1360), (1768, -1360, -4301)), 3, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0502 : BasePool := (.leaf ⟨((-703, 4750,
    -646), (3610, 95, -3230), (-3154, -950, -3553)), 3, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0503 : BasePool := (.node gPool1p19_pool19_part_0501
    gPool1p19_pool19_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0504 : BasePool := (.node gPool1p19_pool19_part_0500
    gPool1p19_pool19_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0505 : BasePool := (.node gPool1p19_pool19_part_0497
    gPool1p19_pool19_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0506 : BasePool := (.node gPool1p19_pool19_part_0490
    gPool1p19_pool19_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0507 : BasePool := (.node gPool1p19_pool19_part_0475
    gPool1p19_pool19_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0508 : BasePool := (.node gPool1p19_pool19_part_0444
    gPool1p19_pool19_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0509 : BasePool := (.node gPool1p19_pool19_part_0381
    gPool1p19_pool19_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p19_pool19_part_0510 : BasePool := (.node gPool1p19_pool19_part_0254
    gPool1p19_pool19_part_0509)

/-- Generated certificate root. -/
noncomputable def pool19 : BasePool := gPool1p19_pool19_part_0510

theorem pool19_ok : poolValid 17 19 dirs17 dirs19 pool19 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
