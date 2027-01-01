/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p16 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool16` for the quad geo pool3p16 case. -/
noncomputable abbrev gPool3p16_pool16_part_0000 : BasePool := (.leaf ⟨((4465, 5878, -446), (-1930,
    929, -7078), (-5570, 4390, 2095)), 1, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0001 : BasePool := (.leaf ⟨((3505, 5710, 3130), (-530,
    3793,
    -6326), (-6490, 2774, 2207)), 1, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0002 : BasePool := (.node gPool3p16_pool16_part_0000
    gPool3p16_pool16_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0003 : BasePool := (.leaf ⟨((1855, 7150, -350), (-6110,
    1393,
    -3926), (-3730, 1274, 6257)), 1, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0004 : BasePool := (.leaf ⟨((-4655, 1630, -5510), (1330,
    -6593,
    -3074), (-5590, -2926, 3857)), 1, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0005 : BasePool := (.node gPool3p16_pool16_part_0003
    gPool3p16_pool16_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0006 : BasePool := (.node gPool3p16_pool16_part_0002
    gPool3p16_pool16_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0007 : BasePool := (.leaf ⟨((6385, -2738, -2534),
    (3730, 4591, 4438), (-70, -5110, 5345)), 1, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0008 : BasePool := (.leaf ⟨((5615, 314, 4802), (2470,
    6145,
    -3290), (-4130, 4102, 4561)), 1, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0009 : BasePool := (.node gPool3p16_pool16_part_0007
    gPool3p16_pool16_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0010 : BasePool := (.leaf ⟨((-1025, -6986, -2198),
    (-6230,
    -335, 3970), (-3850, 2402, -5839)), 1, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0011 : BasePool := (.leaf ⟨((-7135, 974, 1682), (-1870,
    -5185,
    -4930), (530, -5182, 5249)), 1, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0012 : BasePool := (.node gPool3p16_pool16_part_0010
    gPool3p16_pool16_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0013 : BasePool := (.node gPool3p16_pool16_part_0009
    gPool3p16_pool16_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0014 : BasePool := (.node gPool3p16_pool16_part_0006
    gPool3p16_pool16_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0015 : BasePool := (.leaf ⟨((-4975, -5434,
    638), (4730, -4705, -3190), (2750, -1738, 6641)), 1, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0016 : BasePool := (.leaf ⟨((1825, 2182, 6826),
    (-4250, 6001, -782), (-5770, -3730, 2735)), 1, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0017 : BasePool := (.node gPool3p16_pool16_part_0015
    gPool3p16_pool16_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0018 : BasePool := (.leaf ⟨((3295, 4570,
    -4790), (-5510, -1073, -4814), (-3670, 5714, 2927)), 1, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0019 : BasePool := (.leaf ⟨((-7105, 2030,
    290), (-50, -1217, 7294), (2050, 7006, 1183)), 1, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0020 : BasePool := (.node gPool3p16_pool16_part_0018
    gPool3p16_pool16_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0021 : BasePool := (.node gPool3p16_pool16_part_0017
    gPool3p16_pool16_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0022 : BasePool := (.leaf ⟨((-6545,
    -3230, -1190), (2290, -2177, -6686), (2570, -6286, 2927)), 1, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0023 : BasePool := (.leaf ⟨((-4495,
    -5098, -2914), (3190, 961, -6602), (4930, -5270, 1615)), 1, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0024 : BasePool := (.node gPool3p16_pool16_part_0022
    gPool3p16_pool16_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0025 : BasePool := (.leaf ⟨((6545, -3010, 1670), (-1870,
    -97, 7154), (-2890, -6754, -847)), 1, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0026 : BasePool := (.leaf ⟨((-7055, 2158, -506), (2210,
    6719, -2158), (-170, -2210, -7055)), 1, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0027 : BasePool := (.node gPool3p16_pool16_part_0025
    gPool3p16_pool16_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0028 : BasePool := (.node gPool3p16_pool16_part_0024
    gPool3p16_pool16_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0029 : BasePool := (.node gPool3p16_pool16_part_0021
    gPool3p16_pool16_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0030 : BasePool := (.node gPool3p16_pool16_part_0014
    gPool3p16_pool16_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0031 : BasePool := (.leaf ⟨((1855, 2338, 6766), (-6110,
    4159, 238), (-3730, -5650, 2975)),
    1, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0032 : BasePool := (.leaf ⟨((6385, 1666, -3338), (3730,
    -2975, 5650), (-70, -6562, -3409)), 1, 6,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0033 : BasePool := (.node gPool3p16_pool16_part_0031
    gPool3p16_pool16_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0034 : BasePool := (.leaf ⟨((-6545, -986, 3298), (-3430,
    2465, -6070), (-290, -6902, -2639)), 1,
    6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0035 : BasePool := (.leaf ⟨((-3745, 2414, -5902), (6370,
    1105, -3590), (-290, -6902, -2639)), 1, 6, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0036 : BasePool := (.node gPool3p16_pool16_part_0034
    gPool3p16_pool16_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0037 : BasePool := (.node gPool3p16_pool16_part_0033
    gPool3p16_pool16_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0038 : BasePool := (.leaf ⟨((-4945, -5110, 2030), (-5110,
    3263, -4234), (2030, -4234,
    -5713)), 1, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0039 : BasePool := (.leaf ⟨((4255, 4786, -3698), (4030,
    -5615, -2630), (-4510, -502,
    -5839)), 1, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0040 : BasePool := (.node gPool3p16_pool16_part_0038
    gPool3p16_pool16_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0041 : BasePool := (.leaf ⟨((-1855, -7150, 350), (-1870,
    833, 7106), (-6910, 1694,
    -2017)), 1, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0042 : BasePool := (.leaf ⟨((-1855, -7126, -682), (-5930,
    1135, 4270), (-4010, 1618,
    -5999)), 1, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0043 : BasePool := (.node gPool3p16_pool16_part_0041
    gPool3p16_pool16_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0044 : BasePool := (.node gPool3p16_pool16_part_0040
    gPool3p16_pool16_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0045 : BasePool := (.node gPool3p16_pool16_part_0037
    gPool3p16_pool16_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0046 : BasePool := (.leaf ⟨((2575, 6778, -1454), (-6550,
    1871,
    -2878), (-2270, 2290, 6655)), 1, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0047 : BasePool := (.leaf ⟨((-895, -3850, -6250), (-6490,
    -2527,
    2486), (-3430, 5786, -3073)), 1, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0048 : BasePool := (.node gPool3p16_pool16_part_0046
    gPool3p16_pool16_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0049 : BasePool := (.leaf ⟨((-4895, 2050, -5150), (5150,
    4223, -3214), (2050, -5714, -4223)), 1, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0050 : BasePool := (.leaf ⟨((-6305, 1210, 3670), (-3590,
    -4433, -4706), (1430, -5794, 4367)), 1, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0051 : BasePool := (.node gPool3p16_pool16_part_0049
    gPool3p16_pool16_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0052 : BasePool := (.node gPool3p16_pool16_part_0048
    gPool3p16_pool16_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0053 : BasePool := (.leaf ⟨((-5425, -4894,
    1142), (4270, -5375, -2750), (2650, -1358, 6769)), 1, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0054 : BasePool := (.leaf ⟨((-7105, 50, -2050),
    (2030, 1217, -7006), (290, -7294, -1183)), 1, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0055 : BasePool := (.node gPool3p16_pool16_part_0053
    gPool3p16_pool16_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0056 : BasePool := (.leaf ⟨((-5215, -1366,
    -5062), (1670, 6335, -3430), (4970, -3562, -4159)), 1, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0057 : BasePool := (.leaf ⟨((3695, 314, 6398),
    (-3430, 6335, 1670), (-5410, -3802, 3311)), 1, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0058 : BasePool := (.node gPool3p16_pool16_part_0056
    gPool3p16_pool16_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0059 : BasePool := (.node gPool3p16_pool16_part_0055
    gPool3p16_pool16_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0060 : BasePool := (.node gPool3p16_pool16_part_0052
    gPool3p16_pool16_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0061 : BasePool := (.node gPool3p16_pool16_part_0045
    gPool3p16_pool16_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0062 : BasePool := (.node gPool3p16_pool16_part_0030
    gPool3p16_pool16_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0063 : BasePool := (.leaf ⟨((-5185, -2386, -4702),
    (-4930,
    -145, 5510), (-1870, 6998, -1489)), 1, 6, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0064 : BasePool := (.leaf ⟨((7055, 890, 2030), (1190,
    4193,
    -5974), (-1870, 6026, 3857)), 1, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0065 : BasePool := (.node gPool3p16_pool16_part_0063
    gPool3p16_pool16_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0066 : BasePool := (.leaf ⟨((2975, 2282, 6374), (-4250,
    6049, -182), (-5270, -3590, 3745)), 1, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0067 : BasePool := (.leaf ⟨((4753, -3746, 4250), (2446,
    -3647, -5950), (5110, 5230, -1105)), 2, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0068 : BasePool := (.node gPool3p16_pool16_part_0066
    gPool3p16_pool16_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0069 : BasePool := (.node gPool3p16_pool16_part_0065
    gPool3p16_pool16_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0070 : BasePool := (.leaf ⟨((4751, -2182, 5230), (-3670,
    -6385, 670), (4318, -3026, -5185)), 2, 1,
    5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0071 : BasePool := (.leaf ⟨((-5903, 3046, -3250), (-4454,
    -4097, 4250), (-50, 5350, 5105)), 2, 1, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0072 : BasePool := (.node gPool3p16_pool16_part_0070
    gPool3p16_pool16_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0073 : BasePool := (.leaf ⟨((-4975, 2750, -4730), (5038,
    -191, -5410), (-2134, -6862, -1745)), 2, 1,
    8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0074 : BasePool := (.leaf ⟨((-4031, -5858, 2030), (-2030,
    3535, 6170), (-5858, 2806, -3535)), 2, 1, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0075 : BasePool := (.node gPool3p16_pool16_part_0073
    gPool3p16_pool16_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0076 : BasePool := (.node gPool3p16_pool16_part_0072
    gPool3p16_pool16_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0077 : BasePool := (.node gPool3p16_pool16_part_0069
    gPool3p16_pool16_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0078 : BasePool := (.leaf ⟨((3185, 230, 6670), (-3818,
    -5999, 2030), (5474, -4318,
    -2465)), 2, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0079 : BasePool := (.leaf ⟨((5809, -4538, 590), (4310,
    5105,
    -3170), (1538, 2834, 6655)),
    2, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0080 : BasePool := (.node gPool3p16_pool16_part_0078
    gPool3p16_pool16_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0081 : BasePool := (.leaf ⟨((3857, 5726, 2650), (-3074,
    -1007, 6650), (5510, -4570, 1855)),
    2, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0082 : BasePool := (.leaf ⟨((-1457, -7226, 590), (26,
    -607,
    -7370), (7250, -1450, 145)), 2, 1, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0083 : BasePool := (.node gPool3p16_pool16_part_0081
    gPool3p16_pool16_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0084 : BasePool := (.node gPool3p16_pool16_part_0080
    gPool3p16_pool16_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0085 : BasePool := (.leaf ⟨((-2639, 1798, -6670), (4550,
    5825, -230), (5198, -4186, -3185)),
    2, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0086 : BasePool := (.leaf ⟨((6671, -622, 3130), (290,
    -7105,
    -2030), (3178, 1954, -6385)), 2, 1,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0087 : BasePool := (.node gPool3p16_pool16_part_0085
    gPool3p16_pool16_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0088 : BasePool := (.leaf ⟨((1711, 3598, 6230), (2030,
    -6385, 3130), (6902, 986, -2465)), 2, 1,
    11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0089 : BasePool := (.leaf ⟨((-7217, 94, 1610), (1406,
    3983,
    6070), (-790, 6230, -3905)), 2, 1, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0090 : BasePool := (.node gPool3p16_pool16_part_0088
    gPool3p16_pool16_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0091 : BasePool := (.node gPool3p16_pool16_part_0087
    gPool3p16_pool16_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0092 : BasePool := (.node gPool3p16_pool16_part_0084
    gPool3p16_pool16_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0093 : BasePool := (.node gPool3p16_pool16_part_0077
    gPool3p16_pool16_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0094 : BasePool := (.leaf ⟨((6673, 2014, -2470), (2014,
    1777, 6890), (2470,
    -6890, 1055)), 2, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0095 : BasePool := (.leaf ⟨((6385, -1370, 3470), (-3722,
    -1871, 6110), (-254, -7022,
    -2305)), 2, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0096 : BasePool := (.node gPool3p16_pool16_part_0094
    gPool3p16_pool16_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0097 : BasePool := (.leaf ⟨((1055, 7190, -1370), (4682,
    401,
    5710), (5626, -1682,
    -4495)), 2, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0098 : BasePool := (.leaf ⟨((1729, 22, 7190), (5590,
    -4655,
    -1330), (4522, 5746, -1105)),
    2, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0099 : BasePool := (.node gPool3p16_pool16_part_0097
    gPool3p16_pool16_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0100 : BasePool := (.node gPool3p16_pool16_part_0096
    gPool3p16_pool16_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0101 : BasePool := (.leaf ⟨((6305, 3590, -1430), (3862,
    -5759, 2570), (134, -2938,
    -6785)), 2, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0102 : BasePool := (.leaf ⟨((-4369, -5542, -2210), (3190,
    145, -6670), (5042, -4894,
    2305)), 2, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0103 : BasePool := (.node gPool3p16_pool16_part_0101
    gPool3p16_pool16_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0104 : BasePool := (.leaf ⟨((-5423, 3886, -3190), (-2686,
    1727, 6670), (4250,
    6050, 145)), 2, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0105 : BasePool := (.leaf ⟨((-4063, -6034, 1330), (-1666,
    -463, -7190), (5950, -4250,
    -1105)), 2, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0106 : BasePool := (.node gPool3p16_pool16_part_0104
    gPool3p16_pool16_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0107 : BasePool := (.node gPool3p16_pool16_part_0103
    gPool3p16_pool16_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0108 : BasePool := (.node gPool3p16_pool16_part_0100
    gPool3p16_pool16_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0109 : BasePool := (.leaf ⟨((-3295, -3670, -5510),
    (-3046,
    6305,
    -2378), (5878, 1210, -4321)), 2, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0110 : BasePool := (.leaf ⟨((-7183, 470, -1694), (1190,
    6545, -3230),
    (1294, -3410, -6433)), 2, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0111 : BasePool := (.node gPool3p16_pool16_part_0109
    gPool3p16_pool16_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0112 : BasePool := (.leaf ⟨((7009, -2330, 362), (-1462,
    -5185,
    -5066), (1850, 4730, -5375)), 2, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0113 : BasePool := (.leaf ⟨((-3311, -4550, -4798),
    (-6602,
    2575,
    2114), (370, 5230, -5215)), 2, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0114 : BasePool := (.node gPool3p16_pool16_part_0112
    gPool3p16_pool16_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0115 : BasePool := (.node gPool3p16_pool16_part_0111
    gPool3p16_pool16_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0116 : BasePool := (.leaf ⟨((-7199, -1610, 518), (518,
    -4255, -6026), (1610, -5830, 4255)), 2, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0117 : BasePool := (.leaf ⟨((2015, 3170, 6370), (-6434,
    -2015, 3038), (3038, -6370, 2209)), 2, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0118 : BasePool := (.node gPool3p16_pool16_part_0116
    gPool3p16_pool16_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0119 : BasePool := (.leaf ⟨((-2353, -6970, 754),
    (-950, 1105, 7250), (-6946, 2210, -1247)), 2, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0120 : BasePool := (.leaf ⟨((4079, -1870, 5878), (5678,
    -1615, -4454), (2410, 6970, 545)), 2, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0121 : BasePool := (.node gPool3p16_pool16_part_0119
    gPool3p16_pool16_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0122 : BasePool := (.node gPool3p16_pool16_part_0118
    gPool3p16_pool16_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0123 : BasePool := (.node gPool3p16_pool16_part_0115
    gPool3p16_pool16_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0124 : BasePool := (.node gPool3p16_pool16_part_0108
    gPool3p16_pool16_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0125 : BasePool := (.node gPool3p16_pool16_part_0093
    gPool3p16_pool16_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0126 : BasePool := (.node gPool3p16_pool16_part_0062
    gPool3p16_pool16_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0127 : BasePool := (.leaf ⟨((-271, -6550, -3422), (-22,
    3425, -6554), (7390, -230, -145)), 2, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0128 : BasePool := (.leaf ⟨((3409, 5650, 3338), (-6562,
    2975, 1666), (-70, -3730, 6385)), 2, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0129 : BasePool := (.node gPool3p16_pool16_part_0127
    gPool3p16_pool16_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0130 : BasePool := (.leaf ⟨((-3631, -6070, 2158), (-2042,
    -1265, -6994), (6110, -4030, -1055)), 2, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0131 : BasePool := (.leaf ⟨((6287, 3470, -1766), (3890,
    -5455, 3130), (166, -3590, -6463)), 2, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0132 : BasePool := (.node gPool3p16_pool16_part_0130
    gPool3p16_pool16_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0133 : BasePool := (.node gPool3p16_pool16_part_0129
    gPool3p16_pool16_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0134 : BasePool := (.leaf ⟨((-5983, -2290, 3694), (590,
    -6655, -3170), (4306, -2270, 5567)), 2, 3,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0135 : BasePool := (.leaf ⟨((-3073, -6250, -2486), (3430,
    895, -6490), (5786, -3850, 2527)), 2, 3, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0136 : BasePool := (.node gPool3p16_pool16_part_0134
    gPool3p16_pool16_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0137 : BasePool := (.leaf ⟨((-6385, 2030, 3130), (-1954,
    -7105, 622), (3178, -290, 6671)), 2, 3, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0138 : BasePool := (.leaf ⟨((-1519, -2590, -6758), (5858,
    -4495, 406), (-4250, -5270, 2975)), 2, 3, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0139 : BasePool := (.node gPool3p16_pool16_part_0137
    gPool3p16_pool16_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0140 : BasePool := (.node gPool3p16_pool16_part_0136
    gPool3p16_pool16_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0141 : BasePool := (.node gPool3p16_pool16_part_0133
    gPool3p16_pool16_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0142 : BasePool := (.leaf ⟨((-2975, -5270, 4250), (5446,
    895, 4922), (-4022, 5110,
    3521)), 2, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0143 : BasePool := (.leaf ⟨((-2975, -3230, -5950),
    (-6574,
    -175, 3382), (-1618, 6650,
    -2801)), 2, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0144 : BasePool := (.node gPool3p16_pool16_part_0142
    gPool3p16_pool16_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0145 : BasePool := (.leaf ⟨((4895, 4370, -3410), (-526,
    4895, 5518), (5518,
    -3410, 3551)), 2, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0146 : BasePool := (.leaf ⟨((-3679, -5110, -3878),
    (-4522,
    -1105, 5746), (-4550,
    5230, -2575)), 2, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0147 : BasePool := (.node gPool3p16_pool16_part_0145
    gPool3p16_pool16_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0148 : BasePool := (.node gPool3p16_pool16_part_0144
    gPool3p16_pool16_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0149 : BasePool := (.leaf ⟨((-3745, -6370, -290), (-2414,
    1105,
    6902), (-5902, 3590, -2639)), 2, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0150 : BasePool := (.leaf ⟨((-7055, 1870, 1190), (1666,
    1855, 6962),
    (1462, 6910, -2191)), 2, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0151 : BasePool := (.node gPool3p16_pool16_part_0149
    gPool3p16_pool16_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0152 : BasePool := (.leaf ⟨((2465, 6230, 3130), (986,
    2975,
    -6698),
    (-6902, 2650, 161)), 2, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0153 : BasePool := (.leaf ⟨((3521, 4922, -4250), (5110,
    895,
    5270), (4022,
    -5446, -2975)), 2, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0154 : BasePool := (.node gPool3p16_pool16_part_0152
    gPool3p16_pool16_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0155 : BasePool := (.node gPool3p16_pool16_part_0151
    gPool3p16_pool16_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0156 : BasePool := (.node gPool3p16_pool16_part_0148
    gPool3p16_pool16_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0157 : BasePool := (.node gPool3p16_pool16_part_0141
    gPool3p16_pool16_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0158 : BasePool := (.leaf ⟨((-3775, 4250, -4730),
    (6358, 2431, -2890), (-106, -5542, -4895)), 2, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0159 : BasePool := (.leaf ⟨((7247, 1454, -230), (-254,
    97, -7390), (-1450, 7250, 145)), 2, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0160 : BasePool := (.node gPool3p16_pool16_part_0158
    gPool3p16_pool16_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0161 : BasePool := (.leaf ⟨((-6641, 1738, 2750), (3190,
    4705, 4730), (-638, 5434, -4975)), 2, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0162 : BasePool := (.leaf ⟨((4255, 4510, -4030), (-3698,
    5839,
    2630), (4786, 502, 5615)), 2, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0163 : BasePool := (.node gPool3p16_pool16_part_0161
    gPool3p16_pool16_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0164 : BasePool := (.node gPool3p16_pool16_part_0160
    gPool3p16_pool16_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0165 : BasePool := (.leaf ⟨((5615, 2630, 4030), (-502,
    -5839, 4510), (4786, -3698, -4255)), 2, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0166 : BasePool := (.leaf ⟨((-4031, -5642, 2570), (5510,
    -1855, 4570), (-2842, 4406, 5215)), 2, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0167 : BasePool := (.node gPool3p16_pool16_part_0165
    gPool3p16_pool16_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0168 : BasePool := (.leaf ⟨((2431, 5542, 4250), (2890,
    -4895, 4730), (6358, 106, -3775)), 2, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0169 : BasePool := (.leaf ⟨((1105, -3590, -6370), (-6902,
    -2639, 290), (-2414, 5902, -3745)), 2, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0170 : BasePool := (.node gPool3p16_pool16_part_0168
    gPool3p16_pool16_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0171 : BasePool := (.node gPool3p16_pool16_part_0167
    gPool3p16_pool16_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0172 : BasePool := (.node gPool3p16_pool16_part_0164
    gPool3p16_pool16_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0173 : BasePool := (.leaf ⟨((-5185,
    2630, 4570), (-1462, 5441, -4790), (-5066, -4262, -3295)), 2, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0174 : BasePool := (.leaf ⟨((-4369,
    -658, -5930), (-5950, 1025, 4270), (442, 7294, -1135)), 2, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0175 : BasePool := (.node gPool3p16_pool16_part_0173
    gPool3p16_pool16_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0176 : BasePool := (.leaf ⟨((5423,
    2486, -4370), (-986, -5777, -4510), (-4930, 3890, -3905)), 2, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0177 : BasePool := (.leaf ⟨((-4145,
    1450, -5950), (-4390, -5713, 1666), (-4270, 4466, 4063)), 2, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0178 : BasePool := (.node gPool3p16_pool16_part_0176
    gPool3p16_pool16_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0179 : BasePool := (.node gPool3p16_pool16_part_0175
    gPool3p16_pool16_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0180 : BasePool := (.leaf ⟨((5665, 3502, -3214), (1870,
    -6239, -3502), (-4370, 1870, -5665)), 2, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0181 : BasePool := (.leaf ⟨((-5615, -4454, -1822), (2630,
    -5185, 4570), (-4030, 2822, 5521)), 2, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0182 : BasePool := (.node gPool3p16_pool16_part_0180
    gPool3p16_pool16_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0183 : BasePool := (.leaf ⟨((4255, 4786, 3698), (4030,
    -5615, 2630), (4510, 502, -5839)), 2, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0184 : BasePool := (.leaf ⟨((4145, 6050, -950), (5630,
    -3313, 3466), (2410, -2666, -6463)), 2, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0185 : BasePool := (.node gPool3p16_pool16_part_0183
    gPool3p16_pool16_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0186 : BasePool := (.node gPool3p16_pool16_part_0182
    gPool3p16_pool16_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0187 : BasePool := (.node gPool3p16_pool16_part_0179
    gPool3p16_pool16_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0188 : BasePool := (.node gPool3p16_pool16_part_0172
    gPool3p16_pool16_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0189 : BasePool := (.node gPool3p16_pool16_part_0157
    gPool3p16_pool16_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0190 : BasePool := (.leaf ⟨((-5345, 3010, 4130), (4690,
    5263, 2234), (-2030, 4234,
    -5713)), 2, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0191 : BasePool := (.leaf ⟨((6145, 1150, 3950), (1150,
    6337,
    -3634), (-3950, 3634, 5087)),
    2, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0192 : BasePool := (.node gPool3p16_pool16_part_0190
    gPool3p16_pool16_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0193 : BasePool := (.leaf ⟨((-5375, -1358, -4894),
    (-2750,
    6769, 1142), (4270, 2650,
    -5425)), 2, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0194 : BasePool := (.leaf ⟨((1055, 6890, 2470), (-6890,
    1777, -2014), (-2470, -2014,
    6673)), 2, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0195 : BasePool := (.node gPool3p16_pool16_part_0193
    gPool3p16_pool16_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0196 : BasePool := (.node gPool3p16_pool16_part_0192
    gPool3p16_pool16_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0197 : BasePool := (.leaf ⟨((2305, 4894, 5042), (-6670,
    -145, 3190), (2210,
    -5542, 4369)), 2, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0198 : BasePool := (.leaf ⟨((4705, 5434, -1738), (-4730,
    4975, 2750), (3190, -638,
    6641)), 2, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0199 : BasePool := (.node gPool3p16_pool16_part_0197
    gPool3p16_pool16_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0200 : BasePool := (.leaf ⟨((1745, 5990, 3970), (4730,
    -4033, 4006), (5410, 1594,
    -4783)), 2, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0201 : BasePool := (.leaf ⟨((1855, 4570, 5510), (-6650,
    -1007, 3074), (2650, -5726,
    3857)), 2, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0202 : BasePool := (.node gPool3p16_pool16_part_0200
    gPool3p16_pool16_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0203 : BasePool := (.node gPool3p16_pool16_part_0199
    gPool3p16_pool16_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0204 : BasePool := (.node gPool3p16_pool16_part_0196
    gPool3p16_pool16_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0205 : BasePool := (.leaf ⟨((7265, -502, -1286), (-170,
    6511,
    -3502), (1370, 3470, 6385)), 2, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0206 : BasePool := (.leaf ⟨((-6545, 238, 3434), (3410,
    -559,
    6538),
    (470, 7370, 385)), 2, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0207 : BasePool := (.node gPool3p16_pool16_part_0205
    gPool3p16_pool16_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0208 : BasePool := (.leaf ⟨((2465, 6902, -986), (3130,
    -161,
    6698),
    (6230, -2650, -2975)), 2, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0209 : BasePool := (.leaf ⟨((-6385, 2294, -2942), (-3670,
    -2815, 5770), (670,
    6442, 3569)), 2, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0210 : BasePool := (.node gPool3p16_pool16_part_0208
    gPool3p16_pool16_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0211 : BasePool := (.node gPool3p16_pool16_part_0207
    gPool3p16_pool16_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0212 : BasePool := (.leaf ⟨((4705, 286, -5698), (1870,
    -7055, 1190),
    (-5390, -2198, -4561)), 2, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0213 : BasePool := (.leaf ⟨((2095, 6670, -2410), (-5570,
    3103, 3746),
    (4390, 754, 5903)), 2, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0214 : BasePool := (.node gPool3p16_pool16_part_0212
    gPool3p16_pool16_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0215 : BasePool := (.leaf ⟨((-7135, 1178, 1546), (230,
    -5329, 5122),
    (1930, 4990, 5105)), 2, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0216 : BasePool := (.leaf ⟨((5185, 3298, -4114), (670,
    5311,
    5102), (5230,
    -3950, 3425)), 2, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0217 : BasePool := (.node gPool3p16_pool16_part_0215
    gPool3p16_pool16_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0218 : BasePool := (.node gPool3p16_pool16_part_0214
    gPool3p16_pool16_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0219 : BasePool := (.node gPool3p16_pool16_part_0211
    gPool3p16_pool16_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0220 : BasePool := (.node gPool3p16_pool16_part_0204
    gPool3p16_pool16_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0221 : BasePool := (.leaf ⟨((-3905, 3106, -5458),
    (-4930, 2465, 4930), (3890, 6242, 769)), 2, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0222 : BasePool := (.leaf ⟨((5185, -4454, 2822), (2630,
    5615, 4030), (-4570, -1822, 5521)), 2, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0223 : BasePool := (.node gPool3p16_pool16_part_0221
    gPool3p16_pool16_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0224 : BasePool := (.leaf ⟨((4415, -1882, 5626),
    (5930, 1601, -4118), (-170, 6970, 2465)), 2, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0225 : BasePool := (.leaf ⟨((5345, -3934, 3262), (4130,
    545, -6110), (3010, 6238, 2591)), 2, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0226 : BasePool := (.node gPool3p16_pool16_part_0224
    gPool3p16_pool16_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0227 : BasePool := (.node gPool3p16_pool16_part_0223
    gPool3p16_pool16_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0228 : BasePool := (.leaf ⟨((-6895, 350, 2650),
    (1310, 6833, 2506), (-2330, 2806, -6433)), 2, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0229 : BasePool := (.leaf ⟨((6335, -3802, -314), (1670,
    3311, -6398), (3430, 5410, 3695)), 2, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0230 : BasePool := (.node gPool3p16_pool16_part_0228
    gPool3p16_pool16_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0231 : BasePool := (.leaf ⟨((2975, 6758, 406), (-4250,
    1519, 5858), (5270, -2590, 4495)), 2, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0232 : BasePool := (.leaf ⟨((-2975, 1618, -6574), (5950,
    -2801,
    -3382), (-3230, -6650, -175)), 2, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0233 : BasePool := (.node gPool3p16_pool16_part_0231
    gPool3p16_pool16_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0234 : BasePool := (.node gPool3p16_pool16_part_0230
    gPool3p16_pool16_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0235 : BasePool := (.node gPool3p16_pool16_part_0227
    gPool3p16_pool16_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0236 : BasePool := (.leaf ⟨((-2975, 2974,
    -6082), (3230, -5215, -4130), (-5950, -4318, 799)), 2, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0237 : BasePool := (.leaf ⟨((1615, 1258,
    7106), (-5270, -4769, 2042), (4930, -5510, -145)), 2, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0238 : BasePool := (.node gPool3p16_pool16_part_0236
    gPool3p16_pool16_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0239 : BasePool := (.leaf ⟨((6545,
    -682, -3374), (-2890, 2849, -6182), (1870, 6790, 2255)), 2, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0240 : BasePool := (.leaf ⟨((5137, 4466,
    2890), (4066, -5887, 1870), (3430, 290, -6545)), 3, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0241 : BasePool := (.node gPool3p16_pool16_part_0239
    gPool3p16_pool16_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0242 : BasePool := (.node gPool3p16_pool16_part_0238
    gPool3p16_pool16_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0243 : BasePool := (.leaf ⟨((145,
    5510, 4930), (6998, 1489, -1870), (-2386, 4702, -5185)), 3, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0244 : BasePool := (.leaf ⟨((3521, 6178,
    2030), (-3170, -385, 6670), (5678, -4046, 2465)), 3, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0245 : BasePool := (.node gPool3p16_pool16_part_0243
    gPool3p16_pool16_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0246 : BasePool := (.leaf ⟨((-1745, -2410,
    -6770), (-538, 6991, -2350), (7166, -62, -1825)), 3, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0247 : BasePool := (.leaf ⟨((4063, -1666, 5950),
    (4466, 5713, -1450), (-4270, 4390, 4145)), 3, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0248 : BasePool := (.node gPool3p16_pool16_part_0246
    gPool3p16_pool16_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0249 : BasePool := (.node gPool3p16_pool16_part_0245
    gPool3p16_pool16_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0250 : BasePool := (.node gPool3p16_pool16_part_0242
    gPool3p16_pool16_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0251 : BasePool := (.node gPool3p16_pool16_part_0235
    gPool3p16_pool16_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0252 : BasePool := (.node gPool3p16_pool16_part_0220
    gPool3p16_pool16_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0253 : BasePool := (.node gPool3p16_pool16_part_0189
    gPool3p16_pool16_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0254 : BasePool := (.node gPool3p16_pool16_part_0126
    gPool3p16_pool16_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0255 : BasePool := (.leaf ⟨((-6271, 1822, 3470), (3890,
    2095, 5930), (478, 6854, -2735)), 3,
    1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0256 : BasePool := (.leaf ⟨((-2927, -6286, -2570), (6686,
    -2177, -2290), (1190, -3230, 6545)), 3, 1,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0257 : BasePool := (.node gPool3p16_pool16_part_0255
    gPool3p16_pool16_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0258 : BasePool := (.leaf ⟨((-6257, 1274, 3730), (3926,
    1393, 6110), (350, 7150, -1855)), 3, 1,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0259 : BasePool := (.leaf ⟨((-527, 2414, 6970), (6914,
    -2273, 1310), (2570, 6610, -2095)), 3, 1, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0260 : BasePool := (.node gPool3p16_pool16_part_0258
    gPool3p16_pool16_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0261 : BasePool := (.node gPool3p16_pool16_part_0257
    gPool3p16_pool16_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0262 : BasePool := (.leaf ⟨((-1681, -2858, -6610), (1430,
    -6785, 2570), (-7058, -694,
    2095)), 3, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0263 : BasePool := (.leaf ⟨((-1615, -5270, -4930),
    (-1258,
    -4769, 5510), (-7106, 2042,
    145)), 3, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0264 : BasePool := (.node gPool3p16_pool16_part_0262
    gPool3p16_pool16_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0265 : BasePool := (.leaf ⟨((-4879, 4978, -2470), (3230,
    5215, 4130), (4522, 1646,
    -5615)), 3, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0266 : BasePool := (.leaf ⟨((-6511, 2602, -2350), (170,
    5185, 5270), (3502, 4586,
    -4625)), 3, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0267 : BasePool := (.node gPool3p16_pool16_part_0265
    gPool3p16_pool16_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0268 : BasePool := (.node gPool3p16_pool16_part_0264
    gPool3p16_pool16_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0269 : BasePool := (.node gPool3p16_pool16_part_0261
    gPool3p16_pool16_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0270 : BasePool := (.leaf ⟨((2927, -1190, 6686), (-2570,
    6545,
    2290), (-6286, -3230, 2177)), 3, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0271 : BasePool := (.leaf ⟨((-1601, -6970, 1882), (-4118,
    2465, 5626),
    (-5930, 170, -4415)), 3, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0272 : BasePool := (.node gPool3p16_pool16_part_0270
    gPool3p16_pool16_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0273 : BasePool := (.leaf ⟨((7393, 170, -26), (170,
    -7055,
    2210),
    (26, -2210, -7057)), 3, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0274 : BasePool := (.leaf ⟨((1937, 6970, -1534), (-6550,
    1105, -3250), (-2834,
    2210, 6463)), 3, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0275 : BasePool := (.node gPool3p16_pool16_part_0273
    gPool3p16_pool16_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0276 : BasePool := (.node gPool3p16_pool16_part_0272
    gPool3p16_pool16_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0277 : BasePool := (.leaf ⟨((463, 4250, 6034), (7190,
    1105,
    -1330),
    (-1666, 5950, -4063)), 3, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0278 : BasePool := (.leaf ⟨((6929, -170, -2578), (-2378,
    2465, -6554),
    (1010, 6970, 2255)), 3, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0279 : BasePool := (.node gPool3p16_pool16_part_0277
    gPool3p16_pool16_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0280 : BasePool := (.leaf ⟨((-4255, -5630, 2210), (-2606,
    4145, 5542),
    (-5458, 2410, -4369)), 3, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0281 : BasePool := (.leaf ⟨((6545, 1870, -2890), (-3374,
    2255, -6182), (-682,
    6790, 2849)), 3, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0282 : BasePool := (.node gPool3p16_pool16_part_0280
    gPool3p16_pool16_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0283 : BasePool := (.node gPool3p16_pool16_part_0279
    gPool3p16_pool16_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0284 : BasePool := (.node gPool3p16_pool16_part_0276
    gPool3p16_pool16_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0285 : BasePool := (.node gPool3p16_pool16_part_0269
    gPool3p16_pool16_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0286 : BasePool := (.leaf ⟨((-4607, -4930, -3026),
    (-3950, -145, 6250), (-4226, 5510, -2543)), 3, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0287 : BasePool := (.leaf ⟨((4879, 3230, 4522), (4978,
    -5215, -1646), (2470, 4130, -5615)), 3, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0288 : BasePool := (.node gPool3p16_pool16_part_0286
    gPool3p16_pool16_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0289 : BasePool := (.leaf ⟨((4417, 5930, 106), (2650,
    -1855, -6650), (-5306, 4010, -3233)), 3, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0290 : BasePool := (.leaf ⟨((-6991, 2410, 62), (-538,
    -1745,
    7166), (2350, 6770, 1825)), 3, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0291 : BasePool := (.node gPool3p16_pool16_part_0289
    gPool3p16_pool16_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0292 : BasePool := (.node gPool3p16_pool16_part_0288
    gPool3p16_pool16_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0293 : BasePool := (.leaf ⟨((7217, 790, 1406), (-1610,
    3905, 6070), (-94, -6230, 3983)), 3, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0294 : BasePool := (.leaf ⟨((-4159, -4970, -3562), (5062,
    -5215,
    1366), (-3430, -1670, 6335)), 3, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0295 : BasePool := (.node gPool3p16_pool16_part_0293
    gPool3p16_pool16_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0296 : BasePool := (.leaf ⟨((1057, 1670, 7126), (-1450,
    7105, -1450), (-7174, -1190, 1343)), 3, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0297 : BasePool := (.leaf ⟨((-3247, -6050, -2746),
    (-4930,
    145, 5510), (-4454, 4250, -4097)), 3, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0298 : BasePool := (.node gPool3p16_pool16_part_0296
    gPool3p16_pool16_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0299 : BasePool := (.node gPool3p16_pool16_part_0295
    gPool3p16_pool16_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0300 : BasePool := (.node gPool3p16_pool16_part_0292
    gPool3p16_pool16_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0301 : BasePool := (.leaf ⟨((2513,
    6766, 1610), (3634, -2737, 5830), (5930, -1190, -4255)), 3, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0302 : BasePool := (.leaf ⟨((4769, 1258,
    5510), (5270, 1615, -4930), (-2042, 7106, 145)), 3, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0303 : BasePool := (.node gPool3p16_pool16_part_0301
    gPool3p16_pool16_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0304 : BasePool := (.leaf ⟨((-5887, -3434,
    2870), (-4234, 2737, -5410), (1450, -5950, -4145)), 3, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0305 : BasePool := (.leaf ⟨((4369, -442, 5950),
    (-3850, 5425, 3230), (-4558, -5006, 2975)), 3, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0306 : BasePool := (.node gPool3p16_pool16_part_0304
    gPool3p16_pool16_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0307 : BasePool := (.node gPool3p16_pool16_part_0303
    gPool3p16_pool16_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0308 : BasePool := (.leaf ⟨((-6161,
    698, 4030), (-4090, -1055, -6070), (2, -7286, 1265)), 3, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0309 : BasePool := (.leaf ⟨((-1217, -7294,
    -50), (7006, -1183, 2050), (-2030, 290, 7105)), 3, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0310 : BasePool := (.node gPool3p16_pool16_part_0308
    gPool3p16_pool16_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0311 : BasePool := (.leaf ⟨((5633, 106,
    4790), (4394, 2833, -5230), (-1910, 6830, 2095)), 3, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0312 : BasePool := (.leaf ⟨((-5537, -3034, 3850),
    (4234, -5887, 1450), (2470, 3290, 6145)), 3, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0313 : BasePool := (.node gPool3p16_pool16_part_0311
    gPool3p16_pool16_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0314 : BasePool := (.node gPool3p16_pool16_part_0310
    gPool3p16_pool16_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0315 : BasePool := (.node gPool3p16_pool16_part_0307
    gPool3p16_pool16_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0316 : BasePool := (.node gPool3p16_pool16_part_0300
    gPool3p16_pool16_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0317 : BasePool := (.node gPool3p16_pool16_part_0285
    gPool3p16_pool16_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0318 : BasePool := (.leaf ⟨((-3103, 754, -6670), (-5746,
    -4097, 2210), (-3470, 6110, 2305)), 3, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0319 : BasePool := (.leaf ⟨((6991, -538, 2350), (-2410,
    -1745, 6770), (62, -7166, -1825)), 3, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0320 : BasePool := (.node gPool3p16_pool16_part_0318
    gPool3p16_pool16_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0321 : BasePool := (.leaf ⟨((-4319, 2642, -5390), (-1310,
    -6895, -2330), (-5858, -406, 4495)), 3, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0322 : BasePool := (.leaf ⟨((671, -6278, -3850), (790,
    3905,
    -6230), (7322, 154, 1025)), 3, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0323 : BasePool := (.node gPool3p16_pool16_part_0321
    gPool3p16_pool16_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0324 : BasePool := (.node gPool3p16_pool16_part_0320
    gPool3p16_pool16_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0325 : BasePool := (.leaf ⟨((-5185, -170, 5270), (-5258,
    719, -5150), (-394, -7358, -625)), 3, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0326 : BasePool := (.leaf ⟨((-3905, -4510, -4370),
    (-5822,
    671, 4510), (-2354, 5822, -3905)), 3, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0327 : BasePool := (.node gPool3p16_pool16_part_0325
    gPool3p16_pool16_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0328 : BasePool := (.leaf ⟨((4063, 4466, 4270), (-1666,
    5713, -4390), (-5950, 1450, 4145)), 3, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0329 : BasePool := (.leaf ⟨((-5185, -3470, -3970), (4318,
    401, -5990), (3026, -6518, 1745)), 3, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0330 : BasePool := (.node gPool3p16_pool16_part_0328
    gPool3p16_pool16_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0331 : BasePool := (.node gPool3p16_pool16_part_0327
    gPool3p16_pool16_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0332 : BasePool := (.node gPool3p16_pool16_part_0324
    gPool3p16_pool16_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0333 : BasePool := (.leaf ⟨((-4607, 4226, -3950), (3026,
    -2543, -6250), (-4930, -5510,
    -145)), 3, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0334 : BasePool := (.leaf ⟨((-6511, 1498, 3170), (-1190,
    5345, -4970), (-3298, -4886,
    -4465)), 3, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0335 : BasePool := (.node gPool3p16_pool16_part_0333
    gPool3p16_pool16_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0336 : BasePool := (.leaf ⟨((5455, 4838, 1234), (-790,
    2641,
    -6862), (-4930,
    4930, 2465)), 3, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0337 : BasePool := (.leaf ⟨((-7055, -2074, -782), (-1930,
    4465, 5570), (-1090, 5518,
    -4801)), 3, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0338 : BasePool := (.node gPool3p16_pool16_part_0336
    gPool3p16_pool16_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0339 : BasePool := (.node gPool3p16_pool16_part_0335
    gPool3p16_pool16_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0340 : BasePool := (.leaf ⟨((-145, 6250, 3950), (-5510,
    2543, -4226),
    (-4930, -3026, 4607)), 3, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0341 : BasePool := (.leaf ⟨((1825, 7166, -62), (-6770,
    1745,
    2410), (2350,
    -538, 6991)), 3, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0342 : BasePool := (.node gPool3p16_pool16_part_0340
    gPool3p16_pool16_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0343 : BasePool := (.leaf ⟨((-145, -7250, -1450), (-6910,
    -383, 2606),
    (-2630, 1406, -6767)), 3, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0344 : BasePool := (.leaf ⟨((-1265, -418, -7274), (-4370,
    5951, 418), (5830,
    4370, -1265)), 3, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0345 : BasePool := (.node gPool3p16_pool16_part_0343
    gPool3p16_pool16_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0346 : BasePool := (.node gPool3p16_pool16_part_0342
    gPool3p16_pool16_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0347 : BasePool := (.node gPool3p16_pool16_part_0339
    gPool3p16_pool16_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0348 : BasePool := (.node gPool3p16_pool16_part_0332
    gPool3p16_pool16_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0349 : BasePool := (.leaf ⟨((-5345, -5110, 70),
    (1190, -1343, -7174), (4970, -5174, 1793)), 3, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0350 : BasePool := (.leaf ⟨((4255, 5930, -1190),
    (-1610, 2513, 6766), (5830, -3634, 2737)), 3, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0351 : BasePool := (.node gPool3p16_pool16_part_0349
    gPool3p16_pool16_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0352 : BasePool := (.leaf ⟨((-4495, 4930,
    -3190), (-5710, -4607, 926), (-1370, 3026, 6607)), 3, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0353 : BasePool := (.leaf ⟨((-2095, -6782,
    -2074), (7090, -1951, -782), (170, -2210, 7055)), 3, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0354 : BasePool := (.node gPool3p16_pool16_part_0352
    gPool3p16_pool16_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0355 : BasePool := (.node gPool3p16_pool16_part_0351
    gPool3p16_pool16_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0356 : BasePool := (.leaf ⟨((-4145, -6118, 274), (4390,
    -3199, -5018), (4270, -2650, 5425)), 3, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0357 : BasePool := (.leaf ⟨((2015, -1286, 6998), (-6970,
    1105, 2210), (-1430, -7198, -911)), 3, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0358 : BasePool := (.node gPool3p16_pool16_part_0356
    gPool3p16_pool16_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0359 : BasePool := (.leaf ⟨((3905, -2354, 5822), (4370,
    -3905, -4510), (4510, 5822, -671)), 3, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0360 : BasePool := (.leaf ⟨((-4895, -5350, 1450), (4730,
    -3023, 4814), (-2890, 4114, 5423)), 3, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0361 : BasePool := (.node gPool3p16_pool16_part_0359
    gPool3p16_pool16_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0362 : BasePool := (.node gPool3p16_pool16_part_0358
    gPool3p16_pool16_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0363 : BasePool := (.node gPool3p16_pool16_part_0355
    gPool3p16_pool16_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0364 : BasePool := (.leaf ⟨((5455, -1234, -4838), (4930,
    2465, 4930), (790, -6862, 2641)), 3, 6, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0365 : BasePool := (.leaf ⟨((7105, -526, -1982), (2030,
    2815, 6530), (290, -6818, 2849)), 3, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0366 : BasePool := (.node gPool3p16_pool16_part_0364
    gPool3p16_pool16_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0367 : BasePool := (.leaf ⟨((-2095, -4790, -5230),
    (-1910,
    5633, -4394), (6830, 106, -2833)), 3, 6, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0368 : BasePool := (.leaf ⟨((-145, 1450, 7250), (-2630,
    6767, -1406), (-6910, -2606, 383)), 3, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0369 : BasePool := (.node gPool3p16_pool16_part_0367
    gPool3p16_pool16_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0370 : BasePool := (.node gPool3p16_pool16_part_0366
    gPool3p16_pool16_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0371 : BasePool := (.leaf ⟨((4895, 2050, 5150), (-3410,
    -4303, 4954), (4370, -5654, -1903)), 3, 6,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0372 : BasePool := (.leaf ⟨((6335, 3562, -1366), (3430,
    -4159, 5062), (1670, -4970, -5215)), 3, 6, 15,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0373 : BasePool := (.node gPool3p16_pool16_part_0371
    gPool3p16_pool16_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0374 : BasePool := (.leaf ⟨((-4495, 1090, -5770), (4930,
    -3247, -4454), (-3190, -6554, 1247)), 3, 6,
    15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0375 : BasePool := (.leaf ⟨((-5185, -2078, -4846), (4930,
    -4321, -3422), (-1870, -5630, 4415)), 3, 6,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0376 : BasePool := (.node gPool3p16_pool16_part_0374
    gPool3p16_pool16_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0377 : BasePool := (.node gPool3p16_pool16_part_0373
    gPool3p16_pool16_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0378 : BasePool := (.node gPool3p16_pool16_part_0370
    gPool3p16_pool16_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0379 : BasePool := (.node gPool3p16_pool16_part_0363
    gPool3p16_pool16_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0380 : BasePool := (.node gPool3p16_pool16_part_0348
    gPool3p16_pool16_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0381 : BasePool := (.node gPool3p16_pool16_part_0317
    gPool3p16_pool16_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0382 : BasePool := (.leaf ⟨((-5489, -502, -4930), (4090,
    3695, -4930), (2798, -6386, -2465)), 4, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0383 : BasePool := (.leaf ⟨((-769, -6242, -3890), (4930,
    2465,
    -4930), (5458, -3106, 3905)), 4, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0384 : BasePool := (.node gPool3p16_pool16_part_0382
    gPool3p16_pool16_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0385 : BasePool := (.leaf ⟨((5521, -1822, -4570), (4030,
    5615,
    2630), (2822, -4454, 5185)), 4, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0386 : BasePool := (.leaf ⟨((4433, 5794, 1210), (4706,
    -4367, 3670),
    (3590, -1430, -6305)), 4, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0387 : BasePool := (.node gPool3p16_pool16_part_0385
    gPool3p16_pool16_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0388 : BasePool := (.node gPool3p16_pool16_part_0384
    gPool3p16_pool16_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0389 : BasePool := (.leaf ⟨((-3295, -5510, 3670), (-5878,
    4321, 1210), (-3046, -2378, -6305)), 4, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0390 : BasePool := (.leaf ⟨((7295, 1210, 70), (1142,
    -6719,
    -2870), (-406, 2842, -6815)), 4, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0391 : BasePool := (.node gPool3p16_pool16_part_0389
    gPool3p16_pool16_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0392 : BasePool := (.leaf ⟨((-2785, -5930, 3430), (-5782,
    49,
    -4610), (3674, -4418, -4655)), 4, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0393 : BasePool := (.leaf ⟨((5249, -4118, 3190), (-4730,
    -5665,
    470), (2182, -2374, -6655)), 4, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0394 : BasePool := (.node gPool3p16_pool16_part_0392
    gPool3p16_pool16_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0395 : BasePool := (.node gPool3p16_pool16_part_0391
    gPool3p16_pool16_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0396 : BasePool := (.node gPool3p16_pool16_part_0388
    gPool3p16_pool16_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0397 : BasePool := (.leaf ⟨((6433, -2506,
    -2650), (2806, 6833, 350), (2330, -1310, 6895)), 4, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0398 : BasePool := (.leaf ⟨((2737, -2134, 6530),
    (3434, -5663, -3290), (5950, 4250, -1105)), 4, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0399 : BasePool := (.node gPool3p16_pool16_part_0397
    gPool3p16_pool16_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0400 : BasePool := (.leaf ⟨((-2465, -6670,
    2030), (-4318, 3151, 5110), (-5474, 518, -4945)), 4, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0401 : BasePool := (.leaf ⟨((5185, -4570, 2630),
    (2822, 5521, 4030), (-4454, -1822, 5615)), 4, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0402 : BasePool := (.node gPool3p16_pool16_part_0400
    gPool3p16_pool16_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0403 : BasePool := (.node gPool3p16_pool16_part_0399
    gPool3p16_pool16_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0404 : BasePool := (.leaf ⟨((-4927,
    -4250, 3514), (-3590, -1105, -6370), (4186, -5950, -1327)), 4, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0405 : BasePool := (.leaf ⟨((2255,
    6970, -1010), (6554, -2465, -2378), (-2578, -170, -6929)), 4, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0406 : BasePool := (.node gPool3p16_pool16_part_0404
    gPool3p16_pool16_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0407 : BasePool := (.leaf ⟨((-2465, 170, -6970), (6554,
    -2465, -2378), (-2378, -6970, 671)), 4, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0408 : BasePool := (.leaf ⟨((1727, 6670, 2686), (-6050,
    -145, 4250), (3886, -3190, 5423)), 4, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0409 : BasePool := (.node gPool3p16_pool16_part_0407
    gPool3p16_pool16_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0410 : BasePool := (.node gPool3p16_pool16_part_0406
    gPool3p16_pool16_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0411 : BasePool := (.node gPool3p16_pool16_part_0403
    gPool3p16_pool16_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0412 : BasePool := (.node gPool3p16_pool16_part_0396
    gPool3p16_pool16_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0413 : BasePool := (.leaf ⟨((5537, -4610, 1666), (2290,
    4655, 5270), (-4334, -3430, 4913)),
    4, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0414 : BasePool := (.leaf ⟨((-3775, -4730, -4250), (106,
    4895, -5542), (6358, -2890, -2431)), 4, 2,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0415 : BasePool := (.node gPool3p16_pool16_part_0413
    gPool3p16_pool16_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0416 : BasePool := (.leaf ⟨((-2735, -5770, -3730), (6826,
    -1825, -2182), (782, -4250, 6001)), 4,
    2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0417 : BasePool := (.leaf ⟨((7105, 2030, 290), (-1954,
    6385,
    3178), (622, -3130, 6671)), 4, 2, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0418 : BasePool := (.node gPool3p16_pool16_part_0416
    gPool3p16_pool16_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0419 : BasePool := (.node gPool3p16_pool16_part_0415
    gPool3p16_pool16_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0420 : BasePool := (.leaf ⟨((3857, 5590, 2926), (-5510,
    4655, -1630), (-3074, -1330, 6593)),
    4, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0421 : BasePool := (.leaf ⟨((-5903, -4390, -754), (2410,
    -2095, -6670), (3746, -5570, 3103)), 4,
    2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0422 : BasePool := (.node gPool3p16_pool16_part_0420
    gPool3p16_pool16_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0423 : BasePool := (.leaf ⟨((-5809, 2290, -3962), (238,
    6545, 3434), (4570, 2570, -5215)), 4,
    2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0424 : BasePool := (.leaf ⟨((4097, 5350, 3046), (4250,
    -5105, 3250), (4454, -50, -5903)), 4, 2, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0425 : BasePool := (.node gPool3p16_pool16_part_0423
    gPool3p16_pool16_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0426 : BasePool := (.node gPool3p16_pool16_part_0422
    gPool3p16_pool16_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0427 : BasePool := (.node gPool3p16_pool16_part_0419
    gPool3p16_pool16_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0428 : BasePool := (.leaf ⟨((4879, 5510, 722), (4522,
    -4495,
    3746), (3230, -2030,
    -6335)), 4, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0429 : BasePool := (.leaf ⟨((6545, -1670, 3010), (-986,
    -7105, -1798), (3298, 1190,
    -6511)), 4, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0430 : BasePool := (.node gPool3p16_pool16_part_0428
    gPool3p16_pool16_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0431 : BasePool := (.leaf ⟨((7265, -170, -1370), (-1094,
    -5185, -5158), (-842,
    5270, -5119)), 4, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0432 : BasePool := (.leaf ⟨((-2191, -1190, -6962), (1462,
    7055, -1666), (6910, -1870,
    -1855)), 4, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0433 : BasePool := (.node gPool3p16_pool16_part_0431
    gPool3p16_pool16_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0434 : BasePool := (.node gPool3p16_pool16_part_0430
    gPool3p16_pool16_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0435 : BasePool := (.leaf ⟨((-1919, -7030, -1258),
    (-1258,
    1615, -7106),
    (7030, -1630, -1615)), 4, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0436 : BasePool := (.leaf ⟨((2095, 5930, 3890), (-6854,
    2735, -478), (-1822,
    -3470, 6271)), 4, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0437 : BasePool := (.node gPool3p16_pool16_part_0435
    gPool3p16_pool16_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0438 : BasePool := (.leaf ⟨((-5983, 2290, 3694), (-590,
    -6655, 3170), (4306,
    2270, 5567)), 4, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0439 : BasePool := (.leaf ⟨((3857, -2030, 5974), (1870,
    7055, 1190), (-6026, 890,
    4193)), 4, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0440 : BasePool := (.node gPool3p16_pool16_part_0438
    gPool3p16_pool16_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0441 : BasePool := (.node gPool3p16_pool16_part_0437
    gPool3p16_pool16_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0442 : BasePool := (.node gPool3p16_pool16_part_0434
    gPool3p16_pool16_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0443 : BasePool := (.node gPool3p16_pool16_part_0427
    gPool3p16_pool16_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0444 : BasePool := (.node gPool3p16_pool16_part_0412
    gPool3p16_pool16_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0445 : BasePool := (.leaf ⟨((5137, 950, 5234),
    (-4730, 4145, 3890), (-2434, -6050, 3487)), 4, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0446 : BasePool := (.leaf ⟨((-2639, -6670, -1798),
    (4798, -385, -5614), (4970, -3170, 4465)), 4, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0447 : BasePool := (.node gPool3p16_pool16_part_0445
    gPool3p16_pool16_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0448 : BasePool := (.leaf ⟨((4321, -2350, 5522),
    (-3422, 4625, 4646), (-4930, -5270, 1615)), 4, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0449 : BasePool := (.leaf ⟨((6833, -1310, 2506),
    (-350, -6895, -2650), (2806, 2330, -6433)), 4, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0450 : BasePool := (.node gPool3p16_pool16_part_0448
    gPool3p16_pool16_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0451 : BasePool := (.node gPool3p16_pool16_part_0447
    gPool3p16_pool16_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0452 : BasePool := (.leaf ⟨((-2479,
    -6650, -2078), (2822, -2975, 6154), (-6370, 1270, 3535)), 4, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0453 : BasePool := (.leaf ⟨((4223,
    -1010, 5986), (-5570, 2255, 4310), (-2414, -6970, 527)), 4, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0454 : BasePool := (.node gPool3p16_pool16_part_0452
    gPool3p16_pool16_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0455 : BasePool := (.leaf ⟨((-1343, -1450, -7126), (1190,
    7105, -1670), (7174, -1450, -1057)), 4, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0456 : BasePool := (.leaf ⟨((7327, -790, 614), (170,
    5455,
    4990), (-986, -4930, 5423)), 4, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0457 : BasePool := (.node gPool3p16_pool16_part_0455
    gPool3p16_pool16_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0458 : BasePool := (.node gPool3p16_pool16_part_0454
    gPool3p16_pool16_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0459 : BasePool := (.node gPool3p16_pool16_part_0451
    gPool3p16_pool16_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0460 : BasePool := (.leaf ⟨((-5729, 4550, -1078), (-4522,
    -5825, -554), (-1190, 230, 7295)), 4, 3, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0461 : BasePool := (.leaf ⟨((-5423, -3190, -3886), (2890,
    -6655, 1430), (-4114, -470, 6127)), 4, 3, 18,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0462 : BasePool := (.node gPool3p16_pool16_part_0460
    gPool3p16_pool16_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0463 : BasePool := (.leaf ⟨((-1951, -6782, -2210), (7090,
    -2095, 170), (-782, -2074, 7055)), 4, 4,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0464 : BasePool := (.leaf ⟨((5999, 4318, -230), (2030,
    -2465, 6670), (3818, -5474, -3185)), 4, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0465 : BasePool := (.node gPool3p16_pool16_part_0463
    gPool3p16_pool16_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0466 : BasePool := (.node gPool3p16_pool16_part_0462
    gPool3p16_pool16_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0467 : BasePool := (.leaf ⟨((4753, 3746, 4250), (-2446,
    -3647, 5950), (5110, -5230, -1105)), 4, 4,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0468 : BasePool := (.leaf ⟨((-6767, 2606, -1450), (-1406,
    383, 7250), (2630, 6910, 145)), 4, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0469 : BasePool := (.node gPool3p16_pool16_part_0467
    gPool3p16_pool16_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0470 : BasePool := (.leaf ⟨((-7265, -1330, -370), (-1198,
    5089, 5230), (-686, 5198, -5215)), 4, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0471 : BasePool := (.leaf ⟨((-3535, -6170, -2030), (4838,
    -959, -5510), (4334, -3962, 4495)), 4, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0472 : BasePool := (.node gPool3p16_pool16_part_0470
    gPool3p16_pool16_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0473 : BasePool := (.node gPool3p16_pool16_part_0469
    gPool3p16_pool16_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0474 : BasePool := (.node gPool3p16_pool16_part_0466
    gPool3p16_pool16_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0475 : BasePool := (.node gPool3p16_pool16_part_0459
    gPool3p16_pool16_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0476 : BasePool := (.leaf ⟨((-847, -7154, -1670), (6754,
    -97, -3010), (2890, -1870,
    6545)), 4, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0477 : BasePool := (.leaf ⟨((5087, 3634, -3950), (3634,
    -6337, -1150), (-3950, -1150,
    -6145)), 4, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0478 : BasePool := (.node gPool3p16_pool16_part_0476
    gPool3p16_pool16_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0479 : BasePool := (.leaf ⟨((527, 5014, 5410), (986,
    -5423,
    4930), (7310, 370,
    -1055)), 4, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0480 : BasePool := (.leaf ⟨((-7327, -314, -950), (-986,
    1073, 7250), (-170, 7310,
    -1105)), 4, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0481 : BasePool := (.node gPool3p16_pool16_part_0479
    gPool3p16_pool16_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0482 : BasePool := (.node gPool3p16_pool16_part_0478
    gPool3p16_pool16_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0483 : BasePool := (.leaf ⟨((5375, -1766, 4762), (-4730,
    785, 5630),
    (-1850, -7138, -559)), 4, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0484 : BasePool := (.leaf ⟨((-4895, -5350, -1450), (4730,
    -3023, -4814),
    (2890, -4114, 5423)), 4, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0485 : BasePool := (.node gPool3p16_pool16_part_0483
    gPool3p16_pool16_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0486 : BasePool := (.leaf ⟨((7105, -1450, -1450), (1670,
    1057, 7126),
    (-1190, -7174, 1343)), 4, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0487 : BasePool := (.leaf ⟨((-2255, -7042, -106), (4990,
    -1519, -5242),
    (4970, -1670, 5215)), 4, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0488 : BasePool := (.node gPool3p16_pool16_part_0486
    gPool3p16_pool16_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0489 : BasePool := (.node gPool3p16_pool16_part_0485
    gPool3p16_pool16_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0490 : BasePool := (.node gPool3p16_pool16_part_0482
    gPool3p16_pool16_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0491 : BasePool := (.leaf ⟨((6145, 3950, -1150),
    (-3950, 5087, -3634), (-1150, 3634, 6337)), 4, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0492 : BasePool := (.leaf ⟨((-5455, -3890, 3130),
    (-3470, 6287, 1766), (-3590, -166, -6463)), 4, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0493 : BasePool := (.node gPool3p16_pool16_part_0491
    gPool3p16_pool16_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0494 : BasePool := (.leaf ⟨((-4495, -5858,
    406), (2590, -1519, 6758), (-5270, 4250, 2975)), 4, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0495 : BasePool := (.leaf ⟨((-2305, -2234,
    -6662), (-6970, 1615, 1870), (890, 6862, -2609)), 4, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0496 : BasePool := (.node gPool3p16_pool16_part_0494
    gPool3p16_pool16_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0497 : BasePool := (.node gPool3p16_pool16_part_0493
    gPool3p16_pool16_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0498 : BasePool := (.leaf ⟨((6895, -2650, 350), (1910,
    4207,
    -5774), (1870, 5474, 4607)), 4, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0499 : BasePool := (.leaf ⟨((6815,
    2842, 406), (-70, -881, 7342), (2870, -6770, -785)), 4, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0500 : BasePool := (.node gPool3p16_pool16_part_0498
    gPool3p16_pool16_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0501 : BasePool := (.leaf ⟨((-7055,
    170, 2210), (170, 7393, -26), (-2210, 26, -7057)), 4, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0502 : BasePool := (.leaf ⟨((2975, 238, 6766),
    (-50, 7391, -238), (-6770, 50, 2975)), 4, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0503 : BasePool := (.node gPool3p16_pool16_part_0501
    gPool3p16_pool16_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0504 : BasePool := (.node gPool3p16_pool16_part_0500
    gPool3p16_pool16_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0505 : BasePool := (.node gPool3p16_pool16_part_0497
    gPool3p16_pool16_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0506 : BasePool := (.node gPool3p16_pool16_part_0490
    gPool3p16_pool16_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0507 : BasePool := (.node gPool3p16_pool16_part_0475
    gPool3p16_pool16_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0508 : BasePool := (.node gPool3p16_pool16_part_0444
    gPool3p16_pool16_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0509 : BasePool := (.node gPool3p16_pool16_part_0381
    gPool3p16_pool16_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p16_pool16_part_0510 : BasePool := (.node gPool3p16_pool16_part_0254
    gPool3p16_pool16_part_0509)

/-- Generated certificate root. -/
noncomputable def pool16 : BasePool := gPool3p16_pool16_part_0510

theorem pool16_ok : poolValid 17 29 dirs17 dirs29 pool16 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
