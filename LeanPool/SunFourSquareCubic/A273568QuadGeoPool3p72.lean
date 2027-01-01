/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p72 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool72` for the quad geo pool3p72 case. -/
noncomputable abbrev gPool3p72_pool72_part_0000 : BasePool := (.leaf ⟨((-2255, 7042, -106), (-4990,
    -1519, 5242), (4970, 1670, 5215)), 2, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0001 : BasePool := (.leaf ⟨((-145, -5774, -4618), (6670,
    -2095,
    2410), (-3190, -4118, 5249)), 3, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0002 : BasePool := (.node gPool3p72_pool72_part_0000
    gPool3p72_pool72_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0003 : BasePool := (.leaf ⟨((5185, -1870, -4930), (-4846,
    -4415, -3422), (-2078, 5630, -4321)), 4, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0004 : BasePool := (.leaf ⟨((-2767, -1094, -6770),
    (-6694,
    2017, 2410), (1490, 7030, -1745)), 4, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0005 : BasePool := (.node gPool3p72_pool72_part_0003
    gPool3p72_pool72_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0006 : BasePool := (.node gPool3p72_pool72_part_0002
    gPool3p72_pool72_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0007 : BasePool := (.leaf ⟨((3857, 3074,
    -5510), (5974, -3857, 2030), (-2030, -5510, -4495)), 2, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0008 : BasePool := (.leaf ⟨((3213, -3060,
    -5916), (2484, 6645, -2088), (6180, -1080, 3915)), 0, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0009 : BasePool := (.node gPool3p72_pool72_part_0007
    gPool3p72_pool72_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0010 : BasePool := (.leaf ⟨((4223,
    -2414, -5570), (5986, 527, 4310), (-1010, -6970, 2255)), 4, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0011 : BasePool := (.leaf ⟨((4577, 4814,
    3250), (-2686, 5423, -4250), (-5150, 1450, 5105)), 2, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0012 : BasePool := (.node gPool3p72_pool72_part_0010
    gPool3p72_pool72_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0013 : BasePool := (.node gPool3p72_pool72_part_0009
    gPool3p72_pool72_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0014 : BasePool := (.node gPool3p72_pool72_part_0006
    gPool3p72_pool72_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0015 : BasePool := (.leaf ⟨((5105, -3250, -4250), (50,
    5903,
    -4454), (5350, 3046, 4097)), 2, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0016 : BasePool := (.leaf ⟨((271,
    2822, -6830), (-4730, -5185, -2330), (-5678, 4454, 1615)), 3, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0017 : BasePool := (.node gPool3p72_pool72_part_0015
    gPool3p72_pool72_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0018 : BasePool := (.leaf ⟨((-5215, 5242, -106), (-1670,
    -1519, 7042), (4970, 4990, 2255)), 3, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0019 : BasePool := (.leaf ⟨((-1007, -3074, 6650), (5726,
    3857, 2650), (-4570, 5510, 1855)), 2, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0020 : BasePool := (.node gPool3p72_pool72_part_0018
    gPool3p72_pool72_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0021 : BasePool := (.node gPool3p72_pool72_part_0017
    gPool3p72_pool72_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0022 : BasePool := (.leaf ⟨((3295, -4262, 5066), (4790,
    5441, 1462), (-4570, 2630, 5185)), 2, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0023 : BasePool := (.leaf ⟨((3695, -6230, 1490), (3430,
    3377, 5614), (-5410, -2114, 4577)), 3, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0024 : BasePool := (.node gPool3p72_pool72_part_0022
    gPool3p72_pool72_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0025 : BasePool := (.leaf ⟨((2015, 5326, -4718), (-6370,
    3535, 1270), (3170, 3718, 5551)), 4, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0026 : BasePool := (.leaf ⟨((-1105, 950, -7250), (-170,
    7327, 986), (7310, 314, -1073)), 2, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0027 : BasePool := (.node gPool3p72_pool72_part_0025
    gPool3p72_pool72_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0028 : BasePool := (.node gPool3p72_pool72_part_0024
    gPool3p72_pool72_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0029 : BasePool := (.node gPool3p72_pool72_part_0021
    gPool3p72_pool72_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0030 : BasePool := (.node gPool3p72_pool72_part_0014
    gPool3p72_pool72_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0031 : BasePool := (.leaf ⟨((1121, 7090, 1778), (-7022,
    545,
    2254), (2030, -2030, 6815)), 3, 2, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0032 : BasePool := (.leaf ⟨((3281, 6490, -1342), (-6358,
    3505, 1406), (1870, 530, 7135)), 3, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0033 : BasePool := (.node gPool3p72_pool72_part_0031
    gPool3p72_pool72_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0034 : BasePool := (.leaf ⟨((1105, -6370, -3590), (5950,
    -1327, 4186), (-4250, -3514, 4927)), 3, 6, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0035 : BasePool := (.leaf ⟨((-4437, -4284, 4080), (5220,
    -5235, 180), (2784, 2988, 6165)), 0, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0036 : BasePool := (.node gPool3p72_pool72_part_0034
    gPool3p72_pool72_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0037 : BasePool := (.node gPool3p72_pool72_part_0033
    gPool3p72_pool72_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0038 : BasePool := (.leaf ⟨((-2805, -5364, 4248), (-3060,
    -3123, -5964), (6120, -4020, -1035)), 0,
    5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0039 : BasePool := (.leaf ⟨((-2161, 2270, -6698), (1198,
    -6785, -2686), (-6970, -1870, 1615)), 2, 2,
    4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0040 : BasePool := (.node gPool3p72_pool72_part_0038
    gPool3p72_pool72_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0041 : BasePool := (.leaf ⟨((-3983, -6230, -94), (6070,
    -3905, 1610), (-1406, 790, 7217)), 2, 2,
    7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0042 : BasePool := (.leaf ⟨((5215, -1670, 4970), (1366,
    -6335, -3562), (5062, 3430, -4159)), 2, 2, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0043 : BasePool := (.node gPool3p72_pool72_part_0041
    gPool3p72_pool72_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0044 : BasePool := (.node gPool3p72_pool72_part_0040
    gPool3p72_pool72_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0045 : BasePool := (.node gPool3p72_pool72_part_0037
    gPool3p72_pool72_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0046 : BasePool := (.leaf ⟨((-5185, 2330, -4730), (-4454,
    1615, 5678), (2822, 6830,
    271)), 2, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0047 : BasePool := (.leaf ⟨((-3409, 6230, 2062), (4262,
    335,
    6034), (4990, 3970, -3745)),
    2, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0048 : BasePool := (.node gPool3p72_pool72_part_0046
    gPool3p72_pool72_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0049 : BasePool := (.leaf ⟨((4369, 5458, -2410), (2210,
    -4255, -5630), (-5542, 2606,
    -4145)), 2, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0050 : BasePool := (.leaf ⟨((-2465, 4318, 5474), (-6670,
    -3151, -518), (2030, -5110,
    4945)), 2, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0051 : BasePool := (.node gPool3p72_pool72_part_0049
    gPool3p72_pool72_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0052 : BasePool := (.node gPool3p72_pool72_part_0048
    gPool3p72_pool72_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0053 : BasePool := (.leaf ⟨((2975, -5386, 4102), (-5270,
    -4655, -2290),
    (4250, -2002, -5711)), 2, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0054 : BasePool := (.leaf ⟨((3505, 6358, 1406), (-6490,
    3281, 1342), (530,
    -1870, 7135)), 2, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0055 : BasePool := (.node gPool3p72_pool72_part_0053
    gPool3p72_pool72_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0056 : BasePool := (.leaf ⟨((-3535, 4838, -4334), (-6170,
    -959, 3962),
    (2030, 5510, 4495)), 2, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0057 : BasePool := (.leaf ⟨((3311, -1670, 6398), (3802,
    6335, -314), (-5410,
    3430, 3695)), 3, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0058 : BasePool := (.node gPool3p72_pool72_part_0056
    gPool3p72_pool72_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0059 : BasePool := (.node gPool3p72_pool72_part_0055
    gPool3p72_pool72_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0060 : BasePool := (.node gPool3p72_pool72_part_0052
    gPool3p72_pool72_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0061 : BasePool := (.node gPool3p72_pool72_part_0045
    gPool3p72_pool72_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0062 : BasePool := (.node gPool3p72_pool72_part_0030
    gPool3p72_pool72_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0063 : BasePool := (.leaf ⟨((6545, -3230,
    1190), (1826, 5425, 4682), (-2918, -3850, 5599)), 3, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0064 : BasePool := (.leaf ⟨((49, -5782, -4610),
    (-5930, -2785, 3430), (-4418, 3674, -4655)), 3, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0065 : BasePool := (.node gPool3p72_pool72_part_0063
    gPool3p72_pool72_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0066 : BasePool := (.leaf ⟨((785, -5630,
    4730), (-7138, 559, 1850), (-1766, -4762, -5375)), 3, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0067 : BasePool := (.leaf ⟨((-3745, -6374,
    182), (5270, -2975, 4250), (-3590, 2282, 6049)), 3, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0068 : BasePool := (.node gPool3p72_pool72_part_0066
    gPool3p72_pool72_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0069 : BasePool := (.node gPool3p72_pool72_part_0065
    gPool3p72_pool72_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0070 : BasePool := (.leaf ⟨((-4961, -5410, -898), (2402,
    -1055, -6914), (4930, -4930, 2465)), 4, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0071 : BasePool := (.leaf ⟨((-6607, 3190, -926), (1370,
    4495, 5710), (3026, 4930, -4607)), 4, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0072 : BasePool := (.node gPool3p72_pool72_part_0070
    gPool3p72_pool72_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0073 : BasePool := (.leaf ⟨((-4321, -5930, 922), (2378,
    -2735, -6446), (5510, -3470, 3505)), 4, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0074 : BasePool := (.leaf ⟨((-625, -5270, -5150), (394,
    -5185, 5258), (-7358, 170, 719)), 4, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0075 : BasePool := (.node gPool3p72_pool72_part_0073
    gPool3p72_pool72_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0076 : BasePool := (.node gPool3p72_pool72_part_0072
    gPool3p72_pool72_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0077 : BasePool := (.node gPool3p72_pool72_part_0069
    gPool3p72_pool72_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0078 : BasePool := (.leaf ⟨((-3247, -6050, 2746), (-4930,
    145, -5510), (4454, -4250, -4097)), 4, 3, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0079 : BasePool := (.leaf ⟨((6145, -3850, -1450), (2470,
    5537, -4234), (3290, 3034, 5887)), 4, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0080 : BasePool := (.node gPool3p72_pool72_part_0078
    gPool3p72_pool72_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0081 : BasePool := (.leaf ⟨((-2465, -4318, 5474), (2030,
    -5999, -3818), (6670, 230, 3185)), 4, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0082 : BasePool := (.leaf ⟨((-6579, -2028, 2700), (1428,
    -7029, -1800), (3060, -1080, 6645)), 0, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0083 : BasePool := (.node gPool3p72_pool72_part_0081
    gPool3p72_pool72_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0084 : BasePool := (.node gPool3p72_pool72_part_0080
    gPool3p72_pool72_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0085 : BasePool := (.leaf ⟨((5345, 4130, 3010), (3934,
    -545,
    -6238), (-3262, 6110, -2591)), 2, 2,
    6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0086 : BasePool := (.leaf ⟨((65, -6970, 2470), (1142,
    -2431,
    -6890), (7306, 442, 1055)), 2, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0087 : BasePool := (.node gPool3p72_pool72_part_0085
    gPool3p72_pool72_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0088 : BasePool := (.leaf ⟨((2641, -4838, -4930), (-790,
    -5455, 4930), (-6862, -1234, -2465)), 2, 4, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0089 : BasePool := (.leaf ⟨((-6385, 3598, 986), (-2030,
    -1711, -6902), (-3130, -6230, 2465)), 3, 6, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0090 : BasePool := (.node gPool3p72_pool72_part_0088
    gPool3p72_pool72_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0091 : BasePool := (.node gPool3p72_pool72_part_0087
    gPool3p72_pool72_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0092 : BasePool := (.node gPool3p72_pool72_part_0084
    gPool3p72_pool72_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0093 : BasePool := (.node gPool3p72_pool72_part_0077
    gPool3p72_pool72_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0094 : BasePool := (.leaf ⟨((5713, 4130, 2234), (2030,
    -5345, 4690), (4234,
    -3010, -5263)), 4, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0095 : BasePool := (.leaf ⟨((527, 7310, -986), (5410,
    -1055,
    -4930), (-5014, -370,
    -5423)), 2, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0096 : BasePool := (.node gPool3p72_pool72_part_0094
    gPool3p72_pool72_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0097 : BasePool := (.leaf ⟨((6607, -3026, 1370), (-926,
    -4607, -5710), (3190, 4930,
    -4495)), 2, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0098 : BasePool := (.leaf ⟨((4063, 1666, -5950), (6034,
    463,
    4250), (1330, -7190, -1105)),
    2, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0099 : BasePool := (.node gPool3p72_pool72_part_0097
    gPool3p72_pool72_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0100 : BasePool := (.node gPool3p72_pool72_part_0096
    gPool3p72_pool72_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0101 : BasePool := (.leaf ⟨((-5599, 2182, 4310), (-4730,
    -1135, -5570), (-982,
    -6974, 2255)), 3, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0102 : BasePool := (.leaf ⟨((335, 3970, -6230), (6034,
    -3745, -2062), (-4262,
    -4990, -3409)), 4, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0103 : BasePool := (.node gPool3p72_pool72_part_0101
    gPool3p72_pool72_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0104 : BasePool := (.leaf ⟨((-2785, 6830, -530), (2686,
    1615, 6698), (6302,
    2330, -3089)), 2, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0105 : BasePool := (.leaf ⟨((5185, 4570, 2630), (-2822,
    5521, -4030), (-4454, 1822,
    5615)), 2, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0106 : BasePool := (.node gPool3p72_pool72_part_0104
    gPool3p72_pool72_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0107 : BasePool := (.node gPool3p72_pool72_part_0103
    gPool3p72_pool72_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0108 : BasePool := (.node gPool3p72_pool72_part_0100
    gPool3p72_pool72_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0109 : BasePool := (.leaf ⟨((1615, 1258, 7106), (7030,
    -1919,
    -1258), (1630, 7030, -1615)), 2, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0110 : BasePool := (.leaf ⟨((895, 3850, -6250), (-5110,
    4847, 2254),
    (5270, 4046, 3247)), 2, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0111 : BasePool := (.node gPool3p72_pool72_part_0109
    gPool3p72_pool72_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0112 : BasePool := (.leaf ⟨((-5185, 5230, -670), (-4114,
    -3425,
    5102), (3298, 3950, 5311)), 3, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0113 : BasePool := (.leaf ⟨((7055, -890, 2030), (1462,
    6959,
    -2030),
    (-1666, 2338, 6815)), 3, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0114 : BasePool := (.node gPool3p72_pool72_part_0112
    gPool3p72_pool72_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0115 : BasePool := (.node gPool3p72_pool72_part_0111
    gPool3p72_pool72_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0116 : BasePool := (.leaf ⟨((2785, 6302, -2686), (-530,
    3089,
    6698), (6830, -2330, 1615)), 4, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0117 : BasePool := (.leaf ⟨((3905, 6202, -986), (1610,
    -2111, -6902),
    (-6070, 3430, -2465)), 4, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0118 : BasePool := (.node gPool3p72_pool72_part_0116
    gPool3p72_pool72_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0119 : BasePool := (.leaf ⟨((-4655, 4418, -3674), (4610,
    49,
    -5782),
    (-3430, -5930, -2785)), 3, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0120 : BasePool := (.leaf ⟨((2975, 3730, 5650), (-6766,
    1855, 2338), (-238,
    -6110, 4159)), 4, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0121 : BasePool := (.node gPool3p72_pool72_part_0119
    gPool3p72_pool72_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0122 : BasePool := (.node gPool3p72_pool72_part_0118
    gPool3p72_pool72_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0123 : BasePool := (.node gPool3p72_pool72_part_0115
    gPool3p72_pool72_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0124 : BasePool := (.node gPool3p72_pool72_part_0108
    gPool3p72_pool72_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0125 : BasePool := (.node gPool3p72_pool72_part_0093
    gPool3p72_pool72_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0126 : BasePool := (.node gPool3p72_pool72_part_0062
    gPool3p72_pool72_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0127 : BasePool := (.leaf ⟨((4321,
    -2378, 5510), (5930, 2735, -3470), (-922, 6446, 3505)), 2, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0128 : BasePool := (.leaf ⟨((-895, -7250,
    -1150), (670, 1073, -7286), (7310, -986, 527)), 3, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0129 : BasePool := (.node gPool3p72_pool72_part_0127
    gPool3p72_pool72_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0130 : BasePool := (.leaf ⟨((-4945, 4690,
    2870), (-4690, -1583, -5494), (-2870, -5494, 4033)), 3, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0131 : BasePool := (.leaf ⟨((7313, 370,
    -1034), (1090, -3295, 6530), (-134, -6610, -3313)), 4, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0132 : BasePool := (.node gPool3p72_pool72_part_0130
    gPool3p72_pool72_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0133 : BasePool := (.node gPool3p72_pool72_part_0129
    gPool3p72_pool72_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0134 : BasePool := (.leaf ⟨((2305, -6670, 2210), (-4894,
    145, 5542), (-5042, -3190, -4369)), 4, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0135 : BasePool := (.leaf ⟨((-4255, 5930, -1190), (-5146,
    -2785, 4522), (3178, 3430, 5729)), 2, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0136 : BasePool := (.node gPool3p72_pool72_part_0134
    gPool3p72_pool72_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0137 : BasePool := (.leaf ⟨((-4031, -5858, -2030),
    (-5950,
    2975, 3230), (-1742, 3394, -6335)), 1, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0138 : BasePool := (.leaf ⟨((961, -6602, 3190), (5270,
    -1615, -4930), (5098, 2914, 4495)), 1, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0139 : BasePool := (.node gPool3p72_pool72_part_0137
    gPool3p72_pool72_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0140 : BasePool := (.node gPool3p72_pool72_part_0136
    gPool3p72_pool72_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0141 : BasePool := (.node gPool3p72_pool72_part_0133
    gPool3p72_pool72_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0142 : BasePool := (.leaf ⟨((-3073, -6250, 2486), (3430,
    895, 6490), (-5786, 3850, 2527)), 1, 2, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0143 : BasePool := (.leaf ⟨((-7055, 1870, -1190), (286,
    4705, 5698), (2198, 5390, -4561)), 1, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0144 : BasePool := (.node gPool3p72_pool72_part_0142
    gPool3p72_pool72_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0145 : BasePool := (.leaf ⟨((-161, -6902, 2650), (-3130,
    2465, 6230), (-6698, -986, -2975)), 1, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0146 : BasePool := (.leaf ⟨((-895, 7310, -670), (7282,
    799,
    -1010), (-926, -782, -7295)), 1, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0147 : BasePool := (.node gPool3p72_pool72_part_0145
    gPool3p72_pool72_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0148 : BasePool := (.node gPool3p72_pool72_part_0144
    gPool3p72_pool72_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0149 : BasePool := (.leaf ⟨((-4097, 5746, -2210), (-754,
    -3103, -6670), (-6110, -3470, 2305)), 1, 4, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0150 : BasePool := (.leaf ⟨((-5521, 2822, 4030), (-4570,
    -5185, -2630), (1822, -4454, 5615)), 2, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0151 : BasePool := (.node gPool3p72_pool72_part_0149
    gPool3p72_pool72_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0152 : BasePool := (.leaf ⟨((-2689, 6698, -1610), (6650,
    2975, 1270), (1798, -986, -7105)), 2, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0153 : BasePool := (.leaf ⟨((5345, -4690, -2030), (-3122,
    -671, -6670), (4046, 5678, -2465)), 2, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0154 : BasePool := (.node gPool3p72_pool72_part_0152
    gPool3p72_pool72_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0155 : BasePool := (.node gPool3p72_pool72_part_0151
    gPool3p72_pool72_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0156 : BasePool := (.node gPool3p72_pool72_part_0148
    gPool3p72_pool72_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0157 : BasePool := (.node gPool3p72_pool72_part_0141
    gPool3p72_pool72_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0158 : BasePool := (.leaf ⟨((2273, -6886, 1450), (314,
    -1423, -7250), (7030, 2290,
    -145)), 2, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0159 : BasePool := (.leaf ⟨((-3551, -5270, 3782), (-3782,
    5185, 3674), (-5270, -170,
    -5185)), 2, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0160 : BasePool := (.node gPool3p72_pool72_part_0158
    gPool3p72_pool72_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0161 : BasePool := (.leaf ⟨((5215, -4970, 1670), (-5062,
    -4159, 3430), (-1366,
    -3562, -6335)), 2, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0162 : BasePool := (.leaf ⟨((-2641, -6862, 790), (-4930,
    2465, 4930), (-4838, 1234,
    -5455)), 2, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0163 : BasePool := (.node gPool3p72_pool72_part_0161
    gPool3p72_pool72_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0164 : BasePool := (.node gPool3p72_pool72_part_0160
    gPool3p72_pool72_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0165 : BasePool := (.leaf ⟨((-2975, -50, 6770), (-6562,
    1841, -2870),
    (-1666, -7162, -785)), 2, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0166 : BasePool := (.leaf ⟨((1135, 7306, -142), (-4730,
    625,
    -5650),
    (-5570, 958, 4769)), 2, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0167 : BasePool := (.node gPool3p72_pool72_part_0165
    gPool3p72_pool72_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0168 : BasePool := (.leaf ⟨((-4961, 2402, 4930), (5410,
    1055, 4930),
    (898, 6914, -2465)), 3, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0169 : BasePool := (.leaf ⟨((3313, -3466, -5630), (-2666,
    -6463, 2410), (-6050,
    950, -4145)), 3, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0170 : BasePool := (.node gPool3p72_pool72_part_0168
    gPool3p72_pool72_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0171 : BasePool := (.node gPool3p72_pool72_part_0167
    gPool3p72_pool72_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0172 : BasePool := (.node gPool3p72_pool72_part_0164
    gPool3p72_pool72_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0173 : BasePool := (.leaf ⟨((7295, -530, -1090), (-814,
    2785, -6802), (898, 6830, 2689)), 3, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0174 : BasePool := (.leaf ⟨((385, 7370, -470), (6538,
    -559,
    -3410), (-3434, -238, -6545)), 3, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0175 : BasePool := (.node gPool3p72_pool72_part_0173
    gPool3p72_pool72_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0176 : BasePool := (.leaf ⟨((-4367, 4706, 3670), (5794,
    4433, 1210), (-1430, 3590, -6305)), 3, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0177 : BasePool := (.leaf ⟨((769, -7258, 1190), (-6650,
    -175,
    3230), (-3142, -1406, -6545)), 4, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0178 : BasePool := (.node gPool3p72_pool72_part_0176
    gPool3p72_pool72_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0179 : BasePool := (.node gPool3p72_pool72_part_0175
    gPool3p72_pool72_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0180 : BasePool := (.leaf ⟨((3361, 698, -6550),
    (1930, -7135, 230), (-6298, -1814, -3425)), 4, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0181 : BasePool := (.leaf ⟨((-2543, 4226, 5510),
    (-3026, 4607, -4930), (-6250, -3950, 145)), 4, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0182 : BasePool := (.node gPool3p72_pool72_part_0180
    gPool3p72_pool72_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0183 : BasePool := (.leaf ⟨((1855, -1870,
    -6910), (-1666, -7055, 1462), (-6962, 1190, -2191)), 4, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0184 : BasePool := (.leaf ⟨((-785, 2870, 6770),
    (-406, -6815, 2842), (7342, -70, 881)), 4, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0185 : BasePool := (.node gPool3p72_pool72_part_0183
    gPool3p72_pool72_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0186 : BasePool := (.node gPool3p72_pool72_part_0182
    gPool3p72_pool72_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0187 : BasePool := (.node gPool3p72_pool72_part_0179
    gPool3p72_pool72_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0188 : BasePool := (.node gPool3p72_pool72_part_0172
    gPool3p72_pool72_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0189 : BasePool := (.node gPool3p72_pool72_part_0157
    gPool3p72_pool72_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0190 : BasePool := (.leaf ⟨((-1457, 26, 7250), (-7226,
    -607,
    -1450), (590, -7370, 145)), 4, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0191 : BasePool := (.leaf ⟨((-2095, -5930, -3890), (170,
    -4097, 6154), (-7090, 1654, 1297)), 4, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0192 : BasePool := (.node gPool3p72_pool72_part_0190
    gPool3p72_pool72_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0193 : BasePool := (.leaf ⟨((1055, 1370, 7190), (370,
    -7265,
    1330), (7310, 170, -1105)), 1, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0194 : BasePool := (.leaf ⟨((-5887, -1870, -4066), (290,
    6545, -3430), (4466, -2890, -5137)), 1, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0195 : BasePool := (.node gPool3p72_pool72_part_0193
    gPool3p72_pool72_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0196 : BasePool := (.node gPool3p72_pool72_part_0192
    gPool3p72_pool72_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0197 : BasePool := (.leaf ⟨((-5423, -986, 4930), (-614,
    7327, 790), (-4990, 170, -5455)), 1, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0198 : BasePool := (.leaf ⟨((-1423, 314, 7250), (-6886,
    2273, -1450), (-2290, -7030, -145)), 1, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0199 : BasePool := (.node gPool3p72_pool72_part_0197
    gPool3p72_pool72_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0200 : BasePool := (.leaf ⟨((3361, -698, 6550), (-1930,
    -7135, 230), (6298, -1814, -3425)), 1, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0201 : BasePool := (.leaf ⟨((6319, 2210, 3142), (2942,
    1105,
    -6694), (-2470, 6970, 65)), 3, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0202 : BasePool := (.node gPool3p72_pool72_part_0200
    gPool3p72_pool72_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0203 : BasePool := (.node gPool3p72_pool72_part_0199
    gPool3p72_pool72_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0204 : BasePool := (.node gPool3p72_pool72_part_0196
    gPool3p72_pool72_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0205 : BasePool := (.leaf ⟨((3137, 4990, 4466), (6370,
    -3745, -290), (2066, 3970, -5887)), 3, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0206 : BasePool := (.leaf ⟨((5375, -2750, -4270), (4318,
    -799, 5950), (-2674, -6818, 1025)), 3, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0207 : BasePool := (.node gPool3p72_pool72_part_0205
    gPool3p72_pool72_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0208 : BasePool := (.leaf ⟨((4465, 4970, 3170), (-4886,
    5345, -1498), (-3298, -1190, 6511)), 4, 2, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0209 : BasePool := (.leaf ⟨((4591, -5110, 2738), (4438,
    5345, 2534), (-3730, 70, 6385)), 4, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0210 : BasePool := (.node gPool3p72_pool72_part_0208
    gPool3p72_pool72_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0211 : BasePool := (.node gPool3p72_pool72_part_0207
    gPool3p72_pool72_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0212 : BasePool := (.leaf ⟨((-7055, -1930, -1090), (2074,
    -4465, -5518), (782, -5570, 4801)), 4, 2,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0213 : BasePool := (.leaf ⟨((-1919, 3470, -6242), (-7058,
    65, 2206), (1090, 6530, 3295)), 3, 2, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0214 : BasePool := (.node gPool3p72_pool72_part_0212
    gPool3p72_pool72_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0215 : BasePool := (.leaf ⟨((-4655, -3674, 4418), (-3430,
    -2785, -5930), (4610, -5782, 49)), 2, 5,
    8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0216 : BasePool := (.leaf ⟨((-5777, -4510, -986), (-3890,
    3905, 4930), (-2486, 4370, -5423)), 3, 2, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0217 : BasePool := (.node gPool3p72_pool72_part_0215
    gPool3p72_pool72_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0218 : BasePool := (.node gPool3p72_pool72_part_0214
    gPool3p72_pool72_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0219 : BasePool := (.node gPool3p72_pool72_part_0211
    gPool3p72_pool72_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0220 : BasePool := (.node gPool3p72_pool72_part_0204
    gPool3p72_pool72_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0221 : BasePool := (.leaf ⟨((49, 5930, -4418), (-5782,
    2785,
    3674), (4610,
    3430, 4655)), 3, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0222 : BasePool := (.leaf ⟨((-4913, 4334, -3430), (1666,
    5537, 4610), (5270, 2290,
    -4655)), 4, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0223 : BasePool := (.node gPool3p72_pool72_part_0221
    gPool3p72_pool72_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0224 : BasePool := (.leaf ⟨((-3647, 5950, -2446), (-5230,
    -1105, 5110), (3746,
    4250, 4753)), 2, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0225 : BasePool := (.leaf ⟨((-4913, 4334, 3430), (1666,
    5537, -4610), (-5270, -2290,
    -4655)), 3, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0226 : BasePool := (.node gPool3p72_pool72_part_0224
    gPool3p72_pool72_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0227 : BasePool := (.node gPool3p72_pool72_part_0223
    gPool3p72_pool72_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0228 : BasePool := (.leaf ⟨((5105, 5122, 1546), (-4990,
    5329, -1178),
    (-1930, -230, 7135)), 4, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0229 : BasePool := (.leaf ⟨((-3505, 2326, -6082), (-3130,
    5455, 3890),
    (5710, 4418, -1601)), 3, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0230 : BasePool := (.node gPool3p72_pool72_part_0228
    gPool3p72_pool72_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0231 : BasePool := (.leaf ⟨((6671, -1490, -2822), (-1778,
    3695,
    -6154), (2650, 6230, 2975)), 4, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0232 : BasePool := (.leaf ⟨((-5215, 106, -5242), (-4970,
    2255, 4990),
    (1670, 7042, -1519)), 3, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0233 : BasePool := (.node gPool3p72_pool72_part_0231
    gPool3p72_pool72_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0234 : BasePool := (.node gPool3p72_pool72_part_0230
    gPool3p72_pool72_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0235 : BasePool := (.node gPool3p72_pool72_part_0227
    gPool3p72_pool72_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0236 : BasePool := (.leaf ⟨((-2465, -4930, 4930),
    (-5678, -1615, -4454), (4046, -5270, -3247)), 3, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0237 : BasePool := (.leaf ⟨((-1055, 6110, 4030),
    (-6890, 545, -2630), (-2470, -4130, 5615)), 3, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0238 : BasePool := (.node gPool3p72_pool72_part_0236
    gPool3p72_pool72_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0239 : BasePool := (.leaf ⟨((405, -7380, -240),
    (-3060, 51, -6732), (6720, 468, -3051)), 0, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0240 : BasePool := (.leaf ⟨((-2547, -6396, 2700), (1380,
    -3285, -6480), (6804, -1728, 2325)), 0, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0241 : BasePool := (.node gPool3p72_pool72_part_0239
    gPool3p72_pool72_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0242 : BasePool := (.node gPool3p72_pool72_part_0238
    gPool3p72_pool72_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0243 : BasePool := (.leaf ⟨((-6579, 2028,
    -2700), (-1428, -7029, -1800), (-3060, -1080, 6645)), 0, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0244 : BasePool := (.leaf ⟨((6785, -1870,
    2270), (-398, -6239, -3950), (2914, 3502, -5825)), 1, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0245 : BasePool := (.node gPool3p72_pool72_part_0243
    gPool3p72_pool72_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0246 : BasePool := (.leaf ⟨((-4097,
    6154, -170), (-5846, -3953, -2210), (-1930, -1090, 7055)), 1, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0247 : BasePool := (.leaf ⟨((-5759,
    2938, -3590), (-2570, -6785, -1430), (-3862, 134, 6305)), 1, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0248 : BasePool := (.node gPool3p72_pool72_part_0246
    gPool3p72_pool72_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0249 : BasePool := (.node gPool3p72_pool72_part_0245
    gPool3p72_pool72_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0250 : BasePool := (.node gPool3p72_pool72_part_0242
    gPool3p72_pool72_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0251 : BasePool := (.node gPool3p72_pool72_part_0235
    gPool3p72_pool72_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0252 : BasePool := (.node gPool3p72_pool72_part_0220
    gPool3p72_pool72_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0253 : BasePool := (.node gPool3p72_pool72_part_0189
    gPool3p72_pool72_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0254 : BasePool := (.node gPool3p72_pool72_part_0126
    gPool3p72_pool72_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0255 : BasePool := (.leaf ⟨((-5567, 3694, -3170), (-4306,
    -5983, 590), (-2270,
    2290, 6655)), 1, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0256 : BasePool := (.leaf ⟨((-6545, 3430, -290), (-986,
    -2465, -6902), (-3298, -6070,
    2639)), 1, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0257 : BasePool := (.node gPool3p72_pool72_part_0255
    gPool3p72_pool72_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0258 : BasePool := (.leaf ⟨((-4415, 4846, -3422), (1870,
    5185, 4930), (5630, 2078,
    -4321)), 1, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0259 : BasePool := (.leaf ⟨((3905, -4930, 3890), (-4370,
    -5423, -2486), (4510, -986,
    -5777)), 1, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0260 : BasePool := (.node gPool3p72_pool72_part_0258
    gPool3p72_pool72_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0261 : BasePool := (.node gPool3p72_pool72_part_0257
    gPool3p72_pool72_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0262 : BasePool := (.leaf ⟨((-1105, -5746, -4522), (1330,
    -4655, 5590),
    (-7190, 22, 1729)), 1, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0263 : BasePool := (.leaf ⟨((6271, 478, 3890), (3470,
    2735,
    -5930), (-1822,
    6854, 2095)), 2, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0264 : BasePool := (.node gPool3p72_pool72_part_0262
    gPool3p72_pool72_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0265 : BasePool := (.leaf ⟨((401, 5990, 4318), (6518,
    1745,
    -3026), (-3470,
    3970, -5185)), 2, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0266 : BasePool := (.leaf ⟨((2975, -3730, 5650), (-1666,
    -6385, -3338), (6562, 70,
    -3409)), 2, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0267 : BasePool := (.node gPool3p72_pool72_part_0265
    gPool3p72_pool72_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0268 : BasePool := (.node gPool3p72_pool72_part_0264
    gPool3p72_pool72_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0269 : BasePool := (.node gPool3p72_pool72_part_0261
    gPool3p72_pool72_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0270 : BasePool := (.leaf ⟨((-2191, 1190, -6962), (-1462,
    7055,
    1666), (6910, 1870, -1855)), 2, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0271 : BasePool := (.leaf ⟨((-3695, 3430, -5410), (6230,
    3377, -2114),
    (1490, -5614, -4577)), 2, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0272 : BasePool := (.node gPool3p72_pool72_part_0270
    gPool3p72_pool72_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0273 : BasePool := (.leaf ⟨((6385, -2534, 2738), (70,
    -5345,
    -5110),
    (3730, 4438, -4591)), 2, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0274 : BasePool := (.leaf ⟨((-3505, 2690, -5930), (-3470,
    4927, 4286), (5510,
    4814, -1073)), 2, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0275 : BasePool := (.node gPool3p72_pool72_part_0273
    gPool3p72_pool72_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0276 : BasePool := (.node gPool3p72_pool72_part_0272
    gPool3p72_pool72_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0277 : BasePool := (.leaf ⟨((6815, -406, 2842), (2870,
    785,
    -6770),
    (70, 7342, 881)), 2, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0278 : BasePool := (.leaf ⟨((-175, -7258, -1406), (-6650,
    769, -3142), (3230,
    1190, -6545)), 2, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0279 : BasePool := (.node gPool3p72_pool72_part_0277
    gPool3p72_pool72_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0280 : BasePool := (.leaf ⟨((-3535, 1270, -6370), (-3718,
    5551, 3170),
    (5326, 4718, -2015)), 3, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0281 : BasePool := (.leaf ⟨((7055, -2030, 890), (-1666,
    -6815, -2338), (1462,
    2030, -6959)), 3, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0282 : BasePool := (.node gPool3p72_pool72_part_0280
    gPool3p72_pool72_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0283 : BasePool := (.node gPool3p72_pool72_part_0279
    gPool3p72_pool72_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0284 : BasePool := (.node gPool3p72_pool72_part_0276
    gPool3p72_pool72_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0285 : BasePool := (.node gPool3p72_pool72_part_0269
    gPool3p72_pool72_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0286 : BasePool := (.leaf ⟨((2543, 6250, 3026),
    (-5510, -145, 4930), (4226, -3950, 4607)), 3, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0287 : BasePool := (.leaf ⟨((401, -5990, -4318), (-6518,
    1745, -3026), (3470, 3970, -5185)), 3, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0288 : BasePool := (.node gPool3p72_pool72_part_0286
    gPool3p72_pool72_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0289 : BasePool := (.leaf ⟨((1153, -4510, 5746),
    (-5630, -4255, -2210), (4654, -4030, -4097)), 3, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0290 : BasePool := (.leaf ⟨((-3983, 6230, 94),
    (-6070, -3905, 1610), (1406, 790, 7217)), 3, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0291 : BasePool := (.node gPool3p72_pool72_part_0289
    gPool3p72_pool72_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0292 : BasePool := (.node gPool3p72_pool72_part_0288
    gPool3p72_pool72_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0293 : BasePool := (.leaf ⟨((-4097, 4250,
    -4454), (5350, 5105, -50), (3046, -3250, -5903)), 3, 3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0294 : BasePool := (.leaf ⟨((-4031, 2570,
    -5642), (-2842, 5215, 4406), (5510, 4570, -1855)), 3, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0295 : BasePool := (.node gPool3p72_pool72_part_0293
    gPool3p72_pool72_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0296 : BasePool := (.leaf ⟨((-1855,
    7150, 350), (1870, 833, -7106), (-6910, -1694, -2017)), 3, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0297 : BasePool := (.leaf ⟨((-5215, 1366,
    -5062), (-1670, 6335, 3430), (4970, 3562, -4159)), 3, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0298 : BasePool := (.node gPool3p72_pool72_part_0296
    gPool3p72_pool72_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0299 : BasePool := (.node gPool3p72_pool72_part_0295
    gPool3p72_pool72_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0300 : BasePool := (.node gPool3p72_pool72_part_0292
    gPool3p72_pool72_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0301 : BasePool := (.leaf ⟨((-5105, 5150, 1450), (-3250,
    -4577, 4814), (4250, 2686, 5423)), 3, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0302 : BasePool := (.leaf ⟨((335, -2270, 7030), (-562,
    7009,
    2290), (-7366, -638, 145)), 4, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0303 : BasePool := (.node gPool3p72_pool72_part_0301
    gPool3p72_pool72_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0304 : BasePool := (.leaf ⟨((3505, -5710, -3130), (6082,
    1601, 3890), (-2326, -4418, 5455)), 4, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0305 : BasePool := (.leaf ⟨((4433, -4706, -3590), (5794,
    4367, 1430), (1210, -3670, 6305)), 4, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0306 : BasePool := (.node gPool3p72_pool72_part_0304
    gPool3p72_pool72_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0307 : BasePool := (.node gPool3p72_pool72_part_0303
    gPool3p72_pool72_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0308 : BasePool := (.leaf ⟨((209, 5962, -4370), (6970,
    -1615, -1870), (-2462, -4066, -5665)), 4, 1, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0309 : BasePool := (.leaf ⟨((6545, -3230, -1190), (1826,
    5425, -4682), (2918, 3850, 5599)), 4, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0310 : BasePool := (.node gPool3p72_pool72_part_0308
    gPool3p72_pool72_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0311 : BasePool := (.leaf ⟨((-3311, 4550, -4798), (6602,
    2575, -2114), (370, -5230, -5215)), 4, 2, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0312 : BasePool := (.leaf ⟨((1343, -1190, 7174), (1450,
    -7105, -1450), (7126, 1670, -1057)), 4, 2, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0313 : BasePool := (.node gPool3p72_pool72_part_0311
    gPool3p72_pool72_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0314 : BasePool := (.node gPool3p72_pool72_part_0310
    gPool3p72_pool72_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0315 : BasePool := (.node gPool3p72_pool72_part_0307
    gPool3p72_pool72_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0316 : BasePool := (.node gPool3p72_pool72_part_0300
    gPool3p72_pool72_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0317 : BasePool := (.node gPool3p72_pool72_part_0285
    gPool3p72_pool72_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0318 : BasePool := (.leaf ⟨((-625, -4730, 5650), (1126,
    -5665,
    -4618), (7282, 470, 1199)), 4, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0319 : BasePool := (.leaf ⟨((-1615, -5678, -4454), (6830,
    271, -2822),
    (2330, -4730, 5185)), 4, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0320 : BasePool := (.node gPool3p72_pool72_part_0318
    gPool3p72_pool72_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0321 : BasePool := (.leaf ⟨((2465, 3106, -6242), (4930,
    3905, 3890),
    (4930, -5458, -769)), 4, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0322 : BasePool := (.leaf ⟨((2095, -4318, -5626), (1310,
    6001, -4118),
    (6970, 170, 2465)), 4, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0323 : BasePool := (.node gPool3p72_pool72_part_0321
    gPool3p72_pool72_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0324 : BasePool := (.node gPool3p72_pool72_part_0320
    gPool3p72_pool72_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0325 : BasePool := (.leaf ⟨((2015, -6434, -3038), (3170,
    -2015,
    6370), (-6370, -3038, 2209)), 4, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0326 : BasePool := (.leaf ⟨((-5185, 5158, -1094), (-5270,
    -5119,
    842), (-170, 1370, 7265)), 4, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0327 : BasePool := (.node gPool3p72_pool72_part_0325
    gPool3p72_pool72_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0328 : BasePool := (.leaf ⟨((-3841, 5830, -2438), (-2438,
    1265,
    6866), (5830, 4370, 1265)), 4, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0329 : BasePool := (.leaf ⟨((-4591, -5150, 2662), (562,
    -3775, -6334),
    (5770, -3730, 2735)), 4, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0330 : BasePool := (.node gPool3p72_pool72_part_0328
    gPool3p72_pool72_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0331 : BasePool := (.node gPool3p72_pool72_part_0327
    gPool3p72_pool72_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0332 : BasePool := (.node gPool3p72_pool72_part_0324
    gPool3p72_pool72_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0333 : BasePool := (.leaf ⟨((1073, 4814, 5510),
    (5714, 2927, -3670), (-4570, 4790, -3295)), 1, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0334 : BasePool := (.leaf ⟨((-7295, -926, -782), (670,
    895, -7310), (1010, -7282, -799)), 1, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0335 : BasePool := (.node gPool3p72_pool72_part_0333
    gPool3p72_pool72_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0336 : BasePool := (.leaf ⟨((-4193, 1190, -5974), (890,
    -7055, -2030), (-6026, -1870, 3857)), 4, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0337 : BasePool := (.leaf ⟨((-4415, 5630, -1870), (-3694,
    -785, 6358), (4642, 4730, 3281)), 4, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0338 : BasePool := (.node gPool3p72_pool72_part_0336
    gPool3p72_pool72_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0339 : BasePool := (.node gPool3p72_pool72_part_0335
    gPool3p72_pool72_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0340 : BasePool := (.leaf ⟨((3295, -5878, -3046),
    (5510, 4321, -2378), (3670, -1210, 6305)), 4, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0341 : BasePool := (.leaf ⟨((-2465, 4930, -4930), (3430,
    -3695, -5410), (-6070, -4090, -1055)), 2, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0342 : BasePool := (.node gPool3p72_pool72_part_0340
    gPool3p72_pool72_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0343 : BasePool := (.leaf ⟨((-3843, -5424, -3240),
    (-4080, -765, 6120), (-4824, 4968, -2595)), 0, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0344 : BasePool := (.leaf ⟨((-765, 6936, 2448),
    (-7320, -477, -936), (-720, -2520, 6915)), 0, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0345 : BasePool := (.node gPool3p72_pool72_part_0343
    gPool3p72_pool72_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0346 : BasePool := (.node gPool3p72_pool72_part_0342
    gPool3p72_pool72_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0347 : BasePool := (.node gPool3p72_pool72_part_0339
    gPool3p72_pool72_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0348 : BasePool := (.node gPool3p72_pool72_part_0332
    gPool3p72_pool72_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0349 : BasePool := (.leaf ⟨((-97, 7154, -1870), (6754,
    847,
    2890), (3010, -1670, -6545)), 1, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0350 : BasePool := (.leaf ⟨((-4145, 5950, 1450), (4270,
    4063, -4466), (-4390, -1666, -5713)), 1, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0351 : BasePool := (.node gPool3p72_pool72_part_0349
    gPool3p72_pool72_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0352 : BasePool := (.leaf ⟨((-7105, 1190, 1670), (-1450,
    1343, -7126), (-1450, -7174, -1057)), 1, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0353 : BasePool := (.leaf ⟨((-3295, -6574, -782), (-370,
    1055, -7310), (6610, -3218, -799)), 2, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0354 : BasePool := (.node gPool3p72_pool72_part_0352
    gPool3p72_pool72_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0355 : BasePool := (.node gPool3p72_pool72_part_0351
    gPool3p72_pool72_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0356 : BasePool := (.leaf ⟨((-2815, -4006, 5542), (-5770,
    -1825, -4250), (3670, -5942, -2431)), 2,
    5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0357 : BasePool := (.leaf ⟨((145, -4930, 5510), (-2386,
    5185, 4702), (-6998, -1870, -1489)), 4, 2, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0358 : BasePool := (.node gPool3p72_pool72_part_0356
    gPool3p72_pool72_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0359 : BasePool := (.leaf ⟨((3857, 1870, -6026), (-2030,
    7055, 890), (5974, 1190, 4193)), 4, 3, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0360 : BasePool := (.leaf ⟨((-6305, 3862, -134), (-3590,
    -5759, 2938), (1430, 2570, 6785)), 1, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0361 : BasePool := (.node gPool3p72_pool72_part_0359
    gPool3p72_pool72_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0362 : BasePool := (.node gPool3p72_pool72_part_0358
    gPool3p72_pool72_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0363 : BasePool := (.node gPool3p72_pool72_part_0355
    gPool3p72_pool72_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0364 : BasePool := (.leaf ⟨((-1327, 2030, -6986), (5390,
    -4495, -2330), (-4886, -5510,
    -673)), 2, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0365 : BasePool := (.leaf ⟨((6385, -3722, 254), (-1370,
    -1871, 7022), (-3470, -6110,
    -2305)), 2, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0366 : BasePool := (.node gPool3p72_pool72_part_0364
    gPool3p72_pool72_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0367 : BasePool := (.leaf ⟨((-3073, 6250, -2486), (-3430,
    895, 6490), (5786, 3850,
    2527)), 4, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0368 : BasePool := (.leaf ⟨((-5825, 230, 4550), (-4186,
    -3185, -5198), (1798, -6670,
    2639)), 4, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0369 : BasePool := (.node gPool3p72_pool72_part_0367
    gPool3p72_pool72_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0370 : BasePool := (.node gPool3p72_pool72_part_0366
    gPool3p72_pool72_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0371 : BasePool := (.leaf ⟨((3905, 986, -6202), (6070,
    -2465, 3430),
    (-1610, -6902, -2111)), 1, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0372 : BasePool := (.leaf ⟨((799, -7310, 782), (3218,
    1055,
    6574), (-6610,
    -370, 3295)), 2, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0373 : BasePool := (.node gPool3p72_pool72_part_0371
    gPool3p72_pool72_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0374 : BasePool := (.leaf ⟨((-2975, 2822, -6154), (2650,
    6671, 1778), (6230,
    -1490, -3695)), 4, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0375 : BasePool := (.leaf ⟨((-6545, 3298, -986), (-290,
    -2639, -6902), (-3430,
    -6070, 2465)), 1, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0376 : BasePool := (.node gPool3p72_pool72_part_0374
    gPool3p72_pool72_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0377 : BasePool := (.node gPool3p72_pool72_part_0373
    gPool3p72_pool72_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0378 : BasePool := (.node gPool3p72_pool72_part_0370
    gPool3p72_pool72_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0379 : BasePool := (.node gPool3p72_pool72_part_0363
    gPool3p72_pool72_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0380 : BasePool := (.node gPool3p72_pool72_part_0348
    gPool3p72_pool72_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0381 : BasePool := (.node gPool3p72_pool72_part_0317
    gPool3p72_pool72_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0382 : BasePool := (.leaf ⟨((-3915,
    1080, 6180), (-2088, 6645, -2484), (-5916, -3060, -3213)), 0, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0383 : BasePool := (.leaf ⟨((4031, 5510,
    -2842), (-2842, 4655, 4994), (5510, -1630, 4655)), 1, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0384 : BasePool := (.node gPool3p72_pool72_part_0382
    gPool3p72_pool72_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0385 : BasePool := (.leaf ⟨((-1871,
    -6110, -3722), (7022, -2305, 254), (-1370, -3470, 6385)), 1, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0386 : BasePool := (.leaf ⟨((-497,
    -6446, 3590), (4046, -3247, -5270), (6170, 1610, 3745)), 2, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0387 : BasePool := (.node gPool3p72_pool72_part_0385
    gPool3p72_pool72_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0388 : BasePool := (.node gPool3p72_pool72_part_0384
    gPool3p72_pool72_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0389 : BasePool := (.leaf ⟨((-271, 3422, 6550), (7390,
    145,
    230), (-22, 6554, -3425)), 2, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0390 : BasePool := (.leaf ⟨((7057,
    -2210, 26), (2210, 7055, -170), (26, 170, 7393)), 2, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0391 : BasePool := (.node gPool3p72_pool72_part_0389
    gPool3p72_pool72_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0392 : BasePool := (.leaf ⟨((-4769, 5650,
    -142), (-958, -625, 7306), (5570, 4730, 1135)), 2, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0393 : BasePool := (.leaf ⟨((-1007, -6650, 3074),
    (4570, 1855, 5510), (-5726, 2650, 3857)), 2, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0394 : BasePool := (.node gPool3p72_pool72_part_0392
    gPool3p72_pool72_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0395 : BasePool := (.node gPool3p72_pool72_part_0391
    gPool3p72_pool72_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0396 : BasePool := (.node gPool3p72_pool72_part_0388
    gPool3p72_pool72_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0397 : BasePool := (.leaf ⟨((-929,
    4990, 5378), (-622, -5455, 4954), (7310, 170, 1105)), 2, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0398 : BasePool := (.leaf ⟨((5185, -3470,
    -3970), (-4114, -6145, -2), (-3298, 2210, -6239)), 2, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0399 : BasePool := (.node gPool3p72_pool72_part_0397
    gPool3p72_pool72_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0400 : BasePool := (.leaf ⟨((-4321,
    -4930, -3422), (2078, -5185, 4846), (-5630, 1870, 4415)), 2, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0401 : BasePool := (.leaf ⟨((-2639,
    -4970, -4798), (-1798, -4465, 5614), (-6670, 3170, 385)), 2, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0402 : BasePool := (.node gPool3p72_pool72_part_0400
    gPool3p72_pool72_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0403 : BasePool := (.node gPool3p72_pool72_part_0399
    gPool3p72_pool72_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0404 : BasePool := (.leaf ⟨((-3617, 3190, 5606), (6250,
    145,
    3950), (1594, 6670, -2767)), 2, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0405 : BasePool := (.leaf ⟨((-3199,
    -6118, 2650), (4390, -4145, -4270), (5018, -274, 5425)), 2, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0406 : BasePool := (.node gPool3p72_pool72_part_0404
    gPool3p72_pool72_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0407 : BasePool := (.leaf ⟨((-1327, 6986, -2030), (4886,
    -673, -5510), (-5390, -2330, -4495)), 2, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0408 : BasePool := (.leaf ⟨((527, 6914, -2570), (-2414,
    -2273, -6610), (-6970, 1310, 2095)), 2, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0409 : BasePool := (.node gPool3p72_pool72_part_0407
    gPool3p72_pool72_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0410 : BasePool := (.node gPool3p72_pool72_part_0406
    gPool3p72_pool72_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0411 : BasePool := (.node gPool3p72_pool72_part_0403
    gPool3p72_pool72_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0412 : BasePool := (.node gPool3p72_pool72_part_0396
    gPool3p72_pool72_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0413 : BasePool := (.leaf ⟨((2785, 6830, 530), (6802,
    -2689,
    -1090), (-814, 898, -7295)), 4,
    1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0414 : BasePool := (.leaf ⟨((-4097, -5746, 2210), (754,
    -3103, -6670), (6110, -3470, 2305)), 4, 1, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0415 : BasePool := (.node gPool3p72_pool72_part_0413
    gPool3p72_pool72_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0416 : BasePool := (.leaf ⟨((1073, -7250, -986), (670,
    -895,
    7310), (-7286, -1150, 527)), 4, 2, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0417 : BasePool := (.leaf ⟨((1615, 5270, -4930), (4646,
    -4625, -3422), (-5522, -2350, -4321)), 4, 2, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0418 : BasePool := (.node gPool3p72_pool72_part_0416
    gPool3p72_pool72_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0419 : BasePool := (.node gPool3p72_pool72_part_0415
    gPool3p72_pool72_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0420 : BasePool := (.leaf ⟨((881, -6770, 2842), (7342,
    785,
    -406), (70, 2870, 6815)), 4, 3,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0421 : BasePool := (.leaf ⟨((6145, 2, -4114), (2210,
    -6239,
    3298), (-3470, -3970, -5185)), 4, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0422 : BasePool := (.node gPool3p72_pool72_part_0420
    gPool3p72_pool72_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0423 : BasePool := (.leaf ⟨((-2095, -3134, -6362),
    (-6830,
    -895, 2690), (-1910, 6638, -2641)), 4, 5, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0424 : BasePool := (.leaf ⟨((-2975, -6082, -2974),
    (-5950,
    799, 4318), (-3230, 4130, -5215)), 4, 6, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0425 : BasePool := (.node gPool3p72_pool72_part_0423
    gPool3p72_pool72_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0426 : BasePool := (.node gPool3p72_pool72_part_0422
    gPool3p72_pool72_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0427 : BasePool := (.node gPool3p72_pool72_part_0419
    gPool3p72_pool72_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0428 : BasePool := (.leaf ⟨((6545, -3374, 682), (1870,
    2255,
    -6790), (2890, 6182,
    2849)), 4, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0429 : BasePool := (.leaf ⟨((-6305, 3046, -2378), (3670,
    3295, -5510), (-1210, -5878,
    -4321)), 1, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0430 : BasePool := (.node gPool3p72_pool72_part_0428
    gPool3p72_pool72_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0431 : BasePool := (.leaf ⟨((-4895, -4730, -2890), (106,
    3775, -6358), (5542,
    -4250, -2431)), 2, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0432 : BasePool := (.leaf ⟨((-6385, 3730, 70), (-1666,
    -2975, 6562), (3338, 5650,
    3409)), 4, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0433 : BasePool := (.node gPool3p72_pool72_part_0431
    gPool3p72_pool72_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0434 : BasePool := (.node gPool3p72_pool72_part_0430
    gPool3p72_pool72_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0435 : BasePool := (.leaf ⟨((-2767, 1094, -6770), (6694,
    2017, -2410),
    (1490, -7030, -1745)), 2, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0436 : BasePool := (.leaf ⟨((-401, -5710, 4682), (-1682,
    -4495, -5626),
    (7190, -1370, -1055)), 4, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0437 : BasePool := (.node gPool3p72_pool72_part_0435
    gPool3p72_pool72_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0438 : BasePool := (.leaf ⟨((4223, 2414, -5570), (-5986,
    527,
    -4310), (-1010, 6970, 2255)), 2, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0439 : BasePool := (.leaf ⟨((5185, 4930, 1870), (-2078,
    4321, -5630),
    (-4846, 3422, 4415)), 1, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0440 : BasePool := (.node gPool3p72_pool72_part_0438
    gPool3p72_pool72_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0441 : BasePool := (.node gPool3p72_pool72_part_0437
    gPool3p72_pool72_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0442 : BasePool := (.node gPool3p72_pool72_part_0434
    gPool3p72_pool72_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0443 : BasePool := (.node gPool3p72_pool72_part_0427
    gPool3p72_pool72_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0444 : BasePool := (.node gPool3p72_pool72_part_0412
    gPool3p72_pool72_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0445 : BasePool := (.leaf ⟨((2609,
    6890, -638), (362, 545, 7366), (6910, -2630, -145)), 2, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0446 : BasePool := (.leaf ⟨((-3535, -6370,
    -1270), (5326, -2015, -4718), (3718, -3170, 5551)), 1, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0447 : BasePool := (.node gPool3p72_pool72_part_0445
    gPool3p72_pool72_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0448 : BasePool := (.leaf ⟨((6145,
    -1450, -3850), (3290, 5887, 3034), (2470, -4234, 5537)), 4, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0449 : BasePool := (.leaf ⟨((-1007, 3074,
    6650), (-5726, 3857, -2650), (-4570, -5510, 1855)), 4, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0450 : BasePool := (.node gPool3p72_pool72_part_0448
    gPool3p72_pool72_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0451 : BasePool := (.node gPool3p72_pool72_part_0447
    gPool3p72_pool72_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0452 : BasePool := (.leaf ⟨((3295, 4262, 5066), (-4790,
    5441, -1462), (-4570, -2630, 5185)), 4, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0453 : BasePool := (.leaf ⟨((3247, -6250, -2254), (-5270,
    -895, -5110), (4046, 3850, -4847)), 4, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0454 : BasePool := (.node gPool3p72_pool72_part_0452
    gPool3p72_pool72_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0455 : BasePool := (.leaf ⟨((2255, -4970, 4990), (6790,
    143,
    -2926), (1870, 5474, 4607)), 4, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0456 : BasePool := (.leaf ⟨((-3695, -3430, -5410), (314,
    -6335, 3802), (-6398, 1670, 3311)), 4, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0457 : BasePool := (.node gPool3p72_pool72_part_0455
    gPool3p72_pool72_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0458 : BasePool := (.node gPool3p72_pool72_part_0454
    gPool3p72_pool72_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0459 : BasePool := (.node gPool3p72_pool72_part_0451
    gPool3p72_pool72_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0460 : BasePool := (.leaf ⟨((435, -5796, 4572), (-5220,
    2997, 4296), (-5220, -3480, -3915)), 0, 5,
    6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0461 : BasePool := (.leaf ⟨((-1055, 6110, -4030), (6110,
    2977, 2914), (4030, -2914, -5473)), 4, 6, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0462 : BasePool := (.node gPool3p72_pool72_part_0460
    gPool3p72_pool72_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0463 : BasePool := (.leaf ⟨((5137, -5234, -950), (-2434,
    -3487, 6050), (-4730, -3890, -4145)), 1, 1,
    5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0464 : BasePool := (.leaf ⟨((785, 5630, 4730), (7138,
    559,
    -1850), (-1766, 4762, -5375)), 1, 1, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0465 : BasePool := (.node gPool3p72_pool72_part_0463
    gPool3p72_pool72_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0466 : BasePool := (.node gPool3p72_pool72_part_0462
    gPool3p72_pool72_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0467 : BasePool := (.leaf ⟨((1343, -6970, -2074), (5770,
    2305, -4010), (4426, -890, 5857)),
    1, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0468 : BasePool := (.leaf ⟨((6545, 3230, 1190), (-1826,
    5425, -4682), (-2918, 3850, 5599)), 1, 3,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0469 : BasePool := (.node gPool3p72_pool72_part_0467
    gPool3p72_pool72_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0470 : BasePool := (.leaf ⟨((-6607, -3190, -926), (-1370,
    4495, -5710), (3026, -4930, -4607)),
    2, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0471 : BasePool := (.leaf ⟨((-4321, 5930, 922), (-2378,
    -2735, 6446), (5510, 3470, 3505)), 2, 2,
    11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0472 : BasePool := (.node gPool3p72_pool72_part_0470
    gPool3p72_pool72_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0473 : BasePool := (.node gPool3p72_pool72_part_0469
    gPool3p72_pool72_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0474 : BasePool := (.node gPool3p72_pool72_part_0466
    gPool3p72_pool72_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0475 : BasePool := (.node gPool3p72_pool72_part_0459
    gPool3p72_pool72_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0476 : BasePool := (.leaf ⟨((-1919, 7030, -1258), (1258,
    1615, 7106),
    (7030, 1630, -1615)), 2, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0477 : BasePool := (.leaf ⟨((-2735, 6334, -2662), (-3730,
    -3775, -5150),
    (-5770, -562, 4591)), 2, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0478 : BasePool := (.node gPool3p72_pool72_part_0476
    gPool3p72_pool72_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0479 : BasePool := (.leaf ⟨((847, -6754, -2890), (-7154,
    -97, -1870),
    (1670, 3010, -6545)), 4, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0480 : BasePool := (.leaf ⟨((-2161, -2270, -6698),
    (-1198,
    -6785, 2686),
    (-6970, 1870, 1615)), 4, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0481 : BasePool := (.node gPool3p72_pool72_part_0479
    gPool3p72_pool72_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0482 : BasePool := (.node gPool3p72_pool72_part_0478
    gPool3p72_pool72_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0483 : BasePool := (.leaf ⟨((3151, -6670, 518), (4318,
    2465,
    5474), (-5110, -2030, 4945)), 4, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0484 : BasePool := (.leaf ⟨((6655, -442, 3194), (-2890,
    2431, 6358),
    (-1430, -6970, 2015)), 4, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0485 : BasePool := (.node gPool3p72_pool72_part_0483
    gPool3p72_pool72_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0486 : BasePool := (.leaf ⟨((5185, 5066, -1462), (-4570,
    3295,
    -4790), (-2630, 4262, 5441)), 4, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0487 : BasePool := (.leaf ⟨((2465, -986, -6902), (6070,
    3905, 1610),
    (3430, -6202, 2111)), 4, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0488 : BasePool := (.node gPool3p72_pool72_part_0486
    gPool3p72_pool72_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0489 : BasePool := (.node gPool3p72_pool72_part_0485
    gPool3p72_pool72_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0490 : BasePool := (.node gPool3p72_pool72_part_0482
    gPool3p72_pool72_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0491 : BasePool := (.leaf ⟨((1055, -6890, 2470),
    (6890, 1777, 2014), (-2470, 2014, 6673)), 4, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0492 : BasePool := (.leaf ⟨((-2465, -4318, 5474), (6670,
    -3151, 518), (2030, 5110, 4945)), 4, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0493 : BasePool := (.node gPool3p72_pool72_part_0491
    gPool3p72_pool72_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0494 : BasePool := (.leaf ⟨((-5185, -5182, 974), (-4930,
    5249, 1682), (-1870, 530, -7135)), 1, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0495 : BasePool := (.leaf ⟨((-1247, 3190, 6554), (5770,
    4495,
    -1090), (-4454, 4930, -3247)), 2, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0496 : BasePool := (.node gPool3p72_pool72_part_0494
    gPool3p72_pool72_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0497 : BasePool := (.node gPool3p72_pool72_part_0493
    gPool3p72_pool72_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0498 : BasePool := (.leaf ⟨((5713, -4130, 2234),
    (-2030, -5345, -4690), (4234, 3010, -5263)), 2, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0499 : BasePool := (.leaf ⟨((1265, -6070, 4030),
    (7286, 1055, -698), (-2, 4090, 6161)), 2, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0500 : BasePool := (.node gPool3p72_pool72_part_0498
    gPool3p72_pool72_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0501 : BasePool := (.leaf ⟨((-4321, 4930, -3422),
    (5522, 1615, -4646), (-2350, -5270, -4625)), 4, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0502 : BasePool := (.leaf ⟨((2465, -986, -6902),
    (3430, 6545, 290), (6070, -3298, 2639)), 4, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0503 : BasePool := (.node gPool3p72_pool72_part_0501
    gPool3p72_pool72_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0504 : BasePool := (.node gPool3p72_pool72_part_0500
    gPool3p72_pool72_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0505 : BasePool := (.node gPool3p72_pool72_part_0497
    gPool3p72_pool72_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0506 : BasePool := (.node gPool3p72_pool72_part_0490
    gPool3p72_pool72_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0507 : BasePool := (.node gPool3p72_pool72_part_0475
    gPool3p72_pool72_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0508 : BasePool := (.node gPool3p72_pool72_part_0444
    gPool3p72_pool72_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0509 : BasePool := (.node gPool3p72_pool72_part_0381
    gPool3p72_pool72_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p72_pool72_part_0510 : BasePool := (.node gPool3p72_pool72_part_0254
    gPool3p72_pool72_part_0509)

/-- Generated certificate root. -/
noncomputable def pool72 : BasePool := gPool3p72_pool72_part_0510

theorem pool72_ok : poolValid 17 29 dirs17 dirs29 pool72 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
