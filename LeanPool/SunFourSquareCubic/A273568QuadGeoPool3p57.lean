/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p57 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool57` for the quad geo pool3p57 case. -/
noncomputable abbrev gPool3p57_pool57_part_0000 : BasePool := (.leaf ⟨((-5425, -4270, 2650), (4894,
    -5375, 1358), (1142, 2750, 6769)), 2, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0001 : BasePool := (.leaf ⟨((1615, 6970, -1870), (2234,
    -2305,
    -6662), (-6862, 890, -2609)), 2, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0002 : BasePool := (.node gPool3p57_pool57_part_0000
    gPool3p57_pool57_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0003 : BasePool := (.leaf ⟨((4031, 5510, 2842), (-5642,
    1855,
    4406), (2570, -4570, 5215)), 2, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0004 : BasePool := (.leaf ⟨((3073, 3430, 5786), (6250,
    895,
    -3850),
    (-2486, 6490, -2527)), 2, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0005 : BasePool := (.node gPool3p57_pool57_part_0003
    gPool3p57_pool57_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0006 : BasePool := (.node gPool3p57_pool57_part_0002
    gPool3p57_pool57_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0007 : BasePool := (.leaf ⟨((6433, -1694, 3230), (-1294,
    -7183, -1190), (3410, 470, -6545)), 2, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0008 : BasePool := (.leaf ⟨((-3425, -3950, -5230),
    (-5102,
    5311, -670), (4114, 3298, -5185)), 2, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0009 : BasePool := (.node gPool3p57_pool57_part_0007
    gPool3p57_pool57_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0010 : BasePool := (.leaf ⟨((-7201, -1282, 1090), (50,
    4625, 5770), (-1682, 5626, -4495)), 2, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0011 : BasePool := (.leaf ⟨((-4655, -4610, -3430),
    (-4418,
    49,
    5930), (-3674, 5782, -2785)), 2, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0012 : BasePool := (.node gPool3p57_pool57_part_0010
    gPool3p57_pool57_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0013 : BasePool := (.node gPool3p57_pool57_part_0009
    gPool3p57_pool57_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0014 : BasePool := (.node gPool3p57_pool57_part_0006
    gPool3p57_pool57_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0015 : BasePool := (.leaf ⟨((-5951, 418,
    4370), (-4370, -1265, -5830), (418, -7274, 1265)), 2, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0016 : BasePool := (.leaf ⟨((-6385, 2942,
    -2294), (-670, 3569, 6442), (3670, 5770, -2815)), 2, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0017 : BasePool := (.node gPool3p57_pool57_part_0015
    gPool3p57_pool57_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0018 : BasePool := (.leaf ⟨((6785, 2858,
    694), (1430, -1681, -7058), (-2570, 6610, -2095)), 2, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0019 : BasePool := (.leaf ⟨((5215, -5198, 686),
    (-5230, -5089, 1198), (-370, -1330, -7265)), 2, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0020 : BasePool := (.node gPool3p57_pool57_part_0018
    gPool3p57_pool57_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0021 : BasePool := (.node gPool3p57_pool57_part_0017
    gPool3p57_pool57_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0022 : BasePool := (.leaf ⟨((7055,
    -1666, 1462), (2030, 6815, -2030), (-890, 2338, 6959)), 2, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0023 : BasePool := (.leaf ⟨((7295, 230,
    -1190), (-1190, 2737, -6766), (230, 6866, 2737)), 2, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0024 : BasePool := (.node gPool3p57_pool57_part_0022
    gPool3p57_pool57_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0025 : BasePool := (.leaf ⟨((-2975,
    -2822, -6154), (-2650, 6671, -1778), (6230, 1490, -3695)), 2, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0026 : BasePool := (.leaf ⟨((145, 6250,
    3950), (3190, -3617, 5606), (6670, 1594, -2767)), 2, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0027 : BasePool := (.node gPool3p57_pool57_part_0025
    gPool3p57_pool57_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0028 : BasePool := (.node gPool3p57_pool57_part_0024
    gPool3p57_pool57_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0029 : BasePool := (.node gPool3p57_pool57_part_0021
    gPool3p57_pool57_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0030 : BasePool := (.node gPool3p57_pool57_part_0014
    gPool3p57_pool57_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0031 : BasePool := (.leaf ⟨((-4495, 4334, -3962), (2030,
    -3535, -6170), (-5510, -4838, 959)), 2, 6, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0032 : BasePool := (.leaf ⟨((-4255, -4510, 4030), (5630,
    -1153, 4654), (-2210, 5746, 4097)), 2, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0033 : BasePool := (.node gPool3p57_pool57_part_0031
    gPool3p57_pool57_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0034 : BasePool := (.leaf ⟨((-6545, -3230, 1190), (3410,
    -6433, 1294), (470, 1694, 7183)), 2, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0035 : BasePool := (.leaf ⟨((5663, 2134, 4250), (-3434,
    -2737, 5950), (3290, -6530, -1105)), 3, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0036 : BasePool := (.node gPool3p57_pool57_part_0034
    gPool3p57_pool57_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0037 : BasePool := (.node gPool3p57_pool57_part_0033
    gPool3p57_pool57_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0038 : BasePool := (.leaf ⟨((-5777, -4486, 1090), (-4586,
    5777, -530), (-530, -1090, -7295)), 3, 1,
    5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0039 : BasePool := (.leaf ⟨((-5999, -682, 4270), (4010,
    1855, 5930), (-1618, 7126, -1135)), 3, 1, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0040 : BasePool := (.node gPool3p57_pool57_part_0038
    gPool3p57_pool57_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0041 : BasePool := (.leaf ⟨((209, 6970, 2462), (5962,
    -1615,
    4066), (4370, 1870, -5665)), 3, 2, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0042 : BasePool := (.leaf ⟨((-4607, -4930, -3026), (5710,
    -4495, -1370), (-926, -3190, 6607)), 3, 2, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0043 : BasePool := (.node gPool3p57_pool57_part_0041
    gPool3p57_pool57_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0044 : BasePool := (.node gPool3p57_pool57_part_0040
    gPool3p57_pool57_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0045 : BasePool := (.node gPool3p57_pool57_part_0037
    gPool3p57_pool57_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0046 : BasePool := (.leaf ⟨((-2177, -2290, -6686), (3230,
    -6545, 1190), (-6286,
    -2570, 2927)), 3, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0047 : BasePool := (.leaf ⟨((1615, -1870, 6970), (-4066,
    5665, 2462), (-5962, -4370,
    209)), 3, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0048 : BasePool := (.node gPool3p57_pool57_part_0046
    gPool3p57_pool57_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0049 : BasePool := (.leaf ⟨((-6833, 350, 2806), (-1310,
    -6895, -2330), (2506, -2650,
    6433)), 3, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0050 : BasePool := (.leaf ⟨((3569, 5770, 2942), (6442,
    -2815, -2294), (-670, 3670, -6385)),
    3, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0051 : BasePool := (.node gPool3p57_pool57_part_0049
    gPool3p57_pool57_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0052 : BasePool := (.node gPool3p57_pool57_part_0048
    gPool3p57_pool57_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0053 : BasePool := (.leaf ⟨((7313, 370, 1034), (1090,
    -3295,
    -6530), (134, 6610,
    -3313)), 3, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0054 : BasePool := (.leaf ⟨((4415, 1870, 5630), (4846,
    -5185, -2078), (3422, 4930,
    -4321)), 3, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0055 : BasePool := (.node gPool3p57_pool57_part_0053
    gPool3p57_pool57_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0056 : BasePool := (.leaf ⟨((-4607, -1870, -5474),
    (-4990,
    -2255, 4970), (-2926,
    6790, 143)), 3, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0057 : BasePool := (.leaf ⟨((-7201, 1090, -1282), (-1682,
    -4495, 5626), (50, 5770,
    4625)), 3, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0058 : BasePool := (.node gPool3p57_pool57_part_0056
    gPool3p57_pool57_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0059 : BasePool := (.node gPool3p57_pool57_part_0055
    gPool3p57_pool57_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0060 : BasePool := (.node gPool3p57_pool57_part_0052
    gPool3p57_pool57_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0061 : BasePool := (.node gPool3p57_pool57_part_0045
    gPool3p57_pool57_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0062 : BasePool := (.node gPool3p57_pool57_part_0030
    gPool3p57_pool57_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0063 : BasePool := (.leaf ⟨((-5951, 4370, 418),
    (418, 1265, -7274), (-4370, -5830, -1265)), 3, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0064 : BasePool := (.leaf ⟨((-4655, -3430, -4610),
    (-3674, -2785, 5782), (-4418, 5930, 49)), 3, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0065 : BasePool := (.node gPool3p57_pool57_part_0063
    gPool3p57_pool57_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0066 : BasePool := (.leaf ⟨((4769, -2042, 5270),
    (5510, 145, -4930), (1258, 7106, 1615)), 3, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0067 : BasePool := (.leaf ⟨((-1073, 314, -7310), (-986,
    -7327, -170), (-7250, 950, 1105)), 3, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0068 : BasePool := (.node gPool3p57_pool57_part_0066
    gPool3p57_pool57_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0069 : BasePool := (.node gPool3p57_pool57_part_0065
    gPool3p57_pool57_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0070 : BasePool := (.leaf ⟨((1615, -1870, 6970),
    (6862, 2609, -890), (-2234, 6662, 2305)), 3, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0071 : BasePool := (.leaf ⟨((3841, 3662, -5150), (1010,
    -6305, -3730), (-6238, 1234, -3775)), 3, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0072 : BasePool := (.node gPool3p57_pool57_part_0070
    gPool3p57_pool57_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0073 : BasePool := (.leaf ⟨((-5425, 2650, -4270),
    (1142, 6769, 2750), (4894, 1358, -5375)), 3, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0074 : BasePool := (.leaf ⟨((3073, 5786, 3430), (2486,
    2527, -6490), (-6250, 3850, -895)), 3, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0075 : BasePool := (.node gPool3p57_pool57_part_0073
    gPool3p57_pool57_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0076 : BasePool := (.node gPool3p57_pool57_part_0072
    gPool3p57_pool57_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0077 : BasePool := (.node gPool3p57_pool57_part_0069
    gPool3p57_pool57_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0078 : BasePool := (.leaf ⟨((7295,
    -1190, 230), (-230, -2737, -6866), (1190, 6766, -2737)), 3, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0079 : BasePool := (.leaf ⟨((-1855, -6110,
    -3730), (7150, -1393, -1274), (350, -3926, 6257)), 3, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0080 : BasePool := (.node gPool3p57_pool57_part_0078
    gPool3p57_pool57_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0081 : BasePool := (.leaf ⟨((-4495,
    -3962, 4334), (-5510, 959, -4838), (2030, -6170, -3535)), 3, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0082 : BasePool := (.leaf ⟨((-4255, 4030,
    -4510), (-2210, 4097, 5746), (5630, 4654, -1153)), 3, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0083 : BasePool := (.node gPool3p57_pool57_part_0081
    gPool3p57_pool57_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0084 : BasePool := (.node gPool3p57_pool57_part_0080
    gPool3p57_pool57_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0085 : BasePool := (.leaf ⟨((-5105, -5350, -50), (-4250,
    4097, -4454), (3250, -3046, -5903)), 3, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0086 : BasePool := (.leaf ⟨((-6545, 1190, -3230), (470,
    7183, 1694), (3410, 1294, -6433)), 3, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0087 : BasePool := (.node gPool3p57_pool57_part_0085
    gPool3p57_pool57_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0088 : BasePool := (.leaf ⟨((-2095, -170, -7090), (5930,
    -4097, -1654), (-3890, -6154, 1297)), 3, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0089 : BasePool := (.leaf ⟨((3905, 790, 6230), (1610,
    -7217,
    -94), (6070, 1406, -3983)), 3, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0090 : BasePool := (.node gPool3p57_pool57_part_0088
    gPool3p57_pool57_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0091 : BasePool := (.node gPool3p57_pool57_part_0087
    gPool3p57_pool57_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0092 : BasePool := (.node gPool3p57_pool57_part_0084
    gPool3p57_pool57_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0093 : BasePool := (.node gPool3p57_pool57_part_0077
    gPool3p57_pool57_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0094 : BasePool := (.leaf ⟨((1825, 2066, 6862), (-6770,
    -1825, 2350), (2350, -6862, 1441)), 3, 6,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0095 : BasePool := (.leaf ⟨((5215, 686, -5198), (-370,
    -7265, -1330), (-5230, 1198, -5089)), 3, 6, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0096 : BasePool := (.node gPool3p57_pool57_part_0094
    gPool3p57_pool57_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0097 : BasePool := (.leaf ⟨((4031, -1742, 5950), (-2030,
    6335, 3230), (-5858, -3394, 2975)), 4, 1,
    1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0098 : BasePool := (.leaf ⟨((6959, 1462, -2030), (-890,
    7055, 2030), (2338, -1666, 6815)), 4, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0099 : BasePool := (.node gPool3p57_pool57_part_0097
    gPool3p57_pool57_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0100 : BasePool := (.node gPool3p57_pool57_part_0096
    gPool3p57_pool57_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0101 : BasePool := (.leaf ⟨((7105, 1190, 1670), (-1798,
    6511, 3010), (-986, -3298, 6545)), 4, 1, 2,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0102 : BasePool := (.leaf ⟨((-1265, -6070, -4030),
    (-2042,
    -3631, 6110), (-6994, 2158, -1055)), 4, 1, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0103 : BasePool := (.node gPool3p57_pool57_part_0101
    gPool3p57_pool57_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0104 : BasePool := (.leaf ⟨((7217, 706, 1450), (994,
    -7183,
    -1450), (1270, 1610, -7105)), 4, 1, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0105 : BasePool := (.leaf ⟨((6959, -2030, 1462), (2338,
    6815, -1666), (-890, 2030, 7055)), 4, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0106 : BasePool := (.node gPool3p57_pool57_part_0104
    gPool3p57_pool57_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0107 : BasePool := (.node gPool3p57_pool57_part_0103
    gPool3p57_pool57_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0108 : BasePool := (.node gPool3p57_pool57_part_0100
    gPool3p57_pool57_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0109 : BasePool := (.leaf ⟨((7105, 1670, 1190), (-986,
    6545,
    -3298), (-1798, 3010, 6511)),
    4, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0110 : BasePool := (.leaf ⟨((7217, 1450, 706), (1270,
    -7105,
    1610), (994, -1450, -7183)), 4, 2, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0111 : BasePool := (.node gPool3p57_pool57_part_0109
    gPool3p57_pool57_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0112 : BasePool := (.leaf ⟨((-6785, 1430, 2570), (-134,
    6305, -3862), (-2938, -3590, -5759)), 4, 2,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0113 : BasePool := (.leaf ⟨((7313, 1090, -134), (370,
    -3295,
    -6610), (-1034, 6530, -3313)), 4, 3, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0114 : BasePool := (.node gPool3p57_pool57_part_0112
    gPool3p57_pool57_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0115 : BasePool := (.node gPool3p57_pool57_part_0111
    gPool3p57_pool57_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0116 : BasePool := (.leaf ⟨((-4927, -2690, -4814),
    (-3470,
    -3505, 5510), (-4286, 5930,
    1073)), 4, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0117 : BasePool := (.leaf ⟨((-5599, -4310, 2182), (-982,
    -2255, -6974), (4730, -5570,
    1135)), 4, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0118 : BasePool := (.node gPool3p57_pool57_part_0116
    gPool3p57_pool57_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0119 : BasePool := (.leaf ⟨((3841, 5150, 3662), (-6238,
    3775, 1234), (-1010,
    -3730, 6305)), 4, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0120 : BasePool := (.leaf ⟨((1135, 4730, 5570), (-7306,
    625,
    958), (142, -5650,
    4769)), 4, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0121 : BasePool := (.node gPool3p57_pool57_part_0119
    gPool3p57_pool57_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0122 : BasePool := (.node gPool3p57_pool57_part_0118
    gPool3p57_pool57_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0123 : BasePool := (.node gPool3p57_pool57_part_0115
    gPool3p57_pool57_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0124 : BasePool := (.node gPool3p57_pool57_part_0108
    gPool3p57_pool57_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0125 : BasePool := (.node gPool3p57_pool57_part_0093
    gPool3p57_pool57_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0126 : BasePool := (.node gPool3p57_pool57_part_0062
    gPool3p57_pool57_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0127 : BasePool := (.leaf ⟨((-3631, -6110,
    -2042), (2158, 1055, -6994), (6070, -4030, 1265)), 4, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0128 : BasePool := (.leaf ⟨((-6001, -4250,
    -782), (-1882, 3775, -6074), (3890, -4730, -4145)), 4, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0129 : BasePool := (.node gPool3p57_pool57_part_0127
    gPool3p57_pool57_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0130 : BasePool := (.leaf ⟨((-3905,
    4370, -4510), (-2354, 3905, 5822), (5822, 4510, -671)), 4, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0131 : BasePool := (.leaf ⟨((7313, -134,
    1090), (1034, 3313, -6530), (-370, 6610, 3295)), 4, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0132 : BasePool := (.node gPool3p57_pool57_part_0130
    gPool3p57_pool57_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0133 : BasePool := (.node gPool3p57_pool57_part_0129
    gPool3p57_pool57_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0134 : BasePool := (.leaf ⟨((1265,
    4030, 6070), (2, -6161, 4090), (7286, -698, -1055)), 4, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0135 : BasePool := (.leaf ⟨((7295, 1090, -530),
    (-898, 2689, -6830), (-814, 6802, 2785)), 4, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0136 : BasePool := (.node gPool3p57_pool57_part_0134
    gPool3p57_pool57_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0137 : BasePool := (.leaf ⟨((-4927, -4814,
    -2690), (4286, -1073, -5930), (3470, -5510, 3505)), 4, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0138 : BasePool := (.leaf ⟨((-6001, -782,
    -4250), (-3890, 4145, 4730), (1882, 6074, -3775)), 4, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0139 : BasePool := (.node gPool3p57_pool57_part_0137
    gPool3p57_pool57_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0140 : BasePool := (.node gPool3p57_pool57_part_0136
    gPool3p57_pool57_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0141 : BasePool := (.node gPool3p57_pool57_part_0133
    gPool3p57_pool57_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0142 : BasePool := (.leaf ⟨((-3905, -4510, 4370), (-5822,
    671, -4510), (2354, -5822, -3905)), 4, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0143 : BasePool := (.leaf ⟨((-3631, -2042, -6110),
    (-6070,
    -1265, 4030), (-2158, 6994, -1055)), 4, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0144 : BasePool := (.node gPool3p57_pool57_part_0142
    gPool3p57_pool57_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0145 : BasePool := (.leaf ⟨((-2255, -6790, -1870), (4970,
    -143, -5474), (4990, -2926, 4607)), 4, 5, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0146 : BasePool := (.leaf ⟨((5185, -4318, 3026), (5230,
    4751, -2182), (-670, 3670, 6385)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0147 : BasePool := (.node gPool3p57_pool57_part_0145
    gPool3p57_pool57_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0148 : BasePool := (.node gPool3p57_pool57_part_0144
    gPool3p57_pool57_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0149 : BasePool := (.leaf ⟨((7265, -1286, 502), (1370,
    6385,
    -3470), (170, 3502, 6511)), 4, 5, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0150 : BasePool := (.leaf ⟨((-335, 2402, 6986), (3970,
    -5839, 2198), (6230, 3850, -1025)), 4, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0151 : BasePool := (.node gPool3p57_pool57_part_0149
    gPool3p57_pool57_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0152 : BasePool := (.leaf ⟨((-7265, -958, -994), (-370,
    6481, -3542), (1330, -3430, -6415)), 4, 5, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0153 : BasePool := (.leaf ⟨((6335, 3802, -314), (-1670,
    3311, 6398), (3430, -5410, 3695)), 4, 5, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0154 : BasePool := (.node gPool3p57_pool57_part_0152
    gPool3p57_pool57_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0155 : BasePool := (.node gPool3p57_pool57_part_0151
    gPool3p57_pool57_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0156 : BasePool := (.node gPool3p57_pool57_part_0148
    gPool3p57_pool57_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0157 : BasePool := (.node gPool3p57_pool57_part_0141
    gPool3p57_pool57_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0158 : BasePool := (.leaf ⟨((65, -6158, -4094), (6530,
    1969,
    -2858), (3470,
    -3590, 5455)), 4, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0159 : BasePool := (.leaf ⟨((6785, 694, -2858), (-2570,
    -2095, -6610), (-1430,
    7058, -1681)), 4, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0160 : BasePool := (.node gPool3p57_pool57_part_0158
    gPool3p57_pool57_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0161 : BasePool := (.leaf ⟨((-335, 6986, 2402), (6230,
    -1025, 3850), (3970,
    2198, -5839)), 4, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0162 : BasePool := (.leaf ⟨((-3535, 2806, -5858), (6170,
    3535, -2030), (2030, -5858,
    -4031)), 4, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0163 : BasePool := (.node gPool3p57_pool57_part_0161
    gPool3p57_pool57_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0164 : BasePool := (.node gPool3p57_pool57_part_0160
    gPool3p57_pool57_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0165 : BasePool := (.leaf ⟨((65, -4094, -6158), (3470,
    5455,
    -3590),
    (6530, -2858, 1969)), 4, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0166 : BasePool := (.leaf ⟨((6785, -2858, 694), (-1430,
    -1681, 7058),
    (-2570, -6610, -2095)), 4, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0167 : BasePool := (.node gPool3p57_pool57_part_0165
    gPool3p57_pool57_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0168 : BasePool := (.leaf ⟨((-7265, -994, -958), (1330,
    -6415,
    -3430), (-370, -3542, 6481)), 4, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0169 : BasePool := (.leaf ⟨((6335, -314, 3802), (3430,
    3695,
    -5410),
    (-1670, 6398, 3311)), 4, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0170 : BasePool := (.node gPool3p57_pool57_part_0168
    gPool3p57_pool57_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0171 : BasePool := (.node gPool3p57_pool57_part_0167
    gPool3p57_pool57_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0172 : BasePool := (.node gPool3p57_pool57_part_0164
    gPool3p57_pool57_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0173 : BasePool := (.leaf ⟨((1827, 3480, 6264),
    (-6264, 3915, -348), (-3480, -5220, 3915)), 0, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0174 : BasePool := (.leaf ⟨((6525, -2400, 2520), (0,
    5355, 5100), (-3480, -4500, 4725)), 0, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0175 : BasePool := (.node gPool3p57_pool57_part_0173
    gPool3p57_pool57_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0176 : BasePool := (.leaf ⟨((-4145, -6050, 950),
    (-1450, -145, -7250), (5950, -4250, -1105)), 2, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0177 : BasePool := (.leaf ⟨((4655, 1330, -5590),
    (-3430, 6415, -1330), (4610, 3430, 4655)), 3, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0178 : BasePool := (.node gPool3p57_pool57_part_0176
    gPool3p57_pool57_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0179 : BasePool := (.node gPool3p57_pool57_part_0175
    gPool3p57_pool57_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0180 : BasePool := (.leaf ⟨((6669,
    -2508, 1980), (-2508, -1269, 6840), (-1980, -6840, -1995)), 0, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0181 : BasePool := (.leaf ⟨((-4587,
    684, -5760), (5580, -1485, -4620), (-1584, -7212, 405)), 0, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0182 : BasePool := (.node gPool3p57_pool57_part_0180
    gPool3p57_pool57_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0183 : BasePool := (.leaf ⟨((-4587, -5760, 684), (-1584,
    405, -7212), (5580, -4620, -1485)), 0, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0184 : BasePool := (.leaf ⟨((-3339, -5748, 3240), (-6348,
    3789, 180), (-1800, -2700, -6645)), 0, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0185 : BasePool := (.node gPool3p57_pool57_part_0183
    gPool3p57_pool57_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0186 : BasePool := (.node gPool3p57_pool57_part_0182
    gPool3p57_pool57_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0187 : BasePool := (.node gPool3p57_pool57_part_0179
    gPool3p57_pool57_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0188 : BasePool := (.node gPool3p57_pool57_part_0172
    gPool3p57_pool57_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0189 : BasePool := (.node gPool3p57_pool57_part_0157
    gPool3p57_pool57_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0190 : BasePool := (.leaf ⟨((5345, 3010, 4130), (-1190,
    6545, -3230), (-4970, 1670,
    5215)), 3, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0191 : BasePool := (.leaf ⟨((4495, -5770, 1090), (2030,
    2815, 6530), (-5510, -3670, 3295)),
    3, 0, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0192 : BasePool := (.node gPool3p57_pool57_part_0190
    gPool3p57_pool57_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0193 : BasePool := (.leaf ⟨((-477, -936, 7320), (-2520,
    6915, 720), (-6936, -2448, -765)),
    0, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0194 : BasePool := (.leaf ⟨((-1899, 4080, -5868), (2400,
    -5355, -4500), (-6732, -3060, 51)), 0, 3,
    2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0195 : BasePool := (.node gPool3p57_pool57_part_0193
    gPool3p57_pool57_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0196 : BasePool := (.node gPool3p57_pool57_part_0192
    gPool3p57_pool57_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0197 : BasePool := (.leaf ⟨((-4437, -4080, -4284),
    (-2784,
    -3285, 6012), (-5220, 5220,
    435)), 0, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0198 : BasePool := (.leaf ⟨((-4725, 5688, -84), (2520,
    1995,
    -6660), (-5100, -4284,
    -3213)), 0, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0199 : BasePool := (.node gPool3p57_pool57_part_0197
    gPool3p57_pool57_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0200 : BasePool := (.leaf ⟨((3247, -4454, 4930), (-6554,
    -1247, 3190), (-1090,
    -5770, -4495)), 1, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0201 : BasePool := (.leaf ⟨((4753, -4250, -3746), (5110,
    1105, 5230), (-2446, -5950,
    3647)), 1, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0202 : BasePool := (.node gPool3p57_pool57_part_0200
    gPool3p57_pool57_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0203 : BasePool := (.node gPool3p57_pool57_part_0199
    gPool3p57_pool57_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0204 : BasePool := (.node gPool3p57_pool57_part_0196
    gPool3p57_pool57_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0205 : BasePool := (.leaf ⟨((607, -7370, -26), (-1450,
    -145,
    7250),
    (-7226, -590, -1457)), 1, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0206 : BasePool := (.leaf ⟨((5839, 3850, -2402), (2198,
    1025, 6986), (3970,
    -6230, -335)), 1, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0207 : BasePool := (.node gPool3p57_pool57_part_0205
    gPool3p57_pool57_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0208 : BasePool := (.leaf ⟨((-3487, 6050, -2434), (-3890,
    -4145, -4730),
    (-5234, -950, 5137)), 1, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0209 : BasePool := (.leaf ⟨((-5249, -4730, 2182), (-4118,
    5665, 2374),
    (-3190, 470, -6655)), 1, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0210 : BasePool := (.node gPool3p57_pool57_part_0208
    gPool3p57_pool57_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0211 : BasePool := (.node gPool3p57_pool57_part_0207
    gPool3p57_pool57_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0212 : BasePool := (.leaf ⟨((5839, -2402, 3850), (3970,
    -335, -6230), (2198, 6986, 1025)), 1, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0213 : BasePool := (.leaf ⟨((-5249, 2182, -4730), (-3190,
    -6655,
    470), (-4118, 2374, 5665)), 1, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0214 : BasePool := (.node gPool3p57_pool57_part_0212
    gPool3p57_pool57_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0215 : BasePool := (.leaf ⟨((-4495, -5710, 1370), (4930,
    -4607, -3026), (3190, -926, 6607)), 1, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0216 : BasePool := (.leaf ⟨((2305, -890, 6970), (-4010,
    5857,
    2074), (-5770, -4426, 1343)), 1, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0217 : BasePool := (.node gPool3p57_pool57_part_0215
    gPool3p57_pool57_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0218 : BasePool := (.node gPool3p57_pool57_part_0214
    gPool3p57_pool57_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0219 : BasePool := (.node gPool3p57_pool57_part_0211
    gPool3p57_pool57_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0220 : BasePool := (.node gPool3p57_pool57_part_0204
    gPool3p57_pool57_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0221 : BasePool := (.leaf ⟨((6305,
    2210, 3170), (-1010, -4913, 5434), (3730, -5066, -3887)), 1, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0222 : BasePool := (.leaf ⟨((-5615, 4786,
    502), (-4030, -4255, -4510), (-2630, -3698, 5839)), 1, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0223 : BasePool := (.node gPool3p57_pool57_part_0221
    gPool3p57_pool57_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0224 : BasePool := (.leaf ⟨((1825, 6826,
    2182), (-5770, 2735, -3730), (-4250, -782, 6001)), 1, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0225 : BasePool := (.leaf ⟨((-4369, -5542,
    -2210), (2410, -4145, 5630), (-5458, 2606, 4255)), 2, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0226 : BasePool := (.node gPool3p57_pool57_part_0224
    gPool3p57_pool57_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0227 : BasePool := (.node gPool3p57_pool57_part_0223
    gPool3p57_pool57_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0228 : BasePool := (.leaf ⟨((4495, 5710, 1370), (-1682,
    -401, 7190), (5626, -4682, 1055)), 2, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0229 : BasePool := (.leaf ⟨((4031, -5950, -1742), (5858,
    2975, 3394), (-2030, -3230, 6335)), 2, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0230 : BasePool := (.node gPool3p57_pool57_part_0228
    gPool3p57_pool57_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0231 : BasePool := (.leaf ⟨((-6337, -1150, 3634), (-1150,
    -6145, -3950), (3634, -3950, 5087)), 2, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0232 : BasePool := (.leaf ⟨((-3361, -1930, 6298), (698,
    -7135, -1814), (6550, -230, 3425)), 2, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0233 : BasePool := (.node gPool3p57_pool57_part_0231
    gPool3p57_pool57_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0234 : BasePool := (.node gPool3p57_pool57_part_0230
    gPool3p57_pool57_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0235 : BasePool := (.node gPool3p57_pool57_part_0227
    gPool3p57_pool57_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0236 : BasePool := (.leaf ⟨((-6593, 1630, -2926), (1330,
    -4655, -5590), (-3074, -5510,
    3857)), 2, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0237 : BasePool := (.leaf ⟨((4223, 1010, 5986), (5570,
    2255,
    -4310), (-2414, 6970, 527)),
    2, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0238 : BasePool := (.node gPool3p57_pool57_part_0236
    gPool3p57_pool57_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0239 : BasePool := (.leaf ⟨((-3295, 6530, 1090), (-6610,
    -3313, -134), (370, -1034,
    7313)), 2, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0240 : BasePool := (.leaf ⟨((6815, -406, 2842), (70,
    -7295,
    -1210), (2870, 1142, -6719)),
    2, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0241 : BasePool := (.node gPool3p57_pool57_part_0239
    gPool3p57_pool57_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0242 : BasePool := (.node gPool3p57_pool57_part_0238
    gPool3p57_pool57_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0243 : BasePool := (.leaf ⟨((-6337, 3634, -1150), (3634,
    5087, -3950), (-1150,
    -3950, -6145)), 3, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0244 : BasePool := (.leaf ⟨((-4369, -2210, -5542), (5458,
    -4255, -2606), (-2410,
    -5630, 4145)), 3, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0245 : BasePool := (.node gPool3p57_pool57_part_0243
    gPool3p57_pool57_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0246 : BasePool := (.leaf ⟨((4495, 1370, 5710), (-5626,
    -1055, 4682), (1682,
    -7190, 401)), 3, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0247 : BasePool := (.leaf ⟨((-6593, -2926, 1630), (3074,
    -3857, 5510), (-1330, 5590,
    4655)), 3, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0248 : BasePool := (.node gPool3p57_pool57_part_0246
    gPool3p57_pool57_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0249 : BasePool := (.node gPool3p57_pool57_part_0245
    gPool3p57_pool57_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0250 : BasePool := (.node gPool3p57_pool57_part_0242
    gPool3p57_pool57_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0251 : BasePool := (.node gPool3p57_pool57_part_0235
    gPool3p57_pool57_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0252 : BasePool := (.node gPool3p57_pool57_part_0220
    gPool3p57_pool57_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0253 : BasePool := (.node gPool3p57_pool57_part_0189
    gPool3p57_pool57_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0254 : BasePool := (.node gPool3p57_pool57_part_0126
    gPool3p57_pool57_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0255 : BasePool := (.leaf ⟨((145,
    -7390, -230), (7250, 97, 1454), (-1450, -254, 7247)), 3, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0256 : BasePool := (.leaf ⟨((2465, -170,
    -6970), (986, 7327, 170), (6902, -986, 2465)), 3, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0257 : BasePool := (.node gPool3p57_pool57_part_0255
    gPool3p57_pool57_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0258 : BasePool := (.leaf ⟨((6645, 1800,
    2700), (-1080, 7029, -2028), (-3060, 1428, 6579)), 0, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0259 : BasePool := (.leaf ⟨((-765, -408, -7344),
    (7320, -765, -720), (-720, -7344, 483)), 0, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0260 : BasePool := (.node gPool3p57_pool57_part_0258
    gPool3p57_pool57_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0261 : BasePool := (.node gPool3p57_pool57_part_0257
    gPool3p57_pool57_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0262 : BasePool := (.leaf ⟨((-7245, -1380,
    -540), (-1380, 5301, 4968), (-540, 4968, -5451)), 0, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0263 : BasePool := (.leaf ⟨((-4275, -5004, 3372),
    (4500, -5397, -2304), (4020, 720, 6165)), 0, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0264 : BasePool := (.node gPool3p57_pool57_part_0262
    gPool3p57_pool57_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0265 : BasePool := (.leaf ⟨((4495, -5390, 2330),
    (-2030, 1327, 6986), (-5510, -4886, -673)), 2, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0266 : BasePool := (.leaf ⟨((-2095, 6830, -1910),
    (-5230, -2833, -4394), (-4790, 106, 5633)), 2, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0267 : BasePool := (.node gPool3p57_pool57_part_0265
    gPool3p57_pool57_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0268 : BasePool := (.node gPool3p57_pool57_part_0264
    gPool3p57_pool57_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0269 : BasePool := (.node gPool3p57_pool57_part_0261
    gPool3p57_pool57_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0270 : BasePool := (.leaf ⟨((-1265, -2438, 6866), (5830,
    3841, 2438), (-4370, 5830, 1265)), 2, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0271 : BasePool := (.leaf ⟨((-1265, 6866, -2438), (-4370,
    1265, 5830), (5830, 2438, 3841)), 3, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0272 : BasePool := (.node gPool3p57_pool57_part_0270
    gPool3p57_pool57_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0273 : BasePool := (.leaf ⟨((-6641, 638, 3190), (3190,
    -145,
    6670), (638, 7366, -145)), 3, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0274 : BasePool := (.leaf ⟨((-2305,
    3470, 6110), (5770, -2735, 3730), (4010, 5930, -1855)), 1, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0275 : BasePool := (.node gPool3p57_pool57_part_0273
    gPool3p57_pool57_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0276 : BasePool := (.node gPool3p57_pool57_part_0272
    gPool3p57_pool57_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0277 : BasePool := (.leaf ⟨((2095, 7090, 170), (2410,
    -545,
    -6970), (-6670, 2030, -2465)), 2, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0278 : BasePool := (.leaf ⟨((145,
    -6250, -3950), (-7250, -895, 1150), (-1450, 3850, -6145)), 3, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0279 : BasePool := (.node gPool3p57_pool57_part_0277
    gPool3p57_pool57_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0280 : BasePool := (.leaf ⟨((5931, -3708, 2400), (-1692,
    -5619, -4500), (4080, 3060, -5355)), 0, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0281 : BasePool := (.leaf ⟨((-3103, -754, -6670), (3746,
    5903, -2410), (5570, -4390, -2095)), 1, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0282 : BasePool := (.node gPool3p57_pool57_part_0280
    gPool3p57_pool57_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0283 : BasePool := (.node gPool3p57_pool57_part_0279
    gPool3p57_pool57_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0284 : BasePool := (.node gPool3p57_pool57_part_0276
    gPool3p57_pool57_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0285 : BasePool := (.node gPool3p57_pool57_part_0269
    gPool3p57_pool57_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0286 : BasePool := (.leaf ⟨((-1919, 1090, -7058), (-6242,
    3295, 2206), (3470, 6530, 65)), 1,
    3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0287 : BasePool := (.leaf ⟨((-1919, -7058, 1090), (3470,
    65,
    6530), (-6242, 2206, 3295)), 1, 4, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0288 : BasePool := (.node gPool3p57_pool57_part_0286
    gPool3p57_pool57_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0289 : BasePool := (.leaf ⟨((-4097, -170, -6154), (1930,
    -7055, -1090), (-5846, -2210, 3953)), 2, 3,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0290 : BasePool := (.leaf ⟨((3857, 2030, 5974), (-1870,
    7055, -1190), (-6026, -890, 4193)), 2, 3, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0291 : BasePool := (.node gPool3p57_pool57_part_0289
    gPool3p57_pool57_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0292 : BasePool := (.node gPool3p57_pool57_part_0288
    gPool3p57_pool57_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0293 : BasePool := (.leaf ⟨((6463, 3250, -1534), (2210,
    -1105, 6970), (2834, -6550, -1937)),
    2, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0294 : BasePool := (.leaf ⟨((-4097, -6154, -170), (5846,
    -3953, 2210), (-1930, 1090, 7055)), 3, 4,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0295 : BasePool := (.node gPool3p57_pool57_part_0293
    gPool3p57_pool57_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0296 : BasePool := (.leaf ⟨((2465, -6970, 170), (-6902,
    -2465, -986), (986, 170, -7327)), 1, 2, 0,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0297 : BasePool := (.leaf ⟨((-5455, -2326, 4418), (-3130,
    -3505, -5710), (3890, -6082, 1601)), 1, 6, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0298 : BasePool := (.node gPool3p57_pool57_part_0296
    gPool3p57_pool57_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0299 : BasePool := (.node gPool3p57_pool57_part_0295
    gPool3p57_pool57_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0300 : BasePool := (.node gPool3p57_pool57_part_0292
    gPool3p57_pool57_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0301 : BasePool := (.leaf ⟨((-6385, 3670, -670), (2182,
    4751, 5230), (3026, 4318,
    -5185)), 3, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0302 : BasePool := (.leaf ⟨((-1519, -1670, -7042), (5242,
    -5215, 106), (-4990, -4970,
    2255)), 3, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0303 : BasePool := (.node gPool3p57_pool57_part_0301
    gPool3p57_pool57_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0304 : BasePool := (.leaf ⟨((-145, -590, 7370), (7250,
    -1457, 26), (1450, 7226,
    607)), 3, 6, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0305 : BasePool := (.leaf ⟨((-5425, -2650, -4270),
    (-1142,
    6769, -2750), (4894, -1358,
    -5375)), 1, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0306 : BasePool := (.node gPool3p57_pool57_part_0304
    gPool3p57_pool57_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0307 : BasePool := (.node gPool3p57_pool57_part_0303
    gPool3p57_pool57_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0308 : BasePool := (.leaf ⟨((-673, 5510, 4886), (-2330,
    4495, -5390),
    (-6986, -2030, 1327)), 1, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0309 : BasePool := (.leaf ⟨((-5455, 4418, -2326), (3890,
    1601, -6082),
    (-3130, -5710, -3505)), 1, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0310 : BasePool := (.node gPool3p57_pool57_part_0308
    gPool3p57_pool57_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0311 : BasePool := (.leaf ⟨((-1519, -7042, -1670), (4990,
    -2255,
    4970), (-5242, -106, 5215)), 2, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0312 : BasePool := (.leaf ⟨((2465, 4930, -4930), (2798,
    -5489, -4090),
    (-6386, -502, -3695)), 3, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0313 : BasePool := (.node gPool3p57_pool57_part_0311
    gPool3p57_pool57_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0314 : BasePool := (.node gPool3p57_pool57_part_0310
    gPool3p57_pool57_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0315 : BasePool := (.node gPool3p57_pool57_part_0307
    gPool3p57_pool57_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0316 : BasePool := (.node gPool3p57_pool57_part_0300
    gPool3p57_pool57_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0317 : BasePool := (.node gPool3p57_pool57_part_0285
    gPool3p57_pool57_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0318 : BasePool := (.leaf ⟨((2465,
    -6970, -170), (-4930, -1615, -5270), (4930, 1870, -5185)), 2, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0319 : BasePool := (.leaf ⟨((-4607,
    5474, 1870), (-4930, -2465, -4930), (-3026, -4318, 5185)), 3, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0320 : BasePool := (.node gPool3p57_pool57_part_0318
    gPool3p57_pool57_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0321 : BasePool := (.leaf ⟨((5931, -2400, -3708), (-4080,
    -5355, -3060), (-1692, 4500, -5619)), 0, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0322 : BasePool := (.leaf ⟨((-2805, -6120, -3060), (4248,
    1035, -5964), (5364, -4020, 3123)), 0, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0323 : BasePool := (.node gPool3p57_pool57_part_0321
    gPool3p57_pool57_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0324 : BasePool := (.node gPool3p57_pool57_part_0320
    gPool3p57_pool57_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0325 : BasePool := (.leaf ⟨((7105, 1450, 1450), (50,
    5105,
    -5350), (-2050, 5150, 4895)), 1, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0326 : BasePool := (.leaf ⟨((-2015, 6370, 3170), (-6970,
    -1105, -2210), (-1430, -3590, 6305)), 2, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0327 : BasePool := (.node gPool3p57_pool57_part_0325
    gPool3p57_pool57_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0328 : BasePool := (.leaf ⟨((-3075, 6480, 1800), (-2448,
    765, -6936), (-6264, -3480, 1827)), 0, 3, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0329 : BasePool := (.leaf ⟨((1395, -7020, -1860), (-4212,
    -2325, 5616), (-5916, 0, -4437)), 0, 3, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0330 : BasePool := (.node gPool3p57_pool57_part_0328
    gPool3p57_pool57_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0331 : BasePool := (.node gPool3p57_pool57_part_0327
    gPool3p57_pool57_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0332 : BasePool := (.node gPool3p57_pool57_part_0324
    gPool3p57_pool57_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0333 : BasePool := (.leaf ⟨((-1035, 180, -7320), (2484,
    6963, -180), (6888, -2484,
    -1035)), 0, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0334 : BasePool := (.leaf ⟨((1395, -1860, -7020), (-5916,
    -4437, 0), (-4212, 5616,
    -2325)), 0, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0335 : BasePool := (.node gPool3p57_pool57_part_0333
    gPool3p57_pool57_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0336 : BasePool := (.leaf ⟨((-2191, 6962, 1190), (6910,
    1855, 1870), (1462, 1666,
    -7055)), 1, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0337 : BasePool := (.leaf ⟨((4895, 3410, 4370), (5518,
    -3551, -3410), (526, 5518, -4895)),
    1, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0338 : BasePool := (.node gPool3p57_pool57_part_0336
    gPool3p57_pool57_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0339 : BasePool := (.node gPool3p57_pool57_part_0335
    gPool3p57_pool57_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0340 : BasePool := (.leaf ⟨((799, -7310, -782), (7282,
    895,
    -926), (1010, -670,
    7295)), 1, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0341 : BasePool := (.leaf ⟨((-4145, -5630, 2410), (-2606,
    4255, 5458), (-5542, 2210,
    -4369)), 1, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0342 : BasePool := (.node gPool3p57_pool57_part_0340
    gPool3p57_pool57_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0343 : BasePool := (.leaf ⟨((-1441, 470, 7238), (-7238,
    385,
    -1466), (-470,
    -7370, 385)), 1, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0344 : BasePool := (.leaf ⟨((-1441, 7238, 470), (-470,
    385,
    -7370), (-7238, -1466,
    385)), 1, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0345 : BasePool := (.node gPool3p57_pool57_part_0343
    gPool3p57_pool57_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0346 : BasePool := (.node gPool3p57_pool57_part_0342
    gPool3p57_pool57_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0347 : BasePool := (.node gPool3p57_pool57_part_0339
    gPool3p57_pool57_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0348 : BasePool := (.node gPool3p57_pool57_part_0332
    gPool3p57_pool57_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0349 : BasePool := (.leaf ⟨((2975, -5950, 3230), (-5858,
    -4031, -2030), (3394, -1742, -6335)), 1, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0350 : BasePool := (.leaf ⟨((-5215, 4970, -1670), (-106,
    2255, 7042), (5242, 4990, -1519)), 2, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0351 : BasePool := (.node gPool3p57_pool57_part_0349
    gPool3p57_pool57_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0352 : BasePool := (.leaf ⟨((-559, 1850, 7138), (4762,
    -5375, 1766), (5630, 4730, -785)), 2, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0353 : BasePool := (.leaf ⟨((-5185, 170, -5270), (3674,
    -5185,
    -3782), (-3782, -5270, 3551)), 2, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0354 : BasePool := (.node gPool3p57_pool57_part_0352
    gPool3p57_pool57_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0355 : BasePool := (.node gPool3p57_pool57_part_0351
    gPool3p57_pool57_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0356 : BasePool := (.leaf ⟨((-6959, -890, -2338),
    (1462, -7055, -1666), (-2030, -2030, 6815)), 2, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0357 : BasePool := (.leaf ⟨((-3295, -4570, -4790),
    (5066, -5185, 1462), (-4262, -2630, 5441)), 2, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0358 : BasePool := (.node gPool3p57_pool57_part_0356
    gPool3p57_pool57_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0359 : BasePool := (.leaf ⟨((-7135, -530,
    -1870), (-1682, 5249, 4930), (974, 5182, -5185)), 3, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0360 : BasePool := (.leaf ⟨((-5215, -1670, 4970),
    (5242, -1519, 4990), (-106, 7042, 2255)), 3, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0361 : BasePool := (.node gPool3p57_pool57_part_0359
    gPool3p57_pool57_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0362 : BasePool := (.node gPool3p57_pool57_part_0358
    gPool3p57_pool57_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0363 : BasePool := (.node gPool3p57_pool57_part_0355
    gPool3p57_pool57_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0364 : BasePool := (.leaf ⟨((-559, 7138, 1850), (5630,
    -785,
    4730), (4762, 1766, -5375)), 3, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0365 : BasePool := (.leaf ⟨((-5185,
    -5270, 170), (3782, -3551, 5270), (-3674, 3782, 5185)), 3, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0366 : BasePool := (.node gPool3p57_pool57_part_0364
    gPool3p57_pool57_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0367 : BasePool := (.leaf ⟨((-4769,
    5650, 142), (-958, -625, -7306), (-5570, -4730, 1135)), 1, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0368 : BasePool := (.leaf ⟨((1583, -4690,
    -5494), (4690, 4945, -2870), (5494, -2870, 4033)), 1, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0369 : BasePool := (.node gPool3p57_pool57_part_0367
    gPool3p57_pool57_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0370 : BasePool := (.node gPool3p57_pool57_part_0366
    gPool3p57_pool57_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0371 : BasePool := (.leaf ⟨((1583, -5494, -4690), (5494,
    4033, -2870), (4690, -2870, 4945)), 1, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0372 : BasePool := (.leaf ⟨((2431, -5542, -4250), (3670,
    -2815, 5770), (-5942, -4006, 1825)), 3, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0373 : BasePool := (.node gPool3p57_pool57_part_0371
    gPool3p57_pool57_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0374 : BasePool := (.leaf ⟨((2431, -4250, -5542), (-5942,
    1825, -4006), (3670, 5770, -2815)), 2, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0375 : BasePool := (.leaf ⟨((4223, 1370, 5914), (-6070,
    1055, 4090), (-86, -7190, 1727)), 2, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0376 : BasePool := (.node gPool3p57_pool57_part_0374
    gPool3p57_pool57_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0377 : BasePool := (.node gPool3p57_pool57_part_0373
    gPool3p57_pool57_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0378 : BasePool := (.node gPool3p57_pool57_part_0370
    gPool3p57_pool57_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0379 : BasePool := (.node gPool3p57_pool57_part_0363
    gPool3p57_pool57_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0380 : BasePool := (.node gPool3p57_pool57_part_0348
    gPool3p57_pool57_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0381 : BasePool := (.node gPool3p57_pool57_part_0317
    gPool3p57_pool57_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0382 : BasePool := (.leaf ⟨((5185, 1870, -4930), (3298,
    -6545, 986),
    (-4114, -2890, -5423)), 2, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0383 : BasePool := (.leaf ⟨((-6655, 3170, -590), (470,
    -385,
    -7370), (-3190,
    -6670, 145)), 2, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0384 : BasePool := (.node gPool3p57_pool57_part_0382
    gPool3p57_pool57_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0385 : BasePool := (.leaf ⟨((1615, -6970, 1870), (-6830,
    -2095, -1910),
    (2330, -1310, -6895)), 3, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0386 : BasePool := (.leaf ⟨((-1131, 5040, 5292), (0,
    -5355,
    5100), (7308,
    780, 819)), 0, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0387 : BasePool := (.node gPool3p57_pool57_part_0385
    gPool3p57_pool57_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0388 : BasePool := (.node gPool3p57_pool57_part_0384
    gPool3p57_pool57_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0389 : BasePool := (.leaf ⟨((-5781, 4608, -180), (1008,
    981,
    -7260),
    (-4500, -5700, -1395)), 0, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0390 : BasePool := (.leaf ⟨((1841, -6562, 2870), (-50,
    -2975, -6770),
    (7162, 1666, -785)), 1, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0391 : BasePool := (.node gPool3p57_pool57_part_0389
    gPool3p57_pool57_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0392 : BasePool := (.leaf ⟨((-6959, -890, 2338), (1462,
    -7055, 1666),
    (2030, 2030, 6815)), 1, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0393 : BasePool := (.leaf ⟨((-1247, 3190, -6554), (4730,
    -4705, -3190),
    (-5546, -4730, -1247)), 1, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0394 : BasePool := (.node gPool3p57_pool57_part_0392
    gPool3p57_pool57_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0395 : BasePool := (.node gPool3p57_pool57_part_0391
    gPool3p57_pool57_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0396 : BasePool := (.node gPool3p57_pool57_part_0388
    gPool3p57_pool57_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0397 : BasePool := (.leaf ⟨((-2527, 5786, -3850),
    (2486, -3073, -6250), (-6490, -3430, -895)), 1, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0398 : BasePool := (.leaf ⟨((-5425, -2650, -4270),
    (5018, -3199, -4390), (-274, -6118, 4145)), 1, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0399 : BasePool := (.node gPool3p57_pool57_part_0397
    gPool3p57_pool57_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0400 : BasePool := (.leaf ⟨((145, 2386,
    -6998), (4930, 5185, 1870), (5510, -4702, -1489)), 1, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0401 : BasePool := (.leaf ⟨((1727, -4090, 5914),
    (7190, 1055, -1370), (-86, 6070, 4223)), 2, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0402 : BasePool := (.node gPool3p57_pool57_part_0400
    gPool3p57_pool57_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0403 : BasePool := (.node gPool3p57_pool57_part_0399
    gPool3p57_pool57_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0404 : BasePool := (.leaf ⟨((-4783, 5410,
    -1594), (3970, 1745, -5990), (-4006, -4730, -4033)), 3, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0405 : BasePool := (.leaf ⟨((4033, -5494,
    -2870), (5494, 1583, 4690), (-2870, -4690, 4945)), 3, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0406 : BasePool := (.node gPool3p57_pool57_part_0404
    gPool3p57_pool57_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0407 : BasePool := (.leaf ⟨((1825, -2182,
    6826), (4250, 6001, 782), (-5770, 3730, 2735)), 3, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0408 : BasePool := (.leaf ⟨((-1485, 5580, -4620),
    (6732, 2805, 1224), (2676, -3960, -5643)), 0, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0409 : BasePool := (.node gPool3p57_pool57_part_0407
    gPool3p57_pool57_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0410 : BasePool := (.node gPool3p57_pool57_part_0406
    gPool3p57_pool57_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0411 : BasePool := (.node gPool3p57_pool57_part_0403
    gPool3p57_pool57_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0412 : BasePool := (.node gPool3p57_pool57_part_0396
    gPool3p57_pool57_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0413 : BasePool := (.leaf ⟨((-335, 3970, -6230), (-2402,
    5839, 3850), (6986, 2198, 1025)), 1, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0414 : BasePool := (.leaf ⟨((3647, -5230, 3746), (-5950,
    -1105, 4250), (-2446, -5110, -4753)), 1, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0415 : BasePool := (.node gPool3p57_pool57_part_0413
    gPool3p57_pool57_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0416 : BasePool := (.leaf ⟨((4033, -2870, 5494), (2870,
    -4945, -4690), (5494, 4690, -1583)), 1, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0417 : BasePool := (.leaf ⟨((-4465, -4970, 3170), (1798,
    2639, 6670), (-5614, 4798, -385)), 3, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0418 : BasePool := (.node gPool3p57_pool57_part_0416
    gPool3p57_pool57_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0419 : BasePool := (.node gPool3p57_pool57_part_0415
    gPool3p57_pool57_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0420 : BasePool := (.leaf ⟨((-4495, -5510, 2030), (5270,
    -4913, -1666), (2590, 434, 6913)), 3, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0421 : BasePool := (.leaf ⟨((-5887, 290, -4466), (3970,
    3745, -4990), (2066, -6370, -3137)), 2, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0422 : BasePool := (.node gPool3p57_pool57_part_0420
    gPool3p57_pool57_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0423 : BasePool := (.leaf ⟨((-4625, 5770, -50), (-2806,
    -2305, -6442), (-5042, -4010, 3631)), 1, 3, 10,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0424 : BasePool := (.leaf ⟨((145, 7366, 638), (6670, 145,
    -3190), (-3190, 638, -6641)), 2, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0425 : BasePool := (.node gPool3p57_pool57_part_0423
    gPool3p57_pool57_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0426 : BasePool := (.node gPool3p57_pool57_part_0422
    gPool3p57_pool57_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0427 : BasePool := (.node gPool3p57_pool57_part_0419
    gPool3p57_pool57_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0428 : BasePool := (.leaf ⟨((5423, 4114, -2890), (-4930,
    5185, -1870), (986, 3298, 6545)),
    3, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0429 : BasePool := (.leaf ⟨((-651, -7020, -2232), (4500,
    1395, -5700), (5832, -1860, 4149)), 0, 3,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0430 : BasePool := (.node gPool3p57_pool57_part_0428
    gPool3p57_pool57_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0431 : BasePool := (.leaf ⟨((-5133, 2844, -4500), (5220,
    3915, -3480), (1044, -5592, -4725)), 0,
    4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0432 : BasePool := (.leaf ⟨((-2547, 6396, 2700), (-1380,
    -3285, 6480), (6804, 1728, 2325)), 0, 4, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0433 : BasePool := (.node gPool3p57_pool57_part_0431
    gPool3p57_pool57_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0434 : BasePool := (.node gPool3p57_pool57_part_0430
    gPool3p57_pool57_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0435 : BasePool := (.leaf ⟨((-3915, -348, -6264), (-6180,
    1485, 3780), (1080, 7236, -1077)),
    0, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0436 : BasePool := (.leaf ⟨((-405, -7212, 1584), (-4620,
    1485, 5580), (-5760, -684, -4587)), 0, 5,
    9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0437 : BasePool := (.node gPool3p57_pool57_part_0435
    gPool3p57_pool57_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0438 : BasePool := (.leaf ⟨((7245, -540, 1380), (780,
    7245,
    -1260), (-1260, 1380, 7155)), 0, 0,
    15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0439 : BasePool := (.leaf ⟨((-2975, -5270, 4250), (-50,
    -4625, -5770), (6770, -2350, 1825)), 2, 0, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0440 : BasePool := (.node gPool3p57_pool57_part_0438
    gPool3p57_pool57_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0441 : BasePool := (.node gPool3p57_pool57_part_0437
    gPool3p57_pool57_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0442 : BasePool := (.node gPool3p57_pool57_part_0434
    gPool3p57_pool57_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0443 : BasePool := (.node gPool3p57_pool57_part_0427
    gPool3p57_pool57_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0444 : BasePool := (.node gPool3p57_pool57_part_0412
    gPool3p57_pool57_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0445 : BasePool := (.leaf ⟨((-5105, -1930, 4990), (-3170,
    -4465,
    -4970), (4310, -5570, 2255)), 3, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0446 : BasePool := (.leaf ⟨((-3915, 1080, -6180), (6264,
    1077,
    -3780), (348, -7236, -1485)), 0, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0447 : BasePool := (.node gPool3p57_pool57_part_0445
    gPool3p57_pool57_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0448 : BasePool := (.leaf ⟨((3189, 6552, 1260), (6552,
    -3339,
    780), (1260, 780, -7245)), 0, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0449 : BasePool := (.leaf ⟨((-1131, 5292, 5040), (7308,
    819,
    780), (0,
    5100, -5355)), 0, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0450 : BasePool := (.node gPool3p57_pool57_part_0448
    gPool3p57_pool57_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0451 : BasePool := (.node gPool3p57_pool57_part_0447
    gPool3p57_pool57_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0452 : BasePool := (.leaf ⟨((-6959, 2338, -890), (-2030,
    -6815,
    -2030), (-1462, -1666, 7055)), 1, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0453 : BasePool := (.leaf ⟨((1841, 2870, -6562), (-7162,
    785,
    -1666), (50, 6770, 2975)), 1, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0454 : BasePool := (.node gPool3p57_pool57_part_0452
    gPool3p57_pool57_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0455 : BasePool := (.leaf ⟨((-6815, -2030, -2030),
    (-2254,
    545,
    7022), (-1778, 7090, -1121)), 1, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0456 : BasePool := (.leaf ⟨((-2527, -3850, 5786), (-6490,
    -895,
    -3430), (2486, -6250, -3073)), 1, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0457 : BasePool := (.node gPool3p57_pool57_part_0455
    gPool3p57_pool57_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0458 : BasePool := (.node gPool3p57_pool57_part_0454
    gPool3p57_pool57_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0459 : BasePool := (.node gPool3p57_pool57_part_0451
    gPool3p57_pool57_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0460 : BasePool := (.leaf ⟨((-5425, -4270,
    -2650), (-274, 4145, -6118), (5018, -4390, -3199)), 1, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0461 : BasePool := (.leaf ⟨((-4655, 22, 5746),
    (5590, 1729, 4522), (-1330, 7190, -1105)), 1, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0462 : BasePool := (.node gPool3p57_pool57_part_0460
    gPool3p57_pool57_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0463 : BasePool := (.leaf ⟨((895, -7310, 670),
    (-1150, 527, 7286), (-7250, -986, -1073)), 1, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0464 : BasePool := (.leaf ⟨((1825, 6826, -2182), (-5770,
    2735, 3730), (4250, 782, 6001)), 2, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0465 : BasePool := (.node gPool3p57_pool57_part_0463
    gPool3p57_pool57_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0466 : BasePool := (.node gPool3p57_pool57_part_0462
    gPool3p57_pool57_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0467 : BasePool := (.leaf ⟨((6335, 1366, -3562),
    (-1670, -5215, -4970), (-3430, 5062, -4159)), 3, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0468 : BasePool := (.leaf ⟨((7105, 1982, 526),
    (-290, 2849, -6818), (-2030, 6530, 2815)), 3, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0469 : BasePool := (.node gPool3p57_pool57_part_0467
    gPool3p57_pool57_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0470 : BasePool := (.leaf ⟨((3647, 3746,
    -5230), (2446, 4753, 5110), (5950, -4250, 1105)), 1, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0471 : BasePool := (.leaf ⟨((4033, 5494, -2870),
    (-5494, 1583, -4690), (-2870, 4690, 4945)), 1, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0472 : BasePool := (.node gPool3p57_pool57_part_0470
    gPool3p57_pool57_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0473 : BasePool := (.node gPool3p57_pool57_part_0469
    gPool3p57_pool57_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0474 : BasePool := (.node gPool3p57_pool57_part_0466
    gPool3p57_pool57_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0475 : BasePool := (.node gPool3p57_pool57_part_0459
    gPool3p57_pool57_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0476 : BasePool := (.leaf ⟨((-335, -6230, 3970), (-6986,
    -1025, -2198), (2402, -3850, -5839)), 1, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0477 : BasePool := (.leaf ⟨((-6385, -3670, -670), (-2182,
    4751, -5230), (3026, -4318, -5185)), 1, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0478 : BasePool := (.node gPool3p57_pool57_part_0476
    gPool3p57_pool57_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0479 : BasePool := (.leaf ⟨((2735, 6446, 2378), (-3470,
    3505, -5510), (-5930, 922, 4321)), 1, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0480 : BasePool := (.leaf ⟨((-5455, -3470, 3590), (-3890,
    6287, 166), (-3130, -1766, -6463)), 3, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0481 : BasePool := (.node gPool3p57_pool57_part_0479
    gPool3p57_pool57_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0482 : BasePool := (.node gPool3p57_pool57_part_0478
    gPool3p57_pool57_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0483 : BasePool := (.leaf ⟨((4831, 1442, 5410), (4690,
    -4945, -2870), (3058, 5306, -4145)), 3, 4,
    14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0484 : BasePool := (.leaf ⟨((2095, 4790, 5230), (6022,
    1679,
    -3950), (-3746, 5378, -3425)), 3, 4, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0485 : BasePool := (.node gPool3p57_pool57_part_0483
    gPool3p57_pool57_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0486 : BasePool := (.leaf ⟨((-4625, -50, 5770), (-5042,
    3631, -4010), (-2806, -6442, -2305)), 1, 4,
    13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0487 : BasePool := (.leaf ⟨((-5887, -4466, 290), (-2066,
    3137, 6370), (-3970, 4990, -3745)), 3, 1, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0488 : BasePool := (.node gPool3p57_pool57_part_0486
    gPool3p57_pool57_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0489 : BasePool := (.node gPool3p57_pool57_part_0485
    gPool3p57_pool57_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0490 : BasePool := (.node gPool3p57_pool57_part_0482
    gPool3p57_pool57_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0491 : BasePool := (.leaf ⟨((7293, -1224, 0), (1224,
    7293,
    0), (0, 0, 7395)), 0, 4,
    0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0492 : BasePool := (.leaf ⟨((-5249, -4118, 3190), (4930,
    -2465, 4930), (-1682, 5626, 4495)), 1, 4, 14,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0493 : BasePool := (.node gPool3p57_pool57_part_0491
    gPool3p57_pool57_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0494 : BasePool := (.leaf ⟨((-7055, 1870, 1190), (-782,
    1615, -7174), (-2074, -6970, -1343)), 2, 3,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0495 : BasePool := (.leaf ⟨((5185, 4454, -2822), (170,
    -4097, -6154), (-5270, 4250, -2975)), 3, 6, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0496 : BasePool := (.node gPool3p57_pool57_part_0494
    gPool3p57_pool57_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0497 : BasePool := (.node gPool3p57_pool57_part_0493
    gPool3p57_pool57_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0498 : BasePool := (.leaf ⟨((6545, 1190, -3230), (290,
    -7105, -2030), (-3430, 1670, -6335)),
    2, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0499 : BasePool := (.leaf ⟨((145, 5510, -4930), (6910,
    -1855, -1870), (-2630, -4570, -5185)), 4,
    0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0500 : BasePool := (.node gPool3p57_pool57_part_0498
    gPool3p57_pool57_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0501 : BasePool := (.leaf ⟨((4851, 132, 5580), (4668,
    -4149,
    -3960), (3060, 6120, -2805)), 0,
    4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0502 : BasePool := (.leaf ⟨((-5661, 2448, 4080), (-2448,
    3939, -5760), (-4080, -5760, -2205)), 0, 4,
    17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0503 : BasePool := (.node gPool3p57_pool57_part_0501
    gPool3p57_pool57_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0504 : BasePool := (.node gPool3p57_pool57_part_0500
    gPool3p57_pool57_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0505 : BasePool := (.node gPool3p57_pool57_part_0497
    gPool3p57_pool57_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0506 : BasePool := (.node gPool3p57_pool57_part_0490
    gPool3p57_pool57_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0507 : BasePool := (.node gPool3p57_pool57_part_0475
    gPool3p57_pool57_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0508 : BasePool := (.node gPool3p57_pool57_part_0444
    gPool3p57_pool57_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0509 : BasePool := (.node gPool3p57_pool57_part_0381
    gPool3p57_pool57_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p57_pool57_part_0510 : BasePool := (.node gPool3p57_pool57_part_0254
    gPool3p57_pool57_part_0509)

/-- Generated certificate root. -/
noncomputable def pool57 : BasePool := gPool3p57_pool57_part_0510

theorem pool57_ok : poolValid 17 29 dirs17 dirs29 pool57 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
