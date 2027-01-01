/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p30 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool30` for the quad geo pool3p30 case. -/
noncomputable abbrev gPool3p30_pool30_part_0000 : BasePool := (.leaf ⟨((-3857, 5510, -3074), (2650,
    -1855, -6650), (-5726, -4570, -1007)), 3, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0001 : BasePool := (.leaf ⟨((-2737, 5830, -3634), (-1190,
    -4255, -5930), (-6766, -1610, 2513)), 3, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0002 : BasePool := (.node gPool3p30_pool30_part_0000
    gPool3p30_pool30_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0003 : BasePool := (.leaf ⟨((-2431, -1142, 6890),
    (6970, 65, 2470), (-442, 7306, 1055)), 3, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0004 : BasePool := (.leaf ⟨((-4495, 4930, -3190), (1090,
    -3247, -6554), (-5770, -4454, 1247)), 3, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0005 : BasePool := (.node gPool3p30_pool30_part_0003
    gPool3p30_pool30_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0006 : BasePool := (.node gPool3p30_pool30_part_0002
    gPool3p30_pool30_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0007 : BasePool := (.leaf ⟨((1871, -7022,
    -1370), (-6110, -2305, 3470), (-3722, 254, -6385)), 4, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0008 : BasePool := (.leaf ⟨((-5185, -5270,
    -170), (-4586, 4625, -3502), (2602, -2350, -6511)), 4, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0009 : BasePool := (.node gPool3p30_pool30_part_0007
    gPool3p30_pool30_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0010 : BasePool := (.leaf ⟨((-145,
    -2630, 6910), (7366, 545, 362), (-638, 6890, 2609)), 4, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0011 : BasePool := (.leaf ⟨((-5887, 4066,
    1870), (4466, 5137, 2890), (290, 3430, -6545)), 4, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0012 : BasePool := (.node gPool3p30_pool30_part_0010
    gPool3p30_pool30_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0013 : BasePool := (.node gPool3p30_pool30_part_0009
    gPool3p30_pool30_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0014 : BasePool := (.node gPool3p30_pool30_part_0006
    gPool3p30_pool30_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0015 : BasePool := (.leaf ⟨((-2575, 6550, -2270), (-6778,
    -1871, 2290), (1454, 2878, 6655)), 4, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0016 : BasePool := (.leaf ⟨((1121, -1778, 7090), (2030,
    -6815, -2030), (7022, 2254, -545)), 4, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0017 : BasePool := (.node gPool3p30_pool30_part_0015
    gPool3p30_pool30_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0018 : BasePool := (.leaf ⟨((-145, -590, -7370), (3422,
    6529, -590), (6554, -3422, 145)), 4, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0019 : BasePool := (.leaf ⟨((-6895, 1870, -1910), (350,
    -4607, -5774), (-2650, -5474, 4207)), 4, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0020 : BasePool := (.node gPool3p30_pool30_part_0018
    gPool3p30_pool30_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0021 : BasePool := (.node gPool3p30_pool30_part_0017
    gPool3p30_pool30_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0022 : BasePool := (.leaf ⟨((5375, -5066, -362), (-4730,
    -5185, 2330), (-1850, -1462, -7009)), 4, 6, 3,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0023 : BasePool := (.leaf ⟨((-3745, -5270, -3590), (1610,
    3247, -6446), (6170, -4046, -497)), 4, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0024 : BasePool := (.node gPool3p30_pool30_part_0022
    gPool3p30_pool30_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0025 : BasePool := (.leaf ⟨((-435, 180, -7380), (5220,
    5235,
    -180), (5220, -5220, -435)), 0, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0026 : BasePool := (.leaf ⟨((-693, -1224, -7260), (-6840,
    2805, 180), (2724, 6732, -1395)), 0, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0027 : BasePool := (.node gPool3p30_pool30_part_0025
    gPool3p30_pool30_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0028 : BasePool := (.node gPool3p30_pool30_part_0024
    gPool3p30_pool30_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0029 : BasePool := (.node gPool3p30_pool30_part_0021
    gPool3p30_pool30_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0030 : BasePool := (.node gPool3p30_pool30_part_0014
    gPool3p30_pool30_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0031 : BasePool := (.leaf ⟨((3555, 4080, 5040), (-5040,
    5355, -780), (-4080, -3060,
    5355)), 0, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0032 : BasePool := (.leaf ⟨((895, -3430, -6490), (-6830,
    -2785, 530), (-2690, 5930, -3505)),
    4, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0033 : BasePool := (.node gPool3p30_pool30_part_0031
    gPool3p30_pool30_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0034 : BasePool := (.leaf ⟨((-1035, 4020, 6120), (5964,
    -3123, 3060), (4248, 5364, -2805)),
    0, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0035 : BasePool := (.leaf ⟨((-5835, -3780, 2520), (252,
    -4365, -5964), (4536, -4620, 3573)), 0, 2,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0036 : BasePool := (.node gPool3p30_pool30_part_0034
    gPool3p30_pool30_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0037 : BasePool := (.node gPool3p30_pool30_part_0033
    gPool3p30_pool30_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0038 : BasePool := (.leaf ⟨((6165, 4080, 180), (3648,
    -5355,
    -3564), (-1836, 3060,
    -6477)), 0, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0039 : BasePool := (.leaf ⟨((1485, 4620, -5580), (7212,
    -405, 1584), (684, -5760, -4587)),
    0, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0040 : BasePool := (.node gPool3p30_pool30_part_0038
    gPool3p30_pool30_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0041 : BasePool := (.leaf ⟨((7029, 1428, 1800), (-2028,
    6579, 2700), (-1080, -3060, 6645)),
    0, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0042 : BasePool := (.leaf ⟨((5355, 2160, -4620), (4896,
    -4053, 3780), (-1428, -5796, -4365)), 0, 4,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0043 : BasePool := (.node gPool3p30_pool30_part_0041
    gPool3p30_pool30_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0044 : BasePool := (.node gPool3p30_pool30_part_0040
    gPool3p30_pool30_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0045 : BasePool := (.node gPool3p30_pool30_part_0037
    gPool3p30_pool30_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0046 : BasePool := (.leaf ⟨((-4625, -2350, -5270),
    (-3422,
    -4321, 4930), (-4646,
    5522, 1615)), 3, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0047 : BasePool := (.leaf ⟨((-4223, 86, 6070), (5914,
    1727,
    4090), (-1370, 7190,
    -1055)), 3, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0048 : BasePool := (.node gPool3p30_pool30_part_0046
    gPool3p30_pool30_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0049 : BasePool := (.leaf ⟨((5615, 2470, 4130), (-4522,
    4879, 3230), (-1646,
    -4978, 5215)), 3, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0050 : BasePool := (.leaf ⟨((-4625, 50, 5770), (5042,
    3631,
    4010), (-2806, 6442,
    -2305)), 3, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0051 : BasePool := (.node gPool3p30_pool30_part_0049
    gPool3p30_pool30_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0052 : BasePool := (.node gPool3p30_pool30_part_0048
    gPool3p30_pool30_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0053 : BasePool := (.leaf ⟨((4145, -2870, -5410), (5306,
    4945, 1442),
    (3058, -4690, 4831)), 3, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0054 : BasePool := (.leaf ⟨((-6655, 2290, 2270), (-2878,
    -1871, -6550),
    (-1454, -6778, 2575)), 3, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0055 : BasePool := (.node gPool3p30_pool30_part_0053
    gPool3p30_pool30_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0056 : BasePool := (.leaf ⟨((-4561, -1190, 5698), (-2198,
    7055,
    -286), (-5390, -1870, -4705)), 4, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0057 : BasePool := (.leaf ⟨((2641, 2690, 6362), (-6638,
    -895, 3134),
    (1910, -6830, 2095)), 4, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0058 : BasePool := (.node gPool3p30_pool30_part_0056
    gPool3p30_pool30_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0059 : BasePool := (.node gPool3p30_pool30_part_0055
    gPool3p30_pool30_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0060 : BasePool := (.node gPool3p30_pool30_part_0052
    gPool3p30_pool30_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0061 : BasePool := (.node gPool3p30_pool30_part_0045
    gPool3p30_pool30_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0062 : BasePool := (.node gPool3p30_pool30_part_0030
    gPool3p30_pool30_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0063 : BasePool := (.leaf ⟨((2641,
    6362, 2690), (-1910, -2095, 6830), (6638, -3134, 895)), 4, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0064 : BasePool := (.leaf ⟨((-145, -6050,
    -4250), (6670, 1727, -2686), (3190, -3886, 5423)), 4, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0065 : BasePool := (.node gPool3p30_pool30_part_0063
    gPool3p30_pool30_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0066 : BasePool := (.leaf ⟨((-6385,
    3670, 670), (3730, 6305, 1010), (-70, 1210, -7295)), 4, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0067 : BasePool := (.leaf ⟨((-4895, 2050,
    5150), (1450, 7105, -1450), (-5350, 50, -5105)), 2, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0068 : BasePool := (.node gPool3p30_pool30_part_0066
    gPool3p30_pool30_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0069 : BasePool := (.node gPool3p30_pool30_part_0065
    gPool3p30_pool30_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0070 : BasePool := (.leaf ⟨((-1539, 7152, 1080), (-2352,
    -1539, 6840), (6840, 1080, 2595)), 0, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0071 : BasePool := (.leaf ⟨((-765, 408, -7344), (3480,
    6525,
    0), (6480, -3456, -867)), 0, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0072 : BasePool := (.node gPool3p30_pool30_part_0070
    gPool3p30_pool30_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0073 : BasePool := (.leaf ⟨((5355, -2160, -4620), (0,
    -6699,
    3132), (-5100, -2268, -4851)), 0, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0074 : BasePool := (.leaf ⟨((4913, 5434, 1010), (5066,
    -3887, -3730), (-2210, 3170, -6305)), 3, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0075 : BasePool := (.node gPool3p30_pool30_part_0073
    gPool3p30_pool30_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0076 : BasePool := (.node gPool3p30_pool30_part_0072
    gPool3p30_pool30_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0077 : BasePool := (.node gPool3p30_pool30_part_0069
    gPool3p30_pool30_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0078 : BasePool := (.leaf ⟨((-4369, -5930, -658), (442,
    -1135, 7294), (-5950, 4270, 1025)), 3, 3,
    17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0079 : BasePool := (.leaf ⟨((4369, -442, -5950), (-3850,
    5425, -3230), (4558, 5006, 2975)), 4, 4, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0080 : BasePool := (.node gPool3p30_pool30_part_0078
    gPool3p30_pool30_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0081 : BasePool := (.leaf ⟨((4465, -2074, -5518), (1930,
    7055, -1090), (5570, -782, 4801)), 4, 6, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0082 : BasePool := (.leaf ⟨((3295, 5066, 4262), (-4570,
    5185, -2630), (-4790, -1462, 5441)), 4, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0083 : BasePool := (.node gPool3p30_pool30_part_0081
    gPool3p30_pool30_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0084 : BasePool := (.node gPool3p30_pool30_part_0080
    gPool3p30_pool30_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0085 : BasePool := (.leaf ⟨((2465, 2030, 6670), (-4930,
    -4495, 3190), (4930, -5510, -145)), 2, 0,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0086 : BasePool := (.leaf ⟨((-145, -5510, 4930), (3422,
    4321, 4930), (-6554, 2378, 2465)), 4, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0087 : BasePool := (.node gPool3p30_pool30_part_0085
    gPool3p30_pool30_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0088 : BasePool := (.leaf ⟨((175, 3230, 6650), (-6650,
    2975,
    -1270), (-3230, -5950, 2975)), 4, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0089 : BasePool := (.leaf ⟨((-2095, -3890, -5930),
    (-4390,
    -4145, 4270), (-5570, 4730, -1135)), 4, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0090 : BasePool := (.node gPool3p30_pool30_part_0088
    gPool3p30_pool30_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0091 : BasePool := (.node gPool3p30_pool30_part_0087
    gPool3p30_pool30_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0092 : BasePool := (.node gPool3p30_pool30_part_0084
    gPool3p30_pool30_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0093 : BasePool := (.node gPool3p30_pool30_part_0077
    gPool3p30_pool30_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0094 : BasePool := (.leaf ⟨((4725, 5100, -2520), (-84,
    -3213, -6660), (-5688, 4284,
    -1995)), 0, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0095 : BasePool := (.leaf ⟨((819, -5292, 5100), (-7308,
    -1131, 0), (780, -5040, -5355)),
    0, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0096 : BasePool := (.node gPool3p30_pool30_part_0094
    gPool3p30_pool30_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0097 : BasePool := (.leaf ⟨((7295, 1090, 530), (-898,
    2689,
    6830), (814, -6802, 2785)), 3,
    4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0098 : BasePool := (.leaf ⟨((-2095, 5230, -4790), (-6830,
    -2833, -106), (-1910, 4394, 5633)), 4, 6,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0099 : BasePool := (.node gPool3p30_pool30_part_0097
    gPool3p30_pool30_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0100 : BasePool := (.node gPool3p30_pool30_part_0096
    gPool3p30_pool30_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0101 : BasePool := (.leaf ⟨((145, -7250, -1450), (-7250,
    145, -1450), (1450, 1450,
    -7105)), 2, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0102 : BasePool := (.leaf ⟨((6545, -1870, -2890), (1190,
    7055, -1870), (3230, 1190,
    6545)), 1, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0103 : BasePool := (.node gPool3p30_pool30_part_0101
    gPool3p30_pool30_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0104 : BasePool := (.leaf ⟨((-7105, 1798, 986), (-290,
    2639,
    -6902), (-2030, -6670,
    -2465)), 3, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0105 : BasePool := (.leaf ⟨((-1073, 7250, -986), (5510,
    145,
    -4930), (-4814, -1450,
    -5423)), 3, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0106 : BasePool := (.node gPool3p30_pool30_part_0104
    gPool3p30_pool30_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0107 : BasePool := (.node gPool3p30_pool30_part_0103
    gPool3p30_pool30_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0108 : BasePool := (.node gPool3p30_pool30_part_0100
    gPool3p30_pool30_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0109 : BasePool := (.leaf ⟨((-6001, 782, 4250), (-4318,
    -799,
    -5950), (-170, -7310, 1105)), 1, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0110 : BasePool := (.leaf ⟨((-7327, 986, 170), (-170,
    -2465,
    6970),
    (986, 6902, 2465)), 1, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0111 : BasePool := (.node gPool3p30_pool30_part_0109
    gPool3p30_pool30_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0112 : BasePool := (.leaf ⟨((5423, -4114, -2890), (4930,
    5185, 1870),
    (986, -3298, 6545)), 1, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0113 : BasePool := (.leaf ⟨((-2737, -3434, -5950),
    (-1190,
    6545, -3230),
    (6766, -238, -2975)), 3, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0114 : BasePool := (.node gPool3p30_pool30_part_0112
    gPool3p30_pool30_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0115 : BasePool := (.node gPool3p30_pool30_part_0111
    gPool3p30_pool30_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0116 : BasePool := (.leaf ⟨((833, -1870, -7106), (7106,
    -1615, 1258), (-1870, -6970, 1615)), 2, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0117 : BasePool := (.leaf ⟨((-6001, 170, 4318), (-4250,
    1105,
    -5950), (-782, -7310, -799)), 2, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0118 : BasePool := (.node gPool3p30_pool30_part_0116
    gPool3p30_pool30_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0119 : BasePool := (.leaf ⟨((-405, 6480, 3540), (-240,
    -3555,
    6480), (7380, 240, 405)), 0, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0120 : BasePool := (.leaf ⟨((7295, -1010, -670), (-1210,
    -6305, -3670),
    (-70, 3730, -6385)), 3, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0121 : BasePool := (.node gPool3p30_pool30_part_0119
    gPool3p30_pool30_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0122 : BasePool := (.node gPool3p30_pool30_part_0118
    gPool3p30_pool30_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0123 : BasePool := (.node gPool3p30_pool30_part_0115
    gPool3p30_pool30_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0124 : BasePool := (.node gPool3p30_pool30_part_0108
    gPool3p30_pool30_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0125 : BasePool := (.node gPool3p30_pool30_part_0093
    gPool3p30_pool30_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0126 : BasePool := (.node gPool3p30_pool30_part_0062
    gPool3p30_pool30_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0127 : BasePool := (.leaf ⟨((4465, 5570, 1930), (-4970,
    2255, 4990), (3170, -4310, 5105)), 3, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0128 : BasePool := (.leaf ⟨((-4895, 5150, 2050), (-5350,
    -5105, 50), (1450, -1450, 7105)), 3, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0129 : BasePool := (.node gPool3p30_pool30_part_0127
    gPool3p30_pool30_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0130 : BasePool := (.leaf ⟨((1855, 2650, 6650), (-350,
    6895,
    -2650), (-7150, 350, 1855)), 2, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0131 : BasePool := (.leaf ⟨((-2785, -6830, -530), (-3430,
    895, 6490), (-5930, 2690, -3505)), 4, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0132 : BasePool := (.node gPool3p30_pool30_part_0130
    gPool3p30_pool30_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0133 : BasePool := (.node gPool3p30_pool30_part_0129
    gPool3p30_pool30_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0134 : BasePool := (.leaf ⟨((-5185, -5270, -170), (-3970,
    3745, 4990), (-3470, 3590, -5455)), 4, 0, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0135 : BasePool := (.leaf ⟨((-1105, -7250, -950), (-4250,
    -145, 6050), (-5950, 1450, -4145)), 4, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0136 : BasePool := (.node gPool3p30_pool30_part_0134
    gPool3p30_pool30_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0137 : BasePool := (.leaf ⟨((2735, 3470, 5930), (5770,
    2305,
    -4010), (-3730, 6110, -1855)), 1, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0138 : BasePool := (.leaf ⟨((-785, -2870, -6770), (-5630,
    -4145, 2410), (-4730, 5410, -1745)), 1, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0139 : BasePool := (.node gPool3p30_pool30_part_0137
    gPool3p30_pool30_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0140 : BasePool := (.node gPool3p30_pool30_part_0136
    gPool3p30_pool30_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0141 : BasePool := (.node gPool3p30_pool30_part_0133
    gPool3p30_pool30_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0142 : BasePool := (.leaf ⟨((-1055, 4090, 6070), (5410,
    -3695, 3430), (4930, 4930, -2465)),
    1, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0143 : BasePool := (.leaf ⟨((-545, -6110, -4130), (-6890,
    -1055, 2470), (-2630, 4030, -5615)), 1,
    0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0144 : BasePool := (.node gPool3p30_pool30_part_0142
    gPool3p30_pool30_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0145 : BasePool := (.leaf ⟨((3535, 6370, -1270), (6170,
    -3745, -1610), (-2030, -290, -7105)),
    2, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0146 : BasePool := (.leaf ⟨((-1135, -4730, -5570),
    (-4270,
    -4145, 4390), (-5930, 3890, -2095)), 4,
    0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0147 : BasePool := (.node gPool3p30_pool30_part_0145
    gPool3p30_pool30_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0148 : BasePool := (.node gPool3p30_pool30_part_0144
    gPool3p30_pool30_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0149 : BasePool := (.leaf ⟨((-5427, 3540, 3564), (-4236,
    -405, -6048), (-2700, -6480,
    2325)), 0, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0150 : BasePool := (.leaf ⟨((765, 4968, -5424), (6120,
    2595,
    3240), (4080, -4824, -3843)),
    0, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0151 : BasePool := (.node gPool3p30_pool30_part_0149
    gPool3p30_pool30_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0152 : BasePool := (.leaf ⟨((545, -6970, -2410), (-2030,
    -2465, 6670), (-7090, 170,
    -2095)), 1, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0153 : BasePool := (.leaf ⟨((4495, 4930, 3190), (-2330,
    5185, -4730), (-5390, 1870,
    4705)), 1, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0154 : BasePool := (.node gPool3p30_pool30_part_0152
    gPool3p30_pool30_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0155 : BasePool := (.node gPool3p30_pool30_part_0151
    gPool3p30_pool30_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0156 : BasePool := (.node gPool3p30_pool30_part_0148
    gPool3p30_pool30_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0157 : BasePool := (.node gPool3p30_pool30_part_0141
    gPool3p30_pool30_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0158 : BasePool := (.leaf ⟨((-6145, 2210, 3470), (3290,
    -1105, 6530), (2470, 6970, -65)), 1, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0159 : BasePool := (.leaf ⟨((3745, 4990, 3970), (3590,
    -5455,
    3470), (5270, 170, -5185)), 1, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0160 : BasePool := (.node gPool3p30_pool30_part_0158
    gPool3p30_pool30_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0161 : BasePool := (.leaf ⟨((1855, -6110, 3730), (4010,
    -2305,
    -5770), (5930, 3470, 2735)), 1, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0162 : BasePool := (.leaf ⟨((-145, -3190, -6670), (-590,
    6655, -3170),
    (7370, 470, -385)), 1, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0163 : BasePool := (.node gPool3p30_pool30_part_0161
    gPool3p30_pool30_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0164 : BasePool := (.node gPool3p30_pool30_part_0160
    gPool3p30_pool30_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0165 : BasePool := (.leaf ⟨((-65, -6530, -3470), (-6970,
    -1105,
    2210), (-2470, 3290, -6145)), 1, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0166 : BasePool := (.leaf ⟨((-2575, -5230, -4550), (6550,
    -3425,
    230), (-2270, -3950, 5825)), 2, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0167 : BasePool := (.node gPool3p30_pool30_part_0165
    gPool3p30_pool30_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0168 : BasePool := (.leaf ⟨((-3285, -4080, -5220), (2784,
    4437,
    -5220), (6012, -4284, -435)), 0, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0169 : BasePool := (.leaf ⟨((-4851, 3132, 4620), (-2268,
    -6699, 2160),
    (5100, 0, 5355)), 0, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0170 : BasePool := (.node gPool3p30_pool30_part_0168
    gPool3p30_pool30_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0171 : BasePool := (.node gPool3p30_pool30_part_0167
    gPool3p30_pool30_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0172 : BasePool := (.node gPool3p30_pool30_part_0164
    gPool3p30_pool30_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0173 : BasePool := (.leaf ⟨((51, 5868, -4500), (6732,
    -1899, -2400), (-3060, -4080, -5355)), 0, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0174 : BasePool := (.leaf ⟨((3723, -4536, 4500), (-6120,
    -1035, 4020), (-1836, -5748, -4275)), 0, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0175 : BasePool := (.node gPool3p30_pool30_part_0173
    gPool3p30_pool30_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0176 : BasePool := (.leaf ⟨((2781, -6840, 408),
    (3960, 1245, -6120), (5592, 2520, 4131)), 0, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0177 : BasePool := (.leaf ⟨((-4437, 5220, 2784), (4284,
    5235, -2988), (-4080, -180, -6165)), 0, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0178 : BasePool := (.node gPool3p30_pool30_part_0176
    gPool3p30_pool30_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0179 : BasePool := (.node gPool3p30_pool30_part_0175
    gPool3p30_pool30_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0180 : BasePool := (.leaf ⟨((3213, -6660,
    84), (-4284, -1995, 5688), (-5100, -2520, -4725)), 0, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0181 : BasePool := (.leaf ⟨((3213, 6180, 2484),
    (5916, -3915, 2088), (3060, 1080, -6645)), 0, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0182 : BasePool := (.node gPool3p30_pool30_part_0180
    gPool3p30_pool30_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0183 : BasePool := (.leaf ⟨((3285, 4080, 5220),
    (4992, -5355, 1044), (4356, 3060, -5133)), 0, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0184 : BasePool := (.leaf ⟨((2781, 6840, -408), (-3960,
    1245, -6120), (-5592, 2520, 4131)), 0, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0185 : BasePool := (.node gPool3p30_pool30_part_0183
    gPool3p30_pool30_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0186 : BasePool := (.node gPool3p30_pool30_part_0182
    gPool3p30_pool30_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0187 : BasePool := (.node gPool3p30_pool30_part_0179
    gPool3p30_pool30_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0188 : BasePool := (.node gPool3p30_pool30_part_0172
    gPool3p30_pool30_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0189 : BasePool := (.node gPool3p30_pool30_part_0157
    gPool3p30_pool30_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0190 : BasePool := (.leaf ⟨((1995, -2520, -6660), (-5688,
    -4725, 84), (-4284, 5100, -3213)), 0, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0191 : BasePool := (.leaf ⟨((1899, -6732, 2400), (-5868,
    -51, 4500), (-4080, -3060, -5355)), 0, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0192 : BasePool := (.node gPool3p30_pool30_part_0190
    gPool3p30_pool30_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0193 : BasePool := (.leaf ⟨((6525, 0, -3480), (576,
    -7293,
    1080), (-3432, -1224, -6435)), 0, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0194 : BasePool := (.leaf ⟨((477,
    -6936, 2520), (-7320, -765, -720), (936, -2448, -6915)), 0, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0195 : BasePool := (.node gPool3p30_pool30_part_0193
    gPool3p30_pool30_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0196 : BasePool := (.node gPool3p30_pool30_part_0192
    gPool3p30_pool30_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0197 : BasePool := (.leaf ⟨((-4851, 4668, -3060), (132,
    4149, 6120), (5580, 3960, -2805)), 0, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0198 : BasePool := (.leaf ⟨((-819,
    -3108, -6660), (-3108, 6219, -2520), (6660, 2520, -1995)), 0, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0199 : BasePool := (.node gPool3p30_pool30_part_0197
    gPool3p30_pool30_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0200 : BasePool := (.leaf ⟨((-6579, 3372, -180), (-1428,
    -2421, 6840), (3060, 6120, 2805)), 0, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0201 : BasePool := (.leaf ⟨((6525, -2088, -2784), (-2520,
    1245, -6840), (2400, 6984, 387)), 0, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0202 : BasePool := (.node gPool3p30_pool30_part_0200
    gPool3p30_pool30_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0203 : BasePool := (.node gPool3p30_pool30_part_0199
    gPool3p30_pool30_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0204 : BasePool := (.node gPool3p30_pool30_part_0196
    gPool3p30_pool30_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0205 : BasePool := (.leaf ⟨((-2325, 4212, 5616), (7020,
    1395, 1860), (0, 5916, -4437)), 0, 5, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0206 : BasePool := (.leaf ⟨((-5355, 3564, 3648), (-3060,
    -6477, 1836), (4080, -180, 6165)), 0, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0207 : BasePool := (.node gPool3p30_pool30_part_0205
    gPool3p30_pool30_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0208 : BasePool := (.leaf ⟨((-3905, 4930, -3890), (-6230,
    -2465, 3130), (790, 4930, 5455)), 1, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0209 : BasePool := (.leaf ⟨((-1855, 6910, -1870), (5510,
    145, -4930), (-4570, -2630, -5185)), 3, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0210 : BasePool := (.node gPool3p30_pool30_part_0208
    gPool3p30_pool30_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0211 : BasePool := (.node gPool3p30_pool30_part_0207
    gPool3p30_pool30_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0212 : BasePool := (.leaf ⟨((5345, -4130, -3010), (4970,
    5215, 1670), (1190, -3230, 6545)), 3, 0,
    7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0213 : BasePool := (.leaf ⟨((7295, -1010, 670), (-1210,
    -6305, 3670), (70, -3730, -6385)), 4, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0214 : BasePool := (.node gPool3p30_pool30_part_0212
    gPool3p30_pool30_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0215 : BasePool := (.leaf ⟨((-765, -6120, -4080), (3816,
    -3837, 5040), (-6288, -1584, 3555)), 0, 1, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0216 : BasePool := (.leaf ⟨((6453, -1596, -3240), (-1860,
    -7155, -180), (-3096, 972, -6645)), 0, 1, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0217 : BasePool := (.node gPool3p30_pool30_part_0215
    gPool3p30_pool30_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0218 : BasePool := (.node gPool3p30_pool30_part_0214
    gPool3p30_pool30_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0219 : BasePool := (.node gPool3p30_pool30_part_0211
    gPool3p30_pool30_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0220 : BasePool := (.node gPool3p30_pool30_part_0204
    gPool3p30_pool30_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0221 : BasePool := (.leaf ⟨((-765, -4080, -6120), (-6288,
    3555, -1584),
    (3816, 5040, -3837)), 0, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0222 : BasePool := (.leaf ⟨((4149, -3960, -4668), (-6120,
    -2805, -3060),
    (-132, 5580, -4851)), 0, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0223 : BasePool := (.node gPool3p30_pool30_part_0221
    gPool3p30_pool30_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0224 : BasePool := (.leaf ⟨((1395, -7020, 1860), (-4212,
    -2325,
    -5616), (5916, 0, -4437)), 0, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0225 : BasePool := (.leaf ⟨((5835, -2520, 3780), (1512,
    -4725, -5484),
    (4284, 5100, -3213)), 0, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0226 : BasePool := (.node gPool3p30_pool30_part_0224
    gPool3p30_pool30_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0227 : BasePool := (.node gPool3p30_pool30_part_0223
    gPool3p30_pool30_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0228 : BasePool := (.leaf ⟨((-3573, 4620, 4536), (-5964,
    -4365, -252), (2520, -3780, 5835)), 0, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0229 : BasePool := (.leaf ⟨((4275, -1980, -5700), (-1188,
    -7125, 1584), (-5916, 0, -4437)), 0, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0230 : BasePool := (.node gPool3p30_pool30_part_0228
    gPool3p30_pool30_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0231 : BasePool := (.leaf ⟨((-3843, 5424, -3240), (4080,
    -765, -6120), (-4824, -4968, -2595)), 0, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0232 : BasePool := (.leaf ⟨((-2595, 3240, 6120), (-6120,
    -4131, -408), (3240, -5208, 4131)), 0, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0233 : BasePool := (.node gPool3p30_pool30_part_0231
    gPool3p30_pool30_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0234 : BasePool := (.node gPool3p30_pool30_part_0230
    gPool3p30_pool30_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0235 : BasePool := (.node gPool3p30_pool30_part_0227
    gPool3p30_pool30_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0236 : BasePool := (.leaf ⟨((435,
    -6012, 4284), (5220, 3285, 4080), (-5220, 2784, 4437)), 0, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0237 : BasePool := (.leaf ⟨((-2805, -4248,
    -5364), (-6120, -1035, 4020), (-3060, 5964, -3123)), 0, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0238 : BasePool := (.node gPool3p30_pool30_part_0236
    gPool3p30_pool30_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0239 : BasePool := (.leaf ⟨((1035,
    2484, 6888), (-180, 6963, -2484), (-7320, 180, 1035)), 0, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0240 : BasePool := (.leaf ⟨((-2325, 4212,
    -5616), (7020, 1395, -1860), (0, -5916, -4437)), 0, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0241 : BasePool := (.node gPool3p30_pool30_part_0239
    gPool3p30_pool30_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0242 : BasePool := (.node gPool3p30_pool30_part_0238
    gPool3p30_pool30_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0243 : BasePool := (.leaf ⟨((4725, 5100, 2520), (5484,
    -3213, -3780), (-1512, 4284, -5835)), 0, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0244 : BasePool := (.leaf ⟨((-3843, -5424, 3240), (-4080,
    -765, -6120), (4824, -4968, -2595)), 0, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0245 : BasePool := (.node gPool3p30_pool30_part_0243
    gPool3p30_pool30_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0246 : BasePool := (.leaf ⟨((-3573, 4536, 4620), (2520,
    5835, -3780), (-5964, -252, -4365)), 0, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0247 : BasePool := (.leaf ⟨((2781, -6840, -408), (3960,
    1245, 6120), (-5592, -2520, 4131)), 0, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0248 : BasePool := (.node gPool3p30_pool30_part_0246
    gPool3p30_pool30_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0249 : BasePool := (.node gPool3p30_pool30_part_0245
    gPool3p30_pool30_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0250 : BasePool := (.node gPool3p30_pool30_part_0242
    gPool3p30_pool30_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0251 : BasePool := (.node gPool3p30_pool30_part_0235
    gPool3p30_pool30_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0252 : BasePool := (.node gPool3p30_pool30_part_0220
    gPool3p30_pool30_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0253 : BasePool := (.node gPool3p30_pool30_part_0189
    gPool3p30_pool30_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0254 : BasePool := (.node gPool3p30_pool30_part_0126
    gPool3p30_pool30_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0255 : BasePool := (.leaf ⟨((1395, 7020, -1860), (4212,
    -2325,
    -5616), (-5916, 0, -4437)), 0, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0256 : BasePool := (.leaf ⟨((-4275, 4500, -4020), (1836,
    -3723,
    -6120), (-5748, -4536, 1035)), 0, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0257 : BasePool := (.node gPool3p30_pool30_part_0255
    gPool3p30_pool30_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0258 : BasePool := (.leaf ⟨((6435, -1224, -3432), (-1080,
    -7293, 576), (-3480, 0, -6525)), 0, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0259 : BasePool := (.leaf ⟨((1245, -7272, 504), (-6120,
    -765,
    4080), (-3960, -1104, -6147)), 0, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0260 : BasePool := (.node gPool3p30_pool30_part_0258
    gPool3p30_pool30_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0261 : BasePool := (.node gPool3p30_pool30_part_0257
    gPool3p30_pool30_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0262 : BasePool := (.leaf ⟨((2737, 6766, -1190),
    (6866, -2737, 230), (-230, -1190, -7295)), 1, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0263 : BasePool := (.leaf ⟨((-2273, -314, 7030), (-6886,
    -1423, -2290), (1450, -7250, 145)), 1, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0264 : BasePool := (.node gPool3p30_pool30_part_0262
    gPool3p30_pool30_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0265 : BasePool := (.leaf ⟨((929, -5878, -4390),
    (-1930, -4465, 5570), (-7078, 446, -2095)), 1, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0266 : BasePool := (.leaf ⟨((5809, -4538, -590), (4310,
    5105, 3170), (-1538, -2834, 6655)), 1, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0267 : BasePool := (.node gPool3p30_pool30_part_0265
    gPool3p30_pool30_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0268 : BasePool := (.node gPool3p30_pool30_part_0264
    gPool3p30_pool30_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0269 : BasePool := (.node gPool3p30_pool30_part_0261
    gPool3p30_pool30_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0270 : BasePool := (.leaf ⟨((-6305,
    1210, 3670), (-2378, 4321, -5510), (-3046, -5878, -3295)), 1, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0271 : BasePool := (.leaf ⟨((3185,
    -6670, 230), (5198, 2639, 4550), (-4186, -1798, 5825)), 1, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0272 : BasePool := (.node gPool3p30_pool30_part_0270
    gPool3p30_pool30_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0273 : BasePool := (.leaf ⟨((-5665,
    4730, 470), (4118, 5249, -3190), (-2374, -2182, -6655)), 1, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0274 : BasePool := (.leaf ⟨((49, 5782,
    -4610), (5930, -2785, -3430), (-4418, -3674, -4655)), 1, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0275 : BasePool := (.node gPool3p30_pool30_part_0273
    gPool3p30_pool30_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0276 : BasePool := (.node gPool3p30_pool30_part_0272
    gPool3p30_pool30_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0277 : BasePool := (.leaf ⟨((-401, -6518, -3470), (-5990,
    -1745, 3970), (-4318, 3026, -5185)), 1, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0278 : BasePool := (.leaf ⟨((-5423, 4486, -2270), (-986,
    -4223, -5990), (-4930, -4090, 3695)), 1, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0279 : BasePool := (.node gPool3p30_pool30_part_0277
    gPool3p30_pool30_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0280 : BasePool := (.leaf ⟨((-5425, 3230, -3850), (1826,
    6545, 2918), (4682, 1190, -5599)), 1, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0281 : BasePool := (.leaf ⟨((-5185, 170, 5270), (3674,
    -5185, 3782), (3782, 5270, 3551)), 1, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0282 : BasePool := (.node gPool3p30_pool30_part_0280
    gPool3p30_pool30_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0283 : BasePool := (.node gPool3p30_pool30_part_0279
    gPool3p30_pool30_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0284 : BasePool := (.node gPool3p30_pool30_part_0276
    gPool3p30_pool30_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0285 : BasePool := (.node gPool3p30_pool30_part_0269
    gPool3p30_pool30_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0286 : BasePool := (.leaf ⟨((-4495, 2330, 5390), (-406,
    -6895, 2642), (5858, 1310, 4319)),
    1, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0287 : BasePool := (.leaf ⟨((1727, 7190, 86), (4090,
    -1055,
    6070), (5914, -1370, -4223)), 1, 2, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0288 : BasePool := (.node gPool3p30_pool30_part_0286
    gPool3p30_pool30_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0289 : BasePool := (.leaf ⟨((-4159, 4970, -3562), (-5062,
    -5215, -1366), (-3430, 1670, 6335)), 1, 2,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0290 : BasePool := (.leaf ⟨((-847, -1210, -7246), (70,
    -7295, 1210), (-7346, 70, 847)), 1, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0291 : BasePool := (.node gPool3p30_pool30_part_0289
    gPool3p30_pool30_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0292 : BasePool := (.node gPool3p30_pool30_part_0288
    gPool3p30_pool30_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0293 : BasePool := (.leaf ⟨((6671, -3130, -622), (3178,
    6385, 1954), (-290, -2030, 7105)), 1, 2,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0294 : BasePool := (.leaf ⟨((-847, 1670, 7154), (2890,
    -6545, 1870), (6754, 3010, 97)), 1, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0295 : BasePool := (.node gPool3p30_pool30_part_0293
    gPool3p30_pool30_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0296 : BasePool := (.leaf ⟨((2975, 6230, -2650), (6154,
    -3695, -1778), (-2822, -1490, -6671)), 1, 2, 17,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0297 : BasePool := (.leaf ⟨((-4255, 1190, 5930), (-3178,
    5729, -3430), (-5146, -4522, -2785)), 1, 4, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0298 : BasePool := (.node gPool3p30_pool30_part_0296
    gPool3p30_pool30_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0299 : BasePool := (.node gPool3p30_pool30_part_0295
    gPool3p30_pool30_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0300 : BasePool := (.node gPool3p30_pool30_part_0292
    gPool3p30_pool30_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0301 : BasePool := (.leaf ⟨((2833, -4394, 5230), (-106,
    5633, 4790), (-6830, -1910,
    2095)), 1, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0302 : BasePool := (.leaf ⟨((-6049, 2282, 3590), (-4250,
    -2975, -5270), (-182, -6374,
    3745)), 1, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0303 : BasePool := (.node gPool3p30_pool30_part_0301
    gPool3p30_pool30_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0304 : BasePool := (.leaf ⟨((-2975, -6650, 1270), (-6698,
    2689, -1610), (986,
    -1798, -7105)), 1, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0305 : BasePool := (.leaf ⟨((6545, -3010, 1670), (-3298,
    -6511, 1190), (986,
    -1798, -7105)), 1, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0306 : BasePool := (.node gPool3p30_pool30_part_0304
    gPool3p30_pool30_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0307 : BasePool := (.node gPool3p30_pool30_part_0303
    gPool3p30_pool30_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0308 : BasePool := (.leaf ⟨((1615, 7030, 1630), (1258,
    -1919,
    7030), (7106, -1258, -1615)), 1, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0309 : BasePool := (.leaf ⟨((4145, 6050, 950), (5630,
    -3313,
    -3466),
    (-2410, 2666, -6463)), 1, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0310 : BasePool := (.node gPool3p30_pool30_part_0308
    gPool3p30_pool30_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0311 : BasePool := (.leaf ⟨((-4895, 1450, 5350), (-2890,
    5423,
    -4114), (-4730, -4814, -3023)), 1, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0312 : BasePool := (.leaf ⟨((-2975, 6154, -2822), (-6230,
    -3695,
    -1490), (-2650, 1778, 6671)), 1, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0313 : BasePool := (.node gPool3p30_pool30_part_0311
    gPool3p30_pool30_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0314 : BasePool := (.node gPool3p30_pool30_part_0310
    gPool3p30_pool30_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0315 : BasePool := (.node gPool3p30_pool30_part_0307
    gPool3p30_pool30_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0316 : BasePool := (.node gPool3p30_pool30_part_0300
    gPool3p30_pool30_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0317 : BasePool := (.node gPool3p30_pool30_part_0285
    gPool3p30_pool30_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0318 : BasePool := (.leaf ⟨((4145, 5306, -3058), (2870,
    -4945, -4690), (-5410, 1442, -4831)), 1, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0319 : BasePool := (.leaf ⟨((3425, 5378, 3746), (3950,
    1679,
    -6022), (-5230, 4790, -2095)), 1, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0320 : BasePool := (.node gPool3p30_pool30_part_0318
    gPool3p30_pool30_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0321 : BasePool := (.leaf ⟨((1745, 6770, -2410), (1490,
    -2767, -6694), (-7030, 1094, -2017)), 1, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0322 : BasePool := (.leaf ⟨((-895, 7250, -1150), (-670,
    1073, 7286), (7310, 986, 527)), 1, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0323 : BasePool := (.node gPool3p30_pool30_part_0321
    gPool3p30_pool30_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0324 : BasePool := (.node gPool3p30_pool30_part_0320
    gPool3p30_pool30_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0325 : BasePool := (.leaf ⟨((-5455, 4094, 2858), (3470,
    65,
    6530), (3590, 6158, -1969)), 1, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0326 : BasePool := (.leaf ⟨((1105, -6902, -2414), (-3590,
    -2639, 5902), (-6370, 290, -3745)), 1, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0327 : BasePool := (.node gPool3p30_pool30_part_0325
    gPool3p30_pool30_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0328 : BasePool := (.leaf ⟨((-1855, 6650, -2650), (-4010,
    -3233, -5306), (-5930, 106, 4417)), 1, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0329 : BasePool := (.leaf ⟨((7055, -1666, -1462), (-1870,
    -1855, -6910), (1190, 6962, -2191)), 1, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0330 : BasePool := (.node gPool3p30_pool30_part_0328
    gPool3p30_pool30_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0331 : BasePool := (.node gPool3p30_pool30_part_0327
    gPool3p30_pool30_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0332 : BasePool := (.node gPool3p30_pool30_part_0324
    gPool3p30_pool30_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0333 : BasePool := (.leaf ⟨((-1711, 6902, -2030), (6230,
    2465, 3130), (3598, -986, -6385)),
    2, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0334 : BasePool := (.leaf ⟨((671, 5678, 4690), (6670,
    -2465,
    2030), (3122, 4046, -5345)), 2, 1, 3,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0335 : BasePool := (.node gPool3p30_pool30_part_0333
    gPool3p30_pool30_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0336 : BasePool := (.leaf ⟨((1199, -4618, 5650), (470,
    -5665, -4730), (7282, 1126, -625)), 2, 1, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0337 : BasePool := (.leaf ⟨((5713, -4466, -1450), (1666,
    4063, -5950), (4390, 4270, 4145)), 2, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0338 : BasePool := (.node gPool3p30_pool30_part_0336
    gPool3p30_pool30_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0339 : BasePool := (.node gPool3p30_pool30_part_0335
    gPool3p30_pool30_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0340 : BasePool := (.leaf ⟨((-881, 7342, -70), (6770,
    785,
    -2870), (-2842, -406, -6815)), 2, 1, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0341 : BasePool := (.leaf ⟨((-1247, 754, 7250), (6946,
    2353,
    950), (-2210, 6970, -1105)), 2, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0342 : BasePool := (.node gPool3p30_pool30_part_0340
    gPool3p30_pool30_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0343 : BasePool := (.leaf ⟨((-401, -6518, 3470), (-5990,
    -1745, -3970), (4318, -3026, -5185)), 2, 1, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0344 : BasePool := (.leaf ⟨((-2017, 1694, 6910), (7106,
    833,
    1870), (-350, 7150, -1855)), 2, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0345 : BasePool := (.node gPool3p30_pool30_part_0343
    gPool3p30_pool30_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0346 : BasePool := (.node gPool3p30_pool30_part_0342
    gPool3p30_pool30_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0347 : BasePool := (.node gPool3p30_pool30_part_0339
    gPool3p30_pool30_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0348 : BasePool := (.node gPool3p30_pool30_part_0332
    gPool3p30_pool30_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0349 : BasePool := (.leaf ⟨((1727, -6670, 2686), (6050,
    -145, -4250), (3886, 3190,
    5423)), 2, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0350 : BasePool := (.leaf ⟨((-4751, 3670, -4318), (2182,
    6385, 3026), (5230, 670, -5185)),
    2, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0351 : BasePool := (.node gPool3p30_pool30_part_0349
    gPool3p30_pool30_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0352 : BasePool := (.leaf ⟨((-5423, 4930, 986), (-4990,
    -5455, -170), (614, -790, 7327)),
    2, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0353 : BasePool := (.leaf ⟨((-2095, -6970, -1310), (5626,
    -2465, 4118), (-4318, 170, 6001)), 2, 2,
    2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0354 : BasePool := (.node gPool3p30_pool30_part_0352
    gPool3p30_pool30_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0355 : BasePool := (.node gPool3p30_pool30_part_0351
    gPool3p30_pool30_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0356 : BasePool := (.leaf ⟨((2305, 6970, 890), (-2234,
    1615,
    -6862), (-6662, 1870,
    2609)), 2, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0357 : BasePool := (.leaf ⟨((-3425, 5230, 3950), (-4114,
    -5185, 3298), (5102, -670, 5311)),
    2, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0358 : BasePool := (.node gPool3p30_pool30_part_0356
    gPool3p30_pool30_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0359 : BasePool := (.leaf ⟨((-2431, -6970, 442), (-1142,
    -65, -7306), (6890, -2470,
    -1055)), 2, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0360 : BasePool := (.leaf ⟨((-4145, -5630, -2410),
    (-2606,
    4255, -5458), (5542, -2210,
    -4369)), 2, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0361 : BasePool := (.node gPool3p30_pool30_part_0359
    gPool3p30_pool30_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0362 : BasePool := (.node gPool3p30_pool30_part_0358
    gPool3p30_pool30_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0363 : BasePool := (.node gPool3p30_pool30_part_0355
    gPool3p30_pool30_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0364 : BasePool := (.leaf ⟨((-2543, -5510, 4226), (6250,
    145,
    3950), (-3026, 4930, 4607)), 2, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0365 : BasePool := (.leaf ⟨((2431, -4250, -5542), (-6358,
    -3775, 106),
    (-2890, 4730, -4895)), 2, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0366 : BasePool := (.node gPool3p30_pool30_part_0364
    gPool3p30_pool30_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0367 : BasePool := (.leaf ⟨((1105, 6370, 3590), (2414,
    -3745,
    5902), (6902, 290, -2639)), 2, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0368 : BasePool := (.leaf ⟨((-527, -4310, -5986), (-6970,
    2255,
    -1010), (2414, 5570, -4223)), 2, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0369 : BasePool := (.node gPool3p30_pool30_part_0367
    gPool3p30_pool30_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0370 : BasePool := (.node gPool3p30_pool30_part_0366
    gPool3p30_pool30_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0371 : BasePool := (.leaf ⟨((-4847, 3850, 4046),
    (5110, 895, 5270), (2254, 6250, -3247)), 2, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0372 : BasePool := (.leaf ⟨((6511, -1190, -3298), (1798,
    7105, 986), (3010, -1670, 6545)), 2, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0373 : BasePool := (.node gPool3p30_pool30_part_0371
    gPool3p30_pool30_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0374 : BasePool := (.leaf ⟨((2609, -1870, -6662), (-6862,
    -1615, -2234), (-890, 6970, -2305)), 2, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0375 : BasePool := (.leaf ⟨((4753, -4250, 3746), (5110,
    1105,
    -5230), (2446, 5950, 3647)), 2, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0376 : BasePool := (.node gPool3p30_pool30_part_0374
    gPool3p30_pool30_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0377 : BasePool := (.node gPool3p30_pool30_part_0373
    gPool3p30_pool30_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0378 : BasePool := (.node gPool3p30_pool30_part_0370
    gPool3p30_pool30_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0379 : BasePool := (.node gPool3p30_pool30_part_0363
    gPool3p30_pool30_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0380 : BasePool := (.node gPool3p30_pool30_part_0348
    gPool3p30_pool30_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0381 : BasePool := (.node gPool3p30_pool30_part_0317
    gPool3p30_pool30_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0382 : BasePool := (.leaf ⟨((-2975, -3230, -5950), (5006,
    -5425, 442), (-4558, -3850, 4369)), 2, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0383 : BasePool := (.leaf ⟨((1265, 4370, 5830), (-6866,
    -1265, 2438), (2438, -5830, 3841)), 2, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0384 : BasePool := (.node gPool3p30_pool30_part_0382
    gPool3p30_pool30_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0385 : BasePool := (.leaf ⟨((3313, -6050, 2666), (5630,
    4145, 2410), (-3466, 950, 6463)), 2, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0386 : BasePool := (.leaf ⟨((-2849, -6530, 1982), (6818,
    -2815, 526), (290, 2030, 7105)), 2, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0387 : BasePool := (.node gPool3p30_pool30_part_0385
    gPool3p30_pool30_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0388 : BasePool := (.node gPool3p30_pool30_part_0384
    gPool3p30_pool30_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0389 : BasePool := (.leaf ⟨((-7327, 986, -170), (614,
    5423,
    4990), (790, 4930, -5455)), 2, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0390 : BasePool := (.leaf ⟨((2017, -7106, 350), (-1694,
    -833, -7150), (6910, 1870, -1855)), 2, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0391 : BasePool := (.node gPool3p30_pool30_part_0389
    gPool3p30_pool30_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0392 : BasePool := (.leaf ⟨((4303, -5654, -2050), (-4954,
    -1903, -5150), (3410, 4370, -4895)), 2, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0393 : BasePool := (.leaf ⟨((-335, 7030, 2270), (-2602,
    -2239, 6550), (6914, -502, 2575)), 2, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0394 : BasePool := (.node gPool3p30_pool30_part_0392
    gPool3p30_pool30_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0395 : BasePool := (.node gPool3p30_pool30_part_0391
    gPool3p30_pool30_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0396 : BasePool := (.node gPool3p30_pool30_part_0388
    gPool3p30_pool30_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0397 : BasePool := (.leaf ⟨((-2591, 6238, -3010), (6110,
    545, -4130), (-3262, -3934, -5345)), 2, 4,
    8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0398 : BasePool := (.leaf ⟨((-1441, 7238, -470), (-470,
    385,
    7370), (7238, 1466, 385)), 2, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0399 : BasePool := (.node gPool3p30_pool30_part_0397
    gPool3p30_pool30_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0400 : BasePool := (.leaf ⟨((-1121, -7022, 2030), (7090,
    -545, 2030), (-1778, 2254, 6815)), 2, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0401 : BasePool := (.leaf ⟨((-1745, -5990, -3970),
    (-6518,
    -401, 3470), (-3026, 4318, -5185)), 2, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0402 : BasePool := (.node gPool3p30_pool30_part_0400
    gPool3p30_pool30_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0403 : BasePool := (.node gPool3p30_pool30_part_0399
    gPool3p30_pool30_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0404 : BasePool := (.leaf ⟨((-6607, 926, 3190), (-3026,
    -4607, -4930), (1370, -5710, 4495)), 2, 4,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0405 : BasePool := (.leaf ⟨((1183, 7006, -2050), (-7294,
    1217, -50), (290, 2030, 7105)), 2, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0406 : BasePool := (.node gPool3p30_pool30_part_0404
    gPool3p30_pool30_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0407 : BasePool := (.leaf ⟨((-1105, 7310, -170), (-7250,
    -1073, 986), (950, 314, 7327)), 2, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0408 : BasePool := (.leaf ⟨((4625, -3502, -4586), (2350,
    6511, -2602), (5270, 170, 5185)), 2, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0409 : BasePool := (.node gPool3p30_pool30_part_0407
    gPool3p30_pool30_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0410 : BasePool := (.node gPool3p30_pool30_part_0406
    gPool3p30_pool30_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0411 : BasePool := (.node gPool3p30_pool30_part_0403
    gPool3p30_pool30_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0412 : BasePool := (.node gPool3p30_pool30_part_0396
    gPool3p30_pool30_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0413 : BasePool := (.leaf ⟨((-6655, 3170, -590), (2270,
    5567, 4306), (2290, 3694,
    -5983)), 2, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0414 : BasePool := (.leaf ⟨((5105, -1450, -5150), (-4310,
    3103, -5146), (3170, 6554,
    1297)), 2, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0415 : BasePool := (.node gPool3p30_pool30_part_0413
    gPool3p30_pool30_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0416 : BasePool := (.leaf ⟨((-3505, 530, 6490), (5710,
    3793,
    2774), (-3130, 6326,
    -2207)), 2, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0417 : BasePool := (.leaf ⟨((-1055, -4682, -5626), (7190,
    401, -1682), (1370, -5710,
    4495)), 2, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0418 : BasePool := (.node gPool3p30_pool30_part_0416
    gPool3p30_pool30_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0419 : BasePool := (.node gPool3p30_pool30_part_0415
    gPool3p30_pool30_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0420 : BasePool := (.leaf ⟨((2015, -5326, -4718), (6370,
    3535, -1270),
    (3170, -3718, 5551)), 2, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0421 : BasePool := (.leaf ⟨((1615, 2914, 6602), (-4930,
    -4495, 3190), (5270,
    -5098, 961)), 2, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0422 : BasePool := (.node gPool3p30_pool30_part_0420
    gPool3p30_pool30_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0423 : BasePool := (.leaf ⟨((1105, -1286, -7198), (-6970,
    2015, -1430),
    (2210, 6998, -911)), 2, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0424 : BasePool := (.leaf ⟨((6545, -3430, -290), (-2890,
    -5137, -4466),
    (1870, 4066, -5887)), 2, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0425 : BasePool := (.node gPool3p30_pool30_part_0423
    gPool3p30_pool30_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0426 : BasePool := (.node gPool3p30_pool30_part_0422
    gPool3p30_pool30_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0427 : BasePool := (.node gPool3p30_pool30_part_0419
    gPool3p30_pool30_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0428 : BasePool := (.leaf ⟨((-2975, 6574, -1618),
    (3230, -175, -6650), (-5950, -3382, -2801)), 2, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0429 : BasePool := (.leaf ⟨((1105, 1330, 7190),
    (-5950, -4063, 1666), (4250, -6034, 463)), 2, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0430 : BasePool := (.node gPool3p30_pool30_part_0428
    gPool3p30_pool30_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0431 : BasePool := (.leaf ⟨((-1105, -5950,
    -4250), (1330, 4063, -6034), (7190, -1666, 463)), 2, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0432 : BasePool := (.leaf ⟨((4465, 5518, -2074),
    (-5570, 4801, 782), (1930, 1090, 7055)), 2, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0433 : BasePool := (.node gPool3p30_pool30_part_0431
    gPool3p30_pool30_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0434 : BasePool := (.node gPool3p30_pool30_part_0430
    gPool3p30_pool30_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0435 : BasePool := (.leaf ⟨((545, -7366,
    -362), (2630, -145, 6910), (-6890, -638, 2609)), 2, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0436 : BasePool := (.leaf ⟨((2785, 814, -6802),
    (530, 7295, 1090), (6830, -898, 2689)), 2, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0437 : BasePool := (.node gPool3p30_pool30_part_0435
    gPool3p30_pool30_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0438 : BasePool := (.leaf ⟨((-3505, 6446, 922),
    (-3470, -2735, 5930), (5510, 2378, 4321)), 2, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0439 : BasePool := (.leaf ⟨((2735, 6446, -2378),
    (-3470, 3505, 5510), (5930, -922, 4321)), 2, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0440 : BasePool := (.node gPool3p30_pool30_part_0438
    gPool3p30_pool30_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0441 : BasePool := (.node gPool3p30_pool30_part_0437
    gPool3p30_pool30_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0442 : BasePool := (.node gPool3p30_pool30_part_0434
    gPool3p30_pool30_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0443 : BasePool := (.node gPool3p30_pool30_part_0427
    gPool3p30_pool30_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0444 : BasePool := (.node gPool3p30_pool30_part_0412
    gPool3p30_pool30_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0445 : BasePool := (.leaf ⟨((335, -2602, -6914), (7030,
    2239, -502), (2270, -6550, 2575)), 2, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0446 : BasePool := (.leaf ⟨((1105, 6550, -3250), (-6970,
    1937, 1534), (2210, 2834, 6463)), 2, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0447 : BasePool := (.node gPool3p30_pool30_part_0445
    gPool3p30_pool30_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0448 : BasePool := (.leaf ⟨((2465, 6386, -2798), (-4930,
    3695, 4090), (4930, 502, 5489)), 2, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0449 : BasePool := (.leaf ⟨((-463, 1666, 7190), (6034,
    -4063, 1330), (4250, 5950, -1105)), 3, 1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0450 : BasePool := (.node gPool3p30_pool30_part_0448
    gPool3p30_pool30_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0451 : BasePool := (.node gPool3p30_pool30_part_0447
    gPool3p30_pool30_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0452 : BasePool := (.leaf ⟨((2111, -6902, 1610), (-3430,
    -2465, -6070), (6202, 986, -3905)), 3, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0453 : BasePool := (.leaf ⟨((-4927, 3514, 4250), (4186,
    -1327, 5950), (3590, 6370, -1105)), 3, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0454 : BasePool := (.node gPool3p30_pool30_part_0452
    gPool3p30_pool30_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0455 : BasePool := (.leaf ⟨((2575, 4550, 5230), (-3878,
    -3679, 5110), (5746, -4522, 1105)), 3, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0456 : BasePool := (.leaf ⟨((-5119, 5158, 1370), (-5270,
    -5185, -170), (842, -1094, 7265)), 3, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0457 : BasePool := (.node gPool3p30_pool30_part_0455
    gPool3p30_pool30_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0458 : BasePool := (.node gPool3p30_pool30_part_0454
    gPool3p30_pool30_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0459 : BasePool := (.node gPool3p30_pool30_part_0451
    gPool3p30_pool30_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0460 : BasePool := (.leaf ⟨((3745, -4990, 3970), (2062,
    -3409, -6230), (6034, 4262, -335)), 3, 1,
    7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0461 : BasePool := (.leaf ⟨((2977, -2914, -6110), (2914,
    -5473, 4030), (-6110, -4030, -1055)), 3, 1, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0462 : BasePool := (.node gPool3p30_pool30_part_0460
    gPool3p30_pool30_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0463 : BasePool := (.leaf ⟨((-4465, 1930, 5570), (5878,
    929,
    4390), (446, 7078, -2095)), 3, 1, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0464 : BasePool := (.leaf ⟨((-4495, -5510, 2030), (-3962,
    959, -6170), (4334, -4838, -3535)), 3, 1, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0465 : BasePool := (.node gPool3p30_pool30_part_0463
    gPool3p30_pool30_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0466 : BasePool := (.node gPool3p30_pool30_part_0462
    gPool3p30_pool30_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0467 : BasePool := (.leaf ⟨((4033, -4006, -4730), (1594,
    -4783, 5410), (-5990, -3970,
    -1745)), 3, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0468 : BasePool := (.leaf ⟨((-2527, -5786, -3850),
    (-2486,
    -3073, 6250), (-6490, 3430,
    -895)), 3, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0469 : BasePool := (.node gPool3p30_pool30_part_0467
    gPool3p30_pool30_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0470 : BasePool := (.leaf ⟨((6463, -166, -3590), (-1766,
    6287, -3470), (3130,
    3890, 5455)), 3, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0471 : BasePool := (.leaf ⟨((5185, -3970, -3470), (-3298,
    -6239, 2210), (-4114, -2,
    -6145)), 3, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0472 : BasePool := (.node gPool3p30_pool30_part_0470
    gPool3p30_pool30_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0473 : BasePool := (.node gPool3p30_pool30_part_0469
    gPool3p30_pool30_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0474 : BasePool := (.node gPool3p30_pool30_part_0466
    gPool3p30_pool30_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0475 : BasePool := (.node gPool3p30_pool30_part_0459
    gPool3p30_pool30_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0476 : BasePool := (.leaf ⟨((-5185, -5270, 170), (-4586,
    4625, 3502), (-2602, 2350, -6511)), 3, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0477 : BasePool := (.leaf ⟨((1969, 6530, -2858), (-6158,
    65,
    -4094), (-3590, 3470, 5455)), 3, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0478 : BasePool := (.node gPool3p30_pool30_part_0476
    gPool3p30_pool30_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0479 : BasePool := (.leaf ⟨((-3103, 6670, -754), (3470,
    2305,
    6110), (5746, 2210, -4097)), 3, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0480 : BasePool := (.leaf ⟨((-5489, -4930, 502), (2798,
    -2465, 6386),
    (-4090, 4930, 3695)), 3, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0481 : BasePool := (.node gPool3p30_pool30_part_0479
    gPool3p30_pool30_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0482 : BasePool := (.node gPool3p30_pool30_part_0478
    gPool3p30_pool30_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0483 : BasePool := (.leaf ⟨((4655, -5270, -2290), (-5386,
    -2975, -4102), (2002, 4250, -5711)), 3, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0484 : BasePool := (.leaf ⟨((1247, -2210, -6946), (-7250,
    -1105, -950), (-754, 6970, -2353)), 3, 3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0485 : BasePool := (.node gPool3p30_pool30_part_0483
    gPool3p30_pool30_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0486 : BasePool := (.leaf ⟨((847, -70, -7346), (-1210,
    -7295, -70), (-7246, 1210, -847)), 3, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0487 : BasePool := (.leaf ⟨((-2785, 3430, 5930), (3674,
    -4655,
    4418), (5782, 4610, 49)), 3, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0488 : BasePool := (.node gPool3p30_pool30_part_0486
    gPool3p30_pool30_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0489 : BasePool := (.node gPool3p30_pool30_part_0485
    gPool3p30_pool30_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0490 : BasePool := (.node gPool3p30_pool30_part_0482
    gPool3p30_pool30_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0491 : BasePool := (.leaf ⟨((1055, 4030, 6110),
    (6994, 1265, -2042), (-2158, 6070, -3631)), 3, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0492 : BasePool := (.leaf ⟨((-527, -6970, -2414),
    (-2570, -2095, 6610), (-6914, 1310, -2273)), 3, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0493 : BasePool := (.node gPool3p30_pool30_part_0491
    gPool3p30_pool30_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0494 : BasePool := (.leaf ⟨((2431, 4250,
    5542), (6358, -3775, 106), (2890, 4730, -4895)), 3, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0495 : BasePool := (.leaf ⟨((1489, 6998, 1870),
    (5510, 145, -4930), (-4702, 2386, -5185)), 3, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0496 : BasePool := (.node gPool3p30_pool30_part_0494
    gPool3p30_pool30_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0497 : BasePool := (.node gPool3p30_pool30_part_0493
    gPool3p30_pool30_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0498 : BasePool := (.leaf ⟨((-5887,
    4066, -1870), (4466, 5137, -2890), (-290, -3430, -6545)), 3, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0499 : BasePool := (.leaf ⟨((7009, -1462,
    -1850), (-2330, -5185, -4730), (-362, 5066, -5375)), 3, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0500 : BasePool := (.node gPool3p30_pool30_part_0498
    gPool3p30_pool30_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0501 : BasePool := (.leaf ⟨((-881,
    -7342, 70), (-6770, 785, -2870), (2842, -406, -6815)), 3, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0502 : BasePool := (.leaf ⟨((4033, -1594,
    -5990), (-4006, 4783, -3970), (4730, 5410, 1745)), 3, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0503 : BasePool := (.node gPool3p30_pool30_part_0501
    gPool3p30_pool30_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0504 : BasePool := (.node gPool3p30_pool30_part_0500
    gPool3p30_pool30_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0505 : BasePool := (.node gPool3p30_pool30_part_0497
    gPool3p30_pool30_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0506 : BasePool := (.node gPool3p30_pool30_part_0490
    gPool3p30_pool30_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0507 : BasePool := (.node gPool3p30_pool30_part_0475
    gPool3p30_pool30_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0508 : BasePool := (.node gPool3p30_pool30_part_0444
    gPool3p30_pool30_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0509 : BasePool := (.node gPool3p30_pool30_part_0381
    gPool3p30_pool30_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p30_pool30_part_0510 : BasePool := (.node gPool3p30_pool30_part_0254
    gPool3p30_pool30_part_0509)

/-- Generated certificate root. -/
noncomputable def pool30 : BasePool := gPool3p30_pool30_part_0510

theorem pool30_ok : poolValid 17 29 dirs17 dirs29 pool30 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
